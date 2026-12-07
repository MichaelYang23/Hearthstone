import Hearthstone.Agents

/-!
从自我对战学每套牌的胜率（第五步，见 `Value.lean`）：
`lake exe learn [AI] [每一对牌组每种先后手的局数] [随机种子] [正则化系数×1000] [global]`。
最后加 `global` 就只学「原来的局面分」的倍数和全局特征（`ValueModels.lean` 里的系数就是这样学的）。

1. 八套牌两两对战（64 对，包括同一套牌，每种先后手 `n` 局），双方用同一个 AI；
2. 每个回合结束时记两条样本：刚打完的一方「回合结束」的特征，另一方「回合开始」的特征
   （都从各自的角度算，`features`），标签是这一方最后赢没赢（平局算 1/2）；
3. 每套牌、每种时刻分别做逻辑回归（特征先标准化，牛顿法，L2 正则，常数项不正则）；
4. 局号除以 5 余 0 的对局留作测试：报告测试集上的对数损失和准确率，
   和「只用原来的局面分」（`score`，默认权重，同样做一维的逻辑回归）对比；
5. 输出可以直接放进 `ValueModels.lean` 的系数。
-/

open Hearthstone Hearthstone.Sim Hearthstone.Value

/-- 一条样本 -/
structure Sample where
  /-- 这一方用的牌组（在 `allDecks` 里的编号） -/
  deck : Nat
  /-- 0：自己刚打完一回合；1：对手刚打完一回合 -/
  phase : Nat
  /-- 这一方是不是先手 -/
  first : Bool
  x : FloatArray
  /-- 原来的局面分（默认权重），用来对比 -/
  base : Float

/-- 打一局，记下每个回合结束时的样本和结果 -/
def gameSamples (g : Rng) (ia ib : Nat) (a b : Deck) (aa ab : Agent) (turns : Nat := 60) :
    Array Sample × Result :=
  let (s, g) := setup g a b
  let rec loop : Nat → Rng → State → Bool → Array Sample → Array Sample × Result
    | 0, _, _, _, acc => (acc, .draw)
    | t + 1, g, s, first, acc =>
      match resultOf s first with
      | some r => (acc, r)
      | none =>
        let (s, g, _) := if first then aa.turn a b g s else ab.turn b a g s
        match resultOf s first with
        | some r => (acc, r)
        | none =>
          let (im, io) := if first then (ia, ib) else (ib, ia)
          let w : Weights := {}
          let acc := acc.push { deck := im, phase := 0, first := first, x := features s.me s.opp,
                                base := Float.ofInt (score w s) }
          let acc := acc.push { deck := io, phase := 1, first := !first, x := features s.opp s.me,
                                base := Float.ofInt (scoreOpp w s) }
          loop t g s.endTurn (!first) acc
  loop turns g s true #[]

/-- 这一方的结果：赢 1，平 1/2，输 0 -/
def label (first : Bool) : Result → Float
  | .firstWins => if first then 1 else 0
  | .secondWins => if first then 0 else 1
  | .draw => 0.5

/-- 解线性方程组 `A x = b`（`A` 是 `n×n`，按行存放），高斯消元，选主元 -/
def solve (n : Nat) (A : Array Float) (b : Array Float) : Array Float := Id.run do
  let mut A := A
  let mut b := b
  for c in [0:n] do
    -- 选主元
    let mut piv := c
    for r in [c + 1:n] do
      if (A[r * n + c]!).abs > (A[piv * n + c]!).abs then piv := r
    if piv != c then
      for k in [0:n] do
        let t := A[c * n + k]!
        A := A.set! (c * n + k) A[piv * n + k]!
        A := A.set! (piv * n + k) t
      let t := b[c]!
      b := b.set! c b[piv]!
      b := b.set! piv t
    let d := A[c * n + c]!
    if d.abs < 1e-12 then continue
    for r in [c + 1:n] do
      let f := A[r * n + c]! / d
      if f != 0 then
        for k in [c:n] do
          A := A.set! (r * n + k) (A[r * n + k]! - f * A[c * n + k]!)
        b := b.set! r (b[r]! - f * b[c]!)
  let mut x := Array.replicate n 0
  for i in [0:n] do
    let r := n - 1 - i
    let d := A[r * n + r]!
    if d.abs < 1e-12 then continue
    let mut s := b[r]!
    for k in [r + 1:n] do
      s := s - A[r * n + k]! * x[k]!
    x := x.set! r (s / d)
  return x

/-- 逻辑回归：`xs` 的第 0 个特征是常数 1。特征先标准化，牛顿法迭代 `iters` 次，L2 正则（常数项不正则）。
返回原始特征（没有标准化的）上的系数，和标准化特征上的系数（用来比较各个特征的重要性）。 -/
def fitLogistic (xs : Array FloatArray) (ys : Array Float) (dim : Nat) (lam : Float) (iters : Nat := 12) :
    Array Float × Array Float := Id.run do
  let n := xs.size
  let nf := n.toFloat
  -- 标准化
  let mut mu := Array.replicate dim 0.0
  let mut sd := Array.replicate dim 1.0
  for j in [1:dim] do
    let mut s := 0.0
    for x in xs do s := s + x[j]!
    let m := s / nf
    let mut v := 0.0
    for x in xs do v := v + (x[j]! - m) * (x[j]! - m)
    mu := mu.set! j m
    sd := sd.set! j (Float.sqrt (v / nf))
  let zs : Array FloatArray := xs.map fun x => Id.run do
    let mut z := x
    for j in [1:dim] do
      z := z.set! j (if sd[j]! < 1e-9 then 0 else (x[j]! - mu[j]!) / sd[j]!)
    return z
  let mut beta := Array.replicate dim 0.0
  for _ in [0:iters] do
    let mut H := Array.replicate (dim * dim) 0.0
    let mut grad := Array.replicate dim 0.0
    for i in [0:n] do
      let z := zs[i]!
      let mut eta := 0.0
      for j in [0:dim] do eta := eta + beta[j]! * z[j]!
      let p := sigmoid eta
      let w := p * (1 - p)
      let r := ys[i]! - p
      for j in [0:dim] do
        let zj := z[j]!
        grad := grad.set! j (grad[j]! + r * zj)
        let wz := w * zj
        for k in [j:dim] do
          H := H.set! (j * dim + k) (H[j * dim + k]! + wz * z[k]!)
    for j in [0:dim] do
      for k in [0:j] do
        H := H.set! (j * dim + k) H[k * dim + j]!
    for j in [1:dim] do
      H := H.set! (j * dim + j) (H[j * dim + j]! + lam)
      grad := grad.set! j (grad[j]! - lam * beta[j]!)
    let d := solve dim H grad
    for j in [0:dim] do
      beta := beta.set! j (beta[j]! + d[j]!)
  -- 换回原始特征
  let mut theta := Array.replicate dim 0.0
  let mut c := beta[0]!
  for j in [1:dim] do
    if sd[j]! ≥ 1e-9 then
      theta := theta.set! j (beta[j]! / sd[j]!)
      c := c - beta[j]! * mu[j]! / sd[j]!
  theta := theta.set! 0 c
  return (theta, beta)

def dotF (θ : Array Float) (x : FloatArray) : Float := Id.run do
  let mut acc := 0.0
  for i in [0:min θ.size x.size] do acc := acc + θ[i]! * x[i]!
  return acc

/-- 对数损失和准确率 -/
def metrics (θ : Array Float) (xs : Array FloatArray) (ys : Array Float) : Float × Float := Id.run do
  let mut ll := 0.0
  let mut ok := 0.0
  for i in [0:xs.size] do
    let p := min (1 - 1e-12) (max 1e-12 (sigmoid (dotF θ xs[i]!)))
    let y := ys[i]!
    ll := ll - (y * Float.log p + (1 - y) * Float.log (1 - p))
    if (p > 0.5 && y > 0.5) || (p < 0.5 && y < 0.5) then ok := ok + 1
    else if y == 0.5 then ok := ok + 0.5
  let n := xs.size.toFloat
  return (ll / n, ok / n)

def fmt (x : Float) : String :=
  let t := (x * 1000).round
  let s := if t < 0 then "-" else ""
  let a := t.abs.toUInt64.toNat
  s!"{s}{a / 1000}.{toString (1000 + a % 1000) |>.drop 1}"

def main (args : List String) : IO Unit := do
  let ag := (args.head? >>= agentOf).getD { level := .search }
  let n := ((args.drop 1).head? >>= String.toNat?).getD 100
  let seed := ((args.drop 2).head? >>= String.toNat?).getD 5000
  let lam := (((args.drop 3).head? >>= String.toNat?).getD 1000).toFloat / 1000
  -- `global`：只学「原来的局面分」的倍数和全局特征（回合、斩杀线、曲线、牌库、生命×回合），别的特征不用
  let onlyGlobal := (args.drop 4).head? == some "global"
  let keep (j : Nat) : Bool := !onlyGlobal || j == 0 || j ≥ 23
  let out ← IO.getStdout
  let ds := allDecks
  -- 1. 自我对战
  let jobs := ds.zipIdx.flatMap fun (a, i) => ds.zipIdx.map fun (b, j) =>
    Task.spawn fun _ => Id.run do
      let mut g : Rng := ⟨UInt64.ofNat (seed * 100 + i * 10 + j)⟩
      let mut res : Array (Bool × Array Sample × Result) := #[]
      for k in [0:2 * n] do
        let (r, g') := g.next
        g := g'
        -- 先手、后手轮流
        let (smp, out) := if k % 2 == 0 then gameSamples ⟨r⟩ i j a b ag ag else gameSamples ⟨r⟩ j i b a ag ag
        res := res.push (k % 5 == 0, smp, out)
      return res
  let mut train : Array (Array (Array FloatArray × Array Float × Array Float)) :=
    Array.replicate ds.length (Array.replicate 2 (#[], #[], #[]))
  let mut test := train
  let mut games := 0
  for job in jobs do
    for (isTest, smp, r) in job.get do
      games := games + 1
      for x in smp do
        let y := label x.first r
        let add (t : Array (Array (Array FloatArray × Array Float × Array Float))) :=
          t.modify x.deck fun row => row.modify x.phase fun (xs, ys, bs) => (xs.push x.x, ys.push y, bs.push x.base)
        if isTest then test := add test else train := add train
  out.putStrLn s!"{games} 局；正则化系数 {fmt lam}"
  out.flush
  -- 2. 每套牌、每种时刻做逻辑回归（并行）
  let dim := nFeatures
  let fits := (List.range ds.length).flatMap fun d => [0, 1].map fun ph =>
    (d, ph, Task.spawn fun _ =>
      let (xs, ys, bs) := train[d]![ph]!
      let xs : Array FloatArray := xs.map fun (x : FloatArray) => Id.run do
        let mut z : FloatArray := x
        for j in [0:dim] do
          if !keep j then z := z.set! j 0
        return z
      let (θ, β) := fitLogistic xs ys dim lam
      -- 对比：只用原来的局面分
      let bx := bs.map fun b => (⟨#[1, b / 100]⟩ : FloatArray)
      let (θb, _) := fitLogistic bx ys 2 0
      (θ, β, θb))
  let mut models : Array (Array Int × Array Int) := Array.replicate ds.length (#[], #[])
  for (d, ph, job) in fits do
    let (θ, β, θb) := job.get
    let (txs, tys, tbs) := test[d]![ph]!
    let (ll, acc) := metrics θ txs tys
    let (llb, accb) := metrics θb (tbs.map fun b => (⟨#[1, b / 100]⟩ : FloatArray)) tys
    let (trx, try_, _) := train[d]![ph]!
    let (lltr, _) := metrics θ trx try_
    let name := (ds[d]?.map (·.name)).getD "?"
    out.putStrLn s!"{name}（{if ph == 0 then "自己刚打完" else "对手刚打完"}）：训练 {trx.size} 条，测试 {txs.size} 条；测试集对数损失 {fmt ll}（训练集 {fmt lltr}），准确率 {fmt acc}；只用局面分：{fmt llb}，{fmt accb}"
    -- 标准化之后最重要的几个特征
    let ranked := ((List.range dim).drop 1).map (fun j => (j, β[j]!)) |>.mergeSort (fun a b => a.2.abs ≥ b.2.abs)
    out.putStrLn ("    " ++ ", ".intercalate ((ranked.take 8).map fun (j, b) =>
      s!"{(featureNames[j]?).getD "?"} {fmt b}"))
    out.flush
    let ints := θ.map fun v => (v * 1000000).round.toInt64.toInt
    models := models.modify d fun (e, s) => if ph == 0 then (ints, s) else (e, ints)
  out.putStrLn "def learnedModels : List (String × ValueModel) :="
  for (d, (e, s)) in models.zipIdx.map (fun (m, i) => (i, m)) do
    let name := (ds[d]?.map (·.name)).getD "?"
    let pre := if d == 0 then "  [ " else "    "
    let post := if d + 1 == ds.length then " ]" else ","
    out.putStrLn (s!"{pre}(\"{name}\", \{ atEnd := #{e.toList}, atStart := #{s.toList} })" ++ post)
