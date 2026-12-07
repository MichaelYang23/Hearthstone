import Hearthstone.Agents

/-!
从自我对战学每套牌的胜率（第五步，见 `Value.lean`）：
`lake exe learn [AI] [每一对牌组每种先后手的局数] [随机种子] [正则化系数×1000] [选项……]`。
选项：
* `global`：只学「原来的局面分」的倍数和全局特征（`ValueModels.lean` 里的 `learnedModels` 就是这样学的）；
* `life`：在 `global` 的基础上再学双方的生命值（分段）；
* `signs`：系数有符号约束（`Value.lean` 的 `featureSigns`：对手的生命越少、我的伤害越多……胜率都不会更低），
  投影牛顿法；
* `turns=N`：每局最多 `N` 个回合（默认 89，`Sim.turnCap`；`ValueModels.lean` 里的系数都是在 60 个回合的上限下学的，
  要重现就加 `turns=60`）；
* `matchup`：再按对手的卡组分开学（`matchupModels`）。每一对「自己的卡组，对手的卡组」的数据只有每套牌的八分之一，
  所以往每套牌的系数收缩：在标准化的特征上，罚 `λ · |β − β₀|²`（`β₀` 是同一批数据上这套牌的系数，常数项也罚），
  相当于以 `β₀` 为中心的正态先验。`λ` 从几个值里按测试集的对数损失挑。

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
  /-- 对手用的牌组 -/
  opp : Nat
  /-- 0：自己刚打完一回合；1：对手刚打完一回合 -/
  phase : Nat
  /-- 这一方是不是先手 -/
  first : Bool
  x : FloatArray
  /-- 原来的局面分（默认权重），用来对比 -/
  base : Float

/-- 打一局，记下每个回合结束时的样本和结果 -/
def gameSamples (g : Rng) (ia ib : Nat) (a b : Deck) (aa ab : Agent) (turns : Nat := turnCap) :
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
          let acc := acc.push { deck := im, opp := io, phase := 0, first := first, x := features s.me s.opp,
                                base := Float.ofInt (score w s) }
          let acc := acc.push { deck := io, opp := im, phase := 1, first := !first, x := features s.opp s.me,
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

/-- 标准化：第 0 个特征是常数 1，不动；其余减去平均值、除以标准差（标准差是 0 的特征变成 0） -/
def standardize (xs : Array FloatArray) (dim : Nat) : Array Float × Array Float := Id.run do
  let nf := xs.size.toFloat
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
  return (mu, sd)

def applyStd (mu sd : Array Float) (dim : Nat) (x : FloatArray) : FloatArray := Id.run do
  let mut z : FloatArray := x
  for j in [1:dim] do
    z := z.set! j (if sd[j]! < 1e-9 then 0 else (x[j]! - mu[j]!) / sd[j]!)
  return z

/-- 罚过的对数似然：`Σ (y log p + (1 − y) log (1 − p)) − lam/2 · |β − β₀|²`（`bias` 为假时常数项不罚） -/
def objective (zs : Array FloatArray) (ys : Array Float) (dim : Nat) (lam : Float) (β₀ beta : Array Float)
    (bias : Bool) : Float := Id.run do
  let mut acc := 0.0
  for i in [0:zs.size] do
    let z := zs[i]!
    let mut eta := 0.0
    for j in [0:dim] do eta := eta + beta[j]! * z[j]!
    let p := min (1 - 1e-15) (max 1e-15 (sigmoid eta))
    acc := acc + ys[i]! * Float.log p + (1 - ys[i]!) * Float.log (1 - p)
  for j in [(if bias then 0 else 1):dim] do
    acc := acc - lam / 2 * (beta[j]! - β₀[j]!) * (beta[j]! - β₀[j]!)
  return acc

/-- 把符号不对的系数改成 0（`signs` 是空的就不限制） -/
def project (signs : Array Int) (beta : Array Float) : Array Float :=
  if signs.isEmpty then beta
  else beta.zipIdx.map fun (b, j) =>
    let sg := signs[j]!
    if (sg > 0 && b < 0) || (sg < 0 && b > 0) then 0 else b

/-- 标准化的特征上的逻辑回归，牛顿法迭代 `iters` 次，罚 `lam · |β − β₀|²`（`bias` 为假时常数项不罚）。
牛顿的一步要是让目标明显变差（数据几乎可分、罚得很轻的时候会这样），就把步长减半，直到不变差为止。
`signs` 不是空的时候，系数有符号约束（`featureSigns`；标准差是正的，所以标准化前后符号一样），
用**投影牛顿法**（Bertsekas 1982）：已经在边界 0 上、梯度又往外推的系数固定不动，其余的走牛顿的一步，
再把越界的系数投影回 0。目标是凹的、约束是凸的，所以收敛到的就是带约束的最优解。 -/
def fitStd (zs : Array FloatArray) (ys : Array Float) (dim : Nat) (lam : Float) (β₀ : Array Float)
    (bias : Bool) (iters : Nat := 12) (signs : Array Int := #[]) : Array Float := Id.run do
  let mut beta := project signs β₀
  for _ in [0:iters] do
    let mut H := Array.replicate (dim * dim) 0.0
    let mut grad := Array.replicate dim 0.0
    for i in [0:zs.size] do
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
    for j in [(if bias then 0 else 1):dim] do
      H := H.set! (j * dim + j) (H[j * dim + j]! + lam)
      grad := grad.set! j (grad[j]! - lam * (beta[j]! - β₀[j]!))
    -- 在边界上、梯度往外推的系数这一步不动：对应的行和列换成单位矩阵，梯度换成 0
    if !signs.isEmpty then
      for j in [0:dim] do
        let sg := signs[j]!
        if sg != 0 && beta[j]! == 0 && grad[j]! * Float.ofInt sg ≤ 0 then
          for k in [0:dim] do
            H := H.set! (j * dim + k) (if j == k then 1 else 0)
            H := H.set! (k * dim + j) (if j == k then 1 else 0)
          grad := grad.set! j 0
    let d := solve dim H grad
    let cur := objective zs ys dim lam β₀ beta bias
    let mut step := 1.0
    for _ in [0:30] do
      let cand := project signs ((List.range dim).toArray.map fun j => beta[j]! + step * d[j]!)
      -- 浮点误差：收敛以后目标几乎不变，差一点点不算变差
      if objective zs ys dim lam β₀ cand bias ≥ cur - 1e-9 * (cur.abs + 1) then
        beta := cand
        break
      step := step / 2
  return beta

/-- 标准化的特征上的系数换回原始特征上的系数 -/
def unstd (mu sd beta : Array Float) (dim : Nat) : Array Float := Id.run do
  let mut theta := Array.replicate dim 0.0
  let mut c := beta[0]!
  for j in [1:dim] do
    if sd[j]! ≥ 1e-9 then
      theta := theta.set! j (beta[j]! / sd[j]!)
      c := c - beta[j]! * mu[j]! / sd[j]!
  theta := theta.set! 0 c
  return theta

/-- 逻辑回归：`xs` 的第 0 个特征是常数 1。特征先标准化，牛顿法，L2 正则（常数项不正则）。
返回原始特征（没有标准化的）上的系数，和标准化特征上的系数（用来比较各个特征的重要性）。 -/
def fitLogistic (xs : Array FloatArray) (ys : Array Float) (dim : Nat) (lam : Float) (iters : Nat := 12) :
    Array Float × Array Float :=
  let (mu, sd) := standardize xs dim
  let beta := fitStd (xs.map (applyStd mu sd dim)) ys dim lam (Array.replicate dim 0.0) false iters
  (unstd mu sd beta dim, beta)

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

/-- 一组样本：特征、标签、原来的局面分、对手的卡组 -/
structure Data where
  xs : Array FloatArray := #[]
  ys : Array Float := #[]
  bs : Array Float := #[]
  os : Array Nat := #[]
  deriving Inhabited

def Data.add (d : Data) (x : FloatArray) (y b : Float) (o : Nat) : Data :=
  { xs := d.xs.push x, ys := d.ys.push y, bs := d.bs.push b, os := d.os.push o }

/-- 只留对手用第 `o` 套牌的样本 -/
def Data.vs (d : Data) (o : Nat) : Data := Id.run do
  let mut r : Data := {}
  for i in [0:d.xs.size] do
    if d.os[i]! == o then r := r.add d.xs[i]! d.ys[i]! d.bs[i]! o
  return r

def toInts (θ : Array Float) : Array Int := θ.map fun v => (v * 1000000).round.toInt64.toInt

def main (args : List String) : IO Unit := do
  let (cap, args) := turnsArg args
  let ag := (args.head? >>= agentOf).getD { level := .search }
  let n := ((args.drop 1).head? >>= String.toNat?).getD 100
  let seed := ((args.drop 2).head? >>= String.toNat?).getD 5000
  let lam := (((args.drop 3).head? >>= String.toNat?).getD 1000).toFloat / 1000
  let opts := args.drop 4
  -- `global`：只学「原来的局面分」的倍数和全局特征（回合、斩杀线、曲线、牌库、生命×回合），别的特征不用；
  -- `life`：再加上双方的生命值
  let life := opts.contains "life"
  let onlyGlobal := opts.contains "global" || life
  let matchup := opts.contains "matchup"
  let keep (j : Nat) : Bool := !onlyGlobal || j == 0 || j ≥ 23 || (life && 17 ≤ j && j ≤ 22)
  -- `signs`：系数有符号约束（`featureSigns`）
  let signs := if opts.contains "signs" then featureSigns else #[]
  let iters := if signs.isEmpty then 12 else 30
  let out ← IO.getStdout
  let ds := allDecks
  let nd := ds.length
  -- 1. 自我对战
  let jobs := ds.zipIdx.flatMap fun (a, i) => ds.zipIdx.map fun (b, j) =>
    Task.spawn fun _ => Id.run do
      let mut g : Rng := ⟨UInt64.ofNat (seed * 100 + i * 10 + j)⟩
      let mut res : Array (Bool × Array Sample × Result) := #[]
      for k in [0:2 * n] do
        let (r, g') := g.next
        g := g'
        -- 先手、后手轮流
        let (smp, out) := if k % 2 == 0 then gameSamples ⟨r⟩ i j a b ag ag cap else gameSamples ⟨r⟩ j i b a ag ag cap
        res := res.push (k % 5 == 0, smp, out)
      return res
  let mut train : Array (Array Data) := Array.replicate nd (Array.replicate 2 {})
  let mut test := train
  let mut games := 0
  let dim := nFeatures
  let mask (x : FloatArray) : FloatArray := Id.run do
    let mut z : FloatArray := x
    for j in [0:dim] do
      if !keep j then z := z.set! j 0
    return z
  for job in jobs do
    for (isTest, smp, r) in job.get do
      games := games + 1
      for x in smp do
        let y := label x.first r
        let add (t : Array (Array Data)) :=
          t.modify x.deck fun row => row.modify x.phase fun d => d.add (mask x.x) y x.base x.opp
        if isTest then test := add test else train := add train
  out.putStrLn s!"{games} 局；正则化系数 {fmt lam}"
  out.flush
  -- 2. 每套牌、每种时刻做逻辑回归（并行）
  let fits := (List.range nd).flatMap fun d => [0, 1].map fun ph =>
    (d, ph, Task.spawn fun _ =>
      let D := train[d]![ph]!
      let (mu, sd) := standardize D.xs dim
      let β := fitStd (D.xs.map (applyStd mu sd dim)) D.ys dim lam (Array.replicate dim 0.0) false iters signs
      -- 对比：只用原来的局面分
      let bx := D.bs.map fun b => (⟨#[1, b / 100]⟩ : FloatArray)
      let (θb, _) := fitLogistic bx D.ys 2 0
      (mu, sd, β, unstd mu sd β dim, θb))
  let mut models : Array (Array Int × Array Int) := Array.replicate nd (#[], #[])
  let mut stds : Array (Array (Array Float × Array Float × Array Float)) := Array.replicate nd #[]
  for (d, ph, job) in fits do
    let (mu, sd, β, θ, θb) := job.get
    stds := stds.modify d (·.push (mu, sd, β))
    let T := test[d]![ph]!
    let (ll, acc) := metrics θ T.xs T.ys
    let (llb, accb) := metrics θb (T.bs.map fun b => (⟨#[1, b / 100]⟩ : FloatArray)) T.ys
    let D := train[d]![ph]!
    let (lltr, _) := metrics θ D.xs D.ys
    let name := (ds[d]?.map (·.name)).getD "?"
    out.putStrLn s!"{name}（{if ph == 0 then "自己刚打完" else "对手刚打完"}）：训练 {D.xs.size} 条，测试 {T.xs.size} 条；测试集对数损失 {fmt ll}（训练集 {fmt lltr}），准确率 {fmt acc}；只用局面分：{fmt llb}，{fmt accb}"
    -- 标准化之后最重要的几个特征
    let ranked := ((List.range dim).drop 1).map (fun j => (j, β[j]!)) |>.mergeSort (fun a b => a.2.abs ≥ b.2.abs)
    out.putStrLn ("    " ++ ", ".intercalate ((ranked.take 8).map fun (j, b) =>
      s!"{(featureNames[j]?).getD "?"} {fmt b}"))
    out.flush
    models := models.modify d fun (e, s) => if ph == 0 then (toInts θ, s) else (e, toInts θ)
  let deckName (d : Nat) : String := (ds[d]?.map (·.name)).getD "?"
  let showModels (defName : String) := do
    out.putStrLn s!"def {defName} : List (String × ValueModel) :="
    for (d, (e, s)) in models.zipIdx.map (fun (m, i) => (i, m)) do
      let pre := if d == 0 then "  [ " else "    "
      let post := if d + 1 == nd then " ]" else ","
      out.putStrLn (s!"{pre}(\"{deckName d}\", \{ atEnd := #{e.toList}, atStart := #{s.toList} })" ++ post)
  if !matchup then
    showModels "learnedModels"
    return
  -- 3. 按对手的卡组分开学：往每套牌的系数收缩，`λ` 按测试集挑
  let lams : List Float := [0, 3, 10, 30, 100, 300, 1000, 3000]
  let cells := (List.range nd).flatMap fun d => [0, 1].flatMap fun ph => (List.range nd).map fun o =>
    (d, ph, o, Task.spawn fun _ =>
      let (mu, sd, β₀) := stds[d]![ph]!
      let D := train[d]![ph]!.vs o
      let T := test[d]![ph]!.vs o
      let zs := D.xs.map (applyStd mu sd dim)
      lams.map fun l =>
        let β := fitStd zs D.ys dim l β₀ true iters signs
        let θ := unstd mu sd β dim
        let (ll, _) := metrics θ T.xs T.ys
        (β, θ, ll * T.xs.size.toFloat, T.xs.size))
  let results := cells.map fun (d, ph, o, job) => (d, ph, o, job.get)
  -- 每个 `λ` 在所有组合上的测试集对数损失（按样本数加权平均），和只按自己的卡组学的对比
  let mut baseLL := 0.0
  let mut total := 0
  for d in [0:nd] do
    for ph in [0:2] do
      let T := test[d]![ph]!
      let (mu, sd, β) := stds[d]![ph]!
      let (ll, _) := metrics (unstd mu sd β dim) T.xs T.ys
      baseLL := baseLL + ll * T.xs.size.toFloat
      total := total + T.xs.size
  out.putStrLn s!"只按自己的卡组学：测试集对数损失 {fmt (baseLL / total.toFloat)}"
  let mut bestL := 0
  let mut bestLL := 0.0
  for (l, k) in lams.zipIdx do
    let s := (results.map fun (_, _, _, r) => (r[k]!.2.2.1)).foldl (· + ·) 0.0
    out.putStrLn s!"按对手的卡组分开学，λ = {fmt l}：测试集对数损失 {fmt (s / total.toFloat)}"
    if k == 0 || s < bestLL then
      bestL := k
      bestLL := s
  out.putStrLn s!"用 λ = {fmt lams[bestL]!}"
  -- 和每套牌的系数差得最多的几个特征（自己刚打完一回合时）
  for (d, ph, o, r) in results do
    if ph == 0 then
      let (_, _, β₀) := stds[d]![0]!
      let β := r[bestL]!.1
      let ranked := (List.range dim).map (fun j => (j, β[j]! - β₀[j]!)) |>.mergeSort (fun a b => a.2.abs ≥ b.2.abs)
      out.putStrLn (s!"  {deckName d} 对 {deckName o}：" ++ ", ".intercalate ((ranked.take 4).map fun (j, b) =>
        s!"{(featureNames[j]?).getD "?"} {fmt b}"))
  showModels "matchupBase"
  out.putStrLn "set_option maxRecDepth 100000 in"
  out.putStrLn "def matchupModels : List ((String × String) × ValueModel) :="
  let mut first := true
  for d in [0:nd] do
    for o in [0:nd] do
      let pick (ph : Nat) : Array Int :=
        match results.find? (fun (d', ph', o', _) => d' == d && ph' == ph && o' == o) with
        | some (_, _, _, r) => toInts r[bestL]!.2.1
        | none => #[]
      let pre := if first then "  [ " else "    "
      let post := if d + 1 == nd && o + 1 == nd then " ]" else ","
      out.putStrLn (s!"{pre}((\"{deckName d}\", \"{deckName o}\"), \{ atEnd := #{(pick 0).toList}, atStart := #{(pick 1).toList} })" ++ post)
      first := false
