import Hearthstone.Agents

/-!
从自我对战学每套牌的胜率（第五步，见 `Value.lean`）：
`lake exe learn [AI] [每一对牌组每种先后手的局数] [随机种子] [正则化系数×1000] [选项……]`。
选项：
* `global`：只学「原来的局面分」的倍数和全局特征（`ValueModels.lean` 里的 `learnedModels` 就是这样学的）；
* `life`：在 `global` 的基础上再学双方的生命值（分段）；
* `signs`：系数有符号约束（`Value.lean` 的 `featureSigns`：对手的生命越少、我的伤害越多……胜率都不会更低），
  投影牛顿法；
* `turns=N`：每局最多 `N` 个回合（默认 89，`Sim.turnCap`；`learnedModels`、`signedBase`、`signedModels`
  是在 60 个回合的上限下学的，要重现就加 `turns=60`）；
* `matchup`：再按对手的卡组分开学（`matchupModels`）。每一对「自己的卡组，对手的卡组」的数据只有每套牌的八分之一，
  所以往每套牌的系数收缩：在标准化的特征上，罚 `λ · |β − β₀|²`（`β₀` 是同一批数据上这套牌的系数，常数项也罚），
  相当于以 `β₀` 为中心的正态先验。`λ` 从几个值里按测试集的对数损失挑。
* `paired`：**成对的对局**（`pairedMain`，`ValueModels.lean` 的 `pairedModels`、`pairedFull`、`pairedBase`）。
  每局里轮到一方时，以 1/2 的概率（找到斩杀时不做）从这里分成两支：a 按搜索排第 1 的方案打（和这一局本来的打法一样），
  b 随机换成排第 2 到第 8 的方案；两支用同一串随机数各自打到结束（共同随机数），
  记下两支在「回合结束」和「对手的下一回合结束」时特征的差。用两支结果的差学特征差的系数：
  `P(a 比 b 好) = σ(θ·(x_a − x_b))`，标签是 `(1 + y_a − y_b) / 2`（成对的逻辑回归，Bradley–Terry 模型）；
  特征按差的均方根缩放，L2 正则的系数从几个值里按测试集的成对对数损失挑。
  成对的数据只定方向，最后用普通的样本按「最后赢没赢」学 `y ≈ σ(c + k·θ·x)`，系数取 `kθ`，常数项取 `c`。
  同一批对局的普通样本只按结果学一次（`pairedBase`）作对照。
* `pool=16`（和 `paired` 一起用）：用十六套牌（`Sim.lean` 的 `pool16`，扩卡池），存的系数也有十六套牌的。
* `vs=对手`（和 `paired` 一起用）：**剥削者**，学专打一个固定对手的胜率。每一对牌组里 AI 用第 `i` 套牌、
  对手（比如 `pfull-look`）用第 `j` 套牌，只有 AI 这一方分支、记样本，两支的后续对局里对手照常用固定的打法。
  输出 `exploitBase`、`exploitModels`、`exploitFull`（`ValueModels.lean`）。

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
  /-- 特权特征（`privFeatures`，只在 `priv` 时记，否则是空的） -/
  px : FloatArray := .empty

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

/-! ## 成对的对局

从同一个局面出发，AI 自己的打法（a）和另一个候选打法（b）各打到底。两边从分开的那一刻起用同一串随机数，
牌库的顺序也一样，所以结果的差别主要来自这一回合打法的不同，而不是发牌的好坏。
这样的数据回答的是「把局面改成这样，会不会更容易赢」，正是搜索在做的比较；
只用最后赢没赢学（上面的 `gameSamples`）回答的是「什么样的局面最后赢了」，里面有和打法无关的相关性。 -/

/-- 一条成对的数据 -/
structure PairSample where
  deck : Nat
  opp : Nat
  /-- 0：这一回合结束时的特征；1：对手打完下一回合时的特征（都从这一方的角度） -/
  phase : Nat
  /-- `x_a − x_b` -/
  dx : FloatArray
  /-- 两种打法的结果（这一方赢 1，平 1/2，输 0） -/
  ya : Float
  yb : Float
  /-- 特权标签用（`priv`）：两个分支在对手打完分开以后的第 `h` 个回合时（`h` 是 2、4），这一方的特征接着特权特征；
  那时已经分出胜负就是 `none` -/
  ha : Array (Option FloatArray) := #[]
  hb : Array (Option FloatArray) := #[]

/-- 从局面 `s` 接着打到底（`first`：轮到的是不是先手；`a`、`b` 是先手、后手的牌组，`aa`、`ab` 是先手、后手的 AI），
最多再打 `t` 个回合。和 `game` 的循环一样。 -/
def playOut (a b : Deck) (aa ab : Agent) : Nat → Rng → State → Bool → Result
  | 0, _, _, _ => .draw
  | t + 1, g, s, first =>
    match resultOf s first with
    | some r => r
    | none =>
      let (s, g, _) := if first then aa.turn a b g s else ab.turn b a g s
      match resultOf s first with
      | some r => r
      | none => playOut a b aa ab t g s.endTurn (!first)

def catF (x y : FloatArray) : FloatArray := ⟨x.data ++ y.data⟩

/-- 和 `playOut` 一样打到底（随机数也一样用），同时记下特权标签要用的局面：分开的那一方是先手时 `pFirst` 为真；
`k` 是分开以后对手已经打完的回合数，对手打完第 `h` 个回合（`h` 在 `hs` 里）时，
记下分开的那一方的特征和特权特征（都从这一方的角度，和「对手刚打完」的样本一样）。 -/
def playOutH (a b : Deck) (aa ab : Agent) (pFirst : Bool) (hs : List Nat) :
    Nat → Nat → Rng → State → Bool → Array (Nat × FloatArray) → Result × Array (Nat × FloatArray)
  | 0, _, _, _, _, acc => (.draw, acc)
  | t + 1, k, g, s, first, acc =>
    match resultOf s first with
    | some r => (r, acc)
    | none =>
      let (s, g, _) := if first then aa.turn a b g s else ab.turn b a g s
      match resultOf s first with
      | some r => (r, acc)
      | none =>
        let (k, acc) := if first != pFirst then
            (k + 1, if hs.contains (k + 1) then acc.push (k + 1, catF (features s.opp s.me) (privFeatures s.opp s.me))
                    else acc)
          else (k, acc)
        playOutH a b aa ab pFirst hs t k g s.endTurn (!first) acc

/-- 一个分支：这一回合先执行计划 `plan`（执行到有随机的动作时，和整回合搜索 AI 一样看到结果再重新搜索），
再打到底；这一回合以后最多再打 `t` 个回合。返回（这一回合结束时的特征，对手打完下一回合时的特征，结果），
那时已经分出胜负就没有特征。`plan` 是搜索的第一名时，这就是 AI 自己的打法，和 `game` 打出来的完全一样。 -/
def branch (a b : Deck) (aa ab : Agent) (ev : Eval) (plan : List Action) (t : Nat) (g : Rng) (s : State)
    (first : Bool) (hs : List Nat := []) :
    Option FloatArray × Option FloatArray × Result × Array (Option FloatArray) :=
  let ag := if first then aa else ab
  let none' : Array (Option FloatArray) := hs.toArray.map fun _ => none
  let (s, g, _, again) := execPlan ev plan g s []
  let (s, g) := if again then (let (s, g, _) := searchTurn ev ag.cfg 19 g s; (s, g)) else (s, g)
  match resultOf s first with
  | some r => (none, none, r, none')
  | none =>
    let xEnd := features s.me s.opp
    match t with
    | 0 => (some xEnd, none, .draw, none')
    | t + 1 =>
      let s := s.endTurn
      match resultOf s (!first) with
      | some r => (some xEnd, none, r, none')
      | none =>
        let (s, g, _) := if first then ab.turn b a g s else aa.turn a b g s
        match resultOf s (!first) with
        | some r => (some xEnd, none, r, none')
        | none =>
          let (r, acc) := playOutH a b aa ab first hs t 1 g s.endTurn first #[]
          (some xEnd, some (features s.opp s.me), r, hs.toArray.map fun h => (acc.find? (·.1 == h)).map (·.2))

/-- 打一局（先手 `aa`、后手 `ab`），记下和 `gameSamples` 一样的样本；`useFirst`、`useSecond` 为真的一方
每个回合以 1/2 的概率（随机数 `gb`，和对局的随机数分开）分出两个分支：搜索的第一名（AI 自己的打法）和
前 `keep` 名里随机的另一个，各打到底（这一方的 AI 必须是整回合搜索 AI）。样本也只记这一方（或两方）的。
自我对战时两方都是同一个 AI、都分支；学「专打某个 AI」时只有一方分支，另一方是固定的对手。
返回（样本，结果，成对的数据，分支 a 的结果和这一局对不上的次数——应该是 0）。 -/
def gamePairs (g gb : Rng) (ia ib : Nat) (a b : Deck) (aa ab : Agent) (turns keep : Nat)
    (useFirst useSecond : Bool := true) (hs : List Nat := []) :
    Array Sample × Result × Array PairSample × Nat :=
  let (s, g) := setup g a b
  let rec loop : Nat → Rng → Rng → State → Bool → Array Sample → Array (Bool × Result × Array PairSample) →
      Array Sample × Result × Array (Bool × Result × Array PairSample)
    | 0, _, _, _, _, acc, ps => (acc, .draw, ps)
    | t + 1, g, gb, s, first, acc, ps =>
      match resultOf s first with
      | some r => (acc, r, ps)
      | none =>
        let (me, op) := if first then (a, b) else (b, a)
        let (im, io) := if first then (ia, ib) else (ib, ia)
        let (u, gb) := gb.next
        let (v, gb) := gb.next
        let ag := if first then aa else ab
        let use := if first then useFirst else useSecond
        let ps :=
          if use && u % 2 == 0 && (findLethalAI s).isNone then
            let ev := ag.evalFor me op
            let (cands, g1) := searchPlans ev ag.cfg keep g s
            if cands.size < 2 then ps
            else
              let j := 1 + (v % (cands.size - 1).toUInt64).toNat
              let (ea, sa, ra, ha) := branch a b aa ab ev cands[0]!.1 t g1 s first hs
              let (eb, sb, rb, hb) := branch a b aa ab ev cands[j]!.1 t g1 s first hs
              let ya := label first ra
              let yb := label first rb
              let mk (ph : Nat) (xa xb : FloatArray) : PairSample :=
                { deck := im, opp := io, phase := ph, dx := ⟨(xa.toList.zip xb.toList).toArray.map fun (p, q) => p - q⟩,
                  ya := ya, yb := yb, ha := ha, hb := hb }
              let new : Array PairSample :=
                (match ea, eb with | some xa, some xb => #[mk 0 xa xb] | _, _ => #[]) ++
                (match sa, sb with | some xa, some xb => #[mk 1 xa xb] | _, _ => #[])
              ps.push (first, ra, new)
          else ps
        let (s, g, _) := ag.turn me op g s
        match resultOf s first with
        | some r => (acc, r, ps)
        | none =>
          let w : Weights := {}
          let priv := !hs.isEmpty
          let acc := if use then acc.push { deck := im, opp := io, phase := 0, first := first,
                                            x := features s.me s.opp, base := Float.ofInt (score w s),
                                            px := if priv then privFeatures s.me s.opp else .empty } else acc
          let acc := if (if first then useSecond else useFirst) then
              acc.push { deck := io, opp := im, phase := 1, first := !first, x := features s.opp s.me,
                         base := Float.ofInt (scoreOpp w s),
                         px := if priv then privFeatures s.opp s.me else .empty } else acc
          loop t g gb s.endTurn (!first) acc ps
  let (acc, r, ps) := loop turns g gb s true #[] #[]
  -- 分支 a 就是 AI 自己的打法，结果应该和这一局一样
  let bad := (ps.filter fun (f, ra, _) => label f ra != label f r).size
  (acc, r, ps.flatMap (·.2.2), bad)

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

/-! ## 用成对的数据学

模型还是 `V = σ(β · x)`。两种打法从同一个局面出发，`P(a 比 b 好) = σ(θ · (x_a − x_b))`（Bradley–Terry 模型，
常数项和两边一样的特征都消掉了），标签是 `(1 + y_a − y_b) / 2`：a 赢 b 输是 1，两边结果一样是 1/2。
特征按差的均方根缩放，罚 `λ|θ|²`，`λ` 按测试集（局号除以 5 余 0 的对局）挑。
`θ` 只决定局面的先后；最后在普通的样本上做一维的逻辑回归 `y ~ c + k · (θ · x)`，换算成胜率（`β = k θ`，常数项 `c`）。 -/

/-- 成对的数据的缩放：每个特征之差的均方根（第 0 个是 1） -/
def pairScale (dxs : Array FloatArray) (dim : Nat) : Array Float := Id.run do
  let nf := dxs.size.toFloat
  let mut sc := Array.replicate dim 1.0
  for j in [1:dim] do
    let mut s := 0.0
    for x in dxs do s := s + x[j]! * x[j]!
    sc := sc.set! j (Float.sqrt (s / max nf 1))
  return sc

/-- 成对的数据上的逻辑回归：特征除以 `sc`，罚 `λ|θ − θ₀|²`（在缩放以后的尺度上，`θ₀` 是原始特征上的系数）。
返回原始特征上的 `θ`（常数项是 0） -/
def fitPairsWith (sc : Array Float) (dxs : Array FloatArray) (ts : Array Float) (dim : Nat) (lam : Float)
    (θ₀ : Array Float) : Array Float := Id.run do
  let zs := dxs.map fun x => Id.run do
    let mut z : FloatArray := x
    z := z.set! 0 0
    for j in [1:dim] do
      z := z.set! j (if sc[j]! < 1e-9 then 0 else x[j]! / sc[j]!)
    return z
  let β₀ : Array Float := (List.range dim).toArray.map fun j => if j == 0 || sc[j]! < 1e-9 then 0 else θ₀[j]! * sc[j]!
  let β := fitStd zs ts dim lam β₀ true
  return (List.range dim).toArray.map fun j => if j == 0 || sc[j]! < 1e-9 then 0 else β[j]! / sc[j]!

/-- 成对的数据上的逻辑回归：`dxs` 是特征之差，`ts` 是标签。返回原始特征上的 `θ`（常数项是 0） -/
def fitPairs (dxs : Array FloatArray) (ts : Array Float) (dim : Nat) (lam : Float) : Array Float :=
  fitPairsWith (pairScale dxs dim) dxs ts dim lam (Array.replicate dim 0.0)

/-- 成对的数据上的对数损失，和「结果不一样的对里，猜对哪边更好」的比例 -/
def pairMetrics (θ : Array Float) (dxs : Array FloatArray) (ts : Array Float) : Float × Float := Id.run do
  let mut ll := 0.0
  let mut ok := 0.0
  let mut m := 0.0
  for i in [0:dxs.size] do
    let e := dotF θ dxs[i]!
    let p := min (1 - 1e-12) (max 1e-12 (sigmoid e))
    let t := ts[i]!
    ll := ll - (t * Float.log p + (1 - t) * Float.log (1 - p))
    if t != 0.5 then
      m := m + 1
      if (e > 0 && t > 0.5) || (e < 0 && t < 0.5) then ok := ok + 1
      else if e == 0 then ok := ok + 0.5
  return (ll / max dxs.size.toFloat 1, ok / max m 1)

/-- 把成对的数据学出来的方向 `θ` 换算成胜率：在普通的样本上做一维的逻辑回归 `y ~ c + k (θ · x)`，返回 `k θ`（常数项换成 `c`） -/
def calibrate (D : Data) (θ : Array Float) : Array Float :=
  let zx := D.xs.map fun x => (⟨#[1, dotF θ x]⟩ : FloatArray)
  let (ck, _) := fitLogistic zx D.ys 2 0
  θ.zipIdx.map fun (v, j) => if j == 0 then ck[0]! else ck[1]! * v

/-- 一组成对的数据（`os` 是对手的卡组） -/
structure PData where
  dxs : Array FloatArray := #[]
  ts : Array Float := #[]
  os : Array Nat := #[]
  deriving Inhabited

/-- 只留对手用第 `o` 套牌的成对的数据 -/
def PData.vs (d : PData) (o : Nat) : PData := Id.run do
  let mut r : PData := {}
  for i in [0:d.dxs.size] do
    if d.os[i]! == o then r := { dxs := r.dxs.push d.dxs[i]!, ts := r.ts.push d.ts[i]!, os := r.os.push o }
  return r

/-- 一局成对的对局的记录：是不是测试集、普通的样本、结果、成对的样本、分支 a 和这一局对不上的次数 -/
abbrev GameRec := Bool × Array Sample × Result × Array PairSample × Nat

/-! ### 分段跑

一次跑太久时可以分段（`part=K/M dump=文件`）：第 `K` 段只打编号除以 `M` 余 `K` 的那些牌组组合（编号是 `8 i + j`），
把每局的记录原样存下来；最后用 `from=文件,文件,…` 把各段的记录按编号排好再学。每个牌组组合的随机数只和种子、`i`、`j` 有关，
所以结果和一次跑完的**一模一样**。浮点数按二进制位存，读回来不差一位。 -/

def encF (x : Float) : String := if x.toBits == 0 then "0" else toString x.toBits
def decF (s : String) : Float := Float.ofBits (s.toNat?.getD 0).toUInt64
def encArr (a : FloatArray) : String := " ".intercalate (a.data.toList.map encF)
def decArr (l : List String) : FloatArray := ⟨l.toArray.map decF⟩
def encRes : Result → String
  | .firstWins => "0" | .secondWins => "1" | .draw => "2"
def decRes : String → Result
  | "0" => .firstWins | "1" => .secondWins | _ => .draw
def encB (b : Bool) : String := if b then "1" else "0"

/-- 存一段的记录：第一行是 `H 种子 局数 回合上限 K M`，然后每个牌组组合一行 `J 编号`，接着它的每一局 -/
def writeRecs (path : String) (hdr : String) (recs : Array (Nat × Array GameRec)) : IO Unit := do
  IO.FS.withFile path .write fun h => do
    h.putStrLn hdr
    for (p, games) in recs do
      h.putStrLn s!"J {p}"
      for (isTest, smp, r, ps, bad) in games do
        h.putStrLn s!"G {encB isTest} {encRes r} {bad}"
        for x in smp do
          h.putStrLn s!"S {x.deck} {x.opp} {x.phase} {encB x.first} {encF x.base} {encArr x.x}"
          if x.px.size > 0 then h.putStrLn s!"X {encArr x.px}"
        for q in ps do
          h.putStrLn s!"P {q.deck} {q.opp} {q.phase} {encF q.ya} {encF q.yb} {encArr q.dx}"
          for (o, i) in q.ha.zipIdx do
            if let some z := o then h.putStrLn s!"Y 0 {i} {encArr z}"
          for (o, i) in q.hb.zipIdx do
            if let some z := o then h.putStrLn s!"Y 1 {i} {encArr z}"

/-- 读一段的记录（`writeRecs` 的反过来）；返回第一行和记录 -/
def readRecs (path : String) : IO (String × Array (Nat × Array GameRec)) := do
  let lines ← IO.FS.lines path
  let mut recs : Array (Nat × Array GameRec) := #[]
  let mut hdr := ""
  for line in lines do
    let w := (line.splitOn " ").filter (· != "")
    let nat (k : Nat) : Nat := ((w[k]?).bind String.toNat?).getD 0
    let upd (f : GameRec → GameRec) :=
      recs.modify (recs.size - 1) fun (p, gs) => (p, gs.modify (gs.size - 1) f)
    match w with
    | "H" :: _ => hdr := line
    | "J" :: _ => recs := recs.push (nat 1, #[])
    | "G" :: _ => recs := recs.modify (recs.size - 1) fun (p, gs) =>
        (p, gs.push (w[1]? == some "1", #[], decRes ((w[2]?).getD "2"), #[], nat 3))
    | "S" :: _ =>
      let s : Sample := { deck := nat 1, opp := nat 2, phase := nat 3, first := w[4]? == some "1",
                          base := decF ((w[5]?).getD "0"), x := decArr (w.drop 6) }
      recs := upd fun (t, smp, r, ps, b) => (t, smp.push s, r, ps, b)
    | "P" :: _ =>
      let q : PairSample := { deck := nat 1, opp := nat 2, phase := nat 3,
                              ya := decF ((w[4]?).getD "0"), yb := decF ((w[5]?).getD "0"), dx := decArr (w.drop 6) }
      recs := upd fun (t, smp, r, ps, b) => (t, smp, r, ps.push q, b)
    | "X" :: _ =>
      recs := upd fun (t, smp, r, ps, b) => (t, smp.modify (smp.size - 1) fun x => { x with px := decArr (w.drop 1) }, r, ps, b)
    | "Y" :: _ =>
      -- 第 `i` 个时刻的记录；前面没有记录的时刻是 `none`（那时已经分出胜负）
      let i := nat 2
      let put (a : Array (Option FloatArray)) : Array (Option FloatArray) :=
        (a ++ Array.replicate (i + 1 - min (i + 1) a.size) none).set! i (some (decArr (w.drop 3)))
      recs := upd fun (t, smp, r, ps, b) => (t, smp, r, ps.modify (ps.size - 1) fun q =>
        if w[1]? == some "0" then { q with ha := put q.ha } else { q with hb := put q.hb }, b)
    | _ => pure ()
  return (hdr, recs)

/-! ### 特权标签（`priv`）

模拟器知道对手的手牌和双方牌库的顺序；AI 打牌时看不到。这里只在**训练时**用它们：

1. **老师**：每套牌一个逻辑回归，特征是公开的特征（`features`）加上特权特征（`privFeatures`），
   在「对手刚打完」的普通样本上按最后赢没赢学。**交叉拟合**：训练的对局按 `(局号 / 2) % 2` 分成两半，
   一半的对局用另一半学的老师（老师没见过这一局）。
2. **往后看几轮的标签**：成对的数据里，两个分支各自往后打，到分开以后对手打完第 `h` 个回合（`h` = 2、4）时，
   用老师估这一方的胜率 `ŷ`，代替最后的结果（那时已经分出胜负就用结果）。标签是 `(1 + ŷ_a − ŷ_b) / 2`。
   这一回合打法不同带来的后果在两个分支里真的打了 `h` 轮，之后很多回合的运气（抽牌、随机效果）由老师求平均。
3. **对照**：同样的做法，老师只看公开的特征（「公开老师」），用来分开「特权信息」和「往后看几轮再估」各自的作用。

为什么不直接用老师给**同一时刻**的局面打标签：逻辑回归（不罚）的解满足 `Σ (y − p̂) x = 0`；
老师的特征包含学生的全部特征，所以 `Σ p̂_老师 x = Σ y x`，学生用老师的估计当标签解出来的系数和用结果学的**完全一样**
（罚得很轻时几乎一样；这里也报告这个检查）。特权信息要起作用，标签就得来自另一个时刻。

比较的办法：成对的数据的测试集上，和**真实的结果**比（对数损失、结果不一样的对里猜对的比例）。
用老师的标签学出来的方向尺度不一样，所以先在训练集上按真实的结果学一个倍数（方向不变），再算测试集上的对数损失。
`λ` 也按这个挑。 -/

/-- 一个特权标签的做法：老师（特权或公开）和往后看的回合数 -/
structure PrivVariant where
  name : String
  /-- 老师用不用特权特征 -/
  usePriv : Bool
  /-- `hs` 里的第几个时刻 -/
  hi : Nat

/-- 特权标签（见上）。`tdat[d][f]` 是第 `d` 套牌第 `f` 半训练对局里「对手刚打完」的样本（公开特征接着特权特征）和结果；
`ttest[d]` 是测试对局的；`hdat[d][ph]` 是训练对局里的成对的数据和它所在的那一半。 -/
def privFits (out : IO.FS.Stream) (nd dim : Nat) (lam : Float) (deckName : Nat → String) (hs : List Nat)
    (train : Array (Array Data)) (ptrain ptest : Array (Array PData))
    (tdat : Array (Array (Array FloatArray × Array Float))) (ttest : Array (Array FloatArray × Array Float))
    (hdat : Array (Array (Array PairSample × Array Nat))) (lams : List Float) (pfOrig : Array (Array (Array Float)))
    (save : Option String) : IO Unit := do
  let dimT := dim + nPriv
  let pub (z : FloatArray) : FloatArray := ⟨z.data.extract 0 dim⟩
  -- 1. 老师：每套牌、特权或公开、两半各一个（交叉拟合），再加一个用全部训练对局的（只用来报告）
  let teachers := (List.range nd).map fun d => (d, Task.spawn fun _ =>
    let fit (xs : Array FloatArray) (ys : Array Float) (usePriv : Bool) : Array Float :=
      if usePriv then (fitLogistic xs ys dimT lam).1 else (fitLogistic (xs.map pub) ys dim lam).1
    let (x0, y0) := tdat[d]![0]!
    let (x1, y1) := tdat[d]![1]!
    let xa := x0 ++ x1
    let ya := y0 ++ y1
    (#[fit x0 y0 true, fit x1 y1 true, fit xa ya true], #[fit x0 y0 false, fit x1 y1 false, fit xa ya false]))
  let teachers := teachers.toArray.map fun (_, t) => t.get
  out.putStrLn "特权标签：老师（「对手刚打完」的普通样本，按最后赢没赢学；测试集对数损失）"
  let mut sPriv := 0.0
  let mut sPub := 0.0
  let mut nT := 0
  for d in [0:nd] do
    let (tx, ty) := ttest[d]!
    let (tp, tq) := teachers[d]!
    let (lp, _) := metrics tp[2]! tx ty
    let (lq, _) := metrics tq[2]! (tx.map pub) ty
    sPriv := sPriv + lp * tx.size.toFloat
    sPub := sPub + lq * tx.size.toFloat
    nT := nT + tx.size
    -- 特权特征的系数（标准化以后）
    let (xs, ys) := tdat[d]![0]!
    let (_, β) := fitLogistic (xs ++ tdat[d]![1]!.1) (ys ++ tdat[d]![1]!.2) dimT lam
    let pr := (List.range nPriv).map fun j => s!"{(privNames[j]?).getD "?"} {fmt β[dim + j]!}"
    out.putStrLn s!"  {deckName d}：特权老师 {fmt lp}，公开老师 {fmt lq}（测试 {tx.size} 条）；特权特征（标准化）：{", ".intercalate pr}"
  out.putStrLn s!"  合起来：特权老师 {fmt (sPriv / max nT.toFloat 1)}，公开老师 {fmt (sPub / max nT.toFloat 1)}"
  -- 同一时刻的检查：学生用（全部训练对局学的）特权老师的估计当标签，和用结果学的比。
  -- 理论说的是不罚的情形，所以这里老师和两个学生都只罚很轻的 λ = 0.001（只用于这个检查）
  let lamC := 0.001
  let checks := (List.range nd).map fun d => Task.spawn fun _ =>
    let (x0, y0) := tdat[d]![0]!
    let (x1, y1) := tdat[d]![1]!
    let xs := x0 ++ x1
    let ys := y0 ++ y1
    let θT := (fitLogistic xs ys dimT lamC).1
    let soft := xs.map fun z => sigmoid (dotF θT z)
    let (_, βy) := fitLogistic (xs.map pub) ys dim lamC
    let (_, βs) := fitLogistic (xs.map pub) soft dim lamC
    let mx := ((List.range dim).map fun j => βy[j]!.abs).foldl max 0
    let df := ((List.range dim).map fun j => (βy[j]! - βs[j]!).abs).foldl max 0
    df / max mx 1e-12
  let worst := (checks.map Task.get).foldl max 0
  out.putStrLn s!"  同一时刻用老师的估计当标签（都只罚 λ = 0.001）：学生的系数（标准化以后）和用结果学的最多差 {fmt (100 * worst)}%（理论上不罚时完全一样）"
  out.flush
  -- 2. 标签和方向
  let variants : List PrivVariant := hs.zipIdx.flatMap fun (h, i) =>
    [{ name := s!"priv{h}", usePriv := true, hi := i }, { name := s!"obs{h}", usePriv := false, hi := i }]
  let rescale (P : PData) (θ : Array Float) : Array Float :=
    let zs := P.dxs.map fun x => (⟨#[0, dotF θ x]⟩ : FloatArray)
    let k := fitStd zs P.ts 2 0 #[0, 0] true
    θ.map (· * k[1]!)
  let jobs := (List.range nd).flatMap fun d => [0, 1].map fun ph => (d, ph, Task.spawn fun _ =>
    let P := ptrain[d]![ph]!
    let Q := ptest[d]![ph]!
    let (ps, folds) := hdat[d]![ph]!
    let (tp, tq) := teachers[d]!
    let res := variants.map fun (v : PrivVariant) =>
      let est (o : Option (Option FloatArray)) (y : Float) (f : Nat) : Float :=
        match o with
        | some (some z) => if v.usePriv then sigmoid (dotF tp[1 - f]! z) else sigmoid (dotF tq[1 - f]! (pub z))
        | _ => y
      let ts := (ps.zip folds).map fun ((q, f) : PairSample × Nat) =>
        (1 + est q.ha[v.hi]? q.ya f - est q.hb[v.hi]? q.yb f) / 2
      let dxs := ps.map fun (q : PairSample) => q.dx
      let cands := lams.map fun l =>
        let θ := rescale P (fitPairs dxs ts dim l)
        let (ll, acc) := pairMetrics θ Q.dxs Q.ts
        (θ, l, ll, acc)
      let best := cands.foldl (fun (acc c : Array Float × Float × Float × Float) =>
        if c.2.2.1 < acc.2.2.1 then c else acc) cands.head!
      -- 标签的平均偏离 1/2 的程度（结果标签大多正好是 1/2）
      let spread := (ts.map fun t => (t - 0.5).abs).foldl (· + ·) 0 / max ts.size.toFloat 1
      (v.name, best, spread)
    let θo := rescale P pfOrig[d]![ph]!
    let (llo, acco) := pairMetrics θo Q.dxs Q.ts
    let spreadO := (P.ts.map fun t => (t - 0.5).abs).foldl (· + ·) 0 / max P.ts.size.toFloat 1
    (llo, acco, spreadO, Q.ts.size, (Q.ts.filter (· != 0.5)).size, res))
  let results := jobs.map fun (d, ph, j) => (d, ph, j.get)
  out.putStrLn "特权标签：成对·全部特征，测试集上和真实的结果比（对数损失，结果不一样的对里猜对的比例；方向乘一个在训练集上按真实结果学的倍数）"
  for (d, ph, (llo, acco, spO, _, _, res)) in results do
    let parts := res.map fun (nm, (_, l, ll, acc), sp) => s!"{nm} {fmt ll}、{fmt acc}（λ {fmt l}，标签离 1/2 平均 {fmt sp}）"
    out.putStrLn s!"  {deckName d}（{if ph == 0 then "自己刚打完" else "对手刚打完"}）：结果 {fmt llo}、{fmt acco}（{fmt spO}）；{"；".intercalate parts}"
  let tot := (results.map fun (_, _, r) => r.2.2.2.1).foldl (· + ·) 0
  let totD := (results.map fun (_, _, r) => r.2.2.2.2.1).foldl (· + ·) 0
  let pool (f : Float × Float × Float × Nat × Nat × List (String × (Array Float × Float × Float × Float) × Float) → Float × Float) :
      Float × Float :=
    let ll := (results.map fun (_, _, r) => (f r).1 * r.2.2.2.1.toFloat).foldl (· + ·) 0 / max tot.toFloat 1
    let acc := (results.map fun (_, _, r) => (f r).2 * r.2.2.2.2.1.toFloat).foldl (· + ·) 0 / max totD.toFloat 1
    (ll, acc)
  let (pl, pa) := pool fun r => (r.1, r.2.1)
  out.putStrLn s!"  合起来（测试 {tot} 条，结果不一样的 {totD} 条）：结果 {fmt pl}、{fmt pa}"
  for (v, k) in variants.zipIdx do
    let (vl, va) := pool fun r => let (_, (_, _, ll, acc), _) := r.2.2.2.2.2[k]!; (ll, acc)
    out.putStrLn s!"PRIV\t{v.name}\t{fmt vl}\t{fmt va}\t{fmt pl}\t{fmt pa}"
  out.flush
  -- 3. 换算成胜率（普通样本，按最后赢没赢）、存起来
  if let some pfx := save then
    for (v, k) in variants.zipIdx do
      let models := (List.range nd).map fun d =>
        let pick (ph : Nat) : Array Int :=
          match results.find? (fun (d', ph', _) => d' == d && ph' == ph) with
          | some (_, _, r) => let (_, (θ, _, _, _), _) := r.2.2.2.2.2[k]!; toInts (calibrate train[d]![ph]! θ)
          | none => #[]
        (deckName d, ({ atEnd := pick 0, atStart := pick 1 } : ValueModel))
      ({ base := models } : ModelSet).write s!"{pfx}.{v.name}.tsv"
    out.putStrLn s!"特权标签的系数存在 {pfx}.priv*.tsv、{pfx}.obs*.tsv"

/-- `lake exe learn AI 局数 种子 正则化 paired …`：成对的对局。输出 `pairedBase`（同一批对局只用最后赢没赢学的系数，对照）、
`pairedModels`（成对的数据，只用全局特征，和 `global` 一样）、`pairedFull`（成对的数据，全部特征）。
`opp` 不是 `none` 时（选项 `vs=对手`）学的是**专打这个对手的胜率**（剥削者）：每一对牌组里 AI 用第 `i` 套牌、
对手用第 `j` 套牌，先手、后手轮流；只有 AI 这一方分支、记样本，对手的打法固定。
输出的名字换成 `exploitBase`、`exploitModels`、`exploitFull`。 -/
def pairedMain (ag : Agent) (n seed : Nat) (lam : Float) (cap keep : Nat) (opp : Option Agent := none)
    (part : Option (Nat × Nat) := none) (dump : Option String := none) (srcs : List String := [])
    (matchup : Bool := false) (save : Option String := none) (priv : Bool := false) (ds : List Deck := allDecks) :
    IO Unit := do
  let out ← IO.getStdout
  if ag.level != .search then
    out.putStrLn "成对的对局只支持整回合搜索 AI（比如 value-search）"
    return
  let nd := ds.length
  let dim := nFeatures
  let keepG (j : Nat) : Bool := j == 0 || j ≥ 23
  -- 特权标签：分支往后看到对手打完第 2、4 个回合
  let hs : List Nat := if priv then [2, 4] else []
  let maskG (x : FloatArray) : FloatArray := Id.run do
    let mut z : FloatArray := x
    for j in [0:dim] do
      if !keepG j then z := z.set! j 0
    return z
  -- 1. 自我对战，每一对牌组一个任务（编号 `p = nd · i + j`；分段跑时只打这一段的）
  -- 随机数：八套牌时和以前一样（`100 · 种子 + 10 i + j`），十六套牌时是 `1000 · 种子 + 16 i + j`
  let play (p : Nat) : Task (Array GameRec) :=
    let i := p / nd
    let j := p % nd
    match ds[i]?, ds[j]? with
    | some a, some b => Task.spawn fun _ => Id.run do
      let mut g : Rng := ⟨UInt64.ofNat (if nd == 8 then seed * 100 + i * 10 + j else seed * 1000 + i * nd + j)⟩
      let mut res : Array GameRec := #[]
      for k in [0:2 * n] do
        let (r, g') := g.next
        g := g'
        let gb : Rng := ⟨r ^^^ 0x5DEECE66D⟩
        let (smp, out, ps, bad) := match opp with
          | none =>
            if k % 2 == 0 then gamePairs ⟨r⟩ gb i j a b ag ag cap keep true true hs
            else gamePairs ⟨r⟩ gb j i b a ag ag cap keep true true hs
          | some o =>
            if k % 2 == 0 then gamePairs ⟨r⟩ gb i j a b ag o cap keep true false
            else gamePairs ⟨r⟩ gb j i b a o ag cap keep false true
        res := res.push (k % 5 == 0, smp, out, ps, bad)
      return res
    | _, _ => Task.pure #[]
  let hdr := if nd == 8 then s!"H {seed} {n} {cap}" else s!"H {seed} {n} {cap} pool{nd}"
  let mut recs : Array (Nat × Array GameRec) := #[]
  if srcs.isEmpty then
    let mine := (List.range (nd * nd)).filter fun p => match part with
      | some (k, m) => p % m == k
      | none => true
    let tasks := mine.map fun p => (p, play p)
    recs := tasks.toArray.map fun (p, t) => (p, t.get)
    if let some path := dump then
      let (k, m) := part.getD (0, 1)
      writeRecs path s!"{hdr} {k} {m}" recs
      out.putStrLn s!"第 {k} 段（共 {m} 段）：{recs.size} 个牌组组合，{(recs.map (·.2.size)).foldl (· + ·) 0} 局，存在 {path}"
      -- 分段跑时只存记录；一次跑完时存了记录接着学
      if part.isSome then return
  else
    for path in srcs do
      let (h, rs) ← readRecs path
      if !h.startsWith (hdr ++ " ") then
        out.putStrLn s!"{path} 的种子、局数或回合上限和这次的参数不一样（{h}）"
        return
      recs := recs ++ rs
    recs := recs.qsort (fun a b => a.1 < b.1)
    if recs.map (·.1) != (List.range (nd * nd)).toArray then
      out.putStrLn s!"各段合起来不是正好 {nd * nd} 个牌组组合各一次"
      return
  let mut train : Array (Array Data) := Array.replicate nd (Array.replicate 2 {})
  let mut test := train
  let mut ptrain : Array (Array PData) := Array.replicate nd (Array.replicate 2 {})
  let mut ptest := ptrain
  let mut games := 0
  let mut bad := 0
  let mut npairs := 0
  let mut ndiff := 0
  -- 特权标签用：老师的训练数据（每套牌、每一半）、测试数据，训练对局里的成对的数据和它所在的那一半
  let mut tdat : Array (Array (Array FloatArray × Array Float)) := Array.replicate nd (Array.replicate 2 (#[], #[]))
  let mut ttest : Array (Array FloatArray × Array Float) := Array.replicate nd (#[], #[])
  let mut hdat : Array (Array (Array PairSample × Array Nat)) := Array.replicate nd (Array.replicate 2 (#[], #[]))
  let mut missing := 0
  for (_, job) in recs do
    for ((isTest, smp, r, ps, b), k) in job.zipIdx do
      games := games + 1
      bad := bad + b
      let fold := (k / 2) % 2
      for x in smp do
        let y := label x.first r
        let add (t : Array (Array Data)) :=
          t.modify x.deck fun row => row.modify x.phase fun d => d.add x.x y x.base x.opp
        if isTest then test := add test else train := add train
        if priv && x.phase == 1 then
          if x.px.size != nPriv then missing := missing + 1
          let z := catF x.x x.px
          if isTest then ttest := ttest.modify x.deck fun (a, c) => (a.push z, c.push y)
          else tdat := tdat.modify x.deck fun row => row.modify fold fun (a, c) => (a.push z, c.push y)
      if priv && !isTest then
        for p in ps do
          hdat := hdat.modify p.deck fun row => row.modify p.phase fun (a, f) => (a.push p, f.push fold)
      for p in ps do
        npairs := npairs + 1
        if p.ya != p.yb then ndiff := ndiff + 1
        let add (t : Array (Array PData)) :=
          t.modify p.deck fun row => row.modify p.phase fun d =>
            { dxs := d.dxs.push p.dx, ts := d.ts.push ((1 + p.ya - p.yb) / 2), os := d.os.push p.opp }
        if isTest then ptest := add ptest else ptrain := add ptrain
  out.putStrLn s!"{games} 局（每局最多 {cap} 个回合）；成对的数据 {npairs} 条，结果不一样的 {ndiff} 条；分支 a 和这一局对不上 {bad} 次"
  out.flush
  if priv && missing > 0 then
    out.putStrLn s!"有 {missing} 条样本没有特权特征（记录是不带 priv 跑的？）"
    return
  -- 2. 每套牌、每种时刻
  let lams : List Float := [0.1, 1, 10, 100, 1000, 10000]
  let fits := (List.range nd).flatMap fun d => [0, 1].map fun ph =>
    (d, ph, Task.spawn fun _ =>
      let D := train[d]![ph]!
      let T := test[d]![ph]!
      let P := ptrain[d]![ph]!
      let Q := ptest[d]![ph]!
      -- 对照：只用最后赢没赢学（全局特征）
      let xsG := D.xs.map maskG
      let (mu, sd) := standardize xsG dim
      let βo := unstd mu sd (fitStd (xsG.map (applyStd mu sd dim)) D.ys dim lam (Array.replicate dim 0.0) false) dim
      -- 成对的数据：全局特征、全部特征，各自按测试集挑 λ
      let pick (mask : FloatArray → FloatArray) : Array Float × Float :=
        let dxs := P.dxs.map mask
        let qxs := Q.dxs.map mask
        let cands := lams.map fun l => let θ := fitPairs dxs P.ts dim l; (θ, l, (pairMetrics θ qxs Q.ts).1)
        let best := cands.foldl (fun (acc c : Array Float × Float × Float) => if c.2.2 < acc.2.2 then c else acc) cands.head!
        (best.1, best.2.1)
      let (θg, lg) := pick maskG
      let (θf, lf) := pick id
      -- 换算成胜率：y ~ c + k (θ · x)
      let calib := calibrate D
      -- 对照的方向在成对的数据上的表现：方向固定，只学一个倍数
      let scaleFit (θ : Array Float) : Array Float :=
        let zs := P.dxs.map fun x => (⟨#[0, dotF θ x]⟩ : FloatArray)
        let k := fitStd zs P.ts 2 0 #[0, 0] true
        θ.map (· * k[1]!)
      (βo, scaleFit βo, θg, lg, calib θg, θf, lf, calib θf, D, T, P, Q))
  let mut base : Array (Array Int × Array Int) := Array.replicate nd (#[], #[])
  let mut pg := base
  let mut pf := base
  let mut thetaF : Array (Array (Array Float)) := Array.replicate nd (Array.replicate 2 #[])
  let deckName (d : Nat) : String := (ds[d]?.map (·.name)).getD "?"
  for (d, ph, job) in fits do
    let (βo, βos, θg, lg, βg, θf, lf, βf, _, T, P, Q) := job.get
    let (llo, _) := metrics βo T.xs T.ys
    let (llg, _) := metrics βg T.xs T.ys
    let (llf, _) := metrics βf T.xs T.ys
    let (plo, ao) := pairMetrics βos Q.dxs Q.ts
    let (plg, ag') := pairMetrics θg Q.dxs Q.ts
    let (plf, af) := pairMetrics θf Q.dxs Q.ts
    let nDiff := (P.ts.filter (· != 0.5)).size
    out.putStrLn s!"{deckName d}（{if ph == 0 then "自己刚打完" else "对手刚打完"}）：成对的数据训练 {P.ts.size} 条（结果不一样的 {nDiff} 条），测试 {Q.ts.size} 条"
    out.putStrLn s!"    猜哪种打法更好（测试集对数损失，结果不一样的对里猜对的比例）：只用结果学的 {fmt plo}、{fmt ao}；成对·全局特征 {fmt plg}、{fmt ag'}（λ = {fmt lg}）；成对·全部特征 {fmt plf}、{fmt af}（λ = {fmt lf}）"
    out.putStrLn s!"    预测最后赢没赢（测试集对数损失）：只用结果学的 {fmt llo}；成对·全局特征 {fmt llg}；成对·全部特征 {fmt llf}"
    let sdx := (List.range nFeatures).toArray.map fun j =>
      Float.sqrt ((P.dxs.map fun x => x[j]! * x[j]!).foldl (· + ·) 0 / max P.dxs.size.toFloat 1)
    let ranked (θ : Array Float) : List (Nat × Float) :=
      ((List.range dim).drop 1).map (fun j => ((j, θ[j]! * sdx[j]!) : Nat × Float))
      |>.filter (fun (p : Nat × Float) => p.2 != 0) |>.mergeSort (fun (a b : Nat × Float) => a.2.abs ≥ b.2.abs)
    out.putStrLn ("    成对·全局（乘差的均方根）：" ++ ", ".intercalate (((ranked θg).take 8).map fun (j, b) =>
      s!"{(featureNames[j]?).getD "?"} {fmt b}"))
    out.putStrLn ("    只用结果学（同样换算）：" ++ ", ".intercalate (((ranked βos).take 8).map fun (j, b) =>
      s!"{(featureNames[j]?).getD "?"} {fmt b}"))
    out.flush
    let upd (m : Array (Array Int × Array Int)) (θ : Array Float) :=
      m.modify d fun (e, s) => if ph == 0 then (toInts θ, s) else (e, toInts θ)
    base := upd base βo
    pg := upd pg βg
    pf := upd pf βf
    thetaF := thetaF.modify d fun row => row.set! ph θf
  let emit (defName : String) (models : Array (Array Int × Array Int)) := do
    out.putStrLn s!"def {defName} : List (String × ValueModel) :="
    for (d, (e, s)) in models.zipIdx.map (fun (m, i) => (i, m)) do
      let pre := if d == 0 then "  [ " else "    "
      let post := if d + 1 == nd then " ]" else ","
      out.putStrLn (s!"{pre}(\"{deckName d}\", \{ atEnd := #{e.toList}, atStart := #{s.toList} })" ++ post)
    out.putStrLn ""
  let pre := if opp.isSome then "exploit" else "paired"
  emit s!"{pre}Base" base
  emit s!"{pre}Models" pg
  emit s!"{pre}Full" pf
  let toSet (m : Array (Array Int × Array Int)) : ModelSet :=
    { base := (List.range nd).map fun d => (deckName d, { atEnd := m[d]!.1, atStart := m[d]!.2 }) }
  if let some pfx := save then
    (toSet base).write s!"{pfx}.base.tsv"
    (toSet pg).write s!"{pfx}.global.tsv"
    (toSet pf).write s!"{pfx}.full.tsv"
    out.putStrLn s!"系数存在 {pfx}.base.tsv、{pfx}.global.tsv、{pfx}.full.tsv"
  if priv then
    privFits out nd dim lam deckName hs train ptrain ptest tdat ttest hdat lams thetaF save
  if !matchup then return
  -- 3. 按对手的卡组分开学（成对的数据、全部特征）：往这套牌的 `θ` 收缩，`λ` 按测试集挑（所有组合用同一个 `λ`）
  let mlams : List Float := [1, 10, 100, 1000, 10000, 100000]
  let cells := (List.range nd).flatMap fun d => [0, 1].flatMap fun ph => (List.range nd).map fun o =>
    (d, ph, o, Task.spawn fun _ =>
      let P := ptrain[d]![ph]!
      let sc := pairScale P.dxs dim
      let θ₀ := thetaF[d]![ph]!
      let Pv := P.vs o
      let Qv := ptest[d]![ph]!.vs o
      let m := Qv.ts.size.toFloat
      let (l0, a0) := pairMetrics θ₀ Qv.dxs Qv.ts
      let res := mlams.map fun l =>
        let θ := fitPairsWith sc Pv.dxs Pv.ts dim l θ₀
        let (ll, acc) := pairMetrics θ Qv.dxs Qv.ts
        (θ, ll * m, acc)
      (l0 * m, a0, (Qv.ts.filter (· != 0.5)).size, Qv.ts.size, res))
  let results := cells.map fun (d, ph, o, job) => (d, ph, o, job.get)
  let total := (results.map fun (_, _, _, (_, _, _, k, _)) => k).foldl (· + ·) 0
  let nDiffT := (results.map fun (_, _, _, (_, _, nd', _, _)) => nd').foldl (· + ·) 0
  let wAcc (f : Float × Float × Nat × Nat × List (Array Float × Float × Float) → Float) : Float :=
    (results.map fun (_, _, _, r) => f r * r.2.2.1.toFloat).foldl (· + ·) 0 / max nDiffT.toFloat 1
  let base0 := (results.map fun (_, _, _, r) => r.1).foldl (· + ·) 0
  out.putStrLn s!"按对手分开学（成对·全部特征）：测试集 {total} 条（结果不一样的 {nDiffT} 条）"
  out.putStrLn s!"  只按自己的卡组：对数损失 {fmt (base0 / total.toFloat)}，猜对 {fmt (wAcc fun r => r.2.1)}"
  let mut bestK := 0
  let mut bestLL := 0.0
  for (l, k) in mlams.zipIdx do
    let sLL := (results.map fun (_, _, _, r) => (r.2.2.2.2[k]!).2.1).foldl (· + ·) 0
    out.putStrLn s!"  λ = {fmt l}：对数损失 {fmt (sLL / total.toFloat)}，猜对 {fmt (wAcc fun r => (r.2.2.2.2[k]!).2.2)}"
    if k == 0 || sLL < bestLL then
      bestK := k
      bestLL := sLL
  out.putStrLn s!"  用 λ = {fmt mlams[bestK]!}"
  out.flush
  -- 换算成胜率：每个组合用这个组合的普通样本
  let calibs := results.map fun (d, ph, o, r) =>
    (d, ph, o, Task.spawn fun _ => calibrate (train[d]![ph]!.vs o) (r.2.2.2.2[bestK]!).1)
  let vs := (List.range nd).flatMap fun d => (List.range nd).map fun o =>
    let pick (ph : Nat) : Array Int :=
      match calibs.find? (fun (d', ph', o', _) => d' == d && ph' == ph && o' == o) with
      | some (_, _, _, t) => toInts t.get
      | none => #[]
    ((deckName d, deckName o), ({ atEnd := pick 0, atStart := pick 1 } : ValueModel))
  if let some pfx := save then
    ({ toSet pf with vs := vs } : ModelSet).write s!"{pfx}.mfull.tsv"
    out.putStrLn s!"按对手分开的系数存在 {pfx}.mfull.tsv（每套牌的系数和 {pfx}.full.tsv 一样）"
  -- 探索（预注册之后加的）：方向按对手分开，换算成胜率的倍数和常数项用这套牌的（每个组合自己的普通样本太少，换算不稳）
  let ck := (List.range nd).flatMap fun d => [0, 1].map fun ph =>
    let D := train[d]![ph]!
    let θ := thetaF[d]![ph]!
    let zx := D.xs.map fun x => (⟨#[1, dotF θ x]⟩ : FloatArray)
    ((d, ph), (fitLogistic zx D.ys 2 0).1)
  let vsC := (List.range nd).flatMap fun d => (List.range nd).map fun o =>
    let pick (ph : Nat) : Array Int :=
      match results.find? (fun (d', ph', o', _) => d' == d && ph' == ph && o' == o),
            ck.find? (fun (k, _) => k == (d, ph)) with
      | some (_, _, _, r), some (_, c) =>
        toInts ((r.2.2.2.2[bestK]!).1.zipIdx.map fun (v, j) => if j == 0 then c[0]! else c[1]! * v)
      | _, _ => #[]
    ((deckName d, deckName o), ({ atEnd := pick 0, atStart := pick 1 } : ValueModel))
  if let some pfx := save then
    ({ toSet pf with vs := vsC } : ModelSet).write s!"{pfx}.mcal.tsv"
    out.putStrLn s!"探索：方向按对手分开、倍数用每套牌的，存在 {pfx}.mcal.tsv"

def main (args : List String) : IO Unit := do
  let (cap, args) := turnsArg args
  -- `pool=16`：十六套牌（`Sim.lean` 的 `pool16`，扩卡池；只用于 `paired`）
  let (ds, args) ← match poolArg args with
    | .ok r => pure r
    | .error e => throw (IO.userError e)
  -- `models=名字:文件,…`：从文件读系数（`ModelSet`），AI 的名字前面加 `名字-` 就用它
  let (sets, args) ← modelsArg args
  let ag ← match args.head? with
    | none => pure { level := .search }
    | some nm => match agentOf nm sets with
      | some a => pure a
      | none => throw (IO.userError s!"不认识这个 AI：{nm}")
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
  -- `paired`：成对的对局（见 `pairedMain`）
  -- `vs=对手`：学专打这个对手的胜率（剥削者）
  let opp ← match opts.find? (·.startsWith "vs=") with
    | none => pure none
    | some o => match agentOf (o.drop 3).toString sets with
      | some a => pure (some a)
      | none => throw (IO.userError s!"不认识这个对手：{(o.drop 3).toString}")
  -- 分段跑：`part=K/M dump=文件` 只打第 K 段、存下记录；`from=文件,文件,…` 读各段的记录再学
  let part := (opts.find? (·.startsWith "part=")) >>= fun o =>
    match ((o.drop 5).toString.splitOn "/").map String.toNat? with
    | [some k, some m] => if k < m then some (k, m) else none
    | _ => none
  let dump := (opts.find? (·.startsWith "dump=")).map fun o => (o.drop 5).toString
  let srcs := ((opts.find? (·.startsWith "from=")).map fun o => (o.drop 5).toString.splitOn ",").getD []
  -- `save=前缀`：系数存成文件（`前缀.full.tsv` 等，见 `ModelSet`）；`matchup`：成对的数据也按对手的卡组分开学
  let save := (opts.find? (·.startsWith "save=")).map fun o => (o.drop 5).toString
  -- `priv`：再用特权标签学（见 `privFits`；只用于自我对战）
  let priv := opts.contains "priv"
  if opts.contains "paired" then return (← pairedMain ag n seed lam cap 8 opp part dump srcs matchup save priv ds)
  if ds.length != allDecks.length then throw (IO.userError "pool=16 只用于 paired")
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
