import Hearthstone.Agents

/-!
# 小网络给候选计划打分（文献综述「下一步」的第 4 条）

`look`（`Sim.lean` 的 `lookPlan`）选计划的办法是：在一个补全的世界里用整回合搜索留下 12 个候选计划，
再把每个计划放到几个补全的世界里推演对手的回应，按平均的胜率挑。世界数从 3 加到 8 能多赢 1.7 个百分点，
再多就不变了（README「加大补全的世界数」），而且推演很贵。

这里换一个办法给候选计划打分：**一个小的神经网络**（多层感知机）看「这个计划执行完、还没结束回合时的局面」，
直接给一个分，选分最高的计划。网络只看自己看得到的信息（对手的手牌只看张数）。

* **输入**（`netFeatures`）：原来胜率模型的 35 个特征；双方场上的随从（按「攻击 + 生命」排序，最多 7 个，
  每个 15 个数：攻击、生命、受的伤、各种关键词、有没有亡语和触发器、法术伤害）；
  自己手里每种牌有几张（牌池里出现的所有牌名）；剩下的费用、过载、英雄技能用过没有、武器的耐久；
  自己和对手的卡组；以及原来的胜率模型给这个局面的对数几率（`lin`）。
  牌池（`Enc`）有两种：原来的八套牌（`enc8`，376 个输入，第 4 条训练的网络）和十六套牌（`enc16`）。
  读网络的系数时按输入的个数认出是哪一种，所以两种网络可以在同一局里用，八套牌的网络的结果不变。
* **输出**：网络的输出加上 `skip` 乘 `lin`。训练前最后一层是 0、`skip` 是 1，就是原来的胜率模型；网络学的是修正量。
* **训练分两步**（`scripts/netlearn.py`，用 numpy）：
  1. **蒸馏**：让 `look:12:8`（8 个世界）自我对战，记下每个决策点每个候选计划执行完的局面，
     和 8 个世界推演出来的平均胜率；网络学着从局面直接预测这个平均（交叉熵，加上决策点内的 listwise 交叉熵：
     选计划只看同一个决策点里谁高谁低）。这样网络学的是「很多世界的平均」，而打牌时不用推演。
  2. **PPO**（近端策略优化）：把网络当成策略，选第 `i` 个计划的概率 `∝ exp(scale · f(x_i))`，
     从蒸馏的网络开始，用自我对战的输赢直接改进（不再模仿 `look`）。
* **打牌时**（`netTurn`）：和 `look` 一样先补全一个世界、找斩杀、整回合搜索留下 12 个候选计划，
  然后用网络打分，选分最高的（训练时按上面的概率抽）。执行时看到的和补全的世界不一样就重新想（`execChecked`）。

网络的系数存在文本文件里（每个数存它的 64 位二进制表示，读回来逐位相同），
命令行里用 `nets=名字:文件` 读进来，AI 的名字前面加 `名字-`（比如 `nets=d1:data/nets/d1.tsv` 和 `d1-pfull-look`）：
候选计划和 `lin` 用 `pfull-look` 的胜率模型和搜索设置，计划数是 `look` 的计划数。

后来加的：网络先挑几个计划再推演（第 8 条，`netLookPlan`）；网络加推演当老师（第 9 条，`expertPlan`）；
推演最后的打分换成价值网络（第 10 条，`rolloutEval`），价值网络的训练数据是每个回合开始的局面（`gameLogV`），
或者在决策点把推演过的每个计划都在真实的对局里执行、各自打到结束的「反事实分支」（`branchOut`）。
-/

namespace Hearthstone.Net

open Hearthstone Hearthstone.Sim Hearthstone.Value

/-! ## 输入 -/

/-- 网络的输入按哪个牌池编码：牌池里出现的所有牌名（排好序，手牌按它数每种牌有几张）和卡组的独热编码 -/
structure Enc where
  decks : List Deck
  vocab : Array String
  vocabIdx : Std.HashMap String Nat

def Enc.ofDecks (ds : List Deck) : Enc :=
  let v := ((ds.flatMap (·.cards)).map (·.name)).eraseDups.toArray.qsort (· < ·)
  { decks := ds, vocab := v, vocabIdx := v.zipIdx.foldl (fun m (n, i) => m.insert n i) {} }

/-- 原来的八套牌（第 4 条的网络） -/
def enc8 : Enc := .ofDecks allDecks

/-- 十六套牌（扩卡池以后） -/
def enc16 : Enc := .ofDecks pool16

instance : Inhabited Enc := ⟨enc8⟩

/-- 牌组列表对应的编码：十六套牌用 `enc16`，否则用 `enc8` -/
def encFor (ds : List Deck) : Enc := if ds.length == pool16.length then enc16 else enc8

/-- 每个随从的特征数 -/
def slotSize : Nat := 15

/-- 每一方最多几个随从 -/
def slots : Nat := 7

private def b2f (x : Bool) : Float := if x then 1 else 0

/-- 一个随从的特征 -/
def minionFeats (m : Minion) : Array Float :=
  #[m.atk.toFloat, m.hp.toFloat, (m.maxHp - m.hp).toFloat, b2f m.taunt, b2f m.divineShield, b2f m.windfury,
    b2f m.lifesteal, b2f m.poisonous, b2f m.stealth, b2f m.elusive, b2f m.frozen, b2f m.reborn.isSome,
    b2f m.deathrattle.isSome, b2f (m.trigger.isSome || m.aura.isSome), m.spellDamage.toFloat]

/-- 场上的随从按「攻击 + 生命」从大到小排（一样大时按站位），取前 7 个，不够的补 0 -/
def boardFeats (b : List Minion) : Array Float := Id.run do
  let ms := (b.zipIdx.mergeSort fun (x, i) (y, j) => x.atk + x.hp > y.atk + y.hp || (x.atk + x.hp == y.atk + y.hp && i ≤ j)).map (·.1)
  let mut out : Array Float := #[]
  for k in [0:slots] do
    match ms[k]? with
    | some m => out := out ++ minionFeats m
    | none => out := out ++ Array.replicate slotSize 0
  return out

/-- 手牌：每种牌几张（词表里没有的牌，比如发现来的，算在最后一格） -/
def handFeats (e : Enc) (h : List Card) : Array Float := Id.run do
  let mut a := Array.replicate (e.vocab.size + 1) (0 : Float)
  for c in h do
    a := a.modify ((e.vocabIdx.get? c.name).getD e.vocab.size) (· + 1)
  return a

/-- 卡组的独热编码 -/
def deckOneHot (e : Enc) (name : String) : Array Float :=
  (e.decks.map fun d => b2f (d.name == name)).toArray

/-- 武器的耐久（没有武器是 0） -/
def durabilityOf : Option Weapon → Nat
  | some w => w.durability
  | none => 0

/-- 费用、过载、英雄技能、武器的耐久 -/
def extraFeats (s : State) : Array Float :=
  #[(s.me.mana + s.me.bonus).toFloat, s.me.maxMana.toFloat, s.me.overload.toFloat, b2f s.me.heroPowerUsed,
    s.opp.maxMana.toFloat, (durabilityOf s.me.weapon).toFloat, (durabilityOf s.opp.weapon).toFloat]

/-- 胜率的对数几率（局面评估是胜率乘 10⁹，见 `Value.lean` 的 `toScore`） -/
def logit (v : Int) : Float :=
  let p := max 1e-6 (min (1 - 1e-6) (Float.ofInt v / 1e9))
  Float.log (p / (1 - p))

/-- 网络的输入，从 `s.me` 的角度，只用 `s.me` 看得到的信息；`lin` 是原来的胜率模型给的对数几率 -/
def netFeatures (e : Enc) (myDeck oppDeck : String) (lin : Float) (s : State) : FloatArray :=
  ⟨(features s.me s.opp).data ++ boardFeats s.me.board ++ boardFeats s.opp.board ++ handFeats e s.me.hand
    ++ extraFeats s ++ deckOneHot e myDeck ++ deckOneHot e oppDeck ++ #[lin]⟩

/-- 输入的个数 -/
def Enc.nInputs (e : Enc) : Nat := nFeatures + 2 * slots * slotSize + (e.vocab.size + 1) + 7 + 2 * e.decks.length + 1

/-! ## 网络 -/

/-- 一层：`y = W x + b` -/
structure Layer where
  nIn : Nat
  nOut : Nat
  /-- 按行存：第 `o` 个输出的第 `i` 个输入在 `o * nIn + i` -/
  w : FloatArray
  b : FloatArray
  deriving Inhabited

/-- 多层感知机：输入先标准化（减均值、除标准差），层之间用 ReLU，最后一层输出一个数，
再加上 `skip` 乘最后一个输入（`lin`，原来的胜率模型的对数几率，不标准化）：网络学的是对原来的模型的修正 -/
structure Mlp where
  mean : FloatArray
  std : FloatArray
  layers : Array Layer
  skip : Float := 0
  /-- 选计划的概率 `∝ exp(scale · 输出)`（只在训练时按概率抽） -/
  scale : Float := 1
  /-- 输入按哪个牌池编码（读系数时按输入的个数认出来） -/
  enc : Enc := enc8
  deriving Inhabited

def Layer.apply (l : Layer) (x : FloatArray) (relu : Bool) : FloatArray := Id.run do
  let mut y := FloatArray.emptyWithCapacity l.nOut
  for o in [0:l.nOut] do
    let base := o * l.nIn
    let mut acc := l.b[o]!
    for i in [0:l.nIn] do
      acc := acc + l.w[base + i]! * x[i]!
    y := y.push (if relu then max acc 0 else acc)
  return y

def Mlp.forward (m : Mlp) (x : FloatArray) : Float := Id.run do
  let mut h := FloatArray.emptyWithCapacity x.size
  for i in [0:x.size] do
    h := h.push ((x[i]! - m.mean[i]!) / m.std[i]!)
  let n := m.layers.size
  for k in [0:n] do
    h := m.layers[k]!.apply h (k + 1 < n)
  return h[0]! + m.skip * x[x.size - 1]!

/-- 逗号分开的 64 位二进制表示（`Float.toBits`）读回成数 -/
def parseBits (s : String) : IO FloatArray := do
  let mut a := FloatArray.emptyWithCapacity 0
  for t in s.splitOn "," do
    match t.toNat? with
    | some n => a := a.push (Float.ofBits (UInt64.ofNat n))
    | none => throw (IO.userError s!"读不懂这个数：{(t.take 20).toString}")
  return a

/-- 读网络的系数。每行用制表符分开：`inputs 个数`、`mean 数,…`、`std 数,…`、`scale 数`、`skip 数`、
`layer 输入数 输出数 权重,… 偏置,…`；数都是 64 位二进制表示。输入个数是八套牌的编码（`enc8`）的就按八套牌，
是十六套牌的（`enc16`）就按十六套牌，都不是就报错。 -/
def Mlp.load (path : String) : IO Mlp := do
  let mut m : Mlp := { mean := .empty, std := .empty, layers := #[] }
  let mut nIn := 0
  for l in ← IO.FS.lines path do
    match l.splitOn "\t" with
    | ["inputs", n] => nIn := n.toNat!
    | ["mean", v] => m := { m with mean := ← parseBits v }
    | ["std", v] => m := { m with std := ← parseBits v }
    | ["scale", v] => m := { m with scale := (← parseBits v)[0]! }
    | ["skip", v] => m := { m with skip := (← parseBits v)[0]! }
    | ["layer", a, b, w, bias] =>
      let ly : Layer := { nIn := a.toNat!, nOut := b.toNat!, w := ← parseBits w, b := ← parseBits bias }
      if ly.w.size != ly.nIn * ly.nOut || ly.b.size != ly.nOut then
        throw (IO.userError s!"{path}：有一层的系数个数不对")
      m := { m with layers := m.layers.push ly }
    | [""] => pure ()
    | _ => throw (IO.userError s!"{path}：读不懂这一行：{(l.take 40).toString}")
  let some e := [enc8, enc16].find? (·.nInputs == nIn)
    | throw (IO.userError s!"{path}：输入是 {nIn} 个，八套牌的特征是 {enc8.nInputs} 个，十六套牌的是 {enc16.nInputs} 个")
  if m.mean.size != nIn || m.std.size != nIn then
    throw (IO.userError s!"{path}：均值或标准差的个数和输入个数（{nIn}）对不上")
  m := { m with enc := e }
  let mut width := nIn
  for ly in m.layers do
    if ly.nIn != width then throw (IO.userError s!"{path}：层的大小接不上")
    width := ly.nOut
  if width != 1 || m.layers.isEmpty then throw (IO.userError s!"{path}：最后一层应该输出一个数")
  return m

/-! ## 打牌 -/

/-- 反事实分支要用的东西（第 10 条）：决策点的真实局面、搜索用的补全世界和它的局面评估（`execChecked` 要用），
以及推演过的计划（在全部候选计划里是第几个、动作） -/
structure Branch where
  real : State
  d0 : State
  ev : Eval
  plans : Array (Nat × List Action)

/-- 一个决策点（训练用）：决策前的局面的特征（价值网络用）、每个候选计划执行完的局面的特征、
选了第几个，以及（蒸馏时）每个候选计划的目标（8 个世界的平均胜率）；专家迭代的老师另外记下反事实分支要用的东西 -/
structure Decision where
  state : FloatArray
  cands : Array FloatArray
  chosen : Nat
  target : Array Float := #[]
  branch : Option Branch := none
  deriving Inhabited

/-- 候选计划执行完的局面（在搜索用的补全世界里；有随机的动作时，所有计划用同一串随机数各抽一次结果）。
随机数从局面的哈希来，不动 AI 自己的随机数。 -/
def afterStates (ev : Eval) (plans : Array Plan) (d0 : State) : Array State :=
  let r : Rng := ⟨stateKey d0 ^^^ 0x5DEECE66D⟩
  plans.map fun (p, _) => (runPlan ev p r d0).1

def candFeatures (e : Enc) (ev : Eval) (myDeck oppDeck : String) (after : Array State) : Array FloatArray :=
  after.map fun a => netFeatures e myDeck oppDeck (logit (ev.cur a)) a

/-- 决策前的局面的特征：`lin` 用「对手刚打完、轮到自己」的胜率模型 -/
def stateFeatures (e : Enc) (ev : Eval) (myDeck oppDeck : String) (d0 : State) : FloatArray :=
  netFeatures e myDeck oppDeck (logit (ev.other d0.swap)) d0

/-- 第一个最大值的位置 -/
def argmax (xs : Array Float) : Nat := Id.run do
  let mut best := 0
  for i in [0:xs.size] do
    if xs[i]! > xs[best]! then best := i
  return best

/-- 按 `softmax(zs)` 抽一个 -/
def sampleSoftmax (g : Rng) (zs : Array Float) : Nat × Rng := Id.run do
  let mx := zs.foldl max (zs[0]?.getD 0)
  let es := zs.map fun z => Float.exp (z - mx)
  let tot := es.foldl (· + ·) 0
  let (x, g) := g.next
  let u := x.toFloat / 18446744073709551616.0 * tot
  let mut acc := 0
  for i in [0:es.size] do
    acc := acc + es[i]!
    if u < acc then return (i, g)
  return (es.size - 1, g)

/-- 计划按分从高到低排（分一样时按原来的顺序） -/
def byScore (plans : Array Plan) (scores : Array Float) : List (List Action) :=
  ((List.range plans.size).mergeSort fun i j => scores[i]! > scores[j]! || (scores[i]! == scores[j]! && i ≤ j)).map
    fun i => plans[i]!.1

/-- 用网络选一个计划：返回计划、搜索用的补全世界、它的局面评估和决策点（找到斩杀或只有一个计划时没有决策点） -/
def netPlan (cfg : SearchCfg) (keep : Nat) (net : Mlp) (explore : Bool) (myDeck oppDeck : String)
    (det : Det) (g : Rng) (s : State) : List Action × State × Eval × Rng × Option Decision := Id.run do
  let ((d0, ev, _), g) := det g s
  match cfg.lethal d0 with
  | some l => return (l, d0, ev, g, none)
  | none =>
  -- `xp-`：带权重的可能的世界和斩杀成功的概率最大的打法（见 `Sim.Gamble`）
  let gws := cfg.gambleWorlds d0
  let gam := gws.bind fun ws => cfg.gamble ws d0
  let (plans, g) := searchPlans ev cfg keep g d0
  if plans.size ≤ 1 then return ((plans[0]?.map (·.1)).getD [], d0, ev, g, none)
  let xs := candFeatures net.enc ev myDeck oppDeck (afterStates ev plans d0)
  let scores := xs.map net.forward
  -- `xp-`（只在按分最高的选时）：赌一把的打法按 `p + (1 − p) × 赌输以后的胜率` 打分，别的计划的胜率是 `sigmoid(网络的分)`
  if !explore then
    if let some ws := gws then
      let r : Rng := ⟨stateKey d0 ^^^ 0x5DEECE66D⟩
      let gval (gm : Gamble) : Float :=
        let tot := (gm.fails.map (·.2)).sum
        let failP : Float :=
          if tot == 0 then 0
          else (gm.fails.map fun (sx, c) =>
              let a := (runPlan ev gm.line r { d0 with opp := { d0.opp with secrets := sx } }).1
              c.toFloat * sigmoid (net.forward (netFeatures net.enc myDeck oppDeck (logit (ev.cur a)) a))).sum / tot.toFloat
        let p := gm.p.num.toFloat / gm.p.den.toFloat
        p + (1 - p) * failP
      let kills := plans.map fun (p, _) => killsFirst ws p
      if gam.isSome || kills.any id then
        -- 不赌的计划里分最高的
        let mut best : Option (List Action) := none
        let mut bestV : Float := 0
        for i in [0:plans.size] do
          if !kills[i]! && (best.isNone || scores[i]! > bestV) then
            best := plans[i]!.1
            bestV := scores[i]!
        let mut pick : List Action := best.getD []
        let mut pickV : Float := if best.isSome then sigmoid bestV else -1
        for i in [0:plans.size] do
          if kills[i]! then
            let v := gval (blindGamble ws plans[i]!.1)
            if v > pickV then
              pick := plans[i]!.1
              pickV := v
        if let some gm := gam then
          if gval gm > pickV then pick := gm.line
        return (cfg.defend ev d0 pick (byScore plans scores), d0, ev, g, none)
  let (pick, g) := if explore then sampleSoftmax g (scores.map (· * net.scale)) else (argmax scores, g)
  -- `xd-`（只在按分最高的选时）：一定会被斩杀的话换成分最高的不会的
  if !explore && cfg.guard then
    return (cfg.defend ev d0 ((plans[pick]?.map (·.1)).getD []) (byScore plans scores), d0, ev, g, none)
  let dec : Decision := { state := stateFeatures net.enc ev myDeck oppDeck d0, cands := xs, chosen := pick }
  return ((plans[pick]?.map (·.1)).getD [], d0, ev, g, some dec)

/-- 一回合要做的事：用牌组 `myDeck` 打牌组 `oppDeck`，返回打完的局面、随机数、动作和决策点 -/
abbrev TurnFn := Deck → Deck → Rng → State → State × Rng × Log × Array Decision

/-- 用网络打完这一回合（最多重新想 `fuel` 次） -/
def netTurn (cfg : SearchCfg) (keep : Nat) (net : Mlp) (explore : Bool) (myDeck oppDeck : String) (det : Det) :
    Nat → Rng → State → State × Rng × Log × Array Decision
  | 0, g, s => (s, g, [], #[])
  | fuel + 1, g, s =>
    if s.gameOver then (s, g, [], #[])
    else
      let (plan, d0, ev, g, dec) := netPlan cfg keep net explore myDeck oppDeck det g s
      let (s, g, done, again) := execChecked ev plan g s d0 []
      let ds := match dec with | some d => #[d] | none => #[]
      if again then
        let (s, g, more, ds') := netTurn cfg keep net explore myDeck oppDeck det fuel g s
        (s, g, done ++ more, ds ++ ds')
      else (s, g, done, ds)

/-- 和 `look`（`know` 是 `list`）一样的补全（`Agent.listDet`） -/
def listDet (ag : Agent) (myDeck oppDeck : Deck) : Det := ag.listDet myDeck oppDeck

/-- 网络的 AI：候选计划、`lin` 和补全都按 `ag`（比如 `pfull-look`）的设置 -/
def netTurnFn (ag : Agent) (net : Mlp) (explore : Bool) : TurnFn := fun myDeck oppDeck g s =>
  netTurn ag.cfg ag.look.plans net explore myDeck.name oppDeck.name (listDet ag myDeck oppDeck) 20 g s

/-- 网络的 AI 当作 `Agent`（对局程序用）：按分最高的选，不记决策点 -/
def netAgent (ag : Agent) (net : Mlp) : Agent :=
  { ag with
    custom := some fun myDeck oppDeck g s =>
      let (s, g, log, _) := netTurnFn ag net false myDeck oppDeck g s
      (s, g, log)
    think := some fun myDeck oppDeck g s =>
      let (plan, d0, ev, g, _) := netPlan ag.cfg ag.look.plans net false myDeck.name oppDeck.name
        (listDet ag myDeck oppDeck) g s
      (plan, d0, ev, g) }

/-- 从命令行参数里取出 `nets=名字:文件,…`，读进来；返回读到的网络和其余的参数 -/
def netsArg (args : List String) : IO (List (String × Mlp) × List String) := do
  let mut nets := []
  for a in args.filter (·.startsWith "nets=") do
    for kv in (a.drop 5).toString.splitOn "," do
      match kv.splitOn ":" with
      | [k, path] => nets := nets ++ [(k, ← Mlp.load path)]
      | _ => throw (IO.userError s!"nets= 的格式是 名字:文件：{kv}")
  return (nets, args.filter fun a => !a.startsWith "nets=")

/-! ## 网络和推演结合：网络先挑几个计划，再推演

只用网络（上面的 `netPlan`）不推演，快；`look` 把每个候选计划都放到几个世界里推演，慢。
这里两样都用：网络给全部候选计划打分，留下分最高的 `k` 个，再只把这 `k` 个放到 `lc.worlds` 个补全的世界里推演
（和 `lookPlan` 一样：同一批世界，执行、结束回合、对手用贪心 AI 打一回合、胜率模型打分），选平均最高的。
推演的次数是 `k × 世界数`，`look:12:3` 是 36 次，`k = 4`、8 个世界是 32 次。

* `k` 不小于候选计划的个数时，就是 `lookPlan`（`ahead` = 0），用的随机数也一样，所以逐位相同；
* `k = 1` 时不推演、也不补全推演用的世界，就是只用网络（`netPlan`，按分最高的选），也逐位相同。

命令行里的名字是 `名字-…-look:计划数:世界数:k`（比如 `p16bppo-q-look:12:8:4`）。 -/

/-- 推演最后的打分（第 10 条）：`vnet` 是 `none` 时就是 `ev`，和以前一样。给了价值网络时只换 `other`
（`replyValue` 推演到对手回应完以后从自己的角度打的分）：对手的回合先结束，到自己的回合开始（抽牌、费用回满），
分出胜负就用结果，否则用价值网络估的胜率。价值网络的输入和决策前的局面一样（`stateFeatures`，`lin` 用 `ev`），
训练用的也是「轮到自己、还没动」的局面（`gameLogV`）。对手回应完时已经分出胜负的，仍然用 `ev`。 -/
def rolloutEval (vnet : Option Mlp) (myDeck oppDeck : String) (ev : Eval) : Eval :=
  match vnet with
  | none => ev
  | some v =>
    let other (z : State) : Int :=
      if z.gameOver then ev.other z
      else
        let u := z.endTurn
        if u.won then winScore
        else if u.meDead then 0
        else toScore (sigmoid (v.forward (stateFeatures v.enc ev myDeck oppDeck u)))
    { ev with other := other }

/-- 分最高的 `k` 个计划的位置（分一样时排在前面的优先），按原来的顺序（搜索的排名）排好 -/
def topK (k : Nat) (xs : Array Float) : Array Nat :=
  let byScore := (List.range xs.size).mergeSort fun i j => xs[i]! > xs[j]! || (xs[i]! == xs[j]! && i ≤ j)
  ((byScore.take k).mergeSort (· ≤ ·)).toArray

/-- 网络先从候选计划里挑 `k` 个，再推演（见上）：返回计划、搜索用的补全世界和它的局面评估 -/
def netLookPlan (cfg : SearchCfg) (lc : LookCfg) (k : Nat) (net : Mlp) (vnet : Option Mlp) (myDeck oppDeck : String)
    (det : Det) (g : Rng) (s : State) : List Action × State × Eval × Rng := Id.run do
  let ((d0, ev, _), g) := det g s
  match cfg.lethal d0 with
  | some l => return (l, d0, ev, g)
  | none =>
  -- `xp-`：带权重的可能的世界和斩杀成功的概率最大的打法（见 `Sim.Gamble`）
  let gws := cfg.gambleWorlds d0
  let gam := gws.bind fun ws => cfg.gamble ws d0
  let (plans, g) := searchPlans ev cfg lc.plans g d0
  if plans.size ≤ 1 then return ((plans[0]?.map (·.1)).getD [], d0, ev, g)
  -- 全部留下时不用网络打分
  let keep := if k ≥ plans.size then (List.range plans.size).toArray
    else topK k ((candFeatures net.enc ev myDeck oppDeck (afterStates ev plans d0)).map net.forward)
  if keep.size ≤ 1 then return (((keep[0]? >>= (plans[·]?)).map (·.1)).getD [], d0, ev, g)
  let mut g := g
  let mut worlds : Array (State × Eval × Eval × Rng) := #[]
  for _ in [0:lc.worlds] do
    let ((d, wev, oev), g') := det g s
    let (r, g'') := g'.next
    worlds := worlds.push (d, wev, oev, ⟨r⟩)
    g := g''
  let mut best : List Action := []
  let mut bestV : Rat := 0
  let mut first := true
  let mut scored : Array (List Action × Rat) := #[]
  for i in keep do
    let plan := (plans[i]?.map (·.1)).getD []
    -- `xp-`：在补全的局面里能斩杀的计划当成赌一把（`Sim.gambleValue`）
    let v : Rat := match gws with
      | some ws =>
        if killsFirst ws plan then
          (worlds.map fun (d, wev, oev, r) =>
            gambleValue (rolloutEval vnet myDeck oppDeck wev) oev (blindGamble ws plan) r d).foldl (· + ·) 0
        else ((worlds.map fun (d, wev, oev, r) =>
          replyValue (rolloutEval vnet myDeck oppDeck wev) oev plan r d).foldl (· + ·) 0 : Int)
      | none => ((worlds.map fun (d, wev, oev, r) =>
          replyValue (rolloutEval vnet myDeck oppDeck wev) oev plan r d).foldl (· + ·) 0 : Int)
    if cfg.guard then scored := scored.push (plan, v)
    if first || v > bestV then
      best := plan
      bestV := v
      first := false
  -- `xp-`：「试这条斩杀」（概率最大的打法）也在同一批世界里打分，比所有计划都高才打它
  let mut pick := best
  if let some gm := gam then
    let v := (worlds.map fun (d, wev, oev, r) =>
      gambleValue (rolloutEval vnet myDeck oppDeck wev) oev gm r d).foldl (· + ·) 0
    if v > bestV then pick := gm.line
  if !cfg.guard then return (pick, d0, ev, g)
  -- `xd-`：一定会被斩杀的话换成分最高的不会的：先看推演过的（按推演的分），再看别的（按搜索的顺序）
  let alts := (scored.toList.mergeSort (fun x y => x.2 ≥ y.2)).map (·.1) ++
    ((List.range plans.size).filter (fun i => !keep.contains i)).map fun i => plans[i]!.1
  return (cfg.defend ev d0 pick alts, d0, ev, g)

/-- 网络和推演结合地打完这一回合（最多重新想 `fuel` 次；和 `lookTurn` 一样） -/
def netLookTurn (cfg : SearchCfg) (lc : LookCfg) (k : Nat) (net : Mlp) (vnet : Option Mlp) (myDeck oppDeck : String)
    (det : Det) : Nat → Rng → State → State × Rng × Log
  | 0, g, s => (s, g, [])
  | fuel + 1, g, s =>
    if s.gameOver then (s, g, [])
    else
      let (plan, d0, ev, g) := netLookPlan cfg lc k net vnet myDeck oppDeck det g s
      let (s, g, done, again) := execChecked ev plan g s d0 []
      if again then
        let (s, g, more) := netLookTurn cfg lc k net vnet myDeck oppDeck det fuel g s
        (s, g, done ++ more)
      else (s, g, done)

/-- 网络和推演结合的 AI：候选计划、`lin`、补全和推演都按 `ag`（比如 `q-look:12:8`）的设置，网络留下 `k` 个计划；
给了价值网络 `vnet` 时，推演最后的打分用它（`rolloutEval`） -/
def netLookAgent (ag : Agent) (net : Mlp) (k : Nat) (vnet : Option Mlp := none) : Agent :=
  { ag with
    custom := some fun myDeck oppDeck g s =>
      netLookTurn ag.cfg ag.look k net vnet myDeck.name oppDeck.name (listDet ag myDeck oppDeck) 20 g s
    think := some fun myDeck oppDeck =>
      netLookPlan ag.cfg ag.look k net vnet myDeck.name oppDeck.name (listDet ag myDeck oppDeck) }

/-- 按名字找 AI：`名字-…`（`名字` 是 `nets` 里的）是用这个网络给候选计划打分的 AI，`…` 按 `agentOf` 找；
`名字-…-look:计划数:世界数:k` 是网络先留下 `k` 个计划、再推演的 AI（`netLookAgent`，`k` 至少是 1）；
`名字-…-look:计划数:世界数:k:价值网络名` 是同样的 AI，推演最后的打分用 `nets` 里的这个价值网络（`rolloutEval`）。
`k` 不小于计划数时不用策略网络，就是推演全部计划的 `look`（换了价值网络）。 -/
def agentOfNetWith (tw : Agent → Agent) (name : String) (sets : List (String × ModelSet)) (nets : List (String × Mlp)) :
    Option Agent :=
  match nets.find? (fun (k, _) => name.startsWith (k ++ "-")) with
  | some (k, net) =>
    let rest := (name.drop (k.length + 1)).toString
    match rest.splitOn ":" with
    | [a, p, w, t] => match t.toNat? with
      | some t => if t == 0 then none else ((agentOf s!"{a}:{p}:{w}" sets).map tw).map (netLookAgent · net t)
      | none => none
    | [a, p, w, t, v] => match t.toNat?, nets.lookup v with
      | some t, some vn =>
        if t == 0 then none else ((agentOf s!"{a}:{p}:{w}" sets).map tw).map (netLookAgent · net t (some vn))
      | _, _ => none
    | _ => ((agentOf rest sets).map tw).map (netAgent · net)
  | none => (agentOf name sets).map tw

/-- 见上；名字前加 `xl-` 是同样的 AI，找斩杀时再用完整的判定（`xlAgent`）；
`xr-` 再加上不管对手是哪个奥秘都能斩杀的打法（`xrAgent`）；`xs-` 只在有这样的打法时才走找斩杀的捷径（`xsAgent`）；
`xp-` 再把赌一把的打法按成功的概率打分（`xpAgent`）；`xd-` 是 `xs-` 再加上防守（`xdAgent`）。
`tw` 是前面已经读到的前缀（`xh-`、`xhd-`、`xhl-`、`ph-`）要做的改动 -/
partial def agentOfNetT (tw : Agent → Agent) (name : String) (sets : List (String × ModelSet)) (nets : List (String × Mlp)) :
    Option Agent :=
  if name.startsWith "xh-" then agentOfNetT (fun ag => xhAgent (tw ag)) (name.drop 3).toString sets nets
  else if name.startsWith "ph-" then agentOfNetT (fun ag => phAgent (tw ag)) (name.drop 3).toString sets nets
  else if name.startsWith "xm-" then
    (agentOfNetT (fun ag => xmAgent (tw ag)) (name.drop 3).toString sets nets).filter Agent.thinks
  else if name.startsWith "xhd-" then agentOfNetT (fun ag => xhdAgent (tw ag)) (name.drop 4).toString sets nets
  else if name.startsWith "xhl-" then agentOfNetT (fun ag => xhlAgent (tw ag)) (name.drop 4).toString sets nets
  else if name.startsWith "xl-" then agentOfNetWith (fun ag => xlAgent (tw ag)) (name.drop 3).toString sets nets
  else if name.startsWith "xp-" then agentOfNetWith (fun ag => xpAgent (tw ag)) (name.drop 3).toString sets nets
  else if name.startsWith "xd-" then agentOfNetWith (fun ag => xdAgent (tw ag)) (name.drop 3).toString sets nets
  else if name.startsWith "xr-" then agentOfNetWith (fun ag => xrAgent (tw ag)) (name.drop 3).toString sets nets
  else if name.startsWith "xs-" then agentOfNetWith (fun ag => xsAgent (tw ag)) (name.drop 3).toString sets nets
  else match pmPrefix name with
    | some (q, rest) => agentOfNetT (fun ag => pmAgent q (tw ag)) rest sets nets
    | none => agentOfNetWith tw name sets nets

/-- 见上；`xh-` 可以加在别的前缀前面（比如 `xh-xp-ei3-q-look`）：对手的奥秘跟着对局的经过更新（`xhAgent`）；
`xhd-`、`xhl-` 也一样，只在补全时或者只在找斩杀时用这个记录（`xhdAgent`、`xhlAgent`）；
`ph-`（会偷看，只用来测量）补全时对手的手牌用真的（`phAgent`），`pm数字-` 是以百分之几的机会用真的（`pmAgent`），
也可以加在别的前缀前面；`xm-` 盖住看不到的牌再想，证明了不偷看（`xmAgent`，`NoPeek.lean`），只用于知道对手牌表、考虑对手的 AI -/
def agentOfNet (name : String) (sets : List (String × ModelSet)) (nets : List (String × Mlp)) : Option Agent :=
  agentOfNetT id name sets nets

/-- 名字里的前缀改了哪些设置：（记着对手的奥秘，补全时用，找斩杀时用，按概率赌） -/
def histFlags (name : String) : Option (Bool × Bool × Bool × Bool) :=
  (agentOfNet name [] []).map fun ag => (ag.cfg.hist, ag.cfg.histDet, ag.cfg.histLethal, ag.cfg.prob)

#guard histFlags "xp-look" == some (false, true, true, true)
#guard histFlags "xh-xp-look" == some (true, true, true, true)
#guard histFlags "xhd-xp-look" == some (true, true, false, true)
#guard histFlags "xhl-xp-look" == some (true, false, true, true)

/-- `ph-` 改了哪些设置：（偷看对手的手牌，记着对手的奥秘，按概率赌） -/
def peekFlags (name : String) : Option (Bool × Bool × Bool) :=
  (agentOfNet name [] []).map fun ag => (ag.cfg.peekHand, ag.cfg.hist, ag.cfg.prob)

#guard peekFlags "xh-xp-look" == some (false, true, true)
#guard peekFlags "ph-xh-xp-look" == some (true, true, true)
#guard peekFlags "ph-look" == some (true, false, false)

/-- `pm数字-` 改了哪些设置：（偷看的百分比，全偷看，记着对手的奥秘） -/
def mixFlags (name : String) : Option (Nat × Bool × Bool) :=
  (agentOfNet name [] []).map fun ag => (ag.cfg.peekMix, ag.cfg.peekHand, ag.cfg.hist)

#guard mixFlags "pm25-xh-xp-look" == some (25, false, true)
#guard mixFlags "xh-xp-look" == some (0, false, true)

/-- `xm-` 改了哪些设置：（盖住再想，记着对手的奥秘，按概率赌） -/
def maskFlags (name : String) : Option (Bool × Bool × Bool) :=
  (agentOfNet name [] []).map fun ag => (ag.mask, ag.cfg.hist, ag.cfg.prob)

#guard maskFlags "xm-xh-xp-look" == some (true, true, true)
#guard maskFlags "xh-xp-look" == some (false, true, true)
-- 直接在真实局面上想的 AI、不知道对手牌表的 AI 不能加 `xm-`
#guard maskFlags "xm-greedy" == none
#guard maskFlags "xm-search" == none
#guard maskFlags "xm-infer-look" == none
#guard maskFlags "xm-ph-look" == none

/-! ## 蒸馏的老师：`look`，同时记下每个候选计划的平均胜率 -/

/-- 和 `lookPlan`（`ahead` = 0）一样选计划，同时记下决策点：每个候选计划执行完的局面的特征，
和它在 `worlds` 个世界里推演出来的平均胜率（目标） -/
def teacherPlan (e : Enc) (cfg : SearchCfg) (lc : LookCfg) (myDeck oppDeck : String) (det : Det) (g : Rng) (s : State) :
    List Action × State × Eval × Rng × Option Decision := Id.run do
  let ((d0, ev, _), g) := det g s
  match cfg.lethal d0 with
  | some l => return (l, d0, ev, g, none)
  | none =>
  let (plans, g) := searchPlans ev cfg lc.plans g d0
  if plans.size ≤ 1 then return ((plans[0]?.map (·.1)).getD [], d0, ev, g, none)
  let mut g := g
  let mut worlds : Array (State × Eval × Eval × Rng) := #[]
  for _ in [0:lc.worlds] do
    let ((d, wev, oev), g') := det g s
    let (k, g'') := g'.next
    worlds := worlds.push (d, wev, oev, ⟨k⟩)
    g := g''
  let mut best : List Action := []
  let mut bestV : Int := 0
  let mut bestI := 0
  let mut first := true
  let mut targets : Array Float := #[]
  let mut i := 0
  for (plan, _) in plans do
    let v := (worlds.map fun (d, wev, oev, r) => replyValue wev oev plan r d).foldl (· + ·) 0
    targets := targets.push (Float.ofInt v / (1e9 * lc.worlds.toFloat))
    if first || v > bestV then
      best := plan
      bestV := v
      bestI := i
      first := false
    i := i + 1
  let xs := candFeatures e ev myDeck oppDeck (afterStates ev plans d0)
  let dec : Decision := { state := stateFeatures e ev myDeck oppDeck d0, cands := xs, chosen := bestI, target := targets }
  return (best, d0, ev, g, some dec)

/-- 老师打完这一回合（和 `lookTurn` 一样） -/
def teacherTurn (e : Enc) (cfg : SearchCfg) (lc : LookCfg) (myDeck oppDeck : String) (det : Det) :
    Nat → Rng → State → State × Rng × Log × Array Decision
  | 0, g, s => (s, g, [], #[])
  | fuel + 1, g, s =>
    if s.gameOver then (s, g, [], #[])
    else
      let (plan, d0, ev, g, dec) := teacherPlan e cfg lc myDeck oppDeck det g s
      let (s, g, done, again) := execChecked ev plan g s d0 []
      let ds := match dec with | some d => #[d] | none => #[]
      if again then
        let (s, g, more, ds') := teacherTurn e cfg lc myDeck oppDeck det fuel g s
        (s, g, done ++ more, ds ++ ds')
      else (s, g, done, ds)

def teacherTurnFn (e : Enc) (ag : Agent) : TurnFn := fun myDeck oppDeck g s =>
  teacherTurn e ag.cfg ag.look myDeck.name oppDeck.name (listDet ag myDeck oppDeck) 20 g s

/-! ## 搜索当老师（专家迭代）：网络加推演自我对战，记下决策点

和 AlphaZero 一样，「网络加推演」（`netLookPlan`）比网络自己选得好（第 8 条），所以可以拿它当老师：
网络学老师的选择，学完的网络加推演当下一轮的老师。

老师和 `netLookPlan` 只差一处：留下哪 `k` 个计划去推演，不是取网络的分最高的 `k` 个，而是按网络自己的概率
`softmax(scale · 分)` 不放回地抽 `k` 个（Gumbel-top-k：每个分乘 `scale` 再加一个 Gumbel 噪声，取最高的 `k` 个，
见 Danihelka 等 2022 的 Gumbel AlphaZero）。不这样的话，网络排在第 `k` 名以后的计划永远不会被推演，排错了也改不过来。
候选计划不多于 `k` 个时全部推演，不抽。最后和 `netLookPlan` 一样选推演的平均最高的。

记下的决策点：全部候选计划的特征、选了第几个，以及推演过的计划在 `lc.worlds` 个世界里的平均胜率（没推演的是 NaN）。 -/

/-- 一个 Gumbel 噪声 `−log(−log u)`，`u` 在 (0, 1) 里均匀（取 53 位） -/
def gumbel (g : Rng) : Float × Rng :=
  let (x, g) := g.next
  let u := ((x >>> 11).toFloat + 0.5) / 9007199254740992.0
  (-Float.log (-Float.log u), g)

/-- 按 `softmax(scale · xs)` 不放回地抽 `k` 个的位置（Gumbel-top-k），按原来的顺序排好 -/
def gumbelTopK (k : Nat) (scale : Float) (xs : Array Float) (g : Rng) : Array Nat × Rng := Id.run do
  let mut g := g
  let mut ys : Array Float := #[]
  for x in xs do
    let (e, g') := gumbel g
    ys := ys.push (scale * x + e)
    g := g'
  return (topK k ys, g)

/-- 专家迭代的老师选一个计划（见上），同时记下决策点 -/
def expertPlan (cfg : SearchCfg) (lc : LookCfg) (k : Nat) (net : Mlp) (vnet : Option Mlp) (myDeck oppDeck : String)
    (det : Det) (g : Rng) (s : State) : List Action × State × Eval × Rng × Option Decision := Id.run do
  let ((d0, ev, _), g) := det g s
  match cfg.lethal d0 with
  | some l => return (l, d0, ev, g, none)
  | none =>
  let (plans, g) := searchPlans ev cfg lc.plans g d0
  if plans.size ≤ 1 then return ((plans[0]?.map (·.1)).getD [], d0, ev, g, none)
  let xs := candFeatures net.enc ev myDeck oppDeck (afterStates ev plans d0)
  let (keep, g) := if k ≥ plans.size then ((List.range plans.size).toArray, g)
    else gumbelTopK k net.scale (xs.map net.forward) g
  let mut g := g
  let mut worlds : Array (State × Eval × Eval × Rng) := #[]
  for _ in [0:lc.worlds] do
    let ((d, wev, oev), g') := det g s
    let (r, g'') := g'.next
    worlds := worlds.push (d, wev, oev, ⟨r⟩)
    g := g''
  let mut best : List Action := []
  let mut bestV : Int := 0
  let mut bestI := 0
  let mut first := true
  let mut targets : Array Float := Array.replicate plans.size (0.0 / 0.0)
  for i in keep do
    let plan := (plans[i]?.map (·.1)).getD []
    let v := (worlds.map fun (d, wev, oev, r) =>
      replyValue (rolloutEval vnet myDeck oppDeck wev) oev plan r d).foldl (· + ·) 0
    targets := targets.set! i (Float.ofInt v / (1e9 * lc.worlds.toFloat))
    if first || v > bestV then
      best := plan
      bestV := v
      bestI := i
      first := false
  let br : Branch := { real := s, d0, ev, plans := keep.map fun i => (i, (plans[i]?.map (·.1)).getD []) }
  let dec : Decision := { state := stateFeatures net.enc ev myDeck oppDeck d0, cands := xs, chosen := bestI, target := targets,
                          branch := some br }
  return (best, d0, ev, g, some dec)

/-- 专家迭代的老师打完这一回合（和 `teacherTurn` 一样） -/
def expertTurn (cfg : SearchCfg) (lc : LookCfg) (k : Nat) (net : Mlp) (vnet : Option Mlp) (myDeck oppDeck : String)
    (det : Det) : Nat → Rng → State → State × Rng × Log × Array Decision
  | 0, g, s => (s, g, [], #[])
  | fuel + 1, g, s =>
    if s.gameOver then (s, g, [], #[])
    else
      let (plan, d0, ev, g, dec) := expertPlan cfg lc k net vnet myDeck oppDeck det g s
      let (s, g, done, again) := execChecked ev plan g s d0 []
      let ds := match dec with | some d => #[d] | none => #[]
      if again then
        let (s, g, more, ds') := expertTurn cfg lc k net vnet myDeck oppDeck det fuel g s
        (s, g, done ++ more, ds ++ ds')
      else (s, g, done, ds)

/-- 专家迭代的老师：候选计划、`lin`、补全和推演按 `ag`（比如 `q-look:12:8`）的设置，网络 `net` 抽 `k` 个计划去推演；
给了价值网络 `vnet` 时，推演最后的打分用它（`rolloutEval`） -/
def expertTurnFn (ag : Agent) (net : Mlp) (k : Nat) (vnet : Option Mlp := none) : TurnFn := fun myDeck oppDeck g s =>
  expertTurn ag.cfg ag.look k net vnet myDeck.name oppDeck.name (listDet ag myDeck oppDeck) 20 g s

/-- 普通的 AI 也当成 `TurnFn`（不记决策点） -/
def plainTurnFn (ag : Agent) : TurnFn := fun myDeck oppDeck g s =>
  let (s, g, log) := ag.turn myDeck oppDeck g s
  (s, g, log, #[])

/-! ## 记录决策点的对局 -/

/-- 打一局（和 `gameLen` 一样的规则），记下双方的决策点（`true` 是先手的）。返回结果和决策点。 -/
def gameLog (g : Rng) (a b : Deck) (ta tb : TurnFn) (turns : Nat := turnCap) :
    Result × Array (Decision × Bool) :=
  let (s, g) := setup g a b
  let rec loop : Nat → Rng → State → Bool → Array (Decision × Bool) → Result × Array (Decision × Bool)
    | 0, _, _, _, acc => (.draw, acc)
    | t + 1, g, s, first, acc =>
      match resultOf s first with
      | some r => (r, acc)
      | none =>
        let (s, g, _, ds) := if first then ta a b g s else tb b a g s
        let acc := acc ++ ds.map (·, first)
        match resultOf s first with
        | some r => (r, acc)
        | none => loop t g s.endTurn (!first) acc
  loop turns g s true #[]

/-- 从一个回合开始的局面 `s`（轮到的一方是不是先手是 `first`，还剩 `turns` 个回合，和 `gameLog` 的计数一样）
接着打到结束，先手用 `ta`、后手用 `tb`：返回结果（从先手的角度） -/
def playFrom (a b : Deck) (ta tb : TurnFn) : Nat → Rng → State → Bool → Result
  | 0, _, _, _ => .draw
  | t + 1, g, s, first =>
    match resultOf s first with
    | some r => r
    | none =>
      let (s, g, _, _) := if first then ta a b g s else tb b a g s
      match resultOf s first with
      | some r => r
      | none => playFrom a b ta tb t g s.endTurn (!first)

/-- 一个反事实分支（第 10 条）：在决策点的真实局面里执行计划 `plan`（看到的和补全的世界不一样、要重新想时，
用 `ta` 或 `tb` 打完这一回合），对手用 `tb` 或 `ta` 打一回合，到自己的下一个回合开始（抽了牌、费用回满），
记下这个局面的特征（`fa` 或 `fb`，和 `gameLogV` 的一样）；再用 `ta`、`tb` 打到结束。
这就是推演最后用价值网络打分的那个时刻（`rolloutEval`），只是对手的回应和后面的对局是真的打出来的，不是模型估的。
`first` 是做决定的一方是不是先手，`t` 是这一回合打完以后还剩的回合数（`gameLog` 的计数）。
到自己的下一个回合开始之前已经分出胜负（或者回合数用完）的不记，返回 `none`：推演遇到这种情况用的是真实的结果。
返回特征和结果（从先手的角度）。 -/
def branchOut (a b : Deck) (ta tb : TurnFn) (fa fb : State → FloatArray) (first : Bool) (t : Nat)
    (br : Branch) (g : Rng) (plan : List Action) : Option (FloatArray × Result) :=
  let (s, g, _, again) := execChecked br.ev plan g br.real br.d0 []
  let (s, g) := if again then
      let (s, g, _, _) := if first then ta a b g s else tb b a g s
      (s, g)
    else (s, g)
  if (resultOf s first).isSome then none else
  match t with
  | 0 => none
  | t + 1 =>
    let s := s.endTurn
    if (resultOf s (!first)).isSome then none else
    let (s, g, _, _) := if first then tb b a g s else ta a b g s
    if (resultOf s (!first)).isSome then none else
    match t with
    | 0 => none
    | t + 1 =>
      let u := s.endTurn
      if (resultOf u first).isSome then none else
      some (if first then fa u else fb u, playFrom a b ta tb (t + 1) g u first)

/-- 一个反事实分支的记录：自己下一个回合开始的局面的特征、做决定的一方是不是先手、做决定的回合（从 0 数）、
这一局的第几个决策点（双方一起数，从 0 数）、推演过的计划里的第几个、是不是老师选的那个，和这个分支打完的结果 -/
structure BranchRec where
  feats : FloatArray
  first : Bool
  turn : Nat
  dec : Nat
  plan : Nat
  chosen : Bool
  result : Result

/-- 和 `gameLog` 一样打一局（同一个随机数、同样的步骤，结果和决策点都一样），另外在每个回合开始时（轮到的一方还没动）
记下这一方的局面特征，给价值网络当训练数据。`fa`、`fb` 分别从先手、后手的角度算特征（`stateFeatures`）。
这里在真实的局面上算：特征只用这一方看得到的信息，和在补全的世界里算的一样。和决策点不同，
有斩杀的回合和只有一个计划的回合也记。返回结果、决策点、回合开始的记录（特征、是不是先手、第几个回合，从 0 数）
和反事实分支的记录。

给了 `branch`（先手、后手打分支用的 `TurnFn` 和一个种子）时，每个带着 `Decision.branch` 的决策点
把推演过的每个计划各做一个分支（`branchOut`）。分支用自己的随机数（种子和决策点的真实局面的哈希），
同一个决策点的几个分支用同一个（共同随机数），不动这一局的随机数，所以这一局本身和不做分支时一样。 -/
def gameLogV (g : Rng) (a b : Deck) (ta tb : TurnFn) (fa fb : State → FloatArray) (turns : Nat := turnCap)
    (branch : Option (TurnFn × TurnFn × UInt64) := none) :
    Result × Array (Decision × Bool) × Array (FloatArray × Bool × Nat) × Array BranchRec :=
  let (s, g) := setup g a b
  let rec loop : Nat → Rng → State → Bool → Array (Decision × Bool) → Array (FloatArray × Bool × Nat) →
      Array BranchRec → Result × Array (Decision × Bool) × Array (FloatArray × Bool × Nat) × Array BranchRec
    | 0, _, _, _, acc, vs, bs => (.draw, acc, vs, bs)
    | t + 1, g, s, first, acc, vs, bs =>
      match resultOf s first with
      | some r => (r, acc, vs, bs)
      | none =>
        let turn := turns - (t + 1)
        let vs := vs.push (if first then fa s else fb s, first, turn)
        let (s, g, _, ds) := if first then ta a b g s else tb b a g s
        let bs := match branch with
          | none => bs
          | some (pa, pb, seed) => Id.run do
            let mut bs := bs
            for j in [0:ds.size] do
              let some br := ds[j]!.branch | continue
              let r : Rng := ⟨stateKey br.real ^^^ seed⟩
              for q in [0:br.plans.size] do
                let (idx, plan) := br.plans[q]!
                if let some (x, res) := branchOut a b pa pb fa fb first t br r plan then
                  bs := bs.push { feats := x, first, turn, dec := acc.size + j, plan := q,
                                  chosen := idx == ds[j]!.chosen, result := res }
            return bs
        let acc := acc ++ ds.map (·, first)
        match resultOf s first with
        | some r => (r, acc, vs, bs)
        | none => loop t g s.endTurn (!first) acc vs bs
  loop turns g s true #[] #[] #[]

/-! ## 写给 numpy 读的文件 -/

/-- 小端的 32 位浮点数 -/
def pushF32 (b : ByteArray) (x : Float) : ByteArray :=
  let u := x.toFloat32.toBits
  ((b.push u.toUInt8).push (u >>> 8).toUInt8 |>.push (u >>> 16).toUInt8).push (u >>> 24).toUInt8

def pushFeats (b : ByteArray) (x : FloatArray) : ByteArray := x.foldl pushF32 b

end Hearthstone.Net
