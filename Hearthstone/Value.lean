import Hearthstone.Sim
import Hearthstone.Knapsack

/-!
# 学出来的局面评估：每套牌的胜率（第五步）

前几步的 AI 给局面打分用的是**线性的局面分**（`score`）：每一项（随从的身材、手牌数、生命值……）乘一个权重加起来，
权重是手定的（第三步用自我对战调过）。这里换成**估计「从这个局面开始，我最后赢的概率」**：

`V(s) = σ(θ · φ(s))`，`σ(z) = 1 / (1 + e^(−z))`（逻辑回归），

* `φ(s)` 是局面的特征（`features`）：原来局面分里的那些项（双方分开算）、原来的局面分本身，
  以及**全局的特征**：
  - **斩杀线（时钟）**：下回合我能打出的最大伤害（场上随从的攻击力、武器、手里的直伤和冲锋随从、英雄技能，
    按下回合的费用挑最好的组合；这是一个背包问题，`Knapsack.lean` 证明了动态规划求出的是最大值）够不够打死对手；
    对手场上的攻击力加武器、英雄技能够不够打死我。两边各有「够不够」和「打掉几成血」两个特征。
  - **下回合的费用能不能用满**（曲线）：手里的牌按下回合的费用最多能花掉几成（同样是背包）。
  - 回合数，以及「生命值 × 回合数」：同样的生命值，在前期和后期意味着不同的东西
    （快攻牌要在前几回合把对手打低，控制牌到了后期就不那么在乎对手的生命值）。
  - 牌库还剩几张（疲劳）。
* `θ` 是系数，**每套牌一组**，从自我对战的结果学出来（`Learn.lean`）：记下每个回合结束时的局面，
  和这一局最后谁赢了，用逻辑回归拟合（蒙特卡洛估计）。实际用的是 `global` 模式：
  只学「原来的局面分」的倍数和全局特征的系数，随从、手牌这些局部的项仍然按原来的权重算。
  所有特征都学的模型在测试集上预测得更准，但用来下棋时效果在几代之间忽高忽低，只学全局特征的更稳定（见 README）：
  预测胜率和「比较同一回合的几种打法」不是一回事，局部的项在对局之间的相关性
  （比如对手手牌多，往往说明对手的打法偏慢）未必是同一回合里选这种打法的后果。
* 两种时刻分开学：自己刚打完一回合（轮到对手），和对手刚打完一回合（轮到自己）。
  搜索给自己回合结束时的局面打分用前一种（`Eval.cur`），推演完对手的回应之后用后一种（`Eval.other`）。

**为什么是贝尔曼方程**：胜率满足 `V(s) = max_a E[V(s')]`：选最好的打法，对看不到的牌和随机结果取期望。
AI 的搜索做的就是这件事：整回合搜索在自己的回合里取最大值，考虑对手的 AI 在补全的局面上对对手的回应取平均，
到对手回应完就停下，用学出来的 `V` 代替后面的所有回合。`ahead` 再多展开一层：
平均分最高的几个计划，在对手回应之后再搜索自己的下一回合，取最大值（`Sim.lean` 的 `aheadValue`）。
学 `V` 用的是 AI 自己打出来的对局（估计的是「按这个 AI 打下去」的胜率）；用新的 `V` 打出新的对局、再学一次，
就是**近似的策略迭代**。

AI 只比较分数的大小、求平均（`Eval`），所以胜率乘 10⁹ 取整就能直接代替原来的局面分。
求平均时，平均的是胜率（期望胜率），这比平均线性的局面分更有意义。

**这一步的结果是统计结论**：系数是从有限的对局里估计出来的，AI 好不好要靠对局验证。
-/

namespace Hearthstone.Value

open Hearthstone Hearthstone.Sim Hearthstone.Knapsack

/-! ## 伤害潜力 -/

/-- 一张牌从手里打出去，马上最多能对敌方英雄造成多少伤害：法术的直伤、冲锋随从的攻击力、武器的攻击力。
在空场面、10 费、对手 30 血的局面里把这张牌的每一种打法都试一遍（随机法术抽一次结果）。 -/
def burnOf (c : Card) : Nat := Id.run do
  let s : State := { me := { mana := 10, maxMana := 10, hand := [c] }, opp := {} }
  let mut best := 0
  for a in aiActions s do
    let r : Option State := match s.step a with
      | some s' => some s'
      | none => (samplePlayRandom ⟨12345⟩ s a).map (·.1)
    if let some (s' : State) := r then
      let dealt := 30 - s'.opp.hero.hp
      let charge := ((s'.me.board.filter (·.charge)).map (·.atk)).sum
      let weapon := (s'.me.weapon.map (·.atk)).getD 0
      best := max best (dealt + charge + weapon)
  return best

/-- 英雄技能对敌方英雄的伤害（同样在空场面上试） -/
def heroPowerBurnOf (h : HeroPower) : Nat := Id.run do
  let s : State := { me := { mana := 10, maxMana := 10, heroPower := some h }, opp := {} }
  let mut best := 0
  for a in aiActions s do
    if let some s' := s.step a then
      best := max best (30 - s'.opp.hero.hp + (s'.me.weapon.map (·.atk)).getD 0)
  return best

/-- 十六套牌（`pool16`）里每一张牌的伤害潜力（只算一次；每张牌的值只和这张牌有关，
所以前八套牌的牌和只算八套牌时一样） -/
def burnTable : Std.HashMap String Nat :=
  (pool16.flatMap (·.cards)).foldl
    (fun m c => if m.contains c.name then m else m.insert c.name (burnOf c)) {}

def heroPowerTable : Std.HashMap String Nat :=
  pool16.foldl (fun m d =>
    if m.contains d.heroPower.name then m else m.insert d.heroPower.name (heroPowerBurnOf d.heroPower)) {}

def burn (c : Card) : Nat := (burnTable.get? c.name).getD 0

def heroPowerBurn (p : Player) : Nat :=
  (p.heroPower.map fun h => (heroPowerTable.get? h.name).getD 0).getD 0

/-! ## 特征 -/

/-- 特征的名字（顺序和 `features` 一样） -/
def featureNames : List String :=
  [ "常数", "我方随从攻击", "我方随从生命", "敌方随从攻击", "敌方随从生命",
    "我方嘲讽生命", "敌方嘲讽生命", "我方圣盾攻击", "敌方圣盾攻击", "我方随从特效", "敌方随从特效",
    "我方武器", "敌方武器", "我方手牌", "敌方手牌", "我方奥秘", "敌方奥秘",
    "我方生命", "我方生命(15以下)", "我方生命(8以下)", "敌方生命", "敌方生命(15以下)", "敌方生命(8以下)",
    "回合", "我下回合能斩杀", "对手下回合能斩杀", "我的伤害/对手生命", "对手的伤害/我的生命",
    "下回合费用用满", "手里的伤害", "我方牌库", "敌方牌库", "敌方生命×回合", "我方生命×回合",
    "原来的局面分/100" ]

def nFeatures : Nat := featureNames.length

/-- 系数的符号约束（`learn … signs`）：1 是系数不能小于 0，−1 是不能大于 0，0 是不限制。
约束的都是「其他不变时，胜率应该怎么变」的常识：对手的生命越少、我下回合能打出的伤害越多、我的生命越多、
对手能打我的伤害越少，胜率都不会更低；原来的局面分越高也不会更低。
这些特征里有对手的生命（斩杀线、「我的伤害/对手生命」、「敌方生命×回合」），所以有了约束，
学出来的胜率对对手的生命是单调不增的，对我的生命是单调不减的。
不加约束时，从对局里学到的相关性可能是反的（比如对手场上的伤害越多，胜率反而越高），
AI 搜索时就会去「刷」这个特征（故意不解场），见 README「学出来的胜率为什么让奥秘猎人打得更差」。 -/
def featureSigns : Array Int := Id.run do
  let mut a := Array.replicate nFeatures 0
  for (i, sg) in [(17, 1), (18, 1), (19, 1), (20, -1), (21, -1), (22, -1),
      (24, 1), (25, -1), (26, 1), (27, -1), (29, 1), (32, -1), (33, 1), (34, 1)] do
    a := a.set! i sg
  return a

/-- 局面的特征，从 `me` 的角度（`opp` 是对手）。只用 `me` 看得到的信息：对手的手牌只看张数。 -/
def features (me opp : Player) : FloatArray := Id.run do
  let f (n : Nat) : Float := n.toFloat
  let atk (p : Player) : Nat := (p.board.map fun m => m.atk - m.tempAtk).sum
  let hp (p : Player) : Nat := (p.board.map (·.hp)).sum
  let tauntHp (p : Player) : Nat := ((p.board.filter (·.taunt)).map (·.hp)).sum
  let shieldAtk (p : Player) : Nat := ((p.board.filter (·.divineShield)).map fun m => m.atk - m.tempAtk).sum
  let extras (p : Player) : Nat := (p.board.map fun m =>
    (if m.deathrattle.isSome then 1 else 0) + (if m.reborn.isSome then 1 else 0)
      + (if m.trigger.isSome then 1 else 0) + (if m.aura.isSome then 1 else 0) + m.spellDamage).sum
  let weapon (p : Player) : Nat := (p.weapon.map fun w => w.atk * w.durability).getD 0
  let weaponAtk (p : Player) : Nat := (p.weapon.map (·.atk)).getD 0
  let life (p : Player) : Nat := p.hero.hp + p.hero.armor
  let next := min 10 (me.maxMana + 1) - me.overload
  let handBurn := knapsack next ((2, heroPowerBurn me) :: me.hand.map fun c => (c.cost, burn c))
  let curve := knapsack next (me.hand.map fun c => (c.cost, c.cost))
  let myReach := atk me + weaponAtk me + handBurn
  let oppReach := atk opp + weaponAtk opp + heroPowerBurn opp
  let ml := life me
  let ol := life opp
  let turn := me.maxMana
  let ratio (a b : Nat) : Float := if b = 0 then 1 else min 1 (f a / f b)
  let xs : Array Float :=
    #[1, f (atk me), f (hp me), f (atk opp), f (hp opp),
      f (tauntHp me), f (tauntHp opp), f (shieldAtk me), f (shieldAtk opp), f (extras me), f (extras opp),
      f (weapon me), f (weapon opp), f (min me.hand.length 10), f (min opp.hand.length 10),
      f (me.secrets.length + me.dormant.length), f (opp.secrets.length + opp.dormant.length),
      f ml, f (min ml 15), f (min ml 8), f ol, f (min ol 15), f (min ol 8),
      f turn, (if myReach ≥ ol then 1 else 0), (if oppReach ≥ ml then 1 else 0),
      ratio myReach ol, ratio oppReach ml,
      (if next = 0 then 1 else f curve / f next), f handBurn,
      f (min me.deck.length 5), f (min opp.deck.length 5),
      f ol * f turn / 10, f ml * f turn / 10,
      Float.ofInt (playerScore {} true me - playerScore {} false opp) / 100]
  return ⟨xs⟩

/-! ## 特权特征：只在训练时用

模拟器知道对手的手牌和双方牌库的顺序。下面的特征用到这些看不到的信息，只用来学一个**老师**
（训练时给局面估胜率，见 `Learn.lean` 的 `priv`），AI 打牌时不用。 -/

/-- 一张随从牌的身材（攻击 + 生命）；连击、抉择牌看第一种，不是随从牌是 0 -/
def minionStats : CardKind → Nat
  | .minion m => m.atk + m.hp
  | .combo b _ => minionStats b
  | .choose a _ => minionStats a
  | _ => 0

def privNames : List String :=
  [ "对手下回合的伤害(看穿手牌)", "对手下回合能斩杀(看穿手牌)", "对手的伤害(看穿手牌)/我的生命",
    "对手下回合费用用满(看穿手牌)", "对手手里随从的身材/10", "我接下来两张牌的伤害",
    "我下一张牌下回合能打出", "我下回合费用用满(知道下一张牌)" ]

def nPriv : Nat := privNames.length

/-- 特权特征，从 `me` 的角度（`opp` 是对手）：看穿对手的手牌和双方牌库的顺序。
对手下回合能用的牌是他的手牌加上下回合抽到的那张（牌库顶），我下回合能用的是我的手牌加上牌库顶的那张。 -/
def privFeatures (me opp : Player) : FloatArray := Id.run do
  let f (n : Nat) : Float := n.toFloat
  let atk (p : Player) : Nat := (p.board.map fun m => m.atk - m.tempAtk).sum
  let weaponAtk (p : Player) : Nat := (p.weapon.map (·.atk)).getD 0
  let life (p : Player) : Nat := p.hero.hp + p.hero.armor
  let oNext := min 10 (opp.maxMana + 1) - opp.overload
  let mNext := min 10 (me.maxMana + 1) - me.overload
  let oCards := opp.hand ++ opp.deck.take 1
  let mCards := me.hand ++ me.deck.take 1
  let oBurn := knapsack oNext ((2, heroPowerBurn opp) :: oCards.map fun c => (c.cost, burn c))
  let oReach := atk opp + weaponAtk opp + oBurn
  let oCurve := knapsack oNext (oCards.map fun c => (c.cost, c.cost))
  let mCurve := knapsack mNext (mCards.map fun c => (c.cost, c.cost))
  let ml := life me
  let ratio (a b : Nat) : Float := if b = 0 then 1 else min 1 (f a / f b)
  let xs : Array Float :=
    #[f oBurn, (if oReach ≥ ml then 1 else 0), ratio oReach ml,
      (if oNext = 0 then 1 else f oCurve / f oNext), f (opp.hand.map (minionStats ·.kind)).sum / 10,
      f ((me.deck.take 2).map burn).sum,
      (match me.deck.head? with | some c => if c.cost ≤ mNext then 1 else 0 | none => 0),
      (if mNext = 0 then 1 else f mCurve / f mNext)]
  return ⟨xs⟩

/-! ## 学出来的胜率 -/

/-- 一套牌的系数：两种时刻各一组（长度是 `nFeatures`），存的是系数乘 10⁶ 取整 -/
structure ValueModel where
  /-- 自己刚打完一回合（轮到对手） -/
  atEnd : Array Int
  /-- 对手刚打完一回合（轮到自己） -/
  atStart : Array Int
  deriving Repr, Inhabited

/-- `θ · x`（`θ` 是乘过 10⁶ 的整数） -/
def dot (θ : Array Int) (x : FloatArray) : Float := Id.run do
  let mut acc := 0
  for i in [0:min θ.size x.size] do
    acc := acc + Float.ofInt θ[i]! * x[i]!
  return acc / 1000000

def sigmoid (z : Float) : Float := 1 / (1 + Float.exp (-z))

/-- 胜率乘 10⁹ 取整（AI 只比较大小、求平均，所以可以直接代替局面分） -/
def toScore (p : Float) : Int := Int.ofNat (p * 1000000000).round.toUInt64.toNat

def winScore : Int := 1000000000

/-- 学出来的胜率当作局面评估：`cur` 是刚打完的一方，`other` 是另一方（轮到他） -/
def ValueModel.eval (m : ValueModel) : Eval where
  cur s := if s.won then winScore else if s.meDead then 0
    else toScore (sigmoid (dot m.atEnd (features s.me s.opp)))
  other s := if s.won then 0 else if s.meDead then winScore
    else toScore (sigmoid (dot m.atStart (features s.opp s.me)))

end Hearthstone.Value
