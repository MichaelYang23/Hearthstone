import Std.Data.HashSet
import Hearthstone.ExactLethal
import Hearthstone.RobustLethal
import Hearthstone.ProbLethal
import Hearthstone.SecretBelief
import Hearthstone.Infer
import Hearthstone.Random
import Hearthstone.RealCards

/-!
# 模拟对局

用规则引擎从头到尾打完整局：洗牌、起手换牌、后手的幸运币、每回合抽牌和疲劳，
双方各由一个 AI 操作。跑大量对局，统计每两套牌之间的胜率，得到一张对阵表，
交给元博弈（`MetaSim.lean`）。

**这里得到的是统计结论，不是证明**：胜率是有限次对局的频率，有抽样误差；
而且它是「这个 AI 打这几套牌」的胜率，AI 打得不好，结论就跟着偏。
规则引擎本身是证明过性质的那一个，但 AI 的决策和随机数没有任何证明。

开局：双方洗牌，先手摸 3 张、后手摸 4 张，费用大于 3 的牌换掉（`openHand`），后手再拿一张幸运币。
双方合计 89 个回合还没分出胜负算平局（`turnCap`，和真实游戏一样；以前是 60 个回合，
命令行加 `turns=60` 可以重现以前的结果）。

AI 有三种（`Level`），都先做同一件事：对手生命值加护甲不超过 20 时，先找 4 步以内的斩杀
（只用打敌方英雄、不指定目标、或者打敌方嘲讽随从的动作，最多试 3000 个局面，`findLethalAI`）。
整回合搜索和考虑对手的 AI 设置了 `SearchCfg.exact` 时（名字前加 `xl-`），`findLethalAI` 没找到还会用
证明过可靠、完备的判定再找一次（`ExactLethal.lean` 的 `exactLethal`，见 `SearchCfg.lethal`）。
名字前加 `xr-` 时，对手的奥秘猜不准的话，先找不管对手是哪个奥秘都能斩杀的打法（`RobustLethal.lean`）；
`xs-` 时，找不到这样的打法就不走找斩杀这条捷径，照常搜索。
`xp-` 时和 `xs-` 一样，再算出斩杀成功的概率最大的打法（`ProbLethal.lean`），把「试这条斩杀」当成一个候选计划，
和照常搜索出来的计划一起比（见 `Gamble`）。`xd-` 时和 `xs-` 一样，再加上防守：选出的计划打完以后一定会被对手斩杀，
而别的计划不会，就换成别的（见 `SearchCfg.defend`）。
1. **贪心**（`aiStep`）：试每一个合法动作，算出做完之后的局面分（`score`），选分数最高的；
   不比现在高就结束回合。随机法术抽 6 次结果取平均分，发现选分数最高的那张。
   幸运币单独处理：和「之后最好的一个动作」一起算。
2. **整回合搜索**（`searchTurn`）：用束搜索试这一回合的动作序列，只给回合结束时的局面打分，
   选分数最高的序列执行（见「整回合搜索」一节）。
3. **考虑对手**（`lookTurn`）：看不到的牌随机补全，在补全的局面里做整回合搜索，
   再推演对手下一回合的回应，选对手回合结束后局面分最高的计划（见「考虑对手」一节）。
前两种 AI 在真实的局面上试动作，所以其实「看得到」对手的手牌、奥秘和自己牌库的顺序；第三种看不到。
随从都放在最右边。

局面分（`score`，权重是 `Weights`）：双方场上随从的身材和关键词、武器、手牌数、奥秘数，
以及双方英雄的生命值加护甲。英雄生命值越低，每一点越值钱（15 以下翻倍，8 以下再翻倍），
所以对手残血时 AI 会更倾向打脸，自己残血时会更倾向解场。
-/

namespace Hearthstone.Sim

open Hearthstone Hearthstone.RealCards

-- 局面的哈希（`Hashable` 和 `stateKey`）在 `ExactLethal.lean` 里

/-! ## 伪随机数（splitmix64） -/

structure Rng where
  state : UInt64

def Rng.next (g : Rng) : UInt64 × Rng :=
  let s := g.state + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

/-- `0` 到 `n - 1` 之间的一个数 -/
def Rng.below (g : Rng) (n : Nat) : Nat × Rng :=
  let (x, g) := g.next
  (x.toNat % (max n 1), g)

/-- 洗牌（Fisher–Yates） -/
def shuffle {α : Type} (g : Rng) (l : List α) : List α × Rng := Id.run do
  let mut a := l.toArray
  let mut g := g
  for i in [0:a.size] do
    let j := a.size - 1 - i
    let (k, g') := g.below (j + 1)
    g := g'
    a := a.swapIfInBounds j k
  return (a.toList, g)

/-- 按概率抽一个结果 -/
def sample {α : Type} (g : Rng) (d : Dist α) : Option α × Rng :=
  let (x, g) := g.next
  let u : Rat := ((x >>> 11).toNat : Rat) / ((2 ^ 53 : Nat) : Rat)
  let rec go (u : Rat) : Dist α → Option α
    | [] => none
    | [(_, a)] => some a
    | (p, a) :: rest => if u < p then some a else go (u - p) rest
  (go u d, g)

/-! ## 局面分

局面分的每一项都乘一个权重（`Weights`），默认值是最初手定的那一组。 -/

/-- 局面分的权重 -/
structure Weights where
  /-- 我方随从：每点攻击力（本回合临时的攻击力不算） -/
  atk : Int := 2
  /-- 我方随从：每点生命值 -/
  hp : Int := 1
  /-- 敌方随从：每点攻击力 -/
  oppAtk : Int := 2
  /-- 敌方随从：每点生命值 -/
  oppHp : Int := 1
  taunt : Int := 2
  /-- 圣盾：乘攻击力 -/
  shield : Int := 1
  /-- 风怒：乘攻击力 -/
  windfury : Int := 1
  deathrattle : Int := 2
  reborn : Int := 2
  lifesteal : Int := 1
  poisonous : Int := 3
  /-- 每点法术伤害 -/
  spellDamage : Int := 2
  trigger : Int := 2
  aura : Int := 2
  /-- 武器：乘攻击力和耐久度 -/
  weapon : Int := 1
  /-- 每张手牌（最多算 10 张） -/
  hand : Int := 2
  /-- 每个奥秘 -/
  secret : Int := 3
  /-- 我方英雄生命值加护甲：每一点，15 以下的每一点再加，8 以下的每一点再加 -/
  life : Int := 1
  life15 : Int := 1
  life8 : Int := 2
  /-- 对方英雄生命值加护甲：同上 -/
  oppLife : Int := 1
  oppLife15 : Int := 1
  oppLife8 : Int := 2
  /-- 赢了的分（输了是它的相反数） -/
  win : Int := 100000
  deriving Repr, Inhabited, BEq

/-- 所有权重乘 `k`（`k > 0` 时 AI 的决定不变，见 `score_scale`） -/
def Weights.scale (k : Int) (w : Weights) : Weights :=
  { atk := k * w.atk, hp := k * w.hp, oppAtk := k * w.oppAtk, oppHp := k * w.oppHp,
    taunt := k * w.taunt, shield := k * w.shield,
    windfury := k * w.windfury, deathrattle := k * w.deathrattle, reborn := k * w.reborn,
    lifesteal := k * w.lifesteal, poisonous := k * w.poisonous, spellDamage := k * w.spellDamage,
    trigger := k * w.trigger, aura := k * w.aura, weapon := k * w.weapon, hand := k * w.hand,
    secret := k * w.secret, life := k * w.life, life15 := k * w.life15, life8 := k * w.life8,
    oppLife := k * w.oppLife, oppLife15 := k * w.oppLife15, oppLife8 := k * w.oppLife8, win := k * w.win }

/-- 随从的分，`mine` 表示是不是我方的随从。本回合临时的攻击力不算（回合结束就没了）。 -/
def minionScore (w : Weights) (mine : Bool) (m : Minion) : Int :=
  let atk : Int := (m.atk - m.tempAtk : Nat)
  (if mine then w.atk else w.oppAtk) * atk + (if mine then w.hp else w.oppHp) * m.hp + (if m.taunt then w.taunt else 0) + (if m.divineShield then w.shield * atk else 0)
    + (if m.deathrattle.isSome then w.deathrattle else 0) + (if m.reborn.isSome then w.reborn else 0)
    + (if m.windfury then w.windfury * atk else 0) + (if m.lifesteal then w.lifesteal else 0)
    + (if m.poisonous then w.poisonous else 0) + w.spellDamage * m.spellDamage
    + (if m.trigger.isSome then w.trigger else 0) + (if m.aura.isSome then w.aura else 0)

/-- 英雄生命值（加护甲）的分：越低每一点越值钱 -/
def lifeScore (a b c : Int) (hp : Nat) : Int := a * hp + b * (min hp 15 : Nat) + c * (min hp 8 : Nat)

/-- 一方的分，`mine` 表示是不是自己（生命值的权重不同） -/
def playerScore (w : Weights) (mine : Bool) (p : Player) : Int :=
  (p.board.map (minionScore w mine)).sum
    + (match p.weapon with | some x => w.weapon * (x.atk * x.durability : Nat) | none => 0)
    + w.hand * (min p.hand.length 10 : Nat) + w.secret * (p.secrets.length + p.dormant.length : Nat)
    + (if mine then lifeScore w.life w.life15 w.life8 else lifeScore w.oppLife w.oppLife15 w.oppLife8)
        (p.hero.hp + p.hero.armor)

/-- 当前玩家的局面分 -/
def score (w : Weights) (s : State) : Int :=
  if s.won then w.win
  else if s.meDead then -w.win
  else playerScore w true s.me - playerScore w false s.opp

/-- 从对手（`s.opp`）的角度看的局面分 -/
def scoreOpp (w : Weights) (s : State) : Int :=
  if s.won then -w.win
  else if s.meDead then w.win
  else playerScore w true s.opp - playerScore w false s.me

/-- 局面评估：`cur` 是当前行动的玩家（`s.me`）的分，`other` 是另一方（`s.opp`）的分，越大越好。
AI 只用到这两个函数（比较大小、相加、求平均）。默认是用权重算的局面分（`Weights.eval`）。 -/
structure Eval where
  cur : State → Int
  other : State → Int

def Weights.eval (w : Weights) : Eval := ⟨score w, scoreOpp w⟩

/-! ### 权重乘一个正数，AI 的决定不变

AI 只做三件事：比较局面分的大小、把几个局面分加起来、求平均。局面分对权重是线性的（`score_scale`），
所以权重都乘同一个正数 `k`，所有的分都乘 `k`，大小关系不变（`score_scale_le`），AI 的每一个决定都不变。
（这里证明的是局面分的这两条；「AI 的每一个决定都不变」是从这两条看出来的，没有对整个 AI 写证明。）
调权重（`Tune.lean`）时先把默认权重乘 4，就是为了能做比 1 小的调整。 -/

theorem ite_scale (c : Prop) [Decidable c] (k x : Int) :
    (if c then k * x else 0) = k * (if c then x else 0) := by
  split <;> simp

theorem ite_scale2 (c : Bool) (k x y : Int) :
    (if c = true then k * x else k * y) = k * (if c = true then x else y) := by
  split <;> simp

theorem minionScore_scale (k : Int) (w : Weights) (mine : Bool) (m : Minion) :
    minionScore (w.scale k) mine m = k * minionScore w mine m := by
  simp only [minionScore, Weights.scale]
  simp only [Int.mul_assoc, ite_scale, ite_scale2]
  simp only [Int.mul_add]

theorem sum_scale (k : Int) (l : List Int) : (l.map (k * ·)).sum = k * l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.sum_cons, Int.mul_add, ih]

theorem lifeScore_scale (k a b c : Int) (hp : Nat) :
    lifeScore (k * a) (k * b) (k * c) hp = k * lifeScore a b c hp := by
  unfold lifeScore; simp only [Int.mul_assoc, Int.mul_add]

theorem playerScore_scale (k : Int) (w : Weights) (mine : Bool) (p : Player) :
    playerScore (w.scale k) mine p = k * playerScore w mine p := by
  have h : p.board.map (minionScore (w.scale k) mine) = (p.board.map (minionScore w mine)).map (k * ·) := by
    simp [List.map_map, Function.comp_def, minionScore_scale]
  unfold playerScore
  rw [h, sum_scale]
  dsimp only [Weights.scale]
  cases mine <;> cases p.weapon <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, lifeScore_scale, Int.mul_assoc, Int.mul_add, Int.mul_zero]

/-- **局面分对权重是线性的**：权重都乘 `k`，局面分也乘 `k` -/
theorem score_scale (k : Int) (w : Weights) (s : State) : score (w.scale k) s = k * score w s := by
  unfold score
  split
  · rfl
  · split
    · simp [Weights.scale, Int.mul_neg]
    · rw [playerScore_scale, playerScore_scale, Int.mul_sub]

theorem scoreOpp_scale (k : Int) (w : Weights) (s : State) : scoreOpp (w.scale k) s = k * scoreOpp w s := by
  unfold scoreOpp
  split
  · simp [Weights.scale, Int.mul_neg]
  · split
    · rfl
    · rw [playerScore_scale, playerScore_scale, Int.mul_sub]

/-- **权重乘一个正数，两个局面谁的分高不变** -/
theorem score_scale_le {k : Int} (hk : 0 < k) (w : Weights) (s t : State) :
    score (w.scale k) s ≤ score (w.scale k) t ↔ score w s ≤ score w t := by
  rw [score_scale, score_scale]
  exact ⟨fun h => Int.le_of_mul_le_mul_left h hk, fun h => Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hk)⟩

/-! ## AI -/

/-- AI 考虑的动作：付得起的牌（随从都放在最右边）、能攻击的随从攻击敌人、英雄攻击、英雄技能。
（`State.candidates` 的一部分，只是先去掉了一定不合法的动作，省得一个个试。） -/
def aiActions (s : State) : List Action :=
  let ts := s.allTargets
  let enemies := ts.filter fun t => match t with
    | .hero .enemy | .minion .enemy _ => true
    | _ => false
  let avail := s.me.avail
  let plays := (List.range s.me.hand.length).flatMap fun i =>
    match s.me.hand[i]? with
    | some c =>
      if s.me.costOf c ≤ avail then
        (s.choicesAt i).flatMap fun ch => (none :: ts.map some).map fun t => Action.play i t ch none
      else []
    | none => []
  let attacks := (List.range s.me.board.length).flatMap fun i =>
    match s.me.board[i]? with
    | some m => if m.canAttack false then enemies.map (Action.attack i) else []
    | none => []
  let hero := if s.me.heroCanAttack then enemies.map Action.heroAttack else []
  let power := match s.me.heroPower with
    | some hp =>
      if !s.me.heroPowerUsed && hp.cost ≤ avail then (none :: ts.map some).map Action.heroPower else []
    | none => []
  plays ++ attacks ++ hero ++ power

/-- 斩杀时考虑的动作：打敌方英雄、不指定目标，或者打敌方的嘲讽随从（为了打开通往英雄的路） -/
def lethalActions (s : State) : List Action :=
  let ok : Target → Bool := fun d => match d with
    | .hero .enemy => true
    | .minion .enemy j => (s.opp.board[j]?.map (·.taunt)).getD false
    | _ => false
  (aiActions s).filter fun a =>
    match a with
    | .play _ t _ _ => t.isNone || (t.map ok).getD false
    | .attack _ d => ok d
    | .heroAttack d => ok d
    | .heroPower t => t.isNone || (t.map ok).getD false

/-- 最多 `d` 步的斩杀搜索（只用确定性的动作），最多试 `b` 个局面，试完还没找到就放弃 -/
def lethalSearch : Nat → State → Nat → Option (List Action) × Nat
  | 0, s, b => (if s.wins then some [] else none, b)
  | d + 1, s, b =>
    if s.wins then (some [], b)
    else (lethalActions s).foldl (fun acc a =>
      match acc with
      | (some l, b) => (some l, b)
      | (none, 0) => (none, 0)
      | (none, b + 1) =>
        match s.step a with
        | some s' =>
          match lethalSearch d s' b with
          | (some l, b') => (some (a :: l), b')
          | (none, b') => (none, b')
        | none => (none, b)) (none, b)

/-- 对手生命值加护甲不超过 20 时，找 4 步以内的斩杀，最多试 3000 个局面 -/
def findLethalAI (s : State) : Option (List Action) :=
  if s.opp.hero.hp + s.opp.hero.armor ≤ 20 then (lethalSearch 4 s 3000).1 else none

/-! ### 随机法术：抽样，不构造整个分布

`Random.lean` 的 `State.missiles k` 是精确的分布，有（目标数）^k 个结果，
「造成 8 点伤害，随机分配」就可能有上千万个。模拟时按同样的规则一枚一枚地抽：
每枚飞弹从 `randomEnemyTargets` 里等可能地选一个，造成 1 点伤害（和 `State.missile` 相同）。 -/

/-- 一枚一枚地抽：`below` 是抽一个数，`targets` 是能选的目标。写成参数，证明时（`NoPeek.lean`）就不用展开随机数生成器 -/
def missilesWith (below : Rng → Nat → Nat × Rng) (targets : State → List Target) : Nat → Rng → State → State × Rng
  | 0, g, s => (s, g)
  | k + 1, g, s =>
    let ts := targets s
    let (i, g) := below g ts.length
    match ts[i]? with
    | some t => missilesWith below targets k g (s.dealDamage t 1)
    | none => (s, g)

def sampleMissiles : Nat → Rng → State → State × Rng := missilesWith Rng.below State.randomEnemyTargets

def sampleEffect (g : Rng) : RandomEffect → State → State × Rng
  | .missiles k, s => sampleMissiles k g s

/-- 打出一张随机法术，抽一个结果（和 `State.playRandom` 的结算顺序相同） -/
def samplePlayRandom (g : Rng) (s : State) : Action → Option (State × Rng)
  | .play i none false none =>
    match s.me.hand[i]? with
    | none => none
    | some c =>
      match c.kind with
      | .randomSpell r =>
        if s.gameOver || !decide (s.me.costOf c ≤ s.me.avail) then none
        else match (s.spend i c).counterspell with
          | some s' => some (s'.afterPlay.settle, g)
          | none =>
            let (x, g) := sampleEffect g (r.boost s.me.spellDamage) ((s.spend i c).owe c.overload).beforeSpell
            some (x.afterSpell.afterPlay.settle, g)
      | _ => none
  | _ => none

/-- 随机法术的分数：抽 6 次取平均 -/
def randomScore (ev : Eval) (g : Rng) (s : State) (a : Action) : Option Rat :=
  let rec go : Nat → Rng → Rat → Option Rat
    | 0, _, acc => some (acc / 6)
    | k + 1, g, acc =>
      match samplePlayRandom g s a with
      | some (x, g) => go k g (acc + ev.cur x)
      | none => none
  go 6 g 0

/-- 做动作 `a` 之后的（期望）局面分；发现选分数最高的那张 -/
def actionScore (ev : Eval) (g : Rng) (s : State) (a : Action) : Option Rat :=
  match s.step a with
  | some s' => some (ev.cur s')
  | none =>
    match randomScore ev g s a with
    | some v => some v
    | none => (s.playDiscover a).map fun d =>
        Dist.expect d fun opts => ((opts.map fun x => (ev.cur x : Rat)).foldr max (-1000000))

def isCoin (c : Card) : Bool := c.name == "幸运币"

/-- 最好的动作和它的期望分 -/
def bestScored (ev : Eval) (g : Rng) (s : State) : Option (Action × Rat) :=
  (aiActions s).foldl (fun best a =>
    match actionScore ev g s a with
    | some v =>
      -- 幸运币：和之后最好的一个动作一起算
      let v := match a with
        | .play i _ _ _ =>
          if (s.me.hand[i]?.map isCoin).getD false then
            match s.step a with
            | some s' => match (aiActions s').filterMap (actionScore ev g s') with
              | [] => v
              | vs => vs.foldr max v
            | none => v
          else v
        | _ => v
      match best with
      | some (_, bv) => if v > bv then some (a, v) else best
      | none => some (a, v)
    | none => best) none

/-! ## 一局 -/

/-- 牌组：职业的英雄技能和 30 张牌 -/
structure Deck where
  name : String
  heroPower : HeroPower
  cards : List Card
  deriving Repr

def coin : Card := { counterfeitCoin with name := "幸运币" }

/-- 起手：抽 `n` 张，费用大于 3 的换掉（换上来的牌不再换），换掉的牌洗回牌库 -/
def openHand (g : Rng) (deck : List Card) (n : Nat) : (List Card × List Card) × Rng :=
  let hand := deck.take n
  let rest := deck.drop n
  let keep := hand.filter (·.cost ≤ 3)
  let back := hand.filter (·.cost > 3)
  let (rest', g) := shuffle g (rest.drop back.length ++ back)
  ((keep ++ rest.take back.length, rest'), g)

/-- 开局：`a` 先手，`b` 后手（多一张牌和幸运币），先手开始第一个回合 -/
def setup (g : Rng) (a b : Deck) : State × Rng :=
  let (da, g) := shuffle g a.cards
  let (db, g) := shuffle g b.cards
  let ((ha, ra), g) := openHand g da 3
  let ((hb, rb), g) := openHand g db 4
  let pa : Player := { hand := ha, deck := ra, heroPower := some a.heroPower }
  let pb : Player := { hand := hb ++ [coin], deck := rb, heroPower := some b.heroPower }
  ({ me := pa.startTurn, opp := pb }, g)

/-- 有随机的动作（随机法术、发现）：抽一个结果。发现选分数最高的那张。 -/
def sampleChance (ev : Eval) (g : Rng) (s : State) (a : Action) : Option (State × Rng) :=
  match samplePlayRandom g s a with
  | some r => some r
  | none =>
    match s.playDiscover a with
    | some d =>
      let (o, g) := sample g d
      match o with
      | some opts =>
        let pick := opts.foldl (fun b x => match b with
          | some y => if ev.cur x > ev.cur y then some x else b
          | none => some x) none
        pick.map fun s' => (s', g)
      | none => none
    | none => none

/-- 执行一个动作：确定性的直接执行，有随机的抽一个结果 -/
def doAction (ev : Eval) (g : Rng) (s : State) (a : Action) : Option (State × Rng) :=
  match s.step a with
  | some s' => some (s', g)
  | none => sampleChance ev g s a

/-- 贪心 AI 做一个动作：返回动作和之后的局面；`none` 表示结束回合 -/
def aiStep (ev : Eval) (g : Rng) (s : State) : Option (Action × State × Rng) :=
  if s.gameOver then none
  else
    match findLethalAI s with
    | some (a :: _) => (s.step a).map fun s' => (a, s', g)
    | _ =>
      match bestScored ev g s with
      | some (a, v) =>
        if v ≤ (ev.cur s : Rat) then none
        else (doAction ev g s a).map fun (s', g) => (a, s', g)
      | none => none

/-- 和 `aiStep` 一样，但给随机法术打分用的随机数和真正执行用的分开。
`aiStep` 打分（`randomScore`）从 `g` 开始抽 6 次，执行时也用 `g`，所以真正的结果就是打分时抽到的第一个：
打分里有六分之一是「已经知道的结果」（随机数泄漏）。这里打分用 `g` 派生出来的另一串随机数。 -/
def aiStepFair (ev : Eval) (g : Rng) (s : State) : Option (Action × State × Rng) :=
  if s.gameOver then none
  else
    let (k, g) := g.next
    match findLethalAI s with
    | some (a :: _) => (s.step a).map fun s' => (a, s', g)
    | _ =>
      match bestScored ev ⟨k⟩ s with
      | some (a, v) =>
        if v ≤ (ev.cur s : Rat) then none
        else (doAction ev g s a).map fun (s', g) => (a, s', g)
      | none => none

/-- 一回合里做过的动作，和做之前的局面（用来打印过程） -/
abbrev Log := List (State × Action)

/-- 贪心 AI 打完这一回合（最多 `fuel` 个动作），同时记下做了哪些动作 -/
def playTurn (ev : Eval) : Nat → Rng → State → State × Rng × Log
  | 0, g, s => (s, g, [])
  | fuel + 1, g, s =>
    match aiStep ev g s with
    | some (a, s', g') =>
      let (s'', g'', as) := playTurn ev fuel g' s'
      (s'', g'', (s, a) :: as)
    | none => (s, g, [])

/-- 用 `aiStepFair` 打完这一回合（`fgreedy`） -/
def playTurnFair (ev : Eval) : Nat → Rng → State → State × Rng × Log
  | 0, g, s => (s, g, [])
  | fuel + 1, g, s =>
    match aiStepFair ev g s with
    | some (a, s', g') =>
      let (s'', g'', as) := playTurnFair ev fuel g' s'
      (s'', g'', (s, a) :: as)
    | none => (s, g, [])

/-! ## 整回合搜索

贪心一次只看一个动作。整回合搜索把这一回合的动作序列都当作候选，只给回合结束时的局面打分，
所以「先出 2 费再出 3 费」和「先出 4 费」能直接比较，也会为了后面的动作先做一个暂时减分的动作
（比如先用随从撞掉嘲讽，再让别的随从打脸）。

动作序列太多，没法全部试完，这里用**束搜索**：
第 1 层是做了一个动作之后的所有局面，第 2 层是再做一个动作之后的……每一层只留局面分最高的
`beam` 个继续展开；所有层里见过的局面都可以是「做到这里就结束回合」，取局面分最高的一个。
不同顺序走到同一个局面（比如两个随从先后打脸）只展开一次（按局面的哈希判断）。

有随机的动作（随机法术、发现）作为叶子：抽 `samples` 次结果，取平均分；
真的执行到它的时候，看到结果再重新搜索。 -/

/-- 搜索的设置 -/
structure SearchCfg where
  /-- 每一层保留的局面数 -/
  beam : Nat := 12
  /-- 最多搜几层（一回合最多做几个动作） -/
  depth : Nat := 12
  /-- 有随机的动作抽几次结果 -/
  samples : Nat := 4
  /-- 完整的斩杀判定最多试几个局面；0 是不用（只用 `findLethalAI`） -/
  exact : Nat := 0
  /-- 对手的生命加护甲不超过这个数时才用完整的斩杀判定 -/
  exactHp : Nat := 30
  /-- 对手的奥秘猜不准时，先找不管对手是哪个奥秘都能斩杀的打法（`RobustLethal.lean`；要 `exact` 不是 0） -/
  robust : Bool := false
  /-- 和 `robust` 一起用：对手的奥秘猜不准、又没有万全之策时，不走找斩杀这条捷径，照常搜索 -/
  strict : Bool := false
  /-- 和 `robust`、`strict` 一起用：没有万全之策时，算斩杀成功的概率最大的打法（`Hidden.probExact`，最多试 `exact` 次动作），
  把「试这条斩杀」当成一个候选计划（`SearchCfg.gamble`） -/
  prob : Bool := false
  /-- 防守（名字前加 `xd-`）：选出的计划打完以后一定会被对手斩杀，而别的计划不会，就换成别的（`SearchCfg.defend`） -/
  guard : Bool := false
  /-- 对手的奥秘可能是哪几组，跟着对局的经过更新（名字前加 `xh-`，第 15 条，`SecretBelief.lean`）：
  补全时只抽和记录对得上的（`determinizeH`），可能的世界按记录筛过（`SearchCfg.worldsOf`）。
  记录本身由 `Agent.turn`（轮到自己时整理、回合结束时更新）和 `execChecked`（每做一个动作更新）维护 -/
  hist : Bool := false
  /-- 和 `hist` 一起用（第 16 条把两处拆开看）：补全时用记录（`determinizeH`）。`xh-` 两处都用，`xhl-` 只在找斩杀时用 -/
  histDet : Bool := true
  /-- 和 `hist` 一起用：找斩杀、算斩杀概率时用记录（`SearchCfg.worldsOf`、`SearchCfg.gambleWorlds`）。
  `xh-` 两处都用，`xhd-` 只在补全时用。两个都关掉时记录照样更新，只是不用 -/
  histLethal : Bool := true
  /-- 名字前加 `ph-`（第 17 条，**会偷看，只用来测量**）：补全时对手的手牌用真的（`determinize` 的 `peekHand`），
  牌库和奥秘照样随机抽。用来量「对手的手牌猜得准」最多值多少；找斩杀时的可能的世界不变 -/
  peekHand : Bool := false
  /-- 名字前加 `pm数字-`（第 18 条，**会偷看，只用来测量**）：补全时对手的每张手牌以百分之 `peekMix` 的机会用真的（`mixHand`）。
  用来量「猜对的比例」和胜率的关系；0 是不用 -/
  peekMix : Nat := 0
  deriving Repr, Inhabited

/-- 对手的奥秘可能的世界：`hist`（和 `histLethal`）时按局面里记着的组筛过（`Hidden.beliefWorlds`），不然是 `Hidden.secretWorldsOf` -/
def SearchCfg.worldsOf (cfg : SearchCfg) (s : State) : List State :=
  if cfg.hist && cfg.histLethal then Hidden.beliefWorlds s else Hidden.secretWorldsOf s

/-- 不管对手是哪个奥秘都能斩杀的打法：在可能的世界 `ws`（拿掉自己的牌库）里找万全之策（`Hidden.robustExact`，
最多试 `cap` 次动作），返回它在第一个世界里走的那一串 -/
def safeLethal (cap : Nat) (ws : List State) : Option (List Action) :=
  match (Hidden.robustExact cap (ws.map State.noDraw)).1 with
  | .found l => some l
  | _ => none

/-- AI 找斩杀：先用 `findLethalAI`；没找到、`exact` 不是 0、对手的生命加护甲不超过 `exactHp` 时，
再用完整的判定（`exactLethal`，最多试 `exact` 个局面），在拿掉自己牌库的局面上找（不靠抽牌）。
`exact` 是 0 时就是 `findLethalAI`。

`robust` 时（名字前加 `xr-`），对手的奥秘有不止一种可能（`Hidden.secretWorldsOf` 不止一个世界）的时候：
* `findLethalAI` 找到的那一串在每个可能的世界里都是斩杀，就打它；不是的话，先找万全之策（`safeLethal`），
  找不到再打它；
* `findLethalAI` 没找到，先找万全之策，找不到再用 `exactLethal`。

所以只有对手的奥秘猜不准、而且有万全之策的时候，`xr-` 才和 `xl-` 打得不一样。

`strict` 时（名字前加 `xs-`），对手的奥秘猜不准、又找不到万全之策（没有，或者试满了还不知道），就不打这两串，
返回 `none`：不走找斩杀这条捷径，照常搜索（`look` 会把计划放到几个补全的局面里推演，
那些局面里对手的奥秘各不相同）。 -/
def SearchCfg.lethal (cfg : SearchCfg) (s : State) : Option (List Action) :=
  let ws := if cfg.robust && cfg.exact != 0 && s.opp.hero.hp + s.opp.hero.armor ≤ cfg.exactHp
    then cfg.worldsOf s else [s]
  match findLethalAI s with
  | some l =>
    if ws.length ≤ 1 || ws.all (·.isLethal l) then some l
    else
      match safeLethal cfg.exact ws with
      | some l' => some l'
      | none => if cfg.strict then none else some l
  | none =>
    if cfg.exact == 0 || s.opp.hero.hp + s.opp.hero.armor > cfg.exactHp then none
    else
      match (if ws.length ≤ 1 then none else safeLethal cfg.exact ws) with
      | some l => some l
      | none =>
        if cfg.strict && ws.length > 1 then none
        else
          match (exactLethal cfg.exact s.noDraw).1 with
          | .found l => some l
          | _ => none

/-! ### 不是万全之策的斩杀：按成功的概率打分（`xp-`）

对手的奥秘猜不准、又没有万全之策时（`SearchCfg.lethal` 返回 `none`），斩杀能不能成，要看对手真正的奥秘是哪一个。
`xs-` 这时不走捷径、照常搜索；`xl-` 照样赌。`xp-` 把赌不赌交给局面评估：

* 算出斩杀成功的概率最大的打法（`Hidden.probExact`，每一步看到结果再决定下一步），把「试这条斩杀」当成一个候选计划；
* 照常搜索出来的计划里，在补全的局面里能斩杀的，也当成赌一把（不看结果地打这一串）。

赌一把的分是 `p × 赢 + (1 − p) × 赌输以后的局面分`：`p` 是成功的概率；赌输以后的局面分，是在这一串（不看结果地打）
斩杀不了的世界里执行这一串以后的局面分，按权重平均。怎么给局面打分由 AI 决定（`lookPlan` 推演对手的回应，
`Net.netPlan` 用网络）。真的打的时候，看到的和补全的局面里预想的不一样（比如奥秘触发了），AI 停下来重新想，
那时再按剩下的世界重新算。

**每个世界的权重**（`secretWeights`）是对手的奥秘是这一组的可能性，和补全时抽奥秘的办法（`determinize`）一样：
对手还没亮出来的牌里，每种奥秘牌有几张，第一个奥秘是某一种的可能性就和它的张数成正比；
第二个在剩下的（不同名的）奥秘牌里再这样抽。乘上公分母变成整数。 -/

/-- 对手的奥秘按顺序是 `xs` 的可能性：`cnt` 是每种奥秘（按名字）还没亮出来的张数，`names` 是可能的奥秘的名字 -/
def secretProb (cnt : String → Nat) : List String → List Secret → Rat
  | _, [] => 1
  | names, x :: rest =>
    let tot := (names.map cnt).sum
    if tot == 0 then 0
    else ((cnt x.name : Nat) : Rat) / ((tot : Nat) : Rat) * secretProb cnt (names.filter (· != x.name)) rest

/-- 一组可能的世界 `ws`（从 `s` 换掉对手的奥秘得来）的权重：对手的奥秘是这一组的可能性（见上），乘上公分母变成整数 -/
def worldWeights (s : State) (ws : List State) : List (State × Nat) :=
  let hidden := s.opp.secrets ++ (s.opp.hand ++ s.opp.deck).filterMap Hidden.cardSecret
  let cnt (n : String) : Nat := (hidden.filter (·.name == n)).length
  let names := (Hidden.possibleSecrets s).map (·.name)
  let ps := ws.map fun w => secretProb cnt names w.opp.secrets
  let den := ps.foldl (fun acc p => Nat.lcm acc p.den) 1
  ws.zip (ps.map fun p => (p * (den : Rat)).num.toNat)

/-- 带权重的可能的世界（都拿掉自己的牌库）：`Hidden.secretWorldsOf`（`hist` 时按记录筛过，`Hidden.beliefWorlds`），
权重是对手的奥秘是这一组的可能性（见上；筛过以后就是只看对得上的组，按同样的比例） -/
def secretWeights (s : State) (hist : Bool := false) : List Hidden.WWorld :=
  worldWeights s ((if hist then Hidden.beliefWorlds else Hidden.secretWorldsOf) s.noDraw)

/-- 赌一把：打哪一串（在第一个世界，也就是补全的局面里走的），成功的概率，
和这一串（不看结果地打）斩杀不了的世界里对手的奥秘和权重 -/
structure Gamble where
  line : List Action
  p : Rat
  fails : List (List Secret × Nat)

/-- 成功的权重是 `v` 的一串 -/
def mkGamble (ws : List Hidden.WWorld) (v : Nat) (l : List Action) : Gamble :=
  { line := l, p := (v : Rat) / (Hidden.totalW ws : Rat),
    fails := (ws.filter fun x => !x.1.isLethal l).map fun x => (x.1.opp.secrets, x.2) }

/-- 不看结果地打这一串：成功的权重是它斩杀的世界的权重之和 -/
def blindGamble (ws : List Hidden.WWorld) (l : List Action) : Gamble :=
  mkGamble ws (Hidden.totalW (ws.filter fun x => x.1.isLethal l)) l

/-- `xp-` 的可能的世界：对手的奥秘猜不准（不止一个世界）、对手的生命加护甲不超过 `exactHp` 时，带权重的可能的世界；
不然是 `none`（这时 `xp-` 和 `xs-` 一样） -/
def SearchCfg.gambleWorlds (cfg : SearchCfg) (s : State) : Option (List Hidden.WWorld) :=
  if !cfg.prob || cfg.exact == 0 || s.opp.hero.hp + s.opp.hero.armor > cfg.exactHp then none
  else
    let ws := secretWeights s (cfg.hist && cfg.histLethal)
    if ws.length ≤ 1 then none else some ws

/-- 斩杀成功的概率最大的打法（`Hidden.probExact`，最多试 `exact` 次动作）。试满了还不知道，就用 `xl-` 会打的那一串
（`findLethalAI` 或 `exactLethal` 找到的），不看结果地打。哪个世界都斩杀不了就是 `none`。 -/
def SearchCfg.gamble (cfg : SearchCfg) (ws : List Hidden.WWorld) (s : State) : Option Gamble :=
  match (Hidden.probExact cfg.exact ws).1 with
  | some (v, l) => if v == 0 then none else some (mkGamble ws v l)
  | none =>
    let l? := match findLethalAI s with
      | some l => some l
      | none => match (exactLethal cfg.exact s.noDraw).1 with
        | .found l => some l
        | _ => none
    match l? with
    | some l => let gm := blindGamble ws l; if gm.p == 0 then none else some gm
    | none => none

/-- 计划在第一个世界（补全的局面，拿掉自己的牌库）里是斩杀 -/
def killsFirst (ws : List Hidden.WWorld) (l : List Action) : Bool :=
  match ws with
  | x :: _ => x.1.isLethal l
  | [] => false

/-- 有随机的动作的平均分：抽 `k` 次 -/
def chanceValue (ev : Eval) (k : Nat) (g : Rng) (s : State) (a : Action) : Option Rat × Rng :=
  match sampleChance ev g s a with
  | none => (none, g)
  | some (x, g) =>
    let rec go : Nat → Rng → Rat → Rat × Rng
      | 0, g, acc => (acc, g)
      | n + 1, g, acc =>
        match sampleChance ev g s a with
        | some (y, g) => go n g (acc + ev.cur y)
        | none => (acc, g)
    let (tot, g) := go (k - 1) g (ev.cur x)
    (some (tot / (max k 1 : Nat)), g)

/-- 束搜索的结果：每个候选是一个动作序列和它的分数 -/
abbrev Plan := List Action × Rat

/-- 整回合束搜索。返回最好的若干个计划（分数从高到低，最多 `keep` 个）。 -/
def searchPlans (ev : Eval) (cfg : SearchCfg) (keep : Nat) (g : Rng) (s0 : State) :
    Array Plan × Rng := Id.run do
  let mut g := g
  let mut seen : Std.HashSet UInt64 := (∅ : Std.HashSet UInt64).insert (stateKey s0)
  -- 所有候选（动作序列倒序存放）
  let mut cands : Array Plan := #[([], (ev.cur s0 : Rat))]
  let mut frontier : Array (State × List Action × Int) := #[(s0, [], ev.cur s0)]
  let mut won := false
  for _ in [0:cfg.depth] do
    if frontier.isEmpty || won then break
    let mut next : Array (State × List Action × Int) := #[]
    for (s, path, _) in frontier do
      for a in aiActions s do
        match s.step a with
        | some s' =>
          let k := stateKey s'
          if !seen.contains k then
            seen := seen.insert k
            let v := ev.cur s'
            cands := cands.push (a :: path, v)
            if s'.won then won := true
            if !s'.gameOver then next := next.push (s', a :: path, v)
        | none =>
          let (cv, g') := chanceValue ev cfg.samples g s a
          g := g'
          match cv with
          | some v => cands := cands.push (a :: path, v)
          | none => pure ()
    frontier := (next.qsort (fun x y => x.2.2 > y.2.2)).extract 0 cfg.beam
  -- 分数相同时先找到的在前（归并排序是稳定的；先找到的动作不多于后找到的）
  let sorted := cands.toList.mergeSort (fun x y => x.2 ≥ y.2)
  return ((sorted.take keep).toArray.map fun (p, v) => (p.reverse, v), g)

/-- 执行一个计划，直到做完，或者做完一个有随机的动作（这时 `true`：需要重新搜索） -/
def execPlan (ev : Eval) : List Action → Rng → State → Log → State × Rng × Log × Bool
  | [], g, s, done => (s, g, done.reverse, false)
  | a :: rest, g, s, done =>
    match s.step a with
    | some s' => execPlan ev rest g s' ((s, a) :: done)
    | none =>
      match sampleChance ev g s a with
      | some (s', g) => (s', g, ((s, a) :: done).reverse, true)
      | none => (s, g, done.reverse, false)

/-- 用整回合搜索打完这一回合（最多重新搜索 `fuel` 次） -/
def searchTurn (ev : Eval) (cfg : SearchCfg) : Nat → Rng → State → State × Rng × Log
  | 0, g, s => (s, g, [])
  | fuel + 1, g, s =>
    if s.gameOver then (s, g, [])
    else
      let (plan, g) := match cfg.lethal s with
        | some l => (l, g)
        | none =>
          let (ps, g) := searchPlans ev cfg 1 g s
          ((ps[0]?.map (·.1)).getD [], g)
      let (s, g, done, again) := execPlan ev plan g s []
      if again then
        let (s, g, more) := searchTurn ev cfg fuel g s
        (s, g, done ++ more)
      else (s, g, done)

/-! ## 考虑对手：看不到的牌和对手的回应

整回合搜索有两个问题：
* 它在真实的局面上试动作，所以其实「看得到」对手的手牌、奥秘和自己牌库的顺序
  （比如打出法术时对手的法术反制会触发，抽牌时知道会抽到什么）；
* 它只看自己这一回合结束时的局面，不管对手下回合会怎么打。

这里的做法（**确定化**加**对手的回应**）：
1. 从自己能看到的信息出发，把看不到的部分随机补全（`determinize`）：
   对手的手牌、牌库和奥秘从「对手还没亮出来的牌」里重新抽（假设知道对手的牌组），自己的牌库重新洗。
   这和第七步（`Hidden.lean`）的「可能的局面」是同一个意思，只是在这里抽样，而不是全部列出来。
2. 在一个补全的局面里做整回合搜索，留下最好的 `plans` 个计划；
3. 每个计划放到 `worlds` 个补全的局面里：执行计划、结束回合，再让对手用贪心 AI 打一回合，
   看对手回合结束时的局面分（从自己的角度）。取平均，选平均分最高的计划；
4. 在真实的局面里一个一个地执行计划里的动作；如果看到的结果和补全的局面里预想的不一样
   （比如法术被反制了、抽到的牌不一样），就停下来重新搜索。 -/

/-- 对手的一个奥秘是对手牌组里的哪张牌 -/
def secretCard (d : Deck) (x : Secret) : Option Card :=
  d.cards.find? fun c => c.kind == .secret x

/-- 从洗过的牌里挑 `n` 张不同名的奥秘牌：返回挑出来的和剩下的 -/
def pickSecrets : Nat → List Card → List Card × List Card
  | 0, l => ([], l)
  | _, [] => ([], [])
  | n + 1, c :: l =>
    if c.kind matches .secret _ then
      let (xs, rest) := pickSecrets n (l.filter fun d => d.name != c.name)
      (c :: xs, rest ++ l.filter fun d => d.name == c.name)
    else
      let (xs, rest) := pickSecrets (n + 1) l
      (xs, c :: rest)

/-- 把当前玩家看不到的部分随机补全。

`peekHand`（名字前加 `ph-`，第 17 条，**会偷看，只用来测量**「对手的手牌猜得准」最多值多少）：
对手的手牌用真的，只有对手的牌库和奥秘从剩下的牌（牌库和生效中的奥秘牌）里重新抽；自己的牌库照样重新洗。
不加时和以前完全一样（随机数也一样用）。 -/
def determinize (oppDeck : Deck) (g : Rng) (s : State) (peekHand : Bool := false) : State × Rng :=
  let (myDeck, g) := shuffle g s.me.deck
  let secretCards := s.opp.secrets.filterMap (secretCard oppDeck)
  if peekHand then
    if secretCards.length != s.opp.secrets.length then
      -- 找不到对应的奥秘牌（不应该发生）：只重新洗对手的牌库
      let (deck, g) := shuffle g s.opp.deck
      ({ me := { s.me with deck := myDeck }, opp := { s.opp with deck := deck } }, g)
    else
      let (pool, g) := shuffle g (s.opp.deck ++ secretCards)
      let (secs, rest) := pickSecrets s.opp.secrets.length pool
      ({ me := { s.me with deck := myDeck },
         opp := { s.opp with deck := rest, secrets := secs.map Card.toSecret } }, g)
  else
  -- 幸运币不在牌库里，看得出来它在对手手里，留着
  let coins := s.opp.hand.filter isCoin
  let others := s.opp.hand.filter fun c => !isCoin c
  if secretCards.length != s.opp.secrets.length then
    -- 找不到对应的奥秘牌（不应该发生）：只重新分配手牌和牌库
    let (pool, g) := shuffle g (others ++ s.opp.deck)
    ({ me := { s.me with deck := myDeck },
       opp := { s.opp with hand := coins ++ pool.take others.length, deck := pool.drop others.length } }, g)
  else
    let (pool, g) := shuffle g (others ++ s.opp.deck ++ secretCards)
    let (secs, rest) := pickSecrets s.opp.secrets.length pool
    ({ me := { s.me with deck := myDeck },
       opp := { s.opp with hand := coins ++ rest.take others.length, deck := rest.drop others.length,
                           secrets := secs.map Card.toSecret } }, g)

/-- 偷看的补全（`peekHand`）里，对手的手牌就是真的 -/
theorem determinize_peekHand_hand (oppDeck : Deck) (g : Rng) (s : State) :
    (determinize oppDeck g s true).1.opp.hand = s.opp.hand := by
  simp only [determinize, ite_true]
  split <;> rfl

/-- 当前玩家看得到的部分：自己的牌库和对手的手牌、牌库、奥秘只看张数。
记着的奥秘（`Player.secretBelief`）不比：真实的局面每做一个动作就更新它（`xh-`），补全的局面不更新 -/
def observe (s : State) : State × Nat × Nat × Nat × Nat :=
  ({ me := { s.me with deck := [], secretBelief := none },
     opp := { s.opp with hand := [], deck := [], secrets := [], dormant := [], secretBelief := none } },
   s.me.deck.length, s.opp.hand.length, s.opp.deck.length, s.opp.secrets.length)

/-! ### 不知道对手的牌表：推断对手的卡组

上面的 `determinize` 假设知道对手的牌表。真实对局里只知道对手的职业（英雄技能），
同一个职业有几种卡组，要根据对手已经亮出来的牌推断他用的是哪一种（贝叶斯更新，见 `Infer.lean`）：
先按后验抽一种卡组，再从这个卡组还没亮出来的牌里补全看不到的部分（`determinizeFrom`）。 -/

/-- 按卡名去掉一张牌 -/
def eraseName (l : List Card) (n : String) : List Card :=
  match l.findIdx? (·.name == n) with
  | some i => l.eraseIdx i
  | none => l

/-- 对手已经亮出来的牌（卡名）：他原来的牌组里，现在不在他的手牌、牌库和奥秘里的牌
（打出过的牌、触发过的奥秘）。生效中的奥秘看不到是哪一张，不算。
这些在对局里都看得到；这里用对手原来的牌组算，只是写起来方便。 -/
def revealed (orig : Deck) (p : Player) : List String :=
  let hidden := p.hand ++ p.deck ++ (p.secrets ++ p.dormant).filterMap (secretCard orig)
  hidden.foldl (fun l c => l.erase c.name) (orig.cards.map (·.name))

/-- 一种候选卡组的后验权重：先验 × 似然（`Infer.weight`）。
对手场上有 `nSecrets` 个奥秘，而这套牌没亮出来的牌里不同名的奥秘牌不够，权重是 0（这也是证据）。 -/
def deckWeight (rev : List String) (nSecrets : Nat) (d : Deck) (prior : Nat) : Nat :=
  let rest := rev.foldl eraseName d.cards
  let secretNames := ((rest.filter fun c => c.kind matches .secret _).map (·.name)).eraseDups
  if secretNames.length < nSecrets then 0
  else Infer.weight rev { name := d.name, cards := d.cards.map (·.name), prior := prior }

/-- 每种候选卡组（带先验）的后验权重（没有归一化）：轮到 `s.me` 行动，对手 `s.opp` 原来的牌组是 `orig`。
`useEvidence = false` 时就是先验。 -/
def deckWeights (cands : List (Deck × Nat)) (useEvidence : Bool) (orig : Deck) (s : State) : List (Deck × Nat) :=
  let rev := revealed orig s.opp
  cands.map fun (d, p) => (d, if useEvidence then deckWeight rev s.opp.secrets.length d p else p)

/-- 按权重抽一个（权重全是 0 就是 `none`） -/
def pickWeighted {α : Type} (g : Rng) (l : List (α × Nat)) : Option α × Rng :=
  let tot := (l.map (·.2)).sum
  if tot = 0 then (none, g)
  else
    let (r, g) := g.below tot
    let rec go : List (α × Nat) → Nat → Option α
      | [], _ => none
      | (a, w) :: rest, r => if r < w then some a else go rest (r - w)
    (go l r, g)

/-- 从候选卡组 `cands`（带先验）里按后验抽一种（`useEvidence = false` 时按先验抽，不看亮出来的牌），
再从这个卡组还没亮出来的牌里补全对手的手牌、牌库和奥秘；自己的牌库重新洗。
`orig` 是对手真正的牌组，只用来算「亮出来的牌」（公开的信息）和对手手里不是从牌组来的牌
（幸运币、发现的牌，保留原样）。返回补全的局面和抽到的卡组。 -/
def determinizeFrom (cands : List (Deck × Nat)) (useEvidence : Bool) (orig : Deck) (g : Rng) (s : State) :
    (State × Deck) × Rng :=
  let rev := revealed orig s.opp
  let ws := deckWeights cands useEvidence orig s
  let (pick, g) := pickWeighted g ws
  let d := pick.getD orig
  let (myDeck, g) := shuffle g s.me.deck
  let coins := s.opp.hand.filter isCoin
  let others := s.opp.hand.filter fun c => !isCoin c
  let secretCards := s.opp.secrets.filterMap (secretCard orig)
  -- 对手看不到的牌里，不是从原来的牌组里来的（发现的牌等）
  let fromDeck := rev.foldl eraseName orig.cards
  let generated := fromDeck.foldl (fun l c => eraseName l c.name) (others ++ s.opp.deck ++ secretCards)
  -- 抽到的卡组里还没亮出来的牌
  let unseen := rev.foldl eraseName d.cards
  let (pool, g) := shuffle g (unseen ++ generated)
  -- 按先验抽到的卡组可能和亮出来的牌对不上，牌会多出来
  let pool := pool.take (others.length + s.opp.deck.length + s.opp.secrets.length)
  let (secs, rest) := pickSecrets s.opp.secrets.length pool
  (({ me := { s.me with deck := myDeck },
      opp := { s.opp with hand := coins ++ rest.take others.length, deck := rest.drop others.length,
                          secrets := secs.map Card.toSecret } }, d), g)

/-! ### 对手的奥秘跟着对局的经过更新（`xh-`，第 15 条）

`SecretBelief.lean` 把「对手的奥秘可能是哪几组」记在对手的 `Player.secretBelief` 里，并证明了更新不会去掉真正的奥秘。
这里是对局里怎么用它：

* 轮到自己时整理记录（`prepBelief`）：没有记就从头记（对手牌组里任何一组可能的奥秘）；
  对手上回合又放了奥秘，就在每一组后面接上（`Hidden.extendBelief`）。
* 每真的做一个动作（`execChecked`），回合结束时的触发器结算以后（`noteFinish`），都更新（`Hidden.noteStep`）。
* 补全时只抽和记录对得上的（`determinizeH`），可能的世界按记录筛过（`SearchCfg.worldsOf`、`secretWeights`）。
* 第 16 条把这两处拆开看（`SearchCfg.histDet`、`SearchCfg.histLethal`）：`xhd-` 只在补全时用记录，`xhl-` 只在找斩杀、
  算斩杀概率时用。`xhl-` 补全的局面里对手的奥秘可能是记录已经排除了的，这时按记录筛过的世界里第一个就不是补全的局面
  （`killsFirst` 看的是这第一个世界）。

对手的奥秘只在自己的回合触发（对手自己的回合里它们不生效），所以对手的奥秘变少只会发生在自己的回合里和自己的回合结束时，
这两处都更新了；对手的回合里只会在后面多出新放的奥秘。 -/

/-- 对手牌组里的奥秘（按名字去掉重复） -/
def secretPool (d : Deck) : List Secret := Hidden.uniqByName (d.cards.filterMap Hidden.cardSecret)

/-- 轮到自己时整理记着的对手的奥秘（对手的牌组是 `oppDeck`）：对手又放了奥秘，就在每一组后面接上（`Hidden.extendBelief`）；
没有记，或者记着的对不上了（有一组比现在的奥秘多，或者一组也不剩），就从头记（任何一组可能的奥秘） -/
def prepBelief (oppDeck : Deck) (s : State) : State :=
  let n := s.opp.secrets.length
  let pool := secretPool oppDeck
  let b := match s.opp.secretBelief with
    | some ws => if ws.all (·.length ≤ n) then Hidden.extendBelief pool n ws else []
    | none => []
  Hidden.setBelief s (some (if b.isEmpty then Hidden.arrangements n pool else b))

/-- 回合结束时的触发器可能让对手的奥秘触发（比如寒冰屏障挡住回合结束时的致命伤害）：按结算以后的样子更新记录，
记在回合结束之前的局面上（`State.endTurn` 会再结算一次同样的触发器，不改记录）。没有记、或者对局已经结束时什么也不做 -/
def noteFinish (s : State) : State :=
  if s.opp.secretBelief.isSome && !s.gameOver then
    Hidden.setBelief s (Hidden.noteStep (fun x => some x.finishTurn) s s.finishTurn).opp.secretBelief
  else s

/-- `xh-` 的补全：和 `determinize` 一样抽，抽到的对手的奥秘不在记着的组里就重抽，最多 64 次。
也就是按 `determinize` 的抽法、只留和记录对得上的；没有排除过什么时，第一次就对得上，和 `determinize` 完全一样（随机数也一样用）。
64 次都对不上时，从最后一次补全的局面的可能的世界里，按权重挑一个对得上的（手牌和牌库不变）；还没有就用最后一次抽到的。
没有记时就是 `determinize`。 -/
def determinizeH (oppDeck : Deck) (g : Rng) (s : State) (peekHand : Bool := false) : State × Rng :=
  match s.opp.secretBelief with
  | none => determinize oppDeck g s peekHand
  | some ws =>
    let rec go : Nat → Rng → State × Rng
      | 0, g => determinize oppDeck g s peekHand
      | k + 1, g =>
        let (d, g) := determinize oppDeck g s peekHand
        if ws.contains d.opp.secrets then (d, g)
        else if k == 0 then
          match pickWeighted g (worldWeights d (Hidden.beliefWorlds d)) with
          | (some w, g) => (w, g)
          | (none, g) => (d, g)
        else go k g
    go 64 g

/-- 执行计划（不管有没有随机，一直执行完；不合法的动作就停下） -/
def runPlan (ev : Eval) : List Action → Rng → State → State × Rng
  | [], g, s => (s, g)
  | a :: rest, g, s =>
    match doAction ev g s a with
    | some (s', g) => runPlan ev rest g s'
    | none => (s, g)

/-- 部分偷看（`pm数字-`，第 18 条，**会偷看，只用来测量**）：补全的局面 `d` 里，对手的每张手牌（幸运币不算）
以百分之 `q` 的机会换成真的（从补全的手牌和牌库里找同名的一张对调，补全的牌的总和不变；它正好被抽成了奥秘时就不换）。
`q` 是 0 时什么也不做，也不用随机数。 -/
def mixHand (q : Nat) (s d : State) (g : Rng) : State × Rng := Id.run do
  if q == 0 then return (d, g)
  let real := (s.opp.hand.filter fun c => !isCoin c).toArray
  let coins := d.opp.hand.filter isCoin
  let mut cards := ((d.opp.hand.filter fun c => !isCoin c) ++ d.opp.deck).toArray
  let mut fixed : Array Bool := Array.replicate cards.size false
  let mut g := g
  for i in [0:real.size] do
    let (r, g') := g.below 100
    g := g'
    if r < q then
      let hit := (List.range cards.size).find? fun j => !fixed[j]! && cards[j]?.map (·.name) == real[i]?.map (·.name)
      match hit with
      | some j =>
        cards := cards.swapIfInBounds i j
        fixed := fixed.setIfInBounds i true
      | none => pure ()
  let l := cards.toList
  return ({ d with opp := { d.opp with hand := coins ++ l.take real.size, deck := l.drop real.size } }, g)

/-! ### 防守：不打一定会被斩杀的计划（`xd-`）

打完一个计划、结束回合以后，对手**不用手牌**（只用场上的随从、武器和英雄技能）就能斩杀我，而且不管对手是哪个奥秘都这样，
这个计划就一定会输（对手的 AI 也用完整的斩杀判定，找得到）。选出的计划是这样的、别的计划里有不是这样的，就换成分最高的那个。
对手回合开始时抽的牌和原来的手牌、牌库都拿掉，所以对手手里是什么都不影响结论
（手牌一般只会让他更容易斩杀）。用的是证明过可靠、完备的 `exactLethal`：说有斩杀就一定有；试满了不知道就当作没有。 -/

/-- 打完 `plan`、结束回合以后，不管对手是哪个奥秘，对手不用手牌都能斩杀我（`exactLethal`，最多试 `cap` 个局面）。
有随机的动作时按一串固定的随机数抽一次结果（和 `Net.afterStates` 一样）。 -/
def certainDeath (ev : Eval) (cap : Nat) (d0 : State) (plan : List Action) : Bool :=
  let r : Rng := ⟨stateKey d0 ^^^ 0x5DEECE66D⟩
  (Hidden.secretWorldsOf d0).all fun w =>
    let x := (runPlan ev plan r w).1
    if x.gameOver then x.meDead
    else
      let y := x.endTurn
      if y.gameOver then y.oppDead
      else
        match (exactLethal cap { y with me := { y.me with hand := [], deck := [] } }).1 with
        | .found _ => true
        | _ => false

/-- 防守（`guard`）：我方的生命加护甲不超过 `exactHp` 时，`best` 一定会被斩杀的话，按 `alts` 的顺序（分从高到低）
换成第一个不会的；都会就还是 `best`。不是 `xd-` 时就是 `best`。 -/
def SearchCfg.defend (cfg : SearchCfg) (ev : Eval) (d0 : State) (best : List Action) (alts : List (List Action)) :
    List Action :=
  if !cfg.guard || cfg.exact == 0 || d0.me.hero.hp + d0.me.hero.armor > cfg.exactHp then best
  else if !certainDeath ev cfg.exact d0 best then best
  else (alts.find? fun p => !certainDeath ev cfg.exact d0 p).getD best

/-- 执行计划、结束回合、对手用贪心 AI（权重 `ow`）打一回合之后，从自己的角度看的局面分 -/
def replyValue (ev oev : Eval) (plan : List Action) (g : Rng) (s : State) : Int :=
  let (x, g) := runPlan ev plan g s
  if x.gameOver then ev.cur x
  else
    let y := x.endTurn
    if y.gameOver then ev.other y
    else
      let (z, _, _) := playTurn oev 60 g y
      ev.other z

/-- 赌一把（`Gamble`）在一个补全的世界 `d` 里的分，和 `replyValue` 一样的尺度：成功的概率乘赢的分，
加上失败的概率乘赌输以后的分。赌输以后的分：把 `d` 里对手的奥秘换成这一串斩杀不了的每一组，执行这一串、
结束回合、对手回应以后的分（`replyValue`），按权重平均。 -/
def gambleValue (ev oev : Eval) (gm : Gamble) (g : Rng) (d : State) : Rat :=
  let winV : Rat := ev.cur { d with opp := { d.opp with hero := { d.opp.hero with hp := 0 } } }
  let tot := (gm.fails.map (·.2)).sum
  let failV : Rat :=
    if tot == 0 then 0
    else (gm.fails.map fun (xs, c) =>
        (c : Rat) * replyValue ev oev gm.line g { d with opp := { d.opp with secrets := xs } }).sum / (tot : Rat)
  gm.p * winV + (1 - gm.p) * failV

/-- 再往后看一个回合：对手回应完以后，轮到自己，用整回合搜索（`cfg`）找自己下一回合最好的打法，
返回它的分（自己下一回合结束时的局面分）。这是贝尔曼方程 `V(s) = max_a E[V(s')]` 多展开一层。 -/
def aheadValue (ev oev : Eval) (cfg : SearchCfg) (plan : List Action) (g : Rng) (s : State) : Int :=
  let (x, g) := runPlan ev plan g s
  if x.gameOver then ev.cur x
  else
    let y := x.endTurn
    if y.gameOver then ev.other y
    else
      let (z, g, _) := playTurn oev 60 g y
      if z.gameOver then ev.other z
      else
        let u := z.endTurn
        if u.gameOver then ev.cur u
        else
          let (ps, _) := searchPlans ev cfg 1 g u
          match ps[0]? with
          | some (_, v) => v.floor
          | none => ev.cur u

/-- 考虑对手的设置 -/
structure LookCfg where
  /-- 留下几个计划 -/
  plans : Nat := 12
  /-- 每个计划放到几个补全的局面里 -/
  worlds : Nat := 3
  /-- 平均分最高的几个计划再往后看自己的下一个回合（0 就是不看） -/
  ahead : Nat := 0
  /-- 往后看时整回合搜索的束宽 -/
  aheadBeam : Nat := 6
  deriving Repr, Inhabited

/-- 补全看不到的部分，同时给出这个补全的局面里自己用的局面评估和推演对手的回应时对手用的局面评估
（都按补全时假设的对手卡组：自己的评估可以按对手的卡组不同，见 `Agent.evalFor`） -/
abbrev Det := Rng → State → (State × Eval × Eval) × Rng

/-- 选一个计划：返回计划、用来搜索的那个补全的局面和它的局面评估 -/
def lookPlan (cfg : SearchCfg) (lc : LookCfg) (det : Det) (g : Rng) (s : State) :
    List Action × State × Eval × Rng := Id.run do
  let ((d0, ev, _), g) := det g s
  match cfg.lethal d0 with
  | some l => return (l, d0, ev, g)
  | none =>
  -- `xp-`：带权重的可能的世界和斩杀成功的概率最大的打法（不是 `xp-` 或者对手的奥秘猜得准时都是 `none`）
  let gws := cfg.gambleWorlds d0
  let gam := gws.bind fun ws => cfg.gamble ws d0
  let (plans, g) := searchPlans ev cfg lc.plans g d0
  if plans.size ≤ 1 then return ((plans[0]?.map (·.1)).getD [], d0, ev, g)
  -- 同一批补全的局面用来比较所有计划；每个局面用它自己的局面评估（胜率可以直接平均）
  let mut g := g
  let mut worlds : Array (State × Eval × Eval × Rng) := #[]
  for _ in [0:lc.worlds] do
    let ((d, wev, oev), g') := det g s
    let (k, g'') := g'.next
    worlds := worlds.push (d, wev, oev, ⟨k⟩)
    g := g''
  let mut best : List Action := []
  let mut bestV : Rat := 0
  let mut first := true
  let mut scored : Array (List Action × Rat) := #[]
  for (plan, _) in plans do
    -- `xp-`：在补全的局面里能斩杀的计划当成赌一把（`gambleValue`）
    let v : Rat := match gws with
      | some ws =>
        if killsFirst ws plan then
          (worlds.map fun (d, wev, oev, r) => gambleValue wev oev (blindGamble ws plan) r d).foldl (· + ·) 0
        else ((worlds.map fun (d, wev, oev, r) => replyValue wev oev plan r d).foldl (· + ·) 0 : Int)
      | none => ((worlds.map fun (d, wev, oev, r) => replyValue wev oev plan r d).foldl (· + ·) 0 : Int)
    scored := scored.push (plan, v)
    if first || v > bestV then
      best := plan
      bestV := v
      first := false
  -- `xp-`：「试这条斩杀」（概率最大的打法）也在同一批世界里打分，比所有计划都高才打它
  let mut pick := best
  if let some gm := gam then
    let v := (worlds.map fun (d, wev, oev, r) => gambleValue wev oev gm r d).foldl (· + ·) 0
    if v > bestV then
      if !cfg.guard then return (gm.line, d0, ev, g)
      pick := gm.line
  if lc.ahead ≤ 1 then
    -- `xd-`：一定会被斩杀的话换成分最高的不会的
    if !cfg.guard then return (pick, d0, ev, g)
    let alts := (scored.toList.mergeSort (fun x y => x.2 ≥ y.2)).map (·.1)
    return (cfg.defend ev d0 pick alts, d0, ev, g)
  -- 平均分最高的几个计划，再往后看自己的下一个回合
  let top := (scored.toList.mergeSort (fun x y => x.2 ≥ y.2)).take lc.ahead
  let acfg : SearchCfg := { cfg with beam := lc.aheadBeam }
  first := true
  for (plan, _) in top do
    let v : Rat := ((worlds.map fun (d, wev, oev, r) => aheadValue wev oev acfg plan r d).foldl (· + ·) 0 : Int)
    if first || v > bestV then
      best := plan
      bestV := v
      first := false
  return (best, d0, ev, g)

/-- `xh-`：真的做了动作 `a`（从 `s` 到 `s'`）以后，更新记着的对手的奥秘（`Hidden.noteStep`）；没有记时就是 `s'` -/
def noteAct (s : State) (a : Action) (s' : State) : State :=
  if s.opp.secretBelief.isSome then Hidden.noteStep (fun x => x.step a) s s' else s'

/-- 同上，有随机结果的动作：每一组可能的奥秘用同一串随机数 `g` 重做一遍（`sampleChance`） -/
def noteChance (ev : Eval) (g : Rng) (a : Action) (s s' : State) : State :=
  if s.opp.secretBelief.isSome then Hidden.noteStep (fun x => (sampleChance ev g x a).map (·.1)) s s' else s'

/-- 在真实的局面里执行计划，同时在补全的局面里跟着执行；看到的不一样就停下（`true`：需要重新搜索）。
有随机的动作执行完也停下。真实的局面上记着对手的奥秘时（`xh-`），每做一个动作就更新记录（`noteAct`、`noteChance`）。 -/
def execChecked (ev : Eval) : List Action → Rng → State → State → Log → State × Rng × Log × Bool
  | [], g, s, _, done => (s, g, done.reverse, false)
  | a :: rest, g, s, d, done =>
    match s.step a with
    | some s' =>
      let s'' := noteAct s a s'
      match d.step a with
      | some d' =>
        if observe s' == observe d' then execChecked ev rest g s'' d' ((s, a) :: done)
        else (s'', g, ((s, a) :: done).reverse, true)
      | none => (s'', g, ((s, a) :: done).reverse, true)
    | none =>
      match sampleChance ev g s a with
      | some (s', g') => (noteChance ev g a s s', g', ((s, a) :: done).reverse, true)
      | none => (s, g, done.reverse, true)

/-- 考虑对手地打完这一回合（最多重新搜索 `fuel` 次） -/
def lookTurn (cfg : SearchCfg) (lc : LookCfg) (det : Det) :
    Nat → Rng → State → State × Rng × Log
  | 0, g, s => (s, g, [])
  | fuel + 1, g, s =>
    if s.gameOver then (s, g, [])
    else
      let (plan, d0, ev, g) := lookPlan cfg lc det g s
      let (s, g, done, again) := execChecked ev plan g s d0 []
      if again then
        let (s, g, more) := lookTurn cfg lc det fuel g s
        (s, g, done ++ more)
      else (s, g, done)

/-! ### 盖住看不到的牌再想（`xm-`，第 19 条）

上面的 `lookTurn` 直接在真实的局面上补全：洗牌只用到「有哪几张」，但洗出来的结果和这些牌原来的顺序有关，
所以同一串随机数下，看不到的牌怎么排会影响 AI 的决定。平均下来这不带来信息，可是「AI 没有偷看」没有办法逐个决定地证明，
只能靠读代码。`xm-` 换一种写法，让它可以证明（`NoPeek.lean`）：

1. **先盖住再想**（`maskState`）：自己的牌库、对手看不到的牌（手牌、牌库、奥秘合在一起）按公开的牌表排成固定的顺序，
   再摆成「对手手里几张、牌库几张、奥秘几个」的样子。只要看得到的东西一样、看不到的牌总共是那几张，盖住以后就是同一个局面。
   AI 想的那一部分（`Think`，推演、网络都在里面）只拿得到盖住的局面。
2. **想和对局用两串随机数**：AI 的随机数和随机法术的结果分开，AI 想的时候拿不到对局后面的随机数。
3. 执行时照样只比看得到的部分（`observe`）；有随机结果的动作用的随机数记下来（`MStep.seed`），那是已经发生、看得到的事。
   发现牌不支持（真实的局面上挑哪张要用局面评估，会用到看不到的牌）；十六套牌里没有发现牌。

补全还是把盖住的牌随机洗一遍，所以想的办法和原来一样，只是随机数不同。 -/

/-- 不是从牌组来的牌（比如对手发现的牌）盖住以后的样子：打不出来的白板。十六套牌里没有这样的牌 -/
def blankCard : Card := { name := "未知的牌", cost := 99, kind := .spell (.draw 0) }

/-- 一堆牌按公开的牌表 `ref` 排成固定的顺序：只看每种牌有几张；牌表里没有的换成白板 -/
def canonCards (ref pool : List Card) : List Card :=
  let l := ref.eraseDups.flatMap fun c => List.replicate (pool.count c) c
  l ++ List.replicate (pool.length - l.length) blankCard

/-- 对手看不到的牌：手牌（幸运币看得出来，不算）、牌库、生效中的奥秘 -/
def hiddenPool (oppDeck : Deck) (s : State) : List Card :=
  (s.opp.hand.filter fun c => !isCoin c) ++ s.opp.deck ++ s.opp.secrets.filterMap (secretCard oppDeck)

/-- 盖住看不到的部分：自己的牌库、对手的手牌、牌库和奥秘都换成按公开的牌表排好的（见上） -/
def maskState (myDeck oppDeck : Deck) (s : State) : State :=
  let coins := s.opp.hand.filter isCoin
  let n := s.opp.hand.length - coins.length
  let (secs, rest) := pickSecrets s.opp.secrets.length (canonCards oppDeck.cards (hiddenPool oppDeck s))
  { me := { s.me with deck := canonCards myDeck.cards s.me.deck, secretBelief := none }
    opp := { s.opp with
      hand := coins ++ rest.take n
      deck := rest.drop n
      secrets := secs.map Card.toSecret ++ List.replicate (s.opp.secrets.length - secs.length) blankCard.toSecret
      dormant := [] } }

/-- AI 想的那一部分：从（盖住的）局面选一个计划，和搜索用的那个补全的局面、它的局面评估 -/
abbrev Think := Rng → State → List Action × State × Eval × Rng

/-- 执行时的一步：做之前的局面、动作，有随机结果的动作用的随机数，做完以后的局面（已经更新了记录） -/
structure MStep where
  before : State
  act : Action
  seed : Option UInt64
  after : State

/-- 打出一张随机法术，结果只由 `r` 决定 -/
def seededPlay (r : UInt64) (a : Action) (s : State) : Option State := (samplePlayRandom ⟨r⟩ s a).map (·.1)

/-- 同 `noteChance`，只用于随机法术 -/
def noteSeeded (r : UInt64) (a : Action) (s s' : State) : State :=
  if s.opp.secretBelief.isSome then Hidden.noteStep (seededPlay r a) s s' else s'

/-- 和 `execChecked` 一样执行计划；随机法术从对局的随机数 `g` 里抽一个数 `r`，结果只用 `r` -/
def maskExec : List Action → Rng → State → State → State × Rng × List MStep × Bool
  | [], g, s, _ => (s, g, [], false)
  | a :: rest, g, s, d =>
    match s.step a with
    | some s' =>
      match d.step a with
      | some d' =>
        if observe s' == observe d' then
          let (t, g, l, again) := maskExec rest g (noteAct s a s') d'
          (t, g, ⟨s, a, none, noteAct s a s'⟩ :: l, again)
        else (noteAct s a s', g, [⟨s, a, none, noteAct s a s'⟩], true)
      | none => (noteAct s a s', g, [⟨s, a, none, noteAct s a s'⟩], true)
    | none =>
      match seededPlay g.next.1 a s with
      | some s' => (noteSeeded g.next.1 a s s', g.next.2, [⟨s, a, some g.next.1, noteSeeded g.next.1 a s s'⟩], true)
      | none => (s, g.next.2, [], true)

/-- 盖住看不到的牌再想，打完这一回合（最多重新想 `fuel` 次）：`ga` 是 AI 的随机数，`g` 是对局的随机数 -/
def maskTurn (think : Think) (mask : State → State) : Nat → Rng → Rng → State → State × Rng × List MStep
  | 0, _, g, s => (s, g, [])
  | fuel + 1, ga, g, s =>
    if s.gameOver then (s, g, [])
    else
      let (plan, d0, _, ga) := think ga (mask s)
      let (s, g, l, again) := maskExec plan g s d0
      if again then
        let (s, g, l') := maskTurn think mask fuel ga g s
        (s, g, l ++ l')
      else (s, g, l)

/-! ## AI 的种类 -/

/-! ## 文献里的基线：动态深度的前瞻（Dynamic Lookahead）

[Hearthstone AI Competition](https://hearthstoneai.github.io) 2020 年预组卡组赛道的冠军
（Sebastian Miller，72.34%，见 [2020 年的结果](https://hearthstoneai.github.io/files/slides/2020-Results-Hearthstone-AI-Competition.pdf)；
源代码在 [比赛网站的下载页](https://hearthstoneai.github.io/botdownloads.html)）。前三名都是这一类，
都从 2019 年冠军 Tom Heimbrodt 的代码改来（「带启发式和可变深度的剪枝广度优先搜索」）。这里照着冠军的代码重写：

* **一次只决定一个动作**：试每一个合法的动作，每个动作再往下穷举自己这一回合的动作，最多再走 `d` 步；
  一个节点的值是「它自己的局面分」和「最好的子节点的值」中较大的那个（所以计划可以在任何地方停下）。
  选值最高的动作（一样高时取第一个；「结束回合」排在第一个，它的值是结束回合以后的局面分），
  在真实的局面里执行，再从头想下一个动作。
* **深度看可以选的动作有几个**（包括结束回合）：少于 5 个再走 3 步，5 到 24 个再走 2 步，25 个以上再走 1 步。
  没有计时器，这就是它控制计算量的唯一办法。
* **局面分**（冠军的 `BetterScore`）：对手死了是最大值，自己死了是最小值，否则
  `2·自己英雄的生命 − 3·对手英雄的生命 + 4·自己的随从数 − 6·对手的随从数 + Σ自己的随从(5·生命 + 6·攻击) − Σ对手的随从(9·生命 + 8·攻击)`。
  英雄的生命不算护甲（比赛用的模拟器 SabberStone 里 `Health` 不含护甲）。
* **不考虑对手**：不推演对手的回合，也不猜对手的牌。比赛的框架把对手的手牌和牌库换成什么也不做的假牌，
  它就在这样的局面上模拟。这里的做法是：每次想之前把看不到的部分随机补全（`determinize`），
  再去掉对手的奥秘（假牌不会触发），自己的牌库重新洗（不偷看抽到什么）。
* 有随机的动作只模拟一次（抽一个结果）；没有斩杀搜索（对手死了是最大值，穷举时自然会找到短的斩杀）。

和原版的差别：这里的合法动作是 `aiActions` 里合法的那些（随从只放在最右边）；发现按它的局面分挑。

对照（`wdla`）：同样的搜索，换成这个项目的局面分（`Agent.evalFor`，默认是手写的权重），
用来分开「搜索的办法」和「局面分」各自的作用。这时「结束回合」的值是现在这个局面的分（`ev.cur`），
和整回合搜索给计划打分的办法一样：学出来的胜率分「回合结束时」和「回合开始时」两个模型，
结束回合以后换对手行动，两个模型的分不能直接比。 -/

/-- 2020 年冠军的局面分（从当前玩家 `s.me` 的角度） -/
def dlaScore (s : State) : Int :=
  if s.opp.hero.hp == 0 then 1000000000
  else if s.me.hero.hp == 0 then -1000000000
  else
    let side (p : Player) (h a : Int) : Int := (p.board.map fun m => h * m.hp + a * m.atk).sum
    2 * s.me.hero.hp - 3 * s.opp.hero.hp + 4 * s.me.board.length - 6 * s.opp.board.length
      + side s.me 5 6 - side s.opp 9 8

def dlaEval : Eval := ⟨dlaScore, fun s => dlaScore s.swap⟩

/-- 合法的动作（`aiActions` 里能执行的；有随机的动作只要能抽到结果就算） -/
def dlaOptions (s : State) : List Action :=
  (aiActions s).filter fun a => (s.step a).isSome || (sampleChance dlaEval ⟨1⟩ s a).isSome

/-- 再往下最多走 `d` 步时一个局面的值（局面评估 `ev`）：它自己的分和最好的子节点的值中较大的那个 -/
def dlaValue (ev : Eval) : Nat → Rng → State → Int × Rng
  | 0, g, s => (ev.cur s, g)
  | d + 1, g, s =>
    if s.gameOver then (ev.cur s, g)
    else (dlaOptions s).foldl (init := (ev.cur s, g)) fun (best, g) a =>
      match doAction ev g s a with
      | some (c, g) => let (v, g) := dlaValue ev d g c; (max best v, g)
      | none => (best, g)

/-- 下一个动作（`none` 是结束回合）：在补全的局面 `m` 上想；`endV` 是结束回合的值 -/
def dlaMove (ev : Eval) (endV : State → Int) (g : Rng) (m : State) : Option Action × Rng :=
  let opts := dlaOptions m
  let n := opts.length + 1
  let d := if n ≥ 5 then (if n ≥ 25 then 1 else 2) else 3
  -- 结束回合排第一个
  let (best, _, g) := opts.foldl (init := ((none : Option Action), endV m, g))
    fun (best, bv, g) a =>
      match doAction ev g m a with
      | some (c, g) =>
        let (v, g) := dlaValue ev d g c
        if v > bv then (some a, v, g) else (best, bv, g)
      | none => (best, bv, g)
  (best, g)

/-- 想之前把看不到的部分补全：对手的手牌、牌库按对手的牌组随机补全，去掉对手的奥秘，自己的牌库重新洗 -/
def dlaMask (oppDeck : Deck) (g : Rng) (s : State) : State × Rng :=
  let (m, g) := determinize oppDeck g s
  ({ m with opp := { m.opp with secrets := [], dormant := [] } }, g)

/-- 原版「结束回合」的值：结束回合以后（从自己的角度看）的局面分 -/
def dlaEnd (m : State) : Int := dlaScore m.endTurn.swap

/-- 用动态深度的前瞻打完这一回合（最多 `fuel` 个动作）；`ev` 是局面评估、`endV` 是结束回合的值
（原版是 `dlaEval` 和 `dlaEnd`） -/
def dlaTurn (ev : Eval) (endV : State → Int) (oppDeck : Deck) : Nat → Rng → State → State × Rng × Log
  | 0, g, s => (s, g, [])
  | fuel + 1, g, s =>
    if s.gameOver then (s, g, [])
    else
      let (m, g) := dlaMask oppDeck g s
      match dlaMove ev endV g m with
      | (none, g) => (s, g, [])
      | (some a, g) =>
        match doAction ev g s a with
        | some (s', g) =>
          let (s'', g, l) := dlaTurn ev endV oppDeck fuel g s'
          (s'', g, (s, a) :: l)
        | none => (s, g, [])

inductive Level where
  /-- 贪心：每次选做完之后局面分最高的一个动作 -/
  | greedy
  /-- 整回合搜索 -/
  | search
  /-- 整回合搜索，加上看不到的牌（随机补全）和对手的回应 -/
  | look
  /-- 文献里的基线：2020 年比赛冠军的动态深度前瞻（`dlaTurn`），用冠军的局面分（`dlaEval`） -/
  | dla
  /-- 同样的搜索，用这个项目的局面评估（`Agent.evalFor`） -/
  | wdla
  deriving Repr, DecidableEq, Inhabited

/-- 考虑对手的 AI 对对手的牌表知道多少 -/
inductive Know where
  /-- 知道对手的牌表 -/
  | list
  /-- 只知道职业：按对手亮出来的牌推断他用的是哪种卡组（贝叶斯更新） -/
  | infer
  /-- 只知道职业：按先验抽卡组，不看亮出来的牌（用来对比） -/
  | prior
  deriving Repr, DecidableEq, Inhabited

structure Agent where
  level : Level := .greedy
  /-- 局面分的权重 -/
  w : Weights := {}
  /-- 每套牌自己的权重（「这套牌怎么赢」）；列表里没有的牌组用 `w` -/
  plans : List (String × Weights) := []
  cfg : SearchCfg := {}
  look : LookCfg := {}
  know : Know := .list
  /-- 环境里的卡组和先验权重：`know` 是 `infer` 或 `prior` 时，对手的卡组从同一个职业的卡组里推断 -/
  field : List (Deck × Nat) := []
  /-- 每套牌自己的局面评估（第五步学出来的胜率，见 `Value.lean`）；列表里没有的牌组用权重算的局面分 -/
  evals : List (String × Eval) := []
  /-- 按「自己的卡组，对手的卡组」分开的局面评估；列表里没有的组合用 `evals` -/
  vsEvals : List ((String × String) × Eval) := []
  /-- 贪心 AI 打分和执行用分开的随机数（`aiStepFair`）；原来的贪心有随机数泄漏，为了能重现以前的结果保留不变 -/
  fair : Bool := false
  /-- 别的模块定义的打法（比如 `Net.lean` 的小网络）：有的话 `Agent.turn` 直接用它，上面的设置只给它参考 -/
  custom : Option (Deck → Deck → Rng → State → State × Rng × Log) := none
  /-- 别的模块定义的打法里想的那一部分（`mask` 用） -/
  think : Option (Deck → Deck → Think) := none
  /-- 名字前加 `xm-`（第 19 条）：盖住看不到的牌再想（`maskTurn`），证明了不偷看（`NoPeek.lean`）。
  只用于知道对手牌表、考虑对手的 AI（`Agent.thinks`） -/
  mask : Bool := false
  deriving Inhabited

/-- 用牌组 `d` 时的权重 -/
def Agent.weightsFor (ag : Agent) (d : Deck) : Weights := (ag.plans.lookup d.name).getD ag.w

/-- 用牌组 `d` 打牌组 `o` 时的局面评估 -/
def Agent.evalFor (ag : Agent) (d o : Deck) : Eval :=
  match ag.vsEvals.lookup (d.name, o.name) with
  | some e => e
  | none =>
    match ag.evals.lookup d.name with
    | some e => e
    | none => (ag.weightsFor d).eval

/-- 知道对手牌表的 AI 的补全（`xh-`、`xhd-` 时只抽和记录对得上的，`determinizeH`；`ph-`、`pm数字-` 时偷看） -/
def Agent.listDet (ag : Agent) (myDeck oppDeck : Deck) : Det := fun g s =>
  let (d, g) := if ag.cfg.hist && ag.cfg.histDet then determinizeH oppDeck g s ag.cfg.peekHand
    else determinize oppDeck g s ag.cfg.peekHand
  let (d, g) := mixHand ag.cfg.peekMix s d g
  ((d, ag.evalFor myDeck oppDeck, (ag.weightsFor oppDeck).eval), g)

/-- 这个 AI 能不能盖住看不到的牌再想（`xm-`）：要有想的那一部分（`think`，或者就是 `look`），而且知道对手的牌表；
会偷看的（`ph-`、`pm数字-`）盖住以后看到的是假的手牌，没有意义，不行 -/
def Agent.thinks (ag : Agent) : Bool :=
  ag.know == .list && !ag.cfg.peekHand && ag.cfg.peekMix == 0 && (ag.think.isSome || (ag.custom.isNone && ag.level == .look))

/-- 想的那一部分：`think`；没有时是 `look` 的（`lookPlan`） -/
def Agent.thinkFn (ag : Agent) (myDeck oppDeck : Deck) : Think :=
  match ag.think with
  | some f => f myDeck oppDeck
  | none => lookPlan ag.cfg ag.look (ag.listDet myDeck oppDeck)

/-- AI 用牌组 `myDeck` 打完自己的一回合；`oppDeck` 是对手的牌组。
贪心和整回合搜索 AI 在真实的局面上试动作，按真实的对手卡组评估。
考虑对手的 AI 在每个补全的局面里按补全时假设的对手卡组评估（`know` 是 `list` 时就是真实的对手卡组），
推演对手的回应时，假设对手按这种卡组的权重打。 -/
def Agent.turnBuiltin (ag : Agent) (myDeck oppDeck : Deck) (g : Rng) (s : State) : State × Rng × Log :=
  match ag.level with
  | .greedy => if ag.fair then playTurnFair (ag.evalFor myDeck oppDeck) 60 g s
    else playTurn (ag.evalFor myDeck oppDeck) 60 g s
  | .search => searchTurn (ag.evalFor myDeck oppDeck) ag.cfg 20 g s
  | .dla => dlaTurn dlaEval dlaEnd oppDeck 60 g s
  | .wdla => let ev := ag.evalFor myDeck oppDeck; dlaTurn ev ev.cur oppDeck 60 g s
  | .look =>
    let det : Det := match ag.know with
      | .list => ag.listDet myDeck oppDeck
      | k =>
        let cands := ag.field.filter fun (d, _) => d.heroPower == oppDeck.heroPower
        fun g s =>
          let ((d, dk), g) := determinizeFrom cands (k == .infer) oppDeck g s
          ((d, ag.evalFor myDeck dk, (ag.weightsFor dk).eval), g)
    lookTurn ag.cfg ag.look det 20 g s

/-- `xm-` 的一回合：从对局的随机数里抽一个数当 AI 自己的随机数，盖住看不到的牌再想 -/
def Agent.turnMasked (ag : Agent) (myDeck oppDeck : Deck) (g : Rng) (s : State) : State × Rng × List MStep :=
  let (k, g) := g.next
  maskTurn (ag.thinkFn myDeck oppDeck) (maskState myDeck oppDeck) 20 ⟨k⟩ g s

/-- AI 打完自己的一回合：`xm-` 用 `Agent.turnMasked`；有别的模块定义的打法（`custom`）就用它，否则用 `Agent.turnBuiltin`。
`xh-`（`cfg.hist`）时，先整理记着的对手的奥秘（`prepBelief`），打完再按回合结束时的触发器更新（`noteFinish`） -/
def Agent.turn (ag : Agent) (myDeck oppDeck : Deck) (g : Rng) (s : State) : State × Rng × Log :=
  let s := if ag.cfg.hist then prepBelief oppDeck s else s
  let (s, g, log) := if ag.mask then
      let (s, g, l) := ag.turnMasked myDeck oppDeck g s
      (s, g, l.map fun x => (x.before, x.act))
    else match ag.custom with
    | some f => f myDeck oppDeck g s
    | none => ag.turnBuiltin myDeck oppDeck g s
  (if ag.cfg.hist then noteFinish s else s, g, log)

/-- 对局结果（从先手的角度） -/
inductive Result where
  | firstWins | secondWins | draw
  deriving Repr, DecidableEq

/-- 局面结束时的结果；`firstToMove` 表示当前玩家是不是先手 -/
def resultOf (s : State) (firstToMove : Bool) : Option Result :=
  if s.meDead && s.oppDead then some .draw
  else if s.oppDead then some (if firstToMove then .firstWins else .secondWins)
  else if s.meDead then some (if firstToMove then .secondWins else .firstWins)
  else none

/-- 一局最多打几个回合（双方合计）。真实游戏里第 89 个回合打完还没分出胜负，第 90 个回合开始时算平局
（https://hearthstone.wiki.gg/wiki/Turn ），这里也一样。以前是 60 个回合：两套战士护甲多，
互相打到牌库见底、开始吃疲劳的时候往往已经过了 60 个回合，结果算成平局（`simulate cell`）。 -/
def turnCap : Nat := 89

/-- 打一局，`a` 先手由 `aa` 操作，`b` 后手由 `ab` 操作；最多 `turns` 个回合（双方合计），超过算平局。
返回结果、打了几个回合、是不是因为回合数用完才平局，以及用剩的随机数 -/
def gameLen (g : Rng) (a b : Deck) (aa ab : Agent) (turns : Nat := turnCap) : Result × Nat × Bool × Rng :=
  let (s, g) := setup g a b
  let rec loop : Nat → Nat → Rng → State → Bool → Result × Nat × Bool × Rng
    | 0, k, g, _, _ => (.draw, k, true, g)
    | t + 1, k, g, s, first =>
      match resultOf s first with
      | some r => (r, k, false, g)
      | none =>
        let (s, g, _) := if first then aa.turn a b g s else ab.turn b a g s
        match resultOf s first with
        | some r => (r, k + 1, false, g)
        | none =>
          let s := s.endTurn
          loop t (k + 1) g s (!first)
  loop turns 0 g s true

/-- 打一局，`a` 先手由 `aa` 操作，`b` 后手由 `ab` 操作；最多 `turns` 个回合（双方合计），超过算平局 -/
def game (g : Rng) (a b : Deck) (aa ab : Agent) (turns : Nat := turnCap) : Result × Rng :=
  let (r, _, _, g) := gameLen g a b aa ab turns
  (r, g)

/-- 从命令行参数里取出 `turns=N`（每局最多的回合数）：返回它（没有就是 `turnCap`）和其余的参数 -/
def turnsArg (args : List String) : Nat × List String :=
  let (t, rest) := args.partition (·.startsWith "turns=")
  ((t.head? >>= fun s => (s.drop 6).toString.toNat?).getD turnCap, rest)

/-! ## 看一局 -/

def targetName (s : State) : Target → String
  | .hero .enemy => "敌方英雄"
  | .hero .friendly => "我方英雄"
  | .minion .enemy i => "敌方" ++ ((s.opp.board[i]?.map (·.name)).getD "?")
  | .minion .friendly i => "我方" ++ ((s.me.board[i]?.map (·.name)).getD "?")

def describe (s : State) (a : Action) : String :=
  match a with
  | .play i t _ _ =>
    "打出" ++ ((s.me.hand[i]?.map (·.name)).getD "?") ++ ((t.map fun t => "→" ++ targetName s t).getD "")
  | .attack i d => ((s.me.board[i]?.map (·.name)).getD "?") ++ "攻击" ++ targetName s d
  | .heroAttack d => "英雄攻击" ++ targetName s d
  | .heroPower t => "英雄技能" ++ ((t.map fun t => "→" ++ targetName s t).getD "")

def playerLine (name : String) (p : Player) : String :=
  s!"{name} {p.hero.hp} 血" ++ (if p.hero.armor > 0 then s!" {p.hero.armor} 甲" else "")
    ++ s!"，手牌 {p.hand.length}，牌库 {p.deck.length}，场上：" ++
    ", ".intercalate (p.board.map fun m => s!"{m.name} {m.atk}/{m.hp}")

/-- 打一局并记下过程 -/
def gameTrace (g : Rng) (a b : Deck) (aa ab : Agent) (turns : Nat := turnCap) : List String :=
  let (s, g) := setup g a b
  let rec loop : Nat → Nat → Rng → State → Bool → List String → List String
    | 0, _, _, _, _, log => log ++ ["回合数用完，平局"]
    | t + 1, k, g, s, first, log =>
      let (me, opp) := if first then (a.name, b.name) else (b.name, a.name)
      let log := log ++ [s!"第 {k} 回合（{me}，{s.me.avail} 费）"]
      let (s, g, acts) := if first then aa.turn a b g s else ab.turn b a g s
      let log := log ++ acts.map fun (x, act) => "  " ++ describe x act
      let log := log ++ ["  " ++ playerLine me s.me, "  " ++ playerLine opp s.opp]
      match resultOf s first with
      | some r => log ++ [match r with
          | .firstWins => s!"{a.name} 获胜" | .secondWins => s!"{b.name} 获胜" | .draw => "平局"]
      | none =>
        let s := s.endTurn
        match resultOf s (!first) with
        | some r => log ++ [match r with
            | .firstWins => s!"{a.name} 获胜" | .secondWins => s!"{b.name} 获胜" | .draw => "平局"]
        | none => loop t (k + 1) g s (!first) log
  loop turns 1 g s true []

/-- 两套牌各先手 `n` 局（轮流先手，随机数接着用），每一局：`(a 是不是先手, 结果, 回合数, 是不是回合数用完)` -/
def matchupGames (seed : UInt64) (a b : Deck) (aa ab : Agent) (n : Nat) (turns : Nat := turnCap) :
    Array (Bool × Result × Nat × Bool) := Id.run do
  let mut g : Rng := ⟨seed⟩
  let mut out := #[]
  for _ in [0:n] do
    let (r, k, c, g') := gameLen g a b aa ab turns
    g := g'
    out := out.push (true, r, k, c)
    let (r, k, c, g') := gameLen g b a ab aa turns
    g := g'
    out := out.push (false, r, k, c)
  return out

/-- 两套牌各先手 `n` 局：`(a 赢, b 赢, 平局)` -/
def matchup (seed : UInt64) (a b : Deck) (aa ab : Agent) (n : Nat) (turns : Nat := turnCap) : Nat × Nat × Nat :=
  (matchupGames seed a b aa ab n turns).foldl (init := (0, 0, 0)) fun (wa, wb, dr) (aFirst, r, _, _) =>
    match r, aFirst with
    | .draw, _ => (wa, wb, dr + 1)
    | .firstWins, true | .secondWins, false => (wa + 1, wb, dr)
    | _, _ => (wa, wb + 1, dr)

/-! ## 牌组 -/

def copies (n : Nat) (c : Card) : List Card := List.replicate n c

/-- 快攻猎人：低费随从、冲锋、打脸 -/
def aggroHunter : Deck where
  name := "快攻猎人"
  heroPower := HeroPowers.steadyShot
  cards :=
    copies 2 arcaneShot ++ copies 2 leperGnome ++ copies 2 abusiveSergeant ++ copies 2 timberWolf
    ++ copies 2 stonetuskBoar ++ copies 2 bloodfenRaptor ++ copies 2 kindlyGrandmother
    ++ copies 2 direWolfAlpha ++ copies 2 wolfrider ++ copies 2 ironfurGrizzly ++ copies 2 bearshark
    ++ copies 2 flankingStrike ++ copies 2 infestedWolf ++ copies 2 savannahHighmane
    ++ [leeroyJenkins, kingKrush]

/-- 控制法师：解场法术、嘲讽、大随从和直伤 -/
def controlMage : Deck where
  name := "控制法师"
  heroPower := HeroPowers.fireblast
  cards :=
    copies 2 frostbolt ++ copies 2 arcaneIntellect ++ copies 2 fireball ++ copies 2 flamestrike
    ++ [blizzard, arcaneExplosion, iceBarrier, iceBlock, pyroblast]
    ++ copies 2 twilightFlamecaller ++ copies 2 acolyteOfPain ++ copies 2 earthenRingFarseer
    ++ [harvestGolem] ++ copies 2 chillwindYeti ++ copies 2 senjinShieldmasta ++ copies 2 azureDrake
    ++ [fenCreeper, archmage] ++ copies 2 boulderfistOgre

/-- 中速战士：武器、护甲、突袭和冲锋随从 -/
def midWarrior : Deck where
  name := "中速战士"
  heroPower := HeroPowers.armorUp
  cards :=
    copies 2 fieryWarAxe ++ copies 2 execute ++ copies 2 shieldBlock ++ [whirlwind, bash]
    ++ copies 2 riverCrocolisk ++ copies 2 frothingBerserker ++ copies 2 fierceMonkey
    ++ copies 2 rabidWorgen ++ copies 2 chillwindYeti ++ copies 2 korkronElite
    ++ copies 2 warsongOutrider ++ copies 2 arcaniteReaper ++ copies 2 shieldmaiden
    ++ [bootyBayBodyguard, silverfuryStalwart, obsidianDestroyer, tidalRevenant]

/-- 圣骑士：圣盾随从、增益、群体伤害和回复 -/
def shieldPaladin : Deck where
  name := "圣盾骑士"
  heroPower := HeroPowers.reinforce
  cards :=
    copies 2 consecration ++ copies 2 hammerOfWrath ++ copies 2 blessingOfKings
    ++ [handOfAdal, layOnHands, avengingWrath]
    ++ copies 2 goldshireFootman ++ copies 2 argentSquire ++ copies 2 shieldedMinibot
    ++ copies 2 scarletCrusader ++ copies 2 chillwindYeti ++ copies 2 senjinShieldmasta
    ++ copies 2 silverHandKnight ++ copies 2 dalaranCrusader
    ++ [amberWatcher, cairneBloodhoof, boulderfistOgre, boulderfistOgre, guardianOfKings]

def decks : List Deck := [aggroHunter, controlMage, midWarrior, shieldPaladin]

/-! 同一个职业的另一种卡组：真实对局里只看得到对手的职业，要从他亮出来的牌推断是哪一种（第四步）。 -/

/-- 奥秘猎人：奥秘、亡语和后期大随从 -/
def secretHunter : Deck where
  name := "奥秘猎人"
  heroPower := HeroPowers.steadyShot
  cards :=
    copies 2 snakeTrap ++ copies 2 explosiveTrap ++ copies 2 snipe ++ [arcaneShot]
    ++ copies 2 kindlyGrandmother ++ copies 2 bloatedPython ++ copies 2 bearshark ++ copies 2 ironfurGrizzly
    ++ [dreadscale] ++ copies 2 explodingBloatbat ++ copies 2 flankingStrike ++ copies 2 infestedWolf
    ++ copies 2 rodentNest ++ [onTheHunt, venomstrikeBow] ++ copies 2 savannahHighmane
    ++ [cairneBloodhoof, kingKrush]

/-- 节奏法师：低费随从、法术触发和直伤 -/
def tempoMage : Deck where
  name := "节奏法师"
  heroPower := HeroPowers.fireblast
  cards :=
    copies 2 manaWyrm ++ copies 2 arcaneMissiles ++ copies 2 frostbolt ++ copies 2 sorcerersApprentice
    ++ copies 2 koboldGeomancer ++ [bloodmageThalnos, arcaneExplosion, wildPyromancer, counterspell, spectralTrainee]
    ++ copies 2 arcaneIntellect ++ copies 2 twilightFlamecaller ++ copies 2 fireball ++ copies 2 violetTeacher
    ++ copies 2 chillwindYeti ++ copies 2 azureDrake ++ [flameLance, archmage, pyroblast]

/-- 控制战士：护甲、解场、嘲讽和大随从 -/
def controlWarrior : Deck where
  name := "控制战士"
  heroPower := HeroPowers.armorUp
  cards :=
    copies 2 execute ++ copies 2 shieldBlock ++ copies 2 swordAndBoard ++ [whirlwind, bash, ironHide, devastate]
    ++ copies 2 armorsmith ++ [publicDefender] ++ copies 2 acolyteOfPain ++ copies 2 deathsBite
    ++ copies 2 senjinShieldmasta ++ copies 2 shieldmaiden ++ [bootyBayBodyguard, silverfuryStalwart, cairneBloodhoof]
    ++ [bogCreeper, amaniWarBear, furiousEttin, tidalRevenant, giantMastodon, fierceMonkey]

/-- 快攻骑士：低费随从、增益和冲锋 -/
def aggroPaladin : Deck where
  name := "快攻骑士"
  heroPower := HeroPowers.reinforce
  cards :=
    copies 2 righteousProtector ++ copies 2 brazenZealot ++ copies 2 blessingOfMight ++ copies 2 divineStrength
    ++ copies 2 sanguineSoldier ++ copies 2 nobleSacrifice ++ copies 2 argentSquire ++ copies 2 abusiveSergeant
    ++ copies 2 leperGnome ++ copies 2 shieldedMinibot ++ copies 2 forQuelthalas ++ [blessingOfKings, hammerOfWrath]
    ++ copies 2 argentHorserider ++ copies 2 chillbladeChampion ++ [raidLeader, leeroyJenkins]

def moreDecks : List Deck := [secretHunter, tempoMage, controlWarrior, aggroPaladin]

/-- 八套牌：每个职业两种 -/
def allDecks : List Deck := decks ++ moreDecks

/-! ## 扩卡池：再加四个职业，每个职业两种卡组

文献综述「下一步」的第 5 条。上面的八套牌（`allDecks`）只有猎人、法师、战士、圣骑士；这里加上德鲁伊、牧师、潜行者、术士，
每个职业两种卡组，都只用引擎能精确表示的真实卡牌（`RealCards.lean`）。萨满没有能表示的英雄技能（图腾召唤是随机的），
恶魔猎手和死亡骑士能表示的职业卡太少，没有加。

`allDecks` 不变（以前所有的结果、学出来的系数、网络的输入都按它），十六套牌是 `pool16`；
对局程序、学习程序用 `pool=16` 选它（`poolArg`）。 -/

/-- 快攻德鲁伊：抉择出小随从、全体增益 -/
def aggroDruid : Deck where
  name := "快攻德鲁伊"
  heroPower := HeroPowers.shapeshift
  cards :=
    copies 2 innervate ++ copies 2 livingRoots ++ copies 2 powerOfTheWild ++ copies 2 markOfTheLotus
    ++ copies 2 druidOfTheReef ++ copies 2 druidOfTheSaber ++ copies 2 sowTheSoil ++ copies 2 leperGnome
    ++ copies 2 argentSquire ++ copies 2 direWolfAlpha ++ copies 2 harvestGolem ++ copies 2 raidLeader
    ++ copies 2 wolfrider ++ copies 2 parkPanther ++ [leeroyJenkins, abusiveSergeant]

/-- 控制牧师：治疗、解场、高生命的随从 -/
def controlPriest : Deck where
  name := "控制牧师"
  heroPower := HeroPowers.lesserHeal
  cards :=
    copies 2 holySmite ++ copies 2 powerWordShield ++ copies 2 northshireCleric ++ copies 2 shadowWordPain
    ++ copies 2 shadowWordDeath ++ copies 2 holyNova ++ [circleOfHealing, massDispel] ++ copies 2 earthenRingFarseer
    ++ copies 2 templeEnforcer ++ copies 2 holyFire ++ copies 2 senjinShieldmasta ++ copies 2 azureDrake
    ++ [darkshireAlchemist, cairneBloodhoof, sunwalker, priestessOfElune] ++ copies 2 chillwindYeti

/-- 节奏潜行者：连击、武器和直伤 -/
def tempoRogue : Deck where
  name := "节奏潜行者"
  heroPower := HeroPowers.daggerMastery
  cards :=
    copies 2 backstab ++ copies 2 coldBlood ++ copies 2 eviscerate ++ copies 2 si7Agent ++ copies 2 defiasRingleader
    ++ copies 2 perditionsBlade ++ [fanOfKnives, assassinate, sinisterStrike] ++ copies 2 leperGnome
    ++ copies 2 bloodfenRaptor ++ copies 2 undercityValiant ++ copies 2 earthenRingFarseer ++ copies 2 azureDrake
    ++ copies 2 chillwindYeti ++ [leeroyJenkins, bloodmageThalnos, darkIronDwarf]

/-- 动物园术士：低费随从、用生命换牌 -/
def zooWarlock : Deck where
  name := "动物园术士"
  heroPower := HeroPowers.lifeTap
  cards :=
    copies 2 flameImp ++ copies 2 voidwalker ++ copies 2 possessedVillager ++ copies 2 koboldLibrarian
    ++ copies 2 vulgarHomunculus ++ copies 2 impGangBoss ++ copies 2 direWolfAlpha ++ copies 2 abusiveSergeant
    ++ copies 2 leperGnome ++ copies 2 harvestGolem ++ copies 2 darkIronDwarf ++ copies 2 shatteredSunCleric
    ++ copies 2 fiendishCircle ++ copies 2 raidLeader ++ [leeroyJenkins, cultMaster]

/-- 控制德鲁伊：激活、解场、嘲讽和大随从 -/
def rampDruid : Deck where
  name := "控制德鲁伊"
  heroPower := HeroPowers.shapeshift
  cards :=
    copies 2 innervate ++ copies 2 wrath ++ copies 2 livingRoots ++ copies 2 keeperOfTheGrove
    ++ copies 2 starfall ++ copies 2 druidOfTheClaw ++ copies 2 ancientOfWar ++ [ancientOfLore, ironbarkProtector, moonfire]
    ++ copies 2 senjinShieldmasta ++ copies 2 chillwindYeti ++ copies 2 azureDrake ++ copies 2 starfire
    ++ [cairneBloodhoof, earthenRingFarseer, bite, healingTouch, sunwalker]

/-- 节奏牧师：低费随从、加生命、解场 -/
def tempoPriest : Deck where
  name := "节奏牧师"
  heroPower := HeroPowers.lesserHeal
  cards :=
    copies 2 northshireCleric ++ copies 2 powerWordShield ++ copies 2 holySmite ++ copies 2 kulTiranChaplain
    ++ copies 2 radiantElemental ++ copies 2 kabalTalonpriest ++ copies 2 powerInfusion ++ copies 2 shadowedSpirit
    ++ copies 2 shadowWordPain ++ copies 2 argentSquire ++ copies 2 shatteredSunCleric ++ copies 2 templeEnforcer
    ++ copies 2 chillwindYeti ++ copies 2 darkIronDwarf ++ [lightwarden, cairneBloodhoof]

/-- 控制潜行者：解场、连击消灭、过牌 -/
def controlRogue : Deck where
  name := "控制潜行者"
  heroPower := HeroPowers.daggerMastery
  cards :=
    copies 2 backstab ++ copies 2 eviscerate ++ copies 2 fanOfKnives ++ copies 2 shiv ++ copies 2 si7Agent
    ++ copies 2 assassinate ++ copies 2 vilespineSlayer ++ copies 2 shadoPanRider ++ copies 2 coldtoothYeti
    ++ copies 2 azureDrake ++ copies 2 earthenRingFarseer ++ copies 2 senjinShieldmasta ++ copies 2 lootHoarder
    ++ [sprint, gadgetzanAuctioneer, cairneBloodhoof, crazedChemist]

/-- 控制术士：群体伤害、消灭、嘲讽和用生命换牌 -/
def controlWarlock : Deck where
  name := "控制术士"
  heroPower := HeroPowers.lifeTap
  cards :=
    copies 2 hellfire ++ copies 2 shadowBolt ++ copies 2 siphonSoul ++ copies 2 drainLife ++ copies 2 voidwalker
    ++ copies 2 despicableDreadlord ++ copies 2 senjinShieldmasta ++ copies 2 earthenRingFarseer ++ copies 2 azureDrake
    ++ copies 2 mogushanWarden ++ copies 2 acolyteOfPain
    ++ [twistingNether, felfirePotion, siegebreaker, cairneBloodhoof, lordOfTheArena, bigGameHunter, queenOfPain, backfire]

/-- 新加的八套牌：前四套每个职业一种，后四套是同一个职业的另一种（和 `allDecks` 的排法一样） -/
def newDecks : List Deck :=
  [aggroDruid, controlPriest, tempoRogue, zooWarlock, rampDruid, tempoPriest, controlRogue, controlWarlock]

/-- 十六套牌：前八套就是 `allDecks`（编号不变），后八套是 `newDecks` -/
def pool16 : List Deck := allDecks ++ newDecks

theorem pool16_sizes : pool16.map (·.cards.length) = List.replicate 16 30 := by decide

/-- 十六套牌里同名的牌都是同一张牌（推断对手的卡组、伤害潜力的表、网络的词表都按名字找牌） -/
theorem pool16_names : ((pool16.flatMap (·.cards)).eraseDups.map (·.name)).Nodup := by decide +kernel

/-- 新加的八套牌的职业（英雄技能）和原来的八套牌都不一样 -/
theorem newDecks_new_classes :
    ∀ d ∈ newDecks, ∀ e ∈ allDecks, (d.heroPower == e.heroPower) = false := by decide +kernel

/-- 十六套牌里每个职业正好两种卡组 -/
theorem pool16_two_per_class :
    ∀ d ∈ pool16, (pool16.filter (·.heroPower == d.heroPower)).length = 2 := by decide +kernel

/-- 推断对手卡组时用的环境：十六套牌，先验一样。推断只在和对手同一个职业的卡组里做（`Agent.turnBuiltin`），
新牌组的职业和原来的都不一样（`newDecks_new_classes`），所以对手用原来的牌组时，候选和环境只有八套牌时一样，
以前的结果逐字节重现。环境只有八套牌时，对手用新职业就没有候选，`determinizeFrom` 退回对手真正的牌组，
等于知道对手的牌表；现在在同一个职业的两种卡组里推断（`pool16_two_per_class`）。 -/
def fieldPriors : List (Deck × Nat) := pool16.map (·, 1)

/-- 命令行的 `pool=8`（默认，`allDecks`）或 `pool=16`（`pool16`）；返回牌组和去掉这个参数以后的参数 -/
def poolArg (args : List String) : Except String (List Deck × List String) :=
  match args.find? (·.startsWith "pool=") with
  | none => .ok (allDecks, args)
  | some a =>
    let rest := args.filter (· != a)
    match (a.drop 5).toString with
    | "8" => .ok (allDecks, rest)
    | "16" => .ok (pool16, rest)
    | s => .error s!"不认识的牌池：{s}（只有 8 和 16）"

/-- 每套牌自己的权重：`lake exe tune 300 4 9000` 用自我对战调出来的（见 `Tune.lean`，第四轮没有再变，停了）。
起点是默认权重乘 4，下面只写和起点不同的。 -/
def tunedPlans : List (String × Weights) :=
  let base := Weights.scale 4 {}
  [ ("快攻猎人", { base with deathrattle := 12, secret := 15, oppHp := 3 }),
    ("控制法师", { base with oppAtk := 12, deathrattle := 12, secret := 30, oppLife := 2 }),
    ("中速战士", { base with oppAtk := 12, secret := 27, life := 3 }),
    ("圣盾骑士", { base with oppAtk := 12, deathrattle := 10, oppLife := 1, oppLife15 := 2 }) ]

end Hearthstone.Sim
