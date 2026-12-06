import Hearthstone.Random
import Hearthstone.RealCards

/-!
# 模拟对局

用规则引擎从头到尾打完整局：洗牌、起手换牌、后手的幸运币、每回合抽牌和疲劳，
双方都由同一个贪心 AI 操作。跑大量对局，统计每两套牌之间的胜率，得到一张对阵表，
交给元博弈（`MetaSim.lean`）。

**这里得到的是统计结论，不是证明**：胜率是有限次对局的频率，有抽样误差；
而且它是「这个 AI 打这几套牌」的胜率，AI 打得不好，结论就跟着偏。
规则引擎本身是证明过性质的那一个，但 AI 的决策和随机数没有任何证明。

开局：双方洗牌，先手摸 3 张、后手摸 4 张，费用大于 3 的牌换掉（`openHand`），后手再拿一张幸运币。
双方合计 60 个回合还没分出胜负算平局（实际上没有出现过）。

AI（`aiStep`，每次做一个动作）：
1. 对手生命值加护甲不超过 20 时，先找 4 步以内的斩杀：只用打敌方英雄、不指定目标、
   或者打敌方嘲讽随从的动作，最多试 3000 个局面（`findLethalAI`）；
2. 否则贪心：试每一个合法动作，算出做完之后的局面分（`score`），选分数最高的；
   不比现在高就结束回合。随机法术抽 6 次结果取平均分，发现选分数最高的那张。
   幸运币单独处理：和「之后最好的一个动作」一起算。随从都放在最右边。

局面分：双方场上随从的身材和关键词、武器、手牌数、奥秘数，以及双方英雄的生命值加护甲。
英雄生命值越低，每一点越值钱（15 以下翻倍，8 以下再翻倍），所以对手残血时 AI 会更倾向打脸，
自己残血时会更倾向解场。
-/

namespace Hearthstone.Sim

open Hearthstone Hearthstone.RealCards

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

/-! ## 局面分 -/

/-- 随从的分。本回合临时的攻击力不算（回合结束就没了）。 -/
def minionScore (m : Minion) : Int :=
  let atk := m.atk - m.tempAtk
  2 * atk + m.hp + (if m.taunt then 2 else 0) + (if m.divineShield then atk else 0)
    + (if m.deathrattle.isSome then 2 else 0) + (if m.reborn.isSome then 2 else 0)
    + (if m.windfury then atk else 0) + (if m.lifesteal then 1 else 0)
    + (if m.poisonous then 3 else 0) + 2 * m.spellDamage
    + (if m.trigger.isSome then 2 else 0) + (if m.aura.isSome then 2 else 0)

/-- 英雄生命值（加护甲）的分：越低每一点越值钱 -/
def lifeScore (hp : Nat) : Int := hp + min hp 15 + 2 * min hp 8

def playerScore (p : Player) : Int :=
  (p.board.map minionScore).sum
    + (match p.weapon with | some w => w.atk * w.durability | none => 0)
    + 2 * (min p.hand.length 10) + 3 * (p.secrets.length + p.dormant.length)
    + lifeScore (p.hero.hp + p.hero.armor)

/-- 当前玩家的局面分 -/
def score (s : State) : Int :=
  if s.won then 100000
  else if s.meDead then -100000
  else playerScore s.me - playerScore s.opp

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

def sampleMissiles : Nat → Rng → State → State × Rng
  | 0, g, s => (s, g)
  | k + 1, g, s =>
    let ts := s.randomEnemyTargets
    let (i, g) := g.below ts.length
    match ts[i]? with
    | some t => sampleMissiles k g (s.dealDamage t 1)
    | none => (s, g)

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
def randomScore (g : Rng) (s : State) (a : Action) : Option Rat :=
  let rec go : Nat → Rng → Rat → Option Rat
    | 0, _, acc => some (acc / 6)
    | k + 1, g, acc =>
      match samplePlayRandom g s a with
      | some (x, g) => go k g (acc + score x)
      | none => none
  go 6 g 0

/-- 做动作 `a` 之后的（期望）局面分；发现选分数最高的那张 -/
def actionScore (g : Rng) (s : State) (a : Action) : Option Rat :=
  match s.step a with
  | some s' => some (score s')
  | none =>
    match randomScore g s a with
    | some v => some v
    | none => (s.playDiscover a).map fun d =>
        Dist.expect d fun opts => ((opts.map fun x => (score x : Rat)).foldr max (-1000000))

def isCoin (c : Card) : Bool := c.name == "幸运币"

/-- 最好的动作和它的期望分 -/
def bestScored (g : Rng) (s : State) : Option (Action × Rat) :=
  (aiActions s).foldl (fun best a =>
    match actionScore g s a with
    | some v =>
      -- 幸运币：和之后最好的一个动作一起算
      let v := match a with
        | .play i _ _ _ =>
          if (s.me.hand[i]?.map isCoin).getD false then
            match s.step a with
            | some s' => match (aiActions s').filterMap (actionScore g s') with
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

/-- AI 做一个动作：返回动作和之后的局面；`none` 表示结束回合 -/
def aiStep (g : Rng) (s : State) : Option (Action × State × Rng) :=
  if s.gameOver then none
  else
    match findLethalAI s with
    | some (a :: _) => (s.step a).map fun s' => (a, s', g)
    | _ =>
      match bestScored g s with
      | some (a, v) =>
        if v ≤ (score s : Rat) then none
        else
          match s.step a with
          | some s' => some (a, s', g)
          | none =>
            match samplePlayRandom g s a with
            | some (s', g) => some (a, s', g)
            | none =>
              match s.playDiscover a with
              | some d =>
                let (o, g) := sample g d
                match o with
                | some opts =>
                  -- 发现：选分数最高的那个结果
                  let pick := opts.foldl (fun b x => match b with
                    | some y => if score x > score y then some x else b
                    | none => some x) none
                  pick.map fun s' => (a, s', g)
                | none => none
              | none => none
      | none => none

/-- 当前玩家打完这一回合（最多 `fuel` 个动作），同时记下做了哪些动作 -/
def playTurn : Nat → Rng → State → State × Rng × List Action
  | 0, g, s => (s, g, [])
  | fuel + 1, g, s =>
    match aiStep g s with
    | some (a, s', g') =>
      let (s'', g'', as) := playTurn fuel g' s'
      (s'', g'', a :: as)
    | none => (s, g, [])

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

/-- 打一局，最多 `turns` 个回合（双方合计），超过算平局 -/
def game (g : Rng) (a b : Deck) (turns : Nat := 60) : Result × Rng :=
  let (s, g) := setup g a b
  let rec loop : Nat → Rng → State → Bool → Result × Rng
    | 0, g, _, _ => (.draw, g)
    | t + 1, g, s, first =>
      match resultOf s first with
      | some r => (r, g)
      | none =>
        let (s, g, _) := playTurn 60 g s
        match resultOf s first with
        | some r => (r, g)
        | none =>
          let s := s.endTurn
          loop t g s (!first)
  loop turns g s true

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

/-- 打完一回合，记下每个动作 -/
def traceTurn : Nat → Rng → State → List String → State × Rng × List String
  | 0, g, s, log => (s, g, log)
  | fuel + 1, g, s, log =>
    match aiStep g s with
    | some (a, s', g') => traceTurn fuel g' s' (log ++ ["  " ++ describe s a])
    | none => (s, g, log)

/-- 打一局并记下过程 -/
def gameTrace (g : Rng) (a b : Deck) (turns : Nat := 60) : List String :=
  let (s, g) := setup g a b
  let rec loop : Nat → Nat → Rng → State → Bool → List String → List String
    | 0, _, _, _, _, log => log ++ ["回合数用完，平局"]
    | t + 1, k, g, s, first, log =>
      let (me, opp) := if first then (a.name, b.name) else (b.name, a.name)
      let log := log ++ [s!"第 {k} 回合（{me}，{s.me.avail} 费）"]
      let (s, g, log) := traceTurn 60 g s log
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

/-- 两套牌各先手 `n` 局：`(a 赢, b 赢, 平局)` -/
def matchup (seed : UInt64) (a b : Deck) (n : Nat) : Nat × Nat × Nat := Id.run do
  let mut g : Rng := ⟨seed⟩
  let mut wa := 0
  let mut wb := 0
  let mut dr := 0
  for _ in [0:n] do
    let (r, g') := game g a b
    g := g'
    match r with
    | .firstWins => wa := wa + 1
    | .secondWins => wb := wb + 1
    | .draw => dr := dr + 1
    let (r, g') := game g b a
    g := g'
    match r with
    | .firstWins => wb := wb + 1
    | .secondWins => wa := wa + 1
    | .draw => dr := dr + 1
  return (wa, wb, dr)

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

end Hearthstone.Sim
