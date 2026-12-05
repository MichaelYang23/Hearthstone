import Hearthstone.Basic

/-!
# 规则（操作语义）

这个文件给出「一个动作做了什么」的唯一定义：`State.step`。

目前实现的规则：
* 出牌：扣法力、离开手牌；法术直接结算，随从放到场上最右边，然后结算战吼；
* 目标：需要目标的效果必须指定合法目标；战吼在没有合法目标时可以不指定目标直接打出；
* 攻击：召唤失调（冲锋除外）、每回合一次、攻击力为 0 不能攻击、嘲讽、双方同时互相造成伤害；
* 伤害：圣盾抵挡一次伤害；英雄的护甲先于生命值扣除；
* 死亡结算：每个动作结束后，同时移除所有生命值为 0 的随从，再依次结算它们的亡语；
  亡语可能杀死更多随从，于是重复这个过程，直到没有随从死亡（`Theorems.lean` 证明了它一定会结束）；
* 抽牌：手牌满了爆牌，牌库空了受到递增的疲劳伤害；
* 回合切换：法力上限 +1（最多 10）、回满法力、随从解除疲劳、抽一张牌。

刻意省略的（后续可以逐步加入）：亡语以外的触发器、光环、奥秘、武器、英雄技能、
风怒、冻结、法术伤害、随从站位选择。

随机法术不在这里结算：`canPlay` 对它总是返回 `false`，所以确定性引擎只考虑
「不靠运气」的打法。随机法术的概率语义见 `Random.lean`。

同时死亡的随从，亡语的结算顺序是：先当前玩家的随从（从左到右），再对手的随从（从左到右）。
（真实游戏里按随从的打出顺序结算；这里没有记录打出顺序。）
-/

namespace Hearthstone

/-! ## 伤害与增益 -/

/-- 随从受到 `n` 点伤害：0 点伤害无事发生；有圣盾则只移除圣盾 -/
def Minion.takeDamage (m : Minion) (n : Nat) : Minion :=
  if n = 0 then m
  else if m.divineShield then { m with divineShield := false }
  else { m with hp := m.hp - n }

/-- 英雄受到 `n` 点伤害：先扣护甲，再扣生命值 -/
def Hero.takeDamage (h : Hero) (n : Nat) : Hero :=
  { armor := h.armor - n, hp := h.hp - (n - h.armor) }

def Minion.buff (m : Minion) (a h : Nat) : Minion :=
  { m with atk := m.atk + a, hp := m.hp + h, maxHp := m.maxHp + h }

/-! ## 抽牌 -/

def Player.drawOne (p : Player) : Player :=
  match p.deck with
  | [] => { p with fatigue := p.fatigue + 1, hero := p.hero.takeDamage (p.fatigue + 1) }
  | c :: rest =>
    if p.hand.length < maxHand then { p with deck := rest, hand := p.hand ++ [c] }
    else { p with deck := rest }

def Player.drawN (p : Player) : Nat → Player
  | 0 => p
  | n + 1 => p.drawOne.drawN n

/-! ## 目标 -/

/-- 局面中存在的所有角色 -/
def State.allTargets (s : State) : List Target :=
  [Target.hero .friendly, Target.hero .enemy]
    ++ (List.range s.me.board.length).map (Target.minion .friendly)
    ++ (List.range s.opp.board.length).map (Target.minion .enemy)

/-- 目标是否存在于局面中 -/
def Target.valid (t : Target) (s : State) : Bool :=
  match t with
  | .hero _ => true
  | .minion side i => decide (i < (s.player side).board.length)

def Effect.needsTarget : Effect → Bool
  | .damage _ => true
  | .buff _ _ => true
  | _ => false

/-- 该效果能否选择这个目标 -/
def Effect.accepts : Effect → Target → Bool
  | .damage _, _ => true
  | .buff _ _, .minion _ _ => true
  | _, _ => false

def Effect.validTargets (e : Effect) (s : State) : List Target :=
  if e.needsTarget then s.allTargets.filter e.accepts else []

/-- 出牌时的目标选择是否合法。`isBattlecry` 为真时，若没有合法目标，可以不指定目标。 -/
def Effect.targetOk (e : Effect) (isBattlecry : Bool) (s : State) : Option Target → Bool
  | none => !e.needsTarget || (isBattlecry && (e.validTargets s).isEmpty)
  | some t => decide (t ∈ e.validTargets s)

/-! ## 效果的含义 -/

def State.dealDamage (s : State) (t : Target) (n : Nat) : State :=
  match t with
  | .hero side => s.modifyPlayer side fun p => { p with hero := p.hero.takeDamage n }
  | .minion side i => s.modifyPlayer side fun p =>
      { p with board := updateAt (fun m : Minion => m.takeDamage n) p.board i }

def State.damageEnemyMinions (s : State) (n : Nat) : State :=
  { s with opp := { s.opp with board := s.opp.board.map (fun m : Minion => m.takeDamage n) } }

def State.damageEnemyHero (s : State) (n : Nat) : State :=
  { s with opp := { s.opp with hero := s.opp.hero.takeDamage n } }

def State.damageAllMinions (s : State) (n : Nat) : State :=
  { me := { s.me with board := s.me.board.map (fun m : Minion => m.takeDamage n) },
    opp := { s.opp with board := s.opp.board.map (fun m : Minion => m.takeDamage n) } }

def State.buffMinion (s : State) (t : Target) (a h : Nat) : State :=
  match t with
  | .hero _ => s
  | .minion side i => s.modifyPlayer side fun p =>
      { p with board := updateAt (fun m : Minion => m.buff a h) p.board i }

/-- 效果 DSL 的解释函数：一个效果、一个（可选）目标，把局面变成新局面 -/
def Effect.apply (e : Effect) (t : Option Target) (s : State) : State :=
  match e with
  | .damage n =>
    (match t with
     | some tgt => s.dealDamage tgt n
     | none => s)
  | .damageEnemyMinions n => s.damageEnemyMinions n
  | .damageAllEnemies n => (s.damageEnemyMinions n).damageEnemyHero n
  | .damageEnemyHero n => s.damageEnemyHero n
  | .damageAllMinions n => s.damageAllMinions n
  | .buff a h =>
    (match t with
     | some tgt => s.buffMinion tgt a h
     | none => s)
  | .draw n => { s with me := s.me.drawN n }

/-- 以某一方的视角结算一个不指定目标的效果（亡语）。
敌方的亡语先交换视角，结算后再换回来：比如敌方亡语「对所有敌方随从造成伤害」打的是我方随从。 -/
def Effect.applyAs (side : Side) (e : Effect) (s : State) : State :=
  match side with
  | .friendly => e.apply none s
  | .enemy => (e.apply none s.swap).swap

/-! ## 死亡结算 -/

def Minion.isDead (m : Minion) : Bool := m.hp == 0

def Player.removeDead (p : Player) : Player :=
  { p with board := p.board.filter (fun m => decide (0 < m.hp)) }

/-- 场上是否有生命值为 0 的随从 -/
def State.hasDead (s : State) : Bool :=
  s.me.board.any Minion.isDead || s.opp.board.any Minion.isDead

/-- 双方场上的随从总数 -/
def State.minionCount (s : State) : Nat := s.me.board.length + s.opp.board.length

/-- 结算一个死亡随从的亡语（`side` 是它原来所属的一方） -/
def State.fireDeathrattle (s : State) (side : Side) (m : Minion) : State :=
  match m.deathrattle with
  | some e => e.applyAs side s
  | none => s

/-- 依次结算一组死亡随从的亡语 -/
def State.fireAll (s : State) (side : Side) : List Minion → State
  | [] => s
  | m :: ms => (s.fireDeathrattle side m).fireAll side ms

/-- 一轮死亡结算：同时移除所有死亡随从，然后先结算我方、再结算敌方的亡语 -/
def State.deathRound (s : State) : State :=
  ((({ me := s.me.removeDead, opp := s.opp.removeDead } : State).fireAll .friendly
      (s.me.board.filter Minion.isDead)).fireAll .enemy
      (s.opp.board.filter Minion.isDead))

/-- 反复进行死亡结算，直到没有随从死亡；`fuel` 是最多进行的轮数 -/
def State.resolveDeaths : Nat → State → State
  | 0, s => s
  | n + 1, s => if s.hasDead then s.deathRound.resolveDeaths n else s

/-- 完整的死亡结算。亡语不会召唤随从，所以每一轮至少少一个随从，
轮数不会超过随从总数（`Theorems.lean` 的 `State.cleanup_noDead`）。 -/
def State.cleanup (s : State) : State := s.resolveDeaths s.minionCount

/-! ## 出牌 -/

/-- 支付费用，并把第 `idx` 张牌移出手牌 -/
def State.spend (s : State) (idx : Nat) (c : Card) : State :=
  { s with me := { s.me with mana := s.me.mana - c.cost, hand := s.me.hand.eraseIdx idx } }

/-- 把随从放到我方场上最右边 -/
def State.summon (s : State) (m : Minion) : State :=
  { s with me := { s.me with board := s.me.board ++ [m] } }

/-- 这张牌能否以目标 `t` 打出：法力够、目标合法、随从有空位。
随机法术在确定性引擎里不能打出（见 `Random.lean`）。 -/
def State.canPlay (s : State) (c : Card) (t : Option Target) : Bool :=
  decide (c.cost ≤ s.me.mana) &&
    (match c.kind with
     | .spell e => e.targetOk false s t
     | .minion spec =>
       decide (s.me.board.length < maxBoard) &&
         (match spec.battlecry with
          | none => t.isNone
          | some e => e.targetOk true s t)
     | .randomSpell _ => false)

/-- 打出一张牌的效果（不检查合法性）：法术直接结算；随从放到场上，再结算战吼 -/
def State.resolveCard (s : State) (c : Card) (t : Option Target) : State :=
  match c.kind with
  | .spell e => e.apply t s
  | .minion spec =>
    (match spec.battlecry with
     | none => s.summon (Minion.ofSpec c.name spec)
     | some e => e.apply t (s.summon (Minion.ofSpec c.name spec)))
  | .randomSpell _ => s

/-- 打出手牌中第 `idx` 张牌（尚未进行死亡结算）。
合法性按出牌前的局面判断，然后支付费用、结算效果。 -/
def State.play (s : State) (idx : Nat) (t : Option Target) : Option State :=
  match s.me.hand[idx]? with
  | none => none
  | some c => if s.canPlay c t then some ((s.spend idx c).resolveCard c t) else none

/-! ## 攻击 -/

def Player.hasTaunt (p : Player) : Bool := p.board.any (fun m => m.taunt)

/-- 我方第 `i` 个随从本回合不能再攻击 -/
def State.exhaust (s : State) (i : Nat) : State :=
  { s with me := { s.me with
      board := updateAt (fun m : Minion => { m with exhausted := true }) s.me.board i } }

/-- 我方第 `ai` 个随从攻击 `d`（尚未进行死亡结算） -/
def State.attack (s : State) (ai : Nat) (d : Target) : Option State :=
  match s.me.board[ai]? with
  | none => none
  | some m =>
    if m.exhausted || m.atk == 0 then none
    else
      (match d with
       | .hero .enemy =>
         if s.opp.hasTaunt then none
         else some ((s.exhaust ai).dealDamage (.hero .enemy) m.atk)
       | .minion .enemy j =>
         (match s.opp.board[j]? with
          | none => none
          | some e =>
            if s.opp.hasTaunt && !e.taunt then none
            else some (((s.exhaust ai).dealDamage (.minion .enemy j) m.atk).dealDamage
                        (.minion .friendly ai) e.atk))
       | _ => none)

/-! ## 一步与多步 -/

/-- 动作是否「形式良好」：引用的手牌、随从、目标都真实存在 -/
def State.wellFormed (s : State) : Action → Bool
  | .play i t => decide (i < s.me.hand.length) &&
      (match t with
       | none => true
       | some t => t.valid s)
  | .attack i d => decide (i < s.me.board.length) && d.valid s

def State.stepCore (s : State) : Action → Option State
  | .play i t => s.play i t
  | .attack i d => s.attack i d

/-- 执行一个动作：游戏已结束或动作不合法时返回 `none`；否则结算并进行死亡结算 -/
def State.step (s : State) (a : Action) : Option State :=
  if s.gameOver || !s.wellFormed a then none
  else (s.stepCore a).map State.cleanup

/-- 依次执行一串动作；任何一步不合法则整体为 `none` -/
def State.run (s : State) : List Action → Option State
  | [] => some s
  | a :: as =>
    match s.step a with
    | some s' => s'.run as
    | none => none

/-- 这串动作合法，并且执行完之后当前玩家获胜（即：这是一个斩杀） -/
def State.isLethal (s : State) (as : List Action) : Bool :=
  match s.run as with
  | some s' => s'.won
  | none => false

/-! ## 回合切换 -/

def Player.startTurn (p : Player) : Player :=
  ({ p with
      maxMana := min (p.maxMana + 1) maxManaCap,
      mana := min (p.maxMana + 1) maxManaCap,
      board := p.board.map (fun m : Minion => { m with exhausted := false }) }).drawOne

/-- 结束回合：交换双方，新的当前玩家开始回合 -/
def State.endTurn (s : State) : State :=
  { me := s.opp.startTurn, opp := s.me }

end Hearthstone
