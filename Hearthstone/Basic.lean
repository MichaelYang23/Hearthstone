/-!
# 基本数据结构

整局游戏被建模成一个**状态机**：

* `State`：某一时刻的完整局面；
* `Action`：当前玩家能做的一个动作（出牌 / 攻击）；
* `State.step`（见 `Rules.lean`）：执行一个动作，得到新局面，非法动作返回 `none`。

`State` 总是从「当前行动方」的视角来写：`me` 是正在行动的玩家，`opp` 是对手。
回合结束时两者交换（`State.endTurn`）。这样所有规则只需要写一遍。
-/

namespace Hearthstone

/-- 场上随从数量上限 -/
def maxBoard : Nat := 7
/-- 手牌上限 -/
def maxHand : Nat := 10
/-- 法力水晶上限 -/
def maxManaCap : Nat := 10

/-- 哪一方：友方（当前行动方）或敌方 -/
inductive Side where
  | friendly
  | enemy
  deriving Repr, DecidableEq

/-- 一个可以被选中的角色：英雄，或者某一方场上第 `idx` 个随从（从 0 开始，从左往右） -/
inductive Target where
  | hero (side : Side)
  | minion (side : Side) (idx : Nat)
  deriving Repr, DecidableEq

/--
卡牌效果：一个很小的领域专用语言（DSL）。

效果是**数据**而不是任意的 Lean 函数。好处是：可以比较、打印、枚举，
而且它的含义由 `Rules.lean` 里唯一的解释函数 `Effect.apply` 给出——
「卡牌文本是什么意思」在这里没有歧义。
-/
inductive Effect where
  /-- 对一个目标（任意角色）造成 `n` 点伤害 -/
  | damage (n : Nat)
  /-- 对所有敌方随从造成 `n` 点伤害 -/
  | damageEnemyMinions (n : Nat)
  /-- 对所有敌人（敌方随从和敌方英雄）造成 `n` 点伤害 -/
  | damageAllEnemies (n : Nat)
  /-- 对敌方英雄造成 `n` 点伤害 -/
  | damageEnemyHero (n : Nat)
  /-- 对所有随从（双方）造成 `n` 点伤害 -/
  | damageAllMinions (n : Nat)
  /-- 使一个随从获得 +`atk`/+`hp` -/
  | buff (atk hp : Nat)
  /-- 抽 `n` 张牌 -/
  | draw (n : Nat)
  deriving Repr, DecidableEq

/-- 随从牌上印的属性 -/
structure MinionSpec where
  atk : Nat
  hp : Nat
  /-- 嘲讽 -/
  taunt : Bool := false
  /-- 冲锋：召唤的回合就能攻击 -/
  charge : Bool := false
  /-- 圣盾：抵挡下一次伤害 -/
  divineShield : Bool := false
  /-- 战吼 -/
  battlecry : Option Effect := none
  /-- 亡语：随从死亡时触发，不指定目标 -/
  deathrattle : Option Effect := none
  deriving Repr, DecidableEq

/--
带随机性的效果。它们只出现在随机法术上，含义由 `Random.lean` 的概率语义给出：
结算的结果不是一个局面，而是局面上的一个概率分布。
-/
inductive RandomEffect where
  /-- 发射 `k` 枚飞弹：每枚对一个随机的敌方角色（敌方英雄或仍然存活的敌方随从）造成 1 点伤害 -/
  | missiles (k : Nat)
  deriving Repr, DecidableEq

inductive CardKind where
  | minion (spec : MinionSpec)
  | spell (effect : Effect)
  /-- 随机法术（不需要目标）。确定性引擎（`Rules.lean`）不打出它，见 `Random.lean`。 -/
  | randomSpell (effect : RandomEffect)
  deriving Repr, DecidableEq

/-- 一张卡牌 -/
structure Card where
  name : String
  cost : Nat
  kind : CardKind
  deriving Repr, DecidableEq

/-- 场上的随从（带有当前状态） -/
structure Minion where
  name : String
  atk : Nat
  /-- 当前生命值；为 0 时在死亡结算中被移除 -/
  hp : Nat
  maxHp : Nat
  taunt : Bool := false
  divineShield : Bool := false
  /-- 本回合不能再攻击（召唤失调，或者本回合已经攻击过） -/
  exhausted : Bool := false
  /-- 亡语 -/
  deathrattle : Option Effect := none
  deriving Repr, DecidableEq

/-- 根据随从牌召唤出一个随从。没有冲锋的随从有召唤失调。 -/
def Minion.ofSpec (name : String) (spec : MinionSpec) : Minion :=
  { name := name, atk := spec.atk, hp := spec.hp, maxHp := spec.hp,
    taunt := spec.taunt, divineShield := spec.divineShield,
    exhausted := !spec.charge, deathrattle := spec.deathrattle }

/-- 一张随从牌在场上的样子，用来摆残局。`ready := false` 表示这回合不能攻击（比如刚打出）。
不是随从牌时得到一个 0/0 的占位随从。 -/
def Card.toMinion (c : Card) (ready : Bool := true) : Minion :=
  match c.kind with
  | .minion spec => { Minion.ofSpec c.name spec with exhausted := !ready }
  | _ => { name := c.name, atk := 0, hp := 0, maxHp := 0 }

structure Hero where
  hp : Nat := 30
  armor : Nat := 0
  deriving Repr, DecidableEq

structure Player where
  hero : Hero := {}
  /-- 本回合剩余法力 -/
  mana : Nat := 0
  maxMana : Nat := 0
  hand : List Card := []
  /-- 牌库，按抽牌顺序排列（相当于固定了一次洗牌结果） -/
  deck : List Card := []
  board : List Minion := []
  /-- 已经受到的疲劳次数 -/
  fatigue : Nat := 0
  deriving Repr, DecidableEq

/-- 局面。`me` 是当前行动的玩家。 -/
structure State where
  me : Player
  opp : Player
  deriving Repr, DecidableEq

/-- 当前玩家在回合内可以做的动作 -/
inductive Action where
  /-- 打出手牌中第 `idx` 张牌（从 0 开始），可选地指定一个目标 -/
  | play (idx : Nat) (target : Option Target)
  /-- 用我方第 `attacker` 个随从攻击 `defender` -/
  | attack (attacker : Nat) (defender : Target)
  deriving Repr, DecidableEq

def State.player (s : State) : Side → Player
  | .friendly => s.me
  | .enemy => s.opp

def State.modifyPlayer (s : State) (side : Side) (f : Player → Player) : State :=
  match side with
  | .friendly => { s with me := f s.me }
  | .enemy => { s with opp := f s.opp }

/-- 交换视角：对手变成当前玩家。用来让敌方随从的亡语「以敌方的视角」结算。 -/
def State.swap (s : State) : State := { me := s.opp, opp := s.me }

def State.oppDead (s : State) : Bool := s.opp.hero.hp == 0
def State.meDead (s : State) : Bool := s.me.hero.hp == 0
def State.gameOver (s : State) : Bool := s.oppDead || s.meDead
/-- 当前玩家获胜：对手英雄死亡，而自己没死（同时死亡算平局） -/
def State.won (s : State) : Bool := s.oppDead && !s.meDead

/-- 修改列表中第 `i` 个元素；越界时列表不变 -/
def updateAt {α : Type} (f : α → α) : List α → Nat → List α
  | [], _ => []
  | x :: xs, 0 => f x :: xs
  | x :: xs, n + 1 => x :: updateAt f xs n

@[simp] theorem updateAt_length {α : Type} (f : α → α) (l : List α) (i : Nat) :
    (updateAt f l i).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [updateAt, ih]

end Hearthstone
