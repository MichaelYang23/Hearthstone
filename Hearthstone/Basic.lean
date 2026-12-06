/-!
# 基本数据结构

整局游戏被建模成一个**状态机**：

* `State`：某一时刻的完整局面；
* `Action`：当前玩家能做的一个动作（出牌 / 随从攻击 / 英雄攻击 / 英雄技能）；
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

/-- 指定目标的效果能选哪一类目标 -/
inductive Scope where
  /-- 一个角色（英雄或随从） -/
  | character
  /-- 一个敌方角色 -/
  | enemyCharacter
  /-- 一个随从 -/
  | minion
  /-- 一个友方随从 -/
  | friendlyMinion
  /-- 一个敌方随从 -/
  | enemyMinion
  deriving Repr, DecidableEq

/-- 不指定目标的效果作用于哪些角色（从效果拥有者的视角）。四个开关可以任意组合。 -/
structure Group where
  myHero : Bool := false
  myMinions : Bool := false
  enemyHero : Bool := false
  enemyMinions : Bool := false
  deriving Repr, DecidableEq

namespace Group
/-- 你的英雄 -/
def myHeroOnly : Group := { myHero := true }
/-- 敌方英雄 -/
def enemyHeroOnly : Group := { enemyHero := true }
/-- 所有敌方随从 -/
def enemyMinionsOnly : Group := { enemyMinions := true }
/-- 所有敌人（敌方英雄和敌方随从） -/
def enemies : Group := { enemyHero := true, enemyMinions := true }
/-- 所有友方角色（你的英雄和你的随从） -/
def friendlies : Group := { myHero := true, myMinions := true }
/-- 所有随从（双方） -/
def allMinions : Group := { myMinions := true, enemyMinions := true }
/-- 所有角色 -/
def everyone : Group := { myHero := true, myMinions := true, enemyHero := true, enemyMinions := true }
/-- 双方英雄 -/
def heroes : Group := { myHero := true, enemyHero := true }
/-- 你的所有随从 -/
def myMinionsOnly : Group := { myMinions := true }
end Group

/-- 对一个角色做的一件事 -/
inductive Hit where
  /-- 造成 `n` 点伤害 -/
  | damage (n : Nat)
  /-- 恢复 `n` 点生命值（不超过生命值上限） -/
  | heal (n : Nat)
  /-- +`atk`/+`hp`（只对随从有效） -/
  | buff (atk hp : Nat)
  /-- 冻结：不能攻击（随从或英雄） -/
  | freeze
  /-- 本回合 +`n` 攻击力（随从或英雄），回合结束时失效 -/
  | tempAtk (n : Nat)
  /-- 本回合免疫（随从或英雄）：不会受到伤害，也不能被敌人攻击或选中 -/
  | immune
  deriving Repr, DecidableEq

/--
召唤出来的随从（衍生物，token）：只有身材和关键词。

衍生物**没有**战吼、亡语、复生和触发器，也没有冲锋和突袭。这是有意的限制：
* 没有亡语和复生，死亡结算才一定会结束（`Theorems.lean` 的 `State.cleanup_noDead`）；
* 不能在召唤的回合攻击，回合内的动作数才有上界（`TurnBound.lean`）。
导入卡牌时，只收录召唤这种衍生物的卡牌（脚本会核对衍生物的真实数据）。
-/
structure Token where
  name : String
  atk : Nat
  hp : Nat
  taunt : Bool := false
  divineShield : Bool := false
  windfury : Bool := false
  lifesteal : Bool := false
  poisonous : Bool := false
  stealth : Bool := false
  elusive : Bool := false
  deriving Repr, DecidableEq

/--
卡牌效果：一个很小的领域专用语言（DSL）。

效果是**数据**而不是任意的 Lean 函数。好处是：可以比较、打印、枚举，
而且它的含义由 `Rules.lean` 里唯一的解释函数 `Effect.apply` 给出——
「卡牌文本是什么意思」在这里没有歧义。

效果由几部分组合而成：选一个目标（`target`）或者一组角色（`all`），对它们依次做几件事（`Hit`）。
例如「造成 3 点伤害，并使其冻结」是 `.target .character [.damage 3, .freeze]`，
「对所有敌方随从造成 2 点伤害」是 `.all .enemyMinionsOnly [.damage 2]`。
-/
inductive Effect where
  /-- 选一个 `scope` 范围内的目标，依次对它做 `hits` -/
  | target (scope : Scope) (hits : List Hit)
  /-- 对 `group` 里的所有角色依次做 `hits`（同时结算，之后才进行死亡结算） -/
  | all (group : Group) (hits : List Hit)
  /-- 抽 `n` 张牌 -/
  | draw (n : Nat)
  /-- 获得 `n` 点护甲 -/
  | gainArmor (n : Nat)
  /-- 召唤 `n` 个衍生物 `token`，放在场上最右边（场上满 7 个就不再召唤）。
  `forOpponent` 为真时召唤到对手的场上。 -/
  | summon (n : Nat) (token : Token) (forOpponent : Bool)
  /-- 先结算 `e₁`，再结算 `e₂`（卡牌描述里的两句话）。打出时选的目标交给需要目标的那一部分。 -/
  | both (e₁ e₂ : Effect)
  deriving Repr, DecidableEq

/-- 触发器监听的事件（「每当……」「在……时」） -/
inductive Event where
  /-- 在你的回合结束时 -/
  | endOfTurn
  /-- 每当这个随从受到伤害 -/
  | selfDamaged
  /-- 每当一个友方随从受到伤害（每个受伤的友方随从触发一次） -/
  | friendlyDamaged
  /-- 每当一个随从受到伤害（双方每个受伤的随从触发一次） -/
  | anyDamaged
  /-- 每当你施放一个法术（在法术结算之前） -/
  | castSpell
  /-- 每当这个随从攻击（在战斗伤害之前） -/
  | attacks
  /-- 在你施放一个法术之后（法术结算之后） -/
  | afterSpell
  /-- 在你打出一张随从牌之后（战吼之后；不包括这个随从自己） -/
  | played
  /-- 在你的英雄攻击之后 -/
  | heroAttacks
  /-- 每当你召唤一个随从（打出、召唤衍生物、复生都算；每个新随从触发一次，不包括自己） -/
  | summoned
  /-- 每当一个随从受到治疗（双方每次治疗触发一次；生命值已满时不算治疗） -/
  | minionHealed
  /-- 每当一个角色受到治疗（随从和英雄） -/
  | characterHealed
  /-- 每当一个友方随从死亡（每个死亡的友方随从触发一次） -/
  | friendlyDies
  /-- 每当一个随从死亡（双方每个死亡的随从触发一次） -/
  | anyDies
  deriving Repr, DecidableEq

/--
触发器的效果。为了保证结算一定会结束，触发器**不对随从造成伤害**：
它只能强化自己、抽牌、获得护甲、对英雄做几件事（伤害、治疗、本回合攻击力……）、召唤衍生物。
所以触发器不会引发新的「受到伤害」事件，也就不会互相触发、无限循环。
治疗、召唤和死亡触发器的效果还必须是「安静的」（`Reaction.quiet`）：不治疗、不召唤。
-/
inductive Reaction where
  /-- 自己获得 +`atk`/+`hp` -/
  | gain (atk hp : Nat)
  /-- 自己本回合获得 +`atk` 攻击力 -/
  | gainTemp (atk : Nat)
  /-- 抽 `n` 张牌 -/
  | draw (n : Nat)
  /-- 获得 `n` 点护甲 -/
  | gainArmor (n : Nat)
  /-- 对你的英雄（`mine` 为真）或敌方英雄依次做几件事（伤害、治疗） -/
  | hero (mine : Bool) (hits : List Hit)
  /-- 召唤 `n` 个衍生物 -/
  | summon (n : Nat) (token : Token)
  deriving Repr, DecidableEq

def Hit.isHeal : Hit → Bool
  | .heal _ => true
  | _ => false

/-- 「安静的」效果：不召唤，也不治疗。治疗、召唤和死亡触发器只结算安静的效果，
这样它们不会引发新的同类事件，结算一定会结束。 -/
def Reaction.quiet : Reaction → Bool
  | .summon _ _ => false
  | .hero _ hits => !hits.any Hit.isHeal
  | _ => true

/-- 一个触发器：发生事件 `event` 时，结算 `reaction` -/
structure Trigger where
  event : Event
  reaction : Reaction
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
  /-- 突袭：召唤的回合就能攻击随从（不能攻击英雄） -/
  rush : Bool := false
  /-- 风怒：每回合可以攻击两次 -/
  windfury : Bool := false
  /-- 吸血：这个随从造成伤害时，为你的英雄恢复等量的生命值 -/
  lifesteal : Bool := false
  /-- 剧毒：这个随从对随从造成伤害时，直接消灭它 -/
  poisonous : Bool := false
  /-- 潜行：在攻击之前，不能被敌人攻击，也不能被敌方的法术和战吼选中 -/
  stealth : Bool := false
  /-- 扰魔：不能被法术选中 -/
  elusive : Bool := false
  /-- 法术伤害 +N：你的法术造成的伤害增加 N -/
  spellDamage : Nat := 0
  /-- 复生：第一次死亡时，以 1 点生命值复活 -/
  reborn : Bool := false
  /-- 战吼 -/
  battlecry : Option Effect := none
  /-- 亡语：随从死亡时触发，不指定目标 -/
  deathrattle : Option Effect := none
  /-- 触发器（「每当……」「在你的回合结束时」） -/
  trigger : Option Trigger := none
  deriving Repr, DecidableEq

/-- 装备着的武器 -/
structure Weapon where
  name : String
  atk : Nat
  /-- 耐久度：英雄每攻击一次减 1，减到 0 时武器被摧毁 -/
  durability : Nat
  /-- 风怒：英雄每回合可以攻击两次 -/
  windfury : Bool := false
  /-- 吸血：英雄用它造成伤害时，为英雄恢复等量的生命值 -/
  lifesteal : Bool := false
  /-- 剧毒：英雄用它对随从造成伤害时，直接消灭那个随从 -/
  poisonous : Bool := false
  /-- 「你的英雄在攻击时具有免疫」 -/
  immuneAttacking : Bool := false
  /-- 亡语：武器被摧毁时触发（耐久度耗尽，或者被新武器替换） -/
  deathrattle : Option Effect := none
  deriving Repr, DecidableEq

/-- 武器牌上印的属性 -/
structure WeaponSpec where
  atk : Nat
  durability : Nat
  windfury : Bool := false
  lifesteal : Bool := false
  poisonous : Bool := false
  immuneAttacking : Bool := false
  /-- 战吼：装备之后结算 -/
  battlecry : Option Effect := none
  deathrattle : Option Effect := none
  deriving Repr, DecidableEq

def Weapon.ofSpec (name : String) (w : WeaponSpec) : Weapon :=
  { name := name, atk := w.atk, durability := w.durability, windfury := w.windfury,
    lifesteal := w.lifesteal, poisonous := w.poisonous, immuneAttacking := w.immuneAttacking,
    deathrattle := w.deathrattle }

/-- 英雄技能：每回合一次，支付 `cost` 点法力。
先装备 `equip`（如果有），再结算 `effect`（如果有；法术伤害不加在英雄技能上）。 -/
structure HeroPower where
  name : String
  cost : Nat := 2
  effect : Option Effect := none
  equip : Option Weapon := none
  deriving Repr, DecidableEq

/--
带随机性的效果。它们只出现在随机法术上，含义由 `Random.lean` 的概率语义给出：
结算的结果不是一个局面，而是局面上的一个概率分布。
-/
inductive RandomEffect where
  /-- 发射 `k` 枚飞弹：每枚对一个随机的敌方角色（敌方英雄或仍然存活的敌方随从）造成 1 点伤害。
  「造成 k 点伤害，随机分配到所有敌人身上」就是这个效果；法术伤害 +N 会多发射 N 枚。 -/
  | missiles (k : Nat)
  deriving Repr, DecidableEq

inductive CardKind where
  | minion (spec : MinionSpec)
  | spell (effect : Effect)
  /-- 随机法术（不需要目标）。确定性引擎（`Rules.lean`）不打出它，见 `Random.lean`。 -/
  | randomSpell (effect : RandomEffect)
  | weapon (spec : WeaponSpec)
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
  charge : Bool := false
  rush : Bool := false
  windfury : Bool := false
  lifesteal : Bool := false
  poisonous : Bool := false
  stealth : Bool := false
  elusive : Bool := false
  spellDamage : Nat := 0
  /-- 被冻结：不能攻击 -/
  frozen : Bool := false
  /-- 召唤失调：这回合刚上场（冲锋和突袭的随从仍然可以攻击） -/
  sick : Bool := false
  /-- 本回合已经攻击的次数 -/
  attacks : Nat := 0
  /-- 本回合临时获得的攻击力（已经算在 `atk` 里），回合结束时从 `atk` 里减掉 -/
  tempAtk : Nat := 0
  /-- 还没有结算触发器的受伤次数（结算「每当受到伤害」的触发器后清零） -/
  damaged : Nat := 0
  /-- 还没有结算触发器的受到治疗的次数 -/
  healed : Nat := 0
  /-- 刚被召唤、还没有结算召唤触发器 -/
  fresh : Bool := false
  /-- 本回合免疫 -/
  immune : Bool := false
  /-- 复生：死亡时以 1 点生命值复活成 `spec` 的样子（不再有复生） -/
  reborn : Option MinionSpec := none
  /-- 亡语 -/
  deathrattle : Option Effect := none
  /-- 触发器 -/
  trigger : Option Trigger := none
  deriving Repr, DecidableEq

/-- 根据随从牌召唤出一个随从（有召唤失调） -/
def Minion.ofSpec (name : String) (spec : MinionSpec) : Minion :=
  { name := name, atk := spec.atk, hp := spec.hp, maxHp := spec.hp,
    taunt := spec.taunt, divineShield := spec.divineShield, charge := spec.charge,
    rush := spec.rush, windfury := spec.windfury, lifesteal := spec.lifesteal,
    poisonous := spec.poisonous, stealth := spec.stealth, elusive := spec.elusive,
    spellDamage := spec.spellDamage, sick := true, fresh := true,
    reborn := if spec.reborn then some { spec with reborn := false } else none,
    deathrattle := spec.deathrattle, trigger := spec.trigger }

/-- 召唤出一个衍生物（有召唤失调） -/
def Minion.ofToken (t : Token) : Minion :=
  { name := t.name, atk := t.atk, hp := t.hp, maxHp := t.hp,
    taunt := t.taunt, divineShield := t.divineShield, windfury := t.windfury,
    lifesteal := t.lifesteal, poisonous := t.poisonous, stealth := t.stealth,
    elusive := t.elusive, sick := true, fresh := true }

/-- 一张随从牌在场上的样子，用来摆残局。`ready := false` 表示这回合刚打出（有召唤失调）。
不是随从牌时得到一个 0/0 的占位随从。 -/
def Card.toMinion (c : Card) (ready : Bool := true) : Minion :=
  match c.kind with
  | .minion spec => { Minion.ofSpec c.name spec with sick := !ready, fresh := false }
  | _ => { name := c.name, atk := 0, hp := 0, maxHp := 0 }

/-- 一张武器牌装备之后的样子，用来摆残局。不是武器牌时得到一把 0/0 的武器。 -/
def Card.toWeapon (c : Card) : Weapon :=
  match c.kind with
  | .weapon spec => Weapon.ofSpec c.name spec
  | _ => { name := c.name, atk := 0, durability := 0 }

structure Hero where
  hp : Nat := 30
  /-- 生命值上限：治疗不会超过它 -/
  maxHp : Nat := 30
  armor : Nat := 0
  /-- 本回合临时获得的攻击力（英雄的攻击力 = 它 + 武器的攻击力） -/
  tempAtk : Nat := 0
  /-- 被冻结：不能攻击 -/
  frozen : Bool := false
  /-- 本回合免疫 -/
  immune : Bool := false
  /-- 还没有结算触发器的受到治疗的次数 -/
  healed : Nat := 0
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
  /-- 装备着的武器 -/
  weapon : Option Weapon := none
  /-- 英雄本回合已经攻击的次数 -/
  heroAttacks : Nat := 0
  heroPower : Option HeroPower := none
  /-- 本回合已经使用过英雄技能 -/
  heroPowerUsed : Bool := false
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
  /-- 用我方英雄攻击 `defender` -/
  | heroAttack (defender : Target)
  /-- 使用英雄技能，可选地指定一个目标 -/
  | heroPower (target : Option Target)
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
