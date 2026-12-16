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

/-- 随从的种族（类型）。一个随从可以有两个种族；`all`（「全部」）算作每一个种族。
沉默不移除种族。 -/
inductive Tribe where
  | beast | demon | draenei | dragon | elemental | mech | murloc | naga | pirate | quilboar | totem | undead
  | all
  deriving Repr, DecidableEq

/-- 有这些种族的随从算不算种族 `t`：种族里有 `t` 或者「全部」 -/
def Tribe.within (t : Tribe) (l : List Tribe) : Bool := l.contains t || l.contains .all

/-- 选目标时附加的条件（只对随从成立；英雄不满足任何条件）。攻击力算上光环。 -/
inductive Cond where
  /-- 受伤的（生命值低于上限） -/
  | damaged
  /-- 没受伤的 -/
  | undamaged
  /-- 攻击力不超过 `n` -/
  | atkAtMost (n : Nat)
  /-- 攻击力至少为 `n` -/
  | atkAtLeast (n : Nat)
  /-- 是某个种族 -/
  | tribe (t : Tribe)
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
  /-- `base` 里满足条件 `c` 的随从，例如「一个攻击力小于或等于 3 的随从」「一个友方野兽」 -/
  | such (base : Scope) (c : Cond)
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
  /-- 沉默（只对随从有效）：移除随从的所有关键词、亡语、复生、触发器、光环、法术伤害、冻结
  和所有增益（包括本回合的临时攻击力和免疫），身材回到牌面数值。受到的伤害不会移除：
  生命值上限降低时，当前生命值只在超过新的上限时才降低。 -/
  | silence
  /-- 消灭（只对随从有效）：生命值直接变成 0。这不是伤害：圣盾和免疫挡不住，不触发受伤触发器；
  随从在死亡结算中被移除，亡语和复生照常。 -/
  | destroy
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
  tribes : List Tribe := []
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
  /-- 获得 `n` 个临时的法力水晶（「在本回合中获得 N 个法力水晶」，比如幸运币）：
  只在本回合有效，付费时先用它，可以超过 10 个 -/
  | gainMana (n : Nat)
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
  /-- 对一组角色依次做几件事，比如「在你施放一个法术后，对所有随从造成 1 点伤害」。
  它会对随从造成伤害，所以只用于动作类事件（回合结束、施放法术、攻击、打出随从）：
  计数类事件（受伤、治疗、召唤、死亡）不结算它（`Reaction.counted`），否则可能无限循环。 -/
  | area (g : Group) (hits : List Hit)
  deriving Repr, DecidableEq

def Hit.isHeal : Hit → Bool
  | .heal _ => true
  | _ => false

/-- 「安静的」效果：不召唤，也不治疗。治疗、召唤和死亡触发器只结算安静的效果，
这样它们不会引发新的同类事件，结算一定会结束。 -/
def Reaction.quiet : Reaction → Bool
  | .summon _ _ => false
  | .hero _ hits => !hits.any Hit.isHeal
  | .area _ _ => false
  | _ => true

/-- 计数类事件（受伤、治疗、召唤、死亡）结算不结算这个效果：对一组角色做事的效果不结算 -/
def Reaction.counted : Reaction → Bool
  | .area _ _ => false
  | _ => true

/-- 一个触发器：发生事件 `event` 时，结算 `reaction` -/
structure Trigger where
  event : Event
  reaction : Reaction
  deriving Repr, DecidableEq

/--
光环：随从在场上时持续生效，离场就失效。光环不改动随从本身的数据，
而是在需要时现算（`Rules.lean` 的 `Player.boosted`、`Player.costOf`），所以随从死亡、
位置变化之后光环自动更新。目前只实现了改变攻击力和法术费用的光环。
-/
inductive Aura where
  /-- 相邻的随从 +`n` 攻击力 -/
  | adjacentAtk (n : Nat)
  /-- 你的其他随从 +`n` 攻击力 -/
  | othersAtk (n : Nat)
  /-- 你的法术的法力值消耗减少 `n` 点；`atLeastOne` 为真时，不会因此少于 1 点 -/
  | spellCost (n : Nat) (atLeastOne : Bool)
  /-- 你的其他 `t` 种族的随从 +`n` 攻击力 -/
  | tribeAtk (t : Tribe) (n : Nat)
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
  /-- 光环 -/
  aura : Option Aura := none
  /-- 牌面上印的攻击力（沉默后回到它）。连击、抉择的某一种「获得 +X/+Y」时，`atk` 比它大。 -/
  printedAtk : Nat := atk
  /-- 牌面上印的生命值（沉默后生命值上限回到它） -/
  printedHp : Nat := hp
  /-- 种族 -/
  tribes : List Tribe := []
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
  /-- 战吼：先结算战吼，再装备（原来的武器这时才被摧毁） -/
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

/-- 奥秘的触发条件，从奥秘拥有者的视角来说。奥秘只在对手的回合触发。 -/
inductive SecretTrigger where
  /-- 当你的对手施放一个法术时（法术结算之前） -/
  | spellCast
  /-- 在你的对手施放一个法术之后 -/
  | afterSpell
  /-- 在你的对手打出一张随从牌之后（战吼之后） -/
  | minionPlayed
  /-- 当一个敌人攻击时（随从或英雄，攻击任何目标） -/
  | attacked
  /-- 当你的英雄受到攻击时 -/
  | heroAttacked
  /-- 当一个随从攻击你的英雄时 -/
  | minionAttacksHero
  /-- 当你的一个随从受到攻击时 -/
  | minionAttacked
  /-- 当你的英雄受到致命伤害时 -/
  | fatalDamage
  /-- 在你的对手在一回合中打出第三张牌之后 -/
  | thirdCard
  deriving Repr, DecidableEq

/-- 奥秘触发后做什么。「它」指触发奥秘的那个随从（攻击者、刚打出的随从）。 -/
inductive SecretAction where
  /-- 反制这个法术：法术没有任何效果（法力和这张牌照样消耗） -/
  | counter
  /-- 阻止这次伤害，你的英雄本回合免疫 -/
  | preventFatal
  /-- 消灭它 -/
  | destroyIt
  /-- 对它造成 `n` 点伤害 -/
  | damageIt (n : Nat)
  /-- 召唤一个衍生物 `token`，作为这次攻击的新目标 -/
  | redirect (token : Token)
  /-- 结算一个不指定目标的效果（以奥秘拥有者的视角） -/
  | effect (e : Effect)
  deriving Repr, DecidableEq

/-- 奥秘：打出后暗中生效，在对手的回合满足条件时触发一次，然后消失 -/
structure Secret where
  name : String
  trigger : SecretTrigger
  action : SecretAction
  deriving Repr, DecidableEq

inductive CardKind where
  | minion (spec : MinionSpec)
  | spell (effect : Effect)
  /-- 随机法术（不需要目标）。确定性引擎（`Rules.lean`）不打出它，见 `Random.lean`。 -/
  | randomSpell (effect : RandomEffect)
  | weapon (spec : WeaponSpec)
  /-- 奥秘（一种法术） -/
  | secret (secret : Secret)
  /-- 连击：这回合之前已经打出过牌时，按 `combo` 打出，否则按 `base` 打出 -/
  | combo (base combo : CardKind)
  /-- 抉择：打出时选择按 `first` 还是按 `second` 打出 -/
  | choose (first second : CardKind)
  deriving Repr, DecidableEq

/-- 实际按哪一种打出：连击看这回合之前是否打出过牌（`combo`），抉择看玩家的选择（`choice`）。
只展开一层：连击和抉择不能嵌套（嵌套的牌打不出来）。 -/
def CardKind.select (combo choice : Bool) : CardKind → CardKind
  | .combo b c => if combo then c else b
  | .choose a b => if choice then b else a
  | k => k

/-- 是不是抉择牌（只有抉择牌可以选第二种） -/
def CardKind.isChoose : CardKind → Bool
  | .choose _ _ => true
  | _ => false

/-- 是不是法术（法术减费光环对它生效） -/
def CardKind.isSpell : CardKind → Bool
  | .spell _ | .randomSpell _ | .secret _ => true
  | .combo b _ => b.isSpell
  | .choose a _ => a.isSpell
  | _ => false

/-- 发现的牌从哪里来 -/
inductive DiscoverSource where
  /-- 卡池（`Player.pool`）：真实游戏里是你的职业牌和中立牌，太多了没法精确计算，所以由残局给出 -/
  | pool
  /-- 你的牌库：选中的那张牌从牌库里抽出来（「从你的牌库中发现一张牌」） -/
  | deck
  /-- 你的牌库里的牌的复制：牌库不变（「发现一张你牌库中的牌的复制」） -/
  | deckCopy
  deriving Repr, DecidableEq

/-- 发现哪一类牌 -/
inductive CardFilter where
  /-- 任何牌 -/
  | any
  /-- 法术牌 -/
  | spell
  /-- 随从牌 -/
  | minion
  /-- 武器牌 -/
  | weapon
  /-- 法力值消耗为 `n` 的牌 -/
  | cost (n : Nat)
  /-- 有嘲讽的随从牌 -/
  | tauntMinion
  /-- 某个种族的随从牌 -/
  | tribe (t : Tribe)
  deriving Repr, DecidableEq

/-- 发现：从 `source` 里符合 `filter` 的牌中随机给出三张不同的牌，玩家选一张放进手牌
（见 `Random.lean` 的 `State.discover`） -/
structure Discover where
  source : DiscoverSource
  filter : CardFilter
  deriving Repr, DecidableEq

/-- 一张卡牌 -/
structure Card where
  name : String
  cost : Nat
  kind : CardKind
  /-- 过载：打出后（法术没被反制时），下个回合有这么多个法力水晶被锁住 -/
  overload : Nat := 0
  /-- 打出后（法术没被反制时）进行一次发现。确定性引擎不打出这种牌，见 `Random.lean`。 -/
  discover : Option Discover := none
  deriving Repr, DecidableEq

/-- 是不是随从牌（连击、抉择牌看第一种） -/
def CardKind.isMinion : CardKind → Bool
  | .minion _ => true
  | .combo b _ => b.isMinion
  | .choose a _ => a.isMinion
  | _ => false

/-- 是不是武器牌 -/
def CardKind.isWeapon : CardKind → Bool
  | .weapon _ => true
  | .combo b _ => b.isWeapon
  | .choose a _ => a.isWeapon
  | _ => false

/-- 按这一种打出时，是不是把一个随从放到场上（`CardKind.select` 之后用） -/
def CardKind.placesMinion : CardKind → Bool
  | .minion _ => true
  | _ => false

/-- 是不是有嘲讽的随从牌 -/
def CardKind.isTauntMinion : CardKind → Bool
  | .minion spec => spec.taunt
  | .combo b _ => b.isTauntMinion
  | .choose a _ => a.isTauntMinion
  | _ => false

/-- 随从牌的种族（连击、抉择牌看第一种；不是随从牌时没有种族） -/
def CardKind.tribes : CardKind → List Tribe
  | .minion spec => spec.tribes
  | .combo b _ => b.tribes
  | .choose a _ => a.tribes
  | _ => []

/-- 一张牌符不符合发现的条件 -/
def CardFilter.ok : CardFilter → Card → Bool
  | .any, _ => true
  | .spell, c => c.kind.isSpell
  | .minion, c => c.kind.isMinion
  | .weapon, c => c.kind.isWeapon
  | .cost n, c => c.cost == n
  | .tauntMinion, c => c.kind.isTauntMinion
  | .tribe t, c => c.kind.isMinion && t.within c.kind.tribes

/-- 一张牌在预算（`TurnBound.lean`）里算几张：会发现的牌打出后还会多出一张牌，算 2 张 -/
def Card.weight (c : Card) : Nat := if c.discover.isSome then 2 else 1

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
  /-- 光环 -/
  aura : Option Aura := none
  /-- 牌面攻击力：沉默后攻击力回到它 -/
  baseAtk : Nat := atk
  /-- 牌面生命值：沉默后生命值上限回到它 -/
  baseHp : Nat := maxHp
  /-- 种族（沉默不移除） -/
  tribes : List Tribe := []
  deriving Repr, DecidableEq

/-- 根据随从牌召唤出一个随从（有召唤失调） -/
def Minion.ofSpec (name : String) (spec : MinionSpec) : Minion :=
  { name := name, atk := spec.atk, hp := spec.hp, maxHp := spec.hp,
    taunt := spec.taunt, divineShield := spec.divineShield, charge := spec.charge,
    rush := spec.rush, windfury := spec.windfury, lifesteal := spec.lifesteal,
    poisonous := spec.poisonous, stealth := spec.stealth, elusive := spec.elusive,
    spellDamage := spec.spellDamage, sick := true, fresh := true,
    reborn := if spec.reborn then some { spec with reborn := false } else none,
    deathrattle := spec.deathrattle, trigger := spec.trigger, aura := spec.aura,
    baseAtk := spec.printedAtk, baseHp := spec.printedHp, tribes := spec.tribes }

/-- 召唤出一个衍生物（有召唤失调） -/
def Minion.ofToken (t : Token) : Minion :=
  { name := t.name, atk := t.atk, hp := t.hp, maxHp := t.hp,
    taunt := t.taunt, divineShield := t.divineShield, windfury := t.windfury,
    lifesteal := t.lifesteal, poisonous := t.poisonous, stealth := t.stealth,
    elusive := t.elusive, sick := true, fresh := true, tribes := t.tribes }

/-- 一张随从牌在场上的样子，用来摆残局。`ready := false` 表示这回合刚打出（有召唤失调）。
连击、抉择牌取 `combo`、`choice` 选中的那一种。不是随从牌时得到一个 0/0 的占位随从。 -/
def Card.toMinion (c : Card) (ready : Bool := true) (combo choice : Bool := false) : Minion :=
  match c.kind.select combo choice with
  | .minion spec => { Minion.ofSpec c.name spec with sick := !ready, fresh := false }
  | _ => { name := c.name, atk := 0, hp := 0, maxHp := 0 }

/-- 一张武器牌装备之后的样子，用来摆残局。不是武器牌时得到一把 0/0 的武器。 -/
def Card.toWeapon (c : Card) (combo choice : Bool := false) : Weapon :=
  match c.kind.select combo choice with
  | .weapon spec => Weapon.ofSpec c.name spec
  | _ => { name := c.name, atk := 0, durability := 0 }

/-- 一张奥秘牌上的奥秘，用来摆残局（对手生效中的奥秘）。不是奥秘牌时得到一个永远不会触发的占位奥秘。 -/
def Card.toSecret (c : Card) : Secret :=
  match c.kind with
  | .secret x => x
  | _ => { name := c.name, trigger := .fatalDamage, action := .counter }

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
  /-- 本回合剩余法力（不算临时的法力水晶） -/
  mana : Nat := 0
  /-- 本回合剩余的临时法力水晶（幸运币等）：付费时先用它，回合结束时清零 -/
  bonus : Nat := 0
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
  /-- 本回合已经打出的牌数（连击、「打出三张牌」的奥秘用） -/
  cardsPlayed : Nat := 0
  /-- 生效中的奥秘（按打出的顺序）：会在这一方的对手的回合触发 -/
  secrets : List Secret := []
  /-- 还不能触发的奥秘：当前玩家的奥秘在自己的回合不触发，回合结束时才生效（`Rules.lean` 的 `State.endTurn`） -/
  dormant : List Secret := []
  /-- 待过载：下个回合开始时要锁住的法力水晶数 -/
  overload : Nat := 0
  /-- 本回合被过载锁住的法力水晶数（已经从 `mana` 里扣掉了） -/
  locked : Nat := 0
  /-- 发现的卡池（`DiscoverSource.pool`） -/
  pool : List Card := []
  /-- 对手对这一方的奥秘知道多少（第 15 条，`SecretBelief.lean`）：`some ws` 时，这一方生效中的奥秘（按顺序）
  只可能是 `ws` 里的某一组；`none` 是没有记。规则不读也不改它，只有对手的 AI（名字前加 `xh-`）按看到的经过更新它。
  它不算进局面的哈希（`ExactLethal.lean`），所以不记的时候和以前完全一样。 -/
  secretBelief : Option (List (List Secret)) := none
  deriving Repr, DecidableEq

/-- 局面。`me` 是当前行动的玩家。 -/
structure State where
  me : Player
  opp : Player
  deriving Repr, DecidableEq

/-- 当前玩家在回合内可以做的动作 -/
inductive Action where
  /-- 打出手牌中第 `idx` 张牌（从 0 开始），可选地指定一个目标。
  抉择牌 `choice` 为真时选第二种，否则选第一种；其他牌 `choice` 必须为假。
  `slot` 是随从放在哪里：`some k` 放在我方第 `k` 个随从的左边（`k` 小于场上随从数），
  `none` 放在最右边；不是随从的牌 `slot` 必须是 `none`。
  战吼的目标按放下随从之前的站位指定。 -/
  | play (idx : Nat) (target : Option Target) (choice : Bool := false) (slot : Option Nat := none)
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
