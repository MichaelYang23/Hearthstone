import YuGiOh.Solver

/-!
# 游戏王：一回合内的动作数有上界，以及求解器的完备性

定义一个「预算」（`State.budget`）：

* 双方每张手卡、卡组里的每张卡、魔法与陷阱区里每张盖放着的卡、额外卡组里的每张卡：82
  （表侧表示留在场上的卡不能再发动，不计入），其中魔法陷阱卡再加 4（盖放着的卡都是）；
  还没有通常召唤时再加 82（`Player.weight`）；
* 双方每只怪兽的「潜力」（`Monster.pot`）：它自己 4（可以被解放，作为起动效果的代价），
  剩余的攻击次数 × 5，还能手动改变表示形式时再加 4，每个超量素材 4，
  再加上它的诱发效果还能诱发时留着的 4（`Monster.reserve`：离场时诱发的效果；里侧表示时的反转效果），
  「1 回合 1 次」的起动效果还能发动时留着的 4（`Monster.onceReserve`）；
* 阶段的剩余步数 × 3（主要阶段 1 为 2、战斗阶段为 1、主要阶段 2 为 0）；
* 双方这回合还能发动「会让局面变大的效果」、场上的魔法陷阱卡的效果还能诱发的次数（`Player.effectsLeft`）× 90：墓地发动的效果每次用掉 1，
  怪兽的效果用掉 `Effect.units`（结算时预算最多增加 86 的 1，几张卡一起回到手卡、墓地的几张卡一起加入手卡或回到
  卡组的每张 1，「安全」的 0），从手卡、魔法与陷阱区发动的卡用掉 `Card.fee`（大多数是 0）；
* 诱发了、还没有发动的每个效果：4（`Pend.weight`）；
* 连锁上的每一环：1，加上这一环结算时预算最多增加的（`Link.growth`、`Effect.growth`）：「安全」的效果（`Effect.safe`：除了月之书这类变成里侧表示的效果、死者苏生这类特殊召唤的效果、
  从墓地特殊召唤的效果、从墓地加入手卡的效果、让怪兽或表侧表示的卡回到手卡的效果以外都是）0，
  以墓地的魔法陷阱卡为对象加入手卡的效果（魔法石采掘）、能让表侧表示的魔法陷阱卡回到手卡的效果 86，
  几张卡一起回到手卡的效果（`Effect.bounceCards`，只有怪兽的效果有）、墓地的几张卡一起加入手卡或者回到卡组的效果
  （`Effect.graves`）每张 86，其他 82；再加上作为这一环的代价离场的怪兽诱发的效果，每个 4；
* 打开着的响应窗口（没有诱发了的效果、连锁也没有停下来等着选卡时）：还没有人放弃时 2，有一方放弃了时 1；
  刚宣言攻击（还没到伤害计算）时再加 2；
* 召唤之际的窗口（`Event.summoning`，只有对方能发动，打开时就算对方以外的一方放弃过了：1）另外留着 2
  （召唤成功之后打开的窗口）和召唤成功（或者被无效）之后才处理的诱发了的效果（`windowWeight`，算在 `State.core` 里）。

证明了**每个合法动作都让预算严格减少**（`State.step_budget`）：

* 发动：魔法陷阱卡离开手卡或魔法与陷阱区（-86），丢弃手卡的代价至少 -82，加入连锁（最多 +83，
  从墓地把魔法陷阱卡加入手卡的 +87），窗口重新开始（最多 +2）。从墓地把魔法陷阱卡加入手卡的卡有丢弃手卡的代价的话
  -86 - 82 + 87 + 2 < 0；没有这样的代价（两张这样的卡互相加入手卡的话，一回合真的永远不会结束），或者墓地的几张卡
  一起加入手卡、回到卡组，或者效果不「安全」、后面还要再选卡的，用掉 `Player.effectsLeft`（每次 -90，`Card.feeOf`）；
  手坑离开手卡（-82），「安全」的效果加入连锁（+1），别的效果也用掉 `Player.effectsLeft`（`Card.feeOf_growth`）；
* 发动诱发的效果：-4，加入连锁（+1），处理完所有诱发的效果之后窗口重新开始（最多 +2）；
  会让局面变大的效果用掉 `Player.effectsLeft`（每次 -90），加入连锁时每次最多 +86（`Effect.growth_units`）；不发动：-4；
* 发动起动效果：用掉「1 回合 1 次」留着的 4，或者至少解放 1 只怪兽（至少 -4，它们诱发的效果用的是它们
  留着的预算，搬到这一环上），加入连锁（+1），打开窗口（+2）。「这个卡名的效果 1 回合只能使用 1 次」的效果
  同一只怪兽也只能发动一次，和「1 回合 1 次」一样用掉留着的 4（`IgnAbility.perCopy`；按卡名的记录只会让能做的动作更少）。
  次数没有限制、只支付基本分这样的代价的，用掉 1 次 `Player.effectsLeft`（-90，`IgnAbility.bounded`）；效果会让局面
  变大的话另外用掉 `Effect.units` 次（`IgnAbility.units`）；
* 发动诱发即时效果：解放这张卡（它的潜力至少 -4，它诱发的效果用的是它留着的预算，搬到这一环上），
  或者用掉 1 次 `Player.effectsLeft`（代价里没有解放、取除超量素材、丢弃手卡的都是：`QuickAbility.bounded`），
  加入连锁（+1），窗口重新开始（最多 +2）；会让局面变大的效果和起动效果一样另外用掉几次（`QuickAbility.units`）；
* 连锁结算停下来等着选卡时，窗口不算预算；选卡之后那一环结算，离开连锁（至少 -1）；
* 放弃：窗口的预算减 1；第二次放弃时连锁结算。每一环结算之后离开连锁：`Effect.safe` 的效果只会让卡离场、
  在手卡和卡组之间移动，或者改变基本分、攻击力和表示形式（伊塔库亚的暴风、太阳之书这样改变表示形式的效果
  只会变成表侧表示，翻开时诱发的反转效果用的是怪兽留着的 4：`State.reposAll_core`），留在场上的卡表侧表示放回场上，
  不增加预算（这一环 -1）；
  其他效果最多让预算增加 `Effect.growth`（这一环 -83 或 -87。从墓地把怪兽卡加入手卡：+82，魔法陷阱卡：+86；
  墓地的几张卡一起加入手卡、回到卡组：每张最多 +86（`State.sendGraves_core`）；
  死者苏生特殊召唤的怪兽：它自己 4，最多 2 次攻击，再加上诱发效果、「1 回合 1 次」的效果留着的 4 + 4；
  月之书让怪兽变回里侧表示，反转效果又能诱发、「1 回合 1 次」的效果又能发动了，每一方最多 +8；
  强制脱出装置让 1 只怪兽回到手卡：手卡 +82，怪兽的潜力没有了，最多 +82（`State.bounce_core`）；
  表侧表示的魔法陷阱卡回到手卡 +86；盖放的卡回到手卡不变）。
  「全部回到手卡」「全部回到卡组」（飓风、神风防护罩 -大气之力-）：场上最多 30 张（`maxSwept`），每张最多 +86，发动时
  用掉那么多 `Player.effectsLeft`（`State.sweepBack_core`）；
  怪兽的效果让几张卡一起回到手卡（企鹅士兵、喷霞虫）：每张最多 +86（`State.bounceAll_core`）；
  错过时点的效果只会让预算减少。检索（从卡组加入手卡）不改变预算：魔法陷阱卡多算的 4 跟着卡走。
  抽卡也不改变预算（卡组和手卡的卡算得一样），丢弃手卡（天使的施舍、手札抹杀、变形壶）让预算减少
  （`Player.drawDiscard_weight_le`、`Player.handReset_weight_le`）。丢弃的卡「被丢弃时」诱发的效果
  （`TrigWhen.discarded`）每张最多诱发 1 个（+4，`discardFires_weight`），
  丢弃的卡每张 -82（`Player.drawDiscard_weight`、`Player.handReset_weight`、`Cost.pay_weight_discarded`）；
  作为发动的代价丢弃的话，丢弃了 `k ≥ 1` 张时减少的至少 `82 + 82 * k`，比连锁的一环最多增加的 `1 + 86 + 4 * k`
  加上窗口的 2 多（`State.pushLink_budget`、`State.ignite_budget`）。
  诱发效果、起动效果的一环（-1）从卡组、手卡特殊召唤怪兽时不增加预算：卡离开卡组或手卡（-82），怪兽最多 +78
  （包括它「特殊召唤成功时」诱发的效果：诱发了的效果的 4 就是它表侧表示时不再留着的 4，`Monster.spSummon_pot`）；
  从墓地特殊召唤（-83）时怪兽最多 +78。墓地的卡不算预算，所以从墓地特殊召唤的效果每发动一次都用掉
  `Player.effectsLeft`：两只互相从墓地特殊召唤的怪兽也不会让一回合永远不结束；
* 效果诱发：怪兽留着的 4 变成诱发了的效果的 4；诱发了效果时打开的窗口不算预算；
  「战斗破坏对方怪兽时」的效果（死魔袋獾）没有留着的预算，这只怪兽还在场上，还能再诱发；用的是被破坏的那只怪兽
  它自己的 4（`State.battleDestroy_core_kill`：真的被战斗破坏的怪兽至少让预算减少 4，`State.fight_core`）；
* 通常召唤：卡离开手卡（-82），用掉通常召唤留着的 82，新的怪兽和它通常召唤成功时诱发的效果合起来最多 +160
  （它自己 4，2 次攻击，诱发效果 4，起动效果 4），打开窗口（+2；
  对方盖放着能无效这次召唤的卡时打开召唤之际的窗口，+3，诱发了的效果搬到窗口里）；
* 二重怪兽的再度召唤：用掉通常召唤留着的 82，怪兽多了诱发效果、「1 回合 1 次」的效果留着的预算（最多 +8），
  「召唤成功时」的效果诱发（+4），打开窗口（最多 +3，`State.again_budget`）；力量解放最多让 7 只二重怪兽变成再度召唤的状态，
  每只最多 +8（`State.rouse_core`）；
* 改变表示形式（-4），反转召唤再打开窗口（+2，召唤之际的窗口 +3）；进入下一个阶段（-3），进入战斗阶段再打开窗口（+2）；
* 召唤之际的窗口：对方放弃（-1）的话召唤成功，留着的 2 变成新窗口的 2，诱发了的效果搬回去；
  召唤被无效的话是一环连锁的结算（破坏、除外是 `Effect.safe` 的；回到手卡（反冲）和强制脱出装置一样，最多 +82），
  结算完之后留着的 2 没有了；
* 宣言攻击：剩余攻击次数减一（-33），打开窗口（+2），这次攻击留着 30（`AttackStep.weight`），分给战斗里诱发的效果
  （每个 4；战斗的两只怪兽在每个时点最多各诱发 1 个，`State.clashFires_weight`）：
  「伤害步骤开始时」最多 8，剩下 22（`State.battleStart_budget`）；伤害计算之前的窗口（`Event.damageStep`，+2）用 1 次
  `Player.effectsLeft`（90）付（`State.openStep_budget`）；进入伤害计算的窗口（+2），剩下 20；
  「给与对方战斗伤害时」最多 4、「伤害计算后」最多 8，剩下 8；「伤害步骤结束时」最多 8，剩下 0。
  被攻击的怪兽一回合里可以在很多次战斗里诱发效果，所以不能像别的诱发效果那样由怪兽自己留着预算；
  这也是一次攻击要算 33 的原因；手卡、卡组的卡算 82，是因为特殊召唤的怪兽最多带来 78（它自己 4，2 次攻击 66，
  诱发效果 4，「1 回合 1 次」的效果 4）。

于是双方任何合法的动作序列长度都不超过 `budget s`，博弈树的深度也不超过 `budget s`。
把搜索深度取成 `budget s`，求解器就**判定**了「回合玩家能不能赢」（`State.hasWin_iff`）。
-/

namespace YuGiOh

/-! ## 预算 -/

/-- 有诱发效果的怪兽在场上时留着的预算：效果诱发时变成诱发了的效果的 4。
离场时诱发的效果一直留着；反转效果（以及「通常召唤或反转召唤成功时」「召唤成功时」的效果）只在里侧表示时留着；「特殊召唤成功时」的效果
特殊召唤（表侧表示）时诱发，不用留着（`Monster.spSummon_pot`；「同调召唤成功时」这些也一样）。战斗里诱发的效果
（「给与对方战斗伤害时」、`BattleTime` 的三个时点）用的是这次攻击留着的（`AttackStep.weight`）。「反转召唤成功时」的效果只有反转召唤才诱发：这回合还能手动改变
表示形式（没有召唤、没有改变过表示形式）的话留着，不管表侧还是里侧表示，所以把自己变成里侧表示的起动效果
（`Effect.turnSet`）结算时不会让它变多（反转时会诱发的效果的怪兽用这个起动效果的话（`Effect.turnSet true`）会变多，
发动的时候用掉 1 次 `Player.effectsLeft`）。 -/
def Monster.reserve (m : Monster) : Nat :=
  match m.spec.trigger with
  | some t =>
    match t.when with
    | .flip | .summonedOrFlip | .summoned true | .spSummoned _ true => if m.pos == .faceDown then 4 else 0
    | .summoned false | .spSummoned _ false | .summonedBy _ | .raised _ | .born _ => 0
    | .flipSummoned => if m.summoned || m.posChanged then 0 else 4
    | .battleDestroyed | .toGrave | .destroyed _ _ | .tributed | .material _ _ => 4
    | .destroysByBattle _ => 0
    | .battleDamage _ | .clashDamage | .clash _ _ => 0
    | .discarded _ _ => 0
  | none => 0

/-- 这只怪兽有一回合只能发动一次的起动效果（「1 回合 1 次」或者按卡名的） -/
def MonsterSpec.hasOnce (m : MonsterSpec) : Bool :=
  match m.ignition with
  | some g => g.perCopy
  | none => false

/-- 「1 回合 1 次」的起动效果这回合还能发动时留着的预算：发动时用掉 -/
def Monster.onceReserve (m : Monster) : Nat := if m.spec.hasOnce && !m.onceUsed then 4 else 0

/-- 一只怪兽这回合还能带来的动作：它自己（可以被解放作为起动效果的代价）4，剩余的攻击次数（每回合最多 2 次，
`State.maxAttacks_le`：被效果给了攻击 2 次也不会更多，所以按 2 次算，给的时候不用增加），
还能不能手动改变表示形式，还能不能诱发效果，「1 回合 1 次」的起动效果还能不能发动，
再加上每个超量素材 4（可以被取除作为代价） -/
def Monster.pot (m : Monster) : Nat :=
  4 + 33 * (2 - m.attacks) + (if m.summoned || m.posChanged then 0 else 4) + m.reserve +
    m.onceReserve + 4 * m.xyzMats.length

def potential (l : List Monster) : Nat := (l.map Monster.pot).sum

def Phase.rank : Phase → Nat
  | .main1 => 2
  | .battle => 1
  | .main2 => 0

/-- 魔法与陷阱区里盖放着的卡的数量 -/
def faceDowns (l : List SetCard) : Nat := l.countP fun c => !c.faceUp

/-- 魔法陷阱卡（不是怪兽卡）的数量 -/
def stCount (l : List Card) : Nat := l.countP fun c => !c.isMonster

/-- 魔法与陷阱区里表侧表示的、有「从场上送去墓地时」诱发的效果（`Card.leaveAbility`）的卡的数量 -/
def leaveUps (l : List SetCard) : Nat := l.countP fun c => c.faceUp && c.card.leaveAbility.isSome

/-- 有「从场上送去墓地时」诱发的效果（`Card.leaveAbility`）的卡、发动之后成为超量素材的卡（`Card.hung`）：1，
发动之后直接盖放的卡（`Card.resets`）：22（盖放的卡是 86），别的 0 -/
def Card.leaveRes (c : Card) : Nat :=
  if c.resets && !c.isMonster then 22 else (c.leaveAbility.isSome || c.hung).toNat

/-- 连锁上的这一环发动的卡有「从场上送去墓地时」诱发的效果，或者会成为超量素材：1，直接盖放：22，别的 0（`Card.leaveRes`） -/
def Link.leaveRes (l : Link) : Nat :=
  match l.card with
  | some c => c.leaveRes
  | none => 0

/-- 手卡、卡组、盖放着的卡、额外卡组的卡每张 82，其中魔法陷阱卡（盖放着的卡都是）再加 4，怪兽的潜力，
再加上还没有通常召唤时留着的 82（通常召唤成功时诱发的、从墓地特殊召唤的效果（迅捷河狸）用的是它）。
魔法陷阱卡多算 4，是因为从墓地把怪兽卡加入手卡的效果（龙破坏之证）结算时预算会增加 82：
发动这张卡减少的 86 要比这一环的 83 加上打开的窗口的 2 多。
还能发动墓地的效果的次数（`Player.effectsLeft`）每次 90：发动时用掉（会让局面变大得更多的用掉几次，`GraveFx.units`），
比连锁的一环最多增加的 `1 + 86` 加上窗口的 2 多（`State.activateGrave_budget`；场上的魔法陷阱卡自己的效果也用它，`State.activateField_budget`）。
表侧表示的、有「从场上送去墓地时」诱发的效果的卡（`leaveUps`）每张 4：送去墓地时变成诱发了的效果的 4 -/
def Player.weight (p : Player) : Nat :=
  82 * (p.hand.length + p.deck.length + faceDowns p.spellTraps + p.extra.length) +
    4 * (stCount p.hand + stCount p.deck + faceDowns p.spellTraps) + potential p.monsters +
    82 * (!p.normalSummoned).toNat + 82 * (!p.pendSummoned).toNat + 246 * (!p.refilled).toNat + 90 * p.effectsLeft +
    4 * leaveUps p.spellTraps

/-- 诱发了、还没有发动的效果：4（结算时会让局面「变大」的话，发动时另外用掉 `Player.effectsLeft`） -/
def Pend.weight (_ : Pend) : Nat := 4

def pendWeight (ps : List Pend) : Nat := (ps.map Pend.weight).sum

/-- 这一环结算时预算最多增加多少（`Effect.growth`；怪兽的诱发效果、起动效果看 `Link.trig`） -/
def Link.growth (l : Link) : Nat :=
  match l.trig with
  | some e => e.toEffect.growth
  | none => l.effect.growth

/-- 把自己特殊召唤的效果（`Link.rise`）的一环结算时，特殊召唤的怪兽最多让预算增加 82（墓地的卡不计入预算；怪兽 78，
它诱发的效果 4） -/
def Link.riseRes (l : Link) : Nat :=
  match l.rise with
  | some _ => 82
  | none => 0

/-- 这一环的后半句让预算多多少（`Follow.tail`） -/
def Link.tail (l : Link) : Nat := Follow.tailOf l.follow

/-- 其中停下来选卡的那一环（`State.sequel`）的预算（`Follow.held`） -/
def Link.held (l : Link) : Nat := Follow.heldOf l.follow

/-- 连锁上的一环：1，再加上结算时预算最多增加的（`Link.growth`：死者苏生、月之书、从墓地特殊召唤或者加入手卡 82，
从墓地把魔法陷阱卡加入手卡 86），再加上作为代价离场的怪兽诱发的效果（`Pend.weight`），
发动的卡有「从场上送去墓地时」诱发的效果，或者会成为超量素材的话再加 4（`Link.leaveRes`：结算完送去墓地时诱发，
或者留在场上，或者成为超量素材；直接盖放的话是 88），
把自己特殊召唤的效果再加 82（`Link.riseRes`），有后半句的话再加上它的（`Link.tail`：接着处理的效果增加的，或者前半句结算之后停下来选卡的
一环，`State.sequel`） -/
def Link.weight (l : Link) : Nat := 1 + l.growth + pendWeight l.after + 4 * l.leaveRes + l.riseRes + l.tail

/-- 怪兽的效果结算时增加的预算，放得进发动时用掉的 `Player.effectsLeft`（每次 90） -/
theorem Effect.growth_units (e : Effect) : e.growth ≤ 86 * e.units := by
  unfold Effect.units
  omega

/-- 后半句多的预算，放得进它多用掉的 `Player.effectsLeft`（每次 90） -/
theorem Follow.tail_units (f : Option Follow) : Follow.tailOf f ≤ 86 * Follow.unitsOf f := by
  cases f with
  | none => exact Nat.le_refl _
  | some f =>
    simp only [Follow.tailOf, Follow.unitsOf, Option.map_some, Option.getD_some, Follow.units]
    omega

theorem Effect.growth_of_safe {e : Effect} (h : e.safe = true) : e.growth = 0 := by
  cases e with
  | ritual f e m =>
    have h1 : m.grows = false := by simpa [Effect.safe] using h
    have h2 : m.melt.sinks = false := by
      rw [Rite.grows, Bool.or_eq_false_iff] at h1
      exact h1.1
    simp [Effect.growth, h1, h2]
  | negateSummon f fate => cases fate <;> simp_all [Effect.growth, Effect.safe]
  | more m =>
    have : m.extra = 0 := by simpa [Effect.safe, More.gains] using h
    simp only [Effect.growth, this]
  | _ => simp_all [Effect.growth, Effect.safe]

theorem Effect.growth_unsafe {e : Effect} (h : e.safe = false) (hb : ∀ fs u d, e ≠ .bounceCards fs u d)
    (hg : ∀ g, e ≠ .graves g) : 82 ≤ e.growth := by
  cases e with
  | negateSummon f fate => cases fate <;> simp_all [Effect.growth, Effect.safe]
  | fusion f m => simp_all [Effect.growth, Effect.safe, maxSunk]
  | ritual f e m =>
    have h1 : m.grows = true := by simpa [Effect.safe] using h
    simp only [Effect.growth, h1, Bool.toNat_true]
    omega
  | sweep w => simp_all [Effect.growth, Effect.safe, maxSwept]
  | more m =>
    have : m.extra ≠ 0 := by simpa [Effect.safe, More.gains] using h
    simp only [Effect.growth]
    omega
  | foeDo k =>
    have : k.count ≠ 0 := by simpa [Effect.safe] using h
    simp only [Effect.growth]
    omega
  | _ =>
    simp_all [Effect.growth, Effect.safe]
    all_goals (repeat' split) <;> simp_all

def chainWeight (ls : List Link) : Nat := (ls.map Link.weight).sum

/-- 进行中的攻击到了这一步还留着的预算（见文件开头「宣言攻击」）：给之后的时点诱发的效果（每个 4）和伤害计算的窗口（2） -/
def AttackStep.weight : AttackStep → Nat
  | .declared => 30
  | .started | .opened => 22
  | .damageCalc => 20
  | .battled => 8
  | .ended => 0

/-- 进行中的攻击留着的预算 -/
def State.battleBudget (s : State) : Nat :=
  match s.battle with
  | some b => b.step.weight
  | none => 0

/-- 打开着的响应窗口；有诱发了的效果时不算（处理完它们之后窗口才重新开始），
连锁结算停下来等着选卡时也不算 -/
def State.windowBudget (s : State) : Nat :=
  match s.window with
  | some _ => if s.pending.isEmpty && s.resolving.isNone then (if s.passes == 0 then 2 else 1) else 0
  | none => 0

/-- 召唤之际的窗口（`Event.summoning`）里留着的预算：召唤成功（或者被无效）之后才处理的诱发效果，
和召唤成功之后打开的响应窗口的 2。连锁结算停下来等着选卡时也留着，所以算在 `core` 里。
重新选择攻击对象的窗口（`Event.replay`）是 3：选好之后打开的窗口要小一点 -/
def windowWeight : Option Event → Nat
  | some (.summoning _ _ later fires) => 2 + pendWeight later + pendWeight fires
  | some .replay => 3
  | _ => 0

/-- 和连锁、窗口无关的部分（召唤之际的窗口留着的除外，`windowWeight`） -/
def State.core (s : State) : Nat :=
  s.me.weight + s.opp.weight + 3 * s.phase.rank + s.battleBudget + pendWeight s.pending + windowWeight s.window

def State.budget (s : State) : Nat := s.core + chainWeight s.chain + s.windowBudget

theorem State.windowBudget_le (s : State) : s.windowBudget ≤ 2 := by
  unfold State.windowBudget
  split
  · split
    · split <;> omega
    · omega
  · omega

/-- 已经有人放弃过一次的窗口：最多 1 -/
theorem State.windowBudget_passes (s : State) (h : s.passes ≠ 0) : s.windowBudget ≤ 1 := by
  unfold State.windowBudget
  split
  · split
    · simp [h]
    · omega
  · omega

/-! ## 诱发了的效果的预算 -/

@[simp] theorem pendWeight_nil : pendWeight [] = 0 := rfl

@[simp] theorem pendWeight_cons (p : Pend) (ps : List Pend) :
    pendWeight (p :: ps) = p.weight + pendWeight ps := by
  simp [pendWeight]

theorem pendWeight_append (a b : List Pend) : pendWeight (a ++ b) = pendWeight a + pendWeight b := by
  simp [pendWeight, List.sum_append]

theorem pendWeight_filter_le (ps : List Pend) (f : Pend → Bool) : pendWeight (ps.filter f) ≤ pendWeight ps := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.filter_cons]
    split <;> simp only [pendWeight_cons] <;> omega

/-- 诱发了的效果每个 4 -/
theorem pendWeight_eq (ps : List Pend) : pendWeight ps = 4 * ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [pendWeight_cons, List.length_cons, Pend.weight, ih]
    omega

/-- `Pend.rank` 是 0～5 -/
theorem Pend.rank_lt (p : Pend) : p.rank < 6 := by
  unfold Pend.rank
  cases p.optional <;> cases p.inHand <;> cases p.who == .mine <;> decide

theorem pendWeight_segoc (l : List Pend) : pendWeight (segoc l) = pendWeight l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [segoc, pendWeight_append] at ih ⊢
    have h := p.rank_lt
    generalize hr : p.rank = r at h
    match r, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [hr]; omega

theorem pendWeight_eraseIdx {l : List Pend} {k : Nat} {q : Pend} (h : l[k]? = some q) :
    pendWeight (l.eraseIdx k) + q.weight = pendWeight l := by
  induction l generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.eraseIdx_cons_zero, pendWeight_cons]
      omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      simp only [List.eraseIdx_cons_succ, pendWeight_cons]
      omega

/-- 一只怪兽一次最多诱发一个效果 -/
theorem Monster.fires_length (m : Monster) (side : Side) (ev : TrigEvent) : (m.fires side ev).length ≤ 1 := by
  unfold Monster.fires
  split
  · split <;> simp
  · simp

/-- 离场时诱发的效果：每个 4 -/
theorem pendWeight_toGrave (side : Side) (ms : List Monster) (d : Bool) (why : Gone := .released) :
    pendWeight (ms.flatMap fun m => m.fires side (.toGrave (m.gone d why))) =
      4 * (ms.flatMap fun m => m.fires side (.toGrave (m.gone d why))).length := by
  exact pendWeight_eq _

/-! ## 留着的预算 -/

theorem Monster.reserve_le (m : Monster) : m.reserve ≤ 4 := by
  unfold Monster.reserve
  split
  · split <;> (try split) <;> omega
  · omega

@[simp] theorem Monster.reserve_attacks (m : Monster) (n : Nat) :
    ({ m with attacks := n } : Monster).reserve = m.reserve := rfl
@[simp] theorem Monster.reserve_atkBonus (m : Monster) (n : Nat) :
    ({ m with atkBonus := n } : Monster).reserve = m.reserve := rfl
@[simp] theorem Monster.reserve_atkLoss (m : Monster) (n : Nat) :
    ({ m with atkLoss := n } : Monster).reserve = m.reserve := rfl
@[simp] theorem Monster.reserve_defBonus (m : Monster) (n : Nat) :
    ({ m with defBonus := n } : Monster).reserve = m.reserve := rfl
@[simp] theorem Monster.reserve_defLoss (m : Monster) (n : Nat) :
    ({ m with defLoss := n } : Monster).reserve = m.reserve := rfl
@[simp] theorem Monster.reserve_proofUsed (m : Monster) (n : Nat) :
    ({ m with proofUsed := n } : Monster).reserve = m.reserve := rfl
@[simp] theorem Monster.reserve_byBattle (m : Monster) (b : Bool) :
    ({ m with byBattle := b } : Monster).reserve = m.reserve := rfl
@[simp] theorem Monster.reserve_doomed (m : Monster) (b : Bool) :
    ({ m with doomed := b } : Monster).reserve = m.reserve := rfl

theorem Monster.onceReserve_le (m : Monster) : m.onceReserve ≤ 4 := by
  unfold Monster.onceReserve
  split <;> omega

@[simp] theorem Monster.onceReserve_attacks (m : Monster) (n : Nat) :
    ({ m with attacks := n } : Monster).onceReserve = m.onceReserve := rfl
@[simp] theorem Monster.onceReserve_atkBonus (m : Monster) (n : Nat) :
    ({ m with atkBonus := n } : Monster).onceReserve = m.onceReserve := rfl
@[simp] theorem Monster.onceReserve_atkLoss (m : Monster) (n : Nat) :
    ({ m with atkLoss := n } : Monster).onceReserve = m.onceReserve := rfl
@[simp] theorem Monster.onceReserve_defBonus (m : Monster) (n : Nat) :
    ({ m with defBonus := n } : Monster).onceReserve = m.onceReserve := rfl
@[simp] theorem Monster.onceReserve_defLoss (m : Monster) (n : Nat) :
    ({ m with defLoss := n } : Monster).onceReserve = m.onceReserve := rfl
@[simp] theorem Monster.onceReserve_proofUsed (m : Monster) (n : Nat) :
    ({ m with proofUsed := n } : Monster).onceReserve = m.onceReserve := rfl
@[simp] theorem Monster.onceReserve_byBattle (m : Monster) (b : Bool) :
    ({ m with byBattle := b } : Monster).onceReserve = m.onceReserve := rfl
@[simp] theorem Monster.onceReserve_doomed (m : Monster) (b : Bool) :
    ({ m with doomed := b } : Monster).onceReserve = m.onceReserve := rfl
@[simp] theorem Monster.onceReserve_pos (m : Monster) (pos : Position) :
    ({ m with pos } : Monster).onceReserve = m.onceReserve := rfl
@[simp] theorem Monster.onceReserve_flip (m : Monster) (pos : Position) (b : Bool) :
    ({ m with pos, posChanged := b } : Monster).onceReserve = m.onceReserve := rfl

/-- 离场时诱发的效果用的是留着的预算 -/
theorem Monster.fires_toGrave (m : Monster) (side : Side) (g : Gone) :
    4 * (m.fires side (.toGrave g)).length ≤ m.reserve := by
  unfold Monster.fires Monster.reserve
  cases ht : m.spec.trigger with
  | none => simp
  | some t =>
    simp only
    cases hw : t.when with
    | summoned fl => cases fl <;> simp [TrigWhen.firesOn]
    | flip => simp [TrigWhen.firesOn]
    | summonedOrFlip => simp [TrigWhen.firesOn]
    | battleDestroyed => split <;> simp
    | toGrave =>
      have hl := m.fires_length side (.toGrave g)
      unfold Monster.fires at hl
      simp only [ht, hw] at hl ⊢
      omega
    | destroyed => split <;> simp
    | destroysByBattle => simp [TrigWhen.firesOn]
    | battleDamage => simp [TrigWhen.firesOn]
    | clashDamage => simp [TrigWhen.firesOn]
    | spSummoned n fl => cases fl <;> simp [TrigWhen.firesOn]
    | summonedBy => simp [TrigWhen.firesOn]
    | raised => simp [TrigWhen.firesOn]
    | born => simp [TrigWhen.firesOn]
    | discarded => simp [TrigWhen.firesOn]
    | clash => simp [TrigWhen.firesOn]
    | flipSummoned => simp [TrigWhen.firesOn]
    | tributed => split <;> simp
    | material => simp [TrigWhen.firesOn]

/-- 一只怪兽作为素材离场时诱发的效果和召唤成功时诱发的（`Monster.matFires`）合起来也用留着的预算：
只有一个诱发效果，时点不同 -/
theorem Monster.fires_material (m : Monster) (side : Side) (g : Gone) (how : MatFor) (x : Monster) :
    4 * (m.fires side (.toGrave g)).length + 4 * (m.matFires side how x).length ≤ m.reserve := by
  unfold Monster.matFires
  rw [List.length_map]
  cases ht : m.spec.trigger with
  | none => simp [Monster.fires, ht]
  | some t =>
    by_cases hw : ∃ h f, t.when = .material h f
    · obtain ⟨h, f, hw⟩ := hw
      have h1 : m.fires side (.toGrave g) = [] := by simp [Monster.fires, ht, hw, TrigWhen.firesOn]
      have h2 := m.fires_length side (.material how x.toCard)
      have h3 : m.reserve = 4 := by simp [Monster.reserve, ht, hw]
      rw [h1, h3]
      simp only [List.length_nil]
      omega
    · have h1 : m.fires side (.material how x.toCard) = [] := by
        unfold Monster.fires
        rw [ht]
        cases hk : t.when <;> simp_all [TrigWhen.firesOn]
      have h2 := m.fires_toGrave side g
      rw [h1]
      simpa using h2

/-- 素材在召唤成功时诱发的效果：每个 4 -/
theorem pendWeight_matFires (side : Side) (how : MatFor) (ms : List Monster) (x : Monster) :
    pendWeight (matFires side how ms x) = 4 * (matFires side how ms x).length := by
  exact pendWeight_eq _

theorem Monster.fires_toGrave_pot (m : Monster) (side : Side) (g : Gone) :
    4 * (m.fires side (.toGrave g)).length ≤ m.pot := by
  have := m.fires_toGrave side g
  unfold Monster.pot
  omega

/-- 离场的怪兽：它自己的 4，再加上它离场时诱发的效果 -/
theorem Monster.fires_toGrave_pot_base (m : Monster) (side : Side) (g : Gone) :
    4 + 4 * (m.fires side (.toGrave g)).length ≤ m.pot := by
  have := m.fires_toGrave side g
  unfold Monster.pot
  omega

/-- 召唤被无效、被破坏时诱发的效果（「这张卡被破坏送去墓地时」）也用留着的预算 -/
theorem Monster.fires_negated (m : Monster) (side : Side) :
    4 * (m.fires side .negated).length ≤ m.reserve := by
  unfold Monster.fires Monster.reserve
  cases ht : m.spec.trigger with
  | none => simp
  | some t =>
    simp only
    cases hw : t.when with
    | summoned fl => cases fl <;> simp [TrigWhen.firesOn]
    | flip => simp [TrigWhen.firesOn]
    | summonedOrFlip => simp [TrigWhen.firesOn]
    | battleDestroyed => simp [TrigWhen.firesOn]
    | toGrave => simp [TrigWhen.firesOn]
    | destroyed => split <;> simp
    | destroysByBattle => simp [TrigWhen.firesOn]
    | battleDamage => simp [TrigWhen.firesOn]
    | clashDamage => simp [TrigWhen.firesOn]
    | spSummoned n fl => cases fl <;> simp [TrigWhen.firesOn]
    | summonedBy => simp [TrigWhen.firesOn]
    | raised => simp [TrigWhen.firesOn]
    | born => simp [TrigWhen.firesOn]
    | discarded => simp [TrigWhen.firesOn]
    | clash => simp [TrigWhen.firesOn]
    | flipSummoned => simp [TrigWhen.firesOn]
    | tributed => simp [TrigWhen.firesOn]
    | material => simp [TrigWhen.firesOn]

theorem Monster.fires_negated_pot (m : Monster) (side : Side) :
    4 * (m.fires side .negated).length ≤ m.pot := by
  have := m.fires_negated side
  unfold Monster.pot
  omega

/-- 变成表侧表示：留着的预算不会变多 -/
theorem Monster.reserve_faceUp (m : Monster) (pos : Position) (hp : pos ≠ .faceDown) :
    ({ m with pos } : Monster).reserve ≤ m.reserve := by
  unfold Monster.reserve
  cases ht : m.spec.trigger with
  | none => simp
  | some t =>
    simp only
    cases hw : t.when with
    | summoned fl =>
      cases fl
      · simp
      · have : (pos == .faceDown) = false := by cases pos <;> simp_all
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        omega
    | flip =>
      have : (pos == .faceDown) = false := by cases pos <;> simp_all
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      omega
    | summonedOrFlip =>
      have : (pos == .faceDown) = false := by cases pos <;> simp_all
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      omega
    | battleDestroyed => simp
    | toGrave => simp
    | destroyed => simp
    | destroysByBattle => simp
    | battleDamage => simp
    | clashDamage => simp
    | spSummoned n fl =>
      cases fl
      · simp
      · have : (pos == .faceDown) = false := by cases pos <;> simp_all
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        omega
    | summonedBy => simp
    | raised => simp
    | born => simp
    | discarded => simp
    | clash => simp
    | flipSummoned => simp
    | tributed => simp
    | material => simp

/-- 里侧表示的怪兽被翻开：反转效果用的是留着的预算 -/
theorem Monster.flip_reserve (m : Monster) (side : Side) (pos : Position) (hm : m.pos = .faceDown)
    (hp : pos ≠ .faceDown) : ({ m with pos } : Monster).reserve + 4 * (m.fires side .flip).length ≤ m.reserve := by
  have hpf : (pos == .faceDown) = false := by cases pos <;> simp_all
  unfold Monster.reserve Monster.fires
  cases ht : m.spec.trigger with
  | none => simp
  | some t =>
    simp only
    cases hw : t.when with
    | summoned fl => cases fl <;> simp [TrigWhen.firesOn, hm, hpf] <;> split <;> simp
    | flip => simp [TrigWhen.firesOn, hm, hpf]; split <;> simp
    | summonedOrFlip => simp [TrigWhen.firesOn, hm, hpf]; split <;> simp
    | battleDestroyed => simp [TrigWhen.firesOn]
    | toGrave => simp [TrigWhen.firesOn]
    | destroyed => simp [TrigWhen.firesOn]
    | destroysByBattle => simp [TrigWhen.firesOn]
    | battleDamage => simp [TrigWhen.firesOn]
    | clashDamage => simp [TrigWhen.firesOn]
    | spSummoned n fl => cases fl <;> simp [TrigWhen.firesOn, hm, hpf]
    | summonedBy => simp [TrigWhen.firesOn]
    | raised => simp [TrigWhen.firesOn]
    | born => simp [TrigWhen.firesOn]
    | discarded => simp [TrigWhen.firesOn]
    | clash => simp [TrigWhen.firesOn]
    | flipSummoned => simp [TrigWhen.firesOn]
    | tributed => simp [TrigWhen.firesOn]
    | material => simp [TrigWhen.firesOn]

theorem Monster.pos_pot (m : Monster) (pos : Position) (hp : pos ≠ .faceDown) :
    ({ m with pos } : Monster).pot ≤ m.pot := by
  have := m.reserve_faceUp pos hp
  simp only [Monster.pot, Monster.onceReserve_pos]
  omega

theorem Monster.flip_pot (m : Monster) (side : Side) (pos : Position) (hm : m.pos = .faceDown)
    (hp : pos ≠ .faceDown) : ({ m with pos } : Monster).pot + 4 * (m.fires side .flip).length ≤ m.pot := by
  have := m.flip_reserve side pos hm hp
  simp only [Monster.pot, Monster.onceReserve_pos]
  omega

/-- 手动改变表示形式（反转召唤的话，诱发的效果用的是留着的预算） -/
theorem Monster.changePos_pot (m : Monster) (h1 : m.summoned = false) (h2 : m.posChanged = false) :
    m.flipped.pot + 4 + 4 * (if m.pos == .faceDown then (m.fires .mine .flipSummon).length else 0) ≤ m.pot := by
  have hr : m.flipped.reserve +
      4 * (if m.pos == .faceDown then (m.fires .mine .flipSummon).length else 0) ≤ m.reserve := by
    unfold Monster.reserve Monster.fires Monster.flipped
    cases ht : m.spec.trigger with
    | none => simp
    | some t =>
      simp only
      cases hp : m.pos <;> cases hw : t.when <;>
        simp [TrigWhen.firesOn, Position.flip] <;> (repeat' split) <;> simp_all
  have hs : (m.flipped.summoned || m.flipped.posChanged) = true := by simp [Monster.flipped]
  have ha : m.flipped.attacks = m.attacks ∧ m.flipped.onceReserve = m.onceReserve ∧
      m.flipped.xyzMats = m.xyzMats := ⟨rfl, rfl, rfl⟩
  generalize m.flipped = m' at hr hs ha ⊢
  unfold Monster.pot
  simp only [hs, h1, h2, ha.1, ha.2.1, ha.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  omega

/-- 这回合上场的怪兽不能改变表示形式：它自己 4，最多 2 次攻击，再加上诱发效果、起动效果留着的 4 + 4，
再加上超量素材每个 4 -/
theorem Monster.pot_summoned (m : Monster) (h : m.summoned = true) : m.pot ≤ 78 + 4 * m.xyzMats.length := by
  have := m.reserve_le
  have := m.onceReserve_le
  have : 33 * (2 - m.attacks) ≤ 66 := by omega
  simp only [Monster.pot, h, Bool.true_or, ↓reduceIte]
  omega

/-- 通常召唤的怪兽：它自己 4，最多 2 次攻击，起动效果留着的 4；「通常召唤成功时」的效果诱发的话，
诱发效果不再留着预算，诱发了的效果 4，否则诱发效果留着的最多 4 -/
theorem Monster.summon_pot (m : Monster) (side : Side) (cs : List Card) (h : m.summoned = true) :
    m.pot + (if m.pos == .attack then pendWeight (m.fires side (.normalSummon cs)) else 0) ≤
      160 + 4 * m.xyzMats.length := by
  have hr : m.reserve + (if m.pos == .attack then pendWeight (m.fires side (.normalSummon cs)) else 0) ≤ 86 := by
    unfold Monster.reserve Monster.fires
    cases ht : m.spec.trigger with
    | none => simp
    | some t =>
      simp only
      have : ∀ p : Pend, p.weight = 4 := fun _ => rfl
      split <;> rename_i hw <;> simp only [hw, TrigWhen.firesOn] <;> (repeat' split) <;> simp_all
  have : 33 * (2 - m.attacks) ≤ 66 := by omega
  have := m.onceReserve_le
  simp only [Monster.pot, h, Bool.true_or, ↓reduceIte]
  omega

/-- 特殊召唤的表侧表示的怪兽：它自己 4，最多 2 次攻击，起动效果留着的 4，再加上超量素材每个 4；
「特殊召唤成功时」的效果诱发的话，诱发效果不再留着预算，诱发了的效果 4，
否则诱发效果留着的最多 4 -/
theorem Monster.spSummon_pot {how : SpHow} (m : Monster) (side : Side) (h : m.summoned = true)
    (hp : m.pos ≠ .faceDown) :
    m.pot + pendWeight (m.fires side (.specialSummon how)) ≤ 78 + 4 * m.xyzMats.length := by
  have hpf : (m.pos == .faceDown) = false := by
    cases hq : m.pos <;> simp_all
  have hr : m.reserve + 4 * (m.fires side (.specialSummon how)).length ≤ 4 := by
    unfold Monster.reserve Monster.fires
    cases ht : m.spec.trigger with
    | none => simp
    | some t =>
      simp only
      cases hw : t.when <;> simp [TrigWhen.firesOn, hpf] <;> (repeat' split) <;> simp_all
  rw [pendWeight_eq]
  have : 33 * (2 - m.attacks) ≤ 66 := by omega
  have := m.onceReserve_le
  simp only [Monster.pot, h, Bool.true_or, ↓reduceIte]
  omega

/-- 任意数量特殊召唤的一只怪兽：表侧表示的话「特殊召唤成功时」的效果诱发，里侧守备表示的不诱发；最多 78 -/
theorem Monster.swarm_pot {how : SpHow} (m : Monster) (who : Side) (hs : m.summoned = true) (hx : m.xyzMats = []) :
    m.pot + pendWeight (if m.faceUp then m.fires who (.specialSummon how) else []) ≤ 78 := by
  by_cases hf : m.faceUp = true
  · have := m.spSummon_pot (how := how) who hs (by simpa [Monster.faceUp] using hf)
    simp only [hx, List.length_nil, Nat.mul_zero, Nat.add_zero] at this
    simpa [hf] using this
  · have := m.pot_summoned hs
    simp only [hx, List.length_nil, Nat.mul_zero, Nat.add_zero] at this
    simpa [hf] using this

/-- 效果特殊召唤的怪兽（`Monster.spFires`）：最多 78 -/
theorem Monster.spFires_pot (m : Monster) (who : Side) (hs : m.summoned = true) (hx : m.xyzMats = []) :
    m.pot + pendWeight (m.spFires who) ≤ 78 := m.swarm_pot who hs hx

theorem Position.ite_ne_faceDown (d : Bool) : (if d = true then Position.defense else Position.attack) ≠ .faceDown := by
  cases d <;> simp

/-- 诱发效果一样、或者没有了的怪兽，诱发效果留着的预算不变多 -/
theorem Monster.reserve_mono {m n : Monster} (h : n.spec.trigger = none ∨ n.spec.trigger = m.spec.trigger)
    (h1 : n.pos = m.pos) (h2 : n.summoned = m.summoned) (h3 : n.posChanged = m.posChanged) :
    n.reserve ≤ m.reserve := by
  unfold Monster.reserve
  rcases h with h | h
  · rw [h]; exact Nat.zero_le _
  · rw [h, h1, h2, h3]; exact Nat.le_refl _

/-- 起动效果一样、或者没有了的怪兽，「1 回合 1 次」留着的预算不变多 -/
theorem Monster.onceReserve_mono {m n : Monster}
    (h : n.spec.ignition = none ∧ n.spec.quick = none ∨
      n.spec.ignition = m.spec.ignition ∧ n.spec.quick = m.spec.quick) (h1 : n.onceUsed = m.onceUsed) :
    n.onceReserve ≤ m.onceReserve := by
  unfold Monster.onceReserve MonsterSpec.hasOnce
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · simp [h]
  · rw [h, h1]; exact Nat.le_refl _

theorem MonsterSpec.strip_trigger (m : MonsterSpec) : m.strip.trigger = none ∨ m.strip.trigger = m.trigger := by
  unfold MonsterSpec.strip
  cases m.gemini <;> simp

theorem MonsterSpec.strip_ignition (m : MonsterSpec) : m.strip.ignition = none ∧ m.strip.quick = none ∨
    m.strip.ignition = m.ignition ∧ m.strip.quick = m.quick := by
  unfold MonsterSpec.strip
  cases m.gemini <;> simp

/-- 效果无效的怪兽：攻击次数最多 1，发动的效果都留着（诱发效果、「1 回合 1 次」留着的预算一样；二重怪兽没有了），
潜力不变多 -/
theorem Monster.negate_pot_le (m : Monster) : m.negate.pot ≤ m.pot := by
  have h1 : m.negate.reserve ≤ m.reserve := Monster.reserve_mono m.spec.strip_trigger rfl rfl rfl
  have h2 : m.negate.onceReserve ≤ m.onceReserve := Monster.onceReserve_mono m.spec.strip_ignition rfl
  show 4 + 33 * (2 - m.attacks) + (if m.summoned || m.posChanged then 0 else 4) +
    m.negate.reserve + m.negate.onceReserve + 4 * m.xyzMats.length ≤ m.pot
  unfold Monster.pot
  omega

/-- 二重怪兽变成没有再度召唤的样子（`Monster.doze`）：诱发效果、「1 回合 1 次」的效果没有了，潜力不变多 -/
theorem Monster.doze_pot_le (m : Monster) : m.doze.pot ≤ m.pot := by
  have h1 : m.doze.reserve ≤ m.reserve := by
    refine Monster.reserve_mono ?_ rfl rfl rfl
    simp only [Monster.doze]
    split
    · exact m.spec.strip_trigger
    · exact Or.inr rfl
  have h2 : m.doze.onceReserve ≤ m.onceReserve := by
    refine Monster.onceReserve_mono ?_ rfl
    simp only [Monster.doze]
    split
    · exact m.spec.strip_ignition
    · exact Or.inr ⟨rfl, rfl⟩
  show 4 + 33 * (2 - m.attacks) + (if m.summoned || m.posChanged then 0 else 4) +
    m.doze.reserve + m.doze.onceReserve + 4 * m.xyzMats.length ≤ m.pot
  unfold Monster.pot
  omega

/-- 二重怪兽变成再度召唤的状态（`Monster.wake`）：多了诱发效果、「1 回合 1 次」的效果留着的预算，每只最多 8 -/
theorem Monster.wake_pot_le (m : Monster) (w : Bool) : (m.wake w).pot ≤ m.pot + 8 := by
  have h1 := (m.wake w).reserve_le
  have h2 := (m.wake w).onceReserve_le
  show 4 + 33 * (2 - m.attacks) + (if m.summoned || m.posChanged then 0 else 4) +
    (m.wake w).reserve + (m.wake w).onceReserve + 4 * m.xyzMats.length ≤ m.pot + 8
  unfold Monster.pot
  omega

/-- 再度召唤的二重怪兽（`Monster.again`）的潜力最多增加 8 -/
theorem Monster.again_pot_le (m : Monster) : m.again.pot ≤ m.pot + 8 := by
  have h1 := m.again.reserve_le
  have h2 := m.again.onceReserve_le
  show 4 + 33 * (2 - m.attacks) + (if true || m.posChanged then 0 else 4) +
    m.again.reserve + m.again.onceReserve + 4 * m.xyzMats.length ≤ m.pot + 8
  unfold Monster.pot
  simp only [Bool.true_or, ↓reduceIte]
  omega

/-- 这回合真的能攻击的次数不超过 `MonsterSpec.maxAttacks`（「连击」怪兽算 2 次） -/
theorem Monster.maxAttacks_le (m : Monster) : m.maxAttacks ≤ m.spec.maxAttacks := by
  unfold Monster.maxAttacks MonsterSpec.maxAttacks
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    simp [h.1]
  · omega

/-- 这回合真的能攻击的次数最多 2 次：「可以攻击 2 次」不叠加（`State.maxAttacks`） -/
theorem State.maxAttacks_le (s : State) (m : Monster) : s.maxAttacks m ≤ 2 := by
  have := Monster.maxAttacks_le m
  unfold State.maxAttacks
  unfold MonsterSpec.maxAttacks at this
  split
  · exact Nat.le_refl _
  · split at this <;> omega

theorem Monster.negateIf_pot_le (b : Bool) (m : Monster) : (m.negateIf b).pot ≤ m.pot := by
  cases b
  · exact Nat.le_refl _
  · exact m.negate_pot_le

/-! ## 潜力 -/

theorem potential_cons (m : Monster) (l : List Monster) :
    potential (m :: l) = m.pot + potential l := by
  simp [potential]

theorem potential_append (l₁ l₂ : List Monster) :
    potential (l₁ ++ l₂) = potential l₁ + potential l₂ := by
  simp [potential, List.sum_append]

theorem potential_filter_le (l : List Monster) (f : Monster → Bool) :
    potential (l.filter f) ≤ potential l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    split <;> simp only [potential_cons] <;> omega

theorem potential_map_eq (l : List Monster) (f : Monster → Monster) (hf : ∀ m, (f m).pot = m.pot) :
    potential (l.map f) = potential l := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [potential_cons, hf, ih]

theorem potential_dropIdxs_le (idxs : List Nat) (l : List Monster) (base : Nat) :
    potential (dropIdxs idxs l base) ≤ potential l := by
  induction l generalizing base with
  | nil => simp [dropIdxs]
  | cons x xs ih =>
    have := ih (base + 1)
    simp only [dropIdxs]
    split <;> simp only [potential_cons] <;> omega

/-- 改动第 `i` 只怪兽：潜力之和的变化就是这只怪兽潜力的变化 -/
theorem potential_updateAt (f : Monster → Monster) {l : List Monster} {i : Nat} {m : Monster}
    (hm : l[i]? = some m) : potential (updateAt f l i) + m.pot = potential l + (f m).pot := by
  induction l generalizing i with
  | nil => simp at hm
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      simp only [updateAt, potential_cons]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hm
      simp only [updateAt, potential_cons]
      have := ih hm
      omega

/-- 离场的怪兽：留下的潜力加上诱发的效果，不超过原来的潜力 -/
theorem potential_filter_fires (l : List Monster) (pred : Monster → Bool) (F : Monster → List Pend)
    (hF : ∀ m, 4 * (F m).length ≤ m.pot) :
    potential (l.filter (fun m => !pred m)) + 4 * ((l.filter pred).flatMap F).length ≤ potential l := by
  induction l with
  | nil => simp [potential]
  | cons x xs ih =>
    have := hF x
    cases h : pred x <;> simp [h, potential_cons] at ih ⊢ <;> omega

/-- 离场的怪兽：每只至少 4（它自己），再加上诱发的效果 -/
theorem potential_filter_fires_base (l : List Monster) (pred : Monster → Bool) (F : Monster → List Pend)
    (hF : ∀ m, 4 + 4 * (F m).length ≤ m.pot) :
    potential (l.filter (fun m => !pred m)) + 4 * (l.filter pred).length +
      4 * ((l.filter pred).flatMap F).length ≤ potential l := by
  induction l with
  | nil => simp [potential]
  | cons x xs ih =>
    have := hF x
    cases h : pred x <;> simp [h, potential_cons] at ih ⊢ <;> omega

theorem potential_dropIdxs_fires (idxs : List Nat) (F : Monster → List Pend)
    (hF : ∀ m, 4 * (F m).length ≤ m.pot) (l : List Monster) (base : Nat) :
    potential (dropIdxs idxs l base) + 4 * ((pickIdxs idxs l base).flatMap F).length ≤ potential l := by
  induction l generalizing base with
  | nil => simp [dropIdxs, pickIdxs, potential]
  | cons x xs ih =>
    have := ih (base + 1)
    have := hF x
    simp only [dropIdxs, pickIdxs]
    split <;> simp only [potential_cons, List.flatMap_cons, List.length_append] at this ⊢ <;> omega

/-- 离场的怪兽：每只至少 4（它自己），再加上诱发的效果 -/
theorem potential_dropIdxs_base (idxs : List Nat) (F : Monster → List Pend)
    (hF : ∀ m, 4 + 4 * (F m).length ≤ m.pot) (l : List Monster) (base : Nat) :
    potential (dropIdxs idxs l base) + 4 * (pickIdxs idxs l base).length +
      4 * ((pickIdxs idxs l base).flatMap F).length ≤ potential l := by
  induction l generalizing base with
  | nil => simp [dropIdxs, pickIdxs, potential]
  | cons x xs ih =>
    have := ih (base + 1)
    have := hF x
    simp only [dropIdxs, pickIdxs]
    split <;> simp only [potential_cons, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢ <;>
      omega

theorem length_updateAt {α : Type} (f : α → α) : ∀ (l : List α) (i : Nat),
    (updateAt f l i).length = l.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => by simp [updateAt, length_updateAt f xs n]

/-- 编号 `j` 在范围里的话，至少选出一个 -/
theorem pickIdxs_pos {α : Type} {idxs : List Nat} {j : Nat} (hj : j ∈ idxs) :
    ∀ (l : List α) (base : Nat), base ≤ j → j < base + l.length → 0 < (pickIdxs idxs l base).length
  | [], _, h1, h2 => by simp at h2; omega
  | x :: xs, base, h1, h2 => by
    simp only [pickIdxs]
    split
    · simp
    · rename_i hb
      have hne : base ≠ j := fun he => hb (he ▸ hj)
      exact pickIdxs_pos hj xs (base + 1) (by omega) (by simp at h2; omega)

/-- 改动一些怪兽，潜力都不变多；其中一只少了 `k` 以上 -/
theorem potential_map_le_mem (g : Monster → Monster) (hg : ∀ m, (g m).pot ≤ m.pot) {l : List Monster}
    {m : Monster} (hm : m ∈ l) {k : Nat} (hk : (g m).pot + k ≤ m.pot) :
    potential (l.map g) + k ≤ potential l := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    have hx := hg x
    have hle : potential (xs.map g) ≤ potential xs := by
      clear ih hm
      induction xs with
      | nil => simp [potential]
      | cons y ys ih2 => have := hg y; simp [potential_cons] at ih2 ⊢; omega
    simp only [List.map_cons, potential_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := ih hm
      omega

theorem potential_map_le (g : Monster → Monster) (hg : ∀ m, (g m).pot ≤ m.pot) (l : List Monster) :
    potential (l.map g) ≤ potential l := by
  induction l with
  | nil => simp [potential]
  | cons x xs ih => have := hg x; simp [potential_cons] at ih ⊢; omega

theorem potential_updateAt_le (f : Monster → Monster) (k : Nat) (hf : ∀ m, (f m).pot ≤ m.pot + k) :
    ∀ (l : List Monster) (i : Nat), potential (updateAt f l i) ≤ potential l + k
  | [], _ => by simp [updateAt, potential]
  | x :: xs, 0 => by have := hf x; simp [updateAt, potential_cons]; omega
  | x :: xs, i + 1 => by
    have := potential_updateAt_le f k hf xs i
    simp [updateAt, potential_cons]
    omega

/-! ## 盖放着的卡 -/

theorem faceDowns_filter_le (l : List SetCard) (f : SetCard → Bool) :
    faceDowns (l.filter f) ≤ faceDowns l :=
  (List.filter_sublist).countP_le

theorem faceDowns_append_faceUp (l : List SetCard) (c : SetCard) (h : c.faceUp = true) :
    faceDowns (l ++ [c]) = faceDowns l := by
  simp [faceDowns, List.countP_append, h]

theorem faceDowns_eraseIdx {l : List SetCard} {i : Nat} {c : SetCard} (hc : l[i]? = some c)
    (hf : c.faceUp = false) : faceDowns (l.eraseIdx i) + 1 = faceDowns l := by
  induction l generalizing i with
  | nil => simp at hc
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      simp [faceDowns, hf]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hc
      have := ih hc
      simp only [faceDowns, List.eraseIdx_cons_succ, List.countP_cons] at this ⊢
      omega

/-! ## 表侧表示的、有「从场上送去墓地时」诱发的效果的卡 -/

theorem countP_filter_add {α : Type} (q f : α → Bool) (l : List α) :
    (l.filter f).countP q + (l.filter fun c => !f c).countP q = l.countP q := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases hf : f c <;> cases hq : q c <;> simp [hf, hq] <;> omega

theorem faceDowns_append_down (l : List SetCard) (c : SetCard) (h : c.faceUp = false) :
    faceDowns (l ++ [c]) = faceDowns l + 1 := by
  simp [faceDowns, List.countP_append, h]

theorem leaveUps_append_down (l : List SetCard) (c : SetCard) (h : c.faceUp = false) :
    leaveUps (l ++ [c]) = leaveUps l := by
  simp [leaveUps, List.countP_append, h]

theorem leaveUps_append_faceUp (l : List SetCard) (c : SetCard) (h : c.faceUp = true) :
    leaveUps (l ++ [c]) ≤ leaveUps l + c.card.leaveRes := by
  unfold Card.leaveRes
  split
  · simp only [leaveUps, List.countP_append, List.countP_singleton]
    split <;> omega
  · cases hc : c.card.leaveAbility.isSome <;> simp [leaveUps, List.countP_append, h, hc]

theorem leaveUps_eraseIdx {l : List SetCard} {i : Nat} {c : SetCard} (hc : l[i]? = some c)
    (hf : c.faceUp = false) : leaveUps (l.eraseIdx i) = leaveUps l := by
  induction l generalizing i with
  | nil => simp at hc
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      simp [leaveUps, hf]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hc
      have := ih hc
      simp only [leaveUps, List.eraseIdx_cons_succ, List.countP_cons] at this ⊢
      omega

theorem leaveUps_erase_le (l : List SetCard) (c : SetCard) : leaveUps (l.erase c) ≤ leaveUps l :=
  (List.erase_sublist).countP_le

/-- 只改变连着的怪兽这些的话（表示形式和卡不变），`leaveUps` 不变 -/
theorem leaveUps_map (l : List SetCard) (f : SetCard → SetCard)
    (hf : ∀ c, (f c).faceUp = c.faceUp ∧ (f c).card = c.card) : leaveUps (l.map f) = leaveUps l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [leaveUps, List.map_cons, List.countP_cons, (hf c).1, (hf c).2] at ih ⊢
    rw [ih]

/-- 有「从场上送去墓地时」诱发的效果的卡是魔法陷阱卡，发动时的效果都是「安全」的 -/
theorem Card.leaveAbility_kind {c : Card} (h : c.leaveAbility.isSome = true) :
    c.isMonster = false ∧ (∀ e, c.kind.effect? = some e → e.safe = true) ∧ ∀ e ∈ c.alt, e.safe = true := by
  unfold Card.leaveAbility at h
  unfold Card.isMonster
  cases hk : c.kind with
  | monster spec => simp [hk] at h
  | spell t e co a =>
    simp only [hk] at h
    cases hl : c.leaveFx with
    | none => simp [hl] at h
    | some f =>
      simp only [hl] at h
      split at h
      · rename_i hs
        simp only [Bool.and_eq_true, List.all_eq_true] at hs
        refine ⟨rfl, fun e' he' => ?_, fun e' he' => hs.2 e' he'⟩
        simp only [CardKind.effect?, Option.some.injEq] at he'
        exact he' ▸ hs.1
      · simp at h
  | trap t tr e co a =>
    simp only [hk] at h
    cases hl : c.leaveFx with
    | none => simp [hl] at h
    | some f =>
      simp only [hl] at h
      split at h
      · rename_i hs
        simp only [Bool.and_eq_true, List.all_eq_true] at hs
        refine ⟨rfl, fun e' he' => ?_, fun e' he' => hs.2 e' he'⟩
        simp only [CardKind.effect?, Option.some.injEq] at he'
        exact he' ▸ hs.1
      · simp at h

theorem Card.leaveRes_le (c : Card) : c.leaveRes ≤ 22 := by
  unfold Card.leaveRes
  split
  · exact Nat.le_refl _
  · exact Nat.le_trans (Bool.toNat_le _) (by decide)

/-- 「从场上送去墓地时」诱发的效果：最多 1 个，4 -/
theorem Card.leaveFires_le (c : Card) (who : Side) (u d : Bool) (x o : Bool := false) :
    pendWeight (c.leaveFires who u d x o) ≤ 4 * c.leaveAbility.isSome.toNat := by
  unfold Card.leaveFires
  split
  · rename_i f hf
    split
    · simp [pendWeight, Pend.weight, hf]
    · simp [pendWeight]
  · simp [pendWeight]

/-- 「从场上送去墓地时」诱发的效果用的是 `Card.leaveRes` 的 4 -/
theorem Card.leaveFires_weight (c : Card) (who : Side) (u d : Bool) :
    pendWeight (c.leaveFires who u d) ≤ 4 * c.leaveRes := by
  refine Nat.le_trans (c.leaveFires_le who u d) (Nat.mul_le_mul_left 4 ?_)
  unfold Card.leaveRes
  split
  · exact Nat.le_trans (Bool.toNat_le _) (by decide)
  · cases c.leaveAbility.isSome <;> simp

/-- 送去墓地的魔法与陷阱区的卡诱发的效果：表侧表示的卡用它留着的 4（`leaveUps`），盖放的卡用它自己的 86 里的 4 -/
theorem pendWeight_leaveFires (l : List SetCard) (who : Side) (d : Bool) (x : Bool := false) :
    pendWeight (l.flatMap fun c => c.card.leaveFires who c.faceUp d x c.attached.isSome) ≤
      4 * faceDowns l + 4 * leaveUps l := by
  induction l with
  | nil => simp [pendWeight, faceDowns, leaveUps]
  | cons c l ih =>
    have h1 := Card.leaveFires_le c.card who c.faceUp d x c.attached.isSome
    simp only [List.flatMap_cons, pendWeight_append, faceDowns, leaveUps, List.countP_cons] at ih ⊢
    cases hf : c.faceUp <;> cases hl : c.card.leaveAbility.isSome <;> simp_all <;> omega

/-- 有「从场上送去墓地时」诱发的效果的卡发动时选的效果（`Card.pick`）是「安全」的 -/
theorem Card.altEffect_mem {c : Card} {k : Nat} {e : Effect} (h : c.altEffect k = some e) : e ∈ c.alt := by
  unfold Card.altEffect at h
  split at h
  · cases h
  · exact List.mem_of_getElem? h

theorem Card.pick_safe_of_leave {c : Card} {t t' : Option Target} {e : Effect} (h : c.pick t = some (e, t'))
    (hl : c.leaveAbility.isSome = true) : e.safe = true := by
  obtain ⟨_, h1, h2⟩ := Card.leaveAbility_kind hl
  rcases Card.pick_cases h with ⟨he, _⟩ | ⟨k, hk, _⟩
  · exact h1 e he
  · exact h2 _ (Card.altEffect_mem hk)

theorem Card.leaveRes_monster {c : Card} (h : c.isMonster = true) : c.leaveRes = 0 := by
  cases hl : c.leaveAbility.isSome
  · simp [Card.leaveRes, hl, Card.hung, h]
  · simp [(Card.leaveAbility_kind hl).1] at h

/-! ## 魔法陷阱卡的数量 -/

theorem pickIdxs_nil {α : Type} : ∀ (l : List α) (b : Nat), pickIdxs [] l b = []
  | [], _ => rfl
  | _ :: xs, b => by simp [pickIdxs, pickIdxs_nil xs]

theorem dropIdxs_nil {α : Type} : ∀ (l : List α) (b : Nat), dropIdxs [] l b = l
  | [], _ => rfl
  | _ :: xs, b => by simp [dropIdxs, dropIdxs_nil xs]

/-- 编号已经小于当前位置的元素不会再被选到 -/
theorem pickIdxs_cons_lt {α : Type} (t : Nat) (rest : List Nat) : ∀ (l : List α) (b : Nat),
    t < b → pickIdxs (t :: rest) l b = pickIdxs rest l b
  | [], _, _ => rfl
  | _ :: xs, b, h => by
    have ih := pickIdxs_cons_lt t rest xs (b + 1) (by omega)
    have hne : b ≠ t := by omega
    simp [pickIdxs, ih, hne]

/-- 编号严格递增、都在范围里时，正好选出 `ts.length` 个元素 -/
theorem length_pickIdxs {α : Type} : ∀ (l : List α) (ts : List Nat) (b : Nat),
    strictlyIncreasing ts = true → (∀ t ∈ ts, b ≤ t ∧ t < b + l.length) →
    (pickIdxs ts l b).length = ts.length
  | [], [], _, _, _ => rfl
  | [], t :: _, _, _, h => by
    have := h t (by simp)
    simp at this
    omega
  | _ :: xs, [], b, _, _ => by simp [pickIdxs, pickIdxs_nil]
  | _ :: xs, t :: rest, b, hs, h => by
    obtain ⟨hs', hlt⟩ := strictlyIncreasing_cons hs
    have ht := h t (by simp)
    by_cases htb : t = b
    · subst htb
      have h1 : pickIdxs (t :: rest) xs (t + 1) = pickIdxs rest xs (t + 1) :=
        pickIdxs_cons_lt t rest xs (t + 1) (by omega)
      have ih := length_pickIdxs xs rest (t + 1) hs' (fun u hu => by
        have := hlt u hu
        have := h u (by simp [hu])
        simp only [List.length_cons] at this
        omega)
      simp [pickIdxs, h1, ih]
    · have hb : b ∉ t :: rest := by
        intro hm
        simp only [List.mem_cons] at hm
        rcases hm with h1 | h1
        · omega
        · have := hlt b h1
          omega
      have ih := length_pickIdxs xs (t :: rest) (b + 1) hs (fun u hu => by
        have := h u hu
        simp only [List.mem_cons] at hu
        simp only [List.length_cons] at this
        rcases hu with rfl | hu
        · omega
        · have := hlt u hu
          omega)
      simp [pickIdxs, hb, ih]

@[simp] theorem stCount_nil : stCount [] = 0 := rfl

theorem stCount_append (a b : List Card) : stCount (a ++ b) = stCount a + stCount b := by
  simp [stCount, List.countP_append]

theorem stCount_cons (c : Card) (l : List Card) :
    stCount (c :: l) = stCount l + (!c.isMonster).toNat := by
  cases h : c.isMonster <;> simp [stCount, h]

theorem stCount_le_length (l : List Card) : stCount l ≤ l.length := List.countP_le_length

@[simp] theorem stCount_map_reset (l : List Card) : stCount (l.map Card.reset) = stCount l := by
  simp [stCount, List.countP_map, Function.comp_def]

theorem stCount_erase_le (l : List Card) (c : Card) : stCount (l.erase c) ≤ stCount l :=
  List.erase_sublist.countP_le

theorem stCount_eraseIdx_le (l : List Card) (i : Nat) : stCount (l.eraseIdx i) ≤ stCount l :=
  (List.eraseIdx_sublist l i).countP_le

theorem stCount_take_drop (l : List Card) (n : Nat) :
    stCount (l.take n) + stCount (l.drop n) = stCount l := by
  rw [← stCount_append, List.take_append_drop]

/-- 第 `i` 张是 `c` 的话，拿走它之后魔法陷阱卡的数量少了 `c` 那一张 -/
theorem stCount_eraseIdx {l : List Card} {i : Nat} {c : Card} (hc : l[i]? = some c) :
    stCount (l.eraseIdx i) + (!c.isMonster).toNat = stCount l := by
  induction l generalizing i with
  | nil => simp at hc
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      simp [stCount_cons]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hc
      have := ih hc
      simp only [List.eraseIdx_cons_succ, stCount_cons] at this ⊢
      omega

/-- 有 `c` 的话，拿走一张 `c` 之后魔法陷阱卡的数量少了 `c` 那一张 -/
theorem stCount_erase {l : List Card} {c : Card} (hc : l.contains c = true) :
    stCount (l.erase c) + (!c.isMonster).toNat = stCount l := by
  induction l with
  | nil => simp at hc
  | cons x xs ih =>
    by_cases hx : x = c
    · subst hx
      simp [stCount_cons]
    · have hxc : (x == c) = false := by simpa using hx
      have hc' : xs.contains c = true := by
        simp only [List.contains_cons, Bool.or_eq_true] at hc
        rcases hc with h | h
        · simp only [beq_iff_eq] at h
          exact absurd h.symm (by simpa [eq_comm] using hx)
        · exact h
      have := ih hc'
      simp only [List.erase_cons, hxc, Bool.false_eq_true, ↓reduceIte, stCount_cons] at this ⊢
      omega

/-! ## 各种操作对预算的影响 -/

theorem State.modifyPlayer_core_eq (s : State) (side : Side) (f : Player → Player)
    (h : ∀ p, (f p).weight = p.weight) : (s.modifyPlayer side f).core = s.core := by
  cases side <;> simp [State.core, State.modifyPlayer, State.battleBudget, h]

/-- 记下「连击」怪兽（`State.markCombo`）不改变预算：潜力不看 `Monster.comboed` -/
theorem State.markCombo_core (s : State) : s.markCombo.core = s.core := by
  unfold State.markCombo
  split
  · refine State.modifyPlayer_core_eq _ _ _ (fun p => ?_)
    simp only [Player.weight]
    rw [potential_map_eq]
    intro m
    repeat' split
    all_goals rfl
  · rfl

theorem State.markCombo_eq (s : State) : ∃ ms, s.markCombo = { s with me := { s.me with monsters := ms } } := by
  unfold State.markCombo
  split
  · exact ⟨_, rfl⟩
  · exact ⟨s.me.monsters, rfl⟩

theorem State.markCombo_chain (s : State) : s.markCombo.chain = s.chain := by
  unfold State.markCombo
  split
  · rfl
  · rfl

/-- 「这张卡的效果」的例外只动誓约，预算不变 -/
theorem State.lift_core (s : State) (l : Link) : (s.lift l).core = s.core := by
  unfold State.lift
  split
  · exact State.modifyPlayer_core_eq _ _ _ (fun _ => rfl)
  · rfl

theorem State.unlift_core (t s : State) (l : Link) : (t.unlift s l).core = t.core := by
  unfold State.unlift
  split
  · exact State.modifyPlayer_core_eq _ _ _ (fun _ => rfl)
  · rfl

theorem State.modifyPlayer_core_sub (s : State) (side : Side) (f : Player → Player) (a : Nat)
    (h : (f (s.player side)).weight + a ≤ (s.player side).weight) : (s.modifyPlayer side f).core + a ≤ s.core := by
  cases side <;> simp only [State.core, State.modifyPlayer, State.player, State.battleBudget] at h ⊢ <;> omega

theorem State.modifyPlayer_core_le (s : State) (side : Side) (f : Player → Player)
    (h : ∀ p, (f p).weight ≤ p.weight) : (s.modifyPlayer side f).core ≤ s.core := by
  have := h s.me
  have := h s.opp
  cases side <;> simp only [State.core, State.modifyPlayer, State.battleBudget] <;> omega

theorem Player.put_weight (p : Player) (b : Bool) (cs : List Card) : (p.put b cs).weight = p.weight := by
  unfold Player.put
  split <;> rfl

theorem Player.bury_weight (p : Player) (cs : List Card) : (p.bury cs).weight = p.weight := rfl

theorem Player.draw_weight (p : Player) (n : Nat) : (p.draw n).weight = p.weight := by
  have := stCount_take_drop p.deck n
  simp only [Player.draw, Player.weight, List.length_append, List.length_take, List.length_drop,
    stCount_append]
  omega

/-- 卡组最上面的卡送去墓地：卡组变少，墓地的卡不计入预算，预算只会变少 -/
theorem Player.mill_weight (p : Player) (n : Nat) : (p.mill n).weight ≤ p.weight := by
  have := stCount_take_drop p.deck n
  simp only [Player.mill, Player.weight, List.length_drop]
  omega

/-- 金满之壶的结算：卡组多了 3 张怪兽卡（+246），用掉留着的 246 -/
theorem Player.refill_weight {p : Player} {gs us : List Nat} (hok : p.refillOk gs us = true)
    (hr : p.refilled = false) : (p.refill gs us).weight = p.weight := by
  simp only [Player.refillOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hgi, hga⟩, hui⟩, hua⟩, hlen⟩, hgp⟩, hup⟩ := hok
  have hg := length_pickIdxs p.grave gs 0 hgi fun t ht => ⟨Nat.zero_le _, by
    simpa using List.all_eq_true.1 hga t ht⟩
  have hu := length_pickIdxs p.extraUp us 0 hui fun t ht => ⟨Nat.zero_le _, by
    simpa using List.all_eq_true.1 hua t ht⟩
  have hst : ∀ l : List Card, l.all Card.isPendulum = true → stCount l = 0 := by
    intro l hl
    unfold stCount
    rw [List.countP_eq_zero]
    intro c hc
    have := List.all_eq_true.1 hl c hc
    unfold Card.isPendulum at this
    unfold Card.isMonster
    split at this <;> simp_all
  unfold Player.refill
  rw [Player.draw_weight]
  simp only [Player.weight, List.length_append, List.length_map, stCount_append, stCount_map_reset, hst _ hgp,
    hst _ hup, hr, Bool.not_false,
    Bool.not_true, Bool.toNat_true, Bool.toNat_false] at hg hu ⊢
  omega

theorem segoc_length (l : List Pend) : (segoc l).length = l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [segoc, List.length_append] at ih ⊢
    have h := p.rank_lt
    generalize hr : p.rank = r at h
    match r, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [hr]; omega

@[simp] theorem State.addPending_chain (s : State) (ps : List Pend) : (s.addPending ps).chain = s.chain := rfl

theorem State.addPending_core (s : State) (ps : List Pend) : (s.addPending ps).core = s.core + pendWeight ps := by
  simp only [State.addPending, State.core, pendWeight_segoc, pendWeight_append, State.battleBudget]
  omega

/-- 场上的魔法陷阱卡的效果逐个诱发（`State.notice`），对它们归纳 -/
theorem State.notice_ind {P : State → Prop} (s : State) (hs : List Happening) (h0 : P s)
    (h : ∀ t p, P t → P (t.noticeOne p)) : P (s.notice hs) := by
  unfold State.notice
  generalize hs.flatMap s.notices = ps
  induction ps generalizing s with
  | nil => exact h0
  | cons p ps ih => exact ih (s.noticeOne p) (h s p h0)

/-- 场上的魔法陷阱卡的一个效果诱发：用掉 1 次 `Player.effectsLeft`（-90），多一个诱发了的效果（+4） -/
theorem State.noticeOne_core (s : State) (p : Pend) : (s.noticeOne p).core ≤ s.core := by
  unfold State.noticeOne
  split
  · exact Nat.le_refl _
  · rename_i h
    rw [State.addPending_core, pendWeight_eq]
    cases hw : p.who <;> simp only [hw, State.player] at h <;>
      simp only [State.core, State.modifyPlayer, State.battleBudget, Player.weight, Player.spend, List.length_cons,
        List.length_nil] <;> omega

/-- 场上的魔法陷阱卡的效果诱发，预算不会增加 -/
theorem State.notice_core (s : State) (hs : List Happening) : (s.notice hs).core ≤ s.core :=
  State.notice_ind (P := fun t => t.core ≤ s.core) s hs (Nat.le_refl _) fun t p h =>
    Nat.le_trans (t.noticeOne_core p) h

theorem State.toGrave_core (s : State) (side : Side) (ms : List Monster) (b d : Bool) (why : Gone) :
    (s.toGrave side ms b d why).core =
      s.core + 4 * (if b then [] else ms.flatMap fun m => m.fires side (.toGrave (m.gone d why))).length := by
  unfold State.toGrave
  dsimp only
  rw [State.addPending_core,
    State.modifyPlayer_core_eq _ _ _ (fun p => (Player.bury_weight _ _).trans (Player.put_weight p _ _)),
    State.modifyPlayer_core_eq _ _ _ (fun p => (Player.bury_weight _ _).trans (Player.put_weight p _ _))]
  congr 1
  split
  · simp
  · exact pendWeight_toGrave side ms d why

theorem State.dropMonsters_core (s : State) (side : Side) (pred : Monster → Bool) (b : Bool) (g : Bool := false) :
    (s.dropMonsters side pred b g).core ≤ s.core := by
  unfold State.dropMonsters
  dsimp only
  rw [State.toGrave_core]
  have h := potential_filter_fires (s.player side).monsters pred
    (fun m => m.fires side (.toGrave (m.gone (!g) .sent))) (fun m => m.fires_toGrave_pot side _)
  have hb : (if b then ([] : List Pend) else ((s.player side).monsters.filter pred).flatMap
      fun m => m.fires side (.toGrave (m.gone (!g) .sent))).length ≤
      (((s.player side).monsters.filter pred).flatMap fun m => m.fires side (.toGrave (m.gone (!g) .sent))).length := by
    split <;> simp
  generalize (if b then ([] : List Pend) else ((s.player side).monsters.filter pred).flatMap
      fun m => m.fires side (.toGrave (m.gone (!g) .sent))) = ps at hb ⊢
  cases side <;> simp only [State.core, State.modifyPlayer, State.player, Player.weight, State.battleBudget] at h hb ⊢ <;> omega

/-- 魔法与陷阱区的卡离场：盖放的卡每张 -86，表侧表示的、有「从场上送去墓地时」诱发的效果的卡每张 -4，
诱发的效果每个 +4（`pendWeight_leaveFires`） -/
theorem State.dropSpellTraps_core (s : State) (side : Side) (pred : SetCard → Bool) (b d : Bool)
    (x : Bool := false) : (s.dropSpellTraps side pred b d x).core ≤ s.core := by
  unfold State.dropSpellTraps
  rw [State.addPending_core]
  have hp : pendWeight (if b then [] else ((s.player side).spellTraps.filter pred).flatMap fun c =>
      c.card.leaveFires side c.faceUp d x c.attached.isSome) ≤
        4 * faceDowns ((s.player side).spellTraps.filter pred) +
          4 * leaveUps ((s.player side).spellTraps.filter pred) := by
    split
    · simp [pendWeight]
    · exact pendWeight_leaveFires _ _ _ _
  have h1 : faceDowns ((s.player side).spellTraps.filter pred) +
      faceDowns ((s.player side).spellTraps.filter fun c => !pred c) = faceDowns (s.player side).spellTraps :=
    countP_filter_add _ _ _
  have h2 : leaveUps ((s.player side).spellTraps.filter pred) +
      leaveUps ((s.player side).spellTraps.filter fun c => !pred c) = leaveUps (s.player side).spellTraps :=
    countP_filter_add _ _ _
  have hw := State.modifyPlayer_core_sub s side (fun p =>
    { p with spellTraps := p.spellTraps.filter (fun c => !pred c) }.put b
      ((p.spellTraps.filter pred).map SetCard.card))
    (4 * faceDowns ((s.player side).spellTraps.filter pred) + 4 * leaveUps ((s.player side).spellTraps.filter pred))
    (by
      rw [Player.put_weight]
      simp only [Player.weight]
      omega)
  omega

theorem State.modifyPlayer_chain' (s : State) (side : Side) (f : Player → Player) :
    (s.modifyPlayer side f).chain = s.chain := by
  cases side <;> rfl

@[simp] theorem State.dropSpellTraps_chain (s : State) (side : Side) (pred : SetCard → Bool) (b d x : Bool) :
    (s.dropSpellTraps side pred b d x).chain = s.chain := by
  unfold State.dropSpellTraps
  rw [State.addPending_chain]
  cases side <;> rfl

@[simp] theorem State.detach_chain (s : State) (pred : SetCard → Bool) : (s.detach pred).chain = s.chain := by
  unfold State.detach
  rw [State.dropSpellTraps_chain, State.dropSpellTraps_chain]

theorem State.toGrave_chain' (s : State) (side : Side) (ms : List Monster) (b d : Bool) (why : Gone) :
    (s.toGrave side ms b d why).chain = s.chain := by
  unfold State.toGrave
  rw [State.addPending_chain]
  cases side <;> rfl

theorem State.removeMonsters_chain (s : State) (side : Side) (pred : Monster → Bool) (b g : Bool) :
    (s.removeMonsters side pred b g).chain = s.chain := by
  unfold State.removeMonsters State.dropMonsters
  dsimp only
  rw [State.detach_chain, State.toGrave_chain', State.modifyPlayer_chain']
  rfl

theorem State.binding_chain (s : State) (n : Nat) : (s.binding n).chain = s.chain := rfl

theorem State.binding_core (s : State) (n : Nat) : (s.binding n).core = s.core := rfl

theorem State.unseen_core (t s : State) : (t.unseen s).core = t.core := rfl

theorem State.forget_core (s : State) : s.forget.core = s.core := rfl

theorem State.removeSpellTraps_chain (s : State) (side : Side) (pred : SetCard → Bool) (b g : Bool) :
    (s.removeSpellTraps side pred b g).chain = s.chain := by
  unfold State.removeSpellTraps State.dropBound
  dsimp only
  rw [State.binding_chain, State.removeMonsters_chain, State.removeMonsters_chain, State.removeMonsters_chain,
    State.removeMonsters_chain, State.dropSpellTraps_chain]

theorem State.missTiming_chain (s : State) : s.missTiming.chain = s.chain := rfl

/-- 场上的卡看离场的怪兽（`State.mourn`）：连锁不变 -/
theorem State.mourn_chain (s : State) : s.mourn.chain = s.chain :=
  State.notice_ind (P := fun t => t.chain = s.chain) s _ rfl fun t p h => by
    unfold State.noticeOne
    split
    · exact h
    · rw [State.addPending_chain, State.modifyPlayer_chain']
      exact h

/-- 场上的卡看离场的怪兽（`State.mourn`）：预算不会增加 -/
theorem State.mourn_core (s : State) : s.mourn.core ≤ s.core := s.notice_core _

/-- 后半句之后（`State.mournFrom`）：预算不会增加 -/
theorem State.mournFrom_core (u t : State) (l : Link) : (u.mournFrom t l).core ≤ u.core := u.notice_core _

theorem State.releaseWith_chain (s : State) (ids : List Nat) (b : Bool) (off : SetCard → Bool) :
    (s.releaseWith ids b off).chain = s.chain := rfl

theorem State.detach_core (s : State) (pred : SetCard → Bool) : (s.detach pred).core ≤ s.core :=
  Nat.le_trans (State.dropSpellTraps_core _ _ _ _ _ _) (State.dropSpellTraps_core _ _ _ _ _ _)

/-- 活死人的呼声不再连着怪兽：盖放的卡的数量不变，预算不变 -/
theorem State.releaseWith_core (s : State) (ids : List Nat) (b : Bool) (off : SetCard → Bool) :
    (s.releaseWith ids b off).core = s.core := by
  unfold State.releaseWith
  have hf : ∀ (q : List SetCard) (f : SetCard → SetCard), (∀ c, (f c).faceUp = c.faceUp) →
      faceDowns (q.map f) = faceDowns q := by
    intro q f hf
    induction q with
    | nil => rfl
    | cons c q ih => simp only [faceDowns, List.map_cons, List.countP_cons, hf] at ih ⊢; rw [ih]
  have hw : ∀ p : Player,
      ({ p with spellTraps := p.spellTraps.map fun c => c.release ids b (off c) } : Player).weight =
        p.weight := by
    intro p
    have h1 : ∀ c : SetCard, (c.release ids b (off c)).faceUp = c.faceUp ∧ (c.release ids b (off c)).card = c.card := by
      intro c
      unfold SetCard.release
      split <;> exact ⟨rfl, rfl⟩
    simp only [Player.weight]
    rw [hf _ _ (fun c => (h1 c).1), leaveUps_map _ _ h1]
  rw [State.modifyPlayer_core_eq _ _ _ hw, State.modifyPlayer_core_eq _ _ _ hw]

theorem State.release_core (s : State) (ids : List Nat) (b : Bool) : (s.release ids b).core = s.core :=
  State.releaseWith_core s ids b s.auraOff

theorem State.removeMonsters_core (s : State) (side : Side) (pred : Monster → Bool) (b : Bool)
    (g : Bool := false) : (s.removeMonsters side pred b g).core ≤ s.core :=
  Nat.le_trans (State.detach_core _ _)
    (Nat.le_trans (State.dropMonsters_core _ _ _ _ _) (Nat.le_of_eq (State.release_core _ _ _)))

/-- 离场的怪兽每只至少让预算减少 4（它自己的 4；「战斗破坏对方怪兽时」的效果诱发用的是它） -/
theorem State.dropMonsters_core_lt (s : State) (side : Side) (pred : Monster → Bool) (b : Bool) (g : Bool := false) :
    (s.dropMonsters side pred b g).core + 4 * ((s.player side).monsters.filter pred).length ≤ s.core := by
  unfold State.dropMonsters
  dsimp only
  rw [State.toGrave_core]
  have h := potential_filter_fires_base (s.player side).monsters pred
    (fun m => m.fires side (.toGrave (m.gone (!g) .sent))) (fun m => m.fires_toGrave_pot_base side _)
  have hb : (if b then ([] : List Pend) else ((s.player side).monsters.filter pred).flatMap
      fun m => m.fires side (.toGrave (m.gone (!g) .sent))).length ≤
      (((s.player side).monsters.filter pred).flatMap fun m => m.fires side (.toGrave (m.gone (!g) .sent))).length := by
    split <;> simp
  generalize (if b then ([] : List Pend) else ((s.player side).monsters.filter pred).flatMap
      fun m => m.fires side (.toGrave (m.gone (!g) .sent))) = ps at hb ⊢
  cases side <;> simp only [State.core, State.modifyPlayer, State.player, Player.weight, State.battleBudget] at h hb ⊢ <;> omega

theorem State.releaseWith_monsters (s : State) (ids : List Nat) (b : Bool) (off : SetCard → Bool) (side : Side) :
    ((s.releaseWith ids b off).player side).monsters = (s.player side).monsters := by
  unfold State.releaseWith
  cases side <;> rfl

theorem State.release_monsters (s : State) (ids : List Nat) (b : Bool) (side : Side) :
    ((s.release ids b).player side).monsters = (s.player side).monsters :=
  State.releaseWith_monsters s ids b s.auraOff side

theorem State.removeMonsters_core_lt (s : State) (side : Side) (pred : Monster → Bool) (b : Bool)
    (g : Bool := false) :
    (s.removeMonsters side pred b g).core + 4 * ((s.player side).monsters.filter pred).length ≤ s.core := by
  have h2 := State.dropMonsters_core_lt (s.release (((s.player side).monsters.filter pred).map Monster.id) (b || g))
    side pred b g
  rw [State.release_monsters, State.release_core] at h2
  have h1 := State.detach_core ((s.release (((s.player side).monsters.filter pred).map Monster.id)
    (b || g)).dropMonsters side pred b g) (SetCard.attachedTo (((s.player side).monsters.filter pred).map Monster.id))
  unfold State.removeMonsters
  dsimp only
  omega


theorem State.destroyFaceUp_core (s : State) (id : Nat) (src : Option Source) :
    (s.destroyFaceUp id src).core ≤ s.core :=
  Nat.le_trans (State.removeMonsters_core _ _ _ _) (State.removeMonsters_core _ _ _ _)

theorem State.dropBound_core (s : State) (gone : List SetCard) : (s.dropBound gone).core ≤ s.core := by
  unfold State.dropBound
  dsimp only
  rw [State.binding_core]
  exact Nat.le_trans (State.removeMonsters_core _ _ _ _) (Nat.le_trans (State.removeMonsters_core _ _ _ _)
    (Nat.le_trans (State.removeMonsters_core _ _ _ _) (State.removeMonsters_core _ _ _ _)))

theorem State.removeSpellTraps_core (s : State) (side : Side) (pred : SetCard → Bool) (b : Bool)
    (g : Bool := false) : (s.removeSpellTraps side pred b g).core ≤ s.core := by
  unfold State.removeSpellTraps
  exact Nat.le_trans (State.dropBound_core _ _) (State.dropSpellTraps_core _ _ _ _ _)

/-! ### 回到手卡 -/

theorem length_filter_add_filter_not {α : Type} (l : List α) (q : α → Bool) :
    (l.filter q).length + (l.filter (fun c => !q c)).length = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => cases h : q c <;> simp [h] <;> omega

theorem stCount_filter_le (l : List Card) (q : Card → Bool) : stCount (l.filter q) ≤ stCount l :=
  List.filter_sublist.countP_le

/-- 卡回到手卡（额外卡组的怪兽卡回到额外卡组）：每张 82，魔法陷阱卡再加 4 -/
theorem Player.takeBack_weight (p : Player) (cs : List Card) :
    (p.takeBack cs).weight ≤ p.weight + 82 * cs.length + 4 * stCount cs := by
  have h1 := length_filter_add_filter_not cs (fun c => c.isExtra)
  have h2 := stCount_filter_le cs (fun c => !c.isExtra)
  simp only [Player.takeBack, Player.weight, List.length_append, stCount_append, List.length_map,
    stCount_map_reset] at h1 ⊢
  omega

/-- 一张卡加入手卡（回到额外卡组）：82，魔法陷阱卡 86 -/
theorem Player.takeBack_single (p : Player) (c : Card) :
    (p.takeBack [c.reset]).weight ≤ p.weight + (82 + 4 * (!c.isMonster).toNat) := by
  have h := Player.takeBack_weight p [c.reset]
  simp only [List.length_singleton, stCount_cons, stCount_nil, Card.isMonster_reset] at h
  omega

theorem stCount_reverse (l : List Card) : stCount l.reverse = stCount l := List.countP_reverse

/-- 卡回到卡组（额外卡组）：每张 82，魔法陷阱卡再加 4 -/
theorem Player.sink_weight (p : Player) (cs : List Card) :
    (p.sink cs).weight ≤ p.weight + 82 * cs.length + 4 * stCount cs := by
  have h1 := length_filter_add_filter_not cs (fun c => c.isExtra)
  have h2 := stCount_filter_le cs (fun c => !c.isExtra)
  simp only [Player.sink, Player.weight, List.length_append, stCount_append, List.length_reverse, stCount_reverse,
    List.length_map, stCount_map_reset] at h1 ⊢
  omega

/-- 卡放到卡组最上面（额外卡组）：和 `Player.sink_weight` 一样 -/
theorem Player.stackTop_weight (p : Player) (cs : List Card) :
    (p.stackTop cs).weight ≤ p.weight + 82 * cs.length + 4 * stCount cs := by
  have h1 := length_filter_add_filter_not cs (fun c => c.isExtra)
  have h2 := stCount_filter_le cs (fun c => !c.isExtra)
  simp only [Player.stackTop, Player.weight, List.length_append, stCount_append, List.length_map,
    stCount_map_reset] at h1 ⊢
  omega

/-- 选出来的不会比编号多 -/
theorem length_pickIdxs_le {α : Type} (idxs : List Nat) : ∀ (l : List α) (b : Nat),
    (pickIdxs idxs l b).length ≤ idxs.countP (fun i => decide (b ≤ i))
  | [], _ => Nat.zero_le _
  | x :: xs, b => by
    have ih := length_pickIdxs_le idxs xs (b + 1)
    have hle : idxs.countP (fun i => decide (b + 1 ≤ i)) ≤ idxs.countP (fun i => decide (b ≤ i)) :=
      List.countP_mono_left fun i _ h => by
        simp only [decide_eq_true_eq] at h ⊢
        omega
    simp only [pickIdxs]
    split
    · rename_i hb
      have hlt : idxs.countP (fun i => decide (b + 1 ≤ i)) + 1 ≤ idxs.countP (fun i => decide (b ≤ i)) := by
        clear ih hle
        induction idxs with
        | nil => cases hb
        | cons y ys ihy =>
          simp only [List.countP_cons]
          by_cases hy : y = b
          · subst hy
            have : ys.countP (fun i => decide (y + 1 ≤ i)) ≤ ys.countP (fun i => decide (y ≤ i)) :=
              List.countP_mono_left fun i _ h => by
                simp only [decide_eq_true_eq] at h ⊢
                omega
            simp only [Nat.le_refl, decide_true, ↓reduceIte, decide_eq_true_eq]
            split <;> omega
          · have hb' : b ∈ ys := by
              rcases List.mem_cons.1 hb with h | h
              · exact absurd h.symm hy
              · exact h
            have := ihy hb'
            simp only [decide_eq_true_eq]
            split <;> split <;> omega
      simp only [List.length_cons]
      omega
    · omega

/-- 墓地的几张卡离开墓地：除外的话预算不变，加入手卡、回到卡组（额外卡组）每张最多 86 -/
theorem Player.liftGrave_weight (p : Player) (to : GraveTo) (gs : List Nat) :
    (p.liftGrave to gs).weight ≤ p.weight + 86 * gs.length ∧
      (to = .banish → (p.liftGrave to gs).weight = p.weight) := by
  have h1 := Nat.le_trans (length_pickIdxs_le gs p.grave 0) List.countP_le_length
  have h2 := stCount_le_length (pickIdxs gs p.grave)
  unfold Player.liftGrave
  cases to with
  | banish => exact ⟨Nat.le_add_right _ _, fun _ => rfl⟩
  | hand =>
    refine ⟨?_, fun h => nomatch h⟩
    have h := Player.takeBack_weight ({ p with grave := dropIdxs gs p.grave } : Player)
      ((pickIdxs gs p.grave).map Card.reset)
    rw [stCount_map_reset, List.length_map] at h
    have hw : ({ p with grave := dropIdxs gs p.grave } : Player).weight = p.weight := rfl
    dsimp only at h ⊢
    omega
  | deck =>
    refine ⟨?_, fun h => nomatch h⟩
    have h := Player.sink_weight ({ p with grave := dropIdxs gs p.grave } : Player) (pickIdxs gs p.grave)
    have hw : ({ p with grave := dropIdxs gs p.grave } : Player).weight = p.weight := rfl
    dsimp only at h ⊢
    omega
  | top =>
    refine ⟨?_, fun h => nomatch h⟩
    have h := Player.stackTop_weight ({ p with grave := dropIdxs gs p.grave } : Player) (pickIdxs gs p.grave)
    have hw : ({ p with grave := dropIdxs gs p.grave } : Player).weight = p.weight := rfl
    dsimp only at h ⊢
    omega

theorem stCount_map_toCard (ms : List Monster) : stCount (ms.map Monster.toCard) = 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [List.map_cons, stCount_cons, ih]; rfl

theorem State.modifyPlayer_core_add (s : State) (side : Side) (f : Player → Player) (a : Nat)
    (h : (f (s.player side)).weight ≤ (s.player side).weight + a) : (s.modifyPlayer side f).core ≤ s.core + a := by
  cases side <;> simp only [State.core, State.modifyPlayer, State.player, State.battleBudget] at h ⊢ <;> omega

/-- 卡回到手卡或者卡组：每张 82，魔法陷阱卡再加 4 -/
theorem Player.back_weight (p : Player) (to : Home) (cs : List Card) :
    (p.back to cs).weight ≤ p.weight + 82 * cs.length + 4 * stCount cs := by
  cases to with
  | hand => exact Player.takeBack_weight p cs
  | deck => exact Player.sink_weight p cs
  | top => exact Player.stackTop_weight p cs

theorem State.modifyPlayer_back_core (t : State) (sd : Side) (to : Home) (l : List Monster) (mats : List Card) :
    (t.modifyPlayer sd fun p => (p.back to (l.map Monster.toCard)).bury mats).core ≤ t.core + 82 * l.length := by
  apply State.modifyPlayer_core_add
  simp only [Player.bury_weight]
  refine Nat.le_trans (Player.back_weight _ _ _) ?_
  rw [stCount_map_toCard, List.length_map]
  omega

/-- 怪兽回到手卡（卡组）：每只 82（超量素材送去墓地，不算预算） -/
theorem State.toHand_core (s : State) (side : Side) (ms : List Monster) (to : Home := .hand) :
    (s.toHand side ms to).core ≤ s.core + 82 * ms.length := by
  unfold State.toHand
  dsimp only
  have hlen := length_filter_add_filter_not (ms.filter (!·.token)) (fun m => m.foreign)
  have hle := List.length_filter_le (fun m : Monster => !m.token) ms
  refine Nat.le_trans (State.modifyPlayer_back_core _ _ _ _ _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (State.modifyPlayer_back_core _ _ _ _ _) _) ?_
  omega

theorem potential_erase_le (l : List Monster) (m : Monster) : potential (l.erase m) ≤ potential l := by
  induction l with
  | nil => simp [potential]
  | cons x xs ih =>
    rw [List.erase_cons]
    split
    · rw [potential_cons]; omega
    · rw [potential_cons, potential_cons]; omega

/-- 一只怪兽回到手卡（卡组）：预算最多增加 82（手卡多了一张，怪兽的潜力没有了） -/
theorem State.bounceMonster_core (s : State) (side : Side) (m : Monster) (to : Home := .hand) :
    (s.bounceMonster side m to).core ≤ s.core + 82 := by
  unfold State.bounceMonster
  refine Nat.le_trans (State.detach_core _ _) ?_
  have h1 := State.toHand_core ((s.release [m.id] true).modifyPlayer side fun p =>
    { p with monsters := p.monsters.erase m }) side [m] to
  have h2 : ((s.release [m.id] true).modifyPlayer side fun p =>
      { p with monsters := p.monsters.erase m }).core ≤ s.core := by
    rw [← State.release_core s [m.id] true]
    apply State.modifyPlayer_core_le
    intro p
    simp only [Player.weight]
    have := potential_erase_le p.monsters m
    omega
  simp only [List.length_singleton] at h1
  omega

theorem faceDowns_erase {l : List SetCard} {c : SetCard} (h : c ∈ l) :
    faceDowns (l.erase c) + (!c.faceUp).toNat = faceDowns l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.erase_cons]
    split
    · rename_i hx
      have hx' : x = c := beq_iff_eq.1 hx
      subst hx'
      cases hf : x.faceUp <;> simp [faceDowns, hf]
    · rename_i hx
      have hc : c ∈ xs := by
        rcases List.mem_cons.1 h with h | h
        · subst h; simp at hx
        · exact h
      have := ih hc
      simp only [faceDowns, List.countP_cons] at this ⊢
      omega

theorem State.modifyPlayer_core_at (s : State) (side : Side) (f : Player → Player) (a : Nat)
    (h : (f (s.player side)).weight ≤ (s.player side).weight + a) : (s.modifyPlayer side f).core ≤ s.core + a :=
  State.modifyPlayer_core_add s side f a h

/-- 魔法与陷阱区的一张卡回到手卡（卡组）：盖放的卡预算不变，表侧表示的卡最多增加 86 -/
theorem State.bounceSpellTrap_core (s : State) (side : Side) (c : SetCard) (hc : c ∈ (s.player side).spellTraps)
    (to : Home := .hand) : (s.bounceSpellTrap side c to).core ≤ s.core + 86 * c.faceUp.toNat := by
  unfold State.bounceSpellTrap
  have ht : (s.modifyPlayer side fun p => { p with spellTraps := p.spellTraps.erase c }.back to [c.card]).core ≤
      s.core + 86 * c.faceUp.toNat := by
    apply State.modifyPlayer_core_add
    have h1 := faceDowns_erase hc
    have h2 := Player.back_weight { (s.player side) with spellTraps := (s.player side).spellTraps.erase c }
      to [c.card]
    have h3 : stCount [c.card] ≤ 1 := stCount_le_length _
    have h4 := leaveUps_erase_le (s.player side).spellTraps c
    simp only [Player.weight, List.length_singleton] at h2 ⊢
    cases hf : c.faceUp <;> simp only [hf, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] at h1 ⊢ <;>
      omega
  exact Nat.le_trans (State.dropBound_core _ _) ht

/-- 盖放的卡全部回到手卡：盖放的卡和手卡一样每张 82（魔法陷阱卡加 4），预算不增加 -/
theorem State.bounceSets_core (s : State) (side : Side) : (s.bounceSets side).core ≤ s.core := by
  unfold State.bounceSets
  apply State.modifyPlayer_core_le
  intro p
  refine Nat.le_trans (Player.takeBack_weight _ _) ?_
  have h2 := stCount_le_length ((p.spellTraps.filter fun c => !c.faceUp).map SetCard.card)
  have h3 : (p.spellTraps.filter fun c => !c.faceUp).length = faceDowns p.spellTraps := by
    simp [faceDowns, List.countP_eq_length_filter]
  have h4 : faceDowns (p.spellTraps.filter SetCard.faceUp) = 0 := by
    simp [faceDowns, List.countP_eq_zero]
  have h5 : leaveUps (p.spellTraps.filter SetCard.faceUp) ≤ leaveUps p.spellTraps :=
    List.filter_sublist.countP_le
  simp only [Player.weight, List.length_map] at h2 ⊢
  omega

theorem State.core_bounceSets {s : State} {side : Side} {k : Nat} (h : s.core ≤ k) : (s.bounceSets side).core ≤ k :=
  Nat.le_trans (State.bounceSets_core s side) h

/-- 让场上的卡回到手卡的效果的结算：预算最多增加 `Effect.growth` -/
theorem State.bounce_core (s : State) (who : Side) (f : FieldFilter) (to : Home) (r : Option Ref)
    (src : Option Source) : (s.resolve who (.bounce f to) r src).core ≤ s.core + (Effect.bounce f to).growth := by
  cases r with
  | none => simp only [State.resolve]; omega
  | some ref =>
    cases ref with
    | monster id =>
      simp only [State.resolve]
      split
      · rename_i m _ hm
        have hg := List.find?_some hm
        simp only [Bool.and_eq_true] at hg
        refine Nat.le_trans (State.bounceMonster_core _ _ _ _) ?_
        simp only [Effect.growth, hg.1.2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        split <;> omega
      · rename_i m _ hm
        have hg := List.find?_some hm
        simp only [Bool.and_eq_true] at hg
        refine Nat.le_trans (State.bounceMonster_core _ _ _ _) ?_
        simp only [Effect.growth, hg.1.2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        split <;> omega
      · omega
    | spellTrap id =>
      simp only [State.resolve]
      have key : ∀ (side : Side) (c : SetCard), (s.player side).spellTraps.find?
          (fun c => c.id == id && f.spellTraps && (if c.faceUp = true then f.faceUp else f.faceDown)) = some c →
          (s.bounceSpellTrap side c to).core ≤ s.core + (Effect.bounce f to).growth := by
        intro side c hm
        have hg := List.find?_some hm
        have hmem := List.mem_of_find?_eq_some hm
        simp only [Bool.and_eq_true] at hg
        refine Nat.le_trans (State.bounceSpellTrap_core _ _ _ hmem _) ?_
        cases hf : c.faceUp
        · simp
        · simp only [hf, ↓reduceIte] at hg
          simp [Effect.growth, hg.1.2, hg.2]
      split
      · rename_i c _ hm; exact key _ _ hm
      · rename_i c _ hm; exact key _ _ hm
      · omega
    | _ => simp only [State.resolve]; omega

theorem State.updateMonster_core (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (hf : ∀ m, (f m).pot = m.pot) : (s.updateMonster side id f).core = s.core := by
  unfold State.updateMonster
  apply State.modifyPlayer_core_eq
  intro p
  simp only [Player.weight]
  rw [potential_map_eq]
  intro m
  split
  · exact hf m
  · rfl

/-- 改动好几只怪兽（`State.updateMonsters`，攻击力下降这些）：势能不变的话预算不变 -/
theorem State.updateMonsters_core (s : State) (side : Side) (pred : Monster → Bool) (f : Monster → Monster)
    (hf : ∀ m, (f m).pot = m.pot) : (s.updateMonsters side pred f).core = s.core := by
  unfold State.updateMonsters
  apply State.modifyPlayer_core_eq
  intro p
  simp only [Player.weight]
  rw [potential_map_eq]
  intro m
  split
  · exact hf m
  · rfl

theorem State.updateMonster_core_le (s : State) (side : Side) (id : Nat) (f : Monster → Monster)
    (hf : ∀ m, (f m).pot ≤ m.pot) : (s.updateMonster side id f).core ≤ s.core := by
  unfold State.updateMonster
  apply State.modifyPlayer_core_le
  intro p
  have := potential_map_le (fun m => if m.id == id then f m else m)
    (fun m => by split; exact hf m; exact Nat.le_refl _) p.monsters
  simp only [Player.weight]
  omega

theorem State.hurt_core (s : State) (side : Side) (b : Attack) (n : Nat) :
    (s.hurt side b n).core = s.core := by
  unfold State.hurt
  split
  · rfl
  · exact State.modifyPlayer_core_eq _ _ _ (fun _ => rfl)

theorem State.battleDestroy_core (s : State) (side : Side) (id foe : Nat) :
    (s.battleDestroy side id foe).core ≤ s.core := by
  unfold State.battleDestroy
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.le_of_eq (State.updateMonster_core _ _ _ _ (fun _ => rfl))
    · exact Nat.le_trans (State.removeMonsters_core _ _ _ _)
        (Nat.le_of_eq (State.updateMonster_core _ _ _ _ (fun _ => rfl)))

theorem State.updateMonsters_core_le (s : State) (side : Side) (pred : Monster → Bool) (f : Monster → Monster)
    (hf : ∀ m, (f m).pot ≤ m.pot) : (s.updateMonsters side pred f).core ≤ s.core := by
  unfold State.updateMonsters
  apply State.modifyPlayer_core_le
  intro p
  have := potential_map_le (fun m => if pred m then f m else m)
    (fun m => by split; exact hf m; exact Nat.le_refl _) p.monsters
  simp only [Player.weight]
  omega

/-- 真的被战斗破坏的话（`State.battleKills`），离场的怪兽至少让预算减少 4 -/
theorem State.battleDestroy_core_kill {s : State} {side : Side} {id foe : Nat}
    (h : s.battleKills side id foe = true) : (s.battleDestroy side id foe).core + 4 ≤ s.core := by
  unfold State.battleKills at h
  cases hp : s.protects side id with
  | true => simp [hp] at h
  | false =>
    cases hm : (s.player side).monster? id with
    | none => simp [hp, hm] at h
    | some m =>
      simp only [hp, hm, Bool.not_false, Bool.true_and, Option.isNone_iff_eq_none] at h
      have hmem : m ∈ (s.player side).monsters := List.mem_of_find?_eq_some hm
      have hid : m.id = id := by simpa using List.find?_some hm
      unfold State.battleDestroy
      simp only [hp, hm, Option.bind_some, h, Bool.false_eq_true, ↓reduceIte]
      have hr := State.removeMonsters_core_lt (s.updateMonster side id fun m => { m with byBattle := true }) side
        (·.id == id) false
      have hu := State.updateMonster_core s side id (fun m => { m with byBattle := true }) (fun _ => rfl)
      have hc : 0 < (((s.updateMonster side id fun m => { m with byBattle := true }).player side).monsters.filter
          (·.id == id)).length := by
        apply List.length_pos_of_mem (a := { m with byBattle := true })
        rw [List.mem_filter]
        refine ⟨?_, by simp [hid]⟩
        cases side <;> simp only [State.updateMonster, State.modifyPlayer, State.player] at hmem ⊢ <;>
          exact List.mem_map.2 ⟨m, hmem, by simp [hid]⟩
      omega

/-- 「战斗破坏对方怪兽时」的效果诱发：最多 4，用的是被破坏的怪兽留下的 4 -/
theorem State.destroying_core (s : State) (kill : Bool) (side : Side) (m foe : Monster) :
    (s.destroying kill side m foe).core ≤ s.core + 4 * kill.toNat := by
  unfold State.destroying
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    refine Nat.le_trans (State.notice_core _ _) ?_
    rw [State.addPending_core, pendWeight_eq, List.length_map]
    have := m.fires_length side (.destroysByBattle foe.goesToGrave)
    have h2 := List.length_filter_le (s.beats side m foe) (m.fires side (.destroysByBattle foe.goesToGrave))
    simp only [h.1, Bool.toNat_true]
    omega
  · omega

theorem State.battleDestroy_core_toNat (s : State) (side : Side) (id foe : Nat) :
    (s.battleDestroy side id foe).core + 4 * (s.battleKills side id foe).toNat ≤ s.core := by
  cases hk : s.battleKills side id foe
  · simpa using State.battleDestroy_core s side id foe
  · simpa using State.battleDestroy_core_kill hk

/-- 翻开怪兽：反转效果诱发，用的是它留着的预算 -/
theorem State.flipTo_core (s : State) (side : Side) (id : Nat) (pos : Position) (hp : pos ≠ .faceDown)
    (q : Bool := false) : (s.flipTo side id pos q).core ≤ s.core := by
  unfold State.flipTo
  cases hm : (s.player side).monster? id with
  | none => exact Nat.le_refl _
  | some m =>
    simp only
    have hmem : m ∈ (s.player side).monsters := List.mem_of_find?_eq_some hm
    have hid : m.id = id := by simpa using List.find?_some hm
    let g := fun (x : Monster) => if x.id == id then x.turn pos else x
    have hg : ∀ x, (g x).pot ≤ x.pot := by
      intro x
      simp only [g]
      split
      · exact x.pos_pot pos hp
      · exact Nat.le_refl _
    have hgm : g m = m.turn pos := by simp [g, hid]
    have key : ∀ k, (m.turn pos).pot + k ≤ m.pot →
        (s.updateMonster side id (·.turn pos)).core + k ≤ s.core := by
      intro k hk
      have := potential_map_le_mem g hg hmem (k := k) (by rw [hgm]; exact hk)
      cases side <;>
        simp only [g, State.updateMonster, State.modifyPlayer, State.core, State.player, Player.weight,
          State.battleBudget] at this ⊢ <;> omega
    split
    · rename_i hfd
      have hfd : m.pos = .faceDown := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hfd
        exact hfd.1
      rw [State.addPending_core, pendWeight_eq]
      exact key _ (m.flip_pot side pos hfd hp)
    · exact Nat.le_trans (Nat.le_add_right _ 0) (key 0 (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _))
        (m.pos_pot pos hp)))

/-- 给与对方战斗伤害的怪兽的效果诱发（`State.dealing`）：最多 4，用的是这次攻击留着的 -/
theorem State.dealing_core (s : State) (side : Side) (id : Nat) (d : Bool) (n : Nat) :
    (s.dealing side id d n).core ≤ s.core + 4 := by
  unfold State.dealing
  split
  · rename_i m _
    dsimp only
    split
    · omega
    · rw [State.addPending_core, pendWeight_eq, List.length_map]
      have := m.fires_length side (.battleDamage d)
      omega
  · omega

/-- 受到战斗伤害（`State.hurtBy`）：基本分以外只有诱发的效果 -/
theorem State.hurtBy_core (s : State) (side : Side) (b : Attack) (n id : Nat) (d : Bool) :
    (s.hurtBy side b n id d).core ≤ s.core + 4 := by
  unfold State.hurtBy
  simp only
  split
  · refine Nat.le_trans (State.notice_core _ _) ?_
    have := State.dealing_core (s.hurt side b n) side.other id d n
    have := State.hurt_core s side b n
    omega
  · have := State.hurt_core s side b n
    omega

/-- 改变第一只怪兽：潜力最多增加 `k` 的话，预算最多增加 `k` -/
theorem State.updateFirst_core (s : State) (side : Side) (id : Nat) (f : Monster → Monster) (k : Nat)
    (hf : ∀ m, (f m).pot ≤ m.pot + k) : (s.updateFirst side id f).core ≤ s.core + k := by
  unfold State.updateFirst
  split
  · rename_i i _
    have := potential_updateAt_le f k hf (s.player side).monsters i
    cases side <;>
      simp only [State.modifyPlayer, State.core, State.player, Player.weight, State.battleBudget] at this ⊢ <;>
      omega
  · omega

/-- 改变表示形式的效果只会变成表侧表示 -/
theorem PosMap.apply_ne {p : PosMap} {x pos : Position} (h : p.apply x = some pos) : pos ≠ .faceDown := by
  obtain ⟨a, d, w⟩ := p
  rcases w with _ | ⟨_ | _⟩ <;> cases a <;> cases d <;> cases x <;> simp [PosMap.apply] at h <;> subst h <;> decide

/-- `State.reposAt` 是一次（或者零次）翻成表侧表示的 `State.flipTo` -/
theorem State.reposAt_induct (P : State → Prop) (s : State) (p : PosMap) (side : Side) (id : Nat) (h0 : P s)
    (h : ∀ pos, pos ≠ .faceDown → P (s.flipTo side id pos p.quiet)) : P (s.reposAt p side id) := by
  unfold State.reposAt
  split
  · split
    · exact h0
    · split
      · exact h _ (PosMap.apply_ne ‹_›)
      · exact h0
  · exact h0

/-- `State.reposAll` 是一连串翻成表侧表示的 `State.flipTo` -/
theorem State.reposAll_induct (P : State → Prop) (s : State) (p : PosMap) (side : Side) (h0 : P s)
    (h : ∀ t id pos, P t → pos ≠ .faceDown → P (t.flipTo side id pos p.quiet))
    (hit : Monster → Bool := fun _ => true) : P (s.reposAll p side hit) := by
  unfold State.reposAll
  generalize ((s.player side).monsters.filter hit).map (·.id) = l
  induction l generalizing s with
  | nil => exact h0
  | cons id l ih =>
    exact ih _ (State.reposAt_induct P s p side id h0 fun pos hp => h s id pos h0 hp)

/-- 改变表示形式：预算不会增加 -/
theorem State.reposAt_core (s : State) (p : PosMap) (side : Side) (id : Nat) : (s.reposAt p side id).core ≤ s.core :=
  State.reposAt_induct (fun t => t.core ≤ s.core) s p side id (Nat.le_refl _)
    fun _ hp => State.flipTo_core _ _ _ _ hp _

theorem State.reposAll_core (s : State) (p : PosMap) (side : Side) (hit : Monster → Bool := fun _ => true) :
    (s.reposAll p side hit).core ≤ s.core :=
  State.reposAll_induct (fun t => t.core ≤ s.core) s p side (Nat.le_refl _)
    (fun _ _ _ h hp => Nat.le_trans (State.flipTo_core _ _ _ _ hp _) h) hit

/-! 下面这些引理的形式都是「`s.core ≤ k` 推出 `(操作 s).core ≤ k`」，
用来把 `(f (g s)).core ≤ s.core + k` 这样的目标一层层拆开（`core_le`）。 -/

theorem State.core_modifyPlayer {s : State} {side : Side} {f : Player → Player} {k : Nat}
    (hf : ∀ p, (f p).weight = p.weight) (h : s.core ≤ k) : (s.modifyPlayer side f).core ≤ k := by
  rw [State.modifyPlayer_core_eq _ _ _ hf]
  exact h

theorem State.core_flipTo {s : State} {side : Side} {id : Nat} {pos : Position} {k : Nat} {q : Bool}
    (hp : pos ≠ .faceDown) (h : s.core ≤ k) : (s.flipTo side id pos q).core ≤ k :=
  Nat.le_trans (State.flipTo_core _ _ _ _ hp _) h

theorem State.core_reposAt {s : State} {p : PosMap} {side : Side} {id : Nat} {k : Nat} (h : s.core ≤ k) :
    (s.reposAt p side id).core ≤ k :=
  Nat.le_trans (State.reposAt_core _ _ _ _) h

theorem State.core_reposAll {s : State} {p : PosMap} {side : Side} {hit : Monster → Bool} {k : Nat} (h : s.core ≤ k) :
    (s.reposAll p side hit).core ≤ k :=
  Nat.le_trans (State.reposAll_core _ _ _ _) h

theorem State.core_removeMonsters {s : State} {side : Side} {pred : Monster → Bool} {b g : Bool}
    {k : Nat} (h : s.core ≤ k) : (s.removeMonsters side pred b g).core ≤ k :=
  Nat.le_trans (State.removeMonsters_core _ _ _ _ _) h

theorem State.core_removeSpellTraps {s : State} {side : Side} {pred : SetCard → Bool} {b g : Bool}
    {k : Nat} (h : s.core ≤ k) : (s.removeSpellTraps side pred b g).core ≤ k :=
  Nat.le_trans (State.removeSpellTraps_core _ _ _ _ _) h

theorem State.core_detach {s : State} {pred : SetCard → Bool} {k : Nat} (h : s.core ≤ k) :
    (s.detach pred).core ≤ k :=
  Nat.le_trans (State.detach_core _ _) h

theorem State.core_updateMonster {s : State} {side : Side} {id : Nat} {f : Monster → Monster}
    {k : Nat} (hf : ∀ m, (f m).pot = m.pot) (h : s.core ≤ k) :
    (s.updateMonster side id f).core ≤ k := by
  rw [State.updateMonster_core _ _ _ _ hf]
  exact h

theorem State.core_updateMonsters {s : State} {side : Side} {pred : Monster → Bool} {f : Monster → Monster}
    {k : Nat} (hf : ∀ m, (f m).pot = m.pot) (h : s.core ≤ k) :
    (s.updateMonsters side pred f).core ≤ k := by
  rw [State.updateMonsters_core _ _ _ _ hf]
  exact h

theorem State.core_updateMonster_le {s : State} {side : Side} {id : Nat} {f : Monster → Monster}
    {k : Nat} (hf : ∀ m, (f m).pot ≤ m.pot) (h : s.core ≤ k) :
    (s.updateMonster side id f).core ≤ k :=
  Nat.le_trans (State.updateMonster_core_le _ _ _ _ hf) h

theorem State.core_hurt {s : State} {side : Side} {b : Attack} {n k : Nat} (h : s.core ≤ k) :
    (s.hurt side b n).core ≤ k := by
  rw [State.hurt_core]
  exact h

theorem State.core_battleDestroy {s : State} {side : Side} {id foe k : Nat} (h : s.core ≤ k) :
    (s.battleDestroy side id foe).core ≤ k :=
  Nat.le_trans (State.battleDestroy_core _ _ _ _) h

/-- 错过时点：诱发了的效果变少 -/
theorem State.missTiming_core (s : State) : s.missTiming.core ≤ s.core := by
  have := pendWeight_filter_le s.pending (fun p => !p.misses)
  simp only [State.missTiming, State.core, State.battleBudget]
  omega

theorem State.core_missTiming {s : State} {k : Nat} (h : s.core ≤ k) : s.missTiming.core ≤ k :=
  Nat.le_trans (State.missTiming_core s) h

/-- 不受效果影响（`Monster.exempted`）不改变潜力 -/
theorem Monster.exempted_pot (who : Side) (i : Option Immune) (m : Monster) :
    (Monster.exempted who i m).pot = m.pot := by
  cases i <;> rfl

/-- 记下到什么时候为止（`Monster.ebbing`）、到时候变化消失（`Monster.settled`）不改变潜力 -/
theorem Monster.ebbing_pot (m : Monster) (t : Option Until) (a d : Nat) (own : Bool) :
    (m.ebbing t a d own).pot = m.pot := by
  cases t <;> rfl

theorem Monster.settled_pot (m : Monster) (u : Until) : (m.settled u).pot = m.pot := by
  unfold Monster.settled
  split <;> rfl

theorem Monster.lifted_pot (m : Monster) (up dfn own : Bool) (n : Nat) (t : Option Until) :
    (m.lifted up dfn own n t).pot = m.pot := by
  unfold Monster.lifted
  dsimp only
  rw [Monster.ebbing_pot]
  rfl

/-- 攻击力、守备力上升或下降，效果无效（禁忌的圣杯），不受效果影响（禁忌的圣枪）：潜力不变多 -/
theorem State.pump_pot_le (who : Side) (p : Pump) (k : Nat) (m : Monster) :
    (m.pumped who p k).pot ≤ m.pot := by
  unfold Monster.pumped
  split
  · rw [Monster.exempted_pot]
    refine Nat.le_trans (Monster.negateIf_pot_le _ _) (Nat.le_of_eq ?_)
    split
    · rw [Monster.ebbing_pot]
      rfl
    · rfl
  · split <;> exact Nat.le_refl _

/-- 这张卡自己的攻击力变化（`Effect.grow`）不改变潜力 -/
theorem Monster.grown_pot (g : Grow) (k : Nat) (m : Monster) : (m.grown g k).pot = m.pot := by
  unfold Monster.grown
  dsimp only
  split
  · rw [Monster.ebbing_pot]
    rfl
  · rfl

/-- 全部攻击力变化（`Effect.raise`）不改变潜力 -/
theorem Monster.raised_pot (r : Raise) (k : Nat) (m : Monster) : (m.raised r k).pot = m.pot := by
  unfold Monster.raised
  dsimp only
  split <;> rfl

/-- 攻击力·守备力变成某个数值（`Effect.setStat`）不改变潜力 -/
theorem State.setVals_pot (s : State) (side : Side) (z : SetStat) (m : Monster) :
    (s.setVals side z m).pot = m.pot := by
  unfold State.setVals
  dsimp only
  split
  · rfl
  · rfl
  · rfl
  · cases z.dfn <;> rfl
  · split
    · split <;> rfl
    · rfl
  · rfl
  · rfl
  · cases z.atk <;> cases z.dfn <;> rfl

/-- 等级变化（`Monster.relevel`）、攻击力另外的上升（`Monster.plus`）不改变潜力 -/
theorem Monster.relevel_pot (m : Monster) (o : Option LvOp) (own : Bool) : (m.relevel o own).pot = m.pot := by
  unfold Monster.relevel
  split <;> rfl

theorem Monster.plus_pot (m : Monster) (n : Nat) (own : Bool) : (m.plus n own).pot = m.pot := rfl

/-- 不能改变表示形式了（`Monster.posChanged`）：潜力不变多 -/
theorem Monster.noTurn_pot_le (m : Monster) (b : Bool) :
    ({ m with posChanged := m.posChanged || b } : Monster).pot ≤ m.pot := by
  have h : ({ m with posChanged := m.posChanged || b } : Monster).reserve ≤ m.reserve := by
    unfold Monster.reserve
    dsimp only
    cases m.spec.trigger with
    | none => exact Nat.le_refl _
    | some t =>
      dsimp only
      cases t.when with
      | flipSummoned => cases m.posChanged <;> cases b <;> cases m.summoned <;> simp
      | summoned f | spSummoned _ f => cases f <;> exact Nat.le_refl _
      | _ => exact Nat.le_refl _
  have hs : (if (m.summoned || (m.posChanged || b)) = true then 0 else 4) ≤
      if (m.summoned || m.posChanged) = true then 0 else 4 := by
    cases m.posChanged <;> cases b <;> cases m.summoned <;> simp
  unfold Monster.pot
  have ho : ({ m with posChanged := m.posChanged || b } : Monster).onceReserve = m.onceReserve := rfl
  rw [ho]
  dsimp only
  omega

/-- 连带的「效果无效」「不能改变表示形式」这些：潜力不变多 -/
theorem State.setMon_pot_le (s : State) (who side : Side) (z : SetStat) (m : Monster) :
    (s.setMon who side z m).pot ≤ m.pot := by
  unfold State.setMon
  split
  · refine Nat.le_trans (Monster.negateIf_pot_le _ _) ?_
    rw [← State.setVals_pot s side z m, ← Monster.plus_pot (s.setVals side z m) z.plus z.own,
      ← Monster.relevel_pot ((s.setVals side z m).plus z.plus z.own) (z.lv.bind LvVal.op?) z.own]
    exact Monster.noTurn_pot_le _ z.noTurn
  · exact Nat.le_refl _

/-- 发动的怪兽自己的攻击力变成对象的、上升对象失去的（`State.setSelf`）不改变潜力 -/
theorem State.setSelf_pot (s : State) (side : Side) (z : SetStat) (m x : Monster) :
    (s.setSelf side z m x).pot = x.pot := by
  unfold State.setSelf
  dsimp only
  split
  · rfl
  · split
    · rw [Monster.relevel_pot]
      repeat' split
      all_goals first | rfl | exact Monster.lifted_pot _ _ _ _ _ _
    · exact Monster.lifted_pot _ _ _ _ _ _

/-- 两只怪兽的等级都变成合计（`State.setBoth`）不改变预算 -/
theorem State.setBoth_core (s : State) (z : SetStat) (t : Nat) (m : Monster) (x : Nat) :
    (s.setBoth z t m x).core = s.core := by
  unfold State.setBoth
  split
  · split
    · dsimp only
      rw [State.updateMonster_core _ _ _ _ (fun a => Monster.relevel_pot a _ _),
        State.updateMonster_core _ _ _ _ (fun a => Monster.relevel_pot a _ _),
        State.updateMonster_core _ _ _ _ (fun a => Monster.relevel_pot a _ _),
        State.updateMonster_core _ _ _ _ (fun a => Monster.relevel_pot a _ _)]
    · rfl
  · rfl

/-- 换成进行中的攻击 `b`：预算里只有这次攻击留着的变了 -/
theorem State.setBattle_core (t : State) (b : Attack) :
    ({ t with battle := some b } : State).core + t.battleBudget = t.core + b.step.weight := by
  simp only [State.core, State.battleBudget]
  omega

/-- 攻击力·守备力的变化（`Monster.stats`）不改变潜力 -/
theorem Monster.stats_pot (m v : Monster) (ws : List Ward) (xs : List (Side × Immune)) :
    (m.stats v ws xs).pot = m.pot := rfl

/-- 这次战斗 `who` 一方不受战斗伤害（`Attack.becalm`）：这次攻击留着的预算不变 -/
theorem Attack.becalm_step (b : Attack) (who : Side) : (b.becalm who).step = b.step := by cases who <;> rfl

/-- 双方的怪兽不会被这次战斗破坏、自己不受战斗伤害（`State.truce`）：战斗进行到哪一步不变 -/
theorem State.truce_step (s : State) (who : Side) (b : Attack) (x : Option Source) :
    (s.truce who b x).step = b.step := by
  cases who <;> rfl

/-- 伤害步骤里对战斗的怪兽的效果（`State.brawl`）：预算不变 -/
theorem State.brawl_core (s : State) (who : Side) (z : SetStat) (k : Fight) (src : Option Source) :
    (s.brawl who z k src).core = s.core := by
  unfold State.brawl
  dsimp only
  generalize (if k.foe = true then who.other else who) = side
  split
  · rename_i b m hb _
    have hs : s.battleBudget = b.step.weight := by simp only [State.battleBudget, hb]
    split
    · simp only [State.core, State.battleBudget, hb, State.truce_step]
    split
    · rfl
    · split
      · simp only [State.core, State.battleBudget, hb]
      · refine (State.updateMonster_core _ _ _ _ fun y => Monster.stats_pot y _ _ _).trans ?_
        have := State.setBattle_core s
          { b.settle m.id z.atk z.dfn with guards := if k.safe = true then m.id :: b.guards else b.guards }
        simp only [Attack.settle] at this ⊢
        omega
  · rfl

/-- 两边都不超过 `n` 的话，按条件选一边也不超过 -/
theorem State.core_ite {b : Bool} {t u : State} {n : Nat} (hu : u.core ≤ n) (ht : t.core ≤ n) :
    (if b = true then u else t).core ≤ n := by
  cases b
  · exact ht
  · exact hu

/-- 「攻击力变成……」（`Effect.setStat`）结算时预算不会增加 -/
theorem State.applySet_core (s : State) (who : Side) (z : SetStat) (r : Option Ref) (src : Option Source) :
    (s.applySet who z r src).core ≤ s.core := by
  have hs : ∀ (t : State) (side : Side) (p : Monster → Bool),
      (t.updateMonsters side p (s.setMon who side z)).core ≤ t.core := fun t side p =>
    State.updateMonsters_core_le _ _ _ _ (fun m => State.setMon_pot_le s who side z m)
  unfold State.applySet
  split
  · rename_i mine opp f _ _
    dsimp only
    have h1 := State.core_ite (b := mine) (hs s who (s.reach src who (f.matches who who))) (Nat.le_refl s.core)
    generalize (if mine = true then _ else s) = t at h1 ⊢
    have h2 := State.core_ite (b := opp)
      (Nat.le_trans (hs t who.other (s.reach src who.other (f.matches who who.other))) h1) h1
    generalize (if opp = true then _ else t) = u at h2 ⊢
    refine State.core_ite ?_ h2
    have h3 := State.core_ite (b := mine) (Nat.le_trans (State.reposAll_core u { atk := true } who
      (s.cower who (s.reach src who (f.matches who who)))) h2) h2
    generalize (if mine = true then _ else u) = v at h3 ⊢
    exact State.core_ite (Nat.le_trans (State.reposAll_core _ _ _ _) h3) h3
  · exact Nat.le_of_eq (State.brawl_core _ _ _ _ _)
  · exact Nat.le_trans (hs _ _ _) (hs _ _ _)
  · exact Nat.le_trans (State.updateMonster_core_le _ _ _ _ (fun m => State.setMon_pot_le _ _ _ _ m))
      (State.updateMonster_core_le _ _ _ _ (fun m => State.setMon_pot_le _ _ _ _ m))
  · rename_i t x _ _ _
    split
    · rename_i side m _
      split
      · exact Nat.le_of_eq (State.setBoth_core _ _ _ _ _)
      split
      · dsimp only
        have h1 : (if z.copy then s else
            s.updateMonster side t (s.setMon who side { z with own := z.own && t == x })).core ≤ s.core := by
          split
          · exact Nat.le_refl _
          · exact State.updateMonster_core_le _ _ _ _ (fun m => State.setMon_pot_le _ _ _ _ m)
        split
        · rw [State.updateMonster_core _ _ _ _ (fun x => State.setSelf_pot _ _ _ _ x),
            State.updateMonster_core _ _ _ _ (fun x => State.setSelf_pot _ _ _ _ x)]
          exact h1
        · exact h1
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- 攻击力变化的结算（`State.pumpAt`）：预算不会增加 -/
theorem State.pumpAt_core (s : State) (who : Side) (p : Pump) (id : Nat) : (s.pumpAt who p id).core ≤ s.core := by
  unfold State.pumpAt
  dsimp only
  exact State.core_modifyPlayer (fun _ => rfl) (State.core_updateMonster_le (fun m => State.pump_pot_le _ _ _ m)
    (State.core_updateMonster_le (fun m => State.pump_pot_le _ _ _ m) (Nat.le_refl _)))

/-- 效果无效、去了墓地也无效（`State.dull`）：预算不变 -/
theorem State.dull_core (s : State) (side : Side) (id : Nat) (bar : Bool) : (s.dull side id bar).core = s.core :=
  (show (s.dull side id bar).core = (s.updateMonster side id (·.dullBy bar)).core from rfl).trans
    (State.updateMonster_core _ _ _ _ fun _ => rfl)

/-- 这次战斗的战斗伤害的变化（`State.tax`）：预算不变 -/
theorem State.tax_core (s : State) (who : Side) (t : Option Toll) : (s.tax who t).core = s.core := by
  unfold State.tax State.core State.battleBudget
  cases s.battle <;> rfl

/-- 流星之指套拳士（`State.duel`）：预算不会增加 -/
theorem State.duel_core (s : State) (who : Side) (x : Option Source) (t : Toll) (id : Nat) :
    (s.duel who x t id).core ≤ s.core := by
  unfold State.duel
  split
  · rename_i b m hb _
    split
    · exact Nat.le_refl _
    · dsimp only
      have h : ∀ (c : Bool), (if c = true then s else
          { s with battle := some { b with guards := m.id :: b.guards, tolls := b.tolls ++ [(who, t)] } }).core
            = s.core := by
        intro c
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, State.core, State.battleBudget, hb]
        · rfl
      split
      · rw [State.dull_core]
        exact Nat.le_trans (State.updateMonster_core_le _ _ _ _ Monster.negate_pot_le) (Nat.le_of_eq (h _))
      · exact Nat.le_of_eq (h _)
  · exact Nat.le_refl _

/-- 对和它战斗的对方怪兽做的事（`State.foeDoes`）：不是回到手卡·卡组的话预算不会增加（别的见 `State.foeDo_core`） -/
theorem State.foeDoes_core (s : State) (who : Side) (x : Option Source) (k : FoeDo) (id : Nat)
    (h : k.count = 0) : (s.foeDoes who x k id).core ≤ s.core := by
  cases k with
  | back to self hid => simp [FoeDo.count] at h
  | tire => exact State.reposAll_core _ _ _ _
  | mute =>
    simp only [State.foeDoes]
    split
    · rw [State.dull_core]
      exact State.updateMonster_core_le _ _ _ _ Monster.negate_pot_le
    · exact Nat.le_refl _
  | duel t => exact State.duel_core s who x t id
  | sting => exact State.core_modifyPlayer (fun _ => rfl) (Nat.le_refl _)

/-- 因为规则送去墓地（`State.ruled`）只改离场的记录，不改变预算 -/
theorem State.core_ruled {s : State} {n k : Nat} (h : s.core ≤ k) : (s.ruled n).core ≤ k := h

/-- 把 `(f (g s)).core ≤ s.core + k` 这样的目标一层层拆开 -/
syntax "core_le" : tactic
macro_rules
  | `(tactic| core_le) => `(tactic| (
    repeat (first
      | with_reducible exact Nat.le_refl _
      | with_reducible exact Nat.le_add_right _ _
      | with_reducible refine State.core_modifyPlayer (fun p => by
          first
            | with_reducible exact Player.draw_weight p _ | with_reducible exact Player.put_weight p _ _
            | with_unfolding_all rfl) ?_
      | with_reducible refine State.core_flipTo (by decide) ?_
      | with_reducible refine State.core_reposAt ?_
      | with_reducible refine State.core_reposAll ?_
      | with_reducible refine State.core_removeMonsters ?_
      | with_reducible refine State.core_removeSpellTraps ?_
      | with_reducible refine State.core_detach ?_
      | with_reducible refine State.core_updateMonster (fun m => by
          with_unfolding_all first | rfl | (split <;> (try split) <;> rfl) | (dsimp only; split <;> (try split) <;> rfl)) ?_
      | with_reducible refine State.core_updateMonsters (fun m => by with_unfolding_all rfl) ?_
      | with_reducible refine State.core_hurt ?_
      | with_reducible refine State.core_missTiming ?_
      | with_reducible refine State.core_ruled ?_
      | with_reducible refine State.core_battleDestroy ?_)))

/-- 特殊召唤一只这回合上场的怪兽（记下这回合特殊召唤过）：预算最多增加 78 -/
theorem State.addMonster_core {how : SpHow} (s : State) (side : Side) (m : Monster) (h : m.summoned = true)
    (hx : m.xyzMats = []) :
    (s.modifyPlayer side fun p =>
      { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }).core ≤ s.core + 78 := by
  have := m.pot_summoned h
  rw [hx] at this
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at this
  cases side <;>
    simp only [State.core, State.modifyPlayer, State.battleBudget, Player.weight, potential] <;>
      simp <;> omega

theorem State.core_endAttack {s : State} {ph : Phase} {k : Nat} (hph : ph.rank ≤ s.phase.rank)
    (h : s.core ≤ k) : ({ s with battle := none, phase := ph } : State).core ≤ k := by
  have : ({ s with battle := none, phase := ph } : State).core ≤ s.core := by
    simp only [State.core, State.battleBudget]
    omega
  omega

/-- 场上怪兽的变化到时候消失（`Player.settled`、`State.lull`）不改变预算，也不改变窗口、连锁这些 -/
theorem Player.settled_weight (p : Player) (u : Until) : (p.settled u).weight = p.weight := by
  have h := potential_map_eq p.monsters (·.settled u) (fun m => m.settled_pot u)
  simp only [Player.weight, Player.settled] at h ⊢
  omega

/-- 战斗阶段结束（`State.endBattlePhase`）：怪兽只是变成表侧守备表示（势能不会变多），阶段变成主要阶段 2 -/
theorem State.endBattlePhase_core (s : State) : s.endBattlePhase.core + 3 * s.phase.rank ≤ s.core := by
  have h := potential_map_le (fun m => if m.spec.defAtBattleEnd && m.battled && m.pos == .attack then
      ({ m with pos := .defense } : Monster) else m)
    (fun m => by
      split
      · exact m.pos_pot .defense (by decide)
      · exact Nat.le_refl _) s.me.monsters
  simp only [State.endBattlePhase, State.modifyPlayer, State.core, Player.settled_weight, State.battleBudget,
    Phase.rank]
  simp only [Player.weight] at h ⊢
  omega

theorem State.lull_core (s : State) : s.lull.core ≤ s.core := by
  unfold State.lull
  split
  · have := State.endBattlePhase_core s
    omega
  · split
    · rw [State.modifyPlayer_core_eq _ _ _ (fun p => p.settled_weight _),
        State.modifyPlayer_core_eq _ _ _ (fun p => p.settled_weight _)]
      exact Nat.le_refl _
    · exact Nat.le_refl _

theorem State.lull_same (s : State) : s.lull.window = s.window ∧ s.lull.chain = s.chain ∧ s.lull.battle = s.battle ∧
    s.lull.pending = s.pending ∧ s.lull.resolving = s.resolving ∧ s.lull.passes = s.passes := by
  unfold State.lull
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem State.lull_budget (s : State) : s.lull.budget ≤ s.budget := by
  obtain ⟨h1, h2, -, h4, h6, h7⟩ := s.lull_same
  have h := s.lull_core
  simp only [State.budget, State.windowBudget, h1, h2, h4, h6, h7]
  omega

theorem State.core_nextId {s : State} {n k : Nat} (h : s.core ≤ k) :
    ({ s with nextId := n } : State).core ≤ k := h

/-- 记下离开墓地的卡（`State.noteGrave`）不影响预算 -/
theorem State.core_noteGrave {s : State} {side : Side} {gs : List Nat} {k : Nat} (h : s.core ≤ k) :
    (s.noteGrave side gs).core ≤ k := h

/-- 墓地的几张卡一起除外（`State.exile`）：墓地、除外的卡不算预算；加入手卡、回到卡组的话每张最多 86 -/
theorem State.exile_core (s : State) (side : Side) (xs : List (Nat × Card)) (to : GraveTo) :
    (s.exile side xs to).core ≤ s.core + 86 * xs.length ∧ (to = .banish → (s.exile side xs to).core ≤ s.core) := by
  obtain ⟨h1, h2⟩ := Player.liftGrave_weight (s.player side) to (s.stillIn side xs)
  have h3 : (s.stillIn side xs).length ≤ xs.length := List.length_filterMap_le _ _
  constructor
  · refine State.core_noteGrave (Nat.le_trans (State.modifyPlayer_core_add _ _ _ _ h1) ?_)
    omega
  · intro h
    exact State.core_noteGrave (State.modifyPlayer_core_add _ _ _ 0 (Nat.le_of_eq (h2 h)))

/-- 处理双方墓地的几张对象（`State.sendGraves`）：除外不增加预算，加入手卡、回到卡组每张最多 86，合计最多 `Graves.most` 张 -/
theorem State.sendGraves_core (s : State) (g : Graves) (xs ys : List (Nat × Card)) :
    (s.sendGraves g xs ys).core ≤ s.core + (Effect.graves g).growth := by
  unfold State.sendGraves
  split
  · exact Nat.le_add_right _ _
  · obtain ⟨h1, h2⟩ := s.exile_core .mine (xs.take g.most) g.to
    obtain ⟨h3, h4⟩ := (s.exile .mine (xs.take g.most) g.to).exile_core .opp (ys.take (g.most - xs.length)) g.to
    simp only [Effect.growth]
    split
    · rename_i hb
      simp only [Graves.light, Bool.and_eq_true, beq_iff_eq] at hb
      exact Nat.le_trans (h4 hb.1.1) (h2 hb.1.1)
    · simp only [List.length_take] at h1 h3
      refine Nat.le_trans h3 ?_
      omega

theorem State.core_addMonster {how : SpHow} {s : State} {side : Side} {m : Monster} {k : Nat}
    (hm : m.summoned = true) (hx : m.xyzMats = []) (h : s.core ≤ k) :
    (s.modifyPlayer side fun p =>
      { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }).core ≤ k + 78 := by
  have := State.addMonster_core (how := how) s side m hm hx
  omega

theorem State.core_nextId_eq (s : State) (n : Nat) : ({ s with nextId := n } : State).core = s.core := rfl

theorem State.nextId_chain (s : State) (n : Nat) : ({ s with nextId := n } : State).chain = s.chain := rfl

theorem State.noteGrave_core (s : State) (side : Side) (gs : List Nat) : (s.noteGrave side gs).core = s.core := rfl

theorem State.noteBan_core (s : State) (side : Side) (gs : List Nat) : (s.noteBan side gs).core = s.core := rfl

theorem State.noteOut_core (s : State) (who : Side) (x : Riser) (j : Nat) : (s.noteOut who x j).core = s.core := by
  unfold State.noteOut
  split <;> rfl

/-- 特殊召唤一只这回合上场的表侧表示的怪兽（记下这回合特殊召唤过），它「特殊召唤成功时」的效果诱发：
预算最多增加 78 -/
theorem State.spSummon_core {how : SpHow} (s : State) (side : Side) (m : Monster) (h : m.summoned = true)
    (hp : m.pos ≠ .faceDown) (hx : m.xyzMats = []) :
    (s.modifyPlayer side fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }).core +
      pendWeight (m.fires side (.specialSummon how)) ≤ s.core + 78 := by
  have := m.spSummon_pot (how := how) side h hp
  rw [hx] at this
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at this
  cases side <;>
    simp only [State.core, State.modifyPlayer, State.battleBudget, Player.weight, potential] <;>
      simp <;> omega

/-- 效果特殊召唤一只怪兽，表侧、里侧表示都可以（里侧表示的不诱发，`Monster.spFires`）：预算最多增加 78 -/
theorem State.core_spCall {s t : State} {side : Side} {m : Monster} {k : Nat}
    (hm : m.summoned = true) (hx : m.xyzMats = [])
    (ht : t.core = (s.modifyPlayer side fun p =>
      { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .effect⟩] }).core)
    (h : s.core ≤ k) : (t.addPending (m.spFires side)).core ≤ k + 78 := by
  have := m.spFires_pot side hm hx
  have h2 : (s.modifyPlayer side fun p =>
      { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .effect⟩] }).core =
      s.core + m.pot := by
    cases side <;> simp only [State.core, State.modifyPlayer, State.battleBudget, Player.weight, potential] <;>
      simp <;> omega
  rw [State.addPending_core, ht, h2]
  omega

theorem State.core_spSummon {how : SpHow} {s t : State} {side : Side} {m : Monster} {k : Nat}
    (hm : m.summoned = true) (hp : m.pos ≠ .faceDown) (hx : m.xyzMats = [])
    (ht : t.core = (s.modifyPlayer side fun p =>
      { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }).core) (h : s.core ≤ k) :
    (t.addPending (m.fires side (.specialSummon how))).core ≤ k + 78 := by
  have := State.spSummon_core (how := how) s side m hm hp hx
  rw [State.addPending_core, ht]
  omega

/-- 列表里有 `c` 的话，删掉一张 `c` 之后少一张 -/
theorem length_erase_of_contains {l : List Card} {c : Card} (h : l.contains c = true) :
    (l.erase c).length + 1 = l.length := by
  have hm : c ∈ l := by simpa using h
  have := List.length_erase_of_mem hm
  have := List.length_pos_of_mem hm
  omega

/-- 从卡组、手卡特殊召唤：卡离开卡组或手卡（-82），怪兽最多 +78，预算不增加；
从墓地特殊召唤（只有效果写着可以从墓地的时候）：墓地的卡不计入预算，怪兽最多 +78 -/
theorem State.summonCard_core (s : State) (who : Side) (fd : SummonFrom) (f : CardFilter) (pos : Option Position)
    (r : Option Ref) (src : Option Source) : (s.resolve who (.summonCard fd f pos) r src).core ≤
      s.core + (if fd.fromGrave then 78 else 0) := by
  rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fromDeck, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
      ⟨gi, gc, gd⟩ <;>
    simp only [State.resolve] <;> try exact Nat.le_add_right _ _
  rotate_left
  · split
    · rename_i c' spec hg hk
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        simp only [hcond.1.1, ↓reduceIte]
        have hg : (s.modifyPlayer who fun p => { p with grave := p.grave.eraseIdx gi }).core = s.core := by
          cases who <;> rfl
        exact State.core_spCall (s := s.modifyPlayer who fun p => { p with grave := p.grave.eraseIdx gi })
          (by simp) (by simp)
          (by rw [State.noteGrave_core, State.core_nextId_eq]; cases who <;> rfl)
          (Nat.le_of_eq hg)
      · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  split
  · rename_i spec hk
    have hm := Monster.spFires_pot (Monster.negateIf fd.negate <| Monster.doze
      ({ id := s.nextId, name := c.name, spec := spec, series := c.series,
         pos := fd.posOf pos d, summoned := true, limit := fd.limit, outcast := fd.out,
         improper := fd.ritual && !c.proper, immunes := (fd.immune.map (who, ·)).toList,
         sp := some (if fromDeck then .deck else .hand) } : Monster)) who (by simp) (by simp)
    have hs1 := stCount_erase_le (s.player who).deck c
    have hs2 := stCount_erase_le (s.player who).hand c
    cases fromDeck <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;> split <;>
      (try exact Nat.le_refl _) <;>
      rename_i hc <;> simp only [Bool.and_eq_true] at hc <;> have he := length_erase_of_contains hc.1 <;>
      rw [State.addPending_core, State.core_nextId_eq] <;>
      generalize pendWeight _ = w at hm ⊢ <;> cases who <;>
      simp only [State.core, State.modifyPlayer, State.player, Player.weight, potential_append,
        State.battleBudget] at he hm hs1 hs2 ⊢ <;>
      simp only [potential, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hm ⊢ <;> omega
  · exact Nat.le_refl _

/-- 检索：卡从卡组到手卡，预算不变（魔法陷阱卡在卡组、手卡里的额外的 4 跟着走）；
从墓地加入手卡（只有效果写着可以从墓地的时候）：墓地的卡不计入预算，手卡多一张卡，怪兽卡 +82，魔法陷阱卡 +86
（条件只选怪兽的话不会选到，`Effect.growth`） -/
theorem State.search_core (s : State) (who : Side) (f : CardFilter) (lock g : Bool) (r : Option Ref)
    (src : Option Source) :
    (s.resolve who (.search f lock g) r src).core ≤ s.core + (Effect.search f lock g).growth := by
  rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
      ⟨gi, gc, gd⟩ <;>
    simp only [State.resolve] <;> try exact Nat.le_add_right _ _
  · refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    split
    · rename_i hc
      have he := length_erase_of_contains hc
      have hs := stCount_erase hc
      cases who <;>
        simp only [State.core, State.modifyPlayer, State.player, Player.weight, State.battleBudget,
          List.length_append, List.length_cons, List.length_nil, stCount_append, stCount_cons,
          stCount_nil] at he hs ⊢ <;>
        omega
    · exact Nat.le_refl _
  · split
    · split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨hg, -⟩, hm⟩ := hcond
        have hw : 82 + 4 * (!gc.isMonster).toNat ≤ (Effect.search f lock g).growth := by
          subst hg
          simp only [Effect.growth]
          cases hc : gc.isMonster <;> cases hs : f.sort == .monster <;> simp_all
        exact State.core_noteGrave (State.modifyPlayer_core_add _ _ _ _
          (Nat.le_trans (Player.takeBack_single _ _) (Nat.add_le_add_left hw _)))
      · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _

/-- 从卡组送去墓地：卡离开卡组（-82，魔法陷阱卡再 -4），墓地的卡不计入预算，预算只会变少 -/
theorem State.dump_core (s : State) (who : Side) (f : CardFilter) (r : Option Ref) (src : Option Source) :
    (s.resolve who (.dump f) r src).core ≤ s.core := by
  rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
      ⟨gi, gc, gd⟩ <;>
    simp only [State.resolve] <;> try exact Nat.le_refl _
  split
  · rename_i hc
    have he := length_erase_of_contains hc
    have hs := stCount_erase hc
    cases who <;>
      simp only [State.core, State.modifyPlayer, State.player, Player.weight, State.battleBudget] at he hs ⊢ <;>
      omega
  · exact Nat.le_refl _

/-- 对方从自己的卡组选 1 张卡送去墓地（`Effect.foeDump`）：同 `State.dump_core` -/
theorem State.foeDump_core (s : State) (who : Side) (f : CardFilter) (need : Bool) (r : Option Ref)
    (src : Option Source) : (s.resolve who (.foeDump f need) r src).core ≤ s.core := by
  rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
      ⟨gi, gc, gd⟩ <;>
    simp only [State.resolve] <;> try exact Nat.le_refl _
  split
  · rename_i hc
    have he := length_erase_of_contains hc
    have hs := stCount_erase hc
    cases who <;>
      simp only [State.core, State.modifyPlayer, State.player, Side.other, Player.weight, State.battleBudget]
        at he hs ⊢ <;>
      omega
  · exact Nat.le_refl _

/-- 从卡组最上面送去墓地（`Effect.mill`）：双方的卡组变少，墓地的卡不计入预算，预算只会变少 -/
theorem State.mill_core (s : State) (who : Side) (mine opp : Nat) (need : Bool) (r : Option Ref) (src : Option Source) :
    (s.resolve who (.mill mine opp need) r src).core ≤ s.core := by
  simp only [State.resolve]
  exact Nat.le_trans (State.modifyPlayer_core_le _ _ _ fun p => Player.mill_weight p _)
    (State.modifyPlayer_core_le _ _ _ fun p => Player.mill_weight p _)

/-- 种类是怪兽卡的条件只有怪兽卡满足 -/
theorem CardFilter.isMonster_of_matches {f : CardFilter} {c : Card} (hs : f.sort = .monster)
    (h : f.matches c = true) : c.isMonster = true := by
  unfold CardFilter.matches at h
  rw [hs] at h
  unfold Card.isMonster
  cases hk : c.kind <;> simp_all

@[simp] theorem Card.called_isMonster (c : Card) (n : Option String) : (c.called n).isMonster = c.isMonster := by
  unfold Card.called
  split
  · rename_i hk
    simp [Card.isMonster, hk]
  · rfl

@[simp] theorem Card.asNormal_isMonster (c : Card) : c.asNormal.isMonster = c.isMonster := by
  unfold Card.asNormal
  split
  · rename_i spec hk
    split
    · simp [Card.isMonster, hk]
    · rfl
  · rfl

@[simp] theorem Card.lying_isMonster (c : Card) : c.lying.isMonster = c.isMonster := by
  unfold Card.lying
  split
  · rw [Card.called_isMonster, Card.asNormal_isMonster]
  · rfl

/-- 从墓地（除外状态）加入手卡：手卡多一张（怪兽卡 +82，魔法陷阱卡 +86），不超过 `Effect.growth` -/
theorem State.recover_core (s : State) (who : Side) (f : CardFilter) (p : Pile) (r : Option Ref) (src : Option Source) :
    (s.resolve who (.recover f p) r src).core ≤ s.core + (Effect.recover f p).growth := by
  have hg : ∀ c : Card, f.takes c = true → 82 + 4 * (!c.isMonster).toNat ≤ (Effect.recover f p).growth := by
    intro c hm
    simp only [Effect.growth]
    split
    · rename_i hsort
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hsort
      have hm : f.matches c = true := by simpa [CardFilter.takes, hsort.2] using hm
      simp [CardFilter.isMonster_of_matches hsort.1 hm]
    · have := Bool.toNat_le (!c.isMonster)
      omega
  have hl : ∀ c : Card, f.takes c.lying = true → 82 + 4 * (!c.isMonster).toNat ≤ (Effect.recover f p).growth := by
    intro c hm
    have := hg _ hm
    rwa [Card.lying_isMonster] at this
  rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c, z⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
      ⟨ri, rhs, rfs, rd⟩ |
      ⟨gi, gc, gd⟩ <;>
    simp only [State.resolve] <;> try exact Nat.le_add_right _ _
  -- 墓地（`noteGrave`）和除外状态（`noteBan`）一样：墓地、除外状态的卡不算预算
  all_goals
    split
    · split
      · split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          have := (by first | exact hl _ hcond.2 | exact hg _ hcond.2 :
            82 + 4 * (!Card.isMonster _).toNat ≤ (Effect.recover f p).growth)
          first
            | refine State.core_noteGrave ?_
            | rw [State.noteBan_core]
          exact State.modifyPlayer_core_add _ _ _ _
            (Nat.le_trans (Player.takeBack_single _ _) (Nat.add_le_add_left this _))
        · exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _

/-- 素材离场之后召唤一只这回合上场的怪兽：素材离场的那一步至少减少 82（加上诱发的效果），预算不增加 -/
theorem State.summonTail_core {how : SpHow} {s s1 s2 : State} {who : Side} {m : Monster} {n k : Nat} (hm : m.summoned = true)
    (hx : m.xyzMats = []) (hp : m.pos ≠ .faceDown) (h1 : s1.core + 82 + 4 * k ≤ s.core)
    (h2 : s2.core ≤ s1.core + 4 * k) :
    (({ s2.modifyPlayer who fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] } with nextId := n } : State).addPending
      (m.fires who (.specialSummon how))).core ≤ s.core := by
  have := State.spSummon_core (how := how) s2 who m hm hp hx
  rw [State.addPending_core, State.core_nextId_eq]
  omega

theorem length_dropIdxs_le {α : Type} (idxs : List Nat) : ∀ (l : List α) (b : Nat),
    (dropIdxs idxs l b).length ≤ l.length
  | [], _ => by simp [dropIdxs]
  | x :: xs, b => by
    have := length_dropIdxs_le idxs xs (b + 1)
    simp only [dropIdxs]
    split <;> simp only [List.length_cons] <;> omega

theorem stCount_dropIdxs_le (idxs : List Nat) : ∀ (l : List Card) (b : Nat),
    stCount (dropIdxs idxs l b) ≤ stCount l
  | [], _ => by simp [dropIdxs]
  | x :: xs, b => by
    have := stCount_dropIdxs_le idxs xs (b + 1)
    simp only [dropIdxs]
    split <;> simp only [stCount_cons] <;> omega

theorem length_pickIdxs_add_dropIdxs {α : Type} (idxs : List Nat) : ∀ (l : List α) (base : Nat),
    (pickIdxs idxs l base).length + (dropIdxs idxs l base).length = l.length
  | [], _ => rfl
  | _ :: xs, b => by
    have := length_pickIdxs_add_dropIdxs idxs xs (b + 1)
    simp only [pickIdxs, dropIdxs]
    split <;> simp <;> omega

theorem stCount_pickIdxs_add_dropIdxs (idxs : List Nat) : ∀ (l : List Card) (base : Nat),
    stCount (pickIdxs idxs l base) + stCount (dropIdxs idxs l base) = stCount l
  | [], _ => rfl
  | c :: xs, b => by
    have := stCount_pickIdxs_add_dropIdxs idxs xs (b + 1)
    simp only [pickIdxs, dropIdxs]
    split <;> simp only [stCount_cons] <;> omega

/-- 天使的施舍的结算：抽卡不改变预算，丢弃的卡每张 -82 -/
theorem Player.drawDiscard_weight (p : Player) (n : Nat) (hs : List Nat) :
    (p.drawDiscard n hs).weight + 82 * (pickIdxs hs (p.draw n).hand).length ≤ p.weight := by
  have h1 := Player.draw_weight p n
  have h2 := length_pickIdxs_add_dropIdxs hs (p.draw n).hand 0
  have h3 := stCount_dropIdxs_le hs (p.draw n).hand 0
  simp only [Player.drawDiscard, Player.weight] at h1 ⊢
  omega

/-- 手札抹杀、变形壶的结算：手卡每张 -82，再抽卡（预算不变） -/
theorem Player.handReset_weight (p : Player) (n : Option Nat) :
    (p.handReset n).weight + 82 * p.hand.length ≤ p.weight := by
  unfold Player.handReset
  rw [Player.draw_weight]
  simp only [Player.weight, List.length_nil]
  have : stCount ([] : List Card) = 0 := rfl
  omega

theorem Card.buryDiscard_weight (who : Side) (e o : Bool) (c : Card) : pendWeight (c.buryDiscard who e o) ≤ 4 := by
  unfold Card.buryDiscard
  split
  · split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- 丢弃的手卡诱发的效果：每张最多 1 个，每个 4 -/
theorem Card.discardFires_weight (who : Side) (e o : Bool) (c : Card) : pendWeight (c.discardFires who e o) ≤ 4 := by
  have hb := c.buryDiscard_weight who e o
  unfold Card.discardFires
  split
  · rename_i spec _
    cases ht : spec.trigger with
    | none => simpa using hb
    | some t =>
      cases hw : t.when with
      | discarded a b =>
        by_cases hc : ((!a || e) && (!b || o)) = true
        · simp [hw, hc, pendWeight, Pend.weight]
        · simp [hw, hc]
      | _ => simpa [hw] using hb
  · simp

theorem discardFires_weight (who : Side) (e o : Bool) (cs : List Card) :
    pendWeight (discardFires who e o cs) ≤ 4 * cs.length := by
  induction cs with
  | nil => simp [discardFires]
  | cons c cs ih =>
    have := c.discardFires_weight who e o
    simp only [discardFires, List.flatMap_cons, pendWeight_append, List.length_cons] at ih ⊢
    omega

/-- 天使的施舍的结算：抽卡不改变预算，丢弃让预算变小 -/
theorem Player.drawDiscard_weight_le (p : Player) (n : Nat) (hs : List Nat) :
    (p.drawDiscard n hs).weight ≤ p.weight := by
  have h1 := Player.draw_weight p n
  have h2 := length_dropIdxs_le hs (p.draw n).hand 0
  have h3 := stCount_dropIdxs_le hs (p.draw n).hand 0
  simp only [Player.drawDiscard, Player.weight] at h1 ⊢
  omega

/-- 暗之诱惑的结算：抽卡不改变预算，除外手卡让预算变小 -/
theorem Player.drawBanish_weight_le (p : Player) (n : Nat) (hs : List Nat) :
    (p.drawBanish n hs).weight ≤ p.weight := by
  have h1 := Player.draw_weight p n
  have h2 := length_dropIdxs_le hs (p.draw n).hand 0
  have h3 := stCount_dropIdxs_le hs (p.draw n).hand 0
  simp only [Player.drawBanish, Player.weight] at h1 ⊢
  omega

theorem Player.drawLose_weight_le (p : Player) (n : Nat) : (p.drawLose n).weight ≤ p.weight := by
  have h1 := Player.draw_weight p n
  have : stCount ([] : List Card) = 0 := rfl
  simp only [Player.drawLose, Player.weight, List.length_nil] at h1 ⊢
  omega

/-- 手札抹杀、变形壶的结算：手卡全部送去墓地（预算变小），再抽卡（预算不变） -/
theorem Player.handReset_weight_le (p : Player) (n : Option Nat) : (p.handReset n).weight ≤ p.weight := by
  unfold Player.handReset
  rw [Player.draw_weight]
  simp only [Player.weight, List.length_nil]
  have : stCount ([] : List Card) = 0 := rfl
  omega

/-- 去掉的编号里有一个在范围里的话，至少少一个 -/
theorem length_dropIdxs_lt {α : Type} (idxs : List Nat) : ∀ (l : List α) (b i : Nat), i ∈ idxs → b ≤ i →
    i < b + l.length → (dropIdxs idxs l b).length + 1 ≤ l.length
  | [], _, _, _, _, h => by simp at h; omega
  | x :: xs, b, i, hi, hb, hl => by
    simp only [dropIdxs]
    by_cases hbi : b = i
    · subst hbi
      have := length_dropIdxs_le idxs xs (b + 1)
      simp only [hi, ↓reduceIte, List.length_cons]
      omega
    · have := length_dropIdxs_lt idxs xs (b + 1) i hi (by omega) (by simp only [List.length_cons] at hl; omega)
      split <;> simp only [List.length_cons] <;> omega

theorem More.named_extra (m : More) (mon : Option Nat) : (m.named mon).extra = m.extra := by
  cases m with
  | stack k => simp only [More.named, More.extra]; split <;> rfl
  | _ => rfl

theorem Under.called_gains (u : Under) (n : Option String) : (u.called n).gains = u.gains := by
  cases u <;> rfl

theorem More.bound_extra (m : More) (r : Option Ref) (n : Option String) : (m.bound r n).extra = m.extra := by
  unfold More.bound
  split <;> simp only [More.extra] <;> split <;> first | rfl | exact congrArg Bool.toNat (Under.called_gains _ _)

/-- 写上发动的怪兽自己的编号（`Effect.named`）不改变预算 -/
theorem Effect.named_growth (e : Effect) (mon : Option Nat) : (e.named mon).growth = e.growth := by
  cases e with
  | cede a loose stuck => cases a <;> rfl
  | fusion f m => cases h : m.me <;> simp [Effect.named, h, Effect.growth, Melt.sinks]
  | ritual f e m => cases h : m.melt.me <;> simp [Effect.named, h, Effect.growth, Rite.grows, Melt.sinks]
  | more m => simp [Effect.named, Effect.growth, More.named_extra]
  | _ => rfl

/-- 写上对象（`Effect.bound`）不改变预算 -/
theorem Effect.bound_growth (e : Effect) (r : Option Ref) (n : Option String := none) :
    (e.bound r n).growth = e.growth := by
  unfold Effect.bound
  split
  · rfl
  · simp [Effect.growth, More.bound_extra]
  · rfl

/-- 写上对象不改变是不是「安全」的 -/
theorem Effect.bound_safe (e : Effect) (r : Option Ref) (n : Option String := none) :
    (e.bound r n).safe = e.safe := by
  unfold Effect.bound
  split
  · rfl
  · simp [Effect.safe, More.gains, More.bound_extra]
  · rfl

/-- 融合召唤不在场上的素材送去墓地、除外不改变预算，回到卡组每张最多增加 86 -/
theorem Player.deliver_weight (p : Player) (to : MatTo) (cs : List Card) :
    (p.deliver to cs).weight ≤ p.weight + 86 * cs.length * (to == .deck).toNat := by
  cases to with
  | grave | banish => exact Nat.le_add_right _ _
  | deck =>
    have h1 := Player.sink_weight p cs
    have h2 := stCount_le_length cs
    rw [show (MatTo.deck == MatTo.deck).toNat = 1 from rfl]
    show (p.sink cs).weight ≤ _
    omega

/-- 有一批素材回到卡组的话才有素材回到卡组 -/
theorem Melt.toOf_sinks (m : Melt) (x : MatSrc) : (m.toOf x == .deck).toNat ≤ m.sinks.toNat := by
  cases hs : m.sinks with
  | true => exact Bool.toNat_le _
  | false =>
    unfold Melt.toOf
    cases hst : m.stock x with
    | none => simp
    | some k =>
      have h1 := List.mem_of_find?_eq_some hst
      have h2 := (List.any_eq_false.1 hs) k h1
      simp_all

/-- 选出来的不会比编号多（从头开始编号） -/
theorem length_pickIdxs_le0 {α : Type} (idxs : List Nat) (l : List α) :
    (pickIdxs idxs l).length ≤ idxs.length :=
  Nat.le_trans (length_pickIdxs_le idxs l 0) List.countP_le_length

/-- 别的地方的素材按地方分成 6 份 -/
theorem srcIdxs_length (xs : List Nat) :
    (srcIdxs 0 xs).length + (srcIdxs 1 xs).length + (srcIdxs 2 xs).length + (srcIdxs 3 xs).length +
      (srcIdxs 4 xs).length + (srcIdxs 5 xs).length = xs.length := by
  simp only [srcIdxs, List.length_map]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
    rcases hx with h | h | h | h | h | h <;> simp [h] <;> omega

/-- 融合召唤、仪式召唤的那只怪兽在 `x` 里，是第 `i` 张：额外卡组、手卡、卡组的话预算少 82，别的地方的话另外增加 `g` -/
def Player.meltAt (p : Player) (x : MatSrc) (i g : Nat) : Prop :=
  (x = .extra ∧ i < p.extra.length) ∨ (x = .hand ∧ i < p.hand.length) ∨ (x = .deck ∧ i < p.deck.length) ∨ 82 ≤ g

/-- 融合召唤的一方的素材离开：融合召唤的怪兽离开额外卡组（-82），场上的怪兽的潜力没有了；回到卡组的素材每张最多增加 86 -/
theorem Player.melt_weight (p : Player) (m : Melt) (i : Nat) (hs fs xs : List Nat) (x : MatSrc) (g : Nat)
    (F : Monster → List Pend) (hF : ∀ m, 4 * (F m).length ≤ m.pot) (hi : p.meltAt x i g) :
    (p.melt m i hs fs xs x).weight + 82 + 4 * ((pickIdxs fs p.monsters).flatMap F).length ≤ p.weight + (g +
      86 * (hs.length + (srcIdxs 1 xs).length + (srcIdxs 3 xs).length + (srcIdxs 4 xs).length +
        (srcIdxs 5 xs).length) * m.sinks.toNat) := by
  have hw : ∀ (q : Player) (x : MatSrc) (idxs : List Nat) (cs : List Card), cs.length ≤ idxs.length →
      (q.deliver (m.toOf x) cs).weight ≤ q.weight + 86 * idxs.length * m.sinks.toNat := fun q x idxs cs h =>
    Nat.le_trans (Player.deliver_weight q (m.toOf x) cs) (Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Melt.toOf_sinks m x)) _)
  unfold Player.melt
  dsimp only
  generalize hq : (
    { p with hand := dropIdxs (x.at .hand i ++ hs) p.hand, monsters := dropIdxs fs p.monsters,
             grave := dropIdxs (x.at .grave i ++ srcIdxs 1 xs) p.grave,
             banished := dropIdxs (x.at .banished i ++ srcIdxs 3 xs) p.banished,
             deck := dropIdxs (x.at .deck i ++ srcIdxs 4 xs) p.deck,
             extra := dropIdxs (x.at .extra i ++ srcIdxs 5 xs) p.extra } : Player) = q
  have h0 : q.weight + 82 + 4 * ((pickIdxs fs p.monsters).flatMap F).length ≤ p.weight + g := by
    have a1 := length_dropIdxs_le (x.at .hand i ++ hs) p.hand 0
    have a2 := stCount_dropIdxs_le (x.at .hand i ++ hs) p.hand 0
    have a3 := length_dropIdxs_le (x.at .deck i ++ srcIdxs 4 xs) p.deck 0
    have a4 := stCount_dropIdxs_le (x.at .deck i ++ srcIdxs 4 xs) p.deck 0
    have a5 := length_dropIdxs_le (x.at .extra i ++ srcIdxs 5 xs) p.extra 0
    have a6 := potential_dropIdxs_fires fs F hF p.monsters 0
    have a7 : ∀ {α : Type} (l : List α) (t : List Nat), i < l.length → (dropIdxs ([i] ++ t) l).length < l.length :=
      fun l t h => length_dropIdxs_lt ([i] ++ t) l 0 i (by simp) (Nat.zero_le _) (by omega)
    subst hq
    simp only [Player.weight]
    rcases hi with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
    · have := a7 p.extra (srcIdxs 5 xs) h
      simp only [show MatSrc.at .extra .extra i = [i] from rfl] at a5 ⊢
      omega
    · have := a7 p.hand hs h
      simp only [show MatSrc.at .hand .hand i = [i] from rfl] at a1 a2 ⊢
      omega
    · have := a7 p.deck (srcIdxs 4 xs) h
      simp only [show MatSrc.at .deck .deck i = [i] from rfl] at a3 a4 ⊢
      omega
    · omega
  have h1 := hw q .hand hs (pickIdxs hs p.hand) (length_pickIdxs_le0 _ _)
  generalize q.deliver (m.toOf .hand) (pickIdxs hs p.hand) = q1 at h1 ⊢
  have h2 := hw q1 .grave (srcIdxs 1 xs) (pickIdxs (srcIdxs 1 xs) p.grave) (length_pickIdxs_le0 _ _)
  generalize q1.deliver (m.toOf .grave) (pickIdxs (srcIdxs 1 xs) p.grave) = q2 at h2 ⊢
  have h3 := hw q2 .banished (srcIdxs 3 xs) (pickIdxs (srcIdxs 3 xs) p.banished) (length_pickIdxs_le0 _ _)
  generalize q2.deliver (m.toOf .banished) (pickIdxs (srcIdxs 3 xs) p.banished) = q3 at h3 ⊢
  have h4 := hw q3 .deck (srcIdxs 4 xs) (pickIdxs (srcIdxs 4 xs) p.deck) (length_pickIdxs_le0 _ _)
  generalize q3.deliver (m.toOf .deck) (pickIdxs (srcIdxs 4 xs) p.deck) = q4 at h4 ⊢
  have h5 := hw q4 .extra (srcIdxs 5 xs) (pickIdxs (srcIdxs 5 xs) p.extra) (length_pickIdxs_le0 _ _)
  cases hb : m.sinks <;>
    simp only [hb, Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
      at h1 h2 h3 h4 h5 ⊢ <;> omega

/-- 融合召唤的对方的素材离开 -/
theorem Player.melted_weight (p : Player) (m : Melt) (xs : List Nat) (F : Monster → List Pend)
    (hF : ∀ m, 4 * (F m).length ≤ m.pot) :
    (p.melted m xs).weight + 4 * ((pickIdxs (srcIdxs 0 xs) p.monsters).flatMap F).length ≤ p.weight +
      86 * (srcIdxs 2 xs).length * m.sinks.toNat := by
  unfold Player.melted
  refine Nat.le_trans (Nat.add_le_add_right (Player.deliver_weight _ _ _) _) ?_
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 86 (length_pickIdxs_le0 (srcIdxs 2 xs) p.grave))
    (Melt.toOf_sinks m .foeGrave)
  have h2 := potential_dropIdxs_fires (srcIdxs 0 xs) F hF p.monsters 0
  simp only [Player.weight] at h1 ⊢
  omega

/-- 一方的素材离开（`State.meltField`）：`f` 那一步减少 `a` 和诱发的效果，最多增加 `x`；场上的素材回到卡组每只最多增加 86 -/
theorem State.meltField_core (s : State) (side : Side) (f : Player → Player) (ts : List Nat) (to : MatTo)
    (off : SetCard → Bool) (why : Gone) (a x : Nat) (hf : ∀ p : Player, p.monsters = (s.player side).monsters →
      (s.player side).hand = p.hand → (s.player side).deck.length ≤ p.deck.length →
      (s.player side).extra.length ≤ p.extra.length → (f p).weight + a +
        4 * ((pickIdxs ts p.monsters).flatMap fun m => m.fires side (.toGrave (m.gone false why))).length ≤
          p.weight + x) :
    (s.meltField side f ts to off why).core + a ≤ s.core + x + 86 * ts.length * (to == .deck).toNat := by
  unfold State.meltField
  dsimp only
  generalize hms : pickIdxs ts (s.player side).monsters = ms at hf ⊢
  have hlen : ms.length ≤ ts.length := hms ▸ length_pickIdxs_le0 _ _
  have h0 := State.releaseWith_core s (ms.map Monster.id) true off
  have hm := State.releaseWith_monsters s (ms.map Monster.id) true off side
  have he : ((s.releaseWith (ms.map Monster.id) true off).player side).extra = (s.player side).extra ∧
      ((s.releaseWith (ms.map Monster.id) true off).player side).hand = (s.player side).hand ∧
      ((s.releaseWith (ms.map Monster.id) true off).player side).deck = (s.player side).deck := by
    unfold State.releaseWith
    cases side <;> exact ⟨rfl, rfl, rfl⟩
  generalize s.releaseWith (ms.map Monster.id) true off = u at h0 hm he ⊢
  have h2 : ∀ v : State, (v.player side).monsters = (u.player side).monsters →
      (u.player side).hand = (v.player side).hand → (u.player side).deck.length ≤ (v.player side).deck.length →
      (u.player side).extra.length ≤ (v.player side).extra.length → (v.modifyPlayer side f).core + a +
        4 * (ms.flatMap fun m => m.fires side (.toGrave (m.gone false why))).length ≤ v.core + x := by
    intro v h3 h6 h5 h4
    have h1 := hf (v.player side) (h3.trans hm) (he.2.1 ▸ h6) (he.2.2 ▸ h5) (he.1 ▸ h4)
    rw [h3, hm, hms] at h1
    cases side <;> simp only [State.core, State.modifyPlayer, State.player, State.battleBudget] at h1 ⊢ <;> omega
  cases to with
  | grave | banish =>
    have h2 := h2 u rfl rfl (Nat.le_refl _) (Nat.le_refl _)
    generalize u.modifyPlayer side f = v at h2 ⊢
    refine Nat.le_trans (Nat.add_le_add_right (State.detach_core _ _) _) ?_
    dsimp only
    rw [State.toGrave_core]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
    omega
  | deck =>
    have h3 := State.detach_core ((u.toHand side ms.reverse .deck).modifyPlayer side f)
      (SetCard.attachedTo (ms.map Monster.id))
    have h4 := State.toHand_core u side ms.reverse .deck
    rw [List.length_reverse] at h4
    have h5 := h2 (u.toHand side ms.reverse .deck) (by cases side <;> rfl) (by cases side <;> rfl) (by
      cases side <;> simp [State.toHand, State.modifyPlayer, State.player, Side.other, Player.sink, Player.bury]) (by
      cases side <;> simp [State.toHand, State.modifyPlayer, State.player, Side.other, Player.sink, Player.bury])
    rw [show (MatTo.deck == MatTo.deck).toNat = 1 from rfl]
    dsimp only
    omega

/-- 融合召唤的素材离开（`State.melt`）：融合召唤的怪兽离开额外卡组（-82），送去墓地、除外的素材不增加预算（诱发的效果不超过它们的
潜力），回到卡组的每张最多增加 86 -/
theorem State.melt_core (s : State) (who : Side) (m : Melt) (i : Nat) (hs fs xs : List Nat)
    (x : MatSrc) (why : Gone) (g : Nat) (hi : (s.player who).meltAt x i g) :
    (s.melt who m i hs fs xs x why).core + 82 ≤
      s.core + g + 86 * (hs.length + fs.length + xs.length) * m.sinks.toNat := by
  have hlen := srcIdxs_length xs
  have h1 := State.meltField_core s who (·.melt m i hs fs xs x) fs (m.toOf .field) s.auraOff why 82 _
    fun p _ h1 h2 h3 => Player.melt_weight p m i hs fs xs x g
      (fun m => m.fires who (.toGrave (m.gone false why))) (fun m => m.fires_toGrave_pot who _) (by
      rcases hi with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
      · exact Or.inl ⟨rfl, Nat.lt_of_lt_of_le h h3⟩
      · exact Or.inr (Or.inl ⟨rfl, h1 ▸ h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Nat.lt_of_lt_of_le h h2⟩))
      · exact Or.inr (Or.inr (Or.inr h)))
  unfold State.melt
  generalize s.meltField who (·.melt m i hs fs xs x) fs (m.toOf .field) s.auraOff why = u at h1 ⊢
  have h2 := State.meltField_core u who.other (·.melted m xs) (srcIdxs 0 xs) (m.toOf .foe) s.auraOff why 0 _
    fun p _ _ _ _ => Player.melted_weight p m xs _ (fun m => m.fires_toGrave_pot who.other _)
  have h3 := State.missTiming_core (u.meltField who.other (·.melted m xs) (srcIdxs 0 xs) (m.toOf .foe) s.auraOff why)
  have k1 := Nat.mul_le_mul_left (86 * fs.length) (Melt.toOf_sinks m .field)
  have k2 := Nat.mul_le_mul_left (86 * (srcIdxs 0 xs).length) (Melt.toOf_sinks m .foe)
  cases hb : m.sinks <;>
    simp only [hb, Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
      at h1 h2 k1 k2 ⊢ <;> omega

/-- 召唤规则、素材给召唤的怪兽的变化（`ProcMade.on`）只改变攻击力、守备力、等级和原本的攻击力·守备力 -/
theorem ProcMade.on_shape (x : ProcMade) (cs : List Card) (m : Monster) :
    ∃ fa fd ab al db dl o l w eb, x.on cs m = { m with
      fatk := fa, fdfn := fd, atkBonus := ab, atkLoss := al, defBonus := db, defLoss := dl, own := o, lvs := l,
      made := w, ebbs := eb } := by
  cases x with
  | level n =>
    unfold ProcMade.on Monster.relevel
    dsimp only
    split <;> exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  | _ => exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

/-- 所以不改变卡名、编号、卡上写的、表示形式、格子、超量素材、怎么来的，也是这回合召唤的 -/
theorem ProcMade.on_facts (x : ProcMade) (cs : List Card) (m : Monster) :
    (x.on cs m).name = m.name ∧ (x.on cs m).id = m.id ∧ (x.on cs m).spec = m.spec ∧ (x.on cs m).pos = m.pos ∧
      (x.on cs m).zone = m.zone ∧ (x.on cs m).xyzMats = m.xyzMats ∧ (x.on cs m).summoned = m.summoned ∧
      (x.on cs m).sp = m.sp := by
  obtain ⟨fa, fd, ab, al, db, dl, o, l, w, eb, h⟩ := x.on_shape cs m
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 融合召唤的怪兽（`State.newFusion`）：卡上写的、表示形式、格子和融合怪兽卡、选的一样，没有超量素材 -/
theorem State.newFusion_facts (s : State) (who : Side) (c : Card) (spec : MonsterSpec) (lim : AtkLimit) (d : Bool)
    (z : Zone) (hs fs xs : List Nat) :
    (s.newFusion who c spec lim d z hs fs xs).name = c.name ∧
      (s.newFusion who c spec lim d z hs fs xs).id = s.nextId ∧
      (s.newFusion who c spec lim d z hs fs xs).spec = spec ∧
      (s.newFusion who c spec lim d z hs fs xs).pos = (if d then .defense else .attack) ∧
      (s.newFusion who c spec lim d z hs fs xs).zone = z ∧ (s.newFusion who c spec lim d z hs fs xs).xyzMats = [] ∧
      (s.newFusion who c spec lim d z hs fs xs).summoned = true ∧
      (s.newFusion who c spec lim d z hs fs xs).sp = some .extra :=
  ProcMade.on_facts _ _ _

/-- 素材离场之后召唤一只这回合上场的怪兽（素材离场的那一步减少 82，或者增加的不超过 `g`） -/
theorem State.summonTail_growth {how : SpHow} {s s2 : State} {who : Side} {m : Monster} {n g : Nat}
    (hm : m.summoned = true) (hx : m.xyzMats = []) (hp : m.pos ≠ .faceDown) (h : s2.core + 82 ≤ s.core + g) :
    (({ s2.modifyPlayer who fun p =>
        { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }
        with nextId := n } : State).addPending
      (m.fires who (.specialSummon how))).core ≤ s.core + g := by
  have := State.spSummon_core (how := how) s2 who m hm hp hx
  rw [State.addPending_core, State.core_nextId_eq]
  omega

/-- 融合召唤：融合怪兽离开额外卡组（-82），手卡、墓地这些地方的素材送去墓地或者除外，场上的素材离场（诱发的效果不超过它们的潜力），
融合召唤的怪兽最多 +78；素材回到卡组的话最多 `maxSunk` 张（`State.melt_core`） -/
theorem State.fusion_core (s : State) (who : Side) (f : CardFilter) (m : Melt) (r : Option Ref) (src : Option Source) :
    (s.resolve who (.fusion f m) r src).core ≤ s.core + (Effect.fusion f m).growth := by
  rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fromDeck, c, d⟩ | ⟨i, hs, fs, d, z, xs⟩ <;>
    simp only [State.resolve] <;> try exact Nat.le_add_right _ _
  split
  · rename_i hok
    obtain ⟨c0, spec0, slots, hc0, -, -, -, -, -, hlen, -, -, -, -, -, -, hsk⟩ := State.fusionOk_parts hok
    have h1 := State.melt_core s who m i hs fs xs .extra .material 0 (Or.inl ⟨rfl, lt_length_of_getElem? hc0⟩)
    have h2 : (s.melt who m i hs fs xs).core + 82 ≤ s.core + (Effect.fusion f m).growth := by
      refine Nat.le_trans h1 (Nat.add_le_add_left ?_ _)
      show _ ≤ 86 * maxSunk * m.sinks.toNat
      cases hs : m.sinks with
      | false => simp
      | true =>
        have := hsk hs
        rw [hlen]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
    generalize s.melt who m i hs fs xs = s2 at h2 ⊢
    split
    · split
      · obtain ⟨-, -, -, hp, -, hx, hm, -⟩ := s.newFusion_facts who ‹_› ‹_› m.lim d z hs fs xs
        exact State.summonTail_growth hm hx (hp ▸ Position.ite_ne_faceDown d) h2
      · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

/-- 支付仪式怪兽的等级 × 那么多的基本分（`State.riteToll`）不影响预算 -/
theorem State.riteToll_core (s : State) (who : Side) (m : Rite) (spec : MonsterSpec) :
    (s.riteToll who m spec).core = s.core := by
  unfold State.riteToll
  split
  · cases who <;> rfl
  · rfl

/-- 仪式召唤：仪式怪兽离开手卡、卡组（-82；在墓地、除外状态的话不减少，`Rite.grows`），手卡的素材送去墓地，场上的素材离场
（诱发的效果不超过它们的潜力），仪式召唤的怪兽最多 +78；素材回到卡组的话最多 `maxRite` 张 -/
theorem State.ritual_core (s : State) (who : Side) (f : CardFilter) (e : Bool) (m : Rite) (r : Option Ref)
    (src : Option Source) :
    (s.resolve who (.ritual f e m) r src).core ≤ s.core + (Effect.ritual f e m).growth := by
  rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fromDeck, c, d⟩ | ⟨fi, fhs, ffs, fd, fz⟩ |
      ⟨i, hs, fs, d, x, xs⟩ <;>
    simp only [State.resolve] <;> try exact Nat.le_add_right _ _
  split
  · rename_i hok
    obtain ⟨c0, spec0, hc0, -, -, -, -, -, -, -, -, -, hsk, h8⟩ := State.ritualOk_parts hok
    have hx := (State.riteOk_parts h8).1
    split
    · rename_i c hc
      split
      · rename_i spec hk
        have hat : (s.player who).meltAt x i (82 * m.grows.toNat) := by
          cases hg : m.grows with
          | true => exact Or.inr (Or.inr (Or.inr (Nat.le_refl _)))
          | false =>
            simp only [Rite.grows, Bool.or_eq_false_iff, Bool.not_eq_false', List.all_eq_true] at hg
            have h1 := hg.2 x (by simpa using hx)
            simp only [Bool.or_eq_true, beq_iff_eq] at h1
            rcases h1 with rfl | rfl
            · exact Or.inr (Or.inl ⟨rfl, lt_length_of_getElem? hc⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, lt_length_of_getElem? hc⟩))
        have h0 := State.riteToll_core s who m spec
        have hat' : ((s.riteToll who m spec).player who).meltAt x i (82 * m.grows.toNat) := by
          unfold State.riteToll
          split
          · cases who <;> exact hat
          · exact hat
        generalize s.riteToll who m spec = s0 at h0 hat' ⊢
        have h1 := State.melt_core s0 who m.melt i hs fs xs x .released _ hat'
        have h2 : (s0.melt who m.melt i hs fs xs x .released).core + 82 ≤ s.core + (Effect.ritual f e m).growth := by
          refine Nat.le_trans h1 ?_
          rw [h0, Nat.add_assoc]
          refine Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _
          cases hs : m.melt.sinks with
          | false => simp
          | true => exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hsk hs))
        exact State.summonTail_growth rfl rfl (Position.ite_ne_faceDown d) h2
      · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

/-- 潜力除了诱发效果、「1 回合 1 次」的效果留着的（最多 4 + 4），只看攻击过的次数、能不能改变表示形式和超量素材 -/
theorem Monster.pot_le_of {m n : Monster} (ha : n.attacks = m.attacks) (hx : n.xyzMats = m.xyzMats)
    (hs : n.summoned = m.summoned) (hp : m.posChanged = true → n.posChanged = true) : n.pot ≤ m.pot + 8 := by
  have := n.reserve_le
  have := n.onceReserve_le
  simp only [Monster.pot, ha, hx, hs]
  cases h : m.posChanged
  · cases n.posChanged <;> cases m.summoned <;>
      simp only [Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] <;> omega
  · simp only [hp h, Bool.or_true, ↓reduceIte]
    omega

/-- 变成里侧表示：反转效果又能诱发了，「1 回合 1 次」的起动效果又能发动了（新的卡），每一方最多 +8 -/
theorem Monster.hide_pot (m : Monster) (stuck : Bool) : (m.hide stuck).pot ≤ m.pot + 8 := by
  unfold Monster.hide
  split
  · refine Nat.le_trans (Monster.doze_pot_le _) (Monster.pot_le_of rfl rfl rfl fun h => ?_)
    simp only [h, Bool.true_or]
  · omega

/-- 把自己变成里侧表示（`Effect.turnSet`）：反转时会诱发的效果没有（`MonsterSpec.canTurnSet`），「反转召唤成功时」的效果
留着的预算不看表示形式，「1 回合 1 次」不重置，潜力不变 -/
theorem State.turnSet_pot (m : Monster) : m.turnSet.pot ≤ m.pot + 0 := by
  unfold Monster.turnSet
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have hr : ({ m with pos := .faceDown, atkBonus := 0, atkLoss := 0, defBonus := 0, defLoss := 0,
                        own := {}, proofUsed := 0, comboed := false, twice := false, wave := false, limit := .free,
                        ebbs := [], fatk := none, fdfn := none, batk := none, bdfn := none, lvs := [],
                        made := none, wards := [], immunes := [], grips := m.grips.filter (·.2.isNone),
                        noTribute := false, noRelease := false, direct := false,
                        proven := false, outcast := false, tune := false, bar := none,
                        sp := m.sp.map fun _ => .other } : Monster).reserve = m.reserve := by
      have hc := h.2
      unfold MonsterSpec.canTurnSet at hc
      unfold Monster.reserve
      dsimp only
      cases ht : m.spec.trigger with
      | none => rfl
      | some t =>
        rw [ht] at hc
        dsimp only at hc ⊢
        cases hw : t.when with
        | summoned fl => cases fl <;> simp_all [TrigWhen.onFlip]
        | spSummoned n fl => cases fl <;> simp_all [TrigWhen.onFlip]
        | _ => simp_all [TrigWhen.onFlip]
    have h : ({ m with pos := .faceDown, atkBonus := 0, atkLoss := 0, defBonus := 0, defLoss := 0,
                       own := {}, proofUsed := 0, comboed := false, twice := false, wave := false, limit := .free,
                       ebbs := [], fatk := none, fdfn := none, batk := none, bdfn := none, lvs := [],
                       made := none, wards := [],
                       immunes := [], grips := m.grips.filter (·.2.isNone), noTribute := false, noRelease := false,
                       direct := false, proven := false, outcast := false, tune := false, bar := none,
                       sp := m.sp.map fun _ => .other } :
          Monster).pot =
        4 + 33 * (2 - m.attacks) + (if m.summoned || m.posChanged then 0 else 4) +
          ({ m with pos := .faceDown, atkBonus := 0, atkLoss := 0, defBonus := 0, defLoss := 0,
                    own := {}, proofUsed := 0, comboed := false, twice := false, wave := false, limit := .free,
                    ebbs := [], fatk := none, fdfn := none, batk := none, bdfn := none, lvs := [],
                    made := none, wards := [],
                    immunes := [], grips := m.grips.filter (·.2.isNone), noTribute := false, noRelease := false,
                    direct := false, proven := false, outcast := false, tune := false, bar := none,
                    sp := m.sp.map fun _ => .other } :
            Monster).reserve +
          m.onceReserve + 4 * m.xyzMats.length := rfl
    refine Nat.le_trans (Monster.doze_pot_le _) ?_
    rw [h, hr]
    simp only [Monster.pot]
    omega
  · omega

/-- 反转时会诱发效果的怪兽把自己变成里侧表示（`Effect.turnSet true`）：诱发效果又要留着预算，最多 +8 -/
theorem Monster.turnSet_pot_again (m : Monster) (again : Bool) : (m.turnSet again).pot ≤ m.pot + 8 := by
  unfold Monster.turnSet
  split
  · exact Nat.le_trans (Monster.doze_pot_le _) (Monster.pot_le_of rfl rfl rfl fun h => h)
  · omega

theorem State.turnSet_core (s : State) (id : Nat) (f : Monster → Monster) (hf : ∀ m, (f m).pot ≤ m.pot + 0)
    (eq : SetCard → Bool) :
    ((((s.updateFirst .mine id f).updateFirst .opp id f).removeSpellTraps .mine eq).removeSpellTraps .opp eq).core ≤
      s.core := by
  have h1 := State.updateFirst_core s .mine id f 0 hf
  have h2 := State.updateFirst_core (s.updateFirst .mine id f) .opp id f 0 hf
  refine State.core_removeSpellTraps (State.core_removeSpellTraps ?_)
  omega

theorem State.toFaceDown_core (s : State) (id : Nat) (f : Monster → Monster) (hf : ∀ m, (f m).pot ≤ m.pot + 8)
    (eq : SetCard → Bool) :
    ((((s.updateFirst .mine id f).updateFirst .opp id f).removeSpellTraps .mine eq).removeSpellTraps .opp eq).core ≤
      s.core + 16 := by
  have h1 := State.updateFirst_core s .mine id f 8 hf
  have h2 := State.updateFirst_core (s.updateFirst .mine id f) .opp id f 8 hf
  refine State.core_removeSpellTraps (State.core_removeSpellTraps ?_)
  omega

/-- 拿走列表里的怪兽 `m`（和编号与它相同的）之后，潜力至少少了 `m` 的潜力 -/
theorem potential_filter_id {m : Monster} {l : List Monster} (hm : m ∈ l) :
    potential (l.filter (·.id != m.id)) + m.pot ≤ potential l := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    have hle := potential_filter_le xs (·.id != m.id)
    by_cases hx : x.id = m.id
    · have hf : (x :: xs).filter (·.id != m.id) = xs.filter (·.id != m.id) := by
        simp [hx]
      rw [hf, potential_cons]
      rcases List.mem_cons.1 hm with h | h
      · subst h; omega
      · have := ih h; omega
    · have hf : (x :: xs).filter (·.id != m.id) = x :: xs.filter (·.id != m.id) := by
        simp [hx]
      rw [hf, potential_cons, potential_cons]
      rcases List.mem_cons.1 hm with h | h
      · subst h; exact absurd rfl hx
      · have := ih h; omega

/-- 怪兽的潜力：它自己 4，每个超量素材 4 -/
theorem Monster.layers_pot (m : Monster) : 4 * m.layers.length ≤ m.pot := by
  simp only [Monster.layers, List.length_append, List.length_singleton, Monster.pot]
  omega

/-- 升阶（`State.riseOver`）：超量怪兽离开额外卡组（-82），作为素材的怪兽的潜力至少是它和它的超量素材每个 4，
特殊召唤的怪兽最多 +78，再加上超量素材每个 4 -/
theorem State.riseOver_core (s : State) (who : Side) {x : Monster} {i : Nat} {c : Card} (spec : MonsterSpec) (d : Bool)
    (z : Zone) (hx : x ∈ (s.player who).monsters) (hc : (s.player who).extra[i]? = some c) :
    (s.riseOver who x i c spec d z).core ≤ s.core := by
  let m : Monster := { id := s.nextId, name := c.name, spec, series := c.series, summoned := true, zone := z,
                       pos := if d then .defense else .attack, sp := some .extra, xyzMats := x.layers }
  let s1 := s.modifyPlayer who fun p =>
    { p with extra := p.extra.eraseIdx i, monsters := p.monsters.filter (·.id != x.id) }
  let t := (s1.releaseWith [x.id] true s.auraOff).detach (SetCard.attachedTo [x.id])
  have h1 : s1.core + 82 + 4 * x.layers.length ≤ s.core := by
    have hi := List.length_eraseIdx_of_lt (lt_length_of_getElem? hc)
    have hi' := lt_length_of_getElem? hc
    have h2 := potential_filter_id hx
    have h3 := x.layers_pot
    cases who <;>
      simp only [s1, State.core, State.modifyPlayer, State.player, Player.weight, State.battleBudget]
        at hi hi' h2 ⊢ <;> omega
  have h2 : t.core ≤ s1.core := by
    have := State.detach_core (s1.releaseWith [x.id] true s.auraOff) (SetCard.attachedTo [x.id])
    rwa [State.releaseWith_core] at this
  have h3 := m.spSummon_pot (how := .xyz) who rfl (Position.ite_ne_faceDown d)
  have h4 : ({ t.modifyPlayer who fun p =>
      { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .xyz⟩] }
    with nextId := s.nextId + 1 } : State).core = t.core + m.pot := by
    rw [State.core_nextId_eq]
    cases who <;>
      simp only [State.core, State.modifyPlayer, State.battleBudget, Player.weight, potential_append] <;>
        simp [potential] <;> omega
  have h5 : m.xyzMats.length = x.layers.length := rfl
  show (({ t.modifyPlayer who fun p =>
      { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .xyz⟩] }
    with nextId := s.nextId + 1 } : State).addPending (m.fires who (.specialSummon .xyz))).core ≤ s.core
  rw [State.addPending_core, h4]
  omega

theorem State.callBase_mem {s : State} {who : Side} {k : Call} {x : Monster} (h : s.callBase who k = some x) :
    x ∈ (s.player who).monsters := by
  unfold State.callBase at h
  split at h
  · obtain ⟨id, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact List.mem_of_find?_eq_some h
  · contradiction

/-- 从额外卡组特殊召唤：怪兽离开额外卡组（-82），特殊召唤的怪兽最多 +78；升阶看 `State.riseOver_core` -/
theorem State.fromExtra_core (s : State) (who : Side) (f : CardFilter) (k : Call)
    (r : Option Ref) (src : Option Source) : (s.resolve who (.fromExtra f k) r src).core ≤ s.core := by
  rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fromDeck, c, d⟩ | ⟨i, hs, fs, d, z⟩ <;>
    simp only [State.resolve] <;> try exact Nat.le_refl _
  split
  · split
    · rename_i c hc
      split
      · rename_i spec hk
        split
        · rename_i x hx
          exact State.riseOver_core s who spec d z (State.callBase_mem hx) hc
        · have hi := List.length_eraseIdx_of_lt (lt_length_of_getElem? hc)
          have hi' := lt_length_of_getElem? hc
          let s1 := s.modifyPlayer who fun p => { p with extra := p.extra.eraseIdx i }
          have h1 : s1.core + 82 + 4 * 0 ≤ s.core := by
            cases who <;>
              simp only [s1, State.core, State.modifyPlayer, State.player, Player.weight, State.battleBudget]
                at hi hi' ⊢ <;> omega
          refine State.summonTail_core ?_ ?_ ?_ h1 (Nat.le_refl _) <;> cases k.negate
          iterate 4 exact rfl
          iterate 2 exact Position.ite_ne_faceDown d
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- 控制权转移不改变怪兽的潜力 -/
theorem Monster.taken_pot (m : Monster) (z : Zone) : (m.taken z).pot = m.pot := by
  have : (m.taken z).reserve = m.reserve := rfl
  simp only [Monster.pot, this]
  simp [Monster.taken, Monster.onceReserve]

/-- 得到对方场上的怪兽的控制权：潜力不分是哪一方的，预算不会增加 -/
theorem State.takeMonster_core (s : State) (who : Side) (m : Monster) (z : Zone)
    (hm : m ∈ (s.player who.other).monsters) : (s.takeMonster who m z).core ≤ s.core := by
  have h1 := potential_filter_id hm
  have h2 := Monster.taken_pot m z
  have h3 : potential [] = 0 := rfl
  cases who <;>
    simp_all [State.takeMonster, State.core, State.modifyPlayer, State.player, Player.weight, potential_append,
      Side.other, State.battleBudget, potential_cons] <;> omega

/-- 控制权的记录不影响怪兽的潜力 -/
theorem Take.mark_pot (h : Take) (to old : Side) (n : Option Nat) (m : Monster) :
    (h.mark to old n m).pot = m.pot := by
  unfold Take.mark
  split <;> rfl

theorem Monster.tidy_pot (m : Monster) : m.tidy.pot = m.pot := by
  unfold Monster.tidy
  split <;> rfl

theorem State.loosen_pot (s : State) (side : Side) (m : Monster) : (s.loosen side m).pot = m.pot := by
  unfold State.loosen
  dsimp only
  split
  · exact (Monster.tidy_pot _).trans rfl
  · rfl

/-- 控制权转移：移过去的话预算不变，放不下被规则破坏的话减少 -/
theorem State.handOver_core (s : State) (to : Side) (id : Nat) (z : Option Zone) (w : Bool) :
    (s.handOver to id z w).core ≤ s.core := by
  unfold State.handOver
  split
  · rename_i m hm
    split
    · exact Nat.le_refl _
    · split
      · exact State.takeMonster_core s to m _ (List.mem_of_find?_eq_some hm)
      · split
        · exact Nat.le_refl _
        · rw [State.unseen_core]
          exact Nat.le_trans (State.removeMonsters_core _ _ _ _)
            (Nat.le_of_eq (State.updateMonster_core _ _ _ _ fun _ => rfl))
  · exact Nat.le_refl _

theorem State.handAll_core {f : Monster → Monster} (hf : ∀ m, (f m).pot = m.pot) (to : Side) (w : Bool)
    (ids : List Nat) : ∀ s : State, (s.handAll to f ids w).core ≤ s.core := by
  induction ids with
  | nil => exact fun s => Nat.le_refl _
  | cons id ids ih =>
    intro s
    refine Nat.le_trans (ih _) ?_
    rw [State.updateMonster_core _ _ _ _ hf]
    exact State.handOver_core s to id none w

/-- 恢复控制权（`State.regrip`）不会增加预算 -/
theorem State.regrip_core (s : State) (w : Bool) : (s.regrip w).core ≤ s.core := by
  unfold State.regrip
  split
  · exact Nat.le_refl _
  · dsimp only
    refine Nat.le_trans (State.handAll_core Monster.tidy_pot _ _ _ _) ?_
    refine Nat.le_trans (State.handAll_core Monster.tidy_pot _ _ _ _) ?_
    rw [State.updateMonsters_core _ _ _ _ (s.loosen_pot .opp), State.updateMonsters_core _ _ _ _ (s.loosen_pot .mine)]
    exact Nat.le_refl _

/-- 交换控制权之后的怪兽：潜力不变多 -/
theorem Monster.swapped_pot (b : Bool) (m : Monster) : (m.swapped b).pot ≤ m.pot :=
  Nat.le_trans (Nat.le_of_eq rfl) (Monster.noTurn_pot_le m b)

/-- 交换控制权：双方的潜力加起来不变多 -/
theorem State.swapMonsters_core {s : State} {m n : Monster} (hm : m ∈ s.me.monsters) (hn : n ∈ s.opp.monsters)
    (z w : Zone) (b : Bool) (x : Option Source) : (s.swapMonsters m z n w b x).core ≤ s.core := by
  unfold State.swapMonsters
  split
  · exact Nat.le_refl _
  · split
    · refine Nat.le_trans (State.updateMonster_core_le _ _ _ _ (Monster.swapped_pot b)) ?_
      refine Nat.le_trans (State.updateMonster_core_le _ _ _ _ (Monster.swapped_pot b)) ?_
      refine Nat.le_trans (State.takeMonster_core _ .opp m _ ?_) (State.takeMonster_core s .mine n _ hn)
      exact List.mem_append_left _ hm
    · exact Nat.le_refl _

theorem State.swapPair_core (s : State) (a : Nat) (z : Zone) (b : Nat) (w : Zone) (up stuck : Bool)
    (x : Option Source) : (s.swapPair a z b w up stuck x).core ≤ s.core := by
  unfold State.swapPair
  split
  · rename_i hm hn
    split
    · exact Nat.le_refl _
    · exact State.swapMonsters_core (List.mem_of_find?_eq_some hm) (List.mem_of_find?_eq_some hn) _ _ _ _
  · split
    · rename_i hm hn
      split
      · exact Nat.le_refl _
      · exact State.swapMonsters_core (List.mem_of_find?_eq_some hm) (List.mem_of_find?_eq_some hn) _ _ _ _
    · exact Nat.le_refl _

theorem crossed_pot (ms : List Monster) : potential (crossed ms) ≤ potential ms := by
  suffices h : ∀ k, potential ((ms.zipIdx k).map fun (m, i) =>
      (m.taken (if m.spec.isLink then .col i else .main)).swapped false) ≤ potential ms from h 0
  induction ms with
  | nil => exact fun k => Nat.le_refl _
  | cons m ms ih =>
    intro k
    rw [List.zipIdx_cons, List.map_cons, potential_cons, potential_cons]
    have h1 := Monster.swapped_pot false (m.taken (if m.spec.isLink then .col k else .main))
    rw [Monster.taken_pot] at h1
    exact Nat.add_le_add h1 (ih (k + 1))

/-- 全部交换控制权：双方的潜力加起来不变多 -/
theorem State.swapAll_core (s : State) (x : Option Source) : (s.swapAll x).core ≤ s.core := by
  unfold State.swapAll
  split
  · have h1 := crossed_pot s.me.monsters
    have h2 := crossed_pot s.opp.monsters
    simp only [State.core, Player.weight, State.battleBudget]
    omega
  · exact Nat.le_refl _

/-- 全部回到持有者：和控制权转移一样 -/
theorem State.returnAll_core (s : State) (x : Option Source) : (s.returnAll x).core ≤ s.core := by
  unfold State.returnAll
  dsimp only
  refine Nat.le_trans (State.handAll_core (fun _ => rfl) _ _ _ _) ?_
  refine Nat.le_trans (State.handAll_core (fun _ => rfl) _ _ _ _) ?_
  rw [State.updateMonsters_core _ _ _ (Monster.homeward .opp) fun _ => rfl,
    State.updateMonsters_core _ _ _ (Monster.homeward .mine) fun _ => rfl]
  exact Nat.le_refl _

/-- 控制权转移不改变窗口、连锁、优先权这些 -/
def State.SameCtl (s t : State) : Prop :=
  t.window = s.window ∧ t.chain = s.chain ∧ t.passes = s.passes ∧ t.resolving = s.resolving ∧
    t.priority = s.priority ∧ (s.pending.isEmpty = false → t.pending.isEmpty = false)

theorem State.SameCtl.refl (s : State) : s.SameCtl s := ⟨rfl, rfl, rfl, rfl, rfl, id⟩

theorem State.SameCtl.trans {s t u : State} (h1 : s.SameCtl t) (h2 : t.SameCtl u) : s.SameCtl u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, fun h => h2.2.2.2.2.2 (h1.2.2.2.2.2 h)⟩

theorem State.sinkSummoned_core (s : State) (hit : Monster → Bool) :
    (s.sinkSummoned hit).core ≤ s.core + 82 * 7 := by
  unfold State.sinkSummoned
  dsimp only
  split
  · exact Nat.le_add_right _ _
  · rename_i h7
    refine Nat.le_trans (State.detach_core _ _) ?_
    rw [State.modifyPlayer_core_eq _ _ _ fun p => Player.bury_weight _ _]
    apply State.modifyPlayer_core_add
    rw [Player.bury_weight]
    refine Nat.le_trans (Player.sink_weight _ _) ?_
    rw [stCount_map_toCard, List.length_map]
    have h1 := potential_filter_le (s.player .mine).monsters (fun m => !hit m)
    have h2 := List.length_filter_le (fun m : Monster => !m.token) (s.me.monsters.filter hit)
    simp only [Player.weight]
    omega

/-- 召唤无效：怪兽离场，送去墓地、除外的话预算不会增加；回到手卡的话（只有 1 只）最多 +82，回到卡组的话（最多 7 只）
每只最多 +82 -/
theorem State.negateSummon_core (s : State) (who : Side) (ids : List Nat) (flip : Bool) (f : MonsterFilter)
    (fate : Fate) : (s.negateSummon who ids flip f fate).core ≤ s.core + (Effect.negateSummon f fate).growth := by
  unfold State.negateSummon
  cases fate with
  | hand =>
    rw [show (Effect.negateSummon f .hand).growth = 82 from rfl]
    dsimp only
    split
    · have := State.bounceMonster_core s .mine ‹Monster›
      omega
    · omega
  | deck =>
    rw [show (Effect.negateSummon f .deck).growth = 82 * 7 from rfl]
    dsimp only
    split
    · split
      · have := State.bounceMonster_core s .mine ‹Monster› .deck
        omega
      · omega
    · exact State.sinkSummoned_core _ _
  | destroy | banish =>
    dsimp only
    split
    · exact Nat.le_trans (State.removeMonsters_core _ _ _ _) (Nat.le_add_right _ _)
    rw [State.addPending_core]
    have hF := potential_filter_fires s.me.monsters (fun m => ids.contains m.id && f.matches who .mine m)
      (fun m => m.fires .mine .negated) (fun m => m.fires_negated_pot .mine)
    have hs : ∀ l : List Monster, pendWeight (l.flatMap fun m => m.fires .mine .negated) =
        4 * (l.flatMap fun m => m.fires .mine .negated).length := fun l => pendWeight_eq _
    refine Nat.le_trans (Nat.add_le_add_right (State.detach_core _ _) _) ?_
    rw [State.modifyPlayer_core_eq _ _ _ fun p => Player.bury_weight _ _]
    have h1 : (Fate.destroy == Fate.banish) = false := rfl
    have h2 : (Fate.banish == Fate.banish) = true := rfl
    have h0 : pendWeight [] = 0 := rfl
    simp only [State.core, State.modifyPlayer, Player.weight, Player.bury, State.battleBudget, hs, h0, h1, h2,
      Bool.false_eq_true, ↓reduceIte] at hF ⊢
    omega

theorem swarmMonsters_length (w : Swarm) (id : Nat) (cds : List (Card × Bool)) :
    (swarmMonsters w id cds).length ≤ cds.length := by
  induction cds generalizing id with
  | nil => simp [swarmMonsters]
  | cons x rest ih =>
    obtain ⟨c, d⟩ := x
    simp only [swarmMonsters]
    split
    · have := ih (id + 1)
      simp only [List.length_cons]
      omega
    · have := ih id
      simp only [List.length_cons]
      omega

/-- 任意数量特殊召唤上场的怪兽：每只最多 78（`Monster.swarm_pot`） -/
theorem swarmMonsters_weight {how : SpHow} (w : Swarm) (who : Side) (id : Nat) (cds : List (Card × Bool)) :
    potential (swarmMonsters w id cds) +
      pendWeight ((swarmMonsters w id cds).flatMap fun m => if m.faceUp then m.fires who (.specialSummon how) else []) ≤
      78 * (swarmMonsters w id cds).length := by
  induction cds generalizing id with
  | nil => simp [swarmMonsters, potential]
  | cons x rest ih =>
    obtain ⟨c, d⟩ := x
    simp only [swarmMonsters]
    split
    · rename_i spec _
      have h := ih (id + 1)
      have hm := Monster.swarm_pot (how := how)
        (Monster.doze { id, name := c.name, spec, series := c.series, pos := w.posOf d, summoned := true,
                        sp := some (if w.fromHand then .hand else .deck) }) who rfl rfl
      simp only [List.flatMap_cons, pendWeight_append, potential_cons, List.length_cons]
      omega
    · exact ih id

theorem groupMonsters_length (r : GroupCall) (b : Bool) (id : Nat) (cs : List Card) :
    (groupMonsters r b id cs).length ≤ cs.length := by
  induction cs generalizing id with
  | nil => simp [groupMonsters]
  | cons c rest ih =>
    simp only [groupMonsters]
    split
    · have := ih (id + 1)
      simp only [List.length_cons]
      omega
    · have := ih id
      simp only [List.length_cons]
      omega

/-- 从墓地一起特殊召唤上场的怪兽：每只最多 78（`Monster.spFires_pot`） -/
theorem groupMonsters_weight (r : GroupCall) (b : Bool) (who : Side) (id : Nat) (cs : List Card) :
    potential (groupMonsters r b id cs) + pendWeight ((groupMonsters r b id cs).flatMap (·.spFires who)) ≤
      78 * (groupMonsters r b id cs).length := by
  induction cs generalizing id with
  | nil => simp [groupMonsters, potential]
  | cons c rest ih =>
    simp only [groupMonsters]
    split
    · rename_i spec _
      have h := ih (id + 1)
      have hm := Monster.spFires_pot (Monster.negateIf r.neg (Monster.doze
        { id, name := c.name, spec, series := c.series, summoned := true, foreign := b, limit := r.lim,
          pos := if r.dfn then .defense else .attack, sp := some .grave })) who (by cases r.neg <;> rfl)
        (by cases r.neg <;> rfl)
      simp only [List.flatMap_cons, pendWeight_append, potential_cons, List.length_cons]
      omega
    · exact ih id

/-- 从一方的墓地一起特殊召唤（`State.recallFrom`）：墓地的卡不算预算，上场的怪兽每只最多 +78 -/
theorem State.recallFrom_core (s : State) (who side : Side) (r : GroupCall) (is : List Nat) :
    (s.recallFrom who side r is).core ≤ s.core + 78 * is.length := by
  unfold State.recallFrom
  simp only
  rw [State.addPending_core]
  have hw := groupMonsters_weight r (side != who) who s.nextId (pickIdxs is (s.player side).grave)
  have hl := groupMonsters_length r (side != who) s.nextId (pickIdxs is (s.player side).grave)
  have hp := length_pickIdxs_le0 is (s.player side).grave
  generalize groupMonsters r (side != who) s.nextId _ = ms at hw hl ⊢
  generalize pendWeight _ = pw at hw ⊢
  have h1 : (s.modifyPlayer side fun p => { p with grave := dropIdxs is p.grave }).core = s.core :=
    State.modifyPlayer_core_eq _ _ _ fun _ => rfl
  have h2 := State.modifyPlayer_core_add (s.modifyPlayer side fun p => { p with grave := dropIdxs is p.grave }) who
    (fun p => { p with monsters := p.monsters ++ ms, specials := p.specials ++ ms.map fun m => ⟨m.toCard, .effect⟩ })
    (potential ms) (by simp only [Player.weight, potential_append]; omega)
  rw [h1] at h2
  refine Nat.le_trans (Nat.add_le_add_right (State.core_noteGrave (State.core_nextId_eq _ _ ▸ h2)) _) ?_
  omega

/-- 作为对象的墓地的怪兽一起特殊召唤（`State.callGraves`）：最多 `Graves.most` 只 -/
theorem State.callGraves_core (s : State) (who : Side) (g : Graves) (r : GroupCall) (xs ys : List (Nat × Card)) :
    (s.callGraves who g r xs ys).core ≤ s.core + 78 * g.most := by
  unfold State.callGraves
  dsimp only
  split
  · exact Nat.le_add_right _ _
  · have hn : s.recallRoom who g ≤ g.most := Nat.min_le_right _ _
    generalize s.recallRoom who g = n at hn ⊢
    generalize s.recallable who .mine xs = a
    generalize s.recallable who .opp ys = b
    have h1 := s.recallFrom_core who .mine r (a.take n)
    have h2 := (s.recallFrom who .mine r (a.take n)).recallFrom_core who .opp r (b.take (n - a.length))
    simp only [List.length_take] at h1 h2
    omega

/-- 盖放 1 张卡（`State.layOne`）：盖放着的卡 82，魔法陷阱卡再加 4 -/
theorem State.layOne_core (s : State) (who : Side) (z : SetHow) (c : Card) :
    (s.layOne who z c).core ≤ s.core + 86 := by
  unfold State.layOne
  dsimp only
  generalize ht : (if c.kind.isField = true then
    s.dropSpellTraps who (fun x => x.card.kind.isField) false false else s) = t
  have h1 : t.core ≤ s.core := by
    subst ht
    split
    · exact State.dropSpellTraps_core _ _ _ _ _
    · exact Nat.le_refl _
  refine State.core_nextId (Nat.le_trans (State.modifyPlayer_core_add _ _ _ 86 ?_) (Nat.add_le_add_right h1 _))
  simp only [Player.weight]
  rw [faceDowns_append_down _ _ rfl, leaveUps_append_down _ _ rfl]
  omega

/-- 依次盖放几张卡：每张最多 86 -/
theorem State.layAll_core (who : Side) (z : SetHow) (cs : List Card) (s : State) :
    (cs.foldl (fun t c => t.layOne who z c) s).core ≤ s.core + 86 * cs.length := by
  induction cs generalizing s with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have h1 := ih (s.layOne who z c)
    have h2 := s.layOne_core who z c
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- 盖放墓地的卡（`State.layGraves`）：最多 `Graves.most` 张 -/
theorem State.layGraves_core (s : State) (who : Side) (g : Graves) (z : SetHow) (xs ys : List (Nat × Card)) :
    (s.layGraves who g z xs ys).core ≤ s.core + 86 * g.most := by
  unfold State.layGraves
  dsimp only
  refine Nat.le_trans (State.layAll_core _ _ _ _) (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ ?_))
  · exact Nat.le_of_eq (State.modifyPlayer_core_eq s who (fun p => { p with grave := dropIdxs _ p.grave }) fun _ => rfl)
  · rw [List.length_take]
    exact Nat.min_le_left _ _

/-- 处理 `Effect.graves`（`State.workGraves`） -/
theorem State.workGraves_core (s : State) (who : Side) (g : Graves) (xs ys : List (Nat × Card)) :
    (s.workGraves who g xs ys).core ≤ s.core + (Effect.graves g).growth := by
  unfold State.workGraves
  split
  · rename_i r hr
    refine Nat.le_trans (s.callGraves_core who g r xs ys) ?_
    simp only [Effect.growth, Graves.light, hr, Option.isNone_some, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    omega
  · rename_i z _ hz
    refine Nat.le_trans (s.layGraves_core who g z xs ys) ?_
    simp only [Effect.growth, Graves.light, hz, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Nat.le_refl]
  · exact s.sendGraves_core g xs ys

/-- 任意数量特殊召唤（`State.swarmIn`）：选的卡离开卡组（手卡），每张 -82，上场的怪兽每只最多 +78
（`swarmMonsters_weight`），预算不会增加 -/
theorem State.swarmIn_core (s : State) (who : Side) (w : Swarm) (ps : List (Nat × Bool)) :
    (s.swarmIn who w ps).core ≤ s.core := by
  unfold State.swarmIn
  simp only
  rw [State.addPending_core, State.core_nextId_eq]
  have hw := swarmMonsters_weight (how := .effect) w who s.nextId
    ((pickIdxs (ps.map Prod.fst) (w.src (s.player who))).zip (ps.map Prod.snd))
  have hl := swarmMonsters_length w s.nextId
    ((pickIdxs (ps.map Prod.fst) (w.src (s.player who))).zip (ps.map Prod.snd))
  have hz := List.length_zip (l₁ := pickIdxs (ps.map Prod.fst) (w.src (s.player who))) (l₂ := ps.map Prod.snd)
  have hpd := length_pickIdxs_add_dropIdxs (ps.map Prod.fst) (w.src (s.player who)) 0
  have hst := stCount_dropIdxs_le (ps.map Prod.fst) (w.src (s.player who)) 0
  generalize swarmMonsters w s.nextId _ = ms at hw hl ⊢
  generalize pendWeight _ = pw at hw ⊢
  generalize (pickIdxs (ps.map Prod.fst) (w.src (s.player who))).length = k at hz hpd
  unfold Swarm.src at hpd hst
  cases hf : w.fromHand <;> cases who <;>
    simp only [hf, Bool.false_eq_true, ↓reduceIte, State.core, State.modifyPlayer, State.player, Player.weight,
      potential_append, State.battleBudget] at hpd hst ⊢ <;>
    omega

/-- 任意数量特殊召唤（`Effect.swarm`）：给与伤害、回复基本分不影响预算，特殊召唤不会让预算增加 -/
theorem State.swarm_core (s : State) (who : Side) (w : Swarm) (r : Option Ref) (src : Option Source) :
    (s.resolve who (.swarm w) r src).core ≤ s.core := by
  have hlp : ((s.modifyPlayer who.other fun x => x.damage (s.takes who.other w.burn)).modifyPlayer who
      fun x => x.heal w.heal).core = s.core := by
    rw [State.modifyPlayer_core_eq _ _ (fun x => x.heal w.heal) (fun p => rfl),
      State.modifyPlayer_core_eq _ _ (fun x => x.damage (s.takes who.other w.burn)) (fun p => rfl)]
  cases r with
  | none => simp only [State.resolve]; exact Nat.le_of_eq hlp
  | some x =>
    cases x with
    | many ps =>
      simp only [State.resolve]
      split
      · rw [State.modifyPlayer_core_eq _ _ (fun x => x.damage _) (fun p => rfl)]
        exact Nat.le_trans (State.swarmIn_core _ _ _ _) (Nat.le_of_eq hlp)
      · exact Nat.le_of_eq hlp
    | _ => simp only [State.resolve]; exact Nat.le_of_eq hlp

/-- 这回合自己不受伤害（`Effect.relief`）：玩家的那一部分不算预算 -/
theorem Player.relieve_weight (p : Player) (z : Relief) (x : Option Source) : (p.relieve z x).weight = p.weight := rfl

/-- 这回合自己不受伤害（`Effect.relief`）：怪兽的那一部分不改变潜力 -/
theorem Monster.relieved_pot (m : Monster) (z : Relief) : (m.relieved z).pot = m.pot := by
  unfold Monster.relieved
  split <;> rfl

/-- 盖放的卡这回合不能发动（`Player.jamSets`）不算预算 -/
theorem Player.jamSets_weight (p : Player) (ids : List Nat) : (p.jamSets ids).weight = p.weight := by
  have h : ∀ c : SetCard, (if ids.contains c.id && !c.faceUp then { c with jammed := true } else c).faceUp = c.faceUp ∧
      (if ids.contains c.id && !c.faceUp then { c with jammed := true } else c).card = c.card := by
    intro c; split <;> exact ⟨rfl, rfl⟩
  have hf : faceDowns (p.jamSets ids).spellTraps = faceDowns p.spellTraps := by
    unfold Player.jamSets faceDowns
    rw [List.countP_map]
    congr 1
    funext c
    simp only [Function.comp_apply]
    rw [(h c).1]
  have hl : leaveUps (p.jamSets ids).spellTraps = leaveUps p.spellTraps := leaveUps_map _ _ h
  unfold Player.weight
  rw [hf, hl]
  rfl

/-- 不受伤害、不能发动（`Effect.relief`、`Effect.jam`）的结算不改变预算 -/
theorem State.relief_core (s : State) (who : Side) (z : Relief) (r : Option Ref) (x : Option Source) :
    (s.resolve who (.relief z) r x).core = s.core := by
  simp only [State.resolve]
  split <;> split
  · rfl
  · rw [State.updateMonster_core _ _ _ (fun m => m.relieved z) fun m => m.relieved_pot z,
      State.updateMonster_core _ _ _ (fun m => m.relieved z) fun m => m.relieved_pot z, State.tax_core]
    exact State.modifyPlayer_core_eq _ _ _ fun p => p.relieve_weight z x
  · rfl
  · rw [State.tax_core]
    exact State.modifyPlayer_core_eq _ _ _ fun p => p.relieve_weight z x

theorem State.jam_core (s : State) (who : Side) (fs : List FieldFilter) (hold : Bool) (r : Option Ref)
    (x : Option Source) : (s.resolve who (.jam fs hold) r x).core = s.core := by
  rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve]
  split
  · split
    · rename_i js _ i _
      have hp : ∀ (js : List Nat) (m : Monster),
          (if m.faceUp then { m with jams := m.jams ++ js } else m).pot = m.pot := by
        intro js m; split <;> rfl
      rw [State.updateMonster_core _ _ _ _ (hp _), State.updateMonster_core _ _ _ _ (hp _)]
    · rfl
  · rw [State.modifyPlayer_core_eq _ _ (·.jamSets _) fun p => p.jamSets_weight _,
      State.modifyPlayer_core_eq _ _ (·.jamSets _) fun p => p.jamSets_weight _]

/-- 魔法·陷阱卡处理完之后对方不受伤害（`State.spareFoe`）：预算不变 -/
theorem State.spareFoe_core (s : State) (who : Side) (c : Option Card) : (s.spareFoe who c).core = s.core := by
  unfold State.spareFoe
  split
  · exact State.modifyPlayer_core_eq _ _ _ fun _ => rfl
  · rfl

/-- 这回合的保护（`Effect.ward`）不算预算；对象先变成表侧守备表示的话预算也不会增加 -/
theorem State.ward_core (s : State) (who : Side) (to : WardFor) (ws : List Ward) (r : Option Ref)
    (src : Option Source) :
    (s.resolve who (.ward to ws) r src).core ≤ s.core := by
  cases to with
  | field f => simp only [State.resolve, State.wardBy]; core_le
  | now f => simp only [State.resolve, State.wardBy]; core_le
  | one f turn blunt up =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> cases turn <;>
      simp only [State.resolve, State.wardBy, ↓reduceIte, Bool.false_eq_true] <;> core_le

set_option maxHeartbeats 4000000 in
/-- 攻击力、守备力的变化和连带的（`Monster.raisedBy`）：潜力不变多 -/
theorem Monster.raisedBy_pot_le (who : Side) (r : Raise) (k : Nat) (m : Monster) :
    (Monster.raisedBy who r k m).pot ≤ m.pot := by
  unfold Monster.raisedBy
  rw [Monster.exempted_pot]
  exact Nat.le_trans (Monster.negateIf_pot_le _ _) (Nat.le_of_eq (Monster.raised_pot r k m))

/-- 双方各自从手卡选卡送去墓地（`Player.deal`）的时候一方的处理：抽卡不改变预算，送去墓地的每张 -82 -/
theorem Player.deal_weight (p : Player) (d : Deal) (hs : List Nat) :
    (p.deal d hs).weight + 82 * (pickIdxs hs (p.draw d.first).hand).length ≤ p.weight := by
  unfold Player.deal
  rw [Player.draw_weight]
  exact p.drawDiscard_weight d.first hs

/-- 双方各自从手卡选卡送去墓地的第二步（`Effect.dealt`）：预算不增加，送去墓地的卡比它们诱发的效果重 -/
theorem State.dealt_core (s : State) (who : Side) (d : Deal) (gs hs : List Nat) (src : Option Source) :
    (s.resolve who (.dealt d gs) (some (.discard hs)) src).core ≤ s.core := by
  simp only [State.resolve]
  generalize d.lead who = a
  split
  · rw [State.addPending_core]
    have h1 := (s.player a).deal_weight d gs
    have h2 := (s.player a.other).deal_weight d hs
    have h3 : pendWeight (if d.discard = true then
        discardFires a true (a != who) (pickIdxs gs ((s.player a).draw d.first).hand) ++
          discardFires a.other true (a.other != who) (pickIdxs hs ((s.player a.other).draw d.first).hand) else []) ≤
        4 * (pickIdxs gs ((s.player a).draw d.first).hand).length +
          4 * (pickIdxs hs ((s.player a.other).draw d.first).hand).length := by
      split
      · rw [pendWeight_append]
        exact Nat.add_le_add (discardFires_weight _ _ _ _) (discardFires_weight _ _ _ _)
      · simp
    generalize pendWeight _ = w at h3 ⊢
    cases a <;>
      simp only [State.core, State.modifyPlayer, State.player, Side.other, State.battleBudget] at h1 h2 h3 ⊢ <;>
      omega
  · exact Nat.le_refl _

/-- 把怪兽送去墓地（`State.sendOff`）：离场的怪兽诱发的效果用的是它们留着的预算，伤害不算预算 -/
theorem State.sendOff_core (s : State) (who : Side) (h : Send) (id : Nat) (src : Option Source) :
    (s.sendOff who h id src).core ≤ s.core := by
  unfold State.sendOff
  dsimp only
  split
  · exact State.core_modifyPlayer (fun p => rfl)
      (State.core_removeMonsters (State.core_removeMonsters (Nat.le_refl _)))
  · exact State.core_removeMonsters (State.core_removeMonsters (Nat.le_refl _))

/-- 没有伤害的话什么都不变 -/
@[simp] theorem State.burnIf_none (s : State) (side : Side) (cs : List Card) : s.burnIf side none cs = s := rfl

/-- 伤害不算预算 -/
theorem State.burnIf_core (s : State) (side : Side) (q : Option (CardFilter × Nat)) (cs : List Card) :
    (s.burnIf side q cs).core = s.core := by
  unfold State.burnIf
  split
  · split
    · cases side <;> rfl
    · rfl
  · rfl

/-- 以怪兽为对象送去墓地的效果结算时预算不会增加 -/
theorem State.sendMonster_core (s : State) (who : Side) (h : Send) (r : Option Ref) (src : Option Source) :
    (s.resolve who (.sendMonster h) r src).core ≤ s.core := by
  have key : ∀ (id : Nat) (g : Grow),
      ((s.updateMonster .mine id (·.grown g g.n)).updateMonster .opp id (·.grown g g.n)).core = s.core := by
    intro id g
    rw [State.updateMonster_core _ _ _ (·.grown g g.n) (fun m => Monster.grown_pot g g.n m),
      State.updateMonster_core _ _ _ (·.grown g g.n) (fun m => Monster.grown_pot g g.n m)]
  unfold State.resolve
  split <;> try contradiction
  · exact State.sendOff_core _ _ _ _ _
  · dsimp only
    unfold State.sendBy
    split
    · split
      · split
        · exact Nat.le_trans (State.sendOff_core _ _ _ _ _) (Nat.le_of_eq (key _ _))
        · exact Nat.le_refl _
      · split
        · exact State.sendOff_core _ _ _ _ _
        · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- 攻击结束（`State.dropAttack`）：这次攻击留着的预算没有了 -/
theorem State.dropAttack_core (s : State) (b : Attack) : (s.dropAttack b).core ≤ s.core := by
  unfold State.dropAttack
  split
  · simp only [State.core, State.battleBudget]
    split <;> omega
  · exact Nat.le_refl _

/-- 战斗阶段结束（`State.endBattle`）：攻击留着的预算没有了 -/
theorem State.endBattle_core (s : State) : s.endBattle.core ≤ s.core := by
  unfold State.endBattle
  split
  · split
    · have h := State.endBattlePhase_core { s with battle := none }
      have h2 : ({ s with battle := none } : State).core ≤ s.core := by
        simp only [State.core, State.battleBudget]
        split <;> omega
      omega
    · exact Nat.le_refl s.core
  · exact Nat.le_refl _

/-- No.39 希望皇 霍普·源望的攻击力上升（`State.rankUp`）：预算不变 -/
theorem State.rankUp_core (s : State) (who : Side) (self : Option Nat) (id n : Nat) :
    (s.rankUp who self id n).core = s.core := by
  unfold State.rankUp
  split
  · split
    · exact State.updateMonster_core _ _ _ _ fun m => by
        split
        · exact Monster.grown_pot _ _ _
        · rfl
    · rfl
  · rfl

/-- 攻击无效（`State.cancelAttack`）：这次攻击留着的预算没有了 -/
theorem State.cancelAttack_core (s : State) : s.cancelAttack.core ≤ s.core := by
  unfold State.cancelAttack
  split
  · split
    · exact State.dropAttack_core _ _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- 改变攻击对象（`State.redirect`）不改变预算 -/
theorem State.redirect_core (s : State) (x : Option Source) (t : Option Nat) : (s.redirect x t).core = s.core := by
  unfold State.redirect
  split
  · rename_i b hb
    split
    · simp only [State.core, State.battleBudget, hb]
    · rfl
  · rfl

/-- 破坏攻击的怪兽（和攻击对象），给与伤害或者回复基本分（`State.smite`）：预算不会增加 -/
theorem State.smite_core (s : State) (who : Side) (z : Smite) (a : Nat) (d : Option Nat) (x : Option Source) :
    (s.smite who z a d x).core ≤ s.core := by
  unfold State.smite
  split
  · split
    · dsimp only
      have h : ∀ f g : Monster → Bool, ((s.removeMonsters who f).removeMonsters who.other g).core ≤ s.core :=
        fun f g => Nat.le_trans (State.removeMonsters_core _ _ _ _) (State.removeMonsters_core _ _ _ _)
      split
      · exact State.core_modifyPlayer (fun _ => rfl) (State.core_modifyPlayer (fun _ => rfl) (h _ _))
      · exact State.core_modifyPlayer (fun _ => rfl) (h _ _)
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- 自己可以多攻击（`Effect.strikes`）不增加预算 -/
theorem State.strikesBy_core (s : State) (who : Side) (k : Strikes) (id : Nat) :
    (s.strikesBy who k id).core ≤ s.core := by
  cases k with
  | twice =>
    have h : ∀ m : Monster, (if m.faceUp then { m with twice := true } else m).pot ≤ m.pot := by
      intro m
      split <;> exact Nat.le_refl _
    exact Nat.le_trans (State.updateMonster_core_le _ _ _ _ h) (State.updateMonster_core_le _ _ _ _ h)
  | encore foes => exact State.updateMonster_core_le s who id _ fun _ => Nat.le_refl _

/-- 改变攻击对象的效果（`Effect.redirect`）：给与伤害、换攻击对象都不改变预算 -/
theorem State.resolve_redirect_core (s : State) (who : Side) (z : Redirect) (r : Option Ref) (src : Option Source) :
    (s.resolve who (.redirect z) r src).core = s.core := by
  have key : ∀ burn, (s.resolve who (.redirect (.direct burn)) r src).core = s.core := by
    intro burn
    cases burn
    · simp only [State.resolve, State.redirectBy, Bool.false_eq_true, ↓reduceIte]
      exact State.redirect_core _ _ _
    · simp only [State.resolve, State.redirectBy, ↓reduceIte]
      split
      · split
        · split
          · exact (State.redirect_core _ _ _).trans (State.modifyPlayer_core_eq _ _ _ (fun _ => rfl))
          · rfl
        · rfl
      · rfl
  rcases z with ⟨burn⟩ | _ | _
  · exact key burn
  all_goals
    rcases r with _ | r
    · rfl
    · cases r <;> first | rfl | exact State.redirect_core _ _ _

/-- 手卡的卡丢弃、送去墓地（`More.toss`）：每张 -82；放回卡组最下面、最上面：预算不变；
除外再抽 1 张（`Toss.trade`）也是每张 -82（抽卡不改变预算） -/
theorem Player.toss_weight (p : Player) (to : Toss) (hs : List Nat) :
    (p.toss to hs).weight + (if to = .bottom ∨ to = .top then 0 else 82 * (pickIdxs hs p.hand).length) ≤ p.weight := by
  have h1 := length_pickIdxs_add_dropIdxs hs p.hand 0
  have h2 := stCount_pickIdxs_add_dropIdxs hs p.hand 0
  have h3 := stCount_append p.deck (pickIdxs hs p.hand)
  have h4 := stCount_append (pickIdxs hs p.hand) p.deck
  cases to with
  | trade =>
    simp only [Player.toss, reduceCtorEq, or_self, ↓reduceIte]
    rw [Player.draw_weight]
    simp only [Player.weight]
    omega
  | discard | send | bottom | top =>
    simp only [Player.toss, Player.weight, List.length_append, reduceCtorEq, or_false, or_true, or_self, ↓reduceIte, h3,
      h4]
    omega

theorem getElem?_updateAt_self {α : Type} (f : α → α) : ∀ (l : List α) (i : Nat), (updateAt f l i)[i]? = l[i]?.map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => by simp [updateAt, getElem?_updateAt_self f xs n]

theorem State.detachMats_monsters (s : State) (who : Side) (i : Nat) (ds : List Nat) {m : Monster}
    (hm : (s.player who).monsters[i]? = some m) :
    ((s.detachMats who i ds).player who).monsters = updateAt (Monster.dropMats ds) (s.player who).monsters i := by
  unfold State.detachMats
  rw [hm]
  cases who <;> rfl

theorem State.detachMats_getElem (s : State) (who : Side) (i : Nat) (ds : List Nat) {m : Monster}
    (hm : (s.player who).monsters[i]? = some m) :
    ((s.detachMats who i ds).player who).monsters[i]? = some (m.dropMats ds) := by
  rw [State.detachMats_monsters s who i ds hm, getElem?_updateAt_self, hm]
  rfl

theorem State.detachMats_chain (s : State) (who : Side) (i : Nat) (ds : List Nat) :
    (s.detachMats who i ds).chain = s.chain := by
  unfold State.detachMats
  split
  · cases who <;> rfl
  · rfl

/-- 取除超量素材的怪兽：每个 -4 -/
theorem Monster.dropMats_pot (m : Monster) (ds : List Nat) :
    (m.dropMats ds).pot + 4 * (pickIdxs ds m.xyzMats).length = m.pot := by
  have h := length_pickIdxs_add_dropIdxs ds m.xyzMats 0
  have hr : (m.dropMats ds).reserve = m.reserve := rfl
  have ho : (m.dropMats ds).onceReserve = m.onceReserve := rfl
  have hx : (m.dropMats ds).xyzMats = dropIdxs ds m.xyzMats := rfl
  have ha : (m.dropMats ds).attacks = m.attacks := rfl
  have hs : ((m.dropMats ds).summoned || (m.dropMats ds).posChanged) = (m.summoned || m.posChanged) := rfl
  simp only [Monster.pot, hr, ho, hx, ha, hs]
  omega

/-- 得到超量素材的怪兽：每个 +4 -/
theorem Monster.addMats_pot (cs : List (Card × Bool)) (m : Monster) :
    (m.addMats cs).pot = m.pot + 4 * cs.length := by
  have hr : (m.addMats cs).reserve = m.reserve := rfl
  have ho : (m.addMats cs).onceReserve = m.onceReserve := rfl
  have hx : (m.addMats cs).xyzMats = m.xyzMats ++ cs := rfl
  have ha : (m.addMats cs).attacks = m.attacks := rfl
  have hs : ((m.addMats cs).summoned || (m.addMats cs).posChanged) = (m.summoned || m.posChanged) := rfl
  simp only [Monster.pot, hr, ho, hx, ha, hs, List.length_append]
  omega

/-- 取除超量素材：每个 -4（送去墓地的卡不计入预算） -/
theorem State.detachMats_core (s : State) (who : Side) (i : Nat) (ds : List Nat) {m : Monster}
    (hm : (s.player who).monsters[i]? = some m) :
    (s.detachMats who i ds).core + 4 * (pickIdxs ds m.xyzMats).length = s.core := by
  have h1 := potential_updateAt (Monster.dropMats ds) hm
  have h3 := m.dropMats_pot ds
  unfold State.detachMats
  rw [hm]
  cases who <;>
    simp only [State.core, State.modifyPlayer, State.player, Player.weight, State.battleBudget, Side.other] at h1 ⊢ <;>
    omega

theorem State.detachMats_core_le (s : State) (who : Side) (i : Nat) (ds : List Nat) :
    (s.detachMats who i ds).core ≤ s.core := by
  cases hm : (s.player who).monsters[i]? with
  | none => simp [State.detachMats, hm]
  | some m =>
    have := State.detachMats_core s who i ds hm
    omega

/-- 取除几只怪兽的超量素材（`State.stripMats`）：一只一只地取除（`State.detachMats`） -/
theorem State.stripMats_ind {P : State → Prop} (s : State) (who : Side) (ks : List Nat) (h0 : P s)
    (h : ∀ t i ds, P t → P (t.detachMats who i ds)) : P (s.stripMats who ks) := by
  unfold State.stripMats
  generalize List.range 7 = l
  induction l generalizing s with
  | nil => exact h0
  | cons i l ih =>
    refine ih _ ?_
    dsimp only
    split
    · exact h0
    · exact h _ _ _ h0

theorem State.stripMats_core (s : State) (who : Side) (ks : List Nat) : (s.stripMats who ks).core ≤ s.core :=
  State.stripMats_ind (P := fun t => t.core ≤ s.core) s who ks (Nat.le_refl _) fun t i ds h =>
    Nat.le_trans (State.detachMats_core_le t who i ds) h

/-- 场上的怪兽得到超量素材（`State.layOn`）：每个 +4 -/
theorem State.layOn_core (s : State) (id : Nat) (cs : List (Card × Side)) :
    (s.layOn id cs).core ≤ s.core + 4 * cs.length := by
  unfold State.layOn
  split
  · refine State.modifyPlayer_core_add _ _ _ _ ?_
    rename_i w _ _
    have h := potential_updateAt_le (Monster.addMats (cs.map fun c => (c.1.layer, c.2 != w))) (4 * cs.length)
      (fun m => Nat.le_of_eq (by rw [m.addMats_pot, List.length_map]))
      (s.player w).monsters ((s.player w).monsters.findIdx (·.id == id))
    simp only [Player.weight]
    omega
  · exact Nat.le_add_right _ _

theorem State.findMon_mem {s : State} {id : Nat} {w : Side} {m : Monster} (h : s.findMon id = some (w, m)) :
    m ∈ (s.player w).monsters := by
  unfold State.findMon at h
  cases h1 : s.me.monster? id with
  | some x =>
    simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact List.mem_of_find?_eq_some h1
  | none =>
    simp only [h1, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨x, hx, rfl, rfl⟩ := h
    exact List.mem_of_find?_eq_some hx

/-- 场上的怪兽成为超量素材：它自己（至少 4）变成素材的 4 -/
theorem State.sinkUnder_core (s : State) (id : Nat) (side : Side) (m : Monster)
    (hm : m ∈ (s.player side).monsters) : (s.sinkUnder id side m).core ≤ s.core := by
  have h1 := potential_filter_id hm
  have h2 : 4 ≤ m.pot := by simp only [Monster.pot]; omega
  have h3 := State.modifyPlayer_core_sub s side (fun p =>
    { p with monsters := p.monsters.filter (·.id != m.id),
             grave := p.grave ++ (m.xyzMats.filter fun x => !x.2).map Prod.fst }) 4
    (by simp only [Player.weight]; omega)
  unfold State.sinkUnder
  refine Nat.le_trans (State.layOn_core _ _ _) (Nat.le_trans (Nat.add_le_add_right (State.core_detach
    (Nat.le_of_eq (State.releaseWith_core _ _ _ _))) _) ?_)
  rw [State.modifyPlayer_core_eq]
  · exact h3
  · exact fun _ => rfl

/-- 把卡变成超量素材（`State.stack`）：墓地的卡不计入预算，成为素材的话 +4，别的不增加 -/
theorem State.stack_core (s : State) (who : Side) (k : Stack) (r : Option Ref) (x : Option Source) :
    (s.stack who k r x).core ≤ s.core + 4 * k.what.gains.toNat := by
  unfold State.stack
  split
  · split
    · exact Nat.le_add_right _ _
    · split
      · -- 墓地的这张卡自己
        rename_i hw _
        rw [hw]
        split
        · refine Nat.le_trans (State.layOn_core _ _ _) (Nat.add_le_add_right ?_ _)
          exact State.core_noteGrave (State.core_modifyPlayer (fun _ => rfl) (Nat.le_refl _))
        · exact Nat.le_add_right _ _
      all_goals first
        | (refine Nat.le_trans ?_ (Nat.le_add_right _ _)
           split
           · rename_i hd
             split
             · exact State.sinkUnder_core _ _ _ _ (State.findMon_mem hd)
             · exact Nat.le_refl _
           · exact Nat.le_refl _)
        | skip
      · -- 从手卡选
        rename_i hs _ _
        refine Nat.le_trans ?_ (Nat.le_add_right _ _)
        refine Nat.le_trans (State.layOn_core _ _ _) ?_
        have h1 := length_pickIdxs_add_dropIdxs hs (s.player who).hand 0
        have h2 := stCount_dropIdxs_le hs (s.player who).hand 0
        rw [List.length_map]
        exact State.modifyPlayer_core_sub _ _ _ _ (by simp only [Player.weight]; omega)
      · -- 从卡组选
        refine Nat.le_trans ?_ (Nat.le_add_right _ _)
        split
        · rename_i c _ _ _ hc
          have h1 := length_erase_of_contains hc
          have h2 := stCount_erase_le (s.player who).deck c
          exact Nat.le_trans (State.layOn_core _ _ _)
            (State.modifyPlayer_core_sub _ _ _ _ (by simp only [Player.weight, List.length_singleton]; omega))
        · exact Nat.le_refl _
      · -- 对方墓地的卡
        rename_i hw _
        rw [hw]
        split
        · refine Nat.le_trans (State.layOn_core _ _ _) (Nat.add_le_add_right ?_ _)
          exact State.core_noteGrave (State.core_modifyPlayer (fun _ => rfl) (Nat.le_refl _))
        · exact Nat.le_add_right _ _
      · -- 对方的怪兽的素材
        refine Nat.le_trans ?_ (Nat.le_add_right _ _)
        dsimp only
        split
        · rename_i c hc
          refine Nat.le_trans (State.layOn_core _ _ _) (State.modifyPlayer_core_sub _ _ _ _ ?_)
          unfold State.matAt at hc
          obtain ⟨m, hm, hc⟩ := Option.bind_eq_some_iff.1 hc
          obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hc
          have hlt := lt_length_of_getElem? hy
          generalize (_ : List Nat).headD 0 = j at hm hy hlt ⊢
          have h1 := potential_updateAt (Monster.dropMats [j / 7]) hm
          have h2 := m.dropMats_pot [j / 7]
          have h3 := length_pickIdxs_add_dropIdxs [j / 7] m.xyzMats 0
          have h4 := length_dropIdxs_lt [j / 7] m.xyzMats 0 (j / 7) List.mem_cons_self (Nat.zero_le _) (by omega)
          simp only [Player.weight, List.length_singleton]
          omega
        · exact Nat.le_refl _
      · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

/-- 苦涩的决断（`Player.dupe`）：卡组少 2 张，手卡最多多 1 张 -/
theorem Player.dupe_weight (p : Player) (c : Card) (h : p.deck.contains c = true) : (p.dupe c).weight ≤ p.weight := by
  have h1 := length_erase_of_contains h
  have h2 := stCount_erase_le p.deck c
  unfold Player.dupe
  dsimp only
  split
  · rename_i e he
    have hm : (p.deck.erase c).contains e = true := by simpa using List.mem_of_find?_eq_some he
    have h3 := length_erase_of_contains hm
    have h4 := stCount_erase_le (p.deck.erase c) e
    have h5 := stCount_append p.hand [e]
    have h6 : stCount [e] ≤ 1 := stCount_le_length _
    simp only [Player.weight, List.length_append, List.length_singleton]
    omega
  · simp only [Player.weight]
    omega

/-- 复数的卡一起回到手卡（或者 `to`；`State.bounceAll`）：每张最多让预算增加 86 -/
theorem State.bounceAll_core (s : State) (src : Option Source) (xs : List (FieldFilter × Nat)) (to : Home) :
    (s.bounceAll src xs to).core ≤ s.core + 86 * xs.length := by
  have h1 : ∀ (cs : List (Side × SetCard)) (t : State),
      (cs.foldl (fun t (y : Side × SetCard) =>
        t.modifyPlayer y.1 fun p => { p with spellTraps := p.spellTraps.erase y.2 }.back to [y.2.card]) t).core ≤
        t.core + 86 * cs.length := by
    intro cs
    induction cs with
    | nil => intro t; simp
    | cons y cs ih =>
      intro t
      refine Nat.le_trans (ih _) ?_
      have h : ∀ p : Player,
          (({ p with spellTraps := p.spellTraps.erase y.2 } : Player).back to [y.2.card]).weight ≤ p.weight + 86 := by
        intro p
        have h2 := Player.back_weight { p with spellTraps := p.spellTraps.erase y.2 } to [y.2.card]
        have h3 : stCount [y.2.card] ≤ 1 := stCount_le_length _
        have h4 := leaveUps_erase_le p.spellTraps y.2
        have h5 : faceDowns (p.spellTraps.erase y.2) ≤ faceDowns p.spellTraps :=
          (List.erase_sublist (a := y.2) (l := p.spellTraps)).countP_le
        simp only [Player.weight, List.length_singleton] at h2 ⊢
        omega
      have := h (t.player y.1)
      have : (t.modifyPlayer y.1 fun p =>
          { p with spellTraps := p.spellTraps.erase y.2 }.back to [y.2.card]).core ≤ t.core + 86 := by
        cases hy : y.1 <;> rw [hy] at this <;>
          simp only [State.core, State.modifyPlayer, State.player, State.battleBudget] at this ⊢ <;> omega
      simp only [List.length_cons]
      omega
  have h2 : ∀ (ys : List (FieldFilter × Nat)) (t : State),
      (ys.foldl (fun u x => s.bounceOf src u x to) t).core ≤ t.core + 86 * ys.length := by
    intro ys
    induction ys with
    | nil => intro t; simp
    | cons y ys ih =>
      intro t
      refine Nat.le_trans (ih _) ?_
      have : (s.bounceOf src t y to).core ≤ t.core + 86 := by
        unfold State.bounceOf
        dsimp only
        split
        · exact Nat.le_trans (State.bounceMonster_core _ _ _ _) (by omega)
        · exact Nat.le_trans (State.bounceMonster_core _ _ _ _) (by omega)
        · omega
      simp only [List.length_cons]
      omega
  have h3 : (xs.filterMap s.liftOf).length + (xs.filter fun x => (s.liftOf x).isNone).length = xs.length := by
    clear h1 h2
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases hx : s.liftOf x <;> simp [hx] <;> omega
  unfold State.bounceAll
  dsimp only
  refine Nat.le_trans (State.dropBound_core _ _) (Nat.le_trans (h2 _ _) ?_)
  have := h1 (xs.filterMap s.liftOf) s
  omega

/-- 原本的攻击力的交换、借用（`State.barter`）不改变预算 -/
theorem State.barter_core (s : State) (i j : Nat) (copy : Bool) : (s.barter i j copy).core = s.core := by
  have h1 : ∀ (x : Fix) (m : Monster), (m.fixAtk x).pot = m.pot := fun _ _ => rfl
  have h2 : ∀ (n : Option Nat) (m : Monster), ({ m with batk := n, fatk := none } : Monster).pot = m.pot :=
    fun _ _ => rfl
  unfold State.barter
  split
  · split
    · split
      · rw [State.updateMonster_core _ _ _ _ (h1 _)]
      · rw [State.updateMonster_core _ _ _ _ (h2 _), State.updateMonster_core _ _ _ _ (h2 _)]
    · rfl
  · rfl

/-- 回到手卡的那只怪兽（`State.wreathe`）：每只 +86 -/
theorem State.wreathe_core (s : State) (ids : List Nat) (j : Nat) (src : Option Source) :
    (s.wreathe ids j src).core ≤ s.core + 86 * ids.length := by
  have hp : ∀ (n : Nat) (m : Monster), (m.wreathed n).pot = m.pot := fun n m => by
    unfold Monster.wreathed
    split <;> rfl
  unfold State.wreathe
  dsimp only
  rw [State.updateMonster_core _ _ _ _ (hp _), State.updateMonster_core _ _ _ _ (hp _)]
  refine Nat.le_trans (State.bounceAll_core _ _ _ _) ?_
  rw [List.length_map]
  exact Nat.le_refl _

/-- 1 只怪兽变成里侧守备表示（`State.hideOne`）：每一方最多 +8 -/
theorem State.hideOne_core (s : State) (stuck : Bool) (id : Nat) : (s.hideOne stuck id).core ≤ s.core + 16 :=
  State.toFaceDown_core s id _ (fun m => m.hide_pot stuck) _

/-- 几只怪兽依次变成里侧守备表示（`Kick.hide`）：每只最多 +16 -/
theorem State.hideEach_core (ids : List Nat) (s : State) :
    (ids.foldl (fun t i => t.hideOne false i) s).core ≤ s.core + 16 * ids.length := by
  induction ids generalizing s with
  | nil => simp
  | cons id ids ih =>
    have h1 := ih (s.hideOne false id)
    have h2 := s.hideOne_core false id
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- 蓄积硫酸的落穴的结算（`State.acid`）：翻开以后变回里侧表示的话最多 +16 -/
theorem State.acid_core (s : State) (n id : Nat) (x : Option Source) : (s.acid n id x).core ≤ s.core + 16 := by
  unfold State.acid
  split
  · rename_i side m _
    split
    · exact Nat.le_add_right _ _
    · have h1 : (s.flipTo side id .defense).core ≤ s.core := State.core_flipTo (by decide) (Nat.le_refl _)
      dsimp only
      split
      · exact Nat.le_trans (State.core_removeMonsters (State.core_missTiming h1)) (Nat.le_add_right _ _)
      · exact Nat.le_trans (State.hideOne_core _ _ _) (Nat.add_le_add_right h1 _)
  · exact Nat.le_add_right _ _

/-- 两个对象处理方法不同的效果（`Duo`）的前一半（`State.kick`）：破坏、除外、攻击力下降不会让预算增加，回到卡组最多
+86，墓地的卡和 `Effect.graves` 一样 -/
theorem State.kick_core (s : State) (who : Side) (d : Duo) (a b : Marks) (src : Option Source) :
    (s.kick who d a b src).core ≤ s.core + 86 * d.extra := by
  unfold State.kick Duo.extra
  dsimp only
  split
  · exact Nat.le_trans (Nat.le_of_eq (State.barter_core _ _ _ _)) (Nat.le_add_right _ _)
  · exact Nat.le_trans (Nat.le_of_eq (State.barter_core _ _ _ _)) (Nat.le_add_right _ _)
  · rename_i hd
    refine Nat.le_trans (State.wreathe_core _ _ _ _) ?_
    simp only [hd, List.length_take]
    omega
  · rename_i hd
    refine Nat.le_trans (State.hideEach_core _ _) ?_
    have h1 := List.length_filter_le
      (fun i => (s.findMon i).any fun q => q.2.canHide && !s.immune src q.1 q.2)
      ((a.ids.filter (s.keptBy who d.keep)).take 2)
    simp only [hd, List.length_take] at h1 ⊢
    omega
  · rename_i hd
    split
    · rename_i g hg
      have h := s.workGraves_core who g a.mine a.opp
      simp only [hd, hg, Option.map_some, Option.getD_some, Graves.extra, Effect.growth] at h ⊢
      by_cases hc : g.light = true <;>
        simpa only [hc, ↓reduceIte, Bool.false_eq_true, Nat.mul_zero] using h
    · exact Nat.le_add_right _ _
  · rename_i hd
    refine Nat.le_trans (State.bounceAll_core _ _ _ _) ?_
    simp only [hd, List.length_map, List.length_take]
    omega
  · refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    exact State.updateMonsters_core_le _ _ _ _ fun m => Nat.le_of_eq rfl
  · refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    exact Nat.le_trans (Nat.le_trans (State.removeSpellTraps_core _ _ _ true) (State.removeSpellTraps_core _ _ _ true))
      (Nat.le_trans (State.removeMonsters_core _ _ _ true) (State.removeMonsters_core _ _ _ true))
  · refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    exact Nat.le_trans
      (Nat.le_trans (State.removeSpellTraps_core _ _ _ false) (State.removeSpellTraps_core _ _ _ false))
      (Nat.le_trans (State.removeMonsters_core _ _ _ false) (State.removeMonsters_core _ _ _ false))

/-- 两个对象处理方法不同的效果（`More.duo`）的结算（`State.more_core`） -/
theorem State.moreDuo_core (s : State) (who : Side) (d : Duo) (r : Option Ref) (src : Option Source) :
    (s.more who (.duo d) r src).core ≤ s.core + 86 * d.extra := by
  cases r with
  | none => exact Nat.le_add_right _ _
  | some r =>
    cases r with
    | duo a b => exact State.kick_core s who d a b src
    | _ => exact Nat.le_add_right _ _

/-- 自己墓地的 1 张卡加入手卡（`More.salvage`）的结算（`State.more_core`） -/
theorem State.moreSalvage_core (s : State) (who : Side) (f : CardFilter) (r : Option Ref) (src : Option Source) :
    (s.more who (.salvage f) r src).core ≤ s.core + 86 := by
  cases r with
  | none => exact Nat.le_add_right _ _
  | some r =>
    cases r with
    | gy i c b =>
      simp only [State.more]
      split
      · split
        · rename_i c' _ _
          refine State.core_noteGrave (State.modifyPlayer_core_add _ _ _ _ ?_)
          have h1 := Bool.toNat_le (!c.isMonster)
          have h3 := Player.takeBack_single { s.player who with grave := (s.player who).grave.eraseIdx i } c
          exact Nat.le_trans h3 (Nat.add_le_add_left (by omega) _)
        · exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _
    | _ => exact Nat.le_add_right _ _

/-- 选场上的 1 张卡回到手卡（`Touch.back`）：最多增加 86 -/
theorem State.moreBack_core (s : State) (who : Side) (f : FieldFilter) (b h o : Bool) (t : Option Nat) (r : Option Ref)
    (src : Option Source) : (s.more who (.wreck f b h .back o t) r src).core ≤ s.core + 86 := by
  cases r with
  | none => exact Nat.le_add_right _ _
  | some r =>
    cases r with
    | monster id | spellTrap id => exact State.bounceAll_core s src [({}, id)] .hand
    | discard hs =>
      have h1 := State.modifyPlayer_core_sub s who (·.toss .send hs) _ ((s.player who).toss_weight .send hs)
      simp only [reduceCtorEq, or_self, ↓reduceIte] at h1
      simp only [State.more]
      omega
    | _ => exact Nat.le_add_right _ _

/-- 魔法陷阱卡离开卡组：预算减少 86 -/
theorem Player.eraseDeck_weight {p : Player} {c : Card} (h : p.deck.contains c = true) (hm : (!c.isMonster) = true) :
    ({ p with deck := p.deck.erase c } : Player).weight + 86 ≤ p.weight := by
  have h1 := List.length_erase_of_mem (List.contains_iff_mem.1 h)
  have h2 := stCount_erase h
  have h3 := List.length_pos_of_mem (List.contains_iff_mem.1 h)
  rw [hm, Bool.toNat_true] at h2
  simp only [Player.weight]
  omega

/-- 魔法陷阱卡离开手卡：预算减少 86 -/
theorem Player.eraseHand_weight {p : Player} {c : Card} (h : p.hand.contains c = true) (hm : (!c.isMonster) = true) :
    ({ p with hand := p.hand.erase c } : Player).weight + 86 ≤ p.weight := by
  have h1 := List.length_erase_of_mem (List.contains_iff_mem.1 h)
  have h2 := stCount_erase h
  have h3 := List.length_pos_of_mem (List.contains_iff_mem.1 h)
  rw [hm, Bool.toNat_true] at h2
  simp only [Player.weight]
  omega

/-- 选 1 张魔法·陷阱卡盖放（`More.lay`）的结算（`State.more_core`）：卡组、手卡的卡变成盖放的卡，预算不变；墓地的 +86 -/
theorem State.moreLay_core (s : State) (who : Side) (z : Lay) (r : Option Ref) (src : Option Source) :
    (s.more who (.lay z) r src).core ≤ s.core + 86 * z.grave.toNat := by
  cases r with
  | none => exact Nat.le_add_right _ _
  | some r =>
    cases r with
    | card deck c d =>
      refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      cases deck <;> simp only [State.more] <;> split
      · rename_i hc
        rw [Bool.and_eq_true] at hc
        exact Nat.le_trans (State.layOne_core _ _ _ _)
          (State.modifyPlayer_core_sub s who _ 86 (Player.eraseHand_weight hc.1 hc.2))
      · exact Nat.le_refl _
      · rename_i hc
        rw [Bool.and_eq_true] at hc
        exact Nat.le_trans (State.layOne_core _ _ _ _)
          (State.modifyPlayer_core_sub s who _ 86 (Player.eraseDeck_weight hc.1 hc.2))
      · exact Nat.le_refl _
    | gy i c b =>
      simp only [State.more]
      split
      · rename_i hc
        rw [Bool.and_eq_true] at hc
        rw [hc.1]
        refine Nat.le_trans (State.layOne_core _ _ _ _) (Nat.add_le_add_right ?_ _)
        rw [State.noteGrave_core]
        exact Nat.le_of_eq (State.modifyPlayer_core_eq s who _ fun _ => rfl)
      · exact Nat.le_add_right _ _
    | _ => exact Nat.le_add_right _ _

theorem Player.loadDeck_weight {p : Player} {c : Card} (h : p.deck.contains c = true) :
    (({ p with deck := p.deck.erase c } : Player).stackTop [c]).weight ≤ p.weight := by
  have h1 := List.length_erase_of_mem (List.contains_iff_mem.1 h)
  have h2 := stCount_erase h
  have h3 := List.length_pos_of_mem (List.contains_iff_mem.1 h)
  have h4 := Player.stackTop_weight { p with deck := p.deck.erase c } [c]
  simp only [Player.weight, List.length_singleton, stCount_cons, stCount_nil] at h4 ⊢
  omega

theorem Player.loadHand_weight {p : Player} {c : Card} (h : p.hand.contains c = true) :
    (({ p with hand := p.hand.erase c } : Player).stackTop [c]).weight ≤ p.weight := by
  have h1 := List.length_erase_of_mem (List.contains_iff_mem.1 h)
  have h2 := stCount_erase h
  have h3 := List.length_pos_of_mem (List.contains_iff_mem.1 h)
  have h4 := Player.stackTop_weight { p with hand := p.hand.erase c } [c]
  simp only [Player.weight, List.length_singleton, stCount_cons, stCount_nil] at h4 ⊢
  omega

theorem Player.loadGrave_weight (p : Player) (i : Nat) (c : Card) :
    (({ p with grave := p.grave.eraseIdx i } : Player).stackTop [c]).weight ≤ p.weight + 86 := by
  have h2 : stCount [c] ≤ 1 := stCount_le_length _
  have h4 := Player.stackTop_weight { p with grave := p.grave.eraseIdx i } [c]
  simp only [Player.weight, List.length_singleton] at h4 ⊢
  omega

/-- 选 1 张卡放到卡组最上面（`More.load`）的结算（`State.more_core`）：卡组、手卡的卡预算不增加；墓地的 +86 -/
theorem State.moreLoad_core (s : State) (who : Side) (z : Load) (r : Option Ref) (src : Option Source) :
    (s.more who (.load z) r src).core ≤ s.core + 86 * z.grave.toNat := by
  cases r with
  | none => exact Nat.le_add_right _ _
  | some r =>
    cases r with
    | card deck c d =>
      refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      cases deck <;> simp only [State.more] <;> split
      · rename_i hc
        exact State.modifyPlayer_core_add s who _ 0 (Player.loadHand_weight hc)
      · exact Nat.le_refl _
      · rename_i hc
        exact State.modifyPlayer_core_add s who _ 0 (Player.loadDeck_weight hc)
      · exact Nat.le_refl _
    | gy i c b =>
      simp only [State.more]
      split
      · rename_i hc
        rw [Bool.and_eq_true] at hc
        rw [hc.1, State.noteGrave_core]
        exact State.modifyPlayer_core_add s who _ 86 (Player.loadGrave_weight _ _ _)
      · exact Nat.le_add_right _ _
    | _ => exact Nat.le_add_right _ _

/-- 重新排列卡组最上面的几张（`More.sort`）：预算不变 -/
theorem Player.sortTop_weight (p : Player) (n : Nat) (need : Bool) (is : List Nat) (h : p.sortOk n need is = true) :
    (p.sortTop n is).weight = p.weight := by
  simp only [Player.sortOk, Bool.and_eq_true, List.isPerm_iff] at h
  have h1 : ((List.range (min n p.deck.length)).filterMap ((p.deck.take n)[·]?)) = p.deck.take n := by
    rw [← List.length_take]
    generalize p.deck.take n = l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.getElem?_cons_zero,
        List.filterMap_map, Function.comp_def, List.getElem?_cons_succ, ih]
  have h2 := h.2.filterMap ((p.deck.take n)[·]?)
  rw [h1] at h2
  have h3 : (is.filterMap ((p.deck.take n)[·]?) ++ p.deck.drop n).Perm p.deck := by
    simpa using h2.append_right (p.deck.drop n)
  have h4 : stCount (is.filterMap ((p.deck.take n)[·]?) ++ p.deck.drop n) = stCount p.deck := h3.countP_eq _
  simp only [Player.weight, Player.sortTop, h4, h3.length_eq]

/-- 送去墓地、对方回复基本分（`State.atone`）：预算不会增加 -/
theorem State.atone_core (s : State) (who : Side) (id : Nat) (src : Option Source) :
    (s.atone who id src).core ≤ s.core := by
  unfold State.atone
  dsimp only
  have h1 := Nat.le_trans (State.removeMonsters_core (s.removeMonsters .mine
    (s.breaks (killer true src) .mine (·.id == id)) false true) .opp (s.breaks (killer true src) .opp (·.id == id))
    false true) (State.removeMonsters_core s .mine (s.breaks (killer true src) .mine (·.id == id)) false true)
  generalize (s.removeMonsters .mine _ false true).removeMonsters .opp _ false true = t at h1 ⊢
  split
  · split
    · exact State.core_modifyPlayer (fun _ => rfl) (State.core_missTiming h1)
    · exact h1
  · exact h1

theorem State.moreSort_core (s : State) (who : Side) (n : Nat) (foe need : Bool) (r : Option Ref)
    (src : Option Source) :
    (s.more who (.sort n foe need) r src).core ≤ s.core + 86 * (More.sort n foe need).extra := by
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  cases r with
  | none => exact Nat.le_refl _
  | some x =>
    cases x with
    | discard is =>
      simp only [State.more]
      generalize (if foe then who.other else who) = side
      split
      · rename_i hs
        exact State.modifyPlayer_core_add s side (·.sortTop n is) 0
          (Nat.le_of_eq (Player.sortTop_weight _ _ _ _ hs))
      · exact Nat.le_refl _
    | _ => exact Nat.le_refl _

/-- 结算时再选卡、选做不做的效果（`Effect.more`）：预算最多增加 `86 * More.extra`（墓地的卡成为超量素材的话 +4） -/
theorem State.more_core (s : State) (who : Side) (m : More) (r : Option Ref) (src : Option Source) :
    (s.resolve who (.more m) r src).core ≤ s.core + 86 * m.extra := by
  simp only [State.resolve]
  by_cases hm : ∃ k, m = .stack k
  · obtain ⟨k, rfl⟩ := hm
    refine Nat.le_trans (State.stack_core s who k r src) ?_
    simp only [More.extra]
    omega
  by_cases hd : ∃ d, m = .duo d
  · obtain ⟨d, rfl⟩ := hd
    exact State.moreDuo_core s who d r src
  by_cases hv : ∃ f, m = .salvage f
  · obtain ⟨f, rfl⟩ := hv
    exact State.moreSalvage_core s who f r src
  by_cases hl : ∃ z, m = .lay z
  · obtain ⟨z, rfl⟩ := hl
    exact State.moreLay_core s who z r src
  by_cases hz : ∃ z, m = .load z
  · obtain ⟨z, rfl⟩ := hz
    exact State.moreLoad_core s who z r src
  by_cases ho : ∃ n foe need, m = .sort n foe need
  · obtain ⟨n, foe, need, rfl⟩ := ho
    exact State.moreSort_core s who n foe need r src
  by_cases hb : ∃ f b h o t, m = .wreck f b h .back o t
  · obtain ⟨f, b, h, o, t, rfl⟩ := hb
    exact State.moreBack_core s who f b h o t r src
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  unfold State.more
  split
  · split
    · rename_i to hs _
      rw [State.addPending_core]
      have h1 := State.modifyPlayer_core_sub s who (·.toss to hs) _ ((s.player who).toss_weight to hs)
      cases to with
      | discard =>
        have h2 := discardFires_weight who true false (pickIdxs hs (s.player who).hand)
        simp only [reduceCtorEq, or_self, ↓reduceIte, beq_self_eq_true] at h1 ⊢
        omega
      | send | bottom | top | trade =>
        have h2 : pendWeight [] = 0 := rfl
        simp only [reduceCtorEq, or_false, or_true, or_self, ↓reduceIte, beq_iff_eq, h2] at h1 ⊢
        omega
    · exact Nat.le_refl _
  · exact State.core_modifyPlayer (fun p => Player.draw_weight p _) (Nat.le_refl _)
  · split
    · rename_i hc
      have h1 := State.modifyPlayer_core_add s who (·.dupe _) 0 (Player.dupe_weight _ _ hc)
      exact h1
    · exact Nat.le_refl _
  -- 选场上的 1 张卡（`More.wreck`）：给与伤害，送去墓地；选了手卡的话送去墓地
  · exact State.core_modifyPlayer (fun _ => rfl) (Nat.le_refl _)
  · exact State.core_modifyPlayer (fun _ => rfl) (Nat.le_refl _)
  · exact State.atone_core _ _ _ _
  · exact absurd ⟨_, _, _, _, _, rfl⟩ hb
  · exact absurd ⟨_, _, _, _, _, rfl⟩ hb
  · exact Nat.le_trans (State.removeMonsters_core _ _ _ false true) (State.removeMonsters_core _ _ _ false true)
  · exact Nat.le_trans (State.removeSpellTraps_core _ _ _ false true) (State.removeSpellTraps_core _ _ _ false true)
  · rename_i hs
    have h1 := State.modifyPlayer_core_sub s who (·.toss .send hs) _ ((s.player who).toss_weight .send hs)
    simp only [reduceCtorEq, or_self, ↓reduceIte] at h1
    omega
  · -- 破坏场上的 1 张卡（`More.wreck`），给与伤害
    rename_i id _ _ _ _ _
    dsimp only
    have h1 : ((s.removeMonsters .mine (s.breaks src .mine fun x => x.id == id)).removeMonsters .opp
        (s.breaks src .opp fun x => x.id == id)).core ≤ s.core :=
      Nat.le_trans (State.removeMonsters_core _ _ _ false) (State.removeMonsters_core _ _ _ false)
    split
    · exact State.core_modifyPlayer (fun _ => rfl) (State.core_missTiming h1)
    · exact h1
  · exact Nat.le_trans (State.removeSpellTraps_core _ _ _ false) (State.removeSpellTraps_core _ _ _ false)
  · exact Nat.le_trans (State.removeMonsters_core _ _ _ false) (State.removeMonsters_core _ _ _ false)
  · exact absurd ⟨_, rfl⟩ hm
  · exact Nat.le_trans (State.stripMats_core _ _ _) (State.stripMats_core _ _ _)
  · exact absurd ⟨_, rfl⟩ hv
  · exact absurd ⟨_, rfl⟩ hl
  · exact absurd ⟨_, rfl⟩ hl
  · exact absurd ⟨_, rfl⟩ hl
  · exact absurd ⟨_, rfl⟩ hz
  · exact absurd ⟨_, rfl⟩ hz
  · exact absurd ⟨_, rfl⟩ hz
  · exact absurd ⟨_, _, _, rfl⟩ ho
  · exact absurd ⟨_, rfl⟩ hd
  · exact Nat.le_refl _

/-- 「安全」的效果（`Effect.safe`）结算时预算不会增加 -/
theorem State.resolveSafe_core (s : State) (who : Side) (e : Effect) (r : Option Ref) (src : Option Source)
    (he : e.safe = true) :
    (s.resolve who e r src).core ≤ s.core := by
  cases e with
  | summonCard fd f pos =>
    have := State.summonCard_core s who fd f pos r src
    simp only [Effect.safe, Bool.not_eq_eq_eq_not, Bool.not_true] at he
    simpa [he] using this
  | search f lock g =>
    have := State.search_core s who f lock g r src
    rwa [Effect.growth_of_safe he, Nat.add_zero] at this
  | dump f => exact State.dump_core s who f r src
  | mill mine opp need => exact State.mill_core s who mine opp need r src
  | foeDump f need => exact State.foeDump_core s who f need r src
  | swarm w => exact State.swarm_core s who w r src
  | fusion f m =>
    have := State.fusion_core s who f m r src
    rwa [Effect.growth_of_safe he, Nat.add_zero] at this
  | fromExtra f k => exact State.fromExtra_core _ _ _ _ _ _
  | ritual f e m =>
    have := State.ritual_core s who f e m r src
    rwa [Effect.growth_of_safe he, Nat.add_zero] at this
  | refill =>
    cases r with
    | some x =>
      cases x with
      | refill gs us =>
        simp only [State.resolve]
        split
        · rename_i hok
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
          have hw := Player.refill_weight hok.1 hok.2
          cases who <;> simp_all [State.core, State.modifyPlayer, State.noteGrave, State.battleBudget, State.player]
        · exact Nat.le_refl _
      | _ => simp only [State.resolve]; exact Nat.le_refl _
    | none => simp only [State.resolve]; exact Nat.le_refl _
  | toFaceDown => simp [Effect.safe] at he
  | turnSet again =>
    obtain rfl : again = false := by simpa [Effect.safe] using he
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve]
    case some.monster => exact State.turnSet_core s id _ State.turnSet_pot _
    all_goals core_le
  | selfPos p stop =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve]
    case some.monster =>
      have h2 := Nat.le_trans (State.reposAt_core (s.reposAt p .mine id) p .opp id) (State.reposAt_core s p .mine id)
      split
      · exact Nat.le_trans (State.cancelAttack_core _) h2
      · exact h2
    all_goals core_le
  | reborn _ _ _ => simp [Effect.safe] at he
  | recover f => simp [Effect.safe] at he
  | banishGrave f =>
    -- 墓地、除外的卡不算预算
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try core_le
    split
    · split
      · split
        · exact State.core_noteGrave (State.core_modifyPlayer (fun p => rfl) (Nat.le_refl _))
        · core_le
      · core_le
    · core_le
  | graves g =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve]
    case some.graves xs ys =>
      have h := s.workGraves_core who g xs ys
      rw [Effect.growth_of_safe he] at h
      exact h
    all_goals core_le
  | destroyMonsters a b f burn g =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> split <;> core_le
  | destroySpellTraps a b =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> core_le
  | sweep w =>
    have hb : w.back = none := by simpa [Effect.safe] using he
    simp only [State.resolve, hb]
    generalize w.rule = b
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> core_le
  | repos a b p =>
    have hb : p.acid = none := by simpa [Effect.safe] using he
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;>
      simp only [State.resolve, hb] <;> core_le
  | grow g =>
    -- 攻击力、守备力不算预算
    have hf : ∀ m : Monster,
        (if m.faceUp then Monster.exempted who g.immune (m.grown g (s.growBy who g)) else m).pot = m.pot := fun m => by
      split
      · rw [Monster.exempted_pot]; exact Monster.grown_pot _ _ _
      · rfl
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve]
    case some.monster =>
      rw [State.updateMonster_core _ _ _ _ hf, State.updateMonster_core _ _ _ _ hf]
      exact Nat.le_refl _
    all_goals core_le
  | raise q =>
    have hs : ∀ (t : State) (side : Side) (p : Monster → Bool),
        (t.updateMonsters side p (Monster.raisedBy who q (s.raiseBy who q))).core ≤ t.core := fun t side p =>
      State.updateMonsters_core_le _ _ _ _ (fun m => Monster.raisedBy_pot_le who q _ m)
    simp only [State.resolve]
    split <;> split
    · exact Nat.le_trans (hs _ _ _) (hs _ _ _)
    · exact hs _ _ _
    · exact hs _ _ _
    · exact Nat.le_refl _
  | setStat z => exact State.applySet_core _ _ _ _ _
  | sendMonster h => exact State.sendMonster_core s who h r src
  | bounceSets a b =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true]
    · exact Nat.le_refl _
    · exact State.core_bounceSets (Nat.le_refl _)
    · exact State.core_bounceSets (Nat.le_refl _)
    · exact State.core_bounceSets (State.core_bounceSets (Nat.le_refl _))
  | positions a b p =>
    cases a <;> cases b <;> simp only [State.resolve, ↓reduceIte, Bool.false_eq_true] <;> core_le
  | massRemoval a b n burn =>
    -- 业炎防护罩 -火焰之力-：破坏之后给与伤害，基本分不算预算
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      split <;> (try split) <;> core_le
  | destroyCard f b n q =>
    -- 破坏了的话抽卡：卡从卡组到手卡，预算不变
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;>
      simp only [State.resolve, State.burnIf_core] <;> (try split) <;> core_le
  | negateAttack endBattle reward aim =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try core_le
    generalize (if ((s.player who.other).monster? id).isSome = true then who.other else who) = w
    split
    · rename_i b _
      split
      · have hnb := State.dropAttack_core s b
        have hle : (if endBattle = true then (s.dropAttack b).endBattlePhase else s.dropAttack b).core ≤ s.core := by
          split
          · have := State.endBattlePhase_core (s.dropAttack b)
            omega
          · exact hnb
        cases reward
        case rank n =>
          simp only
          rw [State.rankUp_core]
          exact hle
        all_goals simp only <;> core_le <;> exact hle
      · core_le
    · core_le
  | noAttacks over =>
    simp only [State.resolve]
    split
    · exact State.endBattle_core s
    · core_le
  | noBattleDamage =>
    simp only [State.resolve]
    split
    · rename_i b hb
      simp only [State.core, State.battleBudget, hb, Attack.becalm_step]
      omega
    · core_le
  | shieldDraw n =>
    simp only [State.resolve]
    refine State.core_modifyPlayer (fun p => Player.draw_weight p _) ?_
    split
    · rename_i b hb
      simp only [State.core, State.battleBudget, hb, Attack.becalm_step]
      omega
    · core_le
  | zeroAttacker =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try core_le
    split
    · rename_i b hb
      split
      · simp only [State.core, State.battleBudget, hb]
        omega
      · core_le
    · core_le
  | removeAttacker banish burn aim =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try core_le
    generalize (if ((s.player who.other).monster? id).isSome = true then who.other else who) = w
    split
    · exact Nat.le_refl _
    · split
      · split
        · exact Nat.le_refl _
        · split <;> core_le
      · core_le
  | destroySummoned k b a =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try core_le
    split
    · exact Nat.le_trans (State.removeMonsters_core _ _ _ _) (State.removeMonsters_core _ _ _ _)
    · exact State.removeMonsters_core _ _ _ _
  | swap f g up stuck | swapSelf | cede a loose stuck =>
    cases r with
    | none => exact Nat.le_refl _
    | some x =>
      cases x with
      | swap a z b w => exact State.swapPair_core s a z b w _ _ src
      | _ => exact Nat.le_refl _
  | swapAll => simp only [State.resolve]; exact State.swapAll_core s src
  | returnAll => simp only [State.resolve]; exact State.returnAll_core s src
  | direct =>
    cases r with
    | none => exact Nat.le_refl _
    | some x =>
      cases x with
      | monster id =>
        have h : ∀ m : Monster, (if m.faceUp then { m with direct := true } else m).pot ≤ m.pot := fun m => by
          split <;> exact Nat.le_refl _
        simp only [State.resolve]
        exact Nat.le_trans (State.updateMonster_core_le _ _ _ _ h) (State.updateMonster_core_le _ _ _ _ h)
      | _ => exact Nat.le_refl _
  | bounce f to =>
    have := State.bounce_core s who f to r src
    rw [Effect.growth_of_safe he] at this
    exact this
  | control f h =>
    cases r with
    | none => simp only [State.resolve]; exact Nat.le_refl _
    | some x =>
      cases x with
      | take id z =>
        simp only [State.resolve]
        generalize (if (h.how == .give) = true then who else who.other) = old
        split
        · split
          · rw [State.updateMonster_core _ _ _ _ (Take.mark_pot _ _ _ _)]
            exact State.handOver_core _ _ _ _ _
          · exact Nat.le_refl _
        · exact Nat.le_refl _
      | _ => simp only [State.resolve]; exact Nat.le_refl _
  | controlAll f =>
    simp only [State.resolve]
    exact State.handAll_core (Take.mark_pot _ _ _ _) _ _ _ _
  | giveSelf =>
    cases r with
    | none => simp only [State.resolve]; exact Nat.le_refl _
    | some x =>
      cases x with
      | monster id =>
        simp only [State.resolve]
        split
        · rw [State.updateMonster_core _ _ _ _ (Take.mark_pot _ _ _ _)]
          exact State.handOver_core _ _ _ _ _
        · exact Nat.le_refl _
      | _ => simp only [State.resolve]; exact Nat.le_refl _
  | tokens => simp [Effect.safe] at he
  | negateSummon f fate =>
    cases r with
    | none =>
      simp only [State.resolve]
      split
      · rename_i ids kind _ _ _
        have := State.negateSummon_core s who ids (kind == .flip || kind == .again) f fate
        rw [Effect.growth_of_safe he] at this
        exact this
      · exact Nat.le_refl _
    | some x => simp only [State.resolve]; exact Nat.le_refl _
  | drawDiscard n m =>
    cases r with
    | some x =>
      cases x with
      | discard hs =>
        simp only [State.resolve]
        split
        · rw [State.addPending_core]
          have h1 := State.modifyPlayer_core_sub s who (fun p => p.drawDiscard n hs) _
            ((s.player who).drawDiscard_weight n hs)
          have h2 := discardFires_weight who true false (pickIdxs hs ((s.player who).draw n).hand)
          omega
        · core_le
      | _ => simp only [State.resolve]; core_le
    | none => simp only [State.resolve]; core_le
  | drawBanish n f =>
    simp only [State.resolve]
    refine State.modifyPlayer_core_le _ _ _ fun p => ?_
    split <;> split
    · exact p.drawBanish_weight_le n _
    · exact Nat.le_of_eq (p.draw_weight n)
    · exact p.drawLose_weight_le n
    · exact Nat.le_of_eq (p.draw_weight n)
  | more m =>
    have h := State.more_core s who m r src
    have hz : m.extra = 0 := by simpa [Effect.safe, More.gains] using he
    rwa [hz] at h
  | swear o => simp only [State.resolve]; exact State.core_modifyPlayer (fun _ => rfl) (Nat.le_refl _)
  | draws mine opp gain =>
    cases r <;> simp only [State.resolve] <;> split <;> core_le
  | drawTo n b =>
    simp only [State.resolve]
    exact State.core_modifyPlayer (fun p => Player.draw_weight p _) (Nat.le_refl _)
  | tally n t gain =>
    cases r <;> simp only [State.resolve] <;> split <;> core_le
  | lost st gain =>
    cases r <;> simp only [State.resolve] <;> split <;> core_le
  | foeDiscard =>
    -- 丢弃的手卡 -82，它「被丢弃时」诱发的效果 +4
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨_ | _, c, d⟩ | ⟨fi, hs, fs, fdef, fz⟩ |
        ⟨ri, rhs, rfs, rd⟩ |
        ⟨gi, gc, gd⟩ <;>
      simp only [State.resolve] <;> try exact Nat.le_refl _
    split
    · rename_i hc
      rw [State.addPending_core]
      have he := length_erase_of_contains hc
      have hs := stCount_erase hc
      have h2 := discardFires_weight who.other true true [c]
      cases who <;>
        simp only [State.core, State.modifyPlayer, State.player, Side.other, Player.weight, State.battleBudget,
          List.length_cons, List.length_nil] at he hs h2 ⊢ <;>
        omega
    · exact Nat.le_refl _
  | foeReset n =>
    simp only [State.resolve]
    split
    · exact Nat.le_refl _
    · rw [State.addPending_core]
      have h1 := State.modifyPlayer_core_sub s who.other (fun p => p.handReset (some n)) _
        ((s.player who.other).handReset_weight (some n))
      have h2 := discardFires_weight who.other true true (s.player who.other).hand
      omega
  | dealt d gs =>
    cases r with
    | some x =>
      cases x with
      | discard hs => exact State.dealt_core s who d gs hs src
      | _ => simp only [State.resolve]; exact Nat.le_refl _
    | none => simp only [State.resolve]; exact Nat.le_refl _
  | handReset n =>
    cases r <;> simp only [State.resolve] <;> rw [State.addPending_core, pendWeight_append] <;>
    · have h1 := (s.player who).handReset_weight n
      have h2 := (s.player who.other).handReset_weight n
      have h3 := discardFires_weight who true false (s.player who).hand
      have h4 := discardFires_weight who.other true true (s.player who.other).hand
      cases who <;> simp only [State.core, State.modifyPlayer, State.player, Side.other, State.battleBudget] at h1 h2 h3 h4 ⊢ <;>
        omega
  | ward to w => exact State.ward_core s who to w r src
  | relief z => exact Nat.le_of_eq (State.relief_core s who z r src)
  | bounceCards fs u => cases he
  | rouse => cases he
  | redirect z => exact Nat.le_of_eq (State.resolve_redirect_core s who z r src)
  | strikes k =>
    rcases r with _ | r
    · exact Nat.le_refl _
    · cases r with
      | monster id => exact State.strikesBy_core s who k id
      | _ => exact Nat.le_refl _
  | smite z =>
    rcases r with _ | r
    · exact Nat.le_refl _
    · cases r with
      | monster id => exact State.smite_core _ _ _ _ _ _
      | cards ids =>
        rcases ids with _ | ⟨a, _ | ⟨d, _ | ⟨x, xs⟩⟩⟩ <;>
          first | exact Nat.le_refl _ | exact State.smite_core _ _ _ _ _ _
      | _ => exact Nat.le_refl _
  | pump p =>
    rcases r with _ | r
    · exact Nat.le_refl _
    · cases r with
      | monster id => exact State.pumpAt_core s who p id
      | _ => exact Nat.le_refl _
  | foeDo k =>
    rcases r with _ | r
    · exact Nat.le_refl _
    · cases r with
      | monster id =>
        exact State.foeDoes_core s who src k id (by simpa [Effect.safe] using he)
      | _ => exact Nat.le_refl _
  | jam fs hold => exact Nat.le_of_eq (State.jam_core s who fs hold r src)
  | halfHurt f =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      try exact Nat.le_refl _
    split
    · split
      · split <;> exact State.core_modifyPlayer (fun _ => rfl) (Nat.le_refl _)
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  | _ =>
    rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
      core_le

/-- 衍生物：表侧守备表示、这回合特殊召唤的、没有效果的怪兽，潜力是 4（它自己，可以被解放） -/
theorem TokenSpec.monster_pot (t : TokenSpec) (id : Nat) (f : Bool) : (t.monster id f).pot = 4 := by
  simp [TokenSpec.monster, TokenSpec.spec, Monster.pot, Monster.reserve, Monster.onceReserve, MonsterSpec.hasOnce]

theorem potential_tokens (t : TokenSpec) (k : Nat) (f : Bool) (l : List Nat) :
    potential (l.map fun i => t.monster (k + i) f) = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, potential_cons, ih, TokenSpec.monster_pot, List.length_cons]; omega

/-- 特殊召唤 `n` 只衍生物：预算增加 `4 * n` -/
theorem State.addTokens_core (s : State) (who side : Side) (t : TokenSpec) (n : Nat) :
    (s.addTokens who side t n).core ≤ s.core + 4 * n := by
  unfold State.addTokens
  refine State.core_nextId ?_
  have h1 := State.modifyPlayer_core_add s side
    (fun p => { p with monsters := p.monsters ++ (List.range n).map fun k => t.monster (s.nextId + k) (side != who) })
    (4 * n) (by simp only [Player.weight, potential_append, potential_tokens, List.length_range]; omega)
  refine Nat.le_trans (State.modifyPlayer_core_add _ who _ 0 (by simp only [Player.weight]; omega)) ?_
  omega

/-- 衍生物的效果的结算最多让预算增加 20：放得下才特殊召唤，最多 5 只 -/
theorem State.tokens_core (s : State) (who : Side) (t u : TokenSpec) (n : Nat) (opp : Bool) :
    (if s.tokensOk who t n opp then s.addTokens who (if opp then who.other else who) u n else s).core ≤
      s.core + 20 := by
  split
  · rename_i hok
    simp only [State.tokensOk, Bool.and_eq_true] at hok
    have hn := of_decide_eq_true hok.1
    simp only [maxMonsters] at hn
    have := State.addTokens_core s who (if opp then who.other else who) u n
    omega
  · omega

/-- 场上的卡全部回到手卡、卡组（`State.sweepBack`）：最多 `maxSwept` 张，每张最多让预算增加 86 -/
theorem State.sweepBack_core (s : State) (who : Side) (w : Sweep) (r : Option Ref) (to : Home)
    (src : Option Source) : (s.sweepBack who w r to src).core ≤ s.core + 86 * maxSwept := by
  have h := State.bounceAll_core s src ((s.sweptIds who w r).map fun i => ({}, i)) to
  have hl : (s.sweptIds who w r).length ≤ maxSwept := by
    simp only [State.sweptIds, List.length_take]
    exact Nat.min_le_left _ _
  rw [List.length_map] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _)

/-- 对和它战斗的对方怪兽做的事（`Effect.foeDo`）：回到手卡·卡组的话每只 86 -/
theorem State.foeDo_core (s : State) (who : Side) (k : FoeDo) (r : Option Ref) (src : Option Source) :
    (s.resolve who (.foeDo k) r src).core ≤ s.core + 86 * k.count := by
  rcases r with _ | r
  · exact Nat.le_add_right _ _
  · cases r with
    | monster id =>
      by_cases h0 : k.count = 0
      · exact Nat.le_trans (State.foeDoes_core s who src k id h0) (Nat.le_add_right _ _)
      · cases k with
        | back to self hid =>
          refine Nat.le_trans (State.bounceAll_core s src _ to) (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
          rw [List.length_map, List.length_cons, FoeDo.count, Nat.add_comm]
          cases self
          · exact Nat.le_refl _
          · simp only [↓reduceIte, Bool.toNat_true]
            cases s.fighter who <;> simp
        | _ => exact absurd rfl h0
    | _ => exact Nat.le_add_right _ _

/-- 力量解放（`Effect.rouse`）：最多 7 只怪兽变成再度召唤的状态，每只最多 +8 -/
theorem State.rouse_core (who : Side) (g : Monster → Bool) (ids : List Nat) (s : State) :
    (ids.foldl (fun t id => t.updateFirst who id fun m => m.wake (g m)) s).core ≤ s.core + 8 * ids.length := by
  induction ids generalizing s with
  | nil => simp
  | cons id ids ih =>
    have h1 := ih (s.updateFirst who id fun m => m.wake (g m))
    have h2 := State.updateFirst_core s who id (fun m => m.wake (g m)) 8 fun m => m.wake_pot_le _
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- 一方编号在 `ids` 里的怪兽依次变成里侧守备表示：每只最多 +8 -/
theorem State.hideFold_core (side : Side) (stuck : Bool) (ids : List Nat) (s : State) :
    (ids.foldl (fun t id => t.updateFirst side id (Monster.hide · stuck)) s).core ≤ s.core + 8 * ids.length := by
  induction ids generalizing s with
  | nil => simp
  | cons id ids ih =>
    have h1 := ih (s.updateFirst side id (Monster.hide · stuck))
    have h2 := State.updateFirst_core s side id (Monster.hide · stuck) 8 fun m => m.hide_pot stuck
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- 一方的怪兽一起变成里侧守备表示（`State.hideAll`）：最多 7 只，每只最多 +8 -/
theorem State.hideAll_core (s : State) (side : Side) (stuck : Bool) (ids : List Nat) :
    (s.hideAll side stuck ids).core ≤ s.core + 56 := by
  have h := State.hideFold_core side stuck (ids.take 7) s
  have hl : (ids.take 7).length ≤ 7 := by simp only [List.length_take]; omega
  exact State.core_removeSpellTraps (State.core_removeSpellTraps (Nat.le_trans h (by omega)))

/-- `Effect.toFaceDown h` 结算：1 只的最多 +16，全部的每一方最多 +56 -/
theorem State.hideBy_core (s : State) (who : Side) (h : Hide) (r : Option Ref) (x : Option Source) :
    (s.hideBy who h r x).core ≤ s.core + (Effect.toFaceDown h).growth := by
  unfold State.hideBy
  simp only [Effect.growth]
  split
  · rename_i id hw
    have := s.hideOne_core h.stuck id
    simp only [hw, HideWho.single, ↓reduceIte]
    omega
  · rename_i id hw
    have := s.hideOne_core h.stuck id
    simp only [hw, HideWho.single, ↓reduceIte]
    omega
  · rename_i id hw
    have := s.hideOne_core h.stuck id
    simp only [hw, HideWho.single, ↓reduceIte]
    omega
  · rename_i ids hw
    have := s.hideAll_core who.other h.stuck ((s.hideIds who who.other h none x).filter ids.contains)
    simp only [hw, HideWho.single, Bool.false_eq_true, ↓reduceIte]
    omega
  · rename_i r _ _ mine opp hw
    simp only [hw, HideWho.single, Bool.false_eq_true, ↓reduceIte]
    have h1 : (if mine then s.hideAll who h.stuck (s.hideIds who who h r x) else s).core ≤ s.core + 56 := by
      split
      · exact s.hideAll_core _ _ _
      · omega
    have h2 := State.hideAll_core (if mine then s.hideAll who h.stuck (s.hideIds who who h r x) else s)
      who.other h.stuck (s.hideIds who who.other h r x)
    split
    · omega
    · omega
  · exact Nat.le_add_right _ _

/-- 从墓地加入手卡、让场上的卡回到手卡、素材回到卡组的融合召唤、仪式召唤、变成里侧守备表示、`Effect.more` 以外的效果的结算
最多让预算增加 82：
死者苏生特殊召唤的怪兽（最多 78） -/
theorem State.resolve_core26 (s : State) (who : Side) (e : Effect) (r : Option Ref) (src : Option Source)
    (hr : ∀ f p, e ≠ .recover f p) (hs : ∀ f l g, e ≠ .search f l g) (hb : ∀ f to, e ≠ .bounce f to)
    (hc : ∀ fs u d, e ≠ .bounceCards fs u d) (hg : ∀ g, e ≠ .graves g) (hn : ∀ f a, e ≠ .negateSummon f a)
    (hf : ∀ f m, e ≠ .fusion f m) (ht : ∀ f x m, e ≠ .ritual f x m) (hd : ∀ h, e ≠ .toFaceDown h)
    (hw : ∀ w, e ≠ .sweep w) (hm : ∀ m, e ≠ .more m) (hk : ∀ k, e ≠ .foeDo k) :
    (s.resolve who e r src).core ≤ s.core + 82 := by
  cases he : e.safe
  · cases e with
    | more m => exact absurd rfl (hm m)
    | sweep w => exact absurd rfl (hw w)
    | foeDo k => exact absurd rfl (hk k)
    | recover f p => exact absurd rfl (hr f p)
    | bounce f to => exact absurd rfl (hb f to)
    | bounceCards fs u d => exact absurd rfl (hc fs u d)
    | graves g => exact absurd rfl (hg g)
    | toFaceDown h => exact absurd rfl (hd h)
    | turnSet again =>
      rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve]
      case some.monster =>
        exact Nat.le_trans (State.toFaceDown_core s id _ (fun m => m.turnSet_pot_again again) _) (by omega)
      all_goals core_le
    | rouse =>
      cases r with
      | none => exact Nat.le_add_right _ _
      | some x =>
        cases x with
        | cards ids =>
          simp only [State.resolve]
          have h := State.rouse_core who (fun m => m.faceUp && !s.immune src who m) (ids.take 7) s
          have hl : (ids.take 7).length ≤ 7 := by simp only [List.length_take]; omega
          exact Nat.le_trans h (by omega)
        | _ => exact Nat.le_add_right _ _
    | reborn own f dfn =>
      -- 从墓地（`Ref.grave`）和从除外状态（`Ref.banished`）一样
      rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
        try core_le
      all_goals
        split
        · split
          · split
            · refine Nat.le_trans (State.core_spCall (k := s.core) (by simp) (by simp)
                (by first
                  | rw [State.noteGrave_core, State.core_nextId_eq]
                  | rw [State.noteBan_core, State.core_nextId_eq]) ?_) (by omega)
              core_le
            · core_le
          · core_le
        · core_le
    | summonCard fd f pos =>
      have := State.summonCard_core s who fd f pos r src
      split at this <;> omega
    | search f lock g => exact absurd rfl (hs f lock g)
    | tokens t n opp =>
      rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve] <;>
        exact Nat.le_trans (State.tokens_core s who t (t.now s who) _ opp) (by omega)
    | negateSummon f fate => exact absurd rfl (hn f fate)
    | fusion f m => exact absurd rfl (hf f m)
    | ritual f x m => exact absurd rfl (ht f x m)
    | negateActivation z => simp only [State.resolve]; omega
    | trade f loose stuck => simp only [State.resolve]; omega
    | deal d => simp only [State.resolve]; omega
    | repos a b p =>
      cases hb : p.acid with
      | none => simp [Effect.safe, hb] at he
      | some n =>
        rcases r with _ | ⟨id⟩ | ⟨id⟩ | ⟨side, idx, c⟩ | ⟨n, victim⟩ | ⟨fd, i, c, d⟩ <;> simp only [State.resolve, hb]
        case some.monster => exact Nat.le_trans (State.acid_core _ _ _ _) (by omega)
        all_goals core_le
    | _ => simp [Effect.safe] at he
  · exact Nat.le_trans (State.resolveSafe_core s who e r src he) (Nat.le_add_right _ _)

/-- 效果的结算最多让预算增加 `Effect.growth`：「安全」的效果 0，从墓地把魔法陷阱卡加入手卡 86，其他 82 -/
theorem State.resolve_core (s : State) (who : Side) (e : Effect) (r : Option Ref) (src : Option Source) :
    (s.resolve who e r src).core ≤ s.core + e.growth := by
  cases he : e.safe
  · cases e with
    | recover f p => exact State.recover_core s who f p r src
    | search f lock g => exact State.search_core s who f lock g r src
    | fusion f m => exact State.fusion_core s who f m r src
    | ritual f e m => exact State.ritual_core s who f e m r src
    | toFaceDown h => exact State.hideBy_core s who h r src
    | bounce f to => exact State.bounce_core s who f to r src
    | more m => exact State.more_core s who m r src
    | foeDo k => exact State.foeDo_core s who k r src
    | sweep w =>
      cases hb : w.back with
      | none => simp [Effect.safe, hb] at he
      | some to =>
        simp only [State.resolve, hb, Effect.growth, Option.isSome_some, ↓reduceIte]
        exact State.sweepBack_core s who w r to src
    | bounceCards fs u to =>
      cases r with
      | some r =>
        cases r with
        | cards ids =>
          have h := State.bounceAll_core s src (s.pairs fs ids) to
          have : 86 * (s.pairs fs ids).length ≤ 86 * fs.length := by
            refine Nat.mul_le_mul_left _ ?_
            unfold State.pairs
            split
            · exact Nat.zero_le _
            · rw [List.length_zip]; exact Nat.min_le_left _ _
          simp only [State.resolve, Effect.growth]
          omega
        | _ => simp only [State.resolve]; exact Nat.le_add_right _ _
      | none => simp only [State.resolve]; exact Nat.le_add_right _ _
    | graves g =>
      cases r with
      | some r =>
        cases r with
        | graves xs ys => exact s.workGraves_core who g xs ys
        | _ => simp only [State.resolve]; exact Nat.le_add_right _ _
      | none => simp only [State.resolve]; exact Nat.le_add_right _ _
    | negateSummon f fate =>
      cases r with
      | none =>
        simp only [State.resolve]
        split
        · exact State.negateSummon_core s who _ _ f fate
        · exact Nat.le_add_right _ _
      | some x => simp only [State.resolve]; exact Nat.le_add_right _ _
    | _ =>
      exact Nat.le_trans (State.resolve_core26 s who _ r src (by intro f p h; cases h) (by intro f l g h; cases h)
        (by intro f t h; cases h) (by intro f u d h; cases h) (by intro g h; cases h) (by intro f a h; cases h)
        (by intro f m h; cases h) (by intro f x m h; cases h) (by intro g h; cases h) (by intro w h; cases h)
        (by intro m h; cases h) (by intro k h; cases h))
        (Nat.add_le_add_left (Effect.growth_unsafe he (by intro f u d h; cases h) (by intro g h; cases h)) _)
  · rw [Effect.growth_of_safe he]
    exact State.resolveSafe_core s who e r src he

/-! ## 连锁的结算 -/

/-- 一环结算完，发动的卡送去墓地：「从场上送去墓地时」诱发的效果用这一环留着的 4（`Link.leaveRes`） -/
theorem State.core_finishLink {s : State} {l : Link} {k : Nat} (h : s.core ≤ k) :
    (s.finishLink l).core ≤ k + 4 * l.leaveRes := by
  unfold State.finishLink
  split
  · rename_i c hc
    have hr : l.leaveRes = c.leaveRes := by simp [Link.leaveRes, hc]
    rw [State.addPending_core, hr]
    exact Nat.add_le_add (State.core_modifyPlayer (fun _ => rfl) h) (Card.leaveFires_weight c l.who true false)
  · exact Nat.le_trans h (Nat.le_add_right _ _)

theorem State.core_skipLink {s : State} {negated : Bool} {l : Link} {k : Nat} (h : s.core ≤ k) :
    (s.skipLink negated l).core ≤ k + 4 * l.leaveRes := by
  unfold State.skipLink
  split
  · rename_i c hc
    have hr : l.leaveRes = c.leaveRes := by simp [Link.leaveRes, hc]
    rw [State.addPending_core, hr]
    refine Nat.add_le_add (State.core_modifyPlayer (fun _ => rfl) h) ?_
    cases negated
    · exact Card.leaveFires_weight c l.who true false
    · exact Nat.zero_le _
  · exact Nat.le_trans (State.core_modifyPlayer (fun _ => rfl) h) (Nat.le_add_right _ _)

/-- 表侧表示的卡放到魔法与陷阱区：有「从场上送去墓地时」诱发的效果的话 +4（`leaveUps`），别的不变 -/
theorem State.core_place {t : State} {who : Side} {c : Card} {src a : Option Nat} {js sp : List Nat} {k : Nat}
    (h : t.core ≤ k) : (t.place who c src a js sp).core ≤ k + 4 * c.leaveRes := by
  unfold State.place
  dsimp only
  generalize ht : (if c.kind.isField = true then
    t.dropSpellTraps who (fun x => x.faceUp && x.card.kind.isField) false false else t) = t'
  have h1 : t'.core ≤ k := by
    subst ht
    split
    · exact Nat.le_trans (State.dropSpellTraps_core _ _ _ _ _) h
    · exact h
  refine State.core_nextId (Nat.le_trans (State.modifyPlayer_core_add _ _ _ (4 * c.leaveRes) ?_)
    (Nat.add_le_add_right h1 _))
  simp only [Player.weight]
  rw [faceDowns_append_faceUp _ _ rfl]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (leaveUps_append_faceUp _ _ rfl)) _) ?_
  dsimp only
  omega

/-- 装备着的怪兽的控制权记下来（`State.grab`）：预算不变 -/
theorem State.grab_core (t : State) (who : Side) (a : Option Nat) (n : Nat) (x : Source) :
    (t.grab who a n x).core = t.core := by
  unfold State.grab
  split
  · split
    · rfl
    · exact State.updateMonster_core _ _ _ _ fun _ => rfl
  · rfl

/-- 成为超量素材的卡（`State.endLink`）用这一环留着的 4（`Card.hung`），直接盖放的卡（`Card.resets`）用留着的 88 -/
theorem State.core_endLink {t s : State} {l : Link} {k : Nat} (h : t.core ≤ k) :
    (t.endLink s l).core ≤ k + 4 * l.leaveRes := by
  unfold State.endLink
  split
  · rename_i c hc
    split
    · rename_i id hid
      have h1 : c.hung = true := by
        cases hu : c.hung with
        | true => rfl
        | false => simp [hu] at hid
      have hr : 1 ≤ l.leaveRes := by
        simp only [Link.leaveRes, hc, Card.leaveRes, h1, Bool.or_true, Bool.toNat_true]
        split <;> omega
      refine Nat.le_trans (State.layOn_core _ _ _) (Nat.add_le_add h ?_)
      simp only [List.length_singleton]
      omega
    · split
      · rename_i hr
        have hl : l.leaveRes = 22 := by simp only [Link.leaveRes, hc, Card.leaveRes, hr, ↓reduceIte]
        rw [hl]
        exact Nat.le_trans (State.layOne_core _ _ _ _) (by omega)
      · exact State.core_finishLink h
  · exact Nat.le_trans h (Nat.le_add_right _ _)

theorem State.core_settle {t s : State} {l : Link} {k : Nat} (h : t.core ≤ k) :
    (t.settle s l).core ≤ k + 4 * l.leaveRes := by
  unfold State.settle
  split
  · rename_i c hc
    split
    · split
      · rw [show l.leaveRes = c.leaveRes by simp [Link.leaveRes, hc]]
        split
        · rw [State.grab_core]
          exact State.core_place h
        · exact State.core_place h
      · exact State.core_finishLink h
    · exact State.core_endLink h
  · omega

theorem State.core_settleOff {s : State} {l : Link} {k : Nat} (h : s.core ≤ k) :
    (s.settleOff l).core ≤ k + 4 * l.leaveRes := by
  unfold State.settleOff
  split
  · rename_i c hc
    split
    · rw [show l.leaveRes = c.leaveRes by simp [Link.leaveRes, hc]]
      exact State.core_place h
    · exact State.core_finishLink h
  · omega

/-! ### 发动、效果被无效（`State.voidLink`、`State.skipVoid`）

被无效的一环处理时最多增加 4（送去墓地诱发的效果，`Link.leaveRes`）；无效的一环让那张卡回到手卡或者卡组的话最多增加 86
（`Effect.growth`），破坏、除外的话不增加。 -/

theorem State.core_wreckLink {s : State} {l : Link} {k : Nat} (h : s.core ≤ k) :
    (s.wreckLink l).core ≤ k + 4 * l.leaveRes := by
  unfold State.wreckLink
  split
  · rename_i c hc
    have hr : l.leaveRes = c.leaveRes := by simp [Link.leaveRes, hc]
    rw [State.addPending_core, hr]
    exact Nat.add_le_add (State.core_modifyPlayer (fun _ => rfl) h) (Card.leaveFires_weight c l.who true true)
  · exact Nat.le_trans h (Nat.le_add_right _ _)

theorem State.core_forgive {s : State} {l : Link} {k : Nat} (h : s.core ≤ k) : (s.forgive l).core ≤ k :=
  State.core_modifyPlayer (fun _ => rfl) h

theorem State.core_settleVoid {s : State} {l : Link} {k : Nat} (h : s.core ≤ k) :
    (s.settleVoid l).core ≤ k + 4 * l.leaveRes := by
  unfold State.settleVoid
  split
  · exact State.core_finishLink h
  · exact State.core_settleOff h

theorem State.core_skipVoid {s : State} {negated : Bool} {l : Link} {k : Nat} (h : s.core ≤ k) :
    (s.skipVoid negated l).core ≤ k + 4 * l.leaveRes := by
  have h' : ({ s with voided := .act } : State).core ≤ k := h
  unfold State.skipVoid
  split
  · exact State.core_skipLink h
  · dsimp only
    split
    · exact State.core_skipLink h'
    · exact State.core_skipLink h'
    · exact State.core_settleVoid h'
    · exact State.core_wreckLink h'
    · exact Nat.le_trans (State.core_forgive h') (Nat.le_add_right _ _)

/-- 1 张卡除外的话预算不变，加入手卡、回到卡组最多 86 -/
theorem Player.give_weight (p : Player) (to : GraveTo) (c : Card) :
    (p.give to [c]).weight ≤ p.weight + 86 * (to != .banish).toNat := by
  have h3 : stCount [c] ≤ 1 := stCount_le_length _
  cases to with
  | banish => exact Nat.le_add_right _ _
  | hand | deck =>
    refine Nat.le_trans (Player.back_weight _ _ _) ?_
    show _ ≤ p.weight + 86
    simp only [List.length_singleton]
    omega
  | top =>
    refine Nat.le_trans (Player.stackTop_weight _ _) ?_
    show _ ≤ p.weight + 86
    simp only [List.length_singleton]
    omega

theorem Player.liftGrave_one (p : Player) (to : GraveTo) (j : Nat) :
    (p.liftGrave to [j]).weight ≤ p.weight + 86 * (to != .banish).toNat := by
  obtain ⟨h1, h2⟩ := Player.liftGrave_weight p to [j]
  cases to with
  | banish => exact Nat.le_trans (Nat.le_of_eq (h2 rfl)) (Nat.le_add_right _ _)
  | hand | deck | top => exact h1

theorem State.whiskSet_core (s : State) (to : Option GraveTo) (side : Side) (id : Nat) :
    (s.whiskSet to side id).core ≤ s.core + 86 * (to.any (· != .banish)).toNat := by
  unfold State.whiskSet
  split
  · exact Nat.le_trans (State.removeSpellTraps_core _ _ _ _) (Nat.le_add_right _ _)
  · exact Nat.le_trans (State.removeSpellTraps_core _ _ _ _) (Nat.le_add_right _ _)
  · rename_i to' hto
    have h1 : ((some to').any (· != GraveTo.banish)).toNat = 1 := by
      cases to' with
      | banish => exact absurd rfl hto
      | hand | deck | top => rfl
    rw [h1]
    split
    · rename_i c hc
      refine Nat.le_trans (State.bounceSpellTrap_core _ _ _ (List.mem_of_find?_eq_some hc) _) ?_
      cases c.faceUp <;> simp
    · exact Nat.le_add_right _ _

theorem State.whiskMon_core (s : State) (to : GraveTo) (side : Side) (m : Monster) (x : Option Source) :
    (s.whiskMon to side m x).core ≤ s.core + 86 * (to != .banish).toNat := by
  unfold State.whiskMon
  split
  · exact Nat.le_trans (State.removeMonsters_core _ _ _ _) (Nat.le_add_right _ _)
  · rename_i hb
    split
    · exact Nat.le_add_right _ _
    · have h1 : (to != .banish).toNat = 1 := by simp [bne, hb]
      rw [h1]
      exact Nat.le_trans (State.bounceMonster_core _ _ _ _) (by omega)

/-- 卡离开手卡、墓地或者除外状态：预算不增加 -/
theorem Player.release_weight (p : Player) (x : Riser) (j : Nat) : (p.release x j).weight ≤ p.weight := by
  unfold Player.release
  split
  · have := List.length_erase_le (a := x.card) (l := p.hand)
    have := stCount_erase_le p.hand x.card
    simp only [Player.weight]
    omega
  · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- **发动无效的那张卡离开**：破坏、除外的话预算不增加，回到手卡或者卡组最多 86 -/
theorem State.whisk_core (s : State) (to : Option GraveTo) (v : Link) (x : Option Source) :
    (s.whisk to v x).core ≤ s.core + 86 * (to.any (· != .banish)).toNat := by
  unfold State.whisk
  split
  · exact Nat.le_add_right _ _
  · exact State.modifyPlayer_core_add _ _ _ _ (Player.give_weight _ _ _)
  · exact State.whiskSet_core _ _ _ _
  · exact Nat.le_add_right _ _
  · split
    · split
      · rw [State.noteOut_core]
        exact State.modifyPlayer_core_add _ _ _ _
          (Nat.le_trans (Player.give_weight _ _ _) (Nat.add_le_add_right (Player.release_weight _ _ _) _))
      · exact Nat.le_add_right _ _
    · split
      · exact State.whiskMon_core _ _ _ _ _
      · split
        · rw [State.noteGrave_core]
          exact State.modifyPlayer_core_add _ _ _ _ (Player.liftGrave_one _ _ _)
        · exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _

/-- 无效的一环处理最后（`State.voidLink`）：预算最多增加 `Effect.growth` -/
theorem State.voidLink_core (t s : State) (z : Negation) (l : Link) :
    (t.voidLink s z l).core ≤ t.core + (Effect.negateActivation z).growth := by
  have hz : (Effect.negateActivation z).growth = 86 * (z.to.any (· != .banish)).toNat := by
    show 86 * z.gives.toNat = _
    unfold Negation.gives
    rfl
  rw [hz]
  unfold State.voidLink
  split
  · rename_i v _
    have h1 : (if z.spare then t else t.whisk z.to v l.source).core ≤
        t.core + 86 * (z.to.any (· != .banish)).toNat := by
      split
      · exact Nat.le_add_right _ _
      · exact State.whisk_core _ _ _ _
    generalize (if z.spare then t else t.whisk z.to v l.source) = u at h1 ⊢
    dsimp only
    split
    · exact State.core_modifyPlayer (fun _ => rfl) h1
    · exact h1
  · exact Nat.le_add_right _ _

/-- 起动效果结算时增加的预算，放得进发动时用掉的 `Player.effectsLeft`（`IgnEffect.units`） -/
theorem IgnEffect.eval_growth (e : IgnEffect) (atk own : Nat) : (e.eval atk own).toEffect.growth ≤ 86 * e.units := by
  cases e with
  | trig e => exact Effect.growth_units _
  | halfTributeAtk => exact Nat.le_refl 0
  | sendBelow b | vs h => exact Nat.le_refl 0

/-- 对象不受影响（`State.fizzle`）：预算不变 -/
theorem State.fizzle_core (s : State) (who : Side) (e : Effect) (r : Option Ref) :
    (s.fizzle who e r).core = s.core := by
  unfold State.fizzle
  split
  · split
    · cases who <;> rfl
    · rfl
  · rfl

/-- 看不看对象受不受影响（`State.resolveOn`），效果的结算最多让预算增加的都一样 -/
theorem State.resolveOn_core (s : State) (who : Side) (e : Effect) (r : Option Ref) (x : Source) :
    (s.resolveOn who e r x).core ≤ s.core + e.growth := by
  unfold State.resolveOn
  split
  · rw [State.fizzle_core]; exact Nat.le_add_right _ _
  · exact State.resolve_core s who e r x

/-- 一环的效果处理：最多让预算增加 `Link.growth`（「安全」的一环不会增加预算） -/
theorem State.resolveBody_core (s : State) (neg : List Nat) (pos : Nat) (l : Link) :
    (s.resolveBody neg pos l).1.core + 1 ≤ s.core + 1 + l.growth + 4 * l.leaveRes := by
  unfold State.resolveBody
  split
  · have := State.core_skipVoid (negated := decide (pos ∈ neg)) (l := l) (Nat.le_refl s.core)
    dsimp only
    omega
  split
  · have := State.core_settleOff (l := l) (Nat.le_refl s.core)
    dsimp only
    omega
  · split
    · rename_i e he
      simp only [Link.growth, he]
      have := State.resolveOn_core (s.lift l) l.who (e.toEffect.named l.mon) l.ref l.source
      rw [State.lift_core, Effect.named_growth] at this
      rw [State.unlift_core]
      omega
    · rename_i he
      simp only [Link.growth, he]
      split
      · rename_i z k victim mon _ _
        have hd : (if z.bribe = true then s.modifyPlayer victim (·.draw 1) else s).core ≤ s.core := by
          split
          · exact State.core_modifyPlayer (fun p => Player.draw_weight p _) (Nat.le_refl _)
          · exact Nat.le_refl _
        have key : ∀ t : State, t.core ≤ s.core →
            ((t.voidLink s z l).finishLink l).core + 1 ≤ s.core + 1 + l.effect.growth + 4 * l.leaveRes :=
          fun t ht => by
            have h1 := State.voidLink_core t s z l
            have := State.core_finishLink (l := l) (Nat.le_trans h1 (Nat.add_le_add_right ht _))
            simp only [‹l.effect = _›]
            omega
        dsimp only
        apply key
        split
        · exact Nat.le_trans (State.destroyFaceUp_core _ _ _) hd
        · exact hd
      · have key : ∀ t : State, t.core ≤ s.core →
            ((t.voidLink s {} l).finishLink l).core + 1 ≤ s.core + 1 + l.effect.growth + 4 * l.leaveRes :=
          fun t ht => by
            have h1 := State.voidLink_core t s {} l
            have h2 : (Effect.negateActivation {}).growth = 0 := rfl
            have := State.core_finishLink (l := l) (Nat.le_trans h1 (Nat.add_le_add_right ht _))
            omega
        dsimp only
        apply key
        split
        · exact State.destroyFaceUp_core _ _ _
        · exact Nat.le_refl _
      · dsimp only
        have h0 := State.resolveOn_core (s.lift l) l.who l.effect l.ref l.source
        rw [State.lift_core] at h0
        have := State.core_settle
          (t := (((s.lift l).resolveOn l.who l.effect l.ref l.source).spareFoe l.who l.card).unlift s l) (s := s)
          (l := l) (by rw [State.unlift_core, State.spareFoe_core]; exact h0)
        omega

/-- 停止攻击（`State.stopAttack`）：攻击还留着，预算不变 -/
theorem State.stopAttack_core (s : State) : s.stopAttack.core = s.core := by
  unfold State.stopAttack
  split
  · rename_i b hb
    split
    · split
      · simp [State.core, State.battleBudget, hb]
      · split
        · simp [State.core, State.battleBudget, hb]
        · rfl
    · rfl
  · rfl

/-- 把自己特殊召唤（`State.riseUp`）：最多 +78（怪兽和它诱发的效果；手卡的卡离开手卡 -82，这里不用） -/
theorem State.riseUp_core (s : State) (who : Side) (x : Riser) : (s.riseUp who x).core ≤ s.core + 78 := by
  unfold State.riseUp
  split
  · split
    · dsimp only
      refine State.core_spCall (k := s.core) (s := s.modifyPlayer who (·.release x _)) (by rfl) (by rfl)
        (by rw [State.noteOut_core, State.core_nextId_eq]) ?_
      exact State.modifyPlayer_core_le _ _ _ fun p => Player.release_weight p x _
    · omega
  · omega

/-- 发动被无效：手卡的这张卡送去墓地，预算不会增加 -/
theorem State.riseOff_core (s : State) (who : Side) (x : Riser) : (s.riseOff who x).core ≤ s.core := by
  unfold State.riseOff
  split
  · refine State.modifyPlayer_core_le _ _ _ fun p => ?_
    have := List.length_erase_le (a := x.card) (l := p.hand)
    have := stCount_erase_le p.hand x.card
    simp only [Player.weight]
    omega
  · exact Nat.le_refl _

theorem State.riseVoid_core (s : State) (who : Side) (x : Riser) : (s.riseVoid who x).core ≤ s.core := by
  unfold State.riseVoid
  split
  · exact State.riseOff_core _ _ _
  · split
    · exact State.riseOff_core _ _ _
    · exact Nat.le_refl _

/-- 把自己特殊召唤的效果的处理（`State.riseBody`）：特殊召唤最多 +78，另外的效果最多 `Link.growth` -/
theorem State.riseBody_core (s : State) (neg : List Nat) (pos : Nat) (l : Link) (x : Riser) :
    (s.riseBody neg pos l x).1.core ≤ s.core + l.growth + 4 * l.leaveRes + 78 := by
  unfold State.riseBody
  split
  · dsimp only
    omega
  · split
    · have := State.riseVoid_core s l.who x
      dsimp only
      omega
    · split
      · dsimp only
        omega
      · dsimp only
        rw [State.modifyPlayer_core_eq _ _ (·.swearOath x.rise.oath) (fun _ => rfl)]
        split
        · split
          · omega
          · have h1 := State.resolveBody_core s neg pos l
            have h2 := State.riseUp_core (s.resolveBody neg pos l).1 l.who x
            split <;> omega
        · split
          · have h1 := State.riseUp_core s l.who x
            have h2 := State.resolveBody_core (s.riseUp l.who x) neg pos l
            omega
          · omega

theorem State.linkBody_core (s : State) (neg : List Nat) (pos : Nat) (l : Link) :
    (s.linkBody neg pos l).1.core + 1 ≤ s.core + 1 + l.growth + 4 * l.leaveRes + l.riseRes := by
  unfold State.linkBody Link.riseRes
  cases l.rise with
  | some x =>
    have := State.riseBody_core s neg pos l x
    dsimp only
    omega
  | none => exact State.resolveBody_core s neg pos l

/-! ## 战斗 -/

/-- 伤害计算（`State.fight`）：被破坏的怪兽离场减少的 4 够「战斗破坏对方怪兽时」的效果用，
「给与对方战斗伤害时」的效果最多 4 -/
theorem State.fight_core (s : State) (b : Attack) (a d : Monster) : (s.fight b a d).core ≤ s.core + 4 := by
  unfold State.fight
  split
  · dsimp only
    split
    · refine Nat.le_trans (State.hurtBy_core _ _ _ _ _ _) (Nat.add_le_add_right ?_ 4)
      have := State.destroying_core (s.battleDestroy .opp d.id (s.battleAtk b a))
        (s.battleKills .opp d.id (s.battleAtk b a)) .mine a d
      have := State.battleDestroy_core_toNat s .opp d.id (s.battleAtk b a)
      omega
    · split
      · refine Nat.le_trans (State.hurtBy_core _ _ _ _ _ _) (Nat.add_le_add_right ?_ 4)
        have := State.destroying_core (s.battleDestroy .mine a.id (s.atkOf .opp d))
          (s.battleKills .mine a.id (s.atkOf .opp d)) .opp d a
        have := State.battleDestroy_core_toNat s .mine a.id (s.atkOf .opp d)
        omega
      · split
        · omega
        · have h1 := State.battleDestroy_core_toNat s .opp d.id (s.battleAtk b a)
          have h2 := State.battleDestroy_core_toNat (s.battleDestroy .opp d.id (s.battleAtk b a)) .mine a.id
            (s.atkOf .opp d)
          have h3 := State.destroying_core ((s.battleDestroy .opp d.id (s.battleAtk b a)).battleDestroy .mine a.id
            (s.atkOf .opp d)) (s.battleKills .opp d.id (s.battleAtk b a)) .mine a d
          have h4 := State.destroying_core (((s.battleDestroy .opp d.id (s.battleAtk b a)).battleDestroy .mine a.id
            (s.atkOf .opp d)).destroying (s.battleKills .opp d.id (s.battleAtk b a)) .mine a d)
            ((s.battleDestroy .opp d.id (s.battleAtk b a)).battleKills .mine a.id (s.atkOf .opp d)) .opp d a
          omega
  · dsimp only
    have hf := State.flipTo_core s .opp d.id .defense (by decide)
    generalize s.flipTo .opp d.id .defense = t at hf ⊢
    split
    · have h1 := State.battleDestroy_core_toNat t .opp d.id (t.battleAtk b a)
      have h2 := State.destroying_core (t.battleDestroy .opp d.id (t.battleAtk b a))
        (t.battleKills .opp d.id (t.battleAtk b a)) .mine a d
      split
      · exact Nat.le_trans (State.hurtBy_core _ _ _ _ _ _) (by omega)
      · omega
    · split
      · exact Nat.le_trans (State.hurtBy_core _ _ _ _ _ _) (by omega)
      · omega

/-! 伤害计算不改变窗口、连锁和进行中的攻击 -/

/-- `t` 的窗口、连锁和进行中的攻击和 `s` 的一样 -/
def State.SameWC (t s : State) : Prop := t.window = s.window ∧ t.chain = s.chain ∧ t.battle = s.battle

theorem State.SameWC.refl (s : State) : s.SameWC s := ⟨rfl, rfl, rfl⟩

theorem State.wc_modifyPlayer {t s : State} {side : Side} {f : Player → Player} (h : t.SameWC s) :
    (t.modifyPlayer side f).SameWC s := by
  cases side <;> exact h

theorem State.wc_toGrave {t s : State} {side : Side} {ms : List Monster} {b d : Bool} {why : Gone}
    (h : t.SameWC s) :
    (t.toGrave side ms b d why).SameWC s :=
  State.wc_modifyPlayer (State.wc_modifyPlayer h)

theorem State.wc_dropMonsters {t s : State} {side : Side} {pred : Monster → Bool} {b g : Bool}
    (h : t.SameWC s) : (t.dropMonsters side pred b g).SameWC s :=
  State.wc_toGrave (State.wc_modifyPlayer h)

theorem State.wc_dropSpellTraps {t s : State} {side : Side} {pred : SetCard → Bool} {b d x : Bool}
    (h : t.SameWC s) : (t.dropSpellTraps side pred b d x).SameWC s :=
  State.wc_modifyPlayer h

theorem State.wc_release {t s : State} {ids : List Nat} {b : Bool} (h : t.SameWC s) :
    (t.release ids b).SameWC s := by
  unfold State.release
  exact State.wc_modifyPlayer (State.wc_modifyPlayer h)

theorem State.wc_releaseWith {t s : State} {ids : List Nat} {b : Bool} {off : SetCard → Bool} (h : t.SameWC s) :
    (t.releaseWith ids b off).SameWC s := by
  unfold State.releaseWith
  exact State.wc_modifyPlayer (State.wc_modifyPlayer h)

theorem State.wc_removeMonsters {t s : State} {side : Side} {pred : Monster → Bool} {b g : Bool}
    (h : t.SameWC s) : (t.removeMonsters side pred b g).SameWC s :=
  State.wc_dropSpellTraps (State.wc_dropSpellTraps (State.wc_dropMonsters (State.wc_release h)))

theorem State.wc_binding {t s : State} {n : Nat} (h : t.SameWC s) : (t.binding n).SameWC s := h

theorem State.wc_removeSpellTraps {t s : State} {side : Side} {pred : SetCard → Bool} {b g : Bool}
    (h : t.SameWC s) : (t.removeSpellTraps side pred b g).SameWC s := by
  unfold State.removeSpellTraps State.dropBound
  exact State.wc_binding (State.wc_removeMonsters (State.wc_removeMonsters (State.wc_removeMonsters
    (State.wc_removeMonsters (State.wc_modifyPlayer h)))))

theorem State.wc_missTiming {t s : State} (h : t.SameWC s) : t.missTiming.SameWC s := h

theorem State.wc_hurt {t s : State} {side : Side} {b : Attack} {n : Nat} (h : t.SameWC s) :
    (t.hurt side b n).SameWC s := by
  unfold State.hurt
  split
  · exact h
  · exact State.wc_modifyPlayer h

theorem State.wc_updateMonster {t s : State} {side : Side} {id : Nat} {f : Monster → Monster}
    (h : t.SameWC s) : (t.updateMonster side id f).SameWC s :=
  State.wc_modifyPlayer h

theorem State.wc_addPending {t s : State} {ps : List Pend} (h : t.SameWC s) : (t.addPending ps).SameWC s := h

theorem State.wc_notice {t s : State} {hs : List Happening} (h : t.SameWC s) : (t.notice hs).SameWC s :=
  State.notice_ind (P := fun u => u.SameWC s) t hs h fun u p hu => by
    unfold State.noticeOne
    split
    · exact hu
    · exact State.wc_addPending (State.wc_modifyPlayer hu)

/-- 场上的卡看离场的怪兽（`State.mourn`）：窗口、连锁、战斗不变 -/
theorem State.wc_mourn {t s : State} (h : t.SameWC s) : t.mourn.SameWC s :=
  State.wc_notice (hs := t.lossNews ++ t.fellNews) h

/-- 支付代价（`State.payCost`）：窗口、连锁、战斗不变 -/
theorem State.payCost_wc (s : State) (who : Side) (i : Nat) (use : Monster → Monster) (ts : List Nat) (why : Gone) :
    (s.payCost who i use ts why).SameWC s := by
  unfold State.payCost
  refine State.wc_mourn ?_
  cases who <;> exact ⟨rfl, rfl, rfl⟩

/-- 作为代价回到手卡、卡组（`State.payBack`）：一张一张处理（`State.payBackOne`），最后看离场的怪兽（`State.mourn`） -/
theorem State.payBack_ind {P : State → Prop} (s : State) (who : Side) (ids : List Nat) {to : Home} (h0 : P s)
    (h : ∀ t id, P t → P (t.payBackOne who id to)) (hm : ∀ t, P t → P t.mourn) : P (s.payBack who ids to) := by
  have hf : ∀ (l : List Nat) (t : State), P t → P (l.foldl (·.payBackOne who · to) t) := by
    intro l
    induction l with
    | nil => exact fun _ ht => ht
    | cons a l ih => exact fun t ht => ih _ (h t a ht)
  unfold State.payBack
  split
  · exact h0
  · exact hm _ (hf ids s h0)

theorem State.wc_bounceMonster {t s : State} {side : Side} {m : Monster} {to : Home} (h : t.SameWC s) :
    (t.bounceMonster side m to).SameWC s := by
  unfold State.bounceMonster State.toHand
  exact State.wc_dropSpellTraps (State.wc_dropSpellTraps (State.wc_modifyPlayer (State.wc_modifyPlayer
    (State.wc_modifyPlayer (State.wc_release h)))))

theorem State.wc_bounceSpellTrap {t s : State} {side : Side} {c : SetCard} {to : Home} (h : t.SameWC s) :
    (t.bounceSpellTrap side c to).SameWC s := by
  unfold State.bounceSpellTrap State.dropBound
  exact State.wc_binding (State.wc_removeMonsters (State.wc_removeMonsters (State.wc_removeMonsters
    (State.wc_removeMonsters (State.wc_modifyPlayer h)))))

theorem State.payBackOne_wc {t s : State} {who : Side} {id : Nat} {to : Home} (h : t.SameWC s) :
    (t.payBackOne who id to).SameWC s := by
  unfold State.payBackOne
  split
  · exact h
  · dsimp only
    split
    · exact State.wc_bounceSpellTrap (State.wc_modifyPlayer h)
    · exact State.wc_bounceMonster (State.wc_modifyPlayer h)
    · exact State.wc_modifyPlayer h

theorem State.payBack_wc (s : State) (who : Side) (ids : List Nat) (to : Home := .hand) :
    (s.payBack who ids to).SameWC s :=
  State.payBack_ind (P := fun t => t.SameWC s) s who ids (State.SameWC.refl s) (fun _ _ => State.payBackOne_wc)
    fun _ => State.wc_mourn

/-- 从手卡、场上、卡组里选的代价（`State.payPick`）：窗口、连锁、战斗不变 -/
theorem State.payPick_wc (s : State) (who : Side) (k : PickCost) (d : List Nat) : (s.payPick who k d).SameWC s := by
  have h : (if (picksIn 0 d).isEmpty then s else s.payCost who 0 id (picksIn 0 d) k.how.gone).SameWC s := by
    split
    · exact State.SameWC.refl s
    · exact s.payCost_wc who 0 id _ _
  unfold State.payPick
  dsimp only
  split
  · exact s.payBack_wc who _ _
  split
  · exact h
  · exact State.wc_mourn (State.wc_removeSpellTraps h)

/-- 作为代价解放怪兽、把场上的卡送去墓地（`State.payTributes`）：窗口、连锁、战斗不变 -/
theorem State.detachMats_wc (s : State) (who : Side) (i : Nat) (ds : List Nat) :
    (s.detachMats who i ds).SameWC s := by
  unfold State.detachMats
  split
  · exact State.wc_modifyPlayer (State.wc_modifyPlayer (State.SameWC.refl s))
  · exact State.SameWC.refl s

theorem State.stripMats_wc (s : State) (who : Side) (ks : List Nat) : (s.stripMats who ks).SameWC s :=
  State.stripMats_ind (P := fun t => t.SameWC s) s who ks (State.SameWC.refl s) fun t i ds h =>
    have h1 := State.detachMats_wc t who i ds
    ⟨h1.1.trans h.1, h1.2.1.trans h.2.1, h1.2.2.trans h.2.2⟩

theorem State.payTributes_wc (s : State) (who : Side) (c : Cost) (d : List Nat) : (s.payTributes who c d).SameWC s := by
  cases c with
  | tribute n f a b => exact s.payCost_wc who 0 id d _
  | sendST n f u m => exact State.wc_mourn (State.wc_removeSpellTraps (State.SameWC.refl s))
  | pick k => exact s.payPick_wc who k d
  | detach k => exact s.stripMats_wc who d
  | _ => exact State.SameWC.refl s

theorem State.wc_flipTo {t s : State} {side : Side} {id : Nat} {pos : Position} {q : Bool} (h : t.SameWC s) :
    (t.flipTo side id pos q).SameWC s := by
  unfold State.flipTo
  split
  · dsimp only
    split
    · exact State.wc_addPending (State.wc_updateMonster h)
    · exact State.wc_updateMonster h
  · exact h

theorem State.wc_battleDestroy {t s : State} {side : Side} {id foe : Nat} (h : t.SameWC s) :
    (t.battleDestroy side id foe).SameWC s := by
  unfold State.battleDestroy
  split
  · exact h
  · split
    · exact h
    · exact State.wc_updateMonster h
    · exact State.wc_removeMonsters (State.wc_updateMonster h)

theorem State.wc_destroying {t s : State} {kill : Bool} {side : Side} {m foe : Monster} (h : t.SameWC s) :
    (t.destroying kill side m foe).SameWC s := by
  unfold State.destroying
  split
  · exact State.wc_notice (State.wc_addPending h)
  · exact h

theorem State.wc_dealing {t s : State} {side : Side} {id : Nat} {d : Bool} {n : Nat} (h : t.SameWC s) :
    (t.dealing side id d n).SameWC s := by
  unfold State.dealing
  split
  · dsimp only
    split
    · exact h
    · exact State.wc_addPending h
  · exact h

theorem State.wc_hurtBy {t s : State} {side : Side} {b : Attack} {n id : Nat} {d : Bool} (h : t.SameWC s) :
    (t.hurtBy side b n id d).SameWC s := by
  unfold State.hurtBy
  dsimp only
  split
  · exact State.wc_notice (State.wc_dealing (State.wc_hurt h))
  · exact State.wc_hurt h

theorem State.fight_wc (s : State) (b : Attack) (a d : Monster) : (s.fight b a d).SameWC s := by
  unfold State.fight
  split <;> dsimp only <;> (repeat' split) <;>
    repeat (first
      | exact State.SameWC.refl _
      | refine State.wc_hurtBy ?_
      | refine State.wc_hurt ?_
      | refine State.wc_battleDestroy ?_
      | refine State.wc_destroying ?_
      | refine State.wc_flipTo ?_
      | refine State.wc_updateMonster ?_)

/-- 伤害计算不改变窗口、连锁和进行中的攻击 -/
theorem State.damageCalc_wc (s : State) (b : Attack) : (s.damageCalc b).SameWC s := by
  unfold State.damageCalc
  split
  · split
    · exact State.wc_hurtBy (State.SameWC.refl _)
    · split
      · exact State.fight_wc _ _ _ _
      · exact State.SameWC.refl _
  · exact State.SameWC.refl _

theorem State.damageCalc_core (s : State) (b : Attack) : (s.damageCalc b).core ≤ s.core + 4 := by
  unfold State.damageCalc
  split
  · split
    · exact State.hurtBy_core _ _ _ _ _ _
    · split
      · exact State.fight_core _ _ _ _
      · omega
  · omega

/-! ### 要被战斗破坏的怪兽等「伤害计算后」的效果处理完才离场（`State.strike`、`State.battleBreak`） -/

theorem Monster.hushed_pot (m : Monster) : m.hushed.pot ≤ m.pot := by
  unfold Monster.hushed
  split
  · exact m.negate_pot_le
  · exact Nat.le_refl _

theorem State.battleMark_core (s : State) (side : Side) (id foe : Nat) : (s.battleMark side id foe).core ≤ s.core := by
  unfold State.battleMark
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.le_of_eq (State.updateMonster_core _ _ _ _ (fun _ => rfl))
    · exact State.updateMonster_core_le _ _ _ _ (fun m => m.hushed_pot)

theorem State.fightHeld_core (s : State) (b : Attack) (a d : Monster) :
    (s.fightHeld b a d).core ≤ s.core + 4 := by
  unfold State.fightHeld
  split
  · dsimp only
    split
    · exact Nat.le_trans (State.hurtBy_core _ _ _ _ _ _) (Nat.add_le_add_right (State.battleMark_core _ _ _ _) 4)
    · split
      · exact Nat.le_trans (State.hurtBy_core _ _ _ _ _ _) (Nat.add_le_add_right (State.battleMark_core _ _ _ _) 4)
      · split
        · omega
        · exact Nat.le_trans (State.battleMark_core _ _ _ _)
            (Nat.le_trans (State.battleMark_core _ _ _ _) (Nat.le_add_right _ _))
  · dsimp only
    have hf := State.flipTo_core s .opp d.id .defense (by decide)
    generalize s.flipTo .opp d.id .defense = t at hf ⊢
    split
    · split
      · exact Nat.le_trans (State.hurtBy_core _ _ _ _ _ _)
          (Nat.add_le_add_right (Nat.le_trans (State.battleMark_core _ _ _ _) hf) 4)
      · exact Nat.le_trans (State.battleMark_core _ _ _ _) (by omega)
    · split
      · exact Nat.le_trans (State.hurtBy_core _ _ _ _ _ _) (by omega)
      · omega

theorem State.wc_battleMark {t s : State} {side : Side} {id foe : Nat} (h : t.SameWC s) :
    (t.battleMark side id foe).SameWC s := by
  unfold State.battleMark
  split
  · exact h
  · split
    · exact h
    · exact State.wc_updateMonster h
    · exact State.wc_updateMonster h

theorem State.fightHeld_wc (s : State) (b : Attack) (a d : Monster) : (s.fightHeld b a d).SameWC s := by
  unfold State.fightHeld
  split <;> dsimp only <;> (repeat' split) <;>
    repeat (first
      | exact State.SameWC.refl _
      | refine State.wc_hurtBy ?_
      | refine State.wc_battleMark ?_
      | refine State.wc_flipTo ?_)

/-- 「伤害计算后」的效果要诱发的时候的伤害计算（`State.strike`）：「给与对方战斗伤害时」的效果最多 4，
这次攻击留着的从 20 变成 8 -/
theorem State.strike_core (s : State) (b : Attack) (hb : s.battle = some b) (hstep : b.step = .damageCalc) :
    (s.strike b).core + 8 ≤ s.core := by
  have key : ∀ (t : State) (h : Bool) (p : Option Position), t.SameWC s → t.core ≤ s.core + 4 →
      ({ t with battle := some { b with step := .battled, hidden := h, stance := p } } : State).core + 8 ≤ s.core := by
    intro t h p hw hc
    have := State.setBattle_core t { b with step := .battled, hidden := h, stance := p }
    have ht : t.battleBudget = 20 := by simp [State.battleBudget, hw.2.2, hb, hstep, AttackStep.weight]
    simp only [ht, AttackStep.weight] at this
    omega
  unfold State.strike
  dsimp only
  apply key
  · split
    · split
      · exact State.wc_hurtBy (State.SameWC.refl _)
      · exact State.fightHeld_wc _ _ _ _
      · exact State.SameWC.refl _
    · exact State.SameWC.refl _
  · split
    · split
      · exact State.hurtBy_core _ _ _ _ _ _
      · exact State.fightHeld_core _ _ _ _
      · omega
    · omega

theorem State.strike_wc (s : State) (b : Attack) :
    (s.strike b).window = s.window ∧ (s.strike b).chain = s.chain := by
  have key : ∀ t : State, t.SameWC s → t.window = s.window ∧ t.chain = s.chain := fun t h => ⟨h.1, h.2.1⟩
  unfold State.strike
  dsimp only
  apply key
  split
  · split
    · exact State.wc_hurtBy (State.SameWC.refl _)
    · exact State.fightHeld_wc _ _ _ _
    · exact State.SameWC.refl _
  · exact State.SameWC.refl _

/-- 有一只满足 `pred` 的怪兽在场上的话，把满足 `pred` 的怪兽移走至少减少 4 -/
theorem State.removeMonsters_core_mem {s : State} {side : Side} {pred : Monster → Bool} {m : Monster}
    (hm : m ∈ (s.player side).monsters) (hp : pred m = true) : (s.removeMonsters side pred).core + 4 ≤ s.core := by
  have hr := State.removeMonsters_core_lt s side pred false
  have hc : 0 < ((s.player side).monsters.filter pred).length :=
    List.length_pos_of_mem (List.mem_filter.2 ⟨hm, hp⟩)
  omega

/-- 对方的怪兽离场，自己的怪兽不变 -/
theorem State.removeMonsters_opp_me (s : State) (pred : Monster → Bool) (b : Bool) :
    (s.removeMonsters .opp pred b).me.monsters = s.me.monsters := by
  unfold State.removeMonsters State.detach State.dropSpellTraps State.dropMonsters State.toGrave
  cases b <;> rfl

theorem State.wc_removeIf {t s : State} {side : Side} {pred : Monster → Bool} {k : Bool} (h : t.SameWC s) :
    (if k then t.removeMonsters side pred else t).SameWC s := by
  split
  · exact State.wc_removeMonsters h
  · exact h

/-- 要被战斗破坏的怪兽开始被战斗破坏（`State.fall`）：只改记号 -/
theorem State.fall_core (s : State) : s.fall.core = s.core := by
  have key : ∀ (t : State) (side : Side),
      (t.updateMonsters side (·.doomed) fun m => { m with byBattle := true }).core = t.core := fun t side =>
    State.updateMonsters_core t side _ _ (fun _ => rfl)
  exact (key _ .opp).trans (key s .mine)

/-- 伤害计算后诱发的效果处理完之后的战斗破坏（`State.battleBreak`）：离场的怪兽每只至少减少 4，
够「战斗破坏对方怪兽时」的效果用 -/
theorem State.battleBreak_core (s : State) (b : Attack) : (s.battleBreak b).core ≤ s.core := by
  have hr : ∀ (t : State) (side : Side) (pred : Monster → Bool) (k : Bool),
      (if k then t.removeMonsters side pred else t).core ≤ t.core := by
    intro t side pred k
    split
    · exact State.removeMonsters_core _ _ _ _
    · exact Nat.le_refl _
  unfold State.battleBreak
  dsimp only
  split
  · rename_i a d ha hd
    simp only [ha, hd, Option.any_some]
    have h1 : (if d.byBattle then s.removeMonsters .opp fun m => b.target == some m.id else s).core +
        4 * d.byBattle.toNat ≤ s.core := by
      obtain ⟨i, hi, hd⟩ := Option.bind_eq_some_iff.1 hd
      cases d.byBattle with
      | false => simp
      | true =>
        have hid := List.find?_some hd
        exact State.removeMonsters_core_mem (side := .opp) (List.mem_of_find?_eq_some hd)
          (by simp only [beq_iff_eq] at hid; simp [hi, hid])
    have hme : (if d.byBattle then s.removeMonsters .opp fun m => b.target == some m.id else s).me.monsters =
        s.me.monsters := by
      split
      · exact State.removeMonsters_opp_me _ _ _
      · rfl
    generalize (if d.byBattle then s.removeMonsters .opp fun m => b.target == some m.id else s) = t at h1 hme ⊢
    have h2 : (if a.byBattle then t.removeMonsters .mine (·.id == b.attacker) else t).core +
        4 * a.byBattle.toNat ≤ t.core := by
      cases a.byBattle with
      | false => simp
      | true =>
        exact State.removeMonsters_core_mem (side := .mine) (m := a)
          (by simp only [State.player, hme]; exact List.mem_of_find?_eq_some ha)
          (by have := List.find?_some ha; exact this)
    generalize (if a.byBattle then t.removeMonsters .mine (·.id == b.attacker) else t) = u at h2 ⊢
    have h3 := State.destroying_core u d.byBattle .mine a (b.before d)
    have h4 := State.destroying_core (u.destroying d.byBattle .mine a (b.before d)) a.byBattle .opp d a
    omega
  · exact Nat.le_trans (hr _ _ _ _) (hr _ _ _ _)

theorem State.battleBreak_wc (s : State) (b : Attack) : (s.battleBreak b).SameWC s := by
  unfold State.battleBreak
  dsimp only
  split
  · exact State.wc_destroying (State.wc_destroying (State.wc_removeIf (State.wc_removeIf (State.SameWC.refl _))))
  · exact State.wc_removeIf (State.wc_removeIf (State.SameWC.refl _))

/-! ### 战斗里诱发的效果（`State.clashFires`、`State.stopFires`）：每个时点最多 2 个，都是「安全」的 -/

theorem fires_toList_length (o : Option Monster) (f : Monster → List Pend) (h : ∀ m, (f m).length ≤ 1) :
    (o.toList.flatMap f).length ≤ 1 := by
  cases o with
  | none => simp
  | some m => simpa using h m

/-- 每只怪兽最多诱发 1 个效果：两只怪兽合起来（再挑出一部分）最多 8 -/
theorem pendWeight_two (x y : Option Monster) (f g : Monster → List Pend) (q : Pend → Bool)
    (hf : ∀ m, (f m).length ≤ 1) (hg : ∀ m, (g m).length ≤ 1) :
    pendWeight ((x.toList.flatMap f ++ y.toList.flatMap g).filter q) ≤ 8 := by
  have h1 := fires_toList_length x f hf
  have h2 := fires_toList_length y g hg
  have hl := List.length_filter_le q (x.toList.flatMap f ++ y.toList.flatMap g)
  rw [pendWeight_eq]
  rw [List.length_append] at hl
  omega

theorem State.clashFires_weight (s : State) (b : Attack) (t : BattleTime) : pendWeight (s.clashFires b t) ≤ 8 :=
  pendWeight_two _ _ _ _ _ (fun m => m.fires_length _ _) (fun m => m.fires_length _ _)

theorem State.dull_wc (s : State) (side : Side) (id : Nat) (bar : Bool) : (s.dull side id bar).SameWC s := by
  cases side <;> exact ⟨rfl, rfl, rfl⟩

theorem State.dullIf_spec (s : State) (side : Side) (id : Nat) (x : Option Bool) :
    (s.dullIf side id x).core = s.core ∧ (s.dullIf side id x).SameWC s := by
  cases x with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some bar => exact ⟨State.dull_core _ _ _ _, State.dull_wc _ _ _ _⟩

/-- 记下效果会无效的怪兽（`State.hush`）：预算、窗口、连锁、战斗不变 -/
theorem State.hush_spec (s : State) (b : Attack) : (s.hush b).core = s.core ∧ (s.hush b).SameWC s := by
  unfold State.hush
  split
  · split
    · obtain ⟨h1, h2, h3, h4⟩ := State.dullIf_spec s .opp _ (s.hushed b _ _).1
      obtain ⟨h5, h6, h7, h8⟩ := State.dullIf_spec (s.dullIf .opp _ (s.hushed b _ _).1) .mine _ (s.hushed b _ _).2
      exact ⟨h5.trans h1, h6.trans h2, h7.trans h3, h8.trans h4⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- 伤害计算和「伤害计算后」诱发的效果（`State.calcNow`）：预算不会增加 -/
theorem State.calcNow_core (s0 : State) (b : Attack) (hb0 : s0.battle = some b) (hstep : b.step = .damageCalc) :
    (s0.calcNow b).core ≤ s0.core := by
  have hh := s0.hush_spec b
  have hb : (s0.hush b).battle = some b := hh.2.2.2.trans hb0
  rw [← hh.1]
  unfold State.calcNow
  generalize s0.hush b = s at hb ⊢
  have h1 := State.notice_core ((s.strike b).addPending ((s.strike b).clashFires { b with step := .battled } .after))
    [.fought (s.strike b).fighters]
  rw [State.addPending_core] at h1
  have h2 := s.strike_core b hb hstep
  have h3 := (s.strike b).clashFires_weight { b with step := .battled } .after
  dsimp only
  omega

theorem State.calcNow_wc (s0 : State) (b : Attack) :
    (s0.calcNow b).window = s0.window ∧ (s0.calcNow b).chain = s0.chain := by
  have hh := s0.hush_spec b
  rw [← hh.2.1, ← hh.2.2.1]
  unfold State.calcNow
  generalize s0.hush b = s
  have hf := s.strike_wc b
  have hn := State.wc_notice (hs := [.fought (s.strike b).fighters]) (State.wc_addPending
    (ps := (s.strike b).clashFires { b with step := .battled } .after) (State.SameWC.refl (s.strike b)))
  exact ⟨hn.1.trans hf.1, hn.2.1.trans hf.2⟩

/-- 攻击对象转移为特殊召唤的怪兽（`State.lureTo`）：马上进行伤害计算的话攻击留着的从 30 变成 8，预算不会增加 -/
theorem State.lureTo_core (s : State) (x : Source) (z : Lure) (id : Nat) : (s.lureTo x z id).core ≤ s.core := by
  unfold State.lureTo
  split
  · rename_i b hb
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      split
      · dsimp only
        refine Nat.le_trans (State.calcNow_core _ _ rfl rfl) ?_
        simp only [State.core, State.battleBudget, hb, h.1.1, AttackStep.weight]
        omega
      · dsimp only
        split
        · exact Nat.le_trans (State.applySet_core _ _ _ _ _)
            (Nat.le_trans (State.missTiming_core _) (Nat.le_of_eq (State.redirect_core _ _ _)))
        · exact Nat.le_of_eq (State.redirect_core _ _ _)
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem State.lured_core (s : State) (n : Nat) (l : Link) : (s.lured n l).core ≤ s.core := by
  unfold State.lured
  split
  · exact State.lureTo_core _ _ _ _
  · exact Nat.le_refl _

/-- 给与攻击力的差的伤害、攻击力上升那个差（`State.gapBurn`）不改变预算 -/
theorem State.gapBurn_core (s : State) (who : Side) (x : Option (Side × Monster)) (id : Option Nat) :
    (s.gapBurn who x id).core = s.core := by
  have hp : ∀ (d : Nat) (m : Monster), (if m.faceUp then m.plus d true else m).pot = m.pot := fun d m => by
    split <;> rfl
  have hd : ∀ n : Nat, (s.modifyPlayer who.other (·.damage n)).core = s.core := fun n =>
    State.modifyPlayer_core_eq _ _ _ fun _ => rfl
  unfold State.gapBurn
  split
  · dsimp only
    split
    · split
      · exact hd _
      · rw [State.updateMonster_core _ _ _ _ (hp _), State.updateMonster_core _ _ _ _ (hp _)]
        exact hd _
    · exact hd _
  · rfl

/-- 接着处理的后半句（`State.goNext`）让预算最多增加 `Follow.tail`（要再选一次卡的在 `State.sequel`，`Follow.held`） -/
theorem State.goNext_core (t s : State) (l : Link) (f : Follow) :
    (t.goNext s l f.next).core + f.held ≤ t.core + f.tail := by
  have h : ∀ (w : Side) (e : Effect) (r : Option Ref), e.safe = true → (t.resolveOn w e r l.source).core ≤ t.core :=
    fun w e r he => by
      have := State.resolveOn_core t w e r l.source
      rwa [Effect.growth_of_safe he, Nat.add_zero] at this
  have old : ∀ n : Next, (∀ e on foe, n ≠ .fx e on foe) → (t.goNext s l n).core ≤ t.core := by
    intro n hn
    unfold State.goNext
    split
    · exact absurd rfl (hn _ _ _)
    · split
      · split <;> exact h _ _ _ rfl
      · exact Nat.le_refl _
    · split <;> exact h _ _ _ rfl
    · split
      · exact h _ _ _ rfl
      · exact Nat.le_refl _
    · split
      · exact h _ _ _ rfl
      · exact Nat.le_refl _
    · split
      · exact h _ _ _ rfl
      · exact Nat.le_refl _
    · split
      · split
        · exact State.core_noteGrave (State.core_modifyPlayer (fun _ => rfl) (Nat.le_refl _))
        · exact Nat.le_refl _
      · exact Nat.le_refl _
    · exact State.core_modifyPlayer (fun p => Player.draw_weight p _) (Nat.le_refl _)
    · exact Nat.le_of_eq (State.gapBurn_core _ _ _ _)
    · exact Nat.le_refl _
  unfold Follow.held Follow.tail
  cases hn : f.next with
  | fx e on foe =>
    simp only [State.goNext, Nat.add_zero]
    exact State.resolveOn_core ..
  | pick e may kin =>
    simp only [State.goNext]
    exact Nat.le_refl _
  | _ =>
    simp only [Nat.add_zero]
    exact old _ (fun _ _ _ h => nomatch h)

theorem Follow.held_le (f : Follow) : f.held ≤ f.tail := by
  unfold Follow.held Follow.tail
  split <;> simp_all

/-- 接着处理的效果（`State.followed`）：预算最多增加后半句的（`Link.tail`），留着停下来选卡的那一环的（`Link.held`） -/
theorem State.followed_core (t s : State) (neg : List Nat) (pos : Nat) (l : Link) :
    (t.followed s neg pos l).core + l.held ≤ t.core + l.tail := by
  unfold State.followed Link.held Link.tail
  split
  · rename_i f hf
    simp only [hf, Follow.heldOf, Follow.tailOf, Option.map_some, Option.getD_some]
    have h0 := f.held_le
    split
    · exact Nat.add_le_add_left h0 _
    · split
      · split
        · exact Nat.add_le_add_left h0 _
        · have h1 := State.goNext_core t.missTiming s l f
          have h2 := State.missTiming_core t
          have h3 := State.mournFrom_core (t.missTiming.goNext s l f.next) t l
          omega
      · have h1 := State.goNext_core t s l f
        have h3 := State.mournFrom_core (t.goNext s l f.next) t l
        omega
  · rename_i hf
    simp only [hf, Follow.heldOf, Follow.tailOf, Option.map_none, Option.getD_none]
    exact Nat.le_refl _

/-- 记下后半句里的「这回合自己不能……」（`State.vowed`）：不影响预算 -/
theorem State.vowed_core (t s : State) (neg : List Nat) (pos : Nat) (l : Link) :
    (t.vowed s neg pos l).core = t.core := by
  unfold State.vowed
  split
  · split
    · rfl
    · exact State.modifyPlayer_core_eq _ _ _ fun _ => rfl
  · rfl

/-- 记下连锁上效果无效了的怪兽（`State.silence`）：不影响预算 -/
theorem State.silence_core (s : State) : s.silence.core = s.core := rfl

/-- 结算一环：离开连锁（至少 -1）；代价诱发的效果从这一环变成诱发了的效果（`Pend.weight` 不变） -/
theorem State.resolveLink_core (s : State) (neg : List Nat) (pos : Nat) (l : Link) :
    (s.resolveLink neg pos l).1.core + 1 + l.held ≤ s.core + l.weight := by
  unfold State.resolveLink Link.weight
  have h1 := State.linkBody_core s.missTiming neg pos l
  have h2 := State.missTiming_core s
  generalize hr : s.missTiming.linkBody neg pos l = q at h1 ⊢
  dsimp only
  generalize l.told (s.doerCard l)
    (q.1.linkLosses l ++ q.1.landed s.nextId l ++ q.1.linkSpills s l.who l.effect ++ q.1.sunk s) = hs
  have h3 := State.regrip_core (State.addPending (State.vowed (State.followed
    ((q.1.lured s.nextId l).notice (hs ++ q.1.fusedNews l hs)).forget s neg pos l) s neg pos l) l.after) false
  have h6 := State.followed_core ((q.1.lured s.nextId l).notice (hs ++ q.1.fusedNews l hs)).forget s neg pos l
  rw [State.addPending_core, State.vowed_core] at h3
  rw [State.forget_core] at h6
  have h4 := State.notice_core (q.1.lured s.nextId l) (hs ++ q.1.fusedNews l hs)
  have h5 := State.lured_core q.1 s.nextId l
  rw [State.silence_core, State.stopAttack_core]
  omega

theorem State.stopFire_ok (s : State) (side : Side) (atk : Bool) (m : Monster) :
    (s.stopFire side atk m).length ≤ 1 := by
  unfold State.stopFire
  split
  · rename_i x _
    exact x.fires_length _ _
  · split
    · simp
    · rw [List.length_map]; exact m.fires_length _ _

theorem State.stopOne_ok (s : State) (side : Side) (atk : Bool) (m : Monster) :
    (s.stopOne side atk m).length ≤ 1 :=
  Nat.le_trans (List.length_filter_le _ _) (s.stopFire_ok side atk m)

theorem State.stopFires_weight (s : State) (a d : Option Monster) : pendWeight (s.stopFires a d) ≤ 8 :=
  pendWeight_two _ _ _ _ _ (s.stopOne_ok .mine true) (s.stopOne_ok .opp false)

/-! ## 每一步 -/

theorem State.budget_def (s : State) : s.budget = s.core + chainWeight s.chain + s.windowBudget := rfl

/-- 没有打开的窗口时，预算就是 core 加上连锁 -/
theorem State.open_budget {s : State} (h : s.window = none) :
    s.budget = s.core + chainWeight s.chain := by
  simp [State.budget, State.windowBudget, h]

/-- 有诱发了的效果时，窗口不算预算 -/
theorem State.openTriggers_budget {s : State} (h : s.hasPending = true) (dmg : Bool)
    (hw : windowWeight s.window = 0) : (s.openTriggers dmg).budget = s.core + chainWeight s.chain := by
  simp only [State.hasPending, Bool.and_eq_true, Bool.not_eq_true'] at h
  have h0 : windowWeight (some (Event.trigger dmg)) = 0 := rfl
  simp only [State.budget, State.windowBudget, State.openTriggers, h.1, State.core, h0, hw]
  simp [State.battleBudget]

/-- 战斗结束：这次攻击留着的预算没有了 -/
theorem State.noBattle_core (s : State) : ({ s with battle := none } : State).core + s.battleBudget = s.core := by
  simp only [State.core, State.battleBudget]
  omega

theorem State.core_noBattle (s : State) : ({ s with battle := none } : State).core ≤ s.core := by
  have := s.noBattle_core
  omega

theorem chainWeight_nil : chainWeight [] = 0 := rfl

theorem State.noBattle_budget (s : State) (hw : s.window = none) (hch : s.chain = []) :
    ({ s with battle := none } : State).budget ≤ s.core := by
  have := State.core_noBattle s
  have : ({ s with battle := none } : State).budget = ({ s with battle := none } : State).core := by
    simp [State.budget, State.windowBudget, hw, hch, chainWeight]
  omega

/-- 伤害步骤结束时攻击的怪兽变成守备表示、记下进入过伤害步骤（`State.endDamageStep`）：势能不会变多 -/
theorem Monster.pot_endDamage (m : Monster) :
    ({ m with
        battled := true, pos := if m.spec.defAfterAttack && m.pos == .attack then .defense else m.pos } : Monster).pot ≤
      m.pot := by
  split
  · exact m.pos_pot .defense (by decide)
  · exact Nat.le_refl _

theorem State.endDamageStep_core' (s : State) (b : Attack) : (s.endDamageStep b).core + s.battleBudget ≤ s.core := by
  unfold State.endDamageStep
  have h1 := State.updateMonster_core_le s .mine b.attacker _ Monster.pot_endDamage
  have h2 := State.noBattle_core (s.updateMonster .mine b.attacker fun m =>
    { m with battled := true, pos := if m.spec.defAfterAttack && m.pos == .attack then .defense else m.pos })
  have h3 : (s.updateMonster .mine b.attacker fun m =>
    { m with
      battled := true
      pos := if m.spec.defAfterAttack && m.pos == .attack then .defense else m.pos }).battleBudget =
      s.battleBudget := rfl
  dsimp only at h1 h2 h3 ⊢
  omega

theorem State.endDamageStep_core (s : State) (b : Attack) : (s.endDamageStep b).core ≤ s.core := by
  have := s.endDamageStep_core' b
  omega

theorem State.endDamageStep_wc (s : State) (b : Attack) :
    (s.endDamageStep b).window = s.window ∧ (s.endDamageStep b).chain = s.chain ∧
      (s.endDamageStep b).pending = s.pending := ⟨rfl, rfl, rfl⟩

theorem State.endDamageStep_budget (s : State) (b : Attack) (hw : s.window = none) (hch : s.chain = []) :
    (s.endDamageStep b).budget ≤ s.core := by
  have h1 := State.endDamageStep_core s b
  obtain ⟨h2, h3, -⟩ := State.endDamageStep_wc s b
  simp only [State.budget, State.windowBudget, h2, h3, hw, hch, chainWeight_nil]
  omega

/-- 打开伤害计算前的窗口（2）：这次攻击留着的至少从 22 变成 20 -/
theorem State.toDamageCalc_budget (s : State) (b : Attack) (hb : s.battle = some b) (hstep : 22 ≤ b.step.weight)
    (hch : s.chain = []) : (s.toDamageCalc b).budget ≤ s.core := by
  have hwb := State.windowBudget_le (s.toDamageCalc b)
  have h0 : windowWeight (some Event.damageCalc) = 0 := rfl
  have h20 : AttackStep.damageCalc.weight = 20 := rfl
  simp only [State.toDamageCalc, State.budget, State.core, State.battleBudget, hb, hch, chainWeight_nil, h20]
    at hwb ⊢
  omega

/-- 用掉 `n` 次「会让局面变大的效果」：每次 -90 -/
theorem Player.spend_weight (p : Player) {n : Nat} (h : n ≤ p.effectsLeft) :
    (p.spend n).weight + 90 * n = p.weight := by
  simp only [Player.spend, Player.weight]
  omega

theorem State.spend_core (s : State) (side : Side) {n : Nat} (h : n ≤ (s.player side).effectsLeft) :
    (s.modifyPlayer side (·.spend n)).core + 90 * n = s.core := by
  have := Player.spend_weight _ h
  cases side <;> simp only [State.core, State.modifyPlayer, State.player, State.battleBudget] at this ⊢ <;> omega

theorem State.openWindow_budget (s : State) (ev : Event) (hev : windowWeight (some ev) = 0 := by rfl) :
    (s.openWindow ev).budget ≤ s.core + chainWeight s.chain + 2 := by
  have := State.windowBudget_le (s.openWindow ev)
  have hc : (s.openWindow ev).core ≤ s.core := by
    simp only [State.core, State.openWindow, State.battleBudget, hev]
    omega
  have h : (s.openWindow ev).budget = (s.openWindow ev).core + chainWeight s.chain + (s.openWindow ev).windowBudget :=
    rfl
  omega

/-- 打开伤害步骤里、伤害计算之前的窗口（`State.openStep`，2）：用 1 次 `Player.effectsLeft` 付 -/
theorem State.openStep_budget (s : State) (b : Attack) (hb : s.battle = some b) (hstep : 22 ≤ b.step.weight)
    (hch : s.chain = []) (he : s.me.effectsLeft ≠ 0) : (s.openStep b).budget ≤ s.core := by
  have key : ∀ u : State, u.chain = [] → u.battleBudget = b.step.weight → u.core + 90 * 1 = s.core →
      (({ u with battle := some { b with step := .opened } } : State).openWindow .damageStep).budget ≤ s.core := by
    intro u h1 h2 h3
    have h4 := State.openWindow_budget ({ u with battle := some { b with step := .opened } } : State) .damageStep
    have h5 := State.setBattle_core u { b with step := .opened }
    have h6 : AttackStep.opened.weight = 22 := rfl
    have h7 : chainWeight ({ u with battle := some { b with step := .opened } } : State).chain = 0 := by
      rw [show ({ u with battle := some { b with step := .opened } } : State).chain = [] from h1, chainWeight_nil]
    rw [h7] at h4
    rw [h2, h6] at h5
    omega
  exact key _ hch (by simp only [State.battleBudget, State.modifyPlayer, hb])
    (State.spend_core s .mine (n := 1) (Nat.one_le_iff_ne_zero.2 he))

/-- 伤害步骤开始时的效果处理完了（`State.enterCalc`）：打开伤害计算之前或者伤害计算时的窗口，预算不会增加 -/
theorem State.enterCalc_budget (s : State) (b : Attack) (hb : s.battle = some b) (hstep : 22 ≤ b.step.weight)
    (hch : s.chain = []) : (s.enterCalc b).budget ≤ s.core := by
  unfold State.enterCalc
  split
  · rename_i h
    simp only [State.stepReady, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact s.openStep_budget b hb hstep hch h.1
  · exact s.toDamageCalc_budget b hb hstep hch

/-- 有诱发了的效果时窗口不算预算（决斗结束了也一样） -/
theorem State.openTriggers_budget_of (s : State) (h : s.pending.isEmpty = false) (dmg : Bool)
    (hw : windowWeight s.window = 0) : (s.openTriggers dmg).budget = s.core + chainWeight s.chain := by
  have h0 : windowWeight (some (Event.trigger dmg)) = 0 := rfl
  simp only [State.budget, State.windowBudget, State.openTriggers, h, State.core, h0, hw]
  simp [State.battleBudget]

theorem State.addPending_ne_nil {t : State} {ps : List Pend} (h : ps.isEmpty = false) :
    (t.addPending ps).pending.isEmpty = false := by
  have hl : (segoc (t.pending ++ ps)).length ≠ 0 := by
    rw [segoc_length, List.length_append]
    cases ps with
    | nil => simp at h
    | cons _ _ => simp
  simp only [State.addPending]
  cases h : segoc (t.pending ++ ps) with
  | nil => rw [h] at hl; simp at hl
  | cons _ _ => rfl

/-- 伤害步骤开始时（`State.battleStart`）：诱发的效果最多 8，用的是这次攻击留着的（从 30 变成 22）；
诱发了效果时打开的窗口不算预算。没有诱发的话进入伤害计算之前（`State.enterCalc`） -/
theorem State.battleStart_budget (s : State) (b : Attack) (hb : s.battle = some b) (hstep : b.step = .declared)
    (hw : s.window = none) (hch : s.chain = []) : (s.battleStart b).budget ≤ s.core := by
  unfold State.battleStart
  dsimp only
  split
  · exact s.enterCalc_budget b hb (by rw [hstep]; decide) hch
  · rename_i h
    have hp := State.addPending_ne_nil (t := { s with battle := some { b with step := .started } })
      (Bool.not_eq_true _ ▸ h)
    rw [State.openTriggers_budget_of _ hp true (by simp only [State.addPending, hw]; rfl), State.addPending_core]
    have hc := State.setBattle_core s { b with step := .started }
    have hf := s.clashFires_weight b .start
    have hs : s.battleBudget = 30 := by simp [State.battleBudget, hb, hstep, AttackStep.weight]
    have hch' : (({ s with battle := some { b with step := .started } } : State).addPending
      (s.clashFires b .start)).chain = [] := hch
    simp only [hs, AttackStep.weight] at hc
    rw [hch', chainWeight_nil]
    omega

/-! ### 伤害步骤结束时（`State.concludes`）、战斗破坏之后的窗口（`State.afterBattle`） -/

theorem State.addPending_nil {s : State} {ps : List Pend} (h : (s.addPending ps).pending = []) :
    s.pending = [] ∧ ps = [] := by
  have hl := congrArg List.length h
  simp only [State.addPending, segoc_length, List.length_append, List.length_nil] at hl
  exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩

/-- 「只再 1 次可以继续攻击」（`State.rerun`）只记下 `State.encore` -/
theorem State.rerun_core (s : State) (a d : Option Monster) : (s.rerun a d).core = s.core := by
  unfold State.rerun
  split <;> rfl

theorem State.wc_rerun (s : State) (a d : Option Monster) : (s.rerun a d).SameWC s := by
  unfold State.rerun
  split <;> exact State.SameWC.refl _

/-- 伤害步骤结束（`State.concludes`）：「伤害步骤结束时」的效果最多 8；没有诱发了的效果的话预算少了这次攻击留着的 -/
theorem State.concludes_core (t : State) (b : Attack) (a d : Option Monster) :
    (t.concludes b a d).core + t.battleBudget ≤ t.core + 8 ∧
      ((t.concludes b a d).pending = [] → (t.concludes b a d).core + t.battleBudget ≤ t.core) := by
  have h1 : ((t.mourn.endDamageStep b).rerun a d).core + t.battleBudget ≤ t.core := by
    rw [State.rerun_core]
    have h := t.mourn.endDamageStep_core' b
    have h2 := t.mourn_core
    have h3 : t.mourn.battleBudget = t.battleBudget := by
      unfold State.battleBudget
      rw [(State.wc_mourn (State.SameWC.refl t)).2.2]
    omega
  unfold State.concludes
  dsimp only
  split
  · exact ⟨by omega, fun _ => h1⟩
  · rename_i h
    refine ⟨?_, fun hp => absurd (State.addPending_nil hp).2 (by simpa using h)⟩
    have key : ∀ e : State, e.core ≤ ((t.mourn.endDamageStep b).rerun a d).core →
        (e.addPending (e.stopFires a d)).core + t.battleBudget ≤ t.core + 8 := by
      intro e he
      have := e.stopFires_weight a d
      rw [State.addPending_core]
      omega
    have hc := State.setBattle_core ((t.mourn.endDamageStep b).rerun a d) { b with step := .ended }
    exact key _ (by simp only [AttackStep.weight] at hc; omega)

theorem State.concludes_wc (t : State) (b : Attack) (a d : Option Monster) :
    (t.concludes b a d).window = t.window ∧ (t.concludes b a d).chain = t.chain := by
  have h := State.wc_mourn (State.SameWC.refl t)
  have h2 := State.wc_rerun (t.mourn.endDamageStep b) a d
  unfold State.concludes
  dsimp only
  split <;> exact ⟨h2.1.trans h.1, h2.2.1.trans h.2.1⟩

/-- 有诱发了的效果时打开的窗口不算预算（处理完它们之后窗口才重新开始） -/
theorem State.openWindow_pending (s : State) (ev : Event) (h : s.pending ≠ [])
    (hev : windowWeight (some ev) = 0 := by rfl) : (s.openWindow ev).budget ≤ s.core + chainWeight s.chain := by
  have hc : (s.openWindow ev).core ≤ s.core := by
    simp only [State.core, State.openWindow, State.battleBudget, hev]
    omega
  have hw : (s.openWindow ev).windowBudget = 0 := by
    simp [State.windowBudget, State.openWindow, h]
  have h' : (s.openWindow ev).budget = (s.openWindow ev).core + chainWeight s.chain + (s.openWindow ev).windowBudget :=
    rfl
  omega

/-- 战斗破坏之后的窗口（`State.afterBattle`）：没有诱发了的效果的话最多 2，有的话窗口不算预算 -/
theorem State.afterBattle_budget (t : State) (lost : List Lost) (hw : t.window = none) (hch : t.chain = []) :
    (t.pending = [] → (t.afterBattle lost).budget ≤ t.core + 2) ∧
      (t.pending ≠ [] → (t.afterBattle lost).budget ≤ t.core) := by
  have h0 : ∀ u : State, u = (if t.hasPending then t.openTriggers true else t.lull) → u.budget ≤ t.core := by
    intro u hu
    subst hu
    split
    · rename_i hp
      rw [State.openTriggers_budget hp _ (by rw [hw]; rfl), hch, chainWeight_nil]
      omega
    · refine Nat.le_trans (State.lull_budget _) ?_
      rw [State.open_budget hw, hch, chainWeight_nil]
      omega
  unfold State.afterBattle
  split
  · refine ⟨fun _ => ?_, fun hp => ?_⟩
    · have := State.openWindow_budget t (.battleDestroyed lost)
      rw [hch, chainWeight_nil] at this
      omega
    · have := State.openWindow_pending t (.battleDestroyed lost) hp
      rw [hch, chainWeight_nil] at this
      omega
  · have := h0 _ rfl
    exact ⟨fun _ => by omega, fun _ => this⟩

/-- 伤害计算、战斗破坏之后（`t`）的伤害步骤结束和战斗破坏之后的窗口：最多用掉 8 -/
theorem State.concludes_budget (t : State) (b : Attack) (a d : Option Monster) (lost : List Lost)
    (hw : t.window = none) (hch : t.chain = []) :
    ((t.concludes b a d).afterBattle lost).budget + t.battleBudget ≤ t.core + 8 := by
  obtain ⟨h1, h2⟩ := t.concludes_core b a d
  obtain ⟨h3, h4⟩ := t.concludes_wc b a d
  obtain ⟨h5, h6⟩ := State.afterBattle_budget (t.concludes b a d) lost (h3.trans hw) (h4.trans hch)
  by_cases hp : (t.concludes b a d).pending = []
  · have := h2 hp
    have := h5 hp
    omega
  · have := h6 hp
    omega

/-- 伤害计算之后没有效果诱发的时候（`State.finishCalc`）：预算不会增加 -/
theorem State.finishCalc_budget (s0 : State) (b : Attack) (hw0 : s0.window = none) (hch0 : s0.chain = [])
    (hb : s0.battle = some b) (hstep : b.step = .damageCalc) : (s0.finishCalc b).budget ≤ s0.core := by
  have hc := State.damageCalc_core s0 b
  have hf := State.damageCalc_wc s0 b
  have h20 : (s0.damageCalc b).battleBudget = 20 := by
    simp [State.battleBudget, hf.2.2, hb, hstep, AttackStep.weight]
  have := State.concludes_budget (s0.damageCalc b) b (s0.me.monster? b.attacker)
    (b.target.bind s0.opp.monster?) (s0.battleLost b) (hf.1.trans hw0) (hf.2.1.trans hch0)
  unfold State.finishCalc
  omega

/-- 重新选择攻击对象（`State.replay`）：窗口（3 + 2）用 1 次 `Player.effectsLeft` 付 -/
theorem State.replay_budget (s : State) (hch : s.chain = []) (he : s.me.effectsLeft ≠ 0) :
    s.replay.budget ≤ s.core := by
  have h1 := State.spend_core s .mine (n := 1) (Nat.one_le_iff_ne_zero.2 he)
  have h2 : s.replay.core ≤ (s.modifyPlayer .mine (·.spend 1)).core + 3 := by
    have h3 : windowWeight (some Event.replay) = 3 := rfl
    simp only [State.core, State.replay, State.battleBudget, h3]
    omega
  have h4 := State.windowBudget_le s.replay
  have h5 : s.replay.budget = s.replay.core + chainWeight s.chain + s.replay.windowBudget := rfl
  rw [hch, chainWeight_nil] at h5
  omega

/-- 伤害计算后有效果诱发了：先处理它们，这时的窗口不算预算 -/
theorem State.openCalc_budget {s u : State} (hw : s.window = none) (hch : s.chain = [])
    (hu : u.window = s.window ∧ u.chain = s.chain) (hc : u.core ≤ s.core) (hp : u.pending.isEmpty = false) :
    (u.openTriggers true).budget ≤ s.core := by
  rw [State.openTriggers_budget_of _ hp true (by rw [hu.1, hw]; rfl), hu.2.trans hch, chainWeight_nil]
  exact hc

/-- 效果改变了攻击对象之后的窗口（`State.realign`）：用 1 次 `Player.effectsLeft` 付 -/
theorem State.realign_budget (s : State) (b : Attack) (hb : s.battle = some b) (hch : s.chain = [])
    (he : s.me.effectsLeft ≠ 0) : (s.realign b).budget ≤ s.core := by
  have h1 := State.spend_core s .mine (n := 1) (Nat.one_le_iff_ne_zero.2 he)
  have h2 := State.openWindow_budget
    ({ s.modifyPlayer .mine (·.spend 1) with battle := some { b with moved := false } } : State) (.replayed b.turns)
  have h3 : ({ s.modifyPlayer .mine (·.spend 1) with battle := some { b with moved := false } } : State).core =
      (s.modifyPlayer .mine (·.spend 1)).core := by
    have h : (s.modifyPlayer .mine (·.spend 1)).battle = some b := hb
    simp only [State.core, State.battleBudget, h]
  have h4 : ({ s.modifyPlayer .mine (·.spend 1) with battle := some { b with moved := false } } : State).chain = [] :=
    hch
  rw [h4, chainWeight_nil, h3] at h2
  unfold State.realign
  omega

/-- 连锁结算完、窗口关上之后：继续攻击或者处理诱发的效果，预算不会增加 -/
theorem State.afterChain_budget (s0 : State) (hw0 : s0.window = none) (hch0 : s0.chain = []) :
    s0.afterChain.budget ≤ s0.core := by
  unfold State.afterChain
  split
  · rename_i hp
    rw [State.openTriggers_budget hp _ (by rw [hw0]; rfl), hch0, chainWeight_nil]
    omega
  · split
    · refine Nat.le_trans (State.lull_budget _) ?_
      rw [State.open_budget hw0, hch0, chainWeight_nil]
      omega
    · rename_i b hb
      split
      · exact State.noBattle_budget s0 hw0 hch0
      · split
        · rename_i hstep
          split
          · split
            · rename_i hr
              simp only [State.canReplay, Bool.and_eq_true, bne_iff_ne, ne_eq] at hr
              exact State.replay_budget s0 hch0 hr.1.2
            · refine Nat.le_trans (State.lull_budget _) ?_
              exact State.noBattle_budget s0 hw0 hch0
          · split
            · split
              · rename_i hm
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hm
                exact State.realign_budget s0 b hb hch0 hm.2
              · exact State.battleStart_budget s0 b hb hstep hw0 hch0
            · refine Nat.le_trans (State.lull_budget _) ?_
              exact State.noBattle_budget s0 hw0 hch0
        · rename_i hstep
          split
          · exact State.enterCalc_budget s0 b hb (by rw [hstep]; decide) hch0
          · refine Nat.le_trans (State.lull_budget _) ?_
            exact State.endDamageStep_budget s0 b hw0 hch0
        · rename_i hstep
          split
          · exact State.toDamageCalc_budget s0 b hb (by rw [hstep]; decide) hch0
          · refine Nat.le_trans (State.lull_budget _) ?_
            exact State.endDamageStep_budget s0 b hw0 hch0
        · rename_i hstep
          dsimp only
          split
          · -- 伤害计算后有效果诱发了
            rename_i hp
            simp only [State.hasPending, Bool.and_eq_true, Bool.not_eq_true'] at hp
            exact State.openCalc_budget hw0 hch0 (s0.calcNow_wc b) (s0.calcNow_core b hb hstep) hp.1
          · have hh := s0.hush_spec b
            rw [← hh.1]
            exact State.finishCalc_budget _ b (hh.2.1.trans hw0) (hh.2.2.1.trans hch0) (hh.2.2.2.trans hb) hstep
        · rename_i hstep
          have hc := Nat.le_trans (State.battleBreak_core s0.fall b) (Nat.le_of_eq s0.fall_core)
          have hf : (s0.fall.battleBreak b).SameWC s0 := State.battleBreak_wc s0.fall b
          have h8 : (s0.fall.battleBreak b).battleBudget = 8 := by
            simp [State.battleBudget, hf.2.2, hb, hstep, AttackStep.weight]
          have := State.concludes_budget (s0.fall.battleBreak b) b (s0.me.monster? b.attacker)
            ((b.target.bind s0.opp.monster?).map b.before) (s0.breakLost b) (hf.1.trans hw0) (hf.2.1.trans hch0)
          omega
        · refine Nat.le_trans (State.lull_budget _) ?_
          exact State.noBattle_budget s0 hw0 hch0

/-- 通常召唤成功（`State.summonSuccess`）：和打开召唤成功的响应窗口一样，鹰眼的「陷阱卡不能发动」不影响预算 -/
theorem State.summonSuccess_budget (s : State) (id : Nat) :
    (s.summonSuccess id).budget = (s.openWindow (.summoned id false)).budget := rfl

/-- 召唤之际的窗口关上之后（`t` 是关上之后的局面）：召唤成功的话，留着的诱发效果加入 `pending`，
打开召唤成功的响应窗口（用留着的 2）；都被无效的话，只有 `later` 加入 `pending`，之后和连锁结算完一样 -/
theorem State.finishSummon_budget (t : State) (hw : t.window = none) (hch : t.chain = []) (ids : List Nat)
    (kind : SumKind) (later fires : List Pend) :
    (t.finishSummon ids kind later fires).budget ≤ t.core + (2 + pendWeight later + pendWeight fires) := by
  have hA : ∀ s : State, s.core = t.core → s.window = none → s.chain = [] →
      (s.addPending (later.filter (·.sum.isNone))).afterChain.budget ≤
        t.core + (2 + pendWeight later + pendWeight fires) := by
    intro s hc hw hch
    have := State.afterChain_budget (s.addPending (later.filter (·.sum.isNone))) hw hch
    have hl := pendWeight_filter_le later (·.sum.isNone)
    rw [State.addPending_core] at this
    omega
  have hB : ∀ (s : State) (ps : List Pend) (ev : Event), s.core = t.core → s.chain = [] →
      windowWeight (some ev) = 0 → pendWeight ps ≤ pendWeight later + pendWeight fires →
      ((s.addPending ps).openWindow ev).budget ≤ t.core + (2 + pendWeight later + pendWeight fires) := by
    intro s ps ev hc hch hev hps
    have := State.openWindow_budget (s.addPending ps) ev hev
    rw [State.addPending_core] at this
    have h2 : (s.addPending ps).chain = [] := hch
    rw [h2, chainWeight_nil] at this
    omega
  cases kind with
  | normal | again =>
    simp only [State.finishSummon]
    split
    · exact hA t rfl hw hch
    · rw [State.summonSuccess_budget]
      exact hB _ _ _ (State.modifyPlayer_core_eq _ _ _ (fun _ => rfl)) hch rfl (by rw [pendWeight_append]; omega)
  | flip =>
    simp only [State.finishSummon]
    split
    · exact hA t rfl hw hch
    · exact hB _ _ _ (State.modifyPlayer_core_eq _ _ _ (fun _ => rfl)) hch rfl (by rw [pendWeight_append]; omega)
  | special sps =>
    simp only [State.finishSummon]
    split
    · exact hA _ rfl hw hch
    · exact hB _ _ _ (State.modifyPlayer_core_eq _ _ _ (fun _ => rfl)) hch rfl (by rw [pendWeight_append]; omega)

/-- 连锁停下来等着选卡：窗口不算预算 -/
theorem State.paused_budget (s : State) (ls : List Link) (neg : List Nat) :
    ({ s with chain := ls, resolving := some neg } : State).budget = s.core + chainWeight ls := by
  have : ({ s with chain := ls, resolving := some neg } : State).windowBudget = 0 := by
    unfold State.windowBudget
    split <;> simp
  rw [State.budget_def, this]
  rfl

/-- 连锁结算完关上窗口：窗口的预算（召唤之际的窗口留着的）放出来 -/
theorem State.clearChain_core (s : State) :
    ({ s with chain := [], window := none, priority := .mine, passes := 0, resolving := none, graveOut := [],
              banOut := [], leaving := [], noTrapChain := false, silent := [] } :
      State).core + windowWeight s.window = s.core := by
  have h0 : windowWeight none = 0 := rfl
  simp only [State.core, State.battleBudget, h0]
  omega

/-- 窗口里的连锁结算完之后（`State.afterWindow`）：不超过 core -/
theorem State.afterWindow_budget (s : State) (w : Option Event) (hw : s.window = none) (hch : s.chain = []) :
    (s.afterWindow w).budget ≤ s.core := by
  unfold State.afterWindow
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    rw [State.openTriggers_budget h.2 _ (by rw [hw]; rfl), hch, chainWeight_nil]
    exact Nat.le_refl _
  · exact State.afterChain_budget s hw hch

/-- `Tie.fit` 不改变选的是哪种卡 -/
theorem Tie.fit_sort (k : Tie) (b : Card) (n : Nat) (f : CardFilter) : (k.fit b n f).sort = f.sort := by
  unfold Tie.fit
  split <;> rfl

/-- 换掉选卡的条件（还是同一种卡），效果的「重量」不变 -/
theorem Effect.fit_growth (e : Effect) {g : CardFilter → CardFilter} (hg : ∀ f, (g f).sort = f.sort) :
    (e.fit g).growth = e.growth := by
  cases e with
  | more m => cases m <;> rfl
  | search f lock fromGrave => cases fromGrave <;> simp only [Effect.fit, Effect.growth, hg, Effect.safe]
  | _ => rfl

/-- 后半句选的卡的条件（`Kin.fit`）不改变选的是哪种卡 -/
theorem Kin.fit_sort (k : Kin) (t s : State) (l : Link) (f : CardFilter) : (k.fit t s l f).sort = f.sort := by
  cases k with
  | tie k =>
    simp only [Kin.fit, State.tieTo]
    split
    · exact Tie.fit_sort ..
    · rfl
  | _ => simp only [Kin.fit] <;> split <;> rfl

theorem Effect.landing_growth (e : Effect) (id : Nat) : (e.landing id).growth = e.growth := by
  unfold Effect.landing
  split
  · simp only [Effect.growth, More.extra]
    split <;> rfl
  · rfl

theorem Effect.sparing_growth (e : Effect) (mon : Option Nat) : (e.sparing mon).growth = e.growth := by
  unfold Effect.sparing
  split
  · cases ‹Touch› <;> rfl
  · rfl

/-- 停下来再选卡的一环（`State.sequel`）的预算是 1 加上那个效果的（`Link.held`） -/
theorem State.sequel_weight {t s : State} {neg : List Nat} {pos : Nat} {l k : Link}
    (h : t.sequel s neg pos l = some k) : k.weight = l.held := by
  unfold State.sequel at h
  split at h
  · rename_i f hf
    split at h
    · rename_i e may kin hn
      dsimp only at h
      split at h
      · contradiction
      · simp only [Option.some.injEq] at h
        subst h
        simp only [Link.weight, Link.trailer, Link.growth, Link.leaveRes, Link.riseRes, Link.tail, Link.held, hf,
          Follow.tailOf, Follow.heldOf, Follow.held, hn, Option.map_none, Option.map_some, Option.getD_none,
          Option.getD_some, pendWeight_nil, Nat.mul_zero, Nat.add_zero, Effect.sparing_growth, Effect.landing_growth,
          Effect.fit_growth _ (fun g => Kin.fit_sort kin t s l g)]
    · contradiction
  · contradiction

/-- 结算连锁：每一环至少让预算减少 1；中途停下来等着选卡时，窗口不算预算；
结算完之后继续攻击或者处理诱发的效果 -/
theorem State.resolveFrom_budget (ls : List Link) :
    ∀ (s : State) (neg : List Nat), (s.resolveFrom neg ls).budget ≤ s.core + chainWeight ls := by
  induction ls with
  | nil =>
    intro s neg
    have hc := State.clearChain_core s
    simp only [State.resolveFrom, chainWeight_nil]
    split
    · rename_i ids kind later fires hw
      have h2 : windowWeight (some (Event.summoning ids kind later fires)) = 2 + pendWeight later + pendWeight fires :=
        rfl
      rw [hw, h2] at hc
      exact Nat.le_trans (State.finishSummon_budget _ rfl rfl ids kind later fires) (by omega)
    · exact Nat.le_trans (State.afterWindow_budget _ _ rfl rfl) (by omega)
  | cons l ls ih =>
    intro s neg
    simp only [State.resolveFrom]
    split
    · exact Nat.le_of_eq (State.paused_budget s _ neg)
    · have h1 := State.resolveLink_core { s with chain := l :: ls } neg ls.length l
      have h2 := ih ({ s with chain := l :: ls }.resolveLink neg ls.length l).1
        ({ s with chain := l :: ls }.resolveLink neg ls.length l).2
      have h0 : ({ s with chain := l :: ls } : State).core = s.core := rfl
      split
      · rename_i k hk
        rw [State.paused_budget]
        have h3 := State.sequel_weight hk
        simp only [chainWeight, List.map_cons, List.sum_cons]
        omega
      · simp only [chainWeight, List.map_cons, List.sum_cons] at h2 ⊢
        omega

/-- 关闭窗口：结算连锁，之后继续攻击或者处理诱发的效果 -/
theorem State.closeWindow_budget (s : State) :
    s.closeWindow.budget ≤ s.core + chainWeight s.chain := by
  have := State.resolveFrom_budget s.chain s.markCombo []
  rw [State.markCombo_core] at this
  exact this

/-- 双方各选 1 只怪兽交换控制权（`Effect.trade`）、双方各自从手卡选卡（`Effect.deal`）的第一步选完，这一环换成「安全」的
第二步（`Effect.cede`、`Effect.dealt`）：至少少 81 -/
theorem Link.next_weight {l k : Link} (h : l.next = some k) : k.weight + 81 ≤ l.weight := by
  unfold Link.next at h
  split at h
  · rename_i f loose stuck a ht he _
    simp only [Option.some.injEq] at h
    subst h
    have h1 : l.growth = 82 := by simp [Link.growth, ht, he, Effect.growth, Effect.safe]
    have h2 : ({ l with effect := .cede (some a) loose stuck, ref := none } : Link).growth = 0 := by
      simp [Link.growth, ht, Effect.growth, Effect.safe]
    have h3 : ({ l with effect := .cede (some a) loose stuck, ref := none } : Link).leaveRes = l.leaveRes := rfl
    have h4 : ({ l with effect := .cede (some a) loose stuck, ref := none } : Link).riseRes = l.riseRes := rfl
    have h5 : ({ l with effect := .cede (some a) loose stuck, ref := none } : Link).tail = l.tail := rfl
    simp only [Link.weight, h1, h2, h3, h4, h5]
    omega
  · rename_i d hs ht he _
    simp only [Option.some.injEq] at h
    subst h
    have h1 : l.growth = 82 := by simp [Link.growth, ht, he, Effect.growth, Effect.safe]
    have h2 : ({ l with effect := .dealt d hs, ref := none } : Link).growth = 0 := by
      simp [Link.growth, ht, Effect.growth, Effect.safe]
    have h3 : ({ l with effect := .dealt d hs, ref := none } : Link).leaveRes = l.leaveRes := rfl
    have h4 : ({ l with effect := .dealt d hs, ref := none } : Link).riseRes = l.riseRes := rfl
    have h5 : ({ l with effect := .dealt d hs, ref := none } : Link).tail = l.tail := rfl
    simp only [Link.weight, h1, h2, h3, h4, h5]
    omega
  · contradiction

/-- 选好的一环 `l` 结算（至少 -1），或者换成下一步（-82） -/
theorem State.goOn_budget {s : State} {neg neg' : List Nat} (hr : s.resolving = some neg') (l : Link)
    (ls : List Link) : (s.goOn neg l ls).budget < s.core + chainWeight (l :: ls) := by
  unfold State.goOn
  split
  · rename_i k hk
    have h1 := State.paused_budget s (k :: ls) neg'
    rw [← hr] at h1
    have h2 := Link.next_weight hk
    rw [show ({ s with chain := k :: ls } : State).budget = s.core + chainWeight (k :: ls) from h1]
    simp only [chainWeight, List.map_cons, List.sum_cons] at h2 ⊢
    omega
  · have h1 := State.resolveLink_core s neg ls.length l
    have h2 := State.resolveFrom_budget ls (s.resolveLink neg ls.length l).1 (s.resolveLink neg ls.length l).2
    dsimp only
    split
    · rename_i k hk
      split at hk
      · rename_i hv
        rw [State.paused_budget]
        have h3 := State.sequel_weight hk
        simp only [chainWeight, List.map_cons, List.sum_cons]
        omega
      · contradiction
    · simp only [chainWeight, List.map_cons, List.sum_cons] at h2 ⊢
      omega

/-- 「选一种处理」的一种的效果最多让预算增加 86，而且只有从墓地选的才会（`Way.gains`） -/
theorem Way.growth_le (w : Way) : w.trig.toEffect.growth ≤ 86 * w.gains.toNat := by
  obtain ⟨x, f, ifs, piles⟩ := w
  cases x with
  | add g =>
    cases g with
    | false => simp [Way.trig, TrigEffect.toEffect, Effect.growth, Effect.safe]
    | true =>
      simp only [Way.trig, TrigEffect.toEffect, Effect.growth, Way.gains, Bool.toNat_true]
      split <;> omega
  | send => simp [Way.trig, TrigEffect.toEffect, Effect.growth, Effect.safe]
  | top => simp [Way.trig, TrigEffect.toEffect, Effect.growth, More.extra]
  | call src pos =>
    simp only [Way.trig, TrigEffect.toEffect, Effect.growth, Effect.safe, Way.gains, Bool.not_not]
    omega

/-- 选的那一种处理最多让预算增加的不比「选一种处理」的效果多 -/
theorem Way.growth_mem {ws : List Way} {t : Option Target} {w : Way} (h : Target.way t ws = some w) :
    w.trig.toEffect.growth ≤ (Effect.more (.either ws)).growth := by
  have hm : w ∈ ws := by
    unfold Target.way at h
    split at h
    · exact List.mem_of_getElem? h
    · contradiction
  refine Nat.le_trans w.growth_le ?_
  cases hg : w.gains with
  | false => simp
  | true =>
    have : ws.any Way.gains = true := List.any_eq_true.2 ⟨w, hm, hg⟩
    simp [Effect.growth, More.extra, this]

/-- 选好的一环（`Link.steer`）不比原来重 -/
theorem Link.steer_weight (l : Link) (t : Option Target) (r : Ref) : (l.steer t r).weight ≤ l.weight := by
  unfold Link.steer
  split
  · rename_i ws ht he
    split
    · rename_i w hw
      have h1 := Way.growth_mem hw
      simp only [Link.weight, Link.growth, ht, he, Link.leaveRes, Link.riseRes, Link.tail, Way.effect]
      omega
    · exact Nat.le_refl _
  · rename_i ws ht
    split
    · rename_i w hw
      have h1 := Way.growth_mem hw
      simp only [Link.weight, Link.growth, ht, Link.leaveRes, Link.riseRes, Link.tail, TrigEffect.toEffect]
      simp only [TrigEffect.toEffect] at h1
      omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- 选卡：选好的一环结算（至少 -1），然后接着结算连锁；还要接着选的话那一环变轻（`Link.next_weight`） -/
theorem State.chooseStep_budget {s x : State} {neg neg' : List Nat} {t : Option Target}
    (hr : s.resolving = some neg') (h : s.chooseStep neg t = some x) : x.budget < s.budget := by
  have hs : s.budget = s.core + chainWeight s.chain := by
    have : s.windowBudget = 0 := by
      unfold State.windowBudget
      split <;> simp [hr]
    rw [State.budget_def, this]
    omega
  unfold State.chooseStep at h
  split at h
  · rename_i l ls hch
    split at h
    · -- 选了不做（`Link.may`）
      simp only [Option.some.injEq] at h
      subst h
      have h1 := State.resolveFrom_budget ls s neg
      rw [hs, hch]
      have h2 : 1 ≤ l.weight := by unfold Link.weight; omega
      simp only [chainWeight, List.map_cons, List.sum_cons] at h1 ⊢
      omega
    split at h
    · rename_i l' hl
      simp only [Option.some.injEq] at h
      subst h
      have hw : l'.weight ≤ l.weight := by
        unfold State.chooseFor at hl
        split at hl
        · simp only [Option.some.injEq] at hl
          subst hl
          exact Link.steer_weight _ _ _
        · split at hl
          · simp only [Option.some.injEq] at hl
            subst hl
            exact Nat.le_refl _
          · contradiction
      have h1 := State.goOn_budget (neg := neg) hr l' ls
      rw [hs, hch]
      simp only [chainWeight, List.map_cons, List.sum_cons] at h1 ⊢
      omega
    · contradiction
  · contradiction

/-! ## 放弃和发动 -/

theorem State.pass_budget {s x : State} (hr : s.resolving = none) (hp : s.pending = []) (h : s.pass = some x) :
    x.budget < s.budget := by
  unfold State.pass at h
  split at h
  · contradiction
  · -- 不重新选择攻击对象
    rename_i hw
    split at h
    · contradiction
    · simp only [Option.some.injEq] at h
      subst h
      have h1 := State.closeWindow_budget ({ s with battle := none } : State)
      have h2 := State.core_noBattle s
      have h3 : s.budget = s.core + chainWeight s.chain + (if s.passes == 0 then 2 else 1) := by
        simp only [State.budget, State.windowBudget, hw, hp, hr, List.isEmpty_nil, Option.isNone_none, Bool.and_self,
          ↓reduceIte]
      have h4 : ({ s with battle := none } : State).chain = s.chain := rfl
      rw [h4] at h1
      show ({ s with battle := none } : State).closeWindow.budget < _
      split at h3 <;> omega
  · rename_i ev _ hw
    split at h
    · rename_i hp0
      simp only [Option.some.injEq] at h
      subst h
      simp only [State.budget, State.windowBudget, hw, hp0, hp, hr, List.isEmpty_nil, Option.isNone_none,
        Bool.and_self, ↓reduceIte, State.core, State.battleBudget]
      simp
    · rename_i hp0
      simp only [Option.some.injEq] at h
      subst h
      have := State.closeWindow_budget s
      have h2 : s.budget = s.core + chainWeight s.chain + 1 := by
        simp only [State.budget, State.windowBudget, hw, hp0, hp, hr, List.isEmpty_nil, Option.isNone_none,
          Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      omega

theorem faceDowns_wear (l : List SetCard) (b : Base) :
    faceDowns (l.map fun c => if c.id == b.id then { c with spent := b.spent ++ c.spent } else c) = faceDowns l := by
  unfold faceDowns
  rw [List.countP_map]
  congr 1
  funext c
  simp only [Function.comp]
  split <;> rfl

theorem leaveUps_wear (l : List SetCard) (b : Base) :
    leaveUps (l.map fun c => if c.id == b.id then { c with spent := b.spent ++ c.spent } else c) = leaveUps l := by
  unfold leaveUps
  rw [List.countP_map]
  congr 1
  funext c
  simp only [Function.comp]
  split <;> rfl

/-- 场上的魔法陷阱卡记下用过了（`Player.wear`）不改变预算 -/
theorem Player.wear_weight (p : Player) (b : Option Base) : (p.wear b).weight = p.weight := by
  cases b with
  | none => rfl
  | some b => simp only [Player.wear, Player.weight, faceDowns_wear, leaveUps_wear]

theorem Player.wear_effectsLeft (p : Player) (b : Option Base) : (p.wear b).effectsLeft = p.effectsLeft := by
  cases b <;> rfl

theorem State.spend_monsters (s : State) (side : Side) (n : Nat) :
    ((s.modifyPlayer side (·.spend n)).player side).monsters = (s.player side).monsters := by
  cases side <;> rfl

/-- 编号在范围里的一个元素被去掉了：至少少一个 -/
theorem length_dropIdxs_lt_of_mem {α : Type} (idxs : List Nat) : ∀ (l : List α) (b j : Nat), j ∈ idxs →
    b ≤ j → j < b + l.length → (dropIdxs idxs l b).length + 1 ≤ l.length
  | [], _, _, _, _, h2 => by simp at h2; omega
  | x :: xs, b, j, hj, h1, h2 => by
    simp only [dropIdxs]
    by_cases hb : b ∈ idxs
    · simp only [hb, ↓reduceIte, List.length_cons]
      have := length_dropIdxs_le idxs xs (b + 1)
      omega
    · simp only [hb, ↓reduceIte, List.length_cons]
      have hne : j ≠ b := fun h => hb (h ▸ hj)
      have := length_dropIdxs_lt_of_mem idxs xs (b + 1) j hj (by omega) (by simp at h2; omega)
      omega

/-- 从手卡、场上、卡组里选的代价：手卡、卡组的卡离开，预算不会增加 -/
theorem PickCost.payRest_weight (k : PickCost) (h t : List Nat) (p : Player) : (k.payRest h t p).weight ≤ p.weight := by
  have := length_dropIdxs_le h p.hand 0
  have := stCount_dropIdxs_le h p.hand 0
  have := length_dropIdxs_le t p.deck 0
  have := stCount_dropIdxs_le t p.deck 0
  unfold PickCost.payRest
  split
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · split <;> simp only [Player.weight] <;> omega
  · simp only [Player.weight]
    omega

theorem PickCost.payRest_fields (k : PickCost) (h t : List Nat) (p : Player) :
    (k.payRest h t p).monsters = p.monsters ∧ (k.payRest h t p).spellTraps = p.spellTraps ∧
      (k.payRest h t p).effectsLeft = p.effectsLeft := by
  unfold PickCost.payRest
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- 支付代价：预算不会增加 -/
theorem Cost.pay_weight (c : Cost) (d : List Nat) (p : Player) : (c.pay d p).weight ≤ p.weight := by
  cases c with
  | none => exact Nat.le_refl _
  | payLP n => exact Nat.le_refl _
  | halfLP => exact Nat.le_refl _
  | detach n => exact Nat.le_refl _
  | tribute n f a b => exact Nat.le_refl _
  | sendST n f u m => exact Nat.le_refl _
  | discard n f | banish n f =>
    simp only [Cost.pay, Player.weight]
    have := length_dropIdxs_le d p.hand 0
    have := stCount_dropIdxs_le d p.hand 0
    omega
  | banishTop n need =>
    -- 卡组最上面的卡除外：卡组变少，预算减少
    simp only [Cost.pay, Player.weight, List.length_drop]
    have := stCount_take_drop p.deck n
    omega
  | mill n => exact Player.mill_weight p n
  | banishGY n f need => exact Nat.le_refl _
  | bottom n f top =>
    -- 手卡放回卡组：手卡和卡组的卡一样重，预算不变
    simp only [Cost.pay, Player.weight]
    rw [show (if top then pickIdxs d p.hand ++ p.deck else p.deck ++ pickIdxs d p.hand).length =
      p.deck.length + (pickIdxs d p.hand).length by cases top <;> simp [Nat.add_comm],
      show stCount (if top then pickIdxs d p.hand ++ p.deck else p.deck ++ pickIdxs d p.hand) =
        stCount p.deck + stCount (pickIdxs d p.hand) by cases top <;> simp [stCount_append, Nat.add_comm]]
    have := length_pickIdxs_add_dropIdxs d p.hand 0
    have := stCount_pickIdxs_add_dropIdxs d p.hand 0
    omega
  | pick k => exact k.payRest_weight _ _ p

/-- 能发动的诱发效果，支付代价之后 `Player.effectsLeft` 够用 -/
theorem State.trigRef_units {s : State} {p : Pend} {t : Option Target} {cs : List Nat} {r : Option Ref}
    (h : s.trigRef p t cs = some r) : p.units ≤ ((s.payFee p cs).player p.who).effectsLeft := by
  unfold State.trigRef at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.2.2.2
  · contradiction

theorem Player.payPend_effectsLeft (p : Player) (q : Pend) :
    (p.payPend q).effectsLeft = p.effectsLeft - q.units := by
  unfold Player.payPend
  split
  · rename_i x _
    have h : ∀ (c : Cost) (r : Player), (c.pay [] r).effectsLeft = r.effectsLeft := by
      intro c r
      cases c with
      | pick k => exact (k.payRest_fields _ _ r).2.2
      | _ => first | rfl | simp only [Cost.pay, Player.mill]
    show (x.rise.cost.pay [] ((p.wear q.base).spend q.units)).effectsLeft = _
    rw [h]
    exact congrArg (· - q.units) (Player.wear_effectsLeft _ _)
  · exact congrArg (· - q.units) (Player.wear_effectsLeft _ _)

/-- 发动诱发的效果：每用掉 1 次 `Player.effectsLeft` -90，记下用过了、支付基本分不会增加 -/
theorem State.payPend_core (s : State) (q : Pend) (h : q.units ≤ (s.player q.who).effectsLeft) :
    (s.modifyPlayer q.who (·.payPend q)).core + 90 * q.units ≤ s.core := by
  refine State.modifyPlayer_core_sub s q.who _ _ ?_
  have h1 := Player.spend_weight ((s.player q.who).wear q.base) (n := q.units)
    (by rw [Player.wear_effectsLeft]; exact h)
  rw [Player.wear_weight] at h1
  have h2 : ∀ (p : Player) (o : Oath), (p.swearOath o).weight = p.weight := fun _ _ => rfl
  unfold Player.payPend
  split
  · rename_i x _
    have := Cost.pay_weight x.rise.cost [] (((s.player q.who).wear q.base).spend q.units)
    rw [h2]
    omega
  · rw [h2]
    omega

/-- `.alt` 不是诱发效果的对象（守备表示特殊召唤自己的 `.alt 0` 在 `Pend.aim` 里去掉了） -/
theorem State.trigRef_alt (s : State) (p : Pend) (k : Nat) (cs : List Nat) : s.trigRef p (some (.alt k)) cs = none := by
  simp [State.trigRef, State.rangeFor, State.targetInRange]

/-- 丢弃手卡的代价：至少 -82 -/
theorem Cost.pay_weight_discard {c : Cost} {d : List Nat} {p : Player} (h : c.ok p d = true) :
    (c.pay d p).weight + 82 * min 1 c.cards ≤ p.weight := by
  cases c with
  | none => simp [Cost.cards, Cost.pay]
  | payLP n => simp [Cost.cards, Cost.pay, Player.damage, Player.weight]
  | halfLP => simp [Cost.cards, Cost.pay, Player.damage, Player.weight]
  | tribute n f a b => simp [Cost.cards, Cost.pay]
  | detach n => simp [Cost.cards, Cost.pay]
  | sendST n f u m => simp [Cost.cards, Cost.pay]
  | banishTop n need => simpa [Cost.cards] using Cost.pay_weight (.banishTop n need) d p
  | mill n => simpa [Cost.cards] using Cost.pay_weight (.mill n) d p
  | bottom n f top => simpa [Cost.cards] using Cost.pay_weight (.bottom n f top) d p
  | banishGY n f need => simp [Cost.cards, Cost.pay, Player.weight]
  | pick k => simpa [Cost.cards] using Cost.pay_weight (.pick k) d p
  | discard n f | banish n f =>
    simp only [Cost.ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨-, hlen⟩, hall⟩, -⟩ := h
    simp only [Cost.cards]
    cases d with
    | nil =>
      simp only [List.length_nil] at hlen
      subst hlen
      simpa using Cost.pay_weight _ [] p
    | cons j js =>
      have hj := List.all_eq_true.1 hall j List.mem_cons_self
      simp only [decide_eq_true_eq] at hj
      have := length_dropIdxs_lt_of_mem (j :: js) p.hand 0 j List.mem_cons_self (Nat.zero_le _) (by omega)
      have := stCount_dropIdxs_le (j :: js) p.hand 0
      simp only [Cost.pay, Player.weight]
      omega

/-- 丢弃手卡的代价：丢弃的卡每张 -82 -/
theorem Cost.pay_weight_discarded (c : Cost) (d : List Nat) (p : Player) :
    (c.pay d p).weight + 82 * (c.discarded d p).length ≤ p.weight := by
  cases c with
  | discard n f =>
    simp only [Cost.pay, Cost.discarded, Player.weight]
    have := length_pickIdxs_add_dropIdxs d p.hand 0
    have := stCount_dropIdxs_le d p.hand 0
    omega
  | pick k =>
    by_cases hk : k.how = .discard
    · have := length_pickIdxs_add_dropIdxs (picksIn 2 d) p.hand 0
      have := stCount_dropIdxs_le (picksIn 2 d) p.hand 0
      have := length_dropIdxs_le (picksIn 3 d) p.deck 0
      have := stCount_dropIdxs_le (picksIn 3 d) p.deck 0
      simp only [Cost.pay, PickCost.payRest, Cost.discarded, hk, Player.weight, beq_self_eq_true, ↓reduceIte]
      omega
    · simpa [Cost.discarded, hk] using Cost.pay_weight (.pick k) d p
  | _ => simpa [Cost.discarded] using Cost.pay_weight _ d p

/-- 火灵术-「红」的伤害、继承之力的攻击力、非常食的基本分在发动时定下来：结算时预算最多增加的不变 -/
theorem Cost.effectOf_growth (c : Cost) (k : Nat) (ms : List Monster) (e : Effect) :
    (c.effectOf k ms e).growth = e.growth := by
  unfold Cost.effectOf
  split <;> rfl

/-- 填进数值，效果的「重量」不会增加（以卡为对象的效果只取前几张） -/
theorem Effect.fill_growth (e : Effect) (n : Nat) : (e.fill n).growth ≤ e.growth := by
  cases e with
  | bounceCards fs up to =>
    simp only [Effect.fill, Effect.growth, List.length_take]
    exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  | more m => cases m <;> exact Nat.le_refl _
  | _ => exact Nat.le_refl _

theorem Effect.fill_safe (e : Effect) (n : Nat) : (e.fill n).safe = e.safe := by
  cases e with
  | more m => cases m <;> rfl
  | _ => rfl

theorem Effect.fit_safe (e : Effect) (g : CardFilter → CardFilter) : (e.fit g).safe = e.safe := by
  cases e with
  | more m => cases m <;> rfl
  | search f lock fromGrave => cases fromGrave <;> rfl
  | _ => rfl

/-- 按代价算出来的效果（`Meter.apply`）的「重量」不超过卡片上写的 -/
theorem Meter.apply_growth (z : Meter) (cs : List Paid) (e : Effect) : (z.apply cs e).growth ≤ e.growth := by
  unfold Meter.apply
  split
  · exact Nat.le_refl _
  · exact Nat.le_of_eq (e.fit_growth fun f => Tie.fit_sort ..)
  · exact e.fill_growth _

theorem Meter.apply_safe (z : Meter) (cs : List Paid) (e : Effect) : (z.apply cs e).safe = e.safe := by
  unfold Meter.apply
  split
  · rfl
  · exact e.fit_safe _
  · exact e.fill_safe _

/-- 怪兽的起动效果按代价算出来的，和当作一般的效果来算一样 -/
theorem TrigEffect.fill_toEffect (e : TrigEffect) (n : Nat) : (e.fill n).toEffect = e.toEffect.fill n := by
  cases e with
  | more m => cases m <;> rfl
  | _ => rfl

theorem TrigEffect.fit_toEffect (e : TrigEffect) (g : CardFilter → CardFilter) :
    (e.fit g).toEffect = e.toEffect.fit g := by
  cases e with
  | more m => cases m <;> rfl
  | _ => rfl

theorem Meter.trig_toEffect (z : Meter) (cs : List Paid) (e : TrigEffect) :
    (z.trig cs e).toEffect = z.apply cs e.toEffect := by
  unfold Meter.trig Meter.apply
  split
  · rfl
  · exact e.fit_toEffect _
  · exact e.fill_toEffect _

theorem State.cardEval_growth (s : State) (fromHand : Bool) (i : Nat) (c : Card) (d : List Nat) (e : Effect) :
    (s.cardEval fromHand i c d e).growth ≤ e.growth := by
  unfold State.cardEval
  split
  · exact Nat.le_refl _
  · exact Meter.apply_growth ..

theorem State.quickEval_growth (s : State) (who : Side) (q : QuickAbility) (ts : List Nat) :
    (s.quickEval who q ts).growth ≤ q.effect.growth := by
  unfold State.quickEval
  split
  · exact Nat.le_refl _
  · exact Meter.apply_growth ..

theorem State.ignEval_growth (s : State) (m : Monster) (g : IgnAbility) (ts : List Nat) :
    (s.ignEval m g ts).toEffect.growth ≤ 86 * g.effect.units := by
  unfold State.ignEval IgnAbility.eval
  split
  · exact IgnEffect.eval_growth ..
  · rw [Meter.trig_toEffect]
    exact Nat.le_trans (Meter.apply_growth ..) (IgnEffect.eval_growth ..)

/-- 以作为代价的怪兽为基准（`Card.tie`），效果的「重量」不变 -/
theorem Card.tied_growth (c : Card) (d : List Nat) (p : Player) (e : Effect) : (c.tied d p e).growth = e.growth := by
  unfold Card.tied
  split
  · rfl
  · split
    · exact e.fit_growth fun f => Tie.fit_sort ..
    · rfl

theorem Cost.pay_spellTraps (c : Cost) (d : List Nat) (p : Player) : (c.pay d p).spellTraps = p.spellTraps := by
  cases c with
  | pick k => exact (k.payRest_fields _ _ p).2.1
  | _ => rfl

theorem Cost.pay_monsters (c : Cost) (d : List Nat) (p : Player) : (c.pay d p).monsters = p.monsters := by
  cases c with
  | pick k => exact (k.payRest_fields _ _ p).1
  | _ => rfl

/-- 起动效果的代价里丢弃手卡：至少 -82（没有丢弃的话预算不变） -/
theorem IgnCost.handCost_weight {s : State} {i : Nat} {c : IgnCost} {ts : List Nat} {who : Side}
    (h : s.ignTributesOk i c ts who = true) :
    (c.handCost.pay ts (s.player who)).weight + 82 * min 1 c.handCost.cards ≤ (s.player who).weight := by
  cases c with
  | discard n f => exact Cost.pay_weight_discard (c := .discard n f) h
  | payLP n => exact Cost.pay_weight_discard (c := .payLP n) h
  | bottom n f top => exact Cost.pay_weight_discard (c := .bottom n f top) h
  | banish n f => exact Cost.pay_weight_discard (c := .banishGY n f 0) h
  | pick k => simpa [IgnCost.handCost, Cost.cards] using Cost.pay_weight (.pick k) ts (s.player who)
  | _ => simp [IgnCost.handCost, Cost.cards, Cost.pay]

theorem length_eraseIdx_of_lt {α : Type} {l : List α} {i : Nat} (h : i < l.length) :
    (l.eraseIdx i).length + 1 = l.length := by
  rw [List.length_eraseIdx_of_lt h]
  omega

/-- 发动的卡离开原来的位置：手卡里的怪兽卡（手坑）-82，魔法陷阱卡 -86；盖放的卡 -86 -/
theorem Player.leave_weight (p : Player) (fromHand : Bool) (i : Nat) (c : Card)
    (hi : if fromHand then p.hand[i]? = some c
      else ∃ x, p.spellTraps[i]? = some x ∧ x.faceUp = false) :
    (p.leave fromHand i c).weight + 82 + 4 * (!c.isMonster).toNat ≤ p.weight := by
  unfold Player.leave
  cases fromHand with
  | true =>
    simp only [↓reduceIte] at hi ⊢
    have := length_eraseIdx_of_lt (lt_length_of_getElem? hi)
    have := stCount_eraseIdx hi
    split <;> simp only [Player.weight] <;> omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢
    obtain ⟨x, hx, hf⟩ := hi
    have := faceDowns_eraseIdx hx hf
    have := leaveUps_eraseIdx hx hf
    have := Bool.toNat_le (!c.isMonster)
    simp only [Player.weight]
    omega

/-! 「1 回合只能发动 1 张」的卡发动时只是记下卡名，别的都不变 -/

@[simp] theorem Player.lockName_hand (p : Player) (c : Card) : (p.lockName c).hand = p.hand := rfl
@[simp] theorem Player.lockName_deck (p : Player) (c : Card) : (p.lockName c).deck = p.deck := rfl
@[simp] theorem Player.lockName_grave (p : Player) (c : Card) : (p.lockName c).grave = p.grave := rfl
@[simp] theorem Player.lockName_monsters (p : Player) (c : Card) : (p.lockName c).monsters = p.monsters := rfl
@[simp] theorem Player.lockName_spellTraps (p : Player) (c : Card) :
    (p.lockName c).spellTraps = p.spellTraps := rfl
@[simp] theorem Player.lockName_normalSummoned (p : Player) (c : Card) :
    (p.lockName c).normalSummoned = p.normalSummoned := rfl
@[simp] theorem Player.lockName_cannotAttack (p : Player) (c : Card) :
    (p.lockName c).cannotAttack = p.cannotAttack := rfl
@[simp] theorem Player.lockName_weight (p : Player) (c : Card) : (p.lockName c).weight = p.weight := rfl
@[simp] theorem Player.swear_weight (p : Player) (c : Card) : (p.swear c).weight = p.weight := rfl
@[simp] theorem Player.swear_hand (p : Player) (c : Card) : (p.swear c).hand = p.hand := rfl
@[simp] theorem Player.swear_deck (p : Player) (c : Card) : (p.swear c).deck = p.deck := rfl
@[simp] theorem Player.swear_grave (p : Player) (c : Card) : (p.swear c).grave = p.grave := rfl
@[simp] theorem Player.swear_monsters (p : Player) (c : Card) : (p.swear c).monsters = p.monsters := rfl
@[simp] theorem Player.swear_spellTraps (p : Player) (c : Card) : (p.swear c).spellTraps = p.spellTraps := rfl
@[simp] theorem Player.swear_normalSummoned (p : Player) (c : Card) :
    (p.swear c).normalSummoned = p.normalSummoned := rfl
@[simp] theorem Player.swear_cannotAttack (p : Player) (c : Card) : (p.swear c).cannotAttack = p.cannotAttack := rfl
@[simp] theorem Player.swear_locked (p : Player) (c : Card) : (p.swear c).locked = p.locked := rfl

/-- 支付代价不改变还能发动「会让局面变大的效果」的次数 -/
theorem Cost.pay_effectsLeft (c : Cost) (d : List Nat) (p : Player) : (c.pay d p).effectsLeft = p.effectsLeft := by
  cases c with
  | pick k => exact (k.payRest_fields _ _ p).2.2
  | _ => rfl

@[simp] theorem Player.leave_effectsLeft (p : Player) (fromHand : Bool) (i : Nat) (c : Card) :
    (p.leave fromHand i c).effectsLeft = p.effectsLeft := by
  unfold Player.leave
  split
  · split <;> rfl
  · rfl

/-- 发动的卡离开原来的位置（手坑 -82，魔法陷阱卡 -86），再支付代价（丢弃手卡的话至少 -82），
用掉的 `Player.effectsLeft`（`Card.fee`）每次 -90 -/
theorem Player.payFor_weight (p : Player) (fromHand : Bool) (i : Nat) (c : Card) (d : List Nat)
    (hi : if fromHand then p.hand[i]? = some c
      else ∃ x, p.spellTraps[i]? = some x ∧ x.faceUp = false)
    (hok : c.kind.cost.ok (p.leave fromHand i c) d = true) (hf : c.fee ≤ p.effectsLeft) :
    (p.payFor fromHand i c d).weight + 82 + 4 * (!c.isMonster).toNat + 82 * min 1 c.kind.cost.cards +
      90 * c.fee ≤ p.weight := by
  have h1 := Player.leave_weight p fromHand i c hi
  have h2 := Cost.pay_weight_discard hok
  have h3 := Player.spend_weight (c.kind.cost.pay d (p.leave fromHand i c)) (n := c.fee)
    (by rw [Cost.pay_effectsLeft, Player.leave_effectsLeft]; exact hf)
  unfold Player.payFor
  rw [Player.swear_weight, Player.lockName_weight]
  omega

/-- 发动的卡离开原来的位置（手坑 -82，魔法陷阱卡 -86），再支付代价（丢弃的手卡每张 -82），
用掉的 `Player.effectsLeft`（`Card.fee`）每次 -90 -/
theorem Player.payFor_weight_discarded (p : Player) (fromHand : Bool) (i : Nat) (c : Card) (d : List Nat)
    (hi : if fromHand then p.hand[i]? = some c
      else ∃ x, p.spellTraps[i]? = some x ∧ x.faceUp = false) (hf : c.fee ≤ p.effectsLeft) :
    (p.payFor fromHand i c d).weight + 82 + 4 * (!c.isMonster).toNat +
      82 * (c.kind.cost.discarded d (p.leave fromHand i c)).length + 90 * c.fee ≤ p.weight := by
  have h1 := Player.leave_weight p fromHand i c hi
  have h2 := Cost.pay_weight_discarded c.kind.cost d (p.leave fromHand i c)
  have h3 := Player.spend_weight (c.kind.cost.pay d (p.leave fromHand i c)) (n := c.fee)
    (by rw [Cost.pay_effectsLeft, Player.leave_effectsLeft]; exact hf)
  unfold Player.payFor
  rw [Player.swear_weight, Player.lockName_weight]
  omega

/-- 发动卡 `c` 的效果 `e` 用掉的 `Player.effectsLeft`（`Card.feeOf`），加上卡离开原来的位置、支付代价减少的，比结算时
预算最多增加的（加上后半句的，`Follow.tail`）至少多 4，会成为超量素材、有从场上送去墓地时的效果的卡（`Card.leaveRes`）
再多 4，直接盖放的卡再多 88；代价丢弃的手卡诱发的效果也放得下（第二个界） -/
theorem Card.feeOf_growth (c : Card) (e : Effect) :
    e.growth + Follow.tailOf c.follow + 4 + 4 * c.leaveRes ≤
        82 + 4 * (!c.isMonster).toNat + 82 * min 1 c.kind.cost.cards + 90 * c.feeOf e ∧
      e.growth + Follow.tailOf c.follow + 4 * c.leaveRes ≤ 90 + 90 * c.feeOf e := by
  have hl : c.leaveRes ≤ (!c.isMonster && (c.hangs || c.leaveFx.isSome)).toNat +
      22 * (!c.isMonster && c.resets).toNat := by
    have h0 : (c.leaveAbility.isSome || c.hung).toNat ≤ (!c.isMonster && (c.hangs || c.leaveFx.isSome)).toNat := by
      unfold Card.hung Card.leaveAbility Card.isMonster
      cases c.kind <;> cases c.hangs <;> cases c.leaveFx <;> simp <;> split <;> simp
    unfold Card.leaveRes
    split
    · rename_i hr
      rw [Bool.and_comm] at hr
      rw [hr]
      exact Nat.le_add_left _ _
    · exact Nat.le_trans h0 (Nat.le_add_right _ _)
  have hr := Bool.toNat_le c.resets
  unfold Card.feeOf
  generalize e.growth + Follow.tailOf c.follow = n at *
  cases hk : c.kind with
  | monster spec =>
    have hm : c.isMonster = true := by simp [Card.isMonster, hk]
    simp only [hm, Bool.not_true, Bool.false_and, Bool.toNat_false] at hl ⊢
    split <;> omega
  | spell t e' co a | trap t tr e' co a =>
    have hm : c.isMonster = false := by simp [Card.isMonster, hk]
    simp only [hm, CardKind.cost, Bool.not_false, Bool.true_and, Bool.toNat_true] at hl ⊢
    split
    · rename_i hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨hc, hs⟩ := hc
      rcases hs with hs | hs
      · have := Bool.toNat_le (c.hangs || c.leaveFx.isSome)
        omega
      · rw [hs, Bool.toNat_false] at hl
        omega
    · have := Bool.toNat_le (c.hangs || c.leaveFx.isSome)
      omega

theorem foldl_max_ge {α : Type} (f : α → Nat) (l : List α) (n : Nat) :
    n ≤ l.foldl (fun n e => max n (f e)) n ∧ ∀ e ∈ l, f e ≤ l.foldl (fun n e => max n (f e)) n := by
  induction l generalizing n with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (max n (f x))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 e he

/-- 发动时选的效果（`Card.pick`）要用掉的 `Player.effectsLeft` 不超过 `Card.fee` -/
theorem Card.pick_fee {c : Card} {t t' : Option Target} {e : Effect} (h : c.pick t = some (e, t')) :
    c.feeOf e ≤ c.fee := by
  obtain ⟨h1, h2⟩ := foldl_max_ge c.feeOf c.alt ((c.kind.effect?.map c.feeOf).getD 0)
  rcases Card.pick_cases h with ⟨he, _⟩ | ⟨k, hk, _⟩
  · rw [he] at h1
    unfold Card.fee
    rw [he]
    exact h1
  · exact h2 e (Card.altEffect_mem hk)

/-- 发动时选的效果（`Card.pick`）满足 `Card.feeOf_growth` 的第一个界 -/
theorem Card.pick_growth_leave {c : Card} {t t' : Option Target} {e : Effect} (h : c.pick t = some (e, t')) :
    e.growth + Follow.tailOf c.follow + 4 + 4 * c.leaveRes ≤
      82 + 4 * (!c.isMonster).toNat + 82 * min 1 c.kind.cost.cards + 90 * c.fee := by
  have h0 := (c.feeOf_growth e).1
  have hf := Card.pick_fee h
  omega

theorem State.addMonster_core_eq (s : State) (side : Side) (m : Monster) :
    (s.modifyPlayer side fun p => { p with monsters := p.monsters ++ [m] }).core = s.core + m.pot := by
  cases side <;>
    simp only [State.core, State.modifyPlayer, State.battleBudget, Player.weight, potential_append] <;>
      simp [potential] <;> omega

/-- 特殊召唤（记下这回合特殊召唤过）：和 `State.addMonster_core_eq` 一样 -/
theorem State.addSpecial_core_eq {how : SpHow} (s : State) (side : Side) (m : Monster) :
    (s.modifyPlayer side fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }).core = s.core + m.pot := by
  cases side <;>
    simp only [State.core, State.modifyPlayer, State.battleBudget, Player.weight, potential_append] <;>
      simp [potential] <;> omega

/-- 召唤之际的窗口：召唤成功时诱发的效果和召唤成功之后的窗口的 2 留在 `core` 里（已经诱发的效果 `pending` 也移过去） -/
theorem State.beginSummon_core (s0 s : State) (ids : List Nat) (kind : SumKind) (fires : List Pend)
    (hw : s.window = none) :
    (s0.beginSummon s ids kind fires).core = s.core + 2 + pendWeight fires := by
  have h0 : windowWeight none = 0 := rfl
  have h2 : windowWeight (some (.summoning ids kind s.pending fires)) = 2 + pendWeight s.pending + pendWeight fires :=
    rfl
  simp only [State.beginSummon, State.core, State.modifyPlayer, Player.weight, State.battleBudget, hw, h0, h2,
    pendWeight_nil]
  omega

/-- 召唤之际的窗口：只有对方可以发动（`passes = 1`），窗口本身最多 1 -/
theorem State.beginSummon_budget (s0 s : State) (ids : List Nat) (kind : SumKind) (fires : List Pend)
    (hw : s.window = none) :
    (s0.beginSummon s ids kind fires).budget ≤ s.core + chainWeight s.chain + 3 + pendWeight fires := by
  have hc := State.beginSummon_core s0 s ids kind fires hw
  have hb : (s0.beginSummon s ids kind fires).windowBudget ≤ 1 := State.windowBudget_passes _ (by simp [State.beginSummon])
  have hch : (s0.beginSummon s ids kind fires).chain = s.chain := rfl
  rw [State.budget_def, hc, hch]
  omega

/-- 离场时诱发的效果用的是留着的预算；怪兽自己还有 4 -/
theorem Monster.fires_toGrave_base (m : Monster) (side : Side) (g : Gone) :
    4 + 4 * (m.fires side (.toGrave g)).length ≤ m.pot := by
  have := m.fires_toGrave side g
  unfold Monster.pot
  omega

theorem length_flatMap_append {α β : Type} (f g : α → List β) : ∀ l : List α,
    (l.flatMap fun x => f x ++ g x).length = (l.flatMap f).length + (l.flatMap g).length
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, length_flatMap_append f g xs]
    omega

/-- 作为素材（为上级召唤解放）离场的怪兽：每只至少 4（它自己），送去墓地时和召唤成功时（`matFires`）诱发的效果
用它们留着的预算 -/
theorem potential_mats (side : Side) (how : MatFor) (x : Monster) (why : Gone) (ts : List Nat) (l : List Monster) :
    potential (dropIdxs ts l) + 4 * (pickIdxs ts l).length +
      4 * ((pickIdxs ts l).flatMap fun m => m.fires side (.toGrave (m.gone false why))).length +
      pendWeight (matFires side how (pickIdxs ts l) x) ≤ potential l := by
  have h := potential_dropIdxs_base ts
    (fun m => m.fires side (.toGrave (m.gone false why)) ++ m.matFires side how x)
    (fun m => by
      have := m.fires_material side (m.gone false why) how x
      simp only [List.length_append, Monster.pot]
      omega) l 0
  rw [length_flatMap_append] at h
  rw [pendWeight_matFires]
  unfold matFires
  omega

/-- 作为超量素材离场的怪兽：它自己和它的超量素材每个 4，再加上诱发的效果 -/
theorem potential_layers (ts : List Nat) (l : List Monster) (base : Nat) :
    potential (dropIdxs ts l base) + 4 * ((pickIdxs ts l base).flatMap Monster.layers).length +
      4 * ((pickIdxs ts l base).flatMap fun m => m.fires .mine (.toGrave (m.gone false .material))).length ≤
        potential l := by
  induction l generalizing base with
  | nil => simp [dropIdxs, pickIdxs, potential]
  | cons x xs ih =>
    have := ih (base + 1)
    have : 4 * x.layers.length + 4 * (x.fires .mine (.toGrave (x.gone false .material))).length ≤ x.pot := by
      have := x.fires_toGrave .mine (x.gone false .material)
      simp only [Monster.layers, List.length_append, List.length_singleton, Monster.pot]
      omega
    simp only [dropIdxs, pickIdxs]
    split <;> simp only [potential_cons, List.flatMap_cons, List.length_append] at this ⊢ <;> omega

/-- 从额外卡组召唤（同调、超量、连接）的怪兽（`State.newExtra`）：卡上写的、表示形式、格子和额外卡组的卡、选的一样，超量素材是
`ExtraKind.layers` -/
theorem State.newExtra_facts (s : State) (c : Card) (spec : MonsterSpec) (k : ExtraKind) (d : Bool) (z : Zone)
    (ts : List Nat) :
    (s.newExtra c spec k d z ts).name = c.name ∧ (s.newExtra c spec k d z ts).id = s.nextId ∧
      (s.newExtra c spec k d z ts).spec = spec ∧
      (s.newExtra c spec k d z ts).pos = (if d then .defense else .attack) ∧
      (s.newExtra c spec k d z ts).zone = z ∧
      (s.newExtra c spec k d z ts).xyzMats = k.layers (pickIdxs ts s.me.monsters) ∧
      (s.newExtra c spec k d z ts).summoned = true ∧ (s.newExtra c spec k d z ts).sp = some .extra :=
  ProcMade.on_facts _ _ _

/-- 通常召唤、盖放的怪兽（`State.newNormal`）：除了攻击力、守备力、等级和原本的攻击力·守备力，和刚从手卡放到场上的怪兽一样 -/
theorem State.newNormal_shape (s : State) (c : Card) (spec : MonsterSpec) (ts : List Nat) (pos : Position) :
    ∃ fa fd ab al db dl o l w eb, s.newNormal c spec ts pos = { Monster.doze
      { id := s.nextId, name := c.name, spec, series := c.series, pos, summoned := true, normalUp := pos == .attack,
        proven := pos == .attack && spec.provenBy (pickIdxs ts s.me.monsters),
        tribs := (pickIdxs ts s.me.monsters).length, advanced := !ts.isEmpty } with
      fatk := fa, fdfn := fd, atkBonus := ab, atkLoss := al, defBonus := db, defLoss := dl, own := o, lvs := l,
      made := w, ebbs := eb } := by
  have h1 : ∀ (cs : List Card) (m y : Monster) (b : Bool), y = (if b then spec.matMade.on cs m else m) →
      ∃ fa fd ab al db dl o l w eb, y = { m with
        fatk := fa, fdfn := fd, atkBonus := ab, atkLoss := al, defBonus := db, defLoss := dl, own := o, lvs := l,
        made := w, ebbs := eb } := by
    intro cs m y b hy
    subst hy
    cases b
    · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    · exact spec.matMade.on_shape cs m
  have h2 : ∀ (y : Monster) (k : Option Nat), ∃ l,
      (match k with | some n => y.relevel (some (.to n)) true | none => y) = { y with lvs := l } := by
    intro y k
    cases k with
    | none => exact ⟨_, rfl⟩
    | some n => dsimp only; unfold Monster.relevel; split <;> exact ⟨_, rfl⟩
  unfold State.newNormal MonsterSpec.bear
  dsimp only
  generalize hy : (if (Monster.doze _).pos == .attack then _ else _) = y
  obtain ⟨fa, fd, ab, al, db, dl, o, l, w, eb, h⟩ := h1 _ _ y _ hy.symm
  obtain ⟨l', h'⟩ := h2 y ((if s.tributeOk c spec.level ts then none else s.ownWay spec ts).bind (·.level))
  refine ⟨fa, fd, ab, al, db, dl, o, l', w, eb, h'.trans ?_⟩
  rw [h]
  rfl

/-- 所以卡名、编号、表示形式、格子和手卡的那张、选的一样，没有超量素材 -/
theorem State.newNormal_facts (s : State) (c : Card) (spec : MonsterSpec) (ts : List Nat) (pos : Position) :
    (s.newNormal c spec ts pos).name = c.name ∧ (s.newNormal c spec ts pos).id = s.nextId ∧
      (s.newNormal c spec ts pos).pos = pos ∧ (s.newNormal c spec ts pos).zone = .main ∧
      (s.newNormal c spec ts pos).xyzMats = [] ∧ (s.newNormal c spec ts pos).summoned = true ∧
      (s.newNormal c spec ts pos).token = false := by
  obtain ⟨fa, fd, ab, al, db, dl, o, l, w, eb, h⟩ := s.newNormal_shape c spec ts pos
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 同调、超量、连接召唤的素材（`potential_mats`、`ExtraKind.matFires`）：超量召唤的成为超量素材（`Monster.layers`） -/
theorem potential_extraMats (k : ExtraKind) (x : Monster) (ts : List Nat) (l : List Monster) :
    potential (dropIdxs ts l) +
      4 * (k.layers (pickIdxs ts l)).length +
      4 * ((pickIdxs ts l).flatMap fun m => m.fires .mine (.toGrave (m.gone false .material))).length +
      pendWeight (k.matFires (pickIdxs ts l) x) ≤ potential l := by
  cases k <;> simp only [ExtraKind.matFires, ExtraKind.layers, List.length_nil]
  · have h := potential_dropIdxs_base ts _ (fun m => m.fires_toGrave_base .mine (m.gone false .material)) l 0
    have : pendWeight [] = 0 := rfl
    omega
  · have h := potential_mats .mine .synchro x .material ts l
    omega
  · have h := potential_layers ts l 0
    have : pendWeight [] = 0 := rfl
    omega
  · have h := potential_mats .mine .link x .material ts l
    omega

theorem State.markOver_core (s : State) (c : Card) (spec : MonsterSpec) (ms : List Monster) :
    (s.markOver c spec ms).core = s.core := by
  unfold State.markOver
  split <;> rfl

@[simp] theorem State.markOver_player (s : State) (c : Card) (spec : MonsterSpec) (ms : List Monster) (w : Side) :
    (s.markOver c spec ms).player w = s.player w := by
  unfold State.markOver
  split <;> cases w <;> rfl

@[simp] theorem State.markOver_chain (s : State) (c : Card) (spec : MonsterSpec) (ms : List Monster) :
    (s.markOver c spec ms).chain = s.chain := by
  unfold State.markOver
  split <;> rfl

@[simp] theorem State.markOver_window (s : State) (c : Card) (spec : MonsterSpec) (ms : List Monster) :
    (s.markOver c spec ms).window = s.window := by
  unfold State.markOver
  split <;> rfl

theorem State.normalSummon_budget {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (hw : s.window = none) (h : s.normalSummon i ts pos = some x) : x.budget < s.budget := by
  rw [State.open_budget hw]
  unfold State.normalSummon at h
  split at h
  · rename_i hns
    have hns : s.me.normalSummoned = false := by simp_all
    cases hc : s.me.hand[i]? with
    | none => simp [hc] at h
    | some c =>
      rw [hc] at h
      cases hk : c.kind with
      | spell _ _ => simp [hk] at h
      | trap _ _ _ => simp [hk] at h
      | monster spec =>
        simp only [hk] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          have hl := length_eraseIdx_of_lt (lt_length_of_getElem? hc)
          have hst := stCount_eraseIdx_le s.me.hand i
          obtain ⟨-, -, hmp, -, hmx, hms, -⟩ := s.newNormal_facts c spec ts pos
          generalize s.newNormal c spec ts pos = m at hmp hmx hms ⊢
          let F := fun (m : Monster) => m.fires .mine (.toGrave (m.gone false))
          let ps := matFires .mine .tribute (pickIdxs ts s.me.monsters) m
          let cs := (pickIdxs ts s.me.monsters).map Monster.toCard
          have hp : potential (dropIdxs ts s.me.monsters) + 4 * (pickIdxs ts s.me.monsters).length +
              4 * ((pickIdxs ts s.me.monsters).flatMap F).length + pendWeight ps ≤ potential s.me.monsters :=
            potential_mats .mine .tribute m .released ts s.me.monsters
          have hps := pendWeight_append ps (m.fires .mine (.normalSummon cs))
          let s1 := s.modifyPlayer .mine fun p =>
            { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters,
                     normalSummoned := true, summonedUp := p.summonedUp || pos != .faceDown }
          have h1 : s1.core + 164 + 4 * ((pickIdxs ts s.me.monsters).flatMap F).length + pendWeight ps ≤ s.core := by
            simp only [s1, State.core, State.modifyPlayer, Player.weight, State.battleBudget, hns,
              Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false]
            omega
          let s2 := (((s1.releaseWith ((pickIdxs ts s.me.monsters).map Monster.id) true s.auraOff).toGrave .mine
            (pickIdxs ts s.me.monsters) false false).detach
            (SetCard.attachedTo ((pickIdxs ts s.me.monsters).map Monster.id))).mourn.missTiming
          have h2 : s2.core ≤ s1.core + 4 * ((pickIdxs ts s.me.monsters).flatMap F).length := by
            have := State.toGrave_core (s1.releaseWith ((pickIdxs ts s.me.monsters).map Monster.id) true s.auraOff)
              .mine (pickIdxs ts s.me.monsters) false false .released
            simp only [Bool.false_eq_true, ↓reduceIte, State.releaseWith_core] at this
            exact State.core_missTiming (Nat.le_trans (State.mourn_core _) (State.core_detach (Nat.le_of_eq this)))
          have hm := Monster.summon_pot m .mine cs hms
          simp only [hmx, List.length_nil, Nat.mul_zero, Nat.add_zero] at hm
          let s3 : State := { s2.modifyPlayer .mine fun p => { p with monsters := p.monsters ++ [m] } with
            nextId := s.nextId + 1 }
          have h3 : s3.core = s2.core + m.pot :=
            (State.core_nextId_eq (s2.modifyPlayer .mine fun p => { p with monsters := p.monsters ++ [m] })
              (s.nextId + 1)).trans (State.addMonster_core_eq s2 .mine m)
          have hch : s3.chain = s.chain := by
            have h4 : s2.chain = s1.chain := by
              show (State.missTiming (State.mourn (State.detach _ _))).chain = _
              rw [State.missTiming_chain, State.mourn_chain, State.detach_chain, State.toGrave_chain',
                State.releaseWith_chain]
            exact (State.nextId_chain (s2.modifyPlayer .mine fun p => { p with monsters := p.monsters ++ [m] })
              (s.nextId + 1)).trans ((State.modifyPlayer_chain' s2 .mine _).trans
                (h4.trans (State.modifyPlayer_chain' s .mine _)))
          have hw3 : s3.window = none :=
            (State.wc_mourn (State.SameWC.refl (((s1.releaseWith ((pickIdxs ts s.me.monsters).map Monster.id) true
              s.auraOff).toGrave .mine (pickIdxs ts s.me.monsters) false false).detach
              (SetCard.attachedTo ((pickIdxs ts s.me.monsters).map Monster.id))))).1.trans hw
          show (if pos == .attack then
              (if s3.negatable .normal spec.sureSummon then
                s.beginSummon s3 [s.nextId] .normal (ps ++ m.fires .mine (.normalSummon cs))
              else (s3.addPending (ps ++ m.fires .mine (.normalSummon cs))).summonSuccess s.nextId)
            else if s3.hasPending then s3.openTriggers false else s3).budget < s.core + chainWeight s.chain
          rw [hmp] at hm
          split
          · rename_i hpos
            simp only [hpos, ↓reduceIte] at hm
            split
            · have := State.beginSummon_budget s s3 [s.nextId] .normal (ps ++ m.fires .mine (.normalSummon cs)) hw3
              rw [hch] at this
              omega
            rw [State.summonSuccess_budget]
            have := State.openWindow_budget (s3.addPending (ps ++ m.fires .mine (.normalSummon cs)))
              (.summoned s.nextId false)
            rw [State.addPending_core] at this
            have hch' : (s3.addPending (ps ++ m.fires .mine (.normalSummon cs))).chain = s.chain := by
              rw [State.addPending_chain, hch]
            rw [hch'] at this
            omega
          · rename_i hpos
            simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hm
            split
            · rename_i hpe
              rw [State.openTriggers_budget hpe _ (by rw [hw3]; rfl), hch]
              omega
            · rw [State.open_budget hw3, hch]
              omega
        · contradiction
  · contradiction

theorem State.changePosition_budget {s x : State} {i : Nat} (hw : s.window = none)
    (h : s.changePosition i = some x) : x.budget < s.budget := by
  rw [State.open_budget hw]
  unfold State.changePosition at h
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨⟨⟨⟨⟨⟨_, hsum⟩, hpc⟩, _⟩, _⟩, _⟩, _⟩ := hok
      have := potential_updateAt Monster.flipped hm
      have hpot := Monster.changePos_pot m hsum hpc
      let s1 := s.modifyPlayer .mine fun p =>
        { p with monsters := updateAt Monster.flipped
                   p.monsters i, summonedUp := p.summonedUp || m.pos == .faceDown }
      have h1 : s1.core + 4 + 4 * (if m.pos == .faceDown then (m.fires .mine .flipSummon).length else 0) ≤
          s.core := by
        simp only [s1, State.core, State.modifyPlayer, Player.weight, State.battleBudget]
        omega
      have hch : s1.chain = s.chain := rfl
      have hw1 : s1.window = none := hw
      show (if m.pos == .faceDown then
          (if s1.negatable .flip then s.beginSummon s1 [m.id] .flip (m.fires .mine .flipSummon)
          else (s1.addPending (m.fires .mine .flipSummon)).openWindow (.summoned m.id true))
        else s1).budget < s.core + chainWeight s.chain
      split
      · rename_i hpos
        simp only [hpos, ↓reduceIte] at h1
        split
        · have := State.beginSummon_budget s s1 [m.id] .flip (m.fires .mine .flipSummon) hw1
          rw [hch, pendWeight_eq] at this
          omega
        have := State.openWindow_budget (s1.addPending (m.fires .mine .flipSummon)) (.summoned m.id true)
        rw [State.addPending_core, pendWeight_eq] at this
        have hch' : (s1.addPending (m.fires .mine .flipSummon)).chain = s.chain := rfl
        rw [hch'] at this
        omega
      · rw [State.open_budget hw1, hch]
        omega
    · contradiction

/-- 二重怪兽的再度召唤：用掉通常召唤留着的 82，怪兽多了诱发效果、「1 回合 1 次」的效果留着的预算（最多 +8），
「召唤成功时」的效果诱发（最多 +4），打开窗口（最多 +3） -/
theorem State.again_budget {s x : State} {i : Nat} (hw : s.window = none)
    (h : s.again i = some x) : x.budget < s.budget := by
  rw [State.open_budget hw]
  unfold State.again at h
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      simp only [Option.some.injEq] at h
      subst h
      have hns := hok.1.1.1.1.2
      have hp := potential_updateAt_le Monster.again 8 Monster.again_pot_le s.me.monsters i
      let s1 := s.modifyPlayer .mine fun p =>
        { p with monsters := updateAt Monster.again p.monsters i, normalSummoned := true, summonedUp := true }
      have h1 : s1.core + 74 ≤ s.core := by
        simp only [s1, State.core, State.modifyPlayer, Player.weight, State.battleBudget, hns,
          Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false]
        omega
      have hch : s1.chain = s.chain := rfl
      have hw1 : s1.window = none := hw
      have hf := m.again.fires_length .mine (.normalSummon [])
      show (if s1.negatable .again m.again.spec.sureSummon then
          s.beginSummon s1 [m.id] .again (m.again.fires .mine (.normalSummon []))
        else (s1.addPending (m.again.fires .mine (.normalSummon []))).summonSuccess m.id).budget <
          s.core + chainWeight s.chain
      split
      · have := State.beginSummon_budget s s1 [m.id] .again (m.again.fires .mine (.normalSummon [])) hw1
        rw [hch, pendWeight_eq] at this
        omega
      · rw [State.summonSuccess_budget]
        have := State.openWindow_budget (s1.addPending (m.again.fires .mine (.normalSummon []))) (.summoned m.id false)
        rw [State.addPending_core, pendWeight_eq] at this
        have hch' : (s1.addPending (m.again.fires .mine (.normalSummon []))).chain = s.chain := rfl
        rw [hch'] at this
        omega
    · contradiction

theorem State.attack_budget {s x : State} {i : Nat} {t : Option Nat} (hw : s.window = none)
    (h : s.attack i t = some x) : x.budget < s.budget := by
  rw [State.open_budget hw]
  unfold State.attack at h
  split at h
  · cases hm : s.me.monsters[i]? with
    | none => simp [hm] at h
    | some a =>
      rw [hm] at h
      simp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hok
        have h1 : (s.modifyPlayer .mine (·.declare i a.attacks)).core + 33 ≤ s.core := by
          have := potential_updateAt (fun m => { m with attacks := m.attacks + 1 }) hm
          simp only [Monster.pot, Monster.reserve_attacks, Monster.onceReserve_attacks] at this
          simp only [State.core, State.modifyPlayer, Player.declare, Player.weight, State.battleBudget]
          by_cases h2 : 2 ≤ a.attacks
          · simp only [h2, decide_true, Bool.toNat_true]
            have := hok.1.1.2
            omega
          · simp only [h2, decide_false, Bool.toNat_false]
            omega
        split at h
        · rename_i tgt _
          simp only [Option.some.injEq] at h
          subst h
          have hch' : (s.modifyPlayer .mine (·.declare i a.attacks)).chain = s.chain := rfl
          generalize s.modifyPlayer .mine (·.declare i a.attacks) = s1 at h1 hch' ⊢
          generalize hu : ({ s1 with battle := some { attacker := a.id, target := tgt, foes := s.foeIds,
                                                      chained := s.encore == some a.id },
                                     lastAttacker := some a.id, lastTarget := tgt,
                                     hits := s.slights a tgt ++ s.struck,
                                     encore := none,
                                     mutes := s.wieldGags a.id .mine ++ s.wieldGags a.id .opp } : State) = u
          have hb : u.core ≤ s1.core + 30 := by
            subst hu
            simp only [State.core, State.battleBudget, AttackStep.weight]
            omega
          have := State.openWindow_budget u .attackDeclared
          have hch : u.chain = s1.chain := by subst hu; rfl
          rw [hch, hch'] at this
          omega
        · contradiction
      · contradiction
  · contradiction

/-- 重新选择了攻击对象（`State.reattack`）：之后的窗口比选择的窗口（`windowWeight` 是 3）小 -/
theorem State.reattack_budget {s x : State} {i : Nat} {t : Option Nat} (hw : s.window = some .replay)
    (h : s.reattack i t = some x) : x.budget < s.budget := by
  unfold State.reattack at h
  split at h
  · rename_i b a hb hm
    split at h
    · split at h
      · rename_i tgt _
        simp only [Option.some.injEq] at h
        subst h
        have h0 : windowWeight (some (Event.replayed (b.turns + 1))) = 0 := rfl
        have h3 : windowWeight (some Event.replay) = 3 := rfl
        have h1 : ∀ u : State, u.window.isSome = true → u.windowBudget ≤ 2 := fun u _ => State.windowBudget_le u
        have h2 := State.windowBudget_le
          (({ s with battle := some { b with target := tgt, foes := s.foeIds, rolled := false, forced := false,
                                             moved := false, turns := b.turns + 1 },
                     lastTarget := tgt, hits := s.slights a tgt ++ s.hits } : State).openWindow
            (.replayed (b.turns + 1)))
        simp only [State.budget] at *
        have h4 : (({ s with battle := some { b with target := tgt, foes := s.foeIds, rolled := false, forced := false,
                                                     moved := false, turns := b.turns + 1 },
                             lastTarget := tgt, hits := s.slights a tgt ++ s.hits } : State).openWindow
                               (.replayed (b.turns + 1))).core + 3 = s.core := by
          simp only [State.core, State.openWindow, State.battleBudget, hw, hb, h0, h3]
        have h5 : (({ s with battle := some { b with target := tgt, foes := s.foeIds, rolled := false, forced := false,
                                                     moved := false, turns := b.turns + 1 },
                             lastTarget := tgt, hits := s.slights a tgt ++ s.hits } : State).openWindow
                               (.replayed (b.turns + 1))).chain = s.chain := rfl
        rw [h5]
        omega
      · contradiction
    · contradiction
  · contradiction

/-- 发动效果、支付代价：这只怪兽变成 `use m`（潜力至少减少 `k`），解放的怪兽离场（每只至少 -4），
它们诱发的效果用的是它们留着的预算 -/
theorem State.payCost_core_of (s : State) (who : Side) (i : Nat) (use : Monster → Monster) (ts : List Nat)
    {k : Nat} (h1 : potential (updateAt use (s.player who).monsters i) + k ≤ potential (s.player who).monsters)
    (why : Gone := .released) :
    (s.payCost who i use ts why).core + 4 * (pickIdxs ts (updateAt use (s.player who).monsters i)).length + k ≤
      s.core := by
  let s1 := s.modifyPlayer who fun p => { p with monsters := updateAt use p.monsters i }
  have hs1 : s1.core + k ≤ s.core := by
    cases who <;> simp only [s1, State.core, State.modifyPlayer, State.player, Player.weight, State.battleBudget] at h1 ⊢ <;>
      omega
  let F := fun (m : Monster) => m.fires who (.toGrave (m.gone false why))
  have h2 := potential_dropIdxs_base ts F (fun m => m.fires_toGrave_base who _) (s1.player who).monsters 0
  let s2 := s1.modifyPlayer who fun p => { p with monsters := dropIdxs ts p.monsters }
  have hs2 : s2.core + 4 * (pickIdxs ts (s1.player who).monsters).length +
      4 * ((pickIdxs ts (s1.player who).monsters).flatMap F).length ≤ s1.core := by
    cases who <;> simp only [s2, State.core, State.modifyPlayer, State.player, Player.weight, State.battleBudget] at h2 ⊢ <;>
      omega
  have hs3 : (s.payCost who i use ts why).core ≤
      s2.core + 4 * ((pickIdxs ts (s1.player who).monsters).flatMap F).length := by
    have := State.toGrave_core (s2.releaseWith ((pickIdxs ts (s1.player who).monsters).map Monster.id) true s.auraOff)
      who (pickIdxs ts (s1.player who).monsters) (why == .exiled) false why
    rw [State.releaseWith_core] at this
    refine Nat.le_trans (State.mourn_core _) (State.core_detach (Nat.le_trans (Nat.le_of_eq this) ?_))
    split
    · exact Nat.add_le_add_left (Nat.zero_le _) _
    · exact Nat.le_refl _
  have : (s1.player who).monsters = updateAt use (s.player who).monsters i := by
    cases who <;> rfl
  rw [← this]
  omega

theorem State.payCost_core (s : State) (who : Side) (i : Nat) (use : Monster → Monster) (ts : List Nat)
    {m : Monster} (hm : (s.player who).monsters[i]? = some m) {k : Nat} (hf : (use m).pot + k ≤ m.pot)
    (why : Gone := .released) :
    (s.payCost who i use ts why).core + 4 * (pickIdxs ts (updateAt use (s.player who).monsters i)).length + k ≤
      s.core := by
  have h1 := potential_updateAt use hm
  exact State.payCost_core_of s who i use ts (by omega) why

/-- 作为代价把 1 张卡弹回手卡、卡组（`State.payBackOne`）：手卡（卡组）多 1 张最多 +86，用掉 1 次
`Player.effectsLeft`（-90） -/
theorem State.payBackOne_core (s : State) (who : Side) (id : Nat) (to : Home := .hand) :
    (s.payBackOne who id to).core ≤ s.core := by
  unfold State.payBackOne
  split
  · exact Nat.le_refl _
  · rename_i h
    have h1 := State.spend_core s who (n := 1) (Nat.one_le_iff_ne_zero.2 h)
    dsimp only
    generalize s.modifyPlayer who (·.spend 1) = t at h1 ⊢
    split
    · rename_i c hc
      have h2 := State.bounceSpellTrap_core t who c (List.mem_of_find?_eq_some hc) to
      have h3 : c.faceUp.toNat ≤ 1 := Bool.toNat_le _
      omega
    · have h2 := State.bounceMonster_core t who ‹Monster› to
      omega
    · omega

theorem State.payBack_core (s : State) (who : Side) (ids : List Nat) (to : Home := .hand) :
    (s.payBack who ids to).core ≤ s.core :=
  State.payBack_ind (P := fun t => t.core ≤ s.core) s who ids (Nat.le_refl _)
    (fun t id h => Nat.le_trans (t.payBackOne_core who id to) h) fun _ h => Nat.le_trans (State.mourn_core _) h

/-- 从手卡、场上、卡组里选的代价（`State.payPick`）：预算不会增加 -/
theorem State.payPick_core (s : State) (who : Side) (k : PickCost) (d : List Nat) :
    (s.payPick who k d).core ≤ s.core := by
  have h : (if (picksIn 0 d).isEmpty then s else s.payCost who 0 id (picksIn 0 d) k.how.gone).core ≤ s.core := by
    split
    · exact Nat.le_refl _
    · have := State.payCost_core_of s who 0 id (picksIn 0 d) (k := 0)
        (by have := potential_updateAt_le id 0 (fun m => Nat.le_refl _) (s.player who).monsters 0; omega) k.how.gone
      omega
  unfold State.payPick
  dsimp only
  split
  · exact s.payBack_core who _ _
  split
  · exact h
  · exact Nat.le_trans (State.mourn_core _) (Nat.le_trans (State.removeSpellTraps_core _ _ _ _ _) h)

/-- 作为代价解放怪兽、把场上的卡送去墓地（`State.payTributes`）：预算不会增加（离场的卡诱发的效果用的是它们留着的预算） -/
theorem State.payTributes_core (s : State) (who : Side) (c : Cost) (d : List Nat) :
    (s.payTributes who c d).core ≤ s.core := by
  cases c with
  | tribute n f a b =>
    have := State.payCost_core_of s who 0 id d (k := 0)
      (by have := potential_updateAt_le id 0 (fun m => Nat.le_refl _) (s.player who).monsters 0; omega)
      (if b then .sent else .released)
    simp only [State.payTributes]
    omega
  | sendST n f u m => exact Nat.le_trans (State.mourn_core _) (State.removeSpellTraps_core _ _ _ _ _)
  | pick k => exact s.payPick_core who k d
  | detach k => exact s.stripMats_core who d
  | _ => exact Nat.le_refl _

/-- 发动场地魔法时原来的那张送去墓地（`State.oust`）：预算不会增加 -/
theorem State.oust_core (s : State) (who : Side) (c : Card) : (s.oust who c).core ≤ s.core := by
  unfold State.oust
  split
  · exact State.dropSpellTraps_core _ _ _ _ _
  · exact Nat.le_refl _

/-- 支付代价不改变窗口 -/
theorem State.paid_window (s : State) (fromHand : Bool) (i : Nat) (c : Card) (d : List Nat) :
    (s.paid fromHand i c d).window = s.window := by
  have h := (State.payTributes_wc (s.modifyPlayer s.priority (·.payFor fromHand i c d))
    s.priority c.kind.cost d).1.trans (State.wc_modifyPlayer (State.SameWC.refl s)).1
  unfold State.paid State.oust
  split
  · exact (State.wc_dropSpellTraps (State.SameWC.refl _)).1.trans h
  · exact h

/-- 连锁上加一环：窗口还是原来的窗口（召唤之际的窗口留着的预算不变），没有窗口的话是发动的窗口 -/
theorem windowWeight_getD (w : Option Event) : windowWeight (some (w.getD .activation)) = windowWeight w := by
  cases w <;> rfl

/-- 墓地的卡离开之后连锁上各环的对象的位置变了，预算不变 -/
theorem Link.weight_leaveGrave (side : Side) (j : Nat) (l : Link) : (l.leaveGrave side j).weight = l.weight := by
  have h : (l.leaveGrave side j).riseRes = l.riseRes := by
    unfold Link.leaveGrave Link.riseRes
    cases l.rise <;> dsimp only [Option.map] <;> cases l.who == side <;> rfl
  have h2 : (l.leaveGrave side j).growth = l.growth := rfl
  have h3 : (l.leaveGrave side j).leaveRes = l.leaveRes := rfl
  have h4 : (l.leaveGrave side j).after = l.after := rfl
  have h5 : (l.leaveGrave side j).tail = l.tail := rfl
  simp only [Link.weight, h, h2, h3, h4, h5]

theorem chainWeight_leaveGrave (side : Side) (j : Nat) (ls : List Link) :
    chainWeight (ls.map (Link.leaveGrave side j)) = chainWeight ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [chainWeight, List.map_cons, List.sum_cons, Link.weight_leaveGrave] at ih ⊢
    rw [ih]

theorem chainWeight_leaveGraves (side : Side) (js : List Nat) (ls : List Link) :
    chainWeight (ls.map fun l => js.foldr (fun j l => l.leaveGrave side j) l) = chainWeight ls := by
  have h : ∀ l : Link, (js.foldr (fun j l => l.leaveGrave side j) l).weight = l.weight := by
    intro l
    induction js with
    | nil => rfl
    | cons j js ih => simp only [List.foldr_cons, Link.weight_leaveGrave, ih]
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [chainWeight, List.map_cons, List.sum_cons, h] at ih ⊢
    rw [ih]

/-- 从墓地除外的代价之后（`State.chainShift`），连锁的预算不变 -/
theorem State.chainShift_weight (s : State) (who : Side) (js : List Nat) :
    chainWeight (s.chainShift who js) = chainWeight s.chain :=
  chainWeight_leaveGraves who js s.chain

/-- 发动一张卡：卡离开原来的位置（手坑 -82，魔法陷阱卡 -86），支付代价（丢弃手卡的话至少 -82），
连锁多一环（+1 + `Effect.growth`：离开的卡、丢弃的手卡抵不过的话用掉 `Player.effectsLeft`，每次 -90，`Card.fee`），窗口最多 +2。
丢弃的手卡诱发的效果每个 +4，丢弃的卡每张 -82：丢弃了 `k ≥ 1` 张的话，减少的至少 `82 + 82 * k`，
增加的最多 `1 + 86 + 4 * k + 2` -/
theorem State.pushLink_budget (s : State) (fromHand : Bool) (i : Nat) (c : Card) (e : Effect)
    (r : Option Ref) (src : Option Nat) (d : List Nat)
    (hi : if fromHand then (s.player s.priority).hand[i]? = some c
      else ∃ x, (s.player s.priority).spellTraps[i]? = some x ∧ x.faceUp = false)
    (hok : c.kind.cost.ok ((s.player s.priority).leave fromHand i c) d = true)
    (hf : c.fee ≤ (s.player s.priority).effectsLeft)
    (hg : e.growth + Follow.tailOf c.follow + 4 + 4 * c.leaveRes ≤
      82 + 4 * (!c.isMonster).toNat + 82 * min 1 c.kind.cost.cards + 90 * c.fee)
    (hv : e.growth + Follow.tailOf c.follow + 4 * c.leaveRes ≤ 90 + 90 * c.fee) :
    (s.pushLink fromHand i c e r src d).budget < s.budget := by
  have hp := Player.payFor_weight (s.player s.priority) fromHand i c d hi hok hf
  have hp' := Player.payFor_weight_discarded (s.player s.priority) fromHand i c d hi hf
  have hw := State.windowBudget_le (s.pushLink fromHand i c e r src d)
  have h0' : (s.modifyPlayer s.priority (·.payFor fromHand i c d)).core + 82 + 4 * (!c.isMonster).toNat +
      82 * (c.kind.cost.discarded d ((s.player s.priority).leave fromHand i c)).length + 90 * c.fee ≤ s.core := by
    cases hs : s.priority <;> rw [hs] at hp' <;>
      simp only [State.core, State.modifyPlayer, State.player, State.battleBudget] at hp' ⊢ <;> omega
  have hfw : pendWeight (if c.sendCost then [] else discardFires s.priority false false
      (c.kind.cost.discarded d ((s.player s.priority).leave fromHand i c))) ≤
      4 * (c.kind.cost.discarded d ((s.player s.priority).leave fromHand i c)).length := by
    split
    · simp
    · exact discardFires_weight _ _ _ _
  have h0 : (s.modifyPlayer s.priority (·.payFor fromHand i c d)).core + 82 + 4 * (!c.isMonster).toNat +
      82 * min 1 c.kind.cost.cards + 90 * c.fee ≤ s.core := by
    cases hs : s.priority <;> rw [hs] at hp <;>
      simp only [State.core, State.modifyPlayer, State.player, State.battleBudget] at hp ⊢ <;> omega
  have h1 := Nat.le_trans (State.oust_core _ s.priority c)
    (State.payTributes_core (s.modifyPlayer s.priority (·.payFor fromHand i c d)) s.priority c.kind.cost d)
  have hgr := Cost.effectOf_growth c.kind.cost d.length (pickIdxs d (s.player s.priority).monsters)
    (c.tied d ((s.player s.priority).leave fromHand i c) e)
  rw [← Effect.bound_growth _ r, Card.tied_growth] at hgr
  have hpaid : s.paid fromHand i c d =
      ((s.modifyPlayer s.priority (·.payFor fromHand i c d)).payTributes s.priority c.kind.cost d).oust s.priority c :=
    rfl
  have hcore : (s.pushLink fromHand i c e r src d).core + pendWeight (s.paid fromHand i c d).pending =
      (s.paid fromHand i c d).core := by
    have hwin : windowWeight (some (s.window.getD .activation)) = windowWeight (s.paid fromHand i c d).window := by
      rw [State.paid_window]
      exact windowWeight_getD s.window
    unfold State.pushLink
    simp only [State.core, State.battleBudget, pendWeight_nil]
    omega
  have hf := pendWeight_filter_le ((s.paid fromHand i c d).pending ++ (if c.sendCost then [] else
    discardFires s.priority false false (c.kind.cost.discarded d ((s.player s.priority).leave fromHand i c))))
    (fun p => !p.misses)
  rw [pendWeight_append] at hf
  have hch : chainWeight (s.pushLink fromHand i c e r src d).chain =
      1 + ((c.kind.cost.effectOf d.length (pickIdxs d (s.player s.priority).monsters)
          (c.tied d ((s.player s.priority).leave fromHand i c) e)).bound r).growth +
        pendWeight (((s.paid fromHand i c d).pending ++ (if c.sendCost then [] else
          discardFires s.priority false false (c.kind.cost.discarded d ((s.player s.priority).leave fromHand i c)))).filter
          fun p => !p.misses) + 4 * c.leaveRes + Follow.tailOf c.follow + chainWeight s.chain := by
    have hsh := s.chainShift_weight s.priority (c.kind.cost.exiled d)
    unfold State.pushLink
    simp only [chainWeight] at hsh
    cases hm : c.isMonster
    · simp only [chainWeight, Link.weight, Link.growth, Link.riseRes, Link.leaveRes, Link.tail, List.map_cons,
        List.sum_cons, Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp only [chainWeight, Link.weight, Link.growth, Link.riseRes, Link.leaveRes, Link.tail, List.map_cons,
        List.sum_cons, ↓reduceIte, Card.leaveRes_monster hm] <;> omega
  rw [← hpaid] at h1
  have hb1 := Card.leaveRes_le c
  have ha1 := Bool.toNat_le (!c.isMonster)
  simp only [State.budget]
  omega

/-- 发动的卡：第 `i` 张手卡，或者魔法与陷阱区里盖放着的卡 -/
theorem State.source_spec {s : State} {fromHand : Bool} {i : Nat} {c : Card} {srcId : Option Nat}
    (h : s.source fromHand i = some (c, srcId)) :
    if fromHand then (s.player s.priority).hand[i]? = some c
    else ∃ x, (s.player s.priority).spellTraps[i]? = some x ∧ x.faceUp = false := by
  unfold State.source at h
  cases fromHand with
  | true =>
    simp only [↓reduceIte] at h ⊢
    cases hc : (s.player s.priority).hand[i]? with
    | none => simp [hc] at h
    | some c' =>
      simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hc : (s.player s.priority).spellTraps[i]? with
    | none => simp [hc] at h
    | some c' =>
      refine ⟨c', rfl, ?_⟩
      cases hf : c'.faceUp
      · rfl
      · simp [Option.filter, hc, hf] at h

theorem State.activateFrom_budget {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target}
    {d : List Nat} (h : s.activateFrom fromHand i t d = some x) : x.budget < s.budget := by
  unfold State.activateFrom at h
  split at h
  · contradiction
  · rename_i c srcId hsrc
    have hi := State.source_spec hsrc
    have hok := State.activateCard_cost h
    unfold State.activateCard at h
    split at h
    · contradiction
    · rename_i e t' he
      obtain ⟨e0, he0, rfl⟩ := State.pickEval_some he
      have hle := s.cardEval_growth fromHand i c d e0
      split at h
      · rename_i hcan
        split at h
        · contradiction
        · split at h
          · contradiction
          · simp only [Option.some.injEq] at h
            subst h
            have hfee : c.fee ≤ (s.player s.priority).effectsLeft := by
              simp only [State.canActivate, State.condOk, Bool.and_eq_true, decide_eq_true_eq] at hcan
              exact hcan.2.1.2.2.2
            have h0 := Card.pick_growth_leave he0
            refine State.pushLink_budget _ _ _ _ _ _ _ _ hi hok hfee (by omega) ?_
            have h1 := (c.feeOf_growth e0).2
            have h2 := Card.pick_fee he0
            omega
      · contradiction

/-- 起动效果的「1 回合 1 次」：发动时用掉留着的 4 -/
theorem IgnAbility.use_pot {g : IgnAbility} (m : Monster) (hg : m.spec.ignition = some g)
    (hu : (g.perCopy && m.onceUsed) = false) : (g.use m).pot + (if g.perCopy then 4 else 0) ≤ m.pot := by
  have hr : (g.use m).reserve = m.reserve := rfl
  have hi : (g.use m).onceReserve + (if g.perCopy then 4 else 0) ≤ m.onceReserve := by
    simp only [Monster.onceReserve, MonsterSpec.hasOnce, IgnAbility.use, hg]
    cases ho : g.perCopy <;> cases hu' : m.onceUsed <;> simp_all
  have ha : (g.use m).attacks = m.attacks := rfl
  have hs : ((g.use m).summoned || (g.use m).posChanged) = (m.summoned || m.posChanged) := rfl
  have hx : (g.use m).xyzMats = m.xyzMats := rfl
  simp only [Monster.pot, hs, hx, ha]
  omega

/-- 诱发即时效果的「1 回合 1 次」不留预算：潜力不变 -/
theorem QuickAbility.use_pot (q : QuickAbility) (m : Monster) : (q.use m).pot + 0 ≤ m.pot := Nat.le_refl _

theorem State.payCost_chain (s : State) (who : Side) (i : Nat) (use : Monster → Monster) (ts : List Nat)
    (why : Gone) : (s.payCost who i use ts why).chain = s.chain := (s.payCost_wc who i use ts why).2.1

/-- 作为怪兽的效果的代价，场上的魔法·陷阱卡离场（`State.dropSets`）：窗口、连锁、战斗不变 -/
theorem State.dropSets_wc (s : State) (who : Side) (ids : List Nat) (ban : Bool) :
    (s.dropSets who ids ban).SameWC s := by
  unfold State.dropSets
  split
  · exact State.SameWC.refl s
  · exact State.wc_mourn (State.wc_removeSpellTraps (State.SameWC.refl s))

/-- 预算不会增加（离场的卡诱发的效果用的是它们留着的预算） -/
theorem State.dropSets_core (s : State) (who : Side) (ids : List Nat) (ban : Bool) :
    (s.dropSets who ids ban).core ≤ s.core := by
  unfold State.dropSets
  split
  · exact Nat.le_refl _
  · exact Nat.le_trans (State.mourn_core _) (State.removeSpellTraps_core _ _ _ _ _)

/-- 支付怪兽的效果的代价（`State.payOut`）不改变窗口和连锁 -/
theorem State.payOut_wc (s : State) (who : Side) (i n : Nat) (use : Monster → Monster) (c : IgnCost) (ts : List Nat) :
    (s.payOut who i n use c ts).window = s.window ∧ (s.payOut who i n use c ts).chain = s.chain := by
  have h0 := State.payCost_wc (((s.modifyPlayer who (·.spend n)).modifyPlayer who (c.handCost.pay ts)).detachMats who i
    (c.detachIdxs ts)) who i use (c.tributeIdxs ts) c.why
  have h1 := State.dropSets_wc ((((s.modifyPlayer who (·.spend n)).modifyPlayer who (c.handCost.pay ts)).detachMats who
    i (c.detachIdxs ts)).payCost who i use (c.tributeIdxs ts) c.why) who
    ((pickIdxs (c.setIdxs ts) (s.player who).spellTraps).map (·.id)) (c.why == .exiled)
  refine ⟨h1.1.trans (h0.1.trans ?_), h1.2.1.trans (h0.2.1.trans ?_)⟩
  · unfold State.detachMats
    split <;> cases who <;> rfl
  · rw [State.detachMats_chain, State.modifyPlayer_chain', State.modifyPlayer_chain']

/-- 发动怪兽的效果、支付代价：用掉的 `Player.effectsLeft` 每次 -90，丢弃手卡（至少 -82），用掉「1 回合 1 次」（`k`），
取除的超量素材每个 -4，解放的怪兽离场（每只至少 -4），它们诱发的效果用的是它们留着的预算 -/
theorem State.payOut_core (s : State) (who : Side) (i n : Nat) (use : Monster → Monster) (c : IgnCost) (ts : List Nat)
    {m : Monster} {k : Nat} (hm : (s.player who).monsters[i]? = some m)
    (hf : (use (m.dropMats (c.detachIdxs ts))).pot + k ≤ (m.dropMats (c.detachIdxs ts)).pot)
    (hok : s.ignTributesOk i c ts who = true) (hl : n ≤ (s.player who).effectsLeft) :
    (s.payOut who i n use c ts).core + 90 * n + 4 * (pickIdxs (c.tributeIdxs ts)
        (updateAt use (updateAt (Monster.dropMats (c.detachIdxs ts)) (s.player who).monsters i) i)).length +
      4 * (pickIdxs (c.detachIdxs ts) m.xyzMats).length + k + 82 * min 1 c.handCost.cards ≤ s.core := by
  have hsp := State.spend_core s who (n := n) hl
  have hok' : (s.modifyPlayer who (·.spend n)).ignTributesOk i c ts who = true := by
    rw [← hok]; cases c <;> cases who <;> rfl
  unfold State.payOut
  refine Nat.le_trans (m := ((((s.modifyPlayer who (·.spend n)).modifyPlayer who (c.handCost.pay ts)).detachMats who
    i (c.detachIdxs ts)).payCost who i use (c.tributeIdxs ts) c.why).core + 90 * n + 4 * (pickIdxs (c.tributeIdxs ts)
        (updateAt use (updateAt (Monster.dropMats (c.detachIdxs ts)) (s.player who).monsters i) i)).length +
      4 * (pickIdxs (c.detachIdxs ts) m.xyzMats).length + k + 82 * min 1 c.handCost.cards) ?_ ?_
  · have := State.dropSets_core ((((s.modifyPlayer who (·.spend n)).modifyPlayer who (c.handCost.pay ts)).detachMats who
      i (c.detachIdxs ts)).payCost who i use (c.tributeIdxs ts) c.why) who
      ((pickIdxs (c.setIdxs ts) (s.player who).spellTraps).map (·.id)) (c.why == .exiled)
    omega
  rw [← State.spend_monsters s who n] at hm ⊢
  generalize s.modifyPlayer who (·.spend n) = s at hsp hok' hm ⊢
  have h0 := State.modifyPlayer_core_sub s who (c.handCost.pay ts) _ (IgnCost.handCost_weight hok')
  have hmon : ((s.modifyPlayer who (c.handCost.pay ts)).player who).monsters = (s.player who).monsters := by
    cases who <;> exact Cost.pay_monsters _ _ _
  generalize s.modifyPlayer who (c.handCost.pay ts) = s0 at h0 hmon ⊢
  have hm0 : (s0.player who).monsters[i]? = some m := by rw [hmon]; exact hm
  have hd := State.detachMats_core s0 who i (c.detachIdxs ts) hm0
  have hm' := State.detachMats_getElem s0 who i (c.detachIdxs ts) hm0
  have hp := State.payCost_core (s0.detachMats who i (c.detachIdxs ts)) who i use (c.tributeIdxs ts) hm' hf c.why
  rw [State.detachMats_monsters s0 who i (c.detachIdxs ts) hm0, hmon] at hp
  omega

/-- 发动怪兽的效果、支付代价：丢弃的手卡每张 -82，别的部分不会增加 -/
theorem State.payOut_core_discarded (s : State) (who : Side) (i n : Nat) (use : Monster → Monster) (c : IgnCost)
    (ts : List Nat) {m : Monster} {k : Nat} (hm : (s.player who).monsters[i]? = some m)
    (hf : (use (m.dropMats (c.detachIdxs ts))).pot + k ≤ (m.dropMats (c.detachIdxs ts)).pot)
    (hl : n ≤ (s.player who).effectsLeft) :
    (s.payOut who i n use c ts).core + 90 * n + 82 * (c.handCost.discarded ts (s.player who)).length ≤ s.core := by
  have hsp := State.spend_core s who (n := n) hl
  have hd' : c.handCost.discarded ts ((s.modifyPlayer who (·.spend n)).player who) =
      c.handCost.discarded ts (s.player who) := by cases c <;> cases who <;> rfl
  unfold State.payOut
  refine Nat.le_trans (m := ((((s.modifyPlayer who (·.spend n)).modifyPlayer who (c.handCost.pay ts)).detachMats who
    i (c.detachIdxs ts)).payCost who i use (c.tributeIdxs ts) c.why).core + 90 * n +
      82 * (c.handCost.discarded ts (s.player who)).length) ?_ ?_
  · have := State.dropSets_core ((((s.modifyPlayer who (·.spend n)).modifyPlayer who (c.handCost.pay ts)).detachMats who
      i (c.detachIdxs ts)).payCost who i use (c.tributeIdxs ts) c.why) who
      ((pickIdxs (c.setIdxs ts) (s.player who).spellTraps).map (·.id)) (c.why == .exiled)
    omega
  rw [← State.spend_monsters s who n] at hm
  rw [← hd']
  generalize s.modifyPlayer who (·.spend n) = s at hsp hm ⊢
  have h0 := State.modifyPlayer_core_sub s who (c.handCost.pay ts) _
    (Cost.pay_weight_discarded c.handCost ts (s.player who))
  have hmon : ((s.modifyPlayer who (c.handCost.pay ts)).player who).monsters = (s.player who).monsters := by
    cases who <;> exact Cost.pay_monsters _ _ _
  generalize s.modifyPlayer who (c.handCost.pay ts) = s0 at h0 hmon ⊢
  have hm0 : (s0.player who).monsters[i]? = some m := by rw [hmon]; exact hm
  have hd := State.detachMats_core s0 who i (c.detachIdxs ts) hm0
  have hm' := State.detachMats_getElem s0 who i (c.detachIdxs ts) hm0
  have hp := State.payCost_core (s0.detachMats who i (c.detachIdxs ts)) who i use (c.tributeIdxs ts) hm' hf c.why
  omega

/-- 支付诱发的效果的代价（`State.payOut`，`use` 是 `id`，这只怪兽在不在场上都可以）：丢弃的手卡每张 -82，别的部分不会增加 -/
theorem State.payOut_core_id (s : State) (who : Side) (i : Nat) (c : IgnCost) (ts : List Nat) :
    (s.payOut who i 0 id c ts).core + 82 * (c.handCost.discarded ts (s.player who)).length ≤ s.core := by
  have hsp := State.spend_core s who (n := 0) (Nat.zero_le _)
  have hd' : c.handCost.discarded ts ((s.modifyPlayer who (·.spend 0)).player who) =
      c.handCost.discarded ts (s.player who) := by cases c <;> cases who <;> rfl
  unfold State.payOut
  refine Nat.le_trans (m := ((((s.modifyPlayer who (·.spend 0)).modifyPlayer who (c.handCost.pay ts)).detachMats who
    i (c.detachIdxs ts)).payCost who i id (c.tributeIdxs ts) c.why).core +
      82 * (c.handCost.discarded ts (s.player who)).length) ?_ ?_
  · have := State.dropSets_core ((((s.modifyPlayer who (·.spend 0)).modifyPlayer who (c.handCost.pay ts)).detachMats who
      i (c.detachIdxs ts)).payCost who i id (c.tributeIdxs ts) c.why) who
      ((pickIdxs (c.setIdxs ts) (s.player who).spellTraps).map (·.id)) (c.why == .exiled)
    omega
  rw [← hd']
  generalize s.modifyPlayer who (·.spend 0) = s at hsp ⊢
  have h0 := State.modifyPlayer_core_sub s who (c.handCost.pay ts) _
    (Cost.pay_weight_discarded c.handCost ts (s.player who))
  generalize s.modifyPlayer who (c.handCost.pay ts) = s0 at h0 ⊢
  have hd : (s0.detachMats who i (c.detachIdxs ts)).core ≤ s0.core := by
    cases hm : (s0.player who).monsters[i]? with
    | none => simp [State.detachMats, hm]
    | some m =>
      have := State.detachMats_core s0 who i (c.detachIdxs ts) hm
      omega
  generalize s0.detachMats who i (c.detachIdxs ts) = s1 at hd ⊢
  have hp := State.payCost_core_of s1 who i id (c.tributeIdxs ts) (k := 0)
    (by have := potential_updateAt_le id 0 (fun m => Nat.le_refl _) (s1.player who).monsters i; omega) c.why
  omega

/-- 支付怪兽的效果的代价（`State.payAct`）不改变窗口和连锁 -/
theorem State.payAct_wc (s : State) (who : Side) (i n : Nat) (use : Monster → Monster) (c : IgnCost) (ts : List Nat) :
    (s.payAct who i n use c ts).window = s.window ∧ (s.payAct who i n use c ts).chain = s.chain := by
  have h1 := State.payBack_wc (s.payOut who i n use c ts) who (c.backIds ts (s.player who)) c.home
  have h2 := s.payOut_wc who i n use c ts
  exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2⟩

/-- 发动怪兽的效果、支付代价：和 `State.payOut_core` 一样，回到手卡的卡用掉的 `Player.effectsLeft` 抵得过 -/
theorem State.payAct_core (s : State) (who : Side) (i n : Nat) (use : Monster → Monster) (c : IgnCost) (ts : List Nat)
    {m : Monster} {k : Nat} (hm : (s.player who).monsters[i]? = some m)
    (hf : (use (m.dropMats (c.detachIdxs ts))).pot + k ≤ (m.dropMats (c.detachIdxs ts)).pot)
    (hok : s.ignTributesOk i c ts who = true) (hl : n ≤ (s.player who).effectsLeft) :
    (s.payAct who i n use c ts).core + 90 * n + 4 * (pickIdxs (c.tributeIdxs ts)
        (updateAt use (updateAt (Monster.dropMats (c.detachIdxs ts)) (s.player who).monsters i) i)).length +
      4 * (pickIdxs (c.detachIdxs ts) m.xyzMats).length + k + 82 * min 1 c.handCost.cards ≤ s.core := by
  have h1 := State.payOut_core s who i n use c ts hm hf hok hl
  have h2 : (s.payAct who i n use c ts).core ≤ (s.payOut who i n use c ts).core := State.payBack_core _ _ _ _
  omega

/-- 发动怪兽的效果、支付代价：丢弃的手卡每张 -82，别的部分不会增加 -/
theorem State.payAct_core_discarded (s : State) (who : Side) (i n : Nat) (use : Monster → Monster) (c : IgnCost)
    (ts : List Nat) {m : Monster} {k : Nat} (hm : (s.player who).monsters[i]? = some m)
    (hf : (use (m.dropMats (c.detachIdxs ts))).pot + k ≤ (m.dropMats (c.detachIdxs ts)).pot)
    (hl : n ≤ (s.player who).effectsLeft) :
    (s.payAct who i n use c ts).core + 90 * n + 82 * (c.handCost.discarded ts (s.player who)).length ≤ s.core := by
  have h1 := State.payOut_core_discarded s who i n use c ts hm hf hl
  have h2 : (s.payAct who i n use c ts).core ≤ (s.payOut who i n use c ts).core := State.payBack_core _ _ _ _
  omega

/-- 支付诱发的效果的代价（`State.payAct`，`use` 是 `id`，这只怪兽在不在场上都可以）：丢弃的手卡每张 -82，别的部分不会增加 -/
theorem State.payAct_core_id (s : State) (who : Side) (i : Nat) (c : IgnCost) (ts : List Nat) :
    (s.payAct who i 0 id c ts).core + 82 * (c.handCost.discarded ts (s.player who)).length ≤ s.core := by
  have h1 := State.payOut_core_id s who i c ts
  have h2 : (s.payAct who i 0 id c ts).core ≤ (s.payOut who i 0 id c ts).core := State.payBack_core _ _ _ _
  omega

/-- **支付诱发的效果的代价**（`State.payFee`）：代价诱发的效果（`State.feeFires`）用的是解放的怪兽、丢弃的手卡留着的预算 -/
theorem State.payFee_core (s : State) (q : Pend) (cs : List Nat) (rest : List Pend) :
    ({ s.payFee q cs with pending := rest } : State).core + pendWeight (s.feeFires q cs) + pendWeight s.pending ≤
      s.core + pendWeight rest := by
  have hset : ∀ (u : State) (xs : List Pend), ({ u with pending := xs } : State).core + pendWeight u.pending =
      u.core + pendWeight xs := by
    intro u xs
    simp only [State.core, State.battleBudget]
    omega
  unfold State.payFee State.feeFires
  split
  · have := hset s rest
    simp only [pendWeight_nil]
    omega
  · rename_i hf
    unfold State.payFee
    rw [ite_eq_right hf]
    have h1 := State.payAct_core_id ({ s with pending := [] } : State) q.who (s.seat q) q.cost cs
    have h2 := hset s []
    have h3 : ({ s with pending := [] } : State).player q.who = s.player q.who := by cases q.who <;> rfl
    rw [h3] at h1
    generalize ({ s with pending := [] } : State).payAct q.who (s.seat q) 0 id q.cost cs = u at h1 ⊢
    have h4 := hset u rest
    have h5 := pendWeight_filter_le (u.pending ++ discardFires q.who false false
      (q.cost.handCost.discarded cs (s.player q.who))) fun p => !p.misses
    rw [pendWeight_append] at h5
    have h6 := discardFires_weight q.who false false (q.cost.handCost.discarded cs (s.player q.who))
    simp only [pendWeight_nil] at h2
    dsimp only
    omega

/-- 处理一个诱发了的效果：少了一个（-4），会让局面变大的用掉 `Player.effectsLeft`（每次 -90，`Pend.units`），
连锁最多多一环（+1，加上结算时最多增加的，每次 86，把自己特殊召唤的 82），窗口重新开始（最多 +2） -/
theorem State.pendStep_budget {s x : State} {p : Pend} {ps : List Pend} {a : Action}
    (hp : s.pending = p :: ps) (h : s.pendStep p ps a = some x) : x.budget < s.budget := by
  have hs : s.budget = s.core + chainWeight s.chain := by
    simp [State.budget, State.windowBudget, hp]
    split <;> simp
  have hcore : s.core = s.me.weight + s.opp.weight + 3 * s.phase.rank + s.battleBudget + pendWeight (p :: ps) +
      windowWeight s.window := by
    simp only [State.core, hp]
  have hafter : ∀ t : State, t.afterPend.budget ≤ t.core + chainWeight t.chain + 2 := by
    intro t
    have := State.windowBudget_le t.afterPend
    have hc : t.afterPend.core = t.core := by unfold State.afterPend; split <;> rfl
    have hch : t.afterPend.chain = t.chain := by unfold State.afterPend; split <;> rfl
    rw [State.budget_def, hc, hch]
    omega
  cases a with
  | trigger k t cs =>
    simp only [State.pendStep] at h
    split at h
    · rename_i q hq
      have he := pendWeight_eraseIdx hq
      have hq4 : q.weight = 4 := rfl
      split at h
      · split at h
        · rename_i r hr
          simp only [Option.some.injEq] at h
          subst h
          refine Nat.lt_of_le_of_lt (hafter _) ?_
          have hsp := State.payPend_core ({ s.payFee q cs with pending := (p :: ps).eraseIdx k } : State) q (by
            have := State.trigRef_units hr
            cases hw : q.who <;> rw [hw] at this <;> exact this)
          have hfe := State.payFee_core s q cs ((p :: ps).eraseIdx k)
          rw [hp] at hfe
          have hg := Effect.growth_units q.effect.toEffect
          have h1 : ∀ (t : State) (ls : List Link) (us : List (Side × String × Ability)),
              ({ t.modifyPlayer q.who (·.payPend q) with
                  pending := (p :: ps).eraseIdx k, chain := ls, used := us } : State).core =
                (({ t with pending := (p :: ps).eraseIdx k } : State).modifyPlayer q.who (·.payPend q)).core := by
            intro t ls us
            cases q.who <;> rfl
          have htl := Follow.tail_units q.follow
          have hu : q.effect.toEffect.growth + 82 * q.rise.isSome.toNat + Follow.tailOf q.follow ≤
              90 * q.units := by
            simp only [Pend.units, TrigEffect.units]
            omega
          have h2 : ∀ (X : Nat) (l : Link), l.weight = 1 + q.effect.toEffect.growth + 82 * q.rise.isSome.toNat +
                Follow.tailOf q.follow + pendWeight (s.feeFires q cs) →
              X = (({ s.payFee q cs with pending := (p :: ps).eraseIdx k } : State).modifyPlayer q.who
                (·.payPend q)).core →
              X + chainWeight (l :: s.chainShift q.who (q.cost.handCost.exiled cs)) + 2 < s.budget := by
            intro X l hl hX
            have hsh := s.chainShift_weight q.who (q.cost.handCost.exiled cs)
            simp only [chainWeight, List.map_cons, List.sum_cons] at hs hsh ⊢
            omega
          exact h2 _ _
            (by cases q.rise <;> simp [Link.weight, Link.leaveRes, Link.riseRes, Link.growth, Link.tail] <;> omega)
            (h1 _ _ _)
        · contradiction
      · contradiction
    · contradiction
  | pass =>
    simp only [State.pendStep] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      refine Nat.lt_of_le_of_lt (hafter _) ?_
      have : p.weight = 4 := rfl
      simp only [State.core, State.battleBudget, pendWeight_cons] at hcore hs ⊢
      omega
    · contradiction
  | _ => simp [State.pendStep] at h

/-- 誓约不影响预算 -/
theorem State.payIgn_core_eq (s : State) (i : Nat) (g : IgnAbility) (ts : List Nat) :
    (s.payIgn i g ts).core = (s.payAct .mine i g.units g.use g.cost ts).core :=
  State.modifyPlayer_core_eq _ _ (·.swearOath g.oath) (fun _ => rfl)

/-- 起动效果的代价里有解放或者取除超量素材的话，至少解放 1 只（`L` 是支付代价时的怪兽区），或者至少取除 1 个 -/
theorem State.ignCost_pos {s : State} {who : Side} {i : Nat} {c : IgnCost} {ts : List Nat} {m : Monster}
    (L : List Monster) (hm : (s.player who).monsters[i]? = some m) (hL : L.length = (s.player who).monsters.length)
    (h : s.ignTributesOk i c ts who = true) (hc : (c.tributes || c.detaches) = true) :
    0 < (pickIdxs (c.tributeIdxs ts) L).length + (pickIdxs (c.detachIdxs ts) m.xyzMats).length := by
  have hi := lt_length_of_getElem? hm
  cases c with
  | none => simp [IgnCost.tributes, IgnCost.detaches] at hc
  | self b b' =>
    simp only [State.ignTributesOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, -⟩ := h
    have := pickIdxs_pos (List.mem_singleton_self i) L 0 (Nat.zero_le _) (by omega)
    simp only [IgnCost.tributeIdxs]
    omega
  | pair f ban =>
    simp only [State.ignTributesOk, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    have := pickIdxs_pos h.1.1.2 L 0 (Nat.zero_le _) (by omega)
    simp only [IgnCost.tributeIdxs]
    omega
  | tribute n f b =>
    simp only [State.ignTributesOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
    simp only [IgnCost.tributes, IgnCost.detaches, Bool.or_false, decide_eq_true_eq] at hc
    cases ts with
    | nil => simp at h; omega
    | cons j rest =>
      have := pickIdxs_pos (List.mem_cons_self (a := j) (l := rest)) L 0 (Nat.zero_le _)
        (by have := h.1.1.1.1.2 j List.mem_cons_self; omega)
      simp only [IgnCost.tributeIdxs]
      omega
  | detach n =>
    simp only [State.ignTributesOk, hm, Monster.detachOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    simp only [IgnCost.tributes, IgnCost.detaches, Bool.false_or, decide_eq_true_eq] at hc
    cases ts with
    | nil => simp at h; omega
    | cons j rest =>
      have := pickIdxs_pos (List.mem_cons_self (a := j) (l := rest)) m.xyzMats 0 (Nat.zero_le _)
        (by have := h.1.2 j List.mem_cons_self; simpa using this)
      simp only [IgnCost.detachIdxs]
      omega
  | discard n f | payLP n | bottom n f | banish n f | pick k => simp [IgnCost.tributes, IgnCost.detaches] at hc

/-- 发动起动效果：用掉「1 回合 1 次」、至少解放 1 只怪兽、至少取除 1 个超量素材或者至少丢弃 1 张手卡（至少 -4），加入连锁（+1，
解放的怪兽诱发的效果从 `pending` 搬到这一环上；丢弃的手卡诱发的效果每个 +4，丢弃的卡每张 -82），打开窗口（+2） -/
theorem State.ignite_budget {s x : State} {i : Nat} {ts : List Nat} {t : Option Target}
    (hw : s.window = none) (h : s.ignite i ts t = some x) : x.budget < s.budget := by
  rw [State.open_budget hw]
  unfold State.ignite at h
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    cases hg : m.spec.ignition with
    | none => simp [hg] at h
    | some g =>
      rw [hg] at h
      simp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        split at h
        · split at h
          · rename_i r hr
            simp only [Option.some.injEq] at h
            subst h
            have huse := IgnAbility.use_pot (m.dropMats (g.cost.detachIdxs ts)) hg hok.1.1.1.1.1.2
            have hun' : g.units ≤ s.me.effectsLeft := by simpa using hok.1.1.1.1.1.1.2
            have hp := State.payAct_core s .mine i g.units g.use g.cost ts hm huse hok.1.2 hun'
            have hp2 := State.payAct_core_discarded s .mine i g.units g.use g.cost ts hm huse hun'
            rw [← State.payIgn_core_eq] at hp hp2
            simp only [State.player] at hp hp2
            have hfw : pendWeight (if g.send then [] else discardFires .mine false false
                (g.cost.handCost.discarded ts s.me)) ≤ 4 * (g.cost.handCost.discarded ts s.me).length := by
              split
              · simp
              · exact discardFires_weight _ _ _ _
            have hpos : 4 ≤ 90 * (!g.bounded).toNat + 4 * (pickIdxs (g.cost.tributeIdxs ts)
                (updateAt g.use (updateAt (Monster.dropMats (g.cost.detachIdxs ts)) s.me.monsters i) i)).length +
                4 * (pickIdxs (g.cost.detachIdxs ts) m.xyzMats).length + (if g.perCopy then 4 else 0) +
                82 * min 1 g.cost.handCost.cards := by
              cases hb : g.bounded
              · simp only [Bool.not_false, Bool.toNat_true]
                omega
              simp only [IgnAbility.bounded, Bool.or_eq_true] at hb
              have hL : (updateAt g.use (updateAt (Monster.dropMats (g.cost.detachIdxs ts)) s.me.monsters i) i).length =
                  s.me.monsters.length := by rw [length_updateAt, length_updateAt]
              rcases hb with ((ho | hc) | hc) | hd
              · simp only [ho, ↓reduceIte]
                omega
              · have := State.ignCost_pos (who := .mine) _ hm hL hok.1.2 (by simp [hc])
                omega
              · have := State.ignCost_pos (who := .mine) _ hm hL hok.1.2 (by simp [hc])
                omega
              · have : 1 ≤ min 1 g.cost.handCost.cards := by
                  generalize g.cost = c at hd
                  cases c <;> simp_all [IgnCost.discards, IgnCost.handCost, Cost.cards] <;> omega
                omega
            have hch : (s.payIgn i g ts).chain = s.chain :=
              (State.modifyPlayer_chain' _ _ _).trans (State.payAct_wc ..).2
            have hes := s.ignEval_growth m g ts
            have hun : g.units = g.effect.units + (!g.bounded).toNat + Follow.unitsOf g.follow := rfl
            have htl := Follow.tail_units g.follow
            generalize s.payIgn i g ts = s3 at hp hp2 hch ⊢
            have h0 : windowWeight (some Event.activation) = 0 := rfl
            have hf := pendWeight_filter_le (s3.pending ++ (if g.send then [] else discardFires .mine false false
                (g.cost.handCost.discarded ts s.me))) (fun p => !p.misses)
            rw [pendWeight_append] at hf
            have hwb : (if (([] : List Pend).isEmpty && s3.resolving.isNone) = true then
                (if ((0 : Nat) == 0) = true then 2 else 1) else 0) ≤ 2 := by
              split <;> simp
            simp only [State.budget, State.windowBudget, State.core, State.battleBudget, chainWeight, List.map_cons,
              List.sum_cons, Link.weight, Link.leaveRes, Link.riseRes, Link.growth, Link.tail, Nat.add_zero,
              pendWeight_nil, hch] at hp hp2 ⊢
            omega
          · contradiction
        · contradiction
      · contradiction

/-- 发动诱发即时效果：用掉「1 回合 1 次」（-4）、至少解放 1 只怪兽、至少取除 1 个超量素材或者至少丢弃 1 张手卡（至少 -4，
解放的怪兽诱发的效果用的是它们留着的预算，搬到这一环上；丢弃的手卡诱发的效果每个 +4，丢弃的卡每张 -82），
会让局面变大的用掉 `Player.effectsLeft`（每次 -90），加入连锁（+1，加上结算时最多增加的，每次 86），
窗口重新开始（最多 +2） -/
theorem State.quickEffect_budget {s x : State} {i : Nat} {t : Option Target} {ts : List Nat}
    (h : s.quickEffect i t ts = some x) : x.budget < s.budget := by
  unfold State.quickEffect at h
  dsimp only at h
  cases hm : (s.player s.priority).monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    cases hq : m.spec.quick with
    | none => simp [hq] at h
    | some q =>
      rw [hq] at h
      simp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hqok⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hcok, _⟩ := hok
        simp only [decide_eq_true_eq] at hqok
        split at h
        · split at h
          · rename_i r hr
            simp only [Option.some.injEq] at h
            subst h
            have huse := q.use_pot (m.dropMats (q.cost.detachIdxs ts))
            have hp := State.payAct_core s s.priority i q.units q.use q.cost ts hm huse hcok hqok
            have hp2 := State.payAct_core_discarded s s.priority i q.units q.use q.cost ts hm huse hqok
            rw [show s.payAct s.priority i q.units q.use q.cost ts = s.payQuick s.priority i q ts from rfl] at hp hp2
            have hfw : pendWeight (if q.send then [] else discardFires s.priority false false
                (q.cost.handCost.discarded ts (s.player s.priority))) ≤
                4 * (q.cost.handCost.discarded ts (s.player s.priority)).length := by
              split
              · simp
              · exact discardFires_weight _ _ _ _
            have hpos : 4 ≤ 90 * (!q.bounded).toNat + 4 * (pickIdxs (q.cost.tributeIdxs ts)
                (updateAt q.use (updateAt (Monster.dropMats (q.cost.detachIdxs ts))
                  (s.player s.priority).monsters i) i)).length +
                4 * (pickIdxs (q.cost.detachIdxs ts) m.xyzMats).length + 82 * min 1 q.cost.handCost.cards := by
              cases hb : q.bounded
              · simp only [Bool.not_false, Bool.toNat_true]
                omega
              simp only [QuickAbility.bounded, Bool.or_eq_true] at hb
              have hL : (updateAt q.use (updateAt (Monster.dropMats (q.cost.detachIdxs ts))
                  (s.player s.priority).monsters i) i).length = (s.player s.priority).monsters.length := by
                rw [length_updateAt, length_updateAt]
              rcases hb with (hc | hc) | hd
              · have := State.ignCost_pos _ hm hL hcok (by simp [hc])
                omega
              · have := State.ignCost_pos _ hm hL hcok (by simp [hc])
                omega
              · have : 1 ≤ min 1 q.cost.handCost.cards := by
                  generalize q.cost = c at hd
                  cases c <;> simp_all [IgnCost.discards, IgnCost.handCost, Cost.cards] <;> omega
                omega
            have hg := Nat.le_trans (s.quickEval_growth s.priority q ts) (Effect.growth_units q.effect)
            rw [← Effect.named_growth (s.quickEval s.priority q ts) (some m.id), ← Effect.bound_growth _ r] at hg
            have hun : q.units = q.effect.units + (!q.bounded).toNat + Follow.unitsOf q.follow := rfl
            have htl := Follow.tail_units q.follow
            have hch : (s.payQuick s.priority i q ts).chain = s.chain := (State.payAct_wc ..).2
            have hwb0 : 0 ≤ s.windowBudget := Nat.zero_le _
            have hwin : windowWeight (some (s.window.getD .activation)) =
                windowWeight (s.payQuick s.priority i q ts).window := by
              rw [show (s.payQuick s.priority i q ts).window = s.window from (State.payAct_wc ..).1]
              exact windowWeight_getD s.window
            have hsh := (s.payQuick s.priority i q ts).chainShift_weight s.priority (q.cost.handCost.exiled ts)
            generalize s.payQuick s.priority i q ts = s3 at hp hp2 hch hwin hsh ⊢
            have hfl := pendWeight_filter_le (s3.pending ++ (if q.send then [] else discardFires s.priority false false
                (q.cost.handCost.discarded ts (s.player s.priority)))) (fun p => !p.misses)
            rw [pendWeight_append] at hfl
            have hwb : (if (([] : List Pend).isEmpty && s3.resolving.isNone) = true then
                (if ((0 : Nat) == 0) = true then 2 else 1) else 0) ≤ 2 := by
              split <;> simp
            simp only [State.budget, State.windowBudget, State.core, State.battleBudget, chainWeight, List.map_cons,
              List.sum_cons, Link.weight, Link.leaveRes, Link.riseRes, Link.growth, Link.tail,
              Nat.add_zero, pendWeight_nil, hch] at hp hp2 hsh ⊢
            omega
          · contradiction
        · contradiction
      · contradiction

/-- 额外卡组的怪兽、召唤规则特殊召唤的怪兽上场（`s3` 是它已经在场上的局面，也可以又记下了素材的卡诱发的效果：
`State.notice`），然后打开召唤之际的窗口或者召唤成功的响应窗口 -/
theorem State.extraTail_budget_add {how : SpHow} {s s0 s1 s2 s3 : State} {m : Monster} {n k : Nat} {ev : Event}
    {b : Bool} {ids : List Nat} {kind : SumKind} {ps : List Pend} (hm : m.summoned = true) (hp : m.pos ≠ .faceDown)
    (h1 : s1.core + 82 + 4 * k ≤ s.core)
    (h2 : s2.core + 4 * m.xyzMats.length + pendWeight ps ≤ s1.core + 4 * k)
    (hs3 : s3.core ≤ ({ s2.modifyPlayer .mine fun p =>
            { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] } with
            nextId := n } : State).core)
    (hc3 : s3.chain = s2.chain) (hw3 : s3.window = s2.window)
    (hch : s2.chain = s.chain) (hw2 : s2.window = none) (hev : windowWeight (some ev) = 0 := by rfl) :
    (if b then s0.beginSummon s3 ids kind (ps ++ m.fires .mine (.specialSummon how))
      else (s3.addPending (ps ++ m.fires .mine (.specialSummon how))).openWindow ev).budget <
              s.core + chainWeight s.chain := by
  have hps : pendWeight (ps ++ m.fires .mine (.specialSummon how)) =
      pendWeight ps + pendWeight (m.fires .mine (.specialSummon how)) := pendWeight_append _ _
  have h3 : (s2.modifyPlayer .mine fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] }).core +
      pendWeight (m.fires .mine (.specialSummon how)) ≤ s2.core + 78 + 4 * m.xyzMats.length := by
    have := State.addSpecial_core_eq (how := how) s2 .mine m
    have := m.spSummon_pot (how := how) .mine hm hp
    omega
  have h4 : ({ s2.modifyPlayer .mine fun p =>
          { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] } with
          nextId := n } : State).core +
          pendWeight (m.fires .mine (.specialSummon how)) ≤ s2.core + 78 + 4 * m.xyzMats.length := by
    rw [State.core_nextId_eq]
    exact h3
  have hc : s3.chain = s.chain := hc3.trans hch
  split
  · have := State.beginSummon_budget s0 s3 ids kind (ps ++ m.fires .mine (.specialSummon how)) (hw3.trans hw2)
    rw [hc] at this
    omega
  · have := State.openWindow_budget (s3.addPending (ps ++ m.fires .mine (.specialSummon how))) ev hev
    have hc' : (s3.addPending (ps ++ m.fires .mine (.specialSummon how))).chain = s.chain := hc
    rw [hc', State.addPending_core] at this
    omega

theorem State.extraTail_budget {how : SpHow} {s s0 s1 s2 : State} {m : Monster} {n k : Nat} {ev : Event}
    {b : Bool} {ids : List Nat} {kind : SumKind} (hm : m.summoned = true) (hp : m.pos ≠ .faceDown)
    (h1 : s1.core + 82 + 4 * k ≤ s.core) (h2 : s2.core + 4 * m.xyzMats.length ≤ s1.core + 4 * k)
    (hch : s2.chain = s.chain) (hw2 : s2.window = none) (hev : windowWeight (some ev) = 0 := by rfl) :
    (if b then s0.beginSummon ({ s2.modifyPlayer .mine fun p =>
            { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] } with
            nextId := n } : State)
            ids kind (m.fires .mine (.specialSummon how))
      else (({ s2.modifyPlayer .mine fun p =>
              { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, how⟩] } with
              nextId := n } : State).addPending
              (m.fires .mine (.specialSummon how))).openWindow ev).budget <
              s.core + chainWeight s.chain :=
  State.extraTail_budget_add (ps := []) hm hp h1 (by simpa [pendWeight] using h2) (Nat.le_refl _) rfl rfl hch hw2 hev

/-- 场上的卡、送去墓地的卡的效果诱发（`State.notice`）：连锁和窗口不变 -/
theorem State.notice_wc (s : State) (hs : List Happening) :
    (s.notice hs).chain = s.chain ∧ (s.notice hs).window = s.window := by
  refine State.notice_ind (P := fun t => t.chain = s.chain ∧ t.window = s.window) s hs ⟨rfl, rfl⟩ fun t p h => ?_
  unfold State.noticeOne
  split
  · exact h
  · cases hw : p.who <;> exact h

/-- 同调、超量、连接召唤：怪兽离开额外卡组（-82），作为素材离场的怪兽每只至少 4，它们诱发的效果不超过它们留着的预算，
召唤的怪兽最多 +78（超量怪兽再加上超量素材每个 4，就是作为素材离场的怪兽的 4），响应窗口 +2 -/
theorem State.extraSummon_budget {s x : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone}
    (hw : s.window = none) (h : s.extraSummon i ts d z = some x) : x.budget < s.budget := by
  rw [State.open_budget hw]
  unfold State.extraSummon at h
  split at h
  · split at h
    · rename_i c hc
      split at h
      · rename_i spec hk
        split at h
        · rename_i k hx
          dsimp only at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            have hi := List.length_eraseIdx_of_lt (lt_length_of_getElem? hc)
            have hi' := lt_length_of_getElem? hc
            obtain ⟨-, -, -, hmp, -, hmx, hms, -⟩ := s.newExtra_facts c spec k d z ts
            generalize s.newExtra c spec k d z ts = m at hmp hmx hms ⊢
            have hp := potential_extraMats k m ts s.me.monsters
            have hme : (s.markOver c spec (pickIdxs ts s.me.monsters)).me = s.me := State.markOver_player _ _ _ _ .mine
            let s1 := (s.markOver c spec (pickIdxs ts s.me.monsters)).modifyPlayer .mine fun p =>
              { p with extra := p.extra.eraseIdx i, monsters := dropIdxs ts p.monsters }
            obtain ⟨n, hn⟩ : ∃ n, pendWeight (k.matFires (pickIdxs ts s.me.monsters) m) = 4 * n := by
              cases k with
              | synchro => exact ⟨_, pendWeight_matFires ..⟩
              | link => exact ⟨_, pendWeight_matFires ..⟩
              | fusion => exact ⟨0, rfl⟩
              | xyz => exact ⟨0, rfl⟩
            have h1 : s1.core + 82 + 4 * (m.xyzMats.length +
                ((pickIdxs ts s.me.monsters).flatMap fun m => m.fires .mine (.toGrave (m.gone false .material))).length
                + n) ≤ s.core := by
              have h0 := State.markOver_core s c spec (pickIdxs ts s.me.monsters)
              have hm : m.xyzMats.length = (k.layers (pickIdxs ts s.me.monsters)).length := by rw [hmx]
              simp only [s1, State.core, State.modifyPlayer, Player.weight, State.battleBudget, hme] at h0 ⊢
              omega
            refine State.extraTail_budget_add hms (hmp ▸ Position.ite_ne_faceDown d) h1 ?_ (State.notice_core _ _)
              (State.notice_wc _ _).1 (State.notice_wc _ _).2 ?_ ?_
            · have hD := State.detach_core (s1.releaseWith ((pickIdxs ts s.me.monsters).map Monster.id) true s.auraOff)
                (SetCard.attachedTo ((pickIdxs ts s.me.monsters).map Monster.id))
              have hT := State.toGrave_core (s1.releaseWith ((pickIdxs ts s.me.monsters).map Monster.id) true s.auraOff)
                .mine (pickIdxs ts s.me.monsters) false false .material
              simp only [Bool.false_eq_true, ↓reduceIte, State.releaseWith_core] at hT hD
              have hT' := State.core_missTiming (Nat.le_trans (State.mourn_core _) (State.core_detach
                (pred := SetCard.attachedTo ((pickIdxs ts s.me.monsters).map Monster.id)) (Nat.le_of_eq hT)))
              change _ + _ + pendWeight (k.matFires (pickIdxs ts s.me.monsters) m) ≤ _
              rw [hn]
              have hm : (k.layers (pickIdxs ts s.me.monsters)).length = m.xyzMats.length := by rw [hmx]
              simp only [s1] at hD hT hT' ⊢
              cases k <;> dsimp only <;> omega
            · have hc1 : s1.chain = s.chain := State.markOver_chain s c spec _
              split
              · exact hc1
              · exact (State.mourn_chain _).trans hc1
            · have hw1 : s1.window = none := (State.markOver_window s c spec _).trans hw
              split
              · exact hw1
              · exact (State.wc_mourn (State.SameWC.refl _)).1.trans hw1
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem Card.pendMonster_pos (c : Card) (d : Bool) (z : Zone) (id : Nat) (o : Birth := .hand) :
    (c.pendMonster d z id o).pos ≠ .faceDown := by
  simp only [Card.pendMonster, Card.toMonster]
  split <;> exact Position.ite_ne_faceDown d

/-- 灵摆召唤、召唤规则特殊召唤的怪兽：最多 +78（包括它特殊召唤成功时诱发的效果） -/
theorem Card.pendMonster_pot {how : SpHow} {o : Birth} (c : Card) (d : Bool) (z : Zone) (id : Nat) (side : Side) :
    (c.pendMonster d z id o).pot + pendWeight ((c.pendMonster d z id o).fires side (.specialSummon how)) ≤ 78 := by
  have h := Monster.spSummon_pot (how := how) (c.pendMonster d z id o) side rfl (c.pendMonster_pos d z id o)
  have hx : (c.pendMonster d z id o).xyzMats = [] := by
    simp only [Card.pendMonster, Card.toMonster]
    split <;> rfl
  rw [hx] at h
  simpa using h

theorem Card.pendMonsters_pot {how : SpHow} {o : Birth} (side : Side) : ∀ (l : List (Card × Bool × Zone)) (n : Nat),
    potential (Card.pendMonsters l n o) +
      pendWeight ((Card.pendMonsters l n o).flatMap (·.fires side (.specialSummon how))) ≤ 78 * l.length
  | [], _ => by simp [Card.pendMonsters, potential, pendWeight]
  | (c, d, z) :: xs, n => by
    have := Card.pendMonsters_pot (how := how) (o := o) side xs (n + 1)
    have := c.pendMonster_pot (how := how) (o := o) d z n side
    simp only [Card.pendMonsters, potential_cons, List.length_cons, List.flatMap_cons, pendWeight_append]
    omega

/-- 灵摆召唤：手卡的怪兽离开手卡（每只 -82），用掉灵摆召唤留着的 82，召唤的怪兽每只最多 +78（额外卡组的最多 1 只，
合计至少 1 只），响应窗口 +2 -/
theorem State.pendulum_budget {s x : State} {hs : List (Nat × Bool)} {up : Option (Nat × Bool × Zone)}
    (hw : s.window = none) (h : s.pendulum hs up = some x) : x.budget < s.budget := by
  rw [State.open_budget hw]
  unfold State.pendulum at h
  split at h
  · contradiction
  · rename_i lo hi hr
    split at h
    · contradiction
    · rename_i ex hex
      dsimp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨-, hps⟩, hinc⟩, hall⟩, -⟩, hne⟩, -⟩ := hok
        simp only [Option.some.injEq] at h
        subst h
        have hex1 : ex.length ≤ 1 ∧ 1 ≤ ex.length + hs.length := by
          cases up with
          | none =>
            simp only [State.pendExtra, Option.some.injEq] at hex
            subst hex
            cases hs with
            | nil => simp at hne
            | cons _ _ => simp
          | some u =>
            obtain ⟨j, d, z⟩ := u
            simp only [State.pendExtra] at hex
            cases hc : s.me.extraUp[j]? with
            | none => simp [hc] at hex
            | some c =>
              simp only [hc] at hex
              split at hex
              · simp only [Option.some.injEq] at hex
                subst hex
                simp
              · contradiction
        have hpick := length_pickIdxs s.me.hand (hs.map Prod.fst) 0 hinc fun t ht => ⟨Nat.zero_le _, by
          simpa using List.all_eq_true.1 hall t ht⟩
        have hsum := length_pickIdxs_add_dropIdxs (hs.map Prod.fst) s.me.hand 0
        have hst := stCount_dropIdxs_le (hs.map Prod.fst) s.me.hand 0
        have hpe := Card.pendMonsters_pot (how := .pendulum false) (o := .extra) .mine ex s.nextId
        have hph := Card.pendMonsters_pot (how := .pendulum false) (o := .hand) .mine
          (((pickIdxs (hs.map Prod.fst) s.me.hand).zip (hs.map Prod.snd)).map fun x => (x.1, x.2, Zone.main))
          (s.nextId + ex.length)
        simp only [List.length_zip, List.length_map] at hpe hph
        rw [List.length_map] at hpick
        split
        · refine Nat.lt_of_le_of_lt (State.beginSummon_budget _ _ _ _ _ hw) ?_
          simp only [State.core, State.modifyPlayer, Player.weight, State.battleBudget, potential_append,
            hps, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false, List.flatMap_append,
            pendWeight_append] at hpe hph ⊢
          rw [hpick, Nat.min_self] at hph
          omega
        · refine Nat.lt_of_le_of_lt (State.openWindow_budget _ _) ?_
          rw [State.addPending_core, State.addPending_chain]
          simp only [State.core, State.modifyPlayer, Player.weight, State.battleBudget, potential_append,
            hps, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false, List.flatMap_append,
            pendWeight_append] at hpe hph ⊢
          rw [hpick, Nat.min_self] at hph
          omega
      · contradiction

/-- 支付召唤规则的特殊召唤的代价：预算不会增加（丢弃的手卡每张 -82，诱发的效果每个 +4；离场的卡诱发的效果用的是
它们留着的预算；墓地的卡不算预算） -/
theorem State.payProc_core (s : State) (c : ProcCost) (cs : List Nat) : (s.payProc c cs).core ≤ s.core := by
  cases c with
  | none => exact Nat.le_refl _
  | discard =>
    have hsum := length_pickIdxs_add_dropIdxs cs s.me.hand 0
    have hd := stCount_dropIdxs_le cs s.me.hand 0
    have hfw := discardFires_weight .mine false false (pickIdxs cs s.me.hand)
    refine Nat.le_trans (State.notice_core _ _) (State.core_missTiming ?_)
    rw [State.addPending_core]
    simp only [State.core, State.modifyPlayer, Player.weight, State.battleBudget] at hd hfw ⊢
    omega
  | tribute f =>
    have := State.payCost_core_of s .mine 0 id cs (k := 0)
      (by have := potential_updateAt_le id 0 (fun m => Nat.le_refl _) (s.player .mine).monsters 0; omega)
    exact State.core_missTiming (s := s.payCost .mine 0 id cs) (k := s.core) (by omega)
  | send f => exact State.core_missTiming (Nat.le_trans (State.mourn_core _) (State.removeSpellTraps_core _ _ _ _ _))
  | banish fs =>
    refine Nat.le_trans (State.notice_core _ _) ?_
    simp only [State.core, State.modifyPlayer, Player.weight, State.battleBudget]
    omega
  | pay c fs =>
    have h1 := State.payTributes_core (s.modifyPlayer .mine (c.pay cs)) .mine c cs
    have h2 := State.modifyPlayer_core_sub s .mine (c.pay cs) (82 * (c.discarded cs s.me).length)
      (Cost.pay_weight_discarded c cs s.me)
    have h3 := discardFires_weight .mine false false (c.discarded cs s.me)
    refine Nat.le_trans (State.notice_core _ _) (State.core_missTiming ?_)
    rw [State.addPending_core]
    omega

theorem State.payProc_wc (s : State) (c : ProcCost) (cs : List Nat) : (s.payProc c cs).SameWC s := by
  cases c with
  | none => exact ⟨rfl, rfl, rfl⟩
  | discard | banish _ => exact State.wc_notice ⟨rfl, rfl, rfl⟩
  | tribute _ => exact State.wc_missTiming (s.payCost_wc .mine 0 id cs _)
  | send f => exact State.wc_missTiming (State.wc_mourn (State.wc_removeSpellTraps (State.SameWC.refl s)))
  | pay c _ =>
    have h1 := State.payTributes_wc (s.modifyPlayer .mine (c.pay cs)) .mine c cs
    exact State.wc_notice (State.wc_missTiming ⟨h1.1, h1.2.1, h1.2.2⟩)

theorem State.payProc_chain (s : State) (c : ProcCost) (cs : List Nat) : (s.payProc c cs).chain = s.chain :=
  (s.payProc_wc c cs).2.1

theorem State.payProc_window (s : State) (c : ProcCost) (cs : List Nat) : (s.payProc c cs).window = s.window :=
  (s.payProc_wc c cs).1

/-- 召唤规则的特殊召唤：卡离开手卡（-82：是怪兽卡，不多算 4），代价丢弃的手卡离开手卡（每张 -82，诱发的效果每个 +4），
解放的怪兽离场（诱发的效果用的是它留着的预算），除外的墓地的卡不算预算，召唤的怪兽最多 +78，响应窗口 +2 -/
theorem State.procSummon_budget {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {o : Birth}
    (hw : s.window = none) (h : s.procSummon i d cs o = some x) : x.budget < s.budget := by
  rw [State.open_budget hw]
  unfold State.procSummon at h
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    simp only at h
    split at h
    · rename_i spec hk
      split at h
      · rename_i p hp
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          have hl := List.length_eraseIdx_of_lt (lt_length_of_getElem? hc)
          have hl' := lt_length_of_getElem? hc
          have hst := stCount_eraseIdx hc
          have hm : c.isMonster = true := by simp [Card.isMonster, hk]
          rw [hm] at hst
          simp only [Bool.not_true, Bool.toNat_false] at hst
          have hx : (c.pendMonster d .main s.nextId o).xyzMats = [] := by
            simp only [Card.pendMonster, Card.toMonster]
            split <;> rfl
          obtain ⟨-, -, -, hpos, -, hmats, hsum, -⟩ := p.made.on_facts (p.cost.chosen cs (s.me.without false i))
            { c.pendMonster d .main s.nextId o with made := spec.madeStat, byProc := true }
          let s1 : State := { s.modifyPlayer .mine (fun q => { q with hand := q.hand.eraseIdx i }.swearOath p.oath) with
                      used := if p.once then (.mine, c.name, .proc) :: s.used else s.used }
          have h1 : s1.core + 82 + 4 * 0 ≤ s.core := by
            simp only [s1, State.core, State.modifyPlayer, Player.weight, State.battleBudget, Player.swearOath]
            omega
          refine State.extraTail_budget (hsum.trans rfl)
            (fun h => Card.pendMonster_pos c d .main s.nextId o (hpos.symm.trans h)) h1 ?_ ?_ ?_
          · rw [hmats]
            refine Nat.le_trans (Nat.le_of_eq ?_) (State.payProc_core s1 p.cost cs)
            show _ + 4 * (c.pendMonster d .main s.nextId o).xyzMats.length = _
            rw [hx]
            rfl
          · rw [State.payProc_chain]
            exact State.modifyPlayer_chain' s .mine (fun q => { q with hand := q.hand.eraseIdx i }.swearOath p.oath)
          · rw [State.payProc_window]
            exact hw
        · contradiction
      · contradiction
    · contradiction

/-- 把卡组、额外卡组、墓地的卡拿到手卡（`Player.fetch`）：别的地方不变，那张卡是怪兽的话预算不会增加（墓地的卡 +82，用掉
1 次 `Player.effectsLeft` -90） -/
theorem Player.fetch_spec {p q : Player} {o : Birth} {i : Nat} (h : p.fetch o i = some q) :
    (∃ c, q.hand = p.hand ++ [c] ∧ q.weight ≤ p.weight + 4 * (!c.isMonster).toNat) ∧ o ≠ .hand ∧
      q.monsters = p.monsters ∧ q.spellTraps = p.spellTraps ∧ q.specials = p.specials ∧
      q.summonedUp = p.summonedUp ∧ q.normalSummoned = p.normalSummoned ∧ q.pendSummoned = p.pendSummoned ∧
      q.oaths = p.oaths ∧ q.locked = p.locked ∧ q.lp = p.lp ∧ q.effectsLeft ≤ p.effectsLeft := by
  unfold Player.fetch at h
  split at h
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := List.length_eraseIdx_of_lt (lt_length_of_getElem? hc)
    have h2 := lt_length_of_getElem? hc
    have h3 := stCount_eraseIdx hc
    refine ⟨⟨c, rfl, ?_⟩, nofun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    simp only [Player.weight, List.length_append, List.length_singleton, stCount_append, stCount_cons, stCount_nil]
    omega
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := List.length_eraseIdx_of_lt (lt_length_of_getElem? hc)
    have h2 := lt_length_of_getElem? hc
    refine ⟨⟨c, rfl, ?_⟩, nofun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    simp only [Player.weight, List.length_append, List.length_singleton, stCount_append, stCount_cons, stCount_nil]
    omega
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := (Option.filter_eq_some_iff.1 hc).2
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    have h2 : (!c.reset.isMonster).toNat ≤ 1 := Bool.toNat_le _
    refine ⟨⟨c.reset, rfl, ?_⟩, nofun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.sub_le _ _⟩
    simp only [Player.weight, List.length_append, List.length_singleton, stCount_append, stCount_cons, stCount_nil]
    omega
  · contradiction

/-- 从 `o` 的召唤规则的特殊召唤：是从手卡的，或者先把那张卡拿到手卡最后（`Player.fetch`）再召唤它 -/
theorem State.procFrom_split {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {o : Birth}
    (h : s.procFrom i d cs o = some x) : (o = .hand ∧ s.procSummon i d cs = some x) ∨
      ∃ q, s.me.fetch o i = some q ∧ ({ s with me := q } : State).procSummon s.me.hand.length d cs o = some x := by
  unfold State.procFrom at h
  split at h
  · exact .inl ⟨rfl, h⟩
  · exact .inr (Option.bind_eq_some_iff.1 h)

theorem State.procFrom_budget {s x : State} {i : Nat} {d : Bool} {cs : List Nat} {o : Birth}
    (hw : s.window = none) (h : s.procFrom i d cs o = some x) : x.budget < s.budget := by
  rcases State.procFrom_split h with ⟨-, h⟩ | ⟨q, hq, h⟩
  · exact State.procSummon_budget hw h
  · refine Nat.lt_of_lt_of_le (State.procSummon_budget (s := { s with me := q }) hw h) ?_
    obtain ⟨⟨c, hc, hf⟩, ho, -⟩ := Player.fetch_spec hq
    have hm := State.procSummon_hasFar ho h
    have hm : (!c.isMonster).toNat = 0 := by
      simp only [hc, List.getElem?_concat_length, Option.any_some] at hm
      unfold Card.hasFar at hm
      split at hm
      · rename_i hk
        simp [Card.isMonster, hk]
      · contradiction
    rw [State.open_budget hw, State.open_budget (s := { s with me := q }) hw]
    simp only [State.core, State.battleBudget] at hf ⊢
    omega

/-- 灵摆怪兽卡不是魔法陷阱卡 -/
theorem Card.isMonster_of_isPendulum {c : Card} (h : c.isPendulum = true) : c.isMonster = true := by
  unfold Card.isPendulum at h
  unfold Card.isMonster
  split at h
  · rfl
  · contradiction

/-- 把灵摆怪兽卡发动到灵摆区：卡离开手卡（-82；是怪兽卡，不多算 4），加入连锁（+1：没有效果），
打开响应窗口（最多 +2） -/
theorem State.activateScale_budget {s x : State} {i : Nat} (hw : s.window = none)
    (h : s.activateScale i = some x) : x.budget < s.budget := by
  rw [State.open_budget hw]
  unfold State.activateScale at h
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    simp only at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      simp only [Option.some.injEq] at h
      have hwb := State.windowBudget_le x
      subst h
      have hl := length_eraseIdx_of_lt (lt_length_of_getElem? hc)
      have hst := stCount_eraseIdx hc
      have hm := Card.isMonster_of_isPendulum hok.1.1.2
      rw [hm] at hst
      have h0 : windowWeight (some Event.activation) = 0 := rfl
      simp only [State.budget, State.core, State.modifyPlayer, Player.weight, chainWeight,
        List.map_cons, List.sum_cons, Link.weight, Link.leaveRes, Link.riseRes, Link.growth, Link.tail, Effect.growth,
        Effect.safe, Follow.tailOf, Option.map_none, Option.getD_none, Bool.not_true, Bool.toNat_false,
        Nat.mul_zero, pendWeight_nil, State.battleBudget] at hwb ⊢
      simp only [Bool.not_true, Bool.toNat_false] at hst
      have hr := Card.leaveRes_monster hm
      omega
    · contradiction

/-! ## 墓地发动的效果 -/

/-- 墓地的效果的代价：这张卡除外（墓地、除外的卡不计入预算）或者回到卡组（最多 +86），还能发动的次数每用掉 1 次 -90 -/
theorem Player.fromGrave_weight (p : Player) (i : Nat) (c : Card) (g : GraveFx) (h : g.units ≤ p.effectsLeft) :
    (p.fromGrave i c g).weight + 90 * g.units ≤ p.weight + 86 * g.home.toNat := by
  have hs : stCount [c.reset] ≤ 1 := by
    unfold stCount
    exact Nat.le_trans (List.countP_le_length) (Nat.le_refl _)
  cases hh : g.home <;>
    simp only [Player.fromGrave, Player.weight, hh, ↓reduceIte, Bool.false_eq_true, List.length_append, stCount_append,
      List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] <;> omega

/-- 留在墓地的卡放回墓地：墓地的卡不计入预算 -/
theorem Player.graveAgain_weight (p : Player) (c : Card) (g : GraveFx) : (p.graveAgain c g).weight = p.weight := by
  unfold Player.graveAgain
  split <;> rfl

theorem State.gravePaid_window (s : State) (i : Nat) (c : Card) (g : GraveFx) (d : List Nat) :
    (s.gravePaid i c g d).window = s.window := by
  unfold State.gravePaid
  exact (State.wc_modifyPlayer (State.payTributes_wc _ _ _ _)).1.trans (State.wc_modifyPlayer (State.SameWC.refl s)).1

/-- 墓地的效果结算时预算最多增加的，放得进发动时用掉的 `Player.effectsLeft`（至少 1 次） -/
theorem GraveFx.growth_units (g : GraveFx) :
    g.effect.growth + Follow.tailOf g.follow + 86 * g.home.toNat ≤ 86 * g.units ∧ 1 ≤ g.units := by
  unfold GraveFx.units
  omega

/-- 墓地的效果的代价：这张卡除外（每次 -90，`Player.fromGrave_weight`；回到卡组的 +86），另外的代价丢弃的手卡每张 -82；
作为代价离场的卡诱发的效果用的是它们留着的预算（`State.payTributes_core`） -/
theorem State.gravePaid_core (s : State) (i : Nat) (c : Card) (g : GraveFx) (d : List Nat)
    (h : g.units ≤ (s.player s.priority).effectsLeft) :
    (s.gravePaid i c g d).core + 90 * g.units +
      82 * (g.cost.discarded d ((s.player s.priority).fromGrave i c g)).length ≤ s.core + 86 * g.home.toNat := by
  have h0 := g.growth_units
  have h1 := Cost.pay_weight_discarded g.cost d ((s.player s.priority).fromGrave i c g)
  have h2 := Player.fromGrave_weight (s.player s.priority) i c g h
  have h3 := State.modifyPlayer_core_sub s s.priority (fun p => g.cost.pay d (p.fromGrave i c g))
    (90 * g.units + 82 * (g.cost.discarded d ((s.player s.priority).fromGrave i c g)).length - 86 * g.home.toNat)
    (by omega)
  have h4 := State.payTributes_core (s.modifyPlayer s.priority fun p => g.cost.pay d (p.fromGrave i c g))
    s.priority g.cost d
  have h5 := State.modifyPlayer_core_eq
    ((s.modifyPlayer s.priority fun p => g.cost.pay d (p.fromGrave i c g)).payTributes s.priority g.cost d)
    s.priority (·.graveAgain c g) (fun p => Player.graveAgain_weight p c g)
  unfold State.gravePaid
  omega

/-- **发动墓地的效果**：用掉还能发动的次数（-90），另外的代价丢弃的手卡每张 -82（它们诱发的效果每个 +4），
作为代价离场的卡诱发的效果用的是它们留着的预算；连锁多一环（最多 +1 + 86），窗口最多 +2 -/
theorem State.activateGrave_budget {s x : State} {i : Nat} {t : Option Target} {d : List Nat}
    (h : s.activateGrave i t d = some x) : x.budget < s.budget := by
  unfold State.activateGrave at h
  cases hc : (s.player s.priority).grave[i]? with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h
    cases hg : c.graveAbility with
    | none => simp [hg] at h
    | some g =>
      simp only [hg] at h
      split at h
      · rename_i hok
        simp only [State.graveOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        have hcore := State.gravePaid_core s i c g d hok.1.1.2
        cases hr : (s.gravePaid i c g d).graveRef s.priority c g t with
        | none => simp [hr] at h
        | some r =>
          simp only [hr] at h
          split at h
          · simp only [Option.some.injEq] at h
            have hfw : pendWeight (if g.send then [] else discardFires s.priority false false
                (g.cost.discarded d ((s.player s.priority).fromGrave i c g))) ≤
                4 * (g.cost.discarded d ((s.player s.priority).fromGrave i c g)).length := by
              split
              · exact Nat.zero_le _
              · exact discardFires_weight _ _ _ _
            generalize (if g.send then [] else discardFires s.priority false false
              (g.cost.discarded d ((s.player s.priority).fromGrave i c g))) = fires at h hfw
            subst h
            have hf := pendWeight_filter_le ((s.gravePaid i c g d).pending ++ fires) (fun p => !p.misses)
            rw [pendWeight_append] at hf
            obtain ⟨hg30, hu⟩ := g.growth_units
            have hwin : windowWeight (some (s.window.getD .activation)) =
                windowWeight (s.gravePaid i c g d).window := by
              rw [State.gravePaid_window]
              exact windowWeight_getD s.window
            have hcl := chainWeight_leaveGrave s.priority i s.chain
            rw [← Effect.bound_growth _ r c.name] at hg30
            have hw := State.windowBudget_le
              ({ s.gravePaid i c g d with
                  chain := { who := s.priority, card := none, effect := g.effect.bound r c.name, speed := g.speed,
                             isTrap := false, ref := r, spellFx := !c.isMonster, follow := g.follow,
                             body := some { card := c, place := .grave, here := g.stay || g.me },
                             after := ((s.gravePaid i c g d).pending ++ fires).filter fun p => !p.misses,
                             cues := s.cuesOf (s.gravePaid i c g d) s.priority } ::
                    s.chain.map (Link.leaveGrave s.priority i),
                  window := some (s.window.getD .activation), priority := s.priority.other, passes := 0,
                  pending := [],
                  used := s.used ++ g.marks s.priority c.name } : State)
            simp only [State.budget, State.core, State.battleBudget, chainWeight, List.map_cons, List.sum_cons,
              Link.weight, Link.leaveRes, Link.riseRes, Link.growth, Link.tail, pendWeight_nil] at hw hcore hcl ⊢
            omega
          · contradiction
      · contradiction

/-! ## 场上的魔法陷阱卡自己的效果 -/

theorem faceDowns_updateAt_spent (g : SetCard → List Nat) (l : List SetCard) (i : Nat) :
    faceDowns (updateAt (fun c => { c with spent := g c }) l i) = faceDowns l := by
  induction l generalizing i with
  | nil => rfl
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have := ih i
      simp only [faceDowns, updateAt, List.countP_cons] at this ⊢
      rw [this]

theorem leaveUps_updateAt_spent (g : SetCard → List Nat) (l : List SetCard) (i : Nat) :
    leaveUps (updateAt (fun c => { c with spent := g c }) l i) = leaveUps l := by
  induction l generalizing i with
  | nil => rfl
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have := ih i
      simp only [leaveUps, updateAt, List.countP_cons] at this ⊢
      rw [this]

/-- 用魔法与陷阱区的第 `i` 张卡的效果（`Player.tap`）：表侧表示的卡只记下「1 回合 1 次」，预算不变；盖放的卡离开
原来的位置（至少 -82） -/
theorem Player.tap_weight (p : Player) (i k : Nat) {c : SetCard} (hc : p.spellTraps[i]? = some c) :
    (p.tap i k).weight + 82 * (!c.faceUp).toNat ≤ p.weight := by
  unfold Player.tap
  simp only [hc]
  split
  · rename_i h
    simp only [h, Player.weight, faceDowns_updateAt_spent, leaveUps_updateAt_spent, Bool.not_true, Bool.toNat_false,
      Nat.mul_zero, Nat.add_zero, Nat.le_refl]
  · rename_i h
    have hf : c.faceUp = false := by simpa using h
    have h1 := Player.leave_weight p false i c.card ⟨c, hc, hf⟩
    rw [Player.swear_weight, Player.lockName_weight]
    simp only [hf, Bool.not_false, Bool.toNat_true]
    omega

theorem Player.tap_hand (p : Player) (i k : Nat) : (p.tap i k).hand = p.hand := by
  unfold Player.tap
  split
  · split <;> rfl
  · rfl

/-- 发动场上的魔法陷阱卡的效果、支付代价：用掉 `FieldFx.units` 次（每次 -90），丢弃的手卡每张 -82，
解放的怪兽离场不会增加；盖放的卡发动的同时用它的效果的话，那张卡离开原来的位置，至少 -82 -/
theorem State.fieldPaid_core (s : State) (i k : Nat) (f : FieldFx) (d : List Nat) {c : SetCard}
    (hc : (s.player s.priority).spellTraps[i]? = some c)
    (h : f.units ≤ (s.player s.priority).effectsLeft) :
    (s.fieldPaid i k f d).core + (90 * f.units + 82 * (f.cost.discarded d (s.player s.priority)).length +
      82 * (!c.faceUp).toNat) ≤ s.core := by
  have h1 := Cost.pay_weight_discarded f.cost d (((s.player s.priority).spend f.units).tap i k)
  have h2 := Player.spend_weight _ h
  have h3 := Player.tap_weight ((s.player s.priority).spend f.units) i k (c := c) hc
  have h4 : f.cost.discarded d (((s.player s.priority).spend f.units).tap i k) =
      f.cost.discarded d (s.player s.priority) := by
    cases f.cost <;> first | rfl | simp only [Cost.discarded, Player.tap_hand] <;> rfl
  rw [h4] at h1
  have h5 := State.modifyPlayer_core_sub s s.priority
    (fun p => f.cost.pay d ((p.spend f.units).tap i k))
    (90 * f.units + 82 * (f.cost.discarded d (s.player s.priority)).length + 82 * (!c.faceUp).toNat) (by omega)
  have h6 := State.payTributes_core
    (s.modifyPlayer s.priority fun p => f.cost.pay d ((p.spend f.units).tap i k)) s.priority f.cost d
  unfold State.fieldPaid
  omega

theorem State.fieldPaid_window (s : State) (i k : Nat) (f : FieldFx) (d : List Nat) :
    (s.fieldPaid i k f d).window = s.window := by
  unfold State.fieldPaid
  exact (State.payTributes_wc _ _ _ _).1.trans (State.wc_modifyPlayer (State.SameWC.refl s)).1

/-- 盖放的卡发动的同时用它的效果的话，那张卡不会直接盖放回去（`Card.blank`）：最多留着 1 -/
theorem State.fieldOk_leaveRes {s : State} {i k : Nat} {c : SetCard} {f : FieldFx} {d : List Nat}
    (h : s.fieldOk i k c f d = true) (hf : c.faceUp = false) : c.card.leaveRes ≤ 1 := by
  simp only [State.fieldOk, hf, Bool.false_eq_true, ↓reduceIte, State.setWith, Bool.and_eq_true] at h
  have hb := h.1.1.1.1.1.1.1.2.1.1.2.1.1.1.1
  have hr : c.card.resets = false := by
    unfold Card.blank at hb
    split at hb
    · rw [Bool.and_eq_true, Bool.not_eq_true'] at hb
      exact hb.2
    · contradiction
  unfold Card.leaveRes
  rw [hr, Bool.false_and]
  exact Bool.toNat_le _

/-- **发动场上的魔法陷阱卡自己的效果**：用掉还能发动的次数（`FieldFx.units`：-90，效果会让局面变大的话再 -90），
代价丢弃的手卡每张 -82（它们诱发的效果每个 +4），解放的怪兽诱发的效果用的是它们留着的预算；
连锁多一环（+1 + `Effect.growth`），窗口最多 +2。盖放的卡发动的同时用它的效果的话，那张卡离开原来的位置（-82），
这一环因为它最多再 +4（`Link.leaveRes`） -/
theorem State.activateField_budget {s x : State} {i k : Nat} {t : Option Target} {d : List Nat}
    (h : s.activateField i k t d = some x) : x.budget < s.budget := by
  unfold State.activateField at h
  cases hc : (s.player s.priority).spellTraps[i]? with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h
    cases hg : c.card.fieldAll[k]? with
    | none => simp [hg] at h
    | some f =>
      simp only [hg] at h
      split at h
      · rename_i hok
        have hset := State.fieldOk_leaveRes hok
        simp only [State.fieldOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        have hcore := State.fieldPaid_core s i k f d hc hok.1.1.2
        cases hr : (s.fieldPaid i k f d).refFor s.priority f.effect t with
        | none => simp [hr] at h
        | some r =>
          simp only [hr] at h
          split at h
          · simp only [Option.some.injEq] at h
            have hfw : pendWeight (if f.send then [] else discardFires s.priority false false
                (f.cost.discarded d (s.player s.priority))) ≤
                4 * (f.cost.discarded d (s.player s.priority)).length := by
              split
              · exact Nat.zero_le _
              · exact discardFires_weight _ _ _ _
            generalize (if f.send then [] else discardFires s.priority false false
              (f.cost.discarded d (s.player s.priority))) = fires at h hfw
            have hf := pendWeight_filter_le ((s.fieldPaid i k f d).pending ++ fires) (fun p => !p.misses)
            rw [pendWeight_append] at hf
            have hwin : windowWeight (some (s.window.getD .activation)) =
                windowWeight (s.fieldPaid i k f d).window := by
              rw [State.fieldPaid_window]
              exact windowWeight_getD s.window
            have hcl := s.chainShift_weight s.priority (f.cost.exiled d)
            have hw := State.windowBudget_le x
            have hu : (f.effect.bound r).growth + 90 ≤ 90 * f.units := by
              rw [Effect.bound_growth]
              unfold FieldFx.units Effect.units
              omega
            have hl : (match (if c.faceUp then none else some c.card : Option Card) with
                | some c => c.leaveRes
                | none => 0) ≤ (!c.faceUp).toNat := by
              cases hf : c.faceUp
              · exact hset hf
              · exact Nat.le_refl _
            subst h
            simp only [State.budget, State.core, State.battleBudget, chainWeight, List.map_cons, List.sum_cons,
              Link.weight, Link.leaveRes, Link.riseRes, Link.growth, Link.tail, Follow.tailOf,
              Option.map_none, Option.getD_none, pendWeight_nil] at hw hcore hcl ⊢
            omega
          · contradiction
      · contradiction

/-- 发动把自己特殊召唤的效果、支付代价：用掉 `Rise.units` 次（每次 -90），丢弃的手卡每张 -82。
这张卡先从手卡拿开（-82 或者 -86），支付代价之后放回去 -/
theorem Player.risePaid_weight {p : Player} {g : Bool} {i : Nat} {c : Card} (r : Rise) (d : List Nat)
    (hc : p.riserCard g i = some c) (h : r.units ≤ p.effectsLeft) :
    (p.risePaid g i c r d).weight + 90 * r.units + 82 * (r.cost.discarded d (p.without g i)).length ≤ p.weight := by
  have h1 := Cost.pay_weight_discarded r.cost d ((p.without g i).spend r.units)
  have h0 : r.cost.discarded d ((p.without g i).spend r.units) = r.cost.discarded d (p.without g i) := by
    cases r.cost <;> rfl
  rw [h0] at h1
  cases g with
  | true =>
    have h2 : ((p.without true i).spend r.units).weight + 90 * r.units = p.weight := by
      simp only [Player.without, Player.spend, Player.weight, ↓reduceIte]
      omega
    have h3 : (p.risePaid true i c r d).weight = (r.cost.pay d ((p.without true i).spend r.units)).weight := by
      simp only [Player.risePaid, Player.putBack, Player.weight, ↓reduceIte]
    omega
  | false =>
    have hh : p.hand[i]? = some c := hc
    have := length_eraseIdx_of_lt (lt_length_of_getElem? hh)
    have := stCount_eraseIdx hh
    have h2 : ((p.without false i).spend r.units).weight + 90 * r.units + 82 + 4 * (!c.isMonster).toNat =
        p.weight := by
      simp only [Player.without, Player.spend, Player.weight, Bool.false_eq_true, ↓reduceIte]
      omega
    have h3 : (p.risePaid false i c r d).weight =
        (r.cost.pay d ((p.without false i).spend r.units)).weight + 82 + 4 * (!c.isMonster).toNat := by
      simp only [Player.risePaid, Player.putBack, Player.weight, Bool.false_eq_true, ↓reduceIte,
        List.length_append, List.length_cons, List.length_nil, stCount_append, stCount_cons, stCount_nil]
      omega
    omega

/-- 发动把自己特殊召唤的效果、支付代价之后的局面（`State.risePaid`）：窗口不变 -/
theorem State.risePaid_window (s : State) (g : Bool) (i : Nat) (c : Card) (r : Rise) (d : List Nat) :
    (s.risePaid g i c r d).window = s.window :=
  (State.payTributes_wc _ _ _ _).1

/-- 特殊召唤之后接着处理的效果（`Rise.after`）的预算不超过卡上写的后半句（`Rise.follow`）的 -/
theorem Rise.after_tail (r : Rise) (cs : List Card) : Follow.tailOf (r.after cs) ≤ Follow.tailOf r.follow := by
  unfold Rise.after
  split
  · exact Nat.le_refl _
  · cases hf : r.follow with
    | none => exact Nat.le_refl _
    | some f =>
      simp only [Follow.tailOf, Option.map_some, Option.getD_some]
      unfold Follow.raise
      split
      · rename_i h
        simp [Follow.tail, h, Effect.growth, Effect.safe]
      · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

/-- 发动把自己特殊召唤的效果、支付代价：每用掉 1 次 `Player.effectsLeft` -90，丢弃的手卡每张 -82 -/
theorem State.risePaid_core {s : State} {g : Bool} {i : Nat} {c : Card} (r : Rise) (d : List Nat)
    (hc : s.me.riserCard g i = some c) (h : r.units ≤ s.me.effectsLeft) :
    (s.risePaid g i c r d).core + 90 * r.units + 82 * (r.cost.discarded d (s.me.without g i)).length ≤ s.core := by
  have h1 := State.payTributes_core (s.modifyPlayer .mine (·.risePaid g i c r d)) .mine r.cost d
  have h2 := State.modifyPlayer_core_sub s .mine (·.risePaid g i c r d)
    (90 * r.units + 82 * (r.cost.discarded d (s.me.without g i)).length)
    (by have := Player.risePaid_weight r d hc h; show (s.me.risePaid g i c r d).weight + _ ≤ s.me.weight; omega)
  unfold State.risePaid
  omega

/-- **发动把自己特殊召唤的效果**：用掉还能发动的次数 `Rise.units`（每次 -90），连锁多一环（最多
`1 + 82 + 86 * units`），代价丢弃的手卡诱发的效果每个 +4（手卡 -82），窗口最多 +2 -/
theorem State.rise_budget {s x : State} {g : Bool} {i : Nat} {t : Option Target} {d : List Nat}
    (hw : s.window = none) (h : s.rise g i t d = some x) : x.budget < s.budget := by
  unfold State.rise at h
  cases hc : s.me.riserCard g i with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h
    split at h
    · rename_i spec hk
      cases hr : spec.rise with
      | none => simp [hr] at h
      | some r =>
        simp only [hr] at h
        split at h
        · rename_i hok
          simp only [State.riseOk, Bool.and_eq_true, decide_eq_true_eq] at hok
          have hcore := State.risePaid_core r d hc hok.1.2
          split at h
          · contradiction
          · rename_i y hy
            split at h
            · simp only [Option.some.injEq] at h
              have hfw : pendWeight (if r.send then [] else discardFires .mine false false
                  (r.cost.discarded d (s.me.without g i))) ≤ 4 * (r.cost.discarded d (s.me.without g i)).length := by
                split
                · exact Nat.zero_le _
                · exact discardFires_weight _ _ _ _
              generalize (if r.send then [] else discardFires .mine false false
                (r.cost.discarded d (s.me.without g i))) = fires at h hfw
              have hf := pendWeight_filter_le ((s.risePaid g i c r d).pending ++ fires) (fun p => !p.misses)
              rw [pendWeight_append] at hf
              have hg := r.effect.growth_units
              have ha := r.after_tail (r.cost.chosen d (s.me.without g i))
              have htl := Follow.tail_units r.follow
              have hu : 1 + r.effect.units + Follow.unitsOf r.follow ≤ r.units :=
                Nat.add_le_add_right (Nat.le_add_right _ _) _
              have hwin : windowWeight (s.risePaid g i c r d).window = 0 := by
                rw [State.risePaid_window, hw]
                rfl
              have hwb := State.windowBudget_le x
              subst h
              simp only [State.budget, State.core, State.battleBudget, chainWeight, List.map_cons,
                List.sum_cons, Link.weight, Link.leaveRes, Link.riseRes, Link.growth, Link.tail, pendWeight_nil,
                windowWeight] at hwb hcore ⊢
              omega
            · contradiction
        · contradiction
    · contradiction

theorem State.turnAction_budget {s x : State} {a : Action} (hw : s.window = none)
    (h : s.turnAction a = some x) : x.budget < s.budget := by
  cases a with
  | scale i => exact State.activateScale_budget hw h
  | pendulum hs up => exact State.pendulum_budget hw h
  | proc i d cs o => exact State.procFrom_budget hw h
  | rise g i t d => exact State.rise_budget hw h
  | summon i ts => exact State.normalSummon_budget hw h
  | set i ts => exact State.normalSummon_budget hw h
  | changePosition i => exact State.changePosition_budget hw h
  | again i => exact State.again_budget hw h
  | attack i t => exact State.attack_budget hw h
  | toBattle =>
    simp only [State.turnAction] at h
    split at h
    · rename_i hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      simp only [Option.some.injEq] at h
      subst h
      have : s.toBattle.budget ≤ _ := State.openWindow_budget ({ s with phase := .battle } : State) .battleStart
      have hc : ({ s with phase := .battle } : State).core + 3 = s.core := by
        simp only [State.core, State.battleBudget, hp.1, Phase.rank]
        omega
      have hch : chainWeight ({ s with phase := .battle } : State).chain = chainWeight s.chain := rfl
      rw [State.open_budget hw]
      omega
    · contradiction
  | toMain2 =>
    simp only [State.turnAction] at h
    split at h
    · rename_i hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      simp only [Option.some.injEq] at h
      subst h
      have h1 := State.endBattlePhase_core s
      have hw' : s.endBattlePhase.window = none := hw
      have hc' : s.endBattlePhase.chain = s.chain := rfl
      rw [hp.1] at h1
      simp only [State.budget, State.windowBudget, hw', hw, hc', Phase.rank] at h1 ⊢
      omega
    · contradiction
  | activate i t d => simp [State.turnAction] at h
  | activateSet i t d => simp [State.turnAction] at h
  | pass => simp [State.turnAction] at h
  | trigger k t => simp [State.turnAction] at h
  | choose t => simp [State.turnAction] at h
  | quick i t => simp [State.turnAction] at h
  | activateGrave i t d => simp [State.turnAction] at h
  | activateField i k t d => simp [State.turnAction] at h
  | ignite i ts t => exact State.ignite_budget hw h
  | extraSummon i ts d z => exact State.extraSummon_budget hw h

theorem segoc_isEmpty (ps : List Pend) : (segoc ps).isEmpty = ps.isEmpty := by
  have h := segoc_length ps
  cases ps <;> cases hs : segoc _ <;> simp_all

theorem State.SameCtl.removeMonsters (s : State) (side : Side) (pred : Monster → Bool) (b : Bool) :
    s.SameCtl (s.removeMonsters side pred b) := by
  have h1 : ∀ (t : State) (ps : List Pend), t.SameCtl (t.addPending ps) := fun t ps =>
    ⟨rfl, rfl, rfl, rfl, rfl, fun h => by
      simp only [State.addPending, segoc_isEmpty]
      cases hp : t.pending <;> simp_all⟩
  have h2 : ∀ (t : State) (who : Side) (f : Player → Player), t.SameCtl (t.modifyPlayer who f) := fun t who f => by
    cases who <;> exact State.SameCtl.refl _
  have h3 : ∀ (t : State) (who : Side) (p : SetCard → Bool) (d x l : Bool),
      t.SameCtl (t.dropSpellTraps who p d x l) := fun t who p d x l => by
    unfold State.dropSpellTraps
    exact State.SameCtl.trans (h2 _ _ _) (h1 _ _)
  unfold State.removeMonsters State.detach State.dropMonsters State.toGrave State.release
  dsimp only
  refine State.SameCtl.trans ?_ (h3 _ _ _ _ _ _)
  refine State.SameCtl.trans ?_ (h3 _ _ _ _ _ _)
  refine State.SameCtl.trans ?_ (h1 _ _)
  refine State.SameCtl.trans ?_ (h2 _ _ _)
  refine State.SameCtl.trans ?_ (h2 _ _ _)
  refine State.SameCtl.trans ?_ (h2 _ _ _)
  exact State.SameCtl.trans (h2 _ _ _) (h2 _ _ _)

theorem State.SameCtl.updateMonsters (s : State) (side : Side) (pred : Monster → Bool) (f : Monster → Monster) :
    s.SameCtl (s.updateMonsters side pred f) := by
  cases side <;> exact State.SameCtl.refl _

theorem State.SameCtl.updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster) :
    s.SameCtl (s.updateMonster side id f) := by
  cases side <;> exact State.SameCtl.refl _

theorem State.SameCtl.unseen {a t s : State} (h : a.SameCtl t) : a.SameCtl (t.unseen s) := h

theorem State.SameCtl.handOver (s : State) (to : Side) (id : Nat) (z : Option Zone) (w : Bool) :
    s.SameCtl (s.handOver to id z w) := by
  unfold State.handOver
  split
  · split
    · exact State.SameCtl.refl _
    · split
      · cases to <;> exact State.SameCtl.refl _
      · split
        · exact State.SameCtl.refl _
        · exact State.SameCtl.unseen (State.SameCtl.trans (State.SameCtl.updateMonster _ _ _ _)
            (State.SameCtl.removeMonsters _ _ _ _))
  · exact State.SameCtl.refl _

theorem State.SameCtl.handAll (to : Side) (f : Monster → Monster) (w : Bool) (ids : List Nat) :
    ∀ s : State, s.SameCtl (s.handAll to f ids w) := by
  induction ids with
  | nil => exact State.SameCtl.refl
  | cons id ids ih =>
    exact fun s => State.SameCtl.trans
      (State.SameCtl.trans (State.SameCtl.handOver s to id none w) (State.SameCtl.updateMonster _ _ _ _)) (ih _)

/-- 恢复控制权（`State.regrip`）不改变窗口、连锁、优先权 -/
theorem State.SameCtl.regrip (s : State) (w : Bool) : s.SameCtl (s.regrip w) := by
  unfold State.regrip
  split
  · exact State.SameCtl.refl _
  · exact State.SameCtl.trans (State.SameCtl.trans (State.SameCtl.trans (State.SameCtl.updateMonsters _ _ _ _)
      (State.SameCtl.updateMonsters _ _ _ _)) (State.SameCtl.handAll _ _ _ _ _)) (State.SameCtl.handAll _ _ _ _ _)

theorem State.SameCtl.budget {s t : State} (h : s.SameCtl t) (hc : t.core ≤ s.core) : t.budget ≤ s.budget := by
  have h1 : t.windowBudget ≤ s.windowBudget := by
    unfold State.windowBudget
    rw [h.1, h.2.2.1, h.2.2.2.1]
    split
    · cases hp : s.pending.isEmpty with
      | false => simp [h.2.2.2.2.2 hp]
      | true =>
        cases t.pending.isEmpty
        · simp
        · exact Nat.le_refl _
    · exact Nat.le_refl _
  unfold State.budget
  rw [h.2.1]
  omega

/-- 「离场的场合除外」的卡除外：预算不会增加 -/
theorem Player.outcast_weight (p : Player) : p.outcast.weight ≤ p.weight := by
  unfold Player.outcast
  split
  · exact Nat.le_refl _
  · have := List.length_filter_le (fun c : Card => !c.outcast) p.hand
    have := List.length_filter_le (fun c : Card => !c.outcast) p.deck
    have := List.length_filter_le (fun c : Card => !c.outcast) p.extra
    have := List.length_filter_le (fun c : Card => !c.outcast) p.extraUp
    have := stCount_filter_le p.hand (fun c => !c.outcast)
    have := stCount_filter_le p.deck (fun c => !c.outcast)
    simp only [Player.weight]
    omega

theorem State.outcast_core (s : State) : s.outcast.core ≤ s.core :=
  Nat.le_trans (State.modifyPlayer_core_le _ _ _ Player.outcast_weight)
    (State.modifyPlayer_core_le _ _ _ Player.outcast_weight)

/-- 每个动作之后恢复控制权、「离场的场合除外」的卡除外（`State.adjust`）不会增加预算 -/
theorem State.adjust_budget (s : State) (dmg : Bool) : (s.adjust dmg).budget ≤ s.budget := by
  have h := State.SameCtl.budget (t := (s.regrip (!s.chain.isEmpty)).outcast.forget)
    (State.SameCtl.trans (State.SameCtl.regrip s (!s.chain.isEmpty)) (State.SameCtl.refl _))
    (Nat.le_trans (State.outcast_core _) (State.regrip_core _ _))
  unfold State.adjust
  dsimp only
  split
  · rename_i hw
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hw
    rw [State.openTriggers_budget hw.2 dmg (by rw [hw.1]; rfl)]
    rw [State.open_budget hw.1] at h
    exact h
  · exact h

/-- 每个动作之后场上的魔法陷阱卡的效果诱发（`State.notice`）不会增加预算 -/
theorem State.notice_budget (s : State) (hs : List Happening) : (s.notice hs).budget ≤ s.budget := by
  refine State.SameCtl.budget ?_ (State.notice_core s hs)
  refine State.notice_ind (P := fun t => s.SameCtl t) s hs (State.SameCtl.refl s) fun t p h => ?_
  refine State.SameCtl.trans h ?_
  unfold State.noticeOne
  split
  · exact State.SameCtl.refl t
  · have h2 := State.addPending_ne_nil (t := t.modifyPlayer p.who (·.spend 1)) (ps := [p]) rfl
    cases hw : p.who <;> rw [hw] at h2 <;> exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => h2⟩

/-- 作为代价送去墓地的卡的效果诱发（`State.toll`）：对它们归纳 -/
theorem State.toll_ind {P : State → Prop} (t s : State) (a : Action) (h0 : P t)
    (h : ∀ u p, P u → P (u.tollOne p)) : P (t.toll s a) := by
  unfold State.toll
  split
  · generalize (t.tollNews s a.detachWhy ++ t.feeNews s a).flatMap t.notices = ps
    induction ps generalizing t with
    | nil => exact h0
    | cons p ps ih => exact ih (t.tollOne p) (h t p h0)
  · exact h0

theorem State.tollOne_budget (s : State) (p : Pend) : (s.tollOne p).budget ≤ s.budget := by
  unfold State.tollOne
  cases hc : s.chain with
  | nil => exact Nat.le_refl _
  | cons l ls =>
    dsimp only
    split
    · exact Nat.le_refl _
    · rename_i h
      have h1 : pendWeight (l.after ++ [p]) = pendWeight l.after + 4 := by
        rw [pendWeight_append, pendWeight_eq [p]]; rfl
      have h2 : ({ l with after := l.after ++ [p] } : Link).weight = l.weight + 4 := by
        show 1 + l.growth + pendWeight (l.after ++ [p]) + 4 * l.leaveRes + l.riseRes + l.tail =
          1 + l.growth + pendWeight l.after + 4 * l.leaveRes + l.riseRes + l.tail + 4
        rw [h1]; omega
      cases hw : p.who <;> simp only [hw, State.player] at h <;>
        simp only [State.budget, State.windowBudget, State.core, State.modifyPlayer, State.battleBudget, Player.weight,
          Player.spend, hc, chainWeight, List.map_cons, List.sum_cons, h2] <;> omega

/-- 作为代价送去墓地的卡的效果诱发（`State.toll`）不会增加预算 -/
theorem State.toll_budget (t s : State) (a : Action) : (t.toll s a).budget ≤ t.budget :=
  State.toll_ind (P := fun u => u.budget ≤ t.budget) t s a (Nat.le_refl _) fun u p h =>
    Nat.le_trans (u.tollOne_budget p) h

/-- 主要阶段结束的时候发动效果（`State.mainEnd`）：阶段倒回主要阶段 1，对方用掉的 1 次 `Player.effectsLeft` 够付 -/
theorem State.mainEnd_budget (s : State) (b : Bool) : (s.mainEnd b).budget ≤ s.budget := by
  rcases s.mainEnd_cases b with h | ⟨-, hw, -, hpa, hc, he, h⟩ <;> rw [h]
  · exact Nat.le_refl _
  · simp only [State.budget, State.windowBudget, State.core, State.battleBudget, Player.weight, Player.spend, hc, hw,
      hpa, Phase.rank, windowWeight]
    omega

/-- **每个合法动作（任何一方的）都让预算严格减少** -/
theorem State.step_budget {s s' : State} {a : Action} (h : s.step a = some s') :
    s'.budget < s.budget := by
  obtain ⟨u, hc, rfl⟩ := State.step_core h
  refine Nat.lt_of_le_of_lt (Nat.le_trans (State.adjust_budget _ _)
    (Nat.le_trans (State.notice_budget _ _) (State.toll_budget u s a))) ?_
  unfold State.stepCore at hc
  split at hc
  · rename_i neg hr
    cases a with
    | choose t => exact State.chooseStep_budget hr hc
    | _ => contradiction
  rename_i hr
  split at hc
  · rename_i p ps hp
    exact State.pendStep_budget hp hc
  · rename_i hp
    replace hc := State.stepPrio_main hc
    cases a with
    | pass => exact State.pass_budget hr hp hc
    | activate i t => exact Nat.lt_of_lt_of_le (State.activateFrom_budget hc) (s.mainEnd_budget _)
    | activateSet i t => exact State.activateFrom_budget hc
    | quick i t ds => exact Nat.lt_of_lt_of_le (State.quickEffect_budget hc) (s.mainEnd_budget _)
    | activateGrave i t d => exact State.activateGrave_budget hc
    | activateField i k t d => exact State.activateField_budget hc
    | trigger k t => simp [State.stepMain] at hc
    | choose t => simp [State.stepMain] at hc
    | attack i t =>
      simp only [State.stepMain] at hc
      split at hc
      · rename_i hw
        exact State.reattack_budget (by simpa using hw) hc
      · split at hc
        · rename_i hopen
          simp only [Bool.and_eq_true, State.isOpen, Option.isNone_iff_eq_none] at hopen
          exact State.attack_budget hopen.1 hc
        · contradiction
    | _ =>
      simp only [State.stepMain] at hc
      split at hc
      · rename_i hopen
        simp only [Bool.and_eq_true, State.isOpen, Option.isNone_iff_eq_none] at hopen
        exact State.turnAction_budget hopen.1 hc
      · contradiction

/-- 任何合法的动作序列，长度都不超过预算 -/
theorem State.run_length_le (as : List Action) :
    ∀ {s t : State}, s.run as = some t → as.length ≤ s.budget := by
  induction as with
  | nil => intro s t _; simp
  | cons a as ih =>
    intro s t h
    simp only [State.run] at h
    cases hs : s.step a with
    | none => simp [hs] at h
    | some s' =>
      rw [hs] at h
      have h1 := ih h
      have h2 := State.step_budget hs
      simp only [List.length_cons]
      omega

/-! ## 完备性 -/

theorem State.choiceRef_none (s : State) (who : Side) (e : Effect) : s.choiceRef who e none = none := by
  unfold State.choiceRef
  split
  · simp_all
  · unfold State.choiceOf
    split <;> simp_all

theorem Pend.sameClass_self (p : Pend) : p.sameClass p = true := by
  simp [Pend.sameClass]

/-- 必须攻击的怪兽不能放弃重新选择攻击对象（`State.mustReplay`）的时候，有一种选法是合法的 -/
theorem State.mustReplay_spec {s : State} (h : s.mustReplay = true) : ∃ i t x, s.reattack i t = some x := by
  unfold State.mustReplay State.fighter at h
  cases hb : s.battle with
  | none => simp [hb] at h
  | some b =>
    simp only [hb, Option.bind_some, Option.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨hph, a, ha, -, h⟩ := h
    unfold State.canReaim at h
    obtain ⟨t, -, ht⟩ := List.any_eq_true.mp h
    obtain ⟨hid, hmem⟩ : a.id = b.attacker ∧ a ∈ s.me.monsters := by
      have h1 := List.find?_some ha
      exact ⟨by simpa using h1, List.mem_of_find?_eq_some ha⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
    cases hq : s.reaim a t with
    | none => simp [hq] at ht
    | some x => exact ⟨i, t, _, by
        simp only [State.reattack, hb, hi, hid, hph, beq_self_eq_true, Bool.and_self, ↓reduceIte, hq]; rfl⟩

/-- 必发的诱发即时效果没有「只能在主要阶段」的：发动它之前的局面不变 -/
theorem State.quickNow_forced {s : State} {i : Nat} (h : s.forcedAt i = true) : s.quickNow i = s := by
  unfold State.forcedAt at h
  unfold State.quickNow
  split at h
  · rename_i m hm
    split at h
    · rename_i q hq
      simp [hm, hq, QuickAbility.inMain, h, State.mainEnd]
    · contradiction
  · contradiction

/-- 决斗还没结束、窗口打开着、轮到对手行动的时候，对手总有合法的动作：
连锁停下来等着选卡时，有可以选的卡就选一张（没有的话不选）；
没有诱发了的效果时可以放弃（有必发的诱发即时效果能发动的话，发动它）；有的话，可以不发动排在最前面的那一个（选发效果，或者现在不能发动），不然就能发动它 -/
theorem State.has_move {s : State} (ha : s.actor = .opp) (hw : s.window.isSome = true)
    (hg : s.gameOver = false) : ∃ a s', s.step a = some s' := by
  unfold State.step
  simp only [hg, Bool.false_eq_true, ↓reduceIte, State.stepCore]
  cases hr : s.resolving with
  | some neg =>
    cases hch : s.chain with
    | nil => simp [State.actor, hr, hch] at ha
    | cons l ls =>
      simp only [State.chooseStep, hch]
      by_cases hc : (s.lift l).canChoose l.who l.effect = true
      · obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hc
        cases hcr : (s.lift l).choiceRef l.who l.effect (some t) with
        | none => simp [hcr] at ht
        | some r =>
          exact ⟨.choose (some t), _, by
            simp only [State.chooseFor, hcr, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl⟩
      · simp only [Bool.not_eq_true] at hc
        cases hm : l.may with
        | true =>
          exact ⟨.choose none, _, by simp only [Option.isNone_none, Bool.and_self, ↓reduceIte]; rfl⟩
        | false =>
          exact ⟨.choose none, _, by
            simp only [State.chooseFor, State.choiceRef_none, Option.isNone_none, hc, Bool.not_false,
              Bool.and_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  | none =>
  simp only
  cases hp : s.pending with
  | nil =>
    simp only [State.stepPrio]
    cases hm : s.mustQuick with
    | true =>
      -- 必须发动必发的诱发即时效果：发动它
      obtain ⟨i, t, ds, x, hf, hq⟩ := State.mustQuick_spec hm
      exact ⟨.quick i t ds,
        ((x.toll s (.quick i t ds)).notice (x.news s.window (.quick i t ds))).adjust s.battle.isSome,
        by simp [Action.forcedQuick, hf, State.stepMain, State.quickNow_forced hf, hq]⟩
    | false =>
    by_cases hwr : s.window = some .replay ∧ s.mustReplay = true
    · -- 必须攻击的怪兽重新选择攻击对象：选一个
      obtain ⟨i, t, x, hx⟩ := State.mustReplay_spec hwr.2
      exact ⟨.attack i t, ((x.toll s (.attack i t)).notice (x.news s.window (.attack i t))).adjust
          s.battle.isSome,
        by simp [State.stepMain, hwr.1, hx]⟩
    · refine ⟨.pass, ?_⟩
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, State.stepMain, State.pass]
      split
      · rename_i h
        simp [h] at hw
      · rename_i h
        have : s.mustReplay = false := by simpa [h] using hwr
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
  | cons p ps =>
    by_cases hc : (p.optional || !s.canTrigger p) = true
    · refine ⟨.pass, (fun x : State => ((x.toll s .pass).notice (x.news s.window .pass)).adjust s.battle.isSome)
        ({ s with pending := ps } : State).afterPend, ?_⟩
      simp only [State.pendStep, hc, ↓reduceIte, Option.map_some]
    · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
      obtain ⟨cs, _, hc2⟩ := List.any_eq_true.mp hc.2
      obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hc2
      cases hr : s.trigRef p t cs with
      | none => simp [hr] at ht
      | some r =>
        have ha : p.aim t = t := by
          unfold Pend.aim
          split
          · rename_i hl
            simp only [Pend.lies, Bool.and_eq_true, beq_iff_eq] at hl
            rw [hl.1, State.trigRef_alt] at hr
            contradiction
          · rfl
        exact ⟨.trigger 0 t cs, _, by
          simp only [State.pendStep, List.getElem?_cons_zero, Pend.sameClass_self, ↓reduceIte, ha, hr]; rfl⟩

/-- **完备性**：能赢的话，深度取成预算的搜索一定能发现 -/
theorem State.solve_complete {s : State} (h : s.Wins) : s.solve s.budget = true := by
  induction h with
  | @win s hw =>
    cases hb : s.budget with
    | zero => simpa [State.solve] using hw
    | succ n => simp [State.solve, hw]
  | @mine s s' a hp hs _ ih =>
    have hlt := State.step_budget hs
    have hg := State.step_gameOver hs
    obtain ⟨n, hn⟩ : ∃ n, s.budget = n + 1 := ⟨s.budget - 1, by omega⟩
    rw [hn]
    simp only [State.solve, hg, hp, Bool.not_false, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨a, State.mem_candidates hs, ?_⟩
    simp only [State.after, hs]
    exact State.solve_mono (by omega) ih
  | @opp s hp hw hg _ ih =>
    obtain ⟨a0, s0, h0⟩ := State.has_move hp hw hg
    have hlt := State.step_budget h0
    obtain ⟨n, hn⟩ : ∃ n, s.budget = n + 1 := ⟨s.budget - 1, by omega⟩
    rw [hn]
    simp only [State.solve, hg, hp, hw, Bool.not_false, Bool.true_and, Bool.or_eq_true,
      List.all_eq_true]
    right
    intro a _
    unfold State.after
    split
    · rfl
    · rename_i s' hs
      have := State.step_budget hs
      exact State.solve_mono (by omega) (ih a s' hs)

/-! ## 判定 -/

/-- 回合玩家能不能赢（搜索深度取成预算） -/
def State.hasWin (s : State) : Bool := s.solve s.budget

/-- `hasWin` 正好判定「回合玩家能赢」 -/
theorem State.hasWin_iff (s : State) : s.hasWin = true ↔ s.Wins :=
  ⟨State.solve_sound _ _, State.solve_complete⟩

/-- 「回合玩家能赢」是可判定的 -/
instance (s : State) : Decidable s.Wins := decidable_of_iff _ (State.hasWin_iff s)

/-- `hasWin` 算出 `false`，就证明了：无论回合玩家怎么打，对手都有办法不输 -/
theorem State.no_win {s : State} (h : s.hasWin = false) : ¬ s.Wins := by
  intro hw
  rw [(State.hasWin_iff s).mpr hw] at h
  contradiction

/-- 先按 `pre` 打（双方的动作写在一起），之后回合玩家还能不能赢 -/
def State.hasWinAfter (s : State) (pre : List Action) : Bool :=
  match s.run pre with
  | some t => t.hasWin
  | none => false

/-- `hasWinAfter` 算出 `false`，就证明了：按 `pre` 打下去之后，对手总有办法不输 -/
theorem State.no_win_after {s : State} {pre : List Action} (h : s.hasWinAfter pre = false) :
    ∀ t, s.run pre = some t → ¬ t.Wins := by
  intro t ht
  unfold State.hasWinAfter at h
  rw [ht] at h
  exact State.no_win h

end YuGiOh
