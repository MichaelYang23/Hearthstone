import YuGiOh.Basic

/-!
# 游戏王：规则（操作语义）

`State.step s a`：现在有优先权的一方在局面 `s` 下执行动作 `a`。动作不合法时返回 `none`。
决斗已经结束（有一方基本分为 0）时，任何动作都不合法。

一回合的流程：

* **开放状态**（`window = none`）：回合玩家可以通常召唤、盖放、改变表示形式、发动卡、发动怪兽的起动效果
  （`State.ignite`）、进入下一阶段、宣言攻击；
* 通常召唤和反转召唤成功、宣言攻击、进入战斗阶段、伤害计算前，以及在开放状态下发动卡，都会打开一个
  **响应窗口**（`window`）。窗口里有优先权的一方可以发动卡（加入连锁），也可以放弃（`pass`）；
  有人发动之后优先权交给另一方；双方连续放弃两次，连锁从最后加入的开始结算，窗口关闭；
* 有优先权的一方还可以发动自己场上表侧表示的怪兽的**诱发即时效果**（`State.quickEffect`，咒文速度 2）：
  开放状态下只有回合玩家能发动，响应窗口里双方都可以；代价在发动时支付（`State.payCost`，和起动效果共用）；
  必发的诱发即时效果（死灵骑士）现在能发动的话，有优先权的一方只能发动它（`State.mustQuick`、`State.stepPrio`）；
* 宣言攻击之后：攻击宣言的窗口关闭时，攻击还能继续的话打开伤害计算前的窗口，这个窗口关闭时进行伤害计算；
  被战斗破坏的怪兽「送去墓地时」的效果和破坏了它、还在场上的怪兽「战斗破坏对方怪兽时」的效果（`State.destroying`）
  一起诱发；
* 连锁结算到检索（从卡组，或者卡组或墓地）、从卡组（手卡、墓地，或者其中写着的几处）特殊召唤的一环时停下来（`resolving`），由那一环的控制者选卡（`Action.choose`），
  选的卡要满足效果的条件（`CardFilter.matches`：怪兽的条件只有怪兽卡满足，「「元素英雄」怪兽」只有那个系列的怪兽满足，
  「「卡通」卡」是那个系列的任何卡，包括魔法陷阱卡，「场地魔法」「「宝玉」魔法·陷阱卡」「通常陷阱」这样的条件只有那种卡满足，
  「除了……以外」的卡名不能选），
  然后接着结算；
* 发动无效的一环（`Effect.negateActivation`）结算时记下被无效的那一环，结算到它时不处理效果（`State.skipLink`）；
  被无效的是在场上发动的怪兽效果的话，那只怪兽还表侧表示在场上就破坏（`State.destroyFaceUp`）；
* 发动卡时，卡先离开原来的位置（`Player.leave`），然后支付代价（`Cost.pay`：支付基本分，或者丢弃选好的那几张手卡，
  除外卡组最上面的卡（强欲而贪欲之壶），除外选好的那几张墓地的卡（我我我抽卡））；
  「丢弃……，然后以墓地的……为对象」（`Effect.recover`，魔法石采掘）支付代价之后再选对象，可以选作为代价丢弃的卡，
  不过支付代价之前墓地里就要有可以选的卡（`State.costFirstOk`）；六武众之理这样把场上的怪兽送去墓地、再以墓地的怪兽为对象的
  卡也一样；
  「这个卡名的卡 1 回合只能发动 1 张」的卡记下卡名（`Player.lockName`），这回合不能再发动同名卡；
  它的发动被无效的话这次不算，去掉记下的卡名（`State.skipLink`），这回合还能再发动同名卡；
* 「发动的回合，自己不能特殊召唤（不能进行战斗阶段、不能通常召唤·盖放）」的卡（`Card.oath`）和怪兽的起动效果
  （`IgnAbility.oath`）：这回合已经做过这件事的话不能发动（`State.oathOk`）；发动时记下这个誓约（`Player.swear`、
  `State.payIgn`），这回合之后不能特殊召唤（`Player.maySpecial`：同调、超量、连接召唤，效果的特殊召唤都不行）、
  不能进入战斗阶段（`Player.noBattle`）、不能通常召唤和盖放（`Player.noNormal`）；发动被无效的话去掉记下的誓约
  （`State.skipLink`）。「除了……以外不能特殊召唤」（`Oath.spExcept`）只禁止不满足条件的怪兽，
  这回合特殊召唤过的怪兽（`Player.specials`）都满足条件的话也还能发动；例外的召唤方法（`Oath.spHows`，
  「不能作超量召唤以外的特殊召唤」）也一样，所以每次特殊召唤都记着方法（`SpHow`）；「不能从额外卡组特殊召唤」
  （`Oath.spExtra`）只管融合、同调、超量、连接召唤；「这张卡的效果以外」（`Oath.spSelf`）的卡（效果）结算时
  暂时去掉这次发动记下的誓约（`State.lift`），结算完了再记回去（`State.unlift`）；
* 「自己场上没有怪兽（对方场上有怪兽）的场合才能发动」的卡（`Card.ifNoMonsters`、`Card.ifOppMonsters`）、
  「自己手卡 0 张的时候才能发动」的卡（`Card.ifNoHand`）、
  「自己场上有……的场合才能发动」的卡（`Card.ifControl`）、
  「基本分……的场合才能发动」的卡（`Card.ifLP`，支付代价之前的基本分）只在发动时看（`State.condOk`）；
* 基本分「变成」某个数（`Effect.lp`：身份转换、生命转换、英豪礼物、伤停补时）不是伤害也不是回复（ygopro 的 `Duel.SetLP`），
  结算时按那时的基本分再看一次（`LPFx.mine`、`LPFx.opp`）；对活路的希望（`LPFx.drawGap`）支付了代价之后再看能抽几张；
* 怪兽的「这个卡名的效果 1 回合只能使用 1 次」（诱发效果、起动效果、诱发即时效果）在发动时按发动的一方、卡名和
  是哪一种效果记下来（`State.used`），这回合同名的哪一只都不能再发动这个效果；
* 诱发了的效果在有人能行动之前先处理（`pending`）；「……时，可以……」的效果诱发之后又发生了别的事，
  就**错过时点**（`State.missTiming`）。
* 「这张卡特殊召唤成功时」诱发的效果（`TrigWhen.spSummoned`、`TrigEvent.specialSummon`）：规则上的特殊召唤
  （额外卡组召唤、手卡特殊召唤、灵摆召唤）召唤成功时（`State.finishSummon`，不能被无效的话马上）加进 `pending`；
  效果的特殊召唤（苏生、从手卡·卡组·墓地特殊召唤、融合召唤、仪式召唤）结算时加进 `pending`，之后连锁接着结算的话，
  「……时，可以……」的就错过时点。
* 苏生（`Effect.reborn own f dfn`）`dfn` 为真时表侧守备表示特殊召唤（战线复归、浮上、遗式兽），
  连接怪兽不能守备表示，选不到（`State.refFor`）；「这张卡召唤成功时，以自己墓地的怪兽为对象」加入手卡或者
  特殊召唤的诱发效果（`TrigEffect.recover`、`TrigEffect.reborn`）发动时选对象（`.trigger i (some (.grave .mine j))`），
  和魔法陷阱卡的 `Effect.recover`、`Effect.reborn` 一样结算。`pile`（`Pile`）是 `.banished` 时以除外状态的怪兽为对象
  （`Target.banished`），`.both` 时墓地和除外状态的都可以；先结算的环让前面的卡离开除外状态的话，和墓地一样
  换算位置（`State.banOut`）。
* 效果无效（`Monster.negate`）：「特殊召唤，但效果无效」（苏生的 `neg`、`SummonFrom.negate`）放到场上的怪兽
  一开始就是效果无效的（「特殊召唤成功时」的效果照样诱发）；禁忌的圣杯（`Pump.negate`）结算时那只怪兽表侧表示的话
  攻击力上升、效果无效。效果无效的怪兽照样能发动效果，但是不处理（发动时记下 `Link.negated`）；连锁上怪兽在场上
  发动的效果（`Link.mon`）结算时，那只怪兽还在场上、效果已经无效的话也不处理效果（`State.monNegated`），
  结算前面的环时无效了、之后离场的话也一样（`State.silence`）。
* 「这张卡被丢弃去墓地时」（`TrigWhen.discarded`、`Card.discardFires`）：作为发动的代价丢弃（`State.pushLink`、
  `State.ignite`：和解放的怪兽一样等这一环结算之后发动），召唤规则的特殊召唤的代价丢弃（诡术师，`State.procSummon`），
  效果丢弃（天使的施舍、手札抹杀、变形壶：结算时加进 `pending`）。「从手卡送去墓地」的代价不是丢弃
  （`Card.sendCost`、`IgnAbility.send`）；「被效果丢弃」不算代价，「被对方的效果丢弃」只算对方的效果丢弃的
  （手札抹杀、变形壶丢弃的对方的手卡）。
* 「1 回合 1 次：可以把这张卡变成里侧守备表示」（`TrigEffect.turnSet`、`Effect.turnSet`）：起动效果，这一环记着
  发动的怪兽（`IgnEffect.selfRef`），结算时它还表侧表示在场上的话变成里侧守备表示；「1 回合 1 次」变成里侧表示也
  不重置（`MonsterSpec.keepsOnce`，月之书也一样），所以反转召唤之后这回合不能再发动。效果变成里侧表示的怪兽
  这回合没有召唤、没有改变过表示形式、没有攻击过的话还能反转召唤（`State.changePosition`；ygopro 的
  `STATUS_CANNOT_CHANGE_FORM` 只在召唤、手动改变表示形式、攻击时记下）。「这张卡反转召唤成功时」的效果
  （`TrigWhen.flipSummoned`）只在反转召唤时诱发。反转时会诱发效果的怪兽不能用这个起动效果（`MonsterSpec.canTurnSet`，
  见 `TurnBound.lean`）。
* 怪兽从场上送去墓地时记着原因（`Gone`、`Monster.gone`）：被战斗破坏（`Monster.byBattle`）、被卡的效果破坏
  （`State.removeMonsters`）、得到控制权的怪兽放不下被规则破坏（`Monster.byRule`，ygopro 的 `REASON_RULE`）、
  不是被破坏（解放、作为素材）。「（场上的）这张卡被破坏送去墓地时」（`TrigWhen.destroyed`）的效果看这个原因。
  召唤被无效、被破坏的怪兽不算从场上送去墓地（`State.negateSummon`）：「场上的这张卡」的效果、「从场上送去墓地时」的
  效果都不诱发，不看位置的「这张卡被破坏送去墓地时」的效果诱发（`TrigEvent.negated`；被卡的效果破坏）。
* 把场上的卡「送去墓地」不是破坏，也不是解放（`Gone.sent`）：「从场上送去墓地时」的效果诱发，「被破坏送去墓地时」「被解放时」的不诱发。
  作为代价（马骨的对价这样的怪兽、非常食这样的魔法·陷阱卡）、起动效果的代价（链·射击手、黑龙之雏）、召唤规则的代价（陷阱吞噬者，
  对方场上的陷阱卡）的话，去不了墓地的卡不可以（衍生物、灵摆怪兽：`Monster.payable`），「不能解放」的怪兽可以。作为效果
  （`Effect.sendMonster`、`Sweep.send`）的话只有不受影响的怪兽送不走，「不会被效果破坏」的也送去墓地（`State.sendOff`）；
  地磅计量（`Effect.foeKeep`）是由对方按规则送去墓地，不受影响的怪兽也一样。
* 「双方不能特殊召唤（……以外的）怪兽」（`MonsterSpec.spLock`，结界像、虚无魔人、曾被称为神的龟）、「对方不能特殊召唤
  怪兽」（`MonsterSpec.spLockFoe`，虚无之统括者）：这张卡表侧表示在场上的话，按誓约（`Oath.forbids`）禁止特殊召唤
  （`State.spLocks`）。所有的特殊召唤都看 `State.maySpecial`（发动过的卡的誓约和场上的封锁）：效果的特殊召唤
  （选卡、选对象、发动和结算时）、衍生物、融合·仪式召唤、同调·超量·连接召唤、灵摆召唤、召唤规则的特殊召唤，
  都看当时的场面（素材、解放的怪兽离场之前）。
* 「在同 1 次的战斗阶段中可以作 2 次攻击」（`State.maxAttacks`）：魔法卡给的（奇异三叶草，
  `Pump.twice`）、起动效果给自己的（灰翼龙，`Strikes.twice`）记在怪兽上（`Monster.twice`，变成里侧表示时消失），
  装备卡的（闪光之双剑-雷震，`Aura.twice`）、「只要场上有『海』存在」的（人鱼骑士，`MonsterSpec.twiceWith`）
  看现在的场面，「对方场上有怪兽存在的场合」的（三子太阳 赫利俄斯，`MonsterSpec.twiceFoe`）也是。都不叠加：最多 2 次。
  给的效果只能在还能进入战斗阶段时（`State.canEnterBP`）、以还不能攻击 2 次的怪兽为对象发动。奇异三叶草、武神器-八握的
  「其他怪兽不能攻击宣言」记在发动的一方（`Player.attackOnly`）。
* 「可以向对方场上的全部怪兽各作 1 次攻击」（`MonsterSpec.attackAll`）、「只再 1 次可以继续攻击」（`Strikes.encore`、
  `MonsterSpec.rerun`）：攻击次数允许不允许看 `State.allows`。`State.hits` 记着这个战斗阶段宣言过的攻击，`State.encore` 记着
  可以继续攻击的怪兽。重新选择攻击对象、改变攻击对象也要攻击次数允许（`State.stays`）。
-/

namespace YuGiOh

/-! ## 卡的条件 -/

/-- 怪兽卡满足条件 `c`（`CardFilter.only`）吗 -/
def SpecCond.ok (c : SpecCond) (spec : MonsterSpec) : Bool :=
  match c with
  | .plain => spec.normal || spec.plain
  | .effect => !(spec.normal || spec.plain)
  | .summonable => spec.summonable
  | .lists name series =>
    match spec.extra with
    | some (.fusion mats) => mats.any fun f => f.name == some name || f.series == some series
    | _ => false
  | .spirit => spec.spirit
  | .ritual => spec.ritual
  | .tuner => spec.tuner
  | .gemini => spec.gemini
  | .levelRank n => spec.level == n || spec.rank == n
  | .noPendulum => spec.scale.isNone
  | .noTuner => !spec.tuner
  | .pendulum => spec.scale.isSome
  | .flip => spec.isFlip
  | .heeds n => spec.only == some n
  | .special => !spec.summonable
  | .stat n => (!spec.anyAtk && spec.atk == n) || (!spec.anyDfn && !spec.isLink && spec.dfn == n)
  | .total n => !spec.isLink && spec.atk + spec.dfn == n
  | .links n => spec.isLink && decide (n ≤ spec.linkRating)
  | .kinds ks => ks.any (some · == spec.madeBy)
  | .main => spec.extra.isNone
  | .even => !spec.anyAtk && !spec.anyDfn && !spec.isLink && spec.atk == spec.dfn
  | .noLink => match spec.extra with
    | some (.link ..) => false
    | _ => true

/-- 等级 `n` 在上限 `most` 以内吗；`most` 是 12（没有写条件时的数值）以上的话没有上限 -/
def levelMax (most n : Nat) : Bool := decide (12 ≤ most) || decide (n ≤ most)

/-- 怪兽卡上原本的数值满足 `f` 里怪兽的条件吗（种族、属性、等级、攻击力、守备力、通常怪兽；
有等级的条件时，没有等级的超量怪兽、连接怪兽不满足） -/
def CardFilter.monsterOk (f : CardFilter) (spec : MonsterSpec) : Bool :=
  (f.races.isEmpty || f.races.contains spec.race) && (f.attrs.isEmpty || f.attrs.contains spec.attr) &&
    decide (f.minLevel ≤ spec.level) && levelMax f.maxLevel spec.level &&
    -- 超量怪兽、连接怪兽没有等级：有等级的条件时不满足
    (spec.hasLevel || (f.minLevel == 0 && decide (12 ≤ f.maxLevel))) &&
    (match f.maxAtk with
     | some n => if spec.anyAtk then f.orAny else decide (spec.atk ≤ n)
     | none => true) &&
    (match f.maxDef with
     -- 连接怪兽没有守备力，什么条件都不满足
     | some n => !spec.anyDfn && SpecCond.noLink.ok spec && decide (spec.dfn ≤ n) && decide (f.minDef ≤ spec.dfn)
     | none => true) &&
    (match f.minAtk with
     | some n => if spec.anyAtk then f.orAny else decide (n ≤ spec.atk)
     | none => true) &&
    !f.notAttrs.contains spec.attr &&
    f.only.all (·.ok spec) && decide (f.minRank ≤ spec.rank) &&
    (!f.normal || spec.normal) && f.how.all (some · == spec.madeBy)

/-- 卡 `c` 满足条件 `f` 吗：卡名（包括「除了……以外」；`Card.call`：当作别的卡名的话是那个）、系列对哪种卡都要看；然后卡的种类要对（`f.sort`），
是怪兽卡的话还要满足怪兽的条件（`CardFilter.monsterOk`） -/
def CardFilter.matches (f : CardFilter) (c : Card) : Bool :=
  (match f.name with
   | some n => c.call == n || f.orName == some c.call
   | none => true) &&
  !f.except.contains c.call &&
  (match f.series with
   | some x => c.series.contains x || f.orSeries.any c.series.contains || f.name.isNone && f.orName == some c.call
   | none => true) &&
  match f.sort, c.kind with
  | .monster, .monster spec => f.monsterOk spec
  | .any, .monster spec => f.monsterOk spec
  | .any, _ => true
  | .rite, .monster spec => spec.ritual && f.monsterOk spec
  | .rite, .spell .ritual .. => true
  | .spell none, .spell .. => true
  | .spell (some t), .spell t' .. => t == t'
  | .trap none, .trap .. => true
  | .trap (some t), .trap t' .. => t == t'
  | .spellTrap, .spell .. => true
  | .spellTrap, .trap .. => true
  | _, _ => false

/-- 从卡组选卡（检索、送去墓地）、从墓地选加入手卡的卡（`Effect.recover`）时选得到卡 `c` 吗：满足条件 `f`，或者是另外写着的那个卡名（`CardFilter.also`） -/
def CardFilter.takes (f : CardFilter) (c : Card) : Bool := f.matches c || f.also == some c.call

/-- 条件 `f` 加上和基准的怪兽 `b` 的关系 `k`（`atk` 是它现在的攻击力）：等级、种族、属性、卡名、攻击力。
没有等级的怪兽（超量怪兽、连接怪兽，0 星）作为等级的基准的话什么都不满足 -/
def Tie.fit (k : Tie) (b : Card) (atk : Nat) (f : CardFilter) : CardFilter :=
  match b.kind with
  | .monster spec =>
    let ok := spec.hasLevel && decide (0 < spec.level)
    { f with
      minLevel := match k.lv with
        | some t => if ok then max f.minLevel (t.lo spec.level) else 99
        | none => f.minLevel
      maxLevel := match k.lv with
        | some t => if ok then min f.maxLevel (t.hi spec.level) else 0
        | none => f.maxLevel
      races := match k.race with
        | some true => [spec.race]
        | some false => Race.all.filter (· != spec.race)
        | none => f.races
      attrs := if k.attr == some true then [spec.attr] else f.attrs
      notAttrs := if k.attr == some false then spec.attr :: f.notAttrs else f.notAttrs
      name := match k.suffix with
        | some x => some (b.call ++ x)
        | none => if k.name == some true then some b.call else f.name
      orName := if k.suffix.isSome || k.name == some true then none else f.orName
      except := if k.name == some false then b.call :: f.except else f.except
      minAtk := if k.atk then some atk else f.minAtk
      maxAtk := if k.atk then some atk else f.maxAtk
      only := if k.total then some (if spec.isLink then .stat 99999 else .total (spec.atk + spec.dfn)) else f.only }
  | _ => { f with minLevel := 99, maxLevel := 0 }

/-- 作为基准的怪兽 `m` 看哪个样子：在场上的（`Monster.seen`），或者原本的（`Tie.orig`） -/
def Tie.base (k : Tie) (m : Monster) : Card := if k.orig then m.toCard else m.seen

/-! ## 诱发效果 -/

/-- 让怪兽的效果诱发的事情 -/
inductive TrigEvent where
  /-- 被翻开（被攻击、被效果变成表侧表示） -/
  | flip
  /-- 反转召唤 -/
  | flipSummon
  /-- 通常召唤（`ts`：上级召唤时解放的怪兽） -/
  | normalSummon (ts : List Card := [])
  /-- 从场上送去墓地（`g`：原因） -/
  | toGrave (g : Gone)
  /-- 通常召唤、特殊召唤被无效，被破坏送去墓地（不是从场上：ygopro 的 `STATUS_SUMMON_DISABLED`，
  `previous.location` 是 0；被卡的效果破坏） -/
  | negated
  /-- 战斗破坏了对方的怪兽（`toGrave`：被破坏的怪兽送去了墓地） -/
  | destroysByBattle (toGrave : Bool)
  /-- 给与了对方战斗伤害（`direct`：直接攻击） -/
  | battleDamage (direct : Bool)
  /-- 特殊召唤成功（`how`：召唤方法） -/
  | specialSummon (how : SpHow)
  /-- 进行战斗，到了时点 `t`（`atk`：是攻击的怪兽，不是攻击对象） -/
  | clash (t : BattleTime) (atk : Bool)
  /-- 用这只怪兽（作为素材、解放）召唤的怪兽 `c` 召唤成功（`how`：召唤的方法） -/
  | material (how : MatFor) (c : Card)
  deriving Repr, DecidableEq

/-- 从场上送去墓地（作为素材送去墓地之后召唤成功的时候也算：效果在墓地里发动） -/
def TrigEvent.isToGrave : TrigEvent → Bool
  | .toGrave _ | .material _ _ => true
  | _ => false

/-- 是通常召唤成功吗 -/
@[simp] def TrigEvent.isNormal : TrigEvent → Bool
  | .normalSummon _ => true
  | _ => false

def TrigWhen.firesOn : TrigWhen → TrigEvent → Bool
  | .flip, .flip => true
  | .flip, .flipSummon => true
  | .summonedOrFlip, .normalSummon _ | .summonedOrFlip, .flipSummon | .summonedOrFlip, .flip => true
  | .summoned _, .normalSummon _ => true
  | .raised f, .normalSummon ts => ts.any f.matches
  | .summoned fl, .flipSummon => fl
  | .flipSummoned, .flipSummon => true
  | .battleDestroyed, .toGrave g => g == .battle
  | .toGrave, .toGrave _ => true
  | .destroyed e _, .toGrave g => if e then g == .effect else g != .released && g != .material && g != .sent
  | .tributed, .toGrave g => g == .released
  | .material h f, .material g c => h == g && f.matches c
  | .destroyed _ f, .negated => !f
  | .destroysByBattle g, .destroysByBattle t => !g || t
  | .battleDamage d, .battleDamage t => !d || t
  | .clashDamage, .battleDamage t => !t
  | .spSummoned _ _, .specialSummon _ => true
  | .summonedBy h, .specialSummon g => h == g
  | .born _, .specialSummon _ => true
  | .spSummoned n _, .normalSummon _ => n
  | .spSummoned _ fl, .flipSummon => fl
  | .clash t r, .clash u a => t == u && r.all (· == a)
  | _, _ => false

/-- 反转（从里侧表示变成表侧表示）时会诱发的效果：反转效果、「召唤·反转时」「通常召唤·反转召唤成功时」
「召唤成功时」的效果。
「反转召唤成功时」的效果（`flipSummoned`）不算：只有反转召唤（手动改变表示形式）才诱发 -/
def TrigWhen.onFlip : TrigWhen → Bool
  | .flip | .summonedOrFlip | .summoned true | .spSummoned _ true => true
  | _ => false

/-- 这只怪兽能用没有写 `again` 的「把这张卡变成里侧守备表示」的效果（`TrigEffect.turnSet`）：没有反转时会诱发的效果
（`TrigWhen.onFlip`）。有的话（雀姐妹、齿轮齿轮铠甲人）变成里侧表示之后反转效果又能诱发，发动这个起动效果用掉的
「1 回合 1 次」抵不过（见 `TurnBound.lean`），要写 `again`，发动时用掉 1 次 `Player.effectsLeft` -/
def MonsterSpec.canTurnSet (m : MonsterSpec) : Bool :=
  match m.trigger with
  | some t => !t.when.onFlip
  | none => true

/-- 这只怪兽的「1 回合 1 次」变成里侧表示也不重置：起动效果是「把这张卡变成里侧守备表示」的（ygopro 的脚本用
`RegisterFlagEffect` 记下，重置条件去掉了 `RESET_TURN_SET`）。别的「1 回合 1 次」（ygopro 的 `SetCountLimit`）
变成里侧表示时重置（`card::reset_effect_count`） -/
def MonsterSpec.keepsOnce (m : MonsterSpec) : Bool :=
  match m.ignition with
  | some g =>
    match g.effect with
    | .trig (.turnSet _) => true
    | _ => false
  | none => false

/-- 结算时要看发动的怪兽自己：「破坏这张卡以外的怪兽」（`TrigEffect.destroyMonsters` 的 `MonsterFilter.others`）、
「这张卡的攻击力上升」（`TrigEffect.grow`）、「这张卡的攻击力变成……」（`SetWho.me`）、攻击对象变成这张卡（`Redirect.me`）、
这张卡回到手卡（`FieldFilter.me`） -/
def TrigEffect.aboutSelf : TrigEffect → Bool
  | .destroyMonsters _ _ f => f.others
  | .sweep w => w.others
  | .toFaceDown h => !h.who.single && h.f.others
  | .grow _ | .turnSet _ => true
  | .setStat z => z.who == .me
  | .bounce f _ => f.me
  | .giveSelf | .direct | .relief _ | .selfPos .. | .redirect .me | .encore _ => true
  | _ => false

/-- 结算时既要看对象，又要看发动的怪兽自己（`SetStat.withSelf`、`TrigEffect.swapSelf`、「这张卡的攻击力下降……，
那样做的话，那只怪兽送去墓地」：`Send.toll`） -/
def TrigEffect.withSelf : TrigEffect → Bool
  | .setStat z => z.withSelf
  | .sendMonster h => h.withSelf
  | .swapSelf => true
  | _ => false

/-- 诱发效果这一环记着的：「破坏这张卡以外的怪兽」「这张卡的攻击力上升」（`TrigEffect.aboutSelf`）记着发动的怪兽自己
（编号 `mon`，不是对象；离场时诱发、在墓地里发动的效果是 `none`），「这张卡的攻击力变成对象的攻击力」这些
（`TrigEffect.withSelf`）对象和自己都记着，和这张卡交换控制权（`TrigEffect.swapSelf`）的也是（这张卡不是连接怪兽，
放在对方的主要怪兽区），别的是发动时选的对象 `r` -/
def TrigEffect.selfRef (e : TrigEffect) (mon : Option Nat) (r : Option Ref) : Option Ref :=
  if e.aboutSelf then mon.map .monster
  else if e.withSelf then
    match r, mon with
    | some (.monster t), some id => some (.cards [t, id])
    | some (.take t w), some id => some (.swap id .main t w)
    | _, _ => r
  else r

/-- 发动的怪兽自己 `mon` 接受超量素材、取除它自己的超量素材的话，写上它的编号 -/
def More.named (m : More) (mon : Option Nat) : More :=
  match m with
  | .stack k => .stack (if k.on == .me then { k with to := mon } else k)
  | .strip k => .strip (if k.on == .me then { k with of := mon } else k)
  | m => m

/-- 要重叠的是发动效果的墓地的这张卡自己的话，写上它的卡名 -/
def Under.called (u : Under) (n : Option String) : Under :=
  match u with
  | .grave _ => .grave n
  | u => u

/-- 以怪兽为对象的叠放、取除素材，发动时写上对象 `r` 的编号（几只怪兽是对象的话第 1 只接受素材），`n` 是发动效果的墓地的卡的卡名 -/
def More.bound (m : More) (r : Option Ref) (n : Option String) : More :=
  match m, r with
  | .stack k, some (.monster id) | .stack k, some (.cards (id :: _)) =>
    .stack (if k.on == .aim then { k with to := some id, what := k.what.called n } else k)
  | .strip k, some (.monster id) => .strip (if k.on == .aim then { k with of := some id } else k)
  | m, _ => m

/-- 怪兽的效果发动时，效果里要写上发动的怪兽自己的编号 `mon` 的话写上：「对方选 1 只怪兽和这张卡交换控制权」
（`Effect.cede`：结算时选，选的时候要看这张卡）；素材要包括这张卡的融合召唤（`Melt.me`）；这张卡作为素材的升阶
（`Call.rank`，袭击队骑士）；这张卡得到、取除超量素材（`More.named`） -/
def Effect.named (e : Effect) (mon : Option Nat) : Effect :=
  match e with
  | .cede none loose stuck => .cede mon loose stuck
  | .fusion f m => .fusion f (if m.me then { m with self := mon } else m)
  | .ritual f e m => .ritual f e (if m.melt.me then { m with melt := { m.melt with self := mon } } else m)
  | .fromExtra f m => .fromExtra f { m with self := mon }
  | .more m => .more (m.named mon)
  | e => e

/-- 卡发动时、墓地的卡的效果发动时（圣剑 断钢湖中剑）、起动效果和诱发即时效果发动时，效果里要写上对象 `r` 的话写上：
升阶（`Call.rank`）结算时要选额外卡组的怪兽，选的时候要看作为素材的那只；叠放、取除素材（`More.bound`）结算时选素材，
`n` 是墓地的那张卡的卡名 -/
def Effect.bound (e : Effect) (r : Option Ref) (n : Option String := none) : Effect :=
  match e, r with
  | .fromExtra f m, some (.monster id) => .fromExtra f { m with self := some id }
  | .more m, r => .more (m.bound r n)
  | e, _ => e

/-- 后半句的效果 `e`（`Next.pick`）对前半句特殊召唤的怪兽（编号是 `id`）处理的话，写上它的编号：那只怪兽得到对方的超量素材
（`Under.steal`） -/
def Effect.landing (e : Effect) (id : Nat) : Effect :=
  match e with
  | .more (.stack k) => .more (.stack (if k.on == .free then { k with to := some id } else k))
  | e => e

/-- 后半句的效果 `e` 选「另外 1 只」（`More.wreck` 的 `others`）的话，写上发动的怪兽自己的编号 `mon`：不能选它 -/
def Effect.sparing (e : Effect) (mon : Option Nat) : Effect :=
  match e with
  | .more (.wreck f burn hand how true _) => .more (.wreck f burn hand how true mon)
  | e => e

/-- 起动效果这一环记着的：「把这张卡变成里侧守备表示」（`TrigEffect.turnSet`）、「这张卡可以攻击 2 次」
（`TrigEffect.twice`）、「破坏这张卡以外的怪兽」「这张卡的攻击力上升」（`TrigEffect.aboutSelf`）记着发动的怪兽自己
（编号 `id`，不是对象），和这张卡的攻击力比较的（`IgnEffect.vs`）对象和自己都记着，别的是发动时选的对象 `r` -/
def IgnEffect.selfRef (e : IgnEffect) (id : Nat) (r : Option Ref) : Option Ref :=
  match e with
  | .trig (.turnSet _) | .trig .twice => some (.monster id)
  | .trig t => t.selfRef (some id) r
  | .vs h => (TrigEffect.sendMonster h).selfRef (some id) r
  | _ => r

/-- 诱发即时效果这一环记着的：对象可能就是发动的怪兽自己的「攻击力变成……」（`SetStat.withSelf`，No.94 极冰姬 晶零）
对象和自己都记着（和 `TrigEffect.selfRef` 一样），「这张卡……」（`Effect.grow`：入魔死神 塔那托斯；`SetWho.me`：高速战士）
记着发动的怪兽自己，别的是发动时选的对象 `r` -/
def Effect.quickRef (e : Effect) (id : Nat) (r : Option Ref) : Option Ref :=
  match e, r with
  | .grow _, _ | .relief _, _ => some (.monster id)
  | .setStat z, _ =>
    if z.who == .me then some (.monster id)
    else
      match r with
      | some (.monster t) => if z.withSelf then some (.cards [t, id]) else r
      | _ => r
  | _, _ => r

/-- 「把这张卡变成里侧守备表示」（`Effect.turnSet again`）结算之后的这只怪兽：还表侧表示、能用这个效果的话变成里侧守备表示，
之前受到的效果（攻击力上升这些）消失；和月之书一样，只是「1 回合 1 次」不重置。召唤过、改变过表示形式、攻击过这些
都不变，所以这回合没有召唤、没有改变过表示形式、没有攻击的话还能反转召唤 -/
def Monster.turnSet (m : Monster) (again : Bool := false) : Monster :=
  if m.faceUp && (again || m.spec.canTurnSet) then
    Monster.doze { m with
             pos := .faceDown, atkBonus := 0, atkLoss := 0, defBonus := 0, defLoss := 0, own := {}, proofUsed := 0,
             comboed := false, twice := false, wave := false, limit := .free, fatk := none, fdfn := none, batk := none,
             bdfn := none, lvs := [], made := none, wards := [], immunes := [], ebbs := [],
             grips := m.grips.filter (·.2.isNone), noTribute := false, noRelease := false, direct := false,
             proven := false, outcast := false, tune := false, bar := none, sp := m.sp.map fun _ => .other }
  else m

/-- 能变成里侧表示吗：表侧表示，不是连接怪兽、衍生物（ygopro 的 `card::is_capable_turn_set`） -/
def Monster.canHide (m : Monster) : Bool := m.faceUp && !m.spec.isLink && !m.token

/-- 被效果变成里侧守备表示（`Effect.toFaceDown`）的怪兽：之前受到的效果（比如攻击力上升）都消失了，「1 回合 1 次」重置
（`MonsterSpec.keepsOnce` 的除外）；`stuck` 的话这回合不能手动改变表示形式（`Hide.stuck`） -/
def Monster.hide (m : Monster) (stuck : Bool := false) : Monster :=
  if m.faceUp then
    Monster.doze { m with
             pos := .faceDown, atkBonus := 0, atkLoss := 0, defBonus := 0, defLoss := 0, own := {}, proofUsed := 0,
             onceUsed := m.onceUsed && m.spec.keepsOnce, quickUsed := m.quickUsed && m.spec.keepsOnce,
             comboed := false, twice := false, wave := false, limit := .free, fatk := none, fdfn := none,
             batk := none, bdfn := none, lvs := [], made := none, wards := [],
             immunes := [], ebbs := [],
             grips := m.grips.filter (·.2.isNone), noTribute := false, noRelease := false, direct := false,
             proven := false, outcast := false, tune := false, bar := none, sp := m.sp.map fun _ => .other,
             posChanged := m.posChanged || stuck }
  else m

/-- 离场了的怪兽 `m` 在墓地里诱发的效果记着的编号：没有，效果无效了的怪兽（`Monster.dulled`）记着，发动时看得出来
（`State.felled`） -/
def Monster.dullId (m : Monster) : Option Nat := if m.dulled.isSome then some m.id else none

/-- 「从墓地（手卡）特殊召唤成功时」的效果（`TrigWhen.born`），怪兽不是从那里特殊召唤的（`sp` 是 `Monster.sp`）：不诱发 -/
def TrigWhen.astray (w : TrigWhen) (sp : Option Birth) : Bool :=
  match w with
  | .born o => sp != some o
  | _ => false

/-- 怪兽 `m` 有满足 `f` 的超量素材吗（「这张卡有……在作为超量素材的场合，得到以下效果」：`TrigAbility.mat`、
`IgnAbility.mat`、`QuickAbility.mat`；`none` 是没有这样的条件） -/
def Monster.hasMat (m : Monster) (f : Option CardFilter) : Bool := f.all fun g => m.xyzMats.any fun x => g.matches x.1

@[simp] theorem Monster.hasMat_none (m : Monster) : m.hasMat none = true := rfl

/-- 特殊召唤成功的时候吗（`Pend.onSpecial`） -/
def TrigEvent.isSpecial : TrigEvent → Bool
  | .specialSummon _ => true
  | _ => false

/-- `side` 一方的怪兽 `m` 在 `ev` 时诱发的效果。离场时诱发的效果在墓地里发动，由持有者发动。
灵摆怪兽从场上离开时不送去墓地（表侧表示加入额外卡组），「送去墓地时」的效果不诱发。
「这张卡有……在作为超量素材的场合，得到以下效果」（`TrigAbility.mat`）的，没有那个素材就不诱发 -/
def Monster.fires (m : Monster) (side : Side) (ev : TrigEvent) : List Pend :=
  match m.spec.trigger with
  | some t =>
    if t.when.firesOn ev && !(ev.isToGrave && m.spec.scale.isSome) && !t.when.astray m.sp && m.hasMat t.mat then
      let who := match ev with
        | .toGrave _ | .negated | .material _ _ => if m.foreign then side.other else side
        | _ => side
      -- 在场上发动的效果记住这只怪兽（「那只怪兽破坏」）
      let mon := match ev with
        | .toGrave _ | .negated | .material _ _ => m.dullId
        | _ => some m.id
      [{ who, name := m.name, effect := t.effect, optional := t.optional, once := t.once, canMiss := t.canMiss,
         mon, onSummon := ev.isNormal, onSpecial := ev.isSpecial, cond := t.cond, follow := t.follow, each := t.each,
         cost := t.cost, oath := t.oath }]
    else []
  | none => []

/-- 被效果特殊召唤的怪兽 `m` 诱发的效果：表侧表示的话它「特殊召唤成功时」的效果诱发（`Monster.fires`），
里侧守备表示特殊召唤的不诱发 -/
def Monster.spFires (m : Monster) (side : Side) : List Pend :=
  if m.faceUp then m.fires side (.specialSummon .effect) else []

/-- `side` 一方控制的怪兽 `m` 作为素材（为上级召唤解放）送去墓地，用它召唤的怪兽 `x` 召唤成功时诱发的效果
（`TrigWhen.material`；`how` 是召唤的方法）：在墓地里发动，由持有者发动，记住召唤的怪兽（`Pend.sum`） -/
def Monster.matFires (m : Monster) (side : Side) (how : MatFor) (x : Monster) : List Pend :=
  (m.fires side (.material how x.toCard)).map fun p => { p with sum := some x.id }

/-- 用 `ms` 这些怪兽召唤的 `x` 召唤成功时，它们诱发的效果（`Monster.matFires`） -/
def matFires (side : Side) (how : MatFor) (ms : List Monster) (x : Monster) : List Pend :=
  ms.flatMap fun m => m.matFires side how x

/-- 素材送去墓地的召唤方法（`State.matNews`）：超量素材没有送去墓地 -/
def ExtraKind.matFor : ExtraKind → Option MatFor
  | .synchro .. => some .synchro
  | .link .. => some .link
  | _ => none

/-- 同调、连接召唤的怪兽 `x` 召唤成功时，素材 `ms` 诱发的效果（`matFires`）。超量素材没有送去墓地，不诱发 -/
def ExtraKind.matFires (k : ExtraKind) (ms : List Monster) (x : Monster) : List Pend :=
  match k with
  | .synchro .. => YuGiOh.matFires .mine .synchro ms x
  | .link .. => YuGiOh.matFires .mine .link ms x
  | _ => []

/-- 不再是「离场的场合除外」的卡（已经除外了，或者成了超量素材） -/
def Card.settled (c : Card) : Card := { c with outcast := false }

/-- 按用这张卡作为素材召唤的怪兽 `d` 填好的效果：「比那只怪兽攻击力低的怪兽」（`Than.own`，召唤成功时的攻击力）；
别的效果不变 -/
def TrigEffect.madeFor (d : Made) : TrigEffect → TrigEffect
  | .sendMonster h => .sendMonster { h with than := h.than.map fun z => { z with own := d.atk } }
  | e => e

/-- 时点说的召唤的怪兽（`Pend.sum`） -/
def Cause.sum : Cause → Option Nat
  | .made d => some d.id
  | _ => none

/-- 效果按时点填好（`TrigEffect.madeFor`） -/
def Cause.fill : Cause → TrigEffect → TrigEffect
  | .made d, e => e.madeFor d
  | _, e => e

/-- 卡 `x` 送去墓地（除外、离场）时诱发的它的效果 `b`：在墓地（除外状态、手卡）里发动，由持有者发动，和从场上送去墓地时诱发的
别的效果一样（`Monster.fires`；`Pend.mon` 是 `none`，效果无效了的怪兽的记着编号）；把自己特殊召唤的话记着那张卡
（`Pend.rise`；「离场的场合除外」的卡除外之后没有那个记号了，`Card.settled`）；魔法陷阱卡的是魔法陷阱卡的效果；
作为素材召唤的怪兽记在 `Pend.sum`，效果按它填好（`Cause.fill`） -/
def Burial.pend (b : Burial) (x : Fell) : Pend :=
  { who := x.who, name := x.card.name, effect := x.cause.fill b.effect, optional := b.optional, once := b.once,
    sum := x.cause.sum,
    canMiss := b.canMiss, mon := x.id, cond := b.cond, follow := b.follow, key := some b.key,
    spellFx := !x.card.isMonster,
    rise := b.rise.map fun r =>
      { card := if b.ban then x.card.settled else x.card,
        place := if b.ban then .banished 0 else if b.hand then .hand else .grave 0, rise := r }
    cost := b.cost, oath := b.oath }

/-- 被丢弃去墓地时诱发的效果是这样的吗（`BuryHow.discarded`；参数和 `Card.discardFires` 一样） -/
def BuryHow.byDiscard (h : BuryHow) (byEffect byOpp : Bool) : Bool :=
  match h with
  | .discarded e o => (!e || byEffect) && (!o || byOpp)
  | _ => false

/-- `who` 一方的手卡 `c` 被丢弃去墓地时诱发的它的「这张卡被丢弃去墓地的场合」的效果（`BuryHow.discarded`） -/
def Card.buryDiscard (who : Side) (byEffect byOpp : Bool) (c : Card) : List Pend :=
  match c.burial with
  | some b =>
    if b.how.byDiscard byEffect byOpp then [b.pend { who, side := who, card := c, «from» := .hand, why := .sent }]
    else []
  | none => []

/-- `who` 一方的手卡 `c` 被丢弃去墓地时诱发的效果（`TrigWhen.discarded`、`Card.buryDiscard`）：`byEffect` 为真表示被效果丢弃
（不是作为代价丢弃），`byOpp` 为真表示被对方的效果丢弃（ygopro：`bit.band(r,0x4040)==0x4040`、`rp==1-tp`）。
在墓地里发动（`Pend.mon` 是 `none`），由持有者发动 -/
def Card.discardFires (who : Side) (byEffect byOpp : Bool) (c : Card) : List Pend :=
  match c.kind with
  | .monster spec =>
    match spec.trigger with
    | some t =>
      match t.when with
      | .discarded e o =>
        if (!e || byEffect) && (!o || byOpp) then
          [{ who, name := c.name, effect := t.effect, optional := t.optional, once := t.once, canMiss := t.canMiss,
             follow := t.follow, each := t.each, cost := t.cost, oath := t.oath }]
        else []
      | _ => c.buryDiscard who byEffect byOpp
    | none => c.buryDiscard who byEffect byOpp
  | _ => []

/-- `who` 一方丢弃去墓地的手卡 `cs` 诱发的效果（`Card.discardFires`） -/
def discardFires (who : Side) (byEffect byOpp : Bool) (cs : List Card) : List Pend :=
  cs.flatMap (Card.discardFires who byEffect byOpp)

/-- 待处理的诱发效果的顺序：必发效果、选发效果、手卡里的选发效果（`Pend.inHand`；不公开的，ygopro 的
`CHAIN_HAND_TRIGGER`），每一类回合玩家的在前面 -/
def Pend.rank (p : Pend) : Nat :=
  (if p.optional then if p.inHand then 4 else 2 else 0) + (if p.who == .mine then 0 else 1)

/-- 同时诱发的效果组成连锁的顺序（`Pend.rank`）：回合玩家的必发效果、对手的必发效果、回合玩家的选发效果、对手的选发效果，
最后是回合玩家手卡里的、对手手卡里的。同一类里的顺序由控制者在发动时决定（见 `Action.trigger`），这里先按诱发的顺序排着。 -/
def segoc (l : List Pend) : List Pend :=
  l.filter (·.rank == 0) ++ l.filter (·.rank == 1) ++ l.filter (·.rank == 2) ++ l.filter (·.rank == 3) ++
    l.filter (·.rank == 4) ++ l.filter (·.rank == 5)

/-- 这些效果诱发了 -/
def State.addPending (s : State) (ps : List Pend) : State := { s with pending := segoc (s.pending ++ ps) }

/-- 会错过时点的效果：「……时，可以……」的选发效果 -/
def Pend.misses (p : Pend) : Bool := p.optional && p.canMiss

/-- **错过时点**：效果诱发之后又发生了别的事（作为召唤的解放送去墓地之后召唤，连锁的一环结算之后
还要结算下一环，「破坏，然后给与伤害」……），诱发了的「……时，可以……」的效果都不能发动了；已经离场、还没有看过的怪兽
（`State.losses`）记下来（`Loss.missed`） -/
def State.missTiming (s : State) : State :=
  { s with pending := s.pending.filter fun p => !p.misses, losses := s.losses.map fun x => { x with missed := true } }

/-- 第 `n` 只以后离场的怪兽是因为规则送去墓地的（`Sweep.rule`；ygopro 的 `REASON_RULE`），不是因为卡的效果 -/
def State.ruled (s : State) (n : Nat) : State :=
  { s with losses := s.losses.take n ++ (s.losses.drop n).map fun x => { x with why := .rule } }

/-! ## 封锁陷阱卡 -/

/-- 召唤之际的怪兽（已经放在场上了，还没有召唤成功，`Event.summoning`）：它们的持续效果还不适用 -/
def State.summoningIds (s : State) : List Nat :=
  match s.window with
  | some (.summoning ids ..) => ids
  | _ => []

/-- 场上有表侧表示的人造人-念力震慑者（`MonsterSpec.noTraps`；召唤之际的不算） -/
def State.jinzoOn (s : State) : Bool :=
  [Side.mine, .opp].any fun who => (s.player who).monsters.any fun m =>
    m.faceUp && m.spec.noTraps && !s.summoningIds.contains m.id

/-- `who` 一方现在不能发动魔法·陷阱卡吗：对方场上表侧表示的古代的机械巨人（`MonsterSpec.noSTOnAttack`）是这个
战斗阶段最后宣言攻击的怪兽（`State.lastAttacker`） -/
def State.stLock (s : State) (who : Side) : Bool :=
  (s.player who.other).monsters.any fun m => m.faceUp && m.spec.noSTOnAttack && s.lastAttacker == some m.id

/-- 场上的陷阱卡的效果无效吗：场上有表侧表示的人造人-念力震慑者（`MonsterSpec.noTraps`），或者有编号不是 `self` 的
表侧表示的王宫的通告（`Aura.negateTraps`）。`self` 是这张陷阱卡在魔法与陷阱区的编号（连锁上结算的陷阱卡是 `none`）。
王宫的通告自己被无效了也照样算：那时别的陷阱卡反正也被无效了（人造人-念力震慑者，或者另一张王宫的通告：
ygopro 里两张王宫的通告总有一张的效果适用） -/
def State.trapsOff (s : State) (self : Option Nat) : Bool :=
  s.jinzoOn || [Side.mine, .opp].any fun who => (s.player who).spellTraps.any fun c =>
    c.faceUp && some c.id != self && c.card.kind.auras.contains .negateTraps

/-- `who` 一方现在不能发动陷阱卡吗：鹰眼通常召唤成功之后这次连锁还没结束（`State.noTrapChain`），
场上有表侧表示的人造人-念力震慑者（`State.jinzoOn`），或者战斗阶段里对方场上有表侧表示的漆黑的战士 狼人
（`MonsterSpec.foeNoTrapsInBattle`；召唤之际的不算） -/
def State.trapLock (s : State) (who : Side) : Bool :=
  s.noTrapChain || s.jinzoOn || (s.phase == .battle && (s.player who.other).monsters.any fun m =>
    m.faceUp && m.spec.foeNoTrapsInBattle && !s.summoningIds.contains m.id)

/-- 魔法与陷阱区的卡 `c` 是效果被无效的陷阱卡（`State.trapsOff`）：持续效果不适用，连着的怪兽离场时它不破坏，
它离场时连着的怪兽也不破坏（`State.release`、`State.removeSpellTraps`；苏生之魂这样 `Bond.always` 的卡照样破坏） -/
def State.auraOff (s : State) (c : SetCard) : Bool := c.card.kind.isTrap && s.trapsOff (some c.id)

/-! ## 离场 -/

/-- 场上的卡离场：送去墓地，或者（`banish` 为真时）除外。灵摆怪兽卡不送去墓地，表侧表示加入额外卡组
（`Player.extraUp`） -/
def Player.put (p : Player) (banish : Bool) (cs : List Card) : Player :=
  if banish then { p with banished := p.banished ++ cs }
  else { p with grave := p.grave ++ cs.filter (!·.isPendulum), extraUp := p.extraUp ++ cs.filter (·.isPendulum) }

/-- 送去墓地（超量素材：灵摆怪兽也送去墓地） -/
def Player.bury (p : Player) (cs : List Card) : Player := { p with grave := p.grave ++ cs }

/-- 从场上送去墓地的怪兽 `m` 离场的原因：`destroyed` 为假的话不是被破坏，是 `why`（解放；作为同调、连接、融合素材；
送去墓地）；被破坏的话看它记着的
`Monster.byBattle`（被战斗破坏）、`Monster.byRule`（被规则破坏），都没有的话是被卡的效果破坏 -/
def Monster.gone (m : Monster) (destroyed : Bool) (why : Gone := .released) : Gone :=
  if !destroyed then why
  else if m.byBattle then .battle else if m.byRule then .rule else .effect

/-- 被破坏（送去墓地）的怪兽会送去墓地吗：衍生物消失，灵摆怪兽表侧表示加入额外卡组，「从场上离开的场合除外」的怪兽除外 -/
def Monster.goesToGrave (m : Monster) : Bool := !m.token && m.spec.scale.isNone && !m.outcast

/-- 记下 `side` 一方的怪兽 `ms` 离场（`State.losses`；`banish`、`destroyed`、`why` 见 `State.toGrave`）：
场上的卡的「怪兽被破坏时」「怪兽送去墓地时」的效果之后看它们（`State.mourn`） -/
def State.lose (s : State) (side : Side) (ms : List Monster) (banish destroyed : Bool) (why : Gone) : State :=
  { s with losses := s.losses ++ ms.map fun m =>
      { side, mon := m, why := m.gone destroyed why, broke := destroyed && !banish, grave := !banish && m.goesToGrave,
        before := s.nextId, ban := (banish || m.outcast) && !m.token } }

/-- 把 `side` 一方控制的这些怪兽送去墓地（`banish` 为真时除外；`destroyed` 为真时是被破坏的，否则原因是 `why`：
解放，作为同调、连接、融合素材，送去墓地，见 `Monster.gone`）：
持有者是自己的进自己的墓地，
对手持有的（`foreign`）进对方的墓地（灵摆怪兽表侧表示加入持有者的额外卡组，`Player.put`）；衍生物（`Monster.token`）消失。
它们下面的超量素材送去持有者的墓地（除外时也是送去墓地；灵摆怪兽也一样）。
送去墓地时诱发的效果诱发（超量素材不是「从场上送去墓地」，不诱发）。记下它们离场了（`State.lose`）。 -/
def State.toGrave (s : State) (side : Side) (ms : List Monster) (banish destroyed : Bool)
    (why : Gone := .released) : State :=
  let cs := ms.filter (!·.token)
  let own := (cs.filter (fun m => !m.foreign)).map Monster.toCard
  let other := (cs.filter (fun m => m.foreign)).map Monster.toCard
  let mats := ms.flatMap Monster.xyzMats
  let ownMats := (mats.filter fun x => !x.2).map Prod.fst
  let otherMats := (mats.filter fun x => x.2).map Prod.fst
  (((s.lose side ms banish destroyed why).modifyPlayer side fun p => (p.put banish own).bury ownMats).modifyPlayer
      side.other fun p => (p.put banish other).bury otherMats).addPending
    (if banish then [] else ms.flatMap fun m => m.fires side (.toGrave (m.gone destroyed why)))

/-- `side` 一方满足 `pred` 的怪兽全部离场（破坏，或者 `banish` 为真时除外，`sent` 为真时送去墓地：不是破坏）；
不处理连着它们的卡 -/
def State.dropMonsters (s : State) (side : Side) (pred : Monster → Bool) (banish : Bool := false)
    (sent : Bool := false) : State :=
  let ms := (s.player side).monsters
  (s.modifyPlayer side fun p => { p with monsters := p.monsters.filter (fun m => !pred m) }).toGrave
    side (ms.filter pred) banish (!sent) .sent

/-- `who` 一方控制的魔法陷阱卡 `c` 从场上送去墓地时诱发的效果（`Card.leaveAbility`）：`faceUp` 为真表示送去墓地之前
是表侧表示（连锁上的卡也是），`destroyed` 为真表示被破坏（被效果破坏，或者装备的怪兽离场、变成里侧表示时被规则破坏）。
在墓地里发动（`Pend.mon` 是 `none`），由控制它的一方发动；是魔法陷阱卡的效果（`Pend.spellFx`）。
除外的卡不诱发（调用的地方不调用这个）。`lost` 为真表示是因为装备的怪兽离场、变成里侧表示而被规则破坏，
`on` 为真表示那时装备着怪兽（`LeaveFx.byFx`、`LeaveFx.worn`） -/
def Card.leaveFires (who : Side) (faceUp destroyed : Bool) (c : Card) (lost on : Bool := false) : List Pend :=
  match c.leaveAbility with
  | some f =>
    if (!f.destroyed || destroyed) && (!f.faceUp || faceUp) && !c.outcast && !((f.byFx || f.worn) && lost) &&
        (!f.worn || on) then
      [{ who, name := c.name, effect := f.effect, optional := f.optional, once := f.nameOnce, canMiss := f.canMiss,
         spellFx := true, follow := f.follow, cost := f.cost }]
    else []
  | none => []

/-- `side` 一方魔法与陷阱区里满足 `pred` 的卡全部离场（`destroyed` 为真时是被破坏的）；不处理连着的怪兽。
送去墓地的话，「从场上送去墓地时」诱发的效果诱发（`Card.leaveFires`；`lost` 为真：是装备的怪兽离场了的卡） -/
def State.dropSpellTraps (s : State) (side : Side) (pred : SetCard → Bool) (banish : Bool := false)
    (destroyed : Bool := true) (lost : Bool := false) : State :=
  (s.modifyPlayer side fun p =>
    { p with spellTraps := p.spellTraps.filter (fun c => !pred c) }.put banish
      ((p.spellTraps.filter pred).map SetCard.card)).addPending
    (if banish then [] else ((s.player side).spellTraps.filter pred).flatMap fun c =>
      c.card.leaveFires side c.faceUp destroyed lost c.attached.isSome)

/-- 连着编号在 `ids` 里的怪兽的卡 -/
def SetCard.attachedTo (ids : List Nat) (c : SetCard) : Bool :=
  match c.attached with
  | some id => ids.contains id
  | none => false

/-- 和连着的怪兽同生共死的卡（活死人的呼声、过早的埋葬）：这张卡离场时，那只怪兽被破坏（怎么连着见 `Card.bond`）；
发动时装备的装备魔法只有写着「这张卡离场时，装备的怪兽除外」的（`Bond.banish`；爆炎穿击） -/
def SetCard.binds (c : SetCard) : Bool :=
  match c.card.kind.effect? with
  | some (.reborn ..) => !c.card.bond.loose
  | some (.attach ..) => c.card.bond.banish
  | _ => false

/-- 这张卡离场（`destroyed` 为真时是被破坏）时，连着的怪兽也离场：和怪兽同生共死的卡（`SetCard.binds`），
效果没有被无效（`off`；`Bond.always` 的卡不看：苏生之魂），只在被破坏时才这样的卡（`Bond.destroyed`：过早的埋葬）
要是被破坏 -/
def SetCard.takes (c : SetCard) (off destroyed : Bool) : Bool :=
  c.binds && (c.card.bond.always || !off) && (destroyed || !c.card.bond.destroyed)

/-- 双方魔法与陷阱区里满足 `pred` 的卡送去墓地（连着的怪兽离场了） -/
def State.detach (s : State) (pred : SetCard → Bool) : State :=
  (s.dropSpellTraps .mine pred false true true).dropSpellTraps .opp pred false true true

/-- 只在连着的怪兽被破坏时才离场的卡：活死人的呼声（不是装备魔法的 `SetCard.binds`）、六芒星之咒缚
（`Card.staysOnLeave`）。它的怪兽被除外、回到手卡、被解放、作为素材离场的话，它不连着怪兽留在场上（`State.release`）；
过早的埋葬是装备魔法、暗之咒缚、正统的血统（`Bond.strict`）写着「那只怪兽离场时」，照样送去墓地 -/
def SetCard.staysOn (c : SetCard) : Bool :=
  c.card.staysOnLeave || (c.binds && !c.card.kind.isEquip && !c.card.bond.strict)

/-- 连着编号在 `ids` 里的怪兽的卡 `c` 不再连着怪兽，留在场上：`stays` 为真时（怪兽不是被破坏而离场，
`c` 是活死人的呼声、六芒星之咒缚），或者 `c` 是效果被无效的陷阱卡（`off`） -/
def SetCard.release (ids : List Nat) (stays off : Bool) (c : SetCard) : SetCard :=
  if c.attachedTo ids && ((stays && c.staysOn) || off) then { c with attached := none } else c

/-- 编号在 `ids` 里的怪兽离场：双方魔法与陷阱区里连着它们的卡不再连着怪兽、留在场上的（`SetCard.release`）：
怪兽不是被破坏而离场（`banish` 为真：除外、回到手卡、被解放、作为素材）的话，活死人的呼声、六芒星之咒缚
（`SetCard.staysOn`）；效果被无效的陷阱卡（`State.auraOff`：ygopro 里「那只怪兽离场时，这张卡破坏」是
永续效果，效果无效的卡不处理；看的是离场之前，人造人-念力震慑者自己离场时也还无效）。其他的之后送去墓地 -/
def State.release (s : State) (ids : List Nat) (banish : Bool) : State :=
  let f := fun (p : Player) => { p with spellTraps := p.spellTraps.map fun c => c.release ids banish (s.auraOff c) }
  (s.modifyPlayer .mine f).modifyPlayer .opp f

/-- 同 `State.release`，效果是不是被无效按 `off` 判断：解放、作为素材的怪兽已经从怪兽区拿走了的时候，
用拿走之前的局面的 `State.auraOff`（`State.release_eq`） -/
def State.releaseWith (s : State) (ids : List Nat) (banish : Bool) (off : SetCard → Bool) : State :=
  let f := fun (p : Player) => { p with spellTraps := p.spellTraps.map fun c => c.release ids banish (off c) }
  (s.modifyPlayer .mine f).modifyPlayer .opp f

/-- `side` 一方满足 `pred` 的怪兽全部离场；连着它们的卡（装备卡、六芒星之咒缚、活死人的呼声）也送去墓地。
例外：怪兽被除外、送去墓地（`sent`：不是破坏）的话，活死人的呼声、六芒星之咒缚留在场上（`State.release`） -/
def State.removeMonsters (s : State) (side : Side) (pred : Monster → Bool) (banish : Bool := false)
    (sent : Bool := false) : State :=
  let ids := ((s.player side).monsters.filter pred).map Monster.id
  ((s.release ids (banish || sent)).dropMonsters side pred banish sent).detach (SetCard.attachedTo ids)

/-- 第 `n` 只之后记下的离场的怪兽是被连着的卡破坏的（`Loss.bound`） -/
def State.binding (s : State) (n : Nat) : State :=
  { s with losses := s.losses.take n ++ (s.losses.drop n).map fun x => { x with bound := true } }

/-- 离场的卡 `gone`（`SetCard.takes` 的卡）连着的怪兽离场：被破坏，`Bond.banish` 的卡（再融合）连着的怪兽被除外 -/
def State.dropBound (s : State) (gone : List SetCard) : State :=
  let ids := fun (b : Bool) => (gone.filter fun c => c.card.bond.banish == b).filterMap SetCard.attached
  let t := (s.removeMonsters .mine fun m => (ids false).contains m.id).removeMonsters .opp
    fun m => (ids false).contains m.id
  ((t.removeMonsters .mine (fun m => (ids true).contains m.id) true).removeMonsters .opp
    (fun m => (ids true).contains m.id) true).binding s.losses.length

/-! ## 从场上离开的场合除外 -/

/-- 手卡、卡组、额外卡组、墓地里「从场上离开的场合除外」的卡（`Card.outcast`）除外 -/
def Player.outcast (p : Player) : Player :=
  if (p.grave ++ p.hand ++ p.deck ++ p.extra ++ p.extraUp).all (!·.outcast) then p else
  { p with grave := p.grave.filter (!·.outcast), hand := p.hand.filter (!·.outcast), deck := p.deck.filter (!·.outcast),
           extra := p.extra.filter (!·.outcast), extraUp := p.extraUp.filter (!·.outcast),
           banished := p.banished ++
             ((p.grave ++ p.hand ++ p.deck ++ p.extra ++ p.extraUp).filter (·.outcast)).map Card.settled }

/-- **从场上离开的场合除外**（`Rise.ban`、`Monster.outcast`）：这样的怪兽离场时，不去墓地、手卡、卡组、额外卡组，除外。
模型里先照常离场（卡上带着记号 `Card.outcast`），每个动作之后（`State.adjust`）把带记号的卡除外：连锁的几环之间它还在
墓地里（简化；带记号的卡不能从墓地特殊召唤，见 `Card.canSpecial`） -/
def State.outcast (s : State) : State := (s.modifyPlayer .mine Player.outcast).modifyPlayer .opp Player.outcast

/-! ## 回到手卡 -/

/-- 卡回到手卡：额外卡组的怪兽卡回到额外卡组（`Card.isExtra`），其他的加入手卡（不再算正规召唤过，`Card.reset`） -/
def Player.takeBack (p : Player) (cs : List Card) : Player :=
  { p with hand := p.hand ++ (cs.filter (!·.isExtra)).map Card.reset, extra := p.extra ++ cs.filter (·.isExtra) }

/-- 卡回到卡组（放在最下面：卡组洗切不建模；几张一起的话后面的卡在上面，和 ygopro 的处理顺序一样，方便差分测试）：
额外卡组的怪兽卡回到额外卡组，都不再算正规召唤过（`Card.reset`） -/
def Player.sink (p : Player) (cs : List Card) : Player :=
  { p with deck := p.deck ++ ((cs.filter (!·.isExtra)).map Card.reset).reverse,
           extra := p.extra ++ (cs.filter (·.isExtra)).map Card.reset }

/-- 卡放到卡组最上面（额外卡组的怪兽卡回到额外卡组），和 `Player.sink` 一样都不再算正规召唤过 -/
def Player.stackTop (p : Player) (cs : List Card) : Player :=
  { p with deck := (cs.filter (!·.isExtra)).map Card.reset ++ p.deck,
           extra := p.extra ++ (cs.filter (·.isExtra)).map Card.reset }

/-- 墓地的第 `gs` 这几张卡离开墓地，按 `to` 除外、加入手卡（额外卡组的怪兽回到额外卡组，`Player.takeBack`）或者
回到卡组（`Player.sink`） -/
def Player.liftGrave (p : Player) (to : GraveTo) (gs : List Nat) : Player :=
  let q : Player := { p with grave := dropIdxs gs p.grave }
  match to with
  | .banish => { q with banished := p.banished ++ pickIdxs gs p.grave }
  | .hand => q.takeBack ((pickIdxs gs p.grave).map Card.reset)
  | .deck => q.sink (pickIdxs gs p.grave)
  | .top => q.stackTop (pickIdxs gs p.grave)

/-- 卡回到手卡（`Player.takeBack`）、卡组（`Player.sink`）或者卡组最上面（`Player.stackTop`） -/
def Player.back (p : Player) (to : Home) (cs : List Card) : Player :=
  match to with
  | .hand => p.takeBack cs
  | .deck => p.sink cs
  | .top => p.stackTop cs

@[simp] theorem Player.back_hand (p : Player) (cs : List Card) : p.back .hand cs = p.takeBack cs := rfl
@[simp] theorem Player.back_deck (p : Player) (cs : List Card) : p.back .deck cs = p.sink cs := rfl
@[simp] theorem Player.back_top (p : Player) (cs : List Card) : p.back .top cs = p.stackTop cs := rfl

/-- `side` 一方控制的这些怪兽回到持有者的手卡（`to`：或者卡组、卡组最上面；`Player.back`；对手持有的（`foreign`）回到对方那里；
衍生物消失），它们下面的超量素材送去持有者的墓地。不是送去墓地，「送去墓地时」的效果不诱发 -/
def State.toHand (s : State) (side : Side) (ms : List Monster) (to : Home := .hand) : State :=
  let cs := ms.filter (!·.token)
  let own := (cs.filter (fun m => !m.foreign)).map Monster.toCard
  let other := (cs.filter (fun m => m.foreign)).map Monster.toCard
  let mats := ms.flatMap Monster.xyzMats
  let ownMats := (mats.filter fun x => !x.2).map Prod.fst
  let otherMats := (mats.filter fun x => x.2).map Prod.fst
  (s.modifyPlayer side fun p => (p.back to own).bury ownMats).modifyPlayer side.other
    fun p => (p.back to other).bury otherMats

/-- `side` 一方的怪兽 `m` 回到手卡（`to`：或者卡组、卡组最上面；`List.erase`：只拿走一只）；连着它的装备卡、暗之咒缚、过早的埋葬送去墓地，
活死人的呼声、六芒星之咒缚不连着怪兽留在场上（`State.release`：不是被破坏） -/
def State.bounceMonster (s : State) (side : Side) (m : Monster) (to : Home := .hand) : State :=
  (((s.release [m.id] true).modifyPlayer side fun p => { p with monsters := p.monsters.erase m }).toHand
    side [m] to).detach (SetCard.attachedTo [m.id])

/-- `side` 一方盖放的魔法·陷阱卡全部回到手卡（局部性飓风）；盖放的卡没有连着怪兽 -/
def State.bounceSets (s : State) (side : Side) : State :=
  s.modifyPlayer side fun (p : Player) =>
    ({ p with spellTraps := p.spellTraps.filter SetCard.faceUp } : Player).takeBack
      ((p.spellTraps.filter fun (c : SetCard) => !c.faceUp).map SetCard.card)

/-- 用掉 `n` 次「会让局面变大的效果」（`Player.effectsLeft`） -/
def Player.spend (p : Player) (n : Nat) : Player := { p with effectsLeft := p.effectsLeft - n }

/-- 第 `i` 只怪兽宣言攻击（它已经攻击过 `n` 次）：攻击次数加 1，记下它（`Player.strikers`）；第 3 次以后每次用掉 1 次
`Player.effectsLeft` -/
def Player.declare (p : Player) (i n : Nat) : Player :=
  { p with monsters := updateAt (fun m => { m with attacks := m.attacks + 1 }) p.monsters i,
           strikers := p.strikers ++ (p.monsters[i]?.map Monster.seen).toList,
           effectsLeft := p.effectsLeft - (decide (2 ≤ n)).toNat }

/-- 到了 `u` 的时候，场上怪兽到这时为止的攻击力·守备力变化消失（`Monster.settled`） -/
def Player.settled (p : Player) (u : Until) : Player := { p with monsters := p.monsters.map (·.settled u) }

/-- 改变 `side` 一方编号为 `id` 的怪兽 -/
def State.updateMonster (s : State) (side : Side) (id : Nat) (f : Monster → Monster) : State :=
  s.modifyPlayer side fun p => { p with monsters := p.monsters.map fun m => if m.id == id then f m else m }

/-- `side` 一方满足 `pred` 的怪兽全部按 `f` 改变（`updateMonster` 的多只版本；分断之壁，`Effect.weaken`） -/
def State.updateMonsters (s : State) (side : Side) (pred : Monster → Bool) (f : Monster → Monster) : State :=
  s.modifyPlayer side fun p => { p with monsters := p.monsters.map fun m => if pred m then f m else m }

/-- 战斗阶段结束（进入主要阶段 2）：这回合攻击、进入过伤害步骤的（`Monster.battled`），有「这张卡攻击的场合，
战斗阶段结束时变成守备表示」（`MonsterSpec.defAtBattleEnd`）的表侧攻击表示的怪兽变成表侧守备表示；
双方怪兽「直到战斗阶段结束时」的攻击力·守备力变化消失（`Monster.settled`）；
最后宣言攻击的怪兽（`State.lastAttacker`）和攻击对象清空 -/
def State.endBattlePhase (s : State) : State :=
  { (s.modifyPlayer .mine (fun p => Player.settled { p with monsters := p.monsters.map fun m =>
      if m.spec.defAtBattleEnd && m.battled && m.pos == .attack then { m with pos := .defense } else m } .battle)
        ).modifyPlayer .opp (·.settled .battle) with
    phase := .main2, lastAttacker := none, lastTarget := none }

/-- 攻击结束了：双方怪兽「直到伤害步骤结束时」的攻击力·守备力变化消失（`Monster.settled`）。伤害步骤结束时诱发的效果、
战斗破坏之后诱发的效果都处理完了才消失（`State.afterChain`）；攻击被无效的话也消失。
ygopro 的 `process_battle_command` 每次攻击结束时都 `reset_phase(PHASE_DAMAGE)`。
连锁里战斗阶段结束了（攻击无力化，`State.endBattle`）之后才适用的变化，连锁处理完的时候全部消失。没有这样的怪兽的话不变。
伤害步骤里有「战斗阶段结束」的效果处理过（`State.bpOver`）的话，战斗阶段结束（`State.endBattlePhase`） -/
def State.lull (s : State) : State :=
  if s.bpOver && s.phase == .battle then s.endBattlePhase
  else if s.me.monsters.any Monster.waning || s.opp.monsters.any Monster.waning then
    let u := if s.phase == .battle then .damage else .battle
    (s.modifyPlayer .mine (·.settled u)).modifyPlayer .opp (·.settled u)
  else s

/-- 改变 `side` 一方编号为 `id` 的第一只怪兽（场上的怪兽编号各不相同，所以就是那只怪兽） -/
def State.updateFirst (s : State) (side : Side) (id : Nat) (f : Monster → Monster) : State :=
  match (s.player side).monsters.findIdx? (·.id == id) with
  | some i => s.modifyPlayer side fun p => { p with monsters := updateAt f p.monsters i }
  | none => s

/-- 用效果（或者因为受到攻击）变成表侧表示 `pos`：原来是里侧表示的话记下来（`Monster.turnedUp`） -/
def Monster.turn (m : Monster) (pos : Position) : Monster :=
  { m with pos, turnedUp := m.turnedUp || m.pos == .faceDown }

/-- `side` 一方编号为 `id` 的怪兽变成表侧表示 `pos`；原来是里侧表示的话，它的反转效果诱发（`Monster.turnedUp`；
`quiet` 为真时不诱发，`PosMap.quiet`） -/
def State.flipTo (s : State) (side : Side) (id : Nat) (pos : Position) (quiet : Bool := false) : State :=
  match (s.player side).monster? id with
  | some m =>
    let t := s.updateMonster side id (·.turn pos)
    if m.pos == .faceDown && !quiet then t.addPending (m.fires side .flip) else t
  | none => s

/-- 改变表示形式的效果 `p` 改变怪兽 `m` 的表示形式吗（连接怪兽不能改变表示形式） -/
def PosMap.moves (p : PosMap) (m : Monster) : Bool :=
  !m.spec.isLink && (p.apply m.pos).isSome && p.series.all m.series.contains

/-- `side` 一方编号为 `id` 的怪兽按 `p` 改变表示形式（`State.flipTo`：里侧表示的翻开时反转效果诱发）；
`p` 不改变它现在的表示形式的话不变 -/
def State.reposAt (s : State) (p : PosMap) (side : Side) (id : Nat) : State :=
  match (s.player side).monster? id with
  | some m =>
    if m.spec.isLink then s else
      match p.apply m.pos with
      | some pos => s.flipTo side id pos p.quiet
      | none => s
  | none => s

/-- `side` 一方满足 `hit` 的怪兽全部按 `p` 改变表示形式（从左到右；一起翻开的怪兽的反转效果按这个顺序诱发） -/
def State.reposAll (s : State) (p : PosMap) (side : Side) (hit : Monster → Bool := fun _ => true) : State :=
  (((s.player side).monsters.filter hit).map (·.id)).foldl (fun t id => t.reposAt p side id) s

/-- `p` 只改变进行中的战斗的攻击对象的话（`PosMap.struck`），怪兽 `m` 是它吗 -/
def State.posHits (s : State) (p : PosMap) (m : Monster) : Bool := !p.struck || s.battle.any (·.target == some m.id)

/-- 减少 `n` 基本分（最低为 0）：受到伤害，支付基本分 -/
def Player.damage (p : Player) (n : Nat) : Player := { p with lp := p.lp - n }

def Player.heal (p : Player) (n : Nat) : Player := { p with lp := p.lp + n }

/-- 从卡组抽 `n` 张（卡组不够就抽完为止） -/
def Player.draw (p : Player) (n : Nat) : Player :=
  { p with hand := p.hand ++ p.deck.take n, deck := p.deck.drop n }

/-- 把卡组最上面 `n` 张送去墓地（卡组不够就送到没有为止；ygopro 的 `Duel.DiscardDeck`：从最上面一张一张送去） -/
def Player.mill (p : Player) (n : Nat) : Player :=
  { p with deck := p.deck.drop n, grave := p.grave ++ p.deck.take n }

/-- 天使的施舍的结算：抽 `n` 张，然后丢弃第 `hs` 张手卡（编号是抽卡之后的手卡：抽到的卡排在原来的手卡后面） -/
def Player.drawDiscard (p : Player) (n : Nat) (hs : List Nat) : Player :=
  let q := p.draw n
  { q with hand := dropIdxs hs q.hand, grave := q.grave ++ pickIdxs hs q.hand }

/-- 天使的施舍丢弃的选法合法吗：卡组有 `n` 张以上（抽到的不足 `n` 张的话不丢弃），`hs` 从小到大、都在抽卡之后的手卡里，
张数是 `m`（手卡不够的话是全部） -/
def Player.discardOk (p : Player) (n m : Nat) (hs : List Nat) : Bool :=
  decide (n ≤ p.deck.length) && strictlyIncreasing hs && hs.all (· < p.hand.length + n) &&
    hs.length == min m (p.hand.length + n)

/-- 暗之诱惑的结算：抽 `n` 张，然后把第 `hs` 张手卡（编号是抽卡之后的手卡）除外 -/
def Player.drawBanish (p : Player) (n : Nat) (hs : List Nat) : Player :=
  let q := p.draw n
  { q with hand := dropIdxs hs q.hand, banished := q.banished ++ pickIdxs hs q.hand }

/-- 暗之诱惑的结算，手卡没有能除外的卡：抽 `n` 张，然后手卡全部送去墓地 -/
def Player.drawLose (p : Player) (n : Nat) : Player :=
  let q := p.draw n
  { q with hand := [], grave := q.grave ++ q.hand }

/-- 暗之诱惑除外的选法合法吗：卡组有 `n` 张以上，选的是抽卡之后的手卡里 1 张满足 `f` 的卡 -/
def Player.drawBanishOk (p : Player) (n : Nat) (f : CardFilter) (hs : List Nat) : Bool :=
  decide (n ≤ p.deck.length) && match hs with
    | [i] => ((p.draw n).hand[i]?).any f.matches
    | _ => false

/-- 手卡的第 `hs` 张丢弃、送去墓地，或者放回卡组最下面、最上面，或者除外再抽 1 张（`More.toss`） -/
def Player.toss (p : Player) (to : Toss) (hs : List Nat) : Player :=
  match to with
  | .bottom => { p with hand := dropIdxs hs p.hand, deck := p.deck ++ pickIdxs hs p.hand }
  | .top => { p with hand := dropIdxs hs p.hand, deck := pickIdxs hs p.hand ++ p.deck }
  | .trade => ({ p with hand := dropIdxs hs p.hand, banished := p.banished ++ pickIdxs hs p.hand } : Player).draw 1
  | _ => { p with hand := dropIdxs hs p.hand, grave := p.grave ++ pickIdxs hs p.hand }

/-- `More.toss` 现在能选吗：除外手卡再抽 1 张的话卡组要有卡 -/
def Player.tossable (p : Player) (to : Toss) : Bool := to != .trade || !p.deck.isEmpty

/-- `More.toss` 的选法合法吗：手卡里 1 张满足 `f` 的卡 -/
def Player.tossOk (p : Player) (f : CardFilter) (hs : List Nat) : Bool :=
  match hs with
  | [i] => (p.hand[i]?).any f.matches
  | _ => false

/-- 苦涩的决断（`More.dupe`）能选卡组的第 `i` 张卡吗：满足 `f`，卡组里还有别的同名卡 -/
def Player.dupeOk (p : Player) (f : CardFilter) (i : Nat) : Bool :=
  match p.deck[i]? with
  | some c => f.matches c && (p.deck.eraseIdx i).any (·.call == c.call)
  | none => false

/-- 苦涩的决断的结算：卡组的卡 `c` 送去墓地，卡组里（最上面的）1 张同名卡加入手卡 -/
def Player.dupe (p : Player) (c : Card) : Player :=
  let d := p.deck.erase c
  match d.find? (·.call == c.call) with
  | some e => { p with deck := d.erase e, grave := p.grave ++ [c], hand := p.hand ++ [e] }
  | none => { p with deck := d, grave := p.grave ++ [c] }

/-- `xs` 的每一个长度是 `k` 的排列 -/
def orders : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, xs => xs.flatMap fun x => (orders k (xs.erase x)).map (x :: ·)

/-- 重新排列卡组最上面的 `n` 张（`More.sort`）的顺序 `is` 合法吗：最上面的（最多）`n` 张每张一次；`need` 为真时卡组要有 `n` 张 -/
def Player.sortOk (p : Player) (n : Nat) (need : Bool) (is : List Nat) : Bool :=
  !p.deck.isEmpty && (!need || decide (n ≤ p.deck.length)) && is.isPerm (List.range (min n p.deck.length))

/-- 卡组最上面的 `n` 张按 `is` 的顺序放回最上面 -/
def Player.sortTop (p : Player) (n : Nat) (is : List Nat) : Player :=
  { p with deck := is.filterMap ((p.deck.take n)[·]?) ++ p.deck.drop n }

/-- 用效果盖放（`More.lay`）能选卡 `c` 吗：满足条件，是魔法·陷阱卡 -/
def Lay.takes (z : Lay) (c : Card) : Bool := (z.f.matches c || z.alt.any (·.matches c)) && !c.isMonster

/-- 结算时再选卡的效果（`Effect.more`）选 `t`：不合法的话是 `none`。「可以抽 `n` 张」选抽是 `.alt 0` -/
def Player.moreRef (p : Player) (m : More) (t : Target) : Option Ref :=
  match m, t with
  | .toss f to, .discard hs => if p.tossOk f hs && p.tossable to then some (.discard hs) else none
  | .mayDraw n, .alt 0 => if n ≤ p.deck.length then some (.cards []) else none
  | .dupe f, .deck i false => if p.dupeOk f i then (p.deck[i]?).map fun c => .card true c false else none
  | _, _ => none

/-- 结算时再选卡的效果（`Effect.more`）能选的：手卡的每一张、抽卡（`.alt 0`）、卡组的每一张 -/
def Player.moreTargets (p : Player) (m : More) : List Target :=
  match m with
  | .toss .. => (List.range p.hand.length).map fun i => .discard [i]
  | .mayDraw _ => [.alt 0]
  | .dupe _ => (List.range p.deck.length).map fun i => .deck i false
  | _ => []

/-- 双方各自从手卡选卡送去墓地（`Deal`）的时候一方的处理：抽 `d.first` 张，第 `hs` 张手卡（编号是抽卡之后的手卡）
送去墓地，再抽 `d.last` 张 -/
def Player.deal (p : Player) (d : Deal) (hs : List Nat) : Player := (p.drawDiscard d.first hs).draw d.last

/-- 双方各自从手卡选卡送去墓地（`Deal`）的时候一方的选法合法吗：抽得到 `d.first` 张的话选 `d.lose` 张
（`Player.discardOk`）；抽不到的话不丢弃，只能选空的 -/
def Player.dealOk (p : Player) (d : Deal) (hs : List Nat) : Bool :=
  if d.first ≤ p.deck.length then p.discardOk d.first d.lose hs else hs.isEmpty

/-- 手札抹杀、变形壶：丢弃全部手卡，然后抽丢弃的张数（`n = some k` 时抽 `k` 张；卡组不够就抽完为止） -/
def Player.handReset (p : Player) (n : Option Nat) : Player :=
  ({ p with hand := [], grave := p.grave ++ p.hand } : Player).draw (n.getD p.hand.length)

/-! ## 誓约（「发动的回合，自己不能……」） -/

/-- 这回合特殊召唤过怪兽 -/
def Player.specialSummoned (p : Player) : Bool := !p.specials.isEmpty

/-- 这回合不能进行战斗阶段 -/
def Player.noBattle (p : Player) : Bool := p.oaths.any (·.noBattle)

/-- 这回合不能通常召唤、盖放 -/
def Player.noNormal (p : Player) : Bool := p.oaths.any (·.noNormal)

/-- 这回合不能通常召唤（表侧表示）、反转召唤（盖放可以；替罪羊、迷途的羔羊） -/
def Player.noSummon (p : Player) : Bool := p.oaths.any (·.noSummon)

/-- 发动了有誓约 `o` 的卡或效果：有限制的话记下来（这回合之后不能做那件事） -/
def Player.swearOath (p : Player) (o : Oath) : Player :=
  { p with oaths := if o.any then p.oaths ++ [o] else p.oaths }

/-- 「除了……以外的自己的怪兽不能攻击」（`Oath.atkOnly`）让自己的怪兽 `m` 不能攻击吗 -/
def Player.stills (p : Player) (m : Monster) : Bool := p.oaths.any fun o => o.atkOnly.any fun f => !f.matches m.seen

/-- 这回合自己的怪兽 `m` 不能宣言攻击吗：「不能宣言攻击」（`Oath.noDeclare`）、`Player.stills` -/
def Player.mute (p : Player) (m : Monster) : Bool := p.oaths.any (·.noDeclare) || p.stills m

/-! ## 持续效果 -/

/-- 场上的怪兽 `m` 是这种怪兽吗（`MonsterSpec.isType`）：没有再度召唤的二重怪兽表侧表示的时候才当作通常怪兽
（ygopro 的 `Auxiliary.EnableDualAttribute`），里侧表示的时候是效果怪兽 -/
def Monster.isType (m : Monster) (k : MonType) : Bool :=
  (m.spec.isType k && !(k == .normal && m.asleep && !m.faceUp)) || (k == .effect && m.asleep && !m.faceUp) ||
    (k == .tuner && m.tune)

/-- 有效果、效果没有被无效的怪兽（`MonsterFilter.fx`）：不是通常怪兽（没有再度召唤的二重怪兽也是通常怪兽），
不是没有效果的额外卡组怪兽、仪式怪兽，效果没有被无效 -/
def Monster.active (m : Monster) : Bool := !(m.isType .normal || m.spec.plain || m.muted)

/-- `who` 一方的卡的条件 `f` 对 `side` 一方的怪兽 `m` 成立吗（不看攻击力） -/
def MonsterFilter.matches (f : MonsterFilter) (who side : Side) (m : Monster) : Bool :=
  (f.faceDown || m.faceUp) && (f.races.isEmpty || f.races.contains m.spec.race) &&
    (f.attrs.isEmpty || f.attrs.contains m.spec.attr) && decide (f.minLevel ≤ m.level) &&
    levelMax f.maxLevel m.level && (!m.faceUp || !f.notAttrs.contains m.spec.attr) &&
    !f.notRaces.contains m.spec.race && (f.names.isEmpty || f.names.contains m.call) &&
    (match f.series with
     | some x => m.series.contains x || f.orSeries.any m.series.contains
     | none => true) &&
    (match f.defense with
     | some d => (m.pos != .attack) == d
     | none => true) &&
    (match f.type with
     | some k => m.isType k || f.orType.any m.isType
     | none => true) && f.notType.all (fun k => !m.isType k) && !f.notNames.contains m.call &&
    (!f.noMats || m.xyzMats.isEmpty) && (!f.mats || !m.xyzMats.isEmpty) &&
    ((!f.noFx || m.isType .normal || m.spec.plain) && (!f.fx || m.active)) &&
    ((!f.noToken || !m.token) && (f.came.ok m.sp && (!f.raised || m.advanced)) &&
      !f.notSeries.any m.series.contains) &&
    (f.maxRank.all (fun n => decide (m.spec.rank ≤ n)) && decide (f.minRank ≤ m.spec.rank)) &&
    match f.side with
    | some r => side == (if r == .mine then who else who.other)
    | none => true

/-- 以满足 `f` 的怪兽为对象破坏的效果（`Effect.destroyMonster`）结算时，对象还满足条件吗：有表示形式的条件的话
还是那种表示形式（盾碎、白衣忍者、电子化体操员的 `IsDefensePos`、`IsPosition(POS_FACEUP_ATTACK)`），有怪兽的种类的条件的话
还是表侧表示（融合体驱除装置、仪式降临封印之书、银河风暴的 `IsFaceup`），写了 `held` 的话还是表侧表示、等级还在范围里
（碎纸机器人）。别的条件结算时不再看 -/
def MonsterFilter.stillOk (f : MonsterFilter) (m : Monster) : Bool :=
  (match f.defense with
   | some d => (m.pos != .attack) == d
   | none => true) &&
    ((f.type.isNone || m.faceUp) &&
      (!f.held || (m.faceUp && decide (f.minLevel ≤ m.level) && levelMax f.maxLevel m.level)))

/-- `who` 发动的效果能以 `side` 一方场上表侧表示（`faceUp`）或里侧表示的卡为对象吗（`FieldFilter` 里一方和表示形式的条件；
怪兽还是魔法陷阱卡另外看）；是发动的怪兽自己（`FieldFilter.me`）的话没有能选的卡 -/
def FieldFilter.ok (f : FieldFilter) (who side : Side) (faceUp : Bool) : Bool :=
  ((if faceUp then f.faceUp else f.faceDown) && !f.me) &&
    match f.side with
    | some r => side == (if r == .mine then who else who.other)
    | none => true

/-- `Effect.sweep w` 的范围里有自己（`own`）或者对方魔法与陷阱区的卡 `c` 吗。灵摆区的怪兽卡当作魔法卡（不是通常、永续、装备
那些种类的；ygopro 的 `GetType` 在灵摆区是 `TYPE_PENDULUM+TYPE_SPELL`），表侧表示的满足 `w.spare` 的不算 -/
def Sweep.hits (w : Sweep) (own : Bool) (c : SetCard) : Bool :=
  (if own then w.mine else w.opp) && (if c.faceUp then w.faceUp else w.faceDown) &&
    !(w.noField && c.card.kind.isField) && !(c.faceUp && w.spare.any (·.matches c.card)) &&
    if c.card.isMonster then w.f.sort == .any || w.f.sort == .spell none || w.f.sort == .spellTrap
    else w.f.matches c.card

/-- `Effect.sweep w` 的范围里有自己（`own`）或者对方的怪兽 `m` 吗：表示形式，怪兽的条件（`Sweep.mon`），不是
「……以外的」那种怪兽（`Sweep.keep`） -/
def Sweep.hitsMonster (w : Sweep) (own : Bool) (m : Monster) : Bool :=
  w.monsters && (if own then w.mine else w.opp) && (if m.faceUp then w.faceUp else w.faceDown) &&
    w.mon.all (·.matches .mine (if own then .mine else .opp) m) &&
    !w.keep.any (·.matches .mine (if own then .mine else .opp) m)

/-- `Effect.sweep w` 结算时破坏自己（`own`）或者对方的怪兽 `m` 吗：在范围里（`Sweep.hitsMonster`），
「这张卡以外的」（`w.others`）的话不是发动的怪兽自己（这一环记着的 `r`） -/
def Sweep.strikes (w : Sweep) (r : Option Ref) (own : Bool) (m : Monster) : Bool :=
  w.hitsMonster own m && !(w.others && r == some (.monster m.id))

/-- `who` 发动的 `Effect.sweep w` 的范围里有卡吗（自己魔法与陷阱区的卡只算满足 `other` 的：不算发动的这张卡自己） -/
def Sweep.inRange (w : Sweep) (s : State) (who : Side) (other : SetCard → Bool) : Bool :=
  (s.player who).monsters.any (w.hitsMonster true) || (s.player who.other).monsters.any (w.hitsMonster false) ||
    (s.player who).spellTraps.any (fun c => w.hits true c && other c) ||
    (s.player who.other).spellTraps.any (w.hits false)

/-- `who` 发动的 `Effect.sweep w` 破坏几张魔法与陷阱区的卡 -/
def Sweep.count (w : Sweep) (s : State) (who : Side) : Nat :=
  (s.player who).spellTraps.countP (w.hits true) + (s.player who.other).spellTraps.countP (w.hits false)

/-- 卡 `cs` 能和条件 `fs` 一一对上吗：张数相同，每个条件对一张满足它的卡，不同的条件对不同的卡（召唤规则的代价
`ProcCost.banish`：「炎属性 1 只和水属性 2 只」） -/
def CardFilter.cover : List CardFilter → List Card → Bool
  | [], cs => cs.isEmpty
  | f :: fs, cs => (List.range cs.length).any fun k =>
    (cs[k]?.map f.matches).getD false && CardFilter.cover fs (cs.eraseIdx k)

/-- 作为代价一起选的卡 `cs` 之间的条件（`Among`）成立吗 -/
def Among.ok : Among → List Card → Bool
  | .any, _ => true
  | .each fs, cs => CardFilter.cover fs cs
  | .same, cs => cs.all fun c => cs.all fun d => c.call == d.call

/-- 誓约 `o` 禁止用方法 `how` 特殊召唤卡 `c`：不能特殊召唤（只限制从额外卡组的话，`how` 是从额外卡组），
`c` 不是「除了……以外」的那种怪兽，`how` 也不是例外的方法（「除了超量召唤以外」） -/
def Oath.forbids (o : Oath) (c : Card) (how : SpHow) : Bool :=
  o.noSpecial && (!o.spExtra || how.fromExtra) && !(o.spExcept.any (·.matches c)) && !o.spHows.contains how

/-- 这回合还能用方法 `how` 特殊召唤卡 `c`：发动过的卡的誓约都不禁止（`Oath.forbids`） -/
def Player.maySpecial (p : Player) (c : Card) (how : SpHow) : Bool := !p.oaths.any (·.forbids c how)

/-- 「1 回合只能特殊召唤 1 次」的卡 `c`（`MonsterSpec.spOnce`）这回合已经特殊召唤过了吗：看这回合特殊召唤成功的怪兽的卡名
（`Player.specials`；召唤被无效的不算，同时特殊召唤的几只同名怪兽算 1 次） -/
def Player.spSpent (p : Player) (c : Card) : Bool := c.spOnce && p.specials.any (·.card.name == c.name)

/-- 场上的怪兽对 `who` 一方的特殊召唤的封锁（`MonsterSpec.spLock`）：双方场上表侧表示、不在召唤之际的怪兽的；
「对方不能特殊召唤」（`MonsterSpec.spLockFoe`）的只算 `who` 的对方场上的。效果被无效的怪兽没有（`MonsterSpec.strip`） -/
def State.spLocks (s : State) (who : Side) : List Oath :=
  [Side.mine, .opp].flatMap fun w => (s.player w).monsters.filterMap fun m =>
    if m.faceUp && !s.summoningIds.contains m.id && (!m.spec.spLockFoe || w != who) then m.spec.spLock else none

/-- 场上的怪兽身上记着的、对 `who` 一方的限制（`Monster.bar`）：表侧表示在场上的（在哪一方的场上都算） -/
def State.bars (s : State) (who : Side) : List Oath :=
  [Side.mine, .opp].flatMap fun w => (s.player w).monsters.filterMap fun m =>
    if m.faceUp then (m.bar.filter (·.1 == who)).map (·.2) else none

/-- `who` 一方现在不能让卡 `c` 表侧表示出场吗：「场上只能有 1 张」（`Sole`；「自己场上只能有 1 张」只看 `who` 的场上）的
同名怪兽已经表侧表示在场上、不在召唤之际（ygopro 的 `field::check_unique_onfield`：通常召唤、反转召唤、表侧表示的特殊召唤
之前看，解放、作为素材的怪兽还在场上）。场上的那张效果被无效也算：想出场的这张自己写着（`Card.sole`）。卡名看场上的卡名
（`Monster.call`、`Card.fieldCall`）：亚马逊宠物仔虎在场上当作亚马逊宠物虎，和亚马逊宠物虎不能一起在场上（ygopro 里先有亚马逊宠物虎
的话仔虎还能出场，之后选 1 张留下，模型里不让它出场）。控制权变了、被效果翻开变成两张的话，ygopro 也选 1 张留下，模型里都留着 -/
def State.soleBars (s : State) (who : Side) (c : Card) : Bool :=
  [Side.mine, .opp].any fun w => (s.player w).monsters.any fun m =>
    (c.sole.on (w == who) || m.spec.sole.on (w == who)) && m.faceUp && m.call == c.fieldCall &&
      !s.summoningIds.contains m.id

/-- `who` 一方现在能用方法 `how` 特殊召唤卡 `c` 吗：发动过的卡的誓约（`Player.maySpecial`）和场上的怪兽的封锁
（`State.spLocks`、`State.bars`）都不禁止（ygopro：`EFFECT_CANNOT_SPECIAL_SUMMON`，选卡、发动和结算时都看当时的场面），
也不是「场上只能有 1 张」的第 2 张（`State.soleBars`）、「1 回合只能特殊召唤 1 次」的第 2 次（`Player.spSpent`） -/
def State.maySpecial (s : State) (who : Side) (c : Card) (how : SpHow) : Bool :=
  (s.player who).maySpecial c how && !(s.spLocks who ++ s.bars who).any (·.forbids c how) && !s.soleBars who c &&
    !(s.player who).spSpent c

def Mods.add (a b : Mods) : Mods :=
  ⟨a.atkUp + b.atkUp, a.atkDown + b.atkDown, a.defUp + b.defUp, a.defDown + b.defDown,
    a.piercing || b.piercing⟩

/-- `who` 一方场上的卡 `c` 的一个持续效果 `a` 对 `side` 一方的怪兽 `m` 的修正 -/
def Aura.mods (a : Aura) (c : SetCard) (who side : Side) (m : Monster) : Mods :=
  match a with
  | .stats f au ad du dd pi =>
    let hit := match c.attached with
      | some id => id == m.id
      | none => f.matches who side m
    if hit then ⟨au, ad, du, dd, pi⟩ else {}
  | .bind ad => if c.attached == some m.id then { atkDown := ad } else {}
  | .noAttack _ | .negateTraps | .direct | .battleProof | .per _ | .twice | .pair | .peace _ | .clash _ | .ward ..
  | .flux _
  | .exempt _ | .oneTribute _ | .gag .. | .moreNoAttack | .calm | .hush | .screen .. | .fixed .. | .toll .. => {}

/-- `who` 一方场上的卡 `c` 对 `side` 一方的怪兽 `m` 的修正（只作用于表侧表示的怪兽） -/
def SetCard.mods (c : SetCard) (who side : Side) (m : Monster) : Mods :=
  if c.faceUp && m.faceUp then
    c.card.kind.auras.foldl (fun (acc : Mods) a => acc.add (a.mods c who side m)) {}
  else {}

/-- `who` 一方场上的怪兽 `c` 的持续效果（`MonsterSpec.boosts`）对 `side` 一方的怪兽 `m` 的修正：
`c` 和 `m` 都表侧表示时才有 -/
def Monster.boostMods (c : Monster) (who side : Side) (m : Monster) : Mods :=
  if c.faceUp && m.faceUp then
    c.spec.boosts.foldl (fun (acc : Mods) b =>
      if b.f.matches who side m then acc.add { atkUp := b.atkUp, atkDown := b.atkDown } else acc) {}
  else {}

/-- 双方的魔法与陷阱区的卡的持续效果对 `side` 一方的怪兽 `m` 的修正（效果被无效的陷阱卡的不算，`State.auraOff`）。
`z` 是不算的来源（`Fix.seen`）：「攻击力变成……」的时候已经在场上的卡 -/
def State.mods (s : State) (side : Side) (m : Monster) (z : List Nat := []) : Mods :=
  let f := fun (who : Side) =>
    (s.player who).spellTraps.foldl
      (fun (acc : Mods) c => if s.auraOff c || z.contains c.id then acc else acc.add (c.mods who side m)) {}
  Mods.add (f .mine) (f .opp)

/-- 双方场上的怪兽的持续效果（`MonsterSpec.boosts`：加特姆士、超级流星）对 `side` 一方的怪兽 `m` 的攻击力修正
（`z` 是不算的来源，和 `State.mods` 一样） -/
def State.boost (s : State) (side : Side) (m : Monster) (z : List Nat := []) : Mods :=
  let f := fun (who : Side) =>
    (s.player who).monsters.foldl
      (fun (acc : Mods) c => if z.contains c.id then acc else acc.add (c.boostMods who side m)) {}
  Mods.add (f .mine) (f .opp)

/-- 连锁上 `side` 一方发动的卡（魔法陷阱卡、发动到灵摆区的灵摆怪兽卡；手坑和怪兽的效果是 `none`，不算）。
ygopro 里这些卡从发动到整个连锁结算完一直在场上（魔法与陷阱区、灵摆区），所以数场上的魔法陷阱卡时也要数它们
（新空间侠·火焰甲虫、龙脉栖息者、内置式机枪）。结算连锁时 `chain` 是还没有结算完的各环：
正在结算的一环和它下面的各环（`State.resolveFrom`），魔法筒结算时自己也还在场上；
已经结算完、送去了墓地的卡记在 `leaving` 里，也要数（内置式机枪结算时，先结算的突进还在场上） -/
def State.chainCards (s : State) (side : Side) : List Card :=
  s.chain.filterMap (fun l => if l.who == side then l.card else none) ++
    s.leaving.filterMap fun (w, c) => if w == side then some c else none

/-- `side` 一方墓地里的卡，数张数的时候用：连锁上已经结算完的卡（`State.leaving`）模型里已经放进墓地了，但是要整条连锁结算完
才离场，这时还不在墓地里，不算（ygopro 也是最后才把它们送去墓地）。没有在结算连锁的话就是整个墓地 -/
def State.graveNow (s : State) (side : Side) : List Card :=
  s.leaving.foldl (fun g x => if x.1 == side then g.erase x.2 else g) (s.player side).grave

/-- 怪兽 `m` 满足 `f` 的超量素材的数值 `v` 的合计 -/
def Monster.matSum (m : Monster) (f : CardFilter) (v : MonsterSpec → Nat) : Nat :=
  (m.xyzMats.map fun x =>
    match x.1.kind with
    | .monster spec => if f.matches x.1 then v spec else 0
    | _ => 0).sum

/-- 怪兽 `m` 的这种数值（`StatPer.sum`；等级是现在的，`Monster.level`：超量怪兽、连接怪兽是 0，
超量怪兽以外的 `MonsterSpec.rank` 是 0；超量素材的攻击力、守备力是卡上写的，「？」的是 0） -/
def StatSum.of (v : StatSum) (m : Monster) : Nat :=
  match v with
  | .level => m.level
  | .rank => m.spec.rank
  | .link => m.spec.linkRating
  | .dfn => m.origDfn
  | .atk => m.origAtk
  | .stars => m.level + m.spec.rank
  | .mats f => m.xyzMats.countP fun x => f.matches x.1
  | .matAtk f => m.matSum f (·.atk)
  | .matDfn f => m.matSum f (·.dfn)

/-- 「这张卡的攻击力·守备力上升作为素材的……的攻击力·守备力的合计」（十二兽）：守备力上升的是守备力的合计 -/
def StatPer.forDfn (p : StatPer) : StatPer :=
  { p with sum := p.sum.map fun
      | .matAtk f => .matDfn f
      | v => v }

/-- 「每有 1 张……，攻击力上升」的张数（`StatPer`）：`side` 一方的怪兽 `m` 的控制者看来，
数的地方里满足条件的卡（场上的只数表侧表示的怪兽和魔法与陷阱区的表侧表示的卡，`faceDown` 为真时也数里侧表示的；
`other` 为真时不数 `m` 自己，`tokens` 为真时只数衍生物，`stance` 是只数守备表示或者攻击表示的；`sum` 的话不是只数，
是等级、阶级、连接标记、原本守备力的合计）。魔法与陷阱区还要数连锁上那一方发动的卡（`State.chainCards`，都是表侧表示），
`noField` 为真时不数场地区域的。`sameName` 为真时哪里都只数和 `m` 同名的，`distinct` 为真时墓地里的同名卡只数 1 张；
墓地里的卡的卡名看 `Card.buried`（白骨夫人当作「白骨」）。`gap` 的话加上对方的基本分比自己多的数值 -/
def State.perCount (s : State) (side : Side) (m : Monster) (p : StatPer) : Nat :=
  let ok := fun (c : Card) => p.f.matches c && (!p.sameName || c.call == m.call)
  let hit := fun (x : Monster) => (x.faceUp || p.faceDown) && ok x.seen && !(p.other && x.id == m.id) &&
    (!p.tokens || x.token) && p.stance.all ((x.pos != .attack) == ·)
  let field := fun (q : Player) =>
    match p.sum with
    | some v => ((q.monsters.filter hit).map v.of).sum
    | none => q.monsters.countP hit
  let zone := fun (w : Side) =>
    (s.player w).spellTraps.countP
        (fun c => (c.faceUp || p.faceDown) && ok c.card && !(p.noField && c.card.kind.isField)) +
      (s.chainCards w).countP fun c => ok c && !(p.noField && c.kind.isField)
  let pile := fun (l : List Card) =>
    if p.distinct then (((l.map Card.buried).filter ok).map (·.call)).eraseDups.length
    else (l.map Card.buried).countP ok
  let me := s.player side
  let foe := s.player side.other
  (if p.myField then field me else 0) + (if p.oppField then field foe else 0) +
    (if p.myGrave then pile (s.graveNow side) else 0) +
    (if p.oppGrave then pile (s.graveNow side.other) else 0) +
    (if p.myBanished then me.banished.countP ok else 0) +
    (if p.oppBanished then foe.banished.countP ok else 0) +
    (if p.me then (p.sum.map (·.of m)).getD 1 else 0) +
    (if p.myHand then me.hand.countP ok else 0) +
    (if p.mySpellTraps then zone side else 0) + (if p.oppSpellTraps then zone side.other else 0) +
    (if p.gap then foe.lp - me.lp else 0)

/-- 「每有 1 张……」给与伤害、回复基本分的张数（`Effect.tally`）：`side` 是发动效果的一方 -/
def State.tally (s : State) (side : Side) (t : Tally) : Nat :=
  let field := fun (q : Player) =>
    q.monsters.countP fun x => (x.faceUp || !t.faceUp) && !(t.noTokens && x.token) && t.f.all (·.matches x.seen)
  let me := s.player side
  let foe := s.player side.other
  (if t.mine then field me else 0) + (if t.opp then field foe else 0) +
    (if t.oppSpellTraps then foe.spellTraps.length + (s.chainCards side.other).length else 0) +
    (if t.oppHand then foe.hand.length else 0) +
    (if t.oppGrave then (s.graveNow side.other).length else 0) + (if t.oppBanished then foe.banished.length else 0) +
    (if t.sets then
        (me.monsters ++ foe.monsters).countP (!·.faceUp) + (me.spellTraps ++ foe.spellTraps).countP (!·.faceUp)
      else 0) +
    (match t.myGrave with
     | some f => (s.graveNow side).countP (f.matches ·.lying)
     | none => 0)

/-- 战斗破坏之后的窗口（`Event.battleDestroyed`）里的话，这次战斗被破坏的怪兽 -/
def State.lostNow (s : State) : Option (List Lost) :=
  match s.window with
  | some (.battleDestroyed lost) => some lost
  | _ => none

/-- 卡上写的数值（`FoeStat`；不是怪兽卡的话是 0） -/
def FoeStat.ofCard (st : FoeStat) (c : Card) : Nat :=
  match st, c.kind with
  | .atk half, .monster spec => if half then spec.atk / 2 else spec.atk
  | .dfn, .monster spec => spec.dfn
  | .level n, .monster spec => spec.level * n
  | .top, .monster spec => max spec.atk spec.dfn
  | _, _ => 0

/-- 战斗破坏之后的窗口里，被破坏送去墓地的 `who` 一方的怪兽的数值（`Effect.lost`；一次战斗里一方最多被破坏 1 只，
ygopro 子机猎手的 `eg:Filter(...):GetFirst()`）。不在这样的窗口里、没有这样的怪兽的话是 0 -/
def State.lostValue (s : State) (who : Side) (st : FoeStat) : Nat :=
  match s.lostNow with
  | some lost =>
    match lost.find? (fun l => l.side == who && l.grave) with
    | some l => st.ofCard l.card
    | none => 0
  | none => 0

/-- 破坏之剑士、机械王这样「每有 1 张……，攻击力上升」的数值（`MonsterSpec.atkPer`）：张数 × 每张上升的数值；
这只怪兽里侧表示时是 0，下降的（`StatPer.down`）也是 0（见 `State.atkPerLoss`）；
不算的来源 `z`（`Fix.seen`）里有它自己的话也是 0；「原本的攻击力变成……」的（`StatPer.base`）在原本的数值变成别的
（`Monster.batk`）之后是 0 -/
def State.atkPerBonus (s : State) (side : Side) (m : Monster) (z : List Nat := []) : Nat :=
  match m.spec.atkPer with
  | some p =>
    if m.faceUp && !p.down && !z.contains m.id && !p.noAtk && !(p.base && m.batk.isSome) then p.n * s.perCount side m p
    else 0
  | none => 0

/-- 同样按张数上升的守备力（`StatPer.dfn`，深海之怒） -/
def State.defPerBonus (s : State) (side : Side) (m : Monster) (z : List Nat := []) : Nat :=
  match m.spec.atkPer with
  | some p =>
    if m.faceUp && p.dfn && !p.down && !z.contains m.id && !(p.base && m.bdfn.isSome) then
      p.n * s.perCount side m p.forDfn
    else 0
  | none => 0

/-- `side` 一方的怪兽 `m` 现在的原本攻击力（ygopro 的 `GetBaseAttack`）：`Monster.origAtk`，
「原本的攻击力变成……的数量 × `n`」的怪兽（无限恐龙，`StatPer.base`）按现在的张数算 -/
def State.origAtkOf (s : State) (side : Side) (m : Monster) : Nat :=
  m.origAtk + if m.spec.atkPer.any (·.base) then s.atkPerBonus side m else 0

/-- 现在的原本守备力（失落守护者） -/
def State.origDfnOf (s : State) (side : Side) (m : Monster) : Nat :=
  m.origDfn + if m.spec.atkPer.any (·.base) then s.defPerBonus side m else 0

/-- 「每有 1 张……，攻击力下降」的数值（`StatPer.down`，秒杀之暗杀者：自己的手卡每有 1 张，攻击力·守备力下降 400） -/
def State.atkPerLoss (s : State) (side : Side) (m : Monster) (z : List Nat := []) : Nat :=
  match m.spec.atkPer with
  | some p => if m.faceUp && p.down && !z.contains m.id then p.n * s.perCount side m p else 0
  | none => 0

/-- 同样按张数下降的守备力 -/
def State.defPerLoss (s : State) (side : Side) (m : Monster) (z : List Nat := []) : Nat :=
  match m.spec.atkPer with
  | some p => if m.faceUp && p.dfn && p.down && !z.contains m.id then p.n * s.perCount side m p.forDfn else 0
  | none => 0

/-- 这次战斗里这只怪兽是攻击的怪兽（`atk` 为真）或者攻击对象（`atk` 为假），`direct` 为真时是直接攻击，
另一只战斗的怪兽是 `other`：`w` 的场合成立吗 -/
def BattleWhen.holds (w : BattleWhen) (atk direct : Bool) (other : Option Monster) : Bool :=
  match w with
  | .attacks => atk
  | .attacksMonster => atk && !direct
  | .direct => atk && direct
  | .attacked => !atk
  | .battlesAttr attrs => other.any fun o => o.faceUp && attrs.contains o.spec.attr
  | .battlesNonNormal => other.any fun o => !o.spec.normal
  | .battlesEmz => other.any fun o => o.zone.isEmz
  | .attacksAttr attrs => atk && other.any fun o => o.faceUp && attrs.contains o.spec.attr
  | .attacksDefense => atk && other.any (·.pos != .attack)
  | .calc => other.isSome

/-- 「只在伤害步骤内」的攻击力变化（`MonsterSpec.inBattle`）：进行中的攻击到了伤害步骤（`AttackStep.started`、
`AttackStep.damageCalc`：ygopro 的 `PHASE_DAMAGE`、`PHASE_DAMAGE_CAL`），`side` 一方的表侧表示的怪兽 `m` 是攻击的怪兽
（自己的）或者攻击对象（对方的）的话，场合（`BattleWhen.holds`）成立的变化加起来；另一只战斗的怪兽是攻击对象
（直接攻击的话没有）或者攻击的怪兽。「攻击力变成……」之后也照样算（没有 `Fix.seen`）：带条件的持续效果每次开始适用时
是新的编号（ygopro 的 `effect::is_available`），总在「变成……」的后面。只在伤害计算时的（`BattleWhen.calc`，幻影之骑士）
要到了 `AttackStep.damageCalc`；`BattleMod.foe` 的话再加上那只怪兽的原本攻击力 -/
def State.battleMod (s : State) (side : Side) (m : Monster) : Mods :=
  match s.battle with
  | none => {}
  | some b =>
    let atk := side == .mine && b.attacker == m.id
    let tgt := side == .opp && b.target == some m.id
    if b.step == .declared || !(atk || tgt) || !m.faceUp then {} else
    let other := if atk then b.target.bind s.opp.monster? else s.me.monster? b.attacker
    m.spec.inBattle.foldl (fun (acc : Mods) x =>
      if x.when.holds atk b.target.isNone other && (x.when != .calc || b.step == .damageCalc) then
        acc.add { atkUp := x.atkUp + (if x.foe then (other.map (s.origAtkOf side.other)).getD 0 else 0),
                  atkDown := x.atkDown, defUp := x.defUp }
      else acc) {}

/-- `who` 一方的装备卡的持续效果 `a` 里「每有 1 张……，攻击力上升」（`Aura.per`）的修正：按 `who` 看来的张数
（`State.perCount`）。ygopro 的团结之力、魔导师之力也是数这张卡的控制者（`e:GetHandler():GetControler()`）场上的卡 -/
def Aura.perMods (s : State) (who : Side) (m : Monster) : Aura → Mods
  | .per p =>
    let k := p.n * s.perCount who m p
    let d := if p.dfn then k else 0
    if p.down then { atkDown := k, defDown := d } else { atkUp := k, defUp := d }
  | _ => {}

/-- 装备卡的「每有 1 张……，攻击力上升」（`Aura.perMods`）对怪兽 `m` 的修正：双方的魔法与陷阱区里装备着 `m` 的
表侧表示的卡（`m` 也要表侧表示；效果被无效的陷阱卡的不算，`State.auraOff`；`z` 是不算的来源） -/
def State.auraPer (s : State) (m : Monster) (z : List Nat := []) : Mods :=
  let f := fun (who : Side) =>
    (s.player who).spellTraps.foldl (fun (acc : Mods) c =>
      if c.faceUp && m.faceUp && c.attached == some m.id && !s.auraOff c && !z.contains c.id then
        c.card.kind.auras.foldl (fun (acc : Mods) a => acc.add (a.perMods s who m)) acc
      else acc) {}
  Mods.add (f .mine) (f .opp)

/-- 双方的魔法与陷阱区里装备着怪兽 `c` 的表侧表示的装备卡的数量（ygopro 的 `GetEquipCount`） -/
def State.equipsOn (s : State) (c : Monster) : Nat :=
  let k := fun (q : Player) =>
    q.spellTraps.countP fun x => x.faceUp && x.card.kind.isEquip && x.attached == some c.id
  k s.me + k s.opp

/-- `who` 一方的卡（怪兽的话是 `c`）的持续变化的条件 `x` 现在满足吗（`FluxWhen`）；`m` 是被影响的怪兽，
`.mine` 是回合玩家 -/
def FluxWhen.holds (x : FluxWhen) (s : State) (who : Side) (c : Option Monster) (m : Monster) : Bool :=
  match x with
  | .count p least most =>
    let k := s.perCount who m p
    decide (least ≤ k) && most.all fun n => decide (k ≤ n)
  | .pos p => c.any (·.pos == p)
  | .turn mine => (who == .mine) == mine
  | .battle mine => (who == .mine) == mine && s.phase == .battle
  | .kin =>
    let g := (s.player who).grave.filter (·.isMonster)
    !g.isEmpty && g.all fun d => ({ races := [m.spec.race] } : CardFilter).matches d
  | .attacks => s.battle.any (·.attacker == m.id)
  | .special => c.any (·.sp.isSome)
  | .born b => c.any (·.sp == some b)
  | .proc => c.any (·.byProc)
  | .stance atk => (m.pos == .attack) == atk

/-- 变化的数值最多是 `Flux.cap` -/
def Flux.lid (x : Flux) (n : Nat) : Nat := x.cap.elim n (min n)

/-- `who` 一方的卡（怪兽的话是 `c`，魔法陷阱卡是 `none`）的按条件、按张数的持续变化 `x` 对 `side` 一方的怪兽 `m` 的修正
（`Flux`）：`hit` 是魔法陷阱卡的话 `m` 在不在范围里（装备卡只对装备的怪兽） -/
def Flux.mods (x : Flux) (s : State) (who : Side) (c : Option Monster) (side : Side) (m : Monster) : Mods :=
  let own := c.any (·.id == m.id)
  if (if x.me then own else x.f.matches who side m && !(x.other && own)) &&
      (!x.sameAttr || c.any (·.spec.attr == m.spec.attr)) && x.whens.all (·.holds s who c m) then
    let k := (x.per.elim 1 (s.perCount who m)) * if x.equips then c.elim 0 s.equipsOn else 1
    { atkUp := x.lid (x.atkUp * k), atkDown := x.lid (x.atkDown * k), defUp := x.lid (x.defUp * k),
      defDown := x.lid (x.defDown * k) }
  else {}

/-- `who` 一方的魔法陷阱卡 `c` 的一个持续效果里按条件、按张数的变化（`Aura.flux`）对 `side` 一方的怪兽 `m` 的修正：
装备卡（`SetCard.attached`）只对装备的怪兽（`Flux.area` 的除外） -/
def Aura.fluxMods (a : Aura) (s : State) (who : Side) (c : SetCard) (side : Side) (m : Monster) : Mods :=
  match a with
  | .flux x => if x.area || c.attached.all (· == m.id) then x.mods s who none side m else {}
  | _ => {}

/-- 双方场上的卡的按条件、按张数的持续变化（`Flux`）对 `side` 一方的表侧表示的怪兽 `m` 的修正：表侧表示的魔法陷阱卡的
（`Aura.flux`；效果被无效的陷阱卡的不算，`State.auraOff`）和表侧表示的怪兽的（`MonsterSpec.fluxes`）；
`z` 是不算的来源（`Fix.seen`）。联合军、强者的苦痛、黑魔术少女 -/
def State.flux (s : State) (side : Side) (m : Monster) (z : List Nat := []) : Mods :=
  if m.faceUp then
    let f := fun (who : Side) =>
      Mods.add
        ((s.player who).spellTraps.foldl (fun (acc : Mods) c =>
          if c.faceUp && !s.auraOff c && !z.contains c.id then
            c.card.kind.auras.foldl (fun (acc : Mods) a => acc.add (a.fluxMods s who c side m)) acc
          else acc) {})
        ((s.player who).monsters.foldl (fun (acc : Mods) c =>
          if c.faceUp && !z.contains c.id then
            c.spec.fluxes.foldl (fun (acc : Mods) x => acc.add (x.mods s who (some c) side m)) acc
          else acc) {})
    Mods.add (f .mine) (f .opp)
  else {}

/-! ## 「不能发动……」 -/

/-- 发动的是什么（`Gag.blocks`）：魔法卡（`quick`：速攻魔法卡）、陷阱卡（`counter`：反击陷阱卡）的发动，怪兽的效果，
魔法·陷阱卡的效果（不是卡的发动） -/
inductive Act where
  | spell (quick : Bool)
  | trap (counter : Bool)
  | monster
  | spellFx
  deriving Repr, DecidableEq

/-- 效果的发动（不是卡的发动）：魔法·陷阱卡的效果（`st`）或者怪兽的效果 -/
def Act.fx (st : Bool) : Act := if st then .spellFx else .monster

/-- 发动卡（`State.canActivate`）算哪一种：怪兽卡是在手卡发动的怪兽的效果 -/
def CardKind.act : CardKind → Act
  | .spell t .. => .spell (t == .quick)
  | .trap t .. => .trap (t == .counter)
  | .monster _ => .monster

/-- 「不能发动……」`g` 限制 `a` 吗 -/
def Gag.blocks (g : Gag) : Act → Bool
  | .spell q => g.spells || (q && g.quickPlays)
  | .trap c => g.traps || (c && g.counters)
  | .monster => g.monsters
  | .spellFx => g.spellFx

/-- 编号为 `id` 的怪兽在最后宣言的那次攻击里战斗吗：攻击的怪兽（`State.lastAttacker`）或者攻击对象（`State.lastTarget`）。
和 ygopro 的 `Duel.GetAttacker()`、`Duel.GetAttackTarget()` 一样，下一次攻击宣言或者战斗阶段结束的时候才换掉 -/
def State.fought (s : State) (id : Nat) : Bool := s.lastAttacker == some id || s.lastTarget == some id

/-- `owner` 一方的怪兽 `m` 的「对方不能发动……」（`Hold`）的条件现在成立吗 -/
def State.holds (s : State) (owner : Side) (m : Monster) (h : Hold) : Bool :=
  (!h.attacks || s.lastAttacker == some m.id) && (!h.battles || s.fought m.id) &&
    (!h.noHand || (s.player owner).hand.isEmpty) && (h.raised.isNone || m.proven) &&
    (!h.inBattle || s.phase == .battle)

/-- 对方场上表侧表示的怪兽（召唤之际的不算）的持续效果让 `who` 不能发动 `a` 吗（`MonsterSpec.hold`） -/
def State.monGag (s : State) (who : Side) (a : Act) : Bool :=
  (s.player who.other).monsters.any fun m => m.faceUp && !s.summoningIds.contains m.id &&
    m.spec.hold.any fun h => h.what.blocks a && s.holds who.other m h

/-- 伤害步骤里的响应窗口：伤害计算之前，伤害计算时，战斗破坏之后，伤害步骤里诱发的效果 -/
def Event.inDamage : Event → Bool
  | .trigger dmg => dmg
  | .damageStep | .damageCalc | .battleDestroyed _ => true
  | _ => false

/-- 从攻击宣言到伤害步骤结束，包括战斗之后的诱发效果、战斗破坏之后的窗口吗 -/
def State.clashing (s : State) : Bool := s.battle.isSome || s.window.any Event.inDamage

/-- 编号是 `id` 的怪兽宣言攻击的时候，装备着它的 `owner` 一方的卡登记的「对方不能发动……」（`GagFor.wielder`，大日细丝） -/
def State.wieldGags (s : State) (id : Nat) (owner : Side) : List (Side × Gag) :=
  ((s.player owner).spellTraps.filter fun c => c.faceUp && !s.auraOff c && c.attached == some id).flatMap fun c =>
    c.card.kind.auras.filterMap fun
      | .gag .wielder g => some (owner.other, g)
      | _ => none

/-- 这次攻击登记的「不能发动……」（`State.mutes`）让 `who` 不能发动 `a` 吗 -/
def State.muted (s : State) (who : Side) (a : Act) : Bool :=
  s.clashing && s.mutes.any fun x => x.1 == who && x.2.blocks a

/-- `owner` 一方的场地魔法、永续魔法的「不能发动……」（`Aura.gag`）现在管 `who` 吗；`GagFor.wielder` 的在宣言攻击的时候登记
（`State.wieldGags`），不在这里 -/
def State.gagFor (s : State) (owner who : Side) (g : GagFor) : Bool :=
  match g with
  | .battles f =>
    who != owner && (s.player owner).monsters.any fun m => m.faceUp && f.matches owner owner m && s.fought m.id
  | .only f =>
    let has := fun (side : Side) => (s.player side).monsters.any fun m => m.faceUp && f.matches owner side m
    if who == owner then !has owner else has owner && !has who
  | .more => decide ((s.player who.other).monsters.length < (s.player who).monsters.length)
  | .wielder => false

/-- 场上表侧表示的魔法陷阱卡的持续效果让 `who` 不能发动 `a` 吗（`Aura.gag`） -/
def State.auraGag (s : State) (who : Side) (a : Act) : Bool :=
  [Side.mine, .opp].any fun owner => (s.player owner).spellTraps.any fun c =>
    c.faceUp && !s.auraOff c && c.card.kind.auras.any fun
      | .gag w g => g.blocks a && s.gagFor owner who w
      | _ => false

/-- 连锁上最后一环写着「不能对应……发动」（`Link.limit`），`who` 不能发动 `a` 吗 -/
def State.chainGag (s : State) (who : Side) (a : Act) : Bool :=
  match s.chain with
  | l :: _ => (if who == l.who then l.limit.mine else l.limit.opp).blocks a
  | [] => false

/-- 这回合这一方不能发动 `gs` 里的卡和效果了（`Player.gags`） -/
def Player.silence (p : Player) (gs : List Gag) : Player := { p with gags := p.gags ++ gs }

/-- `who` 一方现在不能发动 `a` 吗：这回合不能发动（`Player.gags`），对方的怪兽（`State.monGag`）、场上的魔法陷阱卡
（`State.auraGag`）的持续效果，连锁上最后一环的限制（`State.chainGag`），这次攻击的（`State.muted`）。所有的发动都看：卡的发动
（`State.condOk`、灵摆的发动 `State.activateScale`），墓地发动的效果（`State.graveOk`），场上的魔法陷阱卡自己的效果
（`State.fieldOk`），诱发效果（`State.trigRef`：
必发效果也不能发动），起动效果（`State.ignite`），诱发即时效果（`State.quickOk`）。已经在连锁上的不受影响 -/
def State.gagged (s : State) (who : Side) (a : Act) : Bool :=
  (s.player who).gags.any (·.blocks a) || s.monGag who a || s.auraGag who a || (s.chainGag who a || s.muted who a)

/-! ## 不受伤害 -/

/-- `side` 一方受到的效果伤害会变成 0 吗（ygopro 的 `EFFECT_CHANGE_DAMAGE`；`own` 是自己的卡给与的）：
这回合的效果（`Player.noHurts`），场上表侧表示的死亡袋熊（`MonsterSpec.noEffectDamage`；召唤之际的不算） -/
def State.unhurt (s : State) (side : Side) (own : Bool) : Bool :=
  (s.player side).noHurts.any (·.covers false own) ||
    (s.player side).monsters.any fun m => m.faceUp && m.spec.noEffectDamage && !s.summoningIds.contains m.id

/-- 效果给与 `side` 一方的 `n` 点伤害真的给与多少：会变成 0 的话是 0（`State.unhurt`；`own` 是自己的卡给与的） -/
def State.takes (s : State) (side : Side) (n : Nat) (own : Bool := false) : Nat :=
  if s.unhurt side own then 0 else n

/-- 这回合的效果让这一方不受战斗伤害吗：「不受战斗伤害」（和睦的使者），「受到的伤害变成 0」（`NoHurt.covers`） -/
def Player.battleSafe (p : Player) : Bool := p.noBattleDamage || p.noHurts.any (·.covers true false)

/-- `side` 一方现在有「不受战斗伤害」的持续效果吗（`Aura.calm`，灵魂障壁）：自己场上有怪兽 -/
def State.calmed (s : State) (side : Side) : Bool :=
  !(s.player side).monsters.isEmpty && (s.player side).spellTraps.any fun c =>
    c.faceUp && !s.auraOff c && c.card.kind.auras.contains .calm

/-- 魔法·陷阱卡 `c` 处理完之后，对方这回合受到的全部伤害变成 0（`Card.mercy`） -/
def State.spareFoe (s : State) (who : Side) (c : Option Card) : State :=
  if c.any (·.mercy) then s.modifyPlayer who.other fun p => { p with noHurts := p.noHurts ++ [{}] } else s

/-! ## 盖放的卡不能发动 -/

/-- 编号是 `id` 的盖放的卡现在因为别的卡不能发动吗（`Effect.jam` 的 `hold`）：双方场上表侧表示的怪兽（效果没有无效）、
魔法陷阱卡（`State.auraOff`）记着它 -/
def State.jamHeld (s : State) (id : Nat) : Bool :=
  [Side.mine, .opp].any fun w =>
    ((s.player w).monsters.any fun m => m.faceUp && !m.muted && m.jams.contains id) ||
      (s.player w).spellTraps.any fun c => c.faceUp && !s.auraOff c && c.jams.contains id

/-- 这一环记着的对象里有编号是 `id` 的卡吗 -/
def Ref.hasCard : Option Ref → Nat → Bool
  | some (.spellTrap j), id => j == id
  | some (.cards ids), id => ids.contains id
  | _, _ => false

/-- `who` 一方魔法与陷阱区的第 `i` 张卡（盖放的）现在不能发动吗：这回合不能发动（`SetCard.jammed`），别的卡让它不能发动
（`State.jamHeld`），连锁上最后一环以它为对象、写着「不能把作为对象的卡对应发动」（`ChainLimit.aimed`） -/
def State.jammed (s : State) (who : Side) (i : Nat) : Bool :=
  match (s.player who).spellTraps[i]? with
  | some c => c.jammed || s.jamHeld c.id ||
      match s.chain with
      | l :: _ => l.limit.aimed && Ref.hasCard l.ref c.id
      | [] => false
  | none => false

/-- 编号是 `id` 的卡盖放在哪一方的魔法与陷阱区吗 -/
def State.setThere (s : State) (id : Nat) : Bool :=
  [Side.mine, .opp].any fun w => (s.player w).spellTraps.any fun c => c.id == id && !c.faceUp

/-- 让编号在 `ids` 里的盖放的卡这回合不能发动（`SetCard.jammed`） -/
def Player.jamSets (p : Player) (ids : List Nat) : Player :=
  { p with spellTraps := p.spellTraps.map fun c =>
      if ids.contains c.id && !c.faceUp then { c with jammed := true } else c }

/-- 留在场上的魔法陷阱卡的 `Effect.jam` 结算时记下的编号（`SetCard.jams`）：还盖放着的对象 -/
def State.jamIds (s : State) (e : Effect) (r : Option Ref) : List Nat :=
  match e, r with
  | .jam _ true, some (.cards ids) => ids.filter s.setThere
  | _, _ => []

/-! ## 不受效果影响 -/

/-- `owner` 一方的卡让怪兽（编号 `id`）不受影响的效果 `i` 包括来源是 `x` 的效果吗：只有对方的效果的（`Immune.foe`）
看是不是对方的，只有几种卡的效果的（`Immune.kinds`）看是哪种卡的，只有发动的效果的（`Immune.acts`）不包括持续效果；
怪兽自己的效果（`Source.id`）不包括 -/
def Immune.stops (i : Immune) (owner : Side) (id : Nat) (x : Source) : Bool :=
  (!i.foe || x.who != owner) && (i.kinds.isEmpty || i.kinds.contains x.kind) && !(i.acts && x.lasting) &&
    x.id != some id

/-- `who` 一方的卡（怪兽的话是 `c`，魔法陷阱卡是 `none`）的「不受……的效果影响」`e` 现在给 `side` 一方的怪兽 `m` 吗 -/
def Exempt.covers (e : Exempt) (s : State) (who : Side) (c : Option Monster) (side : Side) (m : Monster) : Bool :=
  (if e.me then c.any (·.id == m.id) else e.f.matches who side m && !(e.others && c.any (·.name == m.name))) &&
    (!e.normal || m.spec.normal) && (!e.plain || m.spec.normal || m.spec.plain) &&
    (!e.owned || (who == side) != m.foreign) && e.whens.all (·.holds s who c m)

/-- `side` 一方的表侧表示的怪兽 `m` 现在不受哪些效果影响（连同给它的一方）：这回合效果给它的（`Monster.immunes`），
双方场上表侧表示的怪兽的持续效果（`MonsterSpec.exempts`），表侧表示的魔法陷阱卡的持续效果（`Aura.exempt`；装备卡只给
装备的怪兽，效果被无效的陷阱卡不算，`State.auraOff`）。里侧表示的怪兽没有 -/
def State.immunities (s : State) (side : Side) (m : Monster) : List (Side × Immune) :=
  if m.faceUp then
    m.immunes ++ [Side.mine, .opp].flatMap fun who =>
      ((s.player who).monsters.flatMap fun c =>
        if c.faceUp then
          (c.spec.exempts.filter fun e => e.covers s who (some c) side m).map fun e => (who, e.immune)
        else []) ++
      (s.player who).spellTraps.flatMap fun c =>
        if c.faceUp && c.attached.all (· == m.id) && !s.auraOff c then
          c.card.kind.auras.filterMap fun
            | .exempt e => if e.covers s who none side m then some (who, e.immune) else none
            | _ => none
        else []
  else []

/-- `side` 一方的怪兽 `m` 不受来源是 `x` 的效果影响吗（ygopro 的 `card::is_affect_by_effect` 不成立） -/
def State.immuneTo (s : State) (x : Source) (side : Side) (m : Monster) : Bool :=
  (s.immunities side m).any fun p => p.2.stops p.1 m.id x

/-- 和 `State.immuneTo` 一样，`x` 是 `none` 的话不是效果（规则），没有不受影响的怪兽 -/
def State.immune (s : State) (x : Option Source) (side : Side) (m : Monster) : Bool :=
  x.any fun x => s.immuneTo x side m

@[simp] theorem State.immune_none (s : State) (side : Side) (m : Monster) : s.immune none side m = false := rfl

/-- `who` 一方场上的魔法陷阱卡 `c` 的持续效果的来源 -/
def SetCard.source (c : SetCard) (who : Side) : Source :=
  { who, kind := if c.card.kind.isTrap then .trap else .spell, lasting := true, id := some c.id }

/-- `who` 一方场上的怪兽 `c` 的持续效果的来源 -/
def Monster.source (c : Monster) (who : Side) : Source :=
  { who, kind := .monster, lasting := true, id := some c.id }

/-- 场上持续效果对 `side` 一方的怪兽 `m` 不适用的卡的编号（`State.immuneTo`）：算攻击力·守备力时和
「攻击力变成……」的时候已经在场上的来源（`Fix.seen`）一样不算 -/
def State.deaf (s : State) (side : Side) (m : Monster) : List Nat :=
  match s.immunities side m with
  | [] => []
  | is =>
    [Side.mine, .opp].flatMap fun who =>
      (((s.player who).monsters.filter fun c => is.any fun p => p.2.stops p.1 m.id (c.source who)).map (·.id)) ++
      ((s.player who).spellTraps.filter fun c => is.any fun p => p.2.stops p.1 m.id (c.source who)).map (·.id)

/-- 进行中的战斗里装备卡让 `side` 一方不受战斗伤害吗（`Aura.peace`）：装备着战斗的一只怪兽的表侧表示的卡，那只怪兽和这张卡
都在 `side` 的场上（盾牌猛击；怪兽不受这张卡影响的话没有），或者双方都不受战斗伤害的（龙盾甲；ygopro 的
`EFFECT_NO_BATTLE_DAMAGE`、`EFFECT_AVOID_BATTLE_DAMAGE`，带 `EFFECT_FLAG_IGNORE_IMMUNE`） -/
def State.peaceful (s : State) (side : Side) : Bool :=
  s.battle.any fun b =>
    [(Side.mine, s.me.monster? b.attacker), (.opp, b.target.bind s.opp.monster?)].any fun x => x.2.any fun m =>
      [Side.mine, .opp].any fun who => (s.player who).spellTraps.any fun c =>
        c.faceUp && c.attached == some m.id && !s.auraOff c && c.card.kind.auras.any fun
          | .peace both => both || (x.1 == side && who == side && !(s.deaf side m).contains c.id)
          | _ => false

/-- 战斗给与 `side` 一方的 `n` 点伤害：灵魂障壁（`State.calmed`）、装备卡（`State.peaceful`）让它是 0。
看伤害计算的时候的局面，怪兽被战斗破坏之前 -/
def State.soaks (s : State) (side : Side) (n : Nat) : Nat := if s.calmed side || s.peaceful side then 0 else n

/-- 「只在伤害计算时」的变化（`Aura.clash`）以外的修正 `c` 都算上的攻击力：原本攻击力，加上直到回合结束的上升（突进），
按张数上升的数值（破坏之剑士），魔法陷阱卡和怪兽的持续效果的上升，「只在伤害步骤内」的上升（冲刺战士），
装备卡按张数的上升（团结之力，`State.auraPer`），按条件、按张数的持续变化的上升（联合军，`State.flux`），减去持续效果的下降、「只在伤害步骤内」的下降、
直到回合结束的下降（弱体化之假面）和按张数下降的数值（秒杀之暗杀者；最低为 0：ygopro 也是全部加起来之后才取 0），
再加减 `c`。「攻击力变成……」（`Monster.fatk`）的怪兽从变成的数值算起，那时已经在场上的来源（`Monster.seenAtk`）都不算；
它不受影响的持续效果（`State.deaf`）也不算；
「原本的攻击力变成……」（`Monster.batk`）的从那个数值算起 -/
def State.atkWith (s : State) (side : Side) (m : Monster) (c : Mods) : Nat :=
  let z := m.seenAtk ++ s.deaf side m
  let d := s.mods side m z
  let e := s.boost side m z
  let g := s.battleMod side m
  let q := s.auraPer m z
  let x := s.flux side m z
  m.startAtk + m.atkBonus + s.atkPerBonus side m z + d.atkUp + e.atkUp + g.atkUp + q.atkUp + x.atkUp + c.atkUp -
    (d.atkDown + e.atkDown + g.atkDown + m.atkLoss + s.atkPerLoss side m z + q.atkDown + x.atkDown + c.atkDown)

/-- 不算「只在伤害计算时」的变化的攻击力：摩天楼这样「攻击力比对方高的话」的条件比的是这个数值
（ygopro 的 `c:GetAttack()` 在计算这只怪兽自己的攻击力的途中只算到排在前面的变化，这里两只都不算这种变化） -/
def State.atkNoClash (s : State) (side : Side) (m : Monster) : Nat := s.atkWith side m {}

/-- `who` 一方场上的卡的「只在伤害计算时」的变化 `k`（`Aura.clash`）对战斗的 `side` 一方的怪兽 `m` 的修正：
`atk` 为真时 `m` 是攻击的怪兽，另一只战斗的怪兽是 `o`，`weaker` 是 `m` 的攻击力比 `o` 低，`hid` 是攻击对象在伤害步骤开始时
是里侧表示（`Attack.hidden`；`Clash.down`） -/
def Clash.mods (k : Clash) (who side : Side) (m o : Monster) (atk weaker hid : Bool) : Mods :=
  if k.f.matches who side m && k.role.all (· == atk) && k.foe.all (·.matches who side.other o) &&
      (!k.weaker || weaker) && (!k.down || hid) then
    { atkUp := k.atkUp, atkDown := k.atkDown, defDown := k.defDown }
  else {}

/-- 一个持续效果的「只在伤害计算时」的修正（`Aura.clash` 以外的是 0） -/
def Aura.clashMods (a : Aura) (who side : Side) (m o : Monster) (atk weaker hid : Bool) : Mods :=
  match a with
  | .clash k => k.mods who side m o atk weaker hid
  | _ => {}

/-- 魔法与陷阱区的卡 `c` 的「只在伤害计算时」的变化管怪兽 `m` 吗：装备卡只管装备的怪兽（破坏城壁的大枪） -/
def SetCard.clashes (c : SetCard) (m : Monster) : Bool := !c.card.kind.isEquip || c.attached == some m.id

/-- 场地魔法、永续魔法、装备魔法的「只在伤害计算时」的攻击力·守备力变化（`Aura.clash`：摩天楼、紫炎的霞城、异界空间-A地带）
对 `side` 一方的怪兽 `m` 的修正：进行中的攻击到了伤害计算（`AttackStep.damageCalc`：ygopro 的 `PHASE_DAMAGE_CAL`，
伤害计算前的窗口里也算），攻击的是怪兽（直接攻击没有），表侧表示的 `m` 是攻击的怪兽（自己的）或者攻击对象（对方的）；
另一只战斗的怪兽是 `o`。双方的魔法与陷阱区的表侧表示的卡（效果被无效的陷阱卡的不算，`State.auraOff`）的这种变化
加起来；比攻击力的时候两只都不算这种变化（`State.atkNoClash`）。和 `State.battleMod` 一样，「攻击力变成……」之后也照样算 -/
def State.clashMods (s : State) (side : Side) (m : Monster) : Mods :=
  match s.battle with
  | none => {}
  | some b =>
    let atk := side == .mine && b.attacker == m.id
    let tgt := side == .opp && b.target == some m.id
    if b.step != .damageCalc || !(atk || tgt) || !m.faceUp then {} else
    match (if atk then b.target.bind s.opp.monster? else s.me.monster? b.attacker) with
    | none => {}
    | some o =>
      let weaker := decide (s.atkNoClash side m < s.atkNoClash side.other o)
      let f := fun (who : Side) =>
        (s.player who).spellTraps.foldl (fun (acc : Mods) c =>
          if c.faceUp && !s.auraOff c && !(s.deaf side m).contains c.id && c.clashes m then
            c.card.kind.auras.foldl (fun (acc : Mods) a => acc.add (a.clashMods who side m o atk weaker b.hidden)) acc
          else acc) {}
      Mods.add (f .mine) (f .opp)

/-- 战斗 `b` 里「只在这次伤害计算时」的攻击力·守备力变化（`Attack.briefs`）对编号是 `id` 的怪兽的合计 -/
def Attack.briefOf (b : Attack) (id : Nat) : Mods :=
  b.briefs.foldl (fun (acc : Mods) x => if x.1 == id then acc.add x.2 else acc) {}

/-- 效果的「只在这次伤害计算时」的变化（突进战士、注射天使 莉莉：`Fight.brief`）对怪兽 `m` 的修正：进行中的攻击在伤害计算
（`AttackStep.damageCalc`；ygopro 的 `RESET_PHASE+PHASE_DAMAGE_CAL`）的话 -/
def State.brief (s : State) (m : Monster) : Mods :=
  match s.battle with
  | some b => if b.step == .damageCalc then b.briefOf m.id else {}
  | none => {}

/-- 现在的攻击力（`State.atkWith`）：再加上「只在伤害计算时」的变化（摩天楼，`State.clashMods`；突进战士，`State.brief`） -/
def State.atkOf (s : State) (side : Side) (m : Monster) : Nat := s.atkWith side m ((s.clashMods side m).add (s.brief m))

/-- 现在的守备力（和攻击力一样算；场地魔法的「只在伤害计算时」的变化只有下降：异界空间-A地带） -/
def State.defOf (s : State) (side : Side) (m : Monster) : Nat :=
  let z := m.seenDfn ++ s.deaf side m
  let d := s.mods side m z
  let g := s.battleMod side m
  let q := s.auraPer m z
  let c := (s.clashMods side m).add (s.brief m)
  let x := s.flux side m z
  m.startDfn + m.defBonus + s.defPerBonus side m z + d.defUp + g.defUp + q.defUp + x.defUp + c.defUp -
    (d.defDown + m.defLoss + s.defPerLoss side m z + q.defDown + c.defDown + x.defDown)

/-- `side` 一方的怪兽 `m` 现在的攻击力和原本攻击力的关系满足 `g`（`AtkGap`）吗，不看的话（`none`）总是满足 -/
def State.gapOk (s : State) (g : Option AtkGap) (side : Side) (m : Monster) : Bool :=
  match g with
  | none => true
  | some .changed => s.atkOf side m != s.origAtkOf side m
  | some .up => decide (s.origAtkOf side m < s.atkOf side m)
  | some .zero => s.origAtkOf side m == 0 || (!m.spec.isLink && s.origDfnOf side m == 0)

@[simp] theorem State.gapOk_none (s : State) (side : Side) (m : Monster) : s.gapOk none side m = true := rfl

/-- `side` 一方的怪兽 `m` 现在的攻击力和原本攻击力的差 -/
def State.gapOf (s : State) (side : Side) (m : Monster) : Nat :=
  max (s.atkOf side m) (s.origAtkOf side m) - min (s.atkOf side m) (s.origAtkOf side m)

/-- `side` 一方的表侧表示怪兽原本守备力的合计（`SetVal.allies`；连接怪兽没有守备力）。团结 UNITY -/
def State.wall (s : State) (side : Side) : Nat :=
  (((s.player side).monsters.filter fun m => m.faceUp && !m.spec.isLink).map (s.origDfnOf side)).sum

/-! ## 保护：不能成为效果的对象、不会被破坏 -/

/-- `owner` 一方的卡给的保护 `w` 挡得住来源是 `x` 的效果吗：只对对方的效果的（`Ward.foe`）看是不是对方的，
只对几种卡的效果的（`Ward.kinds`）看是哪种卡的，只对不取对象的效果的（`Ward.loose`）看取不取对象 -/
def Ward.stops (w : Ward) (owner : Side) (x : Source) : Bool :=
  (!w.foe || x.who != owner) && (w.kinds.isEmpty || w.kinds.contains x.kind) && !(w.loose && x.aims)

/-- `who` 一方场上的怪兽 `c` 的 `Shield` 的条件现在满足吗：`c` 的表示形式（`Shield.pos`），自己没有手卡（`Shield.noHand`），
不是自己的主要阶段 2（`Shield.notMain2`；`.mine` 是回合玩家），`c` 是特殊召唤的（`Shield.special`），别的条件（`Shield.whens`） -/
def Shield.on (sh : Shield) (s : State) (who : Side) (c : Monster) : Bool :=
  sh.pos.all (c.pos == ·) && (!sh.special || c.sp.isSome) && (!sh.noHand || (s.player who).hand.isEmpty) &&
    (!sh.notMain2 || who == .opp || s.phase != .main2) && sh.whens.all (·.holds s who (some c) c)

/-- `who` 一方场上的怪兽 `c` 的 `Shield` 给 `side` 一方的怪兽 `m` 吗（条件另外看，`Shield.on`；`m` 是不是表侧表示在
`MonsterFilter.matches` 里看） -/
def Shield.covers (sh : Shield) (s : State) (who : Side) (c : Monster) (side : Side) (m : Monster) : Bool :=
  (if sh.me then c.id == m.id
   else sh.f.matches who side m && !(sh.other && c.id == m.id) && !(sh.others && c.name == m.name)) &&
    sh.maxAtk.all fun n => decide (s.atkOf side m ≤ n)

/-- 编号是 `id` 的卡的持续效果给的保护对 `side` 一方的怪兽 `m` 不适用吗（`State.deaf`）。看能不能成为对象的话
（`aim`）照样适用：ygopro 给场上怪兽的「不能成为效果的对象」都写着 `EFFECT_FLAG_IGNORE_IMMUNE` -/
def State.deafTo (s : State) (aim : Bool) (side : Side) (m : Monster) (id : Nat) : Bool :=
  !aim && (s.deaf side m).contains id

/-- `side` 一方的怪兽 `m` 现在有满足 `p` 的保护吗（`p w o`：`w` 是哪种保护，`o` 是给这个保护的一方）：
这回合效果给它的（`Monster.wards`），这回合效果给自己场上的怪兽的（`Player.shelters`），双方场上表侧表示的怪兽的持续效果
（`MonsterSpec.shields`），双方场上表侧表示的魔法·陷阱卡的持续效果（`Aura.ward`；装备卡只给装备的怪兽，
效果被无效的陷阱卡不算，`State.auraOff`）。它不受影响的效果（`State.immuneTo`、`State.deafTo`）给的不算，除非是看能不能
成为对象（`aim`） -/
def State.warded (s : State) (side : Side) (m : Monster) (p : Ward → Side → Bool) (aim : Bool := false) : Bool :=
  m.wards.any (p · side) ||
    (s.player side).shelters.any (fun x => p x.2.1 side && x.1.matches side side m &&
      (aim || !s.immune x.2.2 side m)) ||
    [Side.mine, .opp].any fun who =>
      (s.player who).monsters.any (fun c => c.faceUp && c.spec.shields.any (fun sh =>
        p sh.ward who && sh.on s who c && sh.covers s who c side m) && !s.deafTo aim side m c.id) ||
      (s.player who).spellTraps.any fun c => c.faceUp && c.card.kind.auras.any (fun a =>
        match a with
        | .ward f w => p w who && (match c.attached with
            | some id => id == m.id
            | none => f.matches who side m)
        | _ => false) && !s.auraOff c && !s.deafTo aim side m c.id

/-- 效果让怪兽离场时看的来源：除外（`banish`）不是破坏（`Source.ban`） -/
def killer (banish : Bool) (x : Option Source) : Option Source :=
  if banish then x.map fun x => { x with ban := true } else x

@[simp] theorem killer_none (b : Bool) : killer b none = none := by cases b <;> rfl
@[simp] theorem killer_false (x : Option Source) : killer false x = x := rfl

/-- 来源是 `x` 的效果不能让 `side` 一方的怪兽 `m` 离场吗：不会被它破坏（`Ward.destroy`；除外的话不看，`Source.ban`），
或者不受它影响（`State.immuneTo`）。`x` 是 `none` 的话不是效果（规则），没有这样的保护 -/
def State.spares (s : State) (x : Option Source) (side : Side) (m : Monster) : Bool :=
  match x with
  | some x => (!x.ban && s.warded side m fun w o => w.destroy && w.stops o x) || s.immuneTo x side m
  | none => false

/-- `side` 一方的怪兽 `m` 不能成为来源是 `x` 的效果的对象吗：有这样的保护，或者要被战斗破坏了（`Monster.doomed`；
ygopro 的 `is_capable_be_effect_target`） -/
def State.unaimable (s : State) (x : Source) (side : Side) (m : Monster) : Bool :=
  m.doomed || s.warded side m (fun w o => w.target && w.stops o x) true

/-- 来源是 `x` 的效果破坏（除外）满足 `pred` 的怪兽时，`side` 一方真的离场的怪兽：不会被这个效果破坏的、不受它影响的
留在场上（`State.spares`；都按破坏之前的局面 `s` 看：一起破坏的怪兽的持续效果这时还在） -/
def State.breaks (s : State) (x : Option Source) (side : Side) (pred : Monster → Bool) : Monster → Bool :=
  fun m => pred m && !s.spares x side m

/-- 来源是 `x` 的效果对 `side` 一方满足 `pred` 的怪兽全部做什么时（攻击力变化、改变表示形式这些），真的受影响的怪兽：
不受它影响的（`State.immuneTo`）除外 -/
def State.reach (s : State) (x : Option Source) (side : Side) (pred : Monster → Bool) : Monster → Bool :=
  fun m => pred m && !s.immune x side m

@[simp] theorem State.reach_none (s : State) (side : Side) (pred : Monster → Bool) : s.reach none side pred = pred := by
  funext m; simp [State.reach]

/-- `side` 一方的卡 `c`（活死人的呼声这样和怪兽同生共死的卡）离场时要破坏的怪兽不会被它的效果破坏、或者不受它影响：
那只怪兽留在场上。要除外的（`Bond.banish`）不是破坏，只看是不是不受影响 -/
def State.boundSafe (s : State) (side : Side) (c : SetCard) : Bool :=
  c.attached.any fun id => [Side.mine, .opp].any fun w =>
    ((s.player w).monster? id).any (s.spares (some { c.source side with ban := c.card.bond.banish }) w)

/-- 不是效果破坏（来源是 `none`）的话都没有保护 -/
@[simp] theorem State.breaks_none (s : State) (side : Side) (pred : Monster → Bool) :
    s.breaks none side pred = pred := by
  funext m; simp [State.breaks, State.spares]

/-! ## 魔法·陷阱卡被破坏、回到手卡 -/

/-- `side` 一方魔法与陷阱区里满足 `pred` 的卡全部被破坏（`banish` 为真时被除外，`sent` 为真时送去墓地：不是破坏）；
和怪兽同生共死的卡（活死人的呼声、过早的埋葬）离场时，那只怪兽被破坏（`SetCard.takes`、`State.dropBound`：
效果被无效的活死人的呼声不破坏，`State.auraOff`：ygopro 在离场之前记下它是不是无效；过早的埋葬被除外、送去墓地的话不破坏；
那只怪兽不会被这种效果破坏的话也不破坏，`State.boundSafe`） -/
def State.removeSpellTraps (s : State) (side : Side) (pred : SetCard → Bool) (banish : Bool := false)
    (sent : Bool := false) : State :=
  let gone := (s.player side).spellTraps.filter fun c =>
    pred c && c.takes (s.auraOff c) (!banish && !sent) && !s.boundSafe side c
  (s.dropSpellTraps side pred banish (!sent)).dropBound gone

/-- `side` 一方魔法与陷阱区的卡 `c` 回到手卡（`to`：或者卡组、卡组最上面；只拿走一张；灵摆区的灵摆怪兽卡也加入手卡）；
和怪兽同生共死的卡（活死人的呼声）离场时，那只怪兽被破坏（`SetCard.takes`：效果被无效的活死人的呼声不破坏；
过早的埋葬不是被破坏，不破坏；不会被这种效果破坏的怪兽也不破坏，`State.boundSafe`） -/
def State.bounceSpellTrap (s : State) (side : Side) (c : SetCard) (to : Home := .hand) : State :=
  (s.modifyPlayer side fun p => { p with spellTraps := p.spellTraps.erase c }.back to [c.card]).dropBound
    (if c.takes (s.auraOff c) false && !s.boundSafe side c then [c] else [])

/-- 场上编号是 `x.2`、还满足条件 `x.1`（种类、表示形式）的魔法与陷阱区的卡 -/
def State.liftOf (s : State) (x : FieldFilter × Nat) : Option (Side × SetCard) :=
  let g := fun (c : SetCard) => c.id == x.2 && x.1.spellTraps && (if c.faceUp then x.1.faceUp else x.1.faceDown)
  match s.me.spellTraps.find? g with
  | some c => some (.mine, c)
  | none => (s.opp.spellTraps.find? g).map fun c => (.opp, c)

/-- 场上编号是 `x.2`、还满足条件 `x.1` 的怪兽回到手卡（`State.bounceMonster`）；不受来源是 `src` 的效果影响的留在场上 -/
def State.bounceOf (s : State) (src : Option Source) (t : State) (x : FieldFilter × Nat) (to : Home := .hand) :
    State :=
  let g := fun (side : Side) (m : Monster) =>
    m.id == x.2 && x.1.monsters && (if m.faceUp then x.1.faceUp else x.1.faceDown) && !s.immune src side m
  match t.me.monsters.find? (g .mine), t.opp.monsters.find? (g .opp) with
  | some m, _ => t.bounceMonster .mine m to
  | none, some m => t.bounceMonster .opp m to
  | none, none => t

/-- 复数的卡 `xs`（每张是条件和编号）一起回到手卡（`Effect.bounceCards`）：先拿走魔法与陷阱区的卡（一起回到手卡的
过早的埋葬不会因为它的怪兽离场而送去墓地），再是怪兽；最后，和回到手卡的卡同生共死、还留在场上的怪兽被破坏
（和 `State.bounceSpellTrap` 一样） -/
def State.bounceAll (s : State) (src : Option Source) (xs : List (FieldFilter × Nat)) (to : Home := .hand) :
    State :=
  let cs := xs.filterMap s.liftOf
  let t := cs.foldl (fun t (y : Side × SetCard) =>
    t.modifyPlayer y.1 fun p => { p with spellTraps := p.spellTraps.erase y.2 }.back to [y.2.card]) s
  ((xs.filter fun x => (s.liftOf x).isNone).foldl (fun u x => s.bounceOf src u x to) t).dropBound
    ((cs.filter fun y => y.2.takes (s.auraOff y.2) false && !s.boundSafe y.1 y.2).map Prod.snd)

/-- `who` 发动的 `Effect.sweep w`（`Sweep.back`）结算时让哪些卡回到手卡、卡组：编号，先是发动的一方的（最多 `maxSwept` 张） -/
def State.sweptIds (s : State) (who : Side) (w : Sweep) (r : Option Ref) : List Nat :=
  ([who, who.other].flatMap fun side =>
    ((s.player side).spellTraps.filter (w.hits (side == who))).map (·.id) ++
      ((s.player side).monsters.filter (w.strikes r (side == who))).map (·.id)).take maxSwept

/-- 场上符合条件的卡全部回到持有者的手卡（`to`：或者卡组；`Sweep.back`）：和复数的卡一起回到手卡一样（`State.bounceAll`），
不受这个效果影响的怪兽留在场上 -/
def State.sweepBack (s : State) (who : Side) (w : Sweep) (r : Option Ref) (to : Home) (x : Option Source) : State :=
  s.bounceAll x ((s.sweptIds who w r).map fun i => ({}, i)) to

/-- 场上的卡 `c` 满足 `FieldFilter.card` 吗；「魔法卡」（`.spell none`，青衣忍者、魔法除去：只看魔法与陷阱区）包括
灵摆区的怪兽卡（`Sweep.hits` 也这样） -/
def FieldFilter.fits (f : FieldFilter) (c : Card) : Bool :=
  f.card.all fun g => g.matches c || c.isMonster && g.sort == .spell none

/-- 编号为 `id` 的卡（怪兽，魔法与陷阱区的卡）还在场上、还是条件 `f` 里的表示形式吗 -/
def State.stands (s : State) (f : FieldFilter) (id : Nat) : Bool :=
  let up := fun (b : Bool) => if b then f.faceUp else f.faceDown
  [Side.mine, .opp].any fun w =>
    (s.player w).monsters.any (fun m => m.id == id && up m.faceUp) ||
      (s.player w).spellTraps.any fun c => c.id == id && up c.faceUp

/-- 以复数的卡为对象的效果（`Effect.destroyCards`、`Effect.bounceCards`）结算时处理的对象和它们的条件：
写着 `FieldFilter.whole` 的话，有一张不在场上了、不是那种表示形式了就都不处理 -/
def State.pairs (s : State) (fs : List FieldFilter) (ids : List Nat) : List (FieldFilter × Nat) :=
  if fs.any (·.whole) && !(fs.zip ids).all fun p => s.stands p.1 p.2 then [] else fs.zip ids

/-- `side` 一方的怪兽现在的攻击力，按位置的顺序 -/
def State.atksOf (s : State) (side : Side) : List Nat := (s.player side).monsters.map (s.atkOf side)

/-- `side` 一方的怪兽现在的守备力，按位置的顺序 -/
def State.defsOf (s : State) (side : Side) : List Nat := (s.player side).monsters.map (s.defOf side)

/-- 「墓地有（没有）……的场合才能发动」（`Card.ifGrave`）的条件 `k` 对 `who` 成立吗：数 `who`（`k.opp` 时是对方）的墓地
里满足 `k.f` 的卡（`k.names` 的话同名卡只算 1 张） -/
def GraveCond.holds (k : GraveCond) (s : State) (who : Side) : Bool :=
  let g := s.graveNow (if k.opp then who.other else who)
  let n := if k.names then ((g.filter (k.f.matches ·.lying)).map (·.lying.call)).eraseDups.length
    else g.countP (k.f.matches ·.lying)
  decide (k.least ≤ n) && (k.most.all fun b => decide (n ≤ b)) &&
    (!k.only || g.all fun c => !c.isMonster || k.f.matches c.lying)

/-- `side` 一方的怪兽 `m` 有别的效果给的贯穿吗：和保护一样的（`Ward.drill`、`State.warded`），或者只在这次战斗的
（`Fight.brief`、`State.brief`） -/
def State.drilled (s : State) (side : Side) (m : Monster) : Bool :=
  s.warded side m (fun w _ => w.drill) || (s.brief m).piercing

/-- 有贯穿吗：自己的能力，墓地的条件满足时的 `MonsterSpec.pierceIf`，装备卡、永续魔法·陷阱卡给的，
或者别的效果给的（`State.drilled`） -/
def State.piercingOf (s : State) (side : Side) (m : Monster) : Bool :=
  m.spec.piercing || m.spec.pierceIf.any (·.holds s side) || (s.mods side m (s.deaf side m)).piercing ||
    s.drilled side m

/-- 贯穿给与的是 2 倍的战斗伤害吗（`Ward.double`；ygopro 看所有的 `EFFECT_PIERCE`，有一个是 2 倍的就是 2 倍） -/
def State.drillTwice (s : State) (side : Side) (m : Monster) : Bool := s.warded side m fun w _ => w.double

/-- `side` 一方的怪兽 `m` 被魔法与陷阱区的卡的持续效果禁止宣言攻击吗（超重力网、和平使者、六芒星之咒缚、
怨灵的湿地带……；装备卡的「不能攻击」只看装备的是不是 `m`：麻痹药；魔钟洞是怪兽数量比另一方多的一方） -/
def State.auraBlocked (s : State) (side : Side) (m : Monster) : Bool :=
  [Side.mine, .opp].any fun who => (s.player who).spellTraps.any fun c =>
    c.faceUp && !s.auraOff c && (c.card.kind.auras.any fun
      | .noAttack f =>
        match c.attached with
        | some id => id == m.id
        | none => f.matches who side m && decide (f.minAtk ≤ s.atkOf side m) && (!f.fresh || m.fresh)
      | .bind _ => c.attached == some m.id
      | .moreNoAttack => decide ((s.player side.other).monsters.length < (s.player side).monsters.length)
      | .stats .. | .negateTraps | .direct | .battleProof | .per _ | .twice | .pair | .peace _ | .clash _ | .ward ..
      | .flux _
      | .exempt _ | .oneTribute _ | .gag .. | .calm | .hush | .screen .. | .fixed .. | .toll .. => false) &&
        !(s.deaf side m).contains c.id

/-- `who` 一方场上的怪兽 `c` 的「……的怪兽不能攻击」（`AtkLock`）`l` 管得到 `side` 一方的怪兽 `m` 吗 -/
def State.lockHits (s : State) (who : Side) (c : Monster) (l : AtkLock) (side : Side) (m : Monster) : Bool :=
  l.f.matches who side m && (!l.f.fresh || m.fresh) && decide (l.f.minAtk ≤ s.atkOf side m) &&
    (!l.risen || m.normalUp || (m.summoned && m.sp.isSome)) &&
    (!l.overDef || decide (s.defOf who c ≤ s.atkOf side m)) &&
    l.mate.all fun f => (s.player who).monsters.any fun x => x.id != c.id && f.matches who who x

/-- `side` 一方的怪兽 `m` 被场上表侧表示的怪兽的「……的怪兽不能攻击」（`MonsterSpec.lockAttack`，`State.lockHits`）禁止宣言攻击吗
（巨角猛犸）。`hard` 为真时只算宣言之后也不能攻击的（`AtkLock.hard`；`State.attackable`） -/
def State.monsterBlocked (s : State) (side : Side) (m : Monster) (hard : Bool := false) : Bool :=
  [Side.mine, .opp].any fun who => (s.player who).monsters.any fun c =>
    c.faceUp && c.spec.lockAttack.any (fun l => (!hard || l.hard) && s.lockHits who c l side m) &&
      !(s.deaf side m).contains c.id

/-- 怪兽 `m` 有等级，`p` 场上还有别的表侧表示的同等级的怪兽吗（`Control.paired`） -/
def Player.paired (p : Player) (m : Monster) : Bool :=
  m.level != 0 && p.monsters.any fun x => x.id != m.id && x.faceUp && x.level == m.level

/-- 玩家 `p` 的场上有几张卡算进「场上有……」的条件 `k`（`Control`）：怪兽区里满足条件的怪兽（表侧表示的，
`k.faceDown` 时里侧表示的也算；`k.attack` 时只算攻击表示的，`k.dfn` 时只算表侧守备表示的；看卡上原本的数值，只有 `k.minAtk` 看现在的攻击力 `atk`），
`k.filter.sort` 不只是怪兽的话加上魔法与陷阱区里表侧表示的、满足条件的卡。`k.rest` 的话反过来，数不满足 `k.filter` 的
（里侧表示的怪兽算不满足）。`k.sets` 的话只数魔法与陷阱区里侧表示的卡（场地区的不算） -/
def Player.ctlCount (p : Player) (k : Control) (atk : Monster → Nat) : Nat :=
  if k.sets then p.spellTraps.countP fun c => !c.faceUp && !c.card.kind.isField else
  (p.monsters.filter fun m =>
      (m.faceUp || k.faceDown) && (!k.attack || m.pos == .attack) &&
        ((!k.dfn || m.pos == .defense) &&
          (k.came.ok m.sp && (k.emz.all (· == m.zone.isEmz) && ((!k.mats || !m.xyzMats.isEmpty) &&
            ((!k.paired || p.paired m) && (!k.shifted || m.shifted)))))) &&
        ((k.filter.matches m.seen && (m.faceUp || !k.rest)) != k.rest) &&
        (k.minAtk == 0 || decide (k.minAtk ≤ atk m))).length +
    if k.filter.sort == .monster then 0
    else (p.spellTraps.filter fun c => (c.faceUp || k.faceDown) && (k.filter.matches c.card != k.rest)).length

/-- 「场上有……的场合」的条件 `k` 数 `who` 的场上，还是对方的场上（`Control.foe`） -/
def Control.side (k : Control) (who : Side) : Side := if k.foe then who.other else who

@[simp] theorem Control.side_mine {k : Control} (h : k.foe = false) (who : Side) : k.side who = who := by
  simp [Control.side, h]

/-- `Control.minAtk` 看的数值：`side` 一方的怪兽 `m` 现在的攻击力，`k.grown` 的话是比原本的攻击力高多少 -/
def State.sizeOf (s : State) (k : Control) (side : Side) (m : Monster) : Nat :=
  if k.grown then s.atkOf side m - s.origAtkOf side m else s.atkOf side m

@[simp] theorem State.sizeOf_plain {k : Control} (h : k.grown = false) (s : State) (side : Side) :
    s.sizeOf k side = s.atkOf side := by
  funext m; simp [State.sizeOf, h]

/-- 「场上有……的场合」的条件 `k` 对 `who` 成立吗：`who` 的场上（`k.both` 时加上对方的场上）算进去的卡
（`Player.ctlCount`）至少 `k.count` 张；`k.no` 的话反过来，不到 `k.count` 张 -/
def Control.holds (k : Control) (s : State) (who : Side) : Bool :=
  decide (k.count ≤ (s.player (k.side who)).ctlCount k (s.sizeOf k (k.side who)) +
    if k.both then (s.player who.other).ctlCount k (s.sizeOf k who.other) else 0) != k.no

/-- 自己场上的卡最多 1 张（里侧表示的也算），没有手卡（绝对服从魔人，`AtkNeed.lone`） -/
def Player.lone (p : Player) : Bool := decide (p.monsters.length + p.spellTraps.length ≤ 1) && p.hand.isEmpty

/-- `side` 一方的怪兽 `m` 自己的「……的场合才能攻击」（`MonsterSpec.atkNeed`）现在成立吗（没有这样的条件的话总是成立） -/
def State.atkNeedOk (s : State) (side : Side) (m : Monster) : Bool :=
  match m.spec.atkNeed with
  | none => true
  | some .lone => (s.player side).lone
  | some .alone => decide ((s.player side).monsters.length ≤ 1)
  | some (.mate f) => (s.player side).monsters.any fun x => x.id != m.id && f.matches side side x
  | some (.hold k) => k.holds s side

/-- `side` 一方的怪兽 `m` 现在能进行攻击吗（ygopro 的 `card::is_capable_attack`，`Card.IsAttackable`）：攻击表示，没有被魔法与陷阱区
的卡的持续效果禁止「攻击」（六芒星之咒缚、超重力网：`EFFECT_CANNOT_ATTACK`）。和平使者（`MonsterFilter.minAtk`）只是不能
「宣言」攻击（`EFFECT_CANNOT_ATTACK_ANNOUNCE`），宣言之后攻击力上升到它管的范围也能继续攻击。
「除了……以外的自己的怪兽不能攻击」（`Player.stills`）、「其他怪兽不能攻击」（`Player.attackOnly`：攻击宣言时发动的
电子负载融合）、怪兽自己的条件（`State.atkNeedOk`）、别的怪兽的「不能攻击」（`State.monsterBlocked`，只算 `AtkLock.hard`
的）也禁止攻击 -/
def State.attackable (s : State) (side : Side) (m : Monster) : Bool :=
  m.pos == .attack && (!(s.player side).stills m && !(s.player side).attackOnly.any (· != m.id) && s.atkNeedOk side m &&
    !s.monsterBlocked side m true) &&
  ![Side.mine, .opp].any fun who => (s.player who).spellTraps.any fun c =>
    c.faceUp && !s.auraOff c && (c.card.kind.auras.any fun
      | .noAttack f =>
        match c.attached with
        | some id => id == m.id
        | none => f.minAtk == 0 && f.matches who side m && (!f.fresh || m.fresh)
      | .bind _ => c.attached == some m.id
      | .stats .. | .negateTraps | .direct | .battleProof | .per _ | .twice | .pair | .peace _ | .clash _ | .ward ..
      | .flux _
      | .exempt _ | .oneTribute _ | .gag .. | .moreNoAttack | .calm | .hush | .screen ..
      | .fixed .. | .toll .. => false) &&
        !(s.deaf side m).contains c.id

/-- `side` 一方的怪兽 `m` 不能宣言攻击吗：通常召唤的回合的过迟的兽人（`MonsterSpec.lateAttack`；`MonsterSpec.lateFlip` 的话
反转的回合也是），
魔法与陷阱区的卡的持续效果（`State.auraBlocked`），怪兽的持续效果（`State.monsterBlocked`），
奇异三叶草「其他怪兽不能攻击宣言」（`Player.attackOnly` 里有别的编号），
让它特殊召唤的效果写着「不能攻击」（`Monster.limit`），这回合不能宣言攻击的誓约（`Player.mute`），
自己的「……的场合才能攻击」不成立的时候（`State.atkNeedOk`：绝对服从魔人在自己场上有别的卡、自己有手卡的时候） -/
def State.attackBlocked (s : State) (side : Side) (m : Monster) : Bool :=
  (m.spec.lateAttack && (m.normalUp || (m.spec.lateFlip && (m.flipUp || m.turnedUp)))) || s.auraBlocked side m ||
    s.monsterBlocked side m ||
    (s.player side).attackOnly.any (· != m.id) || m.limit == .noAttack || (s.player side).mute m ||
    !s.atkNeedOk side m

/-- 怪兽 `m` 装备着「可以攻击 2 次」的卡吗（`Aura.twice`；效果被无效的陷阱卡的不算，`State.auraOff`）。
闪光之双剑-雷震 -/
def State.auraTwice (s : State) (m : Monster) : Bool :=
  [Side.mine, .opp].any fun who => (s.player who).spellTraps.any fun c =>
    c.faceUp && c.attached == some m.id && !s.auraOff c && c.card.kind.auras.contains .twice &&
      !(s.deaf .mine m).contains c.id

/-- 怪兽 `m` 装备着「最多 2 次可以向怪兽攻击」的卡吗（`Aura.pair`）。未界域捕缚作战、星际仙踪-光线剑 -/
def State.auraPair (s : State) (m : Monster) : Bool :=
  [Side.mine, .opp].any fun who => (s.player who).spellTraps.any fun c =>
    c.faceUp && c.attached == some m.id && !s.auraOff c && c.card.kind.auras.contains .pair &&
      !(s.deaf .mine m).contains c.id

/-- 双方的魔法与陷阱区（场地区域）里有表侧表示的卡名是 `n` 的卡吗（ygopro 的 `Duel.IsEnvironment`：
场地区域和魔法与陷阱区，双方的都算；那张卡的效果被无效也算） -/
def State.environment (s : State) (n : String) : Bool :=
  [Side.mine, .opp].any fun who => (s.player who).spellTraps.any fun c => c.faceUp && c.card.name == n

/-- 怪兽 `m` 这回合能攻击几次：效果给的「可以攻击 2 次」（`Monster.twice`），装备卡的（`State.auraTwice`），
「只要场上有……存在」（`MonsterSpec.twiceWith`，`State.environment`）、「对方场上有怪兽存在的场合」（`MonsterSpec.twiceFoe`）
有一个的话 2 次，否则 `Monster.maxAttacks`。
不会叠加（ygopro 的 `EFFECT_EXTRA_ATTACK` 取最大的那一个），所以最多 2 次（`State.maxAttacks_le`） -/
def State.maxAttacks (s : State) (m : Monster) : Nat :=
  if m.twice || s.auraTwice m || m.spec.twiceWith.any s.environment ||
      (m.spec.twiceFoe && !s.opp.monsters.isEmpty) then 2
  else m.maxAttacks

/-- 怪兽 `a` 这个战斗阶段已经攻击过 `n` 次，`hits` 是这个战斗阶段宣言过的攻击（攻击的怪兽、攻击对象）。攻击次数允许它再攻击
编号是 `t` 的怪兽（`none`：直接攻击）吗：是「只再 1 次可以继续攻击」的那次（`chained`）；或者 `n` 比能攻击的次数
（`State.maxAttacks`）小；或者「可以向对方场上的全部怪兽各作 1 次攻击」（`MonsterSpec.attackAll`），`t` 是还没有攻击过的怪兽，
没有直接攻击过（只能向特殊召唤的怪兽这样攻击的话，`t` 要是特殊召唤的，也没有攻击过别的怪兽：`Monster.sweepOk`、
`State.slights`）；或者「最多 2 次可以向怪兽攻击」（`State.auraPair`），`n` 不到 2，`t` 是怪兽，没有直接攻击过。
ygopro 的 `field::get_attack_target` -/
def State.allows (s : State) (a : Monster) (n : Nat) (hits : List (Nat × Option Nat)) (chained : Bool)
    (t : Option Nat) : Bool :=
  chained || decide (n < s.maxAttacks a) ||
    (a.attackAll && (t.bind s.opp.monster?).any a.sweepOk && !hits.contains (a.id, none) && !hits.contains (a.id, t)) ||
    (decide (n < 2) && s.auraPair a && t.isSome && !hits.contains (a.id, none))

/-- 进行中的攻击的怪兽 `a`，攻击次数允许这次攻击的攻击对象是 `t` 吗（`State.allows`）：这次攻击已经算进 `Monster.attacks` 了，
但是不在 `State.hits` 里 -/
def State.stays (s : State) (a : Monster) (t : Option Nat) : Bool :=
  s.allows a (a.attacks - 1) s.hits (s.battle.any (·.chained)) t

/-- 怪兽 `a` 向 `t` 攻击的话，它不能再「向特殊召唤的怪兽各作 1 次攻击」了吗（`MonsterSpec.sweeps`）：`t` 不是那样的怪兽。
在 `State.hits` 里记作直接攻击过。ygopro 的 `attack_all_target_check`（它在每次改变攻击对象之后也看一次） -/
def State.slights (s : State) (a : Monster) (t : Option Nat) : List (Nat × Option Nat) :=
  if (t.bind s.opp.monster?).all a.sweepOk then [] else [(a.id, none)]

/-- 这个战斗阶段宣言过的攻击：`State.hits` 和最后宣言的那次 -/
def State.struck (s : State) : List (Nat × Option Nat) :=
  match s.lastAttacker with
  | some a => (a, s.lastTarget) :: s.hits
  | none => s.hits

/-- 回合玩家现在还能进入战斗阶段吗（ygopro 的 `Duel.IsAbleToEnterBP`：战斗阶段之前，不是先攻的第 1 回合，
不受「不能进行战斗阶段」的限制）：主要阶段 1，不是第 1 回合（`State.firstTurn`），没有「不能进行战斗阶段」的誓约
（`Player.noBattle`）。和进入战斗阶段的条件（`Action.battle`）一样 -/
def State.canEnterBP (s : State) : Bool := s.phase == .main1 && !s.firstTurn && !s.me.noBattle

/-! ## 不能选择为攻击对象 -/

/-- `who` 一方场上的怪兽 `c` 的「对方不能选择……作为攻击对象」（`Screen`）让同一方场上的怪兽 `m` 不能被选择吗
（`ms` 是 `who` 一方场上的怪兽，`now` 是「场上有……」的条件现在成立吗）：`c` 要表侧表示 -/
def Monster.screens (c : Monster) (who : Side) (ms : List Monster) (m : Monster)
    (now : Control → Bool := fun _ => false) : Bool :=
  c.faceUp && match c.spec.screen with
    | some (.others f atk) => c.id != m.id && f.matches who who m && (!atk || c.pos == .attack)
    | some (.self f) => c.id == m.id && ms.any fun x => x.id != c.id && f.matches who who x
    | some (.unlike f _) => c.name != m.name && f.matches who who m
    | some .hidden => c.id == m.id && ms.any (·.pos == .faceDown)
    | some (.cond k) => c.id == m.id && now k
    | some (.group f down) => f.matches who who m && (!down || m.pos == .faceDown)
    | none => false

/-- `side` 的对方场上的怪兽 `c` 让 `side` 一方场上的怪兽 `m` 不能被选择为攻击对象吗：机甲狙击兵（`Screen.unlike` 的 `both`） -/
def Monster.screensFoe (c : Monster) (side : Side) (m : Monster) : Bool :=
  c.faceUp && match c.spec.screen with
    | some (.unlike f true) => c.name != m.name && f.matches side side m
    | _ => false

/-- `side` 一方表侧表示的魔法陷阱卡让自己场上的怪兽 `m` 不能被对方选择为攻击对象吗（`Aura.screen`）；`z` 是攻击怪兽不受影响的卡。
棉花糖的眼镜、零零封锁 -/
def State.auraScreens (s : State) (side : Side) (m : Monster) (z : List Nat) : Bool :=
  (s.player side).spellTraps.any fun c => c.faceUp && !s.auraOff c && !z.contains c.id && c.card.kind.auras.any fun
    | .screen f ifs zero _ => f.matches side side m && ifs.all (·.holds s side) && (!zero || s.atkOf side m == 0)
    | _ => false

/-- `side` 一方场上的怪兽 `m` 不能被选择为攻击对象吗（那一方场上的怪兽的 `MonsterSpec.screen`；机甲狙击兵的话对方场上的也看，
`Monster.screensFoe`；魔法陷阱卡看 `State.auraScreens`）。`z` 是攻击怪兽
不受影响的卡（`State.deaf`）：「不能选择别的怪兽作为攻击对象」是对攻击怪兽的效果（ygopro 的
`EFFECT_CANNOT_SELECT_BATTLE_TARGET`），「不能选择这张卡」（`Screen.self`、`Screen.cond`）是对它自己的 -/
def State.screened (s : State) (side : Side) (m : Monster) (z : List Nat := []) : Bool :=
  let ms := (s.player side).monsters
  ms.any (fun c => c.screens side ms m (·.holds s side) && (c.id == m.id || !z.contains c.id)) ||
    ((s.player side.other).monsters.any (fun c => c.screensFoe side m && !z.contains c.id) || s.auraScreens side m z)

/-- 这只怪兽自己的效果让它现在不能直接攻击（`MonsterSpec.noDirect`） -/
def Monster.directBarred (m : Monster) : Bool :=
  match m.spec.noDirect with
  | some .always => true
  | some .bare => m.xyzMats.isEmpty
  | none => false

/-- 对方的魔法陷阱卡让自己的怪兽 `a` 现在不能直接攻击吗（`Aura.screen` 的 `sole`；ygopro 的脚本另外登记一个
`EFFECT_CANNOT_DIRECT_ATTACK`）：棉花糖的眼镜（对方场上有「棉花糖」的时候） -/
def State.directSealed (s : State) (a : Monster) : Bool :=
  s.opp.spellTraps.any fun c => c.faceUp && !s.auraOff c && !(s.deaf .mine a).contains c.id &&
    c.card.kind.auras.any fun
      | .screen _ ifs _ true => ifs.all (·.holds s .opp)
      | _ => false

/-- 自己的怪兽 `a` 不能直接攻击吗：自己的效果（`Monster.directBarred`），或者对方的魔法陷阱卡（`State.directSealed`） -/
def State.directOff (s : State) (a : Monster) : Bool := a.directBarred || s.directSealed a

/-- 效果改变攻击对象的时候（`State.redirect`），自己的怪兽 `a` 能攻击编号是 `t` 的对方怪兽吗；`none`：能变成直接攻击吗。
直接攻击只要没有「不能直接攻击」（ygopro 的 `Duel.ChangeAttackTarget(nil)` 只看 `EFFECT_CANNOT_DIRECT_ATTACK`）；
怪兽的话和选择攻击对象（`State.aimAt`、`State.stays`）一样 -/
def State.canTurn (s : State) (a : Monster) : Option Nat → Bool
  | none => a.limit != .noDirect && !s.directOff a
  | some id =>
    ((s.opp.monster? id).any fun d => !(a.spec.onlyDirect || s.screened .opp d (s.deaf .mine a))) && s.stays a (some id)

/-- **改变攻击对象**（`Effect.redirect`、`Lure`；ygopro 的 `Duel.ChangeAttackTarget`）：攻击对象变成编号是 `t` 的怪兽
（`none`：变成直接攻击）。攻击要还在伤害步骤之前、没有停止（`Attack.stopped`），攻击的怪兽现在能攻击
（`State.attackable`）、不是不受 `x` 影响的、能攻击新的攻击对象（`State.canTurn`），不然不变。
变了的话像重新选择攻击对象一样记下现在对方场上的怪兽（`Attack.foes`）；变成怪兽的话之后还要打开响应窗口（`Attack.moved`） -/
def State.redirect (s : State) (x : Option Source) (t : Option Nat) : State :=
  match s.battle with
  | some b =>
    if b.step == .declared && !b.stopped && b.target != t && (s.me.monster? b.attacker).any fun a =>
        s.attackable .mine a && !s.immune x .mine a && s.canTurn a t then
      { s with battle := some { b with target := t, foes := s.opp.monsters.map (·.id), rolled := false,
                                       forced := b.forced || t.isNone, moved := t.isSome, turns := b.turns + 1 },
               lastTarget := t }
    else s
  | none => s

/-- 攻击 `b` 被无效了：伤害步骤之前的话攻击结束；同一条连锁里已经马上进行了伤害计算（`Lure.now`）的话战斗照样处理完 -/
def State.dropAttack (s : State) (b : Attack) : State :=
  if b.step == .declared then { s with battle := none } else s

/-- 回合玩家的怪兽 `m` 被束缚、不能改变表示形式吗（六芒星之咒缚、暗之咒缚；`Aura.fixed`：重力之斧-咆哮） -/
def State.positionLocked (s : State) (m : Monster) : Bool :=
  [Side.mine, .opp].any fun who => (s.player who).spellTraps.any fun c =>
    c.faceUp && !s.auraOff c && (c.card.kind.auras.any fun
      | .bind _ => c.attached == some m.id
      | .fixed f worn => f.matches who .mine m && (!worn || c.attached == some m.id)
      | _ => false) && !(s.deaf .mine m).contains c.id

/-! ## 怪兽区和连接标记 -/

/-- 在主要怪兽区的怪兽数（额外怪兽区的不算） -/
def mainCount (ms : List Monster) : Nat := (ms.map Monster.zone).countP fun z => !z.isEmz

/-- 在额外怪兽区的怪兽数 -/
def emzCount (ms : List Monster) : Nat := (ms.map Monster.zone).countP Zone.isEmz

/-- 额外怪兽区（`right`：从回合玩家看右边那个）在 `side` 一方主要怪兽区的第几格（从 `side` 看）的上面：
回合玩家看是第 1、3 格，对手看左右反过来 -/
def emzCol : Side → Bool → Nat
  | .mine, r => if r then 3 else 1
  | .opp, r => if r then 1 else 3

/-- `side` 一方的连接怪兽在 `z`，它的连接标记 `a` 指着自己主要怪兽区的哪一格（从 `side` 看）：
在主要怪兽区的连接怪兽看左右，在额外怪兽区的看左下、下、右下 -/
def Arrow.ownCol (side : Side) : Zone → Arrow → Option Nat
  | .col c, .left => if 1 ≤ c then some (c - 1) else none
  | .col c, .right => if c + 1 < maxMonsters then some (c + 1) else none
  | .emz r, .bottomLeft => some (emzCol side r - 1)
  | .emz r, .bottom => some (emzCol side r)
  | .emz r, .bottomRight => some (emzCol side r + 1)
  | _, _ => none

/-- `side` 的对手的连接怪兽在 `z`，它的连接标记 `a` 指着 `side` 一方主要怪兽区的哪一格（从 `side` 看）：
在额外怪兽区的连接怪兽看左上、上、右上（对手的左边是 `side` 的右边） -/
def Arrow.foeCol (side : Side) : Zone → Arrow → Option Nat
  | .emz r, .topLeft => some (emzCol side r + 1)
  | .emz r, .top => some (emzCol side r)
  | .emz r, .topRight => some (emzCol side r - 1)
  | _, _ => none

/-- `side` 一方主要怪兽区里被连接标记指着的格（`ms` 是 `side` 一方的怪兽，`os` 是对方的） -/
def linkedCols (side : Side) (ms os : List Monster) : List Nat :=
  ms.flatMap (fun m => m.spec.arrows.filterMap (Arrow.ownCol side m.zone)) ++
    os.flatMap (fun m => m.spec.arrows.filterMap (Arrow.foeCol side m.zone))

/-- `side` 一方（怪兽区里是 `ms`，对方的是 `os`）能把一只怪兽（`link`：连接怪兽）放到 `z` 吗；
`extra`：从额外卡组特殊召唤。

* 不是连接怪兽的怪兽放在主要怪兽区不记格子（`.main`）：主要怪兽区不到 5 只就放得下；
* 连接怪兽放在主要怪兽区的一格（`.col c`）：主要怪兽区不到 5 只，那一格没有别的连接怪兽；
  从额外卡组特殊召唤的话，那一格还要有连接标记指着；
* 额外怪兽区（`.emz r`）只能放从额外卡组特殊召唤的怪兽：自己没有在用额外怪兽区，那一个对方也没有在用。 -/
def placeOk (side : Side) (ms os : List Monster) (link extra : Bool) : Zone → Bool
  | .main => !link && decide (mainCount ms < maxMonsters)
  | .col c => link && decide (c < maxMonsters) && decide (mainCount ms < maxMonsters) &&
      !ms.any (·.zone == .col c) && (!extra || (linkedCols side ms os).contains c)
  | .emz r => extra && emzCount ms == 0 && !os.any (·.zone == .emz r)

/-- 召唤的时候可以选的位置 -/
def allZones : List Zone := [.main, .emz false, .emz true] ++ (List.range maxMonsters).map Zone.col

/-- 从手卡特殊召唤的条件里数张数（`ProcCond.count`）时，代替「影响的那只怪兽」的占位：不在场上，也没有卡名 -/
def Monster.nobody : Monster :=
  { name := "", spec := { level := 0, atk := 0, dfn := 0, race := .warrior, attr := .light } }

/-- 召唤规则的特殊召唤的条件（`ProcCond`）现在成立吗（自己是回合玩家） -/
def State.procCond (s : State) : ProcCond → Bool
  | .free => true
  | .noMonsters oppHas => s.me.monsters.isEmpty && (!oppHas || !s.opp.monsters.isEmpty)
  | .control f n oppHas =>
    decide (n ≤ s.me.monsters.countP fun m => m.faceUp && f.matches m.seen) && (!oppHas || !s.opp.monsters.isEmpty)
  | .sameRace n => s.me.monsters.any fun m =>
    m.faceUp && decide (n ≤ s.me.monsters.countP fun x => x.faceUp && x.spec.race == m.spec.race)
  | .oppMore n => decide (s.me.monsters.length + n ≤ s.opp.monsters.length)
  | .oppNone => s.opp.monsters.isEmpty
  | .oppAtk n => s.opp.monsters.any fun m => m.faceUp && decide (n ≤ s.atkOf .opp m)
  | .oppAtLeast n => decide (n ≤ s.opp.monsters.length)
  | .handOnly => s.me.hand.length == 1
  | .grave f n => decide (n ≤ ((s.me.grave.filter (f.matches ·.lying)).map (·.lying.call)).eraseDups.length)
  | .graveOnly f => s.me.grave.any (·.isMonster) && s.me.grave.all fun c => !c.isMonster || f.matches c.lying
  | .lpAtMost n => decide (s.me.lp ≤ n)
  | .behind => decide (s.me.lp < s.opp.lp)
  | .count p least most =>
    let k := s.perCount .mine .nobody p
    decide (least ≤ k) && most.all fun n => decide (k ≤ n)
  | .onlyMine f => s.me.monsters.all fun m => m.faceUp && f.matches m.seen
  | .both a b => s.procCond a && s.procCond b
  | .either a b => s.procCond a || s.procCond b
  | .names f n => decide (n ≤ ((s.me.monsters.filter fun m => m.faceUp && f.matches m.seen).map
      Monster.call).eraseDups.length)
  | .extraLess n => decide (s.me.extra.length + s.me.extraUp.length + n ≤ s.opp.extra.length + s.opp.extraUp.length)
  | .fields ks => ks.all (·.holds s .mine)

/-- `who` 一方看来的局面（自己是 `me`） -/
def State.seenBy (s : State) : Side → State
  | .mine => s
  | .opp => { s with me := s.opp, opp := s.me }

/-! ## 融合召唤的素材 -/

/-- 卡 `cs` 能一张对一个地满足融合素材的条件 `fs` 吗（张数正好） -/
def matchMats : List CardFilter → List Card → Bool
  | [], cs => cs.isEmpty
  | f :: fs, cs =>
    (List.range cs.length).any fun j =>
      match cs[j]? with
      | some c => f.matches c && matchMats fs (cs.eraseIdx j)
      | none => false

/-- `who` 一方的融合、仪式召唤的效果能用 `side` 一方场上的怪兽 `ms` 作为素材（解放）吗：不受这种卡（`kind`：一般是魔法卡）的
效果影响的怪兽不行（ygopro 的融合魔法结算时的 `not c:IsImmuneToEffect(e)`、`field::get_ritual_material`；
陷阱卡的仪式召唤也当作魔法卡的效果看） -/
def State.canMelt (s : State) (who : Side) (ms : List Monster) (side : Side := who) (kind : FxKind := .spell) :
    Bool :=
  ms.all fun m => !s.immuneTo { who, kind } side m

/-- 融合召唤的别的地方的素材 `x`（`Target.fusion` 的 `more`）在哪里 -/
def matSrc (x : Nat) : MatSrc :=
  match x % 6 with
  | 0 => .foe
  | 1 => .grave
  | 2 => .foeGrave
  | 3 => .banished
  | 4 => .deck
  | _ => .extra

/-- 别的地方的素材 `xs` 里在第 `k` 个地方（`matSrc`）的那些的位置 -/
def srcIdxs (k : Nat) (xs : List Nat) : List Nat := (xs.filter (· % 6 == k)).map (· / 6)

/-- `who` 融合召唤时别的地方的素材 `x` 是哪张卡：对方场上的只有表侧表示的怪兽；墓地的卡按墓地里的样子看（`Card.lying`） -/
def State.matCard (s : State) (who : Side) (x : Nat) : Option Card :=
  match matSrc x with
  | .foe => ((s.player who.other).monsters[x / 6]?.filter Monster.faceUp).map Monster.seen
  | .grave => (s.player who).grave[x / 6]?.map Card.lying
  | .foeGrave => (s.player who.other).grave[x / 6]?.map Card.lying
  | .banished => (s.player who).banished[x / 6]?
  | .deck => (s.player who).deck[x / 6]?
  | _ => (s.player who).extra[x / 6]?

/-- 融合召唤选的素材：每一张在哪里、是什么卡。先是手卡的，再是自己场上的，最后是别的地方的（`xs`） -/
def State.matList (s : State) (who : Side) (hs fs xs : List Nat) : List (MatSrc × Card) :=
  ((pickIdxs hs (s.player who).hand).map fun c => (.hand, c)) ++
    ((pickIdxs fs (s.player who).monsters).map fun m => (.field, m.seen)) ++
    xs.filterMap fun x => (s.matCard who x).map fun c => (matSrc x, c)

/-- 融合召唤 `c` 时，能用这一批素材 `k` 吗（`l` 是选的全部素材）：场上的条件（`Stock.ifs`、`Stock.any`），
基本分（`Stock.behind`），融合召唤的怪兽（`Stock.as`），用了……（`Stock.key`） -/
def Stock.open (k : Stock) (s : State) (who : Side) (c : Card) (l : List (MatSrc × Card)) : Bool :=
  (if k.any then k.ifs.any (·.holds s who) else k.ifs.all (·.holds s who)) &&
    (!k.behind || decide ((s.player who).lp < (s.player who.other).lp)) && k.as.all (·.matches c) &&
    k.key.all fun f => l.any fun x => k.keyAt.contains x.1 && f.matches x.2

/-- 融合召唤 `c`，用素材 `l`（自己场上的是第 `fs` 只），满足 `m` 的条件吗：每一张都在能用的一批里（`Melt.stock`、`Stock.open`），
满足那一批的条件；每一批不超过张数；包括要有的怪兽（`Melt.need`、`Melt.me`）；总张数对；
「必须用「……」特殊召唤」的怪兽要算是用那张卡（`Card.meltBy`） -/
def State.meltOk (s : State) (who : Side) (m : Melt) (c : Card) (fs : List Nat) (l : List (MatSrc × Card)) : Bool :=
  (l.all fun x => (m.stock x.1).any fun k => k.f.matches x.2 && k.open s who c l) &&
    (m.stocks.all fun k => decide ((l.filter (k.srcs.contains ·.1)).length ≤ k.most)) &&
    (m.need.all fun f =>
      decide (m.needs ≤ (l.filter fun x => (!m.mine || x.1 == .field) && f.matches x.2).length)) &&
    (!m.me || m.self.any fun id => (pickIdxs fs (s.player who).monsters).any fun y => y.id == id && y.faceUp) &&
    decide (m.least ≤ l.length) && (decide (l.length ≤ m.most) && c.meltBy m.calls)

/-- 融合召唤第 `i` 张额外卡组的卡时，别的地方的素材 `xs` 合法吗：编号从小到大，都有那张卡，不是融合召唤的那张自己；
对方场上的怪兽不能不受效果影响（`State.canMelt`） -/
def State.moreOk (s : State) (who : Side) (m : Melt) (i : Nat) (xs : List Nat) : Bool :=
  strictlyIncreasing xs && xs.all (fun x => (s.matCard who x).isSome && x != 6 * i + 5) &&
    s.canMelt who (pickIdxs (srcIdxs 0 xs) (s.player who.other).monsters) who.other m.kind

/-- `who` 的融合召唤（效果 `.fusion f m`）选额外卡组的第 `i` 张卡，第 `hs` 张手卡、自己怪兽区的第 `fs` 只怪兽和
别的地方的 `xs`（`matSrc`）作为素材，合法吗：那张卡是满足 `f` 的融合怪兽；手卡和场上的怪兽（里侧表示的也可以）
编号从小到大、都在范围里，张数正好，一张对一个地满足素材的条件；素材离场之后放得下（`placeOk`）：
主要怪兽区（`.main`），或者额外怪兽区；不能特殊召唤这张卡的话（`State.maySpecial`：誓约、场上的封锁）不行；
场上的怪兽不受这个效果影响的话不行（`State.canMelt`）；别的地方的素材合法（`State.moreOk`），素材满足 `m` 的条件
（`State.meltOk`），要回到卡组的话最多 `maxSunk` 张 -/
def State.fusionOk (s : State) (who : Side) (f : CardFilter) (m : Melt) (i : Nat) (hs fs xs : List Nat) (z : Zone) :
    Bool :=
  let p := s.player who
  match p.extra[i]? with
  | some c =>
    match c.kind with
    | .monster spec =>
      match spec.extra with
      | some (.fusion slots) =>
        let l := s.matList who hs fs xs
        f.matches c && strictlyIncreasing hs && hs.all (· < p.hand.length) &&
          strictlyIncreasing fs && fs.all (· < p.monsters.length) &&
          hs.length + fs.length + xs.length == slots.length && matchMats slots (l.map Prod.snd) &&
          placeOk who (dropIdxs fs p.monsters) (dropIdxs (srcIdxs 0 xs) (s.player who.other).monsters) false true z &&
          s.maySpecial who c .fusion && s.canMelt who (pickIdxs fs p.monsters) who m.kind &&
          (s.moreOk who m i xs && s.meltOk who m c fs l && (!m.sinks || decide (slots.length ≤ maxSunk)))
      | _ => false
    | _ => false
  | none => false

/-- 「这张卡不能作为……素材」（`MatBan`）管 `k` 这种召唤吗 -/
def MatBan.on (b : MatBan) : ExtraKind → Bool
  | .fusion _ => false
  | .synchro .. => b.synchro
  | .xyz .. => b.xyz
  | .link .. => b.link

/-- 用素材 `ms` 召唤额外卡组的怪兽 `c`（召唤条件 `k`）的话，`ms` 里的怪兽 `m` 可以作为素材吗：没有「不能作为……素材」的
（`MonsterSpec.matBans`；只管特殊召唤的怪兽的 `MatBan.sp`、只管特殊召唤的回合的 `MatBan.fresh`）、或者这次是例外的
（`MatBan.but`、`MatBan.mates`），也没有特殊召唤它的效果写着「不能作为同调素材」
（`AtkLimit.noSynchro`） -/
def Monster.lends (m : Monster) (k : ExtraKind) (c : Card) (ms : List Monster) : Bool :=
  (m.limit != .noSynchro || !({ synchro := true } : MatBan).on k) && m.spec.matBans.all fun b =>
    !b.on k || (b.sp && m.sp.isNone || b.fresh && !(m.summoned && m.sp.isSome)) ||
      (b.but.isSome || b.mates.isSome) && b.but.all (·.matches c) &&
        b.mates.all fun f => ms.all fun x => x.id == m.id || f.matches x.seen

/-- 效果从额外卡组特殊召唤（`Effect.fromExtra`）的召唤方法：升阶是超量召唤，当作融合召唤（`Call.fus`）的话是融合召唤，
否则是 `SpHow.extra` -/
def Call.how (m : Call) : SpHow := if m.rank.isSome then .xyz else if m.fus then .fusion else .extra

/-- 升阶（`RankUp`）：怪兽 `x` 能作为素材，把额外卡组的怪兽 `c`（`spec`）重叠在上面吗：`x` 是表侧表示的、衍生物以外的，
没有「不能作为超量素材」（`Monster.lends`）；`c` 是超量怪兽，阶级、种族、属性、卡名合适 -/
def RankUp.fits (r : RankUp) (x : Monster) (c : Card) (spec : MonsterSpec) : Bool :=
  (match spec.extra with
    | some (.xyz a b n more f) => x.lends (.xyz a b n more f) c [x]
    | _ => false) && x.faceUp && !x.token &&
    r.step.all (fun n => spec.rank == x.spec.rank + n || (r.either && spec.rank + n == x.spec.rank)) &&
    (!r.race || spec.race == x.spec.race) && (!r.attr || spec.attr == x.spec.attr) &&
    (!r.rename || c.name != x.name) && (r.series.isEmpty || r.series.any c.series.contains)

/-- 升阶的素材：`who` 自己场上的、`Call.self` 写着的怪兽（不是升阶的话没有） -/
def State.callBase (s : State) (who : Side) (m : Call) : Option Monster :=
  if m.rank.isSome then m.self.bind (s.player who).monster? else none

/-- `who` 用效果从额外卡组特殊召唤（效果 `.fromExtra f m`）第 `i` 张卡，放在 `z`，合法吗：那张卡是满足 `f` 的怪兽，
能特殊召唤它（`State.maySpecial`）。不用素材的：当作融合召唤（`Call.fus`）的话要是融合怪兽，不当作的话不能是
「必须融合（同调……）召唤」的怪兽（`MonsterSpec.noSpecial`）；「必须用「……」特殊召唤」的怪兽（`MonsterSpec.only`）要算是用
那张卡（`Call.calls`）；放得下（`placeOk`；写着「到额外怪兽区」的话（`Call.emz`）只能是那里）。
升阶（`Call.rank`）：素材（`State.callBase`）还在自己场上、合适（`RankUp.fits`）、不是不受这种卡的效果影响（`State.canMelt`），
它离开之后放得下 -/
def State.callOk (s : State) (who : Side) (f : CardFilter) (m : Call) (i : Nat) (z : Zone) : Bool :=
  match (s.player who).extra[i]? with
  | some c =>
    match c.kind with
    | .monster spec =>
      f.matches c && (!m.emz || z.isEmz) && s.maySpecial who c m.how &&
        match m.rank with
        | none => (spec.isType .fusion || !m.fus) &&
            (match spec.only with
             | some n => m.calls == some n
             | none => m.fus || !spec.noSpecial) &&
            placeOk who (s.player who).monsters (s.player who.other).monsters false true z
        | some r => (s.callBase who m).any fun x => r.fits x c spec && s.canMelt who [x] who r.kind &&
            placeOk who ((s.player who).monsters.filter (·.id != x.id)) (s.player who.other).monsters false true z
    | _ => false
  | none => false

/-! ## 仪式召唤 -/

/-- 仪式召唤解放的怪兽的等级合计（等级是 `lvs`）够不够仪式怪兽的等级 `lv`：`exact` 为真时正好等于；
否则在 `lv` 以上，而且没有多余的怪兽（去掉任何一只合计都不到 `lv`；和 ygopro 的 `CheckWithSumGreater` 一样） -/
def ritualSum (exact : Bool) (lv : Nat) (lvs : List Nat) : Bool :=
  if exact then lvs.sum == lv else decide (lv ≤ lvs.sum) && lvs.all fun l => decide (lvs.sum - l < lv)

/-- 仪式召唤的素材的等级：怪兽卡的等级（有等级的怪兽才行，`MonsterSpec.hasLevel`；不是怪兽卡的话 `none`） -/
def Card.ritualLevel (c : Card) : Option Nat :=
  match c.kind with
  | .monster spec => if spec.hasLevel && decide (0 < spec.level) then some spec.level else none
  | _ => none

/-- 仪式召唤的仪式怪兽：`who` 自己的 `x` 里的第 `i` 张卡（手卡、墓地、卡组、除外的卡） -/
def State.riteCard (s : State) (who : Side) (x : MatSrc) (i : Nat) : Option Card :=
  match x with
  | .hand => (s.player who).hand[i]?
  | .grave => (s.player who).grave[i]?
  | .deck => (s.player who).deck[i]?
  | .banished => (s.player who).banished[i]?
  | _ => none

/-- 仪式召唤 `x` 的第 `i` 张卡 `c`（`spec`），用别的地方的素材 `xs`、全部素材 `l`（自己场上的是第 `fs` 只），满足 `m` 的条件吗：
那里的仪式怪兽可以选（`Rite.srcs`）；`xs` 编号从小到大，都有那张卡，不是仪式怪兽自己；对方场上的怪兽不能不受效果影响；
素材都是能用的（`State.meltOk`）；`Rite.each` 每一个条件都有；没有仪式怪兽写着「不能用……」的（`MonsterSpec.riteNot`） -/
def State.riteOk (s : State) (who : Side) (m : Rite) (c : Card) (spec : MonsterSpec) (x : MatSrc) (i : Nat)
    (fs xs : List Nat) (l : List (MatSrc × Card)) : Bool :=
  m.srcs.contains x && strictlyIncreasing xs &&
    xs.all (fun y => (s.matCard who y).isSome && !(matSrc y == x && y / 6 == i)) &&
    s.canMelt who (pickIdxs (srcIdxs 0 xs) (s.player who.other).monsters) who.other m.melt.kind &&
    s.meltOk who m.melt c fs l && (m.each.all fun f => l.any fun y => f.matches y.2) &&
    spec.riteNot.all fun f => l.all fun y => !f.matches y.2

/-- `who` 的仪式召唤（效果 `.ritual f e m`）选第 `i` 张手卡（`x`：别的地方的），解放第 `hs` 张手卡和自己怪兽区的第 `fs` 只怪兽
（和别的地方的 `xs`，`matSrc`），合法吗：那张卡是满足 `f` 的仪式怪兽，不在 `hs` 里；手卡和场上的怪兽（里侧表示的也可以）
编号从小到大、都在范围里；素材至少 1 只，都是有等级的怪兽，等级合计满足 `ritualSum`；不用素材的话（`Rite.toll`）没有素材，
付得起基本分；素材离开之后主要怪兽区放得下；不能特殊召唤这张卡的话（`State.maySpecial`：誓约、场上的封锁，看解放之前的场面）
不行；场上的怪兽不受魔法卡（`Melt.kind`）的效果影响的话不行（`State.canMelt`）；素材满足 `m` 的条件（`State.riteOk`），
要回到卡组的话最多 `maxRite` 张 -/
def State.ritualOk (s : State) (who : Side) (f : CardFilter) (e : Bool) (i : Nat) (hs fs : List Nat)
    (m : Rite := {}) (x : MatSrc := .hand) (xs : List Nat := []) : Bool :=
  let p := s.player who
  match s.riteCard who x i with
  | some c =>
    match c.kind with
    | .monster spec =>
      let l := s.matList who hs fs xs
      let mats := l.map Prod.snd
      spec.ritual && f.matches c && !(x == .hand && hs.contains i) && strictlyIncreasing hs &&
        hs.all (· < p.hand.length) && strictlyIncreasing fs && fs.all (· < p.monsters.length) &&
        (match m.toll with
          | some n => l.isEmpty && decide (n * spec.level < p.lp)
          | none => !l.isEmpty && mats.all (·.ritualLevel.isSome) &&
              ritualSum e spec.level (mats.filterMap Card.ritualLevel)) &&
        placeOk who (dropIdxs fs p.monsters) (dropIdxs (srcIdxs 0 xs) (s.player who.other).monsters) false false
            .main && s.maySpecial who c .ritual && s.canMelt who (pickIdxs fs p.monsters) who m.melt.kind &&
          (pickIdxs fs p.monsters).all (!·.noRelease) &&
          (!m.melt.sinks || decide (hs.length + fs.length + xs.length ≤ maxRite)) && s.riteOk who m c spec x i fs xs l
    | _ => false
  | none => false

/-! ## 金满之壶 -/

/-- 金满之壶（`Effect.refill`）选的卡合法吗：自己墓地的第 `gs` 这几张和额外卡组里表侧表示的第 `us` 这几张
（编号从小到大、都在范围里），合计正好 3 张，都是灵摆怪兽卡 -/
def Player.refillOk (p : Player) (gs us : List Nat) : Bool :=
  strictlyIncreasing gs && gs.all (· < p.grave.length) && strictlyIncreasing us && us.all (· < p.extraUp.length) &&
    gs.length + us.length == 3 && (pickIdxs gs p.grave).all Card.isPendulum &&
    (pickIdxs us p.extraUp).all Card.isPendulum

/-- 金满之壶能选的灵摆怪兽：自己墓地的和额外卡组里表侧表示的 -/
def Player.refillCount (p : Player) : Nat := p.grave.countP Card.isPendulum + p.extraUp.countP Card.isPendulum

/-- 金满之壶的结算：选的卡回到卡组（放在最下面，不再算作正规召唤过：`Card.reset`），之后抽 2 张；
这回合记下已经结算过 -/
def Player.refill (p : Player) (gs us : List Nat) : Player :=
  ({ p with grave := dropIdxs gs p.grave, extraUp := dropIdxs us p.extraUp,
            deck := p.deck ++ (pickIdxs gs p.grave).map Card.reset ++ (pickIdxs us p.extraUp).map Card.reset,
            refilled := true } : Player).draw 2

/-! ## 效果处理 -/

/-- 墓地的第 `i` 张卡在第 `gs` 这几张同时离开墓地之后是第几张；离开的就是它的话是 `none` -/
def shiftIdx (gs : List Nat) (i : Nat) : Option Nat :=
  if gs.contains i then none else some (i - ((List.range i).filter gs.contains).length)

/-- 发动时 `side` 一方墓地的第 `i` 张卡，经过 `log` 里记下的离开墓地（`State.graveOut`）之后是第几张；
它自己离开了墓地的话是 `none` -/
def graveIdx (side : Side) : List (Side × List Nat) → Nat → Option Nat
  | [], i => some i
  | (s, gs) :: log, i => if s == side then (shiftIdx gs i).bind (graveIdx side log) else graveIdx side log i

/-- 记下 `side` 一方墓地的第 `gs` 这几张卡同时离开了墓地（`State.graveOut`） -/
def State.noteGrave (s : State) (side : Side) (gs : List Nat) : State :=
  { s with graveOut := s.graveOut ++ [(side, gs)] }

/-- 连锁上以 `side` 一方墓地的这几张卡（发动时的位置和卡本身）为对象的，现在还在墓地里的是第几张：先结算的环让墓地的卡
离开了的话位置变了（`graveIdx`），已经离开了的不算 -/
def State.stillIn (s : State) (side : Side) (xs : List (Nat × Card)) : List Nat :=
  xs.filterMap fun (i, c) => (graveIdx side s.graveOut i).filter fun j => (s.player side).grave[j]? == some c

/-- `side` 一方墓地的这几张卡（发动时的位置和卡本身），还在墓地里的一起除外、加入手卡或者回到卡组（`GraveTo`） -/
def State.exile (s : State) (side : Side) (xs : List (Nat × Card)) (to : GraveTo := .banish) : State :=
  let gs := s.stillIn side xs
  (s.modifyPlayer side (·.liftGrave to gs)).noteGrave side gs

/-- 处理双方墓地的这几张对象（`Effect.graves`）：`xs` 是回合玩家的，`ys` 是对手的；合计最多 `Graves.most` 张
（发动时选的本来就不会更多，见 `State.refFor`）。`Graves.all` 的（张数一定正好）有一张不在了的话什么都不做 -/
def State.sendGraves (s : State) (g : Graves) (xs ys : List (Nat × Card)) : State :=
  if g.all && (s.stillIn .mine xs).length + (s.stillIn .opp ys).length != g.most then s
  else (s.exile .mine (xs.take g.most) g.to).exile .opp (ys.take (g.most - xs.length)) g.to

/-- 从墓地一起特殊召唤的怪兽（`GroupCall`）：编号从 `id` 开始依次加 1；`foreign` 为真时是对方墓地的 -/
def groupMonsters (r : GroupCall) (foreign : Bool) : Nat → List Card → List Monster
  | _, [] => []
  | id, c :: rest =>
    match c.kind with
    | .monster spec =>
      Monster.negateIf r.neg (Monster.doze
        { id, name := c.name, spec, series := c.series, summoned := true, foreign, limit := r.lim,
          pos := if r.dfn then .defense else .attack, sp := some .grave }) :: groupMonsters r foreign (id + 1) rest
    | _ => groupMonsters r foreign id rest

/-- 墓地的卡 `c` 能作为 `Graves.call` 的一只特殊召唤吗：能从墓地特殊召唤（`Card.canRevive`、`State.maySpecial`）；连接怪兽要选
放在哪一格，这种效果不能选 -/
def State.canRecall (s : State) (who : Side) (c : Card) : Bool :=
  c.canRevive && !c.isLink && s.maySpecial who c .effect

/-- `who` 把 `side` 一方墓地的第 `is` 这几只怪兽一起特殊召唤到自己场上（主要怪兽区，按编号的顺序） -/
def State.recallFrom (s : State) (who side : Side) (r : GroupCall) (is : List Nat) : State :=
  let ms := groupMonsters r (side != who) s.nextId (pickIdxs is (s.player side).grave)
  (({ (s.modifyPlayer side fun p => { p with grave := dropIdxs is p.grave }).modifyPlayer who fun p =>
        { p with monsters := p.monsters ++ ms, specials := p.specials ++ ms.map fun m => ⟨m.toCard, .effect⟩ }
      with nextId := s.nextId + ms.length } : State).noteGrave side is).addPending (ms.flatMap (·.spFires who))

/-- `side` 一方墓地的这几张对象（发动时的位置和卡本身）里，还在墓地里、现在能特殊召唤的（`State.canRecall`） -/
def State.recallable (s : State) (who side : Side) (xs : List (Nat × Card)) : List Nat :=
  (s.stillIn side xs).filter fun i => ((s.player side).grave[i]?).any (s.canRecall who)

/-- 主要怪兽区还放得下几只（不超过 `g` 选的张数） -/
def State.recallRoom (s : State) (who : Side) (g : Graves) : Nat :=
  min (maxMonsters - mainCount (s.player who).monsters) g.most

/-- **作为对象的墓地的几只怪兽一起特殊召唤**（`Graves.call`）：还在墓地里、能特殊召唤的，放得下几只就特殊召唤几只
（简化：放不下全部的话按墓地的顺序，回合玩家的墓地先；ygopro 里由发动的一方选）；`GroupCall.tight` 的话放不下全部就什么都不做，
`Graves.all` 的话有一只不在了就什么都不做 -/
def State.callGraves (s : State) (who : Side) (g : Graves) (r : GroupCall) (xs ys : List (Nat × Card)) : State :=
  let a := s.recallable who .mine xs
  let b := s.recallable who .opp ys
  let n := s.recallRoom who g
  if (r.tight && decide (n < a.length + b.length)) || (g.all && a.length + b.length != g.most) then s
  else (s.recallFrom who .mine r (a.take n)).recallFrom who .opp r (b.take (n - a.length))

/-- 盖放的回合也能发动的卡：速攻魔法以外的魔法卡 -/
def CardKind.slow : CardKind → Bool
  | .spell t .. => t != .quick
  | _ => false

/-- 用效果盖放的卡 `c`（编号 `id`）：陷阱卡、速攻魔法卡这回合不能发动（`SetHow.ready` 的话可以），`SetHow.lock` 的话都不能；
`SetHow.ban` 的话离场时除外（`Card.outcast`） -/
def SetHow.put (z : SetHow) (id : Nat) (c : Card) : SetCard :=
  { id, card := { c.reset with outcast := z.ban }, jammed := z.lock || (!z.ready && !c.kind.slow) }

/-- `who` 把卡 `c`（已经离开原来的地方了）在自己场上盖放（`SetHow.put`）。场地魔法：自己原来的场地魔法送去墓地。
简化：不看魔法与陷阱区还有没有空格 -/
def State.layOne (s : State) (who : Side) (z : SetHow) (c : Card) : State :=
  let t := if c.kind.isField then s.dropSpellTraps who (·.card.kind.isField) false false else s
  { t.modifyPlayer who (fun p => { p with spellTraps := p.spellTraps ++ [z.put t.nextId c] })
    with nextId := t.nextId + 1 }

/-- **作为对象的（或者发动效果的）自己墓地的魔法·陷阱卡在自己场上盖放**（`Graves.lay`）：还在墓地里的，按墓地的顺序。
转生炎兽 猎鹰、暗跃的德鲁伊·智者 -/
def State.layGraves (s : State) (who : Side) (g : Graves) (z : SetHow) (xs ys : List (Nat × Card)) : State :=
  let is := (s.stillIn who (match who with | .mine => xs | .opp => ys)).filter fun i =>
    ((s.player who).grave[i]?).any (!·.isMonster)
  ((pickIdxs is (s.player who).grave).take g.most).foldl (fun t c => t.layOne who z c)
    ((s.modifyPlayer who fun p => { p with grave := dropIdxs is p.grave }).noteGrave who is)

/-- 处理 `Effect.graves`：一起特殊召唤（`Graves.call`），盖放（`Graves.lay`），或者除外、加入手卡、回到卡组 -/
def State.workGraves (s : State) (who : Side) (g : Graves) (xs ys : List (Nat × Card)) : State :=
  match g.call, g.lay with
  | some r, _ => s.callGraves who g r xs ys
  | none, some z => s.layGraves who g z xs ys
  | none, none => s.sendGraves g xs ys

/-! ### 融合召唤的素材离开 -/

/-- 不在场上的素材 `cs` 到 `to` 去：送去墓地，除外，或者回到卡组（`Player.sink`） -/
def Player.deliver (p : Player) (to : MatTo) (cs : List Card) : Player :=
  match to with
  | .grave => p.bury cs
  | .banish => { p with banished := p.banished ++ cs }
  | .deck => p.sink cs

/-- 召唤的怪兽是 `x` 的第 `i` 张卡：从 `y` 离开的卡里有它的话是 `[i]` -/
def MatSrc.at (x y : MatSrc) (i : Nat) : List Nat := if x == y then [i] else []

/-- 融合召唤的一方 `p` 自己的素材（手卡的第 `hs` 张，场上的第 `fs` 只，别的地方的 `xs`，见 `matSrc`）和额外卡组的第 `i` 张卡离开
原来的地方（仪式召唤的话是 `x` 的第 `i` 张卡）；场上的怪兽以外的按 `Melt.toOf` 送去（场上的见 `State.meltField`） -/
def Player.melt (p : Player) (m : Melt) (i : Nat) (hs fs xs : List Nat) (x : MatSrc := .extra) : Player :=
  let q : Player :=
    { p with hand := dropIdxs (x.at .hand i ++ hs) p.hand, monsters := dropIdxs fs p.monsters,
             grave := dropIdxs (x.at .grave i ++ srcIdxs 1 xs) p.grave,
             banished := dropIdxs (x.at .banished i ++ srcIdxs 3 xs) p.banished,
             deck := dropIdxs (x.at .deck i ++ srcIdxs 4 xs) p.deck,
             extra := dropIdxs (x.at .extra i ++ srcIdxs 5 xs) p.extra }
  ((((q.deliver (m.toOf .hand) (pickIdxs hs p.hand)).deliver (m.toOf .grave) (pickIdxs (srcIdxs 1 xs) p.grave)).deliver
    (m.toOf .banished) (pickIdxs (srcIdxs 3 xs) p.banished)).deliver
    (m.toOf .deck) (pickIdxs (srcIdxs 4 xs) p.deck)).deliver (m.toOf .extra) (pickIdxs (srcIdxs 5 xs) p.extra)

/-- 对方 `p` 场上、墓地的素材（`xs`，见 `matSrc`）离开原来的地方；墓地的按 `Melt.toOf` 送去 -/
def Player.melted (p : Player) (m : Melt) (xs : List Nat) : Player :=
  ({ p with monsters := dropIdxs (srcIdxs 0 xs) p.monsters, grave := dropIdxs (srcIdxs 2 xs) p.grave } : Player).deliver
    (m.toOf .foeGrave) (pickIdxs (srcIdxs 2 xs) p.grave)

/-- `side` 一方场上的第 `ts` 只怪兽作为融合素材按 `to` 离场：送去墓地（「从场上送去墓地时」的效果诱发）、除外（`State.toGrave`）
或者回到持有者的卡组（`State.toHand`）；`f` 把它们从怪兽区拿走，也管这一方别的地方的素材（`Player.melt`、`Player.melted`）。
连着它们的卡送去墓地，活死人的呼声这些留在场上（`State.releaseWith`；`off` 见那里）。`why` 是离场的原因（仪式召唤：解放）。
场上的素材比墓地、除外状态的先回到卡组，按场上的先后（ygopro 的 `card::card_operation_sort`，方便差分测试） -/
def State.meltField (s : State) (side : Side) (f : Player → Player) (ts : List Nat) (to : MatTo)
    (off : SetCard → Bool) (why : Gone := .material) : State :=
  let ms := pickIdxs ts (s.player side).monsters
  let t := s.releaseWith (ms.map Monster.id) true off
  let u := match to with
    | .grave => (t.modifyPlayer side f).toGrave side ms false false why
    | .banish => (t.modifyPlayer side f).toGrave side ms true false why
    | .deck => (t.toHand side ms.reverse .deck).modifyPlayer side f
  u.detach (SetCard.attachedTo (ms.map Monster.id))

/-- **`who` 的融合召唤的素材离开**（`State.fusionOk`）：手卡、场上、别的地方的素材按 `Melt.toOf` 送去墓地、除外或者
回到卡组，融合召唤的那张卡离开额外卡组。之后才召唤，所以素材的「……时，可以……」的效果错过时点。
仪式召唤也用它（`State.ritualOk`）：`x` 是仪式怪兽所在的地方，场上的素材是解放（`why`） -/
def State.melt (s : State) (who : Side) (m : Melt) (i : Nat) (hs fs xs : List Nat) (x : MatSrc := .extra)
    (why : Gone := .material) : State :=
  ((s.meltField who (·.melt m i hs fs xs x) fs (m.toOf .field) s.auraOff why).meltField who.other (·.melted m xs)
    (srcIdxs 0 xs) (m.toOf .foe) s.auraOff why).missTiming

/-- 仪式召唤时支付的基本分（`Rite.toll`）：仪式怪兽（`spec`）的等级 × 那么多 -/
def State.riteToll (s : State) (who : Side) (m : Rite) (spec : MonsterSpec) : State :=
  match m.toll with
  | some n => s.modifyPlayer who fun p => { p with lp := p.lp - n * spec.level }
  | none => s

/-- 怪兽 `m` 成为超量素材的话，新的怪兽从它得到的超量素材：它自己的超量素材，然后是它自己（ygopro 先重叠它的素材） -/
def Monster.layers (m : Monster) : List (Card × Bool) := m.xyzMats ++ [(m.toCard.settled, m.foreign)]

/-- 从额外卡组召唤的怪兽的超量素材：超量召唤的是素材的（`Monster.layers`），别的没有 -/
def ExtraKind.layers (k : ExtraKind) (ms : List Monster) : List (Card × Bool) :=
  match k with
  | .xyz .. => ms.flatMap Monster.layers
  | _ => []

/-- **升阶**（`Call.rank`，`State.callOk`）：`who` 把额外卡组的第 `i` 张卡 `c`（`spec`）重叠在自己场上的 `x` 上面，
当作超量召唤特殊召唤到 `z`（`d`：守备表示）。`x` 和它的超量素材成为超量素材（`Monster.layers`），不送去墓地；
连着 `x` 的卡（装备卡……）送去墓地，活死人的呼声这些留在场上（`State.releaseWith`），和超量召唤一样（`State.extraSummon`） -/
def State.riseOver (s : State) (who : Side) (x : Monster) (i : Nat) (c : Card) (spec : MonsterSpec) (d : Bool)
    (z : Zone) : State :=
  let m : Monster := { id := s.nextId, name := c.name, spec, series := c.series, summoned := true, zone := z,
                       pos := if d then .defense else .attack, sp := some .extra, xyzMats := x.layers }
  let t := ((s.modifyPlayer who fun p =>
      { p with extra := p.extra.eraseIdx i, monsters := p.monsters.filter (·.id != x.id) }).releaseWith [x.id] true
        s.auraOff).detach (SetCard.attachedTo [x.id])
  ({ t.modifyPlayer who fun p =>
      { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .xyz⟩] }
    with nextId := s.nextId + 1 } : State).addPending (m.fires who (.specialSummon .xyz))

/-- 记下 `side` 一方除外状态的第 `gs` 这几张卡同时离开了（`State.banOut`） -/
def State.noteBan (s : State) (side : Side) (gs : List Nat) : State :=
  { s with banOut := s.banOut ++ [(side, gs)] }

/-- `who` 一方能把 `n` 只衍生物 `t` 特殊召唤到自己场上（`opp` 为真时对方场上）吗：那一方的主要怪兽区放得下，
这回合能特殊召唤这种衍生物。`Effect.tokens` 发动时和结算时都看 -/
def State.tokensOk (s : State) (who : Side) (t : TokenSpec) (n : Nat) (opp : Bool) : Bool :=
  decide (mainCount (s.player (if opp then who.other else who)).monsters + n ≤ maxMonsters) &&
    s.maySpecial who t.card .effect

/-- `who` 的效果现在特殊召唤的衍生物 `t` 的数值：墓地的条件（`TokenSpec.rise`）成立的话攻击力·守备力是写着的那个 -/
def TokenSpec.now (t : TokenSpec) (s : State) (who : Side) : TokenSpec :=
  match t.rise with
  | some (k, n) => if k.holds s who then { t with atk := n, dfn := n } else t
  | none => t

/-- `who` 一方把 `n` 只衍生物 `t` 特殊召唤到 `side` 一方的场上：编号接着 `nextId`，特殊召唤记在 `who` 一方 -/
def State.addTokens (s : State) (who side : Side) (t : TokenSpec) (n : Nat) : State :=
  { (s.modifyPlayer side fun p =>
        { p with monsters := p.monsters ++ (List.range n).map fun k => t.monster (s.nextId + k) (side != who) }).modifyPlayer
      who fun p => { p with specials := p.specials ++ List.replicate n ⟨t.card, .effect⟩ }
    with nextId := s.nextId + n }

/-- `who` 得到对方场上的怪兽 `m` 的控制权，放在自己的 `z`：从对方的怪兽区拿走（编号相同的），放到自己的怪兽区最后
（编号不变，装备在它身上的卡还连着它） -/
def State.takeMonster (s : State) (who : Side) (m : Monster) (z : Zone) : State :=
  (s.modifyPlayer who.other fun p => { p with monsters := p.monsters.filter (·.id != m.id) }).modifyPlayer who
    fun p => { p with monsters := p.monsters ++ [m.taken z] }

/-- `to` 得到对方的怪兽 `m` 的控制权的话，`z` 放得下吗（`placeOk`） -/
def State.roomFor (s : State) (to : Side) (m : Monster) (z : Zone) : Bool :=
  placeOk to (s.player to).monsters (s.player to.other).monsters m.spec.isLink false z

/-- 发动时选的位置 `z` 可以吗：放得下；灵使、外界异物（`TakeHow.hold`、`TakeHow.direct`）、剑斗调教（`Take.full`）
没有放得下的位置也能选那只怪兽（写第一个位置），结算时还放不下的话它被规则破坏 -/
def State.takeRoom (s : State) (to : Side) (m : Monster) (h : Take) (z : Zone) : Bool :=
  s.roomFor to m z ||
    ((h.how == .hold || h.how == .direct || h.full) && !m.takeZones.any (s.roomFor to m) && m.takeZones.head? == some z)

/-- `side` 一方的怪兽 `m` 满足 `Take.only` 吗 -/
def State.takeIf (s : State) (side : Side) (m : Monster) : TakeIf → Bool
  | .any => true
  | .summonable => m.spec.summonable
  | .noAtk => m.faceUp && s.atkOf side m == 0
  | .noDfn => m.faceUp && !m.spec.isLink && s.defOf side m == 0
  | .faceDown => m.pos == .faceDown

/-- 离场的怪兽的记录还是 `s` 的样子：场上的「怪兽被破坏时」的效果不看这次离场 -/
def State.unseen (t s : State) : State := { t with losses := s.losses }

/-- 编号 `id` 的怪兽的控制权从 `to` 的对方变成 `to`（ygopro 的 `field::get_control`）：不在对方场上、控制权不能变更
（`Monster.steady`）的话什么也不做；放在 `z`（没有写、或者那里放不下了的话是第一个放得下的位置），
哪里都放不下的话被规则破坏（`Monster.byRule`，ygopro 的 `REASON_RULE`；`wait` 为真时先留在原来的地方，见 `State.regrip`；
简化：场上的卡的「怪兽被破坏时」的效果不看，`State.unseen`） -/
def State.handOver (s : State) (to : Side) (id : Nat) (z : Option Zone) (wait : Bool := false) : State :=
  match (s.player to.other).monster? id with
  | some m =>
    if m.steady then s else
    match (z.toList ++ m.takeZones).find? (s.roomFor to m) with
    | some z => s.takeMonster to m z
    | none =>
      if wait then s
      else ((s.updateMonster to.other id fun m => { m with byRule := true }).removeMonsters to.other
        (·.id == id)).unseen s
  | none => s

/-- 编号在 `ids` 里的怪兽依次交给 `to`（`State.handOver`），交过去的那只再按 `f` 改变 -/
def State.handAll (s : State) (to : Side) (f : Monster → Monster) (ids : List Nat) (wait : Bool := false) : State :=
  ids.foldl (fun t id => (t.handOver to id none wait).updateMonster to id f) s

/-- 编号 `n` 的卡表侧表示在场上吗 -/
def State.isUp (s : State) (n : Nat) : Bool :=
  [Side.mine, .opp].any fun w => ((s.player w).monsters.any fun m => m.id == n && m.faceUp) ||
    (s.player w).spellTraps.any fun c => c.id == n && c.faceUp

/-- `side` 一方的怪兽 `m` 的控制权靠的卡（`Monster.grips`）里，已经不在场上、或者不是表侧表示的作废；
剩下的没有靠卡的、控制者也对的话清空 -/
def State.loosen (s : State) (side : Side) (m : Monster) : Monster :=
  let m := { m with grips := m.grips.filter fun g => g.2.all s.isUp }
  if m.heldBy side then m.tidy else m

/-- **控制权恢复**：灵使、强夺离场（变成里侧表示）的话，靠它们控制的怪兽回到剩下的第一条说的控制者那边。连锁的每一环
结算之后、每个动作之后各看一次（`State.resolveLink`、`State.adjust`；ygopro 的 `field::adjust_all` 里的
`card::refresh_control_status`）。先是回合玩家得到的，再是对方得到的。
还在组成连锁的时候（`wait`：灵使作为代价被解放……），原来的控制者放不下的怪兽等到连锁开始结算时才被规则破坏
（简化：ygopro 里立刻破坏） -/
def State.regrip (s : State) (wait : Bool := false) : State :=
  if (s.me.monsters ++ s.opp.monsters).all (·.grips.isEmpty) then s else
  let t := (s.updateMonsters .mine (fun _ => true) (s.loosen .mine)).updateMonsters .opp (fun _ => true)
    (s.loosen .opp)
  let back := fun (t : State) (to : Side) =>
    t.handAll to Monster.tidy (((t.player to.other).monsters.filter (·.heldBy to)).map Monster.id) wait
  back (back t .mine) .opp

/-! ## 交换控制权 -/

/-- 怪兽 `m` 变成 `to` 控制、同时 `to` 的怪兽 `n` 离开的话，`m` 在 `to` 那边的 `z` 放得下吗（ygopro 的
`Duel.GetMZoneCount(p, n)`） -/
def State.swapRoom (s : State) (to : Side) (m n : Monster) (z : Zone) : Bool :=
  placeOk to ((s.player to).monsters.filter (·.id != n.id)) ((s.player to.other).monsters.filter (·.id != m.id))
    m.spec.isLink false z

/-- 回合玩家的怪兽 `m` 和对手的怪兽 `n` 交换控制权：`m` 放在对手的 `z`，`n` 放在回合玩家的 `w`
（那里放不下的话是第一个放得下的位置）。有一只的控制权不能变更（`Monster.steady`）、不受来源是 `x` 的效果影响，
或者有一边放不下的话，整个不处理（ygopro 的 `field::swap_control`）。以前靠卡的控制权不算了，`stuck` 为真时这回合不能
改变表示形式（`Monster.swapped`）；和 `State.takeMonster` 一样，别的都不变 -/
def State.swapMonsters (s : State) (m : Monster) (z : Zone) (n : Monster) (w : Zone) (stuck : Bool)
    (x : Option Source) : State :=
  if m.steady || n.steady || s.immune x .mine m || s.immune x .opp n then s else
  match (z :: m.takeZones).find? (s.swapRoom .opp m n), (w :: n.takeZones).find? (s.swapRoom .mine n m) with
  | some z, some w =>
    (((s.takeMonster .mine n w).takeMonster .opp m z).updateMonster .mine n.id (Monster.swapped stuck)).updateMonster
      .opp m.id (Monster.swapped stuck)
  | _, _ => s

/-- **交换控制权**（`Effect.swap`、`Effect.swapSelf`）：编号 `a`、`b` 的怪兽都在怪兽区、控制者不同的话交换
（`a` 要放的位置是 `z`，`b` 的是 `w`；连锁上已经交换过一次的话，这次是换回来），`up` 为真时都要表侧表示 -/
def State.swapPair (s : State) (a : Nat) (z : Zone) (b : Nat) (w : Zone) (up stuck : Bool)
    (x : Option Source) : State :=
  match s.me.monster? a, s.opp.monster? b with
  | some m, some n => if up && !(m.faceUp && n.faceUp) then s else s.swapMonsters m z n w stuck x
  | _, _ =>
    match s.me.monster? b, s.opp.monster? a with
    | some m, some n => if up && !(m.faceUp && n.faceUp) then s else s.swapMonsters m w n z stuck x
    | _, _ => s

/-- 双方场上的怪兽全部交换控制权的条件（`Effect.swapAll`）：双方怪兽的数量相同、至少 1 只，全部能变更控制权
（ygopro 的 `Card.IsAbleToChangeControler`），全部放得进主要怪兽区 -/
def State.swapAllOk (s : State) : Bool :=
  !s.me.monsters.isEmpty && s.me.monsters.length == s.opp.monsters.length &&
    decide (s.me.monsters.length ≤ maxMonsters) && (s.me.monsters ++ s.opp.monsters).all (!·.steady)

/-- 一方的全部怪兽 `ms` 到了对方那边（对方的怪兽都离开了）：第 `i` 只连接怪兽放在主要怪兽区的第 `i` 格
（简化：ygopro 里由发动的一方选），别的怪兽不记格子 -/
def crossed (ms : List Monster) : List Monster :=
  ms.zipIdx.map fun (m, i) => (m.taken (if m.spec.isLink then .col i else .main)).swapped false

/-- **全部交换**（对调英雄，`Effect.swapAll`）：条件（`State.swapAllOk`）还成立、没有不受来源是 `x` 的效果影响的怪兽的话，
双方的全部怪兽交换控制权；否则什么都不做 -/
def State.swapAll (s : State) (x : Option Source) : State :=
  if s.swapAllOk && !s.me.monsters.any (s.immune x .mine) && !s.opp.monsters.any (s.immune x .opp) then
    { s with me := { s.me with monsters := crossed s.opp.monsters },
             opp := { s.opp with monsters := crossed s.me.monsters } }
  else s

/-- **回到持有者**（所有者的刻印，`Effect.returnAll`）：控制者不是持有者的怪兽（`Monster.foreign`）的控制权回到持有者，
先是回合玩家得到的，再是对手得到的（和 `State.regrip` 一样，放不下的被规则破坏）；不受来源是 `x` 的效果影响的除外。
灵使、强夺还在场上的话，靠它们控制的怪兽回到持有者之后又被拿过来（`Monster.homeward`、`State.regrip`）：
ygopro 的 `EFFECT_REMOVE_BRAINWASHING` 只清掉没有条件的 `EFFECT_SET_CONTROL`，这张卡结算完之后就没有了 -/
def State.returnAll (s : State) (x : Option Source) : State :=
  let hit := fun (side : Side) (m : Monster) => !s.immune x side m
  let back := fun (side : Side) =>
    ((s.player side).monsters.filter fun m => m.foreign && !m.steady && hit side m).map Monster.id
  let t := (s.updateMonsters .mine (hit .mine) (Monster.homeward .mine)).updateMonsters .opp (hit .opp)
    (Monster.homeward .opp)
  (t.handAll .mine id (back .opp)).handAll .opp id (back .mine)

/-- 召唤无效、回到卡组（`State.negateSummon`）：回合玩家场上满足 `hit` 的怪兽（最多 7 只；衍生物消失）回到卡组
（`Player.sink`），超量素材送去持有者的墓地，连着它们的卡也送去墓地 -/
def State.sinkSummoned (s : State) (hit : Monster → Bool) : State :=
  let ms := s.me.monsters.filter hit
  if 7 < ms.length then s else
  let cs := (ms.filter (!·.token)).map Monster.toCard
  let mats := ms.flatMap Monster.xyzMats
  ((s.modifyPlayer .mine fun p =>
      (({ p with monsters := p.monsters.filter (!hit ·) } : Player).sink cs).bury
        ((mats.filter fun x => !x.2).map Prod.fst)).modifyPlayer .opp
    fun p => p.bury ((mats.filter fun x => x.2).map Prod.fst)).detach (SetCard.attachedTo (ms.map Monster.id))

/-- 召唤无效（`Effect.negateSummon`，`who` 是发动的一方）：召唤之际的编号在 `ids` 里、满足 `f` 的回合玩家的怪兽离场，
连着它们的卡也送去墓地。`fate` 是破坏（送去墓地）、除外，或者回到手卡（只有 1 只：反冲只能无效通常召唤、反转召唤；
`State.bounceMonster`，额外卡组的怪兽回到额外卡组）、回到卡组（最多 7 只，`Effect.growth`：场上也只放得下这么多）。
通常召唤、特殊召唤被无效的怪兽还没有召唤成功，不算从场上离开（ygopro 的 `STATUS_SUMMON_DISABLED`）：
「从场上送去墓地时」的效果不诱发，灵摆怪兽也送去墓地（不加入额外卡组），不算正规召唤过（`Card.reset`），
超量素材送去持有者的墓地。被破坏的话（不是除外），不看位置的「这张卡被破坏送去墓地时」的效果诱发（`TrigEvent.negated`）。
反转召唤被无效的怪兽（`flip` 为真）本来就在场上，和别的效果破坏、除外一样（`State.removeMonsters`） -/
def State.negateSummon (s : State) (who : Side) (ids : List Nat) (flip : Bool) (f : MonsterFilter) (fate : Fate) :
    State :=
  let hit := fun m : Monster => ids.contains m.id && f.matches who .mine m
  match fate with
  | .hand =>
    match s.me.monsters.find? hit with
    | some m => s.bounceMonster .mine m
    | none => s
  | .deck =>
    if flip then
      match s.me.monsters.find? hit with
      | some m => s.bounceMonster .mine m .deck
      | none => s
    else s.sinkSummoned hit
  | _ =>
    if flip then s.removeMonsters .mine hit (fate == .banish) else
    let ms := s.me.monsters.filter hit
    let cs := (ms.filter (!·.token)).map fun m => m.toCard.reset
    let mats := ms.flatMap Monster.xyzMats
    (((s.modifyPlayer .mine fun p =>
        let p := { p with monsters := p.monsters.filter (!hit ·) }
        (if fate == .banish then { p with banished := p.banished ++ cs } else p.bury cs).bury
          ((mats.filter fun x => !x.2).map Prod.fst)).modifyPlayer .opp
      fun p => p.bury ((mats.filter fun x => x.2).map Prod.fst)).detach
        (SetCard.attachedTo (ms.map Monster.id))).addPending
      (if fate == .banish then [] else ms.flatMap fun m => m.fires .mine .negated)

/-- `who` 发动的 `Effect.destroyTop t` 的候选：`side` 一方的怪兽 `m` 在 `t` 说的一方场上、表侧表示
（`atkPos` 为真时攻击表示），比较守备力的话不是连接怪兽 -/
def Top.ok (t : Top) (who side : Side) (m : Monster) : Bool :=
  (if side == who then t.mine else t.opp) && m.faceUp && (!t.atkPos || m.pos == .attack) &&
    (!t.dfn || !m.spec.isLink)

/-- `Effect.destroyTop t` 比较的数值：`side` 一方的怪兽 `m` 现在的攻击力（`t.dfn` 为真时守备力） -/
def State.topStat (s : State) (t : Top) (side : Side) (m : Monster) : Nat :=
  if t.dfn then s.defOf side m else s.atkOf side m

/-- `side` 一方的怪兽 `m` 是 `who` 的 `Effect.destroyTop t` 要破坏的「最高（最低）的」怪兽之一吗：
它是候选，而且双方场上没有比它更高（`t.low` 为真时：更低）的候选（ygopro 的 `GetMaxGroup`、`GetMinGroup`） -/
def State.isTop (s : State) (who : Side) (t : Top) (side : Side) (m : Monster) : Bool :=
  t.ok who side m && [Side.mine, .opp].all fun w => (s.player w).monsters.all fun x =>
    !t.ok who w x || if t.low then decide (s.topStat t side m ≤ s.topStat t w x)
      else decide (s.topStat t w x ≤ s.topStat t side m)

/-- 「最高（最低）的」怪兽有几只（2 只以上的话结算时要选） -/
def State.topCount (s : State) (who : Side) (t : Top) : Nat :=
  (s.player .mine).monsters.countP (s.isTop who t .mine) + (s.player .opp).monsters.countP (s.isTop who t .opp)

/-- 双方基本分的差 -/
def lpGap (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- `LPFx` 结算之后发动的一方的基本分（`a` 是发动的一方的基本分，`b` 是对方的，结算时的）：
身份转换（`a > b` 的话交换）、生命转换、伤停补时（`b ≥ min` 的话变成 `b - n`；已经是的话不变） -/
def LPFx.mine (k : LPFx) (a b : Nat) : Nat :=
  match k with
  | .swap => if b < a then b else a
  | .both n => n
  | .gain n => a + n
  | .trail n m => if m ≤ b then b - n else a
  | _ => a

/-- `LPFx` 结算之后对方的基本分：身份转换、生命转换、英豪礼物（变成 `n`；已经是 `n` 的话不变） -/
def LPFx.opp (k : LPFx) (a b : Nat) : Nat :=
  match k with
  | .swap => if b < a then a else b
  | .both n => n
  | .gain n => b + n
  | .reset n _ => n
  | _ => b

/-- `LPFx` 结算时发动的一方抽的张数：英豪礼物（对方的基本分已经是 `n` 的话不抽，ygopro：
`if Duel.GetLP(1-tp)==8000 then return end`）、对活路的希望（每相差 `per` 抽 1 张，`math.floor(s/2000)`） -/
def LPFx.draws (k : LPFx) (a b : Nat) : Nat :=
  match k with
  | .reset n d => if b = n then 0 else d
  | .drawGap per => lpGap a b / per
  | _ => 0

/-- `LPFx` 能发动吗（`deck` 是发动的一方的卡组的张数）：身份转换要 `a > b`（ygopro 的 `target` 的 `chk==0`），
英豪礼物、对活路的希望的卡组要有抽的张数（`Duel.IsPlayerCanDraw`），伤停补时要 `b ≥ min`、`a` 还不是 `b - n`
（`condition`） -/
def LPFx.ok (k : LPFx) (a b deck : Nat) : Bool :=
  match k with
  | .swap => b < a
  | .both _ | .gain _ => true
  | .reset _ d => d ≤ deck
  | .trail n m => m ≤ b && a != b - n
  | .drawGap per => lpGap a b / per ≤ deck

/-- 全部破坏（`Effect.destroyMonsters`）破坏 `side` 一方的怪兽 `m` 吗：满足 `f`，「这张卡以外的」（`f.others`）的话
不是这一环记着的怪兽（`r`，`TrigEffect.selfRef`） -/
def MonsterFilter.hits (f : MonsterFilter) (who side : Side) (r : Option Ref) (m : Monster) : Bool :=
  f.matches who side m && !(f.others && r == some (.monster m.id))

/-- 编号是 `id` 的怪兽变成里侧守备表示（`Monster.hide`），装备它的卡送去墓地 -/
def State.hideOne (s : State) (stuck : Bool) (id : Nat) : State :=
  let s := (s.updateFirst .mine id (Monster.hide · stuck)).updateFirst .opp id (Monster.hide · stuck)
  let eq := fun (c : SetCard) => c.card.kind.isEquip && c.attachedTo [id]
  (s.removeSpellTraps .mine eq).removeSpellTraps .opp eq

/-- `side` 一方编号在 `ids` 里的怪兽（怪兽区最多 7 只）一起变成里侧守备表示，装备它们的卡送去墓地 -/
def State.hideAll (s : State) (side : Side) (stuck : Bool) (ids : List Nat) : State :=
  let s := (ids.take 7).foldl (fun t id => t.updateFirst side id (Monster.hide · stuck)) s
  let eq := fun (c : SetCard) => c.card.kind.isEquip && c.attachedTo ids
  (s.removeSpellTraps .mine eq).removeSpellTraps .opp eq

/-- `side` 一方的哪些怪兽在 `who` 发动的 `Effect.toFaceDown h` 的范围里（编号）：能变成里侧表示，满足 `h.f`（「这张卡以外的」
不算这一环记着的 `r`），受来源 `x` 的效果影响 -/
def State.hideIds (s : State) (who side : Side) (h : Hide) (r : Option Ref) (x : Option Source) : List Nat :=
  ((s.player side).monsters.filter (s.reach x side fun m => m.canHide && h.f.hits who side r m)).map (·.id)

/-- `who` 发动的 `Effect.toFaceDown h`（`r` 是这一环记着的）结算 -/
def State.hideBy (s : State) (who : Side) (h : Hide) (r : Option Ref) (x : Option Source) : State :=
  match h.who, r with
  | .one, some (.monster id) | .foe, some (.monster id) | .attacker, some (.monster id) => s.hideOne h.stuck id
  | .fresh, some (.cards ids) =>
    s.hideAll who.other h.stuck ((s.hideIds who who.other h none x).filter ids.contains)
  | .all mine opp, r =>
    let t := if mine then s.hideAll who h.stuck (s.hideIds who who h r x) else s
    if opp then t.hideAll who.other h.stuck (s.hideIds who who.other h r x) else t
  | _, _ => s

/-- `who` 一方的 `Effect.destroyMonsters mine opp f _ grave` 破坏的怪兽数（结算之前数）：自己场上（`mine`）和
对方场上（`opp`）满足 `f` 的怪兽；`grave` 为真时只数会送去墓地的（衍生物消失，灵摆怪兽加入额外卡组，`Player.put`）；不会被这个效果（来源是 `x`）破坏的
不数（`State.breaks`） -/
def State.destroyCount (s : State) (who : Side) (mine opp : Bool) (f : MonsterFilter) (grave : Bool)
    (x : Option Source := none) : Nat :=
  let hit := fun (side : Side) => (s.player side).monsters.countP (s.breaks x side fun m =>
    f.matches who side m && (!grave || (!m.token && !m.toCard.isPendulum)))
  (if mine then hit who else 0) + (if opp then hit who.other else 0)

/-! ## 任意数量特殊召唤 -/

/-- 任意数量特殊召唤（`Effect.swarm`）从哪里选：卡组，或者手卡 -/
def Swarm.src (w : Swarm) (p : Player) : List Card := if w.fromHand then p.hand else p.deck

/-- 这种表示形式可以吗（`d`：守备表示）：里侧守备表示的话是守备表示，其他和 `Position.allows` 一样 -/
def Swarm.allows (w : Swarm) (d : Bool) : Bool :=
  match w.pos with
  | some .attack => !d
  | some .defense | some .faceDown => d
  | none => true

/-- 特殊召唤的怪兽的表示形式（`d`：守备表示） -/
def Swarm.posOf (w : Swarm) (d : Bool) : Position :=
  if w.pos == some .faceDown then .faceDown else if d then .defense else .attack

/-- 卡组（手卡）`cs` 的第 `i` 张是满足条件、能特殊召唤（`Card.canSpecial`）的怪兽卡吗：结算时列出选法用
（`State.effectTargets`；不看表示形式和特殊召唤的封锁，所以拿掉誓约（`State.lift`）也不变） -/
def Swarm.cand (w : Swarm) (cs : List Card) (i : Nat) : Bool :=
  match cs[i]? with
  | some c => w.f.matches c && c.canSpecial
  | none => false

/-- `who` 一方的任意数量特殊召唤 `w` 可以选卡组（手卡）的第 `x.1` 张卡、表示形式 `x.2`（守备表示）吗：
满足条件、能特殊召唤的怪兽（`Card.canSpecial`、`State.maySpecial`），表示形式可以（`Swarm.allows`） -/
def State.swarmPick (s : State) (who : Side) (w : Swarm) (x : Nat × Bool) : Bool :=
  match (w.src (s.player who))[x.1]? with
  | some c => w.f.matches c && c.canSpecial && w.allows x.2 && s.maySpecial who c .effect
  | none => false

/-- 这几张卡够不够 `w` 写着的只数（`Swarm.least`；卡名要不同的话数有几种卡名，`Swarm.apart`） -/
def Swarm.enough (w : Swarm) (cs : List Card) : Bool :=
  decide (w.least ≤ (if w.apart then (cs.map (·.name)).eraseDups else cs.map (·.name)).length)

/-- 选的 `cs` 这几张合起来可以吗：至少 `w.least` 张（一张都不选的另外看，`Swarm.opt`），`w.apart` 的话卡名各不相同 -/
def Swarm.fits (w : Swarm) (cs : List Card) : Bool :=
  cs.isEmpty || (decide (w.least ≤ cs.length) && (!w.apart || (cs.map (·.name)).eraseDups.length == cs.length))

/-- 选 `ps` 合法吗：编号从小到大，每一张都可以选（`State.swarmPick`），只数不超过怪兽区的空位
（ygopro：`Duel.SelectMatchingCard(…,1,ft,…)`，`ft` 是 `Duel.GetLocationCount`）、最多的只数（`Swarm.most`），
不少于最少的只数、卡名要不同的话不同（`Swarm.fits`） -/
def State.swarmOk (s : State) (who : Side) (w : Swarm) (ps : List (Nat × Bool)) : Bool :=
  strictlyIncreasing (ps.map Prod.fst) && ps.all (s.swarmPick who w) &&
    (decide (mainCount (s.player who).monsters + ps.length ≤ maxMonsters) && decide (ps.length ≤ w.most) &&
      w.fits (pickIdxs (ps.map Prod.fst) (w.src (s.player who))))

/-- 现在能特殊召唤最少的那么多只（`Swarm.least`，一般是 1 只）吗：怪兽区有空位，卡组（手卡）里有可以选的卡
（ygopro 的 `chk==0`：`Duel.GetLocationCount(tp,LOCATION_MZONE)>0 and Duel.IsExistingMatchingCard(…)`；
机怪虫·轴突虫：`GetLocationCount` 是 2 以上、`g:GetClassCount(Card.GetCode)>=2`） -/
def State.swarmAny (s : State) (who : Side) (w : Swarm) : Bool :=
  let cs := w.src (s.player who)
  let ok := fun i => s.swarmPick who w (i, false) || s.swarmPick who w (i, true)
  decide (mainCount (s.player who).monsters + w.least ≤ maxMonsters) && (List.range cs.length).any ok &&
    (decide (w.least ≤ 1) || w.enough (((List.range cs.length).filter ok).filterMap (cs[·]?)))

/-- 选的卡变成的怪兽（编号从 `id` 开始，依次加 1；不是怪兽卡的跳过） -/
def swarmMonsters (w : Swarm) : Nat → List (Card × Bool) → List Monster
  | _, [] => []
  | id, (c, d) :: rest =>
    match c.kind with
    | .monster spec =>
      Monster.doze { id, name := c.name, spec, series := c.series, pos := w.posOf d, summoned := true,
                      sp := some (if w.fromHand then .hand else .deck) } ::
        swarmMonsters w (id + 1) rest
    | _ => swarmMonsters w id rest

/-- 特殊召唤选好的卡 `ps`（`Target.many`）：这几张离开卡组（手卡），按编号的顺序上场，记下特殊召唤；
表侧表示的怪兽「特殊召唤成功时」的效果诱发（里侧守备表示的不诱发） -/
def State.swarmIn (s : State) (who : Side) (w : Swarm) (ps : List (Nat × Bool)) : State :=
  let is := ps.map Prod.fst
  let ms := swarmMonsters w s.nextId ((pickIdxs is (w.src (s.player who))).zip (ps.map Prod.snd))
  ({ s.modifyPlayer who (fun p =>
      if w.fromHand then
        { p with hand := dropIdxs is p.hand, monsters := p.monsters ++ ms,
                 specials := p.specials ++ ms.map fun m => ⟨m.toCard, .effect⟩ }
      else
        { p with deck := dropIdxs is p.deck, monsters := p.monsters ++ ms,
                 specials := p.specials ++ ms.map fun m => ⟨m.toCard, .effect⟩ })
    with nextId := s.nextId + ms.length } : State).addPending
    (ms.flatMap fun m => if m.faceUp then m.fires who (.specialSummon .effect) else [])

/-- 攻击怪兽（`who` 的对方的怪兽）的原本攻击力的一半，小数进位（半反击；ygopro：
`math.ceil(Duel.GetAttacker():GetBaseAttack()/2)`）。没有进行中的战斗、攻击怪兽已经不在场上的话是 0 -/
def State.halfAttack (s : State) (who : Side) : Nat :=
  match s.battle with
  | some b =>
    match (s.player who.other).monster? b.attacker with
    | some m => (s.origAtkOf who.other m + 1) / 2
    | none => 0
  | none => 0

/-- 攻击力·守备力变化的数值（`Effect.pump`，结算时算）：`n`，`half` 为真时再加上攻击怪兽的原本攻击力的一半
（`State.halfAttack`）。半反击 -/
def State.pumpBy (s : State) (who : Side) (p : Pump) : Nat :=
  p.n + if p.half then s.halfAttack who else 0

/-- 这张卡自己的攻击力变化的数值（`Effect.grow`，结算时算）：`n` × 张数，再加上 `who` 一方场上满足 `sum` 的怪兽现在的
攻击力合计（废品战士；ygopro 的 `GetAttack`） -/
def State.growBy (s : State) (who : Side) (g : Grow) : Nat :=
  g.n * (g.per.map (s.tally who)).getD 1 +
    match g.sum with
    | some f => (((s.player who).monsters.filter (f.matches who who)).map (s.atkOf who)).sum
    | none => 0

/-- 这回合不受 `i` 这些效果影响的怪兽（`Monster.immunes`；`who` 是给它的一方） -/
def Monster.exempted (who : Side) (i : Option Immune) (m : Monster) : Monster :=
  match i with
  | some i => { m with immunes := m.immunes ++ [(who, i)] }
  | none => m

@[simp] theorem Monster.exempted_none (who : Side) (m : Monster) : Monster.exempted who none m = m := rfl
@[simp] theorem Monster.exempted_id (who : Side) (i : Option Immune) (m : Monster) :
    (Monster.exempted who i m).id = m.id := by cases i <;> rfl
@[simp] theorem Monster.exempted_zone (who : Side) (i : Option Immune) (m : Monster) :
    (Monster.exempted who i m).zone = m.zone := by cases i <;> rfl

/-- 攻击力（`g.dfn` 为真时守备力也）变化 `k` 之后的怪兽（`Effect.grow`）；记下是它自己的效果给的（`Monster.own`；
`Grow.mat`：素材的效果给的，不记） -/
def Monster.grown (g : Grow) (k : Nat) (m : Monster) : Monster :=
  let d := if g.dfn then k else 0
  if g.up then
    Monster.ebbing { m with atkBonus := m.atkBonus + k, defBonus := m.defBonus + d,
                            own := if g.mat then m.own
                              else { m.own with atkUp := m.own.atkUp + k, defUp := m.own.defUp + d } }
    g.till k d (!g.mat)
  else
    { m with atkLoss := m.atkLoss + k, defLoss := m.defLoss + d,
             own := if g.mat then m.own else { m.own with atkDown := m.own.atkDown + k, defDown := m.own.defDown + d } }

/-- 全部变化的数值（`Effect.raise`，结算时算）：`n` × 张数 -/
def State.raiseBy (s : State) (who : Side) (r : Raise) : Nat := r.n * (r.per.map (s.tally who)).getD 1

/-- 攻击力（`r.dfn` 为真时守备力也）变化 `k` 之后的怪兽（`Effect.raise`） -/
def Monster.raised (r : Raise) (k : Nat) (m : Monster) : Monster :=
  let d := if r.dfn then k else 0
  if r.up then { m with atkBonus := m.atkBonus + k, defBonus := m.defBonus + d }
  else { m with atkLoss := m.atkLoss + k, defLoss := m.defLoss + d }

/-- `Effect.raise r` 对一只怪兽做的全部变化（`who` 是发动的一方）：攻击力·守备力（`Monster.raised`），
连带的效果无效（`Raise.negate`）、保护（`Raise.ward`）、不受效果影响（`Raise.immune`） -/
def Monster.raisedBy (who : Side) (r : Raise) (k : Nat) (m : Monster) : Monster :=
  let m1 := Monster.negateIf r.negate (m.raised r k)
  Monster.exempted who r.immune { m1 with wards := m1.wards ++ r.ward.toList }

/-- 效果能无效的怪兽（ygopro 的 `aux.NegateMonsterFilter`；表侧表示由 `MonsterFilter` 看）：有效果的怪兽，效果还没有被无效 -/
def Monster.live (m : Monster) : Bool := m.base.isNone && !(m.spec.normal || m.spec.plain)

/-- `who` 一方的 `Effect.raise r` 对 `side` 一方的怪兽 `m` 有效吗：满足 `Raise.f`，现在的攻击力 `Raise.minAtk` 以上，
`Raise.live` 为真的话效果能无效，不是「……以外的」那种怪兽（`Raise.keep`） -/
def State.raiseHits (s : State) (who : Side) (r : Raise) (side : Side) (m : Monster) : Bool :=
  r.f.matches who side m && decide (r.minAtk ≤ s.atkOf side m) && (!r.live || m.live) &&
    !r.keep.any (·.matches who side m)

/-- `Effect.raise r` 能发动吗（`Raise.need`）：范围里有满足条件的怪兽（`State.raiseHits`），`per` 数出来不是 0 张
（`Tally.need` 为真的话） -/
def State.raiseOk (s : State) (who : Side) (r : Raise) : Bool :=
  !r.need || (((r.mine && (s.player who).monsters.any (s.raiseHits who r who)) ||
    (r.opp && (s.player who.other).monsters.any (s.raiseHits who r who.other))) &&
    r.per.all fun t => !t.need || decide (0 < s.tally who t))

/-- 场上现在表侧表示的卡的编号（`Fix.seen`）。按条件的持续变化（`Flux.whens`）现在对怪兽 `m` 不满足条件的卡不在里面：
条件满足时才开始适用的是新的编号（ygopro 的 `effect::is_available`），排在「攻击力变成……」的后面，照样算；
条件写在数值或者对象里的（`Flux.fixed`）编号不变，怪兽给自己的（`Flux.me`）不看编号、总是排在前面（ygopro 的
`effect_sort_id`、`effect::is_initial_single`） -/
def State.upIds (s : State) (m : Monster) : List Nat :=
  [Side.mine, .opp].flatMap fun w =>
    ((s.player w).monsters.filter fun c =>
      c.faceUp && c.spec.fluxes.all fun x => x.me || x.fixed || x.whens.all (·.holds s w (some c) m)).map (·.id) ++
    ((s.player w).spellTraps.filter fun c => c.faceUp && c.card.kind.auras.all fun
      | .flux x => x.fixed || x.whens.all (·.holds s w none m)
      | _ => true).map (·.id)

/-- 「攻击力变成……」的数值：`lp` 是对方的基本分，`cur` 是现在的数值，`orig` 是原本的数值
（交换和原本数值的变化不在这里算，见 `State.setVals`） -/
def SetVal.eval (v : SetVal) (lp cur orig : Nat) : Nat :=
  match v with
  | .const n => n
  | .half => (cur + 1) / 2
  | .double => cur * 2
  | .orig k => orig * k
  | .origHalf => (orig + 1) / 2
  | .foeLP => (lp + 1) / 2
  | _ => cur

/-- 进行中的战斗里 `who` 一方的怪兽，还在场上的话：攻击的是回合玩家（自己）的怪兽，攻击对象是对方的（直接攻击没有） -/
def State.fighter (s : State) (who : Side) : Option Monster :=
  s.battle.bind fun b =>
    match who with
    | .mine => s.me.monster? b.attacker
    | .opp => b.target.bind s.opp.monster?

/-- 进行中的战斗里 `who` 一方的怪兽在和哪只怪兽战斗：对方一方的怪兽，还在场上的话；直接攻击的话没有
（ygopro 的 `GetBattleTarget`、`IsRelateToBattle`） -/
def State.foe (s : State) (who : Side) : Option Monster :=
  if s.battle.any (·.target.isSome) then s.fighter who.other else none

/-- 刚结束的那次攻击里 `who` 一方的怪兽是和哪只怪兽战斗的：对方一方的怪兽，还在场上的话。`who` 的怪兽被战斗破坏、离场
以后也知道（`State.lastAttacker`、`State.lastTarget`；ygopro 的 `GetReasonCard`、`IsRelateToBattle`）。武神器-真经津；
战斗还在进行的话看 `State.foe` -/
def State.slayer (s : State) (who : Side) : Option Monster :=
  if s.battle.isSome then none else
    s.lastTarget.bind fun d =>
      match who with
      | .mine => s.opp.monster? d
      | .opp => s.lastAttacker.bind s.me.monster?

/-- `side` 一方的怪兽 `m` 的攻击力·守备力按 `z` 变化之后的样子（`Effect.setStat`；数值按局面 `s` 算）。
原本的数值变化（收缩、右手持盾左手持剑）之后，之前「变成……」的数值不再算（ygopro 的 `card::add_effect`：登记
`EFFECT_SET_BASE_ATTACK_FINAL` 时去掉这只怪兽的 `EFFECT_SET_ATTACK_FINAL`） -/
def State.setVals (s : State) (side : Side) (z : SetStat) (m : Monster) : Monster :=
  let fx := fun (n : Nat) => ({ n, seen := s.upIds m, own := z.own, till := z.till } : Fix)
  match z.val with
  | .halfOrig =>
    { m with batk := if z.atk then some ((s.origAtkOf side m + 1) / 2) else m.batk,
             bdfn := if z.dfn then some ((s.origDfnOf side m + 1) / 2) else m.bdfn,
             fatk := if z.atk then none else m.fatk, fdfn := if z.dfn then none else m.fdfn }
  | .origTo n =>
    { m with batk := if z.atk then some n else m.batk, bdfn := if z.dfn then some n else m.bdfn,
             fatk := if z.atk then none else m.fatk, fdfn := if z.dfn then none else m.fdfn }
  | .origUp n =>
    { m with batk := if z.atk then some (s.origAtkOf side m + n) else m.batk,
             bdfn := if z.dfn then some (s.origDfnOf side m + n) else m.bdfn,
             fatk := if z.atk then none else m.fatk, fdfn := if z.dfn then none else m.fdfn }
  | .allies => if z.dfn then m.fixDfn (fx (s.wall side)) else m
  | .rival =>
    match s.fighter side.other with
    | some x =>
      let n := s.atkOf side.other x
      if x.faceUp && decide (n < s.atkOf side m) then m.fixAtk (fx n) else m
    | none => m
  | .swapOrig =>
    { m with batk := some (s.origDfnOf side m), bdfn := some (s.origAtkOf side m), fatk := none, fdfn := none }
  | .swap => (m.fixAtk (fx (s.defOf side m))).fixDfn (fx (s.atkOf side m))
  | v =>
    let lp := (s.player side.other).lp
    let m1 := if z.atk then m.fixAtk (fx (v.eval lp (s.atkOf side m) (s.origAtkOf side m))) else m
    if z.dfn then m1.fixDfn (fx (v.eval lp (s.defOf side m) (s.origDfnOf side m))) else m1

/-- 等级变化一次（`Monster.lvs`；`own` 是这只怪兽自己的效果给的）。没有等级的怪兽不变 -/
def Monster.relevel (m : Monster) (o : Option LvOp) (own : Bool) : Monster :=
  if m.spec.hasLevel then { m with lvs := m.lvs ++ o.toList.map (·, own) } else m

/-- 等级是 `n` 的怪兽的等级会变吗（`SetStat.lvMoves`，只在发动时看）：「变成 `k` 星」的话现在不是 `k` 星 -/
def LvVal.moves (v : LvVal) (n : Nat) : Bool :=
  match v with
  | .op (.to k) => n != k
  | _ => true

/-- 对象的等级怎么变（`SetStat.lv`；`LvVal.same`、`LvVal.add` 变的不是对象，`State.setSelf`） -/
def LvVal.op? : LvVal → Option LvOp
  | .op o => some o
  | _ => none

/-- 发动的怪兽自己的等级怎么变（对象现在的等级是 `n`，自己的是 `k`） -/
def LvVal.self? (v : LvVal) (n k : Nat) : Option LvOp :=
  match v with
  | .op _ => none
  | .same => some (.to n)
  | .add => some (.up n)
  | .sum => some (.to (n + k))

/-- 攻击力上升 `n`（`own` 是这只怪兽自己的效果给的：效果被无效时消失） -/
def Monster.plus (m : Monster) (n : Nat) (own : Bool) : Monster :=
  { m with atkBonus := m.atkBonus + n, own := { m.own with atkUp := m.own.atkUp + if own then n else 0 } }

/-- `SetStat.again`：结算时攻击力是 `a`、等级是 `l` 的怪兽还能变化吗（攻击力大于 0；等级下降 `k` 星的话等级大于 `k`） -/
def SetStat.still (z : SetStat) (a l : Nat) : Bool :=
  match z.lv with
  | some (.op (.down k)) => decide (k < l)
  | _ => decide (0 < a)

/-- 按作为代价选的卡 `cs` 算的数值（`ProcVal`）；攻击力、等级是卡上写的 -/
def ProcVal.of (v : ProcVal) (cs : List Card) : Nat :=
  let get := fun (f : MonsterSpec → Nat) => (cs.map fun c => match c.kind with | .monster x => f x | _ => 0).sum
  match v with
  | .each n => n * cs.length
  | .atk => get (·.atk)
  | .level n => n * get (·.level)
  | .twice => 2 * get (·.atk)

/-- 用召唤规则特殊召唤、作为代价选了卡 `cs` 的怪兽 `m` 变成什么样（`Proc.made`）：攻击力上升、攻击力变成（之后上升下降的、持续的
效果照样再加上去，ygopro 的 `EFFECT_SET_ATTACK`）、等级变成、攻击力·守备力变成、原本的攻击力·守备力变成（是 0 的话不变，
`Monster.made`），都是它自己的效果 -/
def ProcMade.on (x : ProcMade) (cs : List Card) (m : Monster) : Monster :=
  match x with
  | .none => m
  | .atkUp v => { m with atkBonus := m.atkBonus + v.of cs, own := { m.own with atkUp := m.own.atkUp + v.of cs } }
  | .atkTo v => m.fixAtk { n := v.of cs, own := true }
  | .level n => m.relevel (some (.to n)) true
  | .both v => (m.fixAtk { n := v.of cs, own := true }).fixDfn { n := v.of cs, own := true }
  | .base v => { m with made := if v.of cs == 0 then m.made else some (v.of cs, v.of cs) }
  | .baseAtk v => { m with made := if v.of cs == 0 then m.made else some (v.of cs, m.spec.dfn) }

/-- 卡 `c` 是怪兽的话，上面写的攻击力当作 `n`（`MonsterSpec.matMade`：场上的素材看现在的原本攻击力） -/
def Card.withAtk (c : Card) (n : Nat) : Card :=
  match c.kind with
  | .monster x => { c with kind := .monster { x with atk := n } }
  | _ => c

/-- 局面 `s` 里 `who` 用手卡 `hs`、场上 `fs`、别的地方 `xs` 的素材融合召唤的怪兽 `c`（`spec` 是卡上写的）：
守备表示（`d`）或者攻击表示，放到 `z`，攻击力按素材卡上写的变化（`MonsterSpec.matMade`；飞碟机人战士） -/
def State.newFusion (s : State) (who : Side) (c : Card) (spec : MonsterSpec) (lim : AtkLimit) (d : Bool) (z : Zone)
    (hs fs xs : List Nat) : Monster :=
  spec.matMade.on ((s.matList who hs fs xs).map Prod.snd)
    { id := s.nextId, name := c.name, spec, series := c.series, limit := lim,
      pos := if d then .defense else .attack, summoned := true, zone := z, sp := some .extra }

/-- 「攻击力变成……」（`Effect.setStat`）对 `side` 一方的怪兽 `m`：结算时还表侧表示才变化（ygopro：`IsFaceup`；`z.again` 的
还要能变化（`SetStat.still`），`z.below` 的还要攻击力低于那个数值，`z.fresh` 的还没有受到过这个效果），连带的「效果无效」「可以攻击 2 次」
「不能直接攻击」「不能改变表示形式」「不会被破坏」（`SetStat.ward`）「不受……的效果影响」（`SetStat.immune`，`who` 是发动效果的
一方）、等级的变化（`SetStat.lv`）、攻击力另外的上升（`SetStat.plus`）、当作调整使用（`SetStat.tune`）、对发动的一方的限制
（`SetStat.bar`）也一起 -/
def State.setMon (s : State) (who side : Side) (z : SetStat) (m : Monster) : Monster :=
  if m.faceUp && !(z.needsDef && m.spec.isLink) && (!z.again || z.still (s.atkOf side m) m.level) &&
      z.below.all (fun n => decide (s.atkOf side m < n)) && !(z.fresh && z.ward.any m.wards.contains) then
    let m1 := ((s.setVals side z m).plus z.plus z.own).relevel (z.lv.bind LvVal.op?) z.own
    Monster.negateIf z.negate { m1 with twice := m1.twice || z.twice, posChanged := m1.posChanged || z.noTurn,
                                        limit := if z.noDirect && m1.limit == .free then .noDirect else m1.limit,
                                        tune := m1.tune || z.tune, bar := (z.bar.map (who, ·)).or m1.bar,
                                        wards := m1.wards ++ z.ward.toList,
                                        immunes := m1.immunes ++ (z.immune.map (who, ·)).toList }
  else m

/-- 伤害步骤里里侧表示的攻击对象已经翻开了，当作表侧守备表示（ygopro 在伤害计算之前翻开；这里的怪兽到伤害计算时才翻开，
`State.fight`，反转效果都在伤害计算后才诱发） -/
def Monster.shown (m : Monster) : Monster := if m.pos == .faceDown then { m with pos := .defense } else m

/-- 伤害步骤里 `who` 一方在战斗的怪兽（`State.fighter`、`Monster.shown`） -/
def State.brawler (s : State) (who : Side) : Option Monster := (s.fighter who).map Monster.shown

/-- 战斗的 `side` 一方的怪兽 `m` 上升多少（`Fight.gain`） -/
def State.gainOf (s : State) (side : Side) (m : Monster) : Gain → Nat
  | .flat n => n
  | .foe => ((s.brawler side.other).map (s.atkOf side.other)).getD 0
  | .orig => s.origAtkOf side m
  | .lpGap => (s.me.lp - s.opp.lp) + (s.opp.lp - s.me.lp)

/-- 攻击力（`up`）、守备力（`dfn`）上升 `n`（`own` 是这只怪兽自己的效果给的：效果被无效时消失），到 `t` 的时候消失
（`Monster.ebbing`） -/
def Monster.lifted (m : Monster) (up dfn own : Bool) (n : Nat) (t : Option Until := none) : Monster :=
  let a := if up then n else 0
  let d := if dfn then n else 0
  Monster.ebbing { m with atkBonus := m.atkBonus + a, defBonus := m.defBonus + d,
                          own := if own then { m.own with atkUp := m.own.atkUp + a, defUp := m.own.defUp + d }
                            else m.own } t a d own

/-- 攻击力·守备力有关的变化和怪兽 `v` 的一样，加上 `ws` 的「不会被破坏」（`Monster.wards`）、`xs` 的「不受……的效果影响」
（`Monster.immunes`），别的不变 -/
def Monster.stats (m v : Monster) (ws : List Ward) (xs : List (Side × Immune)) : Monster :=
  { m with atkBonus := v.atkBonus, atkLoss := v.atkLoss, defBonus := v.defBonus, defLoss := v.defLoss, own := v.own,
           fatk := v.fatk, fdfn := v.fdfn, batk := v.batk, bdfn := v.bdfn, ebbs := v.ebbs,
           wards := m.wards ++ ws, immunes := m.immunes ++ xs }

/-- 编号是 `id` 的怪兽的攻击力（`atk`）、守备力（`dfn`）「变成……」了：之前的「只在这次伤害计算时」的变化不再算 -/
def Attack.settle (b : Attack) (id : Nat) (atk dfn : Bool) : Attack :=
  { b with briefs := b.briefs.map fun x =>
      if x.1 == id then
        (x.1, { x.2 with atkUp := if atk then 0 else x.2.atkUp, atkDown := if atk then 0 else x.2.atkDown,
                         defUp := if dfn then 0 else x.2.defUp, defDown := if dfn then 0 else x.2.defDown })
      else x }

/-- 数值从 `a` 变成 `b`、守备力从 `c` 变成 `d` 的修正 -/
def Mods.diff (a b c d : Nat) : Mods := { atkUp := b - a, atkDown := a - b, defUp := d - c, defDown := c - d }

/-- 这次战斗里双方的怪兽（不受效果影响的除外）都不会被战斗破坏（`Attack.guards`），`who` 不受战斗伤害（`Fight.truce`，
`x` 是效果的来源） -/
def State.truce (s : State) (who : Side) (b : Attack) (x : Option Source) : Attack :=
  let ids : Side → List Nat := fun side => ((s.fighter side).toList.filter fun m => !s.immune x side m).map (·.id)
  { b.becalm who with guards := b.guards ++ (ids .mine ++ ids .opp) }

/-- 伤害步骤里对战斗的怪兽的效果（`SetWho.fight k`）的结算，`x` 是效果的来源：战斗的怪兽（`k.foe` 的话是对方的）还在场上、
受这个效果影响的话，`z.atk`、`z.dfn` 的数值变成 `z.val`，再上升 `k.gain`；`k.brief` 的话只在这次伤害计算时（记在
`Attack.briefs`，`z.ward` 里只有贯穿 `Ward.drill` 也这样），不是的话直到回合结束（「变成……」的话之前的「只在这次伤害计算时」的变化也不再算）；
`k.safe` 的话不会被这次战斗破坏；`k.truce` 的话只做 `State.truce` -/
def State.brawl (s : State) (who : Side) (z : SetStat) (k : Fight) (x : Option Source) : State :=
  let side := if k.foe then who.other else who
  match s.battle, s.brawler side with
  | some b, some m =>
    if k.truce then { s with battle := some (s.truce who b x) } else
    -- 伤害步骤之前（攻击宣言时：连接栗子球、驱动勇士）的话那只怪兽还要是表侧表示；上升和它战斗的怪兽的攻击力的话，
    -- 那只怪兽也要（决斗融合、反射光子流）
    if s.immune x side m || (b.step == .declared && !((s.fighter side).any (·.faceUp) &&
        (k.gain != some .foe || (s.fighter side.other).any (·.faceUp)))) then s else
    let n := (k.gain.map (s.gainOf side m)).getD 0
    let guards := if k.safe then m.id :: b.guards else b.guards
    if k.brief then
      let lp := (s.player side.other).lp
      let a := s.atkOf side m
      let d := s.defOf side m
      let a1 := (if z.atk then z.val.eval lp a (s.origAtkOf side m) else a) + if k.up then n else 0
      let d1 := (if z.dfn then z.val.eval lp d (s.origDfnOf side m) else d) + if k.dfn then n else 0
      let v : Mods := { Mods.diff a a1 d d1 with piercing := z.ward.any (·.drill) }
      { s with battle := some { b with briefs := (m.id, v) :: b.briefs, guards } }
    else
      ({ s with battle := some { b.settle m.id z.atk z.dfn with guards } } : State).updateMonster side m.id fun y =>
        y.stats ((s.setVals side z y.shown).lifted k.up k.dfn z.own n z.till) z.ward.toList
          (z.immune.map (who, ·)).toList
  | _, _ => s

/-- 场上编号是 `id` 的怪兽和它在哪一方 -/
def State.findMon (s : State) (id : Nat) : Option (Side × Monster) :=
  match s.me.monster? id with
  | some m => some (.mine, m)
  | none => (s.opp.monster? id).map fun m => (.opp, m)

/-- 进行中的攻击无效（ygopro 的 `Duel.NegateAttack`）：攻击的怪兽还能进行攻击（`State.attackable`，在哪一方场上都行）才行 -/
def State.cancelAttack (s : State) : State :=
  match s.battle with
  | some b =>
    if (s.findMon b.attacker).any fun p => s.attackable p.1 p.2 then s.dropAttack b else s
  | none => s

/-- 战斗阶段结束（ygopro 的 `Duel.SkipPhase(…, PHASE_BATTLE, …)`；`Effect.noAttacks` 的 `over`）：还没有进入伤害步骤的攻击
结束，进入主要阶段 2；正在伤害步骤里的话（廷达魔三角之天使）这次攻击结束的时候才进入主要阶段 2（`State.bpOver`）；
不在战斗阶段的话什么都不做 -/
def State.endBattle (s : State) : State :=
  if s.phase == .battle then
    if s.battle.all (·.step == .declared) then { s with battle := none }.endBattlePhase else { s with bpOver := true }
  else s

/-- 场上编号是 `id` 的怪兽是表侧表示的话，`who` 场上编号是 `self` 的表侧表示怪兽攻击力上升那只怪兽的阶级 × `n`（别的怪兽的阶级是 0）
（自己的效果给的：效果无效时消失，`Monster.grown`）。No.39 希望皇 霍普·源望（`Reward.rank`） -/
def State.rankUp (s : State) (who : Side) (self : Option Nat) (id n : Nat) : State :=
  match s.findMon id, self with
  | some (_, a), some i =>
    if a.faceUp then
      s.updateMonster who i fun m => if m.faceUp then m.grown { n } (a.spec.rank * n) else m
    else s
  | _, _ => s

/-- 发动的怪兽自己（`SetStat.copy`、`SetStat.gain`）的变化：对象是 `side` 一方的怪兽 `m`（数值按局面 `s` 算），
`x` 是要变化的怪兽。`copy` 的话等级也按对象现在的等级变（`LvVal.self?`） -/
def State.setSelf (s : State) (side : Side) (z : SetStat) (m x : Monster) : Monster :=
  if !x.faceUp then x
  else if z.copy then
    let fx := fun (n : Nat) => ({ n, seen := s.upIds x, own := z.own, till := z.till } : Fix)
    let x1 := if z.atk then x.fixAtk (fx (if z.val == .orig 1 then s.origAtkOf side m else s.atkOf side m)) else x
    let x2 := if z.dfn then x1.fixDfn (fx (if z.val == .orig 1 then s.origDfnOf side m else s.defOf side m)) else x1
    x2.relevel (z.lv.bind (LvVal.self? · m.level x.level)) z.own
  -- 暗叛逆超量龙：上升的数值是对象变成的数值（一半，小数进位；ygopro 两处都是 `math.ceil(atk/2)`）
  -- 急袭猛禽-起翼猎鹰：上升对象现在的攻击力（对象不变），自己的效果被无效时消失（`SetStat.own`）
  else
    let n := z.val.eval (s.player side.other).lp (s.atkOf side m) (s.origAtkOf side m)
    x.lifted true false z.own n z.till

/-- 对象 `m`（编号 `t`）和发动的怪兽自己（编号 `x`）的等级都变成两只现在的等级的合计（`LvVal.sum`）：两只都还表侧表示
在场上才变 -/
def State.setBoth (s : State) (z : SetStat) (t : Nat) (m : Monster) (x : Nat) : State :=
  match s.findMon x with
  | some (_, y) =>
    if m.faceUp && y.faceUp then
      let f := fun (id : Nat) (own : Bool) (u : State) =>
        let g := fun (a : Monster) => a.relevel (some (.to (m.level + y.level))) own
        (u.updateMonster .mine id g).updateMonster .opp id g
      f x z.own (f t false s)
    else s
  | none => s

/-- 局面 `s` 里 `side` 一方满足 `hit` 的怪兽里有编号和 `m` 一样的吗（`SetStat.turn`：数值先变化，表示形式后改变，
看的是变化之前的） -/
def State.cower (s : State) (side : Side) (hit : Monster → Bool) (m : Monster) : Bool :=
  (s.player side).monsters.any fun y => y.id == m.id && hit y

/-- 「攻击力变成……」（`Effect.setStat`）结算：`r` 是这一环记着的对象、发动的怪兽自己（`TrigEffect.selfRef`）。
数值都按结算之前的局面 `s` 算。`.cards [t, x]` 是对象 `t` 和发动的怪兽 `x`（反射镜甲：攻击怪兽和被攻击的怪兽）：
`z.copy` 的话只有 `x` 变成 `t` 的数值；`z.gain` 的话 `t` 变化、`x` 的攻击力上升；都不是的话只有 `t` 变化，`t` 就是 `x` 的话
是自己的效果给自己的（`Fix.own`）；`z.both` 的话两只都还表侧表示在场上才变，等级都变成合计（`State.setBoth`）。
`x` 是效果的来源：全部变化的时候不受它影响的怪兽除外（`State.reach`）。`z.turn` 的话那些怪兽变成守备表示
（`State.cower`），`SetWho.fresh` 是记下的那些怪兽 -/
def State.applySet (s : State) (who : Side) (z : SetStat) (r : Option Ref) (x : Option Source := none) : State :=
  match z.who, r with
  | .all mine opp f _, _ =>
    let t := if mine then s.updateMonsters who (s.reach x who (f.matches who who)) (s.setMon who who z) else s
    let t := if opp then
        t.updateMonsters who.other (s.reach x who.other (f.matches who who.other)) (s.setMon who who.other z)
      else t
    if z.turn then
      let u := if mine then t.reposAll { atk := true } who (s.cower who (s.reach x who (f.matches who who))) else t
      if opp then
        u.reposAll { atk := true } who.other (s.cower who.other (s.reach x who.other (f.matches who who.other)))
      else u
    else t
  | .fight k, _ => s.brawl who z k x
  | .fresh, some (.cards ids) =>
    (s.updateMonsters .mine (s.reach x .mine (ids.contains ·.id)) (s.setMon who .mine z)).updateMonsters .opp
      (s.reach x .opp (ids.contains ·.id)) (s.setMon who .opp z)
  | _, some (.monster id) =>
    (s.updateMonster .mine id (s.setMon who .mine z)).updateMonster .opp id (s.setMon who .opp z)
  | _, some (.cards [t, x]) =>
    match s.findMon t with
    | some (side, m) =>
      if z.both then s.setBoth z t m x
      else if m.faceUp then
        let s1 := if z.copy then s else s.updateMonster side t (s.setMon who side { z with own := z.own && t == x })
        if z.copy || z.gain then
          (s1.updateMonster .mine x (s.setSelf side z m)).updateMonster .opp x (s.setSelf side z m)
        else s1
      else s
    | none => s
  | _, _ => s

/-- `side` 一方的怪兽 `m` 现在的攻击力（`g.dfn` 为真时守备力也）至少是 `g.n` 吗：「这张卡的攻击力下降 `g.n`，那样做的话」
（`Send.toll`；ygopro：`c:GetAttack()>=500 and c:GetDefense()>=500`） -/
def State.tollOk (s : State) (side : Side) (g : Grow) (m : Monster) : Bool :=
  decide (g.n ≤ s.atkOf side m) && (!g.dfn || decide (g.n ≤ s.defOf side m))

/-- 这回合自己不受伤害（`Effect.relief`；`x` 是效果的来源）：玩家的那一部分 -/
def Player.relieve (p : Player) (z : Relief) (x : Option Source) : Player :=
  { p with noHurts := p.noHurts ++ z.hurt.toList, tolls := p.tolls ++ z.turn.toList,
           noBattleDamage := p.noBattleDamage || z.avoid,
           battleProtected := p.battleProtected || z.calm, protectors := if z.calm then [] else p.protectors,
           shelters := p.shelters ++ z.field.toList.map fun w => (w.1, w.2, x) }

/-- 这次战斗的战斗伤害的变化 `t`（`Relief.now`），`who` 的效果（`Attack.tolls`） -/
def State.tax (s : State) (who : Side) (t : Option Toll) : State :=
  { s with battle := s.battle.map fun b => { b with tolls := b.tolls ++ t.toList.map (who, ·) } }

/-- 这回合自己不受伤害（`Effect.relief`）：发动效果的怪兽自己的那一部分（表侧表示在场上才有） -/
def Monster.relieved (m : Monster) (z : Relief) : Monster :=
  if m.faceUp then
    { m with wards := m.wards ++ z.me.toList, defBonus := m.defBonus + z.dfn,
             own := { m.own with defUp := m.own.defUp + z.dfn } }
  else m

@[simp] theorem Monster.relieved_id (m : Monster) (z : Relief) : (m.relieved z).id = m.id := by
  unfold Monster.relieved; split <;> rfl
@[simp] theorem Monster.relieved_zone (m : Monster) (z : Relief) : (m.relieved z).zone = m.zone := by
  unfold Monster.relieved; split <;> rfl

/-- `who` 的效果把编号是 `id` 的怪兽送去墓地（`Effect.sendMonster`；`x` 是效果的来源）：不是破坏，只有不受它影响的
怪兽留在场上（`killer`）；`h.still` 的话还要在 `h.f.side` 那一方的场上。真的去了墓地的话（不是衍生物、灵摆怪兽）给与对方
`h.burn` 伤害。`h.kill` 的话不是送去墓地，是破坏：不会被效果破坏的怪兽也留在场上 -/
def State.sendOff (s : State) (who : Side) (h : Send) (id : Nat) (x : Option Source := none) : State :=
  let g := fun (w : Side) => s.breaks (killer (!h.kill) x) w fun m =>
    m.id == id && (!h.still || h.f.side.all fun r => w == if r == .mine then who else who.other) &&
      (!h.kill || h.maxAtk.all fun n => m.faceUp && decide (s.atkOf w m ≤ n))
  let t := (s.removeMonsters .mine (g .mine) false (!h.kill)).removeMonsters .opp (g .opp) false (!h.kill)
  if h.burn != 0 && [Side.mine, .opp].any (fun w =>
      (s.player w).monsters.any fun m => g w m && !m.token && m.spec.scale.isNone) then
    t.modifyPlayer who.other (·.damage (t.takes who.other h.burn))
  else t

/-- `side` 一方的怪兽 `m` 的数值和 `own` 比较，满足 `z`（`Than`）吗 -/
def State.thanOk (s : State) (z : Than) (side : Side) (m : Monster) (own : Nat) : Bool :=
  let n := match z.stat with
    | .atk => s.atkOf side m
    | .dfn => s.defOf side m
    | .base => s.origAtkOf side m
  (z.stat != .dfn || !m.spec.isLink) && ((z.eq && n == own) || if z.more then decide (own < n) else decide (n < own))

/-- `who` 的效果 `h` 结算（`Effect.sendMonster`；对象的编号是 `t`，发动的怪兽的编号是 `id`）：发动的怪兽还表侧表示在场上才处理。
「这张卡的攻击力下降……，那样做的话，那只怪兽送去墓地」（`Send.toll`）：数值还够（`State.tollOk`）才下降、送去墓地；
和这张卡的攻击力比较的（`Send.than`）：对象还是表侧表示，现在比较还满足 -/
def State.sendBy (s : State) (who : Side) (h : Send) (t id : Nat) (x : Option Source := none) : State :=
  match s.findMon id with
  | some (side, m) =>
    match h.toll with
    | some g =>
      if m.faceUp && s.tollOk side g m then
        ((s.updateMonster .mine id (·.grown g g.n)).updateMonster .opp id (·.grown g g.n)).sendOff who h t x
      else s
    | none =>
      if m.faceUp && (s.findMon t).any fun y =>
          y.2.faceUp && h.than.any fun z => s.thanOk z y.1 y.2 (s.atkOf side m) then
        s.sendOff who h t x
      else s
  | none => s

/-- 离场了的卡 `cs` 里有满足 `q` 的条件的怪兽卡的话，给与 `side` 一方 `q` 的伤害（`Effect.destroyCard` 的 `burn`）。
邪帝 盖乌斯（暗属性怪兽，1000） -/
def State.burnIf (s : State) (side : Side) (q : Option (CardFilter × Nat)) (cs : List Card) : State :=
  match q with
  | some (f, k) => if cs.any fun c => c.isMonster && f.matches c then s.modifyPlayer side (·.damage (s.takes side k))
    else s
  | none => s

/-- 对攻击的怪兽（编号 `a`）和攻击对象（编号 `d`；`Smite.both`）做 `z`（`Effect.smite`）：都还在场上才处理
（`Smite.live` 的话攻击的怪兽还要能继续攻击、攻击对象是表侧表示）；破坏，然后给与对方伤害（破坏和伤害算同时发生：
ygopro 的脚本里没有 `Duel.BreakEffect`；`Smite.dfn` 是攻击的怪兽的守备力的数值），或者回复攻击的怪兽的攻击力 -/
def State.smite (s : State) (who : Side) (z : Smite) (a : Nat) (d : Option Nat) (x : Option Source) : State :=
  match s.findMon a with
  | some (side, m) =>
    if d.all (fun i => (s.findMon i).any fun y => y.2.faceUp || !z.live) &&
        (!z.live || (s.attackable side m && s.battle.any fun b => b.attacker == a && !b.stopped)) then
      let hit := fun (y : Monster) => z.kill && (y.id == a || d == some y.id)
      let t := (s.removeMonsters who (s.breaks x who hit)).removeMonsters who.other (s.breaks x who.other hit)
      let n := z.burn + (if z.orig != 0 && (t.findMon a).isNone then m.spec.atk / z.orig else 0) +
        if z.dfn && m.faceUp then s.defOf side m else 0
      let u := t.modifyPlayer who.other (·.damage (t.takes who.other n))
      if z.heal && m.faceUp then u.modifyPlayer who (·.heal (s.atkOf side m)) else u
    else s
  | none => s

/-- 暗之诱惑的处理（`Effect.drawBanish`）：抽 `n` 张，选了手卡的 1 张（`r`）的话除外。没有选：手卡没有能除外的卡，
手卡全部送去墓地（卡组不足 `n` 张：抽完为止，后半句不处理） -/
def State.drawBanish (s : State) (who : Side) (n : Nat) (f : CardFilter) (r : Option Ref) : State :=
  s.modifyPlayer who fun p =>
    match r with
    | some (.discard hs) => if p.drawBanishOk n f hs then p.drawBanish n hs else p.draw n
    | _ => if n ≤ p.deck.length then p.drawLose n else p.draw n

/-! ## 把卡变成超量素材，取除超量素材（`More.stack`、`More.strip`） -/

/-- 取除第 `ds` 个超量素材之后的怪兽 -/
def Monster.dropMats (ds : List Nat) (m : Monster) : Monster := { m with xyzMats := dropIdxs ds m.xyzMats }

/-- 取除 `who` 一方第 `i` 只怪兽的第 `ds` 个超量素材：送去持有者的墓地
（不是「从场上送去墓地」，不诱发效果） -/
def State.detachMats (s : State) (who : Side) (i : Nat) (ds : List Nat) : State :=
  match (s.player who).monsters[i]? with
  | some m =>
    let mats := pickIdxs ds m.xyzMats
    (s.modifyPlayer who fun p =>
        { p with monsters := updateAt (Monster.dropMats ds) p.monsters i,
                 grave := p.grave ++ (mats.filter fun x => !x.2).map Prod.fst }).modifyPlayer who.other
      fun p => { p with grave := p.grave ++ (mats.filter fun x => x.2).map Prod.fst }
  | none => s

/-- 一方的怪兽有编号是 `j`（`matIdx`）的超量素材吗 -/
def Player.hasMat (p : Player) (j : Nat) : Bool :=
  (p.monsters[j % 7]?).any fun m => decide (j / 7 < m.xyzMats.length)

/-- 一方的怪兽的超量素材的编号（`matIdx`），从小到大 -/
def Player.matIdxs (p : Player) : List Nat :=
  (List.range (7 * (p.monsters.map (·.xyzMats.length)).sum)).filter p.hasMat

/-- 取除 `who` 一方的怪兽的第 `ks` 这几个（`matIdx`，可以是几只怪兽的）超量素材 -/
def State.stripMats (s : State) (who : Side) (ks : List Nat) : State :=
  (List.range 7).foldl (fun t i => if (matsOf i ks).isEmpty then t else t.detachMats who i (matsOf i ks)) s

/-- `who` 一方的怪兽的第 `j` 个（`matIdx`）超量素材，和它的持有者 -/
def State.matAt (s : State) (who : Side) (j : Nat) : Option (Card × Side) :=
  ((s.player who).monsters[j % 7]?).bind fun m =>
    (m.xyzMats[j / 7]?).map fun c => (c.1, if c.2 then who.other else who)

/-- 成为超量素材的手卡、卡组、墓地的卡：不再是这回合开始时就在墓地里的卡（`Card.old`） -/
def Card.layer (c : Card) : Card := { c.settled with old := false }

/-- 得到超量素材 `cs`（放在原来的后面）之后的怪兽 -/
def Monster.addMats (cs : List (Card × Bool)) (m : Monster) : Monster := { m with xyzMats := m.xyzMats ++ cs }

/-- 场上编号是 `id` 的怪兽得到超量素材 `cs`（每张卡和它的持有者），放在原来的后面（ygopro 的 `card::xyz_overlay`） -/
def State.layOn (s : State) (id : Nat) (cs : List (Card × Side)) : State :=
  match s.findMon id with
  | some (w, _) =>
    s.modifyPlayer w fun p => { p with
      monsters := updateAt (Monster.addMats (cs.map fun c => (c.1.layer, c.2 != w))) p.monsters
        (p.monsters.findIdx (·.id == id)) }
  | none => s

/-- `side` 一方场上的怪兽 `m` 成为编号是 `id` 的怪兽的超量素材：和叠放的超量召唤（`State.riseOver`）一样不是「离场」的事情
（不诱发效果），连着它的卡（装备卡……）送去墓地；它自己的超量素材按规则送去墓地（`REASON_RULE`） -/
def State.sinkUnder (s : State) (id : Nat) (side : Side) (m : Monster) : State :=
  ((((s.modifyPlayer side fun p =>
      { p with monsters := p.monsters.filter (·.id != m.id),
               grave := p.grave ++ (m.xyzMats.filter fun x => !x.2).map Prod.fst }).modifyPlayer side.other fun p =>
      { p with grave := p.grave ++ (m.xyzMats.filter fun x => x.2).map Prod.fst }).releaseWith [m.id] true
        s.auraOff).detach (SetCard.attachedTo [m.id])).layOn id [(m.toCard, if m.foreign then side.other else side)]

/-- `side` 一方墓地里最后的一张卡名是 `n` 的卡是第几张，和那张卡 -/
def State.lastNamed (s : State) (side : Side) (n : String) : Option (Nat × Card) :=
  ((List.range (s.player side).grave.length).reverse.filterMap fun j =>
    ((s.player side).grave[j]?).map fun c => (j, c)).find? (·.2.name == n)

/-- 把卡变成超量素材的效果（`Stack`）的处理：接受素材的怪兽（`Stack.to`，或者和素材一起选好的）要还表侧表示在场上、
不会不受影响（`x`：效果的来源）；`r` 是选好的卡，或者对象的怪兽。发动的魔法·陷阱卡自己（`Under.me`）在这一环处理完的时候重叠
（`State.settle`）。作为对象的怪兽（`Under.field`）要还表侧表示在场上、不会不受影响；一只自己的、一只对方的都是对象的话
（超量输入）控制权还要没有变 -/
def State.stack (s : State) (who : Side) (k : Stack) (r : Option Ref) (x : Option Source) : State :=
  match (k.to.or (match r with | some (.mats _ _ to) => to | _ => none)).bind s.findMon with
  | some (w, m) =>
    if !m.faceUp || s.immune x w m then s
    else match k.what, r with
    | .grave (some n), _ =>
      match s.lastNamed who n with
      | some (j, c) =>
        ((s.modifyPlayer who fun p => { p with grave := p.grave.eraseIdx j }).noteGrave who [j]).layOn m.id [(c, who)]
      | none => s
    | .field _, some (.monster y) | .field _, some (.cards [_, y]) =>
      match s.findMon y with
      | some (v, d) =>
        if d.faceUp && !s.immune x v d && y != m.id && (k.on != .aim || (w == who && v == who.other)) then
          s.sinkUnder m.id v d
        else s
      | none => s
    | .pick .., some (.discard hs) =>
      (s.modifyPlayer who fun p => { p with hand := dropIdxs hs p.hand }).layOn m.id
        ((pickIdxs hs (s.player who).hand).map (·, who))
    | .pick .., some (.card true c _) =>
      if (s.player who).deck.contains c then
        (s.modifyPlayer who fun p => { p with deck := p.deck.erase c }).layOn m.id [(c, who)]
      else s
    | .foeGrave, some (.grave side i c _) =>
      if (s.player side).grave[i]? == some c then
        ((s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i }).noteGrave side [i]).layOn m.id
          [(c, side)]
      else s
    | .steal, some (.mats a b _) =>
      let j := (a ++ b).headD 0
      match s.matAt who.other j with
      | some c =>
        (s.modifyPlayer who.other fun p =>
          { p with monsters := updateAt (Monster.dropMats [j / 7]) p.monsters (j % 7) }).layOn m.id [c]
      | none => s
    | _, _ => s
  | none => s

/-- 「攻击力（守备力）在 `n` 以下的怪兽全部破坏」（`More.raze`）要破坏的怪兽：`side` 一方满足 `f`、现在的攻击力（`dfn`：守备力，
连接怪兽没有守备力）在 `n` 以下的怪兽 `m`；`f` 写了和原本攻击力的关系（`MonsterFilter.gap`）的话只看那个 -/
def State.razeHits (s : State) (who : Side) (f : MonsterFilter) (n : Nat) (dfn : Bool) (side : Side) (m : Monster) :
    Bool :=
  f.matches who side m &&
    match f.gap with
    | some _ => s.gapOk f.gap side m
    | none => if dfn then !m.spec.isLink && decide (s.defOf side m ≤ n) else decide (s.atkOf side m ≤ n)

/-- 场上编号是 `id` 的卡现在满足 `f` 吗（`who` 是发动效果的一方；`Duo.keep`） -/
def State.keptBy (s : State) (who : Side) (f : FieldFilter) (id : Nat) : Bool :=
  [Side.mine, .opp].any fun w =>
    ((s.player w).monsters.any fun m => m.id == id && (f.monsters && f.ok who w m.faceUp && f.fits m.seen)) ||
      (s.player w).spellTraps.any fun c => c.id == id && (f.spellTraps && f.ok who w c.faceUp && f.fits c.card)

/-- 表侧表示的话攻击力上升 `n` -/
def Monster.wreathed (m : Monster) (n : Nat) : Monster := if m.faceUp then m.plus n false else m

/-- 编号是 `id` 的怪兽表侧表示在 `who` 场上，现在的攻击力在 `n` 以上（`Kick.lose`、`Did.drained`） -/
def State.sturdy (s : State) (who : Side) (n id : Nat) : Bool :=
  ((s.player who).monster? id).any fun m => m.faceUp && decide (n ≤ s.atkOf who m)

/-- 编号是 `i`、`j` 的两只怪兽都还表侧表示在场上的话，原本的攻击力交换（之前「变成……」的数值不再算，和
`SetVal.swapOrig` 一样）；`copy` 的话不是交换，是 `i` 的攻击力变成 `j` 的原本攻击力。亚马逊诅咒师、极星宝 布里希嘉·曼 -/
def State.barter (s : State) (i j : Nat) (copy : Bool) : State :=
  match s.findMon i, s.findMon j with
  | some (u, m), some (v, n) =>
    if m.faceUp && n.faceUp then
      if copy then
        s.updateMonster u i fun y => y.fixAtk { n := s.origAtkOf v n, seen := s.upIds m }
      else
        (s.updateMonster u i fun y => { y with batk := some (s.origAtkOf v n), fatk := none }).updateMonster v j
          fun y => { y with batk := some (s.origAtkOf u m), fatk := none }
    else s
  | _, _ => s

/-- 编号是 `ids` 的那只怪兽回到持有者的手卡（`State.bounceAll`；`x` 是效果的来源），真的离开了场上的话编号是 `j` 的
表侧表示怪兽的攻击力上升它的原本攻击力数值（卡上写的，`State.wreathed`）。淘气仙星的花束 -/
def State.wreathe (s : State) (ids : List Nat) (j : Nat) (x : Option Source) : State :=
  let t := s.bounceAll x (ids.map fun i => ({}, i)) .hand
  let n := (ids.map fun i => if (t.findMon i).isNone then ((s.findMon i).map (·.2.spec.atk)).getD 0 else 0).sum
  (t.updateMonster .mine j (·.wreathed n)).updateMonster .opp j (·.wreathed n)

/-- **两个对象，处理的方法不同**（`Duo`）的前一半：对象 `a`（场上的卡还要满足 `Duo.keep`）破坏、除外、回到卡组，或者攻击力
正好下降那么多（不受效果影响的不下降），墓地的卡和 `Effect.graves` 一样。后一半是后半句（`FollowOn.second`）；原本攻击力的交换、借用
（`State.barter`）和回到手卡（`State.wreathe`）直接用到后一半的对象 `b`。变成里侧守备表示的两只都在前一半，还能变成
里侧表示、受影响的那些变（`Monster.canHide`） -/
def State.kick (s : State) (who : Side) (d : Duo) (a b : Marks) (x : Option Source) : State :=
  let ids := a.ids.filter (s.keptBy who d.keep)
  match d.how with
  | .barter => s.barter (ids.headD 0) (b.ids.headD 0) false
  | .mimic => s.barter (ids.headD 0) (b.ids.headD 0) true
  | .hand => s.wreathe (ids.take 1) (b.ids.headD 0) x
  | .hide =>
    ((ids.take 2).filter fun i => (s.findMon i).any fun q => q.2.canHide && !s.immune x q.1 q.2).foldl
      (fun t i => t.hideOne false i) s
  | .graves =>
    match d.fst.g with
    | some g => s.workGraves who g a.mine a.opp
    | none => s
  | .deck => s.bounceAll x ((ids.take 1).map fun i => ({}, i)) .deck
  | .lose n _ =>
    s.updateMonsters who (s.reach x who fun m => ids.contains m.id && s.sturdy who n m.id)
      fun m => { m with atkLoss := m.atkLoss + n }
  | .banish =>
    (((s.removeMonsters .mine (s.breaks (killer true x) .mine (ids.contains ·.id)) true).removeMonsters .opp
      (s.breaks (killer true x) .opp (ids.contains ·.id)) true).removeSpellTraps .mine (ids.contains ·.id)
        true).removeSpellTraps .opp (ids.contains ·.id) true
  | .kill =>
    (((s.removeMonsters .mine (s.breaks x .mine (ids.contains ·.id))).removeMonsters .opp
      (s.breaks x .opp (ids.contains ·.id))).removeSpellTraps .mine (ids.contains ·.id)).removeSpellTraps .opp
        (ids.contains ·.id)

/-- 编号是 `id` 的怪兽送去墓地（不受效果影响的留在场上），真的去了墓地的话（不是衍生物、灵摆怪兽）对方回复它原本的攻击力、
守备力中高的数值（卡上写的；`Touch.atone`）。念力抹除光 -/
def State.atone (s : State) (who : Side) (id : Nat) (x : Option Source) : State :=
  let t := (s.removeMonsters .mine (s.breaks (killer true x) .mine (·.id == id)) false true).removeMonsters .opp
    (s.breaks (killer true x) .opp (·.id == id)) false true
  match s.findMon id with
  | some (_, m) =>
    if (t.findMon id).isNone && !m.token && m.spec.scale.isNone && max m.spec.atk m.spec.dfn != 0 then
      t.missTiming.modifyPlayer who.other (·.heal (max m.spec.atk m.spec.dfn))
    else t
  | none => t

/-- 结算时再选卡、选做不做的效果的处理（`Effect.more`），`r` 是选好的（没有选的话什么都不做）：
* 从手卡选了 1 张（`More.toss`）：丢弃的话诱发「被丢弃时」的效果（被自己的效果丢弃）；
* 选了抽卡（`More.mayDraw`）；
* 苦涩的决断（`More.dupe`）：选的卡还在卡组的话；
* 选了场上的 1 张卡破坏（`More.wreck`；`x` 是效果的来源）：破坏了怪兽的话给与伤害（现在的攻击力）；选了手卡的话那张手卡
  送去墓地；`Touch.send` 的话不是破坏，是送去墓地；`Touch.scorch` 的话只给与对方那只怪兽现在的攻击力数值的伤害
  （`Touch.singe`：原本的攻击力）；`Touch.back` 的话回到持有者的手卡（`State.bounceAll`）；
* 攻击力（守备力）在某个数值以下的怪兽全部破坏（`More.raze`，没有要选的）；
* 把卡变成超量素材（`State.stack`）；选了超量素材（`.mats`）取除（`State.stripMats`）；
* 选了自己墓地的 1 张卡（`More.salvage`）：加入手卡；
* 选了卡组、手卡、自己墓地的 1 张魔法·陷阱卡（`More.lay`）：还在那里的话在自己场上盖放（`State.layOne`）；
* 选了卡组、手卡、自己墓地的 1 张卡（`More.load`）：还在那里的话放到自己的卡组最上面（`Player.stackTop`）；
* 选了顺序（`More.sort`）：卡组最上面的几张按这个顺序放回去（`Player.sortTop`）；
* 两个对象，处理的方法不同（`More.duo`）：前一半（`State.kick`） -/
def State.more (s : State) (who : Side) (m : More) (r : Option Ref) (x : Option Source := none) : State :=
  match m, r with
  | .toss f to, some (.discard hs) =>
    if (s.player who).tossOk f hs then
      (s.modifyPlayer who (·.toss to hs)).addPending
        (if to == .discard then discardFires who true false (pickIdxs hs (s.player who).hand) else [])
    else s
  | .mayDraw n, some _ => s.modifyPlayer who (·.draw n)
  | .dupe _, some (.card true c _) =>
    if (s.player who).deck.contains c then s.modifyPlayer who (·.dupe c) else s
  | .wreck _ _ _ .scorch .., some (.monster id) =>
    s.modifyPlayer who.other
      (·.damage (s.takes who.other (((s.findMon id).map fun p => s.atkOf p.1 p.2).getD 0)))
  | .wreck _ _ _ .singe .., some (.monster id) =>
    s.modifyPlayer who.other
      (·.damage (s.takes who.other (((s.findMon id).map fun p => s.origAtkOf p.1 p.2).getD 0)))
  | .wreck _ _ _ .atone .., some (.monster id) => s.atone who id x
  | .wreck _ _ _ .back .., some (.monster id) | .wreck _ _ _ .back .., some (.spellTrap id) =>
    s.bounceAll x [({}, id)]
  | .wreck _ _ _ .send .., some (.monster id) =>
    (s.removeMonsters .mine (s.breaks (killer true x) .mine (·.id == id)) false true).removeMonsters .opp
      (s.breaks (killer true x) .opp (·.id == id)) false true
  | .wreck _ _ _ .send .., some (.spellTrap id) =>
    (s.removeSpellTraps .mine (·.id == id) false true).removeSpellTraps .opp (·.id == id) false true
  | .wreck .., some (.discard hs) => s.modifyPlayer who (·.toss .send hs)
  | .wreck _ burn .., some (.monster id) =>
    let t := (s.removeMonsters .mine (s.breaks x .mine (·.id == id))).removeMonsters .opp (s.breaks x .opp (·.id == id))
    if burn && (t.findMon id).isNone then
      t.missTiming.modifyPlayer who.other
        (·.damage (t.takes who.other (((s.findMon id).map fun p => s.atkOf p.1 p.2).getD 0)))
    else t
  | .wreck .., some (.spellTrap id) => (s.removeSpellTraps .mine (·.id == id)).removeSpellTraps .opp (·.id == id)
  | .raze f n d, _ =>
    (s.removeMonsters who (s.breaks x who (s.razeHits who f n d who))).removeMonsters who.other
      (s.breaks x who.other (s.razeHits who f n d who.other))
  | .stack k, r => s.stack who k r x
  | .strip _, some (.mats a b _) => (s.stripMats .mine a).stripMats .opp b
  | .salvage _, some (.gy i c _) =>
    match (s.player who).grave[i]? with
    | some c' =>
      if c' == c then
        (s.modifyPlayer who fun p => { p with grave := p.grave.eraseIdx i }.takeBack [c.reset]).noteGrave who [i]
      else s
    | none => s
  | .lay z, some (.card true c _) =>
    if (s.player who).deck.contains c && !c.isMonster then
      (s.modifyPlayer who fun p => { p with deck := p.deck.erase c }).layOne who z.how c
    else s
  | .lay z, some (.card false c _) =>
    if (s.player who).hand.contains c && !c.isMonster then
      (s.modifyPlayer who fun p => { p with hand := p.hand.erase c }).layOne who z.how c
    else s
  | .lay z, some (.gy i c _) =>
    if z.grave && (s.player who).grave[i]? == some c then
      ((s.modifyPlayer who fun p => { p with grave := p.grave.eraseIdx i }).noteGrave who [i]).layOne who z.how c
    else s
  | .load _, some (.card true c _) =>
    if (s.player who).deck.contains c then
      s.modifyPlayer who fun p => { p with deck := p.deck.erase c }.stackTop [c]
    else s
  | .load _, some (.card false c _) =>
    if (s.player who).hand.contains c then
      s.modifyPlayer who fun p => { p with hand := p.hand.erase c }.stackTop [c]
    else s
  | .load z, some (.gy i c _) =>
    if z.grave && (s.player who).grave[i]? == some c then
      (s.modifyPlayer who fun p => { p with grave := p.grave.eraseIdx i }.stackTop [c]).noteGrave who [i]
    else s
  | .sort n foe need, some (.discard is) =>
    let side := if foe then who.other else who
    if (s.player side).sortOk n need is then s.modifyPlayer side (·.sortTop n is) else s
  | .duo d, some (.duo a b) => s.kick who d a b x
  -- `More.aim`：对对象什么都不做
  | _, _ => s

/-- 改变攻击对象的效果（`Redirect`）的处理：`r` 是记着的怪兽（这张卡自己、结算时选好的） -/
def State.redirectBy (s : State) (who : Side) (z : Redirect) (r : Option Ref) (x : Option Source) : State :=
  match z, r with
  | .direct burn, _ =>
    let foe := who.other
    if burn then
      -- 二重巴塞舞姿：攻击对象还在自己场上、攻击还能继续的话先给与伤害，给与了才变成直接攻击
      match s.battle with
      | some b =>
        match b.target.bind (s.player who).monster?, (s.player foe).monster? b.attacker with
        | some d, some a =>
          let n := s.takes foe (s.atkOf who d)
          if !b.stopped && s.attackable foe a && n != 0 then
            (s.modifyPlayer foe (·.damage n)).redirect none none
          else s
        | _, _ => s
      | none => s
    else s.redirect none none
  | .me, some (.monster id) => s.redirect x (some id)
  -- 地缚灵的引诱：结算时选好的（`State.choiceRef`；没有卡是直接攻击）。攻击的怪兽不受影响也照样变
  | .free, some (.cards _) => s.redirect none none
  | .free, some (.monster id) => s.redirect none (some id)
  | _, _ => s

/-- 把攻击的怪兽……（`Smite`）的处理：`r` 是记着的攻击怪兽（和攻击对象） -/
def State.smiteBy (s : State) (who : Side) (z : Smite) (r : Option Ref) (x : Option Source) : State :=
  match r with
  | some (.monster id) => s.smite who z id none x
  | some (.cards [a, d]) => s.smite who z a (some d) x
  | _ => s

/-- 这回合的保护（`WardFor`）：给自己场上的怪兽（之后上场的也有）；给自己场上现在有的怪兽；给对象 -/
def State.wardBy (s : State) (who : Side) (z : WardFor) (ws : List Ward) (r : Option Ref) (x : Option Source) : State :=
  match z, r with
  | .field f, _ => s.modifyPlayer who fun p => { p with shelters := p.shelters ++ ws.map (f, ·, x) }
  | .now f, _ =>
    s.updateMonsters who (s.reach x who (f.matches who who)) fun m => { m with wards := m.wards ++ ws }
  -- 给对象：还在场上就有（引擎天兵：先变成表侧守备表示，里侧表示的话翻开；ygopro 只看 `IsRelateToEffect`）
  | .one _ turn _ up, some (.monster id) =>
    let s := if turn then (s.flipTo .mine id .defense).flipTo .opp id .defense else s
    let g := fun (m : Monster) =>
      if up && !m.faceUp then m else { m with wards := m.wards ++ ws.map (Ward.signed who) }
    (s.updateMonster .mine id g).updateMonster .opp id g
  | _, _ => s

/-- 发动效果的怪兽自己（编号 `id`）可以多攻击（`Effect.strikes`）。「这回合可以攻击 2 次」：还表侧表示在场上的话记下
（`Monster.twice`；ygopro：`IsRelateToEffect`、`IsFaceup`；之后变成里侧表示的话消失）。**只再 1 次可以继续攻击**：它的下一次
攻击不看攻击次数（`State.encore`）；`foes` 的话它之后不能直接攻击（冥界浊龙 龙叹） -/
def State.strikesBy (s : State) (who : Side) (k : Strikes) (id : Nat) : State :=
  match k with
  | .twice =>
    let f := fun (m : Monster) => if m.faceUp then { m with twice := true } else m
    (s.updateMonster .mine id f).updateMonster .opp id f
  | .encore foes =>
    let f := fun (m : Monster) => { m with limit := if foes && m.limit == .free then .noDirect else m.limit }
    { s.updateMonster who id f with encore := some id }

/-- 攻击力、守备力变化（`Effect.pump`）给 `who` 一方发动的效果的对象 `m` 的变化，数值是 `k`。
结算时对象还要表侧表示；种族这些条件不再确认（和 ygopro 的脚本一样，只看 `IsRelateToEffect`、`IsFaceup`）。
禁忌的圣杯：效果也无效（`Pump.negate`）；奇异三叶草：这回合可以攻击 2 次（`Pump.twice`）。
奇异三叶草的脚本只看 `IsRelateToEffect`：对象变成里侧表示（还在场上）也可以攻击 2 次（幻奏的幻像不行，`Pump.anyTime`）。
扩散的波动：`Pump.wave` -/
def Monster.pumped (who : Side) (p : Pump) (k : Nat) (m : Monster) : Monster :=
  if m.faceUp then
    Monster.exempted who p.immune <| Monster.negateIf p.negate <|
      if p.up then
        Monster.ebbing { m with atkBonus := m.atkBonus + k, defBonus := m.defBonus + (if p.dfn then k else 0),
                                twice := m.twice || p.twice, wave := m.wave || p.wave } p.till k
          (if p.dfn then k else 0) false
      else
        { m with atkLoss := m.atkLoss + k, defLoss := m.defLoss + (if p.dfn then k else 0),
                 twice := m.twice || p.twice, wave := m.wave || p.wave }
  else if p.twice && !p.anyTime then { m with twice := true } else m

/-- 效果 `p` 结算之后这回合只有对象 `id` 能攻击吗。奇异三叶草「其他怪兽不能攻击宣言」（`Pump.solo`）：ygopro 在发动时
登记誓约（发动被无效的话去掉），对象在结算时不在了也还是不能攻击；这里在结算时记下对象的编号，对象不在了也记下。
扩散的波动（`Pump.wave`）：对象还表侧表示在自己场上的话才记下 -/
def State.pumpOnly (s : State) (who : Side) (p : Pump) (id : Nat) : Bool :=
  p.solo || (p.wave && ((s.player who).monster? id).any (·.faceUp))

/-- 攻击力、守备力变化（`Effect.pump`）的结算：场上编号为 `id` 的怪兽变化（`Monster.pumped`），
半反击（`Pump.half`）上升的数值在结算时算（`State.pumpBy`），别的怪兽不能攻击的话记下（`State.pumpOnly`） -/
def State.pumpAt (s : State) (who : Side) (p : Pump) (id : Nat) : State :=
  let f := Monster.pumped who p (s.pumpBy who p)
  let only := s.pumpOnly who p id
  ((s.updateMonster .mine id f).updateMonster .opp id f).modifyPlayer who fun q =>
    { q with attackOnly := if only then q.attackOnly ++ [id] else q.attackOnly }

/-- `side` 一方编号为 `id` 的怪兽的效果无效，去了墓地也还是无效（`Monster.dulled`、`State.felled`；`bar`：也不能发动） -/
def State.dull (s : State) (side : Side) (id : Nat) (bar : Bool) : State :=
  { s.updateMonster side id (·.dullBy bar) with felled := (id, bar) :: s.felled }

/-- **No.105 燃烧拳击手 流星之指套拳士**（`FoeDo.duel`）：战斗的 `who` 的怪兽（表侧表示）和对方的怪兽 `id` 都还在场上的话，
那只对方的怪兽效果无效，自己的怪兽不会被这次战斗破坏（`Attack.guards`），这次战斗的战斗伤害有变化 `t`（`State.tax`）；
不受来源是 `x` 的效果影响的怪兽没有对它的那一部分 -/
def State.duel (s : State) (who : Side) (x : Option Source) (t : Toll) (id : Nat) : State :=
  match s.battle, (s.fighter who).filter (·.faceUp) with
  | some b, some m =>
    if !(s.player who.other).monsters.any (·.id == id) then s else
    let s1 : State := if s.immune x who m then s else
      { s with battle := some { b with guards := m.id :: b.guards, tolls := b.tolls ++ [(who, t)] } }
    if (s.player who.other).monsters.any (fun d => s.reach x who.other (·.id == id) d) then
      (s1.updateMonster who.other id Monster.negate).dull who.other id false
    else s1
  | _, _ => s

/-- 对和发动的怪兽战斗的对方（`who` 的对方）怪兽 `id` 做 `k`（`Effect.foeDo`）：变成守备表示，或者表侧表示的话效果无效
（`Monster.negate`，离场之后也还是无效：`State.dull`），或者回到持有者的手卡、卡组（`FoeDo.back`；`self` 为真时发动的怪兽
还在战斗的话也一起），或者给与对方它现在的攻击力一半的伤害（`FoeDo.sting`）。
不受来源是 `x` 的效果影响的话什么也没有 -/
def State.foeDoes (s : State) (who : Side) (x : Option Source) (k : FoeDo) (id : Nat) : State :=
  match k with
  | .tire => s.reposAll { atk := true } who.other (s.reach x who.other (·.id == id))
  | .mute =>
    if (s.player who.other).monsters.any (fun m => s.reach x who.other (·.id == id) m && m.faceUp) then
      (s.updateMonster who.other id Monster.negate).dull who.other id false
    else s
  | .duel t => s.duel who x t id
  | .sting =>
    s.modifyPlayer who.other (·.damage (s.takes who.other
      ((((s.player who.other).monster? id).map fun m => s.atkOf who.other m / 2).getD 0)))
  | .back to self hid =>
    s.bounceAll x ((id :: if self then ((s.fighter who).map (·.id)).toList else []).map fun i =>
      ({ faceUp := !hid }, i)) to

/-- **蓄积硫酸的落穴**（`PosMap.acid`）：怪兽 `id` 变成表侧守备表示（已经是的话什么都不做），那之后守备力在 `n` 以下的话
破坏，不然变回里侧守备表示。它的反转效果诱发（`State.flipTo`），但是破坏了、变回里侧表示了就不能发动（`State.monGone`） -/
def State.acid (s : State) (n id : Nat) (x : Option Source) : State :=
  match s.findMon id with
  | some (side, m) =>
    if m.pos == .defense || m.spec.isLink then s else
    let t := s.flipTo side id .defense
    if (t.findMon id).any fun q => decide (t.defOf side q.2 ≤ n) then
      t.missTiming.removeMonsters side (t.breaks x side (·.id == id))
    else t.hideOne false id
  | none => s

/-- `who` 一方的效果结算。`r` 是发动时记住的对象；对象已经不在了的话，对它的处理不进行。
`x` 是效果的来源（`Link.source`）：不会被它破坏的怪兽留在场上（`State.breaks`），对怪兽全部做什么的时候不受它影响的
怪兽除外（`State.reach`；只对一只怪兽的在 `State.resolveOn` 里看）；`none` 时不看这样的保护
（场上没有保护、也不是灵使这样只要自己在场上才得到控制权的话一样，`State.resolve_unwarded`）。
（「无效发动」在 `State.resolveLink` 里处理。） -/
def State.resolve (s : State) (who : Side) (e : Effect) (r : Option Ref) (x : Option Source := none) : State :=
  let foe := who.other
  match e, r with
  | .draw n, _ => s.modifyPlayer who (·.draw n)
  | .gainLP n, _ => s.modifyPlayer who (·.heal n)
  -- 基本分直接变成某个数（`Duel.SetLP`），然后抽卡（英豪礼物、对活路的希望）
  | .lp k, _ =>
    let a := (s.player who).lp
    let b := (s.player foe).lp
    ((s.modifyPlayer who fun p => { p with lp := k.mine a b }).modifyPlayer foe fun p => { p with lp := k.opp a b })
      |>.modifyPlayer who (·.draw (k.draws a b))
  | .damage a b, _ => (s.modifyPlayer foe (·.damage (s.takes foe a))).modifyPlayer who (·.damage (s.takes who b true))
  | .tally n t gain, _ =>
    if gain then s.modifyPlayer who (·.heal (n * s.tally who t))
    else s.modifyPlayer foe (·.damage (s.takes foe (n * s.tally who t)))
  -- 子机猎手：战斗破坏之后的窗口记着的、被破坏送去墓地的自己的怪兽的数值（`State.lostValue`）
  | .lost st gain, _ =>
    if gain then s.modifyPlayer who (·.heal (s.lostValue who st))
    else s.modifyPlayer foe (·.damage (s.takes foe (s.lostValue who st)))
  | .destroyMonsters mine opp f burn grave, r =>
    let t := if mine then s.removeMonsters who (s.breaks x who (f.hits who who r)) else s
    let t := if opp then t.removeMonsters foe (s.breaks x foe (f.hits who foe r)) else t
    -- 之后按破坏的怪兽数给与伤害（ygopro：`Duel.Destroy` 的返回值；冰晶数送去墓地的，`GetOperatedGroup`）
    if burn == 0 then t
    else t.modifyPlayer foe (·.damage (t.takes foe (burn * s.destroyCount who mine opp f grave x)))
  | .pump p, some (.monster id) => s.pumpAt who p id
  | .grow g, some (.monster id) =>
    -- 发动这个效果的怪兽自己（`TrigEffect.selfRef`）：还表侧表示在场上才变化；数值在变化之前算好（`State.growBy`）
    let k := s.growBy who g
    let f := fun (m : Monster) => if m.faceUp then Monster.exempted who g.immune (m.grown g k) else m
    (s.updateMonster .mine id f).updateMonster .opp id f
  | .raise r, _ =>
    -- 数值在变化之前算好（`State.raiseBy`）；只对结算时在场上的怪兽有效
    let k := s.raiseBy who r
    let f := Monster.raisedBy who r k
    let t := if r.mine then s.updateMonsters who (s.reach x who (s.raiseHits who r who)) f else s
    if r.opp then t.updateMonsters foe (s.reach x foe (s.raiseHits who r foe)) f else t
  | .setStat z, r => s.applySet who z r x
  | .toFaceDown h, r => s.hideBy who h r x
  | .strikes k, some (.monster id) => s.strikesBy who k id
  | .turnSet again, some (.monster id) =>
    -- 发动这个效果的怪兽自己（`IgnEffect.selfRef`）：还表侧表示在场上的话变成里侧守备表示
    -- （ygopro：`IsRelateToEffect`、`IsFaceup`）；和月之书一样，只是「1 回合 1 次」不重置
    let s := (s.updateFirst .mine id (Monster.turnSet · again)).updateFirst .opp id (Monster.turnSet · again)
    let eq := fun (c : SetCard) => c.card.kind.isEquip && c.attachedTo [id]
    (s.removeSpellTraps .mine eq).removeSpellTraps .opp eq
  | .selfPos p stop, some (.monster id) =>
    -- 发动这个效果的怪兽自己（`TrigEffect.selfRef`）：还在场上、`p` 改变它的话改变表示形式；`stop` 的话那样做了才无效那次攻击
    let t := (s.reposAt p .mine id).reposAt p .opp id
    if stop && (s.findMon id).any (p.moves ·.2) then t.cancelAttack else t
  | .toAttack, some (.monster id) => s.flipTo foe id .attack
  | .rouse, some (.cards ids) =>
    -- 发动时记下的二重怪兽里，还在自己场上、表侧表示、没有再度召唤、不是不受影响的（力量解放的 `filter2`）
    (ids.take 7).foldl (fun t id => t.updateFirst who id fun m =>
      m.wake (m.faceUp && !s.immune x who m)) s
  | .positions mine opp p, _ =>
    let t := if mine then s.reposAll p who (s.reach x who (s.posHits p)) else s
    if opp then t.reposAll p foe (s.reach x foe (s.posHits p)) else t
  | .repos _ _ p, some (.monster id) =>
    match p.acid with
    | some n => s.acid n id x
    | none => (s.reposAt p .mine id).reposAt p .opp id
  | .reborn _ _ dfn neg _ lim wake down out _, some (.grave side i c z) =>
    -- 发动之后先结算的环让墓地的卡离开了的话，对象的位置变了（`graveIdx`）
    match graveIdx side s.graveOut i with
    | some i =>
      match (s.player side).grave[i]?, c.kind with
      | some c', .monster spec =>
        if c' == c && placeOk who (s.player who).monsters (s.player who.other).monsters c.isLink false z &&
            s.maySpecial who c .effect then
          -- 效果无效的话「特殊召唤成功时」的效果也不诱发（`Monster.negate` 去掉了它）
          let m : Monster := Monster.negateIf neg <| Monster.wake (w := wake) <| Monster.doze
            { id := s.nextId, name := c.name, spec, series := c.series, summoned := true,
              foreign := side != who, zone := z,
              pos := if dfn then (if down then .faceDown else .defense) else .attack, limit := lim,
              outcast := out, sp := some .grave }
          (({ (s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i }).modifyPlayer who
              fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .effect⟩] }
            with nextId := s.nextId + 1 } : State).noteGrave side [i]).addPending (m.spFires who)
        else s
      | _, _ => s
    | none => s
  | .reborn _ _ dfn neg _ lim wake down out _, some (.banished side i c z) =>
    -- 和墓地一样（`State.banOut` 换算位置），只是从除外状态特殊召唤
    match graveIdx side s.banOut i with
    | some i =>
      match (s.player side).banished[i]?, c.kind with
      | some c', .monster spec =>
        if c' == c && placeOk who (s.player who).monsters (s.player who.other).monsters c.isLink false z &&
            s.maySpecial who c .effect then
          let m : Monster := Monster.negateIf neg <| Monster.wake (w := wake) <| Monster.doze
            { id := s.nextId, name := c.name, spec, series := c.series, summoned := true,
              foreign := side != who, zone := z,
              pos := if dfn then (if down then .faceDown else .defense) else .attack, limit := lim,
              outcast := out, sp := some .banished }
          (({ (s.modifyPlayer side fun p => { p with banished := p.banished.eraseIdx i }).modifyPlayer who
              fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .effect⟩] }
            with nextId := s.nextId + 1 } : State).noteBan side [i]).addPending (m.spFires who)
        else s
      | _, _ => s
    | none => s
  | .destroySpellTraps mine opp, _ =>
    let s := if mine then s.removeSpellTraps who (fun _ => true) else s
    if opp then s.removeSpellTraps foe (fun _ => true) else s
  | .sweep w, r =>
    match w.back with
    | some to => s.sweepBack who w r to x
    | none =>
      -- 先数要破坏的魔法与陷阱区的卡（狮鹫的羽毛扫：`Duel.Destroy` 返回的张数）
      let n := w.count s who
      let y := if w.rule then none else killer (w.send || w.ban) x
      let t := (((s.removeMonsters who (s.breaks y who (w.strikes r true)) w.ban w.send).removeMonsters foe
        (s.breaks y foe (w.strikes r false)) w.ban w.send).removeSpellTraps who (w.hits true) w.ban
          w.send).removeSpellTraps foe (w.hits false) w.ban w.send
      let t := if w.rule then t.ruled s.losses.length else t
      -- 「破坏，然后回复」：破坏不是最后发生的事
      if w.gain * n = 0 then t else t.missTiming.modifyPlayer who (·.heal (w.gain * n))
  | .bounceSets mine opp, _ =>
    let s := if mine then s.bounceSets who else s
    if opp then s.bounceSets foe else s
  | .removeSpellTrap banish, some (.spellTrap id) =>
    (s.removeSpellTraps .mine (·.id == id) banish).removeSpellTraps .opp (·.id == id) banish
  | .massRemoval attackPos banish _ burn, _ =>
    let hit := s.breaks (killer banish x) foe fun m => (m.pos == .attack) == attackPos
    -- 业炎防护罩 -火焰之力-：破坏的怪兽的原本攻击力合计的一半。0 的话 ygopro 的 `Duel.Damage` 什么都不做
    -- （不是「破坏，然后给与伤害」），不为 0 的话破坏不是最后发生的事。对方受到的是自己真的受到的数值（自己受到的伤害变成 0
    -- 的话对方也没有伤害；ygopro 用 `Duel.Damage` 的返回值）
    let hurt := (((s.player foe).monsters.filter hit).map (·.spec.atk)).sum / 2
    let s := s.removeMonsters foe hit banish
    let dam := s.takes who hurt true
    if burn && dam != 0 then
      let s := s.missTiming.modifyPlayer who (·.damage dam)
      if (s.player who).lp != 0 then s.modifyPlayer foe (·.damage (s.takes foe dam)) else s
    else s
  | .removeAttacker banish burn aim, some (.monster id) =>
    -- 炸裂装甲、次元幽闭：这次攻击已经停止（`Attack.stopped`）、已经无效了的话什么都不做（ygopro 的
    -- `STATUS_ATTACK_CANCELED`、`Card.IsAttackable`）；毒蝎的陷阱（不取对象）不看
    if aim && !s.battle.any (fun b => b.attacker == id && !b.stopped) then s else
    -- 连锁途中控制权变成了自己的话也一样（ygopro 的脚本不看控制者）
    let at' := if ((s.player foe).monster? id).isSome then foe else who
    match (s.player at').monster? id with
    | some m =>
      if s.spares (killer banish x) at' m then s
      else
        let s := s.removeMonsters at' (·.id == id) banish
        -- 「破坏，然后给与伤害」：破坏不是最后发生的事
        (if burn == 0 then s else s.missTiming).modifyPlayer foe (·.damage (s.takes foe burn))
    | none => s
  | .negateAttack endBattle reward _, some (.monster id) =>
    match s.battle with
    | some b =>
      -- 攻击的怪兽离场了，或者现在不能进行攻击（`State.attackable`：变成了里侧表示……）的话，什么都不做；控制权变成了自己的话
      -- 照样无效（ygopro 的 `Duel.NegateAttack` 不看控制者）
      let at' := if ((s.player foe).monster? id).isSome then foe else who
      -- 同一条连锁里已经马上进行了伤害计算（`Lure.now`）的话也什么都不做（ygopro 的 `effect_damage_step`）
      if b.attacker == id && b.step == .declared && ((s.player at').monster? id).any (s.attackable at') then
        let atk := (((s.player at').monster? id).map (s.atkOf at')).getD 0
        let s := if endBattle then (s.dropAttack b).endBattlePhase else s.dropAttack b
        match reward with
        | .none => s
        | .damage => s.modifyPlayer foe (·.damage (s.takes foe atk))
        | .heal => s.modifyPlayer who (·.heal atk)
        | .tally n t => s.modifyPlayer foe (·.damage (s.takes foe (n * s.tally who t)))
        | .half => s.modifyPlayer foe (·.damage (s.takes foe (atk / 2)))
        | .rank n => s.rankUp who (x.bind Source.id) id n
      else s
    | none => s
  | .redirect z, r => s.redirectBy who z r x
  | .smite z, r => s.smiteBy who z r x
  | .destroySummoned k banish _, some (.cards ids) =>
    -- 落穴、奈落的落穴结算时再看一次：还表侧表示、攻击力还够（落穴的结算是
    -- `tc:IsFaceup() and tc:IsRelateToEffect(e) and tc:GetAttack()>=1000`）
    -- 连锁途中控制权变成了自己的也一样（脚本不看控制者）
    let g := fun (w : Side) => s.breaks x w fun m => ids.contains m.id && m.faceUp && decide (k ≤ s.atkOf w m)
    let t := s.removeMonsters foe (g foe) banish
    if (s.player who).monsters.any (g who) then t.removeMonsters who (g who) banish else t
  | .destroyFoe pos f, some (.monster id) =>
    -- 结算时还在对方场上（ygopro 的 `IsRelateToBattle`）、表示形式和条件还满足的话破坏
    s.removeMonsters foe (s.breaks x foe fun m => m.id == id && pos.contains m.pos && f.matches who foe m)
  | .banishFoe _, some (.cards ids) =>
    -- 发动时记住的怪兽里还在场上的除外（ygopro 的 `IsRelateToBattle`）
    (s.removeMonsters .mine (s.breaks (killer true x) .mine fun m => ids.contains m.id) true).removeMonsters .opp
      (s.breaks (killer true x) .opp fun m => ids.contains m.id) true
  | .foeDo k, some (.monster id) => s.foeDoes who x k id
  | .destroyTop _, some (.monster id) =>
    -- 几只相同时结算时选好的那只（`State.choiceRef`）
    (s.removeMonsters .mine (s.breaks x .mine (·.id == id))).removeMonsters .opp (s.breaks x .opp (·.id == id))
  | .destroyTop t, none =>
    -- 最高的只有 1 只：破坏它（没有候选的话什么都不做）
    (s.removeMonsters .mine (s.breaks x .mine (s.isTop who t .mine))).removeMonsters .opp
      (s.breaks x .opp (s.isTop who t .opp))
  | .noAttacks over, _ => if over then s.endBattle else s.modifyPlayer foe fun p => { p with cannotAttack := true }
  | .gag mine opp g, _ =>
    (s.modifyPlayer who (·.silence (if mine then [g] else []))).modifyPlayer foe (·.silence (if opp then [g] else []))
  | .waboku, _ => s.modifyPlayer who fun p =>
    { p with noBattleDamage := true, battleProtected := true, protectors := p.protectors ++ x.toList }
  | .noBattleDamage, _ =>
    match s.battle with
    | some b => { s with battle := some (b.becalm who) }
    | none => s
  | .shieldDraw n, _ =>
    -- 护卫防壁：ygopro 先登记「不受战斗伤害」再抽卡
    (match s.battle with
     | some b => { s with battle := some (b.becalm who) }
     | none => s).modifyPlayer who (·.draw n)
  | .destroyMonster f b, some (.monster id) =>
    -- 表示形式、怪兽的种类的条件结算时再看一次（`MonsterFilter.stillOk`）
    let g := fun (w : Side) => s.breaks (killer b x) w fun m => m.id == id && f.stillOk m
    (s.removeMonsters .mine (g .mine) b).removeMonsters .opp (g .opp) b
  | .sendMonster h, some (.monster id) => s.sendOff who h id x
  | .sendMonster h, some (.cards [t, id]) => s.sendBy who h t id x
  | .foeKeep _ drop, some (.monster id) => s.removeMonsters foe (fun m => (m.id == id) == drop) false true
  | .destroyCard f b n q, some (.monster id) =>
    -- 结算时还要是对象的条件里的表示形式（盖放的卡被翻开了的话不破坏）；破坏了的话抽 `n` 张
    let g := fun (w : Side) => s.breaks (killer b x) w fun m =>
      m.id == id && (if m.faceUp then f.faceUp else f.faceDown)
    let t := (s.removeMonsters .mine (g .mine) b).removeMonsters .opp (g .opp) b
    State.burnIf (if n != 0 && ((s.player .mine).monsters.any (g .mine) || (s.player .opp).monsters.any (g .opp)) then
      t.modifyPlayer who (·.draw n)
    else t) foe q (((s.player .mine).monsters.filter (g .mine) ++ (s.player .opp).monsters.filter (g .opp)).filterMap
      fun m => if m.token then none else some m.toCard)
  | .destroyCard f b n q, some (.spellTrap id) =>
    let g := fun (c : SetCard) => c.id == id && (if c.faceUp then f.faceUp else f.faceDown)
    let t := (s.removeSpellTraps .mine g b).removeSpellTraps .opp g b
    State.burnIf (if n != 0 && ((s.player .mine).spellTraps.any g || (s.player .opp).spellTraps.any g) then
      t.modifyPlayer who (·.draw n)
    else t) foe q (((s.player .mine).spellTraps.filter g ++ (s.player .opp).spellTraps.filter g).map (·.card))
  | .destroyCards fs _, some (.cards ids) =>
    -- 还在场上、还是对象的条件里的那种卡、那种表示形式的对象一起破坏；`peek` 的话确认是不是那种卡
    let ok := fun (id : Nat) (mon up : Bool) => (s.pairs fs ids).any fun (f, j) =>
      j == id && (if mon then f.monsters else f.spellTraps) && (if up then f.faceUp else f.faceDown)
    let g := fun (w : Side) => s.breaks x w fun m => ok m.id true m.faceUp
    let h := fun (c : SetCard) => ok c.id false c.faceUp && fs.all fun f => !f.peek || f.fits c.card
    (((s.removeMonsters .mine (g .mine)).removeMonsters .opp (g .opp)).removeSpellTraps .mine h).removeSpellTraps .opp h
  | .bounceCards fs _ to, some (.cards ids) => s.bounceAll x (s.pairs fs ids) to
  | .bounce f to, some (.monster id) =>
    -- 结算时还要是对象的条件里的表示形式；只让一张卡回到手卡（场上的卡编号各不相同）
    let g := fun (m : Monster) => m.id == id && f.monsters && (if m.faceUp then f.faceUp else f.faceDown)
    match (s.player .mine).monsters.find? g, (s.player .opp).monsters.find? g with
    | some m, _ => s.bounceMonster .mine m to
    | none, some m => s.bounceMonster .opp m to
    | none, none => s
  | .bounce f to, some (.spellTrap id) =>
    let g := fun (c : SetCard) => c.id == id && f.spellTraps && (if c.faceUp then f.faceUp else f.faceDown)
    match (s.player .mine).spellTraps.find? g, (s.player .opp).spellTraps.find? g with
    | some c, _ => s.bounceSpellTrap .mine c to
    | none, some c => s.bounceSpellTrap .opp c to
    | none, none => s
  | .summonCard src _ pos, some (.card fromDeck c d) =>
    let p := s.player who
    match c.kind with
    | .monster spec =>
      if (if fromDeck then p.deck else p.hand).contains c && decide (mainCount p.monsters < maxMonsters) then
        let m : Monster := Monster.negateIf src.negate <| Monster.doze
          { id := s.nextId, name := c.name, spec, series := c.series, pos := src.posOf pos d,
            summoned := true, limit := src.limit, outcast := src.out, improper := src.ritual && !c.proper,
            immunes := (src.immune.map (who, ·)).toList, sp := some (if fromDeck then .deck else .hand) }
        ({ s.modifyPlayer who (fun p =>
            if fromDeck then
              { p with deck := p.deck.erase c, monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .effect⟩] }
            else { p with hand := p.hand.erase c, monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .effect⟩] })
          with nextId := s.nextId + 1 } : State).addPending (m.spFires who)
      else s
    | _ => s
  | .summonCard src _ pos, some (.gy i c d) =>
    let p := s.player who
    match p.grave[i]?, c.kind with
    | some c', .monster spec =>
      if src.fromGrave && c' == c && decide (mainCount p.monsters < maxMonsters) then
        let m : Monster := Monster.negateIf src.negate <| Monster.doze
          { id := s.nextId, name := c.name, spec, series := c.series, pos := src.posOf pos d,
            summoned := true, limit := src.limit, outcast := src.out, improper := src.ritual && !c.proper,
            immunes := (src.immune.map (who, ·)).toList, sp := some .grave }
        (({ s.modifyPlayer who (fun p =>
            { p with grave := p.grave.eraseIdx i, monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .effect⟩] })
          with nextId := s.nextId + 1 } : State).noteGrave who [i]).addPending (m.spFires who)
      else s
    | _, _ => s
  | .search _ lock _, some (.card true c _) =>
    if (s.player who).deck.contains c then
      s.modifyPlayer who fun p =>
        { p with deck := p.deck.erase c, hand := p.hand ++ [c],
                 locked := if lock then p.locked ++ [c.name] else p.locked }
    else s
  | .dump _, some (.card true c _) =>
    if (s.player who).deck.contains c then
      s.modifyPlayer who fun p => { p with deck := p.deck.erase c, grave := p.grave ++ [c] }
    else s
  -- 墓地的卡加在后面，连锁上以墓地的卡为对象的环的位置不变
  | .mill mine opp _, _ => (s.modifyPlayer who (·.mill mine)).modifyPlayer foe (·.mill opp)
  -- 任意数量特殊召唤：先给与对方伤害、回复基本分（巨型病毒、迅捷鼯鼠），然后特殊召唤选好的卡（结算时还要合法，
  -- `State.swarmOk`；没有选的话不特殊召唤），之后自己受到特殊召唤的只数 × `hurt` 的伤害（D少年组）
  | .swarm w, some (.many ps) =>
    let t := (s.modifyPlayer foe (·.damage (s.takes foe w.burn))).modifyPlayer who (·.heal w.heal)
    if t.swarmOk who w ps then
      (t.swarmIn who w ps).modifyPlayer who (·.damage (t.takes who (w.hurt * ps.length) true))
    else t
  | .swarm w, _ => (s.modifyPlayer foe (·.damage (s.takes foe w.burn))).modifyPlayer who (·.heal w.heal)
  -- 分断之壁：数在攻击力下降之前（`Duel.GetFieldGroupCount`），结算时在场上的怪兽
  | .weaken n atkPos per, _ =>
    let k := n * (per.map (s.tally who)).getD 1
    s.updateMonsters foe (s.reach x foe fun m => m.faceUp && (!atkPos || m.pos == .attack))
      fun m => { m with atkLoss := m.atkLoss + k }
  | .search f lock g, some (.gy i c _) =>
    match (s.player who).grave[i]? with
    | some c' =>
      if g && c' == c && (c.isMonster || f.sort != .monster) then
        (s.modifyPlayer who fun p =>
            { p with grave := p.grave.eraseIdx i,
                     locked := if lock then p.locked ++ [c.name] else p.locked }.takeBack [c.reset]).noteGrave who [i]
      else s
    | none => s
  | .recover f _, some (.grave side i c _) =>
    match graveIdx side s.graveOut i with
    | some i =>
      match (s.player who).grave[i]? with
      | some c' =>
        if side == who && c' == c && f.takes c.lying then
          (s.modifyPlayer who fun p => { p with grave := p.grave.eraseIdx i }.takeBack [c.reset]).noteGrave side [i]
        else s
      | none => s
    | none => s
  | .recover f _, some (.banished side i c _) =>
    -- 和墓地一样（`State.banOut` 换算位置），只是从除外状态加入手卡
    match graveIdx side s.banOut i with
    | some i =>
      match (s.player who).banished[i]? with
      | some c' =>
        if side == who && c' == c && f.takes c then
          (s.modifyPlayer who fun p => { p with banished := p.banished.eraseIdx i }.takeBack [c.reset]).noteBan side [i]
        else s
      | none => s
    | none => s
  | .banishGrave _, some (.grave side i c _) =>
    -- 发动之后先结算的环让墓地的卡离开了的话，对象的位置变了（`graveIdx`）
    match graveIdx side s.graveOut i with
    | some i =>
      match (s.player side).grave[i]? with
      | some c' =>
        if side == foe && c' == c then
          (s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i, banished := p.banished ++ [c] }).noteGrave
            side [i]
        else s
      | none => s
    | none => s
  -- 双方墓地的几张卡：还在墓地里的一起除外（加入手卡、回到卡组）
  | .graves g, some (.graves xs ys) => s.workGraves who g xs ys
  | .zeroAttacker, some (.monster id) =>
    match s.battle with
    | some b =>
      if b.attacker == id then
        { s with battle := some { b with zeroAtk := some (((s.me.monster? id).map (s.atkOf .mine)).getD 0) } }
      else s
    | none => s
  | .fusion f h, some (.fusion i hs fs d z xs) =>
    if s.fusionOk who f h i hs fs xs z then
      match (s.player who).extra[i]? with
      | some c =>
        match c.kind with
        | .monster spec =>
          -- 素材离开（`State.melt`），然后融合召唤：素材的「……时，可以……」的效果错过时点
          let s2 := s.melt who h i hs fs xs
          let m := s.newFusion who c spec h.lim d z hs fs xs
          ({ s2.modifyPlayer who fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .fusion⟩] }
            with nextId := s.nextId + 1 } : State).addPending (m.fires who (.specialSummon .fusion))
        | _ => s
      | none => s
    else s
  -- 从额外卡组特殊召唤（简易融合、电子革命、星光大道；升阶魔法是 `State.riseOver`）；不当作融合召唤的话不算正规召唤过
  -- （必须用这张卡特殊召唤的怪兽算，`MonsterSpec.only`：假面变化）
  | .fromExtra f k, some (.fusion i _ _ d z _) =>
    if s.callOk who f k i z then
      match (s.player who).extra[i]? with
      | some c =>
        match c.kind with
        | .monster spec =>
          match s.callBase who k with
          | some x => s.riseOver who x i c spec d z
          | none =>
            let m : Monster := Monster.negateIf k.negate
              { id := s.nextId, name := c.name, spec, series := c.series, summoned := true, zone := z,
                pos := if d then .defense else .attack, limit := k.lim, improper := !(k.fus || spec.only.isSome),
                sp := some .extra }
            let s1 := s.modifyPlayer who fun p => { p with extra := p.extra.eraseIdx i }
            ({ s1.modifyPlayer who fun p =>
                { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, k.how⟩] }
              with nextId := s.nextId + 1 } : State).addPending (m.fires who (.specialSummon k.how))
        | _ => s
      | none => s
    else s
  | .ritual f e h, some (.ritual i hs fs d x xs) =>
    if s.ritualOk who f e i hs fs h x xs then
      match s.riteCard who x i with
      | some c =>
        match c.kind with
        | .monster spec =>
          -- 解放手卡、场上的怪兽（送去墓地；「从场上送去墓地时」的效果诱发），别的地方的素材离开，然后仪式召唤：
          -- 解放的怪兽的「……时，可以……」的效果错过时点
          let s2 := (s.riteToll who h spec).melt who h.melt i hs fs xs x .released
          let m : Monster := { id := s.nextId, name := c.name, spec, series := c.series,
                               pos := if d then .defense else .attack, summoned := true, sp := some x.birth }
          ({ s2.modifyPlayer who fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .ritual⟩] }
            with nextId := s.nextId + 1 } : State).addPending (m.fires who (.specialSummon .ritual))
        | _ => s
      | none => s
    else s
  | .refill, some (.refill gs us) =>
    if (s.player who).refillOk gs us && !(s.player who).refilled then
      (s.modifyPlayer who (·.refill gs us)).noteGrave who gs
    else s
  | .control f h, some (.take id z) =>
    -- 从谁那里到谁那里（`TakeHow.give`：自己的交给对方）
    let old := if h.how == .give then who else foe
    match (s.player old).monster? id with
    | some m =>
      -- 结算时还要在那一方场上；`Take.again` 的话还要满足条件，灵使的话这张卡还要表侧表示在场上
      if (!h.again || (f.matches who old m && s.takeIf old m h.only)) &&
          (h.how != .hold || (x.bind Source.id).any s.isUp) then
        (s.handOver old.other id (some z)).updateMonster old.other id (h.mark old.other old (x.bind Source.id))
      else s
    | none => s
  | .controlAll f, _ =>
    -- 不取对象：不受影响的（`State.reach`）除外
    s.handAll who (Take.mark {} who foe none)
      (((s.player foe).monsters.filter fun m => s.reach x foe (f.matches who foe) m && !m.steady).map Monster.id)
  | .giveSelf, some (.monster id) =>
    -- 这张卡还表侧表示在自己场上的话
    if ((s.player who).monster? id).any (·.faceUp) then
      (s.handOver foe id none).updateMonster foe id (Take.mark {} foe who none)
    else s
  | .swap _ _ up stuck, some (.swap a z b w) => s.swapPair a z b w up stuck x
  | .cede _ _ stuck, some (.swap a z b w) => s.swapPair a z b w false stuck x
  | .swapSelf, some (.swap a z b w) => s.swapPair a z b w false false x
  | .swapAll, _ => s.swapAll x
  | .returnAll, _ => s.returnAll x
  | .direct, some (.monster id) =>
    -- 发动的怪兽自己（在哪一方都行），还表侧表示的话
    let g := fun (m : Monster) => if m.faceUp then { m with direct := true } else m
    (s.updateMonster .mine id g).updateMonster .opp id g
  | .tokens t n opp, _ =>
    -- 结算时还要放得下、能特殊召唤；不满足的话一只都不特殊召唤
    if s.tokensOk who t n opp then s.addTokens who (if opp then foe else who) (t.now s who) n else s
  | .drawDiscard n m, some (.discard hs) =>
    -- 丢弃的卡的「被丢弃时」的效果诱发（被自己的效果丢弃）
    if (s.player who).discardOk n m hs then
      (s.modifyPlayer who (·.drawDiscard n hs)).addPending
        (discardFires who true false (pickIdxs hs ((s.player who).draw n).hand))
    else s.modifyPlayer who (·.draw n)
  -- 没有选（卡组不足 `n` 张：抽完为止，不丢弃）
  | .drawDiscard n _, _ => s.modifyPlayer who (·.draw n)
  | .drawBanish n f, r => s.drawBanish who n f r
  | .more m, r => s.more who m r x
  | .swear o, _ => s.modifyPlayer who (·.swearOath o)
  | .draws mine opp gain, _ =>
    let t := (s.modifyPlayer who (·.draw mine)).modifyPlayer foe (·.draw opp)
    -- 自己抽到了卡的话对方回复（ygopro：`if Duel.Draw(p,d,REASON_EFFECT)>0 then ... Recover`）
    if mine != 0 && (s.player who).deck.length != 0 then t.modifyPlayer foe (·.heal gain) else t
  | .drawTo n _, _ => s.modifyPlayer who fun p => p.draw (n - p.hand.length)
  | .foeDump _ _, some (.card true c _) =>
    if (s.player foe).deck.contains c then
      s.modifyPlayer foe fun p => { p with deck := p.deck.erase c, grave := p.grave ++ [c] }
    else s
  | .foeDiscard, some (.card false c _) =>
    -- 丢弃的卡的「被丢弃时」的效果诱发（被对方的效果丢弃）
    if (s.player foe).hand.contains c then
      (s.modifyPlayer foe fun p => { p with hand := p.hand.erase c, grave := p.grave ++ [c] }).addPending
        (discardFires foe true true [c])
    else s
  | .foeReset n, _ =>
    if (s.player foe).hand.isEmpty then s
    else (s.modifyPlayer foe (·.handReset (some n))).addPending (discardFires foe true true (s.player foe).hand)
  | .dealt d gs, some (.discard hs) =>
    -- 先选的一方选了 `gs`，另一方选了 `hs`；丢弃的话，发动的一方的卡是被自己的效果丢弃，另一方的是被对方的效果丢弃
    let a := d.lead who
    let b := a.other
    if (s.player a).dealOk d gs && (s.player b).dealOk d hs then
      ((s.modifyPlayer a (·.deal d gs)).modifyPlayer b (·.deal d hs)).addPending
        (if d.discard then discardFires a true (a != who) (pickIdxs gs ((s.player a).draw d.first).hand) ++
          discardFires b true (b != who) (pickIdxs hs ((s.player b).draw d.first).hand) else [])
    else s
  | .handReset n, _ =>
    -- 双方丢弃的卡的「被丢弃时」的效果诱发（对方的卡是被对方的效果丢弃的）
    ((s.modifyPlayer who (·.handReset n)).modifyPlayer foe (·.handReset n)).addPending
      (discardFires who true false (s.player who).hand ++ discardFires foe true true (s.player foe).hand)
  | .negateSummon f fate, none =>
    match s.window with
    | some (.summoning ids kind _ _) => s.negateSummon who ids (kind == .flip || kind == .again) f fate
    | _ => s
  | .ward f ws, r => s.wardBy who f ws r x
  -- 这回合自己不受伤害（`Relief`）；`r` 记着发动的怪兽自己（`TrigEffect.selfRef`、`Effect.quickRef`）
  | .relief z, r =>
    let on := match r with
      | some (.monster id) => s.findMon id |>.any (·.2.faceUp)
      | _ => false
    if z.dfn != 0 && !on then s else
    let s := (s.modifyPlayer who (·.relieve z x)).tax who z.now
    match r with
    | some (.monster id) => (s.updateMonster .mine id (·.relieved z)).updateMonster .opp id (·.relieved z)
    | _ => s
  -- 还盖放着的对象不能发动：这回合（记在它们上面），或者这只怪兽表侧表示在场上的时候（记在怪兽上）；
  -- 留在场上的魔法陷阱卡记在它自己上面（`State.settle`）
  | .jam _ hold, some (.cards ids) =>
    if hold then
      match x.bind (·.id) with
      | some id =>
        let js := ids.filter s.setThere
        let g := fun (m : Monster) => if m.faceUp then { m with jams := m.jams ++ js } else m
        (s.updateMonster .mine id g).updateMonster .opp id g
      | none => s
    else (s.modifyPlayer .mine (·.jamSets ids)).modifyPlayer .opp (·.jamSets ids)
  -- 对象还表侧表示在场上的话，给与对方它的原本攻击力一半（全部）的伤害，或者自己回复它的攻击力那么多
  | .halfHurt _ whole heal, some (.monster id) =>
    match s.findMon id with
    | some (side, m) =>
      if m.faceUp then
        if heal then s.modifyPlayer who (·.heal (s.atkOf side m)) else
          s.modifyPlayer foe (·.damage (s.takes foe (s.origAtkOf side m / if whole then 1 else 2)))
      else s
    | none => s
  | _, _ => s

/-- 效果 `e` 只对一只怪兽做什么的话（`r` 是这一环记着的）是哪一只（编号）：对它不受影响的怪兽什么都不做
（`State.resolveOn`）。破坏、除外不在这里：`State.breaks` 已经看了 -/
def Effect.soleMon (e : Effect) (r : Option Ref) : Option Nat :=
  match e, r with
  | .toFaceDown h, some (.monster id) => if h.who.single then some id else none
  | .pump _, some (.monster id) | .setStat _, some (.monster id)
  | .toAttack, some (.monster id) | .repos .., some (.monster id) | .bounce .., some (.monster id)
  | .negateAttack .., some (.monster id) | .zeroAttacker, some (.monster id) | .ward (.one ..) _, some (.monster id)
  | .grow _, some (.monster id) | .strikes _, some (.monster id) | .turnSet _, some (.monster id)
  | .selfPos .., some (.monster id)
  | .direct, some (.monster id) => some id
  | .control .., some (.take id _) => some id
  | .setStat _, some (.cards [t, _]) => some t
  | _, _ => none

/-- 场上编号是 `id` 的怪兽不受来源是 `x` 的效果影响吗 -/
def State.shuns (s : State) (x : Source) (id : Nat) : Bool :=
  (s.findMon id).any fun p => s.immuneTo x p.1 p.2

/-- 效果的对象不受影响：什么都不做。「其他怪兽不能攻击」（奇异三叶草、扩散的波动，`State.pumpOnly`）是对玩家的，
照样适用 -/
def State.fizzle (s : State) (who : Side) (e : Effect) (r : Option Ref) : State :=
  match e, r with
  | .pump p, some (.monster id) =>
    if s.pumpOnly who p id then s.modifyPlayer who fun q => { q with attackOnly := q.attackOnly ++ [id] } else s
  | _, _ => s

/-- 来源是 `x` 的效果结算（`State.resolve`）；只对一只怪兽做什么、那只怪兽不受它影响的话什么都不做（`State.fizzle`；
ygopro 的 `card::is_affect_by_effect`） -/
def State.resolveOn (s : State) (who : Side) (e : Effect) (r : Option Ref) (x : Source) : State :=
  if (e.soleMon r).any (s.shuns x) then s.fizzle who e r else s.resolve who e r (some x)

/-! ## 结算时选卡 -/

/-- 特殊召唤的表示形式可以是这个吗（`d`：守备表示；`some .faceDown` 是表侧或里侧守备表示都可以，`d` 为真的话里侧，
`SummonFrom.posOf`） -/
def Position.allows : Option Position → Bool → Bool
  | some .attack, d => !d
  | some .defense, d => d
  | some .faceDown, _ => true
  | none, _ => true

/-- 从自己卡组（`fromDeck`）或手卡选第 `i` 张卡特殊召唤（`d`：守备表示）合法吗；合法的话返回选的卡。
不能特殊召唤这张卡的话（`State.maySpecial`）、「不能从卡组特殊召唤」的卡在卡组里的话（`Card.fromDeckOk`）选不到。
`rit` 是「无视召唤条件」（`SummonFrom.ritual`、`Card.canCall`），`calls` 是算作哪张卡（`SummonFrom.calls`） -/
def State.pickMonster (s : State) (who : Side) (fromDeck : Bool) (f : CardFilter) (pos : Option Position)
    (i : Nat) (d : Bool) (rit : Bool := false) (calls : Option String := none) : Option Ref :=
  let p := s.player who
  match (if fromDeck then p.deck else p.hand)[i]? with
  | some c =>
    if f.matches c && c.canCall rit calls && Position.allows pos d && decide (mainCount p.monsters < maxMonsters) &&
        s.maySpecial who c .effect && (!fromDeck || c.fromDeckOk) then
      some (.card fromDeck c d)
    else none
  | none => none

/-- 「卡名和自己场上的卡不同」（`SummonFrom.fresh`，`b`）：条件 `f` 再除去 `who` 场上表侧表示的卡的卡名 -/
def State.newName (s : State) (who : Side) (b : Bool) (f : CardFilter) : CardFilter :=
  if b then
    { f with except := f.except ++ ((s.player who).monsters.filter (·.faceUp)).map (·.name) ++
        ((s.player who).spellTraps.filter (·.faceUp)).map (·.card.name) }
  else f

/-- 从手卡、卡组选怪兽特殊召唤（`SummonFrom`）的条件：满足 `f`，卡名和自己场上的卡不同（`SummonFrom.fresh`、`State.newName`），
攻击力在刚被战斗破坏的自己的怪兽原本的攻击力以下（`SummonFrom.under`；离场以后只剩卡上写的数值） -/
def State.calling (s : State) (who : Side) (src : SummonFrom) (f : CardFilter) : CardFilter :=
  let g := s.newName who src.fresh f
  if src.under then
    { g with maxAtk := some ((((s.lostNow.getD []).find? (·.side == who)).map fun l =>
        FoeStat.ofCard (.atk false) l.card).getD 0) }
  else g

@[simp] theorem State.calling_plain {src : SummonFrom} (h : src.under = false) (s : State) (who : Side)
    (f : CardFilter) : s.calling who src f = s.newName who src.fresh f := by
  simp [State.calling, h]

/-- 从自己墓地选第 `i` 张卡特殊召唤（`d`：守备表示）合法吗；合法的话返回选的卡。
连接怪兽要选放在哪一格（`Card.graveZones`），这种效果不能选；这回合不能特殊召唤这张卡的话选不到。
`calls` 是算作哪张卡（`SummonFrom.calls`、`Card.heeds`） -/
def State.pickGrave (s : State) (who : Side) (f : CardFilter) (pos : Option Position) (i : Nat) (d : Bool)
    (calls : Option String := none) : Option Ref :=
  let p := s.player who
  match p.grave[i]? with
  | some c =>
    if f.matches c.lying && (c.canRevive || c.heeds calls) && !c.isLink && Position.allows pos d &&
        decide (mainCount p.monsters < maxMonsters) && s.maySpecial who c .effect then
      some (.gy i c d)
    else none
  | none => none

/-- `side` 一方的怪兽 `m` 可以拿去和对方的怪兽交换控制权吗（`Effect.trade`、`Effect.cede` 结算时选的条件）：控制权能变更，
它离开之后自己的怪兽区还放得下 1 只（`loose` 为真时不看）。ygopro 的 `IsAbleToChangeControler` 和
`Duel.GetMZoneCount(tp, c, tp, LOCATION_REASON_CONTROL) > 0` -/
def State.tradable (s : State) (side : Side) (loose : Bool) (m : Monster) : Bool :=
  !m.steady && (loose || decide (mainCount ((s.player side).monsters.filter (·.id != m.id)) < maxMonsters))

/-- 双方各选 1 只怪兽交换控制权（`Effect.trade f loose`）的时候，`who` 能选自己场上的 `m` 吗：满足 `f`，可以拿去交换，
对方也有可以拿去交换的怪兽 -/
def State.tradeOk (s : State) (who : Side) (f : MonsterFilter) (loose : Bool) (m : Monster) : Bool :=
  f.matches who who m && s.tradable who false m && (s.player who.other).monsters.any (s.tradable who.other loose)

/-- 对方选自己场上的 `n`、和 `who` 的编号 `a` 的怪兽交换控制权（`Effect.cede`）合法吗：编号 `a` 的怪兽在 `who` 场上、
可以拿去交换、没有被战斗破坏（`Monster.doomed`），`n` 可以拿去交换 -/
def State.cedeOk (s : State) (who : Side) (a : Nat) (loose : Bool) (n : Monster) : Bool :=
  ((s.player who).monster? a).any (fun m => !m.doomed && s.tradable who false m) && s.tradable who.other loose n

/-- 双方各自从手卡选卡送去墓地（`Effect.deal`）现在有得选吗：先抽卡的话至少有一方抽得到，不抽的话双方的手卡都够 -/
def State.dealOn (s : State) (d : Deal) : Bool :=
  if d.first == 0 then decide (d.lose ≤ s.me.hand.length) && decide (d.lose ≤ s.opp.hand.length)
  else decide (d.first ≤ s.me.deck.length) || decide (d.first ≤ s.opp.deck.length)

/-- 自己的怪兽 `a` 的「……的场合，这张卡可以直接攻击」的条件 `c` 现在满足吗（`DirectCond`） -/
def State.directCond (s : State) (a : Monster) : DirectCond → Bool
  | .foeDefense only => (!only || s.opp.spellTraps.isEmpty) && s.opp.monsters.all fun m => m.pos != .attack
  | .foeStrong n => s.opp.spellTraps.isEmpty && s.opp.monsters.all fun m => m.faceUp && decide (n ≤ s.atkOf .opp m)
  | .foeHigher => s.opp.monsters.all fun m => m.faceUp && decide (s.atkOf .mine a < s.atkOf .opp m)
  | .ownLevel n => s.me.monsters.all fun m => !m.faceUp || (m.spec.hasLevel && decide (m.level ≤ n))
  | .noHand => s.me.hand.isEmpty
  | .ownSet => s.me.spellTraps.any fun c => !c.faceUp && !c.card.kind.isField
  | .alone => s.me.monsters.all fun m => m.id == a.id
  | .foeBare => s.opp.spellTraps.all fun c => c.card.kind.isField

/-- 自己的怪兽 `a` 装备着「可以直接攻击」的卡吗（`Aura.direct`）：自己的魔法与陷阱区的表侧表示的卡装备着它。
ygopro 的流星弓-烈焰、光学迷彩铠甲的条件是装备的怪兽的控制者是这张卡的控制者（对方的装备卡不算） -/
def State.auraDirect (s : State) (a : Monster) : Bool :=
  s.me.spellTraps.any fun c =>
    c.faceUp && c.attached == some a.id && !s.auraOff c && c.card.kind.auras.contains .direct &&
      !(s.deaf .mine a).contains c.id

/-- 自己场上有表侧表示的怪兽让自己的怪兽 `a` 可以直接攻击吗（`MonsterSpec.leads`；自己满足的话也算）。海皇的龙骑队 -/
def State.led (s : State) (a : Monster) : Bool :=
  s.me.monsters.any fun x => x.faceUp && x.spec.leads.any (·.matches a.seen)

/-- 自己的怪兽 `a` 能直接攻击吗：对方场上没有怪兽；或者 `a` 可以直接攻击（`MonsterSpec.directAttack`）；
或者装备着「可以直接攻击」的卡（`State.auraDirect`；效果被无效的怪兽也可以：这是装备卡的效果）；
或者这回合别的卡的效果让它可以直接攻击（`Monster.direct`：外界异物）；
或者 `a` 的「……的场合，这张卡可以直接攻击」的条件现在满足（`MonsterSpec.directIf`）；
或者自己场上的怪兽让它可以直接攻击（`State.led`）。
「不能直接攻击」的怪兽（`Monster.limit`、`State.directOff`）都不行（ygopro 的 `EFFECT_CANNOT_DIRECT_ATTACK`） -/
def State.canDirect (s : State) (a : Monster) : Bool :=
  a.limit != .noDirect && !s.directOff a &&
    (s.opp.monsters.isEmpty || a.spec.directAttack || a.direct || s.auraDirect a ||
      a.spec.directIf.any (s.directCond a) || s.led a)

/-- 直接攻击 `b` 能继续吗：能直接攻击（`State.canDirect`），或者效果把这次攻击变成了直接攻击（`Attack.forced`）、
没有「不能直接攻击」 -/
def State.staysDirect (s : State) (b : Attack) (a : Monster) : Bool :=
  s.canDirect a || (b.forced && s.canTurn a none)

/-- 自己的怪兽 `a` 攻击对方第 `t` 只怪兽（`none` 是直接攻击）行吗，行的话是攻击对象的编号：直接攻击看 `State.canDirect`；
只能直接攻击的怪兽（`MonsterSpec.onlyDirect`）不能选怪兽，「不能选择为攻击对象」的怪兽（`State.screened`）不能选 -/
def State.aimAt (s : State) (a : Monster) (t : Option Nat) : Option (Option Nat) :=
  match t with
  | none => if s.canDirect a then some none else none
  | some j => s.opp.monsters[j]?.bind fun d =>
      if a.spec.onlyDirect || s.screened .opp d (s.deaf .mine a) then none else some (some d.id)

/-- 自己的怪兽 `a` 现在宣言攻击，攻击对方第 `t` 只怪兽（`none` 是直接攻击）行吗：攻击对象合法（`State.aimAt`）、
攻击次数允许（`State.allows`，看这个战斗阶段所有宣言过的攻击 `State.struck` 和 `State.encore`） -/
def State.strikeAt (s : State) (a : Monster) (t : Option Nat) : Option (Option Nat) :=
  (s.aimAt a t).filter (s.allows a a.attacks s.struck (s.encore == some a.id))

/-- 「自己场上有可以攻击的「究极恐兽」存在的场合，「究极恐兽」以外的怪兽不能攻击」（`MonsterSpec.attackFirst`）让自己的怪兽
`a` 不能攻击吗：自己场上有这样的怪兽、`a` 不是同名怪兽，有同名怪兽现在能攻击（ygopro 的 `Card.IsAttackable` 和
`Card.GetAttackableTarget`：不看「不能宣言攻击」） -/
def State.crowded (s : State) (a : Monster) : Bool :=
  s.me.monsters.any fun h => h.faceUp && h.spec.attackFirst && h.name != a.name &&
    s.me.monsters.any fun c => c.name == h.name && s.attackable .mine c && c.limit != .noAttack &&
      !s.monsterBlocked .mine c &&
      (none :: (List.range s.opp.monsters.length).map some).any fun t => (s.strikeAt c t).isSome

/-- 攻击的怪兽 `a`（自己的）战斗之后「只再 1 次可以继续攻击」吗（ygopro 的 `Card.IsChainAttackable`）：只攻击过 1 次，
本来不能攻击 2 次（`State.maxAttacks`），能宣言攻击，有可以攻击的对象（`foes` 为真的话只看怪兽，不然能直接攻击也行） -/
def State.canEncore (s : State) (foes : Bool) (a : Monster) : Bool :=
  decide (a.attacks < 2) && decide (s.maxAttacks a < 2) && a.pos == .attack && !s.attackBlocked .mine a &&
    !s.crowded a && ((!foes && s.canDirect a) ||
      (List.range s.opp.monsters.length).any fun j => (s.aimAt a (some j)).isSome)

/-- 回合玩家的 `a`、对手的 `b` 里 `who` 一方的 -/
def Side.part (who : Side) (a b : List Nat) : List Nat :=
  match who with
  | .mine => a
  | .opp => b

/-- 接受超量素材的怪兽（`Stack.to`）还表侧表示在场上吗；「不能接受」的只有里侧表示的（ygopro 的 `IsFaceup`） -/
def State.stackOn (s : State) (k : Stack) : Bool := k.to.any fun id => (s.findMon id).any (·.2.faceUp)

/-- `who` 的把卡变成超量素材的效果（`Stack`）结算时选 `t`：
* 自己的 `n` 张手卡（`.discard`）、卡组的 1 张卡（`.deck`），对方墓地的 1 张卡（`.grave`）；
* 对方怪兽的 1 个超量素材（`.mats`）：接受它的怪兽还没有定下来的话，连着自己的 1 只满足 `f` 的怪兽一起选 -/
def State.stackRef (s : State) (who : Side) (k : Stack) (t : Target) : Option Ref :=
  match k.what, t with
  | .pick f n hand _, .discard hs =>
    if (s.stackOn k && hand) && (hs.length == n && strictlyIncreasing hs) && hs.all (· < (s.player who).hand.length) &&
        (pickIdxs hs (s.player who).hand).all f.matches then some (.discard hs) else none
  | .pick f _ _ deck, .deck i false =>
    match (s.player who).deck[i]? with
    | some c => if s.stackOn k && deck && f.matches c then some (.card true c false) else none
    | none => none
  | .foeGrave, .grave side i .main =>
    match (s.player side).grave[i]? with
    | some c => if s.stackOn k && side == who.other then some (.grave side i c) else none
    | none => none
  | .steal, .mats a b to =>
    if (who.part a b).isEmpty && (who.other.part a b).length == 1 &&
        (who.other.part a b).all (s.player who.other).hasMat then
      match k.to, to with
      | some _, none => if s.stackOn k then some (.mats a b) else none
      | none, some i =>
        ((s.player who).monsters[i]?).bind fun m =>
          if k.f.matches who who m then some (.mats a b (some m.id)) else none
      | _, _ => none
    else none
  | _, _ => none

/-- `side` 一方的怪兽的编号是 `j`（`matIdx`）的超量素材，`who` 的效果 `k`（`Strip`）能取除吗 -/
def State.stripAt (s : State) (who : Side) (k : Strip) (side : Side) (j : Nat) : Bool :=
  (s.player side).hasMat j && ((s.player side).monsters[j % 7]?).any fun m =>
    if k.on == .free then k.f.matches who side m else k.of == some m.id

/-- `who` 的取除超量素材的效果（`Strip`）结算时选 `t`：双方的怪兽的一共 `n` 个超量素材 -/
def State.stripRef (s : State) (who : Side) (k : Strip) (t : Target) : Option Ref :=
  match t with
  | .mats a b none =>
    if a.length + b.length == k.n && (strictlyIncreasing a && strictlyIncreasing b) && a.all (s.stripAt who k .mine) &&
        b.all (s.stripAt who k .opp) then some (.mats a b) else none
  | _ => none

/-- 结算时再选卡的效果（`Effect.more`）选 `t`：`State.stackRef`、`State.stripRef`，别的见 `Player.moreRef` -/
def State.moreRef (s : State) (who : Side) (m : More) (t : Target) : Option Ref :=
  match m with
  | .stack k => s.stackRef who k t
  | .strip k => s.stripRef who k t
  | .sort n foe need =>
    match t with
    | .discard is => if (s.player (if foe then who.other else who)).sortOk n need is then some (.discard is) else none
    | _ => none
  | m => (s.player who).moreRef m t

/-- `State.stackRef` 能选的（卡组的卡在 `State.baseTargets` 里） -/
def State.stackTargets (s : State) (who : Side) (k : Stack) : List Target :=
  match k.what with
  | .pick _ n _ _ => (combos n (List.range (s.player who).hand.length)).map .discard
  | .foeGrave => (List.range (s.player who.other).grave.length).map fun i => .grave who.other i
  | .steal =>
    (s.player who.other).matIdxs.flatMap fun j =>
      (none :: (List.range (s.player who).monsters.length).map some).map fun to =>
        if who == .mine then .mats [] [j] to else .mats [j] [] to
  | _ => []

/-- `State.stripRef` 能选的：双方的超量素材里每一组 `n` 个 -/
def State.stripTargets (s : State) (who : Side) (k : Strip) : List Target :=
  (List.range (k.n + 1)).flatMap fun i =>
    (combos i (s.me.matIdxs.filter (s.stripAt who k .mine))).flatMap fun a =>
      (combos (k.n - i) (s.opp.matIdxs.filter (s.stripAt who k .opp))).map fun b => .mats a b

/-- `State.moreRef` 能选的 -/
def State.moreTargets (s : State) (who : Side) (m : More) : List Target :=
  match m with
  | .stack k => s.stackTargets who k
  | .strip k => s.stripTargets who k
  | .sort n foe _ =>
    let k := min n (s.player (if foe then who.other else who)).deck.length
    (orders k (List.range k)).map .discard
  | m => (s.player who).moreTargets m

/-- 结算时选卡：`who` 的效果 `e`（检索、送去墓地、从卡组、手卡或墓地特殊召唤）选 `t` 合法吗；合法的话返回选的卡
（「选一种处理」的效果另外在 `State.choiceRef`）。
特殊召唤的效果写着的每一处都可以选：卡组的卡（`.deck`）、手卡的卡（`.hand`）、自己墓地的卡（`.gy`）；
「从卡组或墓地」检索的效果还可以选自己墓地的卡（`.gy i false`；武器洞：装备魔法卡）。
破坏「攻击力最高的 1 只」（`Effect.destroyTop`）的话，最高的有 2 只以上时选其中 1 只场上的怪兽（`.monster`）。
双方各选 1 只怪兽交换控制权的话，先是 `who` 选自己场上的 1 只（`Effect.trade`，返回 `.monster`），再是对方选自己场上的
1 只（`Effect.cede`，返回要交换的 2 只）；连接怪兽放在第一个放得下的位置（`State.swapMonsters`）。
对方选自己的卡送去墓地、丢弃的话（`Effect.foeDump`、`Effect.foeDiscard`）是对方的卡组、手卡的卡；
双方各自从手卡选卡的话（`Effect.deal`、`Effect.dealt`）是选的一方的手卡（抽卡之后的编号） -/
def State.choiceOf (s : State) (who : Side) : Effect → Option Target → Option Ref
  | .summonCard src f pos, some (.deck i d) =>
    if src.fromDeck then s.pickMonster who true (s.calling who src f) pos i d src.ritual src.calls else none
  | .summonCard src f pos, some (.hand i d) =>
    if src.fromHand then s.pickMonster who false (s.calling who src f) pos i d src.ritual src.calls else none
  | .summonCard src f pos, some (.gy i d) =>
    if src.fromGrave then s.pickGrave who f pos i d src.calls else none
  | .search f _ _, some (.deck i false) =>
    match (s.player who).deck[i]? with
    | some c => if f.takes c then some (.card true c false) else none
    | none => none
  | .dump f, some (.deck i false) =>
    match (s.player who).deck[i]? with
    | some c => if f.takes c then some (.card true c false) else none
    | none => none
  | .more (.wreck f _ _ how _ but), some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m =>
      if f.monsters && f.ok who side m.faceUp && f.card.all (·.matches m.seen) && (but != some m.id &&
          (how != .scorch || s.atkOf side m != 0) && (how != .singe || s.origAtkOf side m != 0) &&
          f.came.ok m.sp) then some (.monster m.id) else none
    | none => none
  | .more (.wreck f _ true ..), some (.discard [i]) =>
    match (s.player who).hand[i]? with
    | some c => if f.card.all (·.matches c) then some (.discard [i]) else none
    | none => none
  | .more (.wreck f ..), some (.spellTrap side i) =>
    match (s.player side).spellTraps[i]? with
    | some c =>
      if f.spellTraps && f.ok who side c.faceUp && !(f.noField && c.card.kind.isField) &&
          f.card.all (·.matches c.card) then
        some (.spellTrap c.id)
      else none
    | none => none
  | .more (.salvage f), some (.gy i false) =>
    match (s.player who).grave[i]? with
    | some c => if f.matches c.lying then some (.gy i c false) else none
    | none => none
  | .more (.lay z), some (.deck i false) =>
    match (s.player who).deck[i]? with
    | some c => if z.deck && z.takes c then some (.card true c false) else none
    | none => none
  | .more (.lay z), some (.hand i false) =>
    match (s.player who).hand[i]? with
    | some c => if z.hand && z.takes c then some (.card false c false) else none
    | none => none
  | .more (.lay z), some (.gy i false) =>
    match (s.player who).grave[i]? with
    | some c => if z.grave && z.takes c then some (.gy i c false) else none
    | none => none
  | .more (.load z), some (.deck i false) =>
    match (s.player who).deck[i]? with
    | some c =>
      if z.deck && (!z.two || decide (2 ≤ (s.player who).deck.length)) && z.f.matches c then
        some (.card true c false) else none
    | none => none
  | .more (.load z), some (.hand i false) =>
    match (s.player who).hand[i]? with
    | some c => if z.hand && z.f.matches c then some (.card false c false) else none
    | none => none
  | .more (.load z), some (.gy i false) =>
    match (s.player who).grave[i]? with
    | some c => if z.grave && z.f.matches c.lying then some (.gy i c false) else none
    | none => none
  | .more m, some t => s.moreRef who m t
  | .search f _ g, some (.gy i false) =>
    if g then
      match (s.player who).grave[i]? with
      | some c => if f.matches c.lying then some (.gy i c false) else none
      | none => none
    else none
  | .fusion f m, some (.fusion i hs fs d z xs) =>
    if s.fusionOk who f m i hs fs xs z then some (.fusion i hs fs d z xs) else none
  | .fromExtra f m, some (.fusion i [] [] d z []) =>
    if s.callOk who f m i z then some (.fusion i [] [] d z) else none
  | .ritual f e m, some (.ritual i hs fs d x xs) =>
    if s.ritualOk who f e i hs fs m x xs then some (.ritual i hs fs d x xs) else none
  | .refill, some (.refill gs us) => if (s.player who).refillOk gs us then some (.refill gs us) else none
  | .drawDiscard n m, some (.discard hs) => if (s.player who).discardOk n m hs then some (.discard hs) else none
  | .drawBanish n f, some (.discard hs) => if (s.player who).drawBanishOk n f hs then some (.discard hs) else none
  | .foeDump f _, some (.deck i false) =>
    match (s.player who.other).deck[i]? with
    | some c => if f.matches c then some (.card true c false) else none
    | none => none
  | .foeDiscard, some (.hand i false) => ((s.player who.other).hand[i]?).map fun c => .card false c false
  | .deal d, some (.discard hs) =>
    if s.dealOn d && (s.player (d.lead who)).dealOk d hs then some (.discard hs) else none
  | .dealt d _, some (.discard hs) =>
    if s.dealOn d && (s.player (d.lead who).other).dealOk d hs then some (.discard hs) else none
  | .swarm w, some (.many ps) =>
    -- 至少 1 张；「可以」特殊召唤的话也可以不选（能选的时候才会停下来问）
    if s.swarmOk who w ps && (!ps.isEmpty || (w.opt && s.swarmAny who w)) then some (.many ps) else none
  | .destroyTop t, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m => if decide (2 ≤ s.topCount who t) && s.isTop who t side m then some (.monster m.id) else none
    | none => none
  -- 改变攻击对象：`.alt 0` 是直接攻击（记成没有卡），别的可以攻击的怪兽
  | .redirect .free, some t =>
    match s.battle with
    | some b =>
      match s.me.monster? b.attacker with
      | some a =>
        if b.step != .declared then none else
        match t with
        | .alt 0 => if b.target.isSome && s.canDirect a then some (.cards []) else none
        | .monster .opp i =>
          match s.opp.monsters[i]? with
          | some d => if b.target != some d.id && s.canTurn a (some d.id) then some (.monster d.id) else none
          | none => none
        | _ => none
      | none => none
    | none => none
  | .trade f loose _, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m => if side == who && s.tradeOk who f loose m then some (.monster m.id) else none
    | none => none
  | .cede (some a) loose _, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some n => if side == who.other && s.cedeOk who a loose n then some (.swap a .main n.id .main) else none
    | none => none
  | .foeKeep _ drop, some (.monster side i) =>
    -- 对方选留下的 1 只；只有 1 只的话不用选（`drop`：选送去墓地的 1 只）
    match (s.player side).monsters[i]? with
    | some m =>
      if side == who.other && (drop || decide (2 ≤ (s.player side).monsters.length)) then some (.monster m.id) else none
    | none => none
  | _, _ => none

/-- 「选一种处理」（`More.either`）的第 `w` 种现在能选吗：它的条件（`Way.ifs`、`Way.piles`）对 `who` 成立 -/
def State.wayOpen (s : State) (who : Side) (w : Way) : Bool :=
  w.ifs.all (·.holds s who) && w.piles.all (·.holds s who)

/-- 结算时选卡：`who` 的效果 `e` 选 `t` 合法吗；合法的话返回选的卡（`State.choiceOf`）。「选一种处理」的效果（`More.either`）
选的是 `Target.altAt k t`：第 `k` 种处理的条件成立（`State.wayOpen`），而且那一种处理的效果（`Way.effect`）能选 `t` -/
def State.choiceRef (s : State) (who : Side) (e : Effect) (t : Option Target) : Option Ref :=
  match e, t with
  | .more (.either ws), some (.altAt k t) =>
    match ws[k]? with
    | some w => if s.wayOpen who w then s.choiceOf who w.effect (some t) else none
    | none => none
  | e, t => s.choiceOf who e t

/-- 别的地方的素材的编号（`matSrc`）都比这个小 -/
def State.matMax (s : State) : Nat :=
  6 * (s.me.monsters.length + s.opp.monsters.length + s.me.grave.length + s.opp.grave.length + s.me.banished.length +
    s.opp.banished.length + s.me.deck.length + s.opp.deck.length + s.me.extra.length + s.opp.extra.length)

/-- 效果 `m` 能用别的地方的 `x` 作为素材吗：那里有卡，属于哪一批（`Melt.stock`），满足那一批的条件 -/
def State.matCand (s : State) (who : Side) (m : Melt) (x : Nat) : Bool :=
  (s.matCard who x).any fun c => (m.stock (matSrc x)).any fun k => k.f.matches c

/-- 融合怪兽 `c` 写着的素材正好是 `cs` 吗（`matchMats`） -/
def Card.fuses (c : Card) (cs : List Card) : Bool :=
  match c.kind with
  | .monster spec =>
    match spec.extra with
    | some (.fusion slots) => matchMats slots cs
    | _ => false
  | _ => false

/-- 融合召唤可能的选法：额外卡组的每一张卡，和素材数一样多的手卡和场上的怪兽（编号从小到大），攻击表示或守备表示，
每一个位置。用别的地方的素材的选法另外列（`State.meltTargets`）。从额外卡组特殊召唤的效果（`Effect.fromExtra`）的选法另外列（`State.callTargets`） -/
def State.fusionTargets (s : State) (who : Side) : List Target :=
  let p := s.player who
  (List.range p.extra.length).flatMap fun i =>
    let k := (p.extra[i]?.map Card.fusionSlots).getD 0
    (List.range (k + 1)).flatMap fun j =>
      (combos j (List.range p.hand.length)).flatMap fun hs =>
        (combos (k - j) (List.range p.monsters.length)).flatMap fun fs =>
          allZones.flatMap fun z => [.fusion i hs fs false z, .fusion i hs fs true z]

/-- 融合召唤（`Effect.fusion f m`）用别的地方的素材的选法（只用手卡·自己场上的在 `State.fusionTargets` 里）：额外卡组里
满足 `f` 的每一张卡，能用的素材（`State.matCand`）里的几张，剩下的是手卡（不能用手卡的话没有）和场上的怪兽。
素材不对的（`matchMats`）不列出来 -/
def State.meltTargets (s : State) (who : Side) (f : CardFilter) (m : Melt) : List Target :=
  let p := s.player who
  (List.range p.extra.length).flatMap fun i =>
    let k := (p.extra[i]?.map Card.fusionSlots).getD 0
    if (p.extra[i]?).any f.matches then
      (List.range k).flatMap fun a =>
        (combos (a + 1) ((List.range s.matMax).filter (s.matCand who m))).flatMap fun xs =>
          (List.range (k - (a + 1) + 1)).flatMap fun j =>
            (combos j (List.range p.hand.length)).flatMap fun hs =>
              (combos (k - (a + 1) - j) (List.range p.monsters.length)).flatMap fun fs =>
                if (p.extra[i]?).any (·.fuses ((s.matList who hs fs xs).map Prod.snd)) then
                  allZones.flatMap fun z => [.fusion i hs fs false z xs, .fusion i hs fs true z xs]
                else []
    else []

/-- 从额外卡组特殊召唤（`Effect.fromExtra`）可能的选法：额外卡组的每一张卡，攻击表示或守备表示，每一个位置 -/
def State.callTargets (s : State) (who : Side) : List Target :=
  (List.range (s.player who).extra.length).flatMap fun i =>
    allZones.flatMap fun z => [.fusion i [] [] false z, .fusion i [] [] true z]

/-- 仪式召唤可能的选法：手卡里的每一只仪式怪兽，不含它的手卡和场上的怪兽的每一种组合（编号从小到大），
攻击表示或守备表示 -/
def State.ritualTargets (s : State) (who : Side) : List Target :=
  let p := s.player who
  (List.range p.hand.length).flatMap fun i =>
    if (p.hand[i]?.map Card.isRitual).getD false then
      (subsets p.hand.length).flatMap fun hs =>
        if hs.contains i then []
        else (subsets p.monsters.length).flatMap fun fs => [.ritual i hs fs false, .ritual i hs fs true]
    else []

/-- 仪式召唤（`Effect.ritual f e m`）的仪式怪兽、素材在别的地方的选法（都在手卡·自己场上的在 `State.ritualTargets` 里）：
能选的地方（`Rite.srcs`）的每一只满足 `f` 的仪式怪兽，能用的素材（`State.matCand`）、手卡、场上的怪兽的每一种组合
（编号从小到大），攻击表示或守备表示 -/
def State.riteTargets (s : State) (who : Side) (f : CardFilter) (m : Rite) : List Target :=
  let p := s.player who
  let cand := (List.range s.matMax).filter (s.matCand who m.melt)
  m.srcs.flatMap fun x =>
    (List.range (p.hand.length + p.grave.length + p.deck.length + p.banished.length)).flatMap fun i =>
      if (s.riteCard who x i).any fun c => c.isRitual && f.matches c then
        (List.range (cand.length + 1)).flatMap fun a =>
          (combos a cand).flatMap fun xs =>
            (subsets p.hand.length).flatMap fun hs =>
              (subsets p.monsters.length).flatMap fun fs => [.ritual i hs fs false x xs, .ritual i hs fs true x xs]
      else []

/-- 金满之壶可能的选法：自己墓地的 `j` 张和额外卡组里表侧表示的 `3 - j` 张（编号从小到大） -/
def State.refillTargets (s : State) (who : Side) : List Target :=
  let p := s.player who
  (List.range 4).flatMap fun j =>
    (combos j (List.range p.grave.length)).flatMap fun gs =>
      (combos (3 - j) (List.range p.extraUp.length)).map fun us => .refill gs us

/-- 结算时不看效果就能列出的选法：自己卡组、手卡、墓地里的每一张（特殊召唤的话，攻击表示或守备表示），
融合召唤、仪式召唤的选法，以及金满之壶的选法 -/
def State.baseTargets (s : State) (who : Side) : List Target :=
  (List.range (s.player who).deck.length).flatMap (fun i => [.deck i false, .deck i true]) ++
    (List.range (s.player who).hand.length).flatMap (fun i => [.hand i false, .hand i true]) ++
    (List.range (s.player who).grave.length).flatMap (fun i => [.gy i false, .gy i true]) ++
    s.fusionTargets who ++ s.ritualTargets who ++ s.refillTargets who

/-- 长度是 `k` 的所有 `Bool` 列表 -/
def bools : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (bools k).flatMap fun ds => [false :: ds, true :: ds]

/-- 双方各自从手卡选卡（`Deal`）的时候，手卡和卡组是 `p` 的一方可能的选法：抽卡之后的手卡里 `d.lose` 张的每一种组合；
抽不到的话只有空的 -/
def Player.dealTargets (p : Player) (d : Deal) : List Target :=
  if d.first ≤ p.deck.length then
    (combos (min d.lose (p.hand.length + d.first)) (List.range (p.hand.length + d.first))).map .discard
  else [.discard []]

/-- 要看效果才能列出的选法：天使的施舍（`Effect.drawDiscard n m`）是抽卡之后的手卡里 `m` 张（手卡不够的话全部）的
每一种组合（编号从小到大；卡组不足 `n` 张时没有，不丢弃）；暗之诱惑（`Effect.drawBanish`）是抽卡之后的手卡的每一张；
从手卡选 1 张、选超量素材这些（`Effect.more`）见 `State.moreTargets`；破坏「攻击力最高的 1 只」（`Effect.destroyTop`）、
双方各选 1 只交换控制权（`Effect.trade`、`Effect.cede`）、对方选留下的怪兽（`Effect.foeKeep`）是双方场上的每一只怪兽；
对方选自己的卡（`Effect.foeDump`、
`Effect.foeDiscard`）是对方卡组、手卡的每一张；双方各自从手卡选卡（`Effect.deal`、`Effect.dealt`）是选的一方的
`Player.dealTargets`；任意数量特殊召唤（`Effect.swarm`）是满足条件的卡（`Swarm.cand`）的编号的每一种组合
（编号从小到大，包括空的），每一张攻击表示或守备表示；从额外卡组特殊召唤（`Effect.fromExtra`）是
`State.callTargets`；用别的地方的素材的融合召唤是 `State.meltTargets`。别的效果没有 -/
def State.effectTargets (s : State) (who : Side) : Effect → List Target
  | .drawDiscard n m =>
    let p := s.player who
    if n ≤ p.deck.length then
      (combos (min m (p.hand.length + n)) (List.range (p.hand.length + n))).map .discard
    else []
  | .drawBanish n _ => (List.range ((s.player who).draw n).hand.length).map fun i => .discard [i]
  | .more (.either ws) => (List.range ws.length).flatMap fun k => (s.baseTargets who).map (.altAt k)
  | .more (.salvage _) | .more (.lay _) | .more (.load _) | .more (.duo _) => []
  | .more (.wreck _ _ hand ..) => ([Side.mine, .opp].flatMap fun w =>
    (List.range (s.player w).monsters.length).map (.monster w) ++
      (List.range (s.player w).spellTraps.length).map (.spellTrap w)) ++
        if hand then (List.range (s.player who).hand.length).map fun i => .discard [i] else []
  | .more m => s.moreTargets who m
  | .destroyTop _ | .trade .. | .cede .. | .foeKeep .. =>
    (List.range (s.player .mine).monsters.length).map (.monster .mine) ++
      (List.range (s.player .opp).monsters.length).map (.monster .opp)
  | .redirect .free => .alt 0 :: (List.range s.opp.monsters.length).map (.monster .opp)
  | .foeDump .. => (List.range (s.player who.other).deck.length).map (.deck · false)
  | .foeDiscard => (List.range (s.player who.other).hand.length).map (.hand · false)
  | .deal d => (s.player (d.lead who)).dealTargets d
  | .dealt d _ => (s.player (d.lead who).other).dealTargets d
  | .swarm w =>
    let cs := (List.range (w.src (s.player who)).length).filter (w.cand (w.src (s.player who)))
    (List.range (cs.length + 1)).flatMap fun k =>
      (combos k cs).flatMap fun is => (bools k).map fun ds => .many (is.zip ds)
  | .fromExtra .. => s.callTargets who
  | .fusion f m => if m.near then [] else s.meltTargets who f m
  | .ritual f _ m => if m.near then [] else s.riteTargets who f m
  | _ => []

/-- 结算时 `who` 的效果 `e` 可能选的卡：`State.baseTargets`，以及要看效果的选法（`State.effectTargets`） -/
def State.choiceTargets (s : State) (who : Side) (e : Effect) : List Target :=
  s.baseTargets who ++ s.effectTargets who e

/-- `who` 的效果 `e` 现在有可以选的卡吗（检索、从卡组送去墓地、从卡组、手卡或墓地特殊召唤、融合召唤、仪式召唤、
金满之壶、天使的施舍、最高的有几只相同的 `Effect.destroyTop`、任意数量特殊召唤、双方各选 1 只怪兽交换、对方选自己的卡、
双方各自从手卡选卡以外：没有） -/
def State.canChoose (s : State) (who : Side) (e : Effect) : Bool :=
  (s.choiceTargets who e).any fun t => (s.choiceRef who e (some t)).isSome

/-! ## 连锁的结算 -/

/-- 一环结算完：发动的卡送去墓地，记在 `leaving` 里（ygopro 里连锁结算完才离场）；
「从场上送去墓地时」诱发的效果诱发（连锁上的卡算场上表侧表示的卡，不是被破坏，`Card.leaveFires`） -/
def State.finishLink (s : State) (l : Link) : State :=
  match l.card with
  | some c =>
    ({ s.modifyPlayer l.who (fun p => { p with grave := p.grave ++ [c] }) with
      leaving := s.leaving ++ [(l.who, c)] } : State).addPending (c.leaveFires l.who true false)
  | none => s

/-- 不处理效果就离开连锁的一环（决斗已经结束，或者发动被无效：`negated`）：发动的卡送去墓地。
发动到灵摆区的灵摆怪兽卡也送去墓地，不加入额外卡组：它还在连锁上，不算场上的卡
（2014 年的官方 FAQ：被魔法干扰阵无效的话，这张卡不当作场上的卡，被破坏送去墓地；
ygopro 里发动被无效的卡也不放到额外卡组，`STATUS_ACTIVATE_DISABLED`）。
发动被无效的话，「这个卡名的卡 1 回合只能发动 1 张」的卡这次发动不算：去掉发动时记下的卡名
（`Player.lockName` 记的那一个；别的效果禁止发动这个卡名的记录还在），这回合还能再发动同名卡
（写着「各效果 1 回合各能使用 1 次」的卡不去掉，`Card.refunds`）；
「发动的回合，自己不能……」的誓约也不算：去掉发动时记下的那一个（`Player.swear`；
怪兽效果的誓约记在这一环上，`Link.oath`）。
「从场上送去墓地时」诱发的效果（`Card.leaveFires`）：发动被无效的卡不当作在场上的卡，不诱发（ygopro 里
`STATUS_ACTIVATE_DISABLED` 的卡移动时 `previous.location` 是 0，`IsPreviousLocation(LOCATION_ONFIELD)` 不成立：
魔法干扰阵无效的黑项链不给与伤害）；决斗已经结束、不处理效果的卡照样诱发 -/
def State.skipLink (s : State) (negated : Bool) (l : Link) : State :=
  match l.card with
  | some c =>
    ({ s.modifyPlayer l.who (fun p =>
        { p with grave := p.grave ++ [c], locked := if negated && c.refunds then p.locked.erase c.name else p.locked,
                 oaths := if negated then p.oaths.erase c.oath else p.oaths }) with
      leaving := s.leaving ++ [(l.who, c)] } : State).addPending (if negated then [] else c.leaveFires l.who true false)
  | none => s.modifyPlayer l.who fun p => { p with oaths := if negated then p.oaths.erase l.oath else p.oaths }

/-- 效果无效并破坏的一环（`Voided.broke`）：发动照样成立，发动的卡从场上被破坏，送去墓地（「被破坏时」的效果诱发） -/
def State.wreckLink (s : State) (l : Link) : State :=
  match l.card with
  | some c =>
    (s.modifyPlayer l.who fun p => { p with grave := p.grave ++ [c] }).addPending (c.leaveFires l.who true true)
  | none => s

/-- 发动无效、那张卡已经离开了的一环（`Voided.moved`）：和 `State.skipLink` 一样，这次发动不算
（「1 回合只能发动 1 张」的卡名、誓约去掉），只是卡不送去墓地 -/
def State.forgive (s : State) (l : Link) : State :=
  s.modifyPlayer l.who fun p =>
    { p with locked := (match l.card with
                        | some c => if c.refunds then p.locked.erase c.name else p.locked
                        | none => p.locked),
             oaths := p.oaths.erase ((l.card.map Card.oath).getD l.oath) }

/-- 编号为 `id` 的怪兽在场上（哪一方的都可以） -/
def State.hasMonster (s : State) (id : Nat) : Bool := (s.me.monster? id).isSome || (s.opp.monster? id).isSome

/-- 「那只怪兽破坏」：编号为 `id` 的怪兽还表侧表示在场上的话，破坏它（变成里侧表示的怪兽是另一张卡了；
不会被这个效果（来源是 `x`）破坏的留在场上，`State.breaks`） -/
def State.destroyFaceUp (s : State) (id : Nat) (x : Option Source := none) : State :=
  (s.removeMonsters .mine (s.breaks x .mine fun m => m.id == id && m.faceUp)).removeMonsters .opp
    (s.breaks x .opp fun m => m.id == id && m.faceUp)

/-- 连锁上的一环的效果的来源（`Source`）：场上的魔法陷阱卡自己的效果（`Link.base`）看那张卡是魔法还是陷阱 -/
def Link.source (l : Link) : Source :=
  .of l.who ((l.card.map Card.kind).or (l.base.map (·.card.kind))) l.spellFx l.effect l.mon

/-- 留在场上的卡结算完之后连着哪只怪兽（`t` 是效果处理之后的局面，`s` 是之前的）。
`none` 是不能留在场上：对象不在了或者不再满足条件，或者没有特殊召唤成功；这时卡送去墓地。
发动的同时用自己的场上的效果的永续陷阱（`Link.base`）总是留在场上，不连着怪兽 -/
def State.attachTo (t s : State) (l : Link) : Option (Option Nat) :=
  if l.base.isSome then some none
  else match l.effect, l.ref with
  | .attach f _, some (.monster id) =>
    let ok := match t.me.monster? id with
      | some m => f.matches l.who .mine m
      | none =>
        match t.opp.monster? id with
        | some m => f.matches l.who .opp m
        | none => false
    if ok then some (some id) else none
  | .reborn .., _ =>
    -- 特殊召唤成功的话，新的怪兽的编号是 `s.nextId`。没有特殊召唤（对象已经不在墓地了，比如被 D.D.乌鸦除外）的话，
    -- 永续陷阱（活死人的呼声）不连着怪兽留在场上，装备魔法（过早的埋葬）送去墓地
    if s.nextId < t.nextId && t.hasMonster s.nextId then some (some s.nextId)
    else if l.isTrap then some none else none
  | _, _ => some none

/-- 发动的卡表侧表示留在场上，连着怪兽 `a`；编号是 `src`（从手卡发动的卡用新的编号）。`js` 是它让哪些盖放的卡不能发动
（`SetCard.jams`），`sp` 是这回合已经用过它自己的哪些效果（`SetCard.spent`）。场地魔法：自己原来的场地魔法送去墓地。 -/
def State.place (t : State) (who : Side) (c : Card) (src a : Option Nat) (js sp : List Nat := []) : State :=
  let t := if c.kind.isField then t.dropSpellTraps who (fun x => x.faceUp && x.card.kind.isField) false false else t
  { t.modifyPlayer who (fun p =>
      { p with spellTraps := p.spellTraps ++ [{ id := src.getD t.nextId, card := c, faceUp := true,
                                                attached := a, jams := js, spent := sp }] })
    with nextId := t.nextId + 1 }

/-- 这张卡装备着的时候得到那只怪兽的控制权（`Effect.attach` 的 `grab`）。强夺 -/
def Effect.grabs : Effect → Bool
  | .attach _ g => g
  | _ => false

/-- `who` 的编号 `n` 的卡（来源是 `x`）装备在对方的怪兽 `a` 上，得到它的控制权（记下来，`State.regrip` 再移过去）。
不受它影响的怪兽不行（装备着，控制权不变） -/
def State.grab (t : State) (who : Side) (a : Option Nat) (n : Nat) (x : Source) : State :=
  match a with
  | some id => if t.shuns x id then t else t.updateMonster who.other id (Monster.hook who n who.other)
  | none => t

/-- 这一环发动的卡放到场上时已经用过了自己的哪些效果（`Base.spent`） -/
def Link.spent (l : Link) : List Nat := (l.base.map Base.spent).getD []

/-- 发动之后成为超量素材的魔法·陷阱卡（`Card.hangs`） -/
def Card.hung (c : Card) : Bool := c.hangs && !c.isMonster

/-- 发动之后成为超量素材的卡（`Card.hangs`）处理完的时候重叠在哪只怪兽下面（`s` 是效果处理之前的局面，`t` 是之后的）：
还表侧表示在场上、不会不受它影响的对象（叠光再生），或者它特殊召唤的怪兽（编号是 `s.nextId`；超量苏生、
升阶魔法-幻影骑士团的出击）。没有的话是 `none`，照常送去墓地 -/
def State.hangsOn (t s : State) (l : Link) : Option Nat :=
  match l.effect, l.ref with
  | .more (.stack _), some (.monster id) =>
    if (t.findMon id).any (·.2.faceUp) && !t.shuns l.source id then some id else none
  | _, _ => if s.nextId < t.nextId && t.hasMonster s.nextId then some s.nextId else none

/-- 不留在场上的卡（`l.card`）处理完：成为超量素材（`State.hangsOn`），直接盖放（`Card.resets`），别的送去墓地 -/
def State.endLink (t s : State) (l : Link) : State :=
  match l.card with
  | some c =>
    match if c.hung then t.hangsOn s l else none with
    | some id => t.layOn id [(c, l.who)]
    | none => if c.resets && !c.isMonster then t.layOne l.who {} c else t.finishLink l
  | none => t

/-- 一环正常结算完（`t` 是效果处理之后的局面，`s` 是之前的）：
留在场上的卡（永续、装备、场地魔法，永续陷阱）和发动到灵摆区的灵摆怪兽卡（`Action.scale`）放到场上，
其他的卡送去墓地，或者成为超量素材（`State.endLink`） -/
def State.settle (t s : State) (l : Link) : State :=
  match l.card with
  | some c =>
    if c.kind.persistent || c.isPendulum then
      match t.attachTo s l with
      | some a =>
        if l.effect.grabs then (t.place l.who c l.src a).grab l.who a (l.src.getD t.nextId) l.source
        else t.place l.who c l.src a (s.jamIds l.effect l.ref) l.spent
      | none => t.finishLink l
    else t.endLink s l
  | none => t

/-- 一环自己的誓约：魔法陷阱卡的在卡上（`Card.oath`），怪兽效果的在这一环上（`Link.oath`） -/
def Link.ownOath (l : Link) : Oath :=
  match l.card with
  | some c => c.oath
  | none => l.oath

/-- 「不能把其他的怪兽特殊召唤」「除了这张卡的效果以外」（`Oath.spSelf`）：结算 `l` 的时候（包括结算时选卡），
先拿掉它发动时记下的誓约，这一环自己的特殊召唤不受它限制。同样的誓约有两条的话只拿掉一条：
另一次发动记下的那条照样限制这一环 -/
def State.lift (s : State) (l : Link) : State :=
  if l.ownOath.spSelf && (s.player l.who).oaths.contains l.ownOath then
    s.modifyPlayer l.who fun p => { p with oaths := p.oaths.erase l.ownOath }
  else s

/-- 结算完（`t` 是结算之后的局面，`s` 是之前的）把拿掉的誓约记回去（`State.lift`） -/
def State.unlift (t s : State) (l : Link) : State :=
  if l.ownOath.spSelf && (s.player l.who).oaths.contains l.ownOath then
    t.modifyPlayer l.who fun p => { p with oaths := p.oaths ++ [l.ownOath] }
  else t

/-- 编号是 `mon` 的怪兽在场上，而且效果已经无效（`Monster.negate`） -/
def State.negatedMon (s : State) : Option Nat → Bool
  | some id => ((s.me.monsters ++ s.opp.monsters).any fun m => m.id == id && m.muted) || s.felled.any (·.1 == id)
  | none => false

/-- 场上的魔法陷阱卡的效果 `f` 看的「自己场上没有怪兽」「对方场上有怪兽」「自己手卡是 0 张」（`FieldFx.noMonsters`、
`oppMonsters`、`noHand`）对 `who` 成立吗 -/
def State.fieldEmpty (s : State) (who : Side) (f : FieldFx) : Bool :=
  (!f.noMonsters || (s.player who).monsters.isEmpty) && (!f.oppMonsters || !(s.player who.other).monsters.isEmpty) &&
    (!f.noHand || (s.player who).hand.isEmpty)

/-- 场上的魔法陷阱卡自己的效果（`Link.base`；发动的卡在场上，`Link.card` 是 `none`）结算时不处理：那张卡已经不在场上了（ygopro 的 `solve_chain`：
永续、场地、装备的卡在魔法与陷阱区发动的效果，`CHAIN_CONTINUOUS_CARD`），发动时或者现在效果被无效
（`State.auraOff`），效果处理时的条件不满足（`FieldFx.still`） -/
def State.baseOff (s : State) (l : Link) : Bool :=
  match l.base with
  | some b => l.card.isNone && (l.negated ||
      !((s.player l.who).spellTraps.any fun c => c.id == b.id && c.faceUp && !s.auraOff c) ||
      (b.fx.still && !(s.fieldEmpty l.who b.fx && b.fx.ifControl.all (·.holds s l.who))))
  | none => false

/-- 「这个效果在这张卡在场上表侧表示存在的场合进行发动和处理」的诱发效果（`Watch.stays`）、发动的怪兽要是攻击表示的
诱发效果（`Watch.attack`）不处理：那只怪兽（`Link.mon`；在哪一方场上都行）已经不是那样了 -/
def State.watchOff (s : State) (l : Link) : Bool :=
  l.watch.any fun w => (w.stays || w.attack) && !(s.me.monsters ++ s.opp.monsters).any fun m =>
    l.mon == some m.id && m.faceUp && (!w.attack || m.pos == .attack)

/-- 在场上发动的怪兽效果（`Link.mon`）不处理：发动时效果已经无效（`Link.negated`，ygopro 的 `add_chain`
在支付代价之前给这一环 `EFFECT_DISABLE_CHAIN`，那只怪兽离场了也还在），或者那只怪兽还在场上、效果已经无效
（ygopro 的 `solve_chain`：发动效果的卡 `STATUS_DISABLED`，和这一环还有关系），或者这次连锁结算前面的环时无效了、
之后离场了（`State.silence`）；
墓地里效果无效了的怪兽（`Card.dull`）把自己特殊召唤的效果；
场上的魔法陷阱卡自己的效果（`State.baseOff`）、怪兽看别的卡的诱发效果（`State.watchOff`）不处理的时候也算 -/
def State.monNegated (s : State) (l : Link) : Bool :=
  (match l.mon with
    | some id => l.negated || s.silent.contains id ||
      (s.me.monsters ++ s.opp.monsters).any fun m => m.id == id && m.muted
    | none => l.rise.any fun x => x.card.dull.isSome) || s.baseOff l || s.watchOff l

/-- 结算时效果被无效的陷阱卡（`State.trapsOff`）：不处理效果，发动没有被无效（这回合发动过的卡名、誓约照样算）。
永续陷阱卡不连着怪兽留在场上（活死人的呼声不特殊召唤；ygopro 里没有「连着对象」的话也不送去墓地），
其他的送去墓地 -/
def State.settleOff (s : State) (l : Link) : State :=
  match l.card with
  | some c =>
    if c.kind.persistent then
      s.place l.who c l.src none (if c.keepsTarget then s.jamIds l.effect l.ref else []) l.spent
    else s.finishLink l
  | none => s

/-- 发动效果的卡（`Chaining.src`、`Chaining.twin`）：发动的卡，不在场上的卡，场上的魔法陷阱卡或者怪兽 -/
def State.doerCard (s : State) (l : Link) : Option Card :=
  l.card.or ((l.body.map Body.card).or ((l.rise.map Riser.card).or ((l.base.map (·.card)).or
    ((l.mon.bind s.findMon).map (·.2.toCard)))))

/-- `who` 一方没有手卡吗（`Need.noHand`）。写着「没有其他卡」（`Need.other`）的话，从场上回到手卡的那张卡自己不算（按卡名认）：
连锁强制脱出装置让元素英雄 水泡侠回到手卡的话，照样抽 2 张 -/
def Need.bare (n : Need) (s : State) (who : Side) (id : Option Nat) (c : Card) : Bool :=
  (s.player who).hand.isEmpty || (n.other && id.isSome &&
    !((s.me.monsters ++ s.opp.monsters).any fun m => id == some m.id) && (s.player who).hand.map (·.name) == [c.name])

/-- `who` 一方现在满足「……的场合才能把这个效果发动和处理」的条件 `n`（`Need`）吗：`c` 是那张卡，`id` 是场上的那只怪兽的编号。
「这张卡以外的」（`Need.other`）的时候，数场上的卡之前先不看那只怪兽 -/
def Need.ok (n : Need) (s : State) (who : Side) (id : Option Nat) (c : Card) : Bool :=
  (!n.here || (s.me.monsters ++ s.opp.monsters).any fun m => id == some m.id && m.faceUp) &&
    (!n.attack || (s.player who).monsters.any fun m => id == some m.id && m.pos == .attack) &&
    ((!n.grave || (s.player who).grave.contains c) && (!n.noHand || n.bare s who id c)) &&
    (decide (n.oppHand ≤ (s.player who.other).hand.length) && n.lp.all (fun k => decide ((s.player who).lp ≤ k))) &&
    (n.piles.all (·.holds s who) && n.ifs.all (·.holds (if n.other then s.modifyPlayer who fun p =>
      { p with monsters := p.monsters.filter fun m => id != some m.id } else s) who))

/-- **「……的场合才能把这个效果发动和处理」**：结算时条件不满足了（`Need.ok`），这一环的效果不处理。场上的魔法陷阱卡自己的效果
看 `FieldFx.still`（`State.baseOff`）。灵摆怪兽卡发动到灵摆区不是怪兽的效果，不看 -/
def State.needOff (s : State) (l : Link) : Bool :=
  l.base.isNone && !l.card.any (·.isPendulum) && (s.doerCard l).any fun c => !c.needs.ok s l.who l.mon c

/-- 这一环是陷阱卡的发动，结算时效果被无效（`State.trapsOff`；ygopro 的 `EVENT_CHAIN_SOLVING` 时 `NegateEffect`）。
`Card.keepsTarget` 的卡（暗之咒缚）的效果照样处理（只是连着对象，`EFFECT_FLAG_CONTINUOUS_TARGET`），
它的持续效果之后才被无效（`State.auraOff`）。
结算时「发动和处理」的条件不满足（`State.needOff`）的任何一环也一样：效果不处理，发动没有被无效 -/
def State.trapNegated (s : State) (l : Link) : Bool :=
  l.isTrap && s.trapsOff none && !(l.card.any (·.keepsTarget)) || s.needOff l

/-! ### 把自己特殊召唤的效果 -/

/-- 要把自己特殊召唤的卡 `x`（`Riser`）还在原来的地方吗：手卡的话还有这张卡（简化：手卡里有两张一样的卡、离开的是
发动的那一张的话，看成是另一张离开了）；墓地、除外状态的话是现在的第几张（`graveIdx`） -/
def State.riserAt (s : State) (who : Side) (x : Riser) : Option Nat :=
  match x.place with
  | .hand => if (s.player who).hand.contains x.card then some 0 else none
  | .grave i => (graveIdx who s.graveOut i).filter fun j => (s.player who).grave[j]? == some x.card
  | .banished i => (graveIdx who s.banOut i).filter fun j => (s.player who).banished[j]? == some x.card
  | .gone => none

/-- 卡 `x` 现在能把自己特殊召唤吗：还在原来的地方，主要怪兽区放得下，没有「不能特殊召唤」的限制 -/
def State.canRise (s : State) (who : Side) (x : Riser) : Bool :=
  (s.riserAt who x).isSome && s.maySpecial who x.card .effect &&
    placeOk who (s.player who).monsters (s.player who.other).monsters false false .main

/-- `x` 特殊召唤之后的怪兽（编号 `id`）：表侧攻击表示，或者守备表示（`Rise.dfn`；里侧的话是 `Rise.down`）；
原本的攻击力·守备力可能变化（`Rise.made`） -/
def Riser.monster (x : Riser) (spec : MonsterSpec) (id : Nat) : Monster :=
  Monster.doze { id, name := x.card.name, spec, series := x.card.series, summoned := true,
                 pos := if x.rise.dfn then (if x.rise.down then .faceDown else .defense) else .attack,
                 limit := x.rise.lim, outcast := x.rise.ban, made := x.rise.made.on (spec.atk, spec.dfn),
                 sp := some x.place.origin }

/-- 卡 `x` 离开手卡、墓地或者除外状态（现在的第 `j` 张） -/
def Player.release (p : Player) (x : Riser) (j : Nat) : Player :=
  match x.place with
  | .hand => { p with hand := p.hand.erase x.card }
  | .banished _ => { p with banished := p.banished.eraseIdx j }
  | _ => { p with grave := p.grave.eraseIdx j }

/-- 记下卡 `x` 离开了墓地、除外状态的第 `j` 张（`State.graveOut`、`State.banOut`） -/
def State.noteOut (s : State) (who : Side) (x : Riser) (j : Nat) : State :=
  match x.place with
  | .hand => s.noteGrave who []
  | .banished _ => s.noteBan who [j]
  | _ => s.noteGrave who [j]

/-- **把自己特殊召唤**：卡 `x` 从手卡、墓地或者除外状态特殊召唤；不行的话（`State.canRise`）什么都不做 -/
def State.riseUp (s : State) (who : Side) (x : Riser) : State :=
  match s.riserAt who x, x.card.kind with
  | some j, .monster spec =>
    if s.canRise who x then
      let m := x.monster spec s.nextId
      (({ (s.modifyPlayer who (·.release x j)).modifyPlayer who
          fun p => { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, .effect⟩] }
        with nextId := s.nextId + 1 } : State).noteOut who x j).addPending (m.spFires who)
    else s
  | _, _ => s

/-- 把自己特殊召唤的效果的发动被无效：手卡的这张卡被破坏，送去墓地（墓地的卡不能破坏，留在墓地） -/
def State.riseOff (s : State) (who : Side) (x : Riser) : State :=
  if x.place == .hand && (s.player who).hand.contains x.card then
    s.modifyPlayer who fun p => { p with hand := p.hand.erase x.card, grave := p.grave ++ [x.card] }
  else s

/-- 把自己特殊召唤的效果的一环被无效（`State.voided`）：发动无效并破坏、效果无效并破坏的话手卡的这张卡破坏
（`State.riseOff`），别的留在原来的地方（要除外、回到卡组的已经离开了，`State.whisk`） -/
def State.riseVoid (s : State) (who : Side) (x : Riser) : State :=
  if s.voided == .act then s.riseOff who x
  else if s.voided == .broke then ({ s with voided := .act } : State).riseOff who x
  else { s with voided := .act }

/-! ### 发动、效果被无效

无效的一环（`Effect.negateActivation`）处理的时候，被无效的是它下面的一环，接着马上就处理那一环：怎么处理记在
`State.voided` 里。破坏、除外、回到手卡或者卡组的卡在无效的一环处理的时候就离开（`State.whisk`）；发动的魔法陷阱卡的破坏
（送去墓地）在处理被无效的那一环的时候（`State.skipVoid`）。 -/

/-- 只是效果无效的一环（`Voided.fx`）：和效果被无效的陷阱卡一样处理（`State.settleOff`：永续魔法陷阱卡、场地魔法留在场上，
别的送去墓地）；装备魔法没有装备，送去墓地 -/
def State.settleVoid (s : State) (l : Link) : State :=
  if l.card.any (·.kind.isEquip) then s.finishLink l else s.settleOff l

/-- 不处理效果的一环 `l`（`negated`：被无效了）离开连锁：按怎么被无效的（`State.voided`）处理发动的卡 -/
def State.skipVoid (s : State) (negated : Bool) (l : Link) : State :=
  if !negated || s.voided == .act then s.skipLink negated l
  else
    let t : State := { s with voided := .act }
    match s.voided with
    | .act | .kept => t.skipLink true l
    | .fx => t.settleVoid l
    | .broke => t.wreckLink l
    | .moved => t.forgive l

/-- 卡 `cs` 除外、加入手卡（`Player.takeBack`）或者回到卡组（`Player.sink`） -/
def Player.give (p : Player) (to : GraveTo) (cs : List Card) : Player :=
  match to with
  | .banish => { p with banished := p.banished ++ cs }
  | .hand => p.back .hand cs
  | .deck => p.back .deck cs
  | .top => p.back .top cs

/-- 不是除外的话回到持有者的哪里 -/
def GraveTo.home : GraveTo → Home
  | .banish | .hand => .hand
  | .deck => .deck
  | .top => .top

/-- `side` 一方墓地里最后的一张卡 `c` 是第几张 -/
def State.lastGrave (s : State) (side : Side) (c : Card) : Option Nat :=
  (List.range (s.player side).grave.length).reverse.find? fun j => (s.player side).grave[j]? == some c

/-- 场上编号是 `id` 的 `side` 一方的魔法陷阱卡，按 `to` 离开（`none`：破坏） -/
def State.whiskSet (s : State) (to : Option GraveTo) (side : Side) (id : Nat) : State :=
  match to with
  | none => s.removeSpellTraps side (·.id == id)
  | some .banish => s.removeSpellTraps side (·.id == id) true
  | some to =>
    match (s.player side).spellTraps.find? (·.id == id) with
    | some c => s.bounceSpellTrap side c to.home
    | none => s

/-- 场上 `side` 一方的怪兽 `m` 除外、回到手卡或者卡组；不受来源是 `x` 的效果影响的留在场上 -/
def State.whiskMon (s : State) (to : GraveTo) (side : Side) (m : Monster) (x : Option Source) : State :=
  if to == .banish then s.removeMonsters side (s.breaks (killer true x) side (·.id == m.id)) true
  else if s.immune x side m then s
  else s.bounceMonster side m to.home

/-- 发动无效的一环 `v` 的那张卡离开（`to`：`Negation.to`，`none` 是破坏；`x` 是无效它的效果的来源）：
* 发动的魔法陷阱卡：除外、回到手卡或者卡组（破坏的话处理那一环的时候送去墓地，`State.skipVoid`）；
* 场上的魔法陷阱卡自己的效果（`Link.base`）：那张卡，还在场上的话；
* 要把自己特殊召唤的卡：手卡、墓地的那张卡（手卡的破坏见 `State.riseVoid`；墓地的卡不能破坏）；
* 场上的怪兽的效果：那只怪兽，还表侧表示在场上的话（破坏见 `Negation.hits`）；
* 在墓地发动、发动之后还在墓地的卡（`Body.here`）：那张卡。作为代价丢弃、除外了的卡不动 -/
def State.whisk (s : State) (to : Option GraveTo) (v : Link) (x : Option Source) : State :=
  match v.card, v.base, to with
  | some _, _, none => s
  | some c, _, some to => s.modifyPlayer v.who (·.give to [c])
  | none, some b, to => s.whiskSet to v.who b.id
  | none, none, none => s
  | none, none, some to =>
    match v.rise with
    | some y =>
      match s.riserAt v.who y with
      | some j => (s.modifyPlayer v.who fun p => (p.release y j).give to [y.card]).noteOut v.who y j
      | none => s
    | none =>
      match (v.mon.bind s.findMon).filter (·.2.faceUp), v.body with
      | some (w, m), _ => s.whiskMon to w m x
      | none, some b =>
        match if b.here then s.lastGrave v.who b.card else none with
        | some j => (s.modifyPlayer v.who (·.liftGrave to [j])).noteGrave v.who [j]
        | none => s
      | none, none => s

/-- 从 `s` 到 `t`，发动被无效的一环 `v` 的那张卡破坏了（除外、回到手卡或者卡组了）吗：发动的魔法陷阱卡、
手卡里要把自己特殊召唤的卡一定；场上的卡离开了场上的话；墓地的卡离开了墓地的话（在墓地的卡不能破坏） -/
def State.crushed (t s : State) (v : Link) : Bool :=
  v.card.isSome || (v.rise.any fun y => y.place == .hand && (s.player v.who).hand.contains y.card) ||
    (v.base.any fun b =>
      (s.player v.who).spellTraps.any (·.id == b.id) && !(t.player v.who).spellTraps.any (·.id == b.id)) ||
    (v.mon.any fun id => (s.findMon id).isSome && (t.findMon id).isNone) ||
    decide ((t.player v.who).grave.length < (s.player v.who).grave.length)

/-- 无效的一环 `l`（`z`）处理完「破坏那只怪兽」之后（局面 `t`，处理之前是 `s`）：它下面的一环（`State.chain` 的第 2 个）
的卡离开（`State.whisk`；`Negation.spare` 的话不离开），`Negation.ban` 的话对方不能再发动它的同名卡，记下那一环怎么处理 -/
def State.voidLink (t s : State) (z : Negation) (l : Link) : State :=
  match s.chain[1]? with
  | some v =>
    let u := if z.spare then t else t.whisk z.to v l.source
    let u := match if z.ban && u.crushed s v then s.doerCard v else none with
      | some c => u.modifyPlayer l.who.other fun p => { p with locked := p.locked ++ [c.name] }
      | none => u
    { u with voided := z.mark }
  | none => t

/-- 连锁的第 `pos` 环 `l` 的效果处理。`neg` 是已经被无效的各环。返回处理后的局面和被无效的各环。
决斗已经结束（有一方基本分为 0）或者这一环被无效的话，不处理效果（`State.skipVoid`）；
发动效果的怪兽还在场上、效果已经无效的话也不处理（`State.monNegated`，发动没有被无效）；
陷阱卡的效果被人造人-念力震慑者、王宫的通告无效，或者「发动和处理」的条件不满足了的话也不处理（`State.trapNegated`、
`State.settleOff`）。 -/
def State.resolveBody (s : State) (neg : List Nat) (pos : Nat) (l : Link) : State × List Nat :=
  if s.gameOver || pos ∈ neg || s.monNegated l then (s.skipVoid (decide (pos ∈ neg)) l, neg)
  else if s.trapNegated l then (s.settleOff l, neg)
  else
    match l.trig with
    | some e => (((s.lift l).resolveOn l.who (e.toEffect.named l.mon) l.ref l.source).unlift s l, neg)
    | none =>
      match l.effect, l.ref with
      | .negateActivation z, some (.link k victim mon) =>
        let t := if z.bribe then s.modifyPlayer victim (·.draw 1) else s
        -- 怪兽的效果的发动无效的话，「那只怪兽破坏」（`Negation.spare`：不破坏）；别的在 `State.voidLink`
        let t := match z.hits mon with
          | some id => t.destroyFaceUp id l.source
          | none => t
        ((t.voidLink s z l).finishLink l, k :: neg)
      | .negateSummon _ _, some (.link k _ mon) =>
        -- 神之宣告这些卡的另一个时点（`SumWhen.alt`）：和 `negateActivation {}` 一样
        let t := match mon with
          | some id => s.destroyFaceUp id l.source
          | none => s
        ((t.voidLink s {} l).finishLink l, k :: neg)
      | e, r => (((((s.lift l).resolveOn l.who e r l.source).spareFoe l.who l.card).unlift s l).settle s l, neg)

/-! ### 前半句做到了什么（`Did`） -/

/-- 编号是 `id` 的卡（怪兽、魔法陷阱卡）现在在哪一方场上（`none`：不在场上） -/
def State.sideOf (s : State) (id : Nat) : Option Side :=
  [Side.mine, .opp].find? fun w =>
    (s.player w).monsters.any (·.id == id) || (s.player w).spellTraps.any (·.id == id)

/-- 这一环 `l` 的对象是场上的 1 张卡的话，它的编号；两个对象处理方法不同的话（`Duo`）是前一半的 -/
def Link.aimed (l : Link) : Option Nat :=
  match l.ref with
  | some (.monster id) | some (.spellTrap id) | some (.cards [id]) => some id
  | some (.duo a _) => a.ids.head?
  | _ => none

/-- 场上的超量素材一共几张（`Did.stripped`） -/
def State.matCount (s : State) : Nat := ((s.me.monsters ++ s.opp.monsters).map (·.xyzMats.length)).sum

/-- 双方卡组、额外卡组一共几张（`Did.returned`） -/
def State.deckSize (s : State) : Nat :=
  s.me.deck.length + s.me.extra.length + (s.opp.deck.length + s.opp.extra.length)

/-- 双方场上一共几张卡（`Did.fewer`） -/
def State.fieldSize (s : State) : Nat :=
  s.me.monsters.length + s.me.spellTraps.length + (s.opp.monsters.length + s.opp.spellTraps.length)

/-- 双方场上一共几只攻击表示的怪兽（`Did.sunk`） -/
def State.upright (s : State) : Nat := (s.me.monsters ++ s.opp.monsters).countP (·.pos == .attack)

/-- 双方场上一共几只里侧表示的怪兽（`Did.veiled`） -/
def State.veiled (s : State) : Nat := (s.me.monsters ++ s.opp.monsters).countP (!·.faceUp)

/-- 前半句做到了吗（`s` 是这一环处理之前的局面，`t` 是前半句处理之后的） -/
def Did.ok (d : Did) (s t : State) (l : Link) : Bool :=
  match d with
  | .always => true
  | .drained n => l.aimed.any (s.sturdy l.who n)
  | .gone => l.aimed.any fun id => (s.sideOf id).isSome && (t.sideOf id).isNone
  | .landed => decide (s.nextId < t.nextId) && t.hasMonster s.nextId
  | .drew => decide ((t.player l.who).deck.length < (s.player l.who).deck.length)
  | .returned => decide (s.deckSize < t.deckSize)
  | .picked f =>
    match l.ref with
    | some (.card true c _) => f.matches c.lying
    | _ => false
  | .buried => l.aimed.any fun id => (s.findMon id).any (·.2.goesToGrave) && (t.sideOf id).isNone
  | .crushed => s.chain[1]?.any (t.crushed s)
  | .turned => l.aimed.any fun id => (t.findMon id).map (·.2.pos) != (s.findMon id).map (·.2.pos)
  | .stripped => decide (t.matCount < s.matCount)
  | .halted => s.battle.isSome && t.battle.isNone
  | .fewer => decide (t.fieldSize < s.fieldSize)
  | .sunk => decide (t.upright < s.upright)
  | .veiled => decide (s.veiled < t.veiled)
  | .raided => l.who == .opp && t.phase == .battle && decide (s.nextId < t.nextId) && t.hasMonster s.nextId
  | .shifted => (s.me.monsters ++ s.opp.monsters).any (·.pos != .attack)
  | .still => l.aimed.any fun id => (t.findMon id).any (·.2.faceUp)
  | .handed => l.aimed.any fun id => (s.findMon id).all (fun p => !p.2.token && p.2.spec.extra.isNone) &&
      (s.sideOf id).isSome && (t.sideOf id).isNone
  | .swept => decide ((t.player l.who.other).spellTraps.length < (s.player l.who.other).spellTraps.length)
  | .banished => decide (s.me.banished.length + s.opp.banished.length < t.me.banished.length + t.opp.banished.length)
  | .gained => decide ((s.player l.who).hand.length < (t.player l.who).hand.length)
  | .added f =>
    decide ((s.player l.who).hand.countP (f.matches ·.lying) < (t.player l.who).hand.countP (f.matches ·.lying))
  | .tallied => t.me.lp != s.me.lp || t.opp.lp != s.opp.lp
  | .flipped => l.cues.contains .flipped && decide ((t.player l.who).deck.length < (s.player l.who).deck.length)

/-! ### 一环的效果处理 -/

/-- **把自己特殊召唤的效果的处理**（`Rise`）：决斗已经结束的话什么都不做；被无效的话手卡的这张卡破坏
（`State.riseVoid`）；墓地里的这张卡效果无效（`Card.dull`）的话、「发动和处理」的条件不满足了（`State.needOff`）的话什么都不做；否则
* 「把……，那样做的话这张卡特殊召唤」（`Rise.first`）：先处理另外的效果，它什么都没做（对象不在了、不受影响……）的话
  不特殊召唤；`Rise.did` 不成立（要弹回手卡的卡没有回到手卡）的话也不特殊召唤；
* 别的：先特殊召唤，再处理另外的效果；不能特殊召唤的话效果也不处理。
誓约（`Rise.oath`）最后记下来，没有特殊召唤成功也记 -/
def State.riseBody (s : State) (neg : List Nat) (pos : Nat) (l : Link) (x : Riser) : State × List Nat :=
  if s.gameOver then (s, neg)
  else if pos ∈ neg then (s.riseVoid l.who x, neg)
  else if x.card.dull.isSome || s.needOff l then (s, neg)
  else
    let t :=
      if x.rise.first then
        let u := (s.resolveBody neg pos l).1
        if u = s then s else if x.rise.did.ok s u l then u.riseUp l.who x else u
      else if s.canRise l.who x then ((s.riseUp l.who x).resolveBody neg pos l).1
      else s
    (t.modifyPlayer l.who (·.swearOath x.rise.oath), neg)

/-- 一环的效果处理：把自己特殊召唤的效果（`State.riseBody`）和别的（`State.resolveBody`） -/
def State.linkBody (s : State) (neg : List Nat) (pos : Nat) (l : Link) : State × List Nat :=
  match l.rise with
  | some x => s.riseBody neg pos l x
  | none => s.resolveBody neg pos l

/-- 对方场上的怪兽的编号（`Attack.foes`） -/
def State.foeIds (s : State) : List Nat := s.opp.monsters.map (·.id)

/-- 攻击宣言之后（伤害步骤之前），攻击的怪兽已经不能继续攻击的话，记下这次攻击停止了（`Attack.stopped`）：不在自己场上了
（离场、控制权变了），或者现在不能进行攻击（`State.attackable`、`State.crowded`）；还能攻击，但是对方场上的怪兽和选择攻击对象的
时候不一样了（`Attack.foes`），或者是直接攻击、现在不能直接攻击了（`State.canDirect`），或者攻击次数不允许这次攻击了
（`State.stays`：可以攻击 2 次的怪兽第 2 次攻击时效果被无效）的话，记下要重新选择攻击对象（`Attack.rolled`）。
连锁的每一环结算之后看一次，之后恢复了也不算（ygopro 的 `field::adjust_all` 里的「attack cancel」） -/
def State.stopAttack (s : State) : State :=
  match s.battle with
  | some b =>
    if b.step == .declared then
      if !(s.me.monster? b.attacker).any (fun a => s.attackable .mine a && !s.crowded a) then
        { s with battle := some { b with stopped := true } }
      else if s.foeIds != b.foes || (b.target.isNone && !(s.me.monster? b.attacker).any (s.staysDirect b)) ||
          !(s.me.monster? b.attacker).any (s.stays · b.target) then
        { s with battle := some { b with rolled := true } }
      else s
    else s
  | none => s

/-! ### 场上的卡看别的卡的诱发效果 -/

/-- 按给与的战斗伤害 `n` 算好的效果：「回复给与的战斗伤害的数值」（`TrigEffect.hurtGain`）变成回复 `n`，
「给与对方那个数值的伤害」（`TrigEffect.hurtBurn`）变成给与 `n` 点伤害，别的效果不变 -/
def TrigEffect.withHurt (n : Nat) : TrigEffect → TrigEffect
  | .hurtGain => .gainLP n
  | .hurtBurn => .damage n 0
  | e => e

def Pend.withHurt (n : Nat) (p : Pend) : Pend := { p with effect := p.effect.withHurt n }

/-- 「那些怪兽变成里侧守备表示」（`HideWho.fresh`）的诱发效果记下召唤成功的那些怪兽的编号 `ids`（`Hide.ids`），别的效果不变。
入魔梦魇骑士 -/
def TrigEffect.withNew (ids : List Nat) : TrigEffect → TrigEffect
  | .toFaceDown h => if h.who == .fresh then .toFaceDown { h with ids := some ids } else .toFaceDown h
  | e => e

def Pend.withNew (ids : List Nat) (p : Pend) : Pend := { p with effect := p.effect.withNew ids }

/-- 每有 1 张卡（`SentWatch.each`）：回复的数值乘以张数 `n`，别的效果不变。魂吸收 -/
def TrigEffect.times (n : Nat) : TrigEffect → TrigEffect
  | .gainLP k => .gainLP (k * n)
  | e => e

def Pend.times (n : Nat) (p : Pend) : Pend := { p with effect := p.effect.times n }

/-- 怪兽出场的方法（`Happening.arrive`） -/
inductive Arrival where
  /-- 通常召唤、再度召唤 -/
  | normal
  | flip
  /-- 盖放怪兽（ygopro 的 `EVENT_MSET`） -/
  | set
  /-- 特殊召唤：方法，是不是从手卡（`hand`）、从哪一方的墓地（`grave`）、从卡组（`deck`）特殊召唤的，哪一方进行的
  （`by`；别的召唤都是回合玩家进行的） -/
  | special (how : SpHow) (hand : Bool := false) (grave : Option Side := none) («by» : Side := .mine)
      (deck : Bool := false)
  deriving Repr, DecidableEq

/-- 场上发生的一件事（ygopro 的事件），场上的魔法陷阱卡（`FieldTrig`）、怪兽（`Watch`）的诱发效果看它 -/
inductive Happening where
  /-- 这些怪兽（在哪一方场上）同时召唤成功 -/
  | arrive (how : Arrival) (ms : List (Side × Monster))
  /-- `side` 一方的怪兽 `m` 给与了对方 `n` 点战斗伤害 -/
  | damage (side : Side) (m : Monster) (n : Nat)
  /-- `side` 一方的怪兽 `m` 战斗破坏了对方的怪兽 `foe`，送去了墓地；`m` 还在场上 -/
  | kill (side : Side) (m foe : Monster)
  /-- 这些怪兽进行的战斗的伤害计算后 -/
  | fought (ms : List (Side × Monster))
  /-- 这些怪兽（攻击的怪兽、攻击对象）的攻击宣言 -/
  | attack (ms : List (Side × Monster))
  /-- `side` 一方的怪兽 `m` 被选择为攻击对象（攻击宣言时，重新选择了攻击对象时） -/
  | aimed (side : Side) (m : Monster)
  /-- 这些怪兽同时离场（`State.losses`）；`by` 是用效果让它们离场的一方（`none`：战斗、代价、召唤的素材） -/
  | lost («by» : Option Side) (xs : List Loss)
  /-- 这些卡同时送去了墓地（或者离开了场上、除外了、从卡组加入了手卡）：它们自己的「这张卡被送去墓地的场合」的效果看
  （`State.burialNotices`），看「卡被送去墓地时」「卡被除外时」的别的卡也看（`FieldWhen.sent`）；
  `by` 是用效果送去的一方（`none`：战斗、代价、召唤的素材） -/
  | fell («by» : Option Side) (xs : List Fell)
  /-- 这些表侧表示的怪兽（在哪一方场上）变成了里侧表示（`State.sunk`） -/
  | hid (ms : List (Side × Monster))
  /-- `side` 一方受到了 `n` 点战斗伤害，是代替对方受的（`TollHow.mirror`；不是对方的怪兽给与的） -/
  | harmed (side : Side) (n : Nat)
  deriving Repr, DecidableEq

/-- 场上还有别的表侧表示的怪兽和 `m` 同样是仪式、融合、同调或者超量怪兽吗（`SumWatch.twin`） -/
def State.twinOf (s : State) (m : Monster) : Bool :=
  (s.me.monsters ++ s.opp.monsters).any fun x => x.id != m.id && x.faceUp &&
    [MonType.ritual, .fusion, .synchro, .xyz].any fun k => m.isType k && x.isType k

/-- `who` 的卡看的 `w` 包含这种出场方法吗 -/
def SumWatch.takes (w : SumWatch) (who : Side) : Arrival → Bool
  | .normal => w.normal && (!w.foe || who == .opp) && (!w.own || who == .mine)
  | .flip => w.flip && (!w.foe || who == .opp) && (!w.own || who == .mine)
  | .set => w.normal && (w.set || w.tributes != 0) && (!w.foe || who == .opp) && (!w.own || who == .mine)
  | .special how hand grave side deck =>
    w.special && (w.hows.isEmpty || w.hows.contains how) && (!w.fromHand || hand) &&
      (!w.fromGrave || grave == some who) && (!w.foe || side == who.other) && (!w.fromDeck || deck) &&
      (!w.own || side == who)

/-- `who` 的卡看的 `w` 对怪兽 `ms` 的出场（方法是 `a`）成立吗：召唤的怪兽里有满足条件的 -/
def SumWatch.sees (w : SumWatch) (s : State) (who : Side) (a : Arrival) (ms : List (Side × Monster)) : Bool :=
  w.takes who a && ((!w.single || ms.length == 1) &&
    decide (w.least ≤ 1 ∨ w.least ≤ ms.countP fun x => w.f.matches who x.1 x.2)) &&
    ms.any fun x => w.f.matches who x.1 x.2 && decide (w.tributes ≤ x.2.tribs) &&
      ((!w.twin || s.twinOf x.2) && (w.born.isNone || x.2.sp == w.born))

/-- `who` 的卡看的 `h` 包含怪兽 `x` 的这种离场吗（`by`：`Happening.lost`）。攻击的总是回合玩家的怪兽，所以
「被对方怪兽的攻击破坏」（`LossHow.struck`）就是回合玩家的对方的怪兽在他自己场上被战斗破坏 -/
def LossHow.ok (h : LossHow) (who : Side) («by» : Option Side) (x : Loss) : Bool :=
  match h with
  | .any => true
  | .destroyed => x.broke
  | .battle => x.broke && x.why == .battle
  | .effect => x.broke && x.why == .effect
  | .byFoe b => x.broke && ((b && x.why == .battle) || (x.why == .effect && «by» == some who.other))
  | .struck => x.broke && ((x.why == .battle && who == .opp && x.side == .opp) ||
    (x.why == .effect && «by» == some who.other))

/-- `who` 的卡看的 `w` 对怪兽 `x` 的离场成立吗。送去墓地的怪兽按卡上写的等级看（ygopro 的脚本看的是墓地里的卡） -/
def LossWatch.sees (w : LossWatch) (who : Side) («by» : Option Side) (x : Loss) : Bool :=
  w.how.ok who «by» x && (!w.grave || x.grave) && (!w.home || (x.side == who) == !x.mon.foreign) &&
    w.f.matches who x.side (if w.grave then { x.mon with lvs := [] } else x.mon)

/-- 卡 `x` 送去墓地（离场、除外）的原因是「……」吗（`by`：`Happening.fell`）；只看送去墓地本身的事（`Cause.plain`） -/
def BuryHow.plain (h : BuryHow) («by» : Option Side) (x : Fell) : Bool :=
  match h with
  | .any => true
  | .effect b => if x.why == .battle then b else by.isSome && x.why != .rule
  | .foe b => if x.why == .battle then b else «by» == some x.who.other && x.why != .rule
  | .broken => x.broke
  | .offBattle => x.why != .battle
  | .broke b f o => x.broke && ((b && x.why == .battle) || (f && x.why == .effect && (!o || «by» == some x.who.other)))
  | .released e => x.why == .released && x.from != .mats && (!e || by.isSome)
  | .detached => «by».isNone && x.from == .mats && x.why == .released
  | .discarded .. | .used .. | .fee _ => false

/-- 卡 `x` 的事是「……」吗：送去墓地（离场、除外）的原因对（`BuryHow.plain`）；作为素材召唤的怪兽召唤成功时，方法和怪兽都对，
卡在墓地或者除外状态（`BuryHow.used`）；为发动怪兽的效果送去墓地的话，那张怪兽卡对（`BuryHow.fee`） -/
def BuryHow.ok (h : BuryHow) («by» : Option Side) (x : Fell) : Bool :=
  match x.cause with
  | .plain => h.plain «by» x
  | .made d =>
    match h with
    | .used hows f => (x.grave || x.ban) && hows.contains d.how && f.matches d.card
    | _ => false
  | .fee c =>
    match h with
    | .fee f => x.grave && f.matches c
    | _ => false

/-- `who` 的卡看的 `w` 对卡 `x` 成立吗：送去了墓地（`ban` 的话除外了），从那里来，原因、卡、持有者、之前的控制者都对 -/
def SentWatch.sees (w : SentWatch) (who : Side) («by» : Option Side) (x : Fell) : Bool :=
  (if w.ban then x.ban && !(w.shown && x.down) else x.grave) && (w.from.isEmpty || w.from.contains x.from) &&
    w.how.ok «by» x && w.f.matches x.card && w.whose.all (fun o => (o == .mine) == (x.who == who)) &&
    w.held.all (fun o => (o == .mine) == (x.side == who)) && (!w.toss || x.toss)

/-- 编号是 `id` 的卡看得到 `h` 吗：召唤的怪兽看不到自己的召唤（「这张卡以外的怪兽」），怪兽离场之后才出场的卡看不到 -/
def Happening.fresh (h : Happening) (id : Nat) : Bool :=
  match h with
  | .arrive _ ms => ms.all (·.2.id != id)
  | .lost _ xs => xs.all (id < ·.before)
  | _ => true

/-- `h` 说的就是编号是 `id` 的怪兽自己的召唤、战斗吗（`Watch.me`） -/
def Happening.about (h : Happening) (id : Nat) : Bool :=
  match h with
  | .arrive _ ms | .fought ms | .attack ms | .hid ms => ms.any (·.2.id == id)
  | .damage _ m _ | .kill _ m _ | .aimed _ m => m.id == id
  | .lost .. | .fell .. | .harmed .. => false

/-- 编号是 `id` 的怪兽的诱发效果 `w` 看得到 `h` 吗：只看自己的（`Watch.me`）的话要是它自己的事，不然不能是它自己的召唤
（`Happening.fresh`） -/
def Watch.looks (w : Watch) (h : Happening) (id : Nat) : Bool := if w.me then h.about id else h.fresh id

/-- 发生了 `h` 是 `who` 的卡的诱发效果的时点 `t` 吗 -/
def FieldWhen.sees (t : FieldWhen) (s : State) (who : Side) (h : Happening) : Bool :=
  match t, h with
  | .summon w, .arrive a ms => w.sees s who a ms
  | .damage f, .damage side m _ => side == who && f.matches who side m
  | .kill f, .kill side m _ => side == who && f.matches who side m
  | .fought f, .fought ms => ms.any fun x => x.1 == who && f.matches who x.1 x.2
  | .attack f both, .attack ms =>
    (!both || decide (2 ≤ ms.length)) && ms.any fun x => x.1 == who && f.matches who x.1 x.2
  | .foeAttack direct any came f aim, .attack ms => (any || who == .opp) &&
      (!direct || ms.length == 1 || aim.any fun g => ms[1]?.any fun x => g.matches who x.1 x.2) &&
      (came == .any || ms.any fun x => x.1 == .mine && came.ok x.2.sp) &&
      f.all fun f => ms.head?.any fun x => f.matches who x.1 x.2
  | .declares f down _, .attack ms => (ms.head?.any fun x => x.1 == who && f.matches who x.1 x.2) &&
      (!down || ms[1]?.any (·.2.pos != .attack))
  | .attacks direct, .attack ms => who == .mine && direct.all (· == (ms.length == 1))
  | .targeted f _, .aimed side m => side == who && f.matches who side m
  | .hurt _, .damage side _ _ => side == who.other
  | .hurt _, .harmed side _ => side == who
  | .lost w, .lost side xs => xs.any (w.sees who side)
  | .hid alone, .hid ms => ms.any (·.1 == who) && (!alone || !(s.player who).monsters.any (·.faceUp))
  | .sent w, .fell side xs => xs.any (w.sees who side)
  | _, _ => false

/-- 发生了 `h` 是 `who` 的装备着编号是 `on` 的怪兽的装备卡的时点 `w` 吗 -/
def WornWhen.sees (w : WornWhen) (who : Side) (on : Option Nat) (h : Happening) : Bool :=
  match w, h with
  | .hits, .damage side m _ => side == who && on == some m.id
  | .slays own, .kill side m _ => (!own || side == who) && on == some m.id
  | _, _ => false

/-- 发生了 `h` 是 `who` 的魔法与陷阱区的卡 `c` 的诱发效果的时点 `t` 吗：装备卡看装备的怪兽的（`FieldWhen.worn`）看
`SetCard.attached`，别的看 `FieldWhen.sees` -/
def SetCard.sees (c : SetCard) (t : FieldWhen) (s : State) (who : Side) (h : Happening) : Bool :=
  match t with
  | .worn w => w.sees who c.attached h
  | _ => t.sees s who h

/-- 「每有 1 张卡」的时点（`SentWatch.each`）：`h` 里有几张满足的；别的时点是 1 -/
def FieldWhen.tally (t : FieldWhen) (who : Side) (h : Happening) : Nat :=
  match t, h with
  | .sent w, .fell side xs => if w.each then xs.countP (w.sees who side) else 1
  | _, _ => 1

/-- 送去墓地（除外）之后又发生了别的事：「……时，可以……」的效果错过时点（`Fell.missed`；作为代价、素材） -/
def Happening.missed (h : Happening) : Bool :=
  match h with
  | .fell _ xs => xs.all (·.missed)
  | _ => false

/-- 时点 `t` 的诱发效果发动的时候还要成立的条件（ygopro 的 `chk==0`）：「自己场上没有表侧表示怪兽存在的场合」 -/
def FieldWhen.now (t : FieldWhen) (s : State) (who : Side) : Bool :=
  match t with
  | .hid true => !(s.player who).monsters.any (·.faceUp)
  | _ => true

/-- 「这张卡攻击宣言时」「这张卡被选择为攻击对象时」：编号是 `id` 的怪兽是那只怪兽吗（「自己场上的别的怪兽被选择为
攻击对象时」反过来，不能是那只怪兽；「自己场上的……怪兽被选择为攻击对象时」是哪只都可以；「这张卡以外的……怪兽攻击
宣言时」也不能是那只怪兽）；别的时点不看 -/
def FieldWhen.own (t : FieldWhen) (h : Happening) (id : Nat) : Bool :=
  match t, h with
  | .attacks _, .attack ms => ms.head?.any (·.2.id == id)
  | .targeted _ self, .aimed _ m => self.all (· == (m.id == id))
  | .declares _ _ other, .attack ms => !other || !ms.head?.any (·.2.id == id)
  | _, _ => true

/-- 「自己受到战斗伤害时」只看这张卡进行的战斗的（`FieldWhen.hurt`）：怪兽 `m` 在进行的战斗里吗，写着「没有被破坏」的话还要
没有要被战斗破坏（`Monster.doomed`）。别的时点不看 -/
def FieldWhen.fights (t : FieldWhen) (s : State) (m : Monster) : Bool :=
  match t with
  | .hurt (some whole) => (s.battle.any fun b => b.attacker == m.id || b.target == some m.id) && !(whole && m.doomed)
  | _ => true

/-- 改变（重新选择）攻击对象之后的响应窗口（`Event.replayed`） -/
def Event.isReplayed : Event → Bool
  | .replayed _ => true
  | _ => false

/-- 现在在伤害步骤里吗：战斗进行到伤害步骤了，或者是战斗之后的诱发效果、战斗破坏之后的窗口（`Event.inDamage`） -/
def State.inDamage (s : State) : Bool := s.battle.any (·.step != .declared) || s.window.any Event.inDamage

/-- 同调怪兽 -/
def Monster.isSynchro (m : Monster) : Bool :=
  match m.spec.extra with
  | some (.synchro ..) => true
  | _ => false

/-- `who` 一方的诱发效果的发动条件 `c` 现在成立吗 -/
def State.trigCond (s : State) (who : Side) : TrigCond → Bool
  | .free => true
  | .alone => (s.player who).monsters.length == 1
  | .oppHas => !(s.player who.other).monsters.isEmpty
  | .control f => (s.player who).monsters.any fun m => m.faceUp && f.matches m.seen
  | .mates f => decide (2 ≤ (s.player who).monsters.countP fun m => m.faceUp && f.matches m.seen)
  | .synchro => (s.me.monsters ++ s.opp.monsters).any fun m => m.faceUp && m.isSynchro
  | .foe pos f =>
    match s.foe who with
    | some d => pos.contains d.pos && f.matches who who.other d
    | none => false
  | .foeFx => (s.foe who).any fun d => !(d.isType .normal || d.spec.plain)
  | .attacked => who == .opp
  | .noBattle => s.phase != .battle
  | .noDamage => !s.inDamage
  | .felled foe => (if foe then s.foe who else (s.foe who).bind fun _ => s.fighter who).any (·.doomed)
  | .hidden => who == .opp && (s.fighter .opp).isSome && s.battle.any (·.hidden)
  | .standing => (s.fighter who).isSome
  | .outlasts =>
    who == .opp &&
      match s.fighter .opp, s.fighter .mine with
      | some d, some a => d.pos == .defense && decide (s.atkOf .mine a < s.defOf .opp d)
      | _, _ => false
  | .overpowers =>
    match s.foe who, s.fighter who with
    | some d, some m => d.faceUp && !d.spec.isLink && decide (s.defOf who.other d ≤ s.atkOf who m)
    | _, _ => false
  | .and a b => s.trigCond who a && s.trigCond who b
  | .ally f => (s.player who).monsters.any fun m =>
      m.faceUp && f.matches m.seen && (s.fighter who).all fun x => x.id != m.id
  | .field f => [Side.mine, .opp].any fun side => (s.player side).monsters.any (f.matches who side)
  | .hunted => who == .mine && s.battle.any (·.target.isSome)
  | .spared => (s.foe who).any (!·.doomed)
  | .place n => s.environment n
  | .outgunned =>
    match s.foe who, s.fighter who with
    | some d, some m => d.faceUp && decide (s.atkOf who m < s.atkOf who.other d)
    | _, _ => false
  | .bare => (s.fighter who).any (·.xyzMats.isEmpty)
  | .upright => (s.fighter who).any (·.pos == .attack)
  -- 只在诱发时看（`TrigCond.posed`）
  | .beat _ | .braced => true

/-- `who` 的魔法与陷阱区的卡 `c` 的第 `k` 个效果（诱发效果 `t`）在 `h` 发生时诱发吗：表侧表示，时点对（`SetCard.sees`、
`Happening.fresh`），这回合还能用（`SetCard.spent`、`State.used`），「自己手卡是 0 张的场合」，没有人造人-念力震慑者让
陷阱卡不能发动；选发效果在伤害步骤里不诱发（`FieldTrig.damage` 的除外） -/
def State.fieldTrigOk (s : State) (who : Side) (c : SetCard) (k : Nat) (t : FieldTrig) (h : Happening) : Bool :=
  c.faceUp && c.sees t.when s who h && !(t.once && c.spent.contains k) &&
    !(t.nameOnce && s.used.contains (who, c.card.name, .trigger)) && (!t.noHand || (s.player who).hand.isEmpty) &&
    !(c.card.kind.isTrap && s.jinzoOn) && !(t.optional && !t.damage && s.inDamage) &&
    (h.fresh c.id && !(t.canMiss && h.missed)) &&
    t.ifControl.all (·.holds s who)

/-- 战斗破坏的怪兽 `m` 的数值（`FoeStat`）：卡上写的攻击力（的一半）、守备力、等级 × `n`、攻击力和守备力里高的 -/
def FoeStat.of : FoeStat → Monster → Nat
  | .atk half, m => if half then m.spec.atk / 2 else m.spec.atk
  | .dfn, m => m.spec.dfn
  | .level n, m => m.spec.level * n
  | .top, m => max m.spec.atk m.spec.dfn

/-- 按战斗破坏的怪兽 `foe` 算好的效果：「给与（回复）被破坏的怪兽的数值」（`TrigEffect.foe`）变成给与伤害
（回复基本分），别的效果不变 -/
def TrigEffect.withFoe (foe : Monster) : TrigEffect → TrigEffect
  | .foe st gain => if gain then .gainLP (st.of foe) else .damage (st.of foe) 0
  | .graves g => .graves (if g.foe then { g with own := some foe.toCard.name } else g)
  | e => e

def Pend.withFoe (foe : Monster) (p : Pend) : Pend := { p with effect := p.effect.withFoe foe }

/-- `who` 的场上的卡 `c` 的第 `k` 个效果（诱发效果 `t`）在 `h` 发生时诱发了：记着那张卡和这个效果（`Pend.base`）；
「回复给与的战斗伤害的数值」按这次的伤害算好（`Pend.withHurt`），「每有 1 张」按这次的张数算好（`Pend.times`），
「给与被破坏的怪兽的攻击力的伤害」按破坏的怪兽算好（`Pend.withFoe`） -/
def FieldTrig.pend (t : FieldTrig) (who : Side) (c : SetCard) (k : Nat) (h : Happening) : Pend :=
  let p : Pend := { who, name := c.card.name, effect := t.effect, optional := t.optional, once := t.nameOnce,
                    canMiss := t.canMiss, spellFx := true, cost := t.cost,
                    base := some { id := c.id, card := c.card, fx := t.fx, spent := [k] } }
  match h with
  | .damage _ _ n | .harmed _ n => p.withHurt n
  | .fell .. => p.times (t.when.tally who h)
  | .kill _ _ foe => p.withFoe foe
  | _ => p

/-- 是怪兽特殊召唤成功吗（`Pend.onSpecial`） -/
def Happening.isSpecial : Happening → Bool
  | .arrive (.special ..) _ => true
  | _ => false

/-- `who` 的怪兽 `m` 看别的卡的诱发效果 `w` 在 `h` 发生时诱发了：记着那只怪兽（`Pend.mon`）和这个效果（`Pend.watch`） -/
def Watch.pend (w : Watch) (who : Side) (m : Monster) (h : Happening) : Pend :=
  let p : Pend := { who, name := m.name, effect := w.effect, optional := w.optional, once := w.once || w.nameOnce,
                    canMiss := w.canMiss, mon := some m.id, watch := some w, follow := w.follow, cost := w.cost,
                    cond := w.cond,
                    onSpecial := h.isSpecial }
  match h with
  | .damage _ _ n | .harmed _ n => p.withHurt n
  | .arrive _ ms => p.withNew (ms.map (·.2.id))
  | _ => p

/-- `who` 的怪兽 `m` 看别的卡的诱发效果 `w` 在 `h` 发生时诱发吗：表侧表示（召唤之际的不算），时点对（`FieldWhen.sees`、
`FieldWhen.own`、`Watch.looks`），是攻击表示（`Watch.attack`、`Watch.ready`），这回合还能用（`Pend.mark`）；选发效果在伤害步骤里不诱发
（`Watch.damage` 的除外）；条件 `Watch.cond` 要成立（发动的时候还要再看，`State.trigRef`）。效果无效的怪兽照样诱发，
不处理（`State.monNegated`） -/
def State.watchOk (s : State) (who : Side) (m : Monster) (w : Watch) (h : Happening) : Bool :=
  m.faceUp && !s.summoningIds.contains m.id && w.when.sees s who h && (w.when.own h m.id && w.when.fights s m) &&
    (w.looks h m.id && !(w.canMiss && h.missed)) &&
    (!(w.attack || w.ready) || m.pos == .attack) &&
    (!((w.once || w.nameOnce) && s.used.contains (w.pend who m h).mark) && !(w.optional && !w.damage && s.inDamage)) &&
    s.trigCond who w.cond

/-- `h` 发生时 `who` 场上的魔法陷阱卡诱发的效果（`State.fieldTrigOk`、`FieldTrig.pend`） -/
def State.fieldNotices (s : State) (who : Side) (h : Happening) : List Pend :=
  (s.player who).spellTraps.flatMap fun c =>
    (c.card.fieldTrig.zipIdx c.card.fieldFx.length).filterMap fun x =>
      if s.fieldTrigOk who c x.2 x.1 h then some (x.1.pend who c x.2 h) else none

/-- `h` 发生时 `who` 场上的怪兽看别的卡的诱发效果（`MonsterSpec.watches`、`State.watchOk`、`Watch.pend`） -/
def State.watchNotices (s : State) (who : Side) (h : Happening) : List Pend :=
  (s.player who).monsters.flatMap fun m =>
    m.spec.watches.filterMap fun w => if s.watchOk who m w h then some (w.pend who m h) else none

/-- `h` 发生之前卡 `c` 已经在 `who` 的墓地 `grave` 里了吗：刚离场送去墓地的不算（里面这样的卡比这次送去的多） -/
def Happening.earlier (h : Happening) (who : Side) (grave : List Card) (c : Card) : Bool :=
  match h with
  | .lost _ xs => decide ((xs.countP fun x =>
      x.grave && (x.side == who) == !x.mon.foreign && x.mon.toCard == c) < grave.countP (· == c))
  | .fell _ xs => decide ((xs.countP fun x => x.grave && x.who == who && x.card == c) < grave.countP (· == c))
  | _ => true

/-- 这回合 `who` 用过卡名是 `n` 的卡的哪一个效果吗（「这个卡名的效果 1 回合只能有 1 次使用其中任意 1 个」）。
召唤规则的特殊召唤不是效果 -/
def State.anyUsed (s : State) (who : Side) (n : String) : Bool :=
  s.used.any fun u => u.1 == who && u.2.1 == n && u.2.2 != .proc

/-- `who` 的卡 `c`（在手卡，或者 `g` 为真时在墓地）把自己特殊召唤的诱发效果 `r`（时点和另外的效果 `w`）在 `h` 发生时诱发吗：
能从这里发动（`Rise.hand`、`Rise.grave`），时点对（`FieldWhen.sees`；墓地的卡之前就在墓地里，`Happening.earlier`），
条件成立（`Rise.cond`），「1 回合 1 次」还没有用过（和别的效果一共 1 次的话哪一个都没有用过，`Rise.shared`），不在伤害步骤里
（`Watch.damage` 的除外），没有错过时点（`Happening.missed`） -/
def State.riseOn (s : State) (who : Side) (g : Bool) (h : Happening) (c : Card) (r : Rise) (w : Watch) : Bool :=
  (if g then r.grave else r.hand) && w.when.sees s who h &&
    ((!g || h.earlier who (s.player who).grave c) && !(w.canMiss && h.missed)) &&
    !(r.once && if r.shared then s.anyUsed who c.name else s.used.contains (who, c.name, .rise)) &&
    (w.damage || !s.inDamage) &&
    (s.seenBy who).procCond r.cond

/-- `who` 的手卡或者墓地的卡 `c` 把自己特殊召唤的诱发效果在 `h` 发生时诱发了（`Pend.rise`） -/
def Rise.pend (r : Rise) (w : Watch) (who : Side) (g : Bool) (h : Happening) (c : Card) : Pend :=
  let p : Pend := { who, name := c.name, effect := w.effect, optional := true, once := r.once, canMiss := w.canMiss,
                    rise := some { card := c, place := if g then .grave 0 else .hand, rise := r }, follow := r.follow,
                    key := if r.shared then some .trigger else none, cost := w.cost, onSpecial := h.isSpecial }
  match h with
  | .damage _ _ n | .harmed _ n => p.withHurt n
  | _ => p

/-- `who` 的手卡或者墓地的卡 `c` 在 `h` 发生时诱发的效果（`State.riseOn`、`Rise.pend`） -/
def State.riseNotice (s : State) (who : Side) (g : Bool) (h : Happening) (c : Card) : Option Pend :=
  match c.kind with
  | .monster spec =>
    match spec.rise with
    | some r => r.on.bind fun w => if s.riseOn who g h c r w then some (r.pend w who g h c) else none
    | none => none
  | _ => none

/-- `who` 的墓地的卡 `c` 在墓地诱发的效果 `g`（时点和效果 `w`，`GraveFx.on`）在 `h` 发生时诱发吗：时点对（`FieldWhen.sees`），
之前就在墓地里（`Happening.earlier`：和被破坏的卡一起送去墓地的看不到），「1 回合 1 次」还没有用过（和别的效果一共 1 次的话
哪一个都没有用过，`GraveFx.share`），不在伤害步骤里（`Watch.damage` 的除外），没有错过时点，
「自己回合」「对方回合」「自己墓地有别的……」「送去墓地的回合不能发动」和别的条件成立 -/
def State.graveOn (s : State) (who : Side) (h : Happening) (c : Card) (g : GraveFx) (w : Watch) : Bool :=
  (w.when.sees s who h && h.earlier who (s.player who).grave c && !(w.canMiss && h.missed)) &&
    !(g.once && if g.share then s.anyUsed who c.name else s.used.contains (who, c.name, .grave)) &&
    (w.damage || !s.inDamage) &&
    ((!g.myTurn || who == .mine) && (!g.oppTurn || who == .opp) && g.timely c.old &&
      ((g.ifGrave.all fun f => ((s.player who).grave.erase c).any (f.matches ·.lying)) &&
        (s.seenBy who).procCond g.cond))

/-- `who` 的墓地的卡 `c` 在墓地诱发的效果在 `h` 发生时诱发了：魔法陷阱卡的是魔法陷阱卡的效果（`Pend.spellFx`） -/
def GraveFx.pend (g : GraveFx) (w : Watch) (who : Side) (h : Happening) (c : Card) : Pend :=
  let p : Pend := { who, name := c.name, effect := w.effect, optional := true, once := g.once, canMiss := w.canMiss,
                    spellFx := !c.isMonster, key := some (if g.share then .trigger else .grave), follow := w.follow,
                    cost := w.cost, onSpecial := h.isSpecial }
  match h with
  | .damage _ _ n | .harmed _ n => p.withHurt n
  | _ => p

/-- `who` 的墓地的卡 `c` 在 `h` 发生时诱发的效果（`State.graveOn`、`GraveFx.pend`） -/
def State.graveNotice (s : State) (who : Side) (h : Happening) (c : Card) : Option Pend :=
  match c.tomb with
  | some g => g.on.bind fun w => if s.graveOn who h c g w then some (g.pend w who h c) else none
  | none => none

/-- 卡 `c` 在手卡诱发的效果（`MonsterSpec.palm`） -/
def Card.palm (c : Card) : Option Watch :=
  match c.kind with
  | .monster spec => spec.palm
  | _ => none

/-- `who` 的手卡的卡 `c` 在手卡诱发的效果 `w`（`Card.palm`）在 `h` 发生时诱发吗：时点对（`FieldWhen.sees`），没有错过时点，
「这个卡名的这个效果 1 回合只能使用 1 次」还没有用过，不在伤害步骤里（`Watch.damage` 的除外），条件（`Watch.cond`）成立 -/
def State.palmOn (s : State) (who : Side) (h : Happening) (c : Card) (w : Watch) : Bool :=
  (w.when.sees s who h && !(w.canMiss && h.missed)) &&
    !(w.nameOnce && s.used.contains (who, c.name, .palm)) && (w.damage || !s.inDamage) && s.trigCond who w.cond

/-- `who` 的手卡的卡 `c` 在手卡诱发的效果 `w` 在 `h` 发生时诱发了（`Pend.key` 是 `.palm`） -/
def Watch.palmPend (w : Watch) (who : Side) (h : Happening) (c : Card) : Pend :=
  let p : Pend := { who, name := c.name, effect := w.effect, optional := true, once := w.nameOnce, canMiss := w.canMiss,
                    key := some .palm, follow := w.follow, cost := w.cost, cond := w.cond, onSpecial := h.isSpecial }
  match h with
  | .damage _ _ n | .harmed _ n => p.withHurt n
  | _ => p

/-- `who` 的手卡的卡 `c` 在 `h` 发生时在手卡诱发的效果（`State.palmOn`、`Watch.palmPend`） -/
def State.palmNotice (s : State) (who : Side) (h : Happening) (c : Card) : Option Pend :=
  c.palm.bind fun w => if s.palmOn who h c w then some (w.palmPend who h c) else none

/-- `h` 发生时 `who` 的手卡和墓地里诱发的效果：把自己特殊召唤的，在墓地诱发的（`GraveFx.on`），在手卡诱发的
（`MonsterSpec.palm`）。前两种有几张一样的卡的话只算一张（简化：手卡的每条连锁本来就只能用一个，`State.riseGone`；
墓地里的 ygopro 每张都可以发动）；在手卡诱发的每张都可以发动 -/
def State.riseNotices (s : State) (who : Side) (h : Happening) : List Pend :=
  ((s.player who).hand.filterMap (s.riseNotice who false h)).eraseDups ++
    ((((s.player who).grave.filterMap (s.riseNotice who true h)).eraseDups ++
      ((s.player who).grave.filterMap (s.graveNotice who h)).eraseDups) ++
        (s.player who).hand.filterMap (s.palmNotice who h))

/-- 卡 `x` 去的地方对吗：「送去墓地」（`Burial.grave`），「被除外」（`Burial.ban`），「从场上离开」（`Burial.away`），
「表侧表示的这张卡」「反转过的这张卡」「里侧守备表示的这张卡」（`Burial.up`、`Burial.sprung`、`Burial.down`），
「从卡组加入手卡」（`Burial.hand`） -/
def Burial.goes (b : Burial) (x : Fell) : Bool :=
  (!b.grave || x.grave) && (!b.ban || x.ban && !x.down) && (!b.away || x.from == .field) &&
    ((!b.up || x.up) && (!b.sprung || x.sprung) && (!b.down || x.from == .field && !x.up) && b.hand == x.add)

/-- 卡 `x` 送去墓地时它的效果 `b` 诱发吗：从写着的地方来的（`Burial.from`），原因对（`BuryHow.ok`），是那样特殊召唤的
（`Burial.born`），「被除外」「从场上离开」「表侧表示的」也对，这回合还能用（`Burial.key`；和别的效果一共 1 次的话哪一个都没有
用过，`State.anyUsed`），没有错过时点。伤害步骤里也诱发（ygopro 的 `effect::is_activateable`：卡自己的诱发效果
`EFFECT_TYPE_SINGLE` 不用有 `EFFECT_FLAG_DAMAGE_STEP`）。「因为……的效果」的话要是那样的卡的效果（`Burial.src`）。
被丢弃的见 `Card.buryDiscard` -/
def State.burialOk (s : State) (b : Burial) («by» : Option Side) (x : Fell) : Bool :=
  b.from.contains x.from && (b.goes x && (!b.home || x.side == x.who)) && b.how.ok «by» x &&
    (b.born.all (x.sp == some ·) && b.src.all fun f => x.src.any f.matches) && !(b.optional && b.canMiss && x.missed) &&
    !(b.once && if b.shared then s.anyUsed x.who x.card.name else s.used.contains (x.who, x.card.name, b.key))

/-- 卡 `c` 没有「被送去墓地的场合」「被除外的场合」「从场上离开的场合」的效果（`Card.burials`） -/
def Card.inert (c : Card) : Bool := c.burial.isNone && c.exile.isNone

/-- 手卡、墓地里的卡 `c` 把自己特殊召唤的诱发效果、在墓地诱发的效果、在手卡诱发的效果看「卡被送去墓地时」「卡被除外时」
（`FieldWhen.sent`） -/
def Card.eyes (c : Card) : Bool :=
  (match c.kind with
  | .monster m => m.rise.any fun r => r.on.any (·.when.isSent)
  | _ => false) || (c.graveTrig.any (·.when.isSent) || c.palm.any (·.when.isSent))

/-- 有看「卡被送去墓地时」「卡被除外时」（`FieldWhen.sent`）的卡：场上的魔法陷阱卡、怪兽，手卡、墓地的卡（`Card.eyes`） -/
def State.watched (s : State) : Bool :=
  [s.me, s.opp].any fun p => p.spellTraps.any (·.card.fieldTrig.any (·.when.isSent)) ||
    p.monsters.any (·.spec.watches.any (·.when.isSent)) || (p.hand.any Card.eyes || p.grave.any Card.eyes)

/-- 双方的墓地、除外的卡、额外卡组里表侧表示的卡里，没有有「这张卡被送去墓地的场合」「被除外的场合」的效果
（`Card.inert`）的，手卡里没有有「从场上离开的场合」（`Burial.away`）、「从卡组加入手卡的场合」（`Burial.hand`）的效果的，
也没有正要除外的（`Card.outcast`，`State.returned`）有那些效果的；也没有别的卡看着（`State.watched`） -/
def State.unburied (s : State) : Bool :=
  [s.me, s.opp].all (fun p => p.grave.all Card.inert && p.banished.all Card.inert && p.extraUp.all Card.inert &&
    (p.hand.all (·.exile.all fun b => !b.away && !b.hand) &&
      (p.hand ++ p.deck ++ p.extra).all fun c => !c.outcast || c.inert)) && !s.watched

/-- `h` 发生时 `who` 的卡自己的「这张卡被送去墓地的场合」「被除外的场合」「从场上离开的场合」的效果（`State.burialOk`、
`Burial.pend`）：每张的每个效果各诱发一次 -/
def State.burialNotices (s : State) (who : Side) (h : Happening) : List Pend :=
  match h with
  | .fell «by» xs =>
    if s.unburied then [] else xs.flatMap fun x =>
      (x.card.burials.filter fun b => x.who == who && s.burialOk b «by» x).map (·.pend x)
  | _ => []

/-- `h` 发生时双方的卡（场上的，手卡、墓地里把自己特殊召唤的，刚送去墓地的）诱发的效果，回合玩家的在前面 -/
def State.notices (s : State) (h : Happening) : List Pend :=
  [Side.mine, .opp].flatMap fun who =>
    s.fieldNotices who h ++ s.watchNotices who h ++ s.riseNotices who h ++ s.burialNotices who h

/-- 诱发一个效果：用掉 1 次 `Player.effectsLeft`；用完了的话不诱发（一回合的长度有限，见 `TurnBound.lean`；
`State.setup` 给的次数每张卡够诱发、发动 16 次） -/
def State.noticeOne (s : State) (p : Pend) : State :=
  if (s.player p.who).effectsLeft = 0 then s else (s.modifyPlayer p.who (·.spend 1)).addPending [p]

/-- **场上的卡看别的卡的诱发效果诱发**（`FieldTrig`、`Watch`）：`hs` 发生了（`State.notices`），诱发的效果加入 `pending` -/
def State.notice (s : State) (hs : List Happening) : State := (hs.flatMap s.notices).foldl State.noticeOne s

/-- 离场的怪兽（`State.losses`）是哪些事（`Happening.lost`）：同时离场的是一件事，被连着的卡破坏的（`Loss.bound`）每只各是
一件，那张卡的控制者（简化：当作怪兽的控制者）的效果破坏的。`by` 是用效果让它们离场的一方 -/
def State.lossNews (s : State) («by» : Option Side := none) : List Happening :=
  let xs := s.losses.filter (!·.bound)
  (if xs.isEmpty then [] else [.lost «by» xs]) ++ (s.losses.filter (·.bound)).map fun x => .lost (some x.side) [x]

/-- 离场的怪兽 `x` 自己（`from` 是 `.field`）和它下面的超量素材（`.mats`：超量怪兽离场时因为规则送去墓地，ygopro 的
`REASON_RULE+REASON_LOST_OVERLAY`，不算「因为卡的效果」）是送去墓地的哪些卡 -/
def Loss.fells (x : Loss) : List Fell :=
  { who := if x.mon.foreign then x.side.other else x.side, side := x.side, card := x.mon.toCard, «from» := .field,
    why := x.why, broke := x.broke, grave := x.grave, id := x.mon.dullId, missed := x.missed, sp := x.mon.sp,
    ban := x.ban,
    up := x.mon.faceUp, sprung := x.mon.sprung } ::
  x.mon.xyzMats.map fun c =>
    { who := if c.2 then x.side.other else x.side, side := x.side, card := c.1, «from» := .mats, why := .rule,
      missed := x.missed }

/-- 离场的怪兽（`State.losses`）自己是哪些事（`Happening.fell`）：和 `State.lossNews` 一样，同时离场的是一件事。
没有有这样的效果的卡（`State.unburied`）的话不用看 -/
def State.fellNews (s : State) («by» : Option Side := none) : List Happening :=
  if s.losses.isEmpty || s.unburied then []
  else .fell «by» ((s.losses.filter (!·.bound)).flatMap Loss.fells) ::
    (s.losses.filter (·.bound)).map fun x => .fell (some x.side) x.fells

/-- 离场的怪兽都看过了 -/
def State.forget (s : State) : State := { s with losses := [] }

/-- **怪兽被破坏时、送去墓地时**：场上的卡看刚刚离场的怪兽（`State.lossNews`）诱发的效果、离场的怪兽自己的
「这张卡被送去墓地的场合」的效果（`State.fellNews`）诱发。
为召唤解放、作为素材（召唤之前），作为代价（发动的时候），被战斗破坏之后各看一次；连锁的一环让怪兽离场的话在那一环
处理之后看（`State.resolveLink`） -/
def State.mourn (s : State) : State := (s.notice (s.lossNews ++ s.fellNews)).forget

/-- 「破坏并除外」的效果：除外的怪兽也是被破坏的（`Loss.broke`）。奈落的落穴 -/
def Effect.wrecks : Effect → Bool
  | .destroySummoned _ banish _ => banish
  | _ => false

/-- 连锁的一环 `l` 处理之后离场的怪兽（`Effect.wrecks` 的话都算被破坏）是哪些事（`State.lossNews`、`State.fellNews`） -/
def State.linkLosses (s : State) (l : Link) : List Happening :=
  let t : State := { s with
    losses := s.losses.map fun x => { x with broke := x.broke || (l.effect.wrecks && !x.bound) } }
  t.lossNews (some l.who) ++ t.fellNews (some l.who)

/-- 列表 `a` 去掉 `b` 里的（重复的一个抵一个） -/
def leftOver {α : Type} [BEq α] (a b : List α) : List α := b.foldl List.erase a

/-- **从手卡、卡组送去墓地的卡**：局面从 `s` 变成 `t` 的时候，`who` 的墓地里多出来的卡（不算离场的怪兽，`State.losses`）里，
从手卡少掉的是从手卡送去的，从卡组少掉的（加入了手卡的不算）是从卡组送去的（`draws`：先抽卡再丢弃的效果，抽到的也是从手卡
送去的）。没有别的卡看着（`State.watched`）的话只看有「这张卡被送去墓地的场合」的效果（`Card.burial`）的卡；`why` 是原因 -/
def State.spilled (t s : State) (who : Side) (why : Gone) (missed draws : Bool) : List Fell :=
  let p := s.player who
  let q := t.player who
  let f := fun (l : List Card) => l.filter fun c => t.watched || c.burial.isSome
  let home := (t.losses.filter fun x => x.grave && (x.side == who) == !x.mon.foreign).map (·.mon.toCard)
  let come := leftOver (leftOver (f q.grave) (f p.grave)) (f home)
  let stay := leftOver come (leftOver (f p.hand) (f q.hand))
  let hs := leftOver come stay
  let ds := leftOver stay (leftOver stay (leftOver (leftOver (f p.deck) (f q.deck)) (leftOver (f q.hand) (f p.hand))))
  let g := fun (o : Origin) (c : Card) =>
    ({ who, side := who, card := c, «from» := o, why, missed, broke := why == .effect } : Fell)
  hs.map (g .hand) ++ ds.map fun c =>
    let x := g (if draws then .hand else .deck) c
    if why == .released then { x with why := .sent } else x

/-- 从一个地方（`x.1`，里面的卡从 `x.2.1` 变成 `x.2.2`）除外的卡：还不知道从哪里来的除外的卡 `r.2` 里，这个地方少掉了的那些，
记在 `r.1` 后面（持有者 `who`，原因 `why`，之后还有别的事的话 `missed`） -/
def Fell.outOf (who : Side) (why : Gone) (missed : Bool) (r : List Fell × List Card)
    (x : Origin × List Card × List Card) : List Fell × List Card :=
  let stay := leftOver r.2 (leftOver x.2.1 x.2.2)
  (r.1 ++ (leftOver r.2 stay).map fun c =>
    { who, side := who, card := c, «from» := x.1, why, missed, grave := false, ban := true }, stay)

/-- **从场上以外的地方除外的卡**：局面从 `s` 变成 `t` 的时候，`who` 除外的卡里多出来的（不算离场的怪兽，`State.losses`），
从手卡、墓地、魔法与陷阱区、卡组、额外卡组哪里少掉的就是从哪里除外的（`Fell.outOf`）。
没有别的卡看着（`State.watched`）的话只看有「这张卡被除外的场合」的效果（`Card.exile`）、「送去墓地的场合或者被除外的场合」
的效果（`Burial.grave` 是假的：从墓地除外当融合素材的元素英雄 液态侠）的卡 -/
def State.exiled (t s : State) (who : Side) (why : Gone) (missed : Bool) : List Fell :=
  let p := s.player who
  let q := t.player who
  let f := fun (l : List Card) => l.filter fun c => t.watched || (c.exile.any (·.ban) || c.burial.any (!·.grave))
  let home := (t.losses.filter fun x => x.ban && (x.side == who) == !x.mon.foreign).map (·.mon.toCard)
  let come := leftOver (leftOver (f q.banished) (f p.banished)) (f home)
  if come.isEmpty then [] else
  ([(.hand, f p.hand, f q.hand), (.grave, f p.grave, f q.grave),
    (.zone, f (p.spellTraps.map (·.card)), f (q.spellTraps.map (·.card))), (.deck, f p.deck, f q.deck),
    (.extra, f (p.extra ++ p.extraUp), f (q.extra ++ q.extraUp))].foldl (Fell.outOf who why missed) ([], come)).1

/-- **回到手卡的怪兽**：`s` 里 `side` 一方场上的怪兽，`t` 里不在场上了，也没有记着离场（`State.losses`）的，持有者的手卡里
这个卡名的卡变多了（成为超量素材的没有变多，不是离场）。回到卡组、额外卡组的不看：在那里不能发动（`Burial.away`），除非是
「离场的场合除外」的（`Monster.outcast`；回到哪里都是除外）。只看有「从场上离开的场合」（`Burial.away`）的效果的，要除外的
还看「被除外的场合」的，有别的卡看着（`State.watched`）的话都看 -/
def State.returned (t s : State) (side : Side) (missed : Bool) : List Fell :=
  let n := fun (x : State) (who : Side) (m : Monster) =>
    let p := x.player who
    (if m.outcast then p.hand ++ p.deck ++ p.extra else p.hand).countP (·.name == m.name)
  (s.player side).monsters.filterMap fun m =>
    let who := if m.foreign then side.other else side
    if (m.toCard.exile.any (fun b => b.away || m.outcast) || m.outcast && t.watched) &&
        !(t.me.monsters ++ t.opp.monsters).any (·.id == m.id) && !t.losses.any (·.mon.id == m.id) &&
        decide (n s who m < n t who m) then
      some { who, side, card := m.toCard, «from» := .field, why := .sent, grave := false, id := m.dullId, missed,
             sp := m.sp, ban := m.outcast, up := m.faceUp }
    else none

/-- **因为效果从卡组加入手卡的卡**（抽到的也算，ygopro 的 `EVENT_TO_HAND`）：局面从 `s` 变成 `t` 的时候，`who` 的手卡里多出来、
卡组里少掉的。只看有「这张卡从卡组加入手卡的场合」（`Burial.hand`）的效果的。`all`：先丢掉全部手卡再抽卡的效果
（`Effect.resets`），之后手卡里的都是抽到的 -/
def State.fetched (t s : State) (who : Side) (all := false) : List Fell :=
  let f := fun (l : List Card) => l.filter (·.exile.any (·.hand))
  let p := s.player who
  let q := t.player who
  let come := if all then f q.hand else leftOver (f q.hand) (f p.hand)
  (leftOver come (leftOver come (leftOver (f p.deck) (f q.deck)))).map fun c =>
    { who, side := who, card := c, «from» := .deck, why := .sent, grave := false, add := true }

/-- 局面从 `s` 变成 `t`，除外了（`State.exiled`）、从场上回到手卡了（`State.returned`）的双方的卡 -/
def State.strayed (t s : State) (why : Gone) (missed : Bool) : List Fell :=
  t.exiled s .mine why missed ++ t.exiled s .opp why missed ++ (t.returned s .mine missed ++ t.returned s .opp missed)

/-- 又抽卡又把手卡送去墓地的效果（`State.spilled`）：天使的施舍、暗之诱惑、暗黑界的交易、手札抹杀、礼物卡…… -/
def Effect.digs : Effect → Bool
  | .drawDiscard .. | .drawBanish .. | .deal _ | .dealt .. | .handReset .. | .foeReset .. => true
  | _ => false

/-- 丢掉全部手卡再抽卡的效果（`State.fetched`）：手札抹杀、礼物卡 -/
def Effect.resets : Effect → Bool
  | .handReset .. | .foeReset .. => true
  | _ => false

/-- 把手卡、卡组的卡送去墓地之后还要做别的事的效果：融合召唤、仪式召唤，丢弃全部手卡再抽卡。它们送去的卡的
「……时，可以……」的效果错过时点（`Fell.missed`） -/
def Effect.late : Effect → Bool
  | .fusion .. | .ritual .. | .handReset .. | .foeReset .. | .deal _ | .dealt .. => true
  | _ => false

/-- 效果送去墓地的手卡、卡组的卡的原因：融合召唤的素材，为仪式召唤解放（卡组的不是解放，`State.spilled`），手卡的卡被破坏
（`More.wreck`），别的是送去墓地 -/
def Effect.spillWhy : Effect → Gone
  | .fusion .. => .material
  | .ritual .. => .released
  | .more (.wreck _ _ true .kill ..) => .effect
  | _ => .sent

/-- 取除的超量素材：`s` 里 `side` 一方的怪兽，`t` 里还在场上、素材少了的，少了哪些：为发动效果取除的（`State.tollNews`；`why`：
超量怪兽自己的代价是 `Gone.released`（三段腹骑士），别的卡的代价是 `Gone.sent`），效果取除的（`State.linkSpills`）；
超量怪兽自己离场的话不在这里（`Loss.fells`） -/
def State.detached (t s : State) (side : Side) (why : Gone := .released) (missed : Bool := true) : List Fell :=
  (s.player side).monsters.flatMap fun m =>
    match (t.player side).monster? m.id with
    | some x => (leftOver m.xyzMats x.xyzMats).map fun c =>
        { who := if c.2 then side.other else side, side, card := c.1, «from» := .mats, why,
          missed }
    | none => []

/-- 取除超量素材的效果（`More.strip`） -/
def Effect.strips : Effect → Bool
  | .more (.strip _) => true
  | _ => false

/-- 效果从手卡送去墓地的卡是丢弃吗（`Fell.toss`）：双方各自选的看 `Deal.discard`（手札断杀不是） -/
def Effect.tosses : Effect → Bool
  | .drawDiscard .. | .foeDiscard | .foeReset .. | .handReset .. => true
  | .deal d | .dealt d _ => d.discard
  | .more (.toss _ to) => to == .discard
  | _ => false

/-- 局面从 `s` 变成 `t`，效果 `e`（`who` 的）从双方的手卡、卡组送去了墓地哪些卡（`State.spilled`），取除了哪些超量素材
（`State.detached`），除外了哪些卡、让哪些怪兽回到了手卡（`State.strayed`），把哪些卡从卡组加入了手卡（`State.fetched`） -/
def State.linkSpills (t s : State) (who : Side) (e : Effect) : List Happening :=
  if t.unburied then []
  else [.fell (some who) (t.spilled s .mine e.spillWhy e.late e.digs ++ t.spilled s .opp e.spillWhy e.late e.digs ++
    ((if e.strips then t.detached s .mine .sent false ++ t.detached s .opp .sent false else []) ++
      (t.strayed s e.spillWhy e.late ++ (t.fetched s .mine e.resets ++ t.fetched s .opp e.resets))))]

/-- `who` 的效果送去墓地的卡（`Happening.fell`） -/
def Happening.fellBy (h : Happening) (who : Side) : Bool :=
  match h with
  | .fell (some w) _ => w == who
  | _ => false

/-- 送去墓地的是哪些卡 -/
def Happening.cards : Happening → List Fell
  | .fell _ xs => xs
  | _ => []

/-- 连锁的一环 `l`（`src` 是它的那张卡，`State.doerCard`）处理时发生的事 `hs`：送去墓地（除外、加入手卡）的卡记着是哪张卡的效果
（`Fell.src`）、是不是丢弃（`Fell.toss`）；融合召唤、仪式召唤（`Effect.late`）从场上和从手卡送去的素材是同时送去的，
合成一件事（`Happening.fell`） -/
def Link.told (l : Link) (src : Option Card) (hs : List Happening) : List Happening :=
  let hs := hs.map fun h =>
    match h with
    | .fell w xs => .fell w (xs.map fun x => { x with src, toss := x.from == .hand && l.effect.tosses })
    | h => h
  if l.effect.late then
    hs.filter (!·.fellBy l.who) ++ [.fell (some l.who) ((hs.filter (·.fellBy l.who)).flatMap Happening.cards)]
  else hs

/-- `side` 一方的怪兽 `x` 召唤成功了，用的方法是 `how`（`Made`） -/
def State.madeOf (s : State) (side : Side) (how : MatFor) (x : Monster) : Made :=
  { how, card := x.toCard, id := x.id, atk := s.atkOf side x }

/-- **作为素材召唤的怪兽 `x` 召唤成功时**：自己的怪兽 `ms` 是它的素材（同调、连接召唤，`how`），已经送去墓地（除外）了，
它们的「作为……的素材送去墓地的场合」的效果（`BuryHow.used`）这时诱发 -/
def State.matNews (s : State) (how : Option MatFor) (ms : List Monster) (x : Monster) : List Happening :=
  match how with
  | some h =>
    if s.unburied then []
    else [.fell none (ms.map fun m =>
      { who := if m.foreign then .opp else .mine, side := .mine, card := m.toCard, «from» := .field, why := .material,
        grave := m.goesToGrave, id := m.dullId, sp := m.sp, ban := m.outcast, up := m.faceUp,
        cause := .made (s.madeOf .mine h x) })]
  | none => []

/-- 融合召唤的怪兽（在哪一方场上） -/
def Happening.fusedMon : Happening → Option (Side × Monster)
  | .arrive (.special .fusion ..) (x :: _) => some x
  | _ => none

/-- 连锁的一环 `l`（处理时发生的事是 `hs`）融合召唤成功了的话：送去墓地（除外）的素材的「作为融合素材……的场合」的效果
（`BuryHow.used`）这时诱发，不会错过时点。场上、手卡、卡组、墓地的素材都算 -/
def State.fusedNews (s : State) (l : Link) (hs : List Happening) : List Happening :=
  match hs.findSome? Happening.fusedMon with
  | some (side, x) =>
    if s.unburied then []
    else [.fell (some l.who) (((hs.flatMap Happening.cards).filter (·.why == .material)).map fun y =>
      { y with missed := false, cause := .made (s.madeOf side .fusion x) })]
  | none => []

/-- 这一环特殊召唤的怪兽是从手卡来的吗 -/
def Link.fromHand (l : Link) : Bool :=
  match l.rise, l.ref with
  | some x, _ => x.place == .hand
  | none, some (.card fromDeck ..) => !fromDeck
  | none, some (.ritual _ _ _ _ x _) => x == .hand
  | _, _ => false

/-- 这一环特殊召唤的怪兽是从卡组来的吗 -/
def Link.fromDeck (l : Link) : Bool :=
  match l.rise, l.ref, l.effect with
  | none, some (.card fromDeck ..), _ => fromDeck
  | none, some (.many _), .swarm w => !w.fromHand
  | none, some (.ritual _ _ _ _ x _), _ => x == .deck
  | _, _, _ => false

/-- 这一环特殊召唤的怪兽是从哪一方的墓地来的（`none`：不是从墓地） -/
def Link.fromGrave (l : Link) : Option Side :=
  match l.rise, l.ref with
  | some x, _ => if x.place.origin == .grave then some l.who else none
  | none, some (.grave side ..) => some side
  | none, some (.gy ..) => some l.who
  | none, some (.ritual _ _ _ _ x _) => if x == .grave then some l.who else none
  | _, _ => none

/-- 连锁的一环 `l` 处理之后（`s`），场上编号不小于 `n`（处理之前的 `State.nextId`）的怪兽是这一环特殊召唤的
（`Happening.arrive`）：方法看发动的一方最后的特殊召唤的记录（`Player.specials`） -/
def State.landed (s : State) (n : Nat) (l : Link) : List Happening :=
  let ms := [Side.mine, .opp].flatMap fun side => ((s.player side).monsters.filter (n ≤ ·.id)).map (side, ·)
  if ms.isEmpty then []
  else [.arrive (.special (((s.player l.who).specials.getLast?.map (·.how)).getD .effect) l.fromHand l.fromGrave l.who
    l.fromDeck) ms]

/-! ## 战斗 -/

/-- 攻击还能继续吗：没有停止过（`Attack.stopped`），攻击的怪兽还在、还是攻击表示，攻击对象还在；直接攻击的话，还能直接攻击
（`State.canDirect`：对方场上还是没有怪兽，或者这只怪兽能直接攻击，或者直接攻击的条件还满足）。
要重新选择攻击对象（`Attack.rolled`）的不看这个（`State.afterChain`） -/
def State.attackValid (s : State) (b : Attack) : Bool :=
  !b.stopped && match s.me.monster? b.attacker with
  | some a =>
    a.pos == .attack &&
      match b.target with
      | some t => (s.opp.monster? t).isSome
      | none => s.staysDirect b a
  | none => false

/-- `side` 一方受到 `n` 点战斗伤害：栗子球、炸药人（`Attack.calm`）、和睦的使者、「受到的伤害变成 0」（`Player.battleSafe`）让它不受 -/
def State.hurt (s : State) (side : Side) (b : Attack) (n : Nat) : State :=
  if b.calm side || (s.player side).battleSafe then s
  else s.modifyPlayer side (·.damage n)

/-- `side` 一方编号为 `id` 的怪兽给与了对方战斗伤害（`direct`：直接攻击）：它的「这张卡给与对方战斗伤害时」的效果
诱发。`n` 是给与的伤害：「回复给与的战斗伤害的
数值」这样的效果在诱发时就算好（`Pend.withHurt`） -/
def State.dealing (s : State) (side : Side) (id : Nat) (direct : Bool) (n : Nat) : State :=
  match (s.player side).monster? id with
  | some m =>
    let ps := (m.fires side (.battleDamage direct)).map (Pend.withHurt n)
    if ps.isEmpty then s else s.addPending ps
  | none => s

/-- `side` 一方受到对方编号为 `id` 的怪兽给与的 `n` 点战斗伤害（`direct`：直接攻击）：基本分真的减少了的话，
那只怪兽的「这张卡给与对方战斗伤害时」的效果诱发（`State.dealing`；伤害变成了 0 的话不诱发，和 ygopro 一样），
场上的魔法陷阱卡的「自己的怪兽给与对方战斗伤害时」的效果诱发（`State.notice`）。代替对方受的伤害
（`TollHow.mirror`）不是对方的怪兽给与的（那只怪兽在 `side` 自己的场上）：只有「自己受到战斗伤害时」的效果诱发
（`Happening.harmed`） -/
def State.hurtBy (s : State) (side : Side) (b : Attack) (n id : Nat) (direct : Bool) : State :=
  let t := s.hurt side b n
  if (t.player side).lp < (s.player side).lp then
    (t.dealing side.other id direct n).notice
      (match (t.player side.other).monster? id with
        | some m => [.damage side.other m n]
        | none => [.harmed side n])
  else t

/-- `side` 一方的怪兽 `m` 装备着「不会被战斗破坏」的卡吗（`Aura.battleProof`：双方的魔法与陷阱区的表侧表示的卡。
雾化） -/
def State.auraShield (s : State) (side : Side) (m : Monster) : Bool :=
  [Side.mine, .opp].any fun who => (s.player who).spellTraps.any fun c =>
    c.faceUp && c.attached == some m.id && !s.auraOff c && c.card.kind.auras.contains .battleProof &&
      !(s.deaf side m).contains c.id

/-- 双方场上的怪兽的持续效果（亚马逊女王、武神器-足）、这回合的效果（海龙神的加护）让 `side` 一方的怪兽 `m`
不会被战斗破坏（`State.warded`、`Ward.battle`），或者装备着这样的卡（雾化，`State.auraShield`）吗 -/
def State.shielded (s : State) (side : Side) (m : Monster) : Bool :=
  s.warded side m (fun w _ => w.battle) || s.auraShield side m

/-- 怪兽自己的「不会被战斗破坏」（`BattleProof`）的条件现在满足吗（次数另外看）：这张卡表侧表示，
战斗的对方怪兽的攻击力 `foe` 至少是 `minAtk`、最多是 `maxAtk`，表示形式对，`noHand` 的话自己没有手卡 -/
def BattleProof.holds (p : BattleProof) (s : State) (side : Side) (m : Monster) (foe : Nat) : Bool :=
  m.faceUp && decide (p.minAtk.getD 0 ≤ foe) && p.maxAtk.all (fun n => decide (foe ≤ n)) &&
    (match p.pos with
     | some q => m.pos == q
     | none => true) &&
    (!p.noHand || (s.player side).hand.isEmpty) && (!p.mats || !m.xyzMats.isEmpty) &&
    p.matAttr.all fun a => m.xyzMats.any fun x =>
      match x.1.kind with
      | .monster spec => spec.attr == a
      | _ => false

/-- 效果让 `side` 一方编号是 `id` 的怪兽不会被这次战斗 `b` 破坏吗：攻击对象（`Attack.safe`），`Attack.guards` 里的 -/
def Attack.saves (b : Attack) (side : Side) (id : Nat) : Bool := (side == .opp && b.safe) || b.guards.contains id

/-- `side` 一方的怪兽 `m` 要被战斗破坏时（战斗的对方怪兽的攻击力是 `foe`）：`none` 是被破坏，
`some false` 是不会被破坏（持续效果，或者自己没有次数限制的效果），`some true` 是用掉 1 次「每回合 n 次」不会被破坏。
和 ygopro 一样先看没有次数限制的（`EFFECT_INDESTRUCTABLE_BATTLE`），都不适用时才用次数（`EFFECT_INDESTRUCTABLE_COUNT`） -/
def State.battleGuard (s : State) (side : Side) (m : Monster) (foe : Nat) : Option Bool :=
  if s.shielded side m || s.battle.any (·.saves side m.id) then some false
  else match m.spec.battleProof with
    | some p =>
      if p.holds s side m foe then
        match p.times with
        | some n => if m.proofUsed < n then some true else none
        | none => some false
      else none
    | none => none

/-- 这回合的效果（和睦的使者）保护着 `side` 一方编号为 `id` 的怪兽不被战斗破坏吗：不受那些效果
（`Player.protectors`）影响的怪兽没有这样的保护 -/
def State.protects (s : State) (side : Side) (id : Nat) : Bool :=
  (s.player side).battleProtected && ((s.player side).protectors.isEmpty ||
    ((s.player side).monster? id).all fun m => (s.player side).protectors.any fun x => !s.immuneTo x side m)

/-- `side` 一方编号为 `id` 的怪兽要被战斗破坏，战斗的对方怪兽的攻击力是 `foe`：和睦的使者保护着的话
（`State.protects`）、怪兽自己或者场上的怪兽的效果让它不会被战斗破坏的话（`State.battleGuard`）留在场上 -/
def State.battleDestroy (s : State) (side : Side) (id foe : Nat) : State :=
  if s.protects side id then s
  else match ((s.player side).monster? id).bind (s.battleGuard side · foe) with
    | some false => s
    | some true => s.updateMonster side id fun m => { m with proofUsed := m.proofUsed + 1 }
    | none => (s.updateMonster side id fun m => { m with byBattle := true }).removeMonsters side (·.id == id)

/-- 怪兽 `m` 进行的战斗中它的控制者受到的战斗伤害：`m` 有「这张卡进行的战斗中自己不受战斗伤害」的效果的话是 0
（`MonsterSpec.noBattleDamage`；重型战士、亚马逊格斗战士），有「变成一半」的效果的话是一半（`MonsterSpec.halfTakes`；
光子法阵师） -/
def Monster.battleDamage (m : Monster) (n : Nat) : Nat :=
  if m.spec.noBattleDamage || m.wards.any (·.calm) then 0 else if m.spec.halfTakes then n / 2 else n

/-- 怪兽 `m` 给与对方的战斗伤害：有「变成 0」的效果的话是 0（`MonsterSpec.noDeals`；神机王 乌尔），有「变成一半」的
效果的话是一半（`MonsterSpec.halfDeals`；雷帝神） -/
def Monster.deals (m : Monster) (n : Nat) : Nat :=
  if m.spec.noDeals then 0 else if m.spec.halfDeals then n / 2 else n

/-- 怪兽 `d` 和对方的怪兽 `m` 战斗，`d` 的控制者受到 `m` 给与的战斗伤害。两只的「变成一半」只算一次
（ygopro 的 `half_dam`） -/
def Monster.takes (d m : Monster) (n : Nat) : Nat :=
  if d.spec.halfTakes && !m.spec.noDeals then d.battleDamage n else d.battleDamage (m.deals n)

/-! ### 战斗伤害的变化（`Toll`） -/

/-- 自己的怪兽 `a` 有几个「可以直接攻击」的效果（ygopro 的 `GetEffectCount(EFFECT_DIRECT_ATTACK)`；同一种的只算 1 个） -/
def State.leaps (s : State) (a : Monster) : Nat :=
  [a.spec.directAttack, a.direct, s.auraDirect a, a.spec.directIf.any (s.directCond a), s.led a].countP id

/-- 战斗伤害的变化 `t` 是 `p` 受到的吗：`o` 是给这个变化的卡的控制者，`w` 是有它的怪兽的控制者（`Toll.rel` 的看它） -/
def Toll.lands (t : Toll) (o w p : Side) : Bool :=
  if p == (if t.rel then w else t.by.getD o) then t.mine else t.foe

/-- 战斗伤害的变化 `t` 管这次战斗 `b` 吗：`m` 是有它的怪兽，`x` 是给与伤害的怪兽 -/
def State.tollOn (s : State) (b : Attack) (x m : Monster) (t : Toll) : Bool :=
  (!t.deals || m.id == x.id) && match t.on with
    | .any => true
    | .attacked => b.target == some m.id
    | .direct => b.target.isNone
    | .leap => b.target.isNone && !s.opp.monsters.isEmpty && decide (s.leaps m < 2)

/-- 「变成原本攻击力」（`TollHow.orig`）的数值：`n` 是有这个变化的怪兽的原本攻击力 -/
def TollHow.of (n : Nat) : TollHow → TollHow
  | .orig => .fixed n
  | h => h

/-- `side` 一方的怪兽 `m` 的保护里写着的战斗伤害的变化（`Ward.toll`）和是谁给的：从哪里来的、什么时候有和
`State.warded` 一样 -/
def State.tollsOf (s : State) (side : Side) (m : Monster) : List (Side × Toll) :=
  (m.wards.filterMap (·.toll)).map (side, ·) ++
    ((s.player side).shelters.filterMap fun x =>
      if x.2.1.toll.isSome && x.1.matches side side m && !s.immune x.2.2 side m then x.2.1.toll.map (side, ·)
      else none) ++
    [Side.mine, .opp].flatMap fun who =>
      ((s.player who).monsters.flatMap fun c => if c.faceUp then c.spec.shields.filterMap fun sh =>
        if sh.ward.toll.isSome && sh.on s who c && sh.covers s who c side m && !s.deafTo false side m c.id then
          sh.ward.toll.map (who, ·)
        else none else []) ++
      (s.player who).spellTraps.flatMap fun c => if c.faceUp then c.card.kind.auras.filterMap fun
        | .ward f w =>
          if w.toll.isSome && (match c.attached with
              | some id => id == m.id
              | none => f.matches who side m) && !s.auraOff c && !s.deafTo false side m c.id then w.toll.map (who, ·)
          else none
        | _ => none else []

/-- **这次战斗 `b` 里 `p` 受到的战斗伤害的变化**，`x` 是给与伤害的怪兽：战斗的两只怪兽的（`State.tollsOf`），这回合的
（`Player.tolls`），这次战斗的（`Attack.tolls`），魔法陷阱卡的持续效果的（`Aura.toll`） -/
def State.tolls (s : State) (b : Attack) (x : Monster) (p : Side) : List TollHow :=
  let fs := (s.me.monster? b.attacker).toList.map (Side.mine, ·) ++
    (b.target.bind s.opp.monster?).toList.map (Side.opp, ·)
  (fs.flatMap fun y => (s.tollsOf y.1 y.2).filterMap fun z =>
    if z.2.lands z.1 y.1 p && s.tollOn b x y.2 z.2 then some (z.2.how.of (s.origAtkOf y.1 y.2)) else none) ++
  (b.tolls.filterMap fun z => if z.2.lands z.1 z.1 p then some z.2.how else none) ++
  [Side.mine, .opp].flatMap fun o =>
    ((s.player o).tolls.filterMap fun t => if t.lands o o p then some t.how else none) ++
    (s.player o).spellTraps.flatMap fun c => if c.faceUp && !s.auraOff c then c.card.kind.auras.flatMap fun
      | .toll f t =>
        (fs.filter fun y => f.matches o y.1 y.2 && t.lands o y.1 p && s.tollOn b x y.2 t).map fun _ => t.how
      | _ => []
      else []

/-- `n` 点战斗伤害按变化 `hs` 变成多少（`half`：怪兽自己的「变成一半」，`MonsterSpec.halfTakes` 这些）：「2 倍」和「一半」都有的话
不变，各有几个也只算一次；然后，不是 0 的话「变成……」（几个里最小的）；有「变成 0」的话是 0（ygopro 的
`calculate_battle_damage`） -/
def tolled (hs : List TollHow) (half : Bool) (n : Nat) : Nat :=
  let h := half || hs.contains .half
  let t := hs.contains .twice
  let v := if h == t then n else if t then 2 * n else n / 2
  if v == 0 || hs.contains .zero then 0
  else (hs.filterMap fun | .fixed k => some k | _ => none).min?.getD v

/-- 怪兽 `m` 进行的战斗中它的控制者不受战斗伤害吗（`MonsterSpec.noBattleDamage`、`Ward.calm`） -/
def Monster.unhurt (m : Monster) : Bool := m.spec.noBattleDamage || m.wards.any (·.calm)

/-- 对方的怪兽 `x` 在战斗 `b` 里要给与 `side` 一方 `n` 点战斗伤害，`d` 是 `side` 一方战斗的怪兽（直接攻击的话没有）：
真的受到战斗伤害的是哪一方、多少。没有变化的话是 `side`，数值看两只怪兽（`Monster.takes`、`Monster.deals`）和 `State.soaks`；
`side` 受到的「由对方代受」（`TollHow.mirror`）的话是另一方，数值再按那一方的变化算（只反射一次） -/
def State.bill (s : State) (b : Attack) (side : Side) (d : Option Monster) (x : Monster) (n : Nat) : Side × Nat :=
  let hs := s.tolls b x side
  if hs.contains .mirror then
    (side.other, if x.unhurt || d.any (·.spec.noDeals) then 0 else
      s.soaks side.other (tolled (s.tolls b x side.other) x.spec.halfTakes n))
  else
    (side, s.soaks side (if hs.isEmpty then (match d with
        | some d => d.takes x n
        | none => x.deals n)
      else if x.spec.noDeals || d.any (·.unhurt) then 0
      else tolled hs (x.spec.halfDeals || d.any (·.spec.halfTakes)) n))

/-- 按 `State.bill` 算好的 `r` 受到战斗伤害（`State.hurtBy`），`id` 是给与伤害的怪兽 -/
def State.charge (s : State) (r : Side × Nat) (b : Attack) (id : Nat) (direct : Bool) : State :=
  s.hurtBy r.1 b r.2 id direct

/-- `side` 一方编号为 `id` 的怪兽这次会被战斗破坏吗（`State.battleDestroy` 让它离场）：在场上，
没有和睦的使者保护着，怪兽自己或者场上的怪兽的效果也不让它留在场上 -/
def State.battleKills (s : State) (side : Side) (id foe : Nat) : Bool :=
  !s.protects side id &&
    match (s.player side).monster? id with
    | some m => (s.battleGuard side m foe).isNone
    | none => false

/-- 进行中的战斗里还在场上的怪兽：攻击的怪兽、攻击对象 -/
def State.fighters (s : State) : List (Side × Monster) :=
  ((s.fighter .mine).toList.map (Side.mine, ·)) ++ (s.fighter .opp).toList.map (Side.opp, ·)

/-- 诱发的效果 `p` 是「只再 1 次可以继续攻击」（`TrigEffect.encore`）的话，`side` 一方编号是 `id` 的怪兽现在满足它的条件吗
（攻击的怪兽是它、`State.canEncore`、`Pend.cond`；ygopro 里条件不满足就不诱发）。别的效果不看这个 -/
def State.encores (s : State) (side : Side) (id : Nat) (p : Pend) : Bool :=
  match p.effect with
  | .encore f =>
    side == .mine && s.lastAttacker == some id && (s.me.monster? id).any (s.canEncore f) && s.trigCond side p.cond
  | _ => true

/-- `side` 一方的怪兽 `m` 战斗破坏了 `foe` 时诱发的效果 `p` 的条件成立吗：「只再 1 次可以继续攻击」的（`State.encores`），
「战斗破坏……表示怪兽」的（`TrigCond.posed`） -/
def State.beats (s : State) (side : Side) (m foe : Monster) (p : Pend) : Bool :=
  s.encores side m.id p && p.cond.posed m.pos (some foe.pos)

/-- 战斗破坏之后：`side` 一方的怪兽 `m` 战斗破坏了对方的怪兽 `foe`（`kill`：`foe` 真的被破坏了），
`m` 还在场上的话，它的「这张卡战斗破坏对方怪兽时」的效果诱发（`foe` 送去了墓地的话，
「战斗破坏对方怪兽送去墓地时」的效果也诱发）。两只怪兽互相破坏的话都不在场上了，都不诱发
（ygopro 照样产生 `EVENT_BATTLE_DESTROYING` 事件，脚本的条件 `aux.bdocon`、`aux.bdogcon` 要 `c:IsRelateToBattle()`）。
「给与被破坏的怪兽的攻击力的伤害」这样的效果在诱发时就按 `foe` 算好（`Pend.withFoe`）。
「只再 1 次可以继续攻击」「战斗破坏守备表示怪兽」这些条件不满足的话不诱发（`State.beats`）。
`foe` 送去了墓地的话，场上的魔法陷阱卡的「自己的怪兽战斗破坏对方怪兽送去墓地时」的效果也诱发（`State.notice`） -/
def State.destroying (s : State) (kill : Bool) (side : Side) (m foe : Monster) : State :=
  if kill && ((s.player side).monster? m.id).isSome then
    (s.addPending (((m.fires side (.destroysByBattle foe.goesToGrave)).filter (s.beats side m foe)).map
        (Pend.withFoe foe))).notice
      (if foe.goesToGrave then ((s.player side).monster? m.id).toList.map (Happening.kill side · foe) else [])
  else s

/-- 伤害计算时攻击的怪兽 `a` 的攻击力。雷魔神-桑迦的效果让它变成 0：减去效果结算时的攻击力，
所以之后再结算的突进这些效果照样加上去 -/
def State.battleAtk (s : State) (b : Attack) (a : Monster) : Nat := s.atkOf .mine a - b.zeroAtk.getD 0

/-- 自己的怪兽 `a` 和对方的怪兽 `d` 战斗：伤害计算和破坏。攻击力、守备力用的是伤害计算时的数值
（包括场地魔法、装备卡这些持续效果）。破坏了对方怪兽、自己还在场上的怪兽的「战斗破坏对方怪兽时」的效果诱发
（`State.destroying`）。给与对方战斗伤害的怪兽（攻击力、守备力高的一方）的「这张卡给与对方战斗伤害时」的效果诱发
（`State.hurtBy`）。谁受到多少战斗伤害看破坏之前的局面（`State.bill`）。 -/
def State.fight (s : State) (b : Attack) (a d : Monster) : State :=
  match d.pos with
  | .attack =>
    let av := s.battleAtk b a
    let dv := s.atkOf .opp d
    if dv < av then
      ((s.battleDestroy .opp d.id av).destroying (s.battleKills .opp d.id av) .mine a d).charge
        (s.bill b .opp (some d) a (av - dv)) b a.id false
    else if av < dv then
      ((s.battleDestroy .mine a.id dv).destroying (s.battleKills .mine a.id dv) .opp d a).charge
        (s.bill b .mine (some a) d (dv - av)) b d.id false
    else if av == 0 then s
    else
      let s1 := s.battleDestroy .opp d.id av
      ((s1.battleDestroy .mine a.id dv).destroying (s.battleKills .opp d.id av) .mine a d).destroying
        (s1.battleKills .mine a.id dv) .opp d a
  | _ =>
    -- 守备表示：里侧的先翻成表侧（反转效果诱发）
    let s := s.flipTo .opp d.id .defense
    let av := s.battleAtk b a
    let dv := s.defOf .opp { d with pos := .defense }
    let pierce := s.piercingOf .mine a
    if dv < av then
      let r := s.bill b .opp (some d) a (if s.drillTwice .mine a then 2 * (av - dv) else av - dv)
      let s := (s.battleDestroy .opp d.id av).destroying (s.battleKills .opp d.id av) .mine a d
      if pierce then s.charge r b a.id false else s
    else if av < dv then s.charge (s.bill b .mine (some a) d (dv - av)) b d.id false
    else s

/-- 伤害计算 -/
def State.damageCalc (s : State) (b : Attack) : State :=
  match s.me.monster? b.attacker with
  | some a =>
    match b.target with
    | none => s.charge (s.bill b .opp none a (s.battleAtk b a)) b a.id true
    | some t =>
      match s.opp.monster? t with
      | some d => s.fight b a d
      | none => s
  | none => s

/-- `side` 一方的怪兽 `m` 被战斗破坏了的话（`kill`）记下它（`Lost`） -/
def Lost.when (kill : Bool) (side : Side) (m : Monster) : List Lost :=
  if kill then [{ side, card := m.toCard, grave := m.goesToGrave }] else []

/-- 自己的怪兽 `a` 和对方的怪兽 `d` 战斗（`State.fight`）会被战斗破坏的怪兽：和 `State.fight` 一样的情况、
一样的判断（`State.battleKills`；两只互相破坏时第二只按第一只离场之后的局面看） -/
def State.fightLost (s : State) (b : Attack) (a d : Monster) : List Lost :=
  match d.pos with
  | .attack =>
    let av := s.battleAtk b a
    let dv := s.atkOf .opp d
    if dv < av then Lost.when (s.battleKills .opp d.id av) .opp d
    else if av < dv then Lost.when (s.battleKills .mine a.id dv) .mine a
    else if av == 0 then []
    else
      Lost.when (s.battleKills .opp d.id av) .opp d ++
        Lost.when ((s.battleDestroy .opp d.id av).battleKills .mine a.id dv) .mine a
  | _ =>
    let s := s.flipTo .opp d.id .defense
    let av := s.battleAtk b a
    let dv := s.defOf .opp { d with pos := .defense }
    if dv < av then Lost.when (s.battleKills .opp d.id av) .opp d else []

/-- 伤害计算（`State.damageCalc`）会被战斗破坏的怪兽 -/
def State.battleLost (s : State) (b : Attack) : List Lost :=
  match s.me.monster? b.attacker with
  | some a =>
    match b.target with
    | none => []
    | some t =>
      match s.opp.monster? t with
      | some d => s.fightLost b a d
      | none => []
  | none => []

/-- 战斗破坏之后要不要打开窗口（`Event.battleDestroyed`）：有一方盖放着时点是「自己场上的怪兽被战斗破坏时」的陷阱卡
（`Trigger.battleDestroyed`），这次有对得上的怪兽（`lost`），那一方现在能发动陷阱卡（`State.trapLock`、`State.stLock`、
`State.gagged`）。
效果的条件（卡组里有没有能特殊召唤的怪兽这些）不看：打开的窗口里回合玩家先得到优先权，都放弃的话关上
（ygopro 那时谁都不能发动的话不问，差分测试的比较程序放弃这样的空的问题） -/
def State.lostReady (s : State) (lost : List Lost) : Bool :=
  [Side.mine, .opp].any fun who =>
    !s.trapLock who && !s.stLock who && !s.gagged who (.trap false) &&
      (s.player who).spellTraps.any fun c =>
        !c.faceUp &&
          match c.card.kind with
          | .trap _ (.battleDestroyed f grave) .. =>
            lost.any fun l => l.side == who && (!grave || l.grave) && f.matches l.card
          | _ => false

/-- 进行中的这次战斗，`who` 一方会受到战斗伤害吗：按现在的数值进行伤害计算的话，基本分会减少
（栗子球「自己受到战斗伤害的伤害计算时」的发动条件；已经不受战斗伤害的话就不会）。「受到的伤害变成 0」
（`Player.noHurts`）不看：ygopro 的 `Duel.GetBattleDamage` 是给与之前的数值 -/
def State.takesBattleDamage (s : State) (who : Side) : Bool :=
  match s.battle with
  | some b =>
    let t := s.modifyPlayer who fun p => { p with noHurts := [] }
    decide (((t.damageCalc b).player who).lp < (t.player who).lp)
  | none => false

/-- 这次伤害计算 `who` 要受到 `n` 以上的战斗伤害吗（`Trigger.hurt`；ygopro：`Duel.GetBattleDamage(tp)>=n`）：
先给 `who` 加上 `n` 基本分再算，基本分不够扣也看得出伤害够不够 `n`。体力增强剂 超级Z -/
def State.hurtAtLeast (s : State) (who : Side) (n : Nat) : Bool :=
  match s.battle with
  | some b =>
    let t := s.modifyPlayer who fun p => { p with lp := p.lp + n, noHurts := [] }
    decide (n ≤ (t.player who).lp - ((t.damageCalc b).player who).lp)
  | none => false

/-! ## 响应窗口 -/

/-- 打开一个响应窗口，回合玩家先得到优先权 -/
def State.openWindow (s : State) (ev : Event) : State :=
  { s with window := some ev, priority := .mine, passes := 0 }

/-- 有诱发了的效果要处理（决斗还没结束） -/
def State.hasPending (s : State) : Bool := !s.pending.isEmpty && !s.gameOver

/-- 效果诱发了：打开一个响应窗口，先处理诱发的效果（`dmg`：在伤害步骤里） -/
def State.openTriggers (s : State) (dmg : Bool) : State :=
  { s with window := some (.trigger dmg), priority := .mine, passes := 0 }

/-- 通常召唤成功：打开召唤成功的响应窗口（`Event.summoned id false`）。召唤的怪兽有「这张卡召唤成功时，
陷阱卡不能发动」（`MonsterSpec.sumNoTraps`）的话，直到这次连锁结束双方都不能发动陷阱卡（`State.noTrapChain`）；
有「召唤成功的回合，对方不能发动……」（`MonsterSpec.sumGag`）的话，这回合对方不能发动了（`Player.gags`） -/
def State.summonSuccess (s : State) (id : Nat) : State :=
  { (s.modifyPlayer .opp (·.silence ((s.me.monster? id).bind (·.spec.sumGag)).toList)).openWindow
      (.summoned id false) with
    noTrapChain := (s.me.monster? id).any (·.spec.sumNoTraps) }

/-- 伤害步骤结束（这次攻击结束）：攻击的怪兽还在场上的话，记下它这回合进入过伤害步骤（`Monster.battled`），
它有「这张卡攻击的场合，伤害步骤结束时变成守备表示」（`MonsterSpec.defAfterAttack`）而且是表侧攻击表示的话
变成表侧守备表示（ygopro 的 `EVENT_DAMAGE_STEP_END`：在伤害步骤结束时诱发的效果发动之前；攻击对象在伤害步骤里
不在了也一样） -/
def State.endDamageStep (s : State) (b : Attack) : State :=
  { s.updateMonster .mine b.attacker (fun m =>
      { m with battled := true, pos := if m.spec.defAfterAttack && m.pos == .attack then .defense else m.pos })
    with battle := none }

/-- 进入伤害计算前的窗口，记下攻击对象是不是里侧表示（`Attack.hidden`；ygopro 在伤害步骤开始时翻开它，这里到伤害计算
才翻开） -/
def State.toDamageCalc (s : State) (b : Attack) : State :=
  { s with battle := some { b with step := .damageCalc,
                                   hidden := (b.target.bind s.opp.monster?).any (·.pos == .faceDown) },
           window := some .damageCalc }

/-- `who` 现在满足伤害步骤里的时点 `z`（`Brawl`；窗口另外看，`State.triggerOk`）吗：自己的怪兽攻击、被攻击；战斗的自己的怪兽
（`State.brawler`）满足 `z.f`，在和对方的怪兽战斗，攻击力比对方的低；自己要受到战斗伤害 -/
def State.brawlOk (s : State) (who : Side) (z : Brawl) : Bool :=
  s.battle.isSome && z.atk.all (· == (who == .mine)) &&
    (z.f.all fun f => (s.brawler who).any (f.matches who who)) && (!z.foe || (s.foe who).isSome) &&
    (!z.weaker || match s.brawler who, s.brawler who.other with
      | some m, some d => decide (s.atkOf who m < s.atkOf who.other d)
      | _, _ => false) &&
    (!z.hurt || s.takesBattleDamage who)

/-- 时点 `t` 是伤害步骤里、伤害计算之前的（`Brawl.late` 为假），`who` 现在满足吗 -/
def State.earlyOk (s : State) (who : Side) : Trigger → Bool
  | .brawl z => !z.late && s.brawlOk who z
  | _ => false

/-- 伤害计算之前要不要打开窗口（`Event.damageStep`）：有一方的手卡、场上的怪兽、盖放的陷阱卡、墓地里有这时能发动的效果
（`State.earlyOk`），而且 `Player.effectsLeft` 还没有用完（打开窗口用掉 1 次）。代价这些别的条件不看：和 `State.lostReady` 一样，
打开的窗口里都放弃的话关上。ygopro 那时也可以发动别的伤害步骤里能发动的卡（突进、收缩……），这里没有 -/
def State.stepReady (s : State) : Bool :=
  s.me.effectsLeft != 0 && [Side.mine, .opp].any fun who =>
    let p := s.player who
    (p.hand.any fun c => match c.kind with
      | .monster m => m.handTrap.any fun h => s.earlyOk who h.1
      | _ => false) ||
    (p.monsters.any fun m => m.spec.quick.any fun q => s.earlyOk who q.trigger) ||
    (p.spellTraps.any fun c => !c.faceUp && match c.card.kind with
      | .trap _ t .. => s.earlyOk who t
      | _ => false) ||
    p.grave.any fun c => c.graveFx.any fun g => s.earlyOk who g.trigger

/-- 打开伤害步骤里、伤害计算之前的窗口（`Event.damageStep`）。用掉 1 次 `Player.effectsLeft` -/
def State.openStep (s : State) (b : Attack) : State :=
  ({ s.modifyPlayer .mine (·.spend 1) with battle := some { b with step := .opened } } : State).openWindow .damageStep

/-- 伤害步骤开始时的效果处理完了：有伤害计算之前能发动的效果的话打开那时的窗口（`State.stepReady`），没有的话直接进入
伤害计算时的窗口 -/
def State.enterCalc (s : State) (b : Attack) : State := if s.stepReady then s.openStep b else s.toDamageCalc b

/-- 战斗 `b` 到了时点 `t`，还在场上的两只怪兽诱发的效果（`TrigWhen.clash`）：表侧表示的怪兽才诱发，攻击的怪兽在前面，
发动条件现在成立的（ygopro 里条件不成立就不诱发） -/
def State.clashFires (s : State) (b : Attack) (t : BattleTime) : List Pend :=
  let up := fun (o : Option Monster) => (o.filter (·.faceUp)).toList
  ((up (s.me.monster? b.attacker)).flatMap (·.fires .mine (.clash t true)) ++
    (up (b.target.bind s.opp.monster?)).flatMap (·.fires .opp (.clash t false))).filter
      fun p => s.trigCond p.who p.cond

/-- 攻击宣言的窗口关上了，进入伤害步骤：战斗的怪兽「伤害步骤开始时」的效果（`BattleTime.start`）诱发的话先处理它们
（伤害步骤里的连锁）；没有诱发的话进入伤害计算之前（`State.enterCalc`） -/
def State.battleStart (s : State) (b : Attack) : State :=
  let ps := s.clashFires b .start
  if ps.isEmpty then s.enterCalc b
  else ({ s with battle := some { b with step := .started } }.addPending ps).openTriggers true

/-- 伤害计算时 `side` 一方编号为 `id` 的怪兽要被战斗破坏，但是「伤害计算后」的效果还没有处理：和 `State.battleDestroy`
一样判断，要被破坏的怪兽先留在场上，只记下（`Monster.doomed`；ygopro 的 `STATUS_BATTLE_DESTROYED`）；
效果无效了的话（`State.hush`）没有效果了（`Monster.hushed`） -/
def State.battleMark (s : State) (side : Side) (id foe : Nat) : State :=
  if s.protects side id then s
  else match ((s.player side).monster? id).bind (s.battleGuard side · foe) with
    | some false => s
    | some true => s.updateMonster side id fun m => { m with proofUsed := m.proofUsed + 1 }
    | none => s.updateMonster side id fun m => { m.hushed with doomed := true }

/-- 自己的怪兽 `a` 和对方的怪兽 `d` 战斗（`State.fight`），要被战斗破坏的怪兽先留在场上（`State.battleMark`） -/
def State.fightHeld (s : State) (b : Attack) (a d : Monster) : State :=
  if d.pos == .attack then
    let av := s.battleAtk b a
    let dv := s.atkOf .opp d
    if dv < av then (s.battleMark .opp d.id av).charge (s.bill b .opp (some d) a (av - dv)) b a.id false
    else if av < dv then (s.battleMark .mine a.id dv).charge (s.bill b .mine (some a) d (dv - av)) b d.id false
    else if av == 0 then s
    else (s.battleMark .opp d.id av).battleMark .mine a.id dv
  else
    let s := s.flipTo .opp d.id .defense
    let av := s.battleAtk b a
    let dv := s.defOf .opp { d with pos := .defense }
    if dv < av then
      let t := s.battleMark .opp d.id av
      let n := if s.drillTwice .mine a then 2 * (av - dv) else av - dv
      if s.piercingOf .mine a then t.charge (s.bill b .opp (some d) a n) b a.id false else t
    else if av < dv then s.charge (s.bill b .mine (some a) d (dv - av)) b d.id false
    else s

/-- 伤害计算后有效果诱发的时候的伤害计算（`State.damageCalc`）：战斗伤害给与了，要被战斗破坏的怪兽先留在场上
（`State.fightHeld`），战斗还在进行（`AttackStep.battled`），记下攻击对象是不是这时才翻开的（`Attack.hidden`）、
原来的表示形式（`Attack.stance`） -/
def State.strike (s : State) (b : Attack) : State :=
  let d := b.target.bind s.opp.monster?
  let t := match s.me.monster? b.attacker with
    | some a =>
      match b.target, d with
      | none, _ => s.charge (s.bill b .opp none a (s.battleAtk b a)) b a.id true
      | some _, some d => s.fightHeld b a d
      | some _, none => s
    | none => s
  { t with battle := some { b with step := .battled, hidden := d.any (·.pos == .faceDown), stance := d.map (·.pos) } }

/-- 有「战斗破坏的怪兽的效果无效」的卡在场上吗：怪兽的（`Hush`）、装备卡的（`Aura.hush`）、扩散的波动（`Monster.wave`） -/
def State.canHush (s : State) : Bool :=
  (s.me.monsters ++ s.opp.monsters).any (fun m => m.spec.hush.isSome || m.wave) ||
    (s.me.spellTraps ++ s.opp.spellTraps).any fun c => c.card.kind.auras.contains .hush

/-- `side` 一方的怪兽 `m` 和对方的怪兽 `foe` 战斗、`foe` 要被战斗破坏（`dies`：`m` 也要）的话，`foe` 的效果无效吗
（`Hush`、`Aura.hush`）；`some true`：也不能发动（`Monster.wave`）。`foe` 不受这张卡的效果影响的话不会
（`State.immune`）。`s` 是攻击对象翻开之后的局面 -/
def State.hushes (s : State) (side : Side) (m foe : Monster) (dies : Bool) : Option Bool :=
  if m.wave && !s.immune (some { who := side, kind := .spell }) side.other foe then some true
  else if ((s.player side).monsters.any fun c => c.spec.hush.any fun h =>
      (match h.by with
        | some f => c.faceUp && f.matches side side m
        | none => c.id == m.id) &&
      (!h.flip || foe.orig.isFlip) && !(h.alive && dies) && s.trigCond side h.cond &&
      !s.immune (some (c.source side)) side.other foe) ||
      (s.player side).spellTraps.any fun c => c.faceUp && c.attached == some m.id && !s.auraOff c &&
        c.card.kind.auras.contains .hush && !s.immune (some (c.source side)) side.other foe then some false
  else none

/-- 战斗 `b` 的攻击怪兽 `a`、攻击对象 `d` 里要被战斗破坏的（`State.battleLost`），对方的卡让它的效果无效吗
（`State.hushes`，看攻击对象翻开之后的局面）：先是 `d`，再是 `a` -/
def State.hushed (s : State) (b : Attack) (a d : Monster) : Option Bool × Option Bool :=
  let t := if d.pos == .faceDown then s.flipTo .opp d.id .defense else s
  let ka := (s.battleLost b).any (·.side == .mine)
  let kd := (s.battleLost b).any (·.side == .opp)
  (if kd then t.hushes .mine a d ka else none, if ka then t.hushes .opp d a kd else none)

/-- `State.dull`，`none` 的话不变 -/
def State.dullIf (s : State) (side : Side) (id : Nat) : Option Bool → State
  | some bar => s.dull side id bar
  | none => s

/-- 伤害计算之前先记下：战斗 `b` 的两只怪兽里要被战斗破坏的，对方的卡让它的效果无效的话（`State.hushed`）记下
（`State.dull`）。ygopro 是伤害计算后（`EVENT_BATTLED`）；这时到伤害计算结束没有别的事，效果在 `State.battleMark`
之后才没有 -/
def State.hush (s : State) (b : Attack) : State :=
  if s.canHush then
    match s.me.monster? b.attacker, b.target.bind s.opp.monster? with
    | some a, some d => (s.dullIf .opp d.id (s.hushed b a d).1).dullIf .mine a.id (s.hushed b a d).2
    | _, _ => s
  else s

/-- 记下效果会无效的怪兽（`State.hush`），伤害计算（`State.strike`），「伤害计算后」的效果（怪兽自己的、场上的魔法陷阱卡的）诱发 -/
def State.calcNow (s : State) (b : Attack) : State :=
  let u := (s.hush b).strike b
  (u.addPending (u.clashFires { b with step := .battled } .after)).notice [.fought u.fighters]

/-- 这一环的「那之后，攻击对象转移为那只怪兽」（`Lure`）：陷阱卡的（`Card.lure`）、场上的怪兽的诱发效果的（`Watch.lure`）、
从手卡特殊召唤自己的诱发效果的（`Rise.on`） -/
def Link.lure (l : Link) : Option Lure :=
  ((l.card.bind (·.lure)).or (l.watch.bind (·.lure))).or (l.rise.bind fun x => x.rise.on.bind (·.lure))

/-- **攻击对象转移为**特殊召唤的编号是 `id` 的怪兽（`Lure`），`x` 是效果的来源。攻击的怪兽要还能攻击（`State.attackable`）、
不是不受影响的。`z.now`：马上进行伤害计算（ygopro 的 `Duel.CalculateDamage`，不看「不能选择为攻击对象」）；
不然是改变攻击对象（`State.redirect`），变了的话 `z.half` 让攻击的怪兽的攻击力变成一半（「那之后」：
「……时，可以……」的效果错过时点） -/
def State.lureTo (s : State) (x : Source) (z : Lure) (id : Nat) : State :=
  match s.battle with
  | some b =>
    if b.step == .declared && !s.gameOver &&
        (s.me.monster? b.attacker).any fun a => s.attackable .mine a && !s.immune (some x) .mine a then
      if z.now then
        let c : Attack := { b with target := some id, foes := s.foeIds, rolled := false, moved := false,
                                   step := .damageCalc, safe := z.safe }
        ({ s with battle := some c, lastTarget := some id } : State).calcNow c
      else
        let t := s.redirect (some x) (some id)
        if z.half && t.lastTarget == some id then
          t.missTiming.applySet x.who { who := .one {}, val := .half } (some (.monster b.attacker))
        else t
    else s
  | none => s

/-- 这一环 `l` 特殊召唤了怪兽（编号从 `n` 起是新的）的话，攻击对象转移为第一只（`Link.lure`、`State.lureTo`） -/
def State.lured (s : State) (n : Nat) (l : Link) : State :=
  match l.lure, (s.player l.who).monsters.find? (fun m => decide (n ≤ m.id)) with
  | some z, some m => s.lureTo l.source z m.id
  | _, _ => s

/-! ### 接着处理的效果（`Follow`） -/

/-- 后一半的对象怎么交给后面的效果（`Pass`） -/
def Marks.pass (b : Marks) (k : Pass) : Ref :=
  match k, b.ids, b.mine, b.opp with
  | .group, ids, [], [] => .cards ids
  | .group, _, ms, os => .graves ms os
  | .one, [id], _, _ => .monster id
  | .one, [], [(i, c)], [] => .grave .mine i c b.zone
  | .one, [], [], [(i, c)] => .grave .opp i c b.zone
  | .take, [id], _, _ => .take id b.zone
  | _, _, _, _ => .cards []

/-- 后半句对哪只怪兽处理：发动的怪兽自己，特殊召唤的那只（编号是处理之前的 `State.nextId`），前半句的对象，或者被这一环
无效的那只怪兽 -/
def FollowOn.ref (o : FollowOn) (s : State) (l : Link) : Option Ref :=
  match o with
  | .none => Option.none
  | .me => l.mon.map .monster
  | .landed => some (.monster s.nextId)
  | .same => l.ref
  | .prior => (s.chain[1]?.bind Link.mon).map .monster
  | .attacker => s.battle.map (.monster ·.attacker)
  | .pair => l.aimed.map fun t => .cards [t, s.nextId]
  | .second k side =>
    match l.ref with
    | some (.duo _ b) =>
      let still := fun (id : Nat) => side.all fun w => s.sideOf id == some (if w == .mine then l.who else l.who.other)
      some (Marks.pass { b with ids := b.ids.filter still } k)
    | _ => Option.none

/-- 场上编号是 `id` 的怪兽，和它在哪一方场上（`State.findMon`）的原本攻击力（卡上写的） -/
def State.printedAtk (s : State) (id : Nat) : Nat := ((s.findMon id).map fun p => p.2.spec.atk).getD 0

/-- 编号是 `id` 的怪兽的「在场上的攻击力」：里侧表示的话是 0 -/
def State.fieldAtk (s : State) (id : Nat) : Nat :=
  ((s.findMon id).map fun p => if p.2.faceUp then s.atkOf p.1 p.2 else 0).getD 0

/-- 编号是 `id` 的怪兽的攻击力数值（`BurnBy`） -/
def State.burnBase (s : State) (w : BurnBy) (id : Nat) : Nat :=
  match w with
  | .printed => s.printedAtk id
  | .half => s.printedAtk id / 2
  | .field => s.fieldAtk id

/-- 给与 `who` 的对方怪兽 `m`（在 `x.1` 一方场上）的攻击力和原本攻击力的差的伤害；给与了伤害的话编号是 `id` 的怪兽
（表侧表示在场上）的攻击力上升那个差（它自己的效果给的，效果被无效时消失）。No.33 先史遗产-超兵器 气能 -/
def State.gapBurn (s : State) (who : Side) (x : Option (Side × Monster)) (id : Option Nat) : State :=
  match x with
  | some (w, m) =>
    let d := s.gapOf w m
    let n := s.takes who.other d
    let up := fun (y : Monster) => if y.faceUp then y.plus d true else y
    let t := s.modifyPlayer who.other (·.damage n)
    match id with
    | some i => if n == 0 then t else (t.updateMonster .mine i up).updateMonster .opp i up
    | none => t
  | none => s

/-- `side` 一方墓地里卡名是 `n` 的卡全部除外 -/
def State.purge (s : State) (side : Side) (n : String) : State :=
  let gs := (List.range (s.player side).grave.length).filter fun i =>
    ((s.player side).grave[i]?).any (·.lying.call == n)
  (s.modifyPlayer side fun p =>
    { p with grave := dropIdxs gs p.grave, banished := p.banished ++ pickIdxs gs p.grave }).noteGrave side gs

/-- 处理后半句 `n`：`t` 是现在的局面，`s` 是这一环 `l` 处理之前的局面 -/
def State.goNext (t s : State) (l : Link) (n : Next) : State :=
  match n with
  | .fx e on foe => t.resolveOn (if foe then l.who.other else l.who) e (on.ref s l) l.source
  | .burn n =>
    match l.aimed.bind s.sideOf with
    | some w => if w == l.who then t.resolveOn l.who (.damage 0 n) none l.source
                else t.resolveOn l.who (.damage n 0) none l.source
    | none => t
  | .burnAtk both w =>
    let n := (l.aimed.map (s.burnBase w)).getD 0
    t.resolveOn l.who (if both then .damage (n / 2) (n / 2) else .damage n 0) none l.source
  | .healAtk =>
    match (s.chain[1]?.bind s.doerCard).map Card.kind with
    | some (.monster spec) => t.resolveOn l.who (.gainLP spec.atk) none l.source
    | _ => t
  | .burnTop =>
    match (s.chain[1]?.bind s.doerCard).map Card.kind with
    | some (.monster spec) => t.resolveOn l.who (.damage (max spec.atk spec.dfn) 0) none l.source
    | _ => t
  | .boost =>
    match t.findMon s.nextId with
    | some (w, m) => t.resolveOn l.who (.pump { n := t.origAtkOf w m }) (some (.monster m.id)) l.source
    | none => t
  | .twins =>
    match l.aimed.bind s.findMon with
    | some (_, m) => if (t.player l.who.other).grave.any (·.lying.call == m.call) then t.purge l.who.other m.call else t
    | none => t
  | .drawPer k => t.modifyPlayer l.who fun p => p.draw (p.ctlCount k (t.atkOf l.who))
  | .gapBurn => t.gapBurn l.who (l.aimed.bind t.findMon) l.mon
  -- 要再选一次卡的在 `State.sequel`
  | .pick .. => t

/-- 后半句把局面从 `t` 变成 `u` 之后：场上的卡看离场的怪兽的效果诱发（`State.mourn`），离场的怪兽、从手卡和卡组送去墓地的卡
自己的效果也诱发（`State.linkSpills`） -/
def State.mournFrom (u t : State) (l : Link) : State :=
  (u.notice (({ l with effect := .nothing } : Link).told (t.doerCard l)
    (u.lossNews ++ u.fellNews (some l.who) ++ u.linkSpills t l.who .nothing))).forget

/-- 后半句的条件（`Follow.ifs`、`Follow.piles`）现在对 `who` 成立吗 -/
def Follow.open (f : Follow) (t : State) (who : Side) : Bool :=
  f.ifs.all (·.holds t who) && f.piles.all (·.holds t who)

/-- **接着处理后半句**（`Follow`）：`s` 是第 `pos` 环 `l` 处理之前的局面，`t` 是前半句处理之后的。这一环没有被无效、
决斗没有结束、前半句做到了（`Did.ok`）、条件成立（`Follow.open`）的话处理后半句（`State.goNext`）；「然后」（`Follow.wait`）的话前半句诱发的
「……时，可以……」的效果错过时点，后半句什么都没有做的话不错过 -/
def State.followed (t s : State) (neg : List Nat) (pos : Nat) (l : Link) : State :=
  match l.follow with
  | some f =>
    if s.gameOver || t.gameOver || decide (pos ∈ neg) || s.monNegated l || s.trapNegated l || !f.did.ok s t l ||
        !f.open t l.who then t
    else if f.wait then
      let u := t.missTiming.goNext s l f.next
      if u = t.missTiming then t else u.mournFrom t l
    else (t.goNext s l f.next).mournFrom t l
  | none => t

/-- **和后半句写在一起的「这个效果的发动后，直到回合结束时自己不能……」**（`Follow.vow`）：这一环没有被无效、决斗没有结束的话
记下来，不管效果做到了没有（ygopro 的脚本最后注册它）。`State.sequel` 停下来选卡之前就记下：收录的卡里限制的都不是后半句做的事 -/
def State.vowed (t s : State) (neg : List Nat) (pos : Nat) (l : Link) : State :=
  match l.follow with
  | some f =>
    if s.gameOver || t.gameOver || decide (pos ∈ neg) || s.monNegated l || s.trapNegated l then t
    else t.modifyPlayer l.who (·.swearOath f.vow)
  | none => t

/-- 场上编号是 `id` 的怪兽作为基准（`Tie`），条件 `f` 变成什么；不在场上的话不变 -/
def State.tieTo (s : State) (id : Option Nat) (k : Tie) (f : CardFilter) : CardFilter :=
  match id.bind s.findMon with
  | some (side, m) => k.fit (k.base m) (s.atkOf side m) f
  | none => f

/-- 后半句选的卡的条件 `f`，加上和前半句的卡的关系 `k`：`s` 是这一环 `l` 处理之前的局面，`t` 是前半句处理之后的 -/
def Kin.fit (k : Kin) (t s : State) (l : Link) (f : CardFilter) : CardFilter :=
  match k with
  | .free => f
  | .same =>
    match l.aimed.bind s.findMon with
    | some (_, m) => { f with name := some m.call, orName := none }
    | none => f
  | .other =>
    match l.ref with
    | some (.card _ c _) => { f with except := c.call :: f.except }
    | _ => f
  | .otherAttr =>
    match t.findMon s.nextId with
    | some (_, m) => { f with notAttrs := m.spec.attr :: f.notAttrs }
    | none => f
  | .tie k => s.tieTo l.aimed k f

/-- 后半句 `e` 选的卡的条件换成 `g` 的 -/
def Effect.fit (e : Effect) (g : CardFilter → CardFilter) : Effect :=
  match e with
  | .search f lock gr => .search (g f) lock gr
  | .summonCard src f pos => .summonCard src (g f) pos
  | .swarm w => .swarm { w with f := g w.f }
  | .fromExtra f k => .fromExtra (g f) k
  | .dump f => .dump (g f)
  | .more (.toss f to) => .more (.toss (g f) to)
  | .more (.lay z) => .more (.lay { z with f := g z.f })
  | .more (.load z) => .more (.load { z with f := g z.f })
  | .reborn own f dfn neg pile lim wake down out foe => .reborn own (g f) dfn neg pile lim wake down out foe
  | .destroyMonsters mine opp f burn grave =>
    .destroyMonsters mine opp { f with races := if (g {}).races.isEmpty then f.races else (g {}).races } burn grave
  | e => e

/-- 后半句 `e`（`Next.pick`）作为连锁停下来选卡的一环（`State.sequel`）：不是卡的发动，不会被无效；`l` 是前半句的那一环。
速度只是为了连锁的形状（至少 2，不低于下面的环） -/
def Link.trailer (l : Link) (e : Effect) (may : Bool) : Link :=
  { who := l.who, card := none, effect := e, speed := max 2 l.speed, isTrap := false, ref := none,
    spellFx := l.card.isSome || l.spellFx, may }

/-- **后半句要再选一次卡**（`Next.pick`）：`s` 是第 `pos` 环 `l` 处理之前的局面，`t` 是处理之后的。这一环没有被无效、
决斗没有结束、前半句做到了（`Did.ok`）、条件成立（`Follow.open`）、有可以选的卡的话，返回要停下来选卡的一环
（`Link.trailer`），发动的一方选（`State.chooseStep`）；没有的话是 `none`。
「然后」「那之后」：选好的一环结算时，前半句诱发的「……时，可以……」的效果错过时点（`State.resolveLink`）；
选了不做的话不错过（ygopro 的脚本先问（`Duel.SelectYesNo`），再 `Duel.BreakEffect`） -/
def State.sequel (t s : State) (neg : List Nat) (pos : Nat) (l : Link) : Option Link :=
  match l.follow with
  | some f =>
    match f.next with
    | .pick e may kin =>
      let e := ((e.fit (kin.fit t s l)).landing s.nextId).sparing l.mon
      if s.gameOver || t.gameOver || decide (pos ∈ neg) || s.monNegated l || s.trapNegated l || !f.did.ok s t l ||
          !f.open t l.who || !t.canChoose l.who e then none
      else some (l.trailer e may)
    | _ => none
  | none => none

/-- 连锁的一环结算之后：连锁上有怪兽发动的效果（`Link.mon`），那只怪兽还在场上、效果已经无效的话，记下它的编号（`State.silent`）。
它在下面的环结算时离场的话，它的效果也不处理（`State.monNegated`）。ygopro 里是把效果无效的卡给那只怪兽的各环
`EFFECT_DISABLE_CHAIN`（`Duel.NegateRelatedChain`），离场时不重置；少数几张卡的脚本没有这一句（No.25 重装光学摄影机 焦点之力、
霞鸟 辉剑鸟、狮面草的鬃毛、最后的进军），模型里一样 -/
def State.silence (s : State) : State :=
  { s with silent := s.silent ++ (s.chain.filterMap Link.mon).filter fun id =>
      !s.silent.contains id && (s.me.monsters ++ s.opp.monsters).any fun m => m.id == id && m.muted }

/-- 从局面 `s` 到 `t`，哪些表侧表示的怪兽变成了里侧表示（`Happening.hid`；控制权变了的不算） -/
def State.sunk (t s : State) : List Happening :=
  let go := fun (side : Side) => ((t.player side).monsters.filter fun m =>
    !m.faceUp && (s.player side).monsters.any fun x => x.id == m.id && x.faceUp).map (side, ·)
  match go .mine ++ go .opp with
  | [] => []
  | ms => [.hid ms]

/-- 结算连锁的第 `pos` 环 `l`：之前结算的各环诱发的「……时，可以……」的效果错过时点（这一环的结算发生在后面）；
处理效果，特殊召唤的怪兽变成攻击对象的话马上变（`State.lured`）；这一环让怪兽离场了、特殊召唤了怪兽、把手卡或者卡组的卡
送去墓地了、让表侧表示的怪兽变成里侧表示了的话，场上的卡看它们的效果、送去墓地的卡自己的效果诱发
（`State.linkLosses`、
`State.landed`、`State.linkSpills`、`State.sunk`、`Link.told`、`State.fusedNews`、`State.notice`）；
有后半句的话接着处理（`State.followed`）；
作为这一环发动的代价离场的怪兽诱发的效果加入 `pending`（连锁结算完之后发动）；最后看控制权（`State.regrip`）、
进行中的攻击（`State.stopAttack`）和效果无效了的怪兽（`State.silence`） -/
def State.resolveLink (s : State) (neg : List Nat) (pos : Nat) (l : Link) : State × List Nat :=
  let r := s.missTiming.linkBody neg pos l
  let hs := l.told (s.doerCard l)
    (r.1.linkLosses l ++ r.1.landed s.nextId l ++ r.1.linkSpills s l.who l.effect ++ r.1.sunk s)
  let t := ((r.1.lured s.nextId l).notice (hs ++ r.1.fusedNews l hs)).forget
  ((((t.followed s neg pos l).vowed s neg pos l).addPending l.after).regrip.stopAttack.silence, r.2)

/-- 伤害计算后诱发的效果处理完了：记下要被战斗破坏的怪兽（`Monster.doomed`）还在场上的话，这时才被战斗破坏
（`Monster.byBattle`、`State.battleBreak`） -/
def State.fall (s : State) : State :=
  let f := fun (m : Monster) => { m with byBattle := true }
  (s.updateMonsters .mine (·.doomed) f).updateMonsters .opp (·.doomed) f

/-- 要被战斗破坏的怪兽（`State.fall`）离场，战斗破坏了对方怪兽、自己还在场上的怪兽的「战斗破坏对方怪兽时」的效果诱发（`State.destroying`） -/
def State.battleBreak (s : State) (b : Attack) : State :=
  let a := s.me.monster? b.attacker
  let d := b.target.bind s.opp.monster?
  let ka := a.any (·.byBattle)
  let kd := d.any (·.byBattle)
  let t := if kd then s.removeMonsters .opp fun m => b.target == some m.id else s
  let t := if ka then t.removeMonsters .mine (·.id == b.attacker) else t
  match a, d with
  | some a, some d => (t.destroying kd .mine a (b.before d)).destroying ka .opp d a
  | _, _ => t

/-- 伤害计算后诱发的效果处理完之后会被战斗破坏的怪兽（`State.battleBreak`） -/
def State.breakLost (s : State) (b : Attack) : List Lost :=
  (((b.target.bind s.opp.monster?).filter (·.doomed)).toList.map fun d =>
      ({ side := .opp, card := d.toCard, grave := d.goesToGrave } : Lost)) ++
    (((s.me.monster? b.attacker).filter (·.doomed)).toList.map fun a =>
      ({ side := .mine, card := a.toCard, grave := a.goesToGrave } : Lost))

/-- 伤害步骤结束时：`side` 一方战斗的怪兽 `m`（`atk`：它是攻击的怪兽；`m` 是伤害计算之前的样子）「伤害步骤结束时」的
效果诱发。还在场上的话是场上的它的效果；被战斗破坏了的话在墓地里照样诱发（ygopro 的 `aux.dsercon`），
对方的怪兽（`Monster.foreign`）除外（见 `Basic.lean` 开头的「简化」）。效果无效了的怪兽（`Monster.dulled`）留着编号：
发动了也不处理（`State.negatedMon`） -/
def State.stopFire (s : State) (side : Side) (atk : Bool) (m : Monster) : List Pend :=
  match (s.player side).monster? m.id with
  | some x => x.fires side (.clash .stop atk)
  | none =>
    if m.foreign then []
    else (m.fires side (.clash .stop atk)).map fun p => if m.dulled.isSome then p else { p with mon := none }

/-- 其中「守备表示的这张卡战斗过」的（`TrigCond.posed`）看 `m` 的表示形式 -/
def State.stopOne (s : State) (side : Side) (atk : Bool) (m : Monster) : List Pend :=
  (s.stopFire side atk m).filter (·.cond.posed m.pos none)

/-- 伤害步骤结束时战斗的两只怪兽 `a`（攻击的）、`d`（攻击对象，直接攻击没有）诱发的效果（`State.stopOne`），
发动条件现在成立的 -/
def State.stopFires (s : State) (a d : Option Monster) : List Pend :=
  (a.toList.flatMap (s.stopOne .mine true) ++ d.toList.flatMap (s.stopOne .opp false)).filter
    fun p => s.trigCond p.who p.cond

/-- 伤害步骤结束时：攻击的怪兽 `a` 向守备表示怪兽 `d` 攻击了（战斗开始时的样子），它还在场上、有「只再 1 次可以继续攻击」
（`MonsterSpec.rerun`）、墓地的条件满足、能再攻击（`State.canEncore`）的话记下（`State.encore`）。不是发动的效果
（ygopro 的 `EVENT_DAMAGE_STEP_END`，`EFFECT_TYPE_CONTINUOUS`） -/
def State.rerun (s : State) (a d : Option Monster) : State :=
  if d.any (·.pos != .attack) && (a.bind fun a => s.me.monster? a.id).any fun m =>
      m.spec.rerun.any (·.holds s .mine) && s.canEncore false m then
    { s with encore := a.map (·.id) }
  else s

/-- 场上的卡看被战斗破坏的怪兽的效果诱发（`State.mourn`），伤害步骤结束（`State.endDamageStep`），
「向守备表示怪兽攻击的场合，只再 1 次可以继续攻击」（`State.rerun`）。
战斗的两只怪兽 `a`、`d`（伤害计算之前的样子）「伤害步骤结束时」的效果诱发的话（`State.stopFires`），战斗还留着（`AttackStep.ended`），等它们处理完 -/
def State.concludes (s : State) (b : Attack) (a d : Option Monster) : State :=
  let t := (s.mourn.endDamageStep b).rerun a d
  let e : State := { t with battle := some { b with step := .ended } }
  let ps := e.stopFires a d
  if ps.isEmpty then t else e.addPending ps

/-- 伤害计算、战斗破坏之后（`t`，`lost` 是被战斗破坏的怪兽）：有怪兽被战斗破坏、有能响应的陷阱卡的话打开战斗破坏之后的窗口
（诱发了的效果也在这个窗口里先处理），不然先处理诱发了的效果 -/
def State.afterBattle (t : State) (lost : List Lost) : State :=
  if !lost.isEmpty && !t.gameOver && t.lostReady lost then t.openWindow (.battleDestroyed lost)
  else if t.hasPending then t.openTriggers true else t.lull

/-- 攻击的怪兽 `a` 重新选择攻击对象时能选对方第 `t` 只怪兽（`none` 是直接攻击）吗：攻击对象合法（`State.aimAt`）、攻击次数
允许（`State.stays`） -/
def State.reaim (s : State) (a : Monster) (t : Option Nat) : Option (Option Nat) := (s.aimAt a t).filter (s.stays a)

/-- 攻击的怪兽 `a` 重新选择攻击对象时有可以选的吗（`State.reaim`） -/
def State.canReaim (s : State) (a : Monster) : Bool :=
  (none :: (List.range s.opp.monsters.length).map some).any fun t => (s.reaim a t).isSome

/-- 要**重新选择攻击对象**（`Attack.rolled`）的攻击 `b` 能重新选择吗：没有停止（`Attack.stopped`），攻击的怪兽有可以攻击的对象
（`State.canReaim`），没有用完 `Player.effectsLeft`（一回合的长度有限；`State.setup` 给的次数多出 16 次） -/
def State.canReplay (s : State) (b : Attack) : Bool :=
  !b.stopped && s.me.effectsLeft != 0 && (s.me.monster? b.attacker).any s.canReaim

/-- **重新选择攻击对象**：打开只有回合玩家能行动的窗口（`Event.replay`），他选攻击对象（`State.reattack`）或者放弃
（`State.giveUp`）。用掉 1 次 `Player.effectsLeft`。ygopro 的 `process_battle_command`（`attack_rollback`） -/
def State.replay (s : State) : State :=
  { s.modifyPlayer .mine (·.spend 1) with window := some .replay, priority := .mine, passes := 0 }

/-- 效果把攻击对象变成了别的怪兽（`Attack.moved`），连锁结算完了：再打开一个响应窗口（`Event.replayed`），新的攻击对象
「被选择为攻击对象」（ygopro 的 `Duel.ChangeAttackTarget` 触发 `EVENT_BE_BATTLE_TARGET`）。用掉 1 次 `Player.effectsLeft` -/
def State.realign (s : State) (b : Attack) : State :=
  ({ s.modifyPlayer .mine (·.spend 1) with battle := some { b with moved := false } } : State).openWindow
    (.replayed b.turns)

/-- 伤害计算之后没有效果诱发的时候：伤害计算和战斗破坏（`State.damageCalc`），伤害步骤结束（`State.concludes`、`State.afterBattle`） -/
def State.finishCalc (s : State) (b : Attack) : State :=
  ((s.damageCalc b).concludes b (s.me.monster? b.attacker) (b.target.bind s.opp.monster?)).afterBattle (s.battleLost b)

/-- 连锁结算完了：结算中有效果诱发的话，先处理它们（新的连锁）；没有的话，继续进行中的攻击
（攻击宣言之后对方场上的怪兽变了的话重新选择攻击对象：`State.replay`；不能重新选择的话攻击结束；
效果把攻击对象变成了别的怪兽的话再打开响应窗口：`State.realign`），
伤害计算之后有效果诱发的话再处理它们（「伤害计算后」的效果、反转效果、「给与对方战斗伤害时」的效果，
怪兽的和场上的魔法陷阱卡的），要被战斗破坏的
怪兽等它们处理完才破坏（`State.strike`、`State.fall`、`State.battleBreak`）。有怪兽被战斗破坏、有能响应的陷阱卡（`State.lostReady`）的话，
打开战斗破坏之后的窗口（`Event.battleDestroyed`），诱发了的效果也在这个窗口里先处理（`State.afterBattle`） -/
def State.afterChain (s : State) : State :=
  if s.hasPending then
    s.openTriggers (match s.battle with
      | some b => b.step != .declared
      | none => false)
  else
  match s.battle with
  | none => s.lull
  | some b =>
    -- 决斗已经结束的话，攻击也不再继续
    if s.gameOver then { s with battle := none } else
    match b.step with
    | .declared =>
      if b.rolled then if s.canReplay b then s.replay else { s with battle := none }.lull
      else if s.attackValid b then
        if b.moved && s.me.effectsLeft != 0 then s.realign b else s.battleStart b
      else { s with battle := none }.lull
    | .started => if s.attackValid b then s.enterCalc b else (s.endDamageStep b).lull
    | .opened => if s.attackValid b then s.toDamageCalc b else (s.endDamageStep b).lull
    | .damageCalc =>
      let t := s.calcNow b
      -- 有效果诱发了：要被战斗破坏的怪兽等它们处理完才离场
      if t.hasPending then t.openTriggers true
      else (s.hush b).finishCalc b
    | .battled =>
      ((s.fall.battleBreak b).concludes b (s.me.monster? b.attacker)
        ((b.target.bind s.opp.monster?).map b.before)).afterBattle (s.breakLost b)
    | .ended => { s with battle := none }.lull

/-- 窗口 `w` 里的连锁结算完了（`State.afterChain`）。战斗已经结束、`w` 是伤害步骤里的窗口（`Event.inDamage`）的话，
还在伤害步骤里：结算中诱发的效果（巨大老鼠从卡组特殊召唤的怪兽让斯巴达咒术师的效果诱发）也在伤害步骤里处理，
不能连锁雷破这样的卡 -/
def State.afterWindow (s : State) (w : Option Event) : State :=
  if (s.battle.isNone && w.any Event.inDamage) && s.hasPending then s.openTriggers true else s.afterChain

/-- 召唤之际的窗口关上了（连锁结算完，`State.resolveFrom`）：`ids` 里还在场上的怪兽召唤成功，其他的被无效了。
有召唤成功的话：通常召唤、反转召唤记下「这回合召唤过」（`Player.summonedUp`），规则上的特殊召唤记下特殊召唤
（`Player.specials`，`sps` 是各只的记录），然后之前诱发的效果（`later`：解放的怪兽、作为素材的怪兽的）和召唤成功时
诱发的效果（`fires`）加入 `pending`，打开召唤成功的响应窗口（第一只的编号）。都被无效的话：只有 `later` 加入 `pending`
（「作为素材……的场合」的不算：没有召唤成功，`Pend.sum`），
之后和连锁结算完一样（`State.afterChain`）。召唤规则的特殊召唤、叠放的超量召唤「1 回合 1 次」被无效的话不算
（`State.used` 去掉那个卡名：ygopro 的 `EFFECT_COUNT_CODE_OATH`、`EFFECT_FLAG_OATH`）；通常召唤、灵摆召唤被无效了也算用过了 -/
def State.finishSummon (s : State) (ids : List Nat) (kind : SumKind) (later fires : List Pend) : State :=
  let up := ids.filter fun id => (s.me.monster? id).isSome
  let s := match kind with
    | .special sps over =>
      let lost := ((ids.zip sps).filter fun (x : Nat × Special) =>
        !up.contains x.1 && (x.2.how == SpHow.proc || over)).map fun (x : Nat × Special) => x.2.card.name
      { s with used := s.used.filter fun (u : Side × String × Ability) =>
          !(u.1 == Side.mine && u.2.2 == Ability.proc && lost.contains u.2.1) }
    | _ => s
  match up with
  | [] => (s.addPending (later.filter (·.sum.isNone))).afterChain
  | id :: _ =>
    match kind with
    | .normal | .again =>
      ((s.modifyPlayer .mine fun p => { p with summonedUp := true }).addPending (later ++ fires)).summonSuccess id
    | .flip =>
      ((s.modifyPlayer .mine fun p => { p with summonedUp := true }).addPending (later ++ fires)).openWindow
        (.summoned id true)
    | .special sps _ =>
      ((s.modifyPlayer .mine fun p =>
          { p with specials := p.specials ++
              ((ids.zip sps).filter (fun (x : Nat × Special) => up.contains x.1)).map Prod.snd }).addPending
        (later ++ fires)).openWindow (.special id)

/-- 结算到第 `pos` 环 `l` 时要停下来选卡吗：决斗还没结束，这一环没有被无效（怪兽的效果、陷阱卡的效果也没有被无效，
`State.monNegated`、`State.trapNegated`），效果要从卡组（手卡）选卡，而且现在有可以选的卡（没有的话照常结算：什么也不做） -/
def State.needsChoice (s : State) (neg : List Nat) (pos : Nat) (l : Link) : Bool :=
  !s.gameOver && !decide (pos ∈ neg) && !s.monNegated l && !s.trapNegated l && (s.lift l).canChoose l.who l.effect

/-- 从最后加入的一环开始结算连锁 `ls`（`neg` 是已经被无效的各环）。结算到要选卡的一环时停下来
（`resolving`），等那一环的控制者选卡（`State.chooseStep`）；一环结算之后还有要再选卡的后半句的话（`State.sequel`）
也停下来；全部结算完之后关闭窗口，然后 `afterWindow`（召唤之际的窗口是 `finishSummon`）。
结算每一环时 `chain` 是这一环和它下面还没有结算的各环，已经结算完、送去墓地的卡在 `leaving` 里（ygopro 里这些卡都还在场上：`State.chainCards`）；全部结算完时清空 -/
def State.resolveFrom (s : State) (neg : List Nat) : List Link → State
  | [] =>
    let t := { s with chain := [], window := none, priority := .mine, passes := 0, resolving := none, graveOut := [],
                      banOut := [], leaving := [], noTrapChain := false, silent := [] }
    match s.window with
    | some (.summoning ids kind later fires) => t.finishSummon ids kind later fires
    | w => t.afterWindow w
  | l :: ls =>
    if s.needsChoice neg ls.length l then { s with chain := l :: ls, resolving := some neg }
    else
      let r := { s with chain := l :: ls }.resolveLink neg ls.length l
      match r.1.sequel { s with chain := l :: ls } neg ls.length l with
      | some k => { r.1 with chain := k :: ls, resolving := some r.2 }
      | none => r.1.resolveFrom r.2 ls

/-- 2 环以上的连锁开始结算：自己的主要阶段 1 的话，自己场上表侧表示的「连击」怪兽（`MonsterSpec.combo`）
记下（`Monster.comboed`），这回合可以攻击 2 次。ygopro 里是第 2 环以后的每一环加入连锁时记下（`EVENT_CHAINING`）；
连锁加入的过程中场上表侧表示的怪兽不会多出来，作为代价离场的怪兽也不会再攻击，所以开始结算时记下也一样。
召唤之际的窗口里正在召唤的怪兽（`Event.summoning`）还没有召唤成功，效果还没有适用，不记 -/
def State.markCombo (s : State) : State :=
  if s.phase == .main1 && 2 ≤ s.chain.length then
    let skip : List Nat := match s.window with
      | some (.summoning ids ..) => ids
      | _ => []
    s.modifyPlayer .mine fun p => { p with monsters := p.monsters.map fun m =>
      if m.spec.combo && m.faceUp && !skip.contains m.id then { m with comboed := true } else m }
  else s

/-- 双方都放弃了：结算连锁（中途可能停下来选卡），关闭窗口，然后 `State.afterWindow`。
2 环以上的连锁的话先记下「连击」怪兽（`State.markCombo`） -/
def State.closeWindow (s : State) : State := s.markCombo.resolveFrom [] s.chain

/-- 「选一种处理」（`More.either`）选的 `t` 是哪一种：`Target.altAt k _` 是第 `k` 种 -/
def Target.way (t : Option Target) (ws : List Way) : Option Way :=
  match t with
  | some (.altAt k _) => ws[k]?
  | _ => none

/-- 结算时选好了：这一环记下选的卡 `r`。「选一种处理」的效果（`More.either`）的话，这一环同时换成选的那一种处理的效果
（`Way.effect`；怪兽的效果是 `Way.trig`），接下来和只有那一种处理的卡一样 -/
def Link.steer (l : Link) (t : Option Target) (r : Ref) : Link :=
  match l.trig, l.effect with
  | none, .more (.either ws) =>
    match Target.way t ws with
    | some w => { l with effect := w.effect, ref := some r }
    | none => { l with ref := some r }
  | some (.more (.either ws)), _ =>
    match Target.way t ws with
    | some w => { l with effect := w.effect, trig := some w.trig, ref := some r }
    | none => { l with ref := some r }
  | _, _ => { l with ref := some r }

/-- 结算到要选卡的一环 `l` 时选 `t`：返回带着选好的卡的一环。有可以选的卡的话必须选一张合法的卡；
没有的话（连锁不会停在这样的一环上）只能不选（`t = none`），照常结算 -/
def State.chooseFor (s : State) (l : Link) (t : Option Target) : Option Link :=
  match (s.lift l).choiceRef l.who l.effect t with
  | some r => some (l.steer t r)
  | none => if t.isNone && !(s.lift l).canChoose l.who l.effect then some l else none

/-- 选好了的一环还要不要接着选：双方各选 1 只怪兽交换控制权（`Effect.trade`）的第一步选完之后，这一环换成
第二步（`Effect.cede`，记着选好的那一只），由对方选；双方各自从手卡选卡（`Effect.deal`）的第一步选完之后换成第二步
（`Effect.dealt`，记着选好的手卡），由另一方选。别的都不用再选 -/
def Link.next (l : Link) : Option Link :=
  match l.trig, l.effect, l.ref with
  | none, .trade _ loose stuck, some (.monster a) => some { l with effect := .cede (some a) loose stuck, ref := none }
  | none, .deal d, some (.discard hs) => some { l with effect := .dealt d hs, ref := none }
  | _, _, _ => none

/-- 有要再选卡的后半句（`Follow.picks`）的一环：结算时停下来选卡，`Link.weight` 多算那一环的（`Follow.held`） -/
def Link.heavy (l : Link) : Bool := l.follow.any Follow.picks

/-- 连锁结算停在的一环选好了（`l`，下面还有 `ls`）：还要接着选的话（`Link.next`）连锁还停在这一环，等下一步选；
不用的话这一环用选好的卡结算，有要再选卡的后半句的话停下来（`State.sequel`），没有的话接着结算连锁 -/
def State.goOn (s : State) (neg : List Nat) (l : Link) (ls : List Link) : State :=
  match l.next with
  | some l2 => { s with chain := l2 :: ls }
  | none =>
    let r := s.resolveLink neg ls.length l
    match if l.heavy then r.1.sequel s neg ls.length l else none with
    | some k => { r.1 with chain := k :: ls, resolving := some r.2 }
    | none => r.1.resolveFrom r.2 ls

/-- 连锁结算停在要选卡的一环时，选的一方（`Link.chooser`）选 `t`，然后接着处理（`State.goOn`）。
「可以」的后半句（`Link.may`）能选不做（`t = none`）：什么都不发生，接着结算连锁 -/
def State.chooseStep (s : State) (neg : List Nat) (t : Option Target) : Option State :=
  match s.chain with
  | l :: ls =>
    if l.may && t.isNone then some (s.resolveFrom neg ls)
    else match s.chooseFor l t with
      | some l' => some (s.goOn neg l' ls)
      | none => none
  | [] => none

/-- 重新选择攻击对象时不能放弃吗：攻击的怪兽「可以攻击的场合必须作出攻击」（`MonsterSpec.mustAttack`），现在能攻击
（`State.canReaim`） -/
def State.mustReplay (s : State) : Bool :=
  s.phase == .battle && (s.fighter .mine).any fun a => a.mustAttack && s.canReaim a

/-- 不重新选择攻击对象：这次攻击结束（攻击次数已经用掉了），关闭窗口 -/
def State.giveUp (s : State) : State := ({ s with battle := none } : State).closeWindow

/-- 放弃这次优先权。第二次连续放弃时结算连锁、关闭窗口。开放状态下不能放弃。
重新选择攻击对象（`Event.replay`）时是不再攻击（`State.giveUp`），必须攻击的怪兽不行（`State.mustReplay`） -/
def State.pass (s : State) : Option State :=
  match s.window with
  | none => none
  | some .replay => if s.mustReplay then none else some s.giveUp
  | some _ =>
    if s.passes == 0 then some { s with priority := s.priority.other, passes := 1 }
    else some s.closeWindow

/-! ## 发动 -/

/-- 卡的咒文速度：通常魔法（以及永续、装备、场地魔法）1，速攻魔法、通常陷阱、永续陷阱、手坑 2，反击陷阱 3 -/
def CardKind.speed : CardKind → Nat
  | .monster spec =>
    -- 从手卡发动的起动效果的速度是 1，手坑是 2
    match spec.handTrap with
    | some (.main, _) => 1
    | _ => 2
  | .spell t .. => if t == .quick then 2 else 1
  | .trap t .. => if t == .counter then 3 else 2

/-- 发动这种卡的时点（魔法卡没有条件：`Card.timing` 另外看） -/
def CardKind.trigger : CardKind → Trigger
  | .monster m => (m.handTrap.map (·.1)).getD .free
  | .spell .. => .free
  | .trap _ tr .. => tr

/-- 发动这种卡的代价。手坑（从手卡发动的怪兽的效果）的代价是把这张卡丢弃（`Player.leave`），另外还有 `MonsterSpec.handCost` -/
def CardKind.cost : CardKind → Cost
  | .monster m => m.handCost
  | .spell _ _ c _ => c
  | .trap _ _ _ c _ => c

/-- 连锁上最后一环的速度（没有连锁时是 0） -/
def State.topSpeed (s : State) : Nat :=
  match s.chain with
  | l :: _ => l.speed
  | [] => 0

/-- 现在是召唤之际的窗口（`Event.summoning`）：只能发动「怪兽召唤之际」的卡（`Trigger.summoning`），
「没有条件」的卡（通常陷阱、速攻魔法、D.D.乌鸦）不能发动 -/
def State.summoning (s : State) : Bool :=
  match s.window with
  | some (.summoning ..) => true
  | _ => false

/-- 效果是这样的话（`f`：`Effect.fetches`、`Effect.robs`、`Effect.spSummons`），后半句（`Follow`）也这样吗 -/
def Next.does (f : Effect → Bool) : Next → Bool
  | .fx e _ _ | .pick e _ _ => f e
  | .drawPer _ => f (.draw 1)
  | .twins => f (.banishGrave {})
  | _ => false

/-- 连锁上的一环 `l` 包含特殊召唤怪兽的效果吗（`Effect.spSummons`，把自己特殊召唤的、后半句的也算） -/
def Link.calls (l : Link) : Bool :=
  l.effect.spSummons || l.rise.isSome || l.follow.any (·.next.does Effect.spSummons)

/-- 连锁上的一环 `l` 是 `a` 能无效的发动吗（`SumWhen.alt`）：魔法·陷阱卡的发动（发动的卡在这一环上），
怪兽的效果的发动（没有卡；魔法陷阱卡在场上、墓地发动的效果不算，`Link.spellFx`），包含特殊召唤怪兽的效果的发动
（`Effect.spSummons`，后半句也算；也只有卡的发动和怪兽的效果，ygopro 的神之警告：`re:IsActiveType(TYPE_MONSTER)` 或者
`re:IsHasType(EFFECT_TYPE_ACTIVATE)`） -/
def NegAlt.ok (a : NegAlt) (l : Link) : Bool :=
  match a with
  | .none => false
  | .spellTrap => l.card.isSome
  | .monster => l.card.isNone && !l.spellFx
  | .summons => l.calls && !l.spellFx
  | .both => l.card.isSome || !l.spellFx

/-- 召唤成功的响应窗口里（`special` 为真时也算规则上的特殊召唤的窗口），刚召唤成功、还在场上的怪兽；
不是这样的窗口的话是 `none`。召唤的总是回合玩家（`State.me`）。规则上的特殊召唤的窗口记着第一只的编号，
灵摆召唤的其他几只的编号接着它；窗口里只组连锁、还没有结算，没有别的怪兽出场 -/
def State.summonedNow (s : State) (special : Bool) : Option (List Monster) :=
  match s.window with
  | some (.summoned id _) => some (s.me.monsters.filter (·.id == id))
  | some (.special id) => if special then some (s.me.monsters.filter (id ≤ ·.id)) else none
  | _ => none

/-- 召唤的怪兽里有表侧表示、攻击力 `minAtk` 以上的吗（`State.summonedNow`） -/
def State.summonedAtk (s : State) (ms : List Monster) (minAtk : Nat) : Bool :=
  ms.any fun m => m.faceUp && decide (minAtk ≤ s.atkOf .mine m)

/-- 连锁上的一环以之为对象的 1 张卡（`State.shots`） -/
structure Shot where
  /-- 在哪一方的场上、墓地、除外状态 -/
  side : Side
  /-- 是场上的卡 -/
  field : Bool := false
  /-- 是场上的怪兽的话，是哪一只 -/
  mon : Option Monster := none
  /-- 是魔法与陷阱区的卡的话，是哪一张 -/
  set : Option SetCard := none
  /-- 是墓地的卡 -/
  grave : Bool := false

/-- 场上编号是 `id` 的卡，作为对象（`Shot`） -/
def State.shotAt (s : State) (id : Nat) : List Shot :=
  match s.findMon id with
  | some (w, m) => [{ side := w, field := true, mon := some m }]
  | none => ((s.me.spellTraps.filter (·.id == id)).map fun c => { side := .mine, field := true, set := some c }) ++
      (s.opp.spellTraps.filter (·.id == id)).map fun c => { side := .opp, field := true, set := some c }

/-- 效果 `e` 这一环记着的 `r` 里，作为对象的场上的卡的编号：有的效果把发动的怪兽自己也记着（`TrigEffect.withSelf`、
`TrigEffect.selfRef`、`Effect.quickRef`），那不是对象 -/
def Effect.aimIds (e : Effect) : Ref → List Nat
  | .monster id | .spellTrap id | .take id _ => [id]
  | .cards ids =>
    match e with
    | .setStat z => if z.withSelf then ids.take 1 else ids
    | .sendMonster h => if h.withSelf then ids.take 1 else ids
    | _ => ids
  | .swap a _ b _ => if e == .swapSelf then [b] else [a, b]
  | _ => []

/-- 两个对象处理方法不同的效果的一半的对象（`Duo`、`State.shots`） -/
def State.markShots (s : State) (a : Marks) : List Shot :=
  a.ids.flatMap s.shotAt ++ ((a.mine.map fun _ => { side := .mine, grave := true }) ++
    a.opp.map fun _ => { side := .opp, grave := true })

/-- **连锁上的一环 `l` 的对象**（ygopro 的 `CHAININFO_TARGET_CARDS`；不取对象的效果没有：`Effect.aims`） -/
def State.shots (s : State) (l : Link) : List Shot :=
  if l.effect.aims then
    match l.ref with
    | some (.grave side ..) => [{ side, grave := true }]
    | some (.banished side ..) => [{ side }]
    | some (.graves mine opp) =>
      (mine.map fun _ => { side := .mine, grave := true }) ++ opp.map fun _ => { side := .opp, grave := true }
    | some (.duo a b) => s.markShots a ++ s.markShots b
    | some r => (l.effect.aimIds r).flatMap s.shotAt
    | none => []
  else []

/-- 对象 `xs` 是 `a` 说的那样吗（`who` 是要发动的一方） -/
def Aimed.ok (a : Aimed) (who : Side) (xs : List Shot) : Bool :=
  match a with
  | .mon f only => (!only || xs.length == 1) && xs.any fun x => x.mon.any (f.matches who x.side)
  | .field only => (!only || xs.length == 1) && xs.any (·.field)
  | .own => xs.any (·.side == who)
  | .mine sets => xs.any fun x => x.field && x.side == who && (!sets || x.mon.isNone)
  | .grave => xs.any (·.grave)
  | .ownOr f => xs.any fun x => x.side == who &&
      (x.mon.any (fun m => !m.faceUp || f.matches m.seen) || x.set.any fun c => !c.faceUp || f.matches c.card)

/-! ### 发动的效果是什么样的（`Chaining`） -/

/-- 发动效果的卡，发动的时候在哪里：从手卡发动的魔法卡算在场上 -/
def Link.place (l : Link) : Place :=
  match l.body, l.rise.map Riser.place with
  | some b, _ => b.place
  | none, some .hand => .hand
  | none, some (.grave _) => .grave
  | none, some (.banished _) | none, some .gone => .away
  | none, none => .field

/-- 场上 `f` 说的怪兽，作为要破坏的卡（`State.perils`） -/
def State.monShots (s : State) (f : Side → Monster → Bool) : List Shot :=
  [Side.mine, .opp].flatMap fun w => ((s.player w).monsters.filter (f w)).map fun m =>
    { side := w, field := true, mon := some m }

/-- 场上 `f` 说的魔法陷阱卡，作为要破坏的卡（`State.perils`）：连锁上更早发动的卡也在场上（最后一环自己不算） -/
def State.setShots (s : State) (f : Side → SetCard → Bool) : List Shot :=
  [Side.mine, .opp].flatMap fun w =>
    (((s.player w).spellTraps.filter (f w)).map fun _ => { side := w, field := true }) ++
      (s.chain.drop 1).filterMap fun k => k.card.bind fun c =>
        if k.who == w && f w { card := c, faceUp := true } then some { side := w, field := true } else none

/-- 连锁上第 2 环起的一环要无效它下面的一环并破坏：破坏的那张卡（发动的卡、场上的卡在场上，手卡的卡不在） -/
def State.victimShots (s : State) : List Shot :=
  match s.chain[1]? with
  | some v =>
    if v.card.isSome || v.base.isSome then [{ side := v.who, field := true }]
    else match v.mon with
      | some id => s.shotAt id
      | none => if v.rise.any (·.place == .hand) then [{ side := v.who }] else []
  | none => []

/-- 后半句是把作为对象的卡破坏吗（`Effect.destroyCards`；`State.perils`） -/
def Next.kills : Next → Bool
  | .fx (.destroyCards ..) .. => true
  | _ => false

/-- **效果要破坏的卡**（`Deed.wrecks`；连锁上最后一环 `l` 的，接着处理的后半句不算；ygopro 的
`Duel.GetOperationInfo(ev,CATEGORY_DESTROY)`）：那些卡，和里面不会破坏的张数（「攻击力最高的 1 只」有几只相同的时候） -/
def State.perils (s : State) (l : Link) : List Shot × Nat :=
  match l.effect with
  | .destroyMonster _ false | .destroyCard _ false .. | .destroyCards .. | .removeSpellTrap false =>
    ((s.shots l).filter (·.field), 0)
  | .destroyMonsters mine opp f _ _ =>
    (s.monShots fun w m => (if w == l.who then mine else opp) && f.hits l.who w l.ref m, 0)
  | .destroySpellTraps mine opp => (s.setShots fun w _ => if w == l.who then mine else opp, 0)
  | .sweep z =>
    if z.send || z.ban then ([], 0)
    else (s.monShots (fun w m => z.strikes l.ref (w == l.who) m) ++ s.setShots fun w c => z.hits (w == l.who) c, 0)
  | .massRemoval attackPos false .. => (s.monShots fun w m => w != l.who && (m.pos == .attack) == attackPos, 0)
  | .removeAttacker false .. | .destroyFoe .. | .destroySummoned _ false _ | .smite { kill := true, .. } =>
    (match l.ref with
     | some (.monster id) => s.shotAt id
     | some (.cards ids) => ids.flatMap s.shotAt
     | _ => [], 0)
  | .destroyTop t =>
    let xs := s.monShots fun w m => s.isTop l.who t w m
    (xs, xs.length - 1)
  | .sendMonster h => (if h.kill then (s.shots l).filter (·.field) else [], 0)
  | .more (.raze f n d) => (s.monShots (s.razeHits l.who f n d), 0)
  -- 前一半、后一半里破坏的那一半（永火雷破破坏的是后一半）
  | .more (.duo d) =>
    match l.ref with
    | some (.duo a b) =>
      ((if d.how == .kill then a.ids else if l.follow.any (·.next.kills) then b.ids else []).flatMap s.shotAt, 0)
    | _ => ([], 0)
  | .negateActivation z => (if z.spare || z.to.isSome then [] else s.victimShots, 0)
  | .negateSummon f .destroy =>
    -- 召唤被无效的怪兽还没有召唤成功，不算在场上；另一个时点（发动的无效）和 `negateActivation {}` 一样
    match l.ref, s.window with
    | none, some (.summoning ids ..) =>
      ((s.me.monsters.filter fun m => ids.contains m.id && f.matches l.who .mine m).map fun _ => { side := .mine }, 0)
    | _, _ => (s.victimShots, 0)
  | _ => ([], 0)

/-- 效果 `e` 是无效发动、效果的吗（ygopro 的 `CATEGORY_NEGATE`；只是效果无效的是 `CATEGORY_DISABLE`，不算） -/
def Effect.negates : Effect → Bool
  | .negateActivation z => !z.soft
  | _ => false

/-- 连锁上最后一环 `l` 要破坏的卡里有 `h` 说的那么多吗（`who` 是要发动的一方） -/
def Harm.ok (h : Harm) (s : State) (who : Side) (l : Link) : Bool :=
  let x := s.perils l
  let ok := fun (y : Shot) => (y.field || h.raw) && (!h.own || y.side == who) && h.prey.all (· == y.mon.isSome)
  decide (h.least + x.2 ≤ x.1.countP ok) && (!h.sole || (x.1.length == 1 && x.1.all ok)) &&
    match h.noNeg with
    | none => true
    | some all => !(l.effect.negates && (all || s.chain[1]?.any (·.card.isSome)))

/-- 效果给与伤害吗：给与发动的一方的对方、给与发动的一方自己（战斗伤害不算） -/
def Effect.burns : Effect → Bool × Bool
  | .damage a b => (a != 0, b != 0)
  | .destroyMonsters _ _ _ n _ | .removeAttacker _ n _ => (n != 0, false)
  | .destroyCard _ _ _ q => (q.isSome, false)
  | .massRemoval _ _ _ b => (b, b)
  | .negateAttack _ .damage _ | .negateAttack _ (.tally ..) _ | .negateAttack _ .half _ => (true, false)
  | .redirect (.direct b) => (b, false)
  | .foeDo .sting => (true, false)
  | .smite z => (z.burn != 0 || z.orig != 0, false)
  | .tally _ _ gain | .lost _ gain | .halfHurt _ _ gain => (!gain, false)
  | .more (.wreck _ b _ how ..) => (b || how == .scorch || how == .singe, false)
  | .sendMonster h => (h.burn != 0, false)
  | .swarm w => (w.burn != 0, w.hurt != 0)
  | _ => (false, false)

/-- 效果包含从卡组把卡加入手卡（抽卡也算）、特殊召唤、送去墓地吗（灰流丽；从卡组除外、把卡放回卡组不算） -/
def Effect.fetches : Effect → Bool
  | .draw _ | .draws .. | .shieldDraw _ | .drawDiscard .. | .drawBanish .. | .drawTo .. | .handReset _ | .foeReset _
  | .search .. | .dump _ | .foeDump .. | .mill .. => true
  | .summonCard src _ _ => src.fromDeck
  | .swarm w => !w.fromHand
  | .deal d => d.first != 0 || d.last != 0
  | .destroyCard _ _ n _ => n != 0
  | .more (.mayDraw _) | .more (.dupe _) | .more (.toss _ .trade) => true
  | .more (.either ws) => ws.any Way.digs
  | .negateActivation z => z.bribe
  | .lp (.reset ..) | .lp (.drawGap _) => true
  | _ => false

/-- 效果包含把墓地的卡加入手卡、回到卡组、除外，从墓地特殊召唤吗（屋敷童） -/
def Effect.robs : Effect → Bool
  | .reborn _ _ _ _ pile .. | .recover _ pile => pile != .banished
  | .search _ _ g => g
  | .summonCard src _ _ => src.fromGrave
  | .graves g => g.lay.isNone
  | .banishGrave _ | .refill => true
  | .more (.either ws) => ws.any Way.gains
  | .more (.salvage _) => true
  | .more (.load z) => z.grave
  | .more (.duo d) => d.fst.g.isSome
  | _ => false

/-- 效果让发动的一方丢弃自己的手卡吗（守墓的监视者；ygopro 的 `CATEGORY_HANDES_SELF`）：双方丢弃的也算，「送去墓地」的不算 -/
def Effect.rakes : Effect → Bool
  | .drawDiscard .. | .handReset .. => true
  | .deal d | .dealt d _ => d.discard
  | .more (.toss _ to) => to == .discard
  | _ => false

/-- 后半句给与伤害吗（和 `Effect.burns` 一样，相对于发动的一方） -/
def Next.burns : Next → Bool × Bool
  | .fx e _ foe => if foe then (e.burns.2, e.burns.1) else e.burns
  | .burn _ => (true, false)
  | .burnAtk both _ => (true, both)
  | .burnTop => (true, false)
  | .pick e _ _ => e.burns
  | _ => (false, false)

/-- 连锁上最后一环 `l` 的效果是 `d` 说的那样吗（`who` 是要发动的一方）。把自己特殊召唤的效果（`Link.rise`）：
从墓地的话算「从墓地特殊召唤」（已经除外了的不算，`RiseAt.gone`） -/
def Deed.ok (d : Deed) (s : State) (who : Side) (l : Link) : Bool :=
  match d with
  | .wrecks h => h.ok s who l
  | .hurts me =>
    let x := l.effect.burns
    let y := (l.follow.map fun f => f.next.burns).getD (false, false)
    let foe := x.1 || y.1
    let own := x.2 || y.2
    if me then (if l.who == who then own else foe) else foe || own
  | .digs => l.effect.fetches || l.follow.any (·.next.does Effect.fetches)
  | .robs => l.effect.robs || l.follow.any (·.next.does Effect.robs) || l.rise.any (·.place.origin == .grave)
  | .foils =>
    match l.effect with
    | .negateSummon .. => l.ref.isNone
    | _ => false
  | .calls => l.calls
  | .rakes => l.effect.rakes || l.follow.any (·.next.does Effect.rakes)
  | .denies =>
    match l.effect with
    | .negateSummon .. => l.ref.isNone || s.chain[1]?.any (·.card.isSome)
    | e => e.negates && s.chain[1]?.any (·.card.isSome)

/-- `c` 说的那样发动的、那时候发动的吗（`Chaining.cue`；`who` 是要发动的一方，`l` 是连锁上最后一环）。攻击的总是回合玩家的怪兽，
所以「自己的怪兽向对方怪兽攻击宣言的时候」要是回合玩家 -/
def Cue.ok (c : Cue) (s : State) (who : Side) (l : Link) : Bool :=
  match c with
  | .inStep => s.inDamage
  | .clash => s.window == some .attackDeclared && who == .mine && s.battle.any (·.target.isSome)
  | c => l.cues.contains c

/-- 连锁上最后一环 `l` 是场上满足 `f` 的怪兽发动的吗（`who` 是要发动的一方；`Chaining.doer`）：那只怪兽现在的样子；
把自己解放作为代价、已经不在场上的话看它发动时的样子（`Body.mon`），这时候 `f` 写了表示形式的不行 -/
def MonsterFilter.did (f : MonsterFilter) (s : State) (who : Side) (l : Link) : Bool :=
  match l.mon.bind s.findMon, l.body.bind Body.mon with
  | some x, _ => f.matches who x.1 x.2 && (!f.fresh || x.2.fresh)
  | none, some m => f.defense.isNone && f.matches who l.who m && (!f.fresh || m.fresh)
  | none, none => false

/-- 连锁上最后一环 `l` 满足 `k` 的条件吗（`who` 是要发动的一方）：对象，在哪里发动的，发动的怪兽、卡，做什么，怎么发动的 -/
def Chaining.fits (k : Chaining) (s : State) (who : Side) (l : Link) : Bool :=
  k.aims.all (·.ok who (s.shots l)) && !(k.noStep && s.inDamage) &&
    ((k.spot.isEmpty || k.spot.contains l.place) &&
      k.doer.all (·.did s who l) &&
      (k.src.all fun f => (s.doerCard l).any f.matches) &&
      (!k.twin || (s.doerCard l).any fun c => (s.player l.who).grave.any (·.lying.call == c.call)) &&
      (k.does.all (·.ok s who l) && k.cue.all (·.ok s who l)))

/-- 不是卡的发动的魔法陷阱卡的效果（`Link.spellFx`）：是陷阱卡的吗 -/
def Link.trapFx (l : Link) : Bool :=
  l.spellFx && ((l.base.map (·.card)).or (l.body.map Body.card)).any (·.kind.isTrap)

/-- 连锁上的一环 `l` 是和卡 `c` 同一种类（怪兽、魔法、陷阱）的卡、效果的发动吗 -/
def Link.sameSort (l : Link) (c : Card) : Bool :=
  match c.kind with
  | .monster _ => l.card.isNone && !l.spellFx
  | .trap .. => l.isTrap || (l.card.isNone && l.trapFx)
  | .spell .. => if l.card.isSome then !l.isTrap else l.spellFx && !l.trapFx

/-- 作为代价丢弃（送去墓地）的手卡 `cs` 和连锁上最后一环是同一种类的卡吗（`Chaining.kin`） -/
def State.kinOk (s : State) (tr : Trigger) (cs : List Card) : Bool :=
  match tr with
  | .chaining k => !k.kin || (s.chain.head?.any fun l => cs.all l.sameSort)
  | _ => true

/-- `who` 现在满足 `tr` 这个时点吗 -/
def State.triggerOk (s : State) (who : Side) : Trigger → Bool
  | .free =>
    s.window != some .damageCalc && s.window != some (.trigger true) && s.window != some .replay &&
      s.window != some .damageStep && s.lostNow.isNone && !s.summoning
  | .attack direct whose f =>
    -- 攻击的总是回合玩家的怪兽：「对方怪兽」攻击只有回合玩家的对方能用
    s.window == some .attackDeclared && whose.all (· == who) &&
      (match s.battle with
       | some b => !direct || b.target.isNone
       | none => false) &&
      f.all fun f => (s.fighter .mine).any (f.matches who .mine)
  | .targeted f =>
    (s.window == some .attackDeclared || s.window.any (·.isReplayed)) && who == .opp &&
      (s.fighter .opp).any (f.matches .opp .opp)
  | .summon minAtk special anyone =>
    -- ygopro：落穴、奈落的落穴的 `target` 在 `chk==0` 时要求召唤的怪兽表侧表示、攻击力够；
    -- 激流葬、伏兵只要有召唤成功这件事（激流葬要场上有怪兽，伏兵要手卡有能特殊召唤的怪兽：`State.refFor`）
    (anyone || who == .opp) &&
      match s.summonedNow special with
      | some ms => minAtk == 0 || s.summonedAtk ms minAtk
      | none => false
  | .damageCalc => s.window == some .damageCalc && who == .opp
  | .trapActivated =>
    match s.chain with
    | l :: _ => l.isTrap
    | [] => false
  | .oppSpellTrap =>
    match s.chain with
    | l :: _ => l.who != who && l.card.isSome
    | [] => false
  | .oppTrap =>
    match s.chain with
    | l :: _ => l.who != who && l.isTrap
    | [] => false
  | .oppSpell =>
    match s.chain with
    | l :: _ => l.who != who && l.card.isSome && !l.isTrap
    | [] => false
  | .monsterEffect opp =>
    match s.chain with
    | l :: _ => l.card.isNone && !l.spellFx && (!opp || l.who != who)
    | [] => false
  | .spellActivated =>
    match s.chain with
    | l :: _ => l.card.isSome && !l.isTrap
    | [] => false
  | .summonEffect =>
    match s.chain with
    | l :: _ => l.card.isNone && l.onSummon
    | [] => false
  | .summoning w =>
    match s.window, s.chain with
    | some (.summoning ids kind _ _), [] =>
      (match kind with
       | .normal | .again => w.normal
       | .flip => w.flip
       | .special .. => w.special) && (!w.opp || who == .opp) && (!w.single || ids.length == 1)
    | _, l :: _ => w.alt.ok l
    | _, [] => false
  | .main => who == .mine && s.isOpen && s.isMain
  | .battleDestroyed f grave =>
    match s.lostNow with
    | some lost => lost.any fun l => l.side == who && (!grave || l.grave) && f.matches l.card
    | none => false
  | .hurt n => s.window == some .damageCalc && s.hurtAtLeast who n
  | .brawl z => s.window == some (if z.late then .damageCalc else .damageStep) && s.brawlOk who z
  | .chaining k =>
    (!k.battle || s.phase == .battle) && (!k.notCalc || s.window != some .damageCalc) &&
      match s.chain with
      | l :: _ => (!k.opp || l.who != who) && k.fits s who l &&
        match l.card with
        | some c => k.card.any (·.matches c)
        | none => if l.spellFx then k.other else k.monster
      | [] => false
  | .foeTurn battle =>
    who == .opp && (s.phase == .battle) == battle && s.window != some .damageCalc &&
      s.window != some (.trigger true) && s.window != some .replay && s.window != some .damageStep &&
      s.lostNow.isNone && !s.summoning

/-- 发动速攻魔法卡的时点：写着「伤害步骤（伤害计算时）才能发动」的卡（`Trigger.brawl`；九十九斩）只在那个窗口里；
别的卡和没有条件的一样，另外的条件在 `State.condOk` 里看 -/
def Card.time (c : Card) : Trigger :=
  match c.timing with
  | some (.brawl z) => .brawl z
  | _ => .free

/-- `who` 现在能从手卡（`fromHand`）或者魔法与陷阱区发动这种卡吗（不考虑速度、代价和对象）；`q` 是速攻魔法卡的时点
（`Card.time`） -/
def State.timingOk (s : State) (who : Side) (fromHand : Bool) (k : CardKind) (q : Trigger := .free) : Bool :=
  match k with
  | .monster spec =>
    -- 手坑：时点是「没有条件」的（D.D.乌鸦）和速攻魔法一样，开放状态下回合玩家也能发动（`State.canActivate`）；
    -- 从手卡发动的起动效果（`Trigger.main`）和通常魔法一样只在开放状态下；其他的手坑只在它的时点的窗口里
    fromHand &&
      match spec.handTrap with
      | some (tr, _) => (s.window.isSome || tr == .free || tr == .main) && s.triggerOk who tr
      | none => false
  | .spell t .. =>
    (if t == .quick then (!fromHand || who == .mine) && s.triggerOk who q
     else who == .mine && s.isOpen && s.isMain) && !s.stLock who
  | .trap _ tr .. => !fromHand && s.triggerOk who tr && !s.trapLock who && !s.stLock who

/-- 动作里的对象在范围里 -/
def State.targetInRange (s : State) : Option Target → Bool
  | none => true
  | some (.monster side i) => decide (i < (s.player side).monsters.length)
  | some (.grave side i z) =>
    match (s.player side).grave[i]? with
    | some c => c.graveZones.contains z
    | none => false
  | some (.banished side i z) =>
    match (s.player side).banished[i]? with
    | some c => c.graveZones.contains z
    | none => false
  | some (.spellTrap side i) => decide (i < (s.player side).spellTraps.length)
  | some (.take side i z) =>
    match (s.player side).monsters[i]? with
    | some m => m.takeZones.contains z
    | none => false
  | some (.deck _ _) | some (.hand _ _) | some (.gy _ _) | some (.fusion ..) | some (.ritual ..) | some (.refill ..)
  | some (.discard _) | some (.cards _) | some (.alt _) | some (.altAt ..) | some (.many _) | some (.graves ..)
  | some (.swap ..) | some (.mats ..) | some (.duo ..) => false

/-- 发动时对象在范围里吗：以复数的卡为对象（`Target.cards`、`Target.graves`、`Target.swap`、`Target.duo`）的话在
`State.refFor` 里看（`State.spotIds`、`Player.gravesOk`、`State.swapRef`、`State.duoAim`），其他的是 `State.targetInRange` -/
def State.rangeFor (s : State) : Option Target → Bool
  | some (.cards _) | some (.graves ..) | some (.swap ..) | some (.duo ..) => true
  | t => s.targetInRange t

/-- 来源是 `x` 的「攻击力（等级）变成……」（`Effect.setStat`）以怪兽 `m` 为对象（`none`：没有对象）时，和发动的怪兽自己
（`Source.id`）有关的条件：「以另外 1 只……为对象」（`MonsterFilter.others`）的不能选自己；等级变成对象现在的等级的
（`LvVal.same`），`SetStat.lvMoves` 的话对象的等级要和自己现在的不一样（幻木龙）；变化的是自己（`SetWho.me`），
`SetStat.lvMoves` 的话自己的等级要会变（左起子） -/
def State.selfAim (s : State) (x : Source) (e : Effect) (m : Option Monster) : Bool :=
  match e with
  | .setStat z =>
    let own := (x.id.bind s.findMon).map Prod.snd
    match z.who, m with
    | .one f, some m => !(f.others && x.id == some m.id) &&
        !(z.lvMoves && z.lv == some .same && own.any fun y => y.level == m.level)
    | .me, none => !z.lvMoves || own.all fun y => z.lv.all (·.moves y.level)
    | _, _ => true
  | .toFaceDown h => !(h.f.others && m.any fun m => x.id == some m.id)
  -- 「另外 1 只」改变表示形式（恶作剧风之幼龙妖精）
  | .repos _ _ p => !(p.others && m.any fun m => x.id == some m.id)
  -- 「除这张卡以外的……1 只」（食魂窃蛋龙）
  | .destroyMonster f _ => !(f.others && m.any fun m => x.id == some m.id)
  -- 死体守卫者：攻击的怪兽能攻击它，它不是现在的攻击对象
  | .redirect .me => s.battle.all fun b =>
      b.target != x.id && (s.me.monster? b.attacker).any fun a => x.id.isSome && s.canTurn a x.id
  -- 素材要包括这张卡：现在有可以选的融合怪兽和素材
  | .fusion f m => !m.me || s.canChoose x.who (.fusion f { m with self := x.id })
  | .ritual f e m => !m.melt.me || s.canChoose x.who (.ritual f e { m with melt := { m.melt with self := x.id } })
  -- 这张卡作为素材的升阶：现在有可以选的超量怪兽
  | .fromExtra f k => k.rank.all (·.aim.isSome) || s.canChoose x.who (.fromExtra f { k with self := x.id })
  -- 这张卡得到的超量素材（电子龙·无限）、「这张卡以外的……超量怪兽」得到的（时间潜行者·恒动上链员）：不能选自己
  | .more (.stack k) => !((k.on == .me || k.f.others) && m.any fun m => x.id == some m.id)
  -- 「除这张卡以外的……1 只」（极星灵 光精灵）
  | .more (.aim f _) => !(f.others && m.any fun m => x.id == some m.id)
  | _ => true

/-- 来源是 `x` 的效果 `e` 以 `t` 为对象时，成为对象的怪兽都能成为它的对象吗（`State.unaimable`；ygopro 只在选对象时看
`EFFECT_CANNOT_BE_EFFECT_TARGET`，结算时不看），和发动的怪兽自己有关的条件也满足吗（`State.selfAim`）。对象不写在动作里的效果（`Effect.aimsEvent`）看攻击的怪兽、
召唤的怪兽：炸裂装甲、落穴。双方场上的魔法·陷阱卡、墓地的卡没有这样的保护 -/
def State.aimOk (s : State) (x : Source) (e : Effect) (t : Option Target) : Bool :=
  let ok := fun (side : Side) (m : Option Monster) => m.all fun m => !s.unaimable x side m
  match t with
  | some (.monster side i) =>
    ok side (s.player side).monsters[i]? && (s.player side).monsters[i]?.all fun m => s.selfAim x e (some m)
  | some (.take side i _) => ok side (s.player side).monsters[i]?
  | some (.cards xs) => xs.all fun y => !y.monster || ok y.side (s.player y.side).monsters[y.idx]?
  | some (.swap i _ j _) => ok .mine s.me.monsters[i]? && ok .opp s.opp.monsters[j]?
  | some (.duo a b) => (a.on ++ b.on).all fun y => !y.monster || ok y.side (s.player y.side).monsters[y.idx]?
  | none =>
    s.selfAim x e none && (!e.aimsEvent || match e with
      | .destroySummoned .. => ((s.summonedNow true).getD []).all fun m => ok .mine (some m)
      | .smite z => s.battle.all fun b => ok x.who.other ((s.player x.who.other).monster? b.attacker) &&
          (!z.both || ok x.who (b.target.bind (s.player x.who).monster?))
      | _ => s.battle.all fun b => ok x.who.other ((s.player x.who.other).monster? b.attacker))
  | _ => true

/-- `who` 发动的效果以位置 `x` 的卡为对象，这张卡满足条件 `f` 吗：满足的话返回它的编号 -/
def State.spotId (s : State) (who : Side) (f : FieldFilter) (x : Spot) : Option Nat :=
  if x.monster then
    match (s.player x.side).monsters[x.idx]? with
    | some m =>
      if f.monsters && f.ok who x.side m.faceUp && (f.fits m.seen && f.came.ok m.sp) then some m.id else none
    | none => none
  else
    match (s.player x.side).spellTraps[x.idx]? with
    | some c =>
      if f.spellTraps && f.ok who x.side c.faceUp && !(f.noField && c.card.kind.isField) &&
          (f.peek && !c.faceUp || f.fits c.card) then
        some c.id
      else none
    | none => none

/-- 以复数的卡为对象（`Effect.destroyCards`）：第 `k` 个位置的卡要满足第 `k` 个条件，返回它们的编号；
有一张不在范围里、不满足条件，或者位置比条件多的话 `none` -/
def State.spotIds (s : State) (who : Side) : List FieldFilter → List Spot → Option (List Nat)
  | _, [] => some []
  | [], _ :: _ => none
  | f :: fs, x :: xs =>
    match s.spotId who f x, s.spotIds who fs xs with
    | some i, some is => some (i :: is)
    | _, _ => none

/-- 相邻的两个条件相同的话，对象的编号从小到大（只是顺序不同的选法算一种） -/
def ascSame : List FieldFilter → List Nat → Bool
  | f :: g :: fs, a :: b :: is => (f != g || decide (a < b)) && ascSame (g :: fs) (b :: is)
  | _, _ => true

/-- 墓地的卡 `c` 满足 `g` 的一个条件（`Graves.fs`） -/
def Graves.fits (g : Graves) (c : Card) : Bool := g.fs.any (·.1.matches c.lying)

/-- 这一方墓地的第 `is` 这几张卡都在范围里、编号从小到大、都满足 `g` 的条件（`Effect.graves`） -/
def Player.gravesOk (p : Player) (g : Graves) (is : List Nat) : Bool :=
  strictlyIncreasing is && is.all fun i => p.grave[i]?.any g.fits

/-- 合计选 `k` 张的张数对吗：至少 1 张；正好 `Graves.most` 张，或者最多那么多（`Graves.up`） -/
def Graves.sizeOk (g : Graves) (k : Nat) : Bool := decide (0 < k) && if g.up then decide (k ≤ g.most) else k == g.most

/-- 选的卡 `cs` 对吗：每个条件的张数，卡名都不同（`Graves.differ`） -/
def Graves.pickOk (g : Graves) (cs : List Card) : Bool :=
  (g.fs.all fun (f, n) => decide (cs.countP (f.matches ·.lying) ≤ n)) &&
    (!g.differ || (cs.map (·.lying.call)).eraseDups.length == cs.length)

/-- `who` 一方发动时，选回合玩家墓地的 `is`、对手墓地的 `js`，都是能选的一方的墓地吗（`Graves.side`） -/
def Graves.sideOk (g : Graves) (who : Side) (is js : List Nat) : Bool :=
  g.side.all fun w => (if w == who then js else is).isEmpty

/-- 卡上写的等级（没有等级的话是 0） -/
def Card.stars (c : Card) : Nat :=
  match c.kind with
  | .monster spec => if spec.hasLevel then spec.level else 0
  | _ => 0

/-- `who` 能把作为对象的 `cs` 这几张卡一起特殊召唤吗（`Graves.call`；不是特殊召唤的话总是可以）：都能特殊召唤
（`State.canRecall`），怪兽区放得下全部，等级（`GroupCall.levels`）各不相同 -/
def State.groupOk (s : State) (who : Side) (g : Graves) (cs : List Card) : Bool :=
  g.call.all fun r => cs.all (s.canRecall who) &&
    decide (mainCount (s.player who).monsters + cs.length ≤ maxMonsters) &&
    (!r.levels || (cs.map (·.lying.stars)).eraseDups.length == cs.length)

/-- `who` 一方能选的墓地的卡（`Graves.side`） -/
def State.gravePool (s : State) (who : Side) (g : Graves) : List Card :=
  (if g.side == some .opp then [] else (s.player who).grave) ++
    (if g.side == some .mine then [] else (s.player who.other).grave)

/-- 卡 `cs` 里够 `g` 选吗：每个条件都有那么多张；「最多」的话至少有 1 张能选 -/
def Graves.enough (g : Graves) (cs : List Card) : Bool :=
  if g.up then cs.any g.fits else g.fs.all fun (f, n) => decide (n ≤ cs.countP (f.matches ·.lying))

/-- 这一方墓地的第 `is` 这几张卡：位置和卡本身（`Ref.graves`） -/
def Player.graveRefs (p : Player) (is : List Nat) : List (Nat × Card) :=
  is.filterMap fun i => p.grave[i]?.map fun c => (i, c)

/-- 在墓地诱发的效果处理「这张卡」（`Graves.own`）的话记着的：`who` 墓地里最后 1 张卡名是 `n` 的卡 -/
def State.ownGrave (s : State) (who : Side) (n : String) : Option Ref :=
  let g := (s.player who).grave
  ((List.range g.length).reverse.find? fun i => (g[i]?).any (·.name == n)).bind fun i => (g[i]?).map fun c =>
    match who with
    | .mine => .graves [(i, c)] []
    | .opp => .graves [] [(i, c)]

/-- 不取对象的效果处理的那张卡（`Graves.own`，`Graves.foe` 的话在对方的墓地里找）：要满足 `g` 的条件（真红眼不死龙：
不死族怪兽），「特殊召唤」的话现在要能特殊召唤（`State.groupOk`：怪兽区有空位）；不行的话不能发动 -/
def State.ownRef (s : State) (who : Side) (g : Graves) : Option Ref :=
  (g.own.bind (s.ownGrave (if g.foe then who.other else who))).filter fun r => match r with
    | .graves xs ys => (xs ++ ys).all (fun x => g.fits x.2) && s.groupOk who g ((xs ++ ys).map (·.2))
    | _ => true

/-- 攻击的怪兽（一般是 `who` 的对手的；`who` 自己的也可以：No.39 希望皇 霍普·源望，别的卡的发动条件都写着对方的怪兽攻击） -/
def State.attackerRef (s : State) (who : Side) : Option (Option Ref) :=
  match s.battle with
  | some b =>
    if ((s.player who.other).monster? b.attacker).isSome || ((s.player who).monster? b.attacker).isSome then
      some (some (.monster b.attacker)) else none
  | none => none

/-- 攻击力 `a` 会因为「攻击力变成……」变吗（`SetStat.nonzero`，只在发动时看）：变成 `n` 的话现在不是 `n`
（零鸟姬 冰鸟女妖：不是 0；电控魔术师：不是 2000），变成一半的话大于 0 -/
def SetVal.moves : SetVal → Nat → Bool
  | .const n, a => a != n
  | _, a => decide (0 < a)

/-- 「攻击力变成……」（`Effect.setStat`）能选（`t`）`side` 一方的怪兽 `m` 吗：满足 `f`，要守备力的话不是连接怪兽，
`nonzero` 的话攻击力（只变守备力的话是守备力）会变（`SetVal.moves`；ygopro：`aux.nzatk`、`aux.nzdef`；`SetVal.allies` 的话
守备力现在不是那个合计；`orMute` 的话效果能无效的也可以），`MonsterFilter.gap` 的话现在的攻击力和原本攻击力的关系对，`below` 的话攻击力
低于那个数值，`fresh` 的话这回合还没有受到过这个效果；`lvMoves` 的话等级会变 -/
def State.setHits (s : State) (who side : Side) (z : SetStat) (f : MonsterFilter) (m : Monster) : Bool :=
  f.matches who side m && !(z.needsDef && m.spec.isLink) &&
    (!z.nonzero || (z.orMute && m.live) || (if z.val == .allies then s.wall side != s.defOf side m
      else z.val.moves (if !z.atk && z.dfn then s.defOf side m else s.atkOf side m))) &&
    s.gapOk f.gap side m && z.below.all (fun n => decide (s.atkOf side m < n)) &&
    !(z.fresh && z.ward.any m.wards.contains) && (!z.lvMoves || z.lv.all (·.moves m.level))

/-- 伤害步骤里对战斗的怪兽的效果（`SetWho.fight k`）能发动吗：有那只怪兽，`z.nonzero` 的话它的攻击力（`z.atk`）或者守备力（`z.dfn`；
连接怪兽没有）会变（`SetVal.moves`；丝可尔：ygopro 的 `GetAttack()>0 or GetDefense()>0`）；有 `k.f` 的话那只怪兽要满足它，
还要在和对方的怪兽战斗（决斗融合） -/
def State.fightRef (s : State) (who : Side) (z : SetStat) (k : Fight) : Bool :=
  let side := if k.foe then who.other else who
  ((s.brawler side).any fun m => !z.nonzero || (z.atk && z.val.moves (s.atkOf side m)) ||
    (z.dfn && !m.spec.isLink && z.val.moves (s.defOf side m))) &&
    (k.f == {} || ((s.fighter side).any (k.f.matches who side) && (s.foe side).isSome))

/-- `Effect.setStat z` 不取对象时能发动吗，能的话这一环记着什么：全部的要范围里有这样的怪兽（`need` 为真的话）；
反射镜甲记着攻击怪兽和被攻击的自己的表侧表示怪兽，黏着的落穴记着刚召唤的表侧表示怪兽 -/
def State.setRef (s : State) (who : Side) (z : SetStat) : Option (Option Ref) :=
  match z.who with
  | .all mine opp f need =>
    if !need || (mine && (s.player who).monsters.any (s.setHits who who z f)) ||
        (opp && (s.player who.other).monsters.any (s.setHits who who.other z f)) then some none
    else none
  | .me => some none
  | .fight k => if s.fightRef who z k then some none else none
  | .fresh =>
    match ((s.summonedNow true).getD []).filter (·.faceUp) with
    | [] => none
    | ms => some (some (.cards (ms.map (·.id))))
  | .attacked =>
    match s.battle with
    | some b =>
      match b.target with
      | some t =>
        if ((s.player who).monster? t).any (·.faceUp) && ((s.player who.other).monster? b.attacker).isSome then
          some (some (.cards [b.attacker, t]))
        else none
      | none => none
    | none => none
  | .one _ => none

/-- `who` 发动「交换控制权」（`Effect.swap f g`）时，以回合玩家的第 `i` 只怪兽（放到对手的 `z`）和对手的第 `j` 只怪兽
（放到回合玩家的 `w`）为对象合法吗：自己的那只满足 `f`，对方的那只满足 `g`，控制权都能变更，各自离开之后对方放得下 -/
def State.swapRef (s : State) (who : Side) (f g : MonsterFilter) (i : Nat) (z : Zone) (j : Nat) (w : Zone) :
    Option Ref :=
  match s.me.monsters[i]?, s.opp.monsters[j]? with
  | some m, some n =>
    if !m.steady && !n.steady && m.takeZones.contains z && n.takeZones.contains w && s.swapRoom .opp m n z &&
        s.swapRoom .mine n m w &&
        (if who == .mine then f else g).matches who .mine m && (if who == .mine then g else f).matches who .opp n then
      some (.swap m.id z n.id w)
    else none
  | _, _ => none

/-- `who` 能以 `t` 为对象发动 `Effect.toFaceDown h` 吗，记着什么：只有 `HideWho.one` 有对象；别的范围里要有能变成里侧表示的
怪兽（「这张卡以外的」在 `State.selfOk` 里看），刚召唤的那些怪兽、战斗的对方怪兽记着编号 -/
def State.hideRef (s : State) (who : Side) (h : Hide) (t : Option Target) : Option (Option Ref) :=
  let ok := fun (side : Side) (m : Monster) => m.canHide && h.f.matches who side m
  match h.who, t with
  | .one, some (.monster side i) =>
    ((s.player side).monsters[i]?.filter (ok side)).map fun m => some (.monster m.id)
  | .all mine opp, none =>
    if (mine && (s.player who).monsters.any (ok who)) || (opp && (s.player who.other).monsters.any (ok who.other)) then
      some none
    else none
  | .fresh, none =>
    let ms : List Monster := match h.ids with
      | some l => (s.player who.other).monsters.filter fun m => l.contains m.id
      | none => (s.summonedNow true).getD []
    match ms.filter (ok who.other) with
    | [] => none
    | ms => some (some (.cards (ms.map (·.id))))
  | .foe, none => ((s.foe who <|> s.slayer who).filter (ok who.other)).map fun m => some (.monster m.id)
  | .attacker, none =>
    ((s.battle.bind fun b => s.me.monster? b.attacker).filter (ok .mine)).map fun m => some (.monster m.id)
  | _, _ => none

/-- `who` 能以 `t` 为对象发动 `Effect.fromExtra f k` 吗，记着什么：现在要有可以选的怪兽。升阶（`Call.rank`）以自己场上的
怪兽为对象的（`RankUp.aim`），可以选的怪兽看那只怪兽；这张卡自己作为素材的在 `State.selfAim` 里看（这里还不知道是哪一只） -/
def State.callRef (s : State) (who : Side) (f : CardFilter) (k : Call) (t : Option Target) : Option (Option Ref) :=
  match k.rank.map (·.aim), t with
  | none, none => if s.canChoose who (.fromExtra f k) then some none else none
  | some none, none => some none
  | some (some g), some (.monster side i) =>
    ((s.player side).monsters[i]?.filter fun m => side == who && g.matches who side m &&
        (k.rank.all (!·.top) || (s.player who).monsters.all fun x => !x.faceUp || decide (x.spec.rank ≤ m.spec.rank)) &&
        s.canChoose who (.fromExtra f { k with self := some m.id })).map fun m => some (.monster m.id)
  | _, _ => none

/-- `who` 的把卡变成超量素材的效果（`Stack`）发动时以 `t` 为对象行吗：
* 接受素材的怪兽是对象的话（`Whose.aim`）是 1 只满足 `f` 的怪兽，而且现在有可以选的素材（手卡、卡组、对方墓地的卡……）；
* 场上的怪兽成为素材的话（`Under.field`）它也是对象：衍生物、不能变更控制权的对方怪兽不可以（ygopro 的 `IsCanOverlay`）；
  超量输入以自己的超量怪兽、对方的攻击力不高于它的怪兽各 1 只为对象（`Target.cards`，按这个顺序）；
* 不取对象的话（`Whose.free`）要有可以选的 -/
def State.stackAim (s : State) (who : Side) (k : Stack) (t : Option Target) : Option (Option Ref) :=
  let sinks := fun (g : MonsterFilter) (side : Side) (m : Monster) =>
    m.faceUp && g.matches who side m && !m.token && (side == who || !m.steady)
  match k.on, k.what, t with
  | .aim, .field g, some (.cards [x, y]) =>
    match (s.player x.side).monsters[x.idx]?, (s.player y.side).monsters[y.idx]? with
    | some m, some d =>
      if (x.monster && y.monster) && (m.faceUp && k.f.matches who x.side m) && (y.side != x.side && sinks g y.side d) &&
          decide (s.atkOf y.side d ≤ s.atkOf x.side m) then some (some (.cards [m.id, d.id])) else none
    | _, _ => none
  | .aim, .field _, _ => none
  | .aim, w, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m =>
      if (m.faceUp && k.f.matches who side m) &&
          (w == .me || w == .grave || s.canChoose who (.more (.stack { k with to := some m.id }))) then
        some (some (.monster m.id)) else none
    | none => none
  | .me, .field g, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m => if sinks g side m then some (some (.monster m.id)) else none
    | none => none
  | .free, _, none => if s.canChoose who (.more (.stack k)) then some none else none
  | _, _, _ => none

/-- `who` 的取除超量素材的效果（`Strip`）发动时以 `t` 为对象行吗：有 `n` 个素材的满足 `f` 的怪兽；取除自己的素材的必发效果
（扫兴书呆魔术师）总能发动；不取对象的话要有可以取除的 -/
def State.stripAim (s : State) (who : Side) (k : Strip) (t : Option Target) : Option (Option Ref) :=
  match k.on, t with
  | .aim, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m =>
      if (m.faceUp && k.f.matches who side m) && decide (k.n ≤ m.xyzMats.length) then some (some (.monster m.id))
      else none
    | none => none
  | .me, none => some none
  | .free, none => if s.canChoose who (.more (.strip k)) then some none else none
  | _, _ => none

/-- `who` 发动两个对象处理方法不同的效果（`Duo`）时，一半（`Half`）的对象选 `a` 对吗，对的话返回要记住的：场上的卡和
`Effect.destroyCards` 一样（每个条件正好 1 张），墓地的卡和 `Effect.graves` 一样 -/
def State.halfRef (s : State) (who : Side) (h : Half) (a : Aims) : Option Marks :=
  match s.spotIds who h.fs a.on with
  | some ids =>
    if a.on.length == h.fs.length && decide ids.Nodup && ascSame h.fs ids &&
        (match h.g with
        | none => a.mine.isEmpty && a.opp.isEmpty
        | some g => s.me.gravesOk g a.mine && s.opp.gravesOk g a.opp && g.sizeOk (a.mine.length + a.opp.length) &&
            g.sideOk who a.mine a.opp && g.pickOk (pickIdxs a.mine s.me.grave ++ pickIdxs a.opp s.opp.grave)) then
      some { ids, mine := s.me.graveRefs a.mine, opp := s.opp.graveRefs a.opp, zone := a.zone }
    else none
  | none => none

/-- 场上没有编号是 `id` 的怪兽的样子（只用来看空位） -/
def State.without (s : State) (id : Nat) : State :=
  let go := fun (p : Player) => { p with monsters := p.monsters.filter (·.id != id) }
  (s.modifyPlayer .mine go).modifyPlayer .opp go

/-- 后一半的对象 `b` 发动时另外要满足的（`Seat`），前一半的对象 `a` 已经离开场上的话算：墓地的那只怪兽能特殊召唤、放得下；
自己的那只怪兽的控制权能变更，对方放得下 -/
def State.seatOk (s : State) (who : Side) (d : Duo) (a b : Marks) : Bool :=
  let t := a.ids.foldl State.without s
  match d.seat with
  | .free => b.zone == .main
  | .call =>
    match b.mine ++ b.opp with
    | [(_, c)] => c.canRevive && t.maySpecial who c .effect &&
        placeOk who (t.player who).monsters (t.player who.other).monsters c.isLink false b.zone
    | _ => false
  | .give =>
    match b.ids with
    | [id] => ((s.player who).monster? id).any fun m =>
        !m.steady && m.takeZones.contains b.zone && t.roomFor who.other m b.zone
    | _ => false

/-- **以两个对象发动**（`Duo`）：两半的对象都对（`State.halfRef`），场上的卡各不相同；攻击力正好下降 `n` 的话那只怪兽
现在的攻击力在 `n` 以上，写了 `kinds` 的话是其中一种（星彩之龙辉巧：「龙辉巧」怪兽或者仪式怪兽）；变成里侧守备表示的话都要能变；后一半的还要满足 `State.seatOk` -/
def State.duoAim (s : State) (who : Side) (d : Duo) (a b : Aims) : Option Ref :=
  match s.halfRef who d.fst a, s.halfRef who d.snd b with
  | some x, some y =>
    if decide (x.ids ++ y.ids).Nodup && x.zone == .main &&
        ((match d.how with
          | .lose n ks => x.ids.all fun id => s.sturdy who n id && (ks.isEmpty ||
              ((s.player who).monster? id).any fun m => ks.any fun f => f.matches who who m)
          | .hide => x.ids.all fun id => (s.findMon id).any (·.2.canHide)
          | _ => true) && s.seatOk who d x y) then some (.duo x y)
    else none
  | _, _ => none

/-- 结算时再选卡的效果（`Effect.more`）发动时以 `t` 为对象行吗 -/
def State.moreAim (s : State) (who : Side) (m : More) (t : Option Target) : Option (Option Ref) :=
  match m with
  | .stack k => s.stackAim who k t
  | .strip k => s.stripAim who k t
  | .aim f cap =>
    match t with
    | some (.monster side i) =>
      match (s.player side).monsters[i]? with
      | some m =>
        if m.faceUp && f.matches who side m && cap.all (decide <| s.atkOf side m ≤ ·) && s.gapOk f.gap side m then
          some (some (.monster m.id)) else none
      | none => none
    | _ => none
  | .raze f n d =>
    if t.isNone && [Side.mine, .opp].any fun w => (s.player w).monsters.any (s.razeHits who f n d w) then some none
    else none
  | .duo d =>
    match t with
    | some (.duo a b) => (s.duoAim who d a b).map some
    | _ => none
  | m => if t.isNone && s.canChoose who (.more m) then some none else none

/-- 不取对象、什么时候都能发动的效果（`State.refFor`）。`cede`（必发的反转效果）没有可以选的怪兽也发动，结算时什么也不做 -/
def Effect.free : Effect → Bool
  | .gainLP _ | .damage .. | .turnSet _ | .selfPos .. | .strikes _ | .grow _ | .relief _ | .lost .. | .noAttacks _
  | .gag .. | .waboku | .nothing | .foeDiscard | .giveSelf | .cede .. | .direct => true
  | _ => false

/-- `who` 发动效果 `e`、以 `t` 为对象合法吗（包括「卡组不够抽」「没有可以破坏的卡」
「卡组里没有可以检索的卡」这类发动条件）。合法的话返回要记住的对象。
检索、从卡组（手卡、墓地）特殊召唤的效果发动时不选卡，结算时才选（见 `State.resolveFrom`）。 -/
def State.refFor (s : State) (who : Side) : Effect → Option Target → Option (Option Ref)
  | .draw n, none => if n ≤ (s.player who).deck.length then some none else none
  | .lp k, none =>
    if k.ok (s.player who).lp (s.player who.other).lp (s.player who).deck.length then some none else none
  | .halfHurt f _ heal, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m => if m.faceUp && f.matches who side m &&
          decide (0 < if heal then s.atkOf side m else s.origAtkOf side m) then
        some (some (.monster m.id)) else none
    | none => none
  | .raise r, none => if s.raiseOk who r then some none else none
  | .setStat z, none => s.setRef who z
  | .setStat z, some (.monster side i) =>
    match z.who, (s.player side).monsters[i]? with
    | .one f, some m => if m.faceUp && s.setHits who side z f m then some (some (.monster m.id)) else none
    | _, _ => none
  | .tally _ t _, none => if !t.need || 0 < s.tally who t then some none else none
  | .destroyMonsters mine opp f _ _, none =>
    if (mine && (s.player who).monsters.any (f.matches who who)) ||
        (opp && (s.player who.other).monsters.any (f.matches who who.other))
    then some none else none
  | .pump p, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m =>
      if m.faceUp && p.f.matches who side m && decide (p.f.minAtk ≤ s.atkOf side m) &&
          (!p.attacking || s.battle.any (·.attacker == m.id)) &&
          (!p.attacked || (side == who && s.battle.any fun b =>
            b.target == some m.id && ((s.player who.other).monster? b.attacker).isSome)) &&
          (!p.twice || p.anyTime || (s.canEnterBP && decide (s.maxAttacks m < 2))) && (!p.wave || s.canEnterBP) then
        some (some (.monster m.id))
      else none
    | none => none
  | .toFaceDown h, t => s.hideRef who h t
  | .toAttack, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m => if side == who.other && m.pos != .attack then some (some (.monster m.id)) else none
    | none => none
  | .rouse, none =>
    -- 不取对象，但是发动时就定下来是哪几只（力量解放的 `Duel.SetTargetCard(g)`）
    match ((s.player who).monsters.filter fun m => m.asleep && m.faceUp).map (·.id) with
    | [] => none
    | ids => some (some (.cards ids))
  | .positions mine opp p, none =>
    let ok := fun (w : Side) (m : Monster) => (p.moves m && s.posHits p m) || p.also.any (·.matches who w m)
    if (mine && (s.player who).monsters.any (ok who)) || (opp && (s.player who.other).monsters.any (ok who.other)) then
      some none
    else none
  | .repos mine opp p, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m =>
      if (if side == who then mine else opp) && p.moves m && (!p.struck || s.battle.any (·.target == some m.id)) then
        some (some (.monster m.id))
      else none
    | none => none
  | .reborn own f dfn _ .grave _ _ _ _ foe, some (.grave side i z)
  | .reborn own f dfn _ .both _ _ _ _ foe, some (.grave side i z) =>
    match (s.player side).grave[i]? with
    | some c =>
      -- 连接怪兽不能守备表示特殊召唤
      if (!own || side == who) && (!foe || side != who) && f.matches c.lying && c.canRevive && (!dfn || !c.isLink) &&
          placeOk who (s.player who).monsters (s.player who.other).monsters c.isLink false z &&
          s.maySpecial who c .effect then
        some (some (.grave side i c z))
      else none
    | none => none
  | .reborn own f dfn _ .banished .., some (.banished side i z)
  | .reborn own f dfn _ .both .., some (.banished side i z) =>
    match (s.player side).banished[i]? with
    | some c =>
      if (!own || side == who) && f.matches c && c.canSpecial && (!dfn || !c.isLink) &&
          placeOk who (s.player who).monsters (s.player who.other).monsters c.isLink false z &&
          s.maySpecial who c .effect then
        some (some (.banished side i c z))
      else none
    | none => none
  | .destroySpellTraps mine opp, none =>
    if (mine && !(s.player who).spellTraps.isEmpty) || (opp && !(s.player who.other).spellTraps.isEmpty)
    then some none else none
  | .sweep w, none => if w.inRange s who fun _ => true then some none else none
  | .bounceSets mine opp, none =>
    if (mine && (s.player who).spellTraps.any (!·.faceUp)) || (opp && (s.player who.other).spellTraps.any (!·.faceUp))
    then some none else none
  | .removeSpellTrap _, some (.spellTrap side i) =>
    match (s.player side).spellTraps[i]? with
    | some c => some (some (.spellTrap c.id))
    | none => none
  -- 对方场上没有攻击表示（守备表示）的怪兽的话不能发动（脚本的 `target` 在 `chk==0` 时要求有一只）：
  -- 攻击的怪兽作为代价被解放了的时候
  -- 闪光防护罩 -光明之力-：发动条件是这样的怪兽有 `min` 只以上（只有发动时看）
  | .massRemoval attackPos _ min _, none =>
    if decide (max min 1 ≤ (s.player who.other).monsters.countP (fun m => (m.pos == .attack) == attackPos)) then
      some none
    else none
  -- 分断之壁：对方场上要有表侧攻击表示的怪兽（ygopro 的 `target` 在 `chk==0` 时）
  | .weaken _ atkPos _, none =>
    if (s.player who.other).monsters.any (fun m => m.faceUp && (!atkPos || m.pos == .attack)) then some none
    else none
  | .removeAttacker .., none => s.attackerRef who
  | .negateAttack .., none => s.attackerRef who
  -- 改变攻击对象：对方的怪兽攻击的时候。变成直接攻击的话要是对怪兽的攻击（二重巴塞舞姿：攻击对象是表侧攻击表示），
  -- 攻击的怪兽没有「不能直接攻击」（星光体障壁的 `atktg`）；由自己选的话要有可以选的（地缚灵的引诱的 `chk==0`）
  | .redirect r, none =>
    if who == .opp then
      match r, s.battle with
      | .direct burn, some b =>
        if (b.target.bind s.opp.monster?).any (fun d => !burn || d.pos == .attack) &&
            (s.me.monster? b.attacker).all (s.canTurn · none) then some none else none
      | .me, some _ => some none
      | .free, some _ => if s.canChoose who (.redirect .free) then some none else none
      | _, none => none
    else none
  | .smite z, none =>
    match s.battle with
    | some b =>
      match (s.player who.other).monster? b.attacker, b.target.bind (s.player who).monster? with
      | some a, d =>
        if z.fresh && !a.summoned then none
        else if z.both then d.map fun d => some (.cards [a.id, d.id])
        else some (some (.monster a.id))
      | none, _ => none
    | none => none
  -- 奈落的落穴：`Duel.SetTargetCard(eg)`，召唤的怪兽全部作为对象
  | .destroySummoned k _ _, none =>
    match s.summonedNow true with
    | some ms => if s.summonedAtk ms k then some (some (.cards (ms.map (·.id)))) else none
    | none => none
  | .noBattleDamage, none => if s.takesBattleDamage who then some none else none
  | .shieldDraw n, none =>
    if s.takesBattleDamage who && decide (n ≤ (s.player who).deck.length) then some none else none
  | .negateActivation z, none =>
    match s.chain with
    | l :: _ =>
      -- 魔宫的贿赂、无偿交换：发动的一方要能抽 1 张
      if !z.bribe || !(s.player l.who).deck.isEmpty then some (some (.link (s.chain.length - 1) l.who l.mon))
      else none
    | [] => none
  | .attach f g, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m =>
      -- 强夺（`g`）：对方的怪兽，控制权能变更，自己的怪兽区放得下（ygopro 的 `IsControlerCanBeChanged`）
      if f.matches who side m && (!g || (side == who.other && !m.steady && m.takeZones.any (s.roomFor who m))) then
        some (some (.monster m.id))
      else none
    | none => none
  | .destroyMonster f _, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m => if f.matches who side m && s.gapOk f.gap side m then some (some (.monster m.id)) else none
    | none => none
  | .sendMonster h, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m =>
      if h.f.matches who side m && (h.maxAtk.all (fun n => decide (s.atkOf side m ≤ n)) &&
          h.than.all fun z => s.thanOk z side m z.own) then some (some (.monster m.id))
      else none
    | none => none
  -- 地磅计量：对方场上的怪兽比自己的多 `gap` 只以上；电子化天使-荼吉尼-：对方场上有怪兽
  | .foeKeep gap drop, none =>
    if (if drop then 1 else (s.player who).monsters.length + gap) ≤ (s.player who.other).monsters.length then some none
    else none
  | .destroyCard f _ n _, some (.monster side i) =>
    -- 破坏了的话抽 `n` 张：卡组要有 `n` 张（ygopro 的 `IsPlayerCanDraw(tp,n)`）
    match (s.player side).monsters[i]? with
    | some m =>
      if f.monsters && f.ok who side m.faceUp && decide (n ≤ (s.player who).deck.length) then
        some (some (.monster m.id))
      else none
    | none => none
  | .destroyCard f _ n _, some (.spellTrap side i) =>
    match (s.player side).spellTraps[i]? with
    | some c =>
      if f.spellTraps && f.ok who side c.faceUp && decide (n ≤ (s.player who).deck.length) then
        some (some (.spellTrap c.id))
      else none
    | none => none
  | .jam fs _, some (.cards xs) =>
    -- 正好 `fs.length` 张，各不相同
    match s.spotIds who fs xs with
    | some ids =>
      if xs.length == fs.length && decide ids.Nodup && ascSame fs ids then some (some (.cards ids)) else none
    | none => none
  | .destroyCards fs up, some (.cards xs) | .bounceCards fs up _, some (.cards xs) =>
    -- 至少 1 张，各不相同；不是「最多」的话正好 `fs.length` 张
    match s.spotIds who fs xs with
    | some ids =>
      if decide (0 < xs.length) && (up || xs.length == fs.length) && decide ids.Nodup && ascSame fs ids then
        some (some (.cards ids))
      else none
    | none => none
  | .bounce f _, none => if f.me then some none else none
  | .bounce f _, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m => if f.monsters && f.ok who side m.faceUp && f.fits m.seen then some (some (.monster m.id)) else none
    | none => none
  | .bounce f _, some (.spellTrap side i) =>
    match (s.player side).spellTraps[i]? with
    | some c =>
      if f.spellTraps && f.ok who side c.faceUp && f.fits c.card then some (some (.spellTrap c.id)) else none
    | none => none
  | .summonCard src f pos, none => if s.canChoose who (.summonCard src f pos) then some none else none
  | .search f lock g, none => if s.canChoose who (.search f lock g) then some none else none
  | .dump f, none => if s.canChoose who (.dump f) then some none else none
  | .more m, t => s.moreAim who m t
  -- 武器库盗贼：对方卡组有卡就能发动（ygopro：`GetFieldGroupCount(tp,0,LOCATION_DECK)>0`）；黑蝎盗掘团、电气金鱼（必发）
  -- 总能发动
  | .foeDump _ need, none => if !need || !(s.player who.other).deck.isEmpty then some none else none
  | .foeReset n, none =>
    if !(s.player who.other).hand.isEmpty && decide (n ≤ (s.player who.other).deck.length) then some none else none
  -- 这张卡已经离开手卡（`Effect.costFirst`）
  | .deal d, none =>
    if [Side.mine, .opp].all fun w => decide (d.first + d.last ≤ (s.player w).deck.length) &&
        (d.first != 0 || decide (d.lose ≤ (s.player w).hand.length)) then some none else none
  | .mill mine opp need, none =>
    if !need || (decide (mine ≤ (s.player who).deck.length) && decide (opp ≤ (s.player who.other).deck.length)) then
      some none
    else none
  -- 任意数量特殊召唤：至少能特殊召唤 1 只（ygopro 的 `chk==0`）；「可以」特殊召唤的（必发效果）总能发动
  | .swarm w, none => if w.opt || s.swarmAny who w then some none else none
  | .zeroAttacker, none => s.attackerRef who
  | .destroyFoe _ _, none | .foeDo _, none =>
    match s.foe who <|> s.slayer who with
    | some d => some (some (.monster d.id))
    | none => none
  | .banishFoe self, none =>
    -- 不取对象：记住对方的怪兽（和这张卡）
    match s.foe who with
    | some d => some (some (.cards (d.id :: if self then ((s.fighter who).map (·.id)).toList else [])))
    | none => none
  | .destroyTop t, none =>
    -- 候选至少有 1 只（ygopro：`IsExistingMatchingCard`）
    if [Side.mine, .opp].any fun w => (s.player w).monsters.any (t.ok who w) then some none else none
  -- 素材要包括这张卡的条件（`Melt.me`）在 `State.selfAim` 里看：这里还不知道是哪一只
  | .fusion f m, none => if s.canChoose who (.fusion f { m with me := false }) then some none else none
  | .fromExtra f k, t => s.callRef who f k t
  | .ritual f e m, none =>
    if s.canChoose who (.ritual f e { m with melt := { m.melt with me := false } }) then some none else none
  | .recover f .grave, some (.grave side i z) | .recover f .both, some (.grave side i z) =>
    match (s.player side).grave[i]? with
    | some c =>
      -- 加入手卡不用选格子：只用这张卡的第一个格子
      if side == who && f.takes c.lying && c.graveZones.head? == some z then some (some (.grave side i c z)) else none
    | none => none
  | .recover f .banished, some (.banished side i z) | .recover f .both, some (.banished side i z) =>
    match (s.player side).banished[i]? with
    | some c =>
      if side == who && f.takes c && c.graveZones.head? == some z then some (some (.banished side i c z)) else none
    | none => none
  | .refill, none =>
    let p := s.player who
    if 2 ≤ p.deck.length && !p.refilled && 3 ≤ p.refillCount then some none else none
  | .banishGrave f, some (.grave side i z) =>
    match (s.player side).grave[i]? with
    | some c =>
      -- 除外不用选格子：只用这张卡的第一个格子
      if side == who.other && f.matches c.lying && c.graveZones.head? == some z then some (some (.grave side i c z))
      else none
    | none => none
  | .graves g, none => (s.ownRef who g).map some
  | .graves g, some (.graves is js) =>
    if g.own.isNone && s.me.gravesOk g is && s.opp.gravesOk g js && g.sizeOk (is.length + js.length) &&
        g.sideOk who is js &&
        (g.pickOk (pickIdxs is s.me.grave ++ pickIdxs js s.opp.grave) &&
          s.groupOk who g (pickIdxs is s.me.grave ++ pickIdxs js s.opp.grave)) then
      some (some (.graves (s.me.graveRefs is) (s.opp.graveRefs js)))
    else none
  | .control f h, some (.take side i z) =>
    match (s.player side).monsters[i]? with
    | some m =>
      -- 对方（`TakeHow.give`：自己）场上满足条件的怪兽，控制权能变更，得到它的一方放得下（ygopro 的
      -- `IsControlerCanBeChanged`；灵使、外界异物是 `IsAbleToChangeControler`，见 `State.takeRoom`）
      if side == (if h.how == .give then who else who.other) && f.matches who side m && s.takeIf side m h.only &&
          !m.steady && s.takeRoom side.other m h z then
        some (some (.take m.id z))
      else none
    | none => none
  | .controlAll f, none =>
    -- 对方场上有这样的怪兽，自己的怪兽区全部放得下（这样的怪兽是有等级的，不是连接怪兽）
    let n := (s.player who.other).monsters.countP fun m => f.matches who who.other m && !m.steady
    if 0 < n && mainCount (s.player who).monsters + n ≤ maxMonsters then some none else none
  | .swap f g _ _, some (.swap i z j w) => (s.swapRef who f g i z j w).map some
  | .swapSelf, some (.take side i w) =>
    -- 王座侵略者：对方场上能变更控制权的怪兽，它离开之后对方放得下这张卡；自己这边这张卡让出一格，所以只看连接怪兽
    -- 要放的那一格
    match (s.player side).monsters[i]? with
    | some m =>
      if side == who.other && !m.steady && m.takeZones.contains w &&
          decide (mainCount ((s.player side).monsters.filter (·.id != m.id)) < maxMonsters) &&
          (w == .main || !(s.player who).monsters.any (·.zone == w)) then
        some (some (.take m.id w))
      else none
    | none => none
  | .swapAll, none => if s.swapAllOk then some none else none
  -- 双方都有可以拿去交换的怪兽
  | .trade f loose stuck, none => if s.canChoose who (.trade f loose stuck) then some none else none
  -- 「场上有控制者不是持有者的怪兽」
  | .returnAll, none => if (s.me.monsters ++ s.opp.monsters).any (·.foreign) then some none else none
  | .tokens t n opp, none => if s.tokensOk who t n opp then some none else none
  -- 这回合的保护：给自己场上的怪兽的总能发动（海龙神的加护）；给现在有的怪兽的要有这样的怪兽（亚马逊童军）
  | .ward (.field _) _, none => some none
  | .ward (.now f) _, none => if (s.player who).monsters.any (f.matches who who) then some none else none
  | .ward (.one f turn blunt _) _, some (.monster side i) =>
    match (s.player side).monsters[i]? with
    | some m =>
      if f.matches who side m && (!turn || (m.pos == .attack && !m.spec.isLink)) &&
          (!blunt || (s.canEnterBP && !s.piercingOf side m)) then
        some (some (.monster m.id))
      else none
    | none => none
  | .drawDiscard n _, none | .drawBanish n _, none => if n ≤ (s.player who).deck.length then some none else none
  | .draws mine opp _, none =>
    if mine ≤ (s.player who).deck.length && opp ≤ (s.player who.other).deck.length then some none else none
  | .drawTo n need, none =>
    let h := (s.player who).hand.length
    if !need || (h < n && n - h ≤ (s.player who).deck.length) then some none else none
  -- 手札抹杀：这张卡已经离开手卡（`Effect.costFirst`）；双方手卡合计至少 1 张，自己卡组至少有自己手卡的张数
  -- （ygopro：`(h1+h2>0) and (Duel.IsPlayerCanDraw(tp,h1) or h1==0)`）
  | .handReset none, none =>
    let h := (s.player who).hand.length
    if 0 < h + (s.player who.other).hand.length && h ≤ (s.player who).deck.length then some none else none
  -- 变形壶（反转，必发）：总能发动
  | .handReset (some _), none => some none
  | .negateSummon f _, none =>
    match s.window, s.chain with
    -- 召唤之际：那次召唤里有满足条件的怪兽（混沌落穴：光·暗属性）
    | some (.summoning ids _ _ _), [] =>
      if s.me.monsters.any fun m => ids.contains m.id && f.matches who .mine m then some none else none
    -- 另一个时点（神之宣告：魔法·陷阱卡的发动）：和 `negateActivation {}` 一样
    | _, l :: _ => some (some (.link (s.chain.length - 1) l.who l.mon))
    | _, [] => none
  | e, none => if e.free then some none else none
  | _, _ => none

/-- 怪兽 `m` 能作为代价解放（`send` 为真时：送去墓地）吗。解放的话只要没有「不能解放」（`Monster.noRelease`）；
送去墓地的话不看这个，但是衍生物（离场就消失）、灵摆怪兽（离场时加入额外卡组）、「从场上离开的场合除外」的怪兽
（`Monster.outcast`）不去墓地，不可以（ygopro 的 `card::is_capable_cost_to_grave`），要被战斗破坏的怪兽
（`Monster.doomed`）也不可以 -/
def Monster.payable (m : Monster) (send : Bool := false) : Bool :=
  if send then !m.token && m.spec.scale.isNone && !(m.doomed || m.outcast) else !m.noRelease

/-- 怪兽 `m` 能作为代价回到手卡吗（`PickHow.hand`；ygopro 的 `card::is_capable_cost_to_hand`）：衍生物、额外卡组的怪兽、
「从场上离开的场合除外」的怪兽、要被战斗破坏的怪兽不可以 -/
def Monster.homely (m : Monster) : Bool := !m.token && m.spec.extra.isNone && !(m.doomed || m.outcast)

/-- 作为代价（`PickHow`）处理怪兽 `m` 可以吗。回到卡组（`PickHow.deck`；额外卡组的怪兽回到额外卡组）的和回到手卡的差不多，
只是额外卡组的怪兽也可以 -/
def PickHow.fits (h : PickHow) (m : Monster) : Bool :=
  match h with
  | .banish => true
  | .hand => m.homely
  | .deck => !m.token && !(m.doomed || m.outcast)
  | _ => m.payable (h == .send)

/-- 从手卡、场上、卡组里选代价（`Cost.pick`）时能选编号 `j` 的卡吗（`pickMonster` 这些；`p` 是发动的卡已经离开之后的玩家）：
那个区域可以选，那张卡满足条件；场上的卡要表侧表示（`PickCost.down` 的不用），灵摆区的卡不可以，怪兽要能送去墓地、
能解放、能回到手卡（`PickHow.fits`） -/
def PickCost.okAt (k : PickCost) (p : Player) (j : Nat) : Bool :=
  match j % 4 with
  | 0 => k.field && (p.monsters[j / 4]?).any fun m =>
      (m.faceUp || k.down) && k.f.matches m.seen && k.how.fits m
  | 1 => k.field && (p.spellTraps[j / 4]?).any fun c =>
      (c.faceUp || k.down) && !c.card.isMonster && k.f.matches c.card
  | 2 => k.hand && (p.hand[j / 4]?).any k.f.matches
  | _ => if k.grave then (p.grave[j / 4]?).any fun c => k.f.matches c.lying
    else k.deck && (p.deck[j / 4]?).any k.f.matches

/-- 能选的卡（`PickCost.okAt`）都选上了吗（`PickCost.whole` 的话才要）。电子天龙头 -/
def PickCost.wholeOk (k : PickCost) (p : Player) (d : List Nat) : Bool :=
  !k.whole || (List.range (4 * (p.monsters.length + p.spellTraps.length + p.hand.length + p.deck.length +
    p.grave.length))).all fun j => !k.okAt p j || d.contains j

/-- 从手卡、场上、卡组里选的代价选的张数对吗：正好 `n` 张（`PickCost.more` 的话 `n` 张以上，最多 `PickCost.most` 张），
`PickCost.all` 的话自己场上的怪兽都选上了，`PickCost.whole` 的话能选的卡都选上了（`PickCost.wholeOk`） -/
def PickCost.lenOk (k : PickCost) (p : Player) (d : List Nat) : Bool :=
  (if k.more then decide (k.n ≤ d.length) && k.most.all (decide <| d.length ≤ ·) else d.length == k.n) &&
    (!k.all || (picksIn 0 d).length == p.monsters.length) && k.wholeOk p d

/-- 选的代价里手卡的（`h`）、卡组的（`t`；`PickCost.grave` 的话是墓地的）部分：送去墓地、除外，或者只是给对方观看。
场上的见 `State.payPick` -/
def PickCost.payRest (k : PickCost) (h t : List Nat) (p : Player) : Player :=
  match k.how with
  | .reveal | .hand | .deck => p
  | .banish =>
    if k.grave then { p with hand := dropIdxs h p.hand, grave := dropIdxs t p.grave,
                             banished := p.banished ++ (pickIdxs h p.hand ++ pickIdxs t p.grave) }
    else { p with hand := dropIdxs h p.hand, deck := dropIdxs t p.deck,
                  banished := p.banished ++ (pickIdxs h p.hand ++ pickIdxs t p.deck) }
  | _ => { p with hand := dropIdxs h p.hand, deck := dropIdxs t p.deck,
                  grave := p.grave ++ (pickIdxs h p.hand ++ pickIdxs t p.deck) }

/-- 能支付代价吗：`p` 是发动的卡已经离开原来的位置之后的玩家，`d` 是选的丢弃的手卡（编号从小到大）
（代价是丢弃手卡的时候正好选 `n` 张满足条件的，不是的时候不能选；解放怪兽的时候是自己场上的怪兽，
除外墓地的卡的时候是自己墓地的卡）。除外卡组最上面的卡的话，卡组要有 `need` 张；卡组最上面的卡送去墓地的话，卡组要有 `n` 张 -/
def Cost.ok (c : Cost) (p : Player) (d : List Nat) : Bool :=
  match c with
  | .none => d.isEmpty
  | .payLP n => d.isEmpty && decide (n ≤ p.lp)
  | .halfLP => d.isEmpty
  | .discard n f | .banish n f | .bottom n f _ =>
    strictlyIncreasing d && d.length == n && d.all (· < p.hand.length) && (pickIdxs d p.hand).all f.matches
  | .tribute n f a send =>
    -- 继承之力（`a && send`）：原本的攻击力要大于 0（ygopro 的 `c:GetTextAttack()>0`）
    strictlyIncreasing d && d.length == n && d.all (· < p.monsters.length) &&
      (pickIdxs d p.monsters).all fun m =>
        f.matches .mine .mine m && m.payable send && (!(a && send) || decide (0 < m.spec.atk))
  | .sendST n f up more =>
    strictlyIncreasing d && (if more then decide (n ≤ d.length) else d.length == n) &&
      d.all (· < p.spellTraps.length) &&
      (pickIdxs d p.spellTraps).all fun c => f.matches c.card && !c.card.isMonster && (!up || c.faceUp)
  | .banishTop _ need => d.isEmpty && decide (need ≤ p.deck.length)
  | .mill n => d.isEmpty && decide (n ≤ p.deck.length)
  | .banishGY n f need w =>
    strictlyIncreasing d && d.length == n && d.all (· < p.grave.length) &&
      (pickIdxs d p.grave).all (f.matches ·.lying) &&
      (decide (need ≤ p.grave.countP (f.matches ·.lying)) && w.ok ((pickIdxs d p.grave).map Card.lying))
  | .pick k => strictlyIncreasing d && k.lenOk p d && d.all (k.okAt p)
  | .detach n => strictlyIncreasing d && d.length == n && d.all p.hasMat

/-- 支付代价；丢弃的手卡送去墓地，除外的手卡除外，`Cost.bottom` 的手卡放到卡组最下面，卡组最上面的卡、选的墓地的卡除外（`Cost.mill`：卡组最上面的卡送去墓地）
（解放怪兽要处理连着它们的卡和诱发的效果，见 `State.payTributes`） -/
def Cost.pay (c : Cost) (d : List Nat) (p : Player) : Player :=
  match c with
  | .payLP n => p.damage n
  | .halfLP => p.damage (p.lp / 2)
  | .discard _ _ => { p with hand := dropIdxs d p.hand, grave := p.grave ++ pickIdxs d p.hand }
  | .banish _ _ => { p with hand := dropIdxs d p.hand, banished := p.banished ++ pickIdxs d p.hand }
  | .banishTop n _ => { p with deck := p.deck.drop n, banished := p.banished ++ p.deck.take n }
  | .mill n => p.mill n
  | .bottom _ _ top =>
    { p with hand := dropIdxs d p.hand,
             deck := if top then pickIdxs d p.hand ++ p.deck else p.deck ++ pickIdxs d p.hand }
  | .banishGY .. => { p with grave := dropIdxs d p.grave, banished := p.banished ++ pickIdxs d p.grave }
  | .pick k => k.payRest (picksIn 2 d) (picksIn 3 d) p
  | .none | .tribute .. | .sendST .. | .detach _ => p

/-- 支付代价 `c` 时丢弃的手卡（`Cost.discard`，`PickHow.discard`；除外的不算） -/
def Cost.discarded (c : Cost) (d : List Nat) (p : Player) : List Card :=
  match c with
  | .discard _ _ => pickIdxs d p.hand
  | .pick k => if k.how == .discard then pickIdxs (picksIn 2 d) p.hand else []
  | _ => []

/-- 作为代价 `c` 选的卡（`d`；`p` 是支付之前的玩家）：手卡、场上、卡组、墓地的 -/
def Cost.chosen (c : Cost) (d : List Nat) (p : Player) : List Card :=
  match c with
  | .discard .. | .banish .. | .bottom .. => pickIdxs d p.hand
  | .tribute .. => (pickIdxs d p.monsters).map Monster.seen
  | .sendST .. => (pickIdxs d p.spellTraps).map (·.card)
  | .banishGY .. => (pickIdxs d p.grave).map Card.lying
  | .pick k => (pickIdxs (picksIn 0 d) p.monsters).map Monster.seen ++
      (pickIdxs (picksIn 1 d) p.spellTraps).map (·.card) ++ pickIdxs (picksIn 2 d) p.hand ++
      if k.grave then (pickIdxs (picksIn 3 d) p.grave).map Card.lying else pickIdxs (picksIn 3 d) p.deck
  | _ => []

/-- 作为代价 `c` 离场的自己的怪兽是第几只（`d` 是选的编号；回到手卡、卡组的不算：`State.payBackOne` 可能让它留在场上） -/
def Cost.off (c : Cost) (d : List Nat) : List Nat :=
  match c with
  | .tribute .. => d
  | .pick k => if k.how.goes then [] else picksIn 0 d
  | _ => []

/-- `who` 一方发动第 `i` 只怪兽的效果、支付代价之后的局面：这只怪兽变成 `use`（用掉「1 回合 1 次」这些），
然后解放 `ts` 这几只怪兽（送去墓地，连着它们的卡也送去墓地；活死人的呼声、六芒星之咒缚留在场上，`State.release`；
`why` 是 `Gone.sent` 的话不是解放，是送去墓地；是 `Gone.exiled` 的话是除外）。它们诱发的效果、场上的卡看它们的效果（`State.mourn`）在 `pending` 里 -/
def State.payCost (s : State) (who : Side) (i : Nat) (use : Monster → Monster) (ts : List Nat)
    (why : Gone := .released) : State :=
  let s1 := s.modifyPlayer who fun p => { p with monsters := updateAt use p.monsters i }
  let tributes := pickIdxs ts (s1.player who).monsters
  let s2 := s1.modifyPlayer who fun p => { p with monsters := dropIdxs ts p.monsters }
  (((s2.releaseWith (tributes.map Monster.id) true s.auraOff).toGrave who tributes (why == .exiled) false why).detach
    (SetCard.attachedTo (tributes.map Monster.id))).mourn

/-- 作为代价选的卡离场的原因（`Gone`） -/
def PickHow.gone : PickHow → Gone
  | .tribute => .released
  | .banish => .exiled
  | _ => .sent

/-- `who` 场上编号是 `id` 的卡作为代价回到手卡（`to`：或者卡组；`State.bounceSpellTrap`、`State.bounceMonster`）：手卡
（卡组）多了 1 张，所以用掉 1 次 `Player.effectsLeft`，用完了的话留在场上（一回合的长度有限，见 `TurnBound.lean`；真的
对局里用不完） -/
def State.payBackOne (s : State) (who : Side) (id : Nat) (to : Home := .hand) : State :=
  if (s.player who).effectsLeft = 0 then s
  else
    let t := s.modifyPlayer who (·.spend 1)
    match (t.player who).spellTraps.find? (·.id == id), (t.player who).monsters.find? (·.id == id) with
    | some c, _ => t.bounceSpellTrap who c to
    | none, some m => t.bounceMonster who m to
    | none, none => t

/-- **作为代价回到手卡、卡组**（`PickHow.goes`）：`who` 场上编号是 `ids` 的卡一张一张回到手卡（`to`：或者卡组）；和它们连着的
怪兽被破坏的话，场上的卡看它们的效果诱发（`State.mourn`）。回去的怪兽「从场上离开的场合」的效果在 `State.toll` 里看 -/
def State.payBack (s : State) (who : Side) (ids : List Nat) (to : Home := .hand) : State :=
  if ids.isEmpty then s else (ids.foldl (·.payBackOne who · to) s).mourn

/-- 从手卡、场上、卡组里选的代价 `d` 里回到手卡、卡组的卡（`PickHow.goes`）的编号；不是这样的代价的话没有 -/
def PickCost.backIds (k : PickCost) (d : List Nat) (p : Player) : List Nat :=
  if k.how.goes then
    (pickIdxs (picksIn 0 d) p.monsters).map (·.id) ++ (pickIdxs (picksIn 1 d) p.spellTraps).map (·.id)
  else []

/-- 从手卡、场上、卡组里选的代价（`Cost.pick`）里场上的卡离场：回到手卡、卡组的见 `State.payBack`；别的话怪兽和 `Cost.tribute` 一样
（`State.payCost`），魔法·陷阱卡和 `Cost.sendST` 一样 -/
def State.payPick (s : State) (who : Side) (k : PickCost) (d : List Nat) : State :=
  if k.how.goes then s.payBack who (k.backIds d (s.player who)) k.how.home else
  let s1 := if (picksIn 0 d).isEmpty then s else s.payCost who 0 id (picksIn 0 d) k.how.gone
  if (picksIn 1 d).isEmpty then s1
  else (s1.removeSpellTraps who (fun x => (pickIdxs (picksIn 1 d) (s.player who).spellTraps).any (·.id == x.id))
    (k.how == .banish) true).mourn

/-- 作为代价解放第 `d` 只怪兽（`Cost.tribute`）：和起动效果的代价一样（`State.payCost`，没有发动效果的怪兽）：
解放的怪兽送去墓地，连着它们的卡也送去墓地（活死人的呼声、六芒星之咒缚留在场上），它们诱发的效果在 `pending` 里。
把第 `d` 张魔法·陷阱卡送去墓地（`Cost.sendST`）的话，它们离场（不是破坏：`State.removeSpellTraps`；活死人的呼声的怪兽破坏，
「从场上送去墓地时」的效果诱发）。从手卡、场上、卡组里选的代价（`Cost.pick`）见 `State.payPick`，取除超量素材的代价
（`Cost.detach`）见 `State.stripMats` -/
def State.payTributes (s : State) (who : Side) (c : Cost) (d : List Nat) : State :=
  match c with
  | .tribute _ _ _ send => s.payCost who 0 id d (if send then .sent else .released)
  | .sendST .. =>
    (s.removeSpellTraps who (fun x => (pickIdxs d (s.player who).spellTraps).any (·.id == x.id)) false true).mourn
  | .pick k => s.payPick who k d
  | .detach _ => s.stripMats who d
  | _ => s

/-- 按支付的代价定下来的效果的数值（发动时）：火灵术-「红」给与的伤害是解放的怪兽 `ms` 原本的攻击力
（`Cost.tribute` 的 `atkDamage`），继承之力上升的攻击力是送去墓地的怪兽原本的攻击力；
非常食回复的基本分是每张送去墓地的魔法·陷阱卡（`Cost.sendST` 的 `more`，`k` 张）这么多 -/
def Cost.effectOf (c : Cost) (k : Nat) (ms : List Monster) (e : Effect) : Effect :=
  match c, e with
  | .tribute _ _ true _, .damage _ toMe => .damage (ms.map (·.spec.atk)).sum toMe
  | .tribute _ _ true _, .pump p => .pump { p with n := (ms.map (·.spec.atk)).sum }
  | .sendST _ _ _ true, .gainLP n => .gainLP (n * k)
  | _, e => e

/-- 作为代价 `c` 离场、丢弃的怪兽（第一只）：特殊召唤的怪兽以它为基准（`Card.tie`）；`p` 是支付之前、发动的卡离开之后的玩家 -/
def Cost.base (c : Cost) (k : Tie) (d : List Nat) (p : Player) : Option Card :=
  match c with
  | .tribute .. => (pickIdxs d p.monsters).head?.map k.base
  | .pick _ => ((pickIdxs (picksIn 0 d) p.monsters).map k.base ++ pickIdxs (picksIn 2 d) p.hand).head?
  | .discard .. => (pickIdxs d p.hand).head?
  | _ => Option.none

/-- 卡 `c` 发动时的效果 `e`：特殊召唤的怪兽以作为代价离场的怪兽为基准（`Card.tie`）的话，写上条件 -/
def Card.tied (c : Card) (d : List Nat) (p : Player) (e : Effect) : Effect :=
  match c.tie with
  | none => e
  | some k =>
    match c.kind.cost.base k d p with
    | some b => e.fit (k.fit b 0)
    | none => e

/-! ## 按代价算出来的效果 -/

/-- 作为代价付出的一张卡，支付之前的样子（`State.paidCards`） -/
structure Paid where
  /-- 在那个地方的样子：场上的怪兽是 `Monster.seen` -/
  card : Card
  /-- 卡上写的样子 -/
  orig : Card
  /-- 现在的攻击力 -/
  atk : Nat
  /-- 原本的攻击力 -/
  base : Nat
  deriving Repr, DecidableEq

/-- 卡上写的攻击力（不是怪兽卡的话是 0；「?」写 0） -/
def Card.textAtk (c : Card) : Nat :=
  match c.kind with
  | .monster spec => spec.atk
  | _ => 0

/-- 付出的卡 `x` 的 `g`（`Gauge`）是多少 -/
def Paid.num (x : Paid) : Gauge → Nat
  | .count => 1
  | .atk => x.atk
  | .base => x.base
  | .text => x.orig.textAtk
  | .level => match x.card.kind with
    | .monster spec => spec.level
    | _ => 0
  | .link => match x.orig.kind with
    | .monster spec => spec.linkRating
    | _ => 0

/-- 按付出的卡 `cs` 算出来的数值（`Meter`） -/
def Meter.num (z : Meter) (cs : List Paid) : Nat := (cs.map (·.num z.of)).sum / z.per * z.times + z.plus

/-- 「攻击力（等级）变成……」的效果的数值换成 `n`：`val`、`lv` 里写着的数值，`plus` 是每 1 的上升 -/
def SetStat.fill (z : SetStat) (n : Nat) : SetStat :=
  { z with
    val := match z.val with
      | .const _ => .const n
      | .origTo _ => .origTo n
      | v => v
    lv := match z.lv with
      | some (.op (.to _)) => some (.op (.to n))
      | some (.op (.up _)) => some (.op (.up n))
      | some (.op (.down _)) => some (.op (.down n))
      | v => v
    plus := z.plus * n }

/-- 效果 `e` 的数值换成 `n`：伤害、回复、攻击力的变化，要破坏的怪兽的攻击力（等级）的上限，对象的张数
（卡片上写的是最多的张数，取前 `n` 张），衍生物的数量。别的效果没有要填的数值 -/
def Effect.fill (e : Effect) (n : Nat) : Effect :=
  match e with
  | .damage _ b => .damage n b
  | .gainLP _ => .gainLP n
  | .grow g => .grow { g with n }
  | .pump p => .pump { p with n }
  | .raise r => .raise { r with n }
  | .setStat z => .setStat (z.fill n)
  | .sendMonster h => .sendMonster { h with maxAtk := some n }
  | .destroyMonster f b => .destroyMonster { f with maxLevel := n } b
  | .destroyCards fs up => .destroyCards (fs.take n) up
  | .bounceCards fs up to => .bounceCards (fs.take n) up to
  | .tokens t _ o => .tokens t n o
  | .more (.raze f _ d) => .more (.raze f n d)
  | e => e

/-- 和 `Effect.fill` 一样（怪兽的起动效果；`TrigEffect.fill_toEffect`）。看事件的数值的伤害、回复（`foe`、`hurtGain`）
当作一般的伤害、回复 -/
def TrigEffect.fill (e : TrigEffect) (n : Nat) : TrigEffect :=
  match e with
  | .damage _ b => .damage n b
  | .foe _ _ | .hurtBurn => .damage n 0
  | .gainLP _ | .hurtGain => .gainLP n
  | .grow g => .grow { g with n }
  | .pump p => .pump { p with n }
  | .raise r => .raise { r with n }
  | .setStat z => .setStat (z.fill n)
  | .sendMonster h => .sendMonster { h with maxAtk := some n }
  | .destroyMonster f b => .destroyMonster { f with maxLevel := n } b
  | .destroyCards fs up => .destroyCards (fs.take n) up
  | .bounceCards fs up to => .bounceCards (fs.take n) up to
  | .tokens t _ o => .tokens t n o
  | .more (.raze f _ d) => .more (.raze f n d)
  | e => e

/-- 和 `Effect.fit` 一样（怪兽的起动效果；`TrigEffect.fit_toEffect`） -/
def TrigEffect.fit (e : TrigEffect) (g : CardFilter → CardFilter) : TrigEffect :=
  match e with
  | .search f lock gr => .search (g f) lock gr
  | .summonCard src f pos => .summonCard src (g f) pos
  | .swarm w => .swarm { w with f := g w.f }
  | .fromExtra f k => .fromExtra (g f) k
  | .dump f => .dump (g f)
  | .more (.toss f to) => .more (.toss (g f) to)
  | .more (.lay z) => .more (.lay { z with f := g z.f })
  | .more (.load z) => .more (.load { z with f := g z.f })
  | .reborn f dfn neg lim own pile wake down out => .reborn (g f) dfn neg lim own pile wake down out
  | .destroyMonsters mine opp f =>
    .destroyMonsters mine opp { f with races := if (g {}).races.isEmpty then f.races else (g {}).races }
  | e => e

/-- 关系 `k` 以付出的卡 `x` 为基准：卡的条件 `f` 加上那个关系（`Tie.fit`） -/
def Tie.over (k : Tie) (x : Paid) : CardFilter → CardFilter := k.fit (if k.orig then x.orig else x.card) x.atk

/-- **按代价算出来的效果**：卡片上写的效果 `e`，付出的卡是 `cs`。没有付出卡的话（还没有发动）就是写着的样子 -/
def Meter.apply (z : Meter) (cs : List Paid) (e : Effect) : Effect :=
  match cs, z.tie with
  | [], _ => e
  | x :: _, some k => e.fit (k.over x)
  | _, none => e.fill (z.num cs)

/-- 和 `Meter.apply` 一样（怪兽的起动效果；`Meter.trig_toEffect`） -/
def Meter.trig (z : Meter) (cs : List Paid) (e : TrigEffect) : TrigEffect :=
  match cs, z.tie with
  | [], _ => e
  | x :: _, some k => e.fit (k.over x)
  | _, none => e.fill (z.num cs)

/-- 作为代价 `c` 选的卡（`d`）里，怪兽区的怪兽是第几只 -/
def Cost.mons (c : Cost) (d : List Nat) : List Nat :=
  match c with
  | .tribute .. => d
  | .pick _ => picksIn 0 d
  | _ => []

/-- 作为代价 `c` 选的卡里，不是怪兽区的怪兽的（`Cost.chosen` 的其余部分） -/
def Cost.loose (c : Cost) (d : List Nat) (p : Player) : List Card :=
  match c with
  | .tribute .. => []
  | .pick k => (pickIdxs (picksIn 1 d) p.spellTraps).map (·.card) ++ pickIdxs (picksIn 2 d) p.hand ++
      if k.grave then (pickIdxs (picksIn 3 d) p.grave).map Card.lying else pickIdxs (picksIn 3 d) p.deck
  | c => c.chosen d p

/-- `who` 作为代价 `c` 付出的卡（`d`；`p` 是支付之前、发动的卡离开之后的 `who`），支付之前的样子：场上的怪兽看现在的攻击力，
别的卡看卡上写的 -/
def State.paidCards (s : State) (who : Side) (p : Player) (c : Cost) (d : List Nat) : List Paid :=
  ((pickIdxs (c.mons d) p.monsters).map fun m =>
      { card := m.seen, orig := m.toCard, atk := s.atkOf who m, base := s.origAtkOf who m }) ++
    (c.loose d p).map fun c => { card := c, orig := c, atk := c.textAtk, base := c.textAtk }

/-- 发动的卡离开原来的位置；手坑作为代价丢弃，送去墓地 -/
def Player.leave (p : Player) (fromHand : Bool) (i : Nat) (c : Card) : Player :=
  if fromHand then
    let p := { p with hand := p.hand.eraseIdx i }
    if c.isMonster then { p with grave := p.grave ++ [c] } else p
  else { p with spellTraps := p.spellTraps.eraseIdx i }

/-- 发动「1 回合只能发动 1 张」（`Card.once`）的卡 `c` 时记下的名字（`Player.lockName`）。怪兽从手卡发动的效果另外记一个：
「这个卡名的①②的效果 1 回合各能使用 1 次」（新帝王翔风龙、溟界之滓-纳娅），用过手卡的效果，这回合这个卡名的怪兽的诱发效果
还可以发动（ygopro 里两个效果的 `SetCountLimit` 的编号不一样）；魔法陷阱卡有「被除外的场合」的效果（`Card.exileFx`）的话
也一样，发动过这张卡，那个效果还可以发动。「1 回合只能有 1 次使用其中任意 1 个」（`GraveFx.share`、
`Card.sharing`）的还是记卡名，什么效果都不能再用 -/
def Card.lockKey (c : Card) : String :=
  if (c.isMonster || c.exileFx.isSome) && !(c.sharing || c.graveAbility.any (·.share)) then c.name ++ "（手卡）"
  else c.name

/-- 从手卡、墓地发动的效果和别的效果 1 回合只能有 1 次使用其中任意 1 个的卡 `c`（`Card.sharing`），这回合 `who` 已经用过
别的效果（`State.anyUsed`） -/
def State.shareUsed (s : State) (who : Side) (c : Card) : Bool :=
  c.sharing && s.anyUsed who c.name

/-- 从手卡、从场上发动的是同一个效果的卡 `c`（`QuickAbility.hand`），这回合已经从手卡发动过（`Card.lockKey`）：
场上的同名卡不能再发动 -/
def Player.handSpent (p : Player) (q : QuickAbility) (c : Card) : Bool := q.hand && p.locked.contains c.lockKey

/-- 从手卡、从场上发动的是同一个效果的卡 `c`，这回合 `who` 已经在场上发动过：手卡的同名卡不能再发动 -/
def State.fieldSpent (s : State) (who : Side) (c : Card) : Bool :=
  (match c.kind with | .monster m => m.quick.any (·.hand) | _ => false) && s.used.contains (who, c.name, .quick)

/-- 发动了卡 `c`：如果它是「这个卡名的卡 1 回合只能发动 1 张」的卡，记下名字（`Card.lockKey`），这回合不能再发动同名卡 -/
def Player.lockName (p : Player) (c : Card) : Player :=
  { p with locked := if c.once then p.locked ++ [c.lockKey] else p.locked }

/-- 发动了卡 `c`：如果它有「发动的回合，自己不能……」的誓约，记下来（这回合之后不能做那件事） -/
def Player.swear (p : Player) (c : Card) : Player := p.swearOath c.oath

/-- 发动的卡离开原来的位置，然后支付代价，用掉 `Player.effectsLeft`（`Card.fee`）；「1 回合只能发动 1 张」的卡记下卡名，有誓约的卡记下誓约 -/
def Player.payFor (p : Player) (fromHand : Bool) (i : Nat) (c : Card) (d : List Nat) : Player :=
  (((c.kind.cost.pay d (p.leave fromHand i c)).spend c.fee).lockName c).swear c

/-- 先支付代价、再选对象的效果（「丢弃……，然后以……为对象」：从墓地加入手卡的 `Effect.recover`、`Effect.graves`） -/
def Effect.costFirst : Effect → Bool
  | .recover .. | .graves _ => true
  -- 手札抹杀：数自己的手卡时不算这张卡（ygopro：`if e:GetHandler():IsLocation(LOCATION_HAND) then h1=h1-1`），
  -- 所以也在卡离开手卡之后再看能不能发动
  | .handReset none => true
  -- 手札断杀：同样不算这张卡
  | .deal _ => true
  -- 对活路的希望：支付了 1000 基本分之后再看抽几张（ygopro：`local lp=Duel.GetLP(tp)-cost`）
  | .lp (.drawGap _) => true
  -- 削命的宝札：看手卡还差几张时不算这张卡（ygopro：`GetMatchingGroupCount(nil,tp,LOCATION_HAND,0,e:GetHandler())`）
  | .drawTo .. => true
  -- 巨石遗物·富雷格：丢弃的这张卡不能当仪式怪兽、素材
  | .ritual .. => true
  | _ => false

/-- 发动卡 `c` 是先支付代价、再选对象吗：`Effect.costFirst` 的效果，和代价是丢弃（除外）手卡、把墓地的怪兽特殊召唤的效果
（新帝王翔风龙「把这张卡和 1 只怪兽从手卡丢弃，以自己墓地 1 只龙族通常怪兽为对象」：可以选刚丢弃的那只） -/
def Card.costFirst (c : Card) : Bool :=
  match c.kind.effect? with
  | some (.reborn _ _ _ _ pile ..) => pile != .banished && c.kind.cost.cards != 0
  | some e => e.costFirst
  | none => false

/-- `who` 发动卡 `c`：是场地魔法的话，自己原来的表侧表示的场地魔法这时就送去墓地（ygopro 的 `move_to_field`；
发动之后被无效，原来的那张也已经不在了） -/
def State.oust (s : State) (who : Side) (c : Card) : State :=
  if c.kind.isField then s.dropSpellTraps who (fun x => x.faceUp && x.card.kind.isField) false false else s

/-- 有优先权的一方发动卡 `c`：卡离开原来的位置、支付代价（解放怪兽的话，解放的怪兽已经送去墓地了）之后的局面；
场地魔法的话自己原来的场地魔法也已经送去墓地（`State.oust`） -/
def State.paid (s : State) (fromHand : Bool) (i : Nat) (c : Card) (d : List Nat) : State :=
  ((s.modifyPlayer s.priority (·.payFor fromHand i c d)).payTributes s.priority c.kind.cost d).oust s.priority c

/-- 选对象时的局面：代价是解放怪兽、把自己场上的卡送去墓地的卡（`Cost.tributes`），和先支付代价的效果（`Card.costFirst`），
是支付了代价之后的局面（`State.paid`：作为代价丢弃的卡已经在墓地里了，编号接在原来的墓地后面；
解放的怪兽已经不在场上了，空出来的格子可以特殊召唤怪兽）；其他效果是发动之前的局面 -/
def State.targetState (s : State) (fromHand : Bool) (i : Nat) (c : Card) (d : List Nat) : State :=
  if c.kind.cost.tributes then s.paid fromHand i c d
  else if c.costFirst then s.modifyPlayer s.priority (·.payFor fromHand i c d)
  else s

/-- 先支付代价、再选对象的效果（`Card.costFirst`），支付代价之前就要有可以选的对象：
`who` 一方的墓地里已经有满足条件的卡（之后选的可以是作为代价丢弃的卡）；以除外状态的卡为对象的话（`Pile`）
是除外状态里。墓地的怪兽特殊召唤的效果也一样（六武众之理：双方的墓地里已经有能特殊召唤的「六武众」怪兽才能发动，
之后选的可以是作为代价送去墓地的那只；ygopro 的 `chk==0` 里的 `IsExistingTarget`） -/
def State.costFirstOk (s : State) (who : Side) : Effect → Bool
  | .recover f .grave => (s.player who).grave.any (f.takes ·.lying)
  | .recover f .banished => (s.player who).banished.any f.takes
  | .recover f .both => (s.player who).grave.any (f.takes ·.lying) || (s.player who).banished.any f.takes
  | .graves g => g.enough ((s.gravePool who g).filter fun c => g.call.isNone || s.canRecall who c)
  | .reborn own f dfn _ .grave _ _ _ _ foe =>
    let ok := fun c : Card => f.matches c.lying && c.canRevive && (!dfn || !c.isLink) && s.maySpecial who c .effect
    (!foe && (s.player who).grave.any ok) || (!own && (s.player who.other).grave.any ok)
  | _ => true

/-- `who` 现在能发动有誓约 `o` 的卡吗：这回合还没有做过誓约禁止的事。特殊召唤、通常召唤或盖放记在玩家上
（`Player.specials`、`Player.normalSummoned`、`Player.summonedUp`）：这回合的特殊召唤里没有誓约禁止的（`Oath.forbids`：
「除了……以外不能特殊召唤」的话，都是例外的那种怪兽或者例外的方法就可以；「这张卡的效果以外」在这里不算例外，
ygopro 的计数器也是这样）；战斗阶段只有回合玩家有，还在主要阶段 1 就是还没进入过
（阶段只会往后走）。对手在回合玩家的回合里没有战斗阶段，不能进行战斗阶段的卡总是可以发动。
「……不能攻击」的话（`Oath.atkOnly`，毁灭之爆裂疾风弹）这回合攻击过的怪兽（`Player.strikers`）都要是例外的；自己的怪兽都
不能攻击的话（`Oath.noDeclare`，不幸）还没有怪兽攻击过 -/
def State.oathOk (s : State) (who : Side) (o : Oath) : Bool :=
  !(s.player who).specials.any (fun x => o.forbids x.card x.how) && (!o.noBattle || who == .opp || s.phase == .main1) &&
    (!o.noNormal || !(s.player who).normalSummoned) && (!o.noSummon || !(s.player who).summonedUp) &&
    (s.player who).strikers.all fun c => !o.noDeclare && o.atkOnly.all (·.matches c)

/-- 「基本分……的场合才能发动」（`Card.ifLP`）：`a` 是发动的一方的基本分，`b` 是对方的 -/
def LPCond.holds : LPCond → Nat → Nat → Bool
  | .mineAtLeast n, a, _ => n ≤ a
  | .oppAtLeast n, _, b => n ≤ b
  | .oppAtMost n, _, b => b ≤ n
  | .behind n, a, b => a + n ≤ b
  | .gap n, a, b => n ≤ lpGap a b

/-- 发动时卡组里的卡够后半句抽、送去墓地吗（`Follow.deck`；ygopro 的 `Duel.IsPlayerCanDraw`）：自己的卡组要有那么多张；
后半句是双方都抽卡的话（冰结界的输送部队），对方的卡组也要够。支付代价之前看 -/
def State.deckOk (s : State) (who : Side) (f : Option Follow) : Bool :=
  f.all fun f => decide (f.deck ≤ (s.player who).deck.length) &&
    (f.deck == 0 || match f.next with
      | .fx (.draws _ n _) .. => decide (n ≤ (s.player who.other).deck.length)
      | _ => true)

/-- `who` 现在满足卡 `c` 的发动条件吗：「自己场上没有怪兽的场合才能发动」（`Card.ifNoMonsters`），
「对方场上有怪兽的场合才能发动」（`Card.ifOppMonsters`），「自己手卡 0 张的时候才能发动」（`Card.ifNoHand`），
「自己场上有……的场合才能发动」（`Card.ifControl`：每个条件都要成立，`Control.holds`），
「基本分……的场合才能发动」（`Card.ifLP`：支付代价之前的基本分），
「墓地有（没有）……的场合才能发动」（`Card.ifGrave`：支付代价之前的墓地），
「自己场上没有表侧表示的卡存在的场合才能发动」（`Card.ifNoFaceUp`）、「对方手卡是 4 张的场合」（`Card.ifOppHand`），
「发动和处理」的条件（`Need.ok`）；
卡组要够后半句用（`State.deckOk`）；速攻魔法卡的时点（`Card.timing`）；只能在主要阶段发动的卡（`Card.mainOnly`）；
还要没有「不能发动……」的限制（`State.gagged`），`Player.effectsLeft` 够用（`Card.fee`） -/
def State.condOk (s : State) (who : Side) (c : Card) : Bool :=
  (!c.ifNoMonsters || (s.player who).monsters.isEmpty) && (!c.ifOppMonsters || !(s.player who.other).monsters.isEmpty) &&
    (!c.ifNoHand || (s.player who).hand.isEmpty) &&
    (!c.ifNoFaceUp || ((s.player who).monsters.all (!·.faceUp) && (s.player who).spellTraps.all (!·.faceUp))) &&
    (c.ifLP.all fun k => k.holds (s.player who).lp (s.player who.other).lp) && c.ifGrave.all (·.holds s who) &&
    c.ifControl.all (·.holds s who) &&
    (c.ifOppHand.all (· == (s.player who.other).hand.length) && c.needs.ok s who none c) &&
    (s.deckOk who c.follow && (c.timing.all (s.triggerOk who) && (!c.mainOnly || s.phase != .battle))) &&
    (!s.gagged who c.kind.act && decide (c.fee ≤ (s.player who).effectsLeft))

/-- 有优先权的一方现在能发动卡 `c`（第 `i` 张手卡或者魔法与陷阱区里的第 `i` 张卡）吗（对象的范围、时点、
咒文速度、代价，这回合能不能发动这个卡名（检索效果的限制，或者「1 回合只能发动 1 张」的卡已经发动过；`State.shareUsed`、
`State.fieldSpent`），
誓约（这回合已经特殊召唤过的话不能发动「发动的回合不能特殊召唤」的卡，见 `State.oathOk`），
发动条件（`State.condOk`），盖放的卡有没有「不能发动」（`State.jammed`）；对象是否合适见 `State.refFor`）。`d` 是作为代价丢弃（或者除外）的手卡。
开放状态下只有回合玩家能发动。 -/
def State.canActivate (s : State) (fromHand : Bool) (i : Nat) (c : Card) (t : Option Target)
    (d : List Nat) : Bool :=
  (s.window.isSome || s.priority == .mine) && (s.targetState fromHand i c d).rangeFor t &&
    s.timingOk s.priority fromHand c.kind c.time && decide (s.topSpeed ≤ c.kind.speed) &&
    c.kind.cost.ok ((s.player s.priority).leave fromHand i c) d &&
    !((s.player s.priority).locked.contains c.name ||
      ((s.player s.priority).locked.contains c.lockKey ||
        (s.shareUsed s.priority c || s.fieldSpent s.priority c))) &&
    (s.oathOk s.priority c.oath && s.condOk s.priority c && ((fromHand || !s.jammed s.priority i) &&
      s.kinOk c.kind.trigger (c.kind.cost.discarded d ((s.player s.priority).leave fromHand i c))))

/-- 墓地的第 `j` 张卡离开之后，这几张墓地的卡（`Ref.graves`）的位置：后面的卡往前挪一格，离开的那张去掉 -/
def shiftRefs (j : Nat) (xs : List (Nat × Card)) : List (Nat × Card) :=
  xs.filterMap fun (i, c) => (shiftIdx [j] i).map fun i => (i, c)

/-- `side` 一方墓地的第 `j` 张卡离开之后，两个对象处理方法不同的效果的一半记着的墓地的卡的位置（`Ref.leaveGrave`） -/
def Marks.leaveGrave (side : Side) (j : Nat) (a : Marks) : Marks :=
  if side == .mine then { a with mine := shiftRefs j a.mine } else { a with opp := shiftRefs j a.opp }

/-- `side` 一方墓地的第 `j` 张卡离开之后，连锁上记着的墓地的卡的位置（`Ref.grave`、`Ref.graves`、`Ref.duo`）：后面的卡往前挪一格；
对象就是离开的这张卡的话，这一环没有对象了（`none`：结算时不处理，ygopro 的 `IsRelateToEffect`；几张对象的话
只去掉这一张）。
连锁结算之前墓地的卡离开只有作为代价这一种（墓地的效果的代价、从墓地除外的代价），所以不用记在 `State.graveOut` 里 -/
def Ref.leaveGrave (side : Side) (j : Nat) : Ref → Option Ref
  | .grave w i c z => if w == side then (shiftIdx [j] i).map fun i => .grave w i c z else some (.grave w i c z)
  | .graves xs ys => some (if side == .mine then .graves (shiftRefs j xs) ys else .graves xs (shiftRefs j ys))
  | .duo a b => some (.duo (a.leaveGrave side j) (b.leaveGrave side j))
  | r => some r

/-- 要把自己特殊召唤的墓地的卡（`Riser`）的位置也跟着变；离开的就是它的话不在了（`RiseAt.gone`） -/
def Riser.leaveGrave (j : Nat) (x : Riser) : Riser :=
  match x.place with
  | .grave i => { x with place := ((shiftIdx [j] i).map RiseAt.grave).getD .gone }
  | _ => x

/-- 连锁上的一环记着的墓地的卡的位置跟着变（`Ref.leaveGrave`、`Riser.leaveGrave`） -/
def Link.leaveGrave (side : Side) (j : Nat) (l : Link) : Link :=
  { l with ref := l.ref.bind (Ref.leaveGrave side j),
           rise := if l.who == side then l.rise.map (Riser.leaveGrave j) else l.rise }

/-- 代价 `d` 里从自己墓地除外的卡（`Cost.banishGY`、`PickCost.grave`） -/
def Cost.exiled (c : Cost) (d : List Nat) : List Nat :=
  match c with
  | .banishGY .. => d
  | .pick k => if k.grave then picksIn 3 d else []
  | _ => []

/-- `who` 一方墓地的第 `js` 张卡（编号从小到大）作为代价除外之后的连锁：各环记着的墓地的卡的位置跟着变
（`Link.leaveGrave`，从后面的卡开始）。发动卡（D-幸运）、怪兽的效果（炎热刀 日珥、暗黑骑士 珀耳修斯）、场上的魔法陷阱卡的效果
（火焰壁、无视加护）的代价都这样 -/
def State.chainShift (s : State) (who : Side) (js : List Nat) : List Link :=
  s.chain.map fun l => js.foldr (fun j l => l.leaveGrave who j) l

/-- 发动的一方 `who` 支付代价时做了什么（`s` 是支付之前、`t` 是支付之后的局面；`Link.cues`）：支付了基本分，
取除了场上的怪兽的超量素材 -/
def State.cuesOf (s t : State) (who : Side) : List Cue :=
  (if (t.player who).lp < (s.player who).lp then [.lp] else []) ++
    if (s.player who).monsters.any fun m =>
        ((t.player who).monster? m.id).any fun x => decide (x.xyzMats.length < m.xyzMats.length) then [.mats] else []

/-- 有优先权的一方发动卡 `c`，效果 `e`，对象 `r`：卡离开原来的位置、支付代价，加入连锁；
没有窗口的话打开一个；优先权交给另一方。作为代价解放的怪兽、作为代价丢弃的手卡（`Card.discardFires`；
「从手卡送去墓地」的代价不算，`Card.sendCost`）诱发的效果等这一环结算之后再发动（放在这一环的
`after` 里；「……时，可以……」的效果错过了时点），和起动效果一样（见 `State.ignite`）。
（发动卡的时候没有诱发了的效果，所以 `pending` 里只有解放的怪兽诱发的效果。）
火灵术-「红」的伤害在这里定下来（`Cost.effectOf`）；升阶魔法的对象写进效果里（`Effect.bound`）。
代价从墓地除外了卡的话，连锁上已经记着的墓地的卡的位置跟着变（`State.chainShift`） -/
def State.pushLink (s : State) (fromHand : Bool) (i : Nat) (c : Card) (e : Effect) (r : Option Ref)
    (src : Option Nat) (d : List Nat) : State :=
  let who := s.priority
  let s1 := s.paid fromHand i c d
  let fires := if c.sendCost then [] else
    discardFires who false false (c.kind.cost.discarded d ((s.player who).leave fromHand i c))
  let link : Link := { who, card := if c.isMonster then none else some c,
                       effect := (c.kind.cost.effectOf d.length (pickIdxs d (s.player who).monsters)
                         (c.tied d ((s.player who).leave fromHand i c) e)).bound r,
                       speed := c.kind.speed, isTrap := c.kind.isTrap, ref := r, src,
                       after := (s1.pending ++ fires).filter (fun p => !p.misses), limit := c.limit,
                       follow := c.follow, body := if c.isMonster then some { card := c, place := .hand } else none,
                       cues := s.cuesOf s1 who }
  { s1 with
    chain := link :: s.chainShift who (c.kind.cost.exiled d), window := some (s.window.getD .activation),
    priority := who.other,
    passes := 0, pending := [] }

/-- 对象 `r` 里有发动的盖放的卡（编号 `srcId`）自己吗：发动之后它就不在魔法与陷阱区了，不能以自己为对象
（以复数的卡为对象的效果也一样，`Ref.cards`、`Ref.duo`） -/
def Ref.hitsSelf : Option Ref → Option Nat → Bool
  | some (.spellTrap id), some j => id == j
  | some (.cards ids), some j => ids.contains j
  | some (.duo a b), some j => (a.ids ++ b.ids).contains j
  | _, _ => false

/-- 破坏魔法与陷阱区的全部卡的效果（`Effect.destroySpellTraps`：大风暴、邪神之大灾害）由盖放的卡（编号 `j`）发动的话，
发动之后它就不在魔法与陷阱区了，范围里只有它自己的话不能发动（ygopro：`Duel.IsExistingMatchingCard(...,1,c)`
不算这张卡）。从手卡发动的话它本来就不在场上（`State.refFor` 已经看过了） -/
def State.onlySelf (s : State) (who : Side) : Effect → Option Nat → Bool
  | .destroySpellTraps mine opp, some j =>
    !(mine && (s.player who).spellTraps.any (·.id != j)) && !(opp && !(s.player who.other).spellTraps.isEmpty)
  | .sweep w, some j => !w.inRange s who (·.id != j)
  | .bounceSets mine opp, some j =>
    !(mine && (s.player who).spellTraps.any fun c => c.id != j && !c.faceUp) &&
      !(opp && (s.player who.other).spellTraps.any (!·.faceUp))
  | _, _ => false

/-- 发动时有按对象能选的怪兽吗（`Follow.mate`）：以对象 `r` 为基准（`Kin.tie`）能选；对象会离开场上的话（`Did.leaves`）
空位按它离开之后看。和对象没有关系的话（`Kin.free`）只看空位和有没有能选的卡；还没有选对象（`r` 是 `none`：起动效果、
诱发即时效果先看别的条件），对象又会离开场上的话先不看，选好对象之后再看（`State.mateFor`） -/
def State.mateOk (s : State) (who : Side) (f : Follow) (r : Option Ref) : Bool :=
  !f.mate || match f.next, r with
    | .pick e _ (.tie k), some (.monster id) =>
      (if f.did.leaves then s.without id else s).canChoose who (e.fit (s.tieTo (some id) k))
    | .pick e _ .free, some (.monster id) => (if f.did.leaves then s.without id else s).canChoose who e
    | .pick e _ .free, some _ => s.canChoose who e
    | .pick e _ .free, none => f.did.leaves || s.canChoose who e
    | _, _ => false

/-- 发动时后半句要的卡有吗（`Follow.hand`、`Follow.seek`、`Follow.twin`、`State.mateOk`）、要的空位有吗（`Follow.room`）；`s` 是发动的卡离开、
支付代价之后的局面，`r` 是对象 -/
def State.followOk (s : State) (who : Side) (f : Option Follow) (r : Option Ref) : Bool :=
  f.all fun f => f.hand.all (fun g => (s.player who).hand.any g.matches) &&
    f.seek.all (fun g => (s.player who).deck.any g.matches) &&
    (!f.room || decide (mainCount (s.player who).monsters < maxMonsters)) &&
    (!f.twin || match r with
      | some (.monster id) => (s.findMon id).any fun p => (s.player who).deck.any (·.call == p.2.call)
      | _ => false) && s.mateOk who f r

/-- 以作为代价离场的怪兽为基准的卡（`Card.tie`）：支付代价之后有可以选的怪兽吗；别的卡不看 -/
def State.tieOk (s : State) (fromHand : Bool) (i : Nat) (c : Card) (d : List Nat) (e : Effect) : Bool :=
  c.tie.isNone || (s.paid fromHand i c d).canChoose s.priority
    (c.tied d ((s.player s.priority).leave fromHand i c) e)

/-- 有优先权的一方以 `d` 为代价发动卡 `c` 时的效果，卡片上写的是 `e`：数值按代价算的话（`Card.meter`）填进去 -/
def State.cardEval (s : State) (fromHand : Bool) (i : Nat) (c : Card) (d : List Nat) (e : Effect) : Effect :=
  match c.meter with
  | none => e
  | some z => z.apply (s.paidCards s.priority ((s.player s.priority).leave fromHand i c) c.kind.cost d) e

/-- 有优先权的一方以 `d` 为代价、以 `t` 为对象发动卡 `c`：发动的效果（`Card.pick`；数值按代价算好，`State.cardEval`）和
它的对象 -/
def State.pickEval (s : State) (fromHand : Bool) (i : Nat) (c : Card) (d : List Nat) (t : Option Target) :
    Option (Effect × Option Target) :=
  (c.pick t).map fun x => (s.cardEval fromHand i c d x.1, x.2)

theorem State.pickEval_some {s : State} {fromHand : Bool} {i : Nat} {c : Card} {d : List Nat} {t t' : Option Target}
    {e : Effect} (h : s.pickEval fromHand i c d t = some (e, t')) :
    ∃ e0, c.pick t = some (e0, t') ∧ e = s.cardEval fromHand i c d e0 := by
  simp only [State.pickEval, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨e0, t0⟩, h1, h2, h3⟩ := h
  exact ⟨e0, h3 ▸ h1, h2.symm⟩

/-- 数值不按代价算的卡：发动的效果就是卡片上写的 -/
theorem State.pickEval_none (s : State) (fromHand : Bool) (i : Nat) {c : Card} (d : List Nat) (t : Option Target)
    (h : c.meter = none) : s.pickEval fromHand i c d t = c.pick t := by
  have h1 : (fun x : Effect × Option Target => (s.cardEval fromHand i c d x.1, x.2)) = id := by
    funext x
    simp [State.cardEval, h]
  rw [State.pickEval, h1, Option.map_id, id]

/-- 发动卡 `c`（第 `i` 张手卡，或者魔法与陷阱区里编号为 `srcId` 的卡），对象是 `t`，丢弃 `d`。
「从以下效果选择 1 个发动」的卡：`t` 选发动哪个效果（`Card.pick`），之后的 `t` 是那个效果的对象。
数值按代价算的效果在这里定下来（`State.pickEval`） -/
def State.activateCard (s : State) (fromHand : Bool) (i : Nat) (t : Option Target) (d : List Nat) (c : Card)
    (srcId : Option Nat) : Option State :=
  match s.pickEval fromHand i c d t with
  | none => none
  | some (e, t) =>
    if s.canActivate fromHand i c t d then
      match (s.targetState fromHand i c d).refFor s.priority e t with
      | none => none
      | some r =>
        -- 盖放的卡发动之后就不在魔法与陷阱区了，不能以自己为对象，也不算在范围里（`State.onlySelf`）；
        -- 先支付代价再选对象的效果，支付代价之前就要有可以选的对象
        -- 怪兽要能成为它的对象（`State.aimOk`）；后半句要的卡要有（`State.followOk`，不算发动的
        -- 卡和作为代价丢弃的卡）；以作为代价的怪兽为基准的怪兽要有（`State.tieOk`）
        if Ref.hitsSelf r srcId || s.onlySelf s.priority e srcId || !s.costFirstOk s.priority e ||
            !(s.targetState fromHand i c d).aimOk (.of s.priority (some c.kind) false e) e t ||
            !((s.paid fromHand i c d).followOk s.priority c.follow r && s.tieOk fromHand i c d e) then none
        else some (s.pushLink fromHand i c e r srcId d)
    else none

/-- 有优先权的一方的第 `i` 张手卡（`fromHand`），或者魔法与陷阱区里的第 `i` 张卡和它的编号 -/
def State.source (s : State) (fromHand : Bool) (i : Nat) : Option (Card × Option Nat) :=
  let p := s.player s.priority
  if fromHand then p.hand[i]?.map fun c => (c, none)
  else (p.spellTraps[i]?.filter fun c => !c.faceUp).map fun c => (c.card, some c.id)

/-- 有优先权的一方发动第 `i` 张手卡（`fromHand`）或者魔法与陷阱区里的第 `i` 张卡，对象是 `t`，
作为代价丢弃第 `d` 张手卡 -/
def State.activateFrom (s : State) (fromHand : Bool) (i : Nat) (t : Option Target) (d : List Nat) :
    Option State :=
  match s.source fromHand i with
  | none => none
  | some (c, srcId) => s.activateCard fromHand i t d c srcId

/-! ## 发动、召唤的条件 -/

/-! ## 墓地发动的效果 -/

/-- 墓地的效果另外的代价能是什么（`GraveFx.cost`）：不让场上的卡离场的代价，和从手卡、场上选卡的代价（`Cost.pick`：
星杯的妖精 莉丝、扑天之叛逆） -/
def Cost.graveOk : Cost → Bool
  | .tribute .. | .sendST .. | .detach _ => false
  | _ => true

/-- 墓地的效果的咒文速度：起动效果（`Trigger.main`）1，诱发即时效果 2 -/
def GraveFx.speed (g : GraveFx) : Nat := if g.trigger == .main then 1 else 2

/-- 发动卡名是 `n` 的墓地的效果 `g` 之后，「1 回合 1 次」的记号（`State.used`）。和别的效果 1 回合只能有 1 次使用其中任意 1 个
的（`GraveFx.share`），别的效果也当作用过了：诱发效果（电子龙核）、起动效果（蔷薇占术师）、诱发即时效果 -/
def GraveFx.marks (g : GraveFx) (who : Side) (n : String) : List (Side × String × Ability) :=
  if g.once || g.each then
    (who, n, .grave) :: if g.share then [(who, n, .trigger), (who, n, .ignition), (who, n, .quick)] else []
  else []

/-- 墓地的第 `i` 张卡 `c` 作为墓地的效果 `g` 的代价除外（`GraveFx.stay` 的先拿开：选代价时不算这张卡，
`Player.graveAgain`；`GraveFx.home` 的回到卡组）；用掉 `Player.effectsLeft`（`GraveFx.units`）。`GraveFx.share` 的话这回合这个卡名的卡不能发动了 -/
def Player.fromGrave (p : Player) (i : Nat) (c : Card) (g : GraveFx) : Player :=
  { p with grave := p.grave.eraseIdx i, banished := if g.stay || g.home then p.banished else p.banished ++ [c],
           deck := if g.home then p.deck ++ [c.reset] else p.deck,
           locked := if g.share then p.locked ++ [c.name] else p.locked, effectsLeft := p.effectsLeft - g.units }

/-- 支付代价之后，留在墓地的卡 `c`（`GraveFx.stay`）放回墓地（最后面；和 `Player.putBack` 一样，卡的顺序在这里没有意义） -/
def Player.graveAgain (p : Player) (c : Card) (g : GraveFx) : Player :=
  if g.stay then { p with grave := p.grave ++ [c] } else p

/-- 有优先权的一方发动墓地的第 `i` 张卡 `c` 的效果 `g`：这张卡除外、支付另外的代价（`d`：丢弃的手卡、墓地别的卡……；
不算这张卡的编号）之后的局面。选了场上的卡的话（`Cost.pick`），它们离场，诱发的效果在 `pending` 里（`State.payTributes`）。
对象在这个局面里选（ygopro 先支付代价再选对象：马头鬼不能以除外的自己为对象） -/
def State.gravePaid (s : State) (i : Nat) (c : Card) (g : GraveFx) (d : List Nat) : State :=
  ((s.modifyPlayer s.priority fun p => g.cost.pay d (p.fromGrave i c g)).payTributes s.priority g.cost d).modifyPlayer
    s.priority (·.graveAgain c g)

/-- 墓地的效果 `g` 的条件（`GraveFx.cond`）对 `who` 成立吗；要除外墓地别的卡、或者留在墓地的（`GraveFx.stay`），
连锁上记着的墓地的卡的位置会变，所以只在没有连锁的时候能发动（收录的都是起动效果） -/
def State.graveCond (s : State) (who : Side) (g : GraveFx) : Bool :=
  (s.seenBy who).procCond g.cond && (s.chain.isEmpty || !(g.stay || g.cost.exiles))

/-- `who` 一方墓地的第 `i` 张卡 `c` 作为效果 `e` 处理的卡：`Effect.graves`（洗回卡组）记成几张卡的那一种，
别的（加入手卡）是一张 -/
def Effect.selfRef (e : Effect) (who : Side) (i : Nat) (c : Card) : Ref :=
  match e, who with
  | .graves _, .mine => .graves [(i, c)] []
  | .graves _, .opp => .graves [] [(i, c)]
  | _, _ => .grave who i c

/-- 特殊召唤墓地的怪兽的效果（`Effect.reborn`） -/
def Effect.raises : Effect → Bool
  | .reborn .. => true
  | _ => false

/-- 是 `who` 一方墓地的第 `i` 张卡（放到哪一格都可以）吗 -/
def Target.lies (who : Side) (i : Nat) : Target → Bool
  | .grave side j _ => side == who && j == i
  | _ => false

/-- 墓地的效果 `g` 的对象（支付代价之后的局面 `s` 里）：效果处理的是这张卡自己的话（`GraveFx.me`）不选，就是墓地的最后一张
（`Player.graveAgain`、`Effect.selfRef`）。「把墓地的这张卡特殊召唤」（连接栗子球）写成 `Effect.reborn`：也只能是最后一张，
动作里写的是放到哪一格（`Target.lies`） -/
def State.graveRef (s : State) (who : Side) (c : Card) (g : GraveFx) (t : Option Target) : Option (Option Ref) :=
  if g.me then
    if g.effect.raises then
      if t.any (·.lies who ((s.player who).grave.length - 1)) then s.refFor who g.effect t else none
    else if t.isNone then some (some (g.effect.selfRef who ((s.player who).grave.length - 1) c)) else none
  else s.refFor who g.effect t

/-- 有优先权的一方现在能发动墓地的第 `i` 张卡 `c` 的效果 `g`、支付代价 `d` 吗（对象另外看）：
时点（起动效果在自己的主要阶段、开放状态下；诱发即时效果和速攻魔法一样，`State.triggerOk`；开放状态下只有回合玩家），
「战斗阶段」（`GraveFx.battle`），
咒文速度，「自己回合」「对方回合」（`GraveFx.myTurn`、`oppTurn`），「自己墓地有……的场合」（`GraveFx.ifGrave`），
别的条件（`State.graveCond`、`Need.ok`），卡组够后半句抽（`State.deckOk`），
「送去墓地的回合不能发动」（`GraveFx.notFresh`：这回合开始时就在墓地里，`Card.old`），「1 回合 1 次」（`State.used`；
每张卡各 1 次的（`GraveFx.each`）从前面的同名卡开始用：前面的同名卡有几张，就要已经用过几次。简化：用过的卡离开墓地也
算用过的一张），
这回合不能发动这个卡名的效果（`Player.locked`；`GraveFx.apart` 的不看；`GraveFx.share` 的话别的效果也没有用过），代价（`Cost.graveOk`、`Cost.ok`：这张卡除外之后），
还能发动的次数（`Player.effectsLeft`），「不能发动……」的限制（`State.gagged`） -/
def State.graveOk (s : State) (i : Nat) (c : Card) (g : GraveFx) (d : List Nat) : Bool :=
  let who := s.priority
  let p := s.player who
  (s.window.isSome || who == .mine) && (s.window.isSome || g.trigger == .free || g.trigger == .main) &&
    (s.triggerOk who g.trigger && (!g.battle || s.phase == .battle) && !s.gagged who (.fx (!c.isMonster))) &&
    decide (s.topSpeed ≤ g.speed) && ((!g.myTurn || who == .mine) && (!g.oppTurn || who == .opp) &&
      ((g.ifGrave.all fun f => (p.grave.eraseIdx i).any (f.matches ·.lying)) &&
        (s.graveCond who g && c.needs.ok s who none c && s.deckOk who g.follow))) &&
    g.timely c.old && !(g.once && s.used.contains (who, c.name, .grave)) &&
    (!g.each || s.used.count (who, c.name, .grave) == (p.grave.take i).countP (·.name == c.name)) &&
    (g.apart || !(p.locked.contains c.name || g.share && s.anyUsed who c.name)) &&
    decide (g.units ≤ p.effectsLeft) && g.cost.graveOk &&
    g.cost.ok (p.fromGrave i c g) d

/-- **发动墓地的效果**（`Action.activateGrave`）：有优先权的一方把墓地的第 `i` 张卡 `c` 除外（`GraveFx.stay` 的留在墓地）、
支付另外的代价 `d`，发动它的墓地的效果 `g`（`Card.graveAbility`），对象是 `t`（支付代价之后的局面里的位置，`State.gravePaid`；
`GraveFx.me` 的不选，`State.graveRef`）。
连锁上加一环：发动的不是卡（`card` 是 `none`），魔法陷阱卡的效果记成 `Link.spellFx`；
连锁上已经记着的墓地的卡的位置跟着变（`Link.leaveGrave`）。没有窗口的话打开一个，优先权交给另一方。
作为代价丢弃的手卡、离场的卡诱发的效果等这一环结算之后再发动（`Link.after`，和发动卡一样）。
「1 回合 1 次」的效果记在 `State.used` 里 -/
def State.activateGrave (s : State) (i : Nat) (t : Option Target) (d : List Nat) : Option State :=
  let who := s.priority
  match (s.player who).grave[i]? with
  | none => none
  | some c =>
    match c.graveAbility with
    | none => none
    | some g =>
      if s.graveOk i c g d then
        let s1 := s.gravePaid i c g d
        match s1.graveRef who c g t with
        | none => none
        | some r =>
          if s1.rangeFor t && (g.me || s1.aimOk (.of who none (!c.isMonster) g.effect) g.effect t &&
              s1.followOk who g.follow r) then
            let fires := if g.send then [] else
              discardFires who false false (g.cost.discarded d ((s.player who).fromGrave i c g))
            let link : Link := { who, card := none, effect := g.effect.bound r c.name, speed := g.speed,
                                 isTrap := false, ref := r, spellFx := !c.isMonster, follow := g.follow,
                                 body := some { card := c, place := .grave, here := g.stay || g.me },
                                 after := (s1.pending ++ fires).filter fun p => !p.misses, cues := s.cuesOf s1 who }
            some { s1 with chain := link :: s.chain.map (Link.leaveGrave who i),
                           window := some (s.window.getD .activation), priority := who.other, passes := 0,
                           pending := [],
                           used := s.used ++ g.marks who c.name }
          else none
      else none

/-! ## 通常召唤和盖放 -/

/-- 时点 `tr` 是「怪兽召唤之际」（`Trigger.summoning`），`kind` 这种召唤的时候能发动 -/
def Trigger.negates (tr : Trigger) (kind : SumKind) : Bool :=
  match tr with
  | .summoning w =>
    match kind with
    | .normal | .again => w.normal
    | .flip => w.flip
    | .special .. => w.special
  | _ => false

/-- 时点是「怪兽召唤之际」、能无效 `kind` 这种召唤的陷阱卡 -/
def Card.negates (c : Card) (kind : SumKind) : Bool :=
  match c.kind with
  | .trap _ tr .. => tr.negates kind
  | _ => false

/-- 有「怪兽召唤之际」、能无效 `kind` 这种召唤的诱发即时效果的表侧表示的怪兽（进化帝·半鸟龙） -/
def Monster.negates (m : Monster) (kind : SumKind) : Bool :=
  m.faceUp && m.spec.quick.any (·.trigger.negates kind)

/-- 怪兽 `spec`（解放 `ms`）是解放 `Hold.raised` 的怪兽上级召唤的吗（`Monster.proven`；看卡上写的样子，`Monster.toCard`，
和 `TrigWhen.raised` 一样） -/
def MonsterSpec.provenBy (spec : MonsterSpec) (ms : List Monster) : Bool :=
  (spec.hold.bind (·.raised)).any fun f => ms.any fun m => f.matches m.toCard

/-- 召唤之后要打开召唤之际的窗口吗：对方魔法与陷阱区里有盖放的、能无效这种召唤的卡（`Card.negates`），
或者对方场上有这样的怪兽（`Monster.negates`；代价、条件这些不看，窗口打开了也可以什么都不发动）。没有的话直接召唤成功，和以前一样。
`sure`：「这张卡的通常召唤不会被无效」（`MonsterSpec.sureSummon`） -/
def State.negatable (s : State) (kind : SumKind) (sure : Bool := false) : Bool :=
  !sure && ((s.opp.spellTraps.any fun c => !c.faceUp && c.card.negates kind) || s.opp.monsters.any (·.negates kind))

/-- 打开召唤之际的窗口（`Event.summoning`）：`s` 是怪兽已经放到场上之后的局面，`s0` 是召唤之前的。
「这回合召唤过」「这回合的特殊召唤」还不算（召唤成功时才记下，`State.finishSummon`），先回到召唤之前的样子；
已经诱发的效果（解放的怪兽的）等召唤成功（或者被无效）之后再处理，和召唤成功时诱发的效果 `fires` 一起记在窗口里。
只有对方可以发动（自己无效自己的召唤没有意义，模型里不考虑）：对方先得到优先权，对方放弃的话窗口就关上 -/
def State.beginSummon (s0 s : State) (ids : List Nat) (kind : SumKind) (fires : List Pend) : State :=
  { s.modifyPlayer .mine (fun p => { p with specials := s0.me.specials, summonedUp := s0.me.summonedUp }) with
    window := some (.summoning ids kind s.pending fires), pending := [], priority := .opp, passes := 1 }

/-- 上级召唤（盖放）卡 `c` 时这只怪兽算作几只解放：「上级召唤……怪兽的场合，这张卡可以作为 2 只的数量解放」
（`MonsterSpec.doubleTribute`），`c` 满足条件的话是 2，别的是 1。ygopro 的 `field::get_summon_release_list` 里
`is_affected_by_effect(EFFECT_DOUBLE_TRIBUTE, target)` 的话 `release_param = 2`；脚本的条件
`(ec:IsFaceup() or c:GetControler()==ec:GetControler())` 对自己的怪兽总是成立，里侧表示的也算 -/
def Monster.tributeWeight (m : Monster) (c : Card) : Nat :=
  match m.spec.doubleTribute with
  | some f => if f.matches c then 2 else 1
  | none => 1

/-- 解放的怪兽合计算作几只 -/
def tributeTotal (c : Card) (ms : List Monster) : Nat :=
  (ms.map (·.tributeWeight c)).sum

/-- 上级召唤（盖放）卡 `c`（`level` 星）时解放的选择合法：编号从小到大、都在怪兽区里，解放的只数不超过要解放的数量
（`tributesFor`），算作的数量合计（`tributeTotal`）不少于它（ygopro 的 `field::select_tribute`：只数不超过 `max`，
`release_param` 的合计不少于 `min`），解放之后主要怪兽区放得下，
没有「不能为上级召唤而解放」的怪兽（`Monster.noTribute`）。没有算作 2 只的怪兽时就是「数量正好」 -/
def State.tributeOk (s : State) (c : Card) (level : Nat) (ts : List Nat) : Bool :=
  strictlyIncreasing ts && ts.all (· < s.me.monsters.length) && decide (ts.length ≤ tributesFor level) &&
    decide (tributesFor level ≤ tributeTotal c (pickIdxs ts s.me.monsters)) &&
    decide (mainCount (dropIdxs ts s.me.monsters) < maxMonsters) && (pickIdxs ts s.me.monsters).all (!·.noTribute)

/-- 「……的场合，这张卡可以不用解放作召唤」（`MonsterSpec.freeSummon`）现在可以吗：条件（`State.procCond`）成立，
主要怪兽区有空位。ygopro 的 `EFFECT_SUMMON_PROC` 的条件是 `minc==0 and c:IsLevelAbove(5) and
Duel.GetLocationCount(c:GetControler(),LOCATION_MZONE)>0` 再加上卡上写的条件（`State.procCond` 在这张卡还在手卡里时算，
「唯一的手卡」数它自己） -/
def State.freeSummonOk (s : State) (spec : MonsterSpec) : Bool :=
  match spec.freeSummon with
  | some k => s.procCond k && decide (mainCount s.me.monsters < maxMonsters)
  | none => false

/-- 手卡的怪兽 `spec` 「解放 1 只……就能上级召唤」的方法：它自己的（`MonsterSpec.oneTribute`），和自己场上表侧表示的
上级召唤力给的（`Aura.oneTribute`，盖放也可以） -/
def State.oneWays (s : State) (spec : MonsterSpec) : List OneTribute :=
  spec.oneTribute.toList ++ s.me.spellTraps.flatMap fun c =>
    if c.faceUp && !s.auraOff c then
      c.card.kind.auras.filterMap fun
        | .oneTribute f => some { f, set := true }
        | _ => none
    else []

/-- 解放 1 只就上级召唤（`pos = .attack`）、上级盖放（`pos = .faceDown`）7 星以上的怪兽 `spec`，解放 `ts` 合法吗：
正好 1 只自己场上的怪兽，解放之后主要怪兽区放得下，不是「不能为上级召唤而解放」的，有一种方法（`State.oneWays`）
条件成立、这只怪兽满足它的条件（里侧表示的也看原本的卡；盖放的话要那种方法也能盖放） -/
def State.oneTributeOk (s : State) (spec : MonsterSpec) (pos : Position) (ts : List Nat) : Bool :=
  match ts with
  | [t] =>
    match s.me.monsters[t]? with
    | some m =>
      decide (7 ≤ spec.level) && !m.noTribute && decide (mainCount (dropIdxs [t] s.me.monsters) < maxMonsters) &&
        (s.oneWays spec).any fun w => (pos == .attack || w.set) && s.procCond w.cond && w.f.matches m.seen
    | none => false
  | _ => false

/-- 通常召唤（`pos = .attack`）、盖放（`pos = .faceDown`）卡 `c`（怪兽 `spec`）时解放 `ts` 合法吗：上级召唤、上级盖放的解放
（`State.tributeOk`），解放 1 只就行的上级召唤（`State.oneTributeOk`），或者通常召唤「可以不用解放作召唤」的怪兽、不解放（`State.freeSummonOk`；盖放的话要
「可以不用解放作召唤·盖放」，`MonsterSpec.freeSet`：炮手龙）。
ygopro 的 `field::summon` 两种都可以的话让玩家选（`SELECT_OPTION`）；`EFFECT_SUMMON_PROC` 只管召唤，盖放是 `EFFECT_SET_PROC` -/
def State.summonOk (s : State) (c : Card) (spec : MonsterSpec) (pos : Position) (ts : List Nat) : Bool :=
  s.tributeOk c spec.level ts || ((pos == .attack || spec.freeSet) && ts.isEmpty && s.freeSummonOk spec) ||
    s.oneTributeOk spec pos ts

/-- 解放 `ts` 召唤时用的是怪兽 `spec` 自己写的「解放 1 只」的方法（`MonsterSpec.oneTribute`）的话，那个方法 -/
def State.ownWay (s : State) (spec : MonsterSpec) (ts : List Nat) : Option OneTribute :=
  spec.oneTribute.filter fun w =>
    !ts.isEmpty && s.procCond w.cond && (pickIdxs ts s.me.monsters).all fun m => w.f.matches m.seen

/-- 通常召唤、盖放（解放 `ts`）的怪兽 `m`（`spec` 是卡上写的）按解放的怪兽 `ms` 变成什么样：上级召唤（表侧表示）的话攻击力
变成解放的怪兽原本的攻击力……（`MonsterSpec.matMade`，看卡上写的）；用「解放 1 只」的方法 `w` 的话变成 `OneTribute.level` 星 -/
def MonsterSpec.bear (spec : MonsterSpec) (w : Option OneTribute) (ms : List Monster) (m : Monster) : Monster :=
  let y := if m.pos == .attack then spec.matMade.on (ms.map Monster.toCard) m else m
  match w.bind (·.level) with
  | some n => y.relevel (some (.to n)) true
  | none => y

/-- 通常召唤、盖放（解放 `ts`）的怪兽 `spec`「原本的攻击力变成……」的数值（`Monster.made`）：解放得够的话没有，
不用解放的方法的话是 `MonsterSpec.madeStat`（炮手龙），解放 1 只的方法（`State.ownWay`）的话是 `OneTribute.made` -/
def State.madeBy (s : State) (c : Card) (spec : MonsterSpec) (ts : List Nat) : Option (Nat × Nat) :=
  if s.tributeOk c spec.level ts then none
  else if ts.isEmpty then spec.madeStat
  else (s.ownWay spec ts).bind (·.made)

/-- 卡上写的通常召唤的限制：「不能通常召唤，可以盖放」（`MonsterSpec.setOnly`），解放的怪兽 `ms` 必须是这些种族
（`MonsterSpec.tributeRaces`）、这些属性（`MonsterSpec.tributeAttrs`；看场上的种族、属性，里侧表示的也看） -/
def MonsterSpec.normalOk (spec : MonsterSpec) (pos : Position) (ms : List Monster) : Bool :=
  (!spec.setOnly || pos != .attack) &&
    (spec.tributeRaces.isEmpty || ms.all fun m => spec.tributeRaces.contains m.spec.race) &&
    (spec.tributeAttrs.isEmpty || ms.all fun m => spec.tributeAttrs.contains m.spec.attr)

/-- 现在不能把卡 `c`（怪兽 `spec`）通常召唤吗（盖放可以）：「场上只能有 1 张」的同名怪兽已经在场上（`State.soleBars`），
「自己场上有……存在的场合不能通常召唤」的条件成立（`MonsterSpec.sumBars`） -/
def State.normalBars (s : State) (c : Card) (spec : MonsterSpec) (pos : Position) : Bool :=
  pos == .attack && (s.soleBars .mine c || spec.sumBars.any (·.holds s .mine))

/-- 从手卡通常召唤（`pos = .attack`）或盖放（`pos = .faceDown`）的怪兽 `c`（`spec` 是卡上写的），解放了 `ts`：不用解放召唤·
盖放的话记下原本的攻击力·守备力变成多少（`State.madeBy`），攻击力、等级按解放的怪兽、召唤的方法变（`MonsterSpec.bear`） -/
def State.newNormal (s : State) (c : Card) (spec : MonsterSpec) (ts : List Nat) (pos : Position) : Monster :=
  spec.bear (if s.tributeOk c spec.level ts then none else s.ownWay spec ts) (pickIdxs ts s.me.monsters)
    (Monster.doze
      { id := s.nextId, name := c.name, spec, series := c.series, pos, summoned := true,
        normalUp := pos == .attack, made := s.madeBy c spec ts,
        proven := pos == .attack && spec.provenBy (pickIdxs ts s.me.monsters),
        tribs := (pickIdxs ts s.me.monsters).length, advanced := !ts.isEmpty })

/-- 通常召唤（`pos = .attack`）或盖放（`pos = .faceDown`）第 `i` 张手卡，解放 `ts`（`State.summonOk`）。
这回合不能通常召唤、盖放的话（`Player.noNormal`）不能；不能召唤的话（`Player.noSummon`）只能盖放。
仪式怪兽（`MonsterSpec.ritual`）、「这张卡不能通常召唤」的怪兽（`MonsterSpec.nomi`）不能通常召唤、盖放，
卡上写的别的限制见 `MonsterSpec.normalOk`、`State.normalBars`。
通常召唤成功之后打开响应窗口（「通常召唤成功时」的效果，落穴）；盖放不是召唤，不打开
（解放的怪兽有效果诱发的话，打开窗口处理它们）。召唤、盖放的怪兽是 `State.newNormal` -/
def State.normalSummon (s : State) (i : Nat) (ts : List Nat) (pos : Position) : Option State :=
  if s.isMain && !s.me.normalSummoned && !s.me.noNormal && (pos == .faceDown || !s.me.noSummon) then
    match s.me.hand[i]? with
    | some c =>
      match c.kind with
      | .monster spec =>
        if !spec.ritual && !spec.nomi && (spec.normalOk pos (pickIdxs ts s.me.monsters) && !s.normalBars c spec pos) &&
            s.summonOk c spec pos ts then
          let tributes := pickIdxs ts s.me.monsters
          let s1 := s.modifyPlayer .mine fun p =>
            { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters,
                     normalSummoned := true, summonedUp := p.summonedUp || pos != .faceDown }
          -- 解放的怪兽送去墓地之后才召唤：它们「……时，可以……」的效果错过时点
          let s2 := (((s1.releaseWith (tributes.map Monster.id) true s.auraOff).toGrave .mine tributes false false)
            |>.detach (SetCard.attachedTo (tributes.map Monster.id))).mourn.missTiming
          let m := s.newNormal c spec ts pos
          let s3 := { s2.modifyPlayer .mine fun p => { p with monsters := p.monsters ++ [m] }
            with nextId := s.nextId + 1 }
          -- 「为上级召唤而解放时」的效果在召唤成功时诱发；盖放不诱发
          let fires := matFires .mine .tribute tributes m ++ m.fires .mine (.normalSummon (tributes.map Monster.toCard))
          some (if pos == .attack then
              if s3.negatable .normal spec.sureSummon then s.beginSummon s3 [s.nextId] .normal fires
              else (s3.addPending fires).summonSuccess s.nextId
            else if s3.hasPending then s3.openTriggers false else s3)
        else none
      | _ => none
    | none => none
  else none

/-! ## 同调、超量、连接召唤 -/

/-- 连接召唤的素材数合计能正好是 `n` 吗（`rs` 是各只素材的连接标记，不是连接怪兽的是 0）：
每只素材算 1 个，连接怪兽也可以算作和它的连接标记一样多的素材 -/
def linkSum : List Nat → Nat → Bool
  | [], n => n == 0
  | r :: rs, n => (decide (1 ≤ n) && linkSum rs (n - 1)) || (decide (2 ≤ r) && decide (r ≤ n) && linkSum rs (n - r))

/-- **叠放的超量召唤**（`MonsterSpec.over`）：用 1 只满足条件的怪兽（衍生物不行）作为素材。普通的超量召唤至少要 2 只素材，
所以只有 1 只素材的就是叠放的 -/
def MonsterSpec.overlays (spec : MonsterSpec) (ms : List Monster) : Bool :=
  match spec.over, ms with
  | some o, [m] => !m.token && o.f.matches .mine .mine m
  | _, _ => false

/-- 叠放的超量召唤「1 回合只能有 1 次」吗（`Over.once`） -/
def MonsterSpec.overOnce (spec : MonsterSpec) (ms : List Monster) : Bool := spec.overlays ms && spec.over.any (·.once)

/-- 用 `ms` 超量召唤 `c` 是叠放的话，条件成立吗：「1 回合 1 次」的这回合这个卡名还没有这样召唤过（`State.used`），
「主要阶段 2」的现在是主要阶段 2 -/
def State.overOk (s : State) (c : Card) (spec : MonsterSpec) (ms : List Monster) : Bool :=
  !(spec.overOnce ms && s.used.contains (.mine, c.name, .proc)) &&
    !(spec.overlays ms && spec.over.any (·.main2) && s.phase != .main2)

/-- 记下「1 回合只能有 1 次」的叠放的超量召唤 -/
def State.markOver (s : State) (c : Card) (spec : MonsterSpec) (ms : List Monster) : State :=
  if spec.overOnce ms then { s with used := (.mine, c.name, .proc) :: s.used } else s

/-- 调整：卡上写的（`MonsterSpec.tuner`），或者当作调整使用的（`Monster.tune`） -/
def Monster.tuner (m : Monster) : Bool := m.spec.tuner || m.tune

/-- 自己场上的怪兽 `ms` 可以作为额外卡组的怪兽 `spec`（召唤条件 `k`）的同调、超量、连接召唤的素材吗。
素材都要表侧表示。融合怪兽只能用融合魔法融合召唤。

* 同调：正好 1 只调整（满足 `tuner`），其余的是调整以外的怪兽（满足 `nonTuner`，至少 `least` 只，
  `more` 为假时正好 1 只），素材都有等级，等级合计等于同调怪兽的等级，没有「不能作为同调素材」的（`MonsterSpec.noSynchro`）；
* 超量：素材都有等级而且等级都是 `level`，都满足 `f`，数量是 `n`（`more` 为真时至少 `n`），衍生物不行；
  或者是叠放的（`MonsterSpec.overlays`）；
* 连接：素材都满足 `f`，数量是 `n`（`more` 为真时至少 `n`；连接怪兽算作多个素材也还是 1 只怪兽），
  素材数合计（`linkSum`）正好是连接标记。 -/
def ExtraKind.matsOk (k : ExtraKind) (spec : MonsterSpec) (ms : List Monster) : Bool :=
  ms.all Monster.faceUp &&
  match k with
  | .fusion _ => false
  | .synchro tuner nonTuner more least =>
    let others := ms.filter fun m => !m.tuner
    ms.all (·.spec.hasLevel) && (ms.filter Monster.tuner).length == 1 &&
      (ms.filter Monster.tuner).all (fun m => tuner.matches m.seen) &&
      others.all (fun m => nonTuner.matches m.seen) && decide (least ≤ others.length) &&
      (more || others.length == 1) && (ms.map Monster.level).sum == spec.level && ms.all (!·.spec.noSynchro)
  | .xyz _ level n more f =>
    (ms.all (fun m => !m.token && m.spec.hasLevel && m.level == level && f.matches m.seen) &&
      (if more then decide (n ≤ ms.length) else ms.length == n)) || spec.overlays ms
  | .link arrows n more f =>
    ms.all (fun m => f.matches m.seen) && (if more then decide (n ≤ ms.length) else ms.length == n) &&
      linkSum (ms.map (·.spec.linkRating)) arrows.length

/-- 用自己场上的怪兽 `ts` 作素材从额外卡组召唤（同调、超量、连接）的怪兽 `c`（`spec` 是卡上写的，`k` 是怎么召唤）：守备表示
（`d`）或者攻击表示，放到 `z`，攻击力按素材现在的原本攻击力变化（`MonsterSpec.matMade`；朱罗纪伶盗龙） -/
def State.newExtra (s : State) (c : Card) (spec : MonsterSpec) (k : ExtraKind) (d : Bool) (z : Zone) (ts : List Nat) :
    Monster :=
  spec.matMade.on ((pickIdxs ts s.me.monsters).map fun x => x.toCard.withAtk (s.origAtkOf .mine x))
    { id := s.nextId, name := c.name, spec, series := c.series, pos := if d then .defense else .attack,
      summoned := true, zone := z, sp := some .extra, xyzMats := k.layers (pickIdxs ts s.me.monsters) }

/-- 同调、超量、连接召唤额外卡组的第 `i` 张卡，素材是自己怪兽区的 `ts` 这几只怪兽（编号从小到大；`ExtraKind.matsOk`、
`Monster.lends`），
`d` 为真时表侧守备表示（连接怪兽总是攻击表示），放在 `z`：素材离场之后放得下（`placeOk`）。

只能在自己的主要阶段、开放状态下进行（规则上的特殊召唤，不使用连锁，每回合不限次数）；不能特殊召唤这张卡的话
（`State.maySpecial`：誓约、场上的封锁，看素材离场之前的场面）不能。
同调、连接召唤的素材送去墓地（「从场上送去墓地时」的效果诱发；之后才召唤，所以「……时，可以……」的效果错过时点；
「作为同调（连接）素材送去墓地时」的效果在召唤成功时诱发，`ExtraKind.matFires`、`State.matNews`）；
超量召唤的素材放在超量怪兽下面（`Monster.layers`），不送去墓地；叠放在超量怪兽上面的话（`MonsterSpec.over`），
那只怪兽的超量素材也变成新的怪兽的，条件见 `State.overOk`。连着素材的卡（装备卡……）送去墓地。
召唤成功之后打开响应窗口（`Event.special`）。 -/
def State.extraSummon (s : State) (i : Nat) (ts : List Nat) (d : Bool) (z : Zone) : Option State :=
  if s.isMain then
    match s.me.extra[i]? with
    | some c =>
      match c.kind with
      | .monster spec =>
        match spec.extra with
        | some k =>
          let mats := pickIdxs ts s.me.monsters
          if strictlyIncreasing ts && ts.all (· < s.me.monsters.length) &&
              (k.matsOk spec mats && mats.all (·.lends k c mats)) &&
              !(d && spec.isLink) && placeOk .mine (dropIdxs ts s.me.monsters) s.opp.monsters spec.isLink true z &&
              (s.maySpecial .mine c k.spHow && s.overOk c spec mats) then
            let s1 := (s.markOver c spec mats).modifyPlayer .mine fun p =>
              { p with extra := p.extra.eraseIdx i, monsters := dropIdxs ts p.monsters }
            let s2 := match k with
              | .xyz .. =>
                (s1.releaseWith (mats.map Monster.id) true s.auraOff).detach (SetCard.attachedTo (mats.map Monster.id))
              | _ => (((s1.releaseWith (mats.map Monster.id) true s.auraOff).toGrave .mine mats false false .material
                ).detach (SetCard.attachedTo (mats.map Monster.id))).mourn.missTiming
            let m := s.newExtra c spec k d z ts
            let s3 : State := { s2.modifyPlayer .mine fun p =>
                { p with monsters := p.monsters ++ [m], specials := p.specials ++ [⟨m.toCard, k.spHow⟩] }
              with nextId := s.nextId + 1 }
            let s3 := s3.notice (s3.matNews k.matFor mats m)
            let fires := k.matFires mats m ++ m.fires .mine (.specialSummon k.spHow)
            some (if s3.negatable (.special []) then
                s.beginSummon s3 [s.nextId] (.special [⟨m.toCard, k.spHow⟩] (spec.overOnce mats)) fires
              else (s3.addPending fires).openWindow (.special s.nextId))
          else none
        | none => none
      | _ => none
    | none => none
  else none

/-! ## 灵摆召唤 -/

/-- 灵摆区的卡：魔法与陷阱区里表侧表示的灵摆怪兽卡 -/
def Player.pzone (p : Player) : List Card :=
  (p.spellTraps.filter fun c => c.faceUp && c.card.isPendulum).map SetCard.card

/-- 灵摆召唤能召唤的等级的范围（不含两端）：灵摆区正好有两张卡时，两张卡的刻度的较小者和较大者 -/
def Player.pendRange (p : Player) : Option (Nat × Nat) :=
  match p.pzone with
  | [a, b] => some (min a.scale b.scale, max a.scale b.scale)
  | _ => none

/-- 卡 `c` 能用刻度 `lo`、`hi` 灵摆召唤吗：主卡组的怪兽卡（额外卡组的融合、同调、超量、连接怪兽不行），
不是「不能特殊召唤」的，仪式怪兽和「这张卡不能通常召唤」的怪兽要正规召唤过（ygopro 的 `EFFECT_REVIVE_LIMIT`），
等级比 `lo` 大、比 `hi` 小 -/
def Card.pendOk (c : Card) (lo hi : Nat) : Bool :=
  match c.kind with
  | .monster spec => spec.extra.isNone && !spec.noSpecial && (!(spec.ritual || spec.nomi) || c.proper) &&
    decide (lo < spec.level) && decide (spec.level < hi)
  | _ => false

/-- 灵摆召唤的一只怪兽：卡 `c`，`d` 为真时表侧守备表示，放在 `z`，编号 `id`，从 `o` 特殊召唤 -/
def Card.pendMonster (c : Card) (d : Bool) (z : Zone) (id : Nat) (o : Birth := .hand) : Monster :=
  { c.toMonster (if d then .defense else .attack) z with id, summoned := true, sp := some o }

/-- 灵摆召唤的这些怪兽（卡、是否守备表示、位置），编号从 `id` 开始，从 `o` 特殊召唤 -/
def Card.pendMonsters (l : List (Card × Bool × Zone)) (id : Nat) (o : Birth := .hand) : List Monster :=
  match l with
  | [] => []
  | (c, d, z) :: rest => c.pendMonster d z id o :: Card.pendMonsters rest (id + 1) o

/-- 从额外卡组灵摆召唤的那一只（`up = some (j, d, z)`）：额外卡组里表侧表示的第 `j` 张卡，能用刻度 `lo`、`hi`
灵摆召唤，这回合还能灵摆召唤它，放在额外怪兽区或者连接标记指着的一格（`placeOk`，和连接怪兽一样），
`d` 为真时守备表示。合法的话返回 `[(卡, d, z)]`；`up = none` 时返回 `[]` -/
def State.pendExtra (s : State) (lo hi : Nat) : Option (Nat × Bool × Zone) → Option (List (Card × Bool × Zone))
  | none => some []
  | some (j, d, z) =>
    match s.me.extraUp[j]? with
    | some c =>
      if c.isPendulum && c.pendOk lo hi && s.maySpecial .mine c (.pendulum true) &&
          placeOk .mine s.me.monsters s.opp.monsters true true z then some [(c, d, z)]
      else none
    | none => none

/-- **灵摆召唤**：自己的第 `hs` 这几张手卡（编号从小到大，各自为真时表侧守备表示），和额外卡组里表侧表示的
灵摆怪兽（`up`，见 `State.pendExtra`），合计至少 1 只，同时特殊召唤。

只能在自己的主要阶段、开放状态下进行（规则上的特殊召唤，不使用连锁），每回合一次（`Player.pendSummoned`）；
灵摆区要正好有两张卡（`Player.pendRange`），召唤的怪兽的等级要在两张卡的刻度之间（不含两端，`Card.pendOk`）；
不能特殊召唤的怪兽（`State.maySpecial`，方法是 `.pendulum`）不行。手卡的怪兽放在主要怪兽区（`.main`），
都放得下才行。召唤成功之后打开响应窗口（`Event.special`，第一只的编号）。 -/
def State.pendulum (s : State) (hs : List (Nat × Bool)) (up : Option (Nat × Bool × Zone)) : Option State :=
  match s.me.pendRange with
  | none => none
  | some (lo, hi) =>
    match s.pendExtra lo hi up with
    | none => none
    | some ex =>
      let idxs := hs.map Prod.fst
      let cs := pickIdxs idxs s.me.hand
      let exMs := Card.pendMonsters ex s.nextId .extra
      let handMs := Card.pendMonsters ((cs.zip (hs.map Prod.snd)).map fun x => (x.1, x.2, Zone.main)) (s.nextId + ex.length)
      if s.isMain && !s.me.pendSummoned && strictlyIncreasing idxs && idxs.all (· < s.me.hand.length) &&
          cs.all (fun c => c.pendOk lo hi && s.maySpecial .mine c (.pendulum false)) && !(hs.isEmpty && up.isNone) &&
          decide (mainCount (s.me.monsters ++ exMs) + hs.length ≤ maxMonsters) then
        let t := { s.modifyPlayer .mine fun p =>
            { p with hand := dropIdxs idxs p.hand, extraUp := (up.map fun u => p.extraUp.eraseIdx u.1).getD p.extraUp,
                     monsters := p.monsters ++ exMs ++ handMs, pendSummoned := true,
                     specials := p.specials ++ exMs.map (fun m => ⟨m.toCard, .pendulum true⟩) ++
                       handMs.map (fun m => ⟨m.toCard, .pendulum false⟩) }
          with nextId := s.nextId + ex.length + hs.length }
        some (if t.negatable (.special []) then
            s.beginSummon t ((exMs ++ handMs).map Monster.id) (.special (exMs.map (fun m => ⟨m.toCard, .pendulum true⟩) ++
              handMs.map (fun m => ⟨m.toCard, .pendulum false⟩)))
              ((exMs ++ handMs).flatMap (·.fires .mine (.specialSummon (.pendulum false))))
          else (t.addPending ((exMs ++ handMs).flatMap
            (·.fires .mine (.specialSummon (.pendulum false))))).openWindow (.special s.nextId))
      else none

/-! ## 召唤规则的特殊召唤 -/

/-- 表示形式（`d` 为真时表侧守备表示）符合 `Proc.pos` 的限制吗 -/
def Proc.posOk (p : Proc) (d : Bool) : Bool :=
  match p.pos with
  | some .attack => !d
  | some .defense => d
  | _ => true

/-- 手卡或者墓地的第 `i` 张卡先拿开：选代价时不算这张卡 -/
def Player.without (p : Player) (g : Bool) (i : Nat) : Player :=
  if g then { p with grave := p.grave.eraseIdx i } else { p with hand := p.hand.eraseIdx i }

/-- 代价的选择合法、召唤的怪兽放得下吗（`p` 是这张卡离开手卡之后的自己）：没有代价时 `cs = []`；
丢弃的话是 1 张手卡；解放的话是自己场上 1 只满足条件的怪兽（里侧表示的也行），解放之后主要怪兽区要放得下；
把对方的魔法·陷阱卡送去墓地的话是对方场上 1 张表侧表示的（灵摆区的卡不可以）；
从墓地除外的话是自己墓地的几张卡，和条件一一对上（`CardFilter.cover`）；和发动的代价一样支付（`ProcCost.pay`）的话
那个代价合法（`Cost.ok`），选的卡和条件一一对上，作为代价的怪兽离场之后（`Cost.off`）放得下 -/
def State.procCostOk (s : State) (p : Player) : ProcCost → List Nat → Bool
  | .none, [] => decide (mainCount s.me.monsters < maxMonsters)
  | .discard, [j] => decide (j < p.hand.length) && decide (mainCount s.me.monsters < maxMonsters)
  | .tribute f, [j] =>
    match s.me.monsters[j]? with
    | some m =>
      f.matches m.seen && !m.noRelease && decide (mainCount (dropIdxs [j] s.me.monsters) < maxMonsters)
    | none => false
  | .send f, [j] =>
    match s.opp.spellTraps[j]? with
    | some c => c.faceUp && f.matches c.card && !c.card.isMonster && decide (mainCount s.me.monsters < maxMonsters)
    | none => false
  | .banish fs, cs =>
    strictlyIncreasing cs && cs.length == fs.length && cs.all (· < s.me.grave.length) &&
      CardFilter.cover fs ((pickIdxs cs s.me.grave).map Card.lying) && decide (mainCount s.me.monsters < maxMonsters)
  | .pay c fs, cs => c.ok p cs && (fs.isEmpty || CardFilter.cover fs (c.chosen cs p)) &&
      decide (mainCount (dropIdxs (c.off cs) p.monsters) < maxMonsters)
  | _, _ => false

/-- 支付召唤规则的特殊召唤的代价 `cs`（这张卡离开手卡之后）：丢弃的手卡送去墓地（「被丢弃时」的效果诱发）；
解放的怪兽送去墓地；对方的魔法·陷阱卡送去墓地（不是破坏）；墓地的卡除外；和发动的代价一样支付（`Cost.pay`、
`State.payTributes`：从手卡、卡组送去墓地的卡的「被送去墓地的场合」的效果也诱发，`State.spilled`）。之后才召唤，
所以诱发的「……时，可以……」的效果错过时点（`State.missTiming`） -/
def State.payProc (s : State) (c : ProcCost) (cs : List Nat) : State :=
  match c with
  | .none => s
  | .discard => (((s.modifyPlayer .mine fun q =>
      { q with hand := dropIdxs cs q.hand, grave := q.grave ++ pickIdxs cs q.hand }).addPending
      (discardFires .mine false false (pickIdxs cs s.me.hand))).missTiming).notice
      [.fell none ((pickIdxs cs s.me.hand).map fun c =>
        { who := .mine, side := .mine, card := c, «from» := .hand, why := .sent, missed := true })]
  | .tribute _ => (s.payCost .mine 0 id cs).missTiming
  | .send _ => (s.removeSpellTraps .opp
      (fun x => (pickIdxs cs s.opp.spellTraps).any (·.id == x.id)) false true).mourn.missTiming
  | .banish _ =>
    let t := s.modifyPlayer .mine fun q =>
      { q with grave := dropIdxs cs q.grave, banished := q.banished ++ pickIdxs cs q.grave }
    t.notice (if t.unburied then [] else [.fell none (t.exiled s .mine .sent true)])
  | .pay c _ =>
    let t := (((s.modifyPlayer .mine (c.pay cs)).payTributes .mine c cs).addPending
      (discardFires .mine false false (c.discarded cs s.me))).missTiming
    t.notice (if t.unburied then [] else [.fell none (t.spilled s .mine .sent true false ++ t.strayed s .sent true)])

/-- 召唤规则的特殊召唤的代价选的卡（`p` 是这张卡离开手卡之后的自己）：只看和发动的代价一样支付的（`ProcCost.pay`） -/
def ProcCost.chosen (c : ProcCost) (cs : List Nat) (p : Player) : List Card :=
  match c with
  | .pay c _ => c.chosen cs p
  | _ => []

/-- 从 `o` 的召唤规则的特殊召唤记作哪种方法：从额外卡组的是接触融合 -/
def Birth.procHow : Birth → SpHow
  | .extra => .contact
  | _ => .proc

/-- **召唤规则的特殊召唤**（`Action.proc`）：把第 `i` 张手卡（有 `MonsterSpec.proc` 的怪兽）特殊召唤到主要怪兽区，
`d` 为真时表侧守备表示，代价是 `cs`（`State.procCostOk`）。`o` 不是 `hand` 的话，这张卡是刚从那里拿过来的
（`Player.fetch`、`State.procFrom`），看 `MonsterSpec.far`（`MonsterSpec.procAt`）。

只能在自己的主要阶段、开放状态下进行（规则上的特殊召唤，不使用连锁，不能被连锁），条件（`State.procCond`）要成立；
每回合不限次数，`Proc.once` 的话这个卡名的这种特殊召唤 1 回合 1 次（`State.used`）；这回合不能特殊召唤这张卡的话
（`State.maySpecial`，方法是 `.proc`）不能。作为代价丢弃的手卡送去墓地（「被丢弃时」的效果诱发）；解放的怪兽送去墓地（连着它的卡也送去墓地，
它的效果诱发；之后才召唤，所以「……时，可以……」的效果错过时点）；把对方的魔法·陷阱卡送去墓地的话那张卡离场（不是破坏）；
作为代价的墓地的卡除外。「之后这回合自己不能……」（`Proc.oath`）的记下来（支付代价的时候，这次召唤不看它）。
召唤出来的怪兽的攻击力、等级按作为代价的卡变（`Proc.made`、`ProcMade.on`）。召唤成功之后打开响应窗口（`Event.special`）。 -/
def State.procSummon (s : State) (i : Nat) (d : Bool) (cs : List Nat) (o : Birth := .hand) : Option State :=
  match s.me.hand[i]? with
  | some c =>
    match c.kind with
    | .monster spec =>
      match spec.procAt o with
      | some p =>
        if s.isMain && s.procCond p.cond && p.posOk d && s.procCostOk (s.me.without false i) p.cost cs &&
            s.maySpecial .mine c o.procHow && !(p.once && s.used.contains (.mine, c.name, .proc)) then
          let s1 := { s.modifyPlayer .mine (fun q => { q with hand := q.hand.eraseIdx i }.swearOath p.oath) with
                      used := if p.once then (.mine, c.name, .proc) :: s.used else s.used }
          let s2 := s1.payProc p.cost cs
          let m := p.made.on (p.cost.chosen cs (s.me.without false i))
            { c.pendMonster d .main s.nextId o with made := spec.madeStat, byProc := true }
          let s3 := { s2.modifyPlayer .mine fun q =>
              { q with monsters := q.monsters ++ [m], specials := q.specials ++ [⟨m.toCard, o.procHow⟩] }
            with nextId := s.nextId + 1 }
          some (if s3.negatable (.special []) then
              s.beginSummon s3 [s.nextId] (.special [⟨m.toCard, o.procHow⟩]) (m.fires .mine (.specialSummon o.procHow))
            else (s3.addPending (m.fires .mine (.specialSummon o.procHow))).openWindow (.special s.nextId))
        else none
      | none => none
    | _ => none
  | none => none

/-- 不从手卡的召唤规则的特殊召唤（`MonsterSpec.far`）先把 `o`（卡组、墓地、额外卡组）的第 `i` 张卡拿到手卡最后，再和
从手卡的一样召唤。从墓地的要用掉 1 次 `Player.effectsLeft`，效果被无效的卡（`Card.dull`）不行 -/
def Player.fetch (p : Player) (o : Birth) (i : Nat) : Option Player :=
  match o with
  | .deck => p.deck[i]?.map fun c => { p with deck := p.deck.eraseIdx i, hand := p.hand ++ [c] }
  | .extra => p.extra[i]?.map fun c => { p with extra := p.extra.eraseIdx i, hand := p.hand ++ [c] }
  | .grave => (p.grave[i]?.filter fun c => c.dull.isNone && p.effectsLeft != 0).map fun c =>
      { p with grave := p.grave.eraseIdx i, hand := p.hand ++ [c.reset], effectsLeft := p.effectsLeft - 1 }
  | _ => none

/-- 从 `o` 的第 `i` 张卡的召唤规则的特殊召唤（`Action.proc`）：手卡的见 `State.procSummon`，别的先拿到手卡最后
（`Player.fetch`），再这样召唤那一张。凭依装着-奥丝（卡组）、狱火机·亚得米勒（墓地）、大地新宇侠（额外卡组） -/
def State.procFrom (s : State) (i : Nat) (d : Bool) (cs : List Nat) (o : Birth) : Option State :=
  match o with
  | .hand => s.procSummon i d cs
  | o => (s.me.fetch o i).bind fun p => ({ s with me := p } : State).procSummon s.me.hand.length d cs o

/-- **把灵摆怪兽卡发动到灵摆区**（`Action.scale`）：自己的第 `i` 张手卡是灵摆怪兽卡，在自己的主要阶段、
开放状态下（见 `State.stepMain`），灵摆区（`Player.pzone`）不到两张，这回合能发动这个卡名的卡（`Player.locked`）
的话，当作魔法卡发动：卡离开手卡，加入连锁（咒文速度 1，没有效果，`Effect.nothing`），打开响应窗口，
优先权交给对手（「魔法卡发动时」的卡可以连锁）。结算之后这张卡表侧表示放在魔法与陷阱区（`State.settle`），
就是在灵摆区了；发动被无效的话被破坏，送去墓地（不加入额外卡组：`State.skipLink`） -/
def State.activateScale (s : State) (i : Nat) : Option State :=
  match s.me.hand[i]? with
  | some c =>
    if s.isMain && c.isPendulum && decide (s.me.pzone.length < 2) &&
        !(s.me.locked.contains c.name || s.gagged .mine (.spell false)) then
      let link : Link := { who := .mine, card := some c, effect := .nothing, speed := 1, isTrap := false,
                           ref := none }
      some { s.modifyPlayer .mine (fun p => { p with hand := p.hand.eraseIdx i }) with
             chain := link :: s.chain, window := some .activation, priority := .opp, passes := 0 }
    else none
  | none => none

/-! ## 改变表示形式 -/

def Position.flip : Position → Position
  | .attack => .defense
  | .defense => .attack
  | .faceDown => .attack

/-- 手动改变表示形式之后的样子：记下改变过表示形式（`Monster.posChanged`），里侧表示的话记下反转召唤（`Monster.flipUp`） -/
def Monster.flipped (m : Monster) : Monster :=
  { m with pos := m.pos.flip, posChanged := true, flipUp := m.flipUp || m.pos == .faceDown }

/-- 改变自己第 `i` 只怪兽的表示形式：攻击 ↔ 守备，里侧守备表示的翻成攻击表示（反转召唤，打开响应窗口）。
只能在主要阶段；这回合召唤、盖放、特殊召唤的怪兽，已经改变过表示形式的怪兽，攻击过的怪兽，
连接怪兽（总是攻击表示）都不行；这回合不能反转召唤的话（`Player.noSummon`）、「场上只能有 1 张」的同名怪兽已经在场上的话
（`State.soleBars`）里侧表示的怪兽不行。 -/
def State.changePosition (s : State) (i : Nat) : Option State :=
  match s.me.monsters[i]? with
  | some m =>
    if s.isMain && !m.summoned && !m.posChanged && m.attacks == 0 && !s.positionLocked m && !m.spec.isLink &&
        (m.pos != .faceDown || !(s.me.noSummon || s.soleBars .mine m.toCard)) then
      let s1 := s.modifyPlayer .mine fun p =>
        { p with monsters := updateAt Monster.flipped p.monsters i, summonedUp := p.summonedUp || m.pos == .faceDown }
      some (if m.pos == .faceDown then
          if s1.negatable .flip then s.beginSummon s1 [m.id] .flip (m.fires .mine .flipSummon)
          else (s1.addPending (m.fires .mine .flipSummon)).openWindow (.summoned m.id true)
        else s1)
    else none
  | none => none

/-! ## 二重怪兽的再度召唤 -/

/-- 再度召唤的二重怪兽：变成再度召唤的状态（`Monster.wake`），当作这回合通常召唤的怪兽
（ygopro 的 `STATUS_SUMMON_TURN`、`STATUS_CANNOT_CHANGE_FORM`：不能手动改变表示形式）；表示形式不变 -/
def Monster.again (m : Monster) : Monster := { m.wake with summoned := true, normalUp := true, tribs := 0 }

/-- **再度召唤**（`Action.again`）：把自己场上表侧表示、还没有再度召唤的第 `i` 只二重怪兽（`Monster.asleep`）再 1 次通常召唤。
用掉这回合的通常召唤，不用解放；和通常召唤一样（`State.normalSummon`）这回合不能通常召唤、不能召唤的话不行，
对方能无效通常召唤的话打开召唤之际的窗口（`SumKind.again`），成功的话打开召唤成功的响应窗口（落穴、「召唤成功时」的效果）。
ygopro 的 `field::summon`（`is_gemini_summoning`） -/
def State.again (s : State) (i : Nat) : Option State :=
  match s.me.monsters[i]? with
  | some m =>
    if s.isMain && !s.me.normalSummoned && !s.me.noNormal && !s.me.noSummon && m.asleep && m.faceUp then
      let s1 := s.modifyPlayer .mine fun p =>
        { p with monsters := updateAt Monster.again p.monsters i, normalSummoned := true, summonedUp := true }
      let fires := m.again.fires .mine (.normalSummon [])
      some (if s1.negatable .again m.again.spec.sureSummon then s.beginSummon s1 [m.id] .again fires
        else (s1.addPending fires).summonSuccess m.id)
    else none
  | none => none

/-! ## 宣言攻击 -/

/-- 自己第 `i` 只怪兽攻击对方第 `t` 只怪兽（`none` 是直接攻击）。
只能在战斗阶段；攻击的怪兽必须是表侧攻击表示，攻击次数允许这次攻击（`State.strikeAt`；第 3 次以后的攻击要用掉
`Player.effectsLeft`）；不能被「不能宣言攻击」的效果限制（`State.attackBlocked`、`State.crowded`）。
对方场上有怪兽时，只有能直接攻击的怪兽（`State.canDirect`）才能直接攻击；「不能选择为攻击对象」的怪兽（`State.screened`）不能被攻击，
但也算对方场上的怪兽（`State.aimAt`）。宣言之后记下最后宣言攻击的怪兽和攻击对象（`State.lastAttacker`、`State.lastTarget`），打开响应窗口，伤害计算在之后进行。 -/
def State.attack (s : State) (i : Nat) (t : Option Nat) : Option State :=
  if s.phase == .battle && !s.me.cannotAttack then
    match s.me.monsters[i]? with
    | some a =>
      if a.pos == .attack && (a.attacks < 2 || s.me.effectsLeft != 0) && !s.attackBlocked .mine a && !s.crowded a then
        match s.strikeAt a t with
        | some tgt =>
          let s1 := s.modifyPlayer .mine (·.declare i a.attacks)
          some ({ s1 with battle := some { attacker := a.id, target := tgt, foes := s.foeIds,
                                           chained := s.encore == some a.id },
                          lastAttacker := some a.id, lastTarget := tgt, hits := s.slights a tgt ++ s.struck,
                          encore := none,
                          mutes := s.wieldGags a.id .mine ++ s.wieldGags a.id .opp }.openWindow .attackDeclared)
        | none => none
      else none
    | none => none
  else none

/-- **重新选择攻击对象**（窗口 `Event.replay`）：第 `i` 只怪兽是攻击的怪兽，改成攻击对方第 `t` 只怪兽（`none` 是直接攻击；
原来的攻击对象也可以，`State.reaim`）。不算新的攻击宣言：攻击次数不变，之后的窗口是 `Event.replayed` -/
def State.reattack (s : State) (i : Nat) (t : Option Nat) : Option State :=
  match s.battle, s.me.monsters[i]? with
  | some b, some a =>
    if s.phase == .battle && a.id == b.attacker then
      match s.reaim a t with
      | some tgt =>
        some ({ s with battle := some { b with target := tgt, foes := s.foeIds, rolled := false, forced := false,
                                               moved := false, turns := b.turns + 1 },
                       lastTarget := tgt, hits := s.slights a tgt ++ s.hits }.openWindow (.replayed (b.turns + 1)))
      | none => none
    else none
  | _, _ => none

/-- 有「可以攻击的场合必须作出攻击」（`MonsterSpec.mustAttack`）的怪兽现在还能攻击吗：能的话不能结束战斗阶段
（ygopro 的 `to_m2`、`to_ep`） -/
def State.mustAttack (s : State) : Bool :=
  (List.range s.me.monsters.length).any fun i =>
    (s.me.monsters[i]?).any (·.mustAttack) &&
      (none :: (List.range s.opp.monsters.length).map some).any fun t => (s.attack i t).isSome

/-! ## 怪兽的效果的代价 -/

/-- 作为代价离场的怪兽离场的原因：解放，（`send`）送去墓地，或者（`ban`）除外 -/
def IgnCost.why : IgnCost → Gone
  | .self _ true | .pair _ true => .exiled
  | .pick k => k.how.gone
  | .tribute _ _ true | .self true => .sent
  | _ => .released

/-- 动作里选的代价 `ts` 中解放的怪兽：代价是取除超量素材、丢弃手卡（或者放回卡组）、支付基本分的话没有；
从手卡、场上、卡组里选的（`IgnCost.pick`）是其中场上的怪兽（回到手卡的见 `IgnCost.backIds`） -/
def IgnCost.tributeIdxs : IgnCost → List Nat → List Nat
  | .pick k, ts => if k.how.goes then [] else picksIn 0 ts
  | .detach _, _ | .discard .., _ | .payLP _, _ | .bottom .., _ | .banish .., _ => []
  | _, ts => ts

/-- 动作里选的代价 `ts` 中自己场上的魔法·陷阱卡（`IgnCost.pick`） -/
def IgnCost.setIdxs : IgnCost → List Nat → List Nat
  | .pick k, ts => if k.how.goes then [] else picksIn 1 ts
  | _, _ => []

/-- 动作里选的代价 `ts` 中回到手卡的自己场上的卡的编号（`PickCost.backIds`） -/
def IgnCost.backIds (c : IgnCost) (ts : List Nat) (p : Player) : List Nat :=
  match c with
  | .pick k => k.backIds ts p
  | _ => []

/-- 起动效果的代价里回到手卡、卡组的卡回到哪里（`PickHow.home`） -/
def IgnCost.home : IgnCost → Home
  | .pick k => k.how.home
  | _ => .hand

/-- 动作里选的代价 `ts` 中取除的超量素材：代价是取除超量素材的话就是 `ts`，否则没有 -/
def IgnCost.detachIdxs : IgnCost → List Nat → List Nat
  | .detach _, ts => ts
  | _, _ => []

/-- 取除怪兽 `m` 的第 `ds` 个超量素材作为 `n` 个超量素材的代价合法吗：编号从小到大，都是有的素材，正好 `n` 个 -/
def Monster.detachOk (m : Monster) (n : Nat) (ds : List Nat) : Bool :=
  strictlyIncreasing ds && ds.all (· < m.xyzMats.length) && ds.length == n

/-- 起动效果的代价里丢弃手卡（或者放回卡组）、支付基本分的部分，当作魔法陷阱卡的代价（`Cost.discard`、`Cost.bottom`、
`Cost.payLP`；`Cost.pick` 里手卡、卡组的部分）；没有的话是 `Cost.none` -/
def IgnCost.handCost : IgnCost → Cost
  | .discard n f => .discard n f
  | .payLP n => .payLP n
  | .bottom n f top => .bottom n f top
  | .banish n f => .banishGY n f 0
  | .pick k => .pick k
  | _ => .none

/-- `who` 一方发动第 `i` 只怪兽的起动效果（诱发即时效果），代价是 `c`，解放 `ts`（或者取除第 `ts` 个超量素材、
丢弃第 `ts` 张手卡）合法吗。「这张卡和另外 1 只……」（`IgnCost.pair`）的 `ts` 里也有这张卡（编号从小到大） -/
def State.ignTributesOk (s : State) (i : Nat) (c : IgnCost) (ts : List Nat) (who : Side := .mine) : Bool :=
  match c with
  | .none => ts.isEmpty
  | .self send ban => ts == [i] && ((s.player who).monsters[i]?).all fun m => ban || m.payable send
  | .pair f ban =>
    strictlyIncreasing ts && ts.all (· < (s.player who).monsters.length) && ts.length == 2 && ts.contains i &&
      (pickIdxs ts (s.player who).monsters).all (fun m => ban || m.payable) &&
      (pickIdxs (ts.filter (· != i)) (s.player who).monsters).all (f.matches who who)
  | .tribute n f send =>
    strictlyIncreasing ts && ts.all (· < (s.player who).monsters.length) && ts.length == n && decide (n ≤ 2) &&
      ((pickIdxs ts (s.player who).monsters).all fun m => f.matches who who m && m.payable send) &&
      !(f.others && ts.contains i)
  | .detach n =>
    match (s.player who).monsters[i]? with
    | some m => m.detachOk n ts
    | none => false
  | .discard n f => (Cost.discard n f).ok (s.player who) ts
  | .payLP n => (Cost.payLP n).ok (s.player who) ts
  | .bottom n f top => (Cost.bottom n f top).ok (s.player who) ts
  | .banish n f => (Cost.banishGY n f 0).ok (s.player who) ts
  | .pick k => (Cost.pick k).ok (s.player who) ts && !(k.others && ts.contains (4 * i))

/-- 作为怪兽的效果的代价，`who` 的编号是 `ids` 的魔法·陷阱卡离场（`IgnCost.setIdxs`；和 `State.payPick` 一样，不是破坏） -/
def State.dropSets (s : State) (who : Side) (ids : List Nat) (ban : Bool) : State :=
  if ids.isEmpty then s else (s.removeSpellTraps who (fun x => ids.contains x.id) ban true).mourn

/-- `who` 一方发动第 `i` 只怪兽的效果、支付代价 `c`（解放 `ts`，或者取除第 `ts` 个超量素材，或者丢弃第 `ts` 张手卡）
之后的局面：用掉 `n` 次 `Player.effectsLeft`；丢弃的手卡送去墓地（`Cost.pay`；它们「被丢弃时」的效果由 `State.ignite`、
`State.quickEffect` 放到连锁的这一环上），这只怪兽变成 `use`（用掉「1 回合 1 次」这些），
取除的超量素材送去持有者的墓地，解放的怪兽送去墓地（连着它们的卡也送去墓地，活死人的呼声、六芒星之咒缚留在场上），
最后是选的魔法·陷阱卡（`State.dropSets`）。
解放的怪兽诱发的效果在 `pending` 里（之后再放到连锁的这一环上）。回到手卡的卡见 `State.payAct` -/
def State.payOut (s : State) (who : Side) (i n : Nat) (use : Monster → Monster) (c : IgnCost) (ts : List Nat) :
    State :=
  ((((s.modifyPlayer who (·.spend n)).modifyPlayer who (c.handCost.pay ts)).detachMats who i (c.detachIdxs ts)).payCost
    who i use (c.tributeIdxs ts) c.why).dropSets who
      ((pickIdxs (c.setIdxs ts) (s.player who).spellTraps).map (·.id)) (c.why == .exiled)

/-- `who` 一方发动第 `i` 只怪兽的效果、支付代价 `c` 之后的局面（`State.payOut`），作为代价回到手卡的卡
（`IgnCost.backIds`）最后回到手卡（`State.payBack`） -/
def State.payAct (s : State) (who : Side) (i n : Nat) (use : Monster → Monster) (c : IgnCost) (ts : List Nat) :
    State :=
  (s.payOut who i n use c ts).payBack who (c.backIds ts (s.player who)) c.home

/-- 来源是 `x` 的效果 `e` 现在有可以选的对象吗，`t` 是打算选的对象：选怪兽的话，双方场上要有一只能成为对象、
也满足效果的条件的怪兽（不一定是打算选的那只）；选别的卡、没有对象的效果不看 -/
def State.canAim (s : State) (x : Source) (e : Effect) : Option Target → Bool
  | some (.monster ..) => [Side.mine, .opp].any fun side =>
      (List.range (s.player side).monsters.length).any fun i =>
        s.aimOk x e (some (.monster side i)) && (s.refFor x.who e (some (.monster side i))).isSome
  | _ => true

/-- 怪兽的效果支付代价之后（局面 `after`）选的对象 `t` 能成为效果 `e` 的对象（`State.aimOk`）。
代价是取除超量素材的（`det`），支付代价之前（局面 `s`）就要有可以选的对象（`State.canAim`；ygopro 的 `target`
在 `chk==0` 时）：超量遮护罩在场，只有一个素材的机装天使 引擎天兵不能取除它再以自己为对象。
以墓地的卡、除外状态的卡为对象的效果也一样（`State.costFirstOk`）：创世之预言者的墓地里没有 7 星以上的怪兽的话，
不能丢弃一只 7 星的怪兽再以它为对象；本来就有一只的话，可以改选丢弃的那一只 -/
def State.aimPaid (s after : State) (det : Bool) (x : Source) (e : Effect) (t : Option Target) : Bool :=
  after.aimOk x e t && (!det || s.canAim x e t) && s.costFirstOk x.who e

/-- 解放的选法：不解放，解放 1 只，或者解放 2 只（编号从小到大），编号都小于 `n` -/
def tributeChoices (n : Nat) : List (List Nat) :=
  [] :: ((List.range n).map fun a => [a]) ++
    (List.range n).flatMap fun a => ((List.range n).filter (a < ·)).map fun b => [a, b]

/-- 从手卡、场上、卡组里选代价（`Cost.pick`）的所有选法：能选的编号（`PickCost.okAt`）里每一组 `n` 个
（`PickCost.more` 的话任意个），张数对的（`PickCost.lenOk`） -/
def PickCost.choices (k : PickCost) (p : Player) : List (List Nat) :=
  let l := (List.range (4 * (p.monsters.length + p.spellTraps.length + p.hand.length + p.deck.length +
    p.grave.length))).filter (k.okAt p)
  (if k.more then (List.range (l.length + 1)).flatMap fun j => combos j l else combos k.n l).filter (k.lenOk p)

/-- 起动效果、诱发即时效果的代价可能的解放（`n` 是自己的怪兽数），取除的超量素材（`nm` 是这只怪兽的超量素材数），
丢弃（放回卡组）的手卡（`nh` 是自己的手卡数），或者除外的墓地的卡（`ng` 是自己墓地的卡的张数）；
从手卡、场上、卡组里选的话是 `pick`（`PickCost.choices`） -/
def IgnCost.choices (c : IgnCost) (i n nm nh ng : Nat) (pick : PickCost → List (List Nat)) : List (List Nat) :=
  match c with
  | .none => [[]]
  | .self .. => [[i]]
  | .pick k => pick k
  | .pair .. => (tributeChoices n).filter (·.length == 2)
  | .tribute k .. => (tributeChoices n).filter (·.length == k)
  | .detach k => combos k (List.range nm)
  | .discard k _ | .bottom k .. => combos k (List.range nh)
  | .banish k _ => combos k (List.range ng)
  | .payLP _ => [[]]

/-! ## 处理诱发的效果 -/

/-- 一方场上、墓地和除外状态里所有可能的对象 -/
def State.targetsOf (s : State) (side : Side) : List Target :=
  (List.range (s.player side).monsters.length).map (Target.monster side) ++
    (List.range (s.player side).grave.length).flatMap (fun i =>
      ((((s.player side).grave[i]?).map Card.graveZones).getD []).map (fun z => Target.grave side i z)) ++
    (List.range (s.player side).spellTraps.length).map (Target.spellTrap side) ++
    (List.range (s.player side).monsters.length).flatMap (fun i =>
      ((((s.player side).monsters[i]?).map Monster.takeZones).getD []).map (fun z => Target.take side i z)) ++
    (List.range (s.player side).banished.length).flatMap (fun i =>
      ((((s.player side).banished[i]?).map Card.graveZones).getD []).map (fun z => Target.banished side i z))

/-- 发动时所有可能的对象选择（包括没有对象） -/
def State.targetChoices (s : State) : List (Option Target) :=
  none :: (s.targetsOf .mine ++ s.targetsOf .opp).map some

/-- 从 `xs` 里取 `k` 项（可以重复）排成的所有序列 -/
def seqs {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => xs.flatMap fun x => (seqs xs k).map (x :: ·)

/-- 双方场上所有的卡的位置 -/
def State.spots (s : State) : List Spot :=
  [Side.mine, .opp].flatMap fun side =>
    (List.range (s.player side).monsters.length).map (fun i => ⟨side, true, i⟩) ++
      (List.range (s.player side).spellTraps.length).map (fun i => ⟨side, false, i⟩)

/-- 墓地 `l` 里满足 `g` 的条件的卡的编号 -/
def graveHits (g : Graves) (l : List Card) : List Nat :=
  (List.range l.length).filter fun i => l[i]?.any g.fits

/-- `side` 一方的每只怪兽的编号，和得到它的控制权时可以放的位置（`Monster.takeZones`） -/
def State.takeSpots (s : State) (side : Side) : List (Nat × Zone) :=
  (List.range (s.player side).monsters.length).flatMap fun i =>
    ((((s.player side).monsters[i]?).map Monster.takeZones).getD []).map fun z => (i, z)

/-- 以墓地的复数的卡为对象（`Graves`）的每一种选法：双方墓地里满足条件的卡，张数对的每一组（只能选一方的墓地的话，
另一方的不选） -/
def State.graveChoices (s : State) (g : Graves) : List (List Nat × List Nat) :=
  (List.range (g.most + 1)).flatMap fun a => (List.range (g.most + 1 - a)).flatMap fun b =>
    if g.sizeOk (a + b) && (g.side.isNone || a == 0 || b == 0) then
      (combos a (graveHits g s.me.grave)).flatMap fun is => (combos b (graveHits g s.opp.grave)).map fun js => (is, js)
    else []

/-- 一半的对象里墓地的卡（`Half.g`）的每一种选法；没有的话只有空的 -/
def State.halfGraves (s : State) (g : Option Graves) : List (List Nat × List Nat) :=
  match g with
  | none => [([], [])]
  | some g => s.graveChoices g

/-- 两个对象处理方法不同的效果（`Duo`）的一半的每一种选法，怪兽放在 `zs` 里的哪一格 -/
def State.halfChoices (s : State) (h : Half) (zs : List Zone) : List Aims :=
  (seqs s.spots h.fs.length).flatMap fun on =>
    (s.halfGraves h.g).flatMap fun x => zs.map fun zone => { on, mine := x.1, opp := x.2, zone }

/-- 怪兽区的位置：主要怪兽区（连接怪兽的话是其中的一格） -/
def mainZones : List Zone := .main :: (List.range maxMonsters).map Zone.col

/-- 以复数的卡为对象的效果发动时所有可能的对象选择（合不合法看 `State.refFor`）：`Effect.destroyCards`、
`Effect.bounceCards` 是场上 1 张到
`fs.length` 张卡的每一种排列；`Effect.jam` 是正好 `fs.length` 张；`Effect.graves` 是 `State.graveChoices`；
两个对象处理方法不同的话（`More.duo`）是两半的选法的每一对（`State.halfChoices`）；
`Effect.swap` 是双方怪兽的每一对和放的位置；接受素材的怪兽、成为素材的怪兽都是对象的话（`Stack.pairs`）是 2 张卡的每一种排列。
别的效果没有 -/
def State.multiChoices (s : State) : Effect → List (Option Target)
  | .destroyCards fs _ | .bounceCards fs .. =>
    (List.range fs.length).flatMap fun k => (seqs s.spots (k + 1)).map fun xs => some (.cards xs)
  | .jam fs _ => (seqs s.spots fs.length).map fun xs => some (.cards xs)
  | .more (.stack k) => if k.pairs then (seqs s.spots 2).map fun xs => some (.cards xs) else []
  | .more (.duo d) =>
    (s.halfChoices d.fst [.main]).flatMap fun a =>
      (s.halfChoices d.snd (if d.seat == .free then [.main] else mainZones)).map fun b => some (.duo a b)
  | .graves g => (s.graveChoices g).map fun x => some (.graves x.1 x.2)
  | .swap .. =>
    (s.takeSpots .mine).flatMap fun (i, z) => (s.takeSpots .opp).map fun (j, w) => some (.swap i z j w)
  | _ => []

/-- 场上的魔法陷阱卡诱发的效果 `p`（`Pend.base`）不能发动了：那张卡已经不表侧表示在自己的场上了，或者这回合已经用过了
（`FieldFx.once`），或者是陷阱卡、场上有人造人-念力震慑者。那张卡的效果被无效了的话还能发动，不处理（`State.baseOff`） -/
def State.baseGone (s : State) (p : Pend) : Bool :=
  match p.base with
  | some b =>
    !((s.player p.who).spellTraps.any fun c =>
        c.id == b.id && c.faceUp && !(b.fx.once && b.spent.any c.spent.contains)) ||
      (b.card.kind.isTrap && s.jinzoOn)
  | none => false

/-- 场上的魔法陷阱卡诱发的效果发动时，那张卡的效果是无效的（`State.auraOff`） -/
def State.baseMuted (s : State) (p : Pend) : Bool :=
  p.base.any fun b => (s.player p.who).spellTraps.any fun c => c.id == b.id && s.auraOff c

/-- 场上的魔法陷阱卡的诱发效果发动了：那张卡记下用过了第几个效果（`SetCard.spent`） -/
def Player.wear (p : Player) : Option Base → Player
  | some b => { p with spellTraps := p.spellTraps.map fun c =>
      if c.id == b.id then { c with spent := b.spent ++ c.spent } else c }
  | none => p

/-- 怪兽看别的卡的诱发效果 `p`（`Pend.watch`）不能发动了：那只怪兽已经不表侧表示在自己的场上了 -/
def State.watchGone (s : State) (p : Pend) : Bool :=
  p.watch.isSome && !(s.player p.who).monsters.any fun m => p.mon == some m.id && m.faceUp

/-- 在场上诱发的效果 `p`（`Pend.mon`）不能发动了：发动之前（同一次连锁的处理里）那只怪兽离开了场上，或者变成了里侧表示
（2020 年起的规则；ygopro 的 `field::check_trigger_effect`：`MASTER_RULE_2020` 要 `card::is_has_relation`）。
效果无效了的怪兽离场以后诱发的也记着编号（`Monster.dullId`、`State.felled`），那不是在场上诱发的 -/
def State.monGone (s : State) (p : Pend) : Bool :=
  p.mon.any fun id =>
    !(s.felled.any (·.1 == id) || (s.me.monsters ++ s.opp.monsters).any fun m => m.id == id && m.faceUp)

/-- 把自己特殊召唤的诱发效果 `r` 的代价丢弃的可以是这张卡自己吗：从手卡、从墓地都能特殊召唤，代价是丢弃手卡
（龙冰：丢弃它自己的话从墓地特殊召唤） -/
def Rise.tossed (r : Rise) : Bool :=
  r.hand && r.grave && r.on.any fun o => match o.cost with
    | .discard .. => true
    | _ => false

/-- 诱发了的卡 `x` 现在在哪里：手卡，或者墓地、除外状态的第几张；作为代价把自己丢弃了的话（`Rise.tossed`）在墓地 -/
def State.riserNow (s : State) (who : Side) (x : Riser) : Riser :=
  match x.place with
  | .hand =>
    if x.rise.tossed && !(s.player who).hand.contains x.card then
      { x with place := .grave (((s.player who).grave.findIdx? (· == x.card)).getD 0) }
    else x
  | .grave _ => { x with place := .grave (((s.player who).grave.findIdx? (· == x.card)).getD 0) }
  | .banished _ => { x with place := .banished (((s.player who).banished.findIdx? (· == x.card)).getD 0) }
  | _ => x

/-- 手卡、墓地里把自己特殊召唤的诱发效果 `p`（`Pend.rise`）不能发动了：那张卡已经不在那里了、放不下或者不能特殊召唤
（`State.canRise`；有要选的代价的话支付之后才看，`State.riseStays`），付不起代价，「发动的回合不能……」的事这回合已经做过了
（`Rise.vow`），或者能从手卡发动的这样的效果这条连锁上已经用过一个了（ygopro 的
`check_spself_from_hand_trigger`：每条连锁每个玩家只能用一个；只能从墓地发动的不限制） -/
def State.riseGone (s : State) (p : Pend) : Bool :=
  p.rise.any fun x => (p.cost.free && !s.canRise p.who (s.riserNow p.who x)) || !x.rise.cost.ok (s.player p.who) [] ||
    (x.rise.on.any (!·.when.now s p.who) || !s.oathOk p.who x.rise.vow) || !(s.seenBy p.who).procCond x.rise.cond ||
    (x.rise.hand && s.chain.any fun l => l.who == p.who && l.trig.isSome && l.rise.any (·.rise.hand))

/-- 诱发的效果 `p` 的怪兽的效果不能发动吗（扩散的波动；`State.felled`、`Card.dull`） -/
def State.barred (s : State) (p : Pend) : Bool :=
  (p.mon.any fun id => s.felled.contains (id, true)) || p.rise.any (·.card.dull == some true)

/-- 效果 `p` 这回合已经用过了（「1 回合只能使用 1 次」，`Pend.mark`），或者不能发动了（`State.baseGone`、
`State.watchGone`、`State.monGone`、`State.riseGone`） -/
def State.usedUp (s : State) (p : Pend) : Bool :=
  (p.once && s.used.contains p.mark) || s.baseGone p || s.watchGone p || s.monGone p || s.riseGone p ||
    s.barred p

/-- 诱发的效果 `q` 的怪兽是场上的第几只（代价里的「这张卡」）；不在场上的话是怪兽的数量 -/
def State.seat (s : State) (q : Pend) : Nat :=
  ((s.player q.who).monsters.findIdx? fun m => q.mon == some m.id).getD (s.player q.who).monsters.length

/-- 诱发的效果 `q` 的代价（`Pend.cost`）选 `cs` 合法吗：和起动效果的代价一样（`State.ignTributesOk`）；
代价里有这张卡自己的话，它要还在场上 -/
def State.feeOk (s : State) (q : Pend) (cs : List Nat) : Bool :=
  s.ignTributesOk (s.seat q) q.cost cs q.who &&
    match q.cost with
    | .self .. | .pair .. => decide (s.seat q < (s.player q.who).monsters.length)
    | _ => true

/-- 支付诱发的效果 `q` 的代价 `cs` 之后的局面（`State.payAct`）。代价诱发的效果在 `pending` 里（原来等着的先拿走，
`State.pendStep` 放回去）；没有代价的话什么都不变 -/
def State.payFee (s : State) (q : Pend) (cs : List Nat) : State :=
  if q.cost.free then s else ({ s with pending := [] } : State).payAct q.who (s.seat q) 0 id q.cost cs

/-- 作为诱发的效果 `q` 的代价解放的怪兽、丢弃的手卡诱发的效果：和起动效果的一样，等这一环结算之后再发动
（`Link.after`），「……时，可以……」的错过时点 -/
def State.feeFires (s : State) (q : Pend) (cs : List Nat) : List Pend :=
  if q.cost.free then []
  else ((s.payFee q cs).pending ++ discardFires q.who false false
    (q.cost.handCost.discarded cs (s.player q.who))).filter fun p => !p.misses

/-- 诱发的效果 `q` 支付代价 `cs` 之后，要把自己特殊召唤的卡还在原来的地方、放得下吗（`State.canRise`）：
作为代价除外的不能是它自己，丢弃的可以的话（`Rise.tossed`；龙冰）从墓地特殊召唤；解放怪兽空出来的格子也算 -/
def State.riseStays (s : State) (q : Pend) (cs : List Nat) : Bool :=
  q.cost.free || q.rise.all fun x => (s.payFee q cs).canRise q.who ((s.payFee q cs).riserNow q.who x)

/-- 诱发的效果 `q` 的代价的所有选法（`IgnCost.choices`） -/
def State.feeWays (s : State) (q : Pend) : List (List Nat) :=
  let p := s.player q.who
  if q.cost.free then [[]]
  else q.cost.choices (s.seat q) p.monsters.length ((p.monsters[s.seat q]?.map (·.xyzMats.length)).getD 0)
    p.hand.length p.grave.length (·.choices p)

/-- 诱发的效果 `q` 的代价是把墓地的这张卡自己除外吗（`IgnCost.banish`，条件是它的卡名；把自己特殊召唤的不算：
白骨王除外的是另外的同名卡） -/
def Pend.leaves (q : Pend) : Bool :=
  q.rise.isNone && match q.cost with
  | .banish _ f => f.name == some q.name
  | _ => false

/-- 诱发的效果 `q` 是哪张卡的（`Link.body`；场上的魔法陷阱卡在 `Pend.base` 里，把自己特殊召唤的卡在 `Pend.rise` 里）：
场上的怪兽；在手卡诱发的（`Pend.key` 是 `.palm`）是手卡的那张卡（作为代价离开手卡）；别的看成墓地里最后的 1 张同名卡
（`Pend.leaves` 的话发动之后不在那里了）；墓地里没有的话在别的地方（除外状态），没有卡（卡名不知道是哪张） -/
def State.bodyOf (s : State) (q : Pend) : Option Body :=
  if q.base.isSome || q.rise.isSome then none
  else if q.key == some .palm then
    ((s.player q.who).hand.find? (·.name == q.name)).map fun c => { card := c, place := .hand }
  else match q.mon.bind s.findMon, (s.player q.who).grave.reverse.find? (·.name == q.name) with
    | some (_, m), _ => some { card := m.toCard, place := .field, mon := if q.cost.free then none else some m }
    | none, some c => some { card := c, place := .grave, here := !q.leaves }
    | none, none =>
      ((s.player q.who).banished.reverse.find? (·.name == q.name)).map fun c => { card := c, place := .away }

/-- 诱发的效果 `q` 是「可以把这张卡以外的怪兽全部破坏」（`MonsterFilter.others`）的话，还有别的怪兽能破坏吗：
狱火机·拿玛。必发的不看（沙尘之恶灵、红莲魔龙/爆裂体：没有别的怪兽也发动） -/
def State.othersLeft (s : State) (q : Pend) : Bool :=
  !q.optional || match q.effect with
    | .destroyMonsters mine opp f =>
      !f.others || (mine && (s.player q.who).monsters.any fun x => q.mon != some x.id && f.matches q.who q.who x) ||
        (opp && (s.player q.who.other).monsters.any (f.matches q.who q.who.other))
    | _ => true

/-- 诱发的效果 `q` 满足「……的场合才能把这个效果发动和处理」的条件吗（`Need.ok`；场上的魔法陷阱卡的另外看），
「这张卡以外的」还有吗（`State.othersLeft`） -/
def State.pendNeed (s : State) (q : Pend) : Bool :=
  ((((s.bodyOf q).map Body.card).or (q.rise.map Riser.card)).all fun c => c.needs.ok s q.who q.mon c) &&
    s.othersLeft q

/-- 诱发的效果 `p` 以 `t` 为对象、支付代价 `cs`（`State.feeOk`）发动合法吗（这回合能不能发动这个卡名、这个效果用过没有，发动条件
（「发动和处理」的条件看 `State.pendNeed`），卡组够后半句抽
（`State.deckOk`），「不能发动……」的限制，支付代价之后要特殊召唤的卡还在（`State.riseStays`），
还能发动几次「会让局面变大的效果」（`Player.effectsLeft`），对象：在支付代价之后的局面上选，有代价的话支付之前也要有
可以选的，和起动效果一样，`State.aimPaid`），后半句要的卡和空位（`State.followOk`；极星灵 光精灵）；
合法的话返回要记住的对象 -/
def State.trigRef (s : State) (p : Pend) (t : Option Target) (cs : List Nat := []) : Option (Option Ref) :=
  if !(s.player p.who).locked.contains p.name && !s.usedUp p &&
      ((s.trigCond p.who p.cond && s.pendNeed p) && s.deckOk p.who p.follow && ((!s.gagged p.who (.fx p.spellFx) &&
        s.oathOk p.who p.oath) &&
        decide (p.units ≤ ((s.payFee p cs).player p.who).effectsLeft))) &&
      ((s.feeOk p cs && s.riseStays p cs) && (s.payFee p cs).rangeFor t) &&
      ((s.payFee p cs).aimOk (.of p.who (p.base.map (·.card.kind)) p.spellFx p.effect.toEffect p.mon)
          p.effect.toEffect t && (p.cost.free || s.aimPaid (s.payFee p cs) p.cost.detaches
            (.of p.who (p.base.map (·.card.kind)) p.spellFx p.effect.toEffect p.mon) p.effect.toEffect t)) then
    ((s.payFee p cs).refFor p.who p.effect.toEffect t).filter ((s.payFee p cs).followOk p.who p.follow)
  else none

/-- 诱发的效果 `p` 现在能发动吗 -/
def State.canTrigger (s : State) (p : Pend) : Bool :=
  (s.feeWays p).any fun cs => ((s.payFee p cs).targetChoices ++
    (s.payFee p cs).multiChoices p.effect.toEffect).any fun t => (s.trigRef p t cs).isSome

/-- 诱发效果 `q` 能选守备表示特殊召唤自己吗：没有写着哪种表示形式（`Rise.dfn`、`Rise.atk`） -/
def Pend.canLie (q : Pend) : Bool := q.rise.any fun x => !x.rise.dfn && !x.rise.atk

/-- **手卡、墓地里把自己特殊召唤的诱发效果选表示形式**：发动时写 `.alt 0` 的话守备表示，没有对象；不写的话攻击表示。
废品防御者在对方直接攻击时守备表示特殊召唤 -/
def Pend.lies (q : Pend) (t : Option Target) : Bool := t == some (.alt 0) && q.canLie

/-- 除了表示形式以外，效果的对象 -/
def Pend.aim (q : Pend) (t : Option Target) : Option Target := if q.lies t then none else t

/-- 处理完一个诱发的效果：都处理完了的话，最后加入连锁的一方的对手得到优先权（都没有发动的话是回合玩家） -/
def State.afterPend (s : State) : State :=
  match s.pending with
  | [] =>
    { s with priority := (match s.chain with
                          | l :: _ => l.who.other
                          | [] => .mine), passes := 0 }
  | _ :: _ => s

/-- 和 `p` 同一类的诱发效果：同一方的，都是必发效果或者都是选发效果，都在手卡里或者都不在 -/
def Pend.sameClass (p q : Pend) : Bool := q.who == p.who && q.optional == p.optional && q.inHand == p.inHand

/-- 发动诱发的效果 `q`：场上的魔法陷阱卡的效果记下用过了（`Player.wear`），用掉 `Player.effectsLeft`（`Pend.units`），
把自己特殊召唤的效果支付代价（`Rise.cost`：支付基本分）、记下「发动的回合不能……」（`Rise.vow`） -/
def Player.payPend (p : Player) (q : Pend) : Player :=
  match q.rise with
  | some x => (x.rise.cost.pay [] ((p.wear q.base).spend q.units)).swearOath x.rise.vow
  | none => ((p.wear q.base).spend q.units).swearOath q.oath

/-- 发动诱发的效果 `q`、支付代价 `cs` 的话，那一环记着的 `Link.cues` -/
def State.pendCues (s : State) (q : Pend) (cs : List Nat) : List Cue :=
  (if q.onSpecial then [.landed] else []) ++ (if (q.mon.bind s.findMon).any (·.2.flipUp) then [.flipped] else []) ++
    s.cuesOf ((s.payFee q cs).modifyPlayer q.who (·.payPend q)) q.who

/-- 处理诱发了的效果（排在最前面的是 `p`，后面还有 `ps`）：发动第 `k` 个（必须和 `p` 同一类；
速度 1，加入连锁；先支付代价 `cs`，`State.payFee`；用掉的次数看 `Player.payPend`），或者不发动 `p` -/
def State.pendStep (s : State) (p : Pend) (ps : List Pend) : Action → Option State
  | .trigger k t cs =>
    match (p :: ps)[k]? with
    | some q =>
      if p.sameClass q then
        match s.trigRef q (q.aim t) cs with
        | some r =>
          let link : Link := { who := q.who, card := none, effect := q.effect.toEffect.named q.mon, speed := 1,
                               isTrap := false, ref := q.effect.selfRef q.self r, trig := some q.effect, mon := q.mon,
                               onSummon := q.onSummon, negated := s.negatedMon q.mon || s.baseMuted q,
                               spellFx := q.spellFx, base := q.base, watch := q.watch,
                               rise := q.rise.map fun x => ((s.payFee q cs).riserNow q.who x).lie (q.lies t),
                               follow := q.follow, after := s.feeFires q cs, body := s.bodyOf q,
                               oath := (q.rise.map (·.rise.vow)).getD q.oath, cues := s.pendCues q cs }
          some ({ (s.payFee q cs).modifyPlayer q.who (·.payPend q) with
                         pending := (p :: ps).eraseIdx k,
                         chain := link :: s.chainShift q.who (q.cost.handCost.exiled cs),
                         used := if q.once then q.mark :: s.used else s.used } : State).afterPend
        | none => none
      else none
    | none => none
  | .pass => if p.optional || !s.canTrigger p then some ({ s with pending := ps } : State).afterPend else none
  | _ => none

/-! ## 起动效果 -/

/-- 起动效果的效果；`atk` 是解放的怪兽在场上的攻击力（加起来），`own` 是发动的怪兽自己的攻击力 -/
def IgnEffect.eval (e : IgnEffect) (atk : Nat) (own : Nat := 0) : TrigEffect :=
  match e with
  | .trig e => e
  | .halfTributeAtk => .damage (atk / 2) 0
  | .sendBelow burn => .sendMonster { f := { side := some .opp }, maxAtk := some own, burn }
  | .vs h => .sendMonster { h with than := h.than.map fun z => { z with own } }

/-- 怪兽的效果的代价当作卡的代价（`State.paidCards` 用）：解放，或者 `IgnCost.handCost` -/
def IgnCost.asCost : IgnCost → Cost
  | .tribute n f send => .tribute n f false send
  | c => c.handCost

/-- 起动效果 `g` 发动时的效果：`cs` 是付出的卡（`IgnAbility.meter`），`atk`、`own` 见 `IgnEffect.eval` -/
def IgnAbility.eval (g : IgnAbility) (cs : List Paid) (atk : Nat) (own : Nat := 0) : TrigEffect :=
  match g.meter with
  | none => g.effect.eval atk own
  | some z => z.trig cs (g.effect.eval atk own)

/-- 回合玩家的怪兽 `m` 以 `ts` 为代价发动起动效果 `g` 时的效果 -/
def State.ignEval (s : State) (m : Monster) (g : IgnAbility) (ts : List Nat) : TrigEffect :=
  g.eval (s.paidCards .mine s.me g.cost.asCost ts)
    ((pickIdxs (g.cost.tributeIdxs ts) s.me.monsters).map (s.atkOf .mine)).sum (s.atkOf .mine m)

/-- `who` 以 `ts` 为代价发动诱发即时效果 `q` 时的效果（`QuickAbility.meter`） -/
def State.quickEval (s : State) (who : Side) (q : QuickAbility) (ts : List Nat) : Effect :=
  match q.meter with
  | none => q.effect
  | some z => z.apply (s.paidCards who (s.player who) q.cost.asCost ts) q.effect

/-- 发动起动效果 `g` 的怪兽：用掉「1 回合 1 次」；「发动的回合不能攻击」的话记下来（`Monster.limit`：不能宣言攻击，
照样可以改变表示形式；变成里侧表示的话就没有了，和 ygopro 的 `RESETS_STANDARD` 一样） -/
def IgnAbility.use (g : IgnAbility) (m : Monster) : Monster :=
  { m with onceUsed := m.onceUsed || g.perCopy, limit := if g.noAttack then .noAttack else m.limit }

/-- 发动第 `i` 只怪兽的起动效果 `g`、支付代价之后的局面（`State.payAct`）：「发动的回合不能攻击」的话记下来
（`IgnAbility.use`），有誓约的话记下来（`Player.swearOath`） -/
def State.payIgn (s : State) (i : Nat) (g : IgnAbility) (ts : List Nat) : State :=
  (s.payAct .mine i g.units g.use g.cost ts).modifyPlayer .mine (·.swearOath g.oath)

/-- 起动效果 `e` 对发动它的怪兽 `m` 自己的条件：「把这张卡变成里侧守备表示」的要 `MonsterSpec.canTurnSet`（或者写了 `again`）；
「这张卡可以攻击 2 次」的要还能进入战斗阶段（`State.canEnterBP`），这只怪兽还不能攻击 2 次（`State.maxAttacks` 是 1；
ygopro 的灰翼龙：`GetEffectCount(EFFECT_EXTRA_ATTACK)==0`）；「这张卡可以直接攻击」的要在主要阶段 1、这只怪兽还不能
直接攻击（机动城的齿轮巨人：`GetEffectCount(EFFECT_DIRECT_ATTACK)==0`）；「破坏这张卡以外的怪兽」（雷霆终结龙）的要有别的怪兽，
「场上的其他卡全部破坏」（裁决之龙）的场上要有别的卡；
「这张卡的攻击力下降……，那样做的话」（`Send.toll`）的要现在的数值够（`State.tollOk`） -/
def State.selfOk (s : State) (m : Monster) : IgnEffect → Bool
  | .trig (.turnSet again) => again || m.spec.canTurnSet
  | .trig .twice => s.canEnterBP && decide (s.maxAttacks m < 2)
  | .trig .direct => s.phase == .main1 && !m.direct && !m.spec.directAttack && !s.auraDirect m
  | .trig (.sendMonster h) => h.toll.all fun g => s.tollOk .mine g m
  | .trig (.destroyMonsters mine opp f) =>
    !f.others || (mine && s.me.monsters.any fun x => x.id != m.id && f.matches .mine .mine x) ||
      (opp && s.opp.monsters.any (f.matches .mine .opp))
  | .trig (.toFaceDown h) =>
    match h.who with
    | .all mine opp => !h.f.others || (mine && s.me.monsters.any fun x => x.id != m.id && x.canHide &&
        h.f.matches .mine .mine x) || (opp && s.opp.monsters.any fun x => x.canHide && h.f.matches .mine .opp x)
    | _ => true
  | .trig (.sweep w) => !w.others || (s.me.monsters.any fun x => w.strikes (some (.monster m.id)) true x) ||
      s.opp.monsters.any (w.hitsMonster false) || decide (0 < w.count s .mine)
  | _ => true

/-- 怪兽在场上发动的效果 `e` 选好对象 `t` 之后，后半句从卡组……特殊召唤的怪兽有空位吗（`State.mateOk`）；
`s` 是支付代价之后的局面。弹丸曳光龙、水晶机巧怪兽在自己场上有 5 只怪兽时，以其中 1 只为对象能发动，以魔法陷阱卡为对象不能 -/
def State.mateFor (s : State) (who : Side) (e : Effect) (f : Option Follow) (t : Option Target) : Bool :=
  f.all fun f => !f.mate || (s.refFor who e t).all fun r => s.mateOk who f r

/-- 起动效果 `g` 的发动条件（`m` 是这只怪兽）：场上有……（`IgnAbility.ifs`）、墓地的怪兽只有……（`IgnAbility.piles`）、
自己没有手卡、「发动和处理」的条件（`Need.ok`）、这回合召唤·特殊召唤的
（和 `AtkLock.risen` 一样看）、主要阶段 1（`IgnAbility.main1`）、攻击表示（`IgnAbility.stand`）、有那样的超量素材
（`IgnAbility.mat`），卡组够后半句抽（`State.deckOk`），后半句要的卡和空位有
（`State.followOk`，支付代价之前看；电击栗子） -/
def State.ignIf (s : State) (m : Monster) (g : IgnAbility) : Bool :=
  g.ifs.all (·.holds s .mine) && (g.piles.all (·.holds s .mine) &&
      ((!g.noHand || s.me.hand.isEmpty) && m.spec.need.ok s .mine (some m.id) m.toCard)) &&
    ((!g.risen || m.normalUp || (m.summoned && m.sp.isSome)) &&
      ((!g.main1 || s.phase == .main1) && (!g.stand || m.pos == .attack))) &&
    (m.hasMat g.mat && (s.deckOk .mine g.follow && s.followOk .mine g.follow none))

/-- 回合玩家发动自己第 `i` 只怪兽的起动效果，解放 `ts`，对象是 `t`（支付代价**之后**的场上的位置，
所以流氓佣兵部队不能以解放的自己为对象）。

只能在自己的主要阶段、开放状态（没有连锁）发动，速度 1；怪兽要表侧表示（「把这张卡变成里侧守备表示」的还要
`MonsterSpec.canTurnSet`）；满足发动条件（`State.ignIf`）；「1 回合 1 次」的这回合还没发动过；
「这个卡名的效果 1 回合只能使用 1 次」的这回合同名卡还没发动过这个效果（发动之后记下来，`State.used`）；
「发动的回合不能攻击」的这回合还没有宣言过攻击；有誓约的这回合还没有做过誓约禁止的事（`State.oathOk`）；
这回合不能发动这个卡名的效果（三眼怪）、不能发动怪兽的效果（`State.gagged`）时不能发动。
发动之后打开响应窗口，对手先得到优先权。作为代价解放的怪兽、作为代价丢弃的手卡（「从手卡送去墓地」的不算，
`IgnAbility.send`）诱发的效果等这一环结算之后再发动
（放在这一环的 `after` 里），其中「……时，可以……」的效果错过了时点（解放之后还要结算效果）。
（这时没有诱发了的效果，所以 `pending` 里只有解放的怪兽诱发的效果。） -/
def State.ignite (s : State) (i : Nat) (ts : List Nat) (t : Option Target) : Option State :=
  match s.me.monsters[i]? with
  | some m =>
    match m.spec.ignition with
    | some g =>
      if s.isMain && s.isOpen && (m.faceUp && (s.selfOk m g.effect && s.ignIf m g) && !s.gagged .mine .monster) &&
          decide (g.units ≤ s.me.effectsLeft) &&
          !(g.perCopy && m.onceUsed) &&
          !(g.nameOnce && s.used.contains (.mine, m.name, .ignition)) &&
          !(g.noAttack && m.attacks != 0) && !s.me.locked.contains m.name && s.ignTributesOk i g.cost ts &&
          s.oathOk .mine g.oath then
        let e := s.ignEval m g ts
        let s3 := s.payIgn i g ts
        let fires := if g.send then [] else discardFires .mine false false (g.cost.handCost.discarded ts s.me)
        if (s3.rangeFor t && s3.mateFor .mine e.toEffect g.follow t) &&
            s.aimPaid s3 g.cost.detaches (.of .mine none false e.toEffect (some m.id)) e.toEffect t then
          match s3.refFor .mine e.toEffect t with
          | some r =>
            let link : Link := { who := .mine, card := none, effect := (e.toEffect.named (some m.id)).bound r,
                                 speed := 1, isTrap := false,
                                 ref := g.effect.selfRef m.id r, trig := some e,
                                 after := (s3.pending ++ fires).filter fun p => !p.misses,
                                 mon := some m.id, oath := g.oath, negated := m.muted, limit := g.limit,
                                 follow := g.follow,
                                 body := some { card := m.toCard, place := .field, mon := some m },
                                 cues := s.cuesOf s3 .mine }
            some { s3 with pending := [], chain := link :: s3.chain, window := some .activation,
                           priority := .opp, passes := 0,
                           used := if g.nameOnce then (.mine, m.name, .ignition) :: s3.used else s3.used }
          | none => none
        else none
      else none
    | none => none
  | none => none

/-! ## 诱发即时效果 -/

/-- 发动诱发即时效果 `q` 的怪兽：用掉「1 回合 1 次」 -/
def QuickAbility.use (q : QuickAbility) (m : Monster) : Monster := { m with quickUsed := m.quickUsed || q.perCopy }

/-- 连锁上最后一环的对象里有怪兽 `m` 吗（`State.shots`） -/
def State.aimedAt (s : State) (m : Monster) : Bool :=
  match s.chain with
  | l :: _ => (s.shots l).any fun x => x.mon.any (·.id == m.id)
  | [] => false

/-- `who` 一方发动第 `i` 只怪兽的诱发即时效果 `q`、支付代价（`State.payAct`）之后的局面 -/
def State.payQuick (s : State) (who : Side) (i : Nat) (q : QuickAbility) (ts : List Nat) : State :=
  s.payAct who i q.units q.use q.cost ts

/-- 后半句 `f` 要选「另外 1 只」的话（`More.wreck` 的 `others`），除了发动的怪兽自己（编号 `id`）还有能选的卡吗。
炎王兽 甘尼许（手卡、场上的别的炎属性怪兽） -/
def State.othersOk (s : State) (who : Side) (id : Nat) (f : Option Follow) : Bool :=
  f.all fun f =>
    match f.next with
    | .pick (.more (.wreck g b h w true _)) _ _ => s.canChoose who (.more (.wreck g b h w true (some id)))
    | _ => true

/-- 战斗步骤里 `who` 的满足 `f` 的怪兽（表侧表示）在和对方的怪兽进行战斗吗（`QuickAbility.boxing`）；这次战斗已经有
`who` 的伤害的变化（`Attack.tolls`）的话不能再发动，同一条连锁上也只能发动一次（「1 次连锁 1 次」；
ygopro 按玩家和卡名登记到伤害步骤结束） -/
def State.boxing (s : State) (who : Side) (name : String) (f : MonsterFilter) : Bool :=
  (s.fighter who).any (fun m => m.faceUp && f.matches who who m) && (s.foe who).isSome &&
    (match s.battle with
      | some b => b.step == .declared && !b.tolls.any (·.1 == who)
      | none => false) &&
    !s.chain.any fun l => l.who == who && l.body.any (·.card.name == name)

/-- `who` 现在满足诱发即时效果 `q` 的条件吗（`m` 是这只怪兽，要被战斗破坏了的话不能发动：`Monster.doomed`；
召唤之际的怪兽还没有召唤成功，也不能发动：`State.summoningIds`）：时点，
「对方回合」，「自己回合」，「主要阶段」，战斗步骤里没有连锁（`QuickAbility.step`），「通常召唤的回合」，「这张卡被攻击时」，「以这张卡为对象的」（`State.aimedAt`），「别的怪兽的」，
「自己手卡 0 张」，「发动和处理」的条件（`Need.ok`），场上有……（`QuickAbility.ifs`），「特殊召唤的这张卡」，有那样的超量素材（`QuickAbility.mat`），战斗的自己的怪兽是（不是）这张卡
（`QuickAbility.fight`），「1 次战斗只能使用 1 次」（`QuickAbility.perBattle`），卡组够后半句抽（`State.deckOk`）、手卡有后半句
要的卡（`State.followOk`），没有「不能发动……」的限制（`State.gagged`） -/
def State.quickOk (s : State) (who : Side) (m : Monster) (q : QuickAbility) : Bool :=
  !m.doomed && !s.gagged who .monster && s.triggerOk who q.trigger && (!q.oppTurn || who == .opp) &&
    ((!q.mainOnly || s.phase != .battle) && (!q.normal || m.normalUp) &&
      (!q.step || (s.phase == .battle && s.chain.isEmpty && s.window != some .battleStart))) &&
    (!q.attacked ||
      match s.battle with
      | some b => b.target == some m.id
      | none => false) &&
    ((!q.myTurn || who == .mine) && (!q.aimed || s.aimedAt m) &&
      (!q.others || s.chain.head?.all (·.mon != some m.id)) &&
      ((!q.noHand || (s.player who).hand.isEmpty) && m.spec.need.ok s who (some m.id) m.toCard) &&
      (!s.summoningIds.contains m.id && s.deckOk who q.follow && s.followOk who q.follow none &&
        (q.ifs.all (·.holds s who) && ((!q.special || m.sp.isSome) && m.hasMat q.mat) &&
          (q.fight.all fun f => (s.brawler who).any fun x => (x.id == m.id) == f) &&
          (!(q.perBattle && s.chain.any (·.mon == some m.id)) && s.othersOk who m.id q.follow))) &&
      q.boxing.all (s.boxing who m.name))

/-- 怪兽 `m` 现在表侧表示：伤害步骤里伤害计算之前、伤害计算时，被攻击的里侧表示怪兽已经翻开了（`Monster.shown`） -/
def State.unveiled (s : State) (m : Monster) : Bool :=
  m.faceUp || ((s.window == some .damageStep || s.window == some .damageCalc) && s.battle.any (·.target == some m.id))

/-- 有优先权的一方发动自己第 `i` 只怪兽的诱发即时效果，对象是 `t`（支付代价**之后**的场上的位置），
代价和起动效果的一样（`State.ignTributesOk`）：解放第 `ts` 只怪兽，取除第 `ts` 个超量素材，丢弃第 `ts` 张手卡……

开放状态下只有回合玩家能发动（和发动卡一样）。怪兽要表侧表示；满足时点；速度 2，不能连锁到反击陷阱上；
「1 回合 1 次」的这回合还没发动过；「这个卡名的效果 1 回合只能使用 1 次」的这回合发动的一方的同名卡还没发动过这个效果；
这回合不能发动这个卡名的效果时不能发动。
发动之后加入连锁，没有窗口的话打开一个，优先权交给另一方。作为代价解放的怪兽、丢弃的手卡诱发的效果等连锁结算之后再发动
（放在这一环的 `after` 里），其中「……时，可以……」的效果错过了时点。
（这时没有诱发了的效果，所以 `pending` 里只有解放的怪兽诱发的效果。） -/
def State.quickEffect (s : State) (i : Nat) (t : Option Target) (ts : List Nat) : Option State :=
  let who := s.priority
  match (s.player who).monsters[i]? with
  | some m =>
    match m.spec.quick with
    | some q =>
      if (s.window.isSome || who == .mine) && s.unveiled m && decide (q.units ≤ (s.player who).effectsLeft) &&
          !(q.perCopy && m.quickUsed) &&
          !(q.nameOnce && s.used.contains (who, m.name, .quick)) &&
          s.quickOk who m q && decide (s.topSpeed ≤ 2) && !(s.player who).locked.contains m.name &&
          (s.ignTributesOk i q.cost ts who && (s.kinOk q.trigger (q.cost.handCost.discarded ts (s.player who)) &&
            !(s.player who).handSpent q m.toCard)) then
        let e := s.quickEval who q ts
        let s3 := s.payQuick who i q ts
        let fires := if q.send then [] else discardFires who false false (q.cost.handCost.discarded ts (s.player who))
        if (s3.rangeFor t && s3.mateFor who e q.follow t) &&
            s.aimPaid s3 q.cost.detaches (.of who none false e (some m.id)) e t then
          match s3.refFor who e t with
          | some r =>
            let link : Link := { who, card := none, effect := (e.named (some m.id)).bound r,
                                 speed := 2, isTrap := false,
                                 ref := q.effect.quickRef m.id r,
                                 after := (s3.pending ++ fires).filter fun p => !p.misses, mon := some m.id,
                                 negated := m.muted, follow := q.follow,
                                 body := some { card := m.toCard, place := .field, mon := some m },
                                 cues := s.cuesOf s3 who }
            some { s3 with pending := [], chain := link :: s3.chainShift who (q.cost.handCost.exiled ts),
                           window := some (s.window.getD .activation), priority := who.other, passes := 0,
                           used := if q.nameOnce then (who, m.name, .quick) :: s3.used else s3.used }
          | none => none
        else none
      else none
    | none => none
  | none => none

/-- `p` 的第 `i` 只怪兽 `m` 的效果的代价 `c` 的所有选法（`IgnCost.choices`） -/
def Player.payWays (p : Player) (i : Nat) (m : Monster) (c : IgnCost) : List (List Nat) :=
  c.choices i p.monsters.length m.xyzMats.length p.hand.length p.grave.length (·.choices p)

/-- 有优先权的一方第 `i` 只怪兽的诱发即时效果是必发的（`QuickAbility.forced`） -/
def State.forcedAt (s : State) (i : Nat) : Bool :=
  match (s.player s.priority).monsters[i]? with
  | some m =>
    match m.spec.quick with
    | some q => q.forced
    | none => false
  | none => false

/-- 有优先权的一方现在必须发动必发的诱发即时效果：有这样的效果现在能发动（代价的某种选法、某个对象） -/
def State.mustQuick (s : State) : Bool :=
  (List.range (s.player s.priority).monsters.length).any fun i =>
    s.forcedAt i &&
      match (s.player s.priority).monsters[i]? with
      | some m =>
        match m.spec.quick with
        | some q =>
          ((s.player s.priority).payWays i m q.cost).any fun ds =>
            (s.payQuick s.priority i q ds).targetChoices.any fun t => (s.quickEffect i t ds).isSome
        | none => false
      | none => false

/-- 发动必发的诱发即时效果的动作 -/
def Action.forcedQuick (s : State) : Action → Bool
  | .quick i _ _ => s.forcedAt i
  | _ => false

/-! ## 把自己特殊召唤的效果 -/

/-- 手卡或者墓地的第 `i` 张卡 -/
def Player.riserCard (p : Player) (g : Bool) (i : Nat) : Option Card := if g then p.grave[i]? else p.hand[i]?

/-- 拿开的卡 `c` 放回手卡或者墓地（最后面；卡的顺序在这里没有意义） -/
def Player.putBack (p : Player) (g : Bool) (c : Card) : Player :=
  if g then { p with grave := p.grave ++ [c] } else { p with hand := p.hand ++ [c] }

/-- 发动把自己特殊召唤的效果 `r`、支付代价 `d` 之后的玩家：用掉 `Player.effectsLeft`（`Rise.units`）；这张卡 `c` 还在原来的地方 -/
def Player.risePaid (p : Player) (g : Bool) (i : Nat) (c : Card) (r : Rise) (d : List Nat) : Player :=
  (r.cost.pay d ((p.without g i).spend r.units)).putBack g c

/-- 回合玩家发动把自己特殊召唤的效果 `r`、支付代价 `d` 之后的局面：作为代价的场上的卡也离场了（`State.payTributes`） -/
def State.risePaid (s : State) (g : Bool) (i : Nat) (c : Card) (r : Rise) (d : List Nat) : State :=
  (s.modifyPlayer .mine (·.risePaid g i c r d)).payTributes .mine r.cost d

/-- 支付代价之后卡 `c` 在哪里（`Player.putBack`） -/
def Player.riseAt (p : Player) (g : Bool) : RiseAt := if g then .grave (p.grave.length - 1) else .hand

/-- 先处理的效果会让自己场上的对象离场的话（弹回手卡），空出来的格子也算（ygopro 的 `Duel.GetMZoneCount(tp,tc)`） -/
def State.riseRoom (s : State) (r : Rise) (x : Option Ref) : Bool :=
  let ms := match r.effect, x with
    | .bounce .., some (.monster id) => if r.first then s.me.monsters.filter (·.id != id) else s.me.monsters
    | _, _ => s.me.monsters
  placeOk .mine ms s.opp.monsters false false .main

/-- 特殊召唤之后接着处理的效果（`Rise.follow`），`cs` 是作为代价选的卡（`Rise.fee`） -/
def Rise.after (r : Rise) (cs : List Card) : Option Follow :=
  match r.fee with
  | .none => r.follow
  | .level => r.follow.map (·.raise (cs.map Card.stars).sum)
  | .only f => if cs.any f.matches then r.follow else none

/-- 不能用自己的效果把自己特殊召唤的卡：效果这回合无效的（`Card.dull`），和没有正规召唤过（`Card.proper`）的额外卡组的怪兽
（喷气战士：召唤被无效、直接从额外卡组送去墓地的话，在墓地不能发动；ygopro 的 `EFFECT_REVIVE_LIMIT`）。
「这张卡不能通常召唤」的怪兽（影蜥蜴）用自己的效果特殊召唤就是它的正规的召唤方法，不受影响 -/
def Card.stuck (c : Card) : Bool := c.dull == some true || c.isExtra && !c.proper

/-- 回合玩家现在能发动卡 `c`（手卡，或者 `g` 为真时墓地的第 `i` 张）把自己特殊召唤的效果 `r`、支付代价 `d` 吗
（对象、放得下另外看）：自己的主要阶段、开放状态下，不是诱发效果（`Rise.on`），这张卡能从这里发动（`Rise.hand`、`Rise.grave`），条件（`State.procCond`），
「1 回合 1 次」（`State.used`、`State.shareUsed`），这回合能特殊召唤这张卡（`State.maySpecial`）、能发动怪兽的效果（`State.gagged`、
`Player.locked`），「发动和处理」的条件（`Need.ok`），代价（`Cost.ok`），还能发动的次数（`Player.effectsLeft`） -/
def State.riseOk (s : State) (g : Bool) (i : Nat) (c : Card) (r : Rise) (d : List Nat) : Bool :=
  s.isMain && s.isOpen && r.on.isNone && (if g then r.grave else r.hand) && (!r.old || c.old) &&
    s.procCond r.cond &&
    !(r.once && s.used.contains (.mine, c.name, .rise)) && !(s.me.locked.contains c.name || s.shareUsed .mine c) &&
    !s.gagged .mine (.fx false) && s.maySpecial .mine c .effect && (!c.stuck && c.needs.ok s .mine none c) &&
    decide (r.units ≤ s.me.effectsLeft) && r.cost.ok (s.me.without g i) d

/-- **发动把自己特殊召唤的效果**（`Rise`、`Action.rise`）：回合玩家自己的第 `i` 张手卡（`g` 为真时是墓地的第 `i` 张卡）。
支付代价 `d`（不算这张卡的编号），选对象 `t`（支付代价之后的位置），加入连锁，打开响应窗口，对手先得到优先权。
这张卡留在手卡、墓地，结算时特殊召唤（`State.riseBody`）。作为代价丢弃的手卡、离场的卡诱发的效果等这一环结算之后再发动 -/
def State.rise (s : State) (g : Bool) (i : Nat) (t : Option Target) (d : List Nat) : Option State :=
  match s.me.riserCard g i with
  | none => none
  | some c =>
    match c.kind with
    | .monster spec =>
      match spec.rise with
      | none => none
      | some r =>
        if s.riseOk g i c r d then
          let s1 := s.risePaid g i c r d
          match s1.refFor .mine r.effect t with
          | none => none
          | some x =>
            if s1.rangeFor t && s1.aimOk (.of .mine none false r.effect) r.effect t && s1.riseRoom r x then
              let fires := if r.send then [] else discardFires .mine false false (r.cost.discarded d (s.me.without g i))
              let link : Link := { who := .mine, card := none, effect := r.effect, speed := 1, isTrap := false,
                                   ref := x, after := (s1.pending ++ fires).filter fun p => !p.misses,
                                   follow := r.after (r.cost.chosen d (s.me.without g i)),
                                   rise := some { card := c, place := (s.me.risePaid g i c r d).riseAt g, rise := r },
                                   cues := s.cuesOf s1 .mine }
              some { s1 with chain := link :: s.chain, window := some .activation, priority := .opp, passes := 0,
                             pending := [], used := if r.once then (.mine, c.name, .rise) :: s.used else s.used }
            else none
        else none
    | _ => none

/-! ## 场上的魔法陷阱卡自己的效果 -/

/-- 场上的魔法陷阱卡的效果的咒文速度：起动效果（`Trigger.main`）1，诱发即时效果 2 -/
def FieldFx.speed (f : FieldFx) : Nat := if f.trigger == .main then 1 else 2

/-- 场上的魔法陷阱卡的效果的代价能是什么（`FieldFx.cost`）：把场上的魔法陷阱卡送去墓地的不行（`Cost.pick` 只能选怪兽卡） -/
def Cost.fieldOk : Cost → Bool
  | .sendST .. | .detach _ => false
  | .pick k => k.f.sort == .monster
  | _ => true

/-- `who` 现在在 `t` 说的阶段吗（`FieldTime`） -/
def State.fieldTime (s : State) (who : Side) : FieldTime → Bool
  | .any => true
  | .main => s.phase != .battle
  | .mainOrFoeBattle => (s.phase == .battle) == (who == .opp)

/-- 发动的时候没有代价、对象、处理的永续陷阱（不会直接盖放回去，`Card.resets`）：盖放的这样的卡发动时可以同时用它自己的一个诱发即时效果
（`Card.fieldFx`、`State.setWith`；ygopro 的 `field::get_cteffect`） -/
def Card.blank (c : Card) : Bool :=
  match c.kind with
  | .trap .continuous .free .nothing .none _ => c.alt.isEmpty && !c.resets
  | _ => false

/-- 现在的窗口是哪件事的响应窗口（召唤成功、选择了攻击对象、攻击宣言；`Happening`），别的窗口没有。规则上的特殊召唤的方法看最后的特殊召唤的
记录（`Player.specials`），从哪里特殊召唤的看怪兽记着的（`Monster.sp`） -/
def State.windowNews (s : State) : List Happening :=
  match s.window with
  | some (.summoned id flip) =>
    [.arrive (if flip then .flip else .normal) ((s.me.monsters.filter (·.id == id)).map (Side.mine, ·))]
  | some (.special id) =>
    let ms := s.me.monsters.filter (id ≤ ·.id)
    let from' := fun (b : Birth) => ms.any (·.sp == some b)
    [.arrive (.special ((s.me.specials.getLast?.map (·.how)).getD .effect) (from' .hand)
      (if from' .grave then some .mine else none) .mine (from' .deck)) (ms.map (Side.mine, ·))]
  | some .attackDeclared => (s.fighter .opp).toList.map (.aimed .opp) ++ [.attack s.fighters]
  | some (.replayed _) => (s.fighter .opp).toList.map (.aimed .opp)
  | _ => []

/-- 发动场上的魔法陷阱卡的效果 `f`，它是诱发效果（`FieldFx.on`）的话，现在的窗口（`State.windowNews`）是它的时点吗 -/
def State.onNews (s : State) (who : Side) (f : FieldFx) : Bool :=
  f.on.all fun t => s.windowNews.any (t.sees s who)

/-- 有优先权的一方发动第 `i` 张盖放的卡 `c`、同时用它自己的效果 `f`，发动这张卡行吗（那个效果的条件另外看，
`State.fieldOk`）：没有代价、对象、处理的永续陷阱（`Card.blank`），现在能发动（`State.canActivate`），
`f` 是诱发即时效果（发动时和效果处理时都要看条件的 `FieldFx.still` 除外：没有这样的永续陷阱；写着不能同时用的
`FieldFx.apart` 除外），
或者现在是时点的诱发效果（`State.onNews`） -/
def State.setWith (s : State) (i : Nat) (c : SetCard) (f : FieldFx) : Bool :=
  c.card.blank && f.trigger != .main && !(f.still || f.apart) && s.onNews s.priority f &&
    s.canActivate false i c.card none []

/-- 「这个卡名的这个效果 1 回合只能使用 1 次」的第 `k` 个效果记在哪里（`State.used`）：诱发效果和怪兽的一样 -/
def FieldFx.key (f : FieldFx) (k : Nat) : Ability := if f.on.isSome then .trigger else .field k

/-- 魔法与陷阱区的第 `i` 张卡用自己的第 `k` 个效果：表侧表示的卡记下用过了（`SetCard.spent`）；盖放的卡是发动它，
离开原来的位置（结算之后再放到场上，`State.settle`），记下卡名、誓约（和 `Player.payFor` 一样） -/
def Player.tap (p : Player) (i k : Nat) : Player :=
  match p.spellTraps[i]? with
  | some c =>
    if c.faceUp then { p with spellTraps := updateAt (fun c => { c with spent := k :: c.spent }) p.spellTraps i }
    else ((p.leave false i c.card).lockName c.card).swear c.card
  | none => p

/-- 有优先权的一方发动场上的第 `i` 张魔法陷阱卡的第 `k` 个效果 `f`、支付代价 `d` 之后的局面：用掉 `Player.effectsLeft`
（`FieldFx.units`），解放的怪兽送去墓地（`State.payTributes`）。对象在这个局面里选 -/
def State.fieldPaid (s : State) (i k : Nat) (f : FieldFx) (d : List Nat) : State :=
  (s.modifyPlayer s.priority fun p => f.cost.pay d ((p.spend f.units).tap i k)).payTributes s.priority f.cost d

/-- 支付代价之前就要有可以选的卡、对象（ygopro 的 `target` 在 `chk==0` 时）：`State.costFirstOk`；从卡组、墓地加入手卡的，
那里已经有这样的卡（融合再生机构：不能丢弃仅有的「融合」再把它加入手卡）；除外墓地的卡的也在 `State.costFirstOk` 里
（木遁封印式：解放的对方的怪兽不算） -/
def State.fieldFirst (s : State) (who : Side) (e : Effect) : Bool :=
  s.costFirstOk who e && match e with
    | .search .. => (s.refFor who e none).isSome
    | _ => true

/-- 连锁上已经有 `b`（同一名玩家发动的场上的效果）的话，卡 `c` 不能再发动效果 `f`：「这个卡名的……在同一连锁上只能发动
1 次」看卡名，「这张卡的……同一连锁上 1 次」看是不是同一张卡 -/
def FieldFx.again (f : FieldFx) (c : SetCard) (b : Base) : Bool :=
  f.chainOnce && b.card.name == c.card.name || f.chainSelf && b.id == c.id

/-- 有优先权的一方现在能发动场上的第 `i` 张魔法陷阱卡 `c` 的第 `k` 个效果 `f`、支付代价 `d` 吗（对象另外看）：时点（起动效果在
自己的主要阶段、开放状态下；诱发即时效果和速攻魔法一样，`State.triggerOk`；开放状态下只有回合玩家），这张卡表侧表示
（诱发效果不能这样发动，`FieldFx.on`），或者是盖放的、现在能发动的永续陷阱（发动的同时用它的效果，`State.setWith`），
没有「不能发动……」的限制（`State.gagged`；场上有人造人-念力震慑者的话陷阱卡的效果也不能发动，ygopro 的
`EFFECT_CANNOT_TRIGGER`），咒文速度，阶段（`FieldFx.time`），条件（`State.fieldEmpty`、`Control.holds`），
「1 回合 1 次」（`SetCard.spent`、`State.used`），「同一连锁上 1 次」（`FieldFx.again`），这回合不能发动这个卡名的效果（`Player.locked`），
还能发动的次数（`Player.effectsLeft`），代价（`Cost.fieldOk`、`Cost.ok`） -/
def State.fieldOk (s : State) (i k : Nat) (c : SetCard) (f : FieldFx) (d : List Nat) : Bool :=
  let who := s.priority
  let p := s.player who
  (s.window.isSome || who == .mine) && (s.window.isSome || f.trigger == .free || f.trigger == .main) &&
    (s.triggerOk who f.trigger && (if c.faceUp then f.on.isNone else s.setWith i c f) && !s.gagged who (.fx true) &&
      !(c.card.kind.isTrap && s.jinzoOn)) &&
    decide (s.topSpeed ≤ f.speed) &&
    (s.fieldTime who f.time && s.fieldEmpty who f && f.ifControl.all (·.holds s who)) &&
    (!(f.once && c.spent.contains k) && !(f.nameOnce && s.used.contains (who, c.card.name, f.key k)) &&
      !(s.chain.any fun l => l.who == who && l.base.any (f.again c))) &&
    !p.locked.contains c.card.name && decide (f.units ≤ p.effectsLeft) && f.cost.fieldOk && f.cost.ok p d

/-- **发动场上的魔法陷阱卡自己的效果**（`FieldFx`、`Action.activateField`）：有优先权的一方支付代价 `d`，发动魔法与陷阱区里
第 `i` 张表侧表示的卡的第 `k` 个效果，对象是 `t`（支付代价之后的局面里的位置，`State.fieldPaid`）。
连锁上加一环：卡留在场上（`Link.base` 记着它的编号），不是卡的发动（`Link.spellFx`）。第 `i` 张是盖放的永续陷阱的话
（`State.setWith`），这一环是那张卡的发动（ygopro 的 `CHAIN_ACTIVATING`：神之宣告、盗贼的七道具能无效它），
处理的是这个效果，结算之后那张卡留在场上（`State.settle`）。代价从墓地除外了卡的话，
连锁上已经记着的墓地的卡的位置跟着变（`State.chainShift`）。没有窗口的话打开一个，优先权交给另一方。
解放的怪兽、丢弃的手卡诱发的效果等这一环结算之后再发动（`Link.after`） -/
def State.activateField (s : State) (i k : Nat) (t : Option Target) (d : List Nat) : Option State :=
  let who := s.priority
  match (s.player who).spellTraps[i]? with
  | none => none
  | some c =>
    match c.card.fieldAll[k]? with
    | none => none
    | some f =>
      if s.fieldOk i k c f d then
        let s1 := s.fieldPaid i k f d
        match s1.refFor who f.effect t with
        | none => none
        | some r =>
          if s1.rangeFor t && (s1.aimOk (.of who (some c.card.kind) c.faceUp f.effect) f.effect t &&
              s.fieldFirst who f.effect) then
            let fires := if f.send then [] else discardFires who false false (f.cost.discarded d (s.player who))
            let link : Link := { who, card := if c.faceUp then none else some c.card,
                                 effect := f.effect.bound r, speed := f.speed, isTrap := !c.faceUp, ref := r,
                                 spellFx := c.faceUp, src := if c.faceUp then none else some c.id,
                                 after := (s1.pending ++ fires).filter fun p => !p.misses,
                                 negated := c.faceUp && s.auraOff c, limit := if c.faceUp then {} else c.card.limit,
                                 base := some { id := c.id, card := c.card, fx := f,
                                                spent := if c.faceUp then [] else [k] },
                                 cues := s.cuesOf s1 who }
            some { s1 with
                    chain := link :: s.chainShift who (f.cost.exiled d),
                    window := some (s.window.getD .activation), priority := who.other, passes := 0, pending := [],
                    used := if f.nameOnce then (who, c.card.name, f.key k) :: s1.used else s1.used }
          else none
      else none

/-! ### 主要阶段结束的时候 -/

/-- 只能在主要阶段发动的诱发即时效果（必发的没有这样的）。失乐之魔女 -/
def QuickAbility.inMain (q : QuickAbility) : Bool := q.mainOnly && !q.forced

/-- 只能在对方的主要阶段从手卡发动的卡（`Trigger.foeTurn`）。效果遮蒙者 -/
def Card.inMain (c : Card) : Bool :=
  match c.kind with
  | .monster m => m.handTrap.any fun x => x.1 == .foeTurn false
  | _ => false

/-- 这一方有只能在主要阶段发动的诱发即时效果吗（手卡、场上的怪兽） -/
def Player.inMain (p : Player) : Bool :=
  p.hand.any (·.inMain) || p.monsters.any fun m => m.spec.quick.any (·.inMain)

/-- **进入战斗阶段**（从主要阶段 1）：打开战斗阶段开始的窗口（`Event.battleStart`），回合玩家先行动。
ygopro 在这之前还有主要阶段结束的时点，只问对方：对方有只能在主要阶段发动的效果（`Player.inMain`）的话，
这个窗口里对方先行动，还没有人发动过东西的时候可以发动它们（`State.mainEnd`） -/
def State.toBattle (s : State) : State :=
  { { s with phase := .battle }.openWindow .battleStart with
    priority := if s.opp.inMain then .opp else .mine }

/-- **主要阶段结束的时候对方发动只能在主要阶段发动的效果**（`b`）：战斗阶段开始的窗口里还没有人发动过东西、放弃过的话
（`State.toBattle`：对方先行动），当作还在主要阶段 1。处理完之后没有打开着的窗口，回合玩家还在主要阶段 1，
可以继续做别的事，再进入战斗阶段（ygopro 也一样）。用掉对方 1 次 `Player.effectsLeft`（阶段倒回去了，
`State.mainEnd_budget`） -/
def State.mainEnd (s : State) (b : Bool) : State :=
  if b && s.window == some .battleStart && s.priority == .opp && s.passes == 0 && s.chain.isEmpty &&
      decide (0 < s.opp.effectsLeft) then
    { s with phase := .main1, window := some .activation, opp := s.opp.spend 1 }
  else s

/-- 有优先权的一方发动第 `i` 张手卡之前的局面（`State.mainEnd`） -/
def State.handNow (s : State) (i : Nat) : State :=
  s.mainEnd ((s.player s.priority).hand[i]?.any (·.inMain))

/-- 有优先权的一方发动第 `i` 只怪兽的诱发即时效果之前的局面（`State.mainEnd`） -/
def State.quickNow (s : State) (i : Nat) : State :=
  s.mainEnd ((s.player s.priority).monsters[i]?.any fun m => m.spec.quick.any (·.inMain))

/-! ## 一步 -/

/-- 回合玩家在开放状态下的动作 -/
def State.turnAction (s : State) : Action → Option State
  | .summon i ts => s.normalSummon i ts .attack
  | .set i ts => s.normalSummon i ts .faceDown
  | .changePosition i => s.changePosition i
  | .again i => s.again i
  | .toBattle =>
    if s.phase == .main1 && !s.firstTurn && !s.me.noBattle then some s.toBattle else none
  | .toMain2 => if s.phase == .battle && !s.mustAttack then some s.endBattlePhase else none
  | .attack i t => s.attack i t
  | .ignite i ts t => s.ignite i ts t
  | .extraSummon i ts d z => s.extraSummon i ts d z
  | .pendulum hs up => s.pendulum hs up
  | .scale i => s.activateScale i
  | .proc i d cs o => s.procFrom i d cs o
  | .rise g i t d => s.rise g i t d
  | _ => none

/-- 没有诱发了的效果时的动作 -/
def State.stepMain (s : State) : Action → Option State
  | .pass => s.pass
  | .activate i t d => (s.handNow i).activateFrom true i t d
  | .activateSet i t d => s.activateFrom false i t d
  | .quick i t ds => (s.quickNow i).quickEffect i t ds
  | .activateGrave i t d => s.activateGrave i t d
  | .activateField i k t d => s.activateField i k t d
  | .trigger .. => none
  | .choose _ => none
  | .attack i t =>
    if s.window == some .replay then s.reattack i t
    else if s.isOpen && s.priority == .mine then s.attack i t else none
  | a => if s.isOpen && s.priority == .mine then s.turnAction a else none

/-- 没有诱发了的效果时：有必发的诱发即时效果现在能发动的话，只能发动它（不能放弃，也不能做别的事） -/
def State.stepPrio (s : State) (a : Action) : Option State :=
  if s.mustQuick && !a.forcedQuick s then none else s.stepMain a

/-- 连锁结算停下来等着选卡时，只能选卡；有诱发了的效果时，只能处理它们 -/
def State.stepCore (s : State) (a : Action) : Option State :=
  match s.resolving with
  | some neg =>
    match a with
    | .choose t => s.chooseStep neg t
    | _ => none
  | none =>
    match s.pending with
    | p :: ps => s.pendStep p ps a
    | [] => s.stepPrio a

/-- 每个动作之后看控制权要不要恢复（`State.regrip`），「从场上离开的场合除外」的卡除外（`State.outcast`），
离场的怪兽都看过了（`State.forget`：动作之后 `State.losses` 总是空的）；因此诱发了效果、又没有打开着的窗口的话打开一个
（`dmg`：动作之前在战斗中，也就是刚刚结束的是伤害步骤） -/
def State.adjust (s : State) (dmg : Bool) : State :=
  let t := (s.regrip (!s.chain.isEmpty)).outcast.forget
  if t.window.isNone && t.hasPending then t.openTriggers dmg else t

/-- 动作 `a` 之后（`s`；之前的窗口是 `old`）规则上的召唤成功了、宣言了攻击（打开了新的窗口，`State.windowNews`），
或者盖放了怪兽的话：是哪件事（`Happening`）。这些时候都没有连锁；效果的特殊召唤在 `State.resolveLink` 里看 -/
def State.news (s : State) (old : Option Event) (a : Action) : List Happening :=
  if !s.chain.isEmpty then []
  else match a with
    | .set .. => [.arrive .set (s.me.monsters.getLast?.toList.map (Side.mine, ·))]
    | _ => if s.window == old then [] else s.windowNews

/-- 发动时支付代价的动作（`State.toll`） -/
def Action.pays : Action → Bool
  | .activate .. | .activateSet .. | .quick .. | .activateGrave .. | .activateField .. | .ignite .. | .rise .. => true
  | .trigger _ _ cs => !cs.isEmpty
  | _ => false

/-- 发动时作为代价（局面从 `s` 变成 `t`）从手卡、卡组、超量素材送去墓地、除外、回到手卡的卡：之后还要处理效果，「……时，可以……」的错过时点。
作为代价离场的怪兽在 `State.payCost` 里看过了（`State.mourn`）。`why` 是取除的超量素材的原因（`State.detached`）。
从卡组最上面除外的代价（`Cost.banishTop`：强欲而贪欲之壶）是里侧表示除外（`Fell.down`），那些卡的「被除外的场合」的效果
不能发动 -/
def State.tollNews (t s : State) (why : Gone) : List Happening :=
  if t.unburied then []
  else [.fell none (t.spilled s .mine .sent true false ++ t.spilled s .opp .sent true false ++ t.detached s .mine why ++
    t.detached s .opp why ++ (t.strayed s .sent true).map fun x => { x with down := x.from == .deck })]

/-- 动作 `a` 取除超量素材的话，是超量怪兽自己的效果的代价（`IgnCost.detach`，`Gone.released`），还是别的卡的代价
（`Cost.detach`，`Gone.sent`）。「为让超量怪兽的效果发动而取除」（`BuryHow.detached`）只看前一种 -/
def Action.detachWhy : Action → Gone
  | .ignite .. | .quick .. | .trigger .. => .released
  | _ => .sent

/-- 代价诱发的效果 `p` 放在刚发动的一环的 `Link.after` 里：那一环结算之后才能发动。诱发用掉 1 次
`Player.effectsLeft`（和 `State.noticeOne` 一样） -/
def State.tollOne (s : State) (p : Pend) : State :=
  match s.chain with
  | l :: ls =>
    if (s.player p.who).effectsLeft = 0 then s
    else { s.modifyPlayer p.who (·.spend 1) with chain := { l with after := l.after ++ [p] } :: ls }
  | [] => s

/-- 作为代价从 `side` 一方场上送去持有者的墓地的怪兽（局面从 `s` 变成 `t`；`State.feeNews`） -/
def State.offered (t s : State) (side : Side) : List Fell :=
  let n := fun (x : State) (who : Side) (m : Monster) => (x.player who).grave.countP (·.name == m.name)
  (s.player side).monsters.filterMap fun m =>
    let who := if m.foreign then side.other else side
    if m.toCard.burial.isSome && !(t.me.monsters ++ t.opp.monsters).any (·.id == m.id) &&
        decide (n s who m < n t who m) then
      some { who, side, card := m.toCard, «from» := .field, why := .released, id := m.dullId, sp := m.sp,
             up := m.faceUp }
    else none

/-- **为发动怪兽的效果作为代价送去墓地的卡**（动作 `a`，局面从 `s` 变成 `t`）：刚发动的是怪兽的效果的话，从手卡、卡组、
超量素材（`State.tollNews`）和场上（`State.offered`）送去墓地的卡的「为……怪兽的效果发动而送去墓地的场合」的效果
（`BuryHow.fee`）诱发，和别的代价一样之后还有别的事（`Fell.missed`） -/
def State.feeNews (t s : State) (a : Action) : List Happening :=
  if t.unburied then []
  else match t.chain with
    | l :: _ =>
      if l.card.isSome || l.spellFx then []
      else ((t.doerCard l).filter (·.isMonster)).toList.map fun c =>
        .fell none ((((t.tollNews s a.detachWhy).flatMap Happening.cards).filter (·.grave) ++
          (t.offered s .mine ++ t.offered s .opp)).map fun x =>
            { x with missed := true, cause := .fee c })
    | [] => []

/-- **作为发动的代价送去墓地的卡**（动作 `a`，局面从 `s` 变成 `t`）：它们自己的「这张卡被送去墓地的场合」的效果
（`MonsterSpec.burial`；「为发动怪兽的效果」的见 `State.feeNews`）、看「卡被送去墓地时」的别的卡的效果（`FieldWhen.sent`）
诱发（`State.notices`），等这一环结算之后
再发动（`State.tollOne`） -/
def State.toll (t s : State) (a : Action) : State :=
  if a.pays then ((t.tollNews s a.detachWhy ++ t.feeNews s a).flatMap t.notices).foldl State.tollOne t else t

/-- 执行一个动作（`State.stepCore`），发动的代价把有「被送去墓地的场合」的效果的卡送去墓地的话它们诱发（`State.toll`），
规则上的召唤成功、攻击宣言的时候场上的魔法陷阱卡的效果诱发（`State.news`、`State.notice`），最后看控制权（`State.adjust`）。决斗已经结束时不能再做任何事。 -/
def State.step (s : State) (a : Action) : Option State :=
  if s.gameOver then none
  else (s.stepCore a).map fun t => ((t.toll s a).notice (t.news s.window a)).adjust s.battle.isSome

/-- 依次执行一串动作（双方的动作按优先权交替出现在里面） -/
def State.run (s : State) : List Action → Option State
  | [] => some s
  | a :: as =>
    match s.step a with
    | none => none
    | some s' => s'.run as

end YuGiOh
