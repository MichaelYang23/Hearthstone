import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 76～100

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 76：独奏的第1乐章

手卡是独奏的第1乐章和死者苏生，卡组里有幻奏的音女 阿莉娅（4 星，1600 攻）；墓地里有幻奏的音姬 天才之莫扎特
（2600 攻）和青眼白龙（3000 攻）。自己场上什么都没有，对手 4200 基本分，场上也什么都没有。

独奏的第1乐章叫出阿莉娅之后，死者苏生不能叫青眼白龙，只能叫莫扎特（「幻奏」怪兽）：1600 + 2600 = 4200。
先用死者苏生的话场上就有怪兽了，独奏的第1乐章不能发动。
没有「不能特殊召唤」的限制的话（假想的卡）：1600 + 3000 = 4600。 -/

/-- 幻奏的音女 阿莉娅（Aria the Melodious Diva）· 效果怪兽 · 密码 40502912

只要特殊召唤的这张卡在怪兽区域存在，自己场上的「幻奏」怪兽不会成为效果的对象，不会被战斗破坏。

导入不了（模型没有这种效果），这里照着它的数值写：残局 76 里对手什么都没有，用不到它的效果。
差分测试把它当作真卡（`DiffTest.standIns`）。 -/
def ariaTheMelodiousDiva : Card :=
  { name := "幻奏的音女 阿莉娅",
    kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .fairy, attr := .light },
    series := ["Melodious"] }

def puzzle76 (solo : Card) (lp : Nat) : State :=
  State.setup { hand := [solo, monsterReborn], deck := [ariaTheMelodiousDiva],
                grave := [mozartaTheMelodiousMaestra, blueEyesWhiteDragon] } { lp }

/-- 独奏的第1乐章叫出阿莉娅；死者苏生叫莫扎特；两只直接攻击 -/
theorem puzzle76_line :
    (puzzle76 c1stMovementSolo 4200).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle76_wins : (puzzle76 c1stMovementSolo 4200).Wins := by win_search

theorem puzzle76_lp4201 : ¬ (puzzle76 c1stMovementSolo 4201).Wins := by no_win_search

/-- 独奏的第1乐章结算之后：死者苏生能叫莫扎特，不能叫青眼白龙 -/
theorem puzzle76_after :
    ((puzzle76 c1stMovementSolo 4200).run [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.oaths,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome, (s.step (.activate 0 (some (.grave .mine 1)))).isSome)) =
      some (["幻奏的音女 阿莉娅"], [{ noSpecial := true, spExcept := some { series := some "Melodious" } }],
        true, false) := by decide

/-- 先用死者苏生叫莫扎特的话，特殊召唤的是「幻奏」怪兽，限制挡不住；但是场上有怪兽了，独奏的第1乐章不能发动 -/
theorem puzzle76_reborn_first :
    ((puzzle76 c1stMovementSolo 4200).run [.activate 1 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.oathOk .mine c1stMovementSolo.oath,
        (s.step (.activate 0 none)).isSome)) =
      some (["幻奏的音姬 天才之莫扎特"], true, false) := by decide

/-- 没有「不能特殊召唤」的假想的独奏的第1乐章：1600 + 3000 = 4600 -/
theorem puzzle76_no_oath : (puzzle76 { c1stMovementSolo with oath := {} } 4600).Wins := by win_search

/-! # 第二十四部分：按召唤方法算的例外

我我我学园的紧急联络网（只有对方场上才有怪兽存在的场合才能发动。从卡组把 1 只「我我我」怪兽特殊召唤。
这张卡发动的回合，自己不能作超量召唤以外的特殊召唤）这样的限制，例外按**召唤方法**算（`Oath.spHows`）：

* 超量召唤不受限制（`Oath.forbids_how`）；这回合的特殊召唤都是超量召唤的话，照样能发动（`State.oathOk_hows`）；
* 这张卡自己的效果的特殊召唤也不受限制（「其他的怪兽」「这张卡的效果以外」，`Oath.spSelf`）：结算的时候暂时去掉
  这一次发动记下的限制（`State.lift_maySpecial`），另一次发动记下的同样的限制照样算（`State.lift_other_copy`）。
  ygopro 里限制是发动时登记的一个效果，比较的是特殊召唤它的效果是不是这次发动的效果；
  发动之前的条件不管这个例外：这回合效果的特殊召唤，哪张卡的效果都算（`State.oathOk_hows`）；
* 「不能从额外卡组特殊召唤」只限制融合、同调、超量、连接召唤（`Oath.spExtra`、`Oath.forbids_effect`、
  `State.oathOk_extra`）；「除了从额外卡组以外」反过来，例外是这四种方法。

所以这回合的每一次特殊召唤都记着方法（`Special`）：效果从卡组、手卡、墓地特殊召唤是 `.effect`，
融合召唤（融合魔法的效果）是 `.fusion`，同调、超量、连接召唤各是自己的方法（`ExtraKind.spHow`）。

「只有对方场上才有怪兽存在的场合」：对方场上有怪兽，自己场上没有怪兽（`Card.ifNoMonsters` 加上
`Card.ifOppMonsters`，`State.cond_no_activate_opp`）。和「自己场上没有怪兽」一样只在发动的时候看。 -/

/-! ## 残局 77：紧急联络网

对手场上有暗魔界的战士 暗黑之剑（1800 攻）。自己场上什么都没有；手卡是我我我学园的紧急联络网、死者苏生和
磁石战士α（4 星，1400 攻），卡组里有我我我守卫者（4 星，1500 攻），墓地里有北风与太阳（3 星，1000 攻），
额外卡组是宝石骑士·珍珠（4 阶，2 只 4 星怪兽，2600 攻）。对手 800 基本分。

自己的怪兽谁都打不过暗黑之剑，只有超量召唤的宝石骑士·珍珠可以：2600 − 1800 = 800。
紧急联络网要在自己场上没有怪兽的时候发动，所以必须最先发动；叫出我我我守卫者（这张卡自己的效果，不受限制），
通常召唤磁石战士α，两只超量召唤宝石骑士·珍珠（超量召唤，不受限制）。死者苏生这之后不能发动。
先用死者苏生的话，自己场上有了怪兽，这回合也有了超量召唤以外的特殊召唤，紧急联络网不能发动。
没有这个限制的话（假想的卡）：超量召唤之后再苏生北风与太阳直接攻击，800 + 1000 = 1800。 -/

/-- 我我我守卫者（Gagaga Gardna）· 地属性 · 战士族 · 4 星 · 攻 1500 / 守 2000 · 效果怪兽 · 密码 12423762

对方怪兽的直接攻击宣言时，这张卡可以从手卡特殊召唤。此外，这张卡被选择作为攻击对象时，可以丢弃1张手卡，
这张卡不会被那次战斗破坏。

导入不了（模型没有这种效果），这里照着它的数值写：残局 77 里它从卡组出来当超量素材，对手不攻击，用不到它的效果。
差分测试把它当作真卡（`DiffTest.standIns`）。 -/
def gagagaGardna : Card :=
  { name := "我我我守卫者",
    kind := .monster { level := 4, atk := 1500, dfn := 2000, race := .warrior, attr := .earth },
    series := ["Gagaga"] }

def puzzle77 (network : Card) (lp : Nat) (oppST : List SetCard := []) (oppHand : List Card := []) : State :=
  State.setup { hand := [network, monsterReborn, alphaTheMagnetWarrior], deck := [gagagaGardna],
                grave := [rayTemperature], extra := [gemKnightPearl] }
    { lp, monsters := [darkBlade.toMonster], spellTraps := oppST, hand := oppHand }

/-- 紧急联络网叫出我我我守卫者；通常召唤磁石战士α；超量召唤宝石骑士·珍珠，攻击暗黑之剑 -/
theorem puzzle77_line :
    (puzzle77 gagagaAcademyEmergencyNetwork 800).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .summon 1 [], .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle77_wins : (puzzle77 gagagaAcademyEmergencyNetwork 800).Wins := by win_search

theorem puzzle77_lp801 : ¬ (puzzle77 gagagaAcademyEmergencyNetwork 801).Wins := by no_win_search

/-- 紧急联络网结算之后：自己的效果叫出了我我我守卫者（记作效果的特殊召唤），记下了限制；
死者苏生不能发动，通常召唤照样可以 -/
theorem puzzle77_after :
    ((puzzle77 gagagaAcademyEmergencyNetwork 800).run [.activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false))]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.specials.map Special.how, s.me.oaths,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome, (s.step (.summon 1 [])).isSome)) =
      some (["我我我守卫者"], [.effect], [{ noSpecial := true, spHows := [.xyz], spSelf := true }], false, true) := by
  decide

/-- 超量召唤不受限制：宝石骑士·珍珠记作超量召唤；死者苏生还是不能发动 -/
theorem puzzle77_xyz :
    ((puzzle77 gagagaAcademyEmergencyNetwork 800).run [.activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .summon 1 [], .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.specials.map Special.how,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome)) =
      some (["宝石骑士·珍珠"], [.effect, .xyz], false) := by decide

/-- 先用死者苏生叫北风与太阳的话：自己场上有怪兽，这回合也有了超量召唤以外的特殊召唤，紧急联络网不能发动 -/
theorem puzzle77_reborn_first :
    ((puzzle77 gagagaAcademyEmergencyNetwork 800).run [.activate 1 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.condOk .mine gagagaAcademyEmergencyNetwork,
        s.oathOk .mine gagagaAcademyEmergencyNetwork.oath, (s.step (.activate 0 none)).isSome)) =
      some (["北风与太阳"], false, false, false) := by decide

/-- 没有「这张卡的效果以外」的话（假想的卡），这张卡发动时记下的限制会挡住它自己的效果：什么也叫不出来 -/
theorem puzzle77_no_self :
    ((puzzle77 { gagagaAcademyEmergencyNetwork with oath := { noSpecial := true, spHows := [.xyz] } } 800).run
      [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.deck.map Card.name)) =
      some ([], ["我我我守卫者"]) := by decide

/-- 对方场上没有怪兽的话不能发动 -/
theorem puzzle77_opp_empty :
    ((State.setup { hand := [gagagaAcademyEmergencyNetwork], deck := [gagagaGardna] } { lp := 800 }).step
      (.activate 0 none)).isSome = false := by decide

/-- 没有限制的假想的紧急联络网：超量召唤之后再苏生北风与太阳，800 + 1000 = 1800 -/
theorem puzzle77_no_oath : (puzzle77 { gagagaAcademyEmergencyNetwork with oath := {} } 1800).Wins := by win_search

/-- 对手用魔法干扰阵把紧急联络网无效的话，限制不算（「1 回合只能发动 1 张」也不算），死者苏生可以发动 -/
theorem puzzle77_negated :
    ((puzzle77 gagagaAcademyEmergencyNetwork 800 [magicJammer.toSet] [doron]).run
      [.activate 0 none, .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.grave.map Card.name, s.me.oaths, s.me.locked,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome)) =
      some (["北风与太阳", "我我我学园的紧急联络网"], [], [], true) := by decide

/-! # 第二十五部分：灵摆

**灵摆区**是魔法与陷阱区里表侧表示的灵摆怪兽卡（`Player.pzone`；残局里可以直接摆好，也可以从手卡发动，
见第二十六部分）。
两边都有卡的时候，自己的主要阶段可以**灵摆召唤**（`Action.pendulum`，每回合一次）：手卡里等级在两个刻度之间
（不含两端）的怪兽，加上额外卡组里表侧表示的灵摆怪兽（最多 1 只，放在额外怪兽区或者连接标记指着的一格），
同时特殊召唤（`State.pendulum_spec`、`State.pendulum_extra`）。召唤方法记作 `.pendulum`。

**灵摆怪兽离场**（被破坏、被解放、作为素材）时不进墓地，表侧表示加入额外卡组（`Player.put_pendulum`），
同一回合还没有灵摆召唤过的话还能再灵摆召唤出来。

**金满之壶**（自己墓地和额外卡组里表侧表示的灵摆怪兽合计 3 只回到卡组洗切，那之后抽 2 张；1 回合只能发动 1 张；
这张卡发动的回合，自己不能作灵摆召唤以外的特殊召唤）：誓约的例外是 `.pendulum` 这个召唤方法
（`Oath.forbids_exceptPendulum`）。模型不洗切卡组：回到卡组的卡放在最下面（`Player.refill`），
所以下面的残局让卡组里的卡和回去的卡都一样。 -/

/-! ## 残局 78：金满之壶

自己的灵摆区是火蛋白石头龙头领（刻度 0）和迦楼加鲁之尸炼魔（刻度 9），灵摆召唤能召唤 1～8 星的怪兽。
手卡是金满之壶和死者苏生，卡组里有 2 只曼陀林草龙（5 星，2500 攻，灵摆怪兽），墓地里有 3 只曼陀林草龙和
青眼白龙（3000 攻）。自己场上没有怪兽，对手 5000 基本分，场上也什么都没有。

金满之壶让墓地的 3 只曼陀林草龙回到卡组，抽 2 只曼陀林草龙，灵摆召唤它们：2500 + 2500 = 5000。
这之后死者苏生不能发动（灵摆召唤以外的特殊召唤）。先用死者苏生叫青眼白龙的话，金满之壶就不能发动了：只有 3000。
没有这个限制的话（假想的卡）：再苏生青眼白龙，5000 + 3000 = 8000。 -/

def puzzle78 (riches : Card) (lp : Nat) : State :=
  State.setup { hand := [riches, monsterReborn], deck := [mandragon, mandragon],
                spellTraps := [fireOpalHead.toFaceUp, gallugalludTheEndlessEnigma.toFaceUp],
                grave := [mandragon, mandragon, mandragon, blueEyesWhiteDragon] } { lp }

/-- 金满之壶让墓地的 3 只曼陀林草龙回到卡组，抽 2 张；灵摆召唤这 2 只曼陀林草龙，直接攻击 -/
theorem puzzle78_line :
    (puzzle78 potOfRiches 5000).isLethal [.activate 0 none, .pass, .pass, .choose (some (.refill [0, 1, 2] [])),
      .pendulum [(1, false), (2, false)] none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle78_wins : (puzzle78 potOfRiches 5000).Wins := by win_search

theorem puzzle78_lp5001 : ¬ (puzzle78 potOfRiches 5001).Wins := by no_win_search

/-- 金满之壶结算之后：墓地的 3 只曼陀林草龙回到卡组，抽了 2 张；记下了「灵摆召唤以外不能特殊召唤」，
这回合结算过金满之壶了 -/
theorem puzzle78_after :
    ((puzzle78 potOfRiches 5000).run [.activate 0 none, .pass, .pass, .choose (some (.refill [0, 1, 2] []))]).map
      (fun s => (s.me.hand.map Card.name, s.me.deck.length, s.me.grave.map Card.name, s.me.oaths, s.me.refilled)) =
      some (["死者苏生", "曼陀林草龙", "曼陀林草龙"], 3, ["青眼白龙", "金满之壶"],
        [{ noSpecial := true, spHows := [.pendulum false, .pendulum true] }], true) := by decide

/-- 这之后死者苏生不能发动，灵摆召唤照样可以 -/
theorem puzzle78_after_moves :
    ((puzzle78 potOfRiches 5000).run [.activate 0 none, .pass, .pass, .choose (some (.refill [0, 1, 2] []))]).map
      (fun s => ((s.step (.activate 0 (some (.grave .mine 0)))).isSome,
        (s.step (.pendulum [(1, false), (2, false)] none)).isSome)) =
      some (false, true) := by decide

/-- 灵摆召唤每回合一次：只灵摆召唤 1 只的话，另一只这回合不能再灵摆召唤了；召唤的方法记作灵摆召唤 -/
theorem puzzle78_once :
    ((puzzle78 potOfRiches 5000).run [.activate 0 none, .pass, .pass, .choose (some (.refill [0, 1, 2] [])),
      .pendulum [(1, true)] none, .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, m.pos), s.me.specials.map Special.how, s.me.pendSummoned,
        (s.step (.pendulum [(1, false)] none)).isSome)) =
      some ([("曼陀林草龙", .defense)], [.pendulum false], true, false) := by decide

/-- 先用死者苏生叫青眼白龙的话，这回合有了灵摆召唤以外的特殊召唤，金满之壶不能发动 -/
theorem puzzle78_reborn_first :
    ((puzzle78 potOfRiches 5000).run [.activate 1 (some (.grave .mine 3)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.oathOk .mine potOfRiches.oath,
        (s.step (.activate 0 none)).isSome)) =
      some (["青眼白龙"], false, false) := by decide

/-- 没有「灵摆召唤以外不能特殊召唤」的假想的金满之壶：再苏生青眼白龙，5000 + 3000 = 8000 -/
theorem puzzle78_no_oath : (puzzle78 { potOfRiches with oath := {} } 8000).Wins := by win_search

/-! ## 残局 79：回到额外卡组的灵摆怪兽

自己的灵摆区和残局 78 一样（刻度 0 和 9），场上有曼陀林草龙（2500 攻），手卡是黑洞；对手场上有青眼白龙（3000 攻），
2500 基本分。

曼陀林草龙打不过青眼白龙。黑洞把双方的怪兽全部破坏，曼陀林草龙不进墓地，表侧表示加入额外卡组；
这回合还没有灵摆召唤过，从额外卡组把它灵摆召唤到额外怪兽区，直接攻击：2500。 -/

def puzzle79 (lp : Nat) : State :=
  State.setup { hand := [darkHole], monsters := [mandragon.toMonster],
                spellTraps := [fireOpalHead.toFaceUp, gallugalludTheEndlessEnigma.toFaceUp] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 黑洞；从额外卡组灵摆召唤曼陀林草龙；直接攻击 -/
theorem puzzle79_line :
    (puzzle79 2500).isLethal [.activate 0 none, .pass, .pass, .pendulum [] (some (0, false, .emz false)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle79_wins : (puzzle79 2500).Wins := by win_search

theorem puzzle79_lp2501 : ¬ (puzzle79 2501).Wins := by no_win_search

/-- 黑洞结算之后：曼陀林草龙表侧表示加入了额外卡组，墓地里只有黑洞；青眼白龙进了对手的墓地 -/
theorem puzzle79_after :
    ((puzzle79 2500).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.extraUp.map Card.name, s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (["曼陀林草龙"], ["黑洞"], ["青眼白龙"]) := by decide

/-- 被战斗破坏也一样：曼陀林草龙攻击青眼白龙被破坏，表侧表示加入额外卡组 -/
theorem puzzle79_battle :
    ((puzzle79 2500).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.extraUp.map Card.name, s.me.grave.length, s.me.lp)) =
      some (0, ["曼陀林草龙"], 0, 7500) := by decide

/-! # 第二十六部分：把灵摆怪兽卡发动到灵摆区

自己的主要阶段、开放状态下，灵摆区不到两张的话，可以把手卡的灵摆怪兽卡**当作魔法卡发动**到灵摆区
（`Action.scale`，`State.activateScale_isSome`；灵摆区已经有两张就不行，`State.activateScale_full`）。
它是咒文速度 1 的魔法卡的发动：加入连锁，对手可以用「魔法卡发动时」的卡连锁（`State.activateScale_spell`），
结算之后这张卡表侧表示在灵摆区（`State.resolveBody_scale`）。发动被无效的话被破坏：这时它还在连锁上，
不算场上的卡，所以和别的魔法卡一样送去墓地，不加入额外卡组（`State.resolveBody_scale_negated`）。 -/

/-! ## 残局 80：选哪张当刻度

自己的灵摆区有火蛋白石头龙头领（刻度 0），另一边空着。手卡是迦楼加鲁之尸炼魔（刻度 9，6 星 2000 攻）、
闪光之骑士（刻度 7，4 星 1800 攻）和青眼白龙（8 星 3000 攻）。对手 4800 基本分，场上什么都没有。

把迦楼加鲁之尸炼魔发动到灵摆区：刻度 0 和 9，能灵摆召唤 1～8 星，闪光之骑士和青眼白龙一起灵摆召唤，
1800 + 3000 = 4800。把闪光之骑士当刻度的话只能召唤 1～6 星：只有迦楼加鲁之尸炼魔，2000。 -/

def puzzle80 (lp : Nat) : State :=
  State.setup { hand := [gallugalludTheEndlessEnigma, flashKnight, blueEyesWhiteDragon],
                spellTraps := [fireOpalHead.toFaceUp] } { lp }

/-- 把迦楼加鲁之尸炼魔发动到灵摆区；灵摆召唤闪光之骑士和青眼白龙，直接攻击 -/
theorem puzzle80_line :
    (puzzle80 4800).isLethal [.scale 0, .pass, .pass, .pendulum [(0, false), (1, false)] none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle80_wins : (puzzle80 4800).Wins := by win_search

theorem puzzle80_lp4801 : ¬ (puzzle80 4801).Wins := by no_win_search

/-- 发动之后、结算之前：这张卡离开了手卡，在连锁上（还不在灵摆区），对手有优先权 -/
theorem puzzle80_chain :
    ((puzzle80 4800).run [.scale 0]).map
      (fun s => (s.me.hand.map Card.name, s.me.pzone.map Card.name, s.chain.map Link.card, s.priority)) =
      some (["闪光之骑士", "青眼白龙"], ["火蛋白石头龙头领"], [some gallugalludTheEndlessEnigma], .opp) := by decide

/-- 结算之后：迦楼加鲁之尸炼魔在灵摆区，刻度是 0 和 9；灵摆区满了，闪光之骑士不能再发动到灵摆区 -/
theorem puzzle80_after :
    ((puzzle80 4800).run [.scale 0, .pass, .pass]).map
      (fun s => (s.me.pzone.map Card.name, s.me.pendRange, s.me.grave.length, (s.step (.scale 0)).isSome)) =
      some (["火蛋白石头龙头领", "迦楼加鲁之尸炼魔"], some (0, 9), 0, false) := by decide

/-- 把闪光之骑士当刻度的话：刻度 0 和 7，青眼白龙（8 星）不能灵摆召唤，迦楼加鲁之尸炼魔（6 星）可以 -/
theorem puzzle80_wrong_scale :
    ((puzzle80 4800).run [.scale 1, .pass, .pass]).map
      (fun s => (s.me.pendRange, (s.step (.pendulum [(1, false)] none)).isSome,
        (s.step (.pendulum [(0, false)] none)).isSome)) =
      some (some (0, 7), false, true) := by decide

/-! ## 残局 81：魔法干扰阵

和残局 80 一样，不过对手盖放着魔法干扰阵（魔法卡发动时，丢弃 1 张手卡，那次发动无效并破坏），手卡有 1 张可以丢弃。

先发动迦楼加鲁之尸炼魔的话，对手会无效它：它送去墓地（不加入额外卡组），剩下的最多是通常召唤闪光之骑士，1800。
要先把闪光之骑士发动到灵摆区：对手无效它的话，迦楼加鲁之尸炼魔照样当刻度 9，灵摆召唤青眼白龙，3000；
所以对手不会无效它。刻度 0 和 7，灵摆召唤迦楼加鲁之尸炼魔（6 星），2000。 -/

def puzzle81 (lp : Nat) : State :=
  State.setup { hand := [gallugalludTheEndlessEnigma, flashKnight, blueEyesWhiteDragon],
                spellTraps := [fireOpalHead.toFaceUp] }
    { lp, hand := [blueEyesWhiteDragon], spellTraps := [magicJammer.toSet] }

/-- 把闪光之骑士发动到灵摆区，对手不无效；灵摆召唤迦楼加鲁之尸炼魔，直接攻击 -/
theorem puzzle81_line :
    (puzzle81 2000).isLethal [.scale 1, .pass, .pass, .pendulum [(0, false)] none, .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle81_wins : (puzzle81 2000).Wins := by win_search

theorem puzzle81_lp2001 : ¬ (puzzle81 2001).Wins := by no_win_search

/-- 先发动迦楼加鲁之尸炼魔、被魔法干扰阵无效：它送去墓地，不加入额外卡组；灵摆区还是只有一张；
对手丢弃的青眼白龙和魔法干扰阵进了对手的墓地 -/
theorem puzzle81_negated :
    ((puzzle81 2000).run [.scale 0, .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.grave.map Card.name, s.me.extraUp.length, s.me.pzone.map Card.name, s.opp.grave.map Card.name)) =
      some (["迦楼加鲁之尸炼魔"], 0, ["火蛋白石头龙头领"], ["青眼白龙", "魔法干扰阵"]) := by decide

/-- 先发动迦楼加鲁之尸炼魔的话：被无效之后最多打出 1800（通常召唤闪光之骑士） -/
theorem puzzle81_wrong_order :
    [1800, 1801].map (fun lp => ((puzzle81 lp).run [.scale 0, .activateSet 0 none [0], .pass, .pass]).map
      State.hasWin) = [some true, some false] := by decide +kernel

/-- 对手无效闪光之骑士的话：迦楼加鲁之尸炼魔当刻度，灵摆召唤青眼白龙，能打出 3000 -/
theorem puzzle81_negate_flash :
    [3000, 3001].map (fun lp => ((puzzle81 lp).run [.scale 1, .activateSet 0 none [0], .pass, .pass]).map
      State.hasWin) = [some true, some false] := by decide +kernel

/-! # 第二十七部分：以自己墓地满足条件的怪兽为对象特殊召唤

死者苏生以双方墓地任意 1 只怪兽为对象；苏生纹章（「纹章兽」怪兽）、银龙的轰咆（龙族通常怪兽）、
真红眼之魂（「真红眼」怪兽）这类卡只能以**自己墓地满足条件的**怪兽为对象（`Effect.reborn` 的 `own` 和 `f`；
`State.refFor_reborn_filter`、`State.refFor_reborn_own`）。条件看的是卡上原本的数值（`CardFilter.matches`）。
银龙的轰咆还写着「这个卡名的卡在 1 回合只能发动 1 张」（`Card.once`）。

墓地的卡没有编号，连锁上的一环记的是对象在墓地里的位置。连锁上先结算的环让墓地前面的卡离开的话，
对象的位置往前挪；对象自己离开了墓地的话，后结算的环失去对象（`State.graveOut`、`graveIdx`）。 -/

/-! ## 残局 82：银龙的轰咆只能发动 1 张

手卡是 2 张银龙的轰咆（速攻魔法），墓地有宇宙女王（魔法师族通常怪兽，2900 攻）、三角魔龙（龙族通常怪兽，2850 攻）
和真红眼黑龙（龙族通常怪兽，2400 攻）。对手 2850 基本分，场上什么都没有。

宇宙女王不是龙族，不能作为对象；银龙的轰咆 1 回合只能发动 1 张，三角魔龙和真红眼黑龙不能都特殊召唤。
以三角魔龙为对象，2850。 -/

def puzzle82 (lp : Nat) : State :=
  State.setup { hand := [silversCry, silversCry], grave := [cosmoQueen, triHornedDragon, redEyesBlackDragon] } { lp }

/-- 银龙的轰咆以三角魔龙为对象，特殊召唤，直接攻击 -/
theorem puzzle82_line :
    (puzzle82 2850).isLethal [.activate 0 (some (.grave .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle82_wins : (puzzle82 2850).Wins := by win_search

theorem puzzle82_lp2851 : ¬ (puzzle82 2851).Wins := by no_win_search

/-- 银龙的轰咆不能以宇宙女王为对象，可以以三角魔龙、真红眼黑龙为对象 -/
theorem puzzle82_filter :
    [0, 1, 2].map (fun i => ((puzzle82 2850).step (.activate 0 (some (.grave .mine i)))).isSome) =
      [false, true, true] := by decide

/-- 结算之后：三角魔龙在场上，第 1 张银龙的轰咆在墓地；另 1 张银龙的轰咆这回合不能再发动，
以宇宙女王、真红眼黑龙为对象都不行 -/
theorem puzzle82_once :
    ((puzzle82 2850).run [.activate 0 (some (.grave .mine 1)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name,
        [0, 1].map fun i => (s.step (.activate 0 (some (.grave .mine i)))).isSome)) =
      some (["三角魔龙"], ["宇宙女王", "真红眼黑龙", "银龙的轰咆"], [false, false]) := by decide

/-! ## 残局 83：哪张卡复活哪只

和残局 82 一样，不过手卡只有 1 张银龙的轰咆，自己场上盖放着真红眼之魂（通常陷阱：以自己墓地 1 只「真红眼」怪兽
为对象，特殊召唤）。对手 5250 基本分。

真红眼之魂只能以真红眼黑龙为对象，所以银龙的轰咆要以三角魔龙为对象：2850 + 2400 = 5250。
银龙的轰咆以真红眼黑龙为对象的话，真红眼之魂就没有对象了，只有 2400。 -/

def puzzle83 (lp : Nat) : State :=
  State.setup { hand := [silversCry], spellTraps := [redEyesSpirit.toSet],
                grave := [cosmoQueen, triHornedDragon, redEyesBlackDragon] } { lp }

/-- 银龙的轰咆以三角魔龙为对象，真红眼之魂以真红眼黑龙为对象，两只直接攻击 -/
theorem puzzle83_line :
    (puzzle83 5250).isLethal [.activate 0 (some (.grave .mine 1)), .pass, .pass,
      .activateSet 0 (some (.grave .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle83_wins : (puzzle83 5250).Wins := by win_search

theorem puzzle83_lp5251 : ¬ (puzzle83 5251).Wins := by no_win_search

/-- 真红眼之魂只能以「真红眼」怪兽为对象：宇宙女王、三角魔龙都不行 -/
theorem puzzle83_filter :
    [0, 1, 2].map (fun i => ((puzzle83 5250).step (.activateSet 0 (some (.grave .mine i)))).isSome) =
      [false, false, true] := by decide

/-- 银龙的轰咆以真红眼黑龙为对象的话：最多打出 2400 -/
theorem puzzle83_wrong_target :
    [2400, 2401].map (fun lp => ((puzzle83 lp).run [.activate 0 (some (.grave .mine 2)), .pass, .pass]).map
      State.hasWin) = [some true, some false] := by decide +kernel

/-- 先发动真红眼之魂（以真红眼黑龙为对象），再连锁银龙的轰咆（以三角魔龙为对象）：银龙的轰咆先结算，
三角魔龙离开墓地，真红眼黑龙在墓地里的位置往前挪了一格，真红眼之魂照样特殊召唤它（`graveIdx_before`）；
连锁结算完，离开墓地的记录清空 -/
theorem puzzle83_chain :
    ((puzzle83 5250).run [.activateSet 0 (some (.grave .mine 2)), .pass, .activate 0 (some (.grave .mine 1)), .pass,
      .pass]).map (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name, s.graveOut)) =
      some (["三角魔龙", "真红眼黑龙"], ["宇宙女王", "银龙的轰咆", "真红眼之魂"], []) := by decide

/-- 两张卡都以真红眼黑龙为对象的话：先结算的银龙的轰咆特殊召唤它，真红眼之魂失去对象，
墓地里的三角魔龙不会被当成对象（`graveIdx_self`） -/
theorem puzzle83_same_target :
    ((puzzle83 5250).run [.activateSet 0 (some (.grave .mine 2)), .pass, .activate 0 (some (.grave .mine 2)), .pass,
      .pass]).map (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name)) =
      some (["真红眼黑龙"], ["宇宙女王", "三角魔龙", "银龙的轰咆", "真红眼之魂"]) := by decide

/-! # 第二十八部分：破坏场上的卡

「破坏场上全部的战士族怪兽」（战士抹杀、神之息吹）这样的卡只破坏表侧表示的、满足条件的怪兽：里侧表示的怪兽
看不出种族，不会被破坏，也不算（范围里没有的话不能发动，`State.refFor_destroyMonsters_none`）。
以场上的卡为对象破坏的效果，对象的条件写在 `FieldFilter` 里：哪一方的卡、怪兽还是魔法陷阱卡、表侧表示还是盖放的卡
（地帝 格兰玛格「盖放的卡」，龙卷「表侧表示的魔法·陷阱卡」；`State.refFor_destroyCard_side`、
`State.refFor_destroyCard_face`、`State.refFor_destroyCard_kind`），结算时对象的表示形式变了的话不破坏
（`State.resolve_destroyCard_flipped`）。千把刀这样「自己场上有「黑魔术师」存在的场合才能发动」的卡，
要有表侧表示的那只怪兽（`Card.ifControl`，`State.cond_no_activate_ctl`）。 -/

/-! ## 残局 84：先破坏，再翻开

自己场上盖放着上一回合的黑魔术师（2500 攻）和暗黑骑士 盖亚（战士族，2300 攻），手卡是战士抹杀和千把刀。
对手场上有元素英雄 新宇侠（战士族，2500 攻）和青眼白龙（3000 攻），4800 基本分。

战士抹杀破坏场上全部的战士族怪兽，盖亚表侧表示的话也会被破坏；千把刀要自己场上有表侧表示的黑魔术师才能发动。
所以先发动战士抹杀（里侧表示的盖亚不会被破坏），再把两只都反转召唤，千把刀破坏青眼白龙，2500 + 2300 = 4800。 -/

def puzzle84 (lp : Nat) : State :=
  State.setup { hand := [warriorElimination, thousandKnives],
                monsters := [darkMagician.toMonster .faceDown, gaiaTheFierceKnight.toMonster .faceDown] }
    { lp, monsters := [elementalHERONeos.toMonster, blueEyesWhiteDragon.toMonster] }

/-- 战士抹杀、反转召唤黑魔术师和盖亚、千把刀以青眼白龙为对象，两只直接攻击 -/
theorem puzzle84_line :
    (puzzle84 4800).isLethal [.activate 0 none, .pass, .pass, .changePosition 0, .pass, .pass,
      .changePosition 1, .pass, .pass, .activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle84_wins : (puzzle84 4800).Wins := by win_search

theorem puzzle84_lp4801 : ¬ (puzzle84 4801).Wins := by no_win_search

/-- 黑魔术师里侧表示的时候千把刀发动不了；反转召唤之后可以 -/
theorem puzzle84_knives :
    [((puzzle84 4800).step (.activate 1 (some (.monster .opp 1)))).isSome,
     (((puzzle84 4800).run [.changePosition 0, .pass, .pass]).bind
       (·.step (.activate 1 (some (.monster .opp 1))))).isSome] = [false, true] := by decide

/-- 战士抹杀不破坏里侧表示的盖亚，只破坏元素英雄 新宇侠 -/
theorem puzzle84_facedown :
    ((puzzle84 4800).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.opp.monsters.map Monster.name, s.opp.grave.map Card.name)) =
      some (["黑魔术师", "暗黑骑士 盖亚"], ["青眼白龙"], ["元素英雄 新宇侠"]) := by decide

/-- 先反转召唤盖亚的话，战士抹杀把它也破坏了：最多 2500 -/
theorem puzzle84_wrong_order :
    [2500, 2501].map (fun lp => ((puzzle84 lp).run [.changePosition 1, .pass, .pass, .activate 0 none, .pass, .pass]).map
      State.hasWin) = [some true, some false] := by decide +kernel

/-! ## 残局 85：盖放的交给格兰玛格，表侧的交给龙卷

自己场上有精灵剑士（1400 攻），手卡是地帝 格兰玛格（6 星，2400 攻：上级召唤成功时，以场上 1 张盖放的卡为对象破坏）
和龙卷（速攻魔法：支付 500 基本分，以场上 1 张表侧表示的魔法·陷阱卡为对象破坏）。
对手场上有表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击宣言）和盖放的神圣防护罩，2400 基本分。

精灵剑士能攻击，但会被神圣防护罩破坏。解放它上级召唤格兰玛格，破坏神圣防护罩；格兰玛格不能以和平使者为对象，
龙卷不能以神圣防护罩为对象，所以用龙卷破坏和平使者，格兰玛格直接攻击，2400。 -/

def puzzle85 (lp : Nat) : State :=
  State.setup { hand := [granmargTheRockMonarch, twister], monsters := [celticGuardian.toMonster] }
    { lp, spellTraps := [faceUp messengerOfPeace, mirrorForce.toSet] }

/-- 解放精灵剑士上级召唤格兰玛格，它的效果以神圣防护罩为对象；龙卷以和平使者为对象；格兰玛格直接攻击 -/
theorem puzzle85_line :
    (puzzle85 2400).isLethal [.summon 0 [0], .trigger 0 (some (.spellTrap .opp 1)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle85_wins : (puzzle85 2400).Wins := by win_search

theorem puzzle85_lp2401 : ¬ (puzzle85 2401).Wins := by no_win_search

/-- 格兰玛格只能以盖放的卡为对象（不能以和平使者为对象），龙卷只能以表侧表示的卡为对象（不能以神圣防护罩为对象） -/
theorem puzzle85_targets :
    [(((puzzle85 2400).run [.summon 0 [0]]).bind (·.step (.trigger 0 (some (.spellTrap .opp 0))))).isSome,
     (((puzzle85 2400).run [.summon 0 [0]]).bind (·.step (.trigger 0 (some (.spellTrap .opp 1))))).isSome,
     ((puzzle85 2400).step (.activate 1 (some (.spellTrap .opp 0)))).isSome,
     ((puzzle85 2400).step (.activate 1 (some (.spellTrap .opp 1)))).isSome] = [false, true, true, false] := by decide

/-- 精灵剑士（1400 攻）不受和平使者限制，但攻击的话会被神圣防护罩破坏 -/
theorem puzzle85_mirror :
    ((puzzle85 2400).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 1 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.lp)) = some (0, 2400) := by decide

/-! ## 残局 86：留一张卡丢弃

自己场上有黑魔术师（2500 攻），盖放着雷破（通常陷阱：丢弃 1 张手卡，以场上 1 张卡为对象破坏），手卡是精灵剑士。
对手场上有青眼白龙（3000 攻），2500 基本分。

通常召唤精灵剑士的话，手卡没有卡，雷破发动不了。丢弃精灵剑士发动雷破，破坏青眼白龙，黑魔术师直接攻击，2500。 -/

def puzzle86 (lp : Nat) : State :=
  State.setup { hand := [celticGuardian], monsters := [darkMagician.toMonster], spellTraps := [raigekiBreak.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 丢弃精灵剑士发动雷破，以青眼白龙为对象，黑魔术师直接攻击 -/
theorem puzzle86_line :
    (puzzle86 2500).isLethal [.activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle86_wins : (puzzle86 2500).Wins := by win_search

theorem puzzle86_lp2501 : ¬ (puzzle86 2501).Wins := by no_win_search

/-- 通常召唤了精灵剑士的话，手卡没有可以丢弃的卡，雷破发动不了 -/
theorem puzzle86_no_discard :
    (((puzzle86 2500).run [.summon 0 [], .pass, .pass]).bind
      (·.step (.activateSet 0 (some (.monster .opp 0)) [0]))).isNone = true := by decide

/-- 雷破也可以以自己的卡为对象（「场上 1 张卡」） -/
theorem puzzle86_own :
    ((puzzle86 2500).run [.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map Card.name)) = some (0, ["精灵剑士", "黑魔术师", "雷破"]) := by decide

/-! # 第二十九部分：除外

以场上的怪兽为对象除外（黑核）和破坏一样选对象，只是离场的卡不进墓地：怪兽「送去墓地时」的效果不诱发
（`State.resolve_destroyCard_banish_pending`；除外的魔法·陷阱卡离场时的效果也不诱发，
`State.dropSpellTraps_banish_pending`）。以墓地的卡为对象除外（D.D.乌鸦、卡片除外士）只能选对方墓地里的卡
（`State.refFor_banishGrave`）；对着以墓地的怪兽为对象的特殊召唤连锁除外那只怪兽，特殊召唤就什么都不做
（`State.reborn_after_banishGrave`）。活死人的呼声没能特殊召唤、或者它的怪兽被除外的话，它不连着怪兽留在场上
（`State.attachTo_reborn_trap`、`State.removeMonsters_banish_staysOn`）。D.D.乌鸦这样没有时点条件的手坑，
开放状态下回合玩家也能发动。 -/

/-! ## 残局 87：不让它进墓地

自己只剩 500 基本分，场上有黑魔术师（2500 攻），手卡是黑核（通常魔法：丢弃 1 张手卡，以场上 1 只表侧表示的怪兽为对象除外）
和精灵剑士。对手场上有游击风筝（1600 攻：从场上送去墓地的场合，给与对方 500 伤害），2500 基本分。

黑魔术师战斗破坏游击风筝的话，它的效果让自己的基本分变成 0。丢弃精灵剑士发动黑核，把游击风筝除外（不进墓地，
效果不诱发），黑魔术师直接攻击，2500。 -/

def puzzle87 (lp : Nat) : State :=
  State.setup { lp := 500, hand := [darkCore, celticGuardian], monsters := [darkMagician.toMonster] }
    { lp, monsters := [guerillaKite.toMonster] }

/-- 丢弃精灵剑士发动黑核，以游击风筝为对象，黑魔术师直接攻击 -/
theorem puzzle87_line :
    (puzzle87 2500).isLethal [.activate 0 (some (.monster .opp 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle87_wins : (puzzle87 2500).Wins := by win_search

theorem puzzle87_lp2501 : ¬ (puzzle87 2501).Wins := by no_win_search

/-- 被除外的游击风筝不进墓地，效果不诱发（自己的墓地里是丢弃的精灵剑士和黑核） -/
theorem puzzle87_banished :
    ((puzzle87 2500).run [.activate 0 (some (.monster .opp 0)) [0], .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.banished.map Card.name, s.opp.grave.map Card.name,
        s.me.grave.map Card.name, s.pending.length)) = some (0, ["游击风筝"], [], ["精灵剑士", "黑核"], 0) := by decide

/-- 黑魔术师攻击游击风筝的话，它的效果让自己的基本分变成 0 -/
theorem puzzle87_battle :
    ((puzzle87 2500).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) = some (0, 1600) := by decide

/-! ## 残局 88：等它先发动

自己场上有黑魔术师（2500 攻）和精灵剑士（1400 攻），手卡是 D.D.乌鸦（自己·对方回合，把这张卡从手卡丢弃，
以对方墓地 1 张卡为对象除外）。对手场上盖放着活死人的呼声，墓地里有青眼白龙（3000 攻），3900 基本分。

先发动 D.D.乌鸦的话，对手连锁活死人的呼声特殊召唤青眼白龙，D.D.乌鸦什么都不做。等对手发动活死人的呼声，
再连锁 D.D.乌鸦把青眼白龙除外，活死人的呼声什么都不做（留在场上）；对手不发动的话也不用。两只直接攻击，3900。 -/

def puzzle88 (lp : Nat) : State :=
  State.setup { hand := [dDCrow], monsters := [darkMagician.toMonster, celticGuardian.toMonster] }
    { lp, spellTraps := [callOfTheHaunted.toSet], grave := [blueEyesWhiteDragon] }

/-- 进入战斗阶段，对手发动活死人的呼声，连锁 D.D.乌鸦除外青眼白龙，两只直接攻击 -/
theorem puzzle88_line :
    (puzzle88 3900).isLethal [.toBattle, .pass, .activateSet 0 (some (.grave .opp 0)),
      .activate 0 (some (.grave .opp 0)) [], .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle88_wins : (puzzle88 3900).Wins := by win_search

theorem puzzle88_lp3901 : ¬ (puzzle88 3901).Wins := by no_win_search

/-- 连锁 D.D.乌鸦之后，青眼白龙被除外，活死人的呼声不连着怪兽留在场上 -/
theorem puzzle88_haunted_stays :
    ((puzzle88 3900).run [.toBattle, .pass, .activateSet 0 (some (.grave .opp 0)),
      .activate 0 (some (.grave .opp 0)) [], .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.banished.map Card.name, s.opp.spellTraps.map (·.card.name),
        s.opp.spellTraps.map (·.attached))) = some (0, ["青眼白龙"], ["活死人的呼声"], [none]) := by decide

/-- 先发动 D.D.乌鸦的话，对手连锁活死人的呼声，青眼白龙特殊召唤，赢不了 -/
theorem puzzle88_crow_first :
    (puzzle88 3900).hasWinAfter [.activate 0 (some (.grave .opp 0)) []] = false := by decide +kernel

/-! ## 残局 89：先逼它出来

自己场上有卡片除外士（400 攻：1 回合 1 次，以对方墓地 1 张卡为对象除外）和黑魔术师（2500 攻），
手卡是黑核和神圣防护罩（手卡的陷阱卡发动不了，只能当作黑核丢弃的卡）。
对手场上盖放着活死人的呼声，墓地里有青眼白龙，2900 基本分。

进入战斗阶段的话，对手用活死人的呼声特殊召唤青眼白龙挡住攻击，黑核在战斗阶段发动不了。
所以在主要阶段用卡片除外士以青眼白龙为对象：对手不连锁的话青眼白龙被除外；连锁活死人的呼声的话，
特殊召唤的青眼白龙用黑核除外（活死人的呼声留在场上）。两只直接攻击，400 + 2500 = 2900。 -/

def puzzle89 (lp : Nat) : State :=
  State.setup { hand := [darkCore, mirrorForce], monsters := [cardEjector.toMonster, darkMagician.toMonster] }
    { lp, spellTraps := [callOfTheHaunted.toSet], grave := [blueEyesWhiteDragon] }

/-- 卡片除外士以青眼白龙为对象，对手连锁活死人的呼声；丢弃神圣防护罩发动黑核除外青眼白龙；两只直接攻击 -/
theorem puzzle89_line :
    (puzzle89 2900).isLethal [.ignite 0 [] (some (.grave .opp 0)), .activateSet 0 (some (.grave .opp 0)), .pass, .pass,
      .activate 0 (some (.monster .opp 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle89_wins : (puzzle89 2900).Wins := by win_search

theorem puzzle89_lp2901 : ¬ (puzzle89 2901).Wins := by no_win_search

/-- 对手不连锁的话，青眼白龙被除外，活死人的呼声没有对象了 -/
theorem puzzle89_no_chain :
    ((puzzle89 2900).run [.ignite 0 [] (some (.grave .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.banished.map Card.name, s.opp.grave.length)) = some (["青眼白龙"], 0) := by decide

/-- 先进入战斗阶段的话赢不了 -/
theorem puzzle89_battle_first : (puzzle89 2900).hasWinAfter [.toBattle] = false := by decide +kernel

/-! # 第三十部分：回到手卡

以场上的卡为对象回到手卡（强制脱出装置）和破坏一样选对象（`State.refFor_bounce_kind`、`State.refFor_bounce_side`）。
回到手卡的怪兽可以再召唤（这回合还没有通常召唤的话）；额外卡组的怪兽回到额外卡组（`State.bounceMonster_extra`）。
回到手卡不是送去墓地，怪兽「送去墓地时」的效果不诱发（`State.bounceMonster_pending`）。连着它的装备卡送去墓地，
活死人的呼声、六芒星之咒缚只在它的怪兽被破坏时才破坏，不连着怪兽留在场上（`State.bounceMonster_staysOn`；
怪兽被解放、作为素材离场时也一样，`State.normalSummon_staysOn`）。「以自己场上 1 张卡为对象」的误爆只能选自己的卡
（`FieldFilter.side`）。 -/

/-! ## 残局 90：把自己的怪兽弹回来

自己场上有黑魔术师（2500 攻）和紫翠玉龙（4 星，2000 攻；被对手的六芒星之咒缚束缚，不能攻击），盖放着强制脱出装置
（通常陷阱：以场上 1 只怪兽为对象，回到手卡）。对手场上有精灵剑士（1400 攻），3100 基本分。

用强制脱出装置弹回精灵剑士的话，只有黑魔术师能攻击：2500。弹回自己的紫翠玉龙再通常召唤（这回合还没有通常召唤），
它就不再被束缚了（六芒星之咒缚只在它被破坏时才破坏，不连着怪兽留在场上）：黑魔术师攻击精灵剑士（1100），
紫翠玉龙直接攻击（2000），3100。 -/

def puzzle90 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, { alexandriteDragon.toMonster with id := 1 }],
                spellTraps := [compulsoryEvacuationDevice.toSet] }
    { lp, monsters := [celticGuardian.toMonster], spellTraps := [{ faceUp spellbindingCircle with attached := some 1 }] }

/-- 强制脱出装置以紫翠玉龙为对象，再通常召唤它；黑魔术师攻击精灵剑士，紫翠玉龙直接攻击 -/
theorem puzzle90_line :
    (puzzle90 3100).isLethal [.activateSet 0 (some (.monster .mine 1)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle90_wins : (puzzle90 3100).Wins := by win_search

theorem puzzle90_lp3101 : ¬ (puzzle90 3101).Wins := by no_win_search

/-- 紫翠玉龙回到手卡，六芒星之咒缚不连着怪兽留在对手场上 -/
theorem puzzle90_stays :
    ((puzzle90 3100).run [.activateSet 0 (some (.monster .mine 1)), .pass, .pass]).map
      (fun s => (s.me.hand.map Card.name, s.me.monsters.map Monster.name,
        s.opp.spellTraps.map fun c => (c.card.name, c.attached))) =
      some (["紫翠玉龙"], ["黑魔术师"], [("六芒星之咒缚", none)]) := by decide

/-- 被束缚的紫翠玉龙不能攻击 -/
theorem puzzle90_bound :
    (((puzzle90 3100).run [.toBattle, .pass, .pass]).bind (·.step (.attack 1 (some 0)))).isNone = true := by decide

/-- 弹回精灵剑士的话最多 2500 -/
theorem puzzle90_bounce_opp :
    [2500, 2501].map (fun lp => ((puzzle90 lp).run [.activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      State.hasWin) = [some true, some false] := by decide +kernel

/-! ## 残局 91：在主要阶段逼它发动

自己场上有紫翠玉龙（2000 攻）和精灵剑士（1400 攻），手卡是旋风（速攻魔法：以场上 1 张魔法·陷阱卡为对象破坏）。
对手场上盖放着强制脱出装置，3400 基本分。

直接进入战斗阶段的话，对手在攻击宣言时弹回攻击的怪兽，战斗阶段不能再召唤它。所以在主要阶段用旋风以强制脱出装置为对象：
对手不连锁的话强制脱出装置被破坏；连锁的话，回到手卡的怪兽再通常召唤。两只直接攻击，2000 + 1400 = 3400。 -/

def puzzle91 (lp : Nat) : State :=
  State.setup { hand := [mysticalSpaceTyphoon], monsters := [alexandriteDragon.toMonster, celticGuardian.toMonster] }
    { lp, spellTraps := [compulsoryEvacuationDevice.toSet] }

/-- 旋风以强制脱出装置为对象，对手连锁弹回紫翠玉龙；再通常召唤紫翠玉龙，两只直接攻击 -/
theorem puzzle91_line :
    (puzzle91 3400).isLethal [.activate 0 (some (.spellTrap .opp 0)), .activateSet 0 (some (.monster .mine 0)),
      .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle91_wins : (puzzle91 3400).Wins := by win_search

theorem puzzle91_lp3401 : ¬ (puzzle91 3401).Wins := by no_win_search

/-- 对手不连锁的话强制脱出装置被破坏 -/
theorem puzzle91_no_chain :
    ((puzzle91 3400).run [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.spellTraps.length, s.opp.grave.map Card.name)) = some (0, ["强制脱出装置"]) := by decide +kernel

/-- 对手连锁的话紫翠玉龙回到手卡，这回合还可以通常召唤 -/
theorem puzzle91_chain :
    ((puzzle91 3400).run [.activate 0 (some (.spellTrap .opp 0)), .activateSet 0 (some (.monster .mine 0)),
      .pass, .pass]).map (fun s => (s.me.hand.map Card.name, s.me.monsters.map Monster.name, s.me.normalSummoned)) =
      some (["紫翠玉龙"], ["精灵剑士"], false) := by decide +kernel

/-- 先进入战斗阶段的话赢不了 -/
theorem puzzle91_battle_first : (puzzle91 3400).hasWinAfter [.toBattle] = false := by decide +kernel

/-! ## 残局 92：最后破坏自己的游击风筝

自己场上有黑魔术师（2500 攻）和游击风筝（1600 攻：从场上送去墓地的场合，给与对方 500 伤害），盖放着误爆
（通常陷阱：以自己场上 1 张卡为对象破坏）。对手场上有精灵剑士（1400 攻），3200 基本分。

一只攻击精灵剑士、一只直接攻击是 2700（游击风筝攻击精灵剑士的话不会被战斗破坏）。攻击之后用误爆破坏自己的游击风筝，
它的效果给与 500 伤害：3200。先破坏游击风筝的话少了它的攻击。误爆不能以对手的卡为对象。 -/

def puzzle92 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, guerillaKite.toMonster], spellTraps := [oops.toSet] }
    { lp, monsters := [celticGuardian.toMonster] }

/-- 游击风筝攻击精灵剑士，黑魔术师直接攻击，误爆破坏游击风筝 -/
theorem puzzle92_line :
    (puzzle92 3200).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .activateSet 0 (some (.monster .mine 1)), .pass, .pass,
      .trigger 0 none, .pass, .pass] = true := by decide

theorem puzzle92_wins : (puzzle92 3200).Wins := by win_search

theorem puzzle92_lp3201 : ¬ (puzzle92 3201).Wins := by no_win_search

/-- 误爆只能以自己的卡为对象 -/
theorem puzzle92_targets :
    [((puzzle92 3200).step (.activateSet 0 (some (.monster .opp 0)))).isSome,
     ((puzzle92 3200).step (.activateSet 0 (some (.monster .mine 0)))).isSome] = [false, true] := by decide

/-! # 第三十一部分：陷阱卡用魔法卡的效果，有条件的手卡代价

文本和通常魔法一样的通常陷阱（援军、强欲之瓶）在对手的回合、战斗阶段也能发动（`Trigger.free`）。
「丢弃 1 只 8 星怪兽」「把 1 张卡从手卡送去墓地」这样的代价是 `Cost.discard n f`：只有满足条件的手卡能丢弃
（`Cost.ok`），发动的卡自己不算。 -/

/-! ## 残局 93：先交易，再旋涡

手卡是抵价购物（通常魔法：丢弃 1 只 8 星怪兽，抽 2 张）、青眼白龙（8 星）和闪电旋涡（通常魔法：丢弃 1 张手卡，
破坏对方场上全部表侧表示的怪兽），卡组最上面是紫翠玉龙（4 星，2000 攻）和精灵剑士。对手场上有精灵剑士（1400 攻），
2000 基本分。

先用闪电旋涡丢弃青眼白龙的话，抵价购物没有 8 星怪兽可以丢弃，不能发动。先发动抵价购物（丢弃青眼白龙）抽 2 张，
再用闪电旋涡丢弃精灵剑士，通常召唤紫翠玉龙直接攻击：2000。 -/

def puzzle93 (lp : Nat) : State :=
  State.setup { hand := [tradeIn, blueEyesWhiteDragon, lightningVortex], deck := [alexandriteDragon, celticGuardian] }
    { lp, monsters := [celticGuardian.toMonster] }

/-- 抵价购物丢弃青眼白龙，闪电旋涡丢弃精灵剑士，通常召唤紫翠玉龙直接攻击 -/
theorem puzzle93_line :
    (puzzle93 2000).isLethal [.activate 0 none [0], .pass, .pass, .activate 0 none [1], .pass, .pass, .summon 0 [],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle93_wins : (puzzle93 2000).Wins := by win_search

theorem puzzle93_lp2001 : ¬ (puzzle93 2001).Wins := by no_win_search

/-- 抵价购物只能丢弃 8 星怪兽；先用闪电旋涡丢弃了青眼白龙的话，抵价购物不能发动 -/
theorem puzzle93_cost :
    [((puzzle93 2000).step (.activate 0 none [1])).isSome,
     (((puzzle93 2000).run [.activate 2 none [1], .pass, .pass]).bind (·.step (.activate 0 none [0]))).isSome] =
      [false, false] := by decide

/-! ## 残局 94：攻击宣言时发动援军

自己场上有黑魔术师（2500 攻）和精灵剑士（1400 攻），盖放着援军（通常陷阱：以场上 1 只表侧表示怪兽为对象，
攻击力上升 500 直到回合结束）。对手场上有紫翠玉龙（2000 攻），2400 基本分。

黑魔术师攻击紫翠玉龙时发动援军：3000 - 2000 = 1000，精灵剑士再直接攻击 1400，2400。不发动援军是 1900。 -/

def puzzle94 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, celticGuardian.toMonster], spellTraps := [reinforcements.toSet] }
    { lp, monsters := [alexandriteDragon.toMonster] }

/-- 黑魔术师攻击紫翠玉龙，攻击宣言时援军以黑魔术师为对象；精灵剑士直接攻击 -/
theorem puzzle94_line :
    (puzzle94 2400).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .activateSet 0 (some (.monster .mine 0)),
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle94_wins : (puzzle94 2400).Wins := by win_search

theorem puzzle94_lp2401 : ¬ (puzzle94 2401).Wins := by no_win_search

/-! ## 残局 95：在主要阶段抽卡

自己场上有黑魔术师（2500 攻），盖放着强欲之瓶（通常陷阱：抽 1 张），卡组只有精灵剑士。对手场上没有怪兽，3900 基本分。

在主要阶段 1 发动强欲之瓶，抽到的精灵剑士还能通常召唤：2500 + 1400 = 3900。到了战斗阶段才发动的话，
战斗阶段不能召唤，只有 2500。 -/

def puzzle95 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], spellTraps := [jarOfGreed.toSet], deck := [celticGuardian] } { lp }

/-- 主要阶段发动强欲之瓶，通常召唤抽到的精灵剑士，两只直接攻击 -/
theorem puzzle95_line :
    (puzzle95 3900).isLethal [.activateSet 0 none, .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle95_wins : (puzzle95 3900).Wins := by win_search

theorem puzzle95_lp3901 : ¬ (puzzle95 3901).Wins := by no_win_search

/-- 进入战斗阶段之后才发动强欲之瓶的话，3900 赢不了（2500 还是能赢） -/
theorem puzzle95_late :
    [3900, 2500].map (fun lp => ((puzzle95 lp).run [.toBattle, .pass, .pass, .activateSet 0 none, .pass, .pass]).map
      State.hasWin) = [some false, some true] := by decide +kernel

/-! # 第三十二部分：解放怪兽作为代价的魔法陷阱卡

「解放 1 只爬虫类族怪兽；……」这样的代价是 `Cost.tribute n f`：解放哪几只由发动的一方选，写在
`Action.activate` 的代价里（编号是自己场上的怪兽的编号）。解放的怪兽在发动时就送去墓地了，
空出来的格子可以让效果特殊召唤怪兽（`State.targetState`）。火灵术-「红」的伤害是解放的怪兽原本的攻击力，
发动时定下来（`Cost.effectOf`）。 -/

/-! ## 残局 96：用超进化药，留着通常召唤

自己场上有铠蜥蜴（爬虫类族，1500 攻），手卡是超进化药（通常魔法：解放 1 只爬虫类族怪兽，从手卡特殊召唤
1 只恐龙族怪兽）、冰霜腕龙（恐龙族，6 星，2600 攻）和剑角龙（恐龙族，4 星，1900 攻）。对手场上没有怪兽，4500 基本分。

解放铠蜥蜴上级召唤冰霜腕龙的话只有 2600；通常召唤剑角龙，和铠蜥蜴一起攻击是 3400。用超进化药解放铠蜥蜴
特殊召唤冰霜腕龙，通常召唤还留着，再通常召唤剑角龙：2600 + 1900 = 4500。 -/

def puzzle96 (lp : Nat) : State :=
  State.setup { monsters := [armoredLizard.toMonster], hand := [ultraEvolutionPill, frostosaurus, sabersaurus] } { lp }

/-- 超进化药解放铠蜥蜴，特殊召唤冰霜腕龙；通常召唤剑角龙；两只直接攻击 -/
theorem puzzle96_line :
    (puzzle96 4500).isLethal [.activate 0 none [0], .pass, .pass, .choose (some (.hand 0 false)), .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle96_wins : (puzzle96 4500).Wins := by win_search

theorem puzzle96_lp4501 : ¬ (puzzle96 4501).Wins := by no_win_search

/-! ## 残局 97：先攻击，再解放

自己场上有火炎木人18（炎属性，1850 攻），盖放着火灵术-「红」（通常陷阱：解放 1 只炎属性怪兽，
给与对方那只怪兽原本的攻击力的伤害）。对手场上没有怪兽，3700 基本分。

先用火炎木人18 直接攻击，战斗阶段里再发动火灵术-「红」解放它：1850 + 1850 = 3700。
在主要阶段就发动的话，没有怪兽可以攻击，只有 1850。 -/

def puzzle97 (lp : Nat) : State :=
  State.setup { monsters := [blazingInpachi.toMonster], spellTraps := [spiritualFireArtKurenai.toSet] } { lp }

/-- 火炎木人18 直接攻击，然后发动火灵术-「红」解放它 -/
theorem puzzle97_line :
    (puzzle97 3700).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .activateSet 0 none [0], .pass, .pass] = true := by decide

theorem puzzle97_wins : (puzzle97 3700).Wins := by win_search

theorem puzzle97_lp3701 : ¬ (puzzle97 3701).Wins := by no_win_search

/-- 主要阶段就发动火灵术-「红」的话，3700 赢不了（伤害是 1850） -/
theorem puzzle97_early :
    [3700, 1850].map (fun lp => ((puzzle97 lp).run [.activateSet 0 none [0], .pass, .pass]).map
      State.hasWin) = [some false, some true] := by decide +kernel

/-! ## 残局 98：解放青眼白龙抽卡

自己场上有表侧攻击表示的青眼白龙（8 星，3000 攻），手卡是高等抽卡（通常魔法：解放自己场上 1 只表侧表示的
8 星以上的怪兽，抽 2 张），卡组是昼夜的大火灾（800 伤害）和火球（500 伤害）。对手场上也有青眼白龙，1300 基本分。

青眼白龙攻击对手的青眼白龙，两只都被破坏，没有伤害。用高等抽卡解放青眼白龙，抽到的两张魔法卡：800 + 500 = 1300。
里侧表示的青眼白龙不能解放（高等抽卡要表侧表示的怪兽）。 -/

def puzzle98 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [advanceDraw], deck := [ookazi, hinotama] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 高等抽卡解放青眼白龙，发动抽到的昼夜的大火灾和火球 -/
theorem puzzle98_line :
    (puzzle98 1300).isLethal [.activate 0 none [0], .pass, .pass, .activate 0 none, .pass, .pass, .activate 0 none,
      .pass, .pass] = true := by decide

theorem puzzle98_wins : (puzzle98 1300).Wins := by win_search

theorem puzzle98_lp1301 : ¬ (puzzle98 1301).Wins := by no_win_search

/-- 高等抽卡只能解放表侧表示的怪兽：里侧表示的青眼白龙不行 -/
theorem puzzle98_faceDown :
    (State.setup
      { monsters := [blueEyesWhiteDragon.toMonster .faceDown], hand := [advanceDraw], deck := [ookazi, hinotama] }
      { lp := 1300 } |>.step (.activate 0 none [0])).isSome = false := by decide

/-! # 第三十三部分：得到控制权

心变、洗脑（魔法卡）和恶魔驯服者（反转效果）以对方场上的怪兽为对象，得到它的控制权（`Effect.control`）：
对象是 `Target.take side i z`，`z` 是放到自己怪兽区的哪里（不是连接怪兽的话是 `.main`，连接怪兽选主要怪兽区的一格）。
得到的怪兽这回合还没有攻击过的话可以攻击，也可以解放；它的持有者还是对手，离场时送去对手的墓地。
「直到结束阶段」在建模的回合之外。 -/

/-! ## 残局 99：心变，然后解放

自己场上没有怪兽，手卡是心变和恶魔召唤（6 星，2500 攻）。对手场上有一只里侧守备表示的圣精灵，2500 基本分。

恶魔召唤要解放 1 只怪兽才能通常召唤。用心变得到里侧表示的圣精灵（心变不要求表侧表示），解放它上级召唤恶魔召唤，
直接攻击：2500。圣精灵的持有者是对手，解放之后送去对手的墓地。 -/

def puzzle99 (lp : Nat) : State :=
  State.setup { hand := [changeOfHeart, summonedSkull] } { lp, monsters := [mysticalElf.toMonster .faceDown] }

/-- 心变得到圣精灵，解放它上级召唤恶魔召唤，直接攻击 -/
theorem puzzle99_line :
    (puzzle99 2500).isLethal [.activate 0 (some (.take .opp 0 .main)), .pass, .pass, .summon 0 [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle99_wins : (puzzle99 2500).Wins := by win_search

theorem puzzle99_lp2501 : ¬ (puzzle99 2501).Wins := by no_win_search

/-- 解放的圣精灵送去持有者（对手）的墓地（在场上出现过，记作正规召唤过），心变送去自己的墓地 -/
theorem puzzle99_owner :
    ((puzzle99 2500).run [.activate 0 (some (.take .opp 0 .main)), .pass, .pass, .summon 0 [0]]).map
      (fun s => (s.opp.grave, s.me.grave)) = some ([{ mysticalElf with proper := true }], [changeOfHeart]) := by
  decide

/-! ## 残局 100：洗脑只能拿主卡组的怪兽

自己场上没有怪兽，手卡是洗脑（支付 800 基本分，以对方场上 1 只可以通常召唤的表侧表示怪兽为对象）。
对手场上有龙骑士 盖亚（融合怪兽，2600 攻）和青眼白龙（3000 攻），400 基本分。

融合怪兽不能通常召唤，洗脑只能拿青眼白龙；用它攻击龙骑士 盖亚：3000 − 2600 = 400。 -/

def puzzle100 (lp : Nat) : State :=
  State.setup { hand := [brainControl] }
    { lp, monsters := [gaiaTheDragonChampion.toMonster, blueEyesWhiteDragon.toMonster] }

/-- 洗脑得到青眼白龙，攻击龙骑士 盖亚 -/
theorem puzzle100_line :
    (puzzle100 400).isLethal [.activate 0 (some (.take .opp 1 .main)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle100_wins : (puzzle100 400).Wins := by win_search

theorem puzzle100_lp401 : ¬ (puzzle100 401).Wins := by no_win_search

/-- 洗脑不能以龙骑士 盖亚（融合怪兽）为对象，心变可以；洗脑支付 800 基本分 -/
theorem puzzle100_summonable :
    [brainControl, changeOfHeart].map (fun c => ((State.setup { hand := [c] }
      { monsters := [gaiaTheDragonChampion.toMonster] }).step (.activate 0 (some (.take .opp 0 .main)))).isSome) =
      [false, true] ∧
    ((puzzle100 400).run [.activate 0 (some (.take .opp 1 .main)), .pass, .pass]).map (·.me.lp) = some 7200 := by
  decide

/-- 得到连接怪兽的控制权要选主要怪兽区的一格：对方额外怪兽区的电影之骑士 盖亚剑士不能放到 `.main`，可以放到第 2 格 -/
theorem puzzle100_link :
    [Zone.main, .col 2].map (fun z => ((State.setup { hand := [changeOfHeart] }
      { monsters := [gaiaSaberTheLightningShadow.toMonster (zone := .emz true)] }).step
        (.activate 0 (some (.take .opp 0 z)))).isSome) = [false, true] := by decide

end YuGiOh.Puzzles
