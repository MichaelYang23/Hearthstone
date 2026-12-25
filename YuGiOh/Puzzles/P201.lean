import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 201～225

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 201：奈落的落穴和灵摆召唤

自己的灵摆区是火蛋白石头龙头领（刻度 0）和迦楼加鲁之尸炼魔（刻度 9），手卡是 2 只血腥魔兽人（1900 攻）。
对手盖着奈落的落穴（通常陷阱：对方把攻击力 1500 以上的怪兽召唤·反转召唤·特殊召唤时，那些攻击力 1500 以上的怪兽
破坏并除外），1900 基本分，场上没有怪兽。

2 只一起灵摆召唤的话，奈落的落穴把 2 只一起除外。分开召唤：先通常召唤 1 只，再灵摆召唤另 1 只，奈落的落穴用在
哪一次都只能除外 1 只，剩下的那只直接攻击：1900。一起灵摆召唤的攻击力不到 1500 的怪兽留在场上；落穴不能响应
灵摆召唤。 -/

def puzzle201 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup { hand := [vorseRaider, vorseRaider],
                spellTraps := [fireOpalHead.toFaceUp, gallugalludTheEndlessEnigma.toFaceUp] }
    { lp, spellTraps := oppSet }

/-- 通常召唤血腥魔兽人（对手不发动），灵摆召唤另 1 只，对手用奈落的落穴除外它；通常召唤的那只直接攻击 -/
theorem puzzle201_line :
    (puzzle201 [bottomlessTrapHole.toSet] 1900).isLethal [.summon 0 [], .pass, .pass, .pendulum [(0, false)] none,
      .pass, .activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle201_wins : (puzzle201 [bottomlessTrapHole.toSet] 1900).Wins := by win_search

theorem puzzle201_lp1901 : ¬ (puzzle201 [bottomlessTrapHole.toSet] 1901).Wins := by no_win_search

/-- 2 只一起灵摆召唤的话一点伤害也造成不了 -/
theorem puzzle201_all_at_once :
    (puzzle201 [bottomlessTrapHole.toSet] 1).hasWinAfter [.pendulum [(0, false), (1, false)] none] = false := by
  decide +kernel

/-- 奈落的落穴把一起灵摆召唤的 2 只都除外；攻击力不到 1500 的岩石巨兵（1300 攻）留在场上；落穴不能响应灵摆召唤 -/
theorem puzzle201_rules :
    ((puzzle201 [bottomlessTrapHole.toSet] 1900).run [.pendulum [(0, false), (1, false)] none, .pass,
      .activateSet 0 none, .pass, .pass]).map (fun s => (s.me.monsters.length, s.me.banished.map (·.name))) =
      some (0, ["血腥魔兽人", "血腥魔兽人"]) ∧
    ((State.setup { hand := [vorseRaider, giantSoldierOfStone],
                    spellTraps := [fireOpalHead.toFaceUp, gallugalludTheEndlessEnigma.toFaceUp] }
        { spellTraps := [bottomlessTrapHole.toSet] }).run
      [.pendulum [(0, false), (1, false)] none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.banished.map (·.name))) = some (["岩石巨兵"], ["血腥魔兽人"]) ∧
    ((puzzle201 [trapHole.toSet] 1900).run [.pendulum [(0, false)] none, .pass, .activateSet 0 none]).isSome =
      false := by
  decide

/-- 结算时再看一次：对奈落的落穴、落穴连锁发动月之书，自己的怪兽变成里侧表示，就不被破坏（陷阱卡送去墓地） -/
theorem puzzle201_moon :
    ((State.setup { hand := [vorseRaider, bookOfMoon],
                    spellTraps := [fireOpalHead.toFaceUp, gallugalludTheEndlessEnigma.toFaceUp] }
        { spellTraps := [bottomlessTrapHole.toSet] }).run
      [.pendulum [(0, false)] none, .pass, .activateSet 0 none, .activate 0 (some (.monster .mine 0)), .pass,
        .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.pos)), s.me.banished.length, s.opp.grave.map (·.name))) =
      some ([("血腥魔兽人", .faceDown)], 0, ["奈落的落穴"]) ∧
    ((State.setup { hand := [vorseRaider, bookOfMoon] } { spellTraps := [trapHole.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 none, .activate 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.pos)), s.opp.grave.map (·.name))) =
      some ([("血腥魔兽人", .faceDown)], ["落穴"]) := by
  decide +kernel

/-! ## 残局 202：对手的激流葬和旋风

自己场上有黑魔术师（2500 攻），手卡是血腥魔兽人（1900 攻）和旋风（魔法与陷阱区的 1 张卡破坏）。
对手盖着激流葬，4400 基本分，场上没有怪兽。

召唤血腥魔兽人的话，对手发动激流葬，黑魔术师也一起被破坏。先用旋风破坏激流葬（激流葬只能在召唤成功时发动，
不能连锁旋风），再召唤血腥魔兽人，两只直接攻击：4400。没有旋风的话只有黑魔术师的 2500。 -/

def puzzle202 (hand : List Card) (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := vorseRaider :: hand }
    { lp, spellTraps := [torrentialTribute.toSet] }

/-- 旋风破坏激流葬，召唤血腥魔兽人，两只直接攻击 -/
theorem puzzle202_line :
    (puzzle202 [mysticalSpaceTyphoon] 4400).isLethal [.activate 1 (some (.spellTrap .opp 0)), .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle202_wins : (puzzle202 [mysticalSpaceTyphoon] 4400).Wins := by win_search

theorem puzzle202_lp4401 : ¬ (puzzle202 [mysticalSpaceTyphoon] 4401).Wins := by no_win_search

theorem puzzle202_no_typhoon : (puzzle202 [] 2500).Wins ∧ ¬ (puzzle202 [] 2501).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 召唤的话激流葬把双方的怪兽全部破坏；激流葬不能连锁旋风 -/
theorem puzzle202_rules :
    ((puzzle202 [mysticalSpaceTyphoon] 4400).run [.summon 0 [], .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map (·.name))) = some (0, ["黑魔术师", "血腥魔兽人"]) ∧
    ((puzzle202 [mysticalSpaceTyphoon] 4400).run [.activate 1 (some (.spellTrap .opp 0)), .activateSet 0 none]).isSome =
      false := by
  decide


/-! # 第五十九部分：从以下效果选择 1 个发动

「从以下效果选择 1 个发动」的魔法陷阱卡（`Card.alt`）：发动时选一个效果（`Card.pick`）。动作的对象不是
`Target.alt`、`Target.altAt` 的话发动的是第 1 个效果；`.alt k` 是第 `k + 2` 个效果（不取对象），`.altAt k t`
也是它、对象是 `t`。能不能发动、对象合不合适都按选的效果判断，连锁上记着选的那个效果。ygopro 里是发动时的
`Duel.SelectOption`（只列出现在能发动的效果：隐居者的猛毒药、闪电风暴），或者每个效果是一个发动（治安战警队对决：
共用「1 回合 1 张」的次数）。 -/

/-! ## 残局 203：两张隐居者的猛毒药

自己场上有黑魔术师（2500 攻），手卡是隐居者的猛毒药（速攻魔法：从以下效果选择 1 个发动。●自己回复 1200 基本分。
●给与对方 800 伤害）。对手盖着另一张隐居者的猛毒药，场上没有怪兽。

选伤害的效果、再直接攻击：3300。对手可以连锁自己的那张、选回复 1200 基本分，所以对手 2100 基本分以下才赢得了；
对手没有盖着那张的话 3300 以下都赢得了。选回复的效果的话只有 2500。 -/

def puzzle203 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [poisonOfTheOldMan] } { lp, spellTraps := oppSet }

/-- 选伤害的效果；对手连锁自己的那张、选回复 1200 基本分；再直接攻击 -/
theorem puzzle203_line :
    (puzzle203 [poisonOfTheOldMan.toSet] 2100).isLethal [.activate 0 (some (.alt 0)), .activateSet 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle203_wins : (puzzle203 [poisonOfTheOldMan.toSet] 2100).Wins := by win_search

theorem puzzle203_lp2101 : ¬ (puzzle203 [poisonOfTheOldMan.toSet] 2101).Wins := by no_win_search

theorem puzzle203_no_set : (puzzle203 [] 3300).Wins ∧ ¬ (puzzle203 [] 3301).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 选回复的效果就赢不了 -/
theorem puzzle203_heal_first : (puzzle203 [] 3300).hasWinAfter [.activate 0 none, .pass, .pass] = false := by
  decide +kernel

/-- 两个效果：回复 1200 基本分、给与对方 800 伤害；只有两个效果，都不取对象。对手连锁时也可以选伤害 -/
theorem puzzle203_rules :
    ((puzzle203 [] 3300).run [.activate 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) =
      some (9200, 3300) ∧
    ((puzzle203 [] 3300).run [.activate 0 (some (.alt 1))]).isSome = false ∧
    ((puzzle203 [] 3300).run [.activate 0 (some (.altAt 0 (.monster .mine 0)))]).isSome = false ∧
    ((puzzle203 [poisonOfTheOldMan.toSet] 2100).run [.activate 0 (some (.alt 0)), .activateSet 0 (some (.alt 0)),
      .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) = some (7200, 1300) := by
  decide

/-! ## 残局 204：闪电风暴

手卡是闪电风暴（通常魔法：自己场上没有表侧表示的卡存在的场合，从以下效果选择 1 个发动。●对方场上的攻击表示怪兽
全部破坏。●对方场上的魔法·陷阱卡全部破坏；1 回合只能发动 1 张）、血腥魔兽人（1900 攻）和旋风。
对手场上有攻击表示的青眼白龙（3000 攻），盖着神圣防护罩 -反射镜力-，1900 基本分。

召唤了血腥魔兽人的话自己场上有表侧表示的怪兽，闪电风暴就发动不了了。所以先发动闪电风暴、选第 1 个效果破坏
青眼白龙，再用旋风破坏反射镜力，召唤血腥魔兽人直接攻击：1900。选第 2 个效果的话青眼白龙还在。 -/

def puzzle204 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand := lightningStorm :: vorseRaider :: hand }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }

/-- 闪电风暴破坏青眼白龙，旋风破坏反射镜力，召唤血腥魔兽人直接攻击 -/
theorem puzzle204_line :
    (puzzle204 [mysticalSpaceTyphoon] 1900).isLethal [.activate 0 none, .pass, .pass,
      .activate 1 (some (.spellTrap .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle204_wins : (puzzle204 [mysticalSpaceTyphoon] 1900).Wins := by win_search

theorem puzzle204_lp1901 : ¬ (puzzle204 [mysticalSpaceTyphoon] 1901).Wins := by no_win_search

/-- 没有旋风的话反射镜力挡住攻击 -/
theorem puzzle204_no_typhoon : ¬ (puzzle204 [] 1).Wins := by no_win_search

/-- 先召唤的话闪电风暴发动不了；选第 2 个效果的话青眼白龙还在 -/
theorem puzzle204_order :
    (puzzle204 [mysticalSpaceTyphoon] 1900).hasWinAfter [.summon 1 [], .pass, .pass] = false ∧
    (puzzle204 [mysticalSpaceTyphoon] 1900).hasWinAfter [.activate 0 (some (.alt 0)), .pass, .pass] = false := by
  decide +kernel

/-- 第 2 个效果只破坏魔法·陷阱卡；里侧表示的怪兽不算表侧表示的卡；守备表示的怪兽不被第 1 个效果破坏，没有攻击表示
怪兽的话第 1 个效果发动不了；1 回合只能发动 1 张；表侧表示的场地魔法也算 -/
theorem puzzle204_rules :
    ((puzzle204 [mysticalSpaceTyphoon] 1900).run [.activate 0 (some (.alt 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.spellTraps.length, s.opp.grave.map (·.name))) =
      some (1, 0, ["神圣防护罩 -反射镜力-"]) ∧
    ((puzzle204 [mysticalSpaceTyphoon] 1900).run [.summon 1 [], .pass, .pass, .activate 0 none]).isSome = false ∧
    ((puzzle204 [mysticalSpaceTyphoon] 1900).run [.set 1 [], .activate 0 none, .pass, .pass]).map
      (fun s => s.opp.monsters.length) = some 0 ∧
    ((State.setup { hand := [lightningStorm] }
        { monsters := [blueEyesWhiteDragon.toMonster .defense], spellTraps := [mirrorForce.toSet] }).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [lightningStorm] }
        { monsters := [blueEyesWhiteDragon.toMonster .defense], spellTraps := [mirrorForce.toSet] }).run
      [.activate 0 (some (.alt 0)), .pass, .pass]).map (fun s => (s.opp.monsters.length, s.opp.spellTraps.length)) =
      some (1, 0) ∧
    ((State.setup { hand := [lightningStorm, lightningStorm] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }).run
      [.activate 0 none, .pass, .pass, .activate 0 (some (.alt 0))]).isSome = false ∧
    ((State.setup { hand := [lightningStorm], spellTraps := [faceUp forest] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run [.activate 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 205：治安战警队对决

治安战警队 拔刃者（S-Force Edge Razor）· 效果怪兽 · 密码 91864689：暗属性 4 星电子界族，1500 攻 / 1300 守。
它的效果（召唤·特殊召唤成功时从手卡把别的「治安战警队」怪兽攻击表示特殊召唤；自己的「治安战警队」怪兽正对面的
对方怪兽不能作为连接 3 以上的怪兽的连接素材）导入不了，这里照着它的数值写：残局 205 里手卡没有别的「治安战警队」
怪兽，也没有连接召唤，用不到它的效果。
差分测试把它当作真卡（`DiffTest.standIns`）。 -/

def sForceEdgeRazor : Card :=
  { name := "治安战警队 拔刃者",
    kind := .monster { level := 4, atk := 1500, dfn := 1300, race := .cyberse, attr := .dark },
    series := ["S-Force"] }

/-! 手卡是治安战警队对决（速攻魔法：从以下效果选择 1 个发动。●从手卡把 1 只「治安战警队」怪兽守备表示特殊召唤。
●以自己墓地 1 只「治安战警队」怪兽为对象，那只怪兽加入手卡；1 回合只能发动 1 张）、治安战警队 拔刃者（1500 攻）
和恶魔召唤（6 星，2500 攻）。对手场上什么都没有。

通常召唤拔刃者直接攻击只有 1500。用治安战警队对决的第 1 个效果把拔刃者守备表示特殊召唤（守备表示不能攻击），
解放它上级召唤恶魔召唤，直接攻击：2500。 -/

def puzzle205 (lp : Nat) : State :=
  State.setup { hand := [sForceShowdown, sForceEdgeRazor, summonedSkull] } { lp }

/-- 第 1 个效果把拔刃者守备表示特殊召唤，解放它上级召唤恶魔召唤，直接攻击 -/
theorem puzzle205_line :
    (puzzle205 2500).isLethal [.activate 0 none, .pass, .pass, .choose (some (.hand 0 true)), .summon 0 [0], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle205_wins : (puzzle205 2500).Wins := by win_search

theorem puzzle205_lp2501 : ¬ (puzzle205 2501).Wins := by no_win_search

/-- 第 1 个效果只能守备表示特殊召唤；第 2 个效果把墓地的「治安战警队」怪兽加入手卡；手卡没有「治安战警队」怪兽的话
第 1 个效果发动不了，墓地没有的话第 2 个效果发动不了；两个效果共用 1 回合 1 张 -/
theorem puzzle205_rules :
    ((puzzle205 2500).run [.activate 0 none, .pass, .pass, .choose (some (.hand 0 false))]).isSome = false ∧
    ((puzzle205 2500).run [.activate 0 none, .pass, .pass, .choose (some (.hand 0 true))]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos)) = some [("治安战警队 拔刃者", .defense)] ∧
    ((State.setup { hand := [sForceShowdown], grave := [sForceEdgeRazor] } {}).run
      [.activate 0 (some (.altAt 0 (.grave .mine 0))), .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.grave.map (·.name))) = some (["治安战警队 拔刃者"], ["治安战警队对决"]) ∧
    ((State.setup { hand := [sForceShowdown], grave := [sForceEdgeRazor] } {}).run [.activate 0 none]).isSome =
      false ∧
    ((State.setup { hand := [sForceShowdown, sForceEdgeRazor] } {}).run
      [.activate 0 (some (.altAt 0 (.grave .mine 0)))]).isSome = false ∧
    ((State.setup { hand := [sForceShowdown, sForceShowdown], grave := [sForceEdgeRazor] } {}).run
      [.activate 0 (some (.altAt 0 (.grave .mine 0))), .pass, .pass, .activate 0 none]).isSome = false := by
  decide


/-! # 第六十部分：把这张卡变成里侧守备表示

「1 回合 1 次：可以把这张卡变成里侧守备表示」的起动效果（`TrigEffect.turnSet`）：这一环记着发动的怪兽自己，结算时
它还表侧表示的话变成里侧守备表示。效果改变表示形式不算改变表示形式（ygopro 不设 `STATUS_CANNOT_CHANGE_FORM`），
所以这回合没有召唤、没有改变过表示形式、没有攻击的话，之后还能反转召唤，「反转召唤成功时」的效果
（`TrigWhen.flipSummoned`）诱发。「1 回合 1 次」变成里侧表示也不重置（`MonsterSpec.keepsOnce`），反转召唤之后
这回合不能再发动。 -/

/-! ## 残局 206：隐形鸟

自己场上有上一回合召唤的隐形鸟（3 星，700 攻 / 1700 守。①：自己主要阶段才能发动。这张卡变成里侧守备表示
（1 回合只有 1 次）。②：这张卡反转召唤成功的场合发动。给与对方 1000 伤害）。对手场上什么都没有。

直接攻击只有 700。先把隐形鸟变成里侧守备表示，再反转召唤：给与对方 1000 伤害，再直接攻击：1700。
对手盖着月之书的话，可以在攻击宣言时把隐形鸟变成里侧表示，只剩 1000；在发动①的时候连锁月之书也没用：
隐形鸟变成了里侧表示，①什么都不做，还是能反转召唤。 -/

def puzzle206 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup { monsters := [stealthBird.toMonster] } { lp, spellTraps := oppSet }

/-- 变成里侧守备表示，反转召唤（②的效果给与 1000 伤害），直接攻击 -/
theorem puzzle206_line :
    (puzzle206 [] 1700).isLethal [.ignite 0 [] none, .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle206_wins : (puzzle206 [] 1700).Wins := by win_search

theorem puzzle206_lp1701 : ¬ (puzzle206 [] 1701).Wins := by no_win_search

/-- 对手盖着月之书的话只能赢到 1000 -/
theorem puzzle206_moon : (puzzle206 [bookOfMoon.toSet] 1000).Wins ∧ ¬ (puzzle206 [bookOfMoon.toSet] 1001).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- ①结算之后隐形鸟是里侧守备表示，「1 回合 1 次」用过了；反转召唤之后不能再发动①；在①的时候连锁月之书的话
①什么都不做，「1 回合 1 次」还是用过了，还能反转召唤、②给与 1000 伤害；这回合召唤的隐形鸟变成里侧表示之后不能反转
召唤；被攻击翻开的隐形鸟的②不诱发 -/
theorem puzzle206_rules :
    ((puzzle206 [] 1700).run [.ignite 0 [] none, .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.pos, m.onceUsed)) = some [(.faceDown, true)] ∧
    ((puzzle206 [] 1700).run [.ignite 0 [] none, .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass,
      .ignite 0 [] none]).isSome = false ∧
    ((puzzle206 [bookOfMoon.toSet] 8000).run [.ignite 0 [] none, .activateSet 0 (some (.monster .mine 0)), .pass,
      .pass, .changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.pos, m.onceUsed), s.opp.lp)) = some ([(.attack, true)], 7000) ∧
    ((puzzle206 [bookOfMoon.toSet] 8000).run [.ignite 0 [] none, .activateSet 0 (some (.monster .mine 0)), .pass,
      .pass, .ignite 0 [] none]).isSome = false ∧
    ((State.setup { hand := [stealthBird] } {}).run [.summon 0 [], .pass, .pass, .ignite 0 [] none, .pass, .pass,
      .changePosition 0]).isSome = false ∧
    ((State.setup { monsters := [vorseRaider.toMonster] } { monsters := [stealthBird.toMonster .faceDown] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.opp.lp, s.pending.length, s.opp.grave.map (·.name))) = some (8000, 0, ["隐形鸟"]) := by
  decide +kernel

/-! ## 残局 207：圣甲虫群

自己场上有上一回合召唤的圣甲虫群（3 星，500 攻 / 1000 守。1 回合 1 次可以变回里侧守备表示。这张卡反转召唤成功时，
破坏对方场上 1 只怪兽），手卡是血腥魔兽人（1900 攻）。对手场上有青眼白龙（3000 攻）。

圣甲虫群变成里侧守备表示再反转召唤，破坏青眼白龙；召唤血腥魔兽人，两只直接攻击：2400。 -/

def puzzle207 (lp : Nat) : State :=
  State.setup { monsters := [swarmOfScarabs.toMonster], hand := [vorseRaider] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 变成里侧守备表示，反转召唤破坏青眼白龙，召唤血腥魔兽人，两只直接攻击 -/
theorem puzzle207_line :
    (puzzle207 2400).isLethal [.ignite 0 [] none, .pass, .pass, .changePosition 0,
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle207_wins : (puzzle207 2400).Wins := by win_search

theorem puzzle207_lp2401 : ¬ (puzzle207 2401).Wins := by no_win_search

/-! ## 残局 208：蝗虫的军势

自己场上有上一回合召唤的蝗虫的军势（3 星，1000 攻 / 500 守。1 回合 1 次可以变回里侧守备表示。这张卡反转召唤成功时，
破坏对方场上 1 张魔法·陷阱卡）和血腥魔兽人（1900 攻）。对手盖着神圣防护罩 -反射镜力-。

直接进入战斗阶段的话，反射镜力把两只都破坏。蝗虫的军势变成里侧守备表示再反转召唤，破坏反射镜力，两只直接攻击：2900。 -/

def puzzle208 (lp : Nat) : State :=
  State.setup { monsters := [swarmOfLocusts.toMonster, vorseRaider.toMonster] }
    { lp, spellTraps := [mirrorForce.toSet] }

/-- 变成里侧守备表示，反转召唤破坏反射镜力，两只直接攻击 -/
theorem puzzle208_line :
    (puzzle208 2900).isLethal [.ignite 0 [] none, .pass, .pass, .changePosition 0,
      .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle208_wins : (puzzle208 2900).Wins := by win_search

theorem puzzle208_lp2901 : ¬ (puzzle208 2901).Wins := by no_win_search

/-- 直接进入战斗阶段就赢不了 -/
theorem puzzle208_battle_first : (puzzle208 1).hasWinAfter [.toBattle, .pass, .pass] = false := by decide +kernel

/-- 死亡骆驼反转召唤成功时抽 1 张；石像迎击炮只有变成里侧守备表示的效果，反转召唤之后不能再发动；
里侧表示的怪兽不能发动 -/
theorem puzzle208_rules :
    ((State.setup { monsters := [desLacooda.toMonster], deck := [ookazi, ookazi] } {}).run
      [.ignite 0 [] none, .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.deck.length)) = some (["昼夜的大火灾"], 1) ∧
    ((State.setup { monsters := [moaiInterceptorCannons.toMonster] } {}).run
      [.ignite 0 [] none, .pass, .pass, .changePosition 0]).map
      (fun s => (s.me.monsters.map fun m => (m.pos, m.onceUsed), s.pending.length)) = some ([(.attack, true)], 0) ∧
    ((State.setup { monsters := [moaiInterceptorCannons.toMonster] } {}).run
      [.ignite 0 [] none, .pass, .pass, .changePosition 0, .pass, .pass, .ignite 0 [] none]).isSome = false ∧
    ((State.setup { monsters := [moaiInterceptorCannons.toMonster .faceDown] } {}).run [.ignite 0 [] none]).isSome =
      false := by
  decide +kernel


/-! # 第六十一部分：可以作为 2 只的数量解放

「上级召唤满足某种条件的怪兽的场合，这张卡可以作为 2 只的数量解放」（`MonsterSpec.doubleTribute`）：上级召唤、
上级盖放的解放只数不超过要解放的数量，算作的数量合计不少于它（`State.tributeOk`）。效果无效的话只算 1 只，
里侧表示也算 2 只（ygopro 的 `field::get_summon_release_list`：`EFFECT_DOUBLE_TRIBUTE` 是单体效果，不看表示形式，
`STATUS_DISABLED` 的话不适用）。 -/

/-! ## 残局 209：帝王海马

自己场上有帝王海马（4 星，1700 攻。光属性怪兽上级召唤的场合，这张卡可以作为 2 只的数量解放）和血腥魔兽人
（1900 攻），手卡是青眼白龙（光属性，8 星，3000 攻）。对手场上什么都没有。

不召唤直接攻击是 3600；解放两只召唤青眼白龙只有 3000。只解放帝王海马召唤青眼白龙，和血腥魔兽人一起直接攻击：4900。 -/

def puzzle209 (lp : Nat) : State :=
  State.setup { monsters := [kaiserSeaHorse.toMonster, vorseRaider.toMonster], hand := [blueEyesWhiteDragon] } { lp }

/-- 只解放帝王海马召唤青眼白龙，两只直接攻击 -/
theorem puzzle209_line :
    (puzzle209 4900).isLethal [.summon 0 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle209_wins : (puzzle209 4900).Wins := by win_search

theorem puzzle209_lp4901 : ¬ (puzzle209 4901).Wins := by no_win_search

/-- 帝王海马和别的怪兽一起解放也可以（2 只）；里侧表示的帝王海马也算 2 只，上级盖放也一样；暗属性的黑魔术师不行；
禁忌的圣杯让帝王海马的效果无效之后只算 1 只，要再解放 1 只 -/
theorem puzzle209_rules :
    ((puzzle209 8000).run [.summon 0 [0, 1]]).map (fun s => (s.me.monsters.map (·.name), s.me.grave.length)) =
      some (["青眼白龙"], 2) ∧
    ((State.setup { monsters := [kaiserSeaHorse.toMonster .faceDown], hand := [blueEyesWhiteDragon] } {}).run
      [.summon 0 [0]]).isSome = true ∧
    ((State.setup { monsters := [kaiserSeaHorse.toMonster], hand := [blueEyesWhiteDragon] } {}).run
      [.set 0 [0]]).map (fun s => s.me.monsters.map fun m => (m.name, m.pos)) = some [("青眼白龙", .faceDown)] ∧
    ((State.setup { monsters := [kaiserSeaHorse.toMonster], hand := [darkMagician] } {}).run
      [.summon 0 [0]]).isSome = false ∧
    ((State.setup { monsters := [kaiserSeaHorse.toMonster, vorseRaider.toMonster],
                    hand := [forbiddenChalice, blueEyesWhiteDragon] } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass, .summon 0 [0]]).isSome = false ∧
    ((State.setup { monsters := [kaiserSeaHorse.toMonster, vorseRaider.toMonster],
                    hand := [forbiddenChalice, blueEyesWhiteDragon] } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass, .summon 0 [0, 1]]).isSome = true := by
  decide

/-! ## 残局 210：双价体和帝王海马

自己场上有双价体（4 星，1700 攻。暗属性怪兽上级召唤的场合，这张卡可以作为 2 只的数量解放）和帝王海马（1700 攻），
手卡是黑魔术师（暗属性，7 星，2500 攻）和青眼白龙（光属性，8 星，3000 攻）。对手场上什么都没有。

解放双价体召唤黑魔术师是 4200；解放帝王海马召唤青眼白龙，和双价体一起直接攻击：4700。 -/

def puzzle210 (lp : Nat) : State :=
  State.setup { monsters := [doubleCoston.toMonster, kaiserSeaHorse.toMonster],
                hand := [darkMagician, blueEyesWhiteDragon] } { lp }

/-- 解放帝王海马召唤青眼白龙，两只直接攻击 -/
theorem puzzle210_line :
    (puzzle210 4700).isLethal [.summon 1 [1], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle210_wins : (puzzle210 4700).Wins := by win_search

theorem puzzle210_lp4701 : ¬ (puzzle210 4701).Wins := by no_win_search

/-- 双价体可以单独解放召唤黑魔术师，不能单独解放召唤青眼白龙；帝王海马反过来 -/
theorem puzzle210_rules :
    ((puzzle210 8000).run [.summon 0 [0]]).isSome = true ∧ ((puzzle210 8000).run [.summon 1 [0]]).isSome = false ∧
    ((puzzle210 8000).run [.summon 0 [1]]).isSome = false := by
  decide

/-! ## 残局 211：圣构体

自己场上有圣构体（4 星，1500 攻。光属性的通常怪兽上级召唤的场合，这张卡可以作为 2 只的数量解放）和血腥魔兽人
（1900 攻），手卡是雷魔神-桑迦（光属性的效果怪兽，7 星，2600 攻）和青眼白龙（光属性的通常怪兽，3000 攻）。
对手场上什么都没有。

桑迦不是通常怪兽，要解放两只，只有 2600；解放圣构体召唤青眼白龙，和血腥魔兽人一起直接攻击：4900。 -/

def puzzle211 (lp : Nat) : State :=
  State.setup { monsters := [lightEffigy.toMonster, vorseRaider.toMonster],
                hand := [sangaOfTheThunder, blueEyesWhiteDragon] } { lp }

/-- 解放圣构体召唤青眼白龙，两只直接攻击 -/
theorem puzzle211_line :
    (puzzle211 4900).isLethal [.summon 1 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle211_wins : (puzzle211 4900).Wins := by win_search

theorem puzzle211_lp4901 : ¬ (puzzle211 4901).Wins := by no_win_search

/-- 圣构体不能单独解放召唤桑迦，和血腥魔兽人一起可以；暗构体可以单独解放召唤黑魔术师 -/
theorem puzzle211_rules :
    ((puzzle211 8000).run [.summon 0 [0]]).isSome = false ∧ ((puzzle211 8000).run [.summon 0 [0, 1]]).isSome = true ∧
    ((State.setup { monsters := [darkEffigy.toMonster], hand := [darkMagician] } {}).run
      [.summon 0 [0]]).isSome = true := by
  decide

/-! # 第六十二部分：可以不用解放作召唤

「……的场合，这张卡可以不用解放作召唤」（`MonsterSpec.freeSummon`）：条件成立、主要怪兽区有空位的话，5 星以上的
这张卡也可以不解放通常召唤（`State.freeSummonOk`）。只是召唤，不能盖放（ygopro 的 `EFFECT_SUMMON_PROC`，没有
`EFFECT_SET_PROC`）；条件不成立的话照常解放。 -/

/-! ## 残局 212：电子鲨

自己场上有里侧守备表示的彩虹鱼（水属性，4 星，1800 攻），手卡是电子鲨（5 星，2100 攻。自己场上有水属性怪兽表侧表示
存在的场合，这张卡可以不用解放作召唤）。对手场上什么都没有。

里侧表示的彩虹鱼不算；解放彩虹鱼召唤电子鲨只有 2100。先反转召唤彩虹鱼，再不解放召唤电子鲨，两只直接攻击：3900。 -/

def puzzle212 (lp : Nat) : State :=
  State.setup { monsters := [c7ColoredFish.toMonster .faceDown], hand := [cyberShark] } { lp }

/-- 反转召唤彩虹鱼，不解放召唤电子鲨，两只直接攻击 -/
theorem puzzle212_line :
    (puzzle212 3900).isLethal [.changePosition 0, .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle212_wins : (puzzle212 3900).Wins := by win_search

theorem puzzle212_lp3901 : ¬ (puzzle212 3901).Wins := by no_win_search

/-- 彩虹鱼里侧表示时不能不解放召唤，解放它可以；不能不解放盖放；次世代热炉人（场上有表侧表示的次世代控制员）、
星间龙 秒差龙（场上有表侧表示的 8 星怪兽）、光神机-樱火（没有条件）一样；强力侵略者看对方场上的怪兽，里侧表示的也算 -/
theorem puzzle212_rules :
    ((puzzle212 8000).run [.summon 0 []]).isSome = false ∧
    ((puzzle212 8000).run [.summon 0 [0]]).map (fun s => s.me.monsters.map (·.name)) = some ["电子鲨"] ∧
    ((puzzle212 8000).run [.changePosition 0, .pass, .pass, .set 0 []]).isSome = false ∧
    ((State.setup { monsters := [genexController.toMonster], hand := [genexFurnace] } {}).run
      [.summon 0 []]).isSome = true ∧
    ((State.setup { monsters := [genexController.toMonster .faceDown], hand := [genexFurnace] } {}).run
      [.summon 0 []]).isSome = false ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [parsecTheInterstellarDragon] } {}).run
      [.summon 0 []]).isSome = true ∧
    ((State.setup { hand := [majesticMechOhka] } {}).run [.summon 0 []]).isSome = true ∧
    ((State.setup { hand := [mistArchfiend] } {}).run [.set 0 []]).isSome = false ∧
    ((State.setup { hand := [powerInvader] }
        { monsters := [ancientSorcerer.toMonster .faceDown, alligatorsSword.toMonster .faceDown] }).run
      [.summon 0 []]).isSome = true := by
  decide

/-! ## 残局 213：疾风之暗黑骑士 盖亚

自己场上有血腥魔兽人（1900 攻），手卡是突进（速攻魔法，攻击力上升 700）和疾风之暗黑骑士 盖亚（7 星，2300 攻。
这张卡是自己手卡只有 1 张的场合，这张卡可以不用解放作召唤）。对手场上什么都没有。

手卡有 2 张，盖亚不能不解放召唤；解放血腥魔兽人召唤盖亚再用突进只有 3000。先用突进让手卡只剩盖亚，不解放召唤盖亚，
两只直接攻击：4900。 -/

def puzzle213 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster], hand := [rushRecklessly, swiftGaiaTheFierceKnight] } { lp }

/-- 突进加在血腥魔兽人上，不解放召唤盖亚，两只直接攻击 -/
theorem puzzle213_line :
    (puzzle213 4900).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle213_wins : (puzzle213 4900).Wins := by win_search

theorem puzzle213_lp4901 : ¬ (puzzle213 4901).Wins := by no_win_search

/-- 手卡有 2 张时不能不解放召唤盖亚（7 星要解放 2 只，只解放 1 只也不行）；用了突进之后可以 -/
theorem puzzle213_rules :
    ((puzzle213 8000).run [.summon 1 []]).isSome = false ∧ ((puzzle213 8000).run [.summon 1 [0]]).isSome = false ∧
    ((puzzle213 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .summon 0 []]).map
      (fun s => s.me.monsters.map (·.name)) = some ["血腥魔兽人", "疾风之暗黑骑士 盖亚"] := by
  decide

/-! ## 残局 214：强力侵略者

自己场上有血腥魔兽人（1900 攻），手卡是强力侵略者（5 星，2200 攻。对方场上有怪兽 2 只以上存在的场合，这张卡可以
不用解放作召唤）和地割（破坏对方场上攻击力最低的 1 只表侧表示怪兽）。对手场上有古代魔导士（1000 攻）和
翼龙战士（1500 攻）。

先用地割的话对方只剩 1 只，强力侵略者要解放才能召唤。先不解放召唤强力侵略者，再用地割破坏古代魔导士，
强力侵略者攻击翼龙战士（700），血腥魔兽人直接攻击：2600。 -/

def puzzle214 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster], hand := [powerInvader, fissure] }
    { lp, monsters := [ancientSorcerer.toMonster, alligatorsSword.toMonster] }

/-- 不解放召唤强力侵略者，地割破坏古代魔导士，强力侵略者攻击翼龙战士，血腥魔兽人直接攻击 -/
theorem puzzle214_line :
    (puzzle214 2600).isLethal [.summon 0 [], .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle214_wins : (puzzle214 2600).Wins := by win_search

theorem puzzle214_lp2601 : ¬ (puzzle214 2601).Wins := by no_win_search

/-- 地割之后对方只有 1 只，不能不解放召唤强力侵略者，解放血腥魔兽人可以 -/
theorem puzzle214_rules :
    ((puzzle214 8000).run [.activate 1 none, .pass, .pass, .summon 0 []]).isSome = false ∧
    ((puzzle214 8000).run [.activate 1 none, .pass, .pass, .summon 0 [0]]).isSome = true := by
  decide

/-! # 第六十三部分：只在伤害步骤内的攻击力变化

「……的场合，这张卡的攻击力只在伤害步骤内上升（下降）n」（`MonsterSpec.inBattle`）：只在攻击宣言之后的伤害步骤里、
只对进行战斗的两只怪兽算进去（`State.battleMod`）。攻击宣言时发动的陷阱卡（魔法筒）看到的还是原本的攻击力。
条件看这次战斗：是不是这张卡攻击、是不是直接攻击，战斗的对方怪兽的属性、是不是通常怪兽、在不在额外怪兽区。
里侧守备表示的攻击对象先翻开，翻开之后才看它的属性。 -/

/-! ## 残局 215：冲刺战士和魔法筒

自己 1000 基本分，场上有冲刺战士（600 攻。这张卡攻击的场合，伤害步骤内攻击力上升 1200）和电子化明星（1200 攻。
这张卡直接攻击的场合，伤害步骤内攻击力上升 500）。对手场上没有怪兽，盖放着魔法筒（对方怪兽的攻击宣言时，
那次攻击无效，给与对方那只怪兽的攻击力数值的伤害）。

魔法筒在攻击宣言时发动，那时冲刺战士的攻击力还是 600；电子化明星的攻击被弹回的话是 1200，自己就输了。
所以先用冲刺战士攻击：对手不发动魔法筒的话，直接攻击 1800；发动的话自己剩 400，电子化明星再直接攻击 1700。
对手 1700 基本分正好。自己只有 600 基本分的话，冲刺战士被弹回的 600 伤害也受不起。 -/

def puzzle215 (me opp : Nat) : State :=
  State.setup { lp := me, monsters := [dashWarrior.toMonster, etoileCyber.toMonster] }
    { lp := opp, spellTraps := [magicCylinder.toSet] }

/-- 冲刺战士直接攻击，对手用魔法筒弹回（600 伤害），电子化明星直接攻击 -/
theorem puzzle215_line :
    (puzzle215 1000 1700).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle215_wins : (puzzle215 1000 1700).Wins := by win_search

theorem puzzle215_lp1701 : ¬ (puzzle215 1000 1701).Wins := by no_win_search

/-- 自己的基本分要比冲刺战士原本的攻击力多 -/
theorem puzzle215_my_lp : (puzzle215 601 1700).Wins ∧ ¬ (puzzle215 600 1).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 魔法筒给与的伤害是攻击宣言时的攻击力：冲刺战士 600，电子化明星 1200；直接攻击的伤害是 1800、1700；
攻击怪兽时电子化明星不上升，冲刺战士上升（古代魔导士 1000 攻：200、800） -/
theorem puzzle215_rules :
    ((puzzle215 1000 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass,
      .pass]).map (·.me.lp) = some 400 ∧
    ((puzzle215 1000 8000).run [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .pass,
      .pass]).map (·.me.lp) = some 0 ∧
    ((puzzle215 1000 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
      (·.opp.lp) = some 6200 ∧
    ((puzzle215 1000 8000).run [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]).map
      (·.opp.lp) = some 6300 ∧
    ((State.setup { monsters := [etoileCyber.toMonster] } { monsters := [ancientSorcerer.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 7800 ∧
    ((State.setup { monsters := [dashWarrior.toMonster] } { monsters := [ancientSorcerer.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 7200 := by
  decide

/-! ## 残局 216：蒸汽机人和正义盟军 风哮怪

自己场上有紫翠玉龙（光属性，2000 攻）和血腥魔兽人（暗属性，1900 攻），手卡是突进（速攻魔法，攻击力上升 700）。
对手场上有蒸汽机人（1800 攻。这张卡攻击对方怪兽的场合，伤害步骤内攻击力上升 500；被对方怪兽攻击的场合，
伤害步骤内攻击力下降 500）和正义盟军 风哮怪（1900 攻。和光属性的表侧表示怪兽战斗的场合，伤害步骤内攻击力上升 700）。

蒸汽机人被攻击时只有 1300；风哮怪被紫翠玉龙攻击时有 2600，被血腥魔兽人攻击时还是 1900。
突进加在血腥魔兽人上攻击风哮怪（2600 - 1900 = 700），紫翠玉龙攻击蒸汽机人（2000 - 1300 = 700）：1400。
突进加在紫翠玉龙上攻击风哮怪只有 100。 -/

def puzzle216 (lp : Nat) : State :=
  State.setup { monsters := [alexandriteDragon.toMonster, vorseRaider.toMonster], hand := [rushRecklessly] }
    { lp, monsters := [steamroid.toMonster, allyOfJusticeRudra.toMonster] }

/-- 突进加在血腥魔兽人上攻击风哮怪，紫翠玉龙攻击蒸汽机人 -/
theorem puzzle216_line :
    (puzzle216 1400).isLethal [.activate 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 1), .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle216_wins : (puzzle216 1400).Wins := by win_search

theorem puzzle216_lp1401 : ¬ (puzzle216 1401).Wins := by no_win_search

/-- 突进加在紫翠玉龙上攻击风哮怪：2700 - 2600 = 100；不加的话紫翠玉龙被破坏，自己受到 600；
血腥魔兽人攻击风哮怪是同归于尽；血腥魔兽人攻击蒸汽机人：1900 - 1300 = 600 -/
theorem puzzle216_rules :
    ((puzzle216 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 1), .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 7900 ∧
    ((puzzle216 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.monsters.length)) = some (7400, 1) ∧
    ((puzzle216 8000).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length)) = some (1, 1) ∧
    ((puzzle216 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (·.opp.lp) = some 7400 := by
  decide

/-! ## 残局 217：人狮兽和复王龙EX

自己场上有人狮兽（1500 攻。和通常怪兽以外的怪兽战斗的场合，伤害步骤内攻击力上升 500）和复王龙EX（1900 攻。
和额外怪兽区的怪兽战斗的场合，伤害步骤内攻击力·守备力上升 800）。对手场上有额外怪兽区的流量幽灵（连接 3，1800 攻）
和暗黑迅猛龙（1800 攻。被对方怪兽攻击的场合，伤害步骤内攻击力下降 400）。

复王龙EX 攻击流量幽灵（2700 - 1800 = 900），人狮兽攻击暗黑迅猛龙（2000 - 1400 = 600）：1500。
反过来只有 500 + 200 = 700；流量幽灵在主要怪兽区的话复王龙EX 不上升，也只有 700。 -/

def puzzle217 (z : Zone) (lp : Nat) : State :=
  State.setup { monsters := [leotaur.toMonster, reEX.toMonster] }
    { lp, monsters := [trafficGhost.toMonster (zone := z), blackVeloci.toMonster] }

/-- 复王龙EX 攻击流量幽灵，人狮兽攻击暗黑迅猛龙 -/
theorem puzzle217_line :
    (puzzle217 (.emz false) 1500).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle217_wins : (puzzle217 (.emz false) 1500).Wins := by win_search

theorem puzzle217_lp1501 : ¬ (puzzle217 (.emz false) 1501).Wins := by no_win_search

/-- 流量幽灵在主要怪兽区（第 2 格）的话只有 700 -/
theorem puzzle217_main : (puzzle217 (.col 2) 700).Wins ∧ ¬ (puzzle217 (.col 2) 701).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 人狮兽攻击流量幽灵（连接怪兽不是通常怪兽）：200；复王龙EX 攻击暗黑迅猛龙：500，攻击主要怪兽区的流量幽灵：100；
人狮兽攻击翼龙战士（通常怪兽，1500 攻）是同归于尽；月之女战士（2100 攻，和光属性的表侧表示怪兽战斗的场合上升 1000）
攻击里侧守备表示的青眼白龙（守备力 2500）：翻开之后是光属性，3100 破坏它；太阳之战士（2100 攻，和暗属性的怪兽战斗的
场合上升 500）攻击血腥魔兽人：700 -/
theorem puzzle217_rules :
    ((puzzle217 (.emz false) 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass]).map (·.opp.lp) = some 7800 ∧
    ((puzzle217 (.emz false) 8000).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass,
      .pass]).map (·.opp.lp) = some 7500 ∧
    ((puzzle217 (.col 2) 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
      .pass]).map (·.opp.lp) = some 7900 ∧
    ((State.setup { monsters := [leotaur.toMonster] } { monsters := [alligatorsSword.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length)) = some (0, 0) ∧
    ((State.setup { monsters := [penumbralSoldierLady.toMonster] }
        { monsters := [blueEyesWhiteDragon.toMonster .faceDown] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.monsters.length)) = some (8000, 0) ∧
    ((State.setup { monsters := [luminousSoldier.toMonster] } { monsters := [vorseRaider.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 7300 := by
  decide

/-! # 第六十四部分：按手卡、魔法与陷阱区、除外的卡的张数变化的攻击力

「每有 1 张……，攻击力上升（下降）n」（`MonsterSpec.atkPer`）现在还能数自己的手卡（姆卡姆卡、秒杀之暗杀者）、
自己除外的卡（黄金人工生命体，里侧除外的也算）、自己和对方的魔法与陷阱区的卡（龙脉栖息者、新空间侠·火焰甲虫）；
按张数下降的（`StatPer.down`）和别的修正加在一起之后才取 0（ygopro 的 `card::get_atk_def`）。
连锁上发动的魔法陷阱卡在 ygopro 里还在场上，也要数（`State.chainCards`）：魔法筒结算时自己也算。
另外，旧写法的「全部风属性的怪兽攻击力上升 500，地属性的怪兽攻击力下降 400」（刃蝇、金毛犼、海星小子、见习魔女）
也认作给场上的怪兽加减攻击力（`Boost`）。 -/

/-! ## 残局 218：秒杀之暗杀者和姆卡姆卡

自己场上有秒杀之暗杀者（2000 攻。自己的手卡每有 1 张，攻击力·守备力下降 400）和姆卡姆卡（600 攻。
自己的手卡每有 1 张，攻击力·守备力上升 300），手卡是 1 张突进（速攻魔法，攻击力上升 700）。对手场上没有卡。

手卡有 1 张的时候秒杀之暗杀者是 1600，姆卡姆卡是 900。先用姆卡姆卡直接攻击（900），然后把突进加在秒杀之暗杀者上：
手卡没有了，2000 + 700 = 2700。一共 3600。先用突进的话姆卡姆卡只有 600：3300；先用秒杀之暗杀者攻击、
突进加在姆卡姆卡上：1600 + 1300 = 2900；不用突进只有 2500。 -/

def puzzle218 (lp : Nat) : State :=
  State.setup { monsters := [flashAssailant.toMonster, mukaMuka.toMonster], hand := [rushRecklessly] } { lp }

/-- 姆卡姆卡直接攻击，突进加在秒杀之暗杀者上，秒杀之暗杀者直接攻击 -/
theorem puzzle218_line :
    (puzzle218 3600).isLethal [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle218_wins : (puzzle218 3600).Wins := by win_search

theorem puzzle218_lp3601 : ¬ (puzzle218 3601).Wins := by no_win_search

/-- 开始时秒杀之暗杀者 1600 / 1600，姆卡姆卡 900 / 600；在主要阶段把突进加在姆卡姆卡上：手卡没有了，
秒杀之暗杀者 2000 / 2000，姆卡姆卡 1300 / 300。先用突进再攻击：3300；先用秒杀之暗杀者攻击、突进加在姆卡姆卡上：2900；
不用突进：2500。手卡 7 张时秒杀之暗杀者的攻击力是 0（不是负数），
发动 1 张突进之后是 2000 + 700 - 2400 = 300（ygopro 也是全部加起来之后才取 0），手卡 6 张时是 700。
手卡有 2 张突进时对手连锁突进发动内置式机枪（对方每有 1 张手卡和场上的卡，200 伤害）：手卡 1 张、怪兽 2 只，
还有连锁上的突进（ygopro 里它已经在场上了）：800。再连锁第 2 张突进的话，它先结算、送去墓地，
可是 ygopro 里整个连锁结算完才离场，机枪结算时还要数它（`State.leaving`）：手卡 0 张，还是 800 -/
theorem puzzle218_rules :
    (puzzle218 8000).me.monsters.map (fun m => ((puzzle218 8000).atkOf .mine m, (puzzle218 8000).defOf .mine m)) =
      [(1600, 1600), (900, 600)] ∧
    ((puzzle218 8000).run [.activate 0 (some (.monster .mine 1)), .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (s.atkOf .mine m, s.defOf .mine m)) = some [(2000, 2000), (1300, 300)] ∧
    ((puzzle218 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) =
      some 4700 ∧
    ((puzzle218 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]).map
      (·.opp.lp) = some 5100 ∧
    ((puzzle218 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 5500 ∧
    ((State.setup { monsters := [flashAssailant.toMonster], hand := List.replicate 7 rushRecklessly } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 8000 ∧
    ((State.setup { monsters := [flashAssailant.toMonster], hand := List.replicate 7 rushRecklessly } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
        .pass, .pass]).map (·.opp.lp) = some 7700 ∧
    ((State.setup { monsters := [flashAssailant.toMonster], hand := List.replicate 6 rushRecklessly } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
        .pass, .pass]).map (·.opp.lp) = some 7300 ∧
    ((State.setup
        { monsters := [flashAssailant.toMonster, mukaMuka.toMonster], hand := [rushRecklessly, rushRecklessly] }
        { spellTraps := [secretBarrel.toSet] }).run
      [.activate 0 (some (.monster .mine 0)), .activateSet 0 none, .pass, .pass]).map (·.me.lp) = some 7200 ∧
    ((State.setup
        { monsters := [flashAssailant.toMonster, mukaMuka.toMonster], hand := [rushRecklessly, rushRecklessly] }
        { spellTraps := [secretBarrel.toSet] }).run
      [.activate 0 (some (.monster .mine 0)), .activateSet 0 none, .activate 0 (some (.monster .mine 0)), .pass,
        .pass]).map (·.me.lp) = some 7200 := by
  decide

/-! ## 残局 219：见习魔女

自己场上有血腥魔兽人（暗属性，1900 攻）和紫翠玉龙（光属性，2000 攻）。对手场上有见习魔女（暗属性，550 攻。
场上的暗属性怪兽攻击力上升 500，光属性怪兽攻击力下降 400）。

见习魔女也给自己这边的血腥魔兽人加攻击力：2400 攻击见习魔女（1050），1350；见习魔女被破坏之后
紫翠玉龙回到 2000，直接攻击：一共 3350。先用紫翠玉龙（1600）攻击的话只有 550 + 1900 = 2450。 -/

def puzzle219 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster, alexandriteDragon.toMonster] }
    { lp, monsters := [witchsApprentice.toMonster] }

/-- 血腥魔兽人攻击见习魔女，紫翠玉龙直接攻击 -/
theorem puzzle219_line :
    (puzzle219 3350).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle219_wins : (puzzle219 3350).Wins := by win_search

theorem puzzle219_lp3351 : ¬ (puzzle219 3351).Wins := by no_win_search

/-- 紫翠玉龙先攻击：5550；见习魔女是守备表示（守备力 500）的话 2000；金毛犼（地属性上升 500，风属性下降 400）
和刃蝇（风属性上升 500，地属性下降 400）一起在场上：400 + 700；海星小子（水属性上升 500，炎属性下降 400）
和新空间侠·火焰甲虫（炎属性，500 攻）：1050 + 100 -/
theorem puzzle219_rules :
    ((puzzle219 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 5550 ∧
    ((State.setup { monsters := [vorseRaider.toMonster, alexandriteDragon.toMonster] }
        { monsters := [witchsApprentice.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
        .pass]).map (·.opp.lp) = some 6000 ∧
    ((State.setup { monsters := [milusRadiant.toMonster, bladefly.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
        .pass]).map (·.opp.lp) = some 6900 ∧
    ((State.setup { monsters := [starBoy.toMonster, neoSpacianFlareScarab.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
        .pass]).map (·.opp.lp) = some 6850 := by
  decide

/-! ## 残局 220：新空间侠·火焰甲虫和和平使者

自己场上有新空间侠·火焰甲虫（500 攻。对方场上的魔法·陷阱卡每有 1 张，攻击力上升 400），手卡是旋风。
对手场上有表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击宣言），盖放着魔法筒和黑洞（这回合发动不了）。

盖放的卡也算：火焰甲虫现在是 1700，不能攻击。用旋风破坏和平使者的话是 1300，攻击被魔法筒弹回；
破坏魔法筒的话也是 1300，可以攻击：1300。 -/

def puzzle220 (lp : Nat) : State :=
  State.setup { monsters := [neoSpacianFlareScarab.toMonster], hand := [mysticalSpaceTyphoon] }
    { lp, spellTraps := [messengerOfPeace.toFaceUp, magicCylinder.toSet, darkHole.toSet] }

/-- 旋风破坏魔法筒，火焰甲虫直接攻击 -/
theorem puzzle220_line :
    (puzzle220 1300).isLethal [.activate 0 (some (.spellTrap .opp 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle220_wins : (puzzle220 1300).Wins := by win_search

theorem puzzle220_lp1301 : ¬ (puzzle220 1301).Wins := by no_win_search

/-- 不用旋风不能攻击；旋风破坏和平使者的话，魔法筒给与自己 1300（魔法筒结算时还在场上，火焰甲虫也数它）；
破坏黑洞的话也被弹回。野蛮人1号（1550 攻）和野蛮人2号（1800 攻）互相加 500：2050 + 2300；
野蛮人1号里侧表示的话野蛮人2号是 1800。龙脉栖息者（1500 攻）数自己的魔法与陷阱区的表侧表示的永续魔法：
盖放的混沌护盾不算；表侧表示的混沌护盾和和平使者都算，1500 + 600 = 2100（和平使者让它不能攻击） -/
theorem puzzle220_rules :
    ((puzzle220 8000).run [.toBattle, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((puzzle220 8000).run [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) =
      some (6700, 8000) ∧
    ((puzzle220 8000).run [.activate 0 (some (.spellTrap .opp 2)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .activateSet 1 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) =
      some (6700, 8000) ∧
    ((State.setup { monsters := [lavaBattleguard.toMonster, swampBattleguard.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
        .pass]).map (·.opp.lp) = some 3650 ∧
    ((State.setup { monsters := [lavaBattleguard.toMonster .faceDown, swampBattleguard.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 6200 ∧
    ((State.setup { monsters := [dwellerInTheDepths.toMonster], spellTraps := [yellowLusterShield.toSet] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 6500 ∧
    ((State.setup { monsters := [dwellerInTheDepths.toMonster],
                    spellTraps := [yellowLusterShield.toFaceUp, messengerOfPeace.toFaceUp] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 221：黄金人工生命体和强欲而贪欲之壶

自己场上有黄金人工生命体（1500 攻。自己除外的卡每有 1 张，攻击力·守备力上升 300）。手卡是强欲而贪欲之壶，
卡组 12 张：上面 10 张宝贝龙，然后是混沌护盾（永续魔法）和突进。对手场上没有卡。

强欲而贪欲之壶里侧除外卡组上面 10 张（里侧除外的也算）：黄金人工生命体 4500。抽到混沌护盾和突进，
突进再加 700：一共 5200。不用强欲而贪欲之壶只有 1500。 -/

def puzzle221 (lp : Nat) : State :=
  State.setup
    { monsters := [goldenHomunculus.toMonster], hand := [potOfDesires],
      deck := List.replicate 10 babyDragon ++ [yellowLusterShield, rushRecklessly] }
    { lp }

/-- 强欲而贪欲之壶，突进（手卡的第 2 张）加在黄金人工生命体上，直接攻击 -/
theorem puzzle221_line :
    (puzzle221 5200).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .activate 1 (some (.monster .mine 0)), .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle221_wins : (puzzle221 5200).Wins := by win_search

theorem puzzle221_lp5201 : ¬ (puzzle221 5201).Wins := by no_win_search

/-- 强欲而贪欲之壶之后：除外 10 张，手卡是混沌护盾和突进，黄金人工生命体 4500 / 4500；不用它直接攻击：1500。
场上还有龙脉栖息者（1500 攻。自己的魔法与陷阱区的表侧表示的永续魔法每有 1 张，攻击力上升 300）的话，
发动混沌护盾（守备力上升 300）之后黄金人工生命体 4500 / 4800，龙脉栖息者 1800 / 1000 -/
theorem puzzle221_rules :
    ((puzzle221 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.banished.length, s.me.hand.map (·.name), s.me.monsters.map fun m => (s.atkOf .mine m,
        s.defOf .mine m))) = some (10, ["混沌护盾", "突进"], [(4500, 4500)]) ∧
    ((puzzle221 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) =
      some 6500 ∧
    ((State.setup
        { monsters := [goldenHomunculus.toMonster, dwellerInTheDepths.toMonster], hand := [potOfDesires],
          deck := List.replicate 10 babyDragon ++ [yellowLusterShield, rushRecklessly] } {}).run
      [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.monsters.map fun m => (s.atkOf .mine m, s.defOf .mine m))) =
      some (["突进"], [(4500, 4800), (1800, 1000)]) := by
  decide

/-! # 第六十五部分：必须融合召唤的怪兽

「这张卡不用融合召唤不能特殊召唤」（「必须融合召唤」，ygopro 的 `aux.fuslimit`；同调、超量、连接怪兽是
`aux.synlimit`、`aux.xyzlimit`、`aux.linklimit`）的怪兽只能用自己那种召唤从额外卡组特殊召唤：融合召唤照样可以，
可是正规召唤过、送去墓地之后也不能被死者苏生这类效果特殊召唤（`MonsterSpec.noSpecial`，`Card.canSpecial_noSpecial`）。
别的额外卡组的怪兽只要正规召唤过就行（`Card.proper`）。「这张卡的融合召唤不用上记的卡不能进行」不用改什么：
模型里没有融合代替怪兽。另外，元素英雄 新星主战斗破坏对方怪兽时抽 1 张；元素英雄 闪光凤凰人数的是自己墓地的
「元素英雄」卡（魔法、陷阱卡也算，`CardFilter.sort` 是 `.any`）。 -/

/-! ## 残局 222：究极龙骑士和死者苏生

自己场上有青眼究极龙（4500 攻），手卡是死者苏生。自己墓地有正规召唤过的究极龙骑士（5000 攻。必须融合召唤；
自己场上的其他龙族怪兽每有 1 只，攻击力上升 500）、没有正规召唤过的电子双生龙（2800 攻，可以攻击 2 次）和
青眼白龙（3000 攻）。对手场上没有卡。

究极龙骑士正规召唤过也不能被死者苏生（不然 4500 + 5500 = 10000）；电子双生龙没有正规召唤过，也不行
（不然 4500 + 2800 × 2 = 10100）。只能苏生青眼白龙：4500 + 3000 = 7500。 -/

def puzzle222 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesUltimateDragon.toMonster], hand := [monsterReborn],
                grave := [{ dragonMasterKnight with proper := true }, cyberTwinDragon, blueEyesWhiteDragon] } { lp }

/-- 死者苏生墓地的第 2 张（青眼白龙），两只都直接攻击 -/
theorem puzzle222_line :
    (puzzle222 7500).isLethal [.activate 0 (some (.grave .mine 2 .main)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle222_wins : (puzzle222 7500).Wins := by win_search

theorem puzzle222_lp7501 : ¬ (puzzle222 7501).Wins := by no_win_search

/-- 死者苏生选不了究极龙骑士和没有正规召唤过的电子双生龙；正规召唤过的电子双生龙可以，攻击 2 次：10100。
场上有青眼究极龙、宝贝龙和混沌战士的话，究极龙骑士是 5000 + 500 × 2 = 6000。用融合把手卡的元素英雄 羽翼侠和
元素英雄 爆热女郎融合召唤元素英雄 凤凰人（必须融合召唤）可以 -/
theorem puzzle222_rules :
    (puzzle222 8000).run [.activate 0 (some (.grave .mine 0 .main))] = none ∧
    (puzzle222 8000).run [.activate 0 (some (.grave .mine 1 .main))] = none ∧
    ((State.setup { monsters := [blueEyesUltimateDragon.toMonster], hand := [monsterReborn],
                    grave := [{ cyberTwinDragon with proper := true }] } {}).run
      [.activate 0 (some (.grave .mine 0 .main)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
        .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
        .pass]).map (·.opp.lp) = some 0 ∧
    (let s := State.setup { monsters := [dragonMasterKnight.toMonster, blueEyesUltimateDragon.toMonster,
                                         babyDragon.toMonster, blackLusterSoldier5405694.toMonster] } {}
     s.me.monsters.map (s.atkOf .mine)) = [6000, 4500, 1200, 3000] ∧
    ((State.setup { hand := [polymerization, elementalHEROAvian, elementalHEROBurstinatrix],
                    extra := [elementalHEROPhoenixEnforcer] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false))]).map
      (·.me.monsters.map Monster.name) = some ["元素英雄 凤凰人"] := by
  decide

/-! ## 残局 223：元素英雄 荒野翼侠

自己场上有元素英雄 荒野翼侠（1900 攻。丢弃 1 张手卡，以场上 1 张魔法·陷阱卡为对象：破坏；没有次数限制），
手卡是突进（速攻魔法，攻击力上升 700）和宝贝龙。对手场上有表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击宣言），
盖放着魔法筒。

荒野翼侠的效果用两次，把两张手卡都丢弃，破坏和平使者和魔法筒，直接攻击：1900。留着突进的话只能破坏一张：
留着和平使者不能攻击，留着魔法筒的话攻击被弹回。 -/

def puzzle223 (lp : Nat) : State :=
  State.setup { monsters := [elementalHEROWildWingman.toMonster], hand := [rushRecklessly, babyDragon] }
    { lp, spellTraps := [messengerOfPeace.toFaceUp, magicCylinder.toSet] }

/-- 丢弃宝贝龙（第 1 张手卡）破坏和平使者，丢弃突进破坏魔法筒（这时是对手的第 0 张魔法·陷阱卡），直接攻击 -/
theorem puzzle223_line :
    (puzzle223 1900).isLethal [.ignite 0 [1] (some (.spellTrap .opp 0)), .pass, .pass,
      .ignite 0 [0] (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle223_wins : (puzzle223 1900).Wins := by win_search

theorem puzzle223_lp1901 : ¬ (puzzle223 1901).Wins := by no_win_search

/-- 和平使者在场上不能攻击；只破坏和平使者、把突进加在荒野翼侠上攻击的话，魔法筒给与自己 2600；
没有手卡的话，对手场上有和平使者也不能发动效果 -/
theorem puzzle223_rules :
    ((puzzle223 8000).run [.toBattle, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((puzzle223 8000).run [.ignite 0 [1] (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass,
      .pass]).map (fun s => (s.me.lp, s.opp.lp)) = some (5400, 8000) ∧
    (State.setup { monsters := [elementalHEROWildWingman.toMonster] }
      { spellTraps := [messengerOfPeace.toFaceUp] }).run [.ignite 0 [] (some (.spellTrap .opp 0))] = none := by
  decide +kernel

/-! ## 残局 224：元素英雄 新星主和元素英雄 闪光凤凰人

自己场上有元素英雄 新星主（2600 攻。战斗破坏对方怪兽时抽 1 张）和元素英雄 闪光凤凰人（2500 攻。自己墓地的
「元素英雄」卡每有 1 张，攻击力上升 300），墓地是元素英雄 羽翼侠、元素英雄 爆热女郎和融合，卡组是突进。
对手场上有宝贝龙（1200 攻）。

闪光凤凰人是 2500 + 300 × 2 = 3100（融合不是「元素英雄」卡）。新星主攻击宝贝龙（1400），抽到突进，
加在闪光凤凰人上直接攻击（3800）：一共 5200。闪光凤凰人先攻击宝贝龙的话新星主没有怪兽可以破坏，只有 1900 + 2600 = 4500。 -/

def puzzle224 (lp : Nat) : State :=
  State.setup { monsters := [elementalHERONovaMaster.toMonster, elementalHEROShiningPhoenixEnforcer.toMonster],
                grave := [elementalHEROAvian, elementalHEROBurstinatrix, polymerization], deck := [rushRecklessly] }
    { lp, monsters := [babyDragon.toMonster] }

/-- 新星主攻击宝贝龙，发动新星主的诱发效果抽突进，突进加在闪光凤凰人上，闪光凤凰人直接攻击 -/
theorem puzzle224_line :
    (puzzle224 5200).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .activate 0 (some (.monster .mine 1)), .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide

theorem puzzle224_wins : (puzzle224 5200).Wins := by win_search

theorem puzzle224_lp5201 : ¬ (puzzle224 5201).Wins := by no_win_search

/-- 一开始闪光凤凰人 3100；闪光凤凰人先攻击：4500。对手场上是青眼白龙（3000 攻）的话，新星主攻击它被战斗破坏，
送去墓地的新星主也是「元素英雄」卡：闪光凤凰人 3400 -/
theorem puzzle224_rules :
    (puzzle224 8000).me.monsters.map ((puzzle224 8000).atkOf .mine) = [2600, 3100] ∧
    ((puzzle224 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 3500 ∧
    ((State.setup
        { monsters := [elementalHERONovaMaster.toMonster, elementalHEROShiningPhoenixEnforcer.toMonster],
          grave := [elementalHEROAvian, elementalHEROBurstinatrix, polymerization], deck := [rushRecklessly] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.monsters.map (s.atkOf .mine))) = some (7600, [3400]) := by
  decide

/-! # 第六十六部分：各种时机的检索、特殊召唤

只有一个诱发效果的怪兽，时机（反转、召唤成功时、被战斗破坏送去墓地时、从场上送去墓地时、战斗破坏对方怪兽时……）
和效果（从卡组检索、从手卡·卡组特殊召唤、从卡组送去墓地、抽卡、伤害、回复）任意搭配都能导入了（导入脚本的
`TRIG_WHEN` 和 `TRIG_DOES`），模型不用改。音速鸟检索仪式魔法（`.spell (some .ritual)`）；巴风特召唤·反转召唤时
检索幻兽王 加泽尔；混沌终结王战斗破坏对方怪兽送去墓地时从卡组特殊召唤 5 星以上、攻击力 1600 以下的怪兽；
自然壁、月光蝶从场上送去墓地时从卡组特殊召唤；钥匙鼠、雷-鸣、暗黑界的斥候 斯卡被战斗破坏送去墓地时检索。
「……时，可以」的选发效果会错过时点：被解放上级召唤的自然壁不能发动，「……的场合才能发动」的青龙召唤士可以。 -/

/-! ## 残局 225：音速鸟和混沌的仪式

自己手卡是音速鸟（1400 攻。召唤·反转召唤时：从卡组把 1 张仪式魔法加入手卡）、混沌战士（仪式怪兽，8 星，3000 攻）和
幻兽王 加泽尔（4 星，1500 攻），卡组是混沌-黑魔术的仪式和混沌的仪式。对手场上没有卡。

召唤音速鸟，检索混沌的仪式，解放场上的音速鸟和手卡的加泽尔（4 + 4 = 8 星）仪式召唤混沌战士，直接攻击：3000。
只召唤加泽尔的话 1500。 -/

def puzzle225 (lp : Nat) : State :=
  State.setup { hand := [sonicBird, blackLusterSoldier5405694, gazelleTheKingOfMythicalBeasts],
                deck := [blackMagicRitual, blackLusterRitual] } { lp }

/-- 召唤音速鸟，检索卡组的第 1 张（混沌的仪式），发动它：手卡的第 0 张（混沌战士）仪式召唤，解放手卡的第 1 张
（加泽尔）和场上的第 0 只（音速鸟） -/
theorem puzzle225_line :
    (puzzle225 3000).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .activate 2 none, .pass, .pass, .choose (some (.ritual 0 [1] [0] false)), .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle225_wins : (puzzle225 3000).Wins := by win_search

theorem puzzle225_lp3001 : ¬ (puzzle225 3001).Wins := by no_win_search

/-- 检索之后手卡是混沌战士、加泽尔和混沌的仪式；卡组里只有融合（通常魔法）的话音速鸟的效果不能发动；
上一回合盖放的巴风特反转召唤的话，它的效果把幻兽王 加泽尔加入手卡 -/
theorem puzzle225_rules :
    ((puzzle225 8000).run [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
      (·.me.hand.map (·.name)) = some ["混沌战士", "幻兽王 加泽尔", "混沌的仪式"] ∧
    ((State.setup { hand := [sonicBird], deck := [polymerization] } {}).run [.summon 0 [], .trigger 0 none]).isSome =
      false ∧
    ((State.setup { monsters := [berfomet.toMonster .faceDown], deck := [gazelleTheKingOfMythicalBeasts] } {}).run
      [.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (·.me.hand.map (·.name)) = some ["幻兽王 加泽尔"] := by
  decide

end YuGiOh.Puzzles
