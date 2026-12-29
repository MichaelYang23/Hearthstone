import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 301～325

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 301：正统的血统与天使升降术

自己的魔法与陷阱区盖着正统的血统（永续陷阱：以自己墓地 1 只通常怪兽为对象，攻击表示特殊召唤；
那只怪兽离场时这张卡破坏）和天使升降术（一样，2 星以下的怪兽），墓地里有青眼白龙（通常怪兽，攻 3000）和
栗子球（1 星效果怪兽，攻 300）。对手场上什么也没有，基本分 3300。

正统的血统只能选青眼白龙，天使升降术只能选栗子球；两只都直接攻击。发动之后的卡放到魔法与陷阱区的最后，
所以第二张的编号也是 0。 -/

def puzzle301 (lp : Nat) : State :=
  State.setup { spellTraps := [birthright.toSet, gracefulRevival.toSet], grave := [blueEyesWhiteDragon, kuriboh] }
    { lp }

theorem puzzle301_line :
    (puzzle301 3300).isLethal [.activateSet 0 (some (.grave .mine 0)), .pass, .pass,
      .activateSet 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle301_wins : (puzzle301 3300).Wins := by win_search

theorem puzzle301_lp3301 : ¬ (puzzle301 3301).Wins := by no_win_search

/-- 正统的血统不能选栗子球，天使升降术不能选青眼白龙；正统的血统的怪兽回到手卡的话正统的血统也送去墓地
（`Bond.strict`），活死人的呼声留在场上 -/
theorem puzzle301_rules :
    ((puzzle301 8000).run [.activateSet 0 (some (.grave .mine 1))]).isSome = false ∧
    ((puzzle301 8000).run [.activateSet 1 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { spellTraps := [compulsoryEvacuationDevice.toSet] }
        { monsters := [{ blueEyesWhiteDragon.toMonster with id := 7 }],
          spellTraps := [{ faceUp birthright with attached := some 7 }] }).run
      [.activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.hand.map (·.name), s.opp.spellTraps.length, s.opp.grave.map (·.name))) =
      some (["青眼白龙"], 0, ["正统的血统"]) ∧
    ((State.setup { spellTraps := [compulsoryEvacuationDevice.toSet] }
        { monsters := [{ blueEyesWhiteDragon.toMonster with id := 7 }],
          spellTraps := [{ faceUp callOfTheHaunted with attached := some 7 }] }).run
      [.activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.hand.map (·.name), s.opp.spellTraps.length)) = some (["青眼白龙"], 1) := by
  decide

/-! ## 残局 302：奇迹之光临与化石岩之解放

自己的魔法与陷阱区盖着奇迹之光临（永续陷阱：以除外的 1 只自己的天使族怪兽为对象，特殊召唤；这张卡离场时
那只怪兽破坏）和化石岩之解放（一样，岩石族），除外状态有青眼白龙、破坏的石人（岩石族，攻 1500）和
女武神（天使族，攻 1800）。对手场上什么也没有，基本分 3300。

两张陷阱分别把女武神和破坏的石人特殊召唤，直接攻击：3300。青眼白龙哪张都选不了。一起连锁发动的话，
先结算的化石岩之解放把除外状态里排在前面的破坏的石人拿走，奇迹之光临的对象女武神的编号跟着变
（`State.banOut`），照样特殊召唤女武神。 -/

def puzzle302 (lp : Nat) : State :=
  State.setup { spellTraps := [miraculousDescent.toSet, releaseFromStone.toSet],
                banished := [blueEyesWhiteDragon, destroyerGolem, darkWitch] } { lp }

theorem puzzle302_line :
    (puzzle302 3300).isLethal [.activateSet 0 (some (.banished .mine 2)), .pass, .pass,
      .activateSet 0 (some (.banished .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle302_wins : (puzzle302 3300).Wins := by win_search

theorem puzzle302_lp3301 : ¬ (puzzle302 3301).Wins := by no_win_search

/-- 奇迹之光临只能选天使族，化石岩之解放只能选岩石族；墓地的天使族、对手除外的天使族都不能选；两张连锁发动的话
两只怪兽都特殊召唤；奇迹之光临被破坏的话那只怪兽破坏送去墓地 -/
theorem puzzle302_rules :
    ((puzzle302 8000).run [.activateSet 0 (some (.banished .mine 0))]).isSome = false ∧
    ((puzzle302 8000).run [.activateSet 0 (some (.banished .mine 1))]).isSome = false ∧
    ((puzzle302 8000).run [.activateSet 1 (some (.banished .mine 2))]).isSome = false ∧
    ((State.setup { spellTraps := [miraculousDescent.toSet], grave := [darkWitch] } {}).run
      [.activateSet 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { spellTraps := [miraculousDescent.toSet] } { banished := [darkWitch] }).run
      [.activateSet 0 (some (.banished .opp 0))]).isSome = false ∧
    ((puzzle302 8000).run [.activateSet 0 (some (.banished .mine 2)), .pass,
      .activateSet 0 (some (.banished .mine 1)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.banished.map (·.name))) =
      some (["破坏的石人", "女武神"], ["青眼白龙"]) ∧
    ((State.setup { hand := [mysticalSpaceTyphoon] }
        { monsters := [{ darkWitch.toMonster with id := 7 }],
          spellTraps := [{ faceUp miraculousDescent with attached := some 7 }] }).run
      [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map (·.name))) = some (0, ["奇迹之光临", "女武神"]) := by
  decide +kernel

/-! ## 残局 303：异次元复活与暗次元之解放

自己手卡是异次元复活（装备魔法：丢弃 1 张手卡，以除外的 1 只自己怪兽为对象，攻击表示特殊召唤，装备这张卡；
这张卡离场时那只怪兽破坏）和栗子球，魔法与陷阱区盖着暗次元之解放（永续陷阱：以除外的 1 只自己的暗属性怪兽
为对象，特殊召唤；这张卡离场时那只怪兽破坏并除外），除外状态有青眼白龙（光属性，攻 3000）和黑魔术师
（暗属性，攻 2500）。对手场上什么也没有，基本分 5500。

丢弃栗子球发动异次元复活特殊召唤青眼白龙，暗次元之解放特殊召唤黑魔术师，直接攻击：5500。 -/

def puzzle303 (lp : Nat) : State :=
  State.setup { hand := [dDRDifferentDimensionReincarnation, kuriboh],
                spellTraps := [escapeFromTheDarkDimension.toSet],
                banished := [blueEyesWhiteDragon, darkMagician] } { lp }

theorem puzzle303_line :
    (puzzle303 5500).isLethal [.activate 0 (some (.banished .mine 0)) [0], .pass, .pass,
      .activateSet 0 (some (.banished .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle303_wins : (puzzle303 5500).Wins := by win_search

theorem puzzle303_lp5501 : ¬ (puzzle303 5501).Wins := by no_win_search

/-- 异次元复活攻击表示特殊召唤，装备在那只怪兽上；没有别的手卡丢弃的话不能发动；暗次元之解放不能选光属性的
青眼白龙；暗次元之解放被破坏的话黑魔术师破坏并除外；异次元复活被除外（不是被破坏）的话青眼白龙也破坏 -/
theorem puzzle303_rules :
    ((puzzle303 8000).run [.activate 0 (some (.banished .mine 0)) [0], .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.pos)), s.me.grave.map (·.name),
        s.me.spellTraps.map (·.attached))) = some ([("青眼白龙", .attack)], ["栗子球"], [none, some 1]) ∧
    ((State.setup { hand := [dDRDifferentDimensionReincarnation], banished := [blueEyesWhiteDragon] } {}).run
      [.activate 0 (some (.banished .mine 0)) [0]]).isSome = false ∧
    ((puzzle303 8000).run [.activateSet 0 (some (.banished .mine 0))]).isSome = false ∧
    ((State.setup { hand := [mysticalSpaceTyphoon] }
        { monsters := [{ darkMagician.toMonster with id := 7 }],
          spellTraps := [{ faceUp escapeFromTheDarkDimension with attached := some 7 }] }).run
      [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.banished.map (·.name), s.opp.grave.map (·.name))) =
      some (0, ["黑魔术师"], ["暗次元之解放"]) ∧
    ((State.setup { hand := [cosmicCyclone] }
        { monsters := [{ blueEyesWhiteDragon.toMonster with id := 7 }],
          spellTraps := [{ faceUp dDRDifferentDimensionReincarnation with attached := some 7 }] }).run
      [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.banished.map (·.name), s.opp.grave.map (·.name))) =
      some (0, ["异次元复活"], ["青眼白龙"]) := by
  decide +kernel

/-! ## 残局 304：救援光与牙龙转生

自己手卡是救援光（通常魔法：支付 800 基本分，以除外的 1 只自己的光属性怪兽为对象，加入手卡），魔法与陷阱区
盖着牙龙转生（通常陷阱：以除外的 1 只自己的龙族怪兽为对象，加入手卡），除外状态有元素英雄 电光侠（光属性
战士族，攻 1600）、猎龙（暗属性龙族，攻 1700）和紫翠玉龙（光属性龙族，攻 2000）。对手场上什么也没有，
基本分 2000。

两张卡都能把紫翠玉龙加入手卡，通常召唤，直接攻击：2000。救援光选不了暗属性的猎龙，牙龙转生选不了战士族的
电光侠。 -/

def puzzle304 (lp : Nat) : State :=
  State.setup { hand := [lightOfRedemption], spellTraps := [dragoncarnation.toSet],
                banished := [elementalHEROSparkman, hunterDragon, alexandriteDragon] } { lp }

theorem puzzle304_line :
    (puzzle304 2000).isLethal [.activate 0 (some (.banished .mine 2)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle304_wins : (puzzle304 2000).Wins := by win_search

theorem puzzle304_lp2001 : ¬ (puzzle304 2001).Wins := by no_win_search

/-- 救援光只能选光属性，牙龙转生只能选龙族；救援光支付 800 基本分，选的怪兽加入手卡；墓地的怪兽、对手除外的
怪兽都不能选；两张卡连锁选同一只的话，后发动先结算的牙龙转生把它加入手卡，救援光什么也不做 -/
theorem puzzle304_rules :
    ((puzzle304 8000).run [.activate 0 (some (.banished .mine 1))]).isSome = false ∧
    ((puzzle304 8000).run [.activateSet 0 (some (.banished .mine 0))]).isSome = false ∧
    ((puzzle304 8000).run [.activate 0 (some (.banished .mine 0)), .pass, .pass]).map
      (fun s => (s.me.lp, s.me.hand.map (·.name), s.me.banished.map (·.name), s.me.grave.map (·.name))) =
      some (7200, ["元素英雄 电光侠"], ["猎龙", "紫翠玉龙"], ["救援光"]) ∧
    ((puzzle304 8000).run [.activateSet 0 (some (.banished .mine 1)), .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.banished.map (·.name))) =
      some (["救援光", "猎龙"], ["元素英雄 电光侠", "紫翠玉龙"]) ∧
    ((State.setup { hand := [lightOfRedemption], grave := [alexandriteDragon] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { hand := [lightOfRedemption] } { banished := [alexandriteDragon] }).run
      [.activate 0 (some (.banished .opp 0))]).isSome = false ∧
    ((puzzle304 8000).run [.activate 0 (some (.banished .mine 2)), .pass,
      .activateSet 0 (some (.banished .mine 2)), .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.banished.map (·.name))) =
      some (["紫翠玉龙"], ["元素英雄 电光侠", "猎龙"]) := by
  decide +kernel

/-! ## 残局 305：混沌之种

自己场上有魔法剑士 尼奥（光属性，攻 1700）和恶魔龙（暗属性，攻 1500），手卡是混沌之种（通常魔法：自己场上
有光属性和暗属性怪兽的场合，以除外的 1 只自己的光属性或暗属性的战士族怪兽为对象，加入手卡；1 回合只能发动
1 张），除外状态有圣骑士 阿托利斯（光属性战士族，攻 1800）、猎龙（暗属性龙族，攻 1700）和魔键铳士-克莱维斯
（暗属性战士族，攻 1900）。对手场上什么也没有，基本分 5100。

混沌之种把克莱维斯加入手卡，通常召唤，三只直接攻击：5100。选阿托利斯只有 5000，猎龙不是战士族，选不了。 -/

def puzzle305 (lp : Nat) : State :=
  State.setup { monsters := [neoTheMagicSwordsman.toMonster, koumoriDragon.toMonster], hand := [chaosSeed],
                banished := [nobleKnightArtorigus, hunterDragon, clavkiysTheMagikeySkyblaster] } { lp }

theorem puzzle305_line :
    (puzzle305 5100).isLethal [.activate 0 (some (.banished .mine 2)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle305_wins : (puzzle305 5100).Wins := by win_search

theorem puzzle305_lp5101 : ¬ (puzzle305 5101).Wins := by no_win_search

/-- 混沌之种不能选龙族的猎龙；自己场上没有暗属性怪兽、暗属性怪兽里侧表示、暗属性怪兽在对手场上的话都不能
发动；1 回合只能发动 1 张；选阿托利斯的话阿托利斯加入手卡 -/
theorem puzzle305_rules :
    ((puzzle305 8000).run [.activate 0 (some (.banished .mine 1))]).isSome = false ∧
    ((State.setup { monsters := [neoTheMagicSwordsman.toMonster], hand := [chaosSeed],
                    banished := [clavkiysTheMagikeySkyblaster] } {}).run
      [.activate 0 (some (.banished .mine 0))]).isSome = false ∧
    ((State.setup { monsters := [neoTheMagicSwordsman.toMonster, koumoriDragon.toMonster .faceDown],
                    hand := [chaosSeed], banished := [clavkiysTheMagikeySkyblaster] } {}).run
      [.activate 0 (some (.banished .mine 0))]).isSome = false ∧
    ((State.setup { monsters := [neoTheMagicSwordsman.toMonster], hand := [chaosSeed],
                    banished := [clavkiysTheMagikeySkyblaster] } { monsters := [koumoriDragon.toMonster] }).run
      [.activate 0 (some (.banished .mine 0))]).isSome = false ∧
    ((State.setup { monsters := [neoTheMagicSwordsman.toMonster, koumoriDragon.toMonster],
                    hand := [chaosSeed, chaosSeed],
                    banished := [nobleKnightArtorigus, clavkiysTheMagikeySkyblaster] } {}).run
      [.activate 0 (some (.banished .mine 0)), .pass, .pass, .activate 0 (some (.banished .mine 0))]).isSome = false ∧
    ((puzzle305 8000).run [.activate 0 (some (.banished .mine 0)), .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.banished.map (·.name))) =
      some (["圣骑士 阿托利斯"], ["猎龙", "魔键铳士-克莱维斯"]) := by
  decide +kernel

/-! ## 残局 306：紧急物体显形与超越天翔

自己的魔法与陷阱区盖着紧急物体显形（通常陷阱：以自己墓地或除外状态的 1 只 5 星以下的念动力族怪兽为对象，
特殊召唤）和超越天翔（通常陷阱：以双方墓地或除外状态的 1 只恐龙族怪兽为对象，在自己场上特殊召唤；1 回合
只能发动 1 张）。自己墓地有被星杯所选中者（念动力族 3 星，攻 1600）和巨噬者X（恐龙族，攻 2000），除外状态
有PSY骨架驱动者（念动力族 6 星，攻 2500）和机界骑士 亚伯拉姆（念动力族 4 星，攻 2000）；对手墓地有冰霜腕龙
（恐龙族，攻 2600）和机界骑士 亚伯拉姆，除外状态有绝对的王者-大盗掠龙（恐龙族，攻 2000），基本分 4600。

紧急物体显形特殊召唤除外的亚伯拉姆，超越天翔特殊召唤对手墓地的冰霜腕龙，直接攻击：4600。PSY骨架驱动者是
6 星，紧急物体显形选不了；对手墓地的亚伯拉姆也选不了（只能选自己的）。 -/

def puzzle306 (lp : Nat) : State :=
  State.setup { spellTraps := [emergencyApport.toSet, supersoaring.toSet],
                grave := [chosenByTheWorldChalice, megalosmasherX],
                banished := [pSYFrameDriver, mekkKnightAvram] }
    { grave := [frostosaurus, mekkKnightAvram], banished := [absoluteKingMegaplunder], lp }

theorem puzzle306_line :
    (puzzle306 4600).isLethal [.activateSet 0 (some (.banished .mine 1)), .pass, .pass,
      .activateSet 0 (some (.grave .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle306_wins : (puzzle306 4600).Wins := by win_search

theorem puzzle306_lp4601 : ¬ (puzzle306 4601).Wins := by no_win_search

/-- 紧急物体显形不能选 6 星的PSY骨架驱动者、对手墓地的亚伯拉姆和恐龙族的巨噬者X，超越天翔不能选念动力族；
紧急物体显形从墓地特殊召唤也是攻击表示，卡送去墓地；超越天翔把对手除外的恐龙族特殊召唤到自己场上；两张卡
分别从墓地和除外状态特殊召唤 -/
theorem puzzle306_rules :
    ((puzzle306 8000).run [.activateSet 0 (some (.banished .mine 0))]).isSome = false ∧
    ((puzzle306 8000).run [.activateSet 0 (some (.grave .opp 1))]).isSome = false ∧
    ((puzzle306 8000).run [.activateSet 0 (some (.grave .mine 1))]).isSome = false ∧
    ((puzzle306 8000).run [.activateSet 1 (some (.banished .mine 1))]).isSome = false ∧
    ((puzzle306 8000).run [.activateSet 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.pos)), s.me.grave.map (·.name))) =
      some ([("被星杯所选中者", .attack)], ["巨噬者X", "紧急物体显形"]) ∧
    ((puzzle306 8000).run [.activateSet 1 (some (.banished .opp 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.foreign)), s.opp.banished.length)) =
      some ([("绝对的王者-大盗掠龙", true)], 0) ∧
    ((puzzle306 8000).run [.activateSet 1 (some (.grave .mine 1)), .pass, .pass,
      .activateSet 0 (some (.banished .mine 1)), .pass, .pass]).isSome = true := by
  decide +kernel

/-! ## 残局 307：盾碎与电子化体操员

自己场上有电子化体操员（攻 800。1 回合 1 次，丢弃 1 张手卡，以对手场上 1 只攻击表示怪兽为对象，破坏它），
手卡是盾碎（通常魔法：以场上 1 只守备表示怪兽为对象，破坏它）和宝贝龙。对手场上有守备表示的迷宫壁（守 3000）
和攻击表示的青眼白龙（攻 3000），基本分 800。

盾碎破坏迷宫壁，电子化体操员丢弃宝贝龙破坏青眼白龙，直接攻击：800。盾碎选不了攻击表示的青眼白龙，电子化体操员
选不了守备表示的迷宫壁；丢弃盾碎破坏青眼白龙的话迷宫壁还在。 -/

def puzzle307 (lp : Nat) : State :=
  State.setup { monsters := [cyberGymnast.toMonster], hand := [shieldCrush, babyDragon] }
    { lp, monsters := [labyrinthWall.toMonster .defense, blueEyesWhiteDragon.toMonster] }

/-- 盾碎以迷宫壁为对象，电子化体操员丢弃宝贝龙（这时是第 0 张手卡）以青眼白龙（这时是对手的第 0 只怪兽）为对象 -/
theorem puzzle307_line :
    (puzzle307 800).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle307_wins : (puzzle307 800).Wins := by win_search

theorem puzzle307_lp801 : ¬ (puzzle307 801).Wins := by no_win_search

/-- 盾碎不能以攻击表示的怪兽为对象，里侧守备表示的、自己的守备表示怪兽可以；电子化体操员不能以守备表示的怪兽、
自己的怪兽为对象，1 回合只能用 1 次，没有手卡不能发动；结算之前重力解除把对象变成了攻击表示（守备表示）的话
不破坏，月之书把它变成里侧守备表示的话还是破坏 -/
theorem puzzle307_rules :
    ((puzzle307 8000).run [.activate 0 (some (.monster .opp 1))]).isSome = false ∧
    ((puzzle307 8000).run [.ignite 0 [1] (some (.monster .opp 0))]).isSome = false ∧
    ((puzzle307 8000).run [.ignite 0 [1] (some (.monster .mine 0))]).isSome = false ∧
    ((puzzle307 8000).run [.ignite 0 [1] (some (.monster .opp 1)), .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.name), s.me.grave.map (·.name), s.me.hand.map (·.name))) =
      some (["迷宫壁"], ["宝贝龙"], ["盾碎"]) ∧
    ((puzzle307 8000).run [.ignite 0 [1] (some (.monster .opp 1)), .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [cyberGymnast.toMonster] } { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.ignite 0 [] (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { hand := [shieldCrush] } { monsters := [labyrinthWall.toMonster .faceDown] }).run
      [.activate 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map (·.name))) = some (0, ["迷宫壁"]) ∧
    ((State.setup { hand := [shieldCrush], monsters := [labyrinthWall.toMonster .defense] } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass]).map (fun s => s.me.grave.map (·.name)) =
      some ["迷宫壁", "盾碎"] ∧
    ((State.setup { hand := [shieldCrush] }
        { monsters := [labyrinthWall.toMonster .defense], spellTraps := [zeroGravity.toSet] }).run
      [.activate 0 (some (.monster .opp 0)), .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.monsters.map (fun m => (m.name, m.pos)), s.me.grave.map (·.name))) =
      some ([("迷宫壁", .attack)], ["盾碎"]) ∧
    ((State.setup { monsters := [cyberGymnast.toMonster], hand := [babyDragon] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [zeroGravity.toSet] }).run
      [.ignite 0 [0] (some (.monster .opp 0)), .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.monsters.map (fun m => (m.name, m.pos)), s.me.grave.map (·.name))) =
      some ([("青眼白龙", .defense)], ["宝贝龙"]) ∧
    ((State.setup { hand := [shieldCrush] }
        { monsters := [labyrinthWall.toMonster .defense], spellTraps := [bookOfMoon.toSet] }).run
      [.activate 0 (some (.monster .opp 0)), .activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map (·.name))) = some (0, ["月之书", "迷宫壁"]) := by
  decide +kernel

/-! ## 残局 308：融合体驱除装置与银河风暴

自己场上有黑魔术师（攻 2500），魔法与陷阱区盖着融合体驱除装置（通常陷阱：破坏场上 1 只表侧表示的融合怪兽），
手卡是银河风暴（速攻魔法：以场上 1 只没有超量素材的超量怪兽为对象，破坏它）。对手场上有青眼究极龙（融合怪兽，
攻 4500）和觉醒的勇士 魔蜥义豪（超量怪兽，攻 2950，没有超量素材），基本分 2500。

融合体驱除装置破坏青眼究极龙，银河风暴破坏魔蜥义豪，直接攻击：2500。两张卡都只能破坏自己那一种怪兽。 -/

def puzzle308 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [galaxyStorm], spellTraps := [antiFusionDevice.toSet] }
    { lp, monsters := [blueEyesUltimateDragon.toMonster, gagagigoTheRisen.toMonster] }

/-- 融合体驱除装置以青眼究极龙为对象，银河风暴以魔蜥义豪（这时是对手的第 0 只怪兽）为对象 -/
theorem puzzle308_line :
    (puzzle308 2500).isLethal [.activateSet 0 (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle308_wins : (puzzle308 2500).Wins := by win_search

theorem puzzle308_lp2501 : ¬ (puzzle308 2501).Wins := by no_win_search

/-- 融合体驱除装置不能选超量怪兽、里侧表示的融合怪兽，银河风暴不能选融合怪兽、有超量素材的超量怪兽；自己的
融合怪兽也可以破坏；结算之前月之书把对象变成里侧表示的话不破坏 -/
theorem puzzle308_rules :
    ((puzzle308 8000).run [.activateSet 0 (some (.monster .opp 1))]).isSome = false ∧
    ((puzzle308 8000).run [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { spellTraps := [antiFusionDevice.toSet] }
        { monsters := [blueEyesUltimateDragon.toMonster .faceDown] }).run
      [.activateSet 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { hand := [galaxyStorm] }
        { monsters := [{ gagagigoTheRisen.toMonster with xyzMats := [(gagagigo, false)] }] }).run
      [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { spellTraps := [antiFusionDevice.toSet], monsters := [blueEyesUltimateDragon.toMonster] } {}).run
      [.activateSet 0 (some (.monster .mine 0)), .pass, .pass]).map (fun s => s.me.grave.map (·.name)) =
      some ["青眼究极龙", "融合体驱除装置"] ∧
    ((State.setup { spellTraps := [antiFusionDevice.toSet] }
        { monsters := [blueEyesUltimateDragon.toMonster], spellTraps := [bookOfMoon.toSet] }).run
      [.activateSet 0 (some (.monster .opp 0)), .activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.map (fun m => (m.name, m.pos)), s.me.grave.map (·.name))) =
      some ([("青眼究极龙", .faceDown)], ["融合体驱除装置"]) ∧
    ((State.setup { hand := [galaxyStorm] }
        { monsters := [gagagigoTheRisen.toMonster], spellTraps := [bookOfMoon.toSet] }).run
      [.activate 0 (some (.monster .opp 0)), .activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.map (fun m => (m.name, m.pos)), s.me.grave.map (·.name))) =
      some ([("觉醒的勇士 魔蜥义豪", .faceDown)], ["银河风暴"]) := by
  decide +kernel

/-! ## 残局 309：白衣忍者与仪式降临封印之书

自己场上有上一回合盖放的白衣忍者（攻 1500。反转：以场上 1 只守备表示怪兽为对象，破坏它）和黑魔术师
（攻 2500），魔法与陷阱区盖着仪式降临封印之书（通常陷阱：破坏场上 1 只表侧表示的仪式怪兽）。对手场上有攻击
表示的混沌战士（仪式怪兽，攻 3000）和守备表示的青眼白龙（通常怪兽，守 2500），基本分 4000。

反转召唤白衣忍者，它的效果破坏守备表示的青眼白龙，仪式降临封印之书破坏混沌战士，两只怪兽直接攻击：4000。白衣
忍者的效果选不了攻击表示的混沌战士，仪式降临封印之书选不了通常怪兽的青眼白龙；反转召唤的白衣忍者是攻击表示，
也选不了自己。守备表示的不用通常怪兽的混沌战士：它没有密码，差分测试按卡名把它摆成仪式怪兽的混沌战士。 -/

def puzzle309 (lp : Nat) : State :=
  State.setup { monsters := [whiteNinja.toMonster .faceDown, darkMagician.toMonster],
                spellTraps := [ritualSealing.toSet] }
    { lp, monsters := [blackLusterSoldier5405694.toMonster, blueEyesWhiteDragon.toMonster .defense] }

theorem puzzle309_line :
    (puzzle309 4000).isLethal [.changePosition 0, .trigger 0 (some (.monster .opp 1)), .pass, .pass,
      .activateSet 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle309_wins : (puzzle309 4000).Wins := by win_search

theorem puzzle309_lp4001 : ¬ (puzzle309 4001).Wins := by no_win_search

/-- 白衣忍者的效果不能以攻击表示的怪兽为对象，是必发效果（有守备表示的怪兽的话一定要发动）；场上没有守备表示
的怪兽的话不发动（ygopro 的脚本这时也发动，只是没有对象，什么也不做）；仪式降临封印之书不能选通常怪兽、
融合怪兽 -/
theorem puzzle309_rules :
    ((puzzle309 8000).run [.changePosition 0, .trigger 0 (some (.monster .opp 0))]).isSome = false ∧
    ((puzzle309 8000).run [.changePosition 0, .trigger 0 (some (.monster .mine 0))]).isSome = false ∧
    ((puzzle309 8000).run [.changePosition 0, .pass]).isSome = false ∧
    ((State.setup { monsters := [whiteNinja.toMonster .faceDown] } { monsters := [babyDragon.toMonster] }).run
      [.changePosition 0, .pass]).map (fun s => (s.opp.monsters.length, s.pending.length)) = some (1, 0) ∧
    ((puzzle309 8000).run [.activateSet 0 (some (.monster .opp 1))]).isSome = false ∧
    ((State.setup { spellTraps := [ritualSealing.toSet] } { monsters := [blueEyesUltimateDragon.toMonster] }).run
      [.activateSet 0 (some (.monster .opp 0))]).isSome = false := by
  decide +kernel

/-! ## 残局 310：魂之解放与掘墓的食尸鬼

自己场上有黄金人工生命体（攻 1500，除外的自己的卡每有 1 张上升 300），手卡是魂之解放（通常魔法：以双方的墓地的卡
合计最多 5 张为对象，除外）和掘墓的食尸鬼（通常魔法：以对方墓地最多 2 只怪兽为对象，除外），墓地里有月之书。对手
场上有影之食尸鬼（攻 1600，自己墓地的怪兽每有 1 只上升 100），墓地里有黑魔术师和青眼白龙，基本分 500。

先用掘墓的食尸鬼除外对手的两只怪兽（影之食尸鬼 1600），它自己去了墓地，再用魂之解放把它和月之书一起除外（黄金人工
生命体 2100）：500。先用魂之解放把三张都除外的话，掘墓的食尸鬼没有对象了，黄金人工生命体只有 1800：200。 -/

def puzzle310 (lp : Nat) : State :=
  State.setup { monsters := [goldenHomunculus.toMonster], hand := [soulRelease, gravediggerGhoul],
                grave := [bookOfMoon] }
    { lp, monsters := [shadowGhoul.toMonster], grave := [darkMagician, blueEyesWhiteDragon] }

/-- 掘墓的食尸鬼以对方墓地的两只怪兽为对象，魂之解放以自己墓地的月之书和掘墓的食尸鬼为对象 -/
theorem puzzle310_line :
    (puzzle310 500).isLethal [.activate 1 (some (.graves [] [0, 1])), .pass, .pass,
      .activate 0 (some (.graves [0, 1] [])), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle310_wins : (puzzle310 500).Wins := by win_search

theorem puzzle310_lp501 : ¬ (puzzle310 501).Wins := by no_win_search

/-- 魂之解放可以同时选双方墓地的卡（魔法、陷阱也可以），最多 5 张，至少 1 张；对象按编号从小到大写（反过来
是同样的选法，只留一种）；掘墓的食尸鬼不能选自己墓地的怪兽、对方墓地的魔法，最多 2 只，对方墓地没有怪兽的话不能
发动；对手连锁活死人的呼声把其中一只特殊召唤的话，只除外剩下的 -/
theorem puzzle310_rules :
    ((puzzle310 8000).run [.activate 0 (some (.graves [0] [0, 1])), .pass, .pass]).map
      (fun s => (s.me.banished.map (·.name), s.opp.banished.map (·.name), s.me.grave.map (·.name),
        s.opp.grave.length)) =
      some (["月之书"], ["黑魔术师", "青眼白龙"], ["魂之解放"], 0) ∧
    ((puzzle310 8000).run [.activate 0 (some (.graves [0] [1])), .pass, .pass]).map
      (fun s => (s.me.banished.map (·.name), s.opp.banished.map (·.name), s.opp.grave.map (·.name))) =
      some (["月之书"], ["青眼白龙"], ["黑魔术师"]) ∧
    ((puzzle310 8000).run [.activate 0 (some (.graves [] []))]).isSome = false ∧
    ((puzzle310 8000).run [.activate 1 (some (.graves [] [1, 0]))]).isSome = false ∧
    ((puzzle310 8000).run [.activate 1 (some (.graves [0] [0]))]).isSome = false ∧
    ((State.setup { hand := [soulRelease], grave := [babyDragon, darkMagician, bookOfMoon] }
        { grave := [zeroGravity, petitAngel, cyberDragon] }).run
      [.activate 0 (some (.graves [0, 1, 2] [0, 1, 2]))]).isSome = false ∧
    ((State.setup { hand := [soulRelease], grave := [babyDragon, darkMagician, bookOfMoon] }
        { grave := [zeroGravity, petitAngel, cyberDragon] }).run
      [.activate 0 (some (.graves [0, 2] [0, 1, 2])), .pass, .pass]).map
      (fun s => (s.me.grave.map (·.name), s.me.banished.map (·.name), s.opp.banished.map (·.name))) =
      some (["黑魔术师", "魂之解放"], ["宝贝龙", "月之书"], ["重力解除", "小天使", "电子龙"]) ∧
    ((State.setup { hand := [gravediggerGhoul] } { grave := [babyDragon, petitAngel, cyberDragon] }).run
      [.activate 0 (some (.graves [] [0, 1, 2]))]).isSome = false ∧
    ((State.setup { hand := [gravediggerGhoul], grave := [babyDragon] } { grave := [bookOfMoon] }).run
      [.activate 0 (some (.graves [] [0]))]).isSome = false ∧
    ((State.setup { hand := [gravediggerGhoul], grave := [babyDragon] } { grave := [bookOfMoon] }).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [gravediggerGhoul] }
        { grave := [babyDragon, petitAngel, cyberDragon], spellTraps := [callOfTheHaunted.toSet] }).run
      [.activate 0 (some (.graves [] [0, 2])), .activateSet 0 (some (.grave .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.name), s.opp.banished.map (·.name), s.opp.grave.map (·.name))) =
      some (["宝贝龙"], ["电子龙"], ["小天使"]) := by
  decide +kernel

/-! ## 残局 311：夜尽巫师与失落

自己场上有正义盟军 灯眼怪（攻 2400，对方墓地的光属性怪兽每有 1 只上升 200），盖着活死人的呼声，墓地里有夜尽巫师
（攻 1300。特殊召唤成功时，可以以对方墓地最多 2 张卡为对象，除外）。对手场上有影之食尸鬼（攻 1600，自己墓地的怪兽
每有 1 只上升 100），墓地里有青眼白龙（光属性）、黑魔术师和宝贝龙，基本分 2200。

活死人的呼声特殊召唤夜尽巫师，除外黑魔术师和宝贝龙，留下青眼白龙：灯眼怪 2600，影之食尸鬼 1700，战斗伤害 900，
夜尽巫师再直接攻击 1300。除外青眼白龙的话灯眼怪少 200，影之食尸鬼只少 100。 -/

def puzzle311 (lp : Nat) : State :=
  State.setup { monsters := [allyOfJusticeLightGazer.toMonster], spellTraps := [callOfTheHaunted.toSet],
                grave := [nightsEndSorcerer] }
    { lp, monsters := [shadowGhoul.toMonster], grave := [blueEyesWhiteDragon, darkMagician, babyDragon] }

theorem puzzle311_line :
    (puzzle311 2200).isLethal [.activateSet 0 (some (.grave .mine 0)), .pass, .pass,
      .trigger 0 (some (.graves [] [1, 2])), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle311_wins : (puzzle311 2200).Wins := by win_search

theorem puzzle311_lp2201 : ¬ (puzzle311 2201).Wins := by no_win_search

/-- 夜尽巫师的效果可以不发动，最多 2 张，不能选自己墓地的卡，对方墓地没有卡的话不能发动，从手卡通常召唤的话不诱发；
活死人的呼声连锁别的卡发动的话错过时点；失落（通常陷阱：以对方墓地 1 张卡为对象，除外）只能选 1 张，不能选自己
墓地的卡 -/
theorem puzzle311_rules :
    ((puzzle311 8000).run [.activateSet 0 (some (.grave .mine 0)), .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.opp.grave.length, s.me.monsters.map (·.name))) =
      some (0, 3, ["正义盟军 灯眼怪", "夜尽巫师"]) ∧
    ((puzzle311 8000).run [.activateSet 0 (some (.grave .mine 0)), .pass, .pass,
      .trigger 0 (some (.graves [] [0, 1, 2]))]).isSome = false ∧
    ((puzzle311 8000).run [.activateSet 0 (some (.grave .mine 0)), .pass, .pass,
      .trigger 0 (some (.graves [] [0])), .pass, .pass]).map
      (fun s => (s.opp.banished.map (·.name), s.opp.grave.map (·.name))) =
      some (["青眼白龙"], ["黑魔术师", "宝贝龙"]) ∧
    ((State.setup { spellTraps := [callOfTheHaunted.toSet], grave := [nightsEndSorcerer, babyDragon] } {}).run
      [.activateSet 0 (some (.grave .mine 0)), .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.me.monsters.map (·.name))) = some (0, ["夜尽巫师"]) ∧
    ((State.setup { spellTraps := [callOfTheHaunted.toSet], grave := [nightsEndSorcerer, babyDragon] }
        { grave := [darkMagician] }).run
      [.activateSet 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 (some (.graves [0] [0]))]).isSome = false ∧
    ((State.setup { hand := [nightsEndSorcerer] } { grave := [darkMagician] }).run
      [.summon 0 [], .trigger 0 (some (.graves [] [0]))]).isSome = false ∧
    ((State.setup { hand := [soulRelease], spellTraps := [callOfTheHaunted.toSet], grave := [nightsEndSorcerer] }
        { grave := [darkMagician, babyDragon] }).run
      [.activate 0 (some (.graves [] [0])), .pass, .activateSet 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.pending.length, s.me.monsters.map (·.name), s.opp.banished.map (·.name))) =
      some (0, ["夜尽巫师"], ["黑魔术师"]) ∧
    ((State.setup { spellTraps := [disappear.toSet], grave := [babyDragon] }
        { grave := [darkMagician, bookOfMoon] }).run
      [.activateSet 0 (some (.grave .opp 1)), .pass, .pass]).map
      (fun s => (s.opp.grave.map (·.name), s.opp.banished.map (·.name), s.me.grave.map (·.name))) =
      some (["黑魔术师"], ["月之书"], ["宝贝龙", "失落"]) ∧
    ((State.setup { spellTraps := [disappear.toSet], grave := [babyDragon] }
        { grave := [darkMagician, bookOfMoon] }).run
      [.activateSet 0 (some (.grave .mine 0))]).isSome = false := by
  decide +kernel

/-! ## 残局 312：正义盟军 周期解读虫

自己场上有黑魔术师（攻 2500），手卡是正义盟军 周期解读虫（自己·对方回合，把这张卡从手卡丢弃，以对方墓地最多 2 只
光属性怪兽为对象，除外）。对手场上有影之食尸鬼（攻 1600，自己墓地的怪兽每有 1 只上升 100），盖着活死人的呼声，
墓地里有青眼白龙和电子龙（都是光属性），基本分 900。

丢弃周期解读虫除外青眼白龙和电子龙，影之食尸鬼变回 1600：900。对手连锁活死人的呼声把青眼白龙特殊召唤的话，还在
墓地里的电子龙照样除外，影之食尸鬼还是 1600，黑魔术师不管青眼白龙，攻击影之食尸鬼。 -/

def puzzle312 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [allyOfJusticeCycleReader] }
    { lp, monsters := [shadowGhoul.toMonster], spellTraps := [callOfTheHaunted.toSet],
          grave := [blueEyesWhiteDragon, cyberDragon] }

/-- 对手连锁活死人的呼声特殊召唤青眼白龙，周期解读虫除外电子龙，黑魔术师攻击影之食尸鬼 -/
theorem puzzle312_line :
    (puzzle312 900).isLethal [.activate 0 (some (.graves [] [0, 1])), .activateSet 0 (some (.grave .opp 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle312_wins : (puzzle312 900).Wins := by win_search

theorem puzzle312_lp901 : ¬ (puzzle312 901).Wins := by no_win_search

/-- 周期解读虫不能选光属性以外的怪兽、魔法，对方墓地没有光属性怪兽的话不能发动；对手也可以丢弃它：连锁死者苏生
除外它的对象的话，死者苏生什么都不做；魔弹-舞动之针在自己场上没有「魔弹」怪兽的话不能发动 -/
theorem puzzle312_rules :
    ((State.setup { hand := [allyOfJusticeCycleReader] } { grave := [darkMagician, petitAngel, bookOfMoon] }).run
      [.activate 0 (some (.graves [] [0, 1]))]).isSome = false ∧
    ((State.setup { hand := [allyOfJusticeCycleReader] } { grave := [darkMagician, petitAngel, bookOfMoon] }).run
      [.activate 0 (some (.graves [] [1])), .pass, .pass]).map
      (fun s => (s.opp.banished.map (·.name), s.opp.grave.map (·.name), s.me.grave.map (·.name))) =
      some (["小天使"], ["黑魔术师", "月之书"], ["正义盟军 周期解读虫"]) ∧
    ((State.setup { hand := [allyOfJusticeCycleReader], grave := [petitAngel] } { grave := [darkMagician] }).run
      [.activate 0 (some (.graves [] [0]))]).isSome = false ∧
    ((State.setup { hand := [monsterReborn], grave := [petitAngel, blueEyesWhiteDragon, babyDragon] }
        { hand := [allyOfJusticeCycleReader] }).run
      [.activate 0 (some (.grave .mine 1)), .activate 0 (some (.graves [0, 1] [])), .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.banished.map (·.name), s.me.grave.map (·.name),
        s.opp.grave.map (·.name))) =
      some (0, ["小天使", "青眼白龙"], ["宝贝龙", "死者苏生"], ["正义盟军 周期解读虫"]) ∧
    ((State.setup { hand := [monsterReborn], grave := [petitAngel, blueEyesWhiteDragon, babyDragon] }
        { hand := [allyOfJusticeCycleReader] }).run
      [.activate 0 (some (.grave .mine 2)), .activate 0 (some (.graves [0, 1] [])), .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.banished.map (·.name))) =
      some (["宝贝龙"], ["小天使", "青眼白龙"]) ∧
    ((State.setup { spellTraps := [magicalMusketDancingNeedle.toSet], monsters := [babyDragon.toMonster],
                    grave := [petitAngel] } { grave := [darkMagician] }).run
      [.activateSet 0 (some (.graves [0] [0]))]).isSome = false := by
  decide +kernel

/-- 魔弹-舞动之针：自己场上有「魔弹」怪兽的话，双方的墓地合计最多 3 张（模型里还没有「魔弹」怪兽，这里给宝贝龙加上
这个系列；差分测试按卡名摆卡，所以不放在残局 312 的定理里） -/
theorem dancingNeedle_banishes :
    let s := State.setup { spellTraps := [magicalMusketDancingNeedle.toSet],
                           monsters := [{ babyDragon with series := ["Magical Musket"] }.toMonster],
                           grave := [petitAngel, bookOfMoon] } { grave := [darkMagician, cyberDragon] }
    (s.run [.activateSet 0 (some (.graves [0, 1] [1])), .pass, .pass]).map
      (fun s => (s.me.banished.map (·.name), s.opp.banished.map (·.name), s.opp.grave.map (·.name))) =
      some (["小天使", "月之书"], ["电子龙"], ["黑魔术师"]) ∧
    (s.run [.activateSet 0 (some (.graves [0, 1] [0, 1]))]).isSome = false := by
  decide +kernel

/-! ## 残局 313：超量爆发

自己场上有手甲射手（6 阶超量怪兽，攻 2400），手卡是超量爆发（通常魔法：自己场上有 6 阶以上的超量怪兽存在的场合才能
发动，对方场上盖放的卡全部破坏）。对手场上有一只里侧守备表示的怪兽，盖着神圣防护罩 -反射镜力- 和月之书，基本分 2400。

发动超量爆发，盖放的怪兽和陷阱一起破坏，手甲射手直接攻击 2400。对手连锁月之书把手甲射手盖放也没有用：「自己场上
有……」的条件只在发动时看，效果照样处理，之后手甲射手反转召唤再攻击。 -/

def puzzle313 (lp : Nat) : State :=
  State.setup { monsters := [gauntletLauncher.toMonster], hand := [xyzBurst] }
    { lp, monsters := [giantSoldierOfStone.toMonster .faceDown], spellTraps := [mirrorForce.toSet, bookOfMoon.toSet] }

/-- 对手连锁月之书把手甲射手盖放，超量爆发照样处理，手甲射手反转召唤，直接攻击 -/
theorem puzzle313_line :
    (puzzle313 2400).isLethal [.activate 0 none, .activateSet 1 (some (.monster .mine 0)), .pass, .pass,
      .changePosition 0, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle313_wins : (puzzle313 2400).Wins := by win_search

theorem puzzle313_lp2401 : ¬ (puzzle313 2401).Wins := by no_win_search

/-- 自己场上只有有等级的怪兽（7 星的黑魔术师）的话超量爆发不能发动，对方场上没有盖放的卡也不能；对方表侧表示的卡、自己
盖放的卡留下。扰乱三角飓风！！（通常魔法：自己场上有「扰乱·绿」「扰乱·黄」「扰乱·黑」存在的场合才能发动，对方场上
的卡全部破坏）破坏对方表侧表示、盖放的全部的卡，三只里有一只是里侧表示的话不能发动，发动之后再盖放一只没有关系；
黑·爆·裂·破·魔·导只有黑魔术师、没有黑魔术少女的话不能发动 -/
theorem puzzle313_rules :
    ((State.setup { monsters := [darkMagician.toMonster], hand := [xyzBurst] }
        { spellTraps := [mirrorForce.toSet] }).run [.activate 0 none]).isSome = false ∧
    ((State.setup { monsters := [gauntletLauncher.toMonster], hand := [xyzBurst], spellTraps := [mirrorForce.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [messengerOfPeace.toFaceUp] }).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { monsters := [gauntletLauncher.toMonster], hand := [xyzBurst], spellTraps := [mirrorForce.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster, babyDragon.toMonster .faceDown],
          spellTraps := [messengerOfPeace.toFaceUp, mirrorForce.toSet] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.length, s.opp.monsters.map (·.name), s.opp.spellTraps.map (·.card.name))) =
      some (1, ["青眼白龙"], ["和平使者"]) ∧
    ((State.setup { monsters := [ojamaGreen.toMonster, ojamaYellow.toMonster, ojamaBlack.toMonster],
                    hand := [ojamaDeltaHurricane], spellTraps := [mirrorForce.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster],
          spellTraps := [messengerOfPeace.toFaceUp, mirrorForce.toSet] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.spellTraps.length, s.opp.monsters.length, s.opp.spellTraps.length)) =
      some (3, 1, 0, 0) ∧
    ((State.setup { monsters := [ojamaGreen.toMonster, ojamaYellow.toMonster, ojamaBlack.toMonster],
                    hand := [ojamaDeltaHurricane] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [bookOfMoon.toSet] }).run
      [.activate 0 none, .activateSet 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.faceUp), s.opp.monsters.length)) = some ([false, true, true], 0) ∧
    ((State.setup { monsters := [ojamaGreen.toMonster, ojamaYellow.toMonster, ojamaBlack.toMonster .faceDown],
                    hand := [ojamaDeltaHurricane] } { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], hand := [darkBurningMagic] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run [.activate 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 314：朱罗纪冲击

自己场上有暗黑三角怪鸟龙（恐龙族，攻 2400），盖着朱罗纪冲击（通常陷阱：自己场上有攻击力 2500 以上的恐龙族怪兽存在的
场合才能发动，场上的卡全部破坏），手卡是侏罗纪世界（场地魔法：恐龙族怪兽的攻击力·守备力上升 300）和巨噬者X
（攻 2000）。对手场上有青眼白龙，盖着神圣防护罩 -反射镜力- 和炸裂装甲，基本分 2000。

先发动侏罗纪世界，暗黑三角怪鸟龙的攻击力变成 2700，朱罗纪冲击就能发动了（看的是现在的攻击力）；把场上的卡全部破坏
之后再召唤巨噬者X，直接攻击 2000。先召唤巨噬者X 的话，它会一起被破坏。 -/

def puzzle314 (lp : Nat) : State :=
  State.setup { monsters := [darkDriceratops.toMonster], hand := [jurassicWorld, megalosmasherX],
                spellTraps := [jurracImpact.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }

theorem puzzle314_line :
    (puzzle314 2000).isLethal [.activate 0 none, .pass, .pass, .activateSet 0 none, .pass, .pass, .summon 0 [],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle314_wins : (puzzle314 2000).Wins := by win_search

theorem puzzle314_lp2001 : ¬ (puzzle314 2001).Wins := by no_win_search

/-- 暗黑三角怪鸟龙只有 2400 的时候不能发动；冰霜腕龙（攻 2600）可以，被对方的暗之咒缚下降 700 之后不可以，对方的冰霜腕龙
不算；发动之后对手连锁旋风破坏侏罗纪世界也没有用。最终战争（通常魔法：丢弃 5 张手卡发动，场上的卡全部破坏）另外要有
5 张手卡，里侧表示的怪兽、盖放的卡、表侧表示的永续魔法也都破坏，场上没有别的卡的话不能发动 -/
theorem puzzle314_rules :
    ((puzzle314 8000).run [.activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [frostosaurus.toMonster], spellTraps := [jurracImpact.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length)) = some (0, 0) ∧
    ((State.setup { monsters := [frostosaurus.toMonster], spellTraps := [jurracImpact.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster],
          spellTraps := [{ shadowSpell.toFaceUp with attached := some 0 }] }).run
      [.activateSet 0 none]).isSome = false ∧
    ((State.setup { spellTraps := [jurracImpact.toSet] } { monsters := [frostosaurus.toMonster] }).run
      [.activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [darkDriceratops.toMonster],
                    spellTraps := [jurracImpact.toSet, jurassicWorld.toFaceUp] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }).run
      [.activateSet 0 none, .activateSet 0 (some (.spellTrap .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map (·.name), s.opp.monsters.length)) =
      some (0, ["侏罗纪世界", "暗黑三角怪鸟龙", "朱罗纪冲击"], 0) ∧
    ((State.setup { monsters := [darkMagician.toMonster],
                    hand := [finalDestiny, babyDragon, babyDragon, petitAngel, petitAngel] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run [.activate 0 none [0, 1, 2, 3]]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster .faceDown], spellTraps := [mirrorForce.toSet],
                    hand := [finalDestiny, babyDragon, babyDragon, petitAngel, petitAngel, bookOfMoon] }
        { monsters := [blueEyesWhiteDragon.toMonster],
          spellTraps := [messengerOfPeace.toFaceUp, mirrorForce.toSet] }).run
      [.activate 0 none [0, 1, 2, 3, 4], .pass, .pass]).map
      (fun s => (s.me.monsters.length + s.me.spellTraps.length + s.me.hand.length,
        s.opp.monsters.length + s.opp.spellTraps.length)) = some (0, 0) ∧
    ((State.setup { hand := [finalDestiny, babyDragon, babyDragon, petitAngel, petitAngel, bookOfMoon] } {}).run
      [.activate 0 none [0, 1, 2, 3, 4]]).isSome = false := by
  decide +kernel

/-! ## 残局 315：魔力净化与局部性飓风

自己场上有黑魔术师（攻 2500），盖着魔力净化（通常陷阱：丢弃 1 张手卡发动，场上表侧表示的永续魔法卡全部破坏），手卡是
局部性飓风（通常魔法：场上盖放的魔法·陷阱卡全部回到手卡）和宝贝龙。对手场上有和平使者（攻击力 1500 以上的怪兽不能
攻击），盖着神圣防护罩 -反射镜力-，基本分 2500。

先丢弃宝贝龙发动魔力净化破坏和平使者，再用局部性飓风把神圣防护罩送回手卡，黑魔术师直接攻击。先发动局部性飓风的话，
自己盖放的魔力净化也回到手卡，这回合再盖放也不能发动了。 -/

def puzzle315 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [heyTrunade, babyDragon],
                spellTraps := [spellPurification.toSet] }
    { lp, spellTraps := [messengerOfPeace.toFaceUp, mirrorForce.toSet] }

theorem puzzle315_line :
    (puzzle315 2500).isLethal [.activateSet 0 none [1], .pass, .pass, .activate 0 none, .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle315_wins : (puzzle315 2500).Wins := by win_search

theorem puzzle315_lp2501 : ¬ (puzzle315 2501).Wins := by no_win_search

/-- 局部性飓风把双方盖放的魔法·陷阱卡都送回手卡，表侧表示的留下，场上没有别的盖放的魔法·陷阱卡的话不能发动；魔力净化不
破坏装备魔法、场地魔法和盖放的永续魔法。邪气退散（速攻魔法：丢弃 1 张手卡发动，场上表侧表示的永续陷阱卡全部破坏）
也破坏自己的活死人的呼声，那只怪兽一起被破坏；武装解除（通常陷阱：场上的装备卡全部破坏）连盖放的装备魔法也破坏；
狮鹫的羽毛扫（通常魔法：自己场上的魔法·陷阱卡全部破坏，回复破坏的张数 × 500 基本分）只有它自己的话不能发动 -/
theorem puzzle315_rules :
    ((puzzle315 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.opp.hand.map (·.name), s.opp.spellTraps.map (·.card.name))) =
      some (["宝贝龙", "魔力净化"], ["神圣防护罩 -反射镜力-"], ["和平使者"]) ∧
    ((State.setup { monsters := [darkMagician.toMonster], hand := [babyDragon],
                    spellTraps := [spellPurification.toSet, { bookOfSecretArts.toFaceUp with attached := some 0 },
                      jurassicWorld.toFaceUp] } { spellTraps := [messengerOfPeace.toSet] }).run
      [.activateSet 0 none [0]]).isSome = false ∧
    ((State.setup { hand := [heyTrunade] } { spellTraps := [messengerOfPeace.toFaceUp] }).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { spellTraps := [heyTrunade.toSet] } { spellTraps := [messengerOfPeace.toFaceUp] }).run
      [.activateSet 0 none]).isSome = false ∧
    ((State.setup { spellTraps := [heyTrunade.toSet, insectBarrier.toFaceUp, bookOfMoon.toSet] }
        { spellTraps := [mirrorForce.toSet, gravityBind.toFaceUp] }).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.map (·.card.name), s.me.hand.map (·.name), s.opp.spellTraps.map (·.card.name),
        s.opp.hand.map (·.name))) = some (["除虫网"], ["月之书"], ["超重力网"], ["神圣防护罩 -反射镜力-"]) ∧
    ((State.setup { monsters := [darkMagician.toMonster], hand := [maliceDispersion, babyDragon],
                    spellTraps := [{ callOfTheHaunted.toFaceUp with attached := some 0 }, mirrorForce.toSet] }
        { spellTraps := [gravityBind.toFaceUp, gravityBind.toSet, messengerOfPeace.toFaceUp] }).run
      [.activate 0 none [0], .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.spellTraps.map (·.card.name), s.opp.spellTraps.map
        fun c => (c.card.name, c.faceUp))) =
      some (0, ["神圣防护罩 -反射镜力-"], [("超重力网", false), ("和平使者", true)]) ∧
    ((State.setup { monsters := [darkMagician.toMonster],
                    spellTraps := [disarmament.toSet, { bookOfSecretArts.toFaceUp with attached := some 0 }] }
        { spellTraps := [beastFangs.toSet, messengerOfPeace.toFaceUp] }).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.length, s.opp.spellTraps.map (·.card.name))) = some (0, ["和平使者"]) ∧
    ((State.setup { hand := [gryphonsFeatherDuster], spellTraps := [insectBarrier.toFaceUp, mirrorForce.toSet] }
        { spellTraps := [mirrorForce.toSet] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.length, s.me.lp, s.opp.spellTraps.length)) = some (0, 9000, 1) ∧
    ((State.setup { spellTraps := [gryphonsFeatherDuster.toSet] } { spellTraps := [mirrorForce.toSet] }).run
      [.activateSet 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 316：光子翼龙

自己场上有电子龙和宝贝龙，手卡是光子翼龙（7 星，攻 2500：通常召唤、反转召唤成功时，对方场上盖放的卡全部破坏）和电子化
女主角（6 星，攻 2300：上级召唤成功时，场上表侧表示的魔法卡全部破坏）。对手场上有一只里侧守备表示的怪兽，盖着神圣
防护罩 -反射镜力-，基本分 2500。

解放两只怪兽召唤光子翼龙，对方盖放的怪兽和陷阱一起破坏，直接攻击 2500。 -/

def puzzle316 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster, babyDragon.toMonster], hand := [photonWyvern, cyberPrima] }
    { lp, monsters := [giantSoldierOfStone.toMonster .faceDown], spellTraps := [mirrorForce.toSet] }

theorem puzzle316_line :
    (puzzle316 2500).isLethal [.summon 0 [0, 1], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle316_wins : (puzzle316 2500).Wins := by win_search

theorem puzzle316_lp2501 : ¬ (puzzle316 2501).Wins := by no_win_search

/-- 光子翼龙是必发效果，不能不发动；盖放的食人虫被效果破坏，反转效果不发动；对方表侧表示的卡、自己盖放的卡留下。
电子化女主角破坏双方表侧表示的魔法卡，灵摆区的卡也当作魔法卡（表侧表示加入额外卡组），陷阱卡和盖放的卡留下；用死者
苏生特殊召唤的话不诱发 -/
theorem puzzle316_rules :
    ((State.setup { monsters := [cyberDragon.toMonster, babyDragon.toMonster], hand := [photonWyvern],
                    spellTraps := [bookOfMoon.toSet] }
        { monsters := [manEaterBug.toMonster .faceDown, blueEyesWhiteDragon.toMonster],
          spellTraps := [messengerOfPeace.toFaceUp, mirrorForce.toSet] }).run
      [.summon 0 [0, 1], .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.spellTraps.length, s.opp.monsters.map (·.name),
        s.opp.spellTraps.map (·.card.name), s.pending.length)) = some (1, 1, ["青眼白龙"], ["和平使者"], 0) ∧
    ((puzzle316 8000).run [.summon 0 [0, 1], .pass]).isSome = false ∧
    ((State.setup { monsters := [babyDragon.toMonster], hand := [cyberPrima],
                    spellTraps := [insectBarrier.toFaceUp, bookOfMoon.toSet, gravityBind.toFaceUp,
                      flashKnight.toFaceUp] }
        { spellTraps := [jurassicWorld.toFaceUp, gravityBind.toFaceUp, bookOfMoon.toSet] }).run
      [.summon 0 [0], .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.map (·.card.name), s.me.extraUp.length, s.opp.spellTraps.map (·.card.name))) =
      some (["月之书", "超重力网"], 1, ["超重力网", "月之书"]) ∧
    ((State.setup { hand := [monsterReborn], grave := [cyberPrima] } { spellTraps := [messengerOfPeace.toFaceUp] }).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.pending.length, s.opp.spellTraps.length)) = some (1, 0, 1) := by
  decide +kernel

/-! ## 残局 317：基冈提斯

自己场上有黑魔术师（攻 2500），被对方的六芒星之咒缚贴着，不能攻击；手卡是基冈提斯（攻 1900：不能通常召唤，从自己墓地
除外 1 只地属性怪兽才能特殊召唤；被战斗破坏送去墓地时，场上的魔法·陷阱卡全部破坏），墓地里有岩石巨兵（地属性）。
对手场上有暗黑骑士 盖亚（攻 2300），基本分 200。

特殊召唤基冈提斯，攻击比它强的暗黑骑士 盖亚：自己受到 400 的战斗伤害，基冈提斯被破坏，六芒星之咒缚跟着破坏，黑魔术师
又能攻击了，打掉盖亚，造成 200。 -/

def puzzle317 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [gigantes], grave := [giantSoldierOfStone] }
    { lp, monsters := [gaiaTheFierceKnight.toMonster],
          spellTraps := [{ spellbindingCircle.toFaceUp with attached := some 0 }] }

theorem puzzle317_line :
    (puzzle317 200).isLethal [.proc 0 false [0], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0),
      .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] =
      true := by
  decide +kernel

theorem puzzle317_wins : (puzzle317 200).Wins := by win_search

theorem puzzle317_lp201 : ¬ (puzzle317 201).Wins := by no_win_search

/-- 基冈提斯不能通常召唤，墓地里没有地属性怪兽的话不能特殊召唤；被战斗破坏时双方的魔法·陷阱卡都破坏，盖放的也破坏；
被效果破坏（炸裂装甲）的话不诱发 -/
theorem puzzle317_rules :
    ((puzzle317 8000).run [.summon 0 []]).isSome = false ∧
    ((State.setup { hand := [gigantes], grave := [darkMagician] } {}).run [.proc 0 false [0]]).isSome = false ∧
    ((State.setup { monsters := [gigantes.toMonster], spellTraps := [mirrorForce.toSet, bookOfMoon.toSet] }
        { monsters := [gaiaTheFierceKnight.toMonster], spellTraps := [jurassicWorld.toFaceUp] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.spellTraps.length, s.opp.spellTraps.length, s.me.lp)) =
      some (0, 0, 0, 7600) ∧
    ((State.setup { monsters := [gigantes.toMonster] }
        { monsters := [gaiaTheFierceKnight.toMonster], spellTraps := [sakuretsuArmor.toSet, bookOfMoon.toSet] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.pending.length, s.opp.spellTraps.map (·.card.name))) =
      some (0, 0, ["月之书"]) := by
  decide +kernel

/-! ## 残局 318：宝石骑士·紫晶

自己场上有宝石骑士·紫晶（攻 1950 的融合怪兽：从场上送去墓地时，场上盖放的魔法·陷阱卡全部回到手卡），手卡是暗黑三角
怪鸟龙（6 星，攻 2400）。对手盖着神圣防护罩 -反射镜力- 和炸裂装甲，基本分 2400。

解放紫晶召唤暗黑三角怪鸟龙，对手盖放的两张陷阱都回到手卡，直接攻击 2400。 -/

def puzzle318 (lp : Nat) : State :=
  State.setup { monsters := [gemKnightAmethyst.toMonster], hand := [darkDriceratops] }
    { lp, spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }

theorem puzzle318_line :
    (puzzle318 2400).isLethal [.summon 0 [0], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle318_wins : (puzzle318 2400).Wins := by win_search

theorem puzzle318_lp2401 : ¬ (puzzle318 2401).Wins := by no_win_search

/-- 紫晶的效果把双方盖放的魔法·陷阱卡都送回手卡，表侧表示的留下；被神圣防护罩破坏也诱发，剩下的炸裂装甲回到手卡。
宝石骑士·光棱晶（1 回合 1 次：从手卡把 1 张「宝石骑士」卡送去墓地，以场上 1 张表侧表示的卡为对象，破坏）不能送别的卡、
不能选盖放的卡；抹杀之圣刻印（通常陷阱：解放 1 只「圣刻」怪兽，以对方场上 1 张卡为对象，除外）只能解放「圣刻」怪兽；
解放埋伏爆发（通常陷阱：解放 1 只「霍普」怪兽，对方场上盖放的魔法·陷阱卡全部破坏）没有「霍普」怪兽的话不能发动 -/
theorem puzzle318_rules :
    ((State.setup { monsters := [gemKnightAmethyst.toMonster], hand := [darkDriceratops],
                    spellTraps := [bookOfMoon.toSet, insectBarrier.toFaceUp] }
        { spellTraps := [mirrorForce.toSet, gravityBind.toFaceUp] }).run
      [.summon 0 [0], .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.map (·.card.name), s.me.hand.map (·.name), s.opp.spellTraps.map (·.card.name),
        s.opp.hand.map (·.name))) = some (["除虫网"], ["月之书"], ["超重力网"], ["神圣防护罩 -反射镜力-"]) ∧
    ((State.setup { monsters := [gemKnightAmethyst.toMonster] }
        { spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass, .trigger 0 none, .pass,
        .pass]).map (fun s => (s.me.monsters.length, s.opp.spellTraps.length, s.opp.hand.map (·.name))) =
      some (0, 0, ["炸裂装甲"]) ∧
    ((State.setup { monsters := [gemKnightPrismaura.toMonster], hand := [babyDragon, gemKnightGarnet] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }).run
      [.ignite 0 [1] (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.opp.monsters.length, s.opp.spellTraps.length)) =
      some (["宝贝龙"], 0, 1) ∧
    ((State.setup { monsters := [gemKnightPrismaura.toMonster], hand := [babyDragon, gemKnightGarnet] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }).run
      [.ignite 0 [1] (some (.spellTrap .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [gemKnightPrismaura.toMonster], hand := [babyDragon, gemKnightGarnet] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }).run
      [.ignite 0 [0] (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster, hieraticSealOfTheSunDragonOverlord.toMonster],
                    spellTraps := [hieraticSealOfBanishment.toSet] } { spellTraps := [mirrorForce.toSet] }).run
      [.activateSet 0 (some (.spellTrap .opp 0)) [1], .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.banished.map (·.name))) =
      some (["黑魔术师"], ["神圣防护罩 -反射镜力-"]) ∧
    ((State.setup { monsters := [darkMagician.toMonster, hieraticSealOfTheSunDragonOverlord.toMonster],
                    spellTraps := [hieraticSealOfBanishment.toSet] } { spellTraps := [mirrorForce.toSet] }).run
      [.activateSet 0 (some (.spellTrap .opp 0)) [0]]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], spellTraps := [releaseReverseBurst.toSet] }
        { spellTraps := [mirrorForce.toSet] }).run [.activateSet 0 none [0]]).isSome = false := by
  decide +kernel

/-! ## 残局 319：简易融合

手卡是简易融合（通常魔法：支付 1000 基本分，从额外卡组特殊召唤 1 只 5 星以下的融合怪兽，这个效果特殊召唤的怪兽不能
攻击）和雷帝 扎博尔格（5 星，攻 2400；上级召唤成功时破坏场上 1 只怪兽）。额外卡组有炎之剑士（攻 1800）和重装机甲
装甲车龙。对手场上有青眼白龙，基本分 2400。

简易融合不用融合素材，特殊召唤出来的怪兽不能攻击，但能作为上级召唤的祭品：解放它召唤雷帝 扎博尔格，破坏青眼白龙，
直接攻击 2400。 -/

def puzzle319 (lp : Nat) : State :=
  State.setup { hand := [instantFusion, zaborgTheThunderMonarch], extra := [flameSwordsman, panzerDragon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle319_line :
    (puzzle319 2400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [] false)), .summon 0 [0],
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle319_wins : (puzzle319 2400).Wins := by win_search

theorem puzzle319_lp2401 : ¬ (puzzle319 2401).Wins := by no_win_search

/-- 简易融合出来的怪兽有「不能攻击」的限制，不能宣言攻击；同名的卡 1 回合只能发动 1 张；额外卡组没有 5 星以下的融合怪兽
（或者自己的基本分不足 1000）就不能发动。那只怪兽进墓地之后用死者苏生特殊召唤，是新的一只，可以攻击。简素融合
（6 星以下、没有效果的融合怪兽）不能选重装机甲 装甲车龙（它有效果）。冒牌英雄（从手卡特殊召唤 1 只「元素英雄」怪兽，
不能攻击）、牲祭人偶（解放 1 只怪兽，从手卡特殊召唤 1 只可以通常召唤的 7 星怪兽，不能攻击）也是同样的限制 -/
theorem puzzle319_rules :
    ((puzzle319 8000).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [] false)), .toBattle, .pass,
      .pass]).map (fun s => (s.me.lp, s.me.monsters.map (·.name), s.me.grave.length)) =
      some (7000, ["炎之剑士"], 1) ∧
    ((puzzle319 8000).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [] false)), .toBattle, .pass,
      .pass, .attack 0 (some 0)]).isSome = false ∧
    ((State.setup { hand := [instantFusion, instantFusion], extra := [barox, barox] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [] true)), .activate 0 none]).isSome = false ∧
    ((State.setup { hand := [instantFusion], extra := [cyberTwinDragon] } {}).run [.activate 0 none]).isSome = false ∧
    ((State.setup { lp := 900, hand := [instantFusion], extra := [barox] } {}).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [instantFusion, zaborgTheThunderMonarch, monsterReborn], extra := [barox] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [] false)), .summon 0 [0],
        .trigger 0 (some (.monster .opp 0)), .pass, .pass, .activate 0 (some (.grave .mine 1)), .pass, .pass,
        .toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.lp)) = some (["雷帝 扎博尔格", "巴洛克斯"], 6620) ∧
    ((State.setup { hand := [readyFusion], extra := [panzerDragon] } {}).run [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [readyFusion], extra := [panzerDragon, flameSwordsman] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.fusion 1 [] [] true))]).map
      (fun s => (s.me.lp, s.me.monsters.map (fun m => (m.name, m.pos == .defense)))) =
      some (7000, [("炎之剑士", true)]) ∧
    ((State.setup { hand := [fakeHero, elementalHERONeos, elementalHEROBladedge] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.hand 0 false)), .toBattle, .pass, .pass,
        .attack 0 none]).isSome = false ∧
    ((State.setup { monsters := [babyDragon.toMonster], hand := [tributeDoll, elementalHERONeos, darkMagician] }
        {}).run [.activate 0 none [0], .pass, .pass, .choose (some (.hand 1 false))]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.limit == .noAttack)), s.me.grave.map (·.name))) =
      some ([("黑魔术师", true)], ["宝贝龙", "牲祭人偶"]) := by
  decide +kernel

/-! ## 残局 320：沉默的死者

手卡是沉默的死者（通常魔法：以自己墓地 1 只通常怪兽为对象，守备表示特殊召唤，这个效果特殊召唤的怪兽不能攻击）、月之书
和太阳之书（通常魔法：里侧守备表示的怪兽变成表侧攻击表示）。墓地有青眼白龙（攻 3000）和黑魔术师，对手场上没有卡，
基本分 3000。

用沉默的死者特殊召唤青眼白龙，它不能攻击；用月之书变成里侧守备表示，「不能攻击」就没有了，再用太阳之书变成表侧攻击
表示，直接攻击 3000。 -/

def puzzle320 (lp : Nat) : State :=
  State.setup { hand := [silentDoom, bookOfMoon, bookOfTaiyou], grave := [blueEyesWhiteDragon, darkMagician] } { lp }

theorem puzzle320_line :
    (puzzle320 3000).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle320_wins : (puzzle320 3000).Wins := by win_search

theorem puzzle320_lp3001 : ¬ (puzzle320 3001).Wins := by no_win_search

/-- 沉默的死者只能选自己墓地的通常怪兽，守备表示特殊召唤，这回合不能改变表示形式。钢铁呼唤（自己场上有机械族怪兽存在的
场合，以自己墓地 1 只 4 星以下的机械族怪兽为对象特殊召唤，效果无效）没有「不能攻击」的限制：加农炮兵能攻击，解放电子龙
发动效果也可以，但结算时没有伤害。龙岚还归（通常陷阱：以自己除外状态的 1 只怪兽为对象特殊召唤）、电气看守（通常陷阱：以自己墓地 1 只 4 星以下的
「电气」怪兽为对象特殊召唤）出来的怪兽也能攻击 -/
theorem puzzle320_rules :
    ((puzzle320 8000).run [.activate 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.pos == .defense, m.limit == .noAttack)),
        s.me.grave.map (·.name))) = some ([("青眼白龙", true, true)], ["黑魔术师", "沉默的死者"]) ∧
    ((puzzle320 8000).run [.activate 0 (some (.grave .mine 0)), .pass, .pass, .changePosition 0]).isSome = false ∧
    ((State.setup { hand := [silentDoom], grave := [cyberDragon] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { hand := [silentDoom], grave := [babyDragon] } { grave := [darkMagician] }).run
      [.activate 0 (some (.grave .opp 0))]).isSome = false ∧
    ((State.setup { hand := [ironCall], grave := [cannonSoldier] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { monsters := [cyberDragon.toMonster], hand := [ironCall], grave := [cannonSoldier] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 none, .pass, .pass,
        .pass, .pass]).map (fun s => (s.me.monsters.map (·.name), s.opp.lp)) =
      some (["电子龙", "加农炮兵"], 6600) ∧
    ((State.setup { monsters := [cyberDragon.toMonster], hand := [ironCall], grave := [cannonSoldier] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .ignite 1 [0] none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.lp)) = some (["加农炮兵"], 8000) ∧
    ((State.setup { spellTraps := [stormDragonsReturn.toSet], banished := [darkMagician] } {}).run
      [.activateSet 0 (some (.banished .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
        .pass, .pass]).map (fun s => (s.me.monsters.map (·.name), s.me.banished.length, s.opp.lp)) =
      some (["黑魔术师"], 0, 5500) ∧
    ((State.setup { spellTraps := [wattkeeper.toSet], grave := [wattcobra, wattaildragon] } {}).run
      [.activateSet 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.grave.map (·.name))) =
      some (["电气眼镜王蛇"], ["电气尾龙", "电气看守"]) ∧
    ((State.setup { spellTraps := [wattkeeper.toSet], grave := [wattcobra, wattaildragon] } {}).run
      [.activateSet 0 (some (.grave .mine 1))]).isSome = false := by
  decide +kernel

/-! ## 残局 321：电子革命

自己场上有电子龙（攻 2100），盖着电子革命（通常陷阱：解放自己场上 1 只「电子龙」才能发动，从额外卡组特殊召唤 1 只以
「电子龙」怪兽为融合素材的融合怪兽，这个效果特殊召唤的怪兽这回合不能直接攻击）。额外卡组有电子双生龙（攻 2800，
可以攻击 2 次）和电子终结龙（攻 4000，贯穿）。对手场上有攻击表示的圣精灵（攻 800）和守备表示的小天使（守 900），
基本分 4400。

电子龙先攻击圣精灵 1300，战斗阶段中解放它发动电子革命，特殊召唤电子终结龙，攻击守备表示的小天使，贯穿 3100，合计
4400。电子双生龙没有贯穿，也不能直接攻击。 -/

def puzzle321 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster], spellTraps := [cyberneticRevolution.toSet],
                extra := [cyberTwinDragon, cyberEndDragon] }
    { lp, monsters := [mysticalElf.toMonster, petitAngel.toMonster .defense] }

theorem puzzle321_line :
    (puzzle321 4400).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activateSet 0 none [0], .pass, .pass, .choose (some (.fusion 1 [] [] false)), .attack 0 (some 0), .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle321_wins : (puzzle321 4400).Wins := by win_search

theorem puzzle321_lp4401 : ¬ (puzzle321 4401).Wins := by no_win_search

/-- 电子双生龙可以攻击 2 次，破坏对方的 2 只怪兽之后没有攻击完的话也不能直接攻击；对方场上没有怪兽的话不能攻击。只能
解放「电子龙」，额外卡组没有以「电子龙」为素材的融合怪兽就不能发动 -/
theorem puzzle321_rules :
    ((puzzle321 8000).run [.activateSet 0 none [0], .pass, .pass, .choose (some (.fusion 0 [] [] false)), .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass]).map (fun s => (s.me.monsters.map (·.name), s.me.grave.map (·.name), s.opp.monsters.length, s.opp.lp)) =
      some (["电子双生龙"], ["电子龙", "电子革命"], 0, 6000) ∧
    ((State.setup { monsters := [cyberDragon.toMonster], spellTraps := [cyberneticRevolution.toSet],
                    extra := [cyberTwinDragon] } { monsters := [petitAngel.toMonster] }).run
      [.activateSet 0 none [0], .pass, .pass, .choose (some (.fusion 0 [] [] false)), .toBattle, .pass, .pass,
        .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((State.setup { monsters := [cyberDragon.toMonster], spellTraps := [cyberneticRevolution.toSet],
                    extra := [cyberTwinDragon] } {}).run
      [.activateSet 0 none [0], .pass, .pass, .choose (some (.fusion 0 [] [] false)), .toBattle, .pass, .pass,
        .attack 0 none]).isSome = false ∧
    ((State.setup { monsters := [babyDragon.toMonster], spellTraps := [cyberneticRevolution.toSet],
                    extra := [cyberTwinDragon] } {}).run [.activateSet 0 none [0]]).isSome = false ∧
    ((State.setup { monsters := [cyberDragon.toMonster], spellTraps := [cyberneticRevolution.toSet],
                    extra := [barox] } {}).run [.activateSet 0 none [0]]).isSome = false := by
  decide +kernel

/-! ## 残局 322：限定解除

自己场上有弹射龟（攻 1000；1 回合 1 次，解放 1 只怪兽，给对方那只怪兽攻击力一半的伤害），手卡是限定解除（通常魔法：
支付 1000 基本分，从手卡无视召唤条件特殊召唤 1 只仪式怪兽，这个效果特殊召唤的怪兽不能攻击）和两只仪式怪兽：
黑混沌之魔术师（攻 2800）、混沌战士（攻 3000）。对手场上没有卡，基本分 2500。

特殊召唤混沌战士，弹射龟直接攻击 1000，再解放混沌战士造成 1500 伤害，合计 2500。 -/

def puzzle322 (lp : Nat) : State :=
  State.setup { monsters := [catapultTurtle.toMonster],
                hand := [ritualForegone, magicianOfBlackChaos, blackLusterSoldier5405694] } { lp }

theorem puzzle322_line :
    (puzzle322 2500).isLethal [.activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .toMain2, .ignite 0 [1] none, .pass, .pass] = true := by
  decide +kernel

theorem puzzle322_wins : (puzzle322 2500).Wins := by win_search

theorem puzzle322_lp2501 : ¬ (puzzle322 2501).Wins := by no_win_search

/-- 混沌战士不能攻击；这样特殊召唤不是仪式召唤，之后进墓地，死者苏生不能特殊召唤它。手卡没有仪式怪兽就不能发动，同名的卡
1 回合只能发动 1 张 -/
theorem puzzle322_rules :
    ((puzzle322 8000).run [.activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .toBattle, .pass, .pass,
      .attack 1 none]).isSome = false ∧
    ((puzzle322 8000).run [.activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .ignite 0 [1] none, .pass,
      .pass]).map (fun s => (s.me.lp, s.me.monsters.map (·.name), s.me.grave.map (·.name), s.opp.lp)) =
      some (7000, ["弹射龟"], ["限定解除", "混沌战士"], 6500) ∧
    ((State.setup { monsters := [catapultTurtle.toMonster],
                    hand := [ritualForegone, monsterReborn, blackLusterSoldier5405694] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .ignite 0 [1] none, .pass, .pass,
        .activate 0 (some (.grave .mine 1))]).isSome = false ∧
    ((State.setup { hand := [ritualForegone, darkMagician] } {}).run [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [ritualForegone, ritualForegone, magicianOfBlackChaos, blackLusterSoldier5405694] }
        {}).run [.activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .activate 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 323：铠龙-武装龙-

自己场上有铠龙-武装龙-（攻 1900；战斗破坏怪兽时，可以从手卡·卡组特殊召唤 1 只「铠龙-武装龙-」以外的 5 星以下的
龙族·风属性怪兽，那只怪兽这回合不能直接攻击），手卡是长枪龙（攻 1900，贯穿）和鹦鹉龙（攻 2000）。对手场上有攻击表示的
小天使（攻 600）和守备表示的宝贝龙（守 700），基本分 3300。

召唤长枪龙，铠龙攻击守备表示的宝贝龙，战斗破坏后从手卡特殊召唤鹦鹉龙；鹦鹉龙不能直接攻击，就攻击小天使 1400，长枪龙
直接攻击 1900，合计 3300。 -/

def puzzle323 (lp : Nat) : State :=
  State.setup { monsters := [armedDragonTheArmoredDragon.toMonster], hand := [spearDragon, parrotDragon] }
    { lp, monsters := [petitAngel.toMonster, babyDragon.toMonster .defense] }

theorem puzzle323_line :
    (puzzle323 3300).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass,
      .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)), .attack 2 (some 0), .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle323_wins : (puzzle323 3300).Wins := by win_search

theorem puzzle323_lp3301 : ¬ (puzzle323 3301).Wins := by no_win_search

/-- 鹦鹉龙可以攻击怪兽，对方场上没有怪兽的话也不能直接攻击。小翼龙被效果破坏送去墓地的场合，从卡组特殊召唤 1 只 4 星
以上的恐龙族怪兽，那只怪兽不能攻击。外星菊石（1 星调整；召唤成功时可以以自己墓地 1 只 4 星以下的「外星」怪兽为对象
特殊召唤）没有限制，特殊召唤出来的外星人士兵可以马上攻击，也可以一起同调召唤。失X-剑士 招来者去除 1 个素材，从卡组
守备表示特殊召唤 1 只 4 星的战士族·兽战士族·地属性怪兽 -/
theorem puzzle323_rules :
    ((puzzle323 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass, .choose (some (.hand 1 false)), .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.limit == .noDirect)), s.opp.monsters.length, s.opp.lp)) =
      some ([("铠龙-武装龙-", false), ("鹦鹉龙", true)], 0, 6700) ∧
    ((State.setup { monsters := [armedDragonTheArmoredDragon.toMonster], hand := [parrotDragon] }
        { monsters := [petitAngel.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
        .choose (some (.hand 0 false)), .attack 1 none]).isSome = false ∧
    ((State.setup { monsters := [petiteranodon.toMonster], hand := [darkHole], deck := [megalosmasherX, petitAngel] }
        { monsters := [petitAngel.toMonster] }).run
      [.activate 0 none, .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.limit == .noAttack)), s.me.grave.map (·.name))) =
      some ([("巨噬者X", true)], ["小翼龙", "黑洞"]) ∧
    ((State.setup { hand := [alienAmmonite], grave := [alienShocktrooper], extra := [scarredWarrior] } {}).run
      [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 none, .pass,
        .pass, .pass, .pass]).map (fun s => (s.me.monsters.map (·.name), s.opp.lp)) =
      some (["外星菊石", "外星人士兵"], 6100) ∧
    ((State.setup { hand := [alienAmmonite], grave := [alienShocktrooper], extra := [scarredWarrior] } {}).run
      [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .extraSummon 0 [0, 1] false]).map
      (fun s => (s.me.monsters.map (·.name), s.me.grave.length)) = some (["伤痕战士"], 2) ∧
    ((State.setup { monsters := [{ mXSaberInvoker.toMonster with
                                   xyzMats := [(babyDragon, false), (lizardSoldier, false)] }],
                    deck := [axeRaider, babyDragon] } {}).run
      [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 true))]).map
      (fun s => s.me.monsters.map (fun m => (m.name, m.pos == .defense, m.xyzMats.length))) =
      some [("失X-剑士 招来者", false, 1), ("巨斧袭击者", true, 0)] := by
  decide +kernel

/-! ## 残局 324：炎王的急袭与滑流召唤

自己场上没有怪兽，手卡是炎王的急袭（通常魔法：只有对方场上有怪兽存在的场合才能发动，从卡组特殊召唤 1 只炎属性的
兽族·兽战士族·鸟兽族怪兽，效果无效）和基因狼人（攻 2000），卡组有火翼飞马（攻 2250）和双头猛兽（攻 1700，可以攻击
2 次）。对手场上有小天使（攻 600），盖着滑流召唤（通常陷阱：对方把怪兽召唤·特殊召唤时才能发动，从手卡守备表示特殊召唤
1 只 4 星以下的怪兽），手卡有黑魔术师和宝贝龙，基本分 1650。

先发动炎王的急袭（召唤基因狼人之后就不能发动了），特殊召唤火翼飞马；双头猛兽的效果无效，只能攻击 1 次。召唤基因狼人的
时候对手用滑流召唤特殊召唤宝贝龙，也只是多 1 只守备表示的怪兽：火翼飞马攻击小天使，刚好 1650。（效果的特殊召唤之后
没有召唤成功的窗口，这是模型的简化：滑流召唤本来在火翼飞马特殊召唤的时候也能发动，结论一样。） -/

def puzzle324 (lp : Nat) : State :=
  State.setup { hand := [onslaughtOfTheFireKings, geneWarpedWarwolf], deck := [firewingPegasus, twinheadedBeast] }
    { lp, monsters := [petitAngel.toMonster], hand := [darkMagician, babyDragon], spellTraps := [slipSummon.toSet] }

/-- 对手在召唤基因狼人的时候发动滑流召唤，特殊召唤宝贝龙 -/
theorem puzzle324_line :
    (puzzle324 1650).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [], .pass,
      .activateSet 0 none, .pass, .pass, .choose (some (.hand 1 true)), .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle324_wins : (puzzle324 1650).Wins := by win_search

theorem puzzle324_lp1651 : ¬ (puzzle324 1651).Wins := by no_win_search

/-- 自己场上有怪兽，或者对方场上没有怪兽的话，炎王的急袭不能发动；双头猛兽特殊召唤出来，效果无效，不能攻击 2 次。滑流
召唤在通常召唤的时候也能发动，手卡没有 4 星以下的怪兽就不能发动 -/
theorem puzzle324_rules :
    ((State.setup { monsters := [babyDragon.toMonster], hand := [onslaughtOfTheFireKings], deck := [firewingPegasus] }
        { monsters := [petitAngel.toMonster] }).run [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [onslaughtOfTheFireKings], deck := [firewingPegasus] } {}).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [onslaughtOfTheFireKings], deck := [cyberDragon, twinheadedBeast] }
        { monsters := [petitAngel.toMonster, babyDragon.toMonster] }).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)), .toBattle, .pass, .pass, .attack 0 (some 0),
        .pass, .pass, .pass, .pass, .attack 0 (some 0)]).isSome = false ∧
    ((State.setup { hand := [onslaughtOfTheFireKings], deck := [cyberDragon, twinheadedBeast] }
        { monsters := [petitAngel.toMonster, babyDragon.toMonster] }).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)), .toBattle, .pass, .pass, .attack 0 (some 0),
        .pass, .pass, .pass, .pass]).map (fun s => (s.me.monsters.map (·.base.isSome), s.opp.lp)) =
      some ([true], 6900) ∧
    ((State.setup { hand := [geneWarpedWarwolf] }
        { hand := [petitAngel, darkMagician], spellTraps := [slipSummon.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 none, .pass, .pass, .choose (some (.hand 0 true))]).map
      (fun s => (s.opp.monsters.map (fun m => (m.name, m.pos == .defense)), s.opp.hand.map (·.name))) =
      some ([("小天使", true)], ["黑魔术师"]) ∧
    ((State.setup { hand := [geneWarpedWarwolf] }
        { hand := [darkMagician], spellTraps := [slipSummon.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 325：八俣大蛇

自己场上有八俣大蛇（攻 2600；给与对方战斗伤害的场合，自己从卡组抽卡直到手卡变成 5 张，必发），手卡是火球（给与对方
500 伤害）和宝贝龙（攻 1200）。卡组从上面开始是小天使、火球、火炎地狱（给与对方 1000 伤害，自己受到 500 伤害）、
黑魔术师、昼夜的大火灾（给与对方 800 伤害）。对手场上有小天使（攻 600），基本分 6000。

手卡越少抽得越多，所以先把手卡用完：发动火球，召唤宝贝龙。八俣大蛇攻击小天使 2000，抽 5 张，宝贝龙直接攻击 1200，
主要阶段 2 再发动抽到的火球、火炎地狱、昼夜的大火灾 2300，加上开始的火球 500，合计 6000。 -/

def puzzle325 (lp : Nat) : State :=
  State.setup { monsters := [yamataDragon.toMonster], hand := [hinotama, babyDragon],
                deck := [petitAngel, hinotama, tremendousFire, darkMagician, ookazi] }
    { lp, monsters := [petitAngel.toMonster] }

theorem puzzle325_line :
    (puzzle325 6000).isLethal [.activate 0 none, .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass, .toMain2, .activate 1 none, .pass, .pass, .activate 1 none, .pass, .pass, .activate 2 none, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle325_wins : (puzzle325 6000).Wins := by win_search

theorem puzzle325_lp6001 : ¬ (puzzle325 6001).Wins := by no_win_search

/-- 手卡有 2 张的话只抽 3 张；手卡已经有 5 张的话，效果照样发动，不抽卡。必发的效果不能不发动。灵魂怪兽不能特殊召唤：
死者苏生不能以八俣大蛇为对象，活死人的呼声不能以冰结界的神精灵为对象 -/
theorem puzzle325_rules :
    ((puzzle325 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass]).map (fun s => (s.me.hand.map (·.name), s.me.deck.length, s.opp.lp)) =
      some (["火球", "宝贝龙", "小天使", "火球", "火炎地狱"], 2, 6000) ∧
    ((State.setup { monsters := [yamataDragon.toMonster],
                    hand := [petitAngel, darkMagician, babyDragon, petitAngel, cyberDragon], deck := [hinotama] }
        {}).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
        .pass]).map (fun s => (s.me.hand.length, s.me.deck.length, s.opp.lp)) = some (5, 1, 5400) ∧
    ((puzzle325 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .pass]).isSome = false ∧
    ((State.setup { hand := [monsterReborn], grave := [yamataDragon] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { spellTraps := [callOfTheHaunted.toSet], grave := [sacredSpiritOfTheIceBarrier] } {}).run
      [.activateSet 0 (some (.grave .mine 0))]).isSome = false := by
  decide +kernel

end YuGiOh.Puzzles
