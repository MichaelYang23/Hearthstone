import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 276～300

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 276：体力增强剂 超级Z

自己场上有黑魔术师（攻 2500）、精灵剑士（攻 1400）和元素英雄 电光侠（攻 1600）。对手场上有攻击表示的精灵剑士，
盖放着体力增强剂 超级Z（自己要受到 2000 以上的战斗伤害的伤害计算时才能发动：自己回复 4000 基本分），基本分 4100。

黑魔术师直接攻击的话对手先回复 4000。让黑魔术师攻击对手的精灵剑士（1100），另外两只直接攻击（1400 + 1600），
每次的伤害都不到 2000，一共 4100。 -/

def puzzle276 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, celticGuardian.toMonster, elementalHEROSparkman.toMonster] }
    { lp, monsters := [celticGuardian.toMonster], spellTraps := [nutrientZ.toSet] }

theorem puzzle276_line :
    (puzzle276 4100).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle276_wins : (puzzle276 4100).Wins := by win_search

theorem puzzle276_lp4101 : ¬ (puzzle276 4101).Wins := by no_win_search

/-- 黑魔术师直接攻击：对手先回复 4000，8000 + 4000 − 2500 = 9500；1400 的直接攻击不能发动。哪一方的回合都可以：
自己的羽翼侠（攻 1000）攻击青眼白龙要受到 2000 伤害，自己发动，8000 + 4000 − 2000 = 10000；
基本分只有 1000 也能发动（先回复，1000 + 4000 − 2000 = 3000） -/
theorem puzzle276_rules :
    ((State.setup { monsters := [darkMagician.toMonster] } { spellTraps := [nutrientZ.toSet] }).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.opp.grave.map Card.name)) = some (9500, ["体力增强剂 超级Z"]) ∧
    ((State.setup { monsters := [celticGuardian.toMonster] } { spellTraps := [nutrientZ.toSet] }).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass]).map
      (fun s => (s.step (.activateSet 0 none)).isSome) = some false ∧
    [((State.setup { lp := 1000, monsters := [elementalHEROAvian.toMonster], spellTraps := [nutrientZ.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
        [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .activateSet 0 none, .pass, .pass]).map (·.me.lp),
      ((State.setup { monsters := [elementalHEROAvian.toMonster], spellTraps := [nutrientZ.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
        [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .activateSet 0 none, .pass, .pass]).map (·.me.lp)] =
      [some 3000, some 10000] := by
  decide

/-! ## 残局 277：护卫防壁

自己场上有青眼白龙（攻 3000）和黑魔术师（攻 2500），盖放着强欲的赠物（对方从卡组抽 2 张卡）。对手场上没有怪兽，
盖放着护卫防壁（对方回合的战斗伤害计算时才能发动：那次战斗自己受到的战斗伤害变成 0，从卡组抽 1 张），
卡组是精灵剑士和元素英雄 黏土侠，基本分 5500。

直接攻击的话对手用护卫防壁挡住青眼白龙的 3000。先发动强欲的赠物让对手把卡组抽光，护卫防壁不能抽卡也就不能发动，
3000 + 2500 = 5500。 -/

def puzzle277 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster],
                spellTraps := [theGiftOfGreed.toSet] }
    { lp, spellTraps := [defenseDraw.toSet], deck := [celticGuardian, elementalHEROClayman] }

theorem puzzle277_line :
    (puzzle277 5500).isLethal [.activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle277_wins : (puzzle277 5500).Wins := by win_search

theorem puzzle277_lp5501 : ¬ (puzzle277 5501).Wins := by no_win_search

/-- 对手发动护卫防壁：不受伤害，抽 1 张；卡组抽光了的话不能发动；自己的回合自己不能发动；攻击守备表示的怪兽、
对手不受伤害的话也不能发动 -/
theorem puzzle277_rules :
    ((puzzle277 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activateSet 0 none, .pass,
      .pass]).map (fun s => (s.opp.lp, s.opp.hand.map Card.name, s.opp.deck.map Card.name, s.opp.grave.map Card.name)) =
      some (8000, ["精灵剑士"], ["元素英雄 黏土侠"], ["护卫防壁"]) ∧
    ((puzzle277 8000).run [.activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass]).map (fun s => ((s.step (.activateSet 0 none)).isSome, s.opp.hand.length)) = some (false, 2) ∧
    ((State.setup
        { monsters := [elementalHEROAvian.toMonster], spellTraps := [defenseDraw.toSet], deck := [celticGuardian] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map
      (fun s => (s.step (.activateSet 0 none)).isSome) = some false ∧
    ((State.setup { monsters := [darkMagician.toMonster] }
        { monsters := [elementalHEROClayman.toMonster .defense], spellTraps := [defenseDraw.toSet],
          deck := [celticGuardian] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass]).map
      (fun s => (s.step (.activateSet 0 none)).isSome) = some false := by
  decide

/-! ## 残局 278：半反击

自己场上有青眼白龙（攻 3000）和黑魔术师（攻 2500）。对手场上有攻击表示的精灵剑士（攻 1400），盖放着半反击
（自己场上的怪兽被攻击的伤害计算时，以那只怪兽为对象才能发动：攻击力直到回合结束时上升攻击怪兽的原本攻击力一半的
数值），基本分 2600。

黑魔术师攻击的话精灵剑士变成 1400 + 1250 = 2650，黑魔术师反而被破坏。青眼白龙攻击的话只到 1400 + 1500 = 2900，
精灵剑士被破坏（100），黑魔术师直接攻击 2500。 -/

def puzzle278 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster] }
    { lp, monsters := [celticGuardian.toMonster], spellTraps := [halfCounter.toSet] }

theorem puzzle278_line :
    (puzzle278 2600).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .activateSet 0 (some (.monster .opp 0)), .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle278_wins : (puzzle278 2600).Wins := by win_search

theorem puzzle278_lp2601 : ¬ (puzzle278 2601).Wins := by no_win_search

/-- 黑魔术师攻击：精灵剑士变成 2650，黑魔术师被破坏，自己受到 150，精灵剑士的攻击力到回合结束都是 2650。
只能以被攻击的那只为对象（攻击的是电光侠的话不能以精灵剑士、自己的怪兽为对象） -/
theorem puzzle278_rules :
    ((puzzle278 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
      .activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.me.lp, s.me.monsters.map (·.name), s.opp.monsters.map fun m => (m.name, s.atkOf .opp m))) =
      some (7850, ["青眼白龙"], [("精灵剑士", 2650)]) ∧
    ((State.setup { monsters := [darkMagician.toMonster] }
        { monsters := [celticGuardian.toMonster, elementalHEROSparkman.toMonster],
          spellTraps := [halfCounter.toSet] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass]).map
      (fun s => [0, 1].map (fun i => (s.step (.activateSet 0 (some (.monster .opp i)))).isSome) ++
        [(s.step (.activateSet 0 (some (.monster .mine 0)))).isSome]) = some [false, true, false] := by
  decide

/-! ## 残局 279：摩天楼

自己场上有元素英雄 电光侠（攻 1600）、元素英雄 羽翼侠（攻 1000）和元素英雄 爆热女郎（攻 1200），手卡是摩天楼
（场地魔法：「元素英雄」怪兽攻击攻击力比它高的怪兽的话，只在伤害计算时攻击力上升 1000：`Aura.clash`，
`State.clashMods`）。对手场上有攻击表示的黑魔术师（攻 2500）和精灵剑士（攻 1400），基本分 1900。

要比攻击对象的攻击力低才上升：电光侠攻击精灵剑士的话不上升（1600 > 1400）。发动摩天楼，电光侠攻击黑魔术师
（2600，100），爆热女郎攻击精灵剑士（2200，800），羽翼侠直接攻击（1000），一共 1900。 -/

def puzzle279 (lp : Nat) : State :=
  State.setup { monsters := [elementalHEROSparkman.toMonster, elementalHEROAvian.toMonster,
                  elementalHEROBurstinatrix.toMonster], hand := [skyscraper] }
    { lp, monsters := [darkMagician.toMonster, celticGuardian.toMonster] }

theorem puzzle279_line :
    (puzzle279 1900).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide

theorem puzzle279_wins : (puzzle279 1900).Wins := by win_search

theorem puzzle279_lp1901 : ¬ (puzzle279 1901).Wins := by no_win_search

/-- 宣言攻击时电光侠还是 1600，伤害计算前的窗口里（`AttackStep.damageCalc`）是 2600，结算完回到 1600；
攻击精灵剑士的话不上升；羽翼侠攻击黑魔术师是 2000，还是被破坏，自己受到 500。
暗黑都市也一样：命运英雄 扣杀人（攻 1200）攻击精灵剑士时是 2200 -/
theorem puzzle279_rules :
    ((puzzle279 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0)]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1600, 1000, 1200] ∧
    ((puzzle279 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass]).map (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) =
      some ([2600, 1000, 1200], [2500, 1400]) ∧
    ((puzzle279 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (·.name))) =
      some (7900, [1600, 1000, 1200], ["精灵剑士"]) ∧
    ((puzzle279 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 1), .pass,
      .pass]).map (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1600, 1000, 1200] ∧
    ((puzzle279 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass]).map (fun s => (s.me.lp, s.me.monsters.map (·.name))) =
      some (7500, ["元素英雄 电光侠", "元素英雄 爆热女郎"]) ∧
    ((State.setup { monsters := [destinyHERODunker.toMonster], spellTraps := [faceUp darkCity] }
        { monsters := [celticGuardian.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass,
          .pass]).map (fun s => s.me.monsters.map (s.atkOf .mine)) = some [2200] := by
  decide

/-! ## 残局 280：紫炎的霞城

自己场上有青眼白龙（攻 3000）、黑魔术师（攻 2500）和精灵剑士（攻 1400）。对手场上有表侧守备表示的六武众的侍从
（守 2000）和攻击表示的六武众的隐退者（攻 400），场地魔法紫炎的霞城（「六武众」怪兽被攻击的话，攻击的怪兽只在伤害计算时
攻击力下降 500），基本分 3000。

黑魔术师攻击六武众的侍从只有 2000，破坏不了；要用青眼白龙（2500）去破坏它，黑魔术师攻击六武众的隐退者（2000，1600），
精灵剑士直接攻击（1400），一共 3000。 -/

def puzzle280 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster, celticGuardian.toMonster] }
    { lp, monsters := [chamberlainOfTheSixSamurai.toMonster .defense, elderOfTheSixSamurai.toMonster],
      spellTraps := [faceUp shiensCastleOfMist] }

theorem puzzle280_line :
    (puzzle280 3000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle280_wins : (puzzle280 3000).Wins := by win_search

theorem puzzle280_lp3001 : ¬ (puzzle280 3001).Wins := by no_win_search

/-- 青眼白龙攻击六武众的侍从：伤害计算时 2500，被攻击的侍从的守备力不变；黑魔术师攻击它是 2000 对 2000，
谁都不被破坏；青眼白龙攻击六武众的隐退者给与 2100。攻击的是里侧守备表示的「六武众」怪兽也下降
（ygopro 在伤害计算之前已经把它翻开了，模型在伤害计算里才翻开） -/
theorem puzzle280_rules :
    ((puzzle280 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.defOf .opp))) =
      some ([2500, 2500, 1400], [2000, 0]) ∧
    ((puzzle280 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.monsters.map (·.name))) = some (8000, ["六武众的侍从", "六武众的隐退者"]) ∧
    ((puzzle280 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass]).map
      (fun s => s.opp.lp) = some 5900 ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster] }
        { monsters := [chamberlainOfTheSixSamurai.toMonster .faceDown], spellTraps := [faceUp shiensCastleOfMist] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [2500] := by
  decide

/-! ## 残局 281：异界空间-A地带

自己场上有外星人士兵（攻 1900）和精灵剑士（攻 1400），手卡是异界空间-A地带（场地魔法：对方怪兽和自己的「外星」怪兽战斗的话，
那只对方怪兽只在伤害计算时攻击力·守备力下降 300）。对手场上有表侧守备表示的元素英雄 黏土侠（守 2000），基本分 1400。

外星人士兵攻击黏土侠只有 1900，自己反而受到 100。发动异界空间-A地带，黏土侠的守备力变成 1700，被破坏，
精灵剑士直接攻击 1400。 -/

def puzzle281 (lp : Nat) : State :=
  State.setup { monsters := [alienShocktrooper.toMonster, celticGuardian.toMonster], hand := [otherworldTheAZone] }
    { lp, monsters := [elementalHEROClayman.toMonster .defense] }

theorem puzzle281_line :
    (puzzle281 1400).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle281_wins : (puzzle281 1400).Wins := by win_search

theorem puzzle281_lp1401 : ¬ (puzzle281 1401).Wins := by no_win_search

/-- 外星人士兵攻击黏土侠：伤害计算时黏土侠是攻 500、守 1700；精灵剑士攻击的话不变（守 2000）。
攻击力也下降：攻击基因狼人（攻 2000）时它是 1700；对手的异界空间-A地带不帮自己的外星人士兵，
攻击基因狼人的话外星人士兵被破坏，自己受到 100 -/
theorem puzzle281_rules :
    ((puzzle281 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass]).map (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map fun m => (s.atkOf .opp m,
        s.defOf .opp m))) = some ([1900, 1400], [(500, 1700)]) ∧
    ((puzzle281 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass]).map (fun s => s.opp.monsters.map (s.defOf .opp)) = some [2000] ∧
    ((State.setup { monsters := [alienShocktrooper.toMonster], spellTraps := [faceUp otherworldTheAZone] }
        { monsters := [geneWarpedWarwolf.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass,
          .pass]).map (fun s => s.opp.monsters.map (s.atkOf .opp)) = some [1700] ∧
    ((State.setup { monsters := [alienShocktrooper.toMonster] }
        { monsters := [geneWarpedWarwolf.toMonster], spellTraps := [faceUp otherworldTheAZone] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.monsters.length)) = some (7900, 0) := by
  decide

/-! ## 残局 282：亚马逊的斗志

自己场上有亚马逊圣战士（攻 1700，自己场上每有 1 只「亚马逊」怪兽上升 100：1900）和亚马逊格斗战士（攻 1500），
手卡是亚马逊的斗志（永续魔法：自己的「亚马逊」怪兽攻击攻击力比它高的怪兽的话，只在伤害计算时攻击力上升 1000）。
对手场上有攻击表示的黑魔术师（攻 2500），基本分 1900。

发动亚马逊的斗志，亚马逊圣战士攻击黑魔术师（2900，400），亚马逊格斗战士直接攻击（1500），一共 1900。
亚马逊格斗战士先攻击的话 2500 对 2500 同归于尽，亚马逊圣战士只剩 1800。 -/

def puzzle282 (lp : Nat) : State :=
  State.setup { monsters := [amazonessPaladin.toMonster, amazonessFighter.toMonster],
                hand := [amazonessFightingSpirit] }
    { lp, monsters := [darkMagician.toMonster] }

theorem puzzle282_line :
    (puzzle282 1900).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle282_wins : (puzzle282 1900).Wins := by win_search

theorem puzzle282_lp1901 : ¬ (puzzle282 1901).Wins := by no_win_search

/-- 亚马逊圣战士攻击黑魔术师：伤害计算时 2900；亚马逊格斗战士先攻击的话同归于尽，亚马逊圣战士只剩 1800；
对手的亚马逊的斗志不帮自己的「亚马逊」怪兽（还是 1900） -/
theorem puzzle282_rules :
    ((puzzle282 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass]).map (fun s => s.me.monsters.map (s.atkOf .mine)) = some [2900, 1500] ∧
    ((puzzle282 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, s.atkOf .mine m), s.opp.monsters.length)) =
      some ([("亚马逊圣战士", 1800)], 0) ∧
    ((State.setup { monsters := [amazonessPaladin.toMonster, amazonessFighter.toMonster] }
        { monsters := [darkMagician.toMonster], spellTraps := [faceUp amazonessFightingSpirit] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1900, 1500] := by
  decide

/-! ## 残局 283：陷阱干扰阵

自己场上有青眼白龙（攻 3000），盖放着援军（通常陷阱：1 只怪兽的攻击力直到回合结束时上升 500）。
对手场上有攻击表示的黑魔术师（攻 2500），盖放着陷阱干扰阵（反击陷阱：战斗阶段中，对方发动陷阱卡时，那个发动无效并破坏），
基本分 1000。

在战斗阶段发动援军会被陷阱干扰阵无效，青眼白龙攻击黑魔术师只有 500。主要阶段 1 发动援军，陷阱干扰阵不能响应，
青眼白龙 3500 攻击黑魔术师：1000。 -/

def puzzle283 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [reinforcements.toSet] }
    { lp, monsters := [darkMagician.toMonster], spellTraps := [trapJammer.toSet] }

theorem puzzle283_line :
    (puzzle283 1000).isLethal [.activateSet 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle283_wins : (puzzle283 1000).Wins := by win_search

theorem puzzle283_lp1001 : ¬ (puzzle283 1001).Wins := by no_win_search

/-- 战斗阶段发动援军：对手用陷阱干扰阵无效，青眼白龙还是 3000，两张卡都去了墓地；主要阶段 1 陷阱干扰阵不能发动；
战斗阶段发动的速攻魔法（突进）它也不能响应。王宫的陷落只无效对方的永续陷阱（活死人的呼声，不能无效援军），
魔力终了宣告只无效对方的永续魔法（和平使者，不能无效昼夜的大火灾） -/
theorem puzzle283_rules :
    ((puzzle283 8000).run [.toBattle, .pass, .pass, .activateSet 0 (some (.monster .mine 0)), .activateSet 0 none,
      .pass, .pass]).map (fun s => (s.me.monsters.map (s.atkOf .mine), s.me.grave.map (·.name),
        s.opp.grave.map (·.name))) = some ([3000], ["援军"], ["陷阱干扰阵"]) ∧
    ((puzzle283 8000).run [.activateSet 0 (some (.monster .mine 0)), .activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [rushRecklessly] }
        { spellTraps := [trapJammer.toSet] }).run [.toBattle, .pass, .pass, .activate 0 (some (.monster .mine 0)),
          .activateSet 0 none]).isSome = false ∧
    ((State.setup { grave := [darkMagician], spellTraps := [callOfTheHaunted.toSet] }
        { spellTraps := [royalSurrender.toSet] }).run [.activateSet 0 (some (.grave .mine 0)), .activateSet 0 none,
          .pass, .pass]).map (fun s => (s.me.monsters.length, s.me.grave.map (·.name))) =
      some (0, ["黑魔术师", "活死人的呼声"]) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [reinforcements.toSet] }
        { spellTraps := [royalSurrender.toSet] }).run [.activateSet 0 (some (.monster .mine 0)),
          .activateSet 0 none]).isSome = false ∧
    ((State.setup { hand := [messengerOfPeace, ookazi] } { spellTraps := [spellStoppingStatute.toSet] }).run
      [.activate 0 none, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.length, s.me.grave.map (·.name))) = some (0, ["和平使者"]) ∧
    ((State.setup { hand := [messengerOfPeace, ookazi] } { spellTraps := [spellStoppingStatute.toSet] }).run
      [.activate 1 none, .activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 284：羽翼之风对反击反击

自己手卡是昼夜的大火灾（给与对方 800 伤害），盖放着反击反击（反击陷阱：反击陷阱卡的发动无效并破坏）。
对手场上有表侧表示的元素英雄 羽翼侠，盖放着羽翼之风（反击陷阱：自己场上有表侧表示的「元素英雄 羽翼侠」时，
魔法·陷阱卡的发动无效并破坏），基本分 800。

发动昼夜的大火灾，对手连锁羽翼之风，自己再连锁反击反击：羽翼之风被无效，昼夜的大火灾给与 800。 -/

def puzzle284 (lp : Nat) : State :=
  State.setup { hand := [ookazi], spellTraps := [counterCounter.toSet] }
    { lp, monsters := [elementalHEROAvian.toMonster], spellTraps := [featherWind.toSet] }

theorem puzzle284_line :
    (puzzle284 800).isLethal [.activate 0 none, .activateSet 0 none, .activateSet 0 none, .pass, .pass] = true := by
  decide

theorem puzzle284_wins : (puzzle284 800).Wins := by win_search

theorem puzzle284_lp801 : ¬ (puzzle284 801).Wins := by no_win_search

/-- 羽翼侠里侧表示的话羽翼之风不能发动；不连锁反击反击的话昼夜的大火灾被无效；反击反击不能响应昼夜的大火灾
（不是反击陷阱）。铠甲破坏无效装备魔法（传说之剑，精灵剑士还是 1400），不能无效通常魔法 -/
theorem puzzle284_rules :
    ((State.setup { hand := [ookazi] }
        { monsters := [elementalHEROAvian.toMonster .faceDown], spellTraps := [featherWind.toSet] }).run
      [.activate 0 none, .activateSet 0 none]).isSome = false ∧
    ((puzzle284 8000).run [.activate 0 none, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.grave.map (·.name), s.opp.grave.map (·.name))) =
      some (8000, ["昼夜的大火灾"], ["羽翼之风"]) ∧
    ((puzzle284 8000).run [.activate 0 none, .pass, .activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [celticGuardian.toMonster], hand := [legendarySword, ookazi] }
        { spellTraps := [armorBreak.toSet] }).run [.activate 0 (some (.monster .mine 0)), .activateSet 0 none, .pass,
          .pass]).map (fun s => (s.me.monsters.map (s.atkOf .mine), s.me.grave.map (·.name))) =
      some ([1400], ["传说之剑"]) ∧
    ((State.setup { monsters := [celticGuardian.toMonster], hand := [legendarySword, ookazi] }
        { spellTraps := [armorBreak.toSet] }).run [.activate 1 none, .activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 285：威风堂堂对栗子球

自己场上有青眼白龙（攻 3000），盖放着威风堂堂（反击陷阱：战斗阶段中，对方发动怪兽的效果时，那个发动无效并破坏）。
对手场上没有怪兽，手卡有栗子球，基本分 3000。

青眼白龙直接攻击，伤害计算时对手丢弃栗子球，自己连锁威风堂堂：栗子球的效果无效，3000。
反击陷阱在伤害计算时也能发动（陷阱干扰阵除外）。 -/

def puzzle285 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [chivalry.toSet] } { lp, hand := [kuriboh] }

theorem puzzle285_line :
    (puzzle285 3000).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activate 0 none,
      .activateSet 0 none, .pass, .pass] = true := by
  decide

theorem puzzle285_wins : (puzzle285 3000).Wins := by win_search

theorem puzzle285_lp3001 : ¬ (puzzle285 3001).Wins := by no_win_search

/-- 不连锁威风堂堂的话栗子球挡下伤害；剑斗兽的战车（反击陷阱：自己场上有「剑斗兽」怪兽时，怪兽的效果的发动无效并破坏）
也能无效栗子球（剑斗兽 独眼斗直接攻击 1900），自己场上没有「剑斗兽」怪兽的话不能发动 -/
theorem puzzle285_rules :
    ((puzzle285 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activate 0 none,
      .pass, .pass]).map (fun s => s.opp.lp) = some 8000 ∧
    ((State.setup { monsters := [gladiatorBeastAndal.toMonster], spellTraps := [gladiatorBeastWarChariot.toSet] }
        { hand := [kuriboh] }).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activate 0 none,
          .activateSet 0 none, .pass, .pass]).map (fun s => s.opp.lp) = some 6100 ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [gladiatorBeastWarChariot.toSet] }
        { hand := [kuriboh] }).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activate 0 none,
          .activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 286：猛力反击

自己场上有青眼白龙（攻 3000）和燃烧拳击手 击后脑勺拳手（攻 800），盖放着猛力反击（反击陷阱：战斗阶段中，
自己场上有「燃烧拳击手」怪兽时，魔法·陷阱卡或者怪兽的效果发动时，那个发动无效并破坏）。
对手场上有攻击表示的黑魔术师（攻 2500），盖放着魔法筒，基本分 1300。

青眼白龙攻击黑魔术师，对手发动魔法筒，自己连锁猛力反击：500，击后脑勺拳手直接攻击 800。
击后脑勺拳手先攻击黑魔术师的话它被破坏，之后魔法筒就没有办法无效了。 -/

def puzzle286 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, battlinBoxerRabbitPuncher.toMonster],
                spellTraps := [joltCounter.toSet] }
    { lp, monsters := [darkMagician.toMonster], spellTraps := [magicCylinder.toSet] }

theorem puzzle286_line :
    (puzzle286 1300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none,
      .activateSet 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle286_wins : (puzzle286 1300).Wins := by win_search

theorem puzzle286_lp1301 : ¬ (puzzle286 1301).Wins := by no_win_search

/-- 击后脑勺拳手先攻击黑魔术师被破坏（自己受到 1700）之后，青眼白龙攻击时对手发动魔法筒，猛力反击不能发动，
自己再受到 3000。主要阶段 1 猛力反击不能发动；战斗阶段中自己发动的卡也会被它无效（突进） -/
theorem puzzle286_rules :
    ((puzzle286 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .activateSet 0 none, .activateSet 0 none]).isSome = false ∧
    ((puzzle286 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.monsters.length, s.opp.lp)) = some (3300, 1, 8000) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster, battlinBoxerRabbitPuncher.toMonster],
                    hand := [rushRecklessly], spellTraps := [joltCounter.toSet] } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster, battlinBoxerRabbitPuncher.toMonster],
                    hand := [rushRecklessly], spellTraps := [joltCounter.toSet] } {}).run
      [.toBattle, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .activateSet 0 none, .pass,
        .pass]).map (fun s => (s.me.monsters.map (s.atkOf .mine), s.me.grave.map (·.name))) =
      some ([3000, 800], ["猛力反击", "突进"]) := by
  decide

/-! ## 残局 287：暗黑灭绝切割

自己场上有黑魔术师（攻 2500）和恶魔召唤（攻 2500），手卡是暗黑灭绝切割（通常魔法：自己场上有暗属性怪兽 3 只以上的场合
才能发动，以场上 1 张表侧表示的卡为对象，把它除外）和碎块人（暗属性 4 星，攻 850）。
对手场上没有怪兽，有表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击宣言），基本分 5850。

只有 2 只暗属性怪兽，暗黑灭绝切割不能发动。先召唤碎块人（3 只），再把和平使者除外，三只直接攻击：5850。
不除外和平使者的话只有碎块人能攻击（850）。 -/

def puzzle287 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, summonedSkull.toMonster], hand := [darkMambele, blocker] }
    { lp, spellTraps := [faceUp messengerOfPeace] }

theorem puzzle287_line :
    (puzzle287 5850).isLethal [.summon 1 [], .pass, .pass, .activate 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle287_wins : (puzzle287 5850).Wins := by win_search

theorem puzzle287_lp5851 : ¬ (puzzle287 5851).Wins := by no_win_search

/-- 召唤之前只有 2 只暗属性怪兽，暗黑灭绝切割不能发动；把碎块人里侧守备表示盖放也不行（里侧表示的不算）；
对手场上的暗属性怪兽不算；和平使者在场上的话黑魔术师不能攻击宣言 -/
theorem puzzle287_rules :
    ((puzzle287 8000).run [.activate 0 (some (.spellTrap .opp 0))]).isSome = false ∧
    ((puzzle287 8000).run [.set 1 [], .activate 0 (some (.spellTrap .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [blocker.toMonster], hand := [darkMambele] }
        { monsters := [darkMagician.toMonster, summonedSkull.toMonster], spellTraps := [faceUp messengerOfPeace] }).run
      [.activate 0 (some (.spellTrap .opp 0))]).isSome = false ∧
    ((puzzle287 8000).run [.toBattle, .pass, .pass, .attack 0 none]).isSome = false := by
  decide

/-! ## 残局 288：精神同调波

自己场上有游击风筝（调整，4 星，攻 1600。从场上送去墓地的场合，给与对方 500 伤害）和格斗战士 阿提米特（3 星，攻 700），
额外卡组是废铁死亡恶魔（7 星同调怪兽，攻 2700），手卡是精神同调波（通常魔法：自己场上有同调怪兽的场合才能发动，
以对方场上 1 只怪兽为对象破坏）。对手场上有青眼白龙（攻 3000），基本分 3200。

同调召唤废铁死亡恶魔（游击风筝 500），精神同调波破坏青眼白龙，废铁死亡恶魔直接攻击 2700：3200。 -/

def puzzle288 (lp : Nat) : State :=
  State.setup { monsters := [guerillaKite.toMonster, battleWarrior.toMonster], hand := [synchBlastWave],
                extra := [scrapArchfiend] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle288_line :
    (puzzle288 3200).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
      .activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by
  decide

theorem puzzle288_wins : (puzzle288 3200).Wins := by win_search

theorem puzzle288_lp3201 : ¬ (puzzle288 3201).Wins := by no_win_search

/-- 同调召唤之前精神同调波不能发动；同调怪兽以外的怪兽（青眼白龙）不算，对手场上的同调怪兽也不算 -/
theorem puzzle288_rules :
    ((puzzle288 8000).run [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [synchBlastWave] }
        { monsters := [darkMagician.toMonster] }).run [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [synchBlastWave] }
        { monsters := [scrapArchfiend.toMonster] }).run [.activate 0 (some (.monster .opp 0))]).isSome = false := by
  decide

/-! ## 残局 289：永火防护罩

自己场上有永火弓手（攻 2000，自己没有手卡的话可以直接攻击），盖放着永火防护罩（反击陷阱：自己场上有表侧攻击表示的
「永火」怪兽、自己没有手卡的场合，对方发动魔法·陷阱卡、怪兽的效果时，那个发动无效并破坏），没有手卡。
对手场上有黑魔术师（攻 2500），盖放着魔法筒，基本分 2000。

永火弓手直接攻击，对手发动魔法筒，自己连锁永火防护罩：2000。 -/

def puzzle289 (lp : Nat) : State :=
  State.setup { monsters := [infernityArcher.toMonster], spellTraps := [infernityBarrier.toSet] }
    { lp, monsters := [darkMagician.toMonster], spellTraps := [magicCylinder.toSet] }

theorem puzzle289_line :
    (puzzle289 2000).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
      .activateSet 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle289_wins : (puzzle289 2000).Wins := by win_search

theorem puzzle289_lp2001 : ¬ (puzzle289 2001).Wins := by no_win_search

/-- 不连锁的话魔法筒给与自己 2000；永火弓手是守备表示的话（青眼白龙直接攻击）永火防护罩不能发动；
自己有手卡的话也不能；自己发动的卡（援军）它不能无效 -/
theorem puzzle289_rules :
    ((puzzle289 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.lp)) = some (6000, 8000) ∧
    ((State.setup { monsters := [infernityArcher.toMonster .defense, blueEyesWhiteDragon.toMonster],
                    spellTraps := [infernityBarrier.toSet] } { spellTraps := [magicCylinder.toSet] }).run
      [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [infernityArcher.toMonster, blueEyesWhiteDragon.toMonster], hand := [ookazi],
                    spellTraps := [infernityBarrier.toSet] } { spellTraps := [magicCylinder.toSet] }).run
      [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [infernityArcher.toMonster], spellTraps := [infernityBarrier.toSet,
                    reinforcements.toSet] } {}).run
      [.activateSet 1 (some (.monster .mine 0)), .pass, .activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 290：吊顶

自己场上有里侧守备表示的恶魔召唤（攻 2500），盖放着吊顶（通常陷阱：场上有怪兽 4 只以上的场合才能发动，
表侧表示的怪兽全部破坏），手卡是碎块人（4 星，攻 850）。对手场上有青眼白龙（攻 3000）和黑魔术师（攻 2500），基本分 2500。

场上只有 3 只怪兽。召唤碎块人（里侧表示的恶魔召唤也算）发动吊顶，破坏对手的两只（碎块人也被破坏），
再反转召唤恶魔召唤直接攻击：2500。先反转召唤的话恶魔召唤也被破坏。 -/

def puzzle290 (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster .faceDown], hand := [blocker],
                spellTraps := [needleCeiling.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster] }

theorem puzzle290_line :
    (puzzle290 2500).isLethal [.summon 0 [], .pass, .pass, .activateSet 0 none, .pass, .pass, .changePosition 0, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle290_wins : (puzzle290 2500).Wins := by win_search

theorem puzzle290_lp2501 : ¬ (puzzle290 2501).Wins := by no_win_search

/-- 只有 3 只怪兽的时候吊顶不能发动；先反转召唤恶魔召唤再召唤碎块人的话，吊顶把自己的两只也破坏；
把碎块人盖放也是 4 只，自己的两只都是里侧表示，留在场上 -/
theorem puzzle290_rules :
    ((puzzle290 8000).run [.activateSet 0 none]).isSome = false ∧
    ((puzzle290 8000).run [.changePosition 0, .pass, .pass, .summon 0 [], .pass, .pass, .activateSet 0 none, .pass,
      .pass]).map (fun s => (s.me.monsters.length, s.opp.monsters.length)) = some (0, 0) ∧
    ((puzzle290 8000).run [.set 0 [], .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.length)) = some (["恶魔召唤", "碎块人"], 0) := by
  decide

/-! ## 残局 291：黄金色的竹光

自己场上有黑魔术师（攻 2500），手卡是黄金色的竹光（通常魔法：自己场上有「竹光」装备魔法卡的场合才能发动，抽 2 张）
和折断的竹光（「竹光」装备魔法），卡组是 2 张昼夜的大火灾（给与对方 800 伤害）。对手场上有青眼白龙（攻 3000），
基本分 1600。

先把折断的竹光装备给黑魔术师，再发动黄金色的竹光抽 2 张，两张昼夜的大火灾：1600。 -/

def puzzle291 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [goldenBambooSword, brokenBambooSword],
                deck := [ookazi, ookazi] } { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle291_line :
    (puzzle291 1600).isLethal [.activate 1 (some (.monster .mine 0)), .pass, .pass, .activate 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass] = true := by
  decide

theorem puzzle291_wins : (puzzle291 1600).Wins := by win_search

theorem puzzle291_lp1601 : ¬ (puzzle291 1601).Wins := by no_win_search

/-- 没有装备魔法卡的时候黄金色的竹光不能发动；盖放着的折断的竹光不算（要表侧表示） -/
theorem puzzle291_rules :
    ((puzzle291 8000).run [.activate 0 none]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], hand := [goldenBambooSword],
                    spellTraps := [brokenBambooSword.toSet], deck := [ookazi, ookazi] } {}).run
      [.activate 0 none]).isSome = false := by
  decide

/-! ## 残局 292：银河旋风

自己场上有黑魔术师（攻 2500），手卡是银河旋风（通常魔法：以场上盖放的 1 张魔法·陷阱卡为对象破坏；
在墓地的场合，送去墓地的回合以外，把这张卡除外，以场上表侧表示的 1 张魔法·陷阱卡为对象破坏，每回合 1 次），
墓地里还有一张银河旋风。对手场上有表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击宣言）和盖放的魔法筒，
基本分 2500。

先把墓地里那张银河旋风除外，破坏和平使者；再从手卡发动另一张，破坏魔法筒，黑魔术师直接攻击：2500。
手卡的那张这回合送去墓地，墓地的效果这回合用不了。 -/

def puzzle292 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [galaxyCyclone], grave := [galaxyCyclone] }
    { lp, spellTraps := [faceUp messengerOfPeace, magicCylinder.toSet] }

theorem puzzle292_line :
    (puzzle292 2500).isLethal [.activateGrave 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle292_wins : (puzzle292 2500).Wins := by win_search

theorem puzzle292_lp2501 : ¬ (puzzle292 2501).Wins := by no_win_search

/-- 这回合送去墓地的银河旋风不能从墓地发动，一开始就在墓地的那张可以；墓地的效果不能以盖放的卡为对象；
每回合只能用 1 次 -/
theorem puzzle292_rules :
    ((puzzle292 8000).run [.activate 0 (some (.spellTrap .opp 1)), .pass, .pass,
      .activateGrave 1 (some (.spellTrap .opp 0))]).isSome = false ∧
    ((puzzle292 8000).run [.activate 0 (some (.spellTrap .opp 1)), .pass, .pass,
      .activateGrave 0 (some (.spellTrap .opp 0))]).isSome = true ∧
    ((puzzle292 8000).run [.activateGrave 0 (some (.spellTrap .opp 1))]).isSome = false ∧
    ((State.setup { grave := [galaxyCyclone, galaxyCyclone] }
        { spellTraps := [faceUp messengerOfPeace, faceUp messengerOfPeace] }).run
      [.activateGrave 0 (some (.spellTrap .opp 0)), .pass, .pass, .activateGrave 0 (some (.spellTrap .opp 0))]).isSome =
      false := by
  decide +kernel

/-! ## 残局 293：马头鬼

自己场上有马头鬼（4 星，攻 1700，不死族：自己主要阶段把墓地的这张卡除外，以自己墓地 1 只不死族怪兽为对象
特殊召唤），手卡是恶魔召唤（6 星，攻 2500），墓地里有僵尸男孩（不死族，攻 2000）。对手场上什么也没有，
基本分 4500。

解放马头鬼上级召唤恶魔召唤，马头鬼刚送去墓地就能除外（它没有「送去墓地的回合以外」的条件），
特殊召唤僵尸男孩：2500 + 2000。 -/

def puzzle293 (lp : Nat) : State :=
  State.setup { monsters := [mezuki.toMonster], hand := [summonedSkull], grave := [zombino] } { lp }

theorem puzzle293_line :
    (puzzle293 4500).isLethal [.summon 0 [0], .pass, .pass, .activateGrave 1 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide

theorem puzzle293_wins : (puzzle293 4500).Wins := by win_search

theorem puzzle293_lp4501 : ¬ (puzzle293 4501).Wins := by no_win_search

/-- 马头鬼只能特殊召唤不死族（黑魔术师不行），不能以除外的它自己为对象；墓地的效果只能在主要阶段发动 -/
theorem puzzle293_rules :
    ((State.setup { grave := [mezuki, darkMagician, zombino] } {}).run
      [.activateGrave 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { grave := [mezuki, darkMagician, zombino] } {}).run
      [.activateGrave 0 (some (.grave .mine 1))]).isSome = true ∧
    ((State.setup { grave := [mezuki] } {}).run [.activateGrave 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], grave := [mezuki, zombino] } {}).run
      [.toBattle, .pass, .pass, .activateGrave 0 (some (.grave .mine 0))]).isSome = false := by
  decide

/-! ## 残局 294：疾行再生

自己手卡是疾行机人 弹珠机卡丁车（4 星，攻 1800），墓地里有疾行再生（通常魔法；在墓地的场合，送去墓地的回合以外，
把这张卡除外，以自己墓地 1 只「疾行机人」怪兽为对象加入手卡）和疾行机人 竹马高跷（4 星，攻 1100：
通常召唤成功时可以从手卡特殊召唤 1 只 4 星以下的「疾行机人」；在墓地的场合，送去墓地的回合以外，
把这张卡除外，从卡组把 1 只风属性怪兽送去墓地），卡组是幻之狮鹫。对手场上什么也没有，基本分 2900。

把疾行再生除外，竹马高跷加入手卡；召唤竹马高跷，特殊召唤弹珠机卡丁车：1100 + 1800。 -/

def puzzle294 (lp : Nat) : State :=
  State.setup { hand := [speedroidPachingoKart], grave := [speedRecovery, speedroidHorseStilts],
                deck := [phantomGryphon] } { lp }

theorem puzzle294_line :
    (puzzle294 2900).isLethal [.activateGrave 0 (some (.grave .mine 0)), .pass, .pass, .summon 1 [], .trigger 0 none,
      .pass, .pass, .choose (some (.hand 0 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle294_wins : (puzzle294 2900).Wins := by win_search

theorem puzzle294_lp2901 : ¬ (puzzle294 2901).Wins := by no_win_search

/-- 竹马高跷的墓地效果把幻之狮鹫送去墓地，每回合 1 次；疾行再生不能以幻之狮鹫为对象；
这回合发动过的疾行再生不能从墓地发动 -/
theorem puzzle294_rules :
    ((puzzle294 8000).run [.activateGrave 1 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.grave.map (·.name), s.me.banished.map (·.name))) =
      some (["疾行再生", "幻之狮鹫"], ["疾行机人 竹马高跷"]) ∧
    ((State.setup { grave := [speedroidHorseStilts, speedroidHorseStilts], deck := [phantomGryphon, phantomGryphon] }
        {}).run [.activateGrave 0 none, .pass, .pass, .choose (some (.deck 0 false)), .activateGrave 0 none]).isSome =
      false ∧
    ((puzzle294 8000).run [.activateGrave 1 none, .pass, .pass, .choose (some (.deck 0 false)),
      .activateGrave 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { hand := [speedRecovery], grave := [speedroidHorseStilts, speedroidPachingoKart] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .activateGrave 1 (some (.grave .mine 0))]).isSome =
      false := by
  decide

/-! ## 残局 295：技能继承

自己场上有黑魔术师（攻 2500），墓地里有技能继承（通常陷阱；在墓地的场合，送去墓地的回合以外，
自己回合把这张卡除外，以自己场上 1 只怪兽为对象，攻击力上升 800）。对手场上什么也没有，墓地里也有技能继承、
银河旋风和马头鬼，基本分 3300。

黑魔术师直接攻击之后，在伤害步骤之前把墓地的技能继承除外：2500 + 800。墓地的效果算是二速，
战斗阶段也能用；对手墓地里的那三张在自己回合都用不了。 -/

def puzzle295 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], grave := [skillSuccessor] }
    { lp, grave := [skillSuccessor, galaxyCyclone, mezuki] }

theorem puzzle295_line :
    (puzzle295 3300).isLethal [.toBattle, .pass, .pass, .attack 0 none, .activateGrave 0 (some (.monster .mine 0)),
      .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle295_wins : (puzzle295 3300).Wins := by win_search

theorem puzzle295_lp3301 : ¬ (puzzle295 3301).Wins := by no_win_search

/-- 技能继承除外之后才连锁上去；不能以对手的怪兽为对象；对手回合以外对手不能用它；
墓地里的月华香和无声靴没有能加入手卡的卡，发动不了 -/
theorem puzzle295_rules :
    ((puzzle295 8000).run [.activateGrave 0 (some (.monster .mine 0))]).map
      (fun s => (s.chain.length, s.me.banished.map (·.name))) = some (1, ["技能继承"]) ∧
    ((State.setup { monsters := [darkMagician.toMonster], grave := [skillSuccessor] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.activateGrave 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster] }
        { monsters := [blueEyesWhiteDragon.toMonster], grave := [skillSuccessor] }).run
      [.toBattle, .pass, .activateGrave 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster] }
        { monsters := [blueEyesWhiteDragon.toMonster], grave := [skillSuccessor] }).run
      [.toBattle, .pass, .pass]).isSome = true ∧
    ((State.setup { hand := [ookazi], grave := [lunaLightPerfume] } {}).run
      [.activateGrave 0 none [0]]).isSome = false ∧
    ((State.setup { grave := [thePhantomKnightsOfSilentBoots] } {}).run [.activateGrave 0 none]).isSome = false := by
  decide

/-! ## 残局 296：黑项链

自己场上有黑魔术师（攻 2500），手卡是黑项链（装备魔法：装备怪兽的攻击力上升 500；这张卡从场上送去墓地时，
给与对方 500 伤害）和旋风。对手场上什么也没有，基本分 3500。

把黑项链装备给黑魔术师，直接攻击：3000；战斗阶段里再用旋风破坏自己的黑项链，它的效果诱发：500。
先破坏黑项链再攻击的话只有 500 + 2500。 -/

def puzzle296 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [blackPendant, mysticalSpaceTyphoon] } { lp }

theorem puzzle296_line :
    (puzzle296 3500).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .activate 0 (some (.spellTrap .mine 0)), .pass, .pass,
      .trigger 0 none, .pass, .pass] = true := by
  decide +kernel

theorem puzzle296_wins : (puzzle296 3500).Wins := by win_search

theorem puzzle296_lp3501 : ¬ (puzzle296 3501).Wins := by no_win_search

/-- 盖放的黑项链被破坏也诱发（不要求表侧表示）；发动被魔法干扰阵无效、破坏的黑项链不当作在场上的卡，
送去墓地也不诱发（差分测试找到的，ygopro 也是这样）；盖放的大日素材被破坏不诱发（要求表侧表示）；
盖放的古代的机械战车被破坏诱发 -/
theorem puzzle296_rules :
    ((State.setup { hand := [mysticalSpaceTyphoon], spellTraps := [blackPendant.toSet] } {}).run
      [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass]).map (·.pending.length) = some 1 ∧
    ((State.setup { monsters := [darkMagician.toMonster], hand := [blackPendant] }
        { spellTraps := [magicJammer.toSet], hand := [ookazi] }).run
      [.activate 0 (some (.monster .mine 0)), .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.pending.length, s.me.grave.map (·.name), s.opp.lp)) = some (0, ["黑项链"], 8000) ∧
    ((State.setup { hand := [mysticalSpaceTyphoon], spellTraps := [vylonMaterial.toSet] } {}).run
      [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass]).map (·.pending.length) = some 0 ∧
    ((State.setup { hand := [mysticalSpaceTyphoon], spellTraps := [ancientGearTank.toSet] } {}).run
      [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass]).map (·.opp.lp) =
      some 7400 := by
  decide +kernel

/-! ## 残局 297：风魔手里剑与古代的机械战车

自己场上有忍者头领 佐助（攻 1800，「忍者」）和古代的机械士兵（攻 1300，「古代的机械」），手卡是风魔手里剑
（「忍者」怪兽才能装备，攻击力上升 700；从场上送去墓地时给与对方 700 伤害）和古代的机械战车（「古代的机械」怪兽
才能装备，攻击力上升 600；被破坏送去墓地时给与对方 600 伤害）。对手场上有黑魔术师（攻 2500），基本分 2600。

风魔手里剑装备给佐助（2500），古代的机械战车装备给古代的机械士兵（1900）。佐助攻击黑魔术师，同归于尽，
装备的怪兽离场，风魔手里剑也送去墓地：700；古代的机械士兵直接攻击：1900。让古代的机械士兵去撞黑魔术师的话，
古代的机械战车被破坏也有 600，但黑魔术师还在，佐助只能再和它同归于尽：600 + 700。 -/

def puzzle297 (lp : Nat) : State :=
  State.setup { monsters := [ninjaGrandmasterSasuke.toMonster, ancientGearSoldier.toMonster],
                hand := [fuhmaShuriken, ancientGearTank] } { lp, monsters := [darkMagician.toMonster] }

theorem puzzle297_line :
    (puzzle297 2600).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle297_wins : (puzzle297 2600).Wins := by win_search

theorem puzzle297_lp2601 : ¬ (puzzle297 2601).Wins := by no_win_search

/-- 风魔手里剑不能装备古代的机械士兵，古代的机械战车不能装备佐助；同归于尽之后风魔手里剑和佐助一起送去墓地，
它的效果诱发 -/
theorem puzzle297_rules :
    ((puzzle297 8000).run [.activate 0 (some (.monster .mine 1))]).isSome = false ∧
    ((puzzle297 8000).run [.activate 1 (some (.monster .mine 0))]).isSome = false ∧
    ((puzzle297 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (fun s => (s.pending.length, s.me.grave.map (·.name))) =
      some (1, ["忍者头领 佐助", "风魔手里剑"]) := by
  decide

/-! ## 残局 298：魔术咒文书

自己场上有黑魔术师（攻 2500），基本分 8000，手卡是魔术咒文书（「黑魔术师」「黑魔术少女」才能装备，攻击力上升 700；
从场上送去墓地时自己回复 1000 基本分）、旋风和古之叶（自己基本分 9000 以上才能发动：支付 2000 基本分，抽 2 张），
卡组是 2 张昼夜的大火灾（给与对方 800 伤害）。对手场上什么也没有，基本分 4800。

魔术咒文书装备给黑魔术师，直接攻击：3200；然后用旋风破坏魔术咒文书，基本分回复到 9000；主要阶段 2 发动古之叶，
抽到的 2 张昼夜的大火灾：1600。先破坏魔术咒文书再攻击的话只有 2500 + 1600。 -/

def puzzle298 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [magicFormula, mysticalSpaceTyphoon, ancientLeaf],
                deck := [ookazi, ookazi] } { lp }

theorem puzzle298_line :
    (puzzle298 4800).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .activate 0 (some (.spellTrap .mine 0)), .pass, .pass,
      .trigger 0 none, .pass, .pass, .toMain2, .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass] = true := by
  decide +kernel

theorem puzzle298_wins : (puzzle298 4800).Wins := by win_search

theorem puzzle298_lp4801 : ¬ (puzzle298 4801).Wins := by no_win_search

/-- 基本分 8000 的时候古之叶不能发动；破坏魔术咒文书回复到 9000 之后可以；魔术咒文书不能装备古代的机械士兵 -/
theorem puzzle298_rules :
    ((puzzle298 8000).run [.activate 2 none]).isSome = false ∧
    ((puzzle298 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.hand.map (·.name))) = some (9000, ["古之叶"]) ∧
    ((puzzle298 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass, .activate 0 none]).isSome =
      true ∧
    ((State.setup { monsters := [ancientGearSoldier.toMonster], hand := [magicFormula] } {}).run
      [.activate 0 (some (.monster .mine 0))]).isSome = false := by
  decide +kernel

/-! ## 残局 299：苏生之魂与王宫的通告

自己场上有黑魔术师（攻 2500）和精灵剑士（攻 1400），手卡是旋风。对手场上有用苏生之魂（永续陷阱：以自己墓地
1 只通常怪兽为对象，守备表示特殊召唤；这张卡离场时那只怪兽破坏）特殊召唤的青眼白龙（守 2500）和表侧表示的
王宫的通告（其他的陷阱卡的效果全部无效），基本分 3900。

用旋风破坏苏生之魂：它被王宫的通告无效了，可是 ygopro 的脚本里没有活死人的呼声那样「被无效时不处理」的检查
（`Bond.always`），青眼白龙照样被破坏，两只怪兽直接攻击：3900。换成活死人的呼声的话青眼白龙留在场上；
破坏王宫的通告也没用。 -/

def puzzle299 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, celticGuardian.toMonster], hand := [mysticalSpaceTyphoon] }
    { lp, monsters := [{ blueEyesWhiteDragon.toMonster with id := 7, pos := .defense }],
      spellTraps := [{ faceUp soulResurrection with attached := some 7 }, faceUp royalDecree] }

theorem puzzle299_line :
    (puzzle299 3900).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle299_wins : (puzzle299 3900).Wins := by win_search

theorem puzzle299_lp3901 : ¬ (puzzle299 3901).Wins := by no_win_search

/-- 苏生之魂和青眼白龙一起进了墓地；被王宫的通告无效的活死人的呼声被破坏的话，它的怪兽留在场上；
苏生之魂守备表示特殊召唤 -/
theorem puzzle299_rules :
    ((puzzle299 8000).run [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map (·.name))) = some (0, ["苏生之魂", "青眼白龙"]) ∧
    ((State.setup { hand := [mysticalSpaceTyphoon] }
        { monsters := [{ blueEyesWhiteDragon.toMonster with id := 7 }],
          spellTraps := [{ faceUp callOfTheHaunted with attached := some 7 }, faceUp royalDecree] }).run
      [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map (·.name))) = some (1, ["活死人的呼声"]) ∧
    ((State.setup { spellTraps := [soulResurrection.toSet], grave := [blueEyesWhiteDragon] } {}).run
      [.activateSet 0 (some (.grave .mine 0)), .pass, .pass]).map (fun s => s.me.monsters.map (·.pos)) =
      some [.defense] := by
  decide +kernel

/-! ## 残局 300：再融合与契约履行

自己基本分 1700，手卡是再融合（装备魔法：支付 800 基本分，以自己墓地 1 只融合怪兽为对象特殊召唤，装备这张卡；
这张卡被破坏时装备怪兽除外）和契约履行（一样，仪式怪兽），墓地里有正规召唤过的电子双生龙（攻 2800，
能攻击 2 次）和混沌战士（攻 3000）。对手场上什么也没有，基本分 8600。

两张都发动，基本分剩 100：2800 × 2 + 3000。 -/

def puzzle300 (lp : Nat) : State :=
  State.setup { hand := [reFusion, fulfillmentOfTheContract], lp := 1700,
                grave := [{ cyberTwinDragon with proper := true }, { blackLusterSoldier5405694 with proper := true }] }
    { lp }

theorem puzzle300_line :
    (puzzle300 8600).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle300_wins : (puzzle300 8600).Wins := by win_search

theorem puzzle300_lp8601 : ¬ (puzzle300 8601).Wins := by no_win_search

/-- 契约履行不能以融合怪兽为对象，再融合不能以没有正规召唤过的融合怪兽为对象；再融合被破坏的话电子双生龙除外；
过早的埋葬只在被破坏时才破坏怪兽（`Bond.destroyed`）：被宇宙旋风除外的话黑魔术师留在场上，被旋风破坏的话
一起送去墓地 -/
theorem puzzle300_rules :
    ((puzzle300 8000).run [.activate 1 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { hand := [reFusion], grave := [cyberTwinDragon] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup
        { hand := [mysticalSpaceTyphoon], monsters := [{ cyberTwinDragon.toMonster with id := 7 }],
          spellTraps := [{ faceUp reFusion with attached := some 7 }] } {}).run
      [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.banished.map (·.name))) = some (0, ["电子双生龙"]) ∧
    ((State.setup
        { hand := [cosmicCyclone, mysticalSpaceTyphoon], monsters := [{ darkMagician.toMonster with id := 7 }],
          spellTraps := [{ faceUp prematureBurial with attached := some 7 }] } {}).run
      [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.banished.map (·.name))) = some (1, ["过早的埋葬"]) ∧
    ((State.setup
        { hand := [cosmicCyclone, mysticalSpaceTyphoon], monsters := [{ darkMagician.toMonster with id := 7 }],
          spellTraps := [{ faceUp prematureBurial with attached := some 7 }] } {}).run
      [.activate 1 (some (.spellTrap .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map (·.name))) = some (0, ["过早的埋葬", "黑魔术师", "旋风"]) := by
  decide +kernel

end YuGiOh.Puzzles
