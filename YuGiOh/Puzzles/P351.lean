import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 351～375

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 351：加速之光

手卡是精灵剑士（攻 1400）、加速之光（自己场上没有怪兽的场合，从卡组把 1 只 4 星以下的「光子」或「银河」怪兽特殊召唤；这张卡
发动的回合，自己不能通常召唤）和死者苏生，卡组里有光子粉碎者（4 星，攻 2000），墓地有黑魔术师（攻 2500）。对手场上什么也没有，
基本分 4500。

先发动加速之光，特殊召唤光子粉碎者，再用死者苏生：2000 + 2500 = 4500。先召唤精灵剑士、先用死者苏生的话都不能再发动加速之光。 -/

def puzzle351 (lp : Nat) : State :=
  State.setup { hand := [celticGuardian, accellight, monsterReborn], deck := [photonCrusher], grave := [darkMagician] }
    { lp }

theorem puzzle351_line :
    (puzzle351 4500).isLethal [.activate 1 none, .pass, .pass, .choose (some (.deck 0 false)),
      .activate 1 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle351_wins : (puzzle351 4500).Wins := by win_search

theorem puzzle351_lp4501 : ¬ (puzzle351 4501).Wins := by no_win_search

/-- 加速之光之后不能通常召唤，通常召唤之后不能发动加速之光；不能选 5 星以上的。银河远征：自己场上有 5 星以上的「光子」或「银河」
怪兽才能发动，从卡组特殊召唤 5 星以上的，守备表示。多样进化：检索「进化虫」或「进化龙」怪兽。缝合苏生：墓地没有「毛绒动物」或
「魔玩具」怪兽的话不能发动 -/
theorem puzzle351_rules :
    (let s := State.setup { hand := [celticGuardian, accellight], deck := [photonWyvern, photonCrusher] } {};
      (s.run [.activate 1 none, .pass, .pass, .choose (some (.deck 1 false)), .summon 0 []]).isSome = false ∧
      (s.run [.activate 1 none, .pass, .pass, .choose (some (.deck 0 false))]).isSome = false ∧
      (s.run [.summon 0 [], .pass, .pass, .activate 0 none]).isSome = false) ∧
    (let s := State.setup { monsters := [photonCaesar.toMonster], hand := [galaxyExpedition, galaxyExpedition],
                            deck := [photonCrusher, photonWyvern, photonCaesar] } {};
      let go := [Action.activate 0 none, .pass, .pass];
      (s.run (go ++ [.choose (some (.deck 1 true))])).map (fun s => s.me.monsters.map fun m => (m.name, m.pos)) =
        some [("光子帝王", .attack), ("光子翼龙", .defense)] ∧
      (s.run (go ++ [.choose (some (.deck 1 false))])).isSome = false ∧
      (s.run (go ++ [.choose (some (.deck 0 true))])).isSome = false ∧
      (s.run (go ++ [.choose (some (.deck 1 true)), .activate 0 none])).isSome = false) ∧
    ((State.setup { monsters := [photonCrusher.toMonster], hand := [galaxyExpedition], deck := [photonWyvern] } {}).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [evoDiversity], deck := [celticGuardian, evoltileOdonto] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map (fun s => s.me.hand.map (·.name)) =
      some ["进化虫·半甲齿龟"] ∧
    ((State.setup { hand := [sutureRebirth], grave := [celticGuardian] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false := by
  decide +kernel

/-! ## 残局 352：灵魂释放和无限恐龙

自己场上有红莲魔兽 塔·伊沙（攻击力·守备力是自己除外的卡的数量 × 400），手卡是无限恐龙（4 星；原本的攻击力变成自己除外的恐龙族
怪兽的数量 × 1000）和灵魂释放（双方墓地的卡最多 5 张除外），墓地有沟壑伶盗龙（恐龙族）和精灵剑士。对手场上什么也没有，基本分
1800。

把 2 张都除外，再通常召唤无限恐龙：2 × 400 + 1 × 1000 = 1800。 -/

def puzzle352 (lp : Nat) : State :=
  State.setup { monsters := [grenMajuDaEiza.toMonster], hand := [tyrannoInfinity, soulRelease],
                grave := [uraby, celticGuardian] } { lp }

theorem puzzle352_line :
    (puzzle352 1800).isLethal [.activate 1 (some (.graves [0, 1] [])), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle352_wins : (puzzle352 1800).Wins := by win_search

theorem puzzle352_lp1801 : ¬ (puzzle352 1801).Wins := by no_win_search

/-- 收缩把无限恐龙原本的攻击力变成一半之后，除外的恐龙族怪兽增加也不变，没有收缩的话跟着变。原始太阳 赫利俄斯：双方除外的怪兽
每有 1 只 100，魔法卡不算。失落守护者：只有原本的守备力按自己除外的岩石族怪兽的数量 × 700。枯鲽叶 替代鲽：对方墓地的卡每有 1 张
200。寄生体 壁虱：场上的衍生物每有 1 只 500 -/
theorem puzzle352_rules :
    (let s := State.setup { monsters := [tyrannoInfinity.toMonster], hand := [shrink, soulRelease],
                            grave := [uraby, uraby], banished := [uraby] } {};
      (s.run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 (some (.graves [0, 1] [])), .pass,
        .pass]).map (fun s => s.atksOf .mine) = some [500] ∧
      (s.run [.activate 1 (some (.graves [0, 1] [])), .pass, .pass]).map (fun s => s.atksOf .mine) = some [3000] ∧
      (s.run [.activate 1 (some (.graves [0, 1] [])), .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass,
        .pass]).map (fun s => s.atksOf .mine) = some [1500]) ∧
    ((State.setup { monsters := [heliosThePrimordialSun.toMonster, lostGuardian.toMonster, leafplacePlaice.toMonster,
                                 grenMajuDaEiza.toMonster],
                    hand := [soulRelease], grave := [giantSoldierOfStone, hinotama, uraby],
                    banished := [giantSoldierOfStone] }
        { grave := [darkMagician, hinotama], banished := [blueEyesWhiteDragon, hinotama] }).run
      [.activate 0 (some (.graves [0, 1] [0])), .pass, .pass]).map (fun s => (s.atksOf .mine, s.defsOf .mine)) =
      some ([400, 100, 200, 1200], [400, 1400, 200, 1200]) ∧
    ((State.setup { monsters := [parasiticTicky.toMonster], hand := [scapegoat] } {}).run
      [.activate 0 none, .pass, .pass]).map (fun s => (s.atksOf .mine).head?) = some (some 2000) := by
  decide +kernel

/-! ## 残局 353：先把自己的怪兽除外

自己场上有栗子球（攻 300）和盖放的亚空间物质传送装置（自己场上 1 只表侧表示怪兽除外，直到结束阶段），手卡是加速之光（自己场上没有
怪兽的场合才能发动；从卡组把 1 只 4 星以下的「光子」或「银河」怪兽特殊召唤）和死者苏生，卡组里有光子粉碎者（攻 2000），墓地有
黑魔术师（攻 2500）。对手场上什么也没有，基本分 4500。

先用亚空间物质传送装置把栗子球除外，自己场上就没有怪兽了，可以发动加速之光：2000 + 2500 = 4500。先用死者苏生的话场上有 2 只怪兽，
只能除外 1 只，加速之光再也发动不了。被除外的怪兽到结束阶段才回来，在建模的回合之外，所以模型里就是除外。 -/

def puzzle353 (lp : Nat) : State :=
  State.setup { monsters := [kuriboh.toMonster], hand := [accellight, monsterReborn], deck := [photonCrusher],
                grave := [darkMagician], spellTraps := [interdimensionalMatterTransporter.toSet] } { lp }

theorem puzzle353_line :
    (puzzle353 4500).isLethal [.activateSet 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle353_wins : (puzzle353 4500).Wins := by win_search

theorem puzzle353_lp4501 : ¬ (puzzle353 4501).Wins := by no_win_search

/-- 亚空间物质传送装置只能以自己场上表侧表示的怪兽为对象。深鲨（5 星）只有自己场上没有怪兽的时候可以不用解放作召唤；邪心英雄
地狱小魔只有自己场上没有怪兽的时候可以从手卡特殊召唤，只能攻击表示，所以两张里先出了一张，另一张就用不了自己的方法了 -/
theorem puzzle353_rules :
    (let s := State.setup { monsters := [kuriboh.toMonster, celticGuardian.toMonster .faceDown],
                            spellTraps := [interdimensionalMatterTransporter.toSet] }
        { monsters := [darkMagician.toMonster] };
      (s.run [.activateSet 0 (some (.monster .opp 0))]).isSome = false ∧
      (s.run [.activateSet 0 (some (.monster .mine 1))]).isSome = false ∧
      (s.run [.activateSet 0 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => (s.me.monsters.length, s.me.banished.map (·.name))) = some (1, ["栗子球"])) ∧
    (let s := State.setup { hand := [depthShark, evilHEROInfernalProdigy] } {};
      (s.run [.summon 0 [], .pass, .pass]).map (fun s => s.atksOf .mine) = some [1400] ∧
      (s.run [.summon 0 [], .pass, .pass, .proc 0 false []]).isSome = false ∧
      (s.run [.proc 1 false []]).map (fun s => s.atksOf .mine) = some [300] ∧
      (s.run [.proc 1 true []]).isSome = false ∧
      (s.run [.proc 1 false [], .pass, .pass, .summon 0 []]).isSome = false ∧
      (s.run [.proc 1 false [], .pass, .pass, .summon 0 [0], .pass, .pass]).map (fun s => s.atksOf .mine) =
        some [1400]) := by
  decide +kernel

/-! ## 残局 354：核成龙先上场

手卡是核成龙（攻 1900；只要在场上，双方都不能把光属性·暗属性怪兽特殊召唤）、死者苏生和兴奋剂（装备怪兽攻击力上升 700），墓地有
黑魔术师（暗属性，攻 2500）和火焰地狱犬（炎属性，攻 2100）。对手场上盖放着活死人的呼声，墓地有青眼白龙（光属性），基本分 4700。

先用死者苏生的话，对手发动活死人的呼声把青眼白龙特殊召唤出来挡住。先召唤核成龙，对手就不能特殊召唤青眼白龙，自己也只能苏生火焰地狱犬：
1900 + 2100 + 700 = 4700。核成龙「结束阶段不展示龙族怪兽或者送去核成兽的钢核就破坏」和兴奋剂「准备阶段攻击力下降 200」都在建模的
回合之外。 -/

def puzzle354 (lp : Nat) : State :=
  State.setup { hand := [koakiMeiruDrago, monsterReborn, stimPack], grave := [darkMagician, flameCerebrus] }
    { lp, spellTraps := [callOfTheHaunted.toSet], grave := [blueEyesWhiteDragon] }

theorem puzzle354_line :
    (puzzle354 4700).isLethal [.summon 0 [], .pass, .pass, .activate 0 (some (.grave .mine 1)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle354_wins : (puzzle354 4700).Wins := by win_search

theorem puzzle354_lp4701 : ¬ (puzzle354 4701).Wins := by no_win_search

/-- 核成龙在哪一边的场上都一样；里侧表示的不算。兴奋剂离场的话攻击力变回去 -/
theorem puzzle354_rules :
    (let s := State.setup { hand := [monsterReborn, monsterReborn], grave := [darkMagician, flameCerebrus] }
        { monsters := [koakiMeiruDrago.toMonster] };
      (s.run [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
      (s.run [.activate 0 (some (.grave .mine 1))]).isSome = true) ∧
    ((State.setup { hand := [monsterReborn], grave := [darkMagician] }
        { monsters := [koakiMeiruDrago.toMonster .faceDown] }).run
      [.activate 0 (some (.grave .mine 0))]).isSome = true ∧
    ((State.setup { monsters := [koakiMeiruDrago.toMonster], hand := [monsterReborn] }
        { spellTraps := [callOfTheHaunted.toSet], grave := [blueEyesWhiteDragon, flameCerebrus] }).run
      [.activate 0 (some (.grave .opp 1)), .activateSet 0 (some (.grave .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [koakiMeiruDrago.toMonster], hand := [monsterReborn] }
        { spellTraps := [callOfTheHaunted.toSet], grave := [blueEyesWhiteDragon, flameCerebrus] }).run
      [.activate 0 (some (.grave .opp 1)), .activateSet 0 (some (.grave .opp 1)), .pass, .pass]).map
      (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([1900], [2100]) ∧
    (let s := State.setup { monsters := [koakiMeiruDrago.toMonster], hand := [stimPack, mysticalSpaceTyphoon] } {};
      (s.run [.activate 0 (some (.monster .mine 0)), .pass, .pass]).map (fun s => s.atksOf .mine) = some [2600] ∧
      (s.run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 (some (.spellTrap .mine 0)), .pass,
        .pass]).map (fun s => s.atksOf .mine) = some [1900]) := by
  decide +kernel

/-! ## 残局 355：过去的影像

自己场上有魔机马达·Ω（攻 2800；1 回合 1 次，这张卡的攻击力直到结束阶段上升 1000）和盖放的过去的影像（自己场上有表侧表示的念动力族
怪兽的场合，对方场上 1 只怪兽除外，下次的准备阶段回到场上），手卡是被星杯所选中者（念动力族，攻 1600）。对手场上有青眼白龙，基本分
5400。

先召唤被星杯所选中者，过去的影像才能发动：2800 + 1000 + 1600 = 5400。 -/

def puzzle355 (lp : Nat) : State :=
  State.setup { monsters := [fiendishEngine.toMonster], hand := [chosenByTheWorldChalice],
                spellTraps := [pastImage.toSet] } { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle355_line :
    (puzzle355 5400).isLethal [.summon 0 [], .pass, .pass, .activateSet 0 (some (.monster .opp 0)), .pass, .pass,
      .ignite 0 [] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle355_wins : (puzzle355 5400).Wins := by win_search

theorem puzzle355_lp5401 : ¬ (puzzle355 5401).Wins := by no_win_search

/-- 没有表侧表示的念动力族怪兽的话，过去的影像不能发动；对象可以是里侧表示的怪兽。魔机马达·Ω 的攻击力 1 回合只能上升 1 次。
光道圣骑士 简只有攻击对方怪兽的伤害步骤内攻击力上升 300：攻击 2100 的怪兽打平 -/
theorem puzzle355_rules :
    ((puzzle355 8000).run [.activateSet 0 (some (.monster .opp 0))]).isSome = false ∧
    (let s := State.setup { monsters := [chosenByTheWorldChalice.toMonster .faceDown],
                            spellTraps := [pastImage.toSet] } { monsters := [kuriboh.toMonster] };
      (s.run [.activateSet 0 (some (.monster .opp 0))]).isSome = false) ∧
    ((State.setup { monsters := [chosenByTheWorldChalice.toMonster], spellTraps := [pastImage.toSet] }
        { monsters := [kuriboh.toMonster .faceDown] }).run
      [.activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map (fun s => s.opp.banished.map (·.name)) =
      some ["栗子球"] ∧
    ((puzzle355 8000).run [.ignite 0 [] none, .pass, .pass, .ignite 0 [] none]).isSome = false ∧
    ((State.setup { monsters := [jainLightswornPaladin.toMonster] } { monsters := [flameCerebrus.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.opp.lp)) = some (0, 0, 8000) := by
  decide +kernel

/-! ## 残局 356：废品弓手

自己场上有光神机-闪空（4 星，攻 1000），手卡是废品同调士（3 星调整，攻 1300），额外卡组有废品弓手（7 星，攻 2300；1 回合 1 次，对方
场上 1 只怪兽除外，结束阶段回到场上）。对手场上有青眼白龙，基本分 2300。

召唤废品同调士，和光神机-闪空同调召唤废品弓手，把青眼白龙除外，直接攻击。不同调召唤的话 1000 + 1300 = 2300 也够，可是青眼白龙挡着。 -/

def puzzle356 (lp : Nat) : State :=
  State.setup { monsters := [majesticMechSenku.toMonster], hand := [junkSynchron], extra := [junkArcher] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle356_line :
    (puzzle356 2300).isLethal [.summon 0 [], .pass, .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass,
      .ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle356_wins : (puzzle356 2300).Wins := by win_search

theorem puzzle356_lp2301 : ¬ (puzzle356 2301).Wins := by no_win_search

/-- 废品弓手的调整必须是废品同调士，效果 1 回合 1 次。破天荒之风（攻击力·守备力上升 1000，直到下次自己的准备阶段）只能给自己
的怪兽 -/
theorem puzzle356_rules :
    ((State.setup { monsters := [tuneWarrior.toMonster, celticGuardian.toMonster], extra := [junkArcher] } {}).run
      [.extraSummon 0 [0, 1] false]).isSome = false ∧
    ((State.setup { monsters := [junkSynchron.toMonster, celticGuardian.toMonster], extra := [junkArcher] } {}).run
      [.extraSummon 0 [0, 1] false]).isSome = true ∧
    ((State.setup { monsters := [junkArcher.toMonster] }
        { monsters := [kuriboh.toMonster, kuriboh.toMonster] }).run
      [.ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .ignite 0 [] (some (.monster .opp 0))]).isSome = false ∧
    (let s := State.setup { monsters := [celticGuardian.toMonster], hand := [blusteringWinds] }
        { monsters := [kuriboh.toMonster] };
      (s.run [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
      (s.run [.activate 0 (some (.monster .mine 0)), .pass, .pass]).map (fun s => (s.atksOf .mine, s.defsOf .mine)) =
        some ([2400], [2200])) := by
  decide +kernel

/-! ## 残局 357：先抽一张卡

自己场上有机界骑士 亚伯拉姆（攻 2000）和光神机-闪空（攻 1000；直接攻击给与对方战斗伤害时抽 1 张卡），手卡是灵子纠缠（对方场上 1 只
表侧表示怪兽除外，直到结束阶段；1 回合 1 张）。卡组最上面是突进（攻击力上升 700）。对手场上有青眼白龙，基本分 3700。

把青眼白龙除外之后，先用光神机-闪空攻击，抽到突进，再给机界骑士用：1000 + 2000 + 700 = 3700。先用机界骑士攻击的话，突进来不及用。 -/

def puzzle357 (lp : Nat) : State :=
  State.setup { monsters := [mekkKnightAvram.toMonster, majesticMechSenku.toMonster], hand := [spiritualEntanglement],
                deck := [rushRecklessly, celticGuardian] } { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle357_line :
    (puzzle357 3700).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)),
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle357_wins : (puzzle357 3700).Wins := by win_search

theorem puzzle357_lp3701 : ¬ (puzzle357 3701).Wins := by no_win_search

/-- 灵子纠缠 1 回合只能发动 1 张，只能以表侧表示的怪兽为对象。光神机-闪空和怪兽战斗给与战斗伤害的时候不抽卡。二重召唤师每回合第 1 次
不会被战斗破坏。墓地的太古的白石除外，墓地 1 只「青眼」怪兽加入手卡，1 回合 1 次 -/
theorem puzzle357_rules :
    (let s := State.setup { hand := [spiritualEntanglement, spiritualEntanglement] }
        { monsters := [kuriboh.toMonster, kuriboh.toMonster, kuriboh.toMonster .faceDown] };
      (s.run [.activate 0 (some (.monster .opp 0)), .pass, .pass, .activate 0 (some (.monster .opp 0))]).isSome =
        false ∧
      (s.run [.activate 0 (some (.monster .opp 2))]).isSome = false) ∧
    ((State.setup { monsters := [majesticMechSenku.toMonster], deck := [rushRecklessly] }
        { monsters := [kuriboh.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.hand.length, s.pending.length)) = some (7300, 0, 0) ∧
    ((State.setup { monsters := [darkMagician.toMonster, darkMagician.toMonster] }
        { monsters := [geminiSummoner.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
        .pass]).map (fun s => (s.opp.lp, s.opp.monsters.length)) = some (6000, 0) ∧
    ((State.setup { monsters := [darkMagician.toMonster] } { monsters := [geminiSummoner.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.opp.lp, s.opp.monsters.length)) = some (7000, 1) ∧
    ((State.setup { grave := [theWhiteStoneOfAncients, blueEyesWhiteDragon, darkMagician] } {}).run
      [.activateGrave 0 (some (.grave .mine 1))]).isSome = false ∧
    ((State.setup { grave := [theWhiteStoneOfAncients, blueEyesWhiteDragon] } {}).run
      [.activateGrave 0 (some (.grave .mine 0)), .pass, .pass]).map (fun s => s.me.hand.map (·.name)) =
      some ["青眼白龙"] ∧
    ((State.setup { grave := [theWhiteStoneOfAncients, theWhiteStoneOfAncients, blueEyesWhiteDragon,
                              blueEyesWhiteDragon] } {}).run
      [.activateGrave 0 (some (.grave .mine 1)), .pass, .pass, .activateGrave 0 (some (.grave .mine 0))]).isSome =
      false := by
  decide +kernel

/-! ## 残局 358：海龙神的加护

自己场上有狂怒龙虾（3 星水属性，攻 1700）和盖放的海龙神的加护（直到结束阶段，自己场上表侧表示的 3 星以下的水属性怪兽不会被战斗·
效果破坏），手卡是海皇的长枪兵（2 星水属性，攻 1400）。对手盖放了神圣防护罩 -反射镜力-，基本分 3100。

发动海龙神的加护之后再召唤海皇的长枪兵也行，之后上场的怪兽一样有保护；等对手发动神圣防护罩 -反射镜力- 时连锁发动也行。
1700 + 1400 = 3100。 -/

def puzzle358 (lp : Nat) : State :=
  State.setup { monsters := [madLobster.toMonster], hand := [atlanteanPikeman],
                spellTraps := [aegisOfTheOceanDragonLord.toSet] } { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle358_line :
    (puzzle358 3100).isLethal [.activateSet 0 none, .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .activateSet 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle358_wins : (puzzle358 3100).Wins := by win_search

theorem puzzle358_lp3101 : ¬ (puzzle358 3101).Wins := by no_win_search

/-- 海龙神的加护不管 4 星的水属性怪兽（冰结界的军师）。亚马逊童军（解放这张卡，这回合自己场上现在有的「亚马逊」怪兽不能成为怪兽的
效果的对象、不会被效果破坏）只给现在有的，要有另外的「亚马逊」怪兽才能发动。No.12 机甲忍者 红影（取除 1 个超量素材，这回合自己场上
表侧表示的「忍者」怪兽不会被战斗·效果破坏）也给之后上场的，1 回合 1 次。我我我防御（自己场上的怪兽这回合不会被战斗·效果破坏）要有
2 只「我我我」怪兽，里侧表示的怪兽也有保护 -/
theorem puzzle358_rules :
    (let s := State.setup { monsters := [madLobster.toMonster, strategistOfTheIceBarrier.toMonster],
                            spellTraps := [aegisOfTheOceanDragonLord.toSet] } { spellTraps := [mirrorForce.toSet] };
      (s.run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .activateSet 0 none, .pass,
        .pass]).map (fun s => s.me.monsters.map (·.name)) = some ["狂怒龙虾"] ∧
      (s.run [.activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
        .pass, .pass]).map (fun s => s.me.monsters.map (·.name)) = some ["狂怒龙虾"]) ∧
    (let s := State.setup { monsters := [amazonessScouts.toMonster, amazonessPaladin.toMonster],
                            hand := [amazonessFighter] } { spellTraps := [mirrorForce.toSet] };
      (s.run [.quick 0 none [0], .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
        .pass, .activateSet 0 none, .pass, .pass]).map (fun s => s.me.monsters.map (·.name)) =
        some ["亚马逊圣战士"]) ∧
    ((State.setup { monsters := [amazonessScouts.toMonster, celticGuardian.toMonster] } {}).run
      [.quick 0 none [0]]).isSome = false ∧
    (let s := State.setup { monsters := [{ number12CrimsonShadowArmorNinja.toMonster with
                                           xyzMats := [(earthArmorNinja, false), (earthArmorNinja, false)] }],
                            hand := [ninjaGrandmasterSasuke] } { spellTraps := [mirrorForce.toSet] };
      (s.run [.quick 0 none [0], .pass, .pass, .quick 0 none [0]]).isSome = false ∧
      (s.run [.quick 0 none [0], .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
        .pass, .activateSet 0 none, .pass, .pass]).map (fun s => s.me.monsters.map (·.name)) =
        some ["No.12 机甲忍者 红影", "忍者头领 佐助"]) ∧
    ((State.setup { monsters := [gagagaClerk.toMonster, celticGuardian.toMonster],
                    spellTraps := [gagagaguard.toSet] } {}).run [.activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [gagagaClerk.toMonster, gagagaClerk.toMonster, celticGuardian.toMonster .faceDown],
                    hand := [darkHole], spellTraps := [gagagaguard.toSet] } { monsters := [kuriboh.toMonster] }).run
      [.activateSet 0 none, .pass, .pass, .activate 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length)) = some (3, 0) := by
  decide +kernel

/-! ## 残局 359：暗之侯爵 彼列

自己场上有青眼白龙（攻 3000）和黑魔术师（攻 2500），手卡是收缩（1 只表侧表示怪兽原本的攻击力直到结束阶段变成一半）。对手场上有
暗之侯爵 彼列（攻 2800；自己场上的其他怪兽不能成为对方的攻击对象和魔法·陷阱卡的效果的对象）和栗子球（攻 300），基本分 3800。

栗子球不能攻击，也不能用收缩，先要用收缩把彼列变成 1400：3000 - 1400 = 1600，彼列离场之后黑魔术师攻击栗子球：2500 - 300 = 2200。 -/

def puzzle359 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster], hand := [shrink] }
    { lp, monsters := [belialMarquisOfDarkness.toMonster, kuriboh.toMonster] }

theorem puzzle359_line :
    (puzzle359 3800).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle359_wins : (puzzle359 3800).Wins := by win_search

theorem puzzle359_lp3801 : ¬ (puzzle359 3801).Wins := by no_win_search

/-- 不能以栗子球为对象发动收缩、攻击栗子球，可是怪兽的效果可以以它为对象（食人虫）；不取对象的地割破坏的是攻击力最低的栗子球。两只彼列
互相不保护（「暗之侯爵 彼列」以外）。幻变骚灵·延迟菲芬尼拉不保护别的系列的怪兽。冰结界的御庭番在场时，「冰结界」怪兽不能成为对方怪兽
的效果的对象，魔法卡可以 -/
theorem puzzle359_rules :
    ((puzzle359 8000).run [.activate 0 (some (.monster .opp 1))]).isSome = false ∧
    ((puzzle359 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1)]).isSome = false ∧
    ((State.setup { monsters := [manEaterBug.toMonster .faceDown] }
        { monsters := [belialMarquisOfDarkness.toMonster, kuriboh.toMonster] }).run
      [.changePosition 0, .trigger 0 (some (.monster .opp 1)), .pass, .pass]).map
      (fun s => s.opp.monsters.map (·.name)) = some ["暗之侯爵 彼列"] ∧
    ((State.setup { hand := [fissure] }
        { monsters := [belialMarquisOfDarkness.toMonster, kuriboh.toMonster] }).run
      [.activate 0 none, .pass, .pass]).map (fun s => s.opp.monsters.map (·.name)) = some ["暗之侯爵 彼列"] ∧
    (let s := State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [shrink] }
        { monsters := [belialMarquisOfDarkness.toMonster, belialMarquisOfDarkness.toMonster] };
      (s.run [.activate 0 (some (.monster .opp 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0)]).isSome =
        true) ∧
    (let s := State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [shrink] }
        { monsters := [altergeistFifinellag.toMonster, kuriboh.toMonster] };
      (s.run [.activate 0 (some (.monster .opp 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 1)]).isSome =
        true) ∧
    (let s := State.setup { monsters := [manEaterBug.toMonster .faceDown], hand := [shrink] }
        { monsters := [secretGuardsOfTheIceBarrier.toMonster, pilgrimOfTheIceBarrier.toMonster, kuriboh.toMonster] };
      (s.run [.changePosition 0, .trigger 0 (some (.monster .opp 0))]).isSome = false ∧
      (s.run [.changePosition 0, .trigger 0 (some (.monster .opp 1))]).isSome = false ∧
      (s.run [.changePosition 0, .trigger 0 (some (.monster .opp 2))]).isSome = true ∧
      (s.run [.activate 0 (some (.monster .opp 1))]).isSome = true) := by
  decide +kernel

/-! ## 残局 360：半封

自己场上有黑魔术师（攻 2500）、暗黑骑士 盖亚（攻 2300）和狂怒龙虾（攻 1700），手卡是半封（1 只表侧表示怪兽这回合不会被战斗破坏，
攻击力直到回合结束时变成一半）。对手场上有青眼白龙（攻 3000），基本分 2000。

半封之后青眼白龙的攻击力是 1500，不会被战斗破坏，3 只怪兽都能攻击它：1000 + 800 + 200 = 2000。 -/

def puzzle360 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, gaiaTheFierceKnight.toMonster, madLobster.toMonster],
                hand := [halfShut] } { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle360_line :
    (puzzle360 2000).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 2 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle360_wins : (puzzle360 2000).Wins := by win_search

theorem puzzle360_lp2001 : ¬ (puzzle360 2001).Wins := by no_win_search

/-- 半封不能以里侧表示的怪兽为对象，只挡战斗破坏，挡不住地割。极弱音（自己场上 1 只表侧表示怪兽这回合原本的攻击力变成 100，不会被
战斗·效果破坏）不能对同一只怪兽适用两次，黑洞也破坏不了它。机装天使 引擎天兵（取除 1 个超量素材，自己场上 1 只表侧攻击表示怪兽变成
守备表示，这回合不会被战斗·效果破坏）。对方怪兽攻击宣言时，墓地的幻兽 雷霆飞马除外，自己场上 1 只「幻兽」怪兽这回合不会被战斗破坏。
交换蛙在场时，双方的「青蛙」怪兽不会被战斗破坏；它的起动效果（解放 1 只怪兽，从卡组特殊召唤 1 只「青蛙」怪兽）没有次数限制 -/
theorem puzzle360_rules :
    (let s := State.setup { hand := [halfShut, halfShut, fissure] }
        { monsters := [kuriboh.toMonster .faceDown, blueEyesWhiteDragon.toMonster] };
      (s.run [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
      (s.run [.activate 0 (some (.monster .opp 1)), .pass, .pass, .activate 1 none, .pass, .pass]).map
        (fun s => s.opp.monsters.map (·.name)) = some ["栗子球"]) ∧
    (let s := State.setup { monsters := [darkMagician.toMonster, celticGuardian.toMonster],
                            hand := [pianissimo, pianissimo, darkHole] } { monsters := [kuriboh.toMonster] };
      (s.run [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
      (s.run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 (some (.monster .mine 0))]).isSome =
        false ∧
      (s.run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 (some (.monster .mine 1))]).isSome =
        true ∧
      (s.run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 1 none, .pass, .pass]).map
        (fun s => (s.atksOf .mine, s.opp.monsters.length)) = some ([100], 0)) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [darkHole] }
        { monsters := [{ mechquippedAngineer.toMonster with xyzMats := [(babyDragon, false)] },
                       celticGuardian.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .quick 0 (some (.monster .opp 1)) [0], .pass, .pass, .pass,
        .pass, .toMain2, .activate 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.opp.monsters.map (fun m => (m.name, m.pos)))) =
        some (8000, [("精灵剑士", .defense)]) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster] }
        { monsters := [phantomBeastWildHorn.toMonster], grave := [phantomBeastThunderPegasus] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateGrave 0 (some (.monster .opp 0)), .pass, .pass,
        .pass, .pass]).map (fun s => (s.opp.lp, s.opp.monsters.length, s.opp.banished.length)) =
      some (6700, 1, 1) ∧
    ((State.setup { monsters := [substitoad.toMonster, darkMagician.toMonster] }
        { monsters := [submarineFrog.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.opp.lp, s.opp.monsters.length)) = some (6700, 1) ∧
    ((State.setup { monsters := [substitoad.toMonster, kuriboh.toMonster], deck := [beelzeFrog, submarineFrog] } {}).run
      [.ignite 0 [1] none, .pass, .pass, .choose (some (.deck 0 false)), .ignite 0 [1] none, .pass, .pass,
        .choose (some (.deck 0 false))]).map (fun s => s.me.monsters.map (·.name)) =
      some ["交换蛙", "未知青蛙"] := by
  decide +kernel

/-! ## 残局 361：异次元龙

自己场上有黑魔术师（攻 2500）和双生精灵（攻 1900），手卡是雷击（对方场上的怪兽全部破坏）。对手场上有异次元龙（攻 1200；不会被不取对象
的魔法·陷阱卡的效果破坏，不会被和攻击力 1900 以下的怪兽的战斗破坏）和栗子球（攻 300），基本分 3200。

雷击只破坏栗子球。黑魔术师先攻击异次元龙（2500 - 1200 = 1300），再让双生精灵直接攻击：1300 + 1900 = 3200。双生精灵先攻击的话，
异次元龙不会被破坏。 -/

def puzzle361 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster], hand := [raigeki] }
    { lp, monsters := [differentDimensionDragon.toMonster, kuriboh.toMonster] }

theorem puzzle361_line :
    (puzzle361 3200).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle361_wins : (puzzle361 3200).Wins := by win_search

theorem puzzle361_lp3201 : ¬ (puzzle361 3201).Wins := by no_win_search

/-- 取对象的魔法卡（对死者的供奉）能破坏异次元龙。翡翠骑士（攻击表示时，自己场上攻击力 1200 以下的机械族怪兽不会被陷阱卡的效果破坏）
挡得住神圣防护罩 -反射镜力-，挡不住黑洞。武神器-道返守备表示时，其他的「武神器」怪兽不会被效果破坏，攻击表示时没有这个效果。樱姬
塔利亚：双方场上其他的植物族怪兽不会被效果破坏。森之圣兽 羊驼驯鹿攻击表示时，攻击表示的鸟兽族·昆虫族·植物族怪兽不会被战斗破坏；
守备表示时，守备表示的这些怪兽不会被效果破坏。永火守护者只有自己没有手卡时才不会被战斗·效果破坏 -/
theorem puzzle361_rules :
    ((puzzle361 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.opp.lp, s.opp.monsters.length)) = some (7300, 2) ∧
    ((State.setup { hand := [tributeToTheDoomed, kuriboh] } { monsters := [differentDimensionDragon.toMonster] }).run
      [.activate 0 (some (.monster .opp 0)) [0], .pass, .pass]).map (fun s => s.opp.monsters.length) = some 0 ∧
    (let s := State.setup { monsters := [jadeKnight.toMonster, celticGuardian.toMonster], hand := [darkHole] }
        { spellTraps := [mirrorForce.toSet] };
      (s.run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]).map
        (fun s => s.me.monsters.map (·.name)) = some ["翡翠骑士"] ∧
      (s.run [.activate 0 none, .pass, .pass]).map (fun s => s.me.monsters.length) = some 0) ∧
    ((State.setup { hand := [darkHole] }
        { monsters := [bujingiWarg.toMonster .defense, bujingiWolf.toMonster] }).run
      [.activate 0 none, .pass, .pass]).map (fun s => s.opp.monsters.map (·.name)) = some ["武神器-足"] ∧
    ((State.setup { hand := [darkHole] } { monsters := [bujingiWarg.toMonster, bujingiWolf.toMonster] }).run
      [.activate 0 none, .pass, .pass]).map (fun s => s.opp.monsters.map (·.name)) = some [] ∧
    ((State.setup { monsters := [angelTrumpeter.toMonster], hand := [darkHole] }
        { monsters := [talayaPrincessOfCherryBlossoms.toMonster, queenOfAutumnLeaves.toMonster] }).run
      [.activate 0 none, .pass, .pass]).map (fun s => (s.me.monsters.length, s.opp.monsters.map (·.name))) =
      some (1, ["红叶之女王"]) ∧
    (let s := fun p => State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [darkHole] }
        { monsters := [alpacaribouMysticalBeastOfTheForest.toMonster p, monstrousBird.toMonster p] };
      ((s .attack).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass]).map
        (fun s => (s.opp.lp, s.opp.monsters.length)) = some (7000, 2) ∧
      ((s .defense).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass]).map
        (fun s => (s.opp.lp, s.opp.monsters.length)) = some (8000, 1) ∧
      ((s .attack).run [.activate 0 none, .pass, .pass]).map (fun s => s.opp.monsters.length) = some 0 ∧
      ((s .defense).run [.activate 0 none, .pass, .pass]).map (fun s => s.opp.monsters.map (·.name)) =
        some ["巨大怪鸟"]) ∧
    ((State.setup { hand := [darkHole] } { monsters := [infernityGuardian.toMonster] }).run
      [.activate 0 none, .pass, .pass]).map (fun s => s.opp.monsters.length) = some 1 ∧
    ((State.setup { hand := [darkHole] } { monsters := [infernityGuardian.toMonster], hand := [kuriboh] }).run
      [.activate 0 none, .pass, .pass]).map (fun s => s.opp.monsters.length) = some 0 := by
  decide +kernel

/-! ## 残局 362：龙魔人 龙骑士之王

自己场上有龙魔人 龙骑士之王（攻 2400；对方不能把龙族怪兽作为效果的对象；1 回合 1 次，从手卡特殊召唤 1 只龙族怪兽），手卡是青眼白龙
和精灵剑士（攻 1400）。对手盖放了魔法筒（以攻击的怪兽为对象，攻击无效，给与对方那只怪兽的攻击力数值的伤害），基本分 5400。

魔法筒不能以龙族怪兽为对象，挡不住龙骑士之王和青眼白龙：2400 + 3000 = 5400。精灵剑士的攻击会被挡住。 -/

def puzzle362 (lp : Nat) : State :=
  State.setup { monsters := [kingDragun.toMonster], hand := [blueEyesWhiteDragon, celticGuardian] }
    { lp, spellTraps := [magicCylinder.toSet] }

theorem puzzle362_line :
    (puzzle362 5400).isLethal [.ignite 0 [] none, .pass, .pass, .choose (some (.hand 0 false)), .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle362_wins : (puzzle362 5400).Wins := by win_search

theorem puzzle362_lp5401 : ¬ (puzzle362 5401).Wins := by no_win_search

/-- 落穴以召唤的怪兽为对象，不能对龙族怪兽发动；奈落的落穴、毒蝎的陷阱、速攻稻草人不取对象，照样能发动。威风妖怪·狸不能成为对方的
效果的对象，不会被对方的效果破坏，自己的黑洞可以；毒蝎的陷阱破坏不了它，也就不给与伤害。超量遮护罩在场时，双方有超量素材的超量怪兽
谁都不能作为对象：机装天使 引擎天兵只有一个素材、场上没有别的攻击表示怪兽的话不能发动，有的话可以，取除素材之后也能以自己为对象。
神树的守护兽-牙王在自己的主要阶段 2 可以成为对方的效果的对象。阳炎兽 刻耳柏洛斯可以不用解放作召唤，原本的攻击力
变成 1000。没有「红莲魔」怪兽的话红莲守卫者不能发动 -/
theorem puzzle362_rules :
    (let s := fun t : Card => State.setup { monsters := [kingDragun.toMonster], hand := [lusterDragon] }
        { spellTraps := [t.toSet] };
      ((s trapHole).run [.summon 0 [], .pass, .activateSet 0 none]).isSome = false ∧
      ((s bottomlessTrapHole).run [.summon 0 [], .pass, .activateSet 0 none, .pass, .pass]).map
        (fun s => (s.me.monsters.length, s.me.banished.length)) = some (1, 1) ∧
      ((s sakuretsuArmor).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none]).isSome = false ∧
      ((s trapOfThePoisonousScorpion).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass,
        .pass]).map (fun s => (s.me.monsters.length, s.me.lp)) = some (0, 7700)) ∧
    ((State.setup { monsters := [kingDragun.toMonster] } { hand := [swiftScarecrow] }).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .activate 0 none, .pass, .pass]).map
      (fun s => (s.phase, s.opp.lp)) = some (.main2, 8000) ∧
    (let s := State.setup { hand := [majespecterRaccoonBunbuku, darkHole], deck := [majespecterCrowYata, kuriboh] }
        { spellTraps := [trapOfThePoisonousScorpion.toSet] };
      (s.run [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
        (fun s => s.me.hand.map (·.name)) = some ["黑洞", "威风妖怪·乌"] ∧
      (s.run [.summon 0 [], .pass, .pass, .pass, .activate 0 none, .pass, .pass]).map (fun s => s.me.monsters.length) =
        some 0 ∧
      (s.run [.summon 0 [], .pass, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
        .pass, .pass]).map (fun s => (s.me.monsters.length, s.me.lp)) = some (1, 8000)) ∧
    ((State.setup { hand := [majespecterCrowYata], deck := [kuriboh, majespecterCyclone] } {}).run
      [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
      (fun s => s.me.hand.map (·.name)) = some ["威风妖怪旋风"] ∧
    ((State.setup { hand := [shrink] } { monsters := [majespecterRaccoonBunbuku.toMonster] }).run
      [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
    (let s := fun ms => State.setup { hand := [shrink], spellTraps := [Puzzles.faceUp xyzVeil],
                                      monsters := [{ mechquippedAngineer.toMonster with xyzMats := ms }] } {};
      ((s [(babyDragon, false)]).run [.activate 0 (some (.monster .mine 0))]).isSome = false ∧
      ((s []).run [.activate 0 (some (.monster .mine 0))]).isSome = true ∧
      ((s [(babyDragon, false)]).run [.quick 0 (some (.monster .mine 0)) [0]]).isSome = false) ∧
    ((State.setup { spellTraps := [Puzzles.faceUp xyzVeil],
                    monsters := [{ mechquippedAngineer.toMonster with xyzMats := [(babyDragon, false)] },
                                 celticGuardian.toMonster] } {}).run
      [.quick 0 (some (.monster .mine 0)) [0], .pass, .pass]).map (fun s => s.me.monsters.map (·.pos)) =
      some [.defense, .attack] ∧
    (let s := State.setup { monsters := [leoTheKeeperOfTheSacredTree.toMonster], hand := [rushRecklessly] }
        { spellTraps := [shrink.toSet] };
      (s.run [.activate 0 (some (.monster .mine 0)), .activateSet 0 (some (.monster .mine 0))]).isSome = false ∧
      (s.run [.toBattle, .pass, .pass, .toMain2, .activate 0 (some (.monster .mine 0)),
        .activateSet 0 (some (.monster .mine 0))]).isSome = true) ∧
    ((State.setup { hand := [hazyFlameCerbereus] } {}).run [.summon 0 [], .pass, .pass]).map (·.atksOf .mine) =
      some [1000] ∧
    ((State.setup { hand := [darkHole] } { hand := [redGardna], monsters := [kuriboh.toMonster] }).run
      [.activate 0 none, .pass, .activate 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 363：黑魔术少女

自己场上有黑魔术师（攻 2500）和黑魔术少女（攻 2000；双方墓地的「黑魔术师」「黑混沌之魔术师」每有 1 只上升 300）。对手场上有恶魔召唤
（攻 2500），基本分 2300。

黑魔术师和恶魔召唤同归于尽，去了墓地的黑魔术师让黑魔术少女变成 2300，直接攻击正好打光。 -/

def puzzle363 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, darkMagicianGirl.toMonster] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle363_line :
    (puzzle363 2300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle363_wins : (puzzle363 2300).Wins := by win_search

theorem puzzle363_lp2301 : ¬ (puzzle363 2301).Wins := by no_win_search

/-- 双方的墓地都数，黑混沌之魔术师也数。禁忌的圣杯：效果被无效，只剩原本攻击力加 400。收缩之后照样数（原本的攻击力变成一半）；半封之后
（「攻击力变成一半」）墓地再增加也不变。新炎狱剑士：对方墓地 4 张以下 +600，8 张以上 −300，5～7 张不变；半封之后对方墓地变了也不变
（ygopro 里条件写在数值里）。炼金魔术师数自己墓地的魔法卡。女武神三女数对方除外的怪兽 -/
theorem puzzle363_rules :
    (let s := fun h => State.setup { monsters := [darkMagicianGirl.toMonster, darkMagician.toMonster], hand := h,
                                     grave := [darkMagician, magicianOfBlackChaos, kuriboh] }
        { grave := [darkMagician, geminiElf], monsters := [summonedSkull.toMonster] };
      ((s []).run [.toBattle, .pass, .pass]).map (·.atksOf .mine) = some [2900, 2500] ∧
      ((s []).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map (·.atksOf .mine) =
        some [3200] ∧
      ((s [forbiddenChalice]).run [.activate 0 (some (.monster .mine 0)), .pass, .pass]).map (·.atksOf .mine) =
        some [2400, 2500] ∧
      ((s [shrink]).run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
        .attack 1 (some 0), .pass, .pass, .pass, .pass]).map (·.atksOf .mine) = some [2200] ∧
      ((s [halfShut]).run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
        .attack 1 (some 0), .pass, .pass, .pass, .pass]).map (·.atksOf .mine) = some [1450]) ∧
    (let s := fun n h => State.setup { monsters := [neoFlamvellSabre.toMonster, darkMagician.toMonster], hand := h }
        { grave := List.replicate n geminiElf, monsters := [kuriboh.toMonster] };
      let hit := [Action.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass];
      ((s 3 []).run hit).map (·.atksOf .mine) = some [2100, 2500] ∧
      ((s 4 []).run hit).map (·.atksOf .mine) = some [1500, 2500] ∧
      ((s 7 []).run hit).map (·.atksOf .mine) = some [1200, 2500] ∧
      ((s 4 [halfShut]).run ([.activate 0 (some (.monster .mine 0)), .pass, .pass] ++ hit)).map (·.atksOf .mine) =
        some [1050, 2500] ∧
      ((s 7 [halfShut]).run ([.activate 0 (some (.monster .mine 0)), .pass, .pass] ++ hit)).map (·.atksOf .mine) =
        some [750, 2500]) ∧
    ((State.setup { monsters := [alchemicMagician.toMonster, valkyrieDritte.toMonster],
                    grave := [raigeki, stimPack, trapHole, kuriboh], hand := [monsterReborn] }
        { banished := [kuriboh, raigeki, geminiElf] }).run
      [.activate 0 (some (.grave .mine 3)), .pass, .pass]).map (·.atksOf .mine) = some [2100, 1400, 300] := by
  decide +kernel

/-! ## 残局 364：强者的苦痛和联合军

自己场上有精灵剑士（战士族，攻 1400）和双生精灵（魔法师族，攻 1900），手卡是强者的苦痛（对方场上的怪兽攻击力下降自己的等级 × 100）和
联合军（自己场上的战士族怪兽攻击力上升自己场上的战士族·魔法师族怪兽的数量 × 200）。对手场上有恶魔召唤（6 星，攻 2500），基本分 1600。

恶魔召唤变成 1900，双生精灵和它同归于尽；自己场上只剩精灵剑士，联合军的上升从 400 变成 200，直接攻击 1600。 -/

def puzzle364 (lp : Nat) : State :=
  State.setup { monsters := [celticGuardian.toMonster, geminiElf.toMonster], hand := [burdenOfTheMighty, theAForces] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle364_line :
    (puzzle364 1600).isLethal [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle364_wins : (puzzle364 1600).Wins := by win_search

theorem puzzle364_lp1601 : ¬ (puzzle364 1601).Wins := by no_win_search

/-- 强者的苦痛只影响对方的怪兽，没有等级的超量怪兽不变。两张强者的苦痛叠加。联合军只影响战士族，里侧表示的不数。光角幻兔影响双方场上的
怪兽（也包括它自己），超量怪兽按阶级算，攻击力·守备力都下降，最低是 0。剑窖：双方的「剑士」怪兽攻击力上升、守备力下降自己的等级 × 100。
湿地草原：2 星以下、水属性、水族三个都满足的才上升 -/
theorem puzzle364_rules :
    (let s := fun h => State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := h }
        { monsters := [blueEyesWhiteDragon.toMonster, gemKnightPearl.toMonster, kuriboh.toMonster] };
      ((s [burdenOfTheMighty]).run [.activate 0 none, .pass, .pass]).map
        (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([3000], [2200, 2600, 200]) ∧
      ((s [burdenOfTheMighty, burdenOfTheMighty]).run [.activate 0 none, .pass, .pass, .activate 0 none, .pass,
        .pass]).map (·.atksOf .opp) = some [1400, 2600, 100] ∧
      ((s [alLumiraj]).run [.summon 0 [], .pass, .pass]).map (fun s => (s.atksOf .mine, s.atksOf .opp, s.defsOf .opp)) =
        some ([600, 700], [600, 1400, 0], [100, 700, 0])) ∧
    ((State.setup { monsters := [celticGuardian.toMonster, geminiElf.toMonster, kuriboh.toMonster,
                      celticGuardian.toMonster .faceDown], hand := [theAForces] }
        { monsters := [celticGuardian.toMonster] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => ((s.atksOf .mine).take 3, s.atksOf .opp)) = some ([1800, 1900, 300], [1400]) ∧
    ((State.setup { monsters := [xXSaberHyunlei.toMonster, celticGuardian.toMonster], hand := [saberVault] }
        { monsters := [xSaberAnuPiranha.toMonster .defense] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.atksOf .mine, s.defsOf .mine, s.atksOf .opp, s.defsOf .opp)) =
      some ([2900, 1400], [700, 1200], [2200], [700]) ∧
    ((State.setup { monsters := [waterSpirit.toMonster, aquaSnake.toMonster, kuriboh.toMonster], hand := [wetlands] }
        { monsters := [changeSlime.toMonster] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([1600, 1050, 300], [1600]) := by
  decide +kernel

/-! ## 残局 365：一族的团结

自己场上有电控独眼巨人（兽战士族，攻 1400；自己没有手卡的场合上升 1000），手卡是一族的团结（自己墓地的怪兽原本的种族都相同的场合，
自己场上的那个种族的怪兽攻击力上升 800）和双生精灵（攻 1900），墓地有电控独眼巨人和雷击。对手场上有青眼白龙（攻 3000），基本分 2100。

发动一族的团结，召唤双生精灵：手卡用完了，电控独眼巨人变成 3200，战斗破坏青眼白龙（200），双生精灵直接攻击 1900。 -/

def puzzle365 (lp : Nat) : State :=
  State.setup { monsters := [cyberneticCyclopean.toMonster], hand := [solidarity, geminiElf],
                grave := [cyberneticCyclopean, raigeki] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle365_line :
    (puzzle365 2100).isLethal [.activate 0 none, .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle365_wins : (puzzle365 2100).Wins := by win_search

theorem puzzle365_lp2101 : ¬ (puzzle365 2101).Wins := by no_win_search

/-- 一族的团结：自己的墓地没有怪兽、有两个种族的话没有上升，对方的怪兽不上升。半封之后条件才满足的话不上升（对象是谁写在
`SetTarget` 里，编号不变）。底比斯的梦魇：手卡和魔法与陷阱区（盖放的也算）都没有卡才上升。魔轰神 乌尔史特斯：手卡 2 张以下时
自己的「魔轰神」怪兽上升 400；半封的时候手卡有 3 张，之后变成 2 张的话照样上升（ygopro 里条件是 `SetCondition`，满足时编号是新的） -/
theorem puzzle365_rules :
    (let s := fun g => State.setup { monsters := [geminiElf.toMonster, celticGuardian.toMonster],
                                     hand := [solidarity], grave := g } { monsters := [geminiElf.toMonster] };
      let go := [Action.activate 0 none, .pass, .pass];
      ((s [raigeki]).run go).map (·.atksOf .mine) = some [1900, 1400] ∧
      ((s [darkMagician]).run go).map (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([2700, 1400], [1900]) ∧
      ((s [darkMagician, kuriboh]).run go).map (·.atksOf .mine) = some [1900, 1400]) ∧
    ((State.setup { monsters := [geminiElf.toMonster, darkMagician.toMonster, geminiElf.toMonster],
                    hand := [solidarity, halfShut] } { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.activate 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
        .attack 1 (some 0), .pass, .pass, .pass, .pass]).map (·.atksOf .mine) = some [950, 2700] ∧
    (let s := fun h sp => State.setup { monsters := [thebanNightmare.toMonster], hand := h, spellTraps := sp } {};
      ((s [] []).run [.toBattle, .pass, .pass]).map (·.atksOf .mine) = some [3000] ∧
      ((s [kuriboh] []).run [.toBattle, .pass, .pass]).map (·.atksOf .mine) = some [1500] ∧
      ((s [] [trapHole.toSet]).run [.toBattle, .pass, .pass]).map (·.atksOf .mine) = some [1500] ∧
      ((s [burdenOfTheMighty] []).run [.activate 0 none, .pass, .pass]).map (·.atksOf .mine) = some [1500]) ∧
    (let s := fun h => State.setup { monsters := [fabledUrustos.toMonster, fabledValkyrus.toMonster,
                                       celticGuardian.toMonster], hand := h } {};
      ((s [halfShut, kuriboh]).run [.toBattle, .pass, .pass]).map (·.atksOf .mine) = some [1900, 3300, 1400] ∧
      ((s [kuriboh, kuriboh, kuriboh]).run [.toBattle, .pass, .pass]).map (·.atksOf .mine) =
        some [1500, 2900, 1400] ∧
      ((s [halfShut, burdenOfTheMighty, kuriboh, kuriboh]).run [.activate 0 (some (.monster .mine 1)), .pass, .pass,
        .activate 0 none, .pass, .pass]).map (·.atksOf .mine) = some [1900, 1850, 1400]) := by
  decide +kernel

/-! ## 残局 366：地狱联盟和守护神之矛

自己场上有 2 只双生精灵（攻 1900），墓地有 1 只，手卡是地狱联盟（场上每有 1 只其他的同名怪兽，装备怪兽攻击力上升 800）和守护神之矛
（双方墓地每有 1 张同名卡，装备怪兽攻击力上升 900）。对手场上有青眼白龙（攻 3000），基本分 2500。

两张都装备给同一只：1900 + 800 + 900 = 3600，战斗破坏青眼白龙（600），另一只直接攻击 1900。 -/

def puzzle366 (lp : Nat) : State :=
  State.setup { monsters := [geminiElf.toMonster, geminiElf.toMonster], hand := [chthonianAlliance, phalanxPike],
                grave := [geminiElf] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle366_line :
    (puzzle366 2500).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle366_wins : (puzzle366 2500).Wins := by win_search

theorem puzzle366_lp2501 : ¬ (puzzle366 2501).Wins := by no_win_search

/-- 两张装备卡：对方场上、对方墓地的同名怪兽也数，里侧表示的不数。水之合唱：场上有同名怪兽的话那些怪兽攻击力·守备力上升 500，
没有同名的不上升，对方的怪兽也上升。鹰身女妖的宠物龙：双方场上的「鹰身女郎」每有 1 只攻击力·守备力上升 300。先史遗产-金字塔眼板：
自己的「先史遗产」怪兽上升 800 -/
theorem puzzle366_rules :
    ((State.setup { monsters := [geminiElf.toMonster, geminiElf.toMonster .faceDown],
                    hand := [chthonianAlliance, phalanxPike] }
        { monsters := [geminiElf.toMonster], grave := [geminiElf, geminiElf, kuriboh] }).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => ((s.atksOf .mine).take 1, s.atksOf .opp)) = some ([4500], [1900]) ∧
    ((State.setup { monsters := [geminiElf.toMonster, celticGuardian.toMonster], spellTraps := [aquaChorus.toSet] }
        { monsters := [geminiElf.toMonster .defense, kuriboh.toMonster] }).run
      [.activateSet 0 none, .pass, .pass]).map (fun s => (s.atksOf .mine, s.atksOf .opp, s.defsOf .opp)) =
      some ([2400, 1400], [2400, 300], [1400, 200]) ∧
    ((State.setup { monsters := [harpiesPetDragon.toMonster, harpieLady.toMonster] }
        { monsters := [harpieLady.toMonster, harpieLady.toMonster .faceDown] }).run [.toBattle, .pass, .pass]).map
      (fun s => (s.atksOf .mine, s.defsOf .mine)) = some ([2600, 1300], [3100, 1400]) ∧
    ((State.setup { monsters := [chronomalyMoai.toMonster, geminiElf.toMonster], hand := [chronomalyPyramidEyeTablet] }
        { monsters := [chronomalyMoai.toMonster] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([2600, 1900], [1800]) := by
  decide +kernel

/-! ## 残局 367：真六武众-阴鬼

手卡是真六武众-阴鬼（攻 200；召唤成功时可以从手卡特殊召唤 1 只 4 星以下的「六武众」怪兽；自己场上有别的卡名的「六武众」怪兽的场合
攻击力上升 1500）和六武众的侍从（攻 200）。对手场上有精灵剑士（攻 1400），基本分 500。

召唤真六武众-阴鬼，特殊召唤六武众的侍从：阴鬼变成 1700，战斗破坏精灵剑士（300），侍从直接攻击 200。 -/

def puzzle367 (lp : Nat) : State :=
  State.setup { hand := [legendarySixSamuraiKageki, chamberlainOfTheSixSamurai] }
    { lp, monsters := [celticGuardian.toMonster] }

theorem puzzle367_line :
    (puzzle367 500).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)), .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] =
      true := by
  decide +kernel

theorem puzzle367_wins : (puzzle367 500).Wins := by win_search

theorem puzzle367_lp501 : ¬ (puzzle367 501).Wins := by no_win_search

/-- 同名的真六武众-阴鬼不算「卡名不同的」。给自己的上升在「攻击力变成一半」之前算：半封之后不管之前有没有别的「六武众」
怪兽都不再上升。
海皇的突击兵：自己场上有别的鱼族·海龙族·水族怪兽。炎狱魔术师：有「正义盟军」怪兽。起动士兵 死亡旋转者：有「零件」怪兽。光子剑齿虎：
没有别的同名怪兽的话下降 800，召唤成功时可以检索 1 张 -/
theorem puzzle367_rules :
    (let s := fun ms h => State.setup { monsters := ms, hand := h } {};
      let cut := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass];
      ((s [legendarySixSamuraiKageki.toMonster, legendarySixSamuraiKageki.toMonster] []).run
        [.toBattle, .pass, .pass]).map (·.atksOf .mine) = some [200, 200] ∧
      ((s [legendarySixSamuraiKageki.toMonster] [halfShut, chamberlainOfTheSixSamurai]).run
        (cut ++ [.summon 0 [], .pass, .pass])).map (·.atksOf .mine) = some [100, 200] ∧
      ((s [legendarySixSamuraiKageki.toMonster, chamberlainOfTheSixSamurai.toMonster] [halfShut]).run cut).map
        (·.atksOf .mine) = some [850, 200] ∧
      ((s [atlanteanAttackSquad.toMonster] [atlanteanAttackSquad]).run [.summon 0 [], .pass, .pass]).map
        (·.atksOf .mine) = some [2200, 2200] ∧
      ((s [atlanteanAttackSquad.toMonster, flamvellMagician.toMonster, bootUpSoldierDreadDynamo.toMonster] []).run
        [.toBattle, .pass, .pass]).map (·.atksOf .mine) = some [1400, 1400, 0] ∧
      ((s [flamvellMagician.toMonster, bootUpSoldierDreadDynamo.toMonster, allyOfJusticeCycleReader.toMonster]
        [greenGadget]).run [.summon 0 [], .pass, .pass]).map (·.atksOf .mine) = some [1800, 2000, 1000, 1400]) ∧
    (let s := State.setup { hand := [photonSabreTiger, photonSabreTiger], deck := [kuriboh, photonSabreTiger] } {};
      (s.run [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
        (fun s => (s.atksOf .mine, s.me.hand.length)) = some ([1200], 2)) ∧
    ((State.setup { monsters := [photonSabreTiger.toMonster, photonSabreTiger.toMonster] }
        { monsters := [photonSabreTiger.toMonster] }).run [.toBattle, .pass, .pass]).map
      (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([2000, 2000], [1200]) := by
  decide +kernel

/-! ## 残局 368：小丑王

自己场上有小丑王（攻 0；场上没有别的怪兽的场合，双方的魔法与陷阱区每有 1 张卡攻击力上升 1000），手卡是雷击、黑项链（装备怪兽攻击力
上升 500）和强者的苦痛。对手场上有青眼白龙和 1 张盖放的落穴，基本分 3500。

雷击破坏青眼白龙，再把黑项链和强者的苦痛都放到场上：魔法与陷阱区一共 3 张卡，3000 + 500 = 3500。 -/

def puzzle368 (lp : Nat) : State :=
  State.setup { monsters := [jesterLord.toMonster], hand := [raigeki, blackPendant, burdenOfTheMighty] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [trapHole.toSet] }

theorem puzzle368_line :
    (puzzle368 3500).isLethal [.activate 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] =
      true := by
  decide +kernel

theorem puzzle368_wins : (puzzle368 3500).Wins := by win_search

theorem puzzle368_lp3501 : ¬ (puzzle368 3501).Wins := by no_win_search

/-- 小丑王：场上有别的怪兽（对方的、里侧表示的也算）的话没有上升；场地区域的卡不数。亲子玉米：哪一方的场地魔法都可以，盖放的不算。
圣域歌声：双方场上表侧守备表示的怪兽守备力上升 500 -/
theorem puzzle368_rules :
    (let s := fun ms os sp => State.setup { monsters := ms, spellTraps := sp }
        { monsters := os, spellTraps := [trapHole.toSet] };
      let go := [Action.toBattle, .pass, .pass];
      ((s [jesterLord.toMonster] [] [Puzzles.faceUp burdenOfTheMighty]).run go).map (·.atksOf .mine) = some [2000] ∧
      ((s [jesterLord.toMonster] [] [Puzzles.faceUp wetlands]).run go).map (·.atksOf .mine) = some [1000] ∧
      ((s [jesterLord.toMonster] [kuriboh.toMonster .faceDown] []).run go).map (·.atksOf .mine) = some [0] ∧
      ((s [jesterLord.toMonster, kuriboh.toMonster] [] []).run go).map (·.atksOf .mine) = some [0, 300]) ∧
    ((State.setup { monsters := [papaCorn.toMonster, giantSoldierOfStone.toMonster .defense],
                    hand := [chorusOfSanctuary] }
        { monsters := [geminiElf.toMonster .defense, celticGuardian.toMonster] }).run
      [.activate 0 none, .pass, .pass]).map (fun s => (s.atksOf .mine, s.defsOf .mine, s.defsOf .opp)) =
      some ([2200, 1300], [800, 2500], [1400, 1200]) ∧
    ((State.setup { monsters := [papaCorn.toMonster] } { spellTraps := [Puzzles.faceUp wetlands] }).run
      [.toBattle, .pass, .pass]).map (·.atksOf .mine) = some [2200] ∧
    ((State.setup { monsters := [papaCorn.toMonster], spellTraps := [wetlands.toSet] } {}).run
      [.toBattle, .pass, .pass]).map (·.atksOf .mine) = some [1200] := by
  decide +kernel

/-! ## 残局 369：摩诃毗卢和大日充能者

自己场上有摩诃毗卢（光属性，攻 1550；装备着的装备卡每有 1 张攻击力上升 500）和大日充能者（光属性，攻 1000；它装备着的装备卡每有 1 张，
自己场上的光属性怪兽攻击力上升 300），手卡是兴奋剂（装备怪兽攻击力上升 700）和黑项链（500）。对手场上有恶魔召唤（攻 2500），
基本分 2450。

两张都给大日充能者：它自己的上升适用两次，1000 + 700 + 500 + 600 = 2800，战斗破坏恶魔召唤（300）；摩诃毗卢 1550 + 600 = 2150
直接攻击，合计 2450。一只装备一张的话合计 2350，两张都给摩诃毗卢的话只有 1250 + 1000。 -/

def puzzle369 (lp : Nat) : State :=
  State.setup { monsters := [mahaVailo.toMonster, vylonCharger.toMonster], hand := [stimPack, blackPendant] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle369_line :
    (puzzle369 2450).isLethal [.activate 0 (some (.monster .mine 1)), .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle369_wins : (puzzle369 2450).Wins := by win_search

theorem puzzle369_lp2451 : ¬ (puzzle369 2451).Wins := by no_win_search

/-- 盟军·次世代集电人：自己场上和它同属性的其他表侧表示怪兽上升 500，两只互相上升。领跑者：自己的同调怪兽上升 600。强化调整龙：双方场上
表侧表示的调整每有 1 只上升 500（它自己不是调整）。森之住人 乌丹：双方场上表侧表示的植物族怪兽每有 1 只上升 100。妖精王 奥布朗：
守备表示时自己的植物族怪兽攻击力·守备力上升 500，攻击表示时没有。文具电子人002：自己场上的其他机械族怪兽攻击力·守备力上升 500，
特殊召唤成功时检索「文具电子人」卡 -/
theorem puzzle369_rules :
    (let s := fun ms os => State.setup { monsters := ms } { monsters := os };
      let go := [Action.toBattle, .pass, .pass];
      ((s [genexAllyPowercell.toMonster, genexAllyPowercell.toMonster, kuriboh.toMonster, geminiElf.toMonster]
        [kuriboh.toMonster]).run go).map (fun s => (s.atksOf .mine, s.atksOf .opp)) =
        some ([2200, 2200, 1300, 1900], [300]) ∧
      ((s [topRunner.toMonster, gaiaKnightTheForceOfEarth.toMonster] [gaiaKnightTheForceOfEarth.toMonster]).run
        go).map (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([1100, 3200], [2600]) ∧
      ((s [poweredTuner.toMonster, galaxySerpent.toMonster] [genexController.toMonster,
        genexController.toMonster .faceDown]).run go).map (·.atksOf .mine) = some [2400, 1000] ∧
      ((s [wodanTheResidentOfTheForest.toMonster, angelTrumpeter.toMonster] [papaCorn.toMonster]).run go).map
        (·.atksOf .mine) = some [1100, 1900] ∧
      ((s [fairyKingTruesdale.toMonster .defense, angelTrumpeter.toMonster, kuriboh.toMonster]
        [angelTrumpeter.toMonster]).run go).map (fun s => (s.atksOf .mine, s.defsOf .mine, s.atksOf .opp)) =
        some ([2700, 2400, 300], [2000, 2100, 200], [1900]) ∧
      ((s [fairyKingTruesdale.toMonster, angelTrumpeter.toMonster] []).run go).map (·.atksOf .mine) =
        some [2200, 1900]) ∧
    ((State.setup { monsters := [greenGadget.toMonster], hand := [monsterReborn], grave := [deskbot002],
                    deck := [kuriboh, deskbot002] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
        .choose (some (.deck 1 false))]).map (fun s => (s.atksOf .mine, s.defsOf .mine, s.me.hand.map (·.name))) =
      some ([1900, 500], [1100, 500], ["文具电子人002"]) := by
  decide +kernel

/-! ## 残局 370：光道龙 格拉古尼斯

自己场上有光道龙 格拉古尼斯（攻 2000；自己墓地每有 1 种卡名不同的「光道」怪兽攻击力·守备力上升 300；贯穿），手卡是光之援军
（把卡组最上面 3 张送去墓地，检索 1 只 4 星以下的「光道」怪兽），卡组上面 3 张是光道圣骑士 简、光道圣灵 夏尔、光道圣骑士 简。
对手场上有守备表示的青眼白龙（守 2500），基本分 1900。

送去墓地的「光道」怪兽是 2 种：格拉古尼斯变成 2600，贯穿 100；检索并召唤光道圣骑士 简，直接攻击 1800。 -/

def puzzle370 (lp : Nat) : State :=
  State.setup { monsters := [gragonithLightswornDragon.toMonster], hand := [chargeOfTheLightBrigade],
                deck := [jainLightswornPaladin, shireLightswornSpirit, jainLightswornPaladin, jainLightswornPaladin,
                  kuriboh] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster .defense] }

theorem puzzle370_line :
    (puzzle370 1900).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle370_wins : (puzzle370 1900).Wins := by win_search

theorem puzzle370_lp1901 : ¬ (puzzle370 1901).Wins := by no_win_search

/-- 光道圣灵 夏尔：同名的只算 1 种，对方的墓地不数。朱罗纪巨兽龙：自己的「朱罗纪」怪兽上升自己墓地的「朱罗纪」怪兽的数量 × 200
（魔法·陷阱卡不数）。炎热旋风壁：自己的「熔岩」怪兽上升自己墓地的「熔岩」怪兽的数量 × 100。携手魔人的守备力上升自己场上的其他守备表示
怪兽的原本守备力的合计，而且对方只能攻击它。燃烧拳击手 护头拳手：召唤成功时可以把 1 只「燃烧拳击手」怪兽从卡组送去墓地，
攻击表示时每回合第 1 次不会被战斗破坏 -/
theorem puzzle370_rules :
    ((State.setup { monsters := [shireLightswornSpirit.toMonster],
                    grave := [jainLightswornPaladin, jainLightswornPaladin, gragonithLightswornDragon, kuriboh] }
        { grave := [shireLightswornSpirit] }).run [.toBattle, .pass, .pass]).map (·.atksOf .mine) = some [1000] ∧
    ((State.setup { monsters := [jurracGiganoto.toMonster, jurracProtops.toMonster, kuriboh.toMonster],
                    grave := [jurracProtops, jurracProtops, jurracImpact, kuriboh] } {}).run
      [.toBattle, .pass, .pass]).map (·.atksOf .mine) = some [2500, 2100, 300] ∧
    ((State.setup { monsters := [lavalCoatl.toMonster, kuriboh.toMonster], spellTraps := [moltenWhirlwindWall.toSet],
                    grave := [lavalBurner, lavalForestSprite, lavalBurner] }
        { monsters := [lavalCoatl.toMonster] }).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([1600, 300], [1300]) ∧
    (let s := State.setup { monsters := [blueEyesWhiteDragon.toMonster] }
        { monsters := [handHoldingGenie.toMonster .defense, giantSoldierOfStone.toMonster .defense,
            kuriboh.toMonster] };
      (s.run [.toBattle, .pass, .pass]).map (·.defsOf .opp) = some [3600, 2000, 200] ∧
      (s.run [.toBattle, .pass, .pass, .attack 0 (some 1)]).isSome = false ∧
      (s.run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
        (fun s => (s.me.lp, s.opp.monsters.length)) = some (7400, 3)) ∧
    ((State.setup { hand := [battlinBoxerHeadgeared], deck := [kuriboh, battlinBoxerRabbitPuncher] }
        { monsters := [geminiElf.toMonster] }).run
      [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)), .toBattle, .pass, .pass,
        .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.monsters.length, s.me.grave.map (·.name))) =
      some (7100, 1, ["燃烧拳击手 击后脑勺拳手"]) := by
  decide +kernel

/-! ## 残局 371：勇气的旗印

自己场上有炎之精灵 伊夫里特（攻 1700；自己的战斗阶段上升 300）和精灵剑士（攻 1400），手卡是勇气的旗印（自己的战斗阶段，自己场上的怪兽
攻击力上升 200）。对手场上有岩之精灵 泰坦（攻 1700；对方的战斗阶段上升 300），基本分 1800。

战斗阶段里伊夫里特是 2200，泰坦是 2000，精灵剑士是 1600：200 + 1600 = 1800。 -/

def puzzle371 (lp : Nat) : State :=
  State.setup { monsters := [spiritOfFlames.toMonster, celticGuardian.toMonster], hand := [bannerOfCourage] }
    { lp, monsters := [theRockSpirit.toMonster] }

theorem puzzle371_line :
    (puzzle371 1800).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle371_wins : (puzzle371 1800).Wins := by win_search

theorem puzzle371_lp1801 : ¬ (puzzle371 1801).Wins := by no_win_search

/-- 主要阶段里没有这些上升，主要阶段 2 里又没有了。对方的伊夫里特、对方的勇气的旗印、自己的泰坦在自己的战斗阶段没有上升。
破邪之魔法壁：自己的回合自己的怪兽攻击力上升 300，对方的破邪之魔法壁让对方的怪兽守备力上升 300 -/
theorem puzzle371_rules :
    (let s := State.setup { monsters := [spiritOfFlames.toMonster, theRockSpirit.toMonster],
                            hand := [bannerOfCourage] }
        { monsters := [spiritOfFlames.toMonster, theRockSpirit.toMonster],
          spellTraps := [Puzzles.faceUp bannerOfCourage] };
      let go := [Action.activate 0 none, .pass, .pass];
      (s.run go).map (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([1700, 1700], [1700, 1700]) ∧
      (s.run (go ++ [.toBattle, .pass, .pass])).map (fun s => (s.atksOf .mine, s.atksOf .opp)) =
        some ([2200, 1900], [1700, 2000]) ∧
      (s.run (go ++ [.toBattle, .pass, .pass, .toMain2])).map (fun s => (s.atksOf .mine, s.atksOf .opp)) =
        some ([1700, 1700], [1700, 1700])) ∧
    ((State.setup { monsters := [celticGuardian.toMonster], hand := [sorcerousSpellWall] }
        { monsters := [celticGuardian.toMonster] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.atksOf .mine, s.defsOf .mine, s.atksOf .opp, s.defsOf .opp)) =
      some ([1700], [1200], [1400], [1200]) ∧
    ((State.setup { monsters := [celticGuardian.toMonster] }
        { monsters := [celticGuardian.toMonster], spellTraps := [Puzzles.faceUp sorcerousSpellWall] }).run
      [.toBattle, .pass, .pass]).map (fun s => (s.atksOf .mine, s.atksOf .opp, s.defsOf .opp)) =
      some ([1400], [1400], [1500]) := by
  decide +kernel

/-! ## 残局 372：电池人-单三型

自己场上有攻击表示和守备表示的电池人-单三型各 1 只（攻 0；自己场上的都是攻击表示的话，每有 1 只这张卡攻击力上升 1000），手卡还有 1 只。
对手场上有青眼白龙（攻 3000），基本分 4000。

把守备表示的变成攻击表示，再召唤 1 只：3 只都是 3000。1 只和青眼白龙同归于尽，剩下的 2 只变成 2000，直接攻击 4000。 -/

def puzzle372 (lp : Nat) : State :=
  State.setup { monsters := [batterymanAA.toMonster, batterymanAA.toMonster .defense], hand := [batterymanAA] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle372_line :
    (puzzle372 4000).isLethal [.changePosition 1, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle372_wins : (puzzle372 4000).Wins := by win_search

theorem puzzle372_lp4001 : ¬ (puzzle372 4001).Wins := by no_win_search

/-- 攻击表示和守备表示的都有的话哪个都不上升；都是守备表示的话守备力上升；里侧表示的不数。电池人-单二型：自己的机械族怪兽（它自己是雷族）
按表示形式攻击力或者守备力上升 500，2 只的话 1000。半封之后表示形式才变成一样的话不上升（条件写在数值里） -/
theorem puzzle372_rules :
    (let s := fun ms => State.setup { monsters := ms, hand := [halfShut] } { monsters := [batterymanAA.toMonster] };
      let go := [Action.toBattle, .pass, .pass];
      ((s [batterymanAA.toMonster, batterymanAA.toMonster .defense]).run go).map
        (fun s => (s.atksOf .mine, s.defsOf .mine, s.atksOf .opp)) = some ([0, 0], [0, 0], [1000]) ∧
      ((s [batterymanAA.toMonster .defense, batterymanAA.toMonster .defense]).run go).map
        (fun s => (s.atksOf .mine, s.defsOf .mine)) = some ([0, 0], [2000, 2000]) ∧
      ((s [batterymanAA.toMonster, batterymanAA.toMonster .faceDown]).run go).map (fun s => (s.atksOf .mine).take 1) =
        some [1000] ∧
      ((s [batterymanC.toMonster, batterymanC.toMonster, greenGadget.toMonster]).run go).map
        (fun s => (s.atksOf .mine, s.defsOf .mine)) = some ([0, 0, 2400], [0, 0, 600]) ∧
      ((s [batterymanC.toMonster .defense, greenGadget.toMonster]).run go).map
        (fun s => (s.atksOf .mine, s.defsOf .mine)) = some ([0, 1400], [0, 1100]) ∧
      ((s [batterymanC.toMonster, batterymanC.toMonster .defense, greenGadget.toMonster]).run
        [.activate 0 (some (.monster .mine 2)), .pass, .pass]).map (·.atksOf .mine) = some [0, 0, 700] ∧
      ((s [batterymanC.toMonster, batterymanC.toMonster .defense, greenGadget.toMonster]).run
        [.activate 0 (some (.monster .mine 2)), .pass, .pass, .changePosition 1]).map (·.atksOf .mine) =
        some [0, 0, 700]) := by
  decide +kernel

/-! ## 残局 373：黑羽-兵翼鸦和空中的昆虫兵

自己场上有黑羽-兵翼鸦（攻 2300；攻击守备表示怪兽的场合，伤害步骤内攻击力上升 500，给与贯穿伤害）和空中的昆虫兵（攻 1000；攻击风属性
怪兽的场合攻击力上升 1000）。对手场上有鹰身女郎（风属性，攻 1300）和守备表示的岩石巨兵（守 2000），基本分 1500。

兵翼鸦攻击岩石巨兵（2800 - 2000 = 800），昆虫兵攻击鹰身女郎（2000 - 1300 = 700）。 -/

def puzzle373 (lp : Nat) : State :=
  State.setup { monsters := [blackwingArmedWing.toMonster, insectSoldiersOfTheSky.toMonster] }
    { lp, monsters := [harpieLady.toMonster, giantSoldierOfStone.toMonster .defense] }

theorem puzzle373_line :
    (puzzle373 1500).isLethal [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle373_wins : (puzzle373 1500).Wins := by win_search

theorem puzzle373_lp1501 : ¬ (puzzle373 1501).Wins := by no_win_search

/-- 兵翼鸦攻击里侧守备表示的怪兽也上升，攻击攻击表示的怪兽不上升；昆虫兵攻击别的属性的怪兽不上升 -/
theorem puzzle373_rules :
    (let s := State.setup { monsters := [blackwingArmedWing.toMonster, insectSoldiersOfTheSky.toMonster] }
        { monsters := [giantSoldierOfStone.toMonster .faceDown, kuriboh.toMonster] };
      let hit := fun i j => (s.run [.toBattle, .pass, .pass, .attack i (some j), .pass, .pass, .pass, .pass]).map
        (·.opp.lp);
      hit 0 0 = some 7200 ∧ hit 0 1 = some 6000 ∧ hit 1 1 = some 7300) := by
  decide +kernel

/-! ## 残局 374：禁忌的圣枪

自己场上有恶魔召唤（攻 2500），手卡是禁忌的圣枪（以场上 1 只表侧表示怪兽为对象；这个回合那只怪兽攻击力下降 800，不受这张卡以外的
魔法·陷阱卡的效果影响）。对手盖着神圣防护罩 -反射镜力-，基本分 1700。

把圣枪用在自己的恶魔召唤上：变成 1700，反射镜力破坏不了它。 -/

def puzzle374 (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster], hand := [forbiddenLance] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle374_line :
    (puzzle374 1700).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .activateSet 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle374_wins : (puzzle374 1700).Wins := by win_search

theorem puzzle374_lp1701 : ¬ (puzzle374 1701).Wins := by no_win_search

/-- 反射镜力只破坏别的怪兽。先适用的圣枪让之后的突进、第二张圣枪都没有效果，先适用的突进还在；连锁突进发动圣枪也一样。已经装备着的、
之后装备的黑项链都不加攻击力。也可以用在对方的怪兽上，雷击就破坏不了它 -/
theorem puzzle374_rules :
    (let s := fun h => State.setup { monsters := [summonedSkull.toMonster, celticGuardian.toMonster], hand := h }
        { monsters := [summonedSkull.toMonster], spellTraps := [mirrorForce.toSet] };
      let on := fun (i m : Nat) => [Action.activate i (some (.monster .mine m)), .pass, .pass];
      ((s [forbiddenLance]).run (on 0 0 ++ [.toBattle, .pass, .pass, .attack 0 (some 0), .pass,
        .activateSet 0 none, .pass, .pass])).map (·.atksOf .mine) = some [1700] ∧
      ((s [forbiddenLance, rushRecklessly]).run (on 0 0 ++ on 0 0)).map (·.atksOf .mine) = some [1700, 1400] ∧
      ((s [forbiddenLance, rushRecklessly]).run (on 1 0 ++ on 0 0)).map (·.atksOf .mine) = some [2400, 1400] ∧
      ((s [forbiddenLance, rushRecklessly]).run [.activate 1 (some (.monster .mine 0)), .pass,
        .activate 0 (some (.monster .mine 0)), .pass, .pass]).map (·.atksOf .mine) = some [1700, 1400] ∧
      ((s [forbiddenLance, forbiddenLance]).run (on 0 0 ++ on 0 0)).map (·.atksOf .mine) = some [1700, 1400] ∧
      ((s [forbiddenLance, blackPendant]).run (on 1 0 ++ on 0 0)).map (·.atksOf .mine) = some [1700, 1400] ∧
      ((s [forbiddenLance, blackPendant]).run (on 0 0 ++ on 0 0)).map (·.atksOf .mine) = some [1700, 1400] ∧
      ((s [forbiddenLance, raigeki]).run [.activate 0 (some (.monster .opp 0)), .pass, .pass, .activate 0 none,
        .pass, .pass]).map (·.atksOf .opp) = some [1700]) := by
  decide +kernel

/-! ## 残局 375：怒怒怒机器人

自己场上有里侧守备表示的怒怒怒机器人（攻 1800；不能通常召唤，只能盖放；这张卡攻击的场合，直到伤害步骤结束时不受这张卡以外的卡的
效果影响），手卡是突进（攻击力上升 700）。对手盖着反射镜力和炸裂装甲，基本分 2500。

反转召唤，在攻击之前用突进：2500，攻击的时候两张陷阱都破坏不了它。攻击宣言以后再用的突进也没有效果。 -/

def puzzle375 (lp : Nat) : State :=
  State.setup { monsters := [dododoBot.toMonster .faceDown], hand := [rushRecklessly] }
    { lp, spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }

theorem puzzle375_line :
    (puzzle375 2500).isLethal [.changePosition 0, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .activateSet 0 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle375_wins : (puzzle375 2500).Wins := by win_search

theorem puzzle375_lp2501 : ¬ (puzzle375 2501).Wins := by no_win_search

/-- 手卡的怒怒怒机器人不能召唤，可以盖放。攻击宣言以后突进没有效果，反射镜力只破坏别的怪兽；攻击结束以后突进又有效果。别的怪兽攻击时
它没有抗性；攻击宣言之前也没有（对方的和平使者让它不能攻击） -/
theorem puzzle375_rules :
    (let s := fun h => State.setup { monsters := [dododoBot.toMonster, celticGuardian.toMonster], hand := h }
        { spellTraps := [mirrorForce.toSet] };
      let go := [Action.toBattle, .pass, .pass];
      ((s [dododoBot]).run [.summon 0 []]).isSome = false ∧
      ((s [dododoBot]).run [.set 0 []]).isSome = true ∧
      ((s [rushRecklessly]).run (go ++ [.attack 0 none, .activate 0 (some (.monster .mine 0)), .pass, .pass])).map
        (·.atksOf .mine) = some [1800, 1400] ∧
      ((s []).run (go ++ [.attack 0 none, .pass, .activateSet 0 none, .pass, .pass])).map (·.atksOf .mine) =
        some [1800] ∧
      ((s []).run (go ++ [.attack 1 none, .pass, .activateSet 0 none, .pass, .pass])).map (·.atksOf .mine) =
        some [] ∧
      ((s [rushRecklessly]).run (go ++ [.attack 0 none, .pass, .pass, .pass, .pass,
        .activate 0 (some (.monster .mine 0)), .pass, .pass])).map (·.atksOf .mine) = some [2500, 1400]) ∧
    ((State.setup { monsters := [dododoBot.toMonster] } { spellTraps := [Puzzles.faceUp messengerOfPeace] }).run
      [.toBattle, .pass, .pass, .attack 0 none]).isSome = false := by
  decide +kernel

end YuGiOh.Puzzles
