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
      (s.run [.quick 0 none, .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
        .activateSet 0 none, .pass, .pass]).map (fun s => s.me.monsters.map (·.name)) = some ["亚马逊圣战士"]) ∧
    ((State.setup { monsters := [amazonessScouts.toMonster, celticGuardian.toMonster] } {}).run
      [.quick 0 none]).isSome = false ∧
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

end YuGiOh.Puzzles
