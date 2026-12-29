import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 426～450

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 426：No.34 电算机兽 太字节

自己场上有铠武者僵尸、龙僵尸和软糖豆人（3 星），额外卡组是 No.34 电算机兽 太字节（3 星 3 只，攻 0 / 守 2900；1 回合 1 次，取除 1 个超量
素材，得到对方场上 1 只 4 星以下的攻击表示怪兽的控制权直到结束阶段）。对手场上有舍利军贯（4 星，攻 2000），基本分 2000。

三只怪兽的攻击力都比 2000 低。超量召唤太字节，得到舍利军贯，直接攻击。 -/

def puzzle426 (lp : Nat) : State :=
  State.setup { monsters := [armoredZombie.toMonster, dragonZombie.toMonster, jerryBeansMan.toMonster],
                extra := [number34TerrorByte] }
    { lp, monsters := [gunkanSushipShari.toMonster] }

theorem puzzle426_line :
    (puzzle426 2000).isLethal [.extraSummon 0 [0, 1, 2] false, .pass, .pass,
      .ignite 0 [0] (some (.take .opp 0 .main)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle426_wins : (puzzle426 2000).Wins := by win_search

theorem puzzle426_lp2001 : ¬ (puzzle426 2001).Wins := by no_win_search

/-- 5 星的电子龙、守备表示的怪兽、没有等级的超量怪兽不能选。对手连锁月之书把舍利军贯变成里侧守备表示，照样得到它：结算时不再看条件。
发动了的太字节可以攻击 -/
theorem puzzle426_rules :
    let s := fun o t => State.setup
      { monsters := [{ number34TerrorByte.toMonster with xyzMats := [(armoredZombie, false)] }] }
      { monsters := o, spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, [s.me.grave.length, s.opp.lp]);
    let a := [Action.ignite 0 [0] (some (.take .opp 0 .main))];
    let shari := gunkanSushipShari.toMonster;
    ((s [shari] []).run (a ++ [.pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass])).map f = some ([0, 2000], [], [1, 6000]) ∧
    ((s [cyberDragon.toMonster] []).run a).isSome = false ∧
    ((s [gunkanSushipShari.toMonster .defense] []).run a).isSome = false ∧
    ((s [gemKnightPearl.toMonster] []).run a).isSome = false ∧
    ((s [shari] [bookOfMoon.toSet]).run (a ++ [.activateSet 0 (some (.monster .opp 0)), .pass, .pass])).map f =
      some ([0, 2000], [], [1, 8000]) := by
  decide +kernel

/-! ## 残局 427：自然飞蝇

自己场上有自然飞蝇（攻 800；对方场上的怪兽的攻击力·守备力下降自己场上的「自然」怪兽数量 × 300；1 回合 1 次，得到对方场上 1 只守备力 0 的
怪兽的控制权直到结束阶段），手卡是自然南瓜（通常召唤成功时，对方场上有怪兽的场合，从手卡特殊召唤 1 只「自然」怪兽）和自然蜻蜓。对手场上有
死灵伯爵（攻 2000 / 守 700），基本分 5400。

三只「自然」怪兽，死灵伯爵的守备力下降 900，变成 0。飞蝇得到它，它的攻击力回到 2000：800 + 1400 + 1200 + 2000 = 5400。 -/

def puzzle427 (lp : Nat) : State :=
  State.setup { monsters := [naturiaFruitfly.toMonster], hand := [naturiaPumpkin, naturiaDragonfly] }
    { lp, monsters := [theEarlOfDemise.toMonster] }

theorem puzzle427_line :
    (puzzle427 5400).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .ignite 0 [] (some (.take .opp 0 .main)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass,
      .attack 3 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle427_wins : (puzzle427 5400).Wins := by win_search

theorem puzzle427_lp5401 : ¬ (puzzle427 5401).Wins := by no_win_search

/-- 只有飞蝇的话，守备力下降 300：死灵伯爵不能选，守备力 0 的舍利军贯可以，里侧表示的不行。结算时再看一次：对手连锁月之书把它变成里侧
表示的话得不到。超量怪兽海恶龙（守 0）也可以 -/
theorem puzzle427_rules :
    let s := fun o t => State.setup { monsters := [naturiaFruitfly.toMonster] } { monsters := o, spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp);
    let a := [Action.ignite 0 [] (some (.take .opp 0 .main))];
    ((s [theEarlOfDemise.toMonster] []).run a).isSome = false ∧
    ((s [gunkanSushipShari.toMonster] []).run (a ++ [.pass, .pass])).map f = some ([800, 2000], []) ∧
    ((s [gunkanSushipShari.toMonster .faceDown] []).run a).isSome = false ∧
    ((s [gunkanSushipShari.toMonster] [bookOfMoon.toSet]).run
      (a ++ [.activateSet 0 (some (.monster .opp 0)), .pass, .pass])).map f = some ([800], [2000]) ∧
    ((s [number17LeviathanDragon.toMonster] []).run (a ++ [.pass, .pass])).map f = some ([800, 2000], []) := by
  decide +kernel

/-! ## 残局 428：正义盟军 擒敌乌贼和爬虫妖蛇

自己场上有血腥魔兽人（攻 1900），手卡是正义盟军 擒敌乌贼（6 星，攻 1800；召唤成功时，得到对方场上 1 只里侧表示怪兽的控制权）和爬虫妖蛇
（2 星调整，攻 0；召唤成功时，得到对方场上 1 只攻击力 0 的怪兽的控制权），额外卡组是大地之骑士 盖亚骑士（6 星，攻 2600）。对手场上有皮蒂
（4 星，攻 0），基本分 4500。

召唤爬虫妖蛇，得到皮蒂，同调召唤盖亚骑士：1900 + 2600 = 4500。 -/

def puzzle428 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster], hand := [allyOfJusticeEnemyCatcher, reptilianneViper],
                extra := [gaiaKnightTheForceOfEarth] }
    { lp, monsters := [dipity.toMonster] }

theorem puzzle428_line :
    (puzzle428 4500).isLethal [.summon 1 [], .trigger 0 (some (.take .opp 0 .main)), .pass, .pass,
      .extraSummon 0 [1, 2] false, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle428_wins : (puzzle428 4500).Wins := by win_search

theorem puzzle428_lp4501 : ¬ (puzzle428 4501).Wins := by no_win_search

/-- 擒敌乌贼得到里侧表示的青眼白龙，反转召唤之后可以攻击；表侧表示的不能选。爬虫妖蛇不能选里侧表示的皮蒂。结算时再看一次：对手连锁
月之书把皮蒂变成里侧表示的话得不到 -/
theorem puzzle428_rules :
    let s := fun h o t => State.setup { monsters := [vorseRaider.toMonster], hand := h }
      { monsters := o, spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, s.opp.lp);
    let a := [Action.summon 0 [0], .trigger 0 (some (.take .opp 0 .main))];
    let b := [Action.summon 0 [], .trigger 0 (some (.take .opp 0 .main))];
    ((s [allyOfJusticeEnemyCatcher] [blueEyesWhiteDragon.toMonster .faceDown] []).run (a ++ [.pass, .pass,
      .changePosition 1, .pass, .pass, .toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass])).map f =
      some ([1800, 3000], [], 5000) ∧
    ((s [allyOfJusticeEnemyCatcher] [blueEyesWhiteDragon.toMonster] []).run a).isSome = false ∧
    ((s [reptilianneViper] [dipity.toMonster .faceDown] []).run b).isSome = false ∧
    ((s [reptilianneViper] [vorseRaider.toMonster] []).run b).isSome = false ∧
    ((s [reptilianneViper] [dipity.toMonster] [bookOfMoon.toSet]).run
      (b ++ [.activateSet 0 (some (.monster .opp 0)), .pass, .pass])).map f = some ([1900, 0], [0], 8000) := by
  decide +kernel

/-! ## 残局 429：凭依的血魂

自己场上有凭依的血魂（攻 1200；解放表侧表示的这张卡，得到对方场上的 3 星以下的表侧表示怪兽全部的控制权）和血腥魔兽人（攻 1900）。对手场上
有软糖豆人（3 星，攻 1750）和龙僵尸（3 星，攻 1600），基本分 5250。

1900 + 1750 + 1600 = 5250。 -/

def puzzle429 (lp : Nat) : State :=
  State.setup { monsters := [possessedDarkSoul.toMonster, vorseRaider.toMonster] }
    { lp, monsters := [jerryBeansMan.toMonster, dragonZombie.toMonster] }

theorem puzzle429_line :
    (puzzle429 5250).isLethal [.ignite 0 [0] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] =
      true := by
  decide +kernel

theorem puzzle429_wins : (puzzle429 5250).Wins := by win_search

theorem puzzle429_lp5251 : ¬ (puzzle429 5251).Wins := by no_win_search

/-- 4 星的怪兽、里侧表示的怪兽、超量怪兽（没有等级）、控制权不能变更的奇袭的又佐（3 星）留在对手场上；一只都没有的话不能发动。
解放血魂之后放不下全部的话也不能发动 -/
theorem puzzle429_rules :
    let s := fun m o => State.setup { monsters := possessedDarkSoul.toMonster :: m } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp);
    let a := [Action.ignite 0 [0] none, .pass, .pass];
    let elf := mysticalElf.toMonster;
    let bean := jerryBeansMan.toMonster;
    let zombie := dragonZombie.toMonster;
    ((s [] [vorseRaider.toMonster, bean, jerryBeansMan.toMonster .faceDown, zombie, matazaTheZapper.toMonster]).run
      a).map f = some ([1750, 1600], [1900, 1750, 1300]) ∧
    ((s [] [number17LeviathanDragon.toMonster, bean]).run a).map f = some ([1750], [2000]) ∧
    ((s [] [vorseRaider.toMonster, matazaTheZapper.toMonster]).run a).isSome = false ∧
    ((s [elf, elf, elf] [bean, zombie]).run a).map f = some ([800, 800, 800, 1750, 1600], []) ∧
    ((s [elf, elf, elf, elf] [bean, zombie]).run a).isSome = false := by
  decide +kernel

/-! ## 残局 430：异次元的案内人

自己场上有恶魔召唤（攻 2500），手卡是异次元的案内人（攻 1400；召唤成功时，这张卡的控制权移给对方）。对手场上有守备表示的千年盾（守 3000），
基本分 1100。

召唤案内人，它到对手场上去，恶魔召唤攻击它：2500 − 1400 = 1100。 -/

def puzzle430 (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster], hand := [dDGuide] }
    { lp, monsters := [millenniumShield.toMonster .defense] }

theorem puzzle430_line :
    (puzzle430 1100).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 1), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle430_wins : (puzzle430 1100).Wins := by win_search

theorem puzzle430_lp1101 : ¬ (puzzle430 1101).Wins := by no_win_search

/-- 被战斗破坏的案内人送去自己的墓地。对手连锁月之书把案内人变成里侧表示的话，它留在自己场上。对手的怪兽区满了的话，它被破坏 -/
theorem puzzle430_rules :
    let s := fun o t => State.setup { monsters := [summonedSkull.toMonster], hand := [dDGuide] }
      { monsters := o, spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, [s.me.grave.length, s.opp.grave.length]);
    let a := [Action.summon 0 [], .trigger 0 none];
    let elf := mysticalElf.toMonster;
    ((s [elf] []).run (a ++ [.pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass,
      .pass])).map f = some ([2500], [800], [1, 0]) ∧
    ((s [elf] [bookOfMoon.toSet]).run (a ++ [.activateSet 0 (some (.monster .mine 1)), .pass, .pass])).map f =
      some ([2500, 1400], [800], [0, 1]) ∧
    ((s [elf, elf, elf, elf, elf] []).run (a ++ [.pass, .pass])).map f =
      some ([2500], [800, 800, 800, 800, 800], [1, 0]) := by
  decide +kernel

/-! ## 残局 431：控制权不能变更的怪兽

自己场上有奇袭的又佐（暗属性，攻 1300；1 回合可以攻击 2 次，这张卡的控制权不能变更）和血腥魔兽人（暗属性，攻 1900），手卡是心变。对手场上
盖着暗灵使 达克（守 1500；反转：得到对方场上 1 只暗属性怪兽的控制权）和荷鲁斯之黑炎龙 LV4（攻 1600；表侧表示的这张卡的控制权不能变更），
基本分 4500。

荷鲁斯之黑炎龙还是里侧表示，心变可以得到它，把它反转召唤，攻击达克。达克的反转效果只能选血腥魔兽人；达克被战斗破坏，血腥魔兽人就
回来了。又佐攻击两次，血腥魔兽人攻击一次：1300 × 2 + 1900 = 4500。 -/

def puzzle431 (lp : Nat) : State :=
  State.setup { monsters := [matazaTheZapper.toMonster, vorseRaider.toMonster], hand := [changeOfHeart] }
    { lp, monsters := [dharcTheDarkCharmer.toMonster .faceDown,
                       horusTheBlackFlameDragonLV4.toMonster .faceDown] }

theorem puzzle431_line :
    (puzzle431 4500).isLethal [.activate 0 (some (.take .opp 1 .main)), .pass, .pass, .changePosition 2, .pass, .pass,
      .toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass, .trigger 0 (some (.take .mine 1 .main)),
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle431_wins : (puzzle431 4500).Wins := by win_search

theorem puzzle431_lp4501 : ¬ (puzzle431 4501).Wins := by no_win_search

/-- 四只控制权不能变更的怪兽表侧表示的时候都不能选。用禁忌的圣杯把奇袭的又佐的效果无效之后可以得到它。里侧表示的时候得到的植物狮子，
翻开之后控制权还是留在自己这里 -/
theorem puzzle431_rules :
    let s := fun h o => State.setup { hand := changeOfHeart :: h } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp);
    let a := [Action.activate 0 (some (.take .opp 0 .main)), .pass, .pass];
    ((s [] [matazaTheZapper.toMonster]).run a).isSome = false ∧
    ((s [] [horusTheBlackFlameDragonLV4.toMonster]).run a).isSome = false ∧
    ((s [] [botanicalLion.toMonster]).run a).isSome = false ∧
    ((s [] [blindlyLoyalGoblin.toMonster]).run a).isSome = false ∧
    ((s [forbiddenChalice] [matazaTheZapper.toMonster]).run
      (.activate 1 (some (.monster .opp 0)) :: .pass :: .pass :: a)).map f = some ([1700], []) ∧
    ((s [] [botanicalLion.toMonster .faceDown]).run (a ++ [.changePosition 0, .pass, .pass])).map f =
      some ([1900], []) := by
  decide +kernel

/-! ## 残局 432：强制切断

自己场上有利爪杀手（攻 1000）和血腥魔兽人（攻 1900），手卡是强制切断（通常魔法：以自己场上 1 只连接怪兽以外的表侧表示怪兽和对方场上
1 只连接怪兽为对象，那些怪兽的控制权交换；这个卡名的卡 1 回合只能发动 1 张）。对手场上有连接怪兽电影之骑士 盖亚剑士（攻 2600），
基本分 3500。

用利爪杀手换盖亚剑士，盖亚剑士攻击利爪杀手，血腥魔兽人直接攻击：1600 + 1900 = 3500。 -/

def puzzle432 (lp : Nat) : State :=
  State.setup { monsters := [clawReacher.toMonster, vorseRaider.toMonster], hand := [packetSwap] }
    { lp, monsters := [{ gaiaSaberTheLightningShadow.toMonster with zone := .emz false }] }

theorem puzzle432_line :
    (puzzle432 3500).isLethal [.activate 0 (some (.swap 0 .main 0 (.col 2))), .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle432_wins : (puzzle432 3500).Wins := by win_search

theorem puzzle432_lp3501 : ¬ (puzzle432 3501).Wins := by no_win_search

/-- 得到的连接怪兽放在选的主要怪兽区。对方的怪兽不是连接怪兽、自己的怪兽是连接怪兽的话都不能选，同一回合不能发动第 2 张。
对手连锁月之书把利爪杀手变成里侧表示，照样交换；连锁强制脱出装置让它回到手卡的话，什么都不处理 -/
theorem puzzle432_rules :
    let link := { gaiaSaberTheLightningShadow.toMonster with zone := .emz false };
    let s := fun m o t => State.setup { monsters := m, hand := [packetSwap, packetSwap] }
      { monsters := o, spellTraps := t };
    let f := fun s : State => ([s.atksOf .mine, s.atksOf .opp, [s.me.hand.length]], s.me.monsters.map (·.zone));
    let a := [Action.activate 0 (some (.swap 0 .main 0 (.col 2)))];
    let claw := clawReacher.toMonster;
    ((s [claw] [link] []).run (a ++ [.pass, .pass])).map f = some ([[2600], [1000], [1]], [.col 2]) ∧
    ((s [claw] [vorseRaider.toMonster] []).run [.activate 0 (some (.swap 0 .main 0 .main))]).isSome = false ∧
    ((s [{ trafficGhost.toMonster with zone := .col 0 }] [link] []).run
      [.activate 0 (some (.swap 0 (.col 1) 0 (.col 2)))]).isSome = false ∧
    ((s [claw, vorseRaider.toMonster] [link, { trafficGhost.toMonster with zone := .col 0 }] []).run
      (a ++ [.pass, .pass] ++ a)).isSome = false ∧
    ((s [claw] [link] [bookOfMoon.toSet]).run (a ++ [.activateSet 0 (some (.monster .mine 0)), .pass, .pass])).map f =
      some ([[2600], [1000], [1]], [.col 2]) ∧
    ((s [claw] [link] [compulsoryEvacuationDevice.toSet]).run
      (a ++ [.activateSet 0 (some (.monster .mine 0)), .pass, .pass])).map f = some ([[], [2600], [2]], []) := by
  decide +kernel

/-! ## 残局 433：TG1-EM1

自己场上有科技属 喷气猎鹰（攻 1400）和血腥魔兽人（攻 1900），盖着 TG1-EM1（通常陷阱：以对方场上 1 只怪兽和自己场上 1 只「科技属」怪兽
为对象，那 2 只怪兽的控制权交换）。对手场上盖着青眼白龙（攻 3000 / 守 2500），基本分 3500。

用喷气猎鹰换青眼白龙，把它反转召唤，攻击喷气猎鹰，血腥魔兽人直接攻击：1600 + 1900 = 3500。 -/

def puzzle433 (lp : Nat) : State :=
  State.setup { monsters := [tGJetFalcon.toMonster, vorseRaider.toMonster], spellTraps := [tG1EM1.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster .faceDown] }

theorem puzzle433_line :
    (puzzle433 3500).isLethal [.activateSet 0 (some (.swap 0 .main 0 .main)), .pass, .pass, .changePosition 1, .pass,
      .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle433_wins : (puzzle433 3500).Wins := by win_search

theorem puzzle433_lp3501 : ¬ (puzzle433 3501).Wins := by no_win_search

/-- 不是「科技属」的怪兽不能选。两张 TG1-EM1 选同样的怪兽连锁，换过去又换回来。对手在攻击宣言时发动的话，攻击的怪兽换走了，
不再战斗 -/
theorem puzzle433_rules :
    let s := fun m t o u => State.setup { monsters := m, spellTraps := t } { monsters := o, spellTraps := u };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, s.opp.lp);
    let a := Action.activateSet 0 (some (.swap 0 .main 0 .main));
    let tg := tGJetFalcon.toMonster;
    let raider := vorseRaider.toMonster;
    let trap := tG1EM1.toSet;
    ((s [raider] [trap] [tg] []).run [a]).isSome = false ∧
    ((s [tg] [trap, trap] [raider] []).run [a, .pass, a, .pass, .pass]).map f = some ([1400], [1900], 8000) ∧
    ((s [raider] [] [tg] [trap]).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, a, .pass,
      .pass]).map f = some ([1400], [1900], 8000) := by
  decide +kernel

/-- **攻击停止**：攻击的怪兽的控制权变了的话（换走又换回来也算），这次攻击停止。停止了的攻击，次元幽闭什么也不做；魔法筒只看攻击的
怪兽现在能不能进行攻击，换给了对手的照样给与伤害 -/
theorem puzzle433_stop_rules :
    let s := fun t u => State.setup { monsters := [tGJetFalcon.toMonster], spellTraps := t }
      { monsters := [vorseRaider.toMonster], spellTraps := u };
    let f := fun s : State =>
      ([s.atksOf .mine, s.atksOf .opp, [s.me.lp, s.opp.lp, s.me.banished.length]], s.battle.isSome);
    let a := Action.activateSet 0 (some (.swap 0 .main 0 .main));
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0)];
    let trap := tG1EM1.toSet;
    ((s [trap, trap] []).run (b ++ [a, .pass, a, .pass, .pass])).map f =
      some ([[1400], [1900], [8000, 8000, 0]], false) ∧
    ((s [trap] [dimensionalPrison.toSet]).run (b ++ [.pass, .activateSet 0 none, a, .pass, .pass])).map f =
      some ([[1900], [1400], [8000, 8000, 0]], false) ∧
    ((s [trap] [magicCylinder.toSet]).run (b ++ [.pass, .activateSet 0 none, a, .pass, .pass])).map f =
      some ([[1900], [1400], [6600, 8000, 0]], false) := by
  decide +kernel

/-- 攻击的怪兽变成里侧表示、被六芒星之咒缚束缚的话，攻击也停止。停止了或者被魔法筒无效了的攻击，炸裂装甲什么也不做；毒蝎的陷阱不看。
攻击的怪兽是里侧表示的话，魔法筒也不处理 -/
theorem puzzle433_stop_more_rules :
    let s := fun u => State.setup { monsters := [tGJetFalcon.toMonster] } { spellTraps := u };
    let f := fun s : State => ([s.atksOf .mine, [s.me.lp, s.opp.lp]], s.battle.isSome);
    let b := [Action.toBattle, .pass, .pass, .attack 0 none, .pass];
    let moon := Action.activateSet 0 (some (.monster .mine 0));
    let c := Action.activateSet 0 none;
    ((s [sakuretsuArmor.toSet, bookOfMoon.toSet]).run (b ++ [c, .pass, moon, .pass, .pass])).map f =
      some ([[1400], [8000, 8000]], false) ∧
    ((s [sakuretsuArmor.toSet, magicCylinder.toSet]).run (b ++ [c, .pass, c, .pass, .pass])).map f =
      some ([[1400], [6600, 8000]], false) ∧
    ((s [trapOfThePoisonousScorpion.toSet, magicCylinder.toSet]).run (b ++ [c, .pass, c, .pass, .pass])).map f =
      some ([[], [6300, 8000]], false) ∧
    ((s [magicCylinder.toSet, bookOfMoon.toSet]).run (b ++ [c, .pass, moon, .pass, .pass])).map f =
      some ([[1400], [8000, 8000]], false) ∧
    ((s [spellbindingCircle.toSet]).run (b ++ [moon, .pass, .pass])).map f =
      some ([[1400], [8000, 8000]], false) := by
  decide +kernel

/-! ## 残局 434：超量逆转

自己场上有宝石骑士·珍珠（攻 2600），盖着超量逆转（通常陷阱：以双方场上的表侧表示的超量怪兽各 1 只为对象，那 2 只怪兽的控制权交换）。对手
场上有雷霆终结龙（攻 3000；1 回合 1 次，取除 1 个超量素材，场上的这张卡以外的怪兽全部破坏；素材是青眼白龙和恶魔召唤）和青眼白龙，
基本分 3000。

用珍珠换雷霆终结龙，它的超量素材跟着过来。用它的效果破坏别的怪兽，直接攻击。 -/

def puzzle434 (lp : Nat) : State :=
  State.setup { monsters := [gemKnightPearl.toMonster], spellTraps := [xyzReversal.toSet] }
    { lp, monsters := [{ thunderEndDragon.toMonster with
                         xyzMats := [(blueEyesWhiteDragon, false), (summonedSkull, false)] },
                       blueEyesWhiteDragon.toMonster] }

theorem puzzle434_line :
    (puzzle434 3000).isLethal [.activateSet 0 (some (.swap 0 .main 0 .main)), .pass, .pass, .ignite 0 [0] none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle434_wins : (puzzle434 3000).Wins := by win_search

theorem puzzle434_lp3001 : ¬ (puzzle434 3001).Wins := by no_win_search

/-- 换过来的超量怪兽的素材还是对手的卡：取除之后送去对手的墓地。被破坏的珍珠送去自己的墓地。不是超量怪兽的、里侧表示的不能选 -/
theorem puzzle434_rules :
    let s := fun m o => State.setup { monsters := [m], spellTraps := [xyzReversal.toSet] } { monsters := [o] };
    let a := [Action.activateSet 0 (some (.swap 0 .main 0 .main))];
    let dragon := { thunderEndDragon.toMonster with xyzMats := [(blueEyesWhiteDragon, false), (summonedSkull, false)] };
    let pearl := gemKnightPearl.toMonster;
    ((s pearl dragon).run (a ++ [.pass, .pass, .ignite 0 [1] none, .pass, .pass])).map
      (fun s => (s.atksOf .mine, s.atksOf .opp, s.me.grave.map (·.name), s.opp.grave.map (·.name))) =
      some ([3000], [], ["超量逆转", "宝石骑士·珍珠"], ["恶魔召唤"]) ∧
    ((s pearl blueEyesWhiteDragon.toMonster).run a).isSome = false ∧
    ((s blueEyesWhiteDragon.toMonster dragon).run a).isSome = false ∧
    ((s pearl { dragon with pos := .faceDown }).run a).isSome = false := by
  decide +kernel

/-! ## 残局 435：薰风的疾风 莉兹

自己场上有薰风的疾风 莉兹（攻 1900；1 回合 1 次，让 1 张手卡回到卡组最下面，以对方场上 1 只怪兽和自己场上 1 只表侧表示的「薰风」怪兽为
对象，那 2 只怪兽的控制权交换）和薰风鹫（攻 1000），手卡是恶魔召唤。对手场上有青眼白龙（攻 3000），基本分 3900。

用薰风鹫换青眼白龙：青眼白龙攻击薰风鹫，莉兹直接攻击，2000 + 1900 = 3900。 -/

def puzzle435 (lp : Nat) : State :=
  State.setup { monsters := [reezeWhirlwindOfGusto.toMonster, gustoCodor.toMonster], hand := [summonedSkull] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle435_line :
    (puzzle435 3900).isLethal [.ignite 0 [0] (some (.swap 1 .main 0 .main)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle435_wins : (puzzle435 3900).Wins := by win_search

theorem puzzle435_lp3901 : ¬ (puzzle435 3901).Wins := by no_win_search

/-- 没有手卡的话不能发动。选的手卡放在卡组最下面。莉兹也可以把自己换过去；对手的怪兽里侧表示也可以选。1 回合 1 次。对手连锁月之书把
薰风鹫变成里侧表示，照样交换 -/
theorem puzzle435_rules :
    let s := fun h o t => State.setup
      { monsters := [reezeWhirlwindOfGusto.toMonster, gustoCodor.toMonster], hand := h, deck := [vorseRaider] }
      { monsters := [o], spellTraps := t };
    let f := fun s : State => ([s.atksOf .mine, s.atksOf .opp, [s.me.hand.length]], s.me.deck.map (·.name));
    let a := fun i => Action.ignite 0 [0] (some (.swap i .main 0 .main));
    let dragon := blueEyesWhiteDragon.toMonster;
    ((s [] dragon []).run [.ignite 0 [] (some (.swap 1 .main 0 .main))]).isSome = false ∧
    ((s [summonedSkull, clawReacher] dragon []).run [a 1, .pass, .pass]).map f =
      some ([[1900, 3000], [1000], [1]], ["血腥魔兽人", "恶魔召唤"]) ∧
    ((s [summonedSkull] (blueEyesWhiteDragon.toMonster .faceDown) []).run [a 0, .pass, .pass]).map f =
      some ([[1000, 3000], [1900], [0]], ["血腥魔兽人", "恶魔召唤"]) ∧
    ((s [summonedSkull, clawReacher] dragon []).run [a 1, .pass, .pass, a 1]).isSome = false ∧
    ((s [summonedSkull] dragon [bookOfMoon.toSet]).run
      [a 1, .activateSet 0 (some (.monster .mine 1)), .pass, .pass]).map f =
      some ([[1900, 3000], [1000], [0]], ["血腥魔兽人", "恶魔召唤"]) := by
  decide +kernel

/-! ## 残局 436：念力跳跃者

自己场上有念力跳跃者（攻 100；1 回合 1 次，支付 1000 基本分，以对方场上 1 只表侧表示怪兽和自己场上 1 只「念力跳跃者」以外的念动力族怪兽
为对象，那 2 只怪兽的控制权交换，这个回合不能变更表示形式）和退电之刺卫（念动力族，攻 800）。对手场上有守备表示的青眼白龙（守 2500）和
恶魔召唤（攻 2500），基本分 1700。

换来的青眼白龙不能变成攻击表示，所以换恶魔召唤，攻击退电之刺卫：2500 − 800 = 1700。 -/

def puzzle436 (lp : Nat) : State :=
  State.setup { monsters := [psychicJumper.toMonster, stingerTheElectricExpeller.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster .defense, summonedSkull.toMonster] }

theorem puzzle436_line :
    (puzzle436 1700).isLethal [.ignite 0 [] (some (.swap 1 .main 1 .main)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 1), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle436_wins : (puzzle436 1700).Wins := by win_search

theorem puzzle436_lp1701 : ¬ (puzzle436 1701).Wins := by no_win_search

/-- 换来的守备表示的青眼白龙这回合不能变成攻击表示。念力跳跃者自己不能选，里侧表示的不能选，基本分不够 1000 的话不能发动。
结算时再看一次：对手连锁月之书把退电之刺卫变成里侧表示的话不交换，基本分照样支付 -/
theorem puzzle436_rules :
    let s := fun lp o t => State.setup
      { lp, monsters := [psychicJumper.toMonster, stingerTheElectricExpeller.toMonster] }
      { monsters := [o], spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, s.me.lp);
    let a := fun i => Action.ignite 0 [] (some (.swap i .main 0 .main));
    let dragon := blueEyesWhiteDragon.toMonster .defense;
    ((s 8000 dragon []).run [a 1, .pass, .pass]).map f = some ([100, 3000], [800], 7000) ∧
    ((s 8000 dragon []).run [a 1, .pass, .pass, .changePosition 1]).isSome = false ∧
    ((s 8000 dragon []).run [a 0]).isSome = false ∧
    ((s 8000 (blueEyesWhiteDragon.toMonster .faceDown) []).run [a 1]).isSome = false ∧
    ((s 999 dragon []).run [a 1]).isSome = false ∧
    ((s 8000 dragon [bookOfMoon.toSet]).run [a 1, .activateSet 0 (some (.monster .mine 1)), .pass, .pass]).map f =
      some ([100, 800], [3000], 7000) := by
  decide +kernel

/-! ## 残局 437：王座侵略者

自己场上盖着王座侵略者（攻 1350；反转：以对方场上 1 只怪兽为对象，那只怪兽和这张卡的控制权交换，这个效果在战斗阶段不能发动），还有血腥
魔兽人（攻 1900）。对手场上有青眼白龙（攻 3000），基本分 3550。

反转召唤王座侵略者，换来青眼白龙，攻击王座侵略者：1650 + 1900 = 3550。 -/

def puzzle437 (lp : Nat) : State :=
  State.setup { monsters := [invaderOfTheThrone.toMonster .faceDown, vorseRaider.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle437_line :
    (puzzle437 3550).isLethal [.changePosition 0, .trigger 0 (some (.take .opp 0 .main)), .pass, .pass, .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] =
      true := by
  decide +kernel

theorem puzzle437_wins : (puzzle437 3550).Wins := by win_search

theorem puzzle437_lp3551 : ¬ (puzzle437 3551).Wins := by no_win_search

/-- 双方的怪兽区都满了也可以交换。连接怪兽要选主要怪兽区的一格。对手连锁月之书把王座侵略者变成里侧表示，照样交换。战斗中被翻开的话，
效果不发动 -/
theorem puzzle437_rules :
    let s := fun m o t => State.setup { monsters := invaderOfTheThrone.toMonster .faceDown :: m }
      { monsters := o, spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, s.me.monsters.map (·.zone));
    let a := fun z => [Action.changePosition 0, .trigger 0 (some (.take .opp 0 z))];
    let dragon := blueEyesWhiteDragon.toMonster;
    let elf := mysticalElf.toMonster;
    ((s [elf, elf, elf, elf] [dragon, elf, elf, elf, elf] []).run (a .main ++ [.pass, .pass])).map f =
      some ([800, 800, 800, 800, 3000], [800, 800, 800, 800, 1350], [.main, .main, .main, .main, .main]) ∧
    ((s [] [{ gaiaSaberTheLightningShadow.toMonster with zone := .emz false }] []).run
      (a (.col 3) ++ [.pass, .pass])).map f = some ([2600], [1350], [.col 3]) ∧
    ((s [] [dragon] [bookOfMoon.toSet]).run
      (a .main ++ [.activateSet 0 (some (.monster .mine 0)), .pass, .pass])).map f =
      some ([3000], [1350], [.main]) ∧
    ((State.setup { monsters := [dragon] } { monsters := [invaderOfTheThrone.toMonster .faceDown] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 438：对调英雄

自己场上有千年盾（攻 0），手卡是利爪杀手（攻 1000），盖着对调英雄（通常陷阱：自己场上的怪兽和对方场上的怪兽数量相同的场合，那些怪兽的控制权
全部交换）。对手场上有青眼白龙（攻 3000）和恶魔召唤（攻 2500），基本分 4500。

先召唤利爪杀手，双方都有 2 只怪兽，再全部交换：3000 + 2500 − 1000 = 4500。 -/

def puzzle438 (lp : Nat) : State :=
  State.setup { monsters := [millenniumShield.toMonster], hand := [clawReacher], spellTraps := [switcheroroo.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster] }

theorem puzzle438_line :
    (puzzle438 4500).isLethal [.summon 0 [], .pass, .pass, .activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle438_wins : (puzzle438 4500).Wins := by win_search

theorem puzzle438_lp4501 : ¬ (puzzle438 4501).Wins := by no_win_search

/-- 数量不同、有一只控制权不能变更的怪兽（奇袭的又佐）的话不能发动。里侧表示的怪兽也交换。对手连锁强制脱出装置，数量不同了，就什么都不
处理 -/
theorem puzzle438_rules :
    let s := fun m o t => State.setup { monsters := m, spellTraps := [switcheroroo.toSet] }
      { monsters := o, spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp);
    let shield := millenniumShield.toMonster;
    let dragon := blueEyesWhiteDragon.toMonster;
    let skull := summonedSkull.toMonster .faceDown;
    ((s [shield] [dragon, skull] []).run [.activateSet 0 none]).isSome = false ∧
    ((s [shield] [matazaTheZapper.toMonster] []).run [.activateSet 0 none]).isSome = false ∧
    ((s [] [] []).run [.activateSet 0 none]).isSome = false ∧
    ((s [shield, vorseRaider.toMonster] [dragon, skull] []).run [.activateSet 0 none, .pass, .pass]).map f =
      some ([3000, 2500], [0, 1900]) ∧
    ((s [shield, vorseRaider.toMonster] [dragon, skull] [compulsoryEvacuationDevice.toSet]).run
      [.activateSet 0 none, .activateSet 0 (some (.monster .mine 0)), .pass, .pass]).map f =
      some ([1900], [3000, 2500]) := by
  decide +kernel

/-! ## 残局 439：所有者的刻印

自己场上有血腥魔兽人（攻 1900），手卡是所有者的刻印（通常魔法：场上的全部怪兽的控制权回到原本持有者）。对手场上有从自己这里夺走的青眼白龙
（攻 3000），基本分 4900。

青眼白龙回到自己场上，两只怪兽直接攻击：3000 + 1900 = 4900。 -/

def puzzle439 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster], hand := [ownersSeal] }
    { lp, monsters := [{ blueEyesWhiteDragon.toMonster with foreign := true }] }

theorem puzzle439_line :
    (puzzle439 4900).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle439_wins : (puzzle439 4900).Wins := by win_search

theorem puzzle439_lp4901 : ¬ (puzzle439 4901).Wins := by no_win_search

/-- 双方得到的怪兽都回去。控制者都是持有者的话不能发动。心变得到的怪兽也回去；只要地灵使 奥丝表侧表示在场上，它得到的怪兽还是自己的 -/
theorem puzzle439_rules :
    let s := fun m h o => State.setup { monsters := m, hand := h } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp);
    let raider := vorseRaider.toMonster;
    ((s [{ raider with foreign := true }] [ownersSeal]
      [{ blueEyesWhiteDragon.toMonster with foreign := true }, summonedSkull.toMonster]).run
      [.activate 0 none, .pass, .pass]).map f = some ([3000], [2500, 1900]) ∧
    ((s [raider] [ownersSeal] [blueEyesWhiteDragon.toMonster]).run [.activate 0 none]).isSome = false ∧
    ((s [raider] [changeOfHeart, ownersSeal] [blueEyesWhiteDragon.toMonster]).run
      [.activate 0 (some (.take .opp 0 .main)), .pass, .pass, .activate 0 none, .pass, .pass]).map f =
      some ([1900], [3000]) ∧
    ((s [aussaTheEarthCharmer.toMonster .faceDown] [ownersSeal] [bigKoala.toMonster]).run
      [.changePosition 0, .trigger 0 (some (.take .opp 0 .main)), .pass, .pass, .activate 0 none, .pass, .pass]).map f =
      some ([500, 2700], []) := by
  decide +kernel

/-! ## 残局 440：剑斗调教

自己场上有青眼白龙（攻 3000），手卡是 2 张剑斗调教（速攻魔法：「剑斗兽」怪兽表侧表示存在的场合，选 1 个效果发动：改变对方场上 1 只表侧表示
怪兽的表示形式；或者得到对方场上 1 只表侧表示的「剑斗兽」怪兽的控制权直到结束阶段）。对手场上有剑斗兽 独眼斗（攻 1900）和守备表示的千年盾
（攻 0 / 守 3000），基本分 4900。

一张把千年盾变成攻击表示，一张得到独眼斗：3000 + 1900 = 4900。 -/

def puzzle440 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [gladiatorTaming, gladiatorTaming] }
    { lp, monsters := [gladiatorBeastAndal.toMonster, millenniumShield.toMonster .defense] }

theorem puzzle440_line :
    (puzzle440 4900).isLethal [.activate 0 (some (.monster .opp 1)), .pass, .pass,
      .activate 0 (some (.altAt 0 (.take .opp 0 .main))), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle440_wins : (puzzle440 4900).Wins := by win_search

theorem puzzle440_lp4901 : ¬ (puzzle440 4901).Wins := by no_win_search

/-- 双方场上都没有表侧表示的「剑斗兽」怪兽的话不能发动；「剑斗兽」怪兽在自己场上也可以，这时只有第一个效果能选。自己的怪兽、不是
「剑斗兽」的怪兽不能得到。对手连锁月之书把独眼斗变成里侧表示的话得不到 -/
theorem puzzle440_rules :
    let s := fun m o t => State.setup { monsters := [m], hand := [gladiatorTaming] }
      { monsters := [o], spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, s.opp.monsters.map (·.pos));
    let b := [Action.activate 0 (some (.altAt 0 (.take .opp 0 .main)))];
    let andal := gladiatorBeastAndal.toMonster;
    let dragon := blueEyesWhiteDragon.toMonster;
    ((s dragon summonedSkull.toMonster []).run [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
    ((s dragon (gladiatorBeastAndal.toMonster .faceDown) []).run b).isSome = false ∧
    ((s andal dragon []).run [.activate 0 (some (.monster .opp 0)), .pass, .pass]).map f =
      some ([1900], [3000], [.defense]) ∧
    ((s andal dragon []).run b).isSome = false ∧
    ((s dragon andal []).run (b ++ [.pass, .pass])).map f = some ([3000, 1900], [], []) ∧
    ((s dragon andal [bookOfMoon.toSet]).run (b ++ [.activateSet 0 (some (.monster .opp 0)), .pass, .pass])).map f =
      some ([3000], [1900], [.faceDown]) := by
  decide +kernel

/-! ## 残局 441：同调控制

自己的基本分 1500，场上有科技属 喷气猎鹰（3 星调整，攻 1400；作为同调召唤的素材送去墓地的场合，给与对方 500 伤害）和利爪杀手（3 星，
攻 1000），手卡是同调控制（速攻魔法：自己场上和墓地没有同调怪兽的场合，支付 1000 基本分，得到对方场上 1 只表侧表示的同调怪兽的控制权直到
结束阶段），额外卡组是大地之骑士 盖亚骑士（6 星，攻 2600）。对手场上有自然狮面草（同调怪兽，攻 3000），基本分 6100。

先得到自然狮面草，再同调召唤盖亚骑士：3000 + 500 + 2600 = 6100。先同调召唤的话，就不能发动同调控制了。 -/

def puzzle441 (lp : Nat) : State :=
  State.setup { lp := 1500, monsters := [tGJetFalcon.toMonster, clawReacher.toMonster], hand := [synchroControl],
                extra := [gaiaKnightTheForceOfEarth] }
    { lp, monsters := [naturiaLeodrake.toMonster] }

theorem puzzle441_line :
    (puzzle441 6100).isLethal [.activate 0 (some (.take .opp 0 .main)), .pass, .pass, .extraSummon 0 [0, 1] false,
      .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle441_wins : (puzzle441 6100).Wins := by win_search

theorem puzzle441_lp6101 : ¬ (puzzle441 6101).Wins := by no_win_search

/-- 自己场上有同调怪兽（里侧表示也算）、墓地有同调怪兽的话不能发动，基本分不够的话也不能。对手连锁月之书把它变成里侧表示的话得不到，
基本分照样支付 -/
theorem puzzle441_rules :
    let s := fun lp m g o t => State.setup { lp, monsters := m, hand := [synchroControl], grave := g }
      { monsters := [o], spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, s.me.lp);
    let a := [Action.activate 0 (some (.take .opp 0 .main))];
    let lion := naturiaLeodrake.toMonster;
    ((s 1500 [gaiaKnightTheForceOfEarth.toMonster .faceDown] [] lion []).run a).isSome = false ∧
    ((s 1500 [] [gaiaKnightTheForceOfEarth] lion []).run a).isSome = false ∧
    ((s 999 [] [] lion []).run a).isSome = false ∧
    ((s 1500 [] [] gemKnightPearl.toMonster []).run a).isSome = false ∧
    ((s 1500 [vorseRaider.toMonster] [] lion []).run (a ++ [.pass, .pass])).map f = some ([1900, 3000], [], 500) ∧
    ((s 1500 [] [] lion [bookOfMoon.toSet]).run (a ++ [.activateSet 0 (some (.monster .opp 0)), .pass, .pass])).map f =
      some ([], [3000], 500) := by
  decide +kernel

/-! ## 残局 442：狱落鸟

自己场上有狱落鸟（8 星调整，攻 2700；攻击力·守备力上升自己墓地的调整数量 × 100；1 回合 1 次，从手卡把 1 只调整送去墓地，得到对方场上 1 只
怪兽的控制权直到结束阶段），手卡是退电之刺卫（调整）。对手场上盖着青眼白龙（攻 3000 / 守 2500），还有利爪杀手（攻 1000），基本分 4800。

得到里侧表示的青眼白龙，把它反转召唤，攻击利爪杀手：2000 + 2800 = 4800。 -/

def puzzle442 (lp : Nat) : State :=
  State.setup { monsters := [birdOfParadiseLost.toMonster], hand := [stingerTheElectricExpeller] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster .faceDown, clawReacher.toMonster] }

theorem puzzle442_line :
    (puzzle442 4800).isLethal [.ignite 0 [0] (some (.take .opp 0 .main)), .pass, .pass, .changePosition 1, .pass,
      .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle442_wins : (puzzle442 4800).Wins := by win_search

theorem puzzle442_lp4801 : ¬ (puzzle442 4801).Wins := by no_win_search

/-- 只算自己墓地的调整。不是调整的手卡不能送去墓地。1 回合 1 次 -/
theorem puzzle442_rules :
    let s := fun h => State.setup
      { monsters := [birdOfParadiseLost.toMonster], hand := h, grave := [tGJetFalcon, summonedSkull] }
      { monsters := [blueEyesWhiteDragon.toMonster .defense, clawReacher.toMonster], grave := [tGJetFalcon] };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, s.me.grave.length);
    let a := Action.ignite 0 [0] (some (.take .opp 0 .main));
    f (s []) = ([2800], [3000, 1000], 2) ∧
    ((s [clawReacher]).run [a]).isSome = false ∧
    ((s [stingerTheElectricExpeller]).run [a, .pass, .pass]).map f = some ([2900, 3000], [1000], 3) ∧
    ((s [stingerTheElectricExpeller, tGJetFalcon]).run [a, .pass, .pass, a]).isSome = false := by
  decide +kernel

/-! ## 残局 443：力量注射师和机动城的齿轮巨人

自己的基本分 1500，场上有力量注射师（攻 1300；1 回合 1 次，支付 600 基本分，表侧表示的念动力族怪兽全部的攻击力上升 500）、被星杯所选中者
（念动力族，攻 1600）和机动城的齿轮巨人（攻 800；1 回合 1 次，自己主要阶段 1 支付 800 基本分，这回合可以直接攻击）。对手场上有利爪杀手
（攻 1000），基本分 3700。

两个效果都用（600 + 800 = 1400）。齿轮巨人直接攻击，别的打利爪杀手和对手：800 + 1100 + 1800 = 3700。 -/

def puzzle443 (lp : Nat) : State :=
  State.setup { lp := 1500, monsters := [powerInjector.toMonster, chosenByTheWorldChalice.toMonster,
                  gearGolemTheMovingFortress.toMonster] }
    { lp, monsters := [clawReacher.toMonster] }

theorem puzzle443_line :
    (puzzle443 3700).isLethal [.ignite 0 [] none, .pass, .pass, .ignite 2 [] none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 2 none, .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle443_wins : (puzzle443 3700).Wins := by win_search

theorem puzzle443_lp3701 : ¬ (puzzle443 3701).Wins := by no_win_search

/-- 力量注射师的效果对双方的表侧表示的念动力族怪兽都适用。基本分不够的话不能发动。齿轮巨人的效果只能在主要阶段 1 发动；对手连锁月之书
把它变成里侧表示的话不能直接攻击 -/
theorem puzzle443_rules :
    let s := fun lp m o t => State.setup { lp, monsters := [m] } { monsters := o, spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, [s.me.lp, s.opp.lp]);
    let a := Action.ignite 0 [] none;
    let inject := powerInjector.toMonster;
    let golem := gearGolemTheMovingFortress.toMonster;
    let chosen := chosenByTheWorldChalice.toMonster;
    ((s 8000 inject [chosen, chosenByTheWorldChalice.toMonster .faceDown, clawReacher.toMonster] []).run
      [a, .pass, .pass]).map f = some ([1800], [2100, 1600, 1000], [7400, 8000]) ∧
    ((s 8000 inject [] []).run [a, .pass, .pass, a]).isSome = false ∧
    ((s 599 inject [] []).run [a]).isSome = false ∧
    ((s 8000 golem [chosen] []).run [a, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass]).map f = some ([800], [1600], [7200, 7200]) ∧
    ((s 8000 golem [chosen] []).run [.toBattle, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((s 8000 golem [chosen] []).run [.toMain2, a]).isSome = false ∧
    ((s 799 golem [chosen] []).run [a]).isSome = false := by
  decide +kernel

/-! ## 残局 444：强制转移

手卡有强制转移（双方各选自己场上 1 只怪兽，交换控制权），自己场上有利爪杀手（攻 1000）和血腥魔兽人（攻 1900）；对手场上有青眼白龙
（攻 3000）和恶魔召唤（攻 2500），基本分 1500。

自己选利爪杀手，再由对手选。对手给恶魔召唤的话，恶魔召唤打利爪杀手，2500 − 1000 = 1500；对手给青眼白龙的话更多。选血腥魔兽人的话，
对手给恶魔召唤，只有 600。 -/

def puzzle444 (lp : Nat) : State :=
  State.setup { monsters := [clawReacher.toMonster, vorseRaider.toMonster], hand := [creatureSwap] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster] }

theorem puzzle444_line :
    (puzzle444 1500).isLethal [.activate 0 none, .pass, .pass, .choose (some (.monster .mine 0)),
      .choose (some (.monster .opp 1)), .toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass] =
      true := by decide

theorem puzzle444_wins : (puzzle444 1500).Wins := by win_search

theorem puzzle444_lp1501 : ¬ (puzzle444 1501).Wins := by no_win_search

/-- 不取对象，处理时先由发动的一方选、再由对手选，选里侧表示的怪兽也行。对手没有怪兽的话不能发动，结算时对手没有怪兽了的话什么也不做。
换过来的怪兽这个回合不能变更表示形式 -/
theorem puzzle444_rules :
    let s := fun m t => State.setup
      { monsters := [clawReacher.toMonster, vorseRaider.toMonster], hand := [creatureSwap] }
      { monsters := m, spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp);
    let a := Action.activate 0 none;
    let c := [a, .pass, .pass, .choose (some (.monster .mine 1)), .choose (some (.monster .opp 0))];
    let evac := compulsoryEvacuationDevice.toSet;
    ((s [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster] []).run c).map f =
      some ([1000, 3000], [2500, 1900]) ∧
    ((s [blueEyesWhiteDragon.toMonster .faceDown] []).run c).map f = some ([1000, 3000], [1900]) ∧
    ((s [] []).run [a]).isSome = false ∧
    ((s [blueEyesWhiteDragon.toMonster] [evac]).run
      [a, .activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map f = some ([1000, 1900], []) ∧
    ((s [blueEyesWhiteDragon.toMonster] []).run (c ++ [.changePosition 1])).isSome = false ∧
    ((s [blueEyesWhiteDragon.toMonster] []).run (c ++ [.changePosition 0])).isSome = true := by decide

/-! ## 残局 445：替身石人

自己场上有里侧表示的替身石人（攻 800；反转：对手选自己场上 1 只怪兽，和这张卡交换控制权）和血腥魔兽人（攻 1900）；对手场上有青眼白龙
（攻 3000）、恶魔召唤（攻 2500）和利爪杀手（攻 1000），基本分 1100。

替身石人反转召唤，效果必须发动，选哪只由对手决定。给利爪杀手的话，血腥魔兽人打换过去的替身石人，1900 − 800 = 1100；给青眼白龙、
恶魔召唤的话更多。 -/

def puzzle445 (lp : Nat) : State :=
  State.setup { monsters := [dummyGolem.toMonster .faceDown, vorseRaider.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster, clawReacher.toMonster] }

theorem puzzle445_line :
    (puzzle445 1100).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.monster .opp 2)),
      .toBattle, .pass, .pass, .attack 0 (some 2), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle445_wins : (puzzle445 1100).Wins := by win_search

theorem puzzle445_lp1101 : ¬ (puzzle445 1101).Wins := by no_win_search

/-- 对手没有怪兽的话什么也不做。对手连锁禁忌的圣杯把替身石人的效果无效的话，也不问对手选哪只（连锁结算完就能接着行动）。攻击对手的
里侧表示的替身石人：破坏不了的话由自己选 1 只换过去，战斗破坏了的话不交换 -/
theorem puzzle445_rules :
    let s := fun m t => State.setup { monsters := [dummyGolem.toMonster .faceDown] } { monsters := m, spellTraps := t };
    let u := fun a : Card => State.setup { monsters := [a.toMonster, blueEyesWhiteDragon.toMonster] }
      { monsters := [dummyGolem.toMonster .faceDown] };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp);
    let c := [Action.changePosition 0, .trigger 0 none, .pass, .pass];
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass];
    let chalice := Action.activateSet 0 (some (.monster .mine 0));
    ((s [] []).run (c ++ [.toBattle])).map f = some ([800], []) ∧
    ((s [clawReacher.toMonster] [forbiddenChalice.toSet]).run
      [.changePosition 0, .trigger 0 none, chalice, .pass, .pass, .toBattle]).map f = some ([1200], [1000]) ∧
    ((s [clawReacher.toMonster] []).run (c ++ [.toBattle])).isSome = false ∧
    ((u grenTacticianOfDarkWorld).run (b ++ [.choose (some (.monster .mine 0))])).map f =
      some ([3000, 800], [300]) ∧
    ((u grenTacticianOfDarkWorld).run (b ++ [.choose (some (.monster .mine 1))])).map f =
      some ([300, 800], [3000]) ∧
    ((u vorseRaider).run (b ++ [.attack 1 none])).map f = some ([1900, 3000], []) := by decide +kernel

/-- 以前的效果也一样：用死者苏生特殊召唤的终末之骑士的效果发动，对手连锁禁忌的圣杯把它无效的话，不从卡组选卡送去墓地 -/
theorem puzzle445_negated_rules :
    let s := fun t => State.setup
      { hand := [monsterReborn], grave := [armageddonKnight], deck := [summonedSkull, clawReacher] }
      { spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.me.grave.length, s.me.deck.length);
    let a := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none];
    ((s []).run (a ++ [.pass, .pass, .choose (some (.deck 0 false)), .toBattle])).map f = some ([1400], 2, 1) ∧
    ((s []).run (a ++ [.pass, .pass, .toBattle])).isSome = false ∧
    ((s [forbiddenChalice.toSet]).run (a ++ [.activateSet 0 (some (.monster .mine 0)), .pass, .pass, .toBattle])).map
      f = some ([1800], 1, 2) := by decide +kernel

/-! ## 残局 446：虏获装置

手卡有虏获装置（选自己场上 1 只表侧表示的通常怪兽，对手选自己场上 1 只怪兽，交换控制权），自己场上有利爪杀手（攻 1000）和血腥魔兽人
（攻 1900），都是通常怪兽；对手场上有守备表示的青眼白龙和攻击表示的恶魔召唤（攻 2500），基本分 1500。

自己选利爪杀手。对手给恶魔召唤的话，恶魔召唤打利爪杀手，1500；对手给守备表示的青眼白龙的话，和强制转移不一样，可以变成攻击表示，
青眼白龙打利爪杀手，2000。 -/

def puzzle446 (lp : Nat) : State :=
  State.setup { monsters := [clawReacher.toMonster, vorseRaider.toMonster], hand := [creatureSeizure] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster .defense, summonedSkull.toMonster] }

theorem puzzle446_line :
    (puzzle446 1500).isLethal [.activate 0 none, .pass, .pass, .choose (some (.monster .mine 0)),
      .choose (some (.monster .opp 0)), .changePosition 1, .toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle446_wins : (puzzle446 1500).Wins := by win_search

theorem puzzle446_lp1501 : ¬ (puzzle446 1501).Wins := by no_win_search

/-- 自己的要是表侧表示的通常怪兽（钢铁指猴是效果怪兽，不能选），对手的什么怪兽都行。没有能选的通常怪兽、对手没有怪兽的话不能发动 -/
theorem puzzle446_rules :
    let s := fun m o => State.setup { monsters := m, hand := [creatureSeizure] } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp);
    let a := [Action.activate 0 none, .pass, .pass];
    let monkey := ayeIron.toMonster;
    let claw := clawReacher.toMonster;
    ((s [monkey, claw] [monkey]).run (a ++ [.choose (some (.monster .mine 1)), .choose (some (.monster .opp 0))])).map
      f = some ([1600, 1600], [1000]) ∧
    ((s [monkey, claw] [monkey]).run (a ++ [.choose (some (.monster .mine 0))])).isSome = false ∧
    ((s [monkey, claw] [monkey]).run (a ++ [.choose (some (.monster .mine 1)), .choose (some (.monster .mine 0))])
      ).isSome = false ∧
    ((s [monkey] [claw]).run a).isSome = false ∧
    ((s [clawReacher.toMonster .faceDown] [claw]).run a).isSome = false ∧
    ((s [claw] []).run a).isSome = false := by decide

/-! ## 残局 447：暗黑界的取引

自己的基本分 1100，场上有血腥魔兽人（攻 1900），手卡有暗黑界的取引（双方各抽 1 张，之后各选自己 1 张手卡丢弃）和暗黑界的刺客 卡其
（被效果丢弃的话，选场上 1 只怪兽破坏），卡组最上面是死者苏生；对手场上有青眼白龙（攻 3000），手卡有伊比（被对手的效果丢弃的话，给与
对手 1000 伤害），卡组最上面是利爪杀手，基本分 4900。

丢弃卡其，破坏青眼白龙，再用抽到的死者苏生把它特殊召唤：1900 + 3000 = 4900。对手丢弃伊比，自己受到 1000 伤害，还剩 100。 -/

def puzzle447 (lp : Nat) : State :=
  State.setup { lp := 1100, monsters := [vorseRaider.toMonster], hand := [darkWorldDealings, kahkkiGuerillaOfDarkWorld],
                deck := [monsterReborn] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], hand := [minar], deck := [clawReacher] }

theorem puzzle447_line :
    (puzzle447 4900).isLethal [.activate 0 none, .pass, .pass, .choose (some (.discard [0])),
      .choose (some (.discard [0])), .trigger 0 (some (.monster .opp 0)), .trigger 0 none, .pass, .pass,
      .activate 0 (some (.grave .opp 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle447_wins : (puzzle447 4900).Wins := by win_search

theorem puzzle447_lp4901 : ¬ (puzzle447 4901).Wins := by no_win_search

/-- 先抽卡再丢弃，抽到的卡也能丢弃；手卡只有这张卡的话也能发动。伊比只有被对手的效果丢弃才诱发：自己丢弃的伊比不诱发，对手的会，自己的
基本分只有 1000 的话就输了。暗黑界的策士 格林丢弃的话破坏 1 张魔法·陷阱卡 -/
theorem puzzle447_rules :
    let s := fun lp h t o => State.setup { lp, hand := darkWorldDealings :: h, deck := [clawReacher] }
      { hand := o, deck := [vorseRaider], spellTraps := t };
    let f := fun s : State => ([s.me.lp, s.opp.lp, s.me.hand.length, s.opp.hand.length, s.opp.spellTraps.length],
      s.me.grave, s.opp.grave);
    let a := fun i j => [Action.activate 0 none, .pass, .pass, .choose (some (.discard [i])),
      .choose (some (.discard [j]))];
    ((s 8000 [] [] []).run (a 0 0)).map f =
      some ([8000, 8000, 0, 0, 0], [clawReacher, darkWorldDealings], [vorseRaider]) ∧
    ((s 1000 [minar] [] [minar]).run (a 0 0 ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([0, 8000, 1, 1, 0], [minar, darkWorldDealings], [minar]) ∧
    ((s 1000 [minar] [] [minar]).run (a 0 1)).map f =
      some ([1000, 8000, 1, 1, 0], [minar, darkWorldDealings], [vorseRaider]) ∧
    ((s 8000 [grenTacticianOfDarkWorld] [trapHole.toSet] []).run
      (a 0 0 ++ [.trigger 0 (some (.spellTrap .opp 0)), .pass, .pass])).map f =
      some ([8000, 8000, 1, 0, 0], [grenTacticianOfDarkWorld, darkWorldDealings], [vorseRaider, trapHole]) := by
  decide +kernel

/-- 双方的卡组都要有卡才能发动。对手连锁二者一两损（双方卡组最上面 1 张送去墓地）的话，双方抽的是下面 1 张。抽到了卡就一定要丢弃 1 张 -/
theorem puzzle447_more_rules :
    let s := fun d e => State.setup { hand := [darkWorldDealings, clawReacher], deck := d }
      { hand := [clawReacher], deck := e, spellTraps := [simultaneousLoss.toSet] };
    let f := fun s : State => [s.me.hand, s.opp.hand, s.me.grave, s.opp.grave];
    let a := Action.activate 0 none;
    let c := [a, .activateSet 0 none, .pass, .pass];
    let d := fun l => Action.choose (some (.discard l));
    ((s [vorseRaider] []).run [a]).isSome = false ∧
    ((s [] [vorseRaider]).run [a]).isSome = false ∧
    ((s [vorseRaider, akakieisu] [vorseRaider, akakieisu]).run (c ++ [d [0], d [1]])).map f =
      some [[akakieisu], [clawReacher], [vorseRaider, clawReacher, darkWorldDealings],
        [vorseRaider, simultaneousLoss, akakieisu]] ∧
    ((s [vorseRaider, akakieisu] [vorseRaider, akakieisu]).run (c ++ [d []])).isSome = false ∧
    ((s [vorseRaider, akakieisu] [vorseRaider, akakieisu]).run (c ++ [d [0, 1]])).isSome = false := by
  decide +kernel

/-! ## 残局 448：手札断杀

自己的基本分 1000，手卡有手札断杀（双方把 2 张手卡送去墓地，之后各抽 2 张）、青眼白龙和恶魔召唤，卡组最上面是死者苏生和血腥魔兽人
（攻 1900）；对手场上没有卡，手卡有伊比和电蛇，基本分 4900。

把青眼白龙和恶魔召唤送去墓地，抽到死者苏生和血腥魔兽人：青眼白龙特殊召唤，血腥魔兽人通常召唤，3000 + 1900 = 4900。手札断杀是送去
墓地，不是丢弃，对手的伊比不诱发。 -/

def puzzle448 (lp : Nat) : State :=
  State.setup { lp := 1000, hand := [handDestruction, blueEyesWhiteDragon, summonedSkull],
                deck := [monsterReborn, vorseRaider] }
    { lp, hand := [minar, electricSnake], deck := [clawReacher, clawReacher] }

theorem puzzle448_line :
    (puzzle448 4900).isLethal [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 1])),
      .choose (some (.discard [0, 1])), .activate 0 (some (.grave .mine 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle448_wins : (puzzle448 4900).Wins := by win_search

theorem puzzle448_lp4901 : ¬ (puzzle448 4901).Wins := by no_win_search

/-- 双方的手卡（不算这张卡）和卡组都要有 2 张以上才能发动。对手发动也是回合玩家先选。暗黑界的刺客 卡其送去墓地不诱发 -/
theorem puzzle448_rules :
    let two := [clawReacher, clawReacher];
    let s := fun h d => State.setup { hand := h, deck := two ++ two }
      { monsters := [vorseRaider.toMonster], hand := [minar, minar, vorseRaider], deck := d,
        spellTraps := [handDestruction.toSet] };
    let f := fun s : State =>
      ([s.me.hand, s.opp.hand, s.me.grave, s.opp.grave], [s.me.lp, s.opp.lp, s.pending.length]);
    let kahkki := kahkkiGuerillaOfDarkWorld;
    let a := Action.activate 0 none;
    let d := fun l => Action.choose (some (.discard l));
    ((s [handDestruction, kahkki, vorseRaider, vorseRaider] (two ++ two)).run
      [a, .pass, .pass, d [0, 1], d [0, 2]]).map f =
      some ([[vorseRaider, clawReacher, clawReacher], [minar, clawReacher, clawReacher],
        [kahkki, vorseRaider, handDestruction], [minar, vorseRaider]], [8000, 8000, 0]) ∧
    ((s [handDestruction, vorseRaider] (two ++ two)).run [a]).isSome = false ∧
    ((s [handDestruction, vorseRaider, vorseRaider] [clawReacher]).run [a]).isSome = false ∧
    ((s [handDestruction, vorseRaider, vorseRaider] (two ++ two)).run [a, .pass, .pass, d [0]]).isSome = false ∧
    ((s [kahkki, vorseRaider] (two ++ two)).run
      [.toBattle, .pass, .activateSet 0 none, .pass, .pass, d [0, 1], d [1, 2]]).map f =
      some ([two, [minar, clawReacher, clawReacher], [kahkki, vorseRaider], [minar, vorseRaider, handDestruction]],
        [8000, 8000, 0]) := by decide +kernel

/-! ## 残局 449：礼物卡和武器库盗贼

手卡有革命（对手的手卡每有 1 张，给与 200 伤害），自己场上盖着礼物卡（对手把手卡全部丢弃，抽 5 张）、武器库盗贼（对手从卡组选 1 张装备
魔法卡送去墓地）和公墓炸弹（对手墓地的卡每有 1 张，给与 100 伤害）；对手的手卡只有电蛇（被对手的效果丢弃的话，抽 2 张），卡组有 8 张，
基本分 1600。

礼物卡让对手的手卡变成 5 张，电蛇再抽 2 张，一共 7 张：革命 1400。对手的墓地有电蛇；卡组里的装备魔法卡只有第 7 张的强夺，电蛇的抽卡
会把它抽走，所以武器库盗贼要先发动：强夺送去墓地，对手的墓地有 2 张，公墓炸弹 200。 -/

def puzzle449 (lp : Nat) : State :=
  State.setup { hand := [restructerRevolution],
                spellTraps := [presentCard.toSet, arsenalRobber.toSet, cemetaryBomb.toSet] }
    { lp, hand := [electricSnake],
      deck := [clawReacher, vorseRaider, summonedSkull, clawReacher, vorseRaider, summonedSkull, snatchSteal,
        clawReacher] }

theorem puzzle449_line :
    (puzzle449 1600).isLethal [.activateSet 1 none, .pass, .pass, .choose (some (.deck 6 false)), .activateSet 0 none,
      .pass, .pass, .trigger 0 none, .pass, .pass, .activateSet 0 none, .pass, .pass, .activate 0 none, .pass,
      .pass] = true := by decide

theorem puzzle449_wins : (puzzle449 1600).Wins := by win_search

theorem puzzle449_lp1601 : ¬ (puzzle449 1601).Wins := by no_win_search

/-- 礼物卡：对手没有手卡、卡组不到 5 张的话不能发动，1 回合只能发动 1 张；伊比被丢弃，自己受到 1000 伤害。武器库盗贼：对手的卡组有卡就能
发动，选哪张由对手决定，没有装备魔法卡的话什么也不做 -/
theorem puzzle449_rules :
    let s := fun t h d => State.setup { spellTraps := t } { hand := h, deck := d };
    let f := fun s : State => ([s.me.lp, s.opp.hand.length, s.opp.deck.length], s.opp.grave);
    let five := [clawReacher, clawReacher, clawReacher, clawReacher, clawReacher];
    let gift := presentCard.toSet;
    let rob := arsenalRobber.toSet;
    let a := [Action.activateSet 0 none, .pass, .pass];
    let c := Action.choose (some (.deck 1 false));
    ((s [gift, gift] [minar, vorseRaider] five).run (a ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([7000, 5, 0], [minar, vorseRaider]) ∧
    ((s [gift, gift] [vorseRaider] (five ++ five)).run (a ++ a)).isSome = false ∧
    ((s [gift] [] five).run a).isSome = false ∧
    ((s [gift] [minar] (five.drop 1)).run a).isSome = false ∧
    ((s [rob] [] [snatchSteal, blackPendant, clawReacher]).run (a ++ [c])).map f = some ([8000, 0, 2], [blackPendant]) ∧
    ((s [rob] [] [snatchSteal, monsterReborn]).run (a ++ [c])).isSome = false ∧
    ((s [rob] [] five).run (a ++ [.toBattle])).map f = some ([8000, 0, 5], []) ∧
    ((s [rob] [clawReacher] []).run a).isSome = false := by decide +kernel

/-! ## 残局 450：黑蝎盗掘团和电气金鱼

自己场上有黑蝎盗掘团（攻 1000；给与对手战斗伤害时，对手从卡组选 1 张魔法卡送去墓地）和电气金鱼（攻 100；直接攻击给与对手战斗伤害时，
对手选 1 张手卡丢弃），盖着二者一两损（双方卡组最上面 1 张送去墓地）和公墓炸弹（对手墓地的卡每有 1 张，给与 100 伤害）；对手的手卡有
利爪杀手，卡组有心变、利爪杀手和血腥魔兽人，基本分 1400。

两只都直接攻击，1100；对手的墓地有心变、丢弃的利爪杀手，再加上二者一两损的 1 张，一共 3 张：公墓炸弹 300。二者一两损要在黑蝎盗掘团的
效果之后发动，先发动的话送去墓地的是心变，黑蝎盗掘团就没有魔法卡了。 -/

def puzzle450 (lp : Nat) : State :=
  State.setup { monsters := [darkScorpionBurglars.toMonster, wattbetta.toMonster],
                spellTraps := [simultaneousLoss.toSet, cemetaryBomb.toSet], deck := [clawReacher] }
    { lp, hand := [clawReacher], deck := [changeOfHeart, clawReacher, vorseRaider] }

theorem puzzle450_line :
    (puzzle450 1400).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass, .choose (some (.deck 0 false)), .attack 1 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass, .choose (some (.hand 0 false)), .activateSet 0 none, .pass, .pass, .activateSet 0 none, .pass, .pass] =
      true := by decide

theorem puzzle450_wins : (puzzle450 1400).Wins := by win_search

theorem puzzle450_lp1401 : ¬ (puzzle450 1401).Wins := by no_win_search

/-- 黑蝎盗掘团攻击怪兽、给与战斗伤害的话也诱发，没有战斗伤害（攻击力相同）的话不诱发；对手的卡组没有魔法卡的话什么也不做。电气金鱼只有直接攻击才诱发，丢弃的是伊比的话
自己受到 1000 伤害；对手没有手卡的话什么也不做。二者一两损：双方的卡组都要有卡才能发动 -/
theorem puzzle450_rules :
    let s := fun a m h d => State.setup
      { monsters := [a], spellTraps := [simultaneousLoss.toSet], deck := [clawReacher] }
      { monsters := m, hand := h, deck := d };
    let f := fun s : State => ([s.me.lp, s.opp.lp, s.me.grave.length], s.opp.grave.map (·.name));
    let burglars := darkScorpionBurglars.toMonster;
    let watt := wattbetta.toMonster;
    let b := fun j => [Action.toBattle, .pass, .pass, .attack 0 j, .pass, .pass, .pass, .pass];
    let t := [Action.trigger 0 none, .pass, .pass];
    let loss := Action.activateSet 0 none;
    ((s burglars [akakieisu.toMonster] [] [clawReacher, trapHole, changeOfHeart]).run
      (b (some 0) ++ t)).isSome = false ∧
    ((s burglars [grenTacticianOfDarkWorld.toMonster] [] [clawReacher, trapHole, changeOfHeart]).run
      (b (some 0) ++ t ++ [.choose (some (.deck 2 false))])).map f =
      some ([8000, 7300, 0], ["心变", "暗黑界的策士 格林"]) ∧
    ((s burglars [] [] [clawReacher, trapHole]).run (b none ++ t ++ [.toMain2])).map f = some ([8000, 7000, 0], []) ∧
    ((s watt [] [minar, clawReacher] []).run
      (b none ++ t ++ [.choose (some (.hand 0 false)), .trigger 0 none, .pass, .pass])).map f =
      some ([7000, 7900, 0], ["伊比"]) ∧
    ((s watt [] [] []).run (b none ++ t ++ [.toMain2])).map f = some ([8000, 7900, 0], []) ∧
    ((s watt [] [] []).run [loss]).isSome = false ∧
    ((s watt [] [] [trapHole]).run [loss, .pass, .pass]).map f = some ([8000, 8000, 2], ["落穴"]) := by
  decide +kernel

end YuGiOh.Puzzles
