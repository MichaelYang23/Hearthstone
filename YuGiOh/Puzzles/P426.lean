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

end YuGiOh.Puzzles
