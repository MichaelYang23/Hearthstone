import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 551～575

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 551：电子召唤爆破器

自己场上有表侧表示的电子召唤爆破器（机械族怪兽特殊召唤时，给与对方 300 伤害），手卡有电子龙（机械族，攻 2100，只有对方场上有怪兽的场合可以特殊召唤）、2 张入侵蠕虫
（机械族，对方场上没有怪兽的场合可以特殊召唤）和紫翠玉龙（攻 2000）；对手场上有巨斧袭击者（攻 1700），基本分 3300。

先特殊召唤电子龙，通常召唤紫翠玉龙：电子龙破坏巨斧袭击者，紫翠玉龙直接攻击。对手场上没有怪兽了，在主要阶段 2 特殊召唤 2 只入侵蠕虫。三次特殊召唤各 300：
900 + 400 + 2000 = 3300。 -/

def puzzle551 (lp : Nat) : State :=
  State.setup { hand := [cyberDragon, hackWorm, hackWorm, alexandriteDragon],
                spellTraps := [faceUp cyberSummonBlaster] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle551_line :
    (puzzle551 3300).isLethal [.proc 0 false [], .trigger 0 none, .pass, .pass, .summon 2 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass, .toMain2, .proc 0 false [], .trigger 0 none, .pass, .pass, .proc 0 false [],
      .trigger 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle551_wins : (puzzle551 3300).Wins := by win_search

theorem puzzle551_lp3301 : ¬ (puzzle551 3301).Wins := by no_win_search

/-- 电子召唤爆破器（机械族怪兽特殊召唤时，给与对方 300 伤害）：每次特殊召唤都诱发，必须发动，不能不处理；通常召唤、特殊召唤别的种族的怪兽不诱发，
也不能自己发动。盖放着的不诱发，不过可以在特殊召唤成功时发动，同时用这个效果；只发动卡的话没有伤害，特殊召唤成功的时点过去之后、通常召唤成功时也不能这样用。
结果是（对手的基本分，自己的怪兽，自己的魔法陷阱是不是表侧表示） -/
theorem puzzle551_rules :
    let s := fun (x : SetCard) => State.setup { hand := [cyberFalcon, hackWorm, hackWorm, monsterReborn],
                                                spellTraps := [x], grave := [geminiElf] } { lp := 3000 };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.me.monsters.map (·.name), t.me.spellTraps.map (·.faceUp));
    let on := s (faceUp cyberSummonBlaster);
    let off := s cyberSummonBlaster.toSet;
    let use := Action.activateField 0 0 none;
    let sp := Action.proc 1 false [];
    let fire := [Action.trigger 0 none, .pass, .pass];
    [see on (sp :: fire), see on [sp, .pass], see on (sp :: fire ++ sp :: fire), see on [.summon 0 [], .trigger 0 none],
      see on [.activate 3 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none], see on [use],
      see off [sp, .trigger 0 none], see off [sp, use, .pass, .pass], see off [sp, .activateSet 0 none, .pass, .pass],
      see off [use], see off [.summon 0 [], use], see off [sp, .pass, .pass, use],
      see off ([sp, use, .pass, .pass] ++ sp :: fire)] =
    [some (2700, ["入侵蠕虫"], [true]), none, some (2400, ["入侵蠕虫", "入侵蠕虫"], [true]), none, none, none, none,
      some (2700, ["入侵蠕虫"], [true]), some (3000, ["入侵蠕虫"], [true]), none, none, none, some (2400, ["入侵蠕虫",
      "入侵蠕虫"], [true])] := by decide +kernel

/-- 对手场上的电子召唤爆破器也看自己的特殊召唤；双方都有的话各诱发一次，回合玩家的先发动。有王宫的通告的话照样发动，效果无效；连锁旋风把它破坏的话不处理。
对手的盗贼的七道具不能对表侧表示的卡的效果发动（那不是陷阱卡的发动），能无效盖放的电子召唤爆破器的发动。对手盖放的那张在自己特殊召唤成功时也能发动。
结果是（双方的基本分，双方的魔法陷阱） -/
theorem puzzle551_foe_rules :
    let s := fun (x y : List SetCard) => State.setup { lp := 3000, hand := [hackWorm], spellTraps := x }
      { lp := 3000, spellTraps := y };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, t.opp.lp, t.me.spellTraps.map (·.card.name), t.opp.spellTraps.map (·.card.name));
    let b := faceUp cyberSummonBlaster;
    let sp := Action.proc 0 false [];
    let go := [sp, .trigger 0 none];
    [see (s [] [b]) (go ++ [.pass, .pass]), see (s [b] [b]) (go ++ [.trigger 0 none, .pass, .pass]),
      see (s [b, faceUp royalDecree] []) (go ++ [.pass, .pass]),
      see (s [b] [mysticalSpaceTyphoon.toSet]) (go ++ [.activateSet 0 (some (.spellTrap .mine 0)), .pass, .pass]),
      see (s [b] [sevenToolsOfTheBandit.toSet]) (go ++ [.activateSet 0 none]),
      see (s [b.card.toSet] [sevenToolsOfTheBandit.toSet])
        [sp, .activateField 0 0 none, .activateSet 0 none, .pass, .pass],
      see (s [] [cyberSummonBlaster.toSet]) [sp, .pass, .activateField 0 0 none, .pass, .pass]] =
    [some (2700, 3000, [], ["电子召唤爆破器"]), some (2700, 2700, ["电子召唤爆破器"], ["电子召唤爆破器"]), some (3000, 3000,
      ["电子召唤爆破器", "王宫的通告"], []), some (3000, 3000, [], []), none, some (3000, 2000, [], []), some (2700, 3000,
      [], ["电子召唤爆破器"])] := by decide +kernel

/-- 场上有人造人-念力震慑者的话，双方的电子召唤爆破器都不诱发，换成双生精灵的话都诱发。结果是（双方的基本分，自己的怪兽） -/
theorem puzzle551_jinzo_rules :
    let s := fun (x : Card) => State.setup { lp := 3000, hand := [hackWorm], monsters := [x.toMonster],
                                             spellTraps := [faceUp cyberSummonBlaster] }
      { lp := 3000, spellTraps := [faceUp cyberSummonBlaster, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.lp, t.opp.lp, t.me.monsters.map (·.name));
    let sp := Action.proc 0 false [];
    [see (s jinzo) [sp, .trigger 0 none], see (s jinzo) [sp, .pass, .pass],
      see (s geminiElf) [sp, .trigger 0 none, .trigger 0 none, .pass, .pass]] =
    [none, some (3000, 3000, ["人造人-念力震慑者", "入侵蠕虫"]), some (2700, 2700, ["双生精灵", "入侵蠕虫"])] := by decide +kernel

/-! ## 残局 552：不死式冥界炮、生还的宝札

自己场上有表侧表示的不死式冥界炮（不死族怪兽特殊召唤到自己场上时给与对方 800 伤害，1 回合 1 次）和生还的宝札（从自己墓地特殊召唤怪兽时可以抽 1 张），手卡有死者苏生，
墓地有僵尸男孩（不死族，攻 2000）和青眼白龙（攻 3000），卡组最上面是过早的埋葬、达人僵尸（攻 1750）；对手场上有黑魔术师（攻 2500），基本分 5050。

死者苏生特殊召唤僵尸男孩：800 伤害，抽到过早的埋葬；再把青眼白龙特殊召唤，抽到达人僵尸，通常召唤。800 + 500 + 2000 + 1750 = 5050。 -/

def puzzle552 (lp : Nat) : State :=
  State.setup { hand := [monsterReborn], grave := [zombino, blueEyesWhiteDragon],
                deck := [prematureBurial, masterKyonshee, geminiElf, geminiElf],
                spellTraps := [faceUp everlivingUnderworldCannon, faceUp cardOfSafeReturn] }
    { lp, monsters := [darkMagician.toMonster] }

theorem puzzle552_line :
    (puzzle552 5050).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none,
      .trigger 0 none, .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass,
      .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle552_wins : (puzzle552 5050).Wins := by win_search

theorem puzzle552_lp5051 : ¬ (puzzle552 5051).Wins := by no_win_search

/-- 不死式冥界炮（不死族怪兽特殊召唤到自己场上时给与对方 800 伤害，1 回合 1 次，必须发动）和生还的宝札（从自己墓地特殊召唤怪兽时可以抽 1 张）：
死者苏生从自己墓地特殊召唤僵尸男孩，两个都诱发，先处理必须发动的不死式冥界炮；生还的宝札可以不发动。从对方墓地特殊召唤的话只有不死式冥界炮。第二次特殊召唤
不死族怪兽时不死式冥界炮用过了，只有生还的宝札。活死人的呼声连锁昼夜的大火灾的话，特殊召唤之后还要处理昼夜的大火灾，生还的宝札错过时点，不死式冥界炮照样发动。
结果是（对手的基本分，自己的手卡、怪兽） -/
theorem puzzle552_rules :
    let s := fun (x : List SetCard) => State.setup { hand := [monsterReborn, ookazi],
                                                     grave := [zombino, masterKyonshee], spellTraps := x,
                                                     deck := [axeRaider, geminiElf, mysticalElf] }
      { lp := 3000, grave := [zombino] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.me.hand.map (·.name), t.me.monsters.map (·.name));
    let both := [faceUp everlivingUnderworldCannon, faceUp cardOfSafeReturn, callOfTheHaunted.toSet];
    let back := fun w => [Action.activate 0 (some (.grave w 0)), .pass, .pass];
    let call := Action.activateSet 2 (some (.grave .mine 0));
    [see (s both) (back .mine ++ [.trigger 0 none, .trigger 0 none, .pass, .pass]),
      see (s both) (back .mine ++ [.trigger 1 none]), see (s both) (back .mine ++ [.pass]),
      see (s both) (back .mine ++ [.trigger 0 none, .pass, .pass, .pass]),
      see (s both) (back .opp ++ [.trigger 0 none, .trigger 0 none]),
      see (s both) (back .opp ++ [.trigger 0 none, .pass, .pass]),
      see (s both) (back .mine ++ [.trigger 0 none, .trigger 0 none, .pass, .pass, call, .pass, .pass, .trigger 0 none,
        .pass, .pass]),
      see (s both) [.activate 1 none, .pass, call, .pass, .pass, .trigger 0 none, .trigger 0 none],
      see (s both) [.activate 1 none, .pass, call, .pass, .pass, .trigger 0 none, .pass, .pass]] =
    [some (2200, ["昼夜的大火灾", "巨斧袭击者"], ["僵尸男孩"]), none, none, some (2200, ["昼夜的大火灾"], ["僵尸男孩"]), none,
      some (2200, ["昼夜的大火灾"], ["僵尸男孩"]), some (2200, ["昼夜的大火灾", "巨斧袭击者", "双生精灵"], ["僵尸男孩", "达人僵尸"]), none,
      some (1400, ["死者苏生"], ["僵尸男孩"])] := by decide +kernel

/-- 对手用活死人的呼声从自己的墓地特殊召唤达人僵尸，诱发的是对手的不死式冥界炮、生还的宝札，自己场上的不诱发；自己用死者苏生把它特殊召唤到自己场上的话反过来，
两张不死式冥界炮各诱发一次。结果是（双方的基本分，对手的手卡、怪兽） -/
theorem puzzle552_foe_rules :
    let s := fun (x y : List SetCard) => State.setup
      { hand := [monsterReborn], spellTraps := x, deck := [axeRaider, geminiElf] }
      { lp := 3000, grave := [masterKyonshee], deck := [mysticalElf, beanSoldier], spellTraps := y };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, t.opp.lp, t.opp.hand.map (·.name), t.opp.monsters.map (·.name));
    let c := faceUp everlivingUnderworldCannon;
    let d := faceUp cardOfSafeReturn;
    let call := fun i => Action.activateSet i (some (.grave .opp 0));
    let back := Action.activate 0 (some (.grave .opp 0));
    [see (s [c, d] [c, d, callOfTheHaunted.toSet]) [.toBattle, .pass, call 2, .pass, .pass, .trigger 0 none,
        .trigger 0 none, .pass, .pass],
      see (s [c, d] [callOfTheHaunted.toSet]) [.toBattle, .pass, call 0, .pass, .pass, .trigger 0 none],
      see (s [c, c] []) [back, .pass, .pass, .trigger 0 none, .trigger 0 none, .pass, .pass],
      see (s [c] [c]) [back, .pass, .pass, .trigger 0 none, .pass, .pass]] =
    [some (7200, 3000, ["圣精灵"], ["达人僵尸"]), none, some (8000, 1400, [], []), some (8000, 2200, [], [])] := by
      decide +kernel

/-! ## 残局 553：共有精神世界、光之继承

自己场上有次世代控制员（3 星调整，攻 1400）、冰（3 星，攻 800）、巨斧袭击者（4 星，攻 1700）和表侧表示的共有精神世界（自己同调召唤时给与对方 500 伤害）、
光之继承（同调召唤等成功时，场上还有别的同种类怪兽的话可以抽 1 张），额外卡组有大地之骑士 盖亚骑士（6 星，攻 2600）和废铁死亡恶魔（7 星，攻 2700），卡组最上面是昼夜的大火灾（800 伤害）；
对手场上有同调怪兽魔力人造人（攻 2400），基本分 3200。

用两只 3 星的同调召唤盖亚骑士：500 伤害；对手场上有同调怪兽，所以可以抽到昼夜的大火灾。500 + 800 + 200 + 1700 = 3200。 -/

def puzzle553 (lp : Nat) : State :=
  State.setup { monsters := [genexController.toMonster, hyo.toMonster, axeRaider.toMonster],
                extra := [gaiaKnightTheForceOfEarth, scrapArchfiend],
                deck := [ookazi, geminiElf, geminiElf],
                spellTraps := [faceUp synchRealm, faceUp heritageOfTheLight] }
    { lp, monsters := [magicalAndroid.toMonster] }

theorem puzzle553_line :
    (puzzle553 3200).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .trigger 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle553_wins : (puzzle553 3200).Wins := by win_search

theorem puzzle553_lp3201 : ¬ (puzzle553 3201).Wins := by no_win_search

/-- 共有精神世界（自己同调召唤时给与对方 500 伤害）、银河波动（自己超量召唤时给与对方 500 伤害）、光之继承（仪式、融合、同调、超量召唤时，场上还有
别的同种类怪兽的话可以抽 1 张，这个卡名 1 回合 1 次）：对手场上有同调怪兽，自己同调召唤时可以抽 1 张，超量召唤时不行；对手的同调怪兽是里侧表示的话也不行。
简易融合当作融合召唤。两张光之继承同时诱发，发动了一张之后另一张不能发动；不发动第一张的话可以发动第二张。结果是（对手的基本分，自己的手卡、怪兽） -/
theorem puzzle553_rules :
    let s := fun (x : List SetCard) (m : List Monster) => State.setup
      { monsters := [genexController.toMonster, hyo.toMonster], hand := [instantFusion],
        extra := [gaiaKnightTheForceOfEarth, leviairTheSeaDragon, charubinTheFireKnight],
        deck := [axeRaider, geminiElf], spellTraps := x } { lp := 3000, monsters := m };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.me.hand.map (·.name), t.me.monsters.map (·.name));
    let all := [faceUp synchRealm, faceUp galaxyWave, faceUp heritageOfTheLight];
    let syn := Action.extraSummon 0 [0, 1] false (.emz false);
    let xyz := Action.extraSummon 1 [0, 1] false (.emz false);
    let fus := [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 2 [] [] false .main))];
    [see (s all []) [syn, .trigger 0 none, .pass, .pass], see (s all []) [xyz, .trigger 0 none, .pass, .pass],
      see (s all [magicalAndroid.toMonster]) [syn, .trigger 0 none, .trigger 0 none, .pass, .pass],
      see (s all [magicalAndroid.toMonster]) [syn, .trigger 0 none, .pass, .pass, .pass],
      see (s all [magicalAndroid.toMonster]) [xyz, .trigger 0 none, .trigger 0 none],
      see (s all [magicalAndroid.toMonster .faceDown]) [syn, .trigger 0 none, .trigger 0 none],
      see (s [faceUp heritageOfTheLight] [charubinTheFireKnight.toMonster]) (fus ++ [.trigger 0 none, .pass, .pass]),
      see (s [faceUp heritageOfTheLight] [magicalAndroid.toMonster]) (fus ++ [.trigger 0 none]),
      see (s [faceUp heritageOfTheLight, faceUp heritageOfTheLight] [magicalAndroid.toMonster])
        [syn, .trigger 0 none, .trigger 0 none],
      see (s [faceUp heritageOfTheLight, faceUp heritageOfTheLight] [magicalAndroid.toMonster])
        [syn, .trigger 0 none, .pass, .pass, .pass]] =
    [some (2500, ["简易融合"], ["大地之骑士 盖亚骑士"]), some (2500, ["简易融合"], ["虚空海龙 利维艾尔"]), some (2500, ["简易融合", "巨斧袭击者"],
      ["大地之骑士 盖亚骑士"]), some (2500, ["简易融合"], ["大地之骑士 盖亚骑士"]), none, none, some (3000, ["巨斧袭击者"], ["次世代控制员", "冰",
      "炎之骑士 基拉"]), none, none, some (3000, ["简易融合", "巨斧袭击者"], ["大地之骑士 盖亚骑士"])] := by decide +kernel

/-! ## 残局 554：异次元的古战场-死域海、银河波动

自己基本分 500，场上有战斗橄榄球员（4 星，攻 1000）、钢铁魔人（4 星，攻 900）和表侧表示的银河波动（自己超量召唤时给与对方 500 伤害），手卡有旋风，额外卡组有宝石骑士·珍珠
（4 星怪兽 × 2 的超量怪兽，攻 2600）；对手场上有超重力网（4 星以上的怪兽不能攻击）和异次元的古战场-死域海（超量召唤的玩家受到 500 伤害），基本分 3100。

超量怪兽没有等级，超重力网挡不住它，要破坏的是异次元的古战场-死域海，不然超量召唤的时候自己就输了：500 + 2600 = 3100。破坏超重力网的话只有 1900。 -/

def puzzle554 (lp : Nat) : State :=
  State.setup { lp := 500, monsters := [battleFootballer.toMonster, golgoil.toMonster], hand := [mysticalSpaceTyphoon],
                extra := [gemKnightPearl], spellTraps := [faceUp galaxyWave] }
    { lp, spellTraps := [faceUp gravityBind, faceUp sargassoTheDDBattlefield] }

theorem puzzle554_line :
    (puzzle554 3100).isLethal [.activate 0 (some (.spellTrap .opp 1)), .pass, .pass,
      .extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle554_wins : (puzzle554 3100).Wins := by win_search

theorem puzzle554_lp3101 : ¬ (puzzle554 3101).Wins := by no_win_search

/-- 异次元的古战场-死域海（每次有玩家超量召唤，那个玩家受到 500 伤害）：谁场上的都一样，双方都有的话受到 1000 伤害。对手的银河波动不看自己的超量召唤。
连锁旋风把它破坏的话没有伤害。它必须发动。结果是（双方的基本分，自己的怪兽，对手的魔法陷阱） -/
theorem puzzle554_rules :
    let s := fun (x y : List SetCard) => State.setup
      { lp := 3000, monsters := [axeRaider.toMonster, geminiElf.toMonster], extra := [gemKnightPearl], spellTraps := x }
      { lp := 3000, spellTraps := y };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, t.opp.lp, t.me.monsters.map (·.name), t.opp.spellTraps.map (·.card.name));
    let d := faceUp sargassoTheDDBattlefield;
    let w := faceUp galaxyWave;
    let xyz := [Action.extraSummon 0 [0, 1] false (.emz false), .trigger 0 none];
    [see (s [d] []) (xyz ++ [.pass, .pass]), see (s [] [d]) (xyz ++ [.pass, .pass]),
      see (s [w] [w, d]) (xyz ++ [.trigger 0 none, .pass, .pass]),
      see (s [d] [d]) (xyz ++ [.trigger 0 none, .pass, .pass]),
      see (s [mysticalSpaceTyphoon.toSet] [d]) (xyz ++ [.activateSet 0 (some (.spellTrap .opp 0)), .pass, .pass]),
      see (s [] [d]) [.extraSummon 0 [0, 1] false (.emz false), .pass]] =
    [some (2500, 3000, ["宝石骑士·珍珠"], []), some (2500, 3000, ["宝石骑士·珍珠"], ["异次元的古战场-死域海"]), some (2500, 2500,
      ["宝石骑士·珍珠"], ["银河波动", "异次元的古战场-死域海"]), some (2000, 3000, ["宝石骑士·珍珠"], ["异次元的古战场-死域海"]), some (3000, 3000,
      ["宝石骑士·珍珠"], []), none] := by decide +kernel

/-! ## 残局 555：一点着地、冥界的宝札

自己场上有变形史莱姆（攻 400）和表侧表示的一点着地（只有 1 只怪兽从手卡特殊召唤时可以抽 1 张）、冥界的宝札（解放 2 只以上怪兽上级召唤时抽 2 张），手卡有诡术师（攻 2000，丢弃
1 张手卡可以特殊召唤）、巨大树熊（7 星，攻 2700）和火星（200 伤害），卡组最上面依次是火球（500 伤害）、过早的埋葬（付 800 基本分）、昼夜的大火灾（800 伤害）；
对手场上有恶魔召唤（攻 2500），基本分 3500。

丢弃火星特殊召唤诡术师，抽到火球；再解放诡术师和变形史莱姆召唤巨大树熊，抽到过早的埋葬和昼夜的大火灾，把诡术师特殊召唤回来：
500 + 800 + 200 + 2000 = 3500。 -/

def puzzle555 (lp : Nat) : State :=
  State.setup { monsters := [changeSlime.toMonster], hand := [theTricky, bigKoala, sparks],
                deck := [hinotama, prematureBurial, ookazi, geminiElf],
                spellTraps := [faceUp pinpointLanding, faceUp preciousCardsFromBeyond] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle555_line :
    (puzzle555 3500).isLethal [.proc 0 false [1], .trigger 0 none, .pass, .pass, .activate 1 none, .pass, .pass,
      .summon 0 [0, 1], .trigger 0 none, .pass, .pass, .activate 0 (some (.grave .mine 3)), .pass, .pass,
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle555_wins : (puzzle555 3500).Wins := by win_search

theorem puzzle555_lp3501 : ¬ (puzzle555 3501).Wins := by no_win_search

/-- 一点着地（只有 1 只怪兽从手卡特殊召唤到自己场上时可以抽 1 张，这个卡名 1 回合 1 次）：诡术师、入侵蠕虫这样按召唤规则特殊召唤的，电池人-单四型的效果从手卡特殊召唤的
都算，通常召唤不算。抽过一次之后不再诱发；第一次没有抽的话，第二次可以抽。两张同时诱发的话只能用一张。结果是自己的（手卡，怪兽） -/
theorem puzzle555_rules :
    let s := fun (x : List SetCard) => State.setup { hand := [theTricky, geminiElf, hackWorm, hackWorm, batterymanAAA,
                                                               batterymanAAA],
                                                     deck := [axeRaider, mysticalElf, beanSoldier], spellTraps := x }
      { lp := 3000 };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.hand.map (·.name), t.me.monsters.map (·.name));
    let p := faceUp pinpointLanding;
    let worm := Action.proc 2 false [];
    [see (s [p]) [.proc 0 false [0], .trigger 0 none, .pass, .pass],
      see (s [p]) [worm, .trigger 0 none, .pass, .pass, worm, .trigger 0 none],
      see (s [p]) [worm, .pass, .pass, .pass, worm, .trigger 0 none, .pass, .pass],
      see (s [p, p]) [worm, .trigger 0 none, .trigger 0 none],
      see (s [p]) [.summon 1 [], .trigger 0 none],
      see (s [p]) [.summon 4 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 4 false)), .trigger 0 none, .pass,
        .pass]] =
    [some (["入侵蠕虫", "入侵蠕虫", "电池人-单四型", "电池人-单四型", "巨斧袭击者"], ["诡术师"]), none, some (["诡术师", "双生精灵", "电池人-单四型",
      "电池人-单四型", "巨斧袭击者"], ["入侵蠕虫", "入侵蠕虫"]), none, none, some (["诡术师", "双生精灵", "入侵蠕虫", "入侵蠕虫", "巨斧袭击者"],
      ["电池人-单四型", "电池人-单四型"])] := by decide +kernel

/-- 冥界的宝札（自己解放 2 只以上怪兽上级召唤时抽 2 张）：解放 2 只召唤、盖放黑魔术师都诱发，必须发动。解放 1 只召唤恶魔召唤不诱发；特洛伊木马当作 2 只的解放
召唤巨大树熊，解放的只有 1 只，也不诱发。盖放着的不诱发。结果是自己的（手卡，怪兽） -/
theorem puzzle555_tribute_rules :
    let s := fun (c : Card) (m : List Card) (x : List SetCard) => State.setup
      { hand := [c], monsters := m.map (·.toMonster), deck := [axeRaider, mysticalElf, beanSoldier], spellTraps := x }
      { lp := 3000 };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.hand.map (·.name), t.me.monsters.map (·.name));
    let p := [faceUp preciousCardsFromBeyond];
    [see (s darkMagician [geminiElf, hyo] p) [.summon 0 [0, 1], .trigger 0 none, .pass, .pass],
      see (s darkMagician [geminiElf, hyo] p) [.set 0 [0, 1], .trigger 0 none, .pass, .pass],
      see (s darkMagician [geminiElf, hyo] p) [.summon 0 [0, 1], .pass],
      see (s summonedSkull [geminiElf, hyo] p) [.summon 0 [0], .trigger 0 none],
      see (s bigKoala [theTrojanHorse, hyo] p) [.summon 0 [0], .trigger 0 none],
      see (s bigKoala [theTrojanHorse, hyo] p) [.summon 0 [0]],
      see (s darkMagician [geminiElf, hyo] [preciousCardsFromBeyond.toSet]) [.summon 0 [0, 1], .trigger 0 none]] =
    [some (["巨斧袭击者", "圣精灵"], ["黑魔术师"]), some (["巨斧袭击者", "圣精灵"], ["黑魔术师"]), none, none, none, some ([], ["冰",
      "巨大树熊"]), none] := by decide +kernel

/-- 灵摆召唤也是从手卡特殊召唤：召唤 1 只曼陀林草龙时一点着地诱发，同时召唤 2 只时不诱发。结果是自己的（手卡，怪兽） -/
theorem puzzle555_pendulum_rules :
    let s := State.setup { hand := [mandragon, mandragon], deck := [axeRaider, geminiElf],
                           spellTraps := [fireOpalHead.toFaceUp, gallugalludTheEndlessEnigma.toFaceUp,
                                          faceUp pinpointLanding] } { lp := 3000 };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.hand.map (·.name), t.me.monsters.map (·.name));
    [see s [.pendulum [(0, false)] none, .trigger 0 none, .pass, .pass],
      see s [.pendulum [(0, false), (1, false)] none, .trigger 0 none],
      see s [.pendulum [(0, false), (1, false)] none, .pass, .pass, .toBattle]] =
    [some (["曼陀林草龙", "巨斧袭击者"], ["曼陀林草龙"]), none, some ([], ["曼陀林草龙", "曼陀林草龙"])] := by decide +kernel

/-! ## 残局 556：猛毒之牙、电气治疗、电气大炮

自己基本分 500，场上有暗黑之狂犬（兽族，攻 1900）、地雷兽（雷族，攻 1200）和表侧表示的猛毒之牙（兽族给与战斗伤害时 500 伤害）、电气治疗（雷族给与战斗伤害时回复那个数值）、
电气大炮（4 星以下的雷族召唤成功时 600 伤害，1 回合 1 次），手卡有火炎地狱（给与对方 1000 伤害，自己受到 500 伤害）和宝石骑士·黄碧（雷族，攻 1600）；对手场上有豌豆战士（攻 1400），基本分 5400。

现在发动火炎地狱的话自己也输了。先用雷族怪兽直接攻击回复基本分，在主要阶段 2 再发动：600 + 500 + 500 + 1200 + 1600 + 1000 = 5400。 -/

def puzzle556 (lp : Nat) : State :=
  State.setup { lp := 500, monsters := [madDogOfDarkness.toMonster, tripwireBeast.toMonster],
                hand := [tremendousFire, gemKnightTourmaline],
                spellTraps := [faceUp poisonFangs, faceUp wattcine, faceUp wattcannon] }
    { lp, monsters := [beanSoldier.toMonster] }

theorem puzzle556_line :
    (puzzle556 5400).isLethal [.summon 1 [], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .toMain2, .activate 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle556_wins : (puzzle556 5400).Wins := by win_search

theorem puzzle556_lp5401 : ¬ (puzzle556 5401).Wins := by no_win_search

/-- 猛毒之牙（自己的兽族怪兽给与对方战斗伤害时，给与对方 500 伤害）、电气治疗（自己的雷族怪兽给与对方战斗伤害时，回复那个数值的基本分）：直接攻击、和怪兽战斗都算，
必须发动，每次都诱发；别的种族不算，双方攻击力相同、没有伤害的话不诱发。自己的狼攻击对手的暗黑之狂犬，受到伤害的是自己，诱发的是对手的猛毒之牙。
结果是（双方的基本分，双方的怪兽） -/
theorem puzzle556_rules :
    let s := fun (m : List Card) (x : List SetCard) (o : List Card) (y : List SetCard) => State.setup
      { lp := 3000, monsters := m.map (·.toMonster), spellTraps := x }
      { lp := 5000, monsters := o.map (·.toMonster), spellTraps := y };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, t.opp.lp, t.me.monsters.map (·.name), t.opp.monsters.map (·.name));
    let all := [faceUp poisonFangs, faceUp wattcine];
    let hit := fun d => [Action.toBattle, .pass, .pass, .attack 0 d, .pass, .pass, .pass, .pass];
    [see (s [madDogOfDarkness] all [] []) (hit none ++ [.trigger 0 none, .pass, .pass]),
      see (s [tripwireBeast] all [] []) (hit none ++ [.trigger 0 none, .pass, .pass]),
      see (s [axeRaider] all [] []) (hit none ++ [.trigger 0 none]),
      see (s [madDogOfDarkness] all [beanSoldier] []) (hit (some 0) ++ [.trigger 0 none, .pass, .pass]),
      see (s [tripwireBeast] all [beanSoldier] []) (hit (some 0) ++ [.trigger 0 none]),
      see (s [wolf] all [madDogOfDarkness] [faceUp poisonFangs]) (hit (some 0) ++ [.trigger 0 none, .pass, .pass]),
      see (s [madDogOfDarkness, wolf] all [] []) (hit none ++ [.trigger 0 none, .pass, .pass, .attack 1 none,
        .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]),
      see (s [madDogOfDarkness] all [geminiElf] []) (hit (some 0) ++ [.trigger 0 none]),
      see (s [madDogOfDarkness] all [] []) (hit none ++ [.pass])] =
    [some (3000, 2600, ["暗黑之狂犬"], []), some (4200, 3800, ["地雷兽"], []), none, some (3000, 4000, ["暗黑之狂犬"], []),
      none, some (1800, 5000, [], ["暗黑之狂犬"]), some (3000, 900, ["暗黑之狂犬", "狼"], []), none, none] := by decide +kernel

/-- 电气大炮（4 星以下的雷族怪兽召唤、特殊召唤时，给与对方 600 伤害，1 回合 1 次）：电池人-单四型召唤成功时，自己的效果和电气大炮一起诱发，
特殊召唤第二只时电气大炮用过了。两张电气大炮各诱发一次。盖放的电气大炮可以在召唤成功时发动，同时用这个效果，召唤双生精灵时不行。结果是（对手的基本分，自己的怪兽，魔法陷阱是不是
表侧表示） -/
theorem puzzle556_cannon_rules :
    let s := fun (x : List SetCard) => State.setup { hand := [tripwireBeast, batterymanAAA, batterymanAAA, geminiElf],
                                                     spellTraps := x } { lp := 4000 };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.me.monsters.map (·.name), t.me.spellTraps.map (·.faceUp));
    let c := faceUp wattcannon;
    let sp := [Action.summon 1 [], .trigger 0 none, .trigger 0 none, .pass, .pass];
    [see (s [c]) [.summon 0 [], .trigger 0 none, .pass, .pass], see (s [c]) [.summon 3 [], .trigger 0 none],
      see (s [c]) (sp ++ [.choose (some (.hand 1 false))]),
      see (s [c]) (sp ++ [.choose (some (.hand 1 false)), .trigger 0 none]),
      see (s [c, c]) [.summon 0 [], .trigger 0 none, .trigger 0 none, .pass, .pass],
      see (s [wattcannon.toSet]) [.summon 0 [], .activateField 0 0 none, .pass, .pass],
      see (s [wattcannon.toSet]) [.summon 3 [], .activateField 0 0 none]] =
    [some (3400, ["地雷兽"], [true]), none, some (3400, ["电池人-单四型", "电池人-单四型"], [true]), none, some (2800, ["地雷兽"],
      [true, true]), some (3400, ["地雷兽"], [true]), none] := by decide +kernel

/-! ## 残局 557：弱者的意志、野生的咆哮

自己场上有迅捷鼯鼠（兽族，2 星，攻 1000）、狼（兽族，攻 1200）和表侧表示的野生的咆哮（自己的怪兽战斗破坏怪兽时，自己场上每有 1 只兽族给与对方 300 伤害）、弱者的意志
（自己手卡是 0 张，2 星以下的怪兽战斗破坏怪兽时抽 2 张），手卡有百兽大行进（自己场上每有 1 只兽族，自己的兽族怪兽攻击力上升 200）和银牙狼（兽族，攻 1200），卡组最上面是昼夜的大火灾（800 伤害）和
火球（500 伤害）；对手场上有豌豆战士（攻 1400）和龙僵尸（攻 1600），基本分 5300。

召唤银牙狼，再发动百兽大行进：三只各上升 600，手卡正好 0 张。迅捷鼯鼠破坏豌豆战士（200 + 900，抽 2 张），狼破坏龙僵尸（200 + 900），银牙狼直接攻击，
最后发动两张魔法：200 + 900 + 200 + 900 + 1800 + 1300 = 5300。 -/

def puzzle557 (lp : Nat) : State :=
  State.setup { monsters := [nimbleMomonga.toMonster, wolf.toMonster], hand := [theBigMarchOfAnimals, silverFang],
                deck := [ookazi, hinotama, geminiElf, geminiElf, geminiElf],
                spellTraps := [faceUp howlOfTheWild, faceUp prideOfTheWeak] }
    { lp, monsters := [beanSoldier.toMonster, dragonZombie.toMonster] }

theorem puzzle557_line :
    (puzzle557 5300).isLethal [.summon 1 [], .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .trigger 0 none, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 2 none, .pass,
      .pass, .pass, .pass, .toMain2, .activate 0 none, .pass, .pass, .activate 0 none, .pass,
      .pass] = true := by decide +kernel

theorem puzzle557_wins : (puzzle557 5300).Wins := by win_search

theorem puzzle557_lp5301 : ¬ (puzzle557 5301).Wins := by no_win_search

/-- 弱者的意志（自己手卡是 0 张，自己的 2 星以下的怪兽战斗破坏怪兽时抽 2 张）、野生的咆哮（自己的怪兽战斗破坏怪兽时，给与对方自己场上的兽族数量 × 300 伤害）：
双方同归于尽的话都不诱发；有手卡、3 星以上的怪兽破坏的话弱者的意志不诱发；野生的咆哮不管破坏的是哪一族的怪兽，没有兽族的话发动了也没有伤害，盖放着的不诱发。都必须发动。
结果是（对手的基本分，自己的手卡、怪兽） -/
theorem puzzle557_rules :
    let s := fun (m : List Card) (h : List Card) (x : List SetCard) (o : Card) => State.setup
      { monsters := m.map (·.toMonster), hand := h, deck := [axeRaider, geminiElf, mysticalElf], spellTraps := x }
      { lp := 4000, monsters := [o.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.me.hand.map (·.name), t.me.monsters.map (·.name));
    let p := [faceUp prideOfTheWeak];
    let r := [faceUp howlOfTheWild];
    let hit := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    [see (s [clownZombie] [] p clownZombie) (hit ++ [.trigger 0 none]),
      see (s [clownZombie] [] p wolf) (hit ++ [.trigger 0 none, .pass, .pass]),
      see (s [clownZombie] [wolf] p wolf) (hit ++ [.trigger 0 none]),
      see (s [axeRaider] [] p wolf) (hit ++ [.trigger 0 none]), see (s [clownZombie] [] p wolf) (hit ++ [.pass]),
      see (s [axeRaider, wolf, silverFang] [] r clownZombie) (hit ++ [.trigger 0 none, .pass, .pass]),
      see (s [nimbleMomonga, wolf] [] r changeSlime) (hit ++ [.trigger 0 none, .pass, .pass]),
      see (s [axeRaider] [] r changeSlime) (hit ++ [.trigger 0 none, .pass, .pass]),
      see (s [axeRaider, wolf] [] [howlOfTheWild.toSet] changeSlime) (hit ++ [.trigger 0 none]),
      see (s [clownZombie] [] (p ++ r) changeSlime) (hit ++ [.trigger 0 none, .trigger 0 none, .pass, .pass])] =
    [none, some (3850, ["巨斧袭击者", "双生精灵"], ["杀人小丑僵尸"]), none, none, none, some (3050, [], ["巨斧袭击者", "狼", "银牙狼"]),
      some (2800, [], ["迅捷鼯鼠", "狼"]), some (2700, [], ["巨斧袭击者"]), none, some (3050, ["巨斧袭击者", "双生精灵"],
      ["杀人小丑僵尸"])] := by decide +kernel

/-! ## 残局 558：僵尸拦路贼

自己场上有正义盟军 灯眼怪（攻 2400，对方墓地每有 1 只光属性怪兽上升 200）、人造人7号（攻 500，可以直接攻击）、异形的从者（攻 700，可以直接攻击）、巨斧袭击者（攻 1700）和表侧表示的
僵尸拦路贼（自己的怪兽给与对方战斗伤害时，对方卡组最上面 1 张送去墓地）；对手场上有冰霜腕龙（攻 2600），卡组最上面是光属性的紫翠玉龙和银河海蛇，基本分 3100。

先用能直接攻击的两只攻击，两只光属性怪兽进了墓地，灯眼怪的攻击力是 2800，破坏冰霜腕龙，巨斧袭击者再直接攻击：500 + 700 + 200 + 1700 = 3100。 -/

def puzzle558 (lp : Nat) : State :=
  State.setup { monsters := [allyOfJusticeLightGazer.toMonster, jinzo7.toMonster, servantOfCatabolism.toMonster,
                  axeRaider.toMonster],
                spellTraps := [faceUp robbinZombie] }
    { lp, monsters := [frostosaurus.toMonster], deck := [alexandriteDragon, galaxySerpent, geminiElf, geminiElf] }

theorem puzzle558_line :
    (puzzle558 3100).isLethal [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 3 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle558_wins : (puzzle558 3100).Wins := by win_search

theorem puzzle558_lp3101 : ¬ (puzzle558 3101).Wins := by no_win_search

/-- 僵尸拦路贼（自己的怪兽给与对方战斗伤害时，对方卡组最上面 1 张送去墓地）：每次都诱发；战斗中受到伤害的是自己的话，诱发的是对手的僵尸拦路贼。昼夜的大火灾的效果伤害不算，
盖放着的不诱发。伤害步骤里对手不能发动旋风来连锁。结果是（双方的基本分，双方的卡组） -/
theorem puzzle558_rules :
    let s := fun (x : List SetCard) (y : List SetCard) => State.setup
      { lp := 4000, monsters := [axeRaider.toMonster, hyo.toMonster], spellTraps := x, hand := [ookazi],
        deck := [beanSoldier, wolf] }
      { lp := 4000, monsters := [beanSoldier.toMonster], deck := [geminiElf, mysticalElf, darkMagician],
        spellTraps := y };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, t.opp.lp, t.me.deck.map (·.name), t.opp.deck.map (·.name));
    let z := [faceUp robbinZombie];
    let hit := fun i d => [Action.attack i d, .pass, .pass, .pass, .pass];
    let go := [Action.toBattle, .pass, .pass];
    [see (s z []) (go ++ hit 0 (some 0) ++ [.trigger 0 none, .pass, .pass]),
      see (s z []) (go ++ hit 0 (some 0) ++ [.trigger 0 none, .pass, .pass] ++ hit 1 none ++
        [.trigger 0 none, .pass, .pass]),
      see (s z []) (go ++ hit 1 (some 0) ++ [.trigger 0 none]),
      see (s z z) (go ++ hit 1 (some 0) ++ [.trigger 0 none, .pass, .pass]),
      see (s z []) [.activate 0 none, .pass, .pass, .trigger 0 none],
      see (s [robbinZombie.toSet] []) (go ++ hit 0 (some 0) ++ [.trigger 0 none]),
      see (s z [mysticalSpaceTyphoon.toSet]) (go ++ hit 0 (some 0) ++
        [.trigger 0 none, .activateSet 0 (some (.spellTrap .mine 0))])] =
    [some (4000, 3700, ["豌豆战士", "狼"], ["圣精灵", "黑魔术师"]), some (4000, 2900, ["豌豆战士", "狼"], ["黑魔术师"]), none,
      some (3400, 4000, ["狼"], ["双生精灵", "圣精灵", "黑魔术师"]), none, none, none] := by decide +kernel

/-! ## 残局 559：增援部队

自己场上有冰（战士族，攻 800）、双生精灵（攻 1900）和表侧表示的增援部队（自己的战士族怪兽攻击宣言时，可以从手卡特殊召唤 1 只 4 星以下的战士族怪兽，1 回合 1 次），手卡有巨斧袭击者
（战士族，攻 1700）和战士 戴·格雷法（战士族，攻 1700）；对手场上有龙僵尸（攻 1600）和盖放的炸裂装甲（破坏攻击的怪兽），基本分 2600。

通常召唤一只战士族，双生精灵破坏龙僵尸，再用战士族怪兽直接攻击，把手卡的另一只叫出来接着攻击。炸裂装甲不管什么时候发动都只能破坏一只攻击的怪兽。 -/

def puzzle559 (lp : Nat) : State :=
  State.setup { monsters := [hyo.toMonster, geminiElf.toMonster], hand := [axeRaider, warriorDaiGrepher],
                spellTraps := [faceUp reinforcementOfTheArmysTroops] }
    { lp, monsters := [dragonZombie.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle559_line :
    (puzzle559 2600).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .pass, .attack 2 none, .trigger 0 none,
      .pass, .pass, .choose (some (.hand 0 false)), .pass, .pass] = true := by decide +kernel

theorem puzzle559_wins : (puzzle559 2600).Wins := by win_search

theorem puzzle559_lp2601 : ¬ (puzzle559 2601).Wins := by no_win_search

/-- 增援部队（自己的战士族怪兽攻击宣言时、被选为攻击对象时，可以从手卡特殊召唤 1 只 4 星以下的战士族怪兽，这个卡名 1 回合 1 次）：特殊召唤出来的怪兽这个战斗阶段还能攻击，
表示形式可以选。不能特殊召唤不死族的铠武者僵尸；兽族的暗黑之狂犬攻击不诱发；特殊召唤出来的巨斧袭击者攻击时已经用过了；场上有两张的话也只能用一次；盖放着的永续魔法不诱发。
结果是（对手的基本分，自己的手卡，自己的怪兽和表示形式） -/
theorem puzzle559_rules :
    let s := fun (m : List Card) (x : List SetCard) => State.setup
      { monsters := m.map (·.toMonster), hand := [axeRaider, armoredZombie, hyo], spellTraps := x } { lp := 4000 };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.me.hand.map (·.name), t.me.monsters.map fun m => (m.name, m.pos));
    let r := faceUp reinforcementOfTheArmysTroops;
    let go := [Action.toBattle, .pass, .pass, .attack 0 none];
    let call := fun i d => [Action.trigger 0 none, .pass, .pass, .choose (some (.hand i d))];
    [see (s [hyo] [r]) (go ++ call 0 false ++ [.pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]),
      see (s [hyo] [r]) (go ++ call 2 true ++ [.pass, .pass]),
      see (s [hyo] [r]) (go ++ call 1 false),
      see (s [hyo] [r]) (go ++ [.pass, .pass, .pass, .pass, .pass]),
      see (s [madDogOfDarkness] [r]) (go ++ [.trigger 0 none]),
      see (s [hyo] [r]) (go ++ call 0 false ++ [.pass, .pass, .attack 1 none, .trigger 0 none]),
      see (s [hyo] [r, r]) (go ++ [.trigger 0 none, .trigger 0 none]),
      see (s [hyo] [reinforcementOfTheArmysTroops.toSet]) (go ++ [.trigger 0 none])] =
    [some (1500, ["铠武者僵尸", "冰"], [("冰", .attack), ("巨斧袭击者", .attack)]), some (3200, ["巨斧袭击者", "铠武者僵尸"], [("冰",
      .attack), ("冰", .defense)]), none, some (3200, ["巨斧袭击者", "铠武者僵尸", "冰"], [("冰", .attack)]), none, none,
      none, none] := by decide +kernel

/-- 自己攻击对手的战士族怪兽冰时，对手场上的增援部队诱发，可以从手卡特殊召唤，也可以不用；攻击兽族的狼不诱发。
特殊召唤了的话对手场上的怪兽变了，要重新选择攻击对象，这里还是选冰。结果是对手的（基本分，手卡，怪兽） -/
theorem puzzle559_foe_rules :
    let s := fun (m : Card) => State.setup { monsters := [madDogOfDarkness.toMonster] }
      { lp := 4000, monsters := [m.toMonster], hand := [axeRaider, hyo],
        spellTraps := [faceUp reinforcementOfTheArmysTroops] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.opp.hand.map (·.name), t.opp.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass, .attack 0 (some 0)];
    [see (s hyo) (go ++ [.trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)), .attack 0 (some 0),
        .pass, .pass, .pass, .pass]),
      see (s hyo) (go ++ [.pass, .pass, .pass, .pass, .pass]), see (s wolf) (go ++ [.trigger 0 none])] =
    [some (2900, ["冰"], ["巨斧袭击者"]), some (2900, ["巨斧袭击者", "冰"], []), none] := by decide +kernel

/-! ## 残局 560：垃圾睡眠（对方的）

自己场上有巨斧袭击者（攻 1700）和冰（攻 800），手卡有双生精灵（攻 1900）和旋风；对手场上有里侧表示的恶魔召唤（攻 2500，守 1200）和表侧表示的垃圾睡眠（对方召唤怪兽时，可以把
自己场上里侧表示的怪兽全部变成表侧攻击表示），基本分 2700。

直接召唤双生精灵的话，恶魔召唤变成攻击表示，攻 2500，打不过。先用旋风破坏垃圾睡眠（或者等它的效果发动时连锁），再召唤双生精灵：巨斧袭击者破坏守备力 1200 的恶魔召唤，
另外两只直接攻击，800 + 1900 = 2700。 -/

def puzzle560 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster, hyo.toMonster], hand := [geminiElf, mysticalSpaceTyphoon] }
    { lp, monsters := [summonedSkull.toMonster .faceDown], spellTraps := [faceUp junkSleep] }

theorem puzzle560_line :
    (puzzle560 2700).isLethal [.activate 1 (some (.spellTrap .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle560_wins : (puzzle560 2700).Wins := by win_search

theorem puzzle560_lp2701 : ¬ (puzzle560 2701).Wins := by no_win_search

/-- 垃圾睡眠（对方召唤、特殊召唤怪兽时，可以把自己场上里侧表示的怪兽全部变成表侧攻击表示，这个卡名 1 回合 1 次）：自己召唤机械猎鹰，对手发动的话，对手的死亡树熊、骸骨天使都
变成攻击表示，两个反转效果都发动（自己手卡 2 张，受到 800 伤害；对手抽 1 张），自己的里侧表示怪兽不变。对手可以不发动；第一次不发动的话，第二次召唤时可以发动。
自己场上的不看自己的召唤；盖放怪兽不诱发。盖放的垃圾睡眠可以在对方召唤成功时发动，同时用这个效果。有两张的话也只能用一次。
结果是（双方的基本分和对手的手卡数量，双方的怪兽和表示形式） -/
theorem puzzle560_rules :
    let s := fun (c : Card) (x y : List SetCard) => State.setup
      { lp := 4000, hand := [c, geminiElf, theTricky], monsters := [axeRaider.toMonster, desKoala.toMonster .faceDown],
        spellTraps := x }
      { lp := 4000, monsters := [desKoala.toMonster .faceDown, skelengel.toMonster .faceDown], hand := [ookazi],
        deck := [wolf], spellTraps := y };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp, t.opp.hand.length], (t.me.monsters ++ t.opp.monsters).map fun m => (m.name, m.pos));
    let j := [faceUp junkSleep];
    let up := [Action.trigger 0 none, .pass, .pass, .trigger 0 none, .trigger 0 none, .pass, .pass];
    [see (s cyberFalcon [] j) (.summon 0 [] :: up), see (s cyberFalcon [] j) [.summon 0 [], .pass, .pass, .pass],
      see (s cyberFalcon j []) [.summon 0 [], .trigger 0 none], see (s cyberFalcon [] j) (.proc 2 false [0] :: up),
      see (s cyberFalcon [] j) [.set 0 [], .trigger 0 none],
      see (s cyberFalcon [] [junkSleep.toSet]) (.summon 0 [] :: .pass :: .activateField 0 0 none :: up.tail),
      see (s cyberFalcon [] j) (.summon 0 [] :: .pass :: .pass :: .pass :: .proc 1 false [0] :: up),
      see (s cyberFalcon [] (j ++ j)) [.summon 0 [], .trigger 0 none, .trigger 0 none]] =
    [some ([3200, 4000, 2], [("巨斧袭击者", .attack), ("死亡树熊", .faceDown), ("机械猎鹰", .attack), ("死亡树熊", .attack),
      ("骸骨天使", .attack)]), some ([4000, 4000, 1], [("巨斧袭击者", .attack), ("死亡树熊", .faceDown), ("机械猎鹰", .attack),
      ("死亡树熊", .faceDown), ("骸骨天使", .faceDown)]), none, some ([3600, 4000, 2], [("巨斧袭击者", .attack), ("死亡树熊",
      .faceDown), ("诡术师", .attack), ("死亡树熊", .attack), ("骸骨天使", .attack)]), none, some ([3200, 4000, 2],
      [("巨斧袭击者", .attack), ("死亡树熊", .faceDown), ("机械猎鹰", .attack), ("死亡树熊", .attack), ("骸骨天使", .attack)]),
      some ([4000, 4000, 2], [("巨斧袭击者", .attack), ("死亡树熊", .faceDown), ("机械猎鹰", .attack), ("诡术师", .attack),
      ("死亡树熊", .attack), ("骸骨天使", .attack)]), none] := by decide +kernel

/-- 「对方召唤」看的是谁进行的召唤，不看召唤到谁的场上：自己的鼠骨反转，把 3 只衍生物特殊召唤到对手场上，自己的垃圾睡眠不诱发，对手的垃圾睡眠诱发。对手用活死人的呼声
特殊召唤巨斧袭击者，自己的垃圾睡眠诱发，对手的不诱发。结果是（双方的手卡数量，双方的怪兽和表示形式） -/
theorem puzzle560_side_rules :
    let s := fun (x y : List SetCard) => State.setup
      { lp := 4000, monsters := [chewbone.toMonster .faceDown, skelengel.toMonster .faceDown], deck := [wolf],
        spellTraps := x }
      { lp := 4000, monsters := [skelengel.toMonster .faceDown], grave := [axeRaider], deck := [wolf],
        spellTraps := y };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.hand.length, t.opp.hand.length, (t.me.monsters ++ t.opp.monsters).map fun m => (m.name, m.pos));
    let j := faceUp junkSleep;
    let bone := [Action.changePosition 0, .trigger 0 none, .pass, .pass];
    [see (s [j] []) bone, see (s [j] []) (bone ++ [.trigger 0 none]),
      see (s [] [j]) (bone ++ [.trigger 0 none, .pass, .pass, .trigger 0 none, .pass, .pass]),
      see (s [j] [callOfTheHaunted.toSet]) [.toBattle, .pass, .activateSet 0 (some (.grave .opp 0)), .pass, .pass,
        .trigger 0 none, .pass, .pass],
      see (s [] [callOfTheHaunted.toSet, j]) [.toBattle, .pass, .activateSet 0 (some (.grave .opp 0)), .pass, .pass,
        .trigger 0 none]] =
    [some (0, 0, [("鼠骨", .attack), ("骸骨天使", .faceDown), ("骸骨天使", .faceDown), ("小鼠骨衍生物", .defense), ("小鼠骨衍生物",
      .defense), ("小鼠骨衍生物", .defense)]), none, some (0, 1, [("鼠骨", .attack), ("骸骨天使", .faceDown), ("骸骨天使",
      .attack), ("小鼠骨衍生物", .defense), ("小鼠骨衍生物", .defense), ("小鼠骨衍生物", .defense)]), some (0, 0, [("鼠骨",
      .attack), ("骸骨天使", .attack), ("骸骨天使", .faceDown), ("巨斧袭击者", .attack)]), none] := by decide +kernel

/-! ## 残局 561：科技属 超图书馆员

自己场上有科技属 超图书馆员（攻 2400，别的怪兽同调召唤成功时抽 1 张）、银河海蛇（2 星调整，攻 1000）和冰（3 星，攻 800），额外卡组有魔力人造人（5 星，攻 2400）和
废铁死亡恶魔（7 星，攻 2700），卡组最上面是昼夜的大火灾（800 伤害）；对手场上有双生精灵（攻 1900），基本分 3700。

用银河海蛇和冰同调召唤魔力人造人，抽到昼夜的大火灾：800 + 500 + 2400 = 3700。用超图书馆员当素材召唤废铁死亡恶魔的话抽不到卡。 -/

def puzzle561 (lp : Nat) : State :=
  State.setup { monsters := [tGHyperLibrarian.toMonster, galaxySerpent.toMonster, hyo.toMonster],
                extra := [magicalAndroid, scrapArchfiend], deck := [ookazi, geminiElf, geminiElf] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle561_line :
    (puzzle561 3700).isLethal [.extraSummon 0 [1, 2] false, .trigger 0 none, .pass, .pass, .activate 0 none,
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle561_wins : (puzzle561 3700).Wins := by win_search

theorem puzzle561_lp3701 : ¬ (puzzle561 3701).Wins := by no_win_search

/-- 科技属 超图书馆员（别的怪兽同调召唤成功时，自己抽 1 张）：不管是谁的同调召唤都诱发，必须发动；双方场上都有的话各诱发一次，回合玩家的先发动。里侧表示的不诱发；
它自己当了同调素材、已经不在场上的话不诱发，按召唤规则特殊召唤的入侵蠕虫不是同调召唤。对手连锁雷破把它破坏、连锁月之书把它变成里侧表示的话，都抽不了卡。
结果是（双方的手卡，自己的怪兽） -/
theorem puzzle561_rules :
    let s := fun (x y : List Monster) (z : List SetCard) => State.setup
      { monsters := x, extra := [magicalAndroid, scrapArchfiend], hand := [hackWorm], deck := [geminiElf, ookazi] }
      { monsters := y, spellTraps := z, hand := [axeRaider], deck := [mysticalElf, sparks] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand.map (·.name), t.opp.hand.map (·.name)], t.me.monsters.map (·.name));
    let lib := tGHyperLibrarian.toMonster;
    let two := [galaxySerpent.toMonster, hyo.toMonster];
    let go := fun x k => [Action.extraSummon k x false, .trigger 0 none];
    let end2 := [Action.pass, .pass];
    [see (s (two ++ [lib]) [] []) (go [0, 1] 0 ++ end2),
      see (s (two ++ [lib]) [] []) [.extraSummon 0 [0, 1] false, .pass],
      see (s two [lib] []) (go [0, 1] 0 ++ end2), see (s two [tGHyperLibrarian.toMonster .faceDown] []) (go [0, 1] 0),
      see (s (two ++ [lib]) [lib] []) (go [0, 1] 0 ++ [.trigger 0 none] ++ end2),
      see (s (lib :: two) [] []) (go [0, 1] 1), see (s (lib :: two) [] []) [.proc 0 false [], .trigger 0 none],
      see (s (two ++ [lib]) [] [raigekiBreak.toSet])
        (go [0, 1] 0 ++ [.activateSet 0 (some (.monster .mine 0)) [0]] ++ end2),
      see (s (two ++ [lib]) [] [bookOfMoon.toSet])
        (go [0, 1] 0 ++ [.activateSet 0 (some (.monster .mine 0))] ++ end2)] =
    [some ([["入侵蠕虫", "双生精灵"], ["巨斧袭击者"]], ["科技属 超图书馆员", "魔力人造人"]), none, some ([["入侵蠕虫"], ["巨斧袭击者", "圣精灵"]],
      ["魔力人造人"]), none, some ([["入侵蠕虫", "双生精灵"], ["巨斧袭击者", "圣精灵"]], ["科技属 超图书馆员", "魔力人造人"]), none, none,
      some ([["入侵蠕虫"], []], ["魔力人造人"]), some ([["入侵蠕虫"], ["巨斧袭击者"]], ["科技属 超图书馆员", "魔力人造人"])] := by decide +kernel

/-- 神海龙 基希尔诺顿（场上表侧表示的 3 星以下的怪兽送去墓地时，攻击力变成 3000）：战斗破坏、为上级召唤解放、被雷击破坏都算，双方的怪兽都算，必须发动；
4 星的不算。里侧表示的怪兽被攻击时先翻开，所以算；被雷击破坏时还是里侧表示，不算。结果是（对手的基本分，自己的怪兽和攻击力） -/
theorem puzzle561_dragon_rules :
    let s := fun (y : List Monster) => State.setup
      { monsters := [seaDragonLordGishilnodon.toMonster, silverFang.toMonster, geminiElf.toMonster],
        hand := [summonedSkull, raigeki] }
      { monsters := y };
    let see := fun (a : State) l => (a.run l).map fun t => (t.opp.lp, t.me.monsters.map (·.name), t.atksOf .mine);
    let hit := fun i j => [Action.toBattle, .pass, .pass, .attack i (some j), .pass, .pass, .pass, .pass];
    let end2 := [Action.trigger 0 none, .pass, .pass];
    [see (s [jerryBeansMan.toMonster]) (hit 0 0 ++ end2), see (s [jerryBeansMan.toMonster]) (hit 0 0 ++ [.pass]),
      see (s [axeRaider.toMonster]) (hit 0 0 ++ [.trigger 0 none]),
      see (s [axeRaider.toMonster]) (hit 1 0 ++ end2),
      see (s [silverFang.toMonster .faceDown]) (hit 2 0 ++ end2),
      see (s []) (.summon 0 [1] :: end2), see (s []) [.summon 0 [2], .trigger 0 none],
      see (s [silverFang.toMonster, axeRaider.toMonster]) ([.activate 1 none, .pass, .pass] ++ end2),
      see (s [silverFang.toMonster .faceDown, axeRaider.toMonster]) [.activate 1 none, .pass, .pass, .trigger 0 none]] =
    [some (7450, ["神海龙 基希尔诺顿", "银牙狼", "双生精灵"], [3000, 1200, 1900]), none, none, some (8000, ["神海龙 基希尔诺顿",
      "双生精灵"], [3000, 1900]), some (8000, ["神海龙 基希尔诺顿", "银牙狼", "双生精灵"], [3000, 1200, 1900]), some (8000,
      ["神海龙 基希尔诺顿", "双生精灵", "恶魔召唤"], [3000, 1900, 2500]), none, some (8000, ["神海龙 基希尔诺顿", "银牙狼", "双生精灵"], [3000,
      1200, 1900]), none] := by decide +kernel

/-! ## 残局 562：次世代太阳能人

自己场上有次世代博士（攻 1500，解放 1 只次世代控制员可以破坏场上 1 张卡）、次世代控制员（攻 1400）、次世代中子人（攻 1800），手卡有次世代太阳能人（7 星，攻 2500，解放 1 只
「次世代」怪兽就能上级召唤；自己场上的「次世代」怪兽送去墓地时给与对方 500 伤害）；对手场上有青眼白龙（攻 3000），基本分 4500。

解放次世代中子人召唤次世代太阳能人，再用次世代博士的效果解放次世代控制员，破坏青眼白龙：500 + 1500 + 2500 = 4500。 -/

def puzzle562 (lp : Nat) : State :=
  State.setup { monsters := [genexDoctor.toMonster, genexController.toMonster, genexNeutron.toMonster],
                hand := [genexSolar] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle562_line :
    (puzzle562 4500).isLethal [.summon 0 [2], .pass, .pass, .ignite 0 [1] (some (.monster .opp 0)), .pass,
      .pass, .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle562_wins : (puzzle562 4500).Wins := by win_search

theorem puzzle562_lp4501 : ¬ (puzzle562 4501).Wins := by no_win_search

/-- 次世代太阳能人（自己场上的「次世代」怪兽送去墓地时，给与对方 500 伤害）：为加农炮兵的效果解放、为上级召唤解放、当作同调素材、战斗破坏都算，必须发动；
别的怪兽、它自己、对手场上的「次世代」怪兽不算。它可以只解放 1 只「次世代」怪兽来上级召唤，解放双生精灵 1 只的话不行。结果是（对手的基本分，自己的怪兽） -/
theorem puzzle562_rules :
    let s := fun (x y : List Card) => State.setup
      { monsters := x.map (·.toMonster), hand := [genexSolar, raigeki], extra := [gaiaKnightTheForceOfEarth] }
      { monsters := y.map (·.toMonster) };
    let see := fun (a : State) l => (a.run l).map fun t => (t.opp.lp, t.me.monsters.map (·.name));
    let a := s [genexSolar, genexNeutron, cannonSoldier, geminiElf] [];
    let b := s [genexSolar, genexController, hyo, axeRaider] [genexNeutron, blueEyesWhiteDragon];
    let end2 := [Action.trigger 0 none, .pass, .pass];
    [see a ([.ignite 2 [1] none, .pass, .pass] ++ end2), see a [.ignite 2 [1] none, .pass, .pass, .pass],
      see a [.ignite 2 [3] none, .pass, .pass, .trigger 0 none], see a [.ignite 2 [3] none, .pass, .pass],
      see a [.ignite 2 [0] none, .pass, .pass, .trigger 0 none],
      see a (.summon 0 [1] :: end2), see a [.summon 0 [0], .trigger 0 none], see a [.summon 0 [3]],
      see b (.extraSummon 0 [1, 2] false :: end2),
      see b ([.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass] ++ end2),
      see b [.activate 1 none, .pass, .pass, .trigger 0 none]] =
    [some (7000, ["次世代太阳能人", "加农炮兵", "双生精灵"]), none, none, some (7500, ["次世代太阳能人", "次世代中子人", "加农炮兵"]), none,
      some (7500, ["次世代太阳能人", "加农炮兵", "双生精灵", "次世代太阳能人"]), none, none, some (7500, ["次世代太阳能人", "巨斧袭击者",
      "大地之骑士 盖亚骑士"]), some (7500, ["次世代太阳能人", "冰", "巨斧袭击者"]), none] := by decide +kernel

/-! ## 残局 563：盟军·次世代轰击兵

自己场上有盟军·次世代轰击兵（攻 1000，通常召唤暗属性怪兽成功时可以破坏对方场上 1 张卡）和巨斧袭击者（攻 1700），手卡有机械士兵（5 星，暗属性，攻 1500）和暗黑之狂犬
（4 星，暗属性，攻 1900）；对手场上有黑魔术师（攻 2500）和盖放的炸裂装甲（破坏攻击的怪兽），基本分 2700。

召唤暗黑之狂犬，破坏黑魔术师，三只怪兽直接攻击。炸裂装甲最多挡住暗黑之狂犬：1000 + 1700 = 2700。 -/

def puzzle563 (lp : Nat) : State :=
  State.setup { monsters := [genexAllyCrusher.toMonster, axeRaider.toMonster],
                hand := [cyberSoldier, madDogOfDarkness] }
    { lp, monsters := [darkMagician.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle563_line :
    (puzzle563 2700).isLethal [.summon 1 [], .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle563_wins : (puzzle563 2700).Wins := by win_search

theorem puzzle563_lp2701 : ¬ (puzzle563 2701).Wins := by no_win_search

/-- 盟军·次世代轰击兵（自己通常召唤暗属性怪兽成功时，可以破坏对方场上 1 张卡，1 回合 1 次）：不用解放的召唤、上级召唤都诱发，可以不发动，只能选对方场上的卡。
召唤地属性的巨斧袭击者、盖放怪兽、按召唤规则特殊召唤入侵蠕虫、召唤它自己、把它解放来召唤时不诱发，对手场上的也不看自己的召唤。场上有两只的话各诱发一次。
结果是双方的怪兽 -/
theorem puzzle563_rules :
    let s := fun (x : List Card) (y : List Monster) => State.setup
      { monsters := x.map (·.toMonster), hand := [genexAllyCrusher, axeRaider, cyberSoldier, hackWorm] }
      { monsters := y, spellTraps := [sparks.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.opp.monsters.map (·.name));
    let e := fun x => s x [darkMagician.toMonster .faceDown];
    let hit := [Action.trigger 0 (some (.monster .opp 0)), .pass, .pass];
    [see (e [genexAllyCrusher, wolf]) (.summon 0 [] :: hit), see (e [genexAllyCrusher, wolf]) (.summon 2 [1] :: hit),
      see (e [genexAllyCrusher, wolf]) [.summon 0 [], .pass, .pass, .pass],
      see (e [genexAllyCrusher, wolf]) [.summon 0 [], .trigger 0 (some (.monster .mine 1))],
      see (e [genexAllyCrusher, wolf]) (.summon 1 [] :: hit), see (e [genexAllyCrusher, wolf]) (.set 0 [] :: hit),
      see (e [wolf]) (.summon 0 [] :: hit), see (e [genexAllyCrusher, wolf]) (.summon 2 [0] :: hit),
      see (e [genexAllyCrusher, genexAllyCrusher]) [.summon 0 [], .trigger 0 (some (.monster .opp 0)),
        .trigger 0 (some (.monster .opp 0)), .pass, .pass],
      see (s [genexAllyCrusher] []) [.summon 0 [], .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass],
      see (s [genexAllyCrusher] []) [.proc 3 false [], .trigger 0 (some (.spellTrap .opp 0))],
      see (s [wolf] [genexAllyCrusher.toMonster]) (.summon 0 [] :: hit)] =
    [some (["盟军·次世代轰击兵", "狼", "盟军·次世代轰击兵"], []), some (["盟军·次世代轰击兵", "机械士兵"], []), some (["盟军·次世代轰击兵", "狼",
      "盟军·次世代轰击兵"], ["黑魔术师"]), none, none, none, none, none, some (["盟军·次世代轰击兵", "盟军·次世代轰击兵", "盟军·次世代轰击兵"], []),
      some (["盟军·次世代轰击兵", "盟军·次世代轰击兵"], []), none, none] := by decide +kernel

/-! ## 残局 564：补给部队、逆火

自己场上有火山先生（炎属性，攻 2100）、炎狱护卫龙（炎属性，攻 100）和表侧表示的补给部队（自己场上的怪兽被破坏时抽 1 张，1 回合 1 次）、逆火（自己场上的炎属性怪兽被破坏时给与对方
500 伤害），手卡有黑洞，卡组最上面是昼夜的大火灾（800 伤害）；对手场上有恶魔召唤（攻 2500），基本分 1800。

两只同时被黑洞破坏的话逆火只诱发一次。先让炎狱护卫龙攻击恶魔召唤，被战斗破坏，在主要阶段 2 再用黑洞破坏火山先生：500 + 500 + 800 = 1800。 -/

def puzzle564 (lp : Nat) : State :=
  State.setup { monsters := [mrVolcano.toMonster, flamvellGuard.toMonster], hand := [darkHole],
                deck := [ookazi, geminiElf, geminiElf], spellTraps := [faceUp supplySquad, faceUp backfire] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle564_line :
    (puzzle564 1800).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .trigger 0 none, .pass, .pass, .toMain2, .activate 0 none, .pass, .pass, .trigger 0 none,
      .pass, .pass, .activate 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle564_wins : (puzzle564 1800).Wins := by win_search

theorem puzzle564_lp1801 : ¬ (puzzle564 1801).Wins := by no_win_search

/-- 补给部队（自己场上的怪兽被破坏时，自己抽 1 张，1 回合 1 次）和逆火（自己场上表侧表示的炎属性怪兽被破坏送去自己墓地时，给与对方 500 伤害）：黑洞同时破坏两只，各诱发一次，
都必须发动；第二次被破坏时补给部队用过了，逆火还能诱发。解放不是破坏。里侧表示的火山先生、用心变拿来的对手的火山先生（送去的是对手的墓地）被破坏时只有补给部队诱发。
盖放着的补给部队不诱发；有王宫的通告的话逆火照样发动，效果无效。结果是（对手的基本分，自己的手卡） -/
theorem puzzle564_rules :
    let s := fun (x : List Monster) (z : List SetCard) => State.setup
      { monsters := x, hand := [darkHole, summonedSkull, changeOfHeart], deck := [ookazi, geminiElf, sparks],
        spellTraps := z }
      { monsters := [mrVolcano.toMonster, summonedSkull.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.opp.lp, t.me.hand.map (·.name));
    let up := [faceUp supplySquad, faceUp backfire];
    let two := [flamvellGuard.toMonster, mrVolcano.toMonster];
    let end2 := [Action.pass, .pass];
    let hole := [Action.activate 0 none, .pass, .pass];
    let hit := fun i j => [Action.attack i (some j), .pass, .pass, .pass, .pass];
    let t0 := [Action.trigger 0 none];
    let take := [Action.activate 2 (some (.take .opp 0 .main)), .pass, .pass];
    [see (s two up) (hole ++ t0 ++ t0 ++ end2), see (s two up) (hole ++ t0 ++ t0 ++ t0),
      see (s two up) (hole ++ [.pass]),
      see (s two up) (.toBattle :: end2 ++ hit 0 0 ++ t0 ++ t0 ++ end2 ++ hit 0 1 ++ t0 ++ end2),
      see (s two up) (.toBattle :: end2 ++ hit 0 0 ++ t0 ++ t0 ++ end2 ++ hit 0 1 ++ t0 ++ t0),
      see (s two up) (.summon 1 [0] :: t0),
      see (s [mrVolcano.toMonster .faceDown] up) (hole ++ t0 ++ end2),
      see (s [mrVolcano.toMonster .faceDown] up) (hole ++ t0 ++ t0),
      see (s [] up) (take ++ hole ++ t0 ++ end2),
      see (s [] up) (take ++ hole ++ t0 ++ t0),
      see (s two [supplySquad.toSet]) (hole ++ t0),
      see (s two (up ++ [faceUp royalDecree])) (hole ++ t0 ++ t0 ++ end2)] =
    [some (7500, ["恶魔召唤", "心变", "昼夜的大火灾"]), none, none, some (7000, ["黑洞", "恶魔召唤", "心变", "昼夜的大火灾"]), none, none,
      some (8000, ["恶魔召唤", "心变", "昼夜的大火灾"]), none, some (8000, ["恶魔召唤", "昼夜的大火灾"]), none, none, some (8000,
      ["恶魔召唤", "心变", "昼夜的大火灾"])] := by decide +kernel

/-- 连锁诱爆（对方场上的怪兽被对方自己的卡的效果破坏时，可以选场上 1 张卡破坏，1 回合 1 次）：对手用误爆破坏自己的狼，自己的连锁诱爆诱发，可以不发动，有两张的话各诱发一次；
战斗破坏、被自己的黑洞破坏的话不诱发。反过来，自己用黑洞把自己的怪兽也破坏了，对手的连锁诱爆诱发，用雷击的话不诱发。对手的补给部队两种都诱发，必须发动的先处理。
结果是（双方的怪兽和对手的手卡，对手的魔法陷阱数量） -/
theorem puzzle564_foe_rules :
    let s := fun (x y : List SetCard) => State.setup
      { monsters := [axeRaider.toMonster, geminiElf.toMonster], hand := [raigeki, darkHole], spellTraps := x }
      { monsters := [wolf.toMonster, blueEyesWhiteDragon.toMonster], spellTraps := y, deck := [ookazi, sparks] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.name), t.opp.monsters.map (·.name), t.opp.hand.map (·.name)], t.opp.spellTraps.length);
    let ci := faceUp chainIgnition;
    let end2 := [Action.pass, .pass];
    let boom := [Action.toBattle, .pass, .activateSet 0 (some (.monster .opp 0)), .pass, .pass];
    let foe := fun i => Action.trigger 0 (some (.monster .opp i));
    let hit := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    [see (s [ci] [oops.toSet]) (boom ++ [foe 0] ++ end2), see (s [ci] [oops.toSet]) (boom ++ [.pass]),
      see (s [ci] []) (hit ++ [foe 0]),
      see (s [ci] []) [.activate 1 none, .pass, .pass, .trigger 0 (some (.spellTrap .mine 0))],
      see (s [] [ci, faceUp supplySquad]) ([.activate 1 none, .pass, .pass, .trigger 0 none, .pass] ++ end2),
      see (s [] [ci, faceUp supplySquad]) ([.activate 1 none, .pass, .pass, .trigger 0 none,
        .trigger 0 (some (.spellTrap .opp 1))] ++ end2),
      see (s [] [ci, faceUp supplySquad]) ([.activate 0 none, .pass, .pass, .trigger 0 none] ++ end2),
      see (s [] [ci]) [.activate 0 none, .pass, .pass, .trigger 0 (some (.monster .mine 0))],
      see (s [ci, ci] [oops.toSet]) (boom ++ [foe 0, .trigger 0 (some (.monster .mine 0))] ++ end2)] =
    [some ([["巨斧袭击者", "双生精灵"], [], []], 0), some ([["巨斧袭击者", "双生精灵"], ["青眼白龙"], []], 0), none, none, some ([[],
      [], ["昼夜的大火灾"]], 2), some ([[], [], []], 1), some ([["巨斧袭击者", "双生精灵"], [], ["昼夜的大火灾"]], 2), none,
      some ([["双生精灵"], [], []], 0)] := by decide +kernel

/-! ## 残局 565：空牙团

自己场上有空牙团的击手 砰帕（攻 500）和空牙团的飞哨 锐康（攻 1000），手卡有空牙团的剑士 比特（攻 1200）；对手场上有黑魔术师（攻 2500）和盖放的炸裂装甲（破坏攻击的怪兽），基本分 2700。

用一只的效果把比特特殊召唤，砰帕破坏黑魔术师，锐康破坏炸裂装甲：500 + 1000 + 1200 = 2700。通常召唤比特的话两个效果都不诱发。 -/

def puzzle565 (lp : Nat) : State :=
  State.setup { monsters := [donpaMarksmanFurHire.toMonster, reconScoutFurHire.toMonster],
                hand := [beatBladesmanFurHire],
                deck := [sealStrategistFurHire, geminiElf, geminiElf] }
    { lp, monsters := [darkMagician.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle565_line :
    (puzzle565 2700).isLethal [.ignite 0 [] none, .pass, .pass, .choose (some (.hand 0 false)),
      .trigger 0 (some (.monster .opp 0)), .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle565_wins : (puzzle565 2700).Wins := by win_search

theorem puzzle565_lp2701 : ¬ (puzzle565 2701).Wins := by no_win_search

/-- 空牙团：每只都可以用自己的效果从手卡特殊召唤别的「空牙团」怪兽，别的「空牙团」怪兽特殊召唤到自己场上时可以发动另一个效果，两个效果都是这个卡名 1 回合 1 次。
击手 砰帕破坏表侧表示的卡，飞哨 锐康破坏盖放的卡（没有盖放的卡就不能发动），剑士 比特从卡组把别的「空牙团」怪兽加入手卡（不能选比特），参谋 西尔从墓地回收「空牙团」怪兽。
可以只发动其中一个；刚特殊召唤的那只自己不诱发，通常召唤不诱发，用死者苏生特殊召唤也诱发。有两只砰帕的话也只能用一次。
结果是（自己的手卡、双方的怪兽，对手的魔法陷阱数量） -/
theorem puzzle565_rules :
    let s := fun (x : List Card) (z : List SetCard) => State.setup
      { monsters := x.map (·.toMonster), hand := [beatBladesmanFurHire, sealStrategistFurHire, monsterReborn],
        grave := [reconScoutFurHire, wolf, donpaMarksmanFurHire],
        deck := [donpaMarksmanFurHire, beatBladesmanFurHire, geminiElf] }
      { monsters := [darkMagician.toMonster], spellTraps := z };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand.map (·.name), t.me.monsters.map (·.name), t.opp.monsters.map (·.name)], t.opp.spellTraps.length);
    let end2 := [Action.pass, .pass];
    let st := [mysticalSpaceTyphoon.toSet];
    let call := fun i j => [Action.ignite i [] none, .pass, .pass, .choose (some (.hand j false))];
    let foe := Action.trigger 0 (some (.monster .opp 0));
    let set := Action.trigger 0 (some (.spellTrap .opp 0));
    let two := [donpaMarksmanFurHire, reconScoutFurHire];
    [see (s two st) (call 0 0 ++ [foe, set] ++ end2), see (s two st) (call 0 0 ++ [foe] ++ end2 ++ end2),
      see (s two st) (call 0 0 ++ [.pass, set] ++ end2), see (s two st) (call 0 0 ++ [set]),
      see (s two []) (call 0 0 ++ [foe, set]), see (s two st) (call 0 0 ++ [foe, set, .trigger 0 none]),
      see (s two st) (call 0 0 ++ [foe, set] ++ end2 ++ call 1 0 ++ [.trigger 0 none] ++ end2 ++
        [.choose (some (.deck 0 false))]),
      see (s two st) (call 0 0 ++ [foe, set] ++ end2 ++ call 1 0 ++ [.trigger 0 none] ++ end2 ++
        [.choose (some (.deck 1 false))]),
      see (s two st) (call 0 0 ++ [foe, set] ++ end2 ++ [.ignite 0 [] none]),
      see (s two st) [.summon 0 [], foe],
      see (s [donpaMarksmanFurHire, donpaMarksmanFurHire] st) (call 0 0 ++ [foe, foe]),
      see (s [sealStrategistFurHire] st) ([.activate 2 (some (.grave .mine 0)), .pass, .pass,
        .trigger 0 (some (.grave .mine 1)), .pass, .pass]),
      see (s [sealStrategistFurHire] st) (call 0 0 ++ [.trigger 0 (some (.grave .mine 1))]),
      see (s [sealStrategistFurHire] st) (call 0 0 ++ [.trigger 0 (some (.grave .mine 0))] ++ end2)] =
    [some ([["空牙团的参谋 西尔", "死者苏生"], ["空牙团的击手 砰帕", "空牙团的飞哨 锐康", "空牙团的剑士 比特"], []], 0), none, some ([["空牙团的参谋 西尔",
      "死者苏生"], ["空牙团的击手 砰帕", "空牙团的飞哨 锐康", "空牙团的剑士 比特"], ["黑魔术师"]], 0), none, none, none, some ([["死者苏生",
      "空牙团的击手 砰帕"], ["空牙团的击手 砰帕", "空牙团的飞哨 锐康", "空牙团的剑士 比特", "空牙团的参谋 西尔"], []], 0), none, none, none, none,
      some ([["空牙团的剑士 比特", "空牙团的参谋 西尔", "空牙团的击手 砰帕"], ["空牙团的参谋 西尔", "空牙团的飞哨 锐康"], ["黑魔术师"]], 1), none,
      some ([["空牙团的参谋 西尔", "死者苏生", "空牙团的飞哨 锐康"], ["空牙团的参谋 西尔", "空牙团的剑士 比特"], ["黑魔术师"]], 1)] := by decide +kernel

/-! ## 残局 566：电脑网恢复

自己场上有电影之骑士 盖亚剑士（连接怪兽，攻 2600）、巨斧袭击者、狼和表侧表示的电脑网恢复（自己场上的连接怪兽被战斗破坏时，可以从墓地把连接怪兽以外的 1 只怪兽守备表示特殊召唤），
墓地有恶魔召唤和加农炮兵（解放 1 只怪兽给与对方 500 伤害）；对手场上有青眼白龙（攻 3000），基本分 1500。

让盖亚剑士攻击青眼白龙，被破坏之后特殊召唤加农炮兵，在主要阶段 2 解放三只怪兽：500 × 3 = 1500。 -/

def puzzle566 (lp : Nat) : State :=
  State.setup { monsters := [{ gaiaSaberTheLightningShadow.toMonster with zone := .emz false }, axeRaider.toMonster,
                  wolf.toMonster],
                grave := [summonedSkull, cannonSoldier], spellTraps := [faceUp cynetRecovery] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle566_line :
    (puzzle566 1500).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.grave .mine 1)), .pass, .pass, .toMain2, .ignite 2 [0] none, .pass, .pass,
      .ignite 1 [0] none, .pass, .pass, .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

theorem puzzle566_wins : (puzzle566 1500).Wins := by win_search

theorem puzzle566_lp1501 : ¬ (puzzle566 1501).Wins := by no_win_search

/-- 电脑网恢复（自己场上的连接怪兽被战斗、对方的效果破坏时，可以从自己墓地选连接怪兽以外的 1 只怪兽守备表示特殊召唤，这个卡名 1 回合 1 次）：电影之骑士 盖亚剑士被战斗破坏、
被对手的神圣防护罩 -反射镜力-、雷破破坏时都可以发动，也可以不发动；不能选墓地的盖亚剑士自己。别的怪兽被战斗破坏、盖亚剑士被自己的黑洞破坏的话不诱发。
有两张的话也只能用一次。结果是（双方的基本分，自己的怪兽和表示形式） -/
theorem puzzle566_rules :
    let s := fun (x : List Card) (y : List SetCard) => State.setup
      { monsters := { gaiaSaberTheLightningShadow.toMonster with zone := .emz false } :: x.map (·.toMonster),
        grave := [wolf, summonedSkull], hand := [darkHole], spellTraps := [faceUp cynetRecovery] }
      { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := y };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], t.me.monsters.map fun m => (m.name, m.pos));
    let hit := fun i => [Action.toBattle, .pass, .pass, .attack i (some 0), .pass, .pass, .pass, .pass];
    let back := fun i => [Action.trigger 0 (some (.grave .mine i)), .pass, .pass];
    let boom := Action.activateSet 0 (some (.monster .mine 0)) [0];
    let brk := fun x => State.setup
      { monsters := [{ gaiaSaberTheLightningShadow.toMonster with zone := .emz false }], grave := [wolf],
        hand := [axeRaider], spellTraps := faceUp cynetRecovery :: x }
      { hand := [ookazi], spellTraps := [raigekiBreak.toSet] };
    [see (s [] []) (hit 0 ++ back 1), see (s [] []) (hit 0 ++ back 0), see (s [] []) (hit 0 ++ back 2),
      see (s [] []) (hit 0 ++ [.pass]), see (s [axeRaider] []) (hit 1 ++ back 0),
      see (s [] []) ([.activate 0 none, .pass, .pass] ++ back 0),
      see (s [] [mirrorForce.toSet]) ([.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass,
        .pass] ++ back 0),
      see (brk []) ([.toBattle, .pass, boom, .pass, .pass] ++ back 0),
      see (brk [faceUp cynetRecovery]) ([.toBattle, .pass, boom, .pass, .pass, .trigger 0 (some (.grave .mine 0))] ++
        back 0)] =
    [some ([7600, 8000], [("恶魔召唤", .defense)]), some ([7600, 8000], [("狼", .defense)]), none, some ([7600,
      8000], []), none, none, some ([8000, 8000], [("狼", .defense)]), some ([8000, 8000], [("狼", .defense)]),
      none] := by decide +kernel

/-! ## 残局 567：墓穴食人魔、谜之傀儡师

自己基本分 500，场上有墓穴食人魔（攻 1600，自己场上的怪兽反转召唤时给与对方 300 伤害）、谜之傀儡师（攻 1000，别的怪兽通常召唤、反转召唤时回复 500）和里侧表示的巨斧袭击者（攻 1700），
手卡有过早的埋葬（付 800 基本分），墓地有黑魔术师（攻 2500）；对手场上有恶魔召唤（攻 2500），基本分 4600。

反转召唤巨斧袭击者，基本分回复到 1000，才付得起过早的埋葬。黑魔术师和恶魔召唤同归于尽：300 + 1600 + 1000 + 1700 = 4600。 -/

def puzzle567 (lp : Nat) : State :=
  State.setup { lp := 500, monsters := [graveOhja.toMonster, mysteriousPuppeteer.toMonster,
                  axeRaider.toMonster .faceDown],
                hand := [prematureBurial], grave := [darkMagician] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle567_line :
    (puzzle567 4600).isLethal [.changePosition 2, .trigger 0 none, .trigger 0 none, .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 3 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle567_wins : (puzzle567 4600).Wins := by win_search

theorem puzzle567_lp4601 : ¬ (puzzle567 4601).Wins := by no_win_search

/-- 墓穴食人魔（自己场上的怪兽反转召唤时，给与对方 300 伤害）和谜之傀儡师（别的怪兽通常召唤、反转召唤时，回复 500）：反转召唤时两个都诱发，都必须发动；通常召唤只有谜之傀儡师诱发，
盖放、特殊召唤都不诱发。对手场上的谜之傀儡师看自己的反转召唤，对手场上的墓穴食人魔不看。它们自己反转召唤时不诱发。结果是（双方的基本分，自己的怪兽） -/
theorem puzzle567_rules :
    let s := fun (x y : List Monster) => State.setup
      { lp := 1000, monsters := x, hand := [wolf, hackWorm] } { lp := 3000, monsters := y };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (([t.me.lp, t.opp.lp] : List Nat), t.me.monsters.map (·.name));
    let end2 := [Action.pass, .pass];
    let t0 := [Action.trigger 0 none];
    let down := axeRaider.toMonster .faceDown;
    let both := [graveOhja.toMonster, mysteriousPuppeteer.toMonster, down];
    [see (s both []) (.changePosition 2 :: t0 ++ t0 ++ end2), see (s both []) (.changePosition 2 :: t0 ++ t0 ++ t0),
      see (s both []) [.changePosition 2, .pass], see (s both []) (.summon 0 [] :: t0 ++ end2),
      see (s both []) (.summon 0 [] :: t0 ++ t0), see (s both []) (.set 0 [] :: t0),
      see (s both []) (.proc 1 false [] :: t0),
      see (s [down] [graveOhja.toMonster, mysteriousPuppeteer.toMonster]) (.changePosition 0 :: t0 ++ end2),
      see (s [down] [graveOhja.toMonster, mysteriousPuppeteer.toMonster]) (.changePosition 0 :: t0 ++ t0),
      see (s [graveOhja.toMonster .faceDown] []) (.changePosition 0 :: t0),
      see (s [mysteriousPuppeteer.toMonster .faceDown] []) (.changePosition 0 :: t0),
      see (s [graveOhja.toMonster, graveOhja.toMonster .faceDown] []) (.changePosition 1 :: t0 ++ end2)] =
    [some ([1500, 2700], ["墓穴食人魔", "谜之傀儡师", "巨斧袭击者"]), none, none, some ([1500, 3000], ["墓穴食人魔", "谜之傀儡师",
      "巨斧袭击者", "狼"]), none, none, none, some ([1000, 3500], ["巨斧袭击者"]), none, none, none, some ([1000, 2700],
      ["墓穴食人魔", "墓穴食人魔"])] := by decide +kernel

/-- 场上有里侧守备表示的怪兽的话，不能选表侧表示的墓穴食人魔作为攻击对象；把里侧表示的怪兽破坏了就能攻击它。它自己是里侧表示的话可以攻击。
结果是对手的（基本分，怪兽） -/
theorem puzzle567_hidden_rules :
    let s := fun (y : List Monster) => State.setup { monsters := [axeRaider.toMonster, summonedSkull.toMonster] }
      { lp := 3000, monsters := y };
    let see := fun (a : State) l => (a.run l).map fun t => (t.opp.lp, t.opp.monsters.map (·.name));
    let hit := fun i j => [Action.attack i (some j), .pass, .pass, .pass, .pass];
    let go := [Action.toBattle, .pass, .pass];
    let o := graveOhja.toMonster;
    [see (s [o, wolf.toMonster .faceDown]) (go ++ hit 0 0),
      see (s [o, wolf.toMonster .faceDown]) (go ++ hit 0 1 ++ hit 1 0),
      see (s [o, wolf.toMonster]) (go ++ hit 0 0), see (s [graveOhja.toMonster .faceDown, wolf.toMonster .faceDown])
        (go ++ hit 0 0),
      see (s [o, o, wolf.toMonster .faceDown]) (go ++ hit 0 1)] =
    [none, some (2100, []), some (2900, ["狼"]), some (3000, ["狼"]), none] := by decide +kernel

/-! ## 残局 568：拦截恶魔、自然守护者（对方的）

自己基本分 900，场上有巨斧袭击者（攻 1700）、双生精灵（攻 1900）和战士 戴·格雷法（攻 1700），手卡有恶魔召唤（6 星，攻 2500）；对手场上有拦截恶魔（攻 1400，每次对方攻击宣言时
给与对方 500 伤害）和自然守护者（攻 1600，对方通常召唤怪兽时攻击力上升 300），基本分 2800。

再受到两次 500 伤害就输了，所以第一次攻击就要破坏拦截恶魔。召唤恶魔召唤，自然守护者的攻击力变成 1900，由恶魔召唤来破坏：500 + 600 + 1700 = 2800。 -/

def puzzle568 (lp : Nat) : State :=
  State.setup { lp := 900, monsters := [axeRaider.toMonster, geminiElf.toMonster, warriorDaiGrepher.toMonster],
                hand := [summonedSkull] }
    { lp, monsters := [archfiendInterceptor.toMonster, naturiaGuardian.toMonster] }

theorem puzzle568_line :
    (puzzle568 2800).isLethal [.summon 0 [0], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle568_wins : (puzzle568 2800).Wins := by win_search

theorem puzzle568_lp2801 : ¬ (puzzle568 2801).Wins := by no_win_search

/-- 拦截恶魔（攻击表示时，每次对方攻击宣言，给与对方 500 伤害）：对手场上的看自己的攻击宣言，每次攻击都诱发，必须发动，两只的话各诱发一次；守备表示、里侧表示的不诱发，
自己场上的不看自己的攻击。自然守护者（对方通常召唤怪兽时，攻击力上升 300）：盖放怪兽不诱发，自己场上的不看自己的召唤。结果是（双方的基本分，对手的怪兽和攻击力） -/
theorem puzzle568_rules :
    let s := fun (x y : List Monster) => State.setup
      { lp := 3000, monsters := x, hand := [wolf, hackWorm] } { lp := 3000, monsters := y };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (([t.me.lp, t.opp.lp] : List Nat), t.opp.monsters.map (·.name), t.atksOf .opp);
    let end2 := [Action.pass, .pass];
    let t0 := [Action.trigger 0 none];
    let hit := fun i => [Action.toBattle, .pass, .pass, .attack i (some 0)];
    let i := archfiendInterceptor.toMonster;
    let g := naturiaGuardian.toMonster;
    let a := [axeRaider.toMonster, axeRaider.toMonster];
    [see (s a [wolf.toMonster, i]) (hit 0 ++ t0 ++ end2 ++ end2),
      see (s a [wolf.toMonster, i]) (hit 0 ++ t0 ++ end2 ++ end2 ++ [.attack 1 (some 0)] ++ t0 ++ end2 ++ end2),
      see (s a [wolf.toMonster, i]) (hit 0 ++ [.pass]),
      see (s a [wolf.toMonster, i, i]) (hit 0 ++ t0 ++ t0 ++ end2 ++ end2),
      see (s a [wolf.toMonster, archfiendInterceptor.toMonster .defense]) (hit 0 ++ t0),
      see (s a [wolf.toMonster, archfiendInterceptor.toMonster .faceDown]) (hit 0 ++ t0),
      see (s (a ++ [i]) [wolf.toMonster]) (hit 0 ++ t0),
      see (s a [g]) (.summon 0 [] :: t0 ++ end2), see (s a [g]) (.set 0 [] :: t0),
      see (s (g :: a) []) (.summon 0 [] :: t0),
      see (s a [g]) [.summon 0 [], .pass]] =
    [some ([2500, 2500], ["拦截恶魔"], [1400]), some ([2000, 2200], [], []), none, some ([2000, 2500], ["拦截恶魔",
      "拦截恶魔"], [1400, 1400]), none, none, none, some ([3000, 3000], ["自然守护者"], [1900]), none, none, none] := by
      decide +kernel

/-- 自然蚂蚁颚（对方特殊召唤怪兽时，可以从卡组特殊召唤 1 只 3 星以下的「自然」怪兽）：自己用死者苏生特殊召唤巨斧袭击者，对手选自然茄子，表示形式也由对手选；不能选 5 星的自然竹笋，
卡组里没有能选的话不能发动。通常召唤不诱发，自己场上的不看自己的特殊召唤。结果是对手的（卡组数量，怪兽和表示形式） -/
theorem puzzle568_naturia_rules :
    let s := fun (x : List Card) (d : List Card) => State.setup
      { monsters := x.map (·.toMonster), hand := [wolf, monsterReborn], grave := [axeRaider] }
      { monsters := [naturiaAntjaw.toMonster], deck := d };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.deck.length, t.opp.monsters.map fun m => (m.name, m.pos));
    let back := [Action.activate 1 (some (.grave .mine 0)), .pass, .pass];
    let t0 := [Action.trigger 0 none, .pass, .pass];
    let d := [naturiaEggplant, naturiaBambooShoot, wolf];
    [see (s [] d) (back ++ t0 ++ [.choose (some (.deck 0 false))]),
      see (s [] d) (back ++ t0 ++ [.choose (some (.deck 0 true))]),
      see (s [] d) (back ++ t0 ++ [.choose (some (.deck 1 false))]), see (s [] d) (back ++ [.pass]),
      see (s [] [wolf, naturiaBambooShoot]) (back ++ t0), see (s [] d) (.summon 0 [] :: t0),
      see (s [naturiaAntjaw] d) (back ++ t0 ++ [.choose (some (.deck 0 false))])] =
    [some (2, [("自然蚂蚁颚", .attack), ("自然茄子", .attack)]), some (2, [("自然蚂蚁颚", .attack), ("自然茄子", .defense)]),
      none, some (3, [("自然蚂蚁颚", .attack)]), none, none, some (2, [("自然蚂蚁颚", .attack), ("自然茄子", .attack)])] := by
      decide +kernel

/-! ## 残局 569：斯巴达咒术师、追缉巡逻机

自己场上有斯巴达咒术师（攻 400，每次有怪兽从卡组特殊召唤，给与对方 500 伤害）、巨大老鼠（攻 1400，被战斗破坏时可以从卡组特殊召唤攻击力 1500 以下的地属性怪兽）和追缉巡逻机
（攻 1400，守备表示的怪兽被战斗破坏时给与对方 500 伤害），卡组有巨大老鼠和狼；对手场上有黑魔术师（攻 2500）和守备表示的冰（守 1200），基本分 1500。

巨大老鼠攻击黑魔术师，从卡组再叫一只巨大老鼠，它再攻击一次，叫出狼；追缉巡逻机破坏冰：500 × 3 = 1500。 -/

def puzzle569 (lp : Nat) : State :=
  State.setup { monsters := [witchDoctorOfSparta.toMonster, giantRat.toMonster, pursuitChaser.toMonster],
                deck := [giantRat, wolf, geminiElf] }
    { lp, monsters := [darkMagician.toMonster, hyo.toMonster .defense] }

theorem puzzle569_line :
    (puzzle569 1500).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .trigger 0 none, .pass, .pass,
      .attack 1 (some 1), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 2 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .trigger 0 none,
      .pass, .pass] = true := by decide +kernel

theorem puzzle569_wins : (puzzle569 1500).Wins := by win_search

theorem puzzle569_lp1501 : ¬ (puzzle569 1501).Wins := by no_win_search

/-- 斯巴达咒术师（每次有怪兽从卡组特殊召唤，给与对方 500 伤害）：巨大老鼠、孤火花从卡组特殊召唤的都算，对手从卡组特殊召唤的也算，必须发动；自己、对手场上的都诱发，伤害给与它的控制者的对方。
从手卡特殊召唤的入侵蠕虫、通常召唤、用增援把怪兽加入手卡不算。对手连锁雷破把它破坏的话没有伤害。结果是（双方的基本分，自己的怪兽） -/
theorem puzzle569_rules :
    let s := fun (x y : List Card) => State.setup
      { monsters := x.map (·.toMonster), hand := [reinforcementOfTheArmy, hackWorm, wolf],
        deck := [giantRat, wolf, axeRaider, jerryBeansMan] }
      { lp := 3000, monsters := y.map (·.toMonster), deck := [giantRat, wolf], hand := [ookazi],
        spellTraps := [raigekiBreak.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (([t.me.lp, t.opp.lp] : List Nat), t.me.monsters.map (·.name));
    let end2 := [Action.pass, .pass];
    let t0 := [Action.trigger 0 none];
    let hit := fun i j => [Action.toBattle, .pass, .pass, .attack i (some j), .pass, .pass, .pass, .pass];
    let pick := fun i => [Action.choose (some (.deck i false))];
    let w := witchDoctorOfSparta;
    let bloom := [Action.ignite 1 [1] none, .pass, .pass] ++ pick 3 ++ t0;
    [see (s [w, giantRat] [darkMagician]) (hit 1 0 ++ t0 ++ end2 ++ pick 1 ++ t0 ++ end2),
      see (s [w, giantRat] [darkMagician]) (hit 1 0 ++ t0 ++ end2 ++ pick 1 ++ [.pass]),
      see (s [w, axeRaider] [giantRat]) (hit 1 0 ++ t0 ++ end2 ++ pick 0 ++ t0 ++ end2),
      see (s [axeRaider] [giantRat, w]) (hit 0 0 ++ t0 ++ end2 ++ pick 0 ++ t0 ++ end2),
      see (s [w] []) (.proc 1 false [] :: t0), see (s [w] []) (.summon 2 [] :: t0),
      see (s [w] []) ([.activate 0 none, .pass, .pass] ++ pick 2 ++ t0),
      see (s [w, lonefireBlossom] []) (bloom ++ end2),
      see (s [w, lonefireBlossom] []) (bloom ++ [.activateSet 0 (some (.monster .mine 0)) [0]] ++ end2)] =
    [some ([6900, 2500], ["斯巴达咒术师", "狼"]), none, some ([8000, 2200], ["斯巴达咒术师", "巨斧袭击者"]), some ([7500, 2700],
      ["巨斧袭击者"]), none, none, none, some ([8000, 2500], ["斯巴达咒术师", "软糖豆人"]), some ([8000, 3000], ["软糖豆人"])] := by
      decide +kernel

/-- 吸收精气的骨塔（不死族怪兽特殊召唤时，对方卡组最上面 2 张送去墓地）：必须发动，两只的话各诱发一次；特殊召唤狼、通常召唤达人僵尸不诱发。对手场上的看自己的特殊召唤，送去墓地的是自己的卡组。
场上有别的不死族怪兽的话不能攻击它，里侧表示的僵尸男孩不算；两只骨塔的话都不能攻击。结果是（双方的卡组数量，对手的怪兽） -/
theorem puzzle569_tower_rules :
    let s := fun (x y : List Monster) => State.setup
      { monsters := x, hand := [masterKyonshee, monsterReborn, monsterReborn], grave := [zombino, wolf],
        deck := [geminiElf, axeRaider] }
      { lp := 3000, monsters := y, deck := [ookazi, sparks, hinotama, wolf] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.opp.deck.length, t.me.deck.length], t.opp.monsters.map (·.name));
    let end2 := [Action.pass, .pass];
    let t0 := [Action.trigger 0 none];
    let b := soulAbsorbingBoneTower.toMonster;
    let hit := fun j => [Action.toBattle, .pass, .pass, .attack 0 (some j), .pass, .pass, .pass, .pass];
    let back := fun i => [Action.activate 1 (some (.grave .mine i)), .pass, .pass];
    [see (s [b] []) (back 0 ++ t0 ++ end2), see (s [b] []) (back 0 ++ [.pass]), see (s [b] []) (back 1 ++ t0),
      see (s [b, b] []) (back 0 ++ t0 ++ t0 ++ end2), see (s [b] []) (.summon 0 [] :: t0),
      see (s [] [b]) (back 0 ++ t0 ++ end2),
      see (s [axeRaider.toMonster] [b, zombino.toMonster .defense]) (hit 0),
      see (s [axeRaider.toMonster] [b, zombino.toMonster .defense]) (hit 1),
      see (s [axeRaider.toMonster] [b, zombino.toMonster .faceDown]) (hit 0),
      see (s [axeRaider.toMonster] [b, b]) (hit 0), see (s [axeRaider.toMonster] [b, wolf.toMonster]) (hit 0)] =
    [some ([2, 2], []), none, none, some ([0, 2], []), none, some ([4, 0], ["吸收精气的骨塔"]), none, some ([4, 2],
      ["吸收精气的骨塔"]), some ([4, 2], ["僵尸男孩"]), none, some ([4, 2], ["狼"])] := by decide +kernel

/-- 追缉巡逻机（守备表示的怪兽被战斗破坏送去墓地时，给与对方 500 伤害）：别的怪兽破坏的也算，里侧守备表示的也算，必须发动；攻击表示的、被地割破坏的不算。
生化猎鹰（自己场上的机械族怪兽被战斗破坏送去墓地时，可以从卡组把 1 只攻击力 1000 以下的机械族怪兽加入手卡）：可以不发动，不能选攻 1400 的机械猎鹰；别的种族、它自己、对手场上的不算。
结果是（对手的基本分，自己的手卡、怪兽） -/
theorem puzzle569_machine_rules :
    let s := fun (x y : List Monster) => State.setup
      { monsters := x, hand := [fissure], deck := [cyberFalcon, bat, wolf, dharmaCannon] }
      { lp := 3000, monsters := y };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.me.hand.map (·.name), t.me.monsters.map (·.name));
    let end2 := [Action.pass, .pass];
    let t0 := [Action.trigger 0 none];
    let hit := fun i j => [Action.toBattle, .pass, .pass, .attack i (some j), .pass, .pass, .pass, .pass];
    let c := pursuitChaser.toMonster;
    let f := [biofalcon.toMonster, cyberFalcon.toMonster, axeRaider.toMonster];
    let big := [darkMagician.toMonster];
    [see (s [c, axeRaider.toMonster] [wolf.toMonster .defense]) (hit 1 0 ++ t0 ++ end2),
      see (s [c, axeRaider.toMonster] [wolf.toMonster .faceDown]) (hit 0 0 ++ t0 ++ end2),
      see (s [c, axeRaider.toMonster] [wolf.toMonster]) (hit 1 0 ++ t0),
      see (s [c, axeRaider.toMonster] [geminiElf.toMonster .faceDown]) ([.activate 0 none, .pass, .pass] ++ t0),
      see (s [c] [wolf.toMonster .defense]) (hit 0 0 ++ [.pass]),
      see (s f big) (hit 1 0 ++ t0 ++ end2 ++ [.choose (some (.deck 1 false))]),
      see (s f big) (hit 1 0 ++ t0 ++ end2 ++ [.choose (some (.deck 0 false))]), see (s f big) (hit 1 0 ++ [.pass]),
      see (s f big) (hit 2 0 ++ t0), see (s f big) (hit 0 0 ++ t0),
      see (s [axeRaider.toMonster] [biofalcon.toMonster, cyberFalcon.toMonster]) (hit 0 1 ++ t0)] =
    [some (2500, ["地割"], ["追缉巡逻机", "巨斧袭击者"]), some (2500, ["地割"], ["追缉巡逻机", "巨斧袭击者"]), none, none, none,
      some (3000, ["地割", "机械蝙蝠"], ["生化猎鹰", "巨斧袭击者"]), none, some (3000, ["地割"], ["生化猎鹰", "巨斧袭击者"]), none, none,
      none] := by decide +kernel

/-! ## 残局 570：神海龙 基希尔诺顿、动真格的熊猫

自己场上有神海龙 基希尔诺顿（攻 2300，场上 3 星以下的怪兽送去墓地时攻击力变成 3000）、动真格的熊猫（攻 1000，兽族怪兽被破坏时攻击力上升 500）和巨斧袭击者（攻 1700）；
对手场上有银牙狼（兽族，3 星，攻 1200）和黑魔术师（攻 2500），基本分 2500。

巨斧袭击者先破坏银牙狼，两个效果都诱发，神海龙 基希尔诺顿就能破坏黑魔术师：500 + 500 + 1500 = 2500。 -/

def puzzle570 (lp : Nat) : State :=
  State.setup { monsters := [seaDragonLordGishilnodon.toMonster, majiGirePanda.toMonster, axeRaider.toMonster] }
    { lp, monsters := [silverFang.toMonster, darkMagician.toMonster] }

theorem puzzle570_line :
    (puzzle570 2500).isLethal [.toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .trigger 0 none, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle570_wins : (puzzle570 2500).Wins := by win_search

theorem puzzle570_lp2501 : ¬ (puzzle570 2501).Wins := by no_win_search

/-- 动真格的熊猫（兽族怪兽被破坏时攻击力上升 500）、火炎鸟（自己场上的鸟兽族怪兽被破坏时攻击力上升 500）、巨大土瓶草（植物族怪兽送去墓地时攻击力上升 200）、
古代深红猿（自己场上的怪兽被破坏送去墓地时回复 1000）：雷击破坏对手的狼和银牙狼，只有动真格的熊猫诱发，两只同时被破坏也只诱发一次。动真格的熊猫、巨大土瓶草看双方的怪兽，
另外两只只看自己的。巨大土瓶草连解放也算，另外三只只算破坏。都必须发动。结果是（双方的基本分，自己的怪兽和攻击力） -/
theorem puzzle570_rules :
    let s := fun (x y : List Card) => State.setup
      { monsters := x.map (·.toMonster), hand := [darkHole, raigeki, summonedSkull],
        deck := [ookazi, geminiElf, sparks] }
      { lp := 3000, monsters := y.map (·.toMonster), deck := [mysticalElf, axeRaider] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], t.me.monsters.map (·.name), t.atksOf .mine);
    let end2 := [Action.pass, .pass];
    let t0 := [Action.trigger 0 none];
    let hit := fun i j => [Action.toBattle, .pass, .pass, .attack i (some j), .pass, .pass, .pass, .pass];
    let ray := [Action.activate 1 none, .pass, .pass];
    let all := [majiGirePanda, firebird, giganticCephalotus, ancientCrimsonApe];
    [see (s all [wolf, silverFang]) (ray ++ t0 ++ end2), see (s all [wolf, silverFang]) (ray ++ [.pass]),
      see (s all [harpieLady]) (ray ++ t0), see (s all [jerryBeansMan]) (ray ++ t0 ++ end2),
      see (s all [jerryBeansMan]) (.summon 2 [0] :: t0), see (s all []) (.summon 2 [2] :: t0),
      see (s [firebird, harpieLady, firebird, ancientCrimsonApe] [darkMagician]) (hit 1 0 ++ t0 ++ t0 ++ t0 ++ end2),
      see (s (wolf :: all) [darkMagician]) (hit 0 0 ++ t0 ++ t0 ++ end2),
      see (s [ancientCrimsonApe, wolf] [wolf]) (ray ++ t0),
      see (s [ancientCrimsonApe, wolf] []) (.summon 2 [1] :: t0),
      see (s [majiGirePanda, wolf] []) (.summon 2 [1] :: t0),
      see (s [giganticCephalotus, jerryBeansMan] []) (.summon 2 [1] :: t0 ++ end2)] =
    [some ([8000, 3000], ["动真格的熊猫", "火炎鸟", "巨大土瓶草", "古代深红猿"], [1500, 1000, 1850, 2600]), none, none,
      some ([8000, 3000], ["动真格的熊猫", "火炎鸟", "巨大土瓶草", "古代深红猿"], [1000, 1000, 2050, 2600]), none, none,
      some ([7800, 3000], ["火炎鸟", "火炎鸟", "古代深红猿"], [1500, 1500, 2600]), some ([7700, 3000], ["动真格的熊猫", "火炎鸟",
      "巨大土瓶草", "古代深红猿"], [1500, 1000, 1850, 2600]), none, none, none, some ([8000, 3000], ["巨大土瓶草", "恶魔召唤"],
      [2050, 2500])] := by decide +kernel

/-- X-剑士 阿克塞尔（场上的「剑士」怪兽被战斗破坏送去墓地时，自己抽 1 张）：双方的都算，必须发动；被雷击破坏、为上级召唤解放、别的怪兽被战斗破坏的话不算。
电幻机块 插座小人（别的电幻机块 插座小人特殊召唤到自己场上时，可以从卡组特殊召唤 1 只电幻机块 插座小人，这个卡名 1 回合 1 次）：用死者苏生、用它自己的效果从手卡特殊召唤都算，
从卡组特殊召唤的那只来的时候已经用过了，通常召唤不算，场上没有另一只的话也不诱发。结果是（双方的手卡，自己的怪兽） -/
theorem puzzle570_saber_rules :
    let s := fun (x y : List Card) => State.setup
      { monsters := x.map (·.toMonster), hand := [appliancerSocketroll, raigeki, monsterReborn, summonedSkull],
        grave := [appliancerSocketroll], deck := [ookazi, appliancerSocketroll, sparks] }
      { lp := 3000, monsters := y.map (·.toMonster), deck := [mysticalElf, axeRaider] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand.map (·.name), t.opp.hand.map (·.name)], t.me.monsters.map (·.name));
    let end2 := [Action.pass, .pass];
    let t0 := [Action.trigger 0 none];
    let hit := fun i j => [Action.toBattle, .pass, .pass, .attack i (some j), .pass, .pass, .pass, .pass];
    let back := Action.activate 2 (some (.grave .mine 0)) :: end2;
    let pick := [Action.choose (some (.deck 1 false))];
    let sk := [appliancerSocketroll];
    let sb := [xSaberAxel, sabersaurus];
    [see (s sb [darkMagician]) (hit 1 0 ++ t0 ++ end2), see (s sb [sabersaurus]) (hit 1 0 ++ t0 ++ end2),
      see (s sb [sabersaurus]) (.activate 1 none :: end2 ++ t0), see (s [axeRaider] [xSaberAxel, wolf]) (hit 0 1 ++ t0),
      see (s [summonedSkull] [xSaberAxel, sabersaurus]) (hit 0 1 ++ t0 ++ end2), see (s sb []) (.summon 3 [1] :: t0),
      see (s sk []) (back ++ t0 ++ end2 ++ pick), see (s sk []) (back ++ t0 ++ end2 ++ pick ++ t0),
      see (s sk []) (.rise false 0 none :: end2 ++ t0 ++ end2 ++ pick), see (s sk []) (.summon 0 [] :: t0),
      see (s [] []) (back ++ t0), see (s sk []) (back ++ [.pass])] =
    [some ([["电幻机块 插座小人", "雷击", "死者苏生", "恶魔召唤", "昼夜的大火灾"], []], ["X-剑士 阿克塞尔"]), some ([["电幻机块 插座小人", "雷击",
      "死者苏生", "恶魔召唤", "昼夜的大火灾"], []], ["X-剑士 阿克塞尔"]), none, none, some ([["电幻机块 插座小人", "雷击", "死者苏生", "恶魔召唤"],
      ["圣精灵"]], ["恶魔召唤"]), none, some ([["电幻机块 插座小人", "雷击", "恶魔召唤"], []], ["电幻机块 插座小人", "电幻机块 插座小人",
      "电幻机块 插座小人"]), none, some ([["雷击", "死者苏生", "恶魔召唤"], []], ["电幻机块 插座小人", "电幻机块 插座小人", "电幻机块 插座小人"]), none,
      none, some ([["电幻机块 插座小人", "雷击", "恶魔召唤"], []], ["电幻机块 插座小人", "电幻机块 插座小人"])] := by decide +kernel

/-! ## 残局 571：影蜥蜴、幻蝶刺客 英雄翠凤蝶

自己场上有双生精灵（攻 1900），手卡有巨斧袭击者（4 星，战士族）、影蜥蜴（自己通常召唤 4 星怪兽成功时，可以从手卡特殊召唤）和幻蝶刺客 英雄翠凤蝶（自己通常召唤战士族怪兽成功时，
可以从手卡特殊召唤，战士族），额外卡组有英豪冠军 断钢剑王（战士族 4 星怪兽 2 只，取除 2 个素材攻击力变成 4000）和宝石骑士·珍珠（攻 2600）；对手场上有黑魔术师（攻 2500），基本分 3400。

召唤巨斧袭击者，两张手卡都诱发，同一个连锁上只能发动一张。选英雄翠凤蝶，两只战士族超量召唤断钢剑王：1500 + 1900 = 3400。 -/

def puzzle571 (lp : Nat) : State :=
  State.setup { monsters := [geminiElf.toMonster], hand := [axeRaider, kagetokage, blueMountainButterspy],
                extra := [heroicChampionExcalibur, gemKnightPearl] }
    { lp, monsters := [darkMagician.toMonster] }

theorem puzzle571_line :
    (puzzle571 3400).isLethal [.summon 0 [], .pass, .trigger 0 none, .pass, .pass, .extraSummon 0 [1, 2] false,
      .pass, .pass, .ignite 1 [0, 1] none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle571_wins : (puzzle571 3400).Wins := by win_search

theorem puzzle571_lp3401 : ¬ (puzzle571 3401).Wins := by no_win_search

/-- 影蜥蜴和幻蝶刺客 英雄翠凤蝶（自己通常召唤 4 星怪兽、战士族怪兽成功时，可以从手卡特殊召唤）：可以选攻击表示、守备表示，可以不发动；两张都诱发的话只能发动一张，
放弃影蜥蜴之后还可以发动英雄翠凤蝶。召唤 3 星的冰时只有英雄翠凤蝶诱发，盖放怪兽时都不诱发。它们不能通常召唤；影蜥蜴不能作为同调素材。结果是（自己的怪兽和是不是守备表示，手卡的张数） -/
theorem puzzle571_rules :
    let s := fun (y : List Monster) (x : List Card) => State.setup
      { monsters := y, hand := x, extra := [scrapArchfiend] } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos == .defense), t.me.hand.length);
    let a := s [] [axeRaider, kagetokage, blueMountainButterspy, hyo];
    let end2 := [Action.pass, .pass];
    [see a (.summon 0 [] :: .trigger 0 none :: .pass :: end2),
      see a (.summon 0 [] :: .trigger 0 (some (.alt 0)) :: .pass :: end2),
      see a (.summon 0 [] :: .trigger 1 none :: .pass :: end2), see a [.summon 0 [], .trigger 0 none, .trigger 0 none],
      see a ([.summon 0 [], .pass, .trigger 0 (some (.alt 0))] ++ end2), see a (.summon 0 [] :: .pass :: .pass :: end2),
      see a ([.summon 3 [], .trigger 0 none] ++ end2), see a [.set 0 [], .trigger 0 none],
      see a [.summon 1 []], see a [.summon 2 []],
      see (s [tuneWarrior.toMonster] [axeRaider, kagetokage])
        ([.summon 0 [], .trigger 0 none] ++ end2 ++ [.extraSummon 0 [0, 1] false] ++ end2),
      see (s [tuneWarrior.toMonster] [axeRaider, kagetokage])
        ([.summon 0 [], .trigger 0 none] ++ end2 ++ [.extraSummon 0 [0, 2] false])] =
    [some ([("巨斧袭击者", false), ("影蜥蜴", false)], 2), some ([("巨斧袭击者", false), ("影蜥蜴", true)], 2), some ([("巨斧袭击者",
      false), ("幻蝶刺客 英雄翠凤蝶", false)], 2), none, some ([("巨斧袭击者", false), ("幻蝶刺客 英雄翠凤蝶", true)], 2),
      some ([("巨斧袭击者", false)], 3), some ([("冰", false), ("幻蝶刺客 英雄翠凤蝶", false)], 2), none, none, none,
      some ([("影蜥蜴", false), ("废铁死亡恶魔", false)], 0), none] := by decide +kernel

/-- 蛇头石像怪（自己通常召唤岩石族）、影无茶骑士（自己通常召唤 3 星怪兽）、粘鲨印鱼（自己场上召唤、特殊召唤鱼族、海龙族、水族）和娱乐伙伴 帮助公主（自己召唤、特殊召唤
它以外的「娱乐伙伴」怪兽）：召唤蛇头石像怪自己时，手卡里的影无茶骑士、另一张蛇头石像怪也诱发；死者苏生叫出神鱼、鞭子蛇时后两张诱发。对手手卡里的粘鲨印鱼不看自己场上的召唤。
结果是（自己的怪兽和是不是守备表示，手卡） -/
theorem puzzle571_own_rules :
    let s := fun (x g : List Card) => State.setup
      { hand := x, grave := g } { spellTraps := [mysticalSpaceTyphoon.toSet], hand := [sharkStickers] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos == .defense), t.me.hand.map (·.name));
    let a := s [giantSoldierOfStone, gorgonicGargoyle, kagemuchaKnight] [];
    let b := s [c7ColoredFish, monsterReborn, sharkStickers, performapalHelpprincess]
      [bottomDweller, performapalWhipSnake];
    let end2 := [Action.pass, .pass];
    let up := fun i => [Action.activate 1 (some (.grave .mine i)), .pass, .pass];
    [see a (.summon 0 [] :: .trigger 0 none :: .pass :: end2),
      see a (.summon 0 [] :: .trigger 1 (some (.alt 0)) :: .pass :: end2),
      see a ([.summon 2 [], .trigger 0 none] ++ end2), see a ([.summon 1 [], .trigger 0 none] ++ end2),
      see (s [gorgonicGargoyle, gorgonicGargoyle] []) ([.summon 0 [], .trigger 0 none] ++ end2),
      see b ([.summon 0 [], .trigger 0 none] ++ end2), see b [.summon 2 [], .trigger 0 none],
      see b (up 0 ++ .trigger 0 none :: end2), see b (up 1 ++ .trigger 0 none :: end2),
      see b [.summon 3 [], .trigger 0 none],
      see (s [performapalFriendonkey, performapalHelpprincess, performapalHelpprincess] [])
        ([.summon 0 [], .pass, .trigger 0 none] ++ end2 ++ [.trigger 0 none])] =
    [some ([("岩石巨兵", false), ("蛇头石像怪", false)], ["影无茶骑士"]), some ([("岩石巨兵", false), ("影无茶骑士", true)],
      ["蛇头石像怪"]), none, some ([("蛇头石像怪", false), ("影无茶骑士", false)], ["岩石巨兵"]), some ([("蛇头石像怪", false),
      ("蛇头石像怪", false)], []), some ([("彩虹鱼", false), ("粘鲨印鱼", false)], ["死者苏生", "娱乐伙伴 帮助公主"]), none,
      some ([("神鱼", false), ("粘鲨印鱼", false)], ["彩虹鱼", "娱乐伙伴 帮助公主"]), some ([("娱乐伙伴 鞭子蛇", false), ("娱乐伙伴 帮助公主",
      false)], ["彩虹鱼", "粘鲨印鱼"]), none, none] := by decide +kernel

/-! ## 残局 572：科技属 突击兵、疾行机人 56飞机

手卡有科技属 突击兵（2 星调整，只有对方场上有怪兽的场合可以特殊召唤）、科技属 狼人（3 星，4 星以下的怪兽特殊召唤成功时可以从手卡特殊召唤）和疾行机人 56飞机（攻 1800，自己场上有怪兽特殊召唤的场合
可以从手卡特殊召唤，然后可以让场上 1 只怪兽的攻击力下降 600），额外卡组有科技属 超图书馆员（5 星，攻 2400）和废铁死亡恶魔（7 星，攻 2700）；对手场上有双生精灵（攻 1900），基本分 2900。

用突击兵和狼人同调召唤超图书馆员，56飞机跟着特殊召唤：2400 - 1300 + 1800 = 2900。 -/

def puzzle572 (lp : Nat) : State :=
  State.setup { hand := [tGStriker, tGWarwolf, speedroidRubberbandPlane], extra := [tGHyperLibrarian, scrapArchfiend] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle572_line :
    (puzzle572 2900).isLethal [.proc 0 false [], .pass, .pass, .pass, .pass, .summon 0 [], .pass, .pass,
      .extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass, .trigger 0 (some (.monster .opp 0)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle572_wins : (puzzle572 2900).Wins := by win_search

theorem puzzle572_lp2901 : ¬ (puzzle572 2901).Wins := by no_win_search

/-- 科技属 突击兵（只有对方场上有怪兽的场合可以特殊召唤）和科技属 狼人（4 星以下的怪兽特殊召唤成功时，可以从手卡特殊召唤）：谁的特殊召唤都算，通常召唤和 5 星怪兽不算；狼人自己是 3 星，
所以另一张狼人接着诱发。双方手卡都有的话，回合玩家先发动，对手再连锁。结果是（双方的怪兽和是不是守备表示，自己手卡的张数） -/
theorem puzzle572_rules :
    let s := fun (x : List Card) (y : List Monster) (h : List Card) => State.setup
      { hand := x, monsters := y, grave := [cyberSoldier, hyo], extra := [scrapArchfiend] }
      { monsters := [geminiElf.toMonster], hand := h, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense), t.me.hand.length);
    let a := s [tGStriker, tGWarwolf, tGWarwolf, monsterReborn] [] [];
    let end2 := [Action.pass, .pass];
    [see a ([.proc 0 false [], .trigger 0 none] ++ end2), see a ([.proc 0 true [], .trigger 0 (some (.alt 0))] ++ end2),
      see a ([.proc 0 false [], .trigger 0 none] ++ end2 ++ .trigger 0 none :: end2),
      see a [.summon 0 [], .trigger 0 none], see a [.summon 1 [], .proc 0 false []],
      see a [.activate 3 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none],
      see a ([.activate 3 (some (.grave .mine 1)), .pass, .pass, .trigger 0 none] ++ end2),
      see (s [tGStriker] [axeRaider.toMonster] []) [.proc 0 false []],
      see (s [tGStriker, tGWarwolf] [] [tGWarwolf]) ([.proc 0 false [], .trigger 0 none, .trigger 0 none] ++ end2),
      see (s [tGStriker, tGWarwolf] [] [tGWarwolf]) ([.proc 0 false [], .pass, .trigger 0 none] ++ end2)] =
    [some ([[("科技属 突击兵", false), ("科技属 狼人", false)], [("双生精灵", false)]], 2), some ([[("科技属 突击兵", true),
      ("科技属 狼人", true)], [("双生精灵", false)]], 2), some ([[("科技属 突击兵", false), ("科技属 狼人", false), ("科技属 狼人",
      false)], [("双生精灵", false)]], 1), none, none, none, some ([[("冰", false), ("科技属 狼人", false)], [("双生精灵",
      false)]], 2), none, some ([[("科技属 突击兵", false), ("科技属 狼人", false)], [("双生精灵", false), ("科技属 狼人", false)]],
      0), some ([[("科技属 突击兵", false)], [("双生精灵", false), ("科技属 狼人", false)]], 1)] := by decide +kernel

/-- 科技属 推进盗龙（自己场上有「科技属」怪兽的场合可以特殊召唤，1 回合 1 次）和科技属 突冲犀牛（攻击的伤害步骤内攻击力上升 400）：1600 + 400 破坏攻击力 1900 的双生精灵，给与 100 伤害。
结果是（对手的基本分，双方的怪兽） -/
theorem puzzle572_tg_rules :
    let s := fun (x : List Card) (y : List Monster) => State.setup
      { hand := x, monsters := y } { monsters := [geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.me.monsters.map (·.name), t.opp.monsters.map (·.name));
    let a := s [tGStriker, tGBoosterRaptor, tGBoosterRaptor, tGRushRhino] [];
    let end2 := [Action.pass, .pass];
    [see a ([.proc 0 false []] ++ end2 ++ .proc 0 false [] :: end2), see a [.proc 1 false []],
      see a ([.proc 0 false []] ++ end2 ++ .proc 0 false [] :: end2 ++ [.proc 0 false []]),
      see a (.summon 3 [] :: end2 ++ .proc 1 true [] :: end2),
      see (s [] [tGRushRhino.toMonster]) ([.toBattle, .pass, .pass, .attack 0 (some 0)] ++ end2 ++ end2),
      see (s [tGStriker, tGBoosterRaptor] [axeRaider.toMonster]) [.proc 1 false []]] =
    [some (8000, ["科技属 突击兵", "科技属 推进盗龙"], ["双生精灵"]), none, none, some (8000, ["科技属 突冲犀牛", "科技属 推进盗龙"],
      ["双生精灵"]), some (7900, ["科技属 突冲犀牛"], []), none] := by decide +kernel

/-- 疾行机人 56飞机（自己场上有怪兽特殊召唤的场合可以从手卡特殊召唤，这回合不是风属性怪兽不能特殊召唤；召唤、特殊召唤的场合可以让场上 1 只表侧表示的怪兽的攻击力下降 600）：可以选守备表示，
下降攻击力的效果也能以自己的怪兽为对象，可以不发动，没有表示形式可以选。之后死者苏生不能叫出双生精灵，可以叫出风之番人 精；同名卡的这个效果 1 回合只能用 1 次。发动之前特殊召唤过双生精灵没有关系。
结果是（自己的怪兽和是不是守备表示，对手的攻击力） -/
theorem puzzle572_plane_rules :
    let s := fun (x : List Card) => State.setup
      { hand := x, grave := [geminiElf, djinnTheWatcherOfTheWind] }
      { monsters := [geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos == .defense), t.atksOf .opp);
    let a := s [tGStriker, speedroidRubberbandPlane, monsterReborn, speedroidRubberbandPlane];
    let end2 := [Action.pass, .pass];
    let go := .proc 0 false [] :: .trigger 0 none :: end2;
    let hit := [Action.trigger 0 (some (.monster .opp 0)), .pass, .pass];
    [see a (go ++ hit), see a ([.proc 0 false [], .trigger 0 (some (.alt 0))] ++ end2 ++ hit),
      see a (go ++ [.trigger 0 (some (.monster .mine 0))]), see a (go ++ [.trigger 0 (some (.alt 0))]),
      see a (go ++ .pass :: end2), see a (go ++ hit ++ [.activate 0 (some (.grave .mine 0))]),
      see a (go ++ hit ++ .activate 0 (some (.grave .mine 1)) :: end2),
      see a (go ++ hit ++ .activate 0 (some (.grave .mine 1)) :: end2 ++ [.trigger 0 none]),
      see a (.proc 0 false [] :: .pass :: end2 ++ .activate 1 (some (.grave .mine 0)) :: end2 ++
        .trigger 0 none :: end2),
      see a [.summon 0 [], .trigger 0 none]] =
    [some ([("科技属 突击兵", false), ("疾行机人 56飞机", false)], [1300]), some ([("科技属 突击兵", false), ("疾行机人 56飞机", true)],
      [1300]), some ([("科技属 突击兵", false), ("疾行机人 56飞机", false)], [1900]), none, some ([("科技属 突击兵", false),
      ("疾行机人 56飞机", false)], [1900]), none, some ([("科技属 突击兵", false), ("疾行机人 56飞机", false), ("风之番人 精", false)],
      [1300]), none, some ([("科技属 突击兵", false), ("双生精灵", false), ("疾行机人 56飞机", false)], [1900]), none] := by
      decide +kernel

/-! ## 残局 573：异界的棘紫龙、异界的棘紫兽

自己场上有双生精灵（攻 1900）和巨斧袭击者（攻 1700），手卡有异界的棘紫龙（攻 2200，自己的怪兽被破坏送去墓地的场合可以特殊召唤），墓地有异界的棘紫兽（攻 1100，自己的怪兽被战斗破坏送去墓地时
可以特殊召唤）；对手场上有双生精灵，基本分 5000。

双生精灵和对手的双生精灵同归于尽，两只一起特殊召唤，三只直接攻击：1700 + 2200 + 1100 = 5000。 -/

def puzzle573 (lp : Nat) : State :=
  State.setup { monsters := [geminiElf.toMonster, axeRaider.toMonster], hand := [interplanetarypurplythornyDragon],
                grave := [interplanetarypurplythornyBeast] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle573_line :
    (puzzle573 5000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle573_wins : (puzzle573 5000).Wins := by win_search

theorem puzzle573_lp5001 : ¬ (puzzle573 5001).Wins := by no_win_search

/-- 异界的棘紫龙（自己场上的怪兽被战斗、效果破坏送去墓地的场合，可以从手卡特殊召唤）和异界的棘紫兽（自己场上的怪兽被战斗破坏送去墓地时，可以从墓地特殊召唤，1 回合 1 次，离场时除外）：
战斗破坏时两张在同一个连锁上发动，墓地的先；黑洞破坏时只有棘紫龙诱发，里侧表示的怪兽被破坏也算；为上级召唤解放不算。用心变拿来的怪兽被战斗破坏，两张都诱发。棘紫兽第二次不诱发；
之后被黑洞破坏的话除外。结果是（自己的怪兽和是不是守备表示，自己的墓地和除外的卡） -/
theorem puzzle573_rules :
    let s := fun (y : List Monster) (x g : List Card) => State.setup
      { monsters := y, hand := x, grave := g }
      { monsters := [geminiElf.toMonster, hyo.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos == .defense), [t.me.grave, t.me.banished].map (·.map (·.name)));
    let dragon := interplanetarypurplythornyDragon;
    let beast := interplanetarypurplythornyBeast;
    let end2 := [Action.pass, .pass];
    let hit := fun i j => [Action.toBattle, .pass, .pass, .attack i (some j), .pass, .pass, .pass, .pass];
    let a := s [hyo.toMonster, wolf.toMonster] [dragon, darkHole, changeOfHeart, summonedSkull] [beast];
    [see a (hit 0 0 ++ .trigger 0 none :: .pass :: end2),
      see a (hit 0 0 ++ [.trigger 0 none, .trigger 0 (some (.alt 0))] ++ end2),
      see a (hit 0 0 ++ .pass :: .trigger 0 none :: end2), see a (hit 0 0 ++ .pass :: .pass :: end2),
      see a ([.activate 1 none] ++ end2 ++ .trigger 0 none :: end2),
      see a ([.activate 1 none] ++ end2 ++ [.trigger 0 none, .trigger 0 none]), see a [.summon 3 [0], .trigger 0 none],
      see a ([.activate 2 (some (.take .opp 1 .main))] ++ end2 ++ hit 2 0 ++
        [.trigger 0 none, .trigger 0 none] ++ end2),
      see (s [hyo.toMonster .faceDown] [dragon, darkHole] [beast])
        ([.activate 1 none] ++ end2 ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s [hyo.toMonster, hyo.toMonster] [] [beast, beast])
        (hit 0 0 ++ .trigger 0 none :: end2 ++ .attack 0 (some 0) :: end2 ++ end2 ++ [.trigger 0 none]),
      see (s [hyo.toMonster] [darkHole] [beast])
        (hit 0 0 ++ .trigger 0 none :: end2 ++ [.toMain2, .activate 0 none] ++ end2)] =
    [some ([("狼", false), ("异界的棘紫兽", false)], [["冰"], []]), some ([("狼", false), ("异界的棘紫龙", true), ("异界的棘紫兽",
      false)], [["冰"], []]), some ([("狼", false), ("异界的棘紫龙", false)], [["异界的棘紫兽", "冰"], []]), some ([("狼",
      false)], [["异界的棘紫兽", "冰"], []]), some ([("异界的棘紫龙", false)], [["异界的棘紫兽", "冰", "狼", "黑洞"], []]), none, none,
      some ([("冰", false), ("狼", false), ("异界的棘紫龙", false), ("异界的棘紫兽", false)], [["心变"], []]), some ([("异界的棘紫龙",
      true)], [["异界的棘紫兽", "冰", "黑洞"], []]), none, some ([], [["冰", "黑洞"], ["异界的棘紫兽"]])] := by decide +kernel

/-! ## 残局 574：真炎王 凤凰不死鸟、炎王兽

自己场上有炎王兽 巴隆（炎属性，攻 1800）和盖放的误爆（破坏自己场上 1 张卡），手卡有炎王兽 麒麟（攻 1000）和真炎王 凤凰不死鸟（攻 500，自己场上的炎属性怪兽被破坏的场合可以从手卡特殊召唤）；
对手场上有巨斧袭击者（攻 1700），基本分 1600。

召唤麒麟。巴隆破坏巨斧袭击者之后，用误爆破坏巴隆，凤凰不死鸟特殊召唤，还能攻击：100 + 1000 + 500 = 1600。 -/

def puzzle574 (lp : Nat) : State :=
  State.setup { monsters := [fireKingAvatarBarong.toMonster], hand := [fireKingAvatarKirin, legendaryFireKingPonix],
                deck := [onslaughtOfTheFireKings, greatAngus, geminiElf], spellTraps := [oops.toSet] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle574_line :
    (puzzle574 1600).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .activateSet 0 (some (.monster .mine 0)) [], .pass, .pass, .trigger 0 none, .pass,
      .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle574_wins : (puzzle574 1600).Wins := by win_search

theorem puzzle574_lp1601 : ¬ (puzzle574 1601).Wins := by no_win_search

/-- 炎王兽 巴隆、炎王兽 麒麟（自己场上的「炎王」怪兽被效果破坏的场合，可以从手卡特殊召唤）和真炎王 凤凰不死鸟（自己场上的炎属性怪兽被战斗、效果破坏的场合，可以从手卡特殊召唤，
特殊召唤的场合可以把 1 张「炎王」魔法陷阱卡加入手卡）：战斗破坏巴隆时只有凤凰不死鸟诱发，大型肉畜被黑洞破坏时也只有它；里侧表示的巴隆被破坏时麒麟不诱发。麒麟被破坏时从卡组把炎属性怪兽送去墓地的效果
和手卡里的巴隆在同一个连锁上发动。凤凰不死鸟 1 回合只能这样特殊召唤 1 次。结果是（自己的怪兽和是不是守备表示，手卡和墓地） -/
theorem puzzle574_rules :
    let s := fun (y : List Monster) (x : List Card) => State.setup
      { monsters := y, hand := darkHole :: x, deck := [onslaughtOfTheFireKings, geminiElf, greatAngus] }
      { monsters := [geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos == .defense), [t.me.hand, t.me.grave].map (·.map (·.name)));
    let barong := fireKingAvatarBarong;
    let kirin := fireKingAvatarKirin;
    let ponix := legendaryFireKingPonix;
    let end2 := [Action.pass, .pass];
    let hole := Action.activate 0 none :: end2;
    let hit := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let a := s [barong.toMonster] [kirin, ponix];
    [see a (hole ++ .trigger 0 (some (.alt 0)) :: .pass :: end2),
      see a (hole ++ .trigger 1 none :: .pass :: end2 ++ .trigger 0 none :: end2 ++ [.choose (some (.deck 0 false))]),
      see a (hole ++ [.trigger 0 none, .trigger 0 none]), see a (hit ++ .trigger 0 none :: end2),
      see (s [barong.toMonster] [kirin]) (hit ++ [.trigger 0 none]),
      see (s [greatAngus.toMonster] [kirin, ponix]) (hole ++ .trigger 0 none :: end2),
      see (s [kirin.toMonster] [barong])
        (hole ++ [.trigger 0 none, .trigger 0 none] ++ end2 ++ [.choose (some (.deck 2 false))]),
      see (s [barong.toMonster .faceDown] [kirin]) (hole ++ [.trigger 0 none]),
      see (s [greatAngus.toMonster] [ponix, ponix])
        (hit ++ .trigger 0 none :: end2 ++ .pass :: end2 ++ [.toMain2] ++ hole ++ [.trigger 0 none])] =
    [some ([("炎王兽 麒麟", true)], [["真炎王 凤凰不死鸟"], ["炎王兽 巴隆", "黑洞"]]), some ([("真炎王 凤凰不死鸟", false)], [["炎王兽 麒麟",
      "炎王的急袭"], ["炎王兽 巴隆", "黑洞"]]), none, some ([("真炎王 凤凰不死鸟", false)], [["黑洞", "炎王兽 麒麟"], ["炎王兽 巴隆"]]), none,
      some ([("真炎王 凤凰不死鸟", false)], [["炎王兽 麒麟"], ["大型肉畜", "黑洞"]]), some ([("炎王兽 巴隆", false)], [[], ["炎王兽 麒麟",
      "黑洞", "大型肉畜"]]), none, none] := by decide +kernel

/-! ## 残局 575：森之番人 绿狒狒

自己基本分 2500，场上有银牙狼（兽族）和盖放的误爆（破坏自己场上 1 张卡），手卡有黑洞和森之番人 绿狒狒（兽族，攻 2600，自己场上的兽族怪兽被效果破坏送去墓地时，付 1000 基本分可以从手卡、墓地
特殊召唤），墓地也有一张；对手场上有青眼白龙（攻 3000），基本分 5200。

用黑洞清场，特殊召唤一只绿狒狒，攻击之后用误爆破坏它，再特殊召唤另一只：2600 + 2600 = 5200。 -/

def puzzle575 (lp : Nat) : State :=
  State.setup { lp := 2500, monsters := [silverFang.toMonster], hand := [darkHole, greenBaboonDefenderOfTheForest],
                grave := [greenBaboonDefenderOfTheForest], spellTraps := [oops.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle575_line :
    (puzzle575 5200).isLethal [.activate 0 none, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .activateSet 0 (some (.monster .mine 0)) [],
      .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle575_wins : (puzzle575 5200).Wins := by win_search

theorem puzzle575_lp5201 : ¬ (puzzle575 5201).Wins := by no_win_search

/-- 森之番人 绿狒狒（自己场上表侧表示的兽族怪兽被破坏送去墓地时，付 1000 基本分可以从手卡、墓地特殊召唤，伤害步骤不能发动）：基本分 900 的话不能发动；手卡、墓地都有的话只能发动一张，
可以放弃墓地的、发动手卡的；战斗破坏、解放、破坏别的种族的怪兽时不能发动，刚被破坏送去墓地的那张自己也不能发动，墓地里早就有另一张的话只有那一张能发动。结果是（[自己的基本分，手卡的张数]，自己的怪兽和是不是守备表示） -/
theorem puzzle575_rules :
    let s := fun (y : List Monster) (x g : List Card) (lp : Nat) => State.setup
      { lp, monsters := y, hand := x, grave := g }
      { monsters := [geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.me.hand.length], t.me.monsters.map fun m => (m.name, m.pos == .defense));
    let monkey := greenBaboonDefenderOfTheForest;
    let end2 := [Action.pass, .pass];
    let hole := Action.activate 0 none :: end2;
    let hit := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let y := [silverFang.toMonster];
    [see (s y [darkHole, monkey] [] 8000) (hole ++ .trigger 0 none :: end2),
      see (s y [darkHole] [monkey] 1100) (hole ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s y [darkHole] [monkey] 900) (hole ++ [.trigger 0 none]),
      see (s y [darkHole, monkey] [monkey] 8000) (hole ++ [.trigger 0 none, .trigger 0 none]),
      see (s y [darkHole, monkey] [monkey] 8000) (hole ++ .pass :: .trigger 0 none :: end2),
      see (s y [darkHole, monkey] [] 8000) (hit ++ [.trigger 0 none]),
      see (s [monkey.toMonster] [darkHole] [] 8000) (hole ++ [.trigger 0 none]),
      see (s [monkey.toMonster] [darkHole] [monkey] 8000) (hole ++ [.pass, .trigger 0 none]),
      see (s [axeRaider.toMonster] [darkHole] [monkey] 8000) (hole ++ [.trigger 0 none]),
      see (s y [darkHole, monkey, summonedSkull] [] 8000) [.summon 2 [0], .trigger 0 none]] =
    [some ([7000, 0], [("森之番人 绿狒狒", false)]), some ([100, 0], [("森之番人 绿狒狒", true)]), none, none, some ([7000,
      0], [("森之番人 绿狒狒", false)]), none, none, none, none, none] := by decide +kernel

/-- 朱罗纪艾雷拉龙（自己场上守备表示的「朱罗纪」怪兽被战斗破坏送去墓地时，可以从手卡、墓地特殊召唤）：对手手卡、墓地里的在自己的攻击破坏守备表示的朱罗纪原角龙时诱发，里侧守备表示的翻开之后也算；
攻击表示的、被雷击破坏的、同名的、不是「朱罗纪」的都不算。结果是（对手的基本分，对手的怪兽和是不是守备表示） -/
theorem puzzle575_foe_rules :
    let s := fun (y : List Monster) (x g : List Card) => State.setup
      { monsters := [summonedSkull.toMonster], hand := [raigeki] } { monsters := y, hand := x, grave := g };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.opp.monsters.map fun m => (m.name, m.pos == .defense));
    let end2 := [Action.pass, .pass];
    let hit := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let dino := jurracProtops.toMonster .defense;
    [see (s [dino] [jurracHerra] []) (hit ++ .trigger 0 none :: end2),
      see (s [dino] [] [jurracHerra]) (hit ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s [dino] [jurracHerra] []) [.activate 0 none, .pass, .pass, .trigger 0 none],
      see (s [jurracProtops.toMonster] [jurracHerra] []) (hit ++ [.trigger 0 none]),
      see (s [jurracProtops.toMonster .faceDown] [jurracHerra] []) (hit ++ .trigger 0 none :: end2),
      see (s [jurracHerra.toMonster .defense] [jurracHerra] []) (hit ++ [.trigger 0 none]),
      see (s [greatAngus.toMonster .defense] [jurracHerra] []) (hit ++ [.trigger 0 none])] =
    [some (8000, [("朱罗纪艾雷拉龙", false)]), some (8000, [("朱罗纪艾雷拉龙", true)]), none, none, some (8000, [("朱罗纪艾雷拉龙",
      false)]), none, none] := by decide +kernel

end YuGiOh.Puzzles
