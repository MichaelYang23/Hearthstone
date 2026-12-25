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
结果是对手的（基本分，手卡，怪兽） -/
theorem puzzle559_foe_rules :
    let s := fun (m : Card) => State.setup { monsters := [madDogOfDarkness.toMonster] }
      { lp := 4000, monsters := [m.toMonster], hand := [axeRaider, hyo],
        spellTraps := [faceUp reinforcementOfTheArmysTroops] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.opp.hand.map (·.name), t.opp.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass, .attack 0 (some 0)];
    [see (s hyo) (go ++ [.trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)), .pass, .pass]),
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

end YuGiOh.Puzzles
