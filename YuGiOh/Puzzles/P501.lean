import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 501～525

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 501：再度召唤

自己场上有地狱帝王龙（攻 2400；二重怪兽，再度召唤之后 1 次战斗阶段可以攻击 2 次）和二重枪兵（攻 1800；再度召唤之后贯穿），手卡有双生精灵
（攻 1900）；对手场上有守备表示的利爪杀手（守 800），基本分 4800。

再度召唤要用掉这回合的通常召唤，三种用法里只有一种够：二重枪兵先攻击利爪杀手，再度召唤过的地狱帝王龙直接攻击两次，2400 × 2 = 4800。
召唤双生精灵是 2400 + 1900 = 4300，再度召唤二重枪兵是 1000 + 2400 = 3400。 -/

def puzzle501 (lp : Nat) : State :=
  State.setup { monsters := [chthonianEmperorDragon.toMonster, geminiLancer.toMonster], hand := [geminiElf] }
    { lp, monsters := [clawReacher.toMonster .defense] }

theorem puzzle501_line :
    (puzzle501 4800).isLethal [.again 0, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle501_wins : (puzzle501 4800).Wins := by win_search

theorem puzzle501_lp4801 : ¬ (puzzle501 4801).Wins := by no_win_search

/-- 再度召唤是这回合的通常召唤：之后不能再通常召唤，通常召唤过的话也不能再度召唤；一只怪兽只能再度召唤一次；守备表示的再度召唤之后还是
守备表示。结果是怪兽的（卡名、是不是守备表示、是不是通常怪兽）和通常召唤有没有用掉 -/
theorem puzzle501_rules :
    let s := fun p => State.setup { monsters := [chthonianEmperorDragon.toMonster p], hand := [geminiElf] } {};
    let up := [Action.again 0, .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos == .defense, m.spec.normal), t.me.normalSummoned);
    [see (s .attack) [], see (s .attack) up, see (s .defense) up] =
      [some ([("地狱帝王龙", false, true)], false), some ([("地狱帝王龙", false, false)], true),
        some ([("地狱帝王龙", true, false)], true)] ∧
    ((s .attack).run (up ++ [.summon 0 []])).isSome = false ∧
    ((s .attack).run ([.summon 0 []] ++ [.pass, .pass, .again 0])).isSome = false ∧
    ((s .attack).run (up ++ [.again 0])).isSome = false := by decide +kernel

/-- 再度召唤的时机：里侧表示的不行，反转召唤之后可以；不是二重怪兽的不行；再度召唤之后这回合不能手动改变表示形式，先改变表示形式、
先攻击（主要阶段 2）再再度召唤都可以 -/
theorem puzzle501_when_rules :
    let s := fun p => State.setup { monsters := [chthonianEmperorDragon.toMonster p] } {};
    let up := [Action.again 0, .pass, .pass];
    let flip := [Action.changePosition 0, .pass, .pass];
    let atk := [Action.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .toMain2];
    ((s .attack).run (up ++ [.changePosition 0])).isSome = false ∧
    ((s .defense).run (.changePosition 0 :: up)).isSome = true ∧
    ((s .faceDown).run [.again 0]).isSome = false ∧
    ((s .faceDown).run (flip ++ up)).isSome = true ∧
    ((s .attack).run (atk ++ up)).isSome = true ∧
    ((State.setup { monsters := [geminiElf.toMonster] } {}).run [.again 0]).isSome = false := by decide +kernel

/-- 再度召唤会被神之宣告无效：怪兽从场上被破坏，通常召唤也用掉了；再度召唤成功之后可以发动落穴。死者苏生特殊召唤出来的二重怪兽也还没有
再度召唤，可以接着再度召唤。墓地里的二重怪兽当作通常怪兽，回忆的秋千可以特殊召唤 -/
theorem puzzle501_more_rules :
    let s := fun h g t => State.setup { monsters := [geminiLancer.toMonster], hand := h, grave := g }
      { spellTraps := [Card.toSet t] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.asleep), t.me.grave.map (·.name), t.me.normalSummoned, t.opp.lp);
    let get := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    [see (s [geminiElf] [] solemnJudgment) [.again 0, .activateSet 0 none, .pass, .pass],
      see (s [] [] trapHole) [.again 0, .pass, .activateSet 0 none, .pass, .pass],
      see (s [monsterReborn] [chthonianEmperorDragon] trapHole) get,
      see (s [monsterReborn] [chthonianEmperorDragon] sevenToolsOfTheBandit) (get ++ [.again 1, .pass, .pass]),
      see (s [swingOfMemories] [goggleGolem] trapHole) get] =
    [some ([], ["二重枪兵"], true, 4000), some ([], ["二重枪兵"], true, 8000),
      some ([("二重枪兵", true), ("地狱帝王龙", true)], ["死者苏生"], false, 8000),
      some ([("二重枪兵", true), ("地狱帝王龙", false)], ["死者苏生"], true, 8000),
      some ([("二重枪兵", true), ("巨人 果戈尔", true)], ["回忆的秋千"], false, 8000)] := by decide +kernel

/-- 手卡里的二重怪兽不是通常怪兽：古之规则（从手卡特殊召唤 1 只 5 星以上的通常怪兽）不能特殊召唤地狱帝王龙，可以特殊召唤恶魔召唤 -/
theorem puzzle501_hand_rules :
    let s := fun c => State.setup { hand := [ancientRules, c] } {};
    ((s chthonianEmperorDragon).run [.activate 0 none]).isSome = false ∧
    ((s summonedSkull).run [.activate 0 none]).isSome = true := by decide +kernel

/-! ## 残局 502：力量解放

和上一个残局一样的场面，手卡多了力量解放（速攻魔法；自己场上全部表侧表示的二重怪兽变成再度召唤的状态），但是对手盖放着落穴（破坏召唤成功
的攻击力 1000 以上的怪兽），基本分 5800。

再度召唤的话会被落穴破坏。力量解放不是召唤，对手不能发动落穴：二重枪兵贯穿 1000，地狱帝王龙两次直接攻击，1000 + 2400 × 2 = 5800。 -/

def puzzle502 (lp : Nat) : State :=
  State.setup { monsters := [chthonianEmperorDragon.toMonster, geminiLancer.toMonster],
                hand := [unleashYourPower, geminiElf] }
    { lp, monsters := [clawReacher.toMonster .defense], spellTraps := [trapHole.toSet] }

theorem puzzle502_line :
    (puzzle502 5800).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle502_wins : (puzzle502 5800).Wins := by win_search

theorem puzzle502_lp5801 : ¬ (puzzle502 5801).Wins := by no_win_search

/-- 力量解放只管发动时表侧表示、还没有再度召唤的二重怪兽，一只都没有的话不能发动；连锁月之书变成里侧表示的那只不管。再度召唤之后原本的
攻击力·守备力变化：巨人 果戈尔 2100、黎明守卫者守备力 2300。结果是怪兽的（卡名、原本攻击力、原本守备力、是不是还没有再度召唤） -/
theorem puzzle502_rules :
    let s := fun m h t => State.setup { monsters := m, hand := h } { spellTraps := t };
    let up := [Action.activate 0 none, .pass, .pass];
    let book := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      t.me.monsters.map fun m => (m.name, m.origAtk, m.origDfn, m.asleep);
    let gol := goggleGolem.toMonster;
    let hid := goggleGolem.toMonster .faceDown;
    [see (s [gol, dawnbreakGardna.toMonster, geminiElf.toMonster, hid] [unleashYourPower] []) up,
      see (s [geminiElf.toMonster, hid] [unleashYourPower] []) up,
      see (s [gol, geminiLancer.toMonster] [unleashYourPower] [bookOfMoon.toSet])
        [.activate 0 none, .activateSet 0 (some (.monster .mine 0)), .pass, .pass],
      see (s [gol] [unleashYourPower, bookOfMoon] []) (up ++ book)] =
    [some [("巨人 果戈尔", 2100, 500, false), ("黎明守卫者", 1500, 2300, false), ("双生精灵", 1900, 900, false),
        ("巨人 果戈尔", 1500, 500, true)],
      none,
      some [("巨人 果戈尔", 1500, 500, true), ("二重枪兵", 1800, 1400, false)],
      some [("巨人 果戈尔", 1500, 500, true)]] := by decide +kernel

/-- 被月之书变成里侧表示之后，再度召唤的状态没有了：反转召唤之后可以再度召唤一次。龙影鱼 雷龙鳐再度召唤之后攻击力 2300，
攻击过的话战斗阶段结束时变成守备表示 -/
theorem puzzle502_flip_rules :
    let s := fun c h => State.setup { monsters := [Card.toMonster c], hand := unleashYourPower :: h } {};
    let up := [Action.activate 0 none, .pass, .pass];
    let book := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass];
    let atk := [Action.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .toMain2];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.origAtk, m.pos == .defense), t.opp.lp);
    see (s goggleGolem [bookOfMoon]) (up ++ book ++ [.changePosition 0, .pass, .pass]) =
      some ([(1500, false)], 8000) ∧
    see (s goggleGolem [bookOfMoon]) (up ++ book ++ [.changePosition 0, .pass, .pass, .again 0]) =
      some ([(2100, false)], 8000) ∧
    see (s phantomDragonrayBronto []) (up ++ atk) = some ([(2300, true)], 5700) := by decide +kernel

/-- 禁忌的圣杯：再度召唤过的巨人 果戈尔变回原本的 1500（再上升 400）；还没有再度召唤的变成没有效果的效果怪兽，不能再度召唤 -/
theorem puzzle502_more_rules :
    let s := State.setup { monsters := [goggleGolem.toMonster], hand := [unleashYourPower, forbiddenChalice] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      t.me.monsters.map fun m => (t.atkOf .mine m, m.asleep, m.spec.normal);
    see s [.activate 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass] =
      some [(1900, false, false)] ∧
    see s [.activate 1 (some (.monster .mine 0)), .pass, .pass] = some [(1900, false, false)] ∧
    (s.run [.activate 1 (some (.monster .mine 0)), .pass, .pass, .again 0]).isSome = false ∧
    (s.run [.activate 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass, .again 0]).isSome =
      false := by decide +kernel

/-! ## 残局 503：炎妖蝶 维尔普斯

自己场上有炎妖蝶 维尔普斯（攻 1500；再度召唤之后可以解放自己，把墓地 1 只别的二重怪兽以再度召唤的状态特殊召唤）和双生精灵（攻 1900），手卡有
血腥魔兽人（攻 1900），墓地有二重枪兵、地狱帝王龙和恶魔召唤（攻 2500）；对手场上什么都没有，基本分 6700。

再度召唤炎妖蝶 维尔普斯，解放它，特殊召唤地狱帝王龙：它已经是再度召唤的状态，可以攻击两次，1900 + 2400 × 2 = 6700。恶魔召唤不是二重怪兽，不能选。 -/

def puzzle503 (lp : Nat) : State :=
  State.setup { monsters := [blazewingButterfly.toMonster, geminiElf.toMonster], hand := [vorseRaider],
                grave := [geminiLancer, chthonianEmperorDragon, summonedSkull] } { lp }

theorem puzzle503_line :
    (puzzle503 6700).isLethal [.again 0, .pass, .pass, .ignite 0 [0] (some (.grave .mine 1)), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle503_wins : (puzzle503 6700).Wins := by win_search

theorem puzzle503_lp6701 : ¬ (puzzle503 6701).Wins := by no_win_search

/-- 炎妖蝶 维尔普斯没有再度召唤的话不能发动；不能选同名卡、不是二重怪兽的卡。化合兽 氢素鹰（丢弃 1 张手卡，守备表示特殊召唤）特殊召唤的
没有再度召唤，要先有对象才能丢弃。结果是怪兽的（卡名、是不是守备表示、是不是还没有再度召唤） -/
theorem puzzle503_rules :
    let s := fun m h g => State.setup { monsters := [Card.toMonster m], hand := h, grave := g } {};
    let use := fun i => [Action.ignite 0 [0] (some (.grave .mine i)), .pass, .pass];
    let up := fun i => [Action.again 0, .pass, .pass] ++ use i;
    let see := fun (a : State) l => (a.run l).map fun t =>
      t.me.monsters.map fun m => (m.name, m.pos == .defense, m.asleep);
    ((s blazewingButterfly [] [geminiLancer]).run (use 0)).isSome = false ∧
    see (s blazewingButterfly [] [geminiLancer]) (up 0) = some [("二重枪兵", false, false)] ∧
    ((s blazewingButterfly [] [blazewingButterfly]).run (up 0)).isSome = false ∧
    ((s blazewingButterfly [] [geminiElf]).run (up 0)).isSome = false ∧
    see (s chemicritterHydronHawk [ookazi] [geminiLancer]) (up 0) =
      some [("化合兽 氢素鹰", false, false), ("二重枪兵", true, true)] ∧
    see (s chemicritterHydronHawk [geminiLancer] [goggleGolem]) (up 1) =
      some [("化合兽 氢素鹰", false, false), ("二重枪兵", true, true)] ∧
    ((s chemicritterHydronHawk [geminiLancer] []).run (up 0)).isSome = false := by decide +kernel

/-- 看是不是通常怪兽的卡：圣骑士 高文（自己场上有光属性通常怪兽的话可以从手卡特殊召唤）在骑士 迪·格雷法还没有再度召唤时可以特殊召唤，
再度召唤之后不行；投人的巨魔（解放 1 只通常怪兽，给对方 800 伤害）可以解放还没有再度召唤的二重枪兵，再度召唤过的、里侧表示的不行，
里侧表示的双生精灵可以 -/
theorem puzzle503_more_rules :
    let up := fun i => [Action.again i, .pass, .pass];
    let a := State.setup { monsters := [knightDayGrepher.toMonster], hand := [nobleKnightGawayn] } {};
    let b := fun m => State.setup { monsters := [manThroTro.toMonster, m] } {};
    ((a.run [.proc 0 true []]).isSome, (a.run (up 0 ++ [.proc 0 true []])).isSome) = (true, false) ∧
    (((b geminiLancer.toMonster).run [.ignite 0 [1] none, .pass, .pass]).map fun t =>
      (t.opp.lp, t.me.grave.map (·.name))) = some (7200, ["二重枪兵"]) ∧
    ((b geminiLancer.toMonster).run (up 1 ++ [.ignite 0 [1] none])).isSome = false ∧
    ((b (geminiLancer.toMonster .faceDown)).run [.ignite 0 [1] none]).isSome = false ∧
    ((b (geminiElf.toMonster .faceDown)).run [.ignite 0 [1] none]).isSome = true := by decide +kernel

/-! ## 残局 504：巨型植物

自己场上有巨型植物（攻 2400；再度召唤之后 1 回合 1 次，可以从手卡·墓地特殊召唤 1 只昆虫族·植物族怪兽），手卡有力量解放和铁钢装甲虫（攻 2800），
墓地有另一只巨型植物；对手场上什么都没有，基本分 7600。

力量解放和通常召唤各让一只巨型植物得到效果：第一只特殊召唤墓地的巨型植物，再让那一只再度召唤，特殊召唤铁钢装甲虫，
2400 + 2400 + 2800 = 7600。力量解放先用后用都行。 -/

def puzzle504 (lp : Nat) : State :=
  State.setup { monsters := [gigaplant.toMonster], hand := [unleashYourPower, metalArmoredBug], grave := [gigaplant] }
    { lp }

theorem puzzle504_line :
    (puzzle504 7600).isLethal [.activate 0 none, .pass, .pass, .ignite 0 [] none, .pass, .pass,
      .choose (some (.gy 0 false)), .again 1, .pass, .pass, .ignite 1 [] none, .pass, .pass,
      .choose (some (.hand 0 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle504_wins : (puzzle504 7600).Wins := by win_search

theorem puzzle504_lp7601 : ¬ (puzzle504 7601).Wins := by no_win_search

/-- 巨型植物：没有再度召唤的话不能发动，1 回合 1 次，只能选昆虫族·植物族怪兽（手卡、墓地都行） -/
theorem puzzle504_rules :
    let s := fun m h g d => State.setup { monsters := [Card.toMonster m], hand := h, grave := g, deck := d } {};
    let use := fun x => [Action.ignite 0 [] none, .pass, .pass, .choose (some x)];
    let up := fun x => [Action.again 0, .pass, .pass] ++ use x;
    let see := fun (a : State) l => (a.run l).map fun t =>
      t.me.monsters.map fun m => (m.name, m.pos == .defense, m.asleep);
    let giga := s gigaplant [metalArmoredBug] [geminiElf, blazewingButterfly] [];
    (giga.run (use (.hand 0 false))).isSome = false ∧
    see giga (up (.hand 0 false)) = some [("巨型植物", false, false), ("铁钢装甲虫", false, false)] ∧
    see giga (up (.gy 1 true)) = some [("巨型植物", false, false), ("炎妖蝶 维尔普斯", true, true)] ∧
    (giga.run (up (.gy 0 false))).isSome = false ∧
    (giga.run (up (.gy 1 true) ++ [.ignite 0 [] none])).isSome = false ∧
    ((s gigaplant [geminiElf] [] []).run [.again 0, .pass, .pass, .ignite 0 [] none]).isSome = false := by
  decide +kernel

/-- 龙王之圣刻印（解放自己，从手卡·卡组·墓地守备表示特殊召唤 1 只「圣刻」怪兽）：不能选同名卡 -/
theorem puzzle504_more_rules :
    let s := fun h g d => State.setup { monsters := [hieraticSealOfTheDragonKing.toMonster], hand := h, grave := g,
                                        deck := d } {};
    let up := fun x => [Action.again 0, .pass, .pass, .ignite 0 [0] none, .pass, .pass, .choose (some x)];
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map fun m => (m.name, m.pos == .defense);
    let sun := hieraticSealOfTheSunDragonOverlord;
    see (s [] [] [sun, hieraticSealOfTheDragonKing]) (up (.deck 0 true)) = some [("神龙之圣刻印", true)] ∧
    see (s [sun] [] []) (up (.hand 0 true)) = some [("神龙之圣刻印", true)] ∧
    see (s [] [sun] []) (up (.gy 0 true)) = some [("神龙之圣刻印", true)] ∧
    ((s [] [] [sun, hieraticSealOfTheDragonKing]).run (up (.deck 1 true))).isSome = false := by decide +kernel

/-! ## 残局 505：未来侍

自己场上有未来侍（攻 1600；再度召唤之后 1 回合 1 次，可以把自己墓地 1 只怪兽除外，破坏场上 1 只表侧表示的怪兽），手卡有死者苏生和双生精灵，
墓地有精灵剑士（攻 1400）；对手场上有青眼白龙（攻 3000），基本分 4600。

再度召唤未来侍，除外精灵剑士，破坏青眼白龙，再用死者苏生把它特殊召唤到自己场上：1600 + 3000 = 4600。先用死者苏生特殊召唤精灵剑士
的话，墓地里没有怪兽可以除外了。 -/

def puzzle505 (lp : Nat) : State :=
  State.setup { monsters := [futureSamurai.toMonster], hand := [monsterReborn, geminiElf], grave := [celticGuardian] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle505_line :
    (puzzle505 4600).isLethal [.again 0, .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.grave .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle505_wins : (puzzle505 4600).Wins := by win_search

theorem puzzle505_lp4601 : ¬ (puzzle505 4601).Wins := by no_win_search

/-- 把墓地的怪兽除外作为代价：未来侍正好除外 1 只怪兽（魔法卡不行），墓地里没有怪兽、对象是里侧表示的话不能发动，1 回合 1 次。
结果是（手卡、墓地、除外、对方场上的怪兽数） -/
theorem puzzle505_rules :
    let s := fun g o => State.setup { monsters := [futureSamurai.toMonster], grave := g } { monsters := o };
    let use := fun ts => [Action.ignite 0 ts (some (.monster .opp 0)), .pass, .pass];
    let up := fun ts => [Action.again 0, .pass, .pass] ++ use ts;
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.grave.map (·.name), t.me.banished.map (·.name), t.opp.monsters.length);
    let blue := blueEyesWhiteDragon.toMonster;
    see (s [ookazi, geminiElf] [blue]) (up [1]) = some (["昼夜的大火灾"], ["双生精灵"], 0) ∧
    ((s [ookazi, geminiElf] [blue]).run (use [1])).isSome = false ∧
    ((s [ookazi, geminiElf] [blue]).run (up [0])).isSome = false ∧
    ((s [ookazi] [blue]).run (up [0])).isSome = false ∧
    ((s [geminiElf, geminiElf] [blue]).run (up [0, 1])).isSome = false ∧
    ((s [geminiElf] [blueEyesWhiteDragon.toMonster .faceDown]).run (up [0])).isSome = false ∧
    ((s [geminiElf, geminiElf] [blue, blue]).run (up [0] ++ use [0])).isSome = false := by decide +kernel

/-- 宝石骑士·堇青（除外自己墓地 1 只「宝石」怪兽，把墓地 1 张「宝石骑士」卡加入手卡）：除外之后还要有别的「宝石骑士」卡可以选；
宝石骑士·琥珀（从手卡把 1 张「宝石骑士」卡送去墓地，把除外的 1 只怪兽加入手卡）。对象的编号是支付代价之后的。
结果是（手卡、墓地、除外） -/
theorem puzzle505_more_rules :
    let s := fun m h g b => State.setup { monsters := [Card.toMonster m], hand := h, grave := g, banished := b } {};
    let up := fun ts x => [Action.again 0, .pass, .pass, .ignite 0 ts (some x), .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.hand.map (·.name), t.me.grave.map (·.name), t.me.banished.map (·.name));
    let io := s gemKnightIolite [];
    let am := s gemKnightAmber [gemKnightGarnet, geminiElf] [];
    see (io [gemKnightAmber, gemKnightGarnet, geminiElf] []) (up [0] (.grave .mine 0)) =
      some (["宝石骑士·红榴"], ["双生精灵"], ["宝石骑士·琥珀"]) ∧
    ((io [gemKnightAmber, gemKnightGarnet, geminiElf] []).run (up [2] (.grave .mine 0))).isSome = false ∧
    ((io [gemKnightAmber, geminiElf] []).run (up [0] (.grave .mine 0))).isSome = false ∧
    see (am [blueEyesWhiteDragon]) (up [0] (.banished .mine 0)) =
      some (["双生精灵", "青眼白龙"], ["宝石骑士·红榴"], []) ∧
    ((am [blueEyesWhiteDragon]).run (up [1] (.banished .mine 0))).isSome = false ∧
    ((am []).run (up [0] (.banished .mine 0))).isSome = false := by decide +kernel

/-! ## 残局 506：黑兽龙

自己场上有曼陀罗天使号手（调整，4 星）和二重枪兵（4 星），手卡有地狱帝王龙，额外卡组有黑兽龙（8 星同调怪兽，攻 3000；素材要调整以外的二重怪兽；
1 回合 1 次，可以把手卡 1 只二重怪兽送去墓地，破坏对方 1 张魔法·陷阱卡；被破坏送去墓地时，可以把自己墓地 1 只二重怪兽以再度召唤的状态特殊召唤）；
对手盖放着炸裂装甲和神圣防护罩 -反射镜力-，基本分 3000。

同调召唤黑兽龙，丢弃地狱帝王龙破坏其中一张。对手不管另一张的话黑兽龙直接攻击，3000；对手发动另一张破坏黑兽龙的话，特殊召唤的地狱帝王龙可以攻击
两次，4800。 -/

def puzzle506 (lp : Nat) : State :=
  State.setup { monsters := [angelTrumpeter.toMonster, geminiLancer.toMonster], hand := [chthonianEmperorDragon],
                extra := [blackBrutdrago] } { lp, spellTraps := [sakuretsuArmor.toSet, mirrorForce.toSet] }

theorem puzzle506_line :
    (puzzle506 3000).isLethal [.extraSummon 0 [0, 1] false .main, .pass, .pass,
      .ignite 0 [0] (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass, .trigger 0 (some (.grave .mine 2)), .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle506_wins : (puzzle506 3000).Wins := by win_search

theorem puzzle506_lp3001 : ¬ (puzzle506 3001).Wins := by no_win_search

/-- 黑兽龙的素材：还没有再度召唤的、再度召唤过的二重怪兽都可以，双生精灵不行，里侧表示的不行。丢弃的要是二重怪兽，只能破坏魔法·陷阱卡。
被战斗破坏的话效果也诱发，特殊召唤的二重怪兽已经是再度召唤的状态。结果是怪兽的（卡名、原本攻击力） -/
theorem puzzle506_rules :
    let s := fun m h g o t => State.setup { monsters := m, hand := h, grave := g, extra := [blackBrutdrago] }
      { monsters := o, spellTraps := t };
    let syn := [Action.extraSummon 0 [0, 1] false .main, .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map fun m => (m.name, m.origAtk);
    let tun := angelTrumpeter.toMonster;
    let brut := [blackBrutdrago.toMonster];
    let hand := [goggleGolem, geminiElf];
    let elf := [geminiElf.toMonster];
    let trap := [sakuretsuArmor.toSet];
    see (s [tun, geminiLancer.toMonster] [] [] [] []) syn = some [("黑兽龙", 3000)] ∧
    see (s [tun, geminiLancer.toMonster] [] [] [] []) ([.again 1, .pass, .pass] ++ syn) = some [("黑兽龙", 3000)] ∧
    ((s [tun, geminiElf.toMonster] [] [] [] []).run syn).isSome = false ∧
    ((s [tun, geminiLancer.toMonster .faceDown] [] [] [] []).run syn).isSome = false ∧
    ((s brut hand [] elf trap).run [.ignite 0 [0] (some (.spellTrap .opp 0))]).isSome = true ∧
    ((s brut hand [] elf trap).run [.ignite 0 [1] (some (.spellTrap .opp 0))]).isSome = false ∧
    ((s brut hand [] elf trap).run [.ignite 0 [0] (some (.monster .opp 0))]).isSome = false ∧
    see (s brut [] [geminiElf, goggleGolem] [blueEyesWhiteDragon.toMonster] [])
        [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 (some (.grave .mine 1)),
          .pass, .pass] = some [("巨人 果戈尔", 2100)] ∧
    ((s brut [] [geminiElf, goggleGolem] [blueEyesWhiteDragon.toMonster] []).run
        [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
          .trigger 0 (some (.grave .mine 0))]).isSome = false := by decide +kernel

/-! ## 残局 507：二重电光

自己场上有二重枪兵，手卡有二重电光（速攻魔法；把自己场上 1 只表侧表示的 4 星二重怪兽解放，破坏场上 1 张卡，抽 1 张卡）和双生精灵，卡组最上面是
死者苏生；对手场上有青眼白龙，基本分 4900。

二重电光不管二重枪兵有没有再度召唤：解放它破坏青眼白龙，抽到死者苏生，把青眼白龙特殊召唤到自己场上，再召唤双生精灵，
3000 + 1900 = 4900。 -/

def puzzle507 (lp : Nat) : State :=
  State.setup { monsters := [geminiLancer.toMonster], hand := [geminiSpark, geminiElf], deck := [monsterReborn] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle507_line :
    (puzzle507 4900).isLethal [.activate 0 (some (.monster .opp 0)) [0], .pass, .pass,
      .activate 1 (some (.grave .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle507_wins : (puzzle507 4900).Wins := by win_search

theorem puzzle507_lp4901 : ¬ (puzzle507 4901).Wins := by no_win_search

/-- 二重电光解放的要是表侧表示的 4 星二重怪兽（再度召唤过的也可以；6 星的地狱帝王龙、双生精灵、里侧表示的不行），卡组要够抽卡；
也可以破坏自己的卡 -/
theorem puzzle507_rules :
    let s := fun m d => State.setup { monsters := m, hand := [geminiSpark], deck := d }
      { monsters := [blueEyesWhiteDragon.toMonster] };
    let use := fun w => [Action.activate 0 (some (.monster w 0)) [0], .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.length, t.opp.monsters.length, t.me.hand.map (·.name));
    see (s [geminiLancer.toMonster] [geminiElf]) (use .opp) = some (0, 0, ["双生精灵"]) ∧
    see (s [geminiLancer.toMonster] [geminiElf]) ([.again 0, .pass, .pass] ++ use .opp) =
      some (0, 0, ["双生精灵"]) ∧
    see (s [geminiLancer.toMonster, geminiElf.toMonster] [geminiElf]) (use .mine) = some (0, 1, ["双生精灵"]) ∧
    ((s [chthonianEmperorDragon.toMonster] [geminiElf]).run (use .opp)).isSome = false ∧
    ((s [geminiElf.toMonster] [geminiElf]).run (use .opp)).isSome = false ∧
    ((s [geminiLancer.toMonster .faceDown] [geminiElf]).run (use .opp)).isSome = false ∧
    ((s [geminiLancer.toMonster] []).run (use .opp)).isSome = false := by decide +kernel

/-! ## 残局 508：古代的机械骑士

自己场上有古代的机械骑士（攻 1800；再度召唤之后，攻击的场合对方直到伤害步骤结束时不能发动魔法·陷阱卡），手卡有双生精灵和突进（攻击力上升 700）；
对手盖放着炸裂装甲和神圣防护罩 -反射镜力-，基本分 2500。

再度召唤古代的机械骑士，用突进，直接攻击：对手的两张陷阱卡都不能发动，1800 + 700 = 2500。召唤双生精灵的话两只都过不去。 -/

def puzzle508 (lp : Nat) : State :=
  State.setup { monsters := [ancientGearKnight.toMonster], hand := [geminiElf, rushRecklessly] }
    { lp, spellTraps := [sakuretsuArmor.toSet, mirrorForce.toSet] }

theorem puzzle508_line :
    (puzzle508 2500).isLethal [.again 0, .pass, .pass, .activate 1 (some (.monster .mine 0)), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle508_wins : (puzzle508 2500).Wins := by win_search

theorem puzzle508_lp2501 : ¬ (puzzle508 2501).Wins := by no_win_search

/-- 没有再度召唤的古代的机械骑士攻击时对手可以发动炸裂装甲。给对方伤害的起动效果：灼热王 派隆（再度召唤之后 1 回合 1 次，1000）、
无赖特急 蝙蝠列车（500，发动的回合不能进行战斗阶段，所以主要阶段 2 不能发动） -/
theorem puzzle508_rules :
    let s := fun m t => State.setup { monsters := [Card.toMonster m] } { spellTraps := t };
    let up := [Action.again 0, .pass, .pass];
    let burn := [Action.ignite 0 [] none, .pass, .pass];
    let atk := [Action.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters.length, t.opp.lp);
    see (s ancientGearKnight [sakuretsuArmor.toSet]) atk = some (0, 8000) ∧
    see (s ancientGearKnight [sakuretsuArmor.toSet]) (up ++ atk) = none ∧
    see (s kingPyron []) burn = none ∧
    see (s kingPyron []) (up ++ burn) = some (1, 7000) ∧
    see (s kingPyron []) (up ++ burn ++ burn) = none ∧
    see (s ruffianRailcar []) burn = some (1, 7500) ∧
    see (s ruffianRailcar []) (burn ++ [.toBattle]) = none ∧
    see (s ruffianRailcar []) (burn ++ burn) = none ∧
    see (s ruffianRailcar []) ([.toBattle, .pass, .pass, .toMain2] ++ burn) = none := by decide +kernel

/-- 再度召唤之后战斗破坏对方怪兽送去墓地时的效果：幸运之吹笛人抽 1 张卡（必须发动），宝石骑士·红缟从卡组把 1 张「宝石骑士」卡加入手卡；
没有再度召唤的话什么都没有。结果是（手卡、待处理的效果数） -/
theorem puzzle508_more_rules :
    let s := fun m => State.setup { monsters := [Card.toMonster m], deck := [geminiElf, gemKnightGarnet] }
      { monsters := [clawReacher.toMonster] };
    let up := [Action.again 0, .pass, .pass];
    let atk := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.hand.map (·.name), t.pending.length);
    see (s luckyPiedPiper) atk = some ([], 0) ∧
    see (s luckyPiedPiper) (up ++ atk ++ [.trigger 0 none, .pass, .pass]) = some (["双生精灵"], 0) ∧
    see (s luckyPiedPiper) (up ++ atk ++ [.pass]) = none ∧
    see (s gemKnightSardonyx) atk = some ([], 0) ∧
    see (s gemKnightSardonyx) (up ++ atk ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))]) =
      some (["宝石骑士·红榴"], 0) ∧
    see (s gemKnightSardonyx) (up ++ atk ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]) =
      none := by decide +kernel

/-! ## 残局 509：能量勇士

自己场上有能量勇士（攻 1700；自己场上再度召唤状态的二重怪兽不会被卡的效果破坏）和地狱帝王龙，手卡有双生精灵；对手盖放着神圣防护罩 -反射镜力-，
基本分 4800。

再度召唤地狱帝王龙：神圣防护罩 -反射镜力- 只能破坏能量勇士，地狱帝王龙的两次攻击都打得到，2400 × 2 = 4800。 -/

def puzzle509 (lp : Nat) : State :=
  State.setup { monsters := [energyBravery.toMonster, chthonianEmperorDragon.toMonster], hand := [geminiElf] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle509_line :
    (puzzle509 4800).isLethal [.again 1, .pass, .pass, .toBattle, .pass, .pass, .attack 1 none, .pass,
      .activateSet 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle509_wins : (puzzle509 4800).Wins := by win_search

theorem puzzle509_lp4801 : ¬ (puzzle509 4801).Wins := by no_win_search

/-- 能量勇士只保护再度召唤过的二重怪兽，不保护自己、没有再度召唤的。真红眼的凶星龙-流星之龙（再度召唤之后，自己场上别的「真红眼」怪兽不会被
战斗·效果破坏）：真红眼黑龙攻击青眼白龙也不会被破坏，伤害照样受到。结果是（自己的怪兽、自己的基本分） -/
theorem puzzle509_rules :
    let s := fun m o t => State.setup { monsters := m } { monsters := o, spellTraps := t };
    let up := fun i => [Action.again i, .pass, .pass];
    let mf := fun i => [Action.toBattle, .pass, .pass, .attack i none, .pass, .activateSet 0 none, .pass, .pass];
    let hit := [Action.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters.map (·.name), t.me.lp);
    let mir := [mirrorForce.toSet];
    let gem := [energyBravery.toMonster, geminiLancer.toMonster, goggleGolem.toMonster];
    let red := [meteorDragonRedEyesImpact.toMonster, redEyesBlackDragon.toMonster];
    let blue := [blueEyesWhiteDragon.toMonster];
    see (s gem [] mir) (mf 1) = some ([], 8000) ∧
    see (s gem [] mir) (up 1 ++ mf 1) = some (["二重枪兵"], 8000) ∧
    see (s red [] mir) (mf 1) = some ([], 8000) ∧
    see (s red [] mir) (up 0 ++ mf 1) = some (["真红眼黑龙"], 8000) ∧
    see (s red blue []) hit = some (["真红眼的凶星龙-流星之龙"], 7400) ∧
    see (s red blue []) (up 0 ++ hit) = some (["真红眼的凶星龙-流星之龙", "真红眼黑龙"], 7400) := by
  decide +kernel

/-! ## 残局 510：双蝎

手卡有双蝎（攻 1600；召唤·特殊召唤成功时，可以从手卡特殊召唤 1 只 4 星以下的二重怪兽）、二重枪兵和力量解放；对手场上有守备表示的利爪杀手（守 800），
基本分 2600。

召唤双蝎，特殊召唤二重枪兵，这时通常召唤已经用掉了，力量解放让二重枪兵得到贯穿：1000 + 1600 = 2600。 -/

def puzzle510 (lp : Nat) : State :=
  State.setup { hand := [geminiScorpion, geminiLancer, unleashYourPower] }
    { lp, monsters := [clawReacher.toMonster .defense] }

theorem puzzle510_line :
    (puzzle510 2600).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle510_wins : (puzzle510 2600).Wins := by win_search

theorem puzzle510_lp2601 : ¬ (puzzle510 2601).Wins := by no_win_search

/-- 双蝎：只能选 4 星以下的二重怪兽。二重士兵：再度召唤之后 1 回合 1 次不会被战斗破坏，进行战斗的那次伤害计算后可以从卡组特殊召唤 1 只 4 星以下
的别的二重怪兽。结果是（怪兽、基本分） -/
theorem puzzle510_rules :
    let a := State.setup { hand := [geminiScorpion, geminiLancer, geminiElf, chthonianEmperorDragon] } {};
    let b := State.setup { monsters := [geminiSoldier.toMonster], deck := [geminiElf, goggleGolem, geminiSoldier] }
      { monsters := [clawReacher.toMonster] };
    let up := fun i => [Action.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand i false))];
    let hit := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let get := fun i => [Action.again 0, .pass, .pass] ++ hit ++
      [.trigger 0 none, .pass, .pass, .choose (some (.deck i false))];
    let see := fun (x : State) l => (x.run l).map fun t => (t.me.monsters.map (·.name), t.me.lp);
    see a (up 0) = some (["双蝎", "二重枪兵"], 8000) ∧
    see a (up 1) = none ∧
    see a (up 2) = none ∧
    see b hit = some ([], 7500) ∧
    see b (get 1) = some (["二重士兵", "巨人 果戈尔"], 7500) ∧
    see b (get 0) = none ∧
    see b (get 2) = none := by decide +kernel

/-- 「这个卡名的效果 1 回合只能使用 1 次」说的是省略掉的结束阶段（准备阶段）的效果的卡：仪水镜的集光从卡组把 1 只「遗式」怪兽加入手卡；
一次性学习装置让装备怪兽的攻击力按自己墓地的怪兽数上升 200；枪管供给点留在场上 -/
theorem puzzle510_more_rules :
    let find := fun i => [Action.activate 0 none, .pass, .pass, .choose (some (.deck i false))];
    let a := State.setup { hand := [focusedAquamirror], deck := [geminiElf, gishkiBeast] } {};
    let b := State.setup { monsters := [geminiElf.toMonster], hand := [disposableLearnerDevice],
                           grave := [celticGuardian, ookazi, summonedSkull] } {};
    let c := State.setup { hand := [borrelSupplier] } {};
    ((a.run (find 1)).map fun t => t.me.hand.map (·.name)) = some ["遗式兽"] ∧
    (a.run (find 0)).isSome = false ∧
    ((b.run [.activate 0 (some (.monster .mine 0)), .pass, .pass]).map (·.atksOf .mine)) = some [2300] ∧
    ((c.run [.activate 0 none, .pass, .pass]).map fun t => t.me.spellTraps.map (·.card.name)) =
      some ["枪管供给点"] := by decide +kernel

/-! ## 残局 511：暗黑武装龙

手卡有暗黑武装龙（攻 2800；自己墓地的暗属性怪兽正好 3 只的场合才能特殊召唤；从墓地除外 1 只暗属性怪兽，破坏场上 1 张卡）和
死者苏生，墓地有恶魔召唤（攻 2500）、魔天老、恶魔之镜、生化植物这 4 只暗属性怪兽；对手场上有青眼白龙（攻 3000），基本分 5300。

4 只太多了，暗黑武装龙出不来。先用死者苏生特殊召唤恶魔召唤，墓地正好剩 3 只；暗黑武装龙破坏青眼白龙，两只直接攻击，
2500 + 2800 = 5300。 -/

def puzzle511 (lp : Nat) : State :=
  State.setup { hand := [darkArmedDragon, monsterReborn],
                grave := [summonedSkull, ancientBrain, archfiendMirror, bioPlant] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle511_line :
    (puzzle511 5300).isLethal [.activate 1 (some (.grave .mine 0)), .pass, .pass, .proc 0 false [], .pass,
      .pass, .ignite 1 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle511_wins : (puzzle511 5300).Wins := by win_search

theorem puzzle511_lp5301 : ¬ (puzzle511 5301).Wins := by no_win_search

/-- 暗黑武装龙：自己墓地的暗属性怪兽正好 3 只的场合才能特殊召唤，2 只、4 只都不行；别的属性的怪兽、魔法卡不算在里面 -/
theorem puzzle511_rules :
    let s := fun g => State.setup { hand := [darkArmedDragon], grave := g } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let up := [Action.proc 0 false [], .pass, .pass];
    let d := [ancientBrain, archfiendMirror];
    [see (s d) up, see (s (d ++ [bioPlant])) up, see (s (d ++ [bioPlant, summonedSkull])) up,
      see (s (d ++ [bioPlant, geminiElf, foolishBurial])) up, see (s (d ++ [geminiElf])) up] =
      [none, some ["暗黑武装龙"], none, some ["暗黑武装龙"], none] := by decide +kernel

/-- 暗黑武装龙的效果：除外 1 只暗属性怪兽，破坏场上 1 张卡，1 回合可以用好几次；也可以破坏自己。正规召唤过的暗黑武装龙也不能用死者苏生
特殊召唤；墓地没有暗属性怪兽的话不能发动。结果是（自己的怪兽、对手的怪兽、对手的魔法陷阱的张数，自己的墓地，自己除外的卡） -/
theorem puzzle511_destroy_rules :
    let s := fun g => State.setup { monsters := [darkArmedDragon.toMonster], hand := [monsterReborn], grave := g }
      { monsters := [geminiElf.toMonster], spellTraps := [mirrorForce.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.length, t.opp.monsters.length, t.opp.spellTraps.length], t.me.grave.map (·.name),
        t.me.banished.map (·.name));
    let hit := fun i r => [Action.ignite 0 [i] (some r), .pass, .pass];
    let d := [ancientBrain, archfiendMirror];
    [see (s d) (hit 0 (.monster .opp 0)), see (s d) (hit 1 (.monster .opp 0) ++ hit 0 (.spellTrap .opp 0)),
      see (s d) (hit 1 (.monster .mine 0)),
      see (s d) (hit 1 (.monster .mine 0) ++ [.activate 0 (some (.grave .mine 1))]),
      see (s [geminiElf]) (hit 0 (.monster .opp 0))] =
    [some ([1, 0, 1], ["恶魔之镜"], ["魔天老"]), some ([1, 0, 0], [], ["恶魔之镜", "魔天老"]),
      some ([0, 1, 1], ["魔天老", "暗黑武装龙"], ["恶魔之镜"]), none, none] := by decide +kernel

/-- 暗灵神 翁布雷密拉热（特殊召唤成功时从卡组把攻击力 1500 以下的 1 只怪兽加入手卡）、风灵神 温德罗斯（破坏对方场上的全部魔法·陷阱卡）、
光灵神 福斯奥拉热（可以破坏对方场上的全部怪兽，不发动也行）：都要自己墓地那个属性的怪兽正好 5 只。
结果是（自己的怪兽，手卡，对手的怪兽、魔法陷阱的张数） -/
theorem puzzle511_spirit_rules :
    let s := fun c g => State.setup { hand := [c], grave := g, deck := [summonedSkull, clownZombie] }
      { monsters := [geminiElf.toMonster], spellTraps := [mirrorForce.toSet, trapHole.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.hand.map (·.name), t.opp.monsters.length, t.opp.spellTraps.length);
    let up := [Action.proc 0 false []];
    let go := up ++ [.trigger 0 none, .pass, .pass];
    let d := [ancientBrain, archfiendMirror, bioPlant, booKoo];
    let w := [bat, dancingElf, darkBat, darkShade];
    let l := [galaxySerpent, bindingChain, bioMage, crocodile];
    [see (s umbramirageTheElementalLord (d ++ [boneMouse])) (go ++ [.choose (some (.deck 1 false))]),
      see (s umbramirageTheElementalLord (d ++ [boneMouse])) (go ++ [.choose (some (.deck 0 false))]),
      see (s umbramirageTheElementalLord d) up,
      see (s umbramirageTheElementalLord (d ++ [boneMouse, summonedSkull])) up,
      see (s windroseTheElementalLord (w ++ [drollBird])) go, see (s windroseTheElementalLord w) up,
      see (s phosphorageTheElementalLord (l ++ [dipity])) go,
      see (s phosphorageTheElementalLord (l ++ [dipity])) (up ++ [.pass]),
      see (s phosphorageTheElementalLord (l ++ [geminiElf])) up] =
    [some (["暗灵神 翁布雷密拉热"], ["杀人小丑僵尸"], 1, 2), none, none, none,
      some (["风灵神 温德罗斯"], [], 1, 0), none, some (["光灵神 福斯奥拉热"], [], 0, 2),
      some (["光灵神 福斯奥拉热"], [], 1, 2), none] := by decide +kernel

/-! ## 残局 512：裁决之龙

手卡有裁决之龙（攻 3000；自己墓地有 4 种以上的「光道」怪兽才能特殊召唤；支付 1000 基本分，破坏场上其他的卡）和光之援军（把卡组
最上面 3 张送去墓地，再从卡组把 1 只 4 星以下的「光道」怪兽加入手卡），墓地有光道圣骑士 简、光道圣灵 夏尔；卡组最上面 3 张里有
光道召唤师 露米娜丝、光道龙 格拉古尼斯，最下面还有一张简。对手场上有青眼白龙、恶魔召唤，盖着神圣防护罩 -反射镜力-，基本分 4800。

光之援军的代价凑齐 4 种「光道」怪兽，简加入手卡。要等裁决之龙破坏了其他的卡以后再通常召唤简（攻 1800），不然简也会被破坏：
3000 + 1800 = 4800。 -/

def puzzle512 (lp : Nat) : State :=
  State.setup { hand := [judgmentDragon, chargeOfTheLightBrigade],
                grave := [jainLightswornPaladin, shireLightswornSpirit],
                deck := [luminaLightswornSummoner, geminiElf, gragonithLightswornDragon, jainLightswornPaladin] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle512_line :
    (puzzle512 4800).isLethal [.activate 1 none, .pass, .pass, .choose (some (.deck 0 false)), .proc 0 false [],
      .pass, .pass, .ignite 0 [] none, .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle512_wins : (puzzle512 4800).Wins := by win_search

theorem puzzle512_lp4801 : ¬ (puzzle512 4801).Wins := by no_win_search

/-- 裁决之龙：自己墓地要有卡名不同的 4 种「光道」怪兽，同名卡只算一种，别的怪兽不算；多了没关系 -/
theorem puzzle512_rules :
    let s := fun g => State.setup { hand := [judgmentDragon], grave := g } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let up := [Action.proc 0 false [], .pass, .pass];
    let three := [jainLightswornPaladin, shireLightswornSpirit, gragonithLightswornDragon];
    [see (s (three ++ [jainLightswornPaladin])) up, see (s (three ++ [luminaLightswornSummoner])) up,
      see (s (three ++ [luminaLightswornSummoner, jainLightswornPaladin])) up, see (s (three ++ [geminiElf])) up] =
      [none, some ["裁决之龙"], some ["裁决之龙"], none] := by decide +kernel

/-- 裁决之龙的效果：支付 1000 基本分，双方场上其他的卡全部破坏，里侧表示的也破坏，自己留在场上。场上没有其他的卡、基本分不够的话不能发动；
被连锁的月之书变成里侧守备表示的话，也不会破坏自己。
结果是（自己的怪兽和是不是表侧表示，对手的怪兽、自己的魔法陷阱、对手的魔法陷阱的张数，自己的基本分） -/
theorem puzzle512_sweep_rules :
    let s := fun lp t => State.setup
      { lp, monsters := [judgmentDragon.toMonster, geminiElf.toMonster], spellTraps := [trapHole.toSet] }
      { monsters := [summonedSkull.toMonster, geminiElf.toMonster .faceDown], spellTraps := [Card.toSet t] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.faceUp), t.opp.monsters.length, t.me.spellTraps.length,
        t.opp.spellTraps.length, t.me.lp);
    let go := [Action.ignite 0 [] none, .pass, .pass];
    [see (s 8000 mirrorForce) go, see (s 8000 mirrorForce) (go ++ [.ignite 0 [] none]), see (s 900 mirrorForce) go,
      see (s 8000 bookOfMoon) [.ignite 0 [] none, .activateSet 0 (some (.monster .mine 0)), .pass, .pass]] =
    [some ([("裁决之龙", true)], 0, 0, 0, 7000), none, none, some ([("裁决之龙", false)], 0, 0, 0, 7000)] := by
  decide +kernel

/-! ## 残局 513：终焉之王 迪米斯

手卡有与奈落的契约（暗属性仪式怪兽的仪式魔法，解放的怪兽等级合计正好是 8）、终焉之王 迪米斯（攻 2400；支付 2000 基本分，破坏场上其他
的卡）、恶魔召唤（6 星）、杀人小丑僵尸（2 星）、双生精灵（攻 1900）和紫翠玉龙（攻 2000）；对手场上有青眼白龙，盖着神圣防护罩
-反射镜力-，基本分 4400。

解放恶魔召唤和杀人小丑僵尸，两只 4 星怪兽留在手卡。迪米斯破坏其他的卡以后再通常召唤紫翠玉龙，2400 + 2000 = 4400。 -/

def puzzle513 (lp : Nat) : State :=
  State.setup { hand := [contractWithTheAbyss, demiseKingOfArmageddon, summonedSkull, clownZombie, geminiElf,
                         alexandriteDragon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle513_line :
    (puzzle513 4400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [1, 2] [] false)),
      .ignite 0 [] none, .pass, .pass, .summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle513_wins : (puzzle513 4400).Wins := by win_search

theorem puzzle513_lp4401 : ¬ (puzzle513 4401).Wins := by no_win_search

/-- 用与奈落的契约仪式召唤终焉之王 迪米斯：解放的手卡等级合计正好是 8（6 + 2、4 + 4、8），6 + 4 不行。结果是（怪兽，手卡，墓地） -/
theorem puzzle513_rules :
    let s := fun h => State.setup { hand := [contractWithTheAbyss, demiseKingOfArmageddon] ++ h } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.grave.map (·.name));
    let go := fun hs => [Action.activate 0 none, .pass, .pass, .choose (some (.ritual 0 hs [] false))];
    [see (s [summonedSkull, clownZombie, geminiElf]) (go [1, 2]), see (s [summonedSkull, geminiElf]) (go [1, 2]),
      see (s [geminiElf, alexandriteDragon]) (go [1, 2]), see (s [blueEyesWhiteDragon]) (go [1])] =
    [some (["终焉之王 迪米斯"], ["双生精灵"], ["恶魔召唤", "杀人小丑僵尸", "与奈落的契约"]), none,
      some (["终焉之王 迪米斯"], [], ["双生精灵", "紫翠玉龙", "与奈落的契约"]),
      some (["终焉之王 迪米斯"], [], ["青眼白龙", "与奈落的契约"])] := by decide +kernel

/-- 终焉之王 迪米斯的效果要支付 2000 基本分，只有 1900 的话不能发动。光子龙之圣骑士战斗破坏怪兽送去墓地时抽 1 张卡；手卡、卡组里没有
银河眼光子龙的话，解放自己的效果不能发动。结果是（自己的怪兽，手卡，对手的怪兽、魔法陷阱的张数，自己的基本分） -/
theorem puzzle513_more_rules :
    let s := fun lp c => State.setup { lp, monsters := [Card.toMonster c], deck := [geminiElf, clownZombie] }
      { monsters := [alexandriteDragon.toMonster .defense], spellTraps := [mirrorForce.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.hand.map (·.name), t.opp.monsters.length, t.opp.spellTraps.length, t.me.lp);
    let atk := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    [see (s 8000 demiseKingOfArmageddon) [.ignite 0 [] none, .pass, .pass],
      see (s 1900 demiseKingOfArmageddon) [.ignite 0 [] none],
      see (s 8000 paladinOfPhotonDragon) (atk ++ [.trigger 0 none, .pass, .pass]),
      see (s 8000 paladinOfPhotonDragon) [.ignite 0 [0] none]] =
    [some (["终焉之王 迪米斯"], [], 0, 0, 6000), none, some (["光子龙之圣骑士"], ["双生精灵"], 0, 1, 8000), none] := by
  decide +kernel

/-! ## 残局 514：地灵神 格兰索尔

自己场上有巨斧袭击者（地属性，攻 1700），手卡有恶魔召唤（攻 2500）和地灵神 格兰索尔（攻 2800；自己墓地的地属性怪兽正好 5 只的场合
才能特殊召唤，特殊召唤成功时可以特殊召唤双方墓地里的 1 只怪兽），墓地有 4 只地属性怪兽；对手场上有紫翠玉龙（攻 2000），墓地有
青眼白龙（攻 3000），基本分 6300。

解放巨斧袭击者上级召唤恶魔召唤，墓地的地属性怪兽正好 5 只。格兰索尔特殊召唤对手墓地的青眼白龙，
500 + 2800 + 3000 = 6300。 -/

def puzzle514 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [summonedSkull, grandsoilTheElementalLord],
                grave := [abyssFlower, acidCrawler, armaill, arlownay] }
    { lp, monsters := [alexandriteDragon.toMonster], grave := [blueEyesWhiteDragon] }

theorem puzzle514_line :
    (puzzle514 6300).isLethal [.summon 0 [0], .pass, .pass, .proc 0 false [], .trigger 0 (some (.grave .opp 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle514_wins : (puzzle514 6300).Wins := by win_search

theorem puzzle514_lp6301 : ¬ (puzzle514 6301).Wins := by no_win_search

/-- 地灵神 格兰索尔：自己墓地的地属性怪兽正好 5 只（4 只、6 只不行，别的属性的不算）；特殊召唤成功时可以特殊召唤自己或者对方墓地里的
1 只怪兽，也可以不发动。结果是（自己的怪兽，自己的墓地、对手的墓地的张数） -/
theorem puzzle514_rules :
    let s := fun g => State.setup { hand := [grandsoilTheElementalLord], grave := g }
      { grave := [blueEyesWhiteDragon] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.grave.length, t.opp.grave.length);
    let up := [Action.proc 0 false []];
    let e := [abyssFlower, acidCrawler, armaill, arlownay];
    [see (s e) up, see (s (e ++ [axeRaider, geminiElf])) up,
      see (s (e ++ [axeRaider])) (up ++ [.trigger 0 (some (.grave .mine 4)), .pass, .pass]),
      see (s (e ++ [axeRaider])) (up ++ [.trigger 0 (some (.grave .opp 0)), .pass, .pass]),
      see (s (e ++ [axeRaider, summonedSkull])) (up ++ [.pass])] =
    [none, none, some (["地灵神 格兰索尔", "巨斧袭击者"], 4, 1), some (["地灵神 格兰索尔", "青眼白龙"], 5, 0),
      some (["地灵神 格兰索尔"], 6, 1)] := by decide +kernel

/-! ## 残局 515：光灵神 福斯奥拉热

手卡有混沌巫师（攻 2300；从自己墓地除外光属性、暗属性怪兽各 1 只特殊召唤）和光灵神 福斯奥拉热（攻 2800；自己墓地的光属性怪兽正好
5 只的场合才能特殊召唤，特殊召唤成功时可以破坏对方场上的全部怪兽），墓地有 6 只光属性怪兽和魔天老（暗属性）；对手场上有青眼白龙和
守备表示的恶魔召唤，基本分 5100。

6 只光属性怪兽多了一只。混沌巫师的代价除外一只，光灵神就能特殊召唤：2300 + 2800 = 5100。 -/

def puzzle515 (lp : Nat) : State :=
  State.setup { hand := [chaosSorcerer, phosphorageTheElementalLord],
                grave := [galaxySerpent, bindingChain, bioMage, crocodile, dipity, ancientElf, ancientBrain] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster .defense] }

theorem puzzle515_line :
    (puzzle515 5100).isLethal [.proc 0 false [0, 6], .pass, .pass, .proc 0 false [], .trigger 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle515_wins : (puzzle515 5100).Wins := by win_search

theorem puzzle515_lp5101 : ¬ (puzzle515 5101).Wins := by no_win_search

/-- 光芒使者 魔道士：自己除外的光属性怪兽有 3 只以上的场合可以特殊召唤，墓地里的不算。巨大钻土虫：从自己墓地除外 1 只昆虫族怪兽特殊召唤。
结果是（自己的怪兽，自己除外的卡、对手的卡组、对手的墓地的张数） -/
theorem puzzle515_rules :
    let s := fun h g b => State.setup { hand := [h], grave := g, banished := b }
      { monsters := [geminiElf.toMonster .defense], deck := [axeRaider, bioMage] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.banished.length, t.opp.deck.length, t.opp.grave.length);
    let l := [galaxySerpent, bindingChain];
    [see (s lightrayMadoor [] l) [.proc 0 false []],
      see (s lightrayMadoor [] (l ++ [bioMage])) [.proc 0 true [], .pass, .pass],
      see (s lightrayMadoor (l ++ [bioMage]) []) [.proc 0 false []],
      see (s aztekipedeTheWormWarrior [basicInsect] []) [.proc 0 false [0], .pass, .pass],
      see (s aztekipedeTheWormWarrior [bioMage] []) [.proc 0 false [0]]] =
    [none, some (["光芒使者 魔道士"], 3, 2, 0), none, some (["巨大钻土虫"], 1, 2, 0), none] := by decide +kernel

/-- 巨大钻土虫给对方战斗伤害时，对方卡组最上面 1 张卡送去墓地。结果是对手的（卡组，墓地） -/
theorem puzzle515_battle_rules :
    let s := State.setup { monsters := [aztekipedeTheWormWarrior.toMonster] } { deck := [axeRaider, bioMage] };
    (s.run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun t => (t.opp.deck.map (·.name), t.opp.grave.map (·.name))) = some (["生化僧侣"], ["巨斧袭击者"]) := by
  decide +kernel

/-! ## 残局 516：黑羽-疾风之盖尔

手卡有黑羽-苍炎之修罗（攻 1800）、黑羽-白夜之短剑鸟（攻 800；自己场上表侧表示的怪兽只有 1 只「黑羽」怪兽的场合可以特殊召唤）和
黑羽-疾风之盖尔（攻 1300；自己场上有「黑羽」怪兽的场合可以特殊召唤，1 回合 1 次把对方 1 只怪兽的攻击力·守备力变成一半）；对手场上有
恶魔召唤（攻 2500），基本分 2650。

顺序是通常召唤修罗、特殊召唤短剑鸟、特殊召唤盖尔：先特殊召唤盖尔的话场上有 2 只怪兽，短剑鸟就出不来了。盖尔把恶魔召唤的攻击力变成
1250，自己去攻击它（50），另外两只直接攻击：50 + 1800 + 800 = 2650。 -/

def puzzle516 (lp : Nat) : State :=
  State.setup { hand := [blackwingShuraTheBlueFlame, blackwingGladiusTheMidnightSun, blackwingGaleTheWhirlwind] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle516_line :
    (puzzle516 2650).isLethal [.summon 0 [], .pass, .pass, .proc 0 false [], .pass, .pass, .proc 0 false [],
      .pass, .pass, .ignite 2 [] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle516_wins : (puzzle516 2650).Wins := by win_search

theorem puzzle516_lp2651 : ¬ (puzzle516 2651).Wins := by no_win_search

/-- 黑羽-白夜之短剑鸟：自己场上表侧表示的怪兽正好 1 只，而且是别的「黑羽」怪兽；里侧表示的怪兽不算在里面。黑羽-疾风之盖尔：自己场上有表侧
表示的别的「黑羽」怪兽就行，同名卡不行 -/
theorem puzzle516_rules :
    let s := fun h m => State.setup { hand := h, monsters := m } { monsters := [summonedSkull.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let up := [Action.proc 0 false [], .pass, .pass];
    let shura := blackwingShuraTheBlueFlame.toMonster;
    [see (s [blackwingGladiusTheMidnightSun] [shura]) up, see (s [blackwingGladiusTheMidnightSun] []) up,
      see (s [blackwingGladiusTheMidnightSun] [geminiElf.toMonster]) up,
      see (s [blackwingGladiusTheMidnightSun] [shura, geminiElf.toMonster]) up,
      see (s [blackwingGladiusTheMidnightSun] [shura, geminiElf.toMonster .faceDown]) up,
      see (s [blackwingGaleTheWhirlwind] [shura, geminiElf.toMonster]) up,
      see (s [blackwingGaleTheWhirlwind] [blackwingShuraTheBlueFlame.toMonster .faceDown]) up,
      see (s [blackwingGaleTheWhirlwind] [blackwingGaleTheWhirlwind.toMonster]) up] =
    [some ["黑羽-苍炎之修罗", "黑羽-白夜之短剑鸟"], none, none, none,
      some ["黑羽-苍炎之修罗", "双生精灵", "黑羽-白夜之短剑鸟"],
      some ["黑羽-苍炎之修罗", "双生精灵", "黑羽-疾风之盖尔"], none, none] := by decide +kernel

/-- 看场上的情况的特殊召唤：正义盟军 宇宙封闭机（对方有 2 只以上怪兽，其中有表侧表示的光属性怪兽）、极星兽 古尔法克西（对方有同调怪兽、
自己没有怪兽）、先史遗产 摩艾石像搬运器（自己场上没有卡、对方场上有卡）、冰帝家臣 埃舍尔（对方的魔法与陷阱区有 2 张以上的卡，场地魔法不算）、
机炎星-吴郊狼（自己场上有表侧表示的「炎舞」魔法·陷阱卡、没有怪兽） -/
theorem puzzle516_field_rules :
    let s := fun c m st om ost => State.setup { hand := [c], monsters := m, spellTraps := st }
      { monsters := om, spellTraps := ost };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let up := [Action.proc 0 false [], .pass, .pass];
    let elf := geminiElf.toMonster;
    let lit := alexandriteDragon.toMonster;
    let trap := trapHole.toSet;
    [see (s allyOfJusticeCosmicGateway [elf] [] [elf, lit] []) up,
      see (s allyOfJusticeCosmicGateway [] [] [elf, elf] []) up,
      see (s allyOfJusticeCosmicGateway [] [] [lit] []) up,
      see (s allyOfJusticeCosmicGateway [] [] [elf, alexandriteDragon.toMonster .faceDown] []) up,
      see (s guldfaxeOfTheNordicBeasts [] [] [gaiaKnightTheForceOfEarth.toMonster] []) up,
      see (s guldfaxeOfTheNordicBeasts [elf] [] [gaiaKnightTheForceOfEarth.toMonster] []) up,
      see (s guldfaxeOfTheNordicBeasts [] [] [elf] []) up,
      see (s chronomalyMoaiCarrier [] [] [] [trap]) up, see (s chronomalyMoaiCarrier [] [trap] [] [trap]) up,
      see (s chronomalyMoaiCarrier [] [] [] []) up,
      see (s escherTheFrostVassal [elf] [] [] [trap, trap]) up,
      see (s escherTheFrostVassal [] [] [] [trap, faceUp forest]) up,
      see (s brotherhoodOfTheFireFistCoyote [] [faceUp fireFormationGyokkou] [] []) up,
      see (s brotherhoodOfTheFireFistCoyote [] [fireFormationGyokkou.toSet] [] []) up,
      see (s brotherhoodOfTheFireFistCoyote [elf] [faceUp fireFormationGyokkou] [] []) up] =
    [some ["双生精灵", "正义盟军 宇宙封闭机"], none, none, none, some ["极星兽 古尔法克西"], none, none,
      some ["先史遗产 摩艾石像搬运器"], none, none, some ["双生精灵", "冰帝家臣 埃舍尔"], none, some ["机炎星-吴郊狼"], none,
      none] := by decide +kernel

/-- XX-剑士 加德斯特莱克（自己墓地有 2 只以上「X-剑士」怪兽、自己场上没有怪兽）、超重武者 天秤B-N（对方有 2 只以上怪兽、自己没有怪兽；
召唤·特殊召唤成功时把墓地 1 只 4 星以下的「超重武者」怪兽守备表示特殊召唤）、废铁破坏者（对方有怪兽；这样特殊召唤的话必须破坏自己场上
1 只表侧表示的「废铁」怪兽，只有它自己的话就破坏自己）。结果是（怪兽和是不是守备表示，墓地） -/
theorem puzzle516_more_rules :
    let s := fun h m g om => State.setup { hand := [h], monsters := m, grave := g } { monsters := om };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos == .defense), t.me.grave.map (·.name));
    let up := [Action.proc 0 false []];
    let elf := geminiElf.toMonster;
    let x := [xSaberAnuPiranha, xXSaberDarksoul];
    let drum := superheavySamuraiDrum;
    [see (s xXSaberGardestrike [] x []) (up ++ [.pass, .pass]), see (s xXSaberGardestrike [elf] x []) up,
      see (s xXSaberGardestrike [] [xSaberAnuPiranha, geminiElf] []) up,
      see (s superheavySamuraiScales [] [drum] [elf, elf]) (up ++ [.trigger 0 (some (.grave .mine 0)), .pass, .pass]),
      see (s superheavySamuraiScales [] [drum] [elf]) up, see (s superheavySamuraiScales [elf] [drum] [elf, elf]) up,
      see (s scrapBreaker [scrapArchfiend.toMonster] [] [elf])
        (up ++ [.trigger 0 (some (.monster .mine 0)), .pass, .pass]),
      see (s scrapBreaker [elf] [] [elf]) (up ++ [.trigger 0 (some (.monster .mine 1)), .pass, .pass]),
      see (s scrapBreaker [elf] [] [elf]) (up ++ [.trigger 0 (some (.monster .mine 0))]),
      see (s scrapBreaker [] [] []) up] =
    [some ([("XX-剑士 加德斯特莱克", false)], ["X-剑士 安娜佩瑞拉", "XX-剑士 暗黑之魂"]), none, none,
      some ([("超重武者 天秤B-N", false), ("超重武者 鼓-3", true)], []), none, none,
      some ([("废铁破坏者", false)], ["废铁死亡恶魔"]), some ([("双生精灵", false)], ["废铁破坏者"]), none, none] := by
  decide +kernel

/-- 英豪挑战者 强袭之戟兵：只有对方场上有怪兽的场合可以特殊召唤，贯穿；给对方战斗伤害时可以从卡组把 1 张「英豪」卡加入手卡。
结果是（手卡，对手的基本分） -/
theorem puzzle516_halberd_rules :
    let s := fun m => State.setup
      { hand := [heroicChallengerAssaultHalberd], monsters := m, deck := [heroicChance, geminiElf] }
      { monsters := [clawReacher.toMonster .defense] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.hand.map (·.name), t.opp.lp);
    let go := [Action.proc 0 false [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass];
    [see (s []) (go ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]), see (s []) (go ++ [.pass]),
      see (s [geminiElf.toMonster]) [.proc 0 false []]] =
    [some (["英豪机会"], 7000), some ([], 7000), none] := by decide +kernel

/-! ## 残局 517：超重武者 大草鞋-G

手卡有超重武者 大草鞋-G（自己墓地没有魔法·陷阱卡的场合可以特殊召唤，这样特殊召唤的回合只能特殊召唤「超重武者」怪兽；机械族怪兽上级
召唤的场合可以作为 2 只的解放）、古代的机械巨人（8 星，攻 3000；攻击的话对方不能发动魔法·陷阱卡）、雷击和死者苏生，墓地有恶魔召唤；对手
场上有青眼白龙，盖着神圣防护罩 -反射镜力-，基本分 3000。

先发动雷击或者死者苏生的话墓地里有魔法卡，大草鞋-G 出不来。先特殊召唤它、解放它上级召唤古代的机械巨人，再用雷击破坏青眼白龙，
古代的机械巨人直接攻击，对手不能发动反射镜力。 -/

def puzzle517 (lp : Nat) : State :=
  State.setup { hand := [superheavySamuraiBigWaraji, ancientGearGolem, raigeki, monsterReborn],
                grave := [summonedSkull] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle517_line :
    (puzzle517 3000).isLethal [.proc 0 false [], .pass, .pass, .activate 1 none, .pass, .pass, .summon 0 [0],
      .pass, .pass, .activate 0 (some (.grave .mine 2)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle517_wins : (puzzle517 3000).Wins := by win_search

theorem puzzle517_lp3001 : ¬ (puzzle517 3001).Wins := by no_win_search

/-- 剑式阴极雷火沸动机：自己场上或者墓地有「雷火沸动」怪兽的场合可以特殊召唤，1 回合 1 次；这样特殊召唤的回合只能从额外卡组特殊召唤
4 阶的超量怪兽——之后不能同调召唤大地之骑士 盖亚骑士，可以超量召唤宝石骑士·珍珠；召唤之前已经同调召唤过的没有关系。
结果是（怪兽，手卡的张数） -/
theorem puzzle517_rules :
    let s := fun h m g => State.setup
      { hand := h, monsters := m, grave := g, extra := [gaiaKnightTheForceOfEarth, gemKnightPearl] } {};
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters.map (·.name), t.me.hand.length);
    let up := [Action.proc 0 false [], .pass, .pass, .pass];
    let sync := [Action.extraSummon 0 [0, 1] false (.emz false), .pass, .pass];
    let ms := [tuneWarrior.toMonster, dragonZombie.toMonster];
    let sw := swordRyzeal;
    [see (s [sw] ms [sw]) up, see (s [sw] ms []) up, see (s [sw] ms [sw]) (up ++ sync),
      see (s [sw] ms [sw]) (sync ++ up), see (s [sw, sw] ms [sw]) (up ++ up),
      see (s [sw] [geminiElf.toMonster] [sw]) (up ++ [.extraSummon 1 [0, 1] false (.emz false), .pass, .pass])] =
    [some (["调整战士", "龙僵尸", "剑式阴极雷火沸动机"], 0), none, none,
      some (["大地之骑士 盖亚骑士", "剑式阴极雷火沸动机"], 0), none, some (["宝石骑士·珍珠"], 0)] := by decide +kernel

/-- 燃烧拳击手 练习拳手：自己场上有「燃烧拳击手」怪兽的场合可以特殊召唤，之后这回合不能进行战斗阶段。超重武者 大草鞋-G：自己墓地有魔法·
陷阱卡的话不能特殊召唤；特殊召唤之后只能特殊召唤「超重武者」怪兽，之前特殊召唤过电子龙没有关系 -/
theorem puzzle517_oath_rules :
    let s := fun h m g => State.setup { hand := h, monsters := m, grave := g } { monsters := [geminiElf.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let up := [Action.proc 0 false [], .pass, .pass];
    let box := battlinBoxerHeadgeared.toMonster;
    [see (s [battlinBoxerSparrer] [box] []) up, see (s [battlinBoxerSparrer] [box] []) (up ++ [.toBattle]),
      see (s [battlinBoxerSparrer] [geminiElf.toMonster] []) up,
      see (s [superheavySamuraiBigWaraji, monsterReborn] [] [geminiElf]) up,
      see (s [superheavySamuraiBigWaraji, monsterReborn] [] [geminiElf]) (up ++ [.activate 0 (some (.grave .mine 0))]),
      see (s [superheavySamuraiBigWaraji, monsterReborn] [] [superheavySamuraiDrum])
        (up ++ [.activate 0 (some (.grave .mine 0)), .pass, .pass]),
      see (s [superheavySamuraiBigWaraji] [] [monsterReborn]) up,
      see (s [cyberDragon, superheavySamuraiBigWaraji] [] []) (up ++ up)] =
    [some ["燃烧拳击手 护头拳手", "燃烧拳击手 练习拳手"], none, none, some ["超重武者 大草鞋-G"], none,
      some ["超重武者 大草鞋-G", "超重武者 鼓-3"], none, some ["电子龙", "超重武者 大草鞋-G"]] := by decide +kernel

/-- 急袭猛禽-鸣啭伯劳（自己场上有超量怪兽，1 回合 1 次）、同调克隆共鸣者（场上有同调怪兽，对方的也算）、创造共鸣者（自己场上有 8 星以上的
同调怪兽）、月之魔术师（对方场上有超量怪兽；召唤·特殊召唤成功时特殊召唤墓地 1 只光属性 4 星怪兽，效果无效）。
结果是（怪兽和效果是不是被无效，手卡的张数） -/
theorem puzzle517_extra_rules :
    let s := fun h m om => State.setup { hand := h, monsters := m, grave := [alexandriteDragon, geminiElf] }
      { monsters := om };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.muted), t.me.hand.length);
    let up := [Action.proc 0 false [], .pass, .pass];
    let pearl := gemKnightPearl.toMonster;
    let gaia := gaiaKnightTheForceOfEarth.toMonster;
    let elf := geminiElf.toMonster;
    [see (s [raidraptorSingingLanius] [pearl] []) up, see (s [raidraptorSingingLanius] [gaia] []) up,
      see (s [raidraptorSingingLanius, raidraptorSingingLanius] [pearl] []) (up ++ up),
      see (s [synkronResonator] [gaia] []) up, see (s [synkronResonator] [] [gaia]) up,
      see (s [synkronResonator] [pearl] []) up,
      see (s [creationResonator] [colossalFighter.toMonster] []) up, see (s [creationResonator] [gaia] []) up,
      see (s [creationResonator] [blueEyesWhiteDragon.toMonster] []) up,
      see (s [moonMagician] [elf] [pearl]) [.proc 0 false [], .trigger 0 (some (.grave .mine 0)), .pass, .pass],
      see (s [moonMagician] [pearl] [elf]) up] =
    [some ([("宝石骑士·珍珠", false), ("急袭猛禽-鸣啭伯劳", false)], 0), none, none,
      some ([("大地之骑士 盖亚骑士", false), ("同调克隆共鸣者", false)], 0), some ([("同调克隆共鸣者", false)], 0), none,
      some ([("巨人斗士", false), ("创造共鸣者", false)], 0), none, none,
      some ([("双生精灵", false), ("月之魔术师", false), ("紫翠玉龙", true)], 0), none] := by decide +kernel

/-! ## 残局 518：卫星闪灵

手卡有数字机灵（2 星，攻 1500）和卫星闪灵·蓝色喷流灵（攻 1100；自己场上有 2 星或者 2 阶的怪兽的场合可以特殊召唤，召唤·特殊召唤成功时从
卡组把 1 只其他的「卫星闪灵」怪兽加入手卡），卡组有卫星闪灵·喷流灵（攻 1300；也能这样特殊召唤）；对手场上有杀人小丑僵尸（攻 1350），
基本分 2550。

通常召唤数字机灵，再接连特殊召唤蓝色喷流灵、检索到的喷流灵：150 + 1100 + 1300 = 2550。 -/

def puzzle518 (lp : Nat) : State :=
  State.setup { hand := [digitron, sprightBlue], deck := [sprightJet, sprightBlue] }
    { lp, monsters := [clownZombie.toMonster] }

theorem puzzle518_line :
    (puzzle518 2550).isLethal [.summon 0 [], .pass, .pass, .proc 0 false [], .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .proc 0 false [], .pass, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle518_wins : (puzzle518 2550).Wins := by win_search

theorem puzzle518_lp2551 : ¬ (puzzle518 2551).Wins := by no_win_search

/-- 卫星闪灵·蓝色喷流灵：2 阶的猫鲨也可以，4 星怪兽不行；加入手卡的不能是同名卡；这个方法的特殊召唤 1 回合只能有 1 次。
结果是（怪兽，手卡） -/
theorem puzzle518_rules :
    let s := fun h m => State.setup { hand := h, monsters := m, deck := [sprightBlue, sprightJet, geminiElf] } {};
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters.map (·.name), t.me.hand.map (·.name));
    let up := [Action.proc 0 false []];
    let go := up ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))];
    let two := digitron.toMonster;
    [see (s [sprightBlue] [two]) go, see (s [sprightBlue] [two]) (go ++ [.proc 0 false [], .pass, .pass]),
      see (s [sprightBlue] [catShark.toMonster]) go, see (s [sprightBlue] [geminiElf.toMonster]) up,
      see (s [sprightBlue] [two]) (up ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]),
      see (s [sprightBlue, sprightBlue] [two]) (up ++ [.pass, .pass, .pass, .proc 0 false []])] =
    [some (["数字机灵", "卫星闪灵·蓝色喷流灵"], ["卫星闪灵·喷流灵"]),
      some (["数字机灵", "卫星闪灵·蓝色喷流灵", "卫星闪灵·喷流灵"], []), some (["猫鲨", "卫星闪灵·蓝色喷流灵"], ["卫星闪灵·喷流灵"]),
      none, none, none] := by decide +kernel

/-- 推进战士（自己场上有调整，只能表侧守备表示；自己场上的战士族怪兽攻击力上升 300）、新炎狱火源（自己场上有别的「炎狱」怪兽、对方墓地的卡
不超过 3 张）；没有寒冰手、火焰手、魔术手的话日珥手不能特殊召唤，没有灰灭之都 奥布西地暮的话灰灭都的巫女不能特殊召唤；真六武众-竹刀被解放的
场合把墓地 1 只别的「六武众」怪兽加入手卡。结果是（怪兽、攻击力、是不是守备表示，手卡） -/
theorem puzzle518_more_rules :
    let s := fun h m g og => State.setup { hand := h, monsters := m, grave := g } { grave := og };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, t.atkOf .mine m, m.pos == .defense), t.me.hand.map (·.name));
    let up := fun d => [Action.proc 0 d [], .pass, .pass];
    let three := [geminiElf, mirrorForce, trapHole];
    let dog := neoFlamvellGaruda.toMonster;
    [see (s [boostWarrior] [tuneWarrior.toMonster] [] []) (up true),
      see (s [boostWarrior] [tuneWarrior.toMonster] [] []) (up false),
      see (s [boostWarrior] [axeRaider.toMonster] [] []) (up true),
      see (s [neoFlamvellOrigin] [dog] [] three) (up false),
      see (s [neoFlamvellOrigin] [dog] [] (three ++ [axeRaider])) (up false),
      see (s [neoFlamvellOrigin] [axeRaider.toMonster] [] []) (up false),
      see (s [prominenceHand] [axeRaider.toMonster] [] []) (up false),
      see (s [priestessOfTheAshenedCity] [] [] []) (up false),
      see (s [summonedSkull] [legendarySixSamuraiShinai.toMonster] [elderOfTheSixSamurai] [])
        [.summon 0 [0], .trigger 0 (some (.grave .mine 0)), .pass, .pass]] =
    [some ([("调整战士", 1900, false), ("推进战士", 600, true)], []), none, none,
      some ([("新炎狱金翅鸟", 1200, false), ("新炎狱火源", 500, false)], []), none, none, none, none,
      some ([("恶魔召唤", 2500, false)], ["六武众的隐退者"])] := by decide +kernel

/-! ## 残局 519：红莲魔斗士

手卡有红莲魔斗士（攻 2100；自己墓地的通常怪兽正好 3 只的场合，除外其中 2 只可以特殊召唤；1 回合 1 次特殊召唤自己墓地 1 只 4 星以下的通常
怪兽），墓地有双生精灵、二重枪兵、紫翠玉龙；对手场上有守备表示的利爪杀手（守 800），基本分 3100。

二重枪兵（攻 1800）在墓地里也当作通常怪兽，所以正好 3 只。除外另外 2 只、留下二重枪兵，特殊召唤之后用这回合的通常召唤再度召唤它，得到贯穿：
1000 + 2100 = 3100。 -/

def puzzle519 (lp : Nat) : State :=
  State.setup { hand := [knightOfTheRedLotus], grave := [geminiElf, geminiLancer, alexandriteDragon] }
    { lp, monsters := [clawReacher.toMonster .defense] }

theorem puzzle519_line :
    (puzzle519 3100).isLethal [.proc 0 false [0, 2], .pass, .pass, .ignite 0 [] (some (.grave .mine 0)), .pass,
      .pass, .again 1, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle519_wins : (puzzle519 3100).Wins := by win_search

theorem puzzle519_lp3101 : ¬ (puzzle519 3101).Wins := by no_win_search

/-- 红莲魔斗士：自己墓地的通常怪兽正好 3 只，2 只、4 只都不行，除外的也必须是通常怪兽；特殊召唤出来的二重枪兵可以再度召唤。
树海的射手：自己墓地有 2 只以上通常怪兽；解放自己，从卡组把 1 只二重怪兽加入手卡。结果是（怪兽，手卡，墓地，除外的卡） -/
theorem puzzle519_rules :
    let s := fun c g => State.setup { hand := [c], grave := g, deck := [geminiElf, geminiLancer] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.grave.map (·.name), t.me.banished.map (·.name));
    let up := fun cs => [Action.proc 0 false cs, .pass, .pass];
    let g := [geminiElf, geminiLancer, alexandriteDragon];
    [see (s knightOfTheRedLotus g) (up [0, 2]),
      see (s knightOfTheRedLotus g)
        (up [0, 2] ++ [.ignite 0 [] (some (.grave .mine 0)), .pass, .pass, .again 1, .pass, .pass]),
      see (s knightOfTheRedLotus [geminiElf, alexandriteDragon]) (up [0, 1]),
      see (s knightOfTheRedLotus (g ++ [axeRaider])) (up [0, 1]),
      see (s knightOfTheRedLotus (g ++ [jainLightswornPaladin])) (up [0, 3]),
      see (s woodlandArcher [geminiElf, geminiLancer]) (up []),
      see (s woodlandArcher [geminiElf, jainLightswornPaladin]) (up []),
      see (s woodlandArcher g) (up [] ++ [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 1 false))])] =
    [some (["红莲魔斗士"], [], ["二重枪兵"], ["双生精灵", "紫翠玉龙"]),
      some (["红莲魔斗士", "二重枪兵"], [], [], ["双生精灵", "紫翠玉龙"]), none, none, none,
      some (["树海的射手"], [], ["双生精灵", "二重枪兵"], []), none,
      some ([], ["二重枪兵"], ["双生精灵", "二重枪兵", "紫翠玉龙", "树海的射手"], [])] := by decide +kernel

/-- 刚鬼 闪光斧踢蝎：自己场上没有怪兽，或者只有「刚鬼」怪兽的场合，可以不解放作召唤；有别的怪兽、有里侧表示的怪兽就不行 -/
theorem puzzle519_free_rules :
    let s := fun m => State.setup { hand := [goukiRiscorpio], monsters := m } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let g := goukiRiscorpio.toMonster;
    [see (s []) [.summon 0 [], .pass, .pass], see (s [g]) [.summon 0 [], .pass, .pass],
      see (s [geminiElf.toMonster]) [.summon 0 [], .pass, .pass],
      see (s [geminiElf.toMonster]) [.summon 0 [0], .pass, .pass],
      see (s [g, geminiElf.toMonster]) [.summon 0 [], .pass, .pass],
      see (s [goukiRiscorpio.toMonster .faceDown]) [.summon 0 [], .pass, .pass]] =
    [some ["刚鬼 闪光斧踢蝎"], some ["刚鬼 闪光斧踢蝎", "刚鬼 闪光斧踢蝎"], none, some ["刚鬼 闪光斧踢蝎"], none, none] := by
  decide +kernel

/-! ## 残局 520：暗黑创世神

自己场上有龙僵尸（暗属性的通常怪兽），手卡有马骨的对价（把自己场上 1 只效果怪兽以外的怪兽送去墓地，抽 2 张卡）和暗黑创世神（攻 2300；自己墓地的
暗属性怪兽有 5 只以上、自己场上没有怪兽的场合才能特殊召唤；1 回合 1 次从墓地除外 1 只暗属性怪兽，特殊召唤墓地 1 只暗属性怪兽），墓地有恶魔召唤、
生化植物、暗黑武装龙和另一张暗黑创世神，卡组最上面 2 张是双生精灵和神圣防护罩 -反射镜力-；对手基本分 6700。

马骨的对价同时做两件事：墓地的暗属性怪兽变成 5 只，自己场上也没有怪兽了。暗黑创世神特殊召唤恶魔召唤，再通常召唤抽到的双生精灵：
2300 + 2500 + 1900 = 6700。 -/

def puzzle520 (lp : Nat) : State :=
  State.setup { monsters := [dragonZombie.toMonster], hand := [whiteElephantsGift, theDarkCreator],
                deck := [geminiElf, mirrorForce], grave := [summonedSkull, bioPlant, darkArmedDragon, theDarkCreator] }
    { lp }

theorem puzzle520_line :
    (puzzle520 6700).isLethal [.activate 0 none [0], .pass, .pass, .proc 0 false [], .pass, .pass, .summon 0 [],
      .pass, .pass, .ignite 0 [1] (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle520_wins : (puzzle520 6700).Wins := by win_search

theorem puzzle520_lp6701 : ¬ (puzzle520 6701).Wins := by no_win_search

/-- 暗黑创世神：自己墓地的暗属性怪兽有 5 只以上、自己场上没有怪兽；效果 1 回合 1 次。5 只的话，除外 1 只、特殊召唤 1 只之后正好剩 3 只，
又可以特殊召唤暗黑武装龙。结果是（怪兽，墓地，除外的卡） -/
theorem puzzle520_rules :
    let s := fun m g => State.setup { hand := [theDarkCreator, darkArmedDragon], monsters := m, grave := g } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.grave.map (·.name), t.me.banished.map (·.name));
    let up := [Action.proc 0 false [], .pass, .pass];
    let go := up ++ [.ignite 0 [1] (some (.grave .mine 0)), .pass, .pass];
    let d := [summonedSkull, ancientBrain, archfiendMirror, bioPlant];
    [see (s [] d) up, see (s [] (d ++ [boneMouse])) up, see (s [] (d ++ [boneMouse, booKoo])) up,
      see (s [geminiElf.toMonster] (d ++ [boneMouse])) up, see (s [] (d ++ [boneMouse])) go,
      see (s [] (d ++ [boneMouse])) (go ++ [.ignite 0 [0] (some (.grave .mine 0))]),
      see (s [] (d ++ [boneMouse])) (go ++ up)] =
    [none, some (["暗黑创世神"], ["恶魔召唤", "魔天老", "恶魔之镜", "生化植物", "骨鼠"], []),
      some (["暗黑创世神"], ["恶魔召唤", "魔天老", "恶魔之镜", "生化植物", "骨鼠", "书之精灵"], []), none,
      some (["暗黑创世神", "恶魔召唤"], ["恶魔之镜", "生化植物", "骨鼠"], ["魔天老"]), none,
      some (["暗黑创世神", "恶魔召唤", "暗黑武装龙"], ["恶魔之镜", "生化植物", "骨鼠"], ["魔天老"])] := by decide +kernel

/-! ## 残局 521：骚骚虫

自己场上有双生精灵（4 星，攻 1900）和机械士兵（5 星，攻 1500），手卡有骚骚虫（从手卡送去墓地，场上 1 只表侧表示怪兽的等级上升 1 星），
额外卡组有终焉守护者 阿德琉斯（5 星怪兽 2 只，攻 2600；取除 1 个素材，破坏对方场上 1 张表侧表示的卡）；对手场上有恶魔召唤
（攻 2500），基本分 2600。

双生精灵上升到 5 星，和机械士兵叠放。阿德琉斯破坏恶魔召唤，直接攻击。 -/

def puzzle521 (lp : Nat) : State :=
  State.setup { monsters := [geminiElf.toMonster, cyberSoldier.toMonster], hand := [noisyGnat],
                extra := [adreusKeeperOfArmageddon] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle521_line :
    (puzzle521 2600).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .extraSummon 0 [0, 1] false,
      .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle521_wins : (puzzle521 2600).Wins := by win_search

theorem puzzle521_lp2601 : ¬ (puzzle521 2601).Wins := by no_win_search

/-- 骚骚虫、寂寂虫（从手卡送去墓地，让场上 1 只表侧表示怪兽的等级上升、下降 1 星）：自己的、对方的怪兽都可以；1 星的怪兽不能再下降，
超量怪兽没有等级、里侧表示的怪兽都不能选。结果是（自己、对手的怪兽的等级，自己墓地的张数） -/
theorem puzzle521_rules :
    let s := fun h => State.setup { monsters := [clownZombie.toMonster, gemKnightPearl.toMonster], hand := [h] }
      { monsters := [flamvellGuard.toMonster, geminiElf.toMonster .faceDown] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.level), t.opp.monsters.map (·.level), [t.me.grave.length]];
    let go := fun r => [Action.activate 0 (some r), .pass, .pass];
    [see (s noisyGnat) (go (.monster .mine 0)), see (s noisyGnat) (go (.monster .opp 0)),
      see (s silentStrider) (go (.monster .mine 0)), see (s silentStrider) (go (.monster .opp 0)),
      see (s noisyGnat) (go (.monster .mine 1)), see (s noisyGnat) (go (.monster .opp 1))] =
    [some [[3, 0], [1, 4], [1]], some [[2, 0], [2, 4], [1]], some [[1, 0], [1, 4], [1]], none, none, none] := by
  decide +kernel

/-- 暗黑蜘蛛让自己 1 只昆虫族怪兽上升 2 星，可以选自己；三角蜻蜓龙让自己另外 1 只怪兽上升 1 星，不能选自己，1 回合 1 次。
结果是自己的怪兽的等级 -/
theorem puzzle521_ignite_rules :
    let s := fun c => State.setup { monsters := [Card.toMonster c, bigInsect.toMonster] }
      { monsters := [basicInsect.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.level);
    let go := fun r => [Action.ignite 0 [] (some r), .pass, .pass];
    [see (s darkSpider) (go (.monster .mine 0)), see (s darkSpider) (go (.monster .mine 1)),
      see (s darkSpider) (go (.monster .opp 0)), see (s deltaFlyer) (go (.monster .mine 1)),
      see (s deltaFlyer) (go (.monster .mine 0)),
      see (s deltaFlyer) (go (.monster .mine 1) ++ go (.monster .mine 1))] =
    [some [3, 4], some [1, 6], none, some [3, 5], none, none] := by decide +kernel

/-! ## 残局 522：复制植物

自己场上有复制植物（1 星调整，攻 0；自己的等级变成场上另 1 只植物族怪兽现在的等级）、豌豆战士（4 星，植物族）和笑花（2 星，植物族，
攻 900），额外卡组有废铁死亡恶魔（7 星，攻 2700）；对手场上有枪管百合（3 星，植物族，攻 1100），基本分 2500。

自己场上没有 3 星的植物族怪兽，要以对手的枪管百合为对象：3 + 4 = 7。废铁死亡恶魔攻击枪管百合（1600），笑花直接攻击，
1600 + 900 = 2500。 -/

def puzzle522 (lp : Nat) : State :=
  State.setup { monsters := [copyPlant.toMonster, beanSoldier.toMonster, laughingFlower.toMonster],
                extra := [scrapArchfiend] }
    { lp, monsters := [barrelLily.toMonster] }

theorem puzzle522_line :
    (puzzle522 2500).isLethal [.ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .extraSummon 0 [0, 1] false,
      .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle522_wins : (puzzle522 2500).Wins := by win_search

theorem puzzle522_lp2501 : ¬ (puzzle522 2501).Wins := by no_win_search

/-- 复制植物（等级变成另外 1 只植物族怪兽的等级）：对方的植物族怪兽也可以，不能选自己、别的种族。变成 4 星以后再用骚骚虫是 5 星，
先用骚骚虫的话那 1 星不再算；之后禁忌的圣杯把复制植物的效果无效，自己变成的 4 星消失，骚骚虫的 1 星留下（2 星） -/
theorem puzzle522_rules :
    let s := State.setup { monsters := [copyPlant.toMonster, beanSoldier.toMonster, darkPlant.toMonster],
                           hand := [noisyGnat, forbiddenChalice] }
      { monsters := [barrelLily.toMonster, geminiElf.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.level);
    let go := fun r => [Action.ignite 0 [] (some r), .pass, .pass];
    let up := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass];
    [see s (go (.monster .opp 0)), see s (go (.monster .mine 1)), see s (go (.monster .mine 2)),
      see s (go (.monster .mine 0)), see s (go (.monster .opp 1)), see s (go (.monster .mine 1) ++ up),
      see s (up ++ go (.monster .mine 1)), see s (go (.monster .mine 1) ++ up ++ up)] =
    [some [3, 4, 1], some [4, 4, 1], some [1, 4, 1], none, none, some [5, 4, 1], some [4, 4, 1],
      some [2, 4, 1]] := by decide +kernel

/-- 幻木龙（等级变成自己 1 只水属性龙族怪兽现在的等级）、机关傀儡-齿轮变速者（变成自己另外 1 只「机关傀儡」怪兽的等级）：
等级已经一样的不能选，用骚骚虫让对方的等级变了就能选了 -/
theorem puzzle522_copy_rules :
    let s := fun c x y h => State.setup
      { monsters := [Card.toMonster c, Card.toMonster x, Card.toMonster y], hand := [h] } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.level);
    let go := fun r => [Action.ignite 0 [] (some r), .pass, .pass];
    let up := [Action.activate 0 (some (.monster .mine 2)), .pass, .pass];
    let d := s mythicTreeDragon mythicWaterDragon poweredTuner noisyGnat;
    let g := s gimmickPuppetGearChanger gimmickPuppetScissorArms gimmickPuppetGearChanger noisyGnat;
    [see d (go (.monster .mine 1)), see d (go (.monster .mine 2)), see d (up ++ go (.monster .mine 2)),
      see g (go (.monster .mine 1)), see g (go (.monster .mine 2)), see g (up ++ go (.monster .mine 2)),
      see g (go (.monster .mine 0))] =
    [some [8, 8, 4], none, some [5, 8, 5], some [4, 4, 1], none, some [2, 4, 2], none] := by decide +kernel

/-! ## 残局 523：发条士兵和发条战士

自己场上有发条士兵（4 星；自己的等级上升 1 星、攻击力上升 400）和发条战士（4 星；自己场上 1 只「发条」怪兽的等级上升 1 星、攻击力上升
600），额外卡组有终焉守护者 阿德琉斯（5 星怪兽 2 只，攻 2600）；对手场上有青眼白龙（攻 3000），基本分 2600。

发条战士的效果要给自己，两只都是 5 星。给发条士兵的话它变成 6 星，叠放不了。阿德琉斯破坏青眼白龙，直接攻击。 -/

def puzzle523 (lp : Nat) : State :=
  State.setup { monsters := [windUpSoldier.toMonster, windUpWarrior.toMonster],
                extra := [adreusKeeperOfArmageddon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle523_line :
    (puzzle523 2600).isLethal [.ignite 0 [] none, .pass, .pass, .ignite 1 [] (some (.monster .mine 1)), .pass,
      .pass, .extraSummon 0 [0, 1] false, .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle523_wins : (puzzle523 2600).Wins := by win_search

theorem puzzle523_lp2601 : ¬ (puzzle523 2601).Wins := by no_win_search

/-- 发条士兵（自己上升 1 星、400 攻击力）、发条犬（自己 2 星、600）、发条战士（自己 1 只「发条」怪兽 1 星、600，可以选自己）：各用一次。
禁忌的圣杯（攻击力上升 400，效果无效）让发条士兵自己给的变化消失，发条战士给的留下。结果是自己的怪兽的（等级，攻击力） -/
theorem puzzle523_rules :
    let s := State.setup { monsters := [windUpSoldier.toMonster, windUpDog.toMonster, windUpWarrior.toMonster],
                           hand := [forbiddenChalice] } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map fun m => (m.level, t.atkOf .mine m);
    let me := fun i => [Action.ignite i [] none, .pass, .pass];
    let up := fun i => [Action.ignite 2 [] (some (.monster .mine i)), .pass, .pass];
    let no := fun i => [Action.activate 0 (some (.monster .mine i)), .pass, .pass];
    [see s (me 0 ++ me 1), see s (me 0 ++ me 0), see s (me 0 ++ up 0), see s (up 2), see s (up 2 ++ up 0),
      see s (me 0 ++ no 0), see s (up 0 ++ no 0)] =
    [some [(5, 2200), (5, 1800), (4, 1200)], none, some [(6, 2800), (3, 1200), (4, 1200)],
      some [(4, 1800), (3, 1200), (5, 1800)], none, some [(4, 2200), (3, 1200), (4, 1200)],
      some [(5, 2800), (3, 1200), (4, 1200)]] := by decide +kernel

/-! ## 残局 524：光子卫星

自己场上有 2 只光子卫星（1 星，攻 0；1 回合 1 次，自己和另 1 只「光子」怪兽的等级都变成两只现在的等级的合计），额外卡组有
宝石骑士·珍珠（4 星怪兽 2 只，攻 2600）；对手场上没有卡，基本分 2600。

两只各发动一次：1 + 1 = 2，2 + 2 = 4。合计用的是现在的等级，不是卡上写的。 -/

def puzzle524 (lp : Nat) : State :=
  State.setup { monsters := [photonSatellite.toMonster, photonSatellite.toMonster],
                extra := [gemKnightPearl] } { lp }

theorem puzzle524_line :
    (puzzle524 2600).isLethal [.ignite 0 [] (some (.monster .mine 1)), .pass, .pass,
      .ignite 1 [] (some (.monster .mine 0)), .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle524_wins : (puzzle524 2600).Wins := by win_search

theorem puzzle524_lp2601 : ¬ (puzzle524 2601).Wins := by no_win_search

/-- 光子卫星（自己和另外 1 只「光子」怪兽的等级都变成两只现在的等级合计）：第二只光子卫星按变过的等级算（1 + 5 = 6），不能选自己，
1 回合 1 次。连锁月之书把其中一只变成里侧守备表示的话，两只都不变。结果是自己的怪兽的（等级，是不是表侧表示） -/
theorem puzzle524_rules :
    let s := State.setup
      { monsters := [photonSatellite.toMonster, photonSatellite.toMonster, photonCrusher.toMonster] }
      { spellTraps := [bookOfMoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map fun m => (m.level, m.faceUp);
    let go := fun i j => [Action.ignite i [] (some (.monster .mine j)), .pass, .pass];
    let moon := fun k => [Action.ignite 0 [] (some (.monster .mine 2)), .activateSet 0 (some (.monster .mine k)),
      .pass, .pass];
    [see s (go 0 2), see s (go 0 2 ++ go 1 2), see s (go 0 2 ++ go 1 0), see s (go 0 0), see s (go 0 2 ++ go 0 1),
      see s (moon 0), see s (moon 2)] =
    [some [(5, true), (1, true), (5, true)], some [(5, true), (6, true), (6, true)],
      some [(6, true), (6, true), (5, true)], none, none, some [(1, false), (1, true), (4, true)],
      some [(1, true), (1, true), (4, false)]] := by decide +kernel

/-! ## 残局 525：寂寂虫

自己场上有巨斧袭击者（4 星）和机械士兵（5 星），手卡有与奈落的契约（暗属性仪式怪兽的仪式魔法，解放的怪兽等级合计正好和它相同）、杰拉
（8 星，攻 2800）和寂寂虫（从手卡送去墓地，场上 1 只怪兽的等级下降 1 星）；对手场上有恶魔召唤（攻 2500），基本分 300。

4 + 5 = 9 不行，要正好是 8：两只里随便哪一只下降 1 星，再用与奈落的契约解放它们。杰拉攻击恶魔召唤。 -/

def puzzle525 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster, cyberSoldier.toMonster],
                hand := [contractWithTheAbyss, zeraTheMant, silentStrider] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle525_line :
    (puzzle525 300).isLethal [.activate 2 (some (.monster .mine 0)), .pass, .pass, .activate 0 none, .pass,
      .pass, .choose (some (.ritual 0 [] [0, 1] false)), .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle525_wins : (puzzle525 300).Wins := by win_search

theorem puzzle525_lp301 : ¬ (puzzle525 301).Wins := by no_win_search

/-- 用与奈落的契约解放场上的巨斧袭击者和魔界之棘，仪式召唤 8 星的杰拉：4 + 3 不够，让哪一只上升 1 星都可以；一只上升、一只下降还是 7 星，不行 -/
theorem puzzle525_rules :
    let s := State.setup { monsters := [axeRaider.toMonster, darkworldThorns.toMonster],
                           hand := [contractWithTheAbyss, zeraTheMant, noisyGnat, silentStrider] } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let go := [Action.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [] [0, 1] false))];
    let up := fun i j => [Action.activate i (some (.monster .mine j)), .pass, .pass];
    [see s go, see s (up 2 0 ++ go), see s (up 2 1 ++ go), see s (up 2 0 ++ up 2 1 ++ go)] =
      [none, some ["杰拉"], some ["杰拉"], none] := by decide +kernel

/-- 下降潮流（自己 1 只怪兽变成宣言的 1～3 星，和现在一样的等级不能宣言，不能选对方的怪兽）、波动共鸣（场上 1 只怪兽变成 4 星，
已经是 4 星的不能选）。`.altAt k` 是宣言 k + 2 星。结果是自己、对手的怪兽的等级 -/
theorem puzzle525_spell_rules :
    let s := fun h => State.setup
      { monsters := [flamvellGuard.toMonster, jerryBeansMan.toMonster, geminiElf.toMonster], hand := [h] }
      { monsters := [blueEyesWhiteDragon.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters ++ t.opp.monsters).map (·.level);
    let go := fun r => [Action.activate 0 (some r), .pass, .pass];
    let m := fun i => Target.monster .mine i;
    let c := s fallingCurrent; let w := s harmonicWaves;
    [see c (go (m 0)), see c (go (.altAt 0 (m 0))), see c (go (.altAt 1 (m 1))), see c (go (.altAt 1 (m 2))),
      see c (go (m 2)), see c (go (.monster .opp 0)), see w (go (.monster .opp 0)), see w (go (m 2)),
      see w (go (m 0))] =
    [none, some [2, 3, 4, 8], none, some [1, 3, 3, 8], some [1, 3, 1, 8], none, some [1, 3, 4, 4], none,
      some [4, 3, 4, 8]] := by decide +kernel

end YuGiOh.Puzzles
