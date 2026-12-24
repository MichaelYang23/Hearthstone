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

end YuGiOh.Puzzles
