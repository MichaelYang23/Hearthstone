import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 526～550

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 526：时间推移

自己场上有命运女郎·沃特莉（4 星，攻击力是等级 × 300）和调整战士（3 星调整），手卡有时间推移（自己场上 1 只「命运女郎」怪兽的等级上升
3 星），额外卡组有命运女郎·埃芙莉（7 星，攻击力是等级 × 400）；对手场上有青眼白龙（攻 3000），基本分 1000。

先同调召唤：4 + 3 = 7，埃芙莉的攻击力是 2800。再发动时间推移，10 星，攻击力 4000，攻击青眼白龙。先给沃特莉用的话
7 + 3 = 10，埃芙莉出不来。 -/

def puzzle526 (lp : Nat) : State :=
  State.setup { monsters := [fortuneLadyWater.toMonster, tuneWarrior.toMonster], hand := [timePassage],
                extra := [fortuneLadyEvery] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle526_line :
    (puzzle526 1000).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass, .activate 0 (some (.monster .mine 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle526_wins : (puzzle526 1000).Wins := by win_search

theorem puzzle526_lp1001 : ¬ (puzzle526 1001).Wins := by no_win_search

/-- 时间推移（速攻魔法，自己 1 只「命运女郎」怪兽上升 3 星）：命运女郎·沃特莉的攻击力是等级 × 300，马上跟着变；攻击宣言以后也能发动。
别的怪兽不能选。结果是（自己的怪兽的等级和攻击力，对手的基本分） -/
theorem puzzle526_rules :
    let s := State.setup { monsters := [fortuneLadyWater.toMonster, geminiElf.toMonster],
                           hand := [timePassage, timePassage] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.level, t.atkOf .mine m), t.opp.lp);
    let go := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass];
    [see s go, see s (go ++ go), see s [.activate 0 (some (.monster .mine 1))],
      see s ([.toBattle, .pass, .pass, .attack 0 none] ++ go ++ [.pass, .pass])] =
    [some ([(7, 2100), (4, 1900)], 8000), some ([(10, 3000), (4, 1900)], 8000), none,
      some ([(7, 2100), (4, 1900)], 5900)] := by decide +kernel

/-- 强者的苦痛（对方场上的怪兽的攻击力下降自己的等级 × 100）按现在的等级算。结果是对手的怪兽的（等级，攻击力） -/
theorem puzzle526_flux_rules :
    let s := fun h => State.setup { hand := [h], spellTraps := [faceUp burdenOfTheMighty] }
      { monsters := [geminiElf.toMonster, blueEyesWhiteDragon.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t => t.opp.monsters.map fun m => (m.level, t.atkOf .opp m);
    let go := fun i => [Action.activate 0 (some (.monster .opp i)), .pass, .pass];
    [see (s noisyGnat) [], see (s noisyGnat) (go 0), see (s silentStrider) (go 1), see (s harmonicWaves) (go 1)] =
    [some [(4, 1500), (8, 2200)], some [(5, 1400), (8, 2200)], some [(4, 1500), (7, 2300)],
      some [(4, 1500), (4, 2600)]] := by decide +kernel

/-! ## 残局 527：下降潮流

自己场上有青眼白龙（8 星，攻 3000）和紫翠玉龙（4 星，攻 2000），手卡有下降潮流（宣言 1～3 的等级，自己场上 1 只怪兽变成那个等级）和
寂寂虫（等级下降 1 星）；对手场上有超重力网（4 星以上的怪兽不能攻击），基本分 5000。

寂寂虫只能让紫翠玉龙变成 3 星，下降潮流要给青眼白龙：3000 + 2000 = 5000。 -/

def puzzle527 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, alexandriteDragon.toMonster],
                hand := [fallingCurrent, silentStrider] }
    { lp, spellTraps := [faceUp gravityBind] }

theorem puzzle527_line :
    (puzzle527 5000).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle527_wins : (puzzle527 5000).Wins := by win_search

theorem puzzle527_lp5001 : ¬ (puzzle527 5001).Wins := by no_win_search

/-- 超重力网（4 星以上的怪兽不能攻击）看现在的等级：双生精灵变成 3 星以后可以攻击；软糖豆人被对手的觉星师 莱斯贝尔特（诱发即时效果）变成 4 星，
就不能攻击了，攻击宣言以后变的话攻击停止。结果是（自己的怪兽的等级，对手的怪兽的数量） -/
theorem puzzle527_rules :
    let s := State.setup { monsters := [geminiElf.toMonster, jerryBeansMan.toMonster], hand := [silentStrider] }
      { monsters := [risebellTheStarPsycher.toMonster .defense], spellTraps := [faceUp gravityBind] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters.map (·.level), t.opp.monsters.length);
    let down := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass];
    let b := [Action.toBattle, .pass, .pass];
    let up := fun i => [Action.quick 0 (some (.monster .mine i)), .pass, .pass];
    [see s (b ++ [.attack 0 (some 0)]), see s (down ++ b ++ [.attack 0 (some 0), .pass, .pass, .pass, .pass]),
      see s (b ++ [.attack 1 (some 0), .pass, .pass, .pass, .pass]),
      see s ([.toBattle, .pass] ++ up 1 ++ [.attack 1 (some 0)]),
      see s ([.toBattle, .pass] ++ up 0 ++ [.attack 1 (some 0), .pass, .pass, .pass, .pass]),
      see s (b ++ [.attack 1 (some 0), .pass] ++ up 1)] =
    [none, some ([3, 3], 0), some ([4, 3], 0), none, some ([5, 3], 0), some ([4, 4], 1)] := by decide +kernel

/-- 召唤成功时的诱发效果：星辉龙让另外 1 只怪兽上升 2 星，不能选自己；啸叫战士让自己 1 只怪兽变成 3 星，已经是 3 星的自己、对方的怪兽
不能选；纹章兽 伯纳斯猎鹰让自己场上 5 星以上的怪兽全部变成 4 星。结果是自己、对手的怪兽的等级 -/
theorem puzzle527_trigger_rules :
    let s := fun h => State.setup { monsters := [geminiElf.toMonster, blueEyesWhiteDragon.toMonster], hand := [h] }
      { monsters := [armoredZombie.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters ++ t.opp.monsters).map (·.level);
    let go := fun r => [Action.summon 0 [], .trigger 0 r, .pass, .pass];
    let m := fun i => some (Target.monster .mine i);
    [see (s brightStarDragon) (go (some (.monster .opp 0))), see (s brightStarDragon) (go (m 0)),
      see (s brightStarDragon) (go (m 2)), see (s feedbackWarrior) (go (m 0)), see (s feedbackWarrior) (go (m 2)),
      see (s feedbackWarrior) (go (some (.monster .opp 0))), see (s heraldicBeastBernersFalcon) (go none)] =
    [some [4, 8, 4, 5], some [6, 8, 4, 3], none, some [3, 8, 3, 3], none, none, some [4, 4, 4, 3]] := by
  decide +kernel

/-- 机甲忍者 火、风（召唤·反转召唤·特殊召唤成功时，自己 1 只「忍者」怪兽上升、下降 1 星）：可以选自己，不能选里侧表示的怪兽 -/
theorem puzzle527_ninja_rules :
    let s := fun c => State.setup { monsters := [Card.toMonster c .faceDown, whiteNinja.toMonster], hand := [c] } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.level);
    let go := fun i => [Action.trigger 0 (some (.monster .mine i)), .pass, .pass];
    [see (s flameArmorNinja) ([.summon 0 []] ++ go 1), see (s flameArmorNinja) ([.summon 0 []] ++ go 2),
      see (s flameArmorNinja) ([.changePosition 0] ++ go 0), see (s airArmorNinja) ([.summon 0 []] ++ go 1),
      see (s airArmorNinja) ([.changePosition 0] ++ go 1), see (s airArmorNinja) ([.summon 0 []] ++ go 0)] =
    [some [4, 5, 4], some [4, 4, 5], some [5, 4], some [4, 3, 4], some [4, 3], none] := by decide +kernel

/-! ## 残局 528：我我我妹妹

手卡有我我我妹妹（2 星；通常召唤成功时可以从卡组把 1 张「我我我」魔法·陷阱卡加入手卡；自己和另 1 只「我我我」怪兽的等级都变成两只的
合计）和我我我书记（2 星；自己场上有别的「我我我」怪兽的场合可以特殊召唤），卡组有我我我电击、我我我组队，额外卡组有宝石骑士·珍珠
（4 星怪兽 2 只，攻 2600）和猫鲨；对手场上有青眼白龙（攻 3000），基本分 2600。

加入手卡的要是我我我电击：趁场上还有「我我我」怪兽的时候破坏青眼白龙。之后 2 + 2 = 4，叠放成珍珠直接攻击。 -/

def puzzle528 (lp : Nat) : State :=
  State.setup { hand := [gagagaSister, gagagaClerk], deck := [gagagabolt, gagagatag],
                extra := [gemKnightPearl, catShark] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle528_line :
    (puzzle528 2600).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .activate 1 (some (.monster .opp 0)), .pass, .pass, .proc 0 false [], .pass, .pass,
      .ignite 0 [] (some (.monster .mine 1)), .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle528_wins : (puzzle528 2600).Wins := by win_search

theorem puzzle528_lp2601 : ¬ (puzzle528 2601).Wins := by no_win_search

/-- 我我我妹妹（自己和另外 1 只「我我我」怪兽都变成等级合计）：不能选自己；这个卡名的效果 1 回合只能用 1 次，另一只我我我妹妹也不能再用 -/
theorem puzzle528_rules :
    let s := State.setup { monsters := [gagagaSister.toMonster, gagagaSister.toMonster, gagagaClerk.toMonster] } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.level);
    let go := fun i j => [Action.ignite i [] (some (.monster .mine j)), .pass, .pass];
    [see s (go 0 1), see s (go 0 2), see s (go 0 0), see s (go 0 1 ++ go 1 2)] =
      [some [4, 4, 2], some [4, 2, 4], none, none] := by decide +kernel

/-- 行列怪兽 枪之香车（自己和另外 1 只 3 星的兽战士族怪兽都变成等级合计）：对象的等级已经不是 3 星的话不能选；两只枪之香车合计以后，
第二只再和孤寂合计，6 + 3 = 9 -/
theorem puzzle528_lance_rules :
    let s := State.setup { monsters := [shogiLance.toMonster, shogiLance.toMonster, solitude.toMonster] } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.level);
    let go := fun i j => [Action.ignite i [] (some (.monster .mine j)), .pass, .pass];
    [see s (go 0 2), see s (go 0 2 ++ go 1 2), see s (go 0 1 ++ go 1 2), see s (go 0 0)] =
      [some [6, 3, 6], none, some [6, 9, 9], none] := by decide +kernel

/-! ## 残局 529：银河召唤师

自己场上有黑魔术师（攻 2500），手卡有银河召唤师（4 星；召唤成功时可以把自己墓地 1 只「光子」或「银河」怪兽守备表示特殊召唤；让自己
场上另 1 只光属性怪兽变成 4 星），墓地有银河海蛇（2 星调整）和光子帝王（战士族），额外卡组有巨人斗士（8 星，攻 2800；双方墓地每有
1 只战士族怪兽上升 100）、大地之骑士 盖亚骑士（6 星，攻 2600）和宝石骑士·珍珠（攻 2600）；对手场上有恶魔召唤（攻 2500），
基本分 2900。

特殊召唤银河海蛇，变成 4 星，4 + 4 = 8。黑魔术师和恶魔召唤一起被战斗破坏，巨人斗士直接攻击。光子帝王要留在墓地，攻击力才有
2900。 -/

def puzzle529 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [galaxySummoner], grave := [galaxySerpent, photonCaesar],
                extra := [colossalFighter, gaiaKnightTheForceOfEarth, gemKnightPearl] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle529_line :
    (puzzle529 2900).isLethal [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .ignite 1 [] (some (.monster .mine 2)), .pass, .pass, .extraSummon 0 [1, 2] false, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle529_wins : (puzzle529 2900).Wins := by win_search

theorem puzzle529_lp2901 : ¬ (puzzle529 2901).Wins := by no_win_search

/-- 银河召唤师：召唤成功时把墓地 1 只「光子」「银河」怪兽守备表示特殊召唤（不能选银河召唤师，也不能选别的怪兽）；自己另外 1 只光属性怪兽
变成 4 星（已经是 4 星的不能选，不能选自己）。结果是自己的怪兽的（卡名，等级，表示形式） -/
theorem puzzle529_rules :
    let s := State.setup
      { hand := [galaxySummoner], monsters := [galaxySerpent.toMonster, alexandriteDragon.toMonster],
        grave := [photonCaesar, galaxySummoner, summonedSkull] } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map fun m => (m.name, m.level, m.pos);
    let up := fun i => [Action.summon 0 [], .trigger 0 (some (.grave .mine i))];
    let no := [Action.summon 0 [], .pass, .pass, .pass];
    let go := fun j => [Action.ignite 2 [] (some (.monster .mine j)), .pass, .pass];
    [see s (up 0 ++ [.pass, .pass] ++ go 3), see s (up 1), see s (up 2), see s (no ++ go 0), see s (no ++ go 1),
      see s (no ++ go 2)] =
    [some [("银河海蛇", 2, .attack), ("紫翠玉龙", 4, .attack), ("银河召唤师", 4, .attack), ("光子帝王", 4, .defense)],
      none, none, some [("银河海蛇", 4, .attack), ("紫翠玉龙", 4, .attack), ("银河召唤师", 4, .attack)], none,
      none] := by decide +kernel

/-- 闪闪妖@火灵天星让自己 1 只「@火灵天星」怪兽变成 4 星：自己已经是 4 星的时候不能选，用骚骚虫变成 5 星以后可以选；左起子特殊召唤成功时
可以变成 3 星，不发动也行。结果是自己的怪兽的等级 -/
theorem puzzle529_more_rules :
    let s := fun m h g => State.setup { monsters := [Card.toMonster m], hand := [h], grave := [g] } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.level);
    let up := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass];
    let four := [Action.ignite 0 [] (some (.monster .mine 0)), .pass, .pass];
    let r := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    let p := s pikariIgnister noisyGnat geminiElf; let l := s geminiElf monsterReborn leftyDriver;
    [see p four, see p up, see p (up ++ four), see l (r ++ [.trigger 0 none, .pass, .pass]), see l (r ++ [.pass])] =
      [none, some [5], some [4], some [4, 3], some [4, 2]] := by decide +kernel

/-! ## 残局 530：星辉龙、海星和计算器人

自己场上有计算器人（2 星，攻击力是自己场上表侧表示怪兽的等级合计 × 300）和海星（3 星，攻 300；自己场上的「海星」的等级上升 1 星），手卡
有星辉龙（4 星，攻 1900；通常召唤成功时可以让场上另 1 只怪兽的等级上升 2 星）；对手场上有青眼白龙（攻 3000），基本分 2800。

星辉龙加 2 星，海星加 1 星，合计 2 + 3 + 4 + 2 + 1 = 12，计算器人的攻击力是 3600。600 + 300 + 1900 = 2800。 -/

def puzzle530 (lp : Nat) : State :=
  State.setup { monsters := [theCalculator.toMonster, starfish.toMonster], hand := [brightStarDragon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle530_line :
    (puzzle530 2800).isLethal [.summon 0 [], .trigger 0 (some (.monster .mine 0)), .pass, .pass,
      .ignite 1 [] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle530_wins : (puzzle530 2800).Wins := by win_search

theorem puzzle530_lp2801 : ¬ (puzzle530 2801).Wins := by no_win_search

/-- 计算器人的攻击力是自己场上的怪兽的等级合计 × 300，按现在的等级算；古之龙直接攻击给与战斗伤害时可以上升 1 星、500 攻击力。
结果是（自己的怪兽的等级和攻击力，对手的基本分） -/
theorem puzzle530_rules :
    let s := fun h => State.setup { monsters := [theCalculator.toMonster, ancientDragon.toMonster], hand := [h] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.level, t.atkOf .mine m), t.opp.lp);
    let hit := [Action.toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass];
    [see (s noisyGnat) [.activate 0 (some (.monster .mine 1)), .pass, .pass],
      see (s noisyGnat) (hit ++ [.trigger 0 none, .pass, .pass]), see (s noisyGnat) (hit ++ [.pass])] =
    [some ([(2, 2100), (5, 1400)], 8000), some ([(2, 2100), (5, 1900)], 6600),
      some ([(2, 1800), (4, 1400)], 6600)] := by decide +kernel

/-- 让自己场上的怪兽全部变化的效果：海星（全部「海星」1 星，1 回合 1 次）、原生蝴蝶（全部昆虫族 1 星）、先史遗产 黄金航天飞机（全部「先史遗产」
1 星）、光波翼机（解放自己，全部「光波」4 星，解放之后没有「光波」怪兽的话不能发动）。对方场上的不变。结果是自己、对手的怪兽的等级 -/
theorem puzzle530_all_rules :
    let s := fun a b c => State.setup
      { monsters := [Card.toMonster a, Card.toMonster b, Card.toMonster c] } { monsters := [Card.toMonster a] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters ++ t.opp.monsters).map (·.level);
    let go := [Action.ignite 0 [] none, .pass, .pass];
    [see (s starfish starfish geminiElf) go, see (s starfish starfish geminiElf) (go ++ go),
      see (s primitiveButterfly basicInsect geminiElf) go,
      see (s chronomalyGoldenJet chronomalyMoai geminiElf) go,
      see (s cipherWing cipherWing geminiElf) [.ignite 0 [0] none, .pass, .pass],
      see (s cipherWing geminiElf geminiElf) [.ignite 0 [0] none]] =
    [some [4, 4, 4, 3], none, some [6, 3, 4, 5], some [5, 6, 4, 4], some [8, 4, 4], none] := by decide +kernel

/-- 召唤成功时让自己场上的怪兽全部变化的效果：穿孔重机 凿岩台车（机械族上升 1 星）、鱼叉鲨（3 星的鱼族变成 4 星）、双头鲨（4 星的鱼族变成 3 星）、
蛇头地狱犬（岩石族变成 3 星）。没有会变的怪兽的话不能发动。结果是自己、对手的怪兽的等级 -/
theorem puzzle530_summon_rules :
    let s := fun h a b => State.setup { monsters := [Card.toMonster a, Card.toMonster b], hand := [h] }
      { monsters := [Card.toMonster a] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters ++ t.opp.monsters).map (·.level);
    let go := [Action.summon 0 [], .trigger 0 none, .pass, .pass];
    [see (s jumboDrill genexController geminiElf) go, see (s spearShark enchantingMermaid c7ColoredFish) go,
      see (s spearShark c7ColoredFish geminiElf) go, see (s doubleShark c7ColoredFish enchantingMermaid) go,
      see (s gorgonicCerberus chronomalyMoai geminiElf) go, see (s gorgonicCerberus geminiElf geminiElf) go] =
    [some [4, 4, 5, 3], some [4, 4, 4, 3], none, some [3, 3, 3, 4], some [3, 4, 3, 5], none] := by decide +kernel

/-- 黑羽-沙尘之哈麦丹（自己场上有别的「黑羽」怪兽就能特殊召唤；自己上升另外 1 只「黑羽」怪兽的等级）：2 + 4 = 6；不能选自己和别的怪兽 -/
theorem puzzle530_series_rules :
    let s := State.setup { monsters := [blackwingShuraTheBlueFlame.toMonster, geminiElf.toMonster],
                           hand := [blackwingHarmattanTheDust] } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.level);
    let up := fun i => [Action.proc 0 false [], .trigger 0 (some (.monster .mine i)), .pass, .pass];
    [see s (up 0), see s (up 2), see s (up 1)] = [some [4, 4, 6], none, none] := by decide +kernel

/-- 先史遗产 太阳独石碑（自己 1 只「先史遗产」怪兽变成 6 星，已经是 6 星的不能选）：发动的回合只能特殊召唤「先史遗产」怪兽，死者苏生不能选恶魔召唤 -/
theorem puzzle530_oath_rules :
    let s := State.setup { monsters := [chronomalySolMonolith.toMonster, chronomalyCabreraTrebuchet.toMonster],
                           hand := [monsterReborn], grave := [summonedSkull, chronomalyMoai] } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.level);
    let go := fun i => [Action.ignite 0 [] (some (.monster .mine i)), .pass, .pass];
    let up := fun i => [Action.activate 0 (some (.grave .mine i)), .pass, .pass];
    [see s (go 1), see s (go 0), see s (up 0), see s (go 1 ++ up 0), see s (go 1 ++ up 1)] =
      [some [6, 6], none, some [6, 4, 6], none, some [6, 6, 5]] := by decide +kernel

/-! ## 残局 531：银河战士

手卡有银河战士（5 星，攻 2000；把手卡 1 只别的光属性怪兽送去墓地，从手卡守备表示特殊召唤，特殊召唤成功时把卡组 1 只「银河」怪兽
加入手卡）、双生精灵（攻 1900）、紫翠玉龙和银河海蛇（都是光属性），卡组有第二只银河战士，额外卡组有终焉守护者 阿德琉斯（5 星怪兽 2 只，
攻 2600；取除 1 个素材，破坏对方场上 1 张表侧表示的卡）；对手场上有恶魔召唤（攻 2500），基本分 4500。

两只光属性怪兽正好是两只银河战士的代价，双生精灵留着通常召唤。阿德琉斯破坏恶魔召唤，2600 + 1900 = 4500。 -/

def puzzle531 (lp : Nat) : State :=
  State.setup { hand := [galaxySoldier, geminiElf, alexandriteDragon, galaxySerpent], deck := [galaxySoldier],
                extra := [adreusKeeperOfArmageddon] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle531_line :
    (puzzle531 4500).isLethal [.summon 1 [], .pass, .pass, .rise false 0 none [0], .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .rise false 1 none [0], .pass, .pass,
      .pass, .pass, .pass, .extraSummon 0 [1, 2] false, .pass, .pass, .ignite 1 [0] (some (.monster .opp 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle531_wins : (puzzle531 4500).Wins := by win_search

theorem puzzle531_lp4501 : ¬ (puzzle531 4501).Wins := by no_win_search

/-- 银河战士（把手卡 1 只别的光属性怪兽送去墓地，从手卡守备表示特殊召唤）：没有「1 回合 1 次」，加入手卡的第二只也能马上发动；「加入手卡」的效果
1 回合只能用 1 次。地属性的双生精灵不能当代价，加入手卡只能选「银河」怪兽。结果是自己的（怪兽和表示形式，手卡，墓地） -/
theorem puzzle531_rules :
    let s := State.setup { hand := [galaxySoldier, alexandriteDragon, geminiElf, galaxySerpent],
                           deck := [blueEyesWhiteDragon, galaxySoldier, galaxySerpent] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos), t.me.hand.map (·.name), t.me.grave.map (·.name));
    let up := fun i => [Action.rise false 0 none [i], .pass, .pass];
    let add := fun j => [Action.trigger 0 none, .pass, .pass, .choose (some (.deck j false))];
    let last := fun i => [Action.rise false 2 none [i], .pass, .pass];
    [see s (up 0 ++ add 1), see s (up 0 ++ add 1 ++ last 1), see s (up 0 ++ add 1 ++ last 0), see s (up 1),
      see s [.rise false 0 none []], see s (up 0 ++ add 0)] =
    [some ([("银河战士", .defense)], ["双生精灵", "银河海蛇", "银河战士"], ["紫翠玉龙"]),
      some ([("银河战士", .defense), ("银河战士", .defense)], ["双生精灵"], ["紫翠玉龙", "银河海蛇"]), none, none, none,
      none] := by decide +kernel

/-- 把手卡的怪兽送去墓地的代价：大一战士要 1 星怪兽，比特骑兵要 2 星以下的怪兽，食恶餐叉鬼要恶魔族怪兽，都不能送去自己；
代价不够就不能发动（最后一个用例：手卡只剩 1 只食恶餐叉鬼）。结果是自己的怪兽、手卡、墓地 -/
theorem puzzle531_cost_rules :
    let s := fun (c x y : Card) => State.setup { hand := [c, x, y], grave := [axeRaider] }
      { monsters := [geminiElf.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.grave.map (·.name)];
    let up := fun i => [Action.rise false 0 none [i], .pass, .pass];
    [see (s bigOneWarrior geminiElf glowUpBulb) (up 1), see (s bigOneWarrior geminiElf glowUpBulb) (up 0),
      see (s bitrooper geminiElf galaxySerpent) (up 1), see (s bitrooper geminiElf galaxySerpent) (up 0),
      see (s malicevorousFork edgeImpSabres galaxySerpent) (up 0),
      see (s malicevorousFork edgeImpSabres galaxySerpent) (up 1),
      see (s malicevorousFork malicevorousFork summonedSkull) (up 1 ++ up 0)] =
    [some [["大一战士"], ["双生精灵"], ["巨斧袭击者", "成长的鳞茎"]], none,
      some [["比特骑兵"], ["双生精灵"], ["巨斧袭击者", "银河海蛇"]], none,
      some [["食恶餐叉鬼"], ["银河海蛇"], ["巨斧袭击者", "锋利小鬼·剪刀"]], none, none] := by decide +kernel

/-- 大一战士没有写「1 回合 1 次」，两张都能特殊召唤；比特骑兵这个卡名的效果 1 回合只能用 1 次，去掉这个记录的话第二张才能发动 -/
theorem puzzle531_once_rules :
    let s := fun (c x : Card) => State.setup { hand := [c, c, x, x] } {};
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters.map (·.name), t.me.hand.length);
    let up := [Action.rise false 0 none [1], .pass, .pass];
    let up' := [Action.rise false 1 none [0], .pass, .pass];
    let free := fun (t : State) => { t with used := [] };
    [see (s bigOneWarrior flamvellGuard) (up ++ up'), see (s bitrooper flamvellGuard) (up ++ up'),
      (((s bitrooper flamvellGuard).run up).map free).bind fun t => see t up'] =
    [some (["大一战士", "大一战士"], 0), none, some (["比特骑兵", "比特骑兵"], 0)] := by decide +kernel

/-! ## 残局 532：科技属 齿轮僵尸

自己场上有科技属 喷气猎鹰（3 星调整，攻 1400；作为同调素材送去墓地的话给与对方 500 伤害）和巨斧袭击者（4 星，攻 1700），手卡有
科技属 齿轮僵尸（攻 600；以自己 1 只「科技属」怪兽为对象，从手卡特殊召唤自己，那只怪兽的攻击力下降 1000），额外卡组有废铁死亡恶魔
（7 星，攻 2700），这回合已经通常召唤过；对手场上有双生精灵（攻 1900），基本分 1900。

喷气猎鹰的攻击力下降没有关系，之后它作为同调素材离场：500 + 800 + 600 = 1900。 -/

def puzzle532 (lp : Nat) : State :=
  State.setup { monsters := [tGJetFalcon.toMonster, axeRaider.toMonster], hand := [tGGearZombie],
                extra := [scrapArchfiend], normalSummoned := true }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle532_line :
    (puzzle532 1900).isLethal [.rise false 0 (some (.monster .mine 0)) [], .pass, .pass,
      .extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0),
      .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle532_wins : (puzzle532 1900).Wins := by win_search

theorem puzzle532_lp1901 : ¬ (puzzle532 1901).Wins := by no_win_search

/-- 科技属 齿轮僵尸（以自己 1 只「科技属」怪兽为对象，特殊召唤自己，那只怪兽的攻击力下降 1000）：不能选别的怪兽、对方的怪兽。连锁月之书把对象
变成里侧表示的话，齿轮僵尸照样特殊召唤，攻击力不变。1 回合 1 次，对方用过不影响自己。结果是自己的（怪兽、表示形式、攻击力，手卡的张数） -/
theorem puzzle532_rules :
    let s := State.setup { monsters := [tGJetFalcon.toMonster, axeRaider.toMonster],
                           hand := [tGGearZombie, tGGearZombie] }
      { monsters := [geminiElf.toMonster], spellTraps := [bookOfMoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos, t.atkOf .mine m), t.me.hand.length);
    let up := fun i => Action.rise false 0 (some (.monster .mine i)) [];
    [see s [up 0, .pass, .pass], see s [up 1], see s [.rise false 0 (some (.monster .opp 0)) []],
      see s [.rise false 0 none []],
      see s [up 0, .activateSet 0 (some (.monster .mine 0)), .pass, .pass], see s [up 0, .pass, .pass, up 0],
      see { s with used := [(.opp, "科技属 齿轮僵尸", .rise)] } [up 0, .pass, .pass]] =
    [some ([("科技属 喷气猎鹰", .attack, 400), ("巨斧袭击者", .attack, 1700), ("科技属 齿轮僵尸", .attack, 600)], 1),
      none, none, none,
      some ([("科技属 喷气猎鹰", .faceDown, 1400), ("巨斧袭击者", .attack, 1700), ("科技属 齿轮僵尸", .attack, 600)], 1), none,
      some ([("科技属 喷气猎鹰", .attack, 400), ("巨斧袭击者", .attack, 1700), ("科技属 齿轮僵尸", .attack, 600)], 1)] := by
  decide +kernel

/-! ## 残局 533：斩机 加武和斩机 减武

自己场上有巨斧袭击者（攻 1700），手卡有斩机 加武、斩机 减武（以场上 1 只怪兽为对象，从手卡特殊召唤自己，这回合不能攻击，对象的攻击力
上升、下降 1000；这回合从额外卡组只能特殊召唤电子界族怪兽），额外卡组有LAN喙嘴龙（电子界族怪兽 2 只，攻 1200）；对手场上有恶魔召唤
（攻 2500），基本分 2400。

巨斧袭击者变成 2700，恶魔召唤变成 1500；不能攻击的两只斩机连接召唤LAN喙嘴龙，它可以攻击。1200 + 1200 = 2400。 -/

def puzzle533 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [mathmechAddition, mathmechSubtraction],
                extra := [lANphorhynchus] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle533_line :
    (puzzle533 2400).isLethal [.rise false 0 (some (.monster .mine 0)) [], .pass, .pass,
      .rise false 0 (some (.monster .opp 0)) [], .pass, .pass, .extraSummon 0 [1, 2] false (.emz false), .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle533_wins : (puzzle533 2400).Wins := by win_search

theorem puzzle533_lp2401 : ¬ (puzzle533 2401).Wins := by no_win_search

/-- 斩机 加武、减武（以场上 1 只表侧表示怪兽为对象，特殊召唤自己，对象的攻击力上升、下降 1000）：里侧表示的怪兽不能选；特殊召唤出来的这回合
不能攻击；之后从额外卡组只能特殊召唤电子界族怪兽，LAN喙嘴龙可以，大地之骑士 盖亚骑士不行。结果是双方的怪兽的攻击力 -/
theorem puzzle533_rules :
    let s := State.setup { monsters := [axeRaider.toMonster, galaxySerpent.toMonster], hand := [mathmechAddition,
                           mathmechSubtraction, tuneWarrior], extra := [lANphorhynchus, gaiaKnightTheForceOfEarth,
                           magicalAndroid] }
      { monsters := [summonedSkull.toMonster, geminiElf.toMonster .faceDown] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (t.atkOf .mine), t.opp.monsters.map (t.atkOf .opp)];
    let add := fun r => [Action.rise false 0 (some r) [], .pass, .pass];
    let sub := fun r => [Action.rise false 1 (some r) [], .pass, .pass];
    let link := [Action.extraSummon 0 [1, 2] false (.emz false), .pass, .pass];
    let sync := [Action.extraSummon 1 [0, 1] false (.emz false), .pass, .pass];
    [see s (add (.monster .mine 0)), see s (sub (.monster .opp 0)), see s (add (.monster .opp 1)),
      see s (add (.monster .mine 0) ++ [.toBattle, .pass, .pass, .attack 2 (some 0)]),
      see s (add (.monster .mine 0) ++ [.toBattle, .pass, .pass, .attack 0 (some 0)]),
      see s (add (.monster .mine 0) ++ link), see s (add (.monster .mine 0) ++ sync), see s sync] =
    [some [[2700, 1000, 1000], [2500, 1900]], some [[1700, 1000, 1000], [1500, 1900]], none, none,
      some [[2700, 1000, 1000], [2500, 1900]], some [[2700, 1200], [2500, 1900]], none,
      some [[2600], [2500, 1900]]] := by decide +kernel

/-! ## 残局 534：缓存猫娃L2

自己场上有机械士兵（5 星，攻 1500），手卡有缓存猫娃L2（攻 800；自己 1 只 3 星以上的怪兽下降正好 2 星，从手卡特殊召唤自己）和银河海蛇
（2 星调整），额外卡组有废铁死亡恶魔（7 星，攻 2700）和魔力人造人（5 星，攻 2400）；对手场上没有卡，基本分 3500。

先用 5 + 2 = 7 同调召唤废铁死亡恶魔，再以它为对象特殊召唤缓存猫娃L2。先让机械士兵下降的话只能出魔力人造人，2400 + 800 = 3200。 -/

def puzzle534 (lp : Nat) : State :=
  State.setup { monsters := [cyberSoldier.toMonster], hand := [catcheEveL2, galaxySerpent],
                extra := [scrapArchfiend, magicalAndroid] } { lp }

theorem puzzle534_line :
    (puzzle534 3500).isLethal [.summon 1 [], .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass,
      .rise false 0 (some (.monster .mine 0)) [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle534_wins : (puzzle534 3500).Wins := by win_search

theorem puzzle534_lp3501 : ¬ (puzzle534 3501).Wins := by no_win_search

/-- 缓存猫娃L2（自己 1 只 3 星以上的怪兽下降正好 2 星，特殊召唤自己）：不能选 2 星的、里侧表示的、对方的怪兽。连锁月之书把对象变成里侧表示的话
等级没有下降，也就不特殊召唤，这张卡留在手卡。最后一个用例的对象是 4 星的双生精灵。结果是（自己的怪兽的等级和是不是表侧表示，手卡的张数） -/
theorem puzzle534_rules :
    let s := State.setup { monsters := [jerryBeansMan.toMonster, galaxySerpent.toMonster,
                                        axeRaider.toMonster .faceDown],
                           hand := [catcheEveL2, catcheEveL2] }
      { monsters := [geminiElf.toMonster], spellTraps := [bookOfMoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.level, m.faceUp), t.me.hand.length);
    let up := fun r => Action.rise false 0 (some r) [];
    let moon := Action.activateSet 0 (some (.monster .mine 0));
    let free := fun (t : State) => { t with used := [], me := { t.me with monsters := [geminiElf.toMonster] } };
    [see s [up (.monster .mine 0), .pass, .pass], see s [up (.monster .mine 1)], see s [up (.monster .mine 2)],
      see s [up (.monster .opp 0)], see s [up (.monster .mine 0), moon, .pass, .pass],
      ((s.run [up (.monster .mine 0), .pass, .pass]).map free).bind fun t =>
        see t [up (.monster .mine 0), .pass, .pass]] =
    [some ([(1, true), (2, true), (4, false), (2, true)], 1), none, none, none,
      some ([(3, false), (2, true), (4, false)], 2), some ([(2, true), (2, true)], 0)] := by decide +kernel

/-! ## 残局 535：亚马逊灵术师

自己场上有巨斧袭击者（攻 1700）和被对手的六芒星之咒缚限制着、不能攻击的亚马逊女王（6 星，攻 2400），手卡有亚马逊灵术师（自己场上 1 张
「亚马逊」卡回到手卡，从手卡特殊召唤自己；特殊召唤成功时把卡组的融合加入手卡），基本分 4100。

亚马逊女王回到手卡，再解放亚马逊灵术师上级召唤，就能攻击了。2400 + 1700 = 4100。 -/

def puzzle535 (lp : Nat) : State :=
  State.setup { monsters := [{ amazonessQueen.toMonster with id := 7 }, axeRaider.toMonster],
                hand := [amazonessSpiritualist], deck := [polymerization] }
    { lp, spellTraps := [spellbindingCircle.toFaceUp (some 7)] }

theorem puzzle535_line :
    (puzzle535 4100).isLethal [.rise false 0 (some (.monster .mine 0)) [], .pass, .pass, .pass, .pass, .pass,
      .summon 0 [1], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle535_wins : (puzzle535 4100).Wins := by win_search

theorem puzzle535_lp4101 : ¬ (puzzle535 4101).Wins := by no_win_search

/-- 亚马逊灵术师（自己场上 1 张亚马逊灵术师以外的「亚马逊」卡回到手卡，从手卡或者墓地特殊召唤自己；特殊召唤成功时把「融合」加入手卡）：
对象可以是怪兽，也可以是表侧表示的永续魔法；不能选别的系列的、里侧表示的、亚马逊灵术师和对方的卡。结果是自己的（怪兽，手卡，魔法陷阱的张数） -/
theorem puzzle535_rules :
    let s := fun g => State.setup
      { monsters := [amazonessQueen.toMonster, axeRaider.toMonster, amazonessPaladin.toMonster .faceDown,
                     amazonessSpiritualist.toMonster], spellTraps := [faceUp amazonessFightingSpirit],
        hand := if g then [] else [amazonessSpiritualist], grave := if g then [amazonessSpiritualist] else [],
        deck := [monsterReborn, polymerization] } { spellTraps := [faceUp gravityBind] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.spellTraps.length);
    let up := fun g r => [Action.rise g 0 (some r) [], .pass, .pass];
    let add := [Action.trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))];
    [see (s false) (up false (.monster .mine 0) ++ add), see (s true) (up true (.spellTrap .mine 0) ++ add),
      see (s false) (up false (.monster .mine 1)), see (s false) (up false (.monster .mine 2)),
      see (s false) (up false (.monster .mine 3)), see (s false) (up false (.spellTrap .opp 0))] =
    [some (["巨斧袭击者", "亚马逊圣战士", "亚马逊灵术师", "亚马逊灵术师"], ["亚马逊女王", "融合"], 1),
      some (["亚马逊女王", "巨斧袭击者", "亚马逊圣战士", "亚马逊灵术师", "亚马逊灵术师"], ["亚马逊的斗志", "融合"], 0),
      none, none, none, none] := by decide +kernel

/-- 自己的主要怪兽区满了的时候，亚马逊灵术师只能选怪兽（回到手卡之后空出一格），不能选魔法；之后从额外卡组只能特殊召唤「亚马逊」怪兽 -/
theorem puzzle535_room_rules :
    let s := fun (x : Card) => State.setup
      { monsters := [amazonessQueen.toMonster, axeRaider.toMonster, galaxySerpent.toMonster, geminiElf.toMonster,
        x.toMonster],
        spellTraps := [faceUp amazonessFightingSpirit], hand := [amazonessSpiritualist], deck := [monsterReborn],
        extra := [gaiaKnightTheForceOfEarth] } {};
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let up := fun r => [Action.rise false 0 (some r) [], .pass, .pass];
    let sync := [Action.extraSummon 0 [0, 1] false (.emz false), .pass, .pass];
    let sync' := [Action.extraSummon 0 [1, 2] false (.emz false), .pass, .pass];
    [see (s beanSoldier) (up (.monster .mine 0)), see (s beanSoldier) (up (.spellTrap .mine 0)),
      see (s beanSoldier) (up (.monster .mine 0) ++ sync), see (s beanSoldier) sync'] =
    [some ["巨斧袭击者", "银河海蛇", "双生精灵", "豌豆战士", "亚马逊灵术师"], none, none,
      some ["亚马逊女王", "双生精灵", "豌豆战士", "大地之骑士 盖亚骑士"]] := by decide +kernel

/-! ## 残局 536：魔力猎犬

自己场上有黑魔术师（7 星，攻 2500）、软糖豆人（3 星，攻 1750）和豌豆战士（4 星，攻 1400），手卡有魔力猎犬（攻 500；对方场上 1 张
表侧表示的魔法陷阱回到手卡，从手卡特殊召唤自己）；对手场上有超重力网（4 星以上的怪兽不能攻击）和和平使者（攻击力 1500 以上的怪兽
不能攻击），基本分 2250。

两张只能去掉一张：和平使者回到手卡，软糖豆人和魔力猎犬攻击，1750 + 500 = 2250；去掉超重力网的话是 1400 + 500。 -/

def puzzle536 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, jerryBeansMan.toMonster, beanSoldier.toMonster],
                hand := [magicalHound] }
    { lp, spellTraps := [faceUp gravityBind, faceUp messengerOfPeace] }

theorem puzzle536_line :
    (puzzle536 2250).isLethal [.rise false 0 (some (.spellTrap .opp 1)) [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 3 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle536_wins : (puzzle536 2250).Wins := by win_search

theorem puzzle536_lp2251 : ¬ (puzzle536 2251).Wins := by no_win_search

/-- 魔力猎犬（对方场上 1 张表侧表示的魔法陷阱回到手卡，从手卡或者墓地特殊召唤自己）：不能选盖放的、自己的卡。对方连锁旋风把对象破坏的话，
什么也没有回到手卡，也就不特殊召唤。结果是自己的怪兽、手卡、墓地和对方的手卡 -/
theorem puzzle536_rules :
    let s := State.setup { hand := [magicalHound], grave := [magicalHound], spellTraps := [faceUp insectBarrier] }
      { spellTraps := [faceUp gravityBind, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.grave.map (·.name), t.opp.hand.map (·.name)];
    let up := fun g r => Action.rise g 0 (some r) [];
    let mst := Action.activateSet 1 (some (.spellTrap .opp 0));
    [see s [up false (.spellTrap .opp 0), .pass, .pass], see s [up true (.spellTrap .opp 0), .pass, .pass],
      see s [up false (.spellTrap .opp 1)], see s [up false (.spellTrap .mine 0)],
      see s [up false (.spellTrap .opp 0), mst, .pass, .pass],
      see s [up true (.spellTrap .opp 0), mst, .pass, .pass]] =
    [some [["魔力猎犬"], [], ["魔力猎犬"], ["超重力网"]], some [["魔力猎犬"], ["魔力猎犬"], [], ["超重力网"]], none, none,
      some [[], ["魔力猎犬"], ["魔力猎犬"], []], some [[], ["魔力猎犬"], ["魔力猎犬"], []]] := by decide +kernel

/-! ## 残局 537：僵尸带菌者和锋利小鬼·剪刀

自己场上有紫翠玉龙（4 星，攻 2000），手卡有双生精灵和圣精灵，墓地有僵尸带菌者（2 星调整；把 1 张手卡放到卡组最上面，从墓地特殊召唤自己）
和锋利小鬼·剪刀（3 星；代价一样，守备表示特殊召唤），额外卡组有魔力人造人（5 星，攻 2400）和大地之骑士 盖亚骑士（6 星，攻 2600），
这回合已经通常召唤过；对手场上没有卡，基本分 4400。

两张手卡让墓地的两只都回到场上，2 + 3 = 5，2400 + 2000 = 4400。 -/

def puzzle537 (lp : Nat) : State :=
  State.setup { monsters := [alexandriteDragon.toMonster], hand := [geminiElf, mysticalElf],
                grave := [plaguespreaderZombie, edgeImpSabres], extra := [magicalAndroid, gaiaKnightTheForceOfEarth],
                normalSummoned := true } { lp }

theorem puzzle537_line :
    (puzzle537 4400).isLethal [.rise true 0 none [0], .pass, .pass, .rise true 0 none [0], .pass, .pass,
      .extraSummon 0 [1, 2] false, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle537_wins : (puzzle537 4400).Wins := by win_search

theorem puzzle537_lp4401 : ¬ (puzzle537 4401).Wins := by no_win_search

/-- 僵尸带菌者（没有「1 回合 1 次」）、锋利小鬼·剪刀：把 1 张手卡放到卡组最上面，从墓地特殊召唤自己，手卡没有卡就不能发动。这样特殊召唤的
僵尸带菌者离场时除外，作为同调素材也是。结果是自己的怪兽、手卡、卡组、墓地、除外的卡 -/
theorem puzzle537_rules :
    let s := State.setup { monsters := [axeRaider.toMonster], hand := [alexandriteDragon, mysticalElf],
                           grave := [plaguespreaderZombie, edgeImpSabres], deck := [geminiElf],
                           extra := [gaiaKnightTheForceOfEarth, magicalAndroid] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.deck.map (·.name), t.me.grave.map (·.name),
        t.me.banished.map (·.name)];
    let up := fun i k => [Action.rise true i none [k], .pass, .pass];
    [see s (up 0 1), see s (up 0 1 ++ up 0 0), see s (up 0 1 ++ up 0 0 ++ up 0 0),
      see s (up 0 1 ++ [.extraSummon 0 [0, 1] false (.emz false), .pass, .pass]),
      see s (up 0 1 ++ up 0 0 ++ [.extraSummon 1 [1, 2] false (.emz false), .pass, .pass])] =
    [some [["巨斧袭击者", "僵尸带菌者"], ["紫翠玉龙"], ["圣精灵", "双生精灵"], ["锋利小鬼·剪刀"], []],
      some [["巨斧袭击者", "僵尸带菌者", "锋利小鬼·剪刀"], [], ["紫翠玉龙", "圣精灵", "双生精灵"], [], []], none,
      some [["大地之骑士 盖亚骑士"], ["紫翠玉龙"], ["圣精灵", "双生精灵"], ["锋利小鬼·剪刀", "巨斧袭击者"], ["僵尸带菌者"]],
      some [["巨斧袭击者", "魔力人造人"], [], ["紫翠玉龙", "圣精灵", "双生精灵"], ["锋利小鬼·剪刀"], ["僵尸带菌者"]]] := by
  decide +kernel

/-- 从墓地特殊召唤的僵尸带菌者离场时除外：被解放、被槌击破坏的时候都是；连锁强制脱出装置要回到手卡的时候也除外。被月之书变成里侧表示之后
就不再除外了：解放的话送去墓地。结果是自己的怪兽、手卡、墓地、除外的卡 -/
theorem puzzle537_leave_rules :
    let s := State.setup { hand := [alexandriteDragon, hammerShot, summonedSkull], grave := [plaguespreaderZombie] }
      { spellTraps := [compulsoryEvacuationDevice.toSet, bookOfMoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.grave.map (·.name), t.me.banished.map (·.name)];
    let up := [Action.rise true 0 none [0], .pass, .pass];
    [see s (up ++ [.summon 1 [0], .pass, .pass]), see s (up ++ [.activate 0 none, .pass, .pass]),
      see s (up ++ [.activate 0 none, .activateSet 0 (some (.monster .mine 0)), .pass, .pass]),
      see s (up ++ [.activate 0 none, .activateSet 1 (some (.monster .mine 0)), .pass, .pass,
        .summon 0 [0], .pass, .pass])] =
    [some [["恶魔召唤"], ["槌击"], [], ["僵尸带菌者"]], some [[], ["恶魔召唤"], ["槌击"], ["僵尸带菌者"]],
      some [[], ["恶魔召唤"], ["槌击"], ["僵尸带菌者"]], some [["恶魔召唤"], [], ["槌击", "僵尸带菌者"], []]] := by
  decide +kernel

/-- 把自己特殊召唤的效果的发动被天罚无效：手卡的魔力猎犬破坏，墓地的留在墓地；这个回合都不能再发动（第一次已经算用过了）。
僵尸带菌者没有次数的限制，代价不退回，还留在墓地，可以再发动一次。结果是自己的怪兽、手卡、墓地、卡组 -/
theorem puzzle537_negate_rules :
    let s := State.setup { hand := [magicalHound], grave := [magicalHound], spellTraps := [faceUp insectBarrier] }
      { spellTraps := [faceUp gravityBind, divineWrath.toSet], hand := [geminiElf] };
    let z := State.setup { hand := [alexandriteDragon, mysticalElf], grave := [plaguespreaderZombie] }
      { spellTraps := [divineWrath.toSet], hand := [geminiElf] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.grave.map (·.name), t.me.deck.map (·.name)];
    let up := fun g i => Action.rise g i (some (.spellTrap .opp 0)) [];
    let no := fun i => [Action.activateSet i none [0], .pass, .pass];
    let zo := Action.rise true 0 none [0];
    [see s (up false 0 :: no 1), see s (up true 0 :: no 1), see s (up false 0 :: no 1 ++ [up true 0]),
      see s (up true 0 :: no 1 ++ [up false 0]), see z (zo :: no 0), see z (zo :: no 0 ++ [zo, .pass, .pass])] =
    [some [[], [], ["魔力猎犬", "魔力猎犬"], []], some [[], ["魔力猎犬"], ["魔力猎犬"], []], none, none,
      some [[], ["圣精灵"], ["僵尸带菌者"], ["紫翠玉龙"]], some [["僵尸带菌者"], [], [], ["圣精灵", "紫翠玉龙"]]] := by
  decide +kernel

/-! ## 残局 538：招神鸟 斯摩夫和死神鸟 斯摩夫

手卡有青眼白龙（8 星，攻 3000）和旋风，墓地有招神鸟 斯摩夫、死神鸟 斯摩夫（对方的魔法与陷阱区没有卡的话，从墓地守备表示特殊召唤自己）；
对手盖放着神圣防护罩 -反射镜力-，场地区有山（龙族、鸟兽族、雷族的攻击力上升 200），基本分 3200。

旋风要破坏盖放的卡：场地区不算魔法与陷阱区。两只都特殊召唤，解放它们上级召唤青眼白龙，攻击力是 3200。 -/

def puzzle538 (lp : Nat) : State :=
  State.setup { hand := [blueEyesWhiteDragon, mysticalSpaceTyphoon],
                grave := [simorghBirdOfBringing, simorghBirdOfCalamity] }
    { lp, spellTraps := [mirrorForce.toSet, faceUp mountain] }

theorem puzzle538_line :
    (puzzle538 3200).isLethal [.activate 1 (some (.spellTrap .opp 0)), .pass, .pass, .rise true 0 none [],
      .pass, .pass, .rise true 0 none [], .pass, .pass, .summon 0 [0, 1], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle538_wins : (puzzle538 3200).Wins := by win_search

theorem puzzle538_lp3201 : ¬ (puzzle538 3201).Wins := by no_win_search

/-- 招神鸟 斯摩夫、死神鸟 斯摩夫（对方的魔法与陷阱区没有卡的时候，从墓地守备表示特殊召唤自己）：场地区的山不算；对方盖放着卡就不能发动，
用旋风破坏之后可以。之后这回合只能特殊召唤鸟兽族怪兽，亚马逊灵术师不行，反过来的顺序可以。结果是自己的怪兽和表示形式 -/
theorem puzzle538_rules :
    let s := fun (o : List SetCard) => State.setup
      { hand := [mysticalSpaceTyphoon, amazonessSpiritualist, summonedSkull],
        grave := [simorghBirdOfBringing, simorghBirdOfCalamity, simorghBirdOfBringing],
        monsters := [amazonessPaladin.toMonster] }
      { spellTraps := o };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map fun m => (m.name, m.pos);
    let up := fun i => [Action.rise true i none [], .pass, .pass];
    let mst := [Action.activate 0 (some (.spellTrap .opp 0)), .pass, .pass];
    let ama := [Action.rise false 1 (some (.monster .mine 0)) [], .pass, .pass];
    let set := [mirrorForce.toSet, faceUp mountain];
    [see (s []) (up 0), see (s [faceUp mountain]) (up 0), see (s set) (up 0), see (s set) (mst ++ up 0),
      see (s []) (up 0 ++ up 0), see (s []) (up 0 ++ up 1), see (s []) (up 0 ++ ama),
      see (s []) (ama ++ [.pass, .pass, .pass] ++ up 0)] =
    [some [("亚马逊圣战士", .attack), ("招神鸟 斯摩夫", .defense)], some [("亚马逊圣战士", .attack), ("招神鸟 斯摩夫", .defense)],
      none, some [("亚马逊圣战士", .attack), ("招神鸟 斯摩夫", .defense)],
      some [("亚马逊圣战士", .attack), ("招神鸟 斯摩夫", .defense), ("死神鸟 斯摩夫", .defense)], none, none,
      some [("亚马逊灵术师", .attack), ("招神鸟 斯摩夫", .defense)]] := by decide +kernel

/-- 招神鸟 斯摩夫召唤成功时把 1 张「斯摩夫」卡从卡组加入手卡，死神鸟 斯摩夫把 1 张送去墓地：都不能选同名卡。结果是自己的手卡、墓地 -/
theorem puzzle538_summon_rules :
    let s := fun (c : Card) => State.setup
      { hand := [c], deck := [geminiElf, simorghBirdOfBringing, simorghBirdOfCalamity] } {};
    let see := fun (a : State) l => (a.run l).map fun t => [t.me.hand.map (·.name), t.me.grave.map (·.name)];
    let go := fun j => [Action.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck j false))];
    [see (s simorghBirdOfBringing) (go 2), see (s simorghBirdOfBringing) (go 1),
      see (s simorghBirdOfCalamity) (go 1), see (s simorghBirdOfCalamity) (go 0)] =
    [some [["死神鸟 斯摩夫"], []], none, some [[], ["招神鸟 斯摩夫"]], none] := by decide +kernel

/-! ## 残局 539：成长的鳞茎

手卡有青眼白龙（攻 3000）和死者苏生，墓地有僵尸带菌者（攻 400；把 1 张手卡放到卡组最上面，从墓地特殊召唤自己）和成长的鳞茎
（攻 100；把卡组最上面的卡送去墓地，从墓地特殊召唤自己），卡组有双生精灵；对手场上没有卡，基本分 3500。

青眼白龙放到卡组最上面，成长的鳞茎再把它送去墓地，死者苏生特殊召唤它。3000 + 400 + 100 = 3500。 -/

def puzzle539 (lp : Nat) : State :=
  State.setup { hand := [blueEyesWhiteDragon, monsterReborn], grave := [plaguespreaderZombie, glowUpBulb],
                deck := [geminiElf] } { lp }

theorem puzzle539_line :
    (puzzle539 3500).isLethal [.rise true 0 none [0], .pass, .pass, .rise true 0 none [], .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle539_wins : (puzzle539 3500).Wins := by win_search

theorem puzzle539_lp3501 : ¬ (puzzle539 3501).Wins := by no_win_search

/-- 成长的鳞茎（把卡组最上面的卡送去墓地，从墓地特殊召唤自己）：卡组没有卡就不能发动；这个卡名的效果在决斗中只能用 1 次，墓地还有一张也不行。
结果是自己的怪兽、卡组、墓地 -/
theorem puzzle539_rules :
    let s := fun (l : List Card) => State.setup
      { monsters := [axeRaider.toMonster], grave := [glowUpBulb, glowUpBulb],
                                                  deck := l } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.deck.map (·.name), t.me.grave.map (·.name)];
    let up := [Action.rise true 0 none [], .pass, .pass];
    [see (s [geminiElf, summonedSkull]) up, see (s []) up, see (s [geminiElf, summonedSkull]) (up ++ up)] =
    [some [["巨斧袭击者", "成长的鳞茎"], ["恶魔召唤"], ["成长的鳞茎", "双生精灵"]], none, none] := by decide +kernel

/-- 对方连锁D.D.乌鸦、失落，把墓地的 1 张卡除外：除外的是正在发动效果的这张卡的话，不特殊召唤，另外的处理（卡组最上面的卡送去墓地，
超重力网回到手卡）照样进行；除外的是别的卡的话照样特殊召唤。结果是自己的怪兽、墓地、除外的卡，对手的手卡 -/
theorem puzzle539_gone_rules :
    let s := fun (c : Card) => State.setup
      { hand := [alexandriteDragon, mysticalElf], grave := [c, axeRaider], deck := [beanSoldier, geminiElf],
        spellTraps := [faceUp insectBarrier] }
      { spellTraps := [faceUp gravityBind, disappear.toSet], hand := [dDCrow] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.grave.map (·.name), t.me.banished.map (·.name), t.opp.hand.map (·.name)];
    let crow := fun i => [Action.activate 0 (some (.grave .mine i)), .pass, .pass];
    let dis := fun i => [Action.activateSet 1 (some (.grave .mine i)), .pass, .pass];
    let bulb := Action.rise true 0 none [];
    let zombie := Action.rise true 0 none [0];
    let hound := Action.rise true 0 (some (.spellTrap .opp 0)) [];
    [see (s glowUpBulb) (bulb :: crow 1), see (s glowUpBulb) (bulb :: crow 0),
      see (s plaguespreaderZombie) (zombie :: crow 1), see (s plaguespreaderZombie) (zombie :: dis 0),
      see (s magicalHound) (hound :: dis 1), see (s magicalHound) (hound :: crow 0)] =
    [some [[], ["巨斧袭击者", "豌豆战士"], ["成长的鳞茎"], []],
      some [["成长的鳞茎"], ["豌豆战士"], ["巨斧袭击者"], []],
      some [[], ["巨斧袭击者"], ["僵尸带菌者"], []], some [["僵尸带菌者"], [], ["巨斧袭击者"], ["D.D.乌鸦"]],
      some [[], ["巨斧袭击者"], ["魔力猎犬"], ["D.D.乌鸦", "超重力网"]],
      some [["魔力猎犬"], [], ["巨斧袭击者"], ["超重力网"]]] := by decide +kernel

/-! ## 残局 540：魔轰神 索尔基乌斯

手卡有僵尸带菌者、双生精灵、紫翠玉龙（攻 2000）和炎狱护卫龙，墓地有魔轰神 索尔基乌斯（6 星，攻 2200；把手卡 2 张卡送去墓地，从墓地特殊召唤
自己），额外卡组有巨人斗士（8 星，攻 2800）；对手场上没有卡，基本分 4800。

通常召唤紫翠玉龙。索尔基乌斯的代价要包括僵尸带菌者，它从墓地用最后一张手卡特殊召唤自己，6 + 2 = 8。2800 + 2000 = 4800。 -/

def puzzle540 (lp : Nat) : State :=
  State.setup { hand := [plaguespreaderZombie, geminiElf, alexandriteDragon, flamvellGuard], grave := [fabledSoulkius],
                extra := [colossalFighter] } { lp }

theorem puzzle540_line :
    (puzzle540 4800).isLethal [.summon 2 [], .pass, .pass, .rise true 0 none [0, 1], .pass, .pass,
      .rise true 0 none [0], .pass, .pass, .extraSummon 0 [1, 2] false, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle540_wins : (puzzle540 4800).Wins := by win_search

theorem puzzle540_lp4801 : ¬ (puzzle540 4801).Wins := by no_win_search

/-- 魔轰神 索尔基乌斯（把手卡 2 张同名卡以外的卡送去墓地，从墓地特殊召唤自己）：正好 2 张，不能送去手卡的魔轰神 索尔基乌斯。
这是「送去墓地」，不是「丢弃」，所以魔轰神兽 凯希的效果不诱发。结果是自己的怪兽、手卡、墓地和对手的怪兽 -/
theorem puzzle540_rules :
    let s := fun (x y z : Card) => State.setup { hand := [x, y, z], grave := [fabledSoulkius] }
      { monsters := [geminiElf.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.grave.map (·.name), t.opp.monsters.map (·.name)];
    let up := fun d => [Action.rise true 0 none d, .pass, .pass];
    [see (s theFabledCatsith geminiElf axeRaider) (up [0, 2]),
      see (s theFabledCatsith geminiElf axeRaider) (up [0]),
      see (s fabledSoulkius geminiElf axeRaider) (up [0, 1]),
      see (s fabledSoulkius geminiElf axeRaider) (up [1, 2]),
      see (s theFabledCatsith geminiElf axeRaider) (up [0, 2] ++ [.trigger 0 (some (.monster .opp 0))])] =
    [some [["魔轰神 索尔基乌斯"], ["双生精灵"], ["魔轰神兽 凯希", "巨斧袭击者"], ["双生精灵"]], none, none,
      some [["魔轰神 索尔基乌斯"], ["魔轰神 索尔基乌斯"], ["双生精灵", "巨斧袭击者"], ["双生精灵"]], none] := by
  decide +kernel

/-- 刚鬼 头锤蝙蝠（把手卡 1 只别的「刚鬼」怪兽送去墓地，以自己 1 只「刚鬼」怪兽为对象，守备表示特殊召唤自己，对象的攻击力上升 800）：
不能选别的怪兽，代价也只能是「刚鬼」怪兽，1 回合 1 次。对象被月之书变成里侧表示的话照样特殊召唤 -/
theorem puzzle540_gouki_rules :
    let s := State.setup { monsters := [goukiRiscorpio.toMonster, axeRaider.toMonster],
                           hand := [goukiHeadbatt, goukiRiscorpio, geminiElf, goukiHeadbatt, goukiRiscorpio],
                           deck := [geminiElf, goukiRiscorpio] }
      { spellTraps := [bookOfMoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos, t.atkOf .mine m), t.me.hand.map (·.name));
    let up := fun i k => Action.rise false 0 (some (.monster .mine i)) [k];
    [see s [up 0 0, .pass, .pass], see s [up 1 0], see s [up 0 1],
      see s [up 0 0, .pass, .pass, .rise false 2 (some (.monster .mine 0)) [1]],
      see s [up 0 0, .activateSet 0 (some (.monster .mine 0)), .pass, .pass]] =
    [some ([("刚鬼 闪光斧踢蝎", .attack, 3100), ("巨斧袭击者", .attack, 1700), ("刚鬼 头锤蝙蝠", .defense, 800)],
        ["双生精灵", "刚鬼 闪光斧踢蝎", "刚鬼 头锤蝙蝠"]), none, none, none,
      some ([("刚鬼 闪光斧踢蝎", .faceDown, 2300), ("巨斧袭击者", .attack, 1700), ("刚鬼 头锤蝙蝠", .defense, 800)],
        ["双生精灵", "刚鬼 闪光斧踢蝎", "刚鬼 头锤蝙蝠"])] := by decide +kernel

/-- 从墓地除外的代价：假面英雄 暮鸦要「英雄」怪兽（1 回合 1 次），泣神的石像要调整（没有次数的限制）。结果是自己的怪兽、墓地、除外的卡 -/
theorem puzzle540_grave_rules :
    let s := fun (c x y : Card) => State.setup
      { hand := [c, c], grave := [x, y], deck := [geminiElf, nordicRelicMegingjord] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.grave.map (·.name), t.me.banished.map (·.name)];
    let up := fun k => [Action.rise false 0 none [k], .pass, .pass];
    [see (s maskedHERODuskCrow elementalHEROAvian geminiElf) (up 0),
      see (s maskedHERODuskCrow elementalHEROAvian geminiElf) (up 1),
      see (s maskedHERODuskCrow elementalHEROAvian elementalHEROAvian) (up 0 ++ up 0),
      see (s weepingIdol galaxySerpent geminiElf) (up 0), see (s weepingIdol galaxySerpent geminiElf) (up 1),
      see (s weepingIdol galaxySerpent flamvellGuard) (up 0 ++ up 0)] =
    [some [["假面英雄 暮鸦"], ["双生精灵"], ["元素英雄 羽翼侠"]], none, none, some [["泣神的石像"], ["双生精灵"], ["银河海蛇"]],
      none, some [["泣神的石像", "泣神的石像"], [], ["银河海蛇", "炎狱护卫龙"]]] := by decide +kernel

/-- 没有代价、只有条件的：极星工 伊瓦尔迪要自己场上有「极神」或者「极星」怪兽（里侧表示的不算），番猫-戴表看门猫要自己场上没有怪兽，都是 1 回合 1 次。
秘旋谍-天才要自己场上有「秘旋谍-花公子」，没有就不能发动。蜂军-连击之双弩蜂没有条件，1 回合 1 次，可以攻击 2 次（最后的 6000） -/
theorem puzzle540_field_rules :
    let s := fun (c : Card) (l : List Monster) => State.setup
      { hand := [c, c], monsters := l, deck := [nordicRelicMegingjord], grave := [sPYRALQuikFix] } {};
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters.map (·.name), t.me.hand.map (·.name));
    let up := [Action.rise false 0 none [], .pass, .pass];
    let add := [Action.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))];
    let nordic := s nordicSmithIvaldi [mimirOfTheNordicAscendant.toMonster];
    let bee := s battlewaspTwinbowTheAttacker [];
    let hit := [Action.attack 0 none, .pass, .pass, .pass, .pass];
    ([see nordic (up ++ add), see (s nordicSmithIvaldi [mimirOfTheNordicAscendant.toMonster .faceDown]) up,
      see nordic (up ++ add ++ up), see (s watchCat []) up, see (s watchCat [axeRaider.toMonster]) up,
      see nordic [.rise true 0 none [1]], see bee (up ++ up)],
      (bee.run (up ++ [.toBattle, .pass, .pass] ++ hit ++ hit)).map (·.opp.lp)) =
    ([some (["极星天 密弥尔", "极星工 伊瓦尔迪"], ["极星工 伊瓦尔迪", "极星宝 梅金吉奥德"]), none, none,
      some (["番猫-戴表看门猫"], ["番猫-戴表看门猫"]), none, none, none], some 6000) := by decide +kernel

/-- 纹章兽 独角兽、圣夜骑士团·瑞尔（把墓地的这张卡除外，从墓地特殊召唤 1 只念动力族超量怪兽、1 只圣夜骑士团·瑞尔以外的「圣夜骑士团」怪兽）：
同调怪兽超念导体 比蒙巨兽、同名卡都不能选 -/
theorem puzzle540_revive_rules :
    let s := fun (c x : Card) => State.setup { grave := [c, x, c] } {};
    let up := [Action.activateGrave 0 (some (.grave .mine 0)) [], .pass, .pass];
    [((s heraldicBeastUnicorn { hTSPsyhemuth with proper := true }).run up).isSome,
      ((s starryKnightRayel starryKnightRayel).run up).isSome] = [false, false] := by decide +kernel

/-! ## 残局 541：质量加速器

自己场上有双生精灵（攻 1900）和表侧表示的质量加速器（解放自己场上 1 只怪兽，给与对方 400 伤害，没有次数的限制），手卡有心变（得到对方
1 只怪兽的控制权）和死者苏生；对手场上有青眼白龙（攻 3000）和恶魔召唤（攻 2500），基本分 3600。

双生精灵先用质量加速器解放，再用死者苏生特殊召唤回来，能多解放一次。用心变得到青眼白龙，攻击恶魔召唤，双生精灵直接攻击，
最后两只都解放：500 + 1900 + 400 × 3 = 3600。 -/

def puzzle541 (lp : Nat) : State :=
  State.setup { monsters := [geminiElf.toMonster], hand := [changeOfHeart, monsterReborn],
                spellTraps := [faceUp massDriver] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster] }

theorem puzzle541_line :
    (puzzle541 3600).isLethal [.activate 0 (some (.take .opp 0 .main)), .pass, .pass,
      .activateField 0 0 none [0], .pass, .pass, .activate 0 (some (.grave .mine 1)), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .toMain2, .activateField 0 0 none [0], .pass, .pass, .activateField 0 0 none [0], .pass,
      .pass] = true := by decide +kernel

theorem puzzle541_wins : (puzzle541 3600).Wins := by win_search

theorem puzzle541_lp3601 : ¬ (puzzle541 3601).Wins := by no_win_search

/-- 质量加速器（解放自己场上 1 只怪兽，给与对方 400 伤害）：没有「1 回合 1 次」，里侧表示的怪兽也能解放。盖放着的、正在发动的还不是场上的表侧表示的
卡，不能发动这个效果；它是起动效果，只能在自己的主要阶段、没有连锁的时候发动，战斗阶段不行。结果是（对手的基本分，自己的怪兽、魔法陷阱、墓地） -/
theorem puzzle541_rules :
    let s := State.setup { monsters := [geminiElf.toMonster, axeRaider.toMonster .faceDown],
                           hand := [massDriver, galaxySerpent] } { lp := 3000 };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.me.monsters.map (·.name), t.me.spellTraps.map (·.card.name), t.me.grave.map (·.name));
    let up := [Action.activate 0 none, .pass, .pass];
    let shoot := fun i => Action.activateField 0 0 none [i];
    let r := fun (x : SetCard) => State.setup { monsters := [geminiElf.toMonster, axeRaider.toMonster .faceDown],
                                                hand := [galaxySerpent],
                                                spellTraps := [x, mysticalSpaceTyphoon.toSet] } { lp := 3000 };
    let on := r (faceUp massDriver);
    let off := r massDriver.toSet;
    [see s (up ++ [shoot 0, .pass, .pass, shoot 0, .pass, .pass]), see s [shoot 0],
      see s [.activate 0 none, .pass, shoot 0], see s (up ++ [.activateField 0 0 none]),
      see s (up ++ [.activateField 0 1 none [0]]), see on [shoot 1, .pass, shoot 0],
      see on [shoot 1, .pass, .pass, .toBattle, .pass, .pass, .toMain2, shoot 0, .pass, .pass], see off [shoot 0],
      see on [.toBattle, shoot 0], see on [.toBattle, .pass, .pass, shoot 0]] =
    [some (2200, [], ["质量加速器"], ["双生精灵", "巨斧袭击者"]), none, none, none, none, none, some (2200, [], ["质量加速器",
      "旋风"], ["巨斧袭击者", "双生精灵"]), none, none, none] := by decide +kernel

/-- 连锁旋风把质量加速器破坏的话，已经发动的效果也不处理了（永续、场地魔法陷阱要留在场上，效果才处理），解放的怪兽不会回来；手卡再发动一张，
场上那一环也不会恢复。月之书不能以自己已经解放的怪兽为对象 -/
theorem puzzle541_gone_rules :
    let s := fun (x : Card) => State.setup { monsters := [geminiElf.toMonster], spellTraps := [faceUp massDriver],
                                             hand := [massDriver] }
      { lp := 3000, spellTraps := [x.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.me.monsters.map (·.name), t.me.spellTraps.map (·.card.name), t.me.grave.map (·.name));
    let hit := [Action.activateField 0 0 none [0], .activateSet 0 (some (.spellTrap .mine 0)), .pass, .pass];
    [see (s mysticalSpaceTyphoon) hit, see (s mysticalSpaceTyphoon) (hit ++ [.activate 0 none, .pass, .pass]),
      see (s bookOfMoon) [.activateField 0 0 none [0], .activateSet 0 (some (.monster .mine 0))],
      see (s mysticalSpaceTyphoon) [.activateField 0 0 none [0], .pass, .pass]] =
    [some (3000, [], [], ["双生精灵", "质量加速器"]), some (3000, [], ["质量加速器"], ["双生精灵", "质量加速器"]), none, some (2600,
      [], ["质量加速器"], ["双生精灵"])] := by decide +kernel

/-! ## 残局 542：零式魔导粉碎机和融合再生机构

自己场上有表侧表示的融合再生机构（1 回合 1 次，丢弃 1 张手卡，从卡组、墓地把 1 张「融合」加入手卡）和零式魔导粉碎机（丢弃手卡 1 张
魔法卡，给与对方 500 伤害），手卡有青眼白龙（攻 3000）、死者苏生和旋风，卡组有「融合」；对手场上盖放着神圣防护罩 -反射镜力-，基本分 3500。

青眼白龙丢弃给融合再生机构，再用死者苏生特殊召唤；旋风破坏神圣防护罩 -反射镜力-，加入手卡的「融合」丢弃给零式魔导粉碎机：3000 + 500 = 3500。 -/

def puzzle542 (lp : Nat) : State :=
  State.setup { hand := [blueEyesWhiteDragon, monsterReborn, mysticalSpaceTyphoon],
                spellTraps := [faceUp fusionRecyclingPlant, faceUp typeZeroMagicCrusher], deck := [polymerization] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle542_line :
    (puzzle542 3500).isLethal [.activate 2 (some (.spellTrap .opp 0)), .pass, .pass,
      .activateField 0 0 none [0], .pass, .pass, .choose (some (.deck 0 false)),
      .activate 0 (some (.grave .mine 1)), .pass, .pass, .activateField 1 0 none [0], .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle542_wins : (puzzle542 3500).Wins := by win_search

theorem puzzle542_lp3501 : ¬ (puzzle542 3501).Wins := by no_win_search

/-- 零式魔导粉碎机（丢弃手卡 1 张魔法卡，给与对方 500 伤害）：不能丢弃怪兽。盖放的卡只是发动的话，要等处理完才能用效果；发动的同时就用效果也可以，这时
卡在连锁上，不在场上（`puzzle542_set_rules`）。它是诱发即时效果：同一条连锁上能发动两次，战斗阶段、攻击宣言时也能发动。结果是（对手的基本分，手卡，墓地，魔法陷阱是不是表侧表示） -/
theorem puzzle542_rules :
    let s := State.setup { monsters := [geminiElf.toMonster], hand := [monsterReborn, geminiElf, polymerization],
                           spellTraps := [typeZeroMagicCrusher.toSet] } { lp := 3000 };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.me.hand.map (·.name), t.me.grave.map (·.name), t.me.spellTraps.map (·.faceUp));
    let up := [Action.activateSet 0 none, .pass, .pass];
    let shoot := fun i => Action.activateField 0 0 none [i];
    [see s (up ++ [shoot 0, .pass, .pass]), see s (up ++ [shoot 1]), see s [shoot 0],
      see s (up ++ [shoot 0, .pass, shoot 1, .pass, .pass]), see s [.activateSet 0 none, .pass, shoot 0],
      see s (up ++ [.toBattle, shoot 0, .pass, .pass, shoot 1, .pass, .pass]),
      see s (up ++ [.toBattle, .pass, .pass, .attack 0 none, shoot 0, .pass, .pass, .pass, .pass])] =
    [some (2500, ["双生精灵", "融合"], ["死者苏生"], [true]), none, some (3000, ["双生精灵", "融合"], ["死者苏生"], []), some (2000,
      ["双生精灵"], ["死者苏生", "融合"], [true]), none, some (2000, ["双生精灵"], ["死者苏生", "融合"], [true]), some (600,
      ["双生精灵", "融合"], ["死者苏生"], [true])] := by decide +kernel

/-- 对方回合也能发动对方场上表侧表示的零式魔导粉碎机：通常召唤成功时、战斗阶段开始时，连锁质量加速器时可以连发两次。场上有王宫的通告的话
还能发动、照样付代价，效果无效；有人造人-念力震慑者的话不能发动。结果是自己的基本分、对手的手卡和墓地 -/
theorem puzzle542_foe_rules :
    let s := fun (m : Card) (x : SetCard) => State.setup { lp := 3000, monsters := [m.toMonster], spellTraps := [x],
                                                           hand := [geminiElf] }
      { hand := [monsterReborn, mysticalSpaceTyphoon], spellTraps := [faceUp typeZeroMagicCrusher] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.lp, t.opp.hand.map (·.name), t.opp.grave.map (·.name));
    let shoot := Action.activateField 0 0 none [0];
    [see (s geminiElf mirrorForce.toSet) [.summon 0 [], .pass, shoot, .pass, .pass],
      see (s geminiElf mirrorForce.toSet) [.toBattle, .pass, shoot, .pass, .pass],
      see (s geminiElf (faceUp massDriver)) [.activateField 0 0 none [0], shoot, .pass, shoot, .pass, .pass],
      see (s geminiElf (faceUp royalDecree)) [.toBattle, .pass, shoot, .pass, .pass],
      see (s jinzo mirrorForce.toSet) [.toBattle, .pass, shoot]] =
    [some (2500, ["旋风"], ["死者苏生"]), some (2500, ["旋风"], ["死者苏生"]), some (2000, [], ["死者苏生", "旋风"]), some (3000,
      ["旋风"], ["死者苏生"]), none] := by decide +kernel

/-- 融合再生机构（丢弃 1 张手卡，从卡组、墓地把 1 张「融合」加入手卡）：代价支付之前，卡组、墓地就要有「融合」，所以不能丢弃仅有的那张
再加入手卡；卡组还有一张的话，可以把丢弃的那张加回来。1 回合 1 次。结果是自己的手卡、卡组、墓地 -/
theorem puzzle542_plant_rules :
    let s := fun (d g : List Card) (h : Card) => State.setup { hand := [h, axeRaider], deck := d, grave := g,
                                                               spellTraps := [faceUp fusionRecyclingPlant] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand.map (·.name), t.me.deck.map (·.name), t.me.grave.map (·.name)];
    let use := fun i => [Action.activateField 0 0 none [i], .pass, .pass];
    let deck := [Action.choose (some (.deck 1 false))];
    let grave := [Action.choose (some (.gy 0 false))];
    [see (s [geminiElf, polymerization] [] geminiElf) (use 0 ++ deck),
      see (s [] [polymerization] geminiElf) (use 0 ++ grave), see (s [geminiElf] [geminiElf] geminiElf) (use 0),
      see (s [geminiElf] [] polymerization) (use 0),
      see (s [geminiElf, polymerization] [] polymerization) (use 0 ++ grave),
      see (s [geminiElf, polymerization] [] geminiElf) (use 0 ++ deck ++ use 0)] =
    [some [["巨斧袭击者", "融合"], ["双生精灵"], ["双生精灵"]], some [["巨斧袭击者", "融合"], [], ["双生精灵"]], none, none,
      some [["巨斧袭击者", "融合"], ["双生精灵", "融合"], []], none] := by decide +kernel

/-- 「1 回合 1 次」是按场上的那张卡算的：两张水遁封印式可以各发动一次，同一张不能发动两次；「这个卡名的效果 1 回合只能用 1 次」（再生之海）
是按卡名算的，两张也只能用一次，去掉这个记录的话第二张才能发动。结果是自己的怪兽、对手的墓地、自己的手卡 -/
theorem puzzle542_once_rules :
    let s := fun (c x : Card) (g : List Card) => State.setup
      { hand := [x, x, x], grave := g, spellTraps := [faceUp c, faceUp c] } { grave := [geminiElf, axeRaider] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.opp.grave.map (·.name), t.me.hand.map (·.name)];
    let suit := fun i => [Action.activateField i 0 (some (.grave .opp 0)) [0], .pass, .pass];
    let sea := fun i => [Action.activateField i 0 (some (.grave .mine 0)) [], .pass, .pass];
    [see (s sealingCeremonyOfSuiton changeSlime []) (suit 0 ++ suit 1),
      see (s sealingCeremonyOfSuiton changeSlime []) (suit 0 ++ suit 0),
      see (s oceanOfRegeneration geminiElf [changeSlime, hyo]) (sea 0 ++ sea 1),
      see (s oceanOfRegeneration geminiElf [changeSlime, hyo]) (sea 0),
      (((s oceanOfRegeneration geminiElf [changeSlime, hyo]).run (sea 0)).map fun t => { t with used := [] }).bind
        fun t => see t (sea 1)] =
    [some [[], [], ["变形史莱姆"]], none, none, some [["变形史莱姆"], ["双生精灵", "巨斧袭击者"], ["双生精灵", "双生精灵", "双生精灵"]],
      some [["变形史莱姆", "冰"], ["双生精灵", "巨斧袭击者"], ["双生精灵", "双生精灵", "双生精灵"]]] := by decide +kernel

/-- 盖放的零式魔导粉碎机发动的同时用自己的效果：这一环算卡的发动。处理完卡表侧表示留在场上，没有次数限制，接着还能再用。对手的盗贼的七道具
能无效这个发动并破坏它，丢弃的魔法卡不退回。有王宫的通告的话卡照样发动、留在场上，效果无效；有人造人-念力震慑者的话不能发动。手卡没有魔法卡就付不了代价，不能这样
发动，只发动卡可以。结果是（对手的基本分，手卡、墓地、魔法陷阱，魔法陷阱是不是表侧表示） -/
theorem puzzle542_set_rules :
    let s := fun (l : List Card) (ms : List Monster) (x : SetCard) => State.setup
      { hand := l, spellTraps := [typeZeroMagicCrusher.toSet] } { lp := 3000, monsters := ms, spellTraps := [x] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, [t.me.hand.map (·.name), t.me.grave.map (·.name), t.me.spellTraps.map (·.card.name)],
        t.me.spellTraps.map (·.faceUp));
    let two := [monsterReborn, polymerization];
    let shoot := Action.activateField 0 0 none [0];
    [see (s two [] mirrorForce.toSet) [shoot, .pass, .pass, shoot, .pass, .pass],
      see (s two [] sevenToolsOfTheBandit.toSet) [shoot, .activateSet 0 none, .pass, .pass],
      see (s two [] (faceUp royalDecree)) [shoot, .pass, .pass],
      see (s two [jinzo.toMonster] mirrorForce.toSet) [shoot],
      see (s [geminiElf] [] mirrorForce.toSet) [shoot],
      see (s [geminiElf] [] mirrorForce.toSet) [.activateSet 0 none, .pass, .pass]] =
    [some (2000, [[], ["死者苏生", "融合"], ["零式魔导粉碎机"]], [true]), some (2000, [["融合"], ["死者苏生", "零式魔导粉碎机"], []], []),
      some (3000, [["融合"], ["死者苏生"], ["零式魔导粉碎机"]], [true]), none, none, some (3000, [["双生精灵"], [], ["零式魔导粉碎机"]],
      [true])] := by decide +kernel

/-- 对手盖放的零式魔导粉碎机在自己的回合也能这样发动：通常召唤成功时、战斗阶段开始时、攻击宣言时都可以，处理完再用一次也可以。
结果是（自己的基本分，对手的手卡，对手的魔法陷阱是不是表侧表示） -/
theorem puzzle542_foe_set_rules :
    let s := State.setup { lp := 3000, monsters := [axeRaider.toMonster], hand := [geminiElf] }
      { hand := [monsterReborn, polymerization], spellTraps := [typeZeroMagicCrusher.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, t.opp.hand.map (·.name), t.opp.spellTraps.map (·.faceUp));
    let shoot := Action.activateField 0 0 none [0];
    [see s [.summon 0 [], .pass, shoot, .pass, .pass], see s [.toBattle, .pass, shoot, .pass, .pass],
      see s [.toBattle, .pass, .pass, .attack 0 none, .pass, shoot, .pass, .pass],
      see s [.summon 0 [], .pass, shoot, .pass, .pass, .toBattle, .pass, shoot, .pass, .pass]] =
    [some (2500, ["融合"], [true]), some (2500, ["融合"], [true]), some (2500, ["融合"], [true]), some (2000, [],
      [true])] := by decide +kernel

/-! ## 残局 543：神之居城-瓦尔哈拉

自己场上有巨斧袭击者（攻 1700）、表侧表示的质量加速器和神之居城-瓦尔哈拉（自己场上没有怪兽的时候，从手卡特殊召唤 1 只天使族怪兽，1 回合 1 次），
手卡有幻奏的音姬 天才之莫扎特（8 星，攻 2600；1 回合 1 次，从手卡特殊召唤 1 只光属性天使族怪兽）和织翼者（7 星，攻 2750）；对手场上有
黑魔术师（攻 2500），基本分 4050。

有巨斧袭击者在，神之居城-瓦尔哈拉就不能发动，所以先用质量加速器把它解放。之后两只天使攻击，再都解放：
400 + 100 + 2750 + 400 × 2 = 4050。 -/

def puzzle543 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [mozartaTheMelodiousMaestra, wingweaver],
                spellTraps := [faceUp massDriver, faceUp valhallaHallOfTheFallen] }
    { lp, monsters := [darkMagician.toMonster] }

theorem puzzle543_line :
    (puzzle543 4050).isLethal [.activateField 0 0 none [0], .pass, .pass, .activateField 1 0 none [], .pass,
      .pass, .choose (some (.hand 0 false)), .ignite 0 [] none, .pass, .pass, .choose (some (.hand 0 false)),
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass, .toMain2, .activateField 0 0 none [0], .pass, .pass, .activateField 0 0 none [0], .pass,
      .pass] = true := by decide +kernel

theorem puzzle543_wins : (puzzle543 4050).Wins := by win_search

theorem puzzle543_lp4051 : ¬ (puzzle543 4051).Wins := by no_win_search

/-- 从手卡特殊召唤的永续魔法：神之居城-瓦尔哈拉（天使族）、木乃伊的呼声（不死族）、水障（4 星以下的水属性）要自己场上没有怪兽；
物体显形（付 800 基本分，念动力族）、金刚真力（4 星以下的二重怪兽）还要对方场上有怪兽。结果是自己的（基本分，怪兽，手卡，魔法陷阱的张数） -/
theorem puzzle543_rules :
    let s := fun (c h : Card) (ms : List Monster) => State.setup
      { monsters := ms, hand := [h, h], grave := [axeRaider], spellTraps := [faceUp c, callOfTheHaunted.toSet] }
      { monsters := [geminiElf.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.spellTraps.length);
    let use := [Action.activateField 0 0 none [], .pass, .pass];
    let up := use ++ [Action.choose (some (.hand 0 false))];
    let foe := fun (t : State) => { t with opp := { t.opp with monsters := [] } };
    [see (s valhallaHallOfTheFallen wingweaver []) up,
      see (s valhallaHallOfTheFallen wingweaver [geminiElf.toMonster]) use,
      see (s valhallaHallOfTheFallen summonedSkull []) use, see (s valhallaHallOfTheFallen wingweaver []) (up ++ use),
      see (s callOfTheMummy ryuKokki []) up, see (s teleport psychicEmperor []) up,
      see (foe (s teleport psychicEmperor [])) use, see (s waterHazard megalosmasherX []) up,
      see (s waterHazard terrorkingSalmon []) use, see (s herculeanPower goggleGolem []) up,
      see (s herculeanPower geminiElf []) use, see (foe (s herculeanPower goggleGolem [])) use] =
    [some (8000, ["织翼者"], ["织翼者"], 2), none, none, none, some (8000, ["龙骨鬼"], ["龙骨鬼"], 2), some (7200, ["念力帝皇"],
      ["念力帝皇"], 2), none, some (8000, ["巨噬者X"], ["巨噬者X"], 2), none, some (8000, ["巨人 果戈尔"], ["巨人 果戈尔"], 2),
      none, none] := by decide +kernel

/-- 效果处理时的条件：自己连锁活死人的呼声把巨斧袭击者特殊召唤之后，神之居城-瓦尔哈拉、金刚真力（处理的时候也不能有自己的怪兽）什么也不做；
物体显形只在发动的时候看条件，照样特殊召唤 -/
theorem puzzle543_still_rules :
    let s := fun (c h : Card) => State.setup
      { hand := [h], grave := [axeRaider], spellTraps := [faceUp c, callOfTheHaunted.toSet] }
      { monsters := [geminiElf.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.spellTraps.length);
    let late := [Action.activateField 0 0 none [], .pass, .activateSet 1 (some (.grave .mine 0)), .pass, .pass];
    let up := late ++ [Action.choose (some (.hand 0 false))];
    [see (s valhallaHallOfTheFallen wingweaver) late, see (s valhallaHallOfTheFallen wingweaver) up,
      see (s herculeanPower goggleGolem) late, see (s teleport psychicEmperor) up] =
    [some (8000, ["巨斧袭击者"], ["织翼者"], 2), none, some (8000, ["巨斧袭击者"], ["巨人 果戈尔"], 2), some (7200, ["巨斧袭击者",
      "念力帝皇"], [], 2)] := by decide +kernel

/-! ## 残局 544：召魔装着

自己场上有巨斧袭击者（攻 1700）和表侧表示的召魔装着（自己的龙族、战士族、魔法师族的攻击力、守备力上升 300；1 回合 1 次，丢弃 1 张手卡，从卡组特殊
召唤 1 只「魔装战士」怪兽），手卡有魔装战士 地虎（攻 1800；召唤成功时从手卡守备表示特殊召唤 1 只 4 星以下的通常怪兽）、紫翠玉龙（攻 2000）和圣精灵，
卡组有魔装战士 风龙（攻 2000，可以直接攻击）；对手场上也有紫翠玉龙，基本分 4600。

召唤魔装战士 地虎能多一只怪兽，可是那只是守备表示。召唤紫翠玉龙更好：300 + 2000 + 2300 = 4600。 -/

def puzzle544 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster],
                hand := [terratigerTheEmpoweredWarrior, alexandriteDragon, mysticalElf],
                deck := [ventdraTheEmpoweredWarrior], spellTraps := [faceUp empowerment] }
    { lp, monsters := [alexandriteDragon.toMonster] }

theorem puzzle544_line :
    (puzzle544 4600).isLethal [.activateField 0 0 none [0], .pass, .pass, .choose (some (.deck 0 false)),
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle544_wins : (puzzle544 4600).Wins := by win_search

theorem puzzle544_lp4601 : ¬ (puzzle544 4601).Wins := by no_win_search

/-- 召魔装着（自己的龙族、战士族、魔法师族的攻击力、守备力上升 300）：丢弃 1 张手卡，从卡组特殊召唤 1 只「魔装战士」怪兽，1 回合 1 次；从手卡
发动第二张的话，新的那张可以再用一次。另一个效果（除外墓地的 4 只怪兽，把「以太神兵龙」怪兽加入手卡）在卡组没有「以太神兵龙」怪兽的时候不能发动。
结果是（双方的怪兽的名字、攻守，自己的怪兽在前面；自己的手卡） -/
theorem puzzle544_rules :
    let s := fun (g : List Card) => State.setup
      { hand := [mysticalElf, geminiElf, empowerment], deck := [ventdraTheEmpoweredWarrior,
        terratigerTheEmpoweredWarrior],
        grave := g, spellTraps := [faceUp empowerment] } { monsters := [axeRaider.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ((t.me.monsters.map fun m => (m.name, t.atkOf .mine m, t.defOf .mine m)) ++
        (t.opp.monsters.map fun m => (m.name, t.atkOf .opp m, t.defOf .opp m)), t.me.hand.map (·.name));
    let use := [Action.activateField 0 0 none [0], .pass, .pass];
    let up := use ++ [Action.choose (some (.deck 0 false))];
    [see (s []) up, see (s []) (up ++ use), see (s []) (up ++ [.activate 1 none, .pass, .pass] ++ up),
      see (s [geminiElf, geminiElf, geminiElf, axeRaider]) [.activateField 0 1 none [0, 1, 2, 3]],
      see (s []) [.activateField 0 0 none []]] =
    [some ([("魔装战士 风龙", 2300, 1100), ("巨斧袭击者", 1700, 1150)], ["双生精灵", "召魔装着"]), none, some ([("魔装战士 风龙", 2300,
      1100), ("魔装战士 地虎", 2100, 1500), ("巨斧袭击者", 1700, 1150)], []), none, none] := by decide +kernel

/-! ## 残局 545：水障和再生之海

自己场上有表侧表示的水障（自己场上没有怪兽的时候，从手卡特殊召唤 1 只 4 星以下的水属性怪兽，1 回合 1 次）和再生之海（从墓地特殊召唤 1 只攻击力 1000
以下的水属性怪兽），手卡有巨噬者X（4 星，攻 2000）和灭绝国王鲑（5 星，攻 2400），墓地有变形史莱姆（攻 400）；对手场上有双生精灵（攻 1900），
基本分 2500。

先用水障（场上还没有怪兽），再用再生之海特殊召唤变形史莱姆，把它解放召唤灭绝国王鲑：500 + 2000 = 2500。 -/

def puzzle545 (lp : Nat) : State :=
  State.setup { hand := [megalosmasherX, terrorkingSalmon], grave := [changeSlime],
                spellTraps := [faceUp waterHazard, faceUp oceanOfRegeneration] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle545_line :
    (puzzle545 2500).isLethal [.activateField 0 0 none [], .pass, .pass, .choose (some (.hand 0 false)),
      .activateField 1 0 (some (.grave .mine 0)) [], .pass, .pass, .summon 0 [1], .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle545_wins : (puzzle545 2500).Wins := by win_search

theorem puzzle545_lp2501 : ¬ (puzzle545 2501).Wins := by no_win_search

/-! ## 残局 546：神星波动

自己场上有表侧表示的神星波动（1 回合 1 次，自己的主要阶段或者对方的战斗阶段，从手卡特殊召唤 1 只「星骑士」怪兽），手卡有星因士 织女一（攻 1200；
召唤、特殊召唤成功时从手卡特殊召唤 1 只别的「星骑士」怪兽）、星因士 左旗一（攻 1400；给与对方 1000 伤害）和星因士 参宿七（攻 1900；1 只「星骑士」
怪兽的攻击力上升 500）；对手场上有紫翠玉龙（攻 2000），基本分 4000。

三只都能出场：神星波动、星因士 织女一的效果和通常召唤各一只。1000 + 400 + 1400 + 1200 = 4000。 -/

def puzzle546 (lp : Nat) : State :=
  State.setup { hand := [satellarknightVega, satellarknightAlsahm, satellarknightRigel],
                spellTraps := [faceUp stellarnovaWave] }
    { lp, monsters := [alexandriteDragon.toMonster] }

theorem puzzle546_line :
    (puzzle546 4000).isLethal [.activateField 0 0 none [], .pass, .pass, .choose (some (.hand 0 false)),
      .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)), .trigger 0 none, .pass, .pass,
      .summon 0 [], .trigger 0 (some (.monster .mine 2)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle546_wins : (puzzle546 4000).Wins := by win_search

theorem puzzle546_lp4001 : ¬ (puzzle546 4001).Wins := by no_win_search

/-- 神星波动（从手卡特殊召唤 1 只「星骑士」怪兽）：只能在自己的主要阶段、对方的战斗阶段发动，自己的战斗阶段、对方的主要阶段都不行；它是诱发即时效果，
自己通常召唤成功时也能发动。特殊召唤的星因士 左旗一给与对方 1000 伤害。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle546_rules :
    let s := State.setup { monsters := [geminiElf.toMonster], hand := [satellarknightAlsahm, geminiElf],
                           spellTraps := [faceUp stellarnovaWave] }
      { hand := [satellarknightAlsahm, satellarknightAlsahm], spellTraps := [faceUp stellarnovaWave] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, t.opp.lp, t.me.monsters.map (·.name), t.opp.monsters.map (·.name));
    let use := [Action.activateField 0 0 none [], .pass, .pass, .choose (some (.hand 0 false))];
    let burn := [Action.trigger 0 none, .pass, .pass];
    [see s (use ++ burn), see s [.toBattle, .activateField 0 0 none []],
      see s ([.toBattle, .pass] ++ use ++ burn), see s [.summon 1 [], .pass, .activateField 0 0 none []],
      see s [.summon 1 [], .activateField 0 0 none [], .pass, .pass, .choose (some (.hand 0 false))]] =
    [some (8000, 7000, ["双生精灵", "星因士 左旗一"], []), none, some (7000, 8000, ["双生精灵"], ["星因士 左旗一"]), none,
      some (8000, 8000, ["双生精灵", "双生精灵", "星因士 左旗一"], [])] := by decide +kernel

/-- 盖放的神星波动发动的同时把星因士 参宿七特殊召唤：「1 回合 1 次」算用过了，这回合不能再用；只发动卡的话，处理完还能用一次。效果只能在自己的
主要阶段、对方的战斗阶段发动，所以自己的战斗阶段不能这样发动，对方的战斗阶段可以。结果是双方的怪兽，自己的魔法陷阱是不是表侧表示 -/
theorem puzzle546_set_rules :
    let s := State.setup { hand := [satellarknightRigel, satellarknightRigel], spellTraps := [stellarnovaWave.toSet] }
      { monsters := [geminiElf.toMonster], hand := [satellarknightRigel], spellTraps := [stellarnovaWave.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.name), t.opp.monsters.map (·.name)], t.me.spellTraps.map (·.faceUp));
    let wave := Action.activateField 0 0 none [];
    let use := [wave, .pass, .pass, .choose (some (.hand 0 false))];
    [see s use, see s (use ++ [.trigger 0 (some (.monster .mine 0)), .pass, .pass, wave]),
      see s ([.activateSet 0 none, .pass, .pass] ++ use), see s [.toBattle, wave],
      see s ([.toBattle, .pass] ++ use)] =
    [some ([["星因士 参宿七"], ["双生精灵"]], [true]), none, some ([["星因士 参宿七"], ["双生精灵"]], [true]), none, some ([[],
      ["双生精灵", "星因士 参宿七"]], [false])] := by decide +kernel

/-! ## 残局 547：异层空间

手卡有死者苏生、旋风和异层空间（场上的幻龙族的攻击力、守备力上升 300；1 回合 1 次，除外自己墓地 3 只幻龙族怪兽，破坏场上 1 张卡），墓地有
幻壳龙（攻 2000）、玄化武装龙（攻 2800）、破面龙（攻 1400）和光角幻兔（攻 1600）；对手场上有青眼白龙（攻 3000）和盖放的
神圣防护罩 -反射镜力-，基本分 3100。

墓地的四只里，玄化武装龙用死者苏生特殊召唤，剩下的三只正好是异层空间的代价。异层空间和旋风破坏对手的两张卡，2800 + 300 = 3100。 -/

def puzzle547 (lp : Nat) : State :=
  State.setup { hand := [monsterReborn, mysticalSpaceTyphoon, celestia],
                grave := [mysteryShellDragon, metaphysArmedDragon, unmaskedDragon, alLumiraj] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle547_line :
    (puzzle547 3100).isLethal [.activate 0 (some (.grave .mine 1)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .activate 0 none, .pass, .pass,
      .activateField 0 0 (some (.monster .opp 0)) [0, 1, 2], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle547_wins : (puzzle547 3100).Wins := by win_search

theorem puzzle547_lp3101 : ¬ (puzzle547 3101).Wins := by no_win_search

/-- 异层空间（场上的幻龙族的攻击力、守备力上升 300，对方的也算）：除外自己墓地正好 3 只幻龙族怪兽，破坏场上 1 张卡，自己的卡、它自己也可以；代价里
有别的种族、张数不够、没有对象都不能发动。结果是双方的怪兽（自己的在前面），双方的魔法陷阱，自己的墓地和除外的卡 -/
theorem puzzle547_rules :
    let s := State.setup
      { monsters := [metaphysArmedDragon.toMonster, geminiElf.toMonster], spellTraps := [faceUp celestia],
        grave := [mysteryShellDragon, geminiElf, unmaskedDragon, alLumiraj, metaphysArmedDragon] }
      { monsters := [mysteryShellDragon.toMonster], spellTraps := [mirrorForce.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ((t.me.monsters.map fun m => (m.name, t.atkOf .mine m, t.defOf .mine m)) ++
        (t.opp.monsters.map fun m => (m.name, t.atkOf .opp m, t.defOf .opp m)),
        [t.opp.spellTraps.map (·.card.name), t.me.spellTraps.map (·.card.name), t.me.grave.map (·.name),
          t.me.banished.map (·.name)]);
    let hit := fun x d => [Action.activateField 0 0 (some x) d, .pass, .pass];
    [see s (hit (.spellTrap .opp 0) [0, 2, 3]), see s (hit (.monster .opp 0) [0, 2, 4]),
      see s (hit (.spellTrap .mine 0) [2, 3, 4]), see s [.activateField 0 0 (some (.monster .opp 0)) [0, 1, 2]],
      see s [.activateField 0 0 (some (.monster .opp 0)) [0, 2]], see s [.activateField 0 0 none [0, 2, 3]],
      see s (hit (.monster .opp 0) [0, 2, 4] ++ hit (.monster .mine 0) [0, 1, 2])] =
    [some ([("玄化武装龙", 3100, 1300), ("双生精灵", 1900, 900), ("幻壳龙", 2300, 300)], [[], ["异层空间"], ["双生精灵", "玄化武装龙"],
      ["幻壳龙", "破面龙", "光角幻兔"]]), some ([("玄化武装龙", 3100, 1300), ("双生精灵", 1900, 900)], [["神圣防护罩 -反射镜力-"], ["异层空间"],
      ["双生精灵", "光角幻兔"], ["幻壳龙", "破面龙", "玄化武装龙"]]), some ([("玄化武装龙", 2800, 1000), ("双生精灵", 1900, 900), ("幻壳龙",
      2000, 0)], [["神圣防护罩 -反射镜力-"], [], ["幻壳龙", "双生精灵", "异层空间"], ["破面龙", "光角幻兔", "玄化武装龙"]]), none, none, none,
      none] := by decide +kernel

/-- 异层空间的效果 1 回合 1 次：同一张不能再发动，从手卡发动第二张（原来的送去墓地）之后可以。结果是对手的怪兽、自己的墓地和除外的卡 -/
theorem puzzle547_once_rules :
    let s := State.setup { spellTraps := [faceUp celestia], hand := [celestia], grave := [mysteryShellDragon,
        mysteryShellDragon, mysteryShellDragon, unmaskedDragon, unmaskedDragon, unmaskedDragon] }
      { monsters := [geminiElf.toMonster, axeRaider.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.opp.monsters.map (·.name), t.me.grave.map (·.name), t.me.banished.map (·.name)];
    let hit := [Action.activateField 0 0 (some (.monster .opp 0)) [0, 1, 2], .pass, .pass];
    [see s (hit ++ hit), see s (hit ++ [.activate 0 none, .pass, .pass] ++ hit)] =
    [none, some [[], ["异层空间"], ["幻壳龙", "幻壳龙", "幻壳龙", "破面龙", "破面龙", "破面龙"]]] := by decide +kernel

/-! ## 残局 548：威风阵·飞马

自己场上有霞之谷的看守者（风属性魔法师族，攻 1500）和表侧表示的威风阵·飞马（场上的「威风妖怪」怪兽的攻击力、守备力上升 300；解放 1 只风属性的
魔法师族怪兽，从卡组特殊召唤 1 只 4 星以下的「威风妖怪」怪兽），手卡有双生精灵（攻 1900）和飓风怪（风属性魔法师族，攻 900），卡组有威风妖怪·乌（攻 1000；
召唤、特殊召唤成功时把 1 张「威风妖怪」魔法卡加入手卡）和威风妖怪旋风（速攻魔法：解放 1 只风属性的魔法师族怪兽，破坏对方 1 只怪兽）；对手场上有
青眼白龙（攻 3000）和风之番人 精（攻 700），基本分 2500。

威风妖怪·乌先攻击风之番人 精（1300 − 700 = 600），攻击完再在战斗阶段解放给威风妖怪旋风，破坏青眼白龙，双生精灵直接攻击：600 + 1900 = 2500。 -/

def puzzle548 (lp : Nat) : State :=
  State.setup { monsters := [mistValleyWatcher.toMonster], hand := [geminiElf, hurricail],
                deck := [majespecterCrowYata, majespecterCyclone], spellTraps := [faceUp majestysPegasus] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, djinnTheWatcherOfTheWind.toMonster] }

theorem puzzle548_line :
    (puzzle548 2500).isLethal [.activateField 0 0 none [0], .pass, .pass, .choose (some (.deck 0 false)),
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [], .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass, .activate 1 (some (.monster .opp 0)) [0],
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle548_wins : (puzzle548 2500).Wins := by win_search

theorem puzzle548_lp2501 : ¬ (puzzle548 2501).Wins := by no_win_search

/-- 威风阵·飞马（解放 1 只风属性的魔法师族怪兽，从卡组特殊召唤 1 只 4 星以下的「威风妖怪」怪兽）：里侧表示的怪兽也能解放，双生精灵不行。
这个卡名的效果 1 回合只能用 1 次，再发动一张也不行，去掉这个记录才可以。结果是自己的怪兽和攻击力，手卡、墓地、卡组 -/
theorem puzzle548_rules :
    let s := fun (x : Monster) => State.setup
      { monsters := [x], hand := [hurricail, majestysPegasus], deck := [majespecterRaccoonBunbuku, majespecterCrowYata,
        majespecterCyclone], spellTraps := [faceUp majestysPegasus] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, t.atkOf .mine m), [t.me.hand.map (·.name), t.me.grave.map (·.name),
        t.me.deck.map (·.name)]);
    let use := fun k => [Action.activateField 0 0 none [0], .pass, .pass, .choose (some (.deck k false))];
    [see (s mistValleyWatcher.toMonster) (use 0 ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]),
      see (s (hurricail.toMonster .faceDown)) (use 1 ++ [.trigger 0 none, .pass, .pass,
      .choose (some (.deck 1 false))]),
      see (s geminiElf.toMonster) [.activateField 0 0 none [0]],
      see (s mistValleyWatcher.toMonster) (use 0 ++ [.pass, .pass, .pass, .activate 1 none, .pass, .pass,
        .activateField 0 0 none [0]]),
      ((((s mistValleyWatcher.toMonster).run (use 0 ++ [.pass, .pass, .pass, .activate 1 none, .pass, .pass])).map
        fun t => { t with used := [] }).bind fun t => see t (use 0))] =
    [some ([("威风妖怪·狸", 1500)], [["飓风怪", "威风阵·飞马", "威风妖怪·乌"], ["霞之谷的看守者"], ["威风妖怪旋风"]]), some ([("威风妖怪·乌",
      1300)], [["飓风怪", "威风阵·飞马", "威风妖怪旋风"], ["飓风怪"], ["威风妖怪·狸"]]), none, none, some ([("威风妖怪·乌", 1300)],
      [["飓风怪"], ["霞之谷的看守者", "威风阵·飞马"], ["威风妖怪旋风"]])] := by decide +kernel

/-- 女武神的契约书：自己的恶魔族怪兽的攻击力只在对方回合上升 1000；把手卡 1 张「DD」或者「契约书」卡送去墓地，破坏场上 1 张卡。
它自己先被对方的女武神的契约书破坏的话，效果不处理；以自己为对象把自己破坏也可以。对方有两张，战斗阶段开始时用过一次的话，攻击宣言时另一张就不能用了（按卡名算），没用过的话能用。
结果是（对手的怪兽和攻击力，自己的怪兽、手卡、魔法陷阱，对手的手卡） -/
theorem puzzle548_witch_rules :
    let s := State.setup { monsters := [darkArmedDragon.toMonster, alexandriteDragon.toMonster],
                           hand := [darkContractWithTheGate, geminiElf],
                             spellTraps := [faceUp darkContractWithTheWitch] }
      { monsters := [summonedSkull.toMonster, geminiElf.toMonster], hand := [darkContractWithTheGate,
        darkContractWithTheGate],
        spellTraps := [faceUp darkContractWithTheWitch, faceUp darkContractWithTheWitch] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ((t.opp.monsters.map fun m => (m.name, t.atkOf .opp m)), [t.me.monsters.map (·.name), t.me.hand.map (·.name),
        t.me.spellTraps.map (·.card.name), t.opp.hand.map (·.name)]);
    let hit := fun i x d => Action.activateField i 0 (some x) [d];
    [see s [], see s [hit 0 (.monster .opp 0) 0, .pass, .pass], see s [hit 0 (.monster .opp 0) 1],
      see s [hit 0 (.spellTrap .opp 0) 0, hit 0 (.monster .mine 0) 0, .pass, .pass],
      see s [.toBattle, .pass, hit 1 (.monster .mine 0) 0, .pass, .pass],
      see s [.toBattle, .pass, hit 1 (.monster .mine 0) 0, .pass, .pass, .attack 0 (some 1), .pass,
        hit 0 (.monster .mine 0) 0],
      see s [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, hit 0 (.monster .mine 0) 0, .pass, .pass],
      see s [hit 0 (.spellTrap .mine 0) 0, .pass, .pass]] =
    [some ([("恶魔召唤", 4500), ("双生精灵", 1900)], [["暗黑武装龙", "紫翠玉龙"], ["地狱门的契约书", "双生精灵"], ["女武神的契约书"], ["地狱门的契约书",
      "地狱门的契约书"]]), some ([("双生精灵", 1900)], [["暗黑武装龙", "紫翠玉龙"], ["双生精灵"], ["女武神的契约书"], ["地狱门的契约书", "地狱门的契约书"]]),
      none, some ([("恶魔召唤", 3500), ("双生精灵", 1900)], [["紫翠玉龙"], ["双生精灵"], ["女武神的契约书"], ["地狱门的契约书"]]),
      some ([("恶魔召唤", 4500), ("双生精灵", 1900)], [["紫翠玉龙"], ["地狱门的契约书", "双生精灵"], ["女武神的契约书"], ["地狱门的契约书"]]), none,
      some ([("恶魔召唤", 4500), ("双生精灵", 1900)], [["紫翠玉龙"], ["地狱门的契约书", "双生精灵"], ["女武神的契约书"], ["地狱门的契约书"]]),
      some ([("恶魔召唤", 4500), ("双生精灵", 1900)], [["暗黑武装龙", "紫翠玉龙"], ["双生精灵"], [], ["地狱门的契约书", "地狱门的契约书"]])] := by
      decide +kernel

/-- 盖放的女武神的契约书发动的同时用效果，也算在「这个卡名的效果 1 回合只能用 1 次」里：之后它自己、场上的另一张都不能再用；另一张先用过的话，
盖放的这张只能单单发动卡。结果是对手的怪兽，自己的怪兽、手卡、魔法陷阱 -/
theorem puzzle548_set_rules :
    let s := State.setup { monsters := [geminiElf.toMonster], hand := [darkContractWithTheGate,
      darkContractWithTheGate],
                           spellTraps := [darkContractWithTheWitch.toSet, faceUp darkContractWithTheWitch] }
      { monsters := [axeRaider.toMonster, alexandriteDragon.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.opp.monsters.map (·.name), t.me.monsters.map (·.name), t.me.hand.map (·.name),
        t.me.spellTraps.map (·.card.name)];
    let hit := fun i x => [Action.activateField i 0 (some x) [0], .pass, .pass];
    [see s (hit 0 (.monster .opp 0)), see s (hit 0 (.spellTrap .mine 0)),
      see s (hit 0 (.monster .opp 0) ++ hit 0 (.monster .opp 0)),
      see s (hit 0 (.monster .opp 0) ++ hit 1 (.monster .opp 0)),
      see s ([.activateSet 0 none, .pass, .pass] ++ hit 1 (.monster .opp 0)),
      see s (hit 1 (.monster .opp 0) ++ hit 0 (.monster .opp 0))] =
    [some [["紫翠玉龙"], ["双生精灵"], ["地狱门的契约书"], ["女武神的契约书", "女武神的契约书"]], some [["巨斧袭击者", "紫翠玉龙"], ["双生精灵"],
      ["地狱门的契约书"], ["女武神的契约书"]], none, none, some [["紫翠玉龙"], ["双生精灵"], ["地狱门的契约书"], ["女武神的契约书", "女武神的契约书"]],
      none] := by decide +kernel

/-! ## 残局 549：火遁封印式（对方的）

手卡有死者苏生、过早的埋葬（付 800 基本分）和旋风，墓地有青眼白龙（攻 3000）和黑魔术师（攻 2500）；对手场上有表侧表示的火遁封印式（1 回合 1 次，除外
自己墓地 1 只炎属性怪兽，把对方墓地 1 张卡除外），墓地有炎属性的火山先生，基本分 5500。

对手会连锁特殊召唤的效果，把墓地的怪兽除外。先用旋风的话，对手马上连锁火遁封印式，还是少一只怪兽；把旋风留着，对手发动火遁封印式的时候
再连锁，火遁封印式不在场上了，它的效果就不处理：3000 + 2500 = 5500。 -/

def puzzle549 (lp : Nat) : State :=
  State.setup { hand := [monsterReborn, prematureBurial, mysticalSpaceTyphoon],
                grave := [blueEyesWhiteDragon, darkMagician] }
    { lp, spellTraps := [faceUp sealingCeremonyOfKaton], grave := [mrVolcano] }

theorem puzzle549_line :
    (puzzle549 5500).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .activate 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle549_wins : (puzzle549 5500).Wins := by win_search

theorem puzzle549_lp5501 : ¬ (puzzle549 5501).Wins := by no_win_search

/-- 对方表侧表示的火遁封印式（除外自己墓地 1 只炎属性怪兽，把对方墓地 1 张卡除外）连锁死者苏生：除外的是对象的话不特殊召唤，除外的是别的卡的话照样
特殊召唤；再连锁旋风破坏火遁封印式，它的效果就不处理。代价除外了墓地的卡，连锁上记着的位置跟着变；代价正好是死者苏生的对象的话也不特殊召唤。
不能用地属性当代价，不能选自己墓地的卡。结果是自己的怪兽、墓地、除外的卡，对手的墓地、除外的卡、魔法陷阱 -/
theorem puzzle549_rules :
    let s := State.setup { hand := [monsterReborn, mysticalSpaceTyphoon], grave := [blueEyesWhiteDragon, darkMagician] }
      { spellTraps := [faceUp sealingCeremonyOfKaton], grave := [geminiElf, mrVolcano, axeRaider] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.grave.map (·.name), t.me.banished.map (·.name), t.opp.grave.map (·.name),
        t.opp.banished.map (·.name), t.opp.spellTraps.map (·.card.name)];
    let up := fun x => Action.activate 0 (some x);
    let ban := fun i d => Action.activateField 0 0 (some (.grave .mine i)) [d];
    let wind := Action.activate 0 (some (.spellTrap .opp 0));
    [see s [up (.grave .mine 0), ban 0 1, .pass, .pass], see s [up (.grave .mine 0), ban 1 1, .pass, .pass],
      see s [up (.grave .mine 0), ban 0 1, wind, .pass, .pass], see s [up (.grave .opp 2), ban 0 1, .pass, .pass],
      see s [up (.grave .mine 0), ban 0 0], see s [up (.grave .mine 0), .activateField 0 0 (some (.grave .opp 0)) [1]],
      see s [up (.grave .opp 1), ban 0 1, .pass, .pass]] =
    [some [[], ["黑魔术师", "死者苏生"], ["青眼白龙"], ["双生精灵", "巨斧袭击者"], ["火山先生"], ["火遁封印式"]], some [["青眼白龙"], ["死者苏生"],
      ["黑魔术师"], ["双生精灵", "巨斧袭击者"], ["火山先生"], ["火遁封印式"]], some [["青眼白龙"], ["黑魔术师", "旋风", "死者苏生"], [], ["双生精灵",
      "巨斧袭击者", "火遁封印式"], ["火山先生"], []], some [["巨斧袭击者"], ["黑魔术师", "死者苏生"], ["青眼白龙"], ["双生精灵"], ["火山先生"],
      ["火遁封印式"]], none, none, some [[], ["黑魔术师", "死者苏生"], ["青眼白龙"], ["双生精灵", "巨斧袭击者"], ["火山先生"], ["火遁封印式"]]] := by
      decide +kernel

/-- 木遁封印式（解放 1 只表侧表示的地属性怪兽，把对方墓地最多 2 张卡除外）、水遁封印式（把手卡 1 只水属性怪兽送去墓地，把对方墓地 1 张卡除外）：
不能选 3 张，不能解放光属性、里侧表示的怪兽，不能丢弃地属性的巨斧袭击者。结果是自己的怪兽、墓地，对手的墓地、除外的卡 -/
theorem puzzle549_mokuton_rules :
    let s := fun (x : Monster) => State.setup
      { monsters := [x], spellTraps := [faceUp sealingCeremonyOfMokuton, faceUp sealingCeremonyOfSuiton],
        hand := [megalosmasherX, axeRaider] } { grave := [geminiElf, polymerization, axeRaider] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.grave.map (·.name), t.opp.grave.map (·.name), t.opp.banished.map (·.name)];
    let wood := fun l => [Action.activateField 0 0 (some (.graves [] l)) [0], .pass, .pass];
    let water := fun i d => [Action.activateField 1 0 (some (.grave .opp i)) [d], .pass, .pass];
    [see (s geminiElf.toMonster) (wood [0, 2]), see (s geminiElf.toMonster) (wood [1]),
      see (s geminiElf.toMonster) (wood [0, 1, 2]), see (s blueEyesWhiteDragon.toMonster) (wood [0]),
      see (s (geminiElf.toMonster .faceDown)) (wood [0]), see (s geminiElf.toMonster) (wood [0, 2] ++ water 0 0),
      see (s geminiElf.toMonster) (water 1 1)] =
    [some [[], ["双生精灵"], ["融合"], ["双生精灵", "巨斧袭击者"]], some [[], ["双生精灵"], ["双生精灵", "巨斧袭击者"], ["融合"]], none, none,
      none, some [[], ["双生精灵", "巨噬者X"], [], ["双生精灵", "巨斧袭击者", "融合"]], none] := by decide +kernel

/-- 对手盖放的火遁封印式连锁死者苏生，发动的同时除外它的对象，死者苏生就不特殊召唤；只发动卡的话拦不住。旋风以盖放的火遁封印式为对象时，对手也能这样
连锁：效果先处理，卡再被破坏。代价不能用地属性的双生精灵。结果是自己的怪兽、墓地、除外的卡，对手的墓地、魔法陷阱 -/
theorem puzzle549_set_rules :
    let s := State.setup { hand := [monsterReborn, mysticalSpaceTyphoon], grave := [blueEyesWhiteDragon, darkMagician] }
      { spellTraps := [sealingCeremonyOfKaton.toSet], grave := [geminiElf, mrVolcano] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.grave.map (·.name), t.me.banished.map (·.name), t.opp.grave.map (·.name),
        t.opp.spellTraps.map (·.card.name)];
    let up := fun x => Action.activate 0 (some x);
    let ban := fun i d => Action.activateField 0 0 (some (.grave .mine i)) [d];
    let wind := Action.activate 1 (some (.spellTrap .opp 0));
    [see s [up (.grave .mine 0), ban 0 1, .pass, .pass], see s [up (.grave .mine 0), .activateSet 0 none, .pass, .pass],
      see s [wind, ban 0 1, .pass, .pass], see s [up (.grave .mine 0), ban 0 0]] =
    [some [[], ["黑魔术师", "死者苏生"], ["青眼白龙"], ["双生精灵"], ["火遁封印式"]], some [["青眼白龙"], ["黑魔术师", "死者苏生"], [], ["双生精灵",
      "火山先生"], ["火遁封印式"]], some [[], ["黑魔术师", "旋风"], ["青眼白龙"], ["双生精灵", "火遁封印式"], []], none] := by decide +kernel

/-! ## 残局 550：长眠不醒的噩梦

自己基本分 1900，场上有青眼白龙（攻 3000）、银河海蛇（2 星，攻 1000）和表侧表示的长眠不醒的噩梦（付 1000 基本分，破坏场上 1 张表侧表示的魔法陷阱），
手卡有过早的埋葬（付 800 基本分），墓地有黑魔术师（攻 2500）和豌豆战士（4 星，攻 1400）；对手场上有超重力网（4 星以上的怪兽不能攻击）和
和平使者（攻击力 1500 以上的怪兽不能攻击），基本分 2400。

基本分只够破坏一张。破坏超重力网，再特殊召唤攻击力不到 1500 的豌豆战士：1000 + 1400 = 2400。 -/

def puzzle550 (lp : Nat) : State :=
  State.setup { lp := 1900, monsters := [blueEyesWhiteDragon.toMonster, galaxySerpent.toMonster],
                hand := [prematureBurial], grave := [darkMagician, beanSoldier],
                spellTraps := [faceUp unendingNightmare] }
    { lp, spellTraps := [faceUp gravityBind, faceUp messengerOfPeace] }

theorem puzzle550_line :
    (puzzle550 2400).isLethal [.activate 0 (some (.grave .mine 1)), .pass, .pass,
      .activateField 0 0 (some (.spellTrap .opp 0)) [], .pass, .pass, .toBattle, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle550_wins : (puzzle550 2400).Wins := by win_search

theorem puzzle550_lp2401 : ¬ (puzzle550 2401).Wins := by no_win_search

/-- 长眠不醒的噩梦（付 1000 基本分，破坏场上 1 张表侧表示的魔法陷阱）：没有「1 回合 1 次」，但是同一条连锁上这个卡名的效果只能发动 1 次，另一张也不行。
基本分不够、对象是盖放的卡都不能发动；可以选自己。王宫的通告在场上的话照样付基本分，效果无效，也破坏不了王宫的通告。
结果是（自己的基本分，双方的魔法陷阱） -/
theorem puzzle550_rules :
    let s := fun (n : Nat) (x : SetCard) => State.setup
      { lp := n, spellTraps := [faceUp unendingNightmare, faceUp unendingNightmare, mysticalSpaceTyphoon.toSet] }
      { spellTraps := [faceUp gravityBind, faceUp messengerOfPeace, x] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, [t.me.spellTraps.map (·.card.name), t.opp.spellTraps.map (·.card.name)]);
    let hit := fun i x => Action.activateField i 0 (some x) [];
    let r := mirrorForce.toSet;
    [see (s 2500 r) [hit 0 (.spellTrap .opp 0), .pass, .pass, hit 0 (.spellTrap .opp 0), .pass, .pass],
      see (s 2500 r) [hit 0 (.spellTrap .opp 0), .pass, hit 0 (.spellTrap .opp 1)],
      see (s 2500 r) [hit 0 (.spellTrap .opp 0), .pass, hit 1 (.spellTrap .opp 1)],
      see (s 900 r) [hit 0 (.spellTrap .opp 0)], see (s 2500 r) [hit 0 (.spellTrap .opp 2)],
      see (s 2500 r) [hit 0 (.spellTrap .mine 0), .pass, .pass],
      see (s 2500 (faceUp royalDecree)) [hit 0 (.spellTrap .opp 0), .pass, .pass, hit 0 (.spellTrap .opp 0), .pass,
      .pass],
      see (s 2500 (faceUp royalDecree)) [hit 0 (.spellTrap .opp 2), .pass, .pass]] =
    [some (500, [["长眠不醒的噩梦", "长眠不醒的噩梦", "旋风"], ["神圣防护罩 -反射镜力-"]]), none, none, none, none, some (1500,
      [["长眠不醒的噩梦", "旋风"], ["超重力网", "和平使者", "神圣防护罩 -反射镜力-"]]), some (500, [["长眠不醒的噩梦", "长眠不醒的噩梦", "旋风"], ["超重力网",
      "和平使者", "王宫的通告"]]), some (1500, [["长眠不醒的噩梦", "长眠不醒的噩梦", "旋风"], ["超重力网", "和平使者", "王宫的通告"]])] := by decide +kernel

/-- 机动要塞 极强音只能特殊召唤「机皇兵」怪兽。没有条件要的卡就不能发动：没有「深渊之兽」怪兽的烙印之兽，卡组没有「DD」怪兽的地狱门的契约书，
卡组没有核成兽的钢核的核心传送装置，手卡没有核成兽的钢核的超越核心界限。结果是自己的怪兽、手卡 -/
theorem puzzle550_more_rules :
    let s := fun (c h : Card) (x : Monster) => State.setup { monsters := [x], hand := [h, h], spellTraps := [faceUp c] }
      { monsters := [geminiElf.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters.map (·.name), t.me.hand.map (·.name));
    let use := [Action.activateField 0 0 none [], .pass, .pass];
    let up := use ++ [Action.choose (some (.hand 0 false))];
    [see (s fortissimoTheMobileFortress meklordArmyOfGranel geminiElf.toMonster) up,
      see (s fortissimoTheMobileFortress geminiElf geminiElf.toMonster) use,
      see (s brandedBeast geminiElf blueEyesWhiteDragon.toMonster) [.activateField 0 0 (some (.monster .opp 0)) [0]],
      see (s darkContractWithTheGate geminiElf geminiElf.toMonster) use,
      see (s coreTransportUnit geminiElf geminiElf.toMonster) [.activateField 0 0 none [0]],
      see (s coreOverclock geminiElf koakiMeiruGuardian.toMonster) [.activateField 0 0 (some (.monster .mine 0)) [0]]] =
    [some (["双生精灵", "机皇兵 神陆一型"], ["机皇兵 神陆一型"]), none, none, none, none, none] := by decide +kernel

/-- 盖放的长眠不醒的噩梦发动的同时用效果：不能选自己（还在连锁上），可以选场上的另一张。「同一连锁上只能发动 1 次」也算这一次，所以同一条连锁上
另一张不能再用，处理完之后可以。结果是（自己的基本分，双方的魔法陷阱） -/
theorem puzzle550_set_rules :
    let s := fun (l : List SetCard) => State.setup { lp := 2500, spellTraps := unendingNightmare.toSet :: l }
      { spellTraps := [faceUp gravityBind, faceUp messengerOfPeace] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, [t.me.spellTraps.map (·.card.name), t.opp.spellTraps.map (·.card.name)]);
    let hit := fun i x => Action.activateField i 0 (some x) [];
    let more := [faceUp unendingNightmare, mysticalSpaceTyphoon.toSet];
    [see (s []) [hit 0 (.spellTrap .opp 0), .pass, .pass, hit 0 (.spellTrap .opp 0), .pass, .pass],
      see (s []) [hit 0 (.spellTrap .mine 0)], see (s more) [hit 0 (.spellTrap .mine 0), .pass, .pass],
      see (s more) [hit 0 (.spellTrap .opp 0), .pass, hit 0 (.spellTrap .opp 1)],
      see (s more) [hit 0 (.spellTrap .opp 0), .pass, .pass, hit 0 (.spellTrap .opp 0), .pass, .pass]] =
    [some (500, [["长眠不醒的噩梦"], []]), none, some (1500, [["旋风", "长眠不醒的噩梦"], ["超重力网", "和平使者"]]), none, some (500,
      [["长眠不醒的噩梦", "旋风", "长眠不醒的噩梦"], []])] := by decide +kernel

end YuGiOh.Puzzles
