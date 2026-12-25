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

end YuGiOh.Puzzles
