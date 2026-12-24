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

end YuGiOh.Puzzles
