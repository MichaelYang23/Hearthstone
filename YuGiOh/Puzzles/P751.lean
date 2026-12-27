import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 751～775

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 751：阿不思的落胤

自己手卡有阿不思的落胤（攻 1800；召唤·特殊召唤的场合，丢弃 1 张手卡，包含这张卡的自己·对方场上的怪兽作为融合素材，融合召唤；不能用自己场上的其他怪兽）和电光侠，场上有巨斧袭击者（攻 1700），
额外卡组有烙印龙 白界龙（攻 2500，素材是「阿不思的落胤」和光·暗属性怪兽；融合召唤的场合，自己的手卡·场上·墓地的怪兽作为融合素材除外，把 1 只 8 星以下的融合怪兽融合召唤）和幽冥女郎（攻 2500）；
对手场上有青眼白龙，基本分 6700。

丢弃电光侠，用对手的青眼白龙融合召唤白界龙；白界龙再把墓地的电光侠和阿不思的落胤除外，融合召唤幽冥女郎：2500 + 2500 + 1700。 -/

def puzzle751 (lp : Nat) : State :=
  State.setup
    { hand := [fallenOfAlbaz, elementalHEROSparkman], monsters := [axeRaider.toMonster],
      extra := [albionTheBrandedDragon, elementalHEROEscuridao] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle751_line :
    (puzzle751 6700).isLethal [.summon 0 [], .trigger 0 none [0], .pass, .pass,
      .choose (some (.fusion 0 [] [1] false .main [0])), .trigger 0 none, .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main [1, 7])), .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle751_wins : (puzzle751 6700).Wins := by win_search

theorem puzzle751_lp6701 : ¬ (puzzle751 6701).Wins := by no_win_search

/-- 阿不思的落胤：丢弃 1 张手卡作为代价，用对方场上表侧表示的怪兽和它自己融合召唤；没有手卡、对方的怪兽不能作素材、对方的怪兽是里侧表示的话不能发动；
不能用自己场上的其他怪兽，哪怕只有它能凑齐素材；特殊召唤成功也能发动（对方攻击宣言时发动活死人的呼声也行），伤害步骤不能；1 回合 1 次。结果是（自己的手卡、怪兽、对方的怪兽、自己的墓地、对方的墓地） -/
theorem puzzle751_rules :
    let s := fun (h m : List Card) (t : List SetCard) (g : List Card) (o : List Monster) => State.setup
      { hand := h, monsters := m.map (·.toMonster), spellTraps := t, grave := g,
        extra := [albionTheBrandedDragon, albionTheBrandedDragon] } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map fun l =>
        l.map (·.name);
    let z := fallenOfAlbaz; let w := blueEyesWhiteDragon.toMonster; let n := Action.summon 0 [];
    let c := fun i => [Action.trigger 0 none [i], .pass, .pass]; let x := axeRaider.toMonster;
    let f := fun fs xs => [Action.choose (some (.fusion 0 [] fs false .main xs))];
    let y := battleOx.toMonster; let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0)];
    let r := some (Target.grave .mine 0); let q := callOfTheHaunted.toSet;
    [see (s [z, haniwa, hyo] [] [] [] [w]) (n :: c 1 ++ f [0] [0]),
      see (s [z] [] [] [] [w]) [n, .trigger 0 none [0]], see (s [z, haniwa] [] [] [] [x]) [n, .trigger 0 none [0]],
      see (s [z, haniwa] [] [] [] [blueEyesWhiteDragon.toMonster .faceDown]) [n, .trigger 0 none [0]],
      see (s [z, haniwa] [happyLover] [] [] [x]) [n, .trigger 0 none [0]],
      see (s [z, haniwa] [happyLover] [] [] [w]) (n :: c 0 ++ f [0, 1] []),
      see (s [z, haniwa] [happyLover] [] [] [w]) (n :: c 0 ++ f [1] [0]),
      see (s [monsterReborn, haniwa, hyo] [] [] [z] [w]) ([.activate 0 r, .pass, .pass] ++ c 0 ++ f [0] [0]),
      see (s [z, monsterReborn, haniwa, hyo] [] [] [z] [w, w]) (n :: c 1 ++ f [0] [0] ++
        [.pass, .pass, .pass, .activate 0 r, .pass, .pass, .trigger 0 none [0]]),
      see (s [haniwa] [armoredZombie] [q] [z] [y, w]) (b ++ [.activateSet 0 r, .pass, .pass] ++ c 0 ++ f [1] [6]),
      see (s [z, haniwa] [assaultWyvern] [] [] [y, w]) (b ++ [.pass, .pass, .pass, .pass, .trigger 0 none [0], .pass,
        .pass, .choose (some (.hand 0 false))]),
      see (s [z, haniwa] [assaultWyvern] [] [] [y, w]) (b ++ [.pass, .pass, .pass, .pass, .trigger 0 none [0], .pass,
        .pass, .choose (some (.hand 0 false)), .trigger 0 none [0]])] =
    [some [["埴轮"], ["烙印龙 白界龙"], [], ["冰", "阿不思的落胤"], ["青眼白龙"]], none, none, none, none, none, some [[], ["幸福恋人",
      "烙印龙 白界龙"], [], ["埴轮", "阿不思的落胤"], ["青眼白龙"]], some [["冰"], ["烙印龙 白界龙"], [], ["死者苏生", "埴轮", "阿不思的落胤"],
      ["青眼白龙"]], none, some [[], ["铠武者僵尸", "烙印龙 白界龙"], ["牛头人"], ["埴轮", "阿不思的落胤"], ["青眼白龙"]], some [["埴轮"],
      ["阿不思的落胤"], ["青眼白龙"], ["强袭翼龙"], ["牛头人"]], none] := by decide +kernel

/-! ## 残局 752：强袭翼龙

自己手卡有青眼白龙，场上有强袭翼龙（攻 1800；战斗破坏对方怪兽时，把这张卡解放，从自己的手卡·墓地把「强袭翼龙」以外的 1 只龙族怪兽特殊召唤）和巨斧袭击者（攻 1700），墓地有真红眼黑龙；
对手场上有牛头人（攻 1700），基本分 4800。

强袭翼龙攻击过了，解放它换成能再攻击的青眼白龙：100 + 3000 + 1700。 -/

def puzzle752 (lp : Nat) : State :=
  State.setup
    { hand := [blueEyesWhiteDragon], monsters := [assaultWyvern.toMonster, axeRaider.toMonster],
      grave := [redEyesBlackDragon] }
    { lp, monsters := [battleOx.toMonster] }

theorem puzzle752_line :
    (puzzle752 4800).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none [0], .pass, .pass, .choose (some (.hand 0 false)), .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle752_wins : (puzzle752 4800).Wins := by win_search

theorem puzzle752_lp4801 : ¬ (puzzle752 4801).Wins := by no_win_search

/-- 强袭翼龙：战斗破坏对方怪兽时把自己解放，从手卡·墓地特殊召唤「强袭翼龙」以外的龙族怪兽；特殊召唤的怪兽可以攻击；没有能特殊召唤的龙族怪兽的话不能发动；同归于尽的话自己不在场上，也不能发动 -/
theorem puzzle752_rules :
    let s := fun (h g : List Card) (o : List Monster) => State.setup
      { hand := h, monsters := [assaultWyvern.toMonster], grave := g } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, [t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave].map fun l =>
        l.map (·.name));
    let a := fun i t => [Action.attack i t, .pass, .pass, .pass, .pass];
    let b := [Action.toBattle, .pass, .pass] ++ a 0 (some 0); let v := [Action.trigger 0 none [0], .pass, .pass];
    let x := battleOx.toMonster; let h := fun i => [Action.choose (some (.hand i false))];
    let g := fun i => [Action.choose (some (.gy i false))]; let w := blueEyesWhiteDragon;
    [see (s [w] [] [x]) (b ++ v ++ h 0), see (s [w] [redEyesBlackDragon] [x]) (b ++ v ++ g 0),
      see (s [w] [] [x]) (b ++ v ++ h 0 ++ a 0 none), see (s [w, haniwa] [] [x]) (b ++ v ++ h 1),
      see (s [w] [assaultWyvern] [x]) (b ++ v ++ g 0), see (s [w] [] [x]) (b ++ v ++ g 0),
      see (s [assaultWyvern, haniwa] [] [x]) (b ++ [.trigger 0 none [0]]),
      see (s [w] [] [battleOx.toMonster .defense]) (b ++ v ++ h 0 ++ a 0 none),
      see (s [w] [] [chosenByTheWorldChalice.toMonster]) (b ++ [.pass]),
      see (s [w] [] [opticlops.toMonster]) (b ++ [.trigger 0 none [0]])] =
    [some (7900, [[], ["青眼白龙"], [], ["强袭翼龙"]]), some (7900, [["青眼白龙"], ["真红眼黑龙"], [], ["强袭翼龙"]]), some (4900,
      [[], ["青眼白龙"], [], ["强袭翼龙"]]), none, none, none, none, some (5000, [[], ["青眼白龙"], [], ["强袭翼龙"]]),
      some (7800, [["青眼白龙"], ["强袭翼龙"], [], []]), none] := by decide +kernel

/-- 流浪佣兵部队：战斗破坏对方怪兽送去墓地时把自己解放，破坏对方场上 1 只里侧守备表示的怪兽；表侧表示的怪兽、自己的怪兽不行 -/
theorem puzzle752_nomadic_rules :
    let s := fun (m o : List Monster) => State.setup { monsters := nomadicForce.toMonster :: m } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map fun l =>
        l.map (·.name);
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let v := fun e i => Action.trigger 0 (some (.monster e i)) [0]; let x := chosenByTheWorldChalice.toMonster;
    let d := giantSoldierOfStone.toMonster .faceDown;
    [see (s [] [x, d]) (b ++ [v .opp 0, .pass, .pass]), see (s [] [x, haniwa.toMonster, d]) (b ++ [v .opp 0]),
      see (s [] [x, haniwa.toMonster, d]) (b ++ [v .opp 1, .pass, .pass]),
      see (s [] [x, giantSoldierOfStone.toMonster .defense]) (b ++ [v .opp 0]), see (s [d] [x, d]) (b ++ [v .mine 0]),
      see (s [] [x, d]) (b ++ [.pass])] =
    [some [[], [], ["流浪佣兵部队"], ["被星杯所选中者", "岩石巨兵"]], none, some [[], ["埴轮"], ["流浪佣兵部队"], ["被星杯所选中者", "岩石巨兵"]],
      none, none, some [["流浪佣兵部队"], ["岩石巨兵"], [], ["被星杯所选中者"]]] := by decide +kernel

/-! ## 残局 753：侵入魔鬼·飞蛾

自己基本分 1500，手卡有侵入魔鬼·飞蛾（6 星，攻 2400；把「侵入魔鬼」怪兽解放上级召唤成功时，支付 1000 基本分，以对方场上最多 2 张卡为对象，回到手卡）和昼夜的大火灾（800 伤害），
场上有侵入魔鬼万能态和巨斧袭击者（攻 1700）；对手场上有青眼白龙和盖放的反射镜力，基本分 4900。

解放万能态，青眼白龙和反射镜力都回到手卡：800 + 2400 + 1700。 -/

def puzzle753 (lp : Nat) : State :=
  State.setup
    { lp := 1500, hand := [steelswarmMoth, ookazi], monsters := [steelswarmGenome.toMonster, axeRaider.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle753_line :
    (puzzle753 4900).isLethal [.activate 1 none, .pass, .pass, .summon 0 [0],
      .trigger 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle753_wins : (puzzle753 4900).Wins := by win_search

theorem puzzle753_lp4901 : ¬ (puzzle753 4901).Wins := by no_win_search

/-- 侵入魔鬼·飞蛾：解放「侵入魔鬼」怪兽上级召唤成功的话，支付 1000 基本分，对方场上的 1～2 张卡回到手卡；不能选 3 张、不能选自己的卡、不能一张也不选；
解放的不是「侵入魔鬼」怪兽、基本分不够、特殊召唤都不行；基本分正好 1000 也能支付，但是马上就输了 -/
theorem puzzle753_rules :
    let s := fun (lp : Nat) (h m g : List Card) (o : List Card) (t : List SetCard) => State.setup
      { lp, hand := h, monsters := m.map (·.toMonster), grave := g, spellTraps := [jarOfGreed.toSet] }
      { monsters := o.map (·.toMonster), spellTraps := t };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.me.monsters.length], [t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.opp.hand,
        t.me.grave].map fun l => l.map (·.name));
    let x := steelswarmMoth; let g := steelswarmGenome; let w := blueEyesWhiteDragon; let q := mirrorForce.toSet;
    let n := fun i => Action.summon 0 [i]; let m := fun i => ({ side := .opp, monster := true, idx := i } : Spot);
    let k := fun e i => ({ side := e, monster := false, idx := i } : Spot);
    let v := fun l => [Action.trigger 0 (some (.cards l)), .pass, .pass];
    [see (s 1500 [x] [g] [] [w] [q]) (n 0 :: v [m 0, k .opp 0]), see (s 1500 [x] [g] [] [w] [q]) (n 0 :: v [k .opp 0]),
      see (s 1500 [x] [g] [] [w, haniwa] [q]) (n 0 :: v [m 0, m 1, k .opp 0]),
      see (s 1500 [x] [g] [] [w] [q]) (n 0 :: v [m 0, k .mine 0]), see (s 1500 [x] [g] [] [w] [q]) (n 0 :: v []),
      see (s 1500 [x] [axeRaider, g] [] [w] [q]) (n 0 :: v [m 0]), see (s 900 [x] [g] [] [w] [q]) (n 0 :: v [m 0]),
      see (s 1000 [x] [g] [] [w] [q]) [n 0, .trigger 0 (some (.cards [m 0]))],
      see (s 1500 [monsterReborn] [g] [x] [w] [q]) ([.activate 0 (some (.grave .mine 0)), .pass, .pass] ++ v [m 0])] =
    [some ([500, 1], [[], [], ["神圣防护罩 -反射镜力-", "青眼白龙"], ["侵入魔鬼万能态"]]), some ([500, 1], [["青眼白龙"], [],
      ["神圣防护罩 -反射镜力-"], ["侵入魔鬼万能态"]]), none, none, none, none, none, some ([0, 1], [["青眼白龙"], ["神圣防护罩 -反射镜力-"],
      [], ["侵入魔鬼万能态"]]), none] := by decide +kernel

/-- 侵入魔鬼·螳镰：对象可以是刚刚解放的那只怪兽；解放的不是「侵入魔鬼」怪兽、对象不是「侵入魔鬼」怪兽不行；
解放侵入魔鬼的呼唤者的话，两个诱发效果一起发动，或者放弃螳镰的效果（不支付基本分） -/
theorem puzzle753_mantis_rules :
    let s := fun (h m g d : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, deck := d } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, [t.me.monsters.map (·.toCard), t.me.grave, t.me.deck].map fun l => l.map (·.name));
    let x := steelswarmMantis; let g := steelswarmGenome; let c := steelswarmCaller; let e := .grave .mine 0;
    let n := Action.summon 0 [0]; let v := fun i t => Action.trigger i (some t); let p := [Action.pass, .pass];
    let d := [haniwa, steelswarmGenome]; let k := Action.choose (some (.deck 1 false));
    [see (s [x] [g] [axeRaider] d) ([n, v 0 (.grave .mine 1)] ++ p), see (s [x] [g] [axeRaider] d) [n, v 0 e],
      see (s [x] [axeRaider] [g] d) [n, v 0 e], see (s [x] [c] [] d) ([n, .trigger 0 none, v 0 e] ++ p ++ [k]),
      see (s [x] [c] [] d) ([n, .trigger 0 none, .pass] ++ p ++ [k]),
      see (s [x] [g] [] d) [n, .trigger 0 none]] =
    [some (7000, [["侵入魔鬼·螳镰", "侵入魔鬼万能态"], ["巨斧袭击者"], ["埴轮", "侵入魔鬼万能态"]]), none, none, some (7000,
      [["侵入魔鬼·螳镰", "侵入魔鬼的呼唤者", "侵入魔鬼万能态"], [], ["埴轮"]]), some (8000, [["侵入魔鬼·螳镰", "侵入魔鬼万能态"], ["侵入魔鬼的呼唤者"],
      ["埴轮"]]), none] := by decide +kernel

/-! ## 残局 754：红莲恐龙

自己手卡有猎人龙（攻 1700），场上有铠武者僵尸和龙僵尸（都是 3 星），额外卡组有红莲恐龙（攻 2000；战斗破坏对方怪兽送去墓地时，取除 1 个超量素材，给与对方 1000 伤害）；
对手场上有双生精灵（攻 1900），基本分 2800。

100 + 1000 + 1700。 -/

def puzzle754 (lp : Nat) : State :=
  State.setup
    { hand := [hunterDragon], monsters := [armoredZombie.toMonster, dragonZombie.toMonster], extra := [grenosaurus] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle754_line :
    (puzzle754 2800).isLethal [.summon 0 [], .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass, .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none [0], .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle754_wins : (puzzle754 2800).Wins := by win_search

theorem puzzle754_lp2801 : ¬ (puzzle754 2801).Wins := by no_win_search

/-- 红莲恐龙：取除 1 个超量素材（选哪一个都行）作为代价，给与 1000 伤害；没有素材、不取除、取除 2 个都不行；同归于尽的话不能发动；对方的怪兽是守备表示、里侧表示也算战斗破坏 -/
theorem puzzle754_rules :
    let s := fun (l : List Card) (o : List Monster) => State.setup
      { monsters := [{ grenosaurus.toMonster with xyzMats := l.map (·, false) }] } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, [t.me.monsters.flatMap fun m => m.xyzMats.map (·.1), t.me.grave, t.opp.grave].map fun l =>
        l.map (·.name));
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let v := fun l => [Action.trigger 0 none l, .pass, .pass]; let x := geminiElf.toMonster;
    let m := [armoredZombie, dragonZombie];
    [see (s m [x]) (b ++ v [0]), see (s m [x]) (b ++ v [1]), see (s [] [x]) (b ++ v [0]), see (s m [x]) (b ++ v []),
      see (s m [x]) (b ++ v [0, 1]), see (s m [x]) (b ++ [.pass]),
      see (s m [darkBlade.toMonster .defense]) (b ++ v [0]), see (s m [leotron.toMonster]) (b ++ v [0]),
      see (s m [haniwa.toMonster .faceDown]) (b ++ v [0])] =
    [some (6900, [["龙僵尸"], ["铠武者僵尸"], ["双生精灵"]]), some (6900, [["铠武者僵尸"], ["龙僵尸"], ["双生精灵"]]), none, none, none,
      some (7900, [["铠武者僵尸", "龙僵尸"], [], ["双生精灵"]]), some (7000, [["龙僵尸"], ["铠武者僵尸"], ["暗魔界的战士 暗黑之剑"]]), none,
      some (7000, [["龙僵尸"], ["铠武者僵尸"], ["埴轮"]])] := by decide +kernel

/-- 暗黑骑士 珀耳修斯：攻击力按自己墓地的暗属性怪兽数量上升 100；战斗破坏对方怪兽的话，把墓地 1 只暗属性怪兽除外，抽 1 张，除外之后攻击力马上下降；别的属性不行，没有卡组也不能发动 -/
theorem puzzle754_parshath_rules :
    let s := fun (m g d : List Card) => State.setup
      { monsters := m.map (·.toMonster), grave := g, deck := d } { monsters := [battleOx.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.atksOf .mine ++ [t.opp.lp], [t.me.hand, t.me.grave, t.me.banished].map fun l => l.map (·.name));
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let v := fun i => [Action.trigger 0 none [i], .pass, .pass]; let x := darknightParshath;
    [see (s [x] [clownZombie, haniwa, dragonZombie] [ookazi]) (b ++ v 0),
      see (s [x] [clownZombie, haniwa, dragonZombie] [ookazi]) (b ++ v 2),
      see (s [x] [clownZombie, haniwa, dragonZombie] [ookazi]) (b ++ v 1), see (s [x] [haniwa] [ookazi]) (b ++ v 0),
      see (s [x] [clownZombie] []) (b ++ v 0), see (s [x] [clownZombie] [ookazi]) (b ++ [.pass])] =
    [some ([2000, 7600], [["昼夜的大火灾"], ["埴轮", "龙僵尸"], ["杀人小丑僵尸"]]), some ([2000, 7600], [["昼夜的大火灾"], ["杀人小丑僵尸",
      "埴轮"], ["龙僵尸"]]), none, none, none, some ([2000, 7700], [[], ["杀人小丑僵尸"], []])] := by decide +kernel

/-- 战斗破坏对方怪兽时发动的检索：娱乐伙伴 俊侍狮虎检索 5 星以上的灵摆怪兽，娱乐伙伴 士兵虎检索「娱乐伙伴」灵摆怪兽，没有能加入手卡的怪兽就不能发动；
水精鳞-深渊象鼻鱼兵丢弃手卡 1 只水属性怪兽，从卡组把 1 只「水精鳞」怪兽（同名卡也可以）守备表示特殊召唤 -/
theorem puzzle754_search_rules :
    let s := fun (h : List Card) (m : Card) (d : List Card) => State.setup
      { hand := h, monsters := [m.toMonster], deck := d } { monsters := [giantSoldierOfStone.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave].map fun l => l.map (·.name));
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let v := fun c i => [Action.trigger 0 none c, .pass, .pass, .choose (some (.deck i false))];
    let u := fun c i => [Action.trigger 0 none c, .pass, .pass, .choose (some (.deck i true))];
    let q : Card :=
      { name := "娱乐伙伴 妙想魔女", series := ["Performapal"],
        kind := .monster { level := 3, atk := 800, dfn := 800, race := .spellcaster, attr := .dark, scale := some 4 } };
    let z := [haniwa, flashKnight, fireOpalHead, q, performapalFriendonkey];
    let x := performapalHandsamuraiger; let y := performapalSalutiger; let n := mermailAbyssnose;
    let w := [axeRaider, mermailAbysspike, mermailAbyssnose, atlanteanPikeman];
    [see (s [] x z) (b ++ v [] 2), see (s [] x z) (b ++ v [] 1),
      see (s [] x [haniwa, flashKnight]) (b ++ [.trigger 0 none]),
      see (s [] y z) (b ++ v [] 3), see (s [] y z) (b ++ v [] 1), see (s [] y z) (b ++ v [] 4),
      see (s [haniwa, atlanteanPikeman] n w) (b ++ u [1] 1), see (s [haniwa, atlanteanPikeman] n w) (b ++ u [1] 2),
      see (s [haniwa, atlanteanPikeman] n w) (b ++ u [1] 3), see (s [haniwa, atlanteanPikeman] n w) (b ++ u [0] 1),
      see (s [haniwa] n w) (b ++ [.trigger 0 none [0]])] =
    [some (8000, [["火蛋白石头龙头领"], ["娱乐伙伴 俊侍狮虎"], ["埴轮", "闪光之骑士", "娱乐伙伴 妙想魔女", "娱乐伙伴 助手驴"], []]), none, none,
      some (8000, [["娱乐伙伴 妙想魔女"], ["娱乐伙伴 士兵虎"], ["埴轮", "闪光之骑士", "火蛋白石头龙头领", "娱乐伙伴 助手驴"], []]), none, none,
      some (8000, [["埴轮"], ["水精鳞-深渊象鼻鱼兵", "水精鳞-深渊雀鳝兵"], ["巨斧袭击者", "水精鳞-深渊象鼻鱼兵", "海皇的长枪兵"], ["海皇的长枪兵"]]),
      some (8000, [["埴轮"], ["水精鳞-深渊象鼻鱼兵", "水精鳞-深渊象鼻鱼兵"], ["巨斧袭击者", "水精鳞-深渊雀鳝兵", "海皇的长枪兵"], ["海皇的长枪兵"]]), none,
      none, none] := by decide +kernel

/-! ## 残局 755：永火死灵师

自己手卡有永火死灵师（召唤的场合变成守备表示；1 回合 1 次，自己没有手卡的场合，以「永火死灵师」以外的自己墓地 1 只「永火」怪兽为对象，特殊召唤）和愚蠢的埋葬，
卡组有永火弓手（6 星，攻 2000；自己没有手卡的场合可以直接攻击）、永火兽和青眼白龙；对手场上有大地之骑士 盖亚骑士（攻 2600），基本分 2000。

先发动愚蠢的埋葬把永火弓手送去墓地，手卡用完才能复活它，再直接攻击。 -/

def puzzle755 (lp : Nat) : State :=
  State.setup
    { hand := [infernityNecromancer, foolishBurial], deck := [infernityArcher, infernityBeast, blueEyesWhiteDragon] }
    { lp, monsters := [gaiaKnightTheForceOfEarth.toMonster] }

theorem puzzle755_line :
    (puzzle755 2000).isLethal [.activate 1 none, .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [],
      .trigger 0 none, .pass, .pass, .ignite 0 [] (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle755_wins : (puzzle755 2000).Wins := by win_search

theorem puzzle755_lp2001 : ¬ (puzzle755 2001).Wins := by no_win_search

/-- 永火死灵师：召唤的话变成守备表示（必发），放在场上的不变；自己有手卡的话不能发动复活的效果；不能复活同名怪兽和「永火」以外的怪兽；1 回合 1 次；复活的永火弓手能直接攻击 -/
theorem puzzle755_rules :
    let s := fun (h m g : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g } { monsters := [gaiaKnightTheForceOfEarth.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.opp.lp], [t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name),
        t.me.monsters.map (·.pos));
    let x := infernityNecromancer; let a := infernityArcher; let p := [Action.pass, .pass];
    let i := fun k => [Action.ignite 0 [] (some (.grave .mine k)), .pass, .pass];
    let n := [Action.summon 0 [], .trigger 0 none] ++ p; let b := [Action.toBattle, .pass, .pass];
    [see (s [x] [] [a]) (n ++ i 0), see (s [x] [] [a]) (n ++ i 0 ++ b ++ [.attack 1 none] ++ p ++ p),
      see (s [x, haniwa] [] [a]) (n ++ i 0), see (s [] [x] [a]) (i 0), see (s [] [x] [a, a]) (i 0 ++ i 0),
      see (s [] [x] [x, axeRaider]) (i 0), see (s [] [x] [x, axeRaider]) (i 1)] =
    [some ([8000], [["永火死灵师", "永火弓手"], []], [.defense, .attack]), some ([6000], [["永火死灵师", "永火弓手"], []],
      [.defense, .attack]), none, some ([8000], [["永火死灵师", "永火弓手"], []], [.attack, .attack]), none, none,
      none] := by decide +kernel

/-- 永火骑士：在场上被战斗或效果破坏（里侧表示的也算）送去墓地时，丢弃 2 张手卡从墓地特殊召唤；丢弃的数量不对、手卡不够都不行 -/
theorem puzzle755_knight_rules :
    let s := fun (h g : List Card) (m : List Monster) (o : Card) => State.setup
      { hand := h, monsters := m, grave := g, spellTraps := [raigekiBreak.toSet] } { monsters := [o.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name));
    let x := infernityKnight.toMonster;
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let v := fun l => [Action.trigger 0 none l, .pass, .pass]; let c := warriorOfZera;
    let r := [Action.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass];
    [see (s [haniwa, hyo] [] [x] c) (b ++ v [0, 1]), see (s [haniwa, hyo, petitDragon] [] [x] c) (b ++ v [0, 2]),
      see (s [haniwa] [] [x] c) (b ++ v [0]), see (s [haniwa, hyo] [] [x] c) (b ++ v [0]),
      see (s [haniwa, hyo] [] [x] c) (b ++ [.pass]), see (s [petitDragon, haniwa, hyo] [] [x] c) (r ++ v [0, 1]),
      see (s [haniwa, hyo] [] [infernityKnight.toMonster .faceDown] c) (r ++ v [0]),
      see (s [petitDragon, haniwa, hyo] [] [infernityKnight.toMonster .faceDown] c) (r ++ v [0, 1])] =
    [some ([7800, 8000], [[], ["永火骑士"], ["埴轮", "冰"]]), some ([7800, 8000], [["冰"], ["永火骑士"], ["埴轮", "小龙"]]),
      none, none, some ([7800, 8000], [["埴轮", "冰"], [], ["永火骑士"]]), some ([8000, 8000], [[], ["永火骑士"], ["小龙",
      "雷破", "埴轮", "冰"]]), none, some ([8000, 8000], [[], ["永火骑士"], ["小龙", "雷破", "埴轮", "冰"]])] := by decide +kernel

/-! ## 残局 756：超级量子战士 绿光层

自己手卡有超级量子战士 绿光层（攻 1600；召唤·特殊召唤成功时，从手卡把 1 只「超级量子」怪兽特殊召唤；送去墓地的场合，把手卡 1 张「超级量子」卡丢弃，抽 1 张）
和超级量子战士 蓝光层（攻 1200；召唤·特殊召唤成功时检索「超级量子」怪兽），场上有质量加速器（解放 1 只怪兽，给与对方 400 伤害），卡组最上面是昼夜的大火灾，下面有绿光层和埴轮；对手场上没有卡，基本分 4400。

攻击完了再用质量加速器解放绿光层，丢弃检索到的那张绿光层，抽到昼夜的大火灾：1600 + 1200 + 400 + 800 + 400。 -/

def puzzle756 (lp : Nat) : State :=
  State.setup
    { hand := [superQuantumGreenLayer, superQuantumBlueLayer], spellTraps := [faceUp massDriver],
      deck := [ookazi, superQuantumGreenLayer, haniwa] }
    { lp }

theorem puzzle756_line :
    (puzzle756 4400).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)), .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .toMain2,
      .activateField 0 0 none [0], .pass, .pass, .trigger 0 none [0], .pass, .pass, .activate 0 none, .pass,
      .pass, .activateField 0 0 none [0], .pass, .pass] = true := by decide +kernel

theorem puzzle756_wins : (puzzle756 4400).Wins := by win_search

theorem puzzle756_lp4401 : ¬ (puzzle756 4401).Wins := by no_win_search

/-- 超级量子战士 绿光层：召唤·特殊召唤成功时从手卡特殊召唤「超级量子」怪兽；送去墓地的场合（从卡组也算）丢弃 1 张「超级量子」卡抽 1 张，丢弃别的卡不行；两个效果都是这个卡名 1 回合 1 次。
结果是对方的基本分和自己的手卡、怪兽、墓地、卡组 -/
theorem puzzle756_rules :
    let s := fun (h m g : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, spellTraps := [faceUp massDriver],
        deck := [ookazi, superQuantumGreenLayer, haniwa, hyo] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.deck].map fun l => l.map (·.name));
    let x := superQuantumGreenLayer; let y := superQuantumBlueLayer; let p := [Action.pass, .pass];
    let n := [Action.summon 0 [], .trigger 0 none] ++ p; let h := fun i => [Action.choose (some (.hand i false))];
    let q := fun i => [Action.activateField 0 0 none [i]] ++ p; let v := fun i => [Action.trigger 0 none [i]] ++ p;
    [see (s [x, axeRaider, y] [] []) (n ++ h 1 ++ [.pass, .pass, .pass]), see (s [x, axeRaider, y] [] []) (n ++ h 0),
      see (s [x, axeRaider] [] []) [.summon 0 [], .trigger 0 none], see (s [haniwa, y] [x] []) (q 0 ++ v 1),
      see (s [haniwa, y] [x] []) (q 0 ++ v 0), see (s [y, x] [x, x] []) (q 0 ++ v 0 ++ q 0 ++ v 0),
      see (s [foolishBurial, y] [] []) ([.activate 0 none] ++ p ++ [.choose (some (.deck 1 false))] ++ v 0),
      see (s [monsterReborn, x] [] [x]) ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none] ++ p ++ h 0 ++
        [.trigger 0 none]),
      see (s [monsterReborn, x] [] [x]) ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none] ++ p ++ h 0)] =
    [some (8000, [["巨斧袭击者"], ["超级量子战士 绿光层", "超级量子战士 蓝光层"], [], ["昼夜的大火灾", "超级量子战士 绿光层", "埴轮", "冰"]]), none,
      none, some (7600, [["埴轮", "昼夜的大火灾"], [], ["超级量子战士 绿光层", "超级量子战士 蓝光层"], ["超级量子战士 绿光层", "埴轮", "冰"]]), none,
      none, some (8000, [["昼夜的大火灾"], [], ["超级量子战士 绿光层", "愚蠢的埋葬", "超级量子战士 蓝光层"], ["埴轮", "冰"]]), none, some (8000,
      [[], ["超级量子战士 绿光层", "超级量子战士 绿光层"], ["死者苏生"], ["昼夜的大火灾", "超级量子战士 绿光层", "埴轮", "冰"]])] := by decide +kernel

/-- 哥布林德伯格：特殊召唤 4 星以下的怪兽，再让自己变成守备表示，所以这个回合不能攻击；手卡没有能特殊召唤的怪兽不能发动；不发动的话不变；发动之后自己被落穴破坏了，怪兽还是特殊召唤 -/
theorem puzzle756_goblindbergh_rules :
    let s := fun (h : List Card) (t : List SetCard) => State.setup { hand := goblindbergh :: h } { spellTraps := t };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.me.monsters.map (·.pos));
    let p := [Action.pass, .pass]; let n := [Action.summon 0 [], .trigger 0 none];
    let h := fun i => [Action.choose (some (.hand i false))];
    [see (s [axeRaider, frostosaurus] []) (n ++ p ++ h 0), see (s [axeRaider, frostosaurus] []) (n ++ p ++ h 1),
      see (s [frostosaurus] []) n, see (s [axeRaider] []) [.summon 0 [], .pass, .pass, .pass],
      see (s [axeRaider] [trapHole.toSet]) (n ++ [.activateSet 0 none] ++ p ++ h 0),
      see (s [axeRaider] []) (n ++ p ++ h 0 ++ [.toBattle] ++ p ++ [.attack 0 none])] =
    [some ([["冰霜腕龙"], ["哥布林德伯格", "巨斧袭击者"], []], [.defense, .attack]), none, none, some ([["巨斧袭击者"], ["哥布林德伯格"],
      []], [.attack]), some ([[], ["巨斧袭击者"], ["哥布林德伯格"]], [.attack]), none] := by decide +kernel

/-- 召唤成功时发动的检索。次世代水精灵：从卡组把 1 只水属性怪兽送去墓地作为代价，检索次世代控制员，卡组里两样都要有；次世代节能员：检索 3 星的「次世代」效果怪兽，通常怪兽、4 星的不行；
人鱼鲨：检索 3～5 星的鱼族怪兽；里风之精灵：检索反转怪兽，进化虫·兔鳄有反转时的效果，但不是反转怪兽；千手神：检索仪式怪兽 -/
theorem puzzle756_search_rules :
    let s := fun (c : Card) (d : List Card) => State.setup { hand := [c], deck := d } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave, t.me.deck].map fun l => l.map (·.name);
    let u := fun c i => [Action.summon 0 [], .trigger 0 none c, .pass, .pass, .choose (some (.deck i false))];
    let v := fun c => [Action.summon 0 [], .trigger 0 none c];
    let g := [haniwa, genexController, atlanteanPikeman, genexDoctor, genexNeutron]; let x := genexUndine;
    let f := [whiteDolphin, greatWhite, atlanteanPikeman, terrorkingSalmon, amphibianBeast];
    let e := [evoltileLagosucho, haneHane, haniwa]; let r := [chakra, haniwa];
    [see (s x g) (u [11] 1), see (s x g) (v [3]), see (s x [haniwa, genexController]) (v [3]),
      see (s x [haniwa, atlanteanPikeman]) (v [7]), see (s x g) (v []), see (s genexPowerPlanner g) (u [] 3),
      see (s genexPowerPlanner g) (u [] 1), see (s genexPowerPlanner g) (u [] 4), see (s mermaidShark f) (u [] 1),
      see (s mermaidShark f) (u [] 3), see (s mermaidShark f) (u [] 0), see (s mermaidShark f) (u [] 2),
      see (s mermaidShark f) (u [] 4), see (s spiritOfTheFallWind e) (u [] 1), see (s spiritOfTheFallWind e) (u [] 0),
      see (s senjuOfTheThousandHands r) (u [] 0), see (s senjuOfTheThousandHands r) (u [] 1)] =
    [some [["次世代控制员"], ["海皇的长枪兵"], ["埴轮", "次世代博士", "次世代中子人"]], none, none, none, none, some [["次世代博士"], [],
      ["埴轮", "次世代控制员", "海皇的长枪兵", "次世代中子人"]], none, none, some [["大白鲨"], [], ["白海豚", "海皇的长枪兵", "灭绝国王鲑", "半鱼兽"]],
      some [["灭绝国王鲑"], [], ["白海豚", "大白鲨", "海皇的长枪兵", "半鱼兽"]], none, none, none, some [["哈尼哈尼"], [], ["进化虫·兔鳄",
      "埴轮"]], none, some [["查克拉"], [], ["埴轮"]], none] := by decide +kernel

/-- 暗黑腕龙：以场上 1 只怪兽为对象，变成表侧守备表示；里侧守备表示的翻开，已经是表侧守备表示的不行；自己的怪兽、它自己也可以 -/
theorem puzzle756_brachios_rules :
    let s := fun (m o : List Monster) => State.setup { hand := [blackBrachios], monsters := m } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters.map (·.pos), t.opp.monsters.map (·.pos));
    let v := fun e i => [Action.summon 0 [], .trigger 0 (some (.monster e i)), .pass, .pass];
    let x := leotron.toMonster; let d := haneHane.toMonster .faceDown; let f := haniwa.toMonster .defense;
    [see (s [] [x]) (v .opp 0), see (s [] [d]) (v .opp 0), see (s [] [f, x]) (v .opp 0), see (s [f] [x]) (v .mine 0),
      see (s [f] [x]) (v .mine 1), see (s [x] [x]) (v .mine 0),
      see (s [] [x]) (v .opp 0 ++ [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass])] =
    [some ([.attack], [.defense]), some ([.attack], [.defense]), none, none, some ([.defense, .defense],
      [.attack]), some ([.defense, .attack], [.attack]), some ([.attack], [])] := by decide +kernel

/-- 伊奘波：召唤·反转时丢弃 1 张手卡，把自己墓地 1 只灵魂怪兽加入手卡；刚丢弃的灵魂怪兽也能选，但是支付之前墓地里就要有灵魂怪兽；不能特殊召唤 -/
theorem puzzle756_izanami_rules :
    let s := fun (h : List Card) (m : List Monster) (g : List Card) => State.setup
      { hand := h, monsters := m, grave := g } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let x := izanami; let g := [axeRaider, yaksha]; let n := Action.summon 0 [];
    let v := fun i c => [Action.trigger 0 (some (.grave .mine i)) c, .pass, .pass];
    [see (s [x, haniwa, hyo] [] g) (n :: v 1 [1]), see (s [x, haniwa] [] g) (n :: v 0 [0]),
      see (s [x, haniwa] [] [axeRaider]) (n :: v 0 [0]), see (s [x] [] g) (n :: v 1 []),
      see (s [x, asuraPriest] [] [axeRaider]) (n :: v 1 [0]), see (s [x, asuraPriest] [] g) (n :: v 2 [0]),
      see (s [haniwa] [x.toMonster .faceDown] g) (.changePosition 0 :: v 1 [0]),
      see (s [x, haniwa, monsterReborn] [] [x]) [.activate 2 (some (.grave .mine 0))]] =
    [some [["埴轮", "夜叉"], ["伊奘波"], ["巨斧袭击者", "冰"]], none, none, none, none, some [["阿修罗"], ["伊奘波"], ["巨斧袭击者",
      "夜叉"]], some [["夜叉"], ["伊奘波"], ["巨斧袭击者", "埴轮"]], none] := by decide +kernel

/-- 相爱之彗星兰伞：丢弃 1 张手卡，把自己墓地 1 只 4 星以下的怪兽守备表示特殊召唤，效果无效（加农炮兵发动了也没有伤害）；刚丢弃的怪兽也能选，但是支付之前墓地里就要有能选的怪兽；
之后这个回合只能从额外卡组特殊召唤同调怪兽，不发动的话没有这个限制 -/
theorem puzzle756_angraecum_rules :
    let s := fun (h m g : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, extra := [armadesKeeperOfBoundaries, grenosaurus] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name),
        [t.me.monsters.map (·.pos == .attack), t.me.monsters.map (·.muted)]);
    let x := angraecumUmbrella; let n := Action.summon 0 []; let p := [Action.pass, .pass];
    let v := fun i c => [Action.trigger 0 (some (.grave .mine i)) c] ++ p;
    let e := fun k l => Action.extraSummon k l false .main;
    [see (s [x, haniwa] [] [cannonSoldier]) (n :: v 0 [0]), see (s [x, haniwa] [] [cannonSoldier]) (n :: v 1 [0]),
      see (s [x, haniwa] [] []) (n :: v 0 [0]), see (s [x] [] [cannonSoldier]) (n :: v 0 []),
      see (s [x, haniwa] [] [frostosaurus]) (n :: v 0 [0]),
      see (s [x, haniwa] [] [cannonSoldier]) (n :: v 0 [0] ++ [.ignite 1 [1] none] ++ p),
      see (s [x, haniwa] [] [cannonSoldier]) (n :: v 1 [0] ++ [e 0 [0, 1]]),
      see (s [x, haniwa] [hyo] [cannonSoldier]) (n :: v 0 [0] ++ [e 1 [0, 1]]),
      see (s [x, haniwa] [hyo] [cannonSoldier]) (n :: p ++ [.pass, e 1 [0, 1]])] =
    [some ([[], ["相爱之彗星兰伞", "加农炮兵"], ["埴轮"]], [[true, false], [false, true]]), some ([[], ["相爱之彗星兰伞", "埴轮"],
      ["加农炮兵"]], [[true, false], [false, true]]), none, none, none, some ([[], ["相爱之彗星兰伞"], ["埴轮", "加农炮兵"]],
      [[true], [false]]), some ([[], ["幻层守护者 阿玛迪斯"], ["加农炮兵", "相爱之彗星兰伞", "埴轮"]], [[true], [false]]), none,
      some ([["埴轮"], ["红莲恐龙"], ["加农炮兵"]], [[true], [false]])] := by decide +kernel

/-- 捕食植物 蜂兰蝎：从手卡把 1 只怪兽送去墓地作为代价，从卡组特殊召唤别的「捕食植物」怪兽；魔法卡不能作代价，卡组里只有同名卡不能发动；
送去墓地的是深渊的暗杀者的话，它从手卡送去墓地的效果发动，回收 1 只别的反转怪兽 -/
theorem puzzle756_predaplant_rules :
    let s := fun (h d : List Card) => State.setup { hand := h, deck := d, grave := [haneHane] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let x := predaplantOphrysScorpio; let p := [Action.pass, .pass]; let d := [haniwa, x, predaplantCordyceps];
    let v := fun c => [Action.summon 0 [], .trigger 0 none c] ++ p;
    let k := fun i => [Action.choose (some (.deck i false))];
    [see (s [x, hinotama, haniwa] d) (v [6] ++ k 2), see (s [x, hinotama, haniwa] d) (v [6] ++ k 1),
      see (s [x, hinotama, haniwa] d) (v [2]), see (s [x, hinotama] d) (v [2]), see (s [x, haniwa] [haniwa, x]) (v [2]),
      see (s [x, nightAssailant] d) (v [2] ++ k 2 ++ [.trigger 0 (some (.grave .mine 0))] ++ p),
      see (s [x, nightAssailant] d) (v [2] ++ k 2 ++ [.trigger 0 (some (.grave .mine 1))] ++ p)] =
    [some [["火球"], ["捕食植物 蜂兰蝎", "捕食植物 冬虫夏草"], ["哈尼哈尼", "埴轮"]], none, none, none, none, some [["哈尼哈尼"],
      ["捕食植物 蜂兰蝎", "捕食植物 冬虫夏草"], ["深渊的暗杀者"]], none] := by decide +kernel

/-- 娱乐伙伴 电话长角牛：只有特殊召唤成功的场合才能发动，检索不是灵摆怪兽的「娱乐伙伴」怪兽；通常召唤不行 -/
theorem puzzle756_longphone_rules :
    let q : Card :=
      { name := "娱乐伙伴 妙想魔女", series := ["Performapal"],
        kind := .monster { level := 3, atk := 800, dfn := 800, race := .spellcaster, attr := .dark, scale := some 4 } };
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, deck := [haniwa, q, performapalFriendonkey] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck].map fun l => l.map (·.name);
    let x := performapalLongphoneBull; let p := [Action.pass, .pass];
    let v := fun i => [Action.trigger 0 none] ++ p ++ [.choose (some (.deck i false))];
    let r := [Action.activate 0 (some (.grave .mine 0))] ++ p;
    [see (s [monsterReborn] [x]) (r ++ v 2), see (s [monsterReborn] [x]) (r ++ v 1),
      see (s [monsterReborn] [x]) (r ++ v 0), see (s [x] []) (.summon 0 [] :: v 2),
      see (s [goblindbergh, x] []) ([.summon 0 [], .trigger 0 none] ++ p ++ [.choose (some (.hand 0 false))] ++ v 2)] =
    [some [["娱乐伙伴 助手驴"], ["娱乐伙伴 电话长角牛"], ["埴轮", "娱乐伙伴 妙想魔女"]], none, none, none, some [["娱乐伙伴 助手驴"], ["哥布林德伯格",
      "娱乐伙伴 电话长角牛"], ["埴轮", "娱乐伙伴 妙想魔女"]]] := by decide +kernel

/-! ## 残局 757：薰风的希望 神威

自己手卡有薰风鹫（3 星，攻 1000），场上有里侧表示的薰风的希望 神威（2 星，攻 200；反转：从卡组把 1 只「薰风」调整特殊召唤），卡组有薰风鹏、薰风松鼠和薰风鹰（都是调整），
额外卡组有大薰风飞隼（4 星，攻 1400；同调召唤成功时，场上的「薰风」怪兽的攻击力上升 600）和大薰风天鹰（7 星，攻 2600）；对手场上没有卡，基本分 3600。

特殊召唤 2 星的薰风松鼠，和神威同调成大薰风飞隼，薰风鹫也上升 600：2000 + 1600。 -/

def puzzle757 (lp : Nat) : State :=
  State.setup
    { hand := [gustoCodor], monsters := [kamuiHopeOfGusto.toMonster .faceDown],
      deck := [gustoGulldo, gustoSquirro, gustoEgul], extra := [daigustoFalcos, daigustoEguls] }
    { lp }

theorem puzzle757_line :
    (puzzle757 3600).isLethal [.summon 0 [], .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 1 false)), .extraSummon 0 [0, 2] false, .trigger 0 none, .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle757_wins : (puzzle757 3600).Wins := by win_search

theorem puzzle757_lp3601 : ¬ (puzzle757 3601).Wins := by no_win_search

/-- 反转效果：薰风的希望 神威从卡组特殊召唤「薰风」调整，特殊召唤的怪兽能马上作同调素材；喔喔雏鸡特殊召唤 5 星以上的调整；
进化虫·兔鳄特殊召唤「进化虫」怪兽（同名卡也可以），也可以不发动。结果的最后是自己的怪兽的攻击力 -/
theorem puzzle757_rules :
    let s := fun (h : List Card) (m : Card) (d : List Card) => State.setup
      { hand := h, monsters := [m.toMonster .faceDown], deck := d, extra := [daigustoFalcos] }
      { monsters := [axeRaider.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.deck].map fun l => l.map (·.name), t.atksOf .mine);
    let v := fun i => [Action.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.deck i false))];
    let x := kamuiHopeOfGusto; let y := cheepcheepcheep; let d := [gustoGriffin, gustoSquirro, genexController];
    let e := [genexController, allyMind, frostosaurus]; let z := evoltileLagosucho;
    let w := [evoltilePleuro, haniwa, evoltileLagosucho];
    [see (s [] x d) (v 1), see (s [] x d) (v 0), see (s [] x d) (v 2),
      see (s [] x d) (v 1 ++ [.extraSummon 0 [0, 1] false .main, .trigger 0 none, .pass, .pass]),
      see (s [] y e) (v 1), see (s [] y e) (v 0), see (s [] y e) (v 2), see (s [] z w) (v 0), see (s [] z w) (v 2),
      see (s [] z w) (v 1), see (s [] z w) [.changePosition 0, .pass, .pass, .pass, .toBattle]] =
    [some ([[], ["薰风的希望 神威", "薰风松鼠"], ["薰风狮鹫", "次世代控制员"]], [200, 0]), none, none, some ([[], ["大薰风飞隼"],
      ["薰风狮鹫", "次世代控制员"]], [2000]), some ([[], ["喔喔雏鸡", "盟军·头脑"], ["次世代控制员", "冰霜腕龙"]], [300, 1800]), none,
      none, some ([[], ["进化虫·兔鳄", "进化虫·腹躯龙"], ["埴轮", "进化虫·兔鳄"]], [1200, 200]), some ([[], ["进化虫·兔鳄",
      "进化虫·兔鳄"], ["进化虫·腹躯龙", "埴轮"]], [1200, 1200]), none, some ([[], ["进化虫·兔鳄"], ["进化虫·腹躯龙", "埴轮", "进化虫·兔鳄"]],
      [1200])] := by decide +kernel

/-- 进化龙·依潘龙（密码 69633792）的替身：进化虫·兔鳄把它从卡组送去墓地。

导入不了（用「进化虫」怪兽的效果特殊召唤时攻击力下降），这里只写卡名和数值。 -/
def evolsaurTerias : Card :=
  { name := "进化龙·依潘龙",
    kind := .monster { level := 6, atk := 2400, dfn := 600, race := .dinosaur, attr := .fire },
    series := ["Evolsaur"] }

/-- 进化虫·兔鳄：召唤成功时可以从卡组把 1 只「进化龙」怪兽送去墓地；「进化虫」怪兽不行，卡组里没有「进化龙」怪兽不能发动，特殊召唤成功也不行 -/
theorem puzzle757_dump_rules :
    let s := fun (c : Card) (d : List Card) => State.setup
      { hand := [c, monsterReborn], grave := [evoltileLagosucho], deck := d } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.grave, t.me.deck].map fun l => l.map (·.name);
    let x := evoltileLagosucho; let d := [haniwa, evoltilePleuro, evolsaurTerias]; let p := [Action.pass, .pass];
    let k := fun i => [Action.choose (some (.deck i false))]; let v := [Action.trigger 0 none] ++ p;
    [see (s x d) (.summon 0 [] :: v ++ k 2), see (s x d) (.summon 0 [] :: v ++ k 1),
      see (s x [haniwa, evoltilePleuro]) (.summon 0 [] :: v), see (s x d) [.summon 0 [], .pass, .pass, .pass],
      see (s x d) ([.activate 1 (some (.grave .mine 0))] ++ p ++ v)] =
    [some [["进化虫·兔鳄"], ["进化虫·兔鳄", "进化龙·依潘龙"], ["埴轮", "进化虫·腹躯龙"]], none, none, some [["进化虫·兔鳄"], ["进化虫·兔鳄"],
      ["埴轮", "进化虫·腹躯龙", "进化龙·依潘龙"]], none] := by decide +kernel

/-- 深渊的暗杀者：反转的场合破坏对方场上 1 只怪兽（里侧表示的也可以），不能选自己的怪兽；从手卡送去墓地的场合把自己墓地 1 只别的反转怪兽加入手卡，
同名卡、普通的怪兽、进化虫·兔鳄（不是反转怪兽）不行，从场上送去墓地也不行 -/
theorem puzzle757_assailant_rules :
    let s := fun (h : List Card) (m : List Monster) (g : List Card) (o : List Monster) => State.setup
      { hand := h, monsters := m, grave := g, spellTraps := [raigekiBreak.toSet] } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave, t.opp.monsters.map (·.toCard)].map fun l => l.map (·.name);
    let x := nightAssailant; let w := blueEyesWhiteDragon.toMonster; let y := haniwa.toMonster .faceDown;
    let v := fun e i => [Action.changePosition 0, .trigger 0 (some (.monster e i)), .pass, .pass];
    let r := [Action.activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass];
    let g := fun i => [Action.trigger 0 (some (.grave .mine i)), .pass, .pass]; let c := [haneHane, axeRaider];
    [see (s [] [x.toMonster .faceDown] [] [w, y]) (v .opp 0), see (s [] [x.toMonster .faceDown] [] [w, y]) (v .opp 1),
      see (s [] [x.toMonster .faceDown, hyo.toMonster] [] [w, y]) (v .mine 1),
      see (s [x] [] c [w]) (r ++ g 0), see (s [x] [] c [w]) (r ++ g 1), see (s [x] [] (x :: c) [w]) (r ++ g 0),
      see (s [hyo] [x.toMonster] c [w]) ([.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass] ++ g 0),
      see (s [x] [] (evoltileLagosucho :: c) [w]) (r ++ g 0)] =
    [some [[], [], ["埴轮"]], some [[], [], ["青眼白龙"]], none, some [["哈尼哈尼"], ["巨斧袭击者", "深渊的暗杀者", "雷破"], []], none,
      none, none, none] := by decide +kernel

/-! ## 残局 758：鰤子姬

自己手卡有鰤子姬（召唤·特殊召唤成功时，把这张卡除外，从卡组把 1 只 4 星以下的鱼族怪兽特殊召唤）和水精鳞-深渊昆德（从手卡丢弃去墓地的场合，把墓地 1 只别的「水精鳞」怪兽特殊召唤），
墓地有水精鳞-深渊肺鱼兵（攻 1200；自己场上的水属性怪兽的攻击力上升 300），卡组有深渊鲟鱼兵、深渊象鼻鱼兵、深渊雀鳝兵（攻 1600；召唤·特殊召唤成功时，丢弃手卡 1 只水属性怪兽，检索 3 星的水属性怪兽）和海皇的突击兵；
对手场上没有卡，基本分 3400。

深渊雀鳝兵丢弃的正好是深渊昆德，深渊肺鱼兵从墓地回来：1900 + 1500。 -/

def puzzle758 (lp : Nat) : State :=
  State.setup
    { hand := [beautunafulPrincess, mermailAbyssgunde], grave := [mermailAbysslung],
      deck := [mermailAbyssturge, mermailAbyssnose, mermailAbysspike, atlanteanAttackSquad] }
    { lp }

theorem puzzle758_line :
    (puzzle758 3400).isLethal [.summon 0 [], .trigger 0 none [0], .pass, .pass, .choose (some (.deck 2 false)),
      .trigger 0 none [0], .pass, .pass, .choose (some (.deck 2 false)), .trigger 0 (some (.grave .mine 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle758_wins : (puzzle758 3400).Wins := by win_search

theorem puzzle758_lp3401 : ¬ (puzzle758 3401).Wins := by no_win_search

/-- 鰤子姬：把自己除外作为代价，从卡组特殊召唤 4 星以下的鱼族怪兽；5 星的、同名卡、别的种族不行；卡组里没有能特殊召唤的怪兽不能发动；怪兽区域满了也可以，因为自己先离开；这个卡名 1 回合 1 次 -/
theorem puzzle758_rules :
    let s := fun (h m g d : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, deck := d } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let x := beautunafulPrincess; let d := [haniwa, x, whiteDolphin, terrorkingSalmon, crazyFish];
    let v := fun i => [Action.trigger 0 none [i], .pass, .pass]; let n := Action.summon 0 [];
    let k := fun i => [Action.choose (some (.deck i false))];
    let r := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    [see (s [x] [] [] d) (n :: v 0 ++ k 2), see (s [x] [] [] d) (n :: v 0 ++ k 4),
      see (s [x] [] [] d) (n :: v 0 ++ k 3), see (s [x] [] [] d) (n :: v 0 ++ k 1),
      see (s [x] [] [] d) (n :: v 0 ++ k 0),
      see (s [x] [] [] [haniwa, x]) (n :: v 0), see (s [x] [hyo] [] d) (n :: v 0),
      see (s [monsterReborn] [] [x] d) (r ++ v 0 ++ k 2),
      see (s [x, monsterReborn] [] [x] d) (n :: v 0 ++ k 2 ++ r ++ v 1),
      see (s [x] [hyo, haniwa, petitDragon, axeRaider] [] d) (n :: v 4 ++ k 2)] =
    [some [[], ["白海豚"], [], ["鰤子姬"]], some [[], ["狂鱼"], [], ["鰤子姬"]], none, none, none, none, none, some [[],
      ["白海豚"], ["死者苏生"], ["鰤子姬"]], none, some [[], ["冰", "埴轮", "小龙", "巨斧袭击者", "白海豚"], [], ["鰤子姬"]]] := by decide +kernel

/-- 水精鳞-深渊雀鳝兵、深渊鲟鱼兵：丢弃手卡 1 只水属性怪兽作为代价，检索 3 星的水属性怪兽、回收墓地 3 星以下的水属性怪兽；别的属性不能作代价；刚丢弃的怪兽也能回收，但是支付之前墓地里就要有能选的怪兽；
丢弃的是深渊昆德的话，它的效果接着发动，复活的深渊鲟鱼兵也能发动自己的效果 -/
theorem puzzle758_mermail_rules :
    let s := fun (h g d : List Card) => State.setup { hand := h, grave := g, deck := d } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let x := mermailAbysspike; let y := mermailAbyssturge; let u := atlanteanPikeman; let w := whiteDolphin;
    let d := [haniwa, atlanteanAttackSquad, y, mermailAbysslinde]; let p := [Action.pass, .pass];
    let v := fun t i => [Action.summon 0 [], .trigger 0 t [i]] ++ p;
    let k := fun i => [Action.choose (some (.deck i false))]; let g := fun i => some (Target.grave .mine i);
    [see (s [x, haniwa, u] [] d) (v none 1 ++ k 1), see (s [x, haniwa, u] [] d) (v none 1 ++ k 2),
      see (s [x, haniwa, u] [] d) (v none 0), see (s [x, u] [] [haniwa, y]) (v none 0),
      see (s [x, mermailAbyssgunde] [y] d) (v none 0 ++ k 3 ++ [.trigger 0 (g 0)] ++ p),
      see (s [x, mermailAbyssgunde] [y] d) (v none 0 ++ k 3 ++ [.trigger 0 (g 0)] ++ p ++ [.trigger 0 (g 0) [0]] ++ p),
      see (s [y, haniwa, u] [w, greatWhite] d) (v (g 0) 1), see (s [y, haniwa, u] [w, greatWhite] d) (v (g 2) 1),
      see (s [y, haniwa, u] [w, greatWhite] d) (v (g 1) 1), see (s [y, haniwa, u] [w, greatWhite] d) (v (g 0) 0),
      see (s [y, u] [greatWhite] d) (v (g 1) 0)] =
    [some [["埴轮", "海皇的突击兵"], ["水精鳞-深渊雀鳝兵"], ["海皇的长枪兵"]], none, none, none, some [["水精鳞-深渊琳德"], ["水精鳞-深渊雀鳝兵",
      "水精鳞-深渊鲟鱼兵"], ["水精鳞-深渊昆德"]], some [["水精鳞-深渊昆德"], ["水精鳞-深渊雀鳝兵", "水精鳞-深渊鲟鱼兵"], ["水精鳞-深渊琳德"]], some [["埴轮",
      "白海豚"], ["水精鳞-深渊鲟鱼兵"], ["大白鲨", "海皇的长枪兵"]], some [["埴轮", "海皇的长枪兵"], ["水精鳞-深渊鲟鱼兵"], ["白海豚", "大白鲨"]], none,
      none, none] := by decide +kernel

/-! ## 残局 759：地狱龙

自己场上有地狱龙（攻 2000；场上的这张卡被破坏送去墓地时，把自己场上 1 只怪兽解放，这张卡从墓地特殊召唤）、巨斧袭击者（攻 1700）和小龙（攻 600）；对手场上有骑狮机兽（攻 2000），基本分 3700。

和骑狮机兽同归于尽，解放小龙复活，可以再攻击：2000 + 1700。 -/

def puzzle759 (lp : Nat) : State :=
  State.setup
    { monsters := [infernalDragon.toMonster, axeRaider.toMonster, petitDragon.toMonster] }
    { lp, monsters := [leotron.toMonster] }

theorem puzzle759_line :
    (puzzle759 3700).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none [1], .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle759_wins : (puzzle759 3700).Wins := by win_search

theorem puzzle759_lp3701 : ¬ (puzzle759 3701).Wins := by no_win_search

/-- 地狱龙：在场上被战斗或效果破坏送去墓地时，把自己场上 1 只怪兽（里侧表示的也可以）解放，从墓地特殊召唤，之后可以再攻击；没有能解放的怪兽不能发动，也可以不发动 -/
theorem puzzle759_rules :
    let s := fun (h : List Card) (m : List Monster) (o : Card) => State.setup
      { hand := h, monsters := m, spellTraps := [raigekiBreak.toSet] } { monsters := [o.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let x := infernalDragon.toMonster;
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let v := fun l => [Action.trigger 0 none l, .pass, .pass]; let y := haniwa.toMonster; let c := leotron;
    let r := [Action.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass];
    [see (s [] [x, y] c) (b ++ v [0]), see (s [] [x, y, axeRaider.toMonster] c) (b ++ v [1]),
      see (s [] [x] c) (b ++ v []), see (s [] [x, haniwa.toMonster .faceDown] c) (b ++ v [0]),
      see (s [] [x, y] c) (b ++ [.pass]),
      see (s [] [x, y] c) (b ++ v [0] ++ [.attack 0 none, .pass, .pass, .pass, .pass]),
      see (s [hyo] [x, y] c) (r ++ v [0]), see (s [] [x, y] frostosaurus) (b ++ v [0]),
      see (s [hyo] [x, y] c) (r ++ [.trigger 0 none []])] =
    [some [["地狱龙"], [], ["埴轮"]], some [["埴轮", "地狱龙"], [], ["巨斧袭击者"]], none, some [["地狱龙"], [], ["埴轮"]],
      some [["埴轮"], [], ["地狱龙"]], some [["地狱龙"], [], ["埴轮"]], some [["地狱龙"], ["骑狮机兽"], ["冰", "雷破", "埴轮"]],
      some [["地狱龙"], ["冰霜腕龙"], ["埴轮"]], none] := by decide +kernel

/-- 被战斗破坏送去墓地时：秘学家支付 800 基本分检索念动力族怪兽，电子熊猫支付 800 基本分从卡组特殊召唤 4 星的念动力族怪兽（同名卡也可以），薰风鹰特殊召唤调整以外的 4 星以下的「薰风」怪兽；
战斗之后基本分不够 800 不能发动，被效果破坏不能发动，卡组里没有能选的怪兽也不能发动 -/
theorem puzzle759_battle_rules :
    let s := fun (lp : Nat) (m : Card) (d : List Card) => State.setup
      { lp, hand := [hyo], monsters := [m.toMonster], deck := d, spellTraps := [raigekiBreak.toSet] }
      { monsters := [leotron.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name));
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let v := fun i => [Action.trigger 0 none, .pass, .pass, .choose (some (.deck i false))];
    let r := [Action.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass];
    let d := [haniwa, doctorCranium, pandaborg, risebellTheStarPsycher, powerInjector];
    let g := [gustoSquirro, gustoGriffin, windaarSageOfGusto, haniwa];
    [see (s 8000 doctorCranium d) (b ++ v 3), see (s 8000 doctorCranium d) (b ++ v 0),
      see (s 2600 doctorCranium d) (b ++ [.trigger 0 none]), see (s 8000 doctorCranium d) (r ++ [.trigger 0 none]),
      see (s 8000 pandaborg d) (b ++ v 4), see (s 8000 pandaborg d) (b ++ v 1), see (s 8000 pandaborg d) (b ++ v 2),
      see (s 1000 pandaborg d) (b ++ [.trigger 0 none]), see (s 8000 pandaborg [haniwa]) (b ++ [.trigger 0 none]),
      see (s 8000 gustoEgul g) (b ++ v 1), see (s 8000 gustoEgul g) (b ++ v 0), see (s 8000 gustoEgul g) (b ++ v 2),
      see (s 8000 gustoEgul g) (r ++ [.trigger 0 none])] =
    [some (5300, [["冰", "觉星师 莱斯贝尔特"], [], ["秘学家"]]), none, none, none, some (6900, [["冰"], ["力量注射师"],
      ["电子熊猫"]]), none, some (6900, [["冰"], ["电子熊猫"], ["电子熊猫"]]), none, none, some (6200, [["冰"], ["薰风狮鹫"],
      ["薰风鹰"]]), none, none, none] := by decide +kernel

/-- 圣骑士 贞德：攻击的伤害步骤内攻击力下降 300；被对方破坏（战斗或效果）送去墓地的场合，把 1 张手卡（魔法卡也可以）送去墓地，把自己墓地 1 只 4 星以下的战士族怪兽加入手卡，它自己也可以；
没有手卡、被自己的效果破坏不行 -/
theorem puzzle759_joan_rules :
    let s := fun (h : List Card) (g : List Card) => State.setup
      { hand := h, monsters := [nobleKnightJoan.toMonster], grave := g, spellTraps := [raigekiBreak.toSet] }
      { monsters := [geminiElf.toMonster], spellTraps := [sakuretsuArmor.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.opp.grave].map fun l => l.map (·.name));
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass];
    let g := [axeRaider, gaiaKnightTheForceOfEarth];
    let c := [Action.activateSet 0 none, .pass, .pass]; let p := [Action.pass, .pass, .pass];
    let v := fun i l => [Action.trigger 0 (some (.grave .mine i)) l, .pass, .pass];
    [see (s [haniwa, hinotama] g) (a ++ c ++ v 0 [6]), see (s [haniwa] g) (a ++ c ++ v 2 [2]),
      see (s [haniwa] g) (a ++ c ++ v 1 [2]), see (s [] g) (a ++ c ++ [.trigger 0 (some (.grave .mine 0)) []]),
      see (s [haniwa] g) (a ++ p ++ v 0 [2]), see (s [haniwa] g) (a ++ p),
      see (s [hyo, haniwa] g) ([.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass] ++ v 0 [2])] =
    [some (8000, [["埴轮", "巨斧袭击者"], [], ["大地之骑士 盖亚骑士", "圣骑士 贞德", "火球"], ["炸裂装甲"]]), some (8000,
      [["圣骑士 贞德"], [], ["巨斧袭击者", "大地之骑士 盖亚骑士", "埴轮"], ["炸裂装甲"]]), none, none, some (7700, [["巨斧袭击者"], [],
      ["大地之骑士 盖亚骑士", "圣骑士 贞德", "埴轮"], []]), some (7700, [["埴轮"], [], ["巨斧袭击者", "大地之骑士 盖亚骑士", "圣骑士 贞德"],
      []]), none] := by decide +kernel

/-- 太阳之神官：只有对方场上有怪兽的场合从手卡特殊召唤；被破坏的话检索赤蚁或苏帕伊。隆隆隆咕噜：召唤、反转召唤成功的话变更表示形式，被破坏的话从卡组把 1 只「隆隆隆」怪兽送去墓地，都是必发 -/
theorem puzzle759_oracle_rules :
    let s := fun (h : List Card) (m : List Monster) (d : List Card) (o : List Monster) => State.setup
      { hand := h, monsters := m, deck := d, spellTraps := [raigekiBreak.toSet] } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.me.monsters.map (·.pos));
    let x := oracleOfTheSun; let w := axeRaider.toMonster; let d := [haniwa, fireAntAscator, gogogoGolem, gogogoGoram];
    let r := [Action.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass]; let g := gogogoGoram;
    let v := fun i => [Action.trigger 0 none, .pass, .pass, .choose (some (.deck i false))];
    let n := Action.summon 0 [];
    [see (s [x] [] d [w]) [.proc 0 false []], see (s [x] [] d []) [.proc 0 false []],
      see (s [x] [hyo.toMonster] d [w]) [.proc 0 false []], see (s [hyo] [x.toMonster] d [w]) (r ++ v 1),
      see (s [hyo] [x.toMonster] d [w]) (r ++ v 0), see (s [g] [] d [w]) [n, .trigger 0 none, .pass, .pass],
      see (s [hyo] [g.toMonster] d [w]) (r ++ v 2),
      see (s [hyo] [g.toMonster] d [w]) (r ++ v 3), see (s [hyo] [g.toMonster] d [w]) (r ++ v 1),
      see (s [] [g.toMonster .faceDown] d [w]) [.changePosition 0, .trigger 0 none, .pass, .pass]] =
    [some ([[], ["太阳之神官"], []], [.attack]), none, none, some ([["赤蚁"], [], ["冰", "太阳之神官", "雷破"]], []), none,
      some ([[], ["隆隆隆咕噜"], []], [.defense]), some ([[], [], ["冰", "隆隆隆咕噜", "雷破", "隆隆隆石人"]], []), some ([[], [],
      ["冰", "隆隆隆咕噜", "雷破", "隆隆隆咕噜"]], []), none, some ([[], ["隆隆隆咕噜"], []], [.defense])] := by decide +kernel

/-- 牛头鬼：从卡组把 1 只不死族怪兽送去墓地；自己送去墓地的场合（从卡组也算），把墓地 1 只「牛头鬼」以外的不死族怪兽除外作为代价，从手卡特殊召唤不死族怪兽；
两个效果都是这个卡名 1 回合 1 次；墓地里只有牛头鬼、手卡里没有不死族怪兽不能发动 -/
theorem puzzle759_gozuki_rules :
    let s := fun (h m g : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, deck := [haniwa, skullServant, gozuki, hinotama],
        spellTraps := [raigekiBreak.toSet] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let x := gozuki; let p := [Action.pass, .pass]; let c := fun i => [Action.choose (some (.deck i false))];
    let i := [Action.ignite 0 [] none] ++ p; let h := fun i => [Action.choose (some (.hand i false))];
    let r := [Action.activateSet 0 (some (.monster .mine 0)) [0]] ++ p;
    let v := fun i => [Action.trigger 0 none [i]] ++ p;
    [see (s [] [x] []) (i ++ c 1), see (s [] [x] []) (i ++ c 0), see (s [] [x] []) (i ++ c 1 ++ i),
      see (s [] [x, x] []) (i ++ c 1 ++ [.ignite 1 [] none]),
      see (s [hyo, shadowVampire] [x] [clownZombie]) (r ++ v 0 ++ h 0),
      see (s [hyo, shadowVampire] [x] [gozuki]) (r ++ v 0),
      see (s [clownZombie, shadowVampire] [x] []) (r ++ v 0 ++ h 0),
      see (s [hyo, axeRaider] [x] [clownZombie]) (r ++ v 0), see (s [] [x] [clownZombie]) (i ++ c 2 ++ v 0),
      see (s [shadowVampire] [x] [clownZombie]) (i ++ c 2 ++ v 0 ++ h 0)] =
    [some [[], ["牛头鬼"], ["白骨"], []], none, none, none, some [[], ["影之吸血鬼"], ["冰", "牛头鬼", "雷破"], ["杀人小丑僵尸"]],
      none, some [[], ["影之吸血鬼"], ["牛头鬼", "雷破"], ["杀人小丑僵尸"]], none, none, some [[], ["牛头鬼", "影之吸血鬼"], ["牛头鬼"],
      ["杀人小丑僵尸"]]] := by decide +kernel

/-- 吸血鬼的使魔、吸血鬼的眷属：在墓地的场合，把手卡 1 张「吸血鬼」卡（陷阱卡也可以）送去墓地，自己特殊召唤，离开场上的场合除外；特殊召唤成功的话支付 500 基本分，
使魔检索别的「吸血鬼」怪兽，眷属检索「吸血鬼」魔法·陷阱卡；基本分不够、通常召唤不行 -/
theorem puzzle759_vampire_rules :
    let s := fun (lp : Nat) (h g d : List Card) => State.setup
      { lp, hand := h, grave := g, deck := d, spellTraps := [raigekiBreak.toSet] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name));
    let x := vampireFamiliar; let y := vampireRetainer; let p := [Action.pass, .pass]; let z := shadowVampire;
    let d := [haniwa, z, vampireAwakening, x, y]; let c := fun i => [Action.choose (some (.deck i false))];
    let r := fun c => [Action.rise true 0 none c] ++ p; let v := [Action.trigger 0 none] ++ p;
    let e := [Action.activateSet 0 (some (.monster .mine 0)) [0]] ++ p;
    [see (s 8000 [z, haniwa] [x] d) (r [2] ++ v ++ c 4), see (s 8000 [z, haniwa] [x] d) (r [2] ++ v ++ c 3),
      see (s 8000 [z, haniwa] [x] d) (r [2] ++ v ++ c 2), see (s 8000 [z, haniwa] [y] d) (r [2] ++ v ++ c 2),
      see (s 8000 [z, haniwa] [y] d) (r [2] ++ v ++ c 1), see (s 8000 [haniwa] [x] d) (r [2]),
      see (s 8000 [vampireAwakening] [x] d) (r [2] ++ [.pass] ++ p), see (s 400 [z] [x] d) (r [2] ++ v),
      see (s 8000 [x] [] d) [.summon 0 [], .trigger 0 none],
      see (s 8000 [z, haniwa] [x] d) (r [2] ++ [.pass, .pass, .pass] ++ e)] =
    [some (7500, [["埴轮", "吸血鬼的眷属"], ["吸血鬼的使魔"], ["影之吸血鬼"], []]), none, none, some (7500, [["埴轮", "吸血鬼觉醒"],
      ["吸血鬼的眷属"], ["影之吸血鬼"], []]), none, none, some (8000, [[], ["吸血鬼的使魔"], ["吸血鬼觉醒"], []]), none, none,
      some (8000, [[], [], ["影之吸血鬼", "埴轮", "雷破"], ["吸血鬼的使魔"]])] := by decide +kernel

/-- 机关傀儡-死灵人偶：把墓地 1 只别的「机关傀儡」怪兽（同名的另一只也可以）除外，从墓地特殊召唤；别的怪兽不行；这个卡名 1 回合 1 次 -/
theorem puzzle759_puppet_rules :
    let s := fun (h g : List Card) => State.setup { hand := h, grave := g } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let x := gimmickPuppetDrearyDoll; let y := gimmickPuppetScissorArms; let p := [Action.pass, .pass];
    let r := fun i c => [Action.rise true i none c] ++ p;
    [see (s [] [x, y, haniwa]) (r 0 [0]), see (s [] [x, y, haniwa]) (r 0 [1]), see (s [] [x, haniwa]) (r 0 [0]),
      see (s [] [x, x]) (r 0 [0]), see (s [] [x, x, y]) (r 0 [1] ++ r 0 [0])] =
    [some [["机关傀儡-死灵人偶"], ["埴轮"], ["机关傀儡-剪刀臂"]], none, none, some [["机关傀儡-死灵人偶"], [], ["机关傀儡-死灵人偶"]],
      none] := by decide +kernel

/-! ## 残局 760：魔轰神兽 寇克特

自己手卡有魔轰神兽 凯希（从手卡丢弃去墓地的场合，场上 1 张表侧表示的卡破坏），场上有魔轰神兽 寇克特（攻 1700；战斗破坏对方怪兽送去墓地时，丢弃手卡 1 只「魔轰神」怪兽，抽 1 张）和双生精灵（攻 1900），
卡组最上面是昼夜的大火灾（800 伤害）；对手场上有杰拉的战士（攻 1600）和青眼白龙，基本分 2800。

寇克特丢弃凯希作为代价，凯希破坏青眼白龙，抽到昼夜的大火灾：100 + 1900 + 800。 -/

def puzzle760 (lp : Nat) : State :=
  State.setup
    { hand := [theFabledCatsith], monsters := [theFabledKokkator.toMonster, geminiElf.toMonster],
      deck := [ookazi, haniwa] }
    { lp, monsters := [warriorOfZera.toMonster, blueEyesWhiteDragon.toMonster] }

theorem puzzle760_line :
    (puzzle760 2800).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none [0], .pass, .pass, .trigger 0 (some (.monster .opp 0)), .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass, .toMain2, .activate 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle760_wins : (puzzle760 2800).Wins := by win_search

theorem puzzle760_lp2801 : ¬ (puzzle760 2801).Wins := by no_win_search

/-- 魔轰神兽 寇克特：丢弃 1 只「魔轰神」怪兽作为代价抽 1 张；凯希被丢弃的话破坏场上 1 张表侧表示的卡，路里被丢弃的话特殊召唤自己，都在抽卡之后；丢弃别的怪兽不行，没有卡组不能发动 -/
theorem puzzle760_rules :
    let s := fun (h : List Card) (d g : List Card) => State.setup
      { hand := h, monsters := [theFabledKokkator.toMonster], deck := d, grave := g }
      { monsters := [warriorOfZera.toMonster, blueEyesWhiteDragon.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave].map fun l =>
        l.map (·.name);
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]; let d := [ookazi];
    let p := [Action.pass, .pass]; let v := fun i => [Action.trigger 0 none [i]] ++ p; let c := theFabledCatsith;
    let l := fabledLurrie;
    [see (s [haniwa, c] d []) (b ++ v 1 ++ [.trigger 0 (some (.monster .opp 0))] ++ p),
      see (s [haniwa, l] d []) (b ++ v 1 ++ [.trigger 0 (some (.alt 0))] ++ p), see (s [haniwa, c] d []) (b ++ v 0),
      see (s [haniwa] d []) (b ++ v 0), see (s [fabledKushano] [] []) (b ++ v 0),
      see (s [haniwa, fabledKushano] d []) (b ++ v 1), see (s [haniwa, c] d []) (b ++ [.pass])] =
    [some [["埴轮", "昼夜的大火灾"], ["魔轰神兽 寇克特"], [], ["魔轰神兽 凯希"]], some [["埴轮", "昼夜的大火灾"], ["魔轰神兽 寇克特", "魔轰神 路里"],
      ["青眼白龙"], []], none, none, none, some [["埴轮", "昼夜的大火灾"], ["魔轰神兽 寇克特"], ["青眼白龙"], ["魔轰神 库沙诺"]],
      some [["埴轮", "魔轰神兽 凯希"], ["魔轰神兽 寇克特"], ["青眼白龙"], []]] := by decide +kernel

/-- 星舰调节机：和自己场上 1 只别的机械族怪兽都变成等级合计的等级；自己、对方的怪兽、别的种族不行；这个卡名 1 回合 1 次；发动之后只能从额外卡组特殊召唤机械族超量怪兽，红莲恐龙不行 -/
theorem puzzle760_starship_rules :
    let s := fun (m : List Card) => State.setup
      { monsters := m.map (·.toMonster), extra := [grenosaurus, armadesKeeperOfBoundaries] }
      { monsters := [robolady.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.toCard.name), t.me.monsters.map (·.level));
    let x := starshipAdjustPlane; let u := fun e i => [Action.ignite 0 [] (some (.monster e i)), .pass, .pass];
    let e := fun k l => Action.extraSummon k l false .main; let m := [x, inpachi, hyo, armoredZombie, genexController];
    [see (s [x, inpachi]) (u .mine 1), see (s [x, inpachi]) (u .mine 0), see (s [x, inpachi]) (u .opp 0),
      see (s [x, hyo]) (u .mine 1), see (s [x, x, inpachi]) (u .mine 1 ++ [.ignite 1 [] (some (.monster .mine 2))]),
      see (s m) [e 0 [2, 3]], see (s m) (u .mine 1 ++ [e 0 [2, 3]]), see (s [x, inpachi, haniwa, hyo]) (u .mine 1)] =
    [some (["星舰调节机", "大木人18"], [7, 7]), none, none, none, none, some (["星舰调节机", "大木人18", "次世代控制员", "红莲恐龙"], [3,
      4, 3, 0]), none, some (["星舰调节机", "大木人18", "埴轮", "冰"], [7, 7, 2, 3])] := by decide +kernel

/-- 废铁兽（密码 19139516）的替身：废铁区把它从卡组加入手卡。

导入不了（守备表示被攻击的话在战斗阶段结束时破坏），这里只写卡名和数值。 -/
def scrapBeast : Card :=
  { name := "废铁兽",
    kind := .monster { level := 4, atk := 1600, dfn := 1300, race := .beast, attr := .earth, tuner := true },
    series := ["Scrap"] }

/-- 废铁区：从卡组把 1 只「废铁」调整加入手卡，不是调整的、不是「废铁」的不行。科技属 弹射龙：1 回合 1 次，从手卡特殊召唤 3 星以下的「科技属」调整；不是调整的、别的系列的不行；另一只可以再用 -/
theorem puzzle760_search_rules :
    let s := fun (h m d : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), deck := d } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck].map fun l => l.map (·.name);
    let x := tGCatapultDragon; let c := [Action.activate 0 none, .pass, .pass];
    let i := [Action.ignite 0 [] none, .pass, .pass];
    let d := fun i => [Action.choose (some (.deck i false))]; let h := fun i => [Action.choose (some (.hand i false))];
    let g := [scrapChimera, scrapBeast, genexController];
    let t := [tGRushRhino, tGStriker, genexController, tGJetFalcon];
    [see (s [scrapyard] [] g) (c ++ d 1), see (s [scrapyard] [] g) (c ++ d 0), see (s [scrapyard] [] g) (c ++ d 2),
      see (s [scrapyard] [] [scrapChimera]) c, see (s t [x] []) (i ++ h 1), see (s t [x] []) (i ++ h 3),
      see (s t [x] []) (i ++ h 0), see (s t [x] []) (i ++ h 2), see (s [tGRushRhino] [x] []) i,
      see (s t [x] []) (i ++ h 1 ++ i), see (s t [x, x] []) (i ++ h 1 ++ [.ignite 1 [] none, .pass, .pass] ++ h 2)] =
    [some [["废铁兽"], [], ["废铁奇美拉", "次世代控制员"]], none, none, none, some [["科技属 突冲犀牛", "次世代控制员", "科技属 喷气猎鹰"],
      ["科技属 弹射龙", "科技属 突击兵"], []], some [["科技属 突冲犀牛", "科技属 突击兵", "次世代控制员"], ["科技属 弹射龙", "科技属 喷气猎鹰"], []],
      none, none, none, none, some [["科技属 突冲犀牛", "次世代控制员"], ["科技属 弹射龙", "科技属 弹射龙", "科技属 突击兵", "科技属 喷气猎鹰"],
      []]] := by decide +kernel

/-- 星际仙踪-DOG战斗机（密码 29491334）的替身：星际仙踪-多萝塞尔把它从手卡特殊召唤。

导入不了（准备阶段特殊召唤衍生物，被破坏的场合把自己从墓地除外、从卡组特殊召唤「星际仙踪」怪兽），这里只写卡名和数值。 -/
def kozmoDOGFighter : Card :=
  { name := "星际仙踪-DOG战斗机",
    kind := .monster { level := 6, atk := 2000, dfn := 2400, race := .machine, attr := .dark },
    series := ["Kozmo"] }

/-- 星际仙踪-多萝塞尔：给与对方战斗伤害时（直接攻击或者战斗）支付 500 基本分，把 1 张「星际仙踪」卡加入手卡；把自己除外，从手卡特殊召唤 4 星以上的「星际仙踪」怪兽，被炸裂装甲对应的时候也能躲开；
基本分不够、手卡只有 3 星以下的不行 -/
theorem puzzle760_farmgirl_rules :
    let s := fun (lp : Nat) (h : List Card) (o : List Monster) (t : List SetCard) => State.setup
      { lp, hand := h, monsters := [kozmoFarmgirl.toMonster], deck := [haniwa, kozmoTincan, kozmoDOGFighter] }
      { monsters := o, spellTraps := t };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.hand, t.me.monsters.map (·.toCard), t.me.banished].map fun l => l.map (·.name));
    let b := [Action.toBattle, .pass, .pass]; let p := [Action.pass, .pass]; let q := Action.quick 0 none [0];
    let v := fun i => [Action.trigger 0 none] ++ p ++ [.choose (some (.deck i false))]; let y := kozmoDOGFighter;
    let h := fun i => [Action.choose (some (.hand i false))]; let a := b ++ [.attack 0 none];
    [see (s 8000 [] [] []) (a ++ p ++ p ++ v 1), see (s 8000 [] [] []) (a ++ p ++ p ++ v 2),
      see (s 8000 [] [] []) (a ++ p ++ p ++ v 0), see (s 400 [] [] []) (a ++ p ++ p ++ [.trigger 0 none]),
      see (s 8000 [] [hyo.toMonster] []) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ v 1),
      see (s 8000 [kozmoStrawman, y] [] []) (q :: p ++ h 1), see (s 8000 [kozmoStrawman, y] [] []) (q :: p ++ h 0),
      see (s 8000 [kozmoStrawman] [] []) [q],
      see (s 8000 [y] [] [sakuretsuArmor.toSet]) (a ++ [.pass, .activateSet 0 none, q] ++ p ++ h 0),
      see (s 8000 [y] [] []) (a ++ p ++ p ++ v 1 ++ [q] ++ p ++ h 0 ++ [.attack 0 none] ++ p ++ p)] =
    [some ([7500, 6500], [["星际仙踪-铁皮"], ["星际仙踪-多萝塞尔"], []]), some ([7500, 6500], [["星际仙踪-DOG战斗机"], ["星际仙踪-多萝塞尔"],
      []]), none, none, some ([7500, 7300], [["星际仙踪-铁皮"], ["星际仙踪-多萝塞尔"], []]), some ([8000, 8000],
      [["星际仙踪-稻草人"], ["星际仙踪-DOG战斗机"], ["星际仙踪-多萝塞尔"]]), none, none, some ([8000, 8000], [[], ["星际仙踪-DOG战斗机"],
      ["星际仙踪-多萝塞尔"]]), some ([7500, 4500], [["星际仙踪-铁皮"], ["星际仙踪-DOG战斗机"], ["星际仙踪-多萝塞尔"]])] := by decide +kernel

/-- 黑羽-铁锁之焚：可以直接攻击，直接攻击给与战斗伤害的话，对方场上 1 只攻击表示的怪兽变成守备表示；已经是守备表示的、自己的怪兽不行；和怪兽战斗不发动 -/
theorem puzzle760_fane_rules :
    let s := fun (o : List Monster) => State.setup
      { monsters := [blackwingFaneTheSteelChain.toMonster] } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t => (t.opp.lp, t.opp.monsters.map (·.pos));
    let v := fun t => [Action.toBattle, .pass, .pass, .attack 0 t, .pass, .pass, .pass, .pass];
    let x := leotron.toMonster;
    let g := fun e i => [Action.trigger 0 (some (.monster e i)), .pass, .pass]; let y := haniwa.toMonster .defense;
    [see (s [x, y]) (v none ++ g .opp 0), see (s [x, y]) (v none ++ g .opp 1), see (s [x, y]) (v none ++ g .mine 0),
      see (s [petitDragon.toMonster .faceDown, x]) (v none ++ g .opp 1),
      see (s [skullServant.toMonster, x]) (v (some 0) ++ g .opp 0)] =
    [some (7500, [.defense, .defense]), none, none, some (7500, [.faceDown, .defense]), none] := by decide +kernel

/-! ## 残局 761：黑羽-月影之卡鲁特

自己手卡有黑羽-月影之卡鲁特（攻 1400；自己的「黑羽」怪兽进行战斗的从伤害步骤开始时到伤害计算前，把这张卡从手卡送去墓地，那只怪兽的攻击力直到回合结束时上升 1400）和
黑羽-黑枪之布拉斯特（攻 1700；自己场上有其他「黑羽」怪兽的话可以从手卡特殊召唤），场上有黑羽-苍炎之修罗（攻 1800；战斗破坏对方怪兽时，从卡组把 1 只攻击力 1500 以下的「黑羽」怪兽特殊召唤），
卡组有黑羽-疾风之盖尔（攻 1300）和黑羽-逆卷之托纳多（攻 1000）；对手场上有恶魔召唤（攻 2500），基本分 3700。

不召唤卡鲁特，留在手卡里让苍炎之修罗打倒恶魔召唤，盖尔从卡组出来还能攻击：700 + 1700 + 1300。 -/

def puzzle761 (lp : Nat) : State :=
  State.setup
    { hand := [blackwingKalutTheMoonShadow, blackwingBoraTheSpear], monsters := [blackwingShuraTheBlueFlame.toMonster],
      deck := [blackwingGaleTheWhirlwind, blackwingTornadoTheReverseWind] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle761_line :
    (puzzle761 3700).isLethal [.summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .activate 0 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle761_wins : (puzzle761 3700).Wins := by win_search

theorem puzzle761_lp3701 : ¬ (puzzle761 3701).Wins := by no_win_search

/-- 黑羽-月影之卡鲁特、名匠 加米尔：伤害计算之前从手卡发动，直接攻击也可以；不是「黑羽」怪兽、攻击宣言时、已经到了伤害计算时都不能发动卡鲁特；两张可以在同一个连锁里发动；
被攻击的一方也能发动，里侧表示的怪兽翻开以后也算。结果是（双方的基本分、怪兽的攻击力，自己的怪兽、对方的怪兽、自己的手卡、对方的手卡） -/
theorem puzzle761_rules :
    let s := fun (h : List Card) (m o : List Monster) (oh : List Card) =>
      State.setup { hand := h, monsters := m } { hand := oh, monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)));
    let k := blackwingKalutTheMoonShadow; let u := masterCraftsmanGamil;
    let y := blackwingElphinTheRaven.toMonster; let w := summonedSkull.toMonster; let x := axeRaider.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass];
    let p := [Action.pass, .pass]; let f := [Action.activate 0 none, .pass, .pass];
    [see (s [k] [y] [w] []) (a 0 (some 0) ++ f ++ p), see (s [k] [y] [] []) (a 0 none ++ f ++ p),
      see (s [k] [y] [w] []) (a 0 (some 0) ++ p ++ p),
      see (s [k] [x] [w] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [k] [y] [w] []) (a 0 (some 0) ++ p ++ [.activate 0 none]),
      see (State.setup { hand := [k], monsters := [y], spellTraps := [compulsoryEvacuationDevice.toSet] }
        { monsters := [w] })
        ((a 0 (some 0)).take 4 ++ [.activate 0 none]),
      see (s [k, k] [y] [w] []) (a 0 (some 0) ++ [.activate 0 none, .pass, .activate 0 none, .pass, .pass] ++ p),
      see (s [] [x] [y] [k]) (a 0 (some 0) ++ [.pass, .activate 0 none, .pass, .pass] ++ p),
      see (s [] [x] [blackwingElphinTheRaven.toMonster .faceDown] [k])
        (a 0 (some 0) ++ [.pass, .activate 0 none, .pass, .pass] ++ p),
      see (s [u] [x] [y] []) (a 0 (some 0) ++ f ++ p), see (s [u] [x] [] []) (a 0 none ++ f ++ p),
      see (s [u, k] [y] [w] []) (a 0 (some 0) ++ [.activate 0 none, .pass, .activate 0 none, .pass, .pass] ++ p)] =
    [some ([[8000, 6900], [3600], []], [["黑羽-漆黑之艾尔芬"], [], [], []]), some ([[8000, 4400], [3600], []],
      [["黑羽-漆黑之艾尔芬"], [], [], []]), some ([[7700, 8000], [], [2500]], [[], ["恶魔召唤"], ["黑羽-月影之卡鲁特"], []]), none,
      none, none, some ([[8000, 5500], [5000], []], [["黑羽-漆黑之艾尔芬"], [], [], []]), some ([[6100, 8000], [],
      [3600]], [[], ["黑羽-漆黑之艾尔芬"], [], []]), some ([[8000, 8000], [1700], []], [["巨斧袭击者"], [], [], []]),
      some ([[7800, 8000], [], [2200]], [[], ["黑羽-漆黑之艾尔芬"], [], []]), some ([[8000, 6000], [2000], []],
      [["巨斧袭击者"], [], [], []]), some ([[8000, 6600], [3900], []], [["黑羽-漆黑之艾尔芬"], [], [], []])] := by decide +kernel

/-- 黑羽-苍天之捷特：伤害计算时发动，「黑羽」怪兽不会被这次战斗破坏，战斗伤害照样有；直接攻击、不是「黑羽」怪兽不行；和卡鲁特的窗口不一样，不能连锁在一起；下一次战斗就保护不了了 -/
theorem puzzle761_jetstream_rules :
    let s := fun (h : List Card) (m o : List Monster) (oh : List Card) =>
      State.setup { hand := h, monsters := m } { hand := oh, monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)));
    let k := blackwingKalutTheMoonShadow; let j := blackwingJetstreamTheBlueSky;
    let y := blackwingElphinTheRaven.toMonster; let w := summonedSkull.toMonster; let x := axeRaider.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass];
    let p := [Action.pass, .pass]; let f := [Action.activate 0 none, .pass, .pass];
    [see (s [j] [y] [w] []) (a 0 (some 0) ++ f), see (s [j] [y] [] []) (a 0 none ++ [.activate 0 none]),
      see (s [j] [x] [w] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [j, k] [y] [w] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [j, k] [y] [w] []) (a 0 (some 0) ++ p ++ f),
      see (s [] [x] [blackwingKochiTheDaybreak.toMonster] [j])
        (a 0 (some 0) ++ [.pass, .activate 0 none, .pass, .pass]),
      see (s [] [x] [blackwingKochiTheDaybreak.toMonster .faceDown] [j])
        (a 0 (some 0) ++ [.pass, .activate 0 none, .pass, .pass]),
      see (s [] [x, x] [blackwingKochiTheDaybreak.toMonster] [j]) (a 0 (some 0) ++
        [.pass, .activate 0 none, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass])] =
    [some ([[7700, 8000], [2200], [2500]], [["黑羽-漆黑之艾尔芬"], ["恶魔召唤"], [], []]), none, none, none, some ([[7700,
      8000], [2200], [2500]], [["黑羽-漆黑之艾尔芬"], ["恶魔召唤"], ["黑羽-月影之卡鲁特"], []]), some ([[8000, 7000], [1700],
      [700]], [["巨斧袭击者"], ["黑羽-东云之东风"], [], []]), some ([[8000, 8000], [1700], [700]], [["巨斧袭击者"], ["黑羽-东云之东风"],
      [], []]), some ([[8000, 6000], [1700, 1700], []], [["巨斧袭击者", "巨斧袭击者"], [], [], []])] := by decide +kernel

/-! ## 残局 762：欧尼斯特

自己手卡有欧尼斯特（攻 1100；自己主要阶段，场上表侧表示的这张卡回到手卡；自己的光属性怪兽进行战斗的从伤害步骤开始时到伤害计算前，把这张卡从手卡送去墓地，那只怪兽的攻击力上升对方怪兽的攻击力数值），
场上有另一张欧尼斯特和神力女武神（光属性，攻 1800）；对手场上有青眼白龙（攻 3000），基本分 4800。

场上的欧尼斯特先回到手卡，两张欧尼斯特在同一个连锁里发动：1800 + 3000 + 3000 − 3000。 -/

def puzzle762 (lp : Nat) : State :=
  State.setup
    { hand := [honest], monsters := [honest.toMonster, dunamesDarkWitch.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle762_line :
    (puzzle762 4800).isLethal [.ignite 0 [] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .activate 0 none, .pass, .activate 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle762_wins : (puzzle762 4800).Wins := by win_search

theorem puzzle762_lp4801 : ¬ (puzzle762 4801).Wins := by no_win_search

/-- 欧尼斯特：光属性怪兽和对方怪兽战斗时，攻击力上升对方怪兽的攻击力；直接攻击、别的属性不行；守备表示的光属性怪兽也可以；双方都能发动，后发动的先处理，看的是那时候的攻击力；
主要阶段能让场上表侧表示的自己回到手卡（刚召唤的、守备表示的、攻击过的都可以），里侧表示、战斗阶段不行；回到手卡不能再召唤一次 -/
theorem puzzle762_rules :
    let s := fun (h : List Card) (m o : List Monster) (oh : List Card) =>
      State.setup { hand := h, monsters := m } { hand := oh, monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)));
    let h := honest; let w := summonedSkull.toMonster; let x := axeRaider.toMonster; let y := happyLover.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass];
    let p := [Action.pass, .pass]; let f := [Action.activate 0 none, .pass, .pass];
    let g := [Action.ignite 0 [] none, .pass, .pass];
    [see (s [h] [y] [w] []) (a 0 (some 0) ++ f ++ p), see (s [h] [y] [] []) (a 0 none ++ [.activate 0 none]),
      see (s [h] [x] [w] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [h, h] [y] [w] []) (a 0 (some 0) ++ [.activate 0 none, .pass, .activate 0 none, .pass, .pass] ++ p),
      see (s [] [x] [y] [h]) (a 0 (some 0) ++ [.pass, .activate 0 none, .pass, .pass] ++ p),
      see (s [] [x] [happyLover.toMonster .defense] [h]) (a 0 (some 0) ++ [.pass, .activate 0 none, .pass, .pass] ++ p),
      see (s [h] [y] [y] [h]) (a 0 (some 0) ++ [.activate 0 none, .activate 0 none, .pass, .pass] ++ p),
      see (s [] [h.toMonster] [] []) g, see (s [] [h.toMonster, y] [w] []) (g ++ a 0 (some 0) ++ f ++ p),
      see (s [h] [] [] []) ([.summon 0 [], .pass, .pass] ++ g),
      see (s [h] [] [] []) ([.summon 0 [], .pass, .pass] ++ g ++ [.summon 0 []]),
      see (s [] [h.toMonster .faceDown] [] []) [.ignite 0 [] none], see (s [] [h.toMonster .defense] [] []) g,
      see (s [] [h.toMonster] [] []) (a 0 none ++ p ++ [.ignite 0 [] none]),
      see (s [] [h.toMonster] [] []) (a 0 none ++ p ++ [.toMain2] ++ g)] =
    [some ([[8000, 7200], [3300], []], [["幸福恋人"], [], [], []]), none, none, some ([[8000, 4700], [5800], []],
      [["幸福恋人"], [], [], []]), some ([[7200, 8000], [], [2500]], [[], ["幸福恋人"], [], []]), some ([[8000, 8000],
      [1700], []], [["巨斧袭击者"], [], [], []]), some ([[8000, 7200], [2400], []], [["幸福恋人"], [], [], []]),
      some ([[8000, 8000], [], []], [[], [], ["欧尼斯特"], []]), some ([[8000, 7200], [3300], []], [["幸福恋人"], [],
      [], []]), some ([[8000, 8000], [], []], [[], [], ["欧尼斯特"], []]), none, none, some ([[8000, 8000], [], []],
      [[], [], ["欧尼斯特"], []]), none, some ([[8000, 6900], [], []], [[], [], ["欧尼斯特"], []])] := by decide +kernel

/-! ## 残局 763：弦魔人 跃跃节奏

自己场上有管魔人 迷迷旋律（攻 1400；1 回合 1 次，取除 1 个超量素材，自己 1 只「魔人」超量怪兽这个回合可以作 2 次攻击）和
弦魔人 跃跃节奏（攻 1500；自己的「魔人」超量怪兽向对方怪兽攻击的伤害步骤，取除 1 个超量素材，那只怪兽的攻击力直到回合结束时变成 2 倍），各有 1 个素材；对手场上有巨斧袭击者（攻 1700），基本分 5700。

直接攻击时不能发动，要先攻击巨斧袭击者；变成 2 倍的攻击力到第 2 次攻击时还在：1300 + 1400 + 3000。 -/

def puzzle763 (lp : Nat) : State :=
  State.setup
    { monsters := [{ melomelodyTheBrassDjinn.toMonster with xyzMats := [(hunterDragon, false)] },
        { muzurhythmTheStringDjinn.toMonster with xyzMats := [(hyo, false)] }] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle763_line :
    (puzzle763 5700).isLethal [.ignite 0 [0] (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .quick 1 none [0], .pass, .pass, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle763_wins : (puzzle763 5700).Wins := by win_search

theorem puzzle763_lp5701 : ¬ (puzzle763 5701).Wins := by no_win_search

/-- 宝石商人：地属性通常怪兽战斗时攻击力·守备力上升 1000，直接攻击也可以，效果怪兽、别的属性不行；
牙城守护者：只有守备表示的自己怪兽被攻击时（里侧表示的翻开以后也算），守备力上升 1500；攻击表示的怪兽被攻击、直接攻击、自己攻击都不行。结果里攻击力后面接着守备力 -/
theorem puzzle763_merchant_rules :
    let s := fun (h : List Card) (m o : List Monster) (oh : List Card) =>
      State.setup { hand := h, monsters := m } { hand := oh, monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine ++ t.defsOf .mine, t.atksOf .opp ++ t.defsOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)));
    let k := gemMerchant; let w := summonedSkull.toMonster; let x := battleOx.toMonster;
    let g := strongholdGuardian; let z := giantSoldierOfStone; let y := axeRaider.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass];
    let p := [Action.pass, .pass]; let f := [Action.activate 0 none, .pass, .pass];
    let o := [Action.pass, .activate 0 none, .pass, .pass, .pass, .pass];
    [see (s [k] [x] [w] []) (a 0 (some 0) ++ f ++ p), see (s [k] [x] [] []) (a 0 none ++ f ++ p),
      see (s [k] [y] [w] []) (a 0 (some 0) ++ f ++ p),
      see (s [k] [summonedSkull.toMonster] [w] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [k] [k.toMonster] [w] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [] [x] [z.toMonster .faceDown] [k]) (a 0 (some 0) ++ o),
      see (s [] [w] [z.toMonster .faceDown] [g]) (a 0 (some 0) ++ o),
      see (s [] [w] [z.toMonster .defense] [g]) (a 0 (some 0) ++ o),
      see (s [] [w] [z.toMonster] [g]) (a 0 (some 0) ++ [.pass, .activate 0 none]),
      see (s [g] [x] [w] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [] [w] [] [g]) (a 0 none ++ [.pass, .activate 0 none])] =
    [some ([[8000, 7800], [2700, 2000], []], [["牛头人"], [], [], []]), some ([[8000, 5300], [2700, 2000], []],
      [["牛头人"], [], [], []]), some ([[8000, 7800], [2700, 2150], []], [["巨斧袭击者"], [], [], []]), none, none,
      some ([[6700, 8000], [1700, 1000], [2300, 3000]], [["牛头人"], ["岩石巨兵"], [], []]), some ([[7000, 8000],
      [2500, 1200], [1300, 3500]], [["恶魔召唤"], ["岩石巨兵"], [], []]), some ([[7000, 8000], [2500, 1200], [1300,
      3500]], [["恶魔召唤"], ["岩石巨兵"], [], []]), none, none, none] := by decide +kernel

/-- 熔岩谷炎人：自己战斗时取除 1 个超量素材上升 500，1 次战斗只能 1 次，别的怪兽战斗、没有素材不行，被攻击时也可以；星圣·鬼星团：自己的「星圣」怪兽战斗时上升 1000，直接攻击也可以，1 回合 1 次；
弦魔人 跃跃节奏：只有自己的「魔人」超量怪兽向对方怪兽攻击时，攻击力变成 2 倍，直接攻击、被攻击不行，按卡名 1 回合 1 次。结果最后是自己每只怪兽的超量素材数 -/
theorem puzzle763_rules :
    let s := fun (m o : List Monster) => State.setup { monsters := m } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.me.monsters.map (·.xyzMats.length)],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard)].map (·.map (·.name)));
    let z := fun (c x y : Card) => { c.toMonster with xyzMats := [(x, false), (y, false)] };
    let i := z lavalvalIgnis hyo axeRaider; let p := z constellarPraesepe axeRaider battleOx;
    let m := z muzurhythmTheStringDjinn hyo dragonZombie; let w := blueEyesWhiteDragon.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass];
    let q := fun j => [Action.quick 0 none [j], .pass, .pass]; let e := [Action.pass, .pass];
    let n := z melomelodyTheBrassDjinn hyo dragonZombie; let k := constellarAlgiedi.toMonster;
    [see (s [i] [w]) (a 0 (some 0) ++ q 0 ++ e), see (s [i] []) (a 0 none ++ q 1 ++ e),
      see (s [i] []) (a 0 none ++ [.quick 0 none [0], .pass, .quick 0 none [0]]),
      see (s [i, axeRaider.toMonster] []) (a 1 none ++ [.quick 0 none [0]]),
      see (s [{ i with xyzMats := [] }] []) (a 0 none ++ [.quick 0 none []]),
      see (s [axeRaider.toMonster] [i]) (a 0 (some 0) ++ [.pass, .quick 0 none [0], .pass, .pass] ++ e),
      see (s [p] [w]) (a 0 (some 0) ++ q 0 ++ e), see (s [p, k] [w]) (a 1 (some 0) ++ q 0 ++ e),
      see (s [p, k] []) (a 0 none ++ q 0 ++ e ++ [.attack 1 none, .pass, .pass, .quick 0 none [0]]),
      see (s [p, axeRaider.toMonster] []) (a 1 none ++ [.quick 0 none [0]]),
      see (s [m] [w]) (a 0 (some 0) ++ q 0 ++ e), see (s [m] []) (a 0 none ++ [.quick 0 none [0]]),
      see (s [m, n] [axeRaider.toMonster]) (a 1 (some 0) ++ q 0 ++ e),
      see (s [m, m] [w]) (a 1 (some 0) ++ [.quick 0 none [0], .pass, .quick 1 none [0]]),
      see (s [w] [m]) (a 0 (some 0) ++ [.pass, .quick 0 none [0]])] =
    [some ([[7300, 8000], [], [3000], []], [[], ["青眼白龙"]]), some ([[8000, 5700], [2300], [], [1]], [["熔岩谷炎人"],
      []]), none, none, none, some ([[7400, 8000], [], [2300], []], [[], ["熔岩谷炎人"]]), some ([[8000, 7600],
      [3400], [], [1]], [["星圣·鬼星团"], []]), some ([[7600, 8000], [2400], [3000], [1]], [["星圣·鬼星团"], ["青眼白龙"]]),
      none, none, some ([[8000, 8000], [], [], []], [[], []]), none, some ([[8000, 6900], [1500, 2800], [], [1,
      2]], [["弦魔人 跃跃节奏", "管魔人 迷迷旋律"], []]), none, none] := by decide +kernel

/-! ## 残局 764：突进战士

自己手卡有两张突进战士（自己的「战士」同调怪兽和对方怪兽进行战斗的伤害计算时，把这张卡从手卡送去墓地，那只怪兽的攻击力只在那次伤害计算时变成 2 倍；把墓地的这张卡除外，把自己墓地 1 只「同调士」怪兽加入手卡；各 1 回合 1 次），
盖放着雷破（丢弃 1 张手卡，破坏场上 1 张卡），墓地有废品同调士（攻 1300；召唤时把墓地 1 只 2 星以下的怪兽特殊召唤）和小龙（2 星，攻 600），额外卡组有废品战士（攻 2300）；
对手场上有巨斧袭击者（攻 1700）和盖放的反射镜力，基本分 2900。

雷破丢弃一张突进战士，破坏反射镜力，再从墓地换回废品同调士，同调召唤废品战士；另一张突进战士留给战斗，所以不能把巨斧袭击者先破坏掉：4600 − 1700。 -/

def puzzle764 (lp : Nat) : State :=
  State.setup
    { hand := [rushWarrior, rushWarrior], spellTraps := [raigekiBreak.toSet], grave := [junkSynchron, petitDragon],
      extra := [junkWarrior] }
    { lp, monsters := [axeRaider.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle764_line :
    (puzzle764 2900).isLethal [.activateSet 0 (some (.spellTrap .opp 0)) [0], .pass, .pass,
      .activateGrave 2 (some (.grave .mine 0)) [], .pass, .pass, .summon 1 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .extraSummon 0 [0, 1] false, .trigger 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .activate 0 none, .pass,
      .pass] = true := by decide +kernel

theorem puzzle764_wins : (puzzle764 2900).Wins := by win_search

theorem puzzle764_lp2901 : ¬ (puzzle764 2901).Wins := by no_win_search

/-- 突进战士：「战士」同调怪兽和对方怪兽战斗的伤害计算时，攻击力只在这次伤害计算时变成 2 倍（第 2 只攻击的怪兽没有变），直接攻击、不是同调怪兽、不是「战士」同调怪兽都不行，按卡名 1 回合 1 次；
墓地的效果只能把「同调士」怪兽加入手卡，也是 1 回合 1 次，但是和手卡的效果分开算。结果是（基本分和攻击力，自己的怪兽、对方的怪兽、自己的手卡、墓地） -/
theorem puzzle764_rules :
    let s := fun (h : List Card) (m o : List Monster) (oh g : List Card) =>
      State.setup { hand := h, monsters := m, grave := g } { hand := oh, monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)));
    let r := rushWarrior; let m := stardustAssaultWarrior.toMonster; let w := blueEyesWhiteDragon.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass];
    let f := [Action.activate 0 none, .pass, .pass];
    let g := fun i => Action.activateGrave i (some (.grave .mine 0));
    [see (s [r] [m] [w] [] []) (a 0 (some 0) ++ f), see (s [r] [m] [] [] []) (a 0 none ++ [.activate 0 none]),
      see (s [r] [junkSynchron.toMonster] [w] [] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [r] [armadesKeeperOfBoundaries.toMonster] [w] [] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [r, r] [m] [w] [] []) (a 0 (some 0) ++ [.activate 0 none, .pass, .activate 0 none]),
      see (s [] [axeRaider.toMonster] [m] [r] []) (a 0 (some 0) ++ [.pass, .activate 0 none, .pass, .pass]),
      see (s [r] [m, m] [w] [] []) (a 0 (some 0) ++ f ++ [.attack 1 none, .pass, .pass, .pass, .pass]),
      see (s [] [] [] [] [r, junkSynchron]) [g 0, .pass, .pass], see (s [] [] [] [] [r, axeRaider]) [g 0],
      see (s [] [] [] [] [r, r, junkSynchron, hyperSynchron])
        [.activateGrave 0 (some (.grave .mine 1)), .pass, .pass, .activateGrave 0 (some (.grave .mine 0))],
      see (s [r] [m] [w] [] [junkSynchron])
        (a 0 (some 0) ++ f ++ [.toMain2, .activateGrave 1 (some (.grave .mine 0)), .pass, .pass])] =
    [some ([[8000, 6800], [2100], []], [["星尘强袭战士"], [], [], ["突进战士"]]), none, none, none, none, some ([[5500,
      8000], [], [2100]], [[], ["星尘强袭战士"], [], ["巨斧袭击者"]]), some ([[8000, 4700], [2100, 2100], []], [["星尘强袭战士",
      "星尘强袭战士"], [], [], ["突进战士"]]), some ([[8000, 8000], [], []], [[], [], ["废品同调士"], []]), none, none,
      some ([[8000, 6800], [2100], []], [["星尘强袭战士"], [], ["废品同调士"], []])] := by decide +kernel

/-! ## 残局 765：注射天使 莉莉

自己基本分 3500，手卡有奇异三叶草（把手卡 1 只 4 星植物族怪兽送去墓地，自己 1 只怪兽这个回合可以作 2 次攻击）、豌豆战士（4 星植物族）和隐居者的猛毒药（自己回复 1200 基本分，或者给与对方 800 伤害），
场上有注射天使 莉莉（攻 400；这张卡进行战斗的伤害计算时 1 次，支付 2000 基本分，攻击力只在那次伤害计算时上升 3000）；对手场上有牛头人（攻 1700），基本分 5100。

两次战斗各能发动 1 次，要支付 4000 基本分，所以猛毒药用来回复：1700 + 3400。 -/

def puzzle765 (lp : Nat) : State :=
  State.setup
    { lp := 3500, hand := [wonderClover, beanSoldier, poisonOfTheOldMan], monsters := [injectionFairyLily.toMonster] }
    { lp, monsters := [battleOx.toMonster] }

theorem puzzle765_line :
    (puzzle765 5100).isLethal [.activate 0 (some (.monster .mine 0)) [0], .pass, .pass, .activate 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .quick 0 none [], .pass, .pass,
      .attack 0 none, .pass, .pass, .quick 0 none [], .pass, .pass] = true := by decide +kernel

theorem puzzle765_wins : (puzzle765 5100).Wins := by win_search

theorem puzzle765_lp5101 : ¬ (puzzle765 5101).Wins := by no_win_search

/-- 注射天使 莉莉：自己战斗的伤害计算时支付 2000 基本分上升 3000，直接攻击也可以，只到这次伤害计算；1 次战斗只能 1 次；基本分正好 2000 也能支付，但是马上就输了；别的怪兽战斗、攻击宣言时不行；
里侧表示被攻击、翻开以后也能发动。魔轰神 亚申维尔：把 1 张手卡送去墓地上升 600，没有手卡不行 -/
theorem puzzle765_rules :
    let s := fun (lp : Nat) (h : List Card) (m o : List Monster) =>
      State.setup { lp := lp, hand := h, monsters := m } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)));
    let l := injectionFairyLily; let y := l.toMonster; let w := blueEyesWhiteDragon.toMonster; let x := axeRaider;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass];
    let q := [Action.quick 0 none [], .pass, .pass]; let o := [Action.pass, .quick 0 none [], .pass, .pass];
    let c := fabledAshenveil.toMonster; let d := fun i => [Action.quick 0 none [i], .pass, .pass];
    [see (s 8000 [] [y] [w]) (a 0 (some 0) ++ q), see (s 8000 [] [y] []) (a 0 none ++ q),
      see (s 8000 [] [y] []) (a 0 none ++ [.quick 0 none [], .pass, .quick 0 none []]),
      see (s 2000 [] [y] []) (a 0 none ++ [.quick 0 none []]),
      see (s 1900 [] [y] []) (a 0 none ++ [.quick 0 none []]),
      see (s 8000 [] [y, x.toMonster] [w]) (a 1 (some 0) ++ [.quick 0 none []]),
      see (s 8000 [] [x.toMonster] [y]) (a 0 (some 0) ++ o),
      see (s 8000 [] [x.toMonster] [l.toMonster .faceDown]) (a 0 (some 0) ++ o),
      see (s 8000 [] [x.toMonster] [x.toMonster, l.toMonster .faceDown]) (a 0 (some 0) ++ [.pass, .quick 1 none []]),
      see (State.setup { monsters := [y], spellTraps := [compulsoryEvacuationDevice.toSet] } {})
        [.toBattle, .pass, .pass, .attack 0 none, .quick 0 none []],
      see (s 8000 [x] [c] [battleOx.toMonster]) (a 0 (some 0) ++ d 0),
      see (s 8000 [] [c] [battleOx.toMonster]) (a 0 (some 0) ++ [.quick 0 none [0]]),
      see (s 8000 [x, x] [c] []) (a 0 none ++ [.quick 0 none [1], .pass, .quick 0 none [0]]),
      see (s 8000 [x, l] [c] []) (a 0 none ++ d 1)] =
    [some ([[6000, 7600], [400], []], [["注射天使 莉莉"], [], [], []]), some ([[6000, 4600], [400], []], [["注射天使 莉莉"],
      [], [], []]), none, some ([[0, 8000], [400], []], [["注射天使 莉莉"], [], [], []]), none, none, some ([[6300,
      6000], [], [400]], [[], ["注射天使 莉莉"], [], ["巨斧袭击者"]]), some ([[8000, 6000], [1700], []], [["巨斧袭击者"], [],
      [], []]), none, none, some ([[8000, 7500], [1600], []], [["魔轰神 亚申维尔"], [], [], ["巨斧袭击者"]]), none, none,
      some ([[8000, 5800], [1600], []], [["魔轰神 亚申维尔"], [], ["巨斧袭击者"], ["注射天使 莉莉"]])] := by decide +kernel

/-! ## 残局 766：命运英雄 炸药人

自己基本分 1500，手卡和墓地各有一张命运英雄 炸药人（自己要受到战斗伤害的伤害计算时，把这张卡从手卡丢弃，那次战斗发生的对自己的战斗伤害变成 0，双方受到 1000 伤害；
把墓地的这张卡除外，自己 1 只「命运英雄」怪兽的攻击力上升 1000），场上有命运英雄 顽强人（攻 800）和命运英雄 破灭人（攻 1000）；对手场上有巨斧袭击者（攻 1700）和恶魔召唤（攻 2500），基本分 1300。

用顽强人撞比它强的怪兽，丢弃炸药人，1700 的战斗伤害变成 1000 的效果伤害，自己还剩 500：1000 + 300。 -/

def puzzle766 (lp : Nat) : State :=
  State.setup
    { lp := 1500, hand := [destinyHERODynatag], grave := [destinyHERODynatag],
      monsters := [destinyHEROCaptainTenacious.toMonster, destinyHEROFearMonger.toMonster] }
    { lp, monsters := [axeRaider.toMonster, summonedSkull.toMonster] }

theorem puzzle766_line :
    (puzzle766 1300).isLethal [.activateGrave 0 (some (.monster .mine 1)) [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .activate 0 none, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle766_wins : (puzzle766 1300).Wins := by win_search

theorem puzzle766_lp1301 : ¬ (puzzle766 1301).Wins := by no_win_search

/-- 命运英雄 炸药人：自己要受到战斗伤害时才能发动，不受战斗伤害，双方受到 1000 伤害，直接攻击、攻击守备表示的怪兽反而受到伤害时都可以；墓地的效果只能给「命运英雄」怪兽；
救援隔行人：只有自己的电子界族怪兽被攻击、要受到战斗伤害时，自己攻击时不行。结果最后两个是自己的墓地、对方的墓地 -/
theorem puzzle766_rules :
    let s := fun (h : List Card) (m o : List Monster) (oh g : List Card) =>
      State.setup { hand := h, monsters := m, grave := g } { hand := oh, monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave, t.opp.grave].map
          (·.map (·.name)));
    let d := destinyHERODynatag; let w := blueEyesWhiteDragon.toMonster; let x := axeRaider.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass];
    let f := [Action.activate 0 none, .pass, .pass]; let o := [Action.pass, .activate 0 none, .pass, .pass];
    let n := destinyHEROCaptainTenacious.toMonster; let r := rescueInterlacer; let y := robolady.toMonster;
    [see (s [d] [x] [w] [] []) (a 0 (some 0) ++ f), see (s [d] [x] [y] [] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [d] [x] [] [] []) (a 0 none ++ [.activate 0 none]), see (s [] [x] [] [d] []) (a 0 none ++ o),
      see (s [] [x] [giantSoldierOfStone.toMonster .defense] [d] []) (a 0 (some 0) ++ [.pass, .activate 0 none]),
      see (s [d] [x] [giantSoldierOfStone.toMonster .faceDown] [] []) (a 0 (some 0) ++ f),
      see (s [] [n, x] [] [] [d]) [.activateGrave 0 (some (.monster .mine 0)), .pass, .pass],
      see (s [] [n, x] [] [] [d]) [.activateGrave 0 (some (.monster .mine 1))],
      see (s [] [x] [draconnet.toMonster] [r] []) (a 0 (some 0) ++ o),
      see (s [] [x] [y] [r] []) (a 0 (some 0) ++ [.pass, .activate 0 none]),
      see (s [r] [draconnet.toMonster] [w] [] []) (a 0 (some 0) ++ [.activate 0 none])] =
    [some ([[7000, 7000], [], [3000]], [[], ["青眼白龙"], [], ["命运英雄 炸药人", "巨斧袭击者"], []]), none, none, some ([[7000,
      7000], [1700], []], [["巨斧袭击者"], [], [], [], ["命运英雄 炸药人"]]), none, some ([[7000, 7000], [1700], [1300]],
      [["巨斧袭击者"], ["岩石巨兵"], [], ["命运英雄 炸药人"], []]), some ([[8000, 8000], [1800, 1700], []], [["命运英雄 顽强人",
      "巨斧袭击者"], [], [], [], []]), none, some ([[8000, 8000], [1700], []], [["巨斧袭击者"], [], [], [], ["救援隔行人",
      "网络小龙"]]), none, none] := by decide +kernel

/-! ## 残局 767：九十九斩

自己手卡有九十九斩（自己怪兽向比它攻击力高的怪兽攻击的伤害计算时才能发动，攻击力只在那次伤害计算时上升双方基本分的差）和隐居者的猛毒药（自己回复 1200 基本分，或者给与对方 800 伤害），
场上有双生精灵（攻 1900）和巨斧袭击者（攻 1700）；对手场上有青眼白龙（攻 3000）和杂耍猴子（攻 1000），基本分 5050。

先给与的伤害让双方基本分的差也变大，等于算两遍：800 + 900 之后对手剩 3350，差是 4650，最后一击是 1700 + 4650 − 3000 = 3350。 -/

def puzzle767 (lp : Nat) : State :=
  State.setup
    { hand := [tsukumoSlash, poisonOfTheOldMan], monsters := [geminiElf.toMonster, axeRaider.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, acrobatMonkey.toMonster] }

theorem puzzle767_line :
    (puzzle767 5050).isLethal [.activate 1 (some (.alt 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 1), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .activate 0 none, .pass,
      .pass] = true := by decide +kernel

theorem puzzle767_wins : (puzzle767 5050).Wins := by win_search

theorem puzzle767_lp5051 : ¬ (puzzle767 5051).Wins := by no_win_search

/-- 刚鬼 铁爪手：「刚鬼」怪兽和对方怪兽战斗时上升 500，直到回合结束时不受对方的效果影响（对方发动反射镜力，只有另一只被破坏）；直接攻击、不是「刚鬼」怪兽不行，按卡名 1 回合 1 次；
从场上送去墓地时检索「刚鬼 铁爪手」以外的「刚鬼」卡，和手卡的效果各算各的 -/
theorem puzzle767_gouki_rules :
    let s := fun (h : List Card) (m o : List Monster) (t : List SetCard) (d : List Card) =>
      State.setup { hand := h, monsters := m, deck := d } { monsters := o, spellTraps := t };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)));
    let k := goukiIronClaw; let x := goukiSuprex.toMonster; let w := battleOx.toMonster; let y := axeRaider.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass]; let p := [Action.pass, .pass];
    let f := [Action.activate 0 none, .pass, .pass]; let q := mirrorForce.toSet;
    [see (s [k] [x] [w] [] []) (a 0 (some 0) ++ f ++ p), see (s [k] [x] [] [] []) (a 0 none ++ [.activate 0 none]),
      see (s [k] [y] [w] [] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [k, k] [x] [w] [] []) (a 0 (some 0) ++ [.activate 0 none, .pass, .activate 0 none]),
      see (s [k] [x, y] [w] [q] [])
        (a 0 (some 0) ++ f ++ p ++ [.attack 1 none, .pass, .activateSet 0 none, .pass, .pass]),
      see (s [] [x, y] [w] [q] []) (a 0 (some 0) ++ p ++ [.attack 1 none, .pass, .activateSet 0 none, .pass, .pass]),
      see (s [offeringsToTheDoomed] [k.toMonster] [] [] [axeRaider, k, goukiHeadbatt])
        [.activate 0 (some (.monster .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
          .choose (some (.deck 2 false))],
      see (s [k, offeringsToTheDoomed] [x, k.toMonster] [w] [] [goukiHeadbatt])
        (a 0 (some 0) ++ f ++ p ++ [.toMain2, .activate 0 (some (.monster .mine 1)), .pass, .pass, .trigger 0 none,
          .pass, .pass, .choose (some (.deck 0 false))])] =
    [some ([[8000, 7400], [2300], []], [["刚鬼 过肩摔霸王龙"], [], [], ["刚鬼 铁爪手"]]), none, none, none, some ([[8000,
      7400], [2300], []], [["刚鬼 过肩摔霸王龙"], [], [], ["刚鬼 铁爪手", "巨斧袭击者"]]), some ([[8000, 7900], [], []], [[],
      [], [], ["刚鬼 过肩摔霸王龙", "巨斧袭击者"]]), some ([[8000, 8000], [], []], [[], [], ["刚鬼 头锤蝙蝠"], ["刚鬼 铁爪手",
      "给死者的供物"]]), some ([[8000, 7400], [2300], []], [["刚鬼 过肩摔霸王龙"], [], ["刚鬼 头锤蝙蝠"], ["刚鬼 铁爪手", "刚鬼 铁爪手",
      "给死者的供物"]])] := by decide +kernel

/-- 九十九斩：双方基本分不同、自己的怪兽向攻击力更高的怪兽攻击的伤害计算时，从手卡、盖放着都能发动，自己的基本分低也一样上升差的数值；
基本分相同、对方的怪兽攻击力更低、直接攻击、主要阶段都不能发动；1 回合只能发动 1 张 -/
theorem puzzle767_rules :
    let s := fun (lp foe : Nat) (h : List Card) (m o : List Monster) (t : List SetCard) =>
      State.setup { lp := lp, hand := h, monsters := m, spellTraps := t } { lp := foe, monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)));
    let k := tsukumoSlash; let x := axeRaider.toMonster; let w := blueEyesWhiteDragon.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass];
    let f := [Action.activate 0 none, .pass, .pass];
    [see (s 8000 5000 [k] [x] [w] []) (a 0 (some 0) ++ f),
      see (s 5000 8000 [k] [x] [w] []) (a 0 (some 0) ++ f),
      see (s 8000 8000 [k] [x] [w] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s 8000 5000 [k] [w] [x] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s 8000 5000 [k] [x] [] []) (a 0 none ++ [.activate 0 none]),
      see (s 8000 5000 [k] [x] [w] []) [.activate 0 none],
      see (s 8000 5000 [k, k] [x, x] [w] [])
        (a 0 (some 0) ++ [.activate 0 none, .pass, .activate 0 none]),
      see (s 8000 5000 [] [x] [w] [k.toSet]) (a 0 (some 0) ++ [.activateSet 0 none, .pass, .pass])] =
    [some ([[8000, 3300], [1700], []], [["巨斧袭击者"], [], [], ["九十九斩"]]), some ([[5000, 6300], [1700], []],
      [["巨斧袭击者"], [], [], ["九十九斩"]]), none, none, none, none, none, some ([[8000, 3300], [1700], []],
      [["巨斧袭击者"], [], [], ["九十九斩"]])] := by decide +kernel

/-! ## 残局 768：淘气仙星·卡罗贝恩

自己手卡有两张淘气仙星·卡罗贝恩（5 星，攻 2000；自己场上没有怪兽或者只有「淘气仙星」怪兽的话，从手卡特殊召唤；自己的「淘气仙星」怪兽和对方怪兽进行战斗的从伤害步骤开始时到伤害计算前，把这张卡从手卡送去墓地，
那只怪兽的攻击力上升原本攻击力数值；1 回合只能使用其中 1 个效果 1 次）和欧尼斯特，场上有淘气仙星·蒂瓦丽迪丝（攻 1800）；对手场上有青眼白龙（攻 3000），基本分 4000。

特殊召唤的话手卡的效果就不能用了，所以解放蒂瓦丽迪丝上级召唤卡罗贝恩：2000 + 2000 + 3000 − 3000。 -/

def puzzle768 (lp : Nat) : State :=
  State.setup
    { hand := [trickstarCorobane, trickstarCorobane, honest], monsters := [trickstarDivaridis.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle768_line :
    (puzzle768 4000).isLethal [.summon 0 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .activate 0 none, .pass, .activate 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle768_wins : (puzzle768 4000).Wins := by win_search

theorem puzzle768_lp4001 : ¬ (puzzle768 4001).Wins := by no_win_search

/-- 淘气仙星·卡罗贝恩：「淘气仙星」怪兽和对方怪兽战斗时上升原本的攻击力，直接攻击、不是「淘气仙星」怪兽不行；场上没有怪兽或者只有「淘气仙星」怪兽时从手卡特殊召唤；
两个效果合起来 1 回合 1 次，对方的那一张另外算 -/
theorem puzzle768_rules :
    let s := fun (h : List Card) (m o : List Monster) (oh : List Card) =>
      State.setup { hand := h, monsters := m } { hand := oh, monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)));
    let k := trickstarCorobane; let x := trickstarDivaridis.toMonster; let w := blueEyesWhiteDragon.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass]; let p := [Action.pass, .pass];
    let f := [Action.activate 0 none, .pass, .pass]; let r := [Action.rise false 0 none, .pass, .pass];
    [see (s [k] [x] [w] []) (a 0 (some 0) ++ f ++ p), see (s [k] [x] [] []) (a 0 none ++ [.activate 0 none]),
      see (s [k] [axeRaider.toMonster] [w] []) (a 0 (some 0) ++ [.activate 0 none]), see (s [k] [] [w] []) r,
      see (s [k, k] [] [w] []) (r ++ a 0 (some 0) ++ [.activate 0 none]),
      see (s [k, k] [] [w] []) (r ++ [.rise false 0 none]),
      see (s [k] [k.toMonster] [w] []) (a 0 (some 0) ++ f ++ p),
      see (s [k, k] [x] [w] []) (a 0 (some 0) ++ [.activate 0 none, .pass, .activate 0 none]),
      see (s [k, k] [x] [w] []) (a 0 (some 0) ++ f ++ p ++ [.toMain2, .rise false 0 none]),
      see (s [k, k] [x] [w] []) (a 0 (some 0) ++ p ++ p ++ [.toMain2] ++ r),
      see (s [k] [] [k.toMonster] [k]) (r ++ a 0 (some 0) ++ [.pass, .activate 0 none, .pass, .pass] ++ p)] =
    [some ([[8000, 7400], [3600], []], [["淘气仙星·蒂瓦丽迪丝"], [], [], []]), none, none, some ([[8000, 8000], [2000],
      [3000]], [["淘气仙星·卡罗贝恩"], ["青眼白龙"], [], []]), none, none, some ([[8000, 7000], [4000], []], [["淘气仙星·卡罗贝恩"],
      [], [], []]), none, none, some ([[6800, 8000], [2000], [3000]], [["淘气仙星·卡罗贝恩"], ["青眼白龙"], ["淘气仙星·卡罗贝恩"],
      []]), some ([[6000, 8000], [], [4000]], [[], ["淘气仙星·卡罗贝恩"], [], []])] := by decide +kernel

/-! ## 残局 769：对手的护盾战士和守卫竹篱

自己手卡有 D.D.乌鸦（从手卡丢弃，把对方墓地 1 张卡除外）和大木人18（攻 1600），场上有巨斧袭击者（攻 1700）和双生精灵（攻 1900）；对手场上有宝石骑士·黄碧（攻 1600），
墓地有护盾战士（伤害计算时，把墓地的这张卡除外，自己的怪兽不会被那次战斗破坏），手卡有守卫竹篱（伤害计算时，把这张卡从手卡送去墓地，自己的怪兽不会被那次战斗破坏，攻击力直到回合结束时变成一半），基本分 3600。

先除外护盾战士，对手就只能挡住一次；用守卫竹篱的话黄碧的攻击力变成 800，反而多受到伤害：900 + 1100 + 1600，不用的话是 100 + 1900 + 1600，一样多。 -/

def puzzle769 (lp : Nat) : State :=
  State.setup
    { hand := [dDCrow, inpachi], monsters := [axeRaider.toMonster, geminiElf.toMonster] }
    { lp, monsters := [gemKnightTourmaline.toMonster], grave := [shieldWarrior], hand := [hedgeGuard] }

theorem puzzle769_line :
    (puzzle769 3600).isLethal [.activate 0 (some (.grave .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .activate 0 none, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle769_wins : (puzzle769 3600).Wins := by win_search

theorem puzzle769_lp3601 : ¬ (puzzle769 3601).Wins := by no_win_search

/-- 护盾战士：伤害计算时从墓地除外，自己的怪兽不会被这次战斗破坏，下一次战斗就不行了；攻击宣言时、直接攻击自己时不能发动；守卫竹篱：不会被战斗破坏，攻击力变成一半，直接攻击时也可以；
紫炎的寄子：「六武众」怪兽和对方怪兽战斗时，这个回合不会被战斗破坏，直接攻击、不是「六武众」怪兽不行。结果是（基本分和攻击力，自己的怪兽、对方的怪兽、自己的墓地、对方除外的卡） -/
theorem puzzle769_rules :
    let s := fun (h : List Card) (m o : List Monster) (og : List Card) =>
      State.setup { hand := h, monsters := m } { grave := og, monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.banished].map
          (·.map (·.name)));
    let k := shieldWarrior; let g := hedgeGuard; let v := shiensSquire; let x := axeRaider.toMonster;
    let w := blueEyesWhiteDragon.toMonster; let y := gemKnightTourmaline.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass];
    let f := [Action.activate 0 none, .pass, .pass]; let o := [Action.pass, .activateGrave 0 none, .pass, .pass];
    let z := legendarySixSamuraiMizuho.toMonster;
    [see (s [] [x] [y] [k]) (a 0 (some 0) ++ o),
      see (s [] [x, x] [y] [k]) (a 0 (some 0) ++ o ++ [.attack 1 (some 0), .pass, .pass, .pass, .pass]),
      see (State.setup { monsters := [x] }
        { grave := [k], monsters := [y], spellTraps := [compulsoryEvacuationDevice.toSet] })
        ((a 0 (some 0)).take 4 ++ [.pass, .activateGrave 0 none]),
      see (s [] [x] [] [k]) (a 0 none ++ [.pass, .activateGrave 0 none]),
      see (s [g] [x] [w] []) (a 0 (some 0) ++ f), see (s [g] [y] [] []) (a 0 none ++ f),
      see (s [v] [z] [w] []) (a 0 (some 0) ++ f), see (s [v] [x] [w] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [v] [z] [] []) (a 0 none ++ [.activate 0 none])] =
    [some ([[8000, 7900], [1700], [1600]], [["巨斧袭击者"], ["宝石骑士·黄碧"], [], ["护盾战士"]]), some ([[8000, 7800], [1700,
      1700], []], [["巨斧袭击者", "巨斧袭击者"], [], [], ["护盾战士"]]), none, none, some ([[5850, 8000], [850], [3000]],
      [["巨斧袭击者"], ["青眼白龙"], ["守卫竹篱"], []]), some ([[8000, 7200], [800], []], [["宝石骑士·黄碧"], [], ["守卫竹篱"], []]),
      some ([[6600, 8000], [1600], [3000]], [["真六武众-瑞穂"], ["青眼白龙"], ["紫炎的寄子"], []]), none, none] := by decide +kernel

/-! ## 残局 770：幻想之见习魔导师

自己手卡有幻想之见习魔导师（6 星，攻 2000；丢弃 1 张手卡，从手卡特殊召唤；其他的自己的暗属性·魔法师族怪兽和对方怪兽进行战斗的伤害计算时，把手卡·场上的这张卡送去墓地，
那只怪兽的攻击力·守备力只在那次伤害计算时上升 2000）和埴轮，场上有黑魔术师（攻 2500）和时间魔人 独眼死灵师（攻 800）；对手场上有巨斧袭击者和牛头人（都是攻 1700），基本分 3900。

见习魔导师从手卡特殊召唤，自己先攻击一次，再从场上送去墓地：300 + 2800 + 800。 -/

def puzzle770 (lp : Nat) : State :=
  State.setup
    { hand := [apprenticeIllusionMagician, haniwa],
      monsters := [darkMagician.toMonster, necrolancerTheTimeLord.toMonster], deck := [darkMagician] }
    { lp, monsters := [axeRaider.toMonster, battleOx.toMonster] }

theorem puzzle770_line :
    (puzzle770 3900).isLethal [.proc 0 false [0], .pass, .pass, .pass, .toBattle, .pass, .pass,
      .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .quick 2 none [2],
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle770_wins : (puzzle770 3900).Wins := by win_search

theorem puzzle770_lp3901 : ¬ (puzzle770 3901).Wins := by no_win_search

/-- 幻想之见习魔导师：别的自己的暗属性·魔法师族怪兽和对方怪兽战斗的伤害计算时，从手卡、场上都能发动，攻击力·守备力只在这次伤害计算时上升 2000；直接攻击、场上的自己战斗、里侧表示的自己不行，手卡的那张可以给场上的同名怪兽用；
可以丢弃 1 张手卡从手卡特殊召唤，再检索黑魔术师；没有别的手卡不行。结果里攻击力后面接着守备力 -/
theorem puzzle770_rules :
    let s := fun (h : List Card) (m o : List Monster) (oh d : List Card) =>
      State.setup { hand := h, monsters := m, deck := d } { hand := oh, monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine ++ t.defsOf .mine, t.atksOf .opp ++ t.defsOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)));
    let k := apprenticeIllusionMagician; let w := blueEyesWhiteDragon.toMonster; let x := darkMagician.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass];
    let f := [Action.activate 0 none, .pass, .pass]; let q := [Action.quick 0 none [0], .pass, .pass];
    [see (s [k] [x] [w] [] []) (a 0 (some 0) ++ f), see (s [k] [x] [] [] []) (a 0 none ++ [.activate 0 none]),
      see (s [k] [axeRaider.toMonster] [w] [] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [] [k.toMonster, x] [w] [] []) (a 1 (some 0) ++ q),
      see (s [] [k.toMonster, x] [w] [] []) (a 0 (some 0) ++ [.quick 0 none [0]]),
      see (s [] [k.toMonster .faceDown, x] [w] [] []) (a 1 (some 0) ++ [.quick 0 none [0]]),
      see (s [k] [k.toMonster] [w] [] []) (a 0 (some 0) ++ f),
      see (s [k, haniwa] [] [] [] [axeRaider, darkMagician])
        [.proc 0 false [0], .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))],
      see (s [k] [] [] [] []) [.proc 0 false []],
      see (s [] [w] [x] [k] []) (a 0 (some 0) ++ [.pass, .activate 0 none, .pass, .pass]),
      see (s [] [w] [darkMagician.toMonster .faceDown] [k] [])
        (a 0 (some 0) ++ [.pass, .activate 0 none, .pass, .pass]),
      see (s [k] [k.toMonster, x] [w] [] [])
        (a 1 (some 0) ++ [.quick 0 none [0], .pass, .activate 0 none, .pass, .pass])] =
    [some ([[8000, 6500], [2500, 2100], []], [["黑魔术师"], [], [], ["幻想之见习魔导师"]]), none, none, some ([[8000, 6500],
      [2500, 2100], []], [["黑魔术师"], [], [], ["幻想之见习魔导师"]]), none, none, some ([[8000, 7000], [2000, 1700], []],
      [["幻想之见习魔导师"], [], [], ["幻想之见习魔导师"]]), some ([[8000, 8000], [2000, 1700], []], [["幻想之见习魔导师"], [],
      ["黑魔术师"], ["埴轮"]]), none, some ([[6500, 8000], [], [2500, 2100]], [[], ["黑魔术师"], [], ["青眼白龙"]]),
      some ([[6900, 8000], [3000, 2500], [2500, 2100]], [["青眼白龙"], ["黑魔术师"], [], []]), some ([[8000, 4500],
      [2500, 2100], []], [["黑魔术师"], [], [], ["幻想之见习魔导师", "幻想之见习魔导师"]])] := by decide +kernel

/-- 武神器-羽羽斩：兽战士族「武神」怪兽和对方怪兽战斗时，攻击力变成原本攻击力的 2 倍（武神器-八握让它能攻击 2 次也不影响），直接攻击、别的种族不行；
幻奏的音女 丝可尔：对方怪兽的攻击力·守备力变成 0，已经是 0 的、直接攻击不行，里侧守备表示的怪兽翻开以后守备力也变成 0，第 2 张没有东西可变 -/
theorem puzzle770_bujin_rules :
    let s := fun (h : List Card) (m o : List Monster) (oh : List Card) =>
      State.setup { hand := h, monsters := m } { hand := oh, monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine ++ t.defsOf .mine, t.atksOf .opp ++ t.defsOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)));
    let k := bujingiCrane; let w := blueEyesWhiteDragon.toMonster; let y := bujinYamato.toMonster;
    let c := scoreTheMelodiousDiva; let u := ariaTheMelodiousDiva.toMonster;
    let a := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass];
    let f := [Action.activate 0 none, .pass, .pass]; let o := [Action.pass, .activate 0 none, .pass, .pass];
    [see (s [k] [y] [w] []) (a 0 (some 0) ++ f), see (s [k] [y] [] []) (a 0 none ++ [.activate 0 none]),
      see (s [k] [k.toMonster] [w] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [bujingiSwallow, k] [y] [w] [])
        ([.activate 0 (some (.monster .mine 0)), .pass, .pass] ++ a 0 (some 0) ++ f),
      see (s [] [axeRaider.toMonster] [y] [k]) (a 0 (some 0) ++ o), see (s [c] [u] [w] []) (a 0 (some 0) ++ f),
      see (s [c] [u] [giantSoldierOfStone.toMonster .faceDown] []) (a 0 (some 0) ++ f),
      see (s [c] [u] [chaosNecromancer.toMonster] []) (a 0 (some 0) ++ [.activate 0 none]),
      see (s [c] [u] [] []) (a 0 none ++ [.activate 0 none]), see (s [] [w] [u] [c]) (a 0 (some 0) ++ o),
      see (s [c, c] [u] [w] []) (a 0 (some 0) ++ [.activate 0 none, .pass, .activate 0 none, .pass, .pass])] =
    [some ([[8000, 7400], [1800, 200], []], [["武神-倭"], [], [], []]), none, none, some ([[8000, 7400], [1800,
      200], []], [["武神-倭"], [], [], []]), some ([[6100, 8000], [], [1800, 200]], [[], ["武神-倭"], [], []]),
      some ([[8000, 6400], [1600, 1200], []], [["幻奏的音女 阿莉娅"], [], [], []]), some ([[8000, 8000], [1600, 1200],
      []], [["幻奏的音女 阿莉娅"], [], [], []]), none, none, some ([[6400, 8000], [], [1600, 1200]], [[], ["幻奏的音女 阿莉娅"],
      [], []]), some ([[8000, 6400], [1600, 1200], []], [["幻奏的音女 阿莉娅"], [], [], []])] := by decide +kernel

/-! ## 残局 771：传说的发条

自己手卡有传说的发条（自己场上表侧表示的「发条」怪兽全部变成里侧守备表示），场上有发条猫咪（攻 800；1 回合 1 次，让对方场上 1 只怪兽回到手卡）和巨斧袭击者（攻 1700）；
对手场上有青眼白龙（攻 3000）和恶魔召唤（攻 2500），基本分 2500。

发条猫咪变成里侧守备表示再反转召唤，就又能用一次效果，两只怪兽都弹回手卡：800 + 1700。 -/

def puzzle771 (lp : Nat) : State :=
  State.setup
    { hand := [legendaryWindUpKey], monsters := [windUpKitten.toMonster, axeRaider.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster] }

theorem puzzle771_line :
    (puzzle771 2500).isLethal [.ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .activate 0 none, .pass,
      .pass, .changePosition 0, .pass, .pass, .ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle771_wins : (puzzle771 2500).Wins := by win_search

theorem puzzle771_lp2501 : ¬ (puzzle771 2501).Wins := by no_win_search

/-- 传说的发条：只把自己场上表侧表示的「发条」怪兽变成里侧守备表示，对方的「发条」怪兽不变，没有能变的不能发动；发条猫咪变成里侧以后再反转，「1 回合 1 次」的效果又能用了；
这回合召唤的发条猫咪变成里侧以后不能马上反转召唤。结果是（自己的怪兽、对方的怪兽、自己的手卡、墓地，双方怪兽的表示形式） -/
theorem puzzle771_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let k := legendaryWindUpKey; let c := windUpKitten.toMonster; let d := windUpSoldier.toMonster;
    let w := summonedSkull.toMonster; let x := axeRaider.toMonster;
    let p := [Action.pass, .pass];
    let s := fun (m o : List Monster) => State.setup { hand := [k], monsters := m } { monsters := o };
    let u := [Action.activate 0 none, .pass, .pass]; let b := Action.ignite 0 [] (some (.monster .opp 0));
    [see (s [c, x] [w, d]) u, see (s [x] [w]) u, see (s [windUpKitten.toMonster .faceDown] [w]) u,
      see (s [c] [w, x]) ([b] ++ p ++ [b]),
      see (s [c] [w, x]) ([b] ++ p ++ u ++ [.changePosition 0] ++ p ++ [b] ++ p),
      see (State.setup { hand := [k, windUpKitten] } { monsters := [w] })
        ([.summon 1 []] ++ p ++ u ++ [.changePosition 0])] =
    [some ([["发条猫咪", "巨斧袭击者"], ["恶魔召唤", "发条士兵"], [], ["传说的发条"]], [[.faceDown, .attack], [.attack, .attack]]),
      none, none, none, some ([["发条猫咪"], [], [], ["传说的发条"]], [[.attack], []]), none] := by decide +kernel

/-! ## 残局 772：日全食之书

自己手卡有日全食之书（场上的表侧表示怪兽全部变成里侧守备表示），场上有表侧表示的影依龙（攻 1900；反转时让对方场上 1 张卡回到手卡）和影依蜥蜴（攻 1800；反转时破坏场上 1 只怪兽）；
对手场上有青眼究极龙（攻 4500）和青眼白龙（攻 3000），基本分 3700。

两只「影依」怪兽先变成里侧守备表示，再反转召唤，各处理掉一只：1900 + 1800。 -/

def puzzle772 (lp : Nat) : State :=
  State.setup
    { hand := [bookOfEclipse], monsters := [shaddollDragon.toMonster, shaddollSquamata.toMonster] }
    { lp, monsters := [blueEyesUltimateDragon.toMonster, blueEyesWhiteDragon.toMonster] }

theorem puzzle772_line :
    (puzzle772 3700).isLethal [.activate 0 none, .pass, .pass, .changePosition 0,
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .changePosition 1, .trigger 0 (some (.monster .opp 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle772_wins : (puzzle772 3700).Wins := by win_search

theorem puzzle772_lp3701 : ¬ (puzzle772 3701).Wins := by no_win_search

/-- 日全食之书：场上的表侧表示怪兽全部变成里侧守备表示，连接怪兽不变，只有连接怪兽、只有里侧表示的怪兽时不能发动；自己的怪兽可以再反转召唤，去攻击里侧守备表示的青眼白龙（守备力 2500，翻开以后留在场上）；
迎击准备：双方表侧表示的战士族、魔法师族怪兽都可以选，别的种族、里侧表示的不行 -/
theorem puzzle772_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let e := bookOfEclipse; let r := readyForIntercepting.toSet; let w := blueEyesWhiteDragon.toMonster;
    let x := axeRaider.toMonster; let l := trafficGhost.toMonster;
    let p := [Action.pass, .pass];
    let s := fun (m o : List Monster) => State.setup { hand := [e], monsters := m } { monsters := o };
    let v := fun (m o : List Monster) => State.setup { spellTraps := [r], monsters := m } { monsters := o };
    let u := [Action.activate 0 none, .pass, .pass];
    let h := fun d i => [Action.activateSet 0 (some (.monster d i)), .pass, .pass];
    [see (s [x, darkMagician.toMonster .defense] [w, l]) u, see (s [] [w]) u, see (s [] [l]) u,
      see (s [axeRaider.toMonster .faceDown] [axeRaider.toMonster .faceDown]) u,
      see (s [x] [w]) (u ++ [.changePosition 0] ++ p ++ [.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p),
      see (v [x] [darkMagician.toMonster]) (h .opp 0), see (v [x] [w]) (h .mine 0), see (v [x] [w]) (h .opp 0),
      see (v [] [axeRaider.toMonster .faceDown, x]) (h .opp 0)] =
    [some ([["巨斧袭击者", "黑魔术师"], ["青眼白龙", "流量幽灵"], [], ["日全食之书"]], [[.faceDown, .faceDown], [.faceDown,
      .attack]]), some ([[], ["青眼白龙"], [], ["日全食之书"]], [[], [.faceDown]]), none, none, some ([["巨斧袭击者"],
      ["青眼白龙"], [], ["日全食之书"]], [[.attack], [.defense]]), some ([["巨斧袭击者"], ["黑魔术师"], [], ["迎击准备"]],
      [[.attack], [.faceDown]]), some ([["巨斧袭击者"], ["青眼白龙"], [], ["迎击准备"]], [[.faceDown], [.attack]]), none,
      none] := by decide +kernel

/-- 反转时：影依龙让对方场上的 1 张卡回到手卡（魔法、陷阱也可以），影依蜥蜴破坏场上 1 只怪兽（自己也可以选），影依猎鹰把墓地的「影依」怪兽里侧守备表示特殊召唤（同名的不行），
影灵之翼 文蒂从卡组特殊召唤（`true` 是里侧守备表示，`false` 是表侧守备表示），影依巫女 艾莉娅儿特殊召唤除外的「影依」怪兽 -/
theorem puzzle772_shaddoll_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let d := shaddollDragon; let q := shaddollSquamata; let f := shaddollFalco; let g := reeshaddollWendi;
    let n := naelshaddollAriel; let w := blueEyesWhiteDragon.toMonster;
    let m := fun (c : Card) => State.setup
      { monsters := [c.toMonster .faceDown], grave := [d, f, n], deck := [q, d],
        banished := [q] } { monsters := [w], spellTraps := [mirrorForce.toSet] };
    let t := fun (x : Option Target) => [Action.changePosition 0, .trigger 0 x, .pass, .pass];
    [see (m d) (t (some (.monster .opp 0))), see (m d) (t (some (.spellTrap .opp 0))),
      see (m q) (t (some (.monster .opp 0))), see (m q) (t (some (.monster .mine 0))),
      see (m f) (t (some (.grave .mine 0))), see (m f) (t (some (.grave .mine 1))),
      see (m g) (t none ++ [.choose (some (.deck 0 true))]), see (m g) (t none ++ [.choose (some (.deck 0 false))]),
      see (m n) (t (some (.banished .mine 0)))] =
    [some ([["影依龙"], [], [], ["影依龙", "影依猎鹰", "影依巫女 艾莉娅儿"]], [[.attack], []]), some ([["影依龙"], ["青眼白龙"], [],
      ["影依龙", "影依猎鹰", "影依巫女 艾莉娅儿"]], [[.attack], [.attack]]), some ([["影依蜥蜴"], [], [], ["影依龙", "影依猎鹰",
      "影依巫女 艾莉娅儿"]], [[.attack], []]), some ([[], ["青眼白龙"], [], ["影依龙", "影依猎鹰", "影依巫女 艾莉娅儿", "影依蜥蜴"]], [[],
      [.attack]]), some ([["影依猎鹰", "影依龙"], ["青眼白龙"], [], ["影依猎鹰", "影依巫女 艾莉娅儿"]], [[.attack, .faceDown],
      [.attack]]), none, some ([["影灵之翼 文蒂", "影依蜥蜴"], ["青眼白龙"], [], ["影依龙", "影依猎鹰", "影依巫女 艾莉娅儿"]], [[.attack,
      .faceDown], [.attack]]), some ([["影灵之翼 文蒂", "影依蜥蜴"], ["青眼白龙"], [], ["影依龙", "影依猎鹰", "影依巫女 艾莉娅儿"]],
      [[.attack, .defense], [.attack]]), some ([["影依巫女 艾莉娅儿", "影依蜥蜴"], ["青眼白龙"], [], ["影依龙", "影依猎鹰",
      "影依巫女 艾莉娅儿"]], [[.attack, .defense], [.attack]])] := by decide +kernel

/-! ## 残局 773：影依融合

自己手卡有影依融合（把手卡·场上的怪兽作为素材，融合召唤 1 只「影依」融合怪兽）、影依蜥蜴（被卡的效果送去墓地时，把卡组 1 张别的「影依」卡送去墓地）和钻石龙（光属性），
卡组有影依龙（被卡的效果送去墓地时，破坏场上 1 张魔法·陷阱卡）、影依兽（被卡的效果送去墓地时，抽 1 张）和火球（给与对方 500 伤害），额外卡组有神影依·拿非利（攻 2800；特殊召唤成功时，把卡组 1 张「影依」卡送去墓地）；
对手场上有巨斧袭击者（攻 1700）和盖放的反射镜力，基本分 1600。

影依蜥蜴和拿非利各把一张「影依」怪兽送去墓地：影依龙破坏反射镜力，影依兽抽到火球：1100 + 500。 -/

def puzzle773 (lp : Nat) : State :=
  State.setup
    { hand := [shaddollFusion, shaddollSquamata, hyozanryu], deck := [shaddollDragon, shaddollBeast, hinotama],
      extra := [elShaddollConstruct] }
    { lp, monsters := [axeRaider.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle773_line :
    (puzzle773 1600).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false .main)),
      .trigger 0 none, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .choose (some (.deck 0 false)), .trigger 0 (some (.spellTrap .opp 0)), .trigger 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle773_wins : (puzzle773 1600).Wins := by win_search

theorem puzzle773_lp1601 : ¬ (puzzle773 1601).Wins := by no_win_search

/-- 被卡的效果送去墓地时（用愚蠢的埋葬）：影依龙破坏场上 1 张魔法·陷阱卡，影依蜥蜴再把卡组的影依龙送去墓地，影依猎鹰把自己里侧守备表示特殊召唤（这回合不能反转召唤），影灵之翼 文蒂从卡组里侧守备表示特殊召唤，
影依巫女 艾莉娅儿把双方墓地最多 3 张卡除外；被战斗破坏的影依龙不能发动；反转的效果和送去墓地的效果合起来 1 回合 1 次 -/
theorem puzzle773_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let d := shaddollDragon; let q := shaddollSquamata; let f := shaddollFalco; let g := reeshaddollWendi;
    let n := naelshaddollAriel; let w := blueEyesWhiteDragon.toMonster; let p := [Action.pass, .pass];
    let b := fun (c : Card) => State.setup { hand := [foolishBurial], deck := [c, d, q], grave := [axeRaider] }
      { monsters := [w], spellTraps := [mirrorForce.toSet], grave := [axeRaider, battleOx] };
    let u := [Action.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))];
    [see (b d) (u ++ [.trigger 0 (some (.spellTrap .opp 0))] ++ p),
      see (b q) (u ++ [.trigger 0 none] ++ p ++ [.choose (some (.deck 0 false))]),
      see (b f) (u ++ [.trigger 0 none] ++ p), see (b f) (u ++ [.trigger 0 none] ++ p ++ [.changePosition 0]),
      see (b g) (u ++ [.trigger 0 none] ++ p ++ [.choose (some (.deck 1 true))]),
      see (b n) (u ++ [.trigger 0 (some (.graves [0] [0, 1]))] ++ p),
      see (State.setup { monsters := [d.toMonster] } { monsters := [w], spellTraps := [mirrorForce.toSet] })
        ([.toBattle, .pass, .pass, .attack 0 (some 0)] ++ p ++ p ++ [.trigger 0 (some (.spellTrap .opp 0))]),
      see (State.setup { hand := [foolishBurial], monsters := [d.toMonster .faceDown], deck := [d] }
          { monsters := [w], spellTraps := [mirrorForce.toSet, compulsoryEvacuationDevice.toSet] })
        ([.changePosition 0, .trigger 0 (some (.spellTrap .opp 0))] ++ p ++ u ++
          [.trigger 0 (some (.spellTrap .opp 0))])] =
    [some ([[], ["青眼白龙"], [], ["巨斧袭击者", "影依龙", "愚蠢的埋葬"]], [[], [.attack]]), some ([[], ["青眼白龙"], [], ["巨斧袭击者",
      "影依蜥蜴", "愚蠢的埋葬", "影依龙"]], [[], [.attack]]), some ([["影依猎鹰"], ["青眼白龙"], [], ["巨斧袭击者", "愚蠢的埋葬"]],
      [[.faceDown], [.attack]]), none, some ([["影依蜥蜴"], ["青眼白龙"], [], ["巨斧袭击者", "影灵之翼 文蒂", "愚蠢的埋葬"]],
      [[.faceDown], [.attack]]), some ([[], ["青眼白龙"], [], ["影依巫女 艾莉娅儿", "愚蠢的埋葬"]], [[], [.attack]]), none,
      none] := by decide +kernel

/-! ## 残局 774：地中族邪界兽·利古钻土蜥

自己手卡有地中族邪界兽·利古钻土蜥（攻 2000；自己场上的表侧表示怪兽变成里侧、自己场上没有表侧表示怪兽时，从手卡守备表示特殊召唤；1 回合 1 次能把自己变成里侧守备表示；反转时除外对方 1 只怪兽）、
太阳之书（场上 1 只里侧守备表示怪兽变成表侧攻击表示）和火球（500 伤害），场上有雀姐妹（攻 200；1 回合 1 次能把自己变成里侧守备表示；反转时抽 1 张，那之后丢弃 1 张手卡），卡组有昼夜的大火灾（800 伤害）和埴轮；
对手场上有青眼白龙（攻 3000），基本分 3000。

雀姐妹变成里侧，利古钻土蜥就能从手卡出来；它再把自己变成里侧，用太阳之书翻开，除外青眼白龙；雀姐妹把火球换成昼夜的大火灾：2000 + 200 + 800。 -/

def puzzle774 (lp : Nat) : State :=
  State.setup
    { hand := [subterrorBehemothUmastryx, bookOfTaiyou, hinotama],
      monsters := [mahjongMuniaMaidens.toMonster], deck := [ookazi, haniwa] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle774_line :
    (puzzle774 3000).isLethal [.ignite 0 [] none, .pass, .pass, .trigger 0 none, .pass, .pass,
      .changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.discard [1])), .activate 1 none, .pass,
      .pass, .ignite 1 [] none, .pass, .pass, .activate 0 (some (.monster .mine 1)), .pass, .pass,
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle774_wins : (puzzle774 3000).Wins := by win_search

theorem puzzle774_lp3001 : ¬ (puzzle774 3001).Wins := by no_win_search

/-- 地中族邪界兽：自己场上的表侧表示怪兽变成里侧守备表示、自己场上没有别的表侧表示怪兽时，从手卡守备表示特殊召唤；对方的怪兽变成里侧时、自己还有表侧表示的怪兽时不行；
手卡有两张时只出来一张，它再把自己变成里侧，另一张就也能出来；用月之书、在对方的回合被迎击准备变成里侧时都可以 -/
theorem puzzle774_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let x := subterrorBehemothUmastryx; let y := subterrorBehemothUltramafus;
    let m := mahjongMuniaMaidens.toMonster .defense; let w := blueEyesWhiteDragon.toMonster;
    let p := [Action.pass, .pass];
    let s := fun (h : List Card) (m : List Monster) =>
      State.setup { hand := h, monsters := m, deck := [hinotama, haniwa] } { monsters := [w, axeRaider.toMonster] };
    let i := [Action.ignite 0 [] none, .pass, .pass];
    [see (s [x] [m]) (i ++ [.trigger 0 none] ++ p), see (s [x] [m, axeRaider.toMonster]) (i ++ [.trigger 0 none]),
      see (s [x] [m, axeRaider.toMonster .faceDown]) (i ++ [.trigger 0 none] ++ p),
      see (s [x, y] [m]) (i ++ [.trigger 0 none, .pass] ++ p),
      see (s [x, y] [m]) (i ++ [.trigger 0 none, .pass] ++ p ++ [.ignite 1 [] none] ++ p ++ [.trigger 0 none] ++ p),
      see (s [bookOfMoon, x] [m]) ([.activate 0 (some (.monster .mine 0))] ++ p ++ [.trigger 0 none] ++ p),
      see (s [bookOfMoon, x] [m]) ([.activate 0 (some (.monster .opp 0))] ++ p ++ [.trigger 0 none]),
      see (State.setup { hand := [haniwa], monsters := [axeRaider.toMonster] }
          { hand := [x], monsters := [geminiElf.toMonster, axeRaider.toMonster .faceDown],
            spellTraps := [mirrorForce.toSet, readyForIntercepting.toSet] })
        ([.summon 0 [], .pass, .activateSet 1 (some (.monster .opp 0))] ++ p ++ [.trigger 0 none] ++ p)] =
    [some ([["雀姐妹", "地中族邪界兽·利古钻土蜥"], ["青眼白龙", "巨斧袭击者"], [], []], [[.faceDown, .defense], [.attack, .attack]]),
      none, some ([["雀姐妹", "巨斧袭击者", "地中族邪界兽·利古钻土蜥"], ["青眼白龙", "巨斧袭击者"], [], []], [[.faceDown, .faceDown,
      .defense], [.attack, .attack]]), some ([["雀姐妹", "地中族邪界兽·利古钻土蜥"], ["青眼白龙", "巨斧袭击者"], ["地中族邪界兽·巴利灰谷主"], []],
      [[.faceDown, .defense], [.attack, .attack]]), some ([["雀姐妹", "地中族邪界兽·利古钻土蜥", "地中族邪界兽·巴利灰谷主"], ["青眼白龙",
      "巨斧袭击者"], [], []], [[.faceDown, .faceDown, .defense], [.attack, .attack]]), some ([["雀姐妹",
      "地中族邪界兽·利古钻土蜥"], ["青眼白龙", "巨斧袭击者"], [], ["月之书"]], [[.faceDown, .defense], [.attack, .attack]]), none,
      some ([["巨斧袭击者", "埴轮"], ["双生精灵", "巨斧袭击者", "地中族邪界兽·利古钻土蜥"], [], []], [[.attack, .attack], [.faceDown,
      .faceDown, .defense]])] := by decide +kernel

/-- 反转时：利古钻土蜥除外对方 1 只怪兽（里侧表示的也可以，自己的不行），巴利灰谷主把别的表侧表示怪兽全部变成里侧守备表示（连接怪兽不变），爱奥荧冰精从卡组把 1 张卡送去墓地；
1 回合 1 次把自己变成里侧守备表示，那之后这回合不能再反转召唤 -/
theorem puzzle774_flip_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let x := subterrorBehemothUmastryx; let y := subterrorBehemothUltramafus;
    let z := subterrorBehemothPhospheroglacier;
    let w := blueEyesWhiteDragon.toMonster; let p := [Action.pass, .pass];
    let s := fun (c : Card) (o : List Monster) => State.setup
      { monsters := [c.toMonster .faceDown, axeRaider.toMonster],
        deck := [haniwa, hinotama] } { monsters := o };
    let t := fun (g : Option Target) => [Action.changePosition 0, .trigger 0 g, .pass, .pass];
    [see (s x [w]) (t (some (.monster .opp 0))),
      see (s x [axeRaider.toMonster .faceDown]) (t (some (.monster .opp 0))),
      see (s x [w]) (t (some (.monster .mine 1))), see (s y [w, trafficGhost.toMonster]) (t none),
      see (s z [w]) (t none ++ [.choose (some (.deck 1 false))]), see (s y [w]) (t none ++ [.ignite 0 [] none] ++ p),
      see (s x [w, w]) (t (some (.monster .opp 0)) ++ [.ignite 0 [] none] ++ p ++ [.changePosition 0])] =
    [some ([["地中族邪界兽·利古钻土蜥", "巨斧袭击者"], [], [], []], [[.attack, .attack], []]), some ([["地中族邪界兽·利古钻土蜥", "巨斧袭击者"],
      [], [], []], [[.attack, .attack], []]), none, some ([["地中族邪界兽·巴利灰谷主", "巨斧袭击者"], ["青眼白龙", "流量幽灵"], [], []],
      [[.attack, .faceDown], [.faceDown, .attack]]), some ([["地中族邪界兽·爱奥荧冰精", "巨斧袭击者"], ["青眼白龙"], [], ["火球"]],
      [[.attack, .attack], [.attack]]), some ([["地中族邪界兽·巴利灰谷主", "巨斧袭击者"], ["青眼白龙"], [], []], [[.faceDown,
      .faceDown], [.faceDown]]), none] := by decide +kernel

/-! ## 残局 775：法尔科异虫

自己场上有里侧守备表示的法尔科异虫（攻 500；反转时，自己场上别的爬虫类族「异虫」怪兽全部变成里侧守备表示），表侧表示的阿波克立普斯异虫（攻 300；反转时破坏场上 1 张魔法·陷阱卡）和
卡尔塔罗斯异虫（攻 1200；反转时检索 4 星以下的爬虫类族「异虫」怪兽），卡组有腾塔克尔斯异虫（攻 1700）和埴轮；对手没有怪兽，盖放着反射镜力，基本分 3700。

先反转法尔科异虫，另外两只变成里侧以后再反转一次：破坏反射镜力，检索腾塔克尔斯异虫：500 + 300 + 1200 + 1700。 -/

def puzzle775 (lp : Nat) : State :=
  State.setup
    { monsters := [wormFalco.toMonster .faceDown, wormApocalypse.toMonster, wormCartaros.toMonster],
      deck := [wormTentacles, haniwa] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle775_line :
    (puzzle775 3700).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass, .changePosition 1,
      .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass, .changePosition 2, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass,
      .pass, .pass, .attack 3 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle775_wins : (puzzle775 3700).Wins := by win_search

theorem puzzle775_lp3701 : ¬ (puzzle775 3701).Wins := by no_win_search

/-- 法尔科异虫：反转时自己场上别的爬虫类族「异虫」怪兽全部变成里侧守备表示（鳞虫是对方的，不变），迪米克雷斯异虫再反转，攻击力上升 300；伊洛金异虫：选场上 1 只表侧表示的爬虫类族「异虫」怪兽，自己也可以；
异虫呼唤：对方场上有怪兽、自己场上没有怪兽时，从手卡把 1 只爬虫类族「异虫」怪兽里侧守备表示特殊召唤，不能表侧表示 -/
theorem puzzle775_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let f := wormFalco.toMonster .faceDown; let d := wormDimikles.toMonster; let e := wormErokin.toMonster;
    let w := axeRaider.toMonster; let p := [Action.pass, .pass];
    let s := fun (m o : List Monster) => State.setup { monsters := m } { monsters := o };
    let c := fun (h : List Card) (m o : List Monster) =>
      State.setup { hand := h, monsters := m, spellTraps := [faceUp wormCall] } { monsters := o };
    let g := fun (d : Bool) => [Action.activateField 0 0 none, .pass, .pass, .choose (some (.hand 0 d))];
    [see (s [f, d, w] [wormDrake.toMonster]) ([.changePosition 0, .trigger 0 none] ++ p),
      see (s [f, d] [w]) ([.changePosition 0, .trigger 0 none] ++ p ++ [.changePosition 1, .trigger 0 none] ++ p),
      see (s [e, d] [w]) ([.ignite 0 [] (some (.monster .mine 1))] ++ p),
      see (s [e, d] [w]) ([.ignite 0 [] (some (.monster .mine 0))] ++ p),
      see (s [e] [w]) [.ignite 0 [] (some (.monster .opp 0))],
      see (c [wormDimikles] [] [w]) (g true), see (c [wormDimikles] [] [w]) (g false),
      see (c [wormDimikles] [w] [w]) (g true), see (c [wormDimikles] [] []) (g true),
      see (c [axeRaider] [] [w]) (g true)] =
    [some ([["法尔科异虫", "迪米克雷斯异虫", "巨斧袭击者"], ["鳞虫"], [], []], [[.attack, .faceDown, .attack], [.attack]]),
      some ([["法尔科异虫", "迪米克雷斯异虫"], ["巨斧袭击者"], [], []], [[.attack, .attack], [.attack]]), some ([["伊洛金异虫",
      "迪米克雷斯异虫"], ["巨斧袭击者"], [], []], [[.attack, .faceDown], [.attack]]), some ([["伊洛金异虫", "迪米克雷斯异虫"],
      ["巨斧袭击者"], [], []], [[.faceDown, .attack], [.attack]]), none, some ([["迪米克雷斯异虫"], ["巨斧袭击者"], [], []],
      [[.faceDown], [.attack]]), none, none, none, none] := by decide +kernel

/-- 选盖放的卡、翻开看是哪一种的效果：陷阱大师、猎卡死神、红衣忍者只破坏陷阱卡，青衣忍者、魔法除去只破坏魔法卡（灵摆区域的怪兽卡也算魔法卡），不是的话恢复盖放；盖放在场地区域的卡不能被红衣忍者选。
结果是（自己的怪兽、对方的怪兽、对方的魔法·陷阱卡、自己的手卡、对方的手卡、自己的墓地、对方的墓地） -/
theorem puzzle775_peek_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.me.hand,
        t.opp.hand, t.me.grave, t.opp.grave].map (·.map (·.name));
    let o := fun (x : List SetCard) => { spellTraps := x : Player };
    let s := fun (c : Card) (x : List SetCard) => State.setup { monsters := [c.toMonster .faceDown] } (o x);
    let m := mirrorForce; let y := mysticalSpaceTyphoon;
    let t := [Action.changePosition 0, .trigger 0 (some (.cards [⟨.opp, false, 0⟩])), .pass, .pass];
    let d := fun (x : List SetCard) => (State.setup { hand := [deSpell] } (o x), [Action.activate 0
      (some (.cards [⟨.opp, false, 0⟩])), .pass, .pass]);
    [see (s trapMaster [m.toSet]) t, see (s trapMaster [y.toSet]) t, see (s trapMaster [faceUp insectBarrier]) t,
      see (s reaperOfTheCards [m.toSet]) t, see (s reaperOfTheCards [y.toSet]) t,
      see (s crimsonNinja [m.toSet]) t, see (s crimsonNinja [umi.toSet]) t, see (s armedNinja [umi.toSet]) t,
      see (s armedNinja [m.toSet]) t, see (s armedNinja [faceUp insectBarrier]) t,
      see (s armedNinja [flashKnight.toFaceUp none]) t,
      see (d [m.toSet]).1 (d [m.toSet]).2, see (d [umi.toSet]).1 (d [umi.toSet]).2,
      see (d [faceUp insectBarrier]).1 (d [faceUp insectBarrier]).2] =
    [some [["陷阱大师"], [], [], [], [], [], ["神圣防护罩 -反射镜力-"]], some [["陷阱大师"], [], ["旋风"], [], [], [], []], none,
      some [["猎卡死神"], [], [], [], [], [], ["神圣防护罩 -反射镜力-"]], some [["猎卡死神"], [], ["旋风"], [], [], [], []],
      some [["红衣忍者"], [], [], [], [], [], ["神圣防护罩 -反射镜力-"]], none, some [["青衣忍者"], [], [], [], [], [], ["海"]],
      some [["青衣忍者"], [], ["神圣防护罩 -反射镜力-"], [], [], [], []], some [["青衣忍者"], [], [], [], [], [], ["除虫网"]],
      some [["青衣忍者"], [], [], [], [], [], []], some [[], [], ["神圣防护罩 -反射镜力-"], [], [], ["魔法除去"], []], some [[],
      [], [], [], [], ["魔法除去"], ["海"]], some [[], [], [], [], [], ["魔法除去"], ["除虫网"]]] := by decide +kernel

end YuGiOh.Puzzles
