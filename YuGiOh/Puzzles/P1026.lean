import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 1026～1050

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 1026：拒绝棉羊

自己手卡有突进（攻击力上升 700），场上有双生精灵（攻 1900）、巨斧袭击者（攻 1700）和小龙（攻 600）。对方场上有守备表示的拒绝棉羊（守 2500；这张卡的战斗发生的对对方的战斗伤害由自己代受；没有被破坏、
自己受到了战斗伤害的话，回到手卡）。

让攻击力最低的小龙去攻击：2500 − 600 的伤害由对方代受，拒绝棉羊回到手卡，另外 2 只直接攻击，突进给其中 1 只用：1900 + 1700 + 1900 + 700。让巨斧袭击者去攻击的话，
只有 800 + 600 + 1900 + 700。 -/

def puzzle1026 (lp : Nat) : State :=
  State.setup
    { hand := [rushRecklessly],
      monsters := [geminiElf.toMonster, axeRaider.toMonster, petitDragon.toMonster] }
    { lp, monsters := [boycotton.toMonster .defense] }

theorem puzzle1026_line :
    (puzzle1026 6200).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 2 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1026_wins : (puzzle1026 6200).Wins := by win_search

theorem puzzle1026_lp6201 : ¬ (puzzle1026 6201).Wins := by no_win_search

/-- 背信圣徒 森厄狼母：自己别的「蓟花」怪兽给与对方的战斗伤害变成 2 倍，直接攻击、和怪兽战斗都算；「背信圣徒 森厄狼母」、别的怪兽、对方给与自己的伤害不算，效果无效的话不变。 -/
theorem puzzle1026_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster;
    let k := special azaminaIliaSilvia.toMonster .extra; let m := special azaminaMuRcielago.toMonster .extra;
    let f := fun (i : Nat) => [Action.attack i none] ++ p ++ p;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [k, m] []) (b ++ f 1), see (s [] [k, m] []) (b ++ f 0), see (s [] [k, k] []) (b ++ f 1),
      see (s [] [k, y] []) (b ++ f 1), see (s [] [k, m] [y]) (b ++ a 1 0),
      see (s [] [k, m] [ancientGearGolem.toMonster]) (b ++ a 1 0), see (s [] [m] []) (b ++ f 0),
      see (s [forbiddenChalice] [k, m] []) ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ f 1),
      see (s [] [hyo.toMonster] [k, m]) (b ++ a 0 1)] =
    [some ([["背信圣徒 森厄狼母", "告死圣徒 濡血蝠鬼"], [], [], [], [], [], [], []], [[8000, 4000], [1900, 2000], [], [1500,
      2400], []]), some ([["背信圣徒 森厄狼母", "告死圣徒 濡血蝠鬼"], [], [], [], [], [], [], []], [[8000, 6100], [1900, 2000],
      [], [1500, 2400], []]), some ([["背信圣徒 森厄狼母", "背信圣徒 森厄狼母"], [], [], [], [], [], [], []], [[8000, 6100],
      [1900, 1900], [], [1500, 1500], []]), some ([["背信圣徒 森厄狼母", "巨斧袭击者"], [], [], [], [], [], [], []], [[8000,
      6300], [1900, 1700], [], [1500, 1150], []]), some ([["背信圣徒 森厄狼母", "告死圣徒 濡血蝠鬼"], [], [], [], [], ["巨斧袭击者"],
      [], []], [[8000, 5400], [1900, 2000], [], [1500, 2400], []]), some ([["背信圣徒 森厄狼母"], [], [], [],
      ["告死圣徒 濡血蝠鬼"], ["古代的机械巨人"], [], []], [[8000, 8000], [1900], [], [1500], []]), some ([["告死圣徒 濡血蝠鬼"], [],
      [], [], [], [], [], []], [[8000, 6000], [2000], [], [2400], []]), some ([["背信圣徒 森厄狼母", "告死圣徒 濡血蝠鬼"], [],
      [], [], ["禁忌的圣杯"], [], [], []], [[8000, 6000], [2300, 2000], [], [1500, 2400], []]), some ([[],
      ["背信圣徒 森厄狼母", "告死圣徒 濡血蝠鬼"], [], [], ["冰"], [], [], []], [[4000, 8000], [], [1900, 2000], [], [1500,
      2400]])] := by decide +kernel

/-- 背信圣徒 森厄狼母：对方把魔法·陷阱·怪兽的效果发动时，把这张卡解放，那个效果无效；自己发动的不行。被战斗·效果破坏的场合可以从卡组把 1 张「罪宝」陷阱卡加入手卡，别的卡不行。这 2 个效果 1 回合各能用 1 次
（按卡名算），第 2 只也不行。 -/
theorem puzzle1026_quick_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let x := fun (i : Nat) (t : Option Target) => [Action.pass, .activateSet i t];
    let k := special azaminaIliaSilvia.toMonster .extra; let q := fun (i : Nat) => [Action.quick i none [i]];
    let c := sinfulSpoilsOfSlumberMorrian; let h := hinotama;
    let t := fun (i : Nat) => [Action.trigger 0 none] ++ p ++ [.choose (some (.deck i false))];
    let s := fun (h : List Card) (m : List Monster) (l : List SetCard) (o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi, c] } { monsters := o, spellTraps := l, deck := [umi, c] };
    [see (s [h] [] [] [k]) ([.activate 0 none] ++ q 0 ++ p), see (s [h] [] [] [k]) ([.activate 0 none] ++ p),
      see (s [] [k, y] [dimensionWall.toSet] []) (b ++ [.attack 1 none] ++ x 0 none ++ q 0 ++ p ++ p),
      see (s [h] [k] [] []) ([.activate 0 none, .pass] ++ q 0),
      see (s [h, h] [] [] [k, k]) ([.activate 0 none] ++ q 0 ++ p ++ [.activate 0 none] ++ q 0),
      see (s [smashingGround] [] [] [k]) ([.activate 0 none] ++ p ++ t 1),
      see (s [smashingGround] [] [] [k]) ([.activate 0 none] ++ p ++ t 0),
      see (s [] [g] [] [k]) (b ++ a 0 0 ++ t 1),
      see (s [h, lightningVortex] [] [] [k, k])
        ([.activate 1 none [0]] ++ p ++ [.trigger 0 none, .pass] ++ p ++ [.choose (some (.deck 1 false))]),
      see (s [h, lightningVortex] [] [] [k, k])
        ([.activate 1 none [0]] ++ p ++ [.trigger 0 none, .trigger 0 none])] =
    [some ([[], [], [], [], ["火球"], ["背信圣徒 森厄狼母"], [], [], ["海", "微睡之罪宝-梦王鸦"], ["海", "微睡之罪宝-梦王鸦"]], [[8000,
      8000], [], [], [], []]), some ([[], ["背信圣徒 森厄狼母"], [], [], ["火球"], [], [], [], ["海", "微睡之罪宝-梦王鸦"], ["海",
      "微睡之罪宝-梦王鸦"]], [[8000, 7500], [], [1900], [], [1500]]), some ([["巨斧袭击者"], [], [], [], ["背信圣徒 森厄狼母"],
      ["次元壁"], [], [], ["海", "微睡之罪宝-梦王鸦"], ["海", "微睡之罪宝-梦王鸦"]], [[8000, 6300], [1700], [], [1150], []]), none,
      none, some ([[], [], [], ["微睡之罪宝-梦王鸦"], ["地碎"], ["背信圣徒 森厄狼母"], [], [], ["海", "微睡之罪宝-梦王鸦"], ["海"]], [[8000,
      8000], [], [], [], []]), none, some ([["青眼白龙"], [], [], ["微睡之罪宝-梦王鸦"], [], ["背信圣徒 森厄狼母"], [], [], ["海",
      "微睡之罪宝-梦王鸦"], ["海"]], [[8000, 6900], [3000], [], [2500], []]), some ([[], [], [], ["微睡之罪宝-梦王鸦"], ["火球",
      "闪电旋涡"], ["背信圣徒 森厄狼母", "背信圣徒 森厄狼母"], [], [], ["海", "微睡之罪宝-梦王鸦"], ["海"]], [[8000, 8000], [], [], [], []]),
      none] := by decide +kernel

/-- 军队食人鱼：直接攻击时给与对方的战斗伤害加倍（攻击力上升之后的也加倍），和怪兽战斗、别的怪兽直接攻击不变，效果无效的话不变；对方发动次元壁的话，自己受到的不加倍。
背信圣徒 森厄狼母用幻想魔族怪兽和魔法师族·光属性怪兽融合召唤，地属性的魔法师族怪兽、别的种族不行。 -/
theorem puzzle1026_piranha_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster; let x := fun (i : Nat) (t : Option Target) => [Action.pass, .activateSet i t];
    let k := piranhaArmy.toMonster; let f := [Action.attack 0 none];
    let u := [Action.activate 0 none] ++ p ++ [.choose (some (.fusion 0 [0, 1] [] false .main))];
    let s := fun (h : List Card) (m : List Monster) (l : List SetCard) (o : List Monster) => State.setup
      { hand := h, monsters := m, extra := [azaminaIliaSilvia], deck := [umi] }
        { monsters := o, spellTraps := l, deck := [hinotama] };
    [see (s [] [k] [] []) (b ++ f ++ p ++ p), see (s [] [k] [] [whiteDolphin.toMonster]) (b ++ a 0 0),
      see (s [] [k] [dimensionWall.toSet] []) (b ++ f ++ x 0 none ++ p ++ p),
      see (s [rushRecklessly] [k] [] []) ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ f ++ p ++ p),
      see (s [forbiddenChalice] [k] [] []) ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ f ++ p ++ p),
      see (s [] [k, y] [] []) (b ++ [.attack 1 none] ++ p ++ p),
      see (s [polymerization, jongleurGhoulIllusionist, magidog] [] [] []) u,
      see (s [polymerization, jongleurGhoulIllusionist, geminiElf] [] [] []) [.activate 0 none],
      see (s [polymerization, axeRaider, magidog] [] [] []) [.activate 0 none]] =
    [some ([["军队食人鱼"], [], [], [], [], [], [], []], [[8000, 6400], [800], [], [200], []]), some ([["军队食人鱼"], [],
      [], [], [], ["白海豚"], [], []], [[8000, 7700], [800], [], [200], []]), some ([["军队食人鱼"], [], [], [], [],
      ["次元壁"], [], []], [[7200, 8000], [800], [], [200], []]), some ([["军队食人鱼"], [], [], [], ["突进"], [], [],
      []], [[8000, 5000], [1500], [], [200], []]), some ([["军队食人鱼"], [], [], [], ["禁忌的圣杯"], [], [], []], [[8000,
      6800], [1200], [], [200], []]), some ([["军队食人鱼", "巨斧袭击者"], [], [], [], [], [], [], []], [[8000, 6300],
      [800, 1700], [], [200, 1150], []]), some ([["背信圣徒 森厄狼母"], [], [], [], ["街头眼艺幻术师", "魔法犬", "融合"], [], [],
      []], [[8000, 8000], [1900], [], [1500], []]), none, none] := by decide +kernel

/-! ## 残局 1027：No.105 燃烧拳击手 流星之指套拳士

自己场上有燃烧拳击手 左右开弓拳手（攻 1500）和带着 2 个超量素材的No.105 燃烧拳击手 流星之指套拳士（攻 2500；自己的「燃烧拳击手」怪兽和对方怪兽战斗时，可以取除 1 个超量素材，那只对方怪兽的效果无效，
自己的怪兽不会被破坏，伤害由对方代受）。对方场上有青眼白龙（攻 3000）和亚马逊剑士（攻 1500；这张卡的战斗发生的对自己的战斗伤害由对方代受）。

2 次战斗都用No.105 燃烧拳击手 流星之指套拳士的效果：燃烧拳击手 左右开弓拳手向青眼白龙攻击，差的 1500 由对方代受；No.105 燃烧拳击手 流星之指套拳士向亚马逊剑士攻击，它的效果无效，1000 伤害就是对方自己受到：
1500 + 1000。只在第一次战斗用的话，那 1000 由自己代受。 -/

def puzzle1027 (lp : Nat) : State :=
  State.setup
    { monsters := [battlinBoxerSwitchitter.toMonster,
        { special number105BattlinBoxerStarCestus.toMonster .extra with
          xyzMats := [(hyo, false), (petitDragon, false)] }] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, amazonessSwordsWoman.toMonster] }

theorem puzzle1027_line :
    (puzzle1027 2500).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .quick 1 none [0], .pass, .pass,
      .pass, .pass, .attack 1 (some 1), .quick 1 none [0], .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1027_wins : (puzzle1027 2500).Wins := by win_search

theorem puzzle1027_lp2501 : ¬ (puzzle1027 2501).Wins := by no_win_search

/-- No.72 行列怪兽 战车之飞车：1 回合 1 次，取除 2 个超量素材，对方场上 1 只表侧表示怪兽和 1 张盖放的魔法·陷阱卡破坏，这个回合对方受到的战斗伤害变成一半，别的怪兽给与的也减半；火球的伤害、
自己受到的伤害不变，和背信圣徒 森厄狼母的 2 倍正好抵消。表侧表示的魔法卡、里侧表示的怪兽、没有盖放的卡、只有 1 个超量素材不行；连锁效果遮蒙者的话什么也不破坏。 -/
theorem puzzle1027_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let u := fun (l : List Card) => { special number72ShogiRook.toMonster .extra with xyzMats := l.map (·, false) };
    let k := u [hyo, petitDragon];
    let q := fun (i j : Nat) => [Action.ignite 0 [0, 1] (some (.cards [⟨.opp, true, i⟩, ⟨.opp, false, j⟩]))];
    let f := fun (i : Nat) => [Action.attack i none] ++ p ++ p; let n := sakuretsuArmor.toSet;
    let m := special azaminaMuRcielago.toMonster .extra; let z := special azaminaIliaSilvia.toMonster .extra;
    let v := State.setup
      { monsters := [k], deck := [umi] } { hand := [effectVeiler], monsters := [g], spellTraps := [n] };
    let s := fun (h : List Card) (m : List Monster) (l : List SetCard) (o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, spellTraps := l, deck := [hinotama] };
    [see (s [] [k] [n] [g]) (q 0 0 ++ p ++ b ++ f 0), see (s [] [k, y] [n] [g]) (q 0 0 ++ p ++ b ++ f 1),
      see (s [hinotama] [k] [n] [g]) (q 0 0 ++ p ++ [.activate 0 none] ++ p),
      see (s [] [k, y] [n] [d, g]) (q 0 0 ++ p ++ b ++ a 1 0),
      see (s [] [k] [n] [d, y]) (q 1 0 ++ p ++ b ++ a 0 0),
      see (s [] [k, m, z] [n] [g]) (q 0 0 ++ p ++ b ++ f 1),
      see (s [] [k] [umi.toFaceUp] [g]) (q 0 0), see (s [] [k] [n] [axeRaider.toMonster .faceDown]) (q 0 0),
      see (s [] [k] [] [g]) (q 0 0),
      see (s [] [u [hyo]] [n] [g]) [.ignite 0 [0] (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩]))],
      see (s [] [u [hyo, hyo, hyo, hyo]] [n, n] [g, d]) (q 0 0 ++ p),
      see (s [] [u [hyo, hyo, hyo, hyo]] [n, n] [g, d]) (q 0 0 ++ p ++ q 0 0),
      see v (q 0 0 ++ [.activate 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["No.72 行列怪兽 战车之飞车"], [], [], [], ["冰", "小龙"], ["青眼白龙", "炸裂装甲"], [], []], [[8000, 6750], [2500], [],
      [1200], []]), some ([["No.72 行列怪兽 战车之飞车", "巨斧袭击者"], [], [], [], ["冰", "小龙"], ["青眼白龙", "炸裂装甲"], [], []],
      [[8000, 7150], [2500, 1700], [], [1200, 1150], []]), some ([["No.72 行列怪兽 战车之飞车"], [], [], [], ["冰", "小龙",
      "火球"], ["青眼白龙", "炸裂装甲"], [], []], [[8000, 7500], [2500], [], [1200], []]), some ([["No.72 行列怪兽 战车之飞车"],
      ["青眼白龙"], [], [], ["冰", "小龙", "巨斧袭击者"], ["冰", "炸裂装甲"], [], []], [[6700, 8000], [2500], [3000], [1200],
      [2500]]), some ([["No.72 行列怪兽 战车之飞车"], [], [], [], ["冰", "小龙"], ["巨斧袭击者", "炸裂装甲", "冰"], [], []], [[8000,
      8000], [2500], [], [1200], []]), some ([["No.72 行列怪兽 战车之飞车", "告死圣徒 濡血蝠鬼", "背信圣徒 森厄狼母"], [], [], [], ["冰",
      "小龙"], ["青眼白龙", "炸裂装甲"], [], []], [[8000, 6000], [2500, 2000, 1900], [], [1200, 2400, 1500], []]), none,
      none, none, none, some ([["No.72 行列怪兽 战车之飞车"], ["冰"], [], [], ["冰", "冰"], ["青眼白龙", "炸裂装甲"], [], ["炸裂装甲"]],
      [[8000, 8000], [2500], [800], [1200], [1200]]), none, some ([["No.72 行列怪兽 战车之飞车"], ["青眼白龙"], [], [], ["冰",
      "小龙"], ["效果遮蒙者"], [], ["炸裂装甲"]], [[8000, 8000], [2500], [3000], [1200], [2500]])] := by decide +kernel

/-- No.73 激泷神 渊涛：1 回合 1 次，取除 1 个超量素材，这张卡的攻击力变成 2 倍，这个回合这张卡给与对方的战斗伤害变成一半；攻击宣言时、对方的回合也行，别的怪兽给与的伤害不变。先用突进的话上升的也变成 2 倍。
之后效果无效的话攻击力、伤害都变回来；效果无效的状态发动的话什么也不变。没有超量素材不能发动。 -/
theorem puzzle1027_splash_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let u := fun (l : List Card) => { special number73AbyssSplash.toMonster .extra with xyzMats := l.map (·, false) };
    let k := u [hyo, petitDragon]; let q := [Action.quick 0 none [0]];
    let f := fun (i : Nat) => [Action.attack i none] ++ p ++ p;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [k] [g]) (q ++ p ++ b ++ a 0 0), see (s [] [k] []) (q ++ p ++ b ++ f 0),
      see (s [] [k] [g]) (b ++ [.attack 0 (some 0)] ++ q ++ p ++ p), see (s [] [k, y] []) (q ++ p ++ b ++ f 1),
      see (s [] [k] [g]) (q ++ p ++ q), see (s [] [u []] [g]) q,
      see (s [] [g] [k]) (b ++ [.attack 0 (some 0), .pass] ++ q ++ p ++ p),
      see (s [forbiddenChalice] [k] []) (q ++ p ++ [.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ f 0),
      see (s [forbiddenChalice] [k] []) ([.activate 0 (some (.monster .mine 0))] ++ p ++ q ++ p ++ b ++ f 0),
      see (s [rushRecklessly] [k] []) ([.activate 0 (some (.monster .mine 0))] ++ p ++ q ++ p ++ b ++ f 0)] =
    [some ([["No.73 激泷神 渊涛"], [], [], [], ["冰"], ["青眼白龙"], [], []], [[8000, 7100], [4800], [], [1400], []]),
      some ([["No.73 激泷神 渊涛"], [], [], [], ["冰"], [], [], []], [[8000, 5600], [4800], [], [1400], []]),
      some ([["No.73 激泷神 渊涛"], [], [], [], ["冰"], ["青眼白龙"], [], []], [[8000, 7100], [4800], [], [1400], []]),
      some ([["No.73 激泷神 渊涛", "巨斧袭击者"], [], [], [], ["冰"], [], [], []], [[8000, 6300], [4800, 1700], [], [1400,
      1150], []]), none, none, some ([[], ["No.73 激泷神 渊涛"], [], [], ["青眼白龙"], ["冰"], [], []], [[7100, 8000], [],
      [4800], [], [1400]]), some ([["No.73 激泷神 渊涛"], [], [], [], ["冰", "禁忌的圣杯"], [], [], []], [[8000, 5200],
      [2800], [], [1400], []]), some ([["No.73 激泷神 渊涛"], [], [], [], ["禁忌的圣杯", "冰"], [], [], []], [[8000, 5200],
      [2800], [], [1400], []]), some ([["No.73 激泷神 渊涛"], [], [], [], ["突进", "冰"], [], [], []], [[8000, 4900],
      [6200], [], [1400], []])] := by decide +kernel

/-! ## 残局 1028：假面英雄 暗鬼

自己手卡有假面变化（自己场上 1 只「英雄」怪兽送去墓地，从额外卡组把 1 只一样属性的「假面英雄」怪兽特殊召唤），场上有元素英雄 影雾女郎（攻 1000，暗属性），卡组有同调变化（通常魔法）和形态变化（速攻魔法；
自己场上 1 只「英雄」融合怪兽回到额外卡组，把 1 只原本等级一样、卡名不一样的「假面英雄」怪兽特殊召唤），额外卡组有假面英雄 暗鬼（攻 2800，8 星；战斗破坏对方怪兽时，
可以从卡组把 1 张「变化」速攻魔法卡加入手卡）和假面英雄 宝钻（攻 2800，8 星）。对方场上有冰（攻 800）和巨斧袭击者（攻 1700）。

元素英雄 影雾女郎先打倒冰，再用假面变化变成假面英雄 暗鬼，打倒巨斧袭击者，把形态变化加入手卡，马上发动，变成假面英雄 宝钻直接攻击：200 + 1100 + 2800。在主要阶段就用假面变化的话，少了元素英雄 影雾女郎的攻击：
2000 + 1100。 -/

def puzzle1028 (lp : Nat) : State :=
  State.setup
    { hand := [maskChange], monsters := [elementalHEROShadowMist.toMonster],
      deck := [umi, synchroChange, formChange], extra := [maskedHEROAnki, maskedHERODian] }
    { lp, monsters := [hyo.toMonster, axeRaider.toMonster] }

theorem puzzle1028_line :
    (puzzle1028 4100).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .choose (some (.fusion 0 [] [] false .main)), .pass,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 2 false)), .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main)), .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1028_wins : (puzzle1028 4100).Wins := by win_search

theorem puzzle1028_lp4101 : ¬ (puzzle1028 4101).Wins := by no_win_search

/-- 威风妖怪音波：自己场上 1 只表侧表示的「威风妖怪」怪兽的攻击力·守备力变成 2 倍，给与对方的战斗伤害变成一半；自己受到的伤害、别的怪兽给与的伤害不变。用 2 张的话攻击力变成 4 倍，伤害还是一半。攻击宣言时、
对方的回合也能发动，别的怪兽、对方的怪兽、里侧表示的怪兽不行。 -/
theorem puzzle1028_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let x := fun (i : Nat) (t : Option Target) => [Action.pass, .activateSet i t];
    let k := majespecterCrowYata.toMonster; let u := majespecterSonics;
    let c := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))];
    let f := fun (i : Nat) => [Action.attack i none] ++ p ++ p;
    let s := fun (h : List Card) (m : List Monster) (l : List SetCard) (o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, spellTraps := l, deck := [hinotama] };
    [see (s [u] [k] [] []) (c 0 ++ p ++ b ++ f 0), see (s [u] [k] [] [y]) (c 0 ++ p ++ b ++ a 0 0),
      see (s [u] [k] [] [g]) (c 0 ++ p ++ b ++ a 0 0), see (s [u] [k, y] [] []) (c 0 ++ p ++ b ++ f 1),
      see (s [u] [y] [] []) (c 0), see (s [u] [] [] [k]) [.activate 0 (some (.monster .opp 0))],
      see (s [u] [majespecterCrowYata.toMonster .faceDown] [] []) (c 0),
      see (s [] [y] [u.toSet] [k]) (b ++ [.attack 0 (some 0)] ++ x 0 (some (.monster .opp 0)) ++ p ++ p),
      see (s [u, u] [k] [] []) (c 0 ++ p ++ c 0 ++ p ++ b ++ f 0),
      see (s [u] [k] [] [mysticalElf.toMonster .defense]) (b ++ [.attack 0 (some 0)] ++ c 0 ++ p ++ p)] =
    [some ([["威风妖怪·乌"], [], [], [], ["威风妖怪音波"], [], [], []], [[8000, 7000], [2000], [], [3000], []]),
      some ([["威风妖怪·乌"], [], [], [], ["威风妖怪音波"], ["巨斧袭击者"], [], []], [[8000, 7850], [2000], [], [3000], []]),
      some ([[], ["青眼白龙"], [], [], ["威风妖怪音波"], [], [], []], [[7000, 8000], [], [3000], [], [2500]]),
      some ([["威风妖怪·乌", "巨斧袭击者"], [], [], [], ["威风妖怪音波"], [], [], []], [[8000, 6300], [2000, 1700], [], [3000,
      1150], []]), none, none, none, some ([[], ["威风妖怪·乌"], [], [], ["巨斧袭击者"], ["威风妖怪音波"], [], []], [[7850,
      8000], [], [2000], [], [3000]]), some ([["威风妖怪·乌"], [], [], [], ["威风妖怪音波", "威风妖怪音波"], [], [], []], [[8000,
      6000], [4000], [], [6000], []]), some ([["威风妖怪·乌"], ["圣精灵"], [], [], ["威风妖怪音波"], [], [], []], [[8000,
      8000], [2000], [800], [3000], [2000]])] := by decide +kernel

/-- 假面英雄 暗鬼：可以直接攻击，对方场上有怪兽的话那次直接攻击的伤害变成一半，没有怪兽的话不变。战斗破坏对方怪兽时可以从卡组把 1 张「变化」速攻魔法卡加入手卡；通常魔法的同调变化不行，这张卡被破坏的场合没有，
1 回合只能用 1 次（按卡名算）。用假面变化把暗属性的「英雄」怪兽送去墓地特殊召唤，光属性的不行，死者苏生不行。 -/
theorem puzzle1028_anki_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let k := special maskedHEROAnki.toMonster .extra; let f := fun (i : Nat) => [Action.attack i none] ++ p ++ p;
    let t := fun (i : Nat) => [Action.trigger 0 none] ++ p ++ [.choose (some (.deck i false))];
    let u := [Action.activate 0 (some (.monster .mine 0))];
    let c := u ++ p ++ [.choose (some (.fusion 0 [] [] false .main))];
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, extra := [maskedHEROAnki],
        deck := [umi, formChange, synchroChange, maskChange] }
        { monsters := o, deck := [hinotama] };
    [see (s [] [k] [g]) (b ++ f 0), see (s [] [k] []) (b ++ f 0), see (s [] [k] [y]) (b ++ a 0 0 ++ t 1),
      see (s [] [k] [y]) (b ++ a 0 0 ++ t 3), see (s [] [k] [y]) (b ++ a 0 0 ++ t 2),
      see (s [] [k] [y]) (b ++ a 0 0 ++ [.pass]),
      see (s [] [k, k] [y, y]) (b ++ a 0 0 ++ t 1 ++ a 1 0 ++ [.trigger 0 none]),
      see (s [] [k] [g]) (b ++ a 0 0 ++ [.trigger 0 none]),
      see (s [maskChange] [elementalHEROShadowMist.toMonster] []) (c),
      see (s [maskChange] [elementalHEROSparkman.toMonster] []) u,
      see (State.setup
        { hand := [monsterReborn], grave := [{ maskedHEROAnki with proper := true }], deck := [umi] }
          {}) [.activate 0 (some (.grave .mine 0))]] =
    [some ([["假面英雄 暗鬼"], ["青眼白龙"], [], [], [], [], [], [], ["海", "形态变化", "同调变化", "假面变化"], ["火球"]], [[8000,
      6600], [2800], [3000], [1200], [2500]]), some ([["假面英雄 暗鬼"], [], [], [], [], [], [], [], ["海", "形态变化",
      "同调变化", "假面变化"], ["火球"]], [[8000, 5200], [2800], [], [1200], []]), some ([["假面英雄 暗鬼"], [], ["形态变化"], [],
      [], ["巨斧袭击者"], [], [], ["海", "同调变化", "假面变化"], ["火球"]], [[8000, 6900], [2800], [], [1200], []]),
      some ([["假面英雄 暗鬼"], [], ["假面变化"], [], [], ["巨斧袭击者"], [], [], ["海", "形态变化", "同调变化"], ["火球"]], [[8000,
      6900], [2800], [], [1200], []]), none, some ([["假面英雄 暗鬼"], [], [], [], [], ["巨斧袭击者"], [], [], ["海",
      "形态变化", "同调变化", "假面变化"], ["火球"]], [[8000, 6900], [2800], [], [1200], []]), none, none, some ([["假面英雄 暗鬼"],
      [], [], [], ["元素英雄 影雾女郎", "假面变化"], [], [], [], ["海", "形态变化", "同调变化", "假面变化"], ["火球"]], [[8000, 8000],
      [2800], [], [1200], []]), none, none] := by decide +kernel

/-! ## 残局 1029：音速射手

自己手卡有旋风（1 张魔法·陷阱卡破坏）和突进（攻击力上升 700），场上有音速射手（攻 1300；对方的魔法·陷阱卡区域没有卡的话可以直接攻击，伤害是原本的攻击力）和巨斧袭击者（攻 1700）。对方场上有小龙（攻 600），
还盖放着炸裂装甲（把 1 只攻击怪兽破坏）。

用旋风破坏炸裂装甲，音速射手越过小龙直接攻击，巨斧袭击者用突进打倒小龙：1300 + 2400 − 600。突进给越过小龙直接攻击的音速射手用的话，伤害还是 1300。不用旋风的话，音速射手不能直接攻击，
先攻击的 1 只会被炸裂装甲破坏，最多只有 1300。 -/

def puzzle1029 (lp : Nat) : State :=
  State.setup
    { hand := [mysticalSpaceTyphoon, rushRecklessly],
      monsters := [sonicShooter.toMonster, axeRaider.toMonster] }
    { lp, monsters := [petitDragon.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle1029_line :
    (puzzle1029 3100).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1029_wins : (puzzle1029 3100).Wins := by win_search

theorem puzzle1029_lp3101 : ¬ (puzzle1029 3101).Wins := by no_win_search

/-- 潜艇机人：可以直接攻击；对方场上有怪兽的话，伤害是原本的攻击力（用了突进还是 800），没有怪兽的话按现在的攻击力。伤害步骤结束时可以变成守备表示，和怪兽战斗之后也行，被破坏了就没有。音速射手：
对方的魔法·陷阱卡区域没有卡的话可以直接攻击，场地魔法卡不算，伤害也是原本的攻击力。效果无效的话都不能直接攻击。 -/
theorem puzzle1029_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let k := submarineroid.toMonster; let n := sonicShooter.toMonster; let f := [Action.attack 0 none] ++ p ++ p;
    let t := [Action.trigger 0 none] ++ p;
    let r := fun (l : List Action) => [Action.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ l;
    let s := fun (h : List Card) (m : List Monster) (l : List SetCard) (o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, spellTraps := l, deck := [hinotama] };
    [see (s [] [k] [] [g]) (b ++ f ++ t), see (s [] [k] [] [g]) (b ++ f ++ [.pass]),
      see (s [rushRecklessly] [k] [] [g]) (r f), see (s [rushRecklessly] [k] [] []) (r f),
      see (s [] [k] [] [y]) (b ++ a 0 0 ++ [.trigger 0 none]),
      see (s [] [k] [] [whiteDolphin.toMonster]) (b ++ a 0 0 ++ t),
      see (s [] [k] [] [mysticalElf.toMonster .defense]) (b ++ a 0 0 ++ t),
      see (s [] [n] [] [g]) (b ++ f), see (s [] [n] [negateAttack.toSet] [g]) (b ++ [.attack 0 none]),
      see (s [] [n] [umi.toFaceUp] [g]) (b ++ f), see (s [rushRecklessly] [n] [] [g]) (r f),
      see (s [rushRecklessly] [n] [] []) (r f), see (s [] [n] [] [d]) (b ++ a 0 0),
      see (s [forbiddenChalice] [k] [] [g]) (r [.attack 0 none])] =
    [some ([["潜艇机人"], ["青眼白龙"], [], [], [], [], [], []], [[8000, 7200], [800], [3000], [1800], [2500]]),
      some ([["潜艇机人"], ["青眼白龙"], [], [], [], [], [], []], [[8000, 7200], [800], [3000], [1800], [2500]]),
      some ([["潜艇机人"], ["青眼白龙"], [], [], ["突进"], [], [], []], [[8000, 7200], [1500], [3000], [1800], [2500]]),
      some ([["潜艇机人"], [], [], [], ["突进"], [], [], []], [[8000, 6500], [1500], [], [1800], []]), none,
      some ([["潜艇机人"], [], [], [], [], ["白海豚"], [], []], [[8000, 7700], [800], [], [1800], []]),
      some ([["潜艇机人"], ["圣精灵"], [], [], [], [], [], []], [[6800, 8000], [800], [800], [1800], [2000]]),
      some ([["音速射手"], ["青眼白龙"], [], [], [], [], [], []], [[8000, 6700], [1300], [3000], [600], [2500]]), none,
      some ([["音速射手"], ["青眼白龙"], [], [], [], [], [], ["海"]], [[8000, 6700], [1300], [3000], [600], [2500]]),
      some ([["音速射手"], ["青眼白龙"], [], [], ["突进"], [], [], []], [[8000, 6700], [2000], [3000], [600], [2500]]),
      some ([["音速射手"], [], [], [], ["突进"], [], [], []], [[8000, 6000], [2000], [], [600], []]), some ([["音速射手"],
      [], [], [], [], ["冰"], [], []], [[8000, 8000], [1300], [], [600], []]), none] := by decide +kernel

/-- No.28 巨神蛾：自己场上没有别的怪兽的话可以直接攻击，对方场上有怪兽的话那次直接攻击的伤害变成一半。给与对方战斗伤害时可以取除 1 个超量素材，给与对方手卡数量 × 500 的伤害，战斗破坏怪兽的时候也行；没有战斗伤害、
对方没有手卡、没有超量素材的话不能发动。 -/
theorem puzzle1029_moth_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let u := fun (l : List Card) => { special number28TitanicMoth.toMonster .extra with xyzMats := l.map (·, false) };
    let k := u [hyo, petitDragon]; let f := [Action.attack 0 none] ++ p ++ p;
    let t := [Action.trigger 0 none [0]] ++ p; let c := [umi, hyo, hinotama];
    let s := fun (m o : List Monster) (h : List Card) => State.setup
      { monsters := m, deck := [umi] } { hand := h, monsters := o, deck := [hinotama] };
    [see (s [k] [g] c) (b ++ f ++ t), see (s [k] [g] c) (b ++ f ++ [.pass]), see (s [k] [] c) (b ++ f ++ t),
      see (s [k, y] [g] c) (b ++ [.attack 0 none]), see (s [k] [y] c) (b ++ a 0 0 ++ t),
      see (s [k] [g] c) (b ++ a 0 0), see (s [k] [g] []) (b ++ f ++ [.trigger 0 none [0]]),
      see (s [u []] [g] c) (b ++ f ++ [.trigger 0 none [0]]),
      see (s [k] [d] c) (b ++ a 0 0 ++ [.trigger 0 none [0]])] =
    [some ([["No.28 巨神蛾"], ["青眼白龙"], [], ["海", "冰", "火球"], ["冰"], [], [], []], [[8000, 5300], [2400],
      [3000], [2200], [2500]]), some ([["No.28 巨神蛾"], ["青眼白龙"], [], ["海", "冰", "火球"], [], [], [], []],
      [[8000, 6800], [2400], [3000], [2200], [2500]]), some ([["No.28 巨神蛾"], [], [], ["海", "冰", "火球"],
      ["冰"], [], [], []], [[8000, 4100], [2400], [], [2200], []]), none, some ([["No.28 巨神蛾"], [], [], ["海",
      "冰", "火球"], ["冰"], ["巨斧袭击者"], [], []], [[8000, 5800], [2400], [], [2200], []]), some ([[], ["青眼白龙"],
      [], ["海", "冰", "火球"], ["No.28 巨神蛾", "冰", "小龙"], [], [], []], [[7400, 8000], [], [3000], [], [2500]]),
      none, none, none] := by decide +kernel

/-! ## 残局 1030：心眼之祭殿、心眼之矛

自己手卡有心眼之祭殿（场地魔法；双方受到的战斗伤害都变成 1000）和心眼之矛（装备魔法；装备怪兽给与对方的战斗伤害变成 1000），场上有青眼白龙（攻 3000）、冰（攻 800）和小龙（攻 600）。对方场上没有怪兽。

心眼之矛给攻击力最低的小龙装备，不发动心眼之祭殿，3 只都直接攻击：3000 + 800 + 1000。发动心眼之祭殿的话，每只都是 1000，只有 3000。 -/

def puzzle1030 (lp : Nat) : State :=
  State.setup
    { hand := [templeOfTheMindsEye, rodOfTheMindsEye],
      monsters := [blueEyesWhiteDragon.toMonster, hyo.toMonster, petitDragon.toMonster] }
    { lp }

theorem puzzle1030_line :
    (puzzle1030 4800).isLethal [.activate 1 (some (.monster .mine 2)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1030_wins : (puzzle1030 4800).Wins := by win_search

theorem puzzle1030_lp4801 : ¬ (puzzle1030 4801).Wins := by no_win_search

/-- 心眼之矛：装备怪兽给与对方的战斗伤害变成 1000，多的变少，少的变多；自己受到的伤害不变，没有伤害的话还是没有，对方发动次元壁的话自己受到的不变。心眼之祭殿：双方受到的战斗伤害都变成 1000，由对方代受的也是。
潜艇机人的直接攻击，2 个数值里取小的：800。 -/
theorem puzzle1030_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let x := fun (i : Nat) (t : Option Target) => [Action.pass, .activateSet i t];
    let k := rodOfTheMindsEye; let u := templeOfTheMindsEye;
    let q := [Action.activate 0 (some (.monster .mine 0))] ++ p; let f := [Action.attack 0 none] ++ p ++ p;
    let e := hyo.toMonster; let m := amazonessSwordsWoman.toMonster;
    let s := fun (h : List Card) (l : List SetCard) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, spellTraps := l, deck := [hinotama] };
    [see (s [k] [] [y] [e]) (q ++ b ++ a 0 0), see (s [k] [] [y] []) (q ++ b ++ f),
      see (s [k] [] [y] [g]) (q ++ b ++ a 0 0), see (s [k] [] [y] [d]) (q ++ b ++ a 0 0),
      see (s [k] [dimensionWall.toSet] [y] []) (q ++ b ++ [.attack 0 none] ++ x 0 none ++ p ++ p),
      see (s [u] [] [y] [e]) ([.activate 0 none] ++ p ++ b ++ a 0 0),
      see (s [] [u.toFaceUp] [y] [g]) (b ++ a 0 0), see (s [] [u.toFaceUp] [g] []) (b ++ f),
      see (s [] [u.toFaceUp] [m] [g]) (b ++ a 0 0), see (s [] [u.toFaceUp] [y] [d]) (b ++ a 0 0),
      see (s [] [u.toFaceUp] [submarineroid.toMonster] [g]) (b ++ f),
      see (s [] [u.toFaceUp] [piranhaArmy.toMonster] []) (b ++ f),
      see (s [] [u.toFaceUp] [y] [boycotton.toMonster .defense]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p)] =
    [some ([["巨斧袭击者"], [], [], [], [], ["冰"], ["心眼之矛"], []], [[8000, 7000], [1700], [], [1150], []]),
      some ([["巨斧袭击者"], [], [], [], [], [], ["心眼之矛"], []], [[8000, 7000], [1700], [], [1150], []]),
      some ([[], ["青眼白龙"], [], [], ["巨斧袭击者", "心眼之矛"], [], [], []], [[6700, 8000], [], [3000], [], [2500]]),
      some ([["巨斧袭击者"], [], [], [], [], ["冰"], ["心眼之矛"], []], [[8000, 8000], [1700], [], [1150], []]),
      some ([["巨斧袭击者"], [], [], [], [], ["次元壁"], ["心眼之矛"], []], [[6300, 8000], [1700], [], [1150], []]),
      some ([["巨斧袭击者"], [], [], [], [], ["冰"], ["心眼之祭殿"], []], [[8000, 7000], [1700], [], [1150], []]),
      some ([[], ["青眼白龙"], [], [], ["巨斧袭击者"], [], [], ["心眼之祭殿"]], [[7000, 8000], [], [3000], [], [2500]]),
      some ([["青眼白龙"], [], [], [], [], [], [], ["心眼之祭殿"]], [[8000, 7000], [3000], [], [2500], []]),
      some ([[], ["青眼白龙"], [], [], ["亚马逊剑士"], [], [], ["心眼之祭殿"]], [[8000, 7000], [], [3000], [], [2500]]),
      some ([["巨斧袭击者"], [], [], [], [], ["冰"], [], ["心眼之祭殿"]], [[8000, 8000], [1700], [], [1150], []]),
      some ([["潜艇机人"], ["青眼白龙"], [], [], [], [], [], ["心眼之祭殿"]], [[8000, 7200], [800], [3000], [1800],
      [2500]]), some ([["军队食人鱼"], [], [], [], [], [], [], ["心眼之祭殿"]], [[8000, 7000], [800], [], [200],
      []]), some ([["巨斧袭击者"], [], [], ["拒绝棉羊"], [], [], [], ["心眼之祭殿"]], [[8000, 7000], [1700], [], [1150],
      []])] := by decide +kernel

/-- 天空的圣域：天使族怪兽的战斗发生的对控制者的战斗伤害变成 0，双方的都算；天使族怪兽给与对方的伤害、别的怪兽的不变。自己发动了场地魔法卡，对方的场地魔法卡还在；发动了别的场地魔法卡也不会让对方的天空的圣域消失。 -/
theorem puzzle1030_sanctuary_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let u := theSanctuaryInTheSky; let k := dunamesDarkWitch.toMonster; let e := happyLover.toMonster;
    let s := fun (h : List Card) (l : List SetCard) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, spellTraps := l, deck := [hinotama] };
    [see (s [] [u.toFaceUp] [k] [g]) (b ++ a 0 0),
      see (s [u] [] [k] [g]) ([.activate 0 none] ++ p ++ b ++ a 0 0),
      see (s [] [u.toFaceUp] [y] [e]) (b ++ a 0 0), see (s [] [u.toFaceUp] [y] [g]) (b ++ a 0 0),
      see (s [] [u.toFaceUp] [k] [hyo.toMonster]) (b ++ a 0 0),
      see (s [] [u.toFaceUp] [k] []) (b ++ [.attack 0 none] ++ p ++ p),
      see (s [umi] [u.toFaceUp] [k] [g]) ([.activate 0 none] ++ p ++ b ++ a 0 0),
      see (s [u] [umi.toFaceUp] [k] [g]) ([.activate 0 none] ++ p)] =
    [some ([[], ["青眼白龙"], [], [], ["神力女武神"], [], [], ["天空的圣域"]], [[8000, 8000], [], [3000], [], [2500]]),
      some ([[], ["青眼白龙"], [], [], ["神力女武神"], [], ["天空的圣域"], []], [[8000, 8000], [], [3000], [], [2500]]),
      some ([["巨斧袭击者"], [], [], [], [], ["幸福恋人"], [], ["天空的圣域"]], [[8000, 8000], [1700], [], [1150], []]),
      some ([[], ["青眼白龙"], [], [], ["巨斧袭击者"], [], [], ["天空的圣域"]], [[6700, 8000], [], [3000], [], [2500]]),
      some ([["神力女武神"], [], [], [], [], ["冰"], [], ["天空的圣域"]], [[8000, 7000], [1800], [], [1050], []]),
      some ([["神力女武神"], [], [], [], [], [], [], ["天空的圣域"]], [[8000, 6200], [1800], [], [1050], []]), some ([[],
      ["青眼白龙"], [], [], ["神力女武神"], [], ["海"], ["天空的圣域"]], [[8000, 8000], [], [3000], [], [2500]]),
      some ([["神力女武神"], ["青眼白龙"], [], [], [], [], ["天空的圣域"], ["海"]], [[8000, 8000], [1800], [3000], [1050],
      [2500]])] := by decide +kernel

/-- 绿洲的使者：自己场上有表侧表示的 3 星以下的通常怪兽的话，对方不能攻击这张卡；4 星的、里侧表示的不算。3 星以下的通常怪兽（哪一方的都行）进行战斗，这张卡的控制者受到的战斗伤害是 0；这张卡自己的战斗、
别的怪兽的战斗不变，效果无效的话没有。 -/
theorem puzzle1030_oasis_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let k := emissaryOfTheOasis.toMonster; let e := petitDragon.toMonster; let z := dragonZombie.toMonster;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [k, e] [g]) (b ++ a 1 0), see (s [] [k, e] [g]) (b ++ a 0 0), see (s [] [k, y] [g]) (b ++ a 1 0),
      see (s [] [y] [k, e]) (b ++ a 0 1), see (s [] [y] [k, e]) (b ++ [.attack 0 (some 0)]),
      see (s [] [y] [k]) (b ++ a 0 0), see (s [] [y] [k, battleOx.toMonster]) (b ++ a 0 0),
      see (s [] [y] [k, petitDragon.toMonster .faceDown]) (b ++ a 0 0),
      see (s [] [k, mysticalElf.toMonster] [z]) (b ++ a 1 0), see (s [] [k, e] [hyo.toMonster]) (b ++ a 1 0),
      see (s [] [z] [k, d]) (b ++ [.attack 0 (some 0)]),
      see (s [forbiddenChalice] [k, e] [g]) ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ a 1 0)] =
    [some ([["绿洲的使者"], ["青眼白龙"], [], [], ["小龙"], [], [], []], [[8000, 8000], [600], [3000], [400], [2500]]),
      some ([["小龙"], ["青眼白龙"], [], [], ["绿洲的使者"], [], [], []], [[5600, 8000], [600], [3000], [700], [2500]]),
      some ([["绿洲的使者"], ["青眼白龙"], [], [], ["巨斧袭击者"], [], [], []], [[6700, 8000], [600], [3000], [400], [2500]]),
      some ([["巨斧袭击者"], ["绿洲的使者"], [], [], [], ["小龙"], [], []], [[8000, 8000], [1700], [600], [1150], [400]]),
      none, some ([["巨斧袭击者"], [], [], [], [], ["绿洲的使者"], [], []], [[8000, 6900], [1700], [], [1150], []]),
      some ([["巨斧袭击者"], ["牛头人"], [], [], [], ["绿洲的使者"], [], []], [[8000, 6900], [1700], [1700], [1150],
      [1000]]), some ([["巨斧袭击者"], ["小龙"], [], [], [], ["绿洲的使者"], [], []], [[8000, 6900], [1700], [600], [1150],
      [700]]), some ([["绿洲的使者"], ["龙僵尸"], [], [], ["圣精灵"], [], [], []], [[8000, 8000], [600], [1600], [400],
      [0]]), some ([["绿洲的使者"], ["冰"], [], [], ["小龙"], [], [], []], [[8000, 8000], [600], [800], [400], [1200]]),
      none, some ([["绿洲的使者"], ["青眼白龙"], [], [], ["禁忌的圣杯", "小龙"], [], [], []], [[5600, 8000], [1000], [3000],
      [400], [2500]])] := by decide +kernel

/-- 烈华炮舰 抚子：取除 1 个超量素材，给与对方手卡数量 × 200 的伤害；对方没有手卡、没有超量素材的话不能发动，1 回合只能用 1 次（按卡名算），第 2 只也不行。 -/
theorem puzzle1030_dianthus_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let u := fun (l : List Card) =>
      { special battlecruiserDianthus.toMonster .extra with xyzMats := l.map (·, false) };
      let k := u [hyo, petitDragon]; let q := fun (i c : Nat) => [Action.ignite i [c] none];
      let c := [umi, hyo, hinotama];
    let s := fun (m : List Monster) (h : List Card) => State.setup
      { monsters := m, deck := [umi] } { hand := h, deck := [hinotama] };
    [see (s [k] c) (q 0 0 ++ p), see (s [k] c) (q 0 1 ++ p), see (s [k] [umi]) (q 0 0 ++ p),
      see (s [k] []) (q 0 0),
      see (s [u []] c) (q 0 0), see (s [k] c) (q 0 0 ++ p ++ q 0 0), see (s [k, k] c) (q 0 0 ++ p ++ q 1 0)] =
    [some ([["烈华炮舰 抚子"], [], [], ["海", "冰", "火球"], ["冰"], [], [], []], [[8000, 7400], [2100], [], [1800], []]),
      some ([["烈华炮舰 抚子"], [], [], ["海", "冰", "火球"], ["小龙"], [], [], []], [[8000, 7400], [2100], [], [1800],
      []]), some ([["烈华炮舰 抚子"], [], [], ["海"], ["冰"], [], [], []], [[8000, 7800], [2100], [], [1800], []]),
      none, none, none, none] := by decide +kernel

end YuGiOh.Puzzles
