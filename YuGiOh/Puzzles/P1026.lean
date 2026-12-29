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

/-! ## 残局 1031：维多利异虫

自己手卡有死者苏生和巨斧袭击者（攻 1700），场上有里侧守备表示的维多利异虫（攻 0；反转时，「异虫」的爬虫类族怪兽以外的表侧表示怪兽全部破坏，攻击力上升自己墓地的「异虫」爬虫类族怪兽数量 × 500），墓地有迪米克雷斯异虫、异虫王
（攻 2700）和卡尔塔罗斯异虫。对方场上有青眼白龙（攻 3000）和冰（攻 800），墓地有宇宙女王（攻 2900）。

先把维多利异虫反转召唤，对方的 2 只怪兽破坏，它的攻击力变成 3 × 500；青眼白龙这时在对方墓地，用死者苏生把它特殊召唤，再召唤巨斧袭击者：1500 + 3000 + 1700。先用死者苏生把异虫王特殊召唤的话，它不会被破坏，
但是墓地只剩 2 只「异虫」：1000 + 2700 + 1700。 -/

def puzzle1031 (lp : Nat) : State :=
  State.setup
    { hand := [monsterReborn, axeRaider], monsters := [wormVictory.toMonster .faceDown],
      grave := [wormDimikles, wormKing, wormCartaros] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, hyo.toMonster], grave := [cosmoQueen] }

theorem puzzle1031_line :
    (puzzle1031 6200).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass,
      .activate 0 (some (.grave .opp 1)), .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1031_wins : (puzzle1031 6200).Wins := by win_search

theorem puzzle1031_lp6201 : ¬ (puzzle1031 6201).Wins := by no_win_search

/-- 欧佩拉异虫：反转时，「异虫」的爬虫类族怪兽以外的双方场上的表侧表示怪兽攻击力下降 500，被攻击反转的也行。鳞虫、LIGHT 以外的「异虫」只要是爬虫类族就不降；里侧表示的怪兽不受影响。
攻击力只有 300 的阿波克立普斯异虫是「异虫」，不降。 -/
theorem puzzle1031_opera_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let f := fun (i : Nat) (t : Option Target) => [Action.changePosition i, .trigger 0 t] ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := wormOpera.toMonster .faceDown; let w := wormDimikles.toMonster;
    let s := fun (m o : List Monster) => State.setup
      { monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [k, w, y] [opticlops.toMonster, wormBarses.toMonster, hyo.toMonster .faceDown]) (f 0 none),
      see (s [k, wormDrake.toMonster] [d]) (f 0 none),
      see (s [k, y] [wormApocalypse.toMonster .faceDown]) (f 0 none),
      see (s [y, opticlops.toMonster] [k]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p),
      see (s [y, opticlops.toMonster] [k, hyo.toMonster]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p ++ a 1 0)] =
    [some ([["欧佩拉异虫", "迪米克雷斯异虫", "巨斧袭击者"], ["红色独眼巨人", "巴尔萨斯异虫", "冰"], [], [], [], [], [], []], [[8000, 8000],
      [400, 1700, 1200], [1300, 1400, 800], [800, 1400, 1150], [1700, 1500, 1200], [2, 2, 2], [2, 2, 0]]),
      some ([["欧佩拉异虫", "鳞虫"], ["冰"], [], [], [], [], [], []], [[8000, 8000], [400, 1400], [300], [800, 1500],
      [1200], [2, 2], [1]]), some ([["欧佩拉异虫", "巨斧袭击者"], ["阿波克立普斯异虫"], [], [], [], [], [], []], [[8000, 8000],
      [400, 1200], [300], [800, 1150], [200], [2, 2], [0]]), some ([["巨斧袭击者", "红色独眼巨人"], [], [], [], [],
      ["欧佩拉异虫"], [], []], [[8000, 8000], [1200, 1300], [], [1150, 1700], [], [2, 2], []]), some ([["巨斧袭击者",
      "红色独眼巨人"], [], [], [], [], ["欧佩拉异虫", "冰"], [], []], [[8000, 7000], [1200, 1300], [], [1150, 1700], [], [2,
      2], []])] := by decide +kernel

/-- 维多利异虫：反转时，「异虫」的爬虫类族怪兽以外的双方场上的表侧表示怪兽全部破坏，这张卡的攻击力上升自己墓地的「异虫」爬虫类族怪兽的数量 × 500；别的怪兽（冰）不算。里侧表示的怪兽不破坏，向它攻击的怪兽也会破坏。 -/
theorem puzzle1031_victory_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let f := fun (i : Nat) (t : Option Target) => [Action.changePosition i, .trigger 0 t] ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := wormVictory.toMonster .faceDown; let w := wormDimikles.toMonster;
    let s := fun (m o : List Monster) (g : List Card) => State.setup
      { monsters := m, grave := g, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [k, w, y] [opticlops.toMonster, wormBarses.toMonster, hyo.toMonster .faceDown] []) (f 0 none),
      see (s [k, wormDrake.toMonster] [d] [wormOpera, wormKing, hyo]) (f 0 none),
      see (s [y, opticlops.toMonster] [k] []) (b ++ a 1 0 ++ [.trigger 0 none] ++ p),
      see (s [bujinYamato.toMonster, wormWarlord.toMonster] [k] []) (b ++ a 1 0 ++ [.trigger 0 none] ++ p)] =
    [some ([["维多利异虫", "迪米克雷斯异虫"], ["巴尔萨斯异虫", "冰"], [], [], ["巨斧袭击者"], ["红色独眼巨人"], [], []], [[8000, 8000], [0,
      1700], [1400, 800], [2500, 1400], [1500, 1200], [2, 2], [2, 0]]), some ([["维多利异虫", "鳞虫"], [], [], [],
      ["欧佩拉异虫", "异虫王", "冰"], ["冰"], [], []], [[8000, 8000], [1000, 1400], [], [2500, 1500], [], [2, 2], []]),
      some ([[], ["维多利异虫"], [], [], ["巨斧袭击者", "红色独眼巨人"], [], [], []], [[7300, 8000], [], [0], [], [2500], [],
      [1]]), some ([["异虫战神"], ["维多利异虫"], [], [], ["武神-倭"], [], [], []], [[7850, 8000], [2350], [0], [1800],
      [2500], [2], [1]])] := by decide +kernel

/-- 鬼计狼人：反转时，给与对方双方场上盖放的卡（里侧表示的怪兽、盖放的魔法·陷阱卡）的数量 × 100 的伤害，表侧表示的场地魔法不算；没有盖放的卡也要发动。1 回合只能用 1 次（按卡名），第 2 只反转的话不诱发。
1 回合 1 次可以变成里侧守备表示，之后还能反转召唤。自己场上没有「鬼计」怪兽的话不能表侧表示召唤，盖放可以。 -/
theorem puzzle1031_warwolf_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let f := fun (i : Nat) (t : Option Target) => [Action.changePosition i, .trigger 0 t] ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := ghostrickWarwolf.toMonster .faceDown; let g := ghostrickStein.toMonster; let c := mirrorForce.toSet;
    let s := fun (h : List Card) (m o : List Monster) (l r : List SetCard) => State.setup
      { hand := h, monsters := m, spellTraps := l, deck := [umi] }
        { monsters := o, spellTraps := r, deck := [hinotama] };
    [see (s [] [k, g, hyo.toMonster .faceDown] [d, hyo.toMonster .faceDown] [c, umi.toFaceUp] [c, c]) (f 0 none),
      see (s [] [k, g] [y] [] []) (f 0 none), see (s [] [k, y] [y] [c] [c]) (f 0 none),
      see (s [] [k, k, g] [y] [c] []) (f 0 none ++ [.changePosition 1]),
      see (s [] [k, k, g] [y] [c] []) (f 0 none ++ f 1 none),
      see (s [] [ghostrickWarwolf.toMonster] [y] [c] []) ([.ignite 0 [] none] ++ p),
      see (s [] [ghostrickWarwolf.toMonster] [y] [c] []) ([.ignite 0 [] none] ++ p ++ f 0 none),
      see (s [ghostrickWarwolf] [g] [] [] []) ([.summon 0 []] ++ p),
      see (s [ghostrickWarwolf] [y] [] [] []) [.summon 0 []],
      see (s [ghostrickWarwolf] [y] [] [] []) [.set 0 []],
      see (s [] [y] [k] [c] [c, c]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p)] =
    [some ([["鬼计狼人", "鬼计科学怪人", "冰"], ["冰", "冰"], [], [], [], [], ["神圣防护罩 -反射镜力-", "海"], ["神圣防护罩 -反射镜力-",
      "神圣防护罩 -反射镜力-"]], [[8000, 7500], [1400, 1600, 800], [800, 800], [1500, 0, 1200], [1200, 1200], [2, 2, 0],
      [1, 0]]), some ([["鬼计狼人", "鬼计科学怪人"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [1400, 1600],
      [1700], [1500, 0], [1150], [2, 2], [2]]), some ([["鬼计狼人", "巨斧袭击者"], ["巨斧袭击者"], [], [], [], [],
      ["神圣防护罩 -反射镜力-"], ["神圣防护罩 -反射镜力-"]], [[8000, 7800], [1400, 1700], [1700], [1500, 1150], [1150], [2, 2],
      [2]]), some ([["鬼计狼人", "鬼计狼人", "鬼计科学怪人"], ["巨斧袭击者"], [], [], [], [], ["神圣防护罩 -反射镜力-"], []], [[8000,
      7800], [1400, 1400, 1600], [1700], [1500, 1500, 0], [1150], [2, 2, 2], [2]]), none, some ([["鬼计狼人"],
      ["巨斧袭击者"], [], [], [], [], ["神圣防护罩 -反射镜力-"], []], [[8000, 8000], [1400], [1700], [1500], [1150], [0],
      [2]]), some ([["鬼计狼人"], ["巨斧袭击者"], [], [], [], [], ["神圣防护罩 -反射镜力-"], []], [[8000, 7900], [1400], [1700],
      [1500], [1150], [2], [2]]), some ([["鬼计科学怪人", "鬼计狼人"], [], [], [], [], [], [], []], [[8000, 8000], [1600,
      1400], [], [0, 1500], [], [2, 2], []]), none, some ([["巨斧袭击者", "鬼计狼人"], [], [], [], [], [], [], []],
      [[8000, 8000], [1700, 1400], [], [1150, 1500], [], [2, 0], []]), some ([["巨斧袭击者"], [], [], [], [],
      ["鬼计狼人"], ["神圣防护罩 -反射镜力-"], ["神圣防护罩 -反射镜力-", "神圣防护罩 -反射镜力-"]], [[7700, 8000], [1700], [], [1150], [],
      [2], []])] := by decide +kernel

/-! ## 残局 1032：神圣魔术师

自己手卡有太阳之书（1 只里侧表示怪兽变成表侧攻击表示），场上有里侧守备表示的神圣魔术师（攻 600；反转时，自己墓地 1 张魔法卡加入手卡，之后可以从卡组把 1 只圣魔术师或者神圣魔术师里侧守备表示特殊召唤），卡组有圣魔术师
（攻 300；反转时，自己墓地 1 张魔法卡加入手卡），墓地有死者苏生、昼夜的大火灾（800 伤害）、青眼白龙（攻 3000）和恶魔召唤（攻 2500）。

第 1 次把死者苏生加入手卡，特殊召唤青眼白龙；用太阳之书翻开特殊召唤出来的圣魔术师，再把刚用过的死者苏生加入手卡，特殊召唤恶魔召唤：600 + 300 + 3000 + 2500。第 1 次把昼夜的大火灾加入手卡的话，
死者苏生只能用 1 次：800 + 600 + 300 + 3000。 -/

def puzzle1032 (lp : Nat) : State :=
  State.setup
    { hand := [bookOfTaiyou], monsters := [magicianOfFaithfulness.toMonster .faceDown],
      grave := [monsterReborn, ookazi, blueEyesWhiteDragon, summonedSkull], deck := [magicianOfFaith] }
    { lp }

theorem puzzle1032_line :
    (puzzle1032 6400).isLethal [.changePosition 0, .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .choose (some (.deck 0 true)), .activate 1 (some (.grave .mine 1)), .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .trigger 0 (some (.grave .mine 2)), .pass, .pass,
      .activate 0 (some (.grave .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass,
      .attack 3 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1032_wins : (puzzle1032 6400).Wins := by win_search

theorem puzzle1032_lp6401 : ¬ (puzzle1032 6401).Wins := by no_win_search

/-- 异虫贵族：被对方怪兽的攻击反转的场合，给与对方那只怪兽的攻击力一半的伤害，被战斗破坏的话也给；攻击力用突进变高了的话伤害也变多。反转召唤、用太阳之书翻开、表侧守备表示被攻击的话都不行。 -/
theorem puzzle1032_noble_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster;
    let k := wormNoble.toMonster .faceDown; let g := gigaGagagigo.toMonster;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [g] [k]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p),
      see (s [] [y] [k]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p),
      see (s [rushRecklessly] [y] [k]) (b ++ [.attack 0 (some 0), .activate 0 (some (.monster .mine 0))]
        ++ p ++ p ++ [.trigger 0 none] ++ p), see (s [] [k] [y]) [.changePosition 0],
      see (s [] [k] [y]) [.changePosition 0, .trigger 0 none],
      see (s [] [y] [wormNoble.toMonster .defense]) (b ++ a 0 0),
      see (s [bookOfTaiyou] [y] [k]) ([.activate 0 (some (.monster .opp 0))] ++ p)] =
    [some ([["歧蜥·魔蜥义豪"], [], [], [], [], ["异虫贵族"], [], []], [[6775, 8000], [2450], [], [1500], [], [2], []]),
      some ([["巨斧袭击者"], ["异虫贵族"], [], [], [], [], [], []], [[6450, 8000], [1700], [1500], [1150], [2400], [2],
      [1]]), some ([["巨斧袭击者"], ["异虫贵族"], [], [], ["突进"], [], [], []], [[6800, 8000], [2400], [1500], [1150],
      [2400], [2], [1]]), some ([["异虫贵族"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [1500], [1700],
      [2400], [1150], [2], [2]]), none, some ([["巨斧袭击者"], ["异虫贵族"], [], [], [], [], [], []], [[7300, 8000],
      [1700], [1500], [1150], [2400], [2], [1]]), some ([["巨斧袭击者"], ["异虫贵族"], [], [], ["太阳之书"], [], [], []],
      [[8000, 8000], [1700], [1500], [1150], [2400], [2], [2]])] := by decide +kernel

/-- 看门狗：反转之后，这个回合对方不能特殊召唤：对方的活死人的呼声不能发动；被攻击反转的话，主要阶段 2 不能用死者苏生。自己还可以特殊召唤，对方的通常召唤不受影响。表侧表示的看门狗被攻击、还没有反转的时候没有这个效果。 -/
theorem puzzle1032_dog_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let f := fun (i : Nat) (t : Option Target) => [Action.changePosition i, .trigger 0 t] ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := guardDog.toMonster .faceDown; let c := callOfTheHaunted.toSet;
    let u := [Action.activateSet 0 (some (.grave .opp 0))];
    let s := fun (h : List Card) (m o : List Monster) (r : List SetCard) => State.setup
      { hand := h, monsters := m, grave := [axeRaider], extra := [trafficGhost], deck := [umi] }
        { monsters := o, spellTraps := r, grave := [axeRaider], deck := [hinotama] };
    [see (s [] [k, y] [d] [c]) (f 0 none ++ b ++ [.attack 1 (some 0), .pass] ++ u),
      see (s [] [k, y] [d] [c]) (b ++ [.attack 1 (some 0), .pass] ++ u ++ p),
      see (s [monsterReborn] [k] [d] []) (f 0 none ++ [.activate 0 (some (.grave .mine 0))] ++ p),
      see (s [monsterReborn] [y] [k] []) (b ++ a 0 0 ++ [.trigger 0 none]
        ++ p ++ [.toMain2, .activate 0 (some (.grave .mine 0))]),
      see (s [monsterReborn] [y] [k] []) ([.activate 0 (some (.grave .mine 0))] ++ p),
      see (s [hyo] [y] [k] []) (b ++ a 0 0 ++ [.trigger 0 none] ++ p ++ [.toMain2, .summon 0 []] ++ p),
      see (s [monsterReborn] [y] [guardDog.toMonster] [])
        (b ++ a 0 0 ++ [.toMain2, .activate 0 (some (.grave .mine 0))] ++ p)] =
    [none, some ([["看门狗", "巨斧袭击者"], ["冰", "巨斧袭击者"], [], [], ["巨斧袭击者"], [], [], ["活死人的呼声"]], [[8000, 8000],
      [1500, 1700], [800, 1700], [500, 1150], [1200, 1150], [0, 2], [1, 2]]), some ([["看门狗", "巨斧袭击者"], ["冰"],
      [], [], ["死者苏生"], ["巨斧袭击者"], [], []], [[8000, 8000], [1500, 1700], [800], [500, 1150], [1200], [2, 2],
      [1]]), none, some ([["巨斧袭击者", "巨斧袭击者"], ["看门狗"], [], [], ["死者苏生"], ["巨斧袭击者"], [], []], [[8000, 8000],
      [1700, 1700], [1500], [1150, 1150], [500], [2, 2], [0]]), some ([["巨斧袭击者", "冰"], [], [], [], ["巨斧袭击者"],
      ["巨斧袭击者", "看门狗"], [], []], [[8000, 8000], [1700, 800], [], [1150, 1200], [], [2, 2], []]),
      some ([["巨斧袭击者", "巨斧袭击者"], [], [], [], ["死者苏生"], ["巨斧袭击者", "看门狗"], [], []], [[8000, 7800], [1700, 1700],
      [], [1150, 1150], [], [2, 2], []])] := by decide +kernel

/-- 神圣魔术师：反转时，选择自己墓地 1 张魔法卡加入手卡，之后可以从卡组把 1 只圣魔术师或者神圣魔术师里侧守备表示特殊召唤；不特殊召唤、卡组里没有、怪兽区域没有空位的话也能把魔法卡加入手卡。墓地没有魔法卡不行，
不能表侧表示特殊召唤。1 回合只能用 1 次（按卡名）。 -/
theorem puzzle1032_faith_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let f := fun (i : Nat) (t : Option Target) => [Action.changePosition i, .trigger 0 t] ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := magicianOfFaithfulness; let m := k.toMonster .faceDown; let t := some (Target.grave .mine 0);
    let c := fun (i : Nat) => [Action.choose (some (.deck i true))];
    let s := fun (l : List Monster) (e : List Card) (g : List Card) => State.setup
      { monsters := l, deck := e, grave := g } { monsters := [y], deck := [hinotama] };
    [see (s [m] [umi, magicianOfFaith, k] [potOfGreed]) (f 0 t ++ c 1),
      see (s [m] [umi, magicianOfFaith, k] [potOfGreed]) (f 0 t ++ c 2),
      see (s [m] [umi, magicianOfFaith, k] [potOfGreed]) (f 0 t ++ [.choose none]),
      see (s [m] [umi, mysticalElf] [potOfGreed]) (f 0 t),
      see (s [m] [umi, magicianOfFaith] [mirrorForce, hyo]) [.changePosition 0, .trigger 0 t],
      see (s [m] [umi, magicianOfFaith] [potOfGreed]) (f 0 t ++ [.choose (some (.deck 1 false))]),
      see (s [m, m] [umi, magicianOfFaith] [potOfGreed, hinotama])
        (f 0 t ++ [.choose none, .changePosition 1, .trigger 0 t]),
      see (s [m, m] [umi, magicianOfFaith] [potOfGreed, hinotama]) (f 0 t ++ [.choose none, .changePosition 1]),
      see (s [m, d, d, d, d] [umi, magicianOfFaith] [potOfGreed]) (f 0 t)] =
    [some ([["神圣魔术师", "圣魔术师"], ["巨斧袭击者"], ["强欲之壶"], [], [], [], [], [], ["海", "神圣魔术师"], ["火球"]], [[8000, 8000],
      [600, 300], [1700], [800, 400], [1150], [2, 0], [2]]), some ([["神圣魔术师", "神圣魔术师"], ["巨斧袭击者"], ["强欲之壶"], [],
      [], [], [], [], ["海", "圣魔术师"], ["火球"]], [[8000, 8000], [600, 600], [1700], [800, 800], [1150], [2, 0],
      [2]]), some ([["神圣魔术师"], ["巨斧袭击者"], ["强欲之壶"], [], [], [], [], [], ["海", "圣魔术师", "神圣魔术师"], ["火球"]], [[8000,
      8000], [600], [1700], [800], [1150], [2], [2]]), some ([["神圣魔术师"], ["巨斧袭击者"], ["强欲之壶"], [], [], [], [],
      [], ["海", "圣精灵"], ["火球"]], [[8000, 8000], [600], [1700], [800], [1150], [2], [2]]), none, none, none,
      some ([["神圣魔术师", "神圣魔术师"], ["巨斧袭击者"], ["强欲之壶"], [], ["火球"], [], [], [], ["海", "圣魔术师"], ["火球"]], [[8000,
      8000], [600, 600], [1700], [800, 800], [1150], [2, 2], [2]]), some ([["神圣魔术师", "冰", "冰", "冰", "冰"],
      ["巨斧袭击者"], ["强欲之壶"], [], [], [], [], [], ["海", "圣魔术师"], ["火球"]], [[8000, 8000], [600, 800, 800, 800, 800],
      [1700], [800, 1200, 1200, 1200, 1200], [1150], [2, 1, 1, 1, 1], [2]])] := by decide +kernel

/-! ## 残局 1033：自然樱桃

自己手卡有地碎（对方场上守备力最高的 1 只表侧表示怪兽破坏），盖放着强制脱出装置（场上 1 只怪兽回到手卡），场上有巨斧袭击者（攻 1700）和双生精灵（攻 1900）。对方场上有自然樱桃（守 200；被对方从场上送去墓地的场合，
可以从卡组把最多 2 只自然樱桃里侧守备表示特殊召唤）和冰（守 1200），卡组有 2 只自然樱桃。

地碎破坏的是守备力高的冰，自然樱桃用强制脱出装置回到手卡，没有送去墓地，不会诱发：1700 + 1900。反过来让冰回到手卡的话，自然樱桃被破坏，会再出来 2 只，最多只有双生精灵向它攻击的 1900 − 200。 -/

def puzzle1033 (lp : Nat) : State :=
  State.setup
    { hand := [smashingGround], spellTraps := [compulsoryEvacuationDevice.toSet],
      monsters := [axeRaider.toMonster, geminiElf.toMonster] }
    { lp, monsters := [naturiaCherries.toMonster, hyo.toMonster], deck := [naturiaCherries, naturiaCherries] }

theorem puzzle1033_line :
    (puzzle1033 3600).isLethal [.activate 0 none, .pass, .pass, .activateSet 0 (some (.monster .opp 0)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle1033_wins : (puzzle1033 3600).Wins := by win_search

theorem puzzle1033_lp3601 : ¬ (puzzle1033 3601).Wins := by no_win_search

/-- 薰风隼：场上表侧表示的这张卡被战斗以外送去墓地时，可以从自己卡组把 1 只「薰风」怪兽里侧守备表示特殊召唤：被地碎、雷击、给死者的供物破坏的都行，对方的也行。里侧表示的、被战斗破坏的不行；作为上级召唤的祭品、同调素材、
加农炮兵的代价送去墓地的话错过时点。 -/
theorem puzzle1033_falco_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster;
    let k := gustoFalco; let u := k.toMonster; let e := smashingGround;
    let c := [Action.choose (some (.deck 0 true))];
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, extra := [magicalAndroid], deck := [gustoEgul, umi, gustoCodor] }
        { monsters := o, deck := [hinotama, gustoCodor] };
    [see (s [e] [y] [u]) ([.activate 0 none] ++ p ++ [.trigger 0 none] ++ p ++ c),
      see (s [e] [y] [u]) ([.activate 0 none] ++ p ++ [.trigger 0 none] ++ p ++ [.choose (some (.deck 1 true))]),
      see (s [raigeki] [y] [k.toMonster .faceDown]) ([.activate 0 none] ++ p ++ [.trigger 0 none]),
      see (s [raigeki] [y] [u])
        ([.activate 0 none] ++ p ++ [.trigger 0 none] ++ p ++ [.choose (some (.deck 1 true))]),
      see (s [offeringsToTheDoomed] [y, u] [u])
        ([.activate 0 (some (.monster .mine 1))] ++ p ++ [.trigger 0 none] ++ p ++ c),
      see (s [offeringsToTheDoomed] [y, u] [u])
        ([.activate 0 (some (.monster .mine 1))] ++ p ++ [.trigger 0 none] ++ p ++ [.choose (some (.deck 0 false))]),
      see (s [] [y] [u]) (b ++ a 0 0 ++ [.toMain2]), see (s [garvas] [u] []) ([.summon 0 [0]] ++ p),
      see (s [garvas] [u] []) ([.summon 0 [0]] ++ p ++ [.trigger 0 none]),
      see (s [] [u, hunterDragon.toMonster] []) [.extraSummon 0 [0, 1] false],
      see (s [] [u, hunterDragon.toMonster] []) [.extraSummon 0 [0, 1] false, .trigger 0 none],
      see (s [] [u, cannonSoldier.toMonster] []) ([.ignite 1 [0] none] ++ p ++ [.trigger 0 none])] =
    [none, some ([["巨斧袭击者"], ["薰风鹫"], [], [], ["地碎"], ["薰风隼"], [], [], ["薰风鹰", "海", "薰风鹫"], ["火球"]], [[8000,
      8000], [1700], [1000], [1150], [400], [2], [0]]), none, some ([["巨斧袭击者"], ["薰风鹫"], [], [], ["雷击"],
      ["薰风隼"], [], [], ["薰风鹰", "海", "薰风鹫"], ["火球"]], [[8000, 8000], [1700], [1000], [1150], [400], [2], [0]]),
      some ([["巨斧袭击者", "薰风鹰"], ["薰风隼"], [], [], ["薰风隼", "给死者的供物"], [], [], [], ["海", "薰风鹫"], ["火球", "薰风鹫"]],
      [[8000, 8000], [1700, 200], [600], [1150, 400], [1400], [2, 0], [2]]), none, some ([["巨斧袭击者"], [], [],
      [], [], ["薰风隼"], [], [], ["薰风鹰", "海", "薰风鹫"], ["火球", "薰风鹫"]], [[8000, 6900], [1700], [], [1150], [],
      [2], []]), some ([["加尔瓦斯"], [], [], [], ["薰风隼"], [], [], [], ["薰风鹰", "海", "薰风鹫"], ["火球", "薰风鹫"]],
      [[8000, 8000], [2000], [], [1700], [], [2], []]), none, some ([["魔力人造人"], [], [], [], ["薰风隼", "猎龙"], [],
      [], [], ["薰风鹰", "海", "薰风鹫"], ["火球", "薰风鹫"]], [[8000, 8000], [2400], [], [1700], [], [2], []]), none,
      none] := by decide +kernel

/-- 自然樱桃：自己的这张卡被对方从场上送去墓地的场合（战斗、效果都行，里侧守备表示被攻击破坏也行），可以从卡组把最多 2 只自然樱桃里侧守备表示特殊召唤；只剩 1 个空位的话只能 1 只，1 只都不选不行。不发动可以，
卡组里没有、被自己的卡破坏的话不能发动。 -/
theorem puzzle1033_cherries_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := naturiaCherries; let u := k.toMonster;
    let c := fun (l : List Nat) => [Action.choose (some (.many (l.map (·, true))))];
    let e := [Action.activate 0 none] ++ p ++ [.trigger 0 none] ++ p;
    let s := fun (h : List Card) (m o : List Monster) (e : List Card) => State.setup
      { hand := h, monsters := m, deck := [umi, k] } { monsters := o, deck := e };
    [see (s [] [y] [u] [k, umi, k]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p ++ c [0, 2]),
      see (s [smashingGround] [y] [u] [k, umi, k]) (e ++ c [0]),
      see (s [smashingGround] [y] [u] [k, umi, k]) (e ++ c [1]),
      see (s [smashingGround] [y] [u] [k, k, k]) (e ++ c [0, 1, 2]),
      see (s [smashingGround] [y] [u] [k, k]) (e ++ [.choose none]),
      see (s [smashingGround] [y] [u] [k, k]) (e ++ [.choose (some (.many [(0, false)]))]),
      see (s [offeringsToTheDoomed] [y] [u, d, d, d, d] [k, umi, k])
        ([.activate 0 (some (.monster .opp 0))] ++ p ++ [.trigger 0 none] ++ p ++ c [0, 2]),
      see (s [offeringsToTheDoomed] [y] [u, d, d, d, d] [k, umi, k])
        ([.activate 0 (some (.monster .opp 0))] ++ p ++ [.trigger 0 none] ++ p ++ c [2]),
      see (s [smashingGround] [y] [u] [k, umi]) ([.activate 0 none] ++ p ++ [.pass]),
      see (s [smashingGround] [y] [u] [umi]) ([.activate 0 none] ++ p ++ [.trigger 0 none]),
      see (s [offeringsToTheDoomed] [u] [] [k])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ [.trigger 0 none]),
      see (s [offeringsToTheDoomed] [u] [] [k]) ([.activate 0 (some (.monster .mine 0))] ++ p),
      see (s [] [y] [k.toMonster .faceDown] [k, k]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p ++ c [0, 1])] =
    [some ([["巨斧袭击者"], ["自然樱桃", "自然樱桃"], [], [], [], ["自然樱桃"], [], [], ["海", "自然樱桃"], ["海"]], [[8000, 6500],
      [1700], [200, 200], [1150], [200, 200], [2], [0, 0]]), some ([["巨斧袭击者"], ["自然樱桃"], [], [], ["地碎"],
      ["自然樱桃"], [], [], ["海", "自然樱桃"], ["海", "自然樱桃"]], [[8000, 8000], [1700], [200], [1150], [200], [2], [0]]),
      none, none, none, none, none, some ([["巨斧袭击者"], ["冰", "冰", "冰", "冰", "自然樱桃"], [], [], ["给死者的供物"],
      ["自然樱桃"], [], [], ["海", "自然樱桃"], ["自然樱桃", "海"]], [[8000, 8000], [1700], [800, 800, 800, 800, 200], [1150],
      [1200, 1200, 1200, 1200, 200], [2], [1, 1, 1, 1, 0]]), some ([["巨斧袭击者"], [], [], [], ["地碎"], ["自然樱桃"], [],
      [], ["海", "自然樱桃"], ["自然樱桃", "海"]], [[8000, 8000], [1700], [], [1150], [], [2], []]), none, none,
      some ([[], [], [], [], ["自然樱桃", "给死者的供物"], [], [], [], ["海", "自然樱桃"], ["自然樱桃"]], [[8000, 8000], [], [],
      [], [], [], []]), some ([["巨斧袭击者"], ["自然樱桃", "自然樱桃"], [], [], [], ["自然樱桃"], [], [], ["海", "自然樱桃"], []],
      [[8000, 8000], [1700], [200, 200], [1150], [200, 200], [2], [0, 0]])] := by decide +kernel

/-! ## 残局 1034：子型企鹅、电池人-纽扣型

自己手卡有充电池人（5 星，攻 1800；召唤成功时，可以从手卡·卡组把 1 只「电池人」怪兽特殊召唤；攻击力上升自己场上的雷族怪兽数量 × 300），场上有里侧守备表示的子型企鹅（攻 400；反转过的这张卡被送去墓地时，
从墓地把 1 只「企鹅」怪兽特殊召唤）和电池人-纽扣型（攻 100；反转时，从卡组把 1 只 4 星以下的「电池人」怪兽特殊召唤），墓地有飞企鹅（攻 1200），卡组有 2 只电池人-单三型（自己场上的都是攻击表示的话，
攻击力上升它的数量 × 1000）。

先把子型企鹅反转召唤，再解放它召唤充电池人，这样飞企鹅回到场上；充电池人、电池人-纽扣型各把 1 只电池人-单三型特殊召唤：（1800 + 4 × 300）+ 2 × 2000 + 1200 + 100。
直接把里侧表示的子型企鹅解放的话，飞企鹅出不来，少 1200。 -/

def puzzle1034 (lp : Nat) : State :=
  State.setup
    { hand := [batterymanCharger], grave := [flyingPenguin], deck := [batterymanAA, batterymanAA],
      monsters := [punyPenguin.toMonster .faceDown, batterymanMicroCell.toMonster .faceDown] }
    { lp }

theorem puzzle1034_line :
    (puzzle1034 8300).isLethal [.changePosition 0, .pass, .pass, .summon 0 [0],
      .trigger 0 (some (.grave .mine 0)), .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none,
      .pass, .pass, .pass, .pass, .attack 3 none, .pass, .pass, .pass, .pass, .attack 4 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle1034_wins : (puzzle1034 8300).Wins := by win_search

theorem puzzle1034_lp8301 : ¬ (puzzle1034 8301).Wins := by no_win_search

/-- 子型企鹅：反转过的这张卡被送去墓地时，从自己墓地把这张卡以外的 1 只「企鹅」怪兽特殊召唤（必发）；被战斗破坏的、作为祭品送去墓地的、用太阳之书翻开的都行。没有反转过的不行；反转之后又变成里侧表示、再送去墓地的话不行，
再翻开一次就又行。冰、别的子型企鹅不能选。 -/
theorem puzzle1034_puny_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster;
    let k := punyPenguin; let m := k.toMonster .faceDown; let e := offeringsToTheDoomed;
    let v := [Action.changePosition 0] ++ p; let t := fun (i : Nat) => [Action.trigger 0 (some (.grave .mine i))];
    let o := fun (h i : Nat) => [Action.activate h (some (.monster .mine i))] ++ p;
    let s := fun (h : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := l, grave := [flyingPenguin, hyo, k], deck := [umi] }
        { monsters := [y], grave := [boltPenguin], deck := [hinotama] };
    [see (s [e] [m]) (v ++ o 0 0 ++ t 0 ++ p), see (s [e] [m]) (v ++ o 0 0 ++ t 1),
      see (s [e] [m]) (v ++ o 0 0 ++ t 2), see (s [e] [k.toMonster]) (o 0 0),
      see (s [e] [k.toMonster]) (o 0 0 ++ t 0),
      see (s [bookOfMoon, e, bookOfTaiyou] [m]) (v ++ o 0 0 ++ [.activate 1 (some (.monster .mine 0))]
        ++ p ++ o 0 0 ++ t 0 ++ p),
      see (s [bookOfMoon, garvas] [m]) (v ++ o 0 0 ++ [.summon 0 [0]] ++ p),
      see (s [garvas] [m]) (v ++ [.summon 0 [0]] ++ t 0 ++ p),
      see (s [bookOfTaiyou, garvas] [m]) (o 0 0 ++ [.summon 0 [0]] ++ t 0 ++ p),
      see (State.setup
        { monsters := [y], deck := [umi] }
          { monsters := [m], grave := [flyingPenguin], deck := [hinotama] }
          ) (b ++ a 0 0 ++ [.trigger 0 (some (.grave .opp 0))] ++ p)] =
    [some ([["飞企鹅"], ["巨斧袭击者"], [], [], ["冰", "子型企鹅", "子型企鹅", "给死者的供物"], ["电击企鹅"], [], []], [[8000, 8000],
      [1200], [1700], [1000], [1150], [2], [2]]), none, none, some ([[], ["巨斧袭击者"], [], [], ["飞企鹅", "冰", "子型企鹅",
      "子型企鹅", "给死者的供物"], ["电击企鹅"], [], []], [[8000, 8000], [], [1700], [], [1150], [], [2]]), none,
      some ([["飞企鹅"], ["巨斧袭击者"], [], [], ["冰", "子型企鹅", "月之书", "太阳之书", "子型企鹅", "给死者的供物"], ["电击企鹅"], [], []],
      [[8000, 8000], [1200], [1700], [1000], [1150], [2], [2]]), some ([["加尔瓦斯"], ["巨斧袭击者"], [], [], ["飞企鹅",
      "冰", "子型企鹅", "月之书", "子型企鹅"], ["电击企鹅"], [], []], [[8000, 8000], [2000], [1700], [1700], [1150], [2], [2]]),
      some ([["加尔瓦斯", "飞企鹅"], ["巨斧袭击者"], [], [], ["冰", "子型企鹅", "子型企鹅"], ["电击企鹅"], [], []], [[8000, 8000], [2000,
      1200], [1700], [1700, 1000], [1150], [2, 2], [2]]), some ([["加尔瓦斯", "飞企鹅"], ["巨斧袭击者"], [], [], ["冰",
      "子型企鹅", "太阳之书", "子型企鹅"], ["电击企鹅"], [], []], [[8000, 8000], [2000, 1200], [1700], [1700, 1000], [1150], [2,
      2], [2]]), some ([["巨斧袭击者"], ["飞企鹅"], [], [], [], ["子型企鹅"], [], []], [[8000, 8000], [1700], [1200],
      [1150], [1000], [2], [2]])] := by decide +kernel

/-- 电池人-纽扣型：反转时，从自己卡组把 1 只这张卡以外的 4 星以下的「电池人」怪兽特殊召唤（必发）；反转过的这张卡被战斗破坏送去墓地时抽 1 张卡（必发）。被攻击反转的话两个效果依次处理。没有反转过的、
被给死者的供物破坏的都不抽卡。 -/
theorem puzzle1034_cell_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let f := fun (i : Nat) (t : Option Target) => [Action.changePosition i, .trigger 0 t] ++ p;
    let y := axeRaider.toMonster;
    let k := batterymanMicroCell; let m := k.toMonster .faceDown;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))]; let q := batterymanD;
    let s := fun (h : List Card) (l r : List Monster) (e : List Card) => State.setup
      { hand := h, monsters := l, deck := e } { monsters := r, deck := [umi, q, hinotama] };
    [see (s [] [m] [y] [umi, q, k]) (f 0 none ++ c 1), see (s [] [m] [y] [umi, q, k]) (f 0 none ++ c 2),
      see (s [] [m] [y] [umi, batterymanAA]) (f 0 none ++ c 1 ++ b ++ a 0 0 ++ [.trigger 0 none] ++ p),
      see (s [] [k.toMonster] [y] [umi]) (b ++ a 0 0),
      see (s [] [k.toMonster] [y] [umi]) (b ++ a 0 0 ++ [.trigger 0 none]),
      see (s [offeringsToTheDoomed] [m] [y] [umi, batterymanAA])
        (f 0 none ++ c 1 ++ [.activate 0 (some (.monster .mine 0))] ++ p ++ [.trigger 0 none]),
      see (s [] [y] [m] [umi])
        (b ++ a 0 0 ++ [.trigger 0 none] ++ p ++ [.choose (some (.deck 1 true)), .trigger 0 none] ++ p)] =
    [some ([["电池人-纽扣型", "电池人-单一型"], ["巨斧袭击者"], [], [], [], [], [], [], ["海", "电池人-纽扣型"], ["海", "电池人-单一型",
      "火球"]], [[8000, 8000], [100, 0], [1700], [100, 1900], [1150], [2, 2], [2]]), none, some ([["电池人-单三型"],
      ["巨斧袭击者"], ["海"], [], ["电池人-纽扣型"], [], [], [], [], ["海", "电池人-单一型", "火球"]], [[6400, 8000], [1000],
      [1700], [0], [1150], [2], [2]]), some ([[], ["巨斧袭击者"], [], [], ["电池人-纽扣型"], [], [], [], ["海"], ["海",
      "电池人-单一型", "火球"]], [[6400, 8000], [], [1700], [], [1150], [], [2]]), none, none, some ([["巨斧袭击者"],
      ["电池人-单一型"], [], ["海"], [], ["电池人-纽扣型"], [], [], ["海"], ["火球"]], [[8000, 8000], [1700], [0], [1150],
      [1900], [2], [1]])] := by decide +kernel

/-! ## 残局 1035：地中族邪界兽·第勒钛电怪

自己手卡有月之书（1 只表侧表示怪兽变成里侧守备表示），场上有里侧守备表示的地中族邪界兽·第勒钛电怪（攻 1900；反转时，可以得到对方场上 1 只里侧守备表示怪兽的控制权）和巨斧袭击者（攻 1700）。对方场上有青眼白龙
（攻 3000）、宇宙女王（攻 2900）和表侧攻击表示的企鹅士兵（攻 750；反转时，可以让场上最多 2 只怪兽回到手卡）。

月之书给攻击力最低的企鹅士兵用，得到它的控制权，再把它反转召唤，让青眼白龙和宇宙女王回到手卡：1900 + 1700 + 750。月之书给青眼白龙用、得到青眼白龙的话，宇宙女王和企鹅士兵还在：（3000 − 2900）+
（1900 − 750）+ 1700。 -/

def puzzle1035 (lp : Nat) : State :=
  State.setup
    { hand := [bookOfMoon], monsters := [subterrorBehemothVoltelluric.toMonster .faceDown, axeRaider.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, cosmoQueen.toMonster, penguinSoldier.toMonster] }

theorem puzzle1035_line :
    (puzzle1035 4350).isLethal [.activate 0 (some (.monster .opp 2)), .pass, .pass, .changePosition 0,
      .trigger 0 (some (.take .opp 2 .main)), .pass, .pass, .changePosition 2,
      .trigger 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩])), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1035_wins : (puzzle1035 4350).Wins := by win_search

theorem puzzle1035_lp4351 : ¬ (puzzle1035 4351).Wins := by no_win_search

/-- 地中族邪界兽·第勒钛电怪：反转时，可以得到对方场上 1 只里侧守备表示怪兽的控制权，之后可以把它反转召唤，用它的效果；表侧表示的、自己的怪兽不能选。1 回合只能用 1 次（按卡名），1 回合 1 次可以变成里侧守备表示。
自己的表侧表示怪兽变成里侧表示时，自己场上没有表侧表示怪兽的话，可以从手卡特殊召唤；还有别的表侧表示怪兽的话不行。 -/
theorem puzzle1035_volt_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let f := fun (i : Nat) (t : Option Target) => [Action.changePosition i, .trigger 0 t] ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := subterrorBehemothVoltelluric; let m := k.toMonster .faceDown; let u := manEaterBug.toMonster .faceDown;
    let t := fun (i : Nat) => some (Target.take .opp i .main);
    let o := [Action.activate 0 (some (.monster .mine 0))] ++ p;
    let s := fun (h : List Card) (l r : List Monster) => State.setup
      { hand := h, monsters := l, deck := [umi] } { monsters := r, deck := [hinotama] };
    [see (s [] [m] [opticlops.toMonster, u]) (f 0 (t 1)),
      see (s [] [m] [opticlops.toMonster, u]) (f 0 (t 1) ++ f 1 (some (.monster .opp 0))),
      see (s [] [m] [opticlops.toMonster, u]) [.changePosition 0, .trigger 0 (t 0)],
      see (s [] [m, u] [y]) [.changePosition 0, .trigger 0 (some (.take .mine 1 .main))],
      see (s [] [m, m] [u, u]) (f 0 (t 0) ++ [.changePosition 1]),
      see (s [] [m, m] [u, u]) (f 0 (t 0) ++ [.changePosition 1, .trigger 0 (t 0)]),
      see (s [] [m] [u]) (f 0 (t 0) ++ [.ignite 0 [] none] ++ p),
      see (s [bookOfMoon, k] [y] [d]) (o ++ [.trigger 0 none] ++ p),
      see (s [bookOfMoon, k] [y, d] [d]) (o ++ [.trigger 0 none]),
      see (s [bookOfTaiyou] [y] [k.toMonster .faceDown])
        ([.activate 0 (some (.monster .opp 0)), .pass, .pass, .trigger 0 (some (.take .mine 0 .main))])] =
    [some ([["地中族邪界兽·第勒钛电怪", "食人虫"], ["红色独眼巨人"], [], [], [], [], [], []], [[8000, 8000], [1900, 450], [1800],
      [3000, 600], [1700], [2, 0], [2]]), some ([["地中族邪界兽·第勒钛电怪", "食人虫"], [], [], [], [], ["红色独眼巨人"], [], []],
      [[8000, 8000], [1900, 450], [], [3000, 600], [], [2, 2], []]), none, none, some ([["地中族邪界兽·第勒钛电怪",
      "地中族邪界兽·第勒钛电怪", "食人虫"], ["食人虫"], [], [], [], [], [], []], [[8000, 8000], [1900, 1900, 450], [450], [3000,
      3000, 600], [600], [2, 2, 0], [0]]), none, some ([["地中族邪界兽·第勒钛电怪", "食人虫"], [], [], [], [], [], [], []],
      [[8000, 8000], [1900, 450], [], [3000, 600], [], [0, 0], []]), some ([["巨斧袭击者", "地中族邪界兽·第勒钛电怪"], ["冰"],
      [], [], ["月之书"], [], [], []], [[8000, 8000], [1700, 1900], [800], [1150, 3000], [1200], [0, 1], [1]]),
      none, none] := by decide +kernel

/-- 地中族邪界兽·直布油岩兽：反转时，可以把手卡 1 张「地中族」卡丢弃，抽 2 张卡；手卡没有「地中族」卡、自己卡组不到 2 张的话不能发动，丢弃别的卡不行，不发动可以。1 回合只能用 1 次（按卡名）。 -/
theorem puzzle1035_stalagmo_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let f := fun (i : Nat) (t : Option Target) => [Action.changePosition i, .trigger 0 t] ++ p;
    let y := axeRaider.toMonster;
    let k := subterrorBehemothStalagmo; let m := k.toMonster .faceDown; let q := subterrorNemesisArcher;
    let c := fun (i : Nat) => [Action.choose (some (.discard [i]))];
    let s := fun (h : List Card) (l : List Monster) (e : List Card) => State.setup
      { hand := h, monsters := l, deck := e } { monsters := [y], deck := [hinotama] };
    [see (s [hyo, q, k] [m] [umi, hinotama, sparks]) (f 0 none ++ c 1),
      see (s [hyo, q, k] [m] [umi, hinotama, sparks]) (f 0 none ++ c 2),
      see (s [hyo, q, k] [m] [umi, hinotama, sparks]) (f 0 none ++ c 0),
      see (s [hyo] [m] [umi, hinotama, sparks]) [.changePosition 0, .trigger 0 none],
      see (s [q] [m] [umi]) [.changePosition 0, .trigger 0 none],
      see (s [q] [m] [umi, sparks]) (f 0 none ++ c 0), see (s [q] [m] [umi, sparks]) [.changePosition 0, .pass],
      see (s [q, q] [m, m] [umi, sparks, hinotama, umi]) (f 0 none ++ c 0 ++ [.changePosition 1, .trigger 0 none])] =
    [some ([["地中族邪界兽·直布油岩兽"], ["巨斧袭击者"], ["冰", "地中族邪界兽·直布油岩兽", "海", "火球"], [], ["地中族射手"], [], [], [], ["火星"],
      ["火球"]], [[8000, 8000], [2800], [1700], [2100], [1150], [2], [2]]), some ([["地中族邪界兽·直布油岩兽"], ["巨斧袭击者"],
      ["冰", "地中族射手", "海", "火球"], [], ["地中族邪界兽·直布油岩兽"], [], [], [], ["火星"], ["火球"]], [[8000, 8000], [2800],
      [1700], [2100], [1150], [2], [2]]), none, none, none, some ([["地中族邪界兽·直布油岩兽"], ["巨斧袭击者"], ["海", "火星"], [],
      ["地中族射手"], [], [], [], [], ["火球"]], [[8000, 8000], [2800], [1700], [2100], [1150], [2], [2]]),
      some ([["地中族邪界兽·直布油岩兽"], ["巨斧袭击者"], ["地中族射手"], [], [], [], [], [], ["海", "火星"], ["火球"]], [[8000, 8000],
      [2800], [1700], [2100], [1150], [2], [2]]), none] := by decide +kernel

/-- 廷达魔三角之天使：反转时，可以从自己手卡·墓地把 1 只这张卡以外的反转怪兽里侧守备表示特殊召唤；冰这样的怪兽、这张卡自己的同名卡不行。在对方的战斗阶段发动的话，战斗阶段结束：那次攻击处理完就进入主要阶段 2，
别的怪兽不能再攻击；不发动的话还能继续攻击。1 回合只能用 1 次（按卡名）。 -/
theorem puzzle1035_angel_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let f := fun (i : Nat) (t : Option Target) => [Action.changePosition i, .trigger 0 t] ++ p;
    let y := axeRaider.toMonster;
    let k := tindangleAngel; let m := k.toMonster .faceDown;
    let h := fun (i : Nat) => [Action.choose (some (.hand i true))];
    let g := fun (i : Nat) => [Action.choose (some (.gy i true))];
    let s := fun (a : List Card) (l : List Monster) (g : List Card) => State.setup
      { hand := a, monsters := l, grave := g, deck := [umi] } { monsters := [y], deck := [hinotama] };
    let o := fun (a : List Card) => (State.setup
      { monsters := [battleOx.toMonster, opticlops.toMonster], deck := [umi] }
        { hand := a, monsters := [m], deck := [hinotama] }, b ++ [Action.attack 1 (some 0)] ++ p ++ p);
    [see (s [penguinSoldier, hyo, k] [m] [manEaterBug]) (f 0 none ++ h 0),
      see (s [penguinSoldier, hyo, k] [m] [manEaterBug]) (f 0 none ++ g 0),
      see (s [penguinSoldier, hyo, k] [m] [manEaterBug]) (f 0 none ++ h 1),
      see (s [penguinSoldier, hyo, k] [m] [manEaterBug]) (f 0 none ++ h 2),
      see (s [hyo, k] [m] [axeRaider, k]) [.changePosition 0, .trigger 0 none],
      see (s [penguinSoldier, manEaterBug] [m, m] []) (f 0 none ++ h 0 ++ [.changePosition 1, .trigger 0 none]),
      see (o [manEaterBug]).1 ((o [manEaterBug]).2 ++ [.trigger 0 none] ++ p ++ h 0),
      see (o [manEaterBug]).1 ((o [manEaterBug]).2 ++ [.trigger 0 none] ++ p ++ h 0 ++ [.attack 0 (some 0)]),
      see (o [manEaterBug]).1 ((o [manEaterBug]).2 ++ [.pass] ++ p ++ [.attack 0 (some 0)] ++ p ++ p),
      see (o [manEaterBug]).1 ((o [manEaterBug]).2 ++ [.trigger 0 none] ++ p ++ h 0 ++ [.changePosition 0])] =
    [some ([["廷达魔三角之天使", "企鹅士兵"], ["巨斧袭击者"], ["冰", "廷达魔三角之天使"], [], ["食人虫"], [], [], []], [[8000, 8000], [500,
      750], [1700], [1800, 500], [1150], [2, 0], [2]]), some ([["廷达魔三角之天使", "食人虫"], ["巨斧袭击者"], ["企鹅士兵", "冰",
      "廷达魔三角之天使"], [], [], [], [], []], [[8000, 8000], [500, 450], [1700], [1800, 600], [1150], [2, 0], [2]]),
      none, none, none, none, some ([["牛头人", "红色独眼巨人"], ["廷达魔三角之天使", "食人虫"], [], [], [], [], [], []], [[8000,
      8000], [1700, 1800], [500, 450], [1000, 1700], [1800, 600], [2, 2], [1, 0]]), none, some ([["牛头人",
      "红色独眼巨人"], ["廷达魔三角之天使"], [], ["食人虫"], [], [], [], []], [[7900, 8000], [1700, 1800], [500], [1000, 1700],
      [1800], [2, 2], [1]]), some ([["牛头人", "红色独眼巨人"], ["廷达魔三角之天使", "食人虫"], [], [], [], [], [], []], [[8000,
      8000], [1700, 1800], [500, 450], [1000, 1700], [1800, 600], [1, 2], [1, 0]])] := by decide +kernel

/-! ## 残局 1036：活回忆之羽衣精

自己手卡有活回忆之羽衣精（攻 800；自己和对方的表侧表示怪兽各 1 只变成里侧守备表示，这张卡从手卡·墓地特殊召唤），场上有表侧表示的企鹅士兵（攻 750；反转时，可以让场上最多 2 只怪兽回到手卡）和巨斧袭击者（攻 1700）。
对方场上有青眼白龙（攻 3000）和宇宙女王（攻 2900）。

自己这边选已经是表侧表示的企鹅士兵，变成里侧守备表示之后再反转召唤，对方的 2 只怪兽都回到手卡：800 + 750 + 1700。选巨斧袭击者的话，企鹅士兵不能再反转，一点伤害都没有。 -/

def puzzle1036 (lp : Nat) : State :=
  State.setup
    { hand := [retTimeReviverEmitTer], monsters := [penguinSoldier.toMonster, axeRaider.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, cosmoQueen.toMonster] }

theorem puzzle1036_line :
    (puzzle1036 3250).isLethal [.rise false 0 (some (.duo { on := [⟨.mine, true, 0⟩, ⟨.opp, true, 0⟩] } {})),
      .pass, .pass, .changePosition 0, .trigger 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩])), .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1036_wins : (puzzle1036 3250).Wins := by win_search

theorem puzzle1036_lp3251 : ¬ (puzzle1036 3251).Wins := by no_win_search

/-- 月全食之书：丢弃 1 张手卡，场上 2 只表侧表示怪兽变成里侧守备表示；自己的、对方的都能选。里侧表示的怪兽、连接怪兽、只选 1 只、没有手卡可以丢弃的话都不行。连锁强制脱出装置让 1 只回到手卡的话，
另 1 只还是变成里侧守备表示。 -/
theorem puzzle1036_book_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := bookOfLunarEclipse; let t := fun (l : List Spot) => some (Target.duo { on := l } {});
    let u := special trafficGhost.toMonster .extra;
    let a := fun (l : List Spot) => [Action.activate 0 (t l) [0]] ++ p;
    let s := fun (h : List Card) (m o : List Monster) (r : List SetCard) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, spellTraps := r, deck := [hinotama] };
    [see (s [k, hyo] [y] [opticlops.toMonster, d] []) (a [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩]),
      see (s [k, hyo] [y] [opticlops.toMonster, d] []) (a [⟨.mine, true, 0⟩, ⟨.opp, true, 1⟩]),
      see (s [k, hyo] [y] [opticlops.toMonster, hyo.toMonster .faceDown] [])
        (a [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩]),
      see (s [k, hyo] [y] [opticlops.toMonster, u] []) (a [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩]),
      see (s [k, hyo] [y] [d] []) (a [⟨.opp, true, 0⟩]),
      see (s [k] [y] [opticlops.toMonster, d] []) [.activate 0 (t [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩])],
      see (s [k, hyo] [y] [opticlops.toMonster, d] [compulsoryEvacuationDevice.toSet])
        ([.activate 0 (t [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩]) [0], .activateSet 0 (some (.monster .opp 0))] ++ p)] =
    [some ([["巨斧袭击者"], ["红色独眼巨人", "冰"], [], [], ["冰", "月全食之书"], [], [], []], [[8000, 8000], [1700], [1800, 800],
      [1150], [1700, 1200], [2], [0, 0]]), some ([["巨斧袭击者"], ["红色独眼巨人", "冰"], [], [], ["冰", "月全食之书"], [], [],
      []], [[8000, 8000], [1700], [1800, 800], [1150], [1700, 1200], [0], [2, 0]]), none, none, none, none,
      some ([["巨斧袭击者"], ["冰"], [], ["红色独眼巨人"], ["冰", "月全食之书"], ["强制脱出装置"], [], []], [[8000, 8000], [1700],
      [800], [1150], [1200], [2], [0]])] := by decide +kernel

/-- 活回忆之羽衣精：在手卡·墓地时，选择自己和对方的表侧表示怪兽各 1 只，变成里侧守备表示，把这张卡特殊召唤；从场上离开的场合除外。连接怪兽、里侧表示的怪兽、怪兽区域没有空位的话不行；1 回合只能用 1 次（按卡名）。
连锁强制脱出装置让 1 只回到手卡的话，另 1 只还是变成里侧守备表示，这张卡特殊召唤。 -/
theorem puzzle1036_emitter_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := retTimeReviverEmitTer; let t := some (Target.duo { on := [⟨.mine, true, 0⟩, ⟨.opp, true, 0⟩] } {});
    let u := special trafficGhost.toMonster .extra; let r := fun (g : Bool) (i : Nat) => [Action.rise g i t] ++ p;
    let s := fun (h g : List Card) (m o : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi] }
        { monsters := o, spellTraps := [compulsoryEvacuationDevice.toSet], deck := [hinotama] };
    [see (s [k] [] [y] [opticlops.toMonster]) (r false 0), see (s [] [hyo, k] [y] [d]) (r true 1),
      see (s [] [k] [y] [d]) (r true 0 ++ [.toBattle, .pass, .activateSet 0 (some (.monster .mine 1))] ++ p),
      see (s [k] [] [y] []) (r false 0), see (s [k] [] [y] [hyo.toMonster .faceDown]) (r false 0),
      see (s [k] [] [y] [u]) (r false 0),
      see (s [k, k] [] [y, y] [d, opticlops.toMonster]) (r false 0 ++ [.rise false 0 (some (.duo
        { on := [⟨.mine, true, 1⟩, ⟨.opp, true, 1⟩] } {}))]), see (s [k] [] [y, d, d, d, d] [d]) (r false 0),
      see (s [k] [] [y, d, d, d] [d]) (r false 0),
      see (s [k] [] [y] [d]) ([.rise false 0 t, .activateSet 0 (some (.monster .opp 0))] ++ p)] =
    [some ([["巨斧袭击者", "活回忆之羽衣精"], ["红色独眼巨人"], [], [], [], [], [], ["强制脱出装置"], [], []], [[8000, 8000], [1700,
      800], [1800], [1150, 0], [1700], [0, 2], [0]]), some ([["巨斧袭击者", "活回忆之羽衣精"], ["冰"], [], [], ["冰"], [], [],
      ["强制脱出装置"], [], []], [[8000, 8000], [1700, 800], [800], [1150, 0], [1200], [0, 2], [0]]),
      some ([["巨斧袭击者"], ["冰"], [], [], [], ["强制脱出装置"], [], [], ["活回忆之羽衣精"], []], [[8000, 8000], [1700], [800],
      [1150], [1200], [0], [0]]), none, none, none, none, none, some ([["巨斧袭击者", "冰", "冰", "冰", "活回忆之羽衣精"],
      ["冰"], [], [], [], [], [], ["强制脱出装置"], [], []], [[8000, 8000], [1700, 800, 800, 800, 800], [800], [1150,
      1200, 1200, 1200, 0], [1200], [0, 1, 1, 1, 2], [0]]), some ([["巨斧袭击者", "活回忆之羽衣精"], [], [], ["冰"], [],
      ["强制脱出装置"], [], [], [], []], [[8000, 8000], [1700, 800], [], [1150, 0], [], [0, 2], []])] := by decide +kernel

/-- 鬼计雪女：这张卡被战斗破坏送去墓地时，可以让破坏它的怪兽变成里侧守备表示，不能再变更表示形式；攻击的、被攻击的怪兽都行，里侧守备表示被攻击也行。不发动可以。同时被破坏的怪兽、连接怪兽、没有被战斗破坏的场合不行。 -/
theorem puzzle1036_yuki_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster;
    let k := ghostrickYukiOnna.toMonster; let u := special trafficGhost.toMonster .extra;
    let g := blueEyesWhiteDragon.toMonster;
    let s := fun (m o : List Monster) => State.setup
      { monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [k, y] [g]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p),
      see (s [k, y] [magidog.toMonster]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p ++ a 0 0),
      see (s [y] [k]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p), see (s [y] [k]) (b ++ a 0 0 ++ [.pass]),
      see (s [u] [k]) (b ++ a 0 0 ++ [.trigger 0 none]),
      see (s [y] [ghostrickYukiOnna.toMonster .faceDown]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p),
      see (s [k] [g]) (b ++ a 0 0 ++ [.pass]),
      see (s [k] [ghostrickYukiOnna.toMonster]) (b ++ a 0 0 ++ [.trigger 0 none])] =
    [some ([["巨斧袭击者"], ["青眼白龙"], [], [], ["鬼计雪女"], [], [], []], [[6000, 8000], [1700], [3000], [1150], [2500],
      [2], [0]]), some ([["巨斧袭击者"], [], [], [], ["鬼计雪女"], ["魔法犬"], [], []], [[7300, 8000], [1700], [], [1150],
      [], [2], []]), some ([["巨斧袭击者"], [], [], [], [], ["鬼计雪女"], [], []], [[8000, 7300], [1700], [], [1150], [],
      [0], []]), some ([["巨斧袭击者"], [], [], [], [], ["鬼计雪女"], [], []], [[8000, 7300], [1700], [], [1150], [],
      [2], []]), none, some ([["巨斧袭击者"], [], [], [], [], ["鬼计雪女"], [], []], [[8000, 8000], [1700], [], [1150],
      [], [0], []]), some ([[], ["青眼白龙"], [], [], ["鬼计雪女"], [], [], []], [[6000, 8000], [], [3000], [], [2500],
      [], [2]]), none] := by decide +kernel

/-! ## 残局 1037：停战协定、魔炮战机 达磨羯磨

自己盖放着魔炮战机 达磨羯磨（场上的怪兽全部变成里侧守备表示，之后还是表侧表示的怪兽送去墓地）和停战协定（里侧守备表示的怪兽全部变成表侧守备表示，反转怪兽的效果不发动，给与对方场上的效果怪兽数量 × 500 的伤害），
场上有表侧表示的食人虫（攻 450；反转时，场上 1 只怪兽破坏）和巨斧袭击者（攻 1700）。对方场上有正义盟军 雷铠兵（攻 2700，效果怪兽）和流量幽灵（连接怪兽，没有效果）。

先发动停战协定，这时表侧表示的效果怪兽有 2 只；再发动魔炮战机 达磨羯磨，不能变成守备表示的流量幽灵送去墓地；最后把食人虫反转召唤，破坏正义盟军 雷铠兵：2 × 500 + 450 + 1700。先发动魔炮战机 达磨羯磨、
马上发动停战协定的话，食人虫翻开时不发动效果，正义盟军 雷铠兵还在，只有 1000。 -/

def puzzle1037 (lp : Nat) : State :=
  State.setup
    { spellTraps := [destructiveDarumaKarmaCannon.toSet, ceasefire.toSet],
      monsters := [manEaterBug.toMonster, axeRaider.toMonster] }
    { lp, monsters := [allyOfJusticeThunderArmor.toMonster, special trafficGhost.toMonster .extra] }

theorem puzzle1037_line :
    (puzzle1037 3150).isLethal [.activateSet 1 none, .pass, .pass, .activateSet 0 none, .pass, .pass,
      .changePosition 0, .trigger 0 (some (.monster .opp 0)), .pass, .pass, .changePosition 1, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1037_wins : (puzzle1037 3150).Wins := by win_search

theorem puzzle1037_lp3151 : ¬ (puzzle1037 3151).Wins := by no_win_search

/-- 翻脸不认人：场上有等级和原本等级不同的表侧表示怪兽的话，场上的怪兽全部变成里侧守备表示。用了发条士兵的效果、以 8 星特殊召唤的半月龙 半径龙都算；没有这样的怪兽、那只怪兽已经变成里侧表示、只有连接怪兽的话不能发动。
连接怪兽没有守备表示，留在原来的样子。对方盖放的也能发动。 -/
theorem puzzle1037_turnabout_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := turnabout.toSet; let w := windUpSoldier.toMonster;
    let x := { special number39Utopia.toMonster .extra with xyzMats := [(hyo, false), (hyo, false)] };
    let i := [Action.ignite 0 [] none] ++ p; let e := [Action.activateSet 0 none] ++ p;
    let s := fun (h : List Card) (m o : List Monster) (l r : List SetCard) => State.setup
      { hand := h, monsters := m, spellTraps := l, deck := [umi] }
        { monsters := o, spellTraps := r, deck := [hinotama] };
    [see (s [] [w, y] [opticlops.toMonster, d] [k] []) (i ++ e),
      see (s [] [w, y] [opticlops.toMonster, d] [k] []) e,
      see (s [bookOfMoon] [w, y] [d] [k] []) (i ++ [.activate 0 (some (.monster .mine 0))] ++ p ++ e),
      see (s [] [special trafficGhost.toMonster .extra] [d] [k] []) e,
      see (s [] [w, special trafficGhost.toMonster .extra] [d] [k] []) (i ++ e),
      see (s [radiusTheHalfMoonDragon] [] [x] [k] []) ([.proc 0 false []] ++ p ++ e),
      see (s [] [w] [d] [] [k]) (i ++ [.toBattle, .pass, .activateSet 0 none] ++ p)] =
    [some ([["发条士兵", "巨斧袭击者"], ["红色独眼巨人", "冰"], [], [], ["翻脸不认人"], [], [], []], [[8000, 8000], [1800, 1700],
      [1800, 800], [1200, 1150], [1700, 1200], [0, 0], [0, 0]]), none, none, none, some ([["发条士兵", "流量幽灵"],
      ["冰"], [], [], ["翻脸不认人"], [], [], []], [[8000, 8000], [1800, 1800], [800], [1200, 0], [1200], [0, 2],
      [0]]), some ([["半月龙 半径龙"], ["No.39 希望皇 霍普"], [], [], ["翻脸不认人"], [], [], []], [[8000, 8000], [1400],
      [2500], [1200], [2000], [0], [0]]), some ([["发条士兵"], ["冰"], [], [], [], ["翻脸不认人"], [], []], [[8000, 8000],
      [1800], [800], [1200], [1200], [0], [0]])] := by decide +kernel

/-- 魔炮战机 达磨羯磨：场上的怪兽全部变成里侧守备表示，之后还是表侧表示的怪兽由控制者送去墓地：连接怪兽，王家长眠之谷在场时不受效果影响的守墓的异端者。这是按规则送去墓地，不受效果影响的怪兽也不能不送。
没有能变成里侧守备表示的怪兽的话不能发动。对方盖放的也能发动。 -/
theorem puzzle1037_karma_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := destructiveDarumaKarmaCannon.toSet; let u := special trafficGhost.toMonster .extra;
    let e := [Action.activateSet 0 none] ++ p; let h := gravekeepersHeretic.toMonster; let v := necrovalley.toFaceUp;
    let s := fun (m o : List Monster) (l r : List SetCard) => State.setup
      { monsters := m, spellTraps := l, deck := [umi] }
      { monsters := o, spellTraps := r, deck := [hinotama] };
    [see (s [y, u] [opticlops.toMonster, u] [k] []) e, see (s [y] [opticlops.toMonster, d] [k] []) e,
      see (s [u] [u] [k] []) e, see (s [hyo.toMonster .faceDown] [hyo.toMonster .faceDown] [k] []) e,
      see (s [y] [h, d] [v, k] []) ([.activateSet 1 none] ++ p), see (s [y] [h, d] [k] []) e,
      see (s [y] [h] [v, k] []) ([.activateSet 1 none] ++ p),
      see (s [u, y] [d] [] [k]) ([.toBattle, .pass, .activateSet 0 none] ++ p)] =
    [some ([["巨斧袭击者"], ["红色独眼巨人"], [], [], ["魔炮战机 达磨羯磨", "流量幽灵"], ["流量幽灵"], [], []], [[8000, 8000], [1700],
      [1800], [1150], [1700], [0], [0]]), some ([["巨斧袭击者"], ["红色独眼巨人", "冰"], [], [], ["魔炮战机 达磨羯磨"], [], [], []],
      [[8000, 8000], [1700], [1800, 800], [1150], [1700, 1200], [0], [0, 0]]), none, none, some ([["巨斧袭击者"],
      ["冰"], [], [], ["魔炮战机 达磨羯磨"], ["守墓的异端者"], ["王家长眠之谷"], []], [[8000, 8000], [1700], [800], [1150], [1200],
      [0], [0]]), some ([["巨斧袭击者"], ["守墓的异端者", "冰"], [], [], ["魔炮战机 达磨羯磨"], [], [], []], [[8000, 8000], [1700],
      [1800, 800], [1150], [1500, 1200], [0], [0, 0]]), some ([["巨斧袭击者"], [], [], [], ["魔炮战机 达磨羯磨"], ["守墓的异端者"],
      ["王家长眠之谷"], []], [[8000, 8000], [1700], [], [1150], [], [0], []]), some ([["巨斧袭击者"], ["冰"], [], [],
      ["流量幽灵"], ["魔炮战机 达磨羯磨"], [], []], [[8000, 8000], [1700], [800], [1150], [1200], [0], [0]])] := by decide +kernel

/-- 停战协定：场上的里侧守备表示怪兽全部变成表侧守备表示，反转怪兽的效果不发动，然后给与对方双方场上的效果怪兽的数量 × 500 的伤害。只有通常怪兽（表侧表示）、没有怪兽、只有没有效果的连接怪兽的话不能发动；
翻开的是通常怪兽的话没有伤害，但是可以发动。对方盖放的也能发动，伤害给我。 -/
theorem puzzle1037_ceasefire_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := ceasefire.toSet; let u := manEaterBug.toMonster .faceDown; let q := manEaterBug.toMonster;
    let e := [Action.activateSet 0 none] ++ p;
    let s := fun (m o : List Monster) (l r : List SetCard) => State.setup
      { monsters := m, spellTraps := l, deck := [umi] }
      { monsters := o, spellTraps := r, deck := [hinotama] };
    [see (s [u, y] [u, hyo.toMonster .faceDown] [k] []) e, see (s [y] [q] [k] []) e, see (s [y] [d] [k] []) e,
      see (s [y] [hyo.toMonster .faceDown] [k] []) e, see (s [y] [] [k] []) e, see (s [q] [] [k] []) e,
      see (s [u, q] [u] [] [k]) ([.toBattle, .pass, .activateSet 0 none] ++ p),
      see (s [u] [u] [k] []) (e ++ [.trigger 0 (some (.monster .opp 0))]),
      see (s [special trafficGhost.toMonster .extra] [y] [k] []) e] =
    [some ([["食人虫", "巨斧袭击者"], ["食人虫", "冰"], [], [], ["停战协定"], [], [], []], [[8000, 7000], [450, 1700], [450,
      800], [600, 1150], [600, 1200], [1, 2], [1, 1]]), some ([["巨斧袭击者"], ["食人虫"], [], [], ["停战协定"], [], [],
      []], [[8000, 7500], [1700], [450], [1150], [600], [2], [2]]), none, some ([["巨斧袭击者"], ["冰"], [], [],
      ["停战协定"], [], [], []], [[8000, 8000], [1700], [800], [1150], [1200], [2], [1]]), none, some ([["食人虫"], [],
      [], [], ["停战协定"], [], [], []], [[8000, 7500], [450], [], [600], [], [2], []]), some ([["食人虫", "食人虫"],
      ["食人虫"], [], [], [], ["停战协定"], [], []], [[6500, 8000], [450, 450], [450], [600, 600], [600], [1, 2],
      [1]]), none, none] := by decide +kernel

/-! ## 残局 1038：破坏城壁的大枪、蓄积硫酸的落穴

自己手卡有破坏城壁的大枪（装备怪兽攻击里侧守备表示怪兽的场合，攻击力上升 1500），盖放着蓄积硫酸的落穴（1 只里侧守备表示怪兽翻开，守备力 2000 以下的话破坏，比 2000 高的话回到里侧守备表示），场上有长枪龙（攻 1900，
贯穿）和巨斧袭击者（攻 1700）。对方场上有里侧守备表示的青眼白龙（守 2500）和岩石巨兵（守 2000）。

蓄积硫酸的落穴破坏守备力正好 2000 的岩石巨兵，长枪龙装备破坏城壁的大枪去攻击青眼白龙，巨斧袭击者直接攻击：（1900 + 1500 − 2500）+ 1700。蓄积硫酸的落穴对青眼白龙没有用，
那样只有长枪龙向岩石巨兵攻击的 1900 + 1500 − 2000；巨斧袭击者装备的话没有贯穿，只有长枪龙的 1900。 -/

def puzzle1038 (lp : Nat) : State :=
  State.setup
    { hand := [ballistaOfRampartSmashing], spellTraps := [acidTrapHole.toSet],
      monsters := [spearDragon.toMonster, axeRaider.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster .faceDown, giantSoldierOfStone.toMonster .faceDown] }

theorem puzzle1038_line :
    (puzzle1038 2600).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activateSet 0 (some (.monster .opp 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1038_wins : (puzzle1038 2600).Wins := by win_search

theorem puzzle1038_lp2601 : ¬ (puzzle1038 2601).Wins := by no_win_search

/-- 蓄积硫酸的落穴：场上 1 只里侧守备表示怪兽翻开，守备力 2000 以下的话破坏，比 2000 高的话回到里侧守备表示；正好 2000 也破坏，自己的怪兽也能选。表侧守备表示的不能选。翻开的是反转怪兽的话，反转效果不能发动：
食人虫已经破坏了，维多利异虫已经回到里侧表示了。 -/
theorem puzzle1038_acid_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let y := axeRaider.toMonster;
    let k := acidTrapHole.toSet;
    let e := fun (w : Side) (i : Nat) => [Action.activateSet 0 (some (.monster w i))] ++ p;
    let c := fun (x : Card) => x.toMonster .faceDown;
    let s := fun (m o : List Monster) (l r : List SetCard) => State.setup
      { monsters := m, spellTraps := l, deck := [umi] }
      { monsters := o, spellTraps := r, deck := [hinotama] };
    [see (s [y] [c hyo] [k] []) (e .opp 0), see (s [y] [c giantSoldierOfStone] [k] []) (e .opp 0),
      see (s [y] [c millenniumGolem] [k] []) (e .opp 0), see (s [c hyo, y] [] [k] []) (e .mine 0),
      see (s [y] [hyo.toMonster .defense] [k] []) (e .opp 0),
      see (s [y] [c manEaterBug] [k] []) (e .opp 0 ++ [.pass]),
      see (s [y] [c manEaterBug] [k] []) (e .opp 0 ++ [.trigger 0 (some (.monster .mine 0))]),
      see (s [y] [c wormVictory] [k] []) (e .opp 0 ++ [.pass]),
      see (s [y] [c hyo] [k] [bookOfTaiyou.toSet]) ([.activateSet 0 (some (.monster .opp 0)), .pass, .pass]),
      see (s [c hyo] [y] [] [k]) ([.toBattle, .pass, .activateSet 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["巨斧袭击者"], [], [], [], ["蓄积硫酸的落穴"], ["冰"], [], []], [[8000, 8000], [1700], [], [1150], [], [2],
      []]), some ([["巨斧袭击者"], [], [], [], ["蓄积硫酸的落穴"], ["岩石巨兵"], [], []], [[8000, 8000], [1700], [], [1150], [],
      [2], []]), some ([["巨斧袭击者"], ["千年石人"], [], [], ["蓄积硫酸的落穴"], [], [], []], [[8000, 8000], [1700], [2000],
      [1150], [2200], [2], [0]]), some ([["巨斧袭击者"], [], [], [], ["冰", "蓄积硫酸的落穴"], [], [], []], [[8000, 8000],
      [1700], [], [1150], [], [2], []]), none, some ([["巨斧袭击者"], [], [], [], ["蓄积硫酸的落穴"], ["食人虫"], [], []],
      [[8000, 8000], [1700], [], [1150], [], [2], []]), none, some ([["巨斧袭击者"], ["维多利异虫"], [], [], ["蓄积硫酸的落穴"],
      [], [], []], [[8000, 8000], [1700], [0], [1150], [2500], [2], [0]]), some ([["巨斧袭击者"], [], [], [],
      ["蓄积硫酸的落穴"], ["冰"], [], ["太阳之书"]], [[8000, 8000], [1700], [], [1150], [], [2], []]), some ([[], ["巨斧袭击者"],
      [], [], ["冰"], ["蓄积硫酸的落穴"], [], []], [[8000, 8000], [], [1700], [], [1150], [], [2]])] := by decide +kernel

/-- 进化的分歧点：自己场上 1 只表侧表示的爬虫类族怪兽破坏，从卡组把 1 只「进化虫」怪兽里侧守备表示特殊召唤；怪兽区域满了也行，破坏的怪兽让出了位置。别的种族、对方的、里侧表示的怪兽、卡组里没有「进化虫」的话不行。
连锁强制脱出装置让那只怪兽回到手卡的话，没有破坏，不特殊召唤。 -/
theorem puzzle1038_branch_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := evoBranch.toSet; let w := wormDimikles.toMonster;
    let e := fun (x : Side) (i : Nat) => [Action.activateSet 0 (some (.monster x i))] ++ p;
    let c := fun (i : Nat) (b : Bool) => [Action.choose (some (.deck i b))];
    let s := fun (m o : List Monster) (l r : List SetCard) (g : List Card) => State.setup
      { monsters := m, spellTraps := l, deck := g } { monsters := o, spellTraps := r, deck := [hinotama] };
    [see (s [w, y] [w] [k] [] [umi, evoltileWestlo, wormOpera]) (e .mine 0 ++ c 1 true),
      see (s [w, y] [w] [k] [] [umi, evoltileWestlo, wormOpera]) (e .mine 0 ++ c 2 true),
      see (s [w, y] [w] [k] [] [umi, evoltileWestlo, wormOpera]) (e .mine 0 ++ c 1 false),
      see (s [w, y] [w] [k] [] [umi, evoltileWestlo, wormOpera]) (e .mine 1),
      see (s [w, y] [w] [k] [] [umi, evoltileWestlo, wormOpera]) (e .opp 0),
      see (s [wormDimikles.toMonster .faceDown] [w] [k] [] [umi, evoltileWestlo]) (e .mine 0),
      see (s [w] [y] [k] [] [umi, wormOpera]) (e .mine 0),
      see (s [w, d, d, d, d] [y] [k] [] [umi, evoltileWestlo]) (e .mine 0 ++ c 1 true),
      see (s [w, y] [y] [k] [compulsoryEvacuationDevice.toSet] [umi, evoltileWestlo])
        ([.activateSet 0 (some (.monster .mine 0)), .activateSet 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["巨斧袭击者", "进化虫·西洛仙蜥"], ["迪米克雷斯异虫"], [], [], ["迪米克雷斯异虫", "进化的分歧点"], [], [], [], ["海", "欧佩拉异虫"],
      ["火球"]], [[8000, 8000], [1700, 700], [1700], [1150, 1900], [1400], [2, 0], [2]]), none, none, none, none,
      none, none, some ([["冰", "冰", "冰", "冰", "进化虫·西洛仙蜥"], ["巨斧袭击者"], [], [], ["迪米克雷斯异虫", "进化的分歧点"], [], [], [],
      ["海"], ["火球"]], [[8000, 8000], [800, 800, 800, 800, 700], [1700], [1200, 1200, 1200, 1200, 1900], [1150],
      [1, 1, 1, 1, 0], [2]]), some ([["巨斧袭击者"], ["巨斧袭击者"], ["迪米克雷斯异虫"], [], ["进化的分歧点"], ["强制脱出装置"], [], [],
      ["海", "进化虫·西洛仙蜥"], ["火球"]], [[8000, 8000], [1700], [1700], [1150], [1150], [2], [2]])] := by decide +kernel

/-- 破坏城壁的大枪：装备怪兽向里侧守备表示怪兽攻击的场合，只在伤害计算时攻击力上升 1500；表侧守备表示、攻击表示的怪兽不行，别的怪兽攻击不行。攻击力 1700 的巨斧袭击者能破坏里侧守备表示的青眼白龙。长枪龙装备的话，
贯穿伤害也多 1500。 -/
theorem puzzle1038_ballista_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster;
    let q := { axeRaider.toMonster with id := 5 };
    let k := { ballistaOfRampartSmashing.toFaceUp with attached := some 5 };
    let s := fun (h : List Card) (m o : List Monster) (l : List SetCard) => State.setup
      { hand := h, monsters := m, spellTraps := l, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [q] [millenniumGolem.toMonster .faceDown] [k]) (b ++ a 0 0),
      see (s [] [q] [millenniumGolem.toMonster .defense] [k]) (b ++ a 0 0),
      see (s [] [q] [millenniumGolem.toMonster .faceDown] [k]) (b ++ [.attack 0 (some 0)] ++ p),
      see (s [] [q, y] [millenniumGolem.toMonster .faceDown] [k]) (b ++ a 1 0),
      see (s [] [q] [hyo.toMonster] [k]) (b ++ a 0 0),
      see (s [ballistaOfRampartSmashing] [y] [blueEyesWhiteDragon.toMonster .faceDown] [])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ a 0 0),
      see (s [ballistaOfRampartSmashing] [spearDragon.toMonster] [hyo.toMonster .faceDown] [])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ a 0 0)] =
    [some ([["巨斧袭击者"], [], [], [], [], ["千年石人"], ["破坏城壁的大枪"], []], [[8000, 8000], [1700], [], [1150], [], [2],
      []]), some ([["巨斧袭击者"], ["千年石人"], [], [], [], [], ["破坏城壁的大枪"], []], [[7500, 8000], [1700], [2000], [1150],
      [2200], [2], [1]]), some ([["巨斧袭击者"], ["千年石人"], [], [], [], [], ["破坏城壁的大枪"], []], [[8000, 8000], [3200],
      [2000], [1150], [2200], [2], [0]]), some ([["巨斧袭击者", "巨斧袭击者"], ["千年石人"], [], [], [], [], ["破坏城壁的大枪"], []],
      [[7500, 8000], [1700, 1700], [2000], [1150, 1150], [2200], [2, 2], [1]]), some ([["巨斧袭击者"], [], [], [],
      [], ["冰"], ["破坏城壁的大枪"], []], [[8000, 7100], [1700], [], [1150], [], [2], []]), some ([["巨斧袭击者"], [], [],
      [], [], ["青眼白龙"], ["破坏城壁的大枪"], []], [[8000, 8000], [1700], [], [1150], [], [2], []]), some ([["长枪龙"], [],
      [], [], [], ["冰"], ["破坏城壁的大枪"], []], [[8000, 5800], [1900], [], [0], [], [1], []])] := by decide +kernel

/-! ## 残局 1039：鬼计南瓜灯

自己场上有巨斧袭击者（攻 1700）、红色独眼巨人（攻 1800）和长枪龙（攻 1900，贯穿）。对方场上没有卡，手卡有鬼计南瓜灯（守 0；直接攻击时可以让那次攻击无效，从手卡里侧守备表示特殊召唤）。

长枪龙最后攻击。对方在最后才发动的话，前面 2 只已经打中：1700 + 1800；在前面就发动的话，长枪龙向里侧守备表示的鬼计南瓜灯攻击，贯穿伤害 1900，比这更多。长枪龙先攻击的话，攻击无效，
另外 2 只里 1 只要去破坏鬼计南瓜灯，最多 1800。 -/

def puzzle1039 (lp : Nat) : State :=
  State.setup
    { monsters := [axeRaider.toMonster, opticlops.toMonster, spearDragon.toMonster] }
    { lp, hand := [ghostrickLantern] }

theorem puzzle1039_line :
    (puzzle1039 3500).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1039_wins : (puzzle1039 3500).Wins := by win_search

theorem puzzle1039_lp3501 : ¬ (puzzle1039 3501).Wins := by no_win_search

/-- 鬼计南瓜灯：对方怪兽直接攻击、或者自己场上的「鬼计」怪兽被选择作为攻击对象时，可以让那次攻击无效，从手卡里侧守备表示特殊召唤。攻击别的怪兽、里侧表示的「鬼计」怪兽、怪兽区域没有空位的时候不行，不发动可以。
自己场上没有「鬼计」怪兽的话不能表侧表示召唤。 -/
theorem puzzle1039_lantern_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := ghostrickLantern; let g := ghostrickStein.toMonster;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { monsters := m, deck := [umi] } { hand := h, monsters := o, deck := [hinotama] };
    [see (s [k] [y] []) (b ++ [.attack 0 none, .trigger 0 none] ++ p),
      see (s [k] [y] [g]) (b ++ [.attack 0 (some 0), .trigger 0 none] ++ p),
      see (s [k] [y] [g, d]) (b ++ [.attack 0 (some 1), .trigger 0 none]),
      see (s [k] [y] [ghostrickStein.toMonster .faceDown]) (b ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s [k] [y] []) (b ++ [.attack 0 none, .pass] ++ p ++ p),
      see (s [k, k] [y, y] []) (b ++ [.attack 0 none, .trigger 0 none] ++ p ++ a 1 0),
      see (s [k] [y, y] [g]) (b ++ [.attack 0 (some 0), .trigger 0 none] ++ p ++ a 1 1),
      see (s [k] [y] [d, d, d, d, g]) (b ++ [.attack 0 (some 4), .trigger 0 none]),
      see (State.setup { hand := [k], monsters := [y] } { monsters := [y] }) [.summon 0 []]] =
    [some ([["巨斧袭击者"], ["鬼计南瓜灯"], [], [], [], [], [], []], [[8000, 8000], [1700], [800], [1150], [0], [2],
      [0]]), some ([["巨斧袭击者"], ["鬼计科学怪人", "鬼计南瓜灯"], [], [], [], [], [], []], [[8000, 8000], [1700], [1600, 800],
      [1150], [0, 0], [2], [2, 0]]), none, none, some ([["巨斧袭击者"], [], [], ["鬼计南瓜灯"], [], [], [], []], [[8000,
      6300], [1700], [], [1150], [], [2], []]), some ([["巨斧袭击者", "巨斧袭击者"], [], [], ["鬼计南瓜灯"], [], ["鬼计南瓜灯"], [],
      []], [[8000, 8000], [1700, 1700], [], [1150, 1150], [], [2, 2], []]), some ([["巨斧袭击者", "巨斧袭击者"],
      ["鬼计科学怪人"], [], [], [], ["鬼计南瓜灯"], [], []], [[8000, 8000], [1700, 1700], [1600], [1150, 1150], [0], [2,
      2], [2]]), none, none] := by decide +kernel

/-- 鬼计霜精：对方怪兽直接攻击时，可以让那只怪兽变成里侧守备表示，从手卡里侧守备表示特殊召唤；攻击「鬼计」怪兽的不行，连接怪兽直接攻击的不行。和鬼计南瓜灯同时在手卡的话，用哪一张都行。 -/
theorem puzzle1039_jack_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster;
    let k := ghostrickJackfrost; let g := ghostrickStein.toMonster; let u := special trafficGhost.toMonster .extra;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { monsters := m, deck := [umi] } { hand := h, monsters := o, deck := [hinotama] };
    [see (s [k] [y] []) (b ++ [.attack 0 none, .trigger 0 none] ++ p),
      see (s [k] [y] [g]) (b ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s [k] [u] []) (b ++ [.attack 0 none, .trigger 0 none]),
      see (s [k] [y, y] []) (b ++ [.attack 0 none, .trigger 0 none] ++ p ++ a 1 0),
      see (s [k] [y] []) (b ++ [.attack 0 none, .pass] ++ p ++ p),
      see (s [k, ghostrickLantern] [y] []) (b ++ [.attack 0 none, .trigger 1 none, .pass] ++ p),
      see (s [k, ghostrickLantern] [y] []) (b ++ [.attack 0 none, .trigger 0 none, .pass] ++ p)] =
    [some ([["巨斧袭击者"], ["鬼计霜精"], [], [], [], [], [], []], [[8000, 8000], [1700], [800], [1150], [100], [0],
      [0]]), none, none, some ([["巨斧袭击者", "巨斧袭击者"], [], [], [], [], ["鬼计霜精"], [], []], [[8000, 8000], [1700,
      1700], [], [1150, 1150], [], [0, 2], []]), some ([["巨斧袭击者"], [], [], ["鬼计霜精"], [], [], [], []], [[8000,
      6300], [1700], [], [1150], [], [2], []]), some ([["巨斧袭击者"], ["鬼计南瓜灯"], [], ["鬼计霜精"], [], [], [], []],
      [[8000, 8000], [1700], [800], [1150], [0], [2], [0]]), some ([["巨斧袭击者"], ["鬼计霜精"], [], ["鬼计南瓜灯"], [], [],
      [], []], [[8000, 8000], [1700], [800], [1150], [100], [0], [0]])] := by decide +kernel

/-- 入魔梦魇骑士：用 2 只暗属性的 4 星怪兽超量召唤。对方把怪兽特殊召唤时，可以取除 1 个超量素材，让那些怪兽变成里侧守备表示：对方在自己回合、在我的战斗阶段用活死人的呼声的都行。没有超量素材、通常召唤、
特殊召唤的是连接怪兽、自己特殊召唤的话不行。 -/
theorem puzzle1039_night_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let y := axeRaider.toMonster;
    let u := fun (l : List Card) => { special evilswarmNightmare.toMonster .extra with xyzMats := l.map (·, false) };
    let k := u [hunterDragon, hunterDragon]; let r := [Action.activate 0 (some (.grave .mine 0))] ++ p;
    let c := callOfTheHaunted.toSet;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, grave := [opticlops], extra := [linkuriboh], deck := [umi] }
        { monsters := o, deck := [hinotama] };
    let q := State.setup
      { monsters := [k], deck := [umi] }
        { monsters := [y], grave := [opticlops], spellTraps := [c], deck := [hinotama] };
    let e := fun (x : Card) => State.setup
      { monsters := [opticlops.toMonster, x.toMonster], extra := [evilswarmNightmare], deck := [umi] }
        { deck := [hinotama] };
    [see (s [monsterReborn] [y] [k]) (r ++ [.trigger 0 none [0]] ++ p),
      see (s [monsterReborn] [y] [k]) (r ++ [.pass]),
      see (s [monsterReborn] [y] [u []]) (r ++ [.trigger 0 none [0]]),
      see (s [hyo] [y] [k]) [.summon 0 [], .trigger 0 none [0]],
      see (s [] [bunilla.toMonster] [k]) [.extraSummon 0 [0] false (.emz false), .trigger 0 none [0]],
      see (s [monsterReborn] [k] [y]) (r ++ [.trigger 0 none [0]]), see q
        ([.toBattle, .pass, .activateSet 0 (some (.grave .opp 0))] ++ p ++ [.trigger 0 none [1]] ++ p),
      see (e evilswarmHeliotrope) [.extraSummon 0 [0, 1] false], see (e axeRaider) [.extraSummon 0 [0, 1] false]] =
    [some ([["巨斧袭击者", "红色独眼巨人"], ["入魔梦魇骑士"], [], [], ["死者苏生"], ["猎龙"], [], []], [[8000, 8000], [1700, 1800],
      [950], [1150, 1700], [1950], [2, 0], [2]]), some ([["巨斧袭击者", "红色独眼巨人"], ["入魔梦魇骑士"], [], [], ["死者苏生"], [],
      [], []], [[8000, 8000], [1700, 1800], [950], [1150, 1700], [1950], [2, 2], [2]]), none, none, none, none,
      some ([["入魔梦魇骑士"], ["巨斧袭击者", "红色独眼巨人"], [], [], ["猎龙"], [], [], ["活死人的呼声"]], [[8000, 8000], [950], [1700,
      1800], [1950], [1150, 1700], [2], [2, 0]]), some ([["入魔梦魇骑士"], [], [], [], [], [], [], []], [[8000, 8000],
      [950], [], [1950], [], [2], []]), none] := by decide +kernel

/-! ## 残局 1040：正义盟军 陆军元帅

自己手卡有月之书（1 只表侧表示怪兽变成里侧守备表示），场上有正义盟军 陆军元帅（攻 2900；攻击破坏里侧守备表示怪兽送去墓地时抽 1 张卡）和巨斧袭击者（攻 1700），卡组最上面是昼夜的大火灾（800 伤害）。对方场上有青眼白龙
（攻 3000，守 2500）。

青眼白龙用月之书变成里侧守备表示，正义盟军 陆军元帅就能把它破坏，抽到昼夜的大火灾；巨斧袭击者直接攻击，主要阶段 2 再用昼夜的大火灾：1700 + 800。不用月之书的话打不过青眼白龙。 -/

def puzzle1040 (lp : Nat) : State :=
  State.setup
    { hand := [bookOfMoon], monsters := [special allyOfJusticeFieldMarshal.toMonster .extra, axeRaider.toMonster],
      deck := [ookazi, umi] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle1040_line :
    (puzzle1040 2500).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass, .toMain2, .activate 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle1040_wins : (puzzle1040 2500).Wins := by win_search

theorem puzzle1040_lp2501 : ¬ (puzzle1040 2501).Wins := by no_win_search

/-- 布局上钩拳：自己的怪兽被战斗破坏时，把 1 只攻击力在那只怪兽以下的怪兽从手卡·卡组里侧守备表示特殊召唤；攻击力看送去墓地之后的，用突进上升的不算。对方的怪兽被破坏、没有战斗破坏的时候不行，1 回合只能发动 1 张
（按卡名）。 -/
theorem puzzle1040_upper_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := setuppercut.toSet; let e := [Action.activateSet 0 none] ++ p; let g := blueEyesWhiteDragon.toMonster;
    let c := fun (i : Nat) => [Action.choose (some (.deck i true))];
    let h := fun (i : Nat) => [Action.choose (some (.hand i true))];
    let s := fun (h : List Card) (m o : List Monster) (l r : List SetCard) => State.setup
      { hand := h, monsters := m, spellTraps := l, deck := [umi, axeRaider, opticlops] }
        { monsters := o, spellTraps := r, deck := [hinotama, hyo, battleOx] };
    [see (s [hyo] [y] [g] [k] []) (b ++ a 0 0 ++ e ++ c 1),
      see (s [hyo] [y] [g] [k] []) (b ++ a 0 0 ++ e ++ h 0),
      see (s [hyo] [y] [g] [k] []) (b ++ a 0 0 ++ e ++ c 2),
      see (s [rushRecklessly] [y] [g] [k] [])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ a 0 0 ++ e ++ c 2),
      see (s [hyo] [g] [y] [k] []) (b ++ a 0 0 ++ e),
      see (s [] [y] [hyo.toMonster] [] [k]) (b ++ a 0 0 ++ [.pass] ++ e ++ c 1),
      see (s [] [y] [hyo.toMonster] [] [k]) (b ++ a 0 0 ++ [.pass] ++ e ++ c 2),
      see (s [hyo] [y, y] [g] [k, k] []) (b ++ a 0 0 ++ e ++ c 1 ++ a 0 0 ++ e), see (s [hyo] [y] [d] [k] []) e] =
    [some ([["巨斧袭击者"], ["青眼白龙"], ["冰"], [], ["巨斧袭击者", "布局上钩拳"], [], [], [], ["海", "红色独眼巨人"], ["火球", "冰",
      "牛头人"]], [[6700, 8000], [1700], [3000], [1150], [2500], [0], [2]]), some ([["冰"], ["青眼白龙"], [], [],
      ["巨斧袭击者", "布局上钩拳"], [], [], [], ["海", "巨斧袭击者", "红色独眼巨人"], ["火球", "冰", "牛头人"]], [[6700, 8000], [800],
      [3000], [1200], [2500], [0], [2]]), none, none, none, some ([["巨斧袭击者"], ["冰"], [], [], [], ["冰", "布局上钩拳"],
      [], [], ["海", "巨斧袭击者", "红色独眼巨人"], ["火球", "牛头人"]], [[8000, 7100], [1700], [800], [1150], [1200], [2],
      [0]]), none, none, none] := by decide +kernel

/-- 正义盟军 陆军元帅：用调整和 2 只以上的调整以外的怪兽同调召唤，用 1 只不行；不能用死者苏生特殊召唤。攻击破坏里侧守备表示的怪兽送去墓地时抽 1 张卡（必发）；破坏的是表侧守备表示、攻击表示的怪兽不行。
被它破坏的是食人虫的话，先处理食人虫的反转效果，再抽卡。 -/
theorem puzzle1040_marshal_rules :
    let ps := fun (m : Monster) => if m.pos == .attack then 2 else if m.pos == .defense then 1 else 0;
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp,
          t.me.monsters.map ps, t.opp.monsters.map ps]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := special allyOfJusticeFieldMarshal.toMonster .extra; let t := galaxySerpent.toMonster;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, grave := [{ allyOfJusticeFieldMarshal with proper := true }],
        extra := [allyOfJusticeFieldMarshal], deck := [umi, sparks] } { monsters := o, deck := [hinotama] };
    [see (s [] [k] [hyo.toMonster .faceDown]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p),
      see (s [] [k] [d]) (b ++ a 0 0 ++ [.trigger 0 none]),
      see (s [] [k] [hyo.toMonster]) (b ++ a 0 0 ++ [.trigger 0 none]),
      see (s [] [k, y] [manEaterBug.toMonster .faceDown]) (b ++ a 0 0 ++ [.trigger 0 (some (.monster .mine 1))]
        ++ p ++ [.trigger 0 none] ++ p),
      see (s [] [t, hunterDragon.toMonster, y] []) [.extraSummon 0 [0, 1, 2] false],
      see (s [] [darkResonator.toMonster, garvas.toMonster] []) [.extraSummon 0 [0, 1] false],
      see (s [monsterReborn] [] []) [.activate 0 (some (.grave .mine 0))]] =
    [some ([["正义盟军 陆军元帅"], [], ["海"], [], ["正义盟军 陆军元帅"], ["冰"], [], [], ["火星"], ["火球"]], [[8000, 8000], [2900],
      [], [2600], [], [2], []]), none, none, some ([["正义盟军 陆军元帅"], [], ["海"], [], ["正义盟军 陆军元帅", "巨斧袭击者"],
      ["食人虫"], [], [], ["火星"], ["火球"]], [[8000, 8000], [2900], [], [2600], [], [2], []]), some ([["正义盟军 陆军元帅"],
      [], [], [], ["正义盟军 陆军元帅", "银河海蛇", "猎龙", "巨斧袭击者"], [], [], [], ["海", "火星"], ["火球"]], [[8000, 8000], [2900],
      [], [2600], [], [2], []]), none, none] := by decide +kernel

end YuGiOh.Puzzles
