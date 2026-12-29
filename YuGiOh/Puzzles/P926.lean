import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 926～950

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 926：元素英雄 液态侠

自己手卡有融合，场上有元素英雄 液态侠（攻 1400；作为「英雄」融合怪兽的融合素材送去墓地的场合，抽 2 张，那之后丢弃 1 张手卡）和巨斧袭击者（攻 1700，地属性），卡组有牛头人（攻 1700）和昼夜的大火灾（800 伤害），
额外卡组有元素英雄 大地侠（攻 2200；融合召唤成功的场合，对方场上 1 只怪兽的攻击力变成一半，这张卡的攻击力上升那个数值）。对方场上有冰霜腕龙（攻 2600）。

2 只怪兽换成 1 只，但是抽到的牛头人可以通常召唤，丢弃的是昼夜的大火灾：2200 + 1700。 -/

def puzzle926 (lp : Nat) : State :=
  State.setup
    { hand := [polymerization], monsters := [elementalHEROLiquidSoldier.toMonster, axeRaider.toMonster],
      deck := [battleOx, ookazi], extra := [elementalHEROGaia] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle926_line :
    (puzzle926 3900).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [0, 1] false .main)),
      .trigger 0 (some (.monster .opp 0)), .trigger 0 none, .pass, .pass, .choose (some (.discard [1])),
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle926_wins : (puzzle926 3900).Wins := by win_search

theorem puzzle926_lp3901 : ¬ (puzzle926 3901).Wins := by no_win_search

/-- 毛绒动物·兔子：作为融合素材送去墓地的场合，可以把自己墓地 1 只锋利小鬼·剪刀或者别的「毛绒动物」怪兽加入手卡；同名怪兽、别的怪兽都不行，作为连接素材不行 -/
theorem puzzle926_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let u := fun (a b : List Nat) => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 a b false .main))];
    let k := fluffalRabbit.toMonster;
    let s := fun (o : List Card) => State.setup
      { hand := [polymerization], monsters := [k, elementalHEROSparkman.toMonster],
        grave := [fluffalCat, edgeImpSabres, fluffalRabbit, hyo], extra := o }
      { monsters := [y], spellTraps := [v] };
    let t := fun (i : Nat) => [Action.trigger 0 (some (.monster .opp 0)), .trigger 0 (some (.grave .mine i))];
    let o := [elementalHEROGaia];
    [see (s o) (u [] [0, 1] ++ t 0 ++ p), see (s o) (u [] [0, 1] ++ t 1 ++ p), see (s o) (u [] [0, 1] ++ t 2),
      see (s o) (u [] [0, 1] ++ t 3),
      see (s [lANphorhynchus]) [.extraSummon 0 [0, 1] false (.emz false), .trigger 0 (some (.grave .mine 0))]] =
    [some ([["元素英雄 大地侠"], ["巨斧袭击者"], ["毛绒动物·猫"], [], ["锋利小鬼·剪刀", "毛绒动物·兔子", "冰", "毛绒动物·兔子", "元素英雄 电光侠",
      "融合"], []], [[8000, 8000], [3050], [850]]), some ([["元素英雄 大地侠"], ["巨斧袭击者"], ["锋利小鬼·剪刀"], [],
      ["毛绒动物·猫", "毛绒动物·兔子", "冰", "毛绒动物·兔子", "元素英雄 电光侠", "融合"], []], [[8000, 8000], [3050], [850]]), none,
      none, none] := by decide +kernel

/-- 元素英雄 液态侠：作为「英雄」融合怪兽的融合素材，从场上、手卡送去墓地或者从墓地除外（奇迹融合）的场合，可以抽 2 张，那之后选 1 张手卡丢弃；作为连接素材不行。召唤的时候，
可以从墓地把 1 只 4 星以下的别的「英雄」怪兽特殊召唤；同名怪兽、「英雄」以外的怪兽、7 星的都不行。两个效果 1 回合只能有 1 次使用其中任意 1 个 -/
theorem puzzle926_liquid_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let u := fun (a b : List Nat) => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 a b false .main))];
    let k := elementalHEROLiquidSoldier; let r := k.toMonster;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, grave := g, deck := [bitron, digitron, hyo],
        extra := [elementalHERONovaMaster, lANphorhynchus] } { spellTraps := [v] };
    let d := fun (i : Nat) => [Action.choose (some (.discard [i]))]; let t := [Action.trigger 0 none] ++ p;
    let w := greatAngus.toMonster; let x := fun (i : Nat) => [Action.summon 0 [], .trigger 0 (some (.grave .mine i))];
    let g := [elementalHEROSparkman, k, hyo, elementalHERONeos];
    [see (s [polymerization] [] [r, w]) (u [] [0, 1] ++ t ++ d 0),
      see (s [polymerization] [] [r, w]) (u [] [0, 1] ++ t ++ d 1),
      see (s [polymerization, k] [] [w]) (u [0] [0] ++ t ++ d 0),
      see (s [miracleFusion] [k] [w])
        ([.activate 0 none] ++ p ++ [.choose (some (.fusion 0 [] [0] false .main [1]))] ++ t ++ d 0),
      see (s [] [] [r, w]) [.extraSummon 1 [0, 1] false (.emz false), .trigger 0 none], see (s [k] g []) (x 0 ++ p),
      see (s [k] g []) (x 1), see (s [k] g []) (x 2), see (s [k] g []) (x 3),
      see (s [k, polymerization] g [w]) (x 0 ++ p ++ u [] [0, 1] ++ [.trigger 0 none])] =
    [some ([["元素英雄 新星主"], [], ["数字机灵"], [], ["元素英雄 液态侠", "大型肉畜", "融合", "比特机灵"], [], ["冰"], [], [], []], [[8000,
      8000], [2600], []]), some ([["元素英雄 新星主"], [], ["比特机灵"], [], ["元素英雄 液态侠", "大型肉畜", "融合", "数字机灵"], [], ["冰"],
      [], [], []], [[8000, 8000], [2600], []]), some ([["元素英雄 新星主"], [], ["数字机灵"], [], ["元素英雄 液态侠", "大型肉畜",
      "融合", "比特机灵"], [], ["冰"], [], [], []], [[8000, 8000], [2600], []]), some ([["元素英雄 新星主"], [], ["数字机灵"], [],
      ["奇迹融合", "比特机灵"], [], ["冰"], [], ["元素英雄 液态侠", "大型肉畜"], []], [[8000, 8000], [2600], []]), none,
      some ([["元素英雄 液态侠", "元素英雄 电光侠"], [], [], [], ["元素英雄 液态侠", "冰", "元素英雄 新宇侠"], [], ["比特机灵", "数字机灵", "冰"], [],
      [], []], [[8000, 8000], [1400, 1600], []]), none, none, none, none] := by decide +kernel

/-- 合成兽融合（密码 63136489）的替身：幻爪之王 加泽尔把它从卡组加入手卡。

导入不了（素材要有兽族或者恶魔族怪兽，墓地里还有别的效果），这里只写卡名和种类，写成总是不能发动
（`ifControl`：要 99 只怪兽）。 -/
def chimeraFusion : Card :=
  { name := "合成兽融合", kind := .spell .quick .nothing, series := ["Chimera", "Fusion"],
    ifControl := [{ count := 99 }] }

/-- 极寒冰柱（密码 88477149）的替身：冰寒虎把它从卡组加入手卡。

导入不了（特殊召唤 2 只衍生物），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def twinPillarsOfIce : Card :=
  { name := "极寒冰柱", kind := .spell .quick .nothing, ifControl := [{ count := 99 }] }

/-! ## 残局 927：幻爪之王 加泽尔

自己手卡有融合和幻爪之王 加泽尔（攻 1500，4 星，地属性；召唤·特殊召唤的场合，从卡组把 1 只恶魔族·5 星怪兽加入手卡，作为融合素材送去墓地的场合，从卡组把 1 只幻想魔族怪兽加入手卡），场上有元素英雄 电光侠
（攻 1600），卡组有街头眼艺幻术师（攻 2000，4 星，幻想魔族）和暗魔界的霸王（攻 2000，5 星，恶魔族），额外卡组有元素英雄 大地侠（攻 2200；融合召唤成功的场合，对方场上 1 只怪兽的攻击力变成一半，
这张卡的攻击力上升那个数值）。对方场上有哥布林突击部队（攻 2300）。

手卡的幻爪之王 加泽尔不召唤，直接作为融合素材，把街头眼艺幻术师加入手卡再通常召唤：2200 + 2000。 -/

def puzzle927 (lp : Nat) : State :=
  State.setup
    { hand := [polymerization, gazelleTheKingOfMythicalClaws], monsters := [elementalHEROSparkman.toMonster],
      deck := [jongleurGhoulIllusionist, kingOfYamimakai], extra := [elementalHEROGaia] }
    { lp, monsters := [goblinAttackForce.toMonster] }

theorem puzzle927_line :
    (puzzle927 4200).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0] [0] false .main)),
      .trigger 0 (some (.monster .opp 0)), .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle927_wins : (puzzle927 4200).Wins := by win_search

theorem puzzle927_lp4201 : ¬ (puzzle927 4201).Wins := by no_win_search

/-- 幻爪之王 加泽尔：召唤·特殊召唤的场合，可以从卡组把 1 只恶魔族·5 星怪兽或者 1 张「合成兽融合」加入手卡；6 星的恶魔族怪兽、别的种族的怪兽都不行。从场上或者手卡作为融合素材送去墓地的场合，
可以从卡组把 1 只幻想魔族怪兽加入手卡；别的怪兽不行，作为连接素材不行 -/
theorem puzzle927_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let u := fun (a b : List Nat) => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 a b false .main))];
    let k := gazelleTheKingOfMythicalClaws;
    let s := fun (h : List Card) (m : List Monster) (o : List Card) => State.setup
      { hand := h, monsters := m, grave := [k],
        deck := [kingOfYamimakai, chimeraFusion, jongleurGhoulIllusionist, summonedSkull, hyo],
        extra := o } { monsters := [y], spellTraps := [v] };
    let r := k.toMonster; let w := elementalHEROSparkman.toMonster; let o := [elementalHEROGaia];
    let q := [Action.trigger 0 (some (.monster .opp 0))];
    [see (s [k] [] []) ([.summon 0 []] ++ t 0 ++ c 0), see (s [k] [] []) ([.summon 0 []] ++ t 0 ++ c 1),
      see (s [k] [] []) ([.summon 0 []] ++ t 0 ++ c 2), see (s [k] [] []) ([.summon 0 []] ++ t 0 ++ c 3),
      see (s [monsterReborn] [] []) ([.activate 0 (some (.grave .mine 0))] ++ p ++ t 0 ++ c 0),
      see (s [polymerization] [r, w] o) (u [] [0, 1] ++ q ++ t 0 ++ c 2),
      see (s [polymerization] [r, w] o) (u [] [0, 1] ++ q ++ t 0 ++ c 0),
      see (s [polymerization, k] [w] o) (u [0] [0] ++ q ++ t 0 ++ c 2),
      see (s [] [r, w] [lANphorhynchus]) [.extraSummon 0 [0, 1] false (.emz false), .trigger 0 none]] =
    [some ([["幻爪之王 加泽尔"], ["巨斧袭击者"], ["暗魔界的霸王"], [], ["幻爪之王 加泽尔"], [], ["合成兽融合", "街头眼艺幻术师", "恶魔召唤", "冰"], []],
      [[8000, 8000], [1500], [1700]]), some ([["幻爪之王 加泽尔"], ["巨斧袭击者"], ["合成兽融合"], [], ["幻爪之王 加泽尔"], [],
      ["暗魔界的霸王", "街头眼艺幻术师", "恶魔召唤", "冰"], []], [[8000, 8000], [1500], [1700]]), none, none, some ([["幻爪之王 加泽尔"],
      ["巨斧袭击者"], ["暗魔界的霸王"], [], ["死者苏生"], [], ["合成兽融合", "街头眼艺幻术师", "恶魔召唤", "冰"], []], [[8000, 8000], [1500],
      [1700]]), some ([["元素英雄 大地侠"], ["巨斧袭击者"], ["街头眼艺幻术师"], [], ["幻爪之王 加泽尔", "幻爪之王 加泽尔", "元素英雄 电光侠", "融合"], [],
      ["暗魔界的霸王", "合成兽融合", "恶魔召唤", "冰"], []], [[8000, 8000], [3050], [850]]), none, some ([["元素英雄 大地侠"],
      ["巨斧袭击者"], ["街头眼艺幻术师"], [], ["幻爪之王 加泽尔", "幻爪之王 加泽尔", "元素英雄 电光侠", "融合"], [], ["暗魔界的霸王", "合成兽融合", "恶魔召唤",
      "冰"], []], [[8000, 8000], [3050], [850]]), none] := by decide +kernel

/-- 冰寒虎：召唤·特殊召唤的场合，可以从卡组把 1 只 5 星以上的魔法师族·水属性怪兽或者 1 张「极寒冰柱」加入手卡；别的水属性怪兽都不行。这个卡名的效果 1 回合 1 次 -/
theorem puzzle927_tiger_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let k := frostTiger;
    let s := fun (h : List Card) => State.setup
      { hand := h, grave := [k], deck := [neoAquaMadoor, twinPillarsOfIce, hyo, abyssSoldier] }
        { monsters := [y], spellTraps := [v] }; let a := [Action.summon 0 []] ++ t 0;
    [see (s [k]) (a ++ c 0), see (s [k]) (a ++ c 1), see (s [k]) (a ++ c 2), see (s [k]) (a ++ c 3),
      see (s [monsterReborn]) ([.activate 0 (some (.grave .mine 0))] ++ p ++ t 0 ++ c 0),
      see (s [k, monsterReborn]) (a ++ c 0 ++ [.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none])] =
    [some ([["冰寒虎"], ["巨斧袭击者"], ["新水魔道士"], [], ["冰寒虎"], [], ["极寒冰柱", "冰", "深渊士兵"], []], [[8000, 8000], [1900],
      [1700]]), some ([["冰寒虎"], ["巨斧袭击者"], ["极寒冰柱"], [], ["冰寒虎"], [], ["新水魔道士", "冰", "深渊士兵"], []], [[8000,
      8000], [1900], [1700]]), none, none, some ([["冰寒虎"], ["巨斧袭击者"], ["新水魔道士"], [], ["死者苏生"], [], ["极寒冰柱", "冰",
      "深渊士兵"], []], [[8000, 8000], [1900], [1700]]), none] := by decide +kernel

/-! ## 残局 928：幻奏的音女 唐唐

自己手卡有死者苏生，场上有幻奏的音女 阿莉娅（攻 1600）和影依刺猬（攻 800），墓地有幻奏的音女 唐唐（攻 1000，光属性；特殊召唤成功的场合，自己场上有别的「幻奏」怪兽的话，从卡组·墓地把 1 张「融合」加入手卡），
卡组有融合，额外卡组有神影依·拿非利（攻 2800，素材是「影依」怪兽和光属性怪兽）。对方场上有巨斧袭击者（攻 1700）。

死者苏生让幻奏的音女 唐唐回来，拿到融合，再和影依刺猬融合召唤神影依·拿非利：1100 + 1600。幻奏的音女 唐唐作为素材的效果给与的 500 伤害，和幻奏的音女 阿莉娅下降的 500 攻击力正好抵消。 -/

def puzzle928 (lp : Nat) : State :=
  State.setup
    { hand := [monsterReborn], monsters := [ariaTheMelodiousDiva.toMonster, shaddollHedgehog.toMonster],
      deck := [polymerization], grave := [tamtamTheMelodiousDiva], extra := [elShaddollConstruct] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle928_line :
    (puzzle928 2700).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .activate 0 none, .pass, .pass,
      .choose (some (.fusion 0 [] [1, 2] false .main)), .pass, .pass, .pass, .pass, .pass, .toBattle, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle928_wins : (puzzle928 2700).Wins := by win_search

theorem puzzle928_lp2701 : ¬ (puzzle928 2701).Wins := by no_win_search

/-- 幻奏的音女 唐唐：特殊召唤成功的场合，自己场上有别的「幻奏」怪兽的话，可以从卡组或者墓地把 1 张「融合」加入手卡；没有别的「幻奏」怪兽不行，通常召唤不行。作为融合素材送去墓地的场合，
可以让自己场上 1 只攻击力 500 以上的「幻奏」怪兽的攻击力下降 500，给与对方 500 伤害；别的怪兽、攻击力只有 200 的怪兽都不行，作为连接素材不行。对象先离开了的话没有伤害 -/
theorem puzzle928_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let u := fun (a b : List Nat) => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 a b false .main))];
    let k := tamtamTheMelodiousDiva; let r := k.toMonster; let a := ariaTheMelodiousDiva.toMonster;
    let x := shaddollHedgehog.toMonster;
    let s := fun (h : List Card) (m : List Monster) (d g : List Card) => State.setup
      { hand := h, monsters := m, grave := g, deck := d, extra := [elShaddollConstruct, lANphorhynchus] }
        { monsters := [y], spellTraps := [v] };
    let b := [Action.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none] ++ p;
    let t := fun (i : Nat) => [Action.trigger 2 (some (.monster .mine i))]; let q := polymerization;
    let z := scoreTheMelodiousDiva.toMonster;
    [see (s [monsterReborn] [a] [hyo, q] [k]) (b ++ [.choose (some (.deck 1 false))]),
      see (s [monsterReborn] [a] [hyo] [k, q]) (b ++ [.choose (some (.gy 0 false))]),
      see (s [monsterReborn] [y] [hyo, q] [k]) (b.take 4),
      see (s [k] [a] [hyo, q] []) [.summon 0 [], .trigger 0 none],
      see (s [q] [r, x, a] [] []) (u [] [0, 1] ++ t 0 ++ p ++ p), see (s [q] [r, x, a] [] []) (u [] [0, 1] ++ t 1),
      see (s [q] [r, x, z] [] []) (u [] [0, 1] ++ t 0),
      see (s [] [r, x, a] [] []) [.extraSummon 1 [0, 1] false (.emz false), .trigger 0 (some (.monster .mine 0))],
      see (s [q] [r, x, a] [] []) (u [] [0, 1] ++ t 0 ++ p ++ [.activateSet 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["幻奏的音女 阿莉娅", "幻奏的音女 唐唐"], ["巨斧袭击者"], ["融合"], [], ["死者苏生"], [], ["冰"], []], [[8000, 8000], [1600,
      1000], [1700]]), some ([["幻奏的音女 阿莉娅", "幻奏的音女 唐唐"], ["巨斧袭击者"], ["融合"], [], ["死者苏生"], [], ["冰"], []],
      [[8000, 8000], [1600, 1000], [1700]]), none, none, some ([["幻奏的音女 阿莉娅", "神影依·拿非利"], ["巨斧袭击者"], [], [],
      ["幻奏的音女 唐唐", "影依刺猬", "融合"], [], [], []], [[8000, 7500], [1100, 2800], [1700]]), none, none, none,
      some ([["神影依·拿非利"], ["巨斧袭击者"], ["幻奏的音女 阿莉娅"], [], ["幻奏的音女 唐唐", "影依刺猬", "融合"], ["强制脱出装置"], [], []], [[8000,
      8000], [2800], [1700]])] := by decide +kernel

/-- 幻奏的音女 欧佩拉：召唤·反转召唤（被效果变成表侧表示也算）的回合不能攻击，特殊召唤的回合可以。作为融合素材送去墓地的场合可以发动，这回合自己场上的「幻奏」怪兽不会被战斗破坏，也不会被效果破坏，战斗伤害照样受到；
别的怪兽不受保护，不发动的话都会被破坏 -/
theorem puzzle928_opera_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let u := fun (a b : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 a b false .main))];
    let b := [Action.toBattle] ++ p;
    let k := operaTheMelodiousDiva; let r := k.toMonster; let a := ariaTheMelodiousDiva.toMonster;
    let x := shaddollHedgehog.toMonster;
    let s := fun (h : List Card) (m : List Monster) (g : List Card) => State.setup
      { hand := h, monsters := m, grave := g, extra := [elShaddollConstruct] }
        { monsters := [frostosaurus.toMonster], spellTraps := [v] };
    let t := [Action.trigger 2 none] ++ p ++ p; let q := polymerization; let w := offeringsToTheDoomed;
    let h := [Action.activate 0 (some (.monster .mine 0))] ++ p;
    let f := fun (i : Nat) => [Action.attack i (some 0), .pass, .pass, .pass, .pass];
    let z := State.setup
      { monsters := [k.toMonster .faceDown], spellTraps := [chaosInfinity.toSet], deck := [meklordArmyOfGranel] }
        { monsters := [frostosaurus.toMonster], spellTraps := [v] };
        let o := [Action.activateSet 0 none] ++ p ++ [.choose (some (.deck 0 false))];
    [see (s [q] [r, x, a] []) (u [] [0, 1] ++ t ++ b ++ f 0),
      see (s [q] [r, x, a] []) (u [] [0, 1] ++ [.pass, .pass, .pass] ++ p ++ b ++ f 0),
      see (s [q] [r, x, y] []) (u [] [0, 1] ++ t ++ b ++ f 0), see (s [q, w] [r, x, a] []) (u [] [0, 1] ++ t ++ h),
      see (s [q, w] [r, x, a] []) (u [] [0, 1] ++ [.pass, .pass, .pass] ++ p ++ h),
      see (s [k] [] []) ([.summon 0 []] ++ p ++ b ++ f 0), see (s [] [r] []) (b ++ f 0),
      see (s [monsterReborn] [] [k]) ([.activate 0 (some (.grave .mine 0))] ++ p ++ b ++ f 0),
      see (s [] [k.toMonster .faceDown] [])
        ([.changePosition 0] ++ p ++ b ++ f 0), see z (o ++ b ++ f 0), see z (o ++ b ++ f 1)] =
    [some ([["幻奏的音女 阿莉娅", "神影依·拿非利"], ["冰霜腕龙"], ["幻奏的音女 欧佩拉", "影依刺猬", "融合"], []], [[7000, 8000], [1600, 2800],
      [2600]]), some ([["神影依·拿非利"], ["冰霜腕龙"], ["幻奏的音女 欧佩拉", "影依刺猬", "融合", "幻奏的音女 阿莉娅"], []], [[7000, 8000],
      [2800], [2600]]), some ([["神影依·拿非利"], ["冰霜腕龙"], ["幻奏的音女 欧佩拉", "影依刺猬", "融合", "巨斧袭击者"], []], [[7100, 8000],
      [2800], [2600]]), some ([["幻奏的音女 阿莉娅", "神影依·拿非利"], ["冰霜腕龙"], ["幻奏的音女 欧佩拉", "影依刺猬", "融合", "给死者的供物"], []],
      [[8000, 8000], [1600, 2800], [2600]]), some ([["神影依·拿非利"], ["冰霜腕龙"], ["幻奏的音女 欧佩拉", "影依刺猬", "融合",
      "幻奏的音女 阿莉娅", "给死者的供物"], []], [[8000, 8000], [2800], [2600]]), none, some ([[], ["冰霜腕龙"], ["幻奏的音女 欧佩拉"],
      []], [[7700, 8000], [], [2600]]), some ([[], ["冰霜腕龙"], ["死者苏生", "幻奏的音女 欧佩拉"], []], [[7700, 8000], [],
      [2600]]), none, none, some ([["幻奏的音女 欧佩拉"], ["冰霜腕龙"], ["混沌无限", "机皇兵 神陆一型"], []], [[7000, 8000], [2300],
      [2600]])] := by decide +kernel

/-! ## 残局 929：调皮宝贝·火灯娃、调皮宝贝·水滴娃

自己场上有调皮宝贝·火灯娃（攻 1500）和调皮宝贝·水滴娃（攻 1000）：作为「调皮宝贝」连接怪兽的连接素材送去墓地的场合，给与对方 500 伤害、自己回复 1000，
那之后可以从手卡·卡组把 1 只别的「调皮宝贝」怪兽守备表示特殊召唤。卡组有调皮宝贝·岩石娃，额外卡组有调皮宝贝喔喔鸡（攻 2000，连接 2）和电影之骑士 盖亚剑士（攻 2600，连接 3，素材是 2 只以上的怪兽）。
对方场上有暗魔界的战士 暗黑之剑（攻 1800）。

先连接召唤调皮宝贝喔喔鸡，再用它和从卡组出来的调皮宝贝·岩石娃连接召唤电影之骑士 盖亚剑士：500 + 800。 -/

def puzzle929 (lp : Nat) : State :=
  State.setup
    { monsters := [prankKidsLampsies.toMonster, prankKidsDropsies.toMonster], deck := [prankKidsRocksies],
      extra := [prankKidsDodoDoodleDoo, gaiaSaberTheLightningShadow] }
    { lp, monsters := [darkBlade.toMonster] }

theorem puzzle929_line :
    (puzzle929 1300).isLethal [.extraSummon 0 [0, 1] false (.emz false), .trigger 0 none, .pass, .pass, .pass,
      .pass, .choose (some (.deck 0 true)), .extraSummon 0 [0, 1] false (.emz false), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle929_wins : (puzzle929 1300).Wins := by win_search

theorem puzzle929_lp1301 : ¬ (puzzle929 1301).Wins := by no_win_search

/-- 调皮宝贝·火灯娃、调皮宝贝·水滴娃：作为「调皮宝贝」连接怪兽的连接素材送去墓地的场合可以发动，火灯娃给与对方 500 伤害，水滴娃自己回复 1000，那之后可以从手卡·卡组把 1 只别的「调皮宝贝」怪兽守备表示特殊召唤，
也可以不特殊召唤；同名怪兽、别的怪兽都不行，攻击表示不行。两只可以组成一个连锁，各特殊召唤 1 只。别的连接怪兽的素材不行 -/
theorem puzzle929_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let l := Action.extraSummon 0 [0, 1] false (.emz false);
    let t := fun (i : Nat) => [Action.trigger i none, .pass, .pass] ++ p;
    let c := fun (i : Nat) => [Action.choose (some (.deck i true))];
    let h := fun (i : Nat) => [Action.choose (some (.hand i true))];
    let a := prankKidsLampsies; let b := prankKidsDropsies; let x := prankKidsRocksies;
    let s := fun (o h d : List Card) => State.setup
      { hand := h, monsters := [a.toMonster, b.toMonster], deck := d, extra := o }
        { monsters := [y], spellTraps := [v] }; let o := [prankKidsDodoDoodleDoo, lANphorhynchus];
    let d := [x, a, hyo]; let q := [Action.choose none];
    [see (s o [] d) ([l] ++ t 0 ++ c 0), see (s o [] d) ([l] ++ t 0 ++ c 1), see (s o [] d) ([l] ++ t 0 ++ c 2),
      see (s o [x] d) ([l] ++ t 0 ++ h 0), see (s o [] d) ([l] ++ t 0 ++ q), see (s o [] d) ([l] ++ t 1 ++ c 1),
      see (s o [] d) ([l, .trigger 0 none, .trigger 0 none, .pass] ++ p ++ c 1 ++ c 0),
      see (s o [] d) ([l] ++ t 0 ++ [.choose (some (.deck 0 false))]),
      see (s o [] d) [.extraSummon 1 [0, 1] false (.emz false), .trigger 0 none]] =
    [some ([["调皮宝贝喔喔鸡", "调皮宝贝·岩石娃"], ["巨斧袭击者"], [], [], ["调皮宝贝·火灯娃", "调皮宝贝·水滴娃"], [], ["调皮宝贝·火灯娃", "冰"], []],
      [[8000, 7500], [2000, 1500], [1700], [1, 0]]), none, none, some ([["调皮宝贝喔喔鸡", "调皮宝贝·岩石娃"], ["巨斧袭击者"], [],
      [], ["调皮宝贝·火灯娃", "调皮宝贝·水滴娃"], [], ["调皮宝贝·岩石娃", "调皮宝贝·火灯娃", "冰"], []], [[8000, 7500], [2000, 1500], [1700],
      [1, 0]]), some ([["调皮宝贝喔喔鸡"], ["巨斧袭击者"], [], [], ["调皮宝贝·火灯娃", "调皮宝贝·水滴娃"], [], ["调皮宝贝·岩石娃", "调皮宝贝·火灯娃",
      "冰"], []], [[8000, 7500], [2000], [1700], [1]]), some ([["调皮宝贝喔喔鸡", "调皮宝贝·火灯娃"], ["巨斧袭击者"], [], [],
      ["调皮宝贝·火灯娃", "调皮宝贝·水滴娃"], [], ["调皮宝贝·岩石娃", "冰"], []], [[9000, 8000], [2000, 1500], [1700], [1, 0]]),
      some ([["调皮宝贝喔喔鸡", "调皮宝贝·火灯娃", "调皮宝贝·岩石娃"], ["巨斧袭击者"], [], [], ["调皮宝贝·火灯娃", "调皮宝贝·水滴娃"], [], ["冰"], []],
      [[9000, 7500], [2000, 1500, 1500], [1700], [1, 0, 0]]), none, none] := by decide +kernel

/-- 调皮宝贝·脉冲娃、调皮宝贝·岩石娃：同样的场合，脉冲娃从卡组把 1 张别的「调皮宝贝」卡送去墓地（别的卡不行），岩石娃把自己 1 张手卡除外，抽 1 张，那之后可以从手卡·卡组把 1 只别的「调皮宝贝」怪兽守备表示特殊召唤，
刚抽到的也可以。没有手卡、卡组没有卡的话，岩石娃不能发动 -/
theorem puzzle929_pulse_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let l := Action.extraSummon 0 [0, 1] false (.emz false);
    let t := fun (i : Nat) => [Action.trigger i none, .pass, .pass] ++ p;
    let c := fun (i : Nat) => [Action.choose (some (.deck i true))];
    let h := fun (i : Nat) => [Action.choose (some (.hand i true))];
    let a := prankKidsFansies; let b := prankKidsRocksies; let x := prankKidsLampsies;
    let s := fun (h d : List Card) => State.setup
      { hand := h, monsters := [a.toMonster, b.toMonster], deck := d, extra := [prankKidsDodoDoodleDoo] }
        { monsters := [y], spellTraps := [v] };
    let d := [x, prankKidsDropsies, hyo]; let g := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let w := fun (i : Nat) => [Action.choose (some (.discard [i]))]; let q := [Action.choose none];
    [see (s [] d) ([l] ++ t 0 ++ g 0 ++ c 0), see (s [] d) ([l] ++ t 0 ++ g 2), see (s [] d) ([l] ++ t 0 ++ g 1 ++ q),
      see (s [hyo, y.toCard] d) ([l] ++ t 1 ++ w 0 ++ c 0), see (s [y.toCard] d) ([l] ++ t 1 ++ w 0 ++ h 0),
      see (s [y.toCard] d) ([l] ++ t 1 ++ w 0 ++ q),
      see (s [] d) [l, .trigger 1 none], see (s [y.toCard] []) [l, .trigger 1 none]] =
    [some ([["调皮宝贝喔喔鸡", "调皮宝贝·水滴娃"], ["巨斧袭击者"], [], [], ["调皮宝贝·脉冲娃", "调皮宝贝·岩石娃", "调皮宝贝·火灯娃"], [], ["冰"], [], [],
      []], [[8000, 8000], [2000, 1000], [1700], [1, 0]]), none, some ([["调皮宝贝喔喔鸡"], ["巨斧袭击者"], [], [],
      ["调皮宝贝·脉冲娃", "调皮宝贝·岩石娃", "调皮宝贝·水滴娃"], [], ["调皮宝贝·火灯娃", "冰"], [], [], []], [[8000, 8000], [2000], [1700],
      [1]]), some ([["调皮宝贝喔喔鸡", "调皮宝贝·水滴娃"], ["巨斧袭击者"], ["巨斧袭击者", "调皮宝贝·火灯娃"], [], ["调皮宝贝·脉冲娃", "调皮宝贝·岩石娃"], [],
      ["冰"], [], ["冰"], []], [[8000, 8000], [2000, 1000], [1700], [1, 0]]), some ([["调皮宝贝喔喔鸡", "调皮宝贝·火灯娃"],
      ["巨斧袭击者"], [], [], ["调皮宝贝·脉冲娃", "调皮宝贝·岩石娃"], [], ["调皮宝贝·水滴娃", "冰"], [], ["巨斧袭击者"], []], [[8000, 8000],
      [2000, 1500], [1700], [1, 0]]), some ([["调皮宝贝喔喔鸡"], ["巨斧袭击者"], ["调皮宝贝·火灯娃"], [], ["调皮宝贝·脉冲娃", "调皮宝贝·岩石娃"],
      [], ["调皮宝贝·水滴娃", "冰"], [], ["巨斧袭击者"], []], [[8000, 8000], [2000], [1700], [1]]), none, none] := by decide +kernel

/-! ## 残局 930：海皇的狙击兵、海皇子 尼普深渊王

自己手卡有海皇的狙击兵（攻 1400；为水属性怪兽的效果发动而送去墓地的场合，把对方场上 1 张盖放的卡破坏，给与对方战斗伤害时，从卡组把 1 只别的 4 星以下的「海皇」海龙族怪兽特殊召唤）和海皇子 尼普深渊王（攻 800；
为水属性怪兽的效果发动而送去墓地的场合，把自己墓地 1 只别的「海皇」怪兽特殊召唤），场上有深渊士兵（攻 1800；1 回合 1 次，丢弃 1 只水属性怪兽，场上 1 张卡回到手卡），卡组有海皇的龙骑队
（攻 1800）和海皇的长枪兵（攻 1400）。对方场上有哥布林突击部队（攻 2300），盖放着神圣防护罩 -反射镜力-。

深渊士兵让自己回到手卡，再召唤一次就又能发动。先丢弃海皇的狙击兵，把神圣防护罩 -反射镜力- 破坏；再丢弃海皇子 尼普深渊王，让哥布林突击部队回到手卡，海皇的狙击兵从墓地回来，攻击以后从卡组叫来海皇的龙骑队：
1800 + 1400 + 1800。 -/

def puzzle930 (lp : Nat) : State :=
  State.setup
    { hand := [atlanteanMarksman, neptabyssTheAtlanteanPrince], monsters := [abyssSoldier.toMonster],
      deck := [atlanteanDragoons, atlanteanPikeman] }
    { lp, monsters := [goblinAttackForce.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle930_line :
    (puzzle930 5000).isLethal [.ignite 0 [0] (some (.monster .mine 0)), .pass, .pass,
      .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass, .summon 1 [], .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle930_wins : (puzzle930 5000).Wins := by win_search

theorem puzzle930_lp5001 : ¬ (puzzle930 5001).Wins := by no_win_search

/-- 海皇的龙骑队：为了水属性怪兽的效果发动，从手卡丢弃、从场上解放而送去墓地的场合一定要发动，从卡组把 1 只别的海龙族怪兽加入手卡；同名怪兽不行，怪兽不是水属性不行。表侧表示的时候，自己的 3 星以下的海龙族怪兽可以直接攻击；
它自己（4 星）、别的种族的怪兽不行，它是里侧表示不行 -/
theorem puzzle930_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i);
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p; let b := [Action.toBattle] ++ p;
    let k := atlanteanDragoons; let r := k.toMonster; let w := abyssSoldier.toMonster;
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [atlanteanPikeman, k, hyo] } { monsters := [y], spellTraps := [v] };
    let i := fun (a c : Nat) (q : Option Target) => [Action.ignite a [c] q] ++ p;
    let f := fun (i : Nat) => [Action.attack i none, .pass, .pass, .pass, .pass];
    [see (s [k] [w]) (i 0 0 (m 0) ++ t 0 ++ c 0), see (s [k] [w]) (i 0 0 (m 0) ++ t 0 ++ c 1),
      see (s [k] [w]) (i 0 0 (m 0) ++ [.pass]),
      see (s [] [r, cannonSoldier.toMonster]) (i 1 0 none ++ [.trigger 0 none]),
      see (s [] [r, catapultTurtle.toMonster]) (i 1 0 none ++ t 0 ++ c 0),
      see (s [] [r, atlanteanPikeman.toMonster]) (b ++ f 1), see (s [] [r, atlanteanPikeman.toMonster]) (b ++ f 0),
      see (s [] [r, hyo.toMonster]) (b ++ f 1),
      see (s [] [k.toMonster .faceDown, atlanteanPikeman.toMonster]) (b ++ f 1)] =
    [some ([["深渊士兵"], [], ["海皇的长枪兵"], ["巨斧袭击者"], ["海皇的龙骑队"], [], ["海皇的龙骑队", "冰"], []], [[8000, 8000], [1800],
      []]), none, none, none, some ([["弹射龟"], ["巨斧袭击者"], ["海皇的长枪兵"], [], ["海皇的龙骑队"], [], ["海皇的龙骑队", "冰"], []],
      [[8000, 7100], [1000], [1700]]), some ([["海皇的龙骑队", "海皇的长枪兵"], ["巨斧袭击者"], [], [], [], [], ["海皇的长枪兵",
      "海皇的龙骑队", "冰"], []], [[8000, 6600], [1800, 1400], [1700]]), none, none, none] := by decide +kernel

/-- 海皇的狙击兵：为了水属性怪兽的效果发动而送去墓地的场合，把对方场上 1 张盖放的卡破坏，里侧表示的怪兽也可以；表侧表示的卡不行。给与对方战斗伤害的时候，可以从卡组把 1 只别的 4 星以下的「海皇」海龙族怪兽特殊召唤；
同名怪兽、别的怪兽都不行 -/
theorem puzzle930_marksman_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i);
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))]; let b := [Action.toBattle] ++ p;
    let k := atlanteanMarksman; let r := k.toMonster; let w := abyssSoldier.toMonster;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [atlanteanPikeman, k, atlanteanDragoons, hyo] }
        { monsters := o, spellTraps := [v, recycle.toFaceUp] };
    let t := fun (i : Nat) => [Action.trigger 0 (some (.spellTrap .opp i))];
    let i := [Action.ignite 0 [0] (m 0)] ++ p;
    let f := [Action.attack 0 none, .pass, .pass, .pass, .pass, .trigger 0 none] ++ p;
    [see (s [k] [w] [y]) (i ++ t 0 ++ p), see (s [k] [w] [y]) (i ++ t 1),
      see (s [k] [w] [y, hyo.toMonster .faceDown]) (i ++ [.trigger 0 (m 0)] ++ p), see (s [] [r] []) (b ++ f ++ c 0),
      see (s [] [r] []) (b ++ f ++ c 2), see (s [] [r] []) (b ++ f ++ c 1), see (s [] [r] []) (b ++ f ++ c 3)] =
    [some ([["深渊士兵"], [], [], ["再生"], [], ["巨斧袭击者"], ["海皇的狙击兵"], ["强制脱出装置"], ["海皇的长枪兵", "海皇的狙击兵", "海皇的龙骑队",
      "冰"], []], [[8000, 8000], [1800], []]), none, some ([["深渊士兵"], [], [], ["强制脱出装置", "再生"], [], ["巨斧袭击者"],
      ["海皇的狙击兵"], ["冰"], ["海皇的长枪兵", "海皇的狙击兵", "海皇的龙骑队", "冰"], []], [[8000, 8000], [1800], []]),
      some ([["海皇的狙击兵", "海皇的长枪兵"], [], [], ["强制脱出装置", "再生"], [], [], [], [], ["海皇的狙击兵", "海皇的龙骑队", "冰"], []],
      [[8000, 6600], [1400, 1400], []]), some ([["海皇的狙击兵", "海皇的龙骑队"], [], [], ["强制脱出装置", "再生"], [], [], [], [],
      ["海皇的长枪兵", "海皇的狙击兵", "冰"], []], [[8000, 6600], [1400, 1800], []]), none, none] := by decide +kernel

/-- 海皇子 尼普深渊王：把卡组 1 只别的「海皇」怪兽送去墓地，从卡组把 1 张别的「海皇」卡加入手卡，1 回合 1 次；送去的是同名怪兽、别的怪兽都不行。送去的海皇的龙骑队因为这只水属性怪兽的效果的代价也会诱发。
这张卡自己为了水属性怪兽的效果发动而送去墓地的场合，自己墓地 1 只别的「海皇」怪兽特殊召唤；别的怪兽、同名怪兽都不行，没有可以选的怪兽的话什么都不发生 -/
theorem puzzle930_neptabyss_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i);
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let k := neptabyssTheAtlanteanPrince; let w := abyssSoldier.toMonster;
    let g := fun (i : Nat) => [Action.trigger 0 (some (.grave .mine i))];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, grave := g, deck := [atlanteanDragoons, atlanteanPikeman, k, hyo] }
        { monsters := [y], spellTraps := [v] };
    let i := fun (a : Nat) => [Action.ignite 0 [a] none] ++ p; let q := [k.toMonster];
    let d := [Action.ignite 0 [0] (m 0)] ++ p;
    [see (s [] [] q) (i 7 ++ c 0), see (s [] [] q) (i 3 ++ c 0 ++ t 0 ++ c 0), see (s [] [] q) [.ignite 0 [11] none],
      see (s [] [] q) [.ignite 0 [15] none], see (s [] [] q) (i 7 ++ c 0 ++ [.ignite 0 [3] none]),
      see (s [k] [atlanteanPikeman, hyo] [w]) (d ++ g 0 ++ p),
      see (s [k] [atlanteanPikeman, hyo] [w]) (d ++ g 1), see (s [k] [atlanteanPikeman, hyo] [w]) (d ++ g 2),
      see (s [k] [hyo] [w]) (d ++ [.pass])] =
    [some ([["海皇子 尼普深渊王"], ["巨斧袭击者"], ["海皇的龙骑队"], [], ["海皇的长枪兵"], [], ["海皇子 尼普深渊王", "冰"], []], [[8000, 8000],
      [800], [1700]]), some ([["海皇子 尼普深渊王"], ["巨斧袭击者"], ["海皇的长枪兵", "海皇子 尼普深渊王"], [], ["海皇的龙骑队"], [], ["冰"], []],
      [[8000, 8000], [800], [1700]]), none, none, none, some ([["深渊士兵", "海皇的长枪兵"], [], [], ["巨斧袭击者"], ["冰",
      "海皇子 尼普深渊王"], [], ["海皇的龙骑队", "海皇的长枪兵", "海皇子 尼普深渊王", "冰"], []], [[8000, 8000], [1800, 1400], []]), none,
      none, some ([["深渊士兵"], [], [], ["巨斧袭击者"], ["冰", "海皇子 尼普深渊王"], [], ["海皇的龙骑队", "海皇的长枪兵", "海皇子 尼普深渊王", "冰"],
      []], [[8000, 8000], [1800], []])] := by decide +kernel

/-! ## 残局 931：师徒的牵绊

自己手卡有师徒的牵绊（自己场上有黑魔术师的话，从手卡·卡组·墓地把 1 只黑魔术少女特殊召唤，那之后可以从卡组把「黑·魔·导」「黑·魔·导·爆·裂·破」「黑·爆·裂·破·魔·导」的其中 1 张盖放），场上有黑魔术师（攻 2500），
卡组有黑魔术少女（攻 2000，每有 1 只黑魔术师在墓地就上升 300）和那 3 张魔法卡。对方场上有真红眼黑龙（攻 2400），盖放着炸裂装甲。

盖放黑·魔·导·爆·裂·破（把对方场上的表侧表示怪兽全部破坏），2 只都直接攻击；炸裂装甲破坏 1 只，破坏黑魔术师的话黑魔术少女的攻击力是 2300。盖放黑·魔·导（把对方场上的魔法·陷阱卡全部破坏）的话只有 100 + 2000。
黑·爆·裂·破·魔·导把对方场上的卡全部破坏，但是它是速攻魔法卡，盖放的回合不能发动。 -/

def puzzle931 (lp : Nat) : State :=
  State.setup
    { hand := [bondBetweenTeacherAndStudent], monsters := [darkMagician.toMonster],
      deck := [darkMagicianGirl, darkMagicAttack, darkBurningAttack, darkBurningMagic] }
    { lp, monsters := [redEyesBlackDragon.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle931_line :
    (puzzle931 2300).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .choose (some (.deck 1 false)), .activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle931_wins : (puzzle931 2300).Wins := by win_search

theorem puzzle931_lp2301 : ¬ (puzzle931 2301).Wins := by no_win_search

/-- 师徒的牵绊：自己场上有黑魔术师的话，从手卡·卡组·墓地把 1 只黑魔术少女特殊召唤，那之后可以从卡组把 1 张写着的魔法卡盖放（强欲之壶不行），也可以不盖放。黑·魔·导、黑·魔·导·爆·裂·破是通常魔法卡，
盖放的回合就能发动；黑·爆·裂·破·魔·导是速攻魔法卡，盖放的回合不能发动。没有黑魔术少女、没有黑魔术师不能发动，1 回合只能发动 1 张 -/
theorem puzzle931_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))]; let n := [Action.choose none];
    let a := fun (i : Nat) => [Action.activateSet i none] ++ p; let r := [Action.activate 0 none] ++ p;
    let k := bondBetweenTeacherAndStudent; let g := darkMagicianGirl;
    let d := [g, darkMagicAttack, darkBurningAttack, darkBurningMagic, potOfGreed];
    let s := fun (h dk gy : List Card) => State.setup
      { hand := h, monsters := [darkMagician.toMonster], deck := dk, grave := gy }
        { monsters := [axeRaider.toMonster], spellTraps := [umi.toFaceUp] };
    [see (s [k] d []) (r ++ c 0 ++ c 0 ++ a 0), see (s [k] d []) (r ++ c 0 ++ c 1 ++ a 0),
      see (s [k] d []) (r ++ c 0 ++ c 2), see (s [k] d []) (r ++ c 0 ++ c 2 ++ a 0),
      see (s [k] d []) (r ++ c 0 ++ c 3), see (s [k] d []) (r ++ c 0 ++ n),
      see (s [k] [darkMagicAttack] [g]) (r ++ [.choose (some (.gy 0 false))] ++ c 0),
      see (s [k, g] [darkMagicAttack] []) (r ++ [.choose (some (.hand 0 true))] ++ c 0),
      see (s [k] [darkMagicAttack] []) [.activate 0 none], see (s [k, k] [g, g] []) (r ++ c 0),
      see (s [k, k] [g, g] []) (r ++ c 0 ++ [.activate 0 none]),
      see (State.setup { hand := [k], deck := d } {}) [.activate 0 none]] =
    [some ([["黑魔术师", "黑魔术少女"], ["巨斧袭击者"], [], [], ["师徒的牵绊", "黑·魔·导"], ["海"], [], [], ["黑·魔·导·爆·裂·破",
      "黑·爆·裂·破·魔·导", "强欲之壶"], []], [[8000, 8000], [2500, 2000], [1700], []]), some ([["黑魔术师", "黑魔术少女"], [], [],
      [], ["师徒的牵绊", "黑·魔·导·爆·裂·破"], ["巨斧袭击者"], [], ["海"], ["黑·魔·导", "黑·爆·裂·破·魔·导", "强欲之壶"], []], [[8000, 8000],
      [2500, 2000], [], []]), some ([["黑魔术师", "黑魔术少女"], ["巨斧袭击者"], [], [], ["师徒的牵绊"], [], ["黑·爆·裂·破·魔·导"],
      ["海"], ["黑·魔·导", "黑·魔·导·爆·裂·破", "强欲之壶"], []], [[8000, 8000], [2500, 2000], [1700], [1]]), none, none,
      some ([["黑魔术师", "黑魔术少女"], ["巨斧袭击者"], [], [], ["师徒的牵绊"], [], [], ["海"], ["黑·魔·导", "黑·魔·导·爆·裂·破",
      "黑·爆·裂·破·魔·导", "强欲之壶"], []], [[8000, 8000], [2500, 2000], [1700], []]), some ([["黑魔术师", "黑魔术少女"],
      ["巨斧袭击者"], [], [], ["师徒的牵绊"], [], ["黑·魔·导"], ["海"], [], []], [[8000, 8000], [2500, 2000], [1700], [0]]),
      some ([["黑魔术师", "黑魔术少女"], ["巨斧袭击者"], [], [], ["师徒的牵绊"], [], ["黑·魔·导"], ["海"], [], []], [[8000, 8000],
      [2500, 2000], [1700], [0]]), none, some ([["黑魔术师", "黑魔术少女"], ["巨斧袭击者"], ["师徒的牵绊"], [], ["师徒的牵绊"], [], [],
      ["海"], ["黑魔术少女"], []], [[8000, 8000], [2500, 2000], [1700], []]), none, none] := by decide +kernel

/-! ## 残局 932：原石龙 变种绿柱石龙

自己手卡有原石龙 变种绿柱石龙（攻 1600；召唤成功的场合，从卡组把 1 张「原石」魔法·陷阱卡盖放，把这张卡解放可以从卡组把 1 只通常怪兽送去墓地），场上有恶魔召唤（攻 2500），墓地有真红眼黑龙，卡组有原石融合
（把自己场上·墓地·除外的怪兽放回卡组，融合召唤 1 只龙族怪兽，素材里要有通常怪兽）和流星之龙，额外卡组有暗黑魔龙（攻 3200，素材是恶魔召唤和真红眼黑龙）和流星黑龙（攻 3500，素材是真红眼黑龙和流星之龙）。
对方场上有蓝宝石龙（攻 1900）。

召唤，盖放原石融合，再把原石龙 变种绿柱石龙解放，流星之龙送去墓地，用墓地的 2 只融合召唤流星黑龙：恶魔召唤还在场上，600 + 3500。融合召唤暗黑魔龙的话要用掉恶魔召唤，只有 3200 + 1600 − 1900。 -/

def puzzle932 (lp : Nat) : State :=
  State.setup
    { hand := [primiteDragonEtherBeryl], monsters := [summonedSkull.toMonster], deck := [primiteFusion, meteorDragon],
      grave := [redEyesBlackDragon], extra := [blackSkullDragon, meteorBlackDragon] }
    { lp, monsters := [lusterDragon.toMonster] }

theorem puzzle932_line :
    (puzzle932 4100).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .ignite 1 [1] none, .pass, .pass, .choose (some (.deck 0 false)), .activateSet 0 none, .pass, .pass,
      .choose (some (.fusion 1 [] [] false .main [1, 13])), .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle932_wins : (puzzle932 4100).Wins := by win_search

theorem puzzle932_lp4101 : ¬ (puzzle932 4101).Wins := by no_win_search

/-- 原石龙 变种绿柱石龙：召唤成功的场合，从卡组把 1 张「原石」魔法·陷阱卡盖放（别的卡不行，卡组里没有的话不能发动），特殊召唤不行；盖放的原石融合马上能发动。把这张卡解放，从卡组把 1 只通常怪兽送去墓地，
卡组里没有通常怪兽不能发动，同名卡 1 回合 1 次 -/
theorem puzzle932_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let a := fun (i : Nat) => [Action.activateSet i none] ++ p;
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let k := primiteDragonEtherBeryl; let q := meteorDragon; let d := [primiteFusion, q, axeRaider, hyo];
    let s := fun (h dk g : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := dk, grave := g, extra := [meteorBlackDragon] }
        { monsters := [axeRaider.toMonster] };
    let u := [Action.summon 0 []]; let i := fun (j : Nat) => [Action.ignite j [j] none] ++ p;
    let f := [Action.choose (some (.fusion 0 [] [] false .main [1, 7]))];
    [see (s [k] d [] []) (u ++ t 0 ++ c 0), see (s [k] d [] []) (u ++ t 0 ++ c 1),
      see (s [k] [q] [] []) (u ++ [.trigger 0 none]),
      see (s [k] d [redEyesBlackDragon, q] []) (u ++ t 0 ++ c 0 ++ a 0 ++ f),
      see (s [] d [] [k.toMonster]) (i 0 ++ c 1), see (s [] [k, primiteFusion] [] [k.toMonster]) [.ignite 0 [0] none],
      see (s [] d [] [k.toMonster, k.toMonster]) (i 0 ++ c 1 ++ [.ignite 0 [0] none]),
      see (s [monsterReborn] d [k] []) ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none])] =
    [some ([["原石龙 变种绿柱石龙"], ["巨斧袭击者"], [], [], [], [], ["原石融合"], [], ["流星之龙", "巨斧袭击者", "冰"], []], [[8000, 8000],
      [1600], [1700], [0]]), none, none, some ([["原石龙 变种绿柱石龙", "流星黑龙"], ["巨斧袭击者"], [], [], ["原石融合"], [], [], [],
      ["流星之龙", "巨斧袭击者", "冰", "流星之龙", "真红眼黑龙"], []], [[8000, 8000], [1600, 3500], [1700], []]), some ([[],
      ["巨斧袭击者"], [], [], ["原石龙 变种绿柱石龙", "流星之龙"], [], [], [], ["原石融合", "巨斧袭击者", "冰"], []], [[8000, 8000], [],
      [1700], []]), none, none, none] := by decide +kernel

/-! ## 残局 933：伤炎星-狼武松

自己场上里侧守备表示的伤炎星-狼武松（攻 0；反转的场合，从卡组把 1 张「炎舞」陷阱卡盖放，用反转召唤反转的话再把 1 张「炎舞」魔法卡盖放），还有牛头人（攻 1700）和杀炎星-牛逵（攻 1700），
卡组有极炎舞-「辰斗」和炎舞-「玉衡」（发动时选对方场上 1 张盖放的魔法·陷阱卡，那张卡不能发动；自己场上的兽战士族怪兽攻击力上升 100）。对方场上盖放着神圣防护罩 -反射镜力- 和炸裂装甲。

反转召唤，盖放的炎舞-「玉衡」是永续魔法卡，马上能发动，不让神圣防护罩 -反射镜力- 发动；炸裂装甲破坏 1 只攻击的怪兽：100 + 1800。 -/

def puzzle933 (lp : Nat) : State :=
  State.setup
    { monsters := [brotherhoodOfTheFireFistWolf.toMonster .faceDown, battleOx.toMonster,
        brotherhoodOfTheFireFistBuffalo.toMonster],
      deck := [ultimateFireFormationSinto, fireFormationGyokkou] }
    { lp, spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }

theorem puzzle933_line :
    (puzzle933 1900).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .choose (some (.deck 0 false)), .activateSet 1 (some (.cards [⟨.opp, false, 0⟩])), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle933_wins : (puzzle933 1900).Wins := by win_search

theorem puzzle933_lp1901 : ¬ (puzzle933 1901).Wins := by no_win_search

/-- 伤炎星-狼武松：反转的场合从卡组把 1 张「炎舞」陷阱卡盖放（魔法卡不行），用反转召唤反转的话，再把 1 张「炎舞」魔法卡盖放（可以不盖放，别的魔法卡不行）；用太阳之书变成表侧表示的话没有后半句。
盖放的炎舞-「玉衡」这个回合就能发动，极炎舞-「辰斗」不能。卡组里没有「炎舞」陷阱卡不能发动 -/
theorem puzzle933_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))]; let n := [Action.choose none];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p; let v := compulsoryEvacuationDevice.toSet;
    let k := brotherhoodOfTheFireFistWolf; let d := [ultimateFireFormationSinto, fireFormationGyokkou, umi];
    let s := fun (h dk : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := dk } { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let w := [k.toMonster .faceDown]; let u := [Action.changePosition 0];
    let y := [Action.activateSet 1 (some (.cards [⟨.opp, false, 0⟩]))] ++ p;
    [see (s [] d w) (u ++ t 0 ++ c 0 ++ c 0), see (s [] d w) (u ++ t 0 ++ c 0 ++ n), see (s [] d w) (u ++ t 0 ++ c 1),
      see (s [] d w) (u ++ t 0 ++ c 0 ++ c 1), see (s [] d w) (u ++ t 0 ++ c 0 ++ c 0 ++ y),
      see (s [] d w) (u ++ t 0 ++ c 0 ++ c 0 ++ [.activateSet 0 none]),
      see (s [] [ultimateFireFormationSinto, umi] w) (u ++ t 0 ++ c 0),
      see (s [] [fireFormationGyokkou] w) (u ++ [.trigger 0 none]),
      see (s [bookOfTaiyou] d w) ([.activate 0 (some (.monster .mine 0))] ++ p ++ t 0 ++ c 0),
      see (s [bookOfTaiyou] d w) ([.activate 0 (some (.monster .mine 0))] ++ p ++ t 0 ++ c 0 ++ c 0)] =
    [some ([["伤炎星-狼武松"], ["巨斧袭击者"], [], [], ["极炎舞-「辰斗」", "炎舞-「玉衡」"], ["强制脱出装置"], ["海"], []], [[8000, 8000], [0],
      [1700], [1, 0]]), some ([["伤炎星-狼武松"], ["巨斧袭击者"], [], [], ["极炎舞-「辰斗」"], ["强制脱出装置"], ["炎舞-「玉衡」", "海"], []],
      [[8000, 8000], [0], [1700], [1]]), none, none, some ([["伤炎星-狼武松"], ["巨斧袭击者"], [], [], ["极炎舞-「辰斗」",
      "炎舞-「玉衡」"], ["强制脱出装置"], ["海"], []], [[8000, 8000], [100], [1700], [1, 0]]), none, some ([["伤炎星-狼武松"],
      ["巨斧袭击者"], [], [], ["极炎舞-「辰斗」"], ["强制脱出装置"], ["海"], []], [[8000, 8000], [0], [1700], [1]]), none,
      some ([["伤炎星-狼武松"], ["巨斧袭击者"], [], [], ["极炎舞-「辰斗」"], ["强制脱出装置"], ["炎舞-「玉衡」", "海"], []], [[8000, 8000],
      [0], [1700], [1]]), none] := by decide +kernel

/-- 炎星侯-马信（密码 74168099）的替身：把孤炎星-鲁猪深、猛炎星-鹿明作为同调素材的「炎星」同调怪兽。

导入不了（同调召唤成功时从卡组特殊召唤 1 只 3 星炎属性怪兽，之后不能特殊召唤 5 星以上的怪兽），这里只写卡名、数值
和同调素材。 -/
def brotherhoodOfTheFireFistHorsePrince : Card :=
  { name := "炎星侯-马信",
    kind := .monster
      { level := 6, atk := 2200, dfn := 2200, race := .beastWarrior, attr := .fire,
        extra := some (.synchro { attrs := [.fire] } {} true) },
    series := ["Fire Fist"] }

/-! ## 残局 934：速炎星-戴豹

自己手卡有速炎星-戴豹（攻 0；召唤·特殊召唤成功的回合，把自己场上 1 只「炎星」怪兽解放，从卡组把 1 张「炎舞」魔法·陷阱卡盖放），场上有杀炎星-牛逵（攻 1700）和巨斧袭击者（攻 1700），
卡组有极炎舞-「辰斗」和炎舞-「玉衡」（发动时选对方场上 1 张盖放的魔法·陷阱卡，那张卡不能发动；自己场上的兽战士族怪兽攻击力上升 100）。对方场上有精灵剑士（攻 1400），盖放着炸裂装甲。

召唤速炎星-戴豹，把它自己解放，盖放炎舞-「玉衡」并发动，炸裂装甲不能发动：400 + 1700。 -/

def puzzle934 (lp : Nat) : State :=
  State.setup
    { hand := [brotherhoodOfTheFireFistLeopard],
      monsters := [brotherhoodOfTheFireFistBuffalo.toMonster, axeRaider.toMonster],
      deck := [ultimateFireFormationSinto, fireFormationGyokkou] }
    { lp, monsters := [celticGuardian.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle934_line :
    (puzzle934 2100).isLethal [.summon 0 [], .pass, .pass, .ignite 2 [2] none, .pass, .pass,
      .choose (some (.deck 1 false)), .activateSet 0 (some (.cards [⟨.opp, false, 0⟩])), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle934_wins : (puzzle934 2100).Wins := by win_search

theorem puzzle934_lp2101 : ¬ (puzzle934 2101).Wins := by no_win_search

/-- 速炎星-戴豹：召唤·特殊召唤成功的回合，把自己场上 1 只「炎星」怪兽解放（它自己、里侧表示的都可以，巨斧袭击者不行），从卡组把 1 张「炎舞」魔法·陷阱卡盖放（别的卡不行）。这个回合没有召唤·特殊召唤过、
卡组里没有「炎舞」卡不能发动；同名卡 1 回合 1 次 -/
theorem puzzle934_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))]; let y := axeRaider.toMonster;
    let k := brotherhoodOfTheFireFistLeopard; let o := brotherhoodOfTheFireFistBuffalo;
    let d := [ultimateFireFormationSinto, fireFormationGyokkou, umi];
    let s := fun (h dk : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := dk } { monsters := [y] };
    let u := [Action.summon 0 []] ++ p; let i := fun (a b : Nat) => [Action.ignite a [b] none] ++ p;
    [see (s [k] d [y]) (u ++ i 1 1 ++ c 0), see (s [k] d [y]) (u ++ i 1 1 ++ c 1),
      see (s [k] d [y]) (u ++ i 1 1 ++ c 2), see (s [k] d [y]) (u ++ [.ignite 1 [0] none]),
      see (s [k] d [o.toMonster]) (u ++ i 1 0 ++ c 1), see (s [k] d [o.toMonster .faceDown]) (u ++ i 1 0 ++ c 1),
      see (s [] d [k.toMonster]) [.ignite 0 [0] none],
      see (s [k] [umi] [y]) (u ++ [.ignite 1 [1] none]), see (s [k] d [special k.toMonster]) (i 0 0),
      see (s [k] d [o.toMonster]) (u ++ i 1 0 ++ c 1 ++ [.ignite 0 [0] none])] =
    [some ([["巨斧袭击者"], ["巨斧袭击者"], [], [], ["速炎星-戴豹"], [], ["极炎舞-「辰斗」"], [], ["炎舞-「玉衡」", "海"], []], [[8000,
      8000], [1700], [1700], [1]]), some ([["巨斧袭击者"], ["巨斧袭击者"], [], [], ["速炎星-戴豹"], [], ["炎舞-「玉衡」"], [],
      ["极炎舞-「辰斗」", "海"], []], [[8000, 8000], [1700], [1700], [0]]), none, none, some ([["速炎星-戴豹"], ["巨斧袭击者"],
      [], [], ["杀炎星-牛逵"], [], ["炎舞-「玉衡」"], [], ["极炎舞-「辰斗」", "海"], []], [[8000, 8000], [0], [1700], [0]]),
      some ([["速炎星-戴豹"], ["巨斧袭击者"], [], [], ["杀炎星-牛逵"], [], ["炎舞-「玉衡」"], [], ["极炎舞-「辰斗」", "海"], []], [[8000,
      8000], [0], [1700], [0]]), none, none, none, none] := by decide +kernel

/-- 猛炎星-鹿明：作为「炎星」同调怪兽的同调素材送去墓地的场合，可以从卡组把 1 张「炎舞」魔法卡盖放（陷阱卡不行）；作为大地之骑士 盖亚骑士的同调素材不发动 -/
theorem puzzle934_caribou_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let e := Action.extraSummon 0 [0, 1] false .main; let y := axeRaider.toMonster;
    let k := brotherhoodOfTheFireFistCaribou; let d := [ultimateFireFormationSinto, fireFormationGyokkou, umi];
    let s := fun (m : List Monster) => State.setup
      { monsters := m, deck := d, extra := [brotherhoodOfTheFireFistHorsePrince, gaiaKnightTheForceOfEarth] }
        { monsters := [y] }; let m := [k.toMonster, magnaDrago.toMonster];
    [see (s m) ([e, .trigger 0 none] ++ p ++ c 1), see (s m) ([e, .trigger 0 none] ++ p ++ c 0),
      see (s m) ([e, .pass] ++ p), see (s m) [.extraSummon 1 [0, 1] false .main, .trigger 0 none]] =
    [some ([["炎星侯-马信"], ["巨斧袭击者"], [], [], ["猛炎星-鹿明", "炎龙"], [], ["炎舞-「玉衡」"], [], ["极炎舞-「辰斗」", "海"], []],
      [[8000, 8000], [2200], [1700], [0]]), none, some ([["炎星侯-马信"], ["巨斧袭击者"], [], [], ["猛炎星-鹿明", "炎龙"], [],
      [], [], ["极炎舞-「辰斗」", "炎舞-「玉衡」", "海"], []], [[8000, 8000], [2200], [1700], []]), none] := by decide +kernel

/-- 玩具罐（密码 70245411）的替身：毛绒动物·熊从卡组把它盖放。

导入不了（丢弃手卡抽 1 张、是「毛绒动物」怪兽的话从手卡特殊召唤怪兽），这里只写卡名和种类，写成总是不能发动
（`ifControl`：要 99 只怪兽）。 -/
def toyVendor : Card :=
  { name := "玩具罐", kind := .spell .continuous .nothing, ifControl := [{ count := 99 }] }

/-! ## 残局 935：星辰枪手 巨蟹魔

自己手卡有融合，场上有星辰枪手 巨蟹魔（攻 1800，地属性；作为融合素材送去墓地的场合，从卡组把 1 张「星辰」魔法·陷阱卡盖放）和元素英雄 电光侠（攻 1600），卡组有计都星辰
（把 1 只「星辰」怪兽加入手卡）和另一只星辰枪手 巨蟹魔，额外卡组有元素英雄 大地侠（攻 2200；融合召唤成功的场合，对方场上 1 只怪兽的攻击力变成一半，这张卡的攻击力上升那个数值）。对方场上有蓝宝石龙（攻 1900）。

融合召唤元素英雄 大地侠（攻 3150，蓝宝石龙变成 950），盖放的计都星辰是通常魔法卡，马上能发动，把另一只星辰枪手 巨蟹魔加入手卡，再通常召唤：2200 + 1800。 -/

def puzzle935 (lp : Nat) : State :=
  State.setup
    { hand := [polymerization], monsters := [dracotailLukias.toMonster, elementalHEROSparkman.toMonster],
      deck := [ketuDracotail, dracotailLukias], extra := [elementalHEROGaia] }
    { lp, monsters := [lusterDragon.toMonster] }

theorem puzzle935_line :
    (puzzle935 4000).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [0, 1] false .main)),
      .trigger 0 (some (.monster .opp 0)), .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .activateSet 0 none, .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [], .pass, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle935_wins : (puzzle935 4000).Wins := by win_search

theorem puzzle935_lp4001 : ¬ (puzzle935 4001).Wins := by no_win_search

/-- 星辰枪手 巨蟹魔：作为融合素材送去墓地的场合，从卡组把 1 张「星辰」魔法·陷阱卡盖放（怪兽不行，卡组里没有的话不能发动）；元素英雄 大地侠必发的效果先处理。盖放的计都星辰马上能发动，把另一只星辰枪手 巨蟹魔加入手卡 -/
theorem puzzle935_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let a := fun (i : Nat) => [Action.activateSet i none] ++ p;
    let u := fun (a b : List Nat) => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 a b false .main))];
    let k := dracotailLukias; let z := elementalHEROSparkman; let t := [Action.trigger 0 none] ++ p;
    let g := u [0] [0] ++ [.trigger 0 (some (.monster .opp 0))]; let d := [ketuDracotail, k, umi];
    let s := fun (h dk : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := dk, extra := [elementalHEROGaia] }
      { monsters := [axeRaider.toMonster] };
    [see (s [polymerization, z] d [k.toMonster]) (g ++ t ++ c 0),
      see (s [polymerization, z] d [k.toMonster]) (g ++ t ++ c 1),
      see (s [polymerization, z] [k, umi] [k.toMonster]) (g ++ t),
      see (s [polymerization, z] d [k.toMonster]) (g ++ t ++ c 0 ++ a 0 ++ c 0)] =
    [some ([["元素英雄 大地侠"], ["巨斧袭击者"], [], [], ["元素英雄 电光侠", "星辰枪手 巨蟹魔", "融合"], [], ["计都星辰"], [], ["星辰枪手 巨蟹魔",
      "海"], []], [[8000, 8000], [3050], [850], [0]]), none, none, some ([["元素英雄 大地侠"], ["巨斧袭击者"],
      ["星辰枪手 巨蟹魔"], [], ["元素英雄 电光侠", "星辰枪手 巨蟹魔", "融合", "计都星辰"], [], [], [], ["海"], []], [[8000, 8000], [3050],
      [850], []])] := by decide +kernel

/-- 毛绒动物·熊：把手卡的这张卡送去墓地，从卡组把玩具罐盖放（别的卡不行，卡组里没有的话不能发动）；把场上的这张卡解放，自己墓地 1 张融合加入手卡（海不行）。2 个效果 1 回合只能用其中 1 个，1 次 -/
theorem puzzle935_bear_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := fluffalBear; let q := polymerization; let d := [toyVendor, umi];
    let s := fun (h dk g : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := dk, grave := g } { monsters := [axeRaider.toMonster] };
    let a := [Action.activate 0 none] ++ p; let i := [Action.ignite 0 [0] (some (.grave .mine 0))] ++ p;
    [see (s [k] d [] []) (a ++ c 0), see (s [k] d [] []) (a ++ c 1), see (s [k] [umi] [] []) [.activate 0 none],
      see (s [] d [q, umi] [k.toMonster]) i,
      see (s [] d [q, umi] [k.toMonster]) [.ignite 0 [0] (some (.grave .mine 1))],
      see (s [k] d [q] [k.toMonster]) (a ++ c 0 ++ [.ignite 0 [0] (some (.grave .mine 0))]),
      see (s [k] d [q] [k.toMonster]) (i ++ [.activate 0 none]),
      see (s [k, k] d [] []) (a ++ c 0 ++ [.activate 0 none])] =
    [some ([[], ["巨斧袭击者"], [], [], ["毛绒动物·熊"], [], ["玩具罐"], [], ["海"], []], [[8000, 8000], [], [1700], [0]]),
      none, none, some ([[], ["巨斧袭击者"], ["融合"], [], ["海", "毛绒动物·熊"], [], [], [], ["玩具罐", "海"], []], [[8000,
      8000], [], [1700], []]), none, none, none, none] := by decide +kernel

/-- 转生炎兽 堇色奇美拉（密码 37261776）的替身：炽焰融合用「转生炎兽」怪兽和连接怪兽融合召唤它。

导入不了（融合召唤成功时按素材的攻击力上升、和这张卡战斗的怪兽……），这里只写卡名、数值和融合素材。 -/
def salamangreatVioletChimera : Card :=
  { name := "转生炎兽 堇色奇美拉",
    kind := .monster
      { level := 8, atk := 2800, dfn := 2000, race := .cyberse, attr := .fire,
        extra := some (.fusion [{ series := some "Salamangreat" }, { how := some .link }]) },
    series := ["Salamangreat"] }

/-- 忍法 变化之术（密码 70861343）的替身：隐密忍法帖从卡组把它盖放。

导入不了（把 1 只「忍者」怪兽解放，从手卡·卡组把怪兽特殊召唤，还要和这张卡连在一起），这里只写卡名和种类，写成总是
不能发动（`ifControl`：要 99 只怪兽）。 -/
def ninjitsuArtOfTransformation : Card :=
  { name := "忍法 变化之术", kind := .trap .continuous .free .nothing, series := ["Ninjitsu Art"],
    ifControl := [{ count := 99 }] }

/-! ## 残局 936：转生炎兽 猎鹰

自己手卡有转生炎兽 羚羊（攻 1500；召唤·特殊召唤成功的场合，从卡组把 1 张别的「转生炎兽」卡送去墓地），场上有转生炎兽 捻角山羊（攻 300），卡组有转生炎兽 猎鹰（攻 1200；送去墓地的场合，
自己墓地 1 张「转生炎兽」魔法·陷阱卡盖放；在墓地的话，自己场上 1 只别的「转生炎兽」怪兽回到手卡，把这张卡特殊召唤；1 回合只能用其中 1 个），墓地有炽焰融合（用双方场上和手卡的怪兽融合召唤 1 只「转生炎兽」怪兽），
额外卡组有转生炎兽 堇色奇美拉（攻 2800，素材是「转生炎兽」怪兽和连接怪兽）。对方场上有流量幽灵（攻 1800，连接怪兽）。

转生炎兽 猎鹰送去墓地，把炽焰融合盖放，用转生炎兽 捻角山羊和对方的流量幽灵融合召唤：2800 + 1500。让转生炎兽 猎鹰自己特殊召唤的话，流量幽灵还在，一点伤害也没有。 -/

def puzzle936 (lp : Nat) : State :=
  State.setup
    { hand := [salamangreatGazelle], monsters := [salamangreatMarkhor.toMonster], deck := [salamangreatFalco],
      grave := [fusionOfFire], extra := [salamangreatVioletChimera] }
    { lp, monsters := [special trafficGhost.toMonster .extra] }

theorem puzzle936_line :
    (puzzle936 4300).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .trigger 0 (some (.graves [0] [])), .pass, .pass, .activateSet 0 none, .pass, .pass,
      .choose (some (.fusion 0 [] [0] false .main [0])), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle936_wins : (puzzle936 4300).Wins := by win_search

theorem puzzle936_lp4301 : ¬ (puzzle936 4301).Wins := by no_win_search

/-- 转生炎兽 猎鹰：送去墓地的场合，自己墓地 1 张「转生炎兽」魔法·陷阱卡盖放（海不行）；在墓地的话，自己场上 1 只表侧表示的别的「转生炎兽」怪兽回到手卡，把这张卡特殊召唤（别的怪兽、同名怪兽、里侧表示的怪兽都不行）。
2 个效果 1 回合只能用其中 1 个，1 次 -/
theorem puzzle936_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let n := fun (i : Nat) => some (Target.monster .mine i);
    let k := salamangreatFalco; let o := salamangreatMarkhor.toMonster; let q := fusionOfFire;
    let s := fun (g : List Card) (m : List Monster) => State.setup
      { hand := [offeringsToTheDoomed], monsters := m, grave := g, deck := [umi] }
        { monsters := [axeRaider.toMonster] };
    let w := [Action.activate 0 (n 0)] ++ p; let t := fun (i : Nat) => [Action.trigger 0 (some (.graves [i] []))];
    let r := fun (i j : Nat) => [Action.rise true i (n j) []]; let g := [q, umi];
    [see (s g [k.toMonster]) (w ++ t 0 ++ p), see (s g [k.toMonster]) (w ++ t 1),
      see (s [umi] [k.toMonster]) (w ++ t 0), see (s [k] [o]) (r 0 0 ++ p), see (s [k] [axeRaider.toMonster]) (r 0 0),
      see (s [k] [k.toMonster]) (r 0 0), see (s [k] [salamangreatMarkhor.toMonster .faceDown]) (r 0 0),
      see (s [k, q] [k.toMonster, o]) (w ++ t 1 ++ p ++ r 0 0), see (s [k, q] [o]) (r 0 0 ++ p ++ w ++ t 0)] =
    [some ([[], ["巨斧袭击者"], [], [], ["海", "转生炎兽 猎鹰", "给死者的供物"], [], ["炽焰融合"], []], [[8000, 8000], [], [1700],
      [0]]), none, none, some ([["转生炎兽 猎鹰"], ["巨斧袭击者"], ["给死者的供物", "转生炎兽 捻角山羊"], [], [], [], [], []], [[8000,
      8000], [1200], [1700], []]), none, none, none, none, none] := by decide +kernel

/-- 隐密忍法帖：1 回合 1 次，把手卡 1 只「忍者」怪兽送去墓地（冰不行），从卡组把 1 张别的「忍法」魔法·陷阱卡盖放（同名卡不行，只有同名卡的话不能发动）；从手卡发动以后马上能用 -/
theorem puzzle936_ninja_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := ninjitsuArtNotebook; let o := ninjitsuArtOfTransformation; let n := ninjaGrandmasterSasuke;
    let s := fun (h dk : List Card) => State.setup
      { hand := h, spellTraps := [k.toFaceUp], deck := dk } { monsters := [axeRaider.toMonster] };
      let a := fun (i : Nat) => [Action.activateField 0 0 none [i]];
    [see (s [n, hyo] [o, k]) (a 0 ++ p ++ c 0), see (s [n, hyo] [o, k]) (a 0 ++ p ++ c 1),
      see (s [n, hyo] [o, k]) (a 1), see (s [n, n] [o, o]) (a 0 ++ p ++ c 0 ++ a 0), see (s [n] [k, umi]) (a 0),
      see (State.setup { hand := [k, n], deck := [o] } {}) ([.activate 0 none] ++ p ++ a 0 ++ p ++ c 0)] =
    [some ([[], ["巨斧袭击者"], ["冰"], [], ["忍者头领 佐助"], [], ["隐密忍法帖", "忍法 变化之术"], [], ["隐密忍法帖"], []], [[8000, 8000],
      [], [1700], [0, 1]]), none, none, none, none, some ([[], [], [], [], ["忍者头领 佐助"], [], ["隐密忍法帖",
      "忍法 变化之术"], [], [], []], [[8000, 8000], [], [], [0, 1]])] := by decide +kernel

/-! ## 残局 937：废铁稻草人、沙尘之大龙卷

自己场上有冰霜腕龙（攻 2600）、红色独眼巨人（攻 1800）和巨斧袭击者（攻 1700），盖放着沙尘之大龙卷（把对方场上 1 张魔法·陷阱卡破坏，那之后可以从手卡把 1 张魔法·陷阱卡盖放），手卡有炸裂装甲。对方场上有精灵剑士
（攻 1400），盖放着废铁稻草人（对方怪兽的攻击无效，发动后不送去墓地，直接盖放）和神圣防护罩 -反射镜力-。

废铁稻草人盖放的回合不能再发动，只能挡住 1 次攻击，所以要破坏的是神圣防护罩 -反射镜力-。对方最好的挡法是只让最弱的 2 次攻击通过：400 + 1700。 -/

def puzzle937 (lp : Nat) : State :=
  State.setup
    { hand := [sakuretsuArmor], monsters := [frostosaurus.toMonster, opticlops.toMonster, axeRaider.toMonster],
      spellTraps := [dustTornado.toSet] }
    { lp, monsters := [celticGuardian.toMonster], spellTraps := [scrapIronScarecrow.toSet, mirrorForce.toSet] }

theorem puzzle937_line :
    (puzzle937 2100).isLethal [.activateSet 0 (some (.spellTrap .opp 1)), .pass, .pass, .choose none, .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle937_wins : (puzzle937 2100).Wins := by win_search

theorem puzzle937_lp2101 : ¬ (puzzle937 2101).Wins := by no_win_search

/-- 废铁稻草人：对方怪兽攻击宣言时把那次攻击无效，发动后不送去墓地，直接盖放；盖放的回合不能再发动，所以下一次攻击挡不住。有 2 张的话，另一张还能发动。没有发动就被破坏的话照样送去墓地 -/
theorem puzzle937_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.opp.spellTraps.length).map fun m => if t.jammed .opp m then 1 else 0,
          t.opp.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let y := axeRaider.toMonster; let b := [Action.toBattle] ++ p;
    let k := scrapIronScarecrow.toSet;
    let s := fun (v : List SetCard) => State.setup
      { hand := [mysticalSpaceTyphoon], monsters := [y, opticlops.toMonster, hyo.toMonster] }
        { monsters := [y], spellTraps := v };
    let a := fun (i : Nat) => [Action.attack i (some 0)]; let u := [Action.pass, .activateSet 0 none] ++ p;
    [see (s [k]) (b ++ a 1 ++ u), see (s [k]) (b ++ a 1 ++ u ++ a 0 ++ [.pass, .activateSet 0 none]),
      see (s [k]) (b ++ a 1 ++ u ++ a 0 ++ p ++ p),
      see (s [k, k]) (b ++ a 1 ++ u ++ a 0 ++ [.pass, .activateSet 1 none]),
      see (s [k, k]) (b ++ a 1 ++ u ++ a 0 ++ [.pass, .activateSet 0 none] ++ p),
      see (s [k]) ([.activate 0 (some (.spellTrap .opp 0))] ++ p)] =
    [some ([["巨斧袭击者", "红色独眼巨人", "冰"], ["巨斧袭击者"], ["旋风"], [], [], [], [], ["废铁稻草人"]], [[8000, 8000], [1700, 1800,
      800], [1700], [1], [1]]), none, some ([["红色独眼巨人", "冰"], [], ["旋风"], [], ["巨斧袭击者"], ["巨斧袭击者"], [],
      ["废铁稻草人"]], [[8000, 8000], [1800, 800], [], [1], []]), none, some ([["巨斧袭击者", "红色独眼巨人", "冰"], ["巨斧袭击者"],
      ["旋风"], [], [], [], [], ["废铁稻草人", "废铁稻草人"]], [[8000, 8000], [1700, 1800, 800], [1700], [1, 1], [1]]),
      some ([["巨斧袭击者", "红色独眼巨人", "冰"], ["巨斧袭击者"], [], [], ["旋风"], ["废铁稻草人"], [], []], [[8000, 8000], [1700,
      1800, 800], [1700], [], [1]])] := by decide +kernel

/-- 沙尘之大龙卷：把对方场上 1 张魔法·陷阱卡破坏（怪兽不行），那之后可以从手卡把 1 张魔法·陷阱卡盖放（怪兽不行，也可以不盖放，手卡里没有的话什么都不做）；盖放的陷阱卡、速攻魔法卡这个回合不能发动，昼夜的大火灾能 -/
theorem puzzle937_tornado_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let n := [Action.choose none];
    let h := fun (i : Nat) => [Action.choose (some (.hand i false))];
    let k := dustTornado.toSet;
    let s := fun (h : List Card) (l : List SetCard) => State.setup
      { hand := h, spellTraps := [k] } { monsters := [axeRaider.toMonster], spellTraps := l };
      let q := [potOfGreed, sakuretsuArmor, hyo, mysticalSpaceTyphoon];
    let a := fun (i : Nat) => [Action.activateSet 0 (some (.spellTrap .opp i))] ++ p;
    [see (s q [v]) (a 0 ++ h 0), see (s q [v]) (a 0 ++ h 1), see (s q [v]) (a 0 ++ h 3), see (s q [v]) (a 0 ++ h 2),
      see (s q [v]) (a 0 ++ n), see (s q [umi.toFaceUp]) (a 0 ++ h 0), see (s [hyo] [v]) (a 0),
      see (s q []) [.activateSet 0 (some (.monster .opp 0))],
      see (State.setup
        { hand := [ookazi], spellTraps := [k], deck := [hyo] }
          { spellTraps := [v] }) (a 0 ++ h 0 ++ [.activateSet 0 none] ++ p)] =
    [some ([[], ["巨斧袭击者"], ["炸裂装甲", "冰", "旋风"], [], ["沙尘之大龙卷"], ["强制脱出装置"], ["强欲之壶"], []], [[8000, 8000], [],
      [1700], [0]]), some ([[], ["巨斧袭击者"], ["强欲之壶", "冰", "旋风"], [], ["沙尘之大龙卷"], ["强制脱出装置"], ["炸裂装甲"], []],
      [[8000, 8000], [], [1700], [1]]), some ([[], ["巨斧袭击者"], ["强欲之壶", "炸裂装甲", "冰"], [], ["沙尘之大龙卷"], ["强制脱出装置"],
      ["旋风"], []], [[8000, 8000], [], [1700], [1]]), none, some ([[], ["巨斧袭击者"], ["强欲之壶", "炸裂装甲", "冰", "旋风"],
      [], ["沙尘之大龙卷"], ["强制脱出装置"], [], []], [[8000, 8000], [], [1700], []]), some ([[], ["巨斧袭击者"], ["炸裂装甲", "冰",
      "旋风"], [], ["沙尘之大龙卷"], ["海"], ["强欲之壶"], []], [[8000, 8000], [], [1700], [0]]), some ([[], ["巨斧袭击者"],
      ["冰"], [], ["沙尘之大龙卷"], ["强制脱出装置"], [], []], [[8000, 8000], [], [1700], []]), none, some ([[], [], [], [],
      ["沙尘之大龙卷", "昼夜的大火灾"], ["强制脱出装置"], [], []], [[8000, 7200], [], [], []])] := by decide +kernel

/-! ## 残局 938：编号系防护

自己场上有加农炮兵（攻 1400；把 1 只怪兽解放，给与对方 500 伤害）、冰霜腕龙（攻 2600）和巨斧袭击者（攻 1700）。对方场上有从额外卡组特殊召唤的No.50 黑玉米号（攻 2100），盖放着编号系防护
（自己场上有「No.」超量怪兽存在，怪兽的效果·魔法·陷阱卡发动时，那个发动无效并破坏）。

先攻击，No.50 黑玉米号被破坏以后，编号系防护就不能发动了，到主要阶段 2 再用加农炮兵把 3 只怪兽都解放：500 + 1700 + 1400 + 1500。 -/

def puzzle938 (lp : Nat) : State :=
  State.setup
    { monsters := [cannonSoldier.toMonster, frostosaurus.toMonster, axeRaider.toMonster] }
    { lp, monsters := [special number50BlackshipOfCorn.toMonster .extra], spellTraps := [numbersProtection.toSet] }

theorem puzzle938_line :
    (puzzle938 5100).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass, .toMain2,
      .ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none, .pass, .pass, .ignite 0 [0] none, .pass,
      .pass] = true := by decide +kernel

theorem puzzle938_wins : (puzzle938 5100).Wins := by win_search

theorem puzzle938_lp5101 : ¬ (puzzle938 5101).Wins := by no_win_search

/-- 编号系防护：自己场上有「No.」超量怪兽存在，对方怪兽的效果、魔法卡发动时，把那个发动无效并破坏；只有巨斧袭击者、No.50 黑玉米号被战斗破坏以后都不能发动 -/
theorem puzzle938_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.opp.spellTraps.length).map fun m => if t.jammed .opp m then 1 else 0]);
    let p := [Action.pass, .pass];
    let y := axeRaider.toMonster; let b := [Action.toBattle] ++ p;
    let k := numbersProtection; let z := number50BlackshipOfCorn; let x := special z.toMonster .extra;
    let o := cannonSoldier.toMonster;
    let s := fun (m : List Monster) => State.setup
      { monsters := [o, y, frostosaurus.toMonster], hand := [smashingGround] }
        { monsters := m, spellTraps := [k.toSet] };
    let i := [Action.ignite 0 [1] none, .activateSet 0 none];
    [see (s [x]) (i ++ p), see (s [y]) i, see (s [x]) (b ++ [.attack 2 (some 0)] ++ p ++ p ++ [.toMain2] ++ i),
      see (s [x]) [.activate 0 none, .activateSet 0 none]] =
    [some ([["冰霜腕龙"], ["No.50 黑玉米号"], ["地碎"], [], ["巨斧袭击者", "加农炮兵"], ["编号系防护"], [], []], [[8000, 8000], [2600],
      [2100], []]), none, none, some ([["加农炮兵", "巨斧袭击者", "冰霜腕龙"], ["No.50 黑玉米号"], [], [], [], [], [], []],
      [[8000, 8000], [1400, 1700, 2600], [2100], []])] := by decide +kernel

/-- 编号系防护在墓地的话，自己场上表侧表示的「No.」超量怪兽被战斗破坏的场合，可以把它盖放，这个回合不能发动；被破坏的是巨斧袭击者、墓地里没有编号系防护都不行。这样盖放的编号系防护从场上离开的场合除外 -/
theorem puzzle938_grave_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let y := axeRaider.toMonster; let b := [Action.toBattle] ++ p;
    let k := numbersProtection; let z := number50BlackshipOfCorn; let x := special z.toMonster .extra;
    let s := fun (m : List Monster) (g h : List Card) => State.setup
      { hand := h, monsters := m, grave := g, deck := [hyo] } { monsters := [frostosaurus.toMonster] };
    let a := [Action.attack 0 (some 0)] ++ p ++ p; let t := [Action.trigger 0 none] ++ p;
    [see (s [x] [k] []) (b ++ a ++ t), see (s [x] [k] []) (b ++ a ++ [.pass]),
      see (s [y] [k] []) (b ++ a ++ [.trigger 0 none]), see (s [x] [] []) (b ++ a ++ [.trigger 0 none]),
      see (s [x] [k] [mysticalSpaceTyphoon]) (b ++ a ++ t ++ [.activate 0 (some (.spellTrap .mine 0))] ++ p)] =
    [some ([[], ["冰霜腕龙"], [], [], ["No.50 黑玉米号"], [], ["编号系防护"], [], [], []], [[7500, 8000], [], [2600], [1]]),
      some ([[], ["冰霜腕龙"], [], [], ["编号系防护", "No.50 黑玉米号"], [], [], [], [], []], [[7500, 8000], [], [2600],
      []]), none, none, some ([[], ["冰霜腕龙"], [], [], ["No.50 黑玉米号", "旋风"], [], [], [], ["编号系防护"], []], [[7500,
      8000], [], [2600], []])] := by decide +kernel

/-- 古代的采掘机：自己场上有「古代的机械」怪兽存在的场合，丢弃 1 张手卡，从卡组把 1 张魔法卡盖放（陷阱卡不行），通常魔法卡这个回合也不能发动。没有「古代的机械」怪兽、没有别的手卡、卡组里没有魔法卡都不能发动 -/
theorem puzzle938_drill_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := ancientGearDrill; let q := ancientGearGolem.toMonster; let d := [ookazi, recycle, sakuretsuArmor];
    let s := fun (h dk : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := dk } { monsters := [axeRaider.toMonster] };
      let a := [Action.activate 0 none [0]] ++ p;
    [see (s [k, hyo] d [q]) (a ++ c 0), see (s [k, hyo] d [q]) (a ++ c 0 ++ [.activateSet 0 none]),
      see (s [k, hyo] d [q]) (a ++ c 1), see (s [k, hyo] d [q]) (a ++ c 2),
      see (s [k, hyo] d []) [.activate 0 none [0]], see (s [k] d [q]) [.activate 0 none],
      see (s [k, hyo] [sakuretsuArmor] [q]) [.activate 0 none [0]]] =
    [some ([["古代的机械巨人"], ["巨斧袭击者"], [], [], ["冰", "古代的采掘机"], [], ["昼夜的大火灾"], [], ["再生", "炸裂装甲"], []], [[8000,
      8000], [3000], [1700], [1]]), none, some ([["古代的机械巨人"], ["巨斧袭击者"], [], [], ["冰", "古代的采掘机"], [], ["再生"],
      [], ["昼夜的大火灾", "炸裂装甲"], []], [[8000, 8000], [3000], [1700], [1]]), none, none, none, none] := by decide +kernel

/-- 鬼计匿影（密码 50527144）的替身：鬼计巫妖从卡组把它盖放。

导入不了（给手卡的怪兽给对方看），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def ghostrickVanish : Card :=
  { name := "鬼计匿影", kind := .trap .normal .free .nothing, series := ["Ghostrick"],
    ifControl := [{ count := 99 }] }

/-! ## 残局 939：微睡之罪宝-梦王鸦

自己场上有冰霜腕龙（攻 2600）、巨斧袭击者（攻 1700）和冰（攻 800），盖放着微睡之罪宝-梦王鸦（场上 1 只特殊召唤的表侧表示怪兽变成里侧守备表示）。对方场上有特殊召唤的恶魔召唤（攻 2500，守 1200）和钻石龙
（攻 2100，守 2800）。

把恶魔召唤变成里侧守备表示，巨斧袭击者就能打倒它，冰霜腕龙打倒钻石龙：500 + 800。把钻石龙变成里侧守备表示的话，守备力 2800，谁也打不倒。 -/

def puzzle939 (lp : Nat) : State :=
  State.setup
    { monsters := [frostosaurus.toMonster, axeRaider.toMonster, hyo.toMonster],
      spellTraps := [sinfulSpoilsOfSlumberMorrian.toSet] }
    { lp, monsters := [special summonedSkull.toMonster, special hyozanryu.toMonster] }

theorem puzzle939_line :
    (puzzle939 1300).isLethal [.activateSet 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 1), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle939_wins : (puzzle939 1300).Wins := by win_search

theorem puzzle939_lp1301 : ¬ (puzzle939 1301).Wins := by no_win_search

/-- 微睡之罪宝-梦王鸦：场上 1 只特殊召唤的表侧表示怪兽变成里侧守备表示，自己的、对方的都可以，通常召唤的怪兽不行。在墓地的话，自己场上有 5 星以上的幻想魔族怪兽存在的场合可以盖放（巨斧袭击者、4 星的街头眼艺幻术师不行），
这个回合不能发动，从场上离开的场合除外。2 个效果 1 回合只能用其中 1 个，1 次 -/
theorem puzzle939_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0,
          t.opp.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let y := axeRaider.toMonster; let m := fun (i : Nat) => some (Target.monster .opp i);
    let n := fun (i : Nat) => some (Target.monster .mine i);
    let k := sinfulSpoilsOfSlumberMorrian; let z := pesantaTheTitanOfTroubadours.toMonster;
    let s := fun (g : List Card) (m : List Monster) (l : List SetCard) => State.setup
      { hand := [mysticalSpaceTyphoon], monsters := m, grave := g, spellTraps := l }
        { monsters := [special summonedSkull.toMonster, y] };
    let a := fun (i : Nat) => [Action.activateSet 0 (m i)]; let u := [Action.activateGrave 0 none];
    [see (s [] [y] [k.toSet]) (a 0 ++ p), see (s [] [y] [k.toSet]) (a 1),
      see (s [] [y] [k.toSet]) [.activateSet 0 (n 0)],
      see (s [] [special hyo.toMonster] [k.toSet]) ([.activateSet 0 (n 0)] ++ p), see (s [k] [z] []) (u ++ p),
      see (s [k] [z] []) (u ++ p ++ [.activateSet 0 (m 0)]),
      see (s [k] [z] []) (u ++ p ++ [.activate 0 (some (.spellTrap .mine 0))] ++ p), see (s [k] [y] []) u,
      see (s [k] [special jongleurGhoulIllusionist.toMonster] []) u, see (s [k, k] [z] []) (u ++ p ++ u),
      see (s [k] [z] [k.toSet]) (a 0 ++ p ++ u)] =
    [some ([["巨斧袭击者"], ["恶魔召唤", "巨斧袭击者"], ["旋风"], [], ["微睡之罪宝-梦王鸦"], [], [], [], [], []], [[8000, 8000], [1700],
      [2500, 1700], [], [0, 1]]), none, none, some ([["冰"], ["恶魔召唤", "巨斧袭击者"], ["旋风"], [], ["微睡之罪宝-梦王鸦"], [],
      [], [], [], []], [[8000, 8000], [800], [2500, 1700], [], [1, 1]]), some ([["吟幽狮神 佩桑塔"], ["恶魔召唤", "巨斧袭击者"],
      ["旋风"], [], [], [], ["微睡之罪宝-梦王鸦"], [], [], []], [[8000, 8000], [2500], [2500, 1700], [1], [1, 1]]), none,
      some ([["吟幽狮神 佩桑塔"], ["恶魔召唤", "巨斧袭击者"], [], [], ["旋风"], [], [], [], ["微睡之罪宝-梦王鸦"], []], [[8000, 8000],
      [2500], [2500, 1700], [], [1, 1]]), none, none, none, none] := by decide +kernel

/-- 鬼计巫妖：自己场上有别的「鬼计」怪兽才能召唤。召唤·反转的场合，从卡组把 1 张「鬼计」速攻魔法·通常陷阱卡盖放（海不行），盖放的回合也能发动，这个回合不是暗属性的怪兽不能特殊召唤（巨斧袭击者不行，暗黑共鸣者可以）；
同名卡 1 回合 1 次。自己的主要阶段可以把这张卡变成里侧守备表示 -/
theorem puzzle939_lich_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let k := ghostrickLich; let o := ghostrickSpecter; let d := [ghostrickVanish, umi];
    let s := fun (h dk : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := dk, grave := [axeRaider, darkResonator] }
        { monsters := [axeRaider.toMonster] }; let u := [Action.summon 0 []];
    let r := fun (i : Nat) => [Action.activate 0 (some (.grave .mine i))];
    [see (s [k] d [o.toMonster]) (u ++ t 0 ++ c 0), see (s [k] d [o.toMonster]) (u ++ t 0 ++ c 1), see (s [k] d []) u,
      see (s [k] [umi] [o.toMonster]) (u ++ p),
      see (s [] d [k.toMonster .faceDown]) ([.changePosition 0] ++ t 0 ++ c 0),
      see (s [k, monsterReborn] d [o.toMonster]) (u ++ t 0 ++ c 0 ++ r 0),
      see (s [k, monsterReborn] d [o.toMonster]) (u ++ t 0 ++ c 0 ++ r 1 ++ p),
      see (s [] d [k.toMonster]) ([.ignite 0 [] none] ++ p),
      see (s [k] d [k.toMonster .faceDown, o.toMonster])
        ([.changePosition 0] ++ t 0 ++ c 0 ++ u ++ [.trigger 0 none])] =
    [some ([["鬼计亡灵", "鬼计巫妖"], ["巨斧袭击者"], [], [], ["巨斧袭击者", "暗黑共鸣者"], [], ["鬼计匿影"], [], ["海"], []], [[8000, 8000],
      [600, 1500], [1700], [0], [1, 1]]), none, none, some ([["鬼计亡灵", "鬼计巫妖"], ["巨斧袭击者"], [], [], ["巨斧袭击者",
      "暗黑共鸣者"], [], [], [], ["海"], []], [[8000, 8000], [600, 1500], [1700], [], [1, 1]]), some ([["鬼计巫妖"],
      ["巨斧袭击者"], [], [], ["巨斧袭击者", "暗黑共鸣者"], [], ["鬼计匿影"], [], ["海"], []], [[8000, 8000], [1500], [1700], [0],
      [1]]), none, some ([["鬼计亡灵", "鬼计巫妖", "暗黑共鸣者"], ["巨斧袭击者"], [], [], ["巨斧袭击者", "死者苏生"], [], ["鬼计匿影"], [],
      ["海"], []], [[8000, 8000], [600, 1500, 1300], [1700], [0], [1, 1, 1]]), some ([["鬼计巫妖"], ["巨斧袭击者"], [], [],
      ["巨斧袭击者", "暗黑共鸣者"], [], [], [], ["鬼计匿影", "海"], []], [[8000, 8000], [1500], [1700], [], [0]]),
      none] := by decide +kernel

/-- 威风妖怪·蛤蟆：召唤·特殊召唤成功时，从卡组把 1 张「威风妖怪」魔法·陷阱卡盖放（海不行），通常魔法卡这个回合也不能发动；同名卡 1 回合 1 次 -/
theorem puzzle939_toad_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let k := majespecterToadOgama; let d := [majespecterStorm, majespecterTornado, umi];
    let s := fun (h : List Card) (g : List Card) => State.setup
      { hand := h, deck := d, grave := g }
      { monsters := [axeRaider.toMonster] }; let u := [Action.summon 0 []];
    [see (s [k] []) (u ++ t 0 ++ c 0), see (s [k] []) (u ++ t 0 ++ c 1), see (s [k] []) (u ++ t 0 ++ c 2),
      see (s [k] []) (u ++ t 0 ++ c 0 ++ [.activateSet 0 (some (.monster .opp 0)) [0]]),
      see (s [monsterReborn] [k]) ([.activate 0 (some (.grave .mine 0))] ++ p ++ t 0 ++ c 0),
      see (s [k, monsterReborn] [k]) (u ++ t 0 ++ c 0 ++ [.activate 0 (some (.grave .mine 0))]
        ++ p ++ [.trigger 0 none])] =
    [some ([["威风妖怪·蛤蟆"], ["巨斧袭击者"], [], [], [], [], ["威风妖怪风暴"], [], ["威风妖怪龙卷", "海"], []], [[8000, 8000], [1300],
      [1700], [1]]), some ([["威风妖怪·蛤蟆"], ["巨斧袭击者"], [], [], [], [], ["威风妖怪龙卷"], [], ["威风妖怪风暴", "海"], []],
      [[8000, 8000], [1300], [1700], [1]]), none, none, some ([["威风妖怪·蛤蟆"], ["巨斧袭击者"], [], [], ["死者苏生"], [],
      ["威风妖怪风暴"], [], ["威风妖怪龙卷", "海"], []], [[8000, 8000], [1300], [1700], [1]]), none] := by decide +kernel

/-! ## 残局 940：暗炎星-熊志、伤炎星-狼武松

自己手卡有炎舞-「玉衡」（发动时选对方场上 1 张盖放的魔法·陷阱卡，那张卡不能发动；自己场上的兽战士族怪兽攻击力上升 100），场上有暗炎星-熊志（攻 1600；1 回合 1 次，
把自己场上 1 张表侧表示的「炎舞」魔法·陷阱卡送去墓地，把场上 1 只怪兽破坏）和里侧守备表示的伤炎星-狼武松（攻 0；反转的场合，从卡组把 1 张「炎舞」陷阱卡盖放，用反转召唤反转的话再把 1 张「炎舞」魔法卡盖放），
卡组有极炎舞-「辰斗」和另一张炎舞-「玉衡」。对方场上有蓝宝石龙（攻 1900），盖放着炸裂装甲。

反转召唤得到第 2 张炎舞-「玉衡」：1 张送去墓地，把蓝宝石龙破坏，1 张留着，不让炸裂装甲发动：1700 + 100。 -/

def puzzle940 (lp : Nat) : State :=
  State.setup
    { hand := [fireFormationGyokkou],
      monsters := [brotherhoodOfTheFireFistBear.toMonster, brotherhoodOfTheFireFistWolf.toMonster .faceDown],
      deck := [ultimateFireFormationSinto, fireFormationGyokkou] }
    { lp, monsters := [lusterDragon.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle940_line :
    (puzzle940 1800).isLethal [.activate 0 (some (.cards [⟨.opp, false, 0⟩])), .pass, .pass, .changePosition 1,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .choose (some (.deck 0 false)),
      .activateSet 2 (some (.cards [⟨.opp, false, 0⟩])), .pass, .pass, .ignite 0 [1] (some (.monster .opp 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle940_wins : (puzzle940 1800).Wins := by win_search

theorem puzzle940_lp1801 : ¬ (puzzle940 1801).Wins := by no_win_search

/-- 暗炎星-熊志给与对方战斗伤害时、勇炎星-猿胜战斗破坏对方怪兽送去墓地时，可以从卡组把 1 张「炎舞」魔法卡盖放（陷阱卡不行），到主要阶段 2 就能发动。1 回合 1 次，
把自己场上 1 张表侧表示的「炎舞」魔法·陷阱卡送去墓地（里侧表示的、海不行），暗炎星-熊志把场上 1 只怪兽破坏，勇炎星-猿胜把场上 1 张魔法·陷阱卡破坏（怪兽不行） -/
theorem puzzle940_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p; let y := axeRaider.toMonster;
    let b := [Action.toBattle] ++ p; let m := fun (i : Nat) => some (Target.monster .opp i);
    let k := brotherhoodOfTheFireFistBear; let o := brotherhoodOfTheFireFistGorilla; let g := fireFormationGyokkou;
    let d := [ultimateFireFormationSinto, g, umi]; let v := sakuretsuArmor.toSet;
    let s := fun (m l : List Monster) (z : List SetCard) => State.setup
      { monsters := m, spellTraps := z, deck := d } { monsters := l, spellTraps := [v] };
    let a := fun (t : Option Nat) => [Action.attack 0 t] ++ p ++ p;
    let i := fun (t : Option Target) => [Action.ignite 0 [1] t]; let q := celticGuardian.toMonster;
    let w := some (Target.spellTrap .opp 0); let x := some (Target.cards [⟨.opp, false, 0⟩]);
    [see (s [k.toMonster] [q] []) (b ++ a (some 0) ++ t 0 ++ c 0),
      see (s [k.toMonster] [q] []) (b ++ a (some 0) ++ t 0 ++ c 1),
      see (s [k.toMonster] [q, y] []) (b ++ a (some 0) ++ t 0 ++ c 1 ++ [.toMain2, .activateSet 0 x]
        ++ p ++ i (m 0) ++ p), see (s [o.toMonster] [q] []) (b ++ a (some 0) ++ t 0 ++ c 1),
      see (s [o.toMonster] [q] []) (b ++ a (some 0) ++ [.pass] ++ p),
      see (s [k.toMonster] [y] [g.toFaceUp]) (i (m 0) ++ p), see (s [k.toMonster] [y] [g.toSet]) (i (m 0)),
      see (s [k.toMonster] [y] [umi.toFaceUp]) (i (m 0)), see (s [o.toMonster] [y] [g.toFaceUp]) (i w ++ p),
      see (s [o.toMonster] [y] [g.toFaceUp]) (i (m 0)),
      see (s [k.toMonster] [y] [g.toFaceUp, g.toFaceUp]) (i (m 0) ++ p ++ i (some (.monster .mine 0)))] =
    [none, some ([["暗炎星-熊志"], [], [], [], [], ["精灵剑士"], ["炎舞-「玉衡」"], ["炸裂装甲"], ["极炎舞-「辰斗」", "海"], []], [[8000,
      7800], [1600], [], [0]]), some ([["暗炎星-熊志"], [], [], [], ["炎舞-「玉衡」"], ["精灵剑士", "巨斧袭击者"], [], ["炸裂装甲"],
      ["极炎舞-「辰斗」", "海"], []], [[8000, 7800], [1600], [], []]), some ([["勇炎星-猿胜"], [], [], [], [], ["精灵剑士"],
      ["炎舞-「玉衡」"], ["炸裂装甲"], ["极炎舞-「辰斗」", "海"], []], [[8000, 7800], [1600], [], [0]]), some ([["勇炎星-猿胜"], [],
      [], [], [], ["精灵剑士"], [], ["炸裂装甲"], ["极炎舞-「辰斗」", "炎舞-「玉衡」", "海"], []], [[8000, 7800], [1600], [], []]),
      some ([["暗炎星-熊志"], [], [], [], ["炎舞-「玉衡」"], ["巨斧袭击者"], [], ["炸裂装甲"], ["极炎舞-「辰斗」", "炎舞-「玉衡」", "海"], []],
      [[8000, 8000], [1600], [], []]), none, none, some ([["勇炎星-猿胜"], ["巨斧袭击者"], [], [], ["炎舞-「玉衡」"], ["炸裂装甲"],
      [], [], ["极炎舞-「辰斗」", "炎舞-「玉衡」", "海"], []], [[8000, 8000], [1600], [1700], []]), none, none] := by decide +kernel

/-- 孤炎星-鲁猪深：在场上的时候，自己从额外卡组特殊召唤「炎星」怪兽的话，可以从卡组把 1 张「炎舞」魔法卡盖放，场上没有留着这张卡的话不行；只能作为炎属性怪兽的同调素材（大地之骑士 盖亚骑士不行）。被战斗破坏送去墓地时，
从卡组把 1 只别的 4 星「炎星」怪兽特殊召唤（同名怪兽不行） -/
theorem puzzle940_boar_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let e := Action.extraSummon 0 [0, 1] false .main; let y := axeRaider.toMonster; let b := [Action.toBattle] ++ p;
    let k := brotherhoodOfTheFireFistBoar; let d := [fireFormationGyokkou, brotherhoodOfTheFireFistBuffalo, k, umi];
    let x := [brotherhoodOfTheFireFistHorsePrince, gaiaKnightTheForceOfEarth];
    let s := fun (m : List Monster) => State.setup
      { monsters := m, deck := d, extra := x } { monsters := [frostosaurus.toMonster] }; let n := bitron.toMonster;
      let t := [Action.trigger 0 none] ++ p;
    [see (s [k.toMonster, n, k.toMonster]) ([e] ++ t ++ c 0), see (s [k.toMonster, n, y]) [e, .trigger 0 none],
      see (s [k.toMonster, n, k.toMonster]) [.extraSummon 1 [0, 1] false .main],
      see (s [k.toMonster]) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ t ++ c 1),
      see (s [k.toMonster]) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ t ++ c 2)] =
    [some ([["孤炎星-鲁猪深", "炎星侯-马信"], ["冰霜腕龙"], [], [], ["孤炎星-鲁猪深", "比特机灵"], [], ["炎舞-「玉衡」"], [], ["杀炎星-牛逵",
      "孤炎星-鲁猪深", "海"], []], [[8000, 8000], [1100, 2200], [2600], [0]]), none, none, some ([["杀炎星-牛逵"], ["冰霜腕龙"],
      [], [], ["孤炎星-鲁猪深"], [], [], [], ["炎舞-「玉衡」", "孤炎星-鲁猪深", "海"], []], [[6500, 8000], [1700], [2600], []]),
      none] := by decide +kernel

/-- 暗跃的德鲁伊·智者：从场上送去墓地的场合（被破坏、作为代价解放都可以），自己墓地 1 张永续魔法卡盖放（强欲之壶不行），这个回合不能发动 -/
theorem puzzle940_druid_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          (List.range t.me.spellTraps.length).map fun m => if t.jammed .mine m then 1 else 0]);
    let p := [Action.pass, .pass];
    let y := axeRaider.toMonster;
    let k := secretSectDruidWid;
    let s := fun (g : List Card) (m : List Monster) => State.setup
      { hand := [offeringsToTheDoomed], monsters := m, grave := g } { monsters := [y] };
      let g := [recycle, potOfGreed]; let w := [Action.activate 0 (some (.monster .mine 0))] ++ p;
    let t := fun (i : Nat) => [Action.trigger 0 (some (.graves [i] []))];
    [see (s g [k.toMonster]) (w ++ t 0 ++ p), see (s g [k.toMonster]) (w ++ t 1),
      see (s g [k.toMonster]) (w ++ t 0 ++ p ++ [.activateSet 0 none]), see (s [potOfGreed] [k.toMonster]) (w ++ t 0),
      see (s g [k.toMonster, cannonSoldier.toMonster]) ([.ignite 1 [0] none] ++ p ++ t 0 ++ p)] =
    [some ([[], ["巨斧袭击者"], [], [], ["强欲之壶", "暗跃的德鲁伊·智者", "给死者的供物"], [], ["再生"], []], [[8000, 8000], [], [1700],
      [1]]), none, none, none, some ([["加农炮兵"], ["巨斧袭击者"], ["给死者的供物"], [], ["强欲之壶", "暗跃的德鲁伊·智者"], [], ["再生"],
      []], [[8000, 7500], [1400], [1700], [1]])] := by decide +kernel

/-! ## 残局 941：闪电之剑、融合武器、凶暴化之假面

自己手卡有闪电之剑（只有战士族能装备，攻击力上升 800，场上的全部水属性怪兽攻击力下降 500）、融合武器（只有 6 星以下的融合怪兽能装备，攻击力·守备力上升 1500）和凶暴化之假面（攻击力上升 1000，守备力下降 1000），
场上有冰（攻 800，战士族，水属性）和从额外卡组特殊召唤的炎之骑士 基拉（攻 1100）。对方场上有守备表示的岩石巨兵（守 2000）。

冰装备闪电之剑，自己也下降 500，再装备凶暴化之假面，攻击力 2100，正好打倒岩石巨兵（假面装备给岩石巨兵、守备力变成 1000 也一样）；炎之骑士 基拉装备融合武器，直接攻击：1100 + 1500。
反过来让冰直接攻击的话只有 2100。 -/

def puzzle941 (lp : Nat) : State :=
  State.setup
    { hand := [lightningBlade, fusionWeapon, maskOfBrutality],
      monsters := [hyo.toMonster, special charubinTheFireKnight.toMonster .extra] }
    { lp, monsters := [giantSoldierOfStone.toMonster .defense] }

theorem puzzle941_line :
    (puzzle941 2600).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle941_wins : (puzzle941 2600).Wins := by win_search

theorem puzzle941_lp2601 : ¬ (puzzle941 2601).Wins := by no_win_search

/-- 融合武器只有 6 星以下的融合怪兽能装备（对方的也行，8 星的流星黑龙、巨斧袭击者、仪式怪兽都不行），仪式武器只有 6 星以下的仪式怪兽能装备（7 星的查克拉、融合怪兽都不行），攻击力·守备力上升 1500。
凶暴化之假面什么怪兽都能装备，攻击力上升 1000，守备力下降 1000（守备力 500 的剑角龙变成 0） -/
theorem puzzle941_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let w := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p;
    let x := fun (j : Nat) => [Action.activate 0 (some (.monster .opp j))] ++ p;
    let s := fun (k : Card) (m : List Monster) (e : List Monster) => State.setup
      { hand := [k], monsters := m } { monsters := e };
    let f := special charubinTheFireKnight.toMonster .extra; let r := special hungryBurger.toMonster;
    let y := axeRaider.toMonster;
    [see (s fusionWeapon [f] []) (w 0), see (s fusionWeapon [y] [f]) (x 0), see (s fusionWeapon [y] [f]) (w 0),
      see (s fusionWeapon [special meteorBlackDragon.toMonster .extra] []) (w 0), see (s fusionWeapon [r] []) (w 0),
      see (s ritualWeapon [r] []) (w 0), see (s ritualWeapon [f] []) (w 0),
      see (s ritualWeapon [special chakra.toMonster] []) (w 0),
      see (s maskOfBrutality [sabersaurus.toMonster] []) (w 0), see (s maskOfBrutality [y] [y]) (x 0)] =
    [some ([["炎之骑士 基拉"], [], [], [], [], [], ["融合武器"], []], [[8000, 8000], [2600], [], [2300]]),
      some ([["巨斧袭击者"], ["炎之骑士 基拉"], [], [], [], [], ["融合武器"], []], [[8000, 8000], [1700], [2600], [1150]]),
      none, none, none, some ([["饥饿的汉堡"], [], [], [], [], [], ["仪式武器"], []], [[8000, 8000], [3500], [],
      [3350]]), none, none, some ([["剑角龙"], [], [], [], [], [], ["凶暴化之假面"], []], [[8000, 8000], [2900], [],
      [0]]), some ([["巨斧袭击者"], ["巨斧袭击者"], [], [], [], [], ["凶暴化之假面"], []], [[8000, 8000], [1700], [2700],
      [1150]])] := by decide +kernel

/-- 闪电之剑：只有战士族能装备（彩虹鱼不行），攻击力上升 800；场上的全部水属性怪兽攻击力下降 500，自己的、对方的、装备这张卡的都一样，离开场上以后恢复。旋风镭射：只有超时空战斗机 V形蛇能装备，攻击力上升 300，
攻击守备表示的怪兽时贯穿 -/
theorem puzzle941_sword_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let w := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p;
    let z := [Action.activate 0 (some (.spellTrap .mine 0))] ++ p; let b := [Action.toBattle] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (k : Card) (m : List Monster) (e : List Monster) => State.setup
      { hand := [k, mysticalSpaceTyphoon], monsters := m } { monsters := e };
    let y := axeRaider.toMonster; let g := gradius.toMonster; let d := axeRaider.toMonster .defense;
    let i := hyo.toMonster;
    [see (s lightningBlade [y, c7ColoredFish.toMonster] [i]) (w 0),
      see (s lightningBlade [y, c7ColoredFish.toMonster] [i]) (w 1), see (s lightningBlade [i] []) (w 0),
      see (s lightningBlade [y, c7ColoredFish.toMonster] [i]) (w 0 ++ z),
      see (s cyclonLaser [g] [d]) (w 0 ++ b ++ a 0 0),
      see (s cyclonLaser [g] [y]) (w 0 ++ b ++ a 0 0), see (s cyclonLaser [y] [d]) (w 0),
      see (s cyclonLaser [y, g] [d]) (w 1 ++ b ++ a 0 0)] =
    [some ([["巨斧袭击者", "彩虹鱼"], ["冰"], ["旋风"], [], [], [], ["闪电之剑"], []], [[8000, 8000], [2500, 1300], [300],
      [1150, 800]]), none, some ([["冰"], [], ["旋风"], [], [], [], ["闪电之剑"], []], [[8000, 8000], [1100], [],
      [1200]]), some ([["巨斧袭击者", "彩虹鱼"], ["冰"], [], [], ["闪电之剑", "旋风"], [], [], []], [[8000, 8000], [1700,
      1800], [800], [1150, 800]]), some ([["超时空战斗机 V形蛇"], [], ["旋风"], [], [], ["巨斧袭击者"], ["旋风镭射"], []], [[8000,
      7650], [1500], [], [800]]), some ([[], ["巨斧袭击者"], ["旋风"], [], ["超时空战斗机 V形蛇", "旋风镭射"], [], [], []], [[7800,
      8000], [], [1700], []]), none, some ([["巨斧袭击者", "超时空战斗机 V形蛇"], [], ["旋风"], [], [], ["巨斧袭击者"], ["旋风镭射"],
      []], [[8000, 8000], [1700, 1500], [], [1150, 800]])] := by decide +kernel

/-! ## 残局 942：大日细丝、大日元件

自己手卡有大日细丝（装备怪兽攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动）、大日元件（装备怪兽向守备表示怪兽攻击时贯穿）和非常食（自己场上别的魔法·陷阱卡任意数量送去墓地，每张回复 1000），
2 张装备卡都只有「大日」怪兽能装备，表侧表示被送去墓地的场合从卡组把 1 张「大日」魔法卡加入手卡。场上有大日充能者（攻 1000，自己的光属性怪兽攻击力上升这张卡装备的装备卡数量 × 300），卡组有大日素材
（攻击力上升 600）。对方盖放着炸裂装甲。

装备 2 张，再用非常食把大日元件送去墓地，换来大日素材：1000 + 600 + 2 × 300，炸裂装甲不能发动。大日元件留着的话只有 1600。 -/

def puzzle942 (lp : Nat) : State :=
  State.setup
    { hand := [vylonFilament, vylonComponent, emergencyProvisions],
      monsters := [vylonCharger.toMonster], deck := [vylonMaterial] }
    { lp, spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle942_line :
    (puzzle942 2200).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 none [1], .pass, .pass, .trigger 0 none,
      .pass, .pass, .choose (some (.deck 0 false)), .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle942_wins : (puzzle942 2200).Wins := by win_search

theorem puzzle942_lp2201 : ¬ (puzzle942 2201).Wins := by no_win_search

/-- 大日元件（贯穿）、大日素材（攻击力上升 600，没有贯穿）、大日断片、大日细丝：只有「大日」怪兽能装备（巨斧袭击者不行）。表侧表示被送去墓地的场合，可以从卡组把 1 张「大日」魔法卡加入手卡（大日充能者、海不行，
也可以不发动），装备的怪兽离开场上时也行，盖放的被破坏不行 -/
theorem puzzle942_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let w := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p;
    let z := [Action.activate 0 (some (.spellTrap .mine 0))] ++ p; let b := [Action.toBattle] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let s := fun (k : Card) (m : List Monster) => State.setup
      { hand := [k, mysticalSpaceTyphoon, offeringsToTheDoomed], monsters := m,
        deck := [vylonMaterial, vylonCharger, umi] } { monsters := [axeRaider.toMonster .defense] };
    let c' := vylonCube.toMonster; let v := vylonCharger.toMonster; let k := vylonComponent;
    [see (s k [v]) (w 0), see (s k [axeRaider.toMonster]) (w 0), see (s k [v]) (w 0 ++ b ++ a 0 0),
      see (s vylonMaterial [v]) (w 0 ++ b ++ a 0 0), see (s k [v]) (w 0 ++ z ++ t 0 ++ c 0),
      see (s k [v]) (w 0 ++ z ++ t 0 ++ c 1), see (s k [v]) (w 0 ++ z ++ t 0 ++ c 2),
      see (s k [v]) (w 0 ++ z ++ [.pass]),
      see (s k [v, c']) (w 0 ++ [.activate 1 (some (.monster .mine 0))] ++ p ++ t 0 ++ c 0),
      see (s k [v]) ([.set 0 []] ++ z ++ t 0), see (s vylonSegment [v]) (w 0 ++ z ++ t 0 ++ c 0),
      see (s vylonFilament [c']) (w 0 ++ z ++ t 0 ++ c 0)] =
    [some ([["大日充能者"], ["巨斧袭击者"], ["旋风", "给死者的供物"], [], [], [], ["大日元件"], [], ["大日素材", "大日充能者", "海"], []],
      [[8000, 8000], [1300], [1700], [1000]]), none, some ([["大日充能者"], [], ["旋风", "给死者的供物"], [], [], ["巨斧袭击者"],
      ["大日元件"], [], ["大日素材", "大日充能者", "海"], []], [[8000, 7850], [1300], [], [1000]]), some ([["大日充能者"], [],
      ["旋风", "给死者的供物"], [], [], ["巨斧袭击者"], ["大日素材"], [], ["大日素材", "大日充能者", "海"], []], [[8000, 8000], [1900], [],
      [1000]]), some ([["大日充能者"], ["巨斧袭击者"], ["给死者的供物", "大日素材"], [], ["大日元件", "旋风"], [], [], [], ["大日充能者", "海"],
      []], [[8000, 8000], [1000], [1700], [1000]]), none, none, some ([["大日充能者"], ["巨斧袭击者"], ["给死者的供物"], [],
      ["大日元件", "旋风"], [], [], [], ["大日素材", "大日充能者", "海"], []], [[8000, 8000], [1000], [1700], [1000]]),
      some ([["大日立方体"], ["巨斧袭击者"], ["旋风", "大日素材"], [], ["大日充能者", "大日元件", "给死者的供物"], [], [], [], ["大日充能者", "海"],
      []], [[8000, 8000], [800], [1700], [800]]), none, some ([["大日充能者"], ["巨斧袭击者"], ["给死者的供物", "大日素材"], [],
      ["大日断片", "旋风"], [], [], [], ["大日充能者", "海"], []], [[8000, 8000], [1000], [1700], [1000]]),
      some ([["大日立方体"], ["巨斧袭击者"], ["给死者的供物", "大日素材"], [], ["大日细丝", "旋风"], [], [], [], ["大日充能者", "海"], []],
      [[8000, 8000], [800], [1700], [800]])] := by decide +kernel

/-- 大日断片：装备怪兽不会成为对方的陷阱·效果怪兽的效果的对象，对方的魔法卡给死者的供物、自己的强制脱出装置照样能选它。大日细丝：装备怪兽攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动
（攻击宣言之后大日细丝用非常食送去墓地也一样）；主要阶段、别的怪兽攻击的时候能发动，换成大日断片也能发动 -/
theorem puzzle942_segment_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let w := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p; let b := [Action.toBattle] ++ p;
    let s := fun (k : Card) (l : List Card) (h : List Card) => State.setup
      { hand := [k, hyo], monsters := [vylonCharger.toMonster, axeRaider.toMonster],
        spellTraps := l.map Card.toSet }
        { hand := h, monsters := [geminiElf.toMonster],
          spellTraps := [compulsoryEvacuationDevice.toSet, offeringsToTheDoomed.toSet] } ;
    let u := [Action.summon 0 [], .pass];
    let q := fun (i j : Nat) => [Action.activateSet i (some (.monster .mine j))]; let k := vylonSegment;
    let f := vylonFilament;
    let d := fun (i : Nat) => [Action.attack i (some 0), .pass];
    let e := [Action.attack 0 (some 0), .activateSet 0 none [0]];
    [see (s k [] []) (w 0 ++ u ++ q 0 0), see (s k [] []) (w 0 ++ u ++ q 0 1 ++ p),
      see (s f [] []) (w 0 ++ u ++ q 0 0 ++ p), see (s k [] []) (w 0 ++ u ++ q 1 0 ++ p),
      see (s k [compulsoryEvacuationDevice] []) (w 0 ++ q 0 0 ++ p),
      see (s f [] []) (w 0 ++ b ++ d 0 ++ q 0 0), see (s f [] []) (w 0 ++ b ++ d 0 ++ q 1 0),
      see (s f [] []) (w 0 ++ b ++ d 1 ++ q 0 0 ++ p), see (s k [] []) (w 0 ++ b ++ d 0 ++ q 1 0 ++ p),
      see (s f [emergencyProvisions] []) (w 0 ++ b ++ e ++ q 0 0),
      see (s k [emergencyProvisions] []) (w 0 ++ b ++ e ++ q 0 0 ++ p)] =
    [none, some ([["大日充能者", "冰"], ["双生精灵"], ["巨斧袭击者"], [], [], ["强制脱出装置"], ["大日断片"], ["给死者的供物"]], [[8000, 8000],
      [1300, 800], [1900], [1000, 1200]]), some ([["巨斧袭击者", "冰"], ["双生精灵"], ["大日充能者"], [], ["大日细丝"], ["强制脱出装置"],
      [], ["给死者的供物"]], [[8000, 8000], [1700, 800], [1900], [1150, 1200]]), some ([["巨斧袭击者", "冰"], ["双生精灵"], [],
      [], ["大日充能者", "大日断片"], ["给死者的供物"], [], ["强制脱出装置"]], [[8000, 8000], [1700, 800], [1900], [1150, 1200]]),
      some ([["巨斧袭击者"], ["双生精灵"], ["冰", "大日充能者"], [], ["大日断片", "强制脱出装置"], [], [], ["强制脱出装置", "给死者的供物"]], [[8000,
      8000], [1700], [1900], [1150]]), none, none, some ([["巨斧袭击者"], ["双生精灵"], ["冰", "大日充能者"], [], ["大日细丝"],
      ["强制脱出装置"], [], ["给死者的供物"]], [[8000, 8000], [1700], [1900], [1150]]), some ([["巨斧袭击者"], ["双生精灵"], ["冰"],
      [], ["大日充能者", "大日断片"], ["给死者的供物"], [], ["强制脱出装置"]], [[8000, 8000], [1700], [1900], [1150]]), none,
      some ([["巨斧袭击者"], ["双生精灵"], ["冰", "大日充能者"], [], ["大日断片", "非常食"], ["强制脱出装置"], [], ["给死者的供物"]], [[9000,
      8000], [1700], [1900], [1150]])] := by decide +kernel

/-! ## 残局 943：念力剑、最强之盾

自己剩 3000 基本分，手卡有念力剑（只有念动力族能装备，自己基本分比对方低的场合，攻击力上升那个数值，最多 2000）、最强之盾（只有战士族能装备，攻击表示的话攻击力上升原本守备力的数值，
守备表示的话守备力上升原本攻击力的数值）和昼夜的大火灾（给与对方 800 伤害），场上有机界骑士 亚伯拉姆（攻 2000，念动力族）和巨斧袭击者（攻 1700，守 1150）。对方场上有冰霜腕龙（攻 2600）。

昼夜的大火灾留到主要阶段 2：基本分差 2050，念力剑上升 2000，1400 + 2850 + 800。先用的话，差距只有 1250。 -/

def puzzle943 (lp : Nat) : State :=
  State.setup
    { lp := 3000, hand := [psychicSword, magnumShield, ookazi],
      monsters := [mekkKnightAvram.toMonster, axeRaider.toMonster] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle943_line :
    (puzzle943 5050).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .toMain2, .activate 0 none, .pass,
      .pass] = true := by decide +kernel

theorem puzzle943_wins : (puzzle943 5050).Wins := by win_search

theorem puzzle943_lp5051 : ¬ (puzzle943 5051).Wins := by no_win_search

/-- 念力剑：只有念动力族能装备，自己（这张卡的控制者）基本分比对方低的场合，攻击力上升那个数值，最多 2000，基本分变了马上跟着变；装备给对方的怪兽也看自己的基本分。最强之盾：只有战士族能装备，
攻击表示的话攻击力上升原本守备力的数值，守备表示的话守备力上升原本攻击力的数值，改变表示形式以后跟着变 -/
theorem puzzle943_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let w := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p;
    let x := fun (j : Nat) => [Action.activate 0 (some (.monster .opp j))] ++ p;
    let s := fun (k : Card) (n o : Nat) (m e : List Monster) => State.setup
      { lp := n, hand := [k, hinotama, ookazi], monsters := m } { lp := o, monsters := e };
    let g := kozmoGoodwitch.toMonster; let y := axeRaider.toMonster; let k := psychicSword; let q := magnumShield;
    let h := [Action.activate 0 none] ++ p;
    [see (s k 3000 4000 [g] []) (w 0), see (s k 1000 8000 [g] []) (w 0), see (s k 4000 3000 [g] []) (w 0),
      see (s k 3000 4000 [g] []) (w 0 ++ h), see (s k 3000 4000 [g] []) (w 0 ++ h ++ h),
      see (s k 3000 4000 [y] [g]) (x 0), see (s k 3000 4000 [y] [g]) (w 0),
      see (s q 8000 8000 [y] []) (w 0), see (s q 8000 8000 [y] []) (w 0 ++ [.changePosition 0]),
      see (s q 8000 8000 [axeRaider.toMonster .defense] []) (w 0), see (s q 8000 8000 [g] []) (w 0)] =
    [some ([["星际仙踪-格琳德尔"], [], ["火球", "昼夜的大火灾"], [], [], [], ["念力剑"], []], [[3000, 4000], [2800], [], [1000]]),
      some ([["星际仙踪-格琳德尔"], [], ["火球", "昼夜的大火灾"], [], [], [], ["念力剑"], []], [[1000, 8000], [3800], [], [1000]]),
      some ([["星际仙踪-格琳德尔"], [], ["火球", "昼夜的大火灾"], [], [], [], ["念力剑"], []], [[4000, 3000], [1800], [], [1000]]),
      some ([["星际仙踪-格琳德尔"], [], ["昼夜的大火灾"], [], ["火球"], [], ["念力剑"], []], [[3000, 3500], [2300], [], [1000]]),
      some ([["星际仙踪-格琳德尔"], [], [], [], ["火球", "昼夜的大火灾"], [], ["念力剑"], []], [[3000, 2700], [1800], [], [1000]]),
      some ([["巨斧袭击者"], ["星际仙踪-格琳德尔"], ["火球", "昼夜的大火灾"], [], [], [], ["念力剑"], []], [[3000, 4000], [1700],
      [2800], [1150]]), none, some ([["巨斧袭击者"], [], ["火球", "昼夜的大火灾"], [], [], [], ["最强之盾"], []], [[8000, 8000],
      [2850], [], [1150]]), some ([["巨斧袭击者"], [], ["火球", "昼夜的大火灾"], [], [], [], ["最强之盾"], []], [[8000, 8000],
      [1700], [], [2850]]), some ([["巨斧袭击者"], [], ["火球", "昼夜的大火灾"], [], [], [], ["最强之盾"], []], [[8000, 8000],
      [1700], [], [2850]]), none] := by decide +kernel

/-! ## 残局 944：达古拉之剑

自己剩 1500 基本分，手卡有达古拉之剑（只有天使族能装备，攻击力上升 500，装备怪兽对对方造成战斗伤害时，自己回复相同数值的基本分）和恶魔之吻（攻击力上升 700），场上有神力女武神（攻 1800，天使族）和注射天使 莉莉
（攻 400；进行战斗的伤害计算时支付 2000 基本分，攻击力只在那次伤害计算时上升 3000）。对方场上有精灵剑士（攻 1400）和恶魔召唤（攻 2500）。

2 张都装备给神力女武神，打倒精灵剑士，回复 1600，基本分 3100，注射天使 莉莉就能支付 2000，打倒恶魔召唤：1600 + 900。恶魔之吻装备给注射天使 莉莉也行，伤害一样多；没有达古拉之剑回复的话，
1500 基本分不够支付。 -/

def puzzle944 (lp : Nat) : State :=
  State.setup
    { lp := 1500, hand := [cestusOfDagla, malevolentNuzzler],
      monsters := [dunamesDarkWitch.toMonster, injectionFairyLily.toMonster] }
    { lp, monsters := [celticGuardian.toMonster, summonedSkull.toMonster] }

theorem puzzle944_line :
    (puzzle944 2500).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 (some 0), .pass, .pass, .quick 1 none [],
      .pass, .pass] = true := by decide +kernel

theorem puzzle944_wins : (puzzle944 2500).Wins := by win_search

theorem puzzle944_lp2501 : ¬ (puzzle944 2501).Wins := by no_win_search

/-- 达古拉之剑：只有天使族能装备，攻击力上升 500，装备怪兽对对方造成战斗伤害时，自己必定回复相同数值的基本分，别的怪兽造成的、装备给对方的怪兽给与自己的都不算。灵灭独钴杵：装备怪兽给与对方战斗伤害时，
可以把对方墓地最多 2 只怪兽除外（强欲之壶不行，3 只不行） -/
theorem puzzle944_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let w := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p;
    let x := fun (j : Nat) => [Action.activate 0 (some (.monster .opp j))] ++ p; let b := [Action.toBattle] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (k : Card) (m e : List Monster) => State.setup
      { hand := [k], monsters := m }
      { monsters := e, grave := [hyo, potOfGreed, darkResonator, umi, geminiElf] };
    let n := dunamesDarkWitch.toMonster; let y := axeRaider.toMonster; let q := celticGuardian.toMonster;
    let k := cestusOfDagla; let o := tokkoshoOfGhostDestroying; let d := [Action.attack 0 none] ++ p ++ p;
    let t := [Action.trigger 0 none] ++ p;
    let g := fun (l : List Nat) => [Action.trigger 0 (some (.graves [] l))];
    [see (s k [n, y] [q]) (w 0 ++ b ++ a 0 0 ++ t), see (s k [n, y] [q]) (w 0 ++ b ++ a 0 0 ++ [.pass]),
      see (s k [n, y] [q]) (w 0 ++ b ++ a 1 0 ++ t), see (s k [n, y] [q]) (w 1),
      see (s k [n] []) (w 0 ++ b ++ d ++ t), see (s k [y] [n]) (x 0 ++ b ++ a 0 0 ++ t),
      see (s o [y] []) (w 0 ++ b ++ d ++ g [0, 2] ++ p), see (s o [y] []) (w 0 ++ b ++ d ++ g [4] ++ p),
      see (s o [y] []) (w 0 ++ b ++ d ++ g [1]), see (s o [y] []) (w 0 ++ b ++ d ++ g [0, 2, 4]),
      see (s o [y] []) (w 0 ++ b ++ d ++ [.pass]), see (s o [y, n] [q]) (w 0 ++ b ++ a 1 0 ++ g [0])] =
    [some ([["神力女武神", "巨斧袭击者"], [], [], [], [], ["冰", "强欲之壶", "暗黑共鸣者", "海", "双生精灵", "精灵剑士"], ["达古拉之剑"], [],
      [], []], [[8900, 7100], [2300, 1700], [], [1050, 1150]]), none, none, none, some ([["神力女武神"], [], [],
      [], [], ["冰", "强欲之壶", "暗黑共鸣者", "海", "双生精灵"], ["达古拉之剑"], [], [], []], [[10300, 5700], [2300], [],
      [1050]]), none, some ([["巨斧袭击者"], [], [], [], [], ["强欲之壶", "海", "双生精灵"], ["灵灭独钴杵"], [], [], ["冰",
      "暗黑共鸣者"]], [[8000, 6300], [1700], [], [1150]]), some ([["巨斧袭击者"], [], [], [], [], ["冰", "强欲之壶", "暗黑共鸣者",
      "海"], ["灵灭独钴杵"], [], [], ["双生精灵"]], [[8000, 6300], [1700], [], [1150]]), none, none, some ([["巨斧袭击者"],
      [], [], [], [], ["冰", "强欲之壶", "暗黑共鸣者", "海", "双生精灵"], ["灵灭独钴杵"], [], [], []], [[8000, 6300], [1700], [],
      [1150]]), none] := by decide +kernel

/-! ## 残局 945：废品坠击、破坏抽卡

自己手卡有废品坠击（装备怪兽战斗破坏怪兽送去墓地时，给与对方破坏怪兽的攻击力一半的伤害）和破坏抽卡（只有机械族能装备，装备怪兽战斗破坏对方怪兽送去墓地时抽 1 张），场上有大木人18（攻 1600，机械族）和双生精灵（攻 1900），
卡组有昼夜的大火灾（给与对方 800 伤害）。对方场上有精灵剑士（攻 1400）和恶魔召唤（攻 2500）。

废品坠击装备给对方的恶魔召唤，双生精灵攻击它、被它破坏，受到伤害的还是对方。大木人18 装备破坏抽卡，打倒精灵剑士，抽到昼夜的大火灾：200 + 950 + 800。 -/

def puzzle945 (lp : Nat) : State :=
  State.setup
    { hand := [junkBarrage, breakDraw], monsters := [inpachi.toMonster, geminiElf.toMonster],
      deck := [ookazi] }
    { lp, monsters := [celticGuardian.toMonster, summonedSkull.toMonster] }

theorem puzzle945_line :
    (puzzle945 1950).isLethal [.activate 0 (some (.monster .opp 1)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .toMain2, .activate 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle945_wins : (puzzle945 1950).Wins := by win_search

theorem puzzle945_lp1951 : ¬ (puzzle945 1951).Wins := by no_win_search

/-- 装备怪兽战斗破坏怪兽送去墓地时：破坏抽卡（只有机械族能装备）抽 1 张卡，要是自己的装备怪兽破坏对方的怪兽；废品坠击给与对方那只怪兽攻击力一半的伤害，装备给对方的怪兽、破坏的是自己的怪兽也行，自己被破坏不行；新宇之力
（只有元素英雄 新宇侠能装备，攻击力上升 800）是攻击力的数值；传说之黑带（只有自己场上的格斗鼠 吱助、武僧战士、武僧大师能装备）是守备力的数值 -/
theorem puzzle945_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let w := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p;
    let x := fun (j : Nat) => [Action.activate 0 (some (.monster .opp j))] ++ p; let b := [Action.toBattle] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (k : Card) (m e : List Monster) => State.setup
      { hand := [k], monsters := m, deck := [umi, hyo, potOfGreed] } { monsters := e, deck := [umi] };
    let i := inpachi.toMonster; let y := axeRaider.toMonster; let q := celticGuardian.toMonster;
    let n := elementalHERONeos.toMonster; let c := chuSkeTheMouseFighter.toMonster; let f := frostosaurus.toMonster;
    let t := [Action.trigger 0 none] ++ p;
    [see (s breakDraw [i, y] [q]) (w 0 ++ b ++ a 0 0 ++ t), see (s breakDraw [i, y] [q]) (w 1),
      see (s breakDraw [i, y] [q]) (w 0 ++ b ++ a 1 0 ++ t),
      see (s breakDraw [y] [cyberDragon.toMonster]) (x 0 ++ b ++ a 0 0 ++ t),
      see (s junkBarrage [y] [q]) (w 0 ++ b ++ a 0 0 ++ t), see (s junkBarrage [y] [f]) (x 0 ++ b ++ a 0 0 ++ t),
      see (s junkBarrage [y] [f]) (w 0 ++ b ++ a 0 0 ++ t),
      see (s neosForce [n] [q]) (w 0 ++ b ++ a 0 0 ++ t), see (s neosForce [y] [q]) (w 0),
      see (s legendaryBlackBelt [c] [hyo.toMonster]) (w 0 ++ b ++ a 0 0 ++ t),
      see (s legendaryBlackBelt [y, c] [hyo.toMonster]) (w 0), see (s legendaryBlackBelt [y] [c]) (x 0),
      see (s legendaryBlackBelt [masterMonk.toMonster] [q]) (w 0 ++ b ++ a 0 0 ++ t)] =
    [some ([["大木人18", "巨斧袭击者"], [], ["海"], [], [], ["精灵剑士"], ["破坏抽卡"], [], ["冰", "强欲之壶"], ["海"]], [[8000, 7800],
      [1600, 1700], [], [1900, 1150]]), none, none, none, some ([["巨斧袭击者"], [], [], [], [], ["精灵剑士"], ["废品坠击"],
      [], ["海", "冰", "强欲之壶"], ["海"]], [[8000, 7000], [1700], [], [1150]]), some ([[], ["冰霜腕龙"], [], [],
      ["巨斧袭击者"], [], ["废品坠击"], [], ["海", "冰", "强欲之壶"], ["海"]], [[7100, 7150], [], [2600], []]), none,
      some ([["元素英雄 新宇侠"], [], [], [], [], ["精灵剑士"], ["新宇之力"], [], ["海", "冰", "强欲之壶"], ["海"]], [[8000, 4700],
      [3300], [], [2000]]), none, some ([["格斗鼠 吱助"], [], [], [], [], ["冰"], ["传说之黑带"], [], ["海", "冰", "强欲之壶"],
      ["海"]], [[8000, 6400], [1200], [], [0]]), none, none, some ([["武僧大师"], [], [], [], [], ["精灵剑士"],
      ["传说之黑带"], [], ["海", "冰", "强欲之壶"], ["海"]], [[8000, 6300], [1900], [], [1000]])] := by decide +kernel

/-! ## 残局 946：恶魔之斧

自己手卡有恶魔之斧（攻击力上升 1000；从场上送去墓地时，把自己场上 1 只怪兽解放，这张卡回到卡组最上面）和旋风，场上有念力王牌机师（攻 1000；怪兽区域的这张卡被解放的场合，把场上 1 张卡破坏）和巨斧袭击者（攻 1700）。
对方场上有冰霜腕龙（攻 2600）。

用旋风把自己的恶魔之斧破坏，作为代价解放念力王牌机师，它的效果把冰霜腕龙破坏，巨斧袭击者直接攻击：1700。恶魔之斧装备给巨斧袭击者去攻击的话只有 100。 -/

def puzzle946 (lp : Nat) : State :=
  State.setup
    { hand := [axeOfDespair, mysticalSpaceTyphoon],
      monsters := [psychicAce.toMonster, axeRaider.toMonster] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle946_line :
    (puzzle946 1700).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .mine 0)), .pass, .pass, .trigger 0 none [0], .pass, .pass,
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle946_wins : (puzzle946 1700).Wins := by win_search

theorem puzzle946_lp1701 : ¬ (puzzle946 1701).Wins := by no_win_search

/-- 从场上送去墓地时回到卡组最上面：独角兽之角（攻击力·守备力上升 700）必定发动；恶魔之吻（攻击力上升 700）、光之角（守备力上升 800）支付 500 基本分才能发动，可以不发动；恶魔之斧
（攻击力上升 1000）把自己场上 1 只怪兽解放，里侧表示的也行，没有怪兽不能发动。蝶之短剑-回音（攻击力上升 300）被破坏送去墓地时可以回到手卡，因为装备的怪兽离开场上而送去墓地不行。盖放的被破坏都不行 -/
theorem puzzle946_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let w := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p;
    let z := [Action.activate 0 (some (.spellTrap .mine 0))] ++ p;
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let s := fun (k : Card) (n : Nat) (m : List Monster) => State.setup
      { lp := n, hand := [k, mysticalSpaceTyphoon, offeringsToTheDoomed], monsters := m, deck := [umi] }
        { monsters := [geminiElf.toMonster] };
    let y := axeRaider.toMonster; let k := malevolentNuzzler; let q := axeOfDespair; let e := butterflyDaggerElma;
    let d := [Action.activate 1 (some (.monster .mine 0))] ++ p;
    let u := fun (l : List Nat) => [Action.trigger 0 none l] ++ p;
    [see (s hornOfTheUnicorn 8000 [y]) (w 0), see (s hornOfTheUnicorn 8000 [y]) (w 0 ++ z ++ t 0),
      see (s hornOfTheUnicorn 8000 [y]) (w 0 ++ z ++ [.pass]), see (s k 8000 [y]) (w 0 ++ z ++ t 0),
      see (s k 8000 [y]) (w 0 ++ z ++ p), see (s k 600 [y]) (w 0 ++ z ++ t 0), see (s k 400 [y]) (w 0 ++ z ++ t 0),
      see (s k 8000 [y]) (w 0 ++ d ++ t 0),
      see (s k 8000 [y]) ([.set 0 []] ++ z ++ t 0), see (s hornOfLight 8000 [y]) (w 0 ++ z ++ t 0),
      see (s q 8000 [y, hyo.toMonster .faceDown]) (w 0 ++ z ++ u [1]),
      see (s q 8000 [y, hyo.toMonster .faceDown]) (w 0 ++ z ++ u [0]),
      see (s q 8000 [y]) (w 0 ++ d ++ [.trigger 0 none [0]]), see (s e 8000 [y]) (w 0 ++ z ++ t 0),
      see (s e 8000 [y]) (w 0 ++ d ++ t 0), see (s e 8000 [y]) ([.set 0 []] ++ z ++ t 0)] =
    [some ([["巨斧袭击者"], ["双生精灵"], ["旋风", "给死者的供物"], [], [], [], ["独角兽之角"], [], ["海"], []], [[8000, 8000], [2400],
      [1900], [1850]]), some ([["巨斧袭击者"], ["双生精灵"], ["给死者的供物"], [], ["旋风"], [], [], [], ["独角兽之角", "海"], []],
      [[8000, 8000], [1700], [1900], [1150]]), none, some ([["巨斧袭击者"], ["双生精灵"], ["给死者的供物"], [], ["旋风"], [], [],
      [], ["恶魔之吻", "海"], []], [[7500, 8000], [1700], [1900], [1150]]), some ([["巨斧袭击者"], ["双生精灵"], ["给死者的供物"],
      [], ["恶魔之吻", "旋风"], [], [], [], ["海"], []], [[8000, 8000], [1700], [1900], [1150]]), some ([["巨斧袭击者"],
      ["双生精灵"], ["给死者的供物"], [], ["旋风"], [], [], [], ["恶魔之吻", "海"], []], [[100, 8000], [1700], [1900], [1150]]),
      none, some ([[], ["双生精灵"], ["旋风"], [], ["巨斧袭击者", "给死者的供物"], [], [], [], ["恶魔之吻", "海"], []], [[7500, 8000],
      [], [1900], []]), none, some ([["巨斧袭击者"], ["双生精灵"], ["给死者的供物"], [], ["旋风"], [], [], [], ["光之角", "海"], []],
      [[7500, 8000], [1700], [1900], [1150]]), some ([["巨斧袭击者"], ["双生精灵"], ["给死者的供物"], [], ["旋风", "冰"], [], [],
      [], ["恶魔之斧", "海"], []], [[8000, 8000], [1700], [1900], [1150]]), some ([["冰"], ["双生精灵"], ["给死者的供物"], [],
      ["旋风", "巨斧袭击者"], [], [], [], ["恶魔之斧", "海"], []], [[8000, 8000], [800], [1900], [1200]]), none,
      some ([["巨斧袭击者"], ["双生精灵"], ["给死者的供物", "蝶之短剑-回音"], [], ["旋风"], [], [], [], ["海"], []], [[8000, 8000],
      [1700], [1900], [1150]]), none, none] := by decide +kernel

/-- 未界域的天蛾人（密码 52350806）的替身：装备未界域捕缚作战的怪兽。

导入不了（对方随机选要丢弃的手卡），这里只写卡名和数值。 -/
def dangerMothman : Card :=
  { name := "未界域的天蛾人",
    kind := .monster { level := 4, atk := 1800, dfn := 400, race := .insect, attr := .dark },
    series := ["Danger!"] }

/-- 甲虫装机 蝗虫（密码 52601736）的替身：甲虫装机的魔剑 虫装王剑的装备对象和加入手卡的卡。

导入不了（把手卡、墓地的怪兽当作装备卡给自己装备），这里只写卡名和数值。 -/
def inzektorHopper : Card :=
  { name := "甲虫装机 蝗虫",
    kind := .monster { level := 4, atk := 1700, dfn := 1400, race := .insect, attr := .dark },
    series := ["Inzektor"] }

/-! ## 残局 947：星际仙踪-光线剑

自己剩 400 基本分，手卡有星际仙踪-光线剑（只有念动力族「星际仙踪」怪兽能装备，攻击力·守备力上升 500，同 1 次的战斗阶段中最多 2 次可以向怪兽攻击，贯穿；从场上送去墓地的场合，支付 800 基本分，
墓地的这张卡加入手卡）和非常食（自己场上别的魔法·陷阱卡任意数量送去墓地，每张回复 1000），场上有星际仙踪-格琳德尔（攻 1800；1 回合 1 次，支付 500 基本分，
对方场上 1 只表侧表示怪兽变成里侧守备表示）和巨斧袭击者（攻 1700）。对方场上有守备表示的精灵剑士（守 1200）和攻击表示的蓝宝石龙（攻 1900，守 1600）。

光线剑先装备，用非常食送去墓地，回复 1000，支付 800 拿回来再装备，还剩 600，再支付 500 把蓝宝石龙变成里侧守备表示：1100 + 700 + 1700。 -/

def puzzle947 (lp : Nat) : State :=
  State.setup
    { lp := 400, hand := [kozmoLightsword, emergencyProvisions],
      monsters := [kozmoGoodwitch.toMonster, axeRaider.toMonster] }
    { lp, monsters := [celticGuardian.toMonster .defense, lusterDragon.toMonster] }

theorem puzzle947_line :
    (puzzle947 3500).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 none [0], .pass,
      .pass, .trigger 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .ignite 0 [] (some (.monster .opp 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle947_wins : (puzzle947 3500).Wins := by win_search

theorem puzzle947_lp3501 : ¬ (puzzle947 3501).Wins := by no_win_search

/-- 极星宝 德罗普尼尔：只有「极神」「极星」怪兽能装备，攻击力上升 800，表侧表示被卡的效果破坏的场合把 1 张「极星宝」卡加入手卡（陷阱卡、同名卡也行，海不行），装备的怪兽离开场上时不行。星际仙踪-光线剑：
只有念动力族「星际仙踪」怪兽能装备，向怪兽最多攻击 2 次（第 2 次不能直接攻击），从场上送去墓地的场合支付 800 基本分加入手卡。未界域捕缚作战：只有「未界域」怪兽能装备，攻击力·守备力上升 800，不会被效果破坏，
向怪兽最多攻击 2 次 -/
theorem puzzle947_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let w := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p;
    let z := [Action.activate 0 (some (.spellTrap .mine 0))] ++ p; let b := [Action.toBattle] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let s := fun (k : Card) (n : Nat) (m e : List Monster) =>
      State.setup { lp := n, hand := [k, mysticalSpaceTyphoon, offeringsToTheDoomed], monsters := m,
                    deck := [nordicRelicMegingjord, umi, k] } { monsters := e };
    let n := svartalfOfTheNordicAlfar.toMonster; let g := kozmoGoodwitch.toMonster; let i := hyo.toMonster;
    let l := axeRaider.toMonster .defense; let o := dangerMothman.toMonster; let k := nordicRelicDraupnir;
    let q := kozmoLightsword; let r := dangerFeetsOfStrength;
    let d := [Action.activate 1 (some (.monster .mine 0))] ++ p;
    [see (s k 8000 [n] []) (w 0 ++ z ++ t 0 ++ c 0), see (s k 8000 [n] []) (w 0 ++ z ++ t 0 ++ c 1),
      see (s k 8000 [n] []) (w 0 ++ z ++ t 0 ++ c 2), see (s k 8000 [n] []) (w 0 ++ d ++ t 0),
      see (s k 8000 [special odinFatherOfTheAesir.toMonster .extra] []) (w 0), see (s k 8000 [g] []) (w 0),
      see (s k 8000 [n] []) ([.set 0 []] ++ z ++ t 0),
      see (s q 8000 [g] [i, l]) (w 0 ++ b ++ a 0 0 ++ a 0 0),
      see (s q 8000 [g] [i]) (w 0 ++ b ++ a 0 0 ++ [.attack 0 none]),
      see (s q 8000 [chosenByTheWorldChalice.toMonster] []) (w 0), see (s q 8000 [kozmoSliprider.toMonster] []) (w 0),
      see (s q 8000 [g] []) (w 0 ++ z ++ t 0), see (s q 700 [g] []) (w 0 ++ z ++ t 0),
      see (s q 900 [g] []) (w 0 ++ d ++ t 0),
      see (s r 8000 [o] [i, i]) (w 0 ++ b ++ a 0 0 ++ a 0 0),
      see (s r 8000 [o] [i]) (w 0 ++ b ++ a 0 0 ++ [.attack 0 none]), see (s r 8000 [o] []) (w 0 ++ d),
      see (s r 8000 [g] []) (w 0)] =
    [some ([["极星灵 暗精灵"], [], ["给死者的供物", "极星宝 梅金吉奥德"], [], ["极星宝 德罗普尼尔", "旋风"], [], [], [], ["海", "极星宝 德罗普尼尔"],
      []], [[8000, 8000], [1400], [], [1600]]), none, some ([["极星灵 暗精灵"], [], ["给死者的供物", "极星宝 德罗普尼尔"], [],
      ["极星宝 德罗普尼尔", "旋风"], [], [], [], ["极星宝 梅金吉奥德", "海"], []], [[8000, 8000], [1400], [], [1600]]), none,
      some ([["极神圣帝 奥丁"], [], ["旋风", "给死者的供物"], [], [], [], ["极星宝 德罗普尼尔"], [], ["极星宝 梅金吉奥德", "海", "极星宝 德罗普尼尔"],
      []], [[8000, 8000], [4800], [], [3500]]), none, none, some ([["星际仙踪-格琳德尔"], [], ["旋风", "给死者的供物"], [], [],
      ["冰", "巨斧袭击者"], ["星际仙踪-光线剑"], [], ["极星宝 梅金吉奥德", "海", "星际仙踪-光线剑"], []], [[8000, 5350], [2300], [],
      [1500]]), none, none, none, some ([["星际仙踪-格琳德尔"], [], ["给死者的供物", "星际仙踪-光线剑"], [], ["旋风"], [], [], [],
      ["极星宝 梅金吉奥德", "海", "星际仙踪-光线剑"], []], [[7200, 8000], [1800], [], [1000]]), none, some ([[], [], ["旋风",
      "星际仙踪-光线剑"], [], ["星际仙踪-格琳德尔", "给死者的供物"], [], [], [], ["极星宝 梅金吉奥德", "海", "星际仙踪-光线剑"], []], [[100, 8000],
      [], [], []]), some ([["未界域的天蛾人"], [], ["旋风", "给死者的供物"], [], [], ["冰", "冰"], ["未界域捕缚作战"], [], ["极星宝 梅金吉奥德",
      "海", "未界域捕缚作战"], []], [[8000, 4400], [2600], [], [1200]]), none, some ([["未界域的天蛾人"], [], ["旋风"], [],
      ["给死者的供物"], [], ["未界域捕缚作战"], [], ["极星宝 梅金吉奥德", "海", "未界域捕缚作战"], []], [[8000, 8000], [2600], [], [1200]]),
      none] := by decide +kernel

/-- 甲虫装机的魔剑 虫装王剑：只有「甲虫装机」怪兽能装备，攻击力·守备力上升 800；表侧表示被送去墓地时，必定把自己墓地 1 只「甲虫装机」怪兽加入手卡（冰不行），装备的怪兽一起被破坏的话也能选它，盖放的被破坏不行 -/
theorem puzzle947_inzektor_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let w := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p;
    let z := [Action.activate 0 (some (.spellTrap .mine 0))] ++ p;
    let s := fun (m : List Monster) (g : List Card) => State.setup
      { hand := [inzektorSwordZektkaliber, mysticalSpaceTyphoon, offeringsToTheDoomed], monsters := m,
        grave := g }
        { monsters := [axeRaider.toMonster] };
    let k := inzektorHopper; let y := axeRaider.toMonster;
    let g := fun (i : Nat) => [Action.trigger 0 (some (.grave .mine i))];
    let d := [Action.activate 1 (some (.monster .mine 0))] ++ p;
    [see (s [k.toMonster] []) (w 0), see (s [y] []) (w 0), see (s [k.toMonster] [k, hyo]) (w 0 ++ z ++ g 0 ++ p),
      see (s [k.toMonster] [k, hyo]) (w 0 ++ z ++ g 1), see (s [k.toMonster] [k, hyo]) (w 0 ++ z ++ [.pass]),
      see (s [k.toMonster] []) (w 0 ++ d ++ g 0 ++ p), see (s [k.toMonster] [k]) ([.set 0 []] ++ z ++ g 0)] =
    [some ([["甲虫装机 蝗虫"], ["巨斧袭击者"], ["旋风", "给死者的供物"], [], [], [], ["甲虫装机的魔剑 虫装王剑"], []], [[8000, 8000],
      [2500], [1700], [2200]]), none, some ([["甲虫装机 蝗虫"], ["巨斧袭击者"], ["给死者的供物", "甲虫装机 蝗虫"], [], ["冰",
      "甲虫装机的魔剑 虫装王剑", "旋风"], [], [], []], [[8000, 8000], [1700], [1700], [1400]]), none, none, some ([[],
      ["巨斧袭击者"], ["旋风", "甲虫装机 蝗虫"], [], ["甲虫装机的魔剑 虫装王剑", "给死者的供物"], [], [], []], [[8000, 8000], [], [1700],
      []]), none] := by decide +kernel

/-! ## 残局 948：盾牌猛击

自己只剩 100 基本分，手卡有盾牌猛击（只有通常召唤的怪兽能装备，攻击力上升 1000，装备怪兽的战斗发生的对自己的战斗伤害变成 0），场上有异次元的女战士（攻 1500；和对方怪兽进行战斗的伤害计算后，
可以把那些进行战斗的怪兽除外）、蓝宝石龙（攻 1900）和巨斧袭击者（攻 1700）。对方场上有古代的机械巨人（攻 3000）和精灵剑士（攻 1400）。

异次元的女战士装备盾牌猛击，向古代的机械巨人攻击，自己不受伤害，2 只都除外；剩下的 2 只，1 只打倒精灵剑士，1 只直接攻击：500 + 1700。 -/

def puzzle948 (lp : Nat) : State :=
  State.setup
    { lp := 100, hand := [bashingShield],
      monsters := [dDWarriorLady.toMonster, lusterDragon.toMonster, axeRaider.toMonster] }
    { lp, monsters := [ancientGearGolem.toMonster, celticGuardian.toMonster] }

theorem puzzle948_line :
    (puzzle948 2200).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle948_wins : (puzzle948 2200).Wins := by win_search

theorem puzzle948_lp2201 : ¬ (puzzle948 2201).Wins := by no_win_search

/-- 盾牌猛击：只有通常召唤的怪兽能装备（死者苏生特殊召唤的不行），攻击力上升 1000，装备怪兽的战斗发生的对自己的战斗伤害变成 0，对方照样受伤害；被破坏的异次元的女战士还是能把双方除外。龙盾甲：只有龙族能装备，
不会被战斗·效果破坏，装备怪兽的战斗发生的对双方的战斗伤害都变成 0，直接攻击也一样 -/
theorem puzzle948_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let w := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p; let b := [Action.toBattle] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (k : Card) (h : List Card) (m e : List Monster) => State.setup
      { hand := k :: h, monsters := m, grave := [axeRaider] } { monsters := e };
    let k := bashingShield; let q := dragonShield; let y := axeRaider.toMonster; let g := ancientGearGolem.toMonster;
    let n := lusterDragon.toMonster; let i := hyo.toMonster;
    let d := [Action.activate 0 (some (.monster .mine 0))] ++ p;
    [see (s k [hyo] [] []) ([.summon 1 []] ++ p ++ w 0),
      see (s k [monsterReborn] [] []) ([.activate 1 (some (.grave .mine 0))] ++ p ++ w 0),
      see (s k [hyo] [] [g]) ([.summon 1 []] ++ p ++ w 0 ++ b ++ a 0 0),
      see (s k [hyo] [] [i]) ([.summon 1 []] ++ p ++ w 0 ++ b ++ a 0 0),
      see (s k [dDWarriorLady] [] [g]) ([.summon 1 []] ++ p ++ w 0 ++ b ++ a 0 0 ++ [.trigger 0 none] ++ p),
      see (s q [] [n] [g]) (w 0 ++ b ++ a 0 0), see (s q [] [n] [i]) (w 0 ++ b ++ a 0 0),
      see (s q [] [n] []) (w 0 ++ b ++ [.attack 0 none] ++ p ++ p),
      see (s q [offeringsToTheDoomed] [n] []) (w 0 ++ d), see (s q [] [y] []) (w 0)] =
    [some ([["冰"], [], [], [], ["巨斧袭击者"], [], ["盾牌猛击"], []], [[8000, 8000], [1800], [], [1200]]), none,
      some ([[], ["古代的机械巨人"], [], [], ["巨斧袭击者", "冰", "盾牌猛击"], [], [], []], [[8000, 8000], [], [3000], []]),
      some ([["冰"], [], [], [], ["巨斧袭击者"], ["冰"], ["盾牌猛击"], []], [[8000, 7000], [1800], [], [1200]]), some ([[],
      [], [], [], ["巨斧袭击者", "盾牌猛击"], [], [], []], [[8000, 8000], [], [], []]), some ([["蓝宝石龙"], ["古代的机械巨人"], [],
      [], ["巨斧袭击者"], [], ["龙盾甲"], []], [[8000, 8000], [1900], [3000], [1600]]), some ([["蓝宝石龙"], [], [], [],
      ["巨斧袭击者"], ["冰"], ["龙盾甲"], []], [[8000, 8000], [1900], [], [1600]]), some ([["蓝宝石龙"], [], [], [],
      ["巨斧袭击者"], [], ["龙盾甲"], []], [[8000, 8000], [1900], [], [1600]]), some ([["蓝宝石龙"], [], [], [], ["巨斧袭击者",
      "给死者的供物"], [], ["龙盾甲"], []], [[8000, 8000], [1900], [], [1600]]), none] := by decide +kernel

/-! ## 残局 949：自律行动装置、爆炎穿击、战线复活的代偿

自己剩 3000 基本分，手卡有自律行动装置（支付 1500 基本分，对方墓地 1 只怪兽在自己场上特殊召唤，把这张卡装备）、爆炎穿击（攻击力上升 400，贯穿）和战线复活的代偿（自己场上 1 只通常怪兽送去墓地，
双方的墓地 1 只怪兽在自己场上特殊召唤，把这张卡装备），场上有冰（攻 800，通常怪兽）。对方场上有守备表示的牛头人（守 1000），墓地有冰霜腕龙（攻 2600）和恶魔召唤（攻 2500）。

对方墓地的 2 只都特殊召唤，1 只装备爆炎穿击打倒牛头人，1 只直接攻击：2600 + 400 − 1000 + 2500。 -/

def puzzle949 (lp : Nat) : State :=
  State.setup
    { lp := 3000, hand := [autonomousActionUnit, bigBangShot, symbolsOfDuty], monsters := [hyo.toMonster] }
    { lp, monsters := [battleOx.toMonster .defense], grave := [frostosaurus, summonedSkull] }

theorem puzzle949_line :
    (puzzle949 4500).isLethal [.activate 0 (some (.grave .opp 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .activate 0 (some (.grave .opp 0)) [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle949_wins : (puzzle949 4500).Wins := by win_search

theorem puzzle949_lp4501 : ¬ (puzzle949 4501).Wins := by no_win_search

/-- 爆炎穿击：攻击力上升 400，贯穿；从场上离开时装备怪兽除外，装备怪兽先离开的话什么都没有。自律行动装置：支付 1500 基本分，对方墓地 1 只怪兽在自己场上特殊召唤（自己墓地的不行，1400 基本分不行），
离开场上时那只怪兽破坏，回到原来持有者的墓地。巨石阵：自己墓地 1 只攻击力 0 的怪兽特殊召唤（冰、对方墓地的都不行），1 回合只能发动 1 张 -/
theorem puzzle949_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let w := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p;
    let z := [Action.activate 0 (some (.spellTrap .mine 0))] ++ p; let b := [Action.toBattle] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (h : List Card) (n : Nat) (m e : List Monster) (g o : List Card) => State.setup
      { lp := n, hand := h, monsters := m, grave := g } { monsters := e, grave := o };
    let k := bigBangShot; let q := mysticalSpaceTyphoon; let y := axeRaider.toMonster;
    let i := celticGuardian.toMonster .defense; let u := autonomousActionUnit; let v := stonehenge;
    let m := fun (j : Nat) => [Action.activate 0 (some (.grave .mine j))];
    let o := fun (j : Nat) => [Action.activate 0 (some (.grave .opp j))];
    [see (s [k] 8000 [y] [i] [] []) (w 0 ++ b ++ a 0 0), see (s [k, q] 8000 [y] [] [] []) (w 0 ++ z),
      see (s [k, offeringsToTheDoomed] 8000 [y] [] [] []) (w 0 ++ w 0),
      see (s [u] 8000 [] [] [hyo] [frostosaurus]) (o 0 ++ p), see (s [u] 8000 [] [] [hyo] [frostosaurus]) (m 0),
      see (s [u] 1400 [] [] [] [frostosaurus]) (o 0), see (s [u] 1600 [] [] [] [frostosaurus]) (o 0 ++ p),
      see (s [u, q] 8000 [] [] [] [frostosaurus]) (o 0 ++ p ++ z),
      see (s [v] 8000 [] [] [dollMonsterMissMadchen, hyo] [dollMonsterMissMadchen]) (m 0 ++ p),
      see (s [v] 8000 [] [] [dollMonsterMissMadchen, hyo] [dollMonsterMissMadchen]) (m 1),
      see (s [v] 8000 [] [] [dollMonsterMissMadchen, hyo] [dollMonsterMissMadchen]) (o 0),
      see (s [v, q] 8000 [] [] [dollMonsterMissMadchen] []) (m 0 ++ p ++ z),
      see (s [v, v] 8000 [] [] [dollMonsterMissMadchen, dollMonsterMissMadchen] []) (m 0 ++ p ++ m 0)] =
    [some ([["巨斧袭击者"], [], [], [], [], ["精灵剑士"], ["爆炎穿击"], [], [], []], [[8000, 7100], [2100], [], [1150]]),
      some ([[], [], [], [], ["爆炎穿击", "旋风"], [], [], [], ["巨斧袭击者"], []], [[8000, 8000], [], [], []]), some ([[],
      [], [], [], ["巨斧袭击者", "爆炎穿击", "给死者的供物"], [], [], [], [], []], [[8000, 8000], [], [], []]),
      some ([["冰霜腕龙"], [], [], [], ["冰"], [], ["自律行动装置"], [], [], []], [[6500, 8000], [2600], [], [1700]]),
      none, none, some ([["冰霜腕龙"], [], [], [], [], [], ["自律行动装置"], [], [], []], [[100, 8000], [2600], [],
      [1700]]), some ([[], [], [], [], ["自律行动装置", "旋风"], ["冰霜腕龙"], [], [], [], []], [[6500, 8000], [], [], []]),
      some ([["人偶怪兽 小姑娘"], [], [], [], ["冰"], ["人偶怪兽 小姑娘"], ["巨石阵"], [], [], []], [[8000, 8000], [0], [], [0]]),
      none, none, some ([[], [], [], [], ["巨石阵", "人偶怪兽 小姑娘", "旋风"], [], [], [], [], []], [[8000, 8000], [], [],
      []]), none] := by decide +kernel

/-- 战线复活的代偿：自己场上 1 只表侧表示的通常怪兽送去墓地（里侧表示的、效果怪兽加农炮兵都不行），自己或者对方的墓地 1 只怪兽在自己场上特殊召唤，刚送去墓地的那只也行，海不行；离开场上时装备怪兽破坏 -/
theorem puzzle949_duty_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let z := [Action.activate 0 (some (.spellTrap .mine 0))] ++ p;
    let s := fun (m : List Monster) (g o : List Card) => State.setup
      { hand := [symbolsOfDuty, mysticalSpaceTyphoon], monsters := m, grave := g } { grave := o };
    let y := axeRaider.toMonster;
    let m := fun (j : Nat) (l : List Nat) => [Action.activate 0 (some (.grave .mine j)) l];
    let o := fun (j : Nat) (l : List Nat) => [Action.activate 0 (some (.grave .opp j)) l];
    [see (s [y] [] [frostosaurus]) (o 0 [0] ++ p), see (s [y] [summonedSkull] []) (m 0 [0] ++ p),
      see (s [y] [summonedSkull] []) (m 1 [0] ++ p), see (s [y] [] [frostosaurus]) (o 0 [0] ++ p ++ z),
      see (s [axeRaider.toMonster .faceDown] [summonedSkull] []) (m 0 [0]),
      see (s [cannonSoldier.toMonster] [summonedSkull] []) (m 0 [0]),
      see (s [cannonSoldier.toMonster, y] [summonedSkull] []) (m 0 [1] ++ p), see (s [y] [umi] []) (m 0 [0])] =
    [some ([["冰霜腕龙"], [], ["旋风"], [], ["巨斧袭击者"], [], ["战线复活的代偿"], []], [[8000, 8000], [2600], [], [1700]]),
      some ([["恶魔召唤"], [], ["旋风"], [], ["巨斧袭击者"], [], ["战线复活的代偿"], []], [[8000, 8000], [2500], [], [1200]]),
      some ([["巨斧袭击者"], [], ["旋风"], [], ["恶魔召唤"], [], ["战线复活的代偿"], []], [[8000, 8000], [1700], [], [1150]]),
      some ([[], [], [], [], ["巨斧袭击者", "战线复活的代偿", "旋风"], ["冰霜腕龙"], [], []], [[8000, 8000], [], [], []]), none,
      none, some ([["加农炮兵", "恶魔召唤"], [], ["旋风"], [], ["巨斧袭击者"], [], ["战线复活的代偿"], []], [[8000, 8000], [1400,
      2500], [], [1300, 1200]]), none] := by decide +kernel

/-- 变形斗士·收录机（密码 92720564）的替身：变形斗士·修复装置的代价和特殊召唤的对象。

导入不了（效果随攻击表示、守备表示变化），这里只写卡名和数值。 -/
def morphtronicBoomboxen : Card :=
  { name := "变形斗士·收录机",
    kind := .monster { level := 4, atk := 1200, dfn := 400, race := .machine, attr := .earth },
    series := ["Morphtronic"] }

/-! ## 残局 950：捕食嫁接、秘旋谍装备-大红跑车

自己手卡有捕食嫁接（自己墓地 1 只「捕食植物」怪兽特殊召唤，把这张卡装备）和秘旋谍装备-大红跑车（自己墓地 1 只「秘旋谍」怪兽特殊召唤，把这张卡装备），场上有巨斧袭击者（攻 1700），墓地有捕食植物 冬虫夏草
（攻 0）和秘旋谍-天才（攻 500），额外卡组有电影之骑士 盖亚剑士（攻 2600，素材是怪兽 2 只以上，连接 3）和LAN喙嘴龙（攻 1200，素材是怪兽 2 只）。对方场上有牛头人（攻 1700）。

特殊召唤的 2 只作为连接素材，连接召唤LAN喙嘴龙；巨斧袭击者和牛头人同归于尽，LAN喙嘴龙直接攻击：1200。3 只都用掉、连接召唤电影之骑士 盖亚剑士的话只有 900。 -/

def puzzle950 (lp : Nat) : State :=
  State.setup
    { hand := [predapruning, sPYRALGEARBigRed], monsters := [axeRaider.toMonster],
      grave := [predaplantCordyceps, sPYRALQuikFix], extra := [gaiaSaberTheLightningShadow, lANphorhynchus] }
    { lp, monsters := [battleOx.toMonster] }

theorem puzzle950_line :
    (puzzle950 1200).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .pass, .pass, .pass,
      .extraSummon 1 [1, 2] false (.emz false), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle950_wins : (puzzle950 1200).Wins := by win_search

theorem puzzle950_lp1201 : ¬ (puzzle950 1201).Wins := by no_win_search

/-- 变形斗士·修复装置：手卡 1 只「变形斗士」怪兽送去墓地（冰不行），自己墓地 1 只「变形斗士」怪兽特殊召唤，刚送去墓地的那只也行，但是手卡只有 1 只、墓地原来没有的话不能发动；装备怪兽不能改变表示形式。捕食嫁接：
自己墓地 1 只「捕食植物」怪兽特殊召唤（冰不行），能改变表示形式。这 2 张离开场上时那只怪兽破坏。秘旋谍装备-大红跑车：自己墓地 1 只「秘旋谍」怪兽特殊召唤，不会被战斗破坏，离开场上时怪兽留着，1 回合只能发动 1 张 -/
theorem puzzle950_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.defsOf .mine, t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let z := [Action.activate 0 (some (.spellTrap .mine 0))] ++ p;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p; let b := [Action.toBattle] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (h g dk : List Card) (e : List Monster) => State.setup
      { hand := h, grave := g, deck := dk } { monsters := e };
    let k := morphtronicRepairUnit; let m := morphtronicBoomboxen; let q := mysticalSpaceTyphoon;
    let r := predapruning; let v := sPYRALGEARBigRed; let x := sPYRALQuikFix;
    let g := fun (j : Nat) (l : List Nat) => [Action.activate 0 (some (.grave .mine j)) l];
    let y := summonedSkull.toMonster;
    let f := fun (a b : Card) => State.setup
      { monsters := [special b.toMonster .grave], spellTraps := [{ a.toFaceUp with attached := some 0 }] }
        { monsters := [y] };
    [see (s [k, m] [m] [] []) (g 0 [0] ++ p), see (s [k, m] [m] [] []) (g 1 [0] ++ p),
      see (s [k, m] [] [] []) (g 0 [0] ++ p), see (s [k, hyo] [m] [] []) (g 0 [0]),
      see (s [k, m] [hyo] [] []) (g 0 [0]), see (f k m) [.changePosition 0],
      see (f r predaplantCordyceps) [.changePosition 0], see (s [k, m, q] [m] [] []) (g 0 [0] ++ p ++ z),
      see (s [r] [predaplantCordyceps, hyo] [] []) (g 0 [] ++ p),
      see (s [r] [predaplantCordyceps, hyo] [] []) (g 1 []),
      see (s [r, q] [predaplantCordyceps] [] []) (g 0 [] ++ p ++ z), see (s [v] [x] [] []) (g 0 [] ++ p),
      see (s [v] [x, hyo] [v] [y]) (g 0 [] ++ p ++ t 0 ++ c 0 ++ b ++ a 0 0),
      see (s [v, q] [x] [] []) (g 0 [] ++ p ++ [.pass] ++ p ++ z), see (s [v] [hyo] [] []) (g 0 []),
      see (s [v, v] [x, x] [] []) (g 0 [] ++ p ++ [.pass] ++ p ++ g 0 [])] =
    [some ([["变形斗士·收录机"], [], [], [], ["变形斗士·收录机"], [], ["变形斗士·修复装置"], []], [[8000, 8000], [1200], [], [400],
      [1]]), some ([["变形斗士·收录机"], [], [], [], ["变形斗士·收录机"], [], ["变形斗士·修复装置"], []], [[8000, 8000], [1200], [],
      [400], [1]]), none, none, none, none, some ([["捕食植物 冬虫夏草"], ["恶魔召唤"], [], [], [], [], ["捕食嫁接"], []],
      [[8000, 8000], [0], [2500], [0], [0]]), some ([[], [], [], [], ["变形斗士·收录机", "变形斗士·修复装置", "变形斗士·收录机",
      "旋风"], [], [], []], [[8000, 8000], [], [], [], []]), some ([["捕食植物 冬虫夏草"], [], [], [], ["冰"], [],
      ["捕食嫁接"], []], [[8000, 8000], [0], [], [0], [1]]), none, some ([[], [], [], [], ["捕食嫁接", "捕食植物 冬虫夏草",
      "旋风"], [], [], []], [[8000, 8000], [], [], [], []]), some ([["秘旋谍-天才"], [], [], [], [], [],
      ["秘旋谍装备-大红跑车"], []], [[8000, 8000], [500], [], [400], [1]]), some ([["秘旋谍-天才"], ["恶魔召唤"], ["秘旋谍装备-大红跑车"],
      [], ["冰"], [], ["秘旋谍装备-大红跑车"], []], [[6000, 8000], [500], [2500], [400], [1]]), some ([["秘旋谍-天才"], [], [],
      [], ["秘旋谍装备-大红跑车", "旋风"], [], [], []], [[8000, 8000], [500], [], [400], [1]]), none, none] := by decide +kernel

end YuGiOh.Puzzles
