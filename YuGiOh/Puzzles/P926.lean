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

end YuGiOh.Puzzles
