import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 851～875

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-- 无垢者 米底乌斯（密码 97556336）的替身：自己场上有它的话才能发动开辟的预幻视。

导入不了（把手卡·场上的怪兽洗回卡组从墓地特殊召唤），这里只写卡名和数值。 -/
def mediusThePure : Card :=
  { name := "无垢者 米底乌斯",
    kind := .monster { level := 4, atk := 1800, dfn := 1800, race := .fairy, attr := .dark },
    series := ["Medius"] }

/-! ## 残局 851：自然调整

自己手卡有自然调整（自己场上 1 只 4 星以下的通常怪兽当作调整使用），场上有巨斧袭击者（攻 1700，4 星，战士族）和双生精灵（攻 1900，4 星），额外卡组有红莲魔龙（攻 3000，8 星）和巨人斗士（攻 2800，8 星；
双方墓地每有 1 只战士族怪兽上升 100；被战斗破坏送去墓地时，特殊召唤墓地 1 只战士族怪兽，自己也可以）。对方场上有宇宙女王（攻 2900）。

红莲魔龙攻击只有 100 点伤害。巨人斗士的素材里有巨斧袭击者，攻击力正好是 2900，和宇宙女王同归于尽，把自己特殊召唤以后再直接攻击：2900。 -/

def puzzle851 (lp : Nat) : State :=
  State.setup
    { hand := [naturalTune], monsters := [axeRaider.toMonster, geminiElf.toMonster],
      extra := [redDragonArchfiend, colossalFighter] }
    { lp, monsters := [cosmoQueen.toMonster] }

theorem puzzle851_line :
    (puzzle851 2900).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .extraSummon 1 [0, 1] false,
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.grave .mine 3)), .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle851_wins : (puzzle851 2900).Wins := by win_search

theorem puzzle851_lp2901 : ¬ (puzzle851 2901).Wins := by no_win_search

/-- 自然调整：自己场上 1 只 4 星以下的通常怪兽当作调整使用，效果怪兽、5 星以上的怪兽、已经是调整的怪兽都不行。只有非调整怪兽的话不能同调召唤，两只都当作调整也不行；变成里侧表示的话就不再当作调整。电光调整：
自己场上 1 只 4 星的光属性怪兽当作调整使用，其他属性的不行 -/
theorem puzzle851_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.tuner then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let n := naturalTune; let k := battleOx.toMonster; let g := geminiElf.toMonster; let y := apeFighter.toMonster;
    let w := dunamesDarkWitch.toMonster;
    let s := fun (h : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, extra := [redDragonArchfiend], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let a := fun i => [Action.activate 0 (m i)] ++ p; let e := Action.extraSummon 0 [0, 1] false .main;
    [see (s [n] [k, y]) (a 0), see (s [n] [k, y]) (a 0 ++ [e] ++ p), see (s [n] [k, y]) [e], see (s [n] [k, y]) (a 1),
      see (s [n, n] [k, g]) (a 0 ++ a 0),
      see (s [n, n] [k, g]) (a 0 ++ a 1 ++ [e]), see (s [n] [hyozanryu.toMonster, k]) (a 0),
      see (s [n, bookOfMoon] [k, y]) (a 0 ++ a 0 ++ [e]),
      see (s [lightwaveTuning] [w, k]) (a 0 ++ [e] ++ p), see (s [lightwaveTuning] [w, k]) (a 1)] =
    [some ([["牛头人", "战士猿"], ["巨斧袭击者"], ["自然调整"], []], [[8000, 8000], [1700, 1900], [1700], [1, 0]]),
      some ([["红莲魔龙"], ["巨斧袭击者"], ["自然调整", "牛头人", "战士猿"], []], [[8000, 8000], [3000], [1700], [0]]), none, none,
      none, none, none, none, some ([["红莲魔龙"], ["巨斧袭击者"], ["电光调整", "神力女武神", "牛头人"], []], [[8000, 8000], [3000],
      [1700], [0]]), none] := by decide +kernel

/-- 天猪福：把墓地的这张卡除外，自己场上 1 只 4 星以下的光属性·天使族怪兽当作调整使用，没有「1 回合 1 次」。双头共鸣者：把墓地的这张卡除外，自己场上 1 只恶魔族怪兽这个回合当作调整使用；召唤·特殊召唤的场合，
场上 1 只怪兽这个回合当作调整使用，对方的怪兽也可以，已经是调整的（包括这张卡自己）不行。开辟的预幻视：自己场上有「无垢者 米底乌斯」才能发动，从卡组把 1 只攻击力 300·守备力 200 的怪兽加入手卡或者特殊召唤；
把墓地的这张卡除外，自己场上 1 只怪兽当作调整使用。同名卡的每个效果 1 回合只能用 1 次 -/
theorem puzzle851_grave_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.tuner then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let k := doubleResonator; let w := dunamesDarkWitch.toMonster; let f := archfiendSoldier.toMonster;
    let y := axeRaider.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := [hyo, skullServant, kuriboh],
        extra := [redDragonArchfiend], spellTraps := [v] }
      { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let a := fun g i => [Action.activateGrave g (m i)] ++ p; let u := [Action.summon 0 []];
    let t := theorealizeLiberation; let i := mediusThePure.toMonster;
    let x := fun j => [Action.choose (some (.altAt j (.deck 1 false)))];
    [see (s [] [buten, k, t] [w, f]) (a 0 0), see (s [] [buten, k, t] [w, f]) (a 0 1),
      see (s [] [buten, k, t] [w, f]) (a 1 1), see (s [] [buten, k, t] [w, f]) (a 1 0),
      see (s [] [buten, k, t] [y, f]) (a 2 0 ++ [.extraSummon 0 [0, 1] false .main] ++ p),
      see (s [] [k, k] [f, f]) (a 0 0 ++ a 0 1), see (s [] [t, t] [f, f]) (a 0 0 ++ a 0 1),
      see (s [] [buten, buten] [w, w]) (a 0 0 ++ a 0 1), see (s [k] [] [f]) (u ++ [.trigger 0 (m 0)] ++ p),
      see (s [k] [] []) (u ++ [.trigger 0 (some (.monster .opp 0))] ++ p),
      see (s [k] [] [f]) (u ++ [.trigger 0 (m 1)]), see (s [t] [] [i]) ([.activate 0 none] ++ p ++ x 0),
      see (s [t] [] [i]) ([.activate 0 none] ++ p ++ x 1), see (s [t] [] [f]) [.activate 0 none]] =
    [some ([["神力女武神", "恶魔士兵"], ["巨斧袭击者"], ["双头共鸣者", "开辟的预幻视"], [], [], [], ["天猪福"], []], [[8000, 8000], [1800,
      1900], [1700], [1, 0]]), none, some ([["神力女武神", "恶魔士兵"], ["巨斧袭击者"], ["天猪福", "开辟的预幻视"], [], [], [],
      ["双头共鸣者"], []], [[8000, 8000], [1800, 1900], [1700], [0, 1]]), none, some ([["红莲魔龙"], ["巨斧袭击者"], ["天猪福",
      "双头共鸣者", "巨斧袭击者", "恶魔士兵"], [], [], [], ["开辟的预幻视"], []], [[8000, 8000], [3000], [1700], [0]]), none, none,
      some ([["神力女武神", "神力女武神"], ["巨斧袭击者"], [], [], [], [], ["天猪福", "天猪福"], []], [[8000, 8000], [1800, 1800],
      [1700], [1, 1]]), some ([["恶魔士兵", "双头共鸣者"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [1900, 0],
      [1700], [1, 1]]), some ([["双头共鸣者"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [0], [1700], [1]]),
      none, some ([["无垢者 米底乌斯"], ["巨斧袭击者"], ["开辟的预幻视"], [], ["白骨"], [], [], []], [[8000, 8000], [1800], [1700],
      [0]]), some ([["无垢者 米底乌斯", "白骨"], ["巨斧袭击者"], ["开辟的预幻视"], [], [], [], [], []], [[8000, 8000], [1800, 300],
      [1700], [0, 0]]), none] := by decide +kernel

/-- 魔轰神 米兹托西：从手卡送去墓地，自己场上 1 只「魔轰神」怪兽当作调整使用，其他怪兽不行 -/
theorem puzzle851_hand_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.tuner then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let k := fabledMiztoji; let x := fabledGrimro.toMonster; let y := axeRaider.toMonster;
    let s := fun (h : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, extra := [redDragonArchfiend], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] };
    let a := fun i => [Action.activate 0 (m i)] ++ p;
    [see (s [k] [x, y]) (a 0), see (s [k] [x, y]) (a 0 ++ [.extraSummon 0 [0, 1] false .main] ++ p),
      see (s [k] [x, y]) (a 1), see (s [k, k] [x, y]) (a 0 ++ a 0)] =
    [some ([["魔轰神 葛琳萝", "巨斧袭击者"], ["巨斧袭击者"], ["魔轰神 米兹托西"], [], [], []], [[8000, 8000], [1700, 1700], [1700], [1,
      0]]), some ([["红莲魔龙"], ["巨斧袭击者"], ["魔轰神 米兹托西", "魔轰神 葛琳萝", "巨斧袭击者"], [], [], []], [[8000, 8000], [3000],
      [1700], [0]]), none, none] := by decide +kernel

/-! ## 残局 852：孢子

自己墓地有孢子（1 星调整；把自己墓地 1 只其他的植物族怪兽除外特殊召唤，等级上升那只怪兽的等级）、暗黑植物（1 星）、食人花（2 星）和有生命的花瓶（3 星），场上有铠武者僵尸（攻 1500，3 星）和红色独眼巨人（攻 1800，
4 星），额外卡组有幻层守护者 阿玛迪斯（攻 2300，5 星；进行战斗的话对方的卡不能发动）、废铁死亡恶魔（攻 2700，7 星）和红莲魔龙（攻 3000，8 星）。对方场上有精灵剑士（攻 1400），
盖放着神圣防护罩 -反射镜力-。

除外哪一只决定同调召唤哪一只。攻击力高的都会被神圣防护罩破坏，所以除外最小的暗黑植物，用阿玛迪斯攻击：2300 - 1400。 -/

def puzzle852 (lp : Nat) : State :=
  State.setup
    { grave := [spore, darkPlant, manEater, livingVase],
      monsters := [armoredZombie.toMonster, opticlops.toMonster],
      extra := [armadesKeeperOfBoundaries, scrapArchfiend, redDragonArchfiend] }
    { lp, monsters := [celticGuardian.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle852_line :
    (puzzle852 900).isLethal [.rise true 0 none [0], .pass, .pass, .extraSummon 0 [0, 2] false, .pass, .pass,
      .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle852_wins : (puzzle852 900).Wins := by win_search

theorem puzzle852_lp901 : ¬ (puzzle852 901).Wins := by no_win_search

/-- 孢子：把自己墓地 1 只其他的植物族怪兽除外才能从墓地特殊召唤，不付代价或者除外其他种族的怪兽都不行，等级上升那只怪兽的等级。同名卡的效果只能用 1 次，回到手卡的也不会让墓地的另一只能用 -/
theorem puzzle852_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.me.monsters.map (·.level)]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := spore; let x := opticlops.toMonster; let d := darkPlant; let e := livingVase;
    let s := fun (g : List Card) (a : List Monster) => State.setup
      { monsters := a, grave := g, extra := [armadesKeeperOfBoundaries, scrapArchfiend], spellTraps := [v] }
      { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let r := fun i j => [Action.rise true i none [j]] ++ p;
    [see (s [k, d, e, hyo] [x]) (r 0 0), see (s [k, d, e, hyo] [x]) (r 0 1), see (s [k, d, e, hyo] [x]) (r 0 2),
      see (s [k, d, e, hyo] [x]) [.rise true 0 none],
      see (s [k, d, e, hyo] [x]) (r 0 0 ++ [.extraSummon 0 [0, 1] false .main]),
      see (s [k, d, e, hyo] [x]) (r 0 1 ++ [.extraSummon 1 [0, 1] false .main]),
      see (s [k, d, e] [armoredZombie.toMonster]) (r 0 0 ++ [.extraSummon 0 [0, 1] false .main] ++ p),
      see (s [k, d, e] [armoredZombie.toMonster]) (r 0 1 ++ [.extraSummon 1 [0, 1] false .main] ++ p),
      see (s [k, k] [x]) (r 0 0), see (s [k, k, d, e] [x]) (r 0 1 ++ [.rise true 0 none [0]]),
      see (s [k, k, d, e] [x]) (r 0 1 ++ [.activateSet 0 (some (.monster .mine 1))] ++ p)] =
    [some ([["红色独眼巨人", "孢子"], ["巨斧袭击者"], ["有生命的花瓶", "冰"], [], ["暗黑植物"], []], [[8000, 8000], [1800, 400],
      [1700], [4, 2]]), some ([["红色独眼巨人", "孢子"], ["巨斧袭击者"], ["暗黑植物", "冰"], [], ["有生命的花瓶"], []], [[8000, 8000],
      [1800, 400], [1700], [4, 4]]), none, none, none, none, some ([["幻层守护者 阿玛迪斯"], ["巨斧袭击者"], ["有生命的花瓶",
      "铠武者僵尸", "孢子"], [], ["暗黑植物"], []], [[8000, 8000], [2300], [1700], [5]]), some ([["废铁死亡恶魔"], ["巨斧袭击者"],
      ["暗黑植物", "铠武者僵尸", "孢子"], [], ["有生命的花瓶"], []], [[8000, 8000], [2700], [1700], [7]]), some ([["红色独眼巨人",
      "孢子"], ["巨斧袭击者"], [], [], ["孢子"], []], [[8000, 8000], [1800, 400], [1700], [4, 2]]), none,
      some ([["红色独眼巨人"], ["巨斧袭击者"], ["孢子", "有生命的花瓶", "强制脱出装置"], [], ["暗黑植物"], []], [[8000, 8000], [1800],
      [1700], [4]])] := by decide +kernel

/-- 重整龙：把自己墓地 3 只同名怪兽除外才能从墓地特殊召唤，有 1 只名字不同就不行，这张卡自己不算；把 1 张手卡的怪兽送去墓地可以从手卡特殊召唤，这个方法 1 回合只能用 1 次。混沌叛徒：
把自己墓地光属性和暗属性的怪兽各 1 只除外，从墓地守备表示特殊召唤；特殊召唤的场合可以把对方墓地 1 张卡除外。再生圣经：自己的额外卡组比对方少 5 张以上才能支付 2000 基本分从墓地特殊召唤，少 4 张的话不行 -/
theorem puzzle852_cost_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished, t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := defragDragon; let n := chaosBetrayer; let u := reCover; let h := hyo; let w := dunamesDarkWitch;
    let d := opticlops;
    let s := fun (h g : List Card) (e : List Card) => State.setup
      { hand := h, grave := g, extra := e, spellTraps := [v] }
      { monsters := [axeRaider.toMonster], grave := [umi, darkHole],
        extra := List.replicate 5 redDragonArchfiend, spellTraps := [v] };
    let r := fun i l => [Action.rise true i none l] ++ p; let g := some (Target.graves [] [1]);
    [see (s [] [k, h, h, h] []) (r 0 [0, 1, 2]), see (s [] [k, h, h, w, h] []) (r 0 [0, 1, 2]),
      see (s [] [k, h, h, w, h] []) (r 0 [0, 1, 3]), see (s [] [k, k, k, k] []) (r 0 [0, 1, 2]),
      see (s [k, h] [] []) ([.proc 0 false [2]] ++ p),
      see (s [k, h] [h, h, h, k] []) ([.proc 0 false [2]] ++ p ++ r 3 [0, 1, 2]),
      see (s [k, k, h, h] [] []) ([.proc 0 false [6]] ++ p ++ [.proc 0 false [2]]),
      see (s [] [n, w, d] []) (r 0 [0, 1] ++ [.trigger 0 g] ++ p), see (s [] [n, w, h] []) (r 0 [0, 1]),
      see (s [] [n, w, w] []) (r 0 [0, 1]), see (s [] [n, d, w] []) (r 0 [0, 1] ++ [.pass, .pass, .pass]),
      see (s [] [u] []) (r 0 []), see (s [] [u] [redDragonArchfiend]) (r 0 []),
      see (s [] [u, u] []) (r 0 [] ++ [.rise true 0 none])] =
    [some ([["重整龙"], ["巨斧袭击者"], [], ["海", "黑洞"], ["冰", "冰", "冰"], [], [], []], [[8000, 8000], [1000], [1700],
      [1]]), none, some ([["重整龙"], ["巨斧袭击者"], ["神力女武神"], ["海", "黑洞"], ["冰", "冰", "冰"], [], [], []], [[8000,
      8000], [1000], [1700], [1]]), none, some ([["重整龙"], ["巨斧袭击者"], ["冰"], ["海", "黑洞"], [], [], [], []],
      [[8000, 8000], [1000], [1700], [1]]), some ([["重整龙", "重整龙"], ["巨斧袭击者"], ["冰"], ["海", "黑洞"], ["冰", "冰",
      "冰"], [], [], []], [[8000, 8000], [1000, 1000], [1700], [1, 1]]), none, some ([["混沌叛徒"], ["巨斧袭击者"], [],
      ["海"], ["神力女武神", "红色独眼巨人"], ["黑洞"], [], []], [[8000, 8000], [2000], [1700], [0]]), none, none,
      some ([["混沌叛徒"], ["巨斧袭击者"], [], ["海", "黑洞"], ["红色独眼巨人", "神力女武神"], [], [], []], [[8000, 8000], [2000],
      [1700], [0]]), some ([["再生圣经"], ["巨斧袭击者"], [], ["海", "黑洞"], [], [], [], []], [[6000, 8000], [700], [1700],
      [1]]), none, none] := by decide +kernel

/-! ## 残局 853：疯狂杀人小丑

自己墓地有疯狂杀人小丑（2 星不死族调整，在场上和墓地当作「僵尸带菌者」；让自己场上 1 只 6 星以上的怪兽的等级下降 2 星，从墓地特殊召唤，在场上的时候自己不能特殊召唤不死族以外的怪兽），场上有恶魔召唤（攻 2500，
6 星）和美杜莎的亡灵（攻 1500，4 星不死族），额外卡组有苏生的魔王 哈·迪斯（攻 2450，6 星不死族；素材要有「僵尸带菌者」，自己的不死族怪兽战斗破坏的怪兽的效果无效）和大地之骑士 盖亚骑士（攻 2600，6 星）。
对方场上有杀人番茄（攻 1400；被战斗破坏时从卡组特殊召唤 1 只攻击力 1500 以下的暗属性怪兽），卡组还有两只。

小丑在场的时候盖亚骑士出不来。哈·迪斯破坏的杀人番茄不能叫出下一只，恶魔召唤就能直接攻击：1050 + 2500。 -/

def puzzle853 (lp : Nat) : State :=
  State.setup
    { grave := [madMauler], monsters := [summonedSkull.toMonster, theSnakeHair.toMonster],
      extra := [revivedKingHaDes, gaiaKnightTheForceOfEarth] }
    { lp, monsters := [mysticTomato.toMonster], deck := [mysticTomato, mysticTomato] }

theorem puzzle853_line :
    (puzzle853 3550).isLethal [.rise true 0 (some (.monster .mine 0)) [], .pass, .pass,
      .extraSummon 0 [1, 2] false, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .pass, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle853_wins : (puzzle853 3550).Wins := by win_search

theorem puzzle853_lp3551 : ¬ (puzzle853 3551).Wins := by no_win_search

/-- 疯狂杀人小丑：以自己场上 1 只 6 星以上的怪兽为对象，那只怪兽的等级下降 2 星，从墓地特殊召唤，4 星的不行。只要它在场上，自己不能特殊召唤不死族以外的怪兽，离开以后就可以了；在场上当作「僵尸带菌者」，
能作为苏生的魔王 哈·迪斯的素材。溟界之滓-努尔：从手卡送去墓地，把卡组 1 只暗属性·爬虫类族怪兽送去墓地 -/
theorem puzzle853_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.me.monsters.map (·.level)]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := madMauler; let x := summonedSkull.toMonster; let z := theSnakeHair.toMonster; let q := revivedKingHaDes;
    let w := nunuTheOgdoadicRemnant;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := [hyo, nauyaTheOgdoadicRemnant],
        extra := [gaiaKnightTheForceOfEarth, q], spellTraps := [v] }
      { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let r := fun i => [Action.rise true 0 (m i)] ++ p;
    let g := fun i => [Action.activate 0 (some (.grave .mine i))] ++ p;
    let e := fun i l => [Action.extraSummon i l false .main];
    [see (s [] [k] [x, z]) (r 0), see (s [] [k] [x, z]) (r 1), see (s [] [k] [x, z]) (r 0 ++ e 1 [1, 2] ++ p),
      see (s [] [k] [x, z]) (r 0 ++ e 0 [0, 2]),
      see (s [monsterReborn] [k, hyo] [x]) (r 0 ++ g 0), see (s [monsterReborn] [k, ryuKokki] [x]) (r 0 ++ g 0),
      see (s [monsterReborn] [k, hyo] [x, z]) (r 0 ++ e 1 [1, 2] ++ p ++ g 0),
      see (s [] [k, k] [x, x]) (r 0 ++ r 1),
      see (s [w] [] []) ([.activate 0 none] ++ p ++ c 1), see (s [w] [] []) ([.activate 0 none] ++ p ++ c 0),
      see (s [w, w] [] []) ([.activate 0 none] ++ p ++ c 1 ++ [.activate 0 none])] =
    [some ([["恶魔召唤", "美杜莎的亡灵", "疯狂杀人小丑"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [2500, 1500, 400], [1700],
      [4, 4, 2]]), none, some ([["恶魔召唤", "苏生的魔王 哈·迪斯"], ["巨斧袭击者"], ["美杜莎的亡灵", "疯狂杀人小丑"], [], [], []], [[8000,
      8000], [2500, 2450], [1700], [4, 6]]), none, none, some ([["恶魔召唤", "疯狂杀人小丑", "龙骨鬼"], ["巨斧袭击者"], ["死者苏生"],
      [], [], []], [[8000, 8000], [2500, 400, 2400], [1700], [4, 2, 6]]), some ([["恶魔召唤", "苏生的魔王 哈·迪斯", "冰"],
      ["巨斧袭击者"], ["美杜莎的亡灵", "疯狂杀人小丑", "死者苏生"], [], [], []], [[8000, 8000], [2500, 2450, 800], [1700], [4, 6,
      3]]), none, some ([[], ["巨斧袭击者"], ["溟界之滓-努尔", "溟界之滓-纳娅"], [], [], []], [[8000, 8000], [], [1700], []]),
      none, none] := by decide +kernel

/-- 溟界之滓-努尔：自己场上没有怪兽，或者有「溟界」怪兽，才能从墓地特殊召唤，只有其他怪兽的话不行。只要它在场上表侧表示，自己不能特殊召唤爬虫类族以外的怪兽；离开场上或者变成里侧表示以后就可以了；从场上离开的话除外 -/
theorem puzzle853_nunu_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let k := nunuTheOgdoadicRemnant; let n := nauyaTheOgdoadicRemnant.toMonster; let x := opticlops.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := [nauyaTheOgdoadicRemnant], spellTraps := [v] }
      { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let r := [Action.rise true 0 none] ++ p; let g := fun i => [Action.activate 0 (some (.grave .mine i))] ++ p;
    [see (s [] [k] []) r, see (s [] [k] [n]) r, see (s [] [k] [x]) r, see (s [monsterReborn] [k, hyo] []) (r ++ g 0),
      see (s [monsterReborn] [k, crocodile] []) (r ++ g 0),
      see (s [monsterReborn] [k, hyo] []) (r ++ [.activateSet 0 (m 0)] ++ p ++ g 0),
      see (s [bookOfMoon, monsterReborn] [k, hyo] []) (r ++ [.activate 0 (m 0)] ++ p ++ g 0)] =
    [some ([["溟界之滓-努尔"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [0], [1700]]), some ([["溟界之滓-纳娅",
      "溟界之滓-努尔"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [0, 0], [1700]]), none, none,
      some ([["溟界之滓-努尔", "卡骆鳄鱼"], ["巨斧袭击者"], ["死者苏生"], [], [], [], [], []], [[8000, 8000], [0, 1300], [1700]]),
      some ([["冰"], ["巨斧袭击者"], ["强制脱出装置", "死者苏生"], [], [], [], ["溟界之滓-努尔"], []], [[8000, 8000], [800], [1700]]),
      some ([["溟界之滓-努尔", "冰"], ["巨斧袭击者"], ["月之书", "死者苏生"], [], [], [], [], []], [[8000, 8000], [0, 800],
      [1700]])] := by decide +kernel

/-- 不知火的师范：自己场上有 2 种以上的「不知火」怪兽才能从墓地特殊召唤，2 只同名的不行；被除外的场合，自己场上 1 只不死族怪兽的攻击力上升 600，其他种族的不行。电子鱼人-火箭炮手：
自己墓地有「电子鱼人-火箭炮手」以外的怪兽，而且那些怪兽全部是水属性，才能从墓地特殊召唤，魔法卡不影响；只能作为水属性同调怪兽的同调素材 -/
theorem puzzle853_exile_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let q := fun (l : List Nat) => [Action.activate 0 (some (.graves l []))] ++ p;
    let k := shiranuiSwordmaster; let a := shiranuiSmith.toMonster; let b := shiranuiSpiritmaster.toMonster;
    let n := fishborgLauncher; let x := opticlops.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g,
        extra := [gaiaKnightTheForceOfEarth, coralDragon], spellTraps := [v] }
      { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let r := [Action.rise true 0 none] ++ p; let y := queenOfAutumnLeaves.toMonster;
    [see (s [] [k] [a, b]) r, see (s [] [k] [a, a]) r,
      see (s [soulRelease] [k] [a, x]) (q [0] ++ [.trigger 0 (some (.monster .mine 0))] ++ p),
      see (s [soulRelease] [k, k] [a, b]) (r ++ q [0] ++ [.trigger 0 (some (.monster .mine 1))] ++ p),
      see (s [soulRelease] [k] [a, x]) (q [0] ++ [.trigger 0 (some (.monster .mine 1))]),
      see (s [] [n, hyo] [x]) r, see (s [] [n, hyo, opticlops] [x]) r, see (s [] [n] [x]) r, see (s [] [n, n] [x]) r,
      see (s [] [n, hyo, potOfGreed] [x]) r,
      see (s [] [n, hyo] [y]) (r ++ [.extraSummon 0 [0, 1] false .main]),
      see (s [] [n, hyo] [y]) (r ++ [.extraSummon 1 [0, 1] false .main] ++ p)] =
    [some ([["不知火的锻师", "不知火的宫司", "不知火的师范"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [1000, 1500, 600],
      [1700]]), none, some ([["不知火的锻师", "红色独眼巨人"], ["巨斧袭击者"], ["魂之解放"], [], ["不知火的师范"], []], [[8000, 8000],
      [1600, 1800], [1700]]), some ([["不知火的锻师", "不知火的宫司", "不知火的师范"], ["巨斧袭击者"], ["魂之解放"], [], ["不知火的师范"], []],
      [[8000, 8000], [1000, 2100, 600], [1700]]), none, some ([["红色独眼巨人", "电子鱼人-火箭炮手"], ["巨斧袭击者"], ["冰"], [],
      [], []], [[8000, 8000], [1800, 200], [1700]]), none, none, none, some ([["红色独眼巨人", "电子鱼人-火箭炮手"],
      ["巨斧袭击者"], ["冰", "强欲之壶"], [], [], []], [[8000, 8000], [1800, 200], [1700]]), none, some ([["瑚之龙"],
      ["巨斧袭击者"], ["冰", "红叶之女王"], [], ["电子鱼人-火箭炮手"], []], [[8000, 8000], [2400], [1700]])] := by decide +kernel

/-! ## 残局 854：盟军·次世代鸟人兵

自己手卡有盟军·次世代鸟人兵（攻 1400；让自己场上 1 只表侧表示的怪兽回到手卡，从手卡特殊召唤，回去的是风属性怪兽的话攻击力上升 500）和次世代太阳能人（攻 2500，7 星），场上有次世代工作员（攻 1200，风属性；
把自己解放，从手卡特殊召唤 1 只「次世代」怪兽）。对方场上有双生精灵（攻 1900）。

工作员回到手卡，鸟人兵的攻击力变成 1900。再召唤工作员，解放它特殊召唤太阳能人。鸟人兵和双生精灵同归于尽，太阳能人直接攻击：2500。 -/

def puzzle854 (lp : Nat) : State :=
  State.setup
    { hand := [genexAllyBirdman, genexSolar], monsters := [genexWorker.toMonster] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle854_line :
    (puzzle854 2500).isLethal [.rise false 0 none [0], .pass, .pass, .summon 1 [], .pass, .pass,
      .ignite 1 [1] none, .pass, .pass, .choose (some (.hand 0 false)), .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle854_wins : (puzzle854 2500).Wins := by win_search

theorem puzzle854_lp2501 : ¬ (puzzle854 2501).Wins := by no_win_search

/-- 盟军·次世代鸟人兵：让自己场上 1 只表侧表示的怪兽回到手卡，从手卡特殊召唤，回去的是风属性怪兽的话攻击力上升 500。从额外卡组来的怪兽、里侧表示的怪兽不能用来支付代价。没有「1 回合 1 次」；从场上离开的话除外 -/
theorem puzzle854_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let k := genexAllyBirdman; let x := genexWorker.toMonster; let y := opticlops.toMonster;
    let z := { mistWurm.toMonster with sp := some .extra };
    let s := fun (h : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, extra := [redDragonArchfiend], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let r := fun i j => [Action.rise false i none [j]] ++ p;
    [see (s [k] [x]) (r 0 0), see (s [k] [x, y]) (r 0 4), see (s [k] [x, y]) [.rise false 0 none],
      see (s [k] [z]) (r 0 0), see (s [k] [genexWorker.toMonster .faceDown]) (r 0 0),
      see (s [k] [x]) (r 0 0 ++ [.summon 0 []] ++ p),
      see (s [k, k] [x, y]) (r 0 0 ++ r 0 0), see (s [k] [x]) (r 0 0 ++ [.activateSet 0 (m 0)] ++ p)] =
    [some ([["盟军·次世代鸟人兵"], ["巨斧袭击者"], [], [], ["次世代工作员"], [], [], []], [[8000, 8000], [1900], [1700]]),
      some ([["次世代工作员", "盟军·次世代鸟人兵"], ["巨斧袭击者"], [], [], ["红色独眼巨人"], [], [], []], [[8000, 8000], [1200, 1400],
      [1700]]), none, none, none, some ([["盟军·次世代鸟人兵", "次世代工作员"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000,
      8000], [1900, 1200], [1700]]), some ([["盟军·次世代鸟人兵", "盟军·次世代鸟人兵"], ["巨斧袭击者"], [], [], ["次世代工作员", "红色独眼巨人"],
      [], [], []], [[8000, 8000], [1900, 1400], [1700]]), some ([[], ["巨斧袭击者"], ["强制脱出装置"], [], ["次世代工作员"], [],
      ["盟军·次世代鸟人兵"], []], [[8000, 8000], [], [1700]])] := by decide +kernel

/-! ## 残局 855：黑羽-精锐之泽费洛斯

自己基本分只剩 500，墓地有黑羽-精锐之泽费洛斯（攻 1600；让自己场上 1 张表侧表示的卡回到手卡，从墓地特殊召唤，自己受到 400 伤害），场上有黑羽-疾风之盖尔（攻 1300；1 回合 1 次，
让对方场上 1 只怪兽的攻击力变成一半）。对方场上有恶魔召唤（攻 2500）。

盖尔先用一次效果，回到手卡再召唤，又能用一次：恶魔召唤的攻击力变成 625，975 + 1300。 -/

def puzzle855 (lp : Nat) : State :=
  State.setup
    { lp := 500, grave := [blackwingZephyrosTheElite], monsters := [blackwingGaleTheWhirlwind.toMonster] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle855_line :
    (puzzle855 2275).isLethal [.ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .rise true 0 none [0],
      .pass, .pass, .summon 0 [], .pass, .pass, .ignite 1 [] (some (.monster .opp 0)), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle855_wins : (puzzle855 2275).Wins := by win_search

theorem puzzle855_lp2276 : ¬ (puzzle855 2276).Wins := by no_win_search

/-- 黑羽-精锐之泽费洛斯：让自己场上 1 张表侧表示的卡回到手卡，从墓地特殊召唤，自己受到 400 伤害。魔法·陷阱卡也可以，盖放的卡、额外卡组来的怪兽不行。基本分只剩 400 的话会输。同名卡的效果只能用 1 次。
回到手卡的盖尔再召唤的话，效果可以再用 1 次 -/
theorem puzzle855_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := blackwingZephyrosTheElite; let w := blackwingGaleTheWhirlwind; let x := w.toMonster;
    let z := { mistWurm.toMonster with sp := some .extra };
    let s := fun (h g : List Card) (a : List Monster) (t : List SetCard) => State.setup
      { hand := h, monsters := a, grave := g, spellTraps := t }
      { monsters := [summonedSkull.toMonster], spellTraps := [v] };
    let r := fun j => [Action.rise true 0 none [j]] ++ p; let i := [Action.ignite 0 [] (some (.monster .opp 0))] ++ p;
    let l := fun (a : State) => { a with me := { a.me with lp := 400 } };
    [see (s [] [k] [x] [v]) (i ++ r 0),
      see (s [] [k] [x] [v]) (i ++ r 0 ++ [.proc 0 false []] ++ p ++ [.ignite 1 [] (some (.monster .opp 0))] ++ p),
      see (s [] [k] [x] [faceUp umi]) (r 1), see (s [] [k] [x] [v]) (r 1), see (s [] [k] [z] []) (r 0),
      see (l (s [] [k] [x] [v])) (r 0), see (s [] [k, k] [x] [faceUp umi]) (r 0 ++ r 1)] =
    [some ([["黑羽-精锐之泽费洛斯"], ["恶魔召唤"], [], [], ["黑羽-疾风之盖尔"], [], ["强制脱出装置"], ["强制脱出装置"]], [[7600, 8000], [1600],
      [1250]]), some ([["黑羽-精锐之泽费洛斯", "黑羽-疾风之盖尔"], ["恶魔召唤"], [], [], [], [], ["强制脱出装置"], ["强制脱出装置"]], [[7600,
      8000], [1600, 1300], [625]]), some ([["黑羽-疾风之盖尔", "黑羽-精锐之泽费洛斯"], ["恶魔召唤"], [], [], ["海"], [], [],
      ["强制脱出装置"]], [[7600, 8000], [1300, 1600], [2500]]), none, none, some ([["黑羽-精锐之泽费洛斯"], ["恶魔召唤"], [], [],
      ["黑羽-疾风之盖尔"], [], ["强制脱出装置"], ["强制脱出装置"]], [[0, 8000], [1600], [2500]]), none] := by decide +kernel

/-- 霞之谷的祈祷师：让自己场上 1 只其他的怪兽回到手卡，这张卡的攻击力上升 500，里侧表示的怪兽也可以，这张卡自己、额外卡组来的怪兽不行，1 回合 1 次。毛绒动物·绵羊：
自己场上有其他名字的「毛绒动物」怪兽才能从手卡特殊召唤；让自己场上 1 只其他的「毛绒动物」怪兽回到手卡，从手卡·墓地特殊召唤 1 只「锋利小鬼」怪兽，没有「锋利小鬼」怪兽的话不能发动 -/
theorem puzzle855_shaman_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := mistValleyShaman.toMonster; let x := axeRaider.toMonster; let n := fluffalSheep;
    let f := fluffalCat.toMonster; let z := { gemKnightPearl.toMonster with sp := some .extra };
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, spellTraps := [v] } { monsters := [x], spellTraps := [v] };
    let i := fun j => [Action.ignite 0 [j] none] ++ p; let e := edgeImpSabres; let o := [Action.proc 0 false []] ++ p;
    [see (s [] [] [k, x]) (i 4), see (s [] [] [k, axeRaider.toMonster .faceDown]) (i 4), see (s [] [] [k, x]) (i 0),
      see (s [] [] [k, z]) (i 4), see (s [] [] [k, x]) [.ignite 0 [] none], see (s [] [] [k, x, x]) (i 4 ++ i 4),
      see (s [n] [e] [f]) (o ++ [.ignite 1 [0] none] ++ p ++ [.choose (some (.gy 0 false))]),
      see (s [n, e] [] [f]) (o ++ [.ignite 1 [0] none] ++ p ++ [.choose (some (.hand 0 false))]),
      see (s [n] [e] [x]) o, see (s [n] [e] [n.toMonster]) o, see (s [n] [e] [f, x]) (o ++ [.ignite 2 [4] none]),
      see (s [n] [] [f]) (o ++ [.ignite 1 [0] none])] =
    [some ([["霞之谷的祈祷师"], ["巨斧袭击者"], [], [], ["巨斧袭击者"], []], [[8000, 8000], [1700], [1700]]), some ([["霞之谷的祈祷师"],
      ["巨斧袭击者"], [], [], ["巨斧袭击者"], []], [[8000, 8000], [1700], [1700]]), none, none, none, none,
      some ([["毛绒动物·绵羊", "锋利小鬼·剪刀"], ["巨斧袭击者"], [], [], ["毛绒动物·猫"], []], [[8000, 8000], [400, 1200], [1700]]),
      some ([["毛绒动物·绵羊", "锋利小鬼·剪刀"], ["巨斧袭击者"], [], [], ["毛绒动物·猫"], []], [[8000, 8000], [400, 1200], [1700]]),
      none, none, none, none] := by decide +kernel

/-- 水晶机巧-紫晶龙（密码 29838323）的替身：水晶机巧-柠晶龙把它丢弃，或者从卡组把它特殊召唤。

导入不了（破坏自己的卡之后从卡组把调整特殊召唤，两个效果 1 回合只能用其中 1 个），这里只写卡名和数值。 -/
def crystronThystvern : Card :=
  { name := "水晶机巧-紫晶龙",
    kind := .monster { level := 3, atk := 1500, dfn := 1500, race := .machine, attr := .water },
    series := ["Crystron"] }

/-! ## 残局 856：水晶机巧-柠晶龙

自己手卡有水晶机巧-柠晶龙（攻 2000，5 星；丢弃 1 张其他的「水晶机巧」卡，从手卡守备表示特殊召唤，那之后破坏自己场上 1 张卡）、水晶机巧-紫晶龙和霜冻恐龙（攻 2600，6 星），场上有小角龙（攻 500；
被效果破坏送去墓地的话，从卡组特殊召唤 1 只 4 星以下的恐龙族怪兽），卡组有水晶机巧-紫晶龙（攻 1500）和巨噬者X（攻 2000，恐龙族）。对方场上有钻石龙（攻 2100）。

柠晶龙是守备表示，不能攻击，正好解放。破坏小角龙叫出巨噬者X，再解放柠晶龙召唤霜冻恐龙：500 + 2000。 -/

def puzzle856 (lp : Nat) : State :=
  State.setup
    { hand := [crystronSulfefnir, crystronThystvern, frostosaurus], monsters := [babycerasaurus.toMonster],
      deck := [crystronThystvern, megalosmasherX] }
    { lp, monsters := [hyozanryu.toMonster] }

theorem puzzle856_line :
    (puzzle856 2500).isLethal [.rise false 0 none [0], .pass, .pass, .choose (some (.monster .mine 0)),
      .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)), .summon 0 [0], .pass, .pass, .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle856_wins : (puzzle856 2500).Wins := by win_search

theorem puzzle856_lp2501 : ¬ (puzzle856 2501).Wins := by no_win_search

/-- 水晶机巧-柠晶龙：丢弃 1 张其他的「水晶机巧」卡，从手卡·墓地守备表示特殊召唤，那之后破坏自己场上 1 张卡，盖放的卡、这张卡自己都可以选，一定要选；同名卡、其他卡不能用来支付代价。被破坏的场合，
从卡组守备表示特殊召唤 1 只「水晶机巧」怪兽。同名卡的这个效果 1 回合只能用 1 次 -/
theorem puzzle856_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := crystronSulfefnir; let n := crystronThystvern; let x := babycerasaurus.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := [n, megalosmasherX], spellTraps := [v] }
      { monsters := [hyozanryu.toMonster], spellTraps := [v] };
    let r := fun g i j => [Action.rise g i none [j]] ++ p; let w := fun i => [Action.choose (m i)];
    let t := fun i => [Action.choose (some (.spellTrap .mine i))]; let d := [Action.trigger 0 none] ++ p;
    [see (s [k, n] [] [x]) (r false 0 0 ++ w 0 ++ d ++ c 1),
      see (s [k, n] [] [x]) (r false 0 0 ++ w 1 ++ d ++ [.choose (some (.deck 0 true))]),
      see (s [k, n] [] [x]) (r false 0 0 ++ t 0), see (s [n] [k] [x]) (r true 0 0 ++ t 0),
      see (s [k, k] [] [x]) (r false 0 0), see (s [k, hyo] [] [x]) (r false 0 0),
      see (s [k, n] [] [x]) (r false 0 0 ++ [.choose none]),
      see (s [n, n] [k, k] []) (r true 0 0 ++ t 0 ++ [.rise true 0 none [0]])] =
    [some ([["水晶机巧-柠晶龙", "巨噬者X"], ["钻石龙"], ["水晶机巧-紫晶龙", "小角龙"], [], [], [], ["强制脱出装置"], ["强制脱出装置"]], [[8000,
      8000], [2000, 2000], [2100], [0, 1]]), some ([["小角龙", "水晶机巧-紫晶龙"], ["钻石龙"], ["水晶机巧-紫晶龙", "水晶机巧-柠晶龙"], [],
      [], [], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [500, 1500], [2100], [1, 0]]), some ([["小角龙", "水晶机巧-柠晶龙"],
      ["钻石龙"], ["水晶机巧-紫晶龙", "强制脱出装置"], [], [], [], [], ["强制脱出装置"]], [[8000, 8000], [500, 2000], [2100], [1,
      0]]), some ([["小角龙", "水晶机巧-柠晶龙"], ["钻石龙"], ["水晶机巧-紫晶龙", "强制脱出装置"], [], [], [], [], ["强制脱出装置"]], [[8000,
      8000], [500, 2000], [2100], [1, 0]]), none, none, none, none] := by decide +kernel

/-- 廷达魔三角之猎犬（密码 31759689）的替身：廷达魔三角之结界石从卡组把它送去墓地。

导入不了（按连接标记所指的数量下降攻击力），这里只写卡名和数值。 -/
def tindangleHound : Card :=
  { name := "廷达魔三角之猎犬",
    kind := .monster { level := 7, atk := 2500, dfn := 0, race := .fiend, attr := .dark },
    series := ["Tindangle"] }

/-- 松果小矮人（密码 67445676）的替身：小矮人橡子把它从手卡送去墓地。

导入不了（被小矮人橡子的效果送去墓地的场合特殊召唤），这里只写卡名和数值。 -/
def pinecono : Card :=
  { name := "松果小矮人", kind := .monster { level := 1, atk := 400, dfn := 200, race := .plant, attr := .earth } }

/-- 真红眼融合（密码 6172122）的替身：真红眼黑星龙从卡组把它加入手卡。

导入不了（这张卡发动的回合不能用别的方法召唤、特殊召唤），这里只写卡名和种类。 -/
def redEyesFusion : Card := { name := "真红眼融合", kind := .spell .normal .nothing, ifControl := [{ count := 99 }] }

/-! ## 残局 857：真红眼黑星龙

自己手卡有真红眼黑星龙（攻 2000，6 星；把手卡·卡组 1 只 5 星以上的通常怪兽送去墓地，从手卡特殊召唤，那之后等级上升 1 星）和死者苏生，卡组有恶魔召唤（攻 2500，6 星）和真红眼黑龙（攻 2400，7 星），
额外卡组有 No.11 巨眼（7 星怪兽 2 只；取除 1 个超量素材，得到对方 1 只怪兽的控制权，这个回合这张卡不能攻击）。对方场上有青眼白龙（攻 3000）。

黑星龙变成 7 星，送去墓地的要选同样是 7 星的真红眼黑龙，用死者苏生特殊召唤，叠放成巨眼，得到青眼白龙的控制权：3000。 -/

def puzzle857 (lp : Nat) : State :=
  State.setup
    { hand := [redEyesBlackMeteorDragon, monsterReborn], deck := [summonedSkull, redEyesBlackDragon],
      extra := [number11BigEye] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle857_line :
    (puzzle857 3000).isLethal [.rise false 0 none [7], .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass,
      .pass, .extraSummon 0 [0, 1] false, .pass, .pass, .ignite 0 [0] (some (.take .opp 0 .main)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle857_wins : (puzzle857 3000).Wins := by win_search

theorem puzzle857_lp3001 : ¬ (puzzle857 3001).Wins := by no_win_search

/-- 真红眼黑星龙：把手卡·卡组 1 只 5 星以上的通常怪兽送去墓地，从手卡特殊召唤，等级上升 1 星，效果怪兽、4 星的怪兽都不行，1 回合只能用 1 次。把墓地的这张卡除外，从卡组·墓地把 1 张「真红眼融合」加入手卡，
送去墓地的回合不能发动 -/
theorem puzzle857_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.me.monsters.map (·.level)]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := redEyesBlackMeteorDragon; let e := redEyesFusion;
    let s := fun (h g d : List Card) => State.setup
      { hand := h, grave := g, deck := d, extra := [number11BigEye], spellTraps := [v] }
      { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let r := fun i j => [Action.rise false i none [j]] ++ p; let g := [Action.activateGrave 0 none] ++ p;
    let d := [redEyesBlackDragon, apeFighter, geminiElf];
    [see (s [k] [] d) (r 0 3), see (s [k] [] d) (r 0 7), see (s [k] [] d) (r 0 11),
      see (s [k, summonedSkull] [] d) (r 0 2), see (s [k, geminiElf] [] d) (r 0 2),
      see (s [k, k] [] (d ++ d)) (r 0 3 ++ r 0 3),
      see (s [k, monsterReborn] [] d) (r 0 3 ++ [.activate 0 (some (.grave .mine 0))]
        ++ p ++ [.extraSummon 0 [0, 1] false .main] ++ p),
      see (s [] [k] [e, apeFighter]) (g ++ [.choose (some (.deck 0 false))]),
      see (s [] [k, e] [apeFighter]) (g ++ [.choose (some (.gy 0 false))]),
      see (s [foolishBurial] [] [k, e, apeFighter])
        ([.activate 0 none] ++ p ++ [.choose (some (.deck 0 false))] ++ g), see (s [] [k] [apeFighter]) g] =
    [some ([["真红眼黑星龙"], ["巨斧袭击者"], ["真红眼黑龙"], [], [], []], [[8000, 8000], [2000], [1700], [7]]), none, none,
      some ([["真红眼黑星龙"], ["巨斧袭击者"], ["恶魔召唤"], [], [], []], [[8000, 8000], [2000], [1700], [7]]), none, none,
      some ([["No.11 巨眼"], ["巨斧袭击者"], ["死者苏生"], [], [], []], [[8000, 8000], [2600], [1700], [0]]), some ([[],
      ["巨斧袭击者"], [], [], ["真红眼融合"], []], [[8000, 8000], [], [1700], []]), some ([[], ["巨斧袭击者"], [], [],
      ["真红眼融合"], []], [[8000, 8000], [], [1700], []]), none, none] := by decide +kernel

/-- 廷达魔三角之结界石：丢弃 1 张其他的手卡，把卡组 1 张其他的「廷达魔三角」卡送去墓地，从手卡里侧守备表示特殊召唤，没有其他手卡的话不行。魔轰神兽 阿凡克：从手卡丢弃 1 只「魔轰神」怪兽，从墓地特殊召唤，
1 回合只能用 1 次。小矮人橡子：把手卡 1 只「松果小矮人」送去墓地，从手卡特殊召唤，手卡没有的话不行 -/
theorem puzzle857_first_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := tindangleJhrelth; let n := theFabledAbanc; let a := acorno; let f := fabledGrimro;
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, deck := [tindangleHound, hyo, k, manEaterBug], spellTraps := [v] }
      { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let c := fun i => [Action.choose (some (.deck i false))]; let r := fun g i l => [Action.rise g i none l] ++ p;
    let d := fun i => [Action.choose (some (.discard [i]))];
    [see (s [k, hyo] []) (r false 0 [0] ++ c 0), see (s [k, hyo] []) (r false 0 [0] ++ c 1),
      see (s [k, hyo] []) (r false 0 [0] ++ c 2), see (s [k] []) (r false 0 []),
      see (s [f, hyo] [n]) (r true 0 [] ++ d 0), see (s [f, hyo] [n]) (r true 0 [] ++ d 1),
      see (s [hyo] [n]) (r true 0 []), see (s [f, f] [n, n]) (r true 0 [] ++ d 0 ++ [.rise true 0 none]),
      see (s [f, f] [n, n]) (r true 0 [] ++ d 0),
      see (s [a, pinecono, hyo] []) (r false 0 [] ++ d 0), see (s [a, pinecono, hyo] []) (r false 0 [] ++ d 1),
      see (s [a, hyo] []) (r false 0 [])] =
    [some ([["廷达魔三角之结界石"], ["巨斧袭击者"], ["冰", "廷达魔三角之猎犬"], [], [], []], [[8000, 8000], [0], [1700], [0]]), none,
      none, none, some ([["魔轰神兽 阿凡克"], ["巨斧袭击者"], ["魔轰神 葛琳萝"], [], ["冰"], []], [[8000, 8000], [1000], [1700],
      [1]]), none, none, none, some ([["魔轰神兽 阿凡克"], ["巨斧袭击者"], ["魔轰神兽 阿凡克", "魔轰神 葛琳萝"], [], ["魔轰神 葛琳萝"], []],
      [[8000, 8000], [1000], [1700], [1]]), some ([["小矮人橡子"], ["巨斧袭击者"], ["松果小矮人"], [], ["冰"], []], [[8000,
      8000], [200], [1700], [1]]), none, none] := by decide +kernel

/-- 廷达魔三角之结界石：反转的场合，把卡组 1 只其他的反转怪兽加入手卡或者送去墓地，不是反转怪兽的不行，同名卡也不行，1 回合只能用 1 次 -/
theorem puzzle857_flip_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := tindangleJhrelth; let x := k.toMonster .faceDown;
    let s := fun (a : List Monster) => State.setup
      { monsters := a, deck := [gravekeepersSpy, hyo, k, manEaterBug], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let t := fun i => [Action.changePosition i, .trigger 0 none] ++ p;
    let w := fun i j => [Action.choose (some (.altAt i (.deck j false)))];
    [see (s [x]) (t 0 ++ w 0 3), see (s [x]) (t 0 ++ w 1 3), see (s [x]) (t 0 ++ w 0 1), see (s [x]) (t 0 ++ w 0 2),
      see (s [x, x]) (t 0 ++ w 0 0), see (s [x, x]) (t 0 ++ w 0 0 ++ [.changePosition 1, .trigger 0 none])] =
    [some ([["廷达魔三角之结界石"], ["巨斧袭击者"], [], [], ["食人虫"], []], [[8000, 8000], [0], [1700]]), some ([["廷达魔三角之结界石"],
      ["巨斧袭击者"], ["食人虫"], [], [], []], [[8000, 8000], [0], [1700]]), none, none, some ([["廷达魔三角之结界石",
      "廷达魔三角之结界石"], ["巨斧袭击者"], [], [], ["守墓的侦察者"], []], [[8000, 8000], [0, 0], [1700]]), none] := by decide +kernel

/-! ## 残局 858：邪神官 契伦·沙巴

自己手卡有邪神官 契伦·沙巴（攻 2500，8 星；手卡有 5 张以上的话可以不用解放召唤）、强欲之壶、火球（500 伤害）和地割（破坏对方攻击力最低的怪兽），卡组从上面数起是火星（200 伤害）和昼夜的大火灾（800 伤害）。
对方场上有双生精灵（攻 1900）。

手卡只有 4 张。先发动强欲之壶，手卡变成 5 张，召唤契伦·沙巴，其他魔法卡都留到召唤以后：500 + 200 + 800 + 2500。 -/

def puzzle858 (lp : Nat) : State :=
  State.setup
    { hand := [wickedAcolyteChilamSabak, potOfGreed, hinotama, fissure], deck := [sparks, ookazi] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle858_line :
    (puzzle858 4000).isLethal [.activate 1 none, .pass, .pass, .summon 0 [], .pass, .pass, .activate 0 none,
      .pass, .pass, .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .activate 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle858_wins : (puzzle858 4000).Wins := by win_search

theorem puzzle858_lp4001 : ¬ (puzzle858 4001).Wins := by no_win_search

/-- 邪神官 契伦·沙巴：手卡有 5 张以上（这张卡也算）的话可以不用解放召唤，只有 4 张的话不行，也可以照样解放 2 只召唤。被战斗破坏送去墓地时，从墓地守备表示特殊召唤，当作调整使用，可以作为同调召唤的调整；
被效果破坏的话不行。同名卡的这个效果 1 回合只能用 1 次 -/
theorem puzzle858_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.tuner then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let m := fun (i : Nat) => some (Target.monster .mine i);
    let k := wickedAcolyteChilamSabak; let x := k.toMonster; let y := hyozanryu.toMonster;
    let s := fun (h : List Card) (a : List Monster) (e : List Monster) => State.setup
      { hand := h, monsters := a, extra := [baronneDeFleur], spellTraps := [v] } { monsters := e, spellTraps := [v] };
    let h := [k, hyo, hyo, hyo, hyo]; let f := b ++ [.attack 0 (some 0)] ++ p ++ p; let c := cosmoQueen.toMonster;
    let r := [Action.trigger 0 none] ++ p; let z := manEater.toMonster;
    [see (s h [] [y]) ([.summon 0 []] ++ p), see (s (h.take 4) [] [y]) [.summon 0 []],
      see (s (h ++ [hinotama]) [] [y]) ([.activate 5 none] ++ p ++ [.summon 0 []] ++ p),
      see (s (h.take 4 ++ [hinotama]) [] [y]) ([.activate 4 none] ++ p ++ [.summon 0 []]),
      see (s h [y, y] [y]) ([.summon 0 [0, 1]] ++ p), see (s [] [x] [c]) (f ++ r),
      see (s [] [x, z] [c]) [.extraSummon 0 [0, 1] false .main],
      see (s [] [x, z] [c]) (f ++ r ++ [.toMain2, .extraSummon 0 [0, 1] false .main] ++ p),
      see (s [offeringsToTheDoomed] [x] [c]) ([.activate 0 (m 0)] ++ p ++ r),
      see (s [] [x, x] [c]) (f ++ r ++ [.attack 0 (some 0)] ++ p ++ p),
      see (s [] [x, x] [c]) (f ++ r ++ [.attack 0 (some 0)] ++ p ++ p ++ r)] =
    [some ([["邪神官 契伦·沙巴"], ["钻石龙"], [], [], ["冰", "冰", "冰", "冰"], []], [[8000, 8000], [2500], [2100], [0]]),
      none, some ([["邪神官 契伦·沙巴"], ["钻石龙"], ["火球"], [], ["冰", "冰", "冰", "冰"], []], [[8000, 7500], [2500], [2100],
      [0]]), none, some ([["邪神官 契伦·沙巴"], ["钻石龙"], ["钻石龙", "钻石龙"], [], ["冰", "冰", "冰", "冰"], []], [[8000, 8000],
      [2500], [2100], [0]]), some ([["邪神官 契伦·沙巴"], ["宇宙女王"], [], [], [], []], [[7600, 8000], [2500], [2900],
      [1]]), none, some ([["鲜花女男爵"], ["宇宙女王"], ["食人花", "邪神官 契伦·沙巴"], [], [], []], [[7600, 8000], [3000], [2900],
      [0]]), none, some ([["邪神官 契伦·沙巴"], ["宇宙女王"], ["邪神官 契伦·沙巴"], [], [], []], [[7200, 8000], [2500], [2900],
      [1]]), none] := by decide +kernel

/-- 珠泪哀歌族·小美人鱼（密码 37961969）的替身：珠泪哀歌族·雷诺哈特把它送去墓地。

导入不了（用墓地的怪兽回到卡组融合召唤），这里只写卡名和数值。 -/
def tearlamentsHavnis : Card :=
  { name := "珠泪哀歌族·小美人鱼",
    kind := .monster { level := 3, atk := 1600, dfn := 1000, race := .aqua, attr := .dark },
    series := ["Tearlaments"] }

/-! ## 残局 859：魔玩具·链绵羊

自己场上有特殊召唤的魔玩具·链绵羊（攻 2000；进行战斗的话对方的卡不能发动；被战斗或者对方的效果破坏送去墓地的场合，从墓地特殊召唤，攻击力上升 800）和双生精灵（攻 1900）。对方场上有僵尸男孩（攻 2000）和精灵剑士
（攻 1400）。

双生精灵先战斗破坏精灵剑士，链绵羊再和僵尸男孩同归于尽，用上升以后的攻击力直接攻击：500 + 2800。 -/

def puzzle859 (lp : Nat) : State :=
  State.setup
    { monsters := [special frightfurSheep.toMonster .extra, geminiElf.toMonster] }
    { lp, monsters := [zombino.toMonster, celticGuardian.toMonster] }

theorem puzzle859_line :
    (puzzle859 3300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle859_wins : (puzzle859 3300).Wins := by win_search

theorem puzzle859_lp3301 : ¬ (puzzle859 3301).Wins := by no_win_search

/-- 魔玩具·链绵羊：进行战斗的场合，对方直到伤害步骤结束时不能发动卡的效果，自己其他怪兽攻击的时候可以。被战斗或者对方的效果破坏送去墓地的场合，从墓地特殊召唤，攻击力上升 800，可以再攻击；被自己的效果破坏的话不行。
同名卡的这个效果 1 回合只能用 1 次 -/
theorem puzzle859_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let m := fun (i : Nat) => some (Target.monster .mine i);
    let k := { frightfurSheep.toMonster with sp := some .extra }; let z := zombino.toMonster;
    let c := cosmoQueen.toMonster; let y := axeRaider.toMonster;
    let s := fun (h : List Card) (a e : List Monster) (t : List SetCard) => State.setup
      { hand := h, monsters := a, spellTraps := [v] } { hand := [hyo], monsters := e, spellTraps := t };
    let f := fun i j => [Action.attack i (some j)]; let r := [Action.trigger 0 none] ++ p; let q := p ++ p;
    [see (s [] [k] [z] [sakuretsuArmor.toSet]) (b ++ f 0 0 ++ [.pass, .activateSet 0 none]),
      see (s [] [y] [z] [sakuretsuArmor.toSet]) (b ++ f 0 0 ++ [.pass, .activateSet 0 none] ++ p),
      see (s [] [k] [z] []) (b ++ f 0 0 ++ q ++ r), see (s [] [k] [c] []) (b ++ f 0 0 ++ q ++ r ++ f 0 0 ++ q),
      see (s [offeringsToTheDoomed] [k] [z] []) ([.activate 0 (m 0)] ++ p ++ r),
      see (s [] [k, y] [z] [raigekiBreak.toSet]) (b ++ f 1 0 ++ [.pass, .activateSet 0 (m 0) [0]] ++ p ++ r),
      see (s [] [k, k] [z, z] []) (b ++ f 0 0 ++ q ++ r ++ f 0 0 ++ q),
      see (s [] [k, k] [z, z] []) (b ++ f 0 0 ++ q ++ r ++ f 0 0 ++ q ++ r)] =
    [none, some ([[], ["僵尸男孩"], ["巨斧袭击者"], ["炸裂装甲"], [], ["冰"]], [[8000, 8000], [], [2000]]),
      some ([["魔玩具·链绵羊"], [], [], ["僵尸男孩"], [], ["冰"]], [[8000, 8000], [2800], []]), some ([[], ["宇宙女王"],
      ["魔玩具·链绵羊"], [], [], ["冰"]], [[7000, 8000], [], [2900]]), none, some ([["巨斧袭击者", "魔玩具·链绵羊"], ["僵尸男孩"], [],
      ["冰", "雷破"], [], []], [[8000, 8000], [1700, 2800], [2000]]), some ([["魔玩具·链绵羊"], [], ["魔玩具·链绵羊"], ["僵尸男孩",
      "僵尸男孩"], [], ["冰"]], [[8000, 8000], [2800], []]), none] := by decide +kernel

/-- 珠泪哀歌族·雷诺哈特：召唤·特殊召唤成功的场合，把卡组 1 只其他的「珠泪哀歌族」怪兽送去墓地。被效果送去墓地的场合，从墓地特殊召唤，再把手卡 1 张「珠泪哀歌族」卡送去墓地，手卡没有的话不能发动，同名卡也可以；
被解放的话不行 -/
theorem puzzle859_send_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := tearlamentsReinoheart; let n := tearlamentsHavnis;
    let s := fun (h g d : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := d, spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let t := [Action.summon 0 [], .trigger 0 none] ++ p; let f := [Action.activate 0 none] ++ p;
    let r := [Action.trigger 0 none] ++ p; let w := fun i => [Action.choose (some (.discard [i]))];
    let l := [hyo, k, n, judgmentDragon];
    [see (s [k] [] l []) (t ++ c 2), see (s [k] [] l []) (t ++ c 1),
      see (s [foolishBurial, n, hyo] [] l []) (f ++ c 1 ++ r ++ w 0),
      see (s [foolishBurial, n, hyo] [] l []) (f ++ c 1 ++ r ++ w 1),
      see (s [foolishBurial, hyo] [] l []) (f ++ c 1 ++ r),
      see (s [foolishBurial, k] [] l []) (f ++ c 1 ++ r ++ w 0),
      see (s [summonedSkull, n] [] l [k.toMonster]) ([.summon 0 [0]] ++ r)] =
    [some ([["珠泪哀歌族·雷诺哈特"], ["巨斧袭击者"], ["珠泪哀歌族·小美人鱼"], [], [], [], [], []], [[8000, 8000], [1500], [1700]]),
      none, some ([["珠泪哀歌族·雷诺哈特"], ["巨斧袭击者"], ["愚蠢的埋葬", "珠泪哀歌族·小美人鱼"], [], ["冰"], [], [], []], [[8000, 8000],
      [1500], [1700]]), none, none, some ([["珠泪哀歌族·雷诺哈特"], ["巨斧袭击者"], ["愚蠢的埋葬", "珠泪哀歌族·雷诺哈特"], [], [], [], [],
      []], [[8000, 8000], [1500], [1700]]), none] := by decide +kernel

/-- 光道之龙：自己墓地有「光道」怪兽才能从手卡特殊召唤，同名卡也算，1 回合只能用 1 次。特殊召唤的场合，把卡组 1 张其他的「光道」卡送去墓地，召唤的话不行。送去墓地的场合，
把卡组 1 只攻击力 3000·守备力 2600 的龙族怪兽加入手卡 -/
theorem puzzle859_dragonling_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := lightswornDragonling; let u := jainLightswornPaladin;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := [hyo, u, judgmentDragon, k], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let a := [Action.rise false 0 none] ++ p; let r := [Action.trigger 0 none] ++ p;
    let f := [Action.activate 0 none] ++ p;
    [see (s [k] [u] []) (a ++ r ++ c 1), see (s [k] [u] []) (a ++ r ++ c 3), see (s [k] [hyo] []) a,
      see (s [k, k] [u] []) (a ++ r ++ c 1 ++ a), see (s [k] [k] []) a,
      see (s [foolishBurial] [] []) (f ++ c 3 ++ r ++ c 2), see (s [foolishBurial] [] []) (f ++ c 3 ++ r ++ c 1),
      see (s [k] [] []) ([.summon 0 []] ++ [.trigger 0 none])] =
    [some ([["光道之龙"], ["巨斧袭击者"], ["光道圣骑士 简", "光道圣骑士 简"], [], [], []], [[8000, 8000], [1500], [1700]]), none,
      none, none, some ([["光道之龙"], ["巨斧袭击者"], ["光道之龙"], [], [], []], [[8000, 8000], [1500], [1700]]), some ([[],
      ["巨斧袭击者"], ["光道之龙", "愚蠢的埋葬"], [], ["裁决之龙"], []], [[8000, 8000], [], [1700]]), none, none] := by decide +kernel

/-- 提斯蒂娜之猎犬（密码 13510157）的替身：提斯蒂娜之还仔以它为对象。

导入不了（「提斯蒂娜」怪兽可以直接攻击），这里只写卡名和数值。 -/
def houndOfTheTistina : Card :=
  { name := "提斯蒂娜之猎犬",
    kind := .monster { level := 4, atk := 1800, dfn := 700, race := .aqua, attr := .earth },
    series := ["Tistina"] }

/-- 龙之溪谷（密码 62265044）的替身：龙骑兵团-双始龙从卡组把它加入手卡。

导入不了（丢弃手卡之后从两个效果里选 1 个），这里只写卡名和种类。 -/
def dragonRavine : Card :=
  { name := "龙之溪谷", kind := .spell .field .nothing, ifControl := [{ count := 99 }] }

/-- 方程式运动员车载导航仪（密码 39271553）的替身：方程式运动员下压力提升等级的对象。

导入不了（把等级提升的部分转给自己的特殊召唤），这里只写卡名、数值和「调整」。 -/
def fAAutoNavigator : Card :=
  { name := "方程式运动员车载导航仪",
    kind := .monster { level := 1, atk := 0, dfn := 0, race := .machine, attr := .wind, tuner := true },
    series := ["F.A."] }

/-! ## 残局 860：毛绒动物·绵羊

自己手卡有毛绒动物·绵羊（攻 400，2 星；自己场上有其他「毛绒动物」怪兽的话可以从手卡特殊召唤；让自己场上 1 只其他的「毛绒动物」怪兽回到手卡，从手卡·墓地特殊召唤 1 只「锋利小鬼」怪兽），墓地有锋利小鬼·剪刀（攻 1200，
3 星恶魔族）和双头共鸣者（把墓地的这张卡除外，自己场上 1 只恶魔族怪兽这个回合当作调整使用），场上有毛绒动物·猫（攻 700，1 星），额外卡组有幻层守护者 阿玛迪斯（攻 2300，5 星；进行战斗的话对方的卡不能发动）。
对方场上有牛头人（攻 1700），盖放着神圣防护罩 -反射镜力-。

猫回到手卡，剪刀出场以后当作调整，和绵羊同调召唤阿玛迪斯：2300 - 1700。 -/

def puzzle860 (lp : Nat) : State :=
  State.setup
    { hand := [fluffalSheep], grave := [edgeImpSabres, doubleResonator], monsters := [fluffalCat.toMonster],
      extra := [armadesKeeperOfBoundaries] }
    { lp, monsters := [battleOx.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle860_line :
    (puzzle860 600).isLethal [.summon 0 [], .pass, .pass, .ignite 1 [0] none, .pass, .pass,
      .choose (some (.gy 0 false)), .activateGrave 0 (some (.monster .mine 1)) [], .pass, .pass,
      .extraSummon 0 [0, 1] false, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle860_wins : (puzzle860 600).Wins := by win_search

theorem puzzle860_lp601 : ¬ (puzzle860 601).Wins := by no_win_search

/-- 时间潜行者表圈潜艇：把自己场上 1 个超量素材取除，从墓地特殊召唤，没有素材的话不行；把自己解放，从对方墓地选 1 张卡给自己场上 1 只「时间潜行者」超量怪兽当作超量素材。时间潜行者摆轮救生艇：
让自己场上 1 只其他的「时间潜行者」怪兽回到手卡，从墓地特殊召唤，超量怪兽回到额外卡组也可以；把自己解放，对方场上 1 只怪兽直到结束阶段除外。同名卡的每个效果 1 回合只能用 1 次，从场上离开的话除外 -/
theorem puzzle860_time_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.banished, t.opp.banished, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let k := timeThiefBezelShip; let n := timeThiefTemporwhal; let w := timeThiefWinder.toMonster;
    let x := { timeThiefPerpetua.toMonster with sp := some .extra, xyzMats := [(hyo, false), (petitDragon, false)] };
    let y := { x with xyzMats := [] };
    let s := fun (g : List Card) (a : List Monster) => State.setup
      { hand := [hyo], monsters := a, grave := g, spellTraps := [v] }
        { monsters := [axeRaider.toMonster], grave := [opticlops], spellTraps := [v] };
    let r := fun (t : Option Target) l => [Action.rise true 0 t l] ++ p;
    [see (s [k] [x]) (r none [0]), see (s [k] [x]) (r none [7]), see (s [k] [y]) (r none []),
      see (s [k] [x]) (r none []),
      see (s [k] [x]) (r none [0] ++ [.quick 1 (m 0) [1]] ++ p ++ [.choose (some (.grave .opp 0))]),
      see (s [k] [x, w]) (r none [0] ++ [.quick 2 (m 1) [2]]),
      see (s [k] [x, w]) (r none [0] ++ [.quick 2 (m 0) [2]] ++ p ++ [.choose (some (.grave .opp 0))]),
      see (s [k, k] [x]) (r none [0] ++ [.rise true 0 none [0]]),
      see (s [n] [w, x]) (r (m 0) []), see (s [n] [w, x]) (r (m 1) []), see (s [n] [hyo.toMonster]) (r (m 0) []),
      see (s [n, n] [w, w]) (r (m 0) [] ++ r (m 0) []),
      see (s [n] [w]) (r (m 0) [] ++ [.ignite 0 [0] (some (.monster .opp 0))] ++ p)] =
    [some ([["时间潜行者·恒动上链员", "时间潜行者表圈潜艇"], ["巨斧袭击者"], ["冰"], ["红色独眼巨人"], ["冰"], [], [], [], [], []], [[8000,
      8000], [1900, 1000], [1700]]), some ([["时间潜行者·恒动上链员", "时间潜行者表圈潜艇"], ["巨斧袭击者"], ["小龙"], ["红色独眼巨人"], ["冰"],
      [], [], [], [], []], [[8000, 8000], [1900, 1000], [1700]]), none, none, some ([["时间潜行者·恒动上链员"], ["巨斧袭击者"],
      ["冰"], [], ["冰"], [], ["时间潜行者表圈潜艇"], [], [], []], [[8000, 8000], [1900], [1700]]), none,
      some ([["时间潜行者·恒动上链员", "时间潜行者·表冠操作员"], ["巨斧袭击者"], ["冰"], [], ["冰"], [], ["时间潜行者表圈潜艇"], [], [], []],
      [[8000, 8000], [1900, 1800], [1700]]), none, some ([["时间潜行者·恒动上链员", "时间潜行者摆轮救生艇"], ["巨斧袭击者"], [],
      ["红色独眼巨人"], ["冰", "时间潜行者·表冠操作员"], [], [], [], [], []], [[8000, 8000], [1900, 800], [1700]]),
      some ([["时间潜行者·表冠操作员"], ["巨斧袭击者"], ["时间潜行者摆轮救生艇", "冰", "小龙"], ["红色独眼巨人"], ["冰"], [], [], [],
      ["时间潜行者·恒动上链员"], []], [[8000, 8000], [1800], [1700]]), none, none, some ([[], [], [], ["红色独眼巨人"], ["冰",
      "时间潜行者·表冠操作员"], [], ["时间潜行者摆轮救生艇"], ["巨斧袭击者"], [], []], [[8000, 8000], [], []])] := by decide +kernel

/-- 冰结界的随身：以自己场上 1 只 3 星以上的水属性怪兽为对象，那只怪兽的等级下降 2 星，从墓地特殊召唤。其他属性的怪兽、2 星的怪兽不行；送去墓地的回合不能发动，1 回合只能用 1 次。把自己解放，
从手卡特殊召唤 1 只 5 星以上的「冰结界」怪兽 -/
theorem puzzle860_zuijin_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.me.monsters.map (·.level)]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let k := zuijinOfTheIceBarrier; let x := frostosaurus.toMonster; let y := opticlops.toMonster;
    let g := daiSojoOfTheIceBarrier;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := [k], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let r := fun i => [Action.rise true 0 (m i)] ++ p;
    [see (s [] [k] [x, y]) (r 0), see (s [] [k] [x, y]) (r 1),
      see (s [g] [k] [x, y]) (r 0 ++ [.ignite 2 [2] none] ++ p ++ [.choose (some (.hand 0 false))]),
      see (s [foolishBurial] [] [x, y]) ([.activate 0 none] ++ p ++ [.choose (some (.deck 0 false))] ++ r 0),
      see (s [] [k, k] [x, y]) (r 0 ++ r 0), see (s [] [k] [donTurtle.toMonster, y]) (r 0),
      see (s [] [k] [k.toMonster]) (r 0)] =
    [some ([["冰霜腕龙", "红色独眼巨人", "冰结界的随身"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [2600, 1800, 500],
      [1700], [4, 4, 2]]), none, some ([["冰霜腕龙", "红色独眼巨人", "冰结界的大僧正"], ["巨斧袭击者"], [], [], [], [], ["冰结界的随身"],
      []], [[8000, 8000], [2600, 1800, 1600], [1700], [4, 4, 6]]), none, none, some ([["首领龟", "红色独眼巨人",
      "冰结界的随身"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [1100, 1800, 500], [1700], [1, 4, 2]]),
      none] := by decide +kernel

/-- 魔圣骑士 兰斯洛特：把自己场上 1 只表侧表示的光属性通常怪兽送去墓地，从手卡·墓地特殊召唤，效果怪兽、里侧表示的怪兽不行，自己场上已经有 1 只的话也不行；解放 1 只「圣骑士」怪兽，把卡组 1 张「圣剑」卡加入手卡。
毛兽之王：解放自己场上 1 只表侧表示的「毛扎」，从手卡·墓地特殊召唤，场上已经有 1 只的话不行，对方场上的也算。阳炎兽 狮鹫：对方场上有怪兽，自己的场上·墓地没有炎属性以外的怪兽才能从手卡特殊召唤，对方不能把它作为效果的对象 -/
theorem puzzle860_tribute_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let k := ignobleKnightOfBlackLaundsallyn; let n := kingOfTheBeasts; let w := hazyFlameGriffin;
    let a := nobleKnightArtorigus.toMonster; let j := nobleKnightJoan.toMonster; let o := moja.toMonster;
    let s := fun (h g : List Card) (a e : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := [hyo, nobleArmsExcaliburn], spellTraps := [v] }
        { monsters := e, spellTraps := [v] };
    let r := fun g i => [Action.rise g 0 none [i]] ++ p; let x := axeRaider.toMonster;
    let c := [Action.choose (some (.deck 1 false))];
    [see (s [k] [] [a, j] [x]) (r false 0), see (s [k] [] [a, j] [x]) (r false 1),
      see (s [] [k] [a, j] [x]) (r true 0 ++ [.ignite 1 [0] none] ++ p ++ c),
      see (s [k] [] [a, k.toMonster] [x]) (r false 0),
      see (s [k] [] [nobleKnightArtorigus.toMonster .faceDown] [x]) (r false 0),
      see (s [n] [] [o] [x]) (r false 0), see (s [] [n] [o, x] [x]) (r true 0), see (s [n] [] [o, x] [x]) (r false 1),
      see (s [n] [] [o] [n.toMonster]) (r false 0), see (s [n] [] [moja.toMonster .faceDown] [x]) (r false 0),
      see (s [w] [] [] [x]) ([.proc 0 false []] ++ p), see (s [w] [] [] []) [.proc 0 false []],
      see (s [w] [hyo] [] [x]) [.proc 0 false []], see (s [w] [] [a] [x]) [.proc 0 false []],
      see (s [w] [] [shiranuiSmith.toMonster] [x]) ([.proc 0 false [], .pass, .activateSet 0 (m 1)]),
      see (s [w] [] [shiranuiSmith.toMonster] [x]) ([.proc 0 false [], .pass, .activateSet 0 (m 0)] ++ p)] =
    [some ([["圣骑士 贞德", "魔圣骑士 兰斯洛特"], ["巨斧袭击者"], ["圣骑士 阿托利斯"], [], [], []], [[8000, 8000], [1900, 2000],
      [1700]]), none, some ([["魔圣骑士 兰斯洛特"], ["巨斧袭击者"], ["圣骑士 阿托利斯", "圣骑士 贞德"], [], ["圣剑 断钢湖中剑"], []], [[8000,
      8000], [2000], [1700]]), none, none, some ([["毛兽之王"], ["巨斧袭击者"], ["毛扎"], [], [], []], [[8000, 8000],
      [2500], [1700]]), some ([["巨斧袭击者", "毛兽之王"], ["巨斧袭击者"], ["毛扎"], [], [], []], [[8000, 8000], [1700, 2500],
      [1700]]), none, none, none, some ([["阳炎兽 狮鹫"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [200], [1700]]),
      none, none, none, none, some ([["阳炎兽 狮鹫"], ["巨斧袭击者"], [], ["强制脱出装置"], ["不知火的锻师"], []], [[8000, 8000],
      [200], [1700]])] := by decide +kernel

/-- 提斯蒂娜之还仔：以自己场上 1 只其他名字的表侧表示的「提斯蒂娜」怪兽为对象，从手卡特殊召唤，等级变成和那只怪兽相同；在墓地的时候，变成自己场上 1 只水族超量怪兽的超量素材。同名卡的每个效果 1 回合只能用 1 次 -/
theorem puzzle860_level_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
         t.me.monsters.map (·.level), t.me.monsters.map (·.xyzMats.length)]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let k := returnedOfTheTistina; let n := houndOfTheTistina;
    let x := { leviairTheSeaDragon.toMonster with sp := some .extra };
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, extra := [leviairTheSeaDragon], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let r := fun i => [Action.rise false 0 (m i)] ++ p; let g := fun i => [Action.activateGrave 0 (m i)] ++ p;
    [see (s [k] [] [n.toMonster, hyo.toMonster]) (r 0), see (s [k] [] [n.toMonster, hyo.toMonster]) (r 1),
      see (s [k] [] [k.toMonster]) (r 0), see (s [k] [] [n.toMonster .faceDown]) (r 0),
      see (s [k, k] [] [n.toMonster]) (r 0 ++ r 0),
      see (s [] [k, hyo] [x]) (g 0), see (s [] [k] [hyo.toMonster]) (g 0), see (s [] [k, k] [x]) (g 0 ++ g 0)] =
    [some ([["提斯蒂娜之猎犬", "冰", "提斯蒂娜之还仔"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [1800, 800, 500], [1700],
      [4, 3, 4], [0, 0, 0]]), none, none, none, none, some ([["虚空海龙 利维艾尔"], ["巨斧袭击者"], ["冰"], [], [], []],
      [[8000, 8000], [1800], [1700], [0], [1]]), none, none] := by decide +kernel

/-- 龙骑兵团-双始龙：从手卡丢弃，把卡组 1 张「龙之溪谷」加入手卡；自己场上有「龙骑兵团」怪兽才能从墓地特殊召唤。同名卡的每个效果 1 回合只能用 1 次，两个效果可以各用 1 次 -/
theorem puzzle860_remus_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := dragunityRemus; let n := dragunityTribus.toMonster; let x := axeRaider.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := [hyo, dragonRavine],
        extra := [armadesKeeperOfBoundaries, dragunityKnightGaeDearg], spellTraps := [v] }
      { monsters := [x], spellTraps := [v] };
    let a := [Action.activate 0 none] ++ p; let r := [Action.rise true 0 none] ++ p;
    [see (s [k] [] [x]) (a ++ c 1), see (s [k] [] [x]) (a ++ c 0),
      see (s [k, k] [] [x]) (a ++ c 1 ++ [.activate 0 none]), see (s [] [k] [n]) r, see (s [] [k] [x]) r,
      see (s [k] [] [n]) (a ++ c 1 ++ r),
      see (s [] [k, k] [n]) (r ++ r)] =
    [some ([["巨斧袭击者"], ["巨斧袭击者"], ["龙骑兵团-双始龙"], [], ["龙之溪谷"], [], [], []], [[8000, 8000], [1700], [1700]]),
      none, none, some ([["龙骑兵团-军事官", "龙骑兵团-双始龙"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [500,
      800], [1700]]), none, some ([["龙骑兵团-军事官", "龙骑兵团-双始龙"], ["巨斧袭击者"], [], [], ["龙之溪谷"], [], [], []], [[8000,
      8000], [500, 800], [1700]]), none] := by decide +kernel

/-- 龙骑兵团-双始龙：用了从墓地特殊召唤的效果的回合，自己只能从额外卡组特殊召唤龙族怪兽；只能作为「龙骑兵团」同调怪兽的同调素材，同样是 2 星的银河海蛇可以作为其他同调怪兽的素材 -/
theorem puzzle860_oath_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := dragunityRemus; let n := dragunityDarkspear.toMonster; let x := opticlops.toMonster;
    let y := harpieLady.toMonster; let q := galaxySerpent.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g,
        extra := [scrapArchfiend, dragunityKnightGaeDearg, gaiaKnightTheForceOfEarth], spellTraps := [v] }
      { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let u := [Action.summon 0 []] ++ p; let r := [Action.rise true 0 none] ++ p;
    let e := fun i m => [Action.extraSummon i m false .main];
    [see (s [] [] [n, x]) (e 0 [0, 1] ++ p), see (s [] [k] [n, x]) (r ++ e 0 [0, 1]),
      see (s [] [k] [n, y]) (r ++ e 1 [1, 2] ++ p),
      see (s [k] [] [x]) (u ++ e 2 [0, 1]), see (s [k] [] [y]) (u ++ e 1 [0, 1] ++ p),
      see (s [] [] [q, x]) (e 2 [0, 1] ++ p)] =
    [some ([["废铁死亡恶魔"], ["巨斧袭击者"], ["龙骑兵团-黑枪龙", "红色独眼巨人"], [], [], []], [[8000, 8000], [2700], [1700]]), none,
      some ([["龙骑兵团-黑枪龙", "龙骑兵团骑士-赤枪龙骑士"], ["巨斧袭击者"], ["鹰身女郎"], [], ["龙骑兵团-双始龙"], []], [[8000, 8000], [1000,
      2400], [1700]]), none, some ([["龙骑兵团骑士-赤枪龙骑士"], ["巨斧袭击者"], ["鹰身女郎", "龙骑兵团-双始龙"], [], [], []], [[8000,
      8000], [2400], [1700]]), some ([["大地之骑士 盖亚骑士"], ["巨斧袭击者"], ["银河海蛇", "红色独眼巨人"], [], [], []], [[8000, 8000],
      [2600], [1700]])] := by decide +kernel

/-- 月光黄鼬：以自己场上 1 张其他名字的「月光」卡为对象，回到手卡以后，从手卡·墓地守备表示特殊召唤，1 回合只能用 1 次。以融合怪兽为对象的话，那只怪兽回到额外卡组，没有加入手卡，这张卡就不特殊召唤 -/
theorem puzzle860_return_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.banished, t.opp.banished, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let k := lunalightYellowMarten; let x := { lunalightLeoDancer.toMonster with sp := some .extra };
    let y := lunalightBlueCat.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, spellTraps := [v] }
      { monsters := [cosmoQueen.toMonster], spellTraps := [v] };
    let r := fun g i => [Action.rise g 0 (m i)] ++ p;
    [see (s [k] [] [x, y]) (r false 0), see (s [k] [] [x, y]) (r false 1), see (s [] [k] [x, y]) (r true 0),
      see (s [] [k] [x, y]) (r true 1 ++ [.activateSet 0 (m 1)] ++ p),
      see (s [k] [] [k.toMonster]) (r false 0), see (s [k, k] [] [x, y]) (r false 0 ++ r false 0)] =
    [some ([["月光苍猫"], ["宇宙女王"], [], [], ["月光黄鼬"], [], [], [], ["月光舞狮子姬"], []], [[8000, 8000], [1600], [2900],
      [1]]), some ([["月光舞狮子姬", "月光黄鼬"], ["宇宙女王"], [], [], ["月光苍猫"], [], [], [], [], []], [[8000, 8000], [3500,
      800], [2900], [1, 0]]), some ([["月光苍猫"], ["宇宙女王"], ["月光黄鼬"], [], [], [], [], [], ["月光舞狮子姬"], []], [[8000,
      8000], [1600], [2900], [1]]), some ([["月光舞狮子姬"], ["宇宙女王"], ["强制脱出装置"], [], ["月光苍猫"], [], ["月光黄鼬"], [], [],
      []], [[8000, 8000], [3500], [2900], [1]]), none, none] := by decide +kernel

/-- 方程式运动员下压力：自己场上 1 只「方程式运动员」怪兽的等级上升 2 星，作为同调素材的时候也按上升以后的等级算，其他怪兽不行。把墓地的这张卡除外也有同样的效果，送去墓地的回合不能发动。两个效果 1 回合各能用 1 次 -/
theorem puzzle860_downforce_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.me.monsters.map (·.level)]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let k := fADownforce; let n := fAAutoNavigator.toMonster; let x := opticlops.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g,
        extra := [armadesKeeperOfBoundaries, scrapArchfiend], spellTraps := [v] }
      { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let a := fun i => [Action.activate 0 (m i)] ++ p; let g := [Action.activateGrave 0 (m 0)] ++ p;
    let e := fun i => [Action.extraSummon i [0, 1] false .main];
    [see (s [k] [] [n, x]) (e 0 ++ p), see (s [k] [] [n, x]) (e 1), see (s [k] [] [n, x]) (a 0 ++ e 0),
      see (s [k] [] [n, x]) (a 0 ++ e 1 ++ p), see (s [k] [] [n, x]) (a 1),
      see (s [] [k] [n, x]) (g ++ e 1 ++ p), see (s [k] [] [n, x]) (a 0 ++ g), see (s [k] [k] [n, x]) (a 0 ++ g),
      see (s [k, k] [] [n, x]) (a 0 ++ a 0), see (s [] [k, k] [n, x]) (g ++ g)] =
    [some ([["幻层守护者 阿玛迪斯"], ["巨斧袭击者"], ["方程式运动员车载导航仪", "红色独眼巨人"], [], [], []], [[8000, 8000], [2300], [1700],
      [5]]), none, none, some ([["废铁死亡恶魔"], ["巨斧袭击者"], ["方程式运动员下压力", "方程式运动员车载导航仪", "红色独眼巨人"], [], [], []],
      [[8000, 8000], [2700], [1700], [7]]), none, some ([["废铁死亡恶魔"], ["巨斧袭击者"], ["方程式运动员车载导航仪", "红色独眼巨人"], [],
      ["方程式运动员下压力"], []], [[8000, 8000], [2700], [1700], [7]]), none, some ([["方程式运动员车载导航仪", "红色独眼巨人"],
      ["巨斧袭击者"], ["方程式运动员下压力"], [], ["方程式运动员下压力"], []], [[8000, 8000], [0, 1800], [1700], [5, 4]]), none,
      none] := by decide +kernel

end YuGiOh.Puzzles
