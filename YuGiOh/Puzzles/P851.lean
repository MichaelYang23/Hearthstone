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

/-! ## 残局 861：圣座天嗣 坐天使

自己手卡有圣座天嗣 坐天使（攻 1500；原本是天使族·地属性的怪兽从自己的手卡·场上送去墓地的场合，从手卡特殊召唤）和恶魔召唤（攻 2500，6 星），场上有姆多拉（攻 1500，地属性·天使族；
自己墓地每有 1 只天使族怪兽上升 200）和冰（攻 800）。对方场上有钻石龙（攻 2100）。

召唤恶魔召唤的时候解放攻击力更高的姆多拉，坐天使就会出场：400 + 800 + 1500。解放冰的话只有 1900。 -/

def puzzle861 (lp : Nat) : State :=
  State.setup
    { hand := [thronTheDisciplinedAngel, summonedSkull], monsters := [mudora.toMonster, hyo.toMonster] }
    { lp, monsters := [hyozanryu.toMonster] }

theorem puzzle861_line :
    (puzzle861 2700).isLethal [.summon 1 [0], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle861_wins : (puzzle861 2700).Wins := by win_search

theorem puzzle861_lp2701 : ¬ (puzzle861 2701).Wins := by no_win_search

/-- 圣座天嗣 坐天使：原本是天使族·地属性的怪兽从自己的手卡·场上送去墓地的场合，从手卡特殊召唤。被效果破坏、为召唤而解放、作为代价丢弃都可以，里侧表示的也可以；其他种族、属性的怪兽，对方的怪兽，从卡组送去墓地的都不行，
1 回合只能用 1 次 -/
theorem puzzle861_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let r := [Action.trigger 0 none] ++ p;
    let k := thronTheDisciplinedAngel; let n := mudora.toMonster; let y := axeRaider.toMonster;
    let d := offeringsToTheDoomed;
    let s := fun (h : List Card) (a e : List Monster) (t : List SetCard) => State.setup
      { hand := h, monsters := a, deck := [hyo, keldo], spellTraps := t } { monsters := e, spellTraps := [v] };
    let b := [Action.toBattle] ++ p; let w := fun j => [Action.activateSet 0 (some (.monster .opp 0)) [j]] ++ p;
    let q := [raigekiBreak.toSet];
    [see (s [d, k] [n, y] [y] [v]) (o 0 ++ r), see (s [d, k] [n, y] [y] [v]) (o 1 ++ r),
      see (s [d, k] [n] [n] [v]) ([.activate 0 (some (.monster .opp 0))] ++ p ++ r),
      see (s [foolishBurial, k] [] [y] [v]) ([.activate 0 none] ++ p ++ c 1 ++ r),
      see (s [keldo, k] [] [y] q) (w 0 ++ r), see (s [dunamesDarkWitch, k] [] [y] q) (w 0 ++ r),
      see (s [summonedSkull, k] [mudora.toMonster .faceDown] [y] [v]) ([.summon 0 [0], .trigger 0 none] ++ p),
      see (s [d, d, k, k] [n, n] [y] [v]) (o 0 ++ r), see (s [d, d, k, k] [n, n] [y] [v]) (o 0 ++ r ++ o 0 ++ r),
      see (s [k] [n] [cosmoQueen.toMonster] [v]) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ r)] =
    [some ([["巨斧袭击者", "圣座天嗣 坐天使"], ["巨斧袭击者"], ["姆多拉", "给死者的供物"], [], [], []], [[8000, 8000], [1700, 1500],
      [1700]]), none, none, none, some ([["圣座天嗣 坐天使"], [], ["凯尔多", "雷破"], ["巨斧袭击者"], [], []], [[8000, 8000],
      [1500], []]), none, some ([["恶魔召唤", "圣座天嗣 坐天使"], ["巨斧袭击者"], ["姆多拉"], [], [], []], [[8000, 8000], [2500,
      1500], [1700]]), some ([["姆多拉", "圣座天嗣 坐天使"], ["巨斧袭击者"], ["姆多拉", "给死者的供物"], [], ["给死者的供物", "圣座天嗣 坐天使"],
      []], [[8000, 8000], [1700, 1500], [1700]]), none, none] := by decide +kernel

/-- 转生炎兽 灯火美洲豹（密码 56003780）的替身：转生炎兽 羚羊看见它从卡组送去墓地。

导入不了（在「转生炎兽」连接怪兽所连接区特殊召唤的效果），这里写了贯穿伤害，没有写那个效果。 -/
def salamangreatJackJaguar : Card :=
  { name := "转生炎兽 灯火美洲豹",
    kind := .monster { level := 4, atk := 1800, dfn := 1200, race := .cyberse, attr := .fire, piercing := true },
    series := ["Salamangreat"] }

/-! ## 残局 862：守护龙 加尔米德

自己手卡和墓地各有 1 只守护龙 加尔米德（攻 1600；通常怪兽被送去自己墓地的场合，从手卡特殊召唤；在墓地的时候，把手卡 1 只龙族怪兽送去墓地可以加入手卡），手卡还有钻石龙（攻 2100，7 星，龙族的通常怪兽），场上有双生精灵
（攻 1900）。对方场上有牛头人（攻 1700）。

把钻石龙送去墓地，墓地的加尔米德加入手卡，手卡的加尔米德同时特殊召唤，再召唤另一只：200 + 1600 + 1600。 -/

def puzzle862 (lp : Nat) : State :=
  State.setup
    { hand := [guardragonGarmides, hyozanryu], grave := [guardragonGarmides], monsters := [geminiElf.toMonster] }
    { lp, monsters := [battleOx.toMonster] }

theorem puzzle862_line :
    (puzzle862 3400).isLethal [.activateGrave 0 none [1], .pass, .pass, .trigger 0 none, .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle862_wins : (puzzle862 3400).Wins := by win_search

theorem puzzle862_lp3401 : ¬ (puzzle862 3401).Wins := by no_win_search

/-- 守护龙 加尔米德：通常怪兽被送去自己墓地的场合，从手卡特殊召唤，从场上、从卡组、作为代价从手卡都可以，效果怪兽、去了对方墓地的不行。在墓地的时候，把手卡 1 只龙族怪兽送去墓地，可以加入手卡，其他种族的不行。
两个效果 1 回合各能用 1 次 -/
theorem puzzle862_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let r := [Action.trigger 0 none] ++ p;
    let k := guardragonGarmides; let n := geminiElf.toMonster; let y := apeFighter.toMonster;
    let d := offeringsToTheDoomed;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [apeFighter, hyo], spellTraps := [v] }
        { monsters := [axeRaider.toMonster, celticGuardian.toMonster], spellTraps := [v] };
    let g := fun i => [Action.activateGrave 0 none [i]] ++ p;
    [see (s [d, k] [] [n, y]) (o 0 ++ r), see (s [d, k] [] [n, y]) (o 1 ++ r),
      see (s [d, k] [] [n]) ([.activate 0 (some (.monster .opp 1))] ++ p ++ r),
      see (s [foolishBurial, k] [] [n]) ([.activate 0 none] ++ p ++ c 1 ++ r),
      see (s [hyozanryu, hyo] [k] [n]) (g 0), see (s [hyozanryu, hyo] [k] [n]) (g 1),
      see (s [hyozanryu, k] [k] [n]) (g 0 ++ r), see (s [hyozanryu, hyozanryu] [k, k] [n]) (g 0 ++ g 0),
      see (s [d, d, k, k] [] [n, n]) (o 0 ++ r ++ o 0 ++ r)] =
    [some ([["战士猿", "守护龙 加尔米德"], ["巨斧袭击者", "精灵剑士"], ["双生精灵", "给死者的供物"], [], [], []], [[8000, 8000], [1900,
      1600], [1700, 1400]]), none, none, some ([["双生精灵", "守护龙 加尔米德"], ["巨斧袭击者", "精灵剑士"], ["冰", "愚蠢的埋葬"], [],
      [], []], [[8000, 8000], [1900, 1600], [1700, 1400]]), some ([["双生精灵"], ["巨斧袭击者", "精灵剑士"], ["钻石龙"], [],
      ["冰", "守护龙 加尔米德"], []], [[8000, 8000], [1900], [1700, 1400]]), none, some ([["双生精灵", "守护龙 加尔米德"],
      ["巨斧袭击者", "精灵剑士"], ["钻石龙"], [], ["守护龙 加尔米德"], []], [[8000, 8000], [1900, 1600], [1700, 1400]]), none,
      none] := by decide +kernel

/-- 转生炎兽 羚羊：其他名字的「转生炎兽」怪兽被送去自己墓地的场合，从手卡特殊召唤，同名卡、「转生炎兽」魔法卡、对方的怪兽都不行；召唤·特殊召唤的场合，把卡组 1 张其他名字的「转生炎兽」卡送去墓地，魔法卡也可以。
两个效果 1 回合各能用 1 次 -/
theorem puzzle862_gazelle_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let r := [Action.trigger 0 none] ++ p;
    let k := salamangreatGazelle; let n := salamangreatJackJaguar; let f := [Action.activate 0 none] ++ p;
    let u := [Action.summon 0 [], .trigger 0 none] ++ p;
    let s := fun (h : List Card) (a e : List Monster) => State.setup
      { hand := h, monsters := a, deck := [n, hyo, k, fusionOfFire], spellTraps := [v] }
        { monsters := e, spellTraps := [v] };
    let x := axeRaider.toMonster;
    [see (s [foolishBurial, k] [] [x]) (f ++ c 0 ++ r ++ r ++ c 2),
      see (s [foolishBurial, k] [] [x]) (f ++ c 0 ++ r ++ r ++ c 0),
      see (s [foolishBurial, k] [] [x]) (f ++ c 0 ++ r ++ r ++ c 1),
      see (s [foolishBurial, k] [] [x]) (f ++ c 1 ++ r),
      see (s [foolishBurial, k] [] [x]) (f ++ c 2 ++ r), see (s [k, k] [] [x]) (u ++ c 0 ++ r),
      see (s [k, k] [] [x]) (u ++ c 3 ++ r), see (s [k, k] [] [x]) (u ++ c 0 ++ r ++ r),
      see (s [offeringsToTheDoomed, k] [n.toMonster] [n.toMonster]) (o 0 ++ r),
      see (s [offeringsToTheDoomed, k] [n.toMonster] [n.toMonster])
        ([.activate 0 (some (.monster .opp 0))] ++ p ++ r)] =
    [some ([["转生炎兽 羚羊"], ["巨斧袭击者"], ["转生炎兽 灯火美洲豹", "愚蠢的埋葬", "炽焰融合"], [], [], []], [[8000, 8000], [1500],
      [1700]]), none, none, none, none, some ([["转生炎兽 羚羊", "转生炎兽 羚羊"], ["巨斧袭击者"], ["转生炎兽 灯火美洲豹"], [], [], []],
      [[8000, 8000], [1500, 1500], [1700]]), none, none, some ([["转生炎兽 羚羊"], ["转生炎兽 灯火美洲豹"], ["转生炎兽 灯火美洲豹",
      "给死者的供物"], [], [], []], [[8000, 8000], [1500], [1800]]), none] := by decide +kernel

/-- 水龙星-赑屃（密码 2095764）的替身：光龙星-螭吻看见它被破坏。

导入不了（对方回合的同调召唤），这里只写卡名和数值。 -/
def bixiWaterOfTheYangZing : Card :=
  { name := "水龙星-赑屃",
    kind := .monster { level := 2, atk := 0, dfn := 2000, race := .wyrm, attr := .water },
    series := ["Yang Zing"] }

/-- 毒之魔妖-土蜘蛛（密码 77092311）的替身：丽之魔妖-妲姬和毒之魔妖-束胫看见它的同调怪兽。

导入不了（7 星的同调怪兽被破坏时把自己特殊召唤），这里没有写在墓地的那两个效果。 -/
def tsuchigumoThePoisonousMayakashi : Card :=
  { name := "毒之魔妖-土蜘蛛",
    kind := .monster
      { level := 5, atk := 2000, dfn := 1800, race := .zombie, attr := .earth, sole := .own,
        extra := some (.synchro {} {} true) },
    series := ["Mayakashi"] }

/-! ## 残局 863：乐天祸 卡尔克拉格拉

自己手卡有乐天祸 卡尔克拉格拉（攻 2600；自己场上表侧表示的地属性怪兽被战斗或者对方的效果破坏的场合，从手卡特殊召唤，那之后可以把卡组 1 只怪兽送去墓地），场上有姆多拉（攻 1500，地属性·天使族；
自己墓地每有 1 只天使族怪兽上升 200）和精灵剑士（攻 1400，地属性），卡组有圣精灵（魔法师族）和神力女武神（天使族）。对方场上有恶魔召唤（攻 2500）。

精灵剑士先撞上恶魔召唤被破坏，叫出卡尔克拉格拉，把神力女武神送去墓地，姆多拉变成 1700：100 + 1700。 -/

def puzzle863 (lp : Nat) : State :=
  State.setup
    { hand := [cataclysmicCrustedCalcifida], monsters := [mudora.toMonster, celticGuardian.toMonster],
      deck := [mysticalElf, dunamesDarkWitch] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle863_line :
    (puzzle863 1800).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)), .attack 1 (some 0), .pass, .pass, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle863_wins : (puzzle863 1800).Wins := by win_search

theorem puzzle863_lp1801 : ¬ (puzzle863 1801).Wins := by no_win_search

/-- 乐天祸 卡尔克拉格拉：自己场上表侧表示的地属性怪兽被战斗或者对方的效果破坏的场合，从手卡特殊召唤，那之后可以把卡组 1 只怪兽送去墓地，不送也可以，魔法卡不行。被自己的效果破坏的，里侧表示的，其他属性的都不行，
1 回合只能用 1 次 -/
theorem puzzle863_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let r := [Action.trigger 0 none] ++ p;
    let k := cataclysmicCrustedCalcifida; let n := mudora.toMonster; let x := opticlops.toMonster;
    let y := cosmoQueen.toMonster; let d := offeringsToTheDoomed;
    let s := fun (h : List Card) (a : List Monster) (u : List SetCard) => State.setup
      { hand := h, monsters := a, deck := [hinotama, keldo], spellTraps := [v] }
        { hand := [hyo], monsters := [y, y], spellTraps := u };
    let f := b ++ [.attack 0 (some 0)] ++ p ++ p;
    let g := [Action.activate 0 none, .activateSet 0 (some (.monster .mine 0)) [0]] ++ p;
    let q := [raigekiBreak.toSet];
    [see (s [k] [n] [v]) (f ++ r ++ c 1), see (s [k] [n] [v]) (f ++ r ++ [.choose none]),
      see (s [k] [n] [v]) (f ++ r ++ c 0), see (s [k] [x] [v]) (f ++ r), see (s [d, k] [n] [v]) (o 0 ++ r),
      see (s [hinotama, k] [n] q) (g ++ r ++ [.choose none]),
      see (s [hinotama, k] [mudora.toMonster .faceDown] q) (g ++ r),
      see (s [k, k] [n, n] [v]) (f ++ r ++ [.choose none, .attack 0 (some 0)] ++ p ++ p ++ r)] =
    [some ([["乐天祸 卡尔克拉格拉"], ["宇宙女王", "宇宙女王"], ["姆多拉", "凯尔多"], [], [], ["冰"]], [[6600, 8000], [2600], [2900,
      2900]]), some ([["乐天祸 卡尔克拉格拉"], ["宇宙女王", "宇宙女王"], ["姆多拉"], [], [], ["冰"]], [[6600, 8000], [2600], [2900,
      2900]]), none, none, none, some ([["乐天祸 卡尔克拉格拉"], ["宇宙女王", "宇宙女王"], ["姆多拉", "火球"], ["冰", "雷破"], [], []],
      [[8000, 7500], [2600], [2900, 2900]]), none, none] := by decide +kernel

/-- 毒之魔妖-束胫：自己其他的「魔妖」怪兽被战斗或者对方的效果破坏的场合，从墓地特殊召唤，被自己的效果破坏的不行；自己场上只能有 1 只表侧表示存在，已经有的话不能出场。发动的回合，自己只能从额外卡组特殊召唤「魔妖」怪兽，
在那之前已经特殊召唤过别的怪兽的话不能发动 -/
theorem puzzle863_mayakashi_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let r := [Action.trigger 0 none] ++ p;
    let k := tsukahagiThePoisonousMayakashi;
    let n := { tsuchigumoThePoisonousMayakashi.toMonster with sp := some .extra }; let y := cosmoQueen.toMonster;
    let x := opticlops.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a,
        extra := [tsuchigumoThePoisonousMayakashi, gaiaKnightTheForceOfEarth], spellTraps := [v] }
      { monsters := [y], spellTraps := [v] };
    let f := b ++ [.attack 0 (some 0)] ++ p ++ p; let z := armoredZombie.toMonster;
    let e := fun i l => [Action.extraSummon i l false .main];
    [see (s [] [k] [n]) (f ++ r), see (s [] [k] [x]) (f ++ r), see (s [] [k] [n, k.toMonster]) (f ++ r),
      see (s [offeringsToTheDoomed] [k] [n]) (o 0 ++ r),
      see (s [] [k] [n, x, z]) (f ++ r ++ [.toMain2] ++ e 1 [0, 2]),
      see (s [] [k] [n, x, z]) (f ++ r ++ [.toMain2] ++ e 0 [1, 2] ++ p),
      see (s [] [] [k.toMonster, x]) (e 1 [0, 1] ++ p),
      see (s [] [k] [n, darkResonator.toMonster, z]) (e 1 [1, 2] ++ p ++ f ++ r)] =
    [some ([["毒之魔妖-束胫"], ["宇宙女王"], ["毒之魔妖-土蜘蛛"], []], [[7100, 8000, 0], [0], [2900]]), none, none, none, none,
      some ([["红色独眼巨人", "毒之魔妖-土蜘蛛"], ["宇宙女王"], ["毒之魔妖-土蜘蛛", "铠武者僵尸", "毒之魔妖-束胫"], []], [[7100, 8000, 1], [1800,
      2000], [2900]]), some ([["大地之骑士 盖亚骑士"], ["宇宙女王"], ["毒之魔妖-束胫", "红色独眼巨人"], []], [[8000, 8000, 0], [2600],
      [2900]]), none] := by decide +kernel

/-- 光龙星-螭吻：自己场上的「龙星」怪兽被战斗·效果破坏送去墓地时，从墓地特殊召唤，从场上离开的话除外；自己场上的这张卡被破坏送去墓地时，从卡组特殊召唤 1 只其他的「龙星」怪兽，同名卡不行。
两个效果合起来 1 回合只能用 1 次 -/
theorem puzzle863_chiwen_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let r := [Action.trigger 0 none] ++ p;
    let k := chiwenLightOfTheYangZing; let n := bixiWaterOfTheYangZing.toMonster; let y := axeRaider.toMonster;
    let d := offeringsToTheDoomed;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [hyo, bixiWaterOfTheYangZing, k], spellTraps := [v] }
        { monsters := [cosmoQueen.toMonster], spellTraps := [v] };
    let f := b ++ [.attack 0 (some 0)] ++ p ++ p;
    [see (s [d] [k] [n, y]) (o 0 ++ r), see (s [d] [k] [n, y]) (o 1 ++ r), see (s [] [k] [n]) (f ++ r),
      see (s [d, d] [k] [n]) (o 0 ++ r ++ o 0), see (s [d, d] [k] [n]) (o 0 ++ r ++ o 0 ++ r),
      see (s [d] [] [k.toMonster]) (o 0 ++ r ++ c 1), see (s [d] [] [k.toMonster]) (o 0 ++ r ++ c 2),
      see (s [d] [] [k.toMonster]) (o 0 ++ r ++ c 0), see (s [d, d] [] [k.toMonster]) (o 0 ++ r ++ c 1 ++ o 0 ++ r)] =
    [some ([["巨斧袭击者", "光龙星-螭吻"], ["宇宙女王"], ["水龙星-赑屃", "给死者的供物"], [], [], []], [[8000, 8000], [1700, 0],
      [2900]]), none, some ([["光龙星-螭吻"], ["宇宙女王"], ["水龙星-赑屃"], [], [], []], [[5100, 8000], [0], [2900]]),
      some ([[], ["宇宙女王"], ["水龙星-赑屃", "给死者的供物", "给死者的供物"], [], ["光龙星-螭吻"], []], [[8000, 8000], [], [2900]]),
      none, some ([["水龙星-赑屃"], ["宇宙女王"], ["光龙星-螭吻", "给死者的供物"], [], [], []], [[8000, 8000], [0], [2900]]), none,
      none, none] := by decide +kernel

/-! ## 残局 864：魂吸收、森之狩人 黄狒狒

自己基本分只剩 500，场上有表侧表示的魂吸收（每有 1 张卡被除外，自己回复 500）、大型肉畜（攻 1800，兽族）和巨斧袭击者（攻 1700），手卡有森之狩人 黄狒狒（攻 2600；自己的兽族怪兽被战斗破坏送去墓地时，
把自己墓地 2 只兽族怪兽除外，从手卡特殊召唤）和 D.D.乌鸦（丢弃，把对方墓地 1 张卡除外），墓地有火翼飞马（兽族）。对方场上有恶魔召唤（攻 2500），墓地有白骨。

大型肉畜撞上恶魔召唤要受到 700 伤害，基本分不够。先用 D.D.乌鸦除外白骨，回复到 1000，再让大型肉畜被破坏，叫出黄狒狒：100 + 1700。 -/

def puzzle864 (lp : Nat) : State :=
  State.setup
    { lp := 500, hand := [yellowBaboonArcherOfTheForest, dDCrow],
      monsters := [greatAngus.toMonster, axeRaider.toMonster], grave := [firewingPegasus],
      spellTraps := [faceUp soulAbsorption] }
    { lp, monsters := [summonedSkull.toMonster], grave := [skullServant] }

theorem puzzle864_line :
    (puzzle864 1800).isLethal [.activate 1 (some (.grave .opp 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none [0, 2], .pass,
      .pass, .trigger 0 none, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle864_wins : (puzzle864 1800).Wins := by win_search

theorem puzzle864_lp1801 : ¬ (puzzle864 1801).Wins := by no_win_search

/-- 魊影之兆 伊克西普：鱼族怪兽被除外的场合，从手卡特殊召唤，双方的都可以，和其他卡一起被除外也可以；里侧表示除外的不知道是不是鱼族，不行。1 回合只能用 1 次 -/
theorem puzzle864_ixeep_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.banished,
          t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let r := [Action.trigger 0 none] ++ p;
    let q := fun (l : List Nat) => [Action.activate 0 (some (.graves l []))] ++ p;
    let k := ixeepOmenOfTheGhoti; let n := c7ColoredFish; let w := soulRelease;
    let s := fun (h g e l : List Card) => State.setup
      { hand := h, grave := g, deck := l, spellTraps := [v] }
        { monsters := [axeRaider.toMonster], grave := e, spellTraps := [v] };
    let x := List.replicate 12 n; let z := [Action.activate 0 (some (.graves [] [0]))] ++ p;
    [see (s [w, k] [n, hyo] [] []) (q [0] ++ r), see (s [w, k] [n, hyo] [] []) (q [1] ++ r),
      see (s [w, k] [n, hyo] [] []) (q [0, 1] ++ r), see (s [w, k] [] [n] []) (z ++ r),
      see (s [potOfDesires, k] [] [] x) ([.activate 0 none] ++ p),
      see (s [potOfDesires, k] [] [] x) ([.activate 0 none] ++ p ++ r),
      see (s [w, w, k, k] [n, n] [] []) (q [0] ++ r ++ q [0] ++ r)] =
    [some ([["魊影之兆 伊克西普"], ["巨斧袭击者"], [], [], ["彩虹鱼"], []], [[8000, 8000], [1500], [1700]]), none,
      some ([["魊影之兆 伊克西普"], ["巨斧袭击者"], [], [], ["彩虹鱼", "冰"], []], [[8000, 8000], [1500], [1700]]),
      some ([["魊影之兆 伊克西普"], ["巨斧袭击者"], [], [], [], ["彩虹鱼"]], [[8000, 8000], [1500], [1700]]), some ([[],
      ["巨斧袭击者"], ["魊影之兆 伊克西普", "彩虹鱼", "彩虹鱼"], [], ["彩虹鱼", "彩虹鱼", "彩虹鱼", "彩虹鱼", "彩虹鱼", "彩虹鱼", "彩虹鱼", "彩虹鱼",
      "彩虹鱼", "彩虹鱼"], []], [[8000, 8000], [], [1700]]), none, none] := by decide +kernel

/-- 幻影骑士团 破洞鳞甲：自己墓地其他的「幻影骑士团」怪兽或者「幻影」魔法·陷阱卡被除外的场合，从墓地特殊召唤，同名卡也可以，从场上离开的话除外；对方墓地的卡，和自己一起被除外的话不行。丢弃 1 张手卡，
把卡组 1 张这样的卡送去墓地，这时候同名卡不行。两个效果 1 回合各能用 1 次 -/
theorem puzzle864_scales_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let r := [Action.trigger 0 none] ++ p;
    let q := fun (l : List Nat) => [Action.activate 0 (some (.graves l []))] ++ p;
    let k := thePhantomKnightsOfTornScales; let n := thePhantomKnightsOfSilentBoots;
    let l := thePhantomKnightsRankUpMagicLaunch; let w := soulRelease;
    let s := fun (h g e : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [hyo, n, k, l], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], grave := e, spellTraps := [v] };
    let f := [Action.activateGrave 1 none] ++ p ++ c 3; let i := [Action.ignite 0 [0] none] ++ p;
    let z := [Action.activate 0 (some (.graves [] [0]))] ++ p;
    [see (s [] [k, n] [] []) (f ++ r), see (s [w] [k, n, hyo] [] []) (q [1] ++ r),
      see (s [w] [k, n, hyo] [] []) (q [2] ++ r), see (s [w] [k, n, hyo] [] []) (q [0, 1] ++ r),
      see (s [w] [k, k] [] []) (q [1] ++ r), see (s [w] [k] [n] []) (z ++ r),
      see (s [w, offeringsToTheDoomed] [k, n] [] []) (q [1] ++ r ++ [.activate 0 (some (.monster .mine 0))] ++ p),
      see (s [hyo] [] [] [k.toMonster]) (i ++ c 1), see (s [hyo] [] [] [k.toMonster]) (i ++ c 3),
      see (s [hyo] [] [] [k.toMonster]) (i ++ c 2), see (s [hyo] [] [] [k.toMonster]) (i ++ c 0),
      see (s [hyo, hyo] [] [] [k.toMonster]) (i ++ c 1 ++ [.ignite 0 [0] none])] =
    [some ([["幻影骑士团 破洞鳞甲"], ["巨斧袭击者"], [], [], ["升阶魔法-幻影骑士团的出击"], [], ["幻影骑士团 无声靴"], []], [[8000, 8000], [600],
      [1700]]), some ([["幻影骑士团 破洞鳞甲"], ["巨斧袭击者"], ["冰", "魂之解放"], [], [], [], ["幻影骑士团 无声靴"], []], [[8000, 8000],
      [600], [1700]]), none, none, some ([["幻影骑士团 破洞鳞甲"], ["巨斧袭击者"], ["魂之解放"], [], [], [], ["幻影骑士团 破洞鳞甲"], []],
      [[8000, 8000], [600], [1700]]), none, some ([[], ["巨斧袭击者"], ["魂之解放", "给死者的供物"], [], [], [], ["幻影骑士团 无声靴",
      "幻影骑士团 破洞鳞甲"], []], [[8000, 8000], [], [1700]]), some ([["幻影骑士团 破洞鳞甲"], ["巨斧袭击者"], ["冰", "幻影骑士团 无声靴"], [],
      [], [], [], []], [[8000, 8000], [600], [1700]]), some ([["幻影骑士团 破洞鳞甲"], ["巨斧袭击者"], ["冰", "升阶魔法-幻影骑士团的出击"],
      [], [], [], [], []], [[8000, 8000], [600], [1700]]), none, none, none] := by decide +kernel

/-- 魂吸收：每次有卡被除外，自己回复 500 × 张数，双方的卡一起算，里侧表示除外的也算，一定发动，两张各自回复；盖放着的时候不行 -/
theorem puzzle864_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.grave, t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let r := [Action.trigger 0 none] ++ p;
    let q := fun (l : List Nat) => [Action.activate 0 (some (.graves l []))] ++ p;
    let k := { soulAbsorption.toSet with faceUp := true }; let w := soulRelease;
    let s := fun (h g e l : List Card) (a : List Monster) (t : List SetCard) => State.setup
      { hand := h, grave := g, monsters := a, deck := l, spellTraps := t }
        { monsters := [cosmoQueen.toMonster], grave := e, spellTraps := [dimensionalPrison.toSet, v] };
    let z := [Action.activate 0 (some (.graves [0, 1] [0]))] ++ p; let x := List.replicate 12 hyo;
    let f := [Action.attack 0 (some 0), .pass, .activateSet 0 none] ++ p;
    [see (s [w] [hyo, hyo] [hyo] [] [] [k, v]) (z ++ r),
      see (s [w] [hyo, hyo] [hyo] [] [] [k, k, v]) (z ++ [.trigger 0 none] ++ r),
      see (s [w] [hyo] [] [] [] [soulAbsorption.toSet, v]) (q [0] ++ r),
      see (s [potOfDesires] [] [] x [] [k, v]) ([.activate 0 none] ++ p ++ r),
      see (s [] [] [] [] [summonedSkull.toMonster] [k, v]) (b ++ f ++ r)] =
    [some ([["魂之解放"], [], ["冰", "冰"], ["冰"]], [[9500, 8000], [], [2900]]), some ([["魂之解放"], [], ["冰", "冰"],
      ["冰"]], [[11000, 8000], [], [2900]]), none, some ([["强欲而贪欲之壶"], [], ["冰", "冰", "冰", "冰", "冰", "冰", "冰",
      "冰", "冰", "冰"], []], [[13000, 8000], [], [2900]]), some ([[], ["次元幽闭"], ["恶魔召唤"], []], [[8500, 8000], [],
      [2900]])] := by decide +kernel

/-- 卖棺者：每次有怪兽卡送去对方墓地，给与对方 300 伤害，两只一起送去也只有 300。被战斗破坏的、作为代价丢弃的都算，自己的怪兽、魔法·陷阱卡不算；盖放着的时候不行 -/
theorem puzzle864_seller_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let r := [Action.trigger 0 none] ++ p;
    let k := { coffinSeller.toSet with faceUp := true }; let x := axeRaider.toMonster; let y := hyo.toMonster;
    let s := fun (h : List Card) (t u : List SetCard) => State.setup
      { hand := h, monsters := [x], spellTraps := t }
        { hand := [hyo, darkHole], monsters := [y, y], spellTraps := u };
    let w := fun i => [Action.activate 0 (some (.monster .opp i))] ++ p; let d := offeringsToTheDoomed;
    let h := [Action.activate 0 none, .activateSet 0 (some (.monster .mine 0)) [0]] ++ p;
    [see (s [darkHole] [k, v] [v]) ([.activate 0 none] ++ p ++ r), see (s [d, d] [k, v] [v]) (w 0 ++ r ++ w 0 ++ r),
      see (s [d] [k, v] [v]) (o 0 ++ r), see (s [] [k, v] [v]) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ r),
      see (s [d] [coffinSeller.toSet, v] [v]) (w 0 ++ r),
      see (s [mysticalSpaceTyphoon] [k, v] [v]) ([.activate 0 (some (.spellTrap .opp 0))] ++ p ++ r),
      see (s [hinotama] [k, v] [raigekiBreak.toSet]) (h ++ r)] =
    [some ([[], [], ["巨斧袭击者", "黑洞"], ["冰", "冰"], [], ["冰", "黑洞"]], [[8000, 7700], [], []]),
      some ([["巨斧袭击者"], [], ["给死者的供物", "给死者的供物"], ["冰", "冰"], [], ["冰", "黑洞"]], [[8000, 7400], [1700], []]),
      none, some ([["巨斧袭击者"], ["冰"], [], ["冰"], [], ["冰", "黑洞"]], [[8000, 6800], [1700], [800]]), none,
      none, some ([[], ["冰", "冰"], ["巨斧袭击者", "火球"], ["冰", "雷破"], [], ["黑洞"]], [[8000, 7200], [], [800,
      800]])] := by decide +kernel

/-- 麻痹链：卡的效果从对方卡组把卡送去墓地，给与对方 300 伤害，几张都一样，战斗伤害以后的诱发效果也算；从自己卡组送去的不行。尼罗河的恩惠：因为对方的效果把自己的手卡丢弃，回复 1000，几张都一样；手卡没有丢弃的，
自己的效果丢弃的不行 -/
theorem puzzle864_chain_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.grave, t.opp.grave, t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let r := [Action.trigger 0 none] ++ p;
    let k := { paralyzingChain.toSet with faceUp := true }; let n := { blessingsOfTheNile.toSet with faceUp := true };
    let w := needleWorm.toMonster .faceDown;
    let s := fun (h : List Card) (a : List Monster) (t u : List SetCard) => State.setup
      { hand := h, monsters := a, deck := List.replicate 7 hyo, spellTraps := t }
      { hand := [hinotama], deck := List.replicate 7 petitDragon,
        monsters := [petitDragon.toMonster], spellTraps := u };
    let f := [Action.activate 0 none] ++ p;
    let g := fun (t : Option Target) => [Action.activate 0 t, .activateSet 0 none] ++ p;
    let z := bloodSucker.toMonster;
    [see (s [] [] [k, simultaneousLoss.toSet, v] [v]) ([.activateSet 1 none] ++ p ++ r),
      see (s [] [w] [k, v] [v]) ([.changePosition 0, .trigger 0 none] ++ p ++ r),
      see (s [needlebugNest] [] [k, v] [v]) (f ++ r),
      see (s [] [z] [k, v] [v]) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ r ++ r),
      see (s [hinotama, hyo, hyo] [] [n, v] [presentCard.toSet]) (g none ++ r),
      see (s [hinotama] [] [n, v] [presentCard.toSet]) (g none ++ r),
      see (s [cardDestruction, hyo] [] [n, v] [v]) (f ++ r)] =
    [some ([["冰", "二者一两损"], ["小龙"], [], ["火球"]], [[8000, 7700], [], [600]]), some ([[], ["小龙", "小龙", "小龙", "小龙",
      "小龙"], [], ["火球"]], [[8000, 7700], [750], [600]]), none, some ([[], ["小龙", "小龙"], [], ["火球"]], [[8000,
      7000], [1300], []]), some ([["冰", "冰", "火球"], ["礼物卡"], ["冰", "冰", "冰", "冰", "冰"], ["火球"]], [[9000, 7500],
      [], [600]]), none, none] := by decide +kernel

/-- 森之狩人 黄狒狒：自己场上的兽族怪兽被战斗破坏送去墓地时，把自己墓地 2 只兽族怪兽除外，从手卡特殊召唤，被破坏的那只也可以除外。墓地不够 2 只、除外其他种族的、被破坏的是其他种族（兽战士族也不是兽族）、
被效果破坏的都不行。没有「1 回合 1 次」 -/
theorem puzzle864_baboon_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let k := yellowBaboonArcherOfTheForest; let n := battleOx.toMonster; let x := greatAngus.toMonster;
    let y := geminiElf.toMonster; let l := griffore;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, spellTraps := [v] }
        { monsters := [cosmoQueen.toMonster], spellTraps := [v] };
    let f := b ++ [.attack 0 (some 0)] ++ p ++ p; let r := fun i j => [Action.trigger 0 none [i, j]] ++ p;
    [see (s [k] [l, hyo] [x]) (f ++ r 0 2), see (s [k] [l, hyo] [x]) (f ++ r 0 1), see (s [k] [hyo] [x]) (f ++ r 0 1),
      see (s [k] [l, l] [y]) (f ++ r 0 1), see (s [k] [l, l] [n]) (f ++ r 0 1),
      see (s [offeringsToTheDoomed, k] [l, l] [x]) (o 0 ++ r 0 1),
      see (s [k, k] [l, l, l] [x, x]) (f ++ r 0 1 ++ [.attack 0 (some 0)] ++ p ++ p ++ r 0 1)] =
    [some ([["森之狩人 黄狒狒"], ["宇宙女王"], ["冰"], [], [], [], ["狮鹫兽卫", "大型肉畜"], []], [[6900, 8000], [2600], [2900]]),
      none, none, none, none, none, some ([["森之狩人 黄狒狒", "森之狩人 黄狒狒"], ["宇宙女王"], ["大型肉畜"], [], [], [], ["狮鹫兽卫",
      "狮鹫兽卫", "狮鹫兽卫", "大型肉畜"], []], [[5800, 8000], [2600, 2600], [2900]])] := by decide +kernel

/-- 莫忘催眠羊（密码 50042011）的替身：被破坏的场合，从卡组把 1 张其他的「莫忘」卡送去墓地。

导入不了（对方回合也能把自己特殊召唤，召唤成功时的融合召唤），这里没有写那两个效果。 -/
def mementotlanShleepy : Card :=
  { name := "莫忘催眠羊",
    kind := .monster
      { level := 3, atk := 800, dfn := 1000, race := .beast, attr := .earth,
        burial := some
          { how := .broke true true, grave := false, optional := true, once := true,
            effect := .dump { series := some "Memento", sort := .any, except := ["莫忘催眠羊"] } } },
    series := ["Memento"] }

/-! ## 残局 865：蔷薇少女、松果小矮人

自己手卡有小矮人橡子（1 星植物族；把手卡 1 只松果小矮人送去墓地，从手卡特殊召唤）、松果小矮人（1 星植物族；被小矮人橡子的效果送去墓地的场合，从墓地特殊召唤）、蔷薇少女（攻 800；自己场上表侧表示的植物族怪兽被送去墓地的场合，
从手卡特殊召唤）和青眼白龙（攻 3000，8 星）。对方场上有牛头人（攻 1700）。

小矮人橡子把松果小矮人一起带出来，两只正好解放召唤青眼白龙，蔷薇少女跟着出场：1300 + 800。 -/

def puzzle865 (lp : Nat) : State :=
  State.setup
    { hand := [acorno, pinecono, roseGirl, blueEyesWhiteDragon] }
    { lp, monsters := [battleOx.toMonster] }

theorem puzzle865_line :
    (puzzle865 2100).isLethal [.rise false 0 none [], .pass, .pass, .choose (some (.discard [0])),
      .trigger 0 none, .pass, .pass, .summon 1 [0, 1], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle865_wins : (puzzle865 2100).Wins := by win_search

theorem puzzle865_lp2101 : ¬ (puzzle865 2101).Wins := by no_win_search

/-- 蔷薇少女：自己场上表侧表示的植物族怪兽被送去墓地的场合，从手卡特殊召唤，为召唤而解放也可以，对方的、里侧表示的、其他种族的不行；在墓地的时候，场上有表侧表示的植物族怪兽就可以加入手卡，对方场上的也算。
两个效果合起来 1 回合只能用 1 次 -/
theorem puzzle865_rose_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let r := [Action.trigger 0 none] ++ p;
    let k := roseGirl; let n := manEater.toMonster; let y := axeRaider.toMonster; let d := offeringsToTheDoomed;
    let g := [Action.activateGrave 0 none] ++ p;
    let s := fun (h l : List Card) (a e : List Monster) => State.setup
      { hand := h, grave := l, monsters := a, spellTraps := [v] } { monsters := e, spellTraps := [v] };
    let u := [Action.summon 0 [0], .trigger 0 none] ++ p;
    [see (s [d, k] [] [n, y] [y]) (o 0 ++ r), see (s [d, k] [] [n, y] [y]) (o 1 ++ r),
      see (s [d, k] [] [n] [n]) ([.activate 0 (some (.monster .opp 0))] ++ p ++ r),
      see (s [summonedSkull, k] [] [n] [y]) u, see (s [summonedSkull, k] [] [manEater.toMonster .faceDown] [y]) u,
      see (s [] [k] [n] [y]) g, see (s [] [k] [y] [n]) g, see (s [] [k] [y] [y]) g,
      see (s [] [k] [manEater.toMonster .faceDown] [y]) g,
      see (s [d, k] [k] [n, n] [y]) (o 0 ++ r ++ g), see (s [d] [k] [n, n] [y]) (g ++ o 0 ++ r),
      see (s [k] [] [n] [cosmoQueen.toMonster]) ([.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p ++ r)] =
    [some ([["巨斧袭击者", "蔷薇少女"], ["巨斧袭击者"], ["食人花", "给死者的供物"], [], [], []], [[8000, 8000], [1700, 800], [1700]]),
      none, none, some ([["恶魔召唤", "蔷薇少女"], ["巨斧袭击者"], ["食人花"], [], [], []], [[8000, 8000], [2500, 800],
      [1700]]), none, some ([["食人花"], ["巨斧袭击者"], [], [], ["蔷薇少女"], []], [[8000, 8000], [800], [1700]]),
      some ([["巨斧袭击者"], ["食人花"], [], [], ["蔷薇少女"], []], [[8000, 8000], [1700], [800]]), none, none, none, none,
      none] := by decide +kernel

/-- 松果小矮人：被小矮人橡子的效果送去墓地的场合，从墓地特殊召唤，愚蠢的埋葬送去的、作为代价丢弃的不行。没有「1 回合 1 次」 -/
theorem puzzle865_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let r := [Action.trigger 0 none] ++ p;
    let k := pinecono; let n := acorno;
    let a := fun i j => [Action.rise false i none] ++ p ++ [.choose (some (.discard [j]))];
    let s := fun (h : List Card) (t : List SetCard) => State.setup
      { hand := h, deck := [hyo, k], spellTraps := t } { monsters := [axeRaider.toMonster], spellTraps := [v] };
    [see (s [n, k, hyo] [v]) (a 0 0), see (s [n, k, hyo] [v]) (a 0 0 ++ r),
      see (s [n, n, k, k] [v]) (a 0 1 ++ r ++ a 1 0 ++ r),
      see (s [foolishBurial] [v]) ([.activate 0 none] ++ p ++ c 1 ++ r),
      see (s [k] [raigekiBreak.toSet]) ([.activateSet 0 (some (.monster .opp 0)) [0]] ++ p ++ r)] =
    [some ([["小矮人橡子"], ["巨斧袭击者"], ["松果小矮人"], [], ["冰"], []], [[8000, 8000], [200], [1700]]), some ([["小矮人橡子",
      "松果小矮人"], ["巨斧袭击者"], [], [], ["冰"], []], [[8000, 8000], [200, 400], [1700]]), some ([["小矮人橡子", "松果小矮人",
      "小矮人橡子", "松果小矮人"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [200, 400, 200, 400], [1700]]), none,
      none] := by decide +kernel

/-- 莫忘阁楼怪：被「莫忘」怪兽的效果送去墓地的场合，从墓地特殊召唤，愚蠢的埋葬送去的不行；召唤·特殊召唤的场合，把自己墓地 1 张其他名字的「莫忘」卡加入手卡，同名卡、其他的卡不行 -/
theorem puzzle865_memento_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
let g := fun (i : Nat) => some (Target.grave .mine i);
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let r := [Action.trigger 0 none] ++ p;
    let k := mementotlanGhattic; let n := mementotlanShleepy; let d := offeringsToTheDoomed;
    let t := fun i => [Action.trigger 0 (g i)] ++ p;
    let s := fun (h l : List Card) (a : List Monster) => State.setup
      { hand := h, grave := l, monsters := a, deck := [hyo, k, n], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let u := [Action.summon 0 []];
    [see (s [d] [] [n.toMonster]) (o 0 ++ r ++ c 1 ++ r), see (s [d] [] [n.toMonster]) (o 0 ++ r ++ c 1 ++ r ++ t 0),
      see (s [d] [] [n.toMonster]) (o 0 ++ r ++ c 0), see (s [d] [] [n.toMonster]) (o 0 ++ r ++ c 2),
      see (s [foolishBurial] [] []) ([.activate 0 none] ++ p ++ c 1 ++ r), see (s [k] [n, k, hyo] []) (u ++ t 0),
      see (s [k] [n, k, hyo] []) (u ++ t 1), see (s [k] [n, k, hyo] []) (u ++ t 2)] =
    [some ([["莫忘阁楼怪"], ["巨斧袭击者"], ["莫忘催眠羊", "给死者的供物"], [], [], []], [[8000, 8000], [550], [1700]]),
      some ([["莫忘阁楼怪"], ["巨斧袭击者"], ["给死者的供物"], [], ["莫忘催眠羊"], []], [[8000, 8000], [550], [1700]]), none, none,
      none, some ([["莫忘阁楼怪"], ["巨斧袭击者"], ["莫忘阁楼怪", "冰"], [], ["莫忘催眠羊"], []], [[8000, 8000], [550], [1700]]),
      none, none] := by decide +kernel

/-! ## 残局 866：红莲狼

自己手卡有红莲共鸣者（2 星调整；召唤的场合，从手卡特殊召唤 1 只 4 星以下的怪兽）、红莲狼（6 星；自己把「共鸣者」怪兽召唤时，从手卡特殊召唤，攻击力变成一半）和牛头人（攻 1700，4 星），额外卡组有红莲魔龙（攻 3000，
8 星）和大地之骑士 盖亚骑士（攻 2600，6 星）。对方场上有宇宙女王（攻 2900）。

两个诱发效果可以在同一条连锁里发动。红莲狼是 6 星，和红莲共鸣者同调召唤红莲魔龙，牛头人留下来直接攻击：100 + 1700。 -/

def puzzle866 (lp : Nat) : State :=
  State.setup
    { hand := [redResonator, redWarg, battleOx], extra := [redDragonArchfiend, gaiaKnightTheForceOfEarth] }
    { lp, monsters := [cosmoQueen.toMonster] }

theorem puzzle866_line :
    (puzzle866 1800).isLethal [.summon 0 [], .trigger 0 none, .trigger 0 none, .pass, .pass,
      .choose (some (.hand 0 false)), .extraSummon 0 [0, 1] false, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle866_wins : (puzzle866 1800).Wins := by win_search

theorem puzzle866_lp1801 : ¬ (puzzle866 1801).Wins := by no_win_search

/-- 丽之魔妖-妲姬：「魔妖」怪兽从额外卡组特殊召唤到自己场上时，从墓地特殊召唤，刚作为那次同调素材的也可以；其他怪兽、自己场上已经有 1 只表侧表示的话不行。发动的回合，自己只能从额外卡组特殊召唤「魔妖」怪兽 -/
theorem puzzle866_mayakashi_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let r := [Action.trigger 0 none] ++ p;
    let k := dakkiTheGracefulMayakashi; let z := armoredZombie.toMonster; let x := opticlops.toMonster;
    let w := darkResonator.toMonster; let u := redResonator.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a,
        extra := [tsuchigumoThePoisonousMayakashi, gaiaKnightTheForceOfEarth], spellTraps := [v] }
      { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let e := fun i l => [Action.extraSummon i l false .main]; let f := e 0 [0, 1];
    [see (s [] [] [k.toMonster, z]) (f ++ r), see (s [] [k] [u, z]) (f ++ r),
      see (s [] [] [k.toMonster, x]) (e 1 [0, 1] ++ r), see (s [] [k] [u, z, k.toMonster]) (f ++ r),
      see (s [] [] [k.toMonster, z, x]) (f ++ r ++ e 0 [2, 0]), see (s [] [k] [u, x, w, z]) (e 1 [0, 1] ++ p)] =
    [some ([["毒之魔妖-土蜘蛛", "丽之魔妖-妲姬"], ["巨斧袭击者"], ["铠武者僵尸"], []], [[8000, 8000], [2000, 1000], [1700]]),
      some ([["毒之魔妖-土蜘蛛", "丽之魔妖-妲姬"], ["巨斧袭击者"], ["红莲共鸣者", "铠武者僵尸"], []], [[8000, 8000], [2000, 1000], [1700]]),
      none, none, none, some ([["暗黑共鸣者", "铠武者僵尸", "大地之骑士 盖亚骑士"], ["巨斧袭击者"], ["丽之魔妖-妲姬", "红莲共鸣者", "红色独眼巨人"], []],
      [[8000, 8000], [1300, 1500, 2600], [1700]])] := by decide +kernel

/-- 红莲狼：自己把「共鸣者」怪兽召唤时，从手卡特殊召唤，攻击力变成一半，其他怪兽、盖放、特殊召唤的不行，另一张也不能接着用。和红莲共鸣者的效果可以在同一条连锁里发动 -/
theorem puzzle866_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let r := [Action.trigger 0 none] ++ p;
    let k := redWarg; let n := darkResonator; let m := redResonator;
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, spellTraps := [v] } { monsters := [axeRaider.toMonster], spellTraps := [v] };
    [see (s [n, k] []) ([.summon 0 []] ++ r), see (s [hyo, k] []) ([.summon 0 []] ++ r),
      see (s [n, k] []) ([.set 0 []] ++ r), see (s [monsterReborn, k] [n]) ([.activate 0 (g 0)] ++ p ++ r),
      see (s [n, k, k] []) ([.summon 0 []] ++ r), see (s [n, k, k] []) ([.summon 0 []] ++ r ++ r),
      see (s [m, k, hyo] []) ([.summon 0 [], .pass, .trigger 0 none] ++ p),
      see (s [m, k, hyo] [])
        ([.summon 0 [], .trigger 0 none, .trigger 0 none] ++ p ++ [.choose (some (.hand 0 false))])] =
    [some ([["暗黑共鸣者", "红莲狼"], ["巨斧袭击者"], [], []], [[8000, 8000], [1300, 700], [1700], [300, 2200]]), none, none,
      none, some ([["暗黑共鸣者", "红莲狼"], ["巨斧袭击者"], ["红莲狼"], []], [[8000, 8000], [1300, 700], [1700], [300, 2200]]),
      none, some ([["红莲共鸣者", "红莲狼"], ["巨斧袭击者"], ["冰"], []], [[8000, 8000], [600, 700], [1700], [200, 2200]]),
      some ([["红莲共鸣者", "红莲狼", "冰"], ["巨斧袭击者"], [], []], [[8000, 8000], [600, 700, 800], [1700], [200, 2200,
      1200]])] := by decide +kernel

/-- 隆隆隆巨灵：自己把其他的「隆隆隆」怪兽特殊召唤成功的场合，从墓地守备表示特殊召唤，召唤的、其他怪兽、它自己被特殊召唤的都不行。发动的回合自己不能进行战斗阶段，已经进行过的话不能发动，1 回合只能用 1 次 -/
theorem puzzle866_gogogo_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let b := [Action.toBattle] ++ p;
    let r := [Action.trigger 0 none] ++ p;
    let k := gogogoGigas; let n := gogogoGolem; let w := monsterReborn;
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, spellTraps := [v] } { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let f := fun i => [Action.activate 0 (g i)] ++ p;
    [see (s [w] [k, n]) (f 1 ++ r), see (s [w] [k, n, hyo]) (f 2 ++ r), see (s [w] [k, n]) (f 0 ++ r),
      see (s [n] [k]) ([.summon 0 []] ++ r), see (s [w] [k, n]) (f 1 ++ r ++ [.toBattle]),
      see (s [w] [k, n]) (b ++ [.toMain2] ++ f 1), see (s [w] [k, n]) (b ++ [.toMain2] ++ f 1 ++ r),
      see (s [w, w] [k, n, n, k]) (f 1 ++ r ++ f 0 ++ r)] =
    [some ([["隆隆隆石人", "隆隆隆巨灵"], ["巨斧袭击者"], ["死者苏生"], []], [[8000, 8000], [1800, 0], [1700], [1, 0]]), none,
      none, none, none, some ([["隆隆隆石人"], ["巨斧袭击者"], ["隆隆隆巨灵", "死者苏生"], []], [[8000, 8000], [1800], [1700],
      [1]]), none, none] := by decide +kernel

/-! ## 残局 867：电子龙四型

自己手卡有电子龙（攻 2100；对方场上有怪兽、自己场上没有的话可以特殊召唤）、原始电子龙（攻 1100，在场上当作「电子龙」）和 2 只电子龙四型（攻 1100，在场上和墓地当作「电子龙」；自己对「电子龙」的召唤·特殊召唤成功的场合，
从手卡守备表示特殊召唤，1 回合只能用 1 次；自己场上的「电子龙」全部上升 500，包括自己）。对方场上有宇宙女王（攻 2900）。

电子龙四型自己也是「电子龙」，通常召唤的也要是它，不是原始电子龙：两只一起上升 1000，电子龙变成 3100，200 + 2100。 -/

def puzzle867 (lp : Nat) : State :=
  State.setup
    { hand := [cyberDragon, protoCyberDragon, cyberDragonVier, cyberDragonVier] }
    { lp, monsters := [cosmoQueen.toMonster] }

theorem puzzle867_line :
    (puzzle867 2300).isLethal [.proc 0 false [], .pass, .pass, .pass, .summon 1 [], .trigger 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle867_wins : (puzzle867 2300).Wins := by win_search

theorem puzzle867_lp2301 : ¬ (puzzle867 2301).Wins := by no_win_search

/-- 电子龙四型：自己对「电子龙」的召唤·特殊召唤成功的场合，从手卡守备表示特殊召唤，在场上当作「电子龙」的原始电子龙、另一只电子龙四型也算，其他怪兽不行，1 回合只能用 1 次。
自己场上的「电子龙」的攻击力·守备力全部上升 500，包括这张卡，其他怪兽没有 -/
theorem puzzle867_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.defsOf .mine, t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let r := [Action.trigger 0 none] ++ p;
    let k := cyberDragonVier; let n := cyberDragon; let w := protoCyberDragon;
    let s := fun (h : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := [n], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let c := [Action.proc 0 false []];
    [see (s [n, k] []) (c ++ r), see (s [w, k] []) ([.summon 0 []] ++ r), see (s [hyo, k] []) ([.summon 0 []] ++ r),
      see (s [k, k] []) ([.summon 0 []] ++ r),
      see (s [monsterReborn, k] []) ([.activate 0 (some (.grave .mine 0))] ++ p ++ r),
      see (s [n, w, k, k] []) (c ++ r ++ [.summon 0 []] ++ r),
      see (s [k] [n.toMonster, hyo.toMonster]) ([.summon 0 []] ++ p)] =
    [some ([["电子龙", "电子龙四型"], ["巨斧袭击者"], [], []], [[8000, 8000], [2600, 1600], [1700], [2100, 2100], [1, 0]]),
      some ([["原始电子龙", "电子龙四型"], ["巨斧袭击者"], [], []], [[8000, 8000], [1600, 1600], [1700], [1100, 2100], [1,
      0]]), none, some ([["电子龙四型", "电子龙四型"], ["巨斧袭击者"], [], []], [[8000, 8000], [2100, 2100], [1700], [2600,
      2600], [1, 0]]), some ([["电子龙", "电子龙四型"], ["巨斧袭击者"], [], []], [[8000, 8000], [2600, 1600], [1700], [2100,
      2100], [1, 0]]), none, some ([["电子龙", "冰", "电子龙四型"], ["巨斧袭击者"], [], []], [[8000, 8000], [2600, 800, 1600],
      [1700], [2100, 1200, 2100], [1, 1, 1]])] := by decide +kernel

/-- 龙冰：对方对怪兽的特殊召唤成功时，丢弃 1 张手卡，从手卡或者墓地特殊召唤，也可以丢弃它自己再从墓地特殊召唤，不丢弃的话不行；场上已经有 1 只表侧表示的话不行；特殊召唤以后连锁还有别的效果要处理的话错过时点 -/
theorem puzzle867_ice_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := dragonIce; let x := opticlops.toMonster; let c := callOfTheHaunted.toSet;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, spellTraps := [v] }
        { monsters := [axeRaider.toMonster], grave := [battleOx], spellTraps := [c] };
    let b := [Action.toBattle, .pass, .activateSet 0 (some (.grave .opp 0))] ++ p;
    let r := fun l => [Action.trigger 0 none l] ++ p;
    let q := [Action.activate 0 none, .activateSet 0 (some (.grave .opp 0))] ++ p;
    [see (s [k, hyo] [] [x]) (b ++ r [1]), see (s [k, hyo] [] [x]) (b ++ r [0]), see (s [k] [] [x]) (b ++ r [0]),
      see (s [k] [] [x]) (b ++ r []), see (s [hyo] [k] [x]) (b ++ r [0]), see (s [] [k] [x]) (b ++ r []),
      see (s [k, hyo] [] [k.toMonster]) (b ++ r [1]),
      see (s [hinotama, k, hyo] [] [x]) (q ++ r [1])] =
    [some ([["红色独眼巨人", "龙冰"], ["巨斧袭击者", "牛头人"], ["冰"], [], [], []], [[8000, 8000], [1800, 1800], [1700, 1700]]),
      some ([["红色独眼巨人", "龙冰"], ["巨斧袭击者", "牛头人"], [], [], ["冰"], []], [[8000, 8000], [1800, 1800], [1700,
      1700]]), some ([["红色独眼巨人", "龙冰"], ["巨斧袭击者", "牛头人"], [], [], [], []], [[8000, 8000], [1800, 1800], [1700,
      1700]]), none, some ([["红色独眼巨人", "龙冰"], ["巨斧袭击者", "牛头人"], ["冰"], [], [], []], [[8000, 8000], [1800, 1800],
      [1700, 1700]]), none, none, none] := by decide +kernel

/-! ## 残局 868：星骑士 织女星

自己手卡有星因士 天市右垣七（攻 1800）和星骑士 织女星（攻 1200；自己把其他的「星骑士」「星圣」怪兽召唤的场合，从手卡特殊召唤；召唤·特殊召唤的场合，从卡组把 1 张「星骑士」魔法卡加入手卡），卡组有星守之结界，盖放着雷破
（丢弃 1 张手卡，破坏场上 1 张卡）。对方场上有宇宙女王（攻 2900）。

星骑士 织女星出场以后手卡是空的，加入手卡的星守之结界正好用来丢弃：1800 + 1200。 -/

def puzzle868 (lp : Nat) : State :=
  State.setup
    { hand := [satellarknightUnukalhai, tellarknightLyran], deck := [hexatellarknight],
      spellTraps := [raigekiBreak.toSet] }
    { lp, monsters := [cosmoQueen.toMonster] }

theorem puzzle868_line :
    (puzzle868 3000).isLethal [.summon 0 [], .pass, .trigger 0 none, .pass, .pass, .trigger 0 none, .pass,
      .pass, .choose (some (.deck 0 false)), .activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle868_wins : (puzzle868 3000).Wins := by win_search

theorem puzzle868_lp3001 : ¬ (puzzle868 3001).Wins := by no_win_search

/-- 星骑士 织女星：自己把其他名字的「星骑士」「星圣」怪兽召唤的场合，从手卡特殊召唤，其他怪兽、同名卡、特殊召唤的不行；召唤·特殊召唤的场合，从卡组把 1 张「星骑士」魔法卡加入手卡，其他魔法卡不行 -/
theorem puzzle868_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
let g := fun (i : Nat) => some (Target.grave .mine i);
    let r := [Action.trigger 0 none] ++ p;
    let k := tellarknightLyran; let n := satellarknightUnukalhai; let u := [Action.summon 0 []] ++ r;
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, deck := [hyo, hexatellarknight, hinotama], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let t := [Action.summon 0 [], .pass, .trigger 0 none] ++ p;
    [see (s [n, k] []) t, see (s [n, k] []) (t ++ r ++ c 1), see (s [n, k] []) (t ++ r ++ c 2),
      see (s [constellarSheratan, k] []) t, see (s [hyo, k] []) u, see (s [k] []) (u ++ c 1),
      see (s [k, k] []) (u ++ c 1 ++ r),
      see (s [monsterReborn, k] [n]) ([.activate 0 (g 0)] ++ p ++ r ++ c 1)] =
    [some ([["星因士 天市右垣七", "星骑士 织女星"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [1800, 1200], [1700]]),
      some ([["星因士 天市右垣七", "星骑士 织女星"], ["巨斧袭击者"], [], [], ["星守之结界"], []], [[8000, 8000], [1800, 1200],
      [1700]]), none, some ([["星圣·娄宿一", "星骑士 织女星"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [700, 1200],
      [1700]]), none, some ([["星骑士 织女星"], ["巨斧袭击者"], [], [], ["星守之结界"], []], [[8000, 8000], [1200], [1700]]),
      none, some ([["星因士 天市右垣七"], ["巨斧袭击者"], ["死者苏生", "星守之结界"], [], ["星骑士 织女星"], []], [[8000, 8000], [1800],
      [1700]])] := by decide +kernel

/-! ## 残局 869：文具电子人001

自己手卡有机械复制术（从卡组特殊召唤最多 2 只攻击力 500 以下的怪兽的同名怪兽），场上有文具电子人002（攻 500；自己场上其他的机械族怪兽上升 500），卡组还有 2 只，墓地有文具电子人001（攻 500；
自己场上每有 1 只机械族怪兽上升 500；场上有 2 只以上的机械族怪兽同时特殊召唤的场合，从墓地特殊召唤）。对方场上有宇宙女王（攻 2900）。

同时特殊召唤 2 只，文具电子人001 才会出场，攻击力是 500 + 2000 + 1500 = 4000；另外三只都是 1500：1100 + 4500。 -/

def puzzle869 (lp : Nat) : State :=
  State.setup
    { hand := [machineDuplication], monsters := [deskbot002.toMonster], grave := [deskbot001],
      deck := [deskbot002, deskbot002] }
    { lp, monsters := [cosmoQueen.toMonster] }

theorem puzzle869_line :
    (puzzle869 5600).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .choose (some (.many [(0, false), (1, false)])), .pass, .pass, .trigger 0 none, .pass, .pass, .toBattle,
      .pass, .pass, .attack 3 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle869_wins : (puzzle869 5600).Wins := by win_search

theorem puzzle869_lp5601 : ¬ (puzzle869 5601).Wins := by no_win_search

/-- 文具电子人001：场上有 2 只以上的机械族怪兽同时特殊召唤的场合，从墓地特殊召唤，只有 1 只的话不行。攻击力·守备力上升自己场上的机械族怪兽数量 × 500，包括这张卡 -/
theorem puzzle869_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let m := fun (i : Nat) => some (Target.monster .mine i);
    let r := [Action.trigger 0 none] ++ p;
    let k := deskbot001; let n := deskbot002; let x := battleFootballer.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [n, n, hyo], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let f := [Action.activate 0 (m 0)] ++ p; let w := fun l => [Action.choose (some (.many l))];
    [see (s [machineDuplication] [k] [n.toMonster]) (f ++ w [(0, false), (1, false)] ++ [.pass, .pass] ++ r),
      see (s [machineDuplication] [k] [n.toMonster]) (f ++ w [(0, false)] ++ [.pass] ++ r),
      see (s [machineDuplication] [] [n.toMonster]) (f ++ w [(0, false), (1, false)] ++ p),
      see (s [] [] [k.toMonster, x]) []] =
    [some ([["文具电子人002", "文具电子人002", "文具电子人002", "文具电子人001"], ["巨斧袭击者"], ["机械复制术"], []], [[8000, 8000], [1500,
      1500, 1500, 4000], [1700]]), none, some ([["文具电子人002", "文具电子人002", "文具电子人002"], ["巨斧袭击者"], ["机械复制术"], []],
      [[8000, 8000], [1500, 1500, 1500], [1700]]), some ([["文具电子人001", "战斗橄榄球员"], ["巨斧袭击者"], [], []], [[8000,
      8000], [1500, 1000], [1700]])] := by decide +kernel

/-! ## 残局 870：蔷薇妖精、黑羽-微风之布利兹

自己手卡有强欲之壶，卡组从上面数起是黑羽-微风之布利兹（攻 1100，3 星调整；只能作为「黑羽」怪兽的同调素材）和蔷薇妖精（攻 600，3 星），它们因为效果从卡组加入手卡的场合都可以特殊召唤，场上有黑羽-月影之卡鲁特（攻 1400，
3 星），额外卡组有黑羽-兵翼鸦（攻 2300，6 星）。对方场上有双生精灵（攻 1900）。

抽到的两只，一条连锁里只能有一只把自己特殊召唤，另一只通常召唤。两只同调召唤兵翼鸦，卡鲁特留下来直接攻击：400 + 1400。 -/

def puzzle870 (lp : Nat) : State :=
  State.setup
    { hand := [potOfGreed], deck := [blackwingBreezeTheZephyr, roseFairy],
      monsters := [blackwingKalutTheMoonShadow.toMonster], extra := [blackwingArmedWing] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle870_line :
    (puzzle870 1800).isLethal [.activate 0 none, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .summon 0 [], .pass, .pass, .extraSummon 0 [1, 2] false, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle870_wins : (puzzle870 1800).Wins := by win_search

theorem puzzle870_lp1801 : ¬ (puzzle870 1801).Wins := by no_win_search

/-- 蔷薇妖精、棉花球、黑羽-微风之布利兹：因为效果从卡组加入手卡的场合（抽到的也算），从手卡特殊召唤，从墓地回到手卡的不行。两只一起加入手卡的话，一条连锁里只能有一只把自己特殊召唤，另一只错过机会 -/
theorem puzzle870_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let r := [Action.trigger 0 none] ++ p;
    let k := roseFairy; let n := watapon; let w := blackwingBreezeTheZephyr; let f := [Action.activate 0 none] ++ p;
    let g := [Action.activate 0 (some (.grave .mine 0)) [0]] ++ p;
    let s := fun (h l d : List Card) => State.setup
      { hand := h, grave := l, deck := d, spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    [see (s [potOfGreed] [] [hyo, k]) (f ++ r), see (s [potOfGreed] [] [n, hyo]) (f ++ r),
      see (s [potOfGreed] [] [hyo, w]) (f ++ r), see (s [potOfGreed] [] [k, n]) (f ++ [.trigger 0 none, .pass] ++ p),
      see (s [potOfGreed] [] [k, n]) (f ++ [.trigger 0 none, .pass] ++ p ++ r),
      see (s [potOfGreed] [] [hyo, hyo, k]) (f ++ r),
      see (s [potOfGreed] [] [k, n]) (f ++ [.trigger 0 none, .trigger 0 none] ++ p),
      see (s [monsterReincarnation, hyo] [k] []) g, see (s [monsterReincarnation, hyo] [k] []) (g ++ r)] =
    [some ([["蔷薇妖精"], ["巨斧袭击者"], ["冰"], []], [[8000, 8000], [600], [1700]]), some ([["棉花球"], ["巨斧袭击者"], ["冰"],
      []], [[8000, 8000], [200], [1700]]), some ([["黑羽-微风之布利兹"], ["巨斧袭击者"], ["冰"], []], [[8000, 8000], [1100],
      [1700]]), some ([["蔷薇妖精"], ["巨斧袭击者"], ["棉花球"], []], [[8000, 8000], [600], [1700]]), none, none, none,
      some ([[], ["巨斧袭击者"], ["蔷薇妖精"], []], [[8000, 8000], [], [1700]]), none] := by decide +kernel

/-- 黑羽-微风之布利兹：只能作为「黑羽」怪兽的同调素材。真次世代预言机：只能作为「次世代」怪兽的同调素材。用在其他同调怪兽上，等级对也不行 -/
theorem puzzle870_material_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := blackwingBreezeTheZephyr.toMonster; let n := blackwingKalutTheMoonShadow.toMonster;
    let x := opticlops.toMonster; let o1 := rGenexOracle.toMonster; let y := hyozanryu.toMonster;
    let g := dDDGustKingAlexander.toMonster;
    let s := fun (a : List Monster) => State.setup
      { monsters := a,
        extra := [blackwingArmedWing, gaiaKnightTheForceOfEarth, scrapArchfiend, vindikiteRGenex, redDragonArchfiend],
        spellTraps := [v] }
      { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let e := fun i => [Action.extraSummon i [0, 1] false .main];
    [see (s [k, n]) (e 0 ++ p), see (s [k, n]) (e 1), see (s [k, x]) (e 2), see (s [o1, g]) (e 3 ++ p),
      see (s [o1, y]) (e 4), see (s [o1, genexSolar.toMonster]) (e 3)] =
    [some ([["黑羽-兵翼鸦"], ["巨斧袭击者"], ["黑羽-微风之布利兹", "黑羽-月影之卡鲁特"], []], [[8000, 8000], [2300], [1700]]), none, none,
      some ([["真次世代风筝"], ["巨斧袭击者"], ["真次世代预言机", "DDD 疾风王 亚历山大"], []], [[8000, 8000], [2400], [1700]]), none,
      none] := by decide +kernel

/-- 真次世代预言机：因为「次世代」怪兽的效果从卡组加入手卡的场合，从手卡特殊召唤，用强欲之壶抽到的不行，加入手卡的是其他的「次世代」怪兽也不行 -/
theorem puzzle870_oracle_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let r := [Action.trigger 0 none] ++ p;
    let k := rGenexOracle; let n := rGenexTurbo; let u := [Action.summon 0 [], .trigger 0 none] ++ p;
    let s := fun (h : List Card) => State.setup
      { hand := h, deck := [hyo, k, genexPowerPlanner], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    [see (s [n]) (u ++ c 1), see (s [n]) (u ++ c 1 ++ r), see (s [n]) (u ++ c 2 ++ r), see (s [n]) (u ++ c 0),
      see (s [potOfGreed]) ([.activate 0 none] ++ p), see (s [potOfGreed]) ([.activate 0 none] ++ p ++ r)] =
    [some ([["真次世代涡轮人"], ["巨斧袭击者"], ["真次世代预言机"], []], [[8000, 8000], [1500], [1700]]), some ([["真次世代涡轮人",
      "真次世代预言机"], ["巨斧袭击者"], [], []], [[8000, 8000], [1500, 300], [1700]]), none, none, some ([[], ["巨斧袭击者"],
      ["冰", "真次世代预言机"], []], [[8000, 8000], [], [1700]]), none] := by decide +kernel

/-! ## 残局 871：星际仙踪-达克大弯刀号、先行者号、魔鞋骑手

自己手卡有星际仙踪-达克大弯刀号（攻 3000，8 星；召唤·特殊召唤的场合，破坏场上 1 只怪兽；被战斗·效果破坏送去墓地的场合，把墓地的这张卡除外，从卡组特殊召唤 1 只 7 星以下的「星际仙踪」怪兽）和给死者的供物
（破坏场上 1 只表侧表示的怪兽），场上有星际仙踪-多萝塞尔（把自己除外，从手卡特殊召唤 1 只 4 星以上的「星际仙踪」怪兽），卡组有星际仙踪-先行者号（攻 2800，7 星；同样的效果，6 星以下）和星际仙踪-魔鞋骑手
（攻 2300，5 星）。对方场上有宇宙女王（攻 2900），盖放着神圣防护罩 -反射镜力-（把攻击表示的怪兽全部破坏）。

达克大弯刀号被反射镜力破坏，先行者号接着攻击，攻击完再用给死者的供物把它破坏，换成魔鞋骑手：2800 + 2300。 -/

def puzzle871 (lp : Nat) : State :=
  State.setup
    { hand := [kozmoDarkDestroyer, offeringsToTheDoomed], monsters := [kozmoFarmgirl.toMonster],
      deck := [kozmoForerunner, kozmoSliprider] }
    { lp, monsters := [cosmoQueen.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle871_line :
    (puzzle871 5100).isLethal [.quick 0 none [0], .pass, .pass, .choose (some (.hand 0 false)),
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass, .trigger 0 none [0], .pass, .pass,
      .choose (some (.deck 0 false)), .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle871_wins : (puzzle871 5100).Wins := by win_search

theorem puzzle871_lp5101 : ¬ (puzzle871 5101).Wins := by no_win_search

/-- 「星际仙踪」的机械族怪兽被战斗·效果破坏送去墓地的场合，把墓地的这张卡除外，从卡组特殊召唤 1 只「星际仙踪」怪兽：达克大弯刀号是 7 星以下，先行者号 6 星以下，DOG战斗机 5 星以下，魔鞋骑手 4 星以下；
为召唤而解放的不行。魔鞋骑手召唤·特殊召唤的场合，破坏场上 1 张魔法·陷阱卡 -/
theorem puzzle871_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let t := fun (i : Nat) => [Action.trigger 0 none [i]] ++ p;
    let k := kozmoDarkDestroyer; let l := kozmoForerunner; let m := kozmoSliprider; let n := kozmoDOGFighter;
    let d := offeringsToTheDoomed; let f := kozmoFarmgirl;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [l, f, hyo, m], spellTraps := [v] }
        { monsters := [cosmoQueen.toMonster], spellTraps := [v] };
    [see (s [d] [] [k.toMonster]) (o 0 ++ t 0 ++ c 0), see (s [d] [] [k.toMonster]) (o 0 ++ t 0 ++ c 1),
      see (s [d] [] [k.toMonster]) (o 0 ++ t 0 ++ c 2), see (s [d] [] [l.toMonster]) (o 0 ++ t 0 ++ c 0),
      see (s [d] [] [l.toMonster]) (o 0 ++ t 0 ++ c 3 ++ [.trigger 0 (some (.spellTrap .opp 0))] ++ p),
      see (s [d] [] [n.toMonster]) (o 0 ++ t 0 ++ c 3), see (s [d] [] [m.toMonster]) (o 0 ++ t 0 ++ c 3),
      see (s [d] [] [m.toMonster]) (o 0 ++ t 0 ++ c 1),
      see (s [] [] [m.toMonster]) ([.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p ++ t 0 ++ c 1),
      see (s [d] [f] [k.toMonster]) (o 0 ++ t 0), see (s [d] [f] [k.toMonster]) (o 0 ++ t 1 ++ c 1),
      see (s [summonedSkull] [] [m.toMonster]) ([.summon 0 [0]] ++ t 0)] =
    [some ([["星际仙踪-先行者号"], ["宇宙女王"], ["给死者的供物"], [], ["星际仙踪-达克大弯刀号"], []], [[8000, 8000], [2800], [2900]]),
      some ([["星际仙踪-多萝塞尔"], ["宇宙女王"], ["给死者的供物"], [], ["星际仙踪-达克大弯刀号"], []], [[8000, 8000], [1500], [2900]]),
      none, none, some ([["星际仙踪-魔鞋骑手"], ["宇宙女王"], ["给死者的供物"], ["强制脱出装置"], ["星际仙踪-先行者号"], []], [[8000, 8000],
      [2300], [2900]]), some ([["星际仙踪-魔鞋骑手"], ["宇宙女王"], ["给死者的供物"], [], ["星际仙踪-DOG战斗机"], []], [[8000, 8000],
      [2300], [2900]]), none, some ([["星际仙踪-多萝塞尔"], ["宇宙女王"], ["给死者的供物"], [], ["星际仙踪-魔鞋骑手"], []], [[8000, 8000],
      [1500], [2900]]), some ([["星际仙踪-多萝塞尔"], ["宇宙女王"], [], [], ["星际仙踪-魔鞋骑手"], []], [[7400, 8000], [1500],
      [2900]]), none, some ([["星际仙踪-多萝塞尔"], ["宇宙女王"], ["星际仙踪-多萝塞尔", "给死者的供物"], [], ["星际仙踪-达克大弯刀号"], []], [[8000,
      8000], [1500], [2900]]), none] := by decide +kernel

/-- 达克大弯刀号、先行者号、达克日食者号不会成为对方的效果的对象，魔鞋骑手可以；达克大弯刀号召唤·特殊召唤的场合，破坏场上 1 只怪兽。达克日食者号：陷阱卡发动时，把自己墓地 1 只「星际仙踪」怪兽除外，那次发动无效并破坏，
魔法卡的发动不行；被破坏送去墓地的场合，从卡组把 1 只 8 星以下的「星际仙踪」怪兽加入手卡 -/
theorem puzzle871_ship_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let t := fun (i : Nat) => [Action.trigger 0 none [i]] ++ p;
    let k := kozmoDarkEclipser; let l := kozmoForerunner; let m := kozmoDarkDestroyer; let f := kozmoFarmgirl;
    let y := battleOx.toMonster;
    let s := fun (h : List Card) (a : List Monster) (e : List SetCard) => State.setup
      { hand := h, grave := [f, hyo], monsters := a, deck := [hyo, m, k], spellTraps := [v] }
        { hand := [hyo], monsters := [axeRaider.toMonster], spellTraps := e };
    let w := fun i => [Action.activate 0 none, .activateSet 0 (some (.monster .mine i)) [0]];
    let q := [raigekiBreak.toSet]; let z := hinotama;
    [see (s [z] [m.toMonster, y] q) (w 0), see (s [z] [m.toMonster, y] q) (w 1 ++ p),
      see (s [z] [l.toMonster, y] q) (w 0), see (s [z] [k.toMonster, y] q) (w 0),
      see (s [z] [k.toMonster, y] q) (w 1 ++ [.quick 0 none [0]] ++ p),
      see (s [z] [k.toMonster, y] q) (w 1 ++ [.quick 0 none [1]]),
      see (s [z] [k.toMonster, y] [mysticalSpaceTyphoon.toSet])
        ([.activate 0 none, .activateSet 0 (some (.spellTrap .mine 0)), .quick 0 none [0]]),
      see (s [offeringsToTheDoomed] [k.toMonster] [v]) (o 0 ++ t 2 ++ c 1),
      see (s [offeringsToTheDoomed] [k.toMonster] [v]) (o 0 ++ t 2 ++ c 2),
      see (s [m] [f.toMonster] [v])
        ([.quick 0 none [0]] ++ p ++ [.choose (some (.hand 0 false)), .trigger 0 (some (.monster .opp 0))] ++ p)] =
    [none, some ([["星际仙踪-达克大弯刀号"], ["巨斧袭击者"], ["星际仙踪-多萝塞尔", "冰", "牛头人", "火球"], ["冰", "雷破"], [], [], ["强制脱出装置"],
      []], [[8000, 7500], [3000], [1700]]), none, none, some ([["星际仙踪-达克日食者号", "牛头人"], ["巨斧袭击者"], ["冰", "火球"],
      ["冰", "雷破"], [], [], ["强制脱出装置"], []], [[8000, 7500], [3000, 1700], [1700]]), none, none, some ([[],
      ["巨斧袭击者"], ["星际仙踪-多萝塞尔", "冰", "给死者的供物"], [], ["星际仙踪-达克大弯刀号"], ["冰"], ["强制脱出装置"], ["强制脱出装置"]], [[8000,
      8000], [], [1700]]), none, some ([["星际仙踪-达克大弯刀号"], [], ["星际仙踪-多萝塞尔", "冰"], ["巨斧袭击者"], [], ["冰"],
      ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [3000], []])] := by decide +kernel

/-- 冰水艇 翡翠灵翠鸟（密码 66749546）的替身：冰水之阳起石精把它从手卡、墓地特殊召唤。

导入不了（把自己当作装备卡装备），这里只写卡名和数值。 -/
def icejadeCreationKingfisher : Card :=
  { name := "冰水艇 翡翠灵翠鸟",
    kind := .monster { level := 9, atk := 2500, dfn := 2500, race := .aqua, attr := .water },
    series := ["Icejade"] }

/-! ## 残局 872：祭司 莉娃莉、冰水之阳起石精

自己手卡有祭司 莉娃莉（攻 2000；丢弃 1 张其他的手卡，从手卡特殊召唤）、冰水艇 翡翠灵翠鸟（攻 2500，9 星）和火球（给与 500 伤害），场上有彩虹鱼（攻 1800，水属性），墓地有冰水之阳起石精
（自己场上表侧表示的水属性怪兽被战斗·效果破坏的场合，把墓地的这张卡除外，从手卡·墓地特殊召唤 1 只其他的「冰水」怪兽）。对方场上有双生精灵（攻 1900）。

丢弃冰水艇，彩虹鱼先撞上双生精灵被破坏，冰水艇从墓地出场：500 + 100 + 2500。 -/

def puzzle872 (lp : Nat) : State :=
  State.setup
    { hand := [officiatingReverie, icejadeCreationKingfisher, hinotama], monsters := [c7ColoredFish.toMonster],
      grave := [icejadeActi] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle872_line :
    (puzzle872 3100).isLethal [.activate 2 none, .pass, .pass, .rise false 0 none [0], .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none [0], .pass, .pass,
      .choose (some (.gy 1 false)), .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle872_wins : (puzzle872 3100).Wins := by win_search

theorem puzzle872_lp3101 : ¬ (puzzle872 3101).Wins := by no_win_search

/-- 冰水之阳起石精：自己场上表侧表示的水属性怪兽被战斗·效果破坏的场合，把墓地的这张卡除外，从手卡·墓地特殊召唤 1 只其他的「冰水」怪兽；里侧表示的、其他属性的、对方的怪兽，和这张卡一起被破坏的都不行。召唤·特殊召唤的场合，
把手卡 1 只水属性怪兽送去墓地，抽 1 张卡。两个效果 1 回合各能用 1 次 -/
theorem puzzle872_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let t := fun (i : Nat) => [Action.trigger 0 none [i]] ++ p;
    let k := icejadeActi; let q := icejadeCreationKingfisher; let n := c7ColoredFish.toMonster;
    let d := offeringsToTheDoomed; let y := axeRaider.toMonster; let f := [Action.activate 0 none] ++ p;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [hyozanryu, keldo], spellTraps := [v] }
        { monsters := [cosmoQueen.toMonster, n], spellTraps := [v] };
    let i := [Action.choose (some (.hand 0 false))]; let j := fun i => [Action.choose (some (.gy i false))];
    let w := [Action.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p;
    [see (s [d, q] [k] [n]) (o 0 ++ t 0 ++ i), see (s [d] [k, q] [n]) (o 0 ++ t 0 ++ j 0),
      see (s [] [k, q] [n]) (w ++ t 0 ++ j 0),
      see (s [darkHole] [k, q] [c7ColoredFish.toMonster .faceDown]) (f ++ t 0), see (s [d] [k, q] [y]) (o 0 ++ t 0),
      see (s [d] [k, q] [n]) ([.activate 0 (some (.monster .opp 1))] ++ p ++ t 0),
      see (s [darkHole] [q] [k.toMonster, n]) (f ++ t 1), see (s [darkHole] [k, q] [k.toMonster]) (f ++ t 0 ++ j 0),
      see (s [d] [k, k] [n]) (o 0 ++ t 0), see (s [d, d] [k, k, q, q] [n, n]) (o 0 ++ t 0 ++ j 1 ++ o 0 ++ t 0),
      see (s [k, hyo] [] []) ([.summon 0 [], .trigger 0 none [2]] ++ p),
      see (s [k, axeRaider] [] []) ([.summon 0 [], .trigger 0 none [2]] ++ p)] =
    [some ([["冰水艇 翡翠灵翠鸟"], ["宇宙女王", "彩虹鱼"], ["彩虹鱼", "给死者的供物"], [], [], []], [[8000, 8000], [2500], [2900,
      1800]]), some ([["冰水艇 翡翠灵翠鸟"], ["宇宙女王", "彩虹鱼"], ["彩虹鱼", "给死者的供物"], [], [], []], [[8000, 8000], [2500],
      [2900, 1800]]), some ([["冰水艇 翡翠灵翠鸟"], ["宇宙女王", "彩虹鱼"], ["彩虹鱼"], [], [], []], [[6900, 8000], [2500], [2900,
      1800]]), none, none, none, none, some ([["冰水艇 翡翠灵翠鸟"], [], ["冰水之阳起石精", "黑洞"], ["宇宙女王", "彩虹鱼"], [], []],
      [[8000, 8000], [2500], []]), none, none, some ([["冰水之阳起石精"], ["宇宙女王", "彩虹鱼"], ["冰"], [], ["钻石龙"], []],
      [[8000, 8000], [1000], [2900, 1800]]), none] := by decide +kernel

/-- 祭司 莉娃莉：超量怪兽被送去墓地的场合，把墓地的这张卡除外，从自己墓地特殊召唤 1 只不死族怪兽，双方的超量怪兽都可以，其他怪兽不行；丢弃 1 张其他的手卡，从手卡特殊召唤，没有其他的手卡不行。
两个效果 1 回合各能用 1 次 -/
theorem puzzle872_reverie_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished, t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let t := fun (i : Nat) => [Action.trigger 0 none [i]] ++ p;
    let k := officiatingReverie; let x := gemKnightPearl.toMonster; let y := axeRaider.toMonster;
    let d := offeringsToTheDoomed; let j := fun i => [Action.choose (some (.gy i false))];
    let e := [Action.activate 0 (some (.monster .opp 0))] ++ p;
    let s := fun (h g : List Card) (a b : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, spellTraps := [v] } { monsters := b, spellTraps := [v] };
    [see (s [d] [k, skullServant, hyo] [x] [y]) (o 0 ++ t 0 ++ j 0),
      see (s [d] [k, skullServant, hyo] [x] [y]) (o 0 ++ t 0 ++ j 1),
      see (s [d] [k, skullServant] [y] [x]) (e ++ t 0 ++ j 0), see (s [d] [k, skullServant] [y] [x]) (o 0 ++ t 0),
      see (s [d] [k, hyo] [x] [y]) (o 0 ++ t 0),
      see (s [d, d] [k, k, skullServant, skullServant] [x, x] [y]) (o 0 ++ t 0 ++ j 1 ++ o 0 ++ t 0),
      see (s [k, hyo] [] [] [y]) ([.rise false 0 none [0]] ++ p), see (s [k] [] [] [y]) [.rise false 0 none [0]],
      see (s [k, k, hyo, hyo] [] [] [y]) ([.rise false 0 none [1]] ++ p ++ [.rise false 0 none [0]])] =
    [some ([["白骨"], ["巨斧袭击者"], ["冰", "宝石骑士·珍珠", "给死者的供物"], [], ["祭司 莉娃莉"], [], [], []], [[8000, 8000], [300],
      [1700]]), none, some ([["巨斧袭击者", "白骨"], [], ["给死者的供物"], ["宝石骑士·珍珠"], ["祭司 莉娃莉"], [], [], []], [[8000,
      8000], [1700, 300], []]), none, none, none, some ([["祭司 莉娃莉"], ["巨斧袭击者"], ["冰"], [], [], [], [], []],
      [[8000, 8000], [2000], [1700]]), none, none] := by decide +kernel

/-! ## 残局 873：电子龙核、电子灯塔

自己手卡有电子灯塔（攻 0；手卡·场上的怪兽作为素材，融合召唤 1 只机械族怪兽）和电子龙（攻 2100），墓地有电子龙核（只有对方场上有怪兽存在的场合，把墓地的这张卡除外，从卡组特殊召唤 1 只「电子龙」怪兽），卡组有电子龙，
额外卡组有电子双生龙（攻 2800，可以攻击 2 次）。对方场上有巨斧袭击者（攻 1700）。

自己场上还没有怪兽的时候先用电子龙核，再召唤电子灯塔，2 只电子龙融合召唤电子双生龙：1100 + 2800。 -/

def puzzle873 (lp : Nat) : State :=
  State.setup
    { hand := [cyberPharos, cyberDragon], grave := [cyberDragonCore], deck := [cyberDragon],
      extra := [cyberTwinDragon] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle873_line :
    (puzzle873 3900).isLethal [.activateGrave 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .summon 0 [], .pass, .pass, .ignite 1 [] none, .pass, .pass,
      .choose (some (.fusion 0 [0] [0] false .main)), .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle873_wins : (puzzle873 3900).Wins := by win_search

theorem puzzle873_lp3901 : ¬ (puzzle873 3901).Wins := by no_win_search

/-- 电子灯塔：自己的融合怪兽被战斗破坏时，把墓地的这张卡除外，从卡组把 1 张力量结合加入手卡，被效果破坏的、对方的、其他怪兽不行；把自己场上 1 只机械族怪兽解放，从手卡特殊召唤；用手卡·场上的怪兽融合召唤机械族怪兽 -/
theorem puzzle873_pharos_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let t := fun (i : Nat) => [Action.trigger 0 none [i]] ++ p;
    let k := cyberPharos; let x := special cyberTwinDragon.toMonster .extra; let y := cyberDragon.toMonster;
    let w := [Action.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p; let d := offeringsToTheDoomed;
    let s := fun (h g : List Card) (a b : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [hyo, powerBond], extra := [cyberTwinDragon],
        spellTraps := [v] }
      { monsters := b, spellTraps := [v] }; let q := cosmoQueen.toMonster;
    [see (s [] [k] [x] [q]) (w ++ t 0 ++ c 1), see (s [] [k] [x] [q]) (w ++ t 0 ++ c 0),
      see (s [] [k] [y] [q]) (w ++ t 0), see (s [d] [k] [x] [q]) (o 0 ++ t 0), see (s [] [k] [q] [x]) (w ++ t 0),
      see (s [k] [] [y] [q]) ([.proc 0 false [0]] ++ p), see (s [k] [] [axeRaider.toMonster] [q]) [.proc 0 false [0]],
      see (s [cyberDragon] [] [k.toMonster, y] [q])
        ([.ignite 0 [] none] ++ p ++ [.choose (some (.fusion 0 [0] [1] false .main))])] =
    [some ([[], ["宇宙女王"], ["电子双生龙"], [], ["力量结合"], []], [[7900, 8000], [], [2900]]), none, none, none, none,
      some ([["电子灯塔"], ["宇宙女王"], ["电子龙"], [], [], []], [[8000, 8000], [0], [2900]]), none, some ([["电子灯塔",
      "电子双生龙"], ["宇宙女王"], ["电子龙", "电子龙"], [], [], []], [[8000, 8000], [0, 2800], [2900]])] := by decide +kernel

/-- 电子龙核：只有对方场上有怪兽存在的场合，把墓地的这张卡除外，从卡组特殊召唤 1 只「电子龙」怪兽，原始电子龙也是「电子龙」怪兽，刚送去墓地的回合也可以；召唤的场合，从卡组把 1 张「电子」魔法·陷阱卡加入手卡。
两个效果合起来 1 回合只能用 1 次 -/
theorem puzzle873_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let u := fun (i : Nat) => [Action.activateGrave i none] ++ p;
    let k := cyberDragonCore; let y := axeRaider.toMonster; let d := offeringsToTheDoomed;
    let r := [Action.trigger 0 none] ++ p;
    let s := fun (h g : List Card) (a b : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [cyberDragon, hyo, cyberloadFusion, protoCyberDragon],
        spellTraps := [v] }
      { monsters := b, spellTraps := [v] }; let n := k.toMonster;
    [see (s [] [k] [] [y]) (u 0 ++ c 0), see (s [] [k] [] [y]) (u 0 ++ c 3), see (s [] [k] [] [y]) (u 0 ++ c 1),
      see (s [] [k] [y] [y]) (u 0), see (s [] [k] [] []) (u 0), see (s [k] [] [] [y]) ([.summon 0 []] ++ r ++ c 2),
      see (s [k] [] [] [y]) ([.summon 0 []] ++ r ++ c 0),
      see (s [d] [] [n] [y]) (o 0 ++ u 0 ++ c 0), see (s [k, d] [] [] [y]) ([.summon 0 []] ++ r ++ c 2 ++ o 0 ++ u 0),
      see (s [k] [k] [] [y]) (u 0 ++ c 0 ++ [.summon 0 []] ++ r)] =
    [some ([["电子龙"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [2100], [1700]]), some ([["原始电子龙"], ["巨斧袭击者"],
      [], [], [], []], [[8000, 8000], [1100], [1700]]), none, none, none, some ([["电子龙核"], ["巨斧袭击者"], [], [],
      ["电子负载融合"], []], [[8000, 8000], [400], [1700]]), none, some ([["电子龙"], ["巨斧袭击者"], ["给死者的供物"], [], [], []],
      [[8000, 8000], [2100], [1700]]), none, none] := by decide +kernel

/-- 废品插座龙：自己的同调怪兽攻击宣言时，把墓地的这张卡除外，那只怪兽的攻击力上升 800，其他怪兽攻击的时候不行；自己场上有同调怪兽存在的场合，可以从手卡特殊召唤。两个效果 1 回合各能用 1 次 -/
theorem puzzle873_dragonlet_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let k := junkDragonlet; let x := special gaiaKnightTheForceOfEarth.toMonster .extra; let y := axeRaider.toMonster;
    let t := [Action.trigger 0 none [0]] ++ p; let f := fun i => [Action.attack i none];
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, spellTraps := [v] } { spellTraps := [v] };
    [see (s [] [k] [x, y]) (b ++ f 0 ++ t), see (s [] [k] [x, y]) (b ++ f 0 ++ t ++ p),
      see (s [] [k] [x, y]) (b ++ f 1 ++ t), see (s [] [k, k] [x, x]) (b ++ f 0 ++ t ++ p ++ f 1 ++ t),
      see (s [k] [] [x]) ([.proc 0 false []] ++ p), see (s [k] [] [y]) [.proc 0 false []],
      see (s [k, k] [] [x]) ([.proc 0 false []] ++ p ++ [.proc 0 false []])] =
    [some ([["大地之骑士 盖亚骑士", "巨斧袭击者"], [], [], [], ["废品插座龙"], []], [[8000, 8000], [3400, 1700], []]),
      some ([["大地之骑士 盖亚骑士", "巨斧袭击者"], [], [], [], ["废品插座龙"], []], [[8000, 4600], [3400, 1700], []]), none,
      none, some ([["大地之骑士 盖亚骑士", "废品插座龙"], [], [], [], [], []], [[8000, 8000], [2600, 2100], []]), none,
      none] := by decide +kernel

/-! ## 残局 874：急袭猛禽-归来、急袭猛禽-模拟伯劳

自己手卡有急袭猛禽-驱逐伯劳（攻 1300；召唤的回合，从手卡特殊召唤 1 只 4 星以下的「急袭猛禽」怪兽）和黑洞，场上有急袭猛禽-模拟伯劳（攻 1100；送去墓地的回合，把墓地的这张卡除外，
从卡组把 1 张其他的「急袭猛禽」卡加入手卡），墓地有急袭猛禽-归来（自己的「急袭猛禽」怪兽被效果破坏的场合，把墓地的这张卡除外，从卡组把 1 张「急袭猛禽」卡加入手卡），卡组有 2 只急袭猛禽-反派雕（攻 700；
自己场上的怪兽只有「急袭猛禽」怪兽的场合，从手卡特殊召唤）。对方场上有宇宙女王（攻 2900）。

黑洞把模拟伯劳一起破坏，2 只反派雕都加入手卡，一只靠驱逐伯劳出场，一只把自己特殊召唤：1300 + 700 + 700。 -/

def puzzle874 (lp : Nat) : State :=
  State.setup
    { hand := [raidraptorVanishingLanius, darkHole], monsters := [raidraptorMimicryLanius.toMonster],
      grave := [raidraptorReturn], deck := [raidraptorHeelEagle, raidraptorHeelEagle] }
    { lp, monsters := [cosmoQueen.toMonster] }

theorem puzzle874_line :
    (puzzle874 2700).isLethal [.activate 1 none, .pass, .pass, .trigger 0 none [0], .pass, .pass,
      .choose (some (.deck 0 false)), .activateGrave 0 none [], .pass, .pass, .choose (some (.deck 0 false)),
      .summon 0 [], .pass, .pass, .ignite 0 [] none, .pass, .pass, .choose (some (.hand 0 false)),
      .rise false 0 none [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle874_wins : (puzzle874 2700).Wins := by win_search

theorem puzzle874_lp2701 : ¬ (puzzle874 2701).Wins := by no_win_search

/-- 急袭猛禽-归来：自己场上的「急袭猛禽」怪兽被效果破坏的场合，把墓地的这张卡除外，从卡组把 1 张「急袭猛禽」卡加入手卡，魔法·陷阱卡也可以；被战斗破坏的、对方的、其他怪兽不行，1 回合只能用 1 次。这张卡发动的话，
条件是被战斗破坏，把自己墓地 1 只「急袭猛禽」怪兽加入手卡 -/
theorem puzzle874_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let t := fun (i : Nat) => [Action.trigger 0 none [i]] ++ p;
    let k := raidraptorReturn; let x := raidraptorVanishingLanius; let y := axeRaider.toMonster;
    let d := offeringsToTheDoomed; let w := [Action.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p;
    let s := fun (h g : List Card) (a b : List Monster) (t : List SetCard) => State.setup
      { hand := h, grave := g, monsters := a, deck := [raidraptorCall, hyo, x], spellTraps := t }
        { monsters := b, spellTraps := [v] }; let z := x.toMonster; let q := cosmoQueen.toMonster;
    [see (s [d] [k] [z] [y] [v]) (o 0 ++ t 0 ++ c 0), see (s [d] [k] [z] [y] [v]) (o 0 ++ t 0 ++ c 2),
      see (s [d] [k] [z] [y] [v]) (o 0 ++ t 0 ++ c 1), see (s [d] [k] [y] [z] [v]) (o 0 ++ t 0),
      see (s [d] [k] [y] [z] [v]) ([.activate 0 (some (.monster .opp 0))] ++ p ++ t 0),
      see (s [] [k] [z] [q] [v]) (w ++ t 0),
      see (s [] [] [z] [q] [k.toSet]) (w ++ [.activateSet 0 (some (.grave .mine 0))] ++ p),
      see (s [d] [] [z] [y] [k.toSet, v]) (o 0 ++ [.activateSet 0 (some (.grave .mine 0))]),
      see (s [d, d] [k, k] [z, z] [y] [v]) (o 0 ++ t 0 ++ c 0 ++ o 0 ++ t 0)] =
    [some ([[], ["巨斧袭击者"], ["急袭猛禽-驱逐伯劳", "给死者的供物"], [], ["急袭猛禽-呼唤"], []], [[8000, 8000], [], [1700]]),
      some ([[], ["巨斧袭击者"], ["急袭猛禽-驱逐伯劳", "给死者的供物"], [], ["急袭猛禽-驱逐伯劳"], []], [[8000, 8000], [], [1700]]), none,
      none, none, none, some ([[], ["宇宙女王"], ["急袭猛禽-归来"], [], ["急袭猛禽-驱逐伯劳"], []], [[6400, 8000], [], [2900]]),
      none, none] := by decide +kernel

/-- 急袭猛禽-模拟伯劳：送去墓地的回合，把墓地的这张卡除外，从卡组把 1 张其他名字的「急袭猛禽」卡加入手卡，以前就在墓地的不行，1 回合只能用 1 次；召唤·特殊召唤的回合，自己场上的「急袭猛禽」怪兽全部上升 1 星，
只能用 1 次 -/
theorem puzzle874_lanius_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.me.monsters.map (·.level)]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let u := fun (i : Nat) => [Action.activateGrave i none] ++ p;
    let k := raidraptorMimicryLanius; let x := raidraptorCall; let f := [Action.activate 0 none] ++ p;
    let z := raidraptorVanishingLanius.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [k, k, x, hyo], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let i := [Action.ignite 0 [] none] ++ p; let j := [Action.ignite 1 [] none] ++ p; let y := battleOx.toMonster;
    [see (s [foolishBurial] [] []) (f ++ c 0 ++ u 0 ++ c 1), see (s [foolishBurial] [] []) (f ++ c 0 ++ u 0 ++ c 0),
      see (s [foolishBurial] [] []) (f ++ c 0 ++ u 0 ++ c 2), see (s [] [k] []) (u 0),
      see (s [foolishBurial] [k] []) (f ++ c 0 ++ u 0),
      see (s [foolishBurial, foolishBurial] [] []) (f ++ c 0 ++ u 0 ++ c 1 ++ f ++ c 0 ++ u 1),
      see (s [k] [] [z, y]) ([.summon 0 []] ++ p ++ [.ignite 2 [] none] ++ p),
      see (s [k] [] [z]) ([.summon 0 []] ++ p ++ j ++ [.ignite 1 [] none]), see (s [] [] [k.toMonster, z]) i] =
    [some ([[], ["巨斧袭击者"], ["愚蠢的埋葬"], [], ["急袭猛禽-呼唤"], []], [[8000, 8000], [], [1700], []]), none, none, none,
      none, none, some ([["急袭猛禽-驱逐伯劳", "牛头人", "急袭猛禽-模拟伯劳"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [1300,
      1700, 1100], [1700], [5, 4, 5]]), none, none] := by decide +kernel

/-- 不死世界（密码 4064256）的替身，放在场地区域，成长的花朵只看它在不在（残局 726 的 `zombieWorld` 是同一张卡）。

导入不了（场上和墓地的怪兽都变成不死族），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def zombieWorldField : Card :=
  { name := "不死世界", kind := .spell .field .nothing, ifControl := [{ count := 99 }] }

/-! ## 残局 875：成长的花朵、暗道化师 彼得、不知火流 才华之阵

自己手卡有黑洞和愚蠢的埋葬，场上有暗道化师 彼得（攻 500；被送去墓地时，把墓地的这张卡除外，从手卡·卡组特殊召唤 1 只同名怪兽），盖放着不知火流 才华之阵（从手卡特殊召唤 1 只不死族怪兽），卡组有成长的花朵（被送去墓地的场合，
把墓地的这张卡除外，从卡组把 1 只 5 星以上的不死族怪兽加入手卡；之后这个回合自己只能特殊召唤不死族怪兽）、另一只暗道化师 彼得和龙骨鬼（攻 2400，6 星不死族）。对方场上有宇宙女王（攻 2900）。

彼得不是不死族，所以先用黑洞，等第二只彼得出场以后，再把成长的花朵送去墓地：500 + 2400。 -/

def puzzle875 (lp : Nat) : State :=
  State.setup
    { hand := [darkHole, foolishBurial], monsters := [petenTheDarkClown.toMonster],
      deck := [glowUpBloom, petenTheDarkClown, ryuKokki], spellTraps := [shiranuiStyleSuccess.toSet] }
    { lp, monsters := [cosmoQueen.toMonster] }

theorem puzzle875_line :
    (puzzle875 2900).isLethal [.activate 0 none, .pass, .pass, .trigger 0 none [0], .pass, .pass,
      .choose (some (.deck 1 false)), .activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .trigger 0 none [1], .pass, .pass, .choose (some (.altAt 0 (.deck 0 false))), .activateSet 0 none [],
      .pass, .pass, .choose (some (.hand 0 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle875_wins : (puzzle875 2900).Wins := by win_search

theorem puzzle875_lp2901 : ¬ (puzzle875 2901).Wins := by no_win_search

/-- 成长的花朵：被送去墓地的场合，把墓地的这张卡除外，从卡组把 1 只 5 星以上的不死族怪兽加入手卡，场地区域有不死世界的话也可以特殊召唤，1 回合只能用 1 次；发动以后，这个回合自己只能特殊召唤不死族怪兽 -/
theorem puzzle875_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger 0 none [i]] ++ p;
    let k := glowUpBloom; let q := raigekiBreak.toSet; let e := { zombieWorldField.toSet with faceUp := true };
    let f := [Action.activate 0 none] ++ p;
    let s := fun (h g : List Card) (a b : List SetCard) => State.setup
      { hand := h, grave := g, deck := [ryuKokki, hyo, skullServant, k, k], spellTraps := a }
        { monsters := [axeRaider.toMonster], spellTraps := b };
    let w := [Action.activateSet 0 (some (.monster .opp 0)) [0]] ++ p;
    let x := fun i => [Action.choose (some (.altAt i (.deck 0 false)))];
    let y := [Action.choose (some (.altAt 0 (.deck 2 false)))]; let j := [foolishBurial, monsterReborn];
    let z := fun i => [Action.activate 0 (some (.grave .mine i))] ++ p;
    [see (s [k] [] [q] [v]) (w ++ t 0 ++ x 0), see (s [k] [] [q] [v]) (w ++ t 0 ++ x 1),
      see (s [k] [] [q] [v]) (w ++ t 0 ++ y), see (s [k] [] [q] [e]) (w ++ t 0 ++ x 1),
      see (s [k] [] [q] [e]) (w ++ t 0 ++ x 0),
      see (s [foolishBurial, foolishBurial] [] [v] [v]) (f ++ c 3 ++ t 0 ++ x 0 ++ f ++ c 2 ++ t 1),
      see (s [foolishBurial, cyberDragon] [] [v] [v]) (f ++ c 3 ++ t 0 ++ x 0 ++ [.proc 0 false []]),
      see (s [cyberDragon] [] [v] [v]) ([.proc 0 false []] ++ p),
      see (s j [skullServant, hyo] [v] [v]) (f ++ c 3 ++ t 2 ++ x 0 ++ z 0),
      see (s j [skullServant, hyo] [v] [v]) (f ++ c 3 ++ t 2 ++ x 0 ++ z 1)] =
    [some ([[], [], ["雷破"], ["巨斧袭击者"], ["龙骨鬼"], [], ["成长的花朵"], []], [[8000, 8000], [], []]), none, none,
      some ([["龙骨鬼"], [], ["雷破"], ["巨斧袭击者"], [], [], ["成长的花朵"], []], [[8000, 8000], [2400], []]), some ([[], [],
      ["雷破"], ["巨斧袭击者"], ["龙骨鬼"], [], ["成长的花朵"], []], [[8000, 8000], [], []]), none, none, some ([["电子龙"],
      ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [2100], [1700]]), some ([["白骨"], ["巨斧袭击者"], ["冰",
      "愚蠢的埋葬", "死者苏生"], [], ["龙骨鬼"], [], ["成长的花朵"], []], [[8000, 8000], [300], [1700]]), none] := by decide +kernel

/-- 暗道化师 彼得：被送去墓地时，把墓地的这张卡除外，从手卡·卡组特殊召唤 1 只同名怪兽，从场上、从卡组送去的都可以；为召唤而解放的、作为代价丢弃的错过时点 -/
theorem puzzle875_peten_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let t := fun (i : Nat) => [Action.trigger 0 none [i]] ++ p;
    let k := petenTheDarkClown; let d := offeringsToTheDoomed; let f := [Action.activate 0 none] ++ p;
    let s := fun (h : List Card) (a : List Monster) (t : List SetCard) => State.setup
      { hand := h, monsters := a, deck := [hyo, k, k], spellTraps := t }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    [see (s [d] [k.toMonster] [v]) (o 0 ++ t 0 ++ c 1), see (s [d] [k.toMonster] [v]) (o 0 ++ t 0 ++ c 0),
      see (s [d, k] [k.toMonster] [v]) (o 0 ++ t 0 ++ [.choose (some (.hand 0 false))]),
      see (s [foolishBurial] [] [v]) (f ++ c 1 ++ t 0 ++ c 1),
      see (s [summonedSkull] [k.toMonster] [v]) ([.summon 0 [0]] ++ t 0),
      see (s [k] [] [raigekiBreak.toSet]) ([.activateSet 0 (some (.monster .opp 0)) [0]] ++ p ++ t 0)] =
    [some ([["暗道化师 彼得"], ["巨斧袭击者"], ["给死者的供物"], [], [], [], ["暗道化师 彼得"], []], [[8000, 8000], [500], [1700]]),
      none, some ([["暗道化师 彼得"], ["巨斧袭击者"], ["给死者的供物"], [], [], [], ["暗道化师 彼得"], []], [[8000, 8000], [500],
      [1700]]), some ([["暗道化师 彼得"], ["巨斧袭击者"], ["愚蠢的埋葬"], [], [], [], ["暗道化师 彼得"], []], [[8000, 8000], [500],
      [1700]]), none, none] := by decide +kernel

/-- 不知火流 才华之阵：从手卡特殊召唤 1 只不死族怪兽，那只怪兽从场上离开的话除外。把墓地的这张卡除外，自己场上 1 只不死族怪兽这个回合不受其他卡的效果影响，在对方发动效果以后也可以。两个效果合起来 1 回合只能用 1 次 -/
theorem puzzle875_shiranui_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := shiranuiStyleSuccess; let n := ryuKokki; let y := axeRaider.toMonster;
    let u := fun (i : Nat) => [Action.activateGrave 0 (some (.monster .mine i))] ++ p;
    let f := [Action.activateSet 0 none] ++ p; let i := fun i => [Action.choose (some (.hand i false))];
    let s := fun (h g : List Card) (a : List Monster) (t u : List SetCard) => State.setup
      { hand := h, grave := g, monsters := a, spellTraps := t } { hand := [hyo], monsters := [y], spellTraps := u };
      let q := [raigekiBreak.toSet]; let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let w := [Action.activate 0 none, .activateSet 0 (some (.monster .mine 0)) [0]] ++ p;
    let d := offeringsToTheDoomed; let m := n.toMonster; let z := k.toSet;
    [see (s [n, hyo] [] [] [z, v] [v]) (f ++ i 0), see (s [n, hyo] [] [] [z, v] [v]) (f ++ i 1),
      see (s [d, n] [] [] [z, v] [v]) (f ++ i 1 ++ o 0), see (s [n] [] [] [z, v] [v]) (f ++ i 0 ++ u 0),
      see (s [hinotama] [k] [m, y] [v] q) (u 0 ++ w), see (s [hinotama] [k] [m, y] [v] q) w,
      see (s [hinotama] [k] [m, y] [v] q) (u 1), see (s [d] [k] [m, y] [v] [v]) (u 0 ++ o 0),
      see (s [n] [k] [m, y] [z, v] [v]) (u 0 ++ f)] =
    [some ([["龙骨鬼"], ["巨斧袭击者"], ["不知火流 才华之阵"], [], ["冰"], ["冰"], [], []], [[8000, 8000], [2400], [1700]]), none,
      some ([[], ["巨斧袭击者"], ["不知火流 才华之阵", "给死者的供物"], [], [], ["冰"], ["龙骨鬼"], []], [[8000, 8000], [], [1700]]),
      none, some ([["龙骨鬼", "巨斧袭击者"], ["巨斧袭击者"], ["火球"], ["冰", "雷破"], [], [], ["不知火流 才华之阵"], []], [[8000, 7500],
      [2400, 1700], [1700]]), some ([["巨斧袭击者"], ["巨斧袭击者"], ["不知火流 才华之阵", "龙骨鬼", "火球"], ["冰", "雷破"], [], [], [],
      []], [[8000, 7500], [1700], [1700]]), none, some ([["龙骨鬼", "巨斧袭击者"], ["巨斧袭击者"], ["给死者的供物"], [], [], ["冰"],
      ["不知火流 才华之阵"], []], [[8000, 8000], [2400, 1700], [1700]]), none] := by decide +kernel

end YuGiOh.Puzzles
