import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 951～975

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 951：暗黑骑士 盖亚本源、疾走的暗黑骑士 盖亚

自己手卡有暗黑骑士 盖亚本源（从手卡把 1 只 5 星以上的怪兽送去墓地，这张卡从手卡特殊召唤；战士族怪兽上级召唤的场合可以作为 2 只的数量解放；双方的战斗阶段把墓地的这张卡除外，
攻击力和原本攻击力不同的 1 只怪兽的攻击力变成原本数值）、疾走的暗黑骑士 盖亚（攻 2300，7 星，战士族；可以不用解放作召唤，那样的话原本攻击力变成 1900）和加尔瓦斯（6 星）。对方场上的双生精灵
（攻 1900）装备着恶魔之斧（攻击力上升 1000）。

加尔瓦斯送去墓地，特殊召唤暗黑骑士 盖亚本源，只解放它 1 只就能上级召唤疾走的暗黑骑士 盖亚；战斗阶段再把墓地的它除外，双生精灵变回 1900：2300 − 1900。不用解放召唤的话只有 1900，打不过。 -/

def puzzle951 (lp : Nat) : State :=
  State.setup
    { hand := [gaiaTheFierceKnightOrigin, chargingGaiaTheFierceKnight, garvas] }
    { lp, monsters := [geminiElf.toMonster],
      spellTraps := [{ axeOfDespair.toFaceUp with attached := some 0 }] }

theorem puzzle951_line :
    (puzzle951 400).isLethal [.rise false 0 none [1], .pass, .pass, .summon 0 [0], .pass, .pass, .toBattle,
      .pass, .pass, .activateGrave 1 (some (.monster .opp 0)) [], .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle951_wins : (puzzle951 400).Wins := by win_search

theorem puzzle951_lp401 : ¬ (puzzle951 401).Wins := by no_win_search

/-- 疾走的暗黑骑士 盖亚：可以不用解放作召唤，那样的话原本攻击力变成 1900（盖放不行）；解放 2 只召唤的是 2300；这张卡被解放的场合，可以从卡组把 1 只「混沌战士」怪兽加入手卡（冰不行，也可以不发动）。
来自地狱的使者：可以解放 1 只作召唤，那样的话是 5 星、1300/900（盖放不行），能和白骨同调召唤 6 星的大地之骑士 盖亚骑士；解放 2 只的是 7 星、2600/1800；不能用死者苏生特殊召唤。卓尔加：
为上级召唤而解放的话，必定回复 2000 基本分 -/
theorem puzzle951_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.me.monsters.map (·.level)]);
    let p := [Action.pass, .pass];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let e := Action.extraSummon 0 [0, 1] false .main;
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [blackLusterSoldier5405694, umi, hyo],
        extra := [gaiaKnightTheForceOfEarth] } { grave := [emissaryFromPandemonium] };
    let k := chargingGaiaTheFierceKnight; let q := emissaryFromPandemonium; let y := axeRaider.toMonster;
    let i := skullServant.toMonster; let z := zolga.toMonster;
    let u := fun (l : List Nat) => [Action.summon 0 l] ++ p;
    [see (s [k] []) (u []), see (s [k] [y, y]) (u [0, 1]), see (s [k] [y]) (u [0]), see (s [k] []) [.set 0 []],
      see (s [summonedSkull] [k.toMonster]) ([.summon 0 [0]] ++ t 0 ++ c 0),
      see (s [summonedSkull] [k.toMonster]) ([.summon 0 [0]] ++ t 0 ++ c 2),
      see (s [summonedSkull] [k.toMonster]) ([.summon 0 [0], .pass] ++ p),
      see (s [q] [y, i]) (u [0]), see (s [q] [y, y]) (u [0, 1]), see (s [q] [y]) (u []), see (s [q] [y]) [.set 0 [0]],
      see (s [q] [y, i]) (u [0] ++ [e] ++ p), see (s [q] [y, y, i]) (u [0, 1] ++ [e]),
      see (s [monsterReborn] []) [.activate 0 (some (.grave .opp 0))],
      see (s [summonedSkull] [z]) ([.summon 0 [0]] ++ t 0), see (s [k] [z, y]) ([.summon 0 [0, 1]] ++ t 0),
      see (s [summonedSkull] [z]) [.summon 0 [0], .pass]] =
    [some ([["疾走的暗黑骑士 盖亚"], [], [], [], [], ["来自地狱的使者"], [], []], [[8000, 8000], [1900], [], [2100], [7]]),
      some ([["疾走的暗黑骑士 盖亚"], [], [], [], ["巨斧袭击者", "巨斧袭击者"], ["来自地狱的使者"], [], []], [[8000, 8000], [2300], [],
      [2100], [7]]), none, none, some ([["恶魔召唤"], [], ["混沌战士"], [], ["疾走的暗黑骑士 盖亚"], ["来自地狱的使者"], [], []],
      [[8000, 8000], [2500], [], [1200], [6]]), none, some ([["恶魔召唤"], [], [], [], ["疾走的暗黑骑士 盖亚"], ["来自地狱的使者"],
      [], []], [[8000, 8000], [2500], [], [1200], [6]]), some ([["白骨", "来自地狱的使者"], [], [], [], ["巨斧袭击者"],
      ["来自地狱的使者"], [], []], [[8000, 8000], [300, 1300], [], [200, 900], [1, 5]]), some ([["来自地狱的使者"], [], [],
      [], ["巨斧袭击者", "巨斧袭击者"], ["来自地狱的使者"], [], []], [[8000, 8000], [2600], [], [1800], [7]]), none, none,
      some ([["大地之骑士 盖亚骑士"], [], [], [], ["巨斧袭击者", "白骨", "来自地狱的使者"], ["来自地狱的使者"], [], []], [[8000, 8000],
      [2600], [], [800], [6]]), none, none, some ([["恶魔召唤"], [], [], [], ["卓尔加"], ["来自地狱的使者"], [], []], [[10000,
      8000], [2500], [], [1200], [6]]), some ([["疾走的暗黑骑士 盖亚"], [], [], [], ["卓尔加", "巨斧袭击者"], ["来自地狱的使者"], [],
      []], [[10000, 8000], [2300], [], [2100], [7]]), none] := by decide +kernel

/-- 暗黑骑士 盖亚本源：从手卡把 1 只 5 星以上的怪兽送去墓地（冰不行），从手卡特殊召唤，1 回合只能用 1 次；战士族怪兽（疾走的暗黑骑士 盖亚）上级召唤可以只解放它 1 只，魔法师族的宇宙女王不行；
战斗阶段把墓地的它除外，1 只攻击力和原本攻击力不同的怪兽变回原本的攻击力，自己的怪兽也行，主要阶段、攻击力没有变化的怪兽不行 -/
theorem puzzle951_origin_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (h : List Card) (m : List Monster) (e : List Monster) => State.setup
      { hand := h, monsters := m, grave := [gaiaTheFierceKnightOrigin] }
        { monsters := e, spellTraps := [{ axeOfDespair.toFaceUp with attached := some 5 }] };
    let k := gaiaTheFierceKnightOrigin; let q := chargingGaiaTheFierceKnight;
    let g := { geminiElf.toMonster with id := 5 }; let y := axeRaider.toMonster;
    let r := fun (i j : Nat) => [Action.rise false i none [j]] ++ p;
    let u := fun (i j : Nat) => [Action.activateGrave i (some (.monster .opp j))] ++ p;
    [see (s [k, garvas] [] [g]) (r 0 0), see (s [k, hyo] [] [g]) (r 0 0),
      see (s [k, garvas, k, summonedSkull] [] [g]) (r 0 0 ++ r 0 1),
      see (s [q] [k.toMonster] [g]) ([.summon 0 [0]] ++ p), see (s [cosmoQueen] [k.toMonster] [g]) [.summon 0 [0]],
      see (s [cosmoQueen] [k.toMonster, y] [g]) ([.summon 0 [0, 1]] ++ p), see (s [] [y] [g, y]) (b ++ u 0 0),
      see (s [] [y] [g, y]) (b ++ u 0 1), see (s [] [y] [g, y]) (u 0 0),
      see (s [rushRecklessly] [y] [g]) (b ++ [.activate 0 (some (.monster .mine 0))]
        ++ p ++ [.activateGrave 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["暗黑骑士 盖亚本源"], ["双生精灵"], [], [], ["暗黑骑士 盖亚本源", "加尔瓦斯"], [], [], ["恶魔之斧"]], [[8000, 8000], [1600],
      [2900], [1200], [900]]), none, none, some ([["疾走的暗黑骑士 盖亚"], ["双生精灵"], [], [], ["暗黑骑士 盖亚本源", "暗黑骑士 盖亚本源"],
      [], [], ["恶魔之斧"]], [[8000, 8000], [2300], [2900], [2100], [900]]), none, some ([["宇宙女王"], ["双生精灵"], [],
      [], ["暗黑骑士 盖亚本源", "暗黑骑士 盖亚本源", "巨斧袭击者"], [], [], ["恶魔之斧"]], [[8000, 8000], [2900], [2900], [2450],
      [900]]), some ([["巨斧袭击者"], ["双生精灵", "巨斧袭击者"], [], [], [], [], [], ["恶魔之斧"]], [[8000, 8000], [1700], [1900,
      1700], [1150], [900, 1150]]), none, none, some ([["巨斧袭击者"], ["双生精灵"], [], [], ["突进"], [], [], ["恶魔之斧"]],
      [[8000, 8000], [1700], [2900], [1150], [900]])] := by decide +kernel

/-! ## 残局 952：巨岩龙、沙沼怪

自己手卡有巨岩龙（把自己墓地的岩石族怪兽除外才能特殊召唤，原本的攻击力·守备力是除外的数量 × 700）和岩石巨兵（岩石族），盖放着雷破（丢弃 1 张手卡，场上 1 张卡破坏），场上有里侧守备表示的沙沼怪（攻 1000，守 2000；
里侧守备表示的这张卡被战斗以外的方式破坏送去墓地时，原本的攻击力·守备力交换并特殊召唤），墓地有磁石战士α（岩石族）。对方场上有冰（攻 800）。

丢弃岩石巨兵，用雷破把自己的沙沼怪破坏，它以 2000 攻击力特殊召唤；墓地 2 只岩石族怪兽除外，巨岩龙是 1400：2000 + 1400 − 800。用雷破破坏冰、沙沼怪反转召唤的话是 1000 + 1400。 -/

def puzzle952 (lp : Nat) : State :=
  State.setup
    { hand := [megarockDragon, giantSoldierOfStone], monsters := [sandMoth.toMonster .faceDown],
      spellTraps := [raigekiBreak.toSet], grave := [alphaTheMagnetWarrior] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle952_line :
    (puzzle952 2600).isLethal [.activateSet 0 (some (.monster .mine 0)) [1], .pass, .pass, .trigger 0 none,
      .pass, .pass, .proc 0 false [3, 7], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle952_wins : (puzzle952 2600).Wins := by win_search

theorem puzzle952_lp2601 : ¬ (puzzle952 2601).Wins := by no_win_search

/-- 巨岩龙：不能通常召唤，把自己墓地的岩石族怪兽除外特殊召唤，1 只就行，每只 700（冰不行，不除外不行，守备表示也可以）。沙沼怪：里侧守备表示的被雷破破坏送去墓地时，必定特殊召唤，攻击力·守备力变成 2000/1000；
表侧表示的被破坏不行 -/
theorem puzzle952_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let s := fun (h g : List Card) (m : List Monster) (o : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, spellTraps := [raigekiBreak.toSet] } { monsters := o };
    let k := megarockDragon; let g := giantSoldierOfStone; let q := sandMoth; let y := axeRaider.toMonster;
    let r := fun (l : List Nat) => [Action.proc 0 false l] ++ p;
    let u := [Action.activateSet 0 (some (.monster .mine 0)) [0]] ++ p;
    [see (s [k] [g, hyo, q, g] [] []) (r [3]), see (s [k] [g, hyo, q, g] [] []) (r [3, 11, 15]),
      see (s [k] [g, hyo, q, g] [] []) (r [7]), see (s [k] [g, hyo, q, g] [] []) (r []),
      see (s [k] [g, hyo, q, g] [] []) ([.proc 0 true [3, 15]] ++ p), see (s [k] [g] [y, y] []) [.summon 0 [0, 1]],
      see (s [umi] [] [q.toMonster .faceDown] []) (u ++ t 0),
      see (s [umi] [] [q.toMonster .faceDown] []) (u ++ [.pass]),
      see (s [umi] [] [q.toMonster .defense] []) (u ++ t 0),
      see (s [umi] [] [q.toMonster .faceDown] []) [.changePosition 0]] =
    [some ([["巨岩龙"], [], [], [], ["冰", "沙沼怪", "岩石巨兵"], [], ["雷破"], [], ["岩石巨兵"], []], [[8000, 8000], [700], [],
      [700], []]), some ([["巨岩龙"], [], [], [], ["冰"], [], ["雷破"], [], ["岩石巨兵", "沙沼怪", "岩石巨兵"], []], [[8000,
      8000], [2100], [], [2100], []]), none, none, some ([["巨岩龙"], [], [], [], ["冰", "沙沼怪"], [], ["雷破"], [],
      ["岩石巨兵", "岩石巨兵"], []], [[8000, 8000], [1400], [], [1400], []]), none, some ([["沙沼怪"], [], [], [], ["海",
      "雷破"], [], [], [], [], []], [[8000, 8000], [2000], [], [1000], []]), none, none, some ([["沙沼怪"], [],
      ["海"], [], [], [], ["雷破"], [], [], []], [[8000, 8000], [1000], [], [2000], []])] := by decide +kernel

/-- 重机货列车 起重货车：自己场上有机械族·地属性怪兽召唤·特殊召唤的场合（光属性的超时空战斗机 V形蛇不行），可以从手卡特殊召唤，原本的攻击力·守备力变成一半；1 回合只能用 1 次；上级召唤的不变。
为了让超量怪兽的效果发动而从超量素材取除送去墓地的场合，可以把对方场上 1 张卡破坏（取除的是冰的话没有，自己的卡不行） -/
theorem puzzle952_derricrane_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m }
      { monsters := [axeRaider.toMonster], spellTraps := [umi.toSet] };
    let k := heavyFreightTrainDerricrane; let i := inpachi;
    let x :=
      { special superdreadnoughtRailCannonGustavMax.toMonster .extra with xyzMats := [(k, false), (hyo, false)] };
      let u := [Action.summon 0 [], .trigger 0 none] ++ p;
      let d := fun (l : List Nat) (z : Target) => [Action.ignite 0 l none] ++ p ++ [.trigger 0 (some z)] ++ p;
    [see (s [i, k] [] []) u, see (s [i, k] [] []) ([.summon 0 []] ++ [.pass]), see (s [gradius, k] [] []) u,
      see (s [monsterReborn, k] [i] []) ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none] ++ p),
      see (s [i, k, k] [] []) (u ++ [.trigger 0 none]),
      see (s [k] [] [inpachi.toMonster, i.toMonster]) ([.summon 0 [0, 1]] ++ p),
      see (s [] [] [x]) (d [0] (.monster .opp 0)), see (s [] [] [x]) (d [0] (.spellTrap .opp 0)),
      see (s [] [] [x]) (d [1] (.monster .opp 0)), see (s [] [] [x]) (d [0] (.monster .mine 0)),
      see (s [] [] [x]) ([.ignite 0 [0] none] ++ p ++ [.pass])] =
    [some ([["大木人18", "重机货列车 起重货车"], ["巨斧袭击者"], [], [], [], [], [], ["海"]], [[8000, 8000], [1600, 1400],
      [1700], [1900, 1000], [1150]]), some ([["大木人18"], ["巨斧袭击者"], ["重机货列车 起重货车"], [], [], [], [], ["海"]],
      [[8000, 8000], [1600], [1700], [1900], [1150]]), none, some ([["大木人18", "重机货列车 起重货车"], ["巨斧袭击者"], [],
      [], ["死者苏生"], [], [], ["海"]], [[8000, 8000], [1600, 1400], [1700], [1900, 1000], [1150]]), none,
      some ([["重机货列车 起重货车"], ["巨斧袭击者"], [], [], ["大木人18", "大木人18"], [], [], ["海"]], [[8000, 8000], [2800],
      [1700], [2000], [1150]]), some ([["超重型炮塔列车 古斯塔夫最大炮"], [], [], [], ["重机货列车 起重货车"], ["巨斧袭击者"], [],
      ["海"]], [[8000, 6000], [3000], [], [3000], []]), some ([["超重型炮塔列车 古斯塔夫最大炮"], ["巨斧袭击者"], [], [],
      ["重机货列车 起重货车"], ["海"], [], []], [[8000, 6000], [3000], [1700], [3000], [1150]]), none, none,
      some ([["超重型炮塔列车 古斯塔夫最大炮"], ["巨斧袭击者"], [], [], ["重机货列车 起重货车"], [], [], ["海"]], [[8000, 6000], [3000],
      [1700], [3000], [1150]])] := by decide +kernel

/-! ## 残局 953：伟大魔兽 加泽特、千之能量

自己手卡有伟大魔兽 加泽特（6 星，攻击力变成上级召唤时解放的怪兽原本攻击力的 2 倍）和千之能量（自己场上表侧表示的 2 星通常怪兽原本的攻击力·守备力上升 1000），场上有数字机灵（攻 1500）和海皇的长枪兵（攻 1400），
都是 2 星通常怪兽。对方场上有恶魔召唤（攻 2500）。

先发动千之能量，2 只变成 2500 和 2400，再解放数字机灵：离开场上以后看的是卡片上写的攻击力，伟大魔兽 加泽特是 1500 × 2，不是 2500 × 2。3000 − 2500 + 2400。
解放海皇的长枪兵的话是 300 + 2500。 -/

def puzzle953 (lp : Nat) : State :=
  State.setup
    { hand := [greatMajuGarzett, thousandEnergy],
      monsters := [digitron.toMonster, atlanteanPikeman.toMonster] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle953_line :
    (puzzle953 2900).isLethal [.activate 1 none, .pass, .pass, .summon 0 [0], .pass, .pass, .toBattle, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle953_wins : (puzzle953 2900).Wins := by win_search

theorem puzzle953_lp2901 : ¬ (puzzle953 2901).Wins := by no_win_search

/-- 伟大魔兽 加泽特（6 星，解放 1 只）：攻击力变成那只怪兽原本攻击力的 2 倍，装备了恶魔之斧的、里侧表示的也看原本的数值，「?」当作 0；盖放的没有。合成魔兽 加泽特（7 星，解放 2 只）：
变成 2 只原本攻击力的合计。之后装备恶魔之斧照样上升 1000，变成里侧守备表示的话回到 0 -/
theorem puzzle953_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let s := fun (h : List Card) (m : List Monster) => State.setup { hand := h, monsters := m } {};
    let k := greatMajuGarzett; let q := majuGarzett; let y := axeRaider.toMonster; let i := hyo.toMonster;
    let u := fun (l : List Nat) => [Action.summon 0 l] ++ p;
    [see (s [k] [y, i]) (u [0]), see (s [k] [y, i]) (u [1]), see (s [k] [y, i]) (u [0, 1]),
      see (s [q] [y, i]) (u [0, 1]), see (s [q] [y, i]) (u [0]), see (s [axeOfDespair, k] [y]) (o 0 ++ u [0]),
      see (s [k] [q.toMonster]) (u [0]), see (s [k] [axeRaider.toMonster .faceDown]) (u [0]),
      see (s [k] [y]) [.set 0 [0]], see (s [k, axeOfDespair] [y]) (u [0] ++ o 0),
      see (s [k, bookOfMoon] [y]) (u [0] ++ o 0)] =
    [some ([["冰", "伟大魔兽 加泽特"], [], [], [], ["巨斧袭击者"], [], [], []], [[8000, 8000], [800, 3400], [], [1200, 0],
      []]), some ([["巨斧袭击者", "伟大魔兽 加泽特"], [], [], [], ["冰"], [], [], []], [[8000, 8000], [1700, 1600], [],
      [1150, 0], []]), none, some ([["合成魔兽 加泽特"], [], [], [], ["巨斧袭击者", "冰"], [], [], []], [[8000, 8000],
      [2500], [], [0], []]), none, some ([["伟大魔兽 加泽特"], [], [], [], ["巨斧袭击者", "恶魔之斧"], [], [], []], [[8000,
      8000], [3400], [], [0], []]), some ([["伟大魔兽 加泽特"], [], [], [], ["合成魔兽 加泽特"], [], [], []], [[8000,
      8000], [0], [], [0], []]), some ([["伟大魔兽 加泽特"], [], [], [], ["巨斧袭击者"], [], [], []], [[8000, 8000],
      [3400], [], [0], []]), some ([["伟大魔兽 加泽特"], [], [], [], ["巨斧袭击者"], [], [], []], [[8000, 8000], [0], [],
      [0], []]), some ([["伟大魔兽 加泽特"], [], [], [], ["巨斧袭击者"], [], ["恶魔之斧"], []], [[8000, 8000], [4400], [],
      [0], []]), some ([["伟大魔兽 加泽特"], [], [], [], ["巨斧袭击者", "月之书"], [], [], []], [[8000, 8000], [0], [], [0],
      []])] := by decide +kernel

/-- 千之能量：自己场上表侧表示的 2 星通常怪兽（效果怪兽念力王牌机师、里侧表示的、对方的都不算）原本的攻击力·守备力上升 1000，之前装备的恶魔之斧照样算，没有这样的怪兽不能发动；变成里侧守备表示的话回到原来的数值，
解放给伟大魔兽 加泽特的话看卡片上写的 1500。三角力量：1 星通常怪兽上升 2000，发动 2 张就是 4000 -/
theorem puzzle953_energy_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m } { monsters := [digitron.toMonster, skullServant.toMonster] };
    let k := thousandEnergy; let q := trianglePower; let i := digitron.toMonster; let a := psychicAce.toMonster;
    let w := skullServant.toMonster; let h := [Action.activate 0 none] ++ p;
    [see (s [k] [i, a, hyo.toMonster]) h, see (s [k] [i, digitron.toMonster .faceDown, w]) h,
      see (s [k] [a, hyo.toMonster]) h, see (s [q] [w, i, goblinCalligrapher.toMonster]) h, see (s [q] [i, a]) h,
      see (s [q, q] [w]) (h ++ h),
      see (s [axeOfDespair, k] [i]) (o 0 ++ h), see (s [k, greatMajuGarzett] [i]) (h ++ [.summon 0 [0]] ++ p),
      see (s [k, bookOfMoon] [i]) (h ++ o 0)] =
    [some ([["数字机灵", "念力王牌机师", "冰"], ["数字机灵", "白骨"], [], [], ["千之能量"], [], [], []], [[8000, 8000], [2500, 1000,
      800], [1500, 300], [1000, 0, 1200], [0, 200]]), some ([["数字机灵", "数字机灵", "白骨"], ["数字机灵", "白骨"], [], [],
      ["千之能量"], [], [], []], [[8000, 8000], [2500, 1500, 300], [1500, 300], [1000, 0, 200], [0, 200]]), none,
      some ([["白骨", "数字机灵", "落空哥布林"], ["数字机灵", "白骨"], [], [], ["三角力量"], [], [], []], [[8000, 8000], [2300, 1500,
      2400], [1500, 300], [2200, 0, 2400], [0, 200]]), none, some ([["白骨"], ["数字机灵", "白骨"], [], [], ["三角力量",
      "三角力量"], [], [], []], [[8000, 8000], [4300], [1500, 300], [4200], [0, 200]]), some ([["数字机灵"], ["数字机灵",
      "白骨"], [], [], ["千之能量"], [], ["恶魔之斧"], []], [[8000, 8000], [3500], [1500, 300], [1000], [0, 200]]),
      some ([["伟大魔兽 加泽特"], ["数字机灵", "白骨"], [], [], ["千之能量", "数字机灵"], [], [], []], [[8000, 8000], [3000], [1500,
      300], [0], [0, 200]]), some ([["数字机灵"], ["数字机灵", "白骨"], [], [], ["千之能量", "月之书"], [], [], []], [[8000,
      8000], [1500], [1500, 300], [0], [0, 200]])] := by decide +kernel

/-! ## 残局 954：幻影之骑士、飞碟机人战士

自己手卡有融合和飞碟机人（攻 1200），场上有黑炎之骑士（攻 2200，战士族；战斗发生的对自己的战斗伤害变成 0，被战斗破坏送去墓地时，从手卡或者卡组把 1 只「幻影之骑士」特殊召唤）和巨斧袭击者（攻 1700，战士族），
卡组有幻影之骑士（攻 2800；和对方怪兽战斗的伤害计算时，攻击力上升那只怪兽的原本攻击力），额外卡组有飞碟机人战士（素材是「飞碟机人」和战士族怪兽，原本的攻击力·守备力是融合素材的 2 只怪兽原本攻击力的合计）。
对方场上有古代的机械巨人（攻 3000）。

融合用巨斧袭击者当素材，飞碟机人战士是 2900。黑炎之骑士向古代的机械巨人攻击，被破坏，换来幻影之骑士，它再打倒古代的机械巨人：2800 + 2900。用黑炎之骑士当融合素材的话，只有 400 + 1700。 -/

def puzzle954 (lp : Nat) : State :=
  State.setup
    { hand := [polymerization, uFOroid], monsters := [special darkFlareKnight.toMonster .extra, axeRaider.toMonster],
      deck := [mirageKnight], extra := [uFOroidFighter] }
    { lp, monsters := [ancientGearGolem.toMonster] }

theorem puzzle954_line :
    (puzzle954 5700).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0] [1] false .main)),
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle954_wins : (puzzle954 5700).Wins := by win_search

theorem puzzle954_lp5701 : ¬ (puzzle954 5701).Wins := by no_win_search

/-- 飞碟机人战士：用融合把「飞碟机人」和 1 只战士族怪兽融合召唤（魔法师族的双生精灵不行，2 只战士族不行），手卡、场上的都行；原本的攻击力·守备力是 2 只原本攻击力的合计，变成里侧守备表示的话是 0，
装备恶魔之斧再上升 1000 -/
theorem puzzle954_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let u := fun (a b : List Nat) => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 a b false .main))];
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := polymerization :: h, monsters := m, extra := [uFOroidFighter] }
        { monsters := [ancientGearGolem.toMonster] };
    let k := uFOroid; let y := axeRaider; let w := [Action.activate 0 (some (.monster .mine 0))] ++ p;
    [see (s [k, y] []) (u [0, 1] []), see (s [k] [y.toMonster]) (u [0] [0]), see (s [k, geminiElf] []) (u [0, 1] []),
      see (s [y] [hyo.toMonster]) (u [0] [0]), see (s [k, hyo, bookOfMoon] []) (u [0, 1] [] ++ w),
      see (s [k, hyo, axeOfDespair] []) (u [0, 1] [] ++ w)] =
    [some ([["飞碟机人战士"], ["古代的机械巨人"], [], [], ["飞碟机人", "巨斧袭击者", "融合"], [], [], []], [[8000, 8000], [2900],
      [3000], [2900], [3000]]), some ([["飞碟机人战士"], ["古代的机械巨人"], [], [], ["飞碟机人", "巨斧袭击者", "融合"], [], [], []],
      [[8000, 8000], [2900], [3000], [2900], [3000]]), none, none, some ([["飞碟机人战士"], ["古代的机械巨人"], [], [],
      ["飞碟机人", "冰", "融合", "月之书"], [], [], []], [[8000, 8000], [0], [3000], [0], [3000]]), some ([["飞碟机人战士"],
      ["古代的机械巨人"], [], [], ["飞碟机人", "冰", "融合"], [], ["恶魔之斧"], []], [[8000, 8000], [3000], [3000], [2000],
      [3000]])] := by decide +kernel

/-- 黑炎之骑士：战斗没有对自己的伤害，被战斗破坏送去墓地时，必定从手卡或者卡组把 1 只「幻影之骑士」特殊召唤（海不行）。幻影之骑士：不能通常召唤，不能用死者苏生特殊召唤；
攻击力只在和怪兽战斗的伤害计算时上升那只怪兽的原本攻击力（装备了恶魔之斧的双生精灵也只算 1900），伤害步骤之前还是 2800（对方的魔法筒给与 2800 伤害），直接攻击不上升 -/
theorem puzzle954_mirage_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h dk : List Card) (e : List Monster) => State.setup
      { hand := h, monsters := [special darkFlareKnight.toMonster .extra], deck := dk,
        grave := [mirageKnight] }
        { monsters := e, spellTraps := [{ axeOfDespair.toFaceUp with attached := some 5 }] };
    let k := mirageKnight; let g := ancientGearGolem.toMonster; let q := { geminiElf.toMonster with id := 5 };
    let a := [Action.attack 0 (some 0)] ++ p ++ p; let t := [Action.trigger 0 none] ++ p;
    let d := fun (m e : List Monster) => State.setup
      { monsters := m } { monsters := e, spellTraps := [magicCylinder.toSet] };
    [see (s [] [k, umi] [q]) (b ++ a ++ t ++ c 0 ++ a), see (s [] [k, umi] [q]) (b ++ a ++ t ++ c 1),
      see (s [k] [] [q]) [.summon 0 []], see (s [monsterReborn] [] [q]) [.activate 0 (some (.grave .mine 0))],
      see (d [special k.toMonster] [g]) (b ++ [.attack 0 (some 0)] ++ p), see (d [special k.toMonster] [g]) (b ++ a),
      see (d [special k.toMonster] []) (b ++ [.attack 0 none] ++ p ++ p),
      see (d [special k.toMonster] [g]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none] ++ p)] =
    [some ([["幻影之骑士"], [], [], [], ["幻影之骑士", "黑炎之骑士"], ["双生精灵", "恶魔之斧"], [], []], [[8000, 6200], [2800], [],
      [2000], []]), none, none, none, some ([["幻影之骑士"], ["古代的机械巨人"], [], [], [], [], [], ["魔法筒"]], [[8000,
      8000], [5800], [3000], [2000], [3000]]), some ([["幻影之骑士"], [], [], [], [], ["古代的机械巨人"], [], ["魔法筒"]],
      [[8000, 5200], [2800], [], [2000], []]), some ([["幻影之骑士"], [], [], [], [], [], [], ["魔法筒"]], [[8000,
      5200], [2800], [], [2000], []]), some ([["幻影之骑士"], ["古代的机械巨人"], [], [], [], ["魔法筒"], [], []], [[5200,
      8000], [2800], [3000], [2000], [3000]])] := by decide +kernel

/-! ## 残局 955：朱罗纪伶盗龙

自己手卡有友伴恐龙（攻 500，2 星），场上有炎龙（攻 1400，2 星，调整）、朱罗纪恐兽（攻 1700，3 星，调整）和猛犸的墓场（攻 1200，3 星；友伴恐龙、朱罗纪恐兽、猛犸的墓场都是恐龙族），额外卡组有朱罗纪伶盗龙
（5 星，素材是调整和调整以外的恐龙族怪兽 1 只以上；攻击力·守备力是同调素材原本攻击力的合计）。对方场上有恶魔召唤（攻 2500）。

炎龙和猛犸的墓场同调召唤，朱罗纪伶盗龙是 2600：100 + 1700 + 500。用朱罗纪恐兽和友伴恐龙的话只有 2200，打不过恶魔召唤。 -/

def puzzle955 (lp : Nat) : State :=
  State.setup
    { hand := [tomozaurus], monsters := [magnaDrago.toMonster, jurracDino.toMonster, mammothGraveyard.toMonster],
      extra := [jurracVelphito] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle955_line :
    (puzzle955 2300).isLethal [.summon 0 [], .pass, .pass, .extraSummon 0 [0, 2] false, .pass, .pass, .toBattle,
      .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle955_wins : (puzzle955 2300).Wins := by win_search

theorem puzzle955_lp2301 : ¬ (puzzle955 2301).Wins := by no_win_search

/-- 朱罗纪伶盗龙：调整和调整以外的恐龙族怪兽 1 只以上（冰不行），攻击力·守备力变成同调素材原本攻击力的合计（装备了恶魔之斧的也看原本的数值）；向里侧守备表示的怪兽攻击的伤害步骤开始时，可以把那只怪兽破坏，也可以不发动，
表侧守备表示的不行 -/
theorem puzzle955_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let s := fun (h : List Card) (m e : List Monster) => State.setup
      { hand := h, monsters := m, extra := [jurracVelphito] } { monsters := e };
    let k := special jurracVelphito.toMonster .extra; let d := tomozaurus.toMonster; let e := jurracDino.toMonster;
    let u := fun (l : List Nat) => [Action.extraSummon 0 l false .main] ++ p;
    let f := giantSoldierOfStone.toMonster .faceDown;
    [see (s [] [e, d] []) (u [0, 1]), see (s [] [jurracAeolo.toMonster, d, d] []) (u [0, 1, 2]),
      see (s [] [magnaDrago.toMonster, mammothGraveyard.toMonster] []) (u [0, 1]),
      see (s [] [magnaDrago.toMonster, hyo.toMonster] []) (u [0, 1]),
      see (s [axeOfDespair] [e, d] []) (o 0 ++ u [0, 1]),
      see (s [] [k] [f]) (b ++ [.attack 0 (some 0)] ++ p ++ [.trigger 0 none] ++ p),
      see (s [] [k] [f]) (b ++ [.attack 0 (some 0)] ++ p ++ [.pass] ++ p),
      see (s [] [k] [mysticalElf.toMonster .defense]) (b ++ [.attack 0 (some 0)] ++ p ++ [.trigger 0 none])] =
    [some ([["朱罗纪伶盗龙"], [], [], [], ["朱罗纪恐兽", "友伴恐龙"], [], [], []], [[8000, 8000], [2200], [], [2200], []]),
      some ([["朱罗纪伶盗龙"], [], [], [], ["朱罗纪异特龙", "友伴恐龙", "友伴恐龙"], [], [], []], [[8000, 8000], [1200], [],
      [1200], []]), some ([["朱罗纪伶盗龙"], [], [], [], ["炎龙", "猛犸的墓场"], [], [], []], [[8000, 8000], [2600], [],
      [2600], []]), none, some ([["朱罗纪伶盗龙"], [], [], [], ["朱罗纪恐兽", "友伴恐龙", "恶魔之斧"], [], [], []], [[8000, 8000],
      [2200], [], [2200], []]), some ([["朱罗纪伶盗龙"], [], [], [], [], ["岩石巨兵"], [], []], [[8000, 8000], [0], [],
      [0], []]), some ([["朱罗纪伶盗龙"], ["岩石巨兵"], [], [], [], [], [], []], [[8000, 8000], [0], [1300], [0],
      [2000]]), none] := by decide +kernel

/-- 龙骑兵团骑士-魔枪龙骑士：进行战斗的伤害步骤开始时到伤害计算前 1 次，把自己墓地 1 只鸟兽族怪兽除外（冰不行），攻击力上升它的原本攻击力，直接攻击也行；主要阶段、攻击宣言之前、别的怪兽战斗的时候不行，
同 1 次战斗只能用 1 次 -/
theorem puzzle955_bulg_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (g : List Card) (m e : List Monster) => State.setup { monsters := m, grave := g } { monsters := e };
    let k := special dragunityKnightGaeBulg.toMonster .extra; let f := summonedSkull.toMonster;
    let g := [phantomGryphon, hyo, skyScout]; let a := [Action.attack 0 (some 0)] ++ p;
    let u := fun (j : Nat) => [Action.quick 0 none [j]] ++ p;
    [see (s g [k] [f]) (b ++ a ++ u 0), see (s g [k] [f]) (b ++ a ++ u 2 ++ p), see (s g [k] [f]) (b ++ a ++ u 1),
      see (s g [k] [f]) (b ++ a ++ u 0 ++ u 1), see (s g [k] [f]) (u 0), see (s g [k] [f]) (b ++ u 0),
      see (s g [axeRaider.toMonster, k] [f]) (b ++ a ++ [.quick 1 none [0]]),
      see (s g [k] []) (b ++ [.attack 0 none] ++ p ++ u 0 ++ p)] =
    [some ([["龙骑兵团骑士-魔枪龙骑士"], ["恶魔召唤"], [], [], ["冰", "鸟人"], [], [], [], ["幻之狮鹫"], []], [[8000, 8000], [4000],
      [2500], [1100], [1200]]), some ([["龙骑兵团骑士-魔枪龙骑士"], [], [], [], ["幻之狮鹫", "冰"], ["恶魔召唤"], [], [], ["鸟人"],
      []], [[8000, 6700], [3800], [], [1100], []]), none, none, none, none, none, some ([["龙骑兵团骑士-魔枪龙骑士"], [],
      [], [], ["冰", "鸟人"], [], [], [], ["幻之狮鹫"], []], [[8000, 4000], [4000], [], [1100], []])] := by decide +kernel

/-! ## 残局 956：亚马逊诅咒师、极星宝 布里希嘉·曼

自己手卡有亚马逊诅咒师（自己场上 1 只「亚马逊」怪兽和对方场上 1 只怪兽的原本攻击力直到回合结束时交换），盖放着极星宝 布里希嘉·曼（自己场上 1 只怪兽的攻击力直到回合结束时变成对方场上 1 只怪兽的原本攻击力），
场上有亚马逊灵术师（攻 800）和亚马逊圣战士（攻 1700；攻击力上升自己场上的「亚马逊」怪兽的数量 × 100，现在是 1900）。对方场上有冰霜腕龙（攻 2600）。

先发动极星宝 布里希嘉·曼，亚马逊圣战士变成 2600，再让亚马逊灵术师和冰霜腕龙交换：2600 − 800 + 2600。先交换的话，冰霜腕龙的原本攻击力已经是 800，极星宝 布里希嘉·曼就没有用了：
2600 − 800 + 1900。 -/

def puzzle956 (lp : Nat) : State :=
  State.setup
    { hand := [amazonessSpellcaster],
      monsters := [amazonessSpiritualist.toMonster, amazonessPaladin.toMonster],
      spellTraps := [nordicRelicBrisingamen.toSet] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle956_line :
    (puzzle956 4400).isLethal [
      .activateSet 0 (some (.duo { on := [⟨.mine, true, 1⟩] } { on := [⟨.opp, true, 0⟩] })), .pass, .pass,
      .activate 0 (some (.duo { on := [⟨.mine, true, 0⟩] } { on := [⟨.opp, true, 0⟩] })), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle956_wins : (puzzle956 4400).Wins := by win_search

theorem puzzle956_lp4401 : ¬ (puzzle956 4401).Wins := by no_win_search

/-- 亚马逊诅咒师：自己场上 1 只「亚马逊」怪兽（巨斧袭击者不行）和对方场上 1 只表侧表示的怪兽交换原本的攻击力，装备的恶魔之斧照样算；再交换一次就换回来，对方的怪兽已经不在场上的话什么都没有。极星宝 布里希嘉·曼：
自己场上 1 只怪兽的攻击力变成对方场上 1 只怪兽的原本攻击力（装备的恶魔之斧不算），交换之后是换过的数值；里侧表示的都不行 -/
theorem puzzle956_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let d := fun (i j : Nat) => [Action.activate 0 (some (.duo { on := [⟨.mine, true, i⟩] }
      { on := [⟨.opp, true, j⟩] }))] ++ p; let v := compulsoryEvacuationDevice.toSet;
    let s := fun (h : List Card) (m e : List Monster) (l : List SetCard) => State.setup
      { hand := h, monsters := m, spellTraps := [nordicRelicBrisingamen.toSet] }
      { monsters := e, spellTraps := l };
    let k := amazonessSpellcaster; let a := amazonessSpiritualist.toMonster; let y := axeRaider.toMonster;
    let f := { frostosaurus.toMonster with id := 5 }; let q := { axeOfDespair.toFaceUp with attached := some 5 };
    let n := fun (i j : Nat) => [Action.activateSet 0 (some (.duo { on := [⟨.mine, true, i⟩] }
      { on := [⟨.opp, true, j⟩] }))] ++ p;
    [see (s [k] [a] [f] []) (d 0 0), see (s [k] [a] [f] [q]) (d 0 0), see (s [k] [y] [f] []) (d 0 0),
      see (s [k] [a] [frostosaurus.toMonster .faceDown] []) (d 0 0), see (s [k] [a, y] [f] []) (d 0 0 ++ n 1 0),
      see (s [k] [a, y] [f] []) (n 1 0 ++ d 0 0), see (s [k, k] [a] [f] []) (d 0 0 ++ d 0 0),
      see (s [k, axeOfDespair] [a] [f] []) ([.activate 1 (some (.monster .mine 0))] ++ p ++ d 0 0),
      see (s [k] [a] [f] [v])
        ([.activate 0 (some (.duo { on := [⟨.mine, true, 0⟩] }
          { on := [⟨.opp, true, 0⟩] })), .activateSet 0 (some (.monster .opp 0))] ++ p),
      see (s [] [y] [f] [q]) (n 0 0), see (s [] [y] [frostosaurus.toMonster .faceDown] []) (n 0 0),
      see (s [] [axeRaider.toMonster .faceDown] [f] []) (n 0 0)] =
    [some ([["亚马逊灵术师"], ["冰霜腕龙"], [], [], ["亚马逊诅咒师"], [], ["极星宝 布里希嘉·曼"], []], [[8000, 8000], [2600], [800],
      [1800], [1700]]), some ([["亚马逊灵术师"], ["冰霜腕龙"], [], [], ["亚马逊诅咒师"], [], ["极星宝 布里希嘉·曼"], ["恶魔之斧"]], [[8000,
      8000], [2600], [1800], [1800], [1700]]), none, none, some ([["亚马逊灵术师", "巨斧袭击者"], ["冰霜腕龙"], [], [],
      ["亚马逊诅咒师", "极星宝 布里希嘉·曼"], [], [], []], [[8000, 8000], [2600, 800], [800], [1800, 1150], [1700]]),
      some ([["亚马逊灵术师", "巨斧袭击者"], ["冰霜腕龙"], [], [], ["极星宝 布里希嘉·曼", "亚马逊诅咒师"], [], [], []], [[8000, 8000], [2600,
      2600], [800], [1800, 1150], [1700]]), some ([["亚马逊灵术师"], ["冰霜腕龙"], [], [], ["亚马逊诅咒师", "亚马逊诅咒师"], [],
      ["极星宝 布里希嘉·曼"], []], [[8000, 8000], [800], [2600], [1800], [1700]]), some ([["亚马逊灵术师"], ["冰霜腕龙"], [], [],
      ["亚马逊诅咒师"], [], ["极星宝 布里希嘉·曼", "恶魔之斧"], []], [[8000, 8000], [3600], [800], [1800], [1700]]),
      some ([["亚马逊灵术师"], [], [], ["冰霜腕龙"], ["亚马逊诅咒师"], ["强制脱出装置"], ["极星宝 布里希嘉·曼"], []], [[8000, 8000], [800],
      [], [1800], []]), some ([["巨斧袭击者"], ["冰霜腕龙"], [], [], ["极星宝 布里希嘉·曼"], [], [], ["恶魔之斧"]], [[8000, 8000],
      [2600], [3600], [1150], [1700]]), none, none] := by decide +kernel

/-- 淘气仙星的花束：自己场上 1 只「淘气仙星」怪兽回到手卡，另 1 只表侧表示的怪兽（自己的、对方的都行）攻击力上升它的原本攻击力，恶魔之斧上升的不算；不能选同 1 只，回不了手卡的连接怪兽淘气仙星·蒂瓦丽迪丝、
对方的「淘气仙星」怪兽都不行，1 回合只能发动 1 张 -/
theorem puzzle956_bouquet_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let d := fun (i j : Nat) => [Action.activate 0 (some (.duo { on := [⟨.mine, true, i⟩] }
      { on := [⟨.opp, true, j⟩] }))] ++ p;
    let s := fun (h : List Card) (m e : List Monster) => State.setup { hand := h, monsters := m } { monsters := e };
    let k := trickstarBouquet; let a := trickstarHoody.toMonster; let y := axeRaider.toMonster;
    let w := fun (i j : Nat) => [Action.activate 0 (some (.duo { on := [⟨.mine, true, i⟩] }
      { on := [⟨.mine, true, j⟩] }))] ++ p;
    [see (s [k] [a, y] []) (w 0 1), see (s [k] [a] [y]) (d 0 0), see (s [k] [a, y] []) (w 1 0),
      see (s [k] [a, y] []) (w 0 0), see (s [k] [special trickstarDivaridis.toMonster .extra, y] []) (w 0 1),
      see (s [k] [y] [a]) (d 0 0), see (s [k, k] [a, y, a] []) (w 0 1 ++ w 1 0),
      see (s [k] [a, axeRaider.toMonster .faceDown] []) (w 0 1),
      see (s [axeOfDespair, k] [a, y] []) ([.activate 0 (some (.monster .mine 0))] ++ p ++ w 0 1)] =
    [some ([["巨斧袭击者"], [], ["淘气仙星·胡蒂"], [], ["淘气仙星的花束"], [], [], []], [[8000, 8000], [2300], [], [1150], []]),
      some ([[], ["巨斧袭击者"], ["淘气仙星·胡蒂"], [], ["淘气仙星的花束"], [], [], []], [[8000, 8000], [], [2300], [], [1150]]),
      none, none, none, none, none, none, some ([["巨斧袭击者"], [], ["淘气仙星·胡蒂"], [], ["恶魔之斧", "淘气仙星的花束"], [], [],
      []], [[8000, 8000], [2300], [], [1150], []])] := by decide +kernel

/-! ## 残局 957：团结 UNITY、三角力量

自己手卡有三角力量（自己场上表侧表示的 1 星通常怪兽原本的攻击力·守备力上升 2000）和团结 UNITY（自己场上 1 只怪兽的守备力直到回合结束时变成自己场上的全部表侧表示怪兽原本守备力的合计），场上有娱乐伙伴 鞭子蛇
（攻 1700，守 900；自己·对方的主要阶段 1 次，场上 1 只怪兽的攻击力·守备力直到回合结束时交换）和受弹压的民众（攻 400，守 2000，1 星通常怪兽）。对方场上没有怪兽。

先发动三角力量，受弹压的民众变成攻 2400、守 4000；娱乐伙伴 鞭子蛇的守备力变成 900 + 4000，再让它自己的攻击力·守备力交换：4900 + 2400。
让受弹压的民众守备力变成 4900 再交换的话是 4900 + 1700。 -/

def puzzle957 (lp : Nat) : State :=
  State.setup
    { hand := [trianglePower, unity], monsters := [performapalWhipSnake.toMonster, oppressedPeople.toMonster] }
    { lp }

theorem puzzle957_line :
    (puzzle957 7300).isLethal [.activate 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass,
      .pass, .quick 0 (some (.monster .mine 0)) [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle957_wins : (puzzle957 7300).Wins := by win_search

theorem puzzle957_lp7301 : ¬ (puzzle957 7301).Wins := by no_win_search

/-- 团结 UNITY：自己场上 1 只表侧表示的怪兽，守备力变成自己场上的全部表侧表示怪兽原本守备力的合计（里侧表示的、对方的不算，连接怪兽没有守备力）；数值不变的话不能发动，对方的怪兽、连接怪兽不能选。阿努比斯的诅咒：
双方攻击表示的效果怪兽全部变成守备表示，原本守备力变成 0，这个回合不能改变表示形式；通常怪兽、本来就是守备表示的不受影响，没有攻击表示的效果怪兽不能发动 -/
theorem puzzle957_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.defsOf .mine, t.defsOf .opp, t.me.monsters.map fun m => if m.pos == .attack then 1 else 0,
          t.opp.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let s := fun (h : List Card) (m e : List Monster) => State.setup
      { hand := h, monsters := m, spellTraps := [curseOfAnubis.toSet] } { monsters := e };
    let k := unity; let y := axeRaider.toMonster; let g := giantSoldierOfStone.toMonster .defense;
    let c := cannonSoldier.toMonster; let u := [Action.activateSet 0 none] ++ p;
    let z := special trafficGhost.toMonster .extra;
    [see (s [k] [y, g] [inpachi.toMonster]) (o 0), see (s [k] [y] []) (o 0),
      see (s [k] [y] [g]) [.activate 0 (some (.monster .opp 0))], see (s [k] [y, z] []) (o 0),
      see (s [k] [z, y] []) (o 0), see (s [k] [y, giantSoldierOfStone.toMonster .faceDown] []) (o 0),
      see (s [k] [y, giantSoldierOfStone.toMonster .faceDown, hyo.toMonster] []) (o 0),
      see (s [] [c, y] [gradius.toMonster, cannonSoldier.toMonster]) u, see (s [] [c] []) (u ++ [.changePosition 0]),
      see (s [] [c, y] []) (u ++ [.changePosition 1]), see (s [] [y] [g]) u,
      see (s [] [y, cannonSoldier.toMonster .defense] []) u,
      see (s [] [c, cannonSoldier.toMonster .defense] []) (u ++ [.changePosition 1])] =
    [some ([["巨斧袭击者", "岩石巨兵"], ["大木人18"], [], [], ["团结 UNITY"], [], ["阿努比斯的诅咒"], []], [[8000, 8000], [1700,
      1300], [1600], [3150, 2000], [1900], [1, 0], [1]]), none, none, none, none, none, some ([["巨斧袭击者", "岩石巨兵",
      "冰"], [], [], [], ["团结 UNITY"], [], ["阿努比斯的诅咒"], []], [[8000, 8000], [1700, 1300, 800], [], [2350, 2000,
      1200], [], [1, 0, 1], []]), some ([["加农炮兵", "巨斧袭击者"], ["超时空战斗机 V形蛇", "加农炮兵"], [], [], ["阿努比斯的诅咒"], [], [],
      []], [[8000, 8000], [1400, 1700], [1200, 1400], [0, 1150], [800, 0], [0, 1], [1, 0]]), none,
      some ([["加农炮兵", "巨斧袭击者"], [], [], [], ["阿努比斯的诅咒"], [], [], []], [[8000, 8000], [1400, 1700], [], [0,
      1150], [], [0, 0], []]), none, none, some ([["加农炮兵", "加农炮兵"], [], [], [], ["阿努比斯的诅咒"], [], [], []],
      [[8000, 8000], [1400, 1400], [], [0, 1300], [], [0, 1], []])] := by decide +kernel

/-- 哥布林王：攻击力·守备力是场上（双方）这张卡以外的表侧表示的恶魔族怪兽的数量 × 1000，没有的话是 0，里侧表示的不算，数量变了马上跟着变；自己场上有别的恶魔族怪兽的话不能被攻击 -/
theorem puzzle957_goblin_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (h : List Card) (m e : List Monster) => State.setup { hand := h, monsters := m } { monsters := e };
    let k := goblinKing.toMonster; let f := opticlops.toMonster; let y := axeRaider.toMonster;
    let a := fun (j : Nat) => [Action.attack 0 (some j)] ++ p ++ p;
    [see (s [] [k, f] [f, y]) [], see (s [] [k] [y]) [], see (s [] [k, opticlops.toMonster .faceDown, k] []) [],
      see (s [hinotama] [y] [k, f]) (b ++ a 0), see (s [] [y] [k, f]) (b ++ a 1), see (s [] [f] [k, y]) (b ++ a 0),
      see (s [offeringsToTheDoomed] [k, f] [f]) ([.activate 0 (some (.monster .opp 0))] ++ p)] =
    [some ([["哥布林王", "红色独眼巨人"], ["红色独眼巨人", "巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [2000, 1800],
      [1800, 1700], [2000, 1700], [1700, 1150]]), some ([["哥布林王"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000,
      8000], [0], [1700], [0], [1150]]), some ([["哥布林王", "红色独眼巨人", "哥布林王"], [], [], [], [], [], [], []],
      [[8000, 8000], [1000, 1800, 1000], [], [1000, 1700, 1000], []]), none, some ([[], ["哥布林王", "红色独眼巨人"], [],
      [], ["巨斧袭击者"], [], [], []], [[7900, 8000], [], [1000, 1800], [], [1000, 1700]]), some ([["红色独眼巨人"],
      ["巨斧袭击者"], [], [], [], ["哥布林王"], [], []], [[8000, 7200], [1800], [1700], [1700], [1150]]),
      some ([["哥布林王", "红色独眼巨人"], [], [], [], ["给死者的供物"], ["红色独眼巨人"], [], []], [[8000, 8000], [1000, 1800], [],
      [1000, 1700], []])] := by decide +kernel

/-! ## 残局 958：No.33 先史遗产-超兵器 气能、No.103 神葬零娘 暮零

自己手卡有恶魔之斧（攻击力上升 1000），场上有 No.33 先史遗产-超兵器 气能（攻 2400；取除 1 个超量素材，对方场上 1 只攻击力和原本攻击力不同的怪兽，给与对方那个差的伤害，
这张卡的攻击力上升那个数值）和 No.103 神葬零娘 暮零（攻 2400；取除 1 个超量素材，对方场上 1 只攻击力和原本攻击力不同的攻击表示怪兽破坏，自己抽 1 张），各有 1 个超量素材。对方场上有恶魔召唤（攻 2500）。

恶魔之斧装备给对方的恶魔召唤，先用气能给与 1000 伤害、攻击力变成 3400，再用暮零把恶魔召唤破坏：1000 + 3400 + 2400。先破坏的话，气能就没有对象了；装备给自己的怪兽的话，2 只的效果都不能发动。 -/

def puzzle958 (lp : Nat) : State :=
  State.setup
    { hand := [axeOfDespair],
      monsters := [{ special number33ChronomalyMachuMech.toMonster .extra with xyzMats := [(cyberDragon, false)] },
        { special number103Ragnazero.toMonster .extra with xyzMats := [(hyo, false)] }], deck := [umi] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle958_line :
    (puzzle958 6800).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .quick 1 (some (.monster .opp 0)) [0], .pass, .pass,
      .pass, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle958_wins : (puzzle958 6800).Wins := by win_search

theorem puzzle958_lp6801 : ¬ (puzzle958 6801).Wins := by no_win_search

/-- No.33 先史遗产-超兵器 气能：1 回合 1 次，取除 1 个超量素材，对方场上 1 只攻击力和原本攻击力不同的怪兽（守备表示的也行，自己的不行），给与对方那个差的伤害，攻击力上升同样的数值，
对方剩下的基本分比较少也上升那么多。No.103 神葬零娘 暮零：双方的回合都能用，要攻击表示的，破坏以后抽 1 张 -/
theorem puzzle958_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let x := fun (j : Nat) => [Action.activate 0 (some (.monster .opp j))] ++ p;
    let q :=
      { special number33ChronomalyMachuMech.toMonster .extra with xyzMats := [(cyberDragon, false), (hyo, false)] };
    let w := { special number103Ragnazero.toMonster .extra with xyzMats := [(hyo, false), (hyo, false)] };
    let s := fun (h : List Card) (n : Nat) (e : List Monster) => State.setup
      { hand := h, monsters := [q, w], deck := [umi, umi] } { lp := n, monsters := e };
    let k := axeOfDespair; let g := geminiElf.toMonster; let i := axeRaider.toMonster .defense;
    let u := fun (j : Nat) => [Action.ignite 0 [0] (some (.monster .opp j))] ++ p;
    let r := fun (j : Nat) => [Action.quick 1 (some (.monster .opp j)) [0]] ++ p;
    [see (s [k] 8000 [g]) (x 0 ++ u 0), see (s [k] 8000 [g]) (x 0 ++ r 0), see (s [k] 8000 [g]) (x 0 ++ u 0 ++ r 0),
      see (s [k] 8000 [g]) (u 0), see (s [k] 8000 [g]) (r 0), see (s [k] 8000 [i]) (x 0 ++ u 0),
      see (s [k] 8000 [i]) (x 0 ++ r 0), see (s [k, k] 8000 [g, g]) (x 0 ++ x 1 ++ r 0 ++ r 0),
      see (s [k, k] 8000 [g, g]) (x 0 ++ x 1 ++ u 0 ++ u 1),
      see (s [k] 8000 []) ([.activate 0 (some (.monster .mine 1))] ++ p ++ [.ignite 0 [0] (some (.monster .mine 1))]),
      see (s [k] 8000 [g]) (x 0 ++ [.toBattle] ++ p ++ r 0), see (s [k] 900 [g]) (x 0 ++ u 0)] =
    [some ([["No.33 先史遗产-超兵器 气能", "No.103 神葬零娘 暮零"], ["双生精灵"], [], [], ["电子龙"], [], ["恶魔之斧"], []], [[8000,
      7000], [3400, 2400], [2900], [1500, 1200], [900]]), some ([["No.33 先史遗产-超兵器 气能", "No.103 神葬零娘 暮零"], [],
      ["海"], [], ["冰", "恶魔之斧"], ["双生精灵"], [], []], [[8000, 8000], [2400, 2400], [], [1500, 1200], []]),
      some ([["No.33 先史遗产-超兵器 气能", "No.103 神葬零娘 暮零"], [], ["海"], [], ["电子龙", "冰", "恶魔之斧"], ["双生精灵"], [], []],
      [[8000, 7000], [3400, 2400], [], [1500, 1200], []]), none, none, some ([["No.33 先史遗产-超兵器 气能",
      "No.103 神葬零娘 暮零"], ["巨斧袭击者"], [], [], ["电子龙"], [], ["恶魔之斧"], []], [[8000, 7000], [3400, 2400], [2700],
      [1500, 1200], [1150]]), none, none, none, none, some ([["No.33 先史遗产-超兵器 气能", "No.103 神葬零娘 暮零"], [], ["海"],
      [], ["冰", "恶魔之斧"], ["双生精灵"], [], []], [[8000, 8000], [2400, 2400], [], [1500, 1200], []]),
      some ([["No.33 先史遗产-超兵器 气能", "No.103 神葬零娘 暮零"], ["双生精灵"], [], [], ["电子龙"], [], ["恶魔之斧"], []], [[8000, 0],
      [3400, 2400], [2900], [1500, 1200], [900]])] := by decide +kernel

/-- 性能过剩：攻击力比原本攻击力高的怪兽全部破坏，双方的都算，没有的话不能发动。笑容药水：自己场上没有怪兽（里侧表示的也算有）、对方场上有攻击力比原本高的怪兽才能发动，抽 2 张 -/
theorem puzzle958_gap_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let x := fun (j : Nat) => [Action.activate 0 (some (.monster .opp j))] ++ p;
    let s := fun (h : List Card) (z : Card) (m e : List Monster) (l : List SetCard) => State.setup
      { hand := h, monsters := m, spellTraps := z.toSet :: l, deck := [umi, umi, umi] } { monsters := e };
    let k := overworked; let q := smilePotion; let y := axeRaider.toMonster; let g := geminiElf.toMonster;
    let a := axeOfDespair; let c := { a.toFaceUp with attached := some 0 }; let u := [Action.activateSet 0 none] ++ p;
    [see (s [] k [y, g] [g] [c]) u, see (s [] k [y, g] [g] []) u, see (s [a] k [y, y] [g] [c]) (x 0 ++ u),
      see (s [a] q [] [g]  []) (x 0 ++ u), see (s [] q [] [g] []) u,
      see (s [a] q [hyo.toMonster .faceDown] [g] []) (x 0 ++ u), see (s [] q [] [g, y] [c]) u] =
    [some ([["双生精灵"], ["双生精灵"], [], [], ["巨斧袭击者", "恶魔之斧", "性能过剩"], [], [], []], [[8000, 8000], [1900], [1900],
      [900], [900]]), none, some ([["巨斧袭击者"], [], [], [], ["巨斧袭击者", "恶魔之斧", "恶魔之斧", "性能过剩"], ["双生精灵"], [], []],
      [[8000, 8000], [1700], [], [1150], []]), some ([[], ["双生精灵"], ["海", "海"], [], ["笑容药水"], [], ["恶魔之斧"], []],
      [[8000, 8000], [], [2900], [], [900]]), none, none, some ([[], ["双生精灵", "巨斧袭击者"], ["海", "海"], [],
      ["笑容药水"], [], ["恶魔之斧"], []], [[8000, 8000], [], [2900, 1700], [], [900, 1150]])] := by decide +kernel

/-- 死亡甜甜圈：反转，原本攻击力或者原本守备力是 0 的表侧表示怪兽全部破坏，它自己也算，装备了恶魔之斧的也看原本的数值，里侧表示的、连接怪兽流量幽灵（攻击力 1800，没有守备力）不算。念力抹除光：
选对方场上 1 只从额外卡组特殊召唤的怪兽送去墓地（不取对象，不是从额外卡组来的不行），对方回复它原本攻击力和守备力里较高的数值，1 回合只能发动 1 张 -/
theorem puzzle958_donuts_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h : List Card) (m e : List Monster) => State.setup
      { lp := 4000, hand := h, monsters := m } { lp := 4000, monsters := e };
    let k := doomDonuts; let q := psychicEraserLaser; let y := axeRaider.toMonster; let d := digitron.toMonster;
    let w := crownedByTheWorldChalice; let u := [Action.changePosition 0, .trigger 0 none] ++ p;
    let z := special trafficGhost.toMonster .extra;
    let c := fun (i : Nat) => [Action.activate 0 none, .pass, .pass, .choose (some (.monster .opp i))];
    let f := special frostosaurus.toMonster;
    [see (s [] [k.toMonster .faceDown, y] [d, y]) u, see (s [] [k.toMonster .faceDown] [z, y]) u,
      see (s [] [k.toMonster .faceDown] [digitron.toMonster .faceDown, w.toMonster .defense]) u,
      see (s [axeOfDespair] [k.toMonster .faceDown] [w.toMonster]) ([.activate 0 (some (.monster .opp 0))] ++ p ++ u),
      see (s [q] [] [z]) (c 0), see (s [q] [] [special gemKnightSapphire.toMonster .extra, f]) (c 0),
      see (s [q] [] [special aquaDragon.toMonster .extra, y]) (c 1), see (s [q] [] [f]) [.activate 0 none],
      see (s [q, q] [] [z, z]) (c 0 ++ [.activate 0 none])] =
    [some ([["巨斧袭击者"], ["巨斧袭击者"], [], [], ["死亡甜甜圈"], ["数字机灵"], [], []], [[4000, 4000], [1700], [1700], [1150],
      [1150]]), some ([[], ["流量幽灵", "巨斧袭击者"], [], [], ["死亡甜甜圈"], [], [], []], [[4000, 4000], [], [1800, 1700],
      [], [0, 1150]]), some ([[], ["数字机灵"], [], [], ["死亡甜甜圈"], ["领取星杯的巫女"], [], []], [[4000, 4000], [], [1500],
      [], [0]]), some ([[], [], [], [], ["死亡甜甜圈", "恶魔之斧"], ["领取星杯的巫女"], [], []], [[4000, 4000], [], [], [],
      []]), some ([[], [], [], [], ["念力抹除光"], ["流量幽灵"], [], []], [[4000, 5800], [], [], [], []]), some ([[],
      ["冰霜腕龙"], [], [], ["念力抹除光"], ["宝石骑士·青玉"], [], []], [[4000, 6100], [], [2600], [], [1700]]), none, none,
      none] := by decide +kernel

/-! ## 残局 959：电子天龙头

自己手卡有电子天龙头（把自己墓地和自己场上表侧表示的机械族·光属性怪兽全部除外才能特殊召唤，攻击力·守备力是除外的数量 × 500；特殊召唤成功的场合，这张卡以外的场上的表侧表示怪兽全部送去墓地）和超时空战斗机 V形蛇（攻 1200），
场上有电子龙（攻 2100），墓地有X-首领加农、V-喷气虎，这 4 只都是机械族·光属性。对方场上有古代的机械巨人（攻 3000）和冰霜腕龙（攻 2600）。

先特殊召唤电子天龙头，除外 3 只，对方的怪兽全部送去墓地，再通常召唤超时空战斗机 V形蛇：1500 + 1200。先召唤它、一起除外的话只有 2000。 -/

def puzzle959 (lp : Nat) : State :=
  State.setup
    { hand := [cyberEltanin, gradius], monsters := [cyberDragon.toMonster],
      grave := [xHeadCannon, vTigerJet, axeRaider] }
    { lp, monsters := [ancientGearGolem.toMonster, frostosaurus.toMonster] }

theorem puzzle959_line :
    (puzzle959 2700).isLethal [.proc 0 false [0, 3, 7], .trigger 0 none, .pass, .pass, .summon 0 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle959_wins : (puzzle959 2700).Wins := by win_search

theorem puzzle959_lp2701 : ¬ (puzzle959 2701).Wins := by no_win_search

/-- 电子天龙头：不能通常召唤，把自己墓地和自己场上表侧表示的机械族·光属性怪兽全部除外（少一只不行，别的怪兽不行，里侧表示的电子龙、对方墓地的不算，一只都没有不行），每只 500；特殊召唤成功的场合，
别的表侧表示怪兽必定全部送去墓地，自己的也一样，里侧表示的留下。邪龙 阿难陀：爬虫类族，每只 600 -/
theorem puzzle959_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let s := fun (h g : List Card) (m e : List Monster) => State.setup
      { hand := h, grave := g, monsters := m } { monsters := e, grave := [gradius] };
    let k := cyberEltanin; let q := evilDragonAnanta; let y := axeRaider.toMonster; let c := cyberDragon.toMonster;
    let g := gradius; let a := alienShocktrooper; let r := fun (l : List Nat) => [Action.proc 0 false l] ++ p;
    let i := hyo.toMonster .faceDown;
    [see (s [k] [g, hyo, g] [c, y] [y, i]) ([.proc 0 false [0, 3, 11]] ++ t 0),
      see (s [k] [g, hyo, g] [c, y] [y, i]) (r [0, 3]), see (s [k] [g, hyo, g] [c, y] [y, i]) (r [0, 3, 7, 11]),
      see (s [k] [] [y] [c]) (r []), see (s [k] [g] [cyberDragon.toMonster .faceDown] []) ([.proc 0 true [3]] ++ t 0),
      see (s [k] [g] [c, y, y] []) ([.proc 0 false [0, 3]] ++ t 0),
      see (s [q] [a, a, hyo] [alienShocktrooper.toMonster, y] [y]) (r [0, 3, 7]),
      see (s [q] [a, a, hyo] [alienShocktrooper.toMonster, y] [y]) (r [3, 7]),
      see (s [q] [a, a, hyo] [alienShocktrooper.toMonster .faceDown, y] [y]) (r [3, 7]),
      see (s [q] [] [y, y] []) [.summon 0 [0, 1]]] =
    [some ([["电子天龙头"], ["冰"], [], [], ["冰", "巨斧袭击者"], ["超时空战斗机 V形蛇", "巨斧袭击者"], [], [], ["超时空战斗机 V形蛇",
      "超时空战斗机 V形蛇", "电子龙"], []], [[8000, 8000], [1500], [800], [1500], [1200]]), none, none, none,
      some ([["电子龙", "电子天龙头"], [], [], [], [], ["超时空战斗机 V形蛇"], [], [], ["超时空战斗机 V形蛇"], []], [[8000, 8000],
      [2100, 500], [], [1600, 500], []]), some ([["电子天龙头"], [], [], [], ["巨斧袭击者", "巨斧袭击者"], ["超时空战斗机 V形蛇"], [],
      [], ["超时空战斗机 V形蛇", "电子龙"], []], [[8000, 8000], [1000], [], [1000], []]), some ([["巨斧袭击者", "邪龙 阿难陀"],
      ["巨斧袭击者"], [], [], ["冰"], ["超时空战斗机 V形蛇"], [], [], ["外星人士兵", "外星人士兵", "外星人士兵"], []], [[8000, 8000], [1700,
      1800], [1700], [1150, 1800], [1150]]), none, some ([["外星人士兵", "巨斧袭击者", "邪龙 阿难陀"], ["巨斧袭击者"], [], [],
      ["冰"], ["超时空战斗机 V形蛇"], [], [], ["外星人士兵", "外星人士兵"], []], [[8000, 8000], [1900, 1700, 1200], [1700], [800,
      1150, 1200], [1150]]), none] := by decide +kernel

/-! ## 残局 960：白骨王

自己手卡有愚蠢的埋葬（从卡组把 1 只怪兽送去墓地），场上有白骨王（原本攻击力是自己墓地的「白骨王」「白骨」的数量 × 1000；被战斗破坏送去墓地时，把墓地 1 只别的「白骨王」或者「白骨」除外，这张卡特殊召唤）和巨斧袭击者
（攻 1700），墓地有 2 只白骨，卡组有 1 只白骨。对方场上有古代的机械巨人（攻 3000）。

用愚蠢的埋葬把第 3 只白骨送去墓地，白骨王变成 3000，和古代的机械巨人同归于尽；把 1 只白骨除外，白骨王再特殊召唤，直接攻击：2000 + 1700。 -/

def puzzle960 (lp : Nat) : State :=
  State.setup
    { hand := [foolishBurial], monsters := [kingOfTheSkullServants.toMonster, axeRaider.toMonster],
      grave := [skullServant, skullServant], deck := [skullServant] }
    { lp, monsters := [ancientGearGolem.toMonster] }

theorem puzzle960_line :
    (puzzle960 3700).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)), .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none [0], .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle960_wins : (puzzle960 3700).Wins := by win_search

theorem puzzle960_lp3701 : ¬ (puzzle960 3701).Wins := by no_win_search

/-- 白骨王：原本攻击力是自己墓地的「白骨王」「白骨」的数量 × 1000（对方墓地的不算）；被战斗破坏送去墓地时，可以把墓地 1 只别的「白骨王」或者「白骨」除外（冰、它自己不行），特殊召唤，攻击力马上按剩下的数量算；
被给死者的供物破坏不行 -/
theorem puzzle960_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (h g : List Card) (m e : List Monster) => State.setup
      { hand := h, grave := g, monsters := m } { monsters := e, grave := [skullServant] };
    let k := kingOfTheSkullServants; let w := skullServant; let g := ancientGearGolem.toMonster;
    let a := [Action.attack 0 (some 0)] ++ p ++ p; let t := fun (l : List Nat) => [Action.trigger 0 none l] ++ p;
    [see (s [k] [w, k, hyo, w] [] []) ([.summon 0 []] ++ p), see (s [] [] [k.toMonster] []) [],
      see (s [] [w, hyo] [k.toMonster] [g]) (b ++ a ++ t [0]), see (s [] [k, w] [k.toMonster] [g]) (b ++ a ++ t [0]),
      see (s [] [w, hyo] [k.toMonster] [g]) (b ++ a ++ t [1]),
      see (s [] [w, hyo] [k.toMonster] [g]) (b ++ a ++ [.pass]), see (s [] [hyo] [k.toMonster] [g]) (b ++ a ++ t [0]),
      see (s [] [hyo] [k.toMonster] [g]) (b ++ a ++ t [1]),
      see (s [offeringsToTheDoomed] [w] [k.toMonster] [g]) ([.activate 0 (some (.monster .mine 0))] ++ p ++ t [0])] =
    [some ([["白骨王"], [], [], [], ["白骨", "白骨王", "冰", "白骨"], ["白骨"], [], [], [], []], [[8000, 8000], [3000], [],
      [0], []]), some ([["白骨王"], [], [], [], [], ["白骨"], [], [], [], []], [[8000, 8000], [0], [], [0], []]),
      some ([["白骨王"], ["古代的机械巨人"], [], [], ["冰"], ["白骨"], [], [], ["白骨"], []], [[6000, 8000], [0], [3000], [0],
      [3000]]), some ([["白骨王"], ["古代的机械巨人"], [], [], ["白骨"], ["白骨"], [], [], ["白骨王"], []], [[7000, 8000],
      [1000], [3000], [0], [3000]]), none, some ([[], ["古代的机械巨人"], [], [], ["白骨", "冰", "白骨王"], ["白骨"], [], [],
      [], []], [[6000, 8000], [], [3000], [], [3000]]), none, none, none] := by decide +kernel

/-- 黏着的落穴：对方（这里是回合玩家）的怪兽召唤·反转召唤·特殊召唤成功时，那只怪兽的原本攻击力变成一半，盖放的不行；不用解放召唤的疾走的暗黑骑士 盖亚是 1900 的一半，之后装备恶魔之斧照样上升 1000，
变成里侧守备表示的话回到原来的数值 -/
theorem puzzle960_trap_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, extra := [gaiaKnightTheForceOfEarth] }
        { monsters := [axeRaider.toMonster], spellTraps := [adhesionTrapHole.toSet] };
    let q := [Action.activateSet 0 none] ++ p; let u := [Action.summon 0 [], .pass];
    let w := [Action.activate 0 (some (.monster .mine 0))] ++ p;
    [see (s [axeRaider] [] []) (u ++ q), see (s [chargingGaiaTheFierceKnight] [] []) (u ++ q),
      see (s [axeRaider] [] []) ([.set 0 []] ++ q), see (s [cyberDragon] [] []) ([.proc 0 false [], .pass] ++ q),
      see (s [] [] [opticlops.toMonster .faceDown]) ([.changePosition 0, .pass] ++ q),
      see (s [axeRaider, axeOfDespair] [] []) (u ++ q ++ w),
      see (s [] [] [darkResonator.toMonster, hyo.toMonster]) ([.extraSummon 0 [0, 1] false .main, .pass] ++ q),
      see (s [takuhee] [] []) (u ++ q), see (s [axeRaider, bookOfMoon] [] []) (u ++ q ++ w)] =
    [some ([["巨斧袭击者"], ["巨斧袭击者"], [], [], [], ["黏着的落穴"], [], []], [[8000, 8000], [850], [1700], [1150],
      [1150]]), some ([["疾走的暗黑骑士 盖亚"], ["巨斧袭击者"], [], [], [], ["黏着的落穴"], [], []], [[8000, 8000], [950], [1700],
      [2100], [1150]]), none, some ([["电子龙"], ["巨斧袭击者"], [], [], [], ["黏着的落穴"], [], []], [[8000, 8000], [1050],
      [1700], [1600], [1150]]), some ([["红色独眼巨人"], ["巨斧袭击者"], [], [], [], ["黏着的落穴"], [], []], [[8000, 8000],
      [900], [1700], [1700], [1150]]), some ([["巨斧袭击者"], ["巨斧袭击者"], [], [], [], ["黏着的落穴"], ["恶魔之斧"], []],
      [[8000, 8000], [1850], [1700], [1150], [1150]]), some ([["大地之骑士 盖亚骑士"], ["巨斧袭击者"], [], [], ["暗黑共鸣者", "冰"],
      ["黏着的落穴"], [], []], [[8000, 8000], [1300], [1700], [800], [1150]]), some ([["橐蜚"], ["巨斧袭击者"], [], [], [],
      ["黏着的落穴"], [], []], [[8000, 8000], [725], [1700], [1000], [1150]]), some ([["巨斧袭击者"], ["巨斧袭击者"], [], [],
      ["月之书"], ["黏着的落穴"], [], []], [[8000, 8000], [1700], [1700], [1150], [1150]])] := by decide +kernel

/-- 寄生虫 帕拉赛德（密码 27911549）的替身：穿孔虫从卡组选的卡。

导入不了（反转时加入对方卡组，对方抽到时特殊召唤），这里只写卡名和数值。 -/
def parasiteParacide : Card :=
  { name := "寄生虫 帕拉赛德",
    kind := .monster { level := 2, atk := 500, dfn := 300, race := .insect, attr := .earth } }

/-- 秘旋谍-花公子（密码 41091257）的替身：秘旋谍装备-多用钩绳的发动条件。

导入不了（宣言卡的种类，看对方卡组最上面的卡），这里只写卡名和数值。 -/
def sPYRALSuperAgent : Card :=
  { name := "秘旋谍-花公子",
    kind := .monster { level := 4, atk := 1900, dfn := 1200, race := .warrior, attr := .earth },
    series := ["SPYRAL"] }

/-- 王家长眠之谷（密码 47355498）的替身：告知不幸的黑猫、告知幸运的白鸮的效果看它在不在场上。

导入不了（把移动墓地的卡的效果无效），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def necrovalley : Card :=
  { name := "王家长眠之谷", kind := .spell .field .nothing, series := ["Necrovalley"], ifControl := [{ count := 99 }] }

/-! ## 残局 961：凤凰神的羽毛

自己手卡有凤凰神的羽毛（丢弃 1 张手卡，选自己墓地 1 张卡回到卡组最上面）、强欲之壶（抽 2 张）和海，场上有巨斧袭击者（攻 1700），墓地有昼夜的大火灾（给与 800 伤害）、恶魔之斧（攻击力上升 1000）和地碎
（对方场上守备力最高的 1 只怪兽破坏），卡组最上面是火球（给与 500 伤害）。对方场上有大型肉畜（攻 1800）。

丢弃海，把地碎放在卡组最上面，用强欲之壶抽到地碎和火球：1700 + 500。选恶魔之斧的话是 2700 − 1800 + 500，选昼夜的大火灾的话是 800 + 500。 -/

def puzzle961 (lp : Nat) : State :=
  State.setup
    { hand := [aFeatherOfThePhoenix, potOfGreed, umi], monsters := [axeRaider.toMonster],
      grave := [ookazi, axeOfDespair, smashingGround], deck := [hinotama, recycle] }
    { lp, monsters := [greatAngus.toMonster] }

theorem puzzle961_line :
    (puzzle961 2200).isLethal [.activate 0 (some (.graves [2] [])) [1], .pass, .pass, .activate 0 none, .pass,
      .pass, .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle961_wins : (puzzle961 2200).Wins := by win_search

theorem puzzle961_lp2201 : ¬ (puzzle961 2201).Wins := by no_win_search

/-- 振出：丢弃 1 张手卡（没有手卡不能发动），场上 1 只怪兽回到持有者的卡组最上面，自己的、里侧表示的都行，同调怪兽回到额外卡组，魔法·陷阱卡不行；死者苏生从对方墓地特殊召唤的怪兽回到对方的卡组。凤翼的爆风：
对方场上 1 张卡，盖放的也行，自己的不行。秘旋谍装备-多用钩绳：自己场上要有秘旋谍-花公子，对方的表侧表示的卡才行，1 回合只能发动 1 张 -/
theorem puzzle961_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h : List Card) (m e : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi],
        spellTraps := [phoenixWingWindBlast.toSet, sPYRALGEARUtilityWire.toSet, sPYRALGEARUtilityWire.toSet],
        extra := [] }
      { monsters := e, spellTraps := [sakuretsuArmor.toSet, recycle.toFaceUp], deck := [hinotama],
        grave := [opticlops] };
    let k := backToSquareOne; let y := axeRaider.toMonster; let g := sPYRALSuperAgent.toMonster;
    let u := fun (t : Target) => [Action.activate 0 (some t) [0]] ++ p;
    let q := fun (t : Target) => [Action.activateSet 0 (some t) [0]] ++ p;
    let w := fun (t : Target) => [Action.activateSet 1 (some t)] ++ p;
    [see (s [k, hyo] [y] [y]) (u (.monster .opp 0)), see (s [k, hyo] [y] [y]) (u (.monster .mine 0)),
      see (s [k] [y] [y]) [.activate 0 (some (.monster .opp 0))],
      see (s [k, hyo] [] [axeRaider.toMonster .faceDown]) (u (.monster .opp 0)),
      see (s [k, hyo] [] [special gaiaKnightTheForceOfEarth.toMonster .extra]) (u (.monster .opp 0)),
      see (s [k, hyo] [] [y]) (u (.spellTrap .opp 0)),
      see (s [monsterReborn, k, hyo] [] []) ([.activate 0 (some (.grave .opp 0))] ++ p ++ u (.monster .mine 0)),
      see (s [hyo] [y] [y]) (q (.spellTrap .opp 0)), see (s [hyo] [y] [y]) (q (.monster .opp 0)),
      see (s [hyo] [y] [y]) (q (.monster .mine 0)), see (s [] [y] [y]) [.activateSet 0 (some (.monster .opp 0))],
      see (s [] [g] [y]) (w (.monster .opp 0)), see (s [] [g] [y]) (w (.spellTrap .opp 1)),
      see (s [] [g] [y]) (w (.spellTrap .opp 0)), see (s [] [y] [y]) (w (.monster .opp 0)),
      see (s [] [g] [y, y]) (w (.monster .opp 0) ++ w (.monster .opp 0))] =
    [some ([["巨斧袭击者"], [], [], [], ["冰", "振出"], ["红色独眼巨人"], ["凤翼的爆风", "秘旋谍装备-多用钩绳", "秘旋谍装备-多用钩绳"], ["炸裂装甲",
      "再生"], ["海"], ["巨斧袭击者", "火球"]], [[8000, 8000], [1700], [], [1150], []]), some ([[], ["巨斧袭击者"], [], [],
      ["冰", "振出"], ["红色独眼巨人"], ["凤翼的爆风", "秘旋谍装备-多用钩绳", "秘旋谍装备-多用钩绳"], ["炸裂装甲", "再生"], ["巨斧袭击者", "海"], ["火球"]],
      [[8000, 8000], [], [1700], [], [1150]]), none, some ([[], [], [], [], ["冰", "振出"], ["红色独眼巨人"], ["凤翼的爆风",
      "秘旋谍装备-多用钩绳", "秘旋谍装备-多用钩绳"], ["炸裂装甲", "再生"], ["海"], ["巨斧袭击者", "火球"]], [[8000, 8000], [], [], [], []]),
      some ([[], [], [], [], ["冰", "振出"], ["红色独眼巨人"], ["凤翼的爆风", "秘旋谍装备-多用钩绳", "秘旋谍装备-多用钩绳"], ["炸裂装甲", "再生"],
      ["海"], ["火球"]], [[8000, 8000], [], [], [], []]), none, some ([[], [], [], [], ["死者苏生", "冰", "振出"], [],
      ["凤翼的爆风", "秘旋谍装备-多用钩绳", "秘旋谍装备-多用钩绳"], ["炸裂装甲", "再生"], ["海"], ["红色独眼巨人", "火球"]], [[8000, 8000], [], [],
      [], []]), some ([["巨斧袭击者"], ["巨斧袭击者"], [], [], ["冰", "凤翼的爆风"], ["红色独眼巨人"], ["秘旋谍装备-多用钩绳", "秘旋谍装备-多用钩绳"],
      ["再生"], ["海"], ["炸裂装甲", "火球"]], [[8000, 8000], [1700], [1700], [1150], [1150]]), some ([["巨斧袭击者"], [],
      [], [], ["冰", "凤翼的爆风"], ["红色独眼巨人"], ["秘旋谍装备-多用钩绳", "秘旋谍装备-多用钩绳"], ["炸裂装甲", "再生"], ["海"], ["巨斧袭击者",
      "火球"]], [[8000, 8000], [1700], [], [1150], []]), none, none, some ([["秘旋谍-花公子"], [], [], [],
      ["秘旋谍装备-多用钩绳"], ["红色独眼巨人"], ["凤翼的爆风", "秘旋谍装备-多用钩绳"], ["炸裂装甲", "再生"], ["海"], ["巨斧袭击者", "火球"]], [[8000,
      8000], [1900], [], [1200], []]), some ([["秘旋谍-花公子"], ["巨斧袭击者"], [], [], ["秘旋谍装备-多用钩绳"], ["红色独眼巨人"],
      ["凤翼的爆风", "秘旋谍装备-多用钩绳"], ["炸裂装甲"], ["海"], ["再生", "火球"]], [[8000, 8000], [1900], [1700], [1200], [1150]]),
      none, none, none] := by decide +kernel

/-- 凤凰神的羽毛：丢弃 1 张手卡，选自己墓地 1 张卡回到卡组最上面，刚丢弃的那张也可以选，墓地只有刚丢弃的那张的时候不能发动；之后用强欲之壶马上能抽到。还魂：只能选有反转效果的怪兽。风帝 莱扎：上级召唤的场合必定发动，
场上 1 张卡（自己的、盖放的都行）回到卡组最上面，死者苏生特殊召唤的不行。幻影蟋蟀：反转的时候选场上 1 只里侧表示的怪兽，表侧表示的不行 -/
theorem puzzle961_top_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h g : List Card) (m e : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi] }
        { monsters := e, spellTraps := [sakuretsuArmor.toSet], deck := [hinotama] };
    let k := aFeatherOfThePhoenix; let q := soulReversal; let r := raizaTheStormMonarch;
    let c := phantomCricket.toMonster .faceDown; let y := axeRaider.toMonster;
    let u := fun (i : Nat) => [Action.activate 0 (some (.graves [i] [])) [0]] ++ p;
    let w := fun (i : Nat) => [Action.activate 0 (some (.graves [i] []))] ++ p;
    [see (s [k, hyo] [axeRaider, hinotama] [] []) (u 0), see (s [k, hyo] [axeRaider, hinotama] [] []) (u 1),
      see (s [k, hyo] [axeRaider, hinotama] [] []) (u 2), see (s [k] [axeRaider] [] []) (w 0),
      see (s [k, hyo] [] [] []) (u 0),
      see (s [k, hyo, potOfGreed] [axeRaider] [] []) (u 0 ++ [.activate 0 none] ++ p),
      see (s [q] [bigEye, axeRaider] [] []) (w 0), see (s [q] [bigEye, axeRaider] [] []) (w 1),
      see (s [r] [] [y] [y]) ([.summon 0 [0]] ++ [.trigger 0 (some (.monster .opp 0))] ++ p),
      see (s [r] [] [y] [y]) ([.summon 0 [0]] ++ [.trigger 0 (some (.spellTrap .opp 0))] ++ p),
      see (s [r] [] [y] [y]) ([.summon 0 [0]] ++ [.trigger 0 (some (.monster .mine 0))] ++ p),
      see (s [r] [] [y] [y]) ([.summon 0 [0]] ++ [.pass]),
      see (s [monsterReborn] [r] [] [y])
        ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 (some (.monster .opp 0))]),
      see (s [] [] [c] [axeRaider.toMonster .faceDown, y])
        ([.changePosition 0] ++ [.trigger 0 (some (.monster .opp 0))] ++ p),
      see (s [] [] [c] [axeRaider.toMonster .faceDown, y])
        ([.changePosition 0] ++ [.trigger 0 (some (.monster .opp 1))])] =
    [some ([[], [], [], [], ["火球", "冰", "凤凰神的羽毛"], [], [], ["炸裂装甲"], ["巨斧袭击者", "海"], ["火球"]], [[8000, 8000], [],
      [], [], []]), some ([[], [], [], [], ["巨斧袭击者", "冰", "凤凰神的羽毛"], [], [], ["炸裂装甲"], ["火球", "海"], ["火球"]],
      [[8000, 8000], [], [], [], []]), some ([[], [], [], [], ["巨斧袭击者", "火球", "凤凰神的羽毛"], [], [], ["炸裂装甲"], ["冰",
      "海"], ["火球"]], [[8000, 8000], [], [], [], []]), none, none, some ([[], [], ["巨斧袭击者", "海"], [], ["冰",
      "凤凰神的羽毛", "强欲之壶"], [], [], ["炸裂装甲"], [], ["火球"]], [[8000, 8000], [], [], [], []]), some ([[], [], [], [],
      ["巨斧袭击者", "还魂"], [], [], ["炸裂装甲"], ["眼球大王", "海"], ["火球"]], [[8000, 8000], [], [], [], []]), none,
      some ([["风帝 莱扎"], [], [], [], ["巨斧袭击者"], [], [], ["炸裂装甲"], ["海"], ["巨斧袭击者", "火球"]], [[8000, 8000], [2400],
      [], [1000], []]), some ([["风帝 莱扎"], ["巨斧袭击者"], [], [], ["巨斧袭击者"], [], [], [], ["海"], ["炸裂装甲", "火球"]],
      [[8000, 8000], [2400], [1700], [1000], [1150]]), some ([[], ["巨斧袭击者"], [], [], ["巨斧袭击者"], [], [],
      ["炸裂装甲"], ["风帝 莱扎", "海"], ["火球"]], [[8000, 8000], [], [1700], [], [1150]]), none, none, some ([["幻影蟋蟀"],
      ["巨斧袭击者"], [], [], [], [], [], ["炸裂装甲"], ["海"], ["巨斧袭击者", "火球"]], [[8000, 8000], [300], [1700], [1000],
      [1150]]), none] := by decide +kernel

/-! ## 残局 962：眼球大王

自己手卡有强欲之壶（抽 2 张），场上有巨斧袭击者（攻 1700）和里侧守备表示的眼球大王（攻 1200；反转：自己卡组最上面最多 5 张卡用喜欢的顺序放回），卡组有海、火球（给与 500 伤害）、恶魔之斧
（攻击力上升 1000）和地碎（对方场上守备力最高的 1 只怪兽破坏）。对方场上有红色独眼巨人（攻 1800）。

反转召唤眼球大王，把恶魔之斧和地碎排到最上面，用强欲之壶抽到这 2 张：1700 + 1000 + 1200。抽地碎和火球的话是 1700 + 1200 + 500，
抽恶魔之斧和火球的话是 2700 − 1800 + 1200 + 500。 -/

def puzzle962 (lp : Nat) : State :=
  State.setup
    { hand := [potOfGreed], monsters := [axeRaider.toMonster, bigEye.toMonster .faceDown],
      deck := [umi, hinotama, axeOfDespair, smashingGround] }
    { lp, monsters := [opticlops.toMonster] }

theorem puzzle962_line :
    (puzzle962 3900).isLethal [.changePosition 1, .trigger 0 none, .pass, .pass,
      .choose (some (.discard [2, 3, 0, 1])), .activate 0 none, .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle962_wins : (puzzle962 3900).Wins := by win_search

theorem puzzle962_lp3901 : ¬ (puzzle962 3901).Wins := by no_win_search

/-- 魔导书整理、平庸鬼的研究成果：自己卡组最上面 3 张卡用喜欢的顺序放回，下面的卡不动；要把 3 张的顺序都写出来，不能重复、不能不选，卡组不到 3 张不能发动。先排好顺序再用强欲之壶，抽到的就是排在上面的 2 张 -/
theorem puzzle962_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h d : List Card) => State.setup
      { hand := h, deck := d, spellTraps := [fruitsOfKozakysStudies.toSet] } { deck := [hinotama, umi] };
    let k := spellbookOrganization; let d := [umi, hyo, axeRaider, opticlops];
    let u := fun (l : List Nat) => [Action.activate 0 none, .pass, .pass, .choose (some (.discard l))];
    let q := fun (l : List Nat) => [Action.activateSet 0 none, .pass, .pass, .choose (some (.discard l))];
    let g := [Action.activate 0 none] ++ p;
    [see (s [k] d) (u [2, 0, 1]), see (s [k] d) (u [1, 2, 0]), see (s [k] d) (u [0, 1, 2]), see (s [k] d) (u [0, 1]),
      see (s [k] d) (u [0, 0, 1]), see (s [k] d) (u [1, 2, 3]),
      see (s [k] d) [.activate 0 none, .pass, .pass, .choose none], see (s [k] [umi, hyo]) [.activate 0 none],
      see (s [] d) (q [2, 1, 0]), see (s [] [umi, hyo]) [.activateSet 0 none],
      see (s [k, potOfGreed] d) (u [2, 1, 0] ++ g)] =
    [some ([[], [], [], [], ["魔导书整理"], [], ["平庸鬼的研究成果"], [], ["巨斧袭击者", "海", "冰", "红色独眼巨人"], ["火球", "海"]],
      [[8000, 8000], [], [], [], []]), some ([[], [], [], [], ["魔导书整理"], [], ["平庸鬼的研究成果"], [], ["冰", "巨斧袭击者",
      "海", "红色独眼巨人"], ["火球", "海"]], [[8000, 8000], [], [], [], []]), some ([[], [], [], [], ["魔导书整理"], [],
      ["平庸鬼的研究成果"], [], ["海", "冰", "巨斧袭击者", "红色独眼巨人"], ["火球", "海"]], [[8000, 8000], [], [], [], []]), none,
      none, none, none, none, some ([[], [], [], [], ["平庸鬼的研究成果"], [], [], [], ["巨斧袭击者", "冰", "海", "红色独眼巨人"],
      ["火球", "海"]], [[8000, 8000], [], [], [], []]), none, some ([[], [], ["巨斧袭击者", "冰"], [], ["魔导书整理", "强欲之壶"],
      [], ["平庸鬼的研究成果"], [], ["海", "红色独眼巨人"], ["火球", "海"]], [[8000, 8000], [], [], [], []])] := by decide +kernel

/-- 眼球大王：反转，自己卡组最上面最多 5 张卡用喜欢的顺序放回，卡组不到 5 张的话全部；反转效果必定发动 -/
theorem puzzle962_eye_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h d : List Card) => State.setup
      { hand := h, deck := d, monsters := [bigEye.toMonster .faceDown] } { deck := [hinotama, umi] };
    let d := [umi, hyo, axeRaider, opticlops, hinotama, recycle];
    let u := fun (l : List Nat) => [Action.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.discard l))]
    let g := [Action.activate 0 none] ++ p
    [see (s [] d) (u [4, 3, 2, 1, 0]), see (s [] d) (u [0, 2, 1, 3, 4]), see (s [] d) (u [2, 0, 1]),
      see (s [] [umi, hyo]) (u [1, 0]), see (s [potOfGreed] d) (u [4, 2, 0, 1, 3] ++ g),
      see (s [] d) [.changePosition 0, .pass]] =
    [some ([["眼球大王"], [], [], [], [], [], [], [], ["火球", "红色独眼巨人", "巨斧袭击者", "冰", "海", "再生"], ["火球", "海"]],
      [[8000, 8000], [1200], [], [1000], []]), some ([["眼球大王"], [], [], [], [], [], [], [], ["海", "巨斧袭击者", "冰",
      "红色独眼巨人", "火球", "再生"], ["火球", "海"]], [[8000, 8000], [1200], [], [1000], []]), none, some ([["眼球大王"], [],
      [], [], [], [], [], [], ["冰", "海"], ["火球", "海"]], [[8000, 8000], [1200], [], [1000], []]),
      some ([["眼球大王"], [], ["火球", "巨斧袭击者"], [], ["强欲之壶"], [], [], [], ["海", "冰", "红色独眼巨人", "再生"], ["火球", "海"]],
      [[8000, 8000], [1200], [], [1000], []]), none] := by decide +kernel

/-! ## 残局 963：战士 拉兹

自己手卡有战士 拉兹（攻 1600；召唤·特殊召唤成功时，从卡组选它以外的 1 只 4 星以下的战士族怪兽放在卡组最上面）和强欲之壶（抽 2 张），场上有废品前锋（攻 900），卡组有火球（给与 500 伤害）、巨斧袭击者
（攻 1700，战士族）和废品从者（攻 1500，战士族；自己场上有「废品」怪兽的场合可以从手卡特殊召唤）。对方场上有冰（攻 800）。

召唤战士 拉兹，把废品从者放在卡组最上面，用强欲之壶抽到废品从者和火球，废品从者特殊召唤：1600 − 800 + 900 + 1500 + 500。选巨斧袭击者的话，这个回合已经通常召唤过了，放不出来。 -/

def puzzle963 (lp : Nat) : State :=
  State.setup
    { hand := [fieldCommanderRahz, potOfGreed], monsters := [junkForward.toMonster],
      deck := [hinotama, axeRaider, junkServant] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle963_line :
    (puzzle963 3700).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 2 false)),
      .activate 0 none, .pass, .pass, .activate 1 none, .pass, .pass, .proc 0 false [], .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle963_wins : (puzzle963 3700).Wins := by win_search

theorem puzzle963_lp3701 : ¬ (puzzle963 3701).Wins := by no_win_search

/-- 穿孔虫：给与对方战斗伤害时，可以把卡组的 1 只「寄生虫 帕拉赛德」放在卡组最上面（别的卡不行，也可以不发动，卡组里没有的话不能发动）。火山转轮：被战斗破坏送去墓地时，可以选 1 只「火山」怪兽，也可以不发动。战士 拉兹：
召唤成功时必定选 1 只「战士 拉兹」以外的 4 星以下的战士族怪兽。遗式先锋 阿旺斯：1 回合 1 次，选 1 只「遗式」怪兽 -/
theorem puzzle963_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h d : List Card) (m e : List Monster) => State.setup
      { hand := h, deck := d, monsters := m } { monsters := e, deck := [hinotama] };
    let k := drillBug.toMonster; let v := volcanicBlaster.toMonster; let y := axeRaider.toMonster;
    let i := parasiteParacide; let d := [umi, hyo, parasiteParacide, volcanicRocket, gishkiBeast];
    let a := [Action.attack 0 none] ++ p ++ p; let t := [Action.trigger 0 none] ++ p;
    [see (s [] d [k] []) (b ++ a ++ t ++ c 2), see (s [] d [k] []) (b ++ a ++ t ++ c 1),
      see (s [] d [k] []) (b ++ a ++ [.pass]), see (s [] [i] [k] []) (b ++ a ++ [.trigger 0 none]),
      see (s [] d [y] [v]) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ [.pass]),
      see (s [] d [v] [y]) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ t ++ c 3),
      see (s [] d [v] [y]) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ t ++ c 0),
      see (s [fieldCommanderRahz] d [] []) ([.summon 0 []] ++ t ++ c 1),
      see (s [fieldCommanderRahz] d [] []) ([.summon 0 []] ++ t ++ c 2),
      see (s [fieldCommanderRahz] [fieldCommanderRahz, hyo] [] []) ([.summon 0 []] ++ t ++ c 0),
      see (s [fieldCommanderRahz] d [] []) ([.summon 0 [], .pass]),
      see (s [potOfGreed] d [gishkiAvance.toMonster] []) ([.ignite 0 [] none] ++ p ++ c 4 ++ [.activate 0 none] ++ p),
      see (s [] d [gishkiAvance.toMonster] []) ([.ignite 0 [] none] ++ p ++ c 0),
      see (s [] d [gishkiAvance.toMonster] []) ([.ignite 0 [] none] ++ p ++ c 4 ++ [.ignite 0 [] none])] =
    [some ([["穿孔虫"], [], [], [], [], [], [], [], ["寄生虫 帕拉赛德", "海", "冰", "火山火箭弹", "遗式兽"], ["火球"]], [[8000, 6900],
      [1100], [], [200], []]), none, some ([["穿孔虫"], [], [], [], [], [], [], [], ["海", "冰", "寄生虫 帕拉赛德", "火山火箭弹",
      "遗式兽"], ["火球"]], [[8000, 6900], [1100], [], [200], []]), none, some ([["巨斧袭击者"], [], [], [], [], ["火山转轮"],
      [], [], ["海", "冰", "寄生虫 帕拉赛德", "火山火箭弹", "遗式兽"], ["火球"]], [[8000, 7500], [1700], [], [1150], []]),
      some ([[], ["巨斧袭击者"], [], [], ["火山转轮"], [], [], [], ["火山火箭弹", "海", "冰", "寄生虫 帕拉赛德", "遗式兽"], ["火球"]],
      [[7500, 8000], [], [1700], [], [1150]]), none, some ([["战士 拉兹"], [], [], [], [], [], [], [], ["冰", "海",
      "寄生虫 帕拉赛德", "火山火箭弹", "遗式兽"], ["火球"]], [[8000, 8000], [1600], [], [1200], []]), none, none, none,
      some ([["遗式先锋 阿旺斯"], [], ["遗式兽", "海"], [], ["强欲之壶"], [], [], [], ["冰", "寄生虫 帕拉赛德", "火山火箭弹"], ["火球"]],
      [[8000, 8000], [1500], [], [800], []]), none, none] := by decide +kernel

/-- 告知不幸的黑猫：反转，从卡组选 1 张陷阱卡放在卡组最上面（魔法卡不行）；场上有王家长眠之谷的话，可以改成加入手卡，没有的话不能选加入手卡。告知幸运的白鸮：反转，选 1 张场地魔法卡，也一样 -/
theorem puzzle963_cat_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let s := fun (l : List SetCard) (m : Card) => State.setup
      { deck := [umi, sakuretsuArmor, hyo, recycle, dimensionalPrison], monsters := [m.toMonster .faceDown],
        spellTraps := l }
      { deck := [hinotama] };
    let k := aCatOfIllOmen; let q := anOwlOfLuck; let n := necrovalley.toFaceUp;
    let u := fun (i j : Nat) =>
      [Action.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.altAt j (.deck i false)))];
    [see (s [] k) (u 1 0), see (s [] k) (u 4 0), see (s [] k) (u 0 0), see (s [] k) (u 1 1), see (s [n] k) (u 1 1),
      see (s [n] k) (u 1 0), see (s [] q) (u 0 0), see (s [] q) (u 3 0), see (s [n] q) (u 0 1)] =
    [some ([["告知不幸的黑猫"], [], [], [], [], [], [], [], ["炸裂装甲", "海", "冰", "再生", "次元幽闭"], ["火球"]], [[8000, 8000],
      [500], [], [300], []]), some ([["告知不幸的黑猫"], [], [], [], [], [], [], [], ["次元幽闭", "海", "炸裂装甲", "冰", "再生"],
      ["火球"]], [[8000, 8000], [500], [], [300], []]), none, none, some ([["告知不幸的黑猫"], [], ["炸裂装甲"], [], [], [],
      ["王家长眠之谷"], [], ["海", "冰", "再生", "次元幽闭"], ["火球"]], [[8000, 8000], [500], [], [300], []]),
      some ([["告知不幸的黑猫"], [], [], [], [], [], ["王家长眠之谷"], [], ["炸裂装甲", "海", "冰", "再生", "次元幽闭"], ["火球"]], [[8000,
      8000], [500], [], [300], []]), some ([["告知幸运的白鸮"], [], [], [], [], [], [], [], ["海", "炸裂装甲", "冰", "再生",
      "次元幽闭"], ["火球"]], [[8000, 8000], [300], [], [500], []]), none, some ([["告知幸运的白鸮"], [], ["海"], [], [], [],
      ["王家长眠之谷"], [], ["炸裂装甲", "冰", "再生", "次元幽闭"], ["火球"]], [[8000, 8000], [300], [], [500], []])] := by decide +kernel

/-- 机巧蛙-磐盾多迩具久：召唤·特殊召唤的场合，可以从卡组选 1 只攻击力和守备力相同的机械族怪兽放在卡组最上面（X-首领加农那样攻守不同的不行，也可以不发动）；把墓地的它除外，
自己墓地 1 只攻守相同的机械族怪兽守备表示特殊召唤，它自己、攻守不同的大木人18 不行，特殊召唤的机巧蛙的第一个效果也能发动，1 回合只能用 1 次 -/
theorem puzzle963_frog_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h d g : List Card) => State.setup
      { hand := h, deck := d, grave := g } { deck := [hinotama], grave := [cyberDragon] };
    let k := gizmekTanigukuTheImmobileIntellect; let d := [umi, vTigerJet, k, inpachi];
    let w := fun (j : Nat) => [Action.activateGrave 0 (some (.grave .mine j))] ++ p;
    let t := [Action.trigger 0 none] ++ p;
    [see (s [k] d []) ([.summon 0 []] ++ t ++ c 2), see (s [k] d []) ([.summon 0 []] ++ t ++ c 3),
      see (s [k] [k] []) ([.summon 0 [], .trigger 0 none]), see (s [k] d []) ([.summon 0 [], .pass]),
      see (s [] d [k, inpachi]) (w 0), see (s [] d [k, k]) (w 0), see (s [] d [k, k, k]) (w 1 ++ t ++ c 2),
      see (s [] d [k, k, k, k]) (w 1 ++ [.pass] ++ [.activateGrave 0 (some (.grave .mine 0))])] =
    [some ([["机巧蛙-磐盾多迩具久"], [], [], [], [], ["电子龙"], [], [], ["机巧蛙-磐盾多迩具久", "海", "V-喷气虎", "大木人18"], ["火球"]],
      [[8000, 8000], [1450], [], [1450], []]), none, none, some ([["机巧蛙-磐盾多迩具久"], [], [], [], [], ["电子龙"],
      [], [], ["海", "V-喷气虎", "机巧蛙-磐盾多迩具久", "大木人18"], ["火球"]], [[8000, 8000], [1450], [], [1450], []]), none,
      some ([["机巧蛙-磐盾多迩具久"], [], [], [], [], ["电子龙"], [], [], ["海", "V-喷气虎", "机巧蛙-磐盾多迩具久", "大木人18"],
      ["火球"]], [[8000, 8000], [1450], [], [1450], []]), some ([["机巧蛙-磐盾多迩具久"], [], [], [], ["机巧蛙-磐盾多迩具久"],
      ["电子龙"], [], [], ["机巧蛙-磐盾多迩具久", "海", "V-喷气虎", "大木人18"], ["火球"]], [[8000, 8000], [1450], [], [1450],
      []]), none] := by decide +kernel

/-! ## 残局 964：新空间侠·大地鼹鼠

自己场上有新空间侠·大地鼹鼠（攻 900；和对方怪兽进行战斗的伤害步骤开始时，可以让那只怪兽和这张卡回到手卡）、加农炮兵（攻 1400；可以把自己场上 1 只怪兽解放，给与 500 伤害）和红色独眼巨人（攻 1800）。
对方场上有古代的机械巨人（攻 3000）和守备表示的冰（守 1200）。

大地鼹鼠攻击古代的机械巨人，一起回到手卡；加农炮兵打倒冰，红色独眼巨人直接攻击。主要阶段 2 再通常召唤大地鼹鼠，3 只全部解放：1800 + 3 × 500。反过来用红色独眼巨人打倒冰的话是 1400 + 3 × 500。 -/

def puzzle964 (lp : Nat) : State :=
  State.setup
    { monsters := [neoSpacianGrandMole.toMonster, cannonSoldier.toMonster, opticlops.toMonster] }
    { lp, monsters := [ancientGearGolem.toMonster, hyo.toMonster .defense] }

theorem puzzle964_line :
    (puzzle964 3300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .toMain2, .summon 0 [], .pass, .pass, .ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none, .pass, .pass,
      .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

theorem puzzle964_wins : (puzzle964 3300).Wins := by win_search

theorem puzzle964_lp3301 : ¬ (puzzle964 3301).Wins := by no_win_search

/-- 幻影壁、凯尔柏克：被攻击的话，伤害计算照常进行，然后攻击的怪兽回到手卡（攻击表示、守备表示、里侧守备表示的都一样，自己被战斗破坏也一样，同调怪兽回到额外卡组）；攻击的怪兽被战斗破坏的话、它自己攻击的时候没有。传说的柔术家：
守备表示的时候和它战斗的怪兽，伤害步骤结束时回到卡组最上面，自己被战斗破坏也一样，攻击表示的时候没有。都是必发的效果 -/
theorem puzzle964_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (m e : List Monster) => State.setup
      { monsters := m, deck := [umi] } { monsters := e, deck := [hinotama] };
    let k := wallOfIllusion; let q := kelbek; let j := legendaryJujitsuMaster; let y := axeRaider.toMonster;
    let g := gaiaKnightTheForceOfEarth; let a := [Action.attack 0 (some 0)] ++ p ++ p;
    let t := [Action.trigger 0 none] ++ p;
    [see (s [y] [k.toMonster .defense]) (b ++ a ++ t), see (s [y] [k.toMonster]) (b ++ a ++ t),
      see (s [y] [k.toMonster .faceDown]) (b ++ a ++ t), see (s [hyo.toMonster] [k.toMonster]) (b ++ a ++ [.pass]),
      see (s [special g.toMonster .extra] [q.toMonster .defense]) (b ++ a ++ t),
      see (s [k.toMonster] [hyo.toMonster]) (b ++ a ++ [.trigger 0 none]),
      see (s [y] [j.toMonster .defense]) (b ++ a ++ t), see (s [y] [j.toMonster .faceDown]) (b ++ a ++ t),
      see (s [hyo.toMonster] [j.toMonster]) (b ++ a ++ [.trigger 0 none]),
      see (s [garvas.toMonster] [j.toMonster .defense]) (b ++ a ++ t),
      see (s [special g.toMonster .extra] [j.toMonster .defense]) (b ++ a ++ t)] =
    [some ([[], ["幻影壁"], ["巨斧袭击者"], [], [], [], [], [], ["海"], ["火球"]], [[7850, 8000], [], [1000], [], [1850]]),
      some ([[], [], ["巨斧袭击者"], [], [], ["幻影壁"], [], [], ["海"], ["火球"]], [[8000, 7300], [], [], [], []]),
      some ([[], ["幻影壁"], ["巨斧袭击者"], [], [], [], [], [], ["海"], ["火球"]], [[7850, 8000], [], [1000], [],
      [1850]]), none, some ([[], [], [], [], [], ["凯尔柏克"], [], [], ["海"], ["火球"]], [[8000, 8000], [], [], [],
      []]), none, some ([[], ["传说的柔术家"], [], [], [], [], [], [], ["巨斧袭击者", "海"], ["火球"]], [[7900, 8000], [],
      [1300], [], [1800]]), some ([[], ["传说的柔术家"], [], [], [], [], [], [], ["巨斧袭击者", "海"], ["火球"]], [[7900,
      8000], [], [1300], [], [1800]]), none, some ([[], [], [], [], [], ["传说的柔术家"], [], [], ["加尔瓦斯", "海"],
      ["火球"]], [[8000, 8000], [], [], [], []]), some ([[], [], [], [], [], ["传说的柔术家"], [], [], ["海"], ["火球"]],
      [[8000, 8000], [], [], [], []])] := by decide +kernel

/-- 新空间侠·大地鼹鼠：和怪兽战斗的伤害步骤开始时，可以让那只怪兽和自己一起回到手卡，没有战斗伤害，里侧表示的怪兽、被攻击的时候都行，直接攻击、不发动的话照常战斗。极星兽 加尔姆：伤害计算以后，可以让 4 星以下的怪兽回到手卡
（6 星的、被战斗破坏的不行）。军荼利：和同调怪兽战斗的话，不进行伤害计算，两只一起回去（必发），不是同调怪兽没有。神骑 矢车菊圣人马：有超量素材的时候不会被战斗破坏，没有素材的话会；伤害步骤结束时可以取除 1 个素材
（不取除不行），那只怪兽回到手卡，那只怪兽被战斗破坏的话没有 -/
theorem puzzle964_mole_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, (t.me.monsters.map (·.xyzMats.length)).sum], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (m e : List Monster) => State.setup
      { monsters := m, deck := [umi] } { monsters := e, deck := [hinotama] };
    let k := neoSpacianGrandMole.toMonster; let q := garmrOfTheNordicBeasts.toMonster; let z := gundari.toMonster;
    let w := { special skyCavalryCentaurea.toMonster .extra with xyzMats := [(hyo, false), (hyo, false)] };
    let y := axeRaider.toMonster; let g := special gaiaKnightTheForceOfEarth.toMonster .extra;
    let a := [Action.attack 0 (some 0)] ++ p; let t := [Action.trigger 0 none] ++ p;
    [see (s [k] [y]) (b ++ a ++ t), see (s [k] [y]) (b ++ a ++ [.pass] ++ p),
      see (s [k] [axeRaider.toMonster .faceDown]) (b ++ a ++ t), see (s [y] [k]) (b ++ a ++ t),
      see (s [k] []) (b ++ [.attack 0 none] ++ p ++ t),
      see (s [q] [mysticalElf.toMonster .defense]) (b ++ a ++ p ++ t),
      see (s [q] [frostosaurus.toMonster .defense]) (b ++ a ++ p ++ t),
      see (s [q] [skullServant.toMonster .defense]) (b ++ a ++ p ++ t),
      see (s [z] [g]) (b ++ a ++ t), see (s [z] [y]) (b ++ a ++ t), see (s [z] [g]) (b ++ a ++ [.pass]),
      see (s [w] [y]) (b ++ a ++ p ++ [.trigger 0 none [0]] ++ p),
      see (s [w] [g]) (b ++ a ++ p ++ [.trigger 0 none [0]] ++ p), see (s [w] [g]) (b ++ a ++ p ++ [.pass]),
      see (s [w] [g]) (b ++ a ++ p ++ [.trigger 0 none] ++ p),
      see (s [special skyCavalryCentaurea.toMonster .extra] [g]) (b ++ a ++ p)] =
    [some ([[], [], ["新空间侠·大地鼹鼠"], ["巨斧袭击者"], [], [], [], [], ["海"], ["火球"]], [[8000, 8000, 0], [], [], [],
      []]), some ([["新空间侠·大地鼹鼠"], ["巨斧袭击者"], [], [], [], [], [], [], ["海"], ["火球"]], [[8000, 8000, 0], [900],
      [1700], [300], [1150]]), some ([[], [], ["新空间侠·大地鼹鼠"], ["巨斧袭击者"], [], [], [], [], ["海"], ["火球"]], [[8000,
      8000, 0], [], [], [], []]), some ([[], [], ["巨斧袭击者"], ["新空间侠·大地鼹鼠"], [], [], [], [], ["海"], ["火球"]],
      [[8000, 8000, 0], [], [], [], []]), none, some ([["极星兽 加尔姆"], [], [], ["圣精灵"], [], [], [], [], ["海"],
      ["火球"]], [[6800, 8000, 0], [800], [], [1900], []]), none, none, some ([[], [], ["军荼利"], [], [], [], [],
      [], ["海"], ["火球"]], [[8000, 8000, 0], [], [], [], []]), none, none, none, some ([["神骑 矢车菊圣人马"], [], [],
      [], ["冰"], [], [], [], ["海"], ["火球"]], [[7400, 8000, 1], [2000], [], [0], []]), some ([["神骑 矢车菊圣人马"],
      ["大地之骑士 盖亚骑士"], [], [], [], [], [], [], ["海"], ["火球"]], [[7400, 8000, 2], [2000], [2600], [0], [800]]),
      none, some ([[], ["大地之骑士 盖亚骑士"], [], [], ["神骑 矢车菊圣人马"], [], [], [], ["海"], ["火球"]], [[7400, 8000, 0], [],
      [2600], [], [800]])] := by decide +kernel

/-- 地中族射手：自己场上有别的「地中族」怪兽、攻击里侧守备表示的怪兽的伤害步骤开始时，可以让那只怪兽回到卡组（没有别的「地中族」怪兽、攻击表侧表示的怪兽不行，也可以不发动）；在场上被战斗或者效果破坏送去墓地的场合，
可以从卡组把 1 只「地中族」怪兽守备表示特殊召唤（给死者的供物破坏的也行，别的怪兽不行）。铠龙之圣骑士：和从额外卡组特殊召唤的怪兽战斗的话，可以让它回到卡组，别的怪兽不行；把自己解放，
从手卡或者卡组特殊召唤 1 只 5 星以上的龙族·风属性怪兽（钻石龙是地属性，不行） -/
theorem puzzle964_archer_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h : List Card) (m e : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi, parrotDragon, subterrorBehemothUmastryx, hyozanryu] }
        { monsters := e, deck := [hinotama] };
    let k := subterrorNemesisArcher.toMonster; let q := special knightOfArmorDragon.toMonster;
    let f := mysticalElf.toMonster .faceDown; let u := subterrorBehemothUmastryx.toMonster .defense;
    let a := [Action.attack 0 (some 0)] ++ p; let t := [Action.trigger 0 none] ++ p;
    [see (s [] [k, u] [f]) (b ++ a ++ t), see (s [] [k] [f]) (b ++ a ++ t),
      see (s [] [k, u] [mysticalElf.toMonster .defense]) (b ++ a ++ t),
      see (s [] [k, u] [f]) (b ++ a ++ [.pass] ++ p),
      see (s [] [k] [geminiElf.toMonster]) (b ++ a ++ p ++ t ++ [.choose (some (.deck 2 true))]),
      see (s [] [k] [geminiElf.toMonster]) (b ++ a ++ p ++ t ++ c 0),
      see (s [offeringsToTheDoomed] [k] [])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ t ++ [.choose (some (.deck 2 true))]),
      see (s [] [q] [special gaiaKnightTheForceOfEarth.toMonster .extra]) (b ++ a ++ t),
      see (s [] [q] [axeRaider.toMonster]) (b ++ a ++ t), see (s [] [q] []) ([.ignite 0 [0] none] ++ p ++ c 1),
      see (s [] [q] []) ([.ignite 0 [0] none] ++ p ++ c 3),
      see (s [lusterDragon2] [q] []) ([.ignite 0 [0] none] ++ p ++ [.choose (some (.hand 0 false))])] =
    [some ([["地中族射手", "地中族邪界兽·利古钻土蜥"], [], [], [], [], [], [], [], ["海", "鹦鹉龙", "地中族邪界兽·利古钻土蜥", "钻石龙"], ["火球",
      "圣精灵"]], [[8000, 8000], [1600, 2000], [], [1400, 2700], []]), none, none, some ([["地中族射手",
      "地中族邪界兽·利古钻土蜥"], ["圣精灵"], [], [], [], [], [], [], ["海", "鹦鹉龙", "地中族邪界兽·利古钻土蜥", "钻石龙"], ["火球"]], [[8000,
      8000], [1600, 2000], [800], [1400, 2700], [2000]]), some ([["地中族邪界兽·利古钻土蜥"], ["双生精灵"], [], [], ["地中族射手"],
      [], [], [], ["海", "鹦鹉龙", "钻石龙"], ["火球"]], [[7700, 8000], [2000], [1900], [2700], [900]]), none,
      some ([["地中族邪界兽·利古钻土蜥"], [], [], [], ["地中族射手", "给死者的供物"], [], [], [], ["海", "鹦鹉龙", "钻石龙"], ["火球"]],
      [[8000, 8000], [2000], [], [2700], []]), some ([["铠龙之圣骑士"], [], [], [], [], [], [], [], ["海", "鹦鹉龙",
      "地中族邪界兽·利古钻土蜥", "钻石龙"], ["火球"]], [[8000, 8000], [1900], [], [1200], []]), none, some ([["鹦鹉龙"], [], [],
      [], ["铠龙之圣骑士"], [], [], [], ["海", "地中族邪界兽·利古钻土蜥", "钻石龙"], ["火球"]], [[8000, 8000], [2000], [], [1300],
      []]), none, some ([["绿宝石龙"], [], [], [], ["铠龙之圣骑士"], [], [], [], ["海", "鹦鹉龙", "地中族邪界兽·利古钻土蜥", "钻石龙"],
      ["火球"]], [[8000, 8000], [2400], [], [1400], []])] := by decide +kernel

/-! ## 残局 965：真红眼不死龙

自己手卡有真红眼不死龙（攻 2400，7 星；可以只解放 1 只不死族怪兽上级召唤，战斗破坏不死族怪兽送去墓地时，可以把那只怪兽在自己场上特殊召唤）和死者苏生（双方墓地 1 只怪兽在自己场上特殊召唤），场上有龙僵尸（攻 1600，
不死族）。对方场上有再生木乃伊（攻 1800，不死族）和巨斧袭击者（攻 1700）。

解放龙僵尸召唤真红眼不死龙，再用死者苏生把龙僵尸叫回来。真红眼不死龙打倒再生木乃伊并抢过来，再生木乃伊打倒巨斧袭击者，龙僵尸直接攻击：600 + 100 + 1600。先打倒巨斧袭击者的话，再生木乃伊挡在前面，只有 700。 -/

def puzzle965 (lp : Nat) : State :=
  State.setup
    { hand := [redEyesZombieDragon, monsterReborn], monsters := [dragonZombie.toMonster] }
    { lp, monsters := [regeneratingMummy.toMonster, axeRaider.toMonster] }

theorem puzzle965_line :
    (puzzle965 2300).isLethal [.summon 0 [0], .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle965_wins : (puzzle965 2300).Wins := by win_search

theorem puzzle965_lp2301 : ¬ (puzzle965 2301).Wins := by no_win_search

/-- 胡狼圣战士：战斗破坏的怪兽送去墓地时，可以把它放回对方的卡组最上面（攻击、被攻击都行，里侧守备表示的也行，也可以不发动；同调怪兽回到额外卡组）。有翼贤者 法尔科斯：只有表侧攻击表示的怪兽才行。X-剑士 乌尔德：
代价是把自己解放，不解放、解放别的怪兽都不行 -/
theorem puzzle965_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (h : List Card) (m e : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := e, deck := [hinotama], grave := [umi] };
    let k := mysticalKnightOfJackal.toMonster; let q := wingedSageFalcos.toMonster; let x := xSaberUruz.toMonster;
    let y := hyo.toMonster; let g := special gaiaSaberTheLightningShadow.toMonster .extra;
    let a := [Action.attack 0 (some 0)] ++ p ++ p; let t := [Action.trigger 0 none] ++ p;
    let r := [Action.trigger 0 none [0]] ++ p;
    [see (s [] [k] [y]) (b ++ a ++ t), see (s [] [k] [y]) (b ++ a ++ [.pass] ++ p), see (s [] [k] [g]) (b ++ a ++ t),
      see (s [] [k] [hyo.toMonster .faceDown]) (b ++ a ++ t), see (s [] [y] [k]) (b ++ a ++ t),
      see (s [] [q] [y]) (b ++ a ++ t), see (s [] [q] [hyo.toMonster .defense]) (b ++ a ++ t),
      see (s [] [q] [hyo.toMonster .faceDown]) (b ++ a ++ [.trigger 0 none]),
      see (s [] [x] [y]) (b ++ a ++ r), see (s [] [x] [y]) (b ++ a ++ [.trigger 0 none]),
      see (s [] [x] [y]) (b ++ a ++ [.pass] ++ p),
      see (s [] [x, axeRaider.toMonster] [y]) (b ++ a ++ [.trigger 0 none [1]])] =
    [some ([["胡狼圣战士"], [], [], [], [], ["海"], [], [], ["海"], ["冰", "火球"]], [[8000, 6100], [2700], [], [1200],
      []]), some ([["胡狼圣战士"], [], [], [], [], ["海", "冰"], [], [], ["海"], ["火球"]], [[8000, 6100], [2700], [],
      [1200], []]), some ([["胡狼圣战士"], [], [], [], [], ["海"], [], [], ["海"], ["火球"]], [[8000, 7900], [2700], [],
      [1200], []]), some ([["胡狼圣战士"], [], [], [], [], ["海"], [], [], ["海"], ["冰", "火球"]], [[8000, 8000], [2700],
      [], [1200], []]), some ([[], ["胡狼圣战士"], [], [], [], ["海"], [], [], ["冰", "海"], ["火球"]], [[6100, 8000], [],
      [2700], [], [1200]]), some ([["有翼贤者 法尔科斯"], [], [], [], [], ["海"], [], [], ["海"], ["冰", "火球"]], [[8000,
      7100], [1700], [], [1200], []]), none, none, some ([[], [], [], [], ["X-剑士 乌尔德"], ["海"], [], [], ["海"],
      ["冰", "火球"]], [[8000, 7200], [], [], [], []]), none, some ([["X-剑士 乌尔德"], [], [], [], [], ["海", "冰"], [],
      [], ["海"], ["火球"]], [[8000, 7200], [1600], [], [1000], []]), none] := by decide +kernel

/-- 胡狼灵骑士：战斗破坏的怪兽可以守备表示特殊召唤到自己场上（怪兽区满了的话不行）。御用守护者：也一样，连接怪兽不能守备表示，不行。真红眼不死龙：破坏的不死族怪兽特殊召唤，可以攻击表示，这个战斗阶段还能攻击，别的种族不行；
可以只解放 1 只不死族怪兽上级召唤（盖放不行，巨斧袭击者不行）。特殊召唤的怪兽这个回合不能改变表示形式 -/
theorem puzzle965_ghost_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (h : List Card) (m e : List Monster) => State.setup
      { hand := h, monsters := m } { monsters := e, spellTraps := [raigekiBreak.toSet], hand := [hyo] };
    let k := ghostKnightOfJackal.toMonster; let q := special goyoGuardian.toMonster .extra;
    let r := redEyesZombieDragon.toMonster; let y := hyo.toMonster; let z := dragonZombie.toMonster;
    let a := [Action.attack 0 (some 0)] ++ p ++ p; let t := [Action.trigger 0 none] ++ p;
    [see (s [] [k] [y]) (b ++ a ++ t), see (s [] [k] [y]) (b ++ a ++ [.pass] ++ p),
      see (s [] [k, y, y, y, y] [y]) (b ++ a ++ [.trigger 0 none]),
      see (s [] [q] [axeRaider.toMonster]) (b ++ a ++ t),
      see (s [] [q] [special trafficGhost.toMonster .extra]) (b ++ a ++ t),
      see (s [] [q] [special gaiaKnightTheForceOfEarth.toMonster .extra]) (b ++ a ++ t),
      see (s [] [r] [z]) (b ++ a ++ t ++ [.attack 1 none] ++ p ++ p), see (s [] [r] [y]) (b ++ a ++ t),
      see (s [] [r] [dragonZombie.toMonster .defense]) (b ++ a ++ t),
      see (s [redEyesZombieDragon] [z] []) ([.summon 0 [0]] ++ p),
      see (s [redEyesZombieDragon] [y] []) ([.summon 0 [0]] ++ p), see (s [redEyesZombieDragon] [z] []) [.set 0 [0]],
      see (s [] [k, y] [y]) (b ++ a ++ t ++ [.toMain2, .changePosition 2])] =
    [some ([["胡狼灵骑士", "冰"], [], [], ["冰"], [], [], [], ["雷破"], [], []], [[8000, 7100], [1700, 800], [], [1600,
      1200], []]), some ([["胡狼灵骑士"], [], [], ["冰"], [], ["冰"], [], ["雷破"], [], []], [[8000, 7100], [1700], [],
      [1600], []]), none, some ([["御用守护者", "巨斧袭击者"], [], [], ["冰"], [], [], [], ["雷破"], [], []], [[8000, 6900],
      [2800, 1700], [], [2000, 1150], []]), none, some ([["御用守护者", "大地之骑士 盖亚骑士"], [], [], ["冰"], [], [], [],
      ["雷破"], [], []], [[8000, 7800], [2800, 2600], [], [2000, 800], []]), some ([["真红眼不死龙", "龙僵尸"], [], [],
      ["冰"], [], [], [], ["雷破"], [], []], [[8000, 5600], [2400, 1600], [], [2000, 0], []]), none,
      some ([["真红眼不死龙", "龙僵尸"], [], [], ["冰"], [], [], [], ["雷破"], [], []], [[8000, 8000], [2400, 1600], [],
      [2000, 0], []]), some ([["真红眼不死龙"], [], [], ["冰"], ["龙僵尸"], [], [], ["雷破"], [], []], [[8000, 8000],
      [2400], [], [2000], []]), none, none, none] := by decide +kernel

/-- 间谍蜘蛛：战斗破坏守备表示的怪兽的场合（里侧守备表示的也行，攻击表示的不行），可以把自己墓地 1 只 4 星以下的昆虫族怪兽特殊召唤，冰是战士族，不行。天界王 志那都：战斗破坏守备表示的怪兽并送去墓地时，
必定给与对方那只怪兽的原本攻击力的伤害，攻击表示的没有 -/
theorem puzzle965_spider_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (m e : List Monster) => State.setup
      { monsters := m, grave := [hyo, bigInsect, lusterDragon] } { monsters := e };
    let k := spyderSpider.toMonster; let q := special shinatoKingOfAHigherPlane.toMonster;
    let a := [Action.attack 0 (some 0)] ++ p ++ p;
    let t := fun (i : Nat) => [Action.trigger 0 (some (.grave .mine i))] ++ p;
    [see (s [k] [skullServant.toMonster .defense]) (b ++ a ++ t 1),
      see (s [k] [skullServant.toMonster .faceDown]) (b ++ a ++ t 1),
      see (s [k] [skullServant.toMonster]) (b ++ a ++ t 1),
      see (s [k] [skullServant.toMonster .defense]) (b ++ a ++ t 0),
      see (s [k] [skullServant.toMonster .defense]) (b ++ a ++ [.pass] ++ p),
      see (s [q] [axeRaider.toMonster .defense]) (b ++ a ++ [.trigger 0 none] ++ p),
      see (s [q] [axeRaider.toMonster .faceDown]) (b ++ a ++ [.trigger 0 none] ++ p),
      see (s [q] [axeRaider.toMonster]) (b ++ a ++ [.trigger 0 none])] =
    [some ([["间谍蜘蛛", "巨大蚂蚁"], [], [], [], ["冰", "蓝宝石龙"], ["白骨"], [], [], [], []], [[8000, 8000], [1500, 1200],
      [], [1000, 1500], []]), some ([["间谍蜘蛛", "巨大蚂蚁"], [], [], [], ["冰", "蓝宝石龙"], ["白骨"], [], [], [], []],
      [[8000, 8000], [1500, 1200], [], [1000, 1500], []]), none, none, some ([["间谍蜘蛛"], [], [], [], ["冰",
      "巨大蚂蚁", "蓝宝石龙"], ["白骨"], [], [], [], []], [[8000, 8000], [1500], [], [1000], []]), some ([["天界王 志那都"], [],
      [], [], ["冰", "巨大蚂蚁", "蓝宝石龙"], ["巨斧袭击者"], [], [], [], []], [[8000, 6300], [3300], [], [3000], []]),
      some ([["天界王 志那都"], [], [], [], ["冰", "巨大蚂蚁", "蓝宝石龙"], ["巨斧袭击者"], [], [], [], []], [[8000, 6300], [3300],
      [], [3000], []]), none] := by decide +kernel

/-! ## 残局 966：电光千鸟

自己场上有鸟人（攻 1800）、橐蜚（攻 1450）和巨斧袭击者（攻 1700），前 2 只都是风属性 4 星，额外卡组有电光千鸟（攻 1900；风属性 4 星怪兽 2 只；超量召唤成功时，对方场上盖放的 1 张卡回到卡组最下面；
1 回合 1 次，取除 1 个超量素材，对方场上表侧表示的 1 张卡回到卡组最上面）。对方场上有冰霜腕龙（攻 2600），盖放着炸裂装甲（对方怪兽攻击宣言时，那只怪兽破坏）。

超量召唤电光千鸟，炸裂装甲回到卡组最下面，再取除 1 个素材，冰霜腕龙回到卡组最上面：1900 + 1700。 -/

def puzzle966 (lp : Nat) : State :=
  State.setup
    { monsters := [skyScout.toMonster, takuhee.toMonster, axeRaider.toMonster], extra := [lightningChidori] }
    { lp, monsters := [frostosaurus.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle966_line :
    (puzzle966 3600).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .ignite 1 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle966_wins : (puzzle966 3600).Wins := by win_search

theorem puzzle966_lp3601 : ¬ (puzzle966 3601).Wins := by no_win_search

/-- 阿斯旺的亡灵：给与对方战斗伤害时，可以把自己墓地 1 张陷阱卡放回卡组最上面（魔法卡、对方墓地的不行，也可以不发动）。努比亚的守卫：1 张永续魔法卡。遗式术师·纳塔莉娅：召唤·反转召唤时，可以选 1 只「遗式」怪兽，
接着用强欲之壶就能抽回来。核成海豹：1 回合 1 次，把手卡的核成兽的钢核送去墓地（别的手卡不行），选 1 张魔法卡放回卡组最上面，陷阱卡不行 -/
theorem puzzle966_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (h : List Card) (m e : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi],
        grave := [dimensionalPrison, recycle, hinotama, gishkiBeast] }
        { monsters := e, deck := [hinotama], grave := [sakuretsuArmor] };
    let k := aswanApparition.toMonster; let q := nubianGuard.toMonster; let n := gishkiNatalia;
    let x := koakiMeiruSeaPanther.toMonster; let a := [Action.attack 0 none] ++ p ++ p;
    let t := fun (i : Nat) => [Action.trigger 0 (some (.graves [i] []))] ++ p; let g := [Action.activate 0 none] ++ p;
    [see (s [] [k] []) (b ++ a ++ t 0), see (s [] [k] []) (b ++ a ++ t 1),
      see (s [] [k] []) (b ++ a ++ [.trigger 0 (some (.graves [] [0]))]), see (s [] [k] []) (b ++ a ++ [.pass]),
      see (s [] [k] [axeRaider.toMonster]) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ t 0),
      see (s [] [q] []) (b ++ a ++ t 1), see (s [] [q] []) (b ++ a ++ t 2),
      see (s [n, potOfGreed] [] []) ([.summon 0 []] ++ t 3 ++ g), see (s [n] [] []) ([.summon 0 []] ++ t 0),
      see (s [n] [] []) ([.summon 0 [], .pass]),
      see (s [] [gishkiNatalia.toMonster .faceDown] []) ([.changePosition 0] ++ t 3),
      see (s [ironCoreOfKoakiMeiru, potOfGreed] [x] []) ([.ignite 0 [0] (some (.graves [2] []))] ++ p ++ g),
      see (s [hyo] [x] []) [.ignite 0 [0] (some (.graves [2] []))],
      see (s [ironCoreOfKoakiMeiru] [x] []) [.ignite 0 [0] (some (.graves [0] []))],
      see (s [ironCoreOfKoakiMeiru, ironCoreOfKoakiMeiru] [x] [])
        ([.ignite 0 [0] (some (.graves [1] []))] ++ p ++ [.ignite 0 [0] (some (.graves [1] []))])] =
    [some ([["阿斯旺的亡灵"], [], [], [], ["再生", "火球", "遗式兽"], ["炸裂装甲"], [], [], ["次元幽闭", "海"], ["火球"]], [[8000,
      7500], [500], [], [500], []]), none, none, some ([["阿斯旺的亡灵"], [], [], [], ["次元幽闭", "再生", "火球", "遗式兽"],
      ["炸裂装甲"], [], [], ["海"], ["火球"]], [[8000, 7500], [500], [], [500], []]), none, some ([["努比亚的守卫"], [],
      [], [], ["次元幽闭", "火球", "遗式兽"], ["炸裂装甲"], [], [], ["再生", "海"], ["火球"]], [[8000, 7500], [500], [], [500],
      []]), none, some ([["遗式术师·纳塔莉娅"], [], ["遗式兽", "海"], [], ["次元幽闭", "再生", "火球", "强欲之壶"], ["炸裂装甲"], [], [],
      [], ["火球"]], [[8000, 8000], [1800], [], [900], []]), none, some ([["遗式术师·纳塔莉娅"], [], [], [], ["次元幽闭",
      "再生", "火球", "遗式兽"], ["炸裂装甲"], [], [], ["海"], ["火球"]], [[8000, 8000], [1800], [], [900], []]),
      some ([["遗式术师·纳塔莉娅"], [], [], [], ["次元幽闭", "再生", "火球"], ["炸裂装甲"], [], [], ["遗式兽", "海"], ["火球"]],
      [[8000, 8000], [1800], [], [900], []]), some ([["核成海豹"], [], ["火球", "海"], [], ["次元幽闭", "再生", "遗式兽",
      "核成兽的钢核", "强欲之壶"], ["炸裂装甲"], [], [], [], ["火球"]], [[8000, 8000], [1900], [], [1200], []]), none, none,
      none] := by decide +kernel

/-- 电光千鸟：2 只风属性 4 星怪兽（巨斧袭击者是地属性，不行）超量召唤成功时，必定让对方场上 1 张盖放的卡（里侧守备表示的怪兽也算）回到卡组最下面，表侧表示的不行；1 回合 1 次，取除 1 个素材，
对方场上 1 张表侧表示的卡回到卡组最上面，盖放的不行，没有素材不行 -/
theorem puzzle966_chidori_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (m e : List Monster) => State.setup
      { monsters := m, extra := [lightningChidori] }
        { monsters := e, spellTraps := [sakuretsuArmor.toSet, recycle.toFaceUp], deck := [hinotama] };
    let y := skyScout.toMonster;
    let k := { special lightningChidori.toMonster .extra with xyzMats := [(skyScout, false), (skyScout, false)] };
    let u := fun (t : Target) => [Action.extraSummon 0 [0, 1] false .main, .trigger 0 (some t)] ++ p;
    let w := fun (t : Target) => [Action.ignite 0 [0] (some t)] ++ p;
    [see (s [y, y] [axeRaider.toMonster .faceDown]) (u (.monster .opp 0)),
      see (s [y, y] [axeRaider.toMonster .faceDown]) (u (.spellTrap .opp 0)),
      see (s [y, y] [axeRaider.toMonster]) (u (.monster .opp 0)),
      see (s [y, y] [axeRaider.toMonster]) (u (.spellTrap .opp 1)),
      see (s [y, axeRaider.toMonster] []) [.extraSummon 0 [0, 1] false .main],
      see (s [y, y] [axeRaider.toMonster]) (u (.spellTrap .opp 0) ++ w (.monster .opp 0)),
      see (s [k] [axeRaider.toMonster]) (w (.monster .opp 0)),
      see (s [k] [axeRaider.toMonster]) (w (.spellTrap .opp 1)),
      see (s [k] [axeRaider.toMonster]) (w (.spellTrap .opp 0)),
      see (s [k] [axeRaider.toMonster, axeRaider.toMonster]) (w (.monster .opp 0) ++ w (.monster .opp 0)),
      see (s [special lightningChidori.toMonster .extra] [axeRaider.toMonster])
        [.ignite 0 [0] (some (.monster .opp 0))]] =
    [some ([["电光千鸟"], [], [], [], [], [], [], ["炸裂装甲", "再生"], [], ["火球", "巨斧袭击者"]], [[8000, 8000], [1900], [],
      [1600], []]), some ([["电光千鸟"], ["巨斧袭击者"], [], [], [], [], [], ["再生"], [], ["火球", "炸裂装甲"]], [[8000, 8000],
      [1900], [1700], [1600], [1150]]), none, none, none, some ([["电光千鸟"], [], [], [], ["鸟人"], [], [], ["再生"],
      [], ["巨斧袭击者", "火球", "炸裂装甲"]], [[8000, 8000], [1900], [], [1600], []]), some ([["电光千鸟"], [], [], [],
      ["鸟人"], [], [], ["炸裂装甲", "再生"], [], ["巨斧袭击者", "火球"]], [[8000, 8000], [1900], [], [1600], []]),
      some ([["电光千鸟"], ["巨斧袭击者"], [], [], ["鸟人"], [], [], ["炸裂装甲"], [], ["再生", "火球"]], [[8000, 8000], [1900],
      [1700], [1600], [1150]]), none, none, none] := by decide +kernel

/-! ## 残局 967：魔偶甜点·热香饼猫头鹰、魔偶甜点·布丁公主

自己手卡有魔偶甜点·玛德莲魔女（攻 1400），场上有魔偶甜点·热香饼猫头鹰（攻 1500；1 回合 1 次，把自己墓地 1 只怪兽除外，从卡组把它以外的 1 只「魔偶甜点」怪兽特殊召唤），墓地有冰，卡组有魔偶甜点·布丁公主
（攻 1000；自己墓地没有怪兽的场合，攻击力·守备力上升 800；和对方怪兽进行战斗的伤害计算后，可以把对方场上 1 张卡破坏）、魔偶甜点·泡芙骑士（攻 1700）和海。对方场上有巨斧袭击者（攻 1700）和古代的机械巨人
（攻 3000）。

除外冰，特殊召唤布丁公主，自己墓地没有怪兽了，攻击力是 1800。布丁公主打倒巨斧袭击者，伤害计算后破坏古代的机械巨人，另外 2 只直接攻击：100 + 1400 + 1500。招来泡芙骑士的话打不过古代的机械巨人。 -/

def puzzle967 (lp : Nat) : State :=
  State.setup
    { hand := [madolcheMagileine], monsters := [madolcheHootcake.toMonster], grave := [hyo],
      deck := [madolchePuddingcess, madolcheChouxvalier, umi] }
    { lp, monsters := [axeRaider.toMonster, ancientGearGolem.toMonster] }

theorem puzzle967_line :
    (puzzle967 3000).isLethal [.summon 0 [], .pass, .pass, .pass, .ignite 0 [] (some (.graves [0] [])), .pass,
      .pass, .choose (some (.deck 0 false)), .toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass,
      .pass, .trigger 0 (some (.monster .opp 1)), .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle967_wins : (puzzle967 3000).Wins := by win_search

theorem puzzle967_lp3001 : ¬ (puzzle967 3001).Wins := by no_win_search

/-- 蟑螂骑士：送去墓地时必定回到卡组最上面，从手卡丢弃、战斗破坏、从卡组送去、上级召唤解放的都一样，解放以后用强欲之壶马上能抽到。迷犬 小栗子：回到卡组（洗切）。再生木乃伊：因为对方的卡的效果从手卡送去墓地才回到手卡
（对方的手札断杀），自己的凤翼的爆风的代价、自己的手札断杀都不行 -/
theorem puzzle967_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (h d : List Card) (m : List Monster) => State.setup
      { hand := h, deck := d, monsters := m,
        spellTraps := [phoenixWingWindBlast.toSet, handDestruction.toSet] }
        { monsters := [axeRaider.toMonster], hand := [umi, hinotama], deck := [umi, umi, umi, umi],
          spellTraps := [handDestruction.toSet] }
    let z := fun (l : List Nat) => [Action.choose (some (.discard l))];
    let k := cockroachKnight; let q := outstandingDogMarron; let r := regeneratingMummy;
    let d := [umi, hyo, umi, hyo]; let t := [Action.trigger 0 none] ++ p;
    let a := [Action.attack 0 (some 0)] ++ p ++ p; let u := [Action.activateSet 0 (some (.monster .opp 0)) [0]] ++ p;
    [see (s [k] d []) (u ++ t), see (s [q] d []) (u ++ t), see (s [r] d []) u,
      see (s [] d [k.toMonster]) (b ++ a ++ t), see (s [] d [q.toMonster]) (b ++ a ++ t),
      see (s [foolishBurial] [umi, k] []) ([.activate 0 none] ++ p ++ [.choose (some (.deck 1 false))] ++ t),
      see (s [k] d []) (u ++ [.pass]),
      see (s [garvas, potOfGreed] d [k.toMonster]) ([.summon 0 [0]] ++ t ++ [.activate 0 none] ++ p),
      see (s [axeRaider, r, hyo] d []) ([.summon 0 [], .pass, .activateSet 0 none] ++ p ++ z [0, 1] ++ z [0, 1] ++ t),
      see (s [axeRaider, r, hyo] d []) ([.summon 0 []] ++ p ++ [.activateSet 1 none] ++ p ++ z [0, 1] ++ z [0, 1])] =
    [some ([[], [], [], ["海", "火球"], ["凤翼的爆风"], [], ["手札断杀"], ["手札断杀"], ["蟑螂骑士", "海", "冰", "海", "冰"], ["巨斧袭击者",
      "海", "海", "海", "海"]], [[8000, 8000], [], [], [], []]), some ([[], [], [], ["海", "火球"], ["凤翼的爆风"], [],
      ["手札断杀"], ["手札断杀"], ["海", "冰", "海", "冰", "迷犬 小栗子"], ["巨斧袭击者", "海", "海", "海", "海"]], [[8000, 8000], [],
      [], [], []]), some ([[], [], [], ["海", "火球"], ["再生木乃伊", "凤翼的爆风"], [], ["手札断杀"], ["手札断杀"], ["海", "冰", "海",
      "冰"], ["巨斧袭击者", "海", "海", "海", "海"]], [[8000, 8000], [], [], [], []]), some ([[], ["巨斧袭击者"], [], ["海",
      "火球"], [], [], ["凤翼的爆风", "手札断杀"], ["手札断杀"], ["蟑螂骑士", "海", "冰", "海", "冰"], ["海", "海", "海", "海"]], [[7100,
      8000], [], [1700], [], [1150]]), some ([[], ["巨斧袭击者"], [], ["海", "火球"], [], [], ["凤翼的爆风", "手札断杀"],
      ["手札断杀"], ["海", "冰", "海", "冰", "迷犬 小栗子"], ["海", "海", "海", "海"]], [[6400, 8000], [], [1700], [], [1150]]),
      some ([[], ["巨斧袭击者"], [], ["海", "火球"], ["愚蠢的埋葬"], [], ["凤翼的爆风", "手札断杀"], ["手札断杀"], ["蟑螂骑士", "海"], ["海",
      "海", "海", "海"]], [[8000, 8000], [], [1700], [], [1150]]), none, some ([["加尔瓦斯"], ["巨斧袭击者"], ["蟑螂骑士",
      "海"], ["海", "火球"], ["强欲之壶"], [], ["凤翼的爆风", "手札断杀"], ["手札断杀"], ["冰", "海", "冰"], ["海", "海", "海", "海"]],
      [[8000, 8000], [2000], [1700], [1700], [1150]]), some ([["巨斧袭击者"], ["巨斧袭击者"], ["海", "冰", "再生木乃伊"], ["海",
      "海"], ["冰"], ["海", "火球", "手札断杀"], ["凤翼的爆风", "手札断杀"], [], ["海", "冰"], ["海", "海"]], [[8000, 8000], [1700],
      [1700], [1150], [1150]]), some ([["巨斧袭击者"], ["巨斧袭击者"], ["海", "冰"], ["海", "海"], ["再生木乃伊", "冰", "手札断杀"],
      ["海", "火球"], ["凤翼的爆风"], ["手札断杀"], ["海", "冰"], ["海", "海"]], [[8000, 8000], [1700], [1700], [1150],
      [1150]])] := by decide +kernel

/-- 「魔偶甜点」怪兽被对方破坏送去墓地的话必定回到卡组，战斗破坏的、对方的雷破破坏的都算，自己的给死者的供物破坏的、上级召唤解放的不算。千层酥猫咪：召唤成功时，可以从手卡把 1 只「魔偶甜点」怪兽特殊召唤（冰不行）。玛德莲魔女：
召唤·反转召唤时，可以把 1 只「魔偶甜点」怪兽加入手卡。橘子酱女仆：反转时，可以把墓地 1 张「魔偶甜点」魔法·陷阱卡加入手卡 -/
theorem puzzle967_madolche_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h : List Card) (m e : List Monster) => State.setup
      { hand := h, deck := [umi, madolcheHootcake, hyo], monsters := m,
        grave := [madolcheTeaBreak, hinotama] }
        { monsters := e, spellTraps := [raigekiBreak.toSet], hand := [hyo] };
    let k := madolcheMewfeuille; let q := madolcheMagileine; let w := madolcheMarmalmaide;
    let y := axeRaider.toMonster; let a := [Action.attack 0 (some 0)] ++ p ++ p;
    let t := [Action.trigger 0 none] ++ p;
    [see (s [k, madolchePuddingcess] [] []) ([.summon 0 []] ++ t ++ [.choose (some (.hand 0 false))]),
      see (s [k, hyo] [] []) ([.summon 0 []] ++ [.trigger 0 none]), see (s [k] [] []) ([.summon 0 [], .pass]),
      see (s [q] [] []) ([.summon 0 []] ++ t ++ c 1), see (s [q] [] []) ([.summon 0 []] ++ t ++ c 0),
      see (s [] [q.toMonster .faceDown] []) ([.changePosition 0] ++ t ++ c 1),
      see (s [] [w.toMonster .faceDown] []) ([.changePosition 0, .trigger 0 (some (.grave .mine 0))] ++ p),
      see (s [] [w.toMonster .faceDown] []) ([.changePosition 0, .trigger 0 (some (.grave .mine 1))]),
      see (s [] [k.toMonster] [y]) (b ++ a ++ t), see (s [] [k.toMonster] [y]) (b ++ a ++ [.pass]),
      see (s [] [k.toMonster] []) ([.toBattle, .pass, .activateSet 0 (some (.monster .mine 0)) [0]] ++ p ++ t),
      see (s [smashingGround, offeringsToTheDoomed] [q.toMonster] [y]) ([.activate 1 (some (.monster .mine 0))] ++ p),
      see (s [garvas] [q.toMonster] [y]) ([.summon 0 [0]] ++ p)] =
    [some ([["魔偶甜点·千层酥猫咪", "魔偶甜点·布丁公主"], [], [], ["冰"], ["魔偶甜点茶休", "火球"], [], [], ["雷破"], ["海", "魔偶甜点·热香饼猫头鹰",
      "冰"], []], [[8000, 8000], [500, 1800], [], [300, 1800], []]), none, some ([["魔偶甜点·千层酥猫咪"], [], [], ["冰"],
      ["魔偶甜点茶休", "火球"], [], [], ["雷破"], ["海", "魔偶甜点·热香饼猫头鹰", "冰"], []], [[8000, 8000], [500], [], [300], []]),
      some ([["魔偶甜点·玛德莲魔女"], [], ["魔偶甜点·热香饼猫头鹰"], ["冰"], ["魔偶甜点茶休", "火球"], [], [], ["雷破"], ["海", "冰"], []],
      [[8000, 8000], [1400], [], [1200], []]), none, some ([["魔偶甜点·玛德莲魔女"], [], ["魔偶甜点·热香饼猫头鹰"], ["冰"],
      ["魔偶甜点茶休", "火球"], [], [], ["雷破"], ["海", "冰"], []], [[8000, 8000], [1400], [], [1200], []]),
      some ([["魔偶甜点·橘子酱女仆"], [], ["魔偶甜点茶休"], ["冰"], ["火球"], [], [], ["雷破"], ["海", "魔偶甜点·热香饼猫头鹰", "冰"], []],
      [[8000, 8000], [800], [], [2000], []]), none, some ([[], ["巨斧袭击者"], [], ["冰"], ["魔偶甜点茶休", "火球"], [], [],
      ["雷破"], ["海", "魔偶甜点·热香饼猫头鹰", "冰", "魔偶甜点·千层酥猫咪"], []], [[6800, 8000], [], [1700], [], [1150]]), none,
      some ([[], [], [], [], ["魔偶甜点茶休", "火球"], ["冰", "雷破"], [], [], ["海", "魔偶甜点·热香饼猫头鹰", "冰", "魔偶甜点·千层酥猫咪"],
      []], [[8000, 8000], [], [], [], []]), some ([[], ["巨斧袭击者"], ["地碎"], ["冰"], ["魔偶甜点茶休", "火球", "魔偶甜点·玛德莲魔女",
      "给死者的供物"], [], [], ["雷破"], ["海", "魔偶甜点·热香饼猫头鹰", "冰"], []], [[8000, 8000], [], [1700], [], [1150]]),
      some ([["加尔瓦斯"], ["巨斧袭击者"], [], ["冰"], ["魔偶甜点茶休", "火球", "魔偶甜点·玛德莲魔女"], [], [], ["雷破"], ["海",
      "魔偶甜点·热香饼猫头鹰", "冰"], []], [[8000, 8000], [2000], [1700], [1700], [1150]])] := by decide +kernel

/-- 泡芙骑士：对方只能攻击「魔偶甜点·泡芙骑士」和「魔偶甜点」以外的怪兽，2 只泡芙骑士哪只都能攻击；布丁公主：自己墓地没有怪兽的时候攻守上升 800（有魔法卡没关系），和怪兽战斗的伤害计算以后可以破坏对方场上 1 张卡，
也可以不发动，已经要被战斗破坏的那只不能选。热香饼猫头鹰：把自己墓地 1 只怪兽除外，从卡组特殊召唤 1 只它以外的「魔偶甜点」怪兽，没有能特殊召唤的不能发动，1 回合只能用 1 次 -/
theorem puzzle967_princess_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (d g : List Card) (m e : List Monster) => State.setup
      { deck := d, monsters := m, grave := g }
        { monsters := e, spellTraps := [sakuretsuArmor.toSet], deck := [hinotama] };
    let v := madolcheChouxvalier.toMonster; let q := madolchePuddingcess.toMonster;
    let w := madolcheHootcake.toMonster; let y := axeRaider.toMonster; let i := hyo.toMonster;
    let x := madolcheMewfeuille; let a := fun (j : Nat) => [Action.attack 0 (some j)] ++ p ++ p;
    let u := fun (l : List Nat) => [Action.ignite 0 [] (some (.graves l []))] ++ p;
    [see (s [] [] [y] [v, q]) (b ++ a 0 ++ [.trigger 0 none] ++ p), see (s [] [] [y] [v, q]) (b ++ a 1),
      see (s [] [] [y] [v, i]) (b ++ a 1), see (s [] [] [y] [q]) (b ++ a 0 ++ [.pass] ++ p),
      see (s [] [] [y] [v, v]) (b ++ a 1 ++ [.trigger 0 none] ++ p), see (s [] [] [q] [i]) [],
      see (s [] [umi] [q] [i]) [], see (s [] [hyo] [q] [i]) [],
      see (s [] [] [q] [i, y]) (b ++ a 0 ++ [.trigger 0 (some (.monster .opp 0))] ++ p),
      see (s [] [] [q] [i, y]) (b ++ a 0 ++ [.trigger 0 (some (.monster .opp 1))] ++ p),
      see (s [] [] [q] [i, y]) (b ++ a 0 ++ [.trigger 0 (some (.spellTrap .opp 0))] ++ p),
      see (s [] [] [q] [i, y]) (b ++ a 0 ++ [.pass] ++ p),
      see (s [x, umi] [hyo] [w] []) (u [0] ++ c 0), see (s [x, umi] [hyo] [w] []) (u [0] ++ c 1),
      see (s [x, umi] [umi] [w] []) (u [0]), see (s [madolcheHootcake, umi] [hyo] [w] []) (u [0]),
      see (s [x, umi] [hyo] [w, y, y, y, y] []) (u [0]), see (s [x, x] [hyo, hyo] [w] []) (u [0] ++ c 0 ++ u [0])] =
    [some ([[], ["魔偶甜点·布丁公主"], [], [], ["巨斧袭击者"], [], [], ["炸裂装甲"], [], ["火球", "魔偶甜点·泡芙骑士"], [], []], [[8000,
      8000], [], [1800], [], [1800]]), none, some ([["巨斧袭击者"], ["魔偶甜点·泡芙骑士"], [], [], [], ["冰"], [], ["炸裂装甲"],
      [], ["火球"], [], []], [[8000, 7100], [1700], [1700], [1150], [1300]]), some ([[], ["魔偶甜点·布丁公主"], [], [],
      ["巨斧袭击者"], [], [], ["炸裂装甲"], [], ["火球"], [], []], [[7900, 8000], [], [1800], [], [1800]]), some ([[],
      ["魔偶甜点·泡芙骑士"], [], [], ["巨斧袭击者"], [], [], ["炸裂装甲"], [], ["火球", "魔偶甜点·泡芙骑士"], [], []], [[8000, 8000], [],
      [1700], [], [1300]]), some ([["魔偶甜点·布丁公主"], ["冰"], [], [], [], [], [], ["炸裂装甲"], [], ["火球"], [], []],
      [[8000, 8000], [1800], [800], [1800], [1200]]), some ([["魔偶甜点·布丁公主"], ["冰"], [], [], ["海"], [], [],
      ["炸裂装甲"], [], ["火球"], [], []], [[8000, 8000], [1800], [800], [1800], [1200]]), some ([["魔偶甜点·布丁公主"],
      ["冰"], [], [], ["冰"], [], [], ["炸裂装甲"], [], ["火球"], [], []], [[8000, 8000], [1000], [800], [1000],
      [1200]]), none, some ([["魔偶甜点·布丁公主"], [], [], [], [], ["巨斧袭击者", "冰"], [], ["炸裂装甲"], [], ["火球"], [], []],
      [[8000, 7000], [1800], [], [1800], []]), some ([["魔偶甜点·布丁公主"], ["巨斧袭击者"], [], [], [], ["炸裂装甲", "冰"], [],
      [], [], ["火球"], [], []], [[8000, 7000], [1800], [1700], [1800], [1150]]), some ([["魔偶甜点·布丁公主"], ["巨斧袭击者"],
      [], [], [], ["冰"], [], ["炸裂装甲"], [], ["火球"], [], []], [[8000, 7000], [1800], [1700], [1800], [1150]]),
      some ([["魔偶甜点·热香饼猫头鹰", "魔偶甜点·千层酥猫咪"], [], [], [], [], [], [], ["炸裂装甲"], ["海"], ["火球"], ["冰"], []], [[8000,
      8000], [1500, 500], [], [1100, 300], []]), none, none, none, none, none] := by decide +kernel

/-! ## 残局 968：天界王 志那都

自己手卡有奇迹之方舟（仪式召唤「天界王 志那都」，解放手卡·场上合计 8 星以上的怪兽）、天界王 志那都（攻 3300，8 星；战斗破坏对方守备表示的怪兽并送去墓地时，给与对方那只怪兽的原本攻击力的伤害）和恶魔召唤（6 星），
场上有小龙（2 星）和巨斧袭击者（攻 1700，4 星）。对方场上有守备表示的古代的机械巨人（攻 3000，守 3000）和冰（攻 800）。

解放恶魔召唤和小龙，正好 8 星。天界王 志那都打倒守备表示的古代的机械巨人，给与 3000 伤害，巨斧袭击者打倒冰：3000 + 1700 − 800。解放巨斧袭击者的话只有 3000。 -/

def puzzle968 (lp : Nat) : State :=
  State.setup
    { hand := [shinatosArk, shinatoKingOfAHigherPlane, summonedSkull],
      monsters := [petitDragon.toMonster, axeRaider.toMonster] }
    { lp, monsters := [ancientGearGolem.toMonster .defense, hyo.toMonster] }

theorem puzzle968_line :
    (puzzle968 3900).isLethal [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [1] [0] false)),
      .toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .pass, .pass, .trigger 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle968_wins : (puzzle968 3900).Wins := by win_search

theorem puzzle968_lp3901 : ¬ (puzzle968 3901).Wins := by no_win_search

/-- 邪遗式心灵女食人魔：用「遗式」仪式魔法卡仪式召唤（遗式的仪水镜：解放的等级合计要正好是 6），召唤成功时必定选双方墓地合计 1～5 张卡回到持有者的卡组，刚用完的仪水镜、刚解放的怪兽也能选，一张都不选不行。邪遗式灵魂食人魔：
1 回合 1 次，丢弃 1 只「遗式」怪兽（冰不行），对方场上 1 张表侧表示的卡回到卡组，盖放的不行 -/
theorem puzzle968_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine,
          t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h g : List Card) (m e : List Monster) => State.setup
      { hand := h, deck := [umi], monsters := m, grave := g }
        { monsters := e, spellTraps := [sakuretsuArmor.toSet, recycle.toFaceUp], deck := [hinotama],
          grave := [axeRaider, umi] };
    let k := evigishkiMindAugus; let r := gishkiAquamirror; let q := special evigishkiSoulOgre.toMonster;
    let y := axeRaider.toMonster; let x := garvas; let v := phantomGryphon.toMonster;
    let u := [Action.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [1] [] false))];
    let t := fun (l n : List Nat) => [Action.trigger 0 (some (.graves l n))] ++ p;
    let w := fun (l : List Spot) => [Action.ignite 0 [0] (some (.cards l))] ++ p;
    [see (s [r, k, x] [hyo] [] []) (u ++ t [0, 1] [1]), see (s [r, k, x] [hyo] [] []) (u ++ t [] [0]),
      see (s [r, k, x] [hyo, hyo] [] []) (u ++ t [0, 1, 2] [0, 1]), see (s [r, k, x] [hyo] [] []) (u ++ t [] []),
      see (s [r, k, x] [hyo, hyo] [] []) (u ++ t [0, 1, 2, 3] [0, 1]),
      see (s [r, k, summonedSkull] [hyo] [] []) (u ++ t [1, 2] []), see (s [r, k, seiyaryu] [hyo] [] []) u,
      see (s [r, k] [hyo] [v, y] []) [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [] [0, 1] false))],
      see (s [gishkiBeast] [] [q] [y]) (w [⟨.opp, true, 0⟩]), see (s [gishkiBeast] [] [q] [y]) (w [⟨.opp, false, 1⟩]),
      see (s [gishkiBeast] [] [q] [y]) (w [⟨.opp, false, 0⟩]), see (s [hyo] [] [q] [y]) (w [⟨.opp, true, 0⟩]),
      see (s [gishkiBeast, gishkiBeast] [] [q] [y]) (w [⟨.opp, true, 0⟩] ++ w [⟨.opp, false, 1⟩])] =
    [some ([["邪遗式心灵女食人魔"], [], [], [], ["遗式的仪水镜"], ["巨斧袭击者"], [], ["炸裂装甲", "再生"], ["海", "加尔瓦斯", "冰"], ["火球",
      "海"]], [[8000, 8000], [2500], [], [2000], []]), some ([["邪遗式心灵女食人魔"], [], [], [], ["冰", "加尔瓦斯", "遗式的仪水镜"],
      ["海"], [], ["炸裂装甲", "再生"], ["海"], ["火球", "巨斧袭击者"]], [[8000, 8000], [2500], [], [2000], []]),
      some ([["邪遗式心灵女食人魔"], [], [], [], ["遗式的仪水镜"], [], [], ["炸裂装甲", "再生"], ["海", "加尔瓦斯", "冰", "冰"], ["火球", "海",
      "巨斧袭击者"]], [[8000, 8000], [2500], [], [2000], []]), none, none, some ([["邪遗式心灵女食人魔"], [], [], [], ["冰"],
      ["巨斧袭击者", "海"], [], ["炸裂装甲", "再生"], ["海", "遗式的仪水镜", "恶魔召唤"], ["火球"]], [[8000, 8000], [2500], [], [2000],
      []]), none, none, some ([["邪遗式灵魂食人魔"], [], [], [], ["遗式兽"], ["巨斧袭击者", "海"], [], ["炸裂装甲", "再生"], ["海"],
      ["火球", "巨斧袭击者"]], [[8000, 8000], [2800], [], [2800], []]), some ([["邪遗式灵魂食人魔"], ["巨斧袭击者"], [], [],
      ["遗式兽"], ["巨斧袭击者", "海"], [], ["炸裂装甲"], ["海"], ["火球", "再生"]], [[8000, 8000], [2800], [1700], [2800],
      [1150]]), none, none, none] := by decide +kernel

/-! ## 残局 969：御用守护者

自己场上有赤蚁（攻 700，地属性，3 星调整）、冰（攻 800，3 星）和加农炮兵（攻 1400；可以把自己场上 1 只怪兽解放，给与 500 伤害），额外卡组有御用守护者（攻 2800，6 星；
素材是地属性调整和调整以外的怪兽 1 只以上；战斗破坏对方怪兽送去墓地时，可以把那只怪兽在自己场上守备表示特殊召唤）。对方场上有巨斧袭击者（攻 1700）和冰（攻 800）。

赤蚁和冰同调召唤御用守护者，打倒对方的冰并抢过来，主要阶段 2 把 3 只怪兽全部解放：2000 + 3 × 500。让御用守护者打倒巨斧袭击者、加农炮兵打倒冰的话是 1100 + 600 + 3 × 500。 -/

def puzzle969 (lp : Nat) : State :=
  State.setup
    { monsters := [fireAntAscator.toMonster, hyo.toMonster, cannonSoldier.toMonster], extra := [goyoGuardian] }
    { lp, monsters := [axeRaider.toMonster, hyo.toMonster] }

theorem puzzle969_line :
    (puzzle969 3500).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 1), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .toMain2,
      .ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none, .pass, .pass, .ignite 0 [0] none, .pass,
      .pass] = true := by decide +kernel

theorem puzzle969_wins : (puzzle969 3500).Wins := by win_search

theorem puzzle969_lp3501 : ¬ (puzzle969 3501).Wins := by no_win_search

/-! ## 残局 970：间谍蜘蛛

自己手卡有愚蠢的埋葬（从卡组把 1 只怪兽送去墓地）和月之书（1 只表侧表示的怪兽变成里侧守备表示），场上有间谍蜘蛛（攻 1500；战斗破坏守备表示的怪兽的场合，可以把自己墓地 1 只 4 星以下的昆虫族怪兽特殊召唤）和红色独眼巨人
（攻 1800），卡组有断头台锹甲（攻 1700，昆虫族）和蟑螂骑士（攻 800，昆虫族；送去墓地时回到卡组最上面）。对方场上有大型肉畜（攻 1800，守 600）。

埋葬断头台锹甲，用月之书把大型肉畜变成里侧守备表示。间谍蜘蛛打倒它，特殊召唤断头台锹甲，2 只直接攻击：1800 + 1700。埋葬蟑螂骑士的话，它会回到卡组，没有能特殊召唤的怪兽。 -/

def puzzle970 (lp : Nat) : State :=
  State.setup
    { hand := [foolishBurial, bookOfMoon], monsters := [spyderSpider.toMonster, opticlops.toMonster],
      deck := [girochinKuwagata, cockroachKnight] }
    { lp, monsters := [greatAngus.toMonster] }

theorem puzzle970_line :
    (puzzle970 3500).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 (some (.grave .mine 0)), .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle970_wins : (puzzle970 3500).Wins := by win_search

theorem puzzle970_lp3501 : ¬ (puzzle970 3501).Wins := by no_win_search

/-- 书灵师·炽火爆裂侠（密码 88106656）的替身：书灵师·魔法少女仪式召唤的「书灵师」仪式怪兽。

导入不了（看仪式召唤时有没有用场上的怪兽），这里只写卡名和数值。 -/
def libromancerFireburst : Card :=
  { name := "书灵师·炽火爆裂侠",
    kind := .monster { level := 7, atk := 2800, dfn := 2800, race := .cyberse, attr := .fire, ritual := true },
    series := ["Libromancer"] }

/-! ## 残局 971：遗式的写魂镜

自己基本分 4500，手卡有遗式的写魂镜（支付仪式怪兽的等级 × 500 基本分，不解放怪兽，仪式召唤「遗式」仪式怪兽）、邪遗式灵魂食人魔（攻 2800，8 星；1 回合 1 次，丢弃 1 只「遗式」怪兽，
对方场上 1 张表侧表示的卡回到卡组）和遗式兽（攻 1500），场上有巨斧袭击者（攻 1700）。对方场上有古代的机械巨人（攻 3000）。

支付 4000 基本分仪式召唤邪遗式灵魂食人魔，丢弃遗式兽让古代的机械巨人回到卡组：1700 + 2800。把遗式兽通常召唤的话，古代的机械巨人挡在前面。 -/

def puzzle971 (lp : Nat) : State :=
  State.setup
    { lp := 4500, hand := [gishkiPhotomirror, evigishkiSoulOgre, gishkiBeast], monsters := [axeRaider.toMonster] }
    { lp, monsters := [ancientGearGolem.toMonster] }

theorem puzzle971_line :
    (puzzle971 4500).isLethal [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [] [] false)),
      .ignite 1 [0] (some (.cards [⟨.opp, true, 0⟩])), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle971_wins : (puzzle971 4500).Wins := by win_search

theorem puzzle971_lp4501 : ¬ (puzzle971 4501).Wins := by no_win_search

/-- 遗式的仪水镜：仪式召唤「遗式」仪式怪兽，解放的怪兽的等级合计要正好相同（手卡、场上的都行），别的仪式怪兽不行；在墓地的时候可以回到卡组，自己墓地 1 只「遗式」仪式怪兽加入手卡（不是仪式怪兽的「遗式」怪兽、
别的仪式怪兽不行），没有 1 回合 1 次的限制，刚用完的那张马上就能用 -/
theorem puzzle971_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let r := fun (i : Nat) (h f : List Nat) (x : MatSrc) (o : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false x o))];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi] } { deck := [hinotama] };
    let k := gishkiAquamirror; let q := evigishkiSoulOgre; let x := evigishkiMindAugus; let b := gishkiBeast;
    let w := fun (i : Nat) => [Action.activateGrave 0 (some (.grave .mine i))] ++ p;
    [see (s [k, q, b, axeRaider] [] []) (r 0 [1, 2] [] .hand []),
      see (s [k, q, b] [] [axeRaider.toMonster]) (r 0 [1] [0] .hand []),
      see (s [k, q, b, axeRaider, seiyaryu] [] []) (r 0 [1, 3] [] .hand []),
      see (s [k, chakra, seiyaryu] [] []) [.activate 0 none],
      see (s [] [k, q] []) (w 0), see (s [] [k, b] []) [.activateGrave 0 (some (.grave .mine 0))],
      see (s [] [k, chakra] []) [.activateGrave 0 (some (.grave .mine 0))], see (s [] [k, k, q, x] []) (w 1 ++ w 1),
      see (s [k, q, b, axeRaider] [x] []) (r 0 [1, 2] [] .hand [] ++ [.activateGrave 3 (some (.grave .mine 0))]
        ++ p)] =
    [some ([["邪遗式灵魂食人魔"], [], [], [], ["遗式兽", "巨斧袭击者", "遗式的仪水镜"], [], [], [], ["海"], ["火球"]], [[8000, 8000],
      [2800], [], [2800], []]), some ([["邪遗式灵魂食人魔"], [], [], [], ["遗式兽", "巨斧袭击者", "遗式的仪水镜"], [], [], [], ["海"],
      ["火球"]], [[8000, 8000], [2800], [], [2800], []]), none, none, some ([[], [], ["邪遗式灵魂食人魔"], [], [], [], [],
      [], ["海", "遗式的仪水镜"], ["火球"]], [[8000, 8000], [], [], [], []]), none, none, none, some ([["邪遗式灵魂食人魔"], [],
      ["邪遗式心灵女食人魔"], [], ["遗式兽", "巨斧袭击者"], [], [], [], ["海", "遗式的仪水镜"], ["火球"]], [[8000, 8000], [2800], [],
      [2800], []])] := by decide +kernel

/-- 遗式的写魂镜：不解放怪兽，支付仪式怪兽的等级 × 500 基本分，8 星的话基本分 4000 不够、4100 够，基本分 3100 只能选 6 星的那只；解放怪兽来代替不行 -/
theorem puzzle971_photo_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let r := fun (i : Nat) (h f : List Nat) (x : MatSrc) (o : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false x o))];
    let s := fun (h : List Card) (l : Nat) => State.setup
      { hand := h, lp := l, deck := [umi] } { deck := [hinotama] };
    let k := gishkiPhotomirror; let q := evigishkiSoulOgre; let x := evigishkiMindAugus;
    [see (s [k, q] 8000) (r 0 [] [] .hand []), see (s [k, q] 4000) [.activate 0 none],
      see (s [k, q] 4100) (r 0 [] [] .hand []), see (s [k, q, x] 3100) (r 0 [] [] .hand []),
      see (s [k, q, x] 3100) (r 1 [] [] .hand []),
      see (s [k, q, summonedSkull, petitDragon] 8000) (r 0 [1, 2] [] .hand []),
      see (s [k, chakra] 8000) [.activate 0 none]] =
    [some ([["邪遗式灵魂食人魔"], [], [], [], ["遗式的写魂镜"], [], [], []], [[4000, 8000], [2800], [], [2800]]), none,
      some ([["邪遗式灵魂食人魔"], [], [], [], ["遗式的写魂镜"], [], [], []], [[100, 8000], [2800], [], [2800]]), none,
      some ([["邪遗式心灵女食人魔"], [], ["邪遗式灵魂食人魔"], [], ["遗式的写魂镜"], [], [], []], [[100, 8000], [2500], [], [2000]]),
      none, none] := by decide +kernel

/-- 遗式纹身者：召唤·反转召唤·特殊召唤成功时，可以把自己墓地 1 只「遗式」仪式怪兽或者 1 张「遗式」仪式魔法卡加入手卡，不是仪式怪兽的「遗式」怪兽、别的仪式怪兽不行 -/
theorem puzzle971_marker_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m,
        grave := [evigishkiSoulOgre, gishkiAquamirror, gishkiBeast, chakra, polymerization, gishkiMarker],
        deck := [umi] } { deck := [hinotama] };
    let k := gishkiMarker; let t := fun (i : Nat) => [Action.trigger 0 (some (.grave .mine i))] ++ p;
    [see (s [k] []) ([.summon 0 []] ++ t 0), see (s [k] []) ([.summon 0 []] ++ t 1),
      see (s [k] []) [.summon 0 [], .trigger 0 (some (.grave .mine 2))],
      see (s [k] []) [.summon 0 [], .trigger 0 (some (.grave .mine 3))],
      see (s [] [k.toMonster .faceDown]) ([.changePosition 0] ++ t 1),
      see (s [monsterReborn] []) ([.activate 0 (some (.grave .mine 5))] ++ p ++ t 0)] =
    [some ([["遗式纹身者"], [], ["邪遗式灵魂食人魔"], [], ["遗式的仪水镜", "遗式兽", "查克拉", "融合", "遗式纹身者"], [], [], [], ["海"],
      ["火球"]], [[8000, 8000], [1600], [], [1200], []]), some ([["遗式纹身者"], [], ["遗式的仪水镜"], [], ["邪遗式灵魂食人魔",
      "遗式兽", "查克拉", "融合", "遗式纹身者"], [], [], [], ["海"], ["火球"]], [[8000, 8000], [1600], [], [1200], []]), none,
      none, some ([["遗式纹身者"], [], ["遗式的仪水镜"], [], ["邪遗式灵魂食人魔", "遗式兽", "查克拉", "融合", "遗式纹身者"], [], [], [],
      ["海"], ["火球"]], [[8000, 8000], [1600], [], [1200], []]), some ([["遗式纹身者"], [], ["邪遗式灵魂食人魔"], [],
      ["遗式的仪水镜", "遗式兽", "查克拉", "融合", "死者苏生"], [], [], [], ["海"], ["火球"]], [[8000, 8000], [1600], [], [1200],
      []])] := by decide +kernel

/-- 书灵师·魔法少女：把手卡 1 只仪式怪兽给对方看，自己从手卡特殊召唤（不是仪式怪兽不行），1 回合只能用 1 次；对方回合，用手卡·场上的怪兽仪式召唤 1 只「书灵师」仪式怪兽，等级合计在它的等级以上就行，别的仪式怪兽、
等级不够的时候、自己的回合不能发动 -/
theorem puzzle971_magigirl_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h o : List Card) => State.setup
      { hand := h, deck := [umi] }
      { monsters := [libromancerMagigirl.toMonster], hand := o, deck := [hinotama] };
    let k := libromancerMagigirl; let q := libromancerFireburst;
    let z := fun (c : List Nat) => [Action.rise false 0 none c] ++ p;
    let v := [Action.toBattle, .pass, .quick 0 none, .pass, .pass];
    [see (s [k, chakra] []) (z [2]), see (s [k, seiyaryu] []) [.rise false 0 none [2]],
      see (s [k, k, chakra] []) (z [6] ++ [.rise false 0 none [2]]),
      see (s [] [q, hyo]) (v ++ [.choose (some (.ritual 0 [1] [0] false))]),
      see (s [] [chakra, hyo]) [.toBattle, .pass, .quick 0 none],
      see (s [] [q, petitDragon]) [.toBattle, .pass, .quick 0 none],
      see (State.setup { monsters := [k.toMonster], hand := [q, hyo] } {}) [.quick 0 none]] =
    [some ([["书灵师·魔法少女"], ["书灵师·魔法少女"], ["查克拉"], [], [], [], [], [], ["海"], ["火球"]], [[8000, 8000], [600],
      [600], [2100], [2100]]), none, none, some ([[], ["书灵师·炽火爆裂侠"], [], [], [], ["冰", "书灵师·魔法少女"], [], [],
      ["海"], ["火球"]], [[8000, 8000], [], [2800], [], [2800]]), none, none, none] := by decide +kernel

/-- 万手神：召唤·反转召唤时，可以把 1 只仪式怪兽或者 1 张仪式魔法卡加入手卡，别的怪兽、别的魔法卡不行，也可以不发动，特殊召唤的不行。电子化小天使：1 只「电子化天使」怪兽或者 1 张「机械天使的仪式」，
别的天使族怪兽不行，特殊召唤的场合也行，1 回合只能用 1 次 -/
theorem puzzle971_manju_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h d g : List Card) (m : List Monster) => State.setup
      { hand := h, deck := d, grave := g, monsters := m } { deck := [hinotama] };
    let k := manjuOfTheTenThousandHands; let q := cyberPetitAngel;
    let d := [umi, chakra, resurrectionOfChakra, axeRaider, monsterReborn];
    let n := [umi, cyberAngelBenten, machineAngelRitual, dunamesDarkWitch]; let t := [Action.trigger 0 none] ++ p;
    let v := [Action.summon 0 []] ++ t;
    [see (s [k] d [] []) (v ++ c 1), see (s [k] d [] []) (v ++ c 2), see (s [k] d [] []) (v ++ c 3),
      see (s [k] d [] []) (v ++ c 4), see (s [] d [] [k.toMonster .faceDown]) ([.changePosition 0] ++ t ++ c 2),
      see (s [k] d [] []) [.summon 0 [], .pass],
      see (s [monsterReborn] d [k] []) ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none]),
      see (s [q] n [] []) (v ++ c 1), see (s [q] n [] []) (v ++ c 2), see (s [q] n [] []) (v ++ c 3),
      see (s [monsterReborn] n [q] []) ([.activate 0 (some (.grave .mine 0))] ++ p ++ t ++ c 1),
      see (s [q, monsterReborn] n [q] []) (v ++ c 1 ++ [.activate 0 (some (.grave .mine 0))]
        ++ p ++ [.trigger 0 none])] =
    [some ([["万手神"], [], ["查克拉"], [], [], [], [], [], ["海", "查克拉的复活", "巨斧袭击者", "死者苏生"], ["火球"]], [[8000, 8000],
      [1400], [], [1000], []]), some ([["万手神"], [], ["查克拉的复活"], [], [], [], [], [], ["海", "查克拉", "巨斧袭击者",
      "死者苏生"], ["火球"]], [[8000, 8000], [1400], [], [1000], []]), none, none, some ([["万手神"], [], ["查克拉的复活"], [],
      [], [], [], [], ["海", "查克拉", "巨斧袭击者", "死者苏生"], ["火球"]], [[8000, 8000], [1400], [], [1000], []]),
      some ([["万手神"], [], [], [], [], [], [], [], ["海", "查克拉", "查克拉的复活", "巨斧袭击者", "死者苏生"], ["火球"]], [[8000,
      8000], [1400], [], [1000], []]), none, some ([["电子化小天使"], [], ["电子化天使-弁天-"], [], [], [], [], [], ["海",
      "机械天使的仪式", "神力女武神"], ["火球"]], [[8000, 8000], [300], [], [200], []]), some ([["电子化小天使"], [], ["机械天使的仪式"],
      [], [], [], [], [], ["海", "电子化天使-弁天-", "神力女武神"], ["火球"]], [[8000, 8000], [300], [], [200], []]), none,
      some ([["电子化小天使"], [], ["电子化天使-弁天-"], [], ["死者苏生"], [], [], [], ["海", "机械天使的仪式", "神力女武神"], ["火球"]],
      [[8000, 8000], [300], [], [200], []]), none] := by decide +kernel

/-! ## 残局 972：影灵衣的降魔镜

自己手卡有影灵衣的降魔镜（仪式召唤「影灵衣」仪式怪兽，解放的代替，可以把自己墓地的「影灵衣」怪兽除外，等级合计要正好相同）、光枪龙之影灵衣（攻 2300，6 星；1 回合 1 次，最多 2 只从额外卡组特殊召唤的怪兽回到卡组）和冰
（攻 800，3 星），场上有巨斧袭击者（攻 1700），墓地有 2 只辉剑鸟之影灵衣（3 星）。对方场上有从额外卡组特殊召唤的大地之骑士 盖亚骑士（攻 2600）和精灵剑士（攻 1400）。

除外 2 只辉剑鸟之影灵衣，把冰留下来通常召唤；光枪龙之影灵衣让大地之骑士 盖亚骑士回到额外卡组，再打倒精灵剑士：900 + 1700 + 800。解放冰、只除外 1 只的话是 900 + 1700。 -/

def puzzle972 (lp : Nat) : State :=
  State.setup
    { hand := [nekrozMirror, nekrozOfBrionac, hyo], monsters := [axeRaider.toMonster],
      grave := [nekrozOfClausolas, nekrozOfClausolas] }
    { lp, monsters := [special gaiaKnightTheForceOfEarth.toMonster .extra, celticGuardian.toMonster] }

theorem puzzle972_line :
    (puzzle972 3400).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.ritual 0 [] [] false .hand [1, 7])), .summon 0 [], .pass, .pass,
      .ignite 1 [] (some (.cards [⟨.opp, true, 0⟩])), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle972_wins : (puzzle972 3400).Wins := by win_search

theorem puzzle972_lp3401 : ¬ (puzzle972 3401).Wins := by no_win_search

/-- 影灵衣的返魂术：手卡或者墓地 1 只「影灵衣」仪式怪兽，等级合计要正好相同；光枪龙之影灵衣不能用同名怪兽、天枪龙之影灵衣不能用 7 星怪兽来仪式召唤（圣夜龙不行，4 星和 3 星合起来行，场上的也行）。
自己场上没有怪兽的时候，可以把墓地的它和 1 只「影灵衣」怪兽除外，1 张「影灵衣」魔法卡加入手卡（代价是「影灵衣」魔法卡、别的怪兽不行，加入手卡的是怪兽不行），这个效果 1 回合能用几次 -/
theorem puzzle972_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let r := fun (i : Nat) (h f : List Nat) (x : MatSrc) (o : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false x o))];
    let w := fun (c : List Nat) => [Action.activateGrave 0 none c] ++ p;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi, nekrozMirror, nekrozOfGungnir, nekrozCycle] }
        { deck := [hinotama] };
    let k := nekrozCycle; let q := nekrozOfClausolas; let x := nekrozOfBrionac; let y := greatSorcererOfTheNekroz;
    [see (s [k, q, hyo] [] []) (r 0 [1] [] .hand []), see (s [k, hyo] [q] []) (r 0 [0] [] .grave []),
      see (s [k, x, x, garvas] [] []) (r 0 [2] [] .hand []), see (s [k, x, x, garvas] [] []) (r 0 [1] [] .hand []),
      see (s [k, nekrozOfGungnir, seiyaryu, y, hyo] [] []) (r 0 [1] [] .hand []),
      see (s [k, nekrozOfGungnir, seiyaryu, y] [] [hyo.toMonster]) (r 0 [2] [0] .hand []),
      see (s [k, chakra, seiyaryu] [] []) [.activate 0 none],
      see (s [] [k, y] []) (w [0] ++ c 1), see (s [] [k, y] []) (w [0] ++ c 3), see (s [] [k, y] []) (w [0] ++ c 2),
      see (s [] [k, y] [hyo.toMonster]) [.activateGrave 0 none [0]],
      see (s [] [k, hyo] []) [.activateGrave 0 none [0]], see (s [] [k, nekrozMirror] []) [.activateGrave 0 none [0]],
      see (s [] [k, k, y, q] []) (w [2] ++ c 1 ++ w [0] ++ c 2)] =
    [some ([["辉剑鸟之影灵衣"], [], [], [], ["冰", "影灵衣的返魂术"], [], [], [], ["海", "影灵衣的降魔镜", "天枪龙之影灵衣", "影灵衣的返魂术"],
      ["火球"], [], []], [[8000, 8000], [1200], [], [2300], []]), some ([["辉剑鸟之影灵衣"], [], [], [], ["冰",
      "影灵衣的返魂术"], [], [], [], ["海", "影灵衣的降魔镜", "天枪龙之影灵衣", "影灵衣的返魂术"], ["火球"], [], []], [[8000, 8000], [1200],
      [], [2300], []]), some ([["光枪龙之影灵衣"], [], ["光枪龙之影灵衣"], [], ["加尔瓦斯", "影灵衣的返魂术"], [], [], [], ["海",
      "影灵衣的降魔镜", "天枪龙之影灵衣", "影灵衣的返魂术"], ["火球"], [], []], [[8000, 8000], [2300], [], [1400], []]), none, none,
      some ([["天枪龙之影灵衣"], [], ["圣夜龙"], [], ["影灵衣大魔道士", "冰", "影灵衣的返魂术"], [], [], [], ["海", "影灵衣的降魔镜", "天枪龙之影灵衣",
      "影灵衣的返魂术"], ["火球"], [], []], [[8000, 8000], [2500], [], [1700], []]), none, some ([[], [], ["影灵衣的降魔镜"],
      [], [], [], [], [], ["海", "天枪龙之影灵衣", "影灵衣的返魂术"], ["火球"], ["影灵衣的返魂术", "影灵衣大魔道士"], []], [[8000, 8000], [],
      [], [], []]), some ([[], [], ["影灵衣的返魂术"], [], [], [], [], [], ["海", "影灵衣的降魔镜", "天枪龙之影灵衣"], ["火球"],
      ["影灵衣的返魂术", "影灵衣大魔道士"], []], [[8000, 8000], [], [], [], []]), none, none, none, none, some ([[], [],
      ["影灵衣的降魔镜", "影灵衣的返魂术"], [], [], [], [], [], ["海", "天枪龙之影灵衣"], ["火球"], ["影灵衣的返魂术", "辉剑鸟之影灵衣", "影灵衣的返魂术",
      "影灵衣大魔道士"], []], [[8000, 8000], [], [], [], []])] := by decide +kernel

/-- 影灵衣的降魔镜：解放的代替，可以把自己墓地的「影灵衣」怪兽除外，和手卡、场上的怪兽一起用也行，别的怪兽不行，只能特殊召唤手卡的；1 回合只能用 1 次 -/
theorem puzzle972_mirror_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let r := fun (i : Nat) (h f : List Nat) (x : MatSrc) (o : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false x o))];
    let w := fun (c : List Nat) => [Action.activateGrave 0 none c] ++ p;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi, nekrozMirror, nekrozCycle] }
      { deck := [hinotama] };
    let k := nekrozMirror; let q := nekrozOfClausolas; let x := nekrozOfBrionac; let y := greatSorcererOfTheNekroz;
    let i := hyo;
    [see (s [k, x] [q, q] []) (r 0 [] [] .hand [1, 7]), see (s [k, x, i] [q] []) (r 0 [1] [] .hand [1]),
      see (s [k, x] [q, q, i] []) (r 0 [] [] .hand [1, 13]),
      see (s [k, x] [q, i] [i.toMonster]) (r 0 [] [0] .hand [1]),
      see (s [k, x] [q, q, y] []) (r 0 [] [] .hand [1, 13]), see (s [k, i] [x, q, q] []) [.activate 0 none],
      see (s [k, k, q, q, i, i] [] []) (r 1 [3] [] .hand [] ++ [.activate 0 none]),
      see (s [] [k, y] []) (w [0] ++ c 2), see (s [] [k, y] [i.toMonster]) [.activateGrave 0 none [0]]] =
    [some ([["光枪龙之影灵衣"], [], [], [], ["影灵衣的降魔镜"], [], [], [], ["海", "影灵衣的降魔镜", "影灵衣的返魂术"], ["火球"], ["辉剑鸟之影灵衣",
      "辉剑鸟之影灵衣"], []], [[8000, 8000], [2300], [], [1400], []]), some ([["光枪龙之影灵衣"], [], [], [], ["冰",
      "影灵衣的降魔镜"], [], [], [], ["海", "影灵衣的降魔镜", "影灵衣的返魂术"], ["火球"], ["辉剑鸟之影灵衣"], []], [[8000, 8000], [2300], [],
      [1400], []]), none, some ([["光枪龙之影灵衣"], [], [], [], ["冰", "冰", "影灵衣的降魔镜"], [], [], [], ["海", "影灵衣的降魔镜",
      "影灵衣的返魂术"], ["火球"], ["辉剑鸟之影灵衣"], []], [[8000, 8000], [2300], [], [1400], []]), none, none, none,
      some ([[], [], ["影灵衣的返魂术"], [], [], [], [], [], ["海", "影灵衣的降魔镜"], ["火球"], ["影灵衣的降魔镜", "影灵衣大魔道士"], []],
      [[8000, 8000], [], [], [], []]), none] := by decide +kernel

/-! ## 残局 973：天枪龙之影灵衣、决战兵器之影灵衣

自己手卡有决战兵器之影灵衣（把它丢弃，自己场上 1 只「影灵衣」怪兽的攻守上升 1000）和辉剑鸟之影灵衣，场上有天枪龙之影灵衣（攻 2500；双方回合 1 次，丢弃 1 张「影灵衣」卡，场上 1 张卡破坏）和巨斧袭击者
（攻 1700）。对方场上有古代的机械巨人（攻 3000）和冰（攻 800）。

丢弃决战兵器之影灵衣，天枪龙之影灵衣的攻击力变成 3500，再丢弃辉剑鸟之影灵衣破坏古代的机械巨人：3500 − 800 + 1700。丢弃决战兵器之影灵衣来破坏的话是 2500 − 800 + 1700；
破坏冰的话是 500 + 1700。 -/

def puzzle973 (lp : Nat) : State :=
  State.setup
    { hand := [nekrozOfDecisiveArmor, nekrozOfClausolas],
      monsters := [special nekrozOfGungnir.toMonster, axeRaider.toMonster] }
    { lp, monsters := [ancientGearGolem.toMonster, hyo.toMonster] }

theorem puzzle973_line :
    (puzzle973 4400).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .quick 0 (some (.monster .opp 0)) [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle973_wins : (puzzle973 4400).Wins := by win_search

theorem puzzle973_lp4401 : ¬ (puzzle973 4401).Wins := by no_win_search

/-- 辉剑鸟之影灵衣：丢弃它，1 张「影灵衣」魔法·陷阱卡加入手卡；1 只从额外卡组特殊召唤的表侧表示怪兽的攻击力变成 0，效果无效，巨斧袭击者不行，攻击力本来就是 0 的话，效果怪兽行、没有效果的怪兽不行。光枪龙之影灵衣：
丢弃它，1 只「光枪龙之影灵衣」以外的「影灵衣」怪兽加入手卡；最多 2 只从额外卡组特殊召唤的怪兽回到卡组，自己的也行，别的怪兽不行。每个效果 1 回合只能用 1 次（同名的 2 只也一样），两个效果分开算 -/
theorem puzzle973_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h : List Card) (m e : List Monster) => State.setup
      { hand := h, monsters := m,
        deck := [nekrozCycle, umi, nekrozOfGungnir, nekrozOfBrionac, greatSorcererOfTheNekroz] }
      { monsters := e, deck := [hinotama] };
    let k := nekrozOfClausolas; let q := nekrozOfBrionac; let y := axeRaider.toMonster;
    let g := special gaiaKnightTheForceOfEarth.toMonster .extra; let i := [Action.activate 0 none] ++ p;
    let u := fun (j : Nat) => [Action.quick 0 (some (.monster .opp j))] ++ p;
    let v := fun (l : List Spot) => [Action.ignite 0 [] (some (.cards l))] ++ p; let n := special k.toMonster;
    let x := special q.toMonster;
    [see (s [k] [] []) (i ++ c 0), see (s [k] [] []) (i ++ c 1), see (s [k] [] []) (i ++ c 2),
      see (s [k, k] [] []) (i ++ c 0 ++ [.activate 0 none]), see (s [] [n] [g]) (u 0),
      see (s [] [n] [y]) [.quick 0 (some (.monster .opp 0))],
      see (s [] [n] [special muninTheRunickWings.toMonster .extra]) (u 0),
      see (s [] [n] [special allvainTheEssenceOfVanity.toMonster .extra]) [.quick 0 (some (.monster .opp 0))],
      see (s [] [n, n] [g, special goyoGuardian.toMonster .extra]) (u 0 ++ [.quick 1 (some (.monster .opp 1))]),
      see (s [k] [n] [g]) (i ++ c 0 ++ u 0),
      see (s [q] [] []) (i ++ c 4), see (s [q] [] []) (i ++ c 2), see (s [q] [] []) (i ++ c 3),
      see (s [q] [] []) (i ++ c 0),
      see (s [] [x] [g, special goyoGuardian.toMonster .extra]) (v [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩]),
      see (s [] [x, g] [g, y]) (v [⟨.mine, true, 1⟩]),
      see (s [] [x] [g, y]) [.ignite 0 [] (some (.cards [⟨.opp, true, 1⟩]))],
      see (s [] [x] [g, y]) [.ignite 0 [] (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩]))],
      see (s [] [x, x] [g, g]) (v [⟨.opp, true, 0⟩] ++ [.ignite 1 [] (some (.cards [⟨.opp, true, 0⟩]))])] =
    [some ([[], [], ["影灵衣的返魂术"], [], ["辉剑鸟之影灵衣"], [], [], [], ["海", "天枪龙之影灵衣", "光枪龙之影灵衣", "影灵衣大魔道士"], ["火球"]],
      [[8000, 8000], [], [], [], []]), none, none, none, some ([["辉剑鸟之影灵衣"], ["大地之骑士 盖亚骑士"], [], [], [], [], [],
      [], ["影灵衣的返魂术", "海", "天枪龙之影灵衣", "光枪龙之影灵衣", "影灵衣大魔道士"], ["火球"]], [[8000, 8000], [1200], [0], [2300],
      [800]]), none, some ([["辉剑鸟之影灵衣"], ["神碑之翼 穆宁"], [], [], [], [], [], [], ["影灵衣的返魂术", "海", "天枪龙之影灵衣",
      "光枪龙之影灵衣", "影灵衣大魔道士"], ["火球"]], [[8000, 8000], [1200], [0], [2300], [2000]]), none, none,
      some ([["辉剑鸟之影灵衣"], ["大地之骑士 盖亚骑士"], ["影灵衣的返魂术"], [], ["辉剑鸟之影灵衣"], [], [], [], ["海", "天枪龙之影灵衣", "光枪龙之影灵衣",
      "影灵衣大魔道士"], ["火球"]], [[8000, 8000], [1200], [0], [2300], [800]]), some ([[], [], ["影灵衣大魔道士"], [],
      ["光枪龙之影灵衣"], [], [], [], ["影灵衣的返魂术", "海", "天枪龙之影灵衣", "光枪龙之影灵衣"], ["火球"]], [[8000, 8000], [], [], [], []]),
      some ([[], [], ["天枪龙之影灵衣"], [], ["光枪龙之影灵衣"], [], [], [], ["影灵衣的返魂术", "海", "光枪龙之影灵衣", "影灵衣大魔道士"], ["火球"]],
      [[8000, 8000], [], [], [], []]), none, none, some ([["光枪龙之影灵衣"], [], [], [], [], [], [], [], ["影灵衣的返魂术",
      "海", "天枪龙之影灵衣", "光枪龙之影灵衣", "影灵衣大魔道士"], ["火球"]], [[8000, 8000], [2300], [], [1400], []]),
      some ([["光枪龙之影灵衣"], ["大地之骑士 盖亚骑士", "巨斧袭击者"], [], [], [], [], [], [], ["影灵衣的返魂术", "海", "天枪龙之影灵衣",
      "光枪龙之影灵衣", "影灵衣大魔道士"], ["火球"]], [[8000, 8000], [2300], [2600, 1700], [1400], [800, 1150]]), none, none,
      none] := by decide +kernel

/-- 决战兵器之影灵衣：丢弃它，1 只「影灵衣」怪兽攻守上升 1000，攻击宣言时也能发动，别的怪兽不行，1 回合只能用 1 次；对方场上 1 张里侧表示的卡（怪兽也行）破坏并除外，表侧表示的不行。天枪龙之影灵衣：丢弃它，
1 只「影灵衣」怪兽这个回合不会被战斗和效果破坏；丢弃 1 张「影灵衣」卡（魔法卡也行，别的卡不行），场上 1 张卡破坏，1 回合只能用 1 次 -/
theorem puzzle973_armor_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (h : List Card) (m e : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] }
        { monsters := e, spellTraps := [sakuretsuArmor.toSet, recycle.toFaceUp], deck := [hinotama] };
    let k := nekrozOfDecisiveArmor; let q := nekrozOfGungnir; let y := axeRaider.toMonster;
    let n := special nekrozOfClausolas.toMonster;
    let i := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p;
    let d := mysticalElf.toMonster .faceDown;
    [see (s [k] [n] []) (i 0), see (s [k] [y] []) [.activate 0 (some (.monster .mine 0))],
      see (s [k, k] [n] []) (i 0 ++ [.activate 0 (some (.monster .mine 0))]),
      see (s [k] [n] [y]) (b ++ [.attack 0 (some 0)] ++ i 0 ++ p),
      see (s [] [special k.toMonster] [d]) ([.ignite 0 [] (some (.monster .opp 0))] ++ p),
      see (s [] [special k.toMonster] [d]) ([.ignite 0 [] (some (.spellTrap .opp 0))] ++ p),
      see (s [] [special k.toMonster] [d]) [.ignite 0 [] (some (.spellTrap .opp 1))],
      see (s [] [special k.toMonster] [y]) [.ignite 0 [] (some (.monster .opp 0))],
      see (s [q] [n] [y]) (i 0 ++ b ++ [.attack 0 (some 0)] ++ p ++ p),
      see (s [q, smashingGround] [n] []) (i 0 ++ [.activate 0 none]),
      see (s [q, offeringsToTheDoomed] [n] []) (i 0 ++ i 0),
      see (s [nekrozOfClausolas, hyo] [special q.toMonster] [y]) ([.quick 0 (some (.monster .opp 0)) [0]] ++ p),
      see (s [nekrozCycle, hyo] [special q.toMonster] [y]) ([.quick 0 (some (.spellTrap .opp 1)) [0]] ++ p),
      see (s [nekrozCycle, hyo] [special q.toMonster] [y]) [.quick 0 (some (.monster .opp 0)) [1]],
      see (s [nekrozCycle, nekrozCycle] [special q.toMonster] [y])
        ([.quick 0 (some (.monster .opp 0)) [0]] ++ p ++ [.quick 0 (some (.spellTrap .opp 0)) [0]])] =
    [some ([["辉剑鸟之影灵衣"], [], [], [], ["决战兵器之影灵衣"], [], [], ["炸裂装甲", "再生"], ["海"], ["火球"], [], []], [[8000,
      8000], [2200], [], [3300], []]), none, none, some ([["辉剑鸟之影灵衣"], [], [], [], ["决战兵器之影灵衣"], ["巨斧袭击者"], [],
      ["炸裂装甲", "再生"], ["海"], ["火球"], [], []], [[8000, 7500], [2200], [], [3300], []]), some ([["决战兵器之影灵衣"], [],
      [], [], [], [], [], ["炸裂装甲", "再生"], ["海"], ["火球"], [], ["圣精灵"]], [[8000, 8000], [3300], [], [2300], []]),
      some ([["决战兵器之影灵衣"], ["圣精灵"], [], [], [], [], [], ["再生"], ["海"], ["火球"], [], ["炸裂装甲"]], [[8000, 8000],
      [3300], [800], [2300], [2000]]), none, none, some ([["辉剑鸟之影灵衣"], ["巨斧袭击者"], [], [], ["天枪龙之影灵衣"], [], [],
      ["炸裂装甲", "再生"], ["海"], ["火球"], [], []], [[7500, 8000], [1200], [1700], [2300], [1150]]), none,
      some ([["辉剑鸟之影灵衣"], [], [], [], ["天枪龙之影灵衣", "给死者的供物"], [], [], ["炸裂装甲", "再生"], ["海"], ["火球"], [], []],
      [[8000, 8000], [1200], [], [2300], []]), some ([["天枪龙之影灵衣"], [], ["冰"], [], ["辉剑鸟之影灵衣"], ["巨斧袭击者"], [],
      ["炸裂装甲", "再生"], ["海"], ["火球"], [], []], [[8000, 8000], [2500], [], [1700], []]), some ([["天枪龙之影灵衣"],
      ["巨斧袭击者"], ["冰"], [], ["影灵衣的返魂术"], ["再生"], [], ["炸裂装甲"], ["海"], ["火球"], [], []], [[8000, 8000], [2500],
      [1700], [1700], [1150]]), none, none] := by decide +kernel

/-- 巨石遗物无形态（密码 69003792）的替身：巨石遗物·海基思把它从卡组加入手卡。

导入不了（下降的攻击力看场上仪式怪兽的数量，仪式召唤要正好是等级的 2 倍），这里只写卡名和种类，写成总是不能发动
（`ifControl`：要 99 只怪兽）。 -/
def megalithUnformed : Card :=
  { name := "巨石遗物无形态", kind := .spell .quick .nothing, series := ["Megalith"], ifControl := [{ count := 99 }] }

/-! ## 残局 974：巨石遗物·奥菲尔、巨石遗物·富雷格

自己手卡有巨石遗物·富雷格（攻 2500，8 星；自己场上的怪兽的攻守上升自己墓地的仪式怪兽数量 × 300）、巨石遗物·海基思（4 星，仪式怪兽）和加尔瓦斯（攻 2000，6 星），场上有巨石遗物·奥菲尔（攻 1600，4 星，
仪式怪兽；1 回合 1 次，用包含它的怪兽仪式召唤 1 只仪式怪兽，等级合计在那只的等级以上就行）和巨斧袭击者（攻 1700，4 星）。对方场上有红色独眼巨人（攻 1800）。

解放巨斧袭击者召唤加尔瓦斯，再解放奥菲尔和手卡的海基思，仪式召唤富雷格，墓地有 2 只仪式怪兽，攻击力都上升 600：3100 − 1800 + 2600。不召唤加尔瓦斯的话是 3100 − 1800 + 2300，
解放加尔瓦斯的话墓地只有 1 只仪式怪兽：2800 − 1800 + 2000。 -/

def puzzle974 (lp : Nat) : State :=
  State.setup
    { hand := [megalithPhaleg, megalithHagith, garvas],
      monsters := [special megalithOphiel.toMonster, axeRaider.toMonster] }
    { lp, monsters := [opticlops.toMonster] }

theorem puzzle974_line :
    (puzzle974 3900).isLethal [.summon 2 [1], .pass, .pass, .ignite 0 [] none, .pass, .pass,
      .choose (some (.ritual 0 [1] [0] false)), .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle974_wins : (puzzle974 3900).Wins := by win_search

theorem puzzle974_lp3901 : ¬ (puzzle974 3901).Wins := by no_win_search

/-- 巨石遗物·奥菲尔、巨石遗物·海基思：把包含这张卡的怪兽解放，等级合计在仪式怪兽的等级以上就行（正好 4 星的只解放它自己就行，查克拉那样别的仪式怪兽也行），不把它解放不行，没有够的等级不能发动，
同名的 1 回合只能用 1 次；仪式召唤成功的场合，可以把 1 只「巨石遗物·奥菲尔」以外的「巨石遗物」怪兽、1 张「巨石遗物」魔法·陷阱卡加入手卡 -/
theorem puzzle974_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi, megalithOphiel, megalithPhaleg, megalithUnformed] }
        { deck := [hinotama] };
    let k := megalithOphiel; let q := megalithHagith; let x := megalithPhaleg; let n := special k.toMonster;
    let v := fun (i : Nat) (h f : List Nat) =>
      [Action.ignite 0 [] none, .pass, .pass, .choose (some (.ritual i h f false))];
    let t := [Action.trigger 0 none] ++ p; let y := axeRaider;
    [see (s [x, y] [n]) (v 0 [1] [0]), see (s [x, summonedSkull, petitDragon] [n]) (v 0 [1, 2] []),
      see (s [q] [n]) (v 0 [] [0] ++ t ++ c 3), see (s [q] [n]) (v 0 [] [0] ++ t ++ c 2),
      see (s [chakra, garvas] [n]) (v 0 [1] [0]), see (s [x] [n]) [.ignite 0 [] none],
      see (s [k] [special q.toMonster]) (v 0 [] [0] ++ t ++ c 2),
      see (s [k] [special q.toMonster]) (v 0 [] [0] ++ t ++ c 1),
      see (s [k] [special q.toMonster]) (v 0 [] [0] ++ [.pass]),
      see (s [x, y] [y.toMonster, special q.toMonster])
        ([.ignite 1 [] none, .pass, .pass, .choose (some (.ritual 0 [] [0, 1] false))]),
      see (s [q, k, q] [n]) (v 0 [] [0] ++ [.pass] ++ p ++ v 0 [] [0]),
      see (s [q, k, q] [n]) (v 0 [] [0] ++ [.pass] ++ p ++ v 0 [] [0] ++ [.pass] ++ p ++ [.ignite 0 [] none])] =
    [some ([["巨石遗物·富雷格"], [], [], [], ["巨斧袭击者", "巨石遗物·奥菲尔"], [], [], [], ["海", "巨石遗物·奥菲尔", "巨石遗物·富雷格",
      "巨石遗物无形态"], ["火球"]], [[8000, 8000], [2800], [], [1500], []]), none, some ([["巨石遗物·海基思"], [], ["巨石遗物无形态"],
      [], ["巨石遗物·奥菲尔"], [], [], [], ["海", "巨石遗物·奥菲尔", "巨石遗物·富雷格"], ["火球"]], [[8000, 8000], [1300], [], [2600],
      []]), none, some ([["查克拉"], [], [], [], ["加尔瓦斯", "巨石遗物·奥菲尔"], [], [], [], ["海", "巨石遗物·奥菲尔", "巨石遗物·富雷格",
      "巨石遗物无形态"], ["火球"]], [[8000, 8000], [2450], [], [2000], []]), none, some ([["巨石遗物·奥菲尔"], [],
      ["巨石遗物·富雷格"], [], ["巨石遗物·海基思"], [], [], [], ["海", "巨石遗物·奥菲尔", "巨石遗物无形态"], ["火球"]], [[8000, 8000], [1600],
      [], [2500], []]), none, some ([["巨石遗物·奥菲尔"], [], [], [], ["巨石遗物·海基思"], [], [], [], ["海", "巨石遗物·奥菲尔",
      "巨石遗物·富雷格", "巨石遗物无形态"], ["火球"]], [[8000, 8000], [1600], [], [2500], []]), some ([["巨石遗物·富雷格"], [],
      ["巨斧袭击者"], [], ["巨斧袭击者", "巨石遗物·海基思"], [], [], [], ["海", "巨石遗物·奥菲尔", "巨石遗物·富雷格", "巨石遗物无形态"], ["火球"]],
      [[8000, 8000], [2800], [], [1500], []]), some ([["巨石遗物·奥菲尔"], [], ["巨石遗物·海基思"], [], ["巨石遗物·奥菲尔",
      "巨石遗物·海基思"], [], [], [], ["海", "巨石遗物·奥菲尔", "巨石遗物·富雷格", "巨石遗物无形态"], ["火球"]], [[8000, 8000], [1600], [],
      [2500], []]), none] := by decide +kernel

/-- 巨石遗物·奥曲：自己·对方的主要阶段才能发动，战斗阶段不行；仪式召唤成功的场合，可以抽 1 张，再选 1 张手卡丢弃。巨石遗物·富雷格：丢弃它，用手卡·场上的怪兽仪式召唤 1 只「巨石遗物」仪式怪兽（查克拉不行，
它自己不能当素材），1 回合只能用 1 次；在场上的时候，自己场上的怪兽的攻守上升自己墓地的仪式怪兽数量 × 300 -/
theorem puzzle974_och_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi, hyo] }
        { monsters := [axeRaider.toMonster], deck := [hinotama] };
    let k := megalithOch; let q := megalithPhaleg; let x := megalithHagith; let y := axeRaider;
    let n := special k.toMonster;
    let u := fun (i : Nat) (h f : List Nat) =>
      [Action.quick 0 none, .pass, .pass, .choose (some (.ritual i h f false))];
    let v := fun (i : Nat) (h f : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false))];
    [see (s [q, y] [] [n]) (u 0 [1] [0]), see (s [q, y] [] [n]) (b ++ [.quick 0 none]),
      see (s [k, y] [] [special x.toMonster])
        ([.ignite 0 [] none, .pass, .pass, .choose (some (.ritual 0 [] [0] false)), .trigger 0 none]
          ++ p ++ [.choose (some (.discard [1]))]),
      see (s [k, y] [] [special x.toMonster])
        ([.ignite 0 [] none, .pass, .pass, .choose (some (.ritual 0 [] [0] false)), .trigger 0 none]
          ++ p ++ [.choose (some (.discard [0]))]),
      see (s [q, x, y] [] []) (v 0 [1] []), see (s [q, x] [] [y.toMonster]) (v 0 [] [0]),
      see (s [q, chakra, seiyaryu] [] []) [.activate 0 none],
      see (s [q, q, y, y, x] [] []) (v 0 [1, 2] [] ++ [.activate 0 none]), see (s [q, x] [] []) [.activate 0 none],
      see (s [] [k, x, y] [special q.toMonster, y.toMonster]) [],
      see (s [] [] [special q.toMonster, y.toMonster]) []] =
    [some ([["巨石遗物·富雷格"], ["巨斧袭击者"], [], [], ["巨斧袭击者", "巨石遗物·奥曲"], [], [], [], ["海", "冰"], ["火球"]], [[8000,
      8000], [2800], [1700], [1500], [1150]]), none, some ([["巨石遗物·奥曲"], ["巨斧袭击者"], ["巨斧袭击者"], [], ["巨石遗物·海基思",
      "海"], [], [], [], ["冰"], ["火球"]], [[8000, 8000], [1000], [1700], [2700], [1150]]), some ([["巨石遗物·奥曲"],
      ["巨斧袭击者"], ["海"], [], ["巨石遗物·海基思", "巨斧袭击者"], [], [], [], ["冰"], ["火球"]], [[8000, 8000], [1000], [1700],
      [2700], [1150]]), some ([["巨石遗物·海基思"], ["巨斧袭击者"], [], [], ["巨石遗物·富雷格", "巨斧袭击者"], [], [], [], ["海", "冰"],
      ["火球"]], [[8000, 8000], [1300], [1700], [2600], [1150]]), some ([["巨石遗物·海基思"], ["巨斧袭击者"], [], [],
      ["巨石遗物·富雷格", "巨斧袭击者"], [], [], [], ["海", "冰"], ["火球"]], [[8000, 8000], [1300], [1700], [2600], [1150]]),
      none, none, none, some ([["巨石遗物·富雷格", "巨斧袭击者"], ["巨斧袭击者"], [], [], ["巨石遗物·奥曲", "巨石遗物·海基思", "巨斧袭击者"], [],
      [], [], ["海", "冰"], ["火球"]], [[8000, 8000], [3100, 2300], [1700], [1800, 1750], [1150]]),
      some ([["巨石遗物·富雷格", "巨斧袭击者"], ["巨斧袭击者"], [], [], [], [], [], [], ["海", "冰"], ["火球"]], [[8000, 8000],
      [2500, 1700], [1700], [1200, 1150], [1150]])] := by decide +kernel

/-! ## 残局 975：超战士的萌芽

自己手卡有超战士的萌芽（手卡、卡组各 1 只怪兽送去墓地，光属性和暗属性各 1 只，等级合计正好 8，仪式召唤「混沌战士」仪式怪兽）、超战士 混沌战士（攻 3000，8 星；战斗破坏对方怪兽送去墓地的场合，
给与那只怪兽的原本攻击力的伤害）和紫翠玉龙（攻 2000，光属性，4 星），场上有巨斧袭击者（攻 1700），卡组有红色独眼巨人（暗属性，4 星）和海。对方场上有恶魔召唤（攻 2500）和冰（攻 800）。

紫翠玉龙和红色独眼巨人送去墓地。巨斧袭击者打倒冰，超战士 混沌战士打倒恶魔召唤：900 + 500 + 2500。超战士 混沌战士打倒冰的话是 2200 + 800，巨斧袭击者打不过恶魔召唤。 -/

def puzzle975 (lp : Nat) : State :=
  State.setup
    { hand := [superSoldierSynthesis, blackLusterSoldierSuperSoldier, alexandriteDragon],
      monsters := [axeRaider.toMonster], deck := [opticlops, umi] }
    { lp, monsters := [summonedSkull.toMonster, hyo.toMonster] }

theorem puzzle975_line :
    (puzzle975 3900).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.ritual 0 [1] [] false .hand [4])), .toBattle, .pass, .pass, .attack 0 (some 1), .pass,
      .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass] = true := by decide +kernel

theorem puzzle975_wins : (puzzle975 3900).Wins := by win_search

theorem puzzle975_lp3901 : ¬ (puzzle975 3901).Wins := by no_win_search

/-- 超战士的萌芽：手卡、卡组各 1 只怪兽送去墓地，光属性和暗属性各 1 只，等级合计正好 8，手卡或者墓地 1 只「混沌战士」仪式怪兽仪式召唤；同是手卡的、地属性的、别的仪式怪兽都不行，1 回合只能发动 1 张。超战士的仪式：
解放的等级合计要正好是 8；把墓地的它和 1 只光属性、1 只暗属性怪兽除外，手卡 1 只「混沌战士」仪式怪兽特殊召唤，同是光属性的、别的仪式怪兽、送去墓地的那个回合都不行，1 回合只能用 1 次 -/
theorem puzzle975_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let r := fun (i : Nat) (h f : List Nat) (x : MatSrc) (o : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false x o))];
    let s := fun (h g d : List Card) => State.setup { hand := h, grave := g, deck := d } { deck := [hinotama] };
    let k := superSoldierSynthesis; let z := blackLusterSoldier5405694; let q := superSoldierRitual;
    let x := blackLusterSoldierSuperSoldier; let l := alexandriteDragon; let y := opticlops; let e := axeRaider;
    let w := fun (c : List Nat) => [Action.activateGrave 0 none c] ++ p;
    let f := [Action.choose (some (.hand 0 false))];
    [see (s [k, x, l] [] [y]) (r 0 [1] [] .hand [4]), see (s [k, y] [x] [hyo, l]) (r 0 [0] [] .grave [10]),
      see (s [k, x, l, y] [] [y, l, e]) (r 0 [1] [] .hand [10]), see (s [k, x, l] [] [y, e]) (r 0 [1] [] .hand [10]),
      see (s [k, x, l, y] [] [y]) (r 0 [1, 2] [] .hand []), see (s [k, x, l] [] [hyo]) [.activate 0 none],
      see (s [k, chakra, l] [] [y]) [.activate 0 none], see (s [k, k, z, x, l, l] [] [y, y]) (r 1 [3] [] .hand [4]),
      see (s [k, k, z, x, l, l] [] [y, y]) (r 1 [3] [] .hand [4] ++ [.activate 0 none]),
      see (s [q, x, y, y] [] [umi]) (r 0 [1, 2] [] .hand []), see (s [q, x, y, seiyaryu] [] [umi]) [.activate 0 none],
      see (s [x] [q, l, y] []) (w [0, 1] ++ f), see (s [x] [q, l, l, y] []) [.activateGrave 0 none [0, 1]],
      see (s [chakra] [q, l, y] []) [.activateGrave 0 none [0, 1]],
      see (s [z, x] [q, q, l, l, y, y] []) (w [1, 3] ++ f ++ [.activateGrave 0 none [0, 1]]),
      see (s [q, z, x, y, y] [l, y] [umi]) (r 0 [2, 3] [] .hand [] ++ [.activateGrave 4 none [0, 1]])] =
    [some ([["超战士 混沌战士"], [], [], [], ["紫翠玉龙", "红色独眼巨人", "超战士的萌芽"], [], [], [], [], ["火球"], [], []], [[8000,
      8000], [3000], [], [2500], []]), some ([["超战士 混沌战士"], [], [], [], ["红色独眼巨人", "紫翠玉龙", "超战士的萌芽"], [], [],
      [], ["冰"], ["火球"], [], []], [[8000, 8000], [3000], [], [2500], []]), none, none, none, none, none,
      some ([["混沌战士"], [], ["超战士的萌芽", "超战士 混沌战士", "紫翠玉龙"], [], ["紫翠玉龙", "红色独眼巨人", "超战士的萌芽"], [], [], [],
      ["红色独眼巨人"], ["火球"], [], []], [[8000, 8000], [3000], [], [2500], []]), none, some ([["超战士 混沌战士"], [], [],
      [], ["红色独眼巨人", "红色独眼巨人", "超战士的仪式"], [], [], [], ["海"], ["火球"], [], []], [[8000, 8000], [3000], [], [2500],
      []]), none, some ([["超战士 混沌战士"], [], [], [], [], [], [], [], [], ["火球"], ["超战士的仪式", "紫翠玉龙", "红色独眼巨人"],
      []], [[8000, 8000], [3000], [], [2500], []]), none, none, none, none] := by decide +kernel

/-- 超战士 混沌战士：战斗破坏对方怪兽送去墓地的场合，给与那只怪兽的原本攻击力的伤害（必发）；被战斗或者对方的效果破坏送去墓地的场合，可以从手卡·卡组·墓地把 1 只「暗黑骑士 盖亚」怪兽特殊召唤，别的怪兽不行，
被自己的效果破坏的不行；1 回合只能特殊召唤 1 次 -/
theorem puzzle975_soldier_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let s := fun (h g : List Card) (m e : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi, swiftGaiaTheFierceKnight, axeRaider] }
        { monsters := e, spellTraps := [raigekiBreak.toSet], hand := [hyo], deck := [hinotama] };
    let k := blackLusterSoldierSuperSoldier; let n := special k.toMonster; let y := axeRaider.toMonster;
    let a := [Action.attack 0 (some 0)] ++ p ++ p; let t := [Action.trigger 0 none] ++ p;
    let z := [Action.toBattle, .pass, .activateSet 0 (some (.monster .mine 0)) [0]] ++ p;
    [see (s [] [] [n] [y]) (b ++ a ++ t), see (s [] [] [n] [y]) (b ++ a ++ [.pass]),
      see (s [] [] [n] [gaiaKnightTheForceOfEarth.toMonster .defense]) (b ++ a ++ t),
      see (s [] [] [n] [special gaiaKnightTheForceOfEarth.toMonster .extra]) (b ++ a ++ t),
      see (s [] [] [n] []) (z ++ t ++ [.choose (some (.deck 1 false))]),
      see (s [gaiaTheFierceKnight] [] [n] []) (z ++ t ++ [.choose (some (.hand 0 true))]),
      see (s [] [gaiaTheFierceKnightOrigin] [n] []) (z ++ t ++ [.choose (some (.gy 0 false))]),
      see (s [] [] [n] []) (z ++ t ++ [.choose (some (.deck 2 false))]), see (s [] [] [n] []) (z ++ [.pass]),
      see (s [] [] [n] [ancientGearGolem.toMonster]) (b ++ a ++ t ++ [.choose (some (.deck 1 false))]),
      see (s [offeringsToTheDoomed] [] [n] []) ([.activate 0 (some (.monster .mine 0))] ++ p ++ [.trigger 0 none]),
      see (s [superSoldierRitual, superSoldierRitual, k, k, summonedSkull, garvas, petitDragon, petitDragon] [] [] [])
        ([.activate 0 none, .pass, .pass, .choose (some (.ritual 1 [3, 5] [] false)), .activate 0 none])] =
    [some ([["超战士 混沌战士"], [], [], ["冰"], [], ["巨斧袭击者"], [], ["雷破"], ["海", "疾风之暗黑骑士 盖亚", "巨斧袭击者"], ["火球"]],
      [[8000, 5000], [3000], [], [2500], []]), none, some ([["超战士 混沌战士"], [], [], ["冰"], [], ["大地之骑士 盖亚骑士"], [],
      ["雷破"], ["海", "疾风之暗黑骑士 盖亚", "巨斧袭击者"], ["火球"]], [[8000, 5400], [3000], [], [2500], []]),
      some ([["超战士 混沌战士"], [], [], ["冰"], [], ["大地之骑士 盖亚骑士"], [], ["雷破"], ["海", "疾风之暗黑骑士 盖亚", "巨斧袭击者"], ["火球"]],
      [[8000, 5000], [3000], [], [2500], []]), some ([["疾风之暗黑骑士 盖亚"], [], [], [], ["超战士 混沌战士"], ["冰", "雷破"], [],
      [], ["海", "巨斧袭击者"], ["火球"]], [[8000, 8000], [2300], [], [2100], []]), some ([["暗黑骑士 盖亚"], [], [], [],
      ["超战士 混沌战士"], ["冰", "雷破"], [], [], ["海", "疾风之暗黑骑士 盖亚", "巨斧袭击者"], ["火球"]], [[8000, 8000], [2300], [],
      [2100], []]), some ([["暗黑骑士 盖亚本源"], [], [], [], ["超战士 混沌战士"], ["冰", "雷破"], [], [], ["海", "疾风之暗黑骑士 盖亚",
      "巨斧袭击者"], ["火球"]], [[8000, 8000], [1600], [], [1200], []]), none, some ([[], [], [], [], ["超战士 混沌战士"],
      ["冰", "雷破"], [], [], ["海", "疾风之暗黑骑士 盖亚", "巨斧袭击者"], ["火球"]], [[8000, 8000], [], [], [], []]),
      some ([["疾风之暗黑骑士 盖亚"], [], [], ["冰"], ["超战士 混沌战士"], ["古代的机械巨人"], [], ["雷破"], ["海", "巨斧袭击者"], ["火球"]],
      [[8000, 8000], [2300], [], [2100], []]), none, none] := by decide +kernel

/-- 混沌形态：仪式召唤「混沌」仪式怪兽，解放的代替，可以把自己墓地的青眼白龙、黑魔术师除外（宇宙女王不行），和手卡、场上的怪兽一起用也行，等级合计要正好相同；查克拉、不是仪式怪兽的混沌战士 -开辟的使者- 不行 -/
theorem puzzle975_form_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let r := fun (i : Nat) (h f : List Nat) (x : MatSrc) (o : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false x o))];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi] } { deck := [hinotama] };
    let k := chaosForm; let q := blackLusterSoldierSuperSoldier; let x := magicianOfBlackChaos;
    let a := blueEyesWhiteDragon; let m := darkMagician; let l := ancientJar;
    [see (s [k, q] [a] []) (r 0 [] [] .hand [1]), see (s [k, x, l] [m] []) (r 0 [1] [] .hand [1]),
      see (s [k, x] [m] [l.toMonster]) (r 0 [] [0] .hand [1]), see (s [k, x, a] [] []) (r 0 [1] [] .hand []),
      see (s [k, q, axeRaider, l] [cosmoQueen, m] []) (r 0 [] [] .hand [1]),
      see (s [k, x, l] [m, a] []) (r 0 [1] [] .hand [7]), see (s [k, chakra, seiyaryu] [m] []) [.activate 0 none],
      see (s [k, blackLusterSoldierEnvoyOfTheBeginning, a] [] []) [.activate 0 none]] =
    [some ([["超战士 混沌战士"], [], [], [], ["混沌形态"], [], [], [], ["海"], ["火球"], ["青眼白龙"], []], [[8000, 8000], [3000],
      [], [2500], []]), some ([["黑混沌之魔术师"], [], [], [], ["太古之壶", "混沌形态"], [], [], [], ["海"], ["火球"], ["黑魔术师"],
      []], [[8000, 8000], [2800], [], [2600], []]), some ([["黑混沌之魔术师"], [], [], [], ["太古之壶", "混沌形态"], [], [],
      [], ["海"], ["火球"], ["黑魔术师"], []], [[8000, 8000], [2800], [], [2600], []]), some ([["黑混沌之魔术师"], [], [], [],
      ["青眼白龙", "混沌形态"], [], [], [], ["海"], ["火球"], [], []], [[8000, 8000], [2800], [], [2600], []]), none, none,
      none, none] := by decide +kernel

end YuGiOh.Puzzles
