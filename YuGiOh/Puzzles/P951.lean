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

end YuGiOh.Puzzles
