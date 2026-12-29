import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 976～1000

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 976：电子化天使-韦驮天-

自己手卡有机械天使的绝对仪式（仪式召唤「电子化天使」仪式怪兽，解放的代替，可以让自己墓地的天使族、战士族怪兽回到卡组，等级合计要正好相同）和电子化天使-弁天-（攻 1800，6 星；战斗破坏怪兽送去墓地的场合，
给与那只怪兽的原本守备力的伤害），场上有电子化天使-韦驮天-（攻 1600，6 星；被解放的场合，自己场上的全部仪式怪兽的攻守上升 1000）和另一只电子化天使-弁天-，墓地有 2 只冰（战士族，3 星）。对方场上有精灵剑士
（攻 1400，守 1200）。

解放韦驮天仪式召唤弁天，2 只弁天的攻击力都是 2800：1400 + 1200 + 2800。让 2 只冰回到卡组、把韦驮天留下来的话是 400 + 1200 + 1800 + 1600。 -/

def puzzle976 (lp : Nat) : State :=
  State.setup
    { hand := [machineAngelAbsoluteRitual, cyberAngelBenten], grave := [hyo, hyo],
      monsters := [special cyberAngelIdaten.toMonster, special cyberAngelBenten.toMonster] }
    { lp, monsters := [celticGuardian.toMonster] }

theorem puzzle976_line :
    (puzzle976 5400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [] [0] false)),
      .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle976_wins : (puzzle976 5400).Wins := by win_search

theorem puzzle976_lp5401 : ¬ (puzzle976 5401).Wins := by no_win_search

/-- 机械天使的绝对仪式：解放的代替，可以让自己墓地的天使族、战士族怪兽回到卡组（恶魔族、龙族不行），和手卡、场上的怪兽一起用也行，等级合计要正好相同。电子化天使-韦驮天-：仪式召唤成功的场合，
可以把卡组或者墓地 1 张仪式魔法卡加入手卡（刚用完的也行，怪兽不行，也可以不发动）；被解放的场合（代价也行，仪式召唤的素材也行），可以让自己场上的全部仪式怪兽攻守上升 1000，没有仪式怪兽不能发动 -/
theorem puzzle976_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let r := fun (i : Nat) (h f : List Nat) (x : MatSrc) (o : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false x o))];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi, machineAngelAbsoluteRitual, hyo] }
        { lp := 8000, deck := [hinotama] };
    let k := machineAngelAbsoluteRitual; let q := cyberAngelIdaten; let x := cyberAngelBenten; let i := hyo;
    let f := happyLover; let t := [Action.trigger 0 none] ++ p; let n := special q.toMonster;
    let c0 := cannonSoldier.toMonster;
    [see (s [k, x] [i, i] []) (r 0 [] [] .hand [1, 7]),
      see (s [k, x, dunamesDarkWitch] [f] []) (r 0 [1] [] .hand [1]),
      see (s [k, x, i, i] [opticlops, petitDragon] []) (r 0 [] [] .hand [1, 7]),
      see (s [k, x] [f, i] [summonedSkull.toMonster]) (r 0 [] [0] .hand []),
      see (s [k, x] [f, i] [axeRaider.toMonster]) (r 0 [] [0] .hand [7]),
      see (s [k, chakra, seiyaryu] [] []) [.activate 0 none],
      see (s [k, q, garvas] [] []) (r 0 [1] [] .hand [] ++ t ++ c 1),
      see (s [k, q, garvas] [] []) (r 0 [1] [] .hand [] ++ t ++ [.choose (some (.gy 1 false))]),
      see (s [k, q, garvas] [] []) (r 0 [1] [] .hand [] ++ t ++ c 2),
      see (s [k, q, garvas] [] []) (r 0 [1] [] .hand [] ++ [.pass]),
      see (s [] [] [c0, n, special x.toMonster]) ([.ignite 0 [1] none] ++ p ++ t),
      see (s [] [] [c0, n, special x.toMonster]) ([.ignite 0 [1] none] ++ p ++ [.pass]),
      see (s [] [] [c0, n, axeRaider.toMonster]) ([.ignite 0 [1] none] ++ p ++ [.trigger 0 none]),
      see (s [k, x] [] [n]) (r 0 [] [0] .hand [] ++ t)] =
    [some ([["电子化天使-弁天-"], [], [], [], ["机械天使的绝对仪式"], [], [], [], ["海", "机械天使的绝对仪式", "冰", "冰", "冰"], ["火球"]],
      [[8000, 8000], [1800], [], [1500], []]), some ([["电子化天使-弁天-"], [], [], [], ["神力女武神", "机械天使的绝对仪式"], [], [],
      [], ["海", "机械天使的绝对仪式", "冰", "幸福恋人"], ["火球"]], [[8000, 8000], [1800], [], [1500], []]), none,
      some ([["电子化天使-弁天-"], [], [], [], ["幸福恋人", "冰", "恶魔召唤", "机械天使的绝对仪式"], [], [], [], ["海", "机械天使的绝对仪式", "冰"],
      ["火球"]], [[8000, 8000], [1800], [], [1500], []]), none, none, some ([["电子化天使-韦驮天-"], [], ["机械天使的绝对仪式"],
      [], ["加尔瓦斯", "机械天使的绝对仪式"], [], [], [], ["海", "冰"], ["火球"]], [[8000, 8000], [1600], [], [2000], []]),
      some ([["电子化天使-韦驮天-"], [], ["机械天使的绝对仪式"], [], ["加尔瓦斯"], [], [], [], ["海", "机械天使的绝对仪式", "冰"], ["火球"]],
      [[8000, 8000], [1600], [], [2000], []]), none, some ([["电子化天使-韦驮天-"], [], [], [], ["加尔瓦斯", "机械天使的绝对仪式"],
      [], [], [], ["海", "机械天使的绝对仪式", "冰"], ["火球"]], [[8000, 8000], [1600], [], [2000], []]), some ([["加农炮兵",
      "电子化天使-弁天-"], [], [], [], ["电子化天使-韦驮天-"], [], [], [], ["海", "机械天使的绝对仪式", "冰"], ["火球"]], [[8000, 7500],
      [1400, 2800], [], [1300, 2500], []]), some ([["加农炮兵", "电子化天使-弁天-"], [], [], [], ["电子化天使-韦驮天-"], [], [],
      [], ["海", "机械天使的绝对仪式", "冰"], ["火球"]], [[8000, 7500], [1400, 1800], [], [1300, 1500], []]), none,
      some ([["电子化天使-弁天-"], [], [], [], ["电子化天使-韦驮天-", "机械天使的绝对仪式"], [], [], [], ["海", "机械天使的绝对仪式", "冰"],
      ["火球"]], [[8000, 8000], [2800], [], [2500], []])] := by decide +kernel

/-! ## 残局 977：高等仪式术、高尚仪式术

自己手卡有高等仪式术（用卡组的通常怪兽当素材）、高尚仪式术（用手卡的通常怪兽当素材，从卡组仪式召唤，都要等级合计正好相同）、查克拉（攻 2450，7 星）、巨斧袭击者（攻 1700，4 星）和冰（3 星），卡组有牛头人（4 星）、
龙僵尸（3 星）和要塞鲸（攻 2350，7 星）。对方场上有红色独眼巨人（攻 1800）。

用卡组的牛头人和龙僵尸仪式召唤查克拉，再用手卡的巨斧袭击者和冰仪式召唤要塞鲸：2450 − 1800 + 2350。通常召唤巨斧袭击者的话是 2450 − 1800 + 1700。 -/

def puzzle977 (lp : Nat) : State :=
  State.setup
    { hand := [advancedRitualArt, highRitualArt, chakra, axeRaider, hyo],
      deck := [battleOx, dragonZombie, fortressWhale] }
    { lp, monsters := [opticlops.toMonster] }

theorem puzzle977_line :
    (puzzle977 3000).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.ritual 1 [] [] false .hand [4, 10])), .activate 0 none, .pass, .pass,
      .choose (some (.ritual 0 [0, 1] [] false .deck)), .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle977_wins : (puzzle977 3000).Wins := by win_search

theorem puzzle977_lp3001 : ¬ (puzzle977 3001).Wins := by no_win_search

/-- 高等仪式术：用卡组的通常怪兽当素材送去墓地，等级合计要正好相同，效果怪兽、手卡的怪兽不行。高尚仪式术：用手卡的通常怪兽，从卡组仪式召唤，效果怪兽、场上的怪兽、等级合计超过的不行，手卡有仪式怪兽、
卡组没有正好的仪式怪兽不能发动，1 回合只能发动 1 张 -/
theorem puzzle977_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let r := fun (i : Nat) (h f : List Nat) (x : MatSrc) (o : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false x o))];
    let s := fun (h d : List Card) (m : List Monster) => State.setup
      { hand := h, deck := d, monsters := m } { deck := [hinotama] };
    let k := advancedRitualArt; let q := highRitualArt; let x := chakra; let y := axeRaider; let z := hyo;
    let e := [umi, chakra, fortressWhale];
    [see (s [k, x] [umi, y, z, opticlops] []) (r 0 [] [] .hand [10, 16]),
      see (s [k, x] [umi, y, z, cannonSoldier] []) (r 0 [] [] .hand [16, 22]),
      see (s [k, x] [umi, y, z, opticlops] []) (r 0 [] [] .hand [10, 22]),
      see (s [k, x, z] [umi, y, z] []) (r 0 [1] [] .hand [10]), see (s [k, x] [umi, y] []) [.activate 0 none],
      see (s [k, axeRaider] [umi, y, z] []) [.activate 0 none],
      see (s [q, y, z] e []) (r 1 [0, 1] [] .deck []), see (s [q, cannonSoldier, z, y] e []) (r 1 [0, 1] [] .deck []),
      see (s [q, y, z] e [y.toMonster]) (r 1 [1] [0] .deck []),
      see (s [q, y, z, x] [umi, zeraTheMant] []) [.activate 0 none],
      see (s [q, y, z, y] e []) (r 1 [0, 2] [] .deck []),
      see (s [q, q, y, z, y, z] (e ++ e) []) (r 1 [1, 2] [] .deck [] ++ [.activate 0 none])] =
    [some ([["查克拉"], [], [], [], ["巨斧袭击者", "冰", "高等仪式术"], [], [], [], ["海", "红色独眼巨人"], ["火球"]], [[8000, 8000],
      [2450], [], [2000], []]), none, none, none, none, none, some ([["查克拉"], [], [], [], ["巨斧袭击者", "冰",
      "高尚仪式术"], [], [], [], ["海", "要塞鲸"], ["火球"]], [[8000, 8000], [2450], [], [2000], []]), none, none, none,
      none, none] := by decide +kernel

/-! ## 残局 978：光子龙降临

自己手卡有光子龙降临（仪式召唤光子龙之圣骑士，解放的等级合计要正好是 4；把墓地的它除外，再把墓地等级合计正好 4 的怪兽除外，也能仪式召唤）、2 只光子龙之圣骑士（攻 1900，4 星）和巨斧袭击者（攻 1700，4 星），
场上有精灵剑士（攻 1400，4 星）。对方场上有冰（攻 800）。

解放精灵剑士，再把墓地的光子龙降临和精灵剑士除外，2 只光子龙之圣骑士都出来，通常召唤巨斧袭击者：1900 × 2 + 1700 − 800。解放手卡的巨斧袭击者的话是 1900 × 2 + 1400 − 800。 -/

def puzzle978 (lp : Nat) : State :=
  State.setup
    { hand := [luminousDragonRitual, paladinOfPhotonDragon, paladinOfPhotonDragon, axeRaider],
      monsters := [celticGuardian.toMonster], deck := [umi, umi] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle978_line :
    (puzzle978 4700).isLethal [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [] [0] false)),
      .activateGrave 1 none, .pass, .pass, .choose (some (.ritual 0 [] [] false .hand [1])), .summon 0 [],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle978_wins : (puzzle978 4700).Wins := by win_search

theorem puzzle978_lp4701 : ¬ (puzzle978 4701).Wins := by no_win_search

/-- 光子龙降临：等级合计要正好是 4；把墓地的它除外，再把墓地等级合计正好 4 的怪兽除外，手卡 1 只光子龙之圣骑士仪式召唤，刚用完的那张马上就能用，不够 4 星的、别的仪式怪兽不行。世界不灭：只能解放场上的怪兽
（等级合计超过也行），手卡的不行；让墓地的它回到卡组，1 张世界末日加入手卡，之后可以把墓地 1 只破灭之女神 露茵或者终焉之王 迪米斯加入手卡，也可以不选，没有也行，卡组没有世界末日不能发动，送去墓地的那个回合不能发动 -/
theorem puzzle978_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let r := fun (i : Nat) (h f : List Nat) (x : MatSrc) (o : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false x o))];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h g d : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, deck := d, monsters := m } { deck := [hinotama] };
    let k := luminousDragonRitual; let q := paladinOfPhotonDragon; let y := axeRaider; let x := cycleOfTheWorld;
    let u := ruinQueenOfOblivion; let v := demiseKingOfArmageddon; let e := endOfTheWorld;
    let w := fun (o : List Nat) =>
      [Action.activateGrave 0 none, .pass, .pass, .choose (some (.ritual 0 [] [] false .hand o))];
    let z := [Action.activateGrave 0 none] ++ p;
    [see (s [k, q, y] [] [umi] []) (r 0 [1] [] .hand []),
      see (s [k, q, summonedSkull] [] [umi] []) [.activate 0 none], see (s [q] [k, y] [umi] []) (w [1]),
      see (s [q] [k, petitDragon, umi, petitDragon] [umi] []) (w [1, 13]), see (s [q] [k, hyo, y] [umi] []) (w [1]),
      see (s [q, y] [k, hyo] [umi] []) [.activateGrave 0 none],
      see (s [chakra] [k, seiyaryu] [umi] []) [.activateGrave 0 none],
      see (s [k, q, q, y] [] [umi] []) (r 0 [2] [] .hand []
        ++ [.activateGrave 1 none, .pass, .pass, .choose (some (.ritual 0 [] [] false .hand [1]))]),
      see (s [x, u] [] [umi] [cosmoQueen.toMonster]) (r 0 [] [0] .hand []),
      see (s [x, v] [] [umi] [summonedSkull.toMonster, y.toMonster]) (r 0 [] [0, 1] .hand []),
      see (s [x, u, cosmoQueen] [] [umi] []) [.activate 0 none],
      see (s [] [x, u, v] [umi, e] []) (z ++ c 1 ++ [.choose (some (.gy 1 false))]),
      see (s [] [x, u] [umi, e] []) (z ++ c 1 ++ [.choose none]), see (s [] [x, hyo] [umi, e] []) (z ++ c 1),
      see (s [] [x, u] [umi] []) [.activateGrave 0 none],
      see (s [x, u] [v] [umi, e] [cosmoQueen.toMonster]) (r 0 [] [0] .hand [] ++ [.activateGrave 2 none])] =
    [some ([["光子龙之圣骑士"], [], [], [], ["巨斧袭击者", "光子龙降临"], [], [], [], ["海"], ["火球"], [], []], [[8000, 8000],
      [1900], [], [800], []]), none, some ([["光子龙之圣骑士"], [], [], [], [], [], [], [], ["海"], ["火球"], ["光子龙降临",
      "巨斧袭击者"], []], [[8000, 8000], [1900], [], [800], []]), some ([["光子龙之圣骑士"], [], [], [], ["海"], [], [], [],
      ["海"], ["火球"], ["光子龙降临", "小龙", "小龙"], []], [[8000, 8000], [1900], [], [800], []]), none, none, none,
      some ([["光子龙之圣骑士", "光子龙之圣骑士"], [], [], [], [], [], [], [], ["海"], ["火球"], ["光子龙降临", "巨斧袭击者"], []], [[8000,
      8000], [1900, 1900], [], [800, 800], []]), some ([["破灭之女神 露茵"], [], [], [], ["宇宙女王", "世界不灭"], [], [], [],
      ["海"], ["火球"], [], []], [[8000, 8000], [2300], [], [2000], []]), some ([["终焉之王 迪米斯"], [], [], [], ["恶魔召唤",
      "巨斧袭击者", "世界不灭"], [], [], [], ["海"], ["火球"], [], []], [[8000, 8000], [2400], [], [2000], []]), none,
      some ([[], [], ["世界末日", "终焉之王 迪米斯"], [], ["破灭之女神 露茵"], [], [], [], ["海", "世界不灭"], ["火球"], [], []], [[8000,
      8000], [], [], [], []]), some ([[], [], ["世界末日"], [], ["破灭之女神 露茵"], [], [], [], ["海", "世界不灭"], ["火球"], [],
      []], [[8000, 8000], [], [], [], []]), some ([[], [], ["世界末日"], [], ["冰"], [], [], [], ["海", "世界不灭"],
      ["火球"], [], []], [[8000, 8000], [], [], [], []]), none, none] := by decide +kernel

/-- 相剑师-莫邪（密码 20001443）的替身：白之圣女 艾克莉西娅把它从手卡·卡组特殊召唤。

导入不了（给对方看手卡的代价），这里只写卡名和数值。 -/
def swordsoulOfMoYe : Card :=
  { name := "相剑师-莫邪", kind := .monster { level := 4, atk := 1700, dfn := 1800, race := .wyrm, attr := .water },
    series := ["Swordsoul"] }

/-! ## 残局 979：大邪神 雷瑟夫

自己手卡有大邪神的仪式（仪式召唤大邪神 雷瑟夫，解放的等级合计要在 8 以上）、大邪神 雷瑟夫（攻 2500，8 星；1 回合 1 次，丢弃 1 张魔法卡，得到对方场上 1 只怪兽的控制权）、宇宙女王（8 星）、火球
（给与 500 伤害）和再生。对方场上有古代的机械巨人（攻 3000）和冰（攻 800）。

解放宇宙女王，丢弃再生得到古代的机械巨人，火球直接发动：2500 − 800 + 3000 + 500。丢弃火球的话少 500。 -/

def puzzle979 (lp : Nat) : State :=
  State.setup
    { hand := [finalRitualOfTheAncients, reshefTheDarkBeing, cosmoQueen, hinotama, recycle] }
    { lp, monsters := [ancientGearGolem.toMonster, hyo.toMonster] }

theorem puzzle979_line :
    (puzzle979 5200).isLethal [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [1] [] false)),
      .activate 0 none, .pass, .pass, .ignite 0 [0] (some (.take .opp 0 .main)), .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle979_wins : (puzzle979 5200).Wins := by win_search

theorem puzzle979_lp5201 : ¬ (puzzle979 5201).Wins := by no_win_search

/-- 大邪神 雷瑟夫：丢弃 1 张魔法卡（怪兽、陷阱卡不行），得到对方场上 1 只怪兽（里侧守备表示的也行）的控制权，1 回合只能用 1 次。合成狼人：给与对方战斗伤害时，给与自己墓地的通常怪兽数量 × 200 的伤害，
没有通常怪兽、没有战斗伤害的时候没有 -/
theorem puzzle979_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine]);
    let p := [Action.pass, .pass];
    let r := fun (i : Nat) (h f : List Nat) (x : MatSrc) (o : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false x o))];
    let b := [Action.toBattle] ++ p;
    let s := fun (h g : List Card) (m e : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi] } { monsters := e, deck := [hinotama] };
    let k := reshefTheDarkBeing; let q := lycanthrope; let n := special k.toMonster; let y := axeRaider.toMonster;
    let u := fun (j : Nat) => [Action.ignite 0 [0] (some (.take .opp j .main))] ++ p;
    let a := [Action.attack 0 none] ++ p ++ p; let t := [Action.trigger 0 none] ++ p;
    [see (s [finalRitualOfTheAncients, k, cosmoQueen] [] [] []) (r 0 [1] [] .hand []),
      see (s [synthesisSpell, q, garvas] [] [] []) (r 0 [1] [] .hand []), see (s [hinotama] [] [n] [y]) (u 0),
      see (s [recycle] [] [n] [mysticalElf.toMonster .faceDown]) (u 0),
      see (s [hyo] [] [n] [y]) [.ignite 0 [0] (some (.take .opp 0 .main))],
      see (s [sakuretsuArmor] [] [n] [y]) [.ignite 0 [0] (some (.take .opp 0 .main))],
      see (s [hinotama, hinotama] [] [n] [y, y]) (u 0 ++ [.ignite 0 [0] (some (.take .opp 0 .main))]),
      see (s [] [hyo, axeRaider, cannonSoldier, umi] [special q.toMonster] []) (b ++ a ++ t),
      see (s [] [umi] [special q.toMonster] []) (b ++ a ++ t),
      see (s [] [hyo] [special q.toMonster] [y]) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ t),
      see (s [] [hyo] [special q.toMonster] [mysticalElf.toMonster .defense]) (b ++ [.attack 0 (some 0)]
        ++ p ++ p ++ [.trigger 0 none])] =
    [some ([["大邪神 雷瑟夫"], [], [], [], ["宇宙女王", "大邪神的仪式"], [], [], []], [[8000, 8000], [2500], [], [1500]]),
      some ([["合成狼人"], [], [], [], ["加尔瓦斯", "合成魔术"], [], [], []], [[8000, 8000], [2400], [], [1800]]),
      some ([["大邪神 雷瑟夫", "巨斧袭击者"], [], [], [], ["火球"], [], [], []], [[8000, 8000], [2500, 1700], [], [1500,
      1150]]), some ([["大邪神 雷瑟夫", "圣精灵"], [], [], [], ["再生"], [], [], []], [[8000, 8000], [2500, 800], [],
      [1500, 2000]]), none, none, none, some ([["合成狼人"], [], [], [], ["冰", "巨斧袭击者", "加农炮兵", "海"], [], [], []],
      [[8000, 5200], [2400], [], [1800]]), some ([["合成狼人"], [], [], [], ["海"], [], [], []], [[8000, 5600],
      [2400], [], [1800]]), some ([["合成狼人"], [], [], [], ["冰"], ["巨斧袭击者"], [], []], [[8000, 7100], [2400], [],
      [1800]]), none] := by decide +kernel

/-- 白之圣女 艾克莉西娅：把自己解放，从手卡·卡组把 1 只「相剑」怪兽或者 1 只阿不思的落胤特殊召唤，别的怪兽不行 -/
theorem puzzle979_ecclesia_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [axeRaider, fallenOfAlbaz, swordsoulOfMoYe, umi, seiyaryu] }
        { monsters := [axeRaider.toMonster, axeRaider.toMonster], deck := [hinotama] };
    let n := incredibleEcclesiaTheVirtuous.toMonster; let u := [Action.quick 0 none [0]] ++ p;
    [see (s [] [n]) (u ++ c 1), see (s [] [n]) (u ++ c 2), see (s [] [n]) (u ++ c 0), see (s [] [n]) (u ++ c 4),
      see (s [fallenOfAlbaz] [n]) (u ++ [.choose (some (.hand 0 true))]),
      see (s [seiyaryu] [n]) (u ++ [.choose (some (.hand 0 false))])] =
    [some ([["阿不思的落胤"], ["巨斧袭击者", "巨斧袭击者"], [], [], ["白之圣女 艾克莉西娅"], [], [], [], ["巨斧袭击者", "相剑师-莫邪", "海", "圣夜龙"],
      ["火球"]], [[8000, 8000], [1800], [1700, 1700], [0], [1150, 1150]]), some ([["相剑师-莫邪"], ["巨斧袭击者", "巨斧袭击者"],
      [], [], ["白之圣女 艾克莉西娅"], [], [], [], ["巨斧袭击者", "阿不思的落胤", "海", "圣夜龙"], ["火球"]], [[8000, 8000], [1700],
      [1700, 1700], [1800], [1150, 1150]]), none, none, some ([["阿不思的落胤"], ["巨斧袭击者", "巨斧袭击者"], [], [],
      ["白之圣女 艾克莉西娅"], [], [], [], ["巨斧袭击者", "阿不思的落胤", "相剑师-莫邪", "海", "圣夜龙"], ["火球"]], [[8000, 8000], [1800],
      [1700, 1700], [0], [1150, 1150]]), none] := by decide +kernel

/-! ## 残局 980：合成狼人

自己手卡有合成魔术（仪式召唤合成狼人，解放的等级合计要在 6 以上）、合成狼人（攻 2400，6 星；给与对方战斗伤害时，给与自己墓地的通常怪兽数量 × 200 的伤害）和小龙（2 星，通常怪兽），场上有巨斧袭击者（攻 1700，
4 星，通常怪兽）和加农炮兵（攻 1400，4 星；可以把自己场上 1 只怪兽解放，给与 500 伤害），墓地有 2 只冰。对方场上有精灵剑士（攻 1400）。

解放巨斧袭击者和小龙，墓地有 4 只通常怪兽。合成狼人打倒精灵剑士，加农炮兵直接攻击，主要阶段 2 都解放：1000 + 800 + 1400 + 2 × 500。解放加农炮兵和小龙的话是 1000 + 600 + 1700。 -/

def puzzle980 (lp : Nat) : State :=
  State.setup
    { hand := [synthesisSpell, lycanthrope, petitDragon], monsters := [axeRaider.toMonster, cannonSoldier.toMonster],
      grave := [hyo, hyo] }
    { lp, monsters := [celticGuardian.toMonster] }

theorem puzzle980_line :
    (puzzle980 4200).isLethal [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [1] [0] false)),
      .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .toMain2, .ignite 0 [1] none, .pass, .pass,
      .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

theorem puzzle980_wins : (puzzle980 4200).Wins := by win_search

theorem puzzle980_lp4201 : ¬ (puzzle980 4201).Wins := by no_win_search

/-- 写着「1 回合只能发动 1 张」的卡，发动被无效的话不算发动过，另一张还能发动（永火妄想、暗黑界的傀儡，它们在墓地还有别的效果）；写着「这个卡名的①的效果 1 回合只能使用 1 次」的影灵衣的返魂术，发动被无效也算用过了 -/
theorem puzzle980_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m,
        deck := [umi, infernityArcher, infernityBeast, nekrozMirror, nekrozCycle] }
      { deck := [hinotama], hand := [umi], grave := [hyo, hyo, hyo], spellTraps := [magicJammer.toSet] };
    let k := infernityParanoia; let q := darkWorldPuppetry; let x := nekrozCycle; let y := infernityKnight.toMonster;
    let j := [Action.activateSet 0 none [0]] ++ p; let g := Action.activate 0 (some (.graves [] [0]));
    [see (s [k, k] [] [y, y])
        ([.activate 0 none [0]] ++ j ++ [.activate 0 none [0]] ++ p ++ [.choose (some (.deck 2 false))]),
      see (s [k, k] [] [y, y])
        ([.activate 0 none [0]] ++ p ++ [.choose (some (.deck 2 false)), .activate 0 none [1]]),
      see (s [q, q, opticlops] [] [y]) ([g] ++ j ++ [g] ++ p ++ [.choose (some (.discard [0]))]),
      see (s [q, q, opticlops, opticlops] [] [y]) ([g] ++ p ++ [.choose (some (.discard [1])), g]),
      see (s [x, x, nekrozOfClausolas, hyo] [] []) ([.activate 0 none] ++ j),
      see (s [x, x, nekrozOfClausolas, hyo] [] []) ([.activate 0 none] ++ j ++ [.activate 0 none])] =
    [some ([["永火兽"], [], [], [], ["永火骑士", "永火妄想", "永火骑士", "永火妄想"], ["冰", "冰", "冰", "海", "魔法干扰阵"], [], [], ["海",
      "永火弓手", "影灵衣的降魔镜", "影灵衣的返魂术"], ["火球"], [], []], [[8000, 8000], [1600], [], [1200], []]), none,
      some ([["永火骑士"], [], [], [], ["暗黑界的傀儡", "暗黑界的傀儡", "红色独眼巨人"], ["冰", "冰", "海", "魔法干扰阵"], [], [], ["海",
      "永火弓手", "永火兽", "影灵衣的降魔镜", "影灵衣的返魂术"], ["火球"], [], ["冰"]], [[8000, 8000], [1400], [], [400], []]), none,
      some ([[], [], ["影灵衣的返魂术", "辉剑鸟之影灵衣", "冰"], [], ["影灵衣的返魂术"], ["冰", "冰", "冰", "海", "魔法干扰阵"], [], [], ["海",
      "永火弓手", "永火兽", "影灵衣的降魔镜", "影灵衣的返魂术"], ["火球"], [], []], [[8000, 8000], [], [], [], []]), none] := by decide +kernel

/-- 恐啡肽狂龙领域也写着「1 回合只能发动 1 张」：发动被无效的话，另一张还能发动 -/
theorem puzzle980_domain_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (l : List SetCard) => State.setup
      { deck := [umi, dinomorphiaTherizia, dinomorphiaDiplos, dinomorphiaTherizia, dinomorphiaDiplos],
        extra := [dinomorphiaStealthbergia, dinomorphiaStealthbergia],
        spellTraps := [dinomorphiaDomain.toSet, dinomorphiaDomain.toSet] } { deck := [hinotama], spellTraps := l };
    let z := sevenToolsOfTheBandit.toSet; let f := [Action.choose (some (.fusion 0 [] [] false .main [10, 16]))];
    [see (s [z]) ([.activateSet 0 none, .activateSet 0 none] ++ p ++ [.activateSet 0 none] ++ p ++ f),
      see (s []) ([.activateSet 0 none] ++ p ++ f ++ [.activateSet 0 none])] =
    [some ([["恐啡肽狂龙·乔斯坦伯格隐形翼龙"], [], [], [], ["恐啡肽狂龙领域", "恐啡肽狂龙·镰刀龙", "恐啡肽狂龙·梁龙", "恐啡肽狂龙领域"], ["盗贼的七道具"],
      [], [], ["海", "恐啡肽狂龙·镰刀龙", "恐啡肽狂龙·梁龙"], ["火球"], [], []], [[2000, 7000], [0], [], [2500], []]),
      none] := by decide +kernel

end YuGiOh.Puzzles
