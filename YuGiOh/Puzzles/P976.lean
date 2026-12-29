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

/-! ## 残局 981：激昂的牛头人

自己手卡有激昂的牛头人（攻 1700；自己的兽族、兽战士族、鸟兽族怪兽向守备表示怪兽攻击的场合，给与对方超过那个守备力的数值的战斗伤害）和双生精灵（攻 1900，魔法师族），场上有幻之狮鹫（攻 2000，鸟兽族）和牛头人（攻 1700，
兽战士族）。对方场上有守备表示的大型肉畜（守 600）。

通常召唤激昂的牛头人，谁打倒大型肉畜都能给与超过守备力的伤害：2000 + 1700 + 1700 − 600。通常召唤双生精灵的话，打倒大型肉畜的牛头人不给与伤害：2000 + 1900。 -/

def puzzle981 (lp : Nat) : State :=
  State.setup
    { hand := [enragedBattleOx, geminiElf], monsters := [phantomGryphon.toMonster, battleOx.toMonster] }
    { lp, monsters := [greatAngus.toMonster .defense] }

theorem puzzle981_line :
    (puzzle981 4800).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle981_wins : (puzzle981 4800).Wins := by win_search

theorem puzzle981_lp4801 : ¬ (puzzle981 4801).Wins := by no_win_search

/-- 激昂的牛头人：自己的兽族、兽战士族、鸟兽族怪兽向守备表示怪兽（里侧守备表示的也算）攻击的场合，给与对方超过那个守备力的数值的战斗伤害，自己也算；别的种族、对方的怪兽没有，激昂的牛头人里侧表示、效果无效的话没有；
有 2 只也只算一次；攻击力不够的话反而是自己受到伤害 -/
theorem puzzle981_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (m o : List Monster) => State.setup
      { hand := [enragedBattleOx], monsters := m, deck := [umi] }
        { monsters := o, hand := [effectVeiler], deck := [hinotama] };
    let k := enragedBattleOx.toMonster; let x := battleOx.toMonster; let d := hyo.toMonster .defense;
    let y := axeRaider.toMonster;
    [see (s [k, x] [d]) (b ++ a 1 0), see (s [x] [d]) (b ++ a 0 0), see (s [k] [d]) (b ++ a 0 0),
      see (s [k, y] [d]) (b ++ a 1 0), see (s [k, greatAngus.toMonster] [d]) (b ++ a 1 0),
      see (s [k, skyScout.toMonster] [d]) (b ++ a 1 0),
      see (s [enragedBattleOx.toMonster .faceDown, x] [d]) (b ++ a 1 0), see (s [k, k, x] [d]) (b ++ a 2 0),
      see (s [x] [k, d]) (b ++ a 0 1), see (s [k, x] [mysticalElf.toMonster .defense]) (b ++ a 1 0),
      see (s [k, x] [d, d]) (b ++ a 1 0 ++ a 0 0),
      see (s [k, x] [y]) (b ++ a 1 0), see (s [k, x] [hyo.toMonster .faceDown]) (b ++ a 1 0),
      see (s [x] [d]) ([.summon 0 []] ++ p ++ b ++ a 0 0),
      see (s [x] [d]) ([.summon 0 [], .pass, .activate 0 (some (.monster .mine 1))] ++ p ++ b ++ a 0 0)] =
    [some ([["激昂的牛头人", "牛头人"], [], ["激昂的牛头人"], ["效果遮蒙者"], [], ["冰"], [], []], [[8000, 7500], [1700, 1700], [],
      [1000, 1000], []]), some ([["牛头人"], [], ["激昂的牛头人"], ["效果遮蒙者"], [], ["冰"], [], []], [[8000, 8000],
      [1700], [], [1000], []]), some ([["激昂的牛头人"], [], ["激昂的牛头人"], ["效果遮蒙者"], [], ["冰"], [], []], [[8000,
      7500], [1700], [], [1000], []]), some ([["激昂的牛头人", "巨斧袭击者"], [], ["激昂的牛头人"], ["效果遮蒙者"], [], ["冰"], [],
      []], [[8000, 8000], [1700, 1700], [], [1000, 1150], []]), some ([["激昂的牛头人", "大型肉畜"], [], ["激昂的牛头人"],
      ["效果遮蒙者"], [], ["冰"], [], []], [[8000, 7400], [1700, 1800], [], [1000, 600], []]), some ([["激昂的牛头人",
      "鸟人"], [], ["激昂的牛头人"], ["效果遮蒙者"], [], ["冰"], [], []], [[8000, 7400], [1700, 1800], [], [1000, 600],
      []]), some ([["激昂的牛头人", "牛头人"], [], ["激昂的牛头人"], ["效果遮蒙者"], [], ["冰"], [], []], [[8000, 8000], [1700,
      1700], [], [1000, 1000], []]), some ([["激昂的牛头人", "激昂的牛头人", "牛头人"], [], ["激昂的牛头人"], ["效果遮蒙者"], [], ["冰"],
      [], []], [[8000, 7500], [1700, 1700, 1700], [], [1000, 1000, 1000], []]), some ([["牛头人"], ["激昂的牛头人"],
      ["激昂的牛头人"], ["效果遮蒙者"], [], ["冰"], [], []], [[8000, 8000], [1700], [1700], [1000], [1000]]),
      some ([["激昂的牛头人", "牛头人"], ["圣精灵"], ["激昂的牛头人"], ["效果遮蒙者"], [], [], [], []], [[7700, 8000], [1700, 1700],
      [800], [1000, 1000], [2000]]), some ([["激昂的牛头人", "牛头人"], [], ["激昂的牛头人"], ["效果遮蒙者"], [], ["冰", "冰"], [],
      []], [[8000, 7000], [1700, 1700], [], [1000, 1000], []]), some ([["激昂的牛头人"], [], ["激昂的牛头人"], ["效果遮蒙者"],
      ["牛头人"], ["巨斧袭击者"], [], []], [[8000, 8000], [1700], [], [1000], []]), some ([["激昂的牛头人", "牛头人"], [],
      ["激昂的牛头人"], ["效果遮蒙者"], [], ["冰"], [], []], [[8000, 7500], [1700, 1700], [], [1000, 1000], []]),
      some ([["牛头人", "激昂的牛头人"], [], [], ["效果遮蒙者"], [], ["冰"], [], []], [[8000, 7500], [1700, 1700], [], [1000,
      1000], []]), some ([["牛头人", "激昂的牛头人"], [], [], [], [], ["效果遮蒙者", "冰"], [], []], [[8000, 8000], [1700,
      1700], [], [1000, 1000], []])] := by decide +kernel

/-- 海牛头人：鱼族、海龙族、水族怪兽。先史遗产 泥土人偶·遮光器：「先史遗产」怪兽。正义盟军 雷铠兵：「正义盟军」怪兽，不能特殊召唤。DDD 克龙王 贝奥武夫：「DD」怪兽。都包括自己 -/
theorem puzzle981_kin_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (m o : List Monster) => State.setup
      { hand := [monsterReborn], grave := [allyOfJusticeThunderArmor, uminotaurus], monsters := m,
        deck := [umi] }
        { monsters := o, deck := [hinotama] };
    let k := uminotaurus.toMonster; let q := chronomalyMudGolem.toMonster;
    let r := allyOfJusticeThunderArmor.toMonster; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let u := special dDDDragonbaneKingBeowulf.toMonster .extra;
    [see (s [k, c7ColoredFish.toMonster] [d]) (b ++ a 1 0),
      see (s [k, seaSerpentWarriorOfDarkness.toMonster] [d]) (b ++ a 1 0), see (s [k, y] [d]) (b ++ a 1 0),
      see (s [k] [d]) (b ++ a 0 0),
      see (s [q, chronomalyMayanMachine.toMonster] [d]) (b ++ a 1 0), see (s [q, y] [d]) (b ++ a 1 0),
      see (s [q] [d]) (b ++ a 0 0), see (s [r, allyOfJusticeClausolas.toMonster] [d]) (b ++ a 1 0),
      see (s [r, y] [d]) (b ++ a 1 0), see (s [r] [d]) (b ++ a 0 0),
      see (s [u, special dDDGustKingAlexander.toMonster .extra] [d]) (b ++ a 1 0), see (s [u, y] [d]) (b ++ a 1 0),
      see (s [u] [d]) (b ++ a 0 0),
      see (s [] [d]) [.activate 0 (some (.grave .mine 0))],
      see (s [] [d]) ([.activate 0 (some (.grave .mine 1))] ++ p ++ b ++ a 0 0)] =
    [some ([["海牛头人", "彩虹鱼"], [], ["死者苏生"], [], ["正义盟军 雷铠兵", "海牛头人"], ["冰"], [], []], [[8000, 7400], [1700,
      1800], [], [1000, 800], []]), some ([["海牛头人", "暗黑之海龙兵"], [], ["死者苏生"], [], ["正义盟军 雷铠兵", "海牛头人"], ["冰"],
      [], []], [[8000, 7400], [1700, 1800], [], [1000, 1500], []]), some ([["海牛头人", "巨斧袭击者"], [], ["死者苏生"], [],
      ["正义盟军 雷铠兵", "海牛头人"], ["冰"], [], []], [[8000, 8000], [1700, 1700], [], [1000, 1150], []]),
      some ([["海牛头人"], [], ["死者苏生"], [], ["正义盟军 雷铠兵", "海牛头人"], ["冰"], [], []], [[8000, 7500], [1700], [],
      [1000], []]), some ([["先史遗产 泥土人偶·遮光器", "先史遗产 玛雅机器"], [], ["死者苏生"], [], ["正义盟军 雷铠兵", "海牛头人"], ["冰"], [],
      []], [[8000, 7700], [1700, 1500], [], [1000, 700], []]), some ([["先史遗产 泥土人偶·遮光器", "巨斧袭击者"], [], ["死者苏生"],
      [], ["正义盟军 雷铠兵", "海牛头人"], ["冰"], [], []], [[8000, 8000], [1700, 1700], [], [1000, 1150], []]),
      some ([["先史遗产 泥土人偶·遮光器"], [], ["死者苏生"], [], ["正义盟军 雷铠兵", "海牛头人"], ["冰"], [], []], [[8000, 7500], [1700],
      [], [1000], []]), some ([["正义盟军 雷铠兵", "正义盟军 辉剑鸟"], [], ["死者苏生"], [], ["正义盟军 雷铠兵", "海牛头人"], ["冰"], [], []],
      [[8000, 6900], [2700, 2300], [], [2200, 1200], []]), some ([["正义盟军 雷铠兵", "巨斧袭击者"], [], ["死者苏生"], [],
      ["正义盟军 雷铠兵", "海牛头人"], ["冰"], [], []], [[8000, 8000], [2700, 1700], [], [2200, 1150], []]),
      some ([["正义盟军 雷铠兵"], [], ["死者苏生"], [], ["正义盟军 雷铠兵", "海牛头人"], ["冰"], [], []], [[8000, 6500], [2700], [],
      [2200], []]), some ([["DDD 克龙王 贝奥武夫", "DDD 疾风王 亚历山大"], [], ["死者苏生"], [], ["正义盟军 雷铠兵", "海牛头人"], ["冰"], [],
      []], [[8000, 6700], [3000, 2500], [], [2500, 2000], []]), some ([["DDD 克龙王 贝奥武夫", "巨斧袭击者"], [], ["死者苏生"],
      [], ["正义盟军 雷铠兵", "海牛头人"], ["冰"], [], []], [[8000, 8000], [3000, 1700], [], [2500, 1150], []]),
      some ([["DDD 克龙王 贝奥武夫"], [], ["死者苏生"], [], ["正义盟军 雷铠兵", "海牛头人"], ["冰"], [], []], [[8000, 6200], [3000],
      [], [2500], []]), none, some ([["海牛头人"], [], [], [], ["正义盟军 雷铠兵", "死者苏生"], ["冰"], [], []], [[8000, 7500],
      [1700], [], [1000], []])] := by decide +kernel

/-! ## 残局 982：狮头短吻鳄、十字剑猎手

自己手卡有十字剑猎手（攻 1800；有别的昆虫族怪兽的话，自己的昆虫族怪兽有贯穿伤害）、魔蜥义豪（攻 1850，爬虫类族）和紫翠玉龙（攻 2000），场上有狮头短吻鳄（攻 1900；有别的爬虫类族怪兽的话，
自己的爬虫类族怪兽有贯穿伤害）和锹甲阿尔法（攻 1250，昆虫族）。对方场上有守备表示的牛头人（守 1000）。

通常召唤魔蜥义豪，让爬虫类族怪兽打倒牛头人：1900 + 1850 + 1250 − 1000。通常召唤十字剑猎手，让昆虫族怪兽打倒牛头人的话，少 50：1900 + 1800 + 1250 − 1000。通常召唤紫翠玉龙，
让锹甲阿尔法打倒牛头人的话是 1900 + 2000。 -/

def puzzle982 (lp : Nat) : State :=
  State.setup
    { hand := [crossSwordBeetle, gagagigo, alexandriteDragon],
      monsters := [lionAlligator.toMonster, kuwagata.toMonster] }
    { lp, monsters := [battleOx.toMonster .defense] }

theorem puzzle982_line :
    (puzzle982 4000).isLethal [.summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle982_wins : (puzzle982 4000).Wins := by win_search

theorem puzzle982_lp4001 : ¬ (puzzle982 4001).Wins := by no_win_search

/-- 十字剑猎手、狮头短吻鳄：自己场上有别的表侧表示的昆虫族（爬虫类族）怪兽的话，自己的昆虫族（爬虫类族）怪兽有贯穿伤害，对方场上的、里侧表示的不算 -/
theorem puzzle982_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (m o : List Monster) => State.setup
      { monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    let k := crossSwordBeetle.toMonster; let q := lionAlligator.toMonster; let n := neoBug.toMonster;
    let g := gagagigo.toMonster; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    [see (s [k] [d]) (b ++ a 0 0), see (s [k, n] [d]) (b ++ a 1 0), see (s [k, n] [d]) (b ++ a 0 0),
      see (s [k, y] [d]) (b ++ a 0 0), see (s [k, y, n] [d]) (b ++ a 1 0), see (s [k, k] [d]) (b ++ a 0 0),
      see (s [k, neoBug.toMonster .faceDown] [d]) (b ++ a 0 0), see (s [k] [d, n]) (b ++ a 0 0),
      see (s [q] [d]) (b ++ a 0 0), see (s [q, g] [d]) (b ++ a 1 0), see (s [q, g] [d]) (b ++ a 0 0),
      see (s [q, n] [d]) (b ++ a 0 0)] =
    [some ([["十字剑猎手"], [], [], [], [], ["冰"], [], []], [[8000, 8000], [1800], [], [1200], []]), some ([["十字剑猎手",
      "新虫"], [], [], [], [], ["冰"], [], []], [[8000, 7400], [1800, 1800], [], [1200, 1700], []]),
      some ([["十字剑猎手", "新虫"], [], [], [], [], ["冰"], [], []], [[8000, 7400], [1800, 1800], [], [1200, 1700],
      []]), some ([["十字剑猎手", "巨斧袭击者"], [], [], [], [], ["冰"], [], []], [[8000, 8000], [1800, 1700], [], [1200,
      1150], []]), some ([["十字剑猎手", "巨斧袭击者", "新虫"], [], [], [], [], ["冰"], [], []], [[8000, 8000], [1800, 1700,
      1800], [], [1200, 1150, 1700], []]), some ([["十字剑猎手", "十字剑猎手"], [], [], [], [], ["冰"], [], []], [[8000,
      7400], [1800, 1800], [], [1200, 1200], []]), some ([["十字剑猎手", "新虫"], [], [], [], [], ["冰"], [], []],
      [[8000, 8000], [1800, 1800], [], [1200, 1700], []]), some ([["十字剑猎手"], ["新虫"], [], [], [], ["冰"], [], []],
      [[8000, 8000], [1800], [1800], [1200], [1700]]), some ([["狮头短吻鳄"], [], [], [], [], ["冰"], [], []], [[8000,
      8000], [1900], [], [200], []]), some ([["狮头短吻鳄", "魔蜥义豪"], [], [], [], [], ["冰"], [], []], [[8000, 7350],
      [1900, 1850], [], [200, 1000], []]), some ([["狮头短吻鳄", "魔蜥义豪"], [], [], [], [], ["冰"], [], []], [[8000,
      7300], [1900, 1850], [], [200, 1000], []]), some ([["狮头短吻鳄", "新虫"], [], [], [], [], ["冰"], [], []],
      [[8000, 8000], [1900, 1800], [], [200, 1700], []])] := by decide +kernel

/-- 永火矮人：自己手卡是 0 张的场合，自己的怪兽都有贯穿伤害；手卡有 1 张就没有，把它用掉就有，对方的手卡不管；永火矮人里侧表示的话没有 -/
theorem puzzle982_dwarf_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (h : List Card) (m : List Monster) (o : List Card) => State.setup
      { hand := h, monsters := m, deck := [umi] }
        { hand := o, monsters := [hyo.toMonster .defense, dragonZombie.toMonster .defense],
          deck := [hinotama] } ;
    let k := infernityDwarf.toMonster; let y := axeRaider.toMonster;
    [see (s [] [k, y] []) (b ++ a 1 0), see (s [hinotama] [k, y] []) (b ++ a 1 0),
      see (s [hinotama] [k, y] []) ([.activate 0 none] ++ p ++ b ++ a 1 0), see (s [] [k, y] [umi]) (b ++ a 1 0),
      see (s [] [y] []) (b ++ a 0 0), see (s [] [k] []) (b ++ a 0 1),
      see (s [] [infernityDwarf.toMonster .faceDown, y] []) (b ++ a 1 0)] =
    [some ([["永火矮人", "巨斧袭击者"], ["龙僵尸"], [], [], [], ["冰"], [], []], [[8000, 7500], [800, 1700], [1600], [500,
      1150], [0]]), some ([["永火矮人", "巨斧袭击者"], ["龙僵尸"], ["火球"], [], [], ["冰"], [], []], [[8000, 8000], [800,
      1700], [1600], [500, 1150], [0]]), some ([["永火矮人", "巨斧袭击者"], ["龙僵尸"], [], [], ["火球"], ["冰"], [], []],
      [[8000, 7000], [800, 1700], [1600], [500, 1150], [0]]), some ([["永火矮人", "巨斧袭击者"], ["龙僵尸"], [], ["海"], [],
      ["冰"], [], []], [[8000, 7500], [800, 1700], [1600], [500, 1150], [0]]), some ([["巨斧袭击者"], ["龙僵尸"], [], [],
      [], ["冰"], [], []], [[8000, 8000], [1700], [1600], [1150], [0]]), some ([["永火矮人"], ["冰"], [], [], [],
      ["龙僵尸"], [], []], [[8000, 7200], [800], [800], [500], [1200]]), some ([["永火矮人", "巨斧袭击者"], ["龙僵尸"], [], [],
      [], ["冰"], [], []], [[8000, 8000], [800, 1700], [1600], [500, 1150], [0]])] := by decide +kernel

/-! ## 残局 983：永火矮人

自己手卡有紫翠玉龙（攻 2000）和宇宙女王（8 星），场上有永火矮人（攻 800；自己手卡是 0 张的场合，自己的怪兽都有贯穿伤害）和巨斧袭击者（攻 1700），盖放着雷破（丢弃 1 张手卡，场上 1 张卡破坏）。
对方场上有守备表示的冰（守 1200）和圣精灵（守 2000）。

通常召唤紫翠玉龙，雷破丢弃宇宙女王来破坏圣精灵，手卡变成 0 张：800 + 1700 + 2000 − 1200。没有永火矮人的效果的话，打倒冰的巨斧袭击者不给与伤害，只有 2800。 -/

def puzzle983 (lp : Nat) : State :=
  State.setup
    { hand := [alexandriteDragon, cosmoQueen], monsters := [infernityDwarf.toMonster, axeRaider.toMonster],
      spellTraps := [raigekiBreak.toSet] }
    { lp, monsters := [hyo.toMonster .defense, mysticalElf.toMonster .defense] }

theorem puzzle983_line :
    (puzzle983 3300).isLethal [.activateSet 0 (some (.monster .opp 1)) [1], .pass, .pass, .summon 0 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle983_wins : (puzzle983 3300).Wins := by win_search

theorem puzzle983_lp3301 : ¬ (puzzle983 3301).Wins := by no_win_search

/-- 青眼混沌极龙：向守备表示怪兽攻击的场合，给与 2 倍的贯穿伤害，向攻击表示怪兽攻击、直接攻击不是 2 倍，别的怪兽没有；不会被对方的效果破坏，对方不能选它作为对象，自己可以；只能仪式召唤，等级合计要正好是 8 -/
theorem puzzle983_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let r := fun (i : Nat) (h f : List Nat) (x : MatSrc) (o : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false x o))];
    let s := fun (h g : List Card) (m o : List Monster) (l : List SetCard) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi] }
      { monsters := o, spellTraps := l, deck := [hinotama] };
    let k := blueEyesChaosMAXDragon; let n := special k.toMonster; let d := hyo.toMonster .defense;
    let y := axeRaider.toMonster; let z := compulsoryEvacuationDevice.toSet;
    let w := [Action.attack 0 (some 0), .pass, .activateSet 0 (some (.monster .mine 0))];
    [see (s [] [] [n] [mysticalElf.toMonster .defense] []) (b ++ a 0 0),
      see (s [] [] [n] [blueEyesWhiteDragon.toMonster .defense] []) (b ++ a 0 0),
      see (s [] [] [n] [y] []) (b ++ a 0 0), see (s [] [] [y, n] [d] []) (b ++ a 0 0),
      see (s [] [] [n] [] []) (b ++ [.attack 0 none] ++ p ++ p),
      see (s [] [] [n] [d] [mirrorForce.toSet]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none] ++ p),
      see (s [] [] [n] [d] [z]) (b ++ w),
      see (s [] [] [y] [d] [z]) (b ++ w ++ p),
      see (s [offeringsToTheDoomed] [] [n] [d] []) [.activate 0 (some (.monster .mine 0))],
      see (s [offeringsToTheDoomed] [] [n] [d] []) ([.activate 0 (some (.monster .mine 0))] ++ p),
      see (s [chaosForm, k] [blueEyesWhiteDragon] [] [d] []) (r 0 [] [] .hand [1] ++ b ++ a 0 0),
      see (s [chaosForm, k, summonedSkull, petitDragon] [] [] [d] []) (r 0 [1, 2] [] .hand []),
      see (s [chaosForm, k, summonedSkull, petitDragon] [] [] [d] []) (r 0 [1] [] .hand []),
      see (s [monsterReborn] [k] [] [] []) [.activate 0 (some (.grave .mine 0))]] =
    [some ([["青眼混沌极龙"], [], [], [], [], ["圣精灵"], [], []], [[8000, 4000], [4000], [], [0], []]),
      some ([["青眼混沌极龙"], [], [], [], [], ["青眼白龙"], [], []], [[8000, 5000], [4000], [], [0], []]),
      some ([["青眼混沌极龙"], [], [], [], [], ["巨斧袭击者"], [], []], [[8000, 5700], [4000], [], [0], []]),
      some ([["巨斧袭击者", "青眼混沌极龙"], [], [], [], [], ["冰"], [], []], [[8000, 8000], [1700, 4000], [], [1150, 0],
      []]), some ([["青眼混沌极龙"], [], [], [], [], [], [], []], [[8000, 4000], [4000], [], [0], []]),
      some ([["青眼混沌极龙"], ["冰"], [], [], [], ["神圣防护罩 -反射镜力-"], [], []], [[8000, 8000], [4000], [800], [0],
      [1200]]), none, some ([[], ["冰"], ["巨斧袭击者"], [], [], ["强制脱出装置"], [], []], [[8000, 8000], [], [800], [],
      [1200]]), some ([["青眼混沌极龙"], ["冰"], [], [], [], [], [], []], [[8000, 8000], [4000], [800], [0], [1200]]),
      some ([[], ["冰"], [], [], ["青眼混沌极龙", "给死者的供物"], [], [], []], [[8000, 8000], [], [800], [], [1200]]),
      some ([["青眼混沌极龙"], [], [], [], ["混沌形态"], ["冰"], [], []], [[8000, 2400], [4000], [], [0], []]),
      some ([["青眼混沌极龙"], ["冰"], [], [], ["恶魔召唤", "小龙", "混沌形态"], [], [], []], [[8000, 8000], [4000], [800], [0],
      [1200]]), none, none] := by decide +kernel

/-- 堕天使 埃地·阿拉耶：只有从墓地特殊召唤的有贯穿伤害，通常召唤的、从手卡、卡组特殊召唤的没有，别的怪兽没有 -/
theorem puzzle983_arae_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi] }
        { monsters := [d, d], spellTraps := [bookOfMoon.toSet], deck := [hinotama] };
    let k := darklordEdehArae; let n := k.toMonster;
    [see (s [monsterReborn] [k] []) ([.activate 0 (some (.grave .mine 0))] ++ p ++ b ++ a 0 0),
      see (s [k] [] [axeRaider.toMonster]) ([.summon 0 [0]] ++ p ++ b ++ a 0 0),
      see (s [] [] [special n .hand]) (b ++ a 0 0), see (s [] [] [special n .deck]) (b ++ a 0 0),
      see (s [monsterReborn] [k] [axeRaider.toMonster]) ([.activate 0 (some (.grave .mine 0))] ++ p ++ b ++ a 0 0)] =
    [some ([["堕天使 埃地·阿拉耶"], ["冰"], [], [], ["死者苏生"], ["冰"], [], ["月之书"]], [[8000, 6900], [2300], [800], [2000],
      [1200]]), some ([["堕天使 埃地·阿拉耶"], ["冰"], [], [], ["巨斧袭击者"], ["冰"], [], ["月之书"]], [[8000, 8000], [2300],
      [800], [2000], [1200]]), some ([["堕天使 埃地·阿拉耶"], ["冰"], [], [], [], ["冰"], [], ["月之书"]], [[8000, 8000],
      [2300], [800], [2000], [1200]]), some ([["堕天使 埃地·阿拉耶"], ["冰"], [], [], [], ["冰"], [], ["月之书"]], [[8000,
      8000], [2300], [800], [2000], [1200]]), some ([["巨斧袭击者", "堕天使 埃地·阿拉耶"], ["冰"], [], [], ["死者苏生"], ["冰"],
      [], ["月之书"]], [[8000, 8000], [1700, 2300], [800], [1150, 2000], [1200]])] := by decide +kernel

/-! ## 残局 984：H-火热之心、强袭冲击

自己手卡有 H-火热之心（这个回合 1 只怪兽的攻击力上升 500，有贯穿伤害），盖放着强袭冲击（自己的怪兽宣言攻击时，攻击力上升 700，有贯穿伤害），场上有炼装勇士·山铜狂战士（攻 2800；
自己的「炼装」怪兽有 2 倍的贯穿伤害）和巨斧袭击者（攻 1700）。对方场上有守备表示的牛头人（守 1000）。

2 张都用在炼装勇士·山铜狂战士上，再打倒牛头人，巨斧袭击者直接攻击：2 × (2800 + 500 + 700 − 1000) + 1700。让巨斧袭击者打倒牛头人、炼装勇士·山铜狂战士直接攻击的话，
最多 1700 + 1200 − 1000 + 2800。 -/

def puzzle984 (lp : Nat) : State :=
  State.setup
    { hand := [hHeatedHeart], spellTraps := [strikeSlash.toSet],
      monsters := [special metalfoesOrichalc.toMonster .extra, axeRaider.toMonster] }
    { lp, monsters := [battleOx.toMonster .defense] }

theorem puzzle984_line :
    (puzzle984 7700).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .activateSet 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle984_wins : (puzzle984 7700).Wins := by win_search

theorem puzzle984_lp7701 : ¬ (puzzle984 7701).Wins := by no_win_search

/-- 九尾狐：解放自己场上 2 只怪兽（里侧表示的也行，正好 2 只），从手卡、墓地特殊召唤，1 回合只能用 1 次，场上有 5 只怪兽也行；从墓地特殊召唤的才有贯穿伤害；被战斗、效果破坏送去墓地的场合，
可以特殊召唤 2 只狐衍生物，场上没有 2 个空位的话不能发动 -/
theorem puzzle984_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi] }
        { monsters := [hyo.toMonster .defense, gaiaTheFierceKnight.toMonster], deck := [hinotama] };
    let k := nineTailedFox; let y := axeRaider.toMonster; let z := axeRaider.toMonster .faceDown;
    [see (s [k] [] [y, y]) ([.rise false 0 none [0, 1]] ++ p ++ b ++ a 0 0),
      see (s [] [k] [y, y]) ([.rise true 0 none [0, 1]] ++ p ++ b ++ a 0 0),
      see (s [] [k] [y]) [.rise true 0 none [0]], see (s [] [k] [y, y, y]) [.rise true 0 none [0, 1, 2]],
      see (s [] [k] [y, z, y]) ([.rise true 0 none [1, 2]] ++ p),
      see (s [k] [k] [y, y, y, y]) ([.rise true 0 none [0, 1]] ++ p ++ [.rise false 0 none [0, 1]]),
      see (s [k] [] [y, y, y, y, y]) ([.rise false 0 none [3, 4]] ++ p),
      see (s [] [] [k.toMonster]) (b ++ a 0 1 ++ [.trigger 0 none] ++ p),
      see (s [] [] [k.toMonster]) (b ++ a 0 1 ++ [.pass] ++ p),
      see (s [] [] [k.toMonster, y, y, y]) (b ++ a 0 1 ++ [.trigger 0 none] ++ p),
      see (s [] [] [k.toMonster, y, y, y, y]) (b ++ a 0 1 ++ [.trigger 0 none]),
      see (s [smashingGround] [] [k.toMonster]) (b ++ a 0 0),
      see (s [offeringsToTheDoomed] [] [k.toMonster])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ [.trigger 0 none] ++ p)] =
    [some ([["九尾狐"], ["暗黑骑士 盖亚"], [], [], ["巨斧袭击者", "巨斧袭击者"], ["冰"], [], []], [[8000, 8000], [2200], [2300],
      [2000], [2100]]), some ([["九尾狐"], ["暗黑骑士 盖亚"], [], [], ["巨斧袭击者", "巨斧袭击者"], ["冰"], [], []], [[8000,
      7000], [2200], [2300], [2000], [2100]]), none, none, some ([["巨斧袭击者", "九尾狐"], ["冰", "暗黑骑士 盖亚"], [], [],
      ["巨斧袭击者", "巨斧袭击者"], [], [], []], [[8000, 8000], [1700, 2200], [800, 2300], [1150, 2000], [1200, 2100]]),
      none, some ([["巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "九尾狐"], ["冰", "暗黑骑士 盖亚"], [], [], ["巨斧袭击者", "巨斧袭击者"], [], [],
      []], [[8000, 8000], [1700, 1700, 1700, 2200], [800, 2300], [1150, 1150, 1150, 2000], [1200, 2100]]),
      some ([["狐衍生物", "狐衍生物"], ["冰", "暗黑骑士 盖亚"], [], [], ["九尾狐"], [], [], []], [[7900, 8000], [500, 500],
      [800, 2300], [500, 500], [1200, 2100]]), some ([[], ["冰", "暗黑骑士 盖亚"], [], [], ["九尾狐"], [], [], []],
      [[7900, 8000], [], [800, 2300], [], [1200, 2100]]), some ([["巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "狐衍生物", "狐衍生物"],
      ["冰", "暗黑骑士 盖亚"], [], [], ["九尾狐"], [], [], []], [[7900, 8000], [1700, 1700, 1700, 500, 500], [800,
      2300], [1150, 1150, 1150, 500, 500], [1200, 2100]]), none, some ([["九尾狐"], ["暗黑骑士 盖亚"], ["地碎"], [], [],
      ["冰"], [], []], [[8000, 8000], [2200], [2300], [2000], [2100]]), some ([["狐衍生物", "狐衍生物"], ["冰",
      "暗黑骑士 盖亚"], [], [], ["九尾狐", "给死者的供物"], [], [], []], [[8000, 8000], [500, 500], [800, 2300], [500, 500],
      [1200, 2100]])] := by decide +kernel

/-! ## 残局 985：白森林的魔狼 森厄狼

自己场上有银河海蛇（2 星，调整）、巨斧袭击者（4 星）和幻变骚灵·拖拽山妪（攻 2200，魔法师族，同调怪兽），额外卡组有白森林的魔狼 森厄狼（攻 1900，6 星；特殊召唤的场合，对方的表侧表示怪兽全部变成里侧守备表示；
自己的幻想魔族、魔法师族同调怪兽攻击力上升 500，有 2 倍的贯穿伤害）。对方场上有青眼白龙（攻 3000，守 2500）和幻之狮鹫（攻 2000，守 0）。

同调召唤白森林的魔狼 森厄狼，对方的 2 只怪兽变成里侧守备表示，攻击力 2700 的幻变骚灵·拖拽山妪打倒守备力 0 的幻之狮鹫：2 × 2700。让白森林的魔狼 森厄狼打倒幻之狮鹫、
幻变骚灵·拖拽山妪打倒青眼白龙的话是 2 × 2400 + 2 × 200。 -/

def puzzle985 (lp : Nat) : State :=
  State.setup
    { extra := [silveraWolfTamerOfTheWhiteForest], monsters := [galaxySerpent.toMonster, axeRaider.toMonster,
        special altergeistDragvirion.toMonster .extra] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, phantomGryphon.toMonster] }

theorem puzzle985_line :
    (puzzle985 5400).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle985_wins : (puzzle985 5400).Wins := by win_search

theorem puzzle985_lp5401 : ¬ (puzzle985 5401).Wins := by no_win_search

/-- 炼装勇士·山铜狂战士：自己的「炼装」怪兽有 2 倍的贯穿伤害，有 2 只也是 2 倍；从场上送去墓地的场合，可以选场上 1 张卡破坏 -/
theorem puzzle985_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] }
        { monsters := o, spellTraps := [sakuretsuArmor.toSet], deck := [hinotama] };
    let k := special metalfoesOrichalc.toMonster .extra; let c := special metalfoesCrimsonite.toMonster .extra;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    [see (s [] [k] [d]) (b ++ a 0 0), see (s [] [k, c] [d]) (b ++ a 1 0), see (s [] [k, k, c] [d]) (b ++ a 2 0),
      see (s [] [k, y] [d]) (b ++ a 1 0), see (s [] [c] [d]) (b ++ a 0 0), see (s [] [k, c] [y]) (b ++ a 1 0),
      see (s [offeringsToTheDoomed] [k] [d])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ [.trigger 0 (some (.spellTrap .opp 0))] ++ p),
      see (s [offeringsToTheDoomed] [k] [d])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ [.trigger 0 (some (.monster .opp 0))] ++ p),
      see (s [offeringsToTheDoomed] [k] [d]) ([.activate 0 (some (.monster .mine 0))] ++ p ++ [.pass] ++ p)] =
    [some ([["炼装勇士·山铜狂战士"], [], [], [], [], ["冰"], [], ["炸裂装甲"]], [[8000, 4800], [2800], [], [2200], []]),
      some ([["炼装勇士·山铜狂战士", "炼装勇士·绯金红巨甲"], [], [], [], [], ["冰"], [], ["炸裂装甲"]], [[8000, 4400], [2800, 3000],
      [], [2200, 3000], []]), some ([["炼装勇士·山铜狂战士", "炼装勇士·山铜狂战士", "炼装勇士·绯金红巨甲"], [], [], [], [], ["冰"], [],
      ["炸裂装甲"]], [[8000, 4400], [2800, 2800, 3000], [], [2200, 2200, 3000], []]), some ([["炼装勇士·山铜狂战士",
      "巨斧袭击者"], [], [], [], [], ["冰"], [], ["炸裂装甲"]], [[8000, 8000], [2800, 1700], [], [2200, 1150], []]),
      some ([["炼装勇士·绯金红巨甲"], [], [], [], [], ["冰"], [], ["炸裂装甲"]], [[8000, 8000], [3000], [], [3000], []]),
      some ([["炼装勇士·山铜狂战士", "炼装勇士·绯金红巨甲"], [], [], [], [], ["巨斧袭击者"], [], ["炸裂装甲"]], [[8000, 6700], [2800,
      3000], [], [2200, 3000], []]), some ([[], ["冰"], [], [], ["炼装勇士·山铜狂战士", "给死者的供物"], ["炸裂装甲"], [], []],
      [[8000, 8000], [], [800], [], [1200]]), some ([[], [], [], [], ["炼装勇士·山铜狂战士", "给死者的供物"], ["冰"], [],
      ["炸裂装甲"]], [[8000, 8000], [], [], [], []]), some ([[], ["冰"], [], [], ["炼装勇士·山铜狂战士", "给死者的供物"], [], [],
      ["炸裂装甲"]], [[8000, 8000], [], [800], [], [1200]])] := by decide +kernel

/-- 白森林的魔狼 森厄狼：自己的魔法师族同调怪兽攻击力上升 500（有 2 只的话上升 1000），有 2 倍的贯穿伤害，战士族的同调怪兽、不是同调怪兽的魔法师族、对方的怪兽都没有；特殊召唤的场合（同调召唤的也行），
可以让对方的表侧表示怪兽全部变成里侧守备表示，对方没有表侧表示怪兽的话不能发动 -/
theorem puzzle985_silvera_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (g : List Card) (m o : List Monster) => State.setup
      { hand := [monsterReborn], grave := g, extra := [silveraWolfTamerOfTheWhiteForest], monsters := m,
        deck := [umi] } { monsters := o, deck := [hinotama] };
    let k := special silveraWolfTamerOfTheWhiteForest.toMonster .extra;
    let l := special tGHyperLibrarian.toMonster .extra; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let g := { silveraWolfTamerOfTheWhiteForest with proper := true }; let e := gaiaKnightTheForceOfEarth.toMonster;
    [see (s [] [k] [d]) (b ++ a 0 0), see (s [] [k, l] [d]) (b ++ a 1 0),
      see (s [] [k, special e .extra] [d]) (b ++ a 1 0), see (s [] [k, magidog.toMonster] [d]) (b ++ a 1 0),
      see (s [] [l] [d]) (b ++ a 0 0), see (s [] [l] [k, d]) (b ++ a 0 1), see (s [] [k, k] [d]) (b ++ a 0 0),
      see (s [g] [] [y, d]) ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none] ++ p ++ b ++ a 0 0),
      see (s [g] [] [axeRaider.toMonster .faceDown, y])
        ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none] ++ p),
      see (s [g] [] [axeRaider.toMonster .faceDown])
        ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none]),
      see (s [g] [y] [special fireAntAscator.toMonster]) ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.pass] ++ p),
      see (s [] [galaxySerpent.toMonster, axeRaider.toMonster] [y])
        ([.extraSummon 0 [0, 1] false .main] ++ [.trigger 0 none] ++ p)] =
    [some ([["白森林的魔狼 森厄狼"], [], ["死者苏生"], [], [], ["冰"], [], []], [[8000, 5600], [2400], [], [2400], []]),
      some ([["白森林的魔狼 森厄狼", "科技属 超图书馆员"], [], ["死者苏生"], [], [], ["冰"], [], []], [[8000, 4600], [2400, 2900],
      [], [2400, 1800], []]), some ([["白森林的魔狼 森厄狼", "大地之骑士 盖亚骑士"], [], ["死者苏生"], [], [], ["冰"], [], []],
      [[8000, 8000], [2400, 2600], [], [2400, 800], []]), some ([["白森林的魔狼 森厄狼", "魔法犬"], [], ["死者苏生"], [], [],
      ["冰"], [], []], [[8000, 8000], [2400, 1700], [], [2400, 1000], []]), some ([["科技属 超图书馆员"], [], ["死者苏生"],
      [], [], ["冰"], [], []], [[8000, 8000], [2400], [], [1800], []]), some ([["科技属 超图书馆员"], ["白森林的魔狼 森厄狼"],
      ["死者苏生"], [], [], ["冰"], [], []], [[8000, 8000], [2400], [2400], [1800], [2400]]), some ([["白森林的魔狼 森厄狼",
      "白森林的魔狼 森厄狼"], [], ["死者苏生"], [], [], ["冰"], [], []], [[8000, 4600], [2900, 2900], [], [2400, 2400],
      []]), some ([["白森林的魔狼 森厄狼"], ["冰"], [], [], ["死者苏生"], ["巨斧袭击者"], [], []], [[8000, 5500], [2400], [800],
      [2400], [1200]]), some ([["白森林的魔狼 森厄狼"], ["巨斧袭击者", "巨斧袭击者"], [], [], ["死者苏生"], [], [], []], [[8000,
      8000], [2400], [1700, 1700], [2400], [1150, 1150]]), none, some ([["巨斧袭击者", "白森林的魔狼 森厄狼"], ["赤蚁"], [],
      [], ["死者苏生"], [], [], []], [[8000, 8000], [1700, 2400], [700], [1150, 2400], [1300]]),
      some ([["白森林的魔狼 森厄狼"], ["巨斧袭击者"], ["死者苏生"], [], ["银河海蛇", "巨斧袭击者"], [], [], []], [[8000, 8000], [2400],
      [1700], [2400], [1150]])] := by decide +kernel

/-! ## 残局 986：No.83 银河女王

自己手卡有紫翠玉龙（攻 2000），场上有 1 个超量素材的 No.83 银河女王（攻 500；取除 1 个超量素材，自己场上现在的全部怪兽不会被战斗破坏，有贯穿伤害）和恶魔召唤（攻 2500）。对方场上有守备表示的冰
（守 1200）和牛头人（守 1000）。

先通常召唤紫翠玉龙，再发动 No.83 银河女王的效果：2500 + 2000 + 500 − 1200 − 1000。先发动效果的话，后来召唤的紫翠玉龙没有贯穿伤害，最多 2500 − 1000 + 500。 -/

def puzzle986 (lp : Nat) : State :=
  State.setup
    { hand := [alexandriteDragon],
      monsters := [{ special number83GalaxyQueen.toMonster .extra with xyzMats := [(hyo, false)] },
        summonedSkull.toMonster] }
    { lp, monsters := [hyo.toMonster .defense, battleOx.toMonster .defense] }

theorem puzzle986_line :
    (puzzle986 2800).isLethal [.summon 0 [], .pass, .pass, .ignite 0 [0] none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle986_wins : (puzzle986 2800).Wins := by win_search

theorem puzzle986_lp2801 : ¬ (puzzle986 2801).Wins := by no_win_search

/-- 电子化天使-荼吉尼-：仪式召唤成功的场合，可以让对方选自己场上 1 只怪兽（里侧表示的也行）送去墓地，对方没有怪兽、不是仪式召唤的不能发动；自己的仪式怪兽都有贯穿伤害 -/
theorem puzzle986_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let r := fun (i : Nat) (h f : List Nat) (x : MatSrc) (o : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false x o))];
    let s := fun (h g : List Card) (m o : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    let k := cyberAngelDakini; let n := special k.toMonster; let q := machineAngelAbsoluteRitual;
    let g := blueEyesWhiteDragon; let w := fun (j : Nat) => [Action.choose (some (.monster .opp j))];
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let t := [Action.trigger 0 none] ++ p;
    [see (s [q, k, g] [] [] [y, d]) (r 0 [1] [] .hand [] ++ t ++ w 0),
      see (s [q, k, g] [] [] [y, d]) (r 0 [1] [] .hand [] ++ t ++ w 1),
      see (s [q, k, g] [] [] [y]) (r 0 [1] [] .hand [] ++ t ++ w 0),
      see (s [q, k, g] [] [] [axeRaider.toMonster .faceDown, d]) (r 0 [1] [] .hand [] ++ t ++ w 0),
      see (s [q, k, g] [] [] []) (r 0 [1] [] .hand [] ++ [.trigger 0 none]),
      see (s [q, k, g] [] [y] [y]) (r 0 [1] [] .hand [] ++ t ++ [.choose (some (.monster .mine 0))]),
      see (s [q, k, g] [] [] [y]) (r 0 [1] [] .hand [] ++ [.pass] ++ p),
      see (s [monsterReborn] [{ k with proper := true }] [] [y])
        ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none]),
      see (s [] [] [n] [d]) (b ++ a 0 0), see (s [] [] [n, special cyberAngelBenten.toMonster] [d]) (b ++ a 1 0),
      see (s [] [] [n, y] [d]) (b ++ a 1 0), see (s [] [] [special cyberAngelBenten.toMonster] [d]) (b ++ a 0 0)] =
    [some ([["电子化天使-荼吉尼-"], ["冰"], [], [], ["青眼白龙", "机械天使的绝对仪式"], ["巨斧袭击者"], [], []], [[8000, 8000], [2700],
      [800], [2400], [1200]]), some ([["电子化天使-荼吉尼-"], ["巨斧袭击者"], [], [], ["青眼白龙", "机械天使的绝对仪式"], ["冰"], [], []],
      [[8000, 8000], [2700], [1700], [2400], [1150]]), some ([["电子化天使-荼吉尼-"], [], [], [], ["青眼白龙", "机械天使的绝对仪式"],
      ["巨斧袭击者"], [], []], [[8000, 8000], [2700], [], [2400], []]), some ([["电子化天使-荼吉尼-"], ["冰"], [], [],
      ["青眼白龙", "机械天使的绝对仪式"], ["巨斧袭击者"], [], []], [[8000, 8000], [2700], [800], [2400], [1200]]), none, none,
      some ([["电子化天使-荼吉尼-"], ["巨斧袭击者"], [], [], ["青眼白龙", "机械天使的绝对仪式"], [], [], []], [[8000, 8000], [2700],
      [1700], [2400], [1150]]), none, some ([["电子化天使-荼吉尼-"], [], [], [], [], ["冰"], [], []], [[8000, 6500],
      [2700], [], [2400], []]), some ([["电子化天使-荼吉尼-", "电子化天使-弁天-"], [], [], [], [], ["冰"], [], []], [[8000,
      7400], [2700, 1800], [], [2400, 1500], []]), some ([["电子化天使-荼吉尼-", "巨斧袭击者"], [], [], [], [], ["冰"], [],
      []], [[8000, 8000], [2700, 1700], [], [2400, 1150], []]), some ([["电子化天使-弁天-"], [], [], [], [], ["冰"], [],
      []], [[8000, 8000], [1800], [], [1500], []])] := by decide +kernel

/-! ## 残局 987：青眼混沌极龙

自己手卡有混沌形态（仪式召唤「混沌」仪式怪兽，解放的代替，可以把自己墓地的青眼白龙除外）、青眼混沌极龙（攻 4000，8 星；有 2 倍的贯穿伤害）和月之书（1 只表侧表示怪兽变成里侧守备表示），墓地有青眼白龙。
对方场上有攻击表示的幻之狮鹫（攻 2000，守 0）和守备表示的圣精灵（守 2000）。

用月之书让幻之狮鹫变成里侧守备表示，青眼混沌极龙向它攻击：2 × 4000。向圣精灵攻击的话是 2 × (4000 − 2000)，向攻击表示的幻之狮鹫攻击的话是 4000 − 2000。 -/

def puzzle987 (lp : Nat) : State :=
  State.setup
    { hand := [chaosForm, blueEyesChaosMAXDragon, bookOfMoon], grave := [blueEyesWhiteDragon] }
    { lp, monsters := [phantomGryphon.toMonster, mysticalElf.toMonster .defense] }

theorem puzzle987_line :
    (puzzle987 8000).isLethal [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [] [] false .hand [1])),
      .activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle987_wins : (puzzle987 8000).Wins := by win_search

theorem puzzle987_lp8001 : ¬ (puzzle987 8001).Wins := by no_win_search

/-- 龙之逆鳞：在场上表侧表示存在的时候，自己的龙族怪兽有贯穿伤害，攻击宣言时被破坏的话没有。H-火热之心：自己 1 只表侧表示怪兽的攻击力上升 500，这个回合有贯穿伤害，对方的、里侧表示的不行，别的怪兽没有；
用 2 张的话上升 1000 -/
theorem puzzle987_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (h : List Card) (l : List SetCard) (m o : List Monster) => State.setup
      { hand := h, spellTraps := l, monsters := m, deck := [umi] }
        { monsters := o, spellTraps := [bookOfMoon.toSet, mysticalSpaceTyphoon.toSet], deck := [hinotama] };
    let k := dragonsRage; let q := hHeatedHeart; let w := hunterDragon.toMonster; let d := hyo.toMonster .defense;
    let y := axeRaider.toMonster;
    [see (s [] [k.toSet] [w] [d]) ([.activateSet 0 none] ++ p ++ b ++ a 0 0),
      see (s [] [k.toFaceUp] [w] [d]) (b ++ a 0 0), see (s [] [k.toFaceUp] [y] [d]) (b ++ a 0 0),
      see (s [] [k.toSet] [w] [d]) (b ++ a 0 0),
      see (s [] [k.toFaceUp] [w] [d]) (b ++ [.attack 0 (some 0), .pass, .activateSet 1 (some (.spellTrap .mine 0))]
        ++ p ++ p),
      see (s [q] [] [y] [d]) ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ a 0 0),
      see (s [q] [] [y] [d]) [.activate 0 (some (.monster .opp 0))],
      see (s [q] [] [axeRaider.toMonster .faceDown] [d]) [.activate 0 (some (.monster .mine 0))],
      see (s [q] [] [y, y] [d]) ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ a 1 0),
      see (s [q] [] [y] [d]) ([.activate 0 (some (.monster .mine 0)), .activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s [q, q] [] [y] [d])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ [.activate 0 (some (.monster .mine 0))]
          ++ p ++ b ++ a 0 0)] =
    [some ([["猎龙"], [], [], [], [], ["冰"], ["龙之逆鳞"], ["月之书", "旋风"]], [[8000, 7500], [1700], [], [100], []]),
      some ([["猎龙"], [], [], [], [], ["冰"], ["龙之逆鳞"], ["月之书", "旋风"]], [[8000, 7500], [1700], [], [100], []]),
      some ([["巨斧袭击者"], [], [], [], [], ["冰"], ["龙之逆鳞"], ["月之书", "旋风"]], [[8000, 8000], [1700], [], [1150],
      []]), some ([["猎龙"], [], [], [], [], ["冰"], ["龙之逆鳞"], ["月之书", "旋风"]], [[8000, 8000], [1700], [], [100],
      []]), some ([["猎龙"], [], [], [], ["龙之逆鳞"], ["旋风", "冰"], [], ["月之书"]], [[8000, 8000], [1700], [], [100],
      []]), some ([["巨斧袭击者"], [], [], [], ["H-火热之心"], ["冰"], [], ["月之书", "旋风"]], [[8000, 7000], [2200], [],
      [1150], []]), none, none, some ([["巨斧袭击者", "巨斧袭击者"], [], [], [], ["H-火热之心"], ["冰"], [], ["月之书", "旋风"]],
      [[8000, 8000], [2200, 1700], [], [1150, 1150], []]), some ([["巨斧袭击者"], ["冰"], [], [], ["H-火热之心"], ["月之书"],
      [], ["旋风"]], [[8000, 8000], [1700], [800], [1150], [1200]]), some ([["巨斧袭击者"], [], [], [], ["H-火热之心",
      "H-火热之心"], ["冰"], [], ["月之书", "旋风"]], [[8000, 6500], [2700], [], [1150], []])] := by decide +kernel

/-- 强袭冲击：自己的怪兽宣言攻击时，那只怪兽的攻击力上升 700，这个回合有贯穿伤害，向攻击表示怪兽攻击、直接攻击时也能发动，主要阶段不能发动；一条连锁里能发动 2 张；处理的时候攻击怪兽已经变成里侧表示的话没有效果 -/
theorem puzzle987_slash_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (l : List SetCard) (m o : List Monster) => State.setup
      { spellTraps := l, monsters := m, deck := [umi] }
        { monsters := o, spellTraps := [bookOfMoon.toSet], deck := [hinotama] };
    let k := strikeSlash.toSet; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    [see (s [k] [y] [d]) (b ++ [.attack 0 (some 0), .activateSet 0 none] ++ p ++ p),
      see (s [k] [y] [axeRaider.toMonster]) (b ++ [.attack 0 (some 0), .activateSet 0 none] ++ p ++ p),
      see (s [k] [y] []) (b ++ [.attack 0 none, .activateSet 0 none] ++ p ++ p),
      see (s [k] [y] [d]) (b ++ [.attack 0 (some 0), .activateSet 0 none, .activateSet 0 (some (.monster .mine 0))]
        ++ p), see (s [k] [y] [d]) [.activateSet 0 none],
      see (s [k, k] [y] [d]) (b ++ [.attack 0 (some 0), .activateSet 0 none, .pass, .activateSet 0 none] ++ p ++ p),
      see (s [k] [y] [mysticalElf.toMonster .defense]) (b ++ a 0 0)] =
    [some ([["巨斧袭击者"], [], [], [], ["强袭冲击"], ["冰"], [], ["月之书"]], [[8000, 6800], [2400], [], [1150], []]),
      some ([["巨斧袭击者"], [], [], [], ["强袭冲击"], ["巨斧袭击者"], [], ["月之书"]], [[8000, 7300], [2400], [], [1150], []]),
      some ([["巨斧袭击者"], [], [], [], ["强袭冲击"], [], [], ["月之书"]], [[8000, 5600], [2400], [], [1150], []]),
      some ([["巨斧袭击者"], ["冰"], [], [], ["强袭冲击"], ["月之书"], [], []], [[8000, 8000], [1700], [800], [1150],
      [1200]]), none, some ([["巨斧袭击者"], [], [], [], ["强袭冲击", "强袭冲击"], ["冰"], [], ["月之书"]], [[8000, 6100],
      [3100], [], [1150], []]), some ([["巨斧袭击者"], ["圣精灵"], [], [], [], [], ["强袭冲击"], ["月之书"]], [[7700, 8000],
      [1700], [800], [1150], [2000]])] := by decide +kernel

/-! ## 残局 988：电子化天使-荼吉尼-

自己手卡有机械天使的绝对仪式（仪式召唤「电子化天使」仪式怪兽，等级合计要正好相同）、电子化天使-荼吉尼-（攻 2700，8 星；仪式召唤成功的场合，对方要把自己场上 1 只怪兽送去墓地）、小龙（攻 600，2 星）和青眼白龙（8 星），
场上有电子化天使-弁天-（攻 1800，6 星；被解放的场合，可以从卡组把 1 只天使族·光属性怪兽加入手卡），卡组有神力女武神（攻 1800，天使族·光属性）。对方场上有古代的机械巨人（攻 3000）。

解放手卡的青眼白龙，对方只能把古代的机械巨人送去墓地，再通常召唤小龙：2700 + 1800 + 600。解放电子化天使-弁天-和小龙，把神力女武神加入手卡来召唤的话是 2700 + 1800。 -/

def puzzle988 (lp : Nat) : State :=
  State.setup
    { hand := [machineAngelAbsoluteRitual, cyberAngelDakini, petitDragon, blueEyesWhiteDragon],
      monsters := [special cyberAngelBenten.toMonster], deck := [dunamesDarkWitch] }
    { lp, monsters := [ancientGearGolem.toMonster] }

theorem puzzle988_line :
    (puzzle988 5100).isLethal [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [2] [] false)),
      .trigger 0 none, .pass, .pass, .choose (some (.monster .opp 0)), .summon 0 [], .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle988_wins : (puzzle988 5100).Wins := by win_search

theorem puzzle988_lp5101 : ¬ (puzzle988 5101).Wins := by no_win_search

/-- 武神器-尾羽张：自己的主要阶段 1，从手卡送去墓地，这个回合自己 1 只「武神」怪兽有贯穿伤害，处理的时候要表侧表示。娱乐伙伴 尖刺鹰：1 回合 1 次，这个回合自己 1 只怪兽有贯穿伤害，自己也行。
已经有贯穿伤害的怪兽不能选，主要阶段 2 都不能发动 -/
theorem puzzle988_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] }
        { monsters := [hyo.toMonster .defense], spellTraps := [bookOfMoon.toSet], deck := [hinotama] };
    let k := bujingiIbis; let q := performapalSpikeagle.toMonster; let u := bujinYamato.toMonster;
    let y := axeRaider.toMonster; let x := bitelon.toMonster;
    let i := fun (j : Nat) => [Action.activate 0 (some (.monster .mine j))] ++ p;
    let w := fun (j : Nat) => [Action.ignite 0 [] (some (.monster .mine j))] ++ p;
    [see (s [k] [u]) (i 0 ++ b ++ a 0 0), see (s [k] [y]) [.activate 0 (some (.monster .mine 0))],
      see (s [k, k] [u]) (i 0 ++ [.activate 0 (some (.monster .mine 0))]),
      see (s [k] [bujinYamato.toMonster .faceDown]) [.activate 0 (some (.monster .mine 0))],
      see (s [k] [u]) (b ++ [.toMain2] ++ p ++ [.activate 0 (some (.monster .mine 0))]),
      see (s [k] [u]) [.activate 0 (some (.monster .mine 0)), .activateSet 0 (some (.monster .mine 0)), .pass, .pass],
      see (s [] [q, y]) (w 1 ++ b ++ a 1 0), see (s [] [q, y]) (w 0 ++ b ++ a 1 0),
      see (s [] [q, y]) (w 0 ++ [.ignite 0 [] (some (.monster .mine 1))]),
      see (s [] [q, x]) [.ignite 0 [] (some (.monster .mine 1))],
      see (s [] [q, y]) [.ignite 0 [] (some (.monster .opp 0))],
      see (s [] [q, y]) (b ++ [.toMain2] ++ p ++ [.ignite 0 [] (some (.monster .mine 1))]),
      see (s [] [q, y]) (w 0 ++ b ++ a 0 0)] =
    [some ([["武神-倭"], [], [], [], ["武神器-尾羽张"], ["冰"], [], ["月之书"]], [[8000, 7400], [1800], [], [200], []]),
      none, none, none, none, some ([["武神-倭"], ["冰"], [], [], ["武神器-尾羽张"], ["月之书"], [], []], [[8000, 8000],
      [1800], [800], [200], [1200]]), some ([["娱乐伙伴 尖刺鹰", "巨斧袭击者"], [], [], [], [], ["冰"], [], ["月之书"]],
      [[8000, 7500], [900, 1700], [], [900, 1150], []]), some ([["娱乐伙伴 尖刺鹰", "巨斧袭击者"], [], [], [], [], ["冰"],
      [], ["月之书"]], [[8000, 8000], [900, 1700], [], [900, 1150], []]), none, none, none, none,
      some ([["娱乐伙伴 尖刺鹰", "巨斧袭击者"], ["冰"], [], [], [], [], [], ["月之书"]], [[7700, 8000], [900, 1700], [800],
      [900, 1150], [1200]])] := by decide +kernel

/-! ## 残局 989：九尾狐

自己手卡有九尾狐（攻 2200，6 星；1 回合 1 次，解放 2 只怪兽，从手卡、墓地特殊召唤；从墓地特殊召唤的有贯穿伤害）和巨斧袭击者（攻 1700），场上有小龙（攻 600）和幸福恋人（攻 800），墓地还有一只九尾狐。
对方场上有守备表示的大型肉畜（守 600）。

解放小龙和幸福恋人，把墓地的九尾狐特殊召唤，它打倒大型肉畜，巨斧袭击者直接攻击：2200 − 600 + 1700。特殊召唤手卡的九尾狐的话没有贯穿伤害，让巨斧袭击者打倒大型肉畜，只有 2200。都不解放的话是 600 + 1700。 -/

def puzzle989 (lp : Nat) : State :=
  State.setup
    { hand := [nineTailedFox, axeRaider], grave := [nineTailedFox],
      monsters := [petitDragon.toMonster, happyLover.toMonster] }
    { lp, monsters := [greatAngus.toMonster .defense] }

theorem puzzle989_line :
    (puzzle989 3300).isLethal [.summon 1 [], .pass, .pass, .rise true 0 none [0, 1], .pass, .pass, .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle989_wins : (puzzle989 3300).Wins := by win_search

theorem puzzle989_lp3301 : ¬ (puzzle989 3301).Wins := by no_win_search

/-- 枪兵恶魔：1 回合 1 次，自己的怪兽（自己也行）向守备表示怪兽宣言攻击时，这个回合那只怪兽有贯穿伤害，后来的攻击也算；机皇兵 神智一型：1 回合 1 次，别的「机皇」怪兽，只有那次战斗。向攻击表示怪兽攻击、
直接攻击时不能发动。机皇兵 神智一型的攻击力上升别的「机皇」怪兽数量 × 100 -/
theorem puzzle989_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (l : List SetCard) (m o : List Monster) => State.setup
      { spellTraps := l, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    let k := lancerArchfiend.toMonster; let q := meklordArmyOfWisel.toMonster; let g := meklordArmyOfGranel.toMonster;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let w := greatAngus.toMonster .defense;
    let t := [Action.trigger 0 none] ++ p ++ p;
    [see (s [] [k, y] [d]) (b ++ [.attack 1 (some 0)] ++ t), see (s [] [k, y] [d]) (b ++ [.attack 0 (some 0)] ++ t),
      see (s [] [k, y] [d]) (b ++ [.attack 1 (some 0), .pass] ++ p ++ p),
      see (s [] [k, y] [y]) (b ++ [.attack 1 (some 0), .trigger 0 none]),
      see (s [] [k, y] [d, d]) (b ++ [.attack 1 (some 0)] ++ t ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s [] [k, y] [hyo.toMonster .faceDown]) (b ++ [.attack 1 (some 0)] ++ t),
      see (s [] [k, y] []) (b ++ [.attack 1 none, .trigger 0 none]),
      see (s [{ twinSwordsOfFlashingLightTryce.toFaceUp with attached := some 5 }] [k,
        { y with id := 5 }] [w, w]) (b ++ [.attack 1 (some 0)] ++ t ++ a 1 0),
      see (s [] [q, g] [d]) (b ++ [.attack 1 (some 0)] ++ t),
      see (s [] [q, g] [d]) (b ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s [] [q, y] [d]) (b ++ [.attack 1 (some 0), .trigger 0 none]),
      see (s [] [q, g] [y]) (b ++ [.attack 1 (some 0), .trigger 0 none]),
      see (s [{ twinSwordsOfFlashingLightTryce.toFaceUp with attached := some 5 }] [q,
        { g with id := 5 }] [w, w]) (b ++ [.attack 1 (some 0)] ++ t ++ a 1 0),
      see (s [] [q, q] [d]) (b ++ [.attack 0 (some 0)] ++ t)] =
    [some ([["枪兵恶魔", "巨斧袭击者"], [], [], [], [], ["冰"], [], []], [[8000, 7500], [1600, 1700], [], [1400, 1150],
      []]), some ([["枪兵恶魔", "巨斧袭击者"], [], [], [], [], ["冰"], [], []], [[8000, 7600], [1600, 1700], [], [1400,
      1150], []]), some ([["枪兵恶魔", "巨斧袭击者"], [], [], [], [], ["冰"], [], []], [[8000, 8000], [1600, 1700], [],
      [1400, 1150], []]), none, none, some ([["枪兵恶魔", "巨斧袭击者"], [], [], [], [], ["冰"], [], []], [[8000, 7500],
      [1600, 1700], [], [1400, 1150], []]), none, some ([["枪兵恶魔", "巨斧袭击者"], [], [], [], [], ["大型肉畜", "大型肉畜"],
      ["闪光之双剑-雷震"], []], [[8000, 6800], [1600, 1200], [], [1400, 1150], []]), some ([["机皇兵 神智一型", "机皇兵 神陆一型"],
      [], [], [], [], ["冰"], [], []], [[8000, 7500], [1900, 1700], [], [0, 1200], []]), none, none, none,
      some ([["机皇兵 神智一型", "机皇兵 神陆一型"], [], [], [], [], ["大型肉畜", "大型肉畜"], ["闪光之双剑-雷震"], []], [[8000, 7400],
      [1900, 1200], [], [0, 1200], []]), some ([["机皇兵 神智一型", "机皇兵 神智一型"], [], [], [], [], ["冰"], [], []],
      [[8000, 7300], [1900, 1900], [], [0, 0], []])] := by decide +kernel

/-! ## 残局 990：恶作剧风之幼龙妖精

自己手卡有恶作剧风之幼龙妖精（攻 1700；召唤·特殊召唤成功的场合，这个回合自己 1 只怪兽有贯穿伤害）、枪兵恶魔（攻 1600；1 回合 1 次，自己的怪兽向守备表示怪兽宣言攻击时，那只怪兽有贯穿伤害）和神力女武神（攻 1800），
场上有娱乐伙伴 尖刺鹰（攻 900；1 回合 1 次，这个回合自己 1 只怪兽有贯穿伤害）和巨斧袭击者（攻 1700）。对方场上有守备表示的牛头人（守 1000）和大型肉畜（守 600）。

通常召唤恶作剧风之幼龙妖精，2 只怪兽有贯穿伤害：1700 + 1700 + 900 − 1000 − 600。通常召唤枪兵恶魔的话少 100。通常召唤神力女武神的话，只有 1 只怪兽有贯穿伤害。 -/

def puzzle990 (lp : Nat) : State :=
  State.setup
    { hand := [feedranTheWindsOfMischief, lancerArchfiend, dunamesDarkWitch],
      monsters := [performapalSpikeagle.toMonster, axeRaider.toMonster] }
    { lp, monsters := [battleOx.toMonster .defense, greatAngus.toMonster .defense] }

theorem puzzle990_line :
    (puzzle990 2700).isLethal [.summon 0 [], .trigger 0 (some (.monster .mine 0)), .pass, .pass,
      .ignite 0 [] (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 1), .pass,
      .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle990_wins : (puzzle990 2700).Wins := by win_search

theorem puzzle990_lp2701 : ¬ (puzzle990 2701).Wins := by no_win_search

/-- 恶作剧风之幼龙妖精：召唤·特殊召唤成功的场合，这个回合自己 1 只怪兽有贯穿伤害；对方回合，这张卡以外的 1 只表侧表示怪兽变更表示形式，那之后，这张卡回到手卡，不能选自己、里侧表示的怪兽；1 回合各能用 1 次 -/
theorem puzzle990_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (h g : List Card) (m o : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    let k := feedranTheWindsOfMischief; let n := k.toMonster; let d := hyo.toMonster .defense;
    let y := axeRaider.toMonster;
    let t := fun (j : Nat) => [Action.trigger 0 (some (.monster .mine j))] ++ p;
    let q := fun (i : Nat) (t : Target) => [Action.toBattle, .pass, .quick i (some t), .pass, .pass];
    [see (s [k] [] [y] [d]) ([.summon 0 []] ++ t 0 ++ b ++ a 0 0),
      see (s [k] [] [y] [d]) ([.summon 0 []] ++ t 1 ++ b ++ a 1 0),
      see (s [monsterReborn] [k] [y] [d]) ([.activate 0 (some (.grave .mine 0))] ++ p ++ t 0 ++ b ++ a 0 0),
      see (s [k] [] [y] [d]) [.summon 0 [], .trigger 0 (some (.monster .opp 0))],
      see (s [k, monsterReborn] [k] [y] [d])
        ([.summon 0 []] ++ t 0 ++ [.activate 0 (some (.grave .mine 0))]
          ++ p ++ [.trigger 0 (some (.monster .mine 0))]),
      see (s [] [] [y] [n]) (q 0 (.monster .mine 0)), see (s [] [] [y] [n, y]) (q 0 (.monster .opp 1)),
      see (s [] [] [y] [n]) [.toBattle, .pass, .quick 0 (some (.monster .opp 0))],
      see (s [] [] [axeRaider.toMonster .faceDown] [n]) [.toBattle, .pass, .quick 0 (some (.monster .mine 0))],
      see (s [] [] [y] [n, n]) (q 0 (.monster .mine 0) ++ [.toBattle, .pass, .quick 0 (some (.monster .mine 0))]),
      see (s [] [] [n, y] [d]) [.quick 0 (some (.monster .mine 1))],
      see (s [] [] [y] [n]) (b ++ [.attack 0 (some 0), .pass, .quick 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["巨斧袭击者", "恶作剧风之幼龙妖精"], [], [], [], [], ["冰"], [], []], [[8000, 7500], [1700, 1700], [], [1150, 0],
      []]), some ([["巨斧袭击者", "恶作剧风之幼龙妖精"], [], [], [], [], ["冰"], [], []], [[8000, 7500], [1700, 1700], [],
      [1150, 0], []]), some ([["巨斧袭击者", "恶作剧风之幼龙妖精"], [], [], [], ["死者苏生"], ["冰"], [], []], [[8000, 7500],
      [1700, 1700], [], [1150, 0], []]), none, none, some ([["巨斧袭击者"], [], [], ["恶作剧风之幼龙妖精"], [], [], [], []],
      [[8000, 8000], [1700], [], [1150], []]), some ([["巨斧袭击者"], ["巨斧袭击者"], [], ["恶作剧风之幼龙妖精"], [], [], [], []],
      [[8000, 8000], [1700], [1700], [1150], [1150]]), none, none, none, none, some ([["巨斧袭击者"], [], [],
      ["恶作剧风之幼龙妖精"], [], [], [], []], [[8000, 8000], [1700], [], [1150], []])] := by decide +kernel

/-- No.83 银河女王：1 回合 1 次，取除 1 个超量素材，自己场上现在的全部怪兽（里侧表示的也算）不会被战斗破坏，有贯穿伤害，后来召唤的没有 -/
theorem puzzle990_queen_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (x : List (Card × Bool)) (m o : List Monster) => State.setup
      { hand := [axeRaider], monsters :=
        { special number83GalaxyQueen.toMonster .extra with xyzMats := x } :: m, deck := [umi] }
          { monsters := o, deck := [hinotama] };
    let x := [(hyo, false)]; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let w := [Action.ignite 0 [0] none] ++ p;
    [see (s x [y] [d]) (w ++ b ++ a 1 0), see (s x [y] [seiyaryu.toMonster]) (w ++ b ++ a 1 0),
      see (s x [y] [seiyaryu.toMonster]) (b ++ a 1 0), see (s x [y] [d]) (b ++ a 1 0),
      see (s [] [y] [d]) [.ignite 0 [] none],
      see (s [(hyo, false), (petitDragon, false)] [y] [d]) (w ++ [.ignite 0 [0] none]),
      see (s x [] [d]) (w ++ [.summon 0 []] ++ p ++ b ++ a 1 0),
      see (s x [axeRaider.toMonster .faceDown] [d]) (w ++ [.changePosition 1] ++ p ++ b ++ a 1 0)] =
    [some ([["No.83 银河女王", "巨斧袭击者"], [], ["巨斧袭击者"], [], ["冰"], ["冰"], [], []], [[8000, 7500], [500, 1700], [],
      [500, 1150], []]), some ([["No.83 银河女王", "巨斧袭击者"], ["圣夜龙"], ["巨斧袭击者"], [], ["冰"], [], [], []], [[7200,
      8000], [500, 1700], [2500], [500, 1150], [2300]]), some ([["No.83 银河女王"], ["圣夜龙"], ["巨斧袭击者"], [],
      ["巨斧袭击者"], [], [], []], [[7200, 8000], [500], [2500], [500], [2300]]), some ([["No.83 银河女王", "巨斧袭击者"], [],
      ["巨斧袭击者"], [], [], ["冰"], [], []], [[8000, 8000], [500, 1700], [], [500, 1150], []]), none, none,
      some ([["No.83 银河女王", "巨斧袭击者"], [], [], [], ["冰"], ["冰"], [], []], [[8000, 8000], [500, 1700], [], [500,
      1150], []]), some ([["No.83 银河女王", "巨斧袭击者"], [], ["巨斧袭击者"], [], ["冰"], ["冰"], [], []], [[8000, 7500],
      [500, 1700], [], [500, 1150], []])] := by decide +kernel

/-! ## 残局 993～1000 用到的替身：导入不了的素材和「凭依」「炼狱」卡 -/

/-- Y-龙头（密码 65622692）的替身：XY-神龙炮、XYZ-神龙炮、YZ-战车龙接触融合的素材。

导入不了（同盟怪兽），这里只写卡名和数值。 -/
def yDragonHead : Card :=
  { name := "Y-龙头", kind := .monster { level := 4, atk := 1500, dfn := 1600, race := .machine, attr := .light },
    series := ["A-to-Z"] }

/-- Z-金属履带（密码 64500000）的替身：XYZ-神龙炮、XZ-战车炮、YZ-战车龙接触融合的素材。

导入不了（同盟怪兽），这里只写卡名和数值。 -/
def zMetalTank : Card :=
  { name := "Z-金属履带", kind := .monster { level := 4, atk := 1500, dfn := 1300, race := .machine, attr := .light },
    series := ["A-to-Z"] }

/-- W-弹射飞翼（密码 96300057）的替身：VW-强击虎接触融合的素材。

导入不了（同盟怪兽），这里只写卡名和数值。 -/
def wWingCatapult : Card :=
  { name := "W-弹射飞翼", kind := .monster { level := 4, atk := 1300, dfn := 1500, race := .machine, attr := .light },
    series := ["A-to-Z"] }

/-- 新空间侠·水波海豚（密码 17955766）的替身：元素英雄 风暴新宇侠接触融合的素材。

导入不了（看对方的手卡），这里只写卡名和数值。 -/
def neoSpacianAquaDolphin : Card :=
  { name := "新空间侠·水波海豚",
    kind := .monster { level := 3, atk := 600, dfn := 800, race := .warrior, attr := .water },
    series := ["Neo-Spacian"] }

/-- 神炎皇 乌利亚（密码 6007213）的替身：混沌幻魔 阿米泰尔接触融合的素材。

导入不了（把 3 张陷阱卡送去墓地特殊召唤，攻击力看墓地的永续陷阱卡），这里只写卡名和数值。 -/
def uriaLordOfSearingFlames : Card :=
  { name := "神炎皇 乌利亚", kind := .monster { level := 10, atk := 0, dfn := 0, race := .pyro, attr := .fire, nomi := true },
    series := ["Sacred Beast"] }

/-- 降雷皇 哈蒙（密码 32491822）的替身：混沌幻魔 阿米泰尔接触融合的素材。

导入不了（把 3 张永续魔法卡送去墓地特殊召唤），这里只写卡名和数值。 -/
def hamonLordOfStrikingThunder : Card :=
  { name := "降雷皇 哈蒙",
    kind := .monster { level := 10, atk := 4000, dfn := 4000, race := .thunder, attr := .light, nomi := true },
    series := ["Sacred Beast"] }

/-- 幻魔皇 拉比艾尔（密码 69890967）的替身：混沌幻魔 阿米泰尔接触融合的素材。

导入不了（对方召唤时特殊召唤衍生物），这里只写卡名和数值。 -/
def ravielLordOfPhantasms : Card :=
  { name := "幻魔皇 拉比艾尔",
    kind := .monster { level := 10, atk := 4000, dfn := 4000, race := .fiend, attr := .dark, nomi := true },
    series := ["Sacred Beast", "Phantasm"] }

/-- 剑斗兽 绳斗（密码 78868776）的替身：剑斗兽 希拉克略接触融合的素材。

导入不了（战斗阶段结束时回到卡组），这里只写卡名和数值。 -/
def gladiatorBeastLaquari : Card :=
  { name := "剑斗兽 绳斗", kind := .monster { level := 4, atk := 1800, dfn := 400, race := .beastWarrior, attr := .fire },
    series := ["Gladiator", "Gladiator Beast"] }

/-- 凭依连携（密码 65046521）的替身：「凭依觉醒」怪兽被送去墓地的场合把它从卡组加入手卡。

导入不了（从手卡·墓地特殊召唤之后，自己场上的怪兽的属性有 2 种以上的话再破坏 1 张卡），这里只写卡名和种类，写成总是
不能发动（`ifControl`：要 99 只怪兽）。 -/
def possessedPartnerships : Card :=
  { name := "凭依连携", kind := .trap .normal .free .nothing, series := ["Possessed"], ifControl := [{ count := 99 }] }

/-- 炼狱的灾天（密码 7337976）的替身：狱火机·莉莉丝不破坏的表侧表示的「炼狱」卡。

导入不了（对象最多有自己场上的「狱火机」怪兽那么多），这里只写卡名和种类，写成总是不能发动。 -/
def voidApocalypse : Card :=
  { name := "炼狱的灾天", kind := .spell .continuous .nothing, series := ["Void"], ifControl := [{ count := 99 }] }

/-! ## 残局 991：凭依装着-奥丝

自己手卡有双生精灵（攻 1900），卡组有凭依装着-奥丝（攻 1850；把自己场上的「地灵使 奥丝」和 1 只地属性怪兽送去墓地，从手卡·卡组特殊召唤；这个方法特殊召唤的有贯穿伤害），场上有地灵使 奥丝（攻 500）和猛犸的墓场
（攻 1200，地属性）。对方场上有守备表示的牛头人（守 1000）。

把地灵使 奥丝和猛犸的墓场送去墓地，从卡组特殊召唤凭依装着-奥丝，它打倒牛头人，双生精灵直接攻击：1850 − 1000 + 1900。都留在场上的话，要双生精灵打倒牛头人，只有 500 + 1200。先通常召唤双生精灵、把它
（也是地属性）送去墓地的话是 1850 − 1000 + 1200。 -/

def puzzle991 (lp : Nat) : State :=
  State.setup
    { hand := [geminiElf], deck := [familiarPossessedAussa],
      monsters := [aussaTheEarthCharmer.toMonster, mammothGraveyard.toMonster] }
    { lp, monsters := [battleOx.toMonster .defense] }

theorem puzzle991_line :
    (puzzle991 2750).isLethal [.summon 0 [], .pass, .pass, .proc 0 false [0, 4] .deck, .pass, .pass, .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle991_wins : (puzzle991 2750).Wins := by win_search

theorem puzzle991_lp2751 : ¬ (puzzle991 2751).Wins := by no_win_search

/-- 凭依装着-奥丝：把自己场上表侧表示的「地灵使 奥丝」和 1 只地属性怪兽（另 1 只「地灵使 奥丝」也行）送去墓地，从手卡·卡组特殊召唤（`Action.proc`；攻击表示或者守备表示），场上有 5 只怪兽也行；
里侧表示的、别的属性的、只有 1 只、多送 1 只、从墓地都不行。这个方法特殊召唤的有贯穿伤害，通常召唤的、用死者苏生特殊召唤的没有 -/
theorem puzzle991_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (h e g : List Card) (m o : List Monster) => State.setup
      { hand := h, deck := umi :: e, grave := g, monsters := m } { monsters := o, deck := [hinotama] };
    let k := familiarPossessedAussa; let c := aussaTheEarthCharmer.toMonster;
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    [see (s [k] [] [] [c, y] [d]) (f 0 [0, 4] .hand ++ b ++ a 0 0),
      see (s [] [k] [] [c, y] [d]) (f 1 [0, 4] .deck ++ b ++ a 0 0),
      see (s [] [k] [] [c, y] [d]) ([.proc 1 true [0, 4] .deck] ++ p),
      see (s [] [k] [] [c, c] [d]) (f 1 [0, 4] .deck),
      see (s [] [k] [] [c, y, c, y, y] [d]) (f 1 [8, 12] .deck),
      see (s [] [k] [] [c, hyo.toMonster] [d]) [.proc 1 false [0, 4] .deck],
      see (s [] [k] [] [aussaTheEarthCharmer.toMonster .faceDown, y] [d]) [.proc 1 false [0, 4] .deck],
      see (s [] [k] [] [c, axeRaider.toMonster .faceDown] [d]) [.proc 1 false [0, 4] .deck],
      see (s [] [k] [] [c] [d]) [.proc 1 false [0] .deck],
      see (s [] [k] [] [c, y, y] [d]) [.proc 1 false [0, 4, 8] .deck],
      see (s [] [k] [] [y, eriaTheWaterCharmer.toMonster] [d]) [.proc 1 false [0, 4] .deck],
      see (s [] [] [k] [c, y] [d]) [.proc 0 false [0, 4] .grave],
      see (s [k] [] [] [] [d]) ([.summon 0 []] ++ p ++ b ++ a 0 0),
      see (s [monsterReborn] [] [k] [] [d]) ([.activate 0 (some (.grave .mine 0))] ++ p ++ b ++ a 0 0)] =
    [some ([["凭依装着-奥丝"], [], [], [], ["地灵使 奥丝", "巨斧袭击者"], ["冰"], [], [], ["海"], ["火球"]], [[8000, 7350], [1850],
      [], [1500], []]), some ([["凭依装着-奥丝"], [], [], [], ["地灵使 奥丝", "巨斧袭击者"], ["冰"], [], [], ["海"], ["火球"]],
      [[8000, 7350], [1850], [], [1500], []]), some ([["凭依装着-奥丝"], ["冰"], [], [], ["地灵使 奥丝", "巨斧袭击者"], [], [],
      [], ["海"], ["火球"]], [[8000, 8000], [1850], [800], [1500], [1200]]), some ([["凭依装着-奥丝"], ["冰"], [], [],
      ["地灵使 奥丝", "地灵使 奥丝"], [], [], [], ["海"], ["火球"]], [[8000, 8000], [1850], [800], [1500], [1200]]),
      some ([["地灵使 奥丝", "巨斧袭击者", "巨斧袭击者", "凭依装着-奥丝"], ["冰"], [], [], ["地灵使 奥丝", "巨斧袭击者"], [], [], [], ["海"],
      ["火球"]], [[8000, 8000], [500, 1700, 1700, 1850], [800], [1500, 1150, 1150, 1500], [1200]]), none, none,
      none, none, none, none, none, some ([["凭依装着-奥丝"], [], [], [], [], ["冰"], [], [], ["海"], ["火球"]], [[8000,
      8000], [1850], [], [1500], []]), some ([["凭依装着-奥丝"], [], [], [], ["死者苏生"], ["冰"], [], [], ["海"], ["火球"]],
      [[8000, 8000], [1850], [], [1500], []])] := by decide +kernel

/-- 凭依装着-奥丝：变成里侧守备表示（月之书）、再变成表侧表示之后，也还是「这个方法特殊召唤的」，还有贯穿伤害；从卡组特殊召唤的时候，对方可以用神之警告无效 -/
theorem puzzle991_lost_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (h : List Card) (l : List SetCard) => State.setup
      { hand := h, deck := [umi, familiarPossessedAussa],
        monsters := [aussaTheEarthCharmer.toMonster, axeRaider.toMonster] }
      { spellTraps := l, monsters := [hyo.toMonster .defense], deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    let q := [Action.activate 0 (some (.monster .mine 0))] ++ p;
    [see (s [bookOfTaiyou] []) (f 1 [0, 4] .deck ++ b ++ a 0 0),
      see (s [bookOfMoon, bookOfTaiyou] []) (f 1 [0, 4] .deck ++ q ++ q ++ b ++ a 0 0),
      see (s [] [solemnWarning.toSet]) ([.proc 1 false [0, 4] .deck, .activateSet 0 none] ++ p),
      see (s [] [solemnWarning.toSet]) ([.proc 1 false [0, 4] .deck, .pass] ++ p)] =
    [some ([["凭依装着-奥丝"], [], ["太阳之书"], [], ["地灵使 奥丝", "巨斧袭击者"], ["冰"], [], [], ["海"], ["火球"]], [[8000, 7350],
      [1850], [], [1500], []]), some ([["凭依装着-奥丝"], [], [], [], ["地灵使 奥丝", "巨斧袭击者", "月之书", "太阳之书"], ["冰"], [],
      [], ["海"], ["火球"]], [[8000, 7350], [1850], [], [1500], []]), some ([[], ["冰"], [], [], ["地灵使 奥丝", "巨斧袭击者",
      "凭依装着-奥丝"], ["神之警告"], [], [], ["海"], ["火球"]], [[8000, 6000], [], [800], [], [1200]]), some ([["凭依装着-奥丝"],
      ["冰"], [], [], ["地灵使 奥丝", "巨斧袭击者"], [], [], ["神之警告"], ["海"], ["火球"]], [[8000, 8000], [1850], [800],
      [1500], [1200]])] := by decide +kernel

/-- 凭依装着-艾莉娅、希塔、薇茵：要「水灵使 艾莉娅」和水属性、「火灵使 希塔」和炎属性、「风灵使 薇茵」和风属性怪兽，别的「灵使」、别的属性不行 -/
theorem puzzle991_kin_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (k : Card) (m : List Monster) => State.setup
      { deck := [k], monsters := m } { monsters := [hyo.toMonster .defense], deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    let e := eriaTheWaterCharmer.toMonster; let h := hiitaTheFireCharmer.toMonster;
    let w := wynnTheWindCharmer.toMonster; let x := c7ColoredFish.toMonster; let u := greatAngus.toMonster;
    let v := phantomGryphon.toMonster;
    let ke := familiarPossessedEria; let kh := familiarPossessedHiita; let kw := familiarPossessedWynn;
    [see (s ke [e, x]) (f 0 [0, 4] .deck ++ b ++ a 0 0), see (s ke [e, u]) [.proc 0 false [0, 4] .deck],
      see (s ke [h, x]) [.proc 0 false [0, 4] .deck], see (s kh [h, u]) (f 0 [0, 4] .deck ++ b ++ a 0 0),
      see (s kh [h, v]) [.proc 0 false [0, 4] .deck], see (s kh [w, u]) [.proc 0 false [0, 4] .deck],
      see (s kw [w, v]) (f 0 [0, 4] .deck ++ b ++ a 0 0), see (s kw [w, x]) [.proc 0 false [0, 4] .deck],
      see (s kw [e, v]) [.proc 0 false [0, 4] .deck]] =
    [some ([["凭依装着-艾莉娅"], [], [], [], ["水灵使 艾莉娅", "彩虹鱼"], ["冰"], [], [], [], ["火球"]], [[8000, 7350], [1850], [],
      [1500], []]), none, none, some ([["凭依装着-希塔"], [], [], [], ["火灵使 希塔", "大型肉畜"], ["冰"], [], [], [], ["火球"]],
      [[8000, 7350], [1850], [], [1500], []]), none, none, some ([["凭依装着-薇茵"], [], [], [], ["风灵使 薇茵", "幻之狮鹫"],
      ["冰"], [], [], [], ["火球"]], [[8000, 7350], [1850], [], [1500], []]), none, none] := by decide +kernel

/-! ## 残局 992：凭依装着-莱娜

自己手卡有神力女武神（攻 1800），卡组有凭依装着-莱娜（攻 1850；把自己场上的「光灵使 莱娜」和 1 只光属性怪兽送去墓地，从手卡·卡组特殊召唤；这个方法特殊召唤的有贯穿伤害，
特殊召唤时可以把 1 只守备力 1500 的魔法师族怪兽加入手卡）和凭依装着-奥丝（攻 1850），场上有光灵使 莱娜（攻 500）和幸福恋人（攻 800，光属性）。对方场上有守备表示的冰（守 1200）。

把光灵使 莱娜和幸福恋人送去墓地，从卡组特殊召唤凭依装着-莱娜，把凭依装着-奥丝加入手卡来通常召唤：1850 − 1200 + 1850。通常召唤神力女武神的话少 50。 -/

def puzzle992 (lp : Nat) : State :=
  State.setup
    { hand := [dunamesDarkWitch], deck := [familiarPossessedLyna, familiarPossessedAussa],
      monsters := [lynaTheLightCharmer.toMonster, happyLover.toMonster] }
    { lp, monsters := [hyo.toMonster .defense] }

theorem puzzle992_line :
    (puzzle992 2500).isLethal [.proc 0 false [0, 4] .deck, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle992_wins : (puzzle992 2500).Wins := by win_search

theorem puzzle992_lp2501 : ¬ (puzzle992 2501).Wins := by no_win_search

/-- 凭依装着-莱娜：这个方法特殊召唤时，可以从卡组把 1 只守备力 1500 的魔法师族怪兽加入手卡，「凭依装着-莱娜」、守备力不是 1500 的、别的种族不行，可以不发动，卡组没有的话不能发动；通常召唤的、
用死者苏生特殊召唤的不能发动；没有 1 回合 1 次的限制 -/
theorem puzzle992_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := familiarPossessedLyna; let c := lynaTheLightCharmer.toMonster; let y := dunamesDarkWitch.toMonster;
    let d := hyo.toMonster .defense;
    let s := fun (h e : List Card) (m : List Monster) => State.setup
      { hand := h, deck := k :: e, monsters := m, grave := [k] } { monsters := [d], deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o];
    let t := [Action.trigger 0 none] ++ p; let w := fun (j : Nat) => [Action.choose (some (.deck j false))];
    let e := [k, eriaTheWaterCharmer, xHeadCannon, magidog, hiitaTheFireCharmer];
    [see (s [] e [c, y]) (f 0 [0, 4] .deck ++ t ++ w 1), see (s [k] e [c, y]) (f 0 [0, 4] .hand ++ t ++ w 2),
      see (s [] e [c, y]) (f 0 [0, 4] .deck ++ t ++ w 0), see (s [] e [c, y]) (f 0 [0, 4] .deck ++ t ++ w 2),
      see (s [] e [c, y]) (f 0 [0, 4] .deck ++ t ++ w 3),
      see (s [] e [c, y]) ([.proc 0 false [0, 4] .deck, .pass] ++ p ++ b ++ a 0 0),
      see (s [] [k, magidog] [c, y]) [.proc 0 false [0, 4] .deck, .trigger 0 none],
      see (s [k] e []) [.summon 0 [], .trigger 0 none],
      see (s [monsterReborn] e []) ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none]),
      see (s [] e [c, axeRaider.toMonster]) [.proc 0 false [0, 4] .deck],
      see (s [] e [c, y, c, y]) (f 0 [0, 4] .deck ++ t ++ w 1 ++ f 0 [0, 4] .deck ++ t ++ w 2)] =
    [some ([["凭依装着-莱娜"], ["冰"], ["水灵使 艾莉娅"], [], ["凭依装着-莱娜", "光灵使 莱娜", "神力女武神"], [], [], [], ["凭依装着-莱娜",
      "X-首领加农", "魔法犬", "火灵使 希塔"], ["火球"]], [[8000, 8000], [1850], [800], [1500], [1200]]), some ([["凭依装着-莱娜"],
      ["冰"], ["水灵使 艾莉娅"], [], ["凭依装着-莱娜", "光灵使 莱娜", "神力女武神"], [], [], [], ["凭依装着-莱娜", "凭依装着-莱娜", "X-首领加农",
      "魔法犬", "火灵使 希塔"], ["火球"]], [[8000, 8000], [1850], [800], [1500], [1200]]), none, none, none,
      some ([["凭依装着-莱娜"], [], [], [], ["凭依装着-莱娜", "光灵使 莱娜", "神力女武神"], ["冰"], [], [], ["凭依装着-莱娜", "水灵使 艾莉娅",
      "X-首领加农", "魔法犬", "火灵使 希塔"], ["火球"]], [[8000, 7350], [1850], [], [1500], []]), none, none, none, none,
      some ([["凭依装着-莱娜", "凭依装着-莱娜"], ["冰"], ["水灵使 艾莉娅", "火灵使 希塔"], [], ["凭依装着-莱娜", "光灵使 莱娜", "神力女武神", "光灵使 莱娜",
      "神力女武神"], [], [], [], ["X-首领加农", "魔法犬"], ["火球"]], [[8000, 8000], [1850, 1850], [800], [1500, 1500],
      [1200]])] := by decide +kernel

/-- 凭依装着-达克：加入手卡的是 3 星或者 4 星的魔法师族·光属性怪兽，2 星、5 星、暗属性、天使族的不行，卡组没有的话不能发动 -/
theorem puzzle992_dharc_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := familiarPossessedDharc; let u := dharcTheDarkCharmer; let c := u.toMonster; let y := opticlops.toMonster;
    let s := fun (h e : List Card) (m : List Monster) => State.setup
      { hand := h, deck := k :: e, monsters := m }
      { monsters := [hyo.toMonster .defense], deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o];
    let t := [Action.trigger 0 none] ++ p; let w := fun (j : Nat) => [Action.choose (some (.deck j false))];
    let e := [lynaTheLightCharmer, familiarPossessedLyna, luckyTrinket, illWitch, u, dunamesDarkWitch];
    [see (s [] e [c, y]) (f 0 [0, 4] .deck ++ t ++ w 0), see (s [k] e [c, y]) (f 0 [0, 4] .hand ++ t ++ w 2),
      see (s [] e [c, y]) (f 0 [0, 4] .deck ++ t ++ w 2), see (s [] e [c, y]) (f 0 [0, 4] .deck ++ t ++ w 3),
      see (s [] e [c, y]) (f 0 [0, 4] .deck ++ t ++ w 4), see (s [] e [c, y]) (f 0 [0, 4] .deck ++ t ++ w 5),
      see (s [] e [c, y]) ([.proc 0 false [0, 4] .deck, .pass] ++ p ++ b ++ a 0 0),
      see (s [] [luckyTrinket] [c, y]) [.proc 0 false [0, 4] .deck, .trigger 0 none],
      see (s [] e [c, axeRaider.toMonster]) [.proc 0 false [0, 4] .deck]] =
    [some ([["凭依装着-达克"], ["冰"], ["光灵使 莱娜"], [], ["暗灵使 达克", "红色独眼巨人"], [], [], [], ["凭依装着-莱娜", "神圣能量", "塞壬",
      "暗灵使 达克", "神力女武神"], ["火球"]], [[8000, 8000], [1850], [800], [1500], [1200]]), some ([["凭依装着-达克"], ["冰"],
      ["凭依装着-莱娜"], [], ["暗灵使 达克", "红色独眼巨人"], [], [], [], ["凭依装着-达克", "光灵使 莱娜", "神圣能量", "塞壬", "暗灵使 达克", "神力女武神"],
      ["火球"]], [[8000, 8000], [1850], [800], [1500], [1200]]), none, none, none, none, some ([["凭依装着-达克"], [],
      [], [], ["暗灵使 达克", "红色独眼巨人"], ["冰"], [], [], ["光灵使 莱娜", "凭依装着-莱娜", "神圣能量", "塞壬", "暗灵使 达克", "神力女武神"],
      ["火球"]], [[8000, 7350], [1850], [], [1500], []]), none, none] := by decide +kernel

/-! ## 残局 993：凭依觉醒-大稻荷火

自己手卡有地碎（对方守备力最高的 1 只表侧表示怪兽破坏）和巨斧袭击者（攻 1700），卡组有凭依觉醒-大稻荷火（攻 2000；把自己场上的 1 只魔法师族怪兽和 1 只 4 星以下的炎属性怪兽送去墓地，从手卡·卡组特殊召唤；
这个方法特殊召唤时，给与对方为对方场上 1 只怪兽的原本攻击力数值的伤害），场上有火灵使 希塔（攻 500，魔法师族）和战斗橄榄球员（攻 1000，炎属性）。对方场上有古代的机械巨人（攻 3000）。

先特殊召唤凭依觉醒-大稻荷火，给与 3000 的伤害，再用地碎破坏古代的机械巨人：3000 + 2000 + 1700。先用地碎的话，凭依觉醒-大稻荷火没有能选的怪兽，只有 2000 + 1700。 -/

def puzzle993 (lp : Nat) : State :=
  State.setup
    { hand := [smashingGround, axeRaider], deck := [awakeningOfThePossessedGreaterInariFire],
      monsters := [hiitaTheFireCharmer.toMonster, battleFootballer.toMonster] }
    { lp, monsters := [ancientGearGolem.toMonster] }

theorem puzzle993_line :
    (puzzle993 6700).isLethal [.summon 1 [], .pass, .pass, .proc 0 false [0, 4] .deck, .trigger 0 none, .pass,
      .pass, .choose (some (.monster .opp 0)), .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle993_wins : (puzzle993 6700).Wins := by win_search

theorem puzzle993_lp6701 : ¬ (puzzle993 6701).Wins := by no_win_search

/-- 凭依觉醒-恶魔勾魂兽：送去墓地的是自己场上表侧表示的 1 只魔法师族怪兽和 1 只 4 星以下的地属性怪兽（1 只怪兽不能算 2 只）。这个方法特殊召唤时，可以把自己墓地 1 只 4 星以下的怪兽特殊召唤，效果无效
（激昂的牛头人不再给贯穿伤害）；从场上送去墓地的场合，可以把卡组 1 张「地灵术」卡或「凭依」魔法·陷阱卡加入手卡，从卡组送去墓地的不行。各 1 回合只能用 1 次 -/
theorem puzzle993_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := awakeningOfThePossessedNefariouserArchfiend; let c := aussaTheEarthCharmer.toMonster;
    let x := magidog.toMonster; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, deck := [k, spiritualFireArtKurenai, possessedPartnerships], grave := g, monsters := m }
        { monsters := [d], deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o];
    let t := [Action.trigger 0 none] ++ p; let w := fun (j : Nat) => [Action.choose (some (.gy j false))];
    let v := fun (j : Nat) => [Action.choose (some (.deck j false))]; let g := [enragedBattleOx, summonedSkull];
    [see (s [] g [x, y]) (f 0 [0, 4] .deck ++ t ++ w 3),
      see (s [k] g [x, y]) (f 0 [0, 4] .hand ++ t ++ w 0 ++ b ++ a 1 0),
      see (s [] g [battleOx.toMonster, x, y]) (f 0 [4, 8] .deck ++ t ++ w 0 ++ b ++ a 0 0),
      see (s [] g [x, y]) (f 0 [0, 4] .deck ++ t ++ w 1), see (s [] g [c, c]) (f 0 [0, 4] .deck),
      see (s [] g [c]) [.proc 0 false [0] .deck], see (s [] g [y, y]) [.proc 0 false [0, 4] .deck],
      see (s [] g [x, greatAngus.toMonster]) [.proc 0 false [0, 4] .deck],
      see (s [] g [x, battleSteer.toMonster]) [.proc 0 false [0, 4] .deck],
      see (s [] g [magidog.toMonster .faceDown, y]) [.proc 0 false [0, 4] .deck],
      see (s [k] g [y]) ([.summon 0 [0]] ++ p ++ [.trigger 0 none]),
      see (s [k] g [x, y, x, y]) (f 0 [0, 4] .deck ++ t ++ w 0 ++ f 0 [0, 4] .hand ++ [.trigger 0 none]),
      see (s [offeringsToTheDoomed] g [k.toMonster]) ([.activate 0 (some (.monster .mine 0))] ++ p ++ t ++ v 2),
      see (s [offeringsToTheDoomed] g [k.toMonster]) ([.activate 0 (some (.monster .mine 0))] ++ p ++ t ++ v 1),
      see (s [foolishBurial] g [y]) ([.activate 0 none] ++ p ++ v 0 ++ [.trigger 0 none])] =
    [some ([["凭依觉醒-恶魔勾魂兽", "巨斧袭击者"], ["冰"], [], [], ["激昂的牛头人", "恶魔召唤", "魔法犬"], [], [], [], ["火灵术-「红」", "凭依连携"],
      ["火球"]], [[8000, 8000], [2000, 1700], [800], [200, 1150], [1200]]), some ([["凭依觉醒-恶魔勾魂兽", "激昂的牛头人"], [],
      [], [], ["恶魔召唤", "魔法犬", "巨斧袭击者"], ["冰"], [], [], ["凭依觉醒-恶魔勾魂兽", "火灵术-「红」", "凭依连携"], ["火球"]], [[8000,
      8000], [2000, 1700], [], [200, 1000], []]), some ([["牛头人", "凭依觉醒-恶魔勾魂兽", "激昂的牛头人"], [], [], [], ["恶魔召唤",
      "魔法犬", "巨斧袭击者"], ["冰"], [], [], ["火灵术-「红」", "凭依连携"], ["火球"]], [[8000, 8000], [1700, 2000, 1700], [],
      [1000, 200, 1000], []]), none, some ([["凭依觉醒-恶魔勾魂兽"], ["冰"], [], [], ["激昂的牛头人", "恶魔召唤", "地灵使 奥丝",
      "地灵使 奥丝"], [], [], [], ["火灵术-「红」", "凭依连携"], ["火球"]], [[8000, 8000], [2000], [800], [200], [1200]]), none,
      none, none, none, none, none, none, some ([[], ["冰"], ["凭依连携"], [], ["激昂的牛头人", "恶魔召唤", "凭依觉醒-恶魔勾魂兽",
      "给死者的供物"], [], [], [], ["凭依觉醒-恶魔勾魂兽", "火灵术-「红」"], ["火球"]], [[8000, 8000], [], [800], [], [1200]]), none,
      none] := by decide +kernel

/-- 凭依觉醒-大稻荷火：炎属性；给与对方为对方场上 1 只表侧表示怪兽的原本攻击力数值的伤害（用突进上升了也是原本的数值），对方只有里侧表示怪兽的话不能发动；加入手卡的是「火灵术」卡或「凭依」魔法·陷阱卡 -/
theorem puzzle993_fire_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := awakeningOfThePossessedGreaterInariFire; let x := magidog.toMonster; let y := greatAngus.toMonster;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, deck := [k, spiritualFireArtKurenai, possessedPartnerships, umi], monsters := m }
        { monsters := o, deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o];
    let t := [Action.trigger 0 none] ++ p; let w := fun (j : Nat) => [Action.choose (some (.monster .opp j))];
    let v := fun (j : Nat) => [Action.choose (some (.deck j false))];
    let o := [hyo.toMonster .defense, summonedSkull.toMonster, blueEyesWhiteDragon.toMonster .faceDown];
    [see (s [] [x, y] o) (f 0 [0, 4] .deck ++ t ++ w 1), see (s [k] [x, y] o) (f 0 [0, 4] .hand ++ t ++ w 0),
      see (s [rushRecklessly] [x, y] o) (f 0 [0, 4] .deck ++ t ++ w 2),
      see (s [rushRecklessly] [x, y] o)
        ([.activate 0 (some (.monster .opp 0))] ++ p ++ f 0 [0, 4] .deck ++ t ++ w 0),
      see (s [] [x, y] [blueEyesWhiteDragon.toMonster .faceDown]) [.proc 0 false [0, 4] .deck, .trigger 0 none],
      see (s [] [x, axeRaider.toMonster] o) [.proc 0 false [0, 4] .deck],
      see (s [k] [x, y, x, y] o) (f 0 [0, 4] .deck ++ t ++ w 1 ++ f 0 [0, 4] .hand ++ [.trigger 0 none]),
      see (s [offeringsToTheDoomed] [k.toMonster] []) ([.activate 0 (some (.monster .mine 0))] ++ p ++ t ++ v 1),
      see (s [offeringsToTheDoomed] [k.toMonster] []) ([.activate 0 (some (.monster .mine 0))] ++ p ++ t ++ v 2),
      see (s [offeringsToTheDoomed] [k.toMonster] []) ([.activate 0 (some (.monster .mine 0))] ++ p ++ t ++ v 3)] =
    [some ([["凭依觉醒-大稻荷火"], ["冰", "恶魔召唤", "青眼白龙"], [], [], ["魔法犬", "大型肉畜"], [], [], [], ["火灵术-「红」", "凭依连携", "海"],
      ["火球"]], [[8000, 5500], [2000], [800, 2500, 3000], [200], [1200, 1200, 2500]]), some ([["凭依觉醒-大稻荷火"],
      ["冰", "恶魔召唤", "青眼白龙"], [], [], ["魔法犬", "大型肉畜"], [], [], [], ["凭依觉醒-大稻荷火", "火灵术-「红」", "凭依连携", "海"],
      ["火球"]], [[8000, 7200], [2000], [800, 2500, 3000], [200], [1200, 1200, 2500]]), none,
      some ([["凭依觉醒-大稻荷火"], ["冰", "恶魔召唤", "青眼白龙"], [], [], ["突进", "魔法犬", "大型肉畜"], [], [], [], ["火灵术-「红」",
      "凭依连携", "海"], ["火球"]], [[8000, 7200], [2000], [1500, 2500, 3000], [200], [1200, 1200, 2500]]), none, none,
      none, some ([[], [], ["火灵术-「红」"], [], ["凭依觉醒-大稻荷火", "给死者的供物"], [], [], [], ["凭依觉醒-大稻荷火", "凭依连携", "海"],
      ["火球"]], [[8000, 8000], [], [], [], []]), some ([[], [], ["凭依连携"], [], ["凭依觉醒-大稻荷火", "给死者的供物"], [], [],
      [], ["凭依觉醒-大稻荷火", "火灵术-「红」", "海"], ["火球"]], [[8000, 8000], [], [], [], []]), none] := by decide +kernel

/-- 凭依觉醒-螺旋龙：风属性；对方场上 1 张卡（怪兽、盖放的陷阱卡、表侧表示的魔法卡都行，自己的不行）回到手卡，对方场上没有卡的话不能发动；加入手卡的是「风灵术」卡或「凭依」魔法·陷阱卡 -/
theorem puzzle993_wind_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := awakeningOfThePossessedRasenryu; let x := magidog.toMonster; let y := phantomGryphon.toMonster;
    let s := fun (h : List Card) (m o : List Monster) (l : List SetCard) => State.setup
      { hand := h, deck := [k, spiritualFireArtKurenai, possessedPartnerships], monsters := m }
        { monsters := o, spellTraps := l, deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o];
    let t := [Action.trigger 0 none] ++ p; let w := fun (j : Nat) => [Action.choose (some (.monster .opp j))];
    let v := fun (j : Nat) => [Action.choose (some (.deck j false))];
    let o := [hyo.toMonster .defense, blueEyesWhiteDragon.toMonster .faceDown];
    [see (s [] [x, y] o [mirrorForce.toSet]) (f 0 [0, 4] .deck ++ t ++ w 0),
      see (s [k] [x, y] o []) (f 0 [0, 4] .hand ++ t ++ w 1),
      see (s [] [x, y] o [mirrorForce.toSet, umi.toFaceUp])
        (f 0 [0, 4] .deck ++ t ++ [.choose (some (.spellTrap .opp 0))]),
      see (s [] [x, y] o [mirrorForce.toSet]) (f 0 [0, 4] .deck ++ t ++ [.choose (some (.monster .mine 0))]),
      see (s [] [x, y] [] []) [.proc 0 false [0, 4] .deck, .trigger 0 none],
      see (s [] [x, greatAngus.toMonster] o []) [.proc 0 false [0, 4] .deck],
      see (s [offeringsToTheDoomed] [k.toMonster] [] [])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ t ++ v 2),
      see (s [offeringsToTheDoomed] [k.toMonster] [] [])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ t ++ v 1)] =
    [some ([["凭依觉醒-螺旋龙"], ["青眼白龙"], [], ["冰"], ["魔法犬", "幻之狮鹫"], [], [], ["神圣防护罩 -反射镜力-"], ["火灵术-「红」", "凭依连携"],
      ["火球"]], [[8000, 8000], [2000], [3000], [200], [2500]]), some ([["凭依觉醒-螺旋龙"], ["冰"], [], ["青眼白龙"], ["魔法犬",
      "幻之狮鹫"], [], [], [], ["凭依觉醒-螺旋龙", "火灵术-「红」", "凭依连携"], ["火球"]], [[8000, 8000], [2000], [800], [200],
      [1200]]), some ([["凭依觉醒-螺旋龙"], ["冰", "青眼白龙"], [], ["神圣防护罩 -反射镜力-"], ["魔法犬", "幻之狮鹫"], [], [], ["海"],
      ["火灵术-「红」", "凭依连携"], ["火球"]], [[8000, 8000], [2000], [800, 3000], [200], [1200, 2500]]), none, none, none,
      some ([[], [], ["凭依连携"], [], ["凭依觉醒-螺旋龙", "给死者的供物"], [], [], [], ["凭依觉醒-螺旋龙", "火灵术-「红」"], ["火球"]], [[8000,
      8000], [], [], [], []]), none] := by decide +kernel

/-! ## 残局 994：光脉冲星龙

自己手卡有光脉冲星龙（攻 2500；把自己墓地的光属性和暗属性怪兽各 1 只除外，从手卡特殊召唤；从场上送去墓地时，可以把自己墓地 1 只龙族·暗属性·5 星以上的怪兽特殊召唤）和给死者的供物（速攻魔法，1 只表侧表示怪兽破坏），
墓地有真红眼黑龙（攻 2400，龙族·暗属性）、神力女武神（光属性）和红色独眼巨人（暗属性）。对方场上有巨斧袭击者（攻 1700）。

把神力女武神和红色独眼巨人除外，特殊召唤光脉冲星龙，它打倒巨斧袭击者之后，用给死者的供物破坏它，真红眼黑龙特殊召唤，直接攻击：2500 − 1700 + 2400。用给死者的供物破坏巨斧袭击者的话只有 2500；
把真红眼黑龙除外的话也只有 2500。 -/

def puzzle994 (lp : Nat) : State :=
  State.setup
    { hand := [lightpulsarDragon, offeringsToTheDoomed], grave := [redEyesBlackDragon, dunamesDarkWitch, opticlops] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle994_line :
    (puzzle994 3200).isLethal [.proc 0 false [1, 2], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle994_wins : (puzzle994 3200).Wins := by win_search

theorem puzzle994_lp3201 : ¬ (puzzle994 3201).Wins := by no_win_search

/-- 光脉冲星龙：把自己墓地的光属性和暗属性怪兽各 1 只除外，从手卡特殊召唤；把手卡的光属性和暗属性怪兽各 1 只送去墓地，从墓地特殊召唤，场上有 5 只怪兽的话不行；代价和方法不能混用。从场上送去墓地时，
可以把自己墓地 1 只龙族·暗属性·5 星以上的怪兽特殊召唤，作为上级召唤的解放送去墓地的不行（错过时点），从别的地方送去墓地的也不行 -/
theorem puzzle994_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi] } { deck := [hinotama] };
    let k := lightpulsarDragon; let l := dunamesDarkWitch; let q := opticlops;
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    let o := [Action.activate 0 (some (.monster .mine 0))] ++ p;
    let t := fun (j : Nat) => [Action.trigger 0 (some (.grave .mine j))] ++ p;
    [see (s [k] [l, q, umi] []) (f 0 [0, 1] .hand), see (s [k] [l, hyo, q] []) (f 0 [0, 2] .hand),
      see (s [k] [l, l] []) [.proc 0 false [0, 1] .hand], see (s [k, l, q] [] []) [.proc 0 false [0, 1] .hand],
      see (s [k] [l, q] []) [.proc 0 false [0] .hand],
      see (s [l, q] [k] []) (f 0 [2, 6] .grave), see (s [umi, l, q] [hyo, k] []) (f 1 [6, 10] .grave),
      see (s [l, l] [k] []) [.proc 0 false [2, 6] .grave], see (s [l] [k, q] []) [.proc 0 false [2] .grave],
      see (s [] [k, l, q] []) [.proc 0 false [0, 1] .grave],
      see (s [l, q] [k] [hyo.toMonster, hyo.toMonster, hyo.toMonster, hyo.toMonster, hyo.toMonster])
        [.proc 0 false [2, 6] .grave],
      see (s [offeringsToTheDoomed] [redEyesBlackDragon] [k.toMonster]) (o ++ t 0),
      see (s [offeringsToTheDoomed] [koumoriDragon] [k.toMonster]) (o ++ t 0),
      see (s [offeringsToTheDoomed] [blueEyesWhiteDragon] [k.toMonster]) (o ++ t 0),
      see (s [offeringsToTheDoomed] [darkMagician] [k.toMonster]) (o ++ t 0),
      see (s [offeringsToTheDoomed] [redEyesBlackDragon] [k.toMonster]) (o ++ [.pass]),
      see (s [summonedSkull] [redEyesBlackDragon] [k.toMonster])
        ([.summon 0 [0], .trigger 0 (some (.grave .mine 0))]),
      see (s [k, q] [k, redEyesBlackDragon] []) [.proc 0 false [2, 6] .grave, .trigger 0 (some (.grave .mine 0))],
      see (s [l, q, k] [k] []) (f 0 [2, 6] .grave ++ f 0 [0, 1] .hand)] =
    [some ([["光脉冲星龙"], [], [], [], ["海"], [], [], [], ["神力女武神", "红色独眼巨人"], []], [[8000, 8000], [2500], [],
      [1500], []]), some ([["光脉冲星龙"], [], [], [], ["冰"], [], [], [], ["神力女武神", "红色独眼巨人"], []], [[8000, 8000],
      [2500], [], [1500], []]), none, none, none, some ([["光脉冲星龙"], [], [], [], ["神力女武神", "红色独眼巨人"], [], [], [],
      [], []], [[8000, 8000], [2500], [], [1500], []]), some ([["光脉冲星龙"], [], ["海"], [], ["冰", "神力女武神",
      "红色独眼巨人"], [], [], [], [], []], [[8000, 8000], [2500], [], [1500], []]), none, none, none, none,
      some ([["真红眼黑龙"], [], [], [], ["光脉冲星龙", "给死者的供物"], [], [], [], [], []], [[8000, 8000], [2400], [], [2000],
      []]), none, none, none, some ([[], [], [], [], ["真红眼黑龙", "光脉冲星龙", "给死者的供物"], [], [], [], [], []], [[8000,
      8000], [], [], [], []]), none, none, some ([["光脉冲星龙", "光脉冲星龙"], [], [], [], [], [], [], [], ["神力女武神",
      "红色独眼巨人"], []], [[8000, 8000], [2500, 2500], [], [1500, 1500], []])] := by decide +kernel

/-! ## 残局 995：狱火机·亚得米勒

自己手卡有狱火机·亚得米勒（攻 2800，8 星；自己场上效果怪兽的等级·阶级合计在 8 以下时，把自己手卡·墓地 2 只「狱火机」怪兽除外，从手卡·墓地特殊召唤；战斗破坏对方怪兽时可以再攻击 1 次）和哥布林突击部队（攻 2300，
4 星效果怪兽），墓地有狱火机·拿玛和狱火机·莉莉丝，场上有光脉冲星龙（攻 2500，6 星效果怪兽）。对方场上有守备表示的冰（守 1200）和圣精灵（守 2000）。

先特殊召唤狱火机·亚得米勒，再通常召唤哥布林突击部队。狱火机·亚得米勒打倒冰、哥布林突击部队打倒圣精灵，狱火机·亚得米勒和光脉冲星龙直接攻击：2800 + 2500。先通常召唤哥布林突击部队的话，等级合计是 10，
狱火机·亚得米勒不能特殊召唤。 -/

def puzzle995 (lp : Nat) : State :=
  State.setup
    { hand := [infernoidAttondel, goblinAttackForce], grave := [infernoidOnuncu, infernoidDevyaty],
      monsters := [special lightpulsarDragon.toMonster] }
    { lp, monsters := [hyo.toMonster .defense, mysticalElf.toMonster .defense] }

theorem puzzle995_line :
    (puzzle995 5300).isLethal [.proc 0 false [3, 7], .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle995_wins : (puzzle995 5300).Wins := by win_search

theorem puzzle995_lp5301 : ¬ (puzzle995 5301).Wins := by no_win_search

/-- 狱火机·亚得米勒：把自己手卡·墓地 2 只别的「狱火机」怪兽除外，从手卡·墓地特殊召唤；自己场上表侧表示的效果怪兽的等级·阶级合计要在 8 以下，超量怪兽算阶级，通常怪兽、里侧表示的不算。不能通常召唤，
用死者苏生特殊召唤也不行 -/
theorem puzzle995_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi] } { deck := [hinotama] };
    let k := infernoidAttondel; let n := infernoidOnuncu; let l := infernoidDevyaty; let y := axeRaider.toMonster;
    let e := allyOfJusticeThunderArmor.toMonster;
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    [see (s [k] [n, l] []) (f 0 [3, 7] .hand), see (s [k, n] [l] []) (f 0 [2, 3] .hand),
      see (s [n, k, l] [] []) (f 1 [2, 6] .hand), see (s [] [k, n, l] []) (f 0 [3, 7] .grave),
      see (s [l] [n, k] []) (f 1 [2, 3] .grave),
      see (s [k] [n] []) [.proc 0 false [3] .hand], see (s [k] [n, l, k] []) [.proc 0 false [3, 7, 11] .hand],
      see (s [k] [n, hyo] []) [.proc 0 false [3, 7] .hand], see (s [] [k, n] []) [.proc 0 false [3] .grave],
      see (s [k] [n, l] [e]) (f 0 [3, 7] .hand),
      see (s [k] [n, l] [e, aussaTheEarthCharmer.toMonster]) [.proc 0 false [3, 7] .hand],
      see (s [k] [n, l] [e, aussaTheEarthCharmer.toMonster .faceDown]) (f 0 [3, 7] .hand),
      see (s [k] [n, l] [blueEyesWhiteDragon.toMonster, y]) (f 0 [3, 7] .hand),
      see (s [k] [n, l] [e, special number83GalaxyQueen.toMonster .extra]) [.proc 0 false [3, 7] .hand],
      see (s [k] [n, l] [special number83GalaxyQueen.toMonster .extra, aussaTheEarthCharmer.toMonster])
        (f 0 [3, 7] .hand),
      see (s [k] [] [y, y]) [.summon 0 [0, 1]],
      see (s [monsterReborn] [k] []) [.activate 0 (some (.grave .mine 0))],
      see (s [monsterReborn] [{ k with proper := true }] []) [.activate 0 (some (.grave .mine 0))]] =
    [some ([["狱火机·亚得米勒"], [], [], [], [], [], [], [], ["狱火机·拿玛", "狱火机·莉莉丝"], []], [[8000, 8000], [2800], [],
      [0], []]), some ([["狱火机·亚得米勒"], [], [], [], [], [], [], [], ["狱火机·拿玛", "狱火机·莉莉丝"], []], [[8000, 8000],
      [2800], [], [0], []]), some ([["狱火机·亚得米勒"], [], [], [], [], [], [], [], ["狱火机·拿玛", "狱火机·莉莉丝"], []],
      [[8000, 8000], [2800], [], [0], []]), some ([["狱火机·亚得米勒"], [], [], [], [], [], [], [], ["狱火机·拿玛",
      "狱火机·莉莉丝"], []], [[8000, 8000], [2800], [], [0], []]), some ([["狱火机·亚得米勒"], [], [], [], [], [], [], [],
      ["狱火机·莉莉丝", "狱火机·拿玛"], []], [[8000, 8000], [2800], [], [0], []]), none, none, none, none,
      some ([["正义盟军 雷铠兵", "狱火机·亚得米勒"], [], [], [], [], [], [], [], ["狱火机·拿玛", "狱火机·莉莉丝"], []], [[8000, 8000],
      [2700, 2800], [], [2200, 0], []]), none, some ([["正义盟军 雷铠兵", "地灵使 奥丝", "狱火机·亚得米勒"], [], [], [], [], [],
      [], [], ["狱火机·拿玛", "狱火机·莉莉丝"], []], [[8000, 8000], [2700, 500, 2800], [], [2200, 1500, 0], []]),
      some ([["青眼白龙", "巨斧袭击者", "狱火机·亚得米勒"], [], [], [], [], [], [], [], ["狱火机·拿玛", "狱火机·莉莉丝"], []], [[8000,
      8000], [3000, 1700, 2800], [], [2500, 1150, 0], []]), none, some ([["No.83 银河女王", "地灵使 奥丝", "狱火机·亚得米勒"],
      [], [], [], [], [], [], [], ["狱火机·拿玛", "狱火机·莉莉丝"], []], [[8000, 8000], [500, 500, 2800], [], [500, 1500,
      0], []]), none, none, none] := by decide +kernel

/-- 狱火机·亚得米勒：战斗破坏对方怪兽送去墓地时，可以再攻击 1 次，1 回合只有 1 次；自己·对方回合 1 次，把自己场上 1 只怪兽（自己也行）解放，对方墓地 1 张卡除外，自己墓地的卡不行 -/
theorem puzzle995_effect_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let s := fun (m o : List Monster) (g : List Card) => State.setup
      { monsters := m, deck := [umi], grave := [axeRaider] }
      { monsters := o, grave := g, deck := [hinotama] };
    let k := special infernoidAttondel.toMonster; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let t := [Action.trigger 0 none] ++ p;
    let q := fun (i : Nat) => [Action.quick 0 (some (.grave .opp i)) [1]] ++ p;
    [see (s [k] [y, d] []) (b ++ a 0 0 ++ t ++ a 0 0),
      see (s [k] [y] []) (b ++ a 0 0 ++ t ++ [.attack 0 none] ++ p ++ p),
      see (s [k] [y, d] []) (b ++ a 0 0 ++ [.pass] ++ p ++ [.attack 0 (some 0)]),
      see (s [k] [y, y, y] []) (b ++ a 0 0 ++ t ++ a 0 0 ++ [.trigger 0 none]),
      see (s [k] [seiyaryu.toMonster .defense, gaiaTheFierceKnight.toMonster] []) (b ++ a 0 0 ++ t ++ a 0 0),
      see (s [k, y] [] [umi, hyo]) (q 1),
      see (s [k, y, y] [] [umi, hyo]) (q 0 ++ [.quick 0 (some (.grave .opp 0)) [1]]),
      see (s [k] [] [umi, hyo]) ([.quick 0 (some (.grave .opp 0)) [0]] ++ p),
      see (s [k, y] [] []) [.quick 0 (some (.grave .mine 0)) [1]],
      see (s [k] [] [umi]) [.quick 0 (some (.grave .opp 0)) []],
      see (s [y] [y, k] []) [.toBattle, .pass, .quick 1 (some (.grave .mine 0)) [0], .pass, .pass]] =
    [some ([["狱火机·亚得米勒"], [], [], [], ["巨斧袭击者"], ["巨斧袭击者", "冰"], [], [], [], []], [[8000, 6900], [2800], [],
      [0], []]), some ([["狱火机·亚得米勒"], [], [], [], ["巨斧袭击者"], ["巨斧袭击者"], [], [], [], []], [[8000, 4100], [2800],
      [], [0], []]), none, none, some ([["狱火机·亚得米勒"], [], [], [], ["巨斧袭击者"], ["圣夜龙", "暗黑骑士 盖亚"], [], [], [],
      []], [[8000, 7500], [2800], [], [0], []]), some ([["狱火机·亚得米勒"], [], [], [], ["巨斧袭击者", "巨斧袭击者"], ["海"], [],
      [], [], ["冰"]], [[8000, 8000], [2800], [], [0], []]), none, some ([[], [], [], [], ["巨斧袭击者", "狱火机·亚得米勒"],
      ["冰"], [], [], [], ["海"]], [[8000, 8000], [], [], [], []]), none, none, some ([["巨斧袭击者"], ["狱火机·亚得米勒"],
      [], [], [], ["巨斧袭击者"], [], [], ["巨斧袭击者"], []], [[8000, 8000], [1700], [2800], [1150], [0]])] := by decide +kernel

/-! ## 残局 996：狱火机·莉莉丝、狱火机·拿玛

自己手卡有狱火机·莉莉丝（攻 2900；特殊召唤时，可以把「炼狱」卡以外的场上的魔法·陷阱卡全部破坏）和狱火机·拿玛（攻 3000；特殊召唤时，可以把场上的其他怪兽全部破坏），都要把自己手卡·墓地 3 只「狱火机」怪兽除外来特殊召唤，
墓地有 3 只狱火机·亚得米勒，场上有巨斧袭击者（攻 1700）。对方场上有攻击表示的冰（攻 800），盖放着神圣防护罩 -反射镜力-和炸裂装甲。

只能特殊召唤 1 只。特殊召唤狱火机·莉莉丝，2 张陷阱卡都破坏，它打倒冰，巨斧袭击者直接攻击：2900 − 800 + 1700。特殊召唤狱火机·拿玛的话，陷阱卡还在。 -/

def puzzle996 (lp : Nat) : State :=
  State.setup
    { hand := [infernoidDevyaty, infernoidOnuncu], grave := [infernoidAttondel, infernoidAttondel, infernoidAttondel],
      monsters := [axeRaider.toMonster] }
    { lp, monsters := [hyo.toMonster], spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }

theorem puzzle996_line :
    (puzzle996 3800).isLethal [.proc 0 false [2, 3, 7], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle996_wins : (puzzle996 3800).Wins := by win_search

theorem puzzle996_lp3801 : ¬ (puzzle996 3801).Wins := by no_win_search

/-- 狱火机·拿玛：把 3 只别的「狱火机」怪兽除外来特殊召唤。特殊召唤时，可以把场上的其他怪兽（里侧表示的、自己的也算）全部破坏，没有别的怪兽的话不能发动；1 回合 1 次，魔法·陷阱卡的效果发动时（盖放的速攻魔法、
反击陷阱以外的），可以把自己场上 1 只怪兽（自己也行）解放，那个发动无效并除外，怪兽的效果发动时不行。自己发动第 2 张场地魔法「海」被它无效的话，原来的那张「海」在发动时已经送去墓地了 -/
theorem puzzle996_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := infernoidOnuncu; let l := infernoidDevyaty; let c := infernoidAttondel; let n := special k.toMonster;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let s := fun (h g : List Card) (m o : List Monster) (e : List SetCard) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi, umi] }
        { monsters := o, spellTraps := e, deck := [hinotama] };
    let u := fun (o : List Monster) => State.setup
      { hand := [umi], spellTraps := [umi.toFaceUp], deck := [umi] } { monsters := o, deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o];
    let t := [Action.trigger 0 none] ++ p;
    [see (s [k] [l, c, l] [y] [y, d] []) (f 0 [3, 7, 11] .hand ++ t),
      see (s [] [k, l, c, l] [] [y, axeRaider.toMonster .faceDown] []) (f 0 [3, 7, 11] .grave ++ t),
      see (s [k, c] [l, c] [y] [] []) (f 0 [2, 3, 7] .hand ++ t),
      see (s [k] [l, c, l] [] [] []) [.proc 0 false [3, 7, 11] .hand, .trigger 0 none],
      see (s [k] [l, c, l] [] [y] []) [.proc 0 false [3, 7] .hand],
      see (s [k] [l, c, hyo] [] [y] []) [.proc 0 false [3, 7, 11] .hand],
      see (s [potOfGreed] [] [] [n, y] []) ([.activate 0 none, .quick 0 none [1]] ++ p),
      see (s [potOfGreed] [] [] [n] []) ([.activate 0 none, .quick 0 none [0]] ++ p),
      see (s [potOfGreed, hinotama] [] [] [n, y, y] [])
        ([.activate 0 none, .quick 0 none [1]] ++ p ++ [.activate 0 none, .quick 0 none [1]]),
      see (s [hinotama] [] [n, y] [d] [magicJammer.toSet]) [.activate 0 none, .activateSet 0 none],
      see (s [hinotama] [] [n, y] [d] [mysticalSpaceTyphoon.toSet, umi.toFaceUp])
        ([.activate 0 none, .activateSet 0 (some (.spellTrap .opp 1)), .quick 0 none [1]] ++ p),
      see (s [] [] [cannonSoldier.toMonster, y] [n, y] []) [.ignite 0 [1] none, .quick 0 none [1]],
      see (u [n, y]) ([.activate 0 none, .quick 0 none [1]] ++ p), see (u [n, y]) ([.activate 0 none] ++ p),
      see (u [n, y]) [.activate 0 none]] =
    [some ([["狱火机·拿玛"], [], [], [], ["巨斧袭击者"], ["巨斧袭击者", "冰"], [], [], ["狱火机·莉莉丝", "狱火机·亚得米勒", "狱火机·莉莉丝"], []],
      [[8000, 8000], [3000], [], [3000], []]), some ([["狱火机·拿玛"], [], [], [], [], ["巨斧袭击者", "巨斧袭击者"], [], [],
      ["狱火机·莉莉丝", "狱火机·亚得米勒", "狱火机·莉莉丝"], []], [[8000, 8000], [3000], [], [3000], []]), some ([["狱火机·拿玛"], [],
      [], [], ["巨斧袭击者"], [], [], [], ["狱火机·亚得米勒", "狱火机·莉莉丝", "狱火机·亚得米勒"], []], [[8000, 8000], [3000], [],
      [3000], []]), none, none, none, some ([[], ["狱火机·拿玛"], [], [], [], ["巨斧袭击者"], [], [], ["强欲之壶"], []],
      [[8000, 8000], [], [3000], [], [3000]]), some ([[], [], [], [], [], ["狱火机·拿玛"], [], [], ["强欲之壶"], []],
      [[8000, 8000], [], [], [], []]), none, none, some ([["狱火机·拿玛"], ["冰"], [], [], ["巨斧袭击者", "火球"], [], [],
      ["海"], [], ["旋风"]], [[8000, 7500], [3000], [800], [3000], [1200]]), none, some ([[], ["狱火机·拿玛"], [], [],
      ["海"], ["巨斧袭击者"], [], [], ["海"], []], [[8000, 8000], [], [3000], [], [3000]]), some ([[], ["狱火机·拿玛",
      "巨斧袭击者"], [], [], ["海"], [], ["海"], [], [], []], [[8000, 8000], [], [3000, 1700], [], [3000, 1150]]),
      some ([[], ["狱火机·拿玛", "巨斧袭击者"], [], [], ["海"], [], [], [], [], []], [[8000, 8000], [], [3000, 1700], [],
      [3000, 1150]])] := by decide +kernel

/-- 狱火机·莉莉丝：特殊召唤时，可以把表侧表示的「炼狱」卡以外的场上的魔法·陷阱卡全部破坏，盖放的「炼狱」卡也破坏，没有能破坏的卡的话不能发动；1 回合 1 次，这张卡以外的怪兽的效果（手卡的也算）发动时，
可以把自己场上 1 只怪兽解放，那个发动无效并除外，自己的效果、魔法卡不行 -/
theorem puzzle996_devyaty_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := infernoidDevyaty; let l := infernoidOnuncu; let c := infernoidAttondel; let n := special k.toMonster;
    let y := axeRaider.toMonster; let v := voidApocalypse;
    let s := fun (h g : List Card) (m o : List Monster) (z e : List SetCard) => State.setup
      { hand := h, grave := g, monsters := m, spellTraps := z, deck := [umi, umi] }
        { hand := [effectVeiler], monsters := o, spellTraps := e, deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o];
    let t := [Action.trigger 0 none] ++ p;
    [see (s [k] [l, c, l] [] [] [umi.toFaceUp, v.toFaceUp, v.toSet] [mirrorForce.toSet, v.toFaceUp])
        (f 0 [3, 7, 11] .hand ++ t),
      see (s [] [k, l, c, l] [] [] [] [v.toFaceUp]) [.proc 0 false [3, 7, 11] .grave, .trigger 0 none],
      see (s [] [k, l, c, l] [] [] [] [v.toSet]) (f 0 [3, 7, 11] .grave ++ t),
      see (s [] [] [cannonSoldier.toMonster, y] [n, y] [] []) ([.ignite 0 [1] none, .quick 0 none [1]] ++ p),
      see (s [] [] [cannonSoldier.toMonster, y] [n] [] []) ([.ignite 0 [1] none, .quick 0 none [0]] ++ p),
      see (s [potOfGreed] [] [] [n, y] [] []) [.activate 0 none, .quick 0 none [1]],
      see (s [axeRaider] [] [n, y] [] [] [])
        ([.summon 0 [], .pass, .activate 0 (some (.monster .mine 0)), .quick 0 none [1]] ++ p),
      see (s [axeRaider] [] [n, y] [] [] []) ([.summon 0 [], .pass, .activate 0 (some (.monster .mine 0))] ++ p),
      see (s [k] [l, c, l] [y] [] [umi.toFaceUp] [])
        ([.proc 0 false [3, 7, 11] .hand, .trigger 0 none, .pass, .quick 1 none [0]])] =
    [some ([["狱火机·莉莉丝"], [], [], ["效果遮蒙者"], ["海", "炼狱的灾天"], ["神圣防护罩 -反射镜力-"], ["炼狱的灾天"], ["炼狱的灾天"], ["狱火机·拿玛",
      "狱火机·亚得米勒", "狱火机·拿玛"], []], [[8000, 8000], [2900], [], [2900], []]), none, some ([["狱火机·莉莉丝"], [], [],
      ["效果遮蒙者"], [], ["炼狱的灾天"], [], [], ["狱火机·拿玛", "狱火机·亚得米勒", "狱火机·拿玛"], []], [[8000, 8000], [2900], [],
      [2900], []]), some ([[], ["狱火机·莉莉丝"], [], ["效果遮蒙者"], ["巨斧袭击者"], ["巨斧袭击者"], [], [], ["加农炮兵"], []], [[8000,
      8000], [], [2900], [], [2900]]), some ([[], [], [], ["效果遮蒙者"], ["巨斧袭击者"], ["狱火机·莉莉丝"], [], [], ["加农炮兵"],
      []], [[8000, 8000], [], [], [], []]), none, some ([["狱火机·莉莉丝", "巨斧袭击者"], [], [], [], ["巨斧袭击者"], ["效果遮蒙者"],
      [], [], [], []], [[8000, 8000], [2900, 1700], [], [2900, 1150], []]), some ([["狱火机·莉莉丝", "巨斧袭击者",
      "巨斧袭击者"], [], [], [], [], ["效果遮蒙者"], [], [], [], []], [[8000, 8000], [2900, 1700, 1700], [], [2900, 1150,
      1150], []]), none] := by decide +kernel

/-! ## 残局 997：XYZ-神龙炮

自己手卡有火球（500 伤害）和火星（200 伤害），场上有 X-首领加农（攻 1800）、Y-龙头（攻 1500）和 Z-金属履带（攻 1500），额外卡组有 XYZ-神龙炮（攻 2800；把自己场上的这 3 只怪兽除外来特殊召唤；
丢弃 1 张手卡，对方场上 1 张卡破坏）。对方场上有古代的机械巨人（攻 3000）。

把 3 只怪兽除外，特殊召唤 XYZ-神龙炮，丢弃火星来破坏古代的机械巨人：2800 + 500。丢弃火球的话是 2800 + 200。不特殊召唤的话，谁也打不倒古代的机械巨人，只有 500 + 200。 -/

def puzzle997 (lp : Nat) : State :=
  State.setup
    { hand := [hinotama, sparks], extra := [xYZDragonCannon],
      monsters := [xHeadCannon.toMonster, yDragonHead.toMonster, zMetalTank.toMonster] }
    { lp, monsters := [ancientGearGolem.toMonster] }

theorem puzzle997_line :
    (puzzle997 3300).isLethal [.activate 0 none, .pass, .pass, .proc 0 false [0, 4, 8] .extra, .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle997_wins : (puzzle997 3300).Wins := by win_search

theorem puzzle997_lp3301 : ¬ (puzzle997 3301).Wins := by no_win_search

/-- XY-神龙炮：把自己场上的「X-首领加农」和「Y-龙头」（里侧表示的也行）除外，从额外卡组特殊召唤（接触融合，不需要「融合」），场上有 5 只怪兽也行，手卡的不行，用融合不能融合召唤，不能从墓地特殊召唤；丢弃 1 张手卡，
对方场上 1 张表侧表示的魔法·陷阱卡破坏 -/
theorem puzzle997_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := xYDragonCannon; let x := xHeadCannon.toMonster; let y := yDragonHead.toMonster;
    let z := zMetalTank.toMonster; let c := hyo.toMonster;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, extra := [k], deck := [umi] }
        { spellTraps := [umi.toFaceUp, mirrorForce.toSet], monsters := [c], deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    let n := special k.toMonster .extra;
    let q := fun (j : Nat) => [Action.ignite 0 [0] (some (.spellTrap .opp j))] ++ p;
    [see (s [] [] [x, y]) (f 0 [0, 4] .extra),
      see (s [] [] [xHeadCannon.toMonster .faceDown, c, yDragonHead.toMonster .faceDown]) (f 0 [0, 8] .extra),
      see (s [] [] [x, y, c, c, c]) (f 0 [0, 4] .extra),
      see (s [] [] [x, y]) ([.proc 0 true [0, 4] .extra] ++ p),
      see (s [] [] [x, z]) [.proc 0 false [0, 4] .extra], see (s [] [] [x, c]) [.proc 0 false [0, 4] .extra],
      see (s [yDragonHead] [] [x]) [.proc 0 false [0, 2] .extra], see (s [] [] [x]) [.proc 0 false [0] .extra],
      see (s [polymerization, xHeadCannon, yDragonHead] [] []) [.activate 0 none],
      see (s [hyo] [] [n]) (q 0), see (s [hyo] [] [n]) [.ignite 0 [0] (some (.spellTrap .opp 1))],
      see (s [hyo] [] [n]) [.ignite 0 [0] (some (.monster .opp 0))],
      see (s [] [] [n]) [.ignite 0 [] (some (.spellTrap .opp 0))],
      see (s [monsterReborn] [{ k with proper := true }] []) [.activate 0 (some (.grave .mine 0))],
      see (s [monsterReborn] [k] []) [.activate 0 (some (.grave .mine 0))]] =
    [some ([["XY-神龙炮"], ["冰"], [], [], [], [], [], ["海", "神圣防护罩 -反射镜力-"], ["海"], ["火球"], ["X-首领加农", "Y-龙头"],
      []], [[8000, 8000], [2000], [800], [1700], [1200]]), some ([["冰", "XY-神龙炮"], ["冰"], [], [], [], [], [],
      ["海", "神圣防护罩 -反射镜力-"], ["海"], ["火球"], ["X-首领加农", "Y-龙头"], []], [[8000, 8000], [800, 2000], [800], [1200,
      1700], [1200]]), some ([["冰", "冰", "冰", "XY-神龙炮"], ["冰"], [], [], [], [], [], ["海", "神圣防护罩 -反射镜力-"],
      ["海"], ["火球"], ["X-首领加农", "Y-龙头"], []], [[8000, 8000], [800, 800, 800, 2000], [800], [1200, 1200, 1200,
      1700], [1200]]), some ([["XY-神龙炮"], ["冰"], [], [], [], [], [], ["海", "神圣防护罩 -反射镜力-"], ["海"], ["火球"],
      ["X-首领加农", "Y-龙头"], []], [[8000, 8000], [2000], [800], [1700], [1200]]), none, none, none, none, none,
      some ([["XY-神龙炮"], ["冰"], [], [], ["冰"], ["海"], [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"], [], []], [[8000,
      8000], [2200], [800], [1900], [1200]]), none, none, none, none, none] := by decide +kernel

/-- XZ-战车炮：里侧表示的魔法·陷阱卡。YZ-战车龙：里侧表示的怪兽。XYZ-神龙炮：除外「X-首领加农」「Y-龙头」「Z-金属履带」3 只（XY-神龙炮不能代替），破坏的是对方场上的任何卡，没有 1 回合 1 次的限制 -/
theorem puzzle997_kin_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let x := xHeadCannon.toMonster; let y := yDragonHead.toMonster; let z := zMetalTank.toMonster;
    let u := xZTankCannon; let v := yZTankDragon; let w := xYZDragonCannon;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, extra := [u, v, w], deck := [umi] }
        { spellTraps := [umi.toFaceUp, mirrorForce.toSet],
          monsters := [hyo.toMonster, axeRaider.toMonster .faceDown], deck := [hinotama] } ;
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    let n := fun (c : Card) => special c.toMonster .extra;
    let q := fun (t : Target) => [Action.ignite 0 [0] (some t)] ++ p;
    [see (s [] [] [x, z]) (f 0 [0, 4] .extra), see (s [] [] [x, y]) [.proc 0 false [0, 4] .extra],
      see (s [hyo] [] [n u]) (q (.spellTrap .opp 1)),
      see (s [hyo] [] [n u]) [.ignite 0 [0] (some (.spellTrap .opp 0))],
      see (s [] [] [y, z]) (f 1 [0, 4] .extra), see (s [] [] [x, z]) [.proc 1 false [0, 4] .extra],
      see (s [hyo] [] [n v]) (q (.monster .opp 1)),
      see (s [hyo] [] [n v]) [.ignite 0 [0] (some (.monster .opp 0))],
      see (s [] [] [x, y, z]) (f 2 [0, 4, 8] .extra), see (s [] [] [z, x, y]) (f 2 [0, 4, 8] .extra),
      see (s [] [] [x, y]) [.proc 2 false [0, 4] .extra],
      see (s [] [] [n xYDragonCannon, z]) [.proc 2 false [0, 4] .extra],
      see (s [hyo, hyo] [] [n w]) (q (.monster .opp 1) ++ q (.spellTrap .opp 1)),
      see (s [hyo] [] [n w]) (q (.spellTrap .opp 0)),
      see (s [monsterReborn] [{ w with proper := true }] []) [.activate 0 (some (.grave .mine 0))]] =
    [some ([["XZ-战车炮"], ["冰", "巨斧袭击者"], [], [], [], [], [], ["海", "神圣防护罩 -反射镜力-"], ["海"], ["火球"], ["X-首领加农",
      "Z-金属履带"], []], [[8000, 8000], [2200], [800, 1700], [1900], [1200, 1150]]), none, some ([["XZ-战车炮"], ["冰",
      "巨斧袭击者"], [], [], ["冰"], ["神圣防护罩 -反射镜力-"], [], ["海"], ["海"], ["火球"], [], []], [[8000, 8000], [2200], [800,
      1700], [1900], [1200, 1150]]), none, some ([["YZ-战车龙"], ["冰", "巨斧袭击者"], [], [], [], [], [], ["海",
      "神圣防护罩 -反射镜力-"], ["海"], ["火球"], ["Y-龙头", "Z-金属履带"], []], [[8000, 8000], [1900], [800, 1700], [2000],
      [1200, 1150]]), none, some ([["YZ-战车龙"], ["冰"], [], [], ["冰"], ["巨斧袭击者"], [], ["海", "神圣防护罩 -反射镜力-"],
      ["海"], ["火球"], [], []], [[8000, 8000], [1900], [800], [2000], [1200]]), none, some ([["XYZ-神龙炮"], ["冰",
      "巨斧袭击者"], [], [], [], [], [], ["海", "神圣防护罩 -反射镜力-"], ["海"], ["火球"], ["X-首领加农", "Y-龙头", "Z-金属履带"], []],
      [[8000, 8000], [2600], [800, 1700], [2400], [1200, 1150]]), some ([["XYZ-神龙炮"], ["冰", "巨斧袭击者"], [], [],
      [], [], [], ["海", "神圣防护罩 -反射镜力-"], ["海"], ["火球"], ["Z-金属履带", "X-首领加农", "Y-龙头"], []], [[8000, 8000],
      [2600], [800, 1700], [2400], [1200, 1150]]), none, none, some ([["XYZ-神龙炮"], ["冰"], [], [], ["冰", "冰"],
      ["巨斧袭击者", "神圣防护罩 -反射镜力-"], [], ["海"], ["海"], ["火球"], [], []], [[8000, 8000], [2600], [800], [2400],
      [1200]]), some ([["XYZ-神龙炮"], ["冰", "巨斧袭击者"], [], [], ["冰"], ["海"], [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"],
      [], []], [[8000, 8000], [2800], [800, 1700], [2600], [1200, 1150]]), none] := by decide +kernel

/-! ## 残局 998：VWXYZ-神龙强击炮

自己手卡有巨斧袭击者（攻 1700），场上有 VW-强击虎（攻 2000；丢弃 1 张手卡，变更对方 1 只怪兽的表示形式）和 XYZ-神龙炮（攻 2800；丢弃 1 张手卡，对方场上 1 张卡破坏），
额外卡组有 VWXYZ-神龙强击炮（攻 3000；把自己场上的这 2 只怪兽除外来特殊召唤；1 回合 1 次，对方场上 1 张卡除外；向对方怪兽攻击宣言时，可以变更那只怪兽的表示形式）。对方场上有古代的机械巨人（攻 3000，
守 3000）和青眼白龙（攻 3000，守 2500）。

先用 XYZ-神龙炮的效果丢弃巨斧袭击者，破坏 1 只怪兽，再特殊召唤 VWXYZ-神龙强击炮，把另 1 只除外，直接攻击：3000。先特殊召唤 VWXYZ-神龙强击炮的话，把古代的机械巨人除外，攻击青眼白龙时让它变成守备表示来打倒，
只有巨斧袭击者直接攻击的 1700。 -/

def puzzle998 (lp : Nat) : State :=
  State.setup
    { hand := [axeRaider], extra := [vWXYZDragonCatapultCannon],
      monsters := [special vWTigerCatapult.toMonster .extra, special xYZDragonCannon.toMonster .extra] }
    { lp, monsters := [ancientGearGolem.toMonster, blueEyesWhiteDragon.toMonster] }

theorem puzzle998_line :
    (puzzle998 3000).isLethal [.ignite 1 [0] (some (.monster .opp 0)), .pass, .pass,
      .proc 0 false [0, 4] .extra, .pass, .pass, .ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle998_wins : (puzzle998 3000).Wins := by win_search

theorem puzzle998_lp3001 : ¬ (puzzle998 3001).Wins := by no_win_search

/-- VW-强击虎：丢弃 1 张手卡，对方 1 只怪兽变更表示形式，没有 1 回合 1 次的限制，里侧守备表示的变成表侧攻击表示，反转怪兽的效果不发动；特殊召唤过一次之后，可以用死者苏生特殊召唤 -/
theorem puzzle998_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := vWTigerCatapult; let v := vTigerJet.toMonster; let w := wWingCatapult.toMonster;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, extra := [k], deck := [umi] }
        { monsters := [axeRaider.toMonster, hyo.toMonster .defense, manEaterBug.toMonster .faceDown],
          deck := [hinotama] } ;
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    let n := special k.toMonster .extra;
    let q := fun (j : Nat) => [Action.ignite 0 [0] (some (.monster .opp j))] ++ p;
    [see (s [] [] [v, w]) (f 0 [0, 4] .extra), see (s [] [] [v, v]) [.proc 0 false [0, 4] .extra],
      see (s [hyo] [] [n]) (q 1 ++ b ++ a 0 1), see (s [hyo] [] [n]) (q 0 ++ b ++ a 0 0),
      see (s [hyo] [] [n]) (q 2),
      see (s [hyo] [] [n]) (b ++ a 0 2 ++ [.trigger 0 none]),
      see (s [hyo, hyo] [] [n]) (q 1 ++ q 1 ++ b ++ a 0 1),
      see (s [] [] [n]) [.ignite 0 [] (some (.monster .opp 0))],
      see (s [hyo] [] [n]) [.ignite 0 [0] (some (.monster .mine 0))],
      see (s [monsterReborn] [{ k with proper := true }] []) ([.activate 0 (some (.grave .mine 0))] ++ p),
      see (s [monsterReborn] [k] []) [.activate 0 (some (.grave .mine 0))]] =
    [some ([["VW-强击虎"], ["巨斧袭击者", "冰", "食人虫"], [], [], [], [], [], [], ["海"], ["火球"], ["V-喷气虎", "W-弹射飞翼"], []],
      [[8000, 8000], [2000], [1700, 800, 450], [2100], [1150, 1200, 600]]), none, some ([["VW-强击虎"], ["巨斧袭击者",
      "食人虫"], [], [], ["冰"], ["冰"], [], [], ["海"], ["火球"], [], []], [[8000, 6800], [2000], [1700, 450], [2100],
      [1150, 600]]), some ([["VW-强击虎"], ["冰", "食人虫"], [], [], ["冰"], ["巨斧袭击者"], [], [], ["海"], ["火球"], [], []],
      [[8000, 8000], [2000], [800, 450], [2100], [1200, 600]]), some ([["VW-强击虎"], ["巨斧袭击者", "冰", "食人虫"], [],
      [], ["冰"], [], [], [], ["海"], ["火球"], [], []], [[8000, 8000], [2000], [1700, 800, 450], [2100], [1150,
      1200, 600]]), none, some ([["VW-强击虎"], ["巨斧袭击者", "食人虫"], [], [], ["冰", "冰"], ["冰"], [], [], ["海"], ["火球"],
      [], []], [[8000, 8000], [2000], [1700, 450], [2100], [1150, 600]]), none, none, some ([["VW-强击虎"],
      ["巨斧袭击者", "冰", "食人虫"], [], [], ["死者苏生"], [], [], [], ["海"], ["火球"], [], []], [[8000, 8000], [2000], [1700,
      800, 450], [2100], [1150, 1200, 600]]), none] := by decide +kernel

/-- VWXYZ-神龙强击炮：除外「VW-强击虎」和「XYZ-神龙炮」。1 回合 1 次，对方场上 1 张卡除外；向对方怪兽攻击宣言时，可以变更那只怪兽的表示形式，反转怪兽的效果不发动（不发动这个效果的话，
打倒里侧表示的食人虫时食人虫的效果发动），直接攻击时不能发动 -/
theorem puzzle998_big_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let k := vWXYZDragonCatapultCannon; let v := special vWTigerCatapult.toMonster .extra;
    let x := special xYZDragonCannon.toMonster .extra; let n := special k.toMonster .extra;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let s := fun (m o : List Monster) => State.setup
      { monsters := m, extra := [k], deck := [umi] }
        { monsters := o, spellTraps := [mirrorForce.toSet], deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    let q := fun (t : Target) => [Action.ignite 0 [] (some t)] ++ p;
    let r := fun (i j : Nat) => [Action.attack 0 (some i), .trigger 0 (some (.monster .opp j))] ++ p ++ p;
    [see (s [v, x] [d]) (f 0 [0, 4] .extra),
      see (s [v, special xYDragonCannon.toMonster .extra] [d]) [.proc 0 false [0, 4] .extra],
      see (s [n] [d, y]) (q (.monster .opp 1)), see (s [n] [d]) (q (.spellTrap .opp 0)),
      see (s [n] [d, y]) (q (.monster .opp 1) ++ [.ignite 0 [] (some (.monster .opp 0))]),
      see (s [n, y] [d]) [.ignite 0 [] (some (.monster .mine 1))], see (s [n] [d, y]) (b ++ r 0 0),
      see (s [n] [d, y]) (b ++ r 1 1),
      see (s [n] [d, y]) (b ++ [.attack 0 (some 0), .trigger 0 (some (.monster .opp 1))]),
      see (s [n] [d, y]) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [n] [manEaterBug.toMonster .faceDown]) (b ++ r 0 0),
      see (s [n] [manEaterBug.toMonster .faceDown]) (b ++ [.attack 0 (some 0), .pass]
        ++ p ++ p ++ [.trigger 0 (some (.monster .mine 0))] ++ p),
      see (s [n] []) (b ++ [.attack 0 none, .trigger 0 none])] =
    [some ([["VWXYZ-神龙强击炮"], ["冰"], [], [], [], [], [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"], ["VW-强击虎", "XYZ-神龙炮"],
      []], [[8000, 8000], [3000], [800], [2800], [1200]]), none, some ([["VWXYZ-神龙强击炮"], ["冰"], [], [], [], [],
      [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"], [], ["巨斧袭击者"]], [[8000, 8000], [3000], [800], [2800], [1200]]),
      some ([["VWXYZ-神龙强击炮"], ["冰"], [], [], [], [], [], [], ["海"], ["火球"], [], ["神圣防护罩 -反射镜力-"]], [[8000,
      8000], [3000], [800], [2800], [1200]]), none, none, some ([["VWXYZ-神龙强击炮"], ["巨斧袭击者"], [], [], [], ["冰"],
      [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"], [], []], [[8000, 5800], [3000], [1700], [2800], [1150]]),
      some ([["VWXYZ-神龙强击炮"], ["冰"], [], [], [], ["巨斧袭击者"], [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"], [], []],
      [[8000, 8000], [3000], [800], [2800], [1200]]), none, some ([["VWXYZ-神龙强击炮"], ["巨斧袭击者"], [], [], [],
      ["冰"], [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"], [], []], [[8000, 8000], [3000], [1700], [2800], [1150]]),
      some ([["VWXYZ-神龙强击炮"], [], [], [], [], ["食人虫"], [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"], [], []], [[8000,
      5450], [3000], [], [2800], []]), some ([[], [], [], [], ["VWXYZ-神龙强击炮"], ["食人虫"], [], ["神圣防护罩 -反射镜力-"],
      ["海"], ["火球"], [], []], [[8000, 8000], [], [], [], []]), none] := by decide +kernel

/-! ## 残局 999：元素英雄 火焰新宇侠、元素英雄 大地新宇侠

自己手卡有海（场地魔法），盖放着炸裂装甲，场上有元素英雄 新宇侠（攻 2500）、新空间侠·大地鼹鼠（攻 900；和对方怪兽进行战斗的伤害步骤开始时，可以让那只怪兽和这张卡回到手卡）和新空间侠·火焰甲虫（攻 500；
对方场上每有 1 张魔法·陷阱卡上升 400），额外卡组有元素英雄 火焰新宇侠（攻 2500，场上每有 1 张魔法·陷阱卡上升 400；让自己场上的元素英雄 新宇侠和新空间侠·火焰甲虫回到卡组来特殊召唤）和元素英雄 大地新宇侠
（攻 2500，1 回合 1 次，对方场上 1 只怪兽回到手卡；让元素英雄 新宇侠和新空间侠·大地鼹鼠回到卡组来特殊召唤）。对方场上有古代的机械巨人（攻 3000）。

发动海，特殊召唤元素英雄 火焰新宇侠，新空间侠·大地鼹鼠向古代的机械巨人攻击，一起回到手卡，元素英雄 火焰新宇侠直接攻击：2500 + 2 × 400。特殊召唤元素英雄 大地新宇侠的话是 2500 + 500。 -/

def puzzle999 (lp : Nat) : State :=
  State.setup
    { hand := [umi], extra := [elementalHEROGrandNeos, elementalHEROFlareNeos],
      spellTraps := [sakuretsuArmor.toSet],
      monsters := [elementalHERONeos.toMonster, neoSpacianGrandMole.toMonster, neoSpacianFlareScarab.toMonster] }
    { lp, monsters := [ancientGearGolem.toMonster] }

theorem puzzle999_line :
    (puzzle999 3300).isLethal [.activate 0 none, .pass, .pass, .proc 1 false [0, 8] .extra, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle999_wins : (puzzle999 3300).Wins := by win_search

theorem puzzle999_lp3301 : ¬ (puzzle999 3301).Wins := by no_win_search

/-- 元素英雄 大地新宇侠、火焰新宇侠、天空新宇侠：让「元素英雄 新宇侠」（再度召唤过的元素英雄 次新宇侠也行，没有再度召唤的话是通常怪兽，不行）和对应的「新空间侠」怪兽回到卡组来特殊召唤。大地新宇侠 1 回合 1 次，
对方 1 只怪兽回到手卡；火焰新宇侠的攻击力上升场上的魔法·陷阱卡数量 × 400；天空新宇侠在自己基本分比对方少的场合，攻击力上升那个差 -/
theorem puzzle999_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let u := elementalHERONeos.toMonster; let g := neoSpacianGrandMole.toMonster;
    let r := neoSpacianFlareScarab.toMonster; let h := neoSpacianAirHummingbird.toMonster;
    let kg := elementalHEROGrandNeos; let kr := elementalHEROFlareNeos; let ka := elementalHEROAirNeos;
    let s := fun (l : Nat) (c g : List Card) (m : List Monster) (e : List SetCard) => State.setup
      { lp := l, hand := c, grave := g, monsters := m, extra := [kg, kr, ka], deck := [umi], spellTraps := e }
        { lp := 5000, monsters := [axeRaider.toMonster, hyo.toMonster .faceDown],
          spellTraps := [mirrorForce.toSet], deck := [hinotama] } ;
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    let q := fun (j : Nat) => [Action.ignite 0 [] (some (.monster .opp j))] ++ p;
    let n := special kg.toMonster .extra;
    [see (s 8000 [] [] [u, g] []) (f 0 [0, 4] .extra), see (s 8000 [] [] [g, u] []) (f 0 [0, 4] .extra ++ q 0),
      see (s 8000 [] [] [u, r] []) [.proc 0 false [0, 4] .extra],
      see (s 8000 [] [] [elementalHERONeosAlius.toMonster, g] []) (f 0 [0, 4] .extra),
      see (s 8000 [] [] [elementalHERONeosAlius.toMonster, g] []) ([.again 0] ++ p ++ f 0 [0, 4] .extra),
      see (s 8000 [] [] [n] []) (q 1),
      see (s 8000 [] [] [n] []) (q 1 ++ [.ignite 0 [] (some (.monster .opp 0))]),
      see (s 8000 [] [] [u, r] []) (f 1 [0, 4] .extra),
      see (s 8000 [] [] [u, r] [umi.toFaceUp, mirrorForce.toSet]) (f 1 [0, 4] .extra),
      see (s 8000 [] [] [u, h] []) (f 2 [0, 4] .extra), see (s 3000 [] [] [u, h] []) (f 2 [0, 4] .extra),
      see (s 5000 [hinotama] [] [u, h] []) (f 2 [0, 4] .extra ++ [.activate 0 none] ++ p),
      see (s 8000 [monsterReborn] [{ kg with proper := true }] [] [])
        ([.activate 0 (some (.grave .mine 0))] ++ p),
      see (s 8000 [monsterReborn] [kg] [] []) [.activate 0 (some (.grave .mine 0))],
      see (s 8000 [polymerization, elementalHERONeos, neoSpacianGrandMole] [] [] []) [.activate 0 none]] =
    [some ([["元素英雄 大地新宇侠"], ["巨斧袭击者", "冰"], [], [], [], [], [], ["神圣防护罩 -反射镜力-"], ["海", "元素英雄 新宇侠",
      "新空间侠·大地鼹鼠"], ["火球"]], [[8000, 5000], [2500], [1700, 800], [2000], [1150, 1200]]), some ([["元素英雄 大地新宇侠"],
      ["冰"], [], ["巨斧袭击者"], [], [], [], ["神圣防护罩 -反射镜力-"], ["海", "新空间侠·大地鼹鼠", "元素英雄 新宇侠"], ["火球"]], [[8000,
      5000], [2500], [800], [2000], [1200]]), none, none, some ([["元素英雄 大地新宇侠"], ["巨斧袭击者", "冰"], [], [], [], [],
      [], ["神圣防护罩 -反射镜力-"], ["海", "元素英雄 次新宇侠", "新空间侠·大地鼹鼠"], ["火球"]], [[8000, 5000], [2500], [1700, 800],
      [2000], [1150, 1200]]), some ([["元素英雄 大地新宇侠"], ["巨斧袭击者"], [], ["冰"], [], [], [], ["神圣防护罩 -反射镜力-"], ["海"],
      ["火球"]], [[8000, 5000], [2500], [1700], [2000], [1150]]), none, some ([["元素英雄 火焰新宇侠"], ["巨斧袭击者", "冰"], [],
      [], [], [], [], ["神圣防护罩 -反射镜力-"], ["海", "元素英雄 新宇侠", "新空间侠·火焰甲虫"], ["火球"]], [[8000, 5000], [2900], [1700,
      800], [2000], [1150, 1200]]), some ([["元素英雄 火焰新宇侠"], ["巨斧袭击者", "冰"], [], [], [], [], ["海",
      "神圣防护罩 -反射镜力-"], ["神圣防护罩 -反射镜力-"], ["海", "元素英雄 新宇侠", "新空间侠·火焰甲虫"], ["火球"]], [[8000, 5000], [3700], [1700,
      800], [2000], [1150, 1200]]), some ([["元素英雄 天空新宇侠"], ["巨斧袭击者", "冰"], [], [], [], [], [], ["神圣防护罩 -反射镜力-"],
      ["海", "元素英雄 新宇侠", "新空间侠·天空蜂鸟"], ["火球"]], [[8000, 5000], [2500], [1700, 800], [2000], [1150, 1200]]),
      some ([["元素英雄 天空新宇侠"], ["巨斧袭击者", "冰"], [], [], [], [], [], ["神圣防护罩 -反射镜力-"], ["海", "元素英雄 新宇侠",
      "新空间侠·天空蜂鸟"], ["火球"]], [[3000, 5000], [4500], [1700, 800], [2000], [1150, 1200]]), some ([["元素英雄 天空新宇侠"],
      ["巨斧袭击者", "冰"], [], [], ["火球"], [], [], ["神圣防护罩 -反射镜力-"], ["海", "元素英雄 新宇侠", "新空间侠·天空蜂鸟"], ["火球"]], [[5000,
      4500], [2500], [1700, 800], [2000], [1150, 1200]]), some ([["元素英雄 大地新宇侠"], ["巨斧袭击者", "冰"], [], [],
      ["死者苏生"], [], [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"]], [[8000, 5000], [2500], [1700, 800], [2000], [1150,
      1200]]), none, none] := by decide +kernel

/-- 元素英雄 熔岩新宇侠、风暴新宇侠：要 3 只怪兽回到卡组，少 1 只、换成别的「新空间侠」都不行。熔岩新宇侠的攻击力上升场上的卡的数量 × 400；风暴新宇侠 1 回合 1 次，场上的魔法·陷阱卡（自己的也算）全部破坏，
没有的话不能发动 -/
theorem puzzle999_big_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let u := elementalHERONeos.toMonster; let g := neoSpacianGrandMole.toMonster;
    let r := neoSpacianFlareScarab.toMonster; let h := neoSpacianAirHummingbird.toMonster;
    let w := neoSpacianAquaDolphin.toMonster;
    let km := elementalHEROMagmaNeos; let ks := elementalHEROStormNeos; let y := axeRaider.toMonster;
    let s := fun (m : List Monster) (e o : List SetCard) => State.setup
      { hand := [hinotama, umi], monsters := m, extra := [km, ks], deck := [umi], spellTraps := e }
        { monsters := [y], spellTraps := o, deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    let n := special ks.toMonster .extra;
    [see (s [u, r, g] [] []) (f 0 [0, 4, 8] .extra),
      see (s [g, u, r, y] [umi.toFaceUp] [mirrorForce.toSet]) (f 0 [0, 4, 8] .extra),
      see (s [u, r] [] []) [.proc 0 false [0, 4] .extra],
      see (s [u, r, h] [] []) [.proc 0 false [0, 4, 8] .extra],
      see (s [u, h, w] [] []) (f 1 [0, 4, 8] .extra), see (s [u, h, g] [] []) [.proc 1 false [0, 4, 8] .extra],
      see (s [n] [umi.toFaceUp, sakuretsuArmor.toSet] [mirrorForce.toSet]) ([.ignite 0 [] none] ++ p),
      see (s [n] [] [mirrorForce.toSet])
        ([.ignite 0 [] none] ++ p ++ [.activate 1 none] ++ p ++ [.ignite 0 [] none]),
      see (s [n] [] []) [.ignite 0 [] none]] =
    [some ([["元素英雄 熔岩新宇侠"], ["巨斧袭击者"], ["火球", "海"], [], [], [], [], [], ["海", "元素英雄 新宇侠", "新空间侠·火焰甲虫",
      "新空间侠·大地鼹鼠"], ["火球"]], [[8000, 8000], [3800], [1700], [2500], [1150]]), some ([["巨斧袭击者", "元素英雄 熔岩新宇侠"],
      ["巨斧袭击者"], ["火球", "海"], [], [], [], ["海"], ["神圣防护罩 -反射镜力-"], ["海", "新空间侠·大地鼹鼠", "元素英雄 新宇侠", "新空间侠·火焰甲虫"],
      ["火球"]], [[8000, 8000], [1700, 5000], [1700], [1150, 2500], [1150]]), none, none, some ([["元素英雄 风暴新宇侠"],
      ["巨斧袭击者"], ["火球", "海"], [], [], [], [], [], ["海", "元素英雄 新宇侠", "新空间侠·天空蜂鸟", "新空间侠·水波海豚"], ["火球"]], [[8000,
      8000], [3000], [1700], [2500], [1150]]), none, some ([["元素英雄 风暴新宇侠"], ["巨斧袭击者"], ["火球", "海"], [], ["海",
      "炸裂装甲"], ["神圣防护罩 -反射镜力-"], [], [], ["海"], ["火球"]], [[8000, 8000], [3000], [1700], [2500], [1150]]), none,
      none] := by decide +kernel

/-! ## 残局 1000：混沌幻魔 阿米泰尔

自己手卡有双生精灵（攻 1900），场上有神炎皇 乌利亚（攻 0）、降雷皇 哈蒙（攻 4000）和幻魔皇 拉比艾尔（攻 4000），额外卡组有混沌幻魔 阿米泰尔（攻 0，自己回合上升 10000；
把自己场上的这 3 只怪兽除外来特殊召唤）。对方场上有攻击表示的牛头人（攻 1700）。

把 3 只怪兽除外，特殊召唤混沌幻魔 阿米泰尔，再通常召唤双生精灵，谁打倒牛头人都一样：10000 + 1900 − 1700。不特殊召唤混沌幻魔 阿米泰尔的话是 4000 + 4000 + 1900 − 1700。 -/

def puzzle1000 (lp : Nat) : State :=
  State.setup
    { hand := [geminiElf], extra := [armityleTheChaosPhantasm],
      monsters := [special uriaLordOfSearingFlames.toMonster, special hamonLordOfStrikingThunder.toMonster,
        special ravielLordOfPhantasms.toMonster] }
    { lp, monsters := [battleOx.toMonster] }

theorem puzzle1000_line :
    (puzzle1000 10200).isLethal [.summon 0 [], .pass, .pass, .proc 0 false [0, 4, 8] .extra, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle1000_wins : (puzzle1000 10200).Wins := by win_search

theorem puzzle1000_lp10201 : ¬ (puzzle1000 10201).Wins := by no_win_search

/-- 混沌幻魔 阿米泰尔：除外「神炎皇 乌利亚」「降雷皇 哈蒙」「幻魔皇 拉比艾尔」。攻击力在自己回合上升 10000，在对方回合是 0；不会被战斗破坏，但是照样受到伤害；特殊召唤过一次之后，可以用死者苏生特殊召唤 -/
theorem puzzle1000_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := armityleTheChaosPhantasm; let n := special k.toMonster .extra;
    let u := special uriaLordOfSearingFlames.toMonster; let h := special hamonLordOfStrikingThunder.toMonster;
    let r := special ravielLordOfPhantasms.toMonster;
    let s := fun (c g : List Card) (m o : List Monster) => State.setup
      { hand := c, grave := g, monsters := m, extra := [k], deck := [umi] }
        { monsters := o, deck := [hinotama], lp := 20000 };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p; let y := axeRaider.toMonster;
    let e := blueEyesWhiteDragon.toMonster;
    [see (s [] [] [u, h, r] []) (f 0 [0, 4, 8] .extra),
      see (s [] [] [u, h, r] []) (f 0 [0, 4, 8] .extra ++ b ++ [.attack 0 none] ++ p ++ p),
      see (s [] [] [u, h] []) [.proc 0 false [0, 4] .extra],
      see (s [] [] [u, h, h] []) [.proc 0 false [0, 4, 8] .extra], see (s [] [] [n] [e]) (b ++ a 0 0),
      see (s [] [] [e] [n]) (b ++ a 0 0), see (s [] [] [y] [special k.toMonster .extra]) (b ++ a 0 0),
      see (s [monsterReborn] [{ k with proper := true }] [] []) ([.activate 0 (some (.grave .mine 0))] ++ p),
      see (s [monsterReborn] [k] [] []) [.activate 0 (some (.grave .mine 0))]] =
    [some ([["混沌幻魔 阿米泰尔"], [], [], [], [], [], [], [], ["海"], ["火球"], ["神炎皇 乌利亚", "降雷皇 哈蒙", "幻魔皇 拉比艾尔"], []],
      [[8000, 20000], [10000], [], [0], []]), some ([["混沌幻魔 阿米泰尔"], [], [], [], [], [], [], [], ["海"], ["火球"],
      ["神炎皇 乌利亚", "降雷皇 哈蒙", "幻魔皇 拉比艾尔"], []], [[8000, 10000], [10000], [], [0], []]), none, none,
      some ([["混沌幻魔 阿米泰尔"], [], [], [], [], ["青眼白龙"], [], [], ["海"], ["火球"], [], []], [[8000, 13000], [10000],
      [], [0], []]), some ([["青眼白龙"], ["混沌幻魔 阿米泰尔"], [], [], [], [], [], [], ["海"], ["火球"], [], []], [[8000,
      17000], [3000], [0], [2500], [0]]), some ([["巨斧袭击者"], ["混沌幻魔 阿米泰尔"], [], [], [], [], [], [], ["海"],
      ["火球"], [], []], [[8000, 18300], [1700], [0], [1150], [0]]), some ([["混沌幻魔 阿米泰尔"], [], [], [], ["死者苏生"],
      [], [], [], ["海"], ["火球"], [], []], [[8000, 20000], [10000], [], [0], []]), none] := by decide +kernel

/-- 剑斗兽 希拉克略：让「剑斗兽 绳斗」和 2 只「剑斗兽」怪兽回到卡组来特殊召唤；魔法·陷阱卡发动时，可以丢弃 1 张手卡，那个发动无效并破坏，没有 1 回合 1 次的限制，怪兽的效果不行。剑斗兽 车斗：2 只「剑斗兽」怪兽，
融合怪兽也行（回到额外卡组） -/
theorem puzzle1000_gladiator_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := gladiatorBeastHeraklinos; let c := gladiatorBeastEssedarii; let l := gladiatorBeastLaquari.toMonster;
    let g := gladiatorBeastAndal.toMonster; let y := axeRaider.toMonster; let n := special k.toMonster .extra;
    let s := fun (h : List Card) (m o : List Monster) (w : List Card) => State.setup
      { hand := h, monsters := m, extra := [k, c], deck := [umi, umi] }
        { hand := w, monsters := o, deck := [hinotama] };
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    [see (s [] [l, g, g] [] []) (f 0 [0, 4, 8] .extra), see (s [] [g, l, l] [] []) (f 0 [0, 4, 8] .extra),
      see (s [] [g, g, g] [] []) [.proc 0 false [0, 4, 8] .extra],
      see (s [] [l, g, y] [] []) [.proc 0 false [0, 4, 8] .extra],
      see (s [] [l, g] [] []) [.proc 0 false [0, 4] .extra],
      see (s [] [l, g] [] []) (f 1 [0, 4] .extra),
      see (s [] [special k.toMonster .extra, g] [] []) (f 1 [0, 4] .extra),
      see (s [] [l, y] [] []) [.proc 1 false [0, 4] .extra],
      see (s [potOfGreed] [] [n] [hyo]) ([.activate 0 none, .quick 0 none [0]] ++ p),
      see (s [potOfGreed] [] [n] []) [.activate 0 none, .quick 0 none []],
      see (s [potOfGreed, hinotama] [] [n] [hyo, hyo])
        ([.activate 0 none, .quick 0 none [0]] ++ p ++ [.activate 0 none, .quick 0 none [0]] ++ p),
      see (s [] [cannonSoldier.toMonster, y] [n] [hyo]) [.ignite 0 [1] none, .quick 0 none [0]]] =
    [some ([["剑斗兽 希拉克略"], [], [], [], [], [], [], [], ["海", "海", "剑斗兽 绳斗", "剑斗兽 独眼斗", "剑斗兽 独眼斗"], ["火球"]],
      [[8000, 8000], [3000], [], [2800], []]), some ([["剑斗兽 希拉克略"], [], [], [], [], [], [], [], ["海", "海",
      "剑斗兽 独眼斗", "剑斗兽 绳斗", "剑斗兽 绳斗"], ["火球"]], [[8000, 8000], [3000], [], [2800], []]), none, none, none,
      some ([["剑斗兽 车斗"], [], [], [], [], [], [], [], ["海", "海", "剑斗兽 绳斗", "剑斗兽 独眼斗"], ["火球"]], [[8000, 8000],
      [2500], [], [1400], []]), some ([["剑斗兽 车斗"], [], [], [], [], [], [], [], ["海", "海", "剑斗兽 独眼斗"],
      ["火球"]], [[8000, 8000], [2500], [], [1400], []]), none, some ([[], ["剑斗兽 希拉克略"], [], [], ["强欲之壶"],
      ["冰"], [], [], ["海", "海"], ["火球"]], [[8000, 8000], [], [3000], [], [2800]]), none, some ([[],
      ["剑斗兽 希拉克略"], [], [], ["强欲之壶", "火球"], ["冰", "冰"], [], [], ["海", "海"], ["火球"]], [[8000, 8000], [],
      [3000], [], [2800]]), none] := by decide +kernel

/-- 旧神 努茨：把自己场上 1 只同调怪兽和 1 只超量怪兽送去墓地来特殊召唤，1 回合只能特殊召唤 1 次。1 回合 1 次，从手卡把 1 只 4 星怪兽特殊召唤；被送去墓地的场合，可以选场上 1 张卡（自己的也行）破坏 -/
theorem puzzle1000_ntss_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := elderEntityNtss; let g := special gaiaKnightTheForceOfEarth.toMonster .extra;
    let q := special number83GalaxyQueen.toMonster .extra; let n := special k.toMonster .extra;
    let y := axeRaider.toMonster;
    let s := fun (h r : List Card) (m : List Monster) => State.setup
      { hand := h, grave := r, monsters := m, extra := [k, k], deck := [umi] }
        { monsters := [axeRaider.toMonster .faceDown], spellTraps := [mirrorForce.toSet],
          deck := [hinotama] } ;
    let f := fun (i : Nat) (l : List Nat) (o : Birth) => [Action.proc i false l o] ++ p;
    let o := [Action.activate 0 (some (.monster .mine 0))] ++ p;
    let t := fun (t : Target) => [Action.trigger 0 (some t)] ++ p;
    [see (s [] [] [g, q]) (f 0 [0, 4] .extra), see (s [] [] [q, y, g]) (f 1 [0, 8] .extra),
      see (s [] [] [g, g]) [.proc 0 false [0, 4] .extra], see (s [] [] [g, y]) [.proc 0 false [0, 4] .extra],
      see (s [] [] [g, q, g, q]) (f 0 [0, 4] .extra ++ [.proc 0 false [0, 4] .extra]),
      see (s [geminiElf, hyo] [] [n]) ([.ignite 0 [] none] ++ p ++ [.choose (some (.hand 0 false))]),
      see (s [geminiElf, hyo] [] [n]) ([.ignite 0 [] none] ++ p ++ [.choose (some (.hand 1 false))]),
      see (s [hyo] [] [n]) [.ignite 0 [] none],
      see (s [geminiElf, geminiElf] [] [n])
        ([.ignite 0 [] none] ++ p ++ [.choose (some (.hand 0 false)), .ignite 0 [] none]),
      see (s [offeringsToTheDoomed] [] [n]) (o ++ t (.monster .opp 0)),
      see (s [offeringsToTheDoomed] [] [n]) (o ++ t (.spellTrap .opp 0)),
      see (s [offeringsToTheDoomed] [] [n, y]) (o ++ t (.monster .mine 0)),
      see (s [offeringsToTheDoomed] [] [n]) (o ++ [.pass]),
      see (s [monsterReborn] [{ k with proper := true }] []) [.activate 0 (some (.grave .mine 0))]] =
    [some ([["旧神 努茨"], ["巨斧袭击者"], [], [], ["大地之骑士 盖亚骑士", "No.83 银河女王"], [], [], ["神圣防护罩 -反射镜力-"], ["海"],
      ["火球"]], [[8000, 8000], [2500], [1700], [1200], [1150]]), some ([["巨斧袭击者", "旧神 努茨"], ["巨斧袭击者"], [], [],
      ["No.83 银河女王", "大地之骑士 盖亚骑士"], [], [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"]], [[8000, 8000], [1700, 2500],
      [1700], [1150, 1200], [1150]]), none, none, none, some ([["旧神 努茨", "双生精灵"], ["巨斧袭击者"], ["冰"], [], [], [],
      [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"]], [[8000, 8000], [2500, 1900], [1700], [1200, 900], [1150]]), none,
      none, none, some ([[], [], [], [], ["旧神 努茨", "给死者的供物"], ["巨斧袭击者"], [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"]],
      [[8000, 8000], [], [], [], []]), some ([[], ["巨斧袭击者"], [], [], ["旧神 努茨", "给死者的供物"], ["神圣防护罩 -反射镜力-"], [],
      [], ["海"], ["火球"]], [[8000, 8000], [], [1700], [], [1150]]), some ([[], ["巨斧袭击者"], [], [], ["旧神 努茨",
      "给死者的供物", "巨斧袭击者"], [], [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"]], [[8000, 8000], [], [1700], [], [1150]]),
      some ([[], ["巨斧袭击者"], [], [], ["旧神 努茨", "给死者的供物"], [], [], ["神圣防护罩 -反射镜力-"], ["海"], ["火球"]], [[8000,
      8000], [], [1700], [], [1150]]), none] := by decide +kernel

end YuGiOh.Puzzles
