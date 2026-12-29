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

end YuGiOh.Puzzles
