import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 776～800

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 776：自爆蚁、针球

自己基本分 3000，手卡有隐居者的猛毒药（自己回复 1200 基本分，或者给与对方 800 伤害），场上有里侧守备表示的自爆蚁（攻 1500；反转时双方受到 1000 伤害，被破坏送去墓地时给与对方 1000 伤害）和
针球（攻 750；反转时支付 2000 基本分，给与对方 1000 伤害）；对手场上有恶魔召唤（攻 2500），基本分 3000。

猛毒药要用来回复：4200 − 1000 − 2000 剩 1200，自爆蚁再撞恶魔召唤受到 1000 伤害，还剩 200；对方受到 1000 + 1000 + 1000。 -/

def puzzle776 (lp : Nat) : State :=
  State.setup
    { lp := 3000, hand := [poisonOfTheOldMan],
      monsters := [selfDestructAnt.toMonster .faceDown, needleBall.toMonster .faceDown] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle776_line :
    (puzzle776 3000).isLethal [.activate 0 none, .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass,
      .changePosition 1, .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle776_wins : (puzzle776 3000).Wins := by win_search

theorem puzzle776_lp3001 : ¬ (puzzle776 3001).Wins := by no_win_search

/-- 自爆蚁：反转时双方受到 1000 伤害，被破坏送去墓地时再给与对方 1000 伤害，两个效果各算各的；针球：反转时支付 2000 基本分，给与对方 1000 伤害，正好 2000 也能支付，但是马上就输了；
混沌咒术师：反转时除外双方墓地 1 只怪兽；王族亲卫队：每次反转攻击力·守备力上升 300。结果是（双方的基本分、双方怪兽的攻击力，自己的怪兽、对方的怪兽、自己的手卡、墓地） -/
theorem puzzle776_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)));
    let s := fun (lp : Nat) (c : Card) => State.setup
      { lp := lp, monsters := [c.toMonster .faceDown], grave := [haniwa],
        deck := [happyLover, soulTaker, fabledKushano, skullServant] }
      { monsters := [summonedSkull.toMonster], grave := [axeRaider] };
    let t := fun (g : Option Target) => [Action.changePosition 0, .trigger 0 g, .pass, .pass];
    let p := [Action.pass, .pass];
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    [see (s 8000 selfDestructAnt) (t none), see (s 8000 selfDestructAnt) (t none ++ b ++ [.trigger 0 none] ++ p),
      see (s 1000 selfDestructAnt) (t none), see (s 8000 needleBall) (t none), see (s 1900 needleBall) (t none),
      see (s 2000 needleBall) [.changePosition 0, .trigger 0 none],
      see (s 8000 witchDoctorOfChaos) (t (some (.graves [0] []))),
      see (s 8000 witchDoctorOfChaos) (t (some (.graves [] [0]))), see (s 8000 royalKeeper) (t none),
      see (s 8000 royalKeeper) (t none ++ [.ignite 0 [] none] ++ p ++ [.changePosition 0])] =
    [some ([[7000, 7000], [1500], [2500]], [["自爆蚁"], ["恶魔召唤"], [], ["埴轮"]]), some ([[6000, 6000], [], [2500]],
      [[], ["恶魔召唤"], [], ["埴轮", "自爆蚁"]]), some ([[0, 7000], [1500], [2500]], [["自爆蚁"], ["恶魔召唤"], [], ["埴轮"]]),
      some ([[6000, 7000], [750], [2500]], [["针球"], ["恶魔召唤"], [], ["埴轮"]]), none, some ([[0, 8000], [750],
      [2500]], [["针球"], ["恶魔召唤"], [], ["埴轮"]]), some ([[8000, 8000], [500], [2500]], [["混沌咒术师"], ["恶魔召唤"], [],
      []]), some ([[8000, 8000], [500], [2500]], [["混沌咒术师"], ["恶魔召唤"], [], ["埴轮"]]), some ([[8000, 8000],
      [1900], [2500]], [["王族亲卫队"], ["恶魔召唤"], [], ["埴轮"]]), none] := by decide +kernel

/-- 魔神童：反转时把卡组 1 只恶魔族怪兽送去墓地，从手卡、卡组送去墓地时把自己里侧守备表示特殊召唤（当作雷破的代价丢弃也可以），从场上送去墓地不行；
由魔界到冥界的巴士：只能检索暗属性、光属性以外的恶魔族怪兽 -/
theorem puzzle776_deck_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let s := fun (c : Card) => State.setup
      { monsters := [c.toMonster .faceDown],
        deck := [terrifyingToddlerOfTorment, headlessKnight, summonedSkull, fabledKushano] }
      {};
    let t := fun i => [Action.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.deck i false))];
    let p := [Action.pass, .pass]; let b := tourBusToForbiddenRealms; let k := terrifyingToddlerOfTorment;
    [see (s k) (t 2), see (s k) (t 0 ++ [.trigger 0 none] ++ p),
      see (s k) (t 0 ++ [.pass]), see (s b) (t 1), see (s b) (t 2),
      see (State.setup { hand := [k], spellTraps := [raigekiBreak.toSet] } { monsters := [axeRaider.toMonster] })
        ([.activateSet 0 (some (.monster .opp 0)) [0]] ++ p ++ [.trigger 0 none] ++ p),
      see (State.setup { monsters := [k.toMonster] } { monsters := [axeRaider.toMonster] })
        ([.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p ++ [.trigger 0 none])] =
    [some ([["魔神童"], [], [], ["恶魔召唤"]], [[.attack], []]), some ([["魔神童", "魔神童"], [], [], []], [[.attack,
      .faceDown], []]), some ([["魔神童"], [], [], ["魔神童"]], [[.attack], []]), some ([["由魔界到冥界的巴士"], [], ["无头骑士"],
      []], [[.attack], []]), none, some ([["魔神童"], [], [], ["雷破"]], [[.faceDown], []]), none] := by decide +kernel

/-! ## 残局 777：迅捷大仓鼠

自己手卡有太阳之书（场上 1 只里侧守备表示怪兽变成表侧攻击表示）和双生精灵（攻 1900），场上有里侧守备表示的迅捷大仓鼠（攻 1100；反转时，从卡组把 1 只 3 星以下的兽族怪兽里侧守备表示特殊召唤），
卡组有白尾黑猫（反转时，对方场上 2 只和自己场上 1 只怪兽回到手卡）和死亡仓鼠；对手场上有青眼白龙（攻 3000）和恶魔召唤（攻 2500），基本分 3000。

这回合特殊召唤的白尾黑猫不能反转召唤，用太阳之书翻开；自己回到手卡的选它自己：1900 + 1100。 -/

def puzzle777 (lp : Nat) : State :=
  State.setup
    { hand := [bookOfTaiyou, geminiElf], monsters := [superNimbleMegaHamster.toMonster .faceDown],
      deck := [darkCatWithWhiteTail, bubonicVermin] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster] }

theorem puzzle777_line :
    (puzzle777 3000).isLethal [.summon 1 [], .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 true)), .activate 0 (some (.monster .mine 2)), .pass, .pass,
      .trigger 0 (some (.cards [⟨.mine, true, 2⟩, ⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩])), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle777_wins : (puzzle777 3000).Wins := by win_search

theorem puzzle777_lp3001 : ¬ (puzzle777 3001).Wins := by no_win_search

/-- 死亡仓鼠只能特殊召唤同名怪兽，迅捷大仓鼠是 3 星以下的兽族怪兽，都是里侧守备表示，这回合不能反转召唤，但是可以用太阳之书翻开；小骑兵被战斗破坏时特殊召唤 2 星以下的战士族怪兽；
爆裂埋伏复活的怪兽、过早的归还特殊召唤的除外的怪兽（要另外除外 1 张手卡）都是里侧守备表示 -/
theorem puzzle777_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let s := fun (h : List Card) (m : Monster) (x : List SetCard) => State.setup
      { hand := h, monsters := [m],
        spellTraps := x, grave := [petitDragon, wattkid], banished := [axeRaider],
        deck := [bubonicVermin, darkCatWithWhiteTail, battleOx, armedNinja, littleTrooper] }
      { monsters := [summonedSkull.toMonster] };
    let p := [Action.pass, .pass]; let c := fun i d => [Action.choose (some (.deck i d))];
    let t := [Action.changePosition 0, .trigger 0 none, .pass, .pass]; let x := axeRaider.toMonster;
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none] ++ p;
    [see (s [] (bubonicVermin.toMonster .faceDown) []) (t ++ c 0 true),
      see (s [] (bubonicVermin.toMonster .faceDown) []) (t ++ c 1 true),
      see (s [] (superNimbleMegaHamster.toMonster .faceDown) []) (t ++ c 1 true ++ [.changePosition 1]),
      see (s [] (superNimbleMegaHamster.toMonster .faceDown) []) (t ++ c 1 false),
      see (s [bookOfTaiyou] (superNimbleMegaHamster.toMonster .faceDown) [])
        (t ++ c 1 true ++ [.activate 0 (some (.monster .mine 1))] ++ p),
      see (s [] littleTrooper.toMonster []) (b ++ c 3 true), see (s [] littleTrooper.toMonster []) (b ++ c 2 true),
      see (s [] x [burstRebirth.toSet]) ([.activateSet 0 (some (.grave .mine 0))] ++ p),
      see (s [haniwa] x [prematureReturn.toSet]) ([.activateSet 0 (some (.banished .mine 0)) [0]] ++ p),
      see (s [] x [prematureReturn.toSet]) [.activateSet 0 (some (.banished .mine 0))]] =
    [some ([["死亡仓鼠", "死亡仓鼠"], ["恶魔召唤"], [], ["小龙", "电气小子"]], [[.attack, .faceDown], [.attack]]), none, none,
      none, some ([["迅捷大仓鼠", "白尾黑猫"], ["恶魔召唤"], [], ["小龙", "电气小子", "太阳之书"]], [[.attack, .attack], [.attack]]),
      some ([["青衣忍者"], ["恶魔召唤"], [], ["小龙", "电气小子", "小骑兵"]], [[.faceDown], [.attack]]), none, some ([["巨斧袭击者",
      "小龙"], ["恶魔召唤"], [], ["电气小子", "爆裂埋伏"]], [[.attack, .faceDown], [.attack]]), some ([["巨斧袭击者", "巨斧袭击者"],
      ["恶魔召唤"], [], ["小龙", "电气小子", "过早的归还"]], [[.attack, .faceDown], [.attack]]), none] := by decide +kernel

/-- 可以选表侧表示还是里侧守备表示的特殊召唤：怒怒怒魔女从手卡特殊召唤「怒怒怒」怪兽（同名的不行）；黄衣忍者从手卡特殊召唤 4 星以下的「忍者」怪兽，那之后只有从额外卡组的特殊召唤受限制，还可以死者苏生；
缬草小鹿丢弃 1 张手卡复活 2 星以下的兽族怪兽；守墓的神职复活 4 星的「守墓」怪兽；成金忍者把手卡 1 张陷阱卡送去墓地，从卡组特殊召唤 4 星以下的「忍者」怪兽，不能用魔法卡当代价 -/
theorem puzzle777_hand_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let s := fun (h g d : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, deck := d, monsters := m }
      { monsters := [summonedSkull.toMonster] };
    let p := [Action.pass, .pass]; let w := dododoWitch; let b := dododoBot; let n := yellowNinja;
    let k := whiteNinja;
    let a := valerifawnMysticalBeastOfTheForest; let g := gravekeepersHeadman; let u := upstartGoldenNinja;
    let t := fun d => [Action.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 d))];
    [see (s [w, b] [] [] []) (t false), see (s [w, b] [] [] []) (t true), see (s [w, w] [] [] []) (t true),
      see (s [n, k] [] [] []) (t false), see (s [n, k] [] [] []) (t true),
      see (s [n, k, monsterReborn] [axeRaider] [] []) (t true ++ [.activate 0 (some (.grave .mine 0))]),
      see (s [haniwa] [darkCatWithWhiteTail] [] [a.toMonster]) ([.ignite 0 [0] (some (.grave .mine 0))] ++ p),
      see (s [haniwa] [a] [] [a.toMonster]) [.ignite 0 [0] (some (.grave .mine 0))],
      see (s [g] [gravekeepersSpy] [] []) ([.summon 0 [], .trigger 0 (some (.grave .mine 0))] ++ p),
      see (s [g] [gravekeepersCurse] [] []) [.summon 0 [], .trigger 0 (some (.grave .mine 0))],
      see (s [raigekiBreak] [] [n, k] [u.toMonster]) ([.ignite 0 [0] none] ++ p ++ [.choose (some (.deck 1 false))]),
      see (s [raigekiBreak] [] [n, k] [u.toMonster]) ([.ignite 0 [0] none] ++ p ++ [.choose (some (.deck 1 true))]),
      see (s [hinotama] [] [n, k] [u.toMonster]) [.ignite 0 [0] none]] =
    [some ([["怒怒怒魔女", "怒怒怒机器人"], ["恶魔召唤"], [], []], [[.attack, .attack], [.attack]]), some ([["怒怒怒魔女",
      "怒怒怒机器人"], ["恶魔召唤"], [], []], [[.attack, .faceDown], [.attack]]), none, some ([["黄衣忍者", "白衣忍者"], ["恶魔召唤"],
      [], []], [[.attack, .attack], [.attack]]), some ([["黄衣忍者", "白衣忍者"], ["恶魔召唤"], [], []], [[.attack,
      .faceDown], [.attack]]), some ([["黄衣忍者", "白衣忍者"], ["恶魔召唤"], [], ["巨斧袭击者"]], [[.attack, .faceDown],
      [.attack]]), some ([["森之圣兽 缬草小鹿", "白尾黑猫"], ["恶魔召唤"], [], ["埴轮"]], [[.attack, .attack], [.attack]]), none,
      some ([["守墓的神职", "守墓的侦察者"], ["恶魔召唤"], [], []], [[.attack, .attack], [.attack]]), none, some ([["成金忍者",
      "白衣忍者"], ["恶魔召唤"], [], ["雷破"]], [[.attack, .defense], [.attack]]), some ([["成金忍者", "白衣忍者"], ["恶魔召唤"], [],
      ["雷破"]], [[.attack, .faceDown], [.attack]]), none] := by decide +kernel

/-- 守墓的使徒：被对方怪兽的攻击破坏时，从卡组把 1 只别的「守墓」怪兽里侧守备表示特殊召唤（被攻击的是里侧表示的也可以）；自己攻击时被破坏不行 -/
theorem puzzle777_battle_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let s := fun (m o : List Monster) => State.setup
      { monsters := m, deck := [gravekeepersNobleman, gravekeepersCannonholder] }
      { monsters := o, deck := [gravekeepersNobleman, gravekeepersCannonholder, wattkid] };
    let n := gravekeepersNobleman.toMonster; let x := axeRaider.toMonster; let p := [Action.pass, .pass];
    let a := [Action.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p ++ [.trigger 0 none];
    [see (s [x] [n]) (a ++ p ++ [.choose (some (.deck 1 true))]),
      see (s [x] [n]) (a ++ p ++ [.choose (some (.deck 0 true))]),
      see (s [x] [n]) (a ++ p ++ [.choose (some (.deck 2 true))]), see (s [n] [x]) a,
      see (s [x, x] [gravekeepersNobleman.toMonster .faceDown])
        (a ++ p ++ [.choose (some (.deck 1 true)), .attack 1 (some 0)] ++ p ++ p)] =
    [some ([["巨斧袭击者"], ["守墓的重炮手"], [], []], [[.attack], [.faceDown]]), none, none, none, some ([["巨斧袭击者",
      "巨斧袭击者"], [], [], []], [[.attack, .attack], []])] := by decide +kernel

/-- 一次选几张卡：白尾黑猫是对方 2 只和自己 1 只，华丽哈尼最多 3 只，龙卷鸟是场上 2 张魔法·陷阱卡，食使徒虫是场上 2 只怪兽，
二重身是 2 张盖放的魔法·陷阱卡，企鹅忍者是对方最多 2 张魔法·陷阱卡（再把自己变成里侧守备表示以后这回合不能反转召唤）；
梦魇企鹅是对方 1 张卡，守护者雕像是对方 1 只怪兽。结果是（自己的怪兽、对方的怪兽、对方的魔法·陷阱卡、自己的手卡、对方的手卡、自己的墓地、对方的墓地） -/
theorem puzzle777_bounce_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.me.hand,
        t.opp.hand, t.me.grave, t.opp.grave].map (·.map (·.name));
    let s := fun (c : Card) (o : List Monster) (x : List SetCard) => State.setup
      { monsters := [c.toMonster .faceDown, axeRaider.toMonster], spellTraps := [faceUp insectBarrier] }
      { monsters := o, spellTraps := x };
    let t := fun (l : List Spot) => [Action.changePosition 0, .trigger 0 (some (.cards l)), .pass, .pass];
    let u := fun (x : Target) => [Action.changePosition 0, .trigger 0 (some x), .pass, .pass];
    let w := summonedSkull.toMonster; let y := battleOx.toMonster .faceDown; let m := mirrorForce.toSet;
    let h := hinotama.toSet; let a := Spot.mk .opp true 0; let b := Spot.mk .opp true 1;
    let c := Spot.mk .opp false 0;
    let d := Spot.mk .opp false 1; let e := Spot.mk .mine true 0;
    [see (s darkCatWithWhiteTail [w, y] []) (t [e, a, b]), see (s darkCatWithWhiteTail [w] []) (t [e, a]),
      see (s hadeHane [w, y] []) (t [a, b]), see (s hadeHane [w, y] []) (t [e, a, b]),
      see (s hadeHane [w] [m]) (t [a, c]),
      see (s tornadoBird [w] [m, h]) (t [c, d]), see (s tornadoBird [w] [m]) (t [⟨.mine, false, 0⟩, c]),
      see (s noblemanEaterBug [w, y] []) (t [a, b]), see (s noblemanEaterBug [w] []) (t [e, a]),
      see (s greenkappa [] [m, h]) (t [c, d]), see (s greenkappa [] [m, faceUp insectBarrier]) (t [c, d]),
      see (s penguinNinja [w] [m, h]) (t [c]), see (s penguinNinja [w] [m, h]) (t [c, d]),
      see (s penguinNinja [w] [m, h]) (t [c, d]
        ++ [.ignite 0 [] (some (.monster .mine 0)), .pass, .pass, .changePosition 0]),
      see (s nightmarePenguin [w] [m]) (u (.spellTrap .opp 0)), see (s guardianStatue [w] [m]) (u (.monster .opp 0)),
      see (s guardianStatue [w] [m]) (u (.spellTrap .opp 0))] =
    [some [["巨斧袭击者"], [], [], ["白尾黑猫"], ["恶魔召唤", "牛头人"], [], []], none, some [["华丽哈尼", "巨斧袭击者"], [], [], [],
      ["恶魔召唤", "牛头人"], [], []], some [["巨斧袭击者"], [], [], ["华丽哈尼"], ["恶魔召唤", "牛头人"], [], []], none, some [["龙卷鸟",
      "巨斧袭击者"], ["恶魔召唤"], [], [], ["神圣防护罩 -反射镜力-", "火球"], [], []], some [["龙卷鸟", "巨斧袭击者"], ["恶魔召唤"], [],
      ["除虫网"], ["神圣防护罩 -反射镜力-"], [], []], some [["食使徒虫", "巨斧袭击者"], [], [], [], [], [], ["恶魔召唤", "牛头人"]],
      some [["巨斧袭击者"], [], [], [], [], ["食使徒虫"], ["恶魔召唤"]], some [["二重身", "巨斧袭击者"], [], [], [], [], [],
      ["神圣防护罩 -反射镜力-", "火球"]], none, some [["企鹅忍者", "巨斧袭击者"], ["恶魔召唤"], ["火球"], [], ["神圣防护罩 -反射镜力-"], [], []],
      some [["企鹅忍者", "巨斧袭击者"], ["恶魔召唤"], [], [], ["神圣防护罩 -反射镜力-", "火球"], [], []], none, some [["梦魇企鹅", "巨斧袭击者"],
      ["恶魔召唤"], [], [], ["神圣防护罩 -反射镜力-"], [], []], some [["守护者雕像", "巨斧袭击者"], [], ["神圣防护罩 -反射镜力-"], [], ["恶魔召唤"],
      [], []], none] := by decide +kernel

/-! ## 残局 778：伟大的神灵

自己场上有伟大的神灵（攻 500；1 回合 1 次能把自己变成里侧守备表示；反转召唤成功时，场上 1 只地属性怪兽的原本攻击力和守备力到回合结束时交换）、双生精灵（攻 1900）和牛头人（攻 1700）；
对手场上有铁钢装甲虫（地属性，攻 2800、守 1500），基本分 2600。

伟大的神灵变成里侧再反转召唤，铁钢装甲虫的攻击力变成 1500：400 + 500 + 1700。 -/

def puzzle778 (lp : Nat) : State :=
  State.setup
    { monsters := [greatSpirit.toMonster, geminiElf.toMonster, battleOx.toMonster] }
    { lp, monsters := [metalArmoredBug.toMonster] }

theorem puzzle778_line :
    (puzzle778 2600).isLethal [.ignite 0 [] none, .pass, .pass, .changePosition 0,
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle778_wins : (puzzle778 2600).Wins := by win_search

theorem puzzle778_lp2601 : ¬ (puzzle778 2601).Wins := by no_win_search

/-- 伟大的神灵：把自己变成里侧守备表示再反转召唤，交换双方场上 1 只地属性怪兽的原本攻击力和守备力，别的属性不行；没有对象也可以反转召唤；沙貘：反转时把场上 1 只「沙貘」以外的表侧表示怪兽变成里侧守备表示。
结果是（双方的基本分，自己、对方怪兽的攻击力，自己、对方怪兽的守备力，双方怪兽的表示形式） -/
theorem puzzle778_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp],
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let s := fun (m o : List Monster) => State.setup { monsters := m } { monsters := o };
    let g := greatSpirit.toMonster;
    let p := [Action.pass, .pass]; let y := metalArmoredBug.toMonster; let w := blueEyesWhiteDragon.toMonster;
    let i := [Action.ignite 0 [] none, .pass, .pass];
    let c := fun d j => [Action.changePosition 0, .trigger 0 (some (.monster d j))];
    [see (s [g] [y]) (i ++ c .opp 0 ++ p), see (s [g] [y]) (i ++ c .mine 0 ++ p), see (s [g] [w]) (i ++ c .opp 0),
      see (s [g] [w]) (i ++ [.changePosition 0] ++ [.pass, .pass, .pass] ++ [.ignite 0 [] none]),
      see (s [desertapir.toMonster .faceDown] [w]) (c .opp 0 ++ p),
      see (s [desertapir.toMonster .faceDown] [w]) (c .mine 0),
      see (s [{ greatSpirit.toMonster .faceDown with summoned := false }] [y]) (c .opp 0 ++ p)] =
    [some ([[8000, 8000], [500], [1500], [1500], [2800]], [[.attack], [.attack]]), some ([[8000, 8000], [1500],
      [2800], [500], [1500]], [[.attack], [.attack]]), none, none, some ([[8000, 8000], [900], [3000], [300],
      [2500]], [[.attack], [.faceDown]]), none, some ([[8000, 8000], [500], [1500], [1500], [2800]], [[.attack],
      [.attack]])] := by decide +kernel

/-- 滚滚球：伤害步骤结束时把战斗过的对方怪兽变成里侧守备表示，攻击、被攻击都可以，对方怪兽被破坏了就不行；业火之锤：战斗破坏对方怪兽时，把对方 1 只表侧表示怪兽变成里侧守备表示；
土地锯：特殊召唤成功时，双方别的特殊召唤的怪兽全部变成里侧守备表示，通常召唤成功时没有这个效果 -/
theorem puzzle778_battle_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp],
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let s := fun (m o : List Monster) => State.setup { monsters := m } { monsters := o };
    let p := [Action.pass, .pass];
    let a := fun i j => [Action.toBattle, .pass, .pass, .attack i (some j), .pass, .pass, .pass, .pass];
    let g := gonogo.toMonster; let h := infernoHammer.toMonster; let x := axeRaider.toMonster;
    let w := blueEyesWhiteDragon.toMonster;
    [see (s [g] [mysticalElf.toMonster .defense]) (a 0 0 ++ [.trigger 0 none] ++ p),
      see (s [g] [happyLover.toMonster]) (a 0 0 ++ [.trigger 0 none]),
      see (s [x] [gonogo.toMonster .defense]) (a 0 0 ++ [.trigger 0 none]),
      see (s [beanSoldier.toMonster] [gonogo.toMonster .defense]) (a 0 0 ++ [.trigger 0 none] ++ p),
      see (s [h, x] [x, w]) (a 0 0 ++ [.trigger 0 (some (.monster .opp 0))] ++ p),
      see (s [h, x] [x, w]) (a 0 0 ++ [.trigger 0 (some (.monster .mine 0))]),
      see (State.setup { hand := [monsterReborn], monsters := [special x], grave := [terreneToothedTsuchinoko] }
          { monsters := [special w, x] })
        ([.activate 0 (some (.grave .mine 0))] ++ p ++ [.trigger 0 none] ++ p),
      see (State.setup { hand := [terreneToothedTsuchinoko], monsters := [special x] } { monsters := [special w, x] })
        ([.summon 0 [], .trigger 0 none])] =
    [some ([[7350, 8000], [1350], [800], [1600], [2000]], [[.attack], [.faceDown]]), none, some ([[8000, 8000],
      [1700], [], [1150], []], [[.attack], []]), some ([[7800, 8000], [1400], [1350], [1300], [1600]],
      [[.faceDown], [.defense]]), some ([[8000, 7300], [2400, 1700], [3000], [0, 1150], [2500]], [[.attack,
      .attack], [.faceDown]]), none, some ([[8000, 8000], [1700, 1600], [3000, 1700], [1150, 500], [2500,
      1150]], [[.faceDown, .attack], [.faceDown, .attack]]), none] := by decide +kernel

/-! ## 残局 779：超念铳士 瓦隆

自己场上有超念铳士 瓦隆（攻 2500，有 1 个超量素材；取除 1 个超量素材，把对方 1 只表侧表示怪兽变成里侧守备表示；送去墓地时，破坏场上 1 张里侧表示的卡）和
加农炮兵（攻 1400；解放 1 只怪兽，给与对方 500 伤害）；对手场上有青眼白龙（攻 3000、守 2500），基本分 2400。

青眼白龙变成里侧守备表示，解放瓦隆，把它破坏；加农炮兵直接攻击，到主要阶段 2 再解放自己：500 + 1400 + 500。 -/

def puzzle779 (lp : Nat) : State :=
  State.setup
    { monsters := [{ vallonTheSuperPsySkyblaster.toMonster with xyzMats := [(summonedSkull, false)] },
        cannonSoldier.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle779_line :
    (puzzle779 2400).isLethal [.quick 0 (some (.monster .opp 0)) [0], .pass, .pass, .ignite 1 [0] none, .pass,
      .pass, .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .toMain2, .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

theorem puzzle779_wins : (puzzle779 2400).Wins := by win_search

theorem puzzle779_lp2401 : ¬ (puzzle779 2401).Wins := by no_win_search

/-- 超念铳士 瓦隆：自己、对方的主要阶段都能取除 1 个超量素材，把对方 1 只表侧表示怪兽变成里侧守备表示，连接怪兽不行，战斗阶段不行；
送去墓地时破坏场上 1 张里侧表示的卡，刚变成里侧的怪兽也可以，表侧表示的怪兽不行 -/
theorem puzzle779_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let v := { vallonTheSuperPsySkyblaster.toMonster with xyzMats := [(summonedSkull, false)] };
    let w := blueEyesWhiteDragon.toMonster; let p := [Action.pass, .pass]; let c := cannonSoldier.toMonster;
    let s := fun (m o : List Monster) (x : List SetCard) => State.setup
      { monsters := m } { monsters := o, spellTraps := x };
    let q := [Action.quick 0 (some (.monster .opp 0)) [0], .pass, .pass];
    [see (s [v] [w] []) q, see (s [vallonTheSuperPsySkyblaster.toMonster] [w] []) q,
      see (s [v] [trafficGhost.toMonster] []) q,
      see (s [v] [w] []) ([.toBattle] ++ p ++ [.quick 0 (some (.monster .opp 0)) [0]]),
      see (s [v, c] [w] [mirrorForce.toSet]) (q ++ [.ignite 1 [0] none] ++ p ++ [.trigger 0 (some (.monster .opp 0))]
        ++ p),
      see (s [v, c] [w] [mirrorForce.toSet])
        ([.ignite 1 [0] none] ++ p ++ [.trigger 0 (some (.spellTrap .opp 0))] ++ p),
      see (s [v, c] [w] [mirrorForce.toSet]) ([.ignite 1 [0] none] ++ p ++ [.trigger 0 (some (.monster .opp 0))]),
      see (State.setup { hand := [haniwa], monsters := [axeRaider.toMonster] } { monsters := [v] })
        [.summon 0 [], .pass, .quick 0 (some (.monster .mine 0)) [0], .pass, .pass]] =
    [some ([["超念铳士 瓦隆"], ["青眼白龙"], [], ["恶魔召唤"]], [[.attack], [.faceDown]]), none, none, none, some ([["加农炮兵"],
      [], [], ["恶魔召唤", "超念铳士 瓦隆"]], [[.attack], []]), some ([["加农炮兵"], ["青眼白龙"], [], ["超念铳士 瓦隆", "恶魔召唤"]],
      [[.attack], [.attack]]), none, some ([["巨斧袭击者", "埴轮"], ["超念铳士 瓦隆"], [], []], [[.faceDown, .attack],
      [.attack]])] := by decide +kernel

/-- 企鹅忍者：自己场上 1 只「企鹅」怪兽变成里侧守备表示，自己也可以，别的怪兽、对方的「企鹅」怪兽不行，按卡名 1 回合 1 次 -/
theorem puzzle779_penguin_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let s := fun (m o : List Monster) => State.setup { monsters := m } { monsters := o };
    let n := penguinNinja.toMonster; let b := boltPenguin.toMonster; let w := blueEyesWhiteDragon.toMonster;
    let i := fun d j => [Action.ignite 0 [] (some (.monster d j)), .pass, .pass]; let x := axeRaider.toMonster;
    [see (s [n, b] [w]) (i .mine 1), see (s [n, b] [w]) (i .mine 0), see (s [n, x] [w]) (i .mine 1),
      see (s [n] [boltPenguin.toMonster]) (i .opp 0), see (s [n, b] [w]) (i .mine 1 ++ i .mine 0),
      see (s [n, n] [w]) (i .mine 1 ++ [.ignite 0 [] (some (.monster .mine 0))])] =
    [some ([["企鹅忍者", "电击企鹅"], ["青眼白龙"], [], []], [[.attack, .faceDown], [.attack]]), some ([["企鹅忍者", "电击企鹅"],
      ["青眼白龙"], [], []], [[.faceDown, .attack], [.attack]]), none, none, none, none] := by decide +kernel

/-- 星际仙踪-格琳德尔：支付 500 基本分把对方 1 只表侧表示怪兽变成里侧守备表示，1 回合 1 次，基本分不够、对方只有里侧表示的怪兽时不行；
把自己除外特殊召唤手卡 5 星以上的「星际仙踪」怪兽，手卡只有 3 星的飞猴队时不能发动；飞猴队可以特殊召唤格琳德尔。结果是（双方的基本分、双方怪兽的攻击力，自己的怪兽、对方的怪兽、自己的手卡、墓地） -/
theorem puzzle779_kozmo_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp],
        [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)));
    let k := kozmoGoodwitch.toMonster; let w := blueEyesWhiteDragon.toMonster; let p := [Action.pass, .pass];
    let s := fun (lp : Nat) (h : List Card) (m o : List Monster) => State.setup { lp := lp, hand := h, monsters := m }
      { monsters := o };
    let i := [Action.ignite 0 [] (some (.monster .opp 0)), .pass, .pass];
    [see (s 8000 [] [k] [w]) i, see (s 400 [] [k] [w]) i, see (s 8000 [] [k] [axeRaider.toMonster .faceDown]) i,
      see (s 8000 [] [k] [w, w]) (i ++ [.ignite 0 [] (some (.monster .opp 1))]),
      see (s 8000 [kozmoSoartroopers] [k] [w]) [.quick 0 none [0]],
      see (s 8000 [kozmoGoodwitch] [kozmoSoartroopers.toMonster] [w])
        ([.quick 0 none [0]] ++ p ++ [.choose (some (.hand 0 false))] ++ i)] =
    [some ([[7500, 8000], [1800], [3000]], [["星际仙踪-格琳德尔"], ["青眼白龙"], [], []]), none, none, none, none,
      some ([[7500, 8000], [1800], [3000]], [["星际仙踪-格琳德尔"], ["青眼白龙"], [], []])] := by decide +kernel

/-- 无底的落穴：对方召唤的怪兽变成里侧守备表示，这回合不能反转召唤，但是可以用太阳之书翻开；沙尘防护罩 -尘埃之力-：对方攻击表示的怪兽全部变成里侧守备表示，守备表示的、连接怪兽不变，变成里侧的怪兽到主要阶段 2 也不能反转召唤 -/
theorem puzzle779_trap_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let f := floodgateTrapHole.toSet; let q := quakingMirrorForce.toSet; let x := axeRaider.toMonster;
    let p := [Action.pass, .pass];
    let s := fun (h : List Card) (m o : List Monster) (t : SetCard) => State.setup { hand := h, monsters := m }
      { monsters := o, spellTraps := [t] };
    let a := [Action.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass];
    let n := [Action.summon 0 [], .pass, .activateSet 0 none, .pass, .pass];
    [see (s [battleOx] [x] [] f) n, see (s [battleOx, bookOfTaiyou] [x] [] f) (n ++ [.changePosition 1]),
      see (s [battleOx, bookOfTaiyou] [x] [] f) (n ++ [.activate 0 (some (.monster .mine 1))] ++ p),
      see (s [] [x, battleOx.toMonster, battleOx.toMonster .defense, trafficGhost.toMonster] [] q) a,
      see (s [] [x] [] q) (a ++ [.toMain2, .changePosition 0]),
      see (s [raigeki] [x] [x] f) ([.activate 0 none, .activateSet 0 none])] =
    [some ([["巨斧袭击者", "牛头人"], [], [], []], [[.attack, .faceDown], []]), none, some ([["巨斧袭击者", "牛头人"], [], [],
      ["太阳之书"]], [[.attack, .attack], []]), some ([["巨斧袭击者", "牛头人", "牛头人", "流量幽灵"], [], [], []], [[.faceDown,
      .faceDown, .defense, .attack], []]), none, none] := by decide +kernel

/-! ## 残局 780：成金忍者

自己手卡有雷破（陷阱卡），场上有成金忍者（攻 500；1 回合 1 次，把手卡 1 张陷阱卡送去墓地，从卡组把 1 只 4 星以下的「忍者」怪兽表侧守备表示或者里侧守备表示特殊召唤），卡组有黄衣忍者和白衣忍者（都是 4 星战士族），
额外卡组有机甲忍者 刃心（攻 2200；4 星战士族怪兽 2 只；取除 1 个超量素材，自己 1 只「忍者」怪兽这个回合可以作 2 次攻击）；对手场上有巨斧袭击者（攻 1700），基本分 2700。

黄衣忍者要表侧守备表示特殊召唤，才能马上超量召唤刃心，攻击 2 次：500 + 2200。 -/

def puzzle780 (lp : Nat) : State :=
  State.setup
    { hand := [raigekiBreak], monsters := [upstartGoldenNinja.toMonster],
      deck := [yellowNinja, whiteNinja], extra := [bladeArmorNinja] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle780_line :
    (puzzle780 2700).isLethal [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false)),
      .extraSummon 0 [0, 1] false, .pass, .pass, .ignite 0 [0] (some (.monster .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle780_wins : (puzzle780 2700).Wins := by win_search

theorem puzzle780_lp2701 : ¬ (puzzle780 2701).Wins := by no_win_search

/-- 「鬼计」怪兽：自己场上没有「鬼计」怪兽时不能表侧表示召唤，可以盖放，里侧表示的不算；1 回合 1 次把自己变成里侧守备表示；鬼计雪人：反转时让 1 只「鬼计」怪兽这回合不会被战斗·效果破坏；
鬼计亡灵：自己的「鬼计」怪兽被对方怪兽的攻击破坏时，从手卡里侧守备表示特殊召唤，再抽 1 张；自己攻击时被破坏、被自己的黑洞破坏都不行 -/
theorem puzzle780_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let g := ghostrickSpecter; let q := ghostrickStein; let y := ghostrickYeti; let x := axeRaider;
    let p := [Action.pass, .pass];
    let s := fun (h : List Card) (m o : List Monster) (t : List SetCard) => State.setup
      { hand := h, monsters := m, deck := [hinotama, haniwa] } { monsters := o, spellTraps := t };
    let d := fun (c : Card) => c.toMonster .faceDown; let w := summonedSkull.toMonster;
    [see (s [q] [] [w] []) [.summon 0 []], see (s [q] [] [w] []) [.set 0 []],
      see (s [q] [g.toMonster] [w] []) ([.summon 0 []] ++ p),
      see (s [q] [d g] [w] []) [.summon 0 []], see (s [] [q.toMonster] [w] []) ([.ignite 0 [] none] ++ p),
      see (s [] [d y, q.toMonster] [w] [])
        ([.changePosition 0, .trigger 0 (some (.monster .mine 1))] ++ p ++ [.toBattle] ++ p ++ [.attack 1 (some 0)]
          ++ p ++ p),
      see (s [g] [q.toMonster] [w] [compulsoryEvacuationDevice.toSet, raigekiBreak.toSet])
        ([.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p ++ [.trigger 0 none]),
      see (s [darkHole, g] [q.toMonster] [w] []) ([.activate 0 none] ++ p ++ [.trigger 0 none]),
      see (State.setup
        { monsters := [w, x.toMonster] } { hand := [g], monsters := [q.toMonster], deck := [haniwa, hinotama] })
        ([.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p ++ [.trigger 0 none] ++ p)] =
    [none, some ([["鬼计科学怪人"], ["恶魔召唤"], [], []], [[.faceDown], [.attack]]), some ([["鬼计亡灵", "鬼计科学怪人"], ["恶魔召唤"],
      [], []], [[.attack, .attack], [.attack]]), none, some ([["鬼计科学怪人"], ["恶魔召唤"], [], []], [[.faceDown],
      [.attack]]), some ([["鬼计雪人", "鬼计科学怪人"], ["恶魔召唤"], [], []], [[.attack, .attack], [.attack]]), none, none,
      some ([["恶魔召唤", "巨斧袭击者"], ["鬼计亡灵"], [], []], [[.attack, .attack], [.faceDown]])] := by decide +kernel

/-- 雀姐妹：反转时抽 1 张再丢弃 1 张手卡（刚抽到的也可以）；齿轮齿轮铠甲人：反转时检索别的「齿轮齿轮」怪兽；魔轰神兽 珀伽拉索斯：反转时把手卡 1 只「魔轰神」怪兽给对方看，把卡组 1 只「魔轰神」怪兽送去墓地；
从手卡丢弃时把自己里侧守备表示特殊召唤，可以当作上级召唤的祭品，当作雷破的代价丢弃时错过时点 -/
theorem puzzle780_flip_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map (·.map (·.name)),
        [t.me, t.opp].map (·.monsters.map (·.pos)));
    let s := fun (h : List Card) (c : Card) => State.setup
      { hand := h, monsters := [c.toMonster .faceDown],
        deck := [hinotama, geargiano, fabledLurrie, haniwa] }
      { monsters := [axeRaider.toMonster] };
    let p := [Action.pass, .pass];
    let t := fun (l : List Nat) => [Action.changePosition 0, .trigger 0 none l, .pass, .pass];
    let m := mahjongMuniaMaidens; let g := geargiarmor; let f := theFabledPeggulsus;
    let c := fun i => [Action.choose (some (.deck i false))];
    [see (s [skullServant] m) (t [] ++ [.choose (some (.discard [0]))]),
      see (s [] m) (t [] ++ [.choose (some (.discard [0]))]),
      see (s [] m) (t [] ++ [.choose (some (.discard [0])), .ignite 0 [] none] ++ p),
      see (s [] g) (t [] ++ c 1), see (s [] g) (t [] ++ c 1 ++ [.ignite 0 [] none] ++ p ++ [.changePosition 0]),
      see (s [fabledKushano] f) (t [2] ++ c 2), see (s [skullServant] f) (t [2]),
      see (State.setup { hand := [f], spellTraps := [raigekiBreak.toSet] } { monsters := [axeRaider.toMonster] })
        ([.activateSet 0 (some (.monster .opp 0)) [0]] ++ p ++ [.trigger 0 none] ++ p),
      see (s [f, summonedSkull] m) (t [] ++ [.choose (some (.discard [0])), .trigger 0 none] ++ p),
      see (s [f, summonedSkull] m) (t [] ++ [.choose (some (.discard [0])), .trigger 0 none] ++ p ++ [.summon 0 [1]]
        ++ p)] =
    [some ([["雀姐妹"], ["巨斧袭击者"], ["火球"], ["白骨"]], [[.attack], [.attack]]), some ([["雀姐妹"], ["巨斧袭击者"], [],
      ["火球"]], [[.attack], [.attack]]), some ([["雀姐妹"], ["巨斧袭击者"], [], ["火球"]], [[.faceDown], [.attack]]),
      some ([["齿轮齿轮铠甲人"], ["巨斧袭击者"], ["齿轮齿轮人"], []], [[.attack], [.attack]]), none, some ([["魔轰神兽 珀伽拉索斯"],
      ["巨斧袭击者"], ["魔轰神 库沙诺"], ["魔轰神 路里"]], [[.attack], [.attack]]), none, none, some ([["雀姐妹", "魔轰神兽 珀伽拉索斯"],
      ["巨斧袭击者"], ["恶魔召唤", "火球"], []], [[.attack, .faceDown], [.attack]]), some ([["雀姐妹", "恶魔召唤"], ["巨斧袭击者"],
      ["火球"], ["魔轰神兽 珀伽拉索斯"]], [[.attack, .attack], [.attack]])] := by decide +kernel

/-! ## 残局 781：迅雷之骑士 盖亚龙骑士

自己场上有手甲射手（6 阶，攻 2400，有 1 个超量素材；取除 1 个超量素材，破坏对方 1 只怪兽）和巨斧袭击者（攻 1700），额外卡组有迅雷之骑士 盖亚龙骑士
（攻 2600；可以在自己场上 5 阶或 6 阶的超量怪兽上面重叠来超量召唤；攻击守备表示怪兽时有贯穿伤害）；对手场上有青眼白龙（攻 3000）和守备表示的猎龙（守 100），基本分 4200。

手甲射手先用效果破坏青眼白龙，再重叠成盖亚龙骑士，贯穿猎龙：2500 + 1700。 -/

def puzzle781 (lp : Nat) : State :=
  State.setup
    { monsters := [{ gauntletLauncher.toMonster with xyzMats := [(hyo, false)] }, axeRaider.toMonster],
      extra := [gaiaDragonTheThunderCharger] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, hunterDragon.toMonster .defense] }

theorem puzzle781_line :
    (puzzle781 4200).isLethal [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .extraSummon 0 [0] false,
      .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle781_wins : (puzzle781 4200).Wins := by win_search

theorem puzzle781_lp4201 : ¬ (puzzle781 4201).Wins := by no_win_search

/-- 迅雷之骑士 盖亚龙骑士：在 5 阶、6 阶的超量怪兽上面重叠来超量召唤，那只怪兽和它的超量素材都变成这张卡的素材，没有素材的也可以；7 阶、4 阶的、不是超量怪兽的、里侧表示的不行；
平常用 2 只 7 星怪兽超量召唤也可以；攻击守备表示怪兽时有贯穿伤害；怪兽区域满了也可以（素材先离开）。
结果是（自己的怪兽、那些怪兽的超量素材、对方的怪兽、自己的手卡、墓地，双方的基本分、双方怪兽的攻击力），下面各条一样 -/
theorem puzzle781_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let g := gaiaDragonTheThunderCharger; let x := axeRaider; let y := hyo; let w := mysticalElf.toMonster .defense;
    let s := fun (a : List Monster) => State.setup { monsters := a, extra := [g] } { monsters := [w] };
    let o := Action.extraSummon 0 [0] false .main; let p := [Action.pass, .pass];
    [see (s [m photonStrikeBounzer [x, y]]) [o], see (s [m number94Crystalzero []]) [o],
      see (s [m number11BigEye [x, y]]) [o], see (s [m tornadoDragon [x, y]]) [o],
      see (s [cyberTechAlligator.toMonster]) [o],
      see (s [{ m photonStrikeBounzer [x, y] with pos := .faceDown }]) [o],
      see (s [photonWyvern.toMonster, elementalHEROBladedge.toMonster]) [.extraSummon 0 [0, 1] false .main],
      see (s [m photonStrikeBounzer [x, y]]) ([o] ++ p ++ [.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p),
      see (s [m photonStrikeBounzer [x], hyo.toMonster, hyo.toMonster, hyo.toMonster, hyo.toMonster]) [o]] =
    [some ([["迅雷之骑士 盖亚龙骑士"], ["巨斧袭击者", "冰", "光子飞奔保镖"], ["圣精灵"], [], []], [[8000, 8000], [2600], [800]]),
      some ([["迅雷之骑士 盖亚龙骑士"], ["No.94 极冰姬 晶零"], ["圣精灵"], [], []], [[8000, 8000], [2600], [800]]), none, none,
      none, none, some ([["迅雷之骑士 盖亚龙骑士"], ["光子翼龙", "元素英雄 金刃侠"], ["圣精灵"], [], []], [[8000, 8000], [2600],
      [800]]), some ([["迅雷之骑士 盖亚龙骑士"], ["巨斧袭击者", "冰", "光子飞奔保镖"], [], [], []], [[8000, 7400], [2600], []]),
      some ([["冰", "冰", "冰", "冰", "迅雷之骑士 盖亚龙骑士"], ["巨斧袭击者", "光子飞奔保镖"], ["圣精灵"], [], []], [[8000, 8000], [800,
      800, 800, 800, 2600], [800]])] := by decide +kernel

/-- 十二兽 兔铳（密码 4367330）的替身：十二兽 牛犄、十二兽 龙枪叠放在它上面。

导入不了（作为兽战士族超量怪兽的素材时给那只怪兽效果），这里只写卡名和数值。 -/
def zoodiacBunnyblast : Card :=
  { name := "十二兽 兔铳",
    kind := .monster { level := 4, atk := 800, dfn := 800, race := .beastWarrior, attr := .earth },
    series := ["Zoodiac"] }

/-! ## 残局 782：十二兽 牛犄、十二兽 龙枪

自己场上有十二兽 牛犄（超量素材是攻击力 800 的十二兽 兔铳；攻击力上升作为超量素材的「十二兽」怪兽的攻击力，现在是 800）和巨斧袭击者（攻 1700），
额外卡组有十二兽 龙枪（可以在自己场上 1 只别的「十二兽」怪兽上面重叠来超量召唤，攻击力的算法一样；取除 1 个超量素材，破坏场上 1 张表侧表示的卡）；对手场上有青眼白龙（攻 3000），基本分 2500。

牛犄上面重叠龙枪，取除牛犄来破坏青眼白龙，兔铳要留着：800 + 1700。 -/

def puzzle782 (lp : Nat) : State :=
  State.setup
    { monsters := [{ zoodiacBroadbull.toMonster with xyzMats := [(zoodiacBunnyblast, false)] }, axeRaider.toMonster],
      extra := [zoodiacDrident] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle782_line :
    (puzzle782 2500).isLethal [.extraSummon 0 [0] false, .pass, .pass, .quick 1 (some (.monster .opp 0)) [1],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle782_wins : (puzzle782 2500).Wins := by win_search

theorem puzzle782_lp2501 : ¬ (puzzle782 2501).Wins := by no_win_search

/-- 十二兽 牛犄、十二兽 龙枪：在卡名不同的「十二兽」怪兽上面重叠来超量召唤，按卡名 1 回合各 1 次（牛犄 → 龙枪可以，再重叠第二只牛犄不行），同名的、别的怪兽不行；
攻击力上升作为素材的「十二兽」怪兽的攻击力，攻击力是「?」的不算；牛犄取除 1 个素材，检索兽战士族怪兽，战士族的不行 -/
theorem puzzle782_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let b := zoodiacBroadbull; let d := zoodiacDrident; let z := zoodiacBunnyblast; let w := blueEyesWhiteDragon;
    let s := fun (a : List Monster) (e : List Card) => State.setup
      { hand := [forbiddenChalice], monsters := a, extra := e, deck := [axeRaider, z, battleOx] }
      { monsters := [w.toMonster] };
    let o := fun i => [Action.extraSummon i [0] false .main]; let p := [Action.pass, .pass];
    [see (s [z.toMonster] [b, d]) (o 0), see (s [z.toMonster] [b, d]) (o 0 ++ p ++ o 0),
      see (s [z.toMonster] [b, d, b]) (o 0 ++ p ++ o 0 ++ p ++ o 0), see (s [m d [z]] [d]) (o 0),
      see (s [m d [z]] [b]) (o 0), see (s [axeRaider.toMonster] [b]) (o 0),
      see (s [m b [axeRaider, z]] []) ([.ignite 0 [0] none] ++ p ++ [.choose (some (.deck 1 false))]),
      see (s [m b [axeRaider, z]] []) ([.ignite 0 [1] none] ++ p ++ [.choose (some (.deck 2 false))]),
      see (s [m b [axeRaider, z]] []) ([.ignite 0 [0] none] ++ p ++ [.choose (some (.deck 0 false))])] =
    [some ([["十二兽 牛犄"], ["十二兽 兔铳"], ["青眼白龙"], ["禁忌的圣杯"], []], [[8000, 8000], [800], [3000]]),
      some ([["十二兽 龙枪"], ["十二兽 兔铳", "十二兽 牛犄"], ["青眼白龙"], ["禁忌的圣杯"], []], [[8000, 8000], [800], [3000]]), none,
      none, some ([["十二兽 牛犄"], ["十二兽 兔铳", "十二兽 龙枪"], ["青眼白龙"], ["禁忌的圣杯"], []], [[8000, 8000], [800], [3000]]),
      none, some ([["十二兽 牛犄"], ["十二兽 兔铳"], ["青眼白龙"], ["禁忌的圣杯", "十二兽 兔铳"], ["巨斧袭击者"]], [[8000, 8000], [800],
      [3000]]), some ([["十二兽 牛犄"], ["巨斧袭击者"], ["青眼白龙"], ["禁忌的圣杯", "牛头人"], ["十二兽 兔铳"]], [[8000, 8000], [0],
      [3000]]), none] := by decide +kernel

/-- 十二兽 龙枪：取除 1 个素材，破坏场上 1 张表侧表示的卡，自己也可以，里侧表示的不行，1 回合 1 次；取除的是十二兽 兔铳的话攻击力变成 0；效果被禁忌的圣杯无效的话不上升，只有圣杯的 400 -/
theorem puzzle782_drident_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let b := zoodiacBroadbull; let d := zoodiacDrident; let z := zoodiacBunnyblast; let w := blueEyesWhiteDragon;
    let s := fun (h : List Card) (a : List Monster) => State.setup { hand := h, monsters := a }
      { monsters := [w.toMonster, axeRaider.toMonster .faceDown] };
    let q := fun i j => [Action.quick 0 (some (.monster .opp i)) [j]]; let p := [Action.pass, .pass];
    [see (s [] [m d [z, b]]) (q 0 0 ++ p), see (s [] [m d [z, b]]) (q 0 1 ++ p), see (s [] [m d [z, b]]) (q 1 0),
      see (s [] [m d []]) (q 0 0), see (s [] [m d [z, z, b]]) (q 0 0 ++ p ++ q 0 0),
      see (s [forbiddenChalice] [m d [z, z]]) ([.activate 0 (some (.monster .mine 0))] ++ p),
      see (s [] [m d [z, b]]) ([.quick 0 (some (.monster .mine 0)) [0]] ++ p)] =
    [some ([["十二兽 龙枪"], ["十二兽 牛犄"], ["巨斧袭击者"], [], ["十二兽 兔铳"]], [[8000, 8000], [0], [1700]]), some ([["十二兽 龙枪"],
      ["十二兽 兔铳"], ["巨斧袭击者"], [], ["十二兽 牛犄"]], [[8000, 8000], [800], [1700]]), none, none, none,
      some ([["十二兽 龙枪"], ["十二兽 兔铳", "十二兽 兔铳"], ["青眼白龙", "巨斧袭击者"], [], ["禁忌的圣杯"]], [[8000, 8000], [400], [3000,
      1700]]), some ([[], [], ["青眼白龙", "巨斧袭击者"], [], ["十二兽 兔铳", "十二兽 龙枪", "十二兽 牛犄"]], [[8000, 8000], [], [3000,
      1700]])] := by decide +kernel

/-! ## 残局 783：发条机甲 发条大师

自己场上有巨斧袭击者（攻 1700）、牛头人（攻 1700）和已经表侧表示的食人虫（攻 450；反转时破坏场上 1 只怪兽），额外卡组有发条机甲 发条大师
（攻 1900，每有 1 个超量素材上升 300；取除 1 个超量素材，把自己场上 1 只表侧表示怪兽变成里侧守备表示）；对手场上有青眼白龙（攻 3000），基本分 2650。

食人虫变成里侧以后再反转召唤，破坏青眼白龙；发条大师剩 1 个超量素材：2200 + 450。 -/

def puzzle783 (lp : Nat) : State :=
  State.setup
    { monsters := [axeRaider.toMonster, battleOx.toMonster, manEaterBug.toMonster], extra := [windUpZenmaister] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle783_line :
    (puzzle783 2650).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass,
      .ignite 1 [0] (some (.monster .mine 0)), .pass, .pass, .changePosition 0,
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle783_wins : (puzzle783 2650).Wins := by win_search

theorem puzzle783_lp2651 : ¬ (puzzle783 2651).Wins := by no_win_search

/-- 发条机甲 发条大师：每有 1 个超量素材攻击力上升 300，取除以后少 300；1 回合 1 次把自己场上 1 只表侧表示怪兽变成里侧守备表示，自己也可以，里侧表示的、没有素材时不行；
效果被禁忌的圣杯无效的话素材不再加攻击力（1900 + 400） -/
theorem puzzle783_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let k := windUpZenmaister; let x := axeRaider; let y := battleOx; let w := blueEyesWhiteDragon;
    let s := fun (a : List Monster) => State.setup { hand := [forbiddenChalice], monsters := a, extra := [k] }
      { monsters := [w.toMonster] };
    let i := fun j t => Action.ignite 0 [j] (some (.monster .mine t)); let p := [Action.pass, .pass];
    [see (s [x.toMonster, y.toMonster]) [.extraSummon 0 [0, 1] false .main],
      see (s [m k [x, y], y.toMonster]) ([i 0 1] ++ p),
      see (s [m k [x, y], x.toMonster]) ([i 0 1] ++ p ++ [i 0 0]), see (s [m k [], y.toMonster]) [i 0 1],
      see (s [m k [x, y], y.toMonster .faceDown]) [i 0 1], see (s [m k [x, y]]) ([i 1 0] ++ p),
      see (s [m k [x, y]]) ([.activate 0 (some (.monster .mine 0))] ++ p),
      see (s [m k [x, y], m k [y]]) ([i 0 1] ++ p)] =
    [some ([["发条机甲 发条大师"], ["巨斧袭击者", "牛头人"], ["青眼白龙"], ["禁忌的圣杯"], []], [[8000, 8000], [2500], [3000]]),
      some ([["发条机甲 发条大师", "牛头人"], ["牛头人"], ["青眼白龙"], ["禁忌的圣杯"], ["巨斧袭击者"]], [[8000, 8000], [2200, 1700],
      [3000]]), none, none, none, some ([["发条机甲 发条大师"], ["巨斧袭击者"], ["青眼白龙"], ["禁忌的圣杯"], ["牛头人"]], [[8000, 8000],
      [1900], [3000]]), some ([["发条机甲 发条大师"], ["巨斧袭击者", "牛头人"], ["青眼白龙"], [], ["禁忌的圣杯"]], [[8000, 8000], [2300],
      [3000]]), some ([["发条机甲 发条大师", "发条机甲 发条大师"], ["牛头人", "牛头人"], ["青眼白龙"], ["禁忌的圣杯"], ["巨斧袭击者"]], [[8000,
      8000], [2200, 1900], [3000]])] := by decide +kernel

/-- 急袭猛禽-烈焰猎鹰（密码 45533023）的替身：升阶魔法-急袭之力、升阶魔法-跳越之力从额外卡组特殊召唤它。

导入不了（有超量素材时可以直接攻击，把特殊召唤的怪兽全部破坏、按数量给与伤害），这里只写卡名、数值和素材。 -/
def raidraptorBlazeFalcon : Card :=
  { name := "急袭猛禽-烈焰猎鹰",
    kind := .monster
      { level := 0, atk := 1000, dfn := 2000, race := .wingedBeast, attr := .dark,
        extra := some (.xyz 5 5 3 false { races := [.wingedBeast] }) },
    series := ["Raidraptor"] }

/-! ## 残局 784：袭击队骑士

自己场上有袭击队骑士（4 阶，攻 2000，有 2 个超量素材；取除 1 个超量素材，在自己上面重叠来超量召唤高 1 阶或者低 1 阶的「急袭猛禽」等怪兽）和恶魔士兵（攻 1900），
额外卡组有急袭猛禽-恶魔雕（3 阶，攻 1000；取除 1 个超量素材，给与对方它 1 只特殊召唤的怪兽的原本攻击力数值的伤害）；对手场上有特殊召唤的青眼白龙（攻 3000）和巨斧袭击者（攻 1700），基本分 3300。

袭击队骑士先攻击巨斧袭击者，到主要阶段 2 再变成恶魔雕：300 + 3000。 -/

def puzzle784 (lp : Nat) : State :=
  State.setup
    { monsters := [{ raidersKnight.toMonster with xyzMats := [(archfiendSoldier, false), (opticlops, false)] },
        archfiendSoldier.toMonster],
      extra := [raidraptorFiendEagle] }
    { lp, monsters := [{ blueEyesWhiteDragon.toMonster with sp := some .grave }, axeRaider.toMonster] }

theorem puzzle784_line :
    (puzzle784 3300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass,
      .toMain2, .ignite 0 [0] none, .pass, .pass, .choose (some (.fusion 0 [] [] false .main)),
      .ignite 1 [0] (some (.monster .opp 0)), .pass, .pass] = true := by decide +kernel

theorem puzzle784_wins : (puzzle784 3300).Wins := by win_search

theorem puzzle784_lp3301 : ¬ (puzzle784 3301).Wins := by no_win_search

/-- 袭击队骑士：取除 1 个素材，在自己上面重叠来超量召唤高 1 阶或者低 1 阶的「幻影骑士团」「急袭猛禽」「超量龙」怪兽，剩下的素材和这张卡都变成素材，新的怪兽马上能用效果；
同阶的、阶级差得多的、没有素材时不行，按卡名 1 回合 1 次；连锁强制脱出装置让这张卡回到额外卡组的话什么也不特殊召唤 -/
theorem puzzle784_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let r := raidersKnight; let x := archfiendSoldier; let y := opticlops; let w := blueEyesWhiteDragon;
    let v := raidraptorFiendEagle;
    let s := fun (a : List Monster) (e : List Card) => State.setup { monsters := a, extra := e }
      { monsters := [{ w.toMonster with sp := some .grave }], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let i := fun j => Action.ignite 0 [j] none; let p := [Action.pass, .pass];
    let c := fun i => [Action.choose (some (.fusion i [] [] false .main))];
    [see (s [x.toMonster, y.toMonster] [r]) [.extraSummon 0 [0, 1] false .main],
      see (s [m r [x, y]] [v]) ([i 0] ++ p ++ c 0),
      see (s [m r [x, y]] [v]) ([i 0] ++ p ++ c 0 ++ [.ignite 0 [0] (some (.monster .opp 0))] ++ p),
      see (s [m r [x, y]] [raidraptorRiseFalcon]) [i 0], see (s [m r [x, y]] [thunderEndDragon]) [i 0],
      see (s [m r []] [v]) [i 0], see (s [m r [x], m r [y]] [v, v]) ([i 0] ++ p ++ c 0 ++ [.ignite 0 [0] none]),
      see (s [m r [x, y]] [v, raidraptorBlazeFalcon]) ([i 0] ++ p ++ c 1),
      see (s [m r [x, y]] [v]) [i 0, .activateSet 0 (some (.monster .mine 0)), .pass, .pass]] =
    [some ([["袭击队骑士"], ["恶魔士兵", "红色独眼巨人"], ["青眼白龙"], [], []], [[8000, 8000], [2000], [3000]]),
      some ([["急袭猛禽-恶魔雕"], ["红色独眼巨人", "袭击队骑士"], ["青眼白龙"], [], ["恶魔士兵"]], [[8000, 8000], [1000], [3000]]),
      some ([["急袭猛禽-恶魔雕"], ["袭击队骑士"], ["青眼白龙"], [], ["恶魔士兵", "红色独眼巨人"]], [[8000, 5000], [1000], [3000]]),
      none, none, none, none, some ([["急袭猛禽-烈焰猎鹰"], ["红色独眼巨人", "袭击队骑士"], ["青眼白龙"], [], ["恶魔士兵"]], [[8000,
      8000], [1000], [3000]]), some ([[], [], ["青眼白龙"], [], ["恶魔士兵", "红色独眼巨人"]], [[8000, 8000], [],
      [3000]])] := by decide +kernel

/-! ## 残局 785：升阶魔法-急袭之力

自己手卡有升阶魔法-急袭之力（自己 1 只超量怪兽上面重叠高 1 阶的「急袭猛禽」怪兽），场上有急袭猛禽-恶魔雕（3 阶，攻 1000，有 1 个超量素材；取除 1 个超量素材，给与对方它 1 只特殊召唤的怪兽的原本攻击力数值的伤害）
和恶魔士兵（攻 1900），额外卡组有急袭猛禽-起翼猎鹰（4 阶，攻 100；取除 1 个超量素材，攻击力上升对方 1 只特殊召唤的怪兽的攻击力数值）
和袭击队骑士（4 阶，攻 2000）；对手场上有特殊召唤的青眼白龙（攻 3000），基本分 5000。

恶魔雕用完效果，自己变成起翼猎鹰的超量素材，起翼猎鹰再取除它：3000 + 100 + 1900。 -/

def puzzle785 (lp : Nat) : State :=
  State.setup
    { hand := [rankUpMagicRaidForce],
      monsters := [{ raidraptorFiendEagle.toMonster with xyzMats := [(raidraptorHeelEagle, false)] },
        archfiendSoldier.toMonster],
      extra := [raidraptorRiseFalcon, raidersKnight] }
    { lp, monsters := [{ blueEyesWhiteDragon.toMonster with sp := some .grave }] }

theorem puzzle785_line :
    (puzzle785 5000).isLethal [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .choose (some (.fusion 0 [] [] false .main)),
      .ignite 1 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle785_wins : (puzzle785 5000).Wins := by win_search

theorem puzzle785_lp5001 : ¬ (puzzle785 5001).Wins := by no_win_search

/-- 升阶魔法-急袭之力：自己 1 只超量怪兽（不用是「急袭猛禽」）上面重叠高 1 阶的「急袭猛禽」怪兽，袭击队骑士也当作「急袭猛禽」；升阶魔法-跳越之力：只能是「急袭猛禽」怪兽，高 2 阶；
阶级不对的不能选，没有能特殊召唤的怪兽时不能发动 -/
theorem puzzle785_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let f := rankUpMagicRaidForce; let k := rankUpMagicSkipForce; let v := raidraptorFiendEagle;
    let x := raidraptorHeelEagle;
    let b := raidraptorBlazeFalcon; let r := raidersKnight; let g := raidraptorRiseFalcon;
    let s := fun (c : Card) (a : List Monster) (e : List Card) => State.setup
      { hand := [c], monsters := a, extra := e }
      { monsters := [axeRaider.toMonster] };
    let u := fun i => [Action.activate 0 (some (.monster .mine i))]; let p := [Action.pass, .pass];
    let c := fun i => p ++ [Action.choose (some (.fusion i [] [] false .main))];
    [see (s f [m v [x, x]] [g, r, b]) (u 0 ++ c 0), see (s f [m v [x, x]] [g, r, b]) (u 0 ++ c 1),
      see (s f [m v [x, x]] [g, r, b]) (u 0 ++ c 2), see (s f [m mXSaberInvoker [x]] [r]) (u 0 ++ c 0),
      see (s f [m v [x, x]] [b]) (u 0), see (s f [m r [x, x]] [b]) (u 0 ++ c 0),
      see (s k [m v [x, x]] [g, b]) (u 0 ++ c 1),
      see (s k [m v [x, x]] [g]) (u 0), see (s k [m mXSaberInvoker [x]] [b]) (u 0),
      see (s f [x.toMonster] [r]) (u 0)] =
    [some ([["急袭猛禽-起翼猎鹰"], ["急袭猛禽-反派雕", "急袭猛禽-反派雕", "急袭猛禽-恶魔雕"], ["巨斧袭击者"], [], ["升阶魔法-急袭之力"]], [[8000, 8000],
      [100], [1700]]), some ([["袭击队骑士"], ["急袭猛禽-反派雕", "急袭猛禽-反派雕", "急袭猛禽-恶魔雕"], ["巨斧袭击者"], [], ["升阶魔法-急袭之力"]],
      [[8000, 8000], [2000], [1700]]), none, some ([["袭击队骑士"], ["急袭猛禽-反派雕", "失X-剑士 招来者"], ["巨斧袭击者"], [],
      ["升阶魔法-急袭之力"]], [[8000, 8000], [2000], [1700]]), none, some ([["急袭猛禽-烈焰猎鹰"], ["急袭猛禽-反派雕", "急袭猛禽-反派雕",
      "袭击队骑士"], ["巨斧袭击者"], [], ["升阶魔法-急袭之力"]], [[8000, 8000], [1000], [1700]]), some ([["急袭猛禽-烈焰猎鹰"],
      ["急袭猛禽-反派雕", "急袭猛禽-反派雕", "急袭猛禽-恶魔雕"], ["巨斧袭击者"], [], ["升阶魔法-跳越之力"]], [[8000, 8000], [1000], [1700]]),
      none, none, none] := by decide +kernel

/-- 墓地的升阶魔法-急袭之力：把自己和手卡 1 张「急袭猛禽」卡除外，回收同名以外的 1 张「升阶魔法」魔法卡，别的卡不能当代价，死者苏生不能选；
墓地的升阶魔法-跳越之力：把自己和墓地 1 只「急袭猛禽」怪兽除外，特殊召唤墓地 1 只「急袭猛禽」超量怪兽，没有对象时、除外的不是「急袭猛禽」怪兽时不行 -/
theorem puzzle785_grave_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let f := rankUpMagicRaidForce; let k := rankUpMagicSkipForce;
    let v := { raidraptorFiendEagle with proper := true };
    let x := raidraptorHeelEagle; let a := rankUpMagicAstralForce;
    let s := fun (h g : List Card) => State.setup { hand := h, grave := g } { monsters := [axeRaider.toMonster] };
    let u := fun i j l => [Action.activateGrave i (some (.grave .mine j)) l]; let p := [Action.pass, .pass];
    [see (s [x] [f, k]) (u 0 0 [0] ++ p), see (s [x] [f, f]) (u 0 0 [0]), see (s [axeRaider] [f, k]) (u 0 0 [0]),
      see (s [x] [f, a, monsterReborn]) (u 0 0 [0] ++ p), see (s [x] [f, a, monsterReborn]) (u 0 1 [0]),
      see (s [] [k, x, v]) (u 0 0 [0] ++ p), see (s [] [k, x]) (u 0 0 [0]),
      see (s [] [k, axeRaider, v]) (u 0 1 [0])] =
    [some ([[], [], ["巨斧袭击者"], ["升阶魔法-跳越之力"], []], [[8000, 8000], [], [1700]]), none, none, some ([[], [],
      ["巨斧袭击者"], ["升阶魔法-星光之力"], ["死者苏生"]], [[8000, 8000], [], [1700]]), none, some ([["急袭猛禽-恶魔雕"], [],
      ["巨斧袭击者"], [], []], [[8000, 8000], [1000], [1700]]), none, none] := by decide +kernel

/-! ## 残局 786：升阶魔法-星光之力

自己手卡有升阶魔法-星光之力（自己阶级最高的 1 只超量怪兽上面重叠种族、属性相同、高 2 阶的怪兽），场上有英豪冠军 草薙剑王（4 阶，战士族·地属性，攻 2500，有 1 个超量素材）和巨斧袭击者（攻 1700），
额外卡组有手甲射手（6 阶，战士族·地属性，攻 2400；取除 1 个超量素材，破坏对方 1 只怪兽，没有「1 回合 1 次」）；对手场上有青眼白龙（攻 3000）和恶魔召唤（攻 2500），基本分 4100。

草薙剑王和它的超量素材都变成手甲射手的超量素材，正好破坏两只怪兽：2400 + 1700。 -/

def puzzle786 (lp : Nat) : State :=
  State.setup
    { hand := [rankUpMagicAstralForce],
      monsters := [{ heroicChampionKusanagi.toMonster with xyzMats := [(axeRaider, false)] }, axeRaider.toMonster],
      extra := [gauntletLauncher] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster] }

theorem puzzle786_line :
    (puzzle786 4100).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main)), .ignite 1 [0] (some (.monster .opp 0)), .pass, .pass,
      .ignite 1 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle786_wins : (puzzle786 4100).Wins := by win_search

theorem puzzle786_lp4101 : ¬ (puzzle786 4101).Wins := by no_win_search

/-- 创造之圣刻印：自己 1 只龙族超量怪兽上面重叠卡名不同的「圣刻」超量怪兽，阶级不用管；同名的、不是龙族的、额外卡组只有别的龙族怪兽时不行；
把墓地的这张卡除外，守备表示特殊召唤墓地 1 只「圣刻」怪兽，和卡的发动合起来 1 回合 1 次；黑魔术师、不能用别的方法特殊召唤的圣刻龙-塞特龙不能选 -/
theorem puzzle786_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let k := hieraticSealOfCreation; let h := hieraticSkyDragonOverlordOfHeliopolis; let x := axeRaider;
    let y := battleOx;
    let z := hieraticSealOfTheDragonKing; let q := fun i => Action.activateGrave 0 (some (.grave .mine i));
    let s := fun (a : List Monster) (e : List Card) => State.setup
      { hand := [k], monsters := a, extra := e, grave := [z] } { monsters := [x.toMonster] };
    let u := fun i => [Action.activate 0 (some (.monster .mine i))]; let p := [Action.pass, .pass];
    let c := fun i => p ++ [Action.choose (some (.fusion i [] [] false .main))];
    [see (s [m evolzarDolkka [x, y]] [h]) (u 0 ++ c 0), see (s [m h [x, y]] [h]) (u 0),
      see (s [m tornadoDragon [x]] [h]) (u 0),
      see (s [m evolzarDolkka [x, y]] [thunderEndDragon]) (u 0),
      see (s [m evolzarDolkka [x, y]] [h]) (u 0 ++ c 0 ++ [.activateGrave 1 (some (.grave .mine 0))]),
      see (State.setup { grave := [k, z, darkMagician, hieraticDragonOfSutekh] } {}) (q 0 :: p),
      see (State.setup { grave := [k, z, darkMagician, hieraticDragonOfSutekh] } {}) [q 1],
      see (State.setup { grave := [k, z, darkMagician, hieraticDragonOfSutekh] } {}) [q 2]] =
    [some ([["圣刻天龙-九神龙"], ["巨斧袭击者", "牛头人", "进化帝·蛙颌翼龙"], ["巨斧袭击者"], [], ["龙王之圣刻印", "创造之圣刻印"]], [[8000, 8000],
      [3000], [1700]]), none, none, none, none, some ([["龙王之圣刻印"], [], [], [], ["黑魔术师", "圣刻龙-塞特龙"]], [[8000,
      8000], [0], []]), none, none] := by decide +kernel

/-- 升阶魔法-星光之力：选自己阶级最高的超量怪兽（一样高的话随便选），上面重叠种族、属性相同、高 2 阶的怪兽；属性不同的、不是阶级最高的不行 -/
theorem puzzle786_astral_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let k := rankUpMagicAstralForce; let e := heroicChampionExcalibur; let g := photonStrikeBounzer;
    let x := axeRaider;
    let s := fun (a : List Monster) (e : List Card) => State.setup { hand := [k], monsters := a, extra := e }
      { monsters := [x.toMonster] };
    let u := fun i => [Action.activate 0 (some (.monster .mine i))]; let p := [Action.pass, .pass];
    let c := fun i => p ++ [Action.choose (some (.fusion i [] [] false .main))];
    [see (s [m e [x, x]] [g, gauntletLauncher]) (u 0 ++ c 0), see (s [m e [x, x]] [gauntletLauncher]) (u 0),
      see (s [m e [x], m number12CrimsonShadowArmorNinja []] [g]) (u 0),
      see (s [m e [x], m tornadoDragon [x]] [g, noritoTheMoralLeader]) (u 0 ++ c 0),
      see (s [m e [x], m number104Masquerade [x]] [g, noritoTheMoralLeader]) (u 1 ++ c 1),
      see (s [m g [x]] [divineDragonKnightFelgrand]) (u 0 ++ c 0)] =
    [some ([["光子飞奔保镖"], ["巨斧袭击者", "巨斧袭击者", "英豪冠军 断钢剑王"], ["巨斧袭击者"], [], ["升阶魔法-星光之力"]], [[8000, 8000],
      [2700], [1700]]), none, none, some ([["龙卷龙", "光子飞奔保镖"], ["巨斧袭击者", "巨斧袭击者", "英豪冠军 断钢剑王"], ["巨斧袭击者"], [],
      ["升阶魔法-星光之力"]], [[8000, 8000], [2100, 2700], [1700]]), some ([["英豪冠军 断钢剑王", "风纪宫司 祝词"], ["巨斧袭击者",
      "巨斧袭击者", "No.104 假面魔蹈士 闪光"], ["巨斧袭击者"], [], ["升阶魔法-星光之力"]], [[8000, 8000], [2000, 2700], [1700]]),
      some ([["神龙骑士 闪耀"], ["巨斧袭击者", "光子飞奔保镖"], ["巨斧袭击者"], [], ["升阶魔法-星光之力"]], [[8000, 8000], [2800],
      [1700]])] := by decide +kernel

/-- 甲虫装机 艾可萨锹甲（密码 26211048）的替身：光虫信号从额外卡组特殊召唤它。

导入不了（把对方的怪兽当作装备卡给自己装备），这里只写卡名、数值和素材。 -/
def inzektorExaStag : Card :=
  { name := "甲虫装机 艾可萨锹甲",
    kind := .monster
      { level := 0, atk := 800, dfn := 800, race := .insect, attr := .dark,
        extra := some (.xyz 5 5 2 false { races := [.insect] }) },
    series := ["Inzektor"] }

/-- 圣骑士王 阿托利斯（密码 21223277）的替身：圣剑 断钢湖中剑在墓地发动时的对象。

导入不了（把墓地的「圣剑」装备魔法卡给自己装备），这里只写卡名、数值和素材。 -/
def artorigusKingOfTheNobleKnights : Card :=
  { name := "圣骑士王 阿托利斯",
    kind := .monster
      { level := 0, atk := 2000, dfn := 2000, race := .warrior, attr := .light,
        extra := some (.xyz 4 4 2 false { series := some "Noble Knight" }) },
    series := ["Noble Knight"] }

/-- 神圣骑士王 康尼厄斯（密码 78876707）的替身：圣剑 断钢湖中剑从额外卡组特殊召唤它。

导入不了（取除任意数量的超量素材，把那个数量的卡弹回手卡），这里只写卡名、数值和素材。 -/
def sacredNobleKnightOfKingCustennin : Card :=
  { name := "神圣骑士王 康尼厄斯",
    kind := .monster
      { level := 0, atk := 1500, dfn := 2500, race := .warrior, attr := .light,
        extra := some (.xyz 4 4 2 true { series := some "Noble Knight" }) },
    series := ["Noble Knight"] }

/-! ## 残局 787：永远的银河

自己场上有光子飞奔保镖（6 阶，攻 2700），盖放着永远的银河（自己场上有「光子」「银河」怪兽才能发动，1 只超量怪兽上面重叠高 4 阶的「光子」「银河」怪兽），
额外卡组有超次元机器人 银河破坏王（10 阶，攻 5000）；对手场上有巨斧袭击者（攻 1700），基本分 6000。

光子飞奔保镖先攻击，再在战斗阶段发动永远的银河，新的怪兽还能攻击：1000 + 5000。 -/

def puzzle787 (lp : Nat) : State :=
  State.setup
    { monsters := [{ photonStrikeBounzer.toMonster with xyzMats := [(hyo, false)] }],
      spellTraps := [eternalGalaxy.toSet], extra := [superdimensionalRobotGalaxyDestroyer] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle787_line :
    (puzzle787 6000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activateSet 0 (some (.monster .mine 0)) [], .pass, .pass, .choose (some (.fusion 0 [] [] false .main)),
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle787_wins : (puzzle787 6000).Wins := by win_search

theorem puzzle787_lp6001 : ¬ (puzzle787 6001).Wins := by no_win_search

/-- 永远的银河：自己场上有「光子」「银河」怪兽才能发动，自己 1 只超量怪兽上面重叠高 4 阶的「光子」「银河」怪兽，作为素材的怪兽自己不用是「光子」「银河」；4 阶的上面没有 8 阶的可以重叠，不行；
战斗阶段发动的话，新的怪兽可以再攻击 -/
theorem puzzle787_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let t := eternalGalaxy.toSet; let g := superdimensionalRobotGalaxyDestroyer; let b := photonStrikeBounzer;
    let x := axeRaider;
    let s := fun (a : List Monster) (e : List Card) => State.setup { monsters := a, extra := e, spellTraps := [t] }
      { monsters := [blueEyesWhiteDragon.toMonster .defense], spellTraps := [trapHole.toSet] };
    let u := fun i => [Action.activateSet 0 (some (.monster .mine i))]; let p := [Action.pass, .pass];
    let c := fun i => p ++ [Action.choose (some (.fusion i [] [] false .main))];
    [see (s [m b [x, x]] [g]) (u 0 ++ c 0), see (s [m gauntletLauncher [x]] [g]) (u 0),
      see (s [m gauntletLauncher [x], photonCrusher.toMonster] [g]) (u 0 ++ c 0),
      see (s [m tornadoDragon [x], b.toMonster] [g]) (u 0),
      see (s [m b [x, x]] [g])
        ([.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p ++ u 0 ++ c 0 ++ [.attack 0 none])] =
    [some ([["超次元机器人 银河破坏王"], ["巨斧袭击者", "巨斧袭击者", "光子飞奔保镖"], ["青眼白龙"], [], ["永远的银河"]], [[8000, 8000], [5000],
      [3000]]), none, some ([["光子粉碎者", "超次元机器人 银河破坏王"], ["巨斧袭击者", "手甲射手"], ["青眼白龙"], [], ["永远的银河"]], [[8000,
      8000], [2000, 5000], [3000]]), none, some ([["超次元机器人 银河破坏王"], ["巨斧袭击者", "巨斧袭击者", "光子飞奔保镖"], [], [],
      ["永远的银河"]], [[8000, 8000], [5000], []])] := by decide +kernel

/-- 光虫信号：自己 1 只昆虫族超量怪兽上面重叠高 2 阶或者低 2 阶的昆虫族怪兽，1 回合 1 张；别的种族的不行 -/
theorem puzzle787_bug_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let k := bugSignal; let n := number20GigaBrilliant; let i := inzektorExaStag; let x := axeRaider;
    let y := battleOx;
    let s := fun (h : List Card) (a : List Monster) (e : List Card) => State.setup
      { hand := h, monsters := a, extra := e }
      { monsters := [x.toMonster] };
    let u := [Action.activate 0 (some (.monster .mine 0))]; let p := [Action.pass, .pass];
    let c := fun i => p ++ [Action.choose (some (.fusion i [] [] false .main))];
    [see (s [k] [m n [x, y]] [i]) (u ++ c 0), see (s [k, k] [m n [x, y]] [i, n]) (u ++ c 0 ++ u),
      see (s [k] [m i [x, y]] [n]) (u ++ c 0), see (s [k] [m n [x, y]] [photonStrikeBounzer]) u,
      see (s [k] [m mXSaberInvoker [x]] [i]) u] =
    [some ([["甲虫装机 艾可萨锹甲"], ["巨斧袭击者", "牛头人", "No.20 蚁岩土 辉蚁"], ["巨斧袭击者"], [], ["光虫信号"]], [[8000, 8000], [800],
      [1700]]), none, some ([["No.20 蚁岩土 辉蚁"], ["巨斧袭击者", "牛头人", "甲虫装机 艾可萨锹甲"], ["巨斧袭击者"], [], ["光虫信号"]], [[8000,
      8000], [1800], [1700]]), none, none] := by decide +kernel

/-- 圣剑 断钢湖中剑：把墓地的这张卡除外，自己 1 只「圣骑士」超量怪兽上面重叠卡名不同的「圣骑士」超量怪兽，同名的、不是超量怪兽的不行，按卡名 1 回合 1 次；
给「圣骑士」怪兽装备，对方不能把装备怪兽作为效果的对象，但是卡发动的时候连锁还来得及（强制脱出装置让怪兽回到手卡，这张卡送去墓地）；别的怪兽不能装备 -/
theorem puzzle787_noble_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let k := nobleArmsExcaliburn; let a := artorigusKingOfTheNobleKnights; let b := sacredNobleKnightOfKingCustennin;
    let x := nobleKnightGawayn; let y := axeRaider;
    let s := fun (h g : List Card) (a : List Monster) (e : List Card) => State.setup
      { hand := h, grave := g, monsters := a, extra := e }
      { monsters := [y.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet, raigekiBreak.toSet] };
    let u := fun i => [Action.activateGrave 0 (some (.monster .mine i))]; let p := [Action.pass, .pass];
    let c := fun i => p ++ [Action.choose (some (.fusion i [] [] false .main))];
    [see (s [] [k] [m a [x, x]] [b]) (u 0 ++ c 0), see (s [] [k] [m a [x, x]] [a]) (u 0),
      see (s [] [k] [x.toMonster] [b]) (u 0),
      see (s [] [k, k] [m a [x, x]] [b, a]) (u 0 ++ c 0 ++ u 0),
      see (s [k] [] [x.toMonster] [])
        ([.activate 0 (some (.monster .mine 0)), .activateSet 0 (some (.monster .mine 0)), .pass, .pass]),
      see (s [k] [] [y.toMonster] []) [.activate 0 (some (.monster .mine 0))]] =
    [some ([["神圣骑士王 康尼厄斯"], ["圣骑士 高文", "圣骑士 高文", "圣骑士王 阿托利斯"], ["巨斧袭击者"], [], []], [[8000, 8000], [1500],
      [1700]]), none, none, none, some ([[], [], ["巨斧袭击者"], ["圣骑士 高文"], ["圣剑 断钢湖中剑"]], [[8000, 8000], [],
      [1700]]), none] := by decide +kernel

/-- No.39 希望皇 霍普（密码 84013237）的替身：混沌No.39 希望皇 霍普雷V把它作为超量素材。

导入不了（怪兽攻击宣言时取除素材把攻击无效），这里只写卡名、数值和素材。 -/
def number39Utopia : Card :=
  { name := "No.39 希望皇 霍普",
    kind := .monster
      { level := 0, atk := 2500, dfn := 2000, race := .warrior, attr := .light, extra := some (.xyz 4 4 2 false {}) },
    series := ["Number", "Utopia", "Utopic"] }

/-- No.105 燃烧拳击手 流星之指套拳士（密码 59627393）的替身：混沌No.105 燃烧拳击手 彗星之指套拳王把它作为超量素材。

导入不了（战斗步骤里把对方怪兽的效果无效、让对方代受战斗伤害），这里只写卡名、数值和素材。 -/
def number105BattlinBoxerStarCestus : Card :=
  { name := "No.105 燃烧拳击手 流星之指套拳士",
    kind := .monster
      { level := 0, atk := 2500, dfn := 1600, race := .warrior, attr := .fire, extra := some (.xyz 4 4 3 false {}) },
    series := ["Number", "Number 10X", "Battlin' Boxer"] }

/-! ## 残局 788：升阶魔法-限制型异晶人的魔力

自己手卡有升阶魔法-限制型异晶人的魔力（自己 1 只 4 阶的超量怪兽上面重叠高 1 阶的「混沌No.」怪兽）和突进（1 只怪兽的攻击力上升 700），场上有 No.39 希望皇 霍普（攻 2500），
额外卡组有混沌No.39 希望皇 霍普雷V（攻 2600；有「希望皇」怪兽在作为超量素材时，取除 1 个超量素材，破坏对方 1 只怪兽，给与对方它的攻击力数值的伤害）；对手场上有青眼白龙（攻 3000），盖放着反射镜力，基本分 3700。

攻击会碰上反射镜力，只能靠效果的伤害；伤害看的是在场上的攻击力，突进要用在对方的青眼白龙上：3000 + 700。 -/

def puzzle788 (lp : Nat) : State :=
  State.setup
    { hand := [rankUpMagicLimitedBariansForce, rushRecklessly], monsters := [number39Utopia.toMonster],
      extra := [numberC39UtopiaRayV] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle788_line :
    (puzzle788 3700).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main)), .activate 0 (some (.monster .opp 0)), .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass] = true := by decide +kernel

theorem puzzle788_wins : (puzzle788 3700).Wins := by win_search

theorem puzzle788_lp3701 : ¬ (puzzle788 3701).Wins := by no_win_search

/-- 升阶魔法-限制型异晶人的魔力：自己 1 只 4 阶的超量怪兽上面重叠高 1 阶的「混沌No.」怪兽，6 阶的不能选，额外卡组没有「混沌No.」怪兽时不行；
混沌No.39 希望皇 霍普雷V：有「希望皇」怪兽在作为超量素材时，取除 1 个素材（就是那只「希望皇」也可以）破坏对方 1 只怪兽，给与对方它在场上的攻击力数值的伤害，
里侧表示的没有伤害；1 回合 1 次，没有「希望皇」素材时没有这个效果 -/
theorem puzzle788_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let k := rankUpMagicLimitedBariansForce; let v := numberC39UtopiaRayV; let u := number39Utopia;
    let x := axeRaider; let y := battleOx;
    let n := number104Masquerade;
    let s := fun (a : List Monster) (e : List Card) => State.setup { hand := [k], monsters := a, extra := e }
      { monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster .faceDown] };
    let r := fun i => [Action.activate 0 (some (.monster .mine i))]; let p := [Action.pass, .pass];
    let c := fun i => p ++ [Action.choose (some (.fusion i [] [] false .main))];
    let i := fun j t => [Action.ignite 0 [j] (some (.monster .opp t))];
    [see (s [m u [x, y]] [v]) (r 0 ++ c 0), see (s [m u [x, y]] [v]) (r 0 ++ c 0 ++ i 0 0 ++ p),
      see (s [m u [x, y]] [v]) (r 0 ++ c 0 ++ i 2 0 ++ p), see (s [m v [u, x]] []) (i 1 1 ++ p),
      see (s [m v [u, x]] []) (i 1 1 ++ p ++ i 0 0), see (s [m n [x, y]] [v]) (r 0 ++ c 0),
      see (s [m n [x, y]] [v]) (r 0 ++ c 0 ++ i 0 0),
      see (s [m photonStrikeBounzer [x]] [v]) (r 0),
      see (s [m n [x, y]] [photonStrikeBounzer, number94Crystalzero]) (r 0)] =
    [some ([["混沌No.39 希望皇 霍普雷V"], ["巨斧袭击者", "牛头人", "No.39 希望皇 霍普"], ["青眼白龙", "恶魔召唤"], [], ["升阶魔法-限制型异晶人的魔力"]],
      [[8000, 8000], [2600], [3000, 2500]]), some ([["混沌No.39 希望皇 霍普雷V"], ["牛头人", "No.39 希望皇 霍普"], ["恶魔召唤"], [],
      ["升阶魔法-限制型异晶人的魔力", "巨斧袭击者"]], [[8000, 5000], [2600], [2500]]), some ([["混沌No.39 希望皇 霍普雷V"], ["巨斧袭击者",
      "牛头人"], ["恶魔召唤"], [], ["升阶魔法-限制型异晶人的魔力", "No.39 希望皇 霍普"]], [[8000, 5000], [2600], [2500]]),
      some ([["混沌No.39 希望皇 霍普雷V"], ["No.39 希望皇 霍普"], ["青眼白龙"], ["升阶魔法-限制型异晶人的魔力"], ["巨斧袭击者"]], [[8000, 8000],
      [2600], [3000]]), none, some ([["混沌No.39 希望皇 霍普雷V"], ["巨斧袭击者", "牛头人", "No.104 假面魔蹈士 闪光"], ["青眼白龙",
      "恶魔召唤"], [], ["升阶魔法-限制型异晶人的魔力"]], [[8000, 8000], [2600], [3000, 2500]]), none, none, none] := by decide +kernel

/-- 混沌No.105 燃烧拳击手 彗星之指套拳王：有流星之指套拳士在作为素材时，破坏对方 1 只怪兽，给与对方它在场上的攻击力数值的伤害，用突进加过的也算，里侧表示的没有伤害；没有流星之指套拳士时没有这个效果；
战斗破坏对方怪兽送去墓地时，给与对方那只怪兽原本攻击力一半的伤害 -/
theorem puzzle788_cestus_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let v := numberC105BattlinBoxerCometCestus; let u := number105BattlinBoxerStarCestus; let x := axeRaider;
    let s := fun (a o : List Monster) => State.setup { hand := [rushRecklessly], monsters := a } { monsters := o };
    let p := [Action.pass, .pass]; let i := fun j t => [Action.ignite 0 [j] (some (.monster .opp t))];
    let w := summonedSkull.toMonster;
    let a := [Action.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p;
    [see (s [m v [u, x]] [w]) (i 1 0 ++ p),
      see (s [m v [u, x]] [w]) ([.activate 0 (some (.monster .opp 0))] ++ p ++ i 1 0 ++ p),
      see (s [m v [x, x]] [w]) (i 0 0), see (s [m v []] [w]) (a ++ [.trigger 0 none] ++ p),
      see (s [m v [u, x]] [w.turnSet]) (i 1 0 ++ p)] =
    [some ([["混沌No.105 燃烧拳击手 彗星之指套拳王"], ["No.105 燃烧拳击手 流星之指套拳士"], [], ["突进"], ["巨斧袭击者"]], [[8000, 5500], [2800],
      []]), some ([["混沌No.105 燃烧拳击手 彗星之指套拳王"], ["No.105 燃烧拳击手 流星之指套拳士"], [], [], ["突进", "巨斧袭击者"]], [[8000,
      4800], [2800], []]), none, some ([["混沌No.105 燃烧拳击手 彗星之指套拳王"], [], [], ["突进"], []], [[8000, 6450], [2800],
      []]), some ([["混沌No.105 燃烧拳击手 彗星之指套拳王"], ["No.105 燃烧拳击手 流星之指套拳士"], [], ["突进"], ["巨斧袭击者"]], [[8000, 8000],
      [2800], []])] := by decide +kernel

/-- 混沌No.39 希望皇 霍普雷V：被对方的卡破坏时，把自己墓地 1 只超量怪兽放回额外卡组；墓地没有超量怪兽时、被自己的黑洞破坏时不行 -/
theorem puzzle788_return_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let v := numberC39UtopiaRayV; let u := { number39Utopia with proper := true }; let x := axeRaider;
    let s := fun (g : List Card) (t : Card) => State.setup { monsters := [m v []], grave := g, hand := [darkHole] }
      { monsters := [x.toMonster], spellTraps := [t.toSet] };
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0)]; let p := [Action.pass, .pass];
    let t := [Action.trigger 0 (some (.graves [0] []))]; let q := mirrorForce;
    [see (s [u] q) (a ++ [.pass, .activateSet 0 none] ++ p ++ t ++ p),
      see (s [x] q) (a ++ [.pass, .activateSet 0 none] ++ p ++ t),
      see (s [u] q) ([.activate 0 none] ++ p ++ t)] =
    [some ([[], [], ["巨斧袭击者"], ["黑洞"], ["混沌No.39 希望皇 霍普雷V"]], [[8000, 8000], [], [1700]]), none,
      none] := by decide +kernel

/-! ## 残局 789：混沌超量 机装魔人 引擎天将

自己手卡有突进（1 只怪兽的攻击力上升 700），场上有混沌超量 机装魔人 引擎天将（攻 2600；有机装天使 引擎天兵在作为超量素材时，给与对方战斗伤害的话，取除 1 个超量素材，给与对方 1000 伤害）和巨斧袭击者（攻 1700），
引擎天将的超量素材就是引擎天兵；对手场上有青眼白龙（攻 3000），基本分 3000。

用突进让引擎天将战斗破坏青眼白龙，取除引擎天兵再给与 1000 伤害：300 + 1000 + 1700。 -/

def puzzle789 (lp : Nat) : State :=
  State.setup
    { hand := [rushRecklessly],
      monsters := [{ cXyzMechquippedDjinnAngeneral.toMonster with xyzMats := [(mechquippedAngineer, false)] },
        axeRaider.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle789_line :
    (puzzle789 3000).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none [0], .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle789_wins : (puzzle789 3000).Wins := by win_search

theorem puzzle789_lp3001 : ¬ (puzzle789 3001).Wins := by no_win_search

/-- 混沌超量 机装魔人 引擎天将：超量召唤成功时，把场上 1 只守备表示怪兽变成表侧攻击表示，里侧守备表示的也可以，攻击表示的不行；
有机装天使 引擎天兵在作为超量素材时，给与对方战斗伤害时取除 1 个素材（就是引擎天兵也可以），给与对方 1000 伤害，没有它时没有这个效果 -/
theorem puzzle789_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let v := cXyzMechquippedDjinnAngeneral; let n := mechquippedAngineer; let x := axeRaider; let y := battleOx;
    let z := beanSoldier;
    let s := fun (a : List Monster) (e : List Card) (o : List Monster) => State.setup
      { monsters := a, extra := e } { monsters := o };
    let p := [Action.pass, .pass]; let w := blueEyesWhiteDragon.toMonster .defense;
    let l := [x, y, z].map (·.toMonster);
    let o := [Action.extraSummon 0 [0, 1, 2] false .main];
    let t := fun d i => [Action.trigger 0 (some (.monster d i))];
    let b := [Action.toBattle] ++ p ++ [.attack 0 none] ++ p ++ p;
    [see (s l [v] [w]) (o ++ t .opp 0 ++ p), see (s l [v] [summonedSkull.toMonster .faceDown]) (o ++ t .opp 0 ++ p),
      see (s l [v] [summonedSkull.toMonster]) (o ++ t .opp 0),
      see (s [m v [n, x]] [] []) (b ++ [.trigger 0 none [1]] ++ p),
      see (s [m v [n, x]] [] []) (b ++ [.trigger 0 none [0]] ++ p),
      see (s [m v [x, y]] [] []) (b ++ [.trigger 0 none [0]])] =
    [some ([["混沌超量 机装魔人 引擎天将"], ["巨斧袭击者", "牛头人", "豌豆战士"], ["青眼白龙"], [], []], [[8000, 8000], [2600],
      [3000]]), some ([["混沌超量 机装魔人 引擎天将"], ["巨斧袭击者", "牛头人", "豌豆战士"], ["恶魔召唤"], [], []], [[8000, 8000],
      [2600], [2500]]), none, some ([["混沌超量 机装魔人 引擎天将"], ["机装天使 引擎天兵"], [], [], ["巨斧袭击者"]], [[8000, 4400],
      [2600], []]), some ([["混沌超量 机装魔人 引擎天将"], ["巨斧袭击者"], [], [], ["机装天使 引擎天兵"]], [[8000, 4400], [2600],
      []]), none] := by decide +kernel

/-- 马格努姆弹丸龙（密码 26655293）的替身：爆竹弹抽卡把它破坏。

导入不了（被连接怪兽的效果取作对象时把自己破坏，结束阶段的特殊召唤），这里只写卡名和数值。 -/
def magnarokketDragon : Card :=
  { name := "马格努姆弹丸龙",
    kind := .monster { level := 4, atk := 1800, dfn := 1200, race := .dragon, attr := .dark },
    series := ["Rokket"] }

/-- 阿尔戈☆群星-主阵竞技场（密码 2674965）的替身：阿尔戈☆群星-勇骏之阿里翁把它从卡组加入手卡。

导入不了（看永续陷阱卡的特殊召唤），这里只写卡名和种类，在模型里不能发动。 -/
def argostarsHomeStadium : Card :=
  { name := "阿尔戈☆群星-主阵竞技场", kind := .spell .field .nothing,
    ifControl := [{ count := 99 }], series := ["Argostars"] }

/-! ## 残局 790：旋坏之贯破黄蜂巢

自己场上有龙卷龙（4 阶，攻 2100，有 1 个超量素材；取除 1 个超量素材，破坏场上 1 张魔法·陷阱卡），额外卡组有旋坏之贯破黄蜂巢（攻 2500；可以在自己场上 1 只 4 阶的超量怪兽上面重叠来超量召唤；
攻击守备表示怪兽时有贯穿伤害）；对手场上有守备表示的猎龙（守 100），盖放着反射镜力，基本分 2400。

龙卷龙先破坏反射镜力，再重叠成旋坏之贯破黄蜂巢，贯穿猎龙：2500 − 100。 -/

def puzzle790 (lp : Nat) : State :=
  State.setup
    { monsters := [{ tornadoDragon.toMonster with xyzMats := [(hyo, false)] }], extra := [drillDriverVespenato] }
    { lp, monsters := [hunterDragon.toMonster .defense], spellTraps := [mirrorForce.toSet] }

theorem puzzle790_line :
    (puzzle790 2400).isLethal [.quick 0 (some (.spellTrap .opp 0)) [0], .pass, .pass, .extraSummon 0 [0] false,
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle790_wins : (puzzle790 2400).Wins := by win_search

theorem puzzle790_lp2401 : ¬ (puzzle790 2401).Wins := by no_win_search

/-- 旋坏之贯破黄蜂巢：在 4 阶的超量怪兽上面重叠来超量召唤，按卡名 1 回合 1 次；超量召唤的这个回合不能作为超量召唤的素材（上面不能重叠迅雷之骑士 盖亚龙骑士），之前就在场上的可以；
超量召唤的这张卡被对方的卡破坏时，特殊召唤墓地 1 只 5 星以下的怪兽，6 星的不行，不是超量召唤的、被自己的黑洞破坏的不行 -/
theorem puzzle790_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let v := drillDriverVespenato; let g := gaiaDragonTheThunderCharger; let x := axeRaider; let y := battleOx;
    let n := tornadoDragon;
    let s := fun (a : List Monster) (e : List Card) (t : Card) => State.setup
      { monsters := a, extra := e, grave := [curseOfDragon, summonedSkull], hand := [darkHole] }
      { monsters := [x.toMonster .defense], spellTraps := [t.toSet] };
    let o := [Action.extraSummon 0 [0] false .main]; let p := [Action.pass, .pass]; let q := mirrorForce;
    let a := [Action.toBattle] ++ p ++ [.attack 0 (some 0), .pass, .activateSet 0 none] ++ p;
    let t := fun i => [Action.trigger 0 (some (.grave .mine i))];
    [see (s [m n [x, y]] [v] q) o, see (s [m n [x, y], m n []] [v, v] q) (o ++ p ++ [.extraSummon 0 [0] false .main]),
      see (s [m n [x, y]] [v, g] q) (o ++ p ++ o), see (s [m v [x, y]] [g] q) o,
      see (s [m n [x, y]] [v] q) (o ++ p ++ a ++ t 0 ++ p), see (s [m n [x, y]] [v] q) (o ++ p ++ a ++ t 1),
      see (s [m v [x, y]] [] q) (a ++ t 0), see (s [m n [x, y]] [v] q) (o ++ p ++ [.activate 0 none] ++ p ++ t 0)] =
    [some ([["旋坏之贯破黄蜂巢"], ["巨斧袭击者", "牛头人", "龙卷龙"], ["巨斧袭击者"], ["黑洞"], ["诅咒之龙", "恶魔召唤"]], [[8000, 8000], [2500],
      [1700]]), none, none, some ([["迅雷之骑士 盖亚龙骑士"], ["巨斧袭击者", "牛头人", "旋坏之贯破黄蜂巢"], ["巨斧袭击者"], ["黑洞"], ["诅咒之龙",
      "恶魔召唤"]], [[8000, 8000], [2600], [1700]]), some ([["诅咒之龙"], [], ["巨斧袭击者"], ["黑洞"], ["恶魔召唤", "旋坏之贯破黄蜂巢",
      "巨斧袭击者", "牛头人", "龙卷龙"]], [[8000, 8000], [2000], [1700]]), none, none, none] := by decide +kernel

/-- 瑚之龙：1 回合 1 次，丢弃 1 张手卡，破坏对方 1 张卡，魔法·陷阱卡、怪兽都可以，没有手卡不行；同调召唤的这张卡从场上送去墓地时抽 1 张，不是同调召唤的、死者苏生特殊召唤的不行 -/
theorem puzzle790_coral_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let c := coralDragon; let x := axeRaider; let y := genexController; let z := darkResonator; let k := hyo;
    let s := fun (h : List Card) (a : List Monster) (e : List Card) (g : List Card) => State.setup
      { hand := h, monsters := a, extra := e, deck := [haniwa, x], grave := g }
        { monsters := [x.toMonster], spellTraps := [mirrorForce.toSet] };
    let o := [Action.extraSummon 0 [0, 1] false .main]; let p := [Action.pass, .pass];
    let i := fun j b k => [Action.ignite 0 [j] (some (if b then .monster .opp k else .spellTrap .opp k))];
    let l := [k.toMonster, z.toMonster];
    [see (s [x] l [c] []) (o ++ p ++ i 0 false 0 ++ p), see (s [x] l [c] []) (o ++ p ++ i 0 true 0 ++ p),
      see (s [] l [c] []) (o ++ p ++ i 0 true 0),
      see (s [x, y] l [c] []) (o ++ p ++ i 0 true 0 ++ p ++ i 0 false 0),
      see (s [darkHole] l [c] []) (o ++ p ++ [.activate 0 none] ++ p ++ [.trigger 0 none] ++ p),
      see (s [darkHole] [c.toMonster] [] []) ([.activate 0 none] ++ p ++ [.trigger 0 none]),
      see (s [darkHole, monsterReborn] [] [] [{ c with proper := true }])
        ([.activate 1 (some (.grave .mine 0))] ++ p ++ [.activate 0 none] ++ p ++ [.trigger 0 none])] =
    [some ([["瑚之龙"], [], ["巨斧袭击者"], [], ["冰", "暗黑共鸣者", "巨斧袭击者"]], [[8000, 8000], [2400], [1700]]),
      some ([["瑚之龙"], [], [], [], ["冰", "暗黑共鸣者", "巨斧袭击者"]], [[8000, 8000], [2400], []]), none, none, some ([[],
      [], [], ["埴轮"], ["冰", "暗黑共鸣者", "瑚之龙", "黑洞"]], [[8000, 8000], [], []]), none, none] := by decide +kernel

/-- 阿尔戈☆群星-勇骏之阿里翁：在「阿尔戈☆群星」怪兽上面重叠来超量召唤，同名的也可以，按卡名 1 回合 1 次，别的怪兽不行；超量召唤成功时检索「阿尔戈☆群星」魔法卡，卡组没有的话不能发动 -/
theorem puzzle790_arion_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let a := argostarsAdventurousArion; let x := axeRaider; let y := battleOx; let f := argostarsHomeStadium;
    let s := fun (l : List Monster) (d : List Card) => State.setup
      { monsters := l, extra := [a, a], deck := d } { monsters := [x.toMonster] };
    let o := [Action.extraSummon 0 [0] false .main]; let p := [Action.pass, .pass];
    let t := [Action.trigger 0 none] ++ p; let c := fun i => [Action.choose (some (.deck i false))];
    [see (s [x.toMonster, y.toMonster] [haniwa, f]) ([.extraSummon 0 [0, 1] false .main] ++ t ++ c 1),
      see (s [m a [x, y]] [haniwa, f]) (o ++ t ++ c 1), see (s [m a [x, y]] [haniwa, f]) (o ++ t ++ c 1 ++ o),
      see (s [m a [x, y]] [haniwa]) (o ++ [.trigger 0 none]), see (s [m tornadoDragon [x]] [f]) o] =
    [some ([["阿尔戈☆群星-勇骏之阿里翁"], ["巨斧袭击者", "牛头人"], ["巨斧袭击者"], ["阿尔戈☆群星-主阵竞技场"], []], [[8000, 8000], [2200],
      [1700]]), some ([["阿尔戈☆群星-勇骏之阿里翁"], ["巨斧袭击者", "牛头人", "阿尔戈☆群星-勇骏之阿里翁"], ["巨斧袭击者"], ["阿尔戈☆群星-主阵竞技场"], []],
      [[8000, 8000], [2200], [1700]]), none, none, none] := by decide +kernel

/-- 古代的机械爆弹：破坏自己 1 只表侧表示的「古代的机械」怪兽，给与对方它原本攻击力一半的伤害；金刃锤击：解放 1 只元素英雄 金刃侠，破坏对方 1 只怪兽（里侧表示的也可以），给与对方它原本攻击力数值的伤害；
爆竹弹抽卡：破坏自己 1 只「弹丸」怪兽，抽 2 张，卡组不够 2 张不能发动；别的怪兽都不能选 -/
theorem puzzle790_burn_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let b := ancientGearExplosive; let e := edgeHammer.toSet; let q := squibDraw; let g := ancientGearGolem;
    let l := elementalHEROBladedge; let r := magnarokketDragon; let x := axeRaider; let w := blueEyesWhiteDragon;
    let s := fun (h : List Card) (a : List Monster) (d : List Card) => State.setup
      { hand := h, monsters := a, deck := d, spellTraps := [e] }
      { monsters := [w.toMonster, x.toMonster .faceDown] };
    let p := [Action.pass, .pass]; let u := fun i => [Action.activate 0 (some (.monster .mine i))];
    let h := fun i j => [Action.activateSet 0 (some (.monster .opp i)) [j]];
    [see (s [b] [g.toMonster] []) (u 0 ++ p), see (s [b] [x.toMonster] []) (u 0),
      see (s [b] [g.toMonster .faceDown] []) (u 0),
      see (s [] [l.toMonster] []) (h 0 0 ++ p), see (s [] [l.toMonster] []) (h 1 0 ++ p),
      see (s [] [x.toMonster] []) (h 0 0),
      see (s [q] [r.toMonster] [haniwa, x]) (u 0 ++ p), see (s [q] [r.toMonster] [haniwa]) (u 0),
      see (s [q] [x.toMonster] [haniwa, x]) (u 0)] =
    [some ([[], [], ["青眼白龙", "巨斧袭击者"], [], ["古代的机械巨人", "古代的机械爆弹"]], [[8000, 6500], [], [3000, 1700]]), none,
      none, some ([[], [], ["巨斧袭击者"], [], ["元素英雄 金刃侠", "金刃锤击"]], [[8000, 5000], [], [1700]]), some ([[], [],
      ["青眼白龙"], [], ["元素英雄 金刃侠", "金刃锤击"]], [[8000, 6300], [], [3000]]), none, some ([[], [], ["青眼白龙", "巨斧袭击者"],
      ["埴轮", "巨斧袭击者"], ["马格努姆弹丸龙", "爆竹弹抽卡"]], [[8000, 8000], [], [3000, 1700]]), none, none] := by decide +kernel

/-- 僵尸女孩：被对方的卡破坏时（反射镜力、和对方怪兽的战斗），特殊召唤墓地 1 只 4 星以下的怪兽，同名的、星数高的不行，被自己的黑洞破坏时不行；
蜂军-急射之钢弩蜂：被对方的卡破坏时，从手卡或者卡组特殊召唤 1 只「蜂军」怪兽，召唤成功时守备表示特殊召唤墓地 1 只 3 星以下的昆虫族怪兽 -/
theorem puzzle790_revive_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.me.hand, t.me.grave].map (·.map (·.name)), [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let z := zombina; let b := battlewaspArbalestTheRapidfire; let q := mirrorForce; let x := axeRaider;
    let s := fun (c : Card) (h g d : List Card) (t : Card) => State.setup
      { hand := h, monsters := [c.toMonster], grave := g, deck := d }
      { monsters := [x.toMonster, cosmoQueen.toMonster], spellTraps := [t.toSet] };
    let p := [Action.pass, .pass];
    let a := [Action.toBattle] ++ p ++ [.attack 0 (some 0), .pass, .activateSet 0 none] ++ p;
    let t := fun i => [Action.trigger 0 (some (.grave .mine i))]; let v := battlewaspTwinbowTheAttacker;
    [see (s z [] [x, z, summonedSkull] [] q) (a ++ t 0 ++ p), see (s z [] [x, z, summonedSkull] [] q) (a ++ t 1),
      see (s z [] [x, z, summonedSkull] [] q) (a ++ t 2),
      see (s z [] [x] [] sakuretsuArmor) ([.toBattle] ++ p ++ [.attack 0 (some 1)] ++ p ++ p ++ t 0 ++ p),
      see (s z [darkHole] [x] [] q) ([.activate 0 none] ++ p ++ t 0),
      see (s b [] [] [haniwa, v] q) (a ++ [.trigger 0 none] ++ p ++ [.choose (some (.deck 1 false))]),
      see (s b [v] [] [haniwa] q) (a ++ [.trigger 0 none] ++ p ++ [.choose (some (.hand 0 false))]),
      see (State.setup { hand := [b], grave := [v, x] } { monsters := [x.toMonster] })
        ([.summon 0 [], .trigger 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["巨斧袭击者"], [], ["巨斧袭击者", "宇宙女王"], [], ["僵尸女孩", "恶魔召唤", "僵尸女孩"]], [[8000, 8000], [1700], [1700,
      2900]]), none, none, some ([["巨斧袭击者"], [], ["巨斧袭击者", "宇宙女王"], [], ["僵尸女孩"]], [[6500, 8000], [1700], [1700,
      2900]]), none, some ([["蜂军-连击之双弩蜂"], [], ["巨斧袭击者", "宇宙女王"], [], ["蜂军-急射之钢弩蜂"]], [[8000, 8000], [1000],
      [1700, 2900]]), some ([["蜂军-连击之双弩蜂"], [], ["巨斧袭击者", "宇宙女王"], [], ["蜂军-急射之钢弩蜂"]], [[8000, 8000], [1000],
      [1700, 2900]]), some ([["蜂军-急射之钢弩蜂", "蜂军-连击之双弩蜂"], [], ["巨斧袭击者"], [], ["巨斧袭击者"]], [[8000, 8000], [1800,
      1000], [1700]])] := by decide +kernel

/-! ## 残局 791：叠光再生、超量苏生

自己手卡有叠光再生（场上 1 只超量怪兽为对象，这张卡成为它的超量素材），场上有巨斧袭击者（攻 1700），盖放着超量苏生（特殊召唤自己墓地 1 只超量怪兽，这张卡成为它的超量素材），
墓地有手甲射手（攻 2400；取除 1 个超量素材，破坏对方 1 只怪兽，没有「1 回合 1 次」）；对手场上有青眼白龙（攻 3000）和恶魔召唤（攻 2500），基本分 4100。

两张卡自己都变成手甲射手的超量素材，正好破坏两只怪兽：2400 + 1700。 -/

def puzzle791 (lp : Nat) : State :=
  State.setup
    { hand := [overlayRegen], monsters := [axeRaider.toMonster], spellTraps := [xyzReborn.toSet],
      grave := [{ gauntletLauncher with proper := true }] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster] }

theorem puzzle791_line :
    (puzzle791 4100).isLethal [.activateSet 0 (some (.grave .mine 0)) [], .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .ignite 1 [0] (some (.monster .opp 0)), .pass, .pass,
      .ignite 1 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle791_wins : (puzzle791 4100).Wins := by win_search

theorem puzzle791_lp4101 : ¬ (puzzle791 4101).Wins := by no_win_search

/-- 叠光再生：以场上 1 只表侧表示的超量怪兽为对象，对方的、已经有素材的也可以，这张卡成为它的超量素材（不去墓地），马上能用来取除；不是超量怪兽的、里侧表示的不行；
对象的怪兽在连锁中离开了场上、卡的发动被魔法干扰阵无效的话，这张卡和别的魔法卡一样去墓地。
结果是（自己的怪兽、那些怪兽的超量素材、对方的怪兽、那些怪兽的超量素材、自己的手卡、自己的墓地、对方的墓地，双方的基本分、双方怪兽的攻击力），下面各条一样 -/
theorem puzzle791_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let g := gauntletLauncher; let k := overlayRegen; let x := axeRaider; let y := hyo;
    let q := [compulsoryEvacuationDevice.toSet, magicJammer.toSet];
    let s := fun (a b : List Monster) => State.setup { hand := [k], monsters := a }
      { hand := [forbiddenChalice], monsters := b, spellTraps := q };
    let u := fun w i => [Action.activate 0 (some (.monster w i))];
    let l := [blueEyesWhiteDragon.toMonster, cosmoQueen.toMonster];
    [see (s [m g []] l) (u .mine 0 ++ p), see (s [m g [x]] l) (u .mine 0 ++ p),
      see (s [m g []] l) (u .mine 0 ++ p ++ [.ignite 0 [0] (some (.monster .opp 0))] ++ p),
      see (s [x.toMonster] [m g [y]]) (u .opp 0 ++ p), see (s [x.toMonster] l) (u .mine 0),
      see (s [{ m g [] with pos := .faceDown }] l) (u .mine 0),
      see (s [m g []] l) (u .mine 0 ++ [.activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s [m g []] l) (u .mine 0 ++ [.activateSet 1 none [0]] ++ p)] =
    [some ([["手甲射手"], ["叠光再生"], ["青眼白龙", "宇宙女王"], [], [], [], []], [[8000, 8000], [2400], [3000, 2900]]),
      some ([["手甲射手"], ["巨斧袭击者", "叠光再生"], ["青眼白龙", "宇宙女王"], [], [], [], []], [[8000, 8000], [2400], [3000,
      2900]]), some ([["手甲射手"], [], ["宇宙女王"], [], [], ["叠光再生"], ["青眼白龙"]], [[8000, 8000], [2400], [2900]]),
      some ([["巨斧袭击者"], [], ["手甲射手"], ["冰", "叠光再生"], [], [], []], [[8000, 8000], [1700], [2400]]), none, none,
      some ([[], [], ["青眼白龙", "宇宙女王"], [], [], ["叠光再生"], ["强制脱出装置"]], [[8000, 8000], [], [3000, 2900]]),
      some ([["手甲射手"], [], ["青眼白龙", "宇宙女王"], [], [], ["叠光再生"], ["禁忌的圣杯", "魔法干扰阵"]], [[8000, 8000], [2400],
      [3000, 2900]])] := by decide +kernel

/-- 超量苏生：特殊召唤自己墓地 1 只超量怪兽，这张卡成为它的超量素材，马上能用来取除；没有正规超量召唤过的、不是超量怪兽的不行，没有空的怪兽区时不能发动；
对方连锁 D.D.乌鸦除外了对象、用盗贼的七道具无效了发动的话，什么也不特殊召唤，这张卡去墓地 -/
theorem puzzle791_trap_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let g := { gauntletLauncher with proper := true }; let k := xyzReborn; let x := axeRaider;
    let s := fun (q : Card) (a : List Monster) (l : List Card) => State.setup
      { monsters := a, grave := l, spellTraps := [k.toSet] }
      { hand := [dDCrow], monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [q.toSet] };
    let u := fun i => [Action.activateSet 0 (some (.grave .mine i))]; let q := compulsoryEvacuationDevice;
    let i := fun j => [Action.ignite 0 [j] (some (.monster .opp 0))]; let z := x.toMonster;
    [see (s q [] [g]) (u 0 ++ p), see (s q [] [g]) (u 0 ++ p ++ i 0 ++ p), see (s q [] [gauntletLauncher]) (u 0),
      see (s q [] [x]) (u 0), see (s q [z, z, z, z, z] [g]) (u 0),
      see (s q [] [g]) (u 0 ++ [.activate 0 (some (.grave .mine 0))] ++ p),
      see (s sevenToolsOfTheBandit [] [g]) (u 0 ++ [.activateSet 0 none] ++ p)] =
    [some ([["手甲射手"], ["超量苏生"], ["青眼白龙"], [], [], [], []], [[8000, 8000], [2400], [3000]]), some ([["手甲射手"], [],
      [], [], [], ["超量苏生"], ["青眼白龙"]], [[8000, 8000], [2400], []]), none, none, none, some ([[], [], ["青眼白龙"],
      [], [], ["超量苏生"], ["D.D.乌鸦"]], [[8000, 8000], [], [3000]]), some ([[], [], ["青眼白龙"], [], [], ["手甲射手",
      "超量苏生"], ["盗贼的七道具"]], [[8000, 7000], [], [3000]])] := by decide +kernel

/-! ## 残局 792：编号系叠光推进

自己手卡有超量能量（取除自己场上 1 个超量素材，破坏对方 1 只表侧表示怪兽）、宇宙女王和钻石龙，场上有 No.17 海恶龙（攻 2000，没有超量素材；没有超量素材时不能直接攻击；
取除 1 个超量素材，攻击力上升 500），盖放着编号系叠光推进（手卡 2 只怪兽成为自己 1 只没有超量素材的「No.」超量怪兽的超量素材）；对手场上有青眼白龙（攻 3000），基本分 2000。

两只怪兽变成海恶龙的超量素材，1 个用来支付超量能量，另 1 个要留着才能直接攻击，不能拿去加攻击力：2000。 -/

def puzzle792 (lp : Nat) : State :=
  State.setup
    { hand := [xyzEnergy, cosmoQueen, hyozanryu], monsters := [number17LeviathanDragon.toMonster],
      spellTraps := [numbersOverlayBoost.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle792_line :
    (puzzle792 2000).isLethal [.activateSet 0 (some (.monster .mine 0)) [], .pass, .pass,
      .choose (some (.discard [1, 2])), .activate 0 (some (.monster .opp 0)) [0], .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle792_wins : (puzzle792 2000).Wins := by win_search

theorem puzzle792_lp2001 : ¬ (puzzle792 2001).Wins := by no_win_search

/-- 编号系叠光推进：以自己 1 只表侧表示的、没有超量素材的「No.」超量怪兽为对象，结算时选手卡 2 只怪兽成为它的素材，不在一起的 2 只也可以，不能选魔法卡、不能只选 1 只；
已经有素材的、不是「No.」的、里侧表示的不行，手卡没有 2 只怪兽时不能发动 -/
theorem puzzle792_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := numbersOverlayBoost; let b := number25ForceFocus; let x := axeRaider; let y := hyo; let w := battleOx;
    let s := fun (h : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, spellTraps := [k.toSet] }
      { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let u := fun i => [Action.activateSet 0 (some (.monster .mine i))];
    let c := fun l => p ++ [Action.choose (some (.discard l))];
    [see (s [x, y] [m b []]) (u 0 ++ c [0, 1]), see (s [x, darkHole, y, w] [m b []]) (u 0 ++ c [0, 3]),
      see (s [x, darkHole, y, w] [m b []]) (u 0 ++ c [0, 1]), see (s [x, y] [m b []]) (u 0 ++ c [0]),
      see (s [x, y] [m b [w]]) (u 0), see (s [x, y] [m gauntletLauncher []]) (u 0),
      see (s [x, darkHole] [m b []]) (u 0),
      see (s [x, y] [{ m b [] with pos := .faceDown }]) (u 0)] =
    [some ([["No.25 重装光学摄影机 焦点之力"], ["巨斧袭击者", "冰"], ["青眼白龙"], [], [], ["编号系叠光推进"], []], [[8000, 8000], [2800],
      [3000]]), some ([["No.25 重装光学摄影机 焦点之力"], ["巨斧袭击者", "牛头人"], ["青眼白龙"], [], ["黑洞", "冰"], ["编号系叠光推进"], []],
      [[8000, 8000], [2800], [3000]]), none, none, none, none, none, none] := by decide +kernel

/-- 光虫基盘：自己场上的昆虫族怪兽攻击力上升 300，别的种族、对方的不上升；1 回合 1 次，以自己 1 只表侧表示的昆虫族超量怪兽为对象，手卡 1 只昆虫族怪兽成为它的素材，不是昆虫族的不能选；
换一张新的同名卡也不能再发动，手卡没有昆虫族怪兽时、对象不是超量怪兽的、不是昆虫族的、对方的都不行 -/
theorem puzzle792_field_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := bugMatrix; let b := number20GigaBrilliant; let i := manEaterBug; let x := axeRaider;
    let s := fun (h : List Card) (a : List Monster) => State.setup { hand := h, monsters := a }
      { monsters := [i.toMonster, m b []], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let o := [Action.activate 0 none] ++ p; let c := fun i => p ++ [Action.choose (some (.discard [i]))];
    let u := fun w i => [Action.activateField 0 0 (some (.monster w i))];
    [see (s [k] [m b [], i.toMonster, x.toMonster]) o, see (s [k, i, x] [m b []]) (o ++ u .mine 0 ++ c 0),
      see (s [k, i, x] [m b []]) (o ++ u .mine 0 ++ c 1),
      see (s [k, i, i] [m b []]) (o ++ u .mine 0 ++ c 0 ++ u .mine 0),
      see (s [k, i, k, i] [m b []]) (o ++ u .mine 0 ++ c 0 ++ [.activate 0 none] ++ p ++ u .mine 0),
      see (s [k, x] [m b []]) (o ++ u .mine 0), see (s [k, i] [m b [], i.toMonster]) (o ++ u .mine 1),
      see (s [k, i] [m gauntletLauncher []]) (o ++ u .mine 0), see (s [k, i] [m b []]) (o ++ u .opp 1)] =
    [some ([["No.20 蚁岩土 辉蚁", "食人虫", "巨斧袭击者"], [], ["食人虫", "No.20 蚁岩土 辉蚁"], [], [], [], []], [[8000,
      8000], [2100, 750, 1700], [450, 1800]]), some ([["No.20 蚁岩土 辉蚁"], ["食人虫"], ["食人虫", "No.20 蚁岩土 辉蚁"],
      [], ["巨斧袭击者"], [], []], [[8000, 8000], [2100], [450, 1800]]), none, none, none, none, none, none,
      none] := by decide +kernel

/-- 银河眼光子龙（密码 93717133）的替身：银河眼云笼把它从手卡、墓地特殊召唤。

导入不了（战斗步骤里把自己和对方的怪兽除外、战斗阶段结束时回到场上），这里只写卡名和数值。 -/
def galaxyEyesPhotonDragon : Card :=
  { name := "银河眼光子龙",
    kind := .monster { level := 8, atk := 3000, dfn := 2500, race := .dragon, attr := .light },
    series := ["-Eyes Dragon", "Galaxy", "Galaxy-Eyes", "Photon"] }

/-- 银河眼光波龙（密码 18963306）的替身：银河眼云笼从墓地成为它的超量素材。

导入不了（得到对方怪兽的控制权、改变它的攻击力和卡名），这里只写卡名、数值和素材。 -/
def galaxyEyesCipherDragon : Card :=
  { name := "银河眼光波龙",
    kind := .monster
      { level := 0, atk := 3000, dfn := 2500, race := .dragon, attr := .light, extra := some (.xyz 8 8 2 false {}) },
    series := ["-Eyes Dragon", "Galaxy", "Galaxy-Eyes", "Cipher", "Cipher Dragon"] }

/-- 抒情歌鸲-合唱小琉璃（密码 72971064）的替身：抒情歌鸲-天青石鹡鸰从墓地成为它的超量素材。

导入不了（对方特殊召唤时把那些怪兽弹回手卡），这里写卡名、数值、素材和「每有 1 个超量素材攻击力上升 500」。 -/
def lyriluscEnsemblueRobin : Card :=
  { name := "抒情歌鸲-合唱小琉璃",
    kind := .monster
      { level := 0, atk := 0, dfn := 0, race := .wingedBeast, attr := .wind,
        atkPer := some { f := {}, n := 500, me := true, sum := some (.mats { sort := .any }) },
        extra := some (.xyz 1 1 2 true {}) },
    series := ["Lyrilusc"] }

/-- 抒情歌鸲-鸟鸣呼唤（密码 45354718）的替身：抒情歌鸲-天青石鹡鸰把它从卡组加入手卡。

导入不了（从卡组加入手卡或者送去墓地，那之后从手卡特殊召唤），这里只写卡名和种类，在模型里不能发动。 -/
def lyriluscBirdCall : Card :=
  { name := "抒情歌鸲-鸟鸣呼唤", kind := .spell .normal .nothing,
    ifControl := [{ count := 99 }], series := ["Lyrilusc"] }

/-! ## 残局 793：超量谍报士、皇之波动

自己场上有混沌No.39 希望皇 霍普雷V（攻 2600，超量素材是 No.39 希望皇 霍普；有「希望皇」怪兽在作为超量素材时，取除 1 个超量素材，破坏对方 1 只怪兽，给与对方它的攻击力数值的伤害），
盖放着皇之波动（取除自己场上 1 个超量素材，自己场上的超量怪兽这回合不会被效果破坏），墓地有超量谍报士（把墓地的这张卡变成自己 1 只「希望皇」超量怪兽的超量素材）；
对手场上有青眼白龙（攻 3000），盖放着反射镜力，基本分 5600。

超量谍报士多出来的 1 个超量素材用来支付皇之波动，希望皇 霍普留给霍普雷V：3000 + 2600。 -/

def puzzle793 (lp : Nat) : State :=
  State.setup
    { monsters := [{ numberC39UtopiaRayV.toMonster with xyzMats := [(number39Utopia, false)] }],
      spellTraps := [utopianAura.toSet], grave := [xyzAgent] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle793_line :
    (puzzle793 5600).isLethal [.activateGrave 0 (some (.monster .mine 0)) [], .pass, .pass,
      .activateSet 0 none [7], .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle793_wins : (puzzle793 5600).Wins := by win_search

theorem puzzle793_lp5601 : ¬ (puzzle793 5601).Wins := by no_win_search

/-- 超量谍报士：墓地的这张卡成为自己 1 只「希望皇」超量怪兽的超量素材，马上能取除，决斗中只能用 1 次，第二张同名卡也不行；不是「希望皇」的、对方的不行；
对象的怪兽在连锁中离开了场上的话，这张卡留在墓地 -/
theorem puzzle793_agent_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let a := xyzAgent; let v := numberC39UtopiaRayV; let u := number39Utopia; let x := axeRaider;
    let s := fun (g : List Card) (a : List Monster) => State.setup { monsters := a, grave := g }
      { monsters := [blueEyesWhiteDragon.toMonster, m v []], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let g := fun w i j => [Action.activateGrave i (some (.monster w j))];
    let i := [Action.ignite 0 [1] (some (.monster .opp 0))] ++ p;
    [see (s [a] [m v [u]]) (g .mine 0 0 ++ p), see (s [a] [m v [u]]) (g .mine 0 0 ++ p ++ i),
      see (s [a] [m v [u]]) (g .mine 0 0 ++ p ++ i ++ g .mine 0 0),
      see (s [a, a] [m u []]) (g .mine 0 0 ++ p ++ g .mine 0 0),
      see (s [a] [m gauntletLauncher [x]]) (g .mine 0 0), see (s [a] [m u []]) (g .opp 0 1),
      see (s [a] [m u []]) (g .mine 0 0 ++ [.activateSet 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["混沌No.39 希望皇 霍普雷V"], ["No.39 希望皇 霍普", "超量谍报士"], ["青眼白龙", "混沌No.39 希望皇 霍普雷V"], [], [], [], []],
      [[8000, 8000], [2600], [3000, 2600]]), some ([["混沌No.39 希望皇 霍普雷V"], ["No.39 希望皇 霍普"],
      ["混沌No.39 希望皇 霍普雷V"], [], [], ["超量谍报士"], ["青眼白龙"]], [[8000, 5000], [2600], [2600]]), none, none, none,
      none, some ([[], [], ["青眼白龙", "混沌No.39 希望皇 霍普雷V"], [], [], ["超量谍报士"], ["强制脱出装置"]], [[8000, 8000], [],
      [3000, 2600]])] := by decide +kernel

/-- 银河眼云笼：把自己解放，从手卡、墓地特殊召唤 1 只同名以外的「银河眼」怪兽，只有同名的时不行，按卡名 1 回合 1 次；墓地的这张卡成为自己 1 只「银河眼」超量怪兽的超量素材，
和前面的效果可以在同一回合用；不是超量怪兽的不行，决斗中只能用 1 次 -/
theorem puzzle793_dragon_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := galaxyEyesCloudragon; let d := galaxyEyesPhotonDragon; let e := galaxyEyesCipherDragon;
    let x := axeRaider;
    let s := fun (h g : List Card) (a : List Monster) => State.setup { hand := h, monsters := a, grave := g }
      { monsters := [x.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let i := fun j => [Action.ignite j [j] none]; let c := fun j => p ++ [Action.choose (some (.hand j false))];
    let v := fun j => p ++ [Action.choose (some (.gy j false))];
    let g := fun i j => [Action.activateGrave i (some (.monster .mine j))];
    [see (s [d] [] [k.toMonster]) (i 0 ++ c 0), see (s [] [x, d] [k.toMonster]) (i 0 ++ v 1),
      see (s [] [k, x] [k.toMonster]) (i 0), see (s [d] [] [k.toMonster, m e []]) (i 0 ++ c 0 ++ g 0 0 ++ p),
      see (s [d, d] [] [k.toMonster, k.toMonster]) (i 0 ++ c 0 ++ i 0),
      see (s [] [k] [d.toMonster, x.toMonster]) (g 0 0),
      see (s [] [k, k] [m e []]) (g 0 0 ++ p ++ g 0 0)] =
    [some ([["银河眼光子龙"], [], ["巨斧袭击者"], [], [], ["银河眼云笼"], []], [[8000, 8000], [3000], [1700]]),
      some ([["银河眼光子龙"], [], ["巨斧袭击者"], [], [], ["巨斧袭击者", "银河眼云笼"], []], [[8000, 8000], [3000], [1700]]), none,
      some ([["银河眼光波龙", "银河眼光子龙"], ["银河眼云笼"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [3000, 3000], [1700]]),
      none, none, none] := by decide +kernel

/-- 抒情歌鸲-天青石鹡鸰：特殊召唤成功时，从卡组把 1 张「抒情歌鸲」魔法·陷阱卡加入手卡，怪兽不能选，没有那样的卡时不行，通常召唤不行；
墓地的这张卡成为自己 1 只「抒情歌鸲」超量怪兽的超量素材（合唱小琉璃每有 1 个素材攻击力上升 500），按卡名 1 回合 1 次，别的超量怪兽不行 -/
theorem puzzle793_bird_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := lyriluscCelestineWagtail; let e := lyriluscEnsemblueRobin; let b := lyriluscBirdCall; let x := axeRaider;
    let w := [compulsoryEvacuationDevice.toSet];
    let s0 := fun (l : List SetCard) (h g d : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := d, spellTraps := l }
        { monsters := [x.toMonster], spellTraps := w }; let s := s0 [];
    let r := [Action.activate 0 (some (.grave .mine 0))] ++ p; let t := [Action.trigger 0 none] ++ p;
    let c := fun j => [Action.choose (some (.deck j false))];
    let g := fun i j => [Action.activateGrave i (some (.monster .mine j))];
    [see (s [monsterReborn] [k] [x, b] []) (r ++ t ++ c 1), see (s [monsterReborn] [k] [k, b] []) (r ++ t ++ c 0),
      see (s0 w [monsterReborn] [k] [x, x] []) (r ++ [.trigger 0 none]),
      see (s [k] [] [x, b] []) ([.summon 0 []] ++ p ++ [.trigger 0 none]),
      see (s [] [k] [] [m e [x]]) (g 0 0 ++ p), see (s [] [k, k] [] [m e []]) (g 0 0 ++ p ++ g 0 0),
      see (s [] [k] [] [m gauntletLauncher []]) (g 0 0)] =
    [some ([["抒情歌鸲-天青石鹡鸰"], [], ["巨斧袭击者"], [], ["抒情歌鸲-鸟鸣呼唤"], ["死者苏生"], []], [[8000, 8000], [200], [1700]]),
      none, none, none, some ([["抒情歌鸲-合唱小琉璃"], ["巨斧袭击者", "抒情歌鸲-天青石鹡鸰"], ["巨斧袭击者"], [], [], [], []], [[8000,
      8000], [1000], [1700]]), none, none] := by decide +kernel

/-! ## 残局 794：时间潜行者飞返

自己手卡有超量能量（取除自己场上 1 个超量素材，破坏对方 1 只表侧表示怪兽），场上有手甲射手（攻 2400，有 1 个超量素材；取除 1 个超量素材，破坏对方 1 只怪兽）
和时间潜行者·恒动上链员（攻 1900，没有超量素材，卡组没有卡，它自己的效果用不了），墓地有时间潜行者飞返（把墓地的这张卡除外，对方墓地 1 张卡变成自己 1 只「时间潜行者」超量怪兽的超量素材）；
对手场上有青眼白龙（攻 3000）和恶魔召唤（攻 2500），墓地有猎龙，基本分 4300。

猎龙变成恒动上链员的超量素材，拿它支付超量能量，手甲射手的超量素材留给它自己：2400 + 1900。 -/

def puzzle794 (lp : Nat) : State :=
  State.setup
    { hand := [xyzEnergy], grave := [timeThiefFlyback],
      monsters := [{ gauntletLauncher.toMonster with xyzMats := [(hyo, false)] }, timeThiefPerpetua.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster], grave := [hunterDragon] }

theorem puzzle794_line :
    (puzzle794 4300).isLethal [.activateGrave 0 (some (.monster .mine 1)) [], .pass, .pass,
      .choose (some (.grave .opp 0)), .activate 0 (some (.monster .opp 0)) [1], .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle794_wins : (puzzle794 4300).Wins := by win_search

theorem puzzle794_lp4301 : ¬ (puzzle794 4301).Wins := by no_win_search

/-- 时间潜行者·恒动上链员：以自己场上这张卡以外的 1 只超量怪兽为对象，从卡组选 1 张「时间潜行者」卡成为它的素材，陷阱卡也可以，马上能取除；别的卡不能选，卡组没有「时间潜行者」卡时不行；
自己、对方的怪兽、不是超量怪兽的不能作为对象，按卡名 1 回合 1 次，另一只也不能再用 -/
theorem puzzle794_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := timeThiefPerpetua; let w := timeThiefWinder; let f := timeThiefFlyback; let g := gauntletLauncher;
    let x := axeRaider;
    let s := fun (d : List Card) (a : List Monster) => State.setup { monsters := a, deck := d }
      { monsters := [blueEyesWhiteDragon.toMonster, m g []], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let q := fun i w j => [Action.quick i (some (.monster w j)) []];
    let c := fun j => p ++ [Action.choose (some (.deck j false))];
    [see (s [x, w] [m k [], m g []]) (q 0 .mine 1 ++ c 1), see (s [x, f] [m k [], m g [x]]) (q 0 .mine 1 ++ c 1),
      see (s [x, w] [m k [], m g []]) (q 0 .mine 1 ++ c 0), see (s [x, w] [m k [], m g []]) (q 0 .mine 0),
      see (s [x, w] [m k [], m g []]) (q 0 .opp 1), see (s [x] [m k [], m g []]) (q 0 .mine 1),
      see (s [w, f] [m k [], m k []]) (q 0 .mine 1 ++ c 0 ++ q 1 .mine 0),
      see (s [w] [m k [], x.toMonster]) (q 0 .mine 1),
      see (s [x, w] [m k [], m g []]) (q 0 .mine 1 ++ c 1 ++ [.ignite 1 [0] (some (.monster .opp 0))] ++ p)] =
    [some ([["时间潜行者·恒动上链员", "手甲射手"], ["时间潜行者·表冠操作员"], ["青眼白龙", "手甲射手"], [], [], [], []], [[8000, 8000], [1900,
      2400], [3000, 2400]]), some ([["时间潜行者·恒动上链员", "手甲射手"], ["巨斧袭击者", "时间潜行者飞返"], ["青眼白龙", "手甲射手"], [], [], [],
      []], [[8000, 8000], [1900, 2400], [3000, 2400]]), none, none, none, none, none, none,
      some ([["时间潜行者·恒动上链员", "手甲射手"], [], ["手甲射手"], [], [], ["时间潜行者·表冠操作员"], ["青眼白龙"]], [[8000, 8000], [1900,
      2400], [2400]])] := by decide +kernel

/-- 时间潜行者飞返：以自己 1 只「时间潜行者」超量怪兽为对象，从手卡或者卡组选 1 张「时间潜行者」卡成为它的素材；别的怪兽不能作为对象，手卡、卡组都没有时不能发动；
把墓地的这张卡除外，从对方墓地选 1 张卡成为它的素材，对方墓地没有卡时不行；卡的发动和墓地的效果合起来 1 回合 1 次，先用哪个都一样 -/
theorem puzzle794_trap_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := timeThiefPerpetua; let w := timeThiefWinder; let f := timeThiefFlyback; let g := gauntletLauncher;
    let x := axeRaider;
    let s := fun (h d g l : List Card) (a : List Monster) (t : List SetCard) => State.setup
      { hand := h, monsters := a, deck := d, grave := g, spellTraps := t }
      { monsters := [x.toMonster], grave := l, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let u := fun i j => [Action.activateSet i (some (.monster .mine j))];
    let v := [Action.activateGrave 0 (some (.monster .mine 0))];
    let c := fun r => p ++ [Action.choose (some r)]; let a := [m k [], m g []]; let q := battleOx;
    [see (s [x, w] [f] [] [] a [f.toSet]) (u 0 0 ++ c (.discard [1])),
      see (s [x, w] [f] [] [] a [f.toSet]) (u 0 0 ++ c (.deck 0 false)),
      see (s [x, w] [f] [] [] a [f.toSet]) (u 0 0 ++ c (.discard [0])), see (s [x, w] [f] [] [] a [f.toSet]) (u 0 1),
      see (s [x] [q] [] [] a [f.toSet]) (u 0 0), see (s [] [] [f] [x, q] a []) (v ++ c (.grave .opp 1)),
      see (s [] [] [f] [] a []) v, see (s [w] [] [] [x] a [f.toSet]) (u 0 0 ++ c (.discard [0]) ++ v),
      see (s [w] [] [f] [x] a [f.toSet]) (v ++ c (.grave .opp 0) ++ u 0 0)] =
    [some ([["时间潜行者·恒动上链员", "手甲射手"], ["时间潜行者·表冠操作员"], ["巨斧袭击者"], [], ["巨斧袭击者"], ["时间潜行者飞返"], []], [[8000, 8000],
      [1900, 2400], [1700]]), some ([["时间潜行者·恒动上链员", "手甲射手"], ["时间潜行者飞返"], ["巨斧袭击者"], [], ["巨斧袭击者",
      "时间潜行者·表冠操作员"], ["时间潜行者飞返"], []], [[8000, 8000], [1900, 2400], [1700]]), none, none, none,
      some ([["时间潜行者·恒动上链员", "手甲射手"], ["牛头人"], ["巨斧袭击者"], [], [], [], ["巨斧袭击者"]], [[8000, 8000], [1900, 2400],
      [1700]]), none, none, none] := by decide +kernel

/-- 时间潜行者·表冠操作员：取除自己场上 1 个超量素材（哪一只怪兽的、第几个都可以）作为代价，从手卡特殊召唤，1 回合 1 次，自己场上没有素材时不行，不能取除对方的；
召唤、特殊召唤成功时，从卡组把同名以外的 1 张「时间潜行者」卡加入手卡，怪兽也可以，同名的不能选 -/
theorem puzzle794_hand_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := timeThiefPerpetua; let w := timeThiefWinder; let f := timeThiefFlyback; let g := gauntletLauncher;
    let x := axeRaider;
    let s := fun (h d : List Card) (a b : List Monster) => State.setup { hand := h, monsters := a, deck := d }
      { monsters := b, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let r := fun i j => [Action.rise false i none [j]]; let t := [Action.trigger 0 none] ++ p;
    let c := fun j => [Action.choose (some (.deck j false))]; let z := x.toMonster;
    [see (s [w] [x, f] [m g [x, hyo]] []) (r 0 7 ++ p), see (s [w] [x, f] [m g [x, hyo]] []) (r 0 0 ++ p ++ t ++ c 1),
      see (s [w] [x, f, w] [m g [x]] []) (r 0 0 ++ p ++ t ++ c 2), see (s [w] [f] [m g []] []) (r 0 0),
      see (s [w] [f] [z] [m g [x]]) (r 0 0),
      see (s [w, w] [f] [m g [x, hyo]] []) (r 0 0 ++ p ++ [.pass] ++ p ++ r 0 0),
      see (s [w] [x, f] [z] []) ([.summon 0 []] ++ t ++ c 1),
      see (s [w] [f] [m g [], z, m k [x]] []) (r 0 2 ++ p)] =
    [some ([["手甲射手", "时间潜行者·表冠操作员"], ["巨斧袭击者"], [], [], [], ["冰"], []], [[8000, 8000], [2400, 1800], []]),
      some ([["手甲射手", "时间潜行者·表冠操作员"], ["冰"], [], [], ["时间潜行者飞返"], ["巨斧袭击者"], []], [[8000, 8000], [2400, 1800],
      []]), none, none, none, none, some ([["巨斧袭击者", "时间潜行者·表冠操作员"], [], [], [], ["时间潜行者飞返"], [], []], [[8000,
      8000], [1700, 1800], []]), some ([["手甲射手", "巨斧袭击者", "时间潜行者·恒动上链员", "时间潜行者·表冠操作员"], [], [], [], [],
      ["巨斧袭击者"], []], [[8000, 8000], [2400, 1700, 1900, 1800], []])] := by decide +kernel

/-- 电子龙·新星（密码 58069384）的替身：电子龙·无限重叠在它上面超量召唤。

导入不了（把手卡、场上的「电子龙」除外的诱发即时效果，被对方的效果送去墓地时从额外卡组特殊召唤），
这里只写卡名、数值和素材。 -/
def cyberDragonNova : Card :=
  { name := "电子龙·新星",
    kind := .monster
      { level := 0, atk := 2100, dfn := 1600, race := .machine, attr := .light,
        extra := some (.xyz 5 5 2 false { races := [.machine] }) },
    series := ["Cyber", "Cyber Dragon"] }

/-! ## 残局 795：电子龙·无限、超量输入

自己手卡有超量输入（对方 1 只攻击力在自己 1 只超量怪兽以下的怪兽变成那只超量怪兽的超量素材），场上有电子龙·无限（攻 2100，每有 1 个超量素材上升 200，现在有 1 个，攻 2300；
1 回合 1 次，场上 1 只表侧攻击表示的怪兽变成它的超量素材）和巨斧袭击者（攻 1700）；对手场上有青眼白龙（攻 3000）和恶魔召唤（攻 2500），基本分 4400。

电子龙·无限先吸收青眼白龙，攻击力到 2500，超量输入才能选恶魔召唤：2700 + 1700。 -/

def puzzle795 (lp : Nat) : State :=
  State.setup
    { hand := [xyzImport],
      monsters := [{ cyberDragonInfinity.toMonster with xyzMats := [(cyberDragonNova, false)] },
        axeRaider.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster] }

theorem puzzle795_line :
    (puzzle795 4400).isLethal [.ignite 0 [] (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.opp, true, 0⟩])), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle795_wins : (puzzle795 4400).Wins := by win_search

theorem puzzle795_lp4401 : ¬ (puzzle795 4401).Wins := by no_win_search

/-- 电子龙·无限：在自己场上的电子龙·新星上面重叠来超量召唤，1 回合 1 次，别的超量怪兽不行；每有 1 个超量素材攻击力上升 200；1 回合 1 次，场上 1 只表侧攻击表示的怪兽成为这张卡的素材，
对方的、自己的、有素材的都可以（它的素材去墓地），守备表示的、里侧表示的、这张卡自己不行 -/
theorem puzzle795_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := cyberDragonInfinity; let n := cyberDragonNova; let x := axeRaider; let y := hyo;
    let w := blueEyesWhiteDragon;
    let s := fun (a b : List Monster) => State.setup { monsters := a, extra := [k, k] }
      { monsters := b, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let o := fun i => [Action.extraSummon 0 [i] false .main];
    let i := fun w j => [Action.ignite 0 [] (some (.monster w j))];
    let d := w.toMonster .defense; let z := m gauntletLauncher [y];
    [see (s [m n [x, y]] [w.toMonster]) (o 0), see (s [m n [], m n []] [w.toMonster]) (o 0 ++ p ++ o 0),
      see (s [m gauntletLauncher []] [w.toMonster]) (o 0), see (s [m k [x]] [w.toMonster, z]) (i .opp 0 ++ p),
      see (s [m k [x]] [w.toMonster, z]) (i .opp 1 ++ p), see (s [m k [x]] [d]) (i .opp 0),
      see (s [m k [x]] [w.toMonster .faceDown]) (i .opp 0), see (s [m k [x]] [w.toMonster]) (i .mine 0),
      see (s [m k [x], x.toMonster] [w.toMonster]) (i .mine 1 ++ p),
      see (s [m k [x]] [w.toMonster, z]) (i .opp 0 ++ p ++ i .opp 0)] =
    [some ([["电子龙·无限"], ["巨斧袭击者", "冰", "电子龙·新星"], ["青眼白龙"], [], [], [], []], [[8000, 8000], [2700], [3000]]),
      none, none, some ([["电子龙·无限"], ["巨斧袭击者", "青眼白龙"], ["手甲射手"], ["冰"], [], [], []], [[8000, 8000], [2500],
      [2400]]), some ([["电子龙·无限"], ["巨斧袭击者", "手甲射手"], ["青眼白龙"], [], [], [], ["冰"]], [[8000, 8000], [2500],
      [3000]]), none, none, none, some ([["电子龙·无限"], ["巨斧袭击者", "巨斧袭击者"], ["青眼白龙"], [], [], [], []], [[8000,
      8000], [2500], [3000]]), none] := by decide +kernel

/-- 电子龙·无限：卡的效果发动时，取除 1 个超量素材，那个发动无效并破坏，对方的陷阱卡、手卡的怪兽（D.D.乌鸦）、自己的卡都可以，1 回合 1 次；没有素材时不行 -/
theorem puzzle795_negate_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := cyberDragonInfinity; let x := axeRaider; let y := hyo; let w := blueEyesWhiteDragon;
    let r := raigekiBreak;
    let t := [r.toSet, compulsoryEvacuationDevice.toSet];
    let s0 := fun (a : List SetCard) (l h : List Card) => State.setup
      { hand := h, monsters := [m k l], grave := [x], spellTraps := a }
      { hand := [y, dDCrow], monsters := [w.toMonster, x.toMonster], spellTraps := t }; let s := s0 [];
      let b := s0 [mysticalSpaceTyphoon.toSet];
    let u := [Action.activate 0 (some (.monster .opp 0))];
    let v := [Action.activateSet 0 (some (.monster .mine 0)) [0]];
    let q := fun j => [Action.quick 0 none [j]]; let h := soulTaker;
    [see (s [x, y] [h]) (u ++ v ++ p), see (s [x, y] [h]) (u ++ v ++ q 1 ++ p), see (b [] [h]) (u ++ v ++ q 0),
      see (s [x, y] [h]) (u ++ [.pass, .quick 0 none [0]]),
      see (s [x, y] [monsterReborn])
        ([.activate 0 (some (.grave .mine 0)), .activate 1 (some (.grave .mine 0))] ++ q 0 ++ p),
      see (b [x, y] [h, h]) (u ++ v ++ q 1 ++ p ++ u ++ [.activateSet 0 (some (.monster .mine 0))] ++ q 0)] =
    [some ([[], [], ["巨斧袭击者"], [], [], ["巨斧袭击者", "电子龙·无限", "巨斧袭击者", "冰", "灵魂捕获者"], ["冰", "雷破", "青眼白龙"]], [[8000,
      9000], [], [1700]]), some ([["电子龙·无限"], ["巨斧袭击者"], ["巨斧袭击者"], [], [], ["巨斧袭击者", "冰", "灵魂捕获者"], ["冰", "雷破",
      "青眼白龙"]], [[8000, 9000], [2300], [1700]]), none, some ([["电子龙·无限"], ["冰"], ["青眼白龙", "巨斧袭击者"], [], [],
      ["巨斧袭击者", "巨斧袭击者"], []], [[8000, 8000], [2300], [3000, 1700]]), some ([["电子龙·无限", "巨斧袭击者"], ["冰"],
      ["青眼白龙", "巨斧袭击者"], [], [], ["巨斧袭击者", "死者苏生"], ["D.D.乌鸦"]], [[8000, 8000], [2300, 1700], [3000, 1700]]),
      none] := by decide +kernel

/-- 超量输入：以自己 1 只表侧表示的超量怪兽和对方 1 只表侧表示的怪兽为对象，对方的怪兽的攻击力要在自己的以下（一样高也可以，用禁忌的圣杯加过的也算），它成为那只超量怪兽的素材，它自己的素材去墓地；
守备表示的也可以，里侧表示的、攻击力更高的不行，自己的怪兽不是超量怪兽时不行，1 回合 1 张；自己的怪兽在连锁中离开了场上的话什么也不发生 -/
theorem puzzle795_import_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := xyzImport; let g := gauntletLauncher; let x := axeRaider; let w := blueEyesWhiteDragon; let y := hyo;
    let s := fun (h : List Card) (a b : List Monster) => State.setup { hand := h, monsters := a }
      { monsters := b, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let u := fun i j => [Action.activate 0 (some (.cards [⟨.mine, true, i⟩, ⟨.opp, true, j⟩]))];
    let q := leotron.toMonster;
    [see (s [k] [m g []] [q]) (u 0 0 ++ p), see (s [k] [m g [x]] [w.toMonster, m tornadoDragon [y]]) (u 0 1 ++ p),
      see (s [k] [m g []] [w.toMonster]) (u 0 0), see (s [k] [m g []] [m g []]) (u 0 0 ++ p),
      see (s [k] [m g []] [x.toMonster .faceDown]) (u 0 0), see (s [k] [m g []] [x.toMonster .defense]) (u 0 0 ++ p),
      see (s [k] [w.toMonster] [q]) (u 0 0), see (s [k, k] [m g []] [q, x.toMonster]) (u 0 0 ++ p ++ u 0 0),
      see (s [k] [m g []] [q]) (u 0 0 ++ [.activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s [forbiddenChalice, k] [m g []] [x.toMonster, summonedSkull.toMonster])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ u 0 1 ++ p)] =
    [some ([["手甲射手"], ["骑狮机兽"], [], [], [], ["超量输入"], []], [[8000, 8000], [2400], []]), some ([["手甲射手"],
      ["巨斧袭击者", "龙卷龙"], ["青眼白龙"], [], [], ["超量输入"], ["冰"]], [[8000, 8000], [2400], [3000]]), none,
      some ([["手甲射手"], ["手甲射手"], [], [], [], ["超量输入"], []], [[8000, 8000], [2400], []]), none, some ([["手甲射手"],
      ["巨斧袭击者"], [], [], [], ["超量输入"], []], [[8000, 8000], [2400], []]), none, none, some ([[], [], ["骑狮机兽"],
      [], [], ["超量输入"], ["强制脱出装置"]], [[8000, 8000], [], [2000]]), some ([["手甲射手"], ["恶魔召唤"], ["巨斧袭击者"], [], [],
      ["禁忌的圣杯", "超量输入"], []], [[8000, 8000], [2800], [1700]])] := by decide +kernel

/-! ## 残局 796：升阶魔法-异晶人的魔力

自己手卡有升阶魔法-异晶人的魔力（自己 1 只超量怪兽上面重叠种族相同、高 1 阶的「混沌No.」怪兽，那之后把对方场上 1 个超量素材变成它的素材），场上有袭击队骑士（4 阶，战士族，攻 2000）
和巨斧袭击者（攻 1700），额外卡组有混沌No.39 希望皇 霍普雷V（5 阶，战士族，攻 2600；有「希望皇」怪兽在作为超量素材时，取除 1 个超量素材，破坏对方 1 只怪兽，给与对方它的攻击力数值的伤害）；
对手场上有另一只霍普雷V（超量素材是 No.39 希望皇 霍普）和青眼白龙（攻 3000），基本分 4700。

夺来对方的希望皇 霍普，自己的霍普雷V 才有破坏的效果；破坏青眼白龙，再和对方的霍普雷V 相杀：3000 + 1700。 -/

def puzzle796 (lp : Nat) : State :=
  State.setup
    { hand := [rankUpMagicBariansForce], monsters := [raidersKnight.toMonster, axeRaider.toMonster],
      extra := [numberC39UtopiaRayV] }
    { lp, monsters := [{ numberC39UtopiaRayV.toMonster with xyzMats := [(number39Utopia, false)] },
        blueEyesWhiteDragon.toMonster] }

theorem puzzle796_line :
    (puzzle796 4700).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main)), .choose (some (.mats [] [0] none)),
      .ignite 1 [0] (some (.monster .opp 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle796_wins : (puzzle796 4700).Wins := by win_search

theorem puzzle796_lp4701 : ¬ (puzzle796 4701).Wins := by no_win_search

/-- 升阶魔法-幻影骑士团的出击：自己 1 只没有超量素材的暗属性超量怪兽上面重叠高 1 阶的暗属性怪兽，这张卡也成为素材，新的怪兽马上能用效果；有素材的、不是暗属性的不行，只能在主要阶段发动；
把墓地的这张卡除外，手卡 1 只「幻影骑士团」怪兽成为自己 1 只暗属性超量怪兽的素材，别的怪兽不能选，手卡没有时、不是暗属性的不行 -/
theorem puzzle796_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := thePhantomKnightsRankUpMagicLaunch; let d := darkRebellionXyzDragon; let a := adreusKeeperOfArmageddon;
    let f := thePhantomKnightsOfFragileArmor; let b := thePhantomKnightsOfSilentBoots; let x := axeRaider;
    let s := fun (h g : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := l, extra := [a, sharkFortress], grave := g }
      { monsters := [x.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let u := [Action.activate 0 (some (.monster .mine 0))];
    let c := fun i => p ++ [Action.choose (some (.fusion i [] [] false .main))];
    let v := [Action.activateGrave 0 (some (.monster .mine 0))];
    let t := fun i => p ++ [Action.choose (some (.discard [i]))];
    [see (s [k] [] [m d []]) (u ++ c 0), see (s [k] [] [m d []]) (u ++ c 1), see (s [k] [] [m d [x]]) u,
      see (s [k] [] [m fairyCheerGirl []]) u, see (s [k] [] [m d []]) ([.toBattle] ++ p ++ u),
      see (s [k] [] [m d []]) (u ++ c 0 ++ [.ignite 0 [1] (some (.monster .opp 0))] ++ p),
      see (s [x, f, b] [k] [m d []]) (v ++ t 2), see (s [x, f, b] [k] [m d []]) (v ++ t 0),
      see (s [x] [k] [m d []]) v,
      see (s [f] [k] [m fairyCheerGirl []]) v] =
    [some ([["终焉守护者 阿德琉斯"], ["暗叛逆超量龙", "升阶魔法-幻影骑士团的出击"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [2600],
      [1700]]), some ([["鲨鱼要塞"], ["暗叛逆超量龙", "升阶魔法-幻影骑士团的出击"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [2400],
      [1700]]), none, none, none, some ([["终焉守护者 阿德琉斯"], ["暗叛逆超量龙"], [], [], [], ["升阶魔法-幻影骑士团的出击"], ["巨斧袭击者"]],
      [[8000, 8000], [2600], []]), some ([["暗叛逆超量龙"], ["幻影骑士团 无声靴"], ["巨斧袭击者"], [], ["巨斧袭击者", "幻影骑士团 脆铠甲"], [],
      []], [[8000, 8000], [2500], [1700]]), none, none, none] := by decide +kernel

/-- 升阶魔法-异晶人的魔力：自己 1 只超量怪兽上面重叠种族相同、高 1 阶的「混沌No.」「混沌超量」怪兽，那之后把对方场上的 1 个超量素材变成那只怪兽的素材（对方没有素材的话就不处理）；
种族不同的不行，超量怪兽以外的不能作为对象；夺来的素材的持有者还是对方，取除时去对方的墓地 -/
theorem puzzle796_barian_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := rankUpMagicBariansForce; let u := number39Utopia; let v := numberC39UtopiaRayV;
    let g := cXyzMechquippedDjinnAngeneral;
    let x := axeRaider; let y := hyo; let z := battleOx; let h := gauntletLauncher; let d := m number25ForceFocus [];
    let e := heroicChampionExcalibur;
    let s := fun (a b : List Monster) => State.setup { hand := [k], monsters := a, extra := [v, g] }
      { monsters := b, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let o := fun i => [Action.activate 0 (some (.monster .mine 0))]
      ++ p ++ [Action.choose (some (.fusion i [] [] false .main))];
    let c := fun j => [Action.choose (some (.mats [] [j]))]; let q := [m h [x, y], m h [z]];
    [see (s [m e [u]] [d]) (o 0), see (s [m e [u]] q) (o 0 ++ c 7), see (s [m e [u]] q) (o 0 ++ c 1),
      see (s [m e [u]] q) (o 0 ++ c 0 ++ [.ignite 0 [2] (some (.monster .opp 0))] ++ p),
      see (s [m e [u]] q) (o 1), see (s [m mechquippedAngineer [x]] q) (o 1 ++ c 0),
      see (s [m e [u]] q) (o 0 ++ c 14), see (s [x.toMonster] q) [.activate 0 (some (.monster .mine 0))]] =
    [some ([["混沌No.39 希望皇 霍普雷V"], ["No.39 希望皇 霍普", "英豪冠军 断钢剑王"], ["No.25 重装光学摄影机 焦点之力"], [], [],
      ["升阶魔法-异晶人的魔力"], []], [[8000, 8000], [2600], [2800]]), some ([["混沌No.39 希望皇 霍普雷V"], ["No.39 希望皇 霍普",
      "英豪冠军 断钢剑王", "冰"], ["手甲射手", "手甲射手"], ["巨斧袭击者", "牛头人"], [], ["升阶魔法-异晶人的魔力"], []], [[8000, 8000], [2600],
      [2400, 2400]]), some ([["混沌No.39 希望皇 霍普雷V"], ["No.39 希望皇 霍普", "英豪冠军 断钢剑王", "牛头人"], ["手甲射手", "手甲射手"],
      ["巨斧袭击者", "冰"], [], ["升阶魔法-异晶人的魔力"], []], [[8000, 8000], [2600], [2400, 2400]]),
      some ([["混沌No.39 希望皇 霍普雷V"], ["No.39 希望皇 霍普", "英豪冠军 断钢剑王"], ["手甲射手"], ["牛头人"], [], ["升阶魔法-异晶人的魔力"],
      ["巨斧袭击者", "手甲射手", "冰"]], [[8000, 5600], [2600], [2400]]), none, some ([["混沌超量 机装魔人 引擎天将"], ["巨斧袭击者",
      "机装天使 引擎天兵", "巨斧袭击者"], ["手甲射手", "手甲射手"], ["冰", "牛头人"], [], ["升阶魔法-异晶人的魔力"], []], [[8000, 8000], [2600],
      [2400, 2400]]), none, none] := by decide +kernel

/-! ## 残局 797：叠光吞噬者、超量复仇

自己手卡有超量复仇（对方场上有持有超量素材的怪兽时，特殊召唤自己墓地 1 只超量怪兽，那之后把对方场上 1 个超量素材变成它的素材），场上有巨斧袭击者（攻 1700），
墓地有叠光吞噬者（把墓地的这张卡除外，对方场上 1 个超量素材变成自己 1 只超量怪兽的素材）和手甲射手（攻 2400；取除 1 个超量素材，破坏对方 1 只怪兽）；
对手场上有觉醒的勇士 魔蜥义豪（攻 2950，有 2 个超量素材）和青眼白龙（攻 3000），基本分 4100。

2 个超量素材都要夺过来，再破坏魔蜥义豪；先破坏它的话剩下的素材就去墓地了：2400 + 1700。 -/

def puzzle797 (lp : Nat) : State :=
  State.setup
    { hand := [xyzRevenge], monsters := [axeRaider.toMonster],
      grave := [overlayEater, { gauntletLauncher with proper := true }] }
    { lp, monsters := [{ gagagigoTheRisen.toMonster with xyzMats := [(hyo, false), (petitDragon, false)] },
        blueEyesWhiteDragon.toMonster] }

theorem puzzle797_line :
    (puzzle797 4100).isLethal [.activate 0 (some (.grave .mine 1)), .pass, .pass,
      .choose (some (.mats [] [0] none)), .activateGrave 0 none [], .pass, .pass,
      .choose (some (.mats [] [0] (some 1))), .ignite 1 [0] (some (.monster .opp 0)), .pass, .pass,
      .ignite 1 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle797_wins : (puzzle797 4100).Wins := by win_search

theorem puzzle797_lp4101 : ¬ (puzzle797 4101).Wins := by no_win_search

/-- 叠光吞噬者：把墓地的这张卡除外，选对方场上的 1 个超量素材变成自己 1 只表侧表示的超量怪兽的素材，两样都是结算时选，1 回合可以用几张；不是超量怪兽的不能选；
对方没有素材时、自己没有表侧表示的超量怪兽时不行 -/
theorem puzzle797_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := overlayEater; let g := gauntletLauncher; let x := axeRaider; let y := hyo; let z := battleOx;
    let s := fun (l : List Card) (a b : List Monster) => State.setup { monsters := a, grave := l }
      { monsters := b, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let u := fun i => [Action.activateGrave i none];
    let c := fun j i => p ++ [Action.choose (some (.mats [] [j] (some i)))];
    let q := [m g [x, y], m tornadoDragon [z]];
    [see (s [k] [m g []] q) (u 0 ++ c 0 0), see (s [k] [z.toMonster, m g [x], m g []] q) (u 0 ++ c 1 2),
      see (s [k] [z.toMonster, m g [x]] q) (u 0 ++ c 7 0), see (s [k, k] [m g []] q) (u 0 ++ c 0 0 ++ u 0 ++ c 0 0),
      see (s [k] [m g [x]] [m g [], z.toMonster]) (u 0), see (s [k] [z.toMonster] q) (u 0),
      see (s [k] [{ m g [] with pos := .faceDown }] q) (u 0)] =
    [some ([["手甲射手"], ["巨斧袭击者"], ["手甲射手", "龙卷龙"], ["冰", "牛头人"], [], [], []], [[8000, 8000], [2400], [2400,
      2100]]), some ([["牛头人", "手甲射手", "手甲射手"], ["巨斧袭击者", "牛头人"], ["手甲射手", "龙卷龙"], ["巨斧袭击者", "冰"], [], [], []],
      [[8000, 8000], [1700, 2400, 2400], [2400, 2100]]), none, some ([["手甲射手"], ["巨斧袭击者", "冰"], ["手甲射手", "龙卷龙"],
      ["牛头人"], [], [], []], [[8000, 8000], [2400], [2400, 2100]]), none, none, none] := by decide +kernel

/-- 超量复仇：对方场上有持有超量素材的表侧表示的超量怪兽时才能发动，特殊召唤自己墓地 1 只超量怪兽，那之后把对方场上的 1 个超量素材变成它的素材，马上能取除（去对方的墓地）；
不是超量怪兽的、没有正规超量召唤过的不行；对方的怪兽没有素材、是里侧表示的时候，没有空的怪兽区时不能发动，1 回合 1 张 -/
theorem puzzle797_revenge_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := xyzRevenge; let g := { gauntletLauncher with proper := true }; let x := axeRaider; let y := hyo;
    let z := battleOx;
    let s := fun (l : List Card) (a b : List Monster) => State.setup { hand := [k, k], monsters := a, grave := l }
      { monsters := b, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let u := fun i => [Action.activate 0 (some (.grave .mine i))];
    let c := fun j => p ++ [Action.choose (some (.mats [] [j]))];
    let q := [m gauntletLauncher [x, y], m tornadoDragon [z]]; let r := x.toMonster;
    [see (s [x, g] [] q) (u 1 ++ c 7),
      see (s [x, g] [] q) (u 1 ++ c 0 ++ [.ignite 0 [0] (some (.monster .opp 0))] ++ p),
      see (s [x, g] [] q) (u 0), see (s [gauntletLauncher] [] q) (u 0),
      see (s [g] [] [m gauntletLauncher [], r]) (u 0),
      see (s [g] [] [{ m gauntletLauncher [x] with pos := .faceDown }, r]) (u 0),
      see (s [g, g] [] q) (u 0 ++ c 0 ++ u 0),
      see (s [g] [r, r, r, r, r] q) (u 0)] =
    [some ([["手甲射手"], ["冰"], ["手甲射手", "龙卷龙"], ["巨斧袭击者", "牛头人"], ["超量复仇"], ["巨斧袭击者", "超量复仇"], []], [[8000, 8000],
      [2400], [2400, 2100]]), some ([["手甲射手"], [], ["龙卷龙"], ["牛头人"], ["超量复仇"], ["巨斧袭击者", "超量复仇"], ["巨斧袭击者",
      "手甲射手", "冰"]], [[8000, 8000], [2400], [2100]]), none, none, none, none, none, none] := by decide +kernel

/-! ## 残局 798：超量礼物

自己手卡有超量礼物（自己场上有 2 只以上超量怪兽时，取除自己场上 2 个超量素材，抽 2 张卡），场上有手甲射手（攻 2400，有 1 个超量素材；取除 1 个超量素材，破坏对方 1 只怪兽）
和宝石骑士·珍珠（攻 2600，有 1 个超量素材），卡组最上面是叠光再生（这张卡成为场上 1 只超量怪兽的超量素材）和火球（500 伤害）；对手场上有青眼白龙（攻 3000），基本分 5500。

手甲射手的效果不能先用，不然超量素材不够 2 个；抽到的叠光再生再让它有 1 个超量素材：2400 + 2600 + 500。 -/

def puzzle798 (lp : Nat) : State :=
  State.setup
    { hand := [xyzGift], deck := [overlayRegen, hinotama],
      monsters := [{ gauntletLauncher.toMonster with xyzMats := [(hyo, false)] },
        { gemKnightPearl.toMonster with xyzMats := [(petitDragon, false)] }] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle798_line :
    (puzzle798 5500).isLethal [.activate 0 none, .pass, .pass, .choose (some (.mats [0, 1] [] none)),
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 none, .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle798_wins : (puzzle798 5500).Wins := by win_search

theorem puzzle798_lp5501 : ¬ (puzzle798 5501).Wins := by no_win_search

/-- 超量能量：取除自己场上 1 个超量素材作为代价，破坏对方 1 只表侧表示怪兽，里侧表示的不行，自己没有素材时不行。
超量礼物：自己场上有 2 只以上表侧表示的超量怪兽才能发动，取除自己场上 2 个超量素材（1 只怪兽的 2 个、2 只怪兽的各 1 个都可以，不能少），抽 2 张卡；
素材不够 2 个时、超量怪兽不够 2 只（里侧表示的不算）时、卡组不够 2 张时不行 -/
theorem puzzle798_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := xyzEnergy; let e := xyzGift; let g := gauntletLauncher; let x := axeRaider; let y := hyo;
    let z := battleOx;
    let l := [cosmoQueen.toMonster, x.toMonster .faceDown, m g [z]];
    let s := fun (c : Card) (d : List Card) (a : List Monster) => State.setup
      { hand := [c], monsters := a, deck := d }
      { monsters := l, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let u := fun i j => [Action.activate 0 (some (.monster .opp i)) [j]]; let v := [Action.activate 0 none];
    let c := fun l => p ++ [Action.choose (some (.mats l []))]; let d := [haniwa, x, y];
    let f := { m g [x] with pos := .faceDown };
    [see (s k [] [z.toMonster, m g [x, y]]) (u 0 8 ++ p), see (s k [] [m g [x]]) (u 1 0),
      see (s k [] [m g []]) (u 0 0),
      see (s e d [m g [x, y], m g [z]]) (v ++ c [0, 1]), see (s e d [m g [x, y], m g [z]]) (v ++ c [0, 7]),
      see (s e d [m g [x, y], m g [z]]) (v ++ c [7]), see (s e d [m g [x], m g []]) v,
      see (s e d [m g [x, y], z.toMonster]) v,
      see (s e d [m g [x, y], f]) v, see (s e [x] [m g [x, y], m g [z]]) v] =
    [some ([["牛头人", "手甲射手"], ["巨斧袭击者"], ["巨斧袭击者", "手甲射手"], ["牛头人"], [], ["冰", "超量能量"], ["宇宙女王"]], [[8000,
      8000], [1700, 2400], [1700, 2400]]), none, none, some ([["手甲射手", "手甲射手"], ["冰"], ["宇宙女王", "巨斧袭击者",
      "手甲射手"], ["牛头人"], ["埴轮", "巨斧袭击者"], ["巨斧袭击者", "牛头人", "超量礼物"], []], [[8000, 8000], [2400, 2400], [2900,
      1700, 2400]]), some ([["手甲射手", "手甲射手"], ["牛头人"], ["宇宙女王", "巨斧袭击者", "手甲射手"], ["牛头人"], ["埴轮", "巨斧袭击者"],
      ["巨斧袭击者", "冰", "超量礼物"], []], [[8000, 8000], [2400, 2400], [2900, 1700, 2400]]), none, none, none, none,
      none] := by decide +kernel

/-- 皇之波动：取除自己场上 1 个超量素材作为代价，现在自己场上表侧表示的超量怪兽这回合不会被效果破坏（黑洞只破坏别的怪兽），后来特殊召唤的超量怪兽没有这个保护，战斗破坏不管；
自己没有素材时、超量怪兽是里侧表示的时候不行 -/
theorem puzzle798_trap_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := utopianAura; let g := gauntletLauncher; let x := axeRaider; let y := hyo; let z := battleOx;
    let s := fun (h : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := [{ g with proper := true }], spellTraps := [k.toSet] }
      { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let u := fun j => [Action.activateSet 0 none [j]]; let d := [Action.activate 0 none] ++ p;
    let a := [m g [x, y], z.toMonster];
    [see (s [darkHole] a) d, see (s [darkHole] a) (u 7 ++ p ++ d), see (s [darkHole] [m g [], z.toMonster]) (u 0),
      see (s [darkHole, monsterReborn] a) (u 0 ++ p ++ [.activate 1 (some (.grave .mine 0))] ++ p ++ d),
      see (s [darkHole] [{ m g [x] with pos := .faceDown }, z.toMonster]) (u 0),
      see (s [] a) (u 0 ++ p ++ [.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p)] =
    [some ([[], [], [], [], [], ["手甲射手", "手甲射手", "牛头人", "巨斧袭击者", "冰", "黑洞"], ["青眼白龙"]], [[8000, 8000], [], []]),
      some ([["手甲射手"], ["巨斧袭击者"], [], [], [], ["手甲射手", "冰", "皇之波动", "牛头人", "黑洞"], ["青眼白龙"]], [[8000, 8000],
      [2400], []]), none, some ([["手甲射手"], ["冰"], [], [], [], ["巨斧袭击者", "皇之波动", "死者苏生", "牛头人", "手甲射手", "黑洞"],
      ["青眼白龙"]], [[8000, 8000], [2400], []]), none, some ([["牛头人"], [], ["青眼白龙"], [], [], ["手甲射手", "巨斧袭击者",
      "皇之波动", "手甲射手", "冰"], []], [[7400, 8000], [1700], [3000]])] := by decide +kernel

/-- 超量阻挡：对方把怪兽的效果发动时（手卡的 D.D.乌鸦、场上的十二兽 龙枪都可以），取除自己场上 1 个超量素材作为代价，那个发动无效并破坏；
没有素材时、对方发动的是陷阱卡时、自己的怪兽的效果发动时不行 -/
theorem puzzle798_block_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := xyzBlock; let g := gauntletLauncher; let x := axeRaider; let y := hyo; let z := battleOx;
    let d := zoodiacDrident;
    let s0 := fun (t : List SetCard) (h : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := [x], spellTraps := k.toSet :: t }
      { hand := [dDCrow], monsters := [m d [zoodiacBroadbull, z]], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let s := s0 []; let l := s0 [mysticalSpaceTyphoon.toSet];
    let r := [Action.activate 0 (some (.grave .mine 0))]; let c := [Action.activate 0 (some (.grave .mine 0))];
    let q := fun i => [Action.quick 0 (some (.monster .mine i)) [0]]; let b := [Action.activateSet 0 none [0]];
    let a := m g [x, y]; let h := monsterReborn;
    [see (s [h] [a]) (r ++ c ++ p), see (s [h] [a]) (r ++ c ++ b ++ p), see (s [h] [a]) (r ++ q 0 ++ b ++ p),
      see (l [h] [m g []]) (r ++ q 0 ++ b), see (l [h] [a]) (r ++ [.activateSet 0 (some (.monster .mine 0))] ++ b),
      see (s [h] [a]) ([.ignite 0 [0] (some (.monster .opp 0)), .pass] ++ b)] =
    [some ([["手甲射手"], ["巨斧袭击者", "冰"], ["十二兽 龙枪"], ["十二兽 牛犄", "牛头人"], [], ["死者苏生"], ["D.D.乌鸦"]], [[8000, 8000],
      [2400], [0]]), some ([["手甲射手", "巨斧袭击者"], ["冰"], ["十二兽 龙枪"], ["十二兽 牛犄", "牛头人"], [], ["巨斧袭击者", "超量阻挡",
      "死者苏生"], ["D.D.乌鸦"]], [[8000, 8000], [2400, 1700], [0]]), some ([["手甲射手", "巨斧袭击者"], ["冰"], [], [], [],
      ["巨斧袭击者", "超量阻挡", "死者苏生"], ["十二兽 牛犄", "十二兽 龙枪", "牛头人"]], [[8000, 8000], [2400, 1700], []]), none, none,
      none] := by decide +kernel

/-! ## 残局 799：太空旋风、电击栗子

自己手卡有太空旋风（取除场上 1 个超量素材），场上有恶魔召唤（攻 2500）和电击栗子（攻 300；取除场上 1 只超量怪兽的 1 个超量素材，从卡组特殊召唤 1 只「电击栗子」），卡组有 1 只电击栗子；
对手场上有扫兴书呆魔术师（攻 2100，每有 1 个超量素材上升 200，现在有 2 个，攻 2500），基本分 1000。

2 个超量素材都取除，扫兴书呆魔术师的攻击力回到 2100：400 + 300 + 300。 -/

def puzzle799 (lp : Nat) : State :=
  State.setup
    { hand := [spaceCyclone], deck := [kurivolt], monsters := [summonedSkull.toMonster, kurivolt.toMonster] }
    { lp, monsters := [{ downerdMagician.toMonster with xyzMats := [(geminiElf, false), (darkMagician, false)] }] }

theorem puzzle799_line :
    (puzzle799 1000).isLethal [.activate 0 none, .pass, .pass, .choose (some (.mats [] [0] none)),
      .ignite 1 [] (some (.monster .opp 0)), .pass, .pass, .choose (some (.mats [] [0] none)),
      .choose (some (.deck 0 false)), .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle799_wins : (puzzle799 1000).Wins := by win_search

theorem puzzle799_lp1001 : ¬ (puzzle799 1001).Wins := by no_win_search

/-- 太空旋风：取除场上 1 个超量素材，对方的、自己的、里侧表示的怪兽的都可以，只能取除 1 个（电子龙·无限少 1 个素材，攻击力就少 200）；叠光猫头鹰：1 回合 1 次，支付 600 基本分，效果一样；
场上没有超量素材时、基本分不够时不能发动 -/
theorem puzzle799_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := spaceCyclone; let o := overlayOwl; let g := gauntletLauncher; let x := axeRaider; let y := hyo;
    let z := battleOx;
    let s := fun (n : Nat) (h : List Card) (a b : List Monster) => State.setup { lp := n, hand := h, monsters := a }
      { monsters := b, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let u := [Action.activate 0 none]; let c := fun a b => p ++ [Action.choose (some (.mats a b))];
    let v := [Action.ignite 0 [] none];
    let a := [o.toMonster, m g [z]]; let b := [m cyberDragonInfinity [x, y], z.toMonster];
    [see (s 1000 [k] a b) (u ++ c [] [7]), see (s 1000 [k] a b) (u ++ c [1] []),
      see (s 1000 [k] a b) (u ++ c [1] [0]),
      see (s 1000 [k] [o.toMonster] [m g []]) u,
      see (s 1000 [k] [o.toMonster] [{ m g [x] with pos := .faceDown }]) (u ++ c [] [0]),
      see (s 1000 [] a b) (v ++ c [] [0]), see (s 1000 [] a b) (v ++ c [1] []), see (s 599 [] a b) v,
      see (s 9000 [] a b) (v ++ c [] [0] ++ v), see (s 1000 [] [o.toMonster] [m g []]) v] =
    [some ([["叠光猫头鹰", "手甲射手"], ["牛头人"], ["电子龙·无限", "牛头人"], ["巨斧袭击者"], [], ["太空旋风"], ["冰"]], [[1000, 8000], [800,
      2400], [2300, 1700]]), some ([["叠光猫头鹰", "手甲射手"], [], ["电子龙·无限", "牛头人"], ["巨斧袭击者", "冰"], [], ["牛头人",
      "太空旋风"], []], [[1000, 8000], [800, 2400], [2500, 1700]]), none, none, some ([["叠光猫头鹰"], [], ["手甲射手"], [],
      [], ["太空旋风"], ["巨斧袭击者"]], [[1000, 8000], [800], [2400]]), some ([["叠光猫头鹰", "手甲射手"], ["牛头人"], ["电子龙·无限",
      "牛头人"], ["冰"], [], [], ["巨斧袭击者"]], [[400, 8000], [800, 2400], [2300, 1700]]), some ([["叠光猫头鹰", "手甲射手"],
      [], ["电子龙·无限", "牛头人"], ["巨斧袭击者", "冰"], [], ["牛头人"], []], [[400, 8000], [800, 2400], [2500, 1700]]), none,
      none, none] := by decide +kernel

/-- 电击栗子：以场上 1 只持有超量素材的超量怪兽为对象，取除它的 1 个素材，从卡组特殊召唤 1 只「电击栗子」，对方的、自己的都可以，没有「1 回合 1 次」；
别的怪兽、没有素材的不能作为对象，卡组没有「电击栗子」时、没有空的怪兽区时不能发动；对象在连锁中离开了场上的话不特殊召唤 -/
theorem puzzle799_kuri_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := kurivolt; let g := gauntletLauncher; let x := axeRaider; let y := hyo; let z := x.toMonster;
    let s := fun (d : List Card) (a b : List Monster) => State.setup { monsters := a, deck := d }
      { monsters := b, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let i := fun j w t => [Action.ignite j [] (some (.monster w t))];
    let c := fun a b => p ++ [Action.choose (some (.mats a b))];
    let d := fun i => [Action.choose (some (.deck i false))]; let b := [z, m g [x, y]];
    [see (s [x, k, k] [k.toMonster] b) (i 0 .opp 1 ++ c [] [8] ++ d 1),
      see (s [x, k, k] [k.toMonster] b) (i 0 .opp 1 ++ c [] [8] ++ d 1 ++ i 1 .opp 1 ++ c [] [1] ++ d 1),
      see (s [k] [k.toMonster, m g [y]] b) (i 0 .mine 1 ++ c [1] [] ++ d 0), see (s [x] [k.toMonster] b) (i 0 .opp 1),
      see (s [k] [k.toMonster] b) (i 0 .opp 0), see (s [k] [k.toMonster] [m g [], z]) (i 0 .opp 0),
      see (s [k] [k.toMonster, z, z, z, z] b) (i 0 .opp 1),
      see (s [x, k] [k.toMonster] b) (i 0 .opp 1 ++ c [] [1] ++ d 0),
      see (s [k] [k.toMonster] b) (i 0 .opp 1 ++ [.activateSet 0 (some (.monster .mine 0))] ++ c [] [1] ++ d 0)] =
    [some ([["电击栗子", "电击栗子"], [], ["巨斧袭击者", "手甲射手"], ["巨斧袭击者"], [], [], ["冰"]], [[8000, 8000], [300, 300],
      [1700, 2400]]), some ([["电击栗子", "电击栗子", "电击栗子"], [], ["巨斧袭击者", "手甲射手"], [], [], [], ["冰", "巨斧袭击者"]],
      [[8000, 8000], [300, 300, 300], [1700, 2400]]), some ([["电击栗子", "手甲射手", "电击栗子"], [], ["巨斧袭击者", "手甲射手"],
      ["巨斧袭击者", "冰"], [], ["冰"], []], [[8000, 8000], [300, 2400, 300], [1700, 2400]]), none, none, none, none,
      none, some ([["电击栗子"], [], ["巨斧袭击者", "手甲射手"], ["冰"], ["电击栗子"], [], ["强制脱出装置", "巨斧袭击者"]], [[8000, 8000],
      [300], [1700, 2400]])] := by decide +kernel

/-- 百鬼罗刹大参上（密码 90711610）的替身：百鬼罗刹 特攻达格把它从卡组加入手卡。

导入不了（从卡组加入手卡，那之后取除场上的超量素材、从手卡特殊召唤），这里只写卡名和种类，在模型里不能发动。 -/
def goblinBikerGrandEntrance : Card :=
  { name := "百鬼罗刹大参上", kind := .spell .normal .nothing,
    ifControl := [{ count := 99 }], series := ["Goblin", "Goblin Biker"] }

/-! ## 残局 800：百鬼罗刹 特攻达格、百鬼罗刹 冷血米安德

自己手卡有百鬼罗刹 特攻达格（攻 1600），场上有手甲射手（攻 2400，有 1 个超量素材；取除 1 个超量素材，破坏对方 1 只怪兽），墓地有百鬼罗刹 冷血米安德
（攻 1400；取除场上 1 个超量素材，从墓地特殊召唤；召唤、特殊召唤成功时，从手卡特殊召唤 1 只「哥布林」怪兽）；对手场上有觉醒的勇士 魔蜥义豪（攻 2950，有 1 个超量素材），基本分 5400。

冷血米安德要取除对方怪兽的超量素材，自己的留给手甲射手：2400 + 1600 + 1400。 -/

def puzzle800 (lp : Nat) : State :=
  State.setup
    { hand := [goblinBikerDuggCharger], grave := [goblinBikerMeanMerciless],
      monsters := [{ gauntletLauncher.toMonster with xyzMats := [(hyo, false)] }] }
    { lp, monsters := [{ gagagigoTheRisen.toMonster with xyzMats := [(axeRaider, false)] }] }

theorem puzzle800_line :
    (puzzle800 5400).isLethal [.rise true 0 none [], .pass, .pass, .choose (some (.mats [] [0])),
      .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)), .pass, .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle800_wins : (puzzle800 5400).Wins := by win_search

theorem puzzle800_lp5401 : ¬ (puzzle800 5401).Wins := by no_win_search

/-- 燃烧拳击手 假想敌拳手：取除自己场上的「燃烧拳击手」超量怪兽的 1 个素材，这张卡从手卡特殊召唤，1 回合 1 次；对方的、别的超量怪兽的素材不能选，没有那样的素材时、没有空的怪兽区时不行 -/
theorem puzzle800_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := battlinBoxerShadow; let b := numberC105BattlinBoxerCometCestus; let g := gauntletLauncher;
    let x := axeRaider; let y := hyo;
    let z := x.toMonster;
    let s := fun (h : List Card) (a b : List Monster) => State.setup { hand := h, monsters := a }
      { monsters := b, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let r := fun i => [Action.rise false i none []]; let c := fun a b => p ++ [Action.choose (some (.mats a b))];
    let o := [z, m b [y]];
    [see (s [k] [m b [x, y]] o) (r 0 ++ c [7] []), see (s [k] [m b [x, y]] o) (r 0 ++ c [] [1]),
      see (s [k] [m b []] o) (r 0),
      see (s [k] [m g [x]] o) (r 0), see (s [k, k] [m b [x, y]] o) (r 0 ++ c [0] [] ++ r 0),
      see (s [k] [z, z, z, z, m b [x]] o) (r 0), see (s [k] [m b [x], m b [y], m g [x]] o) (r 0 ++ c [1] []),
      see (s [k] [m b [x], m b [y], m g [x]] o) (r 0 ++ c [2] [])] =
    [some ([["混沌No.105 燃烧拳击手 彗星之指套拳王", "燃烧拳击手 假想敌拳手"], ["巨斧袭击者"], ["巨斧袭击者", "混沌No.105 燃烧拳击手 彗星之指套拳王"], ["冰"],
      [], ["冰"], []], [[8000, 8000], [2800, 1800], [1700, 2800]]), none, none, none, none, none,
      some ([["混沌No.105 燃烧拳击手 彗星之指套拳王", "混沌No.105 燃烧拳击手 彗星之指套拳王", "手甲射手", "燃烧拳击手 假想敌拳手"], ["巨斧袭击者", "巨斧袭击者"],
      ["巨斧袭击者", "混沌No.105 燃烧拳击手 彗星之指套拳王"], ["冰"], [], ["冰"], []], [[8000, 8000], [2800, 2800, 2400, 1800],
      [1700, 2800]]), none] := by decide +kernel

/-- 百鬼罗刹 特攻达格：取除场上 1 个超量素材（对方的也可以），这张卡从手卡特殊召唤，场上没有素材时不行；召唤、特殊召唤成功时，从卡组把 1 张「百鬼罗刹」魔法·陷阱卡加入手卡。
百鬼罗刹 冷血米安德：召唤、特殊召唤成功时，从手卡特殊召唤同名以外的 1 只「哥布林」怪兽，「百鬼罗刹」也当作「哥布林」，手卡只有同名的时不行；取除场上 1 个超量素材，这张卡从墓地特殊召唤，1 回合 1 次 -/
theorem puzzle800_goblin_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let k := goblinBikerDuggCharger; let e := goblinBikerMeanMerciless; let t := goblinBikerGrandEntrance;
    let g := gauntletLauncher;
    let x := axeRaider; let y := hyo; let z := x.toMonster; let f := goblinCalligrapher;
    let s0 := fun (t : List SetCard) (h d l : List Card) (a b : List Monster) => State.setup
      { hand := h, monsters := a, deck := d, grave := l, spellTraps := t }
      { monsters := b, spellTraps := [compulsoryEvacuationDevice.toSet] }; let s := s0 [];
    let r := fun w i => [Action.rise w i none []]; let c := fun a b => p ++ [Action.choose (some (.mats a b))];
    let o := [z, m g [x, y]];
    let q := fun r => [Action.trigger 0 none] ++ p ++ [Action.choose (some r)];
    [see (s [k] [x, t] [] [] o) (r false 0 ++ c [] [8] ++ q (.deck 1 false)),
      see (s [k] [t] [] [m g [y]] o) (r false 0 ++ c [0] []),
      see (s [k] [t] [] [z] [z, m g []]) (r false 0),
      see (s [k] [x, t] [] [] o) ([.summon 0 []] ++ q (.deck 1 false)),
      see (s [e, e, f] [] [] [] o) ([.summon 0 []] ++ q (.hand 1 false)),
      see (s [e, e, f] [] [] [] o) ([.summon 0 []] ++ q (.hand 0 false)),
      see (s0 [compulsoryEvacuationDevice.toSet] [e, e] [] [] [] o) ([.summon 0 [], .trigger 0 none]),
      see (s [] [] [x, e] [] o) (r true 1 ++ c [] [1]),
      see (s [f] [] [e] [] o) (r true 0 ++ c [] [1] ++ q (.hand 0 false)),
      see (s [f] [] [e, e] [] o) (r true 0 ++ c [] [1] ++ [.pass] ++ p ++ r true 0)] =
    [some ([["百鬼罗刹 特攻达格"], [], ["巨斧袭击者", "手甲射手"], ["巨斧袭击者"], ["百鬼罗刹大参上"], [], ["冰"]], [[8000, 8000], [1600],
      [1700, 2400]]), some ([["手甲射手", "百鬼罗刹 特攻达格"], [], ["巨斧袭击者", "手甲射手"], ["巨斧袭击者", "冰"], [], ["冰"], []],
      [[8000, 8000], [2400, 1600], [1700, 2400]]), none, some ([["百鬼罗刹 特攻达格"], [], ["巨斧袭击者", "手甲射手"], ["巨斧袭击者",
      "冰"], ["百鬼罗刹大参上"], [], []], [[8000, 8000], [1600], [1700, 2400]]), some ([["百鬼罗刹 冷血米安德", "落空哥布林"], [],
      ["巨斧袭击者", "手甲射手"], ["巨斧袭击者", "冰"], ["百鬼罗刹 冷血米安德"], [], []], [[8000, 8000], [1400, 400], [1700, 2400]]),
      none, none, some ([["百鬼罗刹 冷血米安德"], [], ["巨斧袭击者", "手甲射手"], ["冰"], [], ["巨斧袭击者"], ["巨斧袭击者"]], [[8000, 8000],
      [1400], [1700, 2400]]), some ([["百鬼罗刹 冷血米安德", "落空哥布林"], [], ["巨斧袭击者", "手甲射手"], ["冰"], [], [], ["巨斧袭击者"]],
      [[8000, 8000], [1400, 400], [1700, 2400]]), none] := by decide +kernel

/-- 百鬼罗刹 冷血米安德：从墓地特殊召唤的这张卡从场上离开的场合除外（被黑洞破坏以后不在墓地）。
扫兴书呆魔术师：主要阶段 2 才可以在自己场上 3 阶以下的超量怪兽上面重叠来超量召唤，4 阶的不行；每有 1 个超量素材攻击力上升 200，有贯穿伤害；
进行战斗的伤害计算后一定取除 1 个素材，没有素材时什么也不发生 -/
theorem puzzle800_leave_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.monsters.flatMap (·.xyzMats.map (·.1)), t.opp.monsters.map (·.toCard),
          t.opp.monsters.flatMap (·.xyzMats.map (·.1)), t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let p := [Action.pass, .pass];
    let e := goblinBikerMeanMerciless; let g := gauntletLauncher; let x := axeRaider; let y := hyo;
    let d := downerdMagician;
    let s := fun (h l : List Card) (a b : List Monster) => State.setup
      { hand := h, monsters := a, grave := l, extra := [d] }
      { monsters := b, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let r := [Action.rise true 0 none []] ++ p ++ [Action.choose (some (.mats [] [0]))];
    let o := [Action.extraSummon 0 [0] false .main];
    let m2 := [Action.toBattle] ++ p ++ [.toMain2]; let q := mXSaberInvoker; let w := mysticalElf.toMonster .defense;
    let v := [Action.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p;
    [see (s [darkHole] [e] [] [m g [x]]) (r ++ p ++ [.pass, .activate 0 none] ++ p),
      see (s [] [] [m q [x, y]] [w]) (m2 ++ o), see (s [] [] [m q [x, y]] [w]) o,
      see (s [] [] [m tornadoDragon [x, y]] [w]) (m2 ++ o),
      see (s [] [] [m d [x, y]] [w]) v,
      see (s [] [] [m d [x, y]] [w]) (v ++ [.trigger 0 none] ++ p ++ [.choose (some (.mats [7] []))]),
      see (s [] [] [m d []] [w]) (v ++ [.trigger 0 none])] =
    [some ([[], [], [], [], [], ["黑洞"], ["巨斧袭击者", "手甲射手"]], [[8000, 8000], [], []]), some ([["扫兴书呆魔术师"],
      ["巨斧袭击者", "冰", "失X-剑士 招来者"], ["圣精灵"], [], [], [], []], [[8000, 8000], [2700], [800]]), none, none,
      some ([["扫兴书呆魔术师"], ["巨斧袭击者", "冰"], ["圣精灵"], [], [], [], []], [[8000, 7500], [2500], [800]]),
      some ([["扫兴书呆魔术师"], ["巨斧袭击者"], [], [], [], ["冰"], ["圣精灵"]], [[8000, 7500], [2300], []]),
      some ([["扫兴书呆魔术师"], [], ["圣精灵"], [], [], [], []], [[8000, 7900], [2100], [800]])] := by decide +kernel

end YuGiOh.Puzzles
