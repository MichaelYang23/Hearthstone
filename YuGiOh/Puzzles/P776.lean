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

end YuGiOh.Puzzles
