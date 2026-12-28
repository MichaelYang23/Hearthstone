import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 801～825

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 801：飓风

自己手卡有飓风（场上的魔法·陷阱卡全部回到手卡），场上有恶魔召唤（攻 2500）和守备表示的圣精灵（攻 800），圣精灵装备着团结之力（自己场上每有 1 只表侧表示怪兽，攻击力上升 800）；
对手场上有青眼白龙（攻 3000），盖放着反射镜力和神风防护罩，基本分 1900。

飓风不只是让对方的两张陷阱卡回到手卡，自己的团结之力也回来，可以重新装备到恶魔召唤上：2500 + 1600 - 3000，再加上圣精灵的 800。 -/

def puzzle801 (lp : Nat) : State :=
  State.setup
    { hand := [giantTrunade],
      monsters := [summonedSkull.toMonster, { mysticalElf.toMonster .defense with id := 7 }],
      spellTraps := [unitedWeStand.toFaceUp (some 7)] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet, stormingMirrorForce.toSet] }

theorem puzzle801_line :
    (puzzle801 1900).isLethal [.activate 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass,
      .pass, .changePosition 1, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle801_wins : (puzzle801 1900).Wins := by win_search

theorem puzzle801_lp1901 : ¬ (puzzle801 1901).Wins := by no_win_search

/-- 飓风：场上的魔法·陷阱卡，双方的、表侧表示的、盖放的、装备着的，还有灵摆区的卡，全部回到持有者的手卡，装备魔法卡回到手卡以后可以重新装备；黑项链「从场上送去墓地」的效果不发动；
活死人的呼声离开了场上，特殊召唤的怪兽被破坏；场上没有别的魔法·陷阱卡时不能发动；对方连锁旋风的话，被破坏的卡不回到手卡，正在发动的旋风去墓地。
结果是双方场上的怪兽、双方的魔法·陷阱卡、手卡、墓地，双方的基本分、双方怪兽的攻击力；下面各条列出来的区域不一定相同，双方的基本分后面还有 1 个数的话，1 表示已经是主要阶段 2 -/
theorem puzzle801_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.spellTraps.map (·.card),
          t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := giantTrunade; let x := axeRaider; let u := unitedWeStand; let y := { x.toMonster with id := 7 };
    let s := fun (h g : List Card) (a : List Monster) (l r : List SetCard) => State.setup
      { hand := h, monsters := a, spellTraps := l, grave := g }
        { monsters := [petitDragon.toMonster], spellTraps := r };
    let o := [Action.activate 0 none]; let q := [messengerOfPeace.toFaceUp none, mirrorForce.toSet];
    let z := mysticalSpaceTyphoon.toSet;
    [see (s [k] [] [y] [u.toFaceUp (some 7), compulsoryEvacuationDevice.toSet] q) (o ++ p),
      see (s [k] [] [y] [u.toFaceUp (some 7)] q) (o ++ p ++ [.activate 0 (some (.monster .mine 0))] ++ p),
      see (s [k] [] [y] [blackPendant.toFaceUp (some 7)] []) (o ++ p), see (s [k] [] [y] [] []) o,
      see (s [k] [] [y] [u.toFaceUp (some 7)] (z :: q)) (o ++ [.activateSet 0 (some (.spellTrap .mine 0))] ++ p),
      see (s [k] [x] [] [callOfTheHaunted.toSet] []) ([.activateSet 0 (some (.grave .mine 0))] ++ p ++ o ++ p),
      see (s [k, flashKnight] [] [] [] q) ([.scale 1] ++ p ++ o ++ p)] =
    [some ([["巨斧袭击者"], ["小龙"], [], [], ["团结之力", "强制脱出装置"], ["和平使者", "神圣防护罩 -反射镜力-"], ["飓风"], []], [[8000, 8000],
      [1700], [600]]), some ([["巨斧袭击者"], ["小龙"], ["团结之力"], [], [], ["和平使者", "神圣防护罩 -反射镜力-"], ["飓风"], []],
      [[8000, 8000], [2500], [600]]), some ([["巨斧袭击者"], ["小龙"], [], [], ["黑项链"], [], ["飓风"], []], [[8000, 8000],
      [1700], [600]]), none, some ([["巨斧袭击者"], ["小龙"], [], [], [], ["和平使者", "神圣防护罩 -反射镜力-"], ["团结之力", "飓风"],
      ["旋风"]], [[8000, 8000], [1700], [600]]), some ([[], ["小龙"], [], [], ["活死人的呼声"], [], ["巨斧袭击者", "飓风"], []],
      [[8000, 8000], [], [600]]), some ([[], ["小龙"], [], [], ["闪光之骑士"], ["和平使者", "神圣防护罩 -反射镜力-"], ["飓风"], []],
      [[8000, 8000], [], [600]])] := by decide +kernel

/-- 神风防护罩 -大气之力-：对方怪兽的攻击宣言时，对方场上攻击表示的怪兽全部回到手卡，从额外卡组特殊召唤的回到额外卡组，守备表示的不动；自己的怪兽攻击时不能发动。
波纹防护罩 -波浪之力-：对方怪兽的直接攻击宣言时，洗回卡组，攻击的不是直接攻击时不行；在连锁中离开了场上的怪兽不管 -/
theorem puzzle801_force_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.extra,
          t.opp.extra, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := stormingMirrorForce; let d := drowningMirrorForce; let x := axeRaider;
    let a := [x.toMonster, { coralDragon.toMonster with sp := some .extra }, mysticalElf.toMonster .defense];
    let s := fun (l : List SetCard) (c : List Monster) (r : List SetCard) => State.setup
      { monsters := a, spellTraps := l }
      { monsters := c, spellTraps := r }; let y := petitDragon.toMonster;
    let o := b ++ [Action.attack 0 (some 0), .pass, .activateSet 0 none];
    let e := b ++ [Action.attack 0 none, .pass, .activateSet 0 none];
    [see (s [] [y] [k.toSet]) (o ++ p), see (s [] [] [d.toSet]) (e ++ p),
      see (s [] [y] [d.toSet, compulsoryEvacuationDevice.toSet]) o,
      see (s [k.toSet, compulsoryEvacuationDevice.toSet] [y] []) (b ++ [.attack 0 (some 0), .activateSet 0 none]),
      see (s [compulsoryEvacuationDevice.toSet] [y] [k.toSet]) (o ++ [.activateSet 0 (some (.monster .mine 0))]
        ++ p)] =
    [some ([["圣精灵"], ["小龙"], ["巨斧袭击者"], [], ["瑚之龙"], [], [], []], [[8000, 8000, 0], [800], [600]]),
      some ([["圣精灵"], [], [], [], ["瑚之龙"], [], ["巨斧袭击者"], []], [[8000, 8000, 0], [800], []]), none,
      none, some ([["圣精灵"], ["小龙"], ["巨斧袭击者"], [], ["瑚之龙"], [], [], []], [[8000, 8000, 0], [800],
      [600]])] := by decide +kernel

/-- 爆热归还：自己场上有表侧表示的「元素英雄 爆热女郎」时才能发动，场上（双方的）别的表侧表示的「元素英雄」怪兽全部回到手卡，融合怪兽回到额外卡组，爆热女郎不回去；
没有爆热女郎、爆热女郎是里侧表示的时候，没有别的「元素英雄」怪兽时不行 -/
theorem puzzle801_burst_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.extra,
          t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := burstReturn; let e := elementalHEROBurstinatrix; let v := elementalHEROAvian; let n := elementalHERONeos;
    let x := axeRaider;
    let s := fun (a b : List Monster) => State.setup
      { hand := [k], monsters := a } { monsters := b, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let o := [Action.activate 0 none]; let w := { elementalHEROFlameWingman.toMonster with sp := some .extra };
    let m := fun (c : Card) => c.toMonster;
    [see (s [m e, m v, m x] [m n]) (o ++ p), see (s [m v] [m n]) o, see (s [m e, m x] [m x]) o,
      see (s [e.toMonster .faceDown, m v] []) o, see (s [m e, v.toMonster .faceDown] [n.toMonster .defense]) (o ++ p),
      see (s [m e, w] [m e]) (o ++ p)] =
    [some ([["元素英雄 爆热女郎", "巨斧袭击者"], [], ["元素英雄 羽翼侠"], ["元素英雄 新宇侠"], [], []], [[8000, 8000], [1200, 1700], []]),
      none, none, none, some ([["元素英雄 爆热女郎", "元素英雄 羽翼侠"], [], [], ["元素英雄 新宇侠"], [], []], [[8000, 8000], [1200,
      1000], []]), some ([["元素英雄 爆热女郎"], ["元素英雄 爆热女郎"], [], [], ["元素英雄 火焰翼侠"], []], [[8000, 8000], [1200],
      [1200]])] := by decide +kernel

/-! ## 残局 802：撤收命令

自己手卡有电子龙（攻 2100，只有对方场上有怪兽时可以特殊召唤），场上有里侧守备表示的热辣辣弓手（攻 1200；召唤·反转召唤成功时给与对方 500 伤害），盖放着撤收命令
（自己场上的怪兽全部回到手卡）；对手场上有小龙（攻 600），基本分 3700。

先反转召唤，再用撤收命令把它拿回手卡，这样电子龙可以特殊召唤，热辣辣弓手还能通常召唤一次：500 + 500 + 1200 + 1500。 -/

def puzzle802 (lp : Nat) : State :=
  State.setup
    { hand := [cyberDragon], monsters := [achachaArcher.toMonster .faceDown], spellTraps := [soundTheRetreat.toSet] }
    { lp, monsters := [petitDragon.toMonster] }

theorem puzzle802_line :
    (puzzle802 3700).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass, .activateSet 0 none [], .pass,
      .pass, .proc 0 false [], .pass, .pass, .summon 0 [], .trigger 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle802_wins : (puzzle802 3700).Wins := by win_search

theorem puzzle802_lp3701 : ¬ (puzzle802 3701).Wins := by no_win_search

/-- 撤收命令：自己场上的怪兽全部回到手卡，里侧表示的也回去，从额外卡组特殊召唤的回到额外卡组，用心变得到的对方的怪兽回到对方的手卡，衍生物消失；自己场上没有怪兽时不能发动；
反转召唤过的怪兽回到手卡以后可以通常召唤，这回合已经通常召唤过的话不行；在攻击宣言时连锁反射镜力发动也可以 -/
theorem puzzle802_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := soundTheRetreat.toSet; let x := axeRaider; let a := achachaArcher;
    let s := fun (h : List Card) (a c : List Monster) (r : List SetCard) => State.setup
      { hand := h, monsters := a, spellTraps := [k] }
      { monsters := c, spellTraps := r }; let y := petitDragon.toMonster; let o := [Action.activateSet 0 none];
    let t := [Action.trigger 0 none] ++ p; let c := { coralDragon.toMonster with sp := some .extra };
    [see (s [] [x.toMonster, c, hyo.toMonster .faceDown] [y] []) (o ++ p),
      see (s [] [] [y] [compulsoryEvacuationDevice.toSet]) o,
      see (s [changeOfHeart] [x.toMonster] [y] []) ([.activate 0 (some (.take .opp 0 .main))] ++ p ++ o ++ p),
      see (s [strayLambs] [x.toMonster] [y] []) ([.activate 0 none] ++ p ++ o ++ p),
      see (s [] [a.toMonster .faceDown] [y] []) ([.changePosition 0] ++ t ++ o ++ p ++ [.summon 0 []] ++ t),
      see (s [a] [] [y] []) ([.summon 0 []] ++ t ++ o ++ p ++ [.summon 0 []]),
      see (s [] [x.toMonster] [y] [mirrorForce.toSet]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none]
        ++ o ++ p)] =
    [some ([[], ["小龙"], ["巨斧袭击者", "冰"], [], ["撤收命令"], [], ["瑚之龙"], []], [[8000, 8000], [], [600]]), none,
      some ([[], [], ["巨斧袭击者"], ["小龙"], ["心变", "撤收命令"], [], [], []], [[8000, 8000], [], []]), some ([[], ["小龙"],
      ["巨斧袭击者"], [], ["迷途的羔羊", "撤收命令"], [], [], []], [[8000, 8000], [], [600]]), some ([["热辣辣弓手"], ["小龙"], [],
      [], ["撤收命令"], [], [], []], [[8000, 7000], [1200], [600]]), none, some ([[], ["小龙"], ["巨斧袭击者"], [],
      ["撤收命令"], ["神圣防护罩 -反射镜力-"], [], []], [[8000, 8000], [], [600]])] := by decide +kernel

/-! ## 残局 803：守护者斯芬克斯、女忍者 八重

自己手卡有鹰身女郎（攻 1300）和幻之狮鹫（攻 2000），都是风属性；场上有里侧守备表示的守护者斯芬克斯（攻 1700；反转召唤成功时，对方场上的怪兽全部回到手卡）
和女忍者 八重（攻 1100；丢弃手卡 1 只风属性怪兽，对方场上的魔法·陷阱卡全部回到手卡）；对手场上有青眼白龙（攻 3000）和宇宙女王（攻 2900），盖放着反射镜力和波纹防护罩，基本分 4800。

丢弃鹰身女郎，留下幻之狮鹫来召唤：1700 + 1100 + 2000。 -/

def puzzle803 (lp : Nat) : State :=
  State.setup
    { hand := [harpieLady, phantomGryphon], monsters := [guardianSphinx.toMonster .faceDown, ladyNinjaYae.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, cosmoQueen.toMonster],
      spellTraps := [mirrorForce.toSet, drowningMirrorForce.toSet] }

theorem puzzle803_line :
    (puzzle803 4800).isLethal [.summon 1 [], .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass,
      .ignite 1 [0] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle803_wins : (puzzle803 4800).Wins := by win_search

theorem puzzle803_lp4801 : ¬ (puzzle803 4801).Wins := by no_win_search

/-- 守护者斯芬克斯：反转召唤成功时，对方场上的怪兽全部回到手卡，里侧表示的也回去；1 回合 1 次，可以变成里侧守备表示，同一回合可以再反转召唤，但是不能再变成里侧；
在连锁中自己离开了场上，效果也处理 -/
theorem puzzle803_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.extra,
          t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := guardianSphinx; let x := axeRaider; let y := { coralDragon.toMonster with sp := some .extra };
    let s := fun (a c : List Monster) => State.setup
      { monsters := a } { monsters := c, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let f := [Action.changePosition 0, .trigger 0 none]; let i := [Action.ignite 0 [] none];
    let c := [blueEyesWhiteDragon.toMonster, y, x.toMonster .faceDown];
    [see (s [k.toMonster .faceDown] c) (f ++ p), see (s [k.toMonster] c) (i ++ p),
      see (s [k.toMonster] c) (i ++ p ++ f ++ p),
      see (s [k.toMonster] c) (i ++ p ++ f ++ p ++ i),
      see (s [k.toMonster .faceDown] c) (f ++ [.activateSet 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["守护者斯芬克斯"], [], [], ["青眼白龙", "巨斧袭击者"], [], ["瑚之龙"]], [[8000, 8000], [1700], []]),
      some ([["守护者斯芬克斯"], ["青眼白龙", "瑚之龙", "巨斧袭击者"], [], [], [], []], [[8000, 8000], [1700], [3000, 2400,
      1700]]), some ([["守护者斯芬克斯"], [], [], ["青眼白龙", "巨斧袭击者"], [], ["瑚之龙"]], [[8000, 8000], [1700], []]), none,
      some ([[], [], ["守护者斯芬克斯"], ["青眼白龙", "巨斧袭击者"], [], ["瑚之龙"]], [[8000, 8000], [], []])] := by decide +kernel

/-- 女忍者 八重：丢弃手卡 1 只风属性怪兽，对方场上的魔法·陷阱卡全部回到手卡，没有「1 回合 1 次」，但是对方场上没有魔法·陷阱卡时不能发动；
丢弃别的属性的怪兽不行，里侧表示时不行，对方正在发动的卡不回到手卡 -/
theorem puzzle803_yae_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := ladyNinjaYae; let w := harpieLady; let x := axeRaider;
    let s := fun (h : List Card) (a : List Monster) (r : List SetCard) => State.setup
      { hand := h, monsters := a, spellTraps := [compulsoryEvacuationDevice.toSet] }
      { monsters := [x.toMonster], spellTraps := r }; let i := fun j => [Action.ignite 0 [j] none];
    let q := [messengerOfPeace.toFaceUp none, mirrorForce.toSet]; let z := mysticalSpaceTyphoon.toSet;
    [see (s [x, w] [k.toMonster] q) (i 1 ++ p), see (s [x, w] [k.toMonster] q) (i 0),
      see (s [x, w] [k.toMonster] []) (i 1),
      see (s [x, w] [k.toMonster .faceDown] q) (i 1),
      see (s [w, k] [k.toMonster] (z :: q)) (i 1 ++ [.activateSet 0 (some (.spellTrap .mine 0))] ++ p),
      see (s [w, w] [k.toMonster] q) (i 1 ++ p ++ i 0)] =
    [some ([["强制脱出装置"], [], ["巨斧袭击者"], ["和平使者", "神圣防护罩 -反射镜力-"], ["鹰身女郎"], []], [[8000, 8000], [1100], [1700]]),
      none, none, none, some ([[], [], ["鹰身女郎"], ["和平使者", "神圣防护罩 -反射镜力-"], ["女忍者 八重", "强制脱出装置"], ["旋风"]],
      [[8000, 8000], [1100], [1700]]), none] := by decide +kernel

/-- 入魔浑沌 阿撒托斯：反转的场合，以场上 1 只特殊召唤的怪兽为对象，洗回卡组（从额外卡组来的回到额外卡组），自己的也可以，通常召唤的不行，变成了里侧守备表示的也可以；对象在连锁中离开了场上的话什么也不发生 -/
theorem puzzle803_worm_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.deck,
          t.opp.deck, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := evilswarmAzzathoth; let x := axeRaider;
    let e := { blueEyesWhiteDragon.toMonster with sp := some .grave };
    let y := { coralDragon.toMonster with sp := some .extra };
    let s := fun (h : List Card) (a c : List Monster) => State.setup
      { hand := h, monsters := k.toMonster .faceDown :: a }
      { monsters := c, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let f := fun w i => [Action.changePosition 0, .trigger 0 (some (.cards [⟨w, true, i⟩]))];
    let h := [Action.activate 0 (some (.monster .opp 0))] ++ p;
    [see (s [] [] [e, x.toMonster, y]) (f .opp 0 ++ p), see (s [] [] [e, x.toMonster, y]) (f .opp 1),
      see (s [] [] [e, x.toMonster, y]) (f .opp 2 ++ p),
      see (s [] [{ x.toMonster with sp := some .hand }] [e]) (f .mine 1 ++ p),
      see (s [bookOfMoon] [] [e, y]) (h ++ f .opp 0 ++ p), see (s [bookOfMoon] [] [e, y]) (h ++ f .opp 1 ++ p),
      see (s [] [] [e, y]) (f .opp 0 ++ [.activateSet 0 (some (.monster .opp 0))] ++ p)] =
    [some ([["入魔浑沌 阿撒托斯"], ["巨斧袭击者", "瑚之龙"], [], [], [], ["青眼白龙"], [], []], [[8000, 8000], [750], [1700,
      2400]]), none, some ([["入魔浑沌 阿撒托斯"], ["青眼白龙", "巨斧袭击者"], [], [], [], [], [], ["瑚之龙"]], [[8000, 8000],
      [750], [3000, 1700]]), some ([["入魔浑沌 阿撒托斯"], ["青眼白龙"], [], [], ["巨斧袭击者"], [], [], []], [[8000, 8000],
      [750], [3000]]), some ([["入魔浑沌 阿撒托斯"], ["瑚之龙"], [], [], [], ["青眼白龙"], [], []], [[8000, 8000], [750],
      [2400]]), some ([["入魔浑沌 阿撒托斯"], ["青眼白龙"], [], [], [], [], [], ["瑚之龙"]], [[8000, 8000], [750], [3000]]),
      some ([["入魔浑沌 阿撒托斯"], ["瑚之龙"], [], ["青眼白龙"], [], [], [], []], [[8000, 8000], [750], [2400]])] := by decide +kernel

/-! ## 残局 804：电击拷问机、疾风鸟人 乔

自己手卡有电击拷问机（攻 800；召唤成功时，场上盖放的卡全部回到手卡）和疾风鸟人 乔（攻 2300；解放风属性怪兽作上级召唤成功时，场上的魔法·陷阱卡全部回到手卡），
场上有鹰身女郎（攻 1300，风属性）和恶魔召唤（攻 2500）；对手场上有里侧守备表示的圣精灵（守 2000）、表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击），盖放着神风防护罩，基本分 2500。

电击拷问机能让圣精灵和神风防护罩回到手卡，但是和平使者还在。解放鹰身女郎召唤疾风鸟人 乔，让它攻击圣精灵，恶魔召唤直接攻击：2500。 -/

def puzzle804 (lp : Nat) : State :=
  State.setup
    { hand := [byserShock, swiftBirdmanJoe], monsters := [harpieLady.toMonster, summonedSkull.toMonster] }
    { lp, monsters := [mysticalElf.toMonster .faceDown],
      spellTraps := [messengerOfPeace.toFaceUp none, stormingMirrorForce.toSet] }

theorem puzzle804_line :
    (puzzle804 2500).isLethal [.summon 1 [0], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle804_wins : (puzzle804 2500).Wins := by win_search

theorem puzzle804_lp2501 : ¬ (puzzle804 2501).Wins := by no_win_search

/-- 电击拷问机：召唤·反转召唤·特殊召唤成功的场合，场上（双方的）盖放的卡，怪兽和魔法·陷阱卡都算，全部回到手卡，表侧表示的不动；在连锁中自己离开了场上，效果也处理 -/
theorem puzzle804_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.spellTraps.map (·.card),
          t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := RealCards.byserShock; let x := axeRaider; let m := messengerOfPeace.toFaceUp none;
    let g := mirrorForce.toSet;
    let s := fun (h l : List Card) (a c : List Monster) (r : List SetCard) => State.setup
      { hand := h, monsters := a, grave := l, spellTraps := [magicCylinder.toSet] }
        { monsters := c, spellTraps := r };
    let t := [Action.trigger 0 none]; let c := [x.toMonster .faceDown, blueEyesWhiteDragon.toMonster];
    [see (s [k] [] [x.toMonster] c [m, g]) ([.summon 0 [0]] ++ t ++ p),
      see (s [monsterReborn] [k] [] c [m, g]) ([.activate 0 (some (.grave .mine 0))] ++ p ++ t ++ p),
      see (s [] [] [k.toMonster .faceDown] c [m, g]) ([.changePosition 0] ++ t ++ p),
      see (s [k] [] [x.toMonster] c [compulsoryEvacuationDevice.toSet, m, g])
        ([.summon 0 [0]] ++ t ++ [.activateSet 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["电击拷问机"], ["青眼白龙"], [], ["和平使者"], ["魔法筒"], ["神圣防护罩 -反射镜力-", "巨斧袭击者"], ["巨斧袭击者"], []], [[8000,
      8000], [800], [3000]]), some ([["电击拷问机"], ["青眼白龙"], [], ["和平使者"], ["魔法筒"], ["神圣防护罩 -反射镜力-", "巨斧袭击者"],
      ["死者苏生"], []], [[8000, 8000], [800], [3000]]), some ([["电击拷问机"], ["青眼白龙"], [], ["和平使者"], ["魔法筒"],
      ["神圣防护罩 -反射镜力-", "巨斧袭击者"], [], []], [[8000, 8000], [800], [3000]]), some ([[], ["青眼白龙"], [],
      ["和平使者"], ["电击拷问机", "魔法筒"], ["神圣防护罩 -反射镜力-", "巨斧袭击者"], ["巨斧袭击者"], ["强制脱出装置"]], [[8000, 8000], [],
      [3000]])] := by decide +kernel

/-- 疾风鸟人 乔：解放风属性怪兽作上级召唤成功的场合，场上的魔法·陷阱卡全部回到手卡，里侧表示的风属性怪兽也算，解放别的属性的怪兽时不发动。
霞之谷的执行者：通常召唤成功的场合，场上表侧表示的魔法·陷阱卡全部回到手卡，盖放的不动，特殊召唤时不发动；回到手卡的场地魔法可以重新发动 -/
theorem puzzle804_bird_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.spellTraps.map (·.card),
          t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := swiftBirdmanJoe; let v := mistValleyExecutor; let x := axeRaider; let w := harpieLady;
    let m := messengerOfPeace.toFaceUp none;
    let s := fun (h l : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := l, spellTraps := [umi.toFaceUp none, compulsoryEvacuationDevice.toSet] }
      { monsters := [x.toMonster], spellTraps := [m, mirrorForce.toSet] }; let t := [Action.trigger 0 none];
    [see (s [k] [] [w.toMonster]) ([.summon 0 [0]] ++ t ++ p), see (s [k] [] [x.toMonster]) ([.summon 0 [0]] ++ t),
      see (s [k] [] [w.toMonster .faceDown]) ([.summon 0 [0]] ++ t ++ p),
      see (s [v] [] [x.toMonster]) ([.summon 0 [0]] ++ t ++ p),
      see (s [monsterReborn] [v] []) ([.activate 0 (some (.grave .mine 0))] ++ p ++ t),
      see (s [v, umi] [] [x.toMonster]) ([.summon 0 [0]] ++ t ++ p ++ [.activate 0 none] ++ p)] =
    [some ([["疾风鸟人 乔"], ["巨斧袭击者"], [], [], ["海", "强制脱出装置"], ["和平使者", "神圣防护罩 -反射镜力-"], ["鹰身女郎"], []], [[8000,
      8000], [2300], [1700]]), none, some ([["疾风鸟人 乔"], ["巨斧袭击者"], [], [], ["海", "强制脱出装置"], ["和平使者",
      "神圣防护罩 -反射镜力-"], ["鹰身女郎"], []], [[8000, 8000], [2300], [1700]]), some ([["霞之谷的执行者"], ["巨斧袭击者"],
      ["强制脱出装置"], ["神圣防护罩 -反射镜力-"], ["海"], ["和平使者"], ["巨斧袭击者"], []], [[8000, 8000], [2100], [1700]]), none,
      some ([["霞之谷的执行者"], ["巨斧袭击者"], ["强制脱出装置", "海"], ["神圣防护罩 -反射镜力-"], ["海"], ["和平使者"], ["巨斧袭击者"], []], [[8000,
      8000], [2300], [1700]])] := by decide +kernel

/-! ## 残局 805：大爆冷门、滚蛋！

自己场上有小龙（攻 600，2 星）、巨斧袭击者（攻 1700）和双生精灵（攻 1900），盖放着大爆冷门（解放自己场上 1 只攻击表示的 2 星以下怪兽，场上特殊召唤的 7 星以上的怪兽全部回到手卡）和滚蛋！
（以对方场上 2 只从额外卡组特殊召唤的怪兽为对象，洗回卡组）；对手场上有从墓地特殊召唤的青眼白龙（攻 3000）、从额外卡组特殊召唤的雷霆终结龙（攻 3000）和瑚之龙（攻 2400），基本分 3600。

雷霆终结龙是超量怪兽，没有等级，大爆冷门只能让青眼白龙回到手卡，另外两只交给滚蛋！：1700 + 1900。 -/

def puzzle805 (lp : Nat) : State :=
  State.setup
    { monsters := [petitDragon.toMonster, axeRaider.toMonster, geminiElf.toMonster],
      spellTraps := [aMajorUpset.toSet, getOut.toSet] }
    { lp, monsters := [{ blueEyesWhiteDragon.toMonster with sp := some .grave },
        { thunderEndDragon.toMonster with sp := some .extra }, { coralDragon.toMonster with sp := some .extra }] }

theorem puzzle805_line :
    (puzzle805 3600).isLethal [.activateSet 0 none [0], .pass, .pass,
      .activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩])), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle805_wins : (puzzle805 3600).Wins := by win_search

theorem puzzle805_lp3601 : ¬ (puzzle805 3601).Wins := by no_win_search

/-- 大爆冷门：解放自己场上 1 只表侧攻击表示的 2 星以下怪兽，场上特殊召唤的 7 星以上的怪兽全部回到手卡，自己的也算，通常召唤的、没有等级的（超量怪兽）不动；
解放守备表示的、里侧表示的、3 星以上的不行，没有那样的怪兽时、它变成了里侧守备表示时不能发动 -/
theorem puzzle805_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := aMajorUpset.toSet; let x := axeRaider; let y := petitDragon;
    let e := { blueEyesWhiteDragon.toMonster with sp := some .grave };
    let z := { thunderEndDragon.toMonster with sp := some .extra };
    let s := fun (a c : List Monster) => State.setup
      { hand := [bookOfMoon], monsters := a, spellTraps := [k] }
        { monsters := c, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let o := fun i => [Action.activateSet 0 none [i]]; let n := cosmoQueen.toMonster;
    let m := { n with sp := some .hand };
    [see (s [x.toMonster, y.toMonster] [e, n, z]) (o 1 ++ p), see (s [x.toMonster, y.toMonster] [e, n, z]) (o 0),
      see (s [y.toMonster .defense] [e]) (o 0), see (s [y.toMonster .faceDown] [e]) (o 0),
      see (s [y.toMonster] [n, z]) (o 0),
      see (s [y.toMonster, m] [n, e]) (o 0 ++ p),
      see (s [y.toMonster] [e]) ([.activate 0 (some (.monster .opp 0))] ++ p ++ o 0)] =
    [some ([["巨斧袭击者"], ["宇宙女王", "雷霆终结龙"], ["月之书"], ["青眼白龙"], ["小龙", "大爆冷门"], [], [], []], [[8000, 8000], [1700],
      [2900, 3000]]), none, none, none, none, some ([[], ["宇宙女王"], ["月之书", "宇宙女王"], ["青眼白龙"], ["小龙", "大爆冷门"],
      [], [], []], [[8000, 8000], [], [2900]]), none] := by decide +kernel

/-- 滚蛋！：以对方场上 2 只从额外卡组特殊召唤的怪兽为对象，洗回卡组，正好 2 只，从墓地特殊召唤的不行，1 回合 1 张；1 只在连锁中离开了场上的话，另 1 只照样回去 -/
theorem puzzle805_out_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.deck,
          t.opp.deck, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := getOut.toSet; let e := { blueEyesWhiteDragon.toMonster with sp := some .grave };
    let z := { thunderEndDragon.toMonster with sp := some .extra };
    let y := { coralDragon.toMonster with sp := some .extra };
    let s := fun (c : List Monster) => State.setup
      { hand := [bookOfMoon], spellTraps := [k, k] }
        { monsters := c, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let o := fun i j => [Action.activateSet 0 (some (.cards [⟨.opp, true, i⟩, ⟨.opp, true, j⟩]))];
    [see (s [e, z, y]) (o 1 2 ++ p), see (s [e, z, y]) (o 0 2),
      see (s [z]) ([.activateSet 0 (some (.cards [⟨.opp, true, 0⟩]))]),
      see (s [z, y]) (o 0 1 ++ [.activateSet 0 (some (.monster .opp 1))] ++ p),
      see (s [z, y, z, y]) (o 0 1 ++ p ++ o 0 1),
      see (s [z, y]) ([.activate 0 (some (.monster .opp 0))] ++ p ++ o 0 1)] =
    [some ([[], ["青眼白龙"], ["滚蛋！"], [], [], [], [], ["雷霆终结龙", "瑚之龙"]], [[8000, 8000], [], [3000]]), none,
      none, some ([[], [], ["滚蛋！"], ["强制脱出装置"], [], [], [], ["瑚之龙", "雷霆终结龙"]], [[8000, 8000], [], []]), none,
      none] := by decide +kernel

/-- 威风妖怪风暴：解放自己场上 1 只魔法师族·风属性怪兽，里侧表示的也可以，以对方场上 1 只怪兽为对象，洗回卡组，里侧表示的怪兽也可以；解放别的怪兽、以自己的怪兽为对象都不行 -/
theorem puzzle805_storm_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := majespecterStorm; let w := djinnTheWatcherOfTheWind; let x := axeRaider;
    let e := blueEyesWhiteDragon.toMonster;
    let s := fun (a c : List Monster) => State.setup
      { hand := [k], monsters := a } { monsters := c, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let o := fun i w j => [Action.activate 0 (some (.cards [⟨w, true, j⟩])) [i]];
    [see (s [x.toMonster, w.toMonster] [e, x.toMonster .faceDown]) (o 1 .opp 0 ++ p),
      see (s [x.toMonster, w.toMonster .faceDown] [e, x.toMonster .faceDown]) (o 1 .opp 1 ++ p),
      see (s [x.toMonster, w.toMonster] [e]) (o 0 .opp 0),
      see (s [harpieLady.toMonster, w.toMonster] [e]) (o 0 .opp 0),
      see (s [x.toMonster, w.toMonster] [e]) (o 1 .mine 0),
      see (s [w.toMonster] [e]) (o 0 .opp 0 ++ [.activateSet 0 (some (.monster .opp 0))] ++ p)] =
    [some ([["巨斧袭击者"], ["巨斧袭击者"], ["风之番人 精", "威风妖怪风暴"], [], [], [], [], ["青眼白龙"]], [[8000, 8000], [1700],
      [1700]]), some ([["巨斧袭击者"], ["青眼白龙"], ["风之番人 精", "威风妖怪风暴"], [], [], [], [], ["巨斧袭击者"]], [[8000, 8000],
      [1700], [3000]]), none, none, none, some ([[], [], ["风之番人 精", "威风妖怪风暴"], ["强制脱出装置"], [], ["青眼白龙"], [],
      []], [[8000, 8000], [], []])] := by decide +kernel

/-! ## 残局 806：自奏圣乐的起音、心太炮式

自己场上有恶魔召唤（攻 2500）和自奏圣乐·嬉游曲恶魔（攻 1700），盖放着自奏圣乐的起音（怪兽的攻击宣言时，解放 1 只「自奏圣乐」怪兽，对方场上 1 只怪兽除外）和心太炮式
（怪兽的攻击宣言时，以场上 1 只怪兽为对象，洗回卡组）；对手场上有青眼白龙（攻 3000）和宇宙女王（攻 2900），基本分 2500。

两张陷阱卡在自己的怪兽攻击宣言时也能发动。恶魔召唤宣言攻击，两只怪兽都没有了，攻击重新来过，变成直接攻击：2500。 -/

def puzzle806 (lp : Nat) : State :=
  State.setup
    { monsters := [summonedSkull.toMonster, orcustHarpHorror.toMonster],
      spellTraps := [orcustratedAttack.toSet, jellyCannon.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, cosmoQueen.toMonster] }

theorem puzzle806_line :
    (puzzle806 2500).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0),
      .activateSet 0 (some (.monster .opp 0)) [1], .pass, .activateSet 0 (some (.cards [⟨.opp, true, 1⟩])),
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle806_wins : (puzzle806 2500).Wins := by win_search

theorem puzzle806_lp2501 : ¬ (puzzle806 2501).Wins := by no_win_search

/-- 自奏圣乐的起音：怪兽的攻击宣言时，解放自己场上 1 只「自奏圣乐」怪兽，对方场上 1 只怪兽除外，自己的怪兽攻击时也能发动，被攻击的怪兽没有了的话攻击重新来过，也可以变成直接攻击；
解放的可以是正在攻击的怪兽；解放别的怪兽、以自己的怪兽为对象都不行，主要阶段不能发动 -/
theorem puzzle806_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := orcustratedAttack.toSet; let r := orcustHarpHorror.toMonster;
    let x := axeRaider.toMonster; let e := blueEyesWhiteDragon.toMonster;
    let s := fun (a : List Monster) (l : List SetCard) (c : List Monster) (q : List SetCard) => State.setup
      { monsters := a, spellTraps := l }
      { monsters := c, spellTraps := q }; let o := fun w i j => [Action.activateSet 0 (some (.monster w i)) [j]];
      let v := compulsoryEvacuationDevice.toSet;
    [see (s [x, r] [k] [e] [v]) (b ++ [.attack 0 (some 0)] ++ o .opp 0 1 ++ p),
      see (s [x, r] [k] [e] [v]) (b ++ [.attack 0 (some 0)] ++ o .opp 0 1 ++ p ++ [.attack 0 none] ++ p ++ p),
      see (s [x, r] [k] [e] [v]) (b ++ [.attack 1 (some 0)] ++ o .opp 0 1 ++ p),
      see (s [x, r] [k] [e] [v]) (b ++ [.attack 0 (some 0)] ++ o .opp 0 0),
      see (s [x, r] [k] [e] [v]) (o .opp 0 1),
      see (s [x] [] [r, e] [k]) (b ++ [.attack 0 (some 0), .pass] ++ o .mine 0 0 ++ p),
      see (s [x, r] [k, v] [e] [v]) (b ++ [.attack 0 (some 0)] ++ o .mine 0 1)] =
    [some ([["巨斧袭击者"], [], ["自奏圣乐·嬉游曲恶魔", "自奏圣乐的起音"], [], [], ["青眼白龙"]], [[8000, 8000, 0], [1700], []]),
      some ([["巨斧袭击者"], [], ["自奏圣乐·嬉游曲恶魔", "自奏圣乐的起音"], [], [], ["青眼白龙"]], [[8000, 6300, 0], [1700], []]),
      some ([["巨斧袭击者"], [], ["自奏圣乐·嬉游曲恶魔", "自奏圣乐的起音"], [], [], ["青眼白龙"]], [[8000, 8000, 0], [1700], []]), none,
      none, some ([[], ["青眼白龙"], [], ["自奏圣乐·嬉游曲恶魔", "自奏圣乐的起音"], ["巨斧袭击者"], []], [[8000, 8000, 0], [], [3000]]),
      none] := by decide +kernel

/-- 心太炮式：怪兽的攻击宣言时，以场上 1 只怪兽为对象，洗回卡组，自己的怪兽攻击时也能发动，自己的怪兽、里侧表示的怪兽都可以；主要阶段不能发动 -/
theorem puzzle806_jelly_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.deck,
          t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := jellyCannon.toSet; let y := petitDragon.toMonster;
    let x := axeRaider.toMonster; let e := blueEyesWhiteDragon.toMonster;
    let s := fun (a : List Monster) (l : List SetCard) (c : List Monster) (q : List SetCard) => State.setup
      { monsters := a, spellTraps := l }
      { monsters := c, spellTraps := q }; let o := fun w i => [Action.activateSet 0 (some (.cards [⟨w, true, i⟩]))];
      let v := compulsoryEvacuationDevice.toSet;
    [see (s [x] [k] [e] [v]) (b ++ [.attack 0 (some 0)] ++ o .opp 0 ++ p ++ [.attack 0 none] ++ p ++ p),
      see (s [x, y] [k] [e] [v]) (b ++ [.attack 1 (some 0)] ++ o .mine 1 ++ p), see (s [x] [k] [e] [v]) (o .opp 0),
      see (s [x] [] [e] [k]) (b ++ [.attack 0 (some 0), .pass] ++ o .mine 0 ++ p),
      see (s [x] [k] [axeRaider.toMonster .faceDown, e] [v]) (b ++ [.attack 0 (some 1)] ++ o .opp 0 ++ p),
      see (s [x] [k] [e] [v]) (b ++ [.attack 0 (some 0)] ++ o .opp 0 ++ [.activateSet 0 (some (.monster .opp 0))]
        ++ p)] =
    [some ([["巨斧袭击者"], [], [], [], [], ["青眼白龙"]], [[8000, 6300, 0], [1700], []]), some ([["巨斧袭击者"],
      ["青眼白龙"], [], [], ["小龙"], []], [[8000, 8000, 0], [1700], [3000]]), none, some ([[], ["青眼白龙"], [], [],
      ["巨斧袭击者"], []], [[8000, 8000, 0], [], [3000]]), some ([["巨斧袭击者"], ["青眼白龙"], [], [], [], ["巨斧袭击者"]],
      [[8000, 8000, 0], [1700], [3000]]), some ([["巨斧袭击者"], [], [], ["青眼白龙"], [], []], [[8000, 8000, 0],
      [1700], []])] := by decide +kernel

/-- 星守之骑士 托勒密（密码 18326736）的替身：用来试星守之结界（「星因士」超量怪兽）。

导入不了（取除 3 个超量素材，把额外卡组的超量怪兽叠放上去），这里只写卡名、数值和素材。 -/
def tellarknightPtolemaeus : Card :=
  { name := "星守之骑士 托勒密",
    kind := .monster { level := 0, atk := 550, dfn := 2600, race := .warrior, attr := .light,
                       extra := some (.xyz 4 4 2 true {}) },
    series := ["tellarknight"] }

/-! ## 残局 807：No.39 希望皇 霍普·源望

自己场上有 No.39 希望皇 霍普·源望（1 阶，攻 500，有 1 个超量素材；怪兽的攻击宣言时，取除 1 个超量素材，那次攻击无效，攻击的是超量怪兽的话攻击力上升它的阶级 × 500）、
雷霆终结龙（8 阶，攻 3000，没有超量素材）和手甲射手（6 阶，攻 2400，没有超量素材）；对手场上有青眼白龙（攻 3000）和小龙（攻 600），基本分 3900。

无效自己的雷霆终结龙的攻击，霍普·源望的攻击力上升 4000，再攻击小龙：4500 - 600。 -/

def puzzle807 (lp : Nat) : State :=
  State.setup
    { monsters := [{ number39UtopiaRoots.toMonster with xyzMats := [(changeSlime, false)] }, thunderEndDragon.toMonster,
        gauntletLauncher.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, petitDragon.toMonster] }

theorem puzzle807_line :
    (puzzle807 3900).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .trigger 0 none [0], .pass, .pass,
      .attack 0 (some 1), .pass, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle807_wins : (puzzle807 3900).Wins := by win_search

theorem puzzle807_lp3901 : ¬ (puzzle807 3901).Wins := by no_win_search

/-- No.39 希望皇 霍普·源望：怪兽的攻击宣言时（自己的、对方的、这张卡自己的都可以），取除 1 个超量素材，那次攻击无效，攻击的是超量怪兽的话攻击力上升它的阶级 × 500，别的怪兽只是无效；
没有超量素材时不行，没有「1 回合 1 次」；在连锁中变成了里侧守备表示的话攻击力不上升 -/
theorem puzzle807_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let k := number39UtopiaRoots; let h := petitDragon; let e := thunderEndDragon; let x := axeRaider;
    let r := m k [h];
    let s := fun (a c : List Monster) => State.setup
      { hand := [forbiddenChalice], monsters := a }
        { hand := [forbiddenChalice], monsters := c, spellTraps := [bookOfMoon.toSet] };
    let t := [Action.trigger 0 none [0]]; let y := h.toMonster;
    [see (s [r, m e []] [y]) (b ++ [.attack 1 (some 0)] ++ t ++ p),
      see (s [r, x.toMonster] [y]) (b ++ [.attack 1 (some 0)] ++ t ++ p),
      see (s [r, x.toMonster] [y]) (b ++ [.attack 0 (some 0)] ++ t ++ p),
      see (s [m k [], m e []] [y]) (b ++ [.attack 1 (some 0)] ++ t),
      see (s [m e []] [y, r]) (b ++ [.attack 0 (some 0)] ++ t ++ p),
      see (s [r, m e []] [y]) (b ++ [.attack 1 (some 0)] ++ t ++ [.activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s [m k [h, h], m e []] [y]) (b ++ [.attack 1 (some 0), .trigger 0 none [1]] ++ p ++ [.attack 0 (some 0)]
        ++ t ++ p)] =
    [some ([["No.39 希望皇 霍普·源望", "雷霆终结龙"], ["小龙"], ["小龙"], []], [[8000, 8000, 0], [4500, 3000], [600]]),
      some ([["No.39 希望皇 霍普·源望", "巨斧袭击者"], ["小龙"], ["小龙"], []], [[8000, 8000, 0], [500, 1700], [600]]),
      some ([["No.39 希望皇 霍普·源望", "巨斧袭击者"], ["小龙"], ["小龙"], []], [[8000, 8000, 0], [1000, 1700], [600]]),
      none, some ([["雷霆终结龙"], ["小龙", "No.39 希望皇 霍普·源望"], [], ["小龙"]], [[8000, 8000, 0], [3000], [600,
      4500]]), some ([["No.39 希望皇 霍普·源望", "雷霆终结龙"], ["小龙"], ["小龙"], ["月之书"]], [[8000, 8000, 0], [500, 3000],
      [600]]), some ([["No.39 希望皇 霍普·源望", "雷霆终结龙"], ["小龙"], ["小龙", "小龙"], []], [[8000, 8000, 0], [5000,
      3000], [600]])] := by decide +kernel

/-- 星守之结界：场上的「星因士」超量怪兽攻击力·守备力上升自己的超量素材的数量 × 200；自己场上的「星因士」超量怪兽被选择为攻击对象时，把手卡 1 张「星因士」卡送去墓地（星守之结界自己也算），那次攻击无效；
别的卡不能送去墓地，别的怪兽被攻击时、对方的怪兽被攻击时不行 -/
theorem puzzle807_field_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let m := fun (c : Card) (l : List Card) => { c.toMonster with xyzMats := l.map (·, false) };
    let k := hexatellarknight; let t := tellarknightPtolemaeus; let d := satellarknightDeneb; let x := axeRaider;
    let y := hyo; let e := m t [d, y];
    let s := fun (h : List Card) (a : List Monster) (g : List Card) (c : List Monster) (l r : List SetCard) =>
      State.setup { hand := h, monsters := a, spellTraps := l }
      { hand := g, monsters := c, spellTraps := r }; let f := k.toFaceUp none;
      let v := compulsoryEvacuationDevice.toSet;
    let o := fun i => b ++ [Action.attack 0 (some i), .trigger 0 none [2]];
    [see (s [k] [e, x.toMonster] [] [e] [] []) ([.activate 0 none] ++ p),
      see (s [] [x.toMonster] [d, x] [e] [] [f, v]) (o 0 ++ p),
      see (s [] [x.toMonster] [k, x] [e] [] [f, v]) (o 0 ++ p), see (s [] [x.toMonster] [x, d] [e] [] [f, v]) (o 0),
      see (s [] [x.toMonster] [d, x] [e, d.toMonster] [v] [f, v]) (o 1),
      see (s [] [x.toMonster] [d, x] [e] [f, v] [v]) (o 0)] =
    [some ([["星守之骑士 托勒密", "巨斧袭击者"], ["星守之骑士 托勒密"], [], [], [], []], [[8000, 8000, 0], [950, 1700], [950]]),
      some ([["巨斧袭击者"], ["星守之骑士 托勒密"], [], ["巨斧袭击者"], [], ["星因士 天津四"]], [[8000, 8000, 0], [1700], [950]]),
      some ([["巨斧袭击者"], ["星守之骑士 托勒密"], [], ["巨斧袭击者"], [], ["星守之结界"]], [[8000, 8000, 0], [1700], [950]]), none,
      none, none] := by decide +kernel

/-! ## 残局 808：针剑士、驱动勇士

自己手卡有钻石龙，场上有针剑士（攻 300；给与对方战斗伤害时，对方的魔法与陷阱区表侧表示的卡全部回到手卡）、驱动勇士（攻 1500；自己的电子界族怪兽的攻击宣言时，丢弃手卡 1 只怪兽，那只怪兽的攻击力上升 600）
和骑狮机兽（攻 2000，电子界族）；对手场上有和平使者（攻击力 1500 以上的怪兽不能攻击），基本分 4400。

和平使者拦不住攻击力 300 的针剑士，它打中以后和平使者就回到手卡了：300 + 1500 + 2000 + 600。 -/

def puzzle808 (lp : Nat) : State :=
  State.setup
    { hand := [hyozanryu], monsters := [stingingSwordsman.toMonster, bravedrive.toMonster, leotron.toMonster] }
    { lp, spellTraps := [messengerOfPeace.toFaceUp none] }

theorem puzzle808_line :
    (puzzle808 4400).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .pass, .attack 2 none,
      .trigger 0 none [0], .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle808_wins : (puzzle808 4400).Wins := by win_search

theorem puzzle808_lp4401 : ¬ (puzzle808 4401).Wins := by no_win_search

/-- 针剑士：给与对方战斗伤害时，对方的魔法与陷阱区表侧表示的卡全部回到手卡，场地魔法、盖放的卡不动，自己的卡也不动；和平使者回到手卡以后，攻击力 1500 以上的怪兽就可以攻击了 -/
theorem puzzle808_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.spellTraps.map (·.card),
          t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := stingingSwordsman; let x := axeRaider;
    let q := [messengerOfPeace.toFaceUp none, magicCylinder.toSet, umi.toFaceUp none];
    let s := fun (l : List SetCard) (c : List Monster) (r : List SetCard) => State.setup
      { monsters := [k.toMonster, x.toMonster], spellTraps := l } { monsters := c, spellTraps := r };
    let t := [Action.trigger 0 none]; let a := b ++ [Action.attack 0 none] ++ p ++ p;
    [see (s [] [] q) (a ++ t ++ p), see (s [] [] q) (a ++ t ++ p ++ [.attack 1 none] ++ p ++ p),
      see (s [] [] q) (b ++ [.attack 1 none]),
      see (s [insectBarrier.toFaceUp none] [] q) (a ++ t ++ p)] =
    [some ([["针剑士", "巨斧袭击者"], [], [], ["魔法筒", "海"], [], ["和平使者"]], [[8000, 7700], [300, 1700], []]),
      some ([["针剑士", "巨斧袭击者"], [], [], ["魔法筒", "海"], [], ["和平使者"]], [[8000, 6000], [300, 1700], []]),
      none, some ([["针剑士", "巨斧袭击者"], [], ["除虫网"], ["魔法筒", "海"], [], ["和平使者"]], [[8000, 7700], [300, 1700],
      []])] := by decide +kernel

/-- 驱动勇士：自己的电子界族怪兽（这张卡自己也算）的攻击宣言时，丢弃手卡 1 只怪兽，那只怪兽的攻击力上升 600，1 回合 1 次；丢弃魔法卡不行，别的种族的怪兽攻击时不行；
在连锁中变成了里侧守备表示的话不上升 -/
theorem puzzle808_drive_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := bravedrive; let x := axeRaider; let w := forbiddenChalice;
    let e := leotron.toMonster; let y := hyozanryu.toMonster;
    let s := fun (h : List Card) (a c : List Monster) (r : List SetCard) => State.setup
      { hand := h, monsters := a } { monsters := c, spellTraps := r };
    let a := fun i j => b ++ [Action.attack i (some 0), .trigger 0 none [j]];
    let v := compulsoryEvacuationDevice.toSet;
    [see (s [darkHole, x] [k.toMonster] [y] [v]) (a 0 1 ++ p),
      see (s [darkHole, x] [k.toMonster] [y] [v]) (a 0 1 ++ p ++ p),
      see (s [w, x] [k.toMonster] [y] [v]) (a 0 0), see (s [x] [k.toMonster, e] [y] [v]) (a 1 0 ++ p),
      see (s [x, w] [k.toMonster, x.toMonster] [y] [v]) (a 1 0),
      see (s [x, x, w] [k.toMonster, e] [hyo.toMonster] [v]) (a 1 0 ++ p ++ p ++ [.attack 0 none, .trigger 0 none [0]]),
      see (s [x] [k.toMonster] [y] [bookOfMoon.toSet]) (a 0 0 ++ [.activateSet 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["驱动勇士"], ["钻石龙"], ["黑洞"], [], ["巨斧袭击者"], []], [[8000, 8000, 0], [2100], [2100]]), some ([[], [],
      ["黑洞"], [], ["巨斧袭击者", "驱动勇士"], ["钻石龙"]], [[8000, 8000, 0], [], []]), none, some ([["驱动勇士", "骑狮机兽"],
      ["钻石龙"], [], [], ["巨斧袭击者"], []], [[8000, 8000, 0], [1500, 2600], [2100]]), none, none, some ([["驱动勇士"],
      ["钻石龙"], [], [], ["巨斧袭击者"], ["月之书"]], [[8000, 8000, 0], [1500], [2100]])] := by decide +kernel

/-! ## 残局 809：D-幸运、帮一把骑士

自己手卡有鹰身女郎（攻 1300）和幻之狮鹫（攻 2000），场上有女忍者 八重（攻 1100；丢弃手卡 1 只风属性怪兽，对方场上的魔法·陷阱卡全部回到手卡）和恶魔召唤（攻 2500）；
对手盖放着 D-幸运（对方怪兽的直接攻击宣言时，从墓地把 1 只「命运英雄」怪兽除外，战斗阶段结束），墓地有命运英雄 魔性人和帮一把骑士
（对方怪兽的攻击宣言时，自己没有手卡的话，从墓地特殊召唤，战斗阶段结束），基本分 5600。

D-幸运回到了手卡，对手就有手卡了，帮一把骑士也不能发动：1100 + 2500 + 2000。 -/

def puzzle809 (lp : Nat) : State :=
  State.setup
    { hand := [harpieLady, phantomGryphon], monsters := [ladyNinjaYae.toMonster, summonedSkull.toMonster] }
    { lp, grave := [tasukeKnight, destinyHEROMalicious], spellTraps := [dFortune.toSet] }

theorem puzzle809_line :
    (puzzle809 5600).isLethal [.summon 1 [], .pass, .pass, .ignite 0 [0] none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle809_wins : (puzzle809 5600).Wins := by win_search

theorem puzzle809_lp5601 : ¬ (puzzle809 5601).Wins := by no_win_search

/-- D-幸运：对方怪兽的直接攻击宣言时，从墓地把 1 只「命运英雄」怪兽除外，战斗阶段结束，进入主要阶段 2，这回合不能再攻击；除外别的卡不行，不是直接攻击时不行；对方连锁 D.D.乌鸦也没有关系 -/
theorem puzzle809_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := dFortune.toSet; let d := destinyHEROMalicious; let x := axeRaider;
    let y := hyo.toMonster;
    let s := fun (h g : List Card) (c : List Monster) (r : List SetCard) => State.setup
      { hand := h, monsters := [x.toMonster, x.toMonster] }
      { monsters := c, grave := g, spellTraps := r }; let v := compulsoryEvacuationDevice.toSet;
    let o := fun j => [Action.pass, .activateSet 0 none [j]]; let a := b ++ [Action.attack 0 none];
    [see (s [] [x, d] [] [k, v]) (a ++ o 1 ++ p), see (s [] [x, d] [] [k, v]) (a ++ o 0),
      see (s [] [x, d] [y] [k, v]) (b ++ [.attack 0 (some 0)] ++ o 1),
      see (s [] [x, d] [] [k, v]) (a ++ o 1 ++ p ++ [.attack 1 none]),
      see (s [dDCrow] [x, d] [] [k, v]) (a ++ o 1 ++ [.activate 0 (some (.grave .opp 0))] ++ p),
      see (s [dDCrow] [x, d] [] [k, v]) ([.activate 0 (some (.grave .opp 1))] ++ p ++ a ++ o 0)] =
    [some ([["巨斧袭击者", "巨斧袭击者"], [], [], ["巨斧袭击者", "D-幸运"], [], ["命运英雄 魔性人"]], [[8000, 8000, 1], [1700, 1700],
      []]), none, none, none, some ([["巨斧袭击者", "巨斧袭击者"], [], ["D.D.乌鸦"], ["D-幸运"], [], ["命运英雄 魔性人", "巨斧袭击者"]],
      [[8000, 8000, 1], [1700, 1700], []]), none] := by decide +kernel

/-- 代价从墓地除外 1 张卡以后，连锁上前面的卡记着的墓地的对象还是同一张卡：活死人的呼声以墓地后面的怪兽为对象，连锁 D-幸运（炎热刀 日珥）把前面的怪兽除外，特殊召唤的还是原来那只；
除外的在后面也一样；除外的就是那只怪兽的话什么也不特殊召唤 -/
theorem puzzle809_shift_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.spellTraps.map (·.card),
          t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := dFortune.toSet; let d := destinyHEROMalicious; let x := axeRaider;
    let y := hyo; let c := callOfTheHaunted.toSet;
    let s := fun (g : List Card) => State.setup
      { hand := [forbiddenChalice], monsters := [x.toMonster] } { grave := g, spellTraps := [c, k] };
    let o := fun i j => b ++ [Action.attack 0 none, .pass, .activateSet 0 (some (.grave .opp i)), .pass] ++
      [.activateSet 0 none [j]] ++ p;
    let r := fun (g : List Card) => State.setup
      { hand := [forbiddenChalice], monsters := [prominenceMoltenSwordsman.toMonster], spellTraps := [c], grave := g }
      { monsters := [y.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] }; let u := lavalBurner;
    [see (s [d, y, x]) (o 1 0), see (s [d, y, x]) (o 2 0), see (s [y, d, x]) (o 0 1), see (s [d, y, x]) (o 0 0),
      see (r [u, y, x]) ([.activateSet 0 (some (.grave .mine 1)), .pass, .quick 0 none [0]] ++ p),
      see (r [y, x, u]) ([.activateSet 0 (some (.grave .mine 1)), .pass, .quick 0 none [2]] ++ p),
      see (r [y, u, x]) ([.activateSet 0 (some (.grave .mine 1)), .pass, .quick 0 none [1]] ++ p)] =
    [some ([["巨斧袭击者"], ["冰"], [], ["活死人的呼声"], [], ["巨斧袭击者", "D-幸运"], [], ["命运英雄 魔性人"]], [[8000, 8000, 1],
      [1700], [800]]), some ([["巨斧袭击者"], ["巨斧袭击者"], [], ["活死人的呼声"], [], ["冰", "D-幸运"], [], ["命运英雄 魔性人"]],
      [[8000, 8000, 1], [1700], [1700]]), some ([["巨斧袭击者"], ["冰"], [], ["活死人的呼声"], [], ["巨斧袭击者", "D-幸运"], [],
      ["命运英雄 魔性人"]], [[8000, 8000, 1], [1700], [800]]), some ([["巨斧袭击者"], [], [], ["活死人的呼声"], [], ["冰", "巨斧袭击者",
      "D-幸运"], [], ["命运英雄 魔性人"]], [[8000, 8000, 1], [1700], []]), some ([["炎热刀 日珥", "冰"], ["冰"], ["活死人的呼声"],
      ["强制脱出装置"], ["巨斧袭击者"], [], ["熔岩焚烧者"], []], [[8000, 8000, 0], [2100, 800], [800]]), some ([["炎热刀 日珥",
      "巨斧袭击者"], ["冰"], ["活死人的呼声"], ["强制脱出装置"], ["冰"], [], ["熔岩焚烧者"], []], [[8000, 8000, 0], [2100, 1700],
      [800]]), some ([["炎热刀 日珥"], ["冰"], ["活死人的呼声"], ["强制脱出装置"], ["冰", "巨斧袭击者"], [], ["熔岩焚烧者"], []], [[8000,
      8000, 0], [2100], [800]])] := by decide +kernel

/-- 消战者：对方怪兽的直接攻击宣言时，从手卡特殊召唤，那之后战斗阶段结束，不是直接攻击时不行，这样特殊召唤的这张卡从场上离开的场合除外。
帮一把骑士：对方怪兽的攻击宣言时，自己没有手卡的话，从墓地特殊召唤，那之后战斗阶段结束，离开场上时去墓地；有手卡时不行；对方连锁 D.D.乌鸦把它除外的话，战斗阶段不结束 -/
theorem puzzle809_fader_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := battleFader; let t := tasukeKnight; let x := axeRaider;
    let y := hyo.toMonster; let v := compulsoryEvacuationDevice.toSet;
    let s := fun (w : List SetCard) (h g l : List Card) (c : List Monster) => State.setup
      { hand := g, monsters := [x.toMonster, x.toMonster], spellTraps := w }
      { hand := h, monsters := c, grave := l, spellTraps := [v] };
    let a := b ++ [Action.attack 0 none]; let r := [Action.trigger 0 none]; let f := b ++ [Action.attack 0 (some 0)];
    [see (s [] [k] [] [] []) (a ++ r ++ p), see (s [] [k] [] [] []) (a ++ r ++ p ++ [.attack 1 none]),
      see (s [v] [k] [] [] [y]) (f ++ r),
      see (s [] [k] [soulTaker] [] []) (a ++ r ++ p ++ [.activate 0 (some (.monster .opp 0))] ++ p),
      see (s [v] [] [] [t] [y]) (f ++ r ++ p), see (s [v] [] [] [t] []) (a ++ r ++ p),
      see (s [v] [x] [] [t] [y]) (f ++ r),
      see (s [v] [] [soulTaker] [t] [y]) (f ++ r ++ p ++ [.activate 0 (some (.monster .opp 1))] ++ p),
      see (s [v] [] [dDCrow] [t] [y]) (f ++ r ++ [.activate 0 (some (.grave .opp 0))] ++ p)] =
    [some ([["巨斧袭击者", "巨斧袭击者"], ["消战者"], [], [], [], [], [], []], [[8000, 8000, 1], [1700, 1700], [0]]), none,
      none, some ([["巨斧袭击者", "巨斧袭击者"], [], [], [], ["灵魂捕获者"], [], [], ["消战者"]], [[8000, 9000, 1], [1700, 1700],
      []]), some ([["巨斧袭击者", "巨斧袭击者"], ["冰", "帮一把骑士"], [], [], [], [], [], []], [[8000, 8000, 1], [1700, 1700],
      [800, 1700]]), some ([["巨斧袭击者", "巨斧袭击者"], ["帮一把骑士"], [], [], [], [], [], []], [[8000, 8000, 1], [1700,
      1700], [1700]]), none, some ([["巨斧袭击者", "巨斧袭击者"], ["冰"], [], [], ["灵魂捕获者"], ["帮一把骑士"], [], []], [[8000,
      9000, 1], [1700, 1700], [800]]), some ([["巨斧袭击者", "巨斧袭击者"], ["冰"], [], [], ["D.D.乌鸦"], [], [], ["帮一把骑士"]],
      [[8000, 8000, 0], [1700, 1700], [800]])] := by decide +kernel

/-- 超电磁龟：对方的战斗阶段，把墓地的这张卡除外，战斗阶段结束，决斗中只能用 1 次；攻击宣言时、战斗阶段开始时都可以，主要阶段不行，自己的回合不行 -/
theorem puzzle809_turtle_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := electromagneticTurtle; let x := axeRaider; let y := hyo.toMonster;
    let v := compulsoryEvacuationDevice.toSet;
    let s := fun (h g l : List Card) => State.setup
      { hand := h, monsters := [x.toMonster, x.toMonster], grave := g, spellTraps := [v] }
      { monsters := [y], grave := l, spellTraps := [v] }; let f := b ++ [Action.attack 0 (some 0)];
      let o := [Action.activateGrave 0 none];
    [see (s [] [] [k]) (f ++ [.pass] ++ o ++ p), see (s [] [] [k]) ([.toBattle, .pass] ++ o ++ p),
      see (s [] [] [k]) (f ++ [.pass] ++ o ++ p ++ [.attack 1 (some 0)]),
      see (s [forbiddenChalice] [] [k]) ([.activate 0 (some (.monster .mine 0))] ++ o), see (s [] [k] []) (f ++ o),
      see (s [] [] [k, k]) (f ++ [.pass] ++ o ++ [.pass] ++ o)] =
    [some ([["巨斧袭击者", "巨斧袭击者"], ["冰"], [], [], [], ["超电磁龟"]], [[8000, 8000, 1], [1700, 1700], [800]]),
      some ([["巨斧袭击者", "巨斧袭击者"], ["冰"], [], [], [], ["超电磁龟"]], [[8000, 8000, 1], [1700, 1700], [800]]), none,
      none, none, none] := by decide +kernel

/-! ## 残局 810：自然蝴蝶、天眼通、威风妖怪风暴

自己手卡有威风妖怪风暴（解放自己场上 1 只魔法师族·风属性怪兽，以对方场上 1 只怪兽为对象，洗回卡组），场上有风之番人 精（攻 700，魔法师族·风属性）、巨斧袭击者（攻 1700）、
双生精灵（攻 1900）和恶魔召唤（攻 2500）；对手场上有自然蝴蝶（攻 500；1 回合 1 次，对方怪兽的攻击宣言时，
把自己卡组最上面的卡送去墓地，那次攻击无效）和天眼通（攻 1200；被选择为攻击对象时，支付 800 基本分，那次攻击无效），基本分 3900。

天眼通的效果没有次数限制，要洗回卡组的是它。自然蝴蝶只能无效 1 次攻击，先用巨斧袭击者去试：被无效的话双生精灵再攻击它，1900 - 500 + 2500；没被无效的话 1200 + 1900 + 2500。 -/

def puzzle810 (lp : Nat) : State :=
  State.setup
    { hand := [majespecterStorm],
      monsters := [djinnTheWatcherOfTheWind.toMonster, axeRaider.toMonster, geminiElf.toMonster,
        summonedSkull.toMonster] }
    { lp, monsters := [naturiaButterfly.toMonster, krebons.toMonster], deck := [hyo, axeRaider] }

theorem puzzle810_line :
    (puzzle810 3900).isLethal [.activate 0 (some (.cards [{ side := .opp, monster := true, idx := 1 }])) [0],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle810_wins : (puzzle810 3900).Wins := by win_search

theorem puzzle810_lp3901 : ¬ (puzzle810 3901).Wins := by no_win_search

/-- 自然蝴蝶：1 回合 1 次，对方怪兽的攻击宣言时，把自己卡组最上面的卡送去墓地，那次攻击无效，攻击哪只怪兽都可以，卡组没有卡时、里侧表示时不行，效果被禁忌的圣杯无效的话什么也不处理。
天眼通：被选择为攻击对象时，支付 800 基本分，那次攻击无效，没有次数限制，别的怪兽被攻击时不行，效果被无效的话 800 基本分也不还；两只的效果可以在同一次攻击时都发动 -/
theorem puzzle810_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.deck,
          t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := naturiaButterfly; let r := krebons; let x := axeRaider;
    let v := compulsoryEvacuationDevice.toSet;
    let q := fun (h d : List Card) (c : List Monster) => State.setup
      { hand := h, monsters := [x.toMonster, x.toMonster] }
      { monsters := c, deck := d, spellTraps := [v] }; let s := q [forbiddenChalice];
    let f := fun i j => b ++ [Action.attack i (some j)]; let t := [Action.trigger 0 none];
    let m := fun (c : Card) => c.toMonster; let y := hyo;
    let a := [m k, m y]; let c := [m r, m y]; let d := [x, y]; let h := [Action.activate 0 (some (.monster .opp 0))];
    [see (s d a) (f 0 0 ++ t ++ p), see (q [] [] a) (f 0 0 ++ t),
      see (s d a) (f 0 1 ++ t ++ p ++ [.attack 1 (some 1)] ++ t),
      see (s d [k.toMonster .faceDown, m y]) (f 0 1 ++ t), see (s d a) (f 0 0 ++ t ++ h ++ p),
      see (s [] c) (f 0 0 ++ t ++ p ++ [.attack 1 (some 0)] ++ t ++ p), see (s [] c) (f 0 1 ++ t),
      see (s [] c) (f 0 0 ++ t ++ h ++ p),
      see (s d [m k, m r]) (f 0 1 ++ t ++ t ++ p), see (s d [m k, m r]) (f 0 1 ++ t ++ [.pass] ++ p)] =
    [some ([["巨斧袭击者", "巨斧袭击者"], ["自然蝴蝶", "冰"], [], ["巨斧袭击者"], [], ["冰"]], [[8000, 8000, 0], [1700, 1700], [500,
      800]]), none, none, none, some ([["巨斧袭击者", "巨斧袭击者"], ["自然蝴蝶", "冰"], ["禁忌的圣杯"], [], [], ["巨斧袭击者", "冰"]],
      [[8000, 8000, 0], [1700, 1700], [900, 800]]), some ([["巨斧袭击者", "巨斧袭击者"], ["天眼通", "冰"], [], [], [], []],
      [[8000, 6400, 0], [1700, 1700], [1200, 800]]), none, some ([["巨斧袭击者", "巨斧袭击者"], ["天眼通", "冰"], ["禁忌的圣杯"],
      [], [], []], [[8000, 7200, 0], [1700, 1700], [1600, 800]]), some ([["巨斧袭击者", "巨斧袭击者"], ["自然蝴蝶", "天眼通"],
      [], ["巨斧袭击者"], [], ["冰"]], [[8000, 7200, 0], [1700, 1700], [500, 1200]]), some ([["巨斧袭击者", "巨斧袭击者"],
      ["自然蝴蝶", "天眼通"], [], [], [], ["巨斧袭击者", "冰"]], [[8000, 7200, 0], [1700, 1700], [500, 1200]])] := by decide +kernel

/-- 无视加护：对方怪兽的攻击宣言时，从墓地把 1 只昆虫族怪兽除外，那次攻击无效。火焰壁：对方怪兽的直接攻击宣言时，从墓地把 1 只炎族怪兽除外，那次攻击无效，不是直接攻击时不行，同一连锁上只能用 1 次，
盖放的火焰壁发动的同时不能用；两张都没有「1 回合 1 次」；除外别的怪兽不行 -/
theorem puzzle810_wall_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := firewall; let z := insectNeglect.toFaceUp none; let i := killerNeedle;
    let u := flameRuler; let x := axeRaider; let v := compulsoryEvacuationDevice.toSet;
    let s := fun (g : List Card) (c : List Monster) (l : List SetCard) => State.setup
      { monsters := [x.toMonster, x.toMonster] } { monsters := c, grave := g, spellTraps := l };
    let y := hyo.toMonster; let f := b ++ [Action.attack 0 (some 0)]; let a := fun i => [Action.attack i none];
    let t := fun j => [Action.trigger 0 none [j]];
    let o := fun j => [Action.pass, .activateField 0 0 none [j]]; let w := k.toFaceUp none;
    [see (s [x, i] [y] [z, v]) (f ++ t 1 ++ p), see (s [x, i] [y] [z, v]) (f ++ t 0),
      see (s [i, i] [y] [z, v]) (f ++ t 0 ++ p ++ [.attack 1 (some 0)] ++ t 0 ++ p),
      see (s [x, u] [] [w, v]) (b ++ a 0 ++ o 1 ++ p), see (s [x, u] [] [w, v]) (b ++ a 0 ++ o 0),
      see (s [x, u] [y] [w, v]) (f ++ o 1),
      see (s [u, u] [] [w, v]) (b ++ a 0 ++ o 0 ++ p ++ a 1 ++ o 0 ++ p),
      see (s [u] [] [k.toSet, v]) (b ++ a 0 ++ o 0),
      see (s [u, u] [] [w, v]) (b ++ a 0 ++ o 0 ++ o 0)] =
    [some ([["巨斧袭击者", "巨斧袭击者"], ["冰"], [], ["巨斧袭击者"], [], ["杀人蜂"]], [[8000, 8000, 0], [1700, 1700], [800]]),
      none, some ([["巨斧袭击者", "巨斧袭击者"], ["冰"], [], [], [], ["杀人蜂", "杀人蜂"]], [[8000, 8000, 0], [1700, 1700],
      [800]]), some ([["巨斧袭击者", "巨斧袭击者"], [], [], ["巨斧袭击者"], [], ["火焰支配者"]], [[8000, 8000, 0], [1700, 1700],
      []]), none, none, some ([["巨斧袭击者", "巨斧袭击者"], [], [], [], [], ["火焰支配者", "火焰支配者"]], [[8000, 8000, 0], [1700,
      1700], []]), none, none] := by decide +kernel

/-- 光道防护罩：自己场上表侧表示的「光道」怪兽被选择为攻击对象时，把自己卡组最上面 2 张卡送去墓地，那次攻击无效，没有「1 回合 1 次」；卡组不够 2 张时不行，别的怪兽被攻击时、里侧表示的「光道」怪兽被攻击时不行；
同一连锁上 1 张只能用 1 次，另一张同名卡可以再用；盖放的发动的同时可以用 -/
theorem puzzle810_barrier_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.deck,
          t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := lightswornBarrier.toFaceUp none;
    let j := jainLightswornPaladin.toMonster; let x := axeRaider; let v := compulsoryEvacuationDevice.toSet;
    let s := fun (d : List Card) (c : List Monster) (l : List SetCard) => State.setup
      { hand := [forbiddenChalice], monsters := [x.toMonster, x.toMonster] }
        { monsters := c, deck := d, spellTraps := l };
    let f := fun i j => b ++ [Action.attack i (some j), .pass]; let o := fun k => [Action.activateField k 0 none];
    let d := [x, hyo, petitDragon, x];
    [see (s d [j] [k, v]) (f 0 0 ++ o 0 ++ p), see (s [x] [j] [k, v]) (f 0 0 ++ o 0),
      see (s d [j, x.toMonster] [k, v]) (f 0 1 ++ o 0),
      see (s d [x.toMonster, jainLightswornPaladin.toMonster .faceDown] [k, v]) (f 0 1 ++ o 0),
      see (s d [j] [k, k, v]) (f 0 0 ++ o 0 ++ [.pass] ++ o 1 ++ p),
      see (s d [j] [k, v]) (f 0 0 ++ o 0 ++ [.pass] ++ o 0),
      see (s d [j] [lightswornBarrier.toSet, v]) (f 0 0 ++ o 0 ++ p),
      see (s d [j] [k, v]) (f 0 0 ++ o 0 ++ p ++ [.attack 1 (some 0), .pass] ++ o 0 ++ p)] =
    [some ([["巨斧袭击者", "巨斧袭击者"], ["光道圣骑士 简"], [], ["巨斧袭击者", "冰"], [], ["小龙", "巨斧袭击者"]], [[8000, 8000, 0], [1700,
      1700], [1800]]), none, none, none, some ([["巨斧袭击者", "巨斧袭击者"], ["光道圣骑士 简"], [], ["巨斧袭击者", "冰", "小龙",
      "巨斧袭击者"], [], []], [[8000, 8000, 0], [1700, 1700], [1800]]), none, some ([["巨斧袭击者", "巨斧袭击者"], ["光道圣骑士 简"],
      [], ["巨斧袭击者", "冰"], [], ["小龙", "巨斧袭击者"]], [[8000, 8000, 0], [1700, 1700], [1800]]), some ([["巨斧袭击者",
      "巨斧袭击者"], ["光道圣骑士 简"], [], ["巨斧袭击者", "冰", "小龙", "巨斧袭击者"], [], []], [[8000, 8000, 0], [1700, 1700],
      [1800]])] := by decide +kernel

/-- 武神器-八咫：自己场上的兽战士族「武神」怪兽被选择为攻击对象时，把手卡的这张卡送去墓地，那次攻击无效，给与对方那只攻击怪兽一半攻击力的伤害（按现在的攻击力算），1 回合 1 次；
别的怪兽、不是「武神」的兽战士族怪兽、不是兽战士族的「武神」怪兽被攻击时不行 -/
theorem puzzle810_crow_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := bujingiCrow; let y := bujinYamato.toMonster; let x := axeRaider;
    let v := compulsoryEvacuationDevice.toSet;
    let s := fun (h : List Card) (c : List Monster) => State.setup
      { hand := [forbiddenChalice], monsters := [x.toMonster, summonedSkull.toMonster] }
        { hand := h, monsters := c, spellTraps := [v] };
    let f := fun i j => b ++ [Action.attack i (some j), .pass]; let o := [Action.activate 0 none];
    [see (s [k] [y]) (f 0 0 ++ o ++ p), see (s [k] [y]) (f 1 0 ++ o ++ p), see (s [k] [y, x.toMonster]) (f 0 1 ++ o),
      see (s [k] [battleOx.toMonster]) (f 0 0 ++ o), see (s [k] [bujingiQuilin.toMonster]) (f 0 0 ++ o),
      see (s [k, k] [y]) (f 0 0 ++ o ++ p ++ [.attack 1 (some 0), .pass] ++ o),
      see (s [k] [y]) (f 0 0 ++ o ++ [.activate 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["巨斧袭击者", "恶魔召唤"], ["武神-倭"], ["禁忌的圣杯"], [], [], ["武神器-八咫"]], [[7150, 8000, 0], [1700, 2500],
      [1800]]), some ([["巨斧袭击者", "恶魔召唤"], ["武神-倭"], ["禁忌的圣杯"], [], [], ["武神器-八咫"]], [[6750, 8000, 0], [1700,
      2500], [1800]]), none, none, none, none, some ([["巨斧袭击者", "恶魔召唤"], ["武神-倭"], [], [], ["禁忌的圣杯"],
      ["武神器-八咫"]], [[6950, 8000, 0], [2100, 2500], [1800]])] := by decide +kernel

/-- 纹章变换：对方怪兽的攻击宣言时，从手卡特殊召唤 1 只「纹章兽」怪兽，那之后战斗阶段结束，手卡没有时不能发动。
小子防御：对方怪兽的攻击宣言时，解放 1 只英雄小子，那次攻击无效，那之后从卡组把 1 只「元素英雄」怪兽加入手卡，被攻击的英雄小子也可以解放；解放别的怪兽、卡组没有「元素英雄」怪兽时不行 -/
theorem puzzle810_trap_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := heraldryChange.toSet; let g := kidGuard.toSet;
    let r := heraldicBeastLeo; let x := axeRaider; let n := elementalHERONeos; let h := heroKid.toMonster;
    let v := compulsoryEvacuationDevice.toSet;
    let s := fun (h d : List Card) (c : List Monster) (l : List SetCard) => State.setup
      { monsters := [x.toMonster, x.toMonster] }
      { hand := h, monsters := c, deck := d, spellTraps := l }; let y := hyo.toMonster;
      let f := b ++ [Action.attack 0 (some 0), .pass];
    let c := fun t => p ++ [Action.choose (some t)];
    [see (s [x, r] [] [y] [k, v]) (f ++ [.activateSet 0 none] ++ c (.hand 1 false)),
      see (s [x, r] [] [y] [k, v]) (f ++ [.activateSet 0 none] ++ c (.hand 0 false)),
      see (s [x] [] [y] [k, v]) (f ++ [.activateSet 0 none]),
      see (s [] [x, n] [y, h] [g, v]) (f ++ [.activateSet 0 none [1]] ++ c (.deck 1 false)),
      see (s [] [x, n] [y, h] [g, v]) (f ++ [.activateSet 0 none [0]]),
      see (s [] [x] [y, h] [g, v]) (f ++ [.activateSet 0 none [1]]),
      see (s [] [x, n] [h, y] [g, v]) (f ++ [.activateSet 0 none [0]] ++ c (.deck 1 false))] =
    [some ([["巨斧袭击者", "巨斧袭击者"], ["冰", "纹章兽 狮子"], [], ["巨斧袭击者"], [], ["纹章变换"], [], []], [[8000, 8000, 1],
      [1700, 1700], [800, 2000]]), none, none, some ([["巨斧袭击者", "巨斧袭击者"], ["冰"], [], ["元素英雄 新宇侠"], [],
      ["英雄小子", "小子防御"], [], ["巨斧袭击者"]], [[8000, 8000, 0], [1700, 1700], [800]]), none, none, some ([["巨斧袭击者",
      "巨斧袭击者"], ["冰"], [], ["元素英雄 新宇侠"], [], ["英雄小子", "小子防御"], [], ["巨斧袭击者"]], [[8000, 8000, 0], [1700, 1700],
      [800]])] := by decide +kernel

/-- 增压：对方怪兽的攻击宣言时，自己场上的怪兽只有机械族「机人」怪兽（1 只以上）的场合，抽 2 张卡，有别的怪兽、有里侧表示的怪兽时不行。
自由解放：自己场上的怪兽被战斗破坏送去墓地时，以场上 2 只表侧表示怪兽为对象，洗回卡组，双方的都可以，里侧表示的不行 -/
theorem puzzle810_draw_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := supercharge.toSet; let g := libertyAtLast.toSet; let r := steamroid;
    let x := axeRaider; let m := fun (c : Card) => c.toMonster; let v := compulsoryEvacuationDevice.toSet;
    let y := hyo;
    let s := fun (a c : List Monster) (l : List SetCard) => State.setup { hand := [bookOfMoon], monsters := a }
      { monsters := c, deck := [x, y, x], spellTraps := l }; let f := b ++ [Action.attack 0 (some 0), .pass];
      let e := blueEyesWhiteDragon;
    let o := [Action.activateSet 0 none]; let d := b ++ [Action.attack 0 (some 0)] ++ p ++ p ++ [.pass];
    let t := fun w i j => [Action.activateSet 0 (some (.cards [⟨.mine, true, i⟩, ⟨w, true, j⟩]))];
    [see (s [m x] [m r, m gyroid] [k, v]) (f ++ o ++ p), see (s [m x] [m r, m y] [k, v]) (f ++ o),
      see (s [m x] [m r, gyroid.toMonster .faceDown] [k, v]) (f ++ o),
      see (s [m e, m x] [m r] [g, v]) (d ++ t .mine 0 1 ++ p), see (s [m e] [m r, m x] [g, v]) (d ++ t .opp 0 0 ++ p),
      see (s [m e, x.toMonster .faceDown] [m r] [g, v]) (d ++ t .mine 0 1)] =
    [some ([["巨斧袭击者"], ["蒸汽机人", "旋翼机人"], ["月之书"], ["巨斧袭击者", "冰"], [], ["增压"], [], ["巨斧袭击者"]], [[8000, 8000, 0],
      [1700], [1300, 1000]]), none, none, some ([[], [], ["月之书"], [], [], ["蒸汽机人", "自由解放"], ["青眼白龙", "巨斧袭击者"],
      ["巨斧袭击者", "冰", "巨斧袭击者"]], [[8000, 6300, 0], [], []]), some ([[], [], ["月之书"], [], [], ["蒸汽机人", "自由解放"],
      ["青眼白龙"], ["巨斧袭击者", "冰", "巨斧袭击者", "巨斧袭击者"]], [[8000, 6300, 0], [], []]), none] := by decide +kernel

/-! ## 残局 811：木天蓼猫、树熊海獭、海獭树熊

自己手卡有恶魔召唤（攻 2500，6 星），场上有树熊海獭（攻 100；1 回合 1 次，对方 1 只怪兽的攻击力变成 0）和海獭树熊（攻 1200；1 回合 1 次，自己 1 只怪兽的攻击力上升 1000），
这两个效果都要自己场上有别的兽族怪兽才能发动和处理；对手场上有木天蓼猫（攻 0；自己场上有别的兽族怪兽的话不会被攻击）和暗黑之狂犬（攻 1900，兽族），基本分 4700。

两个效果都用完，再解放树熊海獭召唤恶魔召唤。恶魔召唤打倒攻击力 0 的暗黑之狂犬，木天蓼猫就没有保护了：2500 + 2200。 -/

def puzzle811 (lp : Nat) : State :=
  State.setup
    { hand := [summonedSkull], monsters := [seaKoala.toMonster, treeOtter.toMonster] }
    { lp, monsters := [catnippedKitty.toMonster, madDogOfDarkness.toMonster] }

theorem puzzle811_line :
    (puzzle811 4700).isLethal [.ignite 0 [] (some (.monster .opp 1)), .pass, .pass,
      .ignite 1 [] (some (.monster .mine 1)), .pass, .pass, .summon 0 [0], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle811_wins : (puzzle811 4700).Wins := by win_search

theorem puzzle811_lp4701 : ¬ (puzzle811 4701).Wins := by no_win_search

/-- 木天蓼猫：1 回合 1 次，对方场上 1 只怪兽的守备力直到回合结束时变成 0（守备力已经是 0 的怪兽、里侧表示的怪兽不行）；自己场上有别的表侧表示的兽族怪兽的话，它不会被攻击：牛头人是兽战士族，
里侧表示的树熊海獭看不出是兽族，都不算 -/
theorem puzzle811_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := catnippedKitty; let x := axeRaider;
    let e := millenniumShield.toMonster .defense; let y := leotron.toMonster;
    let s := fun (a c : List Monster) => State.setup
      { monsters := a, spellTraps := [compulsoryEvacuationDevice.toSet] }
        { monsters := c, spellTraps := [compulsoryEvacuationDevice.toSet] };
    let i := fun j t => [Action.ignite j [] (some (.monster .opp t))]; let w := battleOx; let h := x.toMonster;
    let m := fun (c : Card) => c.toMonster;
    [see (s [m k, h] [e, y, h]) (i 0 0 ++ p), see (s [m k, h] [e, y, h]) (i 0 1),
      see (s [m k, h] [e, y, h]) (i 0 0 ++ p ++ i 0 2),
      see (s [m k, h] [e.hide, y]) (i 0 0),
      see (s [m k, h] [e, y]) (i 0 0 ++ p ++ b ++ [.attack 1 (some 0)] ++ p ++ p),
      see (s [h] [m k, m seaKoala]) (b ++ [.attack 0 (some 0)]),
      see (s [h] [m k, m seaKoala]) (b ++ [.attack 0 (some 1)] ++ p ++ p ++ [.toMain2]),
      see (s [h] [m k, m w]) (b ++ [.attack 0 (some 0)] ++ p ++ p),
      see (s [h] [m k, seaKoala.toMonster .faceDown]) (b ++ [.attack 0 (some 0)] ++ p ++ p)] =
    [some ([["木天蓼猫", "巨斧袭击者"], ["千年盾", "骑狮机兽", "巨斧袭击者"], [], []], [[8000, 8000, 0], [0, 1700], [0, 2000, 1700],
      [0, 0, 1150]]), none, none, none, some ([["木天蓼猫", "巨斧袭击者"], ["骑狮机兽"], [], ["千年盾"]], [[8000, 8000, 0], [0,
      1700], [2000], [0]]), none, some ([["巨斧袭击者"], ["木天蓼猫"], [], ["树熊海獭"]], [[8000, 6400, 1], [1700], [0],
      [500]]), some ([["巨斧袭击者"], ["牛头人"], [], ["木天蓼猫"]], [[8000, 6300, 0], [1700], [1700], [1000]]),
      some ([["巨斧袭击者"], ["树熊海獭"], [], ["木天蓼猫"]], [[8000, 6300, 0], [1700], [100], [1600]])] := by decide +kernel

/-- 树熊海獭：对方 1 只怪兽的攻击力变成 0（攻击力已经是 0 的不行）；海獭树熊：自己 1 只怪兽的攻击力上升 1000。自己场上要有别的兽族怪兽：没有的话、只有里侧表示的话不能发动；发动以后那只兽族怪兽离开了场上的话，
处理的时候也不满足，什么也不发生（发动效果的怪兽自己离开了场上的话，剩下的海獭树熊还是兽族，效果照样处理） -/
theorem puzzle811_koala_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := seaKoala.toMonster; let o := treeOtter.toMonster; let x := axeRaider.toMonster;
    let s := fun (a : List Monster) => State.setup { monsters := a, spellTraps := [compulsoryEvacuationDevice.toSet] }
      { monsters := [blueEyesWhiteDragon.toMonster, x], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let i := fun j w t => [Action.ignite j [] (some (.monster w t))];
    let c := fun t => [Action.activateSet 0 (some (.monster .mine t))];
    [see (s [k, o]) (i 0 .opp 0 ++ p ++ i 1 .mine 1 ++ p), see (s [k, x]) (i 0 .opp 0),
      see (s [k, x, treeOtter.toMonster .faceDown]) (i 0 .opp 0),
      see (s [k, k, x]) (i 0 .opp 0 ++ p ++ i 1 .opp 1 ++ p), see (s [k, k, x]) (i 0 .opp 0 ++ p ++ i 1 .opp 0),
      see (s [k, o]) (i 0 .opp 0 ++ c 1 ++ p), see (s [k, o]) (i 1 .mine 0 ++ c 0 ++ p),
      see (s [k, o]) (i 0 .opp 0 ++ c 0 ++ p), see (s [k, o]) (i 0 .opp 0 ++ p ++ i 0 .opp 1)] =
    [some ([["树熊海獭", "海獭树熊"], ["青眼白龙", "巨斧袭击者"], [], []], [[8000, 8000], [100, 2200], [0, 1700]]), none, none,
      some ([["树熊海獭", "树熊海獭", "巨斧袭击者"], ["青眼白龙", "巨斧袭击者"], [], []], [[8000, 8000], [100, 100, 1700], [0, 0]]),
      none, some ([["树熊海獭"], ["青眼白龙", "巨斧袭击者"], ["海獭树熊"], []], [[8000, 8000], [100], [3000, 1700]]),
      some ([["海獭树熊"], ["青眼白龙", "巨斧袭击者"], ["树熊海獭"], []], [[8000, 8000], [1200], [3000, 1700]]), some ([["海獭树熊"],
      ["青眼白龙", "巨斧袭击者"], ["树熊海獭"], []], [[8000, 8000], [1200], [0, 1700]]), none] := by decide +kernel

/-! ## 残局 812：贯青蛙

自己手卡有恶魔召唤（攻 2500，6 星），场上有黄泉青蛙（攻 100，「青蛙」怪兽）、贯青蛙（攻 400；可以直接攻击，给与对方战斗伤害时，自己场上有「贯青蛙」以外的「青蛙」怪兽的话可以破坏对方场上 1 张魔法·陷阱卡）和双生精灵
（攻 1900）；对手场上有小龙（攻 600）和和平使者（攻击力 1500 以上的怪兽不能攻击），基本分 2400。

召唤恶魔召唤要解放 1 只怪兽。黄泉青蛙不能解放，不然和平使者破坏不了；解放的是双生精灵：400 + 1900 + 100。 -/

def puzzle812 (lp : Nat) : State :=
  State.setup
    { hand := [summonedSkull],
      monsters := [treebornFrog.toMonster, unifrog.toMonster, geminiElf.toMonster] }
    { lp, monsters := [petitDragon.toMonster], spellTraps := [messengerOfPeace.toFaceUp none] }

theorem puzzle812_line :
    (puzzle812 2400).isLethal [.summon 0 [2], .pass, .pass, .toBattle, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass, .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass, .attack 2 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle812_wins : (puzzle812 2400).Wins := by win_search

theorem puzzle812_lp2401 : ¬ (puzzle812 2401).Wins := by no_win_search

/-- 贯青蛙可以直接攻击；给与对方战斗伤害时可以破坏对方场上 1 张魔法·陷阱卡，盖放的也行：自己场上要有「贯青蛙」以外的表侧表示的「青蛙」怪兽，另一只贯青蛙、别的怪兽、里侧表示的黄泉青蛙都不算；这个效果可以不发动 -/
theorem puzzle812_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.spellTraps.map (·.card),
          t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := unifrog; let f := treebornFrog; let x := axeRaider;
    let q := messengerOfPeace.toFaceUp none;
    let s := fun (a : List Monster) => State.setup { monsters := a, spellTraps := [compulsoryEvacuationDevice.toSet] }
      { monsters := [x.toMonster], spellTraps := [q, compulsoryEvacuationDevice.toSet] };
      let m := fun (c : Card) => c.toMonster;
    let d := b ++ [Action.attack 0 none] ++ p ++ p; let t := fun i => [Action.trigger 0 (some (.spellTrap .opp i))];
    [see (s [m k, m f]) (d ++ t 0 ++ p), see (s [m k, m f]) (d ++ t 1 ++ p), see (s [m k, m k]) (d ++ t 0),
      see (s [m k, m x]) (d ++ t 0),
      see (s [m k, f.toMonster .faceDown]) (d ++ t 0),
      see (s [m k, m f]) (d ++ [.trigger 0 (some (.spellTrap .mine 0))]),
      see (s [m k, m f]) (d ++ [.pass, .pass, .pass, .toMain2])] =
    [some ([["贯青蛙", "黄泉青蛙"], ["巨斧袭击者"], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 7600, 0], [400, 100], [1700]]),
      some ([["贯青蛙", "黄泉青蛙"], ["巨斧袭击者"], ["强制脱出装置"], ["和平使者"]], [[8000, 7600, 0], [400, 100], [1700]]), none,
      none, none, none, some ([["贯青蛙", "黄泉青蛙"], ["巨斧袭击者"], ["强制脱出装置"], ["和平使者", "强制脱出装置"]], [[8000, 7600, 1],
      [400, 100], [1700]])] := by decide +kernel

/-- 哥布林暗杀部队可以直接攻击，攻击过的话战斗阶段结束时变成守备表示，这回合不能再改变表示形式；哥布林佯动部队给与对方战斗伤害时可以抽 1 张卡，也会变成守备表示，它不能直接攻击；巨大兽人、
不屈斗士 磊磊攻击过的话战斗阶段结束时变成守备表示，没有攻击的话不变 -/
theorem puzzle812_goblin_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let x := axeRaider.toMonster; let y := hyo;
    let e := mysticalElf.toMonster .defense;
    let s := fun (a : Card) (c : List Monster) (l : List SetCard) => State.setup
      { monsters := [a.toMonster], deck := [y, y], spellTraps := l }
      { monsters := c }; let v := [compulsoryEvacuationDevice.toSet]; let d := b ++ [Action.attack 0 none] ++ p ++ p;
      let o := [Action.toMain2];
    let f := b ++ [Action.attack 0 (some 0)] ++ p ++ p;
    [see (s goblinBlackOps [x] []) (d ++ o), see (s goblinBlackOps [x] v) d,
      see (s goblinBlackOps [x] []) (d ++ o ++ [.changePosition 0]),
      see (s goblinDecoySquad [] []) (d ++ [.trigger 0 none] ++ p ++ o),
      see (s goblinDecoySquad [x] v) (b ++ [.attack 0 none]),
      see (s giantOrc [e] []) (f ++ o), see (s indomitableFighterLeiLei [x] []) (f ++ o),
      see (s giantOrc [x] []) (b ++ o)] =
    [some ([["哥布林暗杀部队"], ["巨斧袭击者"], [], []], [[8000, 6700, 1], [1300], [1700], [0]]), some ([["哥布林暗杀部队"],
      ["巨斧袭击者"], [], []], [[8000, 6700, 0], [1300], [1700], [1]]), none, some ([["哥布林佯动部队"], [], ["冰"], []],
      [[8000, 7000, 1], [1000], [], [0]]), none, some ([["巨大兽人"], [], [], []], [[8000, 8000, 1], [2200], [],
      [0]]), some ([["不屈斗士 磊磊"], [], [], []], [[8000, 7400, 1], [2300], [], [0]]), some ([["巨大兽人"], ["巨斧袭击者"],
      [], []], [[8000, 8000, 1], [2200], [1700], [1]])] := by decide +kernel

/-- 魅惑的女王 LV3（密码 87257460）的替身：用来试女王亲卫队（「魅惑的女王」怪兽）。

导入不了（把对方的怪兽当作装备魔法卡装备），这里只写卡名、数值和系列。 -/
def allureQueenLV3 : Card :=
  { name := "魅惑的女王 LV3",
    kind := .monster { level := 3, atk := 500, dfn := 500, race := .spellcaster, attr := .dark },
    series := ["LV", "Allure Queen"] }

/-! ## 残局 813：真文色龙、文色龙

自己手卡有旋风，场上有恶魔召唤（攻 2500）、双生精灵（攻 1900）、巨斧袭击者（攻 1700）和表侧表示的除虫网；对手场上有真文色龙（攻 2000；对方场上有魔法·陷阱卡的话，对方不能选择它作为攻击对象）和文色龙（攻 1400；
在场上攻击表示存在的话，对方不能选择别的怪兽作为攻击对象），基本分 2700。

自己的除虫网让真文色龙不会被攻击，也不能直接攻击。用旋风破坏自己的除虫网，先打倒文色龙，再打倒真文色龙：500 + 500 + 1700。 -/

def puzzle813 (lp : Nat) : State :=
  State.setup
    { hand := [mysticalSpaceTyphoon], monsters := [summonedSkull.toMonster, geminiElf.toMonster, axeRaider.toMonster],
      spellTraps := [insectBarrier.toFaceUp none] }
    { lp, monsters := [majioshaleon.toMonster, oshaleon.toMonster] }

theorem puzzle813_line :
    (puzzle813 2700).isLethal [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 1), .pass, .pass, .pass, .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle813_wins : (puzzle813 2700).Wins := by win_search

theorem puzzle813_lp2701 : ¬ (puzzle813 2701).Wins := by no_win_search

/-- 真文色龙：对方场上有魔法·陷阱卡（盖放的、表侧表示的都算）的话，对方不能选择它作为攻击对象，场上只有它的时候也不能直接攻击；没有的话可以攻击。它攻击守备表示的怪兽时有贯穿伤害（守备力和它的攻击力一样的话没有伤害）。文色龙：
在场上攻击表示存在的话，对方不能选择别的怪兽（里侧表示的也不行）作为攻击对象，守备表示、里侧表示的话没有这个效果；被战斗破坏送去墓地时，从卡组把 1 只攻击力 500 以下的爬虫类族怪兽加入手卡 -/
theorem puzzle813_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := majioshaleon; let o := oshaleon; let x := axeRaider;
    let e := mysticalElf.toMonster .defense; let u := summonedSkull;
    let s := fun (a c : List Monster) (l : List SetCard) => State.setup { monsters := a, spellTraps := l }
      { monsters := c, deck := [x, gigobyte, venomCobra, hyozanryu] }; let m := fun (c : Card) => c.toMonster;
    let a := fun t => b ++ [Action.attack 0 (some t)]; let c := compulsoryEvacuationDevice.toSet;
    let q := insectBarrier.toFaceUp none; let y := hyo.toMonster .faceDown;
    [see (s [m u] [m k, m x] [c]) (a 0), see (s [m u] [m k, m x] [q]) (a 0),
      see (s [m u] [m k, m x] []) (a 0 ++ p ++ p),
      see (s [m u] [m k] [c]) (b ++ [.attack 0 none]), see (s [m k] [e] []) (a 0 ++ p ++ p),
      see (s [m u] [m o, m x, y] [c]) (a 1),
      see (s [m u] [m o, m x, y] [c]) (a 2),
      see (s [m u] [m o, m x] [c]) (a 0 ++ p ++ p ++ [.trigger 0 none] ++ p ++ [.choose (some (.deck 1 false))]),
      see (s [m u] [m o, m x] [c]) (a 0 ++ p ++ p ++ [.trigger 0 none] ++ p ++ [.choose (some (.deck 3 false))]),
      see (s [m u] [o.toMonster .defense, m x] [c]) (a 1 ++ p ++ p),
      see (s [m u] [o.toMonster .faceDown, m x] [c]) (a 1 ++ p ++ p)] =
    [none, none, some ([["恶魔召唤"], ["巨斧袭击者"], [], [], [], ["真文色龙"]], [[8000, 7500], [2500], [1700]]), none,
      some ([["真文色龙"], ["圣精灵"], [], [], [], []], [[8000, 8000], [2000], [800]]), none, none, some ([["恶魔召唤"],
      ["巨斧袭击者"], [], ["义豪灵蜥"], [], ["文色龙"]], [[8000, 6900], [2500], [1700]]), none, some ([["恶魔召唤"], ["文色龙"],
      [], [], [], ["巨斧袭击者"]], [[8000, 7200], [2500], [1400]]), some ([["恶魔召唤"], ["文色龙"], [], [], [], ["巨斧袭击者"]],
      [[8000, 7200], [2500], [1400]])] := by decide +kernel

/-- 猎手猫头鹰：自己场上每有 1 只表侧表示的风属性怪兽上升 500 攻击力，有别的表侧表示的风属性怪兽的话，它不会被攻击（两只猎手猫头鹰的话谁都不能攻击）；胜利的引导者 芙蕾雅：自己场上有别的天使族怪兽的话不会被攻击，
另一只同名怪兽不算 -/
theorem puzzle813_owl_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := hunterOwl; let f := freyaSpiritOfVictory; let u := summonedSkull;
    let x := axeRaider;
    let s := fun (c : List Monster) => State.setup
      { monsters := [u.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] } { monsters := c };
    let a := fun t => b ++ [Action.attack 0 (some t)]; let m := fun (c : Card) => c.toMonster;
    [see (s [m k, m harpieLady]) (a 0), see (s [m k, m harpieLady]) (a 1 ++ p ++ p),
      see (s [m k, harpieLady.toMonster .faceDown]) (a 0 ++ p ++ p),
      see (s [m k, m x]) (a 0 ++ p ++ p), see (s [m k, m k]) (a 0), see (s [m f, m mokeyMokey]) (a 0),
      see (s [m f, m f]) (a 0 ++ p ++ p),
      see (s [m f, m mokeyMokey]) (a 1 ++ p ++ p), see (s [m k, m f]) (a 1 ++ p ++ p)] =
    [none, some ([["恶魔召唤"], ["猎手猫头鹰"], [], ["鹰身女郎"]], [[8000, 6800], [2500], [1500]]), some ([["恶魔召唤"],
      ["鹰身女郎"], [], ["猎手猫头鹰"]], [[8000, 7000], [2500], [1300]]), some ([["恶魔召唤"], ["巨斧袭击者"], [], ["猎手猫头鹰"]],
      [[8000, 7000], [2500], [1700]]), none, none, some ([["恶魔召唤"], ["胜利的引导者 芙蕾雅"], [], ["胜利的引导者 芙蕾雅"]], [[8000,
      6400], [2500], [500]]), some ([["恶魔召唤"], ["胜利的引导者 芙蕾雅"], [], ["悠悠"]], [[8000, 6200], [2500], [500]]),
      some ([["恶魔召唤"], ["猎手猫头鹰"], [], ["胜利的引导者 芙蕾雅"]], [[8000, 6000], [2500], [1500]])] := by decide +kernel

/-- 斯芬克斯 海尔拉克：不能攻击里侧守备表示的怪兽；诱饵机人：不能攻击别的表侧表示的怪兽；电池人-单一型：不能攻击它以外的雷族怪兽；电气螽斯：不能攻击别的「电气」怪兽，也不能以它们为效果的对象；女王亲卫队：
不能攻击「魅惑的女王」怪兽，它自己是里侧表示的话没有这个效果；真次世代风筝：不会被攻击，场上只有它的时候也不能直接攻击 -/
theorem puzzle813_shield_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let u := summonedSkull; let x := axeRaider; let d := hyo.toMonster .faceDown;
    let q := allureQueenLV3;
    let s := fun (c : List Monster) => State.setup
      { hand := [soulTaker], monsters := [u.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] }
        { monsters := c };
    let a := fun t => b ++ [Action.attack 0 (some t)]; let m := fun (c : Card) => c.toMonster;
    let g := fun t => [Action.activate 0 (some (.monster .opp t))];
    let v := { vindikiteRGenex.toMonster with sp := some .extra };
    [see (s [m hieracosphinx, d]) (a 1), see (s [m hieracosphinx, m x]) (a 1 ++ p ++ p),
      see (s [m decoyroid, m x]) (a 1),
      see (s [m decoyroid, d]) (a 1 ++ p ++ p), see (s [m batterymanD, m wattkid]) (a 1),
      see (s [m batterymanD, m x]) (a 1 ++ p ++ p),
      see (s [m watthopper, m wattkid]) (a 1), see (s [m watthopper, m wattkid]) (g 1),
      see (s [m watthopper, m wattkid]) (g 0 ++ p),
      see (s [m queensBodyguard, m q]) (a 1), see (s [m queensBodyguard, m q]) (a 0 ++ p ++ p),
      see (s [queensBodyguard.toMonster .faceDown, m q]) (a 1 ++ p ++ p),
      see (s [v, m x]) (a 0), see (s [v]) (b ++ [.attack 0 none])] =
    [none, some ([["恶魔召唤"], ["斯芬克斯 海尔拉克"], [], ["巨斧袭击者"]], [[8000, 7200], [2500], [2400]]), none,
      some ([["恶魔召唤"], ["诱饵机人"], [], ["冰"]], [[8000, 8000], [2500], [300]]), none, some ([["恶魔召唤"], ["电池人-单一型"],
      [], ["巨斧袭击者"]], [[8000, 7200], [2500], [0]]), none, none, some ([["恶魔召唤"], ["电气小子"], ["灵魂捕获者"], ["电气螽斯"]],
      [[8000, 9000], [2500], [1000]]), none, some ([["恶魔召唤"], ["魅惑的女王 LV3"], [], ["女王亲卫队"]], [[8000, 7200],
      [2500], [500]]), some ([["恶魔召唤"], ["女王亲卫队"], [], ["魅惑的女王 LV3"]], [[8000, 6000], [2500], [1700]]), none,
      none] := by decide +kernel

/-! ## 残局 814：棉花糖的眼镜

自己手卡有心变和旋风，场上有哥布林暗杀部队（攻 1300，可以直接攻击）和双生精灵（攻 1900）；对手场上有攻击表示的棉花糖（攻 300，不会被战斗破坏）、青眼白龙（攻 3000）、表侧表示的和平使者
（攻击力 1500 以上的怪兽不能攻击）和棉花糖的眼镜（自己场上有「棉花糖」的话，对方不能选择别的怪兽作为攻击对象），基本分 5300。

棉花糖不会被战斗破坏，可以被攻击好几次。心变拿走的是青眼白龙，旋风破坏和平使者，三只怪兽都攻击棉花糖：1000 + 1600 + 2700。 -/

def puzzle814 (lp : Nat) : State :=
  State.setup
    { hand := [changeOfHeart, mysticalSpaceTyphoon], monsters := [goblinBlackOps.toMonster, geminiElf.toMonster] }
    { lp, monsters := [marshmallon.toMonster, blueEyesWhiteDragon.toMonster],
      spellTraps := [marshmallonGlasses.toFaceUp none, messengerOfPeace.toFaceUp none] }

theorem puzzle814_line :
    (puzzle814 5300).isLethal [.activate 0 (some (.take .opp 1 .main)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 2 (some 0), .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle814_wins : (puzzle814 5300).Wins := by win_search

theorem puzzle814_lp5301 : ¬ (puzzle814 5301).Wins := by no_win_search

/-- 棉花糖的眼镜：对方场上有表侧表示的「棉花糖」的话，只能选择它作为攻击对象，也不能直接攻击（哥布林暗杀部队也不行）；棉花糖是里侧表示、不在场上，或者用旋风破坏了这张卡的话，没有这个限制。零零封锁：
攻击力是 0 的攻击表示怪兽不会被攻击，效果让攻击力变成 0 的怪兽也一样，守备表示的不受保护 -/
theorem puzzle814_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := marshmallonGlasses.toFaceUp none; let z := zerozerock.toFaceUp none;
    let w := marshmallon; let x := axeRaider.toMonster;
    let s := fun (a c : List Monster) (l : List SetCard) => State.setup
      { hand := [mysticalSpaceTyphoon], monsters := a, spellTraps := [compulsoryEvacuationDevice.toSet] }
      { monsters := c, spellTraps := l }; let a := fun t => b ++ [Action.attack 0 (some t)];
      let g := goblinBlackOps.toMonster;
    let o := dipity; let h := [Action.activate 0 (some (.spellTrap .opp 0))] ++ p;
    let d := b ++ [Action.attack 0 none];
    [see (s [x] [w.toMonster, x] [k]) (a 1), see (s [x] [w.toMonster, x] [k]) (a 0 ++ p ++ p),
      see (s [x] [w.toMonster .faceDown, x] [k]) (a 1 ++ p ++ p),
      see (s [x] [hyo.toMonster, x] [k]) (a 0 ++ p ++ p), see (s [g] [w.toMonster, x] [k]) d,
      see (s [g] [x] [k]) (d ++ p ++ p),
      see (s [g] [w.toMonster, x] [k]) (h ++ d ++ p ++ p), see (s [x] [o.toMonster, hyo.toMonster] [z]) (a 0),
      see (s [x] [o.toMonster .defense] [z]) (a 0 ++ p ++ p),
      see (s [x, seaKoala.toMonster, battleOx.toMonster, catnippedKitty.toMonster] [hyo.toMonster] [z])
        ([.ignite 1 [] (some (.monster .opp 0))] ++ p ++ a 0),
      see (s [x] [o.toMonster] [z]) (h ++ a 0 ++ p ++ p)] =
    [none, some ([["巨斧袭击者"], ["棉花糖", "巨斧袭击者"], [], []], [[8000, 6600], [1700], [300, 1700]]), some ([[],
      ["棉花糖"], ["巨斧袭击者"], ["巨斧袭击者"]], [[8000, 8000], [], [300]]), some ([["巨斧袭击者"], ["巨斧袭击者"], [], ["冰"]],
      [[8000, 7100], [1700], [1700]]), none, some ([["哥布林暗杀部队"], ["巨斧袭击者"], [], []], [[8000, 6700], [1300],
      [1700]]), some ([["哥布林暗杀部队"], ["棉花糖", "巨斧袭击者"], ["旋风"], ["棉花糖的眼镜"]], [[8000, 6700], [1300], [300, 1700]]),
      none, some ([["巨斧袭击者"], [], [], ["皮蒂"]], [[8000, 8000], [1700], []]), none, some ([["巨斧袭击者"], [], ["旋风"],
      ["零零封锁", "皮蒂"]], [[8000, 6300], [1700], []])] := by decide +kernel

/-! ## 残局 815：血风燕、猎手猫头鹰

自己手卡有鸟人（攻 1800，风属性鸟兽族）和紫翠玉龙（攻 2000，光属性龙族），场上有血风燕（攻 1700，自己场上每有 1 只鸟兽族怪兽上升 100；1 回合 1 次，自己场上有 3 只以上鸟兽族怪兽的话，
可以破坏对方场上 1 张魔法·陷阱卡）和猎手猫头鹰（攻 1000，自己场上每有 1 只表侧表示的风属性怪兽上升 500）；对手场上有小龙（攻 600）和和平使者（攻击力 1500 以上的怪兽不能攻击），基本分 5200。

召唤的是攻击力低一些的鸟人，这样有 3 只鸟兽族怪兽，和平使者可以破坏：2000 + 2000 + 1800 - 600。 -/

def puzzle815 (lp : Nat) : State :=
  State.setup
    { hand := [skyScout, alexandriteDragon], monsters := [battlestorm.toMonster, hunterOwl.toMonster] }
    { lp, monsters := [petitDragon.toMonster], spellTraps := [messengerOfPeace.toFaceUp none] }

theorem puzzle815_line :
    (puzzle815 5200).isLethal [.summon 0 [], .pass, .pass, .ignite 0 [] (some (.spellTrap .opp 0)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle815_wins : (puzzle815 5200).Wins := by win_search

theorem puzzle815_lp5201 : ¬ (puzzle815 5201).Wins := by no_win_search

/-- 血风燕：自己场上每有 1 只鸟兽族怪兽上升 100 攻击力；1 回合 1 次，破坏对方场上 1 张魔法·陷阱卡，自己场上要有 3 只以上表侧表示的鸟兽族怪兽：处理的时候只剩 2 只的话什么也不发生，还有 3 只的话照样处理；
不能以自己的卡为对象 -/
theorem puzzle815_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.spellTraps.map (·.card),
          t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := battlestorm.toMonster; let w := harpieLady.toMonster; let v := phantomGryphon.toMonster;
    let x := axeRaider.toMonster;
    let s := fun (a : List Monster) => State.setup { monsters := a, spellTraps := [compulsoryEvacuationDevice.toSet] }
      { monsters := [x], spellTraps := [compulsoryEvacuationDevice.toSet, messengerOfPeace.toFaceUp none] };
    let i := fun t => [Action.ignite 0 [] (some (.spellTrap .opp t))];
    [see (s [k, w, v]) (i 1 ++ p), see (s [k, w]) (i 1), see (s [k, w, x]) (i 1),
      see (s [k, w, phantomGryphon.toMonster .faceDown]) (i 1),
      see (s [k, w, v]) (i 1 ++ [.activateSet 0 (some (.monster .mine 2))] ++ p),
      see (s [k, w, v, birdface.toMonster]) (i 1 ++ [.activateSet 0 (some (.monster .mine 2))] ++ p),
      see (s [k, w, v]) (i 0 ++ p ++ i 0), see (s [k, w, v]) [.ignite 0 [] (some (.spellTrap .mine 0))]] =
    [some ([["血风燕", "鹰身女郎", "幻之狮鹫"], ["巨斧袭击者"], ["强制脱出装置"], ["强制脱出装置"], [], []], [[8000, 8000], [2000, 1300,
      2000], [1700]]), none, none, none, some ([["血风燕", "鹰身女郎"], ["巨斧袭击者"], ["强制脱出装置"], ["和平使者"], ["幻之狮鹫"], []],
      [[8000, 8000], [1900, 1300], [1700]]), some ([["血风燕", "鹰身女郎", "鸟面人"], ["巨斧袭击者"], ["强制脱出装置"], [], ["幻之狮鹫"],
      []], [[8000, 8000], [2000, 1300, 1600], [1700]]), none, none] := by decide +kernel

/-! ## 残局 816：火山弹、僵尸之主

自己的基本分是 1500，场上有僵尸之主（攻 1800；把手卡 1 只怪兽送去墓地，从双方墓地特殊召唤 1 只 4 星以下的不死族怪兽），盖放着雷破（丢弃 1 张手卡，破坏 1 张卡），墓地有火山弹（1 回合 1 次，
支付 500 基本分，从卡组把 1 张「火山弹」加入手卡，这张卡在墓地才能发动和处理）和僵尸男孩（攻 2000），卡组有 2 张火山弹；对手场上有宇宙女王（攻 2900），基本分 3800。

「1 回合 1 次」是每一张火山弹各算各的。第一次加入手卡的火山弹丢给雷破，它在墓地还能再发动一次，第二张送给僵尸之主：1800 + 2000。 -/

def puzzle816 (lp : Nat) : State :=
  State.setup
    { lp := 1500, monsters := [zombieMaster.toMonster], spellTraps := [raigekiBreak.toSet],
      grave := [volcanicShell, zombino], deck := [volcanicShell, volcanicShell] }
    { lp, monsters := [cosmoQueen.toMonster] }

theorem puzzle816_line :
    (puzzle816 3800).isLethal [.activateGrave 0 none [], .pass, .pass, .choose (some (.deck 0 false)),
      .activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass, .activateGrave 2 none [], .pass, .pass,
      .choose (some (.deck 0 false)), .ignite 0 [0] (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle816_wins : (puzzle816 3800).Wins := by win_search

theorem puzzle816_lp3801 : ¬ (puzzle816 3801).Wins := by no_win_search

/-- 火山弹：在墓地支付 500 基本分，从卡组把 1 张「火山弹」加入手卡。1 回合 1 次是每一张各算各的：墓地有两张的话可以各发动一次，同一张不能发动两次；卡组没有「火山弹」、基本分不够的话不能发动；
处理的时候这张卡不在墓地了的话（D.D.乌鸦）什么也不发生，基本分已经支付了 -/
theorem puzzle816_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.opp.hand, t.me.grave, t.opp.grave, t.me.deck, t.opp.deck, t.me.banished,
          t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := volcanicShell; let x := axeRaider; let y := hyo;
    let s := fun (n : Nat) (g d : List Card) (h : List Card) => State.setup
      { lp := n, grave := g, deck := d, spellTraps := [compulsoryEvacuationDevice.toSet] }
        { hand := h, monsters := [x.toMonster] };
    let a := fun i => [Action.activateGrave i none]; let c := fun i => p ++ [Action.choose (some (.deck i false))];
    let z := dDCrow;
    [see (s 2000 [k] [y, k] []) (a 0 ++ c 1), see (s 2000 [k, x, k] [k, y, k] []) (a 0 ++ c 0 ++ a 2 ++ c 1),
      see (s 2000 [k, x, k] [k, y, k] []) (a 0 ++ c 0 ++ a 0), see (s 2000 [k] [y] []) (a 0),
      see (s 400 [k] [k] []) (a 0),
      see (s 2000 [k] [y, k] [z]) (a 0 ++ [.activate 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["火山弹"], [], ["火山弹"], [], ["冰"], [], [], []], [[1500, 8000], [], [1700]]), some ([["火山弹", "火山弹"],
      [], ["巨斧袭击者", "火山弹", "火山弹"], [], ["冰"], [], [], []], [[1000, 8000], [], [1700]]), none, none, none,
      some ([[], [], [], ["D.D.乌鸦"], ["冰", "火山弹"], [], ["火山弹"], []], [[1500, 8000], [], [1700]])] := by decide +kernel

/-- 僵尸之主：把手卡 1 只怪兽送去墓地，以自己或者对方墓地 1 只 4 星以下的不死族怪兽为对象，特殊召唤那只怪兽。送去墓地的必须是怪兽，8 星的、不是不死族的怪兽不能作为对象，刚送去墓地的不死族怪兽可以；
处理的时候僵尸之主不在场上了的话什么也不发生；1 回合 1 次 -/
theorem puzzle816_zombie_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := zombieMaster.toMonster; let z := zombino; let y := dragonZombie; let w := skullServant; let f := hyo;
    let v := cosmoQueen;
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, monsters := [k], spellTraps := [compulsoryEvacuationDevice.toSet] }
      { grave := [y, v], monsters := [f.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] };
      let i := fun j t => [Action.ignite 0 [j] (some t)];
    [see (s [f, hinotama] [z]) (i 0 (.grave .mine 0) ++ p), see (s [f, hinotama] [z]) (i 0 (.grave .opp 0) ++ p),
      see (s [f, hinotama] [z]) (i 1 (.grave .mine 0)),
      see (s [f] [z]) (i 0 (.grave .opp 1)), see (s [f] [v]) (i 0 (.grave .mine 0)),
      see (s [f, w] []) (i 1 (.grave .mine 0) ++ p),
      see (s [f] [z]) (i 0 (.grave .mine 0) ++ [.activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s [f, f] [z, y]) (i 0 (.grave .mine 0) ++ p ++ i 0 (.grave .mine 0))] =
    [some ([["僵尸之主", "僵尸男孩"], ["冰"], ["火球"], [], ["冰"], ["龙僵尸", "宇宙女王"]], [[8000, 8000], [1800, 2000], [800]]),
      some ([["僵尸之主", "龙僵尸"], ["冰"], ["火球"], [], ["僵尸男孩", "冰"], ["宇宙女王"]], [[8000, 8000], [1800, 1600], [800]]),
      none, none, none, some ([["僵尸之主", "白骨"], ["冰"], ["冰"], [], [], ["龙僵尸", "宇宙女王"]], [[8000, 8000], [1800,
      300], [800]]), some ([[], ["冰"], ["僵尸之主"], [], ["僵尸男孩", "冰"], ["龙僵尸", "宇宙女王", "强制脱出装置"]], [[8000, 8000],
      [], [800]]), none] := by decide +kernel

/-! ## 残局 817：永火破坏王、熔岩战士

自己手卡有熔岩燃素人（送去墓地的场合，自己场上的「熔岩」怪兽的攻击力上升 300），场上有永火破坏王（攻 2300；战斗破坏对方怪兽送去墓地时给与对方 1600 伤害，自己没有手卡才能发动和处理）和熔岩战士（攻 1800；
战斗破坏对方怪兽时给与对方那只怪兽的原本攻击力的伤害，自己墓地有 4 种以上卡名不同的「熔岩」怪兽才能发动和处理），盖放着雷破，墓地有熔岩炮手、熔岩焚烧者、熔岩风神翼龙；对手场上有双生精灵（攻 1900）、巨斧袭击者
（攻 1700）和青眼白龙（攻 3000），基本分 4300。

丢弃熔岩燃素人发动雷破，破坏青眼白龙：手卡没有了，墓地的「熔岩」怪兽也有 4 种了，熔岩战士的攻击力变成 2100，可以打倒双生精灵：600 + 1600 + 200 + 1900。 -/

def puzzle817 (lp : Nat) : State :=
  State.setup
    { hand := [lavalPhlogis], monsters := [infernityDestroyer.toMonster, lavalWarrior.toMonster],
      spellTraps := [raigekiBreak.toSet], grave := [lavalCannon, lavalBurner, lavalCoatl] }
    { lp, monsters := [geminiElf.toMonster, axeRaider.toMonster, blueEyesWhiteDragon.toMonster] }

theorem puzzle817_line :
    (puzzle817 4300).isLethal [.activateSet 0 (some (.monster .opp 2)) [0], .pass, .pass, .trigger 0 none,
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass] = true := by decide +kernel

theorem puzzle817_wins : (puzzle817 4300).Wins := by win_search

theorem puzzle817_lp4301 : ¬ (puzzle817 4301).Wins := by no_win_search

/-- 永火破坏王：战斗破坏对方怪兽送去墓地时给与对方 1600 伤害，自己有手卡的话不能发动。熔岩战士：战斗破坏对方怪兽时，给与对方那只怪兽的原本攻击力的伤害，自己墓地要有 4 种以上卡名不同的「熔岩」怪兽，两张同名卡只算 1 种 -/
theorem puzzle817_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, if t.phase == .main2 then 1 else 0], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := infernityDestroyer; let l := lavalWarrior; let x := axeRaider;
    let y := hyo; let q := lavalCannon; let u := lavalBurner;
    let s := fun (a : Card) (h g : List Card) (c : Monster) => State.setup
      { hand := h, grave := g, monsters := [a.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] }
      { monsters := [c, x.toMonster] }; let f := b ++ [Action.attack 0 (some 0)] ++ p ++ p;
      let t := [Action.trigger 0 none] ++ p; let z := lavalCoatl;
    [see (s k [] [] y.toMonster) (f ++ t), see (s k [y] [] y.toMonster) (f ++ t),
      see (s k [y] [] y.toMonster) (f ++ p), see (s k [y] [] y.toMonster) (f ++ p ++ [.pass, .toMain2]),
      see (s l [] [q, u, z, lavalPhlogis] x.toMonster) (f ++ t),
      see (s l [] [q, u, z, z] x.toMonster) (f ++ p ++ [.pass, .toMain2]),
      see (s l [] [q, u, z, lavalPhlogis, x] (y.toMonster .defense)) (f ++ t)] =
    [some ([["永火破坏王"], ["巨斧袭击者"], [], [], [], ["冰"]], [[8000, 4900, 0], [2300], [1700]]), none,
      some ([["永火破坏王"], ["巨斧袭击者"], ["冰"], [], [], ["冰"]], [[8000, 6500, 0], [2300], [1700]]), some ([["永火破坏王"],
      ["巨斧袭击者"], ["冰"], [], [], ["冰"]], [[8000, 6500, 1], [2300], [1700]]), some ([["熔岩战士"], ["巨斧袭击者"], [], [],
      ["熔岩炮手", "熔岩焚烧者", "熔岩风神翼龙", "熔岩燃素人"], ["巨斧袭击者"]], [[8000, 6200, 0], [1800], [1700]]), some ([["熔岩战士"],
      ["巨斧袭击者"], [], [], ["熔岩炮手", "熔岩焚烧者", "熔岩风神翼龙", "熔岩风神翼龙"], ["巨斧袭击者"]], [[8000, 7900, 1], [1800], [1700]]),
      some ([["熔岩战士"], ["巨斧袭击者"], [], [], ["熔岩炮手", "熔岩焚烧者", "熔岩风神翼龙", "熔岩燃素人", "巨斧袭击者"], ["冰"]], [[8000, 7200,
      0], [1800], [1700]])] := by decide +kernel

/-! ## 残局 818：元素英雄 水泡侠

自己手卡有元素英雄 水泡侠（攻 800；手卡只有这 1 张卡的话可以特殊召唤，召唤成功时场上没有别的卡、没有手卡的话抽 2 张卡）和灵魂捕获者（破坏对方 1 只怪兽，对方回复 1000 基本分），卡组有巨斧袭击者
（攻 1700）和死者苏生；对手场上有青眼白龙（攻 3000），基本分 4500。

先用掉灵魂捕获者，手卡只剩元素英雄 水泡侠，这样可以特殊召唤并且抽 2 张卡，死者苏生再从对方墓地特殊召唤青眼白龙：800 + 1700 + 3000 - 1000。 -/

def puzzle818 (lp : Nat) : State :=
  State.setup
    { hand := [elementalHEROBubbleman, soulTaker], deck := [axeRaider, monsterReborn] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle818_line :
    (puzzle818 4500).isLethal [.activate 1 (some (.monster .opp 0)), .pass, .pass, .proc 0 false [],
      .trigger 0 none, .pass, .pass, .activate 1 (some (.grave .opp 0)), .pass, .pass, .summon 0 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle818_wins : (puzzle818 4500).Wins := by win_search

theorem puzzle818_lp4501 : ¬ (puzzle818 4501).Wins := by no_win_search

/-- 元素英雄 水泡侠：手卡只有这 1 张卡的话可以特殊召唤；召唤、反转召唤、特殊召唤成功时，自己场上没有别的卡、没有手卡的话可以抽 2 张卡。场上有盖放的卡、有别的手卡的话不能发动；连锁强制脱出装置让它回到手卡的话，
它自己不算手卡，照样抽 2 张 -/
theorem puzzle818_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := elementalHEROBubbleman; let x := axeRaider; let y := hyo; let v := compulsoryEvacuationDevice.toSet;
    let s := fun (h : List Card) (a : List Monster) (l r : List SetCard) => State.setup
      { hand := h, deck := [x, y, x], monsters := a, spellTraps := l }
      { monsters := [x.toMonster], spellTraps := r }; let o := [Action.proc 0 false []];
      let t := [Action.trigger 0 none];
    [see (s [k] [] [] []) (o ++ t ++ p), see (s [k, y] [] [] []) o, see (s [k] [] [] []) ([.summon 0 []] ++ t ++ p),
      see (s [] [k.toMonster .faceDown] [] []) ([.changePosition 0] ++ t ++ p), see (s [k] [] [v] []) (o ++ t),
      see (s [k] [y.toMonster] [v] []) (o ++ t),
      see (s [k] [] [] [v]) (o ++ t ++ [.activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s [k, y] [] [v] []) ([.summon 0 []] ++ t)] =
    [some ([["元素英雄 水泡侠"], ["巨斧袭击者"], ["巨斧袭击者", "冰"], [], [], [], ["巨斧袭击者"], []], [[8000, 8000], [800], [1700]]),
      none, some ([["元素英雄 水泡侠"], ["巨斧袭击者"], ["巨斧袭击者", "冰"], [], [], [], ["巨斧袭击者"], []], [[8000, 8000], [800],
      [1700]]), some ([["元素英雄 水泡侠"], ["巨斧袭击者"], ["巨斧袭击者", "冰"], [], [], [], ["巨斧袭击者"], []], [[8000, 8000],
      [800], [1700]]), none, none, some ([[], ["巨斧袭击者"], ["元素英雄 水泡侠", "巨斧袭击者", "冰"], [], [], [], ["巨斧袭击者"], []],
      [[8000, 8000], [], [1700]]), none] := by decide +kernel

/-- D-精神：自己场上没有「命运英雄」怪兽的话，从手卡特殊召唤 1 只 4 星以下的「命运英雄」怪兽；里侧表示的看不出是「命运英雄」，场上有别的怪兽没有关系；手卡没有能特殊召唤的怪兽的话不能发动 -/
theorem puzzle818_spirit_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := dSpirit; let d := destinyHERODunker; let n := destinyHEROCaptainTenacious; let x := axeRaider;
    let u := destinyHEROMalicious;
    let s := fun (h : List Card) (a : List Monster) => State.setup { hand := k :: h, monsters := a }
      { monsters := [n.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] };
      let o := [Action.activate 0 none]; let c := fun i => p ++ [Action.choose (some (.hand i false))];
    [see (s [x, d] []) (o ++ c 1), see (s [x, d] [x.toMonster]) (o ++ c 1), see (s [x, d] [n.toMonster]) o,
      see (s [x, d] [n.toMonster .faceDown]) (o ++ c 1), see (s [x, u] []) o, see (s [x, d] []) (o ++ c 0)] =
    [some ([["命运英雄 扣杀人"], ["命运英雄 顽强人"], ["巨斧袭击者"], [], ["D-精神"], []], [[8000, 8000], [1200], [800]]),
      some ([["巨斧袭击者", "命运英雄 扣杀人"], ["命运英雄 顽强人"], ["巨斧袭击者"], [], ["D-精神"], []], [[8000, 8000], [1700, 1200],
      [800]]), none, some ([["命运英雄 顽强人", "命运英雄 扣杀人"], ["命运英雄 顽强人"], ["巨斧袭击者"], [], ["D-精神"], []], [[8000, 8000],
      [800, 1200], [800]]), none, none] := by decide +kernel

/-- 漏洞人X、Y、Z：召唤成功时，自己场上有表侧表示的前一只（X 要 Y，Y 要 Z，Z 要 X）的话，从卡组特殊召唤另一只；里侧表示的、别的漏洞人不算，卡组没有要特殊召唤的那只的话不能发动。
处理的时候那一只不在场上了的话什么也不发生，召唤的这只离开了场上没有关系 -/
theorem puzzle818_bug_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.deck,
          t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let x := crashbugX; let y := crashbugY; let z := crashbugZ; let e := hyo;
    let s := fun (h : Card) (d : List Card) (a : List Monster) => State.setup
      { hand := [h], deck := d, monsters := a, spellTraps := [compulsoryEvacuationDevice.toSet] }
      { monsters := [e.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] }; let o := [Action.summon 0 []];
      let t := [Action.trigger 0 none]; let c := p ++ [Action.choose (some (.deck 1 false))];
    [see (s x [e, z] [y.toMonster]) (o ++ t ++ c), see (s y [e, x] [z.toMonster]) (o ++ t ++ c),
      see (s z [e, y] [x.toMonster]) (o ++ t ++ c),
      see (s x [e, z] [y.toMonster .faceDown]) (o ++ t), see (s x [e, z] [z.toMonster]) (o ++ t),
      see (s x [e, y] [y.toMonster]) (o ++ t),
      see (s x [e, z] [y.toMonster]) (o ++ t ++ [.activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s x [e, z] [y.toMonster]) (o ++ t ++ [.activateSet 0 (some (.monster .mine 1))] ++ c)] =
    [some ([["漏洞人Y", "漏洞人X", "漏洞人Z"], ["冰"], [], [], ["冰"], []], [[8000, 8000], [1400, 0, 0], [800]]),
      some ([["漏洞人Z", "漏洞人Y", "漏洞人X"], ["冰"], [], [], ["冰"], []], [[8000, 8000], [0, 1400, 0], [800]]),
      some ([["漏洞人X", "漏洞人Z", "漏洞人Y"], ["冰"], [], [], ["冰"], []], [[8000, 8000], [0, 0, 1400], [800]]), none,
      none, none, some ([["漏洞人X"], ["冰"], ["漏洞人Y"], [], ["冰", "漏洞人Z"], []], [[8000, 8000], [0], [800]]),
      some ([["漏洞人Y", "漏洞人Z"], ["冰"], ["漏洞人X"], [], ["冰"], []], [[8000, 8000], [1400, 0], [800]])] := by decide +kernel

/-! ## 残局 819：超魔导剑士-黑魔导剑士、黑魔法神官

自己手卡有灵魂捕获者（破坏对方 1 只怪兽，对方回复 1000 基本分）和心变，盖放着强制脱出装置；对手有 1 张手卡，场上有超魔导剑士-黑魔导剑士（攻 2900；魔法卡发动时，丢弃 1 张手卡，那个发动无效）和黑魔法神官
（攻 3200；陷阱卡发动时，那个发动无效），基本分 2200。

对手只有 1 张手卡，只能无效 1 张魔法卡。先对超魔导剑士-黑魔导剑士发动灵魂捕获者：对手不无效的话，它被破坏，心变得到黑魔法神官，3200 - 1000；无效的话，心变得到黑魔法神官，没有它来无效了，
强制脱出装置让超魔导剑士-黑魔导剑士回到额外卡组：3200。先用心变的话会被无效，赢不了。 -/

def puzzle819 (lp : Nat) : State :=
  State.setup
    { hand := [soulTaker, changeOfHeart], spellTraps := [compulsoryEvacuationDevice.toSet] }
    { lp, hand := [hyo], monsters := [{ darkPaladin.toMonster with sp := some .extra }, sorcererOfDarkMagic.toMonster] }

theorem puzzle819_line :
    (puzzle819 2200).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.take .opp 0 .main)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle819_wins : (puzzle819 2200).Wins := by win_search

theorem puzzle819_lp2201 : ¬ (puzzle819 2201).Wins := by no_win_search

/-- 超魔导剑士-黑魔导剑士：场上和双方墓地每有 1 只龙族怪兽上升 500 攻击力；魔法卡发动时，丢弃 1 张手卡，那个发动无效并且破坏，没有手卡的话不能发动，不能对陷阱卡发动；处理的时候它不在场上了的话不无效，手卡已经丢了；
1 回合可以用几次 -/
theorem puzzle819_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := { darkPaladin.toMonster with sp := some .extra }; let x := axeRaider; let g := blueEyesWhiteDragon;
    let y := hyo;
    let s := fun (c : List Monster) (h : List Card) (l r : List SetCard) => State.setup
      { hand := [hinotama, raigeki], monsters := [petitDragon.toMonster], grave := [g, x], spellTraps := l }
      { hand := h, monsters := c, grave := [g], spellTraps := r }; let o := [Action.activate 0 none];
      let q := [Action.quick 0 none [0]]; let v := compulsoryEvacuationDevice.toSet;
    [see (s [k] [y] [v] []) (o ++ q ++ p),
      see (s [k] [y] [v] []) (o ++ q ++ [.activateSet 0 (some (.monster .opp 0))] ++ p),
      see (s [k] [] [] [v]) (o ++ q),
      see (s [k] [y] [v] []) ([.activateSet 0 (some (.monster .opp 0))] ++ q),
      see (s [k] [y, x] [] []) ([.activate 1 none] ++ q ++ p ++ o ++ q ++ p)] =
    [some ([["小龙"], ["超魔导剑士-黑魔导剑士"], ["雷击"], [], ["青眼白龙", "巨斧袭击者", "火球"], ["青眼白龙", "冰"], [], []], [[8000, 8000],
      [600], [4400]]), some ([["小龙"], [], ["雷击"], [], ["青眼白龙", "巨斧袭击者", "强制脱出装置", "火球"], ["青眼白龙", "冰"], [],
      ["超魔导剑士-黑魔导剑士"]], [[8000, 7500], [600], []]), none, none, some ([["小龙"], ["超魔导剑士-黑魔导剑士"], [], [], ["青眼白龙",
      "巨斧袭击者", "雷击", "火球"], ["青眼白龙", "冰", "巨斧袭击者"], [], []], [[8000, 8000], [600], [4400]])] := by decide +kernel

/-- 黑魔法神官：解放自己场上 2 只 6 星以上的魔法师族怪兽，从手卡特殊召唤（里侧表示的也可以解放），4 星的、不是魔法师族的不行；陷阱卡发动时，那个发动无效并且破坏，处理的时候它不在场上了的话不无效；
对方连锁别的陷阱卡的话可以再发动一次 -/
theorem puzzle819_priest_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := sorcererOfDarkMagic; let u := cosmoQueen; let w := darkMagician; let x := axeRaider;
    let v := compulsoryEvacuationDevice.toSet;
    let s := fun (h : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, spellTraps := [v] }
        { monsters := [x.toMonster], spellTraps := [v, trapHole.toSet] };
    let o := fun l => [Action.proc 0 false l]; let e := ancientElf;
    let a := [Action.summon 0 [], .pass, .activateSet 1 none];
    let q := [Action.quick 0 none []]; let c := [Action.activateSet 0 (some (.monster .mine 0))];
    [see (s [k] [u.toMonster, w.toMonster]) (o [0, 4]),
      see (s [k] [u.toMonster, w.toMonster .faceDown, x.toMonster]) (o [0, 4]),
      see (s [k] [u.toMonster, e.toMonster]) (o [0, 4]),
      see (s [k] [u.toMonster, w.toMonster, x.toMonster]) (o [0, 8]),
      see (s [x] [k.toMonster]) (a ++ q ++ p),
      see (s [x] [k.toMonster]) (a ++ q ++ c ++ p),
      see (s [x] [k.toMonster]) (a ++ q ++ c ++ q ++ p)] =
    [some ([["黑魔法神官"], ["巨斧袭击者"], [], [], ["宇宙女王", "黑魔术师"], [], ["强制脱出装置"], ["强制脱出装置", "落穴"]], [[8000, 8000],
      [3200], [1700]]), some ([["巨斧袭击者", "黑魔法神官"], ["巨斧袭击者"], [], [], ["宇宙女王", "黑魔术师"], [], ["强制脱出装置"],
      ["强制脱出装置", "落穴"]], [[8000, 8000], [1700, 3200], [1700]]), none, none, some ([["黑魔法神官", "巨斧袭击者"],
      ["巨斧袭击者"], [], [], [], ["落穴"], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [3200, 1700], [1700]]), some ([[],
      ["巨斧袭击者"], ["黑魔法神官"], [], ["巨斧袭击者"], ["强制脱出装置", "落穴"], ["强制脱出装置"], []], [[8000, 8000], [], [1700]]),
      some ([["黑魔法神官", "巨斧袭击者"], ["巨斧袭击者"], [], [], [], ["强制脱出装置", "落穴"], ["强制脱出装置"], []], [[8000, 8000], [3200,
      1700], [1700]])] := by decide +kernel

/-- 自然木鳞龙：陷阱卡发动时，从自己墓地把 2 张卡除外，那个发动无效并且破坏；墓地只有 1 张的话不能发动。光芒使者 基亚·弗里德：魔法·陷阱卡发动时，从自己墓地把 1 只战士族怪兽除外，那个发动无效并且破坏，
自己场上有不是战士族的表侧表示怪兽的话不能发动，里侧表示的没有关系。自然地龟无效的是怪兽的效果，不能对陷阱卡发动 -/
theorem puzzle819_guard_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.banished,
          t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := { naturiaBarkion.toMonster with sp := some .extra };
    let l := { naturiaLandoise.toMonster with sp := some .extra }; let g := lightrayGearfried;
    let x := axeRaider; let y := hyo; let v := compulsoryEvacuationDevice.toSet; let e := mysticalElf;
    let z := hinotama;
    let s := fun (a : List Monster) (h d : List Card) (c : List Monster) => State.setup
      { hand := h, grave := d, monsters := a, spellTraps := [v] }
      { monsters := c, spellTraps := [v] };
      let n := [Action.activate 0 none, .activateSet 0 (some (.monster .mine 0))];
      let q := fun d => [Action.quick 0 none d];
    [see (s [k] [z] [x, y, e] [x.toMonster]) (n ++ q [0, 2] ++ p), see (s [k] [z] [x] [x.toMonster]) (n ++ q [0]),
      see (s [g.toMonster, x.toMonster] [z] [x, y] [x.toMonster]) (n ++ q [0] ++ p),
      see (s [g.toMonster, e.toMonster] [z] [x, y] [x.toMonster]) (n ++ q [0]),
      see (s [g.toMonster, e.toMonster .faceDown] [z] [x, y] [x.toMonster]) (n ++ q [1] ++ p),
      see (s [g.toMonster] [z] [e] [x.toMonster]) (n ++ q [0]),
      see (s [l, x.toMonster] [z, sparks] [] [x.toMonster]) (n ++ q [0])] =
    [some ([["自然木鳞龙"], ["巨斧袭击者"], [], [], ["冰", "火球"], ["强制脱出装置"], ["强制脱出装置"], [], ["巨斧袭击者", "圣精灵"], []],
      [[8000, 7500], [2500], [1700]]), none, some ([["光芒使者 基亚·弗里德", "巨斧袭击者"], ["巨斧袭击者"], [], [], ["冰", "火球"],
      ["强制脱出装置"], ["强制脱出装置"], [], ["巨斧袭击者"], []], [[8000, 7500], [2800, 1700], [1700]]), none,
      some ([["光芒使者 基亚·弗里德", "圣精灵"], ["巨斧袭击者"], [], [], ["巨斧袭击者", "火球"], ["强制脱出装置"], ["强制脱出装置"], [], ["冰"], []],
      [[8000, 7500], [2800, 800], [1700]]), none, none] := by decide +kernel

/-- 自然地龟：怪兽的效果发动时，从手卡把 1 张魔法卡送去墓地，那个发动无效并且破坏；送去墓地的必须是魔法卡；处理的时候它不在场上了的话不无效；不能对陷阱卡发动 -/
theorem puzzle819_turtle_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let l := { naturiaLandoise.toMonster with sp := some .extra }; let y := hyo; let z := hinotama;
    let e := mysticalElf;
    let s := fun (h : List Card) (a : List Monster) => State.setup
      { monsters := a, spellTraps := [compulsoryEvacuationDevice.toSet] }
        { hand := h, monsters := [l], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let i := [Action.ignite 0 [] (some (.monster .opp 0))]; let q := fun d => [Action.quick 0 none d];
    let a := [seaKoala.toMonster, battleOx.toMonster, catnippedKitty.toMonster];
    [see (s [y, z] a) (i ++ q [1] ++ p), see (s [y, z] a) (i ++ q [0]), see (s [e, y] a) (i ++ q [0]),
      see (s [y, z] a) (i ++ q [1] ++ [.activateSet 0 (some (.monster .opp 0))] ++ p),
      see (s [y, z] a) ([.activateSet 0 (some (.monster .opp 0))] ++ q [1])] =
    [some ([["牛头人", "木天蓼猫"], ["自然地龟"], [], ["冰"], ["树熊海獭"], ["火球"], [], []], [[8000, 8000], [1700, 0], [2350]]),
      none, none, some ([["树熊海獭", "牛头人", "木天蓼猫"], [], [], ["冰"], ["强制脱出装置"], ["火球"], [], ["自然地龟"]], [[8000,
      8000], [100, 1700, 0], []]), none] := by decide +kernel

/-- 光芒使者 基亚·弗里德：自己墓地有 5 种以上卡名不同的光属性怪兽的话可以从手卡特殊召唤；同名的只算 1 种，别的属性不算 -/
theorem puzzle819_light_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let k := lightrayGearfried; let a := alexandriteDragon; let c := ancientElf; let d := bindingChain;
    let e := bioMage; let f := crocodile; let x := axeRaider;
    let s := fun (g : List Card) => State.setup { hand := [k], grave := g } { monsters := [x.toMonster] };
    let o := [Action.proc 0 false []];
    [see (s [a, c, d, e, f]) o, see (s [a, c, d, e, e]) o, see (s [a, c, d, e, x]) o, see (s [a, c, d, x, e, f]) o] =
    [some ([["光芒使者 基亚·弗里德"], ["巨斧袭击者"], [], [], ["紫翠玉龙", "古代精灵", "封印之锁", "生化僧侣", "卡骆鳄鱼"], []], [[8000, 8000],
      [2800], [1700]]), none, none, some ([["光芒使者 基亚·弗里德"], ["巨斧袭击者"], [], [], ["紫翠玉龙", "古代精灵", "封印之锁", "巨斧袭击者",
      "生化僧侣", "卡骆鳄鱼"], []], [[8000, 8000], [2800], [1700]])] := by decide +kernel

/-! ## 残局 820：孩星老爷

自己场上有冰（攻 800）、贯青蛙（攻 400，可以直接攻击）和巨噬者X（攻 2000），都是水属性，额外卡组有孩星老爷（攻 1400；水属性怪兽 2 只；场上的水属性怪兽的攻击力·守备力上升 500，
炎属性怪兽的攻击力·守备力下降 400）；对手场上有火焰支配者（攻 1500）和燃烧士兵（攻 1700），都是炎属性，基本分 2000。

用冰和贯青蛙连接召唤孩星老爷：巨噬者X 的攻击力变成 2500，孩星老爷是 1900，对手的怪兽只剩 1100 和 1300：1400 + 600。 -/

def puzzle820 (lp : Nat) : State :=
  State.setup
    { monsters := [hyo.toMonster, unifrog.toMonster, megalosmasherX.toMonster], extra := [mistarBoy] }
    { lp, monsters := [flameRuler.toMonster, darkfireSoldier1.toMonster] }

theorem puzzle820_line :
    (puzzle820 2000).isLethal [.extraSummon 0 [0, 1] false (.emz false), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle820_wins : (puzzle820 2000).Wins := by win_search

theorem puzzle820_lp2001 : ¬ (puzzle820 2001).Wins := by no_win_search

/-- 六只连接怪兽都让场上（双方）一种属性的怪兽的攻击力·守备力上升 500，另一种属性的下降 400，不会低于 0：金毛妇（地、风）、孩星老爷（水、炎）、小懒奇美拉（炎、水）、巨蝇（风、地）、见习魔娘（暗、光）、极超流星（光、
暗）；孩星老爷的素材是 2 只水属性怪兽 -/
theorem puzzle820_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let m := fun (c : Card) => { c.toMonster with sp := some .extra }; let x := darkfireSoldier1; let w := hyo;
    let v := alexandriteDragon; let g := axeRaider; let u := harpieLady; let d := summonedSkull;
    let a := [x, w, v, g, u].map (·.toMonster);
    let s := fun (c : Card) => State.setup { monsters := [m c, d.toMonster] } { monsters := a };
    let o := fun (h : List Monster) (c : Card) => (State.setup
      { monsters := h, extra := [c] } { monsters := a }, [Action.extraSummon 0 [0, 1] false (.emz false)]);
    let z := fun (q : State × List Action) => see q.1 q.2;
    [see (s missusRadiant) [], see (s mistarBoy) [], see (s duelittleChimera) [], see (s greatfly) [],
      see (s weeWitchsApprentice) [], see (s hipHoshiningen) [],
      z (o [w.toMonster, c7ColoredFish.toMonster] mistarBoy), z (o [w.toMonster, g.toMonster] mistarBoy)] =
    [some ([["金毛妇", "恶魔召唤"], ["燃烧士兵", "冰", "紫翠玉龙", "巨斧袭击者", "鹰身女郎"], [], []], [[8000, 8000], [1900, 2500],
      [1700, 800, 2000, 2200, 900], [1150, 1200, 100, 1650, 1000]]), some ([["孩星老爷", "恶魔召唤"], ["燃烧士兵", "冰",
      "紫翠玉龙", "巨斧袭击者", "鹰身女郎"], [], []], [[8000, 8000], [1900, 2500], [1300, 1300, 2000, 1700, 1300], [750,
      1700, 100, 1150, 1400]]), some ([["小懒奇美拉", "恶魔召唤"], ["燃烧士兵", "冰", "紫翠玉龙", "巨斧袭击者", "鹰身女郎"], [], []],
      [[8000, 8000], [1900, 2500], [2200, 400, 2000, 1700, 1300], [1650, 800, 100, 1150, 1400]]), some ([["巨蝇",
      "恶魔召唤"], ["燃烧士兵", "冰", "紫翠玉龙", "巨斧袭击者", "鹰身女郎"], [], []], [[8000, 8000], [1900, 2500], [1700, 800, 2000,
      1300, 1800], [1150, 1200, 100, 750, 1900]]), some ([["见习魔娘", "恶魔召唤"], ["燃烧士兵", "冰", "紫翠玉龙", "巨斧袭击者",
      "鹰身女郎"], [], []], [[8000, 8000], [1900, 3000], [1700, 800, 1600, 1700, 1300], [1150, 1200, 0, 1150,
      1400]]), some ([["极超流星", "恶魔召唤"], ["燃烧士兵", "冰", "紫翠玉龙", "巨斧袭击者", "鹰身女郎"], [], []], [[8000, 8000], [1900,
      2100], [1700, 800, 2500, 1700, 1300], [1150, 1200, 600, 1150, 1400]]), some ([["孩星老爷"], ["燃烧士兵", "冰",
      "紫翠玉龙", "巨斧袭击者", "鹰身女郎"], [], []], [[8000, 8000], [1900], [1300, 1300, 2000, 1700, 1300], [750, 1700, 100,
      1150, 1400]]), none] := by decide +kernel

/-- 孩星老爷被战斗或者卡的效果破坏的场合，可以从自己墓地把 1 只水属性怪兽加入手卡，自己的卡破坏它也算；弹回额外卡组不是破坏，不能发动；可以不发动 -/
theorem puzzle820_burial_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let k := { mistarBoy.toMonster with sp := some .extra }; let w := hyo;
    let x := axeRaider; let r := raigekiBreak.toSet; let v := compulsoryEvacuationDevice.toSet;
    let s := fun (h g : List Card) (l : List SetCard) => State.setup
      { hand := h, grave := g, monsters := [k], spellTraps := l }
      { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [v] };
      let t := fun i => [Action.trigger 0 (some (.grave .mine i))];
    let o := [Action.activateSet 0 (some (.monster .mine 0)) [0]] ++ p;
    let a := b ++ [Action.attack 0 (some 0)] ++ p ++ p;
    [see (s [w] [x] [r, v]) (o ++ t 1 ++ p), see (s [w] [x] [r, v]) (o ++ t 0),
      see (s [x] [w, x] [v]) (a ++ t 0 ++ p),
      see (s [x] [w] [v]) [.activateSet 0 (some (.monster .mine 0)), .pass, .pass],
      see (s [x] [w] [v]) (a ++ [.pass, .pass, .pass, .toMain2])] =
    [some ([[], ["青眼白龙"], ["冰"], [], ["巨斧袭击者", "孩星老爷", "雷破"], [], [], []], [[8000, 8000], [], [3000]]), none,
      some ([[], ["青眼白龙"], ["巨斧袭击者", "冰"], [], ["巨斧袭击者", "孩星老爷"], [], [], []], [[6900, 8000], [], [3000]]),
      some ([[], ["青眼白龙"], ["巨斧袭击者"], [], ["冰", "强制脱出装置"], [], ["孩星老爷"], []], [[8000, 8000], [], [3000]]),
      some ([[], ["青眼白龙"], ["巨斧袭击者"], [], ["冰", "孩星老爷"], [], [], []], [[6900, 8000], [], [3000]])] := by decide +kernel

/-- 螺丝刺猬：自己场上有表侧表示的调整的话，可以从墓地特殊召唤，每一张各算各的；链犬：自己场上正好有 2 只表侧表示的兽族怪兽的话，可以从墓地特殊召唤，多了少了都不行。处理的时候不满足条件的话什么也不发生，
这样特殊召唤的怪兽从场上离开的场合除外 -/
theorem puzzle820_hedgehog_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := quillboltHedgehog; let l := chainDog; let n := nitroSynchron; let x := axeRaider; let e := seaKoala;
    let f := treeOtter;
    let s := fun (g : List Card) (a : List Monster) => State.setup
      { grave := g, monsters := a, spellTraps := [compulsoryEvacuationDevice.toSet] }
        { monsters := [x.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let r := fun i => [Action.rise true i none []]; let m := fun (c : Card) => c.toMonster;
    let c := fun w i => [Action.activateSet 0 (some (.monster w i))];
    [see (s [x, k] [m n]) (r 1 ++ p), see (s [x, k] [m x]) (r 1), see (s [x, k] [n.toMonster .faceDown]) (r 1),
      see (s [k] [m n]) (r 0 ++ c .mine 0 ++ p),
      see (s [k] [m n]) (r 0 ++ p ++ c .mine 1 ++ p), see (s [l] [m e, m f]) (r 0 ++ p), see (s [l] [m e, m x]) (r 0),
      see (s [l] [m e, m f, m e]) (r 0),
      see (s [l] [m e, m f, treeOtter.toMonster .faceDown]) (r 0 ++ p),
      see (s [l] [m e, m f]) (r 0 ++ c .mine 0 ++ p), see (s [k, k] [m n]) (r 0 ++ p ++ r 0 ++ p)] =
    [some ([["氮素同调士", "螺丝刺猬"], ["巨斧袭击者"], [], [], ["巨斧袭击者"], [], [], []], [[8000, 8000], [300, 800], [1700]]),
      none, none, some ([[], ["巨斧袭击者"], ["氮素同调士"], [], ["螺丝刺猬"], ["强制脱出装置"], [], []], [[8000, 8000], [],
      [1700]]), some ([["氮素同调士"], ["巨斧袭击者"], [], [], ["强制脱出装置"], [], ["螺丝刺猬"], []], [[8000, 8000], [300],
      [1700]]), some ([["树熊海獭", "海獭树熊", "链犬"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [100, 1200,
      1600], [1700]]), none, none, some ([["树熊海獭", "海獭树熊", "海獭树熊", "链犬"], ["巨斧袭击者"], [], [], [], [], [], []],
      [[8000, 8000], [100, 1200, 1200, 1600], [1700]]), some ([["海獭树熊"], ["巨斧袭击者"], ["树熊海獭"], [], ["链犬"],
      ["强制脱出装置"], [], []], [[8000, 8000], [1200], [1700]]), some ([["氮素同调士", "螺丝刺猬", "螺丝刺猬"], ["巨斧袭击者"], [], [],
      [], [], [], []], [[8000, 8000], [300, 800, 800], [1700]])] := by decide +kernel

/-- 天法院：1 回合 1 次，自己场上有表侧表示的 1 星天使族怪兽的话，从手卡特殊召唤 1 只天使族怪兽；4 星的天使族怪兽、里侧表示的不算；处理的时候那只 1 星怪兽不在场上了的话什么也不发生 -/
theorem puzzle820_court_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let k := courtOfJustice.toFaceUp none; let f := freyaSpiritOfVictory; let d := dunamesDarkWitch;
    let x := axeRaider; let y := dancingElf; let v := compulsoryEvacuationDevice.toSet;
    let s := fun (h : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, spellTraps := [k, v] } { monsters := [x.toMonster], spellTraps := [v] };
    let o := [Action.activateField 0 0 none]; let c := fun i => p ++ [Action.choose (some (.hand i false))];
    [see (s [x, d] [f.toMonster]) (o ++ c 1), see (s [x, d] [f.toMonster]) (o ++ c 0), see (s [x, d] [d.toMonster]) o,
      see (s [x, d] [f.toMonster .faceDown]) o,
      see (s [x, d] [y.toMonster]) (o ++ [.activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s [d, d] [f.toMonster]) (o ++ c 0 ++ o)] =
    [some ([["胜利的引导者 芙蕾雅", "神力女武神"], ["巨斧袭击者"], ["巨斧袭击者"], []], [[8000, 8000], [500, 2200], [1700]]),
      none, none, none, some ([[], ["巨斧袭击者"], ["巨斧袭击者", "神力女武神", "舞蹈精灵"], []], [[8000, 8000], [],
      [1700]]), none] := by decide +kernel

/-- 重力之斧-咆哮：装备怪兽的攻击力上升 500，对方场上的怪兽不能改变表示形式（包括反转召唤），这张卡的控制者的怪兽没有关系；装备给对方的怪兽也一样；旋风破坏了它的话又可以改变 -/
theorem puzzle820_axe_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.spellTraps.map (·.card),
          t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let k := gravityAxeGrarl; let x := axeRaider; let e := mysticalElf; let q := { x.toMonster with id := 7 };
    let s := fun (h : List Card) (a : List Monster) (l r : List SetCard) => State.setup
      { hand := h, monsters := a, spellTraps := l }
      { monsters := [q], spellTraps := r }; let c := fun i => [Action.changePosition i];
      let v := mysticalSpaceTyphoon; let z := achachaArcher.toMonster .faceDown;
    let o := [k.toFaceUp (some 7)]; let w := compulsoryEvacuationDevice.toSet;
    [see (s [] [e.toMonster .defense] [w] o) (c 0), see (s [] [z] [w] o) (c 0),
      see (s [v] [e.toMonster .defense] [] o) ([.activate 0 (some (.spellTrap .opp 0))] ++ p ++ c 0),
      see (s [k] [x.toMonster, e.toMonster .defense] [] []) ([.activate 0 (some (.monster .mine 0))] ++ p ++ c 1),
      see (s [k] [x.toMonster] [] []) ([.activate 0 (some (.monster .opp 0))] ++ p ++ c 0)] =
    [none, none, some ([["圣精灵"], ["巨斧袭击者"], [], []], [[8000, 8000], [800], [1700], [1]]), some ([["巨斧袭击者",
      "圣精灵"], ["巨斧袭击者"], ["重力之斧-咆哮"], []], [[8000, 8000], [2200, 800], [1700], [1, 1]]), some ([["巨斧袭击者"],
      ["巨斧袭击者"], ["重力之斧-咆哮"], []], [[8000, 8000], [1700], [2200], [0]])] := by decide +kernel

/-- 超能破坏者：支付 1000 基本分，破坏对方场上 1 张盖放的魔法·陷阱卡，表侧表示的不行；魔导化士 马特：从卡组把 1 张「魔导书」魔法卡送去墓地；闪闪枪兵：自己场上没有怪兽、对方场上有怪兽的话可以特殊召唤；邪神机-狱炎：
不解放也能召唤；X-剑士 珀修尔：不会被战斗破坏 -/
theorem puzzle820_more_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let x := axeRaider; let d := destructotron.toMonster;
    let g := foolOfProphecy.toMonster; let y := hyo; let v := compulsoryEvacuationDevice.toSet;
    let s := fun (n : Nat) (h : List Card) (a c : List Monster) => State.setup
      { lp := n, hand := h, monsters := a, deck := [y, spellbookOfWisdom], spellTraps := [v] }
      { monsters := c, spellTraps := [insectBarrier.toFaceUp none, v] };
      let i := fun t => [Action.ignite 0 [] (some (.spellTrap .opp t))];
    [see (s 2000 [] [d] []) (i 1 ++ p), see (s 2000 [] [d] []) (i 0), see (s 900 [] [d] []) (i 1),
      see (s 900 [] [g] []) ([.ignite 0 [] none] ++ p ++ [.choose (some (.deck 1 false))]),
      see (s 900 [] [g] []) ([.ignite 0 [] none] ++ p ++ [.choose (some (.deck 0 false))]),
      see (s 900 [gillagillancer] [] [x.toMonster]) [.proc 0 false []],
      see (s 900 [gillagillancer] [d] [x.toMonster]) [.proc 0 false []],
      see (s 900 [malevolentMechGokuEn] [d] [x.toMonster]) ([.summon 0 []] ++ p),
      see (s 900 [] [x.toMonster] [xSaberPashuul.toMonster .defense]) (b ++ [.attack 0 (some 0)] ++ p ++ p)] =
    [some ([["超能破坏者"], [], [], [], [], ["强制脱出装置"], ["强制脱出装置"], ["除虫网"]], [[1000, 8000], [1600], []]), none,
      none, some ([["魔导化士 马特"], [], [], [], ["律法之魔导书"], [], ["强制脱出装置"], ["除虫网", "强制脱出装置"]], [[900, 8000],
      [1600], []]), none, some ([["闪闪枪兵"], ["巨斧袭击者"], [], [], [], [], ["强制脱出装置"], ["除虫网", "强制脱出装置"]], [[900,
      8000], [2200], [1700]]), none, some ([["超能破坏者", "邪神机-狱炎"], ["巨斧袭击者"], [], [], [], [], ["强制脱出装置"], ["除虫网",
      "强制脱出装置"]], [[900, 8000], [1600, 2400], [1700]]), some ([["巨斧袭击者"], ["X-剑士 珀修尔"], [], [], [], [],
      ["强制脱出装置"], ["除虫网", "强制脱出装置"]], [[900, 8000], [1700], [100]])] := by decide +kernel

end YuGiOh.Puzzles
