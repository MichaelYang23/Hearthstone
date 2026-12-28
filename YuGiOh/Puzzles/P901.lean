import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 901～925

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 901：燕返

自己手卡有机巧参谋 二四八（攻 500；召唤·特殊召唤成功时，场上 1 只怪兽的表示形式变更）、幻之狮鹫（攻 2000）和死者苏生，墓地有另一只机巧参谋 二四八和暗魔界的战士 暗黑之剑（攻 1800）。对方场上有哥布林突击部队
（攻 2300，守 0），盖放着燕返（特殊召唤成功时发动的怪兽的效果，发动无效并破坏）。

燕返只管特殊召唤的怪兽。机巧参谋 二四八要用手卡的那只通常召唤，死者苏生留给暗黑之剑：1800。 -/

def puzzle901 (lp : Nat) : State :=
  State.setup
    { hand := [karakuriStrategistMdl248Nishipachi, phantomGryphon, monsterReborn],
      grave := [karakuriStrategistMdl248Nishipachi, darkBlade] }
    { lp, monsters := [goblinAttackForce.toMonster], spellTraps := [swallowFlip.toSet] }

theorem puzzle901_line :
    (puzzle901 1800).isLethal [.activate 2 (some (.grave .mine 1)), .pass, .pass, .summon 0 [],
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle901_wins : (puzzle901 1800).Wins := by win_search

theorem puzzle901_lp1801 : ¬ (puzzle901 1801).Wins := by no_win_search

/-- 燕返：怪兽在特殊召唤成功时发动的效果，发动无效并破坏，自己的怪兽的效果也可以；用死者苏生、用自己的规则特殊召唤的都算。通常召唤成功时发动的效果、起动效果、魔法卡都不行 -/
theorem puzzle901_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let a := fun (i : Nat) => some (Target.grave .mine i); let u := Action.activateSet 0 none;
    let k := swallowFlip; let r := karakuriStrategistMdl248Nishipachi; let w := lyriluscTurquoiseWarbler;
    let t := some (Target.monster .opp 0);
    let s := fun (h g t : List Card) (l : List Monster) => State.setup
      { hand := h, grave := g, monsters := l, spellTraps := [k.toSet, v] }
        { monsters := [y], grave := t, spellTraps := [k.toSet, v] };
    [see (s [monsterReborn] [r] [] []) ([.activate 0 (a 0)] ++ p ++ [.trigger 0 t, u] ++ p),
      see (s [monsterReborn] [r] [] []) ([.activate 0 (a 0)] ++ p ++ [.trigger 0 t, .pass, u] ++ p),
      see (s [r] [] [] []) ([.summon 0 []] ++ [.trigger 0 t] ++ p),
      see (s [r] [] [] []) [.summon 0 [], .trigger 0 t, u],
      see (s [w, w] [] [] []) ([.proc 0 false []] ++ [.trigger 0 none, u] ++ p),
      see (s [w, w] [] [] []) ([.proc 0 false []] ++ [.trigger 0 none] ++ p ++ [.choose (some (.hand 0 false))]),
      see (s [] [] [] [cannonSoldier.toMonster, y]) [.ignite 0 [1] none, u],
      see (s [hinotama] [] [] []) [.activate 0 none, u]] =
    [some ([[], ["巨斧袭击者"], [], [], ["死者苏生", "机巧参谋 二四八"], ["燕返"]], [[8000, 8000], [], [1700], [1150]]),
      some ([[], ["巨斧袭击者"], [], [], ["死者苏生", "机巧参谋 二四八", "燕返"], []], [[8000, 8000], [], [1700], [1150]]),
      some ([["机巧参谋 二四八"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [500], [1700], [1150]]), none, some ([[],
      ["巨斧袭击者"], ["抒情歌鸲-绿松石莺"], [], ["抒情歌鸲-绿松石莺"], ["燕返"]], [[8000, 8000], [], [1700], [1150]]),
      some ([["抒情歌鸲-绿松石莺", "抒情歌鸲-绿松石莺"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [100, 100], [1700],
      [1150]]), none, none] := by decide +kernel

/-- 共同战线：自己场上有 2 只相同等级的表侧表示怪兽的场合，陷阱卡的发动无效并破坏，自己的陷阱卡也可以。等级不同的、只有 1 只的、另一只是里侧表示的、2 只超量怪兽（没有等级）都不行，魔法卡的发动不行 -/
theorem puzzle901_front_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let a := fun (i : Nat) => some (Target.grave .mine i); let u := Action.activateSet 0 none;
    let k := unitedFront; let o := opticlops.toMonster; let q := special gemKnightPearl.toMonster .extra;
    let s := fun (h t : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := [y, o], spellTraps := t.map (·.toSet), grave := [hyo], deck := [hinotama] }
        { monsters := l, spellTraps := [k.toSet, v] }; let x := Action.activateSet 0 none;
    [see (s [] [jarOfGreed]  [y, o]) ([x, u] ++ p),
      see (s [] [callOfTheHaunted] [y, o]) ([.activateSet 0 (a 0), u] ++ p),
      see (s [] [jarOfGreed] [y, hyo.toMonster]) [x, u], see (s [] [jarOfGreed] [y]) [x, u],
      see (s [] [jarOfGreed] [y, opticlops.toMonster .faceDown]) [x, u], see (s [] [jarOfGreed] [q, q]) [x, u],
      see (s [hinotama] [] [y, o]) [.activate 0 none, u],
      see (s [] [jarOfGreed, k] [y]) ([x, .pass, .activateSet 0 none] ++ p),
      see (s [] [jarOfGreed] [y, o]) ([x] ++ p)] =
    [some ([["巨斧袭击者", "红色独眼巨人"], ["巨斧袭击者", "红色独眼巨人"], [], [], [], ["强制脱出装置"], ["冰", "强欲之瓶"], ["共同战线"]], [[8000,
      8000], [1700, 1800], [1700, 1800]]), some ([["巨斧袭击者", "红色独眼巨人"], ["巨斧袭击者", "红色独眼巨人"], [], [], [],
      ["强制脱出装置"], ["冰", "活死人的呼声"], ["共同战线"]], [[8000, 8000], [1700, 1800], [1700, 1800]]), none, none, none,
      none, none, some ([["巨斧袭击者", "红色独眼巨人"], ["巨斧袭击者"], [], [], [], ["共同战线", "强制脱出装置"], ["冰", "共同战线", "强欲之瓶"],
      []], [[8000, 8000], [1700, 1800], [1700]]), some ([["巨斧袭击者", "红色独眼巨人"], ["巨斧袭击者", "红色独眼巨人"], ["火球"], [],
      [], ["共同战线", "强制脱出装置"], ["冰", "强欲之瓶"], []], [[8000, 8000], [1700, 1800], [1700, 1800]])] := by decide +kernel

/-- 现金返还：对方支付基本分的发动无效，那张卡回到卡组：魔法卡、怪兽的效果、陷阱卡都可以，从额外卡组来的怪兽回到额外卡组。没有代价的、代价是把自己解放的都不行 -/
theorem puzzle901_cash_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i); let u := Action.activateSet 0 none;
    let k := cashBack; let r := theAgentOfCreationVenus; let f := special gemKnightPhantomQuartz.toMonster .extra;
    let g := gemKnightGarnet;
    let s := fun (h : List Card) (l : List Monster) (t c : List Card) => State.setup
      { hand := h, monsters := l, spellTraps := t.map (·.toSet), grave := [g, gemKnightTourmaline],
        extra := [gemKnightTopaz], deck := [mysticalShineBall] }
      { hand := c, monsters := [y], spellTraps := [k.toSet, magicJammer.toSet, v] };
    [see (s [brainControl] [] [] []) ([.activate 0 (some (.take .opp 0 .main)), u] ++ p),
      see (s [] [r.toMonster] [] []) ([.ignite 0 [] none, u] ++ p), see (s [hinotama] [] [] []) [.activate 0 none, u],
      see (s [] [exiledForce.toMonster] [] []) [.ignite 0 [0] (m 0), u],
      see (s [hinotama] [] [sevenToolsOfTheBandit] [hyo])
        ([.activate 0 none, .activateSet 1 none [0], .activateSet 0 none, u] ++ p),
      see (s [hinotama] [] [sevenToolsOfTheBandit] [hyo])
        ([.activate 0 none, .activateSet 1 none [0], .activateSet 0 none] ++ p),
      see (s [] [f] [] []) ([.ignite 0 [] none, u] ++ p)] =
    [some ([[], ["巨斧袭击者"], [], [], ["宝石骑士·红榴", "宝石骑士·黄碧"], ["现金返还"], ["神圣球体", "洗脑"], [], ["宝石骑士·黄玉"], []],
      [[7200, 8000], [], [1700]]), some ([[], ["巨斧袭击者"], [], [], ["宝石骑士·红榴", "宝石骑士·黄碧"], ["现金返还"], ["神圣球体",
      "创造之代行者 维纳斯"], [], ["宝石骑士·黄玉"], []], [[7500, 8000], [], [1700]]), none, none, some ([[], ["巨斧袭击者"], [],
      [], ["宝石骑士·红榴", "宝石骑士·黄碧", "火球"], ["冰", "现金返还", "魔法干扰阵"], ["神圣球体", "盗贼的七道具"], [], ["宝石骑士·黄玉"], []],
      [[7000, 8000], [], [1700]]), some ([[], ["巨斧袭击者"], [], [], ["宝石骑士·红榴", "宝石骑士·黄碧", "盗贼的七道具", "火球"], ["冰",
      "魔法干扰阵"], ["神圣球体"], [], ["宝石骑士·黄玉"], []], [[7000, 7500], [], [1700]]), some ([[], ["巨斧袭击者"], [], [],
      ["宝石骑士·红榴", "宝石骑士·黄碧"], ["现金返还"], ["神圣球体"], [], ["宝石骑士·黄玉", "宝石骑士·幽晶原核"], []], [[7000, 8000], [],
      [1700]])] := by decide +kernel

/-- 纹章的记录：对方的超量怪兽把超量素材取除来发动的效果，发动无效并破坏；不是超量怪兽的效果、魔法卡都不行 -/
theorem puzzle901_record_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster; let u := Action.activateSet 0 none;
    let k := heraldryRecord;
    let x :=
      { special number17LeviathanDragon.toMonster .extra with xyzMats := [(hyo, false), (petitDragon, false)] };
    let s := fun (h : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [v] } { monsters := [y], spellTraps := [k.toSet, v] };
    [see (s [] [x]) ([.ignite 0 [0] none, u] ++ p), see (s [] [x]) ([.ignite 0 [0] none] ++ p),
      see (s [] [cannonSoldier.toMonster, y]) [.ignite 0 [1] none, u], see (s [hinotama] [x]) [.activate 0 none, u]] =
    [some ([[], ["巨斧袭击者"], ["冰", "No.17 海恶龙", "小龙"], ["纹章的记录"]], [[8000, 8000], [], [1700]]),
      some ([["No.17 海恶龙"], ["巨斧袭击者"], ["冰"], []], [[8000, 8000], [2500], [1700]]), none, none] := by decide +kernel

/-! ## 残局 902：神之忠告

自己场上有巨斧袭击者（攻 1700）和红色独眼巨人（攻 1800），盖放着神之忠告（自己盖放的卡只有这张卡的场合，支付 3000 基本分，发动无效并破坏）和突进（攻击力上升 700）。对方场上有哥布林突击部队（攻 2300），
盖放着神圣防护罩 -反射镜力-（攻击宣言时发动，攻击表示的怪兽全部破坏）。

盖放着突进的话神之忠告不能发动，所以突进要在攻击之前先发动：100 + 1800。 -/

def puzzle902 (lp : Nat) : State :=
  State.setup
    { monsters := [axeRaider.toMonster, opticlops.toMonster],
      spellTraps := [solemnScolding.toSet, rushRecklessly.toSet] }
    { lp, monsters := [goblinAttackForce.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle902_line :
    (puzzle902 1900).isLethal [.activateSet 1 (some (.monster .mine 0)) [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle902_wins : (puzzle902 1900).Wins := by win_search

theorem puzzle902_lp1901 : ¬ (puzzle902 1901).Wins := by no_win_search

/-- 真剑胜负：伤害步骤里发动的魔法卡、怪兽的效果，发动无效并破坏，从手卡发动的、被战斗破坏时发动的都可以；主要阶段、攻击宣言时发动的不行 -/
theorem puzzle902_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let n := fun (i : Nat) => some (Target.monster .mine i); let u := Action.activateSet 0 none;
    let b := [Action.toBattle] ++ p; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := faceOff; let z := blackwingBoraTheSpear.toMonster; let q := opticlops.toMonster;
    let w := [Action.attack 0 (some 0)];
    let s := fun (h : List Card) (l e : List Monster) => State.setup
      { lp := 7000, hand := h, monsters := l, spellTraps := [v], deck := [petitDragon, darkResonator] }
        { monsters := e, spellTraps := [k.toSet, v] };
    [see (s [tsukumoSlash] [y] [q]) (b ++ w ++ p ++ [.activate 0 none, u] ++ p),
      see (s [tsukumoSlash] [y] [q]) (b ++ w ++ p ++ [.activate 0 none] ++ p),
      see (s [rushRecklessly] [y] [q]) (b ++ w ++ [.activate 0 (n 0), u]),
      see (s [rushRecklessly] [y] [q]) [.activate 0 (n 0), u],
      see (s [blackwingKalutTheMoonShadow] [z] [q]) (b ++ w ++ p ++ [.activate 0 none, u] ++ p ++ p),
      see (s [] [mysticTomato.toMonster] [q]) (b ++ w ++ p ++ p ++ [.trigger 0 none, u] ++ p),
      see (s [] [mysticTomato.toMonster] [q]) (b ++ w ++ p ++ p ++ [.trigger 0 none] ++ p ++ c 1),
      see (s [] [cannonSoldier.toMonster, y] [q]) [.ignite 0 [1] none, u]] =
    [some ([[], ["红色独眼巨人"], [], [], ["九十九斩", "巨斧袭击者"], ["真剑胜负"]], [[6900, 8000], [], [1800]]), some ([["巨斧袭击者"],
      [], [], [], ["九十九斩"], ["红色独眼巨人"]], [[7000, 7100], [1700], []]), none, none, some ([[], ["红色独眼巨人"], [], [],
      ["黑羽-月影之卡鲁特", "黑羽-黑枪之布拉斯特"], ["真剑胜负"]], [[6900, 8000], [], [1800]]), some ([[], ["红色独眼巨人"], [], [],
      ["杀人番茄"], ["真剑胜负"]], [[6600, 8000], [], [1800]]), some ([["暗黑共鸣者"], ["红色独眼巨人"], [], [], ["杀人番茄"], []],
      [[6600, 8000], [1300], [1800]]), none] := by decide +kernel

/-- 神之忠告：支付 3000 基本分，通常召唤、反转召唤、特殊召唤无效并破坏，或者魔法卡、怪兽的效果的发动无效并破坏。自己还盖放着别的卡不能发动，别的卡是表侧表示的可以；基本分不到 3000 不能发动；
已经在场上的陷阱卡的效果不行 -/
theorem puzzle902_scolding_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster; let u := Action.activateSet 0 none;
    let k := solemnScolding; let r := faceUp darkFactoryOfMoreProduction; let x := cannonSoldier.toMonster;
    let f := opticlops.toMonster .faceDown;
    let s := fun (h : List Card) (l : List Monster) (t : List SetCard) (o : Nat) => State.setup
      { hand := h, monsters := l, spellTraps := [r], deck := [petitDragon] }
        { lp := o, monsters := [y], spellTraps := [k.toSet] ++ t };
    [see (s [hyo] [] [] 8000) ([.summon 0 [], u] ++ p), see (s [cyberDragon] [] [] 8000) ([.proc 0 false [], u] ++ p),
      see (s [] [f] [] 8000) ([.changePosition 0, u] ++ p),
      see (s [hinotama] [] [] 8000) ([.activate 0 none, u] ++ p),
      see (s [] [x, y] [] 8000) ([.ignite 0 [1] none, u] ++ p), see (s [hyo] [] [v] 8000) [.summon 0 [], u],
      see (s [hyo] [] [r] 8000) ([.summon 0 [], u] ++ p), see (s [hyo] [] [] 2999) [.summon 0 [], u],
      see (s [hinotama] [] [v] 8000) [.activate 0 none, u], see (s [hyo] [] [] 8000) [.activateField 0 0 none [2], u],
      see (s [hyo] [] [] 8000) ([.activateField 0 0 none [2]] ++ p)] =
    [some ([[], ["巨斧袭击者"], ["暗之增产工厂"], [], [], [], ["冰"], ["神之忠告"]], [[8000, 5000], [], [1700]]), some ([[],
      ["巨斧袭击者"], ["暗之增产工厂"], [], [], [], ["电子龙"], ["神之忠告"]], [[8000, 5000], [], [1700]]), some ([[],
      ["巨斧袭击者"], ["暗之增产工厂"], [], [], [], ["红色独眼巨人"], ["神之忠告"]], [[8000, 5000], [], [1700]]), some ([[],
      ["巨斧袭击者"], ["暗之增产工厂"], [], [], [], ["火球"], ["神之忠告"]], [[8000, 5000], [], [1700]]), some ([[],
      ["巨斧袭击者"], ["暗之增产工厂"], [], [], [], ["巨斧袭击者", "加农炮兵"], ["神之忠告"]], [[8000, 5000], [], [1700]]), none,
      some ([[], ["巨斧袭击者"], ["暗之增产工厂"], ["暗之增产工厂"], [], [], ["冰"], ["神之忠告"]], [[8000, 5000], [], [1700]]),
      none, none, none, some ([[], ["巨斧袭击者"], ["暗之增产工厂"], ["神之忠告"], ["小龙"], [], ["冰"], []], [[8000, 8000],
      [], [1700]])] := by decide +kernel

/-! ## 残局 903：失速倒转

自己手卡有强欲之壶和死者苏生，墓地有恶魔召唤（攻 2500），卡组有 4 张卡，盖放着失速倒转（把自己卡组最上面 3 张卡里侧表示除外；把魔法·陷阱卡的发动无效的卡的发动无效，那张卡回到卡组）。对方手卡有 1 张卡，盖放着魔法干扰阵
（丢弃 1 张手卡，魔法卡的发动无效并破坏）。

先发动强欲之壶的话，卡组只剩 2 张，付不出失速倒转的代价。要先发动死者苏生：2500。 -/

def puzzle903 (lp : Nat) : State :=
  State.setup
    { hand := [potOfGreed, monsterReborn], grave := [summonedSkull], deck := [hinotama, ookazi, hyo, hyo],
      spellTraps := [stallTurn.toSet] }
    { lp, hand := [hyo], spellTraps := [magicJammer.toSet] }

theorem puzzle903_line :
    (puzzle903 2500).isLethal [.activate 1 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle903_wins : (puzzle903 2500).Wins := by win_search

theorem puzzle903_lp2501 : ¬ (puzzle903 2501).Wins := by no_win_search

/-- 不可动摇的牵绊：对方的灵摆怪兽的效果，发动无效并除外。发动到灵摆区不行，不是灵摆怪兽的效果、魔法卡都不行 -/
theorem puzzle903_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster; let u := Action.activateSet 0 none;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := unwaveringBond; let r := majespecterRaccoonBunbuku; let t := karakuriStrategistMdl248Nishipachi;
    let s := fun (h : List Card) => State.setup
      { hand := h, deck := [majespecterCrowYata], spellTraps := [v] }
      { monsters := [y], spellTraps := [k.toSet, v] };
    [see (s [r]) ([.summon 0 [], .trigger 0 none, u] ++ p), see (s [r]) ([.summon 0 [], .trigger 0 none] ++ p ++ c 0),
      see (s [r]) [.scale 0, u], see (s [t]) [.summon 0 [], .trigger 0 (some (.monster .opp 0)), u],
      see (s [hinotama]) [.activate 0 none, u]] =
    [some ([[], ["巨斧袭击者"], [], [], [], ["不可动摇的牵绊"], ["威风妖怪·狸"], []], [[8000, 8000], [], [1700]]),
      some ([["威风妖怪·狸"], ["巨斧袭击者"], ["威风妖怪·乌"], [], [], [], [], []], [[8000, 8000], [1200], [1700]]), none,
      none, none] := by decide +kernel

/-- 失速倒转：把自己卡组最上面 3 张卡里侧表示除外，把召唤无效的卡（反冲）、把魔法·陷阱卡的发动无效的卡（魔法干扰阵、神之忠告）的发动无效，那张卡回到卡组。卡组不到 3 张不能发动；只把怪兽的效果的发动无效的（天罚）、
只把效果无效的（神圣煌炎）、别的陷阱卡都不行 -/
theorem puzzle903_stall_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.banished, t.opp.banished, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := stallTurn; let z := [petitDragon, darkBlade, opticlops]; let x := hyozanryu; let j := magicJammer;
    let u := Action.activateSet 0 none;
    let s := fun (h d : List Card) (l : List Monster) (o : List Card) => State.setup
      { hand := h, deck := d, monsters := l, spellTraps := [k.toSet, v] }
        { hand := [hyo], monsters := [y, x.toMonster], spellTraps := o.map (·.toSet) };
    [see (s [hinotama] z [] [j]) ([.activate 0 none, .activateSet 0 none [0], u] ++ p),
      see (s [hinotama] z [] [j]) ([.activate 0 none, .activateSet 0 none [0]] ++ p),
      see (s [hinotama] [hyo, hyo] [] [j]) [.activate 0 none, .activateSet 0 none [0], u],
      see (s [hyo] z [] [forcedBack]) ([.summon 0 [], u, u] ++ p),
      see (s [] z [cannonSoldier.toMonster, y] [divineWrath]) [.ignite 0 [1] none, .activateSet 0 none [0], u],
      see (s [hinotama] z [] [starryKnightBlast]) [.activate 0 none, .activateSet 0 none [4], u],
      see (s [hinotama] z [] [jarOfGreed]) [.activate 0 none, .activateSet 0 none, u],
      see (s [hinotama] z [] [solemnScolding]) ([.activate 0 none, u, u] ++ p)] =
    [some ([[], ["巨斧袭击者", "钻石龙"], ["强制脱出装置"], [], [], [], ["失速倒转", "火球"], ["冰"], ["小龙", "暗魔界的战士 暗黑之剑",
      "红色独眼巨人"], [], [], ["魔法干扰阵"]], [[8000, 7500], [], [1700, 2100]]), some ([[], ["巨斧袭击者", "钻石龙"], ["失速倒转",
      "强制脱出装置"], [], [], [], ["火球"], ["冰", "魔法干扰阵"], [], [], ["小龙", "暗魔界的战士 暗黑之剑", "红色独眼巨人"], []], [[8000,
      8000], [], [1700, 2100]]), none, some ([["冰"], ["巨斧袭击者", "钻石龙"], ["强制脱出装置"], [], [], ["冰"], ["失速倒转"], [],
      ["小龙", "暗魔界的战士 暗黑之剑", "红色独眼巨人"], [], [], ["反冲"]], [[8000, 8000], [800], [1700, 2100]]), none, none, none,
      some ([[], ["巨斧袭击者", "钻石龙"], ["强制脱出装置"], [], [], ["冰"], ["失速倒转", "火球"], [], ["小龙", "暗魔界的战士 暗黑之剑",
      "红色独眼巨人"], [], [], ["神之忠告"]], [[8000, 4500], [], [1700, 2100]])] := by decide +kernel

/-- XX排除：对方在手卡发动的怪兽的效果，发动无效，对方还有手卡的话由对方选 1 张丢弃，魔法卡也可以。在场上发动的怪兽的效果、魔法卡的发动都不行 -/
theorem puzzle903_xx_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster; let u := Action.activateSet 0 none;
    let d := fun (i : Nat) => [Action.choose (some (.hand i false))];
    let k := xXClusion; let r := dDCrow; let q := some (Target.grave .opp 0); let f := cannonSoldier.toMonster;
    let s := fun (h : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [v], deck := [petitDragon] }
        { monsters := [y], grave := [hinotama], spellTraps := [k.toSet, v] };
    [see (s [r, hyo, sparks] []) ([.activate 0 q, u] ++ p ++ d 1),
      see (s [r, hyo, sparks] []) ([.activate 0 q, u] ++ p ++ d 0), see (s [r] []) ([.activate 0 q, u] ++ p),
      see (s [r, hyo] []) ([.activate 0 q] ++ p),
      see (s [r, hyo] [f, y]) [.ignite 0 [1] none, u], see (s [hinotama, r] []) [.activate 0 none, u]] =
    [some ([[], ["巨斧袭击者"], ["冰"], [], ["D.D.乌鸦", "火星"], ["火球", "XX排除"], [], []], [[8000, 8000], [], [1700]]),
      some ([[], ["巨斧袭击者"], ["火星"], [], ["D.D.乌鸦", "冰"], ["火球", "XX排除"], [], []], [[8000, 8000], [], [1700]]),
      some ([[], ["巨斧袭击者"], [], [], ["D.D.乌鸦"], ["火球", "XX排除"], [], []], [[8000, 8000], [], [1700]]), some ([[],
      ["巨斧袭击者"], ["冰"], [], ["D.D.乌鸦"], [], [], ["火球"]], [[8000, 8000], [], [1700]]), none, none] := by decide +kernel

/-- 征服斗魂 螺禅（密码 29302858）的替身：征服斗魂 龙帝之枪要自己场上有「征服斗魂」怪兽。

导入不了（把手卡的怪兽给对方观看的代价），这里只写数值。 -/
def vanquishSoulRazen : Card :=
  { name := "征服斗魂 螺禅",
    kind := .monster { level := 4, atk := 1800, dfn := 1500, race := .warrior, attr := .fire },
    series := ["Vanquish Soul"] }

/-! ## 残局 904：征服斗魂 龙帝之枪

自己基本分 1800，手卡有地碎（对方场上守备力最高的表侧表示怪兽破坏）和给死者的供物（以 1 只表侧表示怪兽为对象，破坏），场上有双子精灵（攻 1900）和巨斧袭击者（攻 1700）。对方场上有征服斗魂 螺禅（攻 1800，
守 1500）和幻之狮鹫（攻 2000，守 0），盖放着征服斗魂 龙帝之枪（自己场上有「征服斗魂」怪兽的场合，以自己场上的卡为对象的发动无效并破坏，那之后可以给与对方 1 只「征服斗魂」怪兽的攻击力的伤害）。

给死者的供物先发动的话会被无效，还要受到 1800 伤害。地碎不取对象，先把螺禅破坏，龙帝之枪就不能发动了：1900 + 1700。 -/

def puzzle904 (lp : Nat) : State :=
  State.setup
    { lp := 1800, hand := [smashingGround, offeringsToTheDoomed],
      monsters := [geminiElf.toMonster, axeRaider.toMonster] }
    { lp, monsters := [vanquishSoulRazen.toMonster, phantomGryphon.toMonster],
      spellTraps := [vanquishSoulCalamityCaesar.toSet] }

theorem puzzle904_line :
    (puzzle904 3600).isLethal [.activate 0 none, .pass, .pass, .activate 0 (some (.monster .opp 0)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle904_wins : (puzzle904 3600).Wins := by win_search

theorem puzzle904_lp3601 : ¬ (puzzle904 3601).Wins := by no_win_search

/-- 征服斗魂 龙帝之枪：自己场上有表侧表示的「征服斗魂」怪兽的场合，对方以自己场上的卡为对象的魔法卡、怪兽的效果的发动无效并破坏，盖放的卡是对象也可以。那之后可以选自己场上 1 只「征服斗魂」怪兽，
给与对方那只怪兽的攻击力的伤害，不选也可以，其他的怪兽不能选；没有破坏到卡的话没有伤害。没有「征服斗魂」怪兽、它是里侧表示的不能发动；以对方自己的怪兽为对象的、不取对象的不行。1 回合只能发动 1 张 -/
theorem puzzle904_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i); let n := fun (i : Nat) => some (Target.monster .mine i);
    let u := Action.activateSet 0 none; let e := fun (i : Nat) => [Action.choose (some (.monster .opp i))];
    let k := vanquishSoulCalamityCaesar; let r := vanquishSoulRazen; let q := offeringsToTheDoomed;
    let g := r.toMonster;
    let s := fun (h : List Card) (l e : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [v] } { monsters := e, spellTraps := [k.toSet, k.toSet, v] };
    [see (s [q] [] [g, y]) ([.activate 0 (m 1), u] ++ p ++ e 0),
      see (s [q] [] [g, y]) ([.activate 0 (m 1), u] ++ p ++ [.choose none]),
      see (s [q] [] [g, y]) ([.activate 0 (m 1), u] ++ p ++ e 1), see (s [q] [] [y]) [.activate 0 (m 0), u],
      see (s [q] [] [y, r.toMonster .faceDown]) [.activate 0 (m 0), u],
      see (s [rushRecklessly] [y] [g]) [.activate 0 (n 0), u], see (s [smashingGround] [] [g]) [.activate 0 none, u],
      see (s [q, q] [] [g, y]) ([.activate 0 (m 1), u] ++ p ++ e 0 ++ [.activate 0 (m 1), u]),
      see (s [] [exiledForce.toMonster] [g, y]) ([.ignite 0 [0] (m 1), u] ++ p),
      see (s [mysticalSpaceTyphoon] [] [g]) ([.activate 0 (some (.spellTrap .opp 2)), u] ++ p ++ e 0),
      see (s [opticlops] [armedDragonLV5.toMonster] [g, y]) ([.ignite 0 [0] (m 1), u] ++ p ++ e 0)] =
    [some ([[], ["征服斗魂 螺禅", "巨斧袭击者"], ["给死者的供物"], ["征服斗魂 龙帝之枪"]], [[6200, 8000], [], [1800, 1700]]),
      some ([[], ["征服斗魂 螺禅", "巨斧袭击者"], ["给死者的供物"], ["征服斗魂 龙帝之枪"]], [[8000, 8000], [], [1800, 1700]]), none,
      none, none, none, none, none, some ([[], ["征服斗魂 螺禅", "巨斧袭击者"], ["流氓佣兵部队"], ["征服斗魂 龙帝之枪"]], [[8000,
      8000], [], [1800, 1700]]), some ([[], ["征服斗魂 螺禅"], ["旋风"], ["征服斗魂 龙帝之枪"]], [[6200, 8000], [], [1800]]),
      some ([[], ["征服斗魂 螺禅", "巨斧袭击者"], ["红色独眼巨人", "武装龙 LV5"], ["征服斗魂 龙帝之枪"]], [[6200, 8000], [], [1800,
      1700]])] := by decide +kernel

/-- 神圣煌炎：让自己场上 1 只龙族·光属性·7 星怪兽回到手卡，对方的魔法卡、怪兽的效果无效并破坏；其他的怪兽、里侧表示的都不行。1 回合只能发动 1 张，伤害步骤不能发动 -/
theorem puzzle904_blast_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let n := fun (i : Nat) => some (Target.monster .mine i); let b := [Action.toBattle] ++ p;
    let k := starryKnightBlast; let r := hyozanryu; let g := r.toMonster;
    let u := fun i => Action.activateSet 0 none [i];
    let s := fun (h : List Card) (l e : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [v] } { monsters := e, spellTraps := [k.toSet, k.toSet, v] };
    [see (s [hinotama] [] [y, g]) ([.activate 0 none, u 4] ++ p),
      see (s [hinotama] [] [y, g]) [.activate 0 none, u 0],
      see (s [hinotama] [] [y, r.toMonster .faceDown]) [.activate 0 none, u 4],
      see (s [hinotama] [] [y]) [.activate 0 none, u 0],
      see (s [hinotama, sparks] [] [g, g]) ([.activate 0 none, u 0] ++ p ++ [.activate 0 none, u 0]),
      see (s [] [cannonSoldier.toMonster, y] [g]) ([.ignite 0 [1] none, u 0] ++ p),
      see (s [rushRecklessly] [y] [g]) ([.activate 0 (n 0), u 0] ++ p),
      see (s [blackwingKalutTheMoonShadow] [blackwingBoraTheSpear.toMonster] [y, g]) (b ++ [.attack 0 (some 0)]
        ++ p ++ [.activate 0 none, u 4])] =
    [some ([[], ["巨斧袭击者"], [], ["钻石龙"], ["火球"], ["神圣煌炎"]], [[8000, 8000], [], [1700]]), none, none, none, none,
      some ([[], [], [], ["钻石龙"], ["巨斧袭击者", "加农炮兵"], ["神圣煌炎"]], [[8000, 8000], [], []]), some ([["巨斧袭击者"], [],
      [], ["钻石龙"], ["突进"], ["神圣煌炎"]], [[8000, 8000], [1700], []]), none] := by decide +kernel

/-! ## 残局 905：重力崩坏

自己手卡有巨斧袭击者（攻 1700）和死者苏生，墓地有恶魔召唤（攻 2500），场上有红色独眼巨人（攻 1800）。对方场上有星尘龙（攻 2500，同调怪兽），盖放着重力崩坏（把自己场上 1 只同调怪兽送去墓地，召唤无效并破坏，
这个回合对方不能召唤·反转召唤·特殊召唤）。

效果的特殊召唤不能用重力崩坏来无效，所以先发动死者苏生，再召唤巨斧袭击者。恶魔召唤和星尘龙同归于尽：1800 + 1700。 -/

def puzzle905 (lp : Nat) : State :=
  State.setup
    { hand := [axeRaider, monsterReborn], grave := [summonedSkull], monsters := [opticlops.toMonster] }
    { lp, monsters := [special stardustDragon.toMonster .extra], spellTraps := [gravityCollapse.toSet] }

theorem puzzle905_line :
    (puzzle905 3500).isLethal [.activate 1 (some (.grave .mine 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle905_wins : (puzzle905 3500).Wins := by win_search

theorem puzzle905_lp3501 : ¬ (puzzle905 3501).Wins := by no_win_search

/-- 我我我突击：对方的怪兽的效果以自己场上的「我我我」怪兽为对象时，那个效果无效并破坏，那之后给与对方破坏的怪兽的攻击力和守备力之内较高的数值的伤害；已经解放了的怪兽没有破坏，没有伤害。对象是其他的怪兽、
是里侧表示的「我我我」怪兽都不行，魔法卡、不取对象的效果都不行 -/
theorem puzzle905_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i); let u := Action.activateSet 0 none;
    let k := gagagarush; let r := gagagaSister.toMonster; let z := armedDragonLV5.toMonster;
    let s := fun (h : List Card) (l e : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [v] } { monsters := e, spellTraps := [k.toSet, v] };
    let i := fun x => [Action.ignite 0 [0] x];
    [see (s [hyo] [z] [r, y]) (i (m 0) ++ [u] ++ p), see (s [hyo] [z] [r, y]) (i (m 0) ++ p),
      see (s [hyo] [z] [r, y]) (i (m 1) ++ [u]), see (s [offeringsToTheDoomed] [] [r, y]) [.activate 0 (m 0), u],
      see (s [] [exiledForce.toMonster] [r, y]) (i (m 0) ++ [u] ++ p),
      see (s [] [exiledForce.toMonster] [gagagaSister.toMonster .faceDown, y]) (i (m 0) ++ [u]),
      see (s [] [cannonSoldier.toMonster] [r, y]) [.ignite 0 [0] none, u]] =
    [some ([[], ["我我我妹妹", "巨斧袭击者"], ["冰", "武装龙 LV5"], ["我我我突击"]], [[5600, 8000], [], [200, 1700]]),
      some ([["武装龙 LV5"], ["巨斧袭击者"], ["冰"], ["我我我妹妹"]], [[8000, 8000], [2400], [1700]]), none, none, some ([[],
      ["我我我妹妹", "巨斧袭击者"], ["流氓佣兵部队"], ["我我我突击"]], [[8000, 8000], [], [200, 1700]]), none, none] := by decide +kernel

/-- 重力崩坏：把自己场上 1 只表侧表示的同调怪兽送去墓地，对方的通常召唤、特殊召唤、反转召唤无效并破坏。这个回合对方不能再召唤、反转召唤、特殊召唤（死者苏生也不能发动），里侧守备表示盖放可以。不是同调怪兽的、
里侧表示的都不能当代价，魔法卡的发动不行 -/
theorem puzzle905_collapse_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let a := fun (i : Nat) => some (Target.grave .mine i);
    let k := gravityCollapse; let r := special stardustDragon.toMonster .extra;
    let f := opticlops.toMonster .faceDown; let u := fun i => Action.activateSet 0 none [i];
    let s := fun (h : List Card) (l e : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [v], grave := [petitDragon] }
        { monsters := e, spellTraps := [k.toSet, v] };
    [see (s [hyo, cyberDragon] [] [y, r]) ([.summon 0 [], u 1] ++ p),
      see (s [hyo, cyberDragon] [] [y, r]) ([.summon 0 [], u 1] ++ p ++ [.proc 0 false []]),
      see (s [cyberDragon, hyo] [] [y, r]) ([.proc 0 false [], u 1] ++ p ++ [.summon 0 []]),
      see (s [cyberDragon, hyo] [] [y, r]) ([.proc 0 false [], u 1] ++ p ++ [.set 0 []]),
      see (s [cyberDragon, monsterReborn] [] [y, r]) ([.proc 0 false [], u 1] ++ p ++ [.activate 0 (a 0)]),
      see (s [hyo] [f] [y, r]) ([.changePosition 0, u 1] ++ p),
      see (s [hyo] [f] [y, r]) ([.summon 0 [], u 1] ++ p ++ [.changePosition 0]),
      see (s [hyo] [] [y, r]) [.summon 0 [], u 0], see (s [hyo] [] [y]) [.summon 0 [], u 0],
      see (s [hinotama] [] [y, r]) [.activate 0 none, u 1],
      see (s [hyo] [] [y, { special stardustDragon.toMonster .extra with pos := .faceDown }]) [.summon 0 [], u 1]] =
    [some ([[], ["巨斧袭击者"], ["电子龙"], [], ["小龙", "冰"], ["星尘龙", "重力崩坏"]], [[8000, 8000], [], [1700], [1150]]),
      none, none, some ([["冰"], ["巨斧袭击者"], [], [], ["小龙", "电子龙"], ["星尘龙", "重力崩坏"]], [[8000, 8000], [800],
      [1700], [1150]]), none, some ([[], ["巨斧袭击者"], ["冰"], [], ["小龙", "红色独眼巨人"], ["星尘龙", "重力崩坏"]], [[8000,
      8000], [], [1700], [1150]]), none, none, none, none, none] := by decide +kernel

/-! ## 残局 906：炎王兽 甘尼许

自己手卡有炎王兽 巴隆（攻 1800；自己场上的「炎王」怪兽被效果破坏的场合，从手卡特殊召唤）、红色独眼巨人（攻 1800）和地碎，场上有炎王兽 甘尼许（攻 1800；怪兽的效果的发动无效，
这张卡以外的自己的手卡·场上 1 只炎属性怪兽破坏，1 回合 1 次）和炎王兽 麒麟（攻 1000）。对方手卡有幸福恋人，场上有神光之宣告者（攻 1800，守 2800；从手卡把 1 只天使族怪兽送去墓地，发动无效并破坏）。

神光之宣告者把地碎无效的话，甘尼许再把那个效果无效，破坏麒麟，巴隆就从手卡出来。所以通常召唤要留给红色独眼巨人；对方不无效的话是 1800 + 1000 + 1800。 -/

def puzzle906 (lp : Nat) : State :=
  State.setup
    { hand := [fireKingAvatarBarong, opticlops, smashingGround],
      monsters := [fireKingAvatarArvata.toMonster, fireKingAvatarKirin.toMonster] }
    { lp, hand := [happyLover], monsters := [heraldOfPerfection.toMonster] }

theorem puzzle906_line :
    (puzzle906 4600).isLethal [.activate 2 none, .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle906_wins : (puzzle906 4600).Wins := by win_search

theorem puzzle906_lp4601 : ¬ (puzzle906 4601).Wins := by no_win_search

/-- 炎王兽 甘尼许：怪兽的效果的发动无效（那只怪兽不破坏），再从自己的手卡·场上选 1 只这张卡以外的炎属性怪兽破坏，里侧表示的不算。其他属性的、自己都不能选，没有别的炎属性怪兽不能发动；魔法卡不行，
1 回合只能用这个卡名的这个效果 1 次 -/
theorem puzzle906_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let e := fun (i : Nat) => [Action.choose (some (.monster .opp i))];
    let d := fun (i : Nat) => [Action.choose (some (.discard [i]))];
    let k := fireKingAvatarArvata; let g := k.toMonster; let f := battleFootballer; let x := cannonSoldier.toMonster;
    let u := Action.quick 0 none;
    let s := fun (h : List Card) (l e : List Monster) (o : List Card) => State.setup
      { hand := h, monsters := l, spellTraps := [v] } { hand := o, monsters := e, spellTraps := [v] };
      let i := Action.ignite 0 [1] none;
    [see (s [] [x, y] [g, f.toMonster] []) ([i, u] ++ p ++ e 1), see (s [] [x, y] [g] [hyo, f]) ([i, u] ++ p ++ d 1),
      see (s [] [x, y] [g] [hyo, f]) ([i, u] ++ p ++ d 0), see (s [] [x, y] [g, f.toMonster] []) ([i, u] ++ p ++ e 0),
      see (s [] [x, y] [g] [hyo]) [i, u], see (s [] [x, y] [g, f.toMonster .faceDown] []) [i, u],
      see (s [hinotama] [] [g, f.toMonster] []) [.activate 0 none, u],
      see (s [] [x, y, y] [g] [f, f]) ([i, u] ++ p ++ d 0 ++ [i, u])] =
    [some ([["加农炮兵"], ["炎王兽 甘尼许"], [], [], ["巨斧袭击者"], ["战斗橄榄球员"]], [[8000, 8000], [1400], [1800]]),
      some ([["加农炮兵"], ["炎王兽 甘尼许"], [], ["冰"], ["巨斧袭击者"], ["战斗橄榄球员"]], [[8000, 8000], [1400], [1800]]), none,
      none, none, none, none, none] := by decide +kernel

/-- 炎王兽 甘尼许：被破坏送去墓地的场合，自己墓地 1 只「炎王兽 甘尼许」以外的兽族·兽战士族·鸟兽族的炎属性怪兽特殊召唤；同名的、其他种族的不行，被解放送去墓地的不诱发 -/
theorem puzzle906_revive_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let a := fun (i : Nat) => some (Target.grave .mine i);
    let k := fireKingAvatarArvata; let f := fireKingAvatarBarong; let q := offeringsToTheDoomed; let r := k.toMonster;
    let s := fun (h g : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [v], grave := g } { monsters := [y], spellTraps := [v] };
      let x := Action.activate 0 (some (.monster .mine 0));
    [see (s [q] [f] [r]) ([x] ++ p ++ [.trigger 0 (a 0)] ++ p),
      see (s [q] [f, k] [r]) ([x] ++ p ++ [.trigger 0 (a 1)]),
      see (s [q] [battleFootballer] [r]) ([x] ++ p ++ [.trigger 0 (a 0)]),
      see (s [] [f] [cannonSoldier.toMonster, r]) ([.ignite 0 [1] none] ++ p ++ [.trigger 0 (a 0)])] =
    [some ([["炎王兽 巴隆"], ["巨斧袭击者"], [], [], ["炎王兽 甘尼许", "给死者的供物"], []], [[8000, 8000], [1800], [1700], [1150]]),
      none, none, none] := by decide +kernel

/-- 炎王兽 哈奴曼：魔法·陷阱卡的发动和效果的发动无效（已经在场上的陷阱卡的效果也可以，那张卡不破坏），再从自己的手卡·场上选 1 只这张卡以外的炎属性怪兽破坏，没有的话不能发动；怪兽的效果不行，
1 回合只能用这个卡名的这个效果 1 次。自己场上的「炎王」怪兽被效果破坏的场合，从手卡特殊召唤 -/
theorem puzzle906_rangbali_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let e := fun (i : Nat) => [Action.choose (some (.monster .opp i))];
    let d := fun (i : Nat) => [Action.choose (some (.discard [i]))];
    let k := fireKingAvatarRangbali; let g := k.toMonster; let f := battleFootballer; let u := Action.quick 0 none;
    let r := faceUp darkFactoryOfMoreProduction;
    let s := fun (h : List Card) (l e : List Monster) (o : List Card) => State.setup
      { hand := h, monsters := l, spellTraps := [r, jarOfGreed.toSet], deck := [petitDragon] }
        { hand := o, monsters := e, spellTraps := [v] }; let i := Action.activate 0 none;
    [see (s [hinotama] [] [g, f.toMonster] []) ([i, u] ++ p ++ e 1),
      see (s [hinotama] [] [g] [f]) ([i, u] ++ p ++ d 0),
      see (s [] [y] [g] [f]) ([.activateSet 1 none, u] ++ p ++ d 0),
      see (s [hyo] [] [g] [f]) ([.activateField 0 0 none [2], u] ++ p ++ d 0),
      see (s [hinotama] [] [g] []) [i, u], see (s [] [cannonSoldier.toMonster, y] [g] [f]) [.ignite 0 [1] none, u],
      see (s [hinotama, sparks] [] [g] [f, f]) ([i, u] ++ p ++ d 0 ++ [i, u]),
      see (s [smashingGround] [] [fireKingAvatarBarong.toMonster] [k]) ([i] ++ p ++ [.trigger 0 none] ++ p)] =
    [some ([[], ["炎王兽 哈奴曼"], ["暗之增产工厂", "强欲之瓶"], ["强制脱出装置"], [], [], ["火球"], ["战斗橄榄球员"]], [[8000, 8000], [],
      [1600], [200]]), some ([[], ["炎王兽 哈奴曼"], ["暗之增产工厂", "强欲之瓶"], ["强制脱出装置"], [], [], ["火球"], ["战斗橄榄球员"]],
      [[8000, 8000], [], [1600], [200]]), some ([["巨斧袭击者"], ["炎王兽 哈奴曼"], ["暗之增产工厂"], ["强制脱出装置"], [], [],
      ["强欲之瓶"], ["战斗橄榄球员"]], [[8000, 8000], [1700], [1600], [200]]), some ([[], ["炎王兽 哈奴曼"], ["暗之增产工厂", "强欲之瓶"],
      ["强制脱出装置"], [], [], ["冰"], ["战斗橄榄球员"]], [[8000, 8000], [], [1600], [200]]), none, none, none, some ([[],
      ["炎王兽 哈奴曼"], ["暗之增产工厂", "强欲之瓶"], ["强制脱出装置"], [], [], ["地碎"], ["炎王兽 巴隆"]], [[8000, 8000], [], [1600],
      [200]])] := by decide +kernel

/-! ## 残局 907：珠泪哀歌族·鲁莎卡人鱼

自己手卡有灵魂捕获者（对方场上 1 只表侧表示怪兽破坏，对方回复 1000 基本分）和死者苏生，墓地有恶魔召唤（攻 2500），盖放着强制脱出装置（场上 1 只怪兽回到手卡）。对方场上有珠泪哀歌族·鲁莎卡人鱼（攻 3000；
包含特殊召唤的效果的发动无效并破坏；融合召唤的这张卡被效果送去墓地的场合，特殊召唤）和红色独眼巨人（攻 1800）。

灵魂捕获者把鲁莎卡人鱼破坏的话，它又会回来。要用强制脱出装置让它回到额外卡组，再把红色独眼巨人破坏，发动死者苏生：2500 - 1000。 -/

def puzzle907 (lp : Nat) : State :=
  State.setup
    { hand := [soulTaker, monsterReborn], grave := [summonedSkull], spellTraps := [compulsoryEvacuationDevice.toSet] }
    { lp, monsters := [special tearlamentsRulkallos.toMonster .extra, opticlops.toMonster] }

theorem puzzle907_line :
    (puzzle907 1500).isLethal [.activate 0 (some (.monster .opp 1)), .pass, .pass,
      .activateSet 0 (some (.monster .opp 0)) [], .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle907_wins : (puzzle907 1500).Wins := by win_search

theorem puzzle907_lp1501 : ¬ (puzzle907 1501).Wins := by no_win_search

/-- 珠泪哀歌族·鲁莎卡人鱼：对方包含特殊召唤的效果的魔法卡、怪兽的效果的发动无效并破坏，那之后从手卡·场上选 1 张「珠泪哀歌族」卡送去墓地，自己也可以，其他的卡不行。1 回合只能用这个卡名的这个效果 1 次，
没有特殊召唤的不行。被连锁的强制脱出装置送回去了，无效以后照样送 1 张卡去墓地。融合召唤的这张卡被效果送去墓地的场合，自己特殊召唤 -/
theorem puzzle907_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let a := fun (i : Nat) => some (Target.grave .mine i);
    let e := fun (i : Nat) => [Action.choose (some (.monster .opp i))];
    let d := fun (i : Nat) => [Action.choose (some (.discard [i]))];
    let k := tearlamentsRulkallos; let g := special k.toMonster .extra; let f := tearlamentsReinoheart;
    let u := Action.quick 0 none; let x := fabledOltro.toMonster;
    let s := fun (h : List Card) (l e : List Monster) (o : List Card) => State.setup
      { hand := h, monsters := l, grave := [petitDragon], spellTraps := [v], deck := [petitDragon] }
        { hand := o, monsters := e, spellTraps := [v] }; let i := Action.activate 0 (a 0);
    [see (s [monsterReborn] [] [g] [hyo, f]) ([i, u] ++ p ++ d 1),
      see (s [monsterReborn] [] [g] [hyo, f]) ([i, u] ++ p ++ d 0),
      see (s [monsterReborn] [] [g] [hyo, f]) ([i, u] ++ p ++ e 0),
      see (s [monsterReborn] [] [g] []) ([i, u] ++ p ++ e 0 ++ [.trigger 0 none] ++ p),
      see (s [hinotama] [] [g] [f]) [.activate 0 none, u],
      see (s [hyo, fabledKushano] [x] [g] [f]) ([.ignite 0 [0] none, u] ++ p ++ d 0),
      see (s [monsterReborn, monsterReborn] [] [g] [f, f]) ([i, u] ++ p ++ d 0 ++ [.pass] ++ p ++ [i, u]),
      see (s [monsterReborn, monsterReborn] [] [g] [f, f]) ([i, u] ++ p ++ d 0 ++ [.pass] ++ p ++ [i] ++ p),
      see (s [monsterReborn] [] [g] [hyo, f]) ([i, u, .activateSet 0 (some (.monster .opp 0))] ++ p ++ d 1)] =
    [some ([[], ["珠泪哀歌族·鲁莎卡人鱼"], [], ["冰"], ["小龙", "死者苏生"], ["珠泪哀歌族·雷诺哈特"]], [[8000, 8000], [], [3000],
      [2500]]), none, some ([[], [], [], ["冰", "珠泪哀歌族·雷诺哈特"], ["小龙", "死者苏生"], ["珠泪哀歌族·鲁莎卡人鱼"]], [[8000, 8000],
      [], [], []]), some ([[], ["珠泪哀歌族·鲁莎卡人鱼"], [], [], ["小龙", "死者苏生"], []], [[8000, 8000], [], [3000],
      [2500]]), none, some ([[], ["珠泪哀歌族·鲁莎卡人鱼"], ["魔轰神 库沙诺"], [], ["小龙", "冰", "魔轰神 欧特罗"], ["珠泪哀歌族·雷诺哈特"]],
      [[8000, 8000], [], [3000], [2500]]), none, some ([["小龙"], ["珠泪哀歌族·鲁莎卡人鱼"], [], ["珠泪哀歌族·雷诺哈特"], ["死者苏生",
      "死者苏生"], ["珠泪哀歌族·雷诺哈特"]], [[8000, 8000], [600], [3000], [2500]]), some ([[], [], [], ["冰"], ["小龙",
      "强制脱出装置", "死者苏生"], ["珠泪哀歌族·雷诺哈特"]], [[8000, 8000], [], [], []])] := by decide +kernel

/-- 守墓的监视者：对方包含丢弃自己手卡的效果的魔法卡、怪兽的效果发动时，把手卡的这张卡送去墓地，发动无效并破坏。只抽卡的（强欲之壶）、丢手卡是代价的（武装龙 LV5）不行，这张卡在场上不行 -/
theorem puzzle907_watcher_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := gravekeepersWatcher; let u := Action.activate 0 none;
    let z := [petitDragon, darkBlade, opticlops, hyo, hyo];
    let s := fun (h : List Card) (l e : List Monster) (o : List Card) => State.setup
      { hand := h, monsters := l, spellTraps := [v], deck := z }
        { hand := o, monsters := e, spellTraps := [v], deck := z }; let i := Action.activate 0 none;
    [see (s [gracefulCharity] [] [] [k]) ([i, u] ++ p), see (s [darkWorldDealings] [] [] [k]) ([i, u] ++ p),
      see (s [potOfGreed] [] [] [k]) [i, u],
      see (s [] [morphingJar.toMonster .faceDown] [] [k]) ([.changePosition 0, .trigger 0 none, u] ++ p),
      see (s [hyo, hinotama] [armedDragonLV5.toMonster] [y] [k]) [.ignite 0 [0] (some (.monster .opp 0)), u],
      see (s [gracefulCharity] [] [k.toMonster] [hyo]) [i, .quick 0 none]] =
    [some ([[], [], [], [], ["天使的施舍"], ["守墓的监视者"]], [[8000, 8000], [], []]), some ([[], [], [], [], ["暗黑界的取引"],
      ["守墓的监视者"]], [[8000, 8000], [], []]), none, some ([[], [], [], [], ["变形壶"], ["守墓的监视者"]], [[8000, 8000],
      [], []]), none, none] := by decide +kernel

/-- 神碑之翼 穆宁：对方以自己场上的「神碑」卡或者里侧表示的卡为对象的魔法卡、怪兽的效果发动时，把场上的这张卡除外，发动无效并破坏；这张卡自己、盖放的卡、里侧表示的怪兽都可以。对象是其他表侧表示的卡、不取对象的不行 -/
theorem puzzle907_munin_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i);
    let k := muninTheRunickWings; let g := special k.toMonster .extra; let u := Action.quick 0 none [0];
    let t := fun (i : Nat) => some (Target.spellTrap .opp i);
    let s := fun (h : List Card) (l e : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [v] }
        { monsters := e, spellTraps := [v, faceUp darkFactoryOfMoreProduction] }; let q := offeringsToTheDoomed;
    [see (s [mysticalSpaceTyphoon] [] [g]) ([.activate 0 (t 0), u] ++ p),
      see (s [mysticalSpaceTyphoon] [] [g]) [.activate 0 (t 1), u],
      see (s [q] [] [g, y]) ([.activate 0 (m 0), u] ++ p), see (s [q] [] [g, y]) [.activate 0 (m 1), u],
      see (s [] [exiledForce.toMonster] [g, axeRaider.toMonster .faceDown]) ([.ignite 0 [0] (m 1), u] ++ p),
      see (s [hinotama] [] [g]) [.activate 0 none, u]] =
    [some ([[], [], ["强制脱出装置"], ["强制脱出装置", "暗之增产工厂"], ["旋风"], [], [], ["神碑之翼 穆宁"]], [[8000, 8000], [], []]),
      none, some ([[], ["巨斧袭击者"], ["强制脱出装置"], ["强制脱出装置", "暗之增产工厂"], ["给死者的供物"], [], [], ["神碑之翼 穆宁"]], [[8000,
      8000], [], [1700]]), none, some ([[], ["巨斧袭击者"], ["强制脱出装置"], ["强制脱出装置", "暗之增产工厂"], ["流氓佣兵部队"], [], [],
      ["神碑之翼 穆宁"]], [[8000, 8000], [], [1700]]), none] := by decide +kernel

/-! ## 残局 908：纠错小松狮

自己手卡有纠错小松狮（和对方怪兽进行战斗的攻击宣言时，对方把通常陷阱卡发动的话，丢弃这张卡，那个发动无效并破坏）和地碎，场上有红色独眼巨人（攻 1800）和双子精灵（攻 1900）。对方场上有冰（攻 800）和小龙（攻 600），
盖放着神圣防护罩 -反射镜力-。

直接攻击的时候纠错小松狮不能发动，所以不要发动地碎，两次攻击都要有对方的怪兽来进行战斗：1800 - 800 + 1900 - 600。 -/

def puzzle908 (lp : Nat) : State :=
  State.setup
    { hand := [chowChowChan, smashingGround], monsters := [opticlops.toMonster, geminiElf.toMonster] }
    { lp, monsters := [hyo.toMonster, petitDragon.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle908_line :
    (puzzle908 2300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle908_wins : (puzzle908 2300).Wins := by win_search

theorem puzzle908_lp2301 : ¬ (puzzle908 2301).Wins := by no_win_search

/-- 神影依·神子晶：对方不用效果的特殊召唤无效并破坏，那之后从手卡把 1 张「影依」卡送去墓地，其他的卡不行。手卡没有「影依」卡不能发动，通常召唤、效果的特殊召唤不行，1 回合只能用这个卡名的这个效果 1 次。送去墓地的场合，
自己墓地 1 张「影依」魔法·陷阱卡加入手卡 -/
theorem puzzle908_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let a := fun (i : Nat) => some (Target.grave .mine i);
    let d := fun (i : Nat) => [Action.choose (some (.discard [i]))];
    let k := elShaddollGrysta; let g := special k.toMonster .extra; let f := shaddollFusion;
    let u := Action.quick 0 none; let x := cyberDragon;
    let s := fun (h o : List Card) => State.setup
      { hand := h, grave := [petitDragon], spellTraps := [v] }
        { hand := o, monsters := [g], spellTraps := [v], grave := [f] }; let i := Action.proc 0 false [];
    [see (s [x] [hyo, f]) ([i, u] ++ p ++ d 1), see (s [x] [hyo, f]) ([i, u] ++ p ++ d 0), see (s [x] [hyo]) [i, u],
      see (s [hyo] [f]) [.summon 0 [], u], see (s [monsterReborn] [f]) [.activate 0 (a 0), u],
      see (s [x, x] [f, f]) ([i, u] ++ p ++ d 0 ++ [i, u]),
      see (s [smashingGround] []) ([.activate 0 none] ++ p ++ [.trigger 0 (some (.grave .opp 0))] ++ p)] =
    [some ([[], ["神影依·神子晶"], [], ["冰"], ["小龙", "电子龙"], ["影依融合", "影依融合"]], [[8000, 8000], [], [2450]]), none,
      none, none, none, none, some ([[], [], [], ["影依融合"], ["小龙", "地碎"], ["神影依·神子晶"]], [[8000, 8000], [],
      []])] := by decide +kernel

/-- 六花精 铁筷子：自己场上有「六花」怪兽的场合，对方以自己场上的怪兽为对象的怪兽的效果发动时，把手卡或者场上的这张卡解放，那个效果无效（怪兽不破坏）；场上的这张卡自己就是「六花」怪兽，是对象的时候也可以。没有「六花」怪兽不行，
魔法卡不行。手卡和场上的合起来 1 回合只能用 1 次 -/
theorem puzzle908_rikka_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i);
    let k := helleboreTheRikkaFairy; let g := k.toMonster; let r := rikkaPetal.toMonster;
    let z := exiledForce.toMonster; let w := armedDragonLV5.toMonster;
    let s := fun (h : List Card) (l e : List Monster) (o : List Card) => State.setup
      { hand := h, monsters := l, spellTraps := [v] } { hand := o, monsters := e, spellTraps := [v] };
      let u := Action.activate 0 none; let x := Action.quick 0 none [0];
    [see (s [] [z] [y, r] [k]) ([.ignite 0 [0] (m 0), u] ++ p),
      see (s [hyo] [w] [y, r] [k]) ([.ignite 0 [0] (m 1), u] ++ p), see (s [] [z] [y] [k]) [.ignite 0 [0] (m 0), u],
      see (s [] [z] [g, y] []) ([.ignite 0 [0] (m 1), x] ++ p),
      see (s [] [z] [g, y] []) ([.ignite 0 [0] (m 0), x] ++ p),
      see (s [offeringsToTheDoomed] [] [y, r] [k]) [.activate 0 (m 0), u],
      see (s [] [z, z] [g, y] [k]) ([.ignite 0 [0] (m 1), u] ++ p ++ [.ignite 0 [0] (m 1), x]),
      see (s [] [z, z] [g, y, r] [k]) ([.ignite 0 [0] (m 1), x] ++ p ++ [.ignite 0 [0] (m 0), u]),
      see (s [] [z, z] [g, y] [k]) ([.ignite 0 [0] (m 1), u] ++ p ++ [.ignite 0 [0] (m 1)] ++ p)] =
    [some ([[], ["巨斧袭击者", "六花的一瓣"], [], [], ["流氓佣兵部队"], ["六花精 铁筷子"]], [[8000, 8000], [], [1700, 0]]),
      some ([["武装龙 LV5"], ["巨斧袭击者", "六花的一瓣"], [], [], ["冰"], ["六花精 铁筷子"]], [[8000, 8000], [2400], [1700,
      0]]), none, some ([[], ["巨斧袭击者"], [], [], ["流氓佣兵部队"], ["六花精 铁筷子"]], [[8000, 8000], [], [1700]]),
      some ([[], ["巨斧袭击者"], [], [], ["流氓佣兵部队"], ["六花精 铁筷子"]], [[8000, 8000], [], [1700]]), none, none, none,
      some ([[], ["六花精 铁筷子"], [], [], ["流氓佣兵部队", "流氓佣兵部队"], ["六花精 铁筷子", "巨斧袭击者"]], [[8000, 8000], [],
      [2600]])] := by decide +kernel

/-- 六花精 铁筷子：在墓地的场合，把自己场上 1 只植物族怪兽解放（里侧表示的也可以），这张卡守备表示特殊召唤；其他种族的不能当代价，1 回合只能用这个卡名的这个效果 1 次 -/
theorem puzzle908_flower_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := helleboreTheRikkaFairy; let r := rikkaPetal;
    let s := fun (l : List Monster) => State.setup
      { grave := [k, k], monsters := l, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
      let u := fun i => [Action.rise true 0 none [i]];
    [see (s [y, r.toMonster]) (u 1 ++ p), see (s [y, r.toMonster]) (u 0),
      see (s [y, r.toMonster .faceDown]) (u 1 ++ p), see (s [r.toMonster, r.toMonster]) (u 0 ++ p ++ u 0)] =
    [some ([["巨斧袭击者", "六花精 铁筷子"], ["巨斧袭击者"], ["六花精 铁筷子", "六花的一瓣"], []], [[8000, 8000], [1700, 2600], [1700],
      [1150]]), none, some ([["巨斧袭击者", "六花精 铁筷子"], ["巨斧袭击者"], ["六花精 铁筷子", "六花的一瓣"], []], [[8000, 8000], [1700,
      2600], [1700], [1150]]), none] := by decide +kernel

/-- 纠错小松狮：自己的怪兽向对方的怪兽攻击宣言时，对方把通常陷阱卡发动的话，丢弃手卡的这张卡，那个发动无效并破坏；和攻击没有关系的强欲之瓶也可以。直接攻击的时候、速攻魔法、永续陷阱（活死人的呼声）、不是攻击宣言时发动的都不行 -/
theorem puzzle908_chow_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let n := fun (i : Nat) => some (Target.monster .mine i); let b := [Action.toBattle] ++ p;
    let k := chowChowChan; let z := opticlops.toMonster; let u := Action.activate 0 none;
    let w := [Action.attack 0 (some 0), .pass];
    let s := fun (l e : List Monster) (t : Card) => State.setup
      { hand := [k, rushRecklessly], monsters := l, spellTraps := [v] }
        { monsters := e, spellTraps := [t.toSet, v], grave := [hyo], deck := [hyo] };
        let o := Action.activateSet 0 none;
    [see (s [z] [y] sakuretsuArmor) (b ++ w ++ [o, u] ++ p ++ p), see (s [z] [y] sakuretsuArmor) (b ++ w ++ [o] ++ p),
      see (s [z] [] mirrorForce) (b ++ [.attack 0 none, .pass, o, u]),
      see (s [z] [y] rushRecklessly) (b ++ w ++ [.activateSet 0 (some (.monster .opp 0)), u]),
      see (s [z] [y] callOfTheHaunted) (b ++ w ++ [.activateSet 0 (some (.grave .opp 0)), u]),
      see (s [z] [y] jarOfGreed) (b ++ w ++ [o, u] ++ p), see (s [z] [y] jarOfGreed) [.activate 1 (n 0), o, u]] =
    [some ([["红色独眼巨人"], [], ["突进"], [], ["纠错小松狮"], ["冰", "炸裂装甲", "巨斧袭击者"]], [[8000, 7900], [1800], []]),
      some ([[], ["巨斧袭击者"], ["纠错小松狮", "突进"], [], ["红色独眼巨人"], ["冰", "炸裂装甲"]], [[8000, 8000], [], [1700]]), none,
      none, none, some ([["红色独眼巨人"], ["巨斧袭击者"], ["突进"], [], ["纠错小松狮"], ["冰", "强欲之瓶"]], [[8000, 8000], [1800],
      [1700]]), none] := by decide +kernel

/-! ## 残局 909：幻变骚灵·拖拽山妪

自己手卡有红色独眼巨人（攻 1800）和突进（攻击力上升 700），场上有特殊召唤的电子龙（攻 2100）和通常召唤的巨斧袭击者（攻 1700）。对方场上有幻变骚灵·拖拽山妪（攻 2200；特殊召唤的对方怪兽的攻击宣言时，
让自己场上 1 只「幻变骚灵」怪兽回到手卡，那次攻击无效）和守备表示的幻变骚灵·延迟菲芬尼拉（守 1000；其他的「幻变骚灵」怪兽不能被选择为攻击对象）。

同调怪兽不能作为代价回到手卡。先用通常召唤的巨斧袭击者把延迟菲芬尼拉破坏，拖拽山妪就不能把电子龙的攻击无效了：600 + 1800。 -/

def puzzle909 (lp : Nat) : State :=
  State.setup
    { hand := [opticlops, rushRecklessly], monsters := [special cyberDragon.toMonster, axeRaider.toMonster] }
    { lp, monsters := [special altergeistDragvirion.toMonster .extra, altergeistFifinellag.toMonster .defense] }

theorem puzzle909_line :
    (puzzle909 2400).isLethal [.activate 1 (some (.monster .mine 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle909_wins : (puzzle909 2400).Wins := by win_search

theorem puzzle909_lp2401 : ¬ (puzzle909 2401).Wins := by no_win_search

/-- 魔轰神兽 鲁比拉达：表侧表示的这张卡被选择作为攻击对象时，从手卡丢弃 1 只「魔轰神」怪兽，那次攻击无效；其他的怪兽不能当代价，别的怪兽被攻击不行，这张卡是里侧表示的不行。攻击被无效以后，别的怪兽还可以攻击 -/
theorem puzzle909_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster; let b := [Action.toBattle] ++ p;
    let k := theFabledRubyruda; let f := fabledOltro; let w := [Action.attack 0 (some 0)];
    let s := fun (e : List Monster) (o : List Card) => State.setup
      { monsters := [y, opticlops.toMonster], spellTraps := [v] } { hand := o, monsters := e, spellTraps := [v] };
      let u := fun i => Action.trigger 0 none [i];
    [see (s [k.toMonster] [hyo, f]) (b ++ w ++ [u 1] ++ p ++ [.attack 1 (some 0)] ++ [.pass] ++ p ++ p),
      see (s [k.toMonster] [hyo, f]) (b ++ w ++ [u 0]), see (s [k.toMonster] [hyo]) (b ++ w ++ p ++ p),
      see (s [k.toMonster, hyo.toMonster] [f]) (b ++ [.attack 0 (some 1), u 0]),
      see (s [k.toMonster .faceDown] [f]) (b ++ w ++ [u 0])] =
    [some ([["巨斧袭击者", "红色独眼巨人"], [], [], ["冰"], [], ["魔轰神 欧特罗", "魔轰神兽 鲁比拉达"]], [[8000, 7300], [1700, 1800],
      []]), none, some ([["巨斧袭击者", "红色独眼巨人"], ["魔轰神兽 鲁比拉达"], [], ["冰"], [], []], [[8000, 8000], [1700, 1800],
      [1100]]), none, none] := by decide +kernel

/-- X-剑士 加拉哈德：这张卡被选择作为攻击对象时，把自己场上 1 只其他的「剑士」怪兽解放（里侧表示的也可以），那次攻击无效；自己、其他的怪兽不能当代价。向怪兽攻击的伤害步骤内攻击力上升 300，
被攻击的伤害步骤内攻击力下降 500，直接攻击的时候不上升 -/
theorem puzzle909_galahad_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster; let b := [Action.toBattle] ++ p;
    let k := xSaberGalahad; let f := xSaberAnuPiranha; let w := [Action.attack 0 (some 0)];
    let s := fun (l e : List Monster) => State.setup
      { monsters := l, spellTraps := [v] } { monsters := e, spellTraps := [v] };
      let u := fun i => Action.trigger 0 none [i];
    [see (s [y] [k.toMonster, f.toMonster]) (b ++ w ++ [u 1] ++ p),
      see (s [y] [k.toMonster, f.toMonster .faceDown]) (b ++ w ++ [u 1] ++ p),
      see (s [y] [k.toMonster, f.toMonster]) (b ++ w ++ [u 0]), see (s [y] [k.toMonster, y]) (b ++ w ++ [u 1]),
      see (s [y] [k.toMonster, f.toMonster]) (b ++ w ++ [.pass] ++ p ++ p),
      see (s [k.toMonster] [special stardustDragon.toMonster .extra]) (b ++ w ++ p ++ p),
      see (s [k.toMonster] [y]) (b ++ w ++ p ++ p), see (s [k.toMonster] []) (b ++ [.attack 0 none] ++ p ++ p)] =
    [some ([["巨斧袭击者"], ["X-剑士 加拉哈德"], [], ["X-剑士 安娜佩瑞拉"]], [[8000, 8000], [1700], [1800]]), some ([["巨斧袭击者"],
      ["X-剑士 加拉哈德"], [], ["X-剑士 安娜佩瑞拉"]], [[8000, 8000], [1700], [1800]]), none, none, some ([["巨斧袭击者"],
      ["X-剑士 安娜佩瑞拉"], [], ["X-剑士 加拉哈德"]], [[8000, 7600], [1700], [1800]]), some ([[], ["星尘龙"], ["X-剑士 加拉哈德"],
      []], [[7600, 8000], [], [2500]]), some ([["X-剑士 加拉哈德"], [], [], ["巨斧袭击者"]], [[8000, 7600], [1800], []]),
      some ([["X-剑士 加拉哈德"], [], [], []], [[8000, 6200], [1800], []])] := by decide +kernel

/-- 幻变骚灵·拖拽山妪：特殊召唤的对方怪兽的攻击宣言时，让自己场上 1 只「幻变骚灵」怪兽回到手卡，那次攻击无效；同调怪兽（自己）、其他的怪兽不能当代价，通常召唤的怪兽的攻击不行，1 回合只能用这个卡名的这个效果 1 次。
被解放送去墓地的场合，自己特殊召唤 -/
theorem puzzle909_dragvirion_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster; let b := [Action.toBattle] ++ p;
    let k := altergeistDragvirion; let g := special k.toMonster .extra;
    let f := altergeistFifinellag.toMonster .defense; let w := fun i j => [Action.attack i (some j)];
    let x := special axeRaider.toMonster;
    let s := fun (l e : List Monster) => State.setup
      { monsters := l, spellTraps := [v] } { monsters := e, spellTraps := [v] };
      let u := fun i => Action.trigger 0 none [i];
    [see (s [x] [g, f]) (b ++ w 0 1 ++ [u 4] ++ p), see (s [x] [g, f]) (b ++ w 0 1 ++ [u 0] ++ p),
      see (s [y] [g, f]) (b ++ w 0 1 ++ [u 4]), see (s [x, x] [g, f, f]) (b ++ w 0 1 ++ [u 4] ++ p ++ w 1 1 ++ [u 4]),
      see (s [x, x] [g, f, f]) (b ++ w 0 1 ++ [u 4] ++ p ++ w 1 1 ++ p ++ p),
      see (s [x] [g, y]) (b ++ w 0 0 ++ [u 0]), see (s [x] [g, y]) (b ++ w 0 1 ++ [u 4]),
      see (s [cannonSoldier.toMonster, g] [y]) ([.ignite 0 [1] none] ++ p ++ [.trigger 0 none] ++ p)] =
    [some ([["巨斧袭击者"], ["幻变骚灵·拖拽山妪"], [], ["幻变骚灵·延迟菲芬尼拉"], [], [], [], []], [[8000, 8000], [1700],
      [2200], [1200]]), none, none, none, some ([["巨斧袭击者", "巨斧袭击者"], ["幻变骚灵·拖拽山妪"], [], ["幻变骚灵·延迟菲芬尼拉"],
      [], ["幻变骚灵·延迟菲芬尼拉"], [], []], [[8000, 8000], [1700, 1700], [2200], [1200]]), none, none,
      some ([["加农炮兵", "幻变骚灵·拖拽山妪"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 7500], [1400, 2200],
      [1700], [1150]])] := by decide +kernel

/-! ## 残局 910：对峙的宿命、鹰身女郎2

自己手卡有地碎，场上有鹰身女郎2（攻 1300；战斗破坏的反转效果怪兽的效果无效化）和黑魔术师（攻 2500），盖放着对峙的宿命（自己场上有「青眼白龙」或者「黑魔术师」的场合，对方场上的全部表侧表示怪兽的效果无效化）。
对方手卡有幸福恋人，场上有里侧守备表示的食人虫（守 600；反转的场合，场上 1 只怪兽破坏）和神光之宣告者（守 2800；从手卡把 1 只天使族怪兽送去墓地，发动无效并破坏）。

对峙的宿命先发动，地碎才能把神光之宣告者破坏。食人虫由鹰身女郎2 来攻击：2500。 -/

def puzzle910 (lp : Nat) : State :=
  State.setup
    { hand := [smashingGround], monsters := [harpieLady2.toMonster, darkMagician.toMonster],
      spellTraps := [destinedRivals.toSet] }
    { lp, hand := [happyLover], monsters := [manEaterBug.toMonster .faceDown, heraldOfPerfection.toMonster] }

theorem puzzle910_line :
    (puzzle910 2500).isLethal [.activateSet 0 none [], .pass, .pass, .activate 0 none, .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 (some (.monster .mine 0)), .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle910_wins : (puzzle910 2500).Wins := by win_search

theorem puzzle910_lp2501 : ¬ (puzzle910 2501).Wins := by no_win_search

/-- 对峙的宿命：自己场上有「青眼白龙」或者「黑魔术师」的场合，对方场上的全部表侧表示怪兽的效果无效化，神光之宣告者这个回合就不能发动效果了。没有这两只怪兽、它是里侧表示的不能发动；对方场上没有表侧表示的效果怪兽不能发动。
1 回合只能发动 1 张 -/
theorem puzzle910_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let y := axeRaider.toMonster;
    let k := destinedRivals; let r := heraldOfPerfection.toMonster; let i := Action.activateSet 0 none;
    let x := Action.quick 0 none [0]; let q := Action.activate 0 none; let z := blueEyesWhiteDragon.toMonster;
    let s := fun (h t : List Card) (l e : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := t.map (·.toSet) } { hand := [happyLover], monsters := e };
    [see (s [hinotama] [k] [z] [r]) ([i] ++ p ++ [q, x]), see (s [hinotama] [k] [z] [r]) ([i] ++ p ++ [q] ++ p),
      see (s [hinotama] [k] [darkMagician.toMonster] [r]) ([i] ++ p ++ [q] ++ p),
      see (s [hinotama] [k] [z] [r]) ([i, x] ++ p), see (s [] [k] [y] [r]) [i],
      see (s [] [k] [blueEyesWhiteDragon.toMonster .faceDown] [r]) [i], see (s [] [k] [z] [y]) [i],
      see (s [] [k] [z] [heraldOfPerfection.toMonster .faceDown]) [i], see (s [] [k, k] [z] [r]) ([i] ++ p ++ [i])] =
    [some ([["青眼白龙"], ["神光之宣告者"], [], [], ["对峙的宿命"], ["幸福恋人"]], [[8000, 8000], [3000], [1800]]),
      some ([["青眼白龙"], ["神光之宣告者"], [], ["幸福恋人"], ["对峙的宿命", "火球"], []], [[8000, 7500], [3000], [1800]]),
      some ([["黑魔术师"], ["神光之宣告者"], [], ["幸福恋人"], ["对峙的宿命", "火球"], []], [[8000, 7500], [2500], [1800]]),
      some ([["青眼白龙"], ["神光之宣告者"], ["火球"], [], ["对峙的宿命"], ["幸福恋人"]], [[8000, 8000], [3000], [1800]]), none,
      none, none, none, none] := by decide +kernel

/-- 抒情歌鸲-鸟击：自己场上有「抒情歌鸲」怪兽的场合，对方场上的全部表侧表示怪兽的效果无效化；没有「抒情歌鸲」怪兽不能发动，1 回合只能发动 1 张 -/
theorem puzzle910_strike_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := lyriluscBirdStrike; let r := heraldOfPerfection.toMonster; let i := Action.activate 0 none;
    let x := Action.quick 0 none [0]; let z := lyriluscTurquoiseWarbler.toMonster;
    let s := fun (h : List Card) (l e : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [v] }
      { hand := [happyLover], monsters := e, spellTraps := [v] };
    [see (s [k, hinotama] [z] [r]) ([i] ++ p ++ [i, x]), see (s [k, hinotama] [z] [r]) ([i] ++ p ++ [i] ++ p),
      see (s [k] [y] [r]) [i], see (s [k, k] [z] [r]) ([i] ++ p ++ [i])] =
    [some ([["抒情歌鸲-绿松石莺"], ["神光之宣告者"], [], [], ["抒情歌鸲-鸟击"], ["幸福恋人"]], [[8000, 8000], [100], [1800]]),
      some ([["抒情歌鸲-绿松石莺"], ["神光之宣告者"], [], ["幸福恋人"], ["抒情歌鸲-鸟击", "火球"], []], [[8000, 7500], [100], [1800]]),
      none, none] := by decide +kernel

/-- 鹰身女郎2：战斗破坏的反转效果怪兽的效果无效化，食人虫不能破坏怪兽；鹰身女郎就会被破坏。不是反转效果怪兽的（杀人番茄）效果照样处理 -/
theorem puzzle910_harpie_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := harpieLady2; let r := manEaterBug.toMonster .faceDown; let w := [Action.attack 0 (some 0)] ++ p ++ p;
    let q := mysticTomato.toMonster .defense;
    let s := fun (l e : List Monster) => State.setup
      { monsters := l, spellTraps := [v] } { monsters := e, spellTraps := [v], deck := [darkResonator] };
    [see (s [k.toMonster] [r]) (b ++ w),
      see (s [k.toMonster] [r]) (b ++ w ++ [.trigger 0 (some (.monster .mine 0))] ++ p),
      see (s [harpieLady.toMonster] [r]) (b ++ w ++ [.trigger 0 (some (.monster .mine 0))] ++ p),
      see (s [k.toMonster] [q]) (b ++ w ++ [.trigger 0 none] ++ p ++ c 0)] =
    [some ([["鹰身女郎2"], ["食人虫"], [], []], [[8000, 8000], [1300], [450]]), some ([["鹰身女郎2"], [], [], ["食人虫"]],
      [[8000, 8000], [1300], []]), some ([[], [], ["鹰身女郎"], ["食人虫"]], [[8000, 8000], [], []]), some ([["鹰身女郎2"],
      ["暗黑共鸣者"], [], ["杀人番茄"]], [[8000, 8000], [1300], [1300]])] := by decide +kernel

end YuGiOh.Puzzles
