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

/-! ## 残局 911：机限爆弹

自己场上有机皇兵 神陆一型（攻 1600）和巨斧袭击者（攻 1700），盖放着机限爆弹（以自己场上 1 只表侧表示的「机皇」怪兽和对方场上 1 张卡为对象，破坏）。对方场上有冰（攻 800）和幻之狮鹫（攻 2000）。

机皇兵 神陆一型先攻击，攻击完了再让它和幻之狮鹫一起破坏：800 + 1700。 -/

def puzzle911 (lp : Nat) : State :=
  State.setup
    { monsters := [meklordArmyOfGranel.toMonster, axeRaider.toMonster], spellTraps := [mektimedBlast.toSet] }
    { lp, monsters := [hyo.toMonster, phantomGryphon.toMonster] }

theorem puzzle911_line :
    (puzzle911 2500).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activateSet 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.opp, true, 0⟩])), .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle911_wins : (puzzle911 2500).Wins := by win_search

theorem puzzle911_lp2501 : ¬ (puzzle911 2501).Wins := by no_win_search

/-- 机限爆弹：以自己场上 1 只表侧表示的「机皇」怪兽和对方场上 1 张卡为对象，破坏；对方的里侧表示的怪兽、盖放的卡都可以。自己的怪兽不是「机皇」怪兽、没有选对方的卡都不行。「机皇」怪兽先离开了的话，对方的卡照样破坏 -/
theorem puzzle911_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot); let o := fun (i : Nat) => (⟨.opp, true, i⟩ : Spot);
    let w := fun (i : Nat) => (⟨.opp, false, i⟩ : Spot); let z := fun (l : List Spot) => some (Target.cards l);
    let k := mektimedBlast; let r := meklordArmyOfGranel.toMonster;
    let s := State.setup
      { monsters := [r, y], spellTraps := [k.toSet] } { monsters := [y, hyo.toMonster .faceDown], spellTraps := [v] };
      let u := fun (l : List Spot) => Action.activateSet 0 (z l);
    [see s ([u [f 0, o 0]] ++ p), see s ([u [f 0, o 1]] ++ p), see s
        ([u [f 0, w 0]] ++ p), see s [u [f 1, o 0]], see s [u [f 0]], see s [u [f 0, f 1]], see s
        ([u [f 0, o 0], .activateSet 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["巨斧袭击者"], ["冰"], [], ["强制脱出装置"], [], [], ["机皇兵 神陆一型", "机限爆弹"], ["巨斧袭击者"]], [[8000, 8000], [1700],
      [800]]), some ([["巨斧袭击者"], ["巨斧袭击者"], [], ["强制脱出装置"], [], [], ["机皇兵 神陆一型", "机限爆弹"], ["冰"]], [[8000, 8000],
      [1700], [1700]]), some ([["巨斧袭击者"], ["巨斧袭击者", "冰"], [], [], [], [], ["机皇兵 神陆一型", "机限爆弹"], ["强制脱出装置"]],
      [[8000, 8000], [1700], [1700, 800]]), none, none, none, some ([["巨斧袭击者"], ["冰"], [], [], ["机皇兵 神陆一型"], [],
      ["机限爆弹"], ["强制脱出装置", "巨斧袭击者"]], [[8000, 8000], [1700], [800]])] := by decide +kernel

/-- 虫甲爆破：以自己场上 1 张「甲虫装机」卡和对方场上 2 张表侧表示的卡为对象，破坏。对方的卡是盖放的、只有 1 张、自己的卡不是「甲虫装机」卡都不行 -/
theorem puzzle911_armor_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot); let o := fun (i : Nat) => (⟨.opp, true, i⟩ : Spot);
    let w := fun (i : Nat) => (⟨.opp, false, i⟩ : Spot); let z := fun (l : List Spot) => some (Target.cards l);
    let k := armorBlast; let r := inzektorExaStag.toMonster;
    let s := fun (l : List Card) => State.setup
      { hand := [k], monsters := [special r .extra, y] }
        { monsters := [y, hyo.toMonster], spellTraps := v :: l.map (·.toFaceUp) };
        let u := fun (l : List Spot) => Action.activate 0 (z l);
    [see (s []) ([u [f 0, o 0, o 1]] ++ p), see (s [recycle]) ([u [f 0, o 0, w 1]] ++ p),
      see (s []) [u [f 0, o 0, w 0]], see (s []) [u [f 1, o 0, o 1]], see (s []) [u [f 0, o 0]]] =
    [some ([["巨斧袭击者"], [], [], ["强制脱出装置"], ["甲虫装机 艾可萨锹甲", "虫甲爆破"], ["巨斧袭击者", "冰"]], [[8000, 8000], [1700], []]),
      some ([["巨斧袭击者"], ["冰"], [], ["强制脱出装置"], ["甲虫装机 艾可萨锹甲", "虫甲爆破"], ["巨斧袭击者", "再生"]], [[8000, 8000], [1700],
      [800]]), none, none, none] := by decide +kernel

/-- 奈芙提斯的希望：以自己场上 1 张「奈芙提斯」卡和对方场上 1 张卡为对象，破坏；1 回合只能发动 1 张 -/
theorem puzzle911_hope_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot); let o := fun (i : Nat) => (⟨.opp, true, i⟩ : Spot);
    let w := fun (i : Nat) => (⟨.opp, false, i⟩ : Spot); let z := fun (l : List Spot) => some (Target.cards l);
    let k := lastHopeOfNephthys; let r := handOfNephthys.toMonster;
    let s := State.setup { hand := [k, k], monsters := [r, r, y] } { monsters := [y], spellTraps := [v] };
    let u := fun (l : List Spot) => Action.activate 0 (z l);
    [see s ([u [f 0, o 0]] ++ p), see s ([u [f 0, w 0]] ++ p), see s [u [f 2, o 0]], see s
        ([u [f 0, o 0]] ++ p ++ [u [f 0, w 0]])] =
    [some ([["奈芙提斯之引导者", "巨斧袭击者"], [], [], ["强制脱出装置"], ["奈芙提斯的希望"], [], ["奈芙提斯之引导者", "奈芙提斯的希望"], ["巨斧袭击者"]],
      [[8000, 8000], [600, 1700], []]), some ([["奈芙提斯之引导者", "巨斧袭击者"], ["巨斧袭击者"], [], [], ["奈芙提斯的希望"], [],
      ["奈芙提斯之引导者", "奈芙提斯的希望"], ["强制脱出装置"]], [[8000, 8000], [600, 1700], [1700]]), none, none] := by decide +kernel

/-- 连接爆发：以自己场上 1 只连接怪兽和对方场上 1 只怪兽为对象，破坏，那之后抽 1 张。卡组没有卡不能发动，自己的怪兽不是连接怪兽不行。连接怪兽先离开了的话，对方的怪兽照样破坏，也能抽卡。1 回合只能发动 1 张 -/
theorem puzzle911_link_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot); let o := fun (i : Nat) => (⟨.opp, true, i⟩ : Spot);
    let z := fun (l : List Spot) => some (Target.cards l);
    let k := linkBurst; let r := special trafficGhost.toMonster .extra;
    let s := fun (d : List Card) => State.setup
      { hand := [k, k], monsters := [r, y], deck := d } { monsters := [y, y], spellTraps := [v] };
      let u := fun (l : List Spot) => Action.activate 0 (z l);
    [see (s [hyo]) ([u [f 0, o 0]] ++ p), see (s []) [u [f 0, o 0]], see (s [hyo]) [u [f 1, o 0]],
      see (s [hyo]) ([u [f 0, o 0], .activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s [hyo, hyo]) ([u [f 0, o 0]] ++ p ++ [u [f 0, o 0]])] =
    [some ([["巨斧袭击者"], ["巨斧袭击者"], ["连接爆发", "冰"], [], ["流量幽灵", "连接爆发"], ["巨斧袭击者"], [], [], [], []], [[8000,
      8000], [1700], [1700]]), none, none, some ([["巨斧袭击者"], ["巨斧袭击者"], ["连接爆发", "冰"], [], ["连接爆发"], ["强制脱出装置",
      "巨斧袭击者"], [], [], ["流量幽灵"], []], [[8000, 8000], [1700], [1700]]), none] := by decide +kernel

/-- 毒蛇供物：以自己场上 1 只爬虫类族怪兽和对方场上 2 张卡为对象，3 张都破坏。对方的卡只有 1 张、自己的怪兽不是爬虫类族都不行。有 1 张先离开了的话，3 张都不破坏 -/
theorem puzzle911_snake_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot); let o := fun (i : Nat) => (⟨.opp, true, i⟩ : Spot);
    let w := fun (i : Nat) => (⟨.opp, false, i⟩ : Spot); let z := fun (l : List Spot) => some (Target.cards l);
    let k := offeringToTheSnakeDeity; let r := alienShocktrooper.toMonster;
    let s := State.setup
      { monsters := [r, y], spellTraps := [k.toSet] } { monsters := [y, hyo.toMonster], spellTraps := [v] };
      let u := fun (l : List Spot) => Action.activateSet 0 (z l);
    [see s ([u [f 0, o 0, o 1]] ++ p), see s
        ([u [f 0, o 0, w 0]] ++ p), see s [u [f 0, o 0]], see s [u [f 1, o 0, o 1]], see s
        ([u [f 0, o 0, o 1], .activateSet 0 (some (.monster .opp 0))] ++ p)] =
    [some ([["巨斧袭击者"], [], [], ["强制脱出装置"], [], [], ["外星人士兵", "毒蛇供物"], ["巨斧袭击者", "冰"]], [[8000, 8000], [1700],
      []]), some ([["巨斧袭击者"], ["冰"], [], [], [], [], ["外星人士兵", "毒蛇供物"], ["巨斧袭击者", "强制脱出装置"]], [[8000, 8000],
      [1700], [800]]), none, none, some ([["外星人士兵", "巨斧袭击者"], ["冰"], [], [], [], ["巨斧袭击者"], ["毒蛇供物"],
      ["强制脱出装置"]], [[8000, 8000], [1900, 1700], [800]])] := by decide +kernel

/-- 恐牙狼 钻石恐狼：取除 1 个超量素材，以自己场上 1 只兽族·兽战士族·鸟兽族怪兽和场上 1 张卡为对象，破坏；这张卡自己可以当那只兽族怪兽，另 1 张也可以是自己的卡。战士族怪兽不行，没有取除素材不行，1 回合 1 次 -/
theorem puzzle911_wolf_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot); let o := fun (i : Nat) => (⟨.opp, true, i⟩ : Spot);
    let w := fun (i : Nat) => (⟨.opp, false, i⟩ : Spot); let z := fun (l : List Spot) => some (Target.cards l);
    let r := { special diamondDireWolf.toMonster .extra with xyzMats := [(hyo, false), (petitDragon, false)] };
    let s := State.setup { monsters := [r, battleOx.toMonster, y] } { monsters := [y], spellTraps := [v] };
    let u := fun (l : List Spot) => Action.ignite 0 [0] (z l);
    [see s ([u [f 0, o 0]] ++ p), see s ([u [f 1, w 0]] ++ p), see s
        ([u [f 0, f 2]] ++ p), see s [u [f 2, o 0]], see s [.ignite 0 [] (z [f 0, o 0])], see s
        ([u [f 1, o 0]] ++ p ++ [u [f 0, w 0]])] =
    [some ([["牛头人", "巨斧袭击者"], [], [], ["强制脱出装置"], ["冰", "恐牙狼 钻石恐狼", "小龙"], ["巨斧袭击者"]], [[8000, 8000], [1700,
      1700], []]), some ([["恐牙狼 钻石恐狼", "巨斧袭击者"], ["巨斧袭击者"], [], [], ["冰", "牛头人"], ["强制脱出装置"]], [[8000, 8000],
      [2000, 1700], [1700]]), some ([["牛头人"], ["巨斧袭击者"], [], ["强制脱出装置"], ["冰", "恐牙狼 钻石恐狼", "巨斧袭击者", "小龙"], []],
      [[8000, 8000], [1700], [1700]]), none, none, none] := by decide +kernel

/-! ## 残局 912：死之魔术箱、猛突进

自己手卡有死之魔术箱（对方场上 1 只怪兽破坏，那之后，自己场上 1 只怪兽的控制权移给对方），场上有大型肉畜（攻 1800）、冰（攻 800）和巨斧袭击者（攻 1700），盖放着猛突进（自己场上 1 只兽族怪兽破坏，
对方场上 1 只怪兽回到卡组）。对方场上有宇宙女王（攻 2900）和哥布林突击部队（攻 2300）。

死之魔术箱把宇宙女王破坏，把冰给对方。大型肉畜攻击冰，再和哥布林突击部队一起离开：1000 + 1700。 -/

def puzzle912 (lp : Nat) : State :=
  State.setup
    { hand := [mysticBox], monsters := [greatAngus.toMonster, hyo.toMonster, axeRaider.toMonster],
      spellTraps := [superRushRecklessly.toSet] }
    { lp, monsters := [cosmoQueen.toMonster, goblinAttackForce.toMonster] }

theorem puzzle912_line :
    (puzzle912 2700).isLethal [
      .activate 0 (some (.duo { on := [⟨.opp, true, 0⟩] } { on := [⟨.mine, true, 1⟩] })), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass,
      .activateSet 0 (some (.duo { on := [⟨.mine, true, 0⟩] } { on := [⟨.opp, true, 0⟩] })), .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle912_wins : (puzzle912 2700).Wins := by win_search

theorem puzzle912_lp2701 : ¬ (puzzle912 2701).Wins := by no_win_search

/-- 猛突进：以自己场上 1 只表侧表示的兽族怪兽和对方场上 1 只怪兽为对象，前者破坏，后者回到卡组；对方的怪兽是里侧表示也可以。兽战士族怪兽不行，对方那边选自己的怪兽不行。兽族怪兽先离开了的话什么都不处理；
对方的怪兽先离开了的话，兽族怪兽照样破坏 -/
theorem puzzle912_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot); let o := fun (i : Nat) => (⟨.opp, true, i⟩ : Spot);
    let d := fun (a b : List Spot) => some (Target.duo { on := a } { on := b });
    let k := superRushRecklessly; let r := greatAngus.toMonster;
    let s := State.setup
      { monsters := [r, battleOx.toMonster], spellTraps := [k.toSet] }
        { monsters := [y, hyo.toMonster .faceDown], spellTraps := [v] };
        let u := fun (a b : List Spot) => Action.activateSet 0 (d a b);
        let e := fun (t : Target) => [Action.activateSet 0 (some t)];
    [see s ([u [f 0] [o 0]] ++ p), see s ([u [f 0] [o 1]] ++ p), see s [u [f 1] [o 0]], see s [u [f 0] [f 1]], see s
        ([u [f 0] [o 0]] ++ e (.monster .mine 0) ++ p), see s ([u [f 0] [o 0]] ++ e (.monster .opp 0) ++ p)] =
    [some ([["牛头人"], ["冰"], [], [], ["大型肉畜", "猛突进"], [], [], ["巨斧袭击者"]], [[8000, 8000], [1700], [800]]),
      some ([["牛头人"], ["巨斧袭击者"], [], [], ["大型肉畜", "猛突进"], [], [], ["冰"]], [[8000, 8000], [1700], [1700]]), none,
      none, some ([["牛头人"], ["巨斧袭击者", "冰"], ["大型肉畜"], [], ["猛突进"], ["强制脱出装置"], [], []], [[8000, 8000], [1700],
      [1700, 800]]), some ([["牛头人"], ["冰"], [], ["巨斧袭击者"], ["大型肉畜", "猛突进"], ["强制脱出装置"], [], []], [[8000, 8000],
      [1700], [800]])] := by decide +kernel

/-- 死之魔术箱：对方场上 1 只怪兽破坏，那之后自己场上 1 只怪兽的控制权移给对方，表示形式不变。对方的怪兽区满了也能发动，因为先破坏 1 只；连接怪兽要选放在哪一格。两个对象不能反过来，对方没有怪兽不能发动。
对方的怪兽先离开了的话，控制权不变；自己的怪兽先离开了的话，对方的怪兽照样破坏 -/
theorem puzzle912_box_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot); let o := fun (i : Nat) => (⟨.opp, true, i⟩ : Spot);
    let d := fun (a b : List Spot) => some (Target.duo { on := a } { on := b });
    let k := mysticBox; let q := special trafficGhost.toMonster .extra; let r := opticlops.toMonster;
    let s := fun (l m : List Monster) => State.setup
      { hand := [k], monsters := l } { monsters := m, spellTraps := [v] };
      let u := fun (a b : List Spot) => Action.activate 0 (d a b);
      let e := fun (t : Target) => [Action.activateSet 0 (some t)];
    [see (s [y] [r]) ([u [o 0] [f 0]] ++ p), see (s [y] [r, r, r, r, r]) ([u [o 0] [f 0]] ++ p),
      see (s [y] [r]) [u [f 0] [o 0]], see (s [y] [r]) ([u [o 0] [f 0]] ++ e (.monster .opp 0) ++ p),
      see (s [y] [r]) ([u [o 0] [f 0]] ++ e (.monster .mine 0) ++ p),
      see (s [q] [r]) ([.activate 0 (some (.duo { on := [o 0] } { on := [f 0], zone := .col 2 }))] ++ p),
      see (s [y] []) [.activate 0 none], see (s [axeRaider.toMonster .defense] [r]) ([u [o 0] [f 0]] ++ p)] =
    [some ([[], ["巨斧袭击者"], [], [], ["死之魔术箱"], ["红色独眼巨人"]], [[8000, 8000], [], [1700], [1150]]), some ([[],
      ["红色独眼巨人", "红色独眼巨人", "红色独眼巨人", "红色独眼巨人", "巨斧袭击者"], [], [], ["死之魔术箱"], ["红色独眼巨人"]], [[8000, 8000], [],
      [1800, 1800, 1800, 1800, 1700], [1700, 1700, 1700, 1700, 1150]]), none, some ([["巨斧袭击者"], [], [],
      ["红色独眼巨人"], ["死之魔术箱"], ["强制脱出装置"]], [[8000, 8000], [1700], [], []]), some ([[], [], ["巨斧袭击者"], [],
      ["死之魔术箱"], ["强制脱出装置", "红色独眼巨人"]], [[8000, 8000], [], [], []]), some ([[], ["流量幽灵"], [], [], ["死之魔术箱"],
      ["红色独眼巨人"]], [[8000, 8000], [], [1800], [0]]), none, some ([[], ["巨斧袭击者"], [], [], ["死之魔术箱"], ["红色独眼巨人"]],
      [[8000, 8000], [], [1700], [1150]])] := by decide +kernel

/-! ## 残局 913：生者之书-禁断的咒术-

自己手卡有生者之书-禁断的咒术-（自己墓地 1 只不死族怪兽特殊召唤，对方墓地 1 只怪兽除外）和地碎，墓地有龙僵尸（攻 1600），场上有巨斧袭击者（攻 1700）。对方墓地有红色独眼巨人（攻 1800），盖放着活死人的呼声。

对方不马上发动活死人的呼声的话，红色独眼巨人被除外，它就没有对象了。马上发动的话，龙僵尸照样特殊召唤，再用地碎把红色独眼巨人破坏：1600 + 1700。 -/

def puzzle913 (lp : Nat) : State :=
  State.setup
    { hand := [bookOfLife, smashingGround], monsters := [axeRaider.toMonster], grave := [dragonZombie] }
    { lp, grave := [opticlops], spellTraps := [callOfTheHaunted.toSet] }

theorem puzzle913_line :
    (puzzle913 3300).isLethal [.activate 0 (some (.duo { opp := [0] } { mine := [0] })), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle913_wins : (puzzle913 3300).Wins := by win_search

theorem puzzle913_lp3301 : ¬ (puzzle913 3301).Wins := by no_win_search

/-- 生者之书-禁断的咒术-：自己墓地 1 只不死族怪兽特殊召唤，对方墓地 1 只怪兽除外。对方墓地选魔法卡不行，自己墓地选的不是不死族怪兽不行，对方墓地没有怪兽不能发动，自己的怪兽区满了不能发动。不死族怪兽先被除外的话，
对方的怪兽照样除外 -/
theorem puzzle913_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let y := axeRaider.toMonster;
    let k := bookOfLife; let r := dragonZombie;
    let s := fun (l : List Monster) (g : List Card) => State.setup
      { hand := [k], monsters := l, grave := [r, hyo] } { hand := [dDCrow], monsters := [y], grave := g };
      let u := fun (i j : Nat) => Action.activate 0 (some (.duo { opp := [i] } { mine := [j] }));
    [see (s [] [opticlops, hinotama]) ([u 0 0] ++ p), see (s [] [opticlops, hinotama]) [u 0 1],
      see (s [] [opticlops, hinotama]) [u 1 0], see (s [] []) [.activate 0 none],
      see (s [y, y, y, y, y] [opticlops]) [u 0 0],
      see (s [] [opticlops]) ([u 0 0, .activate 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["龙僵尸"], ["巨斧袭击者"], [], ["D.D.乌鸦"], ["冰", "生者之书-禁断的咒术-"], ["火球"], [], ["红色独眼巨人"]], [[8000, 8000],
      [1600], [1700]]), none, none, none, none, some ([[], ["巨斧袭击者"], [], [], ["冰", "生者之书-禁断的咒术-"], ["D.D.乌鸦"],
      ["龙僵尸"], ["红色独眼巨人"]], [[8000, 8000], [], [1700]])] := by decide +kernel

/-- 炎王炎环：自己场上 1 只炎属性怪兽破坏，自己墓地 1 只炎属性怪兽特殊召唤；怪兽区满了也能发动，因为先破坏 1 只。场上的、墓地的不是炎属性怪兽都不行，墓地没有炎属性怪兽不能发动。场上的怪兽先离开了的话，
墓地的怪兽不特殊召唤。1 回合只能发动 1 张 -/
theorem puzzle913_circle_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot);
    let q := fun (a : List Spot) (l : List Nat) => some (Target.duo { on := a } { mine := l });
    let k := circleOfTheFireKings; let r := flameDancer.toMonster;
    let s := fun (l : List Monster) (g : List Card) => State.setup
      { hand := [k, k], monsters := l, grave := g } { monsters := [y], spellTraps := [v] };
      let u := fun (a : List Spot) (l : List Nat) => Action.activate 0 (q a l);
    [see (s [r] [greatAngus, hyo]) ([u [f 0] [0]] ++ p), see (s [r, y, y, y, y] [greatAngus]) ([u [f 0] [0]] ++ p),
      see (s [r, y] [greatAngus, hyo]) [u [f 1] [0]], see (s [r, y] [greatAngus, hyo]) [u [f 0] [1]],
      see (s [r] []) [.activate 0 none],
      see (s [r] [greatAngus]) ([u [f 0] [0], .activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s [r, r] [greatAngus, greatAngus]) ([u [f 0] [0]] ++ p ++ [u [f 0] [0]])] =
    [some ([["大型肉畜"], ["巨斧袭击者"], ["炎王炎环"], [], ["冰", "火焰舞者", "炎王炎环"], []], [[8000, 8000], [1800], [1700]]),
      some ([["巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "大型肉畜"], ["巨斧袭击者"], ["炎王炎环"], [], ["火焰舞者", "炎王炎环"], []],
      [[8000, 8000], [1700, 1700, 1700, 1700, 1800], [1700]]), none, none, none, some ([[], ["巨斧袭击者"], ["炎王炎环",
      "火焰舞者"], [], ["大型肉畜", "炎王炎环"], ["强制脱出装置"]], [[8000, 8000], [], [1700]]), none] := by decide +kernel

/-- 刚鬼反派转正：自己场上 1 张「刚鬼」卡破坏，自己墓地 1 只「刚鬼」怪兽特殊召唤；被破坏的刚鬼 过肩摔霸王龙照样可以检索。场上的、墓地的不是「刚鬼」卡都不行。场上的卡先离开了的话，墓地的怪兽不特殊召唤 -/
theorem puzzle913_gouki_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot);
    let q := fun (a : List Spot) (l : List Nat) => some (Target.duo { on := a } { mine := l });
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := goukiFaceTurn; let r := goukiSuprex.toMonster;
    let s := State.setup
      { hand := [k, k], monsters := [r, y], grave := [goukiTwistcobra, hyo], deck := [goukiIronClaw, hyo] }
        { monsters := [y], spellTraps := [v] };
        let u := fun (a : List Spot) (l : List Nat) => Action.activate 0 (q a l);
    [see s ([u [f 0] [0]] ++ p ++ [.trigger 0 none] ++ p ++ c 0), see s
        ([u [f 0] [0]] ++ p ++ [.pass] ++ p), see s [u [f 1] [0]], see s [u [f 0] [1]], see s
        ([u [f 0] [0], .activateSet 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["巨斧袭击者", "刚鬼 固定眼镜蛇"], ["巨斧袭击者"], ["刚鬼反派转正", "刚鬼 铁爪手"], [], ["冰", "刚鬼 过肩摔霸王龙", "刚鬼反派转正"], [], ["冰"],
      []], [[8000, 8000], [1700, 1600], [1700]]), some ([["巨斧袭击者", "刚鬼 固定眼镜蛇"], ["巨斧袭击者"], ["刚鬼反派转正"], [], ["冰",
      "刚鬼 过肩摔霸王龙", "刚鬼反派转正"], [], ["刚鬼 铁爪手", "冰"], []], [[8000, 8000], [1700, 1600], [1700]]), none, none,
      some ([["巨斧袭击者"], ["巨斧袭击者"], ["刚鬼反派转正", "刚鬼 过肩摔霸王龙"], [], ["刚鬼 固定眼镜蛇", "冰", "刚鬼反派转正"], ["强制脱出装置"],
      ["刚鬼 铁爪手", "冰"], []], [[8000, 8000], [1700], [1700]])] := by decide +kernel

/-- 旋转引导扇区（密码 36668118）的替身：主动撞针龙连接召唤成功时把它加入手卡。

导入不了（从手卡、墓地把卡名不同的几只「弹丸」怪兽特殊召唤），这里只写「弹丸」怪兽的攻击力·守备力上升 300。 -/
def bootSectorLaunch : Card :=
  { name := "旋转引导扇区",
    kind := .spell .field .nothing (auras := [.stats { series := some "Rokket" } 300 0 300 0]) }

/-! ## 残局 914：永火雷破

自己手卡有永火骑士（攻 1400）和死者苏生，墓地有永火兽（攻 1600），盖放着永火雷破（自己没有手卡的场合，自己墓地 1 张「永火」卡除外，对方场上 1 张卡破坏）。对方场上有哥布林突击部队（攻 2300），
墓地有暗魔界的战士 暗黑之剑（攻 1800）。

永火兽要留在墓地给永火雷破除外，所以死者苏生拿对方墓地的暗黑之剑：1400 + 1800。 -/

def puzzle914 (lp : Nat) : State :=
  State.setup
    { hand := [infernityKnight, monsterReborn], grave := [infernityBeast], spellTraps := [infernityBreak.toSet] }
    { lp, monsters := [goblinAttackForce.toMonster], grave := [darkBlade] }

theorem puzzle914_line :
    (puzzle914 3200).isLethal [.activate 1 (some (.grave .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .activateSet 0 (some (.duo { mine := [0] } { on := [⟨.opp, true, 0⟩] })), .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle914_wins : (puzzle914 3200).Wins := by win_search

theorem puzzle914_lp3201 : ¬ (puzzle914 3201).Wins := by no_win_search

/-- 主动撞针龙：用 1 只 4 星以下的龙族怪兽连接召唤；连接召唤成功的场合可以从卡组把「旋转引导扇区」加入手卡。自己场上 1 只表侧表示怪兽破坏，自己墓地 1 只「弹丸」怪兽加入手卡，破坏这张卡自己也可以；
墓地选的不是「弹丸」怪兽不行。场上的怪兽先离开了的话，墓地的怪兽不加入手卡。这个卡名的这个效果 1 回合 1 次 -/
theorem puzzle914_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot);
    let q := fun (a : List Spot) (l : List Nat) => some (Target.duo { on := a } { mine := l });
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := strikerDragon; let r := special k.toMonster .extra;
    let s := fun (l : List Monster) => State.setup
      { monsters := l, grave := [rokketTracer, hyo], extra := [k], deck := [hyo, bootSectorLaunch] }
        { monsters := [y], spellTraps := [v] };
        let u := fun (a : List Spot) (l : List Nat) => Action.ignite 0 [] (q a l);
        let e := Action.extraSummon 0 [0] false (.emz false);
    [see (s [petitDragon.toMonster]) ([e, .trigger 0 none] ++ p ++ c 1),
      see (s [petitDragon.toMonster]) ([e] ++ [.pass] ++ p), see (s [y]) [e], see (s [r, y]) ([u [f 1] [0]] ++ p),
      see (s [r, y]) ([u [f 0] [0]] ++ p), see (s [r, y]) [u [f 1] [1]],
      see (s [r, y]) ([u [f 1] [0], .activateSet 0 (some (.monster .mine 1))] ++ p),
      see (s [r, y, y]) ([u [f 1] [0]] ++ p ++ [u [f 1] [0]])] =
    [some ([["主动撞针龙"], ["巨斧袭击者"], ["旋转引导扇区"], [], ["弹丸曳光龙", "冰", "小龙"], [], ["冰"], [], [], []], [[8000, 8000],
      [1000], [1700]]), some ([["主动撞针龙"], ["巨斧袭击者"], [], [], ["弹丸曳光龙", "冰", "小龙"], [], ["冰", "旋转引导扇区"], [], [],
      []], [[8000, 8000], [1000], [1700]]), none, some ([["主动撞针龙"], ["巨斧袭击者"], ["弹丸曳光龙"], [], ["冰", "巨斧袭击者"],
      [], ["冰", "旋转引导扇区"], [], ["主动撞针龙"], []], [[8000, 8000], [1000], [1700]]), some ([["巨斧袭击者"], ["巨斧袭击者"],
      ["弹丸曳光龙"], [], ["冰", "主动撞针龙"], [], ["冰", "旋转引导扇区"], [], ["主动撞针龙"], []], [[8000, 8000], [1700], [1700]]),
      none, some ([["主动撞针龙"], ["巨斧袭击者"], ["巨斧袭击者"], [], ["弹丸曳光龙", "冰"], ["强制脱出装置"], ["冰", "旋转引导扇区"], [],
      ["主动撞针龙"], []], [[8000, 8000], [1000], [1700]]), none] := by decide +kernel

/-- 永火雷破：自己没有手卡的场合，自己墓地 1 张「永火」卡除外，对方场上 1 张卡破坏；除外的可以是陷阱卡。不是「永火」卡不行，有手卡不能发动。墓地的卡先被除外的话，对方的卡不破坏 -/
theorem puzzle914_break_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let o := fun (i : Nat) => (⟨.opp, true, i⟩ : Spot); let w := fun (i : Nat) => (⟨.opp, false, i⟩ : Spot);
    let k := infernityBreak;
    let s := fun (h : List Card) => State.setup
      { hand := h, monsters := [y], grave := [infernityBeast, infernityBarrier, hyo],
        spellTraps := [k.toSet] }
        { hand := [dDCrow], monsters := [y], spellTraps := [v] };
        let u := fun (i : Nat) (b : List Spot) => Action.activateSet 0 (some (.duo { mine := [i] } { on := b }));
    [see (s []) ([u 0 [o 0]] ++ p), see (s []) ([u 1 [w 0]] ++ p), see (s []) [u 2 [o 0]], see (s [hyo]) [u 0 [o 0]],
      see (s []) ([u 0 [o 0], .activate 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["巨斧袭击者"], [], [], ["强制脱出装置"], ["永火防护罩", "冰", "永火雷破"], ["巨斧袭击者"], ["永火兽"], []], [[8000, 8000],
      [1700], []]), some ([["巨斧袭击者"], ["巨斧袭击者"], [], [], ["永火兽", "冰", "永火雷破"], ["强制脱出装置"], ["永火防护罩"], []],
      [[8000, 8000], [1700], [1700]]), none, none, some ([["巨斧袭击者"], ["巨斧袭击者"], [], ["强制脱出装置"], ["永火防护罩", "冰",
      "永火雷破"], ["D.D.乌鸦"], ["永火兽"], []], [[8000, 8000], [1700], [1700]])] := by decide +kernel

/-! ## 残局 915：侵略的侵食崩坏

自己场上有入魔鬼·血石（攻 1950）和巨斧袭击者（攻 1700），盖放着侵略的侵食崩坏（自己场上 1 只表侧表示的「入魔」怪兽除外，对方场上 2 张卡回到手卡）。对方场上有宇宙女王（攻 2900）和冰（攻 800），盖放着炸裂装甲
（攻击怪兽破坏）。

入魔鬼·血石先攻击冰。对方发动炸裂装甲的话，连锁侵略的侵食崩坏，让宇宙女王和冰回到手卡，巨斧袭击者直接攻击：1700。对方不发动的话，伤害更多。 -/

def puzzle915 (lp : Nat) : State :=
  State.setup
    { monsters := [evilswarmHeliotrope.toMonster, axeRaider.toMonster], spellTraps := [infestationTerminus.toSet] }
    { lp, monsters := [cosmoQueen.toMonster, hyo.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle915_line :
    (puzzle915 1700).isLethal [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass,
      .activateSet 0 (some (.duo { on := [⟨.mine, true, 0⟩] } { on := [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩] })),
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle915_wins : (puzzle915 1700).Wins := by win_search

theorem puzzle915_lp1701 : ¬ (puzzle915 1701).Wins := by no_win_search

/-- 侵略的侵食崩坏：自己场上 1 只表侧表示的「入魔」怪兽除外，对方场上 2 张卡回到手卡。对方的卡只有 1 张、自己的怪兽不是「入魔」怪兽都不行。「入魔」怪兽先离开了的话什么都不处理；对方的卡先离开了 1 张的话，
另 1 张照样回到手卡 -/
theorem puzzle915_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot); let o := fun (i : Nat) => (⟨.opp, true, i⟩ : Spot);
    let w := fun (i : Nat) => (⟨.opp, false, i⟩ : Spot);
    let d := fun (a b : List Spot) => some (Target.duo { on := a } { on := b });
    let k := infestationTerminus; let r := evilswarmHeliotrope.toMonster;
    let s := State.setup
      { monsters := [r, y], spellTraps := [k.toSet] } { monsters := [y, hyo.toMonster], spellTraps := [v] };
      let u := fun (a b : List Spot) => Action.activateSet 0 (d a b);
      let e := fun (t : Target) => [Action.activateSet 0 (some t)];
    [see s ([u [f 0] [o 0, o 1]] ++ p), see s
        ([u [f 0] [o 0, w 0]] ++ p), see s [u [f 0] [o 0]], see s [u [f 1] [o 0, o 1]], see s
        ([u [f 0] [o 0, o 1]] ++ e (.monster .mine 0) ++ p), see s
        ([u [f 0] [o 0, o 1]] ++ e (.monster .opp 0) ++ p)] =
    [some ([["巨斧袭击者"], [], [], ["巨斧袭击者", "冰"], ["侵略的侵食崩坏"], [], ["入魔鬼·血石"], []], [[8000, 8000], [1700], []]),
      some ([["巨斧袭击者"], ["冰"], [], ["强制脱出装置", "巨斧袭击者"], ["侵略的侵食崩坏"], [], ["入魔鬼·血石"], []], [[8000, 8000], [1700],
      [800]]), none, none, some ([["巨斧袭击者"], ["巨斧袭击者", "冰"], ["入魔鬼·血石"], [], ["侵略的侵食崩坏"], ["强制脱出装置"], [], []],
      [[8000, 8000], [1700], [1700, 800]]), some ([["巨斧袭击者"], [], [], ["巨斧袭击者", "冰"], ["侵略的侵食崩坏"], ["强制脱出装置"],
      ["入魔鬼·血石"], []], [[8000, 8000], [1700], []])] := by decide +kernel

/-- 仪水镜的返魂术：自己场上 1 只水属性怪兽回到卡组，自己墓地 2 只水属性怪兽加入手卡；融合怪兽回到额外卡组。墓地的怪兽有 1 只不是水属性、只有 1 只、场上的怪兽不是水属性都不行。场上的怪兽先离开了的话，
墓地的怪兽不加入手卡 -/
theorem puzzle915_cycle_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot);
    let q := fun (a : List Spot) (l : List Nat) => some (Target.duo { on := a } { mine := l });
    let k := aquamirrorCycle; let r := c7ColoredFish.toMonster;
    let x := special tearlamentsRulkallos.toMonster .extra;
    let s := fun (l : List Monster) (g : List Card) => State.setup
      { monsters := l, grave := g, spellTraps := [k.toSet] } { monsters := [y], spellTraps := [v] };
      let u := fun (a : List Spot) (l : List Nat) => Action.activateSet 0 (q a l);
    [see (s [r] [hyo, petitDragon, hyo]) ([u [f 0] [0, 2]] ++ p), see (s [x] [hyo, hyo]) ([u [f 0] [0, 1]] ++ p),
      see (s [r] [hyo, petitDragon, hyo]) [u [f 0] [0, 1]], see (s [r] [hyo, petitDragon, hyo]) [u [f 0] [0]],
      see (s [y] [hyo, hyo]) [u [f 0] [0, 1]],
      see (s [r] [hyo, hyo]) ([u [f 0] [0, 1], .activateSet 0 (some (.monster .mine 0))] ++ p)] =
    [some ([[], ["巨斧袭击者"], ["冰", "冰"], [], ["小龙", "仪水镜的返魂术"], [], ["彩虹鱼"], [], [], []], [[8000, 8000], [],
      [1700]]), some ([[], ["巨斧袭击者"], ["冰", "冰"], [], ["仪水镜的返魂术"], [], [], [], ["珠泪哀歌族·鲁莎卡人鱼"], []], [[8000,
      8000], [], [1700]]), none, none, none, some ([[], ["巨斧袭击者"], ["彩虹鱼"], [], ["冰", "冰", "仪水镜的返魂术"],
      ["强制脱出装置"], [], [], [], []], [[8000, 8000], [], [1700]])] := by decide +kernel

/-! ## 残局 916：星彩之龙辉巧

自己手卡有星彩之龙辉巧（自己场上 1 只「龙辉巧」怪兽或者仪式怪兽的攻击力下降 1000，对方场上 1 只表侧表示怪兽破坏），场上有查克拉（攻 2450，仪式怪兽）和龙辉巧-右枢α（攻 2000）。对方场上有恶魔召唤
（攻 2500）和哥布林突击部队（攻 2300）。

查克拉的攻击力要留着打倒哥布林突击部队，所以让龙辉巧-右枢α 的攻击力下降，把恶魔召唤破坏：150 + 1000。 -/

def puzzle916 (lp : Nat) : State :=
  State.setup
    { hand := [drytronAsterism], monsters := [special chakra.toMonster, special drytronAlphaThuban.toMonster] }
    { lp, monsters := [summonedSkull.toMonster, goblinAttackForce.toMonster] }

theorem puzzle916_line :
    (puzzle916 1150).isLethal [
      .activate 0 (some (.duo { on := [⟨.mine, true, 1⟩] } { on := [⟨.opp, true, 0⟩] })), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle916_wins : (puzzle916 1150).Wins := by win_search

theorem puzzle916_lp1151 : ¬ (puzzle916 1151).Wins := by no_win_search

/-- 星彩之龙辉巧：自己场上 1 只「龙辉巧」怪兽或者仪式怪兽的攻击力下降 1000，对方场上 1 只表侧表示怪兽破坏。别的怪兽不行，对方的里侧表示怪兽不行，战斗阶段不能发动。自己的怪兽先离开了的话，对方的怪兽不破坏。
1 回合只能发动 1 张 -/
theorem puzzle916_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot); let o := fun (i : Nat) => (⟨.opp, true, i⟩ : Spot);
    let d := fun (a b : List Spot) => some (Target.duo { on := a } { on := b }); let b := [Action.toBattle] ++ p;
    let k := drytronAsterism; let r := special chakra.toMonster; let x := special drytronAlphaThuban.toMonster;
    let s := fun (l : List Monster) => State.setup
      { hand := [k, k], monsters := l }
        { monsters := [opticlops.toMonster, hyo.toMonster .faceDown, y], spellTraps := [v] };
        let u := fun (a b : List Spot) => Action.activate 0 (d a b);
        let e := fun (t : Target) => [Action.activateSet 0 (some t)];
    [see (s [r]) ([u [f 0] [o 0]] ++ p), see (s [x]) ([u [f 0] [o 0]] ++ p), see (s [y]) [u [f 0] [o 0]],
      see (s [r]) [u [f 0] [o 1]], see (s [r]) (b ++ [u [f 0] [o 0]]),
      see (s [r]) ([u [f 0] [o 0]] ++ e (.monster .mine 0) ++ p),
      see (s [r, x]) ([u [f 0] [o 0]] ++ p ++ [u [f 1] [o 1]])] =
    [some ([["查克拉"], ["冰", "巨斧袭击者"], ["星彩之龙辉巧"], [], ["星彩之龙辉巧"], ["红色独眼巨人"]], [[8000, 8000], [1450], [800,
      1700]]), some ([["龙辉巧-右枢α"], ["冰", "巨斧袭击者"], ["星彩之龙辉巧"], [], ["星彩之龙辉巧"], ["红色独眼巨人"]], [[8000, 8000],
      [1000], [800, 1700]]), none, none, none, some ([[], ["红色独眼巨人", "冰", "巨斧袭击者"], ["星彩之龙辉巧", "查克拉"], [],
      ["星彩之龙辉巧"], ["强制脱出装置"]], [[8000, 8000], [], [1800, 800, 1700]]), none] := by decide +kernel

/-- 薰风的神官 穆斯托：自己墓地 1 只「薰风」怪兽回到卡组，场上 1 只表侧表示的效果怪兽的效果无效化，自己的怪兽也可以。
墓地选的不是「薰风」怪兽、场上选的是里侧表示怪兽或者通常怪兽都不行，1 回合只能发动 1 次。场上的怪兽先离开了的话，
墓地的怪兽照样回到卡组 -/
theorem puzzle916_musto_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.opp.monsters.map fun m => if m.muted then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => (⟨.mine, true, i⟩ : Spot); let o := fun (i : Nat) => (⟨.opp, true, i⟩ : Spot);
    let k := mustoOracleOfGusto.toMonster;
    let s := State.setup
      { monsters := [k, y], grave := [gustoCodor, hyo, gustoCodor] }
        { monsters := [cannonSoldier.toMonster, hyo.toMonster .faceDown], spellTraps := [v] };
        let u := fun (i : Nat) (b : List Spot) => Action.ignite 0 [] (some (.duo { mine := [i] } { on := b }));
    [see s ([u 0 [o 0]] ++ p), see s ([u 0 [f 0]] ++ p), see s [u 1 [o 0]], see s [u 0 [o 1]],
      see s [u 0 [f 1]], see s ([u 0 [o 0]] ++ p ++ [u 1 [o 0]]),
      see s ([u 0 [o 0], .activateSet 0 (some (.monster .opp 0))] ++ p)] =
    [some ([["薰风的神官 穆斯托", "巨斧袭击者"], ["加农炮兵", "冰"], ["冰", "薰风鹫"], [], ["薰风鹫"], []], [[8000, 8000], [1800, 1700],
      [1400, 800], [1, 0]]), some ([["薰风的神官 穆斯托", "巨斧袭击者"], ["加农炮兵", "冰"], ["冰", "薰风鹫"], [], ["薰风鹫"], []],
      [[8000, 8000], [1800, 1700], [1400, 800], [0, 0]]), none, none, none, none, some ([["薰风的神官 穆斯托", "巨斧袭击者"],
      ["冰"], ["冰", "薰风鹫"], ["强制脱出装置"], ["薰风鹫"], []], [[8000, 8000], [1800, 1700], [800], [0]])] := by decide +kernel

/-! ## 残局 917：食魂窃蛋龙、朱罗纪陨石兽

自己手卡有食魂窃蛋龙（4 星；召唤的场合，从卡组把 1 只恐龙族怪兽加入手卡或者送去墓地；以场上 1 只其他的 4 星以下的恐龙族怪兽为对象，破坏，那之后，从自己墓地把 1 只恐龙族怪兽守备表示特殊召唤），场上有朱罗纪恐兽
（攻 1700，3 星，调整）和剑角龙（攻 1900，4 星），卡组有猛犸的墓场（3 星），额外卡组有朱罗纪陨石兽（10 星；同调召唤的场合，场上的卡全部破坏，那之后可以从自己墓地把 1 只调整特殊召唤）。对方场上有宇宙女王
（攻 2900），盖放着次元幽闭（攻击怪兽除外）。

4 + 3 + 4 是 11 星，多了 1 星。食魂窃蛋龙把猛犸的墓场送去墓地，再把剑角龙破坏，换成猛犸的墓场，就能同调召唤朱罗纪陨石兽。场上全部破坏以后，朱罗纪恐兽回来直接攻击：1700。 -/

def puzzle917 (lp : Nat) : State :=
  State.setup
    { hand := [souleatingOviraptor], monsters := [jurracDino.toMonster, sabersaurus.toMonster],
      deck := [mammothGraveyard, hyo], extra := [jurracMeteor] }
    { lp, monsters := [cosmoQueen.toMonster], spellTraps := [dimensionalPrison.toSet] }

theorem puzzle917_line :
    (puzzle917 1700).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.altAt 1 (.deck 0 false))), .ignite 2 [] (some (.monster .mine 1)), .pass, .pass,
      .choose (some (.gy 0 true)), .extraSummon 0 [0, 1, 2] false, .trigger 0 none, .pass, .pass,
      .choose (some (.gy 1 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle917_wins : (puzzle917 1700).Wins := by win_search

theorem puzzle917_lp1701 : ¬ (puzzle917 1701).Wins := by no_win_search

/-- 食魂窃蛋龙：召唤成功的场合，从卡组把 1 只恐龙族怪兽加入手卡，或者送去墓地；别的种族不行。以场上 1 只其他的 4 星以下的恐龙族怪兽为对象，自己的、对方的都可以：破坏，
那之后从自己墓地把 1 只恐龙族怪兽守备表示特殊召唤，刚被破坏的也可以；攻击表示不行。这张卡自己、5 星以上的不能当对象，自己墓地没有恐龙族怪兽不能发动，1 回合 1 次 -/
theorem puzzle917_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i); let n := fun (i : Nat) => some (Target.monster .mine i);
    let g := fun (i : Nat) => [Action.choose (some (.gy i false))];
    let k := souleatingOviraptor; let r := k.toMonster; let x := megalosmasherX.toMonster;
    let w := fun (k i : Nat) => [Action.choose (some (.altAt k (.deck i false)))];
    let s := fun (l m : List Monster) (g : List Card) => State.setup
      { hand := [k], monsters := l, grave := g, deck := [sabersaurus, hyo] }
      { monsters := m, spellTraps := [v] };
      let c := fun (i : Nat) => [Action.choose (some (.gy i true))];
    [see (s [] [y] []) ([.summon 0 [], .trigger 0 none] ++ p ++ w 0 0),
      see (s [] [y] []) ([.summon 0 [], .trigger 0 none] ++ p ++ w 1 0),
      see (s [] [y] []) ([.summon 0 [], .trigger 0 none] ++ p ++ w 0 1),
      see (s [r, x] [y] [babycerasaurus]) ([.ignite 0 [] (n 1)] ++ p ++ c 1),
      see (s [r] [x] [babycerasaurus]) ([.ignite 0 [] (m 0)] ++ p ++ c 0),
      see (s [r] [x] [babycerasaurus]) ([.ignite 0 [] (m 0)] ++ p ++ g 0),
      see (s [r] [x] [babycerasaurus]) [.ignite 0 [] (n 0)],
      see (s [r] [frostosaurus.toMonster] [babycerasaurus]) [.ignite 0 [] (m 0)],
      see (s [r] [x] [hyo]) [.ignite 0 [] (m 0)],
      see (s [r] [x, x] [babycerasaurus, sabersaurus]) ([.ignite 0 [] (m 0)] ++ p ++ c 0 ++ [.ignite 0 [] (m 0)])] =
    [some ([["食魂窃蛋龙"], ["巨斧袭击者"], ["剑角龙"], [], [], [], ["冰"], []], [[8000, 8000], [1800], [1700], [1150]]),
      some ([["食魂窃蛋龙"], ["巨斧袭击者"], [], [], ["剑角龙"], [], ["冰"], []], [[8000, 8000], [1800], [1700], [1150]]),
      none, some ([["食魂窃蛋龙", "巨噬者X"], ["巨斧袭击者"], ["食魂窃蛋龙"], [], ["小角龙"], [], ["剑角龙", "冰"], []], [[8000, 8000],
      [1800, 2000], [1700], [1150]]), some ([["食魂窃蛋龙", "小角龙"], [], ["食魂窃蛋龙"], [], [], ["巨噬者X"], ["剑角龙", "冰"],
      []], [[8000, 8000], [1800, 500], [], []]), none, none, none, none, none] := by decide +kernel

/-- 朱罗纪陨石兽：用「朱罗纪」调整和调整以外的恐龙族怪兽 2 只以上同调召唤。同调召唤的场合必须发动：场上的卡全部破坏，那之后可以从自己墓地把 1 只调整特殊召唤，也可以不特殊召唤；不是调整不行。素材只有 2 只（7 星）不行 -/
theorem puzzle917_meteor_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave,
          t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let g := fun (i : Nat) => [Action.choose (some (.gy i false))];
    let k := jurracMeteor; let l := [jurracDino.toMonster, sabersaurus.toMonster, mammothGraveyard.toMonster];
    let s := fun (m : List Monster) => State.setup
      { monsters := l, spellTraps := [v], grave := [hyo], extra := [k] } { monsters := m, spellTraps := [v] };
      let e := Action.extraSummon 0 [0, 1, 2] false;
    [see (s [y]) ([e, .trigger 0 none] ++ p ++ g 1), see (s [y]) ([e, .trigger 0 none] ++ p ++ [.choose none]),
      see (s [y]) ([e, .trigger 0 none] ++ p ++ g 2), see (s [y]) [e, .pass, .toBattle],
      see (s [y]) [.extraSummon 0 [0, 1] false]] =
    [some ([["朱罗纪恐兽"], [], [], [], ["冰", "剑角龙", "猛犸的墓场", "朱罗纪陨石兽", "强制脱出装置"], ["巨斧袭击者", "强制脱出装置"], [], []],
      [[8000, 8000], [1700], []]), some ([[], [], [], [], ["冰", "朱罗纪恐兽", "剑角龙", "猛犸的墓场", "朱罗纪陨石兽", "强制脱出装置"],
      ["巨斧袭击者", "强制脱出装置"], [], []], [[8000, 8000], [], []]), none, none, none] := by decide +kernel

/-! ## 残局 918：混沌无限、战术交换膛室

自己场上有巨斧袭击者（攻 1700），盖放着混沌无限（场上的守备表示怪兽全部变成表侧攻击表示，那之后从卡组·墓地把 1 只「机皇」怪兽特殊召唤）和战术交换膛室（自己场上 1 只表侧表示怪兽破坏，
从卡组·墓地把卡名不同的 1 只「弹丸」怪兽特殊召唤）。卡组有机皇兵 神陆一型（攻 1600）和弹丸曳光龙（攻 1600）。对方场上有守备表示的圣精灵（攻 800，守 2000）和岩石巨兵（攻 1300，守 2000）。

守备力 2000 打不过，先用混沌无限让它们变成攻击表示。巨斧袭击者攻击完了，再用战术交换膛室换成弹丸曳光龙，又多 1 次攻击：900 + 300 + 1600。 -/

def puzzle918 (lp : Nat) : State :=
  State.setup
    { monsters := [axeRaider.toMonster], spellTraps := [chaosInfinity.toSet, tacticalExchanger.toSet],
      deck := [meklordArmyOfGranel, rokketTracer] }
    { lp, monsters := [mysticalElf.toMonster .defense, giantSoldierOfStone.toMonster .defense] }

theorem puzzle918_line :
    (puzzle918 2800).isLethal [.activateSet 0 none [], .pass, .pass, .choose (some (.deck 0 false)), .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .activateSet 0 (some (.monster .mine 0)) [],
      .pass, .pass, .choose (some (.deck 0 false)), .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle918_wins : (puzzle918 2800).Wins := by win_search

theorem puzzle918_lp2801 : ¬ (puzzle918 2801).Wins := by no_win_search

/-- 混沌无限：场上的守备表示怪兽全部变成表侧攻击表示，里侧表示的也是；那之后从自己的卡组·墓地把 1 只「机皇」怪兽特殊召唤，它的效果无效化。别的怪兽不行，场上没有守备表示怪兽不能发动。守备表示怪兽先离开了的话，不特殊召唤 -/
theorem puzzle918_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave,
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0,
          t.opp.monsters.map fun m => if m.pos == .attack then 1 else 0,
          t.opp.monsters.map fun m => if m.muted then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let g := fun (i : Nat) => [Action.choose (some (.gy i false))];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := chaosInfinity; let r := meklordArmyOfGranel;
    let s := fun (l m : List Monster) (d : List Card) => State.setup
      { monsters := l, spellTraps := [k.toSet], grave := [meklordArmyOfSkiel], deck := d }
        { monsters := m, spellTraps := [v] }; let u := Action.activateSet 0 none; let x := hyo.toMonster .faceDown;
        let w := meklordArmyOfSkiel.toMonster .defense;
    [see (s [w] [x] [r, hyo]) ([u] ++ p ++ c 0), see (s [w] [x] [r, hyo]) ([u] ++ p ++ g 0),
      see (s [w] [x] [r, hyo]) ([u] ++ p ++ c 1), see (s [y] [y] [r]) [u],
      see (s [] [x] [hyo]) ([u, .activateSet 0 (some (.monster .opp 0))] ++ p)] =
    [some ([["机皇兵 神空一型", "机皇兵 神陆一型"], ["冰"], [], ["强制脱出装置"], ["机皇兵 神空一型", "混沌无限"], [], ["冰"], []], [[8000,
      8000], [1400, 1600], [800], [1, 1], [1], [0]]), some ([["机皇兵 神空一型", "机皇兵 神空一型"], ["冰"], [], ["强制脱出装置"],
      ["混沌无限"], [], ["机皇兵 神陆一型", "冰"], []], [[8000, 8000], [1400, 1200], [800], [1, 1], [1], [0]]), none,
      none, some ([[], [], [], [], ["机皇兵 神空一型", "混沌无限"], ["强制脱出装置"], ["冰"], []], [[8000, 8000], [], [], [],
      [], []])] := by decide +kernel

/-- 龙之转生：自己场上 1 只龙族怪兽除外，从手卡·墓地把 1 只龙族怪兽特殊召唤。选的不是龙族怪兽不行，对象不是龙族怪兽不行，手卡·墓地没有龙族怪兽不能发动。场上的龙先离开了的话，不特殊召唤 -/
theorem puzzle918_rebirth_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let n := fun (i : Nat) => some (Target.monster .mine i);
    let g := fun (i : Nat) => [Action.choose (some (.gy i false))];
    let k := dragonsRebirth; let r := petitDragon.toMonster;
    let s := fun (h g : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [k.toSet], grave := g }
      { monsters := [y], spellTraps := [v] };
      let u := fun (i : Nat) => Action.activateSet 0 (n i);
      let i := fun (j : Nat) => [Action.choose (some (.hand j false))];
    [see (s [hyo, lusterDragon] [hunterDragon] [r, y]) ([u 0] ++ p ++ i 1),
      see (s [hyo, lusterDragon] [hunterDragon] [r, y]) ([u 0] ++ p ++ g 0),
      see (s [hyo, lusterDragon] [hunterDragon] [r, y]) ([u 0] ++ p ++ i 0), see (s [lusterDragon] [] [r, y]) [u 1],
      see (s [hyo] [hyo] [r]) [u 0],
      see (s [lusterDragon] [] [r, y]) ([u 0, .activateSet 0 (n 0)] ++ p)] =
    [some ([["巨斧袭击者", "蓝宝石龙"], ["巨斧袭击者"], ["冰"], [], ["猎龙", "龙之转生"], [], ["小龙"], []], [[8000, 8000], [1700,
      1900], [1700]]), some ([["巨斧袭击者", "猎龙"], ["巨斧袭击者"], ["冰", "蓝宝石龙"], [], ["龙之转生"], [], ["小龙"], []], [[8000,
      8000], [1700, 1700], [1700]]), none, none, none, some ([["巨斧袭击者"], ["巨斧袭击者"], ["蓝宝石龙", "小龙"], [],
      ["龙之转生"], ["强制脱出装置"], [], []], [[8000, 8000], [1700], [1700]])] := by decide +kernel

/-- 战术交换膛室：自己场上 1 只表侧表示怪兽破坏，从自己的卡组·墓地把和它卡名不同的 1 只「弹丸」怪兽特殊召唤。同名的不行，只有同名的不能发动。对象先离开了的话，不特殊召唤。1 回合只能发动 1 张 -/
theorem puzzle918_exchanger_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave,
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let n := fun (i : Nat) => some (Target.monster .mine i);
    let g := fun (i : Nat) => [Action.choose (some (.gy i false))];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := tacticalExchanger; let r := rokketTracer;
    let s := fun (l : List Monster) (d g : List Card) => State.setup
      { monsters := l, spellTraps := [k.toSet, k.toSet], deck := d, grave := g }
        { monsters := [y], spellTraps := [v] }; let u := fun (i : Nat) => Action.activateSet 0 (n i);
    [see (s [y] [r, hyo] []) ([u 0] ++ p ++ c 0), see (s [r.toMonster] [r, rokketSynchron] []) ([u 0] ++ p ++ c 1),
      see (s [r.toMonster] [r, rokketSynchron] []) ([u 0] ++ p ++ c 0), see (s [r.toMonster] [r] []) [u 0],
      see (s [y] [hyo] [r]) ([u 0] ++ p ++ g 0), see (s [y, y] [r, r] []) ([u 0] ++ p ++ c 0 ++ [u 0]),
      see (s [y] [r] []) ([u 0, .activateSet 0 (n 0)] ++ p)] =
    [some ([["弹丸曳光龙"], ["巨斧袭击者"], ["战术交换膛室"], ["强制脱出装置"], ["巨斧袭击者", "战术交换膛室"], [], ["冰"], []], [[8000, 8000],
      [1600], [1700]]), some ([["弹丸同调士"], ["巨斧袭击者"], ["战术交换膛室"], ["强制脱出装置"], ["弹丸曳光龙", "战术交换膛室"], [], ["弹丸曳光龙"],
      []], [[8000, 8000], [0], [1700]]), none, none, some ([["弹丸曳光龙"], ["巨斧袭击者"], ["战术交换膛室"], ["强制脱出装置"],
      ["巨斧袭击者", "战术交换膛室"], [], ["冰"], []], [[8000, 8000], [1600], [1700]]), none, some ([[], ["巨斧袭击者"],
      ["战术交换膛室"], [], ["战术交换膛室"], ["强制脱出装置"], ["弹丸曳光龙"], []], [[8000, 8000], [], [1700]])] := by decide +kernel

/-! ## 残局 919：仪式的准备

自己手卡有仪式的准备（从卡组把 1 只 7 星以下的仪式怪兽加入手卡，那之后可以从自己墓地把 1 张仪式魔法卡加入手卡）、圣夜龙（7 星，攻 2500）和小龙（攻 600），场上有巨斧袭击者（攻 1700），墓地有与奈落的契约
（等级合计直到和仪式召唤的暗属性怪兽相同），卡组有舞蹈战士（6 星，地属性）和查克拉（7 星，攻 2450）。对方场上有守备表示的哥布林突击部队（守 0）。

圣夜龙没有祭品召唤不出来，正好是 7 星，在手卡解放来仪式召唤查克拉。小龙打倒哥布林突击部队：1700 + 2450。 -/

def puzzle919 (lp : Nat) : State :=
  State.setup
    { hand := [preparationOfRites, seiyaryu, petitDragon], monsters := [axeRaider.toMonster],
      grave := [contractWithTheAbyss], deck := [performanceOfSword, chakra] }
    { lp, monsters := [goblinAttackForce.toMonster .defense] }

theorem puzzle919_line :
    (puzzle919 4150).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .choose (some (.gy 0 false)), .activate 3 none, .pass, .pass, .choose (some (.ritual 2 [0] [] false)),
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle919_wins : (puzzle919 4150).Wins := by win_search

theorem puzzle919_lp4151 : ¬ (puzzle919 4151).Wins := by no_win_search

/-- 仪式的准备：从卡组把 1 只 7 星以下的仪式怪兽加入手卡，那之后可以从自己墓地把 1 张仪式魔法卡加入手卡，也可以不加入；墓地没有仪式魔法卡也能发动。别的魔法卡不行，8 星的仪式怪兽不行，卡组只有 8 星的不能发动 -/
theorem puzzle919_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.opp.hand, t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let g := fun (i : Nat) => [Action.choose (some (.gy i false))];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := preparationOfRites;
    let s := fun (d g : List Card) => State.setup
      { hand := [k], deck := d, grave := g }
      { monsters := [y], spellTraps := [v] }; let u := Action.activate 0 none;
      let r := contractWithTheAbyss; let x := chakra; let w := magicianOfBlackChaos;
    [see (s [x, w, hyo] [hinotama, r]) ([u] ++ p ++ c 0 ++ g 1),
      see (s [x, w, hyo] [hinotama, r]) ([u] ++ p ++ c 0 ++ [.choose none]),
      see (s [x, w, hyo] [hinotama, r]) ([u] ++ p ++ c 0 ++ g 0), see (s [x, w, hyo] [hinotama, r]) ([u] ++ p ++ c 1),
      see (s [x, w, hyo] [hinotama]) ([u] ++ p ++ c 0), see (s [w, hyo] [r]) [u]] =
    [some ([["查克拉", "与奈落的契约"], [], ["火球", "仪式的准备"], [], ["黑混沌之魔术师", "冰"], []], [[8000, 8000], [], [1700]]),
      some ([["查克拉"], [], ["火球", "与奈落的契约", "仪式的准备"], [], ["黑混沌之魔术师", "冰"], []], [[8000, 8000], [], [1700]]),
      none, none, some ([["查克拉"], [], ["火球", "仪式的准备"], [], ["黑混沌之魔术师", "冰"], []], [[8000, 8000], [], [1700]]),
      none] := by decide +kernel

/-- 溟界的蛇睡莲：从卡组把 1 只爬虫类族怪兽送去墓地，那之后自己墓地的爬虫类族怪兽有 5 种类以上的场合，可以从自己墓地把 1 只爬虫类族怪兽特殊召唤，刚送去墓地的也可以，也可以不特殊召唤。
送去墓地的和墓地里的同名的话只算 1 种类，凑不够 5 种类。选的不是爬虫类族怪兽不行，卡组没有爬虫类族怪兽不能发动，1 回合只能发动 1 张 -/
theorem puzzle919_lily_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let g := fun (i : Nat) => [Action.choose (some (.gy i false))];
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := ogdoadicWaterLily; let g4 := [alienShocktrooper, armoredLizard, crocodile, hyo, gagagigo];
    let s := fun (d g : List Card) => State.setup
      { hand := [k, k], deck := d, grave := g } { monsters := [y], spellTraps := [v] };
      let u := Action.activate 0 none; let r := gigaGagagigo;
    [see (s [r, hyo] g4) ([u] ++ p ++ c 0 ++ g 5), see (s [r, hyo] g4) ([u] ++ p ++ c 0 ++ g 0),
      see (s [r, hyo] g4) ([u] ++ p ++ c 0 ++ [.choose none]), see (s [r, hyo] g4) ([u] ++ p ++ c 0 ++ g 3),
      see (s [gagagigo, hyo] g4) ([u] ++ p ++ c 0), see (s [r, hyo] g4) ([u] ++ p ++ c 1), see (s [hyo] g4) [u],
      see (s [r, r] [hyo]) ([u] ++ p ++ c 0 ++ [u])] =
    [some ([["歧蜥·魔蜥义豪"], ["巨斧袭击者"], ["溟界的蛇睡莲"], [], ["外星人士兵", "铠蜥蜴", "卡骆鳄鱼", "冰", "魔蜥义豪", "溟界的蛇睡莲"], [], ["冰"],
      []], [[8000, 8000], [2450], [1700]]), some ([["外星人士兵"], ["巨斧袭击者"], ["溟界的蛇睡莲"], [], ["铠蜥蜴", "卡骆鳄鱼", "冰",
      "魔蜥义豪", "歧蜥·魔蜥义豪", "溟界的蛇睡莲"], [], ["冰"], []], [[8000, 8000], [1900], [1700]]), some ([[], ["巨斧袭击者"],
      ["溟界的蛇睡莲"], [], ["外星人士兵", "铠蜥蜴", "卡骆鳄鱼", "冰", "魔蜥义豪", "歧蜥·魔蜥义豪", "溟界的蛇睡莲"], [], ["冰"], []], [[8000, 8000],
      [], [1700]]), none, some ([[], ["巨斧袭击者"], ["溟界的蛇睡莲"], [], ["外星人士兵", "铠蜥蜴", "卡骆鳄鱼", "冰", "魔蜥义豪", "魔蜥义豪",
      "溟界的蛇睡莲"], [], ["冰"], []], [[8000, 8000], [], [1700]]), none, none, none] := by decide +kernel

/-- 圣光之宣告者：取除 1 个超量素材，自己墓地 1 只怪兽加入手卡，那之后选 1 张手卡回到卡组，刚加入的也可以。魔法卡不能当对象，没有取除素材不行，这个卡名的效果 1 回合 1 次 -/
theorem puzzle919_herald_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.opp.hand, t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let a := fun (i : Nat) => some (Target.grave .mine i);
    let d := fun (i : Nat) => [Action.choose (some (.discard [i]))];
    let k :=
      { special heraldOfPureLight.toMonster .extra with xyzMats := [(petitDragon, false), (petitDragon, false)] };
      let s := State.setup
        { hand := [hyo], monsters := [k, k], grave := [opticlops, hinotama] }
        { monsters := [y], spellTraps := [v] };
        let u := Action.ignite 0 [0] (a 0);
    [see s ([u] ++ p ++ d 0), see s ([u] ++ p ++ d 1), see s [.ignite 0 [0] (a 1)], see s [.ignite 0 [] (a 0)], see s
        ([u] ++ p ++ d 0 ++ [.ignite 1 [1] (a 1)])] =
    [some ([["红色独眼巨人"], [], ["火球", "小龙"], [], ["冰"], []], [[8000, 8000], [600, 600], [1700]]), some ([["冰"], [],
      ["火球", "小龙"], [], ["红色独眼巨人"], []], [[8000, 8000], [600, 600], [1700]]), none, none, none] := by decide +kernel

/-- No.56 金鼠：取除 1 个超量素材，抽 1 张，那之后选 1 张手卡回到卡组，刚抽到的也可以。卡组没有卡不能发动，没有取除素材不行，1 回合 1 次 -/
theorem puzzle919_rat_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.opp.hand, t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let d := fun (i : Nat) => [Action.choose (some (.discard [i]))];
    let k :=
      { special number56GoldRat.toMonster .extra with xyzMats := [(petitDragon, false), (petitDragon, false)] };
      let s := fun (d : List Card) => State.setup
        { hand := [hyo], monsters := [k], deck := d } { monsters := [y], spellTraps := [v] };
        let u := Action.ignite 0 [0] none;
    [see (s [opticlops, hinotama]) ([u] ++ p ++ d 0), see (s [opticlops, hinotama]) ([u] ++ p ++ d 1), see (s []) [u],
      see (s [opticlops, hinotama]) [.ignite 0 [] none], see (s [opticlops, hinotama]) ([u] ++ p ++ d 0 ++ [u])] =
    [some ([["红色独眼巨人"], [], ["小龙"], [], ["火球", "冰"], []], [[8000, 8000], [500], [1700]]), some ([["冰"], [],
      ["小龙"], [], ["火球", "红色独眼巨人"], []], [[8000, 8000], [500], [1700]]), none, none, none] := by decide +kernel

/-! ## 残局 920：纹理转换蛙、气魄之力

自己手卡有地碎，场上有巨斧袭击者（攻 1700）、加尔瓦斯（攻 2000）和红色独眼巨人（攻 1800）。对方场上有纹理转换蛙（攻 100；自己的怪兽被选择作为攻击对象时，攻击无效，
从手卡·卡组·墓地把 1 只电子界族通常怪兽特殊召唤），盖放着气魄之力（受到的 1 次战斗伤害变成 0），卡组有比特机灵（守 2000）和数字机灵（攻 1500）。

不攻击纹理转换蛙，先用地碎把它破坏，它的效果就不能发动了。气魄之力只能挡住最大的那 1 次：1700 + 1800。 -/

def puzzle920 (lp : Nat) : State :=
  State.setup
    { hand := [smashingGround], monsters := [axeRaider.toMonster, garvas.toMonster, opticlops.toMonster] }
    { lp, monsters := [texchanger.toMonster], spellTraps := [spiritForce.toSet], deck := [bitron, digitron] }

theorem puzzle920_line :
    (puzzle920 3500).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle920_wins : (puzzle920 3500).Wins := by win_search

theorem puzzle920_lp3501 : ¬ (puzzle920 3501).Wins := by no_win_search

/-- 纹理转换蛙：自己的怪兽被选择作为攻击对象时，攻击无效，那之后从手卡·卡组·墓地把 1 只电子界族通常怪兽特殊召唤；被攻击的可以是别的怪兽，里侧表示的也可以，也可以不发动。手卡·卡组·墓地没有电子界族通常怪兽不能发动，
效果怪兽不算，1 回合 1 次 -/
theorem puzzle920_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster; let b := [Action.toBattle] ++ p;
    let k := texchanger.toMonster; let c := fun (t : Target) => [Action.choose (some t)];
    let s := fun (l : List Monster) (h d g : List Card) => State.setup
      { monsters := [y, y], spellTraps := [v] } { hand := h, monsters := l, deck := d, grave := g };
      let u := fun (i : Nat) => [Action.attack 0 (some i), .trigger 0 none] ++ p; let r := digitron;
    [see (s [k, opticlops.toMonster] [] [hyo, r] []) (b ++ u 0 ++ c (.deck 1 false)),
      see (s [k, hyo.toMonster .faceDown] [r] [] []) (b ++ u 1 ++ c (.hand 0 false)),
      see (s [k] [] [] [r]) (b ++ u 0 ++ c (.gy 0 true)),
      see (s [k] [texchanger] [hyo] []) (b ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s [k] [] [r, r] []) (b ++ u 0 ++ c (.deck 0 false) ++ [.attack 1 (some 0), .trigger 0 none]),
      see (s [k] [] [r] []) (b ++ [.attack 0 (some 0)] ++ p ++ p)] =
    [some ([["巨斧袭击者", "巨斧袭击者"], ["纹理转换蛙", "红色独眼巨人", "数字机灵"], [], [], [], [], [], ["冰"]], [[8000, 8000], [1700,
      1700], [100, 1800, 1500], [100, 1700, 0]]), some ([["巨斧袭击者", "巨斧袭击者"], ["纹理转换蛙", "冰", "数字机灵"], [], [], [],
      [], [], []], [[8000, 8000], [1700, 1700], [100, 800, 1500], [100, 1200, 0]]), some ([["巨斧袭击者", "巨斧袭击者"],
      ["纹理转换蛙", "数字机灵"], [], [], [], [], [], []], [[8000, 8000], [1700, 1700], [100, 1500], [100, 0]]), none,
      none, some ([["巨斧袭击者", "巨斧袭击者"], ["纹理转换蛙"], [], [], [], [], [], ["数字机灵"]], [[8000, 8000], [1700, 1700],
      [100], [100]])] := by decide +kernel

/-- 气魄之力：对方回合的伤害计算时，自己受到的战斗伤害变成 0，那之后可以从自己墓地把 1 只守备力 1500 以下的战士族调整加入手卡，也可以不加入；不是调整的不行，墓地没有的话只是不受伤害。自己的回合不能发动 -/
theorem puzzle920_force_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster; let b := [Action.toBattle] ++ p;
    let k := spiritForce; let c := fun (i : Nat) => [Action.choose (some (.gy i false))];
    let s := fun (l : List Monster) (g : List Card) => State.setup
      { monsters := l, spellTraps := [k.toSet, v] }
        { monsters := [hyo.toMonster], spellTraps := [k.toSet, v], grave := g };
        let u := [Action.attack 0 (some 0)] ++ p; let w := Action.activateSet 0 none; let r := tuneWarrior;
        let g1 := [axeRaider, r];
    [see (s [y] g1) (b ++ u ++ [.pass, w] ++ p ++ c 1), see (s [y] g1) (b ++ u ++ [.pass, w] ++ p ++ [.choose none]),
      see (s [y] g1) (b ++ u ++ [.pass, w] ++ p ++ c 0), see (s [y] [axeRaider]) (b ++ u ++ [.pass, w] ++ p),
      see (s [y] g1) (b ++ u ++ p), see (s [y] g1) (b ++ u ++ [w])] =
    [some ([["巨斧袭击者"], [], ["气魄之力", "强制脱出装置"], ["强制脱出装置"], [], ["调整战士"], [], ["巨斧袭击者", "气魄之力", "冰"]], [[8000,
      8000], [1700], []]), some ([["巨斧袭击者"], [], ["气魄之力", "强制脱出装置"], ["强制脱出装置"], [], [], [], ["巨斧袭击者",
      "调整战士", "气魄之力", "冰"]], [[8000, 8000], [1700], []]), none, some ([["巨斧袭击者"], [], ["气魄之力", "强制脱出装置"],
      ["强制脱出装置"], [], [], [], ["巨斧袭击者", "气魄之力", "冰"]], [[8000, 8000], [1700], []]), some ([["巨斧袭击者"], [],
      ["气魄之力", "强制脱出装置"], ["气魄之力", "强制脱出装置"], [], [], [], ["巨斧袭击者", "调整战士", "冰"]], [[8000, 7100], [1700],
      []]), none] := by decide +kernel

/-! ## 残局 921：喷气同调士

自己场上有喷气同调士（1 星，调整；作为同调素材送去墓地的场合，从卡组把 1 只「废品」怪兽加入手卡）和巨斧袭击者（攻 1700，4 星），卡组有废品剑士（攻 1800，4 星）和废品前锋（攻 900，3 星），额外卡组有喷气战士
（攻 2100；素材的调整要是喷气同调士，同调召唤成功的场合，对方场上 1 张卡回到手卡）和魔力人造人（攻 2400）。对方场上有暗魔界的战士 暗黑之剑（攻 1800），盖放着神圣防护罩 -反射镜力-。

喷气战士让神圣防护罩 -反射镜力- 回到手卡，喷气同调士把废品剑士加入手卡，再通常召唤：300 + 1800。魔力人造人的攻击力更高，但是对付不了神圣防护罩 -反射镜力-。 -/

def puzzle921 (lp : Nat) : State :=
  State.setup
    { monsters := [jetSynchron.toMonster, axeRaider.toMonster], deck := [junkBlader, junkForward],
      extra := [jetWarrior, magicalAndroid] }
    { lp, monsters := [darkBlade.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle921_line :
    (puzzle921 2100).isLethal [.extraSummon 0 [0, 1] false (.emz false), .trigger 0 none,
      .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle921_wins : (puzzle921 2100).Wins := by win_search

theorem puzzle921_lp2101 : ¬ (puzzle921 2101).Wins := by no_win_search

/-- 喷气同调士：作为同调素材送去墓地的场合，可以从卡组把 1 只「废品」怪兽加入手卡；选的不是「废品」怪兽不行，卡组没有「废品」怪兽不能发动，作为连接素材不行。在墓地的场合，把 1 张手卡送去墓地可以特殊召唤，没有手卡不行；
这样特殊召唤的从场上离开就除外。两个效果 1 回合只能有 1 次使用其中任意 1 个：前一个没有发动的话，后一个还能用 -/
theorem puzzle921_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p; let e := Action.extraSummon 0 [0, 1] false .main;
    let k := jetSynchron; let r := k.toMonster;
    let s := fun (h g d : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, grave := g, deck := d, extra := [magicalAndroid, lANphorhynchus] }
        { monsters := [y], spellTraps := [v] };
    let u := fun (i : Nat) => [Action.rise true i none [0]] ++ p; let d := [junkForward, hyo];
    [see (s [] [] d [r, y]) ([e] ++ t 0 ++ c 0), see (s [] [] d [r, y]) ([e] ++ t 0 ++ c 1),
      see (s [] [] [hyo] [r, y]) [e, .trigger 0 none],
      see (s [] [] d [r, y]) [.extraSummon 1 [0, 1] false (.emz false), .trigger 0 none],
      see (s [hyo] [k] d [y]) (u 0), see (s [] [k] d [y]) [.rise true 0 none [0]],
      see (s [hyo] [k] d [y]) (u 0 ++ [.extraSummon 0 [0, 1] false .main, .trigger 0 none]),
      see (s [hyo] [k] d [y]) (u 0 ++ [e] ++ p),
      see (s [hyo] [] d [r, y]) ([e] ++ t 0 ++ c 0 ++ u 0), see (s [hyo] [] d [r, y]) ([e, .pass] ++ p ++ u 0)] =
    [some ([["魔力人造人"], ["巨斧袭击者"], ["废品前锋"], [], ["喷气同调士", "巨斧袭击者"], [], ["冰"], [], [], []], [[8000, 8000],
      [2400], [1700]]), none, none, none, some ([["巨斧袭击者", "喷气同调士"], ["巨斧袭击者"], [], [], ["冰"], [], ["废品前锋",
      "冰"], [], [], []], [[8000, 8000], [1700, 500], [1700]]), none, none, some ([["魔力人造人"], ["巨斧袭击者"], [], [],
      ["冰", "巨斧袭击者"], [], ["废品前锋", "冰"], [], ["喷气同调士"], []], [[8000, 8000], [2400], [1700]]), none,
      some ([["魔力人造人", "喷气同调士"], ["巨斧袭击者"], [], [], ["巨斧袭击者", "冰"], [], ["废品前锋", "冰"], [], [], []], [[8000,
      8000], [2400, 500], [1700]])] := by decide +kernel

/-- 念力控轮人：自己场上有别的 3 星怪兽的话，可以从手卡守备表示特殊召唤，1 回合 1 次；攻击表示不行，场上只有 4 星怪兽、只有同名怪兽都不行。作为同调怪兽的同调素材送去墓地的场合，
可以把攻击力比那只同调怪兽低的 1 只怪兽破坏；攻击力更高的怪兽、那只同调怪兽自己都不行，作为连接素材不行。同调怪兽先离开了的话照样破坏 -/
theorem puzzle921_wheeleder_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i); let n := fun (i : Nat) => some (Target.monster .mine i);
    let e := Action.extraSummon 0 [0, 1] false .main;
    let k := psychicWheeleder; let r := k.toMonster; let z := hyo.toMonster;
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, extra := [scrapArchfiend, lANphorhynchus] }
        { monsters := [y, cosmoQueen.toMonster], spellTraps := [v] };
    let u := [Action.proc 0 true []];
    [see (s [k] [z]) (u ++ p), see (s [k] [z]) [.proc 0 false []], see (s [k] [y]) u, see (s [k] [r]) u,
      see (s [k, k] [z]) (u ++ p ++ u), see (s [] [r, y]) ([e, .trigger 0 (m 0)] ++ p),
      see (s [] [r, y]) [e, .trigger 0 (m 1)], see (s [] [r, y]) [e, .trigger 0 (n 0)],
      see (s [] [r, y]) ([e, .trigger 0 (m 0), .activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s [] [r, y]) [.extraSummon 1 [0, 1] false (.emz false), .trigger 0 (m 0)]] =
    [some ([["冰", "念力控轮人"], ["巨斧袭击者", "宇宙女王"], [], [], [], []], [[8000, 8000], [800, 600], [1700, 2900], [1,
      0]]), none, none, none, none, some ([["废铁死亡恶魔"], ["宇宙女王"], [], [], ["念力控轮人", "巨斧袭击者"], ["巨斧袭击者"]], [[8000,
      8000], [2700], [2900], [1]]), none, none, some ([[], ["宇宙女王"], [], [], ["念力控轮人", "巨斧袭击者"], ["强制脱出装置",
      "巨斧袭击者"]], [[8000, 8000], [], [2900], []]), none] := by decide +kernel

/-! ## 残局 922：念力控轮人、恶狂战士、心理咨询师 莉莉

自己手卡有念力控轮人（3 星，调整；自己场上有别的 3 星怪兽的话可以从手卡守备表示特殊召唤，作为同调素材送去墓地的场合，把攻击力比那只同调怪兽低的 1 只怪兽破坏）和心理咨询师 莉莉（攻 400，3 星，调整；
作为同调素材送去墓地的场合，支付 500 基本分，那只同调怪兽的攻击力上升 1000），场上有恶狂战士（攻 1000，4 星；作为同调素材送去墓地的场合，自己受到 2000 伤害，那只同调怪兽的攻击力上升 2000），
额外卡组有废铁死亡恶魔（攻 2700，7 星）。对方场上有冰霜腕龙（攻 2600）。

先通常召唤心理咨询师 莉莉，念力控轮人就可以特殊召唤，再用念力控轮人和恶狂战士同调召唤，冰霜腕龙被破坏：4700 + 400。用心理咨询师 莉莉作素材的话，废铁死亡恶魔的攻击力更高，但是冰霜腕龙还在：3100。 -/

def puzzle922 (lp : Nat) : State :=
  State.setup
    { hand := [psychicWheeleder, counselorLily], monsters := [viceBerserker.toMonster], extra := [scrapArchfiend] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle922_line :
    (puzzle922 5100).isLethal [.summon 1 [], .pass, .pass, .proc 0 true [], .pass, .pass,
      .extraSummon 0 [0, 2] false (.emz false), .trigger 0 none, .trigger 0 (some (.monster .opp 0)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle922_wins : (puzzle922 5100).Wins := by win_search

theorem puzzle922_lp5101 : ¬ (puzzle922 5101).Wins := by no_win_search

/-- 恶狂战士：作为同调素材送去墓地的场合一定要发动，召唤的玩家受到 2000 伤害，那只同调怪兽的攻击力到回合结束上升 2000；基本分只剩 2000 的话自己就输了。同调怪兽先离开了的话照样受到伤害。作为连接素材不行 -/
theorem puzzle922_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let e := Action.extraSummon 0 [0, 1] false .main; let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let k := viceBerserker.toMonster; let w := darkResonator.toMonster;
    let s := fun (n : Nat) => State.setup
      { lp := n, monsters := [w, k], extra := [scrapArchfiend, lANphorhynchus] }
        { monsters := [y], spellTraps := [v] };
    [see (s 8000) ([e] ++ t 0), see (s 8000) [e, .pass], see (s 2000) ([e] ++ t 0),
      see (s 8000) ([e, .trigger 0 none, .activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s 8000) [.extraSummon 1 [0, 1] false (.emz false), .trigger 0 none]] =
    [some ([["废铁死亡恶魔"], ["巨斧袭击者"], ["暗黑共鸣者", "恶狂战士"], []], [[6000, 8000], [4700], [1700]]), none,
      some ([["废铁死亡恶魔"], ["巨斧袭击者"], ["暗黑共鸣者", "恶狂战士"], []], [[0, 8000], [4700], [1700]]), some ([[], ["巨斧袭击者"],
      ["暗黑共鸣者", "恶狂战士"], ["强制脱出装置"]], [[6000, 8000], [], [1700]]), none] := by decide +kernel

/-- 心理咨询师 莉莉：作为同调素材送去墓地的场合，可以支付 500 基本分，那只同调怪兽的攻击力到回合结束上升 1000；也可以不发动，基本分不够不能发动，作为连接素材不行。同调怪兽先离开了的话基本分照样支付了 -/
theorem puzzle922_lily_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let e := Action.extraSummon 0 [0, 1] false .main; let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let k := counselorLily.toMonster;
    let s := fun (n : Nat) => State.setup
      { lp := n, monsters := [k, y], extra := [scrapArchfiend, lANphorhynchus] }
        { monsters := [y], spellTraps := [v] };
    [see (s 8000) ([e] ++ t 0), see (s 400) [e, .trigger 0 none], see (s 400) ([e] ++ p),
      see (s 8000) ([e, .pass] ++ p),
      see (s 8000) ([e, .trigger 0 none, .activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s 8000) [.extraSummon 1 [0, 1] false (.emz false), .trigger 0 none]] =
    [some ([["废铁死亡恶魔"], ["巨斧袭击者"], ["心理咨询师 莉莉", "巨斧袭击者"], []], [[7500, 8000], [3700], [1700]]), none,
      some ([["废铁死亡恶魔"], ["巨斧袭击者"], ["心理咨询师 莉莉", "巨斧袭击者"], []], [[400, 8000], [2700], [1700]]),
      some ([["废铁死亡恶魔"], ["巨斧袭击者"], ["心理咨询师 莉莉", "巨斧袭击者"], []], [[8000, 8000], [2700], [1700]]), some ([[],
      ["巨斧袭击者"], ["心理咨询师 莉莉", "巨斧袭击者"], ["强制脱出装置"]], [[7500, 8000], [], [1700]]), none] := by decide +kernel

/-! ## 残局 923：魔法猫

自己场上有从额外卡组特殊召唤的科技属 超图书馆员（攻 2400；同调召唤成功的场合抽 1 张）、废品同调士（3 星，调整）和魔法猫（2 星；作为魔法师族怪兽的同调素材送去墓地的场合，自己墓地 1 张魔法卡放回卡组最上面），
墓地有昼夜的大火灾（800 伤害）和地碎，卡组有冰，额外卡组有魔力人造人（攻 2400，念动力族）和另一只科技属 超图书馆员（魔法师族）。对方场上有暗魔界的战士 暗黑之剑（攻 1800）。

同调召唤另一只科技属 超图书馆员，魔法猫把地碎放回卡组最上面，场上原来的那只马上把它抽上来：2400 + 2400。放回昼夜的大火灾的话只有 3800。 -/

def puzzle923 (lp : Nat) : State :=
  State.setup
    { monsters := [special tGHyperLibrarian.toMonster .extra, junkSynchron.toMonster, magicat.toMonster],
      grave := [ookazi, smashingGround], deck := [hyo], extra := [magicalAndroid, tGHyperLibrarian] }
    { lp, monsters := [darkBlade.toMonster] }

theorem puzzle923_line :
    (puzzle923 4800).isLethal [.extraSummon 1 [1, 2] false, .trigger 0 none, .trigger 0 (some (.graves [1] [])),
      .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle923_wins : (puzzle923 4800).Wins := by win_search

theorem puzzle923_lp4801 : ¬ (puzzle923 4801).Wins := by no_win_search

/-- 魔法猫：作为魔法师族怪兽的同调素材送去墓地的场合，可以把自己墓地 1 张魔法卡放回卡组最上面（之后抽卡抽到的就是它）；怪兽卡不行。魔法犬：同样的场合，可以把自己墓地 1 张场地魔法卡加入手卡；别的魔法卡不行。
同调召唤的不是魔法师族怪兽的话，两只都不能发动 -/
theorem puzzle923_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := magicat.toMonster; let o := magidog.toMonster;
    let s := fun (m : List Monster) => State.setup
      { monsters := m, grave := [potOfGreed, umi, hyo], deck := [bitron, digitron],
        extra := [tGHyperLibrarian, magicalAndroid] } { monsters := [y], spellTraps := [v] };
    let a := [junkSynchron.toMonster, k]; let b := [copyPlant.toMonster, o];
    let u := fun (i : Nat) => Action.extraSummon i [0, 1] false .main;
    let t := fun (i : Nat) => Action.trigger 0 (some (.graves [i] []));
    let q := fun (i : Nat) => Action.trigger 0 (some (.grave .mine i));
    [see (s a) ([u 0, t 0] ++ p), see (s a) ([u 0, t 1] ++ p), see (s a) [u 0, t 2], see (s a) [u 1, t 0],
      see (s b) ([u 0, q 1] ++ p), see (s b) [u 0, q 0], see (s b) [u 1, q 1]] =
    [some ([["科技属 超图书馆员"], ["巨斧袭击者"], [], [], ["海", "冰", "废品同调士", "魔法猫"], [], ["强欲之壶", "比特机灵", "数字机灵"], []],
      [[8000, 8000], [2400], [1700]]), some ([["科技属 超图书馆员"], ["巨斧袭击者"], [], [], ["强欲之壶", "冰", "废品同调士", "魔法猫"],
      [], ["海", "比特机灵", "数字机灵"], []], [[8000, 8000], [2400], [1700]]), none, none, some ([["科技属 超图书馆员"],
      ["巨斧袭击者"], ["海"], [], ["强欲之壶", "冰", "复制植物", "魔法犬"], [], ["比特机灵", "数字机灵"], []], [[8000, 8000], [2400],
      [1700]]), none, none] := by decide +kernel

/-- 死灵同调士：自己场上 1 只别的表侧表示怪兽的等级到回合结束上升 2，选自己、选对方的怪兽都不行，1 回合 1 次。作为风属性同调怪兽的同调素材送去墓地的场合，可以从卡组把 1 只植物族·1 星怪兽特殊召唤；别的怪兽不行，
同调怪兽是地属性不行。两个效果可以在同一回合使用 -/
theorem puzzle923_necro_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.me.monsters.map (·.level)]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none, .pass] ++ p;
    let n := fun (i : Nat) => some (Target.monster .mine i); let m := fun (i : Nat) => some (Target.monster .opp i);
    let k := necroSynchron.toMonster;
    let s := State.setup
      { monsters := [k, y, y], deck := [copyPlant, hyo],
        extra := [stardustAssaultWarrior, gaiaKnightTheForceOfEarth, stardustDragon] }
      { monsters := [y], spellTraps := [v] };
    let u := fun (i : Nat) => Action.extraSummon i [0, 1] false .main;
    let g := fun (i : Nat) => [Action.ignite 0 [] (n i)] ++ p;
    [see s ([u 0] ++ t 0 ++ c 0), see s
        ([u 0] ++ t 0 ++ c 1), see s [u 1, .trigger 0 none], see s (g 1 ++ [u 2, .trigger 0 none]
          ++ p ++ c 0), see s (g 1 ++ [u 0]), see s [.ignite 0 [] (n 0)],
      see s [.ignite 0 [] (m 0)], see s (g 1 ++ g 2)] =
    [some ([["巨斧袭击者", "星尘强袭战士", "复制植物"], ["巨斧袭击者"], ["死灵同调士", "巨斧袭击者"], [], ["冰"], []], [[8000, 8000], [1700,
      2100, 0], [1700], [4, 6, 1]]), none, none, some ([["巨斧袭击者", "星尘龙", "复制植物"], ["巨斧袭击者"], ["死灵同调士", "巨斧袭击者"],
      [], ["冰"], []], [[8000, 8000], [1700, 2500, 0], [1700], [4, 8, 1]]), none, none, none, none] := by decide +kernel

/-- 转生炎兽 炽热猛狮（密码 41463181）的替身：用转生炎兽 捻角山羊连接召唤的连接 3 的炎属性怪兽。

导入不了（对方魔法与陷阱区的卡回到卡组），这里只写卡名、数值、连接标记和素材。用到它的局面里对方的魔法与陷阱区没有卡，
它的效果都不会发动。 -/
def salamangreatHeatleo : Card :=
  { name := "转生炎兽 炽热猛狮",
    kind := .monster { level := 0, atk := 2300, dfn := 0, race := .cyberse, attr := .fire,
                       extra := some (.link [.bottomLeft, .bottomRight, .top] 2 true
                                       { attrs := [.fire], only := some .effect }) },
    series := ["Salamangreat"] }

/-! ## 残局 924：交换祭司

自己场上有交换祭司（攻 500；作为连接素材送去墓地的场合，那只连接怪兽的攻击力下降 500，那之后抽 1 张）和冰（攻 800），卡组有昼夜的大火灾（800 伤害），额外卡组有LAN喙嘴龙（攻 1200）。对方场上有小龙
（攻 600）。

先连接召唤的话，LAN喙嘴龙的攻击力只剩 700，连同昼夜的大火灾一共 900。让 2 只怪兽先攻击，到主要阶段 2 再连接召唤来抽卡：200 + 500 + 800。 -/

def puzzle924 (lp : Nat) : State :=
  State.setup
    { monsters := [swapCleric.toMonster, hyo.toMonster], deck := [ookazi], extra := [lANphorhynchus] }
    { lp, monsters := [petitDragon.toMonster] }

theorem puzzle924_line :
    (puzzle924 1500).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .toMain2, .extraSummon 0 [0, 1] false (.emz false),
      .trigger 0 none, .pass, .pass, .activate 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle924_wins : (puzzle924 1500).Wins := by win_search

theorem puzzle924_lp1501 : ¬ (puzzle924 1501).Wins := by no_win_search

/-- 交换祭司：作为连接素材送去墓地的场合可以发动，那只连接怪兽的攻击力下降 500，那之后自己抽 1 张；也可以不发动，卡组没有卡不能发动。连接怪兽先离开了的话照样抽卡。1 回合 1 次：第一次没有发动的话，第二只还能发动 -/
theorem puzzle924_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let l := Action.extraSummon 0 [0, 1] false (.emz false); let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let k := swapCleric.toMonster;
    let s := fun (d : List Card) => State.setup
      { monsters := [k, darkResonator.toMonster, k, y], deck := d,
        extra := [lANphorhynchus, lANphorhynchus, allyOfJusticeCatastor] } { monsters := [y], spellTraps := [v] };
    let d := [hyo, bitron];
    [see (s d) ([l] ++ t 0), see (s []) [l, .trigger 0 none],
      see (s d) ([l, .trigger 0 none, .activateSet 0 (some (.monster .mine 2))] ++ p), see (s d) ([l, .pass] ++ p),
      see (s d) ([l] ++ t 0 ++ [.extraSummon 0 [0, 2] false (.emz false), .trigger 0 none]),
      see (s d) ([l, .pass] ++ p ++ [.extraSummon 0 [0, 2] false (.emz false)] ++ t 0)] =
    [some ([["交换祭司", "巨斧袭击者", "LAN喙嘴龙"], ["巨斧袭击者"], ["冰"], [], ["交换祭司", "暗黑共鸣者"], [], ["比特机灵"], []], [[8000,
      8000], [500, 1700, 700], [1700]]), none, some ([["交换祭司", "巨斧袭击者"], ["巨斧袭击者"], ["冰"], [], ["交换祭司",
      "暗黑共鸣者"], ["强制脱出装置"], ["比特机灵"], []], [[8000, 8000], [500, 1700], [1700]]), some ([["交换祭司", "巨斧袭击者",
      "LAN喙嘴龙"], ["巨斧袭击者"], [], [], ["交换祭司", "暗黑共鸣者"], [], ["冰", "比特机灵"], []], [[8000, 8000], [500, 1700, 1200],
      [1700]]), none, some ([["巨斧袭击者", "LAN喙嘴龙"], ["巨斧袭击者"], ["冰"], [], ["交换祭司", "暗黑共鸣者", "交换祭司", "LAN喙嘴龙"], [],
      ["比特机灵"], []], [[8000, 8000], [1700, 700], [1700]])] := by decide +kernel

/-- 郁郁妖@火灵天星：作为电子界族连接怪兽的连接素材送去墓地的场合，可以把自己墓地 1 张「“艾”」魔法·陷阱卡加入手卡；别的魔法卡、「@火灵天星」怪兽不行，连接怪兽不是电子界族不行。召唤·特殊召唤的场合，
可以把自己墓地 1 只「@火灵天星」怪兽加入手卡，同名怪兽也可以；魔法卡不行 -/
theorem puzzle924_doyon_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let l := Action.extraSummon 0 [0, 1] false (.emz false);
    let k := doyonIgnister; let r := k.toMonster;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, grave := g, extra := [lANphorhynchus, weeWitchsApprentice] }
        { monsters := [y], spellTraps := [v] };
    let t := fun (i : Nat) => Action.trigger 0 (some (.grave .mine i)); let o := opticlops.toMonster;
    let g := [aILoveFusion, potOfGreed, pikariIgnister, k];
    [see (s [] g [r, o]) ([l, t 0] ++ p), see (s [] g [r, o]) [l, t 1], see (s [] g [r, o]) [l, t 2],
      see (s [] g [r, o]) [.extraSummon 1 [0, 1] false (.emz false), t 0],
      see (s [k] g []) ([.summon 0 [], t 2] ++ p), see (s [k] g []) ([.summon 0 [], t 3] ++ p),
      see (s [k] g []) [.summon 0 [], t 0],
      see (s [monsterReborn] g []) ([.activate 0 (some (.grave .mine 3))] ++ p ++ [t 2] ++ p)] =
    [some ([["LAN喙嘴龙"], ["巨斧袭击者"], ["“艾”慕融合"], [], ["强欲之壶", "闪闪妖@火灵天星", "郁郁妖@火灵天星", "郁郁妖@火灵天星", "红色独眼巨人"], []],
      [[8000, 8000], [1200], [1700]]), none, none, none, some ([["郁郁妖@火灵天星"], ["巨斧袭击者"], ["闪闪妖@火灵天星"], [],
      ["“艾”慕融合", "强欲之壶", "郁郁妖@火灵天星"], []], [[8000, 8000], [400], [1700]]), some ([["郁郁妖@火灵天星"], ["巨斧袭击者"],
      ["郁郁妖@火灵天星"], [], ["“艾”慕融合", "强欲之壶", "闪闪妖@火灵天星"], []], [[8000, 8000], [400], [1700]]), none,
      some ([["郁郁妖@火灵天星"], ["巨斧袭击者"], ["闪闪妖@火灵天星"], [], ["“艾”慕融合", "强欲之壶", "死者苏生"], []], [[8000, 8000], [400],
      [1700]])] := by decide +kernel

/-- 转生炎兽 捻角山羊：作为连接 3 以上的炎属性连接怪兽的连接素材送去墓地的场合，可以从卡组把 1 只电子界族·炎属性怪兽特殊召唤；别的怪兽不行，连接怪兽只有连接 2 不行。召唤的场合，
可以从卡组把 1 张「转生炎兽」魔法·陷阱卡加入手卡；怪兽不行。发动了其中一个的回合，自己不是炎属性怪兽不能特殊召唤；都没有发动的话可以 -/
theorem puzzle924_markhor_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let y := axeRaider.toMonster; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let t := fun (i : Nat) => [Action.trigger i none] ++ p;
    let k := salamangreatMarkhor; let r := k.toMonster; let w := special duelittleChimera.toMonster .extra;
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [bravedrive, hyo, fusionOfFire],
        extra := [salamangreatHeatleo, missusRadiant, duelittleChimera] } { monsters := [y] };
    let l := Action.extraSummon 0 [0, 1] false (.emz false);
    let a := fun (b : Bool) => [Action.choose (some (.deck 2 b))];
    [see (s [] [r, w]) ([l] ++ t 0 ++ c 0), see (s [] [r, w]) ([l] ++ t 0 ++ c 1),
      see (s [] [r, bravedrive.toMonster]) [.extraSummon 2 [0, 1] false (.emz false), .trigger 0 none],
      see (s [] [r, w, y, y]) ([l] ++ t 0 ++ c 0 ++ [.extraSummon 0 [0, 1] false (.col 0)]),
      see (s [] [r, w, y, y]) ([l, .pass] ++ p ++ [.extraSummon 0 [0, 1] false (.col 0)]),
      see (s [k] []) ([.summon 0 []] ++ t 0 ++ a false), see (s [k] []) ([.summon 0 []] ++ t 0 ++ c 0),
      see (s [k] [y, y]) ([.summon 0 []] ++ t 0 ++ a false ++ [.extraSummon 1 [0, 1] false (.emz false)]),
      see (s [k] [y, y]) ([.summon 0 []] ++ [.pass] ++ p ++ [.extraSummon 1 [0, 1] false (.emz false)])] =
    [some ([["转生炎兽 炽热猛狮", "驱动勇士"], ["巨斧袭击者"], [], [], ["转生炎兽 捻角山羊", "小懒奇美拉"], [], ["冰", "炽焰融合"], []], [[8000,
      8000], [2300, 1500], [1700]]), none, none, none, some ([["转生炎兽 炽热猛狮", "金毛妇"], ["巨斧袭击者"], [], [],
      ["转生炎兽 捻角山羊", "小懒奇美拉", "巨斧袭击者", "巨斧袭击者"], [], ["驱动勇士", "冰", "炽焰融合"], []], [[8000, 8000], [2300, 1900],
      [2200]]), some ([["转生炎兽 捻角山羊"], ["巨斧袭击者"], ["炽焰融合"], [], [], [], ["驱动勇士", "冰"], []], [[8000, 8000], [300],
      [1700]]), none, none, some ([["转生炎兽 捻角山羊", "金毛妇"], ["巨斧袭击者"], [], [], ["巨斧袭击者", "巨斧袭击者"], [], ["驱动勇士",
      "冰", "炽焰融合"], []], [[8000, 8000], [300, 1900], [2200]])] := by decide +kernel

/-- 淘气仙星融合（密码 88693151）的替身：淘气仙星·胡蒂把它从卡组加入手卡。

导入不了（「淘气仙星」融合怪兽的融合召唤，墓地的回收），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def trickstarFusion : Card :=
  { name := "淘气仙星融合", kind := .spell .normal .nothing, series := ["Trickstar", "Fusion"],
    ifControl := [{ count := 99 }] }

/-- 刚鬼 酋长食人魔（密码 7382007）的替身：用刚鬼 双人夹击猪连接召唤的「刚鬼」怪兽。

导入不了（从手卡把等级不同的「刚鬼」怪兽任意数量特殊召唤），这里只写卡名、数值、连接标记和素材。用到它的局面里
「刚鬼」怪兽不会从卡组加入手卡，额外卡组也没有「刚鬼」融合怪兽，它的效果都不会发动。 -/
def goukiSheikOgre : Card :=
  { name := "刚鬼 酋长食人魔",
    kind := .monster { level := 0, atk := 1900, dfn := 0, race := .warrior, attr := .earth,
                       extra := some (.link [.bottomLeft, .bottomRight] 2 false { series := some "Gouki" }) },
    series := ["Gouki"] }

/-! ## 残局 925：刚鬼 双人夹击猪

自己场上有 2 只刚鬼 双人夹击猪（攻 1700；作为「刚鬼」连接怪兽的连接素材送去墓地的场合，那只连接怪兽的攻击力上升 1000）和刚鬼 铁爪手（攻 1000），额外卡组有刚鬼 酋长食人魔（攻 1900，素材是 2 只「刚鬼」怪兽）。
对方场上有冰霜腕龙（攻 2600）。

用 2 只刚鬼 双人夹击猪连接召唤，刚鬼 酋长食人魔的攻击力是 3900：1300 + 1000。留着 1 只攻击的话只有 300 + 1700。 -/

def puzzle925 (lp : Nat) : State :=
  State.setup
    { monsters := [goukiTagpartner.toMonster, goukiTagpartner.toMonster, goukiIronClaw.toMonster],
      extra := [goukiSheikOgre] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle925_line :
    (puzzle925 2300).isLethal [.extraSummon 0 [0, 1] false (.emz false), .trigger 0 none, .trigger 0 none,
      .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle925_wins : (puzzle925 2300).Wins := by win_search

theorem puzzle925_lp2301 : ¬ (puzzle925 2301).Wins := by no_win_search

/-- 淘气仙星·胡蒂：自己场上有「淘气仙星」融合·连接怪兽的话，可以从手卡特殊召唤，1 回合 1 次；只有主卡组的「淘气仙星」怪兽、没有怪兽都不行。作为「淘气仙星」连接怪兽的连接素材送去墓地的场合，
可以从卡组把 1 张「淘气仙星融合」加入手卡；别的卡不行，别的连接怪兽的素材不行，2 只同时作为素材也只能发动 1 次。可以和淘气仙星·菲沃斯、淘气仙星·蒂瓦丽迪丝的效果组成一个连锁 -/
theorem puzzle925_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let l := Action.extraSummon 0 [0, 1] false (.emz false);
    let k := trickstarHoody; let r := k.toMonster; let w := special trickstarDivaridis.toMonster .extra;
    let s := fun (h : List Card) (m : List Monster) (d : List Card) => State.setup
      { hand := h, monsters := m, deck := d, extra := [trickstarDivaridis, lANphorhynchus] }
        { monsters := [y], spellTraps := [v] };
    let u := [Action.rise false 0 none []]; let d := [hyo, trickstarFusion]; let x := trickstarNightshade.toMonster;
    let t := fun (i : Nat) => [Action.trigger i none, .pass, .pass] ++ p; let q := Action.trigger 0 none;
    [see (s [k] [w] []) (u ++ p), see (s [k] [trickstarCorobane.toMonster] []) u, see (s [k] [] []) u,
      see (s [k, k] [w] []) (u ++ p ++ u), see (s [] [r, x] d) ([l] ++ t 0 ++ c 1),
      see (s [] [r, x] d) ([l] ++ t 0 ++ c 0), see (s [] [r, x] d) ([l, q, q, q] ++ p ++ c 1),
      see (s [] [r, y] d) [.extraSummon 1 [0, 1] false (.emz false), .trigger 0 none],
      see (s [] [r, r] d) [l, q, q]] =
    [some ([["淘气仙星·蒂瓦丽迪丝", "淘气仙星·胡蒂"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [1800, 600], [1700]]),
      none, none, none, some ([["淘气仙星·蒂瓦丽迪丝"], ["巨斧袭击者"], ["淘气仙星融合"], [], ["淘气仙星·胡蒂", "淘气仙星·菲沃斯"], [], ["冰"],
      []], [[8000, 8000], [1800], [1700]]), none, some ([["淘气仙星·蒂瓦丽迪丝", "淘气仙星·菲沃斯"], ["巨斧袭击者"], ["淘气仙星融合"], [],
      ["淘气仙星·胡蒂"], [], ["冰"], []], [[8000, 7800], [1800, 100], [1700]]), none, none] := by decide +kernel

/-- 淘气仙星·菲沃斯：作为「淘气仙星」连接怪兽的连接素材送去墓地的场合，可以从墓地特殊召唤，也可以不发动；这样特殊召唤的从场上离开就除外。别的连接怪兽的素材不行 -/
theorem puzzle925_nightshade_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let l := Action.extraSummon 0 [0, 1] false (.emz false);
    let k := trickstarNightshade.toMonster;
    let s := fun (m : List Monster) => State.setup
      { monsters := m, extra := [trickstarDivaridis, lANphorhynchus, lANphorhynchus] }
        { monsters := [y], spellTraps := [v] };
    let t := fun (i : Nat) => [Action.trigger i none, .pass, .pass] ++ p; let a := [k, trickstarHoody.toMonster];
    [see (s a) ([l] ++ t 0), see (s [k, y]) [.extraSummon 1 [0, 1] false (.emz false), .trigger 0 none],
      see (s a) ([l, .pass, .pass, .pass] ++ p),
      see (s a) ([l] ++ t 0 ++ [.extraSummon 0 [0, 1] false (.emz false)] ++ p)] =
    [some ([["淘气仙星·蒂瓦丽迪丝", "淘气仙星·菲沃斯"], ["巨斧袭击者"], ["淘气仙星·胡蒂"], [], [], []], [[8000, 8000], [1800, 100], [1700],
      [1, 1]]), none, some ([["淘气仙星·蒂瓦丽迪丝"], ["巨斧袭击者"], ["淘气仙星·菲沃斯", "淘气仙星·胡蒂"], [], [], []], [[8000, 8000],
      [1800], [1700], [1]]), some ([["LAN喙嘴龙"], ["巨斧袭击者"], ["淘气仙星·胡蒂", "淘气仙星·蒂瓦丽迪丝"], [], ["淘气仙星·菲沃斯"], []],
      [[8000, 8000], [1200], [1700], [1]])] := by decide +kernel

/-- 刚鬼 双人夹击猪：作为「刚鬼」连接怪兽的连接素材送去墓地的场合，那只连接怪兽的攻击力到回合结束可以上升 1000；没有 1 回合 1 次的限制，2 只一起作为素材就上升 2000。别的连接怪兽的素材不行。把墓地的这张卡除外，
可以让自己墓地 1 张「刚鬼」魔法卡回到卡组；怪兽、别的魔法卡都不行，这张卡送去墓地的回合不行 -/
theorem puzzle925_gouki_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let l := Action.extraSummon 0 [0, 1] false (.emz false);
    let t := fun (i : Nat) => [Action.trigger i none, .pass] ++ p;
    let k := goukiTagpartner; let r := k.toMonster;
    let s := fun (m : List Monster) (g : List Card) => State.setup
      { monsters := m, grave := g, extra := [goukiSheikOgre, lANphorhynchus] } { monsters := [y], spellTraps := [v] };
    let q := fun (a b : Nat) => [Action.activateGrave a (some (.graves [b] []))];
    let g := [k, goukiReMatch, goukiSuprex, potOfGreed]; let w := Action.trigger 0 none;
    [see (s [r, r] []) ([l] ++ t 0), see (s [r, r] []) ([l, w, w] ++ p),
      see (s [r, y] []) [.extraSummon 1 [0, 1] false (.emz false), .trigger 0 none], see (s [] g) (q 0 0 ++ p),
      see (s [] g) (q 0 1), see (s [] g) (q 0 2),
      see (s [r, r] [goukiReMatch]) ([l] ++ t 0 ++ q 1 0)] =
    [some ([["刚鬼 酋长食人魔"], ["巨斧袭击者"], ["刚鬼 双人夹击猪", "刚鬼 双人夹击猪"], [], [], [], [], []], [[8000, 8000], [2900],
      [1700]]), some ([["刚鬼 酋长食人魔"], ["巨斧袭击者"], ["刚鬼 双人夹击猪", "刚鬼 双人夹击猪"], [], [], [], [], []], [[8000, 8000],
      [3900], [1700]]), none, some ([[], ["巨斧袭击者"], ["刚鬼 过肩摔霸王龙", "强欲之壶"], [], ["刚鬼再战"], [], ["刚鬼 双人夹击猪"], []],
      [[8000, 8000], [], [1700]]), none, none, none] := by decide +kernel

end YuGiOh.Puzzles
