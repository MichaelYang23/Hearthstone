import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 1001～1025

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 1002 用到的替身：导入不了的「螺旋枪杀」 -/

/-- 螺旋枪杀（密码 49328340）的替身：天翔之龙骑士 盖亚把它加入手卡。

导入不了（只给「暗黑骑士 盖亚」「龙骑士 盖亚」这几只怪兽的贯穿伤害，给与战斗伤害后抽 2 张、丢弃 1 张），这里只写卡名和种类，
写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def spiralSpearStrike : Card :=
  { name := "螺旋枪杀", kind := .spell .continuous .nothing, series := ["Signature move"],
    ifControl := [{ count := 99 }] }

/-! ## 残局 1001：守墓的暗杀者

自己手卡有给死者的供物（1 只表侧表示怪兽破坏），场上有守墓的暗杀者（攻 1500；「王家长眠之谷」在场上表侧表示存在时，攻击宣言时可以变更对方场上 1 只表侧表示怪兽的表示形式）、双生精灵（攻 1900）和表侧表示的王家长眠之谷
（「守墓」怪兽的攻击力·守备力上升 500）。对方场上有守备表示的圣精灵（攻 800，守 2000）和攻击表示的恶魔召唤（攻 2500，守 1200）。

用给死者的供物破坏恶魔召唤，守墓的暗杀者向圣精灵攻击，宣言时让它变成攻击表示，双生精灵直接攻击：2000 − 800 + 1900。用给死者的供物破坏圣精灵的话，守墓的暗杀者让恶魔召唤变成守备表示来打倒，只有双生精灵的 1900。 -/

def puzzle1001 (lp : Nat) : State :=
  State.setup
    { hand := [offeringsToTheDoomed], monsters := [gravekeepersAssailant.toMonster, geminiElf.toMonster],
      spellTraps := [necrovalley.toFaceUp] }
    { lp, monsters := [mysticalElf.toMonster .defense, summonedSkull.toMonster] }

theorem puzzle1001_line :
    (puzzle1001 3100).isLethal [.activate 0 (some (.monster .opp 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .trigger 0 (some (.monster .opp 0)), .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1001_wins : (puzzle1001 3100).Wins := by win_search

theorem puzzle1001_lp3101 : ¬ (puzzle1001 3101).Wins := by no_win_search

/-- 守墓的暗杀者：场上（哪一方的都行）有表侧表示的「王家长眠之谷」时，攻击宣言时可以变更对方场上 1 只表侧表示怪兽的表示形式（不用是攻击对象），里侧表示的怪兽、自己的怪兽不行；没有「王家长眠之谷」、它是里侧表示的话不能发动。
发动之后「王家长眠之谷」不在了也照样处理 -/
theorem puzzle1001_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let r := fun (i : Nat) (j : Option Nat) (t : Option Target) => [Action.attack i j, .trigger 0 t] ++ p ++ p;
    let k := gravekeepersAssailant.toMonster; let n := necrovalley.toFaceUp; let d := hyo.toMonster .defense;
    let y := axeRaider.toMonster;
    let s := fun (e g : List SetCard) (o : List Monster) => State.setup
      { monsters := [k], spellTraps := e, deck := [umi] }
      { monsters := o, spellTraps := g, deck := [hinotama] };
      let x := Action.activateSet 0 (some (.spellTrap .mine 0));
    [see (s [n] [] [d]) (b ++ r 0 (some 0) (some (.monster .opp 0))),
      see (s [] [n] [y]) (b ++ r 0 (some 0) (some (.monster .opp 0))),
      see (s [n] [] [y, d]) (b ++ r 0 (some 1) (some (.monster .opp 0))),
      see (s [n] [] [y]) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [] [] [y]) (b ++ [.attack 0 (some 0), .trigger 0 (some (.monster .opp 0))]),
      see (s [necrovalley.toSet] [] [y]) (b ++ [.attack 0 (some 0), .trigger 0 (some (.monster .opp 0))]),
      see (s [umi.toFaceUp] [] [y]) (b ++ [.attack 0 (some 0), .trigger 0 (some (.monster .opp 0))]),
      see (s [n] [] [y]) (b ++ [.attack 0 (some 0), .trigger 0 (some (.monster .mine 0))]),
      see (s [n] [] [y, manEaterBug.toMonster .faceDown])
        (b ++ [.attack 0 (some 0), .trigger 0 (some (.monster .opp 1))]),
      see (s [n] [] []) (b ++ [.attack 0 none, .trigger 0 none]),
      see (s [n] [mysticalSpaceTyphoon.toSet] [y])
        (b ++ [.attack 0 (some 0), .trigger 0 (some (.monster .opp 0)), x]
        ++ p ++ p)] =
    [some ([["守墓的暗杀者"], [], [], [], [], ["冰"], ["王家长眠之谷"], []], [[8000, 6800], [2000], [], [2000], []]),
      some ([["守墓的暗杀者"], [], [], [], [], ["巨斧袭击者"], [], ["王家长眠之谷"]], [[8000, 8000], [2000], [], [2000], []]),
      some ([["守墓的暗杀者"], ["巨斧袭击者"], [], [], [], ["冰"], ["王家长眠之谷"], []], [[8000, 8000], [2000], [1700], [2000],
      [1150]]), some ([["守墓的暗杀者"], [], [], [], [], ["巨斧袭击者"], ["王家长眠之谷"], []], [[8000, 7700], [2000], [],
      [2000], []]), none, none, none, none, none, none, some ([["守墓的暗杀者"], [], [], [], ["王家长眠之谷"], ["旋风",
      "巨斧袭击者"], [], []], [[8000, 8000], [1500], [], [1500], []])] := by decide +kernel

/-- 无限暗魔：再度召唤之后，攻击宣言时可以变更对方场上 1 只表侧表示怪兽的表示形式，不用是攻击对象，里侧表示的不行；还没有再度召唤的话没有这个效果 -/
theorem puzzle1001_gemini_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let r := fun (i : Nat) (j : Option Nat) (t : Option Target) => [Action.attack i j, .trigger 0 t] ++ p ++ p;
    let k := infinityDark.toMonster; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let s := fun (o : List Monster) => State.setup
      { monsters := [k], deck := [umi] }
      { monsters := o, deck := [hinotama] }; let q := [Action.again 0] ++ p;
    [see (s [d]) (q ++ b ++ r 0 (some 0) (some (.monster .opp 0))),
      see (s [y]) (q ++ b ++ r 0 (some 0) (some (.monster .opp 0))),
      see (s [d, y]) (q ++ b ++ r 0 (some 0) (some (.monster .opp 1))),
      see (s [y]) (b ++ [.attack 0 (some 0), .trigger 0 (some (.monster .opp 0))]),
      see (s [y, axeRaider.toMonster .faceDown])
        (q ++ b ++ [.attack 0 (some 0), .trigger 0 (some (.monster .opp 1))]),
      see (s [y]) (q ++ b ++ [.attack 0 (some 0), .pass] ++ p ++ p)] =
    [some ([["无限暗魔"], [], [], [], [], ["冰"], [], []], [[8000, 7300], [1500], [], [1200], []]), some ([["无限暗魔"],
      [], [], [], [], ["巨斧袭击者"], [], []], [[8000, 8000], [1500], [], [1200], []]), some ([["无限暗魔"], ["巨斧袭击者"],
      [], [], [], ["冰"], [], []], [[8000, 8000], [1500], [1700], [1200], [1150]]), none, none, some ([[],
      ["巨斧袭击者"], [], [], ["无限暗魔"], [], [], []], [[7800, 8000], [], [1700], [], [1150]])] := by decide +kernel

/-! ## 残局 1002：天翔之龙骑士 盖亚

自己手卡有融合、暗黑骑士 盖亚、小龙（龙族）、双生精灵（攻 1900）和突进（攻击力上升 700），额外卡组有天翔之龙骑士 盖亚（攻 2600；素材是「暗黑骑士 盖亚」怪兽和龙族怪兽；向对方怪兽攻击宣言时，可以变更那只怪兽的表示形式）。
对方场上有青眼白龙（攻 3000，守 2500）。

融合召唤天翔之龙骑士 盖亚，通常召唤双生精灵，对它用突进。天翔之龙骑士 盖亚向青眼白龙攻击，让它变成守备表示来打倒，双生精灵直接攻击：1900 + 700。对天翔之龙骑士 盖亚用突进、直接打倒攻击表示的青眼白龙的话，
是 300 + 1900。 -/

def puzzle1002 (lp : Nat) : State :=
  State.setup
    { hand := [polymerization, gaiaTheFierceKnight, petitDragon, geminiElf, rushRecklessly],
      extra := [skyGallopingGaiaTheDragonChampion] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle1002_line :
    (puzzle1002 2600).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.fusion 0 [0, 1] [] false .main)), .pass, .pass, .pass, .summon 0 [], .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .trigger 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1002_wins : (puzzle1002 2600).Wins := by win_search

theorem puzzle1002_lp2601 : ¬ (puzzle1002 2601).Wins := by no_win_search

/-- 天翔之龙骑士 盖亚：素材是「暗黑骑士 盖亚」怪兽和龙族怪兽（大地之骑士 盖亚骑士不算）。特殊召唤时（用死者苏生也行），可以从卡组·墓地选 1 张「螺旋枪杀」加入手卡，没有的话不能发动 -/
theorem puzzle1002_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := skyGallopingGaiaTheDragonChampion; let q := polymerization; let u := gaiaTheFierceKnight;
    let v := lusterDragon; let w := spiralSpearStrike;
    let s := fun (h g e : List Card) => State.setup
      { hand := h, grave := g, deck := e, extra := [k] } { deck := [hinotama] };
    let f := [Action.activate 0 none] ++ p ++ [.choose (some (.fusion 0 [0, 1] [] false .main))];
    let t := [Action.trigger 0 none] ++ p;
    [see (s [q, u, v] [] [umi, w]) (f ++ t ++ [.choose (some (.deck 1 false))]),
      see (s [q, u, v] [w] [umi]) (f ++ t ++ [.choose (some (.gy 0 false))]),
      see (s [q, u, v] [w] [w, umi]) (f ++ t ++ [.choose (some (.deck 0 false))]),
      see (s [q, u, v] [] [umi, w]) (f ++ [.pass]),
      see (s [q, u, v] [] [umi]) (f ++ [.trigger 0 none]),
      see (s [q, u, v] [] [umi, w]) (f ++ t ++ [.choose (some (.deck 0 false))]),
      see (State.setup
          { hand := [q, v], monsters := [special gaiaKnightTheForceOfEarth.toMonster .extra], deck := [umi, w],
            extra := [k] }
          { deck := [hinotama] }) [.activate 0 none],
      see (s [q, u, opticlops] [] [umi, w]) [.activate 0 none],
      see (s [monsterReborn] [{ k with proper := true }] [umi, w])
        ([.activate 0 (some (.grave .mine 0))] ++ p ++ t ++ [.choose (some (.deck 1 false))])] =
    [some ([["天翔之龙骑士 盖亚"], [], ["螺旋枪杀"], [], ["暗黑骑士 盖亚", "蓝宝石龙", "融合"], [], [], [], ["海"], ["火球"]], [[8000,
      8000], [2600], [], [2100], []]), some ([["天翔之龙骑士 盖亚"], [], ["螺旋枪杀"], [], ["暗黑骑士 盖亚", "蓝宝石龙", "融合"], [],
      [], [], ["海"], ["火球"]], [[8000, 8000], [2600], [], [2100], []]), some ([["天翔之龙骑士 盖亚"], [], ["螺旋枪杀"], [],
      ["螺旋枪杀", "暗黑骑士 盖亚", "蓝宝石龙", "融合"], [], [], [], ["海"], ["火球"]], [[8000, 8000], [2600], [], [2100], []]),
      some ([["天翔之龙骑士 盖亚"], [], [], [], ["暗黑骑士 盖亚", "蓝宝石龙", "融合"], [], [], [], ["海", "螺旋枪杀"], ["火球"]], [[8000,
      8000], [2600], [], [2100], []]), none, none, none, none, some ([["天翔之龙骑士 盖亚"], [], ["螺旋枪杀"], [], ["死者苏生"],
      [], [], [], ["海"], ["火球"]], [[8000, 8000], [2600], [], [2100], []])] := by decide +kernel

/-- 天翔之龙骑士 盖亚：向对方怪兽攻击宣言时，可以变更那只怪兽的表示形式，里侧守备表示的变成表侧攻击表示（食人虫的反转效果会诱发），直接攻击时不能发动；连锁用月之书把它变成里侧守备表示的话，结算时又变成表侧攻击表示；
它离场的话什么也没有 -/
theorem puzzle1002_attack_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let r := fun (i : Nat) (j : Option Nat) (t : Option Target) => [Action.attack i j, .trigger 0 t] ++ p ++ p;
    let k := special skyGallopingGaiaTheDragonChampion.toMonster .extra; let d := hyo.toMonster .defense;
    let y := axeRaider.toMonster; let m := manEaterBug.toMonster .faceDown;
    let s := fun (o : List Monster) (l : List SetCard) => State.setup
      { monsters := [k], deck := [umi] } { monsters := o, spellTraps := l, deck := [hinotama] };
    [see (s [d] []) (b ++ r 0 (some 0) none),
      see (s [axeRaider.toMonster .faceDown] []) (b ++ r 0 (some 0) none),
      see (s [m] [])
        (b ++ [.attack 0 (some 0), .trigger 0 none] ++ p ++ [.trigger 0 (some (.monster .mine 0))] ++ p),
      see (s [m] []) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p ++ [.trigger 0 (some (.monster .mine 0))] ++ p),
      see (s [blueEyesWhiteDragon.toMonster] []) (b ++ r 0 (some 0) none),
      see (s [d, y] []) (b ++ r 0 (some 1) none),
      see (s [d] []) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [] []) (b ++ [.attack 0 none, .trigger 0 none]),
      see (s [y] [bookOfMoon.toSet])
        (b ++ [.attack 0 (some 0), .trigger 0 none, .activateSet 0 (some (.monster .opp 0))] ++ p ++ p),
      see (s [y, d] [compulsoryEvacuationDevice.toSet])
        (b ++ [.attack 0 (some 0), .trigger 0 none, .activateSet 0 (some (.monster .opp 0))] ++ p)] =
    [some ([["天翔之龙骑士 盖亚"], [], [], [], [], ["冰"], [], []], [[8000, 6200], [2600], [], [2100], []]),
      some ([["天翔之龙骑士 盖亚"], [], [], [], [], ["巨斧袭击者"], [], []], [[8000, 7100], [2600], [], [2100], []]),
      some ([[], ["食人虫"], [], [], ["天翔之龙骑士 盖亚"], [], [], []], [[8000, 8000], [], [450], [], [600]]), some ([[],
      [], [], [], ["天翔之龙骑士 盖亚"], ["食人虫"], [], []], [[8000, 8000], [], [], [], []]), some ([["天翔之龙骑士 盖亚"], [],
      [], [], [], ["青眼白龙"], [], []], [[8000, 8000], [2600], [], [2100], []]), some ([["天翔之龙骑士 盖亚"], ["冰"], [],
      [], [], ["巨斧袭击者"], [], []], [[8000, 8000], [2600], [800], [2100], [1200]]), some ([["天翔之龙骑士 盖亚"], [], [],
      [], [], ["冰"], [], []], [[8000, 8000], [2600], [], [2100], []]), none, some ([["天翔之龙骑士 盖亚"], [], [], [],
      [], ["月之书", "巨斧袭击者"], [], []], [[8000, 7100], [2600], [], [2100], []]), some ([["天翔之龙骑士 盖亚"], ["冰"], [],
      ["巨斧袭击者"], [], ["强制脱出装置"], [], []], [[8000, 8000], [2600], [800], [2100], [1200]])] := by decide +kernel

/-! ## 残局 1003：恶魔混沌王

自己手卡有巨斧袭击者（攻 1700），场上有恶魔混沌王（攻 2600；攻击宣言时，可以让对方场上全部表侧表示怪兽的攻击力·守备力直到战斗阶段结束时交换）和双生精灵（攻 1900）。对方场上有攻击表示的哥布林突击部队（攻 2300，
守 0）和守备表示的圣精灵（攻 800，守 2000）。

恶魔混沌王向哥布林突击部队攻击，交换之后哥布林突击部队的攻击力是 0，圣精灵的守备力是 800；巨斧袭击者打倒圣精灵，双生精灵直接攻击：2600 + 1900。恶魔混沌王向圣精灵攻击的话，是双生精灵打倒哥布林突击部队的 1900，
加上巨斧袭击者直接攻击的 1700。 -/

def puzzle1003 (lp : Nat) : State :=
  State.setup
    { hand := [axeRaider], monsters := [special chaosKingArchfiend.toMonster .extra, geminiElf.toMonster] }
    { lp, monsters := [goblinAttackForce.toMonster, mysticalElf.toMonster .defense] }

theorem puzzle1003_line :
    (puzzle1003 4500).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .trigger 0 none, .pass, .pass, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1003_wins : (puzzle1003 4500).Wins := by win_search

theorem puzzle1003_lp4501 : ¬ (puzzle1003 4501).Wins := by no_win_search

/-- 恶魔混沌王：攻击宣言时，可以让对方场上全部表侧表示怪兽的攻击力和守备力直到战斗阶段结束时交换，自己的怪兽、里侧表示的怪兽不算（变成表侧表示了也不算）；对方场上没有表侧表示怪兽的话不能发动。用突进上升过的怪兽，
交换的是上升之后的数值，进入主要阶段 2 时上升的部分不会回来 -/
theorem puzzle1003_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let r := fun (i : Nat) (j : Option Nat) (t : Option Target) => [Action.attack i j, .trigger 0 t] ++ p ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := special chaosKingArchfiend.toMonster .extra; let d := hyo.toMonster .defense;
    let y := axeRaider.toMonster; let e := mysticalElf.toMonster; let x := geminiElf.toMonster;
    let s := fun (h : List Card) (o : List Monster) => State.setup
      { hand := h, monsters := [k, x], deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [y, d, e]) (b ++ r 0 (some 0) none), see (s [] [y, d, e]) (b ++ r 0 (some 0) none ++ a 1 0),
      see (s [] [y, d, e]) (b ++ r 0 (some 0) none ++ [.toMain2]),
      see (s [] [y, axeRaider.toMonster .faceDown]) (b ++ r 0 (some 0) none ++ a 1 0),
      see (s [] [blueEyesWhiteDragon.toMonster]) (b ++ r 0 (some 0) none),
      see (s [] [y, d]) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [] [axeRaider.toMonster .faceDown]) (b ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s [] []) (b ++ [.attack 0 none, .trigger 0 none]),
      see (s [rushRecklessly] [y]) ([.activate 0 (some (.monster .opp 0))] ++ p ++ b ++ r 0 (some 0) none),
      see (s [rushRecklessly] [y, e])
        ([.activate 0 (some (.monster .opp 1))] ++ p ++ b ++ r 0 (some 0) none ++ [.toMain2])] =
    [some ([["恶魔混沌王", "双生精灵"], ["冰", "圣精灵"], [], [], [], ["巨斧袭击者"], [], []], [[8000, 6550], [2600, 1900],
      [1200, 2000], [2600, 900], [800, 800]]), some ([["恶魔混沌王", "双生精灵"], ["圣精灵"], [], [], [], ["巨斧袭击者", "冰"],
      [], []], [[8000, 6550], [2600, 1900], [2000], [2600, 900], [800]]), some ([["恶魔混沌王", "双生精灵"], ["冰",
      "圣精灵"], [], [], [], ["巨斧袭击者"], [], []], [[8000, 6550], [2600, 1900], [800, 800], [2600, 900], [1200,
      2000]]), some ([["恶魔混沌王", "双生精灵"], [], [], [], [], ["巨斧袭击者", "巨斧袭击者"], [], []], [[8000, 6550], [2600,
      1900], [], [2600, 900], []]), some ([["恶魔混沌王", "双生精灵"], [], [], [], [], ["青眼白龙"], [], []], [[8000, 7900],
      [2600, 1900], [], [2600, 900], []]), some ([["恶魔混沌王", "双生精灵"], ["冰"], [], [], [], ["巨斧袭击者"], [], []],
      [[8000, 7100], [2600, 1900], [800], [2600, 900], [1200]]), none, none, some ([["恶魔混沌王", "双生精灵"], [], [],
      [], ["突进"], ["巨斧袭击者"], [], []], [[8000, 6550], [2600, 1900], [], [2600, 900], []]), some ([["恶魔混沌王",
      "双生精灵"], ["圣精灵"], [], [], ["突进"], ["巨斧袭击者"], [], []], [[8000, 6550], [2600, 1900], [800], [2600, 900],
      [2000]])] := by decide +kernel

/-- 漆黑之朱姆沃尔特：不会被战斗破坏。攻击对象的攻击力比它高的话，攻击宣言时必须发动，那只怪兽的攻击力直到战斗阶段结束时变成 2000，守备表示的也变；攻击力不比它高、里侧表示、直接攻击的话不诱发。战斗破坏对方怪兽送去墓地时，
从对方卡组上面把 3 张卡送去墓地 -/
theorem puzzle1003_diviner_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let r := fun (i : Nat) (j : Option Nat) (t : Option Target) => [Action.attack i j, .trigger 0 t] ++ p ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := special darkDiviner.toMonster .extra; let y := axeRaider.toMonster; let v := blueEyesWhiteDragon;
    let s := fun (o : List Monster) => State.setup
      { monsters := [k], deck := [umi] } { monsters := o, deck := [hinotama, umi, potOfGreed, hyo] };
    [see (s [v.toMonster]) (b ++ r 0 (some 0) none),
      see (s [v.toMonster]) (b ++ r 0 (some 0) none ++ [.trigger 0 none] ++ p),
      see (s [v.toMonster]) (b ++ [.attack 0 (some 0), .pass]),
      see (s [v.toMonster .defense]) (b ++ r 0 (some 0) none),
      see (s [v.toMonster .defense]) (b ++ r 0 (some 0) none ++ [.toMain2]),
      see (s [y]) (b ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s [y]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p),
      see (s [v.toMonster .faceDown]) (b ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s [v.toMonster .faceDown]) (b ++ a 0 0), see (s []) (b ++ [.attack 0 none, .trigger 0 none])] =
    [some ([["漆黑之朱姆沃尔特"], [], [], [], [], ["青眼白龙"], [], [], ["海"], ["火球", "海", "强欲之壶", "冰"]], [[8000, 8000],
      [2000], [], [1000], []]), some ([["漆黑之朱姆沃尔特"], [], [], [], [], ["青眼白龙", "火球", "海", "强欲之壶"], [], [], ["海"],
      ["冰"]], [[8000, 8000], [2000], [], [1000], []]), none, some ([["漆黑之朱姆沃尔特"], ["青眼白龙"], [], [], [], [], [],
      [], ["海"], ["火球", "海", "强欲之壶", "冰"]], [[7500, 8000], [2000], [2000], [1000], [2500]]),
      some ([["漆黑之朱姆沃尔特"], ["青眼白龙"], [], [], [], [], [], [], ["海"], ["火球", "海", "强欲之壶", "冰"]], [[7500, 8000],
      [2000], [3000], [1000], [2500]]), none, some ([["漆黑之朱姆沃尔特"], [], [], [], [], ["巨斧袭击者", "火球", "海", "强欲之壶"],
      [], [], ["海"], ["冰"]], [[8000, 7700], [2000], [], [1000], []]), none, some ([["漆黑之朱姆沃尔特"], ["青眼白龙"], [],
      [], [], [], [], [], ["海"], ["火球", "海", "强欲之壶", "冰"]], [[7500, 8000], [2000], [3000], [1000], [2500]]),
      none] := by decide +kernel

/-! ## 残局 1004：高速战士、勇气机关车 勇敢噗噗

自己手卡有高速战士（攻 900；召唤成功的回合的战斗步骤，可以让攻击力直到战斗阶段结束时变成原本攻击力的 2 倍）和突进（攻击力上升 700），场上有勇气机关车 勇敢噗噗（攻 2400；攻击宣言时，
攻击力直到伤害步骤结束时变成原本攻击力的一半）。对方场上有巨斧袭击者（攻 1700）。

通常召唤高速战士，在战斗阶段先用它的效果变成 1800，再用突进变成 2500。高速战士打倒巨斧袭击者，勇气机关车 勇敢噗噗直接攻击：800 + 1200。先用突进的话，之后变成的还是 1800，突进的上升没有了，
只有 100 + 1200。 -/

def puzzle1004 (lp : Nat) : State :=
  State.setup
    { hand := [speedWarrior, rushRecklessly], monsters := [lionheartedLocomotive.toMonster] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle1004_line :
    (puzzle1004 2000).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .quick 1 none [], .pass,
      .pass, .activate 0 (some (.monster .mine 1)), .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
      .pass, .attack 0 none, .trigger 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1004_wins : (puzzle1004 2000).Wins := by win_search

theorem puzzle1004_lp2001 : ¬ (puzzle1004 2001).Wins := by no_win_search

/-- 勇气机关车 勇敢噗噗：攻击宣言时必须发动，攻击力直到伤害步骤结束时变成 1200，之后回到 2400。先用突进上升的话白费，连锁突进的话突进先处理，也白费；攻击被攻击无力化无效的话马上回到 2400；攻击对象离场了、
重新选择攻击对象的话不再诱发，还是 1200 -/
theorem puzzle1004_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let r := fun (i : Nat) (j : Option Nat) (t : Option Target) => [Action.attack i j, .trigger 0 t] ++ p ++ p;
    let k := lionheartedLocomotive.toMonster; let y := axeRaider.toMonster;
    let q := fun (t : Target) => [Action.activate 0 (some t)] ++ p;
    let u := [Action.attack 0 none, .trigger 0 none] ++ p; let x := Action.activateSet 0 (some (.monster .opp 0));
    let s := fun (h : List Card) (o : List Monster) (l : List SetCard) => State.setup
      { hand := h, monsters := [k], deck := [umi] } { monsters := o, spellTraps := l, deck := [hinotama] };
    [see (s [] [] []) (b ++ r 0 none none), see (s [] [] []) (b ++ u),
      see (s [] [] []) (b ++ [.attack 0 none, .pass]), see (s [] [y] []) (b ++ r 0 (some 0) none),
      see (s [] [happyLover.toMonster] []) (b ++ r 0 (some 0) none),
      see (s [rushRecklessly] [] []) (q (.monster .mine 0) ++ b ++ u),
      see (s [rushRecklessly] [] []) (q (.monster .mine 0) ++ b ++ r 0 none none),
      see (s [rushRecklessly] [] [])
        (b ++ [.attack 0 none, .trigger 0 none, .pass, .activate 0 (some (.monster .mine 0))] ++ p ++ p),
      see (s [] [] [negateAttack.toSet]) (b ++ [.attack 0 none, .trigger 0 none, .activateSet 0 none] ++ p),
      see (s [] [y] [compulsoryEvacuationDevice.toSet]) (b ++ [.attack 0 (some 0), .trigger 0 none, x] ++ p),
      see (s [] [y] [compulsoryEvacuationDevice.toSet]) (b ++ [.attack 0 (some 0), .trigger 0 none, x]
        ++ p ++ [.attack 0 none] ++ p ++ p)] =
    [some ([["勇气机关车 勇敢噗噗"], [], [], [], [], [], [], []], [[8000, 6800], [2400], [], [2100], []]),
      some ([["勇气机关车 勇敢噗噗"], [], [], [], [], [], [], []], [[8000, 8000], [1200], [], [2100], []]), none,
      some ([[], ["巨斧袭击者"], [], [], ["勇气机关车 勇敢噗噗"], [], [], []], [[7500, 8000], [], [1700], [], [1150]]),
      some ([["勇气机关车 勇敢噗噗"], [], [], [], [], ["幸福恋人"], [], []], [[8000, 7600], [2400], [], [2100], []]),
      some ([["勇气机关车 勇敢噗噗"], [], [], [], ["突进"], [], [], []], [[8000, 8000], [1200], [], [2100], []]),
      some ([["勇气机关车 勇敢噗噗"], [], [], [], ["突进"], [], [], []], [[8000, 6800], [2400], [], [2100], []]),
      some ([["勇气机关车 勇敢噗噗"], [], [], [], ["突进"], [], [], []], [[8000, 6800], [2400], [], [2100], []]),
      some ([["勇气机关车 勇敢噗噗"], [], [], [], [], ["攻击无力化"], [], []], [[8000, 8000], [2400], [], [2100], []]),
      some ([["勇气机关车 勇敢噗噗"], [], [], ["巨斧袭击者"], [], ["强制脱出装置"], [], []], [[8000, 8000], [1200], [], [2100],
      []]), some ([["勇气机关车 勇敢噗噗"], [], [], ["巨斧袭击者"], [], ["强制脱出装置"], [], []], [[8000, 6800], [2400], [],
      [2100], []])] := by decide +kernel

/-- 毛绒动物·狮子：攻击宣言时必须发动，攻击力直到战斗阶段结束时上升 500，攻击两次的话上升两次（闪光之双剑-雷震），进入主要阶段 2 就消失；中间被禁忌的圣杯无效的话，上升的部分马上消失；
战斗阶段因为攻击无力化结束了也不再上升 -/
theorem puzzle1004_leo_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let r := fun (i : Nat) (j : Option Nat) (t : Option Target) => [Action.attack i j, .trigger 0 t] ++ p ++ p;
    let k := fluffalLeo.toMonster; let y := axeRaider.toMonster;
    let s := fun (h : List Card) (o : List Monster) (e l : List SetCard) => State.setup
      { hand := h, monsters := [k], spellTraps := e, deck := [umi] }
        { monsters := o, spellTraps := l, deck := [hinotama] };
        let e := { twinSwordsOfFlashingLightTryce.toFaceUp with attached := some 5 };
    let v := State.setup
      { hand := [forbiddenChalice], monsters := [{ k with id := 5 }], spellTraps := [e], deck := [umi] }
        { deck := [hinotama] };
    [see (s [] [] [] []) (b ++ r 0 none none), see (s [] [] [] []) (b ++ r 0 none none ++ [.toMain2]),
      see (s [] [y] [] []) (b ++ r 0 (some 0) none),
      see (s [] [y] [] []) (b ++ [.attack 0 (some 0), .pass]), see v (b ++ r 0 none none),
      see v (b ++ r 0 none none ++ r 0 none none),
      see v (b ++ r 0 none none ++ [.activate 0 (some (.monster .mine 0))] ++ p),
      see v (b ++ r 0 none none ++ r 0 none none ++ [.toMain2]),
      see (s [] [] [] [negateAttack.toSet]) (b ++ [.attack 0 none, .trigger 0 none, .activateSet 0 none] ++ p)] =
    [some ([["毛绒动物·狮子"], [], [], [], [], [], [], []], [[8000, 5900], [2100], [], [1200], []]),
      some ([["毛绒动物·狮子"], [], [], [], [], [], [], []], [[8000, 5900], [1600], [], [1200], []]),
      some ([["毛绒动物·狮子"], [], [], [], [], ["巨斧袭击者"], [], []], [[8000, 7600], [2100], [], [1200], []]), none,
      some ([["毛绒动物·狮子"], [], ["禁忌的圣杯"], [], [], [], ["闪光之双剑-雷震"], []], [[8000, 6400], [1600], [], [1200],
      []]), some ([["毛绒动物·狮子"], [], ["禁忌的圣杯"], [], [], [], ["闪光之双剑-雷震"], []], [[8000, 4300], [2100], [],
      [1200], []]), some ([["毛绒动物·狮子"], [], [], [], ["禁忌的圣杯"], [], ["闪光之双剑-雷震"], []], [[8000, 6400], [1500],
      [], [1200], []]), some ([["毛绒动物·狮子"], [], ["禁忌的圣杯"], [], [], [], ["闪光之双剑-雷震"], []], [[8000, 4300],
      [1100], [], [1200], []]), some ([["毛绒动物·狮子"], [], [], [], [], ["攻击无力化"], [], []], [[8000, 8000], [1600],
      [], [1200], []])] := by decide +kernel

/-- 高速战士：召唤成功的回合的战斗步骤（攻击宣言之前、攻击宣言时都行）可以发动 1 次，攻击力直到战斗阶段结束时变成 1800，之前用突进上升的部分不再算；主要阶段、战斗阶段开始时、连锁着别的卡不能发动，上个回合就在场上的、
特殊召唤的不能发动 -/
theorem puzzle1004_speed_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := speedWarrior; let d := hyo.toMonster .defense; let q := [Action.quick 0 none] ++ p;
    let n := [Action.summon 0 []] ++ p;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, grave := [k], monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [k] [] []) (n ++ b ++ q ++ [.attack 0 none] ++ p ++ p),
      see (s [k] [] []) (n ++ b ++ [.attack 0 none] ++ q ++ p),
      see (s [k] [] []) (n ++ b ++ q ++ [.attack 0 none] ++ p ++ p ++ [.toMain2]),
      see (s [k] [] [d]) (n ++ b ++ q ++ a 0 0), see (s [k] [] []) (n ++ [.quick 0 none]),
      see (s [k] [] []) (n ++ [.toBattle, .quick 0 none]),
      see (s [k] [] []) (n ++ b ++ q ++ [.quick 0 none]), see (s [] [k.toMonster] []) (b ++ [.quick 0 none]),
      see (s [monsterReborn] [] []) ([.activate 0 (some (.grave .mine 0))] ++ p ++ b ++ [.quick 0 none]),
      see (s [k, rushRecklessly] [] []) (n ++ b ++ [.activate 0 (some (.monster .mine 0)), .pass, .quick 0 none]),
      see (s [k, rushRecklessly] [] []) (n ++ b ++ [.activate 0 (some (.monster .mine 0))] ++ p ++ q)] =
    [some ([["高速战士"], [], [], [], ["高速战士"], [], [], []], [[8000, 6200], [1800], [], [400], []]),
      some ([["高速战士"], [], [], [], ["高速战士"], [], [], []], [[8000, 6200], [1800], [], [400], []]),
      some ([["高速战士"], [], [], [], ["高速战士"], [], [], []], [[8000, 6200], [900], [], [400], []]),
      some ([["高速战士"], [], [], [], ["高速战士"], ["冰"], [], []], [[8000, 8000], [1800], [], [400], []]), none, none,
      none, none, none, none, some ([["高速战士"], [], [], [], ["高速战士", "突进"], [], [], []], [[8000, 8000], [1800],
      [], [400], []])] := by decide +kernel

/-! ## 残局 1005：娱乐伙伴 槌子巨象

自己手卡有娱乐伙伴 槌子巨象（攻 2600，6 星；自己场上有「娱乐伙伴」卡 2 张以上的场合，可以不用解放作召唤；攻击宣言时，可以让对方场上的魔法·陷阱卡全部回到手卡），场上有娱乐伙伴 电话长角牛（攻 1600）和娱乐伙伴 俊侍狮虎
（攻 1800）。对方场上有装备着恶魔之斧（攻击力上升 1000）的牛头人（攻 1700，现在 2700）。

不用解放，通常召唤娱乐伙伴 槌子巨象，它向牛头人攻击，宣言时让恶魔之斧回到手卡，牛头人的攻击力回到 1700，另外 2 只直接攻击：2600 − 1700 + 1600 + 1800。没有这个效果的话，谁也打不倒牛头人。 -/

def puzzle1005 (lp : Nat) : State :=
  State.setup
    { hand := [performapalElephammer],
      monsters := [performapalLongphoneBull.toMonster, performapalHandsamuraiger.toMonster] }
    { lp, monsters := [{ battleOx.toMonster with id := 5 }],
      spellTraps := [{ axeOfDespair.toFaceUp with attached := some 5 }] }

theorem puzzle1005_line :
    (puzzle1005 4300).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 2 (some 0),
      .trigger 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1005_wins : (puzzle1005 4300).Wins := by win_search

theorem puzzle1005_lp4301 : ¬ (puzzle1005 4301).Wins := by no_win_search

/-- 娱乐伙伴 槌子巨象：自己场上有 2 张以上表侧表示的「娱乐伙伴」卡的话，可以不用解放作召唤；没有别的表侧表示的「娱乐伙伴」卡的话不能攻击。攻击宣言时，可以让对方场上的魔法·陷阱卡全部回到手卡
（盖放的神圣防护罩 -反射镜力- 也回到手卡），对方可以连锁炸裂装甲 -/
theorem puzzle1005_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let r := fun (i : Nat) (j : Option Nat) (t : Option Target) => [Action.attack i j, .trigger 0 t] ++ p ++ p;
    let k := performapalElephammer; let u := performapalWhipSnake.toMonster; let v := performapalSalutiger.toMonster;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let n := [Action.summon 0 []] ++ p;
    let s := fun (m : List Monster) (e l : List SetCard) => State.setup
      { hand := [k], monsters := m, spellTraps := e, deck := [umi] }
        { spellTraps := l, monsters := [d], deck := [hinotama] }
        ; let w := [umi.toFaceUp, sakuretsuArmor.toSet];
    [see (s [u, v] [] w) (n ++ b ++ r 2 (some 0) none),
      see (s [u, v] [mirrorForce.toSet] w) (n ++ b ++ r 2 (some 0) none), see (s [u] [] w) [.summon 0 []],
      see (s [u, performapalSalutiger.toMonster .faceDown] [] w) [.summon 0 []],
      see (s [u, y] [] w) [.summon 0 []],
      see (s [u] [] w) ([.summon 0 [0]] ++ p ++ b ++ [.attack 0 (some 0)]),
      see (s [u, v] [] w) ([.summon 0 [0]] ++ p ++ b ++ r 1 (some 0) none),
      see (s [u, v] [] w) (n ++ b ++ [.attack 2 (some 0)] ++ p ++ [.activateSet 1 none] ++ p),
      see (s [u, v] [] w) (n ++ b ++ [.attack 2 (some 0), .trigger 0 none, .activateSet 1 none] ++ p),
      see (s [u, v] [] []) (n ++ b ++ [.attack 2 (some 0), .trigger 0 none]),
      see (s [k.toMonster, performapalSalutiger.toMonster .faceDown] [] w) (b ++ [.attack 0 (some 0)]),
      see (s [k.toMonster, k.toMonster] [] w) (b ++ r 1 (some 0) none)] =
    [some ([["娱乐伙伴 鞭子蛇", "娱乐伙伴 士兵虎", "娱乐伙伴 槌子巨象"], [], [], ["海", "炸裂装甲"], [], ["冰"], [], []], [[8000, 8000],
      [1700, 1700, 2600], [], [900, 500, 1800], []]), some ([["娱乐伙伴 鞭子蛇", "娱乐伙伴 士兵虎", "娱乐伙伴 槌子巨象"], [], [],
      ["海", "炸裂装甲"], [], ["冰"], ["神圣防护罩 -反射镜力-"], []], [[8000, 8000], [1700, 1700, 2600], [], [900, 500,
      1800], []]), none, none, none, none, some ([["娱乐伙伴 士兵虎", "娱乐伙伴 槌子巨象"], [], [], ["海", "炸裂装甲"],
      ["娱乐伙伴 鞭子蛇"], ["冰"], [], []], [[8000, 8000], [1700, 2600], [], [500, 1800], []]), some ([["娱乐伙伴 鞭子蛇",
      "娱乐伙伴 士兵虎"], ["冰"], [], [], ["娱乐伙伴 槌子巨象"], ["炸裂装甲"], [], ["海"]], [[8000, 8000], [1700, 1700], [800],
      [900, 500], [1200]]), some ([["娱乐伙伴 鞭子蛇", "娱乐伙伴 士兵虎"], ["冰"], [], ["海"], ["娱乐伙伴 槌子巨象"], ["炸裂装甲"], [],
      []], [[8000, 8000], [1700, 1700], [800], [900, 500], [1200]]), none, none, some ([["娱乐伙伴 槌子巨象",
      "娱乐伙伴 槌子巨象"], [], ["娱乐伙伴 槌子巨象"], ["海", "炸裂装甲"], [], ["冰"], [], []], [[8000, 8000], [2600, 2600], [],
      [1800, 1800], []])] := by decide +kernel

/-! ## 残局 1006：邪心英雄 暗黑地魔

自己手卡有暗黑融合、红色独眼巨人（攻 1800，恶魔族）、磁石战士β（攻 1700，岩石族）和巨斧袭击者（攻 1700），场上有恶魔召唤（攻 2500，恶魔族），额外卡组有邪心英雄 暗黑地魔（素材是恶魔族怪兽和岩石族怪兽；
原本攻击力是素材的原本攻击力的合计；攻击宣言时，可以让对方场上的守备表示怪兽全部变成表侧攻击表示，反转怪兽的效果不发动）。对方场上有里侧守备表示的食人虫（攻 450）和守备表示的圣精灵（攻 800，守 2000）。

用手卡的红色独眼巨人和磁石战士β融合召唤邪心英雄 暗黑地魔，攻击力是 3500，再通常召唤巨斧袭击者。邪心英雄 暗黑地魔向食人虫攻击，对方的怪兽都变成攻击表示，恶魔召唤打倒圣精灵，巨斧袭击者直接攻击：
3500 − 450 + 2500 − 800 + 1700。用场上的恶魔召唤作素材的话，邪心英雄 暗黑地魔有 4200，但是只有 2 只怪兽能攻击：4200 − 450 + 1800 − 800。 -/

def puzzle1006 (lp : Nat) : State :=
  State.setup
    { hand := [darkFusion, opticlops, betaTheMagnetWarrior, axeRaider], monsters := [summonedSkull.toMonster],
      extra := [evilHERODarkGaia] }
    { lp, monsters := [manEaterBug.toMonster .faceDown, mysticalElf.toMonster .defense] }

theorem puzzle1006_line :
    (puzzle1006 6450).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.fusion 0 [0, 1] [] false .main)), .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1006_wins : (puzzle1006 6450).Wins := by win_search

theorem puzzle1006_lp6451 : ¬ (puzzle1006 6451).Wins := by no_win_search

/-- 邪心英雄 暗黑地魔：用「暗黑融合」把恶魔族和岩石族怪兽融合，原本攻击力是素材的原本攻击力合计（用突进上升的部分不算），变成里侧表示的话就没有了；用融合、死者苏生都不能特殊召唤。攻击宣言时，
可以让对方的守备表示怪兽全部变成表侧攻击表示，食人虫的反转效果不诱发（不发动这个效果的话会诱发，但是这回合不能以用「暗黑融合」特殊召唤的怪兽为对象）；对方没有守备表示怪兽的话不能发动 -/
theorem puzzle1006_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let r := fun (i : Nat) (j : Option Nat) (t : Option Target) => [Action.attack i j, .trigger 0 t] ++ p ++ p;
    let k := evilHERODarkGaia; let q := darkFusion; let u := opticlops; let v := giantSoldierOfStone;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let s := fun (h g : List Card) (m o : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, extra := [k], deck := [umi] }
      { monsters := o, deck := [hinotama] };
    let f := fun (l m : List Nat) => [Action.activate 0 none] ++ p ++ [.choose (some (.fusion 0 l m false .main))];
    let o := [d, axeRaider.toMonster .faceDown, manEaterBug.toMonster .faceDown, y];
    [see (s [q, u, v] [] [] o) (f [0, 1] []), see (s [q, u, v] [] [] o) (f [0, 1] [] ++ b ++ r 0 (some 0) none),
      see (s [q, u, v] [] [] o) (f [0, 1] [] ++ b ++ r 0 (some 1) none),
      see (s [q, u, v] [] [] o) (f [0, 1] [] ++ b ++ r 0 (some 2) none),
      see (s [q, u, v] [] [] o) (f [0, 1] [] ++ b ++ [.attack 0 (some 2), .pass]
        ++ p ++ p ++ [.trigger 0 (some (.monster .opp 0))] ++ p),
      see (s [q, u, v] [] [] o) (f [0, 1] [] ++ b ++ [.attack 0 (some 2), .pass]
        ++ p ++ p ++ [.trigger 0 (some (.monster .mine 0))]),
      see (s [q, v] [] [summonedSkull.toMonster] o) (f [0] [0]),
      see (s [q, rushRecklessly, v] [] [summonedSkull.toMonster] o)
        ([.activate 1 (some (.monster .mine 0))] ++ p ++ f [0] [0]),
      see (s [polymerization, u, v] [] [] o) [.activate 0 none],
      see (s [q, axeRaider, v] [] [] o) [.activate 0 none],
      see (s [q, u, opticlops] [] [] o) [.activate 0 none],
      see (s [q, u, v] [] [] [y]) (f [0, 1] [] ++ b ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s [monsterReborn] [{ k with proper := true }] [] o) [.activate 0 (some (.grave .mine 0))],
      see (s [q, u, v, rushRecklessly, bookOfMoon, bookOfTaiyou] [] [] o) (f [0, 1] []
        ++ [.activate 0 (some (.monster .mine 0))] ++ p),
      see (s [q, u, v, bookOfMoon, bookOfTaiyou] [] [] o) (f [0, 1] [] ++ [.activate 0 (some (.monster .mine 0))]
        ++ p ++ [.activate 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["邪心英雄 暗黑地魔"], ["冰", "巨斧袭击者", "食人虫", "巨斧袭击者"], [], [], ["红色独眼巨人", "岩石巨兵", "暗黑融合"], [], [], []],
      [[8000, 8000], [3100], [800, 1700, 450, 1700], [0], [1200, 1150, 600, 1150]]), some ([["邪心英雄 暗黑地魔"],
      ["巨斧袭击者", "食人虫", "巨斧袭击者"], [], [], ["红色独眼巨人", "岩石巨兵", "暗黑融合"], ["冰"], [], []], [[8000, 5700], [3100],
      [1700, 450, 1700], [0], [1150, 600, 1150]]), some ([["邪心英雄 暗黑地魔"], ["冰", "食人虫", "巨斧袭击者"], [], [],
      ["红色独眼巨人", "岩石巨兵", "暗黑融合"], ["巨斧袭击者"], [], []], [[8000, 6600], [3100], [800, 450, 1700], [0], [1200, 600,
      1150]]), some ([["邪心英雄 暗黑地魔"], ["冰", "巨斧袭击者", "巨斧袭击者"], [], [], ["红色独眼巨人", "岩石巨兵", "暗黑融合"], ["食人虫"], [],
      []], [[8000, 5350], [3100], [800, 1700, 1700], [0], [1200, 1150, 1150]]), some ([["邪心英雄 暗黑地魔"], ["巨斧袭击者",
      "巨斧袭击者"], [], [], ["红色独眼巨人", "岩石巨兵", "暗黑融合"], ["冰", "食人虫"], [], []], [[8000, 8000], [3100], [1700, 1700],
      [0], [1150, 1150]]), none, some ([["邪心英雄 暗黑地魔"], ["冰", "巨斧袭击者", "食人虫", "巨斧袭击者"], [], [], ["岩石巨兵", "恶魔召唤",
      "暗黑融合"], [], [], []], [[8000, 8000], [3800], [800, 1700, 450, 1700], [0], [1200, 1150, 600, 1150]]),
      some ([["邪心英雄 暗黑地魔"], ["冰", "巨斧袭击者", "食人虫", "巨斧袭击者"], [], [], ["突进", "岩石巨兵", "恶魔召唤", "暗黑融合"], [], [], []],
      [[8000, 8000], [3800], [800, 1700, 450, 1700], [0], [1200, 1150, 600, 1150]]), none, none, none, none,
      none, some ([["邪心英雄 暗黑地魔"], ["冰", "巨斧袭击者", "食人虫", "巨斧袭击者"], ["月之书", "太阳之书"], [], ["红色独眼巨人", "岩石巨兵",
      "暗黑融合", "突进"], [], [], []], [[8000, 8000], [3800], [800, 1700, 450, 1700], [0], [1200, 1150, 600, 1150]]),
      some ([["邪心英雄 暗黑地魔"], ["冰", "巨斧袭击者", "食人虫", "巨斧袭击者"], [], [], ["红色独眼巨人", "岩石巨兵", "暗黑融合", "月之书", "太阳之书"],
      [], [], []], [[8000, 8000], [0], [800, 1700, 450, 1700], [0], [1200, 1150, 600, 1150]])] := by decide +kernel

/-! ## 残局 1007：命运英雄 神性人

自己手卡有巨斧袭击者（攻 1700）和旋风，卡组有火球（500 伤害）和昼夜的大火灾（800 伤害），墓地有命运英雄 神性人和命运英雄 扣杀人，场上有命运英雄 神性人（攻 1600；攻击宣言时，
可以把对方场上 1 张表侧表示的魔法卡破坏，给与 500 伤害；自己手卡是 0 张的场合，可以把墓地的这张卡和另 1 只「命运英雄」怪兽除外，抽 2 张）。对方场上有守备表示的冰（守 1200），表侧表示的再生和海。

先用旋风破坏 1 张魔法卡，通常召唤巨斧袭击者，手卡就是 0 张了；把墓地的命运英雄 神性人和命运英雄 扣杀人除外，抽到火球和昼夜的大火灾，都发动。命运英雄 神性人向冰攻击，破坏剩下的魔法卡，巨斧袭击者直接攻击：
500 + 800 + 500 + 1700。手卡没有用完的话抽不了卡，只有 500 + 1700。 -/

def puzzle1007 (lp : Nat) : State :=
  State.setup
    { hand := [axeRaider, mysticalSpaceTyphoon], deck := [hinotama, ookazi],
      grave := [destinyHEROCelestial, destinyHERODunker], monsters := [destinyHEROCelestial.toMonster] }
    { lp, monsters := [hyo.toMonster .defense], spellTraps := [recycle.toFaceUp, umi.toFaceUp] }

theorem puzzle1007_line :
    (puzzle1007 3500).isLethal [.activate 1 (some (.spellTrap .opp 0)), .pass, .pass, .summon 0 [], .pass,
      .pass, .activateGrave 0 none [0], .pass, .pass, .activate 0 none, .pass, .pass, .activate 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .trigger 0 (some (.cards [⟨.opp, false, 0⟩])), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1007_wins : (puzzle1007 3500).Wins := by win_search

theorem puzzle1007_lp3501 : ¬ (puzzle1007 3501).Wins := by no_win_search

/-- 命运英雄 神性人：攻击宣言时，可以破坏对方场上 1 张表侧表示的魔法卡，给与 500 伤害；盖放的、陷阱卡、自己的魔法卡、怪兽不行。对方连锁旋风把那张卡破坏的话，没有伤害 -/
theorem puzzle1007_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let r := fun (i : Nat) (j : Option Nat) (t : Option Target) => [Action.attack i j, .trigger 0 t] ++ p ++ p;
    let k := destinyHEROCelestial.toMonster; let d := hyo.toMonster .defense; let n := umi.toFaceUp;
    let x := Action.activateSet 1 (some (.spellTrap .opp 0));
    let s := fun (e l : List SetCard) => State.setup
      { monsters := [k], spellTraps := e, deck := [umi] }
      { monsters := [d], spellTraps := l, deck := [hinotama] };
    [see (s [] [recycle.toFaceUp, n]) (b ++ r 0 (some 0) (some (.cards [⟨.opp, false, 0⟩]))),
      see (s [] [recycle.toFaceUp, n]) (b ++ r 0 (some 0) (some (.cards [⟨.opp, false, 1⟩]))),
      see (s [] [n]) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [] [n.card.toSet]) (b ++ [.attack 0 (some 0), .trigger 0 (some (.cards [⟨.opp, false, 0⟩]))]),
      see (s [] [callOfTheHaunted.toFaceUp])
        (b ++ [.attack 0 (some 0), .trigger 0 (some (.cards [⟨.opp, false, 0⟩]))]),
      see (s [n] [n]) (b ++ [.attack 0 (some 0), .trigger 0 (some (.cards [⟨.mine, false, 0⟩]))]),
      see (s [] [n]) (b ++ [.attack 0 (some 0), .trigger 0 (some (.cards [⟨.opp, true, 0⟩]))]),
      see (s [] [n, mysticalSpaceTyphoon.toSet])
        (b ++ [.attack 0 (some 0), .trigger 0 (some (.cards [⟨.opp, false, 0⟩])), x] ++ p ++ p)] =
    [some ([["命运英雄 神性人"], [], [], [], [], ["再生", "冰"], [], ["海"]], [[8000, 7500], [1600], [], [1400], []]),
      some ([["命运英雄 神性人"], [], [], [], [], ["海", "冰"], [], ["再生"]], [[8000, 7500], [1600], [], [1400], []]),
      some ([["命运英雄 神性人"], [], [], [], [], ["冰"], [], ["海"]], [[8000, 8000], [1600], [], [1400], []]), none,
      none, none, none, some ([["命运英雄 神性人"], [], [], [], [], ["海", "旋风", "冰"], [], []], [[8000, 8000], [1600],
      [], [1400], []])] := by decide +kernel

/-- 命运英雄 神性人：自己手卡是 0 张时，把墓地的这张卡和另 1 只「命运英雄」怪兽（同名的也行）除外，抽 2 张；有手卡、墓地没有另 1 只「命运英雄」怪兽、这张卡是这回合送去墓地的话不行；1 回合只能用 1 次，
另 1 张也不行 -/
theorem puzzle1007_draw_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := destinyHEROCelestial; let u := destinyHERODunker;
    let q := fun (i : Nat) (l : List Nat) => [Action.activateGrave i none l] ++ p;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [umi, hyo, recycle, hinotama, axeRaider] }
        { deck := [hinotama] };
    [see (s [] [k, u] []) (q 0 [0]), see (s [] [u, k, k] []) (q 1 [1]),
      see (s [] [hyo, k, u] []) [.activateGrave 1 none [0]], see (s [] [k] []) [.activateGrave 0 none [0]],
      see (s [umi] [k, u] []) [.activateGrave 0 none [0]],
      see (s [hinotama] [k, u] []) ([.activate 0 none] ++ p ++ q 0 [0]),
      see (s [] [k, u, k, u] []) (q 0 [0] ++ [.activate 0 none] ++ p ++ [.summon 0 []]
        ++ p ++ [.activateGrave 0 none [0]]),
      see (s [offeringsToTheDoomed] [u] [k.toMonster]) ([.activate 0 (some (.monster .mine 0))] ++ p),
      see (s [offeringsToTheDoomed] [u] [k.toMonster])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ [.activateGrave 1 none [0]])] =
    [some ([[], [], ["海", "冰"], [], [], [], [], [], ["再生", "火球", "巨斧袭击者"], ["火球"], ["命运英雄 神性人", "命运英雄 扣杀人"],
      []], [[8000, 8000], [], [], [], []]), some ([[], [], ["海", "冰"], [], ["命运英雄 扣杀人"], [], [], [], ["再生",
      "火球", "巨斧袭击者"], ["火球"], ["命运英雄 神性人", "命运英雄 神性人"], []], [[8000, 8000], [], [], [], []]), none, none, none,
      some ([[], [], ["海", "冰"], [], ["火球"], [], [], [], ["再生", "火球", "巨斧袭击者"], ["火球"], ["命运英雄 神性人",
      "命运英雄 扣杀人"], []], [[8000, 7500], [], [], [], []]), none, some ([[], [], [], [], ["命运英雄 扣杀人", "命运英雄 神性人",
      "给死者的供物"], [], [], [], ["海", "冰", "再生", "火球", "巨斧袭击者"], ["火球"], [], []], [[8000, 8000], [], [], [], []]),
      none] := by decide +kernel

/-! ## 残局 1008：亚马逊王女

自己手卡有亚马逊王女（攻 1200；召唤成功的场合，可以把 1 张「亚马逊」魔法·陷阱卡加入手卡；攻击宣言时，可以把这张卡以外的自己的手卡·场上 1 张卡送去墓地，从卡组把 1 只「亚马逊」怪兽守备表示特殊召唤），卡组有亚马逊诅咒师
（自己场上 1 只「亚马逊」怪兽和对方场上 1 只怪兽的原本攻击力直到回合结束时交换）、亚马逊的斗志、亚马逊射手（攻 1400；把自己场上 2 只怪兽解放，给与 1200 伤害）和亚马逊女王（攻 2400），场上有亚马逊格斗战士
（攻 1500）。对方场上有古代的机械巨人（攻 3000）。

通常召唤亚马逊王女，把亚马逊诅咒师加入手卡，让亚马逊王女和古代的机械巨人的原本攻击力交换。亚马逊格斗战士打倒古代的机械巨人（1500 − 1200），亚马逊王女直接攻击，宣言时把亚马逊格斗战士送去墓地，特殊召唤亚马逊射手，
主要阶段 2 把 2 只怪兽解放：300 + 3000 + 1200。特殊召唤亚马逊女王的话，它是守备表示，只有 300 + 3000。 -/

def puzzle1008 (lp : Nat) : State :=
  State.setup
    { hand := [amazonessPrincess],
      deck := [amazonessSpellcaster, amazonessFightingSpirit, amazonessArcher, amazonessQueen],
      monsters := [amazonessFighter.toMonster] }
    { lp, monsters := [ancientGearGolem.toMonster] }

theorem puzzle1008_line :
    (puzzle1008 4500).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .activate 0 (some (.duo { on := [⟨.mine, true, 1⟩] } { on := [⟨.opp, true, 0⟩] })), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none,
      .trigger 0 none [0], .pass, .pass, .choose (some (.deck 1 true)), .pass, .pass, .toMain2,
      .ignite 1 [0, 1] none, .pass, .pass] = true := by decide +kernel

theorem puzzle1008_wins : (puzzle1008 4500).Wins := by win_search

theorem puzzle1008_lp4501 : ¬ (puzzle1008 4501).Wins := by no_win_search

/-- 亚马逊王女：召唤·特殊召唤成功时，可以从卡组把 1 张「亚马逊」魔法·陷阱卡加入手卡，怪兽、别的魔法卡不行，卡组没有的话不能发动；1 回合只能用 1 次，另 1 张也不行 -/
theorem puzzle1008_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := amazonessPrincess; let e := [umi, amazonessFightingSpirit, amazonessQueen, amazonessSpellcaster, k];
    let n := [Action.summon 0 []]; let t := [Action.trigger 0 none] ++ p;
    let s := fun (h g e : List Card) => State.setup { hand := h, grave := g, deck := e } { deck := [hinotama] };
    let w := fun (j : Nat) => [Action.choose (some (.deck j false))];
    [see (s [k] [] e) (n ++ t ++ w 1), see (s [k] [] e) (n ++ t ++ w 3), see (s [k] [] e) (n ++ t ++ w 2),
      see (s [k] [] e) (n ++ t ++ w 0), see (s [k] [] e) (n ++ [.pass]),
      see (s [k] [] [umi, amazonessQueen]) (n ++ [.trigger 0 none]),
      see (s [monsterReborn] [k] e) ([.activate 0 (some (.grave .mine 0))] ++ p ++ t ++ w 1),
      see (s [k, monsterReborn] [k] e) (n ++ t ++ w 1 ++ [.activate 0 (some (.grave .mine 0))]
        ++ p ++ [.trigger 0 none]),
      see (s [k, monsterReborn] [k] e) (n ++ t ++ w 1 ++ [.activate 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["亚马逊王女"], [], ["亚马逊的斗志"], [], [], [], [], [], ["海", "亚马逊女王", "亚马逊诅咒师", "亚马逊王女"], ["火球"]], [[8000,
      8000], [1200], [], [900], []]), some ([["亚马逊王女"], [], ["亚马逊诅咒师"], [], [], [], [], [], ["海", "亚马逊的斗志",
      "亚马逊女王", "亚马逊王女"], ["火球"]], [[8000, 8000], [1200], [], [900], []]), none, none, some ([["亚马逊王女"], [], [],
      [], [], [], [], [], ["海", "亚马逊的斗志", "亚马逊女王", "亚马逊诅咒师", "亚马逊王女"], ["火球"]], [[8000, 8000], [1200], [],
      [900], []]), none, some ([["亚马逊王女"], [], ["亚马逊的斗志"], [], ["死者苏生"], [], [], [], ["海", "亚马逊女王", "亚马逊诅咒师",
      "亚马逊王女"], ["火球"]], [[8000, 8000], [1200], [], [900], []]), none, some ([["亚马逊王女", "亚马逊王女"], [],
      ["亚马逊的斗志"], [], ["死者苏生"], [], [], [], ["海", "亚马逊女王", "亚马逊诅咒师", "亚马逊王女"], ["火球"]], [[8000, 8000], [1200,
      1200], [], [900, 900], []])] := by decide +kernel

/-- 亚马逊王女：攻击宣言时，可以把这张卡以外的自己手卡·场上 1 张卡送去墓地（盖放的卡也行），从卡组把「亚马逊王女」以外的 1 只「亚马逊」怪兽守备表示特殊召唤，攻击表示、「亚马逊」以外的怪兽不行，
没有 1 回合 1 次的限制；怪兽区域没有空位的话，送去墓地的要是怪兽区域的怪兽 -/
theorem puzzle1008_attack_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := amazonessPrincess; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let r := fun (i : Nat) (c : List Nat) => [Action.attack i (some 0), .trigger 0 none c] ++ p;
    let w := fun (j : Nat) (f : Bool) => [Action.choose (some (.deck j f))];
    let s := fun (h : List Card) (m : List Monster) (l : List SetCard) (e : List Card) => State.setup
      { hand := h, monsters := m, spellTraps := l, deck := e } { monsters := [d], deck := [hinotama] };
      let e := [k, amazonessQueen, umi, amazonessPaladin, axeRaider]; let c := k.toMonster;
    [see (s [hyo] [c] [] e) (b ++ r 0 [2] ++ w 1 true ++ p),
      see (s [] [c] [umi.toSet] e) (b ++ r 0 [1] ++ w 3 true ++ p),
      see (s [] [c, y] [] e) (b ++ r 0 [4] ++ w 1 true ++ p),
      see (s [hyo, umi] [c] [] e) (b ++ r 0 [6] ++ w 1 true ++ p),
      see (s [] [c, y] [umi.toFaceUp] e) (b ++ r 0 [1] ++ w 1 true ++ p ++ a 1 0),
      see (s [] [c] [] e) (b ++ [.attack 0 (some 0), .trigger 0 none [0]]),
      see (s [hyo] [c] [] e) (b ++ r 0 [2] ++ w 1 false), see (s [hyo] [c] [] e) (b ++ r 0 [2] ++ w 0 true),
      see (s [hyo] [c] [] e) (b ++ r 0 [2] ++ w 4 true),
      see (s [hyo] [c] [] [k, umi]) (b ++ [.attack 0 (some 0), .trigger 0 none [2]]),
      see (s [hyo] [c] [] e) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [hyo] [c, y, y, y, y] [] e) (b ++ [.attack 0 (some 0), .trigger 0 none [2]]),
      see (s [hyo] [c, y, y, y, y] [] e) (b ++ r 0 [16] ++ w 1 true ++ p)] =
    [some ([["亚马逊王女", "亚马逊女王"], ["冰"], [], [], ["冰"], [], [], [], ["亚马逊王女", "海", "亚马逊圣战士", "巨斧袭击者"], ["火球"]],
      [[8000, 8000], [1200, 2400], [800], [900, 1800], [1200]]), some ([["亚马逊王女", "亚马逊圣战士"], ["冰"], [], [],
      ["海"], [], [], [], ["亚马逊王女", "亚马逊女王", "海", "巨斧袭击者"], ["火球"]], [[8000, 8000], [1200, 1900], [800], [900,
      300], [1200]]), some ([["亚马逊王女", "亚马逊女王"], ["冰"], [], [], ["巨斧袭击者"], [], [], [], ["亚马逊王女", "海", "亚马逊圣战士",
      "巨斧袭击者"], ["火球"]], [[8000, 8000], [1200, 2400], [800], [900, 1800], [1200]]), some ([["亚马逊王女", "亚马逊女王"],
      ["冰"], ["冰"], [], ["海"], [], [], [], ["亚马逊王女", "海", "亚马逊圣战士", "巨斧袭击者"], ["火球"]], [[8000, 8000], [1200,
      2400], [800], [900, 1800], [1200]]), some ([["亚马逊王女", "巨斧袭击者", "亚马逊女王"], [], [], [], ["海"], ["冰"], [], [],
      ["亚马逊王女", "海", "亚马逊圣战士", "巨斧袭击者"], ["火球"]], [[8000, 8000], [1200, 1700, 2400], [], [900, 1150, 1800],
      []]), none, none, none, none, none, some ([["亚马逊王女"], ["冰"], ["冰"], [], [], [], [], [], ["亚马逊王女", "亚马逊女王",
      "海", "亚马逊圣战士", "巨斧袭击者"], ["火球"]], [[8000, 8000], [1200], [800], [900], [1200]]), none, some ([["亚马逊王女",
      "巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "亚马逊女王"], ["冰"], ["冰"], [], ["巨斧袭击者"], [], [], [], ["亚马逊王女", "海", "亚马逊圣战士",
      "巨斧袭击者"], ["火球"]], [[8000, 8000], [1200, 1700, 1700, 1700, 2400], [800], [900, 1150, 1150, 1150, 1800],
      [1200]])] := by decide +kernel

/-! ## 残局 1009：锋利小鬼·链子、毛绒动物·狮子

自己手卡有闪电旋涡（丢弃 1 张手卡，对方场上的表侧表示怪兽全部破坏）和锋利小鬼·链子（从手卡·场上送去墓地的场合，可以把 1 张「魔玩具」卡加入手卡），卡组有魔玩具融合（把自己场上·墓地的素材除外，
融合召唤 1 只「魔玩具」怪兽）和锋利小鬼·链子，墓地有毛绒动物·猫，场上有毛绒动物·狮子（攻 1600；攻击宣言时，攻击力直到战斗阶段结束时上升 500），额外卡组有魔玩具·链绵羊（攻 2000；
素材是「锋利小鬼·链子」和「毛绒动物」怪兽）。对方场上有巨斧袭击者（攻 1700）和青眼白龙（攻 3000）。

丢弃锋利小鬼·链子来发动闪电旋涡，2 只怪兽都破坏，再把魔玩具融合加入手卡，把墓地的锋利小鬼·链子和毛绒动物·猫除外，融合召唤魔玩具·链绵羊，2 只直接攻击：2000 + 2100。通常召唤锋利小鬼·链子的话，闪电旋涡没有手卡可以丢弃，
毛绒动物·狮子打倒巨斧袭击者只有 400。 -/

def puzzle1009 (lp : Nat) : State :=
  State.setup
    { hand := [lightningVortex, edgeImpChain], deck := [frightfurFusion, edgeImpChain], grave := [fluffalCat],
      monsters := [fluffalLeo.toMonster], extra := [frightfurSheep] }
    { lp, monsters := [axeRaider.toMonster, blueEyesWhiteDragon.toMonster] }

theorem puzzle1009_line :
    (puzzle1009 4100).isLethal [.activate 0 none [0], .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .activate 0 none, .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main [1, 7])), .toBattle, .pass, .pass, .attack 0 none,
      .trigger 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1009_wins : (puzzle1009 4100).Wins := by win_search

theorem puzzle1009_lp4101 : ¬ (puzzle1009 4101).Wins := by no_win_search

/-- 锋利小鬼·链子：攻击宣言时，可以从卡组把 1 只「锋利小鬼·链子」加入手卡；从手卡·场上送去墓地的场合，可以从卡组把 1 张「魔玩具」卡加入手卡，从卡组送去墓地的不行。两个效果 1 回合合计只能用 1 次，另 1 张也不行 -/
theorem puzzle1009_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let k := edgeImpChain;
    let r := fun (i j : Nat) => [Action.attack i none, .trigger 0 none] ++ p ++ [.choose (some (.deck j false))] ++ p;
    let w := fun (j : Nat) => [Action.choose (some (.deck j false))]; let t := [Action.trigger 0 none] ++ p;
    let s := fun (h : List Card) (m : List Monster) (e : List Card) => State.setup
      { hand := h, monsters := m, deck := e } { deck := [hinotama] }; let e := [umi, k, frightfurFusion, k];
      let c := k.toMonster; let o := [Action.activate 0 (some (.monster .mine 0))] ++ p;
    [see (s [] [c] e) (b ++ r 0 1),
      see (s [] [c] [umi, frightfurFusion]) (b ++ [.attack 0 none, .trigger 0 none]),
      see (s [] [c] e) (b ++ [.attack 0 none, .pass] ++ p ++ p),
      see (s [] [c, c] e) (b ++ r 0 1 ++ [.attack 1 none, .trigger 0 none]),
      see (s [] [c, c] e) (b ++ r 0 1 ++ [.attack 1 none] ++ p ++ p),
      see (s [offeringsToTheDoomed] [c] e) (o ++ t ++ w 2),
      see (s [offeringsToTheDoomed] [c] [umi, k]) (o ++ [.trigger 0 none]),
      see (s [offeringsToTheDoomed] [c, c] e) (o ++ t ++ w 2 ++ b ++ [.attack 0 none, .trigger 0 none]),
      see (s [offeringsToTheDoomed] [c, c] e) (b ++ r 0 1 ++ [.activate 0 (some (.monster .mine 0))]
        ++ p ++ [.trigger 0 none]),
      see (s [foolishBurial] [] e) ([.activate 0 none] ++ p ++ [.choose (some (.deck 1 false))]),
      see (s [foolishBurial] [] e) ([.activate 0 none] ++ p ++ [.choose (some (.deck 1 false)), .trigger 0 none]),
      see (State.setup
        { hand := [lightningVortex, k], deck := e } { monsters := [axeRaider.toMonster], deck := [hinotama] })
        ([.activate 0 none [0]] ++ p ++ t ++ w 2)] =
    [some ([["锋利小鬼·链子"], [], ["锋利小鬼·链子"], [], [], [], [], [], ["海", "魔玩具融合", "锋利小鬼·链子"], ["火球"]], [[8000, 6800],
      [1200], [], [1800], []]), none, some ([["锋利小鬼·链子"], [], [], [], [], [], [], [], ["海", "锋利小鬼·链子", "魔玩具融合",
      "锋利小鬼·链子"], ["火球"]], [[8000, 6800], [1200], [], [1800], []]), none, some ([["锋利小鬼·链子", "锋利小鬼·链子"], [],
      ["锋利小鬼·链子"], [], [], [], [], [], ["海", "魔玩具融合", "锋利小鬼·链子"], ["火球"]], [[8000, 5600], [1200, 1200], [],
      [1800, 1800], []]), some ([[], [], ["魔玩具融合"], [], ["锋利小鬼·链子", "给死者的供物"], [], [], [], ["海", "锋利小鬼·链子",
      "锋利小鬼·链子"], ["火球"]], [[8000, 8000], [], [], [], []]), none, none, none, some ([[], [], [], [], ["锋利小鬼·链子",
      "愚蠢的埋葬"], [], [], [], ["海", "魔玩具融合", "锋利小鬼·链子"], ["火球"]], [[8000, 8000], [], [], [], []]), none,
      some ([[], [], ["魔玩具融合"], [], ["锋利小鬼·链子", "闪电旋涡"], ["巨斧袭击者"], [], [], ["海", "锋利小鬼·链子", "锋利小鬼·链子"],
      ["火球"]], [[8000, 8000], [], [], [], []])] := by decide +kernel

/-- 高速疾行机人 快刀乱破智游：和特殊召唤的怪兽（里侧守备表示的也行）进行战斗的伤害步骤开始时，可以让攻击力直到那次伤害步骤结束时变成 2 倍；和通常召唤的怪兽战斗、直接攻击的话不能发动 -/
theorem puzzle1009_puzzle_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let k := special hiSpeedroidPuzzle.toMonster .extra; let d := hyo.toMonster .defense;
    let y := axeRaider.toMonster;
    let r := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ [.trigger 0 none] ++ p ++ p;
    let s := fun (o : List Monster) => State.setup
      { monsters := [k], deck := [umi] } { monsters := o, deck := [hinotama] }; let v := special y .grave;
    [see (s [v]) (b ++ r 0 0), see (s [y]) (b ++ [.attack 0 (some 0)] ++ p ++ [.trigger 0 none]),
      see (s [v]) (b ++ [.attack 0 (some 0)] ++ p ++ [.pass] ++ p), see (s [special d .grave]) (b ++ r 0 0),
      see (s [{ special y .grave with pos := .faceDown }]) (b ++ r 0 0),
      see (s []) (b ++ [.attack 0 none] ++ p ++ [.trigger 0 none]),
      see (s [special blueEyesWhiteDragon.toMonster .grave]) (b ++ r 0 0)] =
    [some ([["高速疾行机人 快刀乱破智游"], [], [], [], [], ["巨斧袭击者"], [], []], [[8000, 7100], [1300], [], [1600], []]),
      none, some ([["高速疾行机人 快刀乱破智游"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [1300], [1700], [1600],
      [1150]]), some ([["高速疾行机人 快刀乱破智游"], [], [], [], [], ["冰"], [], []], [[8000, 8000], [1300], [], [1600],
      []]), some ([["高速疾行机人 快刀乱破智游"], [], [], [], [], ["巨斧袭击者"], [], []], [[8000, 8000], [1300], [], [1600],
      []]), none, some ([[], ["青眼白龙"], [], [], ["高速疾行机人 快刀乱破智游"], [], [], []], [[7600, 8000], [], [3000], [],
      [2500]])] := by decide +kernel

/-! ## 残局 1010：决斗融合、虚荣巨影

自己手卡有决斗融合（自己场上的融合怪兽和对方怪兽进行战斗的攻击宣言时，那只怪兽的攻击力直到伤害步骤结束时上升对方怪兽的攻击力数值）、虚荣巨影（怪兽的攻击宣言时，场上 1 只表侧表示怪兽的攻击力直到战斗阶段结束时上升 1000）和圣夜龙
（龙族），场上有龙骑士 盖亚（攻 2600，融合怪兽）和灵魂龙（攻 1000；进行战斗的自己的战斗步骤，可以把手卡 1 只龙族怪兽丢弃，攻击力·守备力直到战斗阶段结束时上升 1000）。对方场上有青眼白龙（攻 3000）。

龙骑士 盖亚向青眼白龙攻击，用决斗融合变成 5600；灵魂龙直接攻击，用虚荣巨影，再丢弃圣夜龙：2600 + 1000 + 1000 + 1000。用虚荣巨影让龙骑士 盖亚打倒青眼白龙的话，是 600 + 2000。 -/

def puzzle1010 (lp : Nat) : State :=
  State.setup
    { hand := [battleFusion, egoBoost, seiyaryu],
      monsters := [special gaiaTheDragonChampion.toMonster .extra, spiritRyu.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle1010_line :
    (puzzle1010 5600).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .activate 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .activate 0 (some (.monster .mine 1)), .pass, .quick 1 none [0], .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1010_wins : (puzzle1010 5600).Wins := by win_search

theorem puzzle1010_lp5601 : ¬ (puzzle1010 5601).Wins := by no_win_search

/-- 灵魂龙：自己的战斗步骤，这张卡攻击的时候，可以丢弃手卡 1 只龙族怪兽，攻击力·守备力直到战斗阶段结束时上升 1000，没有次数限制（后一次要连锁前一次），进入主要阶段 2 就消失；别的种族的怪兽不行，没有攻击、
别的怪兽攻击、不在战斗阶段的话不能发动 -/
theorem puzzle1010_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let k := spiritRyu.toMonster; let y := axeRaider.toMonster;
    let q := fun (l : List Nat) => [Action.quick 0 none l] ++ p; let u := lusterDragon;
    let v := [Action.attack 0 (some 0)];
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := [y], deck := [hinotama] };
    [see (s [u, hyo] [k]) (b ++ v ++ q [0] ++ p),
      see (s [u, u] [k]) (b ++ v ++ [.quick 0 none [0], .pass, .quick 0 none [0]] ++ p ++ p),
      see (s [u] [k]) (b ++ v ++ q [0] ++ p ++ [.toMain2]),
      see (s [u, hyo] [k]) (b ++ v ++ [.quick 0 none [1]]),
      see (s [u] [k]) (b ++ [.quick 0 none [0]]), see (s [u] [k]) [.quick 0 none [0]],
      see (s [u] [k, y]) (b ++ [.attack 1 (some 0), .quick 0 none [0]]), see (s [u] [k]) (b ++ v ++ p ++ p)] =
    [some ([["灵魂龙"], [], ["冰"], [], ["蓝宝石龙"], ["巨斧袭击者"], [], []], [[8000, 7700], [2000], [], [2000], []]),
      some ([["灵魂龙"], [], [], [], ["蓝宝石龙", "蓝宝石龙"], ["巨斧袭击者"], [], []], [[8000, 6700], [3000], [], [3000], []]),
      some ([["灵魂龙"], [], [], [], ["蓝宝石龙"], ["巨斧袭击者"], [], []], [[8000, 7700], [1000], [], [1000], []]), none,
      none, none, none, some ([[], ["巨斧袭击者"], ["蓝宝石龙"], [], ["灵魂龙"], [], [], []], [[7300, 8000], [], [1700], [],
      [1150]])] := by decide +kernel

/-- 英豪挑战者 斯巴达兵：对方怪兽攻击宣言时，可以选自己场上另 1 只「英豪」怪兽，攻击力直到战斗阶段结束时上升它的原本攻击力，1 回合 1 次；自己、别的系列的怪兽不能选；自己的怪兽攻击时不能发动 -/
theorem puzzle1010_spartan_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let k := heroicChallengerSpartan.toMonster; let y := axeRaider.toMonster;
    let u := heroicChallengerDoubleLance.toMonster;
    let a := fun (i j : Nat) (t : Target) => [Action.attack i (some j), .trigger 0 (some t)] ++ p ++ p;
    let s := fun (m o : List Monster) => State.setup
      { monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] }; let e := geminiElf.toMonster;
    [see (s [e, y] [k, u]) (b ++ a 0 0 (.monster .opp 1)),
      see (s [e, y] [k, u, u]) (b ++ [.attack 0 (some 1), .pass] ++ p ++ p ++ a 1 0 (.monster .opp 1)),
      see (s [e, y] [k, u, u])
        (b ++ a 0 1 (.monster .opp 2) ++ [.attack 1 (some 0), .trigger 0 (some (.monster .opp 1))]),
      see (s [e, y] [k, u]) (b ++ a 0 0 (.monster .opp 1) ++ [.toMain2]),
      see (s [e] [k, y]) (b ++ [.attack 0 (some 0), .trigger 0 (some (.monster .opp 1))]),
      see (s [e] [k, u]) (b ++ [.attack 0 (some 0), .trigger 0 (some (.monster .opp 0))]),
      see (s [e] [k, k]) (b ++ a 0 0 (.monster .opp 1)),
      see (s [k, u] [e]) (b ++ [.attack 0 (some 0), .trigger 0 (some (.monster .mine 1))]),
      see (s [e] [k, u]) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p)] =
    [some ([["巨斧袭击者"], ["英豪挑战者 斯巴达兵", "英豪挑战者 双长枪兵"], [], [], ["双生精灵"], [], [], []], [[6600, 8000], [1700],
      [3300, 1700], [1150], [1000, 900]]), some ([["双生精灵"], ["英豪挑战者 斯巴达兵", "英豪挑战者 双长枪兵"], [], [], ["巨斧袭击者"],
      ["英豪挑战者 双长枪兵"], [], []], [[6400, 7800], [1900], [3300, 1700], [900], [1000, 900]]), none,
      some ([["巨斧袭击者"], ["英豪挑战者 斯巴达兵", "英豪挑战者 双长枪兵"], [], [], ["双生精灵"], [], [], []], [[6600, 8000], [1700],
      [1600, 1700], [1150], [1000, 900]]), none, none, some ([["双生精灵"], ["英豪挑战者 斯巴达兵", "英豪挑战者 斯巴达兵"], [],
      [], [], [], [], []], [[8000, 8000], [1900], [3200, 1600], [900], [1000, 1000]]), none,
      some ([["双生精灵"], ["英豪挑战者 双长枪兵"], [], [], [], ["英豪挑战者 斯巴达兵"], [], []], [[8000, 7700], [1900], [1700],
      [900], [900]])] := by decide +kernel

/-- 虚荣巨影：攻击宣言时，场上 1 只表侧表示怪兽的攻击力直到战斗阶段结束时上升 1000，不是攻击宣言时不能发动。决斗融合：自己的融合怪兽和对方怪兽战斗的攻击宣言时，攻击力直到伤害步骤结束时上升对方怪兽的攻击力，
守备表示的也算，对方攻击时也行；别的怪兽战斗、直接攻击不能发动，1 回合只能发动 1 张 -/
theorem puzzle1010_brawl_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let k := special gaiaTheDragonChampion.toMonster .extra; let d := hyo.toMonster .defense;
    let y := axeRaider.toMonster; let q := fun (t : Option Target) => [Action.attack 0 (some 0), .activate 0 t] ++ p;
    let m := fun (i : Nat) => some (Target.monster .mine i); let z := blueEyesWhiteDragon.toMonster;
    let s := fun (h : List Card) (m o : List Monster) (l : List SetCard) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, spellTraps := l, deck := [hinotama] };
      let e := egoBoost; let g := battleFusion;
    [see (s [e] [y] [z] []) (b ++ q (m 0) ++ p), see (s [e] [y, d] [z] []) (b ++ q (m 1) ++ p),
      see (s [e] [y] [] []) (b ++ [.attack 0 none, .activate 0 (m 0)] ++ p ++ p ++ [.toMain2]),
      see (s [e] [y] [] []) (b ++ [.attack 0 none, .activate 0 (m 0)] ++ p ++ p),
      see (s [e] [y] [z] []) [.activate 0 (m 0)],
      see (s [g] [k] [z] []) (b ++ q none ++ p), see (s [g, g] [k] [z] []) (b ++ q none ++ [.activate 0 none]),
      see (s [g] [y] [z] []) (b ++ [.attack 0 (some 0), .activate 0 none]),
      see (s [g] [k] [] []) (b ++ [.attack 0 none, .activate 0 none]),
      see (s [g] [k] [d] []) (b ++ q none ++ p),
      see (s [g] [k] [axeRaider.toMonster .faceDown] []) (b ++ [.attack 0 (some 0), .activate 0 none]),
      see (s [] [z] [k] [g.toSet]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none] ++ p ++ p)] =
    [some ([[], ["青眼白龙"], [], [], ["虚荣巨影", "巨斧袭击者"], [], [], []], [[7700, 8000], [], [3000], [], [2500]]),
      some ([["冰"], ["青眼白龙"], [], [], ["虚荣巨影", "巨斧袭击者"], [], [], []], [[6700, 8000], [1800], [3000], [1200],
      [2500]]), some ([["巨斧袭击者"], [], [], [], ["虚荣巨影"], [], [], []], [[8000, 5300], [1700], [], [1150], []]),
      some ([["巨斧袭击者"], [], [], [], ["虚荣巨影"], [], [], []], [[8000, 5300], [2700], [], [1150], []]), none,
      some ([["龙骑士 盖亚"], [], [], [], ["决斗融合"], ["青眼白龙"], [], []], [[8000, 5400], [2600], [], [2100], []]), none,
      none, none, some ([["龙骑士 盖亚"], [], [], [], ["决斗融合"], ["冰"], [], []], [[8000, 8000], [2600], [], [2100],
      []]), some ([["龙骑士 盖亚"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [2600], [1700], [2100],
      [1150]]), some ([[], ["龙骑士 盖亚"], [], [], ["青眼白龙"], ["决斗融合"], [], []], [[5400, 8000], [], [2600], [],
      [2100]])] := by decide +kernel

/-- 反射光子流：自己场上表侧表示的龙族·光属性怪兽被攻击时，攻击力直到伤害步骤结束时上升攻击怪兽的攻击力，之后回到原来的数值；别的种族、别的属性、里侧表示的不行 -/
theorem puzzle1010_photon_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let k := seiyaryu.toMonster; let y := axeRaider.toMonster; let h := photonCurrent.toSet;
    let z := blueEyesWhiteDragon.toMonster; let u := [Action.attack 0 (some 0), .pass, .activateSet 0 none] ++ p;
    let s := fun (m o : List Monster) => State.setup
      { monsters := m, deck := [umi] } { monsters := o, spellTraps := [h], deck := [hinotama] };
    [see (s [y] [z]) (b ++ u ++ p), see (s [z] [k]) (b ++ u), see (s [z] [k]) (b ++ u ++ p),
      see (s [z] [lusterDragon.toMonster]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (s [z] [dunamesDarkWitch.toMonster]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (s [y] [seiyaryu.toMonster .faceDown]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (s [y] [blueEyesWhiteDragon.toMonster .defense]) (b ++ u ++ p)] =
    [some ([[], ["青眼白龙"], [], [], ["巨斧袭击者"], ["反射光子流"], [], []], [[5000, 8000], [], [3000], [], [2500]]),
      some ([["青眼白龙"], ["圣夜龙"], [], [], [], ["反射光子流"], [], []], [[8000, 8000], [3000], [5500], [2500], [2300]]),
      some ([[], ["圣夜龙"], [], [], ["青眼白龙"], ["反射光子流"], [], []], [[5500, 8000], [], [2500], [], [2300]]), none,
      none, none, some ([["巨斧袭击者"], ["青眼白龙"], [], [], [], ["反射光子流"], [], []], [[7200, 8000], [1700], [3000],
      [1150], [2500]])] := by decide +kernel

end YuGiOh.Puzzles
