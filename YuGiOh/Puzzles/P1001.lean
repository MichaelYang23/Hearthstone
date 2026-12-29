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

/-! ## 残局 1015 用到的替身：导入不了的「教导的圣女 艾克莉西娅」 -/

/-- 教导的圣女 艾克莉西娅（密码 60303688）的替身：「教导」怪兽，教导的神徒的效果要用。

导入不了（从额外卡组特殊召唤的怪兽在场上存在时从手卡特殊召唤，召唤·特殊召唤成功时检索「教导」卡，不会被和从额外卡组特殊召唤的
怪兽的战斗破坏），这里只写卡名和数值。 -/
def dogmatikaEcclesiaTheVirtuous : Card :=
  { name := "教导的圣女 艾克莉西娅",
    kind := .monster { level := 4, atk := 1500, dfn := 1500, race := .spellcaster, attr := .light },
    series := ["Dogmatika"] }

/-! ## 残局 1011：No.39 希望皇 霍普

自己手卡有禁忌的圣杯（1 只表侧表示怪兽的攻击力上升 400，效果无效），场上有青眼白龙（攻 3000）和神力女武神（攻 1800）。对方场上有带着 1 个超量素材的No.39 希望皇 霍普（攻 2500；怪兽的攻击宣言时，
可以把 1 个超量素材取除，让那次攻击无效；没有超量素材的状态被选择作为攻击对象的场合破坏）。

青眼白龙先向No.39 希望皇 霍普攻击。对方让攻击无效的话，它没有超量素材了，神力女武神向它攻击，它就自己破坏，之后神力女武神直接攻击：1800 + 400。对方不无效的话，青眼白龙打倒它就有 500，加起来更多。
先用禁忌的圣杯让No.39 希望皇 霍普的效果无效的话，它的攻击力变成 2900，只有 100 + 1800。 -/

def puzzle1011 (lp : Nat) : State :=
  State.setup
    { hand := [forbiddenChalice], monsters := [blueEyesWhiteDragon.toMonster, dunamesDarkWitch.toMonster] }
    { lp, monsters := [{ special number39Utopia.toMonster .extra with xyzMats := [(axeRaider, false)] }] }

theorem puzzle1011_line :
    (puzzle1011 2200).isLethal [.activate 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1011_wins : (puzzle1011 2200).Wins := by win_search

theorem puzzle1011_lp2201 : ¬ (puzzle1011 2201).Wins := by no_win_search

/-- No.39 希望皇 霍普：怪兽的攻击宣言时（自己的、对方的都行，不用是它自己进行战斗），可以把 1 个超量素材取除，让那次攻击无效；没有超量素材的话不能发动。没有超量素材的状态被选择作为攻击对象的场合必须发动，破坏；
还有超量素材、攻击别的怪兽、自己去攻击的场合不会破坏。破坏之后没有对方怪兽的话，可以重新直接攻击；连锁禁忌的圣杯的话效果无效。 -/
theorem puzzle1011_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let w := fun (i : Nat) (j : Option Nat) (t : Option Target) (c : List Nat) => [Action.attack i j, .trigger 0 t c]
      ++ p; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let u := fun (l : List Card) => { special number39Utopia.toMonster .extra with xyzMats := l.map (·, false) };
    let k := u [hyo, petitDragon]; let g := blueEyesWhiteDragon.toMonster;
    let x := Action.activate 0 (some (.monster .opp 0));
    let z := fun (i : Nat) => [Action.attack i (some 0), .trigger 0 none, .pass] ++ p;
    let s := fun (m o : List Monster) => State.setup
      { hand := [forbiddenChalice], monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [y] [k]) (b ++ w 0 (some 0) none [0]), see (s [y] [k]) (b ++ w 0 (some 0) none [1]),
      see (s [y] [k]) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [y] [k, d]) (b ++ w 0 (some 1) none [0]),
      see (s [k] [d]) (b ++ w 0 (some 0) none [0]), see (s [k] []) (b ++ w 0 none none [0]),
      see (s [g] [u []]) (b ++ z 0), see (s [g] [u []]) (b ++ z 0 ++ [.attack 0 none] ++ p ++ p),
      see (s [g] [u []]) (b ++ [.attack 0 (some 0), .pass]),
      see (s [g] [k]) (b ++ [.attack 0 (some 0), .pass, .trigger 0 none]),
      see (s [u []] [d]) (b ++ [.attack 0 (some 0), .trigger 0 none [0]]),
      see (s [u []] [d]) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [g, y] [u [hyo]]) (b ++ w 0 (some 0) none [0] ++ z 1),
      see (s [y] [k]) (b ++ [.attack 0 (some 0), .trigger 0 none [0], x] ++ p ++ p),
      see (s [y] [k, k]) (b ++ [.attack 0 (some 0), .trigger 0 none [0], .pass] ++ p),
      see (s [y] [u [], k]) (b ++ z 0 ++ [.pass]),
      see (s [y] [u [], k]) (b ++ [.attack 0 (some 0), .trigger 0 none, .trigger 1 none [0], .pass] ++ p),
      see (s [y] [u [], d]) (b ++ [.attack 0 (some 1), .pass] ++ p ++ p)] =
    [some ([["巨斧袭击者"], ["No.39 希望皇 霍普"], ["禁忌的圣杯"], [], [], ["冰"], [], []], [[8000, 8000], [1700], [2500],
      [1150], [2000]]), some ([["巨斧袭击者"], ["No.39 希望皇 霍普"], ["禁忌的圣杯"], [], [], ["小龙"], [], []], [[8000, 8000],
      [1700], [2500], [1150], [2000]]), some ([[], ["No.39 希望皇 霍普"], ["禁忌的圣杯"], [], ["巨斧袭击者"], [], [], []],
      [[7200, 8000], [], [2500], [], [2000]]), some ([["巨斧袭击者"], ["No.39 希望皇 霍普", "冰"], ["禁忌的圣杯"], [], [],
      ["冰"], [], []], [[8000, 8000], [1700], [2500, 800], [1150], [2000, 1200]]), some ([["No.39 希望皇 霍普"],
      ["冰"], ["禁忌的圣杯"], [], ["冰"], [], [], []], [[8000, 8000], [2500], [800], [2000], [1200]]),
      some ([["No.39 希望皇 霍普"], [], ["禁忌的圣杯"], [], ["冰"], [], [], []], [[8000, 8000], [2500], [], [2000], []]),
      some ([["青眼白龙"], [], ["禁忌的圣杯"], [], [], ["No.39 希望皇 霍普"], [], []], [[8000, 8000], [3000], [], [2500],
      []]), some ([["青眼白龙"], [], ["禁忌的圣杯"], [], [], ["No.39 希望皇 霍普"], [], []], [[8000, 5000], [3000], [],
      [2500], []]), none, none, none, some ([["No.39 希望皇 霍普"], [], ["禁忌的圣杯"], [], [], ["冰"], [], []], [[8000,
      8000], [2500], [], [2000], []]), some ([["青眼白龙", "巨斧袭击者"], [], ["禁忌的圣杯"], [], [], ["冰", "No.39 希望皇 霍普"],
      [], []], [[8000, 8000], [3000, 1700], [], [2500, 1150], []]), some ([[], ["No.39 希望皇 霍普"], [], [],
      ["禁忌的圣杯", "巨斧袭击者"], ["冰"], [], []], [[6800, 8000], [], [2900], [], [2000]]), some ([["巨斧袭击者"],
      ["No.39 希望皇 霍普", "No.39 希望皇 霍普"], ["禁忌的圣杯"], [], [], ["冰"], [], []], [[8000, 8000], [1700], [2500,
      2500], [1150], [2000, 2000]]), some ([["巨斧袭击者"], ["No.39 希望皇 霍普"], ["禁忌的圣杯"], [], [], ["No.39 希望皇 霍普"],
      [], []], [[8000, 8000], [1700], [2500], [1150], [2000]]), some ([["巨斧袭击者"], ["No.39 希望皇 霍普"], ["禁忌的圣杯"],
      [], [], ["冰", "No.39 希望皇 霍普"], [], []], [[8000, 8000], [1700], [2500], [1150], [2000]]),
      some ([["巨斧袭击者"], ["No.39 希望皇 霍普"], ["禁忌的圣杯"], [], [], ["冰"], [], []], [[8000, 8000], [1700], [2500],
      [1150], [2000]])] := by decide +kernel

/-- No.39 希望皇 霍普：用 2 只 4 星怪兽超量召唤，取除哪个素材都行，不取除的话普通地战斗；有 3 星怪兽、用 3 只怪兽都不行。 -/
theorem puzzle1011_xyz_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let w := fun (i : Nat) (j : Option Nat) (t : Option Target) (c : List Nat) => [Action.attack i j, .trigger 0 t c]
      ++ p; let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := opticlops.toMonster;
    let s := fun (m : List Monster) => State.setup
      { monsters := m, extra := [number39Utopia], deck := [umi] } { monsters := [d], deck := [hinotama] };
    [see (s [y, g]) ([.extraSummon 0 [0, 1] false] ++ p ++ b ++ w 0 (some 0) none [1]),
      see (s [y, g]) ([.extraSummon 0 [0, 1] false] ++ p ++ b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [y, hyo.toMonster]) [.extraSummon 0 [0, 1] false],
      see (s [y, g, y]) [.extraSummon 0 [0, 1, 2] false]] =
    [some ([["No.39 希望皇 霍普"], ["冰"], [], [], ["红色独眼巨人"], [], [], []], [[8000, 8000], [2500], [800], [2000],
      [1200]]), some ([["No.39 希望皇 霍普"], [], [], [], [], ["冰"], [], []], [[8000, 8000], [2500], [], [2000],
      []]), none, none] := by decide +kernel

/-! ## 残局 1012：连接栗子球

自己场上有青眼白龙（攻 3000）、巨斧袭击者（攻 1700）和太古之壶（攻 400，1 星），墓地有连接栗子球（攻 300；这张卡在墓地存在的场合，自己·对方回合可以把自己场上 1 只 1 星怪兽解放，把这张卡特殊召唤）。
对方场上也有连接栗子球（对方怪兽的攻击宣言时，可以把这张卡解放，让那只怪兽的攻击力直到回合结束时变成 0）。

太古之壶先向连接栗子球攻击。对方把它解放的话，攻击力变成 0 的只是太古之壶，再把太古之壶解放，把自己墓地的连接栗子球特殊召唤，3 只都直接攻击：3000 + 1700 + 300。在主要阶段就把连接栗子球特殊召唤的话，
它要用来对付对方的连接栗子球，只有 3000 + 1700。 -/

def puzzle1012 (lp : Nat) : State :=
  State.setup
    { monsters := [blueEyesWhiteDragon.toMonster, axeRaider.toMonster, ancientJar.toMonster],
      grave := [{ linkuriboh with proper := true }] }
    { lp, monsters := [special linkuriboh.toMonster .extra] }

theorem puzzle1012_line :
    (puzzle1012 5000).isLethal [.toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass, .pass,
      .activateGrave 0 (some (.grave .mine 1 (.col 0))) [8], .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1012_wins : (puzzle1012 5000).Wins := by win_search

theorem puzzle1012_lp5001 : ¬ (puzzle1012 5001).Wins := by no_win_search

/-- 连接栗子球：对方怪兽的攻击宣言时，可以把这张卡解放，那只怪兽的攻击力变成 0，不用是攻击对象。怪兽的数量变了，要重新选择攻击对象，也可以不攻击。直到回合结束时都是 0：再打别的怪兽会输，之后用突进只有 700，
先用突进的上升白费。自己的怪兽攻击、攻击力本来就是 0 的怪兽攻击的话不能发动。 -/
theorem puzzle1012_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let w := fun (i : Nat) (j : Option Nat) (t : Option Target) (c : List Nat) => [Action.attack i j, .trigger 0 t c]
      ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := { special linkuriboh.toMonster .extra with zone := .col 2 }; let d := hyo.toMonster .defense;
    let y := axeRaider.toMonster; let g := geminiElf.toMonster; let x := rushRecklessly;
    let r := w 0 (some 1) none [0] ++ [.attack 0 (some 0)] ++ p ++ p; let q := w 0 (some 1) none [0] ++ [.pass];
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [y] [k]) (b ++ w 0 (some 0) none [0]),
      see (s [] [y] [k]) (b ++ w 0 (some 0) none [0] ++ [.attack 0 none] ++ p ++ p),
      see (s [] [y] [k, g]) (b ++ r),
      see (s [] [y] [k, d]) (b ++ r), see (s [] [y] [k, d]) (b ++ [.attack 0 (some 1), .pass] ++ p ++ p),
      see (s [] [y] [k]) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [] [y] [k, d]) (b ++ q ++ [.toMain2]),
      see (s [x] [y] [k, d]) (b ++ q ++ [.toMain2, .activate 0 (some (.monster .mine 0))] ++ p),
      see (s [x] [y] [k, g]) ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ r),
      see (s [] [y, k] [d]) (b ++ [.attack 0 (some 0), .trigger 0 none [1]]),
      see (s [] [y, k] [d]) (b ++ a 0 0),
      see (s [] [thousandEyesIdol.toMonster] [k, d]) (b ++ [.attack 0 (some 1), .trigger 0 none [0]]),
      see (s [] [thousandEyesIdol.toMonster] [k, d]) (b ++ a 0 1),
      see (s [] [y, opticlops.toMonster] [k, d]) (b ++ q ++ a 1 0)] =
    [some ([["巨斧袭击者"], [], [], [], [], ["连接栗子球"], [], []], [[8000, 8000], [0], [], [1150], []]),
      some ([["巨斧袭击者"], [], [], [], [], ["连接栗子球"], [], []], [[8000, 8000], [0], [], [1150], []]), some ([[],
      ["双生精灵"], [], [], ["巨斧袭击者"], ["连接栗子球"], [], []], [[6100, 8000], [], [1900], [], [900]]), some ([["巨斧袭击者"],
      ["冰"], [], [], [], ["连接栗子球"], [], []], [[6800, 8000], [0], [800], [1150], [1200]]), some ([["巨斧袭击者"],
      ["连接栗子球"], [], [], [], ["冰"], [], []], [[8000, 8000], [1700], [300], [1150], [0]]), some ([["巨斧袭击者"], [],
      [], [], [], ["连接栗子球"], [], []], [[8000, 6600], [1700], [], [1150], []]), some ([["巨斧袭击者"], ["冰"], [], [],
      [], ["连接栗子球"], [], []], [[8000, 8000], [0], [800], [1150], [1200]]), some ([["巨斧袭击者"], ["冰"], [], [],
      ["突进"], ["连接栗子球"], [], []], [[8000, 8000], [700], [800], [1150], [1200]]), some ([[], ["双生精灵"], [], [],
      ["突进", "巨斧袭击者"], ["连接栗子球"], [], []], [[6100, 8000], [], [1900], [], [900]]), none, some ([["巨斧袭击者",
      "连接栗子球"], [], [], [], [], ["冰"], [], []], [[8000, 8000], [1700, 300], [], [1150, 0], []]), none,
      some ([["千眼邪教神"], ["连接栗子球", "冰"], [], [], [], [], [], []], [[8000, 8000], [0], [300, 800], [0], [0,
      1200]]), some ([["巨斧袭击者", "红色独眼巨人"], [], [], [], [], ["连接栗子球", "冰"], [], []], [[8000, 8000], [0, 1800],
      [], [1150, 1700], []])] := by decide +kernel

/-- 连接栗子球：在墓地的场合，可以把自己场上 1 只 1 星怪兽解放（里侧表示的也行），把这张卡特殊召唤，怪兽区域满了也行，因为解放空出了 1 格。只能特殊召唤这张卡自己，没有 1 星怪兽、不是正规召唤过的话不行，
1 回合只能用 1 次（按卡名算）。对方在自己的攻击宣言时也能用，攻击要重新选择对象。 -/
theorem puzzle1012_grave_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let k := { linkuriboh with proper := true };
    let g := fun (w : Side) (n : Nat) => some (Target.grave w n (.col 2)); let j := ancientJar.toMonster;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let f := ancientJar.toMonster .faceDown;
    let s := fun (l : List Card) (m : List Monster) => State.setup
      { grave := l, monsters := m, deck := [umi] } { monsters := [d], deck := [hinotama] };
      let q := fun (i n : Nat) (c : List Nat) => [Action.activateGrave i (g .mine n) c] ++ p;
    let o := fun (l : List Card) (m : List Monster) => State.setup
      { monsters := [y], deck := [umi] } { grave := l, monsters := m, deck := [hinotama] };
      let r := fun (n : Nat) => [Action.attack 0 (some 0), .pass, .activateGrave 0 (g .opp n) [0]] ++ p;
    [see (s [k] [j]) (q 0 1 [0]), see (s [k] [j]) (q 0 1 [0] ++ b ++ [.attack 0 (some 0)] ++ p ++ p),
      see (s [umi, k] [y, j]) (q 1 2 [4]), see (s [k] [f]) (q 0 1 [0]), see (s [k] [j, y, y, y, y]) (q 0 1 [0]),
      see (s [k, k] [j, j]) (q 0 2 [0]),
      see (s [k] [j]) [.activateGrave 0 (g .mine 0) [0]], see (s [k] [j]) [.activateGrave 0 none [0]],
      see (s [k] [y]) [.activateGrave 0 (g .mine 1) [0]],
      see (s [linkuriboh] [j]) [.activateGrave 0 (g .mine 1) [0]],
      see (s [k, k] [j, j]) (q 0 2 [0] ++ [.activateGrave 0 (g .mine 2) [0]]),
      see (s [y.toCard, k] [j]) [.activateGrave 1 (g .mine 0) [0]],
      see (o [k] [j]) (b ++ r 1), see (o [k] [j]) (b ++ r 1 ++ [.attack 0 (some 0)] ++ p ++ p),
      see (o [k] [d, j]) (b ++ [.attack 0 (some 0), .pass, .activateGrave 0 (g .opp 1) [4]]
        ++ p ++ [.attack 0 (some 0)] ++ p ++ p), see (o [k] [j]) (b ++ r 0)] =
    [some ([["连接栗子球"], ["冰"], [], [], ["太古之壶"], [], [], []], [[8000, 8000], [300], [800], [0], [1200]]),
      some ([["连接栗子球"], ["冰"], [], [], ["太古之壶"], [], [], []], [[7100, 8000], [300], [800], [0], [1200]]),
      some ([["巨斧袭击者", "连接栗子球"], ["冰"], [], [], ["海", "太古之壶"], [], [], []], [[8000, 8000], [1700, 300], [800],
      [1150, 0], [1200]]), some ([["连接栗子球"], ["冰"], [], [], ["太古之壶"], [], [], []], [[8000, 8000], [300], [800],
      [0], [1200]]), some ([["巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "连接栗子球"], ["冰"], [], [], ["太古之壶"], [], [], []],
      [[8000, 8000], [1700, 1700, 1700, 1700, 300], [800], [1150, 1150, 1150, 1150, 0], [1200]]),
      some ([["太古之壶", "连接栗子球"], ["冰"], [], [], ["连接栗子球", "太古之壶"], [], [], []], [[8000, 8000], [400, 300], [800],
      [200, 0], [1200]]), none, none, none, none, none, none, some ([["巨斧袭击者"], ["连接栗子球"], [], [], [], ["太古之壶"],
      [], []], [[8000, 8000], [1700], [300], [1150], [0]]), some ([["巨斧袭击者"], [], [], [], [], ["太古之壶", "连接栗子球"],
      [], []], [[8000, 6600], [1700], [], [1150], []]), some ([["巨斧袭击者"], ["连接栗子球"], [], [], [], ["太古之壶", "冰"],
      [], []], [[8000, 8000], [1700], [300], [1150], [0]]), none] := by decide +kernel

/-- 连接栗子球：用 1 只 1 星怪兽连接召唤，2 星怪兽、2 只怪兽、里侧表示的怪兽都不行。 -/
theorem puzzle1012_link_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := linkuriboh; let d := hyo.toMonster .defense;
    let s := fun (m : List Monster) => State.setup
      { monsters := m, extra := [k], deck := [umi] } { monsters := [d], deck := [hinotama] };
      let e := fun (l : List Nat) => [Action.extraSummon 0 l false (.emz false)];
    [see (s [ancientJar.toMonster]) (e [0] ++ p),
      see (s [ancientJar.toMonster]) (e [0] ++ p ++ [.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ p),
      see (s [petitDragon.toMonster]) (e [0]), see (s [ancientJar.toMonster, bunilla.toMonster]) (e [0, 1]),
      see (s [ancientJar.toMonster .faceDown]) (e [0])] =
    [some ([["连接栗子球"], ["冰"], [], [], ["太古之壶"], [], [], []], [[8000, 8000], [300], [800], [0], [1200]]),
      some ([["连接栗子球"], ["冰"], [], [], ["太古之壶"], [], [], []], [[7100, 8000], [300], [800], [0], [1200]]), none,
      none, none] := by decide +kernel

/-! ## 残局 1013：栗子圆

自己手卡有炸裂装甲和火球（500 伤害），场上有栗子圆（攻 300；1 回合 1 次，可以从手卡丢弃 1 张陷阱卡，让对方场上 1 只表侧表示怪兽的攻击力直到回合结束时下降 1500）和巨斧袭击者（攻 1700），还盖放着雷破
（丢弃 1 张手卡，场上 1 张卡破坏）。对方场上有青眼白龙（攻 3000）和牛头人（攻 1700）。

发动火球，丢弃炸裂装甲让牛头人的攻击力变成 200，巨斧袭击者打倒牛头人：500 + 1700 − 200。丢弃火球用雷破破坏青眼白龙的话，栗子圆可以直接攻击，是 1700 − 200 + 300。
让青眼白龙的攻击力变成 1500 的话，只有 500 + 1700 − 1500。 -/

def puzzle1013 (lp : Nat) : State :=
  State.setup
    { hand := [sakuretsuArmor, hinotama], monsters := [kuriboo.toMonster, axeRaider.toMonster],
      spellTraps := [raigekiBreak.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, battleOx.toMonster] }

theorem puzzle1013_line :
    (puzzle1013 2000).isLethal [.activate 1 none, .pass, .pass, .quick 0 (some (.monster .opp 1)) [0], .pass,
      .pass, .toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1013_wins : (puzzle1013 2000).Wins := by win_search

theorem puzzle1013_lp2001 : ¬ (puzzle1013 2001).Wins := by no_win_search

/-- 栗子圆：对方怪兽的攻击宣言时，把手卡的这张卡丢弃，从卡组把「栗子圆」以外的 1 只「栗子球」怪兽加入手卡，直接攻击的时候也行。没有次数限制，2 张可以一起发动。别的卡、「栗子圆」自己不能加入手卡，卡组里没有的话不能发动，
丢弃别的卡、什么也不丢弃不行，自己的怪兽攻击的时候不行。 -/
theorem puzzle1013_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let k := kuriboo; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let r := fun (c : Nat) (l : List Nat) => [Action.attack 0 (some 0), .trigger 0 none [c]]
      ++ p ++ l.map (fun n => Action.choose (some (.deck n false))); let e := [umi, k, kuriboh, wingedKuriboh];
    let s := fun (h : List Card) (e : List Card) => State.setup
      { monsters := [y], deck := [umi] } { hand := h, monsters := [d], deck := e };
    [see (s [k] e) (b ++ r 0 [2] ++ p), see (s [umi, k] e) (b ++ r 1 [3] ++ p),
      see (s [k] e) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [k, k] e) (b ++ [.attack 0 (some 0), .trigger 0 none [0], .trigger 0 none [0]]
        ++ p ++ [.choose (some (.deck 2 false)), .choose (some (.deck 2 false))] ++ p),
      see (s [k, k] e) (b ++ [.attack 0 (some 0), .trigger 0 none [0], .pass]
        ++ p ++ [.choose (some (.deck 2 false))] ++ p),
      see (State.setup
        { monsters := [y], deck := [umi] }
          { hand := [k], deck := e }) (b ++ [.attack 0 none, .trigger 0 none [0]]
            ++ p ++ [.choose (some (.deck 3 false))] ++ p),
      see (s [k] e) (b ++ r 0 [1]), see (s [k] e) (b ++ r 0 [0]),
      see (s [umi, k] e) (b ++ [.attack 0 (some 0), .trigger 0 none [0]]),
      see (s [k] [umi, k]) (b ++ [.attack 0 (some 0), .trigger 0 none [0]]),
      see (s [k] []) (b ++ [.attack 0 (some 0), .trigger 0 none [0]]),
      see (s [k] e) (b ++ [.attack 0 (some 0), .trigger 0 none []]),
      see (State.setup
        { hand := [k], monsters := [y], deck := e }
          { monsters := [d], deck := [hinotama] }) (b ++ [.attack 0 (some 0), .trigger 0 none [0]])] =
    [some ([["巨斧袭击者"], [], [], ["栗子球"], [], ["栗子圆", "冰"], [], [], ["海"], ["海", "栗子圆", "羽翼栗子球"]], [[8000, 8000],
      [1700], [], [1150], []]), some ([["巨斧袭击者"], [], [], ["海", "羽翼栗子球"], [], ["栗子圆", "冰"], [], [], ["海"], ["海",
      "栗子圆", "栗子球"]], [[8000, 8000], [1700], [], [1150], []]), some ([["巨斧袭击者"], [], [], ["栗子圆"], [], ["冰"], [],
      [], ["海"], ["海", "栗子圆", "栗子球", "羽翼栗子球"]], [[8000, 8000], [1700], [], [1150], []]), some ([["巨斧袭击者"], [],
      [], ["栗子球", "羽翼栗子球"], [], ["栗子圆", "栗子圆", "冰"], [], [], ["海"], ["海", "栗子圆"]], [[8000, 8000], [1700], [],
      [1150], []]), some ([["巨斧袭击者"], [], [], ["栗子圆", "栗子球"], [], ["栗子圆", "冰"], [], [], ["海"], ["海", "栗子圆",
      "羽翼栗子球"]], [[8000, 8000], [1700], [], [1150], []]), some ([["巨斧袭击者"], [], [], ["羽翼栗子球"], [], ["栗子圆"], [],
      [], ["海"], ["海", "栗子圆", "栗子球"]], [[8000, 6300], [1700], [], [1150], []]), none, none, none, none, none,
      none, none] := by decide +kernel

/-- 栗子圆：1 回合 1 次，从手卡丢弃 1 张陷阱卡，对方场上 1 只表侧表示怪兽的攻击力直到回合结束时下降 1500；对方回合也能发动，这里是对方在自己的攻击宣言时发动。丢弃魔法卡、选择里侧表示的怪兽或者自己的怪兽不行。 -/
theorem puzzle1013_quick_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := kuriboo.toMonster; let y := axeRaider.toMonster;
    let q := fun (i c : Nat) => [Action.quick 0 (some (.monster .opp i)) [c]] ++ p;
    let o := [y, geminiElf.toMonster .faceDown];
    let s := fun (h : List Card) => State.setup
      { hand := h, monsters := [k, opticlops.toMonster], deck := [umi] }
      { monsters := o, deck := [hinotama] };
      let n := [sakuretsuArmor, umi, mirrorForce];
    let u := State.setup
      { monsters := [y], deck := [umi] }
      { hand := [umi, sakuretsuArmor], monsters := [k], deck := [hinotama] };
      let r := fun (c : Nat) => [Action.attack 0 (some 0), .pass, .quick 0 (some (.monster .mine 0)) [c]];
    [see (s n) (q 0 0), see (s n) (q 0 2 ++ b ++ a 0 0),
      see (s n) (q 0 0 ++ [.quick 0 (some (.monster .opp 0)) [1]]), see u (b ++ r 1 ++ p ++ p),
      see u (b ++ [.attack 0 (some 0)] ++ p ++ p),
      see (s n) [.quick 0 (some (.monster .opp 0)) [1]], see (s n) [.quick 0 (some (.monster .opp 1)) [0]],
      see (s n) [.quick 0 (some (.monster .mine 1)) [0]],
      see (s [umi]) [.quick 0 (some (.monster .opp 0)) [0]], see u (b ++ r 0)] =
    [some ([["栗子圆", "红色独眼巨人"], ["巨斧袭击者", "双生精灵"], ["海", "神圣防护罩 -反射镜力-"], [], ["炸裂装甲"], [], [], []], [[8000,
      8000], [300, 1800], [200, 1900], [200, 1700], [1150, 900]]), some ([["栗子圆", "红色独眼巨人"], ["双生精灵"], ["炸裂装甲",
      "海"], [], ["神圣防护罩 -反射镜力-"], ["巨斧袭击者"], [], []], [[8000, 7900], [300, 1800], [1900], [200, 1700], [900]]),
      none, some ([[], ["栗子圆"], [], ["海"], ["巨斧袭击者"], ["炸裂装甲"], [], []], [[7900, 8000], [], [300], [], [200]]),
      some ([["巨斧袭击者"], [], [], ["海", "炸裂装甲"], [], ["栗子圆"], [], []], [[8000, 6600], [1700], [], [1150], []]),
      none, none, none, none, none] := by decide +kernel

/-- 红莲镜：对方怪兽的攻击宣言时，把手卡的这张卡送去墓地，自己墓地 1 只恶魔族·炎属性怪兽加入手卡。水属性的、「红莲镜」、暗属性的恶魔族怪兽、对方墓地的都不行，1 回合只能用 1 次（按卡名算）。 -/
theorem puzzle1013_mirror_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let k := redMirror; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let g := [dokuroyaiba, hyo, k, opticlops];
    let r := fun (i : Nat) (t : Target) => [Action.attack i (some 0), .pass, .activate 0 (some t)];
    let s := fun (h g : List Card) => State.setup
      { monsters := [y, c7ColoredFish.toMonster], grave := [dokuroyaiba], deck := [umi] }
        { hand := h, grave := g, monsters := [axeRaider.toMonster .defense, d], deck := [hinotama] };
    [see (s [k] g) (b ++ r 0 (.grave .opp 0) ++ p ++ p), see (s [k] g) (b ++ [.attack 0 (some 0)] ++ p ++ p),
      see (s [k, k] g) (b ++ r 0 (.grave .opp 0) ++ p ++ p ++ r 1 (.grave .opp 3)),
      see (s [k, umi] (g ++ [redResonator])) (b ++ r 0 (.grave .opp 4) ++ p ++ p),
      see (s [k] g) (b ++ r 0 (.grave .opp 1)), see (s [k] g) (b ++ r 0 (.grave .opp 2)),
      see (s [k] g) (b ++ r 0 (.grave .opp 3)), see (s [k] g) (b ++ r 0 (.grave .mine 0)),
      see (s [k] [hyo]) (b ++ r 0 (.grave .opp 1)),
      see (s [k, k] g) (b ++ r 0 (.grave .opp 0) ++ p ++ p ++ r 1 (.grave .opp 0))] =
    [some ([["巨斧袭击者", "彩虹鱼"], ["冰"], [], ["死神回力镖"], ["死神回力镖"], ["冰", "红莲镜", "红色独眼巨人", "红莲镜", "巨斧袭击者"], [], []],
      [[8000, 8000], [1700, 1800], [800], [1150, 800], [1200]]), some ([["巨斧袭击者", "彩虹鱼"], ["冰"], [], ["红莲镜"],
      ["死神回力镖"], ["死神回力镖", "冰", "红莲镜", "红色独眼巨人", "巨斧袭击者"], [], []], [[8000, 8000], [1700, 1800], [800], [1150,
      800], [1200]]), none, some ([["巨斧袭击者", "彩虹鱼"], ["冰"], [], ["海", "红莲共鸣者"], ["死神回力镖"], ["死神回力镖", "冰", "红莲镜",
      "红色独眼巨人", "红莲镜", "巨斧袭击者"], [], []], [[8000, 8000], [1700, 1800], [800], [1150, 800], [1200]]), none, none,
      none, none, none, none] := by decide +kernel

/-- 红莲镜：在墓地存在，自己同调召唤成功的场合，可以加入手卡，不加入也行，1 回合只能用 1 次（按卡名算）。超量召唤、这个回合才送去墓地、在手卡、把同调怪兽用死者苏生特殊召唤的场合都不行。 -/
theorem puzzle1013_synchro_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let t := [Action.trigger 0 none] ++ p;
    let k := redMirror; let m := [fireAntAscator.toMonster, hyo.toMonster];
    let e := Action.extraSummon 0 [0, 1] false; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let s := fun (h g : List Card) (m : List Monster) (x : Card) => State.setup
      { hand := h, grave := g, monsters := m, extra := [x], deck := [umi, k] }
        { monsters := [d], deck := [hinotama] }; let c := gaiaKnightTheForceOfEarth;
    [see (s [] [k] m c) ([e] ++ t), see (s [] [k] m c) ([e, .pass] ++ p),
      see (s [] [k, k] m c) ([e] ++ t ++ [.trigger 0 none]), see (s [] [k, k] m c) ([e, .trigger 0 none] ++ p),
      see (s [] [k] [y, opticlops.toMonster] number39Utopia) [e, .trigger 0 none],
      see (s [foolishBurial] [] m c)
        ([.activate 0 none] ++ p ++ [.choose (some (.deck 1 false)), e, .trigger 0 none]),
      see (s [k] [] m c) [e, .trigger 0 none],
      see (s [monsterReborn] [k, { c with proper := true }] [] c)
        ([.activate 0 (some (.grave .mine 1))] ++ p ++ [.trigger 0 none])] =
    [some ([["大地之骑士 盖亚骑士"], ["冰"], ["红莲镜"], [], ["赤蚁", "冰"], [], [], []], [[8000, 8000], [2600], [800], [800],
      [1200]]), some ([["大地之骑士 盖亚骑士"], ["冰"], [], [], ["红莲镜", "赤蚁", "冰"], [], [], []], [[8000, 8000], [2600],
      [800], [800], [1200]]), none, some ([["大地之骑士 盖亚骑士"], ["冰"], ["红莲镜"], [], ["红莲镜", "赤蚁", "冰"], [], [], []],
      [[8000, 8000], [2600], [800], [800], [1200]]), none, none, none, none] := by decide +kernel

/-! ## 残局 1014：武神器-五百箇、武神器-真经津

自己剩下 1000 基本分，手卡有武神器-五百箇（自己场上的兽战士族「武神」怪兽被战斗破坏送去墓地时，把这张卡从手卡送去墓地，从卡组把 1 只「武神」怪兽特殊召唤）、武神器-真经津
（自己场上的「武神」怪兽被和对方怪兽的战斗破坏送去墓地时，把这张卡从手卡送去墓地，那只对方怪兽破坏）和突进（攻击力上升 700），场上有武神-倭（攻 1800，兽战士族）和巨斧袭击者（攻 1700），卡组有另 1 只武神-倭。
对方场上有青眼白龙（攻 3000）。

对武神-倭用突进，再向青眼白龙攻击，自己只受到 500 伤害；武神-倭被破坏，2 张武神器一起发动，青眼白龙破坏，从卡组把另 1 只武神-倭特殊召唤，剩下的都直接攻击：1800 + 1700。不用突进就攻击的话，
自己受到 1200 伤害，先输了。 -/

def puzzle1014 (lp : Nat) : State :=
  State.setup
    { lp := 1000, hand := [bujingiPavo, bujingiRaven, rushRecklessly],
      monsters := [bujinYamato.toMonster, axeRaider.toMonster], deck := [bujinYamato, umi] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle1014_line :
    (puzzle1014 3500).isLethal [.activate 2 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none [2], .trigger 0 none [2], .pass, .pass,
      .choose (some (.deck 0 false)), .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle1014_wins : (puzzle1014 3500).Wins := by win_search

theorem puzzle1014_lp3501 : ¬ (puzzle1014 3501).Wins := by no_win_search

/-- 武神器-五百箇：自己场上的兽战士族「武神」怪兽被战斗破坏送去墓地时（守备表示、里侧表示的也行，在自己的回合也行），把手卡的这张卡送去墓地，从卡组把 1 只「武神」怪兽特殊召唤，表示形式可以选。兽族的「武神」怪兽、
被效果破坏的场合、卡组里没有的场合不行，1 回合只能用 1 次（按卡名算）。 -/
theorem puzzle1014_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := bujingiPavo; let u := bujinYamato; let g := blueEyesWhiteDragon.toMonster;
    let e := [umi, bujingiQuilin, u, k];
    let r := fun (c n : Nat) => [Action.trigger 0 none [c]] ++ p ++ [.choose (some (.deck n false))];
    let y := axeRaider.toMonster;
    let z := [Action.trigger 0 none [2], .pass] ++ p ++ [.choose (some (.deck 2 false))];
    let s := fun (h : List Card) (o : List Monster) (e : List Card) => State.setup
      { hand := [soulTaker], monsters := [g, summonedSkull.toMonster], deck := [umi] }
        { hand := h, monsters := o, deck := e }; let v := u.toMonster;
    [see (s [k] [v] e) (b ++ a 0 0 ++ r 2 1), see (s [umi, k] [v] e) (b ++ a 0 0 ++ r 6 2),
      see (s [k] [u.toMonster .defense] e) (b ++ a 0 0 ++ r 2 3),
      see (s [k] [u.toMonster .faceDown] e) (b ++ a 0 0 ++ r 2 1),
      see (s [k] [v] e) (b ++ a 0 0 ++ [.trigger 0 none [2]] ++ p ++ [.choose (some (.deck 1 true))]),
      see (s [k] [v] e) (b ++ a 0 0 ++ [.pass] ++ p),
      see (s [k] [bujingiQuilin.toMonster] e) (b ++ a 0 0 ++ [.trigger 0 none [2]]),
      see (s [k] [v] e) ([.activate 0 (some (.monster .opp 0))] ++ p ++ [.trigger 0 none [2]]),
      see (s [k] [v] [umi, hyo]) (b ++ a 0 0 ++ [.trigger 0 none [2]]), see (s [k] [v] e) (b ++ a 0 0 ++ r 2 0),
      see (s [umi, k] [v] e) (b ++ a 0 0 ++ [.trigger 0 none [2]]),
      see (s [k, k] [v] e) (b ++ a 0 0 ++ z ++ a 1 0 ++ [.trigger 0 none [2]]),
      see (s [k, k] [v] e) (b ++ a 0 0 ++ z ++ a 1 0),
      see (State.setup
        { hand := [k], monsters := [v], deck := e }
        { monsters := [g], deck := [hinotama] }) (b ++ a 0 0 ++ r 2 1),
      see (s [k] [v, y, y, y, y] e) (b ++ a 0 0 ++ r 2 1)] =
    [some ([["青眼白龙", "恶魔召唤"], ["武神器-丛云"], ["灵魂捕获者"], [], [], ["武神-倭", "武神器-五百箇"], [], [], ["海"], ["海", "武神-倭",
      "武神器-五百箇"]], [[8000, 6800], [3000, 2500], [1600], [2500, 1200], [900]]), some ([["青眼白龙", "恶魔召唤"],
      ["武神-倭"], ["灵魂捕获者"], ["海"], [], ["武神-倭", "武神器-五百箇"], [], [], ["海"], ["海", "武神器-丛云", "武神器-五百箇"]], [[8000,
      6800], [3000, 2500], [1800], [2500, 1200], [200]]), some ([["青眼白龙", "恶魔召唤"], ["武神器-五百箇"], ["灵魂捕获者"], [],
      [], ["武神-倭", "武神器-五百箇"], [], [], ["海"], ["海", "武神器-丛云", "武神-倭"]], [[8000, 8000], [3000, 2500], [1700],
      [2500, 1200], [800]]), some ([["青眼白龙", "恶魔召唤"], ["武神器-丛云"], ["灵魂捕获者"], [], [], ["武神-倭", "武神器-五百箇"], [],
      [], ["海"], ["海", "武神-倭", "武神器-五百箇"]], [[8000, 8000], [3000, 2500], [1600], [2500, 1200], [900]]),
      some ([["青眼白龙", "恶魔召唤"], ["武神器-丛云"], ["灵魂捕获者"], [], [], ["武神-倭", "武神器-五百箇"], [], [], ["海"], ["海", "武神-倭",
      "武神器-五百箇"]], [[8000, 6800], [3000, 2500], [1600], [2500, 1200], [900]]), some ([["青眼白龙", "恶魔召唤"], [],
      ["灵魂捕获者"], ["武神器-五百箇"], [], ["武神-倭"], [], [], ["海"], ["海", "武神器-丛云", "武神-倭", "武神器-五百箇"]], [[8000, 6800],
      [3000, 2500], [], [2500, 1200], []]), none, none, none, none, none, none, some ([["青眼白龙", "恶魔召唤"], [],
      ["灵魂捕获者"], ["武神器-五百箇"], [], ["武神-倭", "武神器-五百箇", "武神-倭"], [], [], ["海"], ["海", "武神器-丛云", "武神器-五百箇"]],
      [[8000, 6100], [3000, 2500], [], [2500, 1200], []]), some ([["武神器-丛云"], ["青眼白龙"], [], [], ["武神-倭",
      "武神器-五百箇"], [], [], [], ["海", "武神-倭", "武神器-五百箇"], ["火球"]], [[6800, 8000], [1600], [3000], [900], [2500]]),
      some ([["青眼白龙", "恶魔召唤"], ["巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "武神器-丛云"], ["灵魂捕获者"], [], [], ["武神-倭",
      "武神器-五百箇"], [], [], ["海"], ["海", "武神-倭", "武神器-五百箇"]], [[8000, 6800], [3000, 2500], [1700, 1700, 1700,
      1700, 1600], [2500, 1200], [1150, 1150, 1150, 1150, 900]])] := by decide +kernel

/-- 武神器-真经津：自己场上的「武神」怪兽（不限种族）被和对方怪兽的战斗破坏送去墓地时，把手卡的这张卡送去墓地，破坏那只对方怪兽，在自己的回合也行。可以和武神器-五百箇一起发动，没有次数限制。别的怪兽被破坏、
那只对方怪兽也一起被战斗破坏的场合不行。 -/
theorem puzzle1014_raven_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := bujingiRaven; let u := bujinYamato; let g := blueEyesWhiteDragon.toMonster;
    let r := fun (c : Nat) => [Action.trigger 0 none [c]] ++ p; let y := axeRaider.toMonster; let v := u.toMonster;
    let s := fun (h : List Card) (o : List Monster) => State.setup
      { monsters := [g, dunamesDarkWitch.toMonster], deck := [umi] }
        { hand := h, monsters := o, deck := [umi, bujingiQuilin] };
    [see (s [k] [v]) (b ++ a 0 0 ++ r 2), see (s [umi, k] [bujingiQuilin.toMonster]) (b ++ a 1 0 ++ r 6),
      see (s [k] [u.toMonster .defense]) (b ++ a 0 0 ++ r 2), see (s [k] [v]) (b ++ a 0 0 ++ [.pass] ++ p),
      see (s [k] [v]) (b ++ a 0 0 ++ r 2 ++ [.attack 0 none] ++ p ++ p),
      see (s [bujingiPavo, k] [v]) (b ++ a 0 0 ++ [.trigger 0 none [2], .trigger 0 none [2]]
        ++ p ++ [.choose (some (.deck 1 false))]),
      see (s [k, bujingiPavo] [v]) (b ++ a 0 0 ++ [.trigger 1 none [6], .pass]
        ++ p ++ [.choose (some (.deck 1 false))]),
      see (s [k] [y]) (b ++ a 0 0 ++ [.trigger 0 none [2]]),
      see (s [k] [v]) (b ++ a 1 0 ++ [.trigger 0 none [2]]),
      see (s [umi, k] [v]) (b ++ a 0 0 ++ [.trigger 0 none [2]]),
      see (State.setup
        { hand := [k], monsters := [v], deck := [umi] }
        { monsters := [g], deck := [hinotama] }) (b ++ a 0 0 ++ r 2),
      see (s [k, k] [v]) (b ++ a 0 0 ++ [.trigger 0 none [2], .trigger 0 none [2]] ++ p)] =
    [some ([["神力女武神"], [], [], [], ["青眼白龙"], ["武神-倭", "武神器-真经津"], [], []], [[8000, 6800], [1800], [], [1050],
      []]), some ([["青眼白龙"], [], [], ["海"], ["神力女武神"], ["武神器-丛云", "武神器-真经津"], [], []], [[8000, 7800], [3000],
      [], [2500], []]), some ([["神力女武神"], [], [], [], ["青眼白龙"], ["武神-倭", "武神器-真经津"], [], []], [[8000, 8000],
      [1800], [], [1050], []]), some ([["青眼白龙", "神力女武神"], [], [], ["武神器-真经津"], [], ["武神-倭"], [], []], [[8000,
      6800], [3000, 1800], [], [2500, 1050], []]), some ([["神力女武神"], [], [], [], ["青眼白龙"], ["武神-倭", "武神器-真经津"],
      [], []], [[8000, 5000], [1800], [], [1050], []]), some ([["神力女武神"], ["武神器-丛云"], [], [], ["青眼白龙"], ["武神-倭",
      "武神器-五百箇", "武神器-真经津"], [], []], [[8000, 6800], [1800], [1600], [1050], [900]]), some ([["青眼白龙", "神力女武神"],
      ["武神器-丛云"], [], ["武神器-真经津"], [], ["武神-倭", "武神器-五百箇"], [], []], [[8000, 6800], [3000, 1800], [1600], [2500,
      1050], [900]]), none, none, none, some ([[], [], [], [], ["武神-倭", "武神器-真经津"], ["青眼白龙"], [], []], [[6800,
      8000], [], [], [], []]), some ([["神力女武神"], [], [], [], ["青眼白龙"], ["武神-倭", "武神器-真经津", "武神器-真经津"], [], []],
      [[8000, 6800], [1800], [], [1050], []])] := by decide +kernel

/-! ## 残局 1015：教导的神徒、牲祭怀抱的爆弹

自己手卡有教导的神徒（攻 2000；融合·同调·超量·连接怪兽被送去墓地的场合，可以把这张卡从手卡特殊召唤；从手卡特殊召唤的场合，可以把墓地 1 张「教导」卡加入手卡）、恶魔召唤（攻 2500，6 星）和给死者的供物
（1 只表侧表示怪兽破坏），场上有太古之壶（1 星），墓地有教导的圣女 艾克莉西娅（攻 1500），额外卡组有连接栗子球。对方盖放着牲祭怀抱的爆弹（上级召唤的对方怪兽的攻击宣言时，对方的表侧攻击表示怪兽全部破坏，
给与 1000 伤害）。

用太古之壶连接召唤连接栗子球，用给死者的供物把它破坏，教导的神徒从手卡特殊召唤，把教导的圣女 艾克莉西娅加入手卡，再通常召唤：2000 + 1500。把连接栗子球解放、上级召唤恶魔召唤的话，教导的神徒也能特殊召唤，但是恶魔召唤一攻击，
对方就发动牲祭怀抱的爆弹，只有教导的神徒的 2000。 -/

def puzzle1015 (lp : Nat) : State :=
  State.setup
    { hand := [dogmatikaAshiyan, summonedSkull, offeringsToTheDoomed],
      monsters := [ancientJar.toMonster], extra := [linkuriboh],
      grave := [dogmatikaEcclesiaTheVirtuous] }
    { lp, spellTraps := [blastHeldByATribute.toSet] }

theorem puzzle1015_line :
    (puzzle1015 3500).isLethal [.extraSummon 0 [0] false (.emz false), .pass, .pass,
      .activate 2 (some (.monster .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .summon 1 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1015_wins : (puzzle1015 3500).Wins := by win_search

theorem puzzle1015_lp3501 : ¬ (puzzle1015 3501).Wins := by no_win_search

/-- XX-剑士 富勒姆奈特：对方怪兽的攻击宣言时，可以让那次攻击无效，不用是它自己被攻击；只在表侧表示存在才有 1 次，2 只的话各有 1 次；连锁禁忌的圣杯的话效果无效。战斗破坏对方的守备表示怪兽的场合（里侧守备表示的也行），
可以把自己墓地 1 只 4 星以下的「X-剑士」怪兽特殊召唤，5 星的、别的怪兽不行；破坏攻击表示怪兽、自己的怪兽攻击的场合不行。 -/
theorem puzzle1015_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let w := fun (i : Nat) (j : Option Nat) (t : Option Target) (c : List Nat) => [Action.attack i j, .trigger 0 t c]
      ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := xXSaberFulhelmknight.toMonster; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let g := [xSaberAxel, xSaberWayne, hyo, xXSaberGarsem];
    let s := fun (m o : List Monster) => State.setup
      { hand := [forbiddenChalice], monsters := m, grave := g, deck := [umi] }
      { monsters := o, deck := [hinotama] };
      let f := c7ColoredFish.toMonster; let r := fun (i : Nat) => [Action.trigger 0 (some (.grave .mine i))];
    [see (s [y, f] [k, d]) (b ++ w 0 (some 1) none []),
      see (s [y, f] [k, d]) (b ++ w 0 (some 1) none [] ++ a 1 0),
      see (s [y, f] [k, d]) (b ++ [.attack 0 (some 1), .pass] ++ p ++ p ++ w 1 (some 0) none []),
      see (s [y, f] [k, k]) (b ++ [.attack 0 (some 1), .trigger 0 none, .pass] ++ p ++ w 1 (some 0) none []),
      see (s [y] [k, d])
        (b ++ [.attack 0 (some 1), .trigger 0 none, .activate 0 (some (.monster .opp 0))] ++ p ++ p),
      see (s [y, f] [k, d]) (b ++ w 0 (some 1) none [] ++ [.attack 1 (some 0), .trigger 0 none]),
      see (s [k] [petitDragon.toMonster]) (b ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s [k] [d]) (b ++ a 0 0 ++ r 0 ++ p), see (s [k] [hyo.toMonster .faceDown]) (b ++ a 0 0 ++ r 3 ++ p),
      see (s [k] [d]) (b ++ a 0 0 ++ [.pass] ++ p), see (s [k] [d]) (b ++ a 0 0 ++ r 1),
      see (s [k] [d]) (b ++ a 0 0 ++ r 2), see (s [k] [petitDragon.toMonster]) (b ++ a 0 0 ++ r 0)] =
    [some ([["巨斧袭击者", "彩虹鱼"], ["XX-剑士 富勒姆奈特", "冰"], ["禁忌的圣杯"], [], ["X-剑士 阿克塞尔", "X-剑士 韦恩", "冰", "XX-剑士 加尔塞姆"],
      [], [], []], [[8000, 8000], [1700, 1800], [1300, 800], [1150, 800], [1000, 1200]]), some ([["巨斧袭击者",
      "彩虹鱼"], ["冰"], ["禁忌的圣杯"], [], ["X-剑士 阿克塞尔", "X-剑士 韦恩", "冰", "XX-剑士 加尔塞姆"], ["XX-剑士 富勒姆奈特"], [], []],
      [[8000, 7500], [1700, 1800], [800], [1150, 800], [1200]]), some ([["巨斧袭击者", "彩虹鱼"], ["XX-剑士 富勒姆奈特"],
      ["禁忌的圣杯"], [], ["X-剑士 阿克塞尔", "X-剑士 韦恩", "冰", "XX-剑士 加尔塞姆"], ["冰"], [], []], [[8000, 8000], [1700, 1800],
      [1300], [1150, 800], [1000]]), some ([["巨斧袭击者", "彩虹鱼"], ["XX-剑士 富勒姆奈特", "XX-剑士 富勒姆奈特"], ["禁忌的圣杯"], [],
      ["X-剑士 阿克塞尔", "X-剑士 韦恩", "冰", "XX-剑士 加尔塞姆"], [], [], []], [[8000, 8000], [1700, 1800], [1300, 1300],
      [1150, 800], [1000, 1000]]), some ([["巨斧袭击者"], ["XX-剑士 富勒姆奈特"], [], [], ["X-剑士 阿克塞尔", "X-剑士 韦恩", "冰",
      "XX-剑士 加尔塞姆", "禁忌的圣杯"], ["冰"], [], []], [[8000, 8000], [1700], [1700], [1150], [1000]]), none, none,
      some ([["XX-剑士 富勒姆奈特", "X-剑士 阿克塞尔"], [], ["禁忌的圣杯"], [], ["X-剑士 韦恩", "冰", "XX-剑士 加尔塞姆"], ["冰"], [], []],
      [[8000, 8000], [1300, 400], [], [1000, 100], []]), some ([["XX-剑士 富勒姆奈特", "XX-剑士 加尔塞姆"], [], ["禁忌的圣杯"],
      [], ["X-剑士 阿克塞尔", "X-剑士 韦恩", "冰"], ["冰"], [], []], [[8000, 8000], [1300, 1800], [], [1000, 400], []]),
      some ([["XX-剑士 富勒姆奈特"], [], ["禁忌的圣杯"], [], ["X-剑士 阿克塞尔", "X-剑士 韦恩", "冰", "XX-剑士 加尔塞姆"], ["冰"], [], []],
      [[8000, 8000], [1300], [], [1000], []]), none, none, none] := by decide +kernel

/-- 教导的神徒：融合·同调·超量·连接怪兽被送去墓地的场合（哪一方的都行），可以把这张卡从手卡特殊召唤；从手卡特殊召唤的场合，可以把墓地 1 张别的「教导」卡加入手卡。主要卡组的怪兽被送去墓地的场合、
选择「教导的神徒」或者别的卡不行，1 回合只能特殊召唤 1 次（按卡名算）。 -/
theorem puzzle1015_ashiyan_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let t := [Action.trigger 0 none] ++ p;
    let k := dogmatikaAshiyan; let u := dogmatikaEcclesiaTheVirtuous; let y := axeRaider.toMonster;
    let c := fun (i : Nat) => [Action.activate 0 (some (.monster .opp i))] ++ p;
    let w := special gaiaKnightTheForceOfEarth.toMonster .extra;
    let m := [w, y] ++ [number39Utopia, linkuriboh, gaiaTheDragonChampion].map fun c => special c.toMonster .extra;
    let s := fun (h g : List Card) => State.setup
      { hand := offeringsToTheDoomed :: h, grave := g, deck := [umi] } { monsters := m, deck := [hinotama] };
      let g := some (Target.grave .mine 1);
    [see (s [k] []) (c 0 ++ [.trigger 0 none] ++ p), see (s [k] [umi, u]) (c 0 ++ t ++ [.trigger 0 g] ++ p),
      see (s [k] [umi, u]) (c 2 ++ t ++ [.trigger 0 g] ++ p), see (s [k] [umi, u]) (c 3 ++ t ++ [.pass] ++ p),
      see (s [k] []) (c 4 ++ t), see (s [k] []) (c 0 ++ [.pass] ++ p),
      see (s [k] []) (c 1 ++ [.trigger 0 none]), see (s [k] [umi, k]) (c 0 ++ t ++ [.trigger 0 g]),
      see (s [k] [umi, u]) (c 0 ++ t ++ [.trigger 0 (some (.grave .mine 0))]),
      see (s [k, offeringsToTheDoomed, k] []) (c 0 ++ t ++ [.pass] ++ p ++ [.activate 0 (some (.monster .opp 1))]
        ++ p ++ [.trigger 0 none]),
      see (s [k, offeringsToTheDoomed, k] []) (c 1 ++ [.activate 1 (some (.monster .opp 0))] ++ p ++ t)] =
    [some ([["教导的神徒"], ["巨斧袭击者", "No.39 希望皇 霍普", "连接栗子球", "龙骑士 盖亚"], [], [], ["给死者的供物"], ["大地之骑士 盖亚骑士"], [],
      []], [[8000, 8000], [2000], [1700, 2500, 300, 2600], [1500], [1150, 2000, 0, 2100]]), some ([["教导的神徒"],
      ["巨斧袭击者", "No.39 希望皇 霍普", "连接栗子球", "龙骑士 盖亚"], ["教导的圣女 艾克莉西娅"], [], ["海", "给死者的供物"], ["大地之骑士 盖亚骑士"], [],
      []], [[8000, 8000], [2000], [1700, 2500, 300, 2600], [1500], [1150, 2000, 0, 2100]]), some ([["教导的神徒"],
      ["大地之骑士 盖亚骑士", "巨斧袭击者", "连接栗子球", "龙骑士 盖亚"], ["教导的圣女 艾克莉西娅"], [], ["海", "给死者的供物"], ["No.39 希望皇 霍普"], [],
      []], [[8000, 8000], [2000], [2600, 1700, 300, 2600], [1500], [800, 1150, 0, 2100]]), some ([["教导的神徒"],
      ["大地之骑士 盖亚骑士", "巨斧袭击者", "No.39 希望皇 霍普", "龙骑士 盖亚"], [], [], ["海", "教导的圣女 艾克莉西娅", "给死者的供物"], ["连接栗子球"], [],
      []], [[8000, 8000], [2000], [2600, 1700, 2500, 2600], [1500], [800, 1150, 2000, 2100]]), some ([["教导的神徒"],
      ["大地之骑士 盖亚骑士", "巨斧袭击者", "No.39 希望皇 霍普", "连接栗子球"], [], [], ["给死者的供物"], ["龙骑士 盖亚"], [], []], [[8000, 8000],
      [2000], [2600, 1700, 2500, 300], [1500], [800, 1150, 2000, 0]]), some ([[], ["巨斧袭击者", "No.39 希望皇 霍普",
      "连接栗子球", "龙骑士 盖亚"], ["教导的神徒"], [], ["给死者的供物"], ["大地之骑士 盖亚骑士"], [], []], [[8000, 8000], [], [1700, 2500,
      300, 2600], [], [1150, 2000, 0, 2100]]), none, none, none, none, some ([["教导的神徒"], ["No.39 希望皇 霍普",
      "连接栗子球", "龙骑士 盖亚"], ["教导的神徒"], [], ["给死者的供物", "给死者的供物"], ["巨斧袭击者", "大地之骑士 盖亚骑士"], [], []], [[8000, 8000],
      [2000], [2500, 300, 2600], [1500], [2000, 0, 2100]])] := by decide +kernel

/-- 教导的神徒：对方怪兽的攻击宣言时，可以让自己场上的全部「教导」怪兽的攻击力上升 500，里侧表示的、别的怪兽不算，1 回合只能用 1 次（按卡名算），自己的怪兽攻击的时候不行，连锁月之书的话什么也不上升。 -/
theorem puzzle1015_raise_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let w := fun (i : Nat) (j : Option Nat) (t : Option Target) (c : List Nat) => [Action.attack i j, .trigger 0 t c]
      ++ p; let v := fun (i j : Nat) (t : Option Target) (c : List Nat) => w i (some j) t c ++ p;
      let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := dogmatikaAshiyan.toMonster; let u := dogmatikaEcclesiaTheVirtuous.toMonster;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := opticlops.toMonster;
    let s := fun (m o : List Monster) => State.setup
      { hand := [bookOfMoon], monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [y, g] [k, u, d]) (b ++ v 0 1 none []), see (s [y, g] [k, u, d]) (b ++ v 0 1 none [] ++ a 0 0),
      see (s [y, g] [k, u, d]) (b ++ [.attack 0 (some 1), .pass] ++ p ++ p),
      see (s [y, g] [k, dogmatikaEcclesiaTheVirtuous.toMonster .faceDown, d]) (b ++ v 0 2 none []),
      see (s [y, g] [k, u, d]) (b ++ v 0 2 none [] ++ [.attack 1 (some 1), .trigger 0 none]),
      see (s [k] [y]) (b ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s [y] [k, d]) (b ++ [.attack 0 (some 1), .trigger 0 none, .activate 0 (some (.monster .opp 0))]
        ++ p ++ p)] =
    [some ([["红色独眼巨人"], ["教导的神徒", "教导的圣女 艾克莉西娅", "冰"], ["月之书"], [], ["巨斧袭击者"], [], [], []], [[7700, 8000],
      [1800], [2500, 2000, 800], [1700], [1500, 1500, 1200]]), some ([[], ["教导的神徒", "教导的圣女 艾克莉西娅", "冰"],
      ["月之书"], [], ["巨斧袭击者", "红色独眼巨人"], [], [], []], [[7000, 8000], [], [2500, 2000, 800], [], [1500, 1500,
      1200]]), some ([["巨斧袭击者", "红色独眼巨人"], ["教导的神徒", "冰"], ["月之书"], [], [], ["教导的圣女 艾克莉西娅"], [], []], [[8000,
      7800], [1700, 1800], [2000, 800], [1150, 1700], [1500, 1200]]), some ([["巨斧袭击者", "红色独眼巨人"], ["教导的神徒",
      "教导的圣女 艾克莉西娅"], ["月之书"], [], [], ["冰"], [], []], [[8000, 8000], [1700, 1800], [2500, 1500], [1150, 1700],
      [1500, 1500]]), none, none, some ([["巨斧袭击者"], ["教导的神徒"], [], [], ["月之书"], ["冰"], [], []], [[8000, 8000],
      [1700], [2000], [1150], [1500]])] := by decide +kernel

/-! ## 残局 1016：海晶少女 石狗公

自己场上有海晶少女 紫红拟花鮨（攻 1200）、彩虹鱼（攻 1800）和白海豚（攻 500），都是水属性，额外卡组有海晶少女 石狗公（攻 2500，连接 3；素材是水属性怪兽 2 只以上；
可以把自己墓地 1 张别的「海晶少女」卡加入手卡）。对方场上有巨斧袭击者（攻 1700）。

用 3 只怪兽连接召唤海晶少女 石狗公来打倒巨斧袭击者，把墓地的海晶少女 紫红拟花鮨加入手卡，通常召唤之后直接攻击：2500 − 1700 + 1200。不连接召唤，彩虹鱼打倒巨斧袭击者的话，是 100 + 1200 + 500。 -/

def puzzle1016 (lp : Nat) : State :=
  State.setup
    { monsters := [marincessPascalus.toMonster, c7ColoredFish.toMonster, whiteDolphin.toMonster],
      extra := [marincessMarbledRock] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle1016_line :
    (puzzle1016 2000).isLethal [.extraSummon 0 [0, 1, 2] false (.emz false), .pass, .pass,
      .ignite 0 [] (some (.grave .mine 0)), .pass, .pass, .summon 0 [], .pass, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1016_wins : (puzzle1016 2000).Wins := by win_search

theorem puzzle1016_lp2001 : ¬ (puzzle1016 2001).Wins := by no_win_search

/-- 猿魔王 塞曼：对方怪兽的攻击宣言时，可以把手卡或者场上 1 只怪兽送去墓地，让攻击无效；场上里侧表示的怪兽、这张卡自己也行，没有次数限制，连锁禁忌的圣杯的话效果无效。魔法卡不行，什么也不送去墓地不行，自己攻击的时候不行。
这张卡攻击的场合，对方不能发动魔法·陷阱卡（攻击无力化）；别的怪兽攻击的话可以。 -/
theorem puzzle1016_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let w := fun (i : Nat) (j : Option Nat) (t : Option Target) (c : List Nat) => [Action.attack i j, .trigger 0 t c]
      ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := special zemanTheApeKing.toMonster .extra; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let g := c7ColoredFish.toMonster; let n := negateAttack.toSet;
    let s := fun (h : List Card) (o : List Monster) => State.setup
      { hand := [forbiddenChalice], monsters := [y, g], deck := [umi] }
        { hand := h, monsters := o, deck := [hinotama] };
    let u := State.setup
      { monsters := [k, y], deck := [umi] } { monsters := [d], spellTraps := [n], deck := [hinotama] };
    [see (s [petitDragon, umi] [k, d]) (b ++ w 0 (some 1) none [2]),
      see (s [petitDragon] [k, d]) (b ++ w 0 (some 1) none [4]),
      see (s [petitDragon] [k, d]) (b ++ w 0 (some 1) none [0]),
      see (s [] [k, axeRaider.toMonster .faceDown]) (b ++ w 0 (some 0) none [4]),
      see (s [petitDragon] [k, d]) (b ++ w 0 (some 1) none [2] ++ w 1 (some 0) none [4]),
      see (s [petitDragon] [k, d]) (b ++ [.attack 0 (some 1), .pass] ++ p ++ p),
      see (s [petitDragon] [k, d])
        (b ++ [.attack 0 (some 1), .trigger 0 none [2], .activate 0 (some (.monster .opp 0))] ++ p ++ p),
      see (s [petitDragon, umi] [k, d]) (b ++ [.attack 0 (some 1), .trigger 0 none [6]]),
      see (s [petitDragon] [k, d]) (b ++ [.attack 0 (some 1), .trigger 0 none]),
      see u (b ++ [.attack 0 (some 0), .trigger 0 none [4]]),
      see u (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none]), see u (b ++ a 0 0),
      see u (b ++ [.attack 1 (some 0), .pass, .activateSet 0 none] ++ p)] =
    [some ([["巨斧袭击者", "彩虹鱼"], ["猿魔王 塞曼", "冰"], ["禁忌的圣杯"], ["海"], [], ["小龙"], [], []], [[8000, 8000], [1700,
      1800], [2500, 800], [1150, 800], [1800, 1200]]), some ([["巨斧袭击者", "彩虹鱼"], ["猿魔王 塞曼"], ["禁忌的圣杯"], ["小龙"],
      [], ["冰"], [], []], [[8000, 8000], [1700, 1800], [2500], [1150, 800], [1800]]), some ([["巨斧袭击者", "彩虹鱼"],
      ["冰"], ["禁忌的圣杯"], ["小龙"], [], ["猿魔王 塞曼"], [], []], [[8000, 8000], [1700, 1800], [800], [1150, 800],
      [1200]]), some ([["巨斧袭击者", "彩虹鱼"], ["猿魔王 塞曼"], ["禁忌的圣杯"], [], [], ["巨斧袭击者"], [], []], [[8000, 8000],
      [1700, 1800], [2500], [1150, 800], [1800]]), some ([["巨斧袭击者", "彩虹鱼"], ["猿魔王 塞曼"], ["禁忌的圣杯"], [], [],
      ["小龙", "冰"], [], []], [[8000, 8000], [1700, 1800], [2500], [1150, 800], [1800]]), some ([["巨斧袭击者", "彩虹鱼"],
      ["猿魔王 塞曼"], ["禁忌的圣杯"], ["小龙"], [], ["冰"], [], []], [[8000, 8000], [1700, 1800], [2500], [1150, 800],
      [1800]]), some ([["巨斧袭击者", "彩虹鱼"], ["猿魔王 塞曼"], [], [], ["禁忌的圣杯"], ["小龙", "冰"], [], []], [[8000, 8000],
      [1700, 1800], [2900], [1150, 800], [1800]]), none, none, none, none, some ([["猿魔王 塞曼", "巨斧袭击者"], [], [],
      [], [], ["冰"], [], ["攻击无力化"]], [[8000, 8000], [2500, 1700], [], [1800, 1150], []]), some ([["猿魔王 塞曼",
      "巨斧袭击者"], ["冰"], [], [], [], ["攻击无力化"], [], []], [[8000, 8000], [2500, 1700], [800], [1800, 1150],
      [1200]])] := by decide +kernel

/-- 猿魔王 塞曼：用暗属性调整和 1 只兽族怪兽同调召唤，战士族怪兽、别的属性的调整、2 只兽族怪兽都不行。 -/
theorem puzzle1016_synchro_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := zemanTheApeKing; let u := darkResonator.toMonster; let v := greatAngus.toMonster;
    let e := fun (l : List Nat) => [Action.extraSummon 0 l false];
    let s := fun (m : List Monster) => State.setup
      { monsters := m, extra := [k], deck := [umi] } { deck := [hinotama] };
    [see (s [u, v]) (e [0, 1] ++ p), see (s [u, axeRaider.toMonster]) (e [0, 1]),
      see (s [fireAntAscator.toMonster, v]) (e [0, 1]),
      see (s [u, digBeak.toMonster, digBeak.toMonster]) (e [0, 1, 2])] =
    [some ([["猿魔王 塞曼"], [], [], [], ["暗黑共鸣者", "大型肉畜"], [], [], []], [[8000, 8000], [2500], [], [1800], []]),
      none, none, none] := by decide +kernel

/-- 海晶少女 石狗公：对方怪兽的攻击宣言时，把手卡 1 只「海晶少女」怪兽送去墓地，进行战斗的双方怪兽都不会被那次战斗破坏，自己不受战斗伤害（对方还是会受到），不用是这张卡自己进行战斗。只有那次战斗，之后的攻击要再发动，
没有次数限制，连锁禁忌的圣杯的话效果无效。别的卡、别的怪兽不行，自己的怪兽攻击的时候不行。 -/
theorem puzzle1016_truce_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let w := fun (i : Nat) (j : Option Nat) (t : Option Target) (c : List Nat) => [Action.attack i j, .trigger 0 t c]
      ++ p; let v := fun (i j : Nat) (t : Option Target) (c : List Nat) => w i (some j) t c ++ p;
    let k := { special marincessMarbledRock.toMonster .extra with zone := .col 2 }; let d := hyo.toMonster .defense;
    let y := axeRaider.toMonster; let g := geminiElf.toMonster; let h := marincessPascalus;
    let x := goblinAttackForce.toMonster;
    let s := fun (h : List Card) (o : List Monster) => State.setup
      { hand := [forbiddenChalice], monsters := [y, x], deck := [umi] }
        { hand := h, monsters := o, deck := [hinotama] };
    [see (s [h] [k, d]) (b ++ v 0 1 none [2]), see (s [umi, h] [k, hyo.toMonster]) (b ++ v 0 1 none [6]),
      see (s [h] [k]) (b ++ v 0 0 none [2]),
      see (s [h] [k, g]) (b ++ v 0 1 none [2] ++ [.attack 1 (some 1), .pass] ++ p ++ p),
      see (s [h, h] [k, g]) (b ++ v 0 1 none [2] ++ v 1 1 none [2]),
      see (s [h] [k, d]) (b ++ [.attack 0 (some 1), .pass] ++ p ++ p),
      see (s [h] [k]) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [umi, h] [k, d]) (b ++ [.attack 0 (some 1), .trigger 0 none [2]]),
      see (s [hyo] [k, d]) (b ++ [.attack 0 (some 1), .trigger 0 none [2]]),
      see (s [h] [k, d]) (b ++ [.attack 0 (some 1), .trigger 0 none [2], .activate 0 (some (.monster .opp 0))]
        ++ p ++ p),
      see (State.setup
        { hand := [h], monsters := [k], deck := [umi] }
          { monsters := [d], deck := [hinotama] }) (b ++ [.attack 0 (some 0), .trigger 0 none [2]])] =
    [some ([["巨斧袭击者", "哥布林突击部队"], ["海晶少女 石狗公", "冰"], ["禁忌的圣杯"], [], [], ["海晶少女 紫红拟花鮨"], [], []], [[8000,
      8000], [1700, 2300], [2500, 800], [1150, 0], [0, 1200]]), some ([["巨斧袭击者", "哥布林突击部队"], ["海晶少女 石狗公",
      "冰"], ["禁忌的圣杯"], ["海"], [], ["海晶少女 紫红拟花鮨"], [], []], [[8000, 8000], [1700, 2300], [2500, 800], [1150,
      0], [0, 1200]]), some ([["巨斧袭击者", "哥布林突击部队"], ["海晶少女 石狗公"], ["禁忌的圣杯"], [], [], ["海晶少女 紫红拟花鮨"], [], []],
      [[7200, 8000], [1700, 2300], [2500], [1150, 0], [0]]), some ([["巨斧袭击者", "哥布林突击部队"], ["海晶少女 石狗公"],
      ["禁忌的圣杯"], [], [], ["海晶少女 紫红拟花鮨", "双生精灵"], [], []], [[7800, 7600], [1700, 2300], [2500], [1150, 0],
      [0]]), some ([["巨斧袭击者", "哥布林突击部队"], ["海晶少女 石狗公", "双生精灵"], ["禁忌的圣杯"], [], [], ["海晶少女 紫红拟花鮨",
      "海晶少女 紫红拟花鮨"], [], []], [[7800, 8000], [1700, 2300], [2500, 1900], [1150, 0], [0, 900]]),
      some ([["巨斧袭击者", "哥布林突击部队"], ["海晶少女 石狗公"], ["禁忌的圣杯"], ["海晶少女 紫红拟花鮨"], [], ["冰"], [], []], [[8000, 8000],
      [1700, 2300], [2500], [1150, 0], [0]]), some ([["哥布林突击部队"], ["海晶少女 石狗公"], ["禁忌的圣杯"], ["海晶少女 紫红拟花鮨"],
      ["巨斧袭击者"], [], [], []], [[7200, 8000], [2300], [2500], [0], [0]]), none, none, some ([["巨斧袭击者",
      "哥布林突击部队"], ["海晶少女 石狗公"], [], [], ["禁忌的圣杯"], ["海晶少女 紫红拟花鮨", "冰"], [], []], [[8000, 8000], [1700, 2300],
      [2900], [1150, 0], [0]]), none] := by decide +kernel

/-- 海晶少女 石狗公：可以把自己墓地 1 张别的「海晶少女」卡加入手卡，1 回合只能用 1 次（按卡名算），别的怪兽、「海晶少女 石狗公」不行。连接 3：用 3 只水属性怪兽，
或者 1 只连接 2 以上的怪兽当作那么多只来连接召唤；只有 2 只普通的怪兽、有地属性怪兽的话不行。 -/
theorem puzzle1016_link_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := { special marincessMarbledRock.toMonster .extra with zone := .col 2 }; let h := marincessPascalus;
    let q := fun (i : Nat) => [Action.ignite 0 [] (some (.grave .mine i))]; let f := c7ColoredFish.toMonster;
    let s := fun (g : List Card) (m : List Monster) => State.setup
      { grave := g, monsters := m, extra := [marincessMarbledRock], deck := [umi] } { deck := [hinotama] };
      let e := fun (l : List Nat) => [Action.extraSummon 0 l false (.emz false)];
      let g := [h, hyo, marincessMarbledRock, h];
    [see (s g [k]) (q 0 ++ p), see (s (g ++ [h]) [k]) (q 0 ++ p ++ q 2), see (s g [k]) (q 1),
      see (s g [k]) (q 2),
      see (s [] [f, hyo.toMonster, f]) (e [0, 1, 2] ++ p), see (s [] [k, f]) (e [0, 1] ++ p),
      see (s [] [f, hyo.toMonster]) (e [0, 1]), see (s [] [f, axeRaider.toMonster, f]) (e [0, 1, 2])] =
    [some ([["海晶少女 石狗公"], [], ["海晶少女 紫红拟花鮨"], [], ["冰", "海晶少女 石狗公", "海晶少女 紫红拟花鮨"], [], [], []], [[8000, 8000],
      [2500], [], [0], []]), none, none, none, some ([["海晶少女 石狗公"], [], [], [], ["彩虹鱼", "冰", "彩虹鱼"], [], [],
      []], [[8000, 8000], [2500], [], [0], []]), none, none, none] := by decide +kernel

/-! ## 残局 1017：幻想之黑魔导师

自己手卡有双生精灵（攻 1900，魔法师族的通常怪兽），卡组有黑魔术师（攻 2500）和圣精灵（攻 800），场上有带着 1 个超量素材的幻想之黑魔导师（攻 2500；可以把 1 个超量素材取除，
从手卡·卡组把 1 只魔法师族的通常怪兽特殊召唤；魔法师族的通常怪兽的攻击宣言时，可以把对方场上 1 张卡除外）。对方场上有青眼白龙（攻 3000），还盖放着炸裂装甲（把 1 只攻击怪兽破坏）。

通常召唤双生精灵，从卡组把黑魔术师特殊召唤，双生精灵攻击宣言时把青眼白龙除外，3 只都直接攻击，炸裂装甲最多破坏 1 只 2500 的：1900 + 2500。把盖放的炸裂装甲除外的话，谁也打不倒青眼白龙，没有伤害。 -/

def puzzle1017 (lp : Nat) : State :=
  State.setup
    { hand := [geminiElf], deck := [darkMagician, mysticalElf],
      monsters := [{ special ebonIllusionMagician.toMonster .extra with xyzMats := [(cosmoQueen, false)] }] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle1017_line :
    (puzzle1017 4400).isLethal [.summon 0 [], .pass, .pass, .ignite 0 [0] none, .pass, .pass,
      .choose (some (.deck 0 false)), .toBattle, .pass, .pass, .attack 1 (some 0),
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1017_wins : (puzzle1017 4400).Wins := by win_search

theorem puzzle1017_lp4401 : ¬ (puzzle1017 4401).Wins := by no_win_search

/-- 幻想之黑魔导师：魔法师族的通常怪兽的攻击宣言时（自己的、对方的都行），可以把对方场上 1 张卡除外，怪兽、盖放的卡、里侧表示的怪兽都行，攻击对象不在了就重新选择。1 回合只能用 1 次（按卡名算）。战士族的通常怪兽、
魔法师族的效果怪兽、这张卡自己攻击的时候不行，自己场上的卡不行。 -/
theorem puzzle1017_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let w := fun (i : Nat) (j : Option Nat) (t : Option Target) (c : List Nat) => [Action.attack i j, .trigger 0 t c]
      ++ p;
    let k :=
      { special ebonIllusionMagician.toMonster .extra with xyzMats := [(cosmoQueen, false), (darkMagician, false)] };
      let g := geminiElf.toMonster; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
      let i := fun (j : Nat) => some (Target.monster .opp j);
      let c := fun (j : Nat) => some (Target.spellTrap .opp j);
    let s := fun (m o : List Monster) => State.setup
      { monsters := m, spellTraps := [umi.toFaceUp], deck := [umi] }
        { monsters := o, spellTraps := [umi.toFaceUp, sakuretsuArmor.toSet], deck := [hinotama] };
    [see (s [k, g] [d, y]) (b ++ w 1 (some 0) (c 1) [] ++ p),
      see (s [k, g] [d, y]) (b ++ w 1 (some 0) (i 1) [] ++ [.attack 1 (some 0)] ++ p ++ p),
      see (s [k, g] [d, y]) (b ++ w 1 (some 0) (i 0) []),
      see (s [k, g] [d, y]) (b ++ w 1 (some 0) (i 0) [] ++ [.attack 1 (some 0)] ++ p ++ p),
      see (s [k, g] [y.toCard.toMonster .faceDown]) (b ++ w 1 (some 0) (i 0) [] ++ [.attack 1 none] ++ p ++ p),
      see (s [k, g] [d, y]) (b ++ [.attack 1 (some 0), .pass] ++ p ++ p),
      see (s [k, g, g] [d, y]) (b ++ w 1 (some 0) (c 0) [] ++ p ++ [.attack 2 (some 0), .trigger 0 (i 0)]),
      see (s [k, y] [d]) (b ++ [.attack 1 (some 0), .trigger 0 (i 0)]),
      see (s [k, familiarPossessedAussa.toMonster] [d]) (b ++ [.attack 1 (some 0), .trigger 0 (i 0)]),
      see (s [k] [d]) (b ++ [.attack 0 (some 0), .trigger 0 (i 0)]),
      see (s [g] [k, d]) (b ++ w 0 (some 1) (some (.monster .mine 0)) []),
      see (s [g] [k, d]) (b ++ w 0 (some 1) (some (.spellTrap .mine 0)) [] ++ p),
      see (s [g] [k, d]) (b ++ [.attack 0 (some 1), .trigger 0 (i 1)]),
      see (s [k, g] [d]) (b ++ [.attack 1 (some 0), .trigger 0 (some (.monster .mine 0))])] =
    [some ([["幻想之黑魔导师", "双生精灵"], ["巨斧袭击者"], [], [], [], ["冰"], ["海"], ["海"], ["海"], ["火球"], [], ["炸裂装甲"]],
      [[8000, 8000], [2500, 1900], [1700], [2100, 900], [1150]]), some ([["幻想之黑魔导师", "双生精灵"], [], [], [], [],
      ["冰"], ["海"], ["海", "炸裂装甲"], ["海"], ["火球"], [], ["巨斧袭击者"]], [[8000, 8000], [2500, 1900], [], [2100, 900],
      []]), some ([["幻想之黑魔导师", "双生精灵"], ["巨斧袭击者"], [], [], [], [], ["海"], ["海", "炸裂装甲"], ["海"], ["火球"], [],
      ["冰"]], [[8000, 8000], [2500, 1900], [1700], [2100, 900], [1150]]), some ([["幻想之黑魔导师", "双生精灵"], [], [],
      [], [], ["巨斧袭击者"], ["海"], ["海", "炸裂装甲"], ["海"], ["火球"], [], ["冰"]], [[8000, 7800], [2500, 1900], [],
      [2100, 900], []]), some ([["幻想之黑魔导师", "双生精灵"], [], [], [], [], [], ["海"], ["海", "炸裂装甲"], ["海"], ["火球"],
      [], ["巨斧袭击者"]], [[8000, 6100], [2500, 1900], [], [2100, 900], []]), some ([["幻想之黑魔导师", "双生精灵"], ["巨斧袭击者"],
      [], [], [], ["冰"], ["海"], ["海", "炸裂装甲"], ["海"], ["火球"], [], []], [[8000, 8000], [2500, 1900], [1700],
      [2100, 900], [1150]]), none, none, none, none, some ([[], ["幻想之黑魔导师", "冰"], [], [], [], [], ["海"], ["海",
      "炸裂装甲"], ["海"], ["火球"], ["双生精灵"], []], [[8000, 8000], [], [2500, 800], [], [2100, 1200]]),
      some ([["双生精灵"], ["幻想之黑魔导师"], [], [], [], ["冰"], [], ["海", "炸裂装甲"], ["海"], ["火球"], ["海"], []], [[8000,
      8000], [1900], [2500], [900], [2100]]), none, none] := by decide +kernel

/-- 幻想之黑魔导师：1 回合 1 次，把 1 个超量素材取除，从手卡·卡组把 1 只魔法师族的通常怪兽特殊召唤；效果怪兽、别的种族不行，没有这样的怪兽、没有超量素材的话不能发动。可以用 2 只 7 星怪兽超量召唤，
也可以叠放在自己场上 6 阶的魔法师族超量怪兽上面；战士族的超量怪兽、有 8 星怪兽的话不行。 -/
theorem puzzle1017_ignition_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := { special ebonIllusionMagician.toMonster .extra with xyzMats := [(cosmoQueen, false)] };
    let q := [Action.ignite 0 [0] none] ++ p; let c := fun (t : Target) => [Action.choose (some t)];
    let s := fun (h e : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, extra := [ebonIllusionMagician], deck := e } { deck := [hinotama] };
      let e := [umi, darkMagician, familiarPossessedAussa, axeRaider];
      let u := { special noritoTheMoralLeader.toMonster .extra with xyzMats := [(hyo, false), (umi, false)] };
    [see (s [mysticalElf] e [k]) (q ++ c (.hand 0 false)), see (s [mysticalElf] e [k]) (q ++ c (.deck 1 false)),
      see (s [mysticalElf] e [k]) (q ++ c (.deck 2 false)),
      see (s [mysticalElf] e [k]) (q ++ c (.deck 3 false)),
      see (s [axeRaider] [umi, axeRaider] [k]) [.ignite 0 [0] none],
      see (s [mysticalElf] e [{ k with xyzMats := [] }]) [.ignite 0 [0] none],
      see (s [mysticalElf] e [{ k with xyzMats := [(cosmoQueen, false), (hyo, false)] }])
        (q ++ c (.deck 1 false) ++ [.ignite 0 [0] none]), see (s [] e [u]) ([.extraSummon 0 [0] false] ++ p),
      see (s [] e [u]) ([.extraSummon 0 [0] false] ++ p ++ q ++ c (.deck 1 false)),
      see (s [] e [redEyesBlackDragon.toMonster, darkMagician.toMonster]) ([.extraSummon 0 [0, 1] false] ++ p),
      see (s [] e [special photonStrikeBounzer.toMonster .extra]) [.extraSummon 0 [0] false],
      see (s [] e [cosmoQueen.toMonster, darkMagician.toMonster]) [.extraSummon 0 [0, 1] false]] =
    [some ([["幻想之黑魔导师", "圣精灵"], [], [], [], ["宇宙女王"], [], [], [], ["海", "黑魔术师", "凭依装着-奥丝", "巨斧袭击者"], ["火球"]],
      [[8000, 8000], [2500, 800], [], [2100, 2000], []]), some ([["幻想之黑魔导师", "黑魔术师"], [], ["圣精灵"], [], ["宇宙女王"],
      [], [], [], ["海", "凭依装着-奥丝", "巨斧袭击者"], ["火球"]], [[8000, 8000], [2500, 2500], [], [2100, 2100], []]), none,
      none, none, none, none, some ([["幻想之黑魔导师"], [], [], [], [], [], [], [], ["海", "黑魔术师", "凭依装着-奥丝", "巨斧袭击者"],
      ["火球"]], [[8000, 8000], [2500], [], [2100], []]), some ([["幻想之黑魔导师", "黑魔术师"], [], [], [], ["冰"], [], [],
      [], ["海", "凭依装着-奥丝", "巨斧袭击者"], ["火球"]], [[8000, 8000], [2500, 2500], [], [2100, 2100], []]),
      some ([["幻想之黑魔导师"], [], [], [], [], [], [], [], ["海", "黑魔术师", "凭依装着-奥丝", "巨斧袭击者"], ["火球"]], [[8000, 8000],
      [2500], [], [2100], []]), none, none] := by decide +kernel

/-- 机巧武者 六三一八：表侧攻击表示被选择作为攻击对象时必须发动，变成守备表示；本来就是守备表示的话不发动。场上表侧表示的「机巧」怪兽被破坏的场合必须发动，攻击力上升 400，2 只的话各自上升；别的怪兽、
这张卡自己被破坏的场合不算。可以攻击的话必须攻击，不攻击就不能结束战斗阶段。 -/
theorem puzzle1017_karakuri_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p;
    let w := fun (i : Nat) (j : Option Nat) (t : Option Target) (c : List Nat) => [Action.attack i j, .trigger 0 t c]
      ++ p; let v := fun (i j : Nat) (t : Option Target) (c : List Nat) => w i (some j) t c ++ p;
      let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := karakuriBushiMdl6318Muzanichiha.toMonster; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let u := karakuriSpider.toMonster;
    let q := fun (w : Side) (i : Nat) => [Action.activate 0 (some (.monster w i))] ++ p;
    let t := [Action.trigger 0 none] ++ p;
    let s := fun (m o : List Monster) => State.setup
      { hand := [offeringsToTheDoomed], monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [y] [k]) (b ++ v 0 0 none []), see (s [petitDragon.toMonster] [k]) (b ++ v 0 0 none []),
      see (s [y] [k]) (b ++ [.attack 0 (some 0), .pass]),
      see (s [y] [karakuriBushiMdl6318Muzanichiha.toMonster .defense]) (b ++ a 0 0),
      see (s [y] [k, u]) (q .opp 1 ++ t),
      see (s [] [k, u, k]) (q .opp 1 ++ [.trigger 0 none, .trigger 0 none] ++ p),
      see (s [] [k, u]) (q .opp 1 ++ [.pass]),
      see (s [] [k, y]) (q .opp 1 ++ [.trigger 0 none]), see (s [] [k, u]) (q .opp 0 ++ [.trigger 0 none]),
      see (s [k, u] []) (q .mine 1 ++ t ++ b ++ [.attack 0 none] ++ p ++ p), see (s [k] [d]) (b ++ [.toMain2]),
      see (s [k] [d]) (b ++ a 0 0 ++ [.toMain2]), see (s [k] [d]) (b ++ [.attack 0 (some 0), .trigger 0 none])] =
    [some ([["巨斧袭击者"], [], ["给死者的供物"], [], [], ["机巧武者 六三一八"], [], []], [[8000, 8000], [1700], [], [1150], []]),
      some ([["小龙"], ["机巧武者 六三一八"], ["给死者的供物"], [], [], [], [], []], [[8000, 8000], [600], [1800], [700],
      [600]]), none, some ([["巨斧袭击者"], [], ["给死者的供物"], [], [], ["机巧武者 六三一八"], [], []], [[8000, 8000], [1700],
      [], [1150], []]), some ([["巨斧袭击者"], ["机巧武者 六三一八"], [], [], ["给死者的供物"], ["机巧蜘蛛"], [], []], [[8000, 8000],
      [1700], [2200], [1150], [600]]), some ([[], ["机巧武者 六三一八", "机巧武者 六三一八"], [], [], ["给死者的供物"], ["机巧蜘蛛"], [],
      []], [[8000, 8000], [], [2200, 2200], [], [600, 600]]), none, none, none, some ([["机巧武者 六三一八"], [], [],
      [], ["机巧蜘蛛", "给死者的供物"], [], [], []], [[8000, 5800], [2200], [], [600], []]), none, some ([["机巧武者 六三一八"],
      [], ["给死者的供物"], [], [], ["冰"], [], []], [[8000, 8000], [1800], [], [600], []]), none] := by decide +kernel

/-! ## 残局 1018：正义雷破

自己手卡有给死者的供物（1 只表侧表示怪兽破坏），场上有巨斧袭击者（攻 1700，通常怪兽）和哥布林突击部队（攻 2300，效果怪兽）。对方场上有冰（攻 800，通常怪兽）和食人虫（攻 450，效果怪兽），还盖放着正义雷破
（自己场上的通常怪兽被攻击的攻击宣言时，表侧攻击表示的通常怪兽以外的场上的怪兽全部破坏）。

用给死者的供物破坏冰，对方场上没有通常怪兽，正义雷破就发动不了；哥布林突击部队打倒食人虫，巨斧袭击者直接攻击：2300 − 450 + 1700。不破坏冰的话，正义雷破会破坏哥布林突击部队，只能让它先打倒食人虫，再由巨斧袭击者打倒冰：
2300 − 450 + 1700 − 800。 -/

def puzzle1018 (lp : Nat) : State :=
  State.setup
    { hand := [offeringsToTheDoomed], monsters := [axeRaider.toMonster, goblinAttackForce.toMonster] }
    { lp, monsters := [hyo.toMonster, manEaterBug.toMonster], spellTraps := [justiBreak.toSet] }

theorem puzzle1018_line :
    (puzzle1018 3550).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1018_wins : (puzzle1018 3550).Wins := by win_search

theorem puzzle1018_lp3551 : ¬ (puzzle1018 3551).Wins := by no_win_search

/-- 牲祭怀抱的爆弹：上级召唤的对方怪兽的攻击宣言时，对方的表侧攻击表示怪兽全部破坏，给与 1000 伤害；守备表示、里侧表示的不破坏。上级召唤的怪兽变成里侧表示再变回来还是算上级召唤的；从墓地特殊召唤的、不用解放召唤的、
本来就在场上的不算。连锁突进没有用；连锁月之书让唯一的攻击表示怪兽变成里侧表示的话，什么也不破坏，也没有伤害。 -/
theorem puzzle1018_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let t := fun (i j : Nat) (x : Option Target) (c : List Nat) =>
      [Action.attack i (some j), .pass, .activateSet 0 x c] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := blastHeldByATribute.toSet; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let g := firewingPegasus; let n := [Action.summon 0 [0]] ++ p;
    let s := fun (h : List Card) (m : List Monster) (l : List SetCard) => State.setup
      { hand := h, monsters := m, grave := [garvas], deck := [umi] }
        { monsters := [d], spellTraps := l, deck := [hinotama] };
        let m := [y, opticlops.toMonster, axeRaider.toMonster .defense, axeRaider.toMonster .faceDown];
    [see (s [g] m [k]) (n ++ b ++ t 3 0 none []), see (s [g] m [k]) (n ++ b ++ a 3 0),
      see (s [g] m [k]) (n ++ b ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (s [monsterReborn] m [k])
        ([.activate 0 (some (.grave .mine 0))] ++ p ++ b ++ [.attack 4 (some 0), .pass, .activateSet 0 none]),
      see (s [axeRaider] m [k]) ([.summon 0 []] ++ p ++ b ++ [.attack 4 (some 0), .pass, .activateSet 0 none]),
      see (s [] [garvas.toMonster] [k]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (s [g, bookOfMoon, bookOfTaiyou] m [k]) (n ++ [.activate 0 (some (.monster .mine 3))]
        ++ p ++ [.activate 0 (some (.monster .mine 3))] ++ p ++ b ++ t 3 0 none []),
      see (s [g, rushRecklessly] m [k])
        (n ++ b ++ [.attack 3 (some 0), .pass, .activateSet 0 none, .activate 0 (some (.monster .mine 3))] ++ p),
      see (s [g, bookOfMoon] m [k])
        (n ++ b ++ [.attack 3 (some 0), .pass, .activateSet 0 none, .activate 0 (some (.monster .mine 3))] ++ p),
      see (s [g, bookOfMoon] [y] [k])
        (n ++ b ++ [.attack 0 (some 0), .pass, .activateSet 0 none, .activate 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["巨斧袭击者", "巨斧袭击者"], ["冰"], [], [], ["加尔瓦斯", "巨斧袭击者", "红色独眼巨人", "火翼飞马"], ["牲祭怀抱的爆弹"], [], []],
      [[7000, 8000], [1700, 1700], [800], [1150, 1150], [1200]]), some ([["红色独眼巨人", "巨斧袭击者", "巨斧袭击者",
      "火翼飞马"], [], [], [], ["加尔瓦斯", "巨斧袭击者"], ["冰"], [], ["牲祭怀抱的爆弹"]], [[8000, 8000], [1800, 1700, 1700,
      2250], [], [1700, 1150, 1150, 1800], []]), none, none, none, none, some ([["巨斧袭击者", "巨斧袭击者"], ["冰"],
      [], [], ["加尔瓦斯", "巨斧袭击者", "月之书", "太阳之书", "红色独眼巨人", "火翼飞马"], ["牲祭怀抱的爆弹"], [], []], [[7000, 8000],
      [1700, 1700], [800], [1150, 1150], [1200]]), some ([["巨斧袭击者", "巨斧袭击者"], ["冰"], [], [], ["加尔瓦斯",
      "巨斧袭击者", "突进", "红色独眼巨人", "火翼飞马"], ["牲祭怀抱的爆弹"], [], []], [[7000, 8000], [1700, 1700], [800], [1150,
      1150], [1200]]), some ([["巨斧袭击者", "巨斧袭击者", "火翼飞马"], ["冰"], [], [], ["加尔瓦斯", "巨斧袭击者", "月之书", "红色独眼巨人"],
      ["牲祭怀抱的爆弹"], [], []], [[7000, 8000], [1700, 1700, 2250], [800], [1150, 1150, 1800], [1200]]),
      some ([["火翼飞马"], ["冰"], [], [], ["加尔瓦斯", "巨斧袭击者", "月之书"], ["牲祭怀抱的爆弹"], [], []], [[8000, 8000], [2250],
      [800], [1800], [1200]])] := by decide +kernel

/-- 正义雷破：自己场上表侧表示的通常怪兽被攻击的攻击宣言时，表侧攻击表示的通常怪兽以外的场上的怪兽全部破坏，双方的都算；没有再度召唤的二重怪兽也是通常怪兽。被攻击的是里侧表示的怪兽、效果怪兽，或者没有怪兽可以破坏的话，不能发动。 -/
theorem puzzle1018_justi_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let t := fun (i j : Nat) (x : Option Target) (c : List Nat) =>
      [Action.attack i (some j), .pass, .activateSet 0 x c] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := justiBreak.toSet; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let g := goblinAttackForce.toMonster; let x := opticlops.toMonster; let f := axeRaider.toMonster .faceDown;
    let s := fun (m o : List Monster) => State.setup
      { monsters := m, spellTraps := [umi.toFaceUp], deck := [umi] }
        { monsters := o, spellTraps := [k], deck := [hinotama] };
    [see (s [y, g] [x, d, f]) (b ++ t 1 0 none []), see (s [y, g] [x, d, f]) (b ++ t 0 0 none [] ++ [.pass]),
      see (s [y, g] [x, d, f]) (b ++ t 0 1 none [] ++ [.attack 0 (some 0)] ++ p ++ p),
      see (s [y, axeRaider.toMonster .defense, f] [x]) (b ++ t 0 0 none [] ++ p),
      see (s [y, g] [x, d, f]) (b ++ a 1 0),
      see (s [y, g] [x, d, f]) (b ++ [.attack 1 (some 2), .pass, .activateSet 0 none]),
      see (s [y, g] [x, manEaterBug.toMonster .defense]) (b ++ [.attack 1 (some 1), .pass, .activateSet 0 none]),
      see (s [y] [x]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (s [y] [x, infinityDark.toMonster, infinityDark.toMonster .defense]) (b ++ t 0 1 none [])] =
    [some ([["巨斧袭击者"], ["红色独眼巨人"], [], [], ["哥布林突击部队"], ["冰", "巨斧袭击者", "正义雷破"], ["海"], []], [[8000, 8000],
      [1700], [1800], [1150], [1700]]), some ([["巨斧袭击者"], ["红色独眼巨人"], [], [], ["哥布林突击部队"], ["冰", "巨斧袭击者",
      "正义雷破"], ["海"], []], [[8000, 8000], [1700], [1800], [1150], [1700]]), some ([[], ["红色独眼巨人"], [], [],
      ["哥布林突击部队", "巨斧袭击者"], ["冰", "巨斧袭击者", "正义雷破"], ["海"], []], [[7900, 8000], [], [1800], [], [1700]]),
      some ([[], ["红色独眼巨人"], [], [], ["巨斧袭击者", "巨斧袭击者", "巨斧袭击者"], ["正义雷破"], ["海"], []], [[7900, 8000], [],
      [1800], [], [1700]]), some ([["巨斧袭击者", "哥布林突击部队"], ["冰", "巨斧袭击者"], [], [], [], ["红色独眼巨人"], ["海"],
      ["正义雷破"]], [[8000, 7500], [1700, 2300], [800, 1700], [1150, 0], [1200, 1150]]), none, none, none,
      some ([["巨斧袭击者"], ["红色独眼巨人", "无限暗魔"], [], [], [], ["无限暗魔", "正义雷破"], ["海"], []], [[8000, 8000], [1700],
      [1800, 1500], [1150], [1700, 1200]])] := by decide +kernel

/-! ## 残局 1019：精确防御

自己手卡有D.D.乌鸦（从手卡丢弃，对方墓地 1 张卡除外），场上有哥布林突击部队（攻 2300）和巨斧袭击者（攻 1700）。对方场上没有怪兽，盖放着精确防御（对方怪兽的攻击宣言时，自己墓地 1 只 4 星以下的怪兽守备表示特殊召唤，
这个回合不会被战斗·效果破坏），墓地有岩石巨兵（守 2000）和冰（守 1200）。

直接攻击，对方发动精确防御选择了 1 只怪兽之后，连锁把那只怪兽除外，什么也没有特殊召唤，2 只都直接攻击：2300 + 1700。在主要阶段就把其中 1 只除外的话，对方特殊召唤另 1 只，它不会被破坏，没有伤害。 -/

def puzzle1019 (lp : Nat) : State :=
  State.setup
    { hand := [dDCrow], monsters := [goblinAttackForce.toMonster, axeRaider.toMonster] }
    { lp, grave := [giantSoldierOfStone, hyo], spellTraps := [pinpointGuard.toSet] }

theorem puzzle1019_line :
    (puzzle1019 4000).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1019_wins : (puzzle1019 4000).Wins := by win_search

theorem puzzle1019_lp4001 : ¬ (puzzle1019 4001).Wins := by no_win_search

/-- 怪兽调换：对方怪兽的攻击宣言时，自己场上 1 只怪兽回到手卡，再从手卡把 1 只 4 星怪兽特殊召唤，表示形式可以选；回到手卡的那只怪兽也行，里侧表示的也行，怪兽区域满了也行。手卡没有 4 星怪兽的话不能发动，
不能选择对方的怪兽、不能不特殊召唤、不能选择 3 星怪兽。 -/
theorem puzzle1019_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let t := fun (i j : Nat) (x : Option Target) (c : List Nat) =>
      [Action.attack i (some j), .pass, .activateSet 0 x c] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := relieveMonster.toSet; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let c := fun (n : Nat) (f : Bool) => [Action.choose (some (.hand n f))];
    let m := fun (i : Nat) => some (Target.monster .opp i); let e := petitDragon.toMonster;
    let s := fun (h : List Card) (o : List Monster) => State.setup
      { hand := [mysticalSpaceTyphoon, soulTaker], monsters := [y], deck := [umi] }
        { hand := h, monsters := o, spellTraps := [k], deck := [hinotama] };
    [see (s [geminiElf] [d, e]) (b ++ t 0 1 (m 1) [] ++ c 0 false),
      see (s [geminiElf] [d, e]) (b ++ t 0 1 (m 1) [] ++ c 0 false ++ [.attack 0 (some 0)] ++ p ++ p),
      see (s [geminiElf] [d, e]) (b ++ t 0 1 (m 0) [] ++ c 0 true ++ [.pass]),
      see (s [battleOx, umi] [d, opticlops.toMonster]) (b ++ t 0 1 (m 1) [] ++ c 2 false),
      see (s [geminiElf] [manEaterBug.toMonster .faceDown]) (b ++ t 0 0 (m 0) [] ++ c 0 false),
      see (s [geminiElf] [d, e, e, e, e]) (b ++ t 0 1 (m 1) [] ++ c 0 false),
      see (s [hyo] [d, opticlops.toMonster]) (b ++ [.attack 0 (some 1), .pass, .activateSet 0 (m 1)]),
      see (s [] [d, e]) (b ++ [.attack 0 (some 1), .pass, .activateSet 0 (m 1)]),
      see (s [geminiElf] [d, e]) (b ++ [.attack 0 (some 1), .pass, .activateSet 0 (some (.monster .mine 0))]),
      see (s [hyo, geminiElf] [d, e]) (b ++ t 0 1 (m 1) [] ++ c 0 false),
      see (s [geminiElf] [d, e]) (b ++ t 0 1 (m 1) [] ++ [.choose none]),
      see (s [geminiElf] [d, e]) (b ++ a 0 1)] =
    [some ([["巨斧袭击者"], ["冰", "双生精灵"], ["旋风", "灵魂捕获者"], ["小龙"], [], ["怪兽调换"], [], []], [[8000, 8000], [1700],
      [800, 1900], [1150], [1200, 900]]), some ([["巨斧袭击者"], ["双生精灵"], ["旋风", "灵魂捕获者"], ["小龙"], [], ["怪兽调换",
      "冰"], [], []], [[8000, 8000], [1700], [1900], [1150], [900]]), some ([["巨斧袭击者"], ["小龙", "双生精灵"], ["旋风",
      "灵魂捕获者"], ["冰"], [], ["怪兽调换"], [], []], [[8000, 8000], [1700], [600, 1900], [1150], [700, 900]]),
      some ([["巨斧袭击者"], ["冰", "红色独眼巨人"], ["旋风", "灵魂捕获者"], ["牛头人", "海"], [], ["怪兽调换"], [], []], [[8000, 8000],
      [1700], [800, 1800], [1150], [1200, 1700]]), some ([["巨斧袭击者"], ["双生精灵"], ["旋风", "灵魂捕获者"], ["食人虫"], [],
      ["怪兽调换"], [], []], [[8000, 8000], [1700], [1900], [1150], [900]]), some ([["巨斧袭击者"], ["冰", "小龙", "小龙",
      "小龙", "双生精灵"], ["旋风", "灵魂捕获者"], ["小龙"], [], ["怪兽调换"], [], []], [[8000, 8000], [1700], [800, 600, 600,
      600, 1900], [1150], [1200, 700, 700, 700, 900]]), none, none, none, none, none, some ([["巨斧袭击者"],
      ["冰"], ["旋风", "灵魂捕获者"], ["双生精灵"], [], ["小龙"], [], ["怪兽调换"]], [[8000, 6900], [1700], [800], [1150],
      [1200]])] := by decide +kernel

/-- 精确防御：对方怪兽的攻击宣言时，自己墓地 1 只 4 星以下的怪兽守备表示特殊召唤，这个回合不会被战斗·效果破坏（闪电旋涡也破坏不了），直接攻击的时候也行。6 星怪兽、魔法卡、对方墓地的怪兽不行，怪兽区域满了的话不能发动。 -/
theorem puzzle1019_guard_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let t := fun (i j : Nat) (x : Option Target) (c : List Nat) =>
      [Action.attack i (some j), .pass, .activateSet 0 x c] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := pinpointGuard.toSet; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let f := fun (i : Nat) => some (Target.grave .opp i); let g := [axeRaider, garvas, umi, petitDragon];
    let s := fun (m o : List Monster) => State.setup
      { hand := [lightningVortex, umi], monsters := m, grave := [axeRaider], deck := [umi] }
        { grave := g, monsters := o, spellTraps := [k], deck := [hinotama] }; let x := blueEyesWhiteDragon.toMonster;
    [see (s [x, y] [d]) (b ++ t 0 0 (f 0) [] ++ [.pass]),
      see (s [x, y] [d]) (b ++ t 0 0 (f 3) [] ++ [.pass] ++ a 1 1),
      see (s [x, y] [d]) (b ++ t 0 0 (f 3) [] ++ [.pass, .toMain2, .activate 0 none [0]] ++ p),
      see (s [x, y] [d]) (b ++ a 0 0 ++ [.attack 1 none, .pass, .activateSet 0 (f 0)] ++ p ++ [.attack 1 (some 0)]
        ++ p ++ p),
      see (s [x, y] [d]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 (f 1)]),
      see (s [x, y] [d]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 (f 2)]),
      see (s [x, y] [d]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 (some (.grave .mine 0))]),
      see (s [x] [d, y, y, y, y]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 (f 0)])] =
    [some ([["青眼白龙", "巨斧袭击者"], ["冰", "巨斧袭击者"], ["闪电旋涡", "海"], [], ["巨斧袭击者"], ["加尔瓦斯", "海", "小龙", "精确防御"], [],
      []], [[8000, 8000], [3000, 1700], [800, 1700], [2500, 1150], [1200, 1150]]), some ([["青眼白龙", "巨斧袭击者"],
      ["冰", "小龙"], ["闪电旋涡", "海"], [], ["巨斧袭击者"], ["巨斧袭击者", "加尔瓦斯", "海", "精确防御"], [], []], [[8000, 8000],
      [3000, 1700], [800, 600], [2500, 1150], [1200, 700]]), some ([["青眼白龙", "巨斧袭击者"], ["小龙"], [], [],
      ["巨斧袭击者", "海", "闪电旋涡"], ["巨斧袭击者", "加尔瓦斯", "海", "精确防御", "冰"], [], []], [[8000, 8000], [3000, 1700],
      [600], [2500, 1150], [700]]), some ([["青眼白龙", "巨斧袭击者"], ["巨斧袭击者"], ["闪电旋涡", "海"], [], ["巨斧袭击者"],
      ["加尔瓦斯", "海", "小龙", "冰", "精确防御"], [], []], [[8000, 8000], [3000, 1700], [1700], [2500, 1150], [1150]]),
      none, none, none, none] := by decide +kernel

/-! ## 残局 1020：波动障壁

自己手卡有给死者的供物（1 只表侧表示怪兽破坏），场上有青眼白龙（攻 3000）、巨斧袭击者（攻 1700）和幻之狮鹫（攻 2000）。对方场上有大地之骑士 盖亚骑士（攻 2600，同调怪兽）和宇宙女王（攻 2900），
还盖放着波动障壁（对方怪兽的攻击宣言时，把自己场上 1 只同调怪兽解放，对方的攻击表示怪兽全部变成守备表示，给与攻击怪兽的守备力数值的伤害）。

用给死者的供物破坏大地之骑士 盖亚骑士，对方就没有同调怪兽可以解放，青眼白龙打倒宇宙女王，另外 2 只直接攻击：100 + 1700 + 2000。破坏宇宙女王的话，向大地之骑士 盖亚骑士攻击时对方发动波动障壁，
自己的怪兽都变成守备表示，没有伤害。 -/

def puzzle1020 (lp : Nat) : State :=
  State.setup
    { hand := [offeringsToTheDoomed],
      monsters := [blueEyesWhiteDragon.toMonster, axeRaider.toMonster, phantomGryphon.toMonster] }
    { lp, monsters := [special gaiaKnightTheForceOfEarth.toMonster .extra, cosmoQueen.toMonster],
      spellTraps := [barrierWave.toSet] }

theorem puzzle1020_line :
    (puzzle1020 3800).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1020_wins : (puzzle1020 3800).Wins := by win_search

theorem puzzle1020_lp3801 : ¬ (puzzle1020 3801).Wins := by no_win_search

/-- 波动障壁：对方怪兽的攻击宣言时，把自己场上 1 只同调怪兽解放（里侧表示的也行），对方的攻击表示怪兽全部变成守备表示，再给与攻击怪兽的守备力数值的伤害；里侧表示的怪兽还是里侧表示。解放别的怪兽、没有同调怪兽、不解放都不行。
连锁月之书让攻击怪兽变成里侧表示、连锁给死者的供物把它破坏的话没有伤害；连接怪兽没有守备力，表示形式不变。 -/
theorem puzzle1020_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let t := fun (i j : Nat) (x : Option Target) (c : List Nat) =>
      [Action.attack i (some j), .pass, .activateSet 0 x c] ++ p;
    let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let k := barrierWave.toSet; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let g := special gaiaKnightTheForceOfEarth.toMonster .extra; let x := geminiElf.toMonster;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, spellTraps := [k], deck := [hinotama] };
      let f := { g with pos := .faceDown }; let o := [Action.attack 0 (some 1), .pass, .activateSet 0 none [0]];
    [see (s [] [y, x, axeRaider.toMonster .faceDown] [g, d]) (b ++ t 0 1 none [0]),
      see (s [] [y, x] [d, g]) (b ++ t 1 1 none [1]), see (s [] [y, x] [f, d]) (b ++ t 0 1 none [0]),
      see (s [] [y, x] [g, d]) (b ++ t 0 1 none [0] ++ [.toMain2]),
      see (s [] [opticlops.toMonster] [g, d]) (b ++ t 0 1 none [0]), see (s [] [y, x] [g, d]) (b ++ a 0 1),
      see (s [] [y, x] [g, d]) (b ++ [.attack 0 (some 1), .pass, .activateSet 0 none [1]]),
      see (s [] [y, x] [d]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none [0]]),
      see (s [] [y, x] [g, d]) (b ++ [.attack 0 (some 1), .pass, .activateSet 0 none]),
      see (s [bookOfMoon] [y, x] [g, d]) (b ++ o ++ [.activate 0 (some (.monster .mine 0))] ++ p),
      see (s [offeringsToTheDoomed] [y] [g, d]) (b ++ o ++ [.activate 0 (some (.monster .mine 0))] ++ p),
      see (s [forbiddenChalice] [y, trafficGhost.toMonster] [g, d]) (b ++ o ++ p)] =
    [some ([["巨斧袭击者", "双生精灵", "巨斧袭击者"], ["冰"], [], [], [], ["大地之骑士 盖亚骑士", "波动障壁"], [], []], [[6850, 8000],
      [1700, 1900, 1700], [800], [1150, 900, 1150], [1200]]), some ([["巨斧袭击者", "双生精灵"], ["冰"], [], [], [],
      ["大地之骑士 盖亚骑士", "波动障壁"], [], []], [[7100, 8000], [1700, 1900], [800], [1150, 900], [1200]]),
      some ([["巨斧袭击者", "双生精灵"], ["冰"], [], [], [], ["大地之骑士 盖亚骑士", "波动障壁"], [], []], [[6850, 8000], [1700, 1900],
      [800], [1150, 900], [1200]]), some ([["巨斧袭击者", "双生精灵"], ["冰"], [], [], [], ["大地之骑士 盖亚骑士", "波动障壁"], [],
      []], [[6850, 8000], [1700, 1900], [800], [1150, 900], [1200]]), some ([["红色独眼巨人"], ["冰"], [], [], [],
      ["大地之骑士 盖亚骑士", "波动障壁"], [], []], [[6300, 8000], [1800], [800], [1700], [1200]]), some ([["巨斧袭击者", "双生精灵"],
      ["大地之骑士 盖亚骑士"], [], [], [], ["冰"], [], ["波动障壁"]], [[8000, 8000], [1700, 1900], [2600], [1150, 900],
      [800]]), none, none, none, some ([["巨斧袭击者", "双生精灵"], ["冰"], [], [], ["月之书"], ["大地之骑士 盖亚骑士", "波动障壁"], [],
      []], [[8000, 8000], [1700, 1900], [800], [1150, 900], [1200]]), some ([[], ["冰"], [], [], ["巨斧袭击者",
      "给死者的供物"], ["大地之骑士 盖亚骑士", "波动障壁"], [], []], [[8000, 8000], [], [800], [], [1200]]), some ([["巨斧袭击者",
      "流量幽灵"], ["冰"], ["禁忌的圣杯"], [], [], ["大地之骑士 盖亚骑士", "波动障壁"], [], []], [[6850, 8000], [1700, 1800], [800],
      [1150, 0], [1200]])] := by decide +kernel

/-! ## 残局 1021：亚马逊剑士

自己手卡有突进（1 只表侧表示怪兽的攻击力上升 700）和禁忌的圣杯（1 只表侧表示怪兽的攻击力上升 400，效果无效），场上有亚马逊剑士（攻 1500；这张卡的战斗发生的对自己的战斗伤害由对方代受）和巨斧袭击者（攻 1700）。
对方场上有装备着恶魔之斧（攻击力上升 1000）的青眼白龙（攻 3000）。

突进和禁忌的圣杯都给**青眼白龙**用，它的攻击力变成 5100，亚马逊剑士再向它攻击，差的伤害由对方代受：3000 + 1000 + 700 + 400 − 1500。突进给亚马逊剑士用的话，伤害反而少了 700；
禁忌的圣杯给亚马逊剑士用的话，它的效果无效，伤害就由自己受到。 -/

def puzzle1021 (lp : Nat) : State :=
  State.setup
    { hand := [rushRecklessly, forbiddenChalice],
      monsters := [amazonessSwordsWoman.toMonster, axeRaider.toMonster] }
    { lp, monsters := [{ blueEyesWhiteDragon.toMonster with id := 5 }],
      spellTraps := [{ axeOfDespair.toFaceUp with attached := some 5 }] }

theorem puzzle1021_line :
    (puzzle1021 3600).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1021_wins : (puzzle1021 3600).Wins := by win_search

theorem puzzle1021_lp3601 : ¬ (puzzle1021 3601).Wins := by no_win_search

/-- 亚马逊剑士：这张卡的战斗发生的对自己的战斗伤害由对方代受，攻击、被攻击、被贯穿都一样；这张卡给与对方的伤害不变，别的怪兽的战斗不算。双方的亚马逊剑士战斗，伤害只换一次人，不会再弹回去。效果无效的话自己受到伤害。 -/
theorem puzzle1021_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let k := amazonessSwordsWoman.toMonster; let q := spearDragon.toMonster;
    let c := [Action.activate 0 (some (.monster .mine 0))] ++ p;
    let u := [Action.activate 0 (some (.monster .opp 0))] ++ p;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [k] [g]) (b ++ a 0 0), see (s [] [k] [y]) (b ++ a 0 0),
      see (s [] [k] [mysticalElf.toMonster .defense]) (b ++ a 0 0), see (s [] [k] [hyo.toMonster]) (b ++ a 0 0),
      see (s [] [k] []) (b ++ [.attack 0 none] ++ p ++ p), see (s [] [k, y] [g]) (b ++ a 1 0),
      see (s [] [y] [k]) (b ++ a 0 0), see (s [] [q] [amazonessSwordsWoman.toMonster .defense]) (b ++ a 0 0),
      see (s [] [q] [amazonessSwordsWoman.toMonster .faceDown]) (b ++ a 0 0),
      see (s [rushRecklessly] [k] [k]) (c ++ b ++ a 0 0), see (s [rushRecklessly] [k] [k]) (u ++ b ++ a 0 0),
      see (s [forbiddenChalice] [k] [g]) (c ++ b ++ a 0 0), see (s [forbiddenChalice] [y] [k]) (u ++ b ++ a 0 0)] =
    [some ([[], ["青眼白龙"], [], [], ["亚马逊剑士"], [], [], []], [[8000, 6500], [], [3000], [], [2500]]), some ([[],
      ["巨斧袭击者"], [], [], ["亚马逊剑士"], [], [], []], [[8000, 7800], [], [1700], [], [1150]]), some ([["亚马逊剑士"],
      ["圣精灵"], [], [], [], [], [], []], [[8000, 7500], [1500], [800], [1600], [2000]]), some ([["亚马逊剑士"], [],
      [], [], [], ["冰"], [], []], [[8000, 7300], [1500], [], [1600], []]), some ([["亚马逊剑士"], [], [], [], [], [],
      [], []], [[8000, 6500], [1500], [], [1600], []]), some ([["亚马逊剑士"], ["青眼白龙"], [], [], ["巨斧袭击者"], [], [],
      []], [[6700, 8000], [1500], [3000], [1600], [2500]]), some ([["巨斧袭击者"], [], [], [], [], ["亚马逊剑士"], [],
      []], [[7800, 8000], [1700], [], [1150], []]), some ([["长枪龙"], [], [], [], [], ["亚马逊剑士"], [], []], [[7700,
      8000], [1900], [], [0], []]), some ([["长枪龙"], [], [], [], [], ["亚马逊剑士"], [], []], [[7700, 8000], [1900],
      [], [0], []]), some ([["亚马逊剑士"], [], [], [], ["突进"], ["亚马逊剑士"], [], []], [[7300, 8000], [2200], [],
      [1600], []]), some ([[], ["亚马逊剑士"], [], [], ["突进", "亚马逊剑士"], [], [], []], [[8000, 7300], [], [2200], [],
      [1600]]), some ([[], ["青眼白龙"], [], [], ["禁忌的圣杯", "亚马逊剑士"], [], [], []], [[6900, 8000], [], [3000], [],
      [2500]]), some ([[], ["亚马逊剑士"], [], [], ["禁忌的圣杯", "巨斧袭击者"], [], [], []], [[7800, 8000], [], [1900], [],
      [1600]])] := by decide +kernel

/-- 魔法史莱姆：再度召唤之后，这张卡的战斗发生的对控制者的战斗伤害才由对方代受；没有再度召唤的那一只、效果无效的时候都不行。已经再度召唤过、这个回合才通常召唤的不能再度召唤。 -/
theorem puzzle1021_slime_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster;
    let k := magicalReflectSlime.toMonster; let e := [Action.again 0] ++ p;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [k] [y]) (b ++ a 0 0), see (s [] [k] [y]) (e ++ b ++ a 0 0),
      see (s [] [k, k] [y]) (e ++ b ++ a 1 0),
      see (s [] [y] [k]) (b ++ a 0 0),
      see (s [forbiddenChalice] [k] [y]) (e ++ [.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ a 0 0),
      see (s [] [k] [y]) (e ++ [.again 0]),
      see (s [magicalReflectSlime] [] [y]) ([.summon 0 []] ++ p ++ [.again 0])] =
    [some ([[], ["巨斧袭击者"], [], [], ["魔法史莱姆"], [], [], []], [[7000, 8000], [], [1700], [], [1150]]), some ([[],
      ["巨斧袭击者"], [], [], ["魔法史莱姆"], [], [], []], [[8000, 7000], [], [1700], [], [1150]]), some ([["魔法史莱姆"],
      ["巨斧袭击者"], [], [], ["魔法史莱姆"], [], [], []], [[7000, 8000], [700], [1700], [1200], [1150]]),
      some ([["巨斧袭击者"], [], [], [], [], ["魔法史莱姆"], [], []], [[8000, 7000], [1700], [], [1150], []]),
      some ([[], ["巨斧袭击者"], [], [], ["禁忌的圣杯", "魔法史莱姆"], [], [], []], [[7400, 8000], [], [1700], [], [1150]]),
      none, none] := by decide +kernel

/-! ## 残局 1022：大薰风的球风

自己场上有大薰风的球风（攻 2000；不会被战斗破坏，自己的「薰风」怪兽的战斗发生的对自己的战斗伤害由对方代受）和薰风鹏（攻 500；从场上送去墓地时，可以从卡组把 1 只 2 星以下的「薰风」怪兽特殊召唤），卡组有薰风的神官 穆斯托
（攻 1800，4 星）、薰风松鼠（攻 0，2 星）、薰风的希望 神威（攻 200，2 星）和薰风鹰（攻 200，1 星；被战斗破坏送去墓地时，可以从卡组把 1 只调整以外的 4 星以下的「薰风」怪兽特殊召唤）。对方场上有青眼白龙
（攻 3000）。

攻击力越低，对方受到的伤害越多。薰风鹏向青眼白龙攻击，破坏之后特殊召唤薰风鹰，薰风鹰攻击之后再特殊召唤薰风的希望 神威，最后大薰风的球风攻击：2500 + 2800 + 2800 + 1000。特殊召唤攻击力是 0 的薰风松鼠的话，
后面没有了：2500 + 3000 + 1000。 -/

def puzzle1022 (lp : Nat) : State :=
  State.setup
    { monsters := [special daigustoSphreez.toMonster .extra, gustoGulldo.toMonster],
      deck := [mustoOracleOfGusto, gustoSquirro, kamuiHopeOfGusto, gustoEgul] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle1022_line :
    (puzzle1022 9100).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 3 false)), .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass, .choose (some (.deck 2 false)), .attack 1 (some 0), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1022_wins : (puzzle1022 9100).Wins := by win_search

theorem puzzle1022_lp9101 : ¬ (puzzle1022 9101).Wins := by no_win_search

/-- 大薰风的球风：自己不会被战斗破坏，自己的「薰风」怪兽（也算这张卡自己）的战斗发生的对自己的战斗伤害由对方代受；别的怪兽不算。这张卡的效果无效的话都没有了；只让那只「薰风」怪兽的效果无效的话，还是由对方代受。 -/
theorem puzzle1022_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let k := special daigustoSphreez.toMonster .extra; let m := mustoOracleOfGusto.toMonster;
    let s := fun (h : List Card) (l o : List Monster) => State.setup
      { hand := h, monsters := l, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [k] [g]) (b ++ a 0 0), see (s [] [k, m] [g]) (b ++ a 1 0), see (s [] [k, y] [g]) (b ++ a 1 0),
      see (s [] [m] [g]) (b ++ a 0 0), see (s [] [g] [k, m]) (b ++ a 0 0), see (s [] [g] [k, m]) (b ++ a 0 1),
      see (s [] [g] [k, y]) (b ++ a 0 1), see (s [] [m, y] [k, d]) (b ++ a 0 0),
      see (s [forbiddenChalice] [k, m] [g]) ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ a 0 0 ++ a 0 0),
      see (s [forbiddenChalice] [k, m] [g]) ([.activate 0 (some (.monster .mine 1))] ++ p ++ b ++ a 1 0)] =
    [some ([["大薰风的球风"], ["青眼白龙"], [], [], [], [], [], []], [[8000, 7000], [2000], [3000], [1300], [2500]]),
      some ([["大薰风的球风"], ["青眼白龙"], [], [], ["薰风的神官 穆斯托"], [], [], []], [[8000, 6800], [2000], [3000], [1300],
      [2500]]), some ([["大薰风的球风"], ["青眼白龙"], [], [], ["巨斧袭击者"], [], [], []], [[6700, 8000], [2000], [3000],
      [1300], [2500]]), some ([[], ["青眼白龙"], [], [], ["薰风的神官 穆斯托"], [], [], []], [[6800, 8000], [], [3000], [],
      [2500]]), some ([["青眼白龙"], ["大薰风的球风", "薰风的神官 穆斯托"], [], [], [], [], [], []], [[7000, 8000], [3000],
      [2000, 1800], [2500], [1300, 900]]), some ([["青眼白龙"], ["大薰风的球风"], [], [], [], ["薰风的神官 穆斯托"], [], []],
      [[6800, 8000], [3000], [2000], [2500], [1300]]), some ([["青眼白龙"], ["大薰风的球风"], [], [], [], ["巨斧袭击者"], [],
      []], [[8000, 6700], [3000], [2000], [2500], [1300]]), some ([["巨斧袭击者"], ["大薰风的球风", "冰"], [], [],
      ["薰风的神官 穆斯托"], [], [], []], [[7800, 8000], [1700], [2000, 800], [1150], [1300, 1200]]), some ([[],
      ["青眼白龙"], [], [], ["禁忌的圣杯", "大薰风的球风", "薰风的神官 穆斯托"], [], [], []], [[6200, 8000], [], [3000], [], [2500]]),
      some ([["大薰风的球风"], ["青眼白龙"], [], [], ["禁忌的圣杯", "薰风的神官 穆斯托"], [], [], []], [[8000, 7200], [2000], [3000],
      [1300], [2500]])] := by decide +kernel

/-- 大薰风的球风：用调整和调整以外的「薰风」怪兽同调召唤成功时，可以把自己墓地 1 张「薰风」卡加入手卡，魔法·陷阱卡、刚用掉的素材都行，不加入也行。别的卡、别的素材、2 只都不是调整不行；用死者苏生特殊召唤的场合不能发动。 -/
theorem puzzle1022_synchro_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let k := daigustoSphreez; let u := gustoGulldo.toMonster; let v := gustoCodor.toMonster;
    let e := [Action.extraSummon 0 [0, 1] false];
    let t := fun (i : Nat) => [Action.trigger 0 (some (.grave .mine i))];
    let s := fun (h : List Card) (m : List Monster) (l : List Card) => State.setup
      { hand := h, monsters := m, grave := l, extra := [k], deck := [umi] } { deck := [hinotama] };
    [see (s [] [u, v] [whirlwindOfGusto, hyo]) (e ++ t 0 ++ p),
      see (s [] [u, v] [whirlwindOfGusto, hyo]) (e ++ t 3 ++ p),
      see (s [] [u, v] [whirlwindOfGusto, hyo]) (e ++ t 1),
      see (s [] [u, v] [whirlwindOfGusto, hyo]) (e ++ [.pass]),
      see (s [] [u, hunterDragon.toMonster] [whirlwindOfGusto]) e, see (s [] [v, v] [whirlwindOfGusto]) e,
      see (s [monsterReborn] [] [whirlwindOfGusto, { k with proper := true }])
        ([.activate 0 (some (.grave .mine 1))] ++ p ++ t 0),
      see (s [monsterReborn] [] [whirlwindOfGusto, { k with proper := true }])
        ([.activate 0 (some (.grave .mine 1))] ++ p)] =
    [some ([["大薰风的球风"], [], ["薰风的旋风"], [], ["冰", "薰风鹏", "薰风鹫"], [], [], []], [[8000, 8000], [2000], [], [1300],
      []]), some ([["大薰风的球风"], [], ["薰风鹫"], [], ["薰风的旋风", "冰", "薰风鹏"], [], [], []], [[8000, 8000], [2000], [],
      [1300], []]), none, some ([["大薰风的球风"], [], [], [], ["薰风的旋风", "冰", "薰风鹏", "薰风鹫"], [], [], []], [[8000,
      8000], [2000], [], [1300], []]), none, none, none, some ([["大薰风的球风"], [], [], [], ["薰风的旋风", "死者苏生"], [],
      [], []], [[8000, 8000], [2000], [], [1300], []])] := by decide +kernel

/-- 自然蚊：别的「自然」怪兽的战斗发生的对自己的战斗伤害由对方代受，这张卡自己的、别的怪兽的不算；2 只自然蚊的话互相都有。自己场上有别的表侧表示的「自然」怪兽的话，对方不能攻击这张卡，里侧表示的、别的怪兽不算；
2 只自然蚊的话 2 只都不能攻击，也不能直接攻击。 -/
theorem puzzle1022_mosquito_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let k := naturiaMosquito.toMonster; let n := naturiaGuardian.toMonster;
    let s := fun (m o : List Monster) => State.setup
      { monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [k, n] [g]) (b ++ a 1 0), see (s [k, n] [g]) (b ++ a 0 0), see (s [k, y] [g]) (b ++ a 1 0),
      see (s [k, k] [g]) (b ++ a 0 0), see (s [y] [k, n]) (b ++ a 0 1),
      see (s [y] [k, n]) (b ++ [.attack 0 (some 0)]), see (s [y] [k]) (b ++ a 0 0),
      see (s [y] [k, d]) (b ++ a 0 0),
      see (s [y] [k, naturiaGuardian.toMonster .faceDown]) (b ++ a 0 0),
      see (s [y] [k, k]) (b ++ [.attack 0 (some 0)]), see (s [y] [k, k]) (b ++ [.attack 0 none])] =
    [some ([["自然蚊"], ["青眼白龙"], [], [], ["自然守护者"], [], [], []], [[8000, 6600], [200], [3000], [300], [2500]]),
      some ([["自然守护者"], ["青眼白龙"], [], [], ["自然蚊"], [], [], []], [[5200, 8000], [1600], [3000], [400], [2500]]),
      some ([["自然蚊"], ["青眼白龙"], [], [], ["巨斧袭击者"], [], [], []], [[6700, 8000], [200], [3000], [300], [2500]]),
      some ([["自然蚊"], ["青眼白龙"], [], [], ["自然蚊"], [], [], []], [[8000, 5200], [200], [3000], [300], [2500]]),
      some ([["巨斧袭击者"], ["自然蚊"], [], [], [], ["自然守护者"], [], []], [[7900, 8000], [1700], [200], [1150], [300]]),
      none, some ([["巨斧袭击者"], [], [], [], [], ["自然蚊"], [], []], [[8000, 6500], [1700], [], [1150], []]),
      some ([["巨斧袭击者"], ["冰"], [], [], [], ["自然蚊"], [], []], [[8000, 6500], [1700], [800], [1150], [1200]]),
      some ([["巨斧袭击者"], ["自然守护者"], [], [], [], ["自然蚊"], [], []], [[8000, 6500], [1700], [1600], [1150], [400]]),
      none, none] := by decide +kernel

/-! ## 残局 1023：先史遗产 水晶外星人

自己只剩 800 基本分，手卡有禁忌的圣杯（1 只表侧表示怪兽的攻击力上升 400，效果无效）和突进（攻击力上升 700），场上有青眼白龙（攻 3000）和巨斧袭击者（攻 1700）。
对方场上有带着 1 个超量素材的先史遗产 水晶外星人（攻 2100；被选择作为攻击对象时，可以取除 1 个超量素材，这个回合不会被破坏，战斗发生的对自己的战斗伤害由对方代受）。

不用禁忌的圣杯就打过去的话，900 伤害由自己代受，先输了。对先史遗产 水晶外星人用禁忌的圣杯（等它发动之后再连锁也行），它的攻击力变成 2500，效果无效，青眼白龙打倒它，巨斧袭击者用突进直接攻击：
3000 − 2500 + 1700 + 700。 -/

def puzzle1023 (lp : Nat) : State :=
  State.setup
    { lp := 800, hand := [forbiddenChalice, rushRecklessly],
      monsters := [blueEyesWhiteDragon.toMonster, axeRaider.toMonster] }
    { lp, monsters := [{ special chronomalyCrystalChrononaut.toMonster .extra with xyzMats := [(hyo, false)] }] }

theorem puzzle1023_line :
    (puzzle1023 2900).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle1023_wins : (puzzle1023 2900).Wins := by win_search

theorem puzzle1023_lp2901 : ¬ (puzzle1023 2901).Wins := by no_win_search

/-- 先史遗产 水晶外星人：被选择作为攻击对象时，可以取除 1 个超量素材，这个回合不会被战斗·效果破坏，战斗发生的对自己的战斗伤害由对方代受；这个回合的下一次战斗也算，地碎也破坏不了。1 回合只有 1 次，没有超量素材、
自己去攻击、别的怪兽被攻击的场合不能发动。 -/
theorem puzzle1023_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let w := fun (i : Nat) (j : Option Nat) (t : Option Target) (c : List Nat) => [Action.attack i j, .trigger 0 t c]
      ++ p; let v := fun (i j : Nat) (t : Option Target) (c : List Nat) => w i (some j) t c ++ p;
      let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let u := fun (l : List Card) =>
      { special chronomalyCrystalChrononaut.toMonster .extra with xyzMats := l.map (·, false) };
      let k := u [hyo, petitDragon];
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [g] [k]) (b ++ v 0 0 none [0]), see (s [] [g] [k]) (b ++ [.attack 0 (some 0), .pass] ++ p ++ p),
      see (s [] [g] [u []]) (b ++ [.attack 0 (some 0), .trigger 0 none [0]]),
      see (s [] [g, g] [k]) (b ++ v 0 0 none [0] ++ a 1 0),
      see (s [] [g, g] [k]) (b ++ v 0 0 none [0] ++ [.attack 1 (some 0), .trigger 0 none [0]]),
      see (s [smashingGround] [g] [k]) (b ++ v 0 0 none [1] ++ [.toMain2, .activate 0 none] ++ p),
      see (s [smashingGround] [g] [k]) [.activate 0 none, .pass, .pass],
      see (s [] [k] [g]) (b ++ [.attack 0 (some 0), .trigger 0 none [0]]), see (s [] [k] [g]) (b ++ a 0 0),
      see (s [] [y] [k]) (b ++ v 0 0 none [0]),
      see (s [] [g] [k, d]) (b ++ [.attack 0 (some 1), .trigger 0 none [0]]),
      see (s [] [g] [k, k]) (b ++ v 0 0 none [0])] =
    [some ([["青眼白龙"], ["先史遗产 水晶外星人"], [], [], [], ["冰"], [], []], [[7100, 8000], [3000], [2100], [2500],
      [1000]]), some ([["青眼白龙"], [], [], [], [], ["先史遗产 水晶外星人", "冰", "小龙"], [], []], [[8000, 7100], [3000], [],
      [2500], []]), none, some ([["青眼白龙", "青眼白龙"], ["先史遗产 水晶外星人"], [], [], [], ["冰"], [], []], [[6200, 8000],
      [3000, 3000], [2100], [2500, 2500], [1000]]), none, some ([["青眼白龙"], ["先史遗产 水晶外星人"], [], [], ["地碎"],
      ["小龙"], [], []], [[7100, 8000], [3000], [2100], [2500], [1000]]), some ([["青眼白龙"], [], [], [], ["地碎"],
      ["先史遗产 水晶外星人", "冰", "小龙"], [], []], [[8000, 8000], [3000], [], [2500], []]), none, some ([[], ["青眼白龙"],
      [], [], ["先史遗产 水晶外星人", "冰", "小龙"], [], [], []], [[7100, 8000], [], [3000], [], [2500]]), some ([[],
      ["先史遗产 水晶外星人"], [], [], ["巨斧袭击者"], ["冰"], [], []], [[7600, 8000], [], [2100], [], [1000]]), none,
      some ([["青眼白龙"], ["先史遗产 水晶外星人", "先史遗产 水晶外星人"], [], [], [], ["冰"], [], []], [[7100, 8000], [3000], [2100,
      2100], [2500], [1000, 1000]])] := by decide +kernel

/-- 超量召唤：先史遗产 水晶外星人用 2 只 3 星怪兽，烈华炮舰 抚子用 3 只 3 星怪兽，No.54 反骨斗士 狮心用 3 只 1 星怪兽，No.105 燃烧拳击手 流星之指套拳士用 3 只 4 星怪兽，
No.72 行列怪兽 战车之飞车用 2 只 6 星怪兽，No.28 巨神蛾用 2 只 7 星怪兽；星数、数量不对的不行。No.73 激泷神 渊涛要水属性的 5 星怪兽。 -/
theorem puzzle1023_xyz_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let u := hyo.toMonster; let v := hunterDragon.toMonster;
    let s := fun (e : Card) (m : List Monster) => State.setup
      { monsters := m, extra := [e], deck := [umi] } { deck := [hinotama] }; let n := bunilla.toMonster;
      let c := battlinBoxerSwitchitter.toMonster;
    [see (s chronomalyCrystalChrononaut [u, v]) [.extraSummon 0 [0, 1] false],
      see (s chronomalyCrystalChrononaut [u, petitDragon.toMonster]) [.extraSummon 0 [0, 1] false],
      see (s number54LionHeart [n, n, n]) [.extraSummon 0 [0, 1, 2] false],
      see (s number54LionHeart [n, n]) [.extraSummon 0 [0, 1] false],
      see (s number105BattlinBoxerStarCestus [c, axeRaider.toMonster, c]) [.extraSummon 0 [0, 1, 2] false],
      see (s number105BattlinBoxerStarCestus [c, c]) [.extraSummon 0 [0, 1] false],
      see (s number72ShogiRook [garvas.toMonster, garvas.toMonster]) [.extraSummon 0 [0, 1] false],
      see (s number73AbyssSplash [battleSteer.toMonster, battleSteer.toMonster]) [.extraSummon 0 [0, 1] false],
      see (s battlecruiserDianthus [u, v, u]) [.extraSummon 0 [0, 1, 2] false],
      see (s battlecruiserDianthus [u, v]) [.extraSummon 0 [0, 1] false],
      see (s number28TitanicMoth [redEyesBlackDragon.toMonster, seiyaryu.toMonster]) [.extraSummon 0 [0, 1] false]] =
    [some ([["先史遗产 水晶外星人"], [], [], [], [], [], [], []], [[8000, 8000], [2100], [], [1000], []]), none,
      some ([["No.54 反骨斗士 狮心"], [], [], [], [], [], [], []], [[8000, 8000], [100], [], [100], []]), none,
      some ([["No.105 燃烧拳击手 流星之指套拳士"], [], [], [], [], [], [], []], [[8000, 8000], [2500], [], [1600], []]),
      none, some ([["No.72 行列怪兽 战车之飞车"], [], [], [], [], [], [], []], [[8000, 8000], [2500], [], [1200], []]),
      none, some ([["烈华炮舰 抚子"], [], [], [], [], [], [], []], [[8000, 8000], [2100], [], [1800], []]), none,
      some ([["No.28 巨神蛾"], [], [], [], [], [], [], []], [[8000, 8000], [2400], [], [2200], []])] := by decide +kernel

/-- No.54 反骨斗士 狮心：攻击表示的场合不会被战斗破坏。这张卡和对方怪兽战斗的伤害计算时可以取除 1 个超量素材，那次战斗的伤害由对方代受；没有超量素材、直接攻击、别的怪兽战斗、攻击宣言时不行，1 次战斗只有 1 次。
自己因为这张卡的战斗受到战斗伤害的话必须发动，给与对方一样多的伤害。效果无效的话只是自己受到伤害。 -/
theorem puzzle1023_heart_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let u := fun (l : List Card) => { special number54LionHeart.toMonster .extra with xyzMats := l.map (·, false) };
    let k := u [bunilla, bunilla]; let q := fun (i : Nat) => [Action.quick i none [0]];
    let f := fun (i j : Nat) => [Action.attack i (some j)] ++ p;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [k] [g]) (b ++ f 0 0 ++ q 0 ++ p), see (s [] [k] [g]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p),
      see (s [] [k] [g]) (b ++ a 0 0 ++ [.pass]), see (s [] [k] [g]) (b ++ f 0 0 ++ q 0 ++ p ++ q 0),
      see (s [] [u []] [hunterDragon.toMonster .defense]) (b ++ f 0 0 ++ q 0),
      see (s [] [k] []) (b ++ [.attack 0 none] ++ p ++ q 0),
      see (s [] [k, y] [g]) (b ++ f 1 0 ++ q 0), see (s [] [k, y] [g]) (b ++ a 1 0 ++ [.trigger 0 none]),
      see (s [forbiddenChalice] [k] [g]) (b ++ [.attack 0 (some 0)] ++ q 0),
      see (s [] [y] [k]) (b ++ f 0 0 ++ [.pass] ++ q 0 ++ p),
      see (s [] [y] [k]) (b ++ a 0 0 ++ [.trigger 0 none] ++ p),
      see (s [] [y] [{ u [bunilla] with pos := .defense }]) (b ++ a 0 0),
      see (s [forbiddenChalice] [k] [g]) ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ a 0 0)] =
    [some ([["No.54 反骨斗士 狮心"], ["青眼白龙"], [], [], ["小白兔"], [], [], []], [[8000, 5100], [100], [3000], [100],
      [2500]]), some ([["No.54 反骨斗士 狮心"], ["青眼白龙"], [], [], [], [], [], []], [[5100, 5100], [100], [3000],
      [100], [2500]]), none, none, none, none, none, none, none, some ([["巨斧袭击者"], ["No.54 反骨斗士 狮心"], [], [],
      [], ["小白兔"], [], []], [[6400, 8000], [1700], [100], [1150], [100]]), some ([["巨斧袭击者"], ["No.54 反骨斗士 狮心"],
      [], [], [], [], [], []], [[6400, 6400], [1700], [100], [1150], [100]]), some ([["巨斧袭击者"], [], [], [], [],
      ["No.54 反骨斗士 狮心", "小白兔"], [], []], [[8000, 8000], [1700], [], [1150], []]), some ([["No.54 反骨斗士 狮心"],
      ["青眼白龙"], [], [], ["禁忌的圣杯"], [], [], []], [[5500, 8000], [500], [3000], [100], [2500]])] := by decide +kernel

/-- No.105 燃烧拳击手 流星之指套拳士：自己的「燃烧拳击手」怪兽（也算这张卡自己）和对方怪兽战斗的战斗步骤，取除 1 个超量素材，那只对方怪兽的效果无效（亚马逊剑士就不能让对方代受了），自己的怪兽不会被那次战斗破坏，
伤害由对方代受；对方攻击的时候也行。别的怪兽、里侧表示的怪兽战斗、直接攻击、没有超量素材、伤害计算时、主要阶段都不行。1 次战斗只有 1 次，下一次战斗可以再发动。 -/
theorem puzzle1023_cestus_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let u := fun (l : List Card) =>
      { special number105BattlinBoxerStarCestus.toMonster .extra with xyzMats := l.map (·, false) };
      let k := u [hyo, petitDragon]; let q := fun (i c : Nat) => [Action.quick i none [c]];
      let n := battlinBoxerSwitchitter.toMonster; let m := amazonessSwordsWoman.toMonster;
    let s := fun (m o : List Monster) => State.setup
      { monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [k] [g]) (b ++ [.attack 0 (some 0)] ++ q 0 0 ++ p ++ p),
      see (s [n, k] [g]) (b ++ [.attack 0 (some 0)] ++ q 1 1 ++ p ++ p), see (s [n, k] [g]) (b ++ a 0 0),
      see (s [y, k] [g]) (b ++ [.attack 0 (some 0)] ++ q 1 0),
      see (s [n, u []] [g]) (b ++ [.attack 0 (some 0)] ++ q 1 0),
      see (s [k] []) (b ++ [.attack 0 none] ++ q 0 0),
      see (s [k] [m]) (b ++ a 0 0), see (s [k] [m]) (b ++ [.attack 0 (some 0)] ++ q 0 0 ++ p ++ p),
      see (s [k] [g]) (b ++ [.attack 0 (some 0)] ++ q 0 0 ++ p ++ q 0 0),
      see (s [n, k] [g])
        (b ++ [.attack 0 (some 0)] ++ q 1 0 ++ p ++ p ++ [.attack 1 (some 0)] ++ q 1 0 ++ p ++ p),
      see (s [k] [g]) (b ++ [.attack 0 (some 0)] ++ p ++ q 0 0),
      see (s [k] [g]) (q 0 0), see (s [y] [n, k]) (b ++ [.attack 0 (some 0), .pass] ++ q 1 0 ++ p ++ p),
      see (s [y] [d, k]) (b ++ [.attack 0 (some 0), .pass] ++ q 1 0),
      see (s [y] [battlinBoxerSparrer.toMonster .faceDown, k]) (b ++ [.attack 0 (some 0), .pass] ++ q 1 0)] =
    [some ([["No.105 燃烧拳击手 流星之指套拳士"], ["青眼白龙"], [], [], ["冰"], [], [], []], [[8000, 7500], [2500], [3000],
      [1600], [2500]]), some ([["燃烧拳击手 左右开弓拳手", "No.105 燃烧拳击手 流星之指套拳士"], ["青眼白龙"], [], [], ["小龙"], [], [], []],
      [[8000, 6500], [1500, 2500], [3000], [1400, 1600], [2500]]), some ([["No.105 燃烧拳击手 流星之指套拳士"], ["青眼白龙"],
      [], [], ["燃烧拳击手 左右开弓拳手"], [], [], []], [[6500, 8000], [2500], [3000], [1600], [2500]]), none, none, none,
      some ([["No.105 燃烧拳击手 流星之指套拳士"], [], [], [], [], ["亚马逊剑士"], [], []], [[7000, 8000], [2500], [], [1600],
      []]), some ([["No.105 燃烧拳击手 流星之指套拳士"], [], [], [], ["冰"], ["亚马逊剑士"], [], []], [[8000, 7000], [2500], [],
      [1600], []]), none, some ([["燃烧拳击手 左右开弓拳手", "No.105 燃烧拳击手 流星之指套拳士"], ["青眼白龙"], [], [], ["冰", "小龙"], [],
      [], []], [[8000, 6000], [1500, 2500], [3000], [1400, 1600], [2500]]), none, none, some ([["巨斧袭击者"],
      ["燃烧拳击手 左右开弓拳手", "No.105 燃烧拳击手 流星之指套拳士"], [], [], [], ["冰"], [], []], [[7800, 8000], [1700], [1500, 2500],
      [1150], [1400, 1600]]), none, none] := by decide +kernel

/-! ## 残局 1024：No.54 反骨斗士 狮心

自己剩下 3000 基本分，场上有 2 只No.54 反骨斗士 狮心（攻 100；攻击表示不会被战斗破坏；和对方怪兽战斗的伤害计算时，可以取除 1 个超量素材，那次战斗的伤害由对方代受；自己受到战斗伤害的话，给与对方一样多的伤害），
只有 1 只带着 1 个超量素材，还盖放着半伤不破（1 只怪兽的战斗发生的对自己的战斗伤害变成一半）。对方场上有青眼白龙（攻 3000）。

没有超量素材的那只攻击，自己受到 2900 伤害，还剩 100，对方也受到 2900；另 1 只取除超量素材攻击，2900 由对方代受：2900 + 2900。有超量素材的那只不取除就攻击的话，另 1 只就不能再攻击了。用了半伤不破，
自己受到的少一半，给与对方的也少一半。 -/

def puzzle1024 (lp : Nat) : State :=
  State.setup
    { lp := 3000, spellTraps := [halfUnbreak.toSet],
      monsters := [special number54LionHeart.toMonster .extra,
        { special number54LionHeart.toMonster .extra with xyzMats := [(bunilla, false)] }] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle1024_line :
    (puzzle1024 5800).isLethal [.activateSet 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .quick 1 none [0], .pass, .pass] = true := by decide +kernel

theorem puzzle1024_wins : (puzzle1024 5800).Wins := by win_search

theorem puzzle1024_lp5801 : ¬ (puzzle1024 5801).Wins := by no_win_search

/-- 次元壁：对方怪兽的攻击宣言时发动，这次战斗让自己受到的战斗伤害由对方承受，直接攻击的时候也行；对方自己受到的伤害不变，下一次攻击不算。连锁发动 2 张还是由对方承受，攻击的是亚马逊剑士也不会再弹回来。主要阶段、
别的时点不能发动。 -/
theorem puzzle1024_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let g := blueEyesWhiteDragon.toMonster;
    let x := fun (i : Nat) (t : Option Target) => [Action.pass, .activateSet i t];
    let k := dimensionWall.toSet; let e := hyo.toMonster; let m := amazonessSwordsWoman.toMonster;
    let f := [Action.attack 0 none];
    let s := fun (h : List Card) (l : List SetCard) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, spellTraps := l, deck := [hinotama] };
    [see (s [] [k] [y] [e]) (b ++ [.attack 0 (some 0)] ++ x 0 none ++ p ++ p),
      see (s [] [k] [y] []) (b ++ f ++ x 0 none ++ p ++ p),
      see (s [] [k] [y] [g]) (b ++ [.attack 0 (some 0)] ++ x 0 none ++ p ++ p),
      see (s [] [k] [y] [d]) (b ++ [.attack 0 (some 0)] ++ x 0 none ++ p ++ p),
      see (s [] [k] [m] []) (b ++ f ++ x 0 none ++ p ++ p),
      see (s [] [k] [y, y] []) (b ++ f ++ x 0 none ++ p ++ p ++ [.attack 1 none] ++ p ++ p),
      see (s [] [k, k] [y] []) (b ++ f ++ x 0 none ++ x 0 none ++ p ++ p),
      see (s [axeRaider] [k] [] []) ([.summon 0 []] ++ x 0 none),
      see (s [] [k] [y] []) (b ++ f ++ p ++ [.pass, .activateSet 0 none]),
      see (s [] [k, halfUnbreak.toSet] [y] [e]) (b ++ [.attack 0 (some 0)]
        ++ x 0 none ++ x 0 (some (.monster .opp 0)) ++ p ++ p)] =
    [some ([["巨斧袭击者"], [], [], [], [], ["次元壁", "冰"], [], []], [[7100, 8000], [1700], [], [1150], []]),
      some ([["巨斧袭击者"], [], [], [], [], ["次元壁"], [], []], [[6300, 8000], [1700], [], [1150], []]), some ([[],
      ["青眼白龙"], [], [], ["巨斧袭击者"], ["次元壁"], [], []], [[6700, 8000], [], [3000], [], [2500]]), some ([["巨斧袭击者"],
      [], [], [], [], ["次元壁", "冰"], [], []], [[8000, 8000], [1700], [], [1150], []]), some ([["亚马逊剑士"], [], [],
      [], [], ["次元壁"], [], []], [[6500, 8000], [1500], [], [1600], []]), some ([["巨斧袭击者", "巨斧袭击者"], [], [], [],
      [], ["次元壁"], [], []], [[6300, 6300], [1700, 1700], [], [1150, 1150], []]), some ([["巨斧袭击者"], [], [], [],
      [], ["次元壁", "次元壁"], [], []], [[6300, 8000], [1700], [], [1150], []]), none, none, some ([["巨斧袭击者"], ["冰"],
      [], [], [], ["半伤不破", "次元壁"], [], []], [[7100, 8000], [1700], [800], [1150], [1200]])] := by decide +kernel

/-- 半伤不破：场上 1 只怪兽这个回合不会被战斗破坏，那只怪兽的战斗发生的对自己的战斗伤害变成一半；对方的怪兽、里侧表示的怪兽也能选择。对方受到的伤害不变，用 2 张也只是一半，别的怪兽的战斗不算；
由对方代受的伤害不是自己受到的，不会减半。场上没有怪兽的话不能发动。 -/
theorem puzzle1024_half_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let x := fun (i : Nat) (t : Option Target) => [Action.pass, .activateSet i t];
    let k := halfUnbreak.toSet; let e := hyo.toMonster; let m := amazonessSwordsWoman.toMonster;
    let c := fun (t : Target) => [Action.activateSet 0 (some t)] ++ p;
    let s := fun (n l : List SetCard) (m o : List Monster) => State.setup
      { spellTraps := n, monsters := m, deck := [umi] }
      { monsters := o, spellTraps := l, deck := [hinotama] };
    [see (s [] [k] [y] [e]) (b ++ [.attack 0 (some 0)] ++ x 0 (some (.monster .opp 0)) ++ p ++ p),
      see (s [k] [] [y] [g]) (c (.monster .mine 0) ++ b ++ a 0 0),
      see (s [k] [] [y] [g]) (c (.monster .opp 0) ++ b ++ a 0 0),
      see (s [k] [] [y] [axeRaider.toMonster .faceDown]) (c (.monster .opp 0) ++ b ++ a 0 0),
      see (s [k] [] [m] [g]) (c (.monster .mine 0) ++ b ++ a 0 0),
      see (s [k, k] [] [y] [g]) (c (.monster .mine 0) ++ c (.monster .mine 0) ++ b ++ a 0 0),
      see (s [k] [] [y] []) (c (.monster .mine 0) ++ b ++ [.attack 0 none] ++ p ++ p),
      see (s [k] [] [y, y] [g]) (c (.monster .mine 0) ++ b ++ a 1 0),
      see (s [k] [] [] []) (c (.monster .mine 0)),
      see (s [] [k] [y] [d]) (b ++ [.attack 0 (some 0)] ++ x 0 (some (.monster .opp 0)) ++ p ++ p)] =
    [some ([["巨斧袭击者"], ["冰"], [], [], [], ["半伤不破"], [], []], [[8000, 7550], [1700], [800], [1150], [1200]]),
      some ([["巨斧袭击者"], ["青眼白龙"], [], [], ["半伤不破"], [], [], []], [[7350, 8000], [1700], [3000], [1150],
      [2500]]), some ([[], ["青眼白龙"], [], [], ["半伤不破", "巨斧袭击者"], [], [], []], [[7350, 8000], [], [3000], [],
      [2500]]), some ([["巨斧袭击者"], ["巨斧袭击者"], [], [], ["半伤不破"], [], [], []], [[8000, 8000], [1700], [1700],
      [1150], [1150]]), some ([["亚马逊剑士"], ["青眼白龙"], [], [], ["半伤不破"], [], [], []], [[8000, 6500], [1500],
      [3000], [1600], [2500]]), some ([["巨斧袭击者"], ["青眼白龙"], [], [], ["半伤不破", "半伤不破"], [], [], []], [[7350,
      8000], [1700], [3000], [1150], [2500]]), some ([["巨斧袭击者"], [], [], [], ["半伤不破"], [], [], []], [[8000,
      6300], [1700], [], [1150], []]), some ([["巨斧袭击者"], ["青眼白龙"], [], [], ["半伤不破", "巨斧袭击者"], [], [], []],
      [[6700, 8000], [1700], [3000], [1150], [2500]]), none, some ([["巨斧袭击者"], ["冰"], [], [], [], ["半伤不破"], [],
      []], [[8000, 8000], [1700], [800], [1150], [1200]])] := by decide +kernel

/-- 鬼计雪人：反转时可以选择场上 1 只「鬼计」怪兽，对方的也行，那只怪兽这个回合不会被战斗·效果破坏（地碎也破坏不了）；不发动也行。别的怪兽、里侧表示的怪兽不行。 -/
theorem puzzle1024_yeti_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let f := ghostrickYeti.toMonster .faceDown; let k := ghostrickStein.toMonster;
    let t := fun (x : Target) => [Action.changePosition 0, .trigger 0 (some x)] ++ p;
    let c := [Action.activate 0 none] ++ p; let u := smashingGround;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [u] [f] [k]) (t (.monster .opp 0) ++ c), see (s [u] [f] [k]) ([.changePosition 0, .pass] ++ p ++ c),
      see (s [] [f, y] [k]) (t (.monster .opp 0) ++ b ++ a 1 0),
      see (s [] [f, k] [g]) (t (.monster .mine 1) ++ b ++ a 1 0), see (s [] [f, y] [k]) (t (.monster .mine 1)),
      see (s [] [f] [d]) (t (.monster .opp 0)),
      see (s [] [f] [ghostrickStein.toMonster .faceDown]) (t (.monster .opp 0))] =
    [some ([["鬼计雪人"], ["鬼计科学怪人"], [], [], ["地碎"], [], [], []], [[8000, 8000], [300], [1600], [2000], [0]]),
      some ([["鬼计雪人"], [], [], [], ["地碎"], ["鬼计科学怪人"], [], []], [[8000, 8000], [300], [], [2000], []]),
      some ([["鬼计雪人", "巨斧袭击者"], ["鬼计科学怪人"], [], [], [], [], [], []], [[8000, 7900], [300, 1700], [1600], [2000,
      1150], [0]]), some ([["鬼计雪人", "鬼计科学怪人"], ["青眼白龙"], [], [], [], [], [], []], [[6600, 8000], [300, 1600],
      [3000], [2000, 0], [2500]]), none, none, none] := by decide +kernel

/-! ## 残局 1025：背信圣徒 森厄狼母、次元壁

自己场上有告死圣徒 濡血蝠鬼（攻 2000，「蓟花」怪兽）、巨斧袭击者（攻 1700）和背信圣徒 森厄狼母（攻 1900；自己别的「蓟花」怪兽给与对方的战斗伤害变成 2 倍；对方把效果发动时，可以把这张卡解放，那个效果无效）。
对方场上没有怪兽，盖放着次元壁（这次战斗让自己受到的战斗伤害由对方承受）。

背信圣徒 森厄狼母和巨斧袭击者先直接攻击，告死圣徒 濡血蝠鬼最后攻击。对方在最后发动次元壁的话，背信圣徒 森厄狼母已经攻击过了，解放它让次元壁无效，伤害就不是 2 倍：1900 + 1700 + 2000。对方早一点发动的话，
最后的伤害是 4000。告死圣徒 濡血蝠鬼先攻击的话，对方马上发动次元壁，解放背信圣徒 森厄狼母就少了它的攻击，只有 2000 + 1700。 -/

def puzzle1025 (lp : Nat) : State :=
  State.setup
    { monsters := [special azaminaMuRcielago.toMonster .extra, axeRaider.toMonster,
        special azaminaIliaSilvia.toMonster .extra] }
    { lp, spellTraps := [dimensionWall.toSet] }

theorem puzzle1025_line :
    (puzzle1025 5600).isLethal [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle1025_wins : (puzzle1025 5600).Wins := by win_search

theorem puzzle1025_lp5601 : ¬ (puzzle1025 5601).Wins := by no_win_search

/-- 拒绝棉羊：这张卡的战斗发生的对对方的战斗伤害由自己代受，所以直接攻击、打赢了都是自己受到伤害。没有被战斗破坏、自己受到了战斗伤害的话必须发动，回到手卡；被破坏的场合、别的怪兽的战斗不发动（卡片文字；
ygopro 里那时还没有决定破坏，照样回到手卡）。和亚马逊剑士战斗，伤害也只换一次人。效果无效的话普通地给与对方伤害。 -/
theorem puzzle1025_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster;
    let k := boycotton.toMonster; let e := boycotton.toMonster .defense; let t := [Action.trigger 0 none] ++ p;
    let m := amazonessSwordsWoman.toMonster; let f := [Action.attack 0 none] ++ p ++ p;
    let s := fun (n : List SetCard) (m o : List Monster) => State.setup
      { spellTraps := n, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [] [k] []) (b ++ f ++ t), see (s [] [k] []) (b ++ f ++ [.pass]),
      see (s [] [k] [hyo.toMonster]) (b ++ a 0 0 ++ t), see (s [] [k] [y]) (b ++ a 0 0),
      see (s [] [k] [y]) (b ++ a 0 0 ++ [.trigger 0 none]),
      see (s [halfUnbreak.toSet] [k] [y]) ([.activateSet 0 (some (.monster .mine 0))] ++ p ++ b ++ a 0 0 ++ t),
      see (s [] [y] [e]) (b ++ a 0 0 ++ t), see (s [] [y] [boycotton.toMonster .faceDown]) (b ++ a 0 0 ++ t),
      see (s [] [y] [k]) (b ++ a 0 0), see (s [] [m] [e]) (b ++ a 0 0 ++ t),
      see (s [] [k] [d]) (b ++ a 0 0 ++ t),
      see (s [] [k, y] []) (b ++ [.attack 1 none] ++ p ++ p),
      see (State.setup { hand := [forbiddenChalice], monsters := [k], deck := [umi] } { deck := [hinotama] })
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ b ++ f)] =
    [some ([[], [], ["拒绝棉羊"], [], [], [], [], []], [[7000, 8000], [], [], [], []]), none, some ([[], [],
      ["拒绝棉羊"], [], [], ["冰"], [], []], [[7800, 8000], [], [], [], []]), some ([[], ["巨斧袭击者"], [], [],
      ["拒绝棉羊"], [], [], []], [[7300, 8000], [], [1700], [], [1150]]), none, some ([[], ["巨斧袭击者"], ["拒绝棉羊"], [],
      ["半伤不破"], [], [], []], [[7650, 8000], [], [1700], [], [1150]]), some ([["巨斧袭击者"], [], [], ["拒绝棉羊"], [],
      [], [], []], [[8000, 7200], [1700], [], [1150], []]), some ([["巨斧袭击者"], [], [], ["拒绝棉羊"], [], [], [],
      []], [[8000, 7200], [1700], [], [1150], []]), some ([["巨斧袭击者"], [], [], [], [], ["拒绝棉羊"], [], []],
      [[8000, 7300], [1700], [], [1150], []]), some ([["亚马逊剑士"], [], [], ["拒绝棉羊"], [], [], [], []], [[8000,
      7000], [1500], [], [1600], []]), some ([[], ["冰"], ["拒绝棉羊"], [], [], [], [], []], [[7800, 8000], [],
      [800], [], [1200]]), some ([["拒绝棉羊", "巨斧袭击者"], [], [], [], [], [], [], []], [[8000, 6300], [1000, 1700],
      [], [2500, 1150], []]), some ([["拒绝棉羊"], [], [], [], ["禁忌的圣杯"], [], [], []], [[8000, 6600], [1400], [],
      [2500], []])] := by decide +kernel

/-- 阿兹特克石像：被攻击的场合，对方受到的战斗伤害变成 2 倍，里侧表示的也行；对方没有受到伤害、自己去攻击的场合、效果无效的场合不变。断层地带：守备表示的岩石族怪兽被攻击，攻击怪兽的控制者受到的战斗伤害变成 2 倍；
攻击表示的、别的种族的不算。2 张一起还是 2 倍。 -/
theorem puzzle1025_statue_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let y := axeRaider.toMonster;
    let k := stoneStatueOfTheAztecs.toMonster .defense; let u := canyon.toFaceUp; let q := giantSoldierOfStone;
    let r := q.toMonster .defense; let l := mysticalElf.toMonster .defense;
    let s := fun (h : List Card) (n v : List SetCard) (m o : List Monster) => State.setup
      { hand := h, spellTraps := n, monsters := m, deck := [umi] }
        { spellTraps := v, monsters := o, deck := [hinotama] };
    [see (s [] [] [] [y] [k]) (b ++ a 0 0),
      see (s [] [] [] [y] [stoneStatueOfTheAztecs.toMonster .faceDown]) (b ++ a 0 0),
      see (s [] [] [] [hyo.toMonster] [stoneStatueOfTheAztecs.toMonster]) (b ++ a 0 0),
      see (s [] [] [] [stoneStatueOfTheAztecs.toMonster] [y]) (b ++ a 0 0),
      see (s [forbiddenChalice] [] [] [y] [k]) ([.activate 0 (some (.monster .opp 0))] ++ p ++ b ++ a 0 0),
      see (s [] [] [u] [y] [r]) (b ++ a 0 0),
      see (s [canyon] [] [] [y] [r]) ([.activate 0 none] ++ p ++ b ++ a 0 0),
      see (s [] [] [u] [y] [q.toMonster .faceDown]) (b ++ a 0 0), see (s [] [] [u] [y] [l]) (b ++ a 0 0),
      see (s [] [] [u] [hyo.toMonster] [q.toMonster]) (b ++ a 0 0), see (s [] [] [u] [y] [k]) (b ++ a 0 0),
      see (s [] [] [] [y] [r]) (b ++ a 0 0)] =
    [some ([["巨斧袭击者"], ["阿兹特克石像"], [], [], [], [], [], []], [[7400, 8000], [1700], [300], [1150], [2000]]),
      some ([["巨斧袭击者"], ["阿兹特克石像"], [], [], [], [], [], []], [[7400, 8000], [1700], [300], [1150], [2000]]),
      some ([["冰"], [], [], [], [], ["阿兹特克石像"], [], []], [[8000, 7500], [800], [], [1200], []]), some ([[],
      ["巨斧袭击者"], [], [], ["阿兹特克石像"], [], [], []], [[6600, 8000], [], [1700], [], [1150]]), some ([["巨斧袭击者"],
      ["阿兹特克石像"], [], [], ["禁忌的圣杯"], [], [], []], [[7700, 8000], [1700], [700], [1150], [2000]]),
      some ([["巨斧袭击者"], ["岩石巨兵"], [], [], [], [], [], ["断层地带"]], [[7400, 8000], [1700], [1300], [1150],
      [2000]]), some ([["巨斧袭击者"], ["岩石巨兵"], [], [], [], [], ["断层地带"], []], [[7400, 8000], [1700], [1300],
      [1150], [2000]]), some ([["巨斧袭击者"], ["岩石巨兵"], [], [], [], [], [], ["断层地带"]], [[7400, 8000], [1700],
      [1300], [1150], [2000]]), some ([["巨斧袭击者"], ["圣精灵"], [], [], [], [], [], ["断层地带"]], [[7700, 8000], [1700],
      [800], [1150], [2000]]), some ([[], ["岩石巨兵"], [], [], ["冰"], [], [], ["断层地带"]], [[7500, 8000], [], [1300],
      [], [2000]]), some ([["巨斧袭击者"], ["阿兹特克石像"], [], [], [], [], [], ["断层地带"]], [[7400, 8000], [1700], [300],
      [1150], [2000]]), some ([["巨斧袭击者"], ["岩石巨兵"], [], [], [], [], [], []], [[7700, 8000], [1700], [1300],
      [1150], [2000]])] := by decide +kernel

/-- 龙脚兽 腕龙：可以把 1 只恐龙族怪兽解放来表侧表示上级召唤，别的怪兽要 2 只，盖放也要 2 只。1 回合 1 次可以变成里侧守备表示，之后还能反转召唤；反转召唤成功的场合必须发动，别的怪兽全部变成里侧守备表示。
被攻击的场合对方受到的战斗伤害变成 2 倍，自己去攻击的场合不变。 -/
theorem puzzle1025_brachion_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .mine, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let b := [Action.toBattle] ++ p; let a := fun (i j : Nat) => [Action.attack i (some j)] ++ p ++ p;
    let d := hyo.toMonster .defense; let y := axeRaider.toMonster; let g := blueEyesWhiteDragon.toMonster;
    let k := sauropodBrachion; let c := frostosaurus.toMonster;
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [umi] } { monsters := o, deck := [hinotama] };
    [see (s [k] [c] []) ([.summon 0 [0]] ++ p), see (s [k] [y] []) [.summon 0 [0]],
      see (s [k] [y, y] []) ([.summon 0 [0, 1]] ++ p), see (s [k] [c] []) [.set 0 [0]],
      see (s [] [k.toMonster] []) ([.ignite 0 [] none] ++ p),
      see (s [] [k.toMonster] []) ([.ignite 0 [] none] ++ p ++ [.changePosition 0]),
      see (s [] [k.toMonster .faceDown, y] [g, d]) ([.changePosition 0, .trigger 0 none] ++ p),
      see (s [] [k.toMonster .faceDown, y] [g]) [.changePosition 0, .pass],
      see (s [] [y] [k.toMonster .defense]) (b ++ a 0 0), see (s [] [y] [k.toMonster .faceDown]) (b ++ a 0 0),
      see (s [] [k.toMonster] [y]) (b ++ a 0 0),
      see (s [] [k.toMonster] [y]) ([.ignite 0 [] none] ++ p ++ [.ignite 0 [] none])] =
    [some ([["龙脚兽 腕龙"], [], [], [], ["冰霜腕龙"], [], [], []], [[8000, 8000], [1500], [], [3000], []]), none,
      some ([["龙脚兽 腕龙"], [], [], [], ["巨斧袭击者", "巨斧袭击者"], [], [], []], [[8000, 8000], [1500], [], [3000], []]),
      none, some ([["龙脚兽 腕龙"], [], [], [], [], [], [], []], [[8000, 8000], [1500], [], [3000], []]),
      some ([["龙脚兽 腕龙"], [], [], [], [], [], [], []], [[8000, 8000], [1500], [], [3000], []]), some ([["龙脚兽 腕龙",
      "巨斧袭击者"], ["青眼白龙", "冰"], [], [], [], [], [], []], [[8000, 8000], [1500, 1700], [3000, 800], [3000, 1150],
      [2500, 1200]]), none, some ([["巨斧袭击者"], ["龙脚兽 腕龙"], [], [], [], [], [], []], [[5400, 8000], [1700],
      [1500], [1150], [3000]]), some ([["巨斧袭击者"], ["龙脚兽 腕龙"], [], [], [], [], [], []], [[5400, 8000], [1700],
      [1500], [1150], [3000]]), some ([[], ["巨斧袭击者"], [], [], ["龙脚兽 腕龙"], [], [], []], [[7800, 8000], [],
      [1700], [], [1150]]), none] := by decide +kernel

end YuGiOh.Puzzles
