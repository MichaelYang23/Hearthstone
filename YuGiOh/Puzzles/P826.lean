import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 826～850

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 826：对手登场！

自己手卡有青眼白龙（攻 3000，8 星）、巨斧袭击者（攻 1700，4 星）和灵魂捕获者（破坏对方 1 只怪兽，对方回复 1000 基本分），盖放着对手登场！（以对方 1 只表侧表示怪兽为对象，从手卡特殊召唤 1 只相同等级的怪兽）；
对手场上有宇宙女王（攻 2900，8 星）和双生精灵（攻 1900，4 星），基本分 1800。

先以宇宙女王为对象特殊召唤青眼白龙，再用灵魂捕获者破坏宇宙女王：1100 + 1700 - 1000。 -/

def puzzle826 (lp : Nat) : State :=
  State.setup
    { hand := [blueEyesWhiteDragon, axeRaider, soulTaker], spellTraps := [aRivalAppears.toSet] }
    { lp, monsters := [cosmoQueen.toMonster, geminiElf.toMonster] }

theorem puzzle826_line :
    (puzzle826 1800).isLethal [.activateSet 0 (some (.monster .opp 0)), .pass, .pass,
      .choose (some (.hand 0 false)), .activate 1 (some (.monster .opp 0)), .pass, .pass, .summon 0 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle826_wins : (puzzle826 1800).Wins := by win_search

theorem puzzle826_lp1801 : ¬ (puzzle826 1801).Wins := by no_win_search

/-- 对手登场！：从手卡特殊召唤 1 只和对方表侧表示怪兽等级相同的怪兽，手卡没有的话不能发动，对象不在场上了的话什么也不发生。家畜虐杀、发条回拧：自己 1 只怪兽回到手卡，特殊召唤 1 只等级相同的兽族（「发条」）怪兽，
回到手卡的那只也可以；发条犬的等级上升到 5 星的话不能作为对象 -/
theorem puzzle826_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := inpachi.toMonster; let w := windUpSoldier; let k := windUpDog;
    let a := fun t => [Action.activateSet 0 (some t)]; let g := fun i => [Action.choose (some (.hand i false))];
    let s := fun (c : Card) (h : List Card) (a b : List Monster) => State.setup
      { hand := h, monsters := a, spellTraps := [c.toSet, v] } { monsters := b, spellTraps := [v] };
      let y := madDogOfDarkness; let r := aRivalAppears;
    let o := Target.monster .opp 0; let m := Target.monster .mine 0; let z := zenmairch;
    [see (s r [summonedSkull, axeRaider] [] [x]) (a o ++ p ++ g 1),
      see (s r [summonedSkull, axeRaider] [] [x]) (a o ++ p ++ g 0), see (s r [summonedSkull] [] [x]) (a o),
      see (s r [axeRaider] [] [inpachi.toMonster .faceDown]) (a o),
      see (s r [axeRaider] [] [x]) (a o ++ [.activateSet 0 (some (.monster .opp 0)), .pass, .pass]),
      see (s beastSoulSwap [greatAngus, petitDragon] [y.toMonster] [x]) (a m ++ p ++ g 0),
      see (s beastSoulSwap [greatAngus, petitDragon] [y.toMonster] [x]) (a m ++ p ++ g 2),
      see (s beastSoulSwap [] [y.toMonster] [x]) (a m ++ [.activateSet 0 (some (.monster .mine 0)), .pass, .pass]),
      see (s beastSoulSwap [greatAngus] [axeRaider.toMonster] [x]) (a m),
      see (s z [w] [k.toMonster] [x]) (a m ++ p ++ g 1), see (s z [w] [k.toMonster] [x]) (a m ++ p ++ g 0),
      see (s z [w] [k.toMonster] [x]) ([.ignite 0 [] none] ++ p ++ a m)] =
    [some ([["巨斧袭击者"], ["大木人18"], ["恶魔召唤"], [], ["对手登场！"], []], [[8000, 8000], [1700], [1600]]), none,
      none, none, some ([[], [], ["巨斧袭击者"], ["大木人18"], ["对手登场！"], ["强制脱出装置"]], [[8000, 8000], [], []]),
      some ([["大型肉畜"], ["大木人18"], ["小龙", "暗黑之狂犬"], [], ["家畜虐杀"], []], [[8000, 8000], [1800], [1600]]),
      some ([["暗黑之狂犬"], ["大木人18"], ["大型肉畜", "小龙"], [], ["家畜虐杀"], []], [[8000, 8000], [1900], [1600]]),
      some ([[], ["大木人18"], ["暗黑之狂犬"], [], ["家畜虐杀"], ["强制脱出装置"]], [[8000, 8000], [], [1600]]), none,
      some ([["发条犬"], ["大木人18"], ["发条士兵"], [], ["发条回拧"], []], [[8000, 8000], [1200], [1600]]), none,
      none] := by decide +kernel

/-- 新世坏：破坏自己 1 只表侧表示怪兽，从卡组守备表示特殊召唤 1 只种族·属性都不同、原本等级更低的怪兽，效果无效；看原本的等级；对象没有破坏（假面英雄 雾水不会被效果破坏）、不在场上了的话不特殊召唤；
1 回合只能发动 1 张 -/
theorem puzzle826_world_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := inpachi.toMonster;
    let a := [Action.activate 0 (some (.monster .mine 0))]; let q := fun i => [Action.choose (some (.deck i true))];
    let d := [mysticalElf, chaosEndMaster, hyo, petitDragon, bokoichiTheFreighteningCar, geargiano];
    let y := axeRaider.toMonster;
    let s := fun (h : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, deck := d, spellTraps := [v] } { monsters := [x], spellTraps := [v] };
      let c := clearNewWorld;
    [see (s [c] [y]) (a ++ p ++ q 3), see (s [c] [y]) (a ++ p ++ q 0), see (s [c] [y]) (a ++ p ++ q 1),
      see (s [c] [y]) (a ++ p ++ q 5),
      see (s [c] [y]) (a ++ p ++ [.choose (some (.deck 3 false))]), see (s [c] [axeRaider.toMonster .faceDown]) a,
      see (s [c] [keyMouse.toMonster]) a,
      see (s [c] [windUpSoldier.toMonster]) ([.ignite 0 [] none] ++ p ++ a ++ p ++ q 0),
      see (s [c] [maskedHEROVapor.toMonster]) (a ++ p),
      see (s [c, c] [y, y]) (a ++ p ++ q 3 ++ a),
      see (s [c] [y]) (a ++ [.activateSet 0 (some (.monster .mine 0)), .pass, .pass])] =
    [some ([["小龙"], ["大木人18"], ["巨斧袭击者", "新世坏"], [], [], []], [[8000, 8000], [600], [1600], [0]]), none, none,
      none, none, none, none, none, some ([["假面英雄 雾水"], ["大木人18"], ["新世坏"], [], [], []], [[8000, 8000], [2400],
      [1600], [1]]), none, some ([[], ["大木人18"], ["新世坏"], ["强制脱出装置"], ["巨斧袭击者"], []], [[8000, 8000], [], [1600],
      []])] := by decide +kernel

/-- 暗黑界的傀儡：把双方墓地合计最多 3 张卡除外，那之后丢弃 1 只恶魔族怪兽（暗黑界的刺客 卡其这样丢弃的话会诱发效果），手卡没有恶魔族怪兽的话不能发动；1 回合只能发动 1 张；把墓地的这张卡除外，
除外的 1 只恶魔族怪兽加入手卡 -/
theorem puzzle826_puppet_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := inpachi.toMonster; let k := kahkkiGuerillaOfDarkWorld;
    let c := darkWorldPuppetry; let w := summonedSkull;
    let s := fun (h g b : List Card) => State.setup
      { hand := h, grave := g, banished := b, spellTraps := [v] }
        { monsters := [x], spellTraps := [v], grave := [hinotama, hyo] };
    let a := fun (l o : List Nat) => [Action.activate 0 (some (.graves l o))];
    let i := fun n => [Action.choose (some (.discard [n]))];
    [see (s [c, w, hyo] [axeRaider, ookazi] []) (a [0, 1] [1] ++ p ++ i 0),
      see (s [c, w, hyo] [axeRaider, ookazi] []) (a [0, 1] [0] ++ p ++ i 1),
      see (s [c, k] [] []) (a [] [0] ++ p ++ i 0 ++ [.trigger 0 (some (.monster .opp 0)), .pass, .pass]),
      see (s [c, hyo] [axeRaider] []) (a [0] []),
      see (s [c, w] [axeRaider, ookazi] []) (a [0, 1] [0, 1]),
      see (s [c, w, c] [axeRaider] []) (a [0] [] ++ p ++ i 0 ++ [.activate 0 (some (.graves [0] []))]),
      see (s [] [c] [w, hyo]) ([.activateGrave 0 (some (.banished .mine 0))] ++ p),
      see (s [] [c] [w, hyo]) [.activateGrave 0 (some (.banished .mine 1))]] =
    [some ([[], ["大木人18"], ["冰"], [], ["暗黑界的傀儡", "恶魔召唤"], ["火球"], ["巨斧袭击者", "昼夜的大火灾"], ["冰"]], [[8000, 8000],
      [], [1600]]), none, some ([[], [], [], [], ["暗黑界的傀儡", "暗黑界的刺客 卡其"], ["冰", "大木人18"], [], ["火球"]], [[8000,
      8000], [], []]), none, none, none, some ([[], ["大木人18"], ["恶魔召唤"], [], [], ["火球", "冰"], ["冰", "暗黑界的傀儡"],
      []], [[8000, 8000], [], [1600]]), none] := by decide +kernel

/-! ## 残局 827：暗黑神召、邪心英雄 业火翼魔

自己手卡有暗黑神召（把手卡·墓地的怪兽作为融合素材除外，融合召唤 1 只「暗黑融合」的效果才能特殊召唤的怪兽）、元素英雄 爆热女郎（攻 1200）和元素英雄 荒野侠（攻 1500），墓地有元素英雄 羽翼侠，额外卡组有邪心英雄 业火翼魔
（攻 2100，羽翼侠＋爆热女郎；贯穿伤害，战斗破坏怪兽时给与对方那只怪兽的攻击力·守备力中较高的数值的伤害）和邪心英雄 荒野风魔（攻 1900，荒野侠＋羽翼侠）；对手场上有守备表示的圣精灵（守 2000），基本分 3600。

用爆热女郎融合召唤邪心英雄 业火翼魔，召唤荒野侠：100 + 2000 + 1500。 -/

def puzzle827 (lp : Nat) : State :=
  State.setup
    { hand := [darkCalling, elementalHEROBurstinatrix, elementalHEROWildheart], grave := [elementalHEROAvian],
      extra := [evilHEROInfernoWing, evilHEROWildCyclone] }
    { lp, monsters := [mysticalElf.toMonster .defense] }

theorem puzzle827_line :
    (puzzle827 3600).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.fusion 0 [0] [] false .main [1])), .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle827_wins : (puzzle827 3600).Wins := by win_search

theorem puzzle827_lp3601 : ¬ (puzzle827 3601).Wins := by no_win_search

/-- 万华镜-华丽的分身-：场上（双方）有表侧表示的「鹰身女郎」（鹰身女郎1 当作「鹰身女郎」）的话，从手卡·卡组特殊召唤「鹰身女郎」或「鹰身女郎三姐妹」。鹰身女郎三姐妹、墙壁之影不能通常召唤；用规定的效果特殊召唤过以后，
可以用死者苏生从墓地特殊召唤 -/
theorem puzzle827_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := inpachi.toMonster; let k := harpieLadySisters;
    let c := elegantEgotist; let a := [Action.activate 0 none]; let q := fun t => [Action.choose (some t)];
    let s := fun (h g : List Card) (a b : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [k, harpieLady, harpieLady1, harpieGirl], spellTraps := [v] }
        { monsters := b, spellTraps := [v] };
    let r := [Action.activate 0 (some (.grave .mine 0))]; let y := harpieLady.toMonster; let w := wallShadow;
    [see (s [c] [] [y] [x]) (a ++ p ++ q (.deck 0 false)),
      see (s [c] [] [] [harpieLady1.toMonster]) (a ++ p ++ q (.deck 2 true)),
      see (s [c] [] [y] [x]) (a ++ p ++ q (.deck 3 false)),
      see (s [c, k] [] [y] [x]) (a ++ p ++ q (.hand 0 false)), see (s [c] [] [harpieLady.toMonster .faceDown] [x]) a,
      see (s [c] [] [harpieGirl.toMonster] [x]) a,
      see (s [k] [] [y, y] [x]) [.summon 0 [0, 1]], see (s [monsterReborn] [k] [] [x]) r,
      see (s [monsterReborn] [{ k with proper := true }] [] [x]) (r ++ p),
      see (s [monsterReborn] [w] [] [x]) r, see (s [monsterReborn] [{ w with proper := true }] [] [x]) (r ++ p)] =
    [some ([["鹰身女郎", "鹰身女郎三姐妹"], ["大木人18"], ["万华镜-华丽的分身-"], [], [], []], [[8000, 8000], [1300, 1950], [1600]]),
      some ([["鹰身女郎1"], ["鹰身女郎1"], ["万华镜-华丽的分身-"], [], [], []], [[8000, 8000], [1900], [1900]]), none,
      some ([["鹰身女郎", "鹰身女郎三姐妹"], ["大木人18"], ["万华镜-华丽的分身-"], [], [], []], [[8000, 8000], [1300, 1950],
      [1600]]), none, none, none, none, some ([["鹰身女郎三姐妹"], ["大木人18"], ["死者苏生"], [], [], []], [[8000, 8000],
      [1950], [1600]]), none, some ([["墙壁之影"], ["大木人18"], ["死者苏生"], [], [], []], [[8000, 8000], [1600],
      [1600]])] := by decide +kernel

/-- 狂暴死龙可以攻击对方每只怪兽各 1 次，不能再直接攻击；它和荷鲁斯之黑炎龙 LV8 用过规定的效果以后也不能用死者苏生特殊召唤。荷鲁斯之黑炎龙 LV8 可以无效并破坏魔法卡（自己的也行），不能对陷阱卡发动。
沉默魔术师 LV8、沉默剑士 LV5 不受对方的魔法卡的效果影响，自己的月之书可以让沉默剑士 LV5 变成里侧守备表示 -/
theorem puzzle827_level_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p; let x := inpachi.toMonster;
    let k := berserkDragon; let o := horusTheBlackFlameDragonLV8; let l := silentMagicianLV8;
    let n := silentSwordsmanLV5;
    let s := fun (h g : List Card) (a b : List Monster) (t : List SetCard) => State.setup
      { hand := h, grave := g, monsters := a, spellTraps := [v] } { monsters := b, spellTraps := t };
    let r := [Action.activate 0 (some (.grave .mine 0))]; let f := fun i j => [Action.attack i (some j)] ++ p ++ p;
    let y := hyo.toMonster; let u := rushRecklessly.toSet;
    [see (s [] [] [k.toMonster] [x, y] [v]) (b ++ f 0 0 ++ f 0 0),
      see (s [] [] [k.toMonster] [y] [v]) (b ++ f 0 0 ++ [.attack 0 none]),
      see (s [monsterReborn] [{ k with proper := true }] [] [x] [v]) r,
      see (s [monsterReborn] [{ o with proper := true }, l] [] [x] [v]) r,
      see (s [] [] [o.toMonster] [x] [u])
        (b ++ [.attack 0 (some 0), .pass, .activateSet 0 (some (.monster .opp 0)), .quick 0 none []] ++ p ++ p),
      see (s [hinotama] [] [o.toMonster] [x] [u]) ([.activate 0 none, .pass, .quick 0 none []] ++ p),
      see (s [] [] [o.toMonster] [x] [mirrorForce.toSet])
        (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none, .quick 0 none []]),
      see (s [] [] [l.toMonster] [x] [changeOfHeart.toSet, bookOfMoon.toSet])
        (b ++ [.attack 0 (some 0), .pass, .activateSet 1 (some (.monster .mine 0))]
        ++ p ++ p),
      see (s [bookOfMoon] [] [n.toMonster] [x] [v]) ([.activate 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["狂暴死龙"], [], [], ["大木人18", "冰"], [], []], [[8000, 3400], [3500], []]), none, none, none,
      some ([["荷鲁斯之黑炎龙 LV8"], [], [], ["突进", "大木人18"], [], []], [[8000, 6600], [3000], []]),
      some ([["荷鲁斯之黑炎龙 LV8"], ["大木人18"], ["火球"], [], [], []], [[8000, 8000], [3000], [1600]]), none,
      some ([["沉默魔术师 LV8"], [], [], ["月之书", "大木人18"], [], []], [[8000, 6100], [3500], []]), some ([["沉默剑士 LV5"],
      ["大木人18"], ["月之书"], [], [], []], [[8000, 8000], [2300], [1600]])] := by decide +kernel

/-! ## 残局 828：假面变化、形态变化

自己手卡有假面变化（把自己 1 只「英雄」怪兽送去墓地，从额外卡组特殊召唤 1 只相同属性的「假面英雄」怪兽）和形态变化（自己 1 只「英雄」融合怪兽回到额外卡组，特殊召唤 1 只原本等级相同、卡名不同的「假面英雄」怪兽），
都是速攻魔法，场上有元素英雄 海洋侠（攻 1500，水属性），额外卡组有假面英雄 雾水（攻 2400，水属性，6 星）、假面英雄 酸水（攻 2600，水属性，8 星；特殊召唤时破坏对方全部魔法·陷阱卡，
对方怪兽的攻击力下降 300）和假面英雄 宝钻（攻 2800，地属性，8 星）；对手场上有巨斧袭击者（攻 1700）和和平使者（攻击力 1500 以上的怪兽不能攻击），基本分 4000。

假面变化换成假面英雄 酸水，和平使者被破坏。它攻击以后再用形态变化换成假面英雄 宝钻，又可以攻击：1200 + 2800。 -/

def puzzle828 (lp : Nat) : State :=
  State.setup
    { hand := [maskChange, formChange], monsters := [elementalHEROOcean.toMonster],
      extra := [maskedHEROVapor, maskedHEROAcid, maskedHERODian] }
    { lp, monsters := [axeRaider.toMonster], spellTraps := [messengerOfPeace.toFaceUp none] }

theorem puzzle828_line :
    (puzzle828 4000).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .choose (some (.fusion 1 [] [] false .main)), .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .choose (some (.fusion 1 [] [] false .main)), .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle828_wins : (puzzle828 4000).Wins := by win_search

theorem puzzle828_lp4001 : ¬ (puzzle828 4001).Wins := by no_win_search

/-- 暗黑融合：融合召唤 1 只恶魔族融合怪兽，这个回合对方不能以它为效果的对象；用融合不能融合召唤「邪心英雄」怪兽。暗黑神召：用手卡·墓地的怪兽融合召唤，素材除外，场上的怪兽不能用；
元素英雄 火焰翼侠不是「暗黑融合」才能特殊召唤的怪兽，不行 -/
theorem puzzle828_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.banished, t.opp.banished, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := inpachi.toMonster; let a := elementalHEROAvian;
    let b := elementalHEROBurstinatrix;
    let d := [evilHEROInfernoWing, evilHEROLightningGolem, evilHEROWildCyclone, elementalHEROFlameWingman, barox];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, extra := d, monsters := m, spellTraps := [v] } { monsters := [x], spellTraps := [v] };
    let f := fun (e : Nat) (h m g : List Nat) => [Action.activate 0 none]
      ++ p ++ [.choose (some (.fusion e h m false .main g))]; let c := darkFusion; let z := darkCalling;
    [see (s [c, a, b] [] []) (f 0 [0, 1] [] []), see (s [c, a, b] [] []) (f 3 [0, 1] [] []),
      see (s [polymerization, a, b] [] []) (f 0 [0, 1] [] []),
      see (s [polymerization, a, b] [] []) (f 3 [0, 1] [] []),
      see (s [c, a, b] [] []) (f 0 [0, 1] [] [] ++ [.toBattle, .pass, .activateSet 0 (some (.monster .mine 0))]),
      see (s [c, elementalHEROWildheart] [] [a.toMonster]) (f 2 [0] [0] []),
      see (s [z, a] [b] []) (f 0 [0] [] [1]), see (s [z] [a, b] []) (f 3 [] [] [1, 7]),
      see (s [z] [elementalHEROSparkman, elementalHEROClayman] []) (f 1 [] [] [1, 7]),
      see (s [z] [a] [b.toMonster]) [.activate 0 none]] =
    [some ([["邪心英雄 业火翼魔"], ["大木人18"], [], [], ["元素英雄 羽翼侠", "元素英雄 爆热女郎", "暗黑融合"], [], [], [], ["邪心英雄 闪电巨魔",
      "邪心英雄 荒野风魔", "元素英雄 火焰翼侠", "巴洛克斯"], []], [[8000, 8000], [2100], [1600]]), none, none, some ([["元素英雄 火焰翼侠"],
      ["大木人18"], [], [], ["元素英雄 羽翼侠", "元素英雄 爆热女郎", "融合"], [], [], [], ["邪心英雄 业火翼魔", "邪心英雄 闪电巨魔", "邪心英雄 荒野风魔",
      "巴洛克斯"], []], [[8000, 8000], [2100], [1600]]), none, some ([["邪心英雄 荒野风魔"], ["大木人18"], [], [], ["元素英雄 荒野侠",
      "元素英雄 羽翼侠", "暗黑融合"], [], [], [], ["邪心英雄 业火翼魔", "邪心英雄 闪电巨魔", "元素英雄 火焰翼侠", "巴洛克斯"], []], [[8000, 8000],
      [1900], [1600]]), some ([["邪心英雄 业火翼魔"], ["大木人18"], [], [], ["暗黑神召"], [], ["元素英雄 羽翼侠", "元素英雄 爆热女郎"], [],
      ["邪心英雄 闪电巨魔", "邪心英雄 荒野风魔", "元素英雄 火焰翼侠", "巴洛克斯"], []], [[8000, 8000], [2100], [1600]]), none,
      some ([["邪心英雄 闪电巨魔"], ["大木人18"], [], [], ["暗黑神召"], [], ["元素英雄 电光侠", "元素英雄 黏土侠"], [], ["邪心英雄 业火翼魔",
      "邪心英雄 荒野风魔", "元素英雄 火焰翼侠", "巴洛克斯"], []], [[8000, 8000], [2400], [1600]]), none] := by decide +kernel

/-- 邪心英雄 业火翼魔：贯穿伤害；战斗破坏怪兽送去墓地的场合，给与对方那只怪兽的攻击力·守备力中较高的数值的伤害。邪心英雄 闪电巨魔：1 回合 1 次，破坏场上 1 只怪兽，自己的也行。邪心英雄 荒野风魔：
攻击的场合对方不能发动魔法·陷阱卡；给与对方战斗伤害的场合，对方盖放的魔法·陷阱卡全部破坏，表侧表示的不破坏 -/
theorem puzzle828_evil_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let i := { evilHEROInfernoWing.toMonster with sp := some .extra };
    let l := { evilHEROLightningGolem.toMonster with sp := some .extra };
    let w := { evilHEROWildCyclone.toMonster with sp := some .extra };
    let s := fun (a b : List Monster) (t : List SetCard) => State.setup
      { monsters := a, spellTraps := [v] } { monsters := b, spellTraps := t };
    let f := [Action.attack 0 (some 0)] ++ p ++ p; let t := [Action.trigger 0 none] ++ p;
    let e := mysticalElf.toMonster .defense; let y := hyo.toMonster; let u := insectBarrier.toFaceUp none;
    [see (s [i] [e] [v]) (b ++ f ++ t), see (s [i] [inpachi.toMonster] [v]) (b ++ f ++ t),
      see (s [i] [y] [v]) (b ++ f ++ t),
      see (s [l] [e, y] [v]) ([.ignite 0 [] (some (.monster .opp 1))] ++ p),
      see (s [l, i] [e] [v])
        ([.ignite 0 [] (some (.monster .mine 1))] ++ p ++ [.ignite 0 [] (some (.monster .opp 0))]),
      see (s [w] [y] [v, mirrorForce.toSet, u]) (b ++ f ++ t),
      see (s [w] [y] [v]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 (some (.monster .mine 0))]),
      see (s [w] [e] [v]) (b ++ f)] =
    [some ([["邪心英雄 业火翼魔"], [], [], ["圣精灵"], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 5900], [2100], []]),
      some ([["邪心英雄 业火翼魔"], [], [], ["大木人18"], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 5600], [2100], []]),
      some ([["邪心英雄 业火翼魔"], [], [], ["冰"], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 5500], [2100], []]),
      some ([["邪心英雄 闪电巨魔"], ["圣精灵"], [], ["冰"], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [2400], [800]]), none,
      some ([["邪心英雄 荒野风魔"], [], [], ["强制脱出装置", "神圣防护罩 -反射镜力-", "冰"], ["强制脱出装置"], ["除虫网"]], [[8000, 6900],
      [1900], []]), none, some ([["邪心英雄 荒野风魔"], ["圣精灵"], [], [], ["强制脱出装置"], ["强制脱出装置"]], [[7900, 8000], [1900],
      [800]])] := by decide +kernel

/-! ## 残局 829：红莲魔龙、爆裂模式

自己场上有红莲魔龙（攻 3000；攻击守备表示怪兽的话，伤害计算后破坏对方全部守备表示怪兽）和双生精灵（攻 1900），盖放着爆裂模式（解放 1 只同调怪兽，从卡组特殊召唤它的「/爆裂体」），卡组有红莲魔龙/爆裂体（攻 3500；
攻击的话，伤害计算后破坏场上其他全部怪兽）；对手场上有守备表示的千年盾（守 3000）和圣精灵（守 2000）、攻击表示的巨斧袭击者（攻 1700），基本分 3700。

红莲魔龙先攻击守备表示的怪兽，两只一起破坏，再发动爆裂模式。双生精灵要在红莲魔龙/爆裂体之前攻击，不然会被它破坏：200 + 3500。 -/

def puzzle829 (lp : Nat) : State :=
  State.setup
    { monsters := [{ redDragonArchfiend.toMonster with sp := some .extra }, geminiElf.toMonster],
      spellTraps := [assaultModeActivate.toSet], deck := [redDragonArchfiendAssaultMode] }
    { lp, monsters := [millenniumShield.toMonster .defense, mysticalElf.toMonster .defense, axeRaider.toMonster] }

theorem puzzle829_line :
    (puzzle829 3700).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .activateSet 0 none [0], .pass, .pass, .choose (some (.deck 0 false)),
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle829_wins : (puzzle829 3700).Wins := by win_search

theorem puzzle829_lp3701 : ¬ (puzzle829 3701).Wins := by no_win_search

/-- 假面变化：额外卡组要有和对象相同属性的「假面英雄」怪兽，元素英雄 新星主不是；对象不在场上了的话什么也不发生。假面变化二型：丢弃 1 张手卡，对象可以不是「英雄」怪兽，特殊召唤的怪兽等级要更高。形态变化：
对象是「英雄」融合怪兽，等级要相同、卡名要不同，不用看属性 -/
theorem puzzle829_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand, t.me.grave,
          t.opp.grave, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := inpachi.toMonster;
    let d := [maskedHEROGoka, maskedHEROVapor, maskedHEROAcid, maskedHEROBlast, maskedHERODian,
      elementalHERONovaMaster];
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, extra := d, monsters := m, spellTraps := [v] } { monsters := [x], spellTraps := [v] };
      let a := [Action.activate 0 (some (.monster .mine 0))];
    let e := fun i => [Action.choose (some (.fusion i [] [] false .main))]; let o := elementalHEROOcean.toMonster;
    let n := { elementalHERONovaMaster.toMonster with sp := some .extra }; let w := maskChangeII;
    let c := fun (i : Nat) => [Action.activate 0 (some (.monster .mine 0)) [i]];
    [see (s [maskChange] [elementalHEROHeat.toMonster]) (a ++ p ++ e 0),
      see (s [maskChange] [elementalHEROHeat.toMonster]) (a ++ p ++ e 5),
      see (s [maskChange] [elementalHEROHeat.toMonster]) (a ++ p ++ e 1),
      see (s [maskChange] [elementalHEROSparkman.toMonster]) a,
      see (s [maskChange] [o]) (a ++ [.activateSet 0 (some (.monster .mine 0)), .pass, .pass]),
      see (s [maskChange] [hyo.toMonster]) a,
      see (s [w, hinotama] [hyo.toMonster]) (c 0 ++ p ++ e 1),
      see (s [w, hinotama] [megalosmasherX.toMonster]) (c 0 ++ p ++ e 4),
      see (s [w, hinotama] [hyo.toMonster .faceDown]) (c 0),
      see (s [formChange] [n]) (a ++ p ++ e 4), see (s [formChange] [n]) (a ++ p ++ e 0),
      see (s [formChange] [o]) a] =
    [some ([["假面英雄 刚火"], ["大木人18"], [], [], ["元素英雄 炽热侠", "假面变化"], [], ["假面英雄 雾水", "假面英雄 酸水", "假面英雄 阵风",
      "假面英雄 宝钻", "元素英雄 新星主"], []], [[8000, 8000], [2300], [1600]]), none, none, none, some ([[], ["大木人18"],
      ["元素英雄 海洋侠"], [], ["假面变化"], ["强制脱出装置"], ["假面英雄 刚火", "假面英雄 雾水", "假面英雄 酸水", "假面英雄 阵风", "假面英雄 宝钻",
      "元素英雄 新星主"], []], [[8000, 8000], [], [1600]]), none, some ([["假面英雄 雾水"], ["大木人18"], [], [], ["火球",
      "冰", "假面变化二型"], [], ["假面英雄 刚火", "假面英雄 酸水", "假面英雄 阵风", "假面英雄 宝钻", "元素英雄 新星主"], []], [[8000, 8000],
      [2400], [1600]]), none, none, some ([["假面英雄 宝钻"], ["大木人18"], [], [], ["形态变化"], [], ["假面英雄 刚火",
      "假面英雄 雾水", "假面英雄 酸水", "假面英雄 阵风", "元素英雄 新星主", "元素英雄 新星主"], []], [[8000, 8000], [2800], [1600]]), none,
      none] := by decide +kernel

/-- 假面英雄 刚火：自己墓地每有 1 只「英雄」怪兽上升 100 攻击力；雾水：不会被效果破坏；酸水：特殊召唤的场合破坏对方全部魔法·陷阱卡，对方怪兽的攻击力下降 300，一张也没有破坏的话不下降；阵风：
特殊召唤的场合对方 1 只怪兽的攻击力变成一半，1 回合 1 次支付 500 基本分把对方 1 张魔法·陷阱卡弹回手卡；宝钻：战斗破坏怪兽时从卡组特殊召唤 1 只 4 星以下的「英雄」怪兽 -/
theorem puzzle829_masked_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p; let x := inpachi.toMonster;
    let m := fun (c : Card) => { c.toMonster with sp := some Birth.extra };
    let g := [elementalHEROOcean, elementalHEROHeat, hyo]; let y := hyo.toMonster;
    let s := fun (h : List Card) (a b : List Monster) (t : List SetCard) => State.setup
      { hand := h, grave := g, extra := [maskedHEROAcid, maskedHEROBlast], monsters := a, spellTraps := [v],
        deck := [axeRaider, elementalHEROHeat] }
      { monsters := b, spellTraps := t };
    let e := fun i => [Action.activate 0 (some (.monster .mine 0))]
      ++ p ++ [.choose (some (.fusion i [] [] false .main))]; let o := elementalHEROOcean.toMonster;
      let w := elementalHEROAvian.toMonster;
    [see (s [] [m maskedHEROGoka] [x] [v]) [],
      see (s [] [m maskedHEROVapor] [x] [mirrorForce.toSet]) (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none]
        ++ p ++ p),
      see (s [maskChange] [o] [x, y] [v, insectBarrier.toFaceUp none]) (e 0 ++ [.trigger 0 none] ++ p),
      see (s [maskChange] [o] [x] []) (e 0 ++ p ++ [.pass, .toBattle]),
      see (s [maskChange] [w] [x] [v]) (e 1 ++ [.trigger 0 (some (.monster .opp 0))] ++ p),
      see (s [] [m maskedHEROBlast] [x] [v])
        ([.quick 0 (some (.spellTrap .opp 0)) []] ++ p ++ [.quick 0 (some (.spellTrap .opp 0)) []]),
      see (s [] [m maskedHERODian] [x] [v]) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ [.trigger 0 none]
        ++ p ++ [.choose (some (.deck 1 false))]),
      see (s [] [m maskedHERODian] [x] [v]) (b ++ [.attack 0 (some 0)] ++ p ++ p ++ [.trigger 0 none]
        ++ p ++ [.choose (some (.deck 0 false))])] =
    [some ([["假面英雄 刚火"], ["大木人18"], ["元素英雄 海洋侠", "元素英雄 炽热侠", "冰"], [], [], [], ["强制脱出装置"], ["强制脱出装置"]], [[8000,
      8000], [2400], [1600]]), some ([["假面英雄 雾水"], [], ["元素英雄 海洋侠", "元素英雄 炽热侠", "冰"], ["神圣防护罩 -反射镜力-", "大木人18"],
      [], [], ["强制脱出装置"], []], [[8000, 7200], [2400], []]), some ([["假面英雄 酸水"], ["大木人18", "冰"], ["元素英雄 海洋侠",
      "元素英雄 炽热侠", "冰", "元素英雄 海洋侠", "假面变化"], ["强制脱出装置", "除虫网"], [], [], ["强制脱出装置"], []], [[8000, 8000], [2600],
      [1300, 500]]), some ([["假面英雄 酸水"], ["大木人18"], ["元素英雄 海洋侠", "元素英雄 炽热侠", "冰", "元素英雄 海洋侠", "假面变化"], [], [],
      [], ["强制脱出装置"], []], [[8000, 8000], [2600], [1600]]), some ([["假面英雄 阵风"], ["大木人18"], ["元素英雄 海洋侠",
      "元素英雄 炽热侠", "冰", "元素英雄 羽翼侠", "假面变化"], [], [], [], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [2200], [800]]),
      none, some ([["假面英雄 宝钻", "元素英雄 炽热侠"], [], ["元素英雄 海洋侠", "元素英雄 炽热侠", "冰"], ["大木人18"], [], [], ["强制脱出装置"],
      ["强制脱出装置"]], [[8000, 6800], [2800, 1800], []]), none] := by decide +kernel

/-! ## 残局 830：突然回归、骑士的称号

自己手卡有突然回归（解放自己 1 只融合·同调怪兽，从卡组特殊召唤 1 只相同等级的怪兽）和骑士的称号（解放自己 1 只「黑魔术师」，从手卡·卡组·墓地特殊召唤 1 只「黑魔术骑士」），场上有恶魔箱（攻 2300，7 星，
融合怪兽）和巨斧袭击者（攻 1700），卡组有元素英雄 新宇侠（攻 2500，7 星）、黑魔术师（攻 2500，7 星）和黑魔术骑士（攻 2500；特殊召唤成功时破坏场上 1 张卡）；对手场上有宇宙女王（攻 2900），
基本分 4200。

突然回归特殊召唤黑魔术师，骑士的称号再把它换成黑魔术骑士，破坏宇宙女王：2500 + 1700。 -/

def puzzle830 (lp : Nat) : State :=
  State.setup
    { hand := [mutamorphosis, knightsTitle], deck := [elementalHERONeos, darkMagician, darkMagicianKnight],
      monsters := [{ bickuribox.toMonster with sp := some .extra }, axeRaider.toMonster] }
    { lp, monsters := [cosmoQueen.toMonster] }

theorem puzzle830_line :
    (puzzle830 4200).isLethal [.activate 0 none [0], .pass, .pass, .choose (some (.deck 1 false)),
      .activate 0 none [1], .pass, .pass, .choose (some (.deck 1 false)), .trigger 0 (some (.monster .opp 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle830_wins : (puzzle830 4200).Wins := by win_search

theorem puzzle830_lp4201 : ¬ (puzzle830 4201).Wins := by no_win_search

/-- 爆裂模式：解放 1 只同调怪兽，从卡组攻击表示特殊召唤它的「/爆裂体」，卡组没有的话不能发动。红莲魔龙：攻击守备表示怪兽的伤害计算后，对方的守备表示怪兽（里侧表示的也算）全部破坏。红莲魔龙/爆裂体：攻击的伤害计算后，
场上其他怪兽全部破坏，自己的也算；在场上被破坏时可以从墓地特殊召唤红莲魔龙，回到手卡不是破坏；它自己不能用死者苏生特殊召唤 -/
theorem puzzle830_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p; let r := redDragonArchfiend;
    let q := redDragonArchfiendAssaultMode; let m := fun (c : Card) => { c.toMonster with sp := some Birth.extra };
    let k := assaultModeActivate; let e := mysticalElf.toMonster .defense; let x := inpachi.toMonster;
    let s := fun (c h g : List Card) (a o : List Monster) => State.setup
      { hand := h, monsters := a, spellTraps := c.map (·.toSet) ++ [v], deck := [q, axeRaider], grave := g }
        { monsters := o, spellTraps := [v] }; let u := { q.toMonster with sp := some Birth.deck };
    let a := [Action.activateSet 0 none [0]]; let f := [Action.attack 0 (some 0)] ++ p ++ p;
    let t := [Action.trigger 0 none] ++ p; let l := { r with proper := true }; let y := hyo.toMonster .faceDown;
    [see (s [k] [] [] [m r] [x]) (a ++ p ++ [.choose (some (.deck 0 false))]),
      see (s [k] [] [] [m r] [x]) (a ++ p ++ [.choose (some (.deck 0 true))]),
      see (s [k] [] [] [m coralDragon] [x]) a,
      see (s [] [] [] [m r] [e, x, y]) (b ++ f ++ t), see (s [] [] [] [m r] [x, e]) (b ++ f),
      see (s [] [] [] [u, axeRaider.toMonster] [e, x, y]) (b ++ f ++ t),
      see (s [] [] [] [u, axeRaider.toMonster] []) (b ++ [.attack 0 none] ++ p ++ p ++ t),
      see (s [] [] [l] [u] [x])
        ([.toBattle, .pass, .activateSet 0 (some (.monster .mine 0))] ++ p ++ [.trigger 0 (some (.grave .mine 0))]),
      see (s [] [monsterReborn] [q] [] [x]) [.activate 0 (some (.grave .mine 0))],
      see (s [raigekiBreak] [ookazi] [l] [u] [x])
        ([.activateSet 0 (some (.monster .mine 0)) [0]] ++ p ++ [.trigger 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["红莲魔龙/爆裂体"], ["大木人18"], ["红莲魔龙", "爆裂模式"], [], [], []], [[8000, 8000], [3500], [1600]]), none, none,
      some ([["红莲魔龙"], ["大木人18"], [], ["圣精灵", "冰"], [], []], [[8000, 8000], [3000], [1600]]), some ([["红莲魔龙"],
      ["圣精灵"], [], ["大木人18"], [], []], [[8000, 6600], [3000], [800]]), some ([["红莲魔龙/爆裂体"], [], ["巨斧袭击者"],
      ["圣精灵", "大木人18", "冰"], [], []], [[8000, 8000], [3500], []]), some ([["红莲魔龙/爆裂体"], [], ["巨斧袭击者"], [], [],
      []], [[8000, 4500], [3500], []]), none, none, some ([["红莲魔龙"], ["大木人18"], ["昼夜的大火灾", "红莲魔龙/爆裂体", "雷破"],
      [], [], []], [[8000, 8000], [3000], [1600]])] := by decide +kernel

end YuGiOh.Puzzles
