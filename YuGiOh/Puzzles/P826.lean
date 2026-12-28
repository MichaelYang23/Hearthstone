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

/-! ## 残局 831：闪刀起动-交闪、闪刀机-大黄蜂浮游单元

自己手卡有闪刀起动-交闪（从卡组把 1 张「闪刀」卡加入手卡，自己墓地有 3 张以上魔法卡的话再抽 1 张），墓地有 3 张魔法卡，额外卡组有闪刀姬-燎里（攻 1500，自己墓地每有 1 张魔法卡上升 100；
特殊召唤的场合把墓地 1 张「闪刀」魔法卡加入手卡），卡组有火球（500 伤害）、昼夜的大火灾（800 伤害）、闪刀机-大黄蜂浮游单元（特殊召唤 1 只衍生物）和闪刀术式-烈火再燃（破坏 1 只怪兽）。对方场上有攻击表示的双生精灵
（攻 1900）。

交闪先加入大黄蜂浮游单元，衍生物连接召唤燎里，燎里把交闪拿回手卡再用一次：500 + 800 + 2300。 -/

def puzzle831 (lp : Nat) : State :=
  State.setup
    { hand := [skyStrikerMobilizeEngage], grave := [potOfGreed, raigeki, darkHole],
      deck := [hinotama, ookazi, skyStrikerMechaHornetDrones, skyStrikerManeuverAfterburners],
      extra := [skyStrikerAceKagari] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle831_line :
    (puzzle831 3600).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 2 false)),
      .choose (some (.alt 0)), .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass,
      .extraSummon 0 [0] false (.emz false), .trigger 0 (some (.grave .mine 3)), .pass, .pass, .activate 0 none,
      .pass, .pass, .choose (some (.deck 1 false)), .choose (some (.alt 0)),
      .activate 0 (some (.monster .opp 0)), .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle831_wins : (puzzle831 3600).Wins := by win_search

theorem puzzle831_lp3601 : ¬ (puzzle831 3601).Wins := by no_win_search

/-- 闪刀机-大黄蜂浮游单元：主要怪兽区域没有怪兽才能发动，额外怪兽区域有怪兽的话还可以；处理的时候自己墓地有 3 张以上魔法卡的话衍生物的攻击力·守备力是 1500，同一条连锁里先处理完的突进还没有送去墓地，不算。
衍生物不能解放，是「闪刀姬」怪兽，可以当作连接素材。闪刀姬-燎里：特殊召唤的场合把墓地 1 张「闪刀」魔法卡加入手卡。同名的闪刀姬 1 回合只能特殊召唤 1 次，换成别的名字可以，再换回来不行 -/
theorem puzzle831_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := axeRaider.toMonster; let y := skyStrikerMechaHornetDrones;
    let k := skyStrikerAceKagari;
    let g := [potOfGreed, raigeki]; let l := [k, k, skyStrikerAceHayate, skyStrikerAceShizuku];
    let z := Zone.emz false;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, extra := l, spellTraps := [v] } { monsters := [x], spellTraps := [v] };
    let a := [Action.activate 0 none] ++ p; let e := fun i j => [Action.extraSummon i [j] false z];
    let f := a ++ e 0 0 ++ p ++ [.pass];
    [see (s [y] g []) a, see (s [y] (darkHole :: g) []) a,
      see (s [y, rushRecklessly] g []) ([.activate 0 none, .pass, .activate 0 (some (.monster .opp 0))] ++ p),
      see (s [y] g [x]) [.activate 0 none], see (s [y] g [k.toMonster .attack z]) a,
      see (s [y, summonedSkull] g []) (a ++ [.summon 0 [0]]),
      see (s [y] g []) (a ++ e 0 0 ++ [.trigger 0 (some (.grave .mine 2))] ++ p ++ a),
      see (s [y] g []) (a ++ e 0 0 ++ [.trigger 0 (some (.grave .mine 1))]), see (s [] g [x]) (e 0 0),
      see (s [y] g []) (f ++ e 0 0), see (s [y] g []) (f ++ e 1 0 ++ p ++ e 0 0),
      see (s [y] g []) (f ++ e 1 0 ++ p ++ e 1 0 ++ p)] =
    [some ([["闪刀姬衍生物"], ["巨斧袭击者"], ["强欲之壶", "雷击", "闪刀机-大黄蜂浮游单元"], [], [], []], [[8000, 8000], [0], [1700],
      [1150]]), some ([["闪刀姬衍生物"], ["巨斧袭击者"], ["黑洞", "强欲之壶", "雷击", "闪刀机-大黄蜂浮游单元"], [], [], []], [[8000, 8000],
      [1500], [1700], [1150]]), some ([["闪刀姬衍生物"], ["巨斧袭击者"], ["强欲之壶", "雷击", "突进", "闪刀机-大黄蜂浮游单元"], [], [], []],
      [[8000, 8000], [0], [2400], [1150]]), none, some ([["闪刀姬-燎里", "闪刀姬衍生物"], ["巨斧袭击者"], ["强欲之壶", "雷击",
      "闪刀机-大黄蜂浮游单元"], [], [], []], [[8000, 8000], [1800, 0], [1700], [1150]]), none, some ([["闪刀姬-燎里",
      "闪刀姬衍生物"], ["巨斧袭击者"], ["强欲之壶", "雷击", "闪刀机-大黄蜂浮游单元"], [], [], []], [[8000, 8000], [1800, 0], [1700],
      [1150]]), none, none, none, none, some ([["闪刀姬-雫空"], ["巨斧袭击者"], ["强欲之壶", "雷击", "闪刀机-大黄蜂浮游单元", "闪刀姬-燎里",
      "闪刀姬-飒天"], [], [], []], [[8000, 8000], [1500], [1400], [850]])] := by decide +kernel

/-! ## 残局 832：闪刀姬-阿泽莉娅、闪刀术式-妨害波纹

自己场上有红色独眼巨人（攻 1800，暗属性）和圣精灵（攻 800，光属性），墓地有 4 张魔法卡，手卡有闪刀术式-妨害波纹（主要怪兽区域没有怪兽才能发动，破坏 1 张盖放的魔法·陷阱卡，
自己墓地有 3 张以上魔法卡的话再破坏 1 只怪兽），额外卡组有闪刀姬-阿泽莉娅（攻 1500；特殊召唤的场合破坏场上 1 张卡，自己墓地的魔法卡在 3 张以下的话这张卡送去墓地）。对方场上有攻击表示的恶魔召唤
（攻 2500）和双生精灵（攻 1900），盖放着神圣防护罩 -反射镜力-。

墓地的魔法卡有 4 张，阿泽莉娅可以留在场上：它破坏 1 只怪兽，妨害波纹破坏另外 1 只和盖放的卡，直接攻击 1500。 -/

def puzzle832 (lp : Nat) : State :=
  State.setup
    { hand := [skyStrikerManeuverJammingWaves], grave := [potOfGreed, raigeki, darkHole, monsterReborn],
      monsters := [opticlops.toMonster, mysticalElf.toMonster], extra := [skyStrikerAceAzalea] }
    { lp, monsters := [summonedSkull.toMonster, geminiElf.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle832_line :
    (puzzle832 1500).isLethal [.extraSummon 0 [0, 1] false (.emz false), .trigger 0 (some (.monster .opp 0)),
      .pass, .pass, .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .choose (some (.monster .opp 0)),
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle832_wins : (puzzle832 1500).Wins := by win_search

theorem puzzle832_lp1501 : ¬ (puzzle832 1501).Wins := by no_win_search

/-- 闪刀起动-交闪：处理完加入手卡的时候墓地有 3 张以上魔法卡的话可以抽 1 张，也可以不抽，怪兽卡不算；不能加入同名卡。闪刀术式-烈火再燃：破坏 1 只表侧表示怪兽，有 3 张以上魔法卡的话再破坏 1 张魔法·陷阱卡，
也可以不破坏；对象已经不在场上的话后半句也不处理。闪刀术式-妨害波纹：破坏 1 张盖放的魔法·陷阱卡，再破坏 1 只怪兽。三张都要主要怪兽区域没有怪兽才能发动 -/
theorem puzzle832_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := axeRaider.toMonster; let n := skyStrikerMobilizeEngage;
    let f := skyStrikerManeuverAfterburners;
    let q := skyStrikerManeuverJammingWaves; let g := [potOfGreed, raigeki, darkHole];
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := [hinotama, f, n, hyo], spellTraps := [v] }
      { monsters := [x], spellTraps := [v] };
    let c := fun i => [Action.activate 0 none] ++ p ++ [.choose (some (.deck i false))];
    let m := some (Target.monster .opp 0); let u := some (Target.spellTrap .opp 0);
    [see (s [n] g []) (c 1 ++ [.choose (some (.alt 0))]), see (s [n] g []) (c 1 ++ [.choose none]),
      see (s [n] [raigeki, darkHole, hyo] []) (c 1),
      see (s [n] g []) (c 2), see (s [n] g []) (c 0), see (s [n] g [x]) [.activate 0 none],
      see (s [f] g []) ([.activate 0 m] ++ p ++ [.choose u]),
      see (s [f] g []) ([.activate 0 m] ++ p ++ [.choose none]),
      see (s [f] g []) ([.activate 0 m, .activateSet 0 m] ++ p),
      see (s [f] [raigeki, darkHole] []) ([.activate 0 m] ++ p),
      see (s [q] g []) ([.activate 0 u] ++ p ++ [.choose m]),
      see (s [q] [raigeki, darkHole] []) ([.activate 0 u] ++ p),
      see (s [q] g []) [.activate 0 m]] =
    [some ([[], ["巨斧袭击者"], ["强欲之壶", "雷击", "黑洞", "闪刀起动-交闪"], [], ["闪刀术式-烈火再燃", "火球"], [], ["强制脱出装置"],
      ["强制脱出装置"]], [[8000, 8000], [], [1700]]), some ([[], ["巨斧袭击者"], ["强欲之壶", "雷击", "黑洞", "闪刀起动-交闪"], [],
      ["闪刀术式-烈火再燃"], [], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [], [1700]]), some ([[], ["巨斧袭击者"], ["雷击",
      "黑洞", "冰", "闪刀起动-交闪"], [], ["闪刀术式-烈火再燃"], [], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [], [1700]]), none,
      none, none, some ([[], [], ["强欲之壶", "雷击", "黑洞", "闪刀术式-烈火再燃"], ["巨斧袭击者", "强制脱出装置"], [], [], ["强制脱出装置"],
      []], [[8000, 8000], [], []]), some ([[], [], ["强欲之壶", "雷击", "黑洞", "闪刀术式-烈火再燃"], ["巨斧袭击者"], [], [],
      ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [], []]), some ([[], [], ["强欲之壶", "雷击", "黑洞", "闪刀术式-烈火再燃"],
      ["强制脱出装置"], [], ["巨斧袭击者"], ["强制脱出装置"], []], [[8000, 8000], [], []]), some ([[], [], ["雷击", "黑洞",
      "闪刀术式-烈火再燃"], ["巨斧袭击者"], [], [], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [], []]), some ([[], [], ["强欲之壶",
      "雷击", "黑洞", "闪刀术式-妨害波纹"], ["强制脱出装置", "巨斧袭击者"], [], [], ["强制脱出装置"], []], [[8000, 8000], [], []]),
      some ([[], ["巨斧袭击者"], ["雷击", "黑洞", "闪刀术式-妨害波纹"], ["强制脱出装置"], [], [], ["强制脱出装置"], []], [[8000, 8000], [],
      [1700]]), none] := by decide +kernel

/-- 闪刀姬-阿泽莉娅：素材是 2 只光·暗属性怪兽；特殊召唤的场合破坏场上 1 张卡，那之后自己墓地的魔法卡在 3 张以下的话这张卡送去墓地，对象已经不在场上的话不送。和对方怪兽进行战斗的伤害步骤开始时，
把墓地 1 张魔法卡除外，破坏那只怪兽；墓地没有魔法卡、还在攻击宣言的话不行 -/
theorem puzzle832_azalea_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p; let x := axeRaider.toMonster;
    let z := Zone.emz false; let q := skyStrikerAceAzalea;
    let g := [potOfGreed, raigeki, darkHole]; let o := opticlops.toMonster; let e := mysticalElf.toMonster;
    let s := fun (g : List Card) (a : List Monster) => State.setup
      { monsters := a, grave := g, extra := [q], spellTraps := [v] } { monsters := [x], spellTraps := [v] };
    let l := [Action.extraSummon 0 [0, 1] false z]; let t := fun i => l ++ [.trigger 0 (some (.monster .opp i))];
    let f := b ++ [.attack 0 (some 0)] ++ p; let m := { q.toMonster .attack z with sp := some .extra };
    [see (s g [o, e]) (t 0 ++ p), see (s (hinotama :: g) [o, e]) (t 0 ++ p), see (s (hyo :: g) [o, e]) (t 0 ++ p),
      see (s g [o, e]) (t 0 ++ [.activateSet 0 (some (.monster .opp 0))] ++ p), see (s g [o, x]) l,
      see (s g [m]) (f ++ [.trigger 0 none [1]] ++ p), see (s g [m]) (f ++ [.pass] ++ p),
      see (s [hyo] [m]) (f ++ [.trigger 0 none [0]]),
      see (s g [m]) (b ++ [.attack 0 (some 0), .trigger 0 none [1]])] =
    [some ([[], [], ["强欲之壶", "雷击", "黑洞", "红色独眼巨人", "圣精灵", "闪刀姬-阿泽莉娅"], ["巨斧袭击者"], ["强制脱出装置"], ["强制脱出装置"]],
      [[8000, 8000], [], []]), some ([["闪刀姬-阿泽莉娅"], [], ["火球", "强欲之壶", "雷击", "黑洞", "红色独眼巨人", "圣精灵"], ["巨斧袭击者"],
      ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [1500], []]), some ([[], [], ["冰", "强欲之壶", "雷击", "黑洞", "红色独眼巨人",
      "圣精灵", "闪刀姬-阿泽莉娅"], ["巨斧袭击者"], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [], []]), some ([["闪刀姬-阿泽莉娅"], [],
      ["强欲之壶", "雷击", "黑洞", "红色独眼巨人", "圣精灵"], ["强制脱出装置"], ["强制脱出装置"], []], [[8000, 8000], [1500], []]), none,
      some ([["闪刀姬-阿泽莉娅"], [], ["强欲之壶", "黑洞"], ["巨斧袭击者"], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [1500], []]),
      some ([["闪刀姬-阿泽莉娅"], ["巨斧袭击者"], ["强欲之壶", "雷击", "黑洞"], [], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [1500],
      [1700]]), none, none] := by decide +kernel

/-- 闪刀姬-雫空：对方表侧表示怪兽的攻击力·守备力下降自己墓地魔法卡的数量×100。闪刀姬-飒天：可以直接攻击，进行战斗的伤害计算后把卡组 1 张「闪刀」卡送去墓地；雫空不能直接攻击 -/
theorem puzzle832_battle_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p; let x := axeRaider.toMonster;
    let z := Zone.emz false; let g := [potOfGreed, raigeki, darkHole, hyo];
    let m := fun (c : Card) => { c.toMonster .attack z with sp := some Birth.extra }; let h := m skyStrikerAceHayate;
    let w := m skyStrikerAceShizuku;
    let s := fun (a : List Monster) (d : List Card) => State.setup
      { monsters := a, grave := g, deck := d, spellTraps := [v] }
      { monsters := [x, mysticalElf.toMonster .defense, hyo.toMonster .faceDown], spellTraps := [v] };
    let f := b ++ [.attack 0 none] ++ p ++ p; let t := f ++ [.trigger 0 none] ++ p;
    let d := [skyStrikerMobilizeEngage, hinotama];
    [see (s [w] []) [], see (s [w] []) (b ++ [.attack 0 none]), see (s [h] d) (t ++ [.choose (some (.deck 0 false))]),
      see (s [h] d) (t ++ [.choose (some (.deck 1 false))]),
      see (s [h] [hinotama]) (f ++ [.trigger 0 none]),
      see (s [h] d) (b ++ [.attack 0 (some 1)] ++ p ++ p ++ [.trigger 0 none]
        ++ p ++ [.choose (some (.deck 0 false))])] =
    [some ([["闪刀姬-雫空"], ["巨斧袭击者", "圣精灵", "冰"], ["强欲之壶", "雷击", "黑洞", "冰"], []], [[8000, 8000], [1500], [1400,
      500, 800], [850, 1700, 1200]]), none, some ([["闪刀姬-飒天"], ["巨斧袭击者", "圣精灵", "冰"], ["强欲之壶", "雷击", "黑洞", "冰",
      "闪刀起动-交闪"], []], [[8000, 6500], [1500], [1700, 800, 800], [1150, 2000, 1200]]), none, none,
      some ([["闪刀姬-飒天"], ["巨斧袭击者", "圣精灵", "冰"], ["强欲之壶", "雷击", "黑洞", "冰", "闪刀起动-交闪"], []], [[7500, 8000],
      [1500], [1700, 800, 800], [1150, 2000, 1200]])] := by decide +kernel

/-! ## 残局 833：优秀精灵

自己手卡有优秀精灵（攻 1800；从卡组把 1 张装备魔法卡送去墓地，攻击力上升 500；战斗破坏怪兽时从卡组把 1 只 4 星以下的光属性·魔法师族怪兽加入手卡或者特殊召唤）、团结之力
（自己场上每有 1 只表侧表示怪兽上升 800）和灵魂捕获者（破坏对方 1 只怪兽，对方回复 1000 基本分），卡组有黑项链、魔法剑士 尼奥（攻 1700）和摩诃毗卢（攻 1550）。对方场上有攻击表示的恶魔召唤
（攻 2500）和钻石龙（攻 2100）。

灵魂捕获者破坏恶魔召唤，优秀精灵的攻击力上升到 3100，战斗破坏钻石龙，特殊召唤的尼奥接着直接攻击：1000 + 1700 - 1000。 -/

def puzzle833 (lp : Nat) : State :=
  State.setup
    { hand := [thoroughbredElf, unitedWeStand, soulTaker], deck := [blackPendant, neoTheMagicSwordsman, mahaVailo] }
    { lp, monsters := [summonedSkull.toMonster, hyozanryu.toMonster] }

theorem puzzle833_line :
    (puzzle833 1700).isLethal [.activate 2 (some (.monster .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .ignite 0 [] none, .pass, .pass,
      .choose (some (.deck 0 false)), .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.altAt 1 (.deck 0 false))), .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle833_wins : (puzzle833 1700).Wins := by win_search

theorem puzzle833_lp1701 : ¬ (puzzle833 1701).Wins := by no_win_search

/-- 优秀精灵：把卡组 1 张装备魔法卡送去墓地，这张卡的攻击力上升 500，同名卡 1 回合只能用 1 次。战斗破坏怪兽时，从卡组把 1 只 4 星以下的光属性·魔法师族怪兽加入手卡或者特殊召唤，同名怪兽、8 星的宇宙女王、
不是魔法师族的圣构体不行；怪兽区域满了的话只能加入手卡 -/
theorem puzzle833_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p; let x := axeRaider.toMonster;
    let q := thoroughbredElf; let w := fun (k i : Nat) => [Action.choose (some (.altAt k (.deck i false)))];
    let d := [blackPendant, hinotama, neoTheMagicSwordsman, thoroughbredElf, cosmoQueen, lightEffigy];
    let s := fun (a : List Monster) (d : List Card) => State.setup
      { monsters := a, deck := d, spellTraps := [v] } { monsters := [x], spellTraps := [v] };
    let i := [Action.ignite 0 [] none] ++ p; let f := b ++ [.attack 0 (some 0)] ++ p ++ p ++ [.trigger 0 none] ++ p;
    let c := fun i => [Action.choose (some (.deck i false))];
    let y := q.toMonster; let h := hyo.toMonster;
    [see (s [y] d) (i ++ c 0), see (s [y] d) (i ++ c 1), see (s [y] d) (i ++ c 0 ++ [.ignite 0 [] none]),
      see (s [y, y] d) (i ++ c 0 ++ [.ignite 1 [] none]),
      see (s [y] [hinotama]) [.ignite 0 [] none], see (s [y] d) (f ++ w 0 2), see (s [y] d) (f ++ w 1 2),
      see (s [y] d) (f ++ w 1 3), see (s [y] d) (f ++ w 0 4),
      see (s [y] d) (f ++ w 1 5), see (s [y, h, h, h, h] d) (f ++ w 1 2), see (s [y, h, h, h, h] d) (f ++ w 0 2)] =
    [some ([["优秀精灵"], ["巨斧袭击者"], ["黑项链"], [], [], []], [[8000, 8000], [2300], [1700]]), none, none, none, none,
      some ([["优秀精灵"], [], [], ["巨斧袭击者"], ["魔法剑士 尼奥"], []], [[8000, 7900], [1800], []]), some ([["优秀精灵",
      "魔法剑士 尼奥"], [], [], ["巨斧袭击者"], [], []], [[8000, 7900], [1800, 1700], []]), none, none, none, none,
      some ([["优秀精灵", "冰", "冰", "冰", "冰"], [], [], ["巨斧袭击者"], ["魔法剑士 尼奥"], []], [[8000, 7900], [1800, 800, 800,
      800, 800], []])] := by decide +kernel

/-- 天空的圣域（密码 56433456）的替身：神召新星、神秘之代行者 厄斯看场上有没有它。

导入不了（天使族怪兽的战斗对它的控制者的战斗伤害变成 0），这里只写卡名和种类，在模型里不能发动。 -/
def theSanctuaryInTheSky : Card :=
  { name := "天空的圣域", kind := .spell .field .nothing, ifControl := [{ count := 99 }],
    series := ["The Sanctuary in the Sky"] }

/-- 主宰者·许珀里翁（密码 55794644）的替身：神秘之代行者 厄斯把它从卡组加入手卡。

导入不了（把自己的手卡·场上·墓地的「代行者」怪兽除外特殊召唤），这里只写卡名和数值。 -/
def masterHyperion : Card :=
  { name := "主宰者·许珀里翁",
    kind := .monster { level := 8, atk := 2700, dfn := 2100, race := .fairy, attr := .light },
    series := ["Hyperion"] }

/-! ## 残局 834：神秘之代行者 厄斯、神召新星

自己手卡有神秘之代行者 厄斯（攻 1000；召唤成功时从卡组把 1 只「代行者」怪兽加入手卡），场上有神召新星（攻 1400；被战斗破坏送去墓地时从卡组特殊召唤 1 只攻击力 1500 以下的光属性·天使族怪兽），盖放着雷破
（丢弃 1 张手卡，破坏场上 1 张卡），卡组有创造之代行者 维纳斯（攻 1600）和圣构体（攻 1500）。对方场上有攻击表示的双生精灵（攻 1900）和精灵剑士（攻 1400）。

厄斯加入手卡的怪兽当作雷破的代价，破坏双生精灵。神召新星和精灵剑士同归于尽，从卡组来的圣构体还能攻击：1000 + 1500。 -/

def puzzle834 (lp : Nat) : State :=
  State.setup
    { hand := [theAgentOfMysteryEarth], monsters := [novaSummoner.toMonster], spellTraps := [raigekiBreak.toSet],
      deck := [theAgentOfCreationVenus, lightEffigy] }
    { lp, monsters := [geminiElf.toMonster, celticGuardian.toMonster] }

theorem puzzle834_line :
    (puzzle834 2500).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.altAt 0 (.deck 0 false))), .activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.altAt 0 (.deck 0 false))), .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle834_wins : (puzzle834 2500).Wins := by win_search

theorem puzzle834_lp2501 : ¬ (puzzle834 2501).Wins := by no_win_search

/-- 神召新星：从卡组特殊召唤 1 只攻击力 1500 以下的光属性·天使族怪兽；场上（对方场上也算）有天空的圣域的话，也可以特殊召唤天空骑士 珀耳修斯；被效果破坏的话不行。神秘之代行者 厄斯：
从卡组把 1 只「代行者」怪兽加入手卡，同名卡不行；场上有天空的圣域的话，也可以加入主宰者·许珀里翁 -/
theorem puzzle834_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p; let x := hyo.toMonster;
    let w := fun (k i : Nat) => [Action.choose (some (.altAt k (.deck i false)))];
    let d := [lightEffigy, airknightParshath, dunamesDarkWitch, theAgentOfMysteryEarth, theAgentOfCreationVenus,
      masterHyperion, hyo];
    let n := novaSummoner; let q := theAgentOfMysteryEarth; let k := faceUp theSanctuaryInTheSky;
    let y := celticGuardian.toMonster;
    let s := fun (h : List Card) (a : List Monster) (l m : List SetCard) => State.setup
      { hand := h, monsters := a, deck := d, spellTraps := v :: l }
        { monsters := if h.isEmpty then [y, x] else [x], spellTraps := v :: m };
    let f := b ++ [.attack 0 (some 0)] ++ p ++ p ++ [.trigger 0 none] ++ p;
    let u := [Action.summon 0 [], .trigger 0 none] ++ p; let r := [n.toMonster];
    [see (s [] r [] []) (f ++ w 0 0), see (s [] r [] []) (f ++ w 0 2), see (s [] r [] []) (f ++ w 1 1),
      see (s [] r [k] []) (f ++ w 1 1), see (s [] r [] [k]) (f ++ w 1 1),
      see (s [] r [k] []) (f ++ w 0 0),
      see (s [ookazi] r [raigekiBreak.toSet] [])
        ([.activateSet 1 (some (.monster .mine 0)) [0]] ++ p ++ [.trigger 0 none]),
      see (s [q] [] [] []) (u ++ w 0 4), see (s [q] [] [] []) (u ++ w 0 3), see (s [q] [] [] []) (u ++ w 1 5),
      see (s [q] [] [k] []) (u ++ w 1 5), see (s [q] [] [k] []) (u ++ w 0 4)] =
    [some ([["圣构体"], ["冰"], ["神召新星"], ["精灵剑士"], [], []], [[8000, 8000], [1500], [800]]), none, none,
      some ([["天空骑士 珀耳修斯"], ["冰"], ["神召新星"], ["精灵剑士"], [], []], [[8000, 8000], [1900], [800]]),
      some ([["天空骑士 珀耳修斯"], ["冰"], ["神召新星"], ["精灵剑士"], [], []], [[8000, 8000], [1900], [800]]), some ([["圣构体"],
      ["冰"], ["神召新星"], ["精灵剑士"], [], []], [[8000, 8000], [1500], [800]]), none, some ([["神秘之代行者 厄斯"], ["冰"], [],
      [], ["创造之代行者 维纳斯"], []], [[8000, 8000], [1000], [800]]), none, none, some ([["神秘之代行者 厄斯"], ["冰"], [], [],
      ["主宰者·许珀里翁"], []], [[8000, 8000], [1000], [800]]), some ([["神秘之代行者 厄斯"], ["冰"], [], [], ["创造之代行者 维纳斯"],
      []], [[8000, 8000], [1000], [800]])] := by decide +kernel

/-! ## 残局 835：炎狱妖猴、炎狱反击

自己手卡有炎狱妖猴（攻 200；被战斗破坏送去墓地时从卡组把 1 只守备力 200 的怪兽加入手卡），场上有牛头人（攻 1700）和巨斧袭击者（攻 1700），盖放着两张炎狱反击（把自己墓地 1 只守备力 200 的炎属性怪兽除外，
无效并破坏魔法·陷阱卡的发动），墓地有炎狱魔术师（守 200）。对方场上有攻击表示的冰（攻 800），盖放着神圣防护罩 -反射镜力- 和炸裂装甲。

墓地只有 1 只能除外的怪兽，第二张炎狱反击没有代价。炎狱妖猴自己也是守备力 200 的炎属性怪兽，先让它去撞冰：900 + 1700。 -/

def puzzle835 (lp : Nat) : State :=
  State.setup
    { hand := [flamvellPoun], grave := [flamvellMagician], monsters := [battleOx.toMonster, axeRaider.toMonster],
      deck := [neoFlamvellSabre], spellTraps := [flamvellCounter.toSet, flamvellCounter.toSet] }
    { lp, monsters := [hyo.toMonster], spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }

theorem puzzle835_line :
    (puzzle835 2600).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 2 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .attack 0 (some 0),
      .pass, .activateSet 0 none, .activateSet 0 none [0], .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .activateSet 0 none, .activateSet 0 none [0], .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle835_wins : (puzzle835 2600).Wins := by win_search

theorem puzzle835_lp2601 : ¬ (puzzle835 2601).Wins := by no_win_search

/-- 炎狱妖猴：被战斗破坏送去墓地时，从卡组把 1 只守备力 200 的怪兽加入手卡，不看种族和属性；守备力不是 200 的怪兽不行。炎狱反击：除外的怪兽要是炎属性、守备力 200，暗属性的栗子球、
守备力 2000 的炎狱护卫龙不行 -/
theorem puzzle835_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card)].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p; let x := axeRaider.toMonster;
    let q := flamvellPoun; let k := flamvellCounter.toSet;
    let d := [neoFlamvellSabre, kuriboh, hyo, clownZombie]; let a := [axeRaider.toMonster];
    let s := fun (g : List Card) (a : List Monster) (o : List SetCard) => State.setup
      { monsters := a, grave := g, deck := d, spellTraps := [k, v] }
      { monsters := [x], hand := [hinotama], spellTraps := o ++ [v] };
    let f := b ++ [.attack 0 (some 0)] ++ p ++ p ++ [.trigger 0 none] ++ p;
    let c := fun i => [Action.choose (some (.deck i false))];
    let g := [neoFlamvellSabre, kuriboh, flamvellGuard];
    let r := b ++ [.attack 0 (some 0), .pass, .activateSet 0 none];
    [see (s [] [q.toMonster] []) (f ++ c 0), see (s [] [q.toMonster] []) (f ++ c 1),
      see (s [] [q.toMonster] []) (f ++ c 2), see (s [] [q.toMonster] []) (f ++ c 3),
      see (s g a [mirrorForce.toSet]) (r ++ [.activateSet 0 none [0]] ++ p),
      see (s g a [mirrorForce.toSet]) (r ++ [.activateSet 0 none [1]]),
      see (s g a [mirrorForce.toSet]) (r ++ [.activateSet 0 none [2]]),
      see (s [] a [mirrorForce.toSet]) (r ++ [.activateSet 0 none [0]]),
      see (s g a [mirrorForce.toSet]) (r ++ p)] =
    [some ([[], ["巨斧袭击者"], ["炎狱妖猴"], [], ["新炎狱剑士"], ["火球"], ["炎狱反击", "强制脱出装置"], ["强制脱出装置"]], [[6500, 8000], [],
      [1700]]), some ([[], ["巨斧袭击者"], ["炎狱妖猴"], [], ["栗子球"], ["火球"], ["炎狱反击", "强制脱出装置"], ["强制脱出装置"]], [[6500,
      8000], [], [1700]]), none, none, some ([["巨斧袭击者"], ["巨斧袭击者"], ["栗子球", "炎狱护卫龙", "炎狱反击"], ["神圣防护罩 -反射镜力-"],
      [], ["火球"], ["强制脱出装置"], ["强制脱出装置"]], [[8000, 8000], [1700], [1700]]), none, none, none, some ([[],
      ["巨斧袭击者"], ["新炎狱剑士", "栗子球", "炎狱护卫龙", "巨斧袭击者"], ["神圣防护罩 -反射镜力-"], [], ["火球"], ["炎狱反击", "强制脱出装置"],
      ["强制脱出装置"]], [[8000, 8000], [], [1700]])] := by decide +kernel

/-! ## 残局 836：冥界骑士 崔斯坦

自己手卡有冥界骑士 崔斯坦（攻 1800；召唤成功时把自己墓地 1 只守备力 0 的不死族怪兽加入手卡，自己场上有其他不死族怪兽的话攻击力上升 300）和死者苏生，墓地有僵尸男孩（攻 2000，守 0），盖放着雷破（丢弃 1 张手卡，
破坏场上 1 张卡）。对方场上有攻击表示的双生精灵（攻 1900）。

先用死者苏生的话雷破就没有代价了。崔斯坦先把僵尸男孩拿回手卡，当作雷破的代价丢弃，再用死者苏生特殊召唤它：2000 + 2100。 -/

def puzzle836 (lp : Nat) : State :=
  State.setup
    { hand := [tristanKnightOfTheUnderworld, monsterReborn], grave := [zombino],
      spellTraps := [raigekiBreak.toSet] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle836_line :
    (puzzle836 4100).isLethal [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .activateSet 0 (some (.monster .opp 0)) [1], .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle836_wins : (puzzle836 4100).Wins := by win_search

theorem puzzle836_lp4101 : ¬ (puzzle836 4101).Wins := by no_win_search

/-- 冥界骑士 崔斯坦：召唤成功时把自己墓地 1 只守备力 0 的不死族怪兽加入手卡，不是不死族的不行，守备力 200 的白骨也不行。自己场上有其他表侧表示的不死族怪兽的话攻击力上升 300，里侧表示的、对方场上的不算；
用心变得到了控制权的话算 -/
theorem puzzle836_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := axeRaider.toMonster; let q := tristanKnightOfTheUnderworld;
    let g := [zombino, hyo, mysticalElf, skullServant];
    let s := fun (a : List Monster) (o : List Monster) => State.setup
      { hand := [q, changeOfHeart], monsters := a, grave := g, spellTraps := [v] }
        { monsters := x :: o, spellTraps := [v] };
    let u := fun i => [Action.summon 0 [], .trigger 0 (some (.grave .mine i))]; let z := zombino.toMonster;
    let n := [Action.summon 0 []] ++ p ++ [.pass];
    [see (s [] []) (u 0 ++ p), see (s [] []) (u 1), see (s [] []) (u 3), see (s [z] []) n,
      see (s [zombino.toMonster .faceDown] []) n,
      see (s [] [z]) n, see (s [] [z]) (n ++ [.activate 0 (some (.take .opp 1 .main))] ++ p),
      see (s [q.toMonster] []) n] =
    [some ([["冥界骑士 崔斯坦"], ["巨斧袭击者"], ["冰", "圣精灵", "白骨"], [], ["心变", "僵尸男孩"], []], [[8000, 8000], [1800],
      [1700]]), none, none, some ([["僵尸男孩", "冥界骑士 崔斯坦"], ["巨斧袭击者"], ["僵尸男孩", "冰", "圣精灵", "白骨"], [], ["心变"], []],
      [[8000, 8000], [2000, 2100], [1700]]), some ([["僵尸男孩", "冥界骑士 崔斯坦"], ["巨斧袭击者"], ["僵尸男孩", "冰", "圣精灵", "白骨"],
      [], ["心变"], []], [[8000, 8000], [2000, 1800], [1700]]), some ([["冥界骑士 崔斯坦"], ["巨斧袭击者", "僵尸男孩"], ["僵尸男孩",
      "冰", "圣精灵", "白骨"], [], ["心变"], []], [[8000, 8000], [1800], [1700, 2000]]), some ([["冥界骑士 崔斯坦", "僵尸男孩"],
      ["巨斧袭击者"], ["僵尸男孩", "冰", "圣精灵", "白骨", "心变"], [], [], []], [[8000, 8000], [2100, 2000], [1700]]),
      some ([["冥界骑士 崔斯坦", "冥界骑士 崔斯坦"], ["巨斧袭击者"], ["僵尸男孩", "冰", "圣精灵", "白骨"], [], ["心变"], []], [[8000, 8000],
      [2100, 2100], [1700]])] := by decide +kernel

/-! ## 残局 837：电豪灵蜥、岚龙

自己手卡有电豪灵蜥和岚龙（都是攻 1500；自己场上有魔法师族怪兽的话可以从手卡特殊召唤；被破坏送去墓地的话，电豪灵蜥从卡组、岚龙从墓地特殊召唤 1 只攻击力 1500·守备力 200 的怪兽），场上有圣精灵（攻 800，魔法师族），
卡组有新炎狱剑士（攻 1500；对方墓地的卡在 4 张以下的话上升 600）。对方场上有攻击表示的双生精灵（攻 1900）。

手卡的两只都能出场，攻击力都不够。让电豪灵蜥去撞双生精灵，从卡组特殊召唤新炎狱剑士：200 + 800 + 1500。 -/

def puzzle837 (lp : Nat) : State :=
  State.setup
    { hand := [jigabyte, ranryu], monsters := [mysticalElf.toMonster], deck := [neoFlamvellSabre] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle837_line :
    (puzzle837 2500).isLethal [.summon 0 [], .pass, .pass, .proc 0 false [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle837_wins : (puzzle837 2500).Wins := by win_search

theorem puzzle837_lp2501 : ¬ (puzzle837 2501).Wins := by no_win_search

/-- 电豪灵蜥、岚龙：自己场上有魔法师族怪兽的话可以从手卡特殊召唤，场上已经有同名怪兽的话不行。被战斗或效果破坏送去墓地的话，电豪灵蜥从卡组特殊召唤 1 只攻击力 1500·守备力 200 的怪兽，岚龙特殊召唤墓地的 1 只，
都不能选同名怪兽 -/
theorem puzzle837_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p; let x := axeRaider.toMonster;
    let q := jigabyte; let r := ranryu; let e := mysticalElf.toMonster;
    let d := [inariFire, neoFlamvellSabre, jigabyte, ranryu, cyberDragon];
    let g := [inariFire, jigabyte, ranryu, hyo];
    let s := fun (h : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, deck := d, grave := g, spellTraps := [v, raigekiBreak.toSet] }
        { monsters := [x], spellTraps := [v] };
    let h := [Action.proc 0 false []]; let k := [Action.activateSet 1 (some (.monster .mine 0)) [0]] ++ p;
    let c := fun i => [Action.trigger 0 none] ++ p ++ [.choose (some (.deck i false))];
    let f := b ++ [.attack 0 (some 0)] ++ p ++ p; let t := fun i => [Action.trigger 0 (some (.grave .mine i))];
    [see (s [q] [e]) (h ++ p), see (s [q] [x]) h, see (s [q] [e, q.toMonster]) h, see (s [r] [e]) (h ++ p),
      see (s [ookazi] [q.toMonster]) (k ++ c 0),
      see (s [ookazi] [q.toMonster]) (k ++ c 2), see (s [ookazi] [q.toMonster]) (k ++ c 3),
      see (s [ookazi] [q.toMonster]) (k ++ c 4), see (s [] [q.toMonster]) (f ++ c 1),
      see (s [ookazi] [r.toMonster]) (k ++ t 1 ++ p), see (s [ookazi] [r.toMonster]) (k ++ t 2),
      see (s [] [r.toMonster]) (f ++ t 0 ++ p)] =
    [some ([["圣精灵", "电豪灵蜥"], ["巨斧袭击者"], ["稻荷火", "电豪灵蜥", "岚龙", "冰"], [], [], []], [[8000, 8000], [800, 1500],
      [1700]]), none, none, some ([["圣精灵", "岚龙"], ["巨斧袭击者"], ["稻荷火", "电豪灵蜥", "岚龙", "冰"], [], [], []], [[8000,
      8000], [800, 1500], [1700]]), some ([["稻荷火"], ["巨斧袭击者"], ["稻荷火", "电豪灵蜥", "岚龙", "冰", "昼夜的大火灾", "电豪灵蜥",
      "雷破"], [], [], []], [[8000, 8000], [1500], [1700]]), none, some ([["岚龙"], ["巨斧袭击者"], ["稻荷火", "电豪灵蜥", "岚龙",
      "冰", "昼夜的大火灾", "电豪灵蜥", "雷破"], [], [], []], [[8000, 8000], [1500], [1700]]), none, some ([["新炎狱剑士"],
      ["巨斧袭击者"], ["稻荷火", "电豪灵蜥", "岚龙", "冰", "电豪灵蜥"], [], [], []], [[7800, 8000], [2100], [1700]]),
      some ([["电豪灵蜥"], ["巨斧袭击者"], ["稻荷火", "岚龙", "冰", "昼夜的大火灾", "岚龙", "雷破"], [], [], []], [[8000, 8000], [1500],
      [1700]]), none, some ([["稻荷火"], ["巨斧袭击者"], ["电豪灵蜥", "岚龙", "冰", "岚龙"], [], [], []], [[7800, 8000], [1500],
      [1700]])] := by decide +kernel

/-! ## 残局 838：武神帝-须佐之男

自己场上有武神-倭（攻 1800）和武神器-八咫（攻 1700），卡组有武神器-丛云（在墓地除外，破坏场上 1 张表侧表示的卡）和武神器-羽羽斩（攻击的伤害步骤从手卡送去墓地，1 只「武神」怪兽的攻击力变成原本攻击力的两倍），
额外卡组有武神帝-须佐之男（攻 2400，可以攻击对方全部怪兽各 1 次；取除 1 个超量素材，从卡组把 1 只「武神」怪兽加入手卡或者送去墓地）。对方场上有攻击表示的恶魔召唤（攻 2500）和冰（攻 800）。

丛云送去墓地的话只能破坏 1 只怪兽。把羽羽斩加入手卡，攻击冰：4800 - 800。 -/

def puzzle838 (lp : Nat) : State :=
  State.setup
    { monsters := [bujinYamato.toMonster, bujingiCrow.toMonster],
      deck := [bujingiQuilin, bujingiCrane], extra := [bujinteiSusanowo] }
    { lp, monsters := [summonedSkull.toMonster, hyo.toMonster] }

theorem puzzle838_line :
    (puzzle838 4000).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass, .ignite 0 [0] none, .pass, .pass,
      .choose (some (.altAt 0 (.deck 1 false))), .toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass,
      .activate 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle838_wins : (puzzle838 4000).Wins := by win_search

theorem puzzle838_lp4001 : ¬ (puzzle838 4001).Wins := by no_win_search

/-- 武神帝-须佐之男：素材是 2 只 4 星「武神」怪兽，场上只能有 1 只。取除 1 个超量素材，从卡组把 1 只「武神」怪兽加入手卡或者送去墓地，1 回合 1 次。可以攻击对方每只怪兽各 1 次，同一只怪兽不能攻击两次 -/
theorem puzzle838_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p; let x := hyo.toMonster;
    let q := bujinteiSusanowo; let w := fun (k i : Nat) => [Action.choose (some (.altAt k (.deck i false)))];
    let m := fun (l : List Card) => { q.toMonster with sp := some Birth.extra, xyzMats := l.map (·, false) };
    let y := bujinYamato;
    let s := fun (a : List Monster) => State.setup
      { hand := [ookazi], monsters := a, deck := [bujingiQuilin, hinotama], extra := [q], spellTraps := [v] }
        { monsters := [x, hyo.toMonster .defense], spellTraps := [v] };
    let i := [Action.ignite 0 [0] none] ++ p; let o := bujingiCrow.toMonster;
    let a := fun j => [Action.attack 0 (some j)] ++ p ++ p; let e := [Action.extraSummon 0 [0, 1] false .main];
    [see (s [m [y, y]]) (i ++ w 0 0), see (s [m [y, y]]) (i ++ w 1 0), see (s [m [y, y]]) (i ++ w 1 1),
      see (s [m [y, y]]) (i ++ w 0 0 ++ [.ignite 0 [0] none]),
      see (s [m []]) [.ignite 0 [0] none], see (s [y.toMonster, o]) (e ++ p), see (s [axeRaider.toMonster, o]) e,
      see (s [y.toMonster, o, m []]) e,
      see (s [m []]) (b ++ a 0 ++ a 0), see (s [m []]) (b ++ a 1 ++ [.attack 0 (some 1)])] =
    [some ([["武神帝-须佐之男"], ["冰", "冰"], ["武神-倭"], [], ["昼夜的大火灾", "武神器-丛云"], [], ["火球"], []], [[8000, 8000],
      [2400], [800, 800]]), some ([["武神帝-须佐之男"], ["冰", "冰"], ["武神-倭", "武神器-丛云"], [], ["昼夜的大火灾"], [], ["火球"],
      []], [[8000, 8000], [2400], [800, 800]]), none, none, none, some ([["武神帝-须佐之男"], ["冰", "冰"], [], [],
      ["昼夜的大火灾"], [], ["武神器-丛云", "火球"], []], [[8000, 8000], [2400], [800, 800]]), none, none,
      some ([["武神帝-须佐之男"], [], [], ["冰", "冰"], ["昼夜的大火灾"], [], ["武神器-丛云", "火球"], []], [[8000, 6400], [2400],
      []]), none] := by decide +kernel

/-! ## 残局 839：灵兽使 蕾拉、疾行机人 竹蜻蜓电子人

自己手卡有灵兽使 蕾拉（攻 100；召唤的场合从自己墓地特殊召唤 1 只「灵兽」怪兽）和疾行机人 竹蜻蜓电子人（自己场上有风属性怪兽的话可以从手卡特殊召唤；解放这张卡，从卡组特殊召唤 1 只「疾行机人」调整），墓地有灵兽使 文
（攻 1500，3 星），卡组有疾行机人 电电大公（攻 1000，3 星调整）和昼夜的大火灾（800 伤害），额外卡组有星尘充能战士（攻 2000，6 星；同调召唤成功时抽 1 张卡）。对方场上有攻击表示的冰（攻 800）。

先用 3 只怪兽攻击，到主要阶段 2 再同调召唤星尘充能战士抽卡：700 + 100 + 1000 + 800。 -/

def puzzle839 (lp : Nat) : State :=
  State.setup
    { hand := [ritualBeastTamerLara, speedroidTaketomborg], grave := [ritualBeastTamerWen],
      deck := [speedroidDenDenDaikoDuke, ookazi], extra := [stardustChargeWarrior] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle839_line :
    (puzzle839 2600).isLethal [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .proc 0 false [],
      .pass, .pass, .ignite 2 [2] none, .pass, .pass, .choose (some (.deck 0 false)), .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass, .toMain2, .extraSummon 0 [1, 2] false, .trigger 0 none, .pass,
      .pass, .activate 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle839_wins : (puzzle839 2600).Wins := by win_search

theorem puzzle839_lp2601 : ¬ (puzzle839 2601).Wins := by no_win_search

/-- 灵兽使 蕾拉、灵兽使 文：召唤的场合特殊召唤 1 只「灵兽」怪兽，蕾拉的在墓地，文的在除外区。同名卡 1 回合只能特殊召唤 1 次，通常召唤不算。疾行机人 竹蜻蜓电子人：自己场上有风属性怪兽的话可以从手卡特殊召唤，
1 回合只能特殊召唤 1 次；解放这张卡从卡组特殊召唤 1 只「疾行机人」调整，不是调整的不行，这个回合只能特殊召唤风属性怪兽 -/
theorem puzzle839_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := axeRaider.toMonster; let l := ritualBeastTamerLara;
    let n := ritualBeastTamerWen; let q := speedroidTaketomborg;
    let s := fun (h g b : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, banished := b,
        deck := [speedroidDenDenDaikoDuke, speedroidMenko], spellTraps := [v] }
      { monsters := [x], spellTraps := [v] };
    let u := fun t => [Action.summon 0 [], .trigger 0 (some t)];
    let r := fun i => [Action.activate 0 (some (.grave .mine i))]; let c := [Action.proc 0 false []] ++ p;
    let y := takuhee.toMonster; let i := [Action.ignite 1 [1] none] ++ p; let k := monsterReborn;
    [see (s [l] [n] [] []) (u (.grave .mine 0) ++ p), see (s [l] [hyo] [] []) (u (.grave .mine 0)),
      see (s [n] [l] [l] []) (u (.banished .mine 0) ++ p), see (s [n] [l] [l] []) (u (.grave .mine 0)),
      see (s [l, k] [n, n] [] []) (u (.grave .mine 0) ++ p ++ r 0),
      see (s [l, k] [n, l] [] []) (u (.grave .mine 0) ++ p ++ r 0 ++ p),
      see (s [n, k] [n] [] []) ([.summon 0 []] ++ p ++ [.pass] ++ r 0 ++ p),
      see (s [q] [] [] [y]) c, see (s [q] [] [] [x]) [.proc 0 false []],
      see (s [q, q] [] [] [y]) (c ++ [.proc 0 false []]),
      see (s [q] [] [] [y]) (c ++ i ++ [.choose (some (.deck 0 false))]),
      see (s [q] [] [] [y]) (c ++ i ++ [.choose (some (.deck 1 false))]),
      see (s [q, k] [hyo] [] [y]) (c ++ i ++ [.choose (some (.deck 0 false))] ++ r 0),
      see (s [q, k] [harpieLady] [] [y]) (c ++ i ++ [.choose (some (.deck 0 false))] ++ r 0 ++ p)] =
    [some ([["灵兽使 蕾拉", "灵兽使 文"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [100, 1500], [1700]]), none,
      some ([["灵兽使 文", "灵兽使 蕾拉"], ["巨斧袭击者"], ["灵兽使 蕾拉"], [], [], [], [], []], [[8000, 8000], [1500, 100],
      [1700]]), none, none, some ([["灵兽使 蕾拉", "灵兽使 文", "灵兽使 蕾拉"], ["巨斧袭击者"], ["死者苏生"], [], [], [], [], []],
      [[8000, 8000], [100, 1500, 100], [1700]]), some ([["灵兽使 文", "灵兽使 文"], ["巨斧袭击者"], ["死者苏生"], [], [], [], [],
      []], [[8000, 8000], [1500, 1500], [1700]]), some ([["橐蜚", "疾行机人 竹蜻蜓电子人"], ["巨斧袭击者"], [], [], [], [], [],
      []], [[8000, 8000], [1450, 600], [1700]]), none, none, some ([["橐蜚", "疾行机人 电电大公"], ["巨斧袭击者"],
      ["疾行机人 竹蜻蜓电子人"], [], [], [], [], []], [[8000, 8000], [1450, 1000], [1700]]), none, none, some ([["橐蜚",
      "疾行机人 电电大公", "鹰身女郎"], ["巨斧袭击者"], ["疾行机人 竹蜻蜓电子人", "死者苏生"], [], [], [], [], []], [[8000, 8000], [1450, 1000,
      1300], [1700]])] := by decide +kernel

/-- 辙之魔妖-车夫（密码 78936551）的替身：魔妖回天从卡组选它。

导入不了（复活一只「魔妖」怪兽，之后不能从额外卡组特殊召唤「魔妖」以外的怪兽），这里只写卡名和数值。 -/
def shafuTheWheeledMayakashi : Card :=
  { name := "辙之魔妖-车夫",
    kind := .monster { level := 3, atk := 1200, dfn := 400, race := .zombie, attr := .earth },
    series := ["Mayakashi"] }

/-- 再世之战神 伯列史特（密码 96540807）的替身：再世记从卡组选它。

导入不了（场上有原本攻击力或者守备力 2500 的怪兽时特殊召唤），这里只写卡名和数值。 -/
def regenesisWarrior : Card :=
  { name := "再世之战神 伯列史特",
    kind := .monster { level := 7, atk := 2500, dfn := 2500, race := .warrior, attr := .fire },
    series := ["Regenesis", "Warrior"] }

/-- 六花精 仙客来（密码 34614910）的替身：六花的一瓣从卡组选它。

导入不了（把手卡·场上的这张卡解放，下降怪兽的等级），这里只写卡名和数值。 -/
def cyclamenTheRikkaFairy : Card :=
  { name := "六花精 仙客来",
    kind := .monster { level := 4, atk := 1800, dfn := 800, race := .plant, attr := .water },
    series := ["Rikka"] }

/-- 直播☆双子 姬丝基勒·霜精（密码 54257392）的替身：秘密口令句看场上有没有「姬丝基勒」怪兽。

导入不了（卡被加入对方手卡时从墓地除外抽卡），这里只写卡名和数值。 -/
def liveTwinKiSikilFrost : Card :=
  { name := "直播☆双子 姬丝基勒·霜精",
    kind := .monster { level := 2, atk := 500, dfn := 0, race := .aqua, attr := .light },
    series := ["Ki-sikil", "Live☆Twin"] }

/-- 直播☆双子 璃拉·糖果（密码 81078880）的替身：秘密口令句看场上有没有「璃拉」怪兽。

导入不了（「邪恶★双子」怪兽的战斗发生战斗伤害时从墓地除外），这里只写卡名和数值。 -/
def liveTwinLilLaTreat : Card :=
  { name := "直播☆双子 璃拉·糖果",
    kind := .monster { level := 2, atk := 500, dfn := 0, race := .zombie, attr := .dark },
    series := ["Lil-la", "Live☆Twin"] }

/-- 邪恶★双子星 姬丝基勒·璃拉（密码 62098216）的替身：秘密口令句从卡组选它。

导入不了（解放 2 只连接怪兽特殊召唤），这里只写卡名、数值和召唤条件。 -/
def evilTwinsKiSikilLilLa : Card :=
  { name := "邪恶★双子星 姬丝基勒·璃拉",
    kind := .monster { level := 8, atk := 2200, dfn := 2200, race := .fiend, attr := .dark,
                       nomi := true, noSpecial := true },
    series := ["Evil★Twin", "Ki-sikil", "Lil-la"] }

/-- 邪恶★双子礼物（密码 60759087）的替身：秘密口令句从卡组选它。

导入不了（从 2 个效果里选 1 个发动），这里只写卡名和种类，在模型里不能发动。 -/
def evilTwinPresent : Card :=
  { name := "邪恶★双子礼物", kind := .spell .normal .nothing, ifControl := [{ count := 99 }],
    series := ["Evil★Twin"] }

/-- 霸王门 零（密码 96227613）的替身：光翼之龙从卡组选它。

导入不了（有灵摆效果），这里只写卡名、数值和灵摆刻度。 -/
def supremeKingGateZero : Card :=
  { name := "霸王门 零",
    kind := .monster { level := 7, atk := 0, dfn := 0, race := .fiend, attr := .dark, scale := some 0 },
    series := ["Supreme King", "Supreme King Gate"] }

/-- 霸王龙 扎克（密码 13331639）的替身：光翼之龙看场上有没有它。

导入不了（有灵摆效果），这里只写卡名、数值、灵摆刻度和融合素材的种族。 -/
def supremeKingZARC : Card :=
  { name := "霸王龙 扎克",
    kind := .monster { level := 12, atk := 4000, dfn := 4000, race := .dragon, attr := .dark,
                       nomi := true, scale := some 1,
                       extra := some (.fusion (List.replicate 4 { races := [.dragon] }))  },
    series := ["Supreme King"] }

/-- 化石融合（密码 59419719）的替身：奇迹之穿孔看墓地有没有它。

导入不了（用双方墓地的怪兽作融合素材），这里只写卡名和种类，在模型里不能发动。 -/
def fossilFusion : Card :=
  { name := "化石融合", kind := .spell .normal .nothing, ifControl := [{ count := 99 }],
    series := ["Fossil", "Polymerization", "Fusion"] }

/-- G石人·岩锤手（密码 98875863）的替身：G石人·卵石斗牛犬把它从卡组加入手卡。

导入不了（丢弃别的电子界族怪兽，下降这张卡的等级），这里只写卡名和数值。 -/
def gGolemRockHammer : Card :=
  { name := "G石人·岩锤手",
    kind := .monster { level := 6, atk := 1800, dfn := 2400, race := .cyberse, attr := .earth },
    series := ["G Golem"] }

/-- 叛逆之罪宝-蛇眼（密码 24081957）的替身：告死圣徒 濡血蝠鬼从卡组选它。

导入不了（把表侧表示怪兽当作永续魔法卡放到魔法与陷阱区域），这里只写卡名和种类，在模型里不能发动。 -/
def sinfulSpoilsOfSubversion : Card :=
  { name := "叛逆之罪宝-蛇眼", kind := .spell .normal .nothing, ifControl := [{ count := 99 }],
    series := ["Sinful Spoils", "Snake-Eye"] }

/-- 轮回的罪宝（密码 26334139）的替身：告死圣徒 濡血蝠鬼从卡组选它。

导入不了（从卡组选 1 只幻想魔族怪兽加入手卡或者特殊召唤，之后把手卡送去墓地），这里只写卡名和种类，在模型里不能发动。 -/
def sinfulSpoilsSubdual : Card :=
  { name := "轮回的罪宝", kind := .trap .normal .free .nothing, series := ["Sinful Spoils"] }

/-! ## 残局 840：抒情歌鸲-鸟鸣呼唤

自己手卡有抒情歌鸲-鸟鸣呼唤（从卡组把 1 只「抒情歌鸲」怪兽加入手卡或者送去墓地，之后可以从手卡特殊召唤 1 只卡名不同的「抒情歌鸲」怪兽）、抒情歌鸲-绿松石莺（攻 100；从手卡特殊召唤的场合，
从手卡·墓地特殊召唤 1 只「抒情歌鸲」怪兽）和恶魔召唤（攻 2500，6 星），卡组有抒情歌鸲-绿松石莺和抒情歌鸲-天青石鹡鸰（攻 200）。对方场上没有怪兽。

两只抒情歌鸲都能出场，解放绿松石莺通常召唤恶魔召唤：2500 + 200。 -/

def puzzle840 (lp : Nat) : State :=
  State.setup
    { hand := [lyriluscBirdCall, lyriluscTurquoiseWarbler, summonedSkull],
      deck := [lyriluscTurquoiseWarbler, lyriluscCelestineWagtail] }
    { lp }

theorem puzzle840_line :
    (puzzle840 2700).isLethal [.activate 0 none, .pass, .pass, .choose (some (.altAt 1 (.deck 1 false))),
      .choose (some (.hand 0 false)), .trigger 0 none, .pass, .pass, .choose (some (.gy 0 false)), .pass, .pass,
      .pass, .summon 0 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle840_wins : (puzzle840 2700).Wins := by win_search

theorem puzzle840_lp2701 : ¬ (puzzle840 2701).Wins := by no_win_search

/-- 抒情歌鸲-鸟鸣呼唤：从卡组把 1 只「抒情歌鸲」怪兽加入手卡或者送去墓地，之后可以从手卡特殊召唤 1 只「抒情歌鸲」怪兽，卡名和刚才那只相同的不行；1 回合只能发动 1 张。栗子球的呼唤笛：
从卡组把 1 只「栗子球」或「羽翼栗子球」加入手卡或者特殊召唤，怪兽区域满了的话只能加入手卡 -/
theorem puzzle840_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := axeRaider.toMonster; let a := [Action.activate 0 none] ++ p;
    let n := lyriluscTurquoiseWarbler; let m := lyriluscCelestineWagtail;
    let w := fun (k i : Nat) => [Action.choose (some (.altAt k (.deck i false)))];
    let s := fun (h : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, deck := [n, m, kuriboh, wingedKuriboh, hyo], spellTraps := [v] }
        { monsters := [x], spellTraps := [v] };
    let q := lyriluscBirdCall; let f := theFluteOfSummoningKuriboh;
    let c := fun i => [Action.choose (some (.hand i false))]; let y := hyo.toMonster;
    [see (s [q, m] []) (a ++ w 0 0 ++ c 0 ++ [.pass] ++ p), see (s [q, m] []) (a ++ w 1 0 ++ c 0 ++ [.pass] ++ p),
      see (s [q, m] []) (a ++ w 1 0 ++ [.choose none]), see (s [q, m] []) (a ++ w 1 1 ++ c 0),
      see (s [q, m] []) (a ++ w 0 0 ++ c 1), see (s [q, m] []) (a ++ w 0 2),
      see (s [q, q] []) (a ++ w 1 0 ++ [.activate 0 none]),
      see (s [f] []) (a ++ w 0 2), see (s [f] []) (a ++ w 1 3), see (s [f] []) (a ++ w 1 4),
      see (s [f] [y, y, y, y, y]) (a ++ w 1 2), see (s [f] [y, y, y, y, y]) (a ++ w 0 2)] =
    [some ([["抒情歌鸲-天青石鹡鸰"], ["巨斧袭击者"], ["抒情歌鸲-鸟鸣呼唤"], [], ["抒情歌鸲-绿松石莺"], []], [[8000, 8000], [200], [1700]]),
      some ([["抒情歌鸲-天青石鹡鸰"], ["巨斧袭击者"], ["抒情歌鸲-绿松石莺", "抒情歌鸲-鸟鸣呼唤"], [], [], []], [[8000, 8000], [200], [1700]]),
      some ([[], ["巨斧袭击者"], ["抒情歌鸲-绿松石莺", "抒情歌鸲-鸟鸣呼唤"], [], ["抒情歌鸲-天青石鹡鸰"], []], [[8000, 8000], [], [1700]]),
      none, none, none, none, some ([[], ["巨斧袭击者"], ["栗子球的呼唤笛"], [], ["栗子球"], []], [[8000, 8000], [], [1700]]),
      some ([["羽翼栗子球"], ["巨斧袭击者"], ["栗子球的呼唤笛"], [], [], []], [[8000, 8000], [300], [1700]]), none, none,
      some ([["冰", "冰", "冰", "冰", "冰"], ["巨斧袭击者"], ["栗子球的呼唤笛"], [], ["栗子球"], []], [[8000, 8000], [800, 800, 800,
      800, 800], [1700]])] := by decide +kernel

/-- 魔妖回天：从卡组把 1 张「魔妖」卡加入手卡或者送去墓地，同名卡不行。再世记：从卡组把 1 只「再世」怪兽加入手卡或者送去墓地；自己场上有「再世」怪兽的话，也可以把 1 只攻击力·守备力都是 2500 的怪兽加入手卡；
把墓地的这张卡除外，特殊召唤墓地 1 只「再世」怪兽，这个回合送去墓地的不行。秘密口令句：从卡组把 1 张「直播☆双子」或「邪恶★双子」魔法·陷阱卡加入手卡；「姬丝基勒」和「璃拉」怪兽都在自己场上的话，也可以加入「邪恶★双子」怪兽 -/
theorem puzzle840_choice_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := axeRaider.toMonster; let a := [Action.activate 0 none] ++ p;
    let w := fun (k i : Nat) => [Action.choose (some (.altAt k (.deck i false)))];
    let r := regenesisWarrior;
    let d := [shafuTheWheeledMayakashi, r, hyo, evilTwinPresent, evilTwinsKiSikilLilLa, mayakashiReturn,
      pesantaTheTitanOfTroubadours];
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := d, spellTraps := [v] } { monsters := [x], spellTraps := [v] };
    let k := liveTwinKiSikilFrost.toMonster; let l := liveTwinLilLaTreat.toMonster; let q := mayakashiReturn;
    let e := regenesis; let o := secretPassword;
    [see (s [q] [] []) (a ++ w 0 0), see (s [q] [] []) (a ++ w 1 0), see (s [q] [] []) (a ++ w 1 5),
      see (s [q, q] [] []) (a ++ w 1 0 ++ [.activate 0 none]),
      see (s [e] [] []) (a ++ w 0 1), see (s [e] [] []) (a ++ w 1 1), see (s [e] [] []) (a ++ w 2 6),
      see (s [e] [] [r.toMonster]) (a ++ w 2 6), see (s [e] [] [r.toMonster]) (a ++ w 2 2),
      see (s [] [e, r] []) ([.activateGrave 0 (some (.grave .mine 0))] ++ p),
      see (s [e] [r] []) (a ++ w 1 1 ++ [.activateGrave 2 (some (.grave .mine 0))]),
      see (s [o] [] []) (a ++ w 0 3), see (s [o] [] [k]) (a ++ w 1 4), see (s [o] [] [k, l]) (a ++ w 1 4),
      see (s [o] [] [k, l]) (a ++ w 0 3)] =
    [some ([[], ["巨斧袭击者"], ["魔妖回天"], [], ["辙之魔妖-车夫"], [], [], []], [[8000, 8000], [], [1700]]), some ([[],
      ["巨斧袭击者"], ["辙之魔妖-车夫", "魔妖回天"], [], [], [], [], []], [[8000, 8000], [], [1700]]), none, none, some ([[],
      ["巨斧袭击者"], ["再世记"], [], ["再世之战神 伯列史特"], [], [], []], [[8000, 8000], [], [1700]]), some ([[], ["巨斧袭击者"],
      ["再世之战神 伯列史特", "再世记"], [], [], [], [], []], [[8000, 8000], [], [1700]]), none, some ([["再世之战神 伯列史特"],
      ["巨斧袭击者"], ["再世记"], [], ["吟幽狮神 佩桑塔"], [], [], []], [[8000, 8000], [2500], [1700]]), none,
      some ([["再世之战神 伯列史特"], ["巨斧袭击者"], [], [], [], [], ["再世记"], []], [[8000, 8000], [2500], [1700]]), none,
      some ([[], ["巨斧袭击者"], ["秘密口令句"], [], ["邪恶★双子礼物"], [], [], []], [[8000, 8000], [], [1700]]), none,
      some ([["直播☆双子 姬丝基勒·霜精", "直播☆双子 璃拉·糖果"], ["巨斧袭击者"], ["秘密口令句"], [], ["邪恶★双子星 姬丝基勒·璃拉"], [], [], []],
      [[8000, 8000], [500, 500], [1700]]), some ([["直播☆双子 姬丝基勒·霜精", "直播☆双子 璃拉·糖果"], ["巨斧袭击者"], ["秘密口令句"], [],
      ["邪恶★双子礼物"], [], [], []], [[8000, 8000], [500, 500], [1700]])] := by decide +kernel

/-- 光翼之龙：场上有霸王龙 扎克的话，可以把「霸王门」灵摆怪兽特殊召唤，没有的话只能加入手卡。唤忌之咒眼：从手卡·墓地特殊召唤 1 只「咒眼」怪兽，没有太阴之咒眼的话不能从卡组选。六花的一瓣：
从卡组把 1 只「六花」怪兽加入手卡或者送去墓地，这个回合只能特殊召唤植物族怪兽。奇迹之穿孔：从卡组把 1 只 4 星以下的岩石族怪兽送去墓地，墓地有化石融合的话再抽 1 张卡。G石人·卵石斗牛犬：
召唤·特殊召唤的场合从卡组把 1 只同名怪兽加入手卡或者特殊召唤，这个回合只能特殊召唤电子界族怪兽；从手卡送去墓地的场合把 1 张「G石人」卡加入手卡 -/
theorem puzzle840_more_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := axeRaider.toMonster; let a := [Action.activate 0 none] ++ p;
    let w := fun (k i : Nat) => [Action.choose (some (.altAt k (.deck i false)))];
    let n := supremeKingGateZero; let g := gGolemPebbleDog; let y := basiliusFamiliarOfTheEvilEye;
    let d := [n, hyo, y, cyclamenTheRikkaFairy, rockOgreGrotto1, g, gGolemRockHammer, ookazi];
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, monsters := a, grave := g, deck := d, spellTraps := [v, raigekiBreak.toSet] }
        { monsters := [x], spellTraps := [v] };
    let i := [Action.ignite 0 [] none] ++ p; let z := { supremeKingZARC.toMonster with sp := some .extra };
    let o := rikkaPetal.toMonster;
    let e := evilEyeAwakening;
    let m := State.setup
      { hand := [wingsOfLight], monsters := [z], deck := d, spellTraps := [v, raigekiBreak.toSet] }
        { monsters := [x] }; let u := [Action.summon 0 [], .trigger 0 none] ++ p;
        let c := fun i => [Action.choose (some (.deck i false))]; let r := miracleRupture; let q := wingsOfLight;
    [see (s [q] [] []) (a ++ w 0 0), see (s [q] [] []) (a ++ w 1 0), see m (a ++ w 1 0), see m (a ++ w 0 0),
      see (s [e] [y] []) (a ++ [.choose (some (.altAt 0 (.gy 0 false)))]),
      see (s [e, y] [] []) (a ++ [.choose (some (.altAt 0 (.hand 0 false)))]), see (s [e, y] [] []) (a ++ w 1 2),
      see (s [monsterReborn] [hyo] [o]) (i ++ w 1 3 ++ [.activate 0 (some (.grave .mine 0))]),
      see (s [monsterReborn] [hyo] [o]) (i ++ w 1 3 ++ [.activate 0 (some (.grave .mine 1))] ++ p),
      see (s [] [] [o]) (i ++ w 0 3), see (s [r] [fossilFusion] []) (a ++ c 4), see (s [r] [hyo] []) (a ++ c 4),
      see (s [r] [fossilFusion] []) (a ++ c 1),
      see (s [g] [] []) (u ++ w 1 5 ++ [.pass] ++ p),
      see (s [g, monsterReborn] [hyo] []) (u ++ w 0 5 ++ [.activate 0 (some (.grave .mine 0))]),
      see (s [g] [] [x]) ([.activateSet 1 (some (.monster .opp 0)) [0]] ++ p ++ [.trigger 0 none] ++ p ++ c 6)] =
    [some ([[], ["巨斧袭击者"], ["光翼之龙"], [], ["霸王门 零"], [], ["冰", "咒眼之眷属 巴西利乌斯", "六花精 仙客来", "岩窟魔人", "G石人·卵石斗牛犬",
      "G石人·岩锤手", "昼夜的大火灾"], []], [[8000, 8000], [], [1700]]), none, some ([["霸王龙 扎克", "霸王门 零"], ["巨斧袭击者"],
      ["光翼之龙"], [], [], [], ["冰", "咒眼之眷属 巴西利乌斯", "六花精 仙客来", "岩窟魔人", "G石人·卵石斗牛犬", "G石人·岩锤手", "昼夜的大火灾"], []],
      [[8000, 8000], [4000, 0], [1700]]), some ([["霸王龙 扎克"], ["巨斧袭击者"], ["光翼之龙"], [], ["霸王门 零"], [], ["冰",
      "咒眼之眷属 巴西利乌斯", "六花精 仙客来", "岩窟魔人", "G石人·卵石斗牛犬", "G石人·岩锤手", "昼夜的大火灾"], []], [[8000, 8000], [4000], [1700]]),
      some ([["咒眼之眷属 巴西利乌斯"], ["巨斧袭击者"], ["唤忌之咒眼"], [], [], [], ["霸王门 零", "冰", "咒眼之眷属 巴西利乌斯", "六花精 仙客来", "岩窟魔人",
      "G石人·卵石斗牛犬", "G石人·岩锤手", "昼夜的大火灾"], []], [[8000, 8000], [400], [1700]]), some ([["咒眼之眷属 巴西利乌斯"], ["巨斧袭击者"],
      ["唤忌之咒眼"], [], [], [], ["霸王门 零", "冰", "咒眼之眷属 巴西利乌斯", "六花精 仙客来", "岩窟魔人", "G石人·卵石斗牛犬", "G石人·岩锤手", "昼夜的大火灾"],
      []], [[8000, 8000], [400], [1700]]), none, none, some ([["六花的一瓣", "六花精 仙客来"], ["巨斧袭击者"], ["冰", "死者苏生"],
      [], [], [], ["霸王门 零", "冰", "咒眼之眷属 巴西利乌斯", "岩窟魔人", "G石人·卵石斗牛犬", "G石人·岩锤手", "昼夜的大火灾"], []], [[8000, 8000],
      [0, 1800], [1700]]), some ([["六花的一瓣"], ["巨斧袭击者"], [], [], ["六花精 仙客来"], [], ["霸王门 零", "冰", "咒眼之眷属 巴西利乌斯",
      "岩窟魔人", "G石人·卵石斗牛犬", "G石人·岩锤手", "昼夜的大火灾"], []], [[8000, 8000], [0], [1700]]), some ([[], ["巨斧袭击者"],
      ["化石融合", "岩窟魔人", "奇迹之穿孔"], [], ["霸王门 零"], [], ["冰", "咒眼之眷属 巴西利乌斯", "六花精 仙客来", "G石人·卵石斗牛犬", "G石人·岩锤手",
      "昼夜的大火灾"], []], [[8000, 8000], [], [1700]]), some ([[], ["巨斧袭击者"], ["冰", "岩窟魔人", "奇迹之穿孔"], [], [], [],
      ["霸王门 零", "冰", "咒眼之眷属 巴西利乌斯", "六花精 仙客来", "G石人·卵石斗牛犬", "G石人·岩锤手", "昼夜的大火灾"], []], [[8000, 8000], [],
      [1700]]), none, some ([["G石人·卵石斗牛犬", "G石人·卵石斗牛犬"], ["巨斧袭击者"], [], [], [], [], ["霸王门 零", "冰",
      "咒眼之眷属 巴西利乌斯", "六花精 仙客来", "岩窟魔人", "G石人·岩锤手", "昼夜的大火灾"], []], [[8000, 8000], [300, 300], [1700]]), none,
      some ([["巨斧袭击者"], [], ["G石人·卵石斗牛犬", "雷破"], ["巨斧袭击者"], ["G石人·岩锤手"], [], ["霸王门 零", "冰", "咒眼之眷属 巴西利乌斯",
      "六花精 仙客来", "岩窟魔人", "G石人·卵石斗牛犬", "昼夜的大火灾"], []], [[8000, 8000], [1700], []])] := by decide +kernel

/-- 恶魔根源：把手卡·场上 1 只其他的「恶魔」怪兽解放，从手卡特殊召唤；召唤·特殊召唤的场合，从手卡·卡组·墓地特殊召唤 1 只 6 星、攻击力正好是 2500 的恶魔族怪兽。告死圣徒 濡血蝠鬼：
自己场上每有 1 只「告死圣徒」怪兽，对方怪兽的攻击力·守备力下降 500；融合召唤的场合从卡组把 1 张「告死圣徒」或「罪宝」卡加入手卡；被破坏的场合把 1 张「罪宝」魔法卡加入手卡 -/
theorem puzzle840_last_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave, t.me.hand,
          t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := axeRaider.toMonster; let q := archfiendsOrigin;
    let k := summonedSkull; let n := polymerization;
    let i := jongleurGhoulIllusionist; let m := azaminaMuRcielago;
    let s := fun (h : List Card) (a o : List Monster) => State.setup
      { hand := h, monsters := a, extra := [m, m], spellTraps := [v, raigekiBreak.toSet],
        deck := [k, q, archfiendMirror, sinfulSpoilsOfSubversion, sinfulSpoilsSubdual] }
      { monsters := o, spellTraps := [v] };
    let r := fun j => [Action.rise false 0 none [j]] ++ p;
    let c := fun i => [Action.trigger 0 none] ++ p ++ [.choose (some (.deck i false))];
    let y := { m.toMonster with sp := some Birth.extra };
    let f := [Action.activate 0 none] ++ p ++ [.choose (some (.fusion 0 [0, 1] [] false .main))];
    [see (s [q, archfiendMirror] [] [x]) (r 2 ++ c 0), see (s [q] [k.toMonster] [x]) (r 0 ++ c 0),
      see (s [q, hyo] [] [x]) (r 2), see (s [q, archfiendMirror] [] [x]) (r 2 ++ c 2),
      see (s [q, archfiendMirror] [] [x]) (r 2 ++ c 1), see (s [] [y] [x]) [], see (s [] [y, y] [x]) [],
      see (s [n, i, mysticalElf] [] [x]) (f ++ c 3),
      see (s [n, i, mysticalElf] [] [x]) (f ++ c 0),
      see (s [ookazi] [y] [x]) ([.activateSet 1 (some (.monster .mine 0)) [0]] ++ p ++ c 3)] =
    [some ([["恶魔根源", "恶魔召唤"], ["巨斧袭击者"], ["恶魔之镜"], [], [], []], [[8000, 8000], [2500, 2500], [1700]]),
      some ([["恶魔根源", "恶魔召唤"], ["巨斧袭击者"], ["恶魔召唤"], [], [], []], [[8000, 8000], [2500, 2500], [1700]]), none,
      none, none, some ([["告死圣徒 濡血蝠鬼"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [2000], [1200]]),
      some ([["告死圣徒 濡血蝠鬼", "告死圣徒 濡血蝠鬼"], ["巨斧袭击者"], [], [], [], []], [[8000, 8000], [2000, 2000], [0]]),
      some ([["告死圣徒 濡血蝠鬼"], ["巨斧袭击者"], ["街头眼艺幻术师", "圣精灵", "融合"], [], ["叛逆之罪宝-蛇眼"], []], [[8000, 8000], [2000],
      [1200]]), none, some ([[], ["巨斧袭击者"], ["昼夜的大火灾", "告死圣徒 濡血蝠鬼", "雷破"], [], ["叛逆之罪宝-蛇眼"], []], [[8000, 8000],
      [], [1700]])] := by decide +kernel

end YuGiOh.Puzzles
