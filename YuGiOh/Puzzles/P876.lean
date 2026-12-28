import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 876～900

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 876：机甲忍者 水、骨猪一掷

自己手卡有 D.D.乌鸦（丢弃，把对方墓地 1 张卡除外）和给死者的供物（破坏场上 1 只表侧表示的怪兽），场上有宇宙女王（攻 2900）。对方场上有彩虹鱼（攻 1800），墓地有机甲忍者 水（对方怪兽直接攻击宣言时，
墓地有其他的「忍者」怪兽的场合，把墓地的这张卡除外，那次攻击无效）、忍者头领 半藏和骨猪一掷（战斗步骤，把墓地的这张卡除外，进行战斗的怪兽的攻击无效）。

除外骨猪一掷，宇宙女王先向彩虹鱼攻击，再用给死者的供物破坏彩虹鱼，重新选择成直接攻击。这不是新的攻击宣言，机甲忍者 水不能发动：2900。 -/

def puzzle876 (lp : Nat) : State :=
  State.setup
    { hand := [dDCrow, offeringsToTheDoomed], monsters := [cosmoQueen.toMonster] }
    { lp, monsters := [c7ColoredFish.toMonster], grave := [aquaArmorNinja, ninjaGrandmasterHanzo, baconSaver] }

theorem puzzle876_line :
    (puzzle876 2900).isLethal [.activate 0 (some (.grave .opp 2)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .activate 0 (some (.monster .opp 0)), .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle876_wins : (puzzle876 2900).Wins := by win_search

theorem puzzle876_lp2901 : ¬ (puzzle876 2901).Wins := by no_win_search

/-- 杀人皱鳃鲨：自己场上表侧表示的鱼族·海龙族·水族怪兽被选择作为攻击对象时，把墓地的这张卡除外，那次攻击无效，攻击怪兽的攻击力下降 500；其他种族的、里侧表示的不行，1 回合只能用 1 次 -/
theorem puzzle876_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.banished,
          t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let k := frillerRabca; let n := c7ColoredFish.toMonster; let y := battleOx.toMonster;
    let x := [Action.trigger 0 none [0]] ++ p;
    let s := fun (a e : List Monster) (g : List Card) => State.setup
      { monsters := a, spellTraps := [v] } { monsters := e, grave := g, spellTraps := [v] };
    let f := fun i j => [Action.attack i (some j)]; let a := axeRaider.toMonster;
    [see (s [a, y] [n] [k]) (b ++ f 0 0 ++ x), see (s [a, y] [n] [k, k]) (b ++ f 0 0 ++ x ++ f 1 0 ++ x),
      see (s [a, y] [n] [k]) (b ++ f 0 0 ++ x ++ f 0 0), see (s [a] [y] [k]) (b ++ f 0 0 ++ x),
      see (s [a] [c7ColoredFish.toMonster .faceDown] [k]) (b ++ f 0 0 ++ x),
      see (s [a] [y, n] [k]) (b ++ f 0 0 ++ x), see (s [a] [y, n] [k]) (b ++ f 0 1 ++ x)] =
    [some ([["巨斧袭击者", "牛头人"], ["彩虹鱼"], [], ["杀人皱鳃鲨"]], [[8000, 8000], [1200, 1700], [1800]]), none, none,
      none, none, none, some ([["巨斧袭击者"], ["牛头人", "彩虹鱼"], [], ["杀人皱鳃鲨"]], [[8000, 8000], [1200], [1700,
      1800]])] := by decide +kernel

/-- 机甲忍者 水：对方怪兽直接攻击宣言时，自己墓地有其他的「忍者」怪兽存在的场合（同名卡也可以），把墓地的这张卡除外，那次攻击无效；向怪兽攻击的时候不行。没有「1 回合 1 次」 -/
theorem puzzle876_ninja_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.banished,
          t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let k := aquaArmorNinja; let n := ninjaGrandmasterSasuke; let x := [Action.trigger 0 none [0]] ++ p;
    let f := [Action.attack 0 none]; let y := battleOx.toMonster;
    let s := fun (e : List Monster) (g : List Card) => State.setup
      { monsters := [axeRaider.toMonster, y], spellTraps := [v] } { monsters := e, grave := g, spellTraps := [v] };
    [see (s [] [k, n]) (b ++ f ++ x), see (s [] [k]) (b ++ f ++ x), see (s [] [k, hyo]) (b ++ f ++ x),
      see (s [] [k, k]) (b ++ f ++ x), see (s [] [k, k]) (b ++ f ++ x ++ [.attack 1 none] ++ x),
      see (s [] [k, k, n]) (b ++ f ++ x ++ [.attack 1 none] ++ x),
      see (s [celticGuardian.toMonster] [k, n]) (b ++ [.attack 0 (some 0)] ++ x)] =
    [some ([["巨斧袭击者", "牛头人"], [], [], ["机甲忍者 水"]], [[8000, 8000], [1700, 1700], []]), none, none,
      some ([["巨斧袭击者", "牛头人"], [], [], ["机甲忍者 水"]], [[8000, 8000], [1700, 1700], []]), none, some ([["巨斧袭击者",
      "牛头人"], [], [], ["机甲忍者 水", "机甲忍者 水"]], [[8000, 8000], [1700, 1700], []]), none] := by decide +kernel

/-- 骨猪一掷：战斗步骤，把墓地的这张卡除外，进行战斗的怪兽的攻击无效，自己的攻击也可以；没有攻击的时候不行。整个决斗只能用 1 次，两张也只能用一次 -/
theorem puzzle876_bacon_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.banished,
          t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let k := baconSaver; let y := battleOx.toMonster; let f := fun i => [Action.attack i (some 0)];
    let x := [Action.pass, .activateGrave 0 none] ++ p; let z := [Action.activateGrave 0 none] ++ p;
    let s := fun (h g : List Card) => State.setup
      { grave := h, monsters := [axeRaider.toMonster, y], spellTraps := [v] }
        { monsters := [celticGuardian.toMonster], grave := g, spellTraps := [v] };
    [see (s [] [k]) (b ++ f 0 ++ x), see (s [] [k]) (b ++ f 0 ++ x ++ f 0),
      see (s [] [k, k]) (b ++ f 0 ++ x ++ f 1 ++ x), see (s [k] []) (b ++ f 0 ++ z), see (s [k] []) z,
      see (s [k] []) (b ++ z)] =
    [some ([["巨斧袭击者", "牛头人"], ["精灵剑士"], [], ["骨猪一掷"]], [[8000, 8000], [1700, 1700], [1400]]), none, none,
      some ([["巨斧袭击者", "牛头人"], ["精灵剑士"], ["骨猪一掷"], []], [[8000, 8000], [1700, 1700], [1400]]), none,
      none] := by decide +kernel

/-! ## 残局 877：机巧蛤蟆 四六二四、无限起动 挖沟机

自己手卡有无限起动 挖沟机（攻 500，5 星；把自己场上 1 只机械族·地属性怪兽解放，从手卡守备表示特殊召唤），场上有机巧忍者 九一九（攻 1700；战斗破坏对方怪兽送去墓地时，
自己墓地 1 只 4 星以下的「机巧」怪兽守备表示特殊召唤）和机巧蛤蟆 四六二四（攻 200；把墓地的这张卡除外，改变自己场上 1 只「机巧」怪兽的表示形式，战斗阶段也可以发动），墓地有机巧无双 八一八（攻 2100）。
对方场上有精灵剑士（攻 1400）。

挖沟机用自己的效果出场是守备表示，所以解放机巧蛤蟆上级召唤；机巧蛤蟆再从墓地把机巧无双变成攻击表示：300 + 500 + 2100。 -/

def puzzle877 (lp : Nat) : State :=
  State.setup
    { hand := [infinitrackTrencher],
      monsters := [karakuriNinjaMdl919Kuick.toMonster, karakuriGamaMdl4624Shirokunishi.toMonster],
      grave := [karakuriMusoMdl818Haipa] }
    { lp, monsters := [celticGuardian.toMonster] }

theorem puzzle877_line :
    (puzzle877 2900).isLethal [.summon 0 [1], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .activateGrave 0 (some (.monster .mine 2)) [], .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle877_wins : (puzzle877 2900).Wins := by win_search

theorem puzzle877_lp2901 : ¬ (puzzle877 2901).Wins := by no_win_search

/-- 无限起动 挖沟机：把墓地的这张卡除外，自己墓地 1 只其他的 5 星以下的「无限起动」怪兽守备表示特殊召唤；把自己场上 1 只机械族·地属性怪兽解放，从手卡守备表示特殊召唤，里侧表示的也可以解放。
两个效果 1 回合各能用 1 次 -/
theorem puzzle877_trencher_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let k := infinitrackTrencher; let n := infinitrackDragShovel; let y := axeRaider.toMonster;
    let u := fun i => [Action.activateGrave 0 (g i)] ++ p; let r := [Action.rise false 0 none [0]] ++ p;
    let s := fun (h l : List Card) (a : List Monster) => State.setup
      { hand := h, grave := l, monsters := a, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
    [see (s [] [k, n, hyo, k] []) (u 0), see (s [] [k, n, hyo, k] []) (u 1), see (s [] [k, n, hyo, k] []) (u 2),
      see (s [] [k, k, n, n] []) (u 1 ++ u 0),
      see (s [k] [] [n.toMonster]) r, see (s [k] [] [infinitrackDragShovel.toMonster .faceDown]) r,
      see (s [k] [] [battleFootballer.toMonster]) r, see (s [k] [] [y]) r] =
    [some ([["无限起动 龙铲式挖掘机"], ["巨斧袭击者"], ["冰", "无限起动 挖沟机"], [], [], []], [[8000, 8000], [1500], [1700], [0]]),
      none, none, none, some ([["无限起动 挖沟机"], ["巨斧袭击者"], ["无限起动 龙铲式挖掘机"], [], [], []], [[8000, 8000], [500],
      [1700], [0]]), some ([["无限起动 挖沟机"], ["巨斧袭击者"], ["无限起动 龙铲式挖掘机"], [], [], []], [[8000, 8000], [500], [1700],
      [0]]), none, none] := by decide +kernel

/-- 机巧蛤蟆 四六二四：把墓地的这张卡除外，改变自己场上 1 只表侧表示的「机巧」怪兽的表示形式，对方回合也可以，1 回合只能用 1 次；被选择作为攻击对象的场合，改变自己的表示形式；可以攻击的话必须攻击 -/
theorem puzzle877_gama_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0,
          t.opp.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let k := karakuriGamaMdl4624Shirokunishi; let n := karakuriMerchantMdl177Inashichi.toMonster;
    let y := axeRaider.toMonster;
    let u := fun i => [Action.activateGrave 0 (some (.monster .mine i))] ++ p;
    let w := fun i => [Action.attack 0 (some i), .pass, .activateGrave 0 (some (.monster .opp i))] ++ p;
    let s := fun (g l : List Card) (a e : List Monster) => State.setup
      { grave := g, monsters := a, spellTraps := [v] } { grave := l, monsters := e, spellTraps := [v] };
    [see (s [k, k] [] [n, y] [y]) (u 0), see (s [k, k] [] [n, y] [y]) (u 0 ++ u 0), see (s [k] [] [n, y] [y]) (u 1),
      see (s [k] [] [karakuriMerchantMdl177Inashichi.toMonster .faceDown] [y]) (u 0),
      see (s [k] [] [karakuriMerchantMdl177Inashichi.toMonster .defense] [y]) (u 0),
      see (s [] [k] [y] [karakuriShogunMdl00Burei.toMonster]) (b ++ w 0),
      see (s [] [] [y] [k.toMonster]) (b ++ [.attack 0 (some 0), .trigger 0 none] ++ p),
      see (s [] [] [k.toMonster] []) (b ++ [.toMain2]), see (s [] [] [n] []) (b ++ [.toMain2])] =
    [some ([["机巧商人 一七七", "巨斧袭击者"], ["巨斧袭击者"], ["机巧蛤蟆 四六二四"], []], [[8000, 8000], [500, 1700], [1700],
      [0, 1], [1]]), none, none, none, some ([["机巧商人 一七七"], ["巨斧袭击者"], [], []], [[8000, 8000], [500],
      [1700], [1], [1]]), some ([["巨斧袭击者"], ["机巧将军 无零"], [], []], [[8000, 8000], [1700], [2600], [1],
      [0]]), some ([["巨斧袭击者"], ["机巧蛤蟆 四六二四"], [], []], [[8000, 8000], [1700], [200], [1], [0]]), none,
      none] := by decide +kernel

/-- 蔷薇占术师：把墓地的这张卡除外，自己墓地 1 只植物族怪兽加入手卡，那只怪兽原本是 7 星以上的话，可以再把卡组 1 只植物族怪兽送去墓地，不送也可以；把自己解放，抽 1 张卡。两个效果合起来 1 回合只能用 1 次 -/
theorem puzzle877_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
let g := fun (i : Nat) => some (Target.grave .mine i);
    let k := roseShaman; let n := queenAngelOfRoses; let u := fun i => [Action.activateGrave 0 (g i)] ++ p;
    let i := [Action.ignite 0 [0] none] ++ p;
    let s := fun (l : List Card) (a : List Monster) => State.setup
      { grave := l, monsters := a, deck := [hyo, darkPlant, manEater], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] }; let m := k.toMonster;
    [see (s [k, n, mandragon, hyo] []) (u 0 ++ c 1), see (s [k, n, mandragon, hyo] []) (u 0 ++ [.choose none]),
      see (s [k, n, mandragon, hyo] []) (u 0 ++ c 0), see (s [k, n, mandragon, hyo] []) (u 1),
      see (s [k, n, mandragon, hyo] []) (u 2),
      see (s [mandragon] [m]) i, see (s [k, mandragon] [m]) (i ++ u 0), see (s [k, mandragon] [m]) (u 0 ++ i),
      see (s [k, k, mandragon, mandragon] []) (u 1 ++ u 0)] =
    [some ([[], ["巨斧袭击者"], ["曼陀林草龙", "冰", "暗黑植物"], [], ["凛天使 蔷薇之女王"], []], [[8000, 8000], [], [1700]]),
      some ([[], ["巨斧袭击者"], ["曼陀林草龙", "冰"], [], ["凛天使 蔷薇之女王"], []], [[8000, 8000], [], [1700]]), none,
      some ([[], ["巨斧袭击者"], ["凛天使 蔷薇之女王", "冰"], [], ["曼陀林草龙"], []], [[8000, 8000], [], [1700]]), none,
      some ([[], ["巨斧袭击者"], ["曼陀林草龙", "蔷薇占术师"], [], ["冰"], []], [[8000, 8000], [], [1700]]), none, none,
      none] := by decide +kernel

/-- 恐啡肽狂龙·镰刀龙（密码 92133240）的替身：恐啡肽狂龙领域的融合素材。

导入不了（从卡组把陷阱卡盖放），这里只写卡名和数值。 -/
def dinomorphiaTherizia : Card :=
  { name := "恐啡肽狂龙·镰刀龙",
    kind := .monster { level := 4, atk := 1500, dfn := 0, race := .dinosaur, attr := .dark },
    series := ["Dinomorphia"] }

/-- 恐啡肽狂龙·梁龙（密码 38628859）的替身：恐啡肽狂龙领域的融合素材。

导入不了（自己基本分 2000 以下时追加的伤害），这里只写卡名和数值。 -/
def dinomorphiaDiplos : Card :=
  { name := "恐啡肽狂龙·梁龙",
    kind := .monster { level := 4, atk := 1000, dfn := 0, race := .dinosaur, attr := .dark },
    series := ["Dinomorphia"] }

/-- 恐啡肽狂龙·乔斯坦伯格隐形翼龙（密码 74936480）的替身：恐啡肽狂龙领域融合召唤的怪兽。

导入不了（不用支付基本分的效果），这里只写卡名、数值和融合素材（写成两只替身卡）。 -/
def dinomorphiaStealthbergia : Card :=
  { name := "恐啡肽狂龙·乔斯坦伯格隐形翼龙",
    kind := .monster
      { level := 6, atk := 0, dfn := 2500, race := .dinosaur, attr := .dark,
        extra := some (.fusion [{ name := some "恐啡肽狂龙·镰刀龙" }, { name := some "恐啡肽狂龙·梁龙" }]) },
    series := ["Dinomorphia"] }

/-! ## 残局 878：恐啡肽狂龙领域

自己基本分 1700，场上有巨斧袭击者（攻 1700）和恶魔召唤（攻 2500），盖放着恐啡肽狂龙领域（支付一半基本分，用手卡·卡组·场上的怪兽融合召唤 1 只「恐啡肽狂龙」融合怪兽；自己基本分 2000 以下，对方把效果发动时，
把墓地的这张卡除外，这个回合自己受到的效果伤害变成 0），卡组有恐啡肽狂龙·镰刀龙和恐啡肽狂龙·梁龙，额外卡组有恐啡肽狂龙·乔斯坦伯格隐形翼龙（攻 0）。对方盖放着魔法筒（攻击无效，给与对方那只怪兽的攻击力的伤害）。

先发动领域，让它进墓地。恶魔召唤的攻击被魔法筒无效，伤害用领域挡住，巨斧袭击者接着攻击：1700。 -/

def puzzle878 (lp : Nat) : State :=
  State.setup
    { lp := 1700, monsters := [axeRaider.toMonster, summonedSkull.toMonster], spellTraps := [dinomorphiaDomain.toSet],
      deck := [dinomorphiaTherizia, dinomorphiaDiplos], extra := [dinomorphiaStealthbergia] }
    { lp, spellTraps := [magicCylinder.toSet] }

theorem puzzle878_line :
    (puzzle878 1700).isLethal [.activateSet 0 none [], .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main [4, 10])), .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle878_wins : (puzzle878 1700).Wins := by win_search

theorem puzzle878_lp1701 : ¬ (puzzle878 1701).Wins := by no_win_search

/-- 召唤风暴：支付 800 基本分，从手卡特殊召唤 1 只 6 星以下的风属性怪兽，付不起不行。把墓地的这张卡除外，从手卡特殊召唤 1 只 4 星以下的风属性怪兽，刚送去墓地的回合不行，1 回合只能用 1 次 -/
theorem puzzle878_storm_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let u := fun (i : Nat) => [Action.activateGrave i none] ++ p;
    let k := summonStorm; let n := crowGoblin; let w := harpieLady; let f := [Action.activate 0 none] ++ p;
    let i := fun i => [Action.choose (some (.hand i false))];
    let s := fun (lp : Nat) (h g : List Card) => State.setup
      { lp, hand := h, grave := g, spellTraps := [v] } { monsters := [axeRaider.toMonster], spellTraps := [v] };
    [see (s 1000 [k, n, w, hyo] []) (f ++ i 0), see (s 1000 [k, n, w, hyo] []) (f ++ i 2),
      see (s 700 [k, n, w, hyo] []) f, see (s 1000 [n, w, hyo] [k]) (u 0 ++ i 1),
      see (s 1000 [n, w, hyo] [k]) (u 0 ++ i 0), see (s 1000 [n] [k]) (u 0),
      see (s 1000 [k, n, w, hyo] []) (f ++ i 0 ++ u 0), see (s 1000 [w, w] [k, k]) (u 0 ++ i 0 ++ u 0)] =
    [some ([["乌鸦天狗"], ["巨斧袭击者"], ["召唤风暴"], [], ["鹰身女郎", "冰"], []], [[200, 8000], [1850], [1700]]), none, none,
      some ([["鹰身女郎"], ["巨斧袭击者"], [], [], ["乌鸦天狗", "冰"], []], [[1000, 8000], [1300], [1700]]), none, none, none,
      none] := by decide +kernel

/-- 恐啡肽狂龙领域：支付一半基本分，用手卡·卡组·场上的怪兽融合召唤「恐啡肽狂龙」融合怪兽，1 回合只能发动 1 张。自己基本分 2000 以下，对方把效果发动时，把墓地的这张卡除外，这个回合自己受到的对方的效果伤害都变成 0；
基本分 2001 不行，对方没有发动效果的时候也不行 -/
theorem puzzle878_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let k := dinomorphiaDomain; let m := dinomorphiaTherizia; let n := dinomorphiaDiplos;
    let e := dinomorphiaStealthbergia; let q := magicCylinder.toSet;
    let s := fun (lp : Nat) (h g : List Card) (t u : List SetCard) => State.setup
      { lp, hand := h, grave := g, monsters := [axeRaider.toMonster], deck := [hyo, n, m], extra := [e],
        spellTraps := t }
      { spellTraps := u };
    let f := [Action.activateSet 0 none] ++ p;
    let x := fun h d => [Action.choose (some (.fusion 0 h [] false .main d))];
    let w := [Action.attack 0 none, .pass, .activateSet 0 none]; let z := [Action.activateGrave 0 none] ++ p;
    [see (s 4000 [m] [] [k.toSet] [v]) (f ++ x [0] [10]), see (s 4000 [m] [] [k.toSet] [v]) (f ++ x [] [10, 16]),
      see (s 4000 [m] [] [k.toSet] [v]) (f ++ x [0] [16]), see (s 4001 [m] [] [k.toSet] [v]) (f ++ x [0] [10]),
      see (s 4000 [m] [] [k.toSet, k.toSet] [v]) (f ++ x [0] [10] ++ f),
      see (s 2000 [] [k] [v] [q]) (b ++ w ++ z), see (s 2000 [] [k] [v] [q]) (b ++ w ++ p),
      see (s 2001 [] [k] [v] [q]) (b ++ w ++ z), see (s 2000 [] [k] [v] [q]) (b ++ z),
      see (s 1000 [axeRaider] [k] [v] [q, q])
        ([.summon 0 []] ++ p ++ b ++ w ++ z ++ [.attack 1 none, .pass, .activateSet 0 none] ++ p),
      see (s 4000 [m] [] [k.toSet, v] [q]) (f ++ x [0] [10] ++ b ++ w ++ [.activateGrave 2 none] ++ p)] =
    [some ([["巨斧袭击者", "恐啡肽狂龙·乔斯坦伯格隐形翼龙"], [], ["恐啡肽狂龙·镰刀龙", "恐啡肽狂龙·梁龙", "恐啡肽狂龙领域"], [], [], []], [[2000, 8000],
      [1700, 0], []]), some ([["巨斧袭击者", "恐啡肽狂龙·乔斯坦伯格隐形翼龙"], [], ["恐啡肽狂龙·梁龙", "恐啡肽狂龙·镰刀龙", "恐啡肽狂龙领域"], [],
      ["恐啡肽狂龙·镰刀龙"], []], [[2000, 8000], [1700, 0], []]), none, some ([["巨斧袭击者", "恐啡肽狂龙·乔斯坦伯格隐形翼龙"], [],
      ["恐啡肽狂龙·镰刀龙", "恐啡肽狂龙·梁龙", "恐啡肽狂龙领域"], [], [], []], [[2001, 8000], [1700, 0], []]), none, some ([["巨斧袭击者"],
      [], [], ["魔法筒"], [], []], [[2000, 8000], [1700], []]), some ([["巨斧袭击者"], [], ["恐啡肽狂龙领域"], ["魔法筒"], [],
      []], [[300, 8000], [1700], []]), none, none, some ([["巨斧袭击者", "巨斧袭击者"], [], [], ["魔法筒", "魔法筒"], [], []],
      [[1000, 8000], [1700, 1700], []]), some ([["巨斧袭击者", "恐啡肽狂龙·乔斯坦伯格隐形翼龙"], [], ["恐啡肽狂龙·镰刀龙", "恐啡肽狂龙·梁龙"],
      ["魔法筒"], [], []], [[2000, 8000], [1700, 0], []])] := by decide +kernel

/-- 永火妄想、暗黑界的傀儡写着「1 回合只能发动 1 张」，限制的只是卡的发动：发动过一张以后，另一张不能发动，但是墓地里的效果还能用 -/
theorem puzzle878_act_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := infernityParanoia; let q := darkWorldPuppetry; let w := summonedSkull;
    let u := fun (i : Nat) t => [Action.activateGrave i (some t)] ++ p;
    let s := fun (h g b : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, banished := b, monsters := a,
        deck := [infernityKnight, infernityBeast], spellTraps := [v] }
      { monsters := [axeRaider.toMonster], spellTraps := [v] };
    let f := [Action.activate 0 none [0]] ++ p ++ [.choose (some (.deck 1 false))];
    let g := [Action.activate 0 (some (.graves [0] []))] ++ p ++ [.choose (some (.discard [0]))];
    let m := infernityKnight.toMonster;
    [see (s [k] [infernityBeast, k] [] [m]) (f ++ u 1 (.grave .mine 0)),
      see (s [k, k] [] [] [m, m]) (f ++ [.activate 0 none [1]]),
      see (s [k] [infernityBeast] [] [m]) (f ++ u 2 (.grave .mine 0)),
      see (s [q, w] [hyo, q] [w] []) (g ++ u 0 (.banished .mine 0)),
      see (s [q, w, q, w] [hyo, hyo] [w] []) (g ++ [.activate 0 (some (.graves [0] []))])] =
    [some ([["永火兽"], ["巨斧袭击者"], ["永火骑士", "永火妄想"], [], ["永火兽"], [], ["永火妄想"], []], [[8000, 8000], [1600],
      [1700]]), none, none, some ([[], ["巨斧袭击者"], ["暗黑界的傀儡", "恶魔召唤"], [], ["恶魔召唤"], [], ["冰", "暗黑界的傀儡"], []],
      [[8000, 8000], [], [1700]]), none] := by decide +kernel

/-! ## 残局 879：月光舞剑虎姬、突破技能

自己场上有狩魂魔人（攻 2200，融合怪兽）和双生精灵（攻 1900），墓地有月光舞剑虎姬（把墓地的这张卡除外，自己场上 1 只融合怪兽的攻击力上升 3000）和突破技能（自己回合把墓地的这张卡除外，
对方场上 1 只效果怪兽的效果无效）。对方场上有棉花糖（攻 300，不会被战斗破坏）。

两只都攻击棉花糖是 4900 + 1600 = 6500。棉花糖的效果无效以后，让双生精灵先把它破坏，狩魂魔人就能直接攻击：1600 + 5200。 -/

def puzzle879 (lp : Nat) : State :=
  State.setup
    { monsters := [special soulHunter.toMonster .extra, geminiElf.toMonster],
      grave := [lunalightSabreDancer, breakthroughSkill] }
    { lp, monsters := [marshmallon.toMonster] }

theorem puzzle879_line :
    (puzzle879 6800).isLethal [.activateGrave 0 (some (.monster .mine 0)) [], .pass, .pass,
      .activateGrave 0 (some (.monster .opp 0)) [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle879_wins : (puzzle879 6800).Wins := by win_search

theorem puzzle879_lp6801 : ¬ (puzzle879 6801).Wins := by no_win_search

/-- 突破技能：对方场上 1 只效果怪兽的效果这个回合无效，姆多拉不再因为墓地的天使族上升攻击力，通常怪兽不能选；自己回合把墓地的这张卡除外，也有同样的效果，刚送去墓地的回合不行，对方回合不行。没有「1 回合 1 次」 -/
theorem puzzle879_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let k := breakthroughSkill; let n := mudora.toMonster; let y := axeRaider.toMonster; let g := [keldo, keldo];
    let u := fun (i : Nat) => [Action.activateGrave 0 (some (.monster .opp i))] ++ p;
    let f := [Action.activateSet 0 (some (.monster .opp 0))] ++ p;
    let s := fun (l l2 : List Card) (t : List SetCard) (a : List Monster) => State.setup
      { grave := l, monsters := a, spellTraps := t } { grave := g ++ l2, monsters := [n, y, n], spellTraps := [v] };
    [see (s [] [] [k.toSet, v] [y]) f, see (s [] [] [k.toSet, v] [y]) (f ++ u 2), see (s [k] [] [v] [y]) (u 0),
      see (s [k] [] [v] [y]) (u 1), see (s [k, k] [] [v] [y]) (u 0 ++ u 2),
      see (s [] [k] [v] [n]) (b ++ [.attack 0 (some 1), .pass, .activateGrave 2 (some (.monster .mine 0))])] =
    [some ([["巨斧袭击者"], ["姆多拉", "巨斧袭击者", "姆多拉"], ["突破技能"], ["凯尔多", "凯尔多"]], [[8000, 8000], [1700], [1500, 1700,
      1900]]), none, some ([["巨斧袭击者"], ["姆多拉", "巨斧袭击者", "姆多拉"], [], ["凯尔多", "凯尔多"]], [[8000, 8000], [1700],
      [1500, 1700, 1900]]), none, some ([["巨斧袭击者"], ["姆多拉", "巨斧袭击者", "姆多拉"], [], ["凯尔多", "凯尔多"]], [[8000, 8000],
      [1700], [1500, 1700, 1500]]), none] := by decide +kernel

/-- 月光舞剑虎姬：把墓地的这张卡除外，自己场上 1 只融合怪兽的攻击力上升 3000，其他怪兽不行，刚送去墓地的回合不行，1 回合只能用 1 次。双方墓地、除外的每有 1 只兽战士族怪兽上升 200；不会成为对方的效果的对象；
素材是 3 只「月光」怪兽 -/
theorem puzzle879_sabre_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := lunalightSabreDancer; let l := { k with proper := true }; let n := lunalightBlueCat;
    let x := special barox.toMonster .extra; let y := axeRaider.toMonster;
    let u := fun (i : Nat) => [Action.activateGrave 0 (some (.monster .mine i))] ++ p;
    let s := fun (h g : List Card) (a : List Monster) (e : List Card) (t : List SetCard) => State.setup
      { hand := h, grave := g, monsters := a, extra := [k], spellTraps := [v] }
        { hand := [hyo], monsters := [y], grave := e, spellTraps := t };
    let f := [Action.activate 0 none] ++ p ++ [.choose (some (.fusion 0 [0, 1, 2] [] false .main))];
    let q := [raigekiBreak.toSet];
    let w := fun i => [Action.activate 0 none, .activateSet 0 (some (.monster .mine i)) [0]] ++ p;
    [see (s [] [l] [x, y] [] [v]) (u 0), see (s [] [l] [x, y] [] [v]) (u 1),
      see (s [] [l, l] [x, y] [] [v]) (u 0 ++ u 0),
      see (s [lunalightFusion, n, lunalightCrimsonFox, lunalightYellowMarten] [] [] [battleOx, hyo] [v]) (f),
      see (s [polymerization, n, n, axeRaider] [] [] [] [v]) f,
      see (s [hinotama] [] [special k.toMonster .extra, y] [] q) (w 0),
      see (s [hinotama] [] [special k.toMonster .extra, y] [] q) (w 1),
      see (s [offeringsToTheDoomed] [] [special k.toMonster .extra, x] [] [v])
        ([.activate 0 (some (.monster .mine 0))] ++ p ++ u 0)] =
    [some ([["巴洛克斯", "巨斧袭击者"], ["巨斧袭击者"], [], [], ["月光舞剑虎姬"], []], [[8000, 8000], [4380, 1700], [1700]]), none,
      none, some ([["月光舞剑虎姬"], ["巨斧袭击者"], ["月光苍猫", "月光红狐", "月光黄鼬", "月光融合"], ["牛头人", "冰"], [], []], [[8000,
      8000], [3800], [1700]]), none, none, some ([["月光舞剑虎姬"], ["巨斧袭击者"], ["巨斧袭击者", "火球"], ["冰", "雷破"], [], []],
      [[8000, 7500], [3000], [1700]]), none] := by decide +kernel

/-- 十二兽 鼠骑（密码 78872731）的替身：十二兽的方合把它从墓地洗回卡组。

导入不了（作为超量素材时给超量怪兽的效果），这里只写卡名和数值。 -/
def zoodiacRatpier : Card :=
  { name := "十二兽 鼠骑",
    kind := .monster { level := 4, atk := 0, dfn := 0, race := .beastWarrior, attr := .earth },
    series := ["Zoodiac"] }

/-- 十二兽 羊冲（密码 4145852）的替身：十二兽的方合把它从墓地洗回卡组。

导入不了（作为超量素材时给超量怪兽的效果），这里只写卡名和数值。 -/
def zoodiacRamram : Card :=
  { name := "十二兽 羊冲",
    kind := .monster { level := 4, atk := 400, dfn := 2000, race := .beastWarrior, attr := .earth },
    series := ["Zoodiac"] }

/-- 十二兽 鸡拳（密码 20155904）的替身：十二兽的方合把它从墓地洗回卡组。

导入不了（作为超量素材时给超量怪兽的效果），这里只写卡名和数值。 -/
def zoodiacKataroost : Card :=
  { name := "十二兽 鸡拳",
    kind := .monster { level := 4, atk := 800, dfn := 1200, race := .beastWarrior, attr := .earth },
    series := ["Zoodiac"] }

/-- 十二兽 马剑（密码 77150143）的替身：十二兽的方合把它从卡组变成超量素材。

导入不了（作为超量素材时给超量怪兽的效果），这里只写卡名和数值。 -/
def zoodiacThoroughblade : Card :=
  { name := "十二兽 马剑",
    kind := .monster { level := 4, atk := 1600, dfn := 0, race := .beastWarrior, attr := .earth },
    series := ["Zoodiac"] }

/-! ## 残局 880：召唤风暴、扑天之叛逆

自己手卡有蓝宝石龙（攻 1900，4 星风属性）、鹰身女郎（攻 1300，4 星风属性）和来自异次元的侵略者（恶魔族），墓地有召唤风暴（把墓地的这张卡除外，从手卡特殊召唤 1 只 4 星以下的风属性怪兽）、扑天之叛逆
（自己墓地的恶魔族·天使族怪兽作为融合素材回到卡组，融合召唤 1 只恶魔族·天使族怪兽；在墓地的时候，把手卡·场上 1 只恶魔族·天使族怪兽送去墓地，加入手卡）和神灯魔人（恶魔族），额外卡组有狩魂魔人（攻 2200，
素材是神灯魔人和来自异次元的侵略者）。对方场上有巨斧袭击者（攻 1700）。

来自异次元的侵略者先当代价，再当素材：200 + 2200 + 1300。 -/

def puzzle880 (lp : Nat) : State :=
  State.setup
    { hand := [lusterDragon, harpieLady, invaderFromAnotherDimension],
      grave := [summonStorm, mutinyInTheSky, lordOfTheLamp], extra := [soulHunter] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle880_line :
    (puzzle880 3700).isLethal [.activateGrave 0 none [], .pass, .pass, .choose (some (.hand 0 false)),
      .activateGrave 0 none [6], .pass, .pass, .activate 1 none, .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main [1, 7])), .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle880_wins : (puzzle880 3700).Wins := by win_search

theorem puzzle880_lp3701 : ¬ (puzzle880 3701).Wins := by no_win_search

/-- 星杯的妖精 莉丝：召唤·特殊召唤的场合，从卡组把 1 只「星杯」怪兽加入手卡；在墓地的时候，把手卡·场上 1 只怪兽送去墓地，加入手卡，里侧表示的也可以，魔法·陷阱卡不行。用三眼怪当代价的话，三眼怪的效果在那之后发动。
两个效果 1 回合各能用 1 次 -/
theorem puzzle880_lee_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := leeTheWorldChaliceFairy; let n := chosenByTheWorldChalice;
    let u := fun (i : Nat) => [Action.activateGrave 0 none [i]] ++ p; let y := axeRaider.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [hyo, n], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] };
    let f := [Action.summon 0 [], .trigger 0 none] ++ p; let q := offeringsToTheDoomed;
    [see (s [k] [] []) (f ++ c 1), see (s [k] [] []) (f ++ c 0), see (s [hyo, q] [k] []) (u 2),
      see (s [hyo, q] [k] []) (u 6), see (s [] [k] [y]) (u 0), see (s [] [k] [axeRaider.toMonster .faceDown]) (u 0),
      see (s [hyo, hyo] [k, k] []) (u 2 ++ u 2), see (s [hyo] [k] []) (u 2 ++ f ++ c 1),
      see (s [] [k] [sangan.toMonster]) (u 0 ++ [.trigger 0 none] ++ p ++ c 0),
      see (s [] [k] [sangan.toMonster]) (u 0 ++ [.trigger 0 none] ++ p ++ c 1)] =
    [some ([["星杯的妖精 莉丝"], ["巨斧袭击者"], [], [], ["被星杯所选中者"], []], [[8000, 8000], [100], [1700]]), none, some ([[],
      ["巨斧袭击者"], ["冰"], [], ["给死者的供物", "星杯的妖精 莉丝"], []], [[8000, 8000], [], [1700]]), none, some ([[],
      ["巨斧袭击者"], ["巨斧袭击者"], [], ["星杯的妖精 莉丝"], []], [[8000, 8000], [], [1700]]), some ([[], ["巨斧袭击者"], ["巨斧袭击者"],
      [], ["星杯的妖精 莉丝"], []], [[8000, 8000], [], [1700]]), none, some ([["星杯的妖精 莉丝"], ["巨斧袭击者"], ["冰"], [],
      ["被星杯所选中者"], []], [[8000, 8000], [100], [1700]]), some ([[], ["巨斧袭击者"], ["三眼怪"], [], ["星杯的妖精 莉丝", "冰"],
      []], [[8000, 8000], [], [1700]]), none] := by decide +kernel

/-- 扑天之叛逆：自己墓地的恶魔族·天使族怪兽作为融合素材回到卡组，融合召唤 1 只恶魔族·天使族怪兽，手卡的怪兽不能当素材；在墓地的时候，把手卡·场上 1 只恶魔族·天使族怪兽送去墓地，加入手卡，里侧表示的、其他种族的不行。
两个效果 1 回合各能用 1 次 -/
theorem puzzle880_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := mutinyInTheSky; let x := lordOfTheLamp; let n := invaderFromAnotherDimension;
    let y := axeRaider.toMonster; let u := fun (i : Nat) => [Action.activateGrave 0 none [i]] ++ p;
    let f := [Action.activate 0 none] ++ p;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, extra := [soulHunter], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] };
        let w := fun l => [Action.choose (some (.fusion 0 [] [] false .main l))];
    [see (s [k] [x, n] []) (f ++ w [1, 7]), see (s [k, x] [n] []) f, see (s [mudora, hyo] [k] []) (u 2),
      see (s [mudora, hyo] [k] []) (u 6), see (s [] [k] [mudora.toMonster]) (u 0),
      see (s [] [k] [mudora.toMonster .faceDown]) (u 0), see (s [mudora, mudora] [k, k] []) (u 2 ++ u 2),
      see (s [k, x] [x, n] []) (f ++ w [1, 7] ++ u 2), see (s [x] [k, n] []) (u 2 ++ f ++ w [1, 7])] =
    [some ([["狩魂魔人"], ["巨斧袭击者"], ["扑天之叛逆"], [], [], [], ["来自异次元的侵略者", "神灯魔人"], []], [[8000, 8000], [2200],
      [1700]]), none, some ([[], ["巨斧袭击者"], ["姆多拉"], [], ["冰", "扑天之叛逆"], [], [], []], [[8000, 8000], [],
      [1700]]), none, some ([[], ["巨斧袭击者"], ["姆多拉"], [], ["扑天之叛逆"], [], [], []], [[8000, 8000], [], [1700]]),
      none, none, some ([["狩魂魔人"], ["巨斧袭击者"], ["神灯魔人"], [], ["扑天之叛逆"], [], ["来自异次元的侵略者", "神灯魔人"], []], [[8000,
      8000], [2200], [1700]]), some ([["狩魂魔人"], ["巨斧袭击者"], ["扑天之叛逆"], [], [], [], ["神灯魔人", "来自异次元的侵略者"], []],
      [[8000, 8000], [2200], [1700]])] := by decide +kernel

/-- 先史遗产 墨瓦腊地球仪：把自己解放，从卡组特殊召唤 1 只其他的「先史遗产」怪兽；在墓地的时候，把自己墓地 1 张其他的「先史遗产」卡除外，加入手卡，刚送去墓地的回合不行。两个效果 1 回合各能用 1 次 -/
theorem puzzle880_globe_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := chronomalyMagellaGlobe; let n := chronomalyMayanMachine;
    let u := fun (i : Nat) => [Action.activateGrave 0 none [i]] ++ p; let i := [Action.ignite 0 [0] none] ++ p;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [k, hyo, n], spellTraps := [v] }
        { monsters := [axeRaider.toMonster], spellTraps := [v] };
    [see (s [] [] [k.toMonster]) (i ++ c 2), see (s [] [] [k.toMonster]) (i ++ c 0),
      see (s [] [] [k.toMonster]) (i ++ c 1), see (s [] [k, n, hyo, k] []) (u 0), see (s [] [k, n, hyo, k] []) (u 1),
      see (s [] [k, n, hyo, k] []) (u 2), see (s [] [n] [k.toMonster]) (i ++ c 2 ++ [.activateGrave 1 none [0]]),
      see (s [] [k, k, n, n] []) (u 1 ++ u 0)] =
    [some ([["先史遗产 玛雅机器"], ["巨斧袭击者"], ["先史遗产 墨瓦腊地球仪"], [], [], [], [], []], [[8000, 8000], [1500], [1700]]),
      none, none, some ([[], ["巨斧袭击者"], ["冰", "先史遗产 墨瓦腊地球仪"], [], ["先史遗产 墨瓦腊地球仪"], [], ["先史遗产 玛雅机器"], []],
      [[8000, 8000], [], [1700]]), none, none, none, none] := by decide +kernel

/-- 十二兽的方合：把卡组 1 只「十二兽」怪兽变成自己场上 1 只「十二兽」超量怪兽的素材。把墓地的这张卡除外，自己墓地 5 张名字不同的「十二兽」卡回到卡组，抽 1 张卡，名字有重复的、有其他卡的、不够 5 张的都不行，
刚送去墓地的回合不行 -/
theorem puzzle880_zoodiac_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.grave, t.opp.grave, t.me.hand, t.opp.hand, t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp, t.me.deck.length], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => m.xyzMats.length]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := zoodiacCombo; let a := zoodiacRatpier; let b := zoodiacRamram; let e := zoodiacKataroost;
    let x := { zoodiacBroadbull with proper := true }; let y := { zoodiacDrident with proper := true };
    let z := { special zoodiacBroadbull.toMonster .extra with xyzMats := [(axeRaider, false)] };
    let f := fun i => [Action.activateSet 0 (some (.monster .mine i))] ++ p;
    let u := fun l => [Action.activateGrave 0 (some (.graves l []))];
    let s := fun (g d : List Card) (t : List SetCard) => State.setup
      { grave := g, monsters := [z, battleOx.toMonster], deck := d, spellTraps := t }
        { hand := [dDCrow], monsters := [axeRaider.toMonster], spellTraps := [v] }; let q := [a, b, e, x, y];
        let w := [Action.activateGrave 5 (some (.graves [0, 1, 2, 3, 4] []))];
    [see (s [] [hyo, zoodiacThoroughblade] [k.toSet, v]) (f 0 ++ c 1),
      see (s [] [hyo, zoodiacThoroughblade] [k.toSet, v]) (f 0 ++ c 0),
      see (s [] [hyo, zoodiacThoroughblade] [k.toSet, v]) (f 1), see (s [] [hyo] [k.toSet, v]) (f 0),
      see (s ([k] ++ q) [hyo] [v]) (u [0, 1, 2, 3, 4] ++ p), see (s ([k] ++ q) [hyo] [v]) (u [0, 1, 2, 3]),
      see (s [k, a, a, b, e, x] [hyo] [v]) (u [0, 1, 2, 3, 4]), see (s ([k, hyo] ++ q) [hyo] [v]) (u [0, 1, 2, 3, 4]),
      see (s ([k] ++ q) [hyo] [v]) (u [0, 1, 2, 3, 4] ++ [.activate 0 (some (.grave .mine 0))] ++ p),
      see (s q [hyo, zoodiacThoroughblade] [k.toSet, v]) (f 0 ++ c 1 ++ w)] =
    [some ([["十二兽的方合"], [], [], ["D.D.乌鸦"], [], []], [[8000, 8000, 1], [1600, 1700], [1700], [2, 0]]), none,
      none, none, some ([[], [], ["冰"], ["D.D.乌鸦"], ["十二兽 牛犄", "十二兽 龙枪"], []], [[8000, 8000, 3], [0, 1700],
      [1700], [1, 0]]), none, none, none, some ([["十二兽 羊冲", "十二兽 鸡拳", "十二兽 牛犄", "十二兽 龙枪"], ["D.D.乌鸦"], [], [],
      [], []], [[8000, 8000, 1], [0, 1700], [1700], [1, 0]]), none] := by decide +kernel

/-! ## 残局 881：永火幻象、永火将军

自己手卡有永火幻象（攻 0；自己手卡 0 张的场合，把自己解放，自己墓地 2 只「永火」怪兽特殊召唤）和愚蠢的埋葬，卡组有永火将军（自己手卡 0 张的场合，把墓地的这张卡除外，
自己墓地 2 只 3 星以下的「永火」怪兽特殊召唤）和永火死灵师（攻 0），墓地有永火破坏王（攻 2300，6 星；自己手卡 0 张的场合，战斗破坏对方怪兽送去墓地时，给与 1600 伤害）、永火弓手（攻 2000，6 星）、
永火兽（攻 1600，3 星）和永火骑士（攻 1400，3 星）。对方场上有双生精灵（攻 1900）。

永火幻象不能从墓地特殊召唤，只能用一次。先让永火将军叫回两只 3 星的，两只 6 星的留给永火幻象：400 + 1600 + 2000 + 1600 + 1400。 -/

def puzzle881 (lp : Nat) : State :=
  State.setup
    { hand := [infernityMirage, foolishBurial], deck := [infernityGeneral, infernityNecromancer],
      grave := [infernityDestroyer, infernityArcher, infernityBeast, infernityKnight] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle881_line :
    (puzzle881 7000).isLethal [.activate 1 none, .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [],
      .pass, .pass, .activateGrave 4 (some (.graves [2, 3] [])) [], .pass, .pass,
      .ignite 0 [0] (some (.graves [0, 1] [])), .pass, .pass, .toBattle, .pass, .pass, .attack 2 (some 0),
      .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 3 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle881_wins : (puzzle881 7000).Wins := by win_search

theorem puzzle881_lp7001 : ¬ (puzzle881 7001).Wins := by no_win_search

/-- 永火将军：自己手卡 0 张的场合，把墓地的这张卡除外，自己墓地 2 只 3 星以下的「永火」怪兽特殊召唤，效果无效；只选 1 只、选 4 星的不行，刚送去墓地的回合也可以。空位不够 2 个的时候不能发动；
对方连锁把其中 1 只除外的话，剩下的 1 只仍然特殊召唤 -/
theorem puzzle881_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0,
          t.me.monsters.map fun m => if m.muted then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := fun (l m : List Nat) => some (Target.graves l m);
    let k := infernityGeneral; let a := infernityKnight; let e := infernityBeast; let y := axeRaider.toMonster;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [hyo, k], spellTraps := [v] }
        { hand := [dDCrow], monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.activateGrave 0 (x l [])];
    [see (s [] [k, a, e] []) (u [0, 1] ++ p), see (s [hyo] [k, a, e] []) (u [0, 1]), see (s [] [k, a, e] []) (u [0]),
      see (s [] [k, a, infernityGuardian] []) (u [0, 1]), see (s [] [k, a, e] [y, y, y]) (u [0, 1] ++ p),
      see (s [] [k, a, e] [y, y, y, y]) (u [0, 1]),
      see (s [foolishBurial] [a, e] [])
        ([.activate 0 none] ++ p ++ [.choose (some (.deck 1 false)), .activateGrave 2 (x [0, 1] [])] ++ p),
      see (s [] [k, a, e] []) (u [0, 1] ++ [.activate 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["永火骑士", "永火兽"], ["巨斧袭击者"], [], [], ["永火将军"], []], [[8000, 8000], [1400, 1600], [1700], [1, 1], [1,
      1]]), none, none, none, some ([["巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "永火骑士", "永火兽"], ["巨斧袭击者"], [], [], ["永火将军"],
      []], [[8000, 8000], [1700, 1700, 1700, 1400, 1600], [1700], [1, 1, 1, 1, 1], [0, 0, 0, 1, 1]]), none,
      some ([["永火骑士", "永火兽"], ["巨斧袭击者"], ["愚蠢的埋葬"], [], ["永火将军"], []], [[8000, 8000], [1400, 1600], [1700], [1,
      1], [1, 1]]), some ([["永火兽"], ["巨斧袭击者"], [], ["D.D.乌鸦"], ["永火将军", "永火骑士"], []], [[8000, 8000], [1600],
      [1700], [1], [1]])] := by decide +kernel

/-- 永火幻象：自己手卡 0 张的场合，把自己解放，自己墓地 2 只「永火」怪兽特殊召唤，效果不会无效。自己解放以后空出来的位置也算。这张卡不能从墓地特殊召唤，死者苏生不能以它为对象 -/
theorem puzzle881_mirage_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.muted then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := fun (l m : List Nat) => some (Target.graves l m);
    let k := infernityMirage; let a := infernityKnight; let e := infernityGuardian; let y := axeRaider.toMonster;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := [k.toMonster] ++ m, spellTraps := [v] }
        { monsters := [y], spellTraps := [v] };
    let w := fun l => [Action.ignite 0 [0] (x l [])];
    [see (s [] [a, e] []) (w [0, 1] ++ p), see (s [hyo] [a, e] []) (w [0, 1]), see (s [] [a, hyo] []) (w [0, 1]),
      see (s [] [a] []) (w [0, 1]), see (s [] [a, e] [y, y, y]) (w [0, 1] ++ p),
      see (s [] [a, e] [y, y, y, y]) (w [0, 1]),
      see (s [monsterReborn] [a, k] []) [.activate 0 (some (.grave .mine 1))],
      see (s [monsterReborn] [a, k] []) ([.activate 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["永火骑士", "永火守护者"], ["巨斧袭击者"], ["永火幻象"], []], [[8000, 8000], [1400, 1200], [1700], [0, 0]]), none,
      none, none, some ([["巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "永火骑士", "永火守护者"], ["巨斧袭击者"], ["永火幻象"], []], [[8000, 8000],
      [1700, 1700, 1700, 1400, 1200], [1700], [0, 0, 0, 0, 0]]), none, none, some ([["永火幻象", "永火骑士"], ["巨斧袭击者"],
      ["永火幻象", "死者苏生"], []], [[8000, 8000], [0, 1400], [1700], [0, 0]])] := by decide +kernel

/-! ## 残局 882：红莲升龙

自己手卡有暗黑共鸣者（攻 1300，3 星调整），场上有冰（3 星），墓地有红莲共鸣者（攻 600，2 星调整），额外卡组有红莲升龙（攻 2100，6 星；同调召唤时，自己墓地 1 只「共鸣者」怪兽特殊召唤，
这个回合自己从额外卡组只能特殊召唤龙族·暗属性同调怪兽）、红莲魔龙（攻 3000，8 星）和星尘龙（攻 2500，8 星风属性）。对方场上有钻石龙（攻 2100）。

叫回红莲共鸣者可以接着同调召唤红莲魔龙，但是只有 900。叫回刚当了素材的暗黑共鸣者，红莲升龙和钻石龙同归于尽：1300。 -/

def puzzle882 (lp : Nat) : State :=
  State.setup
    { hand := [darkResonator], monsters := [hyo.toMonster], grave := [redResonator],
      extra := [redRisingDragon, redDragonArchfiend, stardustDragon] }
    { lp, monsters := [hyozanryu.toMonster] }

theorem puzzle882_line :
    (puzzle882 1300).isLethal [.summon 0 [], .pass, .pass, .extraSummon 0 [0, 1] false,
      .trigger 0 (some (.grave .mine 2)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle882_wins : (puzzle882 1300).Wins := by win_search

theorem puzzle882_lp1301 : ¬ (puzzle882 1301).Wins := by no_win_search

/-- 红莲升龙：同调召唤时，自己墓地 1 只「共鸣者」怪兽特殊召唤，刚当了素材的也可以。发动了这个效果的回合，自己从额外卡组只能特殊召唤龙族·暗属性同调怪兽：红莲魔龙可以，星尘龙、宝石骑士·珍珠不行；没有发动就没有限制；
这个回合已经超量召唤过宝石骑士·珍珠的话不能发动 -/
theorem puzzle882_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let k := redRisingDragon; let d := darkResonator.toMonster; let n := hyo.toMonster; let y := axeRaider.toMonster;
    let r := redResonator; let o := redDragonArchfiend; let m := stardustDragon;
    let s := fun (g : List Card) (a : List Monster) => State.setup
      { grave := g, monsters := [d, n] ++ a, extra := [k, o, m, gemKnightPearl], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] };
    let q := [Action.extraSummon 0 [0, 1] false .main]; let t := fun i => [Action.trigger 0 (g i)];
    [see (s [r, hyo] []) (q ++ t 0 ++ p), see (s [r, hyo] []) (q ++ t 1),
      see (s [r, hyo] []) (q ++ t 0 ++ p ++ [.pass] ++ p ++ [.extraSummon 0 [0, 1] false .main] ++ p),
      see (s [r, hyo] []) (q ++ t 0 ++ p ++ [.pass] ++ p ++ [.extraSummon 1 [0, 1] false .main]),
      see (s [r, hyo] [y, y]) (q ++ t 0 ++ p ++ [.pass] ++ p ++ [.extraSummon 2 [0, 1] false .main]),
      see (s [r, hyo] [y, y]) (q ++ [.pass] ++ p ++ [.extraSummon 2 [0, 1] false .main] ++ p),
      see (s [r, hyo] [y, y]) ([.extraSummon 3 [2, 3] false .main] ++ p ++ q ++ t 0)] =
    [some ([["红莲升龙", "红莲共鸣者"], ["巨斧袭击者"], ["冰", "暗黑共鸣者", "冰"], [], ["红莲魔龙", "星尘龙", "宝石骑士·珍珠"], []], [[8000,
      8000], [2100, 600], [1700]]), none, some ([["红莲魔龙"], ["巨斧袭击者"], ["冰", "暗黑共鸣者", "冰", "红莲升龙", "红莲共鸣者"], [],
      ["星尘龙", "宝石骑士·珍珠"], []], [[8000, 8000], [3000], [1700]]), none, none, some ([["红莲升龙", "宝石骑士·珍珠"],
      ["巨斧袭击者"], ["红莲共鸣者", "冰", "暗黑共鸣者", "冰"], [], ["红莲魔龙", "星尘龙"], []], [[8000, 8000], [2100, 2600], [1700]]),
      none] := by decide +kernel

/-- 红莲升龙：自己主要阶段，把墓地的这张卡除外，自己墓地 2 只 1 星的「共鸣者」怪兽特殊召唤，2 星的不行，只选 1 只不行，空位不够 2 个不行，刚送去墓地的回合不行。对方连锁把其中 1 只除外的话，2 只都不能特殊召唤 -/
theorem puzzle882_grave_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := fun (l m : List Nat) => some (Target.graves l m);
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let k := redRisingDragon; let a := chainResonator; let e := barrierResonator; let r := redResonator;
    let y := axeRaider.toMonster;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, spellTraps := [v] }
        { hand := [dDCrow], monsters := [y], spellTraps := [v] };
    let u := fun i l => [Action.activateGrave i (x l [])];
    [see (s [] [k, a, e] []) (u 0 [0, 1] ++ p), see (s [] [k, a, e] []) (u 0 [0]),
      see (s [] [k, a, r] []) (u 0 [0, 1]), see (s [] [k, a, e] [y, y, y, y]) (u 0 [0, 1]),
      see (s [] [k, a, e] []) (u 0 [0, 1] ++ [.activate 0 (some (.grave .mine 0))] ++ p),
      see (s [offeringsToTheDoomed] [a, e] [k.toMonster .attack]) (o 0 ++ u 2 [0, 1]),
      see (s [offeringsToTheDoomed] [a, e, k] [y]) (o 0 ++ u 2 [0, 1] ++ p)] =
    [some ([["锁链共鸣者", "护罩共鸣者"], ["巨斧袭击者"], [], [], ["红莲升龙"], []], [[8000, 8000], [100, 300], [1700]]), none,
      none, none, some ([[], ["巨斧袭击者"], ["护罩共鸣者"], ["D.D.乌鸦"], ["红莲升龙", "锁链共鸣者"], []], [[8000, 8000], [],
      [1700]]), none, some ([["锁链共鸣者", "护罩共鸣者"], ["巨斧袭击者"], ["巨斧袭击者", "给死者的供物"], [], ["红莲升龙"], []], [[8000,
      8000], [100, 300], [1700]])] := by decide +kernel

/-- 真红莲地毯：场上有龙族同调怪兽存在的场合（对方的也可以），自己墓地最多 2 只「共鸣者」怪兽特殊召唤，选 1 只也可以；空位只有 1 个的时候只能选 1 只。对方连锁把其中 1 只除外的话，剩下的 1 只仍然特殊召唤 -/
theorem puzzle882_carpet_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := fun (l m : List Nat) => some (Target.graves l m);
    let k := redCarpet; let a := darkResonator; let e := redResonator; let y := axeRaider.toMonster;
    let m := special redDragonArchfiend.toMonster .extra; let n := special colossalFighter.toMonster .extra;
    let s := fun (g : List Card) (a e : List Monster) => State.setup
      { grave := g, monsters := a, spellTraps := [k.toSet, v] }
        { hand := [dDCrow], monsters := e, spellTraps := [v] };
    let u := fun l => [Action.activateSet 0 (x l [])];
    [see (s [a, e, hyo] [m] [y]) (u [0, 1] ++ p), see (s [a, e, hyo] [m] [y]) (u [1] ++ p),
      see (s [a, e, hyo] [m] [y]) (u [0, 2]), see (s [a, e, hyo] [y] [m]) (u [0, 1] ++ p),
      see (s [a, e, hyo] [n] [y]) (u [0, 1]),
      see (s [a, e, hyo] [m, y, y, y] [y]) (u [0, 1]), see (s [a, e, hyo] [m, y, y, y] [y]) (u [0] ++ p),
      see (s [a, e, hyo] [m] [y]) (u [0, 1] ++ [.activate 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["红莲魔龙", "暗黑共鸣者", "红莲共鸣者"], ["巨斧袭击者"], ["冰", "真红莲地毯"], [], [], []], [[8000, 8000], [3000, 1300,
      600], [1700]]), some ([["红莲魔龙", "红莲共鸣者"], ["巨斧袭击者"], ["暗黑共鸣者", "冰", "真红莲地毯"], [], [], []], [[8000, 8000],
      [3000, 600], [1700]]), none, some ([["巨斧袭击者", "暗黑共鸣者", "红莲共鸣者"], ["红莲魔龙"], ["冰", "真红莲地毯"], [], [], []],
      [[8000, 8000], [1700, 1300, 600], [3000]]), none, none, some ([["红莲魔龙", "巨斧袭击者", "巨斧袭击者", "巨斧袭击者",
      "暗黑共鸣者"], ["巨斧袭击者"], ["红莲共鸣者", "冰", "真红莲地毯"], [], [], []], [[8000, 8000], [3000, 1700, 1700, 1700, 1300],
      [1700]]), some ([["红莲魔龙", "红莲共鸣者"], ["巨斧袭击者"], ["冰", "真红莲地毯"], ["D.D.乌鸦"], ["暗黑共鸣者"], []], [[8000, 8000],
      [3000, 600], [1700]])] := by decide +kernel

/-- 星遗物-『星铠』（密码 83477829）的替身：星遗物的引导把它除外。

导入不了（反转召唤成功时从手卡特殊召唤），这里只写卡名和数值。 -/
def worldLegacyWorldArmor : Card :=
  { name := "星遗物-『星铠』",
    kind := .monster { level := 7, atk := 2500, dfn := 2500, race := .machine, attr := .dark },
    series := ["World Legacy"] }

/-! ## 残局 883：加特姆士的紧急指令

自己场上有双生精灵（攻 1900），盖放着加特姆士的紧急指令（场上有「X-剑士」怪兽存在的场合，双方墓地的「X-剑士」怪兽合计 2 只在自己场上特殊召唤），墓地有 XX-剑士 加德斯特莱克（攻 2100）和 X-剑士 珀修尔
（攻 100）。对方场上有 X-剑士 安娜佩瑞拉（攻 1800），墓地有 XX-剑士 波加特骑士（攻 1900）。

场上的「X-剑士」怪兽只有对方的安娜佩瑞拉，要在破坏它之前发动，对方墓地的波加特骑士也能选：100 + 2100 + 1900。 -/

def puzzle883 (lp : Nat) : State :=
  State.setup
    { monsters := [geminiElf.toMonster], spellTraps := [gottomsEmergencyCall.toSet],
      grave := [xXSaberGardestrike, xSaberPashuul] }
    { lp, monsters := [xSaberAnuPiranha.toMonster], grave := [xXSaberBoggartKnight] }

theorem puzzle883_line :
    (puzzle883 4100).isLethal [.activateSet 0 (some (.graves [0] [0])) [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle883_wins : (puzzle883 4100).Wins := by win_search

theorem puzzle883_lp4101 : ¬ (puzzle883 4101).Wins := by no_win_search

/-- 加特姆士的紧急指令：场上有「X-剑士」怪兽存在的场合（对方的也可以），双方墓地的「X-剑士」怪兽合计 2 只在自己场上特殊召唤；只选 1 只、选其他的怪兽、空位不够 2 个都不行。对方连锁把其中 1 只除外的话，
2 只都不能特殊召唤 -/
theorem puzzle883_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := fun (l m : List Nat) => some (Target.graves l m);
    let k := gottomsEmergencyCall; let a := xSaberAnuPiranha; let e := xXSaberBoggartKnight;
    let y := axeRaider.toMonster; let m := xSaberWayne.toMonster;
    let s := fun (g h : List Card) (a e : List Monster) => State.setup
      { grave := g, monsters := a, spellTraps := [k.toSet, v] }
        { hand := [dDCrow], grave := h, monsters := e, spellTraps := [v] };
    let u := fun l n => [Action.activateSet 0 (x l n)];
    [see (s [a, e] [] [m] [y]) (u [0, 1] [] ++ p), see (s [a, hyo] [hyo, e] [m] [y]) (u [0] [1] ++ p),
      see (s [hyo] [a, e] [y] [m]) (u [] [0, 1] ++ p), see (s [a, e] [] [y] [y]) (u [0, 1] []),
      see (s [a, e] [] [m] [y]) (u [0] []),
      see (s [a, hyo] [e] [m] [y]) (u [0, 1] []), see (s [a, e] [] [m, y, y, y] [y]) (u [0, 1] []),
      see (s [a, e] [a] [m] [y]) (u [0, 1] [] ++ [.activate 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["X-剑士 韦恩", "X-剑士 安娜佩瑞拉", "XX-剑士 波加特骑士"], ["巨斧袭击者"], ["加特姆士的紧急指令"], [], [], []], [[8000, 8000],
      [2100, 1800, 1900], [1700]]), some ([["X-剑士 韦恩", "X-剑士 安娜佩瑞拉", "XX-剑士 波加特骑士"], ["巨斧袭击者"], ["冰",
      "加特姆士的紧急指令"], ["冰"], [], []], [[8000, 8000], [2100, 1800, 1900], [1700]]), some ([["巨斧袭击者", "X-剑士 安娜佩瑞拉",
      "XX-剑士 波加特骑士"], ["X-剑士 韦恩"], ["冰", "加特姆士的紧急指令"], [], [], []], [[8000, 8000], [1700, 1800, 1900], [2100]]),
      none, none, none, none, some ([["X-剑士 韦恩"], ["巨斧袭击者"], ["XX-剑士 波加特骑士", "加特姆士的紧急指令"], ["X-剑士 安娜佩瑞拉",
      "D.D.乌鸦"], ["X-剑士 安娜佩瑞拉"], []], [[8000, 8000], [2100], [1700]])] := by decide +kernel

/-- 刚鬼再战：自己墓地 2 只等级不同的「刚鬼」怪兽守备表示特殊召唤，等级相同的 2 只不行，空位不够 2 个不行，1 回合只能发动 1 张。对方连锁把其中 1 只除外的话，剩下的 1 只仍然特殊召唤 -/
theorem puzzle883_gouki_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := fun (l m : List Nat) => some (Target.graves l m);
    let k := goukiReMatch; let a := goukiIronClaw; let e := goukiHeadbatt; let n := goukiSuprex;
    let m := goukiRiscorpio; let y := axeRaider.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, spellTraps := [v] }
        { hand := [dDCrow], monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.activate 0 (x l [])];
    [see (s [k] [a, e, n, m] []) (u [0, 2] ++ p), see (s [k] [a, e, n, m] []) (u [0, 1]),
      see (s [k] [a, e, n, m] []) (u [2, 3] ++ p), see (s [k] [a, hyo] []) (u [0, 1]),
      see (s [k] [a, e, n, m] [y, y, y, y]) (u [0, 2]),
      see (s [k, k] [a, e, n, m] []) (u [0, 2] ++ p ++ u [0, 1]),
      see (s [k] [a, e, n, m] []) (u [0, 2] ++ [.activate 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["刚鬼 铁爪手", "刚鬼 过肩摔霸王龙"], ["巨斧袭击者"], ["刚鬼 头锤蝙蝠", "刚鬼 闪光斧踢蝎", "刚鬼再战"], [], [], []], [[8000, 8000],
      [1000, 1800], [1700], [0, 0]]), none, some ([["刚鬼 过肩摔霸王龙", "刚鬼 闪光斧踢蝎"], ["巨斧袭击者"], ["刚鬼 铁爪手", "刚鬼 头锤蝙蝠",
      "刚鬼再战"], [], [], []], [[8000, 8000], [1800, 2300], [1700], [0, 0]]), none, none, none,
      some ([["刚鬼 过肩摔霸王龙"], ["巨斧袭击者"], ["刚鬼 头锤蝙蝠", "刚鬼 闪光斧踢蝎", "刚鬼再战"], ["D.D.乌鸦"], ["刚鬼 铁爪手"], []], [[8000,
      8000], [1800], [1700], [0]])] := by decide +kernel

/-- 三白骨区：自己墓地 3 只 2 星以下的通常怪兽特殊召唤；3 星的、效果怪兽都不行，不够 3 只不行，空位不够 3 个不行。对方连锁把其中 1 只除外的话，剩下的 2 只仍然特殊召唤 -/
theorem puzzle883_wight_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := fun (l m : List Nat) => some (Target.graves l m);
    let k := triWight; let a := skullServant; let n := petitDragon; let y := axeRaider.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, spellTraps := [v] }
        { hand := [dDCrow], monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.activate 0 (x l [])];
    [see (s [k] [a, n, a] []) (u [0, 1, 2] ++ p), see (s [k] [a, wattkid, a] []) (u [0, 1, 2]),
      see (s [k] [a, a] []) (u [0, 1]), see (s [k] [a, hyo, a] []) (u [0, 1, 2]),
      see (s [k] [a, kuriboh, a] []) (u [0, 1, 2]),
      see (s [k] [a, a, a] [y, y, y]) (u [0, 1, 2]), see (s [k] [a, a, a] [y, y]) (u [0, 1, 2] ++ p),
      see (s [k] [a, a, a] []) (u [0, 1, 2] ++ [.activate 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["白骨", "小龙", "白骨"], ["巨斧袭击者"], ["三白骨区"], [], [], []], [[8000, 8000], [300, 600, 300], [1700], [1, 1,
      1]]), none, none, none, none, none, some ([["巨斧袭击者", "巨斧袭击者", "白骨", "白骨", "白骨"], ["巨斧袭击者"], ["三白骨区"], [],
      [], []], [[8000, 8000], [1700, 1700, 300, 300, 300], [1700], [1, 1, 1, 1, 1]]), some ([["白骨", "白骨"],
      ["巨斧袭击者"], ["三白骨区"], ["D.D.乌鸦"], ["白骨"], []], [[8000, 8000], [300, 300], [1700], [1, 1]])] := by decide +kernel

/-- 尖嘴鸟：被战斗破坏送去墓地时，自己墓地 2 只 2 星的怪兽特殊召唤，效果无效；只选 1 只不行，等级不是 2 星的不行。尖嘴鸟自己空出来的位置也算，空位不够 2 个不行 -/
theorem puzzle883_bird_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.muted then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := fun (l m : List Nat) => some (Target.graves l m);
    let b := [Action.toBattle] ++ p;
    let k := speedBird; let a := skullServant; let e := goukiIronClaw; let n := manEater;
    let y := axeRaider.toMonster; let o := cosmoQueen.toMonster;
    let s := fun (g : List Card) (a : List Monster) => State.setup
      { grave := g, monsters := [k.toMonster] ++ a, spellTraps := [v] }
        { hand := [hyo], monsters := [o], spellTraps := [v] };
    let u := fun l => b ++ [.attack 0 (some 0)] ++ p ++ p ++ [.trigger 0 (x l [])];
    [see (s [e, n] []) (u [0, 1] ++ p), see (s [e, n] []) (u [0]), see (s [e, a] []) (u [0, 1]),
      see (s [e, n] [y, y, y]) (u [0, 1] ++ p), see (s [e, n] [y, y, y, y]) (u [0, 1])] =
    [some ([["刚鬼 铁爪手", "食人花"], ["宇宙女王"], ["尖嘴鸟"], []], [[6300, 8000], [1000, 800], [2900], [1, 1]]), none, none,
      some ([["巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "刚鬼 铁爪手", "食人花"], ["宇宙女王"], ["尖嘴鸟"], []], [[6300, 8000], [1700, 1700,
      1700, 1000, 800], [2900], [0, 0, 0, 1, 1]]), none] := by decide +kernel

/-- 星遗物的引导：把手卡·自己场上表侧表示的 1 只「星遗物」怪兽除外，自己墓地 2 只怪兽特殊召唤，那些怪兽这个回合不能攻击。场上的怪兽当代价的话，它空出来的位置也算；里侧表示的「星遗物」怪兽、其他的怪兽不能当代价 -/
theorem puzzle883_landmark_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := fun (l m : List Nat) => some (Target.graves l m);
    let k := worldLegacyLandmark; let n := worldLegacyWorldArmor; let a := axeRaider; let e := cosmoQueen;
    let y := axeRaider.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, spellTraps := [k.toSet, v] }
      { monsters := [y], spellTraps := [v] };
    let u := fun l d => [Action.activateSet 0 (x l []) [d]];
    [see (s [n] [a, e] []) (u [0, 1] 2 ++ p), see (s [hyo] [a, e] [n.toMonster]) (u [0, 1] 0 ++ p),
      see (s [n, hyo] [a, e] []) (u [0, 1] 6), see (s [n] [a, e] [n.toMonster .faceDown]) (u [0, 1] 0),
      see (s [n] [a, e] [y, y, y, y]) (u [0, 1] 2),
      see (s [hyo] [a, e] [n.toMonster, y, y, y]) (u [0, 1] 0 ++ p),
      see (s [n] [a, e] []) (u [0, 1] 2 ++ p ++ [Action.toBattle] ++ p ++ [.attack 0 none])] =
    [some ([["巨斧袭击者", "宇宙女王"], ["巨斧袭击者"], ["星遗物的引导"], [], ["星遗物-『星铠』"], []], [[8000, 8000], [1700, 2900],
      [1700]]), some ([["巨斧袭击者", "宇宙女王"], ["巨斧袭击者"], ["星遗物的引导"], [], ["星遗物-『星铠』"], []], [[8000, 8000],
      [1700, 2900], [1700]]), none, none, none, some ([["巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "宇宙女王"],
      ["巨斧袭击者"], ["星遗物的引导"], [], ["星遗物-『星铠』"], []], [[8000, 8000], [1700, 1700, 1700, 1700, 2900], [1700]]),
      none] := by decide +kernel

/-! ## 残局 884：科多莫小龙、祈愿龙

自己手卡有科多莫小龙（攻 100；被送去墓地的场合，从手卡特殊召唤 1 只龙族怪兽，这个回合自己不能进行战斗阶段）、祈愿龙（攻 700；把自己解放，特殊召唤 2 只龙衍生物）和蓝宝石龙（攻 1900，龙族），场上有加农炮兵
（攻 1400；把自己场上 1 只怪兽解放，给与对方 500 伤害）。对方场上有宇宙女王（攻 2900）。

打不过宇宙女王，就全部解放。科多莫小龙叫出祈愿龙，祈愿龙变成 2 只衍生物，加农炮兵最后解放自己：500 × 4。 -/

def puzzle884 (lp : Nat) : State :=
  State.setup
    { hand := [kidmodoDragon, wishDragon, lusterDragon], monsters := [cannonSoldier.toMonster] }
    { lp, monsters := [cosmoQueen.toMonster] }

theorem puzzle884_line :
    (puzzle884 2000).isLethal [.summon 0 [], .pass, .pass, .ignite 0 [1] none, .pass, .pass, .trigger 0 none,
      .pass, .pass, .choose (some (.hand 0 false)), .ignite 1 [1] none, .pass, .pass, .ignite 0 [1] none, .pass,
      .pass, .ignite 0 [1] none, .pass, .pass, .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

theorem puzzle884_wins : (puzzle884 2000).Wins := by win_search

theorem puzzle884_lp2001 : ¬ (puzzle884 2001).Wins := by no_win_search

/-- 科多莫小龙：被送去墓地的场合，从手卡特殊召唤 1 只龙族怪兽，1 回合只能用 1 次。发动的回合，自己不能特殊召唤龙族以外的怪兽，不能进行战斗阶段：已经特殊召唤过电子龙、已经进行过战斗阶段的话不能发动，
发动以后不能进入战斗阶段；不发动就没有限制 -/
theorem puzzle884_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let i := fun (j : Nat) => [Action.choose (some (.hand j false))]; let r := [Action.activate 0 none] ++ p;
    let k := kidmodoDragon; let y := axeRaider.toMonster; let n := lusterDragon; let o := foolishBurial;
    let t := [Action.trigger 0 none] ++ p;
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, deck := [hyo, k, k, petitDragon], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] }; let w := r ++ c 1 ++ t; let q := [Action.proc 0 false []];
    [see (s [o, n] []) (w ++ i 0), see (s [o, axeRaider] []) (r ++ c 1 ++ t), see (s [o, axeRaider, n] []) (w ++ i 0),
      see (s [o, n] []) (w ++ i 0 ++ [.toBattle]),
      see (s [o, n] []) (r ++ c 1 ++ [.pass] ++ p ++ [.toBattle] ++ p ++ [.toMain2]),
      see (s [cyberDragon, o, n] []) (q ++ r ++ c 1 ++ t),
      see (s [o, n, n, o] []) (w ++ i 0 ++ [.activate 1 none] ++ p ++ c 1 ++ t),
      see (s [n, o] []) ([.toBattle] ++ p ++ [.toMain2, .activate 1 none] ++ p ++ c 1 ++ t),
      see (s [o, n, monsterReborn] [axeRaider]) (w ++ i 0 ++ [.activate 0 (some (.grave .mine 0))]),
      see (s [o, n, monsterReborn] [axeRaider]) (w ++ i 0 ++ [.activate 0 (some (.grave .mine 1))] ++ p)] =
    [some ([["蓝宝石龙"], ["巨斧袭击者"], ["科多莫小龙", "愚蠢的埋葬"], []], [[8000, 8000], [1900], [1700]]), none, none, none,
      some ([[], ["巨斧袭击者"], ["科多莫小龙", "愚蠢的埋葬"], []], [[8000, 8000], [], [1700]]), none, none, none, none,
      some ([["蓝宝石龙", "科多莫小龙"], ["巨斧袭击者"], ["巨斧袭击者", "愚蠢的埋葬", "死者苏生"], []], [[8000, 8000], [1900, 100],
      [1700]])] := by decide +kernel

/-- 祈愿龙：把自己解放，特殊召唤 2 只龙衍生物（1 星，攻 0），自己空出来的位置也算，1 回合只能用 1 次。之后这个回合自己从额外卡组只能特殊召唤 5 星以上的龙族怪兽：东方龙可以，大地之骑士 盖亚骑士不行 -/
theorem puzzle884_wish_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := wishDragon; let y := axeRaider.toMonster; let o := rokketTracer.toMonster; let z := k.toMonster;
    let s := fun (a : List Monster) => State.setup
      { hand := [hyo], monsters := a, extra := [orientDragon, gaiaKnightTheForceOfEarth], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] }; let w := [Action.ignite 0 [0] none] ++ p;
    [see (s [z, y]) w, see (s [z, y, y, y]) w, see (s [z, y, y, y, y]) w, see (s [z, z]) (w ++ w),
      see (s [z, o]) (w ++ [.extraSummon 0 [0, 1, 2] false .main] ++ p),
      see (s [z, o]) (w ++ [.extraSummon 1 [0, 1, 2] false .main])] =
    [some ([["巨斧袭击者", "龙衍生物", "龙衍生物"], ["巨斧袭击者"], ["祈愿龙"], [], ["东方龙", "大地之骑士 盖亚骑士"], []], [[8000, 8000], [1700,
      0, 0], [1700], [1, 0, 0]]), some ([["巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "龙衍生物", "龙衍生物"], ["巨斧袭击者"], ["祈愿龙"], [],
      ["东方龙", "大地之骑士 盖亚骑士"], []], [[8000, 8000], [1700, 1700, 1700, 0, 0], [1700], [1, 1, 1, 0, 0]]), none,
      none, some ([["东方龙"], ["巨斧袭击者"], ["祈愿龙", "弹丸曳光龙"], [], ["大地之骑士 盖亚骑士"], []], [[8000, 8000], [2300], [1700],
      [1]]), none] := by decide +kernel

/-- 弹丸曳光龙：自己场上 1 张表侧表示的卡破坏，从卡组特殊召唤 1 只其他的「弹丸」怪兽，自己也可以选；对方的卡、里侧表示的卡不行，卡组没有其他的「弹丸」怪兽不行，1 回合只能用 1 次。怪兽区满了的时候，选自己的怪兽可以，
选魔法·陷阱卡不行。之后这个回合自己从额外卡组只能特殊召唤暗属性怪兽 -/
theorem puzzle884_tracer_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave,
          t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := rokketTracer; let m := k.toMonster; let y := axeRaider.toMonster;
    let u := { umi.toSet with faceUp := true }; let w := fun t => [Action.quick 0 (some t) []];
    let a := Target.monster .mine 0; let e := Target.monster .mine 1;
    let s := fun (a : List Monster) (d : List Card) => State.setup
      { hand := [hyo], monsters := a, deck := d, spellTraps := [u, v],
        extra := [allyOfJusticeCatastor, magicalAndroid] } { monsters := [y], spellTraps := [v] };
    let d := [rokketSynchron, k, hyo]; let f := Target.spellTrap .mine 0;
    [see (s [m, y] d) (w a ++ p ++ c 0), see (s [m, y] d) (w e ++ p ++ c 0), see (s [m, y] d) (w f ++ p ++ c 0),
      see (s [m, y] d) (w e ++ p ++ c 1), see (s [m, y] d) (w (.spellTrap .mine 1)),
      see (s [m, y] d) (w (.monster .opp 0)),
      see (s [m, y] [hyo, k]) (w e), see (s [m, y, y, y, y] d) (w f), see (s [m, y, y, y, y] d) (w e ++ p ++ c 0),
      see (s [m, m, y] d) (w (.monster .mine 2) ++ p ++ c 0 ++ [.quick 1 (some f) []]),
      see (s [m, y, y] d) (w e ++ p ++ c 0 ++ [.extraSummon 0 [1, 2] false .main] ++ p),
      see (s [m, y, y] d) (w e ++ p ++ c 0 ++ [.extraSummon 1 [1, 2] false .main])] =
    [some ([["巨斧袭击者", "弹丸同调士"], ["巨斧袭击者"], ["海", "强制脱出装置"], ["强制脱出装置"], ["弹丸曳光龙"], [], ["正义盟军 灾亡虫", "魔力人造人"],
      []], [[8000, 8000], [1700, 0], [1700]]), some ([["弹丸曳光龙", "弹丸同调士"], ["巨斧袭击者"], ["海", "强制脱出装置"],
      ["强制脱出装置"], ["巨斧袭击者"], [], ["正义盟军 灾亡虫", "魔力人造人"], []], [[8000, 8000], [1600, 0], [1700]]),
      some ([["弹丸曳光龙", "巨斧袭击者", "弹丸同调士"], ["巨斧袭击者"], ["强制脱出装置"], ["强制脱出装置"], ["海"], [], ["正义盟军 灾亡虫", "魔力人造人"],
      []], [[8000, 8000], [1600, 1700, 0], [1700]]), none, none, none, none, none, some ([["弹丸曳光龙", "巨斧袭击者",
      "巨斧袭击者", "巨斧袭击者", "弹丸同调士"], ["巨斧袭击者"], ["海", "强制脱出装置"], ["强制脱出装置"], ["巨斧袭击者"], [], ["正义盟军 灾亡虫", "魔力人造人"],
      []], [[8000, 8000], [1600, 1700, 1700, 1700, 0], [1700]]), none, some ([["弹丸曳光龙", "正义盟军 灾亡虫"], ["巨斧袭击者"],
      ["海", "强制脱出装置"], ["强制脱出装置"], ["巨斧袭击者", "巨斧袭击者", "弹丸同调士"], [], ["魔力人造人"], []], [[8000, 8000], [1600, 2000],
      [1700]]), none] := by decide +kernel

/-- 弹丸同调士：召唤时，自己墓地 1 只 5 星以上的龙族·暗属性怪兽守备表示特殊召唤，效果无效；4 星的、光属性的不行，特殊召唤的时候不能发动。之后这个回合自己从额外卡组只能特殊召唤暗属性怪兽：红莲魔龙可以，星尘龙不行 -/
theorem puzzle884_synchron_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0,
          t.me.monsters.map fun m => if m.muted then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let k := rokketSynchron; let y := axeRaider.toMonster; let a := redEyesBlackDragon;
    let t := fun i => [Action.trigger 0 (g i)]; let e := [redDragonArchfiend, stardustDragon];
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, extra := e, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
      let w := [Action.summon 0 []];
    [see (s [k] [a, blueEyesWhiteDragon, lusterDragon]) (w ++ t 0 ++ p),
      see (s [k] [a, blueEyesWhiteDragon, lusterDragon]) (w ++ t 1),
      see (s [k] [a, blueEyesWhiteDragon, lusterDragon]) (w ++ t 2),
      see (s [k] [a, hyo]) (w ++ t 0 ++ p ++ [.extraSummon 0 [0, 1] false .main] ++ p),
      see (s [k] [a, hyo]) (w ++ t 0 ++ p ++ [.extraSummon 1 [0, 1] false .main]),
      see (s [monsterReborn] [k, a]) ([.activate 0 (g 0)] ++ p ++ t 0)] =
    [some ([["弹丸同调士", "真红眼黑龙"], ["巨斧袭击者"], ["青眼白龙", "蓝宝石龙"], [], ["红莲魔龙", "星尘龙"], []], [[8000, 8000], [0, 2400],
      [1700], [1, 0], [0, 1]]), none, none, some ([["红莲魔龙"], ["巨斧袭击者"], ["冰", "弹丸同调士", "真红眼黑龙"], [], ["星尘龙"],
      []], [[8000, 8000], [3000], [1700], [1], [0]]), none, none] := by decide +kernel

/-- 龙辉巧-右枢α（密码 97148796）的替身：极超之龙辉巧从卡组选它。

导入不了（解放别的「龙辉巧」怪兽或者仪式怪兽把自己特殊召唤），这里只写卡名、数值，还有「不能通常召唤，
必须用「龙辉巧」卡的效果特殊召唤」。 -/
def drytronAlphaThuban : Card :=
  { name := "龙辉巧-右枢α",
    kind := .monster
      { level := 1, atk := 2000, dfn := 0, race := .machine, attr := .light, nomi := true, noSpecial := true,
        only := some "Drytron" },
    series := ["Drytron"] }

/-! ## 残局 885：燃烧拳击手 左右开弓拳手

自己手卡有燃烧拳击手 左右开弓拳手（攻 1500；召唤时，自己墓地 1 只「燃烧拳击手」怪兽特殊召唤，这个回合自己不能特殊召唤「燃烧拳击手」以外的怪兽）和死者苏生，墓地有恶魔召唤（攻 2500）、燃烧拳击手 假想敌拳手
（攻 1800）和燃烧拳击手 护头拳手（攻 1000）。对方场上有红色独眼巨人（攻 1800）。

用死者苏生叫回恶魔召唤的话，左右开弓拳手的效果就不能发动了，只有 700 + 1500 = 2200。两次都叫回「燃烧拳击手」怪兽，假想敌拳手和红色独眼巨人同归于尽：1500 + 1000。 -/

def puzzle885 (lp : Nat) : State :=
  State.setup
    { hand := [battlinBoxerSwitchitter, monsterReborn],
      grave := [summonedSkull, battlinBoxerShadow, battlinBoxerHeadgeared] }
    { lp, monsters := [opticlops.toMonster] }

theorem puzzle885_line :
    (puzzle885 2500).isLethal [.activate 1 (some (.grave .mine 1)), .pass, .pass, .summon 0 [],
      .trigger 0 (some (.grave .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle885_wins : (puzzle885 2500).Wins := by win_search

theorem puzzle885_lp2501 : ¬ (puzzle885 2501).Wins := by no_win_search

/-- 燃烧拳击手 左右开弓拳手：召唤时，自己墓地 1 只「燃烧拳击手」怪兽特殊召唤，特殊召唤的时候不能发动。发动的回合，自己只能特殊召唤「燃烧拳击手」怪兽：死者苏生只能选「燃烧拳击手」怪兽；已经特殊召唤过电子龙的话不能发动，
之前特殊召唤的是「燃烧拳击手」怪兽的话可以 -/
theorem puzzle885_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let k := battlinBoxerSwitchitter; let y := axeRaider.toMonster; let a := battlinBoxerHeadgeared;
    let t := fun i => [Action.trigger 0 (g i)]; let q := [Action.proc 0 false []];
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
      let w := [Action.summon 0 []]; let x := fun i => [Action.activate 0 (g i)];
    [see (s [k] [a, hyo]) (w ++ t 0 ++ p), see (s [k] [a, hyo]) (w ++ t 1),
      see (s [k, monsterReborn] [a, hyo, a]) (w ++ t 0 ++ p ++ x 0),
      see (s [k, monsterReborn] [a, hyo, a]) (w ++ t 0 ++ p ++ x 1 ++ p),
      see (s [cyberDragon, k] [a]) (q ++ w ++ t 0), see (s [monsterReborn, k] [a, a]) (x 0 ++ p ++ w ++ t 0 ++ p),
      see (s [monsterReborn, k] [a, k]) (x 1 ++ p ++ t 0)] =
    [some ([["燃烧拳击手 左右开弓拳手", "燃烧拳击手 护头拳手"], ["巨斧袭击者"], ["冰"], [], [], []], [[8000, 8000], [1500, 1000],
      [1700]]), none, none, some ([["燃烧拳击手 左右开弓拳手", "燃烧拳击手 护头拳手", "燃烧拳击手 护头拳手"], ["巨斧袭击者"], ["冰", "死者苏生"],
      [], [], []], [[8000, 8000], [1500, 1000, 1000], [1700]]), none, some ([["燃烧拳击手 护头拳手",
      "燃烧拳击手 左右开弓拳手", "燃烧拳击手 护头拳手"], ["巨斧袭击者"], ["死者苏生"], [], [], []], [[8000, 8000], [1000, 1500, 1000],
      [1700]]), none] := by decide +kernel

/-- 先史遗产 飞翼斯芬克斯像：召唤时，自己墓地 1 只 5 星的「先史遗产」怪兽特殊召唤。发动的回合，自己只能特殊召唤「先史遗产」怪兽：摩艾石像可以接着特殊召唤，不能用 2 只 5 星怪兽超量召唤其他的怪兽；
之前特殊召唤过其他的怪兽的话不能发动 -/
theorem puzzle885_sphinx_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let k := chronomalyWingedSphinx; let y := axeRaider.toMonster; let a := chronomalyTulaGuardian;
    let e := chronomalyMayanMachine; let t := fun i => [Action.trigger 0 (g i)];
    let s := fun (h g : List Card) (m : Card) => State.setup
      { hand := h, grave := g, monsters := [m.toMonster], extra := [adreusKeeperOfArmageddon],
        spellTraps := [v] }
        { monsters := [y], spellTraps := [v] }; let w := [Action.summon 0 [0]];
    [see (s [k] [a, e] hyo) (w ++ t 0 ++ p), see (s [k] [a, e] hyo) (w ++ t 1), see (s [k] [a, e] a) (w ++ t 2 ++ p),
      see (s [k] [a, e] hyo) (w ++ t 0 ++ p ++ [.extraSummon 0 [0, 1] false .main]),
      see (s [k, chronomalyMoai] [a, e] hyo) (w ++ t 0 ++ p ++ [.proc 0 true []]),
      see (s [monsterReborn, k] [e, a] hyo) ([.activate 0 (g 0)] ++ p ++ w ++ t 0 ++ p),
      see (s [monsterReborn, k] [hyo, a] hyo) ([.activate 0 (g 0)] ++ p ++ w ++ t 0)] =
    [some ([["先史遗产 飞翼斯芬克斯像", "先史遗产 图拉守护者"], ["巨斧袭击者"], ["先史遗产 玛雅机器", "冰"], []], [[8000, 8000], [1600, 1800],
      [1700], [1, 1]]), none, some ([["先史遗产 飞翼斯芬克斯像", "先史遗产 图拉守护者"], ["巨斧袭击者"], ["先史遗产 图拉守护者", "先史遗产 玛雅机器"],
      []], [[8000, 8000], [1600, 1800], [1700], [1, 1]]), none, some ([["先史遗产 飞翼斯芬克斯像", "先史遗产 图拉守护者",
      "先史遗产 摩艾石像"], ["巨斧袭击者"], ["先史遗产 玛雅机器", "冰"], []], [[8000, 8000], [1600, 1800, 1800], [1700], [1, 1, 0]]),
      some ([["先史遗产 玛雅机器", "先史遗产 飞翼斯芬克斯像", "先史遗产 图拉守护者"], ["巨斧袭击者"], ["死者苏生", "冰"], []], [[8000, 8000], [1500,
      1600, 1800], [1700], [1, 1, 1]]), none] := by decide +kernel

/-- 岩浆龙：特殊召唤时，自己墓地 1 只其他的幻龙族怪兽守备表示特殊召唤，效果无效；召唤的时候不能发动，1 回合只能用 1 次。发动的回合，自己只能特殊召唤幻龙族怪兽，之前特殊召唤过其他种族的怪兽也不行 -/
theorem puzzle885_magma_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0,
          t.me.monsters.map fun m => if m.muted then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let k := magmaDragon; let y := axeRaider.toMonster; let a := mysteryShellDragon;
    let t := fun i => [Action.trigger 0 (g i)]; let x := fun i => [Action.activate 0 (g i)]; let o := monsterReborn;
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
    [see (s [o] [k, a, hyo, k]) (x 0 ++ p ++ t 0 ++ p), see (s [o] [k, a, hyo, k]) (x 0 ++ p ++ t 1),
      see (s [o] [k, a, hyo, k]) (x 0 ++ p ++ t 2), see (s [k] [a]) ([.summon 0 []] ++ t 0),
      see (s [o, o] [k, a, hyo]) (x 0 ++ p ++ t 0 ++ p ++ x 0),
      see (s [o, o] [k, a, hyo]) (x 2 ++ p ++ x 0 ++ p ++ t 0),
      see (s [o, o] [k, k, a, a]) (x 0 ++ p ++ t 1 ++ p ++ x 0 ++ p ++ t 0)] =
    [some ([["岩浆龙", "幻壳龙"], ["巨斧袭击者"], ["冰", "岩浆龙", "死者苏生"], []], [[8000, 8000], [1600, 2000], [1700], [1, 0],
      [0, 1]]), none, none, none, none, none, none] := by decide +kernel

/-- 子狸 嘭嘭：召唤时，从卡组把 1 只其他的 2 星兽族怪兽里侧守备表示特殊召唤，特殊召唤的时候不能发动。发动的回合，自己只能特殊召唤兽族怪兽，之前特殊召唤过兽族怪兽的话可以，特殊召唤过其他种族的怪兽就不行 -/
theorem puzzle885_raccoon_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0,
          t.me.monsters.map fun m => if m.faceUp then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let k := babyRaccoonPonpoko; let y := axeRaider.toMonster; let a := testApe;
    let t := [Action.trigger 0 none] ++ p; let c := fun i => [Action.choose (some (.deck i true))];
    let x := fun i => [Action.activate 0 (g i)]; let o := monsterReborn;
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, deck := [a, k, hyo, griffore], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] }; let w := [Action.summon 0 []] ++ t;
    [see (s [k] []) (w ++ c 0), see (s [k] []) (w ++ c 1), see (s [k] []) (w ++ c 2), see (s [k] []) (w ++ c 3),
      see (s [k, o] [griffore, hyo]) (w ++ c 0 ++ x 0 ++ p), see (s [k, o] [griffore, hyo]) (w ++ c 0 ++ x 1),
      see (s [o, k] [griffore, hyo]) (x 0 ++ p ++ w ++ c 0), see (s [o, k] [griffore, hyo]) (x 1 ++ p ++ w),
      see (s [o] [k]) (x 0 ++ p ++ t)] =
    [some ([["子狸 嘭嘭", "奴隶猿"], ["巨斧袭击者"], [], []], [[8000, 8000], [800, 700], [1700], [1, 0], [1, 0]]), none,
      none, none, some ([["子狸 嘭嘭", "奴隶猿", "狮鹫兽卫"], ["巨斧袭击者"], ["冰", "死者苏生"], []], [[8000, 8000], [800, 700,
      1200], [1700], [1, 0, 1], [1, 0, 1]]), none, some ([["狮鹫兽卫", "子狸 嘭嘭", "奴隶猿"], ["巨斧袭击者"], ["冰", "死者苏生"],
      []], [[8000, 8000], [1200, 800, 700], [1700], [1, 1, 0], [1, 1, 0]]), none, none] := by decide +kernel

/-- 极超之龙辉巧：从卡组特殊召唤 1 只「龙辉巧」怪兽，1 回合只能发动 1 张。发动的回合，自己只能特殊召唤不能通常召唤的怪兽：之前、之后特殊召唤白龙之圣骑士都可以，之前特殊召唤过电子龙的话不能发动，之后不能特殊召唤冰。
「龙辉巧」怪兽必须用「龙辉巧」卡的效果特殊召唤，死者苏生不行 -/
theorem puzzle885_nova_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let r := [Action.activate 0 none] ++ p;
    let k := drytronNova; let y := axeRaider.toMonster; let a := drytronAlphaThuban;
    let n := { paladinOfWhiteDragon with proper := true }; let q := [Action.proc 0 false []];
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, deck := [a, hyo], spellTraps := [v] } { monsters := [y], spellTraps := [v] };
      let x := fun (i j : Nat) => [Action.activate i (some (.grave .mine j))];
    [see (s [k] []) (r ++ c 0), see (s [k] []) (r ++ c 1), see (s [cyberDragon, k] []) (q ++ [.activate 0 none]),
      see (s [k, k] []) (r ++ c 0 ++ [.activate 0 none]),
      see (s [monsterReborn, k] [n]) (x 0 0 ++ p ++ r ++ c 0),
      see (s [k, monsterReborn] [n]) (r ++ c 0 ++ x 0 0 ++ p), see (s [k, monsterReborn] [hyo]) (r ++ c 0 ++ x 0 0),
      see (s [monsterReborn, k] [a]) (x 0 0)] =
    [some ([["龙辉巧-右枢α"], ["巨斧袭击者"], ["极超之龙辉巧"], [], [], []], [[8000, 8000], [2000], [1700]]), none, none, none,
      some ([["白龙之圣骑士", "龙辉巧-右枢α"], ["巨斧袭击者"], ["死者苏生", "极超之龙辉巧"], [], [], []], [[8000, 8000], [1900, 2000],
      [1700]]), some ([["龙辉巧-右枢α", "白龙之圣骑士"], ["巨斧袭击者"], ["极超之龙辉巧", "死者苏生"], [], [], []], [[8000, 8000], [2000,
      1900], [1700]]), none, none] := by decide +kernel

/-- 连接暗黑界的结界通路：自己墓地 1 只「暗黑界」怪兽特殊召唤。发动的回合，自己不能用别的方法把怪兽召唤·反转召唤·特殊召唤，里侧守备表示盖放可以；这个回合召唤·特殊召唤过怪兽的话不能发动，第二张也不能发动 -/
theorem puzzle885_gateway_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let k := gatewayToDarkWorld; let y := axeRaider.toMonster; let a := zureKnightOfDarkWorld;
    let x := fun i => [Action.activate 0 (g i)]; let q := [Action.proc 0 false []];
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
    [see (s [k] [hyo, a]) (x 1 ++ p), see (s [k] [hyo, a]) (x 0),
      see (s [k, axeRaider] [a]) (x 0 ++ p ++ [.summon 0 []]), see (s [k, axeRaider] [a]) (x 0 ++ p ++ [.set 0 []]),
      see (s [axeRaider, k] [a]) ([.summon 0 []] ++ p ++ x 0),
      see (s [axeRaider, k] [a]) ([.set 0 []] ++ x 0 ++ p), see (s [cyberDragon, k] [a]) (q ++ x 0),
      see (s [k, k] [a, a]) (x 0 ++ p ++ x 0)] =
    [some ([["暗黑界的骑士 祖尔"], ["巨斧袭击者"], ["冰", "连接暗黑界的结界通路"], [], [], []], [[8000, 8000], [1800], [1700]]), none,
      none, some ([["暗黑界的骑士 祖尔", "巨斧袭击者"], ["巨斧袭击者"], ["连接暗黑界的结界通路"], [], [], []], [[8000, 8000], [1800, 1700],
      [1700]]), none, some ([["巨斧袭击者", "暗黑界的骑士 祖尔"], ["巨斧袭击者"], ["连接暗黑界的结界通路"], [], [], []], [[8000, 8000],
      [1700, 1800], [1700]]), none, none] := by decide +kernel

/-- 水晶机巧-胶子黑晶（密码 66938505）的替身：水晶机巧怪兽从卡组选的调整。

导入不了（对方回合里马上同调召唤），这里只写卡名和数值。 -/
def crystronRion : Card :=
  { name := "水晶机巧-胶子黑晶",
    kind := .monster { level := 3, atk := 500, dfn := 500, race := .machine, attr := .water, tuner := true },
    series := ["Crystron"] }

/-- 水晶机巧-矩阵黄晶（密码 20050865）的替身：水晶机巧怪兽从卡组选的调整。

导入不了（对方回合里马上同调召唤），这里只写卡名和数值。 -/
def crystronCitree : Card :=
  { name := "水晶机巧-矩阵黄晶",
    kind := .monster { level := 2, atk := 500, dfn := 500, race := .machine, attr := .water, tuner := true },
    series := ["Crystron"] }

/-- 水晶机巧入舱（密码 52176579）的替身：水晶机巧-烟晶虎从卡组把它加入手卡。

导入不了（从手卡和墓地各特殊召唤 1 只调整），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def crystronEntry : Card :=
  { name := "水晶机巧入舱", kind := .trap .normal .free .nothing, ifControl := [{ count := 99 }],
    series := ["Crystron"] }

/-! ## 残局 886：水晶机巧-紫晶龙、水晶机巧-绿晶龟

自己手卡有水晶机巧-紫晶龙（攻 1500，3 星；自己场上 1 张表侧表示的卡破坏，从卡组特殊召唤 1 只「水晶机巧」调整，这个回合自己从额外卡组只能特殊召唤机械族同调怪兽）和水晶机巧-柠晶龙（攻 2000，5 星），
场上有水晶机巧-绿晶龟（攻 500，2 星；也有同样的效果；把墓地的这张卡除外，从手卡特殊召唤 1 只「水晶机巧」怪兽；两个效果 1 回合只能用其中 1 个），卡组有水晶机巧-胶子黑晶（攻 500，3 星调整），
额外卡组有甲化铠骨骼（攻 2500，6 星机械族）和正义盟军 灾亡虫（攻 2200，5 星机械族）。对方场上没有怪兽。

让紫晶龙破坏绿晶龟，绿晶龟还能用墓地的效果叫出柠晶龙：2500 + 2000。 -/

def puzzle886 (lp : Nat) : State :=
  State.setup
    { hand := [crystronThystvern, crystronSulfefnir], monsters := [crystronPrasiortle.toMonster],
      deck := [crystronRion], extra := [poweredInzektron, allyOfJusticeCatastor] }
    { lp, monsters := [] }

theorem puzzle886_line :
    (puzzle886 4500).isLethal [.summon 0 [], .pass, .pass, .ignite 1 [] (some (.monster .mine 0)), .pass, .pass,
      .choose (some (.deck 0 false)), .activateGrave 0 none [], .pass, .pass, .choose (some (.hand 0 false)),
      .extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle886_wins : (puzzle886 4500).Wins := by win_search

theorem puzzle886_lp4501 : ¬ (puzzle886 4501).Wins := by no_win_search

/-- 水晶机巧-绿晶龟：自己场上 1 张表侧表示的卡破坏，从卡组特殊召唤 1 只「水晶机巧」调整，自己也可以选；里侧表示的卡、对方的卡不行，卡组没有「水晶机巧」调整不行。怪兽区满了的时候，选自己的怪兽可以，选魔法·陷阱卡不行。
之后这个回合自己从额外卡组只能特殊召唤机械族同调怪兽。1 回合只能用这个卡名的 1 个效果、1 次 -/
theorem puzzle886_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := crystronPrasiortle; let y := axeRaider.toMonster; let a := crystronRion; let e := crystronCitree;
    let m := k.toMonster; let w := fun j => [Action.ignite 0 [] (some (.monster .mine j))];
    let u := { umi.toSet with faceUp := true };
    let s := fun (a : List Monster) (d : List Card) => State.setup
      { hand := [crystronSulfefnir], monsters := a, deck := d, spellTraps := [u, v],
        extra := [allyOfJusticeCatastor, magicalAndroid] } { monsters := [y], spellTraps := [v] };
    let d := [a, e, hyo, k]; let f := fun j => [Action.ignite 0 [] (some (.spellTrap .mine j))];
    let g := [Action.activateGrave 0 none];
    [see (s [m, y] d) (w 0 ++ p ++ c 0), see (s [m, y] d) (w 1 ++ p ++ c 1), see (s [m, y] d) (f 0 ++ p ++ c 0),
      see (s [m, y] d) (f 1), see (s [m, y] d) (w 0 ++ p ++ c 3), see (s [m, y] [hyo, k]) (w 0),
      see (s [m, y, y, y, y] d) (f 0), see (s [m, y, y, y, y] d) (w 1 ++ p ++ c 0),
      see (s [m, y] d) ([.ignite 0 [] (some (.monster .opp 0))]), see (s [m, y] d) (w 0 ++ p ++ c 0 ++ g),
      see (s [m, m] d) (w 0 ++ p ++ c 0 ++ w 0),
      see (s [m, y] d) (w 1 ++ p ++ c 0 ++ [.extraSummon 0 [0, 1] false .main] ++ p),
      see (s [m, y] d) (w 1 ++ p ++ c 0 ++ [.extraSummon 1 [0, 1] false .main])] =
    [some ([["巨斧袭击者", "水晶机巧-胶子黑晶"], ["巨斧袭击者"], ["海", "强制脱出装置"], ["强制脱出装置"], ["水晶机巧-绿晶龟"], []], [[8000, 8000],
      [1700, 300], [1700]]), some ([["水晶机巧-绿晶龟", "水晶机巧-矩阵黄晶"], ["巨斧袭击者"], ["海", "强制脱出装置"], ["强制脱出装置"],
      ["巨斧袭击者"], []], [[8000, 8000], [300, 300], [1700]]), some ([["水晶机巧-绿晶龟", "巨斧袭击者", "水晶机巧-胶子黑晶"], ["巨斧袭击者"],
      ["强制脱出装置"], ["强制脱出装置"], ["海"], []], [[8000, 8000], [500, 1700, 500], [1700]]), none, none, none, none,
      some ([["水晶机巧-绿晶龟", "巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "水晶机巧-胶子黑晶"], ["巨斧袭击者"], ["海", "强制脱出装置"], ["强制脱出装置"],
      ["巨斧袭击者"], []], [[8000, 8000], [300, 1700, 1700, 1700, 300], [1700]]), none, none, none,
      some ([["正义盟军 灾亡虫"], ["巨斧袭击者"], ["海", "强制脱出装置"], ["强制脱出装置"], ["巨斧袭击者", "水晶机巧-绿晶龟", "水晶机巧-胶子黑晶"], []],
      [[8000, 8000], [2000], [1700]]), none] := by decide +kernel

/-- 把墓地的这张卡除外：水晶机巧-绿晶龟从手卡特殊召唤 1 只「水晶机巧」怪兽，水晶机巧-紫晶龙从卡组把 1 只其他的「水晶机巧」怪兽加入手卡，水晶机巧-烟晶虎从卡组把 1 张「水晶机巧」魔法·陷阱卡加入手卡。
用过紫晶龙的墓地效果以后，场上的另一只紫晶龙不能用破坏的效果，烟晶虎可以 -/
theorem puzzle886_grave_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let i := fun (j : Nat) => [Action.choose (some (.hand j false))];
    let k := crystronPrasiortle; let y := axeRaider.toMonster; let a := crystronSulfefnir; let n := crystronThystvern;
    let e := crystronSmiger; let u := [Action.activateGrave 0 none] ++ p; let m := n.toMonster;
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a,
        deck := [hyo, n, crystronSulfefnir, crystronEntry, crystronRion], spellTraps := [v] }
      { monsters := [y], spellTraps := [v] };
    [see (s [hyo, a] [k] []) (u ++ i 1), see (s [hyo, a] [k] []) (u ++ i 0), see (s [hyo] [k] []) u,
      see (s [a, a] [k, k] []) (u ++ i 0 ++ u), see (s [] [n] []) (u ++ c 2), see (s [] [n] []) (u ++ c 1),
      see (s [] [n] []) (u ++ c 3),
      see (s [] [e] []) (u ++ c 3), see (s [] [e] []) (u ++ c 2),
      see (s [] [n] [m]) (u ++ c 2 ++ [.ignite 0 [] (some (.monster .mine 0))]),
      see (s [] [n] [e.toMonster]) (u ++ c 2 ++ [.ignite 0 [] (some (.monster .mine 0))] ++ p ++ c 3)] =
    [some ([["水晶机巧-柠晶龙"], ["巨斧袭击者"], [], [], ["冰"], [], ["水晶机巧-绿晶龟"], []], [[8000, 8000], [2000], [1700]]),
      none, none, none, some ([[], ["巨斧袭击者"], [], [], ["水晶机巧-柠晶龙"], [], ["水晶机巧-紫晶龙"], []], [[8000, 8000], [],
      [1700]]), none, none, some ([[], ["巨斧袭击者"], [], [], ["水晶机巧入舱"], [], ["水晶机巧-烟晶虎"], []], [[8000, 8000], [],
      [1700]]), none, none, some ([["水晶机巧-胶子黑晶"], ["巨斧袭击者"], ["水晶机巧-烟晶虎"], [], ["水晶机巧-柠晶龙"], [], ["水晶机巧-紫晶龙"],
      []], [[8000, 8000], [500], [1700]])] := by decide +kernel

/-- 妖刀-不知火（密码 36630403）的替身：不知火的武部从手卡、卡组选它。

导入不了（从墓地把自己和别的怪兽除外、特殊召唤同调怪兽），这里只写卡名和数值。 -/
def shiranuiSpectralsword : Card :=
  { name := "妖刀-不知火",
    kind := .monster { level := 2, atk := 800, dfn := 0, race := .zombie, attr := .fire, tuner := true },
    series := ["Shiranui", "Shiranui Spectralsword"] }

/-- 铁兽鸟 墨丘利信使（密码 19096726）的替身：铁兽战线 块击之蓝辉熊的连接素材。

导入不了（对方把怪兽的效果发动时的效果），这里只写卡名和数值。 -/
def triBrigadeMercourier : Card :=
  { name := "铁兽鸟 墨丘利信使",
    kind := .monster { level := 4, atk := 800, dfn := 0, race := .wingedBeast, attr := .dark },
    series := ["Tri-Brigade"] }

/-- 铁兽的血盟（密码 86379342）的替身：铁兽战线 块击之蓝辉熊从卡组把它加入手卡。

导入不了（看种族特殊召唤，再把对方的卡无效），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def triBrigadeOath : Card :=
  { name := "铁兽的血盟", kind := .trap .normal .free .nothing, ifControl := [{ count := 99 }],
    series := ["Tri-Brigade"] }

/-- 直播☆双子 姬丝基勒·霜精（密码 54257392）的替身：直播☆双子入口页从卡组选它。

和 `liveTwinKiSikilFrost`（残局 826～850 的文件）是同一张卡。 -/
def kiSikilFrost : Card :=
  { name := "直播☆双子 姬丝基勒·霜精",
    kind := .monster { level := 2, atk := 500, dfn := 0, race := .aqua, attr := .light },
    series := ["Ki-sikil", "Live☆Twin"] }

/-- 直播☆双子 璃拉·糖果（密码 81078880）的替身：直播☆双子入口页从卡组选它。

和 `liveTwinLilLaTreat`（残局 826～850 的文件）是同一张卡。 -/
def lilLaTreat : Card :=
  { name := "直播☆双子 璃拉·糖果",
    kind := .monster { level := 2, atk := 500, dfn := 0, race := .zombie, attr := .dark },
    series := ["Lil-la", "Live☆Twin"] }

/-! ## 残局 887：电子龙·次代星

自己手卡有电子龙·次代星（攻 200；丢弃 1 只其他的怪兽，从手卡特殊召唤；召唤·特殊召唤的场合，自己墓地 1 只攻击力或守备力 2100 的机械族怪兽特殊召唤；在场上当作「电子龙」）、电子龙（攻 2100）、融合和精灵剑士
（攻 1400），额外卡组有电子双生龙（攻 2800，可以攻击 2 次；素材是 2 只「电子龙」）。对方场上有双生精灵（攻 1900）。

电子龙自己也能特殊召唤，但是次代星就要用掉这个回合的召唤，只有 3700。丢弃电子龙，用次代星的效果叫回来，召唤留给精灵剑士：900 + 2800 + 1400。 -/

def puzzle887 (lp : Nat) : State :=
  State.setup
    { hand := [cyberDragonNachster, cyberDragon, polymerization, celticGuardian], extra := [cyberTwinDragon] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle887_line :
    (puzzle887 5100).isLethal [.summon 3 [], .pass, .pass, .rise false 0 none [0], .pass, .pass,
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .activate 0 none, .pass, .pass,
      .choose (some (.fusion 0 [] [1, 2] false .main)), .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle887_wins : (puzzle887 5100).Wins := by win_search

theorem puzzle887_lp5101 : ¬ (puzzle887 5101).Wins := by no_win_search

/-- 电子龙·次代星：丢弃 1 只其他的怪兽，从手卡特殊召唤，丢弃魔法卡不行；召唤·特殊召唤的场合，自己墓地 1 只攻击力或守备力 2100 的机械族怪兽特殊召唤，战斗橄榄球员的守备力是 2100，也可以。
之后这个回合自己只能特殊召唤机械族怪兽，之前特殊召唤的不管。两个效果 1 回合各能用 1 次 -/
theorem puzzle887_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let k := cyberDragonNachster; let a := cyberDragon; let e := battleFootballer;
    let r := fun i => [Action.rise false 0 none [i]] ++ p; let t := fun i => [Action.trigger 0 (g i)];
    let s := fun (h g : List Card) (e : List Monster) => State.setup
      { hand := h, grave := g, spellTraps := [v] } { monsters := e, spellTraps := [v] };
    [see (s [k, a] [] []) (r 0 ++ t 0 ++ p), see (s [k, e] [] []) (r 0 ++ t 0 ++ p),
      see (s [k, hyo] [inpachi] []) (r 0 ++ t 0), see (s [k, hinotama] [a] []) (r 0),
      see (s [k] [a, hyo] []) ([.summon 0 []] ++ t 0 ++ p),
      see (s [k, monsterReborn] [a, hyo, inpachi] []) ([.summon 0 []] ++ t 0 ++ p ++ [.activate 0 (g 0)]),
      see (s [k, monsterReborn] [a, hyo, inpachi] []) ([.summon 0 []] ++ t 0 ++ p ++ [.activate 0 (g 1)] ++ p),
      see (s [k, k, a, hyo] [] []) (r 2 ++ [.pass] ++ p ++ [.rise false 0 none [0]]),
      see (s [monsterReborn, k] [hyo, a] []) ([.activate 0 (g 0)] ++ p ++ [.summon 0 []] ++ t 0 ++ p)] =
    [some ([["电子龙·次代星", "电子龙"], [], [], [], [], []], [[8000, 8000], [200, 2100], []]), some ([["电子龙·次代星",
      "战斗橄榄球员"], [], [], [], [], []], [[8000, 8000], [200, 1000], []]), none, none, some ([["电子龙·次代星", "电子龙"],
      [], ["冰"], [], [], []], [[8000, 8000], [200, 2100], []]), none, some ([["电子龙·次代星", "电子龙", "大木人18"], [],
      ["冰", "死者苏生"], [], [], []], [[8000, 8000], [200, 2100, 1600], []]), none, some ([["冰", "电子龙·次代星", "电子龙"],
      [], ["死者苏生"], [], [], []], [[8000, 8000], [800, 200, 2100], []])] := by decide +kernel

/-- 不知火的武部：召唤时，从手卡·卡组特殊召唤 1 只「妖刀-不知火」怪兽，特殊召唤的时候不能发动；之后这个回合自己只能特殊召唤不死族怪兽，从额外卡组也一样：业神-不知火可以，大地之骑士 盖亚骑士不行。被除外的场合，
抽 1 张卡，那之后丢弃 1 张手卡 -/
theorem puzzle887_shiranui_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := shiranuiSquire; let y := axeRaider.toMonster; let a := shiranuiSpectralsword;
    let t := [Action.trigger 0 none] ++ p; let w := [Action.summon 0 []] ++ t; let o := monsterReborn;
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, deck := [a, hyo, k],
        extra := [shiranuiSwordsaga, gaiaKnightTheForceOfEarth], spellTraps := [v] }
      { monsters := [y], spellTraps := [v] };
    [see (s [k] []) (w ++ c 0), see (s [k, a] []) (w ++ [.choose (some (.hand 0 false))]), see (s [k] []) (w ++ c 2),
      see (s [k, o] [hyo, theSnakeHair]) (w ++ c 0 ++ [.activate 0 (g 0)]),
      see (s [k, o] [hyo, theSnakeHair]) (w ++ c 0 ++ [.activate 0 (g 1)] ++ p),
      see (s [k, o] [armoredZombie]) (w ++ c 0 ++ [.activate 0 (g 0)] ++ p ++ [.extraSummon 0 [1, 2] false .main]),
      see (s [k] []) (w ++ c 0 ++ [.extraSummon 1 [0, 1] false .main]),
      see (s [o] [k]) ([.activate 0 (g 0)] ++ p ++ t),
      see (s [soulRelease, hyo, ookazi] [k])
        ([.activate 0 (some (.graves [0] []))] ++ p ++ t ++ [.choose (some (.discard [0]))])] =
    [some ([["不知火的武部", "妖刀-不知火"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [1500, 800], [1700]]),
      some ([["不知火的武部", "妖刀-不知火"], ["巨斧袭击者"], [], [], [], [], [], []], [[8000, 8000], [1500, 800], [1700]]),
      none, none, some ([["不知火的武部", "妖刀-不知火", "美杜莎的亡灵"], ["巨斧袭击者"], ["冰", "死者苏生"], [], [], [], [], []], [[8000,
      8000], [1500, 800, 1500], [1700]]), some ([["不知火的武部", "业神-不知火"], ["巨斧袭击者"], ["死者苏生", "妖刀-不知火", "铠武者僵尸"],
      [], [], [], [], []], [[8000, 8000], [1500, 1900], [1700]]), none, none, some ([[], ["巨斧袭击者"], ["魂之解放",
      "冰"], [], ["昼夜的大火灾", "妖刀-不知火"], [], ["不知火的武部"], []], [[8000, 8000], [], [1700]])] := by decide +kernel

/-- 电子界集成员：同调召唤的场合，从手卡·墓地特殊召唤 1 只电子界族调整，守备表示；之后这个回合自己只能特殊召唤电子界族怪兽，不发动就没有限制。同调召唤的这张卡被送去墓地的场合，抽 1 张卡；从墓地特殊召唤的不行 -/
theorem puzzle887_integrator_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let g := fun (i : Nat) => some (Target.grave .mine i);
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let k := cyberseIntegrator; let y := axeRaider.toMonster; let a := backupIgnister;
    let m := galaxySerpent.toMonster; let n := kuriboh.toMonster; let t := [Action.trigger 0 none] ++ p;
    let i := fun j => [Action.choose (some (.hand j true))]; let j := fun j => [Action.choose (some (.gy j true))];
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [hyo, wattkid],
        extra := [k, gaiaKnightTheForceOfEarth], spellTraps := [v] }
      { monsters := [y], spellTraps := [v] }; let w := [Action.extraSummon 0 [0, 1] false .main];
    [see (s [a] [] [m, n]) (w ++ t ++ i 0), see (s [] [a] [m, n]) (w ++ t ++ j 0),
      see (s [hyo] [axeRaider] [m, n]) (w ++ t),
      see (s [monsterReborn, a] [axeRaider] [m, n]) (w ++ t ++ i 1 ++ [.pass] ++ p ++ [.activate 0 (g 0)]),
      see (s [monsterReborn, a] [axeRaider] [m, n]) (w ++ [.pass] ++ p ++ [.activate 0 (g 0)] ++ p),
      see (s [offeringsToTheDoomed] [] [m, n]) (w ++ [.pass] ++ p ++ o 0 ++ [.trigger 0 none] ++ p),
      see (s [offeringsToTheDoomed] [] [special k.toMonster .grave]) (o 0 ++ [.trigger 0 none])] =
    [some ([["电子界集成员", "备份员@火灵天星"], ["巨斧袭击者"], ["银河海蛇", "栗子球"], [], [], []], [[8000, 8000], [1000, 1200],
      [1700], [1, 0]]), some ([["电子界集成员", "备份员@火灵天星"], ["巨斧袭击者"], ["银河海蛇", "栗子球"], [], [], []], [[8000, 8000],
      [1000, 1200], [1700], [1, 0]]), none, none, some ([["电子界集成员", "巨斧袭击者"], ["巨斧袭击者"], ["银河海蛇", "栗子球",
      "死者苏生"], [], ["备份员@火灵天星"], []], [[8000, 8000], [1000, 1700], [1700], [1, 1]]), some ([[], ["巨斧袭击者"],
      ["银河海蛇", "栗子球", "电子界集成员", "给死者的供物"], [], ["冰"], []], [[8000, 8000], [], [1700], []]), none] := by decide +kernel

/-- 过度调和：自己场上有调整存在的场合，从手卡·卡组·墓地特殊召唤 1 只调整，1 回合只能发动 1 张。之后这个回合自己从额外卡组只能特殊召唤同调怪兽：强劲战士可以，连接怪兽不行 -/
theorem puzzle887_tuning_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let r := [Action.activate 0 none] ++ p;
    let k := overTuning; let y := axeRaider.toMonster; let a := darkResonator; let e := flamvellGuard;
    let i := fun j => [Action.choose (some (.hand j false))]; let h := fun j => [Action.choose (some (.gy j false))];
    let x := [mightyWarrior, trafficGhost];
    let s := fun (h g : List Card) (a : List Monster) => State.setup
      { hand := h, grave := g, monsters := a, deck := [e, hyo], extra := x, spellTraps := [v] }
        { monsters := [y], spellTraps := [v] }; let m := a.toMonster;
    [see (s [k] [] [m]) (r ++ c 0), see (s [k, e] [] [m]) (r ++ i 0), see (s [k] [e, hyo] [m]) (r ++ h 0),
      see (s [k] [e, hyo] [m]) (r ++ h 1), see (s [k] [] [m]) (r ++ c 1), see (s [k] [] [y]) [.activate 0 none],
      see (s [k, k] [] [m]) (r ++ c 0 ++ [.activate 0 none]),
      see (s [k] [] [m, y, hyo.toMonster]) (r ++ c 0 ++ [.extraSummon 0 [0, 2] false .main] ++ p),
      see (s [k] [] [m, y, hyo.toMonster]) (r ++ c 0 ++ [.extraSummon 1 [0, 1, 2] false (.emz false)])] =
    [some ([["暗黑共鸣者", "炎狱护卫龙"], ["巨斧袭击者"], ["过度调和"], [], [], []], [[8000, 8000], [1300, 100], [1700]]),
      some ([["暗黑共鸣者", "炎狱护卫龙"], ["巨斧袭击者"], ["过度调和"], [], [], []], [[8000, 8000], [1300, 100], [1700]]),
      some ([["暗黑共鸣者", "炎狱护卫龙"], ["巨斧袭击者"], ["冰", "过度调和"], [], [], []], [[8000, 8000], [1300, 100], [1700]]),
      none, none, none, none, some ([["巨斧袭击者", "炎狱护卫龙", "强劲战士"], ["巨斧袭击者"], ["过度调和", "暗黑共鸣者", "冰"], [], [], []],
      [[8000, 8000], [1700, 100, 2200], [1700]]), none] := by decide +kernel

/-- 命运女郎呼召：自己场上有「命运女郎」怪兽存在的场合（里侧表示的不算），从卡组特殊召唤 1 只和自己场上的卡卡名不同的「命运女郎」怪兽，卡组里的都已经在自己场上的话不能发动，1 回合只能发动 1 张。
之后这个回合自己从额外卡组只能特殊召唤同调怪兽 -/
theorem puzzle887_fortune_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let r := [Action.activate 0 none] ++ p;
    let k := fortuneLadyCalling; let y := axeRaider.toMonster; let a := fortuneLadyWater; let e := fortuneLadyEarth;
    let n := fortuneLadyLight; let x := [gaiaKnightTheForceOfEarth, trafficGhost];
    let s := fun (h : List Card) (a : List Monster) (t : List SetCard) => State.setup
      { hand := h, monsters := a, deck := [n, fortuneLadyWater, e], extra := x, spellTraps := t }
        { monsters := [y], spellTraps := [v] }; let m := a.toMonster;
    [see (s [k] [m] [v]) (r ++ c 0), see (s [k] [m] [v]) (r ++ c 1), see (s [k] [m] [v]) (r ++ c 2),
      see (s [k] [y] [v]) [.activate 0 none], see (s [k] [a.toMonster .faceDown] [v]) [.activate 0 none],
      see (s [k, k] [m] [v]) (r ++ c 0 ++ [.activate 0 none]),
      see (s [k] [m, e.toMonster, n.toMonster] [v]) [.activate 0 none],
      see (s [k] [m, y, darkResonator.toMonster] [v]) (r ++ c 0 ++ [.extraSummon 1 [0, 1, 2] false (.emz false)]),
      see (s [k] [m, hyo.toMonster, darkResonator.toMonster] [v]) (r ++ c 0 ++ [.extraSummon 0 [1, 2] false .main]
        ++ p)] =
    [some ([["命运女郎·沃特莉", "命运女郎·莱蒂"], ["巨斧袭击者"], ["命运女郎呼召"], [], [], []], [[8000, 8000], [1200, 200], [1700]]),
      none, some ([["命运女郎·沃特莉", "命运女郎·厄希"], ["巨斧袭击者"], ["命运女郎呼召"], [], [], []], [[8000, 8000], [1200, 2400],
      [1700]]), none, none, none, none, none, some ([["命运女郎·沃特莉", "命运女郎·莱蒂", "大地之骑士 盖亚骑士"], ["巨斧袭击者"],
      ["命运女郎呼召", "冰", "暗黑共鸣者"], [], [], []], [[8000, 8000], [1200, 200, 2600], [1700]])] := by decide +kernel

/-- 显现的纹章：把自己场上 1 只怪兽解放（里侧表示的也可以），从卡组把 2 只「纹章兽」怪兽守备表示特殊召唤，卡组不够 2 只不行，只选 1 只、不选都不行；解放以后空位不够 2 个也不行。1 回合只能发动 1 张。
之后这个回合自己从额外卡组只能特殊召唤念动力族·机械族怪兽 -/
theorem puzzle887_heraldry_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := chargedUpHeraldry; let y := axeRaider.toMonster; let a := heraldicBeastLeo;
    let e := heraldicBeastAmphisbaena; let f := fun i => [Action.activate 0 none [i]] ++ p;
    let m := fun i j => [Action.choose (some (.many [(i, true), (j, true)]))];
    let s := fun (h : List Card) (a : List Monster) (d : List Card) => State.setup
      { hand := h, monsters := a, deck := d, extra := [gemKnightPearl], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] }; let d := [a, e, hyo]; let n := hyo.toMonster;
    [see (s [k] [n] d) (f 0 ++ m 0 1), see (s [k] [n] d) (f 0 ++ m 0 2), see (s [k] [n] [a, hyo]) (f 0),
      see (s [k] [hyo.toMonster .faceDown, y] d) (f 0 ++ m 0 1), see (s [k] [] d) (f 0),
      see (s [k] [n, y, y, y] d) (f 0 ++ m 0 1), see (s [k] [n, y, y, y, y] d) (f 0),
      see (s [k] [n] d) (f 0 ++ [.choose (some (.many [(0, true)]))]),
      see (s [k, k] [n] [a, e, e, e]) (f 0 ++ m 0 1 ++ f 0),
      see (s [k] [n] d) (f 0 ++ m 0 1 ++ [.extraSummon 0 [0, 1] false .main]),
      see (s [k] [n] d) (f 0 ++ [.choose none])] =
    [some ([["纹章兽 狮子", "纹章兽 双头蛇"], ["巨斧袭击者"], ["冰", "显现的纹章"], [], ["冰"], []], [[8000, 8000], [2000, 1700],
      [1700], [0, 0]]), none, none, some ([["巨斧袭击者", "纹章兽 狮子", "纹章兽 双头蛇"], ["巨斧袭击者"], ["冰", "显现的纹章"], [], ["冰"],
      []], [[8000, 8000], [1700, 2000, 1700], [1700], [1, 0, 0]]), none, some ([["巨斧袭击者", "巨斧袭击者", "巨斧袭击者",
      "纹章兽 狮子", "纹章兽 双头蛇"], ["巨斧袭击者"], ["冰", "显现的纹章"], [], ["冰"], []], [[8000, 8000], [1700, 1700, 1700, 2000,
      1700], [1700], [1, 1, 1, 0, 0]]), none, none, none, none, none] := by decide +kernel

/-- 直播☆双子入口页：丢弃 1 张手卡，从卡组特殊召唤 1 只「姬丝基勒」怪兽或者「璃拉」怪兽，1 回合只能发动 1 张。之后这个回合自己从额外卡组不能特殊召唤宝石骑士·珍珠，发动之前特殊召唤可以 -/
theorem puzzle887_twin_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := liveTwinHome; let y := axeRaider.toMonster; let a := kiSikilFrost; let e := lilLaTreat;
    let f := fun i => [Action.activate 0 none [i]] ++ p;
    let s := fun (h : List Card) (a : List Monster) (d : List Card) => State.setup
      { hand := h, monsters := a, deck := d, extra := [gemKnightPearl], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] }; let d := [a, e, hyo];
    [see (s [k, hyo] [] d) (f 0 ++ c 0), see (s [k, hyo] [] d) (f 0 ++ c 1), see (s [k, hyo] [] d) (f 0 ++ c 2),
      see (s [k] [] d) [.activate 0 none], see (s [k, hyo] [] [hyo]) (f 0),
      see (s [k, hyo, k, hyo] [] d) (f 0 ++ c 0 ++ f 0),
      see (s [k, hyo] [y, y] d) (f 0 ++ c 0 ++ [.extraSummon 0 [0, 1] false .main]),
      see (s [hyo] [y, y] d) ([.extraSummon 0 [0, 1] false .main] ++ p)] =
    [some ([["直播☆双子 姬丝基勒·霜精"], ["巨斧袭击者"], ["冰", "直播☆双子入口页"], [], [], []], [[8000, 8000], [500], [1700]]),
      some ([["直播☆双子 璃拉·糖果"], ["巨斧袭击者"], ["冰", "直播☆双子入口页"], [], [], []], [[8000, 8000], [500], [1700]]), none,
      none, none, none, none, some ([["宝石骑士·珍珠"], ["巨斧袭击者"], [], [], ["冰"], []], [[8000, 8000], [2600],
      [1700]])] := by decide +kernel

/-- 捕食活动：从手卡特殊召唤 1 只「捕食植物」怪兽，那之后从卡组把 1 张其他的「捕食」卡加入手卡；手卡没有「捕食植物」怪兽、卡组没有其他的「捕食」卡都不能发动，1 回合只能发动 1 张。
之后这个回合自己从额外卡组只能特殊召唤融合怪兽 -/
theorem puzzle887_predap_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let i := fun (j : Nat) => [Action.choose (some (.hand j false))]; let r := [Action.activate 0 none] ++ p;
    let k := predapractice; let y := axeRaider.toMonster; let a := predaplantCordyceps;
    let e := predaplantOphrysScorpio; let n := predaprimeFusion;
    let s := fun (h : List Card) (a : List Monster) (d : List Card) => State.setup
      { hand := h, monsters := a, deck := d, extra := [gemKnightPearl], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] };
    [see (s [k, hyo, a] [] [n, hyo, k]) (r ++ i 1 ++ c 0), see (s [k, hyo, a] [] [n, hyo, k]) (r ++ i 1 ++ c 2),
      see (s [k, hyo, a] [] [n, hyo, k]) (r ++ i 0), see (s [k, a] [] [hyo, k]) [.activate 0 none],
      see (s [k, hyo] [] [n]) [.activate 0 none],
      see (s [k, a, k, a] [] [n, e]) (r ++ i 0 ++ c 0 ++ [.activate 0 none]),
      see (s [k, a] [y, y] [n, e]) (r ++ i 0 ++ c 1 ++ [.extraSummon 0 [0, 1] false .main])] =
    [some ([["捕食植物 冬虫夏草"], ["巨斧袭击者"], ["捕食活动"], [], ["冰", "捕食霸种融合"], [], ["冰", "捕食活动"], []], [[8000, 8000], [0],
      [1700]]), none, none, none, none, none, none] := by decide +kernel

/-- 铁兽战线 块击之蓝辉熊：素材是 2 只「铁兽」怪兽。丢弃 2 张手卡，自己的除外状态的 1 只 4 星以下的兽族·兽战士族·鸟兽族怪兽特殊召唤，1 回合只能用 1 次。被送去墓地的场合，
从卡组把 1 张「铁兽」魔法·陷阱卡加入手卡，那之后选 1 张手卡回到卡组最下面，之后这个回合自己只能特殊召唤「铁兽」怪兽 -/
theorem puzzle887_brigade_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.banished, t.opp.banished, t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let k := triBrigadeBearbrummTheRampantRampager; let y := axeRaider.toMonster; let a := triBrigadeMercourier;
    let n := a.toMonster; let e := triBrigadeOath; let q := offeringsToTheDoomed; let u := monsterReborn;
    let s := fun (h g b : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, banished := b, monsters := m, deck := [e, hyo, a], extra := [k],
        spellTraps := [v] }
        { monsters := [y], spellTraps := [v] }; let m := special k.toMonster .extra;
    let f := o 0 ++ [.trigger 0 none] ++ p; let d := fun i => [Action.choose (some (.discard [i]))];
    let w := fun d i => [Action.ignite 0 d (some (.banished .mine i))];
    let x := [Action.extraSummon 0 [0, 1] false (.emz false)];
    [see (s [] [] [] [n, n]) (x ++ p), see (s [] [] [] [n, y]) x, see (s [q, hyo] [] [] [m]) (f ++ c 0 ++ d 1),
      see (s [q, hyo] [] [] [m]) (f ++ c 1),
      see (s [q, u] [axeRaider] [] [m]) (f ++ c 0 ++ d 1 ++ [.activate 0 (some (.grave .mine 0))]),
      see (s [q, u] [a] [] [m]) (f ++ c 0 ++ d 1 ++ [.activate 0 (some (.grave .mine 0))] ++ p),
      see (s [hyo, hyo, u] [] [battleOx, axeRaider] [m]) (w [0, 1] 0 ++ p),
      see (s [hyo, hyo, u] [] [battleOx, axeRaider] [m]) (w [0, 1] 1),
      see (s [hyo, hyo, u] [] [battleOx, axeRaider] [m]) (w [0] 0),
      see (s [hyo, hyo, hyo, hyo] [] [battleOx, a] [m]) (w [0, 1] 0 ++ p ++ w [0, 1] 0)] =
    [some ([["铁兽战线 块击之蓝辉熊"], ["巨斧袭击者"], ["铁兽鸟 墨丘利信使", "铁兽鸟 墨丘利信使"], [], [], [], [], [], ["铁兽的血盟", "冰",
      "铁兽鸟 墨丘利信使"], []], [[8000, 8000], [1700], [1700]]), none, some ([[], ["巨斧袭击者"], ["铁兽战线 块击之蓝辉熊", "给死者的供物"],
      [], ["冰"], [], [], [], ["冰", "铁兽鸟 墨丘利信使", "铁兽的血盟"], []], [[8000, 8000], [], [1700]]), none, none,
      some ([["铁兽鸟 墨丘利信使"], ["巨斧袭击者"], ["铁兽战线 块击之蓝辉熊", "给死者的供物", "死者苏生"], [], [], [], [], [], ["冰", "铁兽鸟 墨丘利信使",
      "铁兽的血盟"], []], [[8000, 8000], [800], [1700]]), some ([["铁兽战线 块击之蓝辉熊", "牛头人"], ["巨斧袭击者"], ["冰", "冰"], [],
      ["死者苏生"], [], ["巨斧袭击者"], [], ["铁兽的血盟", "冰", "铁兽鸟 墨丘利信使"], []], [[8000, 8000], [1700, 1700], [1700]]),
      none, none, none] := by decide +kernel

/-! ## 残局 888：魔导科学家

自己基本分 3000，场上有魔导科学家（攻 300；支付 1000 基本分，从额外卡组特殊召唤 1 只 6 星以下的融合怪兽，那只怪兽不能直接攻击），额外卡组有树熊海獭树熊（攻 2800）、炼装勇士·精金超人（攻 2500）和裁决之鹰
（攻 2100）。对方场上有恶魔召唤（攻 2500）和钻石龙（攻 2100）。

第三次支付，基本分就变成 0 了，所以只能叫出两只。融合怪兽负责清场，魔导科学家自己直接攻击：300 + 400 + 300。 -/

def puzzle888 (lp : Nat) : State :=
  State.setup
    { lp := 3000, monsters := [magicalScientist.toMonster], extra := [koaloKoala, metalfoesAdamante, punishedEagle] }
    { lp, monsters := [summonedSkull.toMonster, hyozanryu.toMonster] }

theorem puzzle888_line :
    (puzzle888 1000).isLethal [.ignite 0 [] none, .pass, .pass, .choose (some (.fusion 0 [] [] false .main)),
      .ignite 0 [] none, .pass, .pass, .choose (some (.fusion 0 [] [] false .main)), .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle888_wins : (puzzle888 1000).Wins := by win_search

theorem puzzle888_lp1001 : ¬ (puzzle888 1001).Wins := by no_win_search

/-- 魔导科学家：支付 1000 基本分，从额外卡组特殊召唤 1 只 6 星以下的融合怪兽，1 回合可以用几次。7 星的、必须融合召唤的雷霆巨人、同调怪兽都不行，基本分不够 1000 不行。那只怪兽不能直接攻击，攻击怪兽可以 -/
theorem puzzle888_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.extra, t.opp.extra].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let k := magicalScientist; let y := axeRaider.toMonster; let a := gaiaTheDragonChampion;
    let e := metalfoesAdamante; let n := elementalHEROThunderGiant;
    let w := fun j => [Action.ignite 0 [] none] ++ p ++ [.choose (some (.fusion j [] [] false .main))];
    let s := fun (l : Nat) (a0 b0 : List Monster) => State.setup
      { lp := l, monsters := [k.toMonster] ++ a0, extra := [a, e, e, n, orientDragon], spellTraps := [v] }
        { monsters := b0, spellTraps := [v] };
    [see (s 8000 [] [y]) (w 1), see (s 8000 [] [y]) (w 0), see (s 8000 [] [y]) (w 3), see (s 8000 [] [y]) (w 4),
      see (s 3000 [] [y]) (w 1 ++ w 1), see (s 900 [] [y]) [.ignite 0 [] none],
      see (s 8000 [y, y, y, y] [y]) [.ignite 0 [] none],
      see (s 8000 [] [y]) (w 1 ++ b ++ [.attack 1 (some 0)] ++ p ++ p),
      see (s 8000 [] []) (w 1 ++ b ++ [.attack 1 none]),
      see (s 8000 [] []) (w 1 ++ b ++ [.attack 0 none] ++ p ++ p)] =
    [some ([["魔导科学家", "炼装勇士·精金超人"], ["巨斧袭击者"], ["龙骑士 盖亚", "炼装勇士·精金超人", "元素英雄 雷霆巨人", "东方龙"], []], [[7000, 8000],
      [300, 2500], [1700]]), none, none, none, some ([["魔导科学家", "炼装勇士·精金超人", "炼装勇士·精金超人"], ["巨斧袭击者"],
      ["龙骑士 盖亚", "元素英雄 雷霆巨人", "东方龙"], []], [[1000, 8000], [300, 2500, 2500], [1700]]), none, some ([["魔导科学家",
      "巨斧袭击者", "巨斧袭击者", "巨斧袭击者", "巨斧袭击者"], ["巨斧袭击者"], ["龙骑士 盖亚", "炼装勇士·精金超人", "炼装勇士·精金超人", "元素英雄 雷霆巨人", "东方龙"],
      []], [[7000, 8000], [300, 1700, 1700, 1700, 1700], [1700]]), some ([["魔导科学家", "炼装勇士·精金超人"], [],
      ["龙骑士 盖亚", "炼装勇士·精金超人", "元素英雄 雷霆巨人", "东方龙"], []], [[7000, 7200], [300, 2500], []]), none,
      some ([["魔导科学家", "炼装勇士·精金超人"], [], ["龙骑士 盖亚", "炼装勇士·精金超人", "元素英雄 雷霆巨人", "东方龙"], []], [[7000, 7700], [300,
      2500], []])] := by decide +kernel

/-- 白龙之圣骑士：把自己解放，从手卡·卡组特殊召唤 1 只「青眼白龙」，这个回合自己的「青眼白龙」都不能攻击，原来就在场上的也一样，其他的怪兽可以。向里侧守备表示的怪兽攻击的伤害步骤开始时，把那只怪兽破坏，翻开的守备表示怪兽不行 -/
theorem puzzle888_paladin_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let i := fun (j : Nat) => [Action.choose (some (.hand j false))];
    let k := paladinOfWhiteDragon; let y := axeRaider.toMonster; let a := blueEyesWhiteDragon;
    let m := special k.toMonster; let w := [Action.ignite 0 [0] none] ++ p;
    let s := fun (h : List Card) (a0 b0 : List Monster) => State.setup
      { hand := h, monsters := [m] ++ a0, deck := [a, hyo], spellTraps := [v] }
      { monsters := b0, spellTraps := [v] };
    [see (s [] [] [y]) (w ++ c 0), see (s [a] [] [y]) (w ++ i 0), see (s [] [] [y]) (w ++ c 1),
      see (s [] [] []) (w ++ c 0 ++ b ++ [.attack 0 none]),
      see (s [] [y] []) (w ++ c 0 ++ b ++ [.attack 0 none] ++ p ++ p),
      see (s [] [a.toMonster] []) (w ++ c 0 ++ b ++ [.attack 0 none]),
      see (s [] [] [giantSoldierOfStone.toMonster .faceDown]) (b ++ [.attack 0 (some 0)] ++ p ++ [.trigger 0 none]
        ++ p),
      see (s [] [] [giantSoldierOfStone.toMonster .defense]) (b ++ [.attack 0 (some 0)] ++ p ++ p)] =
    [some ([["青眼白龙"], ["巨斧袭击者"], ["白龙之圣骑士"], []], [[8000, 8000], [3000], [1700]]), some ([["青眼白龙"], ["巨斧袭击者"],
      ["白龙之圣骑士"], []], [[8000, 8000], [3000], [1700]]), none, none, some ([["巨斧袭击者", "青眼白龙"], [], ["白龙之圣骑士"],
      []], [[8000, 6300], [1700, 3000], []]), none, some ([["白龙之圣骑士"], [], [], ["岩石巨兵"]], [[8000, 8000], [1900],
      []]), some ([["白龙之圣骑士"], ["岩石巨兵"], [], []], [[7900, 8000], [1900], [1300]])] := by decide +kernel

/-- 白龙降临：把手卡·场上的怪兽解放，等级合计 4 以上，从手卡仪式召唤白龙之圣骑士；3 星的 1 只不够，3 星和 2 星各 1 只可以；手卡没有白龙之圣骑士不能发动 -/
theorem puzzle888_ritual_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := whiteDragonRitual; let n := paladinOfWhiteDragon; let y := axeRaider.toMonster;
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [hyo], spellTraps := [v] } { monsters := [y], spellTraps := [v] };
      let w := fun (j : Nat) l f => [Action.activate 0 none] ++ p ++ [.choose (some (.ritual j l f false))];
    [see (s [k, n, lusterDragon] []) (w 0 [1] []), see (s [k, n] [y]) (w 0 [] [0]),
      see (s [k, n, hyo] []) [.activate 0 none], see (s [k, hyo, petitDragon, n] []) (w 2 [0, 1] []),
      see (s [k, n, hyo] [y]) (w 0 [1] []), see (s [k, axeRaider] [y]) [.activate 0 none]] =
    [some ([["白龙之圣骑士"], ["巨斧袭击者"], ["蓝宝石龙", "白龙降临"], [], [], []], [[8000, 8000], [1900], [1700]]),
      some ([["白龙之圣骑士"], ["巨斧袭击者"], ["巨斧袭击者", "白龙降临"], [], [], []], [[8000, 8000], [1900], [1700]]), none,
      some ([["白龙之圣骑士"], ["巨斧袭击者"], ["冰", "小龙", "白龙降临"], [], [], []], [[8000, 8000], [1900], [1700]]), none,
      none] := by decide +kernel

/-! ## 残局 889：森之圣兽 绿叶独角兽

自己手卡有愚蠢的埋葬和银河海蛇（攻 1000，2 星调整），场上有森之圣兽 绿叶独角兽（攻 700；自己墓地的怪兽只有兽族的场合，把自己解放，从手卡·墓地特殊召唤 1 只兽族怪兽，那只怪兽这个回合不能攻击），卡组有火翼飞马（攻 2250，
6 星兽族）和恶魔召唤（攻 2500，6 星恶魔族），额外卡组有红莲魔龙（攻 3000，8 星）和东方龙（攻 2300，6 星）。对方场上有神力女武神（攻 1800）。

墓地 1 只怪兽也没有的时候，绿叶独角兽的效果不能发动。先把火翼飞马送去墓地再叫回来，它不能攻击，但是可以和银河海蛇一起同调召唤红莲魔龙：1200。 -/

def puzzle889 (lp : Nat) : State :=
  State.setup
    { hand := [foolishBurial, galaxySerpent], monsters := [unifloraMysticalBeastOfTheForest.toMonster],
      deck := [firewingPegasus, summonedSkull], extra := [redDragonArchfiend, orientDragon] }
    { lp, monsters := [dunamesDarkWitch.toMonster] }

theorem puzzle889_line :
    (puzzle889 1200).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [],
      .pass, .pass, .ignite 0 [0] none, .pass, .pass, .choose (some (.gy 0 false)), .extraSummon 0 [0, 1] false,
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle889_wins : (puzzle889 1200).Wins := by win_search

theorem puzzle889_lp1201 : ¬ (puzzle889 1201).Wins := by no_win_search

/-- 森之圣兽 绿叶独角兽：自己墓地的怪兽只有兽族的场合，把自己解放，从手卡·墓地特殊召唤 1 只其他的兽族怪兽，那只怪兽这个回合不能攻击。墓地有魔法卡没有关系，1 只怪兽也没有就不行；对方连锁把墓地的兽族怪兽除外也照样处理 -/
theorem puzzle889_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let i := fun (j : Nat) => [Action.choose (some (.hand j false))];
    let k := unifloraMysticalBeastOfTheForest; let y := axeRaider.toMonster; let a := firewingPegasus;
    let w := [Action.ignite 0 [0] none] ++ p; let q := fun j => [Action.choose (some (.gy j false))];
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, monsters := [k.toMonster], spellTraps := [v] }
        { hand := [dDCrow], monsters := [y], spellTraps := [v] };
    [see (s [a] [greatAngus]) (w ++ i 0), see (s [] [a]) (w ++ q 0), see (s [a] []) w,
      see (s [a] [greatAngus, hyo]) w, see (s [a] [greatAngus, hinotama]) (w ++ i 0), see (s [a] [hinotama]) w,
      see (s [axeRaider] [k]) w, see (s [] [a]) (w ++ q 1),
      see (s [a] [greatAngus]) (w ++ i 0 ++ b ++ [.attack 0 (some 0)]),
      see (s [a] [greatAngus]) ([.ignite 0 [0] none, .activate 0 (some (.grave .mine 0))] ++ p ++ i 0)] =
    [some ([["火翼飞马"], ["巨斧袭击者"], ["大型肉畜", "森之圣兽 绿叶独角兽"], [], [], ["D.D.乌鸦"]], [[8000, 8000], [2250], [1700]]),
      some ([["火翼飞马"], ["巨斧袭击者"], ["森之圣兽 绿叶独角兽"], [], [], ["D.D.乌鸦"]], [[8000, 8000], [2250], [1700]]), none,
      none, some ([["火翼飞马"], ["巨斧袭击者"], ["大型肉畜", "火球", "森之圣兽 绿叶独角兽"], [], [], ["D.D.乌鸦"]], [[8000, 8000],
      [2250], [1700]]), none, none, none, none, some ([["火翼飞马"], ["巨斧袭击者"], ["森之圣兽 绿叶独角兽"], ["D.D.乌鸦"], [], []],
      [[8000, 8000], [2250], [1700]])] := by decide +kernel

/-- 毒蛇苏生：自己墓地的怪兽只有爬虫类族的场合，自己墓地 1 只调整以外的怪兽特殊召唤，可以攻击；墓地有其他种族的怪兽、选调整都不行，墓地有魔法卡没有关系 -/
theorem puzzle889_viper_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let b := [Action.toBattle] ++ p;
    let k := vipersRebirth; let y := axeRaider.toMonster; let a := gagagigo; let e := gogigaGagagigo;
    let x := fun j => [Action.activate 0 (some (.grave .mine j))];
    let s := fun (g : List Card) (t : List SetCard) => State.setup
      { hand := [k], grave := g, spellTraps := t } { monsters := [y], spellTraps := [v] };
    [see (s [a, e] [v]) (x 1 ++ p), see (s [a, hyo] [v]) (x 0), see (s [a, hinotama] [v]) (x 0 ++ p),
      see (s [a, xSaberPalomuro] [v]) (x 1), see (s [a] [v]) (x 0 ++ p ++ b ++ [.attack 0 (some 0)] ++ p ++ p),
      see (s [a, hinotama] [v]) (x 1)] =
    [some ([["巨歧蜥·魔蜥义豪"], ["巨斧袭击者"], ["魔蜥义豪", "毒蛇苏生"], []], [[8000, 8000], [2950], [1700]]), none,
      some ([["魔蜥义豪"], ["巨斧袭击者"], ["火球", "毒蛇苏生"], []], [[8000, 8000], [1850], [1700]]), none, some ([["魔蜥义豪"],
      [], ["毒蛇苏生"], ["巨斧袭击者"]], [[8000, 7850], [1850], []]), none] := by decide +kernel

/-! ## 残局 890：操纵死灵的傀儡师

自己手卡有操纵死灵的傀儡师（攻 0，6 星；上级召唤时，支付 2000 基本分，自己墓地 2 只恶魔族怪兽特殊召唤，那些怪兽这个回合不能攻击），场上有红莲共鸣者（攻 600，2 星调整），墓地有恶魔召唤（攻 2500，
6 星）和恶魔士兵（攻 1900，4 星），额外卡组有红莲魔龙（攻 3000，8 星）、东方龙（攻 2300，6 星）和巡死神 收割者（6 阶；攻击力是双方墓地的暗属性怪兽数量×200）。对方场上有钻石龙（攻 2100）。

叫回来的怪兽不能攻击，但是可以当素材。把刚解放的红莲共鸣者也叫回来，和傀儡师一起同调召唤红莲魔龙：900。 -/

def puzzle890 (lp : Nat) : State :=
  State.setup
    { hand := [puppetMaster], monsters := [redResonator.toMonster], grave := [summonedSkull, archfiendSoldier],
      extra := [redDragonArchfiend, orientDragon, pilgrimReaper] }
    { lp, monsters := [hyozanryu.toMonster] }

theorem puzzle890_line :
    (puzzle890 900).isLethal [.summon 0 [0], .trigger 0 (some (.graves [0, 2] [])), .pass, .pass, .pass, .pass,
      .pass, .extraSummon 0 [0, 2] false, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle890_wins : (puzzle890 900).Wins := by win_search

theorem puzzle890_lp901 : ¬ (puzzle890 901).Wins := by no_win_search

/-- 魔龙将 迪亚波利卡：其他的恶魔族怪兽被效果送去自己墓地的场合（从场上、从卡组都算），从手卡·墓地特殊召唤，离场的时候除外；为召唤而解放的、其他种族的、同名卡都不行。被效果送去墓地的场合，
自己墓地 1 只其他的恶魔族怪兽加入手卡。1 回合只能用这个卡名的 1 个效果、1 次 -/
theorem puzzle890_diabolica_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let o := fun (i : Nat) => [Action.activate 0 (some (.monster .mine i))] ++ p;
    let k := diabolicaTheDraconiqueGeneral; let y := axeRaider.toMonster; let a := archfiendSoldier;
    let q := offeringsToTheDoomed; let f := foolishBurial; let r := [Action.trigger 0 none] ++ p;
    let t := fun i => [Action.trigger 0 (some (.grave .mine i))]; let m := a.toMonster;
    let s := fun (h g : List Card) (a0 : List Monster) => State.setup
      { hand := h, grave := g, monsters := a0, deck := [a, k, hyo], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] }; let w := fun i => [Action.activate 0 none] ++ p ++ c i;
    [see (s [q, k] [] [m]) (o 0 ++ r), see (s [q] [k] [m]) (o 0 ++ r), see (s [q, k] [] [hyo.toMonster]) (o 0 ++ r),
      see (s [q, k] [] [k.toMonster]) (o 0 ++ r), see (s [f] [a, hyo] []) (w 1 ++ t 0 ++ p),
      see (s [f] [a, hyo] []) (w 1 ++ t 1),
      see (s [q, k, q] [] [m]) (o 0 ++ r ++ o 0),
      see (s [q, k, f] [a] [m]) (o 0 ++ r ++ [.activate 0 none] ++ p ++ c 1 ++ t 0),
      see (s [summonedSkull, k] [] [m]) ([.summon 0 [0]] ++ r), see (s [f, k] [] []) (w 0 ++ r)] =
    [some ([["魔龙将 迪亚波利卡"], ["巨斧袭击者"], ["恶魔士兵", "给死者的供物"], [], [], [], [], []], [[8000, 8000], [2300], [1700]]),
      some ([["魔龙将 迪亚波利卡"], ["巨斧袭击者"], ["恶魔士兵", "给死者的供物"], [], [], [], [], []], [[8000, 8000], [2300], [1700]]),
      none, none, some ([[], ["巨斧袭击者"], ["冰", "魔龙将 迪亚波利卡", "愚蠢的埋葬"], [], ["恶魔士兵"], [], [], []], [[8000, 8000],
      [], [1700]]), none, some ([[], ["巨斧袭击者"], ["恶魔士兵", "给死者的供物", "给死者的供物"], [], [], [], ["魔龙将 迪亚波利卡"], []],
      [[8000, 8000], [], [1700]]), none, none, some ([["魔龙将 迪亚波利卡"], ["巨斧袭击者"], ["恶魔士兵", "愚蠢的埋葬"], [], [], [],
      [], []], [[8000, 8000], [2300], [1700]])] := by decide +kernel

/-- 操纵死灵的傀儡师：上级召唤时，支付 2000 基本分，自己墓地 2 只恶魔族怪兽特殊召唤，那些怪兽这个回合不能攻击；只选 1 只、选其他种族的、基本分不够 2000、空位不够 2 个都不行。对方连锁把其中 1 只除外的话，
剩下的 1 只仍然特殊召唤 -/
theorem puzzle890_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let x := fun (l m : List Nat) => some (Target.graves l m);
    let b := [Action.toBattle] ++ p;
    let k := puppetMaster; let y := axeRaider.toMonster; let a := summonedSkull; let e := archfiendSoldier;
    let t := fun l => [Action.trigger 0 (x l [])]; let w := [Action.summon 0 [0]];
    let s := fun (l : Nat) (g : List Card) (m : List Monster) => State.setup
      { lp := l, hand := [k], grave := g, monsters := [hyo.toMonster] ++ m, spellTraps := [v] }
        { hand := [dDCrow], monsters := [y], spellTraps := [v] };
    [see (s 8000 [a, e] []) (w ++ t [0, 1] ++ p), see (s 8000 [a, e] []) (w ++ t [0]),
      see (s 8000 [a, e] []) (w ++ t [0, 2]), see (s 1900 [a, e] []) (w ++ t [0, 1]),
      see (s 8000 [a, e] [y, y, y]) (w ++ t [0, 1]), see (s 8000 [a, e] [y, y]) (w ++ t [0, 1] ++ p),
      see (s 8000 [a, e] []) (w ++ t [0, 1] ++ p ++ b ++ [.attack 1 (some 0)]),
      see (s 8000 [a, e] []) (w ++ t [0, 1] ++ [.activate 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["操纵死灵的傀儡师", "恶魔召唤", "恶魔士兵"], ["巨斧袭击者"], ["冰"], []], [[6000, 8000], [0, 2500, 1900], [1700]]), none,
      none, none, none, some ([["巨斧袭击者", "巨斧袭击者", "操纵死灵的傀儡师", "恶魔召唤", "恶魔士兵"], ["巨斧袭击者"], ["冰"], []], [[6000,
      8000], [1700, 1700, 0, 2500, 1900], [1700]]), none, some ([["操纵死灵的傀儡师", "恶魔士兵"], ["巨斧袭击者"], ["冰"],
      ["D.D.乌鸦"]], [[6000, 8000], [0, 1900], [1700]])] := by decide +kernel

/-- 圆唤妖精 蘑菇圈：召唤·特殊召唤的场合，丢弃 1 张手卡，从卡组把 1 只其他的昆虫族·植物族调整加入手卡，没有手卡可以丢弃就不行。在墓地的时候，植物族同调怪兽特殊召唤的场合，把自己特殊召唤，其他种族的同调怪兽不行 -/
theorem puzzle890_mushroom_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.hand, t.opp.hand, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := cyclosTheCircularSprite; let y := axeRaider.toMonster; let a := naturiaCosmobeet;
    let e := periallisEmpressOfBlossoms; let t := fun i => [Action.trigger 0 none [i]] ++ p;
    let w := [Action.summon 0 []];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, deck := [a, k, hyo, roseGirl],
        extra := [e, magicalAndroid], spellTraps := [v] }
      { monsters := [y], spellTraps := [v] }; let q := fun i l => [Action.extraSummon i l false .main];
    [see (s [k, hyo] [] []) (w ++ t 0 ++ c 0), see (s [k, hyo] [] []) (w ++ t 0 ++ c 3),
      see (s [k, hyo] [] []) (w ++ t 0 ++ c 1), see (s [k, hyo] [] []) (w ++ t 0 ++ c 2),
      see (s [k] [] []) (w ++ [.trigger 0 none]),
      see (s [] [k] [roseGirl.toMonster, beanSoldier.toMonster]) (q 0 [0, 1] ++ [.trigger 0 none] ++ p),
      see (s [] [k] [roseGirl.toMonster, manEater.toMonster]) (q 1 [0, 1] ++ [.trigger 0 none])] =
    [some ([["圆唤妖精 蘑菇圈"], ["巨斧袭击者"], ["冰"], [], ["自然甜菜菊"], [], [], []], [[8000, 8000], [1000], [1700]]),
      some ([["圆唤妖精 蘑菇圈"], ["巨斧袭击者"], ["冰"], [], ["蔷薇少女"], [], [], []], [[8000, 8000], [1000], [1700]]), none,
      none, none, some ([["璎珞帝华-帝王贝母", "圆唤妖精 蘑菇圈"], ["巨斧袭击者"], ["蔷薇少女", "豌豆战士"], [], [], [], [], []], [[8000,
      8000], [2000, 1000], [1700]]), none] := by decide +kernel

/-- 模仿黏土：对方场上有怪兽存在的场合，自己场上 1 只 2 星以下的表侧守备表示怪兽，从卡组把它的 1 只同名怪兽守备表示特殊召唤，离场的时候除外；攻击表示的、里侧表示的、3 星的、卡组没有同名怪兽的都不行。
对方连锁让它离场的话就不特殊召唤了，1 回合只能发动 1 张 -/
theorem puzzle890_clay_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet;
    let k := mimiclay; let y := axeRaider.toMonster; let a := goukiIronClaw; let e := skullServant;
    let w := fun i => [Action.activate 0 (some (.monster .mine i))];
    let d := fun i => [Action.choose (some (.deck i true))]; let q := offeringsToTheDoomed;
    let s := fun (h : List Card) (m n : List Monster) => State.setup
      { hand := h, monsters := m, deck := [a, e, hyo], spellTraps := [v] }
      { monsters := n, spellTraps := [v] };
      let m := a.toMonster .defense; let n := e.toMonster .defense;
    [see (s [k] [m] [y]) (w 0 ++ p ++ d 0), see (s [k] [m, n] [y]) (w 1 ++ p ++ d 1),
      see (s [k] [m, n] [y]) (w 1 ++ p ++ d 0), see (s [k] [m] []) (w 0), see (s [k] [a.toMonster] [y]) (w 0),
      see (s [k] [a.toMonster .faceDown] [y]) (w 0),
      see (s [k] [hyo.toMonster .defense] [y]) (w 0), see (s [k] [petitDragon.toMonster .defense] [y]) (w 0),
      see (s [k, q] [m] [y]) (w 0 ++ p ++ d 0 ++ [.activate 0 (some (.monster .mine 1))] ++ p),
      see (s [k, q] [m] [y]) (w 0 ++ [.pass, .activateSet 0 (some (.monster .mine 0))] ++ p),
      see (s [k, k] [m] [y]) (w 0 ++ p ++ d 0 ++ w 0)] =
    [some ([["刚鬼 铁爪手", "刚鬼 铁爪手"], ["巨斧袭击者"], ["模仿黏土"], [], [], []], [[8000, 8000], [1000, 1000], [1700], [0,
      0]]), some ([["刚鬼 铁爪手", "白骨", "白骨"], ["巨斧袭击者"], ["模仿黏土"], [], [], []], [[8000, 8000], [1000, 300, 300],
      [1700], [0, 0, 0]]), none, none, none, none, none, none, some ([["刚鬼 铁爪手"], ["巨斧袭击者"], ["模仿黏土", "给死者的供物"],
      [], ["刚鬼 铁爪手"], []], [[8000, 8000], [1000], [1700], [0]]), some ([[], ["巨斧袭击者"], ["强制脱出装置", "模仿黏土"], [],
      [], []], [[8000, 8000], [], [1700], []]), none] := by decide +kernel

/-! ## 残局 891：爆炎集合体 地球之魂、食魂者 巴祖

自己手卡有食魂者 巴祖（攻 1600；把自己墓地最多 3 只怪兽除外，攻击力上升除外的数量×300，1 回合 1 次），场上有爆炎集合体 地球之魂（攻 2000；把自己场上最多 2 只其他的炎族怪兽解放，攻击力上升解放的数量×1000；
攻击守备表示的怪兽时造成贯穿伤害）和史汀（攻 600，炎族），墓地有冰和小龙。对方场上有守备表示的岩石巨兵（守 2000）。

先把史汀解放，它送去墓地以后正好凑齐 3 只给食魂者 巴祖除外。贯穿 3000 - 2000，食魂者 巴祖直接攻击 1600 + 900：1000 + 2500。 -/

def puzzle891 (lp : Nat) : State :=
  State.setup
    { hand := [bazooTheSoulEater], grave := [hyo, petitDragon],
      monsters := [gaiaSoulTheCombustibleCollective.toMonster, hinotamaSoul.toMonster] }
    { lp, monsters := [giantSoldierOfStone.toMonster .defense] }

theorem puzzle891_line :
    (puzzle891 3500).isLethal [.summon 0 [], .pass, .pass, .ignite 0 [4] none, .pass, .pass,
      .ignite 1 [3, 7, 11] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle891_wins : (puzzle891 3500).Wins := by win_search

theorem puzzle891_lp3501 : ¬ (puzzle891 3501).Wins := by no_win_search

/-- 爆炎集合体 地球之魂：把自己场上最多 2 只其他的炎族怪兽解放，攻击力上升解放的数量×1000，1 回合 1 次。里侧表示的炎族怪兽也可以，其他种族的、自己、3 只都不行，1 只也不解放不行。对方连锁让它离场的话，
解放的怪兽就白费了 -/
theorem puzzle891_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := gaiaSoulTheCombustibleCollective; let a := hinotamaSoul; let e := flameDancer;
    let r := twinHeadedFireDragon;
    let s := fun (l : List Monster) => State.setup
      { monsters := [k.toMonster] ++ l, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
      let f := a.toMonster .faceDown;
    let u := fun l => [Action.ignite 0 l none];
    [see (s [a.toMonster, e.toMonster, y]) (u [4] ++ p), see (s [a.toMonster, e.toMonster, y]) (u [4, 8] ++ p),
      see (s [a.toMonster, e.toMonster, r.toMonster]) (u [4, 8, 12]),
      see (s [a.toMonster, e.toMonster, y]) (u [4, 12]),
      see (s [a.toMonster]) (u [0]), see (s [a.toMonster]) (u []), see (s [f]) (u [4] ++ p),
      see (s [a.toMonster, e.toMonster]) (u [4] ++ p ++ u [4]),
      see (s [a.toMonster]) (u [4] ++ [.pass, .activateSet 0 (some (.monster .mine 0))] ++ p)] =
    [some ([["爆炎集合体 地球之魂", "火焰舞者", "巨斧袭击者"], ["巨斧袭击者"], ["史汀"], []], [[8000, 8000], [3000, 550, 1700], [1700]]),
      some ([["爆炎集合体 地球之魂", "巨斧袭击者"], ["巨斧袭击者"], ["史汀", "火焰舞者"], []], [[8000, 8000], [4000, 1700], [1700]]),
      none, none, none, none, some ([["爆炎集合体 地球之魂"], ["巨斧袭击者"], ["史汀"], []], [[8000, 8000], [3000], [1700]]),
      none, some ([[], ["巨斧袭击者"], ["史汀", "强制脱出装置"], []], [[8000, 8000], [], [1700]])] := by decide +kernel

/-- 食魂者 巴祖：把自己墓地最多 3 只怪兽除外，攻击力上升除外的数量×300，1 回合 1 次；4 只不行，魔法卡不行，1 只也不除外不行 -/
theorem puzzle891_bazoo_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.grave, t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := bazooTheSoulEater; let a := hyo; let e := petitDragon; let o := opticlops;
    let s := fun (g : List Card) => State.setup
      { monsters := [k.toMonster], grave := g, spellTraps := [v] }
        { monsters := [y], grave := [a], spellTraps := [v] };
    let u := fun l => [Action.ignite 0 l none];
    [see (s [a, e, o, a]) (u [3] ++ p), see (s [a, e, o, a]) (u [3, 7, 11] ++ p),
      see (s [a, e, o, a]) (u [3, 7, 11, 15]), see (s [a, hinotama, o]) (u [3, 11] ++ p),
      see (s [a, hinotama, o]) (u [3, 7]),
      see (s [a]) (u []), see (s []) (u [3]), see (s [a, e]) (u [3] ++ p ++ u [3])] =
    [some ([["小龙", "红色独眼巨人", "冰"], ["冰"], ["冰"], []], [[8000, 8000], [1900], [1700]]), some ([["冰"], ["冰"],
      ["冰", "小龙", "红色独眼巨人"], []], [[8000, 8000], [2500], [1700]]), none, some ([["火球"], ["冰"], ["冰", "红色独眼巨人"],
      []], [[8000, 8000], [2200], [1700]]), none, none, none, none] := by decide +kernel

/-- 光天使 天剑：把手卡 1 只「光天使」怪兽送去墓地，攻击力上升那只怪兽的原本攻击力，1 回合 1 次；2 只不行，其他的怪兽不行，同名卡可以 -/
theorem puzzle891_sword_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.opp.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := starSeraphSword; let a := starSeraphSage; let e := starSeraphScout;
    let s := fun (h : List Card) => State.setup
      { hand := h, monsters := [k.toMonster], spellTraps := [v] } { monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.ignite 0 l none];
    [see (s [a, e]) (u [0] ++ p), see (s [a, e]) (u [1] ++ p), see (s [a, e]) (u [0, 1]),
      see (s [opticlops, a]) (u [0]), see (s [a, e]) (u [0] ++ p ++ u [0]), see (s [k]) (u [0] ++ p)] =
    [some ([["光天使 天翼"], [], ["光天使 天书"], []], [[8000, 8000], [3000], [1700]]), some ([["光天使 天书"], [], ["光天使 天翼"],
      []], [[8000, 8000], [2600], [1700]]), none, none, none, some ([[], [], ["光天使 天剑"], []], [[8000, 8000],
      [2800], [1700]])] := by decide +kernel

/-! ## 残局 892：刚鬼 固定眼镜蛇

自己场上有刚鬼 固定眼镜蛇（攻 1600；把自己场上 1 只「刚鬼」怪兽解放，自己场上 1 只「刚鬼」怪兽的攻击力上升那只怪兽的原本攻击力，1 回合 1 次，战斗阶段也能发动）、刚鬼 过肩摔霸王龙（攻 1800）和刚鬼 闪光斧踢蝎
（攻 2300）。对方场上有巨斧袭击者（攻 1700）。

过肩摔霸王龙破坏巨斧袭击者，闪光斧踢蝎先直接攻击，攻击完了再解放它让固定眼镜蛇上升：100 + 2300 + 3900。 -/

def puzzle892 (lp : Nat) : State :=
  State.setup
    { monsters := [goukiTwistcobra.toMonster, goukiSuprex.toMonster, goukiRiscorpio.toMonster] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle892_line :
    (puzzle892 6300).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass, .quick 0 (some (.monster .mine 0)) [2], .pass, .pass, .pass,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle892_wins : (puzzle892 6300).Wins := by win_search

theorem puzzle892_lp6301 : ¬ (puzzle892 6301).Wins := by no_win_search

/-- 宝石骑士·红玉：把自己场上 1 只其他的表侧表示的「宝石」怪兽解放，攻击力上升那只怪兽的攻击力，1 回合 1 次。看的是解放的时候的攻击力，用突进上升过的也算。守备表示的可以，里侧表示的、其他的怪兽、自己、2 只都不行 -/
theorem puzzle892_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let n := fun (i : Nat) => some (Target.monster .mine i);
    let k := special gemKnightRuby.toMonster .extra; let a := gemKnightAlexandrite; let e := gemArmadillo;
    let q := rushRecklessly;
    let s := fun (h : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := [k] ++ l, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.ignite 0 l none];
    [see (s [] [a.toMonster, y]) (u [1] ++ p), see (s [] [e.toMonster, y]) (u [1] ++ p),
      see (s [q] [a.toMonster]) ([.activate 0 (n 1)] ++ p ++ u [1] ++ p), see (s [] [a.toMonster, y]) (u [2]),
      see (s [] [a.toMonster]) (u [0]),
      see (s [] [a.toMonster .faceDown]) (u [1]), see (s [] [a.toMonster .defense]) (u [1] ++ p),
      see (s [] [a.toMonster, e.toMonster]) (u [1] ++ p ++ u [1]), see (s [] [a.toMonster, e.toMonster]) (u [1, 2])] =
    [some ([["宝石骑士·红玉", "巨斧袭击者"], ["巨斧袭击者"], ["宝石骑士·紫翠"], []], [[8000, 8000], [4300, 1700], [1700]]),
      some ([["宝石骑士·红玉", "巨斧袭击者"], ["巨斧袭击者"], ["宝石犰狳"], []], [[8000, 8000], [4200, 1700], [1700]]),
      some ([["宝石骑士·红玉"], ["巨斧袭击者"], ["突进", "宝石骑士·紫翠"], []], [[8000, 8000], [5000], [1700]]), none, none, none,
      some ([["宝石骑士·红玉"], ["巨斧袭击者"], ["宝石骑士·紫翠"], []], [[8000, 8000], [4300], [1700]]), none, none] := by decide +kernel

/-- 元素英雄 地球侠：把自己场上 1 只其他的表侧表示的「元素英雄」怪兽解放，攻击力上升那只怪兽的攻击力，1 回合可以用几次；用突进上升过的也算，里侧表示的、其他的怪兽、自己不行 -/
theorem puzzle892_terra_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let n := fun (i : Nat) => some (Target.monster .mine i);
    let k := special elementalHEROTerraFirma.toMonster .extra; let a := elementalHEROSparkman;
    let e := elementalHEROClayman; let q := rushRecklessly;
    let s := fun (h : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := [k] ++ l, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.ignite 0 l none];
    [see (s [] [a.toMonster, e.toMonster, y]) (u [1] ++ p),
      see (s [] [a.toMonster, e.toMonster, y]) (u [1] ++ p ++ u [1] ++ p),
      see (s [q] [a.toMonster]) ([.activate 0 (n 1)] ++ p ++ u [1] ++ p), see (s [] [a.toMonster, y]) (u [2]),
      see (s [] [a.toMonster]) (u [0]), see (s [] [a.toMonster .faceDown]) (u [1])] =
    [some ([["元素英雄 地球侠", "元素英雄 黏土侠", "巨斧袭击者"], ["巨斧袭击者"], ["元素英雄 电光侠"], []], [[8000, 8000], [4100, 800, 1700],
      [1700]]), some ([["元素英雄 地球侠", "巨斧袭击者"], ["巨斧袭击者"], ["元素英雄 电光侠", "元素英雄 黏土侠"], []], [[8000, 8000], [4900,
      1700], [1700]]), some ([["元素英雄 地球侠"], ["巨斧袭击者"], ["突进", "元素英雄 电光侠"], []], [[8000, 8000], [4800], [1700]]),
      none, none, none] := by decide +kernel

/-- 刚鬼 固定眼镜蛇：把自己场上 1 只「刚鬼」怪兽解放，自己场上 1 只「刚鬼」怪兽的攻击力上升那只怪兽的原本攻击力。可以解放自己让别的「刚鬼」怪兽上升，战斗阶段也能发动；解放的怪兽不能当对象，其他的怪兽不能当代价、
不能当对象。1 回合只能用这个卡名的这个效果 1 次 -/
theorem puzzle892_gouki_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let n := fun (i : Nat) => some (Target.monster .mine i);
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := goukiTwistcobra; let a := goukiSuprex; let e := goukiRiscorpio;
    let s := fun (l : List Monster) => State.setup
      { monsters := [k.toMonster] ++ l, deck := [k, goukiHeadbatt], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] };
    let u := fun l i => [Action.quick 0 (n i) l]; let b := [Action.toBattle] ++ p;
    [see (s [a.toMonster, e.toMonster]) (u [1] 1 ++ p),
      see (s [a.toMonster, e.toMonster]) (u [0] 0 ++ p ++ [.trigger 0 none] ++ p ++ c 1),
      see (s [a.toMonster, y]) (u [2] 1), see (s [a.toMonster, y]) (u [1] 1), see (s [a.toMonster]) (u [1] 0 ++ p),
      see (s [a.toMonster]) (u [1] 1), see (s [a.toMonster, e.toMonster]) (u [1] 1 ++ p ++ [.pass] ++ p ++ u [1] 0),
      see (s [a.toMonster, e.toMonster]) (b ++ [.attack 1 (some 0)] ++ u [0] 0 ++ p ++ [.trigger 0 none]
        ++ p ++ c 1 ++ p),
      see (s [a.toMonster, k.toMonster]) (u [1] 0 ++ p ++ [.pass] ++ p ++ [.quick 1 (n 0) [0]])] =
    [some ([["刚鬼 固定眼镜蛇", "刚鬼 闪光斧踢蝎"], ["巨斧袭击者"], [], [], ["刚鬼 过肩摔霸王龙"], []], [[8000, 8000], [1600, 4100],
      [1700]]), some ([["刚鬼 过肩摔霸王龙", "刚鬼 闪光斧踢蝎"], ["巨斧袭击者"], ["刚鬼 头锤蝙蝠"], [], ["刚鬼 固定眼镜蛇"], []], [[8000, 8000],
      [3400, 2300], [1700]]), none, none, some ([["刚鬼 固定眼镜蛇"], ["巨斧袭击者"], [], [], ["刚鬼 过肩摔霸王龙"], []], [[8000,
      8000], [3400], [1700]]), none, none, some ([["刚鬼 过肩摔霸王龙", "刚鬼 闪光斧踢蝎"], [], ["刚鬼 头锤蝙蝠"], [], ["刚鬼 固定眼镜蛇"],
      ["巨斧袭击者"]], [[8000, 6300], [3400, 2300], []]), none] := by decide +kernel

/-! ## 残局 893：假面英雄 光牙

自己场上有假面英雄 光牙（攻 2500；攻击力上升对方场上的怪兽数量×500；把自己墓地 1 只「英雄」怪兽除外，场上 1 只表侧表示怪兽的攻击力下降那只怪兽的攻击力，1 回合 1 次）和恶魔召唤（攻 2500），
墓地有元素英雄 电光侠（攻 1600）和元素英雄 新宇侠（攻 2500）。对方场上有宇宙女王（攻 2900）和巨斧袭击者（攻 1700）。

除外新宇侠，宇宙女王只剩 400。光牙要在对方还有 2 只怪兽的时候先攻击：3500 - 400 = 3100，恶魔召唤再打巨斧袭击者：800。 -/

def puzzle893 (lp : Nat) : State :=
  State.setup
    { monsters := [{ maskedHEROKoga.toMonster with sp := some .extra }, summonedSkull.toMonster],
      grave := [elementalHEROSparkman, elementalHERONeos] }
    { lp, monsters := [cosmoQueen.toMonster, axeRaider.toMonster] }

theorem puzzle893_line :
    (puzzle893 3900).isLethal [.quick 0 (some (.monster .opp 0)) [1], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle893_wins : (puzzle893 3900).Wins := by win_search

theorem puzzle893_lp3901 : ¬ (puzzle893 3901).Wins := by no_win_search

/-- 废品狂战士：把自己墓地 1 只「废品」怪兽除外，对方场上 1 只表侧表示的怪兽的攻击力下降除外的怪兽的攻击力，1 回合可以用几次，最低是 0。其他的怪兽不能当代价，一次除外 2 只不行，不能选自己的怪兽和里侧表示的怪兽。
向守备表示怪兽攻击的话，伤害步骤开始时把那只怪兽破坏，攻击表示的不会 -/
theorem puzzle893_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i); let n := fun (i : Nat) => some (Target.monster .mine i);
    let k := special junkBerserker.toMonster .extra; let a := junkBlader; let e := junkSynchron;
    let o := summonedSkull.toMonster;
    let s := fun (g : List Card) (l : List Monster) => State.setup
      { monsters := [k], grave := g, spellTraps := [v] } { monsters := l, spellTraps := [v] };
    let u := fun l i => [Action.ignite 0 l (m i)]; let b := [Action.toBattle] ++ p;
    let w := [Action.attack 0 (some 0)] ++ p;
    [see (s [a, e, hyo] [o, y]) (u [0] 0 ++ p), see (s [a, e, hyo] [o, y]) (u [0] 0 ++ p ++ u [0] 0 ++ p),
      see (s [a, e, hyo] [o, y]) (u [2] 0), see (s [a, e] [summonedSkull.toMonster .defense, y]) (u [0, 1] 0),
      see (s [a] [y]) [.ignite 0 [0] (n 0)],
      see (s [a] [summonedSkull.toMonster .faceDown]) (u [0] 0),
      see (s [a] [giantSoldierOfStone.toMonster .defense]) (b ++ w ++ [.trigger 0 none] ++ p),
      see (s [a] [y]) (b ++ w ++ [.trigger 0 none])] =
    [some ([["废品狂战士"], ["恶魔召唤", "巨斧袭击者"], ["废品同调士", "冰"], [], ["废品剑士"], []], [[8000, 8000], [2700], [700,
      1700]]), some ([["废品狂战士"], ["恶魔召唤", "巨斧袭击者"], ["冰"], [], ["废品剑士", "废品同调士"], []], [[8000, 8000], [2700],
      [0, 1700]]), none, none, none, none, some ([["废品狂战士"], [], ["废品剑士"], ["岩石巨兵"], [], []], [[8000, 8000],
      [2700], []]), none] := by decide +kernel

/-- 假面英雄 光牙：把自己墓地 1 只「英雄」怪兽除外，场上 1 只表侧表示怪兽的攻击力下降除外的怪兽的攻击力，1 回合 1 次，自己的怪兽也能选，战斗阶段也能发动；其他的怪兽不能当代价，不能选里侧表示的怪兽。
这张卡的攻击力上升对方场上的怪兽数量×500 -/
theorem puzzle893_koga_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i); let n := fun (i : Nat) => some (Target.monster .mine i);
    let k := special maskedHEROKoga.toMonster .extra; let a := elementalHEROSparkman; let e := elementalHERONeos;
    let o := summonedSkull.toMonster;
    let s := fun (g : List Card) (l : List Monster) => State.setup
      { monsters := [k], grave := g, spellTraps := [v] } { monsters := l, spellTraps := [v] };
    let u := fun l i => [Action.quick 0 (m i) l]; let b := [Action.toBattle] ++ p;
    [see (s [a, e, hyo] [o, y]) (u [0] 0 ++ p), see (s [a, e, hyo] [o, y]) (u [1] 0 ++ p),
      see (s [a, e, hyo] [o]) (u [2] 0), see (s [a, e] [o]) (u [0] 0 ++ p ++ u [0] 0),
      see (s [a, e] [o]) ([.quick 0 (n 0) [0]] ++ p),
      see (s [a] [o]) (b ++ [.attack 0 (some 0)] ++ u [0] 0 ++ p ++ p),
      see (s [a] [summonedSkull.toMonster .faceDown]) (u [0] 0)] =
    [some ([["假面英雄 光牙"], ["恶魔召唤", "巨斧袭击者"], ["元素英雄 新宇侠", "冰"], [], ["元素英雄 电光侠"], []], [[8000, 8000], [3500],
      [900, 1700]]), some ([["假面英雄 光牙"], ["恶魔召唤", "巨斧袭击者"], ["元素英雄 电光侠", "冰"], [], ["元素英雄 新宇侠"], []], [[8000,
      8000], [3500], [0, 1700]]), none, none, some ([["假面英雄 光牙"], ["恶魔召唤"], ["元素英雄 新宇侠"], [], ["元素英雄 电光侠"], []],
      [[8000, 8000], [1400], [2500]]), some ([["假面英雄 光牙"], [], [], ["恶魔召唤"], ["元素英雄 电光侠"], []], [[8000, 5900],
      [2500], []]), none] := by decide +kernel

/-- 奇策：丢弃手卡 1 只怪兽，场上 1 只表侧表示怪兽的攻击力下降那只怪兽的攻击力，最低是 0，自己的怪兽也能选。丢弃魔法卡、攻击力 0 的怪兽、2 只怪兽都不行，不能选里侧表示的怪兽 -/
theorem puzzle893_nitwit_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.opp.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i); let n := fun (i : Nat) => some (Target.monster .mine i);
    let k := nitwitOutwit; let a := opticlops; let o := summonedSkull.toMonster;
    let s := fun (h : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := [y], spellTraps := [k.toSet, v] } { monsters := l, spellTraps := [v] };
    let u := fun l i => [Action.activateSet 0 (m i) l];
    [see (s [a, hinotama] [o]) (u [0] 0 ++ p), see (s [a, hinotama] [o]) (u [1] 0), see (s [wannabee] [o]) (u [0] 0),
      see (s [a, a] [o]) (u [0, 1] 0), see (s [a] [o]) ([.activateSet 0 (n 0) [0]] ++ p),
      see (s [a] [summonedSkull.toMonster .faceDown]) (u [0] 0), see (s [cosmoQueen] [o, y]) (u [0] 0 ++ p)] =
    [some ([["火球"], [], ["红色独眼巨人", "奇策"], []], [[8000, 8000], [1700], [700]]), none, none, none, some ([[], [],
      ["红色独眼巨人", "奇策"], []], [[8000, 8000], [0], [2500]]), none, some ([[], [], ["宇宙女王", "奇策"], []], [[8000,
      8000], [1700], [0, 1700]])] := by decide +kernel

/-- 咒念的化身 衔尾蛇：把自己场上 1 只怪兽解放（自己、里侧表示的也可以），对方场上全部表侧表示怪兽的攻击力·守备力下降那只怪兽的原本攻击力，之后还在场上的话再下降 300；攻击力 0 的怪兽不能当代价，
对方场上没有表侧表示怪兽不能发动。把自己场上 1 只爬虫类族怪兽解放，可以从手卡特殊召唤。1 回合各能用 1 次 -/
theorem puzzle893_urubonus_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := urubonusTheAvatarOfMalice; let a := wormErokin; let o := summonedSkull.toMonster;
    let z := cannonSoldier.toMonster;
    let s := fun (h : List Card) (l e : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [v] } { monsters := e, spellTraps := [v] };
    let u := fun l => [Action.ignite 0 l none]; let q := k.toMonster;
    [see (s [] [q, y] [o, z]) (u [4] ++ p), see (s [] [q, y] [o, z]) (u [0] ++ p),
      see (s [] [q, wannabee.toMonster] [o]) (u [4]), see (s [] [q, y] []) (u [4]),
      see (s [] [q, y] [summonedSkull.toMonster .faceDown]) (u [4]),
      see (s [] [q, y] [o, summonedSkull.toMonster .faceDown]) (u [4] ++ p),
      see (s [] [q, axeRaider.toMonster .faceDown] [o]) (u [4] ++ p), see (s [] [q, q, y] [o]) (u [8] ++ p ++ u [4]),
      see (s [k] [a.toMonster, y] [o]) ([.rise false 0 none [0]] ++ p),
      see (s [k] [a.toMonster, y] [o]) [.rise false 0 none [1]],
      see (s [k] [a.toMonster, y] [o]) ([.rise false 0 none [0]] ++ p ++ [.ignite 1 [0] none] ++ p)] =
    [some ([["咒念的化身 衔尾蛇"], ["恶魔召唤", "加农炮兵"], ["巨斧袭击者"], []], [[8000, 8000], [2000], [500, 0], [0, 0]]),
      some ([["巨斧袭击者"], ["恶魔召唤", "加农炮兵"], ["咒念的化身 衔尾蛇"], []], [[8000, 8000], [1700], [500, 0], [0, 0]]),
      none, none, none, some ([["咒念的化身 衔尾蛇"], ["恶魔召唤", "恶魔召唤"], ["巨斧袭击者"], []], [[8000, 8000], [2000], [500,
      2500], [0, 1200]]), some ([["咒念的化身 衔尾蛇"], ["恶魔召唤"], ["巨斧袭击者"], []], [[8000, 8000], [2000], [500],
      [0]]), none, some ([["巨斧袭击者", "咒念的化身 衔尾蛇"], ["恶魔召唤"], ["伊洛金异虫"], []], [[8000, 8000], [1700, 2000],
      [2200], [900]]), none, some ([["咒念的化身 衔尾蛇"], ["恶魔召唤"], ["伊洛金异虫", "巨斧袭击者"], []], [[8000, 8000], [2000],
      [500], [0]])] := by decide +kernel

/-- 星际仙踪-德尔塔穿梭机：从卡组把 1 只「星际仙踪」怪兽送去墓地，场上 1 只表侧表示怪兽的攻击力·守备力下降那只怪兽的等级×100，1 回合 1 次，自己的怪兽也能选；其他的怪兽、2 只都不行。被破坏送去墓地的场合，
把墓地的这张卡除外，从卡组特殊召唤 1 只 4 星以下的「星际仙踪」怪兽，8 星的不行 -/
theorem puzzle893_shuttle_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.defsOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i); let n := fun (i : Nat) => some (Target.monster .mine i);
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := kozmoDeltaShuttle; let a := kozmoDarkDestroyer; let e := kozmoFarmgirl; let o := summonedSkull.toMonster;
    let q := offeringsToTheDoomed;
    let s := fun (h : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := [k.toMonster], deck := [a, e, hyo], spellTraps := [v] }
        { monsters := l, spellTraps := [v] };
    let u := fun l i => [Action.ignite 0 l (m i)];
    [see (s [] [o, y]) (u [3] 0 ++ p), see (s [] [o, y]) (u [7] 1 ++ p), see (s [] [o, y]) (u [11] 0),
      see (s [] [o, y]) (u [3, 7] 0), see (s [] [o]) (u [3] 0 ++ p ++ u [3] 0),
      see (s [] [o]) ([.ignite 0 [3] (n 0)] ++ p),
      see (s [q] [o]) ([.activate 0 (n 0)] ++ p ++ [.trigger 0 none [0]] ++ p ++ c 1),
      see (s [q] [o]) ([.activate 0 (n 0)] ++ p ++ [.trigger 0 none [0]] ++ p ++ c 0)] =
    [some ([["星际仙踪-德尔塔穿梭机"], ["恶魔召唤", "巨斧袭击者"], ["星际仙踪-达克大弯刀号"], [], [], []], [[8000, 8000], [2000], [1700,
      1700], [400, 1150]]), some ([["星际仙踪-德尔塔穿梭机"], ["恶魔召唤", "巨斧袭击者"], ["星际仙踪-多萝塞尔"], [], [], []], [[8000,
      8000], [2000], [2500, 1400], [1200, 850]]), none, none, none, some ([["星际仙踪-德尔塔穿梭机"], ["恶魔召唤"],
      ["星际仙踪-达克大弯刀号"], [], [], []], [[8000, 8000], [1200], [2500], [1200]]), some ([["星际仙踪-多萝塞尔"], ["恶魔召唤"],
      ["给死者的供物"], [], ["星际仙踪-德尔塔穿梭机"], []], [[8000, 8000], [1500], [2500], [1200]]), none] := by decide +kernel

/-! ## 残局 894：城堡之门、暗黑俯冲轰炸机

自己场上有城堡之门（攻 0；攻击表示存在的场合，把自己场上 1 只 5 星以下的怪兽解放，给与对方那只怪兽的原本攻击力的伤害，1 回合 1 次）、暗黑俯冲轰炸机（攻 2600，7 星；主要阶段 1 把自己场上 1 只怪兽解放，
给与对方那只怪兽的等级×200 的伤害，1 回合 1 次）和火山先生（攻 2100，5 星）。对方场上有恶魔召唤（攻 2500）。

暗黑俯冲轰炸机的效果只能在主要阶段 1 发动，用了就少 1 只攻击的怪兽。两只都攻击完了，城堡之门再到主要阶段 2 解放火山先生：100 + 2100 + 2100。 -/

def puzzle894 (lp : Nat) : State :=
  State.setup
    { monsters := [castleGate.toMonster, { darkStrikeFighter.toMonster with sp := some .extra },
        mrVolcano.toMonster] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle894_line :
    (puzzle894 4300).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass, .toMain2, .ignite 0 [8] none, .pass,
      .pass] = true := by decide +kernel

theorem puzzle894_wins : (puzzle894 4300).Wins := by win_search

theorem puzzle894_lp4301 : ¬ (puzzle894 4301).Wins := by no_win_search

/-- 城堡之门：攻击表示的时候，把自己场上 1 只 5 星以下的怪兽解放，给与对方那只怪兽的原本攻击力的伤害，1 回合 1 次，里侧表示的也可以。守备表示的时候不能发动；6 星的（包括自己）、攻击力 0 的、超量怪兽都不能当代价 -/
theorem puzzle894_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := castleGate; let r := mrVolcano;
    let s := fun (l : List Monster) => State.setup
      { monsters := l, spellTraps := [v] } { monsters := [y], spellTraps := [v] }; let q := k.toMonster;
    let u := fun l => [Action.ignite 0 l none];
    [see (s [q, y]) (u [4] ++ p), see (s [q, r.toMonster]) (u [4] ++ p), see (s [q, summonedSkull.toMonster]) (u [4]),
      see (s [k.toMonster .defense, y]) (u [4]), see (s [q, wannabee.toMonster]) (u [4]), see (s [q, y]) (u [0]),
      see (s [q, axeRaider.toMonster .faceDown]) (u [4] ++ p), see (s [q, y, y]) (u [4] ++ p ++ u [4]),
      see (s [q, special gemKnightPearl.toMonster .extra]) (u [4])] =
    [some ([["城堡之门"], ["巨斧袭击者"], ["巨斧袭击者"], []], [[8000, 6300], [0], [1700]]), some ([["城堡之门"], ["巨斧袭击者"],
      ["火山先生"], []], [[8000, 5900], [0], [1700]]), none, none, none, none, some ([["城堡之门"], ["巨斧袭击者"],
      ["巨斧袭击者"], []], [[8000, 6300], [0], [1700]]), none, none] := by decide +kernel

/-- 弹射战士：把自己场上 1 只「废品」怪兽解放，给与对方那只怪兽的原本攻击力的伤害，1 回合 1 次，里侧表示的也可以；其他的怪兽（包括自己）、2 只都不行 -/
theorem puzzle894_catapult_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := special catapultWarrior.toMonster .extra; let a := junkBlader; let e := junkServant;
    let s := fun (l : List Monster) => State.setup
      { monsters := [k] ++ l, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.ignite 0 l none];
    [see (s [a.toMonster, y]) (u [1] ++ p), see (s [a.toMonster, y]) (u [2]), see (s [a.toMonster]) (u [0]),
      see (s [e.toMonster .faceDown]) (u [1] ++ p), see (s [a.toMonster, e.toMonster]) (u [1] ++ p ++ u [1]),
      see (s [a.toMonster, e.toMonster]) (u [1, 2])] =
    [some ([["弹射战士", "巨斧袭击者"], ["巨斧袭击者"], ["废品剑士"], []], [[8000, 6200], [1000, 1700], [1700]]), none, none,
      some ([["弹射战士"], ["巨斧袭击者"], ["废品从者"], []], [[8000, 6500], [1000], [1700]]), none, none] := by decide +kernel

/-- 暗黑俯冲轰炸机：自己主要阶段 1，把自己场上 1 只怪兽解放，给与对方那只怪兽的等级×200 伤害，自己、里侧表示的也可以，超量怪兽没有等级不行。主要阶段 2 不能发动，1 回合只能用这个卡名的效果 1 次 -/
theorem puzzle894_fighter_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := special darkStrikeFighter.toMonster .extra; let a := cosmoQueen;
    let z := [Action.toBattle] ++ p ++ [.toMain2];
    let s := fun (l : List Monster) => State.setup { monsters := [k] ++ l } { monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.ignite 0 l none];
    [see (s [a.toMonster, y]) (u [4] ++ p), see (s [a.toMonster, y]) (u [8] ++ p),
      see (s [a.toMonster, y]) (u [0] ++ p), see (s [special gemKnightPearl.toMonster .extra]) (u [4]),
      see (s [a.toMonster]) (z ++ u [4]), see (s [a.toMonster]) (z ++ [.changePosition 1]),
      see (s [k, y]) (u [8] ++ p ++ [.ignite 1 [0] none]), see (s [a.toMonster .faceDown]) (u [4] ++ p)] =
    [some ([["暗黑俯冲轰炸机", "巨斧袭击者"], ["巨斧袭击者"], ["宇宙女王"], []], [[8000, 6400], [2600, 1700], [1700]]),
      some ([["暗黑俯冲轰炸机", "宇宙女王"], ["巨斧袭击者"], ["巨斧袭击者"], []], [[8000, 7200], [2600, 2900], [1700]]),
      some ([["宇宙女王", "巨斧袭击者"], ["巨斧袭击者"], ["暗黑俯冲轰炸机"], []], [[8000, 6600], [2900, 1700], [1700]]), none, none,
      some ([["暗黑俯冲轰炸机", "宇宙女王"], ["巨斧袭击者"], [], []], [[8000, 8000], [2600, 2900], [1700]]), none,
      some ([["暗黑俯冲轰炸机"], ["巨斧袭击者"], ["宇宙女王"], []], [[8000, 6400], [2600], [1700]])] := by decide +kernel

/-! ## 残局 895：武装龙 LV5、摩门

自己手卡有宇宙女王（攻 2900）、牛头人（攻 1700，地属性）和精灵剑士（攻 1400，地属性），场上有武装龙 LV5（攻 2400，守 1700；把手卡 1 只怪兽送去墓地，对方场上 1 只攻击力在那只怪兽以下的怪兽破坏）和摩门
（攻 1000，守 900；把自己场上 1 只表侧表示的地属性怪兽解放，场上守备力在那只怪兽的攻击力以下的表侧表示怪兽全部破坏）。对方场上有恶魔召唤（攻 2500，守 1200）和冰霜腕龙（攻 2600，守 1700）。

宇宙女王只能用一次，破坏守备力高的冰霜腕龙，恶魔召唤留给摩门。摩门解放牛头人的话，武装龙 LV5 自己也会被破坏，要召唤精灵剑士来解放：2400。 -/

def puzzle895 (lp : Nat) : State :=
  State.setup
    { hand := [cosmoQueen, battleOx, celticGuardian], monsters := [armedDragonLV5.toMonster, mormolith.toMonster] }
    { lp, monsters := [summonedSkull.toMonster, frostosaurus.toMonster] }

theorem puzzle895_line :
    (puzzle895 2400).isLethal [.summon 2 [], .pass, .pass, .ignite 0 [0] (some (.monster .opp 1)), .pass, .pass,
      .ignite 1 [2] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle895_wins : (puzzle895 2400).Wins := by win_search

theorem puzzle895_lp2401 : ¬ (puzzle895 2401).Wins := by no_win_search

/-- 武装龙 LV5：把手卡 1 只怪兽送去墓地，破坏对方场上 1 只攻击力在那只怪兽以下的表侧表示怪兽，1 回合可以用几次，守备表示的也看攻击力。攻击力更高的、里侧表示的怪兽不行，魔法卡不能当代价。
对方连锁突进让攻击力变得更高的话就不破坏 -/
theorem puzzle895_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i);
    let k := armedDragonLV5; let a := opticlops; let e := hyo; let o := summonedSkull.toMonster;
    let q := rushRecklessly;
    let s := fun (h : List Card) (g : List SetCard) (l : List Monster) => State.setup
      { hand := h, monsters := [k.toMonster], spellTraps := [v] } { monsters := l, spellTraps := g };
    let u := fun l i => [Action.ignite 0 l (m i)];
    [see (s [a, e] [v] [y, o]) (u [0] 0 ++ p), see (s [a, e] [v] [y, o]) (u [0] 1),
      see (s [a, e] [v] [y, o]) (u [1] 0), see (s [a, a] [v] [y, y]) (u [0] 0 ++ p ++ u [0] 0 ++ p),
      see (s [a] [q.toSet] [y]) (u [0] 0 ++ [.activateSet 0 (m 0)] ++ p),
      see (s [a] [v] [axeRaider.toMonster .faceDown]) (u [0] 0), see (s [hinotama] [v] [y]) (u [0] 0),
      see (s [cosmoQueen] [v] [o]) (u [0] 0 ++ p),
      see (s [a] [v] [giantSoldierOfStone.toMonster .defense]) (u [0] 0 ++ p)] =
    [some ([["武装龙 LV5"], ["恶魔召唤"], ["冰"], [], ["红色独眼巨人"], ["巨斧袭击者"]], [[8000, 8000], [2400], [2500]]), none,
      none, some ([["武装龙 LV5"], [], [], [], ["红色独眼巨人", "红色独眼巨人"], ["巨斧袭击者", "巨斧袭击者"]], [[8000, 8000], [2400],
      []]), some ([["武装龙 LV5"], ["巨斧袭击者"], [], [], ["红色独眼巨人"], ["突进"]], [[8000, 8000], [2400], [2400]]), none,
      none, some ([["武装龙 LV5"], [], [], [], ["宇宙女王"], ["恶魔召唤"]], [[8000, 8000], [2400], []]),
      some ([["武装龙 LV5"], [], [], [], ["红色独眼巨人"], ["岩石巨兵"]], [[8000, 8000], [2400], []])] := by decide +kernel

/-- 碎纸机器人：把手卡 1 只机械族怪兽送去墓地，破坏对方场上 1 只等级在那只怪兽以下的表侧表示怪兽，1 回合 1 次。等级更高的、超量怪兽、里侧表示的怪兽不行，其他种族的怪兽不能当代价。
对方连锁月之书把它变成里侧表示的话就不破坏 -/
theorem puzzle895_shreddder_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let m := fun (i : Nat) => some (Target.monster .opp i);
    let k := shreddder; let a := inpachi; let e := ancientGearGolem; let o := summonedSkull.toMonster;
    let q := bookOfMoon;
    let s := fun (h : List Card) (g : List SetCard) (l : List Monster) => State.setup
      { hand := h, monsters := [k.toMonster], spellTraps := [v] } { monsters := l, spellTraps := g };
    let u := fun l i => [Action.ignite 0 l (m i)];
    [see (s [a, e] [v] [y, o]) (u [0] 0 ++ p), see (s [a, e] [v] [y, o]) (u [0] 1),
      see (s [a, e] [v] [y, o]) (u [1] 1 ++ p), see (s [opticlops] [v] [y]) (u [0] 0),
      see (s [a] [q.toSet] [y]) (u [0] 0 ++ [.activateSet 0 (m 0)] ++ p),
      see (s [e] [v] [special gemKnightPearl.toMonster .extra]) (u [0] 0),
      see (s [a, a] [v] [y, y]) (u [0] 0 ++ p ++ u [0] 0),
      see (s [a] [v] [axeRaider.toMonster .faceDown]) (u [0] 0)] =
    [some ([["碎纸机器人"], ["恶魔召唤"], ["古代的机械巨人"], [], ["大木人18"], ["巨斧袭击者"]], [[8000, 8000], [1600], [2500]]), none,
      some ([["碎纸机器人"], ["巨斧袭击者"], ["大木人18"], [], ["古代的机械巨人"], ["恶魔召唤"]], [[8000, 8000], [1600], [1700]]), none,
      some ([["碎纸机器人"], ["巨斧袭击者"], [], [], ["大木人18"], ["月之书"]], [[8000, 8000], [1600], [1700]]), none, none,
      none] := by decide +kernel

/-- 摩门：把自己场上 1 只表侧表示的地属性怪兽解放（自己也可以），场上守备力在那只怪兽的攻击力以下的表侧表示怪兽全部破坏，自己的怪兽和摩门也一样。攻击表示的也看守备力，用突进上升过的攻击力也算，里侧表示的、连接怪兽不会被破坏；
一只也没有的话不能发动，其他属性的、里侧表示的不能当代价 -/
theorem puzzle895_mormolith_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let n := fun (i : Nat) => some (Target.monster .mine i);
    let k := mormolith; let z := giantSoldierOfStone.toMonster .defense; let q := rushRecklessly;
    let o := special trafficGhost.toMonster .extra;
    let s := fun (h : List Card) (l e : List Monster) => State.setup
      { hand := h, monsters := [k.toMonster] ++ l, spellTraps := [v] } { monsters := e, spellTraps := [v] };
    let u := fun l => [Action.ignite 0 l none];
    [see (s [] [y] [y, z]) (u [1] ++ p), see (s [q] [y, y] [z]) ([.activate 0 (n 1)] ++ p ++ u [1] ++ p),
      see (s [] [y] [z]) (u [1] ++ p), see (s [] [y] [axeRaider.toMonster .faceDown]) (u [1] ++ p),
      see (s [] [opticlops.toMonster] [y]) (u [1]),
      see (s [] [] [petitDragon.toMonster]) (u [0] ++ p), see (s [] [] [y]) (u [0]),
      see (s [] [y] [o, y]) (u [1] ++ p), see (s [] [axeRaider.toMonster .faceDown] [y]) (u [1])] =
    [some ([[], ["岩石巨兵"], ["巨斧袭击者", "摩门"], ["巨斧袭击者"]], [[8000, 8000], [], [1300]]), some ([[], [], ["突进",
      "巨斧袭击者", "摩门", "巨斧袭击者"], ["岩石巨兵"]], [[8000, 8000], [], []]), some ([[], ["岩石巨兵"], ["巨斧袭击者", "摩门"], []],
      [[8000, 8000], [], [1300]]), some ([[], ["巨斧袭击者"], ["巨斧袭击者", "摩门"], []], [[8000, 8000], [], [1700]]),
      none, some ([[], [], ["摩门"], ["小龙"]], [[8000, 8000], [], []]), none, some ([[], ["流量幽灵"], ["巨斧袭击者", "摩门"],
      ["巨斧袭击者"]], [[8000, 8000], [], [1800]]), none] := by decide +kernel

/-- 爆裂龙息：把自己场上 1 只龙族怪兽解放（里侧表示的也可以），场上守备力在那只怪兽的攻击力以下的表侧表示怪兽全部破坏，自己的怪兽也一样。用突进上升过的攻击力也算，里侧表示的、连接怪兽不会被破坏；一只也没有的话不能发动，
其他种族的不能当代价 -/
theorem puzzle895_breath_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let n := fun (i : Nat) => some (Target.monster .mine i);
    let k := burstBreath; let a := lusterDragon; let z := giantSoldierOfStone.toMonster .defense;
    let q := rushRecklessly; let o := special trafficGhost.toMonster .extra;
    let s := fun (h : List Card) (l e : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [k.toSet, v] } { monsters := e, spellTraps := [v] };
    let u := fun l => [Action.activateSet 0 none l];
    [see (s [] [a.toMonster, y] [y, z]) (u [0] ++ p),
      see (s [q] [a.toMonster] [z]) ([.activate 0 (n 0)] ++ p ++ u [0] ++ p), see (s [] [a.toMonster] [z]) (u [0]),
      see (s [] [a.toMonster, y] [y]) (u [1]), see (s [] [a.toMonster] [o, y]) (u [0] ++ p),
      see (s [] [a.toMonster] [axeRaider.toMonster .faceDown]) (u [0]),
      see (s [] [lusterDragon.toMonster .faceDown] [y]) (u [0] ++ p)] =
    [some ([[], ["岩石巨兵"], ["蓝宝石龙", "巨斧袭击者", "爆裂龙息"], ["巨斧袭击者"]], [[8000, 8000], [], [1300]]), some ([[], [],
      ["突进", "蓝宝石龙", "爆裂龙息"], ["岩石巨兵"]], [[8000, 8000], [], []]), none, none, some ([[], ["流量幽灵"], ["蓝宝石龙",
      "爆裂龙息"], ["巨斧袭击者"]], [[8000, 8000], [], [1800]]), none, some ([[], [], ["蓝宝石龙", "爆裂龙息"], ["巨斧袭击者"]],
      [[8000, 8000], [], []])] := by decide +kernel

/-- 同族感电病毒：把手卡 1 只怪兽除外，场上和它种族相同的表侧表示怪兽全部破坏，自己的也一样，1 回合 1 次。场上没有这个种族的表侧表示怪兽不能发动，魔法卡、2 只都不能当代价 -/
theorem puzzle895_virus_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := tribeShockingVirus; let a := celticGuardian; let e := opticlops; let o := summonedSkull.toMonster;
    let s := fun (h : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := [k.toMonster, y], spellTraps := [v] } { monsters := l, spellTraps := [v] };
    let u := fun l => [Action.ignite 0 l none];
    [see (s [a, e] [y, o]) (u [2] ++ p), see (s [e] [y, o, o]) (u [2] ++ p), see (s [petitDragon] [o]) (u [2]),
      see (s [hinotama] [y]) (u [2]), see (s [a, a] [y]) (u [2, 6]), see (s [e, e] [o, o]) (u [2] ++ p ++ u [2]),
      see (s [e] [summonedSkull.toMonster .faceDown]) (u [2])] =
    [some ([["同族感电病毒"], ["恶魔召唤"], ["红色独眼巨人"], [], ["巨斧袭击者"], ["巨斧袭击者"], ["精灵剑士"], []], [[8000, 8000], [1700],
      [2500]]), some ([["同族感电病毒", "巨斧袭击者"], ["巨斧袭击者"], [], [], [], ["恶魔召唤", "恶魔召唤"], ["红色独眼巨人"], []], [[8000,
      8000], [1700, 1700], [1700]]), none, none, none, none, none] := by decide +kernel

/-! ## 残局 896：冰结界之龙 光枪龙、猞猁连接杀手

自己手卡有冰和红色独眼巨人（攻 1800），场上有冰结界之龙 光枪龙（攻 2300；丢弃任意数量的手卡，对方场上同样数量的卡回到手卡，1 回合 1 次）和猞猁连接杀手（攻 2000；丢弃最多 2 张手卡，场上同样数量的魔法·陷阱卡破坏，
1 回合 1 次）。对方场上有宇宙女王（攻 2900），盖放着神圣防护罩 -反射镜力-（攻击宣言时发动，攻击表示的怪兽全部破坏）。

对方有 2 张卡要处理，手卡也正好 2 张，所以红色独眼巨人不能召唤。各丢弃 1 张：2300 + 2000。 -/

def puzzle896 (lp : Nat) : State :=
  State.setup
    { hand := [hyo, opticlops],
      monsters := [{ brionacDragonOfTheIceBarrier.toMonster with sp := some .extra }, linkslayer.toMonster] }
    { lp, monsters := [cosmoQueen.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle896_line :
    (puzzle896 4300).isLethal [.ignite 0 [2] (some (.cards [{ side := .opp, monster := true, idx := 0 }])),
      .pass, .pass, .ignite 1 [2] (some (.cards [{ side := .opp, monster := false, idx := 0 }])), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle896_wins : (puzzle896 4300).Wins := by win_search

theorem puzzle896_lp4301 : ¬ (puzzle896 4301).Wins := by no_win_search

/-- 冰结界之龙 天枪龙：丢弃最多 2 张手卡，破坏对方场上相同数量的卡，魔法卡也能丢弃，里侧表示的怪兽、盖放的卡也能选，1 回合 1 次。丢弃的数量和对象的数量不一样不行，3 张不行，1 张也不丢弃不行 -/
theorem puzzle896_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := special gungnirDragonOfTheIceBarrier.toMonster .extra; let a := hyo;
    let d := fun (l : List Nat) => some (Target.cards (l.map fun i => (⟨.opp, i % 2 == 0, i / 2⟩ : Spot)));
    let s := fun (h : List Card) => State.setup
      { hand := h, monsters := [k], spellTraps := [v] }
        { monsters := [y, axeRaider.toMonster .faceDown], spellTraps := [v] };
    let u := fun l t => [Action.ignite 0 l (d t)];
    [see (s [a, hinotama, a]) (u [2] [0] ++ p), see (s [a, hinotama, a]) (u [2, 6] [0, 1] ++ p),
      see (s [a, hinotama, a]) (u [2, 6] [2, 1] ++ p), see (s [a, hinotama, a]) (u [2, 6] [0]),
      see (s [a, hinotama, a]) (u [2] [0, 1]),
      see (s [a, a, a]) (u [2, 6, 10] [0, 1, 2]), see (s [a]) (u [] []),
      see (s [a, a, a]) (u [2] [0] ++ p ++ u [2] [0])] =
    [some ([["冰结界之龙 天枪龙"], ["巨斧袭击者"], ["强制脱出装置"], ["强制脱出装置"], ["火球", "冰"], [], ["冰"], ["巨斧袭击者"]], [[8000,
      8000], [2500], [1700]]), some ([["冰结界之龙 天枪龙"], ["巨斧袭击者"], ["强制脱出装置"], [], ["冰"], [], ["冰", "火球"],
      ["巨斧袭击者", "强制脱出装置"]], [[8000, 8000], [2500], [1700]]), some ([["冰结界之龙 天枪龙"], ["巨斧袭击者"], ["强制脱出装置"], [],
      ["冰"], [], ["冰", "火球"], ["巨斧袭击者", "强制脱出装置"]], [[8000, 8000], [2500], [1700]]), none, none, none, none,
      none] := by decide +kernel

/-- 猞猁连接杀手：丢弃最多 2 张手卡，破坏场上相同数量的魔法·陷阱卡，自己的也能选，怪兽不行，1 回合 1 次；丢弃的数量和对象的数量不一样不行。自己场上没有怪兽的场合，可以从手卡特殊召唤 -/
theorem puzzle896_slayer_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := linkslayer; let a := hyo;
    let d := fun (l : List (Side × Nat)) => some (Target.cards (l.map fun (x, i) => (⟨x, false, i⟩ : Spot)));
    let s := fun (h : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [v, sakuretsuArmor.toSet] }
      { monsters := [y], spellTraps := [v] };
      let q := k.toMonster;
    let u := fun l t => [Action.ignite 0 l (d t)];
    [see (s [a, a] [q]) (u [2] [(.opp, 0)] ++ p), see (s [a, a] [q]) (u [2, 6] [(.mine, 1), (.opp, 0)] ++ p),
      see (s [a, a] [q]) (u [2, 6] [(.mine, 0), (.mine, 1)] ++ p), see (s [a, a] [q]) (u [2] [(.mine, 1), (.opp, 0)]),
      see (s [a, a] [q]) (u [2, 6] [(.opp, 0)]), see (s [a] [q]) [.ignite 0 [2] (some (.cards [⟨.opp, true, 0⟩]))],
      see (s [k] []) ([.proc 0 false []] ++ p), see (s [k] [y]) [.proc 0 false []]] =
    [some ([["猞猁连接杀手"], ["巨斧袭击者"], ["强制脱出装置", "炸裂装甲"], [], ["冰"], [], ["冰"], ["强制脱出装置"]], [[8000, 8000], [2000],
      [1700]]), some ([["猞猁连接杀手"], ["巨斧袭击者"], ["强制脱出装置"], [], [], [], ["冰", "冰", "炸裂装甲"], ["强制脱出装置"]], [[8000,
      8000], [2000], [1700]]), some ([["猞猁连接杀手"], ["巨斧袭击者"], [], ["强制脱出装置"], [], [], ["冰", "冰", "强制脱出装置",
      "炸裂装甲"], []], [[8000, 8000], [2000], [1700]]), none, none, none, some ([["猞猁连接杀手"], ["巨斧袭击者"], ["强制脱出装置",
      "炸裂装甲"], ["强制脱出装置"], [], [], [], []], [[8000, 8000], [2000], [1700]]), none] := by decide +kernel

/-- 冰结界之龙 光枪龙：丢弃任意数量的手卡，对方场上相同数量的卡回到手卡，丢弃 4 张也可以；丢弃的数量和对象的数量不一样不行，同一张卡选两次不行。1 回合只能用这个卡名的效果 1 次，另一只也不行 -/
theorem puzzle896_brionac_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := special brionacDragonOfTheIceBarrier.toMonster .extra; let a := hyo;
    let d := fun (l : List Nat) => some (Target.cards (l.map fun i => (⟨.opp, i % 2 == 0, i / 2⟩ : Spot)));
    let s := fun (h : List Card) (l : List Monster) => State.setup
      { hand := h, monsters := l, spellTraps := [v] }
        { monsters := [y, axeRaider.toMonster .faceDown, summonedSkull.toMonster], spellTraps := [v] };
    let u := fun l t => [Action.ignite 0 l (d t)];
    [see (s [a, a, a] [k]) (u [2] [1] ++ p), see (s [a, a, a] [k]) (u [2, 6, 10] [0, 2, 1] ++ p),
      see (s [a, a, a, a] [k]) (u [2, 6, 10, 14] [0, 2, 4, 1] ++ p), see (s [a, a, a] [k]) (u [2, 6] [0]),
      see (s [a, a, a] [k]) (u [2] [0, 2]),
      see (s [a, a] [k, k]) (u [2] [0] ++ p ++ [.ignite 1 [2] (d [0])]), see (s [a, a] [k]) (u [2, 6] [0, 0])] =
    [some ([["冰结界之龙 光枪龙"], ["巨斧袭击者", "巨斧袭击者", "恶魔召唤"], ["强制脱出装置"], [], ["冰", "冰"], ["强制脱出装置"], ["冰"], []],
      [[8000, 8000], [2300], [1700, 1700, 2500]]), some ([["冰结界之龙 光枪龙"], ["恶魔召唤"], ["强制脱出装置"], [], [],
      ["强制脱出装置", "巨斧袭击者", "巨斧袭击者"], ["冰", "冰", "冰"], []], [[8000, 8000], [2300], [2500]]), some ([["冰结界之龙 光枪龙"],
      [], ["强制脱出装置"], [], [], ["强制脱出装置", "巨斧袭击者", "巨斧袭击者", "恶魔召唤"], ["冰", "冰", "冰", "冰"], []], [[8000, 8000],
      [2300], []]), none, none, none, none] := by decide +kernel

/-- 魔救之追求者（密码 48519867）的替身：魔救之救碎的代价解放它。

导入不了（翻开卡组最上面 5 张卡的效果），这里只写数值。 -/
def adamancipatorSeeker : Card :=
  { name := "魔救之追求者",
    kind := .monster { level := 2, atk := 1200, dfn := 1000, race := .rock, attr := .earth, tuner := true },
    series := ["Adamancipator"] }

/-! ## 残局 897：电磁轨道炮

自己场上有古代的机械巨人（攻 3000，机械族；造成贯穿伤害）和红色独眼巨人（攻 1800），盖放着电磁轨道炮（把自己场上 1 只机械族怪兽解放，那只怪兽的原本攻击力每 1000，最多 1 张场上的卡破坏）。对方场上有宇宙女王
（攻 2900）和守备表示的岩石巨兵（守 2000）。

古代的机械巨人先攻击岩石巨兵，攻击完了再解放它把宇宙女王破坏，红色独眼巨人直接攻击：1000 + 1800。 -/

def puzzle897 (lp : Nat) : State :=
  State.setup
    { monsters := [ancientGearGolem.toMonster, opticlops.toMonster], spellTraps := [eMR.toSet] }
    { lp, monsters := [cosmoQueen.toMonster, giantSoldierOfStone.toMonster .defense] }

theorem puzzle897_line :
    (puzzle897 2800).isLethal [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass,
      .activateSet 0 (some (.cards [{ side := .opp, monster := true, idx := 0 }])) [0], .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle897_wins : (puzzle897 2800).Wins := by win_search

theorem puzzle897_lp2801 : ¬ (puzzle897 2801).Wins := by no_win_search

/-- 隐蔽射击：把自己墓地最多 2 只「疾行机人」怪兽除外，破坏场上相同数量的卡。3 只不行，其他的怪兽不能当代价，除外的数量和对象的数量不一样不行。对方连锁发动作为对象的卡的话，那张卡已经送去墓地了 -/
theorem puzzle897_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := shockSurprise; let a := speedroidTerrortop; let e := speedroidPachingoKart;
    let d := fun (l : List Nat) => some (Target.cards (l.map fun i => (⟨.opp, i % 2 == 0, i / 2⟩ : Spot)));
    let s := fun (g : List Card) => State.setup
      { hand := [k], monsters := [y], grave := g, spellTraps := [v] }
        { monsters := [y, axeRaider.toMonster .faceDown], spellTraps := [v] };
    let u := fun l t => [Action.activate 0 (d t) l];
    [see (s [a, e, a, hyo]) (u [3] [1] ++ p), see (s [a, e, a, hyo]) (u [3, 7] [0, 2] ++ p),
      see (s [a, e, a, hyo]) (u [3, 7, 11] [0, 2, 1]), see (s [a, e, a, hyo]) (u [15] [0]),
      see (s [a, e]) (u [3] [0, 2]), see (s [a, e]) (u [3, 7] [0]),
      see (s [a, e]) (u [3] [0] ++ [.activateSet 0 (some (.monster .opp 0))] ++ p)] =
    [some ([["巨斧袭击者"], ["巨斧袭击者", "巨斧袭击者"], ["强制脱出装置"], [], ["疾行机人 弹珠机卡丁车", "疾行机人 贝陀螺集合体", "冰", "隐蔽射击"],
      ["强制脱出装置"], ["疾行机人 贝陀螺集合体"], []], [[8000, 8000], [1700], [1700, 1700]]), some ([["巨斧袭击者"], [], ["强制脱出装置"],
      ["强制脱出装置"], ["疾行机人 贝陀螺集合体", "冰", "隐蔽射击"], ["巨斧袭击者", "巨斧袭击者"], ["疾行机人 贝陀螺集合体", "疾行机人 弹珠机卡丁车"], []], [[8000,
      8000], [1700], []]), none, none, none, none, some ([["巨斧袭击者"], ["巨斧袭击者"], ["强制脱出装置"], [], ["疾行机人 弹珠机卡丁车",
      "隐蔽射击"], ["强制脱出装置"], ["疾行机人 贝陀螺集合体"], []], [[8000, 8000], [1700], [1700]])] := by decide +kernel

/-- 魔救之救碎：把自己场上任意数量的「魔救」怪兽解放，破坏场上那个数量＋1 张的卡：解放 1 只破坏 2 张，解放 2 只破坏 3 张。对象多一张、少一张都不行，其他的怪兽不能当代价，1 只也不解放不行 -/
theorem puzzle897_relief_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := adamancipatorRelief; let a := adamancipatorSeeker.toMonster;
    let d := fun (l : List Nat) => some (Target.cards (l.map fun i => (⟨.opp, i % 2 == 0, i / 2⟩ : Spot)));
    let s := fun (l : List Monster) => State.setup
      { monsters := l, spellTraps := [k.toSet, v] }
        { monsters := [y, axeRaider.toMonster .faceDown], spellTraps := [v] };
    let u := fun l t => [Action.activateSet 0 (d t) l];
    [see (s [a, a, y]) (u [0] [0, 1] ++ p), see (s [a, a, y]) (u [0, 4] [0, 2, 1] ++ p),
      see (s [a, a, y]) (u [0] [0]), see (s [a, a, y]) (u [0] [0, 2, 1]), see (s [a, y]) (u [4] [0, 1]),
      see (s [a, y]) (u [] [0]), see (s [y]) (u [0] [0, 1])] =
    [some ([["魔救之追求者", "巨斧袭击者"], ["巨斧袭击者"], ["强制脱出装置"], [], ["魔救之追求者", "魔救之救碎"], ["巨斧袭击者", "强制脱出装置"]], [[8000,
      8000], [1200, 1700], [1700]]), some ([["巨斧袭击者"], [], ["强制脱出装置"], [], ["魔救之追求者", "魔救之追求者", "魔救之救碎"],
      ["巨斧袭击者", "巨斧袭击者", "强制脱出装置"]], [[8000, 8000], [1700], []]), none, none, none, none, none] := by decide +kernel

/-- 电磁轨道炮：把自己场上 1 只机械族怪兽解放（里侧表示的也可以），那只怪兽的原本攻击力每 1000，破坏场上最多 1 张卡：1000 的 1 张，3000 的最多 3 张，选 2 张也可以，4 张不行；
不到 1000 的不行，其他种族的不能当代价 -/
theorem puzzle897_railgun_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := eMR; let a := battleFootballer; let e := ancientGearGolem; let i := speedroidTaketomborg;
    let d := fun (l : List Nat) => some (Target.cards (l.map fun i => (⟨.opp, i % 2 == 0, i / 2⟩ : Spot)));
    let s := fun (l : List Monster) => State.setup
      { monsters := l, spellTraps := [k.toSet, v] }
        { monsters := [y, axeRaider.toMonster .faceDown, y], spellTraps := [v] };
    let u := fun l t => [Action.activateSet 0 (d t) l];
    [see (s [a.toMonster]) (u [0] [0] ++ p), see (s [a.toMonster]) (u [0] [0, 1]),
      see (s [e.toMonster]) (u [0] [0, 2, 1] ++ p), see (s [e.toMonster]) (u [0] [0, 1] ++ p),
      see (s [e.toMonster]) (u [0] [0, 2, 4, 1]), see (s [i.toMonster]) (u [0] [0]),
      see (s [y]) (u [0] [0]), see (s [e.toMonster .faceDown]) (u [0] [0, 1] ++ p)] =
    [some ([[], ["巨斧袭击者", "巨斧袭击者"], ["强制脱出装置"], ["强制脱出装置"], ["战斗橄榄球员", "电磁轨道炮"], ["巨斧袭击者"]], [[8000, 8000],
      [], [1700, 1700]]), none, some ([[], ["巨斧袭击者"], ["强制脱出装置"], [], ["古代的机械巨人", "电磁轨道炮"], ["巨斧袭击者", "巨斧袭击者",
      "强制脱出装置"]], [[8000, 8000], [], [1700]]), some ([[], ["巨斧袭击者", "巨斧袭击者"], ["强制脱出装置"], [], ["古代的机械巨人",
      "电磁轨道炮"], ["巨斧袭击者", "强制脱出装置"]], [[8000, 8000], [], [1700, 1700]]), none, none, none, some ([[],
      ["巨斧袭击者", "巨斧袭击者"], ["强制脱出装置"], [], ["古代的机械巨人", "电磁轨道炮"], ["巨斧袭击者", "强制脱出装置"]], [[8000, 8000], [],
      [1700, 1700]])] := by decide +kernel

/-- 零日冲击波：把自己场上 1 只暗属性连接怪兽解放，破坏场上和它的连接标记数量相同的卡：连接 3 的正好 3 张，2 张不行；连接 2 的正好 2 张。其他属性的连接怪兽、不是连接怪兽的都不能当代价 -/
theorem puzzle897_zero_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
          t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := zeroDayBlaster; let a := special trafficGhost.toMonster .extra;
    let e := special weeWitchsApprentice.toMonster .extra; let i := special lANphorhynchus.toMonster .extra;
    let d := fun (l : List Nat) => some (Target.cards (l.map fun i => (⟨.opp, i % 2 == 0, i / 2⟩ : Spot)));
    let s := fun (l : List Monster) => State.setup
      { monsters := l, spellTraps := [k.toSet, v] }
        { monsters := [y, axeRaider.toMonster .faceDown, y], spellTraps := [v] };
    let u := fun l t => [Action.activateSet 0 (d t) l];
    [see (s [a]) (u [0] [0, 2, 1] ++ p), see (s [a]) (u [0] [0, 2]), see (s [e]) (u [0] [0, 1] ++ p),
      see (s [e]) (u [0] [0, 2, 1]), see (s [i]) (u [0] [0, 1]), see (s [opticlops.toMonster]) (u [0] [0])] =
    [some ([[], ["巨斧袭击者"], ["强制脱出装置"], [], ["流量幽灵", "零日冲击波"], ["巨斧袭击者", "巨斧袭击者", "强制脱出装置"]], [[8000, 8000], [],
      [1700]]), none, some ([[], ["巨斧袭击者", "巨斧袭击者"], ["强制脱出装置"], [], ["见习魔娘", "零日冲击波"], ["巨斧袭击者", "强制脱出装置"]],
      [[8000, 8000], [], [1700, 1700]]), none, none, none] := by decide +kernel

/-! ## 残局 898：挥精灵、高速疾行等级再现

自己手卡有红色独眼巨人（攻 1800，4 星）和高速疾行等级再现（把自己墓地 1 只「疾行机人」怪兽除外，自己场上 1 只同调怪兽的等级变成和那只怪兽一样，攻击力上升那个等级×500），场上有挥精灵（2 星；
把手卡 1 只怪兽给对方观看，等级上升那只怪兽的等级，1 回合 1 次）和银河海蛇（2 星调整），墓地有疾行机人 56飞机（5 星），额外卡组有红莲魔龙（攻 3000，8 星）。对方场上有巨斧袭击者（攻 1700）。

红色独眼巨人要在手卡里才能给对方观看，所以先用挥精灵的效果再召唤它。挥精灵变成 6 星，和银河海蛇同调召唤红莲魔龙：100 + 5500。 -/

def puzzle898 (lp : Nat) : State :=
  State.setup
    { hand := [opticlops, hiSpeedReLevel], monsters := [flelf.toMonster, galaxySerpent.toMonster],
      grave := [speedroidRubberbandPlane], extra := [redDragonArchfiend] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle898_line :
    (puzzle898 5600).isLethal [.ignite 0 [2] none, .pass, .pass, .summon 0 [], .pass, .pass,
      .extraSummon 0 [0, 1] false, .pass, .pass, .activate 0 (some (.monster .mine 1)) [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle898_wins : (puzzle898 5600).Wins := by win_search

theorem puzzle898_lp5601 : ¬ (puzzle898 5601).Wins := by no_win_search

/-- 挥精灵：给对方看手卡 1 只怪兽，这张卡的等级上升那只怪兽的等级，那只怪兽留在手卡，1 回合 1 次；给对方看魔法卡、2 只怪兽都不行，没有手卡不行 -/
theorem puzzle898_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.opp.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.me.monsters.map (·.level)]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := flelf; let a := opticlops; let e := cosmoQueen;
    let s := fun (h : List Card) => State.setup
      { hand := h, monsters := [k.toMonster], spellTraps := [v] } { monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.ignite 0 l none];
    [see (s [a, e]) (u [2] ++ p), see (s [a, e]) (u [6] ++ p), see (s [hinotama, a]) (u [2]),
      see (s [a, e]) (u [2, 6]), see (s [a, e]) (u [2] ++ p ++ u [2]), see (s []) (u [2])] =
    [some ([["红色独眼巨人", "宇宙女王"], [], [], []], [[8000, 8000], [800], [1700], [6]]), some ([["红色独眼巨人", "宇宙女王"], [],
      [], []], [[8000, 8000], [800], [1700], [10]]), none, none, none, none] := by decide +kernel

/-- 源龙星-望天吼：从卡组把 1 只幻龙族怪兽送去墓地，这张卡的等级变成和那只怪兽相同，1 回合 1 次；其他种族的、2 只都不行。从场上离开的场合，从卡组特殊召唤 1 只「龙星」怪兽 -/
theorem puzzle898_denglong_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.me.monsters.map (·.level)]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := special denglongFirstOfTheYangZing.toMonster .extra; let a := mysteryShellDragon;
    let e := phantasmSpiralDragon; let q := chiwenLightOfTheYangZing; let r := giantPairfish;
    let w := offeringsToTheDoomed;
    let s := fun (h : List Card) => State.setup
      { hand := h, monsters := [k], deck := [a, e, q, hyo, r], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.ignite 0 l none];
    [see (s []) (u [3] ++ p), see (s []) (u [7] ++ p), see (s []) (u [15]), see (s []) (u [3, 7]),
      see (s []) (u [3] ++ p ++ u [3]), see (s []) (u [11] ++ p),
      see (s [w]) ([.activate 0 (some (.monster .mine 0))] ++ p ++ [.trigger 0 none] ++ p ++ c 2)] =
    [some ([["源龙星-望天吼"], ["巨斧袭击者"], ["幻壳龙"], [], ["幻煌龙 螺旋", "光龙星-螭吻", "冰", "龙宫的双使者"], []], [[8000, 8000],
      [0], [1700], [4]]), some ([["源龙星-望天吼"], ["巨斧袭击者"], ["幻煌龙 螺旋"], [], ["幻壳龙", "光龙星-螭吻", "冰", "龙宫的双使者"],
      []], [[8000, 8000], [0], [1700], [8]]), none, none, none, some ([["源龙星-望天吼"], ["巨斧袭击者"], ["光龙星-螭吻"],
      [], ["幻壳龙", "幻煌龙 螺旋", "冰", "龙宫的双使者"], []], [[8000, 8000], [0], [1700], [1]]), some ([["光龙星-螭吻"],
      ["巨斧袭击者"], ["源龙星-望天吼", "给死者的供物"], [], ["幻壳龙", "幻煌龙 螺旋", "冰", "龙宫的双使者"], []], [[8000, 8000], [0],
      [1700], [1]])] := by decide +kernel

/-- 龙咬虫：把手卡·墓地·场上表侧表示的 1 只 4 星以下的昆虫族怪兽除外（自己也可以），自己场上 1 只表侧表示怪兽的等级上升那只怪兽的等级，1 回合只能用 1 次。6 星的、里侧表示的不能当代价，
不能选超量怪兽和对方的怪兽。召唤时，从手卡特殊召唤 1 只 4 星以下的昆虫族怪兽 -/
theorem puzzle898_bite_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.me.monsters.map (·.level)]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let n := fun (i : Nat) => some (Target.monster .mine i);
    let k := dragonbite; let a := insectKnight; let e := basicInsect; let z := empressMantis;
    let h1 := fun (i : Nat) => [Action.choose (some (.hand i false))];
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
      let q := k.toMonster;
    let u := fun l i => [Action.ignite 0 l (n i)];
    [see (s [a, z] [e] [q, y]) (u [2] 0 ++ p), see (s [a, z] [e] [q, y]) (u [3] 1 ++ p),
      see (s [] [] [q, y, a.toMonster]) (u [8] 1 ++ p), see (s [a, z] [e] [q]) (u [6] 0),
      see (s [] [] [q, y]) (u [0] 0 ++ p), see (s [] [] [q, a.toMonster .faceDown]) (u [4] 0),
      see (s [a, a] [] [q]) (u [2] 0 ++ p ++ u [2] 0),
      see (s [a] [e] [q, special gemKnightPearl.toMonster .extra]) (u [2] 1),
      see (s [k, a, z] [] []) ([.summon 0 [], .trigger 0 none] ++ p ++ h1 0),
      see (s [a] [] [q]) [.ignite 0 [2] (some (.monster .opp 0))]] =
    [some ([["龙咬虫", "巨斧袭击者"], ["巨斧袭击者"], ["女帝螳螂"], [], ["昆虫人"], [], ["甲虫装甲骑士"], []], [[8000, 8000], [1000,
      1700], [1700], [8, 4]]), some ([["龙咬虫", "巨斧袭击者"], ["巨斧袭击者"], ["甲虫装甲骑士", "女帝螳螂"], [], [], [], ["昆虫人"],
      []], [[8000, 8000], [1000, 1700], [1700], [4, 6]]), some ([["龙咬虫", "巨斧袭击者"], ["巨斧袭击者"], [], [], [], [],
      ["甲虫装甲骑士"], []], [[8000, 8000], [1000, 1700], [1700], [4, 8]]), none, some ([["巨斧袭击者"], ["巨斧袭击者"], [],
      [], [], [], ["龙咬虫"], []], [[8000, 8000], [1700], [1700], [8]]), none, none, none, some ([["龙咬虫",
      "甲虫装甲骑士"], ["巨斧袭击者"], ["女帝螳螂"], [], [], [], [], []], [[8000, 8000], [1000, 1900], [1700], [4, 4]]),
      none] := by decide +kernel

/-- 高速疾行等级再现：把自己墓地 1 只「疾行机人」怪兽除外，自己场上 1 只同调怪兽的等级变成和那只怪兽相同，攻击力上升那只怪兽的等级×500。等级已经相同的不能选，不是同调怪兽的不能选，其他的怪兽、2 只都不能当代价 -/
theorem puzzle898_level_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.grave, t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp, t.me.monsters.map (·.level)]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let n := fun (i : Nat) => some (Target.monster .mine i);
    let k := hiSpeedReLevel; let a := speedroidTerrortop; let e := speedroidRubberbandPlane;
    let q := special mightyWarrior.toMonster .extra; let r := special catapultWarrior.toMonster .extra;
    let s := fun (g : List Card) => State.setup
      { hand := [k], grave := g, monsters := [q, r, y], spellTraps := [v] }
      { monsters := [y], spellTraps := [v] };
    let u := fun l i => [Action.activate 0 (n i) l];
    [see (s [a, e, hyo]) (u [0] 0 ++ p), see (s [a, e, hyo]) (u [1] 0 ++ p), see (s [a, e, hyo]) (u [1] 1),
      see (s [a, e, hyo]) (u [0] 1 ++ p), see (s [a, e, hyo]) (u [2] 0), see (s [a, e, hyo]) (u [0] 2),
      see (s [a, e, hyo]) (u [0, 1] 0)] =
    [some ([["疾行机人 56飞机", "冰", "高速疾行等级再现"], [], ["疾行机人 贝陀螺集合体"], []], [[8000, 8000], [3700, 1000, 1700], [1700],
      [3, 5, 4]]), some ([["疾行机人 贝陀螺集合体", "冰", "高速疾行等级再现"], [], ["疾行机人 56飞机"], []], [[8000, 8000], [4700, 1000,
      1700], [1700], [5, 5, 4]]), none, some ([["疾行机人 56飞机", "冰", "高速疾行等级再现"], [], ["疾行机人 贝陀螺集合体"], []], [[8000,
      8000], [2200, 2500, 1700], [1700], [6, 3, 4]]), none, none, none] := by decide +kernel

/-! ## 残局 899：燕贝

自己手卡有燕贝（把手卡·自己场上 1 只表侧表示的鸟兽族怪兽解放，从卡组把 1 只等级相同的鸟兽族怪兽加入手卡），场上有音速鸭（攻 1700，3 星）和黑羽-黑枪之布拉斯特（攻 1700，4 星），卡组有黑羽-月影之卡鲁特（3 星；
自己的「黑羽」怪兽进行战斗的场合，从手卡送去墓地，那只怪兽的攻击力上升 1400）和鹰身女郎（4 星）。对方场上有冰（攻 800）。

燕贝是速攻魔法，战斗阶段也能发动。音速鸭攻击完了再解放它，拿来月影之卡鲁特：900 + 3100。 -/

def puzzle899 (lp : Nat) : State :=
  State.setup
    { hand := [swallowsCowrie], monsters := [sonicDuck.toMonster, blackwingBoraTheSpear.toMonster],
      deck := [blackwingKalutTheMoonShadow, harpieLady] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle899_line :
    (puzzle899 4000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activate 0 none [0], .pass, .pass, .choose (some (.deck 0 false)), .attack 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle899_wins : (puzzle899 4000).Wins := by win_search

theorem puzzle899_lp4001 : ¬ (puzzle899 4001).Wins := by no_win_search

/-- 异虫女王：把自己场上 1 只爬虫类族「异虫」怪兽解放，从卡组特殊召唤 1 只等级在那只怪兽以下的爬虫类族「异虫」怪兽，1 回合 1 次；等级更高的、其他的怪兽不行，其他种族的不能当代价。
解放 1 只爬虫类族「异虫」怪兽就能上级召唤 -/
theorem puzzle899_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.deck, t.opp.deck].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := wormQueen; let a := wormDimikles; let e := wormApocalypse; let z := wormErokin; let i := wormBarses;
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [e, i, a, z, hyo], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] }; let q := k.toMonster;
    let u := fun l => [Action.ignite 0 l none] ++ p;
    [see (s [] [q, i.toMonster]) (u [1] ++ c 0), see (s [] [q, i.toMonster]) (u [1] ++ c 1),
      see (s [] [q, i.toMonster]) (u [1] ++ c 2), see (s [] [q, i.toMonster]) (u [1] ++ c 4),
      see (s [] [q, y]) (u [1]), see (s [] [q]) (u [0] ++ c 3),
      see (s [] [q, a.toMonster, i.toMonster]) (u [1] ++ c 2 ++ u [1]), see (s [k] [a.toMonster]) [.summon 0 [0]],
      see (s [k] [y]) [.summon 0 [0]]] =
    [some ([["异虫女王", "阿波克立普斯异虫"], ["巨斧袭击者"], ["巴尔萨斯异虫"], [], ["巴尔萨斯异虫", "迪米克雷斯异虫", "伊洛金异虫", "冰"], []], [[8000,
      8000], [2700, 300], [1700]]), some ([["异虫女王", "巴尔萨斯异虫"], ["巨斧袭击者"], ["巴尔萨斯异虫"], [], ["阿波克立普斯异虫",
      "迪米克雷斯异虫", "伊洛金异虫", "冰"], []], [[8000, 8000], [2700, 1400], [1700]]), none, none, none, none, none,
      some ([["异虫女王"], ["巨斧袭击者"], ["迪米克雷斯异虫"], [], ["阿波克立普斯异虫", "巴尔萨斯异虫", "迪米克雷斯异虫", "伊洛金异虫", "冰"], []], [[8000,
      8000], [2700], [1700]]), none] := by decide +kernel

/-- 电子人博士：把自己场上 1 只调整解放（里侧表示的也可以），自己墓地 1 只和它等级·属性都相同的怪兽特殊召唤，刚解放的那只也可以，1 回合 1 次；等级或者属性不同的、不是调整的都不行。对方连锁把对象除外的话，
解放的怪兽就白费了 -/
theorem puzzle899_doctor_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let g := fun (i : Nat) => some (Target.grave .mine i);
    let k := cyborgDoctor; let a := darkResonator; let e := petitDragon; let i := junkSynchron; let q := opticlops;
    let r := galaxySerpent;
    let s := fun (g : List Card) (m : List Monster) => State.setup
      { grave := g, monsters := [k.toMonster] ++ m, spellTraps := [v] }
        { hand := [dDCrow], monsters := [y], spellTraps := [v] };
    let u := fun l j => [Action.ignite 0 l (g j)];
    [see (s [i, q, e] [a.toMonster]) (u [1] 0 ++ p), see (s [i, q, e] [a.toMonster]) (u [1] 1),
      see (s [i, q, e] [a.toMonster]) (u [1] 3 ++ p), see (s [i, q] [y]) (u [1] 0),
      see (s [q] [a.toMonster]) (u [1] 0), see (s [i] [darkResonator.toMonster .faceDown]) (u [1] 0 ++ p),
      see (s [i, i] [a.toMonster, a.toMonster]) (u [1] 0 ++ p ++ u [1] 0), see (s [i] [r.toMonster]) (u [1] 0),
      see (s [i] [a.toMonster]) (u [1] 0 ++ [.activate 0 (some (.grave .mine 0))] ++ p)] =
    [some ([["电子人博士", "废品同调士"], ["巨斧袭击者"], ["红色独眼巨人", "小龙", "暗黑共鸣者"], [], [], []], [[8000, 8000], [1500, 1300],
      [1700]]), none, some ([["电子人博士", "暗黑共鸣者"], ["巨斧袭击者"], ["废品同调士", "红色独眼巨人", "小龙"], [], [], []], [[8000,
      8000], [1500, 1300], [1700]]), none, none, some ([["电子人博士", "废品同调士"], ["巨斧袭击者"], ["暗黑共鸣者"], [], [], []],
      [[8000, 8000], [1500, 1300], [1700]]), none, none, some ([["电子人博士"], ["巨斧袭击者"], ["暗黑共鸣者"], ["D.D.乌鸦"],
      ["废品同调士"], []], [[8000, 8000], [1500], [1700]])] := by decide +kernel

/-- 恐龙摔跤手·俄式拳角禽龙：把自己场上 1 只恐龙族怪兽解放（自己也可以），自己墓地 1 只和它原本卡名不同的「恐龙摔跤手」怪兽守备表示特殊召唤；同名的、不是「恐龙摔跤手」的不行，其他种族的不能当代价，
1 回合只能用这个卡名的这个效果 1 次。丢弃 1 只其他的恐龙族怪兽，可以从手卡特殊召唤 -/
theorem puzzle899_iguanodraka_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let g := fun (i : Nat) => some (Target.grave .mine i);
    let k := dinowrestlerIguanodraka; let a := dinowrestlerSystegosaur; let e := dinowrestlerPankratops;
    let i := sabersaurus;
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, monsters := m, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
      let q := k.toMonster;
    let u := fun l j => [Action.ignite 0 l (g j)];
    [see (s [] [a, e, i] [q, i.toMonster]) (u [1] 0 ++ p), see (s [] [a, e, i] [q, i.toMonster]) (u [1] 2),
      see (s [] [a, e] [q, a.toMonster]) (u [1] 0), see (s [] [a, e] [q, a.toMonster]) (u [1] 1 ++ p),
      see (s [] [a, e] [q, y]) (u [1] 0),
      see (s [] [a, k] [q]) (u [0] 0 ++ p), see (s [] [a, k] [q]) (u [0] 1),
      see (s [] [a, e] [q, q, i.toMonster]) (u [2] 0 ++ p ++ [.pass] ++ p ++ [.ignite 1 [2] (g 0)]),
      see (s [k, i] [] []) ([.rise false 0 none [0]] ++ p), see (s [k, axeRaider] [] []) [.rise false 0 none [0]]] =
    [some ([["恐龙摔跤手·俄式拳角禽龙", "恐龙摔跤手·西斯特玛剑龙"], ["巨斧袭击者"], [], [], ["恐龙摔跤手·潘克拉辛角龙", "剑角龙", "剑角龙"], []], [[8000,
      8000], [2000, 1900], [1700], [1, 0]]), none, none, some ([["恐龙摔跤手·俄式拳角禽龙", "恐龙摔跤手·潘克拉辛角龙"], ["巨斧袭击者"], [],
      [], ["恐龙摔跤手·西斯特玛剑龙", "恐龙摔跤手·西斯特玛剑龙"], []], [[8000, 8000], [2000, 2600], [1700], [1, 0]]), none,
      some ([["恐龙摔跤手·西斯特玛剑龙"], ["巨斧袭击者"], [], [], ["恐龙摔跤手·俄式拳角禽龙", "恐龙摔跤手·俄式拳角禽龙"], []], [[8000, 8000], [1900],
      [1700], [0]]), none, none, some ([["恐龙摔跤手·俄式拳角禽龙"], ["巨斧袭击者"], [], [], ["剑角龙"], []], [[8000, 8000],
      [2000], [1700], [1]]), none] := by decide +kernel

/-- 燕贝：把手卡·场上表侧表示的 1 只鸟兽族怪兽解放，从卡组把 1 只等级和它相同的鸟兽族怪兽加入手卡。等级不同的、其他种族的不行，卡组没有这样的怪兽不能发动；里侧表示的、其他种族的不能当代价，1 回合只能发动 1 张 -/
theorem puzzle899_cowrie_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := swallowsCowrie; let a := sonicDuck; let e := darkBat; let i := harpieLady;
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := [k] ++ h, monsters := m, deck := [e, i, giantSoldierOfStone, kurama], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.activate 0 none l] ++ p;
    [see (s [a] [y]) (u [2] ++ c 0), see (s [a] [y]) (u [2] ++ c 3), see (s [a] [y]) (u [2] ++ c 1),
      see (s [a] [y]) (u [2] ++ c 2), see (s [] [a.toMonster]) (u [0] ++ c 0),
      see (s [] [sonicDuck.toMonster .faceDown]) (u [0]), see (s [hyo] []) (u [2]),
      see (s [skyScout] [y]) (u [2] ++ c 1), see (s [peacock] [y]) (u [2]),
      see (s [k, a, a] [y]) (u [6] ++ c 0 ++ u [2])] =
    [some ([["巨斧袭击者"], ["巨斧袭击者"], ["暗黑蝙蝠"], [], ["音速鸭", "燕贝"], []], [[8000, 8000], [1700], [1700]]),
      some ([["巨斧袭击者"], ["巨斧袭击者"], ["鸭人"], [], ["音速鸭", "燕贝"], []], [[8000, 8000], [1700], [1700]]), none, none,
      some ([[], ["巨斧袭击者"], ["暗黑蝙蝠"], [], ["音速鸭", "燕贝"], []], [[8000, 8000], [], [1700]]), none, none,
      some ([["巨斧袭击者"], ["巨斧袭击者"], ["鹰身女郎"], [], ["鸟人", "燕贝"], []], [[8000, 8000], [1700], [1700]]), none,
      none] := by decide +kernel

/-- 魂之造型家：把自己场上 1 只怪兽解放（里侧表示的也可以），从卡组把 1 只原本攻击力和原本守备力的合计和它相同的怪兽加入手卡，1 回合只能用 1 次；合计不同的不行，卡组没有这样的怪兽不能发动，连接怪兽没有守备力不能当代价 -/
theorem puzzle899_sculptor_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := spiritSculptor; let a := opticlops; let e := geminiElf; let i := giantSoldierOfStone; let z := darkBlade;
    let r := special trafficGhost.toMonster .extra;
    let s := fun (m : List Monster) => State.setup
      { monsters := [k.toMonster] ++ m, deck := [i, z, e, a], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.ignite 0 l none] ++ p;
    [see (s [a.toMonster]) (u [1] ++ c 0), see (s [i.toMonster]) (u [1] ++ c 0), see (s [i.toMonster]) (u [1] ++ c 1),
      see (s [i.toMonster]) (u [1] ++ c 2), see (s [y]) (u [1]), see (s [a.toMonster]) (u [0] ++ c 0),
      see (s [r]) (u [1]), see (s [giantSoldierOfStone.toMonster .faceDown]) (u [1] ++ c 0)] =
    [none, some ([["魂之造型家"], ["巨斧袭击者"], ["岩石巨兵"], [], ["岩石巨兵"], []], [[8000, 8000], [1600], [1700]]),
      some ([["魂之造型家"], ["巨斧袭击者"], ["暗魔界的战士 暗黑之剑"], [], ["岩石巨兵"], []], [[8000, 8000], [1600], [1700]]), none,
      none, none, none, some ([["魂之造型家"], ["巨斧袭击者"], ["岩石巨兵"], [], ["岩石巨兵"], []], [[8000, 8000], [1600],
      [1700]])] := by decide +kernel

/-- 苦涩的默札：把自己场上 1 只怪兽解放，从卡组·墓地把 1 只种族·属性·等级和它相同、卡名不同的怪兽加入手卡；同名的、等级不同的、刚解放的那只都不行，没有这样的怪兽不能发动，超量怪兽不能当代价 -/
theorem puzzle899_escape_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let c := fun (i : Nat) => [Action.choose (some (.deck i false))];
    let k := painfulEscape; let a := giantSoldierOfStone; let e := theStatueOfEasterIsland; let i := minomushiWarrior;
    let r := stoneArmadiller;
    let s := fun (g : List Card) (m : List Monster) => State.setup
      { monsters := m, deck := [i, a, r], grave := g, spellTraps := [k.toSet, v] }
        { monsters := [y], spellTraps := [v] }; let w := fun (j : Nat) => [Action.choose (some (.gy j false))];
    let u := fun l => [Action.activateSet 0 none l] ++ p;
    [see (s [] [a.toMonster]) (u [0] ++ c 2), see (s [] [a.toMonster]) (u [0] ++ c 1),
      see (s [] [a.toMonster]) (u [0] ++ c 0), see (s [e, r] [i.toMonster]) (u [0] ++ w 0),
      see (s [e, r] [i.toMonster]) (u [0] ++ w 1), see (s [e] [i.toMonster]) (u [0] ++ w 1),
      see (s [] [y]) (u [0]), see (s [] [special gemKnightPearl.toMonster .extra]) (u [0])] =
    [some ([[], ["巨斧袭击者"], ["岩石犰狳"], [], ["岩石巨兵", "苦涩的默札"], []], [[8000, 8000], [], [1700]]), none, none,
      some ([[], ["巨斧袭击者"], ["复活节岛石像"], [], ["岩石犰狳", "岩之战士", "苦涩的默札"], []], [[8000, 8000], [], [1700]]), none,
      none, none, none] := by decide +kernel

/-- 怒气土器：丢弃手卡 1 只岩石族怪兽，从卡组把 1 只等级·属性和它相同的岩石族怪兽表侧攻击表示或者里侧守备表示特殊召唤，同名的也可以；等级或者属性不同的不行，其他种族的不能当代价，卡组没有这样的怪兽不能发动。
1 回合只能用这个卡名的效果 1 次，另一只也不行 -/
theorem puzzle899_doki_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.opp.hand,
          t.me.grave, t.opp.grave].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := dokiDoki; let a := giantSoldierOfStone; let e := stoneArmadiller; let i := prisman;
    let c := fun (i : Nat) (d : Bool) => [Action.choose (some (.deck i d))];
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [e, i, minomushiWarrior, a], spellTraps := [v] }
        { monsters := [y], spellTraps := [v] }; let q := k.toMonster;
    let u := fun l => [Action.ignite 0 l none] ++ p;
    [see (s [a] [q]) (u [0] ++ c 0 false), see (s [a] [q]) (u [0] ++ c 0 true), see (s [a] [q]) (u [0] ++ c 3 false),
      see (s [a] [q]) (u [0] ++ c 1 false), see (s [a] [q]) (u [0] ++ c 2 false), see (s [hyo] [q]) (u [0]),
      see (s [stoneDragon] [q]) (u [0]),
      see (s [a, a] [q, q]) (u [0] ++ c 0 false ++ [.ignite 1 [0] none])] =
    [some ([["怒气土器", "岩石犰狳"], ["巨斧袭击者"], [], [], ["岩石巨兵"], []], [[8000, 8000], [500, 800], [1700], [1, 1]]),
      some ([["怒气土器", "岩石犰狳"], ["巨斧袭击者"], [], [], ["岩石巨兵"], []], [[8000, 8000], [500, 800], [1700], [1, 0]]),
      some ([["怒气土器", "岩石巨兵"], ["巨斧袭击者"], [], [], ["岩石巨兵"], []], [[8000, 8000], [500, 1300], [1700], [1, 1]]),
      none, none, none, none, none] := by decide +kernel

/-! ## 残局 900：红莲之炎壁

自己手卡有红莲之炎壁（把自己墓地任意数量的「熔岩」怪兽除外，特殊召唤同样数量的熔岩衍生物，攻 0，守备表示）和宇宙女王（攻 2900，8 星），场上有加农炮兵（攻 1400；把自己场上 1 只怪兽解放，给与对方 500 伤害），
墓地有 3 只熔岩战士。对方场上有巨斧袭击者（攻 1700）。

3 只衍生物里 2 只解放来召唤宇宙女王，剩下的到主要阶段 2 给加农炮兵解放：1200 + 1400 + 500 × 3。 -/

def puzzle900 (lp : Nat) : State :=
  State.setup
    { hand := [searingFireWall, cosmoQueen], monsters := [cannonSoldier.toMonster],
      grave := [lavalWarrior, lavalWarrior, lavalWarrior] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle900_line :
    (puzzle900 4100).isLethal [.activate 0 none [3, 7, 11], .pass, .pass, .summon 0 [1, 2], .pass, .pass,
      .toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .toMain2, .ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none, .pass, .pass,
      .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

theorem puzzle900_wins : (puzzle900 4100).Wins := by win_search

theorem puzzle900_lp4101 : ¬ (puzzle900 4101).Wins := by no_win_search

/-- 红莲之炎壁：把自己墓地任意数量的「熔岩」怪兽除外，特殊召唤相同数量的熔岩衍生物（1 星，攻 0），守备表示；空位不够的话不能除外那么多，怪兽区满了不能发动，其他的怪兽不能当代价，1 只也不除外不行 -/
theorem puzzle900_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
          t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp,
          t.me.monsters.map fun m => if m.pos == .attack then 1 else 0]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := searingFireWall; let a := lavalWarrior; let e := lavalBurner;
    let s := fun (g : List Card) (m : List Monster) => State.setup
      { hand := [k], monsters := m, grave := g, spellTraps := [v] } { monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.activate 0 none l];
    [see (s [a, e, a, hyo] []) (u [3] ++ p), see (s [a, e, a, hyo] []) (u [3, 7, 11] ++ p),
      see (s [a, e, hyo] []) (u [11]), see (s [a, e, a] [y, y, y]) (u [3, 7, 11]),
      see (s [a, e, a] [y, y, y]) (u [3, 7] ++ p), see (s [a] []) (u []),
      see (s [a] [y, y, y, y, y]) (u [3])] =
    [some ([["熔岩衍生物"], ["巨斧袭击者"], ["熔岩焚烧者", "熔岩战士", "冰", "红莲之炎壁"], [], ["熔岩战士"], []], [[8000, 8000], [0],
      [1700], [0]]), some ([["熔岩衍生物", "熔岩衍生物", "熔岩衍生物"], ["巨斧袭击者"], ["冰", "红莲之炎壁"], [], ["熔岩战士", "熔岩焚烧者",
      "熔岩战士"], []], [[8000, 8000], [0, 0, 0], [1700], [0, 0, 0]]), none, none, some ([["巨斧袭击者", "巨斧袭击者",
      "巨斧袭击者", "熔岩衍生物", "熔岩衍生物"], ["巨斧袭击者"], ["熔岩战士", "红莲之炎壁"], [], ["熔岩战士", "熔岩焚烧者"], []], [[8000, 8000],
      [1700, 1700, 1700, 0, 0], [1700], [1, 1, 1, 0, 0]]), none, none] := by decide +kernel

/-- 生存本能：把自己墓地任意数量的恐龙族怪兽除外，自己回复那个数量×400 基本分；其他种族的不能当代价，1 只也不除外不行 -/
theorem puzzle900_instinct_rules :
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.grave, t.opp.grave, t.me.banished, t.opp.banished].map (·.map (·.name)),
        [[t.me.lp, t.opp.lp], t.atksOf .mine, t.atksOf .opp]);
    let p := [Action.pass, .pass];
    let v := compulsoryEvacuationDevice.toSet; let y := axeRaider.toMonster;
    let k := survivalInstinct; let a := sabersaurus; let e := uraby;
    let s := fun (g : List Card) => State.setup
      { grave := g, monsters := [y], spellTraps := [k.toSet, v] } { monsters := [y], spellTraps := [v] };
    let u := fun l => [Action.activateSet 0 none l];
    [see (s [a, e, a, hyo]) (u [3] ++ p), see (s [a, e, a, hyo]) (u [3, 7, 11] ++ p), see (s [a, hyo]) (u [3, 7]),
      see (s [a, hyo]) (u [7]), see (s [a]) (u [])] =
    [some ([["荒野盗龙", "剑角龙", "冰", "生存本能"], [], ["剑角龙"], []], [[8400, 8000], [1700], [1700]]), some ([["冰",
      "生存本能"], [], ["剑角龙", "荒野盗龙", "剑角龙"], []], [[9200, 8000], [1700], [1700]]), none, none, none] := by decide +kernel

end YuGiOh.Puzzles
