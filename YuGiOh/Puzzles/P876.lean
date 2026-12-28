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

end YuGiOh.Puzzles
