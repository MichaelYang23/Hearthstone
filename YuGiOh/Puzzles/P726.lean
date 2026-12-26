import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 726～750

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 726：新帝王翔风龙

自己场上有战士 戴·格雷法（攻 1700），手卡有新帝王翔风龙（把它和手卡 1 只怪兽丢弃，从墓地把 1 只龙族通常怪兽特殊召唤；送去墓地的场合，对方场上的怪兽的攻击力直到回合结束时下降 500）和青眼白龙（攻 3000），
墓地有绿宝石龙（攻 2400）；对手场上有冰霜腕龙（攻 2600）和恶魔士兵（攻 1900），基本分 1600。

丢弃的是青眼白龙，对象也可以是刚丢弃的它；攻击的是恶魔士兵：3000 - 1400。 -/

def puzzle726 (lp : Nat) : State :=
  State.setup { hand := [neoKaiserGlider, blueEyesWhiteDragon], monsters := [warriorDaiGrepher.toMonster],
                grave := [lusterDragon2] }
    { lp, monsters := [frostosaurus.toMonster, archfiendSoldier.toMonster] }

theorem puzzle726_line :
    (puzzle726 1600).isLethal [.activate 0 (some (.grave .mine 2)) [0], .pass, .pass, .trigger 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle726_wins : (puzzle726 1600).Wins := by win_search

theorem puzzle726_lp1601 : ¬ (puzzle726 1601).Wins := by no_win_search

/-- 超信地旋回（密码 22866836）的替身：无限起动 龙铲式挖掘机把它从卡组加入手卡。

导入不了（变更自己超量怪兽的表示形式，再破坏对方的卡），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def spinTurn : Card :=
  { name := "超信地旋回", kind := .trap .normal .free .nothing, ifControl := [{ count := 99 }] }

/-- 超接地展开（密码 96462121）的替身：无限起动 巨蟹式起重机把它从卡组加入手卡。

导入不了（在超量怪兽上面重叠超量召唤），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def outriggerExtension : Card :=
  { name := "超接地展开", kind := .spell .continuous .nothing, ifControl := [{ count := 99 }] }

/-- 无限起动 巨蟹式起重机、无限起动 龙铲式挖掘机：解放 1 只地属性机械族怪兽（里侧表示的也可以，战士族的不行），从手卡守备表示特殊召唤，这个卡名的这个效果 1 回合只能用 1 次；把墓地 1 只机械族怪兽除外，
从卡组把超接地展开、超信地旋回加入手卡，卡组里没有的话不能发动，1 回合也只能用 1 次。结果是（怪兽和表示形式，自己的手卡、卡组、墓地） -/
theorem puzzle726_rules :
    let s := fun (h : List Card) (m : List Monster) (d g : List Card) => State.setup
      { hand := h, monsters := m, deck := d, grave := g } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos), [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name));
    let p := [.pass, .pass];
    let r := fun (i j : Nat) => [Action.rise false i none [j]] ++ p;
    let k := fun (i j : Nat) => [Action.ignite i [j] none] ++ p;
    let x := infinitrackCrabCrane;
    let y := infinitrackDragShovel;
    let o := [axeRaider.toMonster, inpachi.toMonster, cycroid.toMonster .faceDown];
    let g := [axeRaider, zoa, mechanicalchaser];
    let d := [oops, outriggerExtension, spinTurn];
    [see (s [x, y] o d g) (r 0 1), see (s [x, y] o d g) (r 1 2), see (s [x, y] o d g) (r 0 0),
      see (s [x, x] (o ++ [inpachi.toMonster]) d g) (r 0 1 ++ r 0 1),
      see (s [] [x.toMonster] d g) (k 0 2 ++ [.choose (some (.deck 1 false))]), see (s [] [x.toMonster] d g) (k 0 0),
      see (s [] [y.toMonster] d g) (k 0 2 ++ [.choose (some (.deck 2 false))]),
      see (s [] [x.toMonster] [oops] g) (k 0 2),
      see (s [] [x.toMonster, x.toMonster] (d ++ [outriggerExtension]) (g ++ [inpachi]))
        (k 0 2 ++ [.choose (some (.deck 1 false))] ++ k 1 2)] =
    [some ([("巨斧袭击者", .attack), ("单车机人", .faceDown), ("无限起动 巨蟹式起重机", .defense)], [["无限起动 龙铲式挖掘机"], ["误爆",
      "超接地展开", "超信地旋回"], ["巨斧袭击者", "恶魔兽灵", "机械猎手", "大木人18"]]), some ([("巨斧袭击者", .attack), ("大木人18", .attack),
      ("无限起动 龙铲式挖掘机", .defense)], [["无限起动 巨蟹式起重机"], ["误爆", "超接地展开", "超信地旋回"], ["巨斧袭击者", "恶魔兽灵", "机械猎手",
      "单车机人"]]), none, none, some ([("无限起动 巨蟹式起重机", .attack)], [["超接地展开"], ["误爆", "超信地旋回"], ["巨斧袭击者",
      "恶魔兽灵"]]), none, some ([("无限起动 龙铲式挖掘机", .attack)], [["超信地旋回"], ["误爆", "超接地展开"], ["巨斧袭击者", "恶魔兽灵"]]),
      none, none] := by decide +kernel

/-- 无限起动 削石臂掘进机：把墓地的它除外，墓地正好 5 只别的地属性机械族怪兽回到卡组，抽 2 张（卡组至少要有 2 张）；其中 1 只被 D.D.乌鸦除外了的话，剩下的还是回到卡组，还是抽 2 张。
从手卡特殊召唤的效果和墓地的效果 1 回合各能用 1 次。结果是（自己的怪兽、手卡、卡组、墓地、除外的卡） -/
theorem puzzle726_tunneller_rules :
    let s := fun (h : List Card) (m : List Monster) (d g : List Card) => State.setup
      { hand := h, monsters := m, deck := d, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet], hand := [dDCrow] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.hand, t.me.deck, t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let p := [.pass, .pass];
    let u := fun (i : Nat) l => [Action.activateGrave i (some (.graves l []))];
    let n := infinitrackTunneller;
    let g := [n, inpachi, cycroid, axeRaider, oniTankT34, roboyarou, mechanicalchaser, infinitrackDragShovel];
    let d := [oops, darkHole, umi];
    [see (s [] [] d g) (u 0 [0, 1, 3, 4, 6] ++ p), see (s [] [] d g) (u 0 [0, 1, 3, 4]),
      see (s [] [] d g) (u 0 [0, 1, 3, 4, 5]), see (s [] [] [oops] g) (u 0 [0, 1, 3, 4, 6]),
      see (s [] [] d g) (u 0 [0, 1, 3, 4, 6] ++ [.activate 0 (some (.grave .mine 1))] ++ p),
      see (s [n] [robolady.toMonster] d g) ([.rise false 0 none [0]] ++ p ++ u 0 [0, 1, 3, 4, 6] ++ p)] =
    [some [[], ["误爆", "黑洞"], ["海", "无限起动 龙铲式挖掘机", "稀有金属战士", "鬼坦克T-34", "单车机人", "大木人18"], ["巨斧袭击者",
      "机械猎手"], ["无限起动 削石臂掘进机"]], none, none, none, some [[], ["误爆", "黑洞"], ["海", "无限起动 龙铲式挖掘机", "稀有金属战士",
      "鬼坦克T-34", "大木人18"], ["巨斧袭击者", "机械猎手"], ["无限起动 削石臂掘进机", "单车机人"]], some [["无限起动 削石臂掘进机"], ["误爆",
      "黑洞"], ["海", "无限起动 龙铲式挖掘机", "稀有金属战士", "鬼坦克T-34", "单车机人", "大木人18"], ["巨斧袭击者", "机械猎手",
      "稀有金属女郎"],
      ["无限起动 削石臂掘进机"]]] := by decide +kernel

/-- 无限起动 残暴推土机：从手卡特殊召唤成功的话，从卡组把 1 只别的「无限起动」怪兽守备表示特殊召唤，效果无效（无限起动 巨蟹式起重机的效果不能发动）；之后这回合不是地属性机械族的怪兽不能特殊召唤
（机械猎手是暗属性，不行；不用这个效果的话可以）。墓地的它不能发动。结果是（怪兽和表示形式，自己的手卡、卡组、墓地） -/
theorem puzzle726_dozer_rules :
    let s := fun (h : List Card) (d g : List Card) => State.setup
      { hand := h, monsters := [inpachi.toMonster, axeRaider.toMonster], deck := d, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos), [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name));
    let p := [.pass, .pass];
    let b := infinitrackBrutalDozer;
    let d := [infinitrackTunneller, b, infinitrackCrabCrane, outriggerExtension];
    let r := [Action.rise false 0 none [0]] ++ p;
    let t := r ++ [.trigger 0 none] ++ p ++ [.choose (some (.deck 2 true))];
    let k := fun (i : Nat) => [Action.activate 0 (some (.grave .mine i))] ++ p;
    let g := [mechanicalchaser, infinitrackDragShovel, axeRaider];
    [see (s [b] d g) t, see (s [b] d g) (r ++ [.trigger 0 none] ++ p ++ [.choose (some (.deck 1 true))]),
      see (s [b, monsterReborn] d g) (t ++ k 0), see (s [b, monsterReborn] d g) (t ++ k 1),
      see (s [b, monsterReborn] d g) (r ++ .pass :: p ++ k 0),
      see (s [b] d g) (t ++ [.ignite 2 [0] none]),
      see (s [] d [b]) [.activateGrave 0 none]] =
    [some ([("巨斧袭击者", .attack), ("无限起动 残暴推土机", .defense), ("无限起动 巨蟹式起重机", .defense)], [[], ["无限起动 削石臂掘进机",
      "无限起动 残暴推土机", "超接地展开"], ["机械猎手", "无限起动 龙铲式挖掘机", "巨斧袭击者", "大木人18"]]), none, none, some ([("巨斧袭击者",
      .attack), ("无限起动 残暴推土机", .defense), ("无限起动 巨蟹式起重机", .defense), ("无限起动 龙铲式挖掘机", .attack)], [[],
      ["无限起动 削石臂掘进机", "无限起动 残暴推土机", "超接地展开"], ["机械猎手", "巨斧袭击者", "大木人18", "死者苏生"]]), some ([("巨斧袭击者", .attack),
      ("无限起动 残暴推土机", .defense), ("机械猎手", .attack)], [[], ["无限起动 削石臂掘进机", "无限起动 残暴推土机", "无限起动 巨蟹式起重机", "超接地展开"],
      ["无限起动 龙铲式挖掘机", "巨斧袭击者", "大木人18", "死者苏生"]]), some ([("巨斧袭击者", .attack), ("无限起动 残暴推土机", .defense),
      ("无限起动 巨蟹式起重机", .defense)], [[], ["无限起动 削石臂掘进机", "无限起动 残暴推土机", "超接地展开"], ["无限起动 龙铲式挖掘机", "巨斧袭击者",
      "大木人18"]]), none] := by decide +kernel

/-! ## 残局 727：无限起动 残暴推土机

自己场上有鬼坦克T-34（地属性机械族，攻 1400），手卡有无限起动 残暴推土机（解放 1 只地属性机械族怪兽，从手卡守备表示特殊召唤；从手卡特殊召唤成功的话，从卡组把 1 只别的「无限起动」怪兽特殊召唤，
这回合只能特殊召唤地属性机械族怪兽）、巨斧袭击者（攻 1700）和限制解除（自己的机械族怪兽攻击力变成 2 倍），卡组有无限起动 巨蟹式起重机和无限起动 削石臂掘进机，额外卡组有电影之骑士 盖亚剑士（连接 3，地属性机械族，攻 2600）
和终焉守护者 阿德琉斯（5 阶，暗属性战士族）；对手场上有恶魔士兵（攻 1900），基本分 3300。

不能超量召唤终焉守护者 阿德琉斯，三只怪兽作素材连接召唤电影之骑士 盖亚剑士：5200 - 1900。 -/

def puzzle727 (lp : Nat) : State :=
  State.setup { hand := [infinitrackBrutalDozer, axeRaider, limiterRemoval], monsters := [oniTankT34.toMonster],
                deck := [infinitrackCrabCrane, infinitrackTunneller],
                extra := [gaiaSaberTheLightningShadow, adreusKeeperOfArmageddon] }
    { lp, monsters := [archfiendSoldier.toMonster] }

theorem puzzle727_line :
    (puzzle727 3300).isLethal [.summon 1 [], .pass, .pass, .rise false 0 none [0], .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 true)), .extraSummon 0 [0, 1, 2] false (.emz false),
      .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle727_wins : (puzzle727 3300).Wins := by win_search

theorem puzzle727_lp3301 : ¬ (puzzle727 3301).Wins := by no_win_search

/-- 摇海鱼 枯叶海龙：召唤成功时从卡组把 1 只别的鱼族怪兽送去墓地；把墓地的它除外，墓地正好 3 只鱼族怪兽回到卡组，抽 1 张（卡组要有卡）。两个效果 1 回合各能用 1 次。结果是（自己的手卡、卡组、墓地、除外的卡） -/
theorem puzzle727_rules :
    let s := fun (h d g : List Card) => State.setup
      { hand := h, deck := d, grave := g } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let p := [.pass, .pass];
    let n := lifelessLeaffish;
    let u := fun l => [Action.activateGrave 0 (some (.graves l []))] ++ p;
    let g := [n, greatWhite, aquaSnake, c7ColoredFish, flyingFish];
    let d := [oops, n, souleater];
    [see (s [n] d []) ([.summon 0 [], .trigger 0 none] ++ p ++ [.choose (some (.deck 2 false))]),
      see (s [n] d []) ([.summon 0 [], .trigger 0 none] ++ p ++ [.choose (some (.deck 1 false))]),
      see (s [n] [oops, n] []) [.summon 0 [], .trigger 0 none], see (s [] d g) (u [0, 2, 3]),
      see (s [] d g) (u [0, 1, 2]), see (s [] d g) (u [0, 2]), see (s [] [] g) (u [0, 2, 3]),
      see (s [n] d g) ([.summon 0 [], .trigger 0 none] ++ p ++ [.choose (some (.deck 2 false))] ++ u [0, 2, 3])] =
    [some [[], ["误爆", "摇海鱼 枯叶海龙"], ["食魂鱼"], []], none, none, some [["误爆"], ["摇海鱼 枯叶海龙", "食魂鱼", "飞鱼", "彩虹鱼",
      "大白鲨"], ["水蛇"], ["摇海鱼 枯叶海龙"]], none, none, none, some [["误爆"], ["摇海鱼 枯叶海龙", "飞鱼", "彩虹鱼", "大白鲨"], ["水蛇",
      "食魂鱼"], ["摇海鱼 枯叶海龙"]]] := by decide +kernel

/-- 超级量子必杀 阿尔方球（密码 72332074）的替身：超级量子战士 蓝光层把它从卡组加入手卡、从墓地洗回卡组。

导入不了（要 3 种以上的「超级量子战士」，让对方从场上选卡洗回卡组），这里只写卡名和种类，写成总是不能发动
（`ifControl`：要 99 只怪兽）。 -/
def superQuantalAlphanSpike : Card :=
  { name := "超级量子必杀 阿尔方球", kind := .spell .normal .nothing, series := ["Super Quant"],
    ifControl := [{ count := 99 }] }

/-- 超级量子战士 蓝光层：召唤成功时从卡组把 1 张别的「超级量子」卡加入手卡；被送去墓地的话，墓地最多 3 张「超级量子」卡回到卡组（包括它自己），1 回合 1 次，第二只被加农炮兵解放也不能用。
结果是（自己的手卡、卡组、墓地） -/
theorem puzzle727_layer_rules :
    let s := fun (h : List Card) (m : List Monster) (d g : List Card) => State.setup
      { hand := h, monsters := m, deck := d, grave := g }
      { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let p := [.pass, .pass];
    let b := superQuantumBlueLayer;
    let k := cannonSoldier.toMonster;
    let z := superQuantalAlphanSpike;
    let u := fun l => [Action.ignite 0 [1] none] ++ p ++ [.trigger 0 (some (.graves l []))] ++ p;
    let v := [Action.summon 0 [], .trigger 0 none];
    let g := [z, axeRaider, b];
    [see (s [b] [] [oops, b, z] []) (v ++ p ++ [.choose (some (.deck 2 false))]), see (s [b] [] [oops, b] []) v,
      see (s [] [k, b.toMonster] [oops] g) (u [0, 2, 3]), see (s [] [k, b.toMonster] [oops] g) (u [3]),
      see (s [] [k, b.toMonster] [oops] g) (u [0, 1]),
      see (s [] [k, b.toMonster, b.toMonster] [oops] [axeRaider]) (u [1] ++ u [1])] =
    [some [["超级量子必杀 阿尔方球"], ["误爆", "超级量子战士 蓝光层"], []], none, some [[], ["误爆", "超级量子战士 蓝光层", "超级量子战士 蓝光层",
      "超级量子必杀 阿尔方球"], ["巨斧袭击者"]], some [[], ["误爆", "超级量子战士 蓝光层"], ["超级量子必杀 阿尔方球", "巨斧袭击者", "超级量子战士 蓝光层"]], none,
      none] := by decide +kernel

/-! ## 残局 728：守墓的石板和降灵的仪式

自己手卡有守墓的石板（墓地 2 只「守墓」怪兽加入手卡），场上有里侧表示的降灵的仪式（把墓地 1 只「守墓」怪兽特殊召唤），墓地有守墓的咒术师（攻 800；召唤·反转召唤·特殊召唤成功的话给与 500 伤害）、
守墓的长枪兵（攻 1500，贯穿）和守墓的召唤师（攻 1200）；对手场上有守备表示的白骨（守 200），基本分 2600。

守墓的咒术师和守墓的长枪兵都要上场，守墓的长枪兵先攻击：500 + 1300 + 800。 -/

def puzzle728 (lp : Nat) : State :=
  State.setup { hand := [gravekeepersStele], spellTraps := [riteOfSpirit.toSet],
                grave := [gravekeepersCurse, gravekeepersSpearSoldier, gravekeepersRecruiter] }
    { lp, monsters := [skullServant.toMonster .defense] }

theorem puzzle728_line :
    (puzzle728 2600).isLethal [.activate 0 (some (.graves [0, 1] [])), .pass,
      .activateSet 0 (some (.grave .mine 0)) [], .pass, .pass, .trigger 0 none, .pass, .pass, .summon 0 [],
      .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle728_wins : (puzzle728 2600).Wins := by win_search

theorem puzzle728_lp2601 : ¬ (puzzle728 2601).Wins := by no_win_search

/-- 新帝王翔风龙：对象是自己墓地的龙族通常怪兽，可以是刚丢弃的青眼白龙，但丢弃之前墓地里就要有一只；武装龙 LV3 是效果怪兽，不行；丢弃的要是怪兽。送去墓地时对方表侧表示的怪兽攻击力下降 500，最低是 0。
两个效果 1 回合各能用 1 次，第二张不能再从手卡发动。结果是（自己的怪兽、手卡、墓地，对手的怪兽的攻击力） -/
theorem puzzle728_rules :
    let s := fun (h g : List Card) (o : List Monster) => State.setup
      { hand := h, deck := [oops], grave := g }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.hand, t.me.grave].map fun l => l.map (·.name), t.atksOf .opp);
    let p := [.pass, .pass];
    let u := fun (i j : Nat) => [Action.activate 0 (some (.grave .mine i)) [j]] ++ p;
    let n := neoKaiserGlider;
    let g := [lusterDragon2, axeRaider, armedDragonLV3];
    let e := blueEyesWhiteDragon;
    let o := [e.toMonster, armoredZombie.toMonster, axeRaider.toMonster .faceDown, skullServant.toMonster];
    [see (s [n, hinotama, e] g o) (u 0 1 ++ .pass :: p), see (s [n, e] g o) (u 4 0 ++ .pass :: p),
      see (s [n, e] g o) (u 4 0 ++ [.trigger 0 none] ++ p), see (s [n, e] [axeRaider] o) (u 2 0),
      see (s [n, hinotama] g o) (u 0 0), see (s [n, axeRaider] g o) (u 1 0), see (s [n, axeRaider] g o) (u 2 0),
      see (s [n, n, axeRaider, axeRaider] g o) (u 0 1 ++ .pass :: p ++ u 0 0)] =
    [some ([["绿宝石龙"], ["火球"], ["巨斧袭击者", "武装龙 LV3", "新帝王翔风龙", "青眼白龙"]], [3000, 1500, 1700, 300]),
      some ([["青眼白龙"], [], ["绿宝石龙", "巨斧袭击者", "武装龙 LV3", "新帝王翔风龙"]], [3000, 1500, 1700, 300]),
      some ([["青眼白龙"], [], ["绿宝石龙", "巨斧袭击者", "武装龙 LV3", "新帝王翔风龙"]], [2500, 1000, 1700, 0]), none, none, none,
      none, none] := by decide +kernel

/-- 新宇宙（密码 42015635）的替身：新宇宙引导者把它从卡组、墓地加入手卡。

导入不了（场上「元素英雄 新宇侠」和用它作融合素材的怪兽的攻击力上升），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def neoSpace : Card :=
  { name := "新宇宙", kind := .spell .field .nothing, series := ["Neo Space", "Neos"], ifControl := [{ count := 99 }] }

/-- 从手卡丢弃自己、从卡组或者墓地拿 1 张卡：先史遗产 水晶头骨（自己场上要有表侧表示的「先史遗产」怪兽；拿另外 1 只「先史遗产」怪兽；1 回合 1 次）、新宇宙引导者（拿新宇宙，次数没有限制）；卡组和墓地都没有的话不能发动。
结果是（自己的手卡、卡组、墓地） -/
theorem puzzle728_search_rules :
    let s := fun (h : List Card) (m : List Monster) (d g : List Card) => State.setup
      { hand := h, monsters := m, deck := d, grave := g } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let a := [Action.activate 0 none, .pass, .pass];
    let c := chronomalyCrystalSkull;
    let m := [chronomalyGoldenJet.toMonster];
    let d := [oops, chronomalyMoai, c];
    let g := [axeRaider, chronomalyCrystalBones];
    let n := neoSpacePathfinder;
    [see (s [c] m d g) (a ++ [.choose (some (.deck 1 false))]), see (s [c] m d g) (a ++ [.choose (some (.gy 1 false))]),
      see (s [c] m d g) (a ++ [.choose (some (.deck 2 false))]), see (s [c] [axeRaider.toMonster] d g) a,
      see (s [c] [chronomalyGoldenJet.toMonster .faceDown] d g) a, see (s [c] m [oops, c] []) a,
      see (s [c, c] m d g) (a ++ [.choose (some (.deck 1 false))] ++ a),
      see (s [n] [] [oops, neoSpace] []) (a ++ [.choose (some (.deck 1 false))]),
      see (s [n, n] [] [oops, neoSpace] [neoSpace])
        (a ++ [.choose (some (.gy 0 false))] ++ a ++ [.choose (some (.deck 1 false))]),
      see (s [n] [] [oops, umi] [umi]) a] =
    [some [["先史遗产 摩艾石像"], ["误爆", "先史遗产 水晶头骨"], ["巨斧袭击者", "先史遗产 水晶骨架", "先史遗产 水晶头骨"]], some [["先史遗产 水晶骨架"], ["误爆",
      "先史遗产 摩艾石像", "先史遗产 水晶头骨"], ["巨斧袭击者", "先史遗产 水晶头骨"]], none, none, none, none, none, some [["新宇宙"], ["误爆"],
      ["新宇宙引导者"]], some [["新宇宙", "新宇宙"], ["误爆"], ["新宇宙引导者", "新宇宙引导者"]], none] := by decide +kernel

/-- 不死世界（密码 4064256）的替身：不死支配者把它从墓地加入手卡。

导入不了（场上和墓地的怪兽都变成不死族），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def zombieWorld : Card :=
  { name := "不死世界", kind := .spell .field .nothing, ifControl := [{ count := 99 }] }

/-- 不死支配者：解放自己，把墓地 1 张不死世界加入手卡，别的场地魔法卡不行；它不能特殊召唤。结果是（自己的怪兽、手卡、墓地） -/
theorem puzzle728_ruler_rules :
    let s := fun (h : List Card) (m : List Monster) (g : List Card) => State.setup
      { hand := h, monsters := m, deck := [oops], grave := g } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.hand, t.me.grave].map fun l => l.map (·.name);
    let k := fun (i : Nat) => [Action.ignite 0 [0] (some (.grave .mine i)), .pass, .pass];
    let m := [immortalRuler.toMonster];
    let g := [umi, zombieWorld];
    [see (s [] m g) (k 1), see (s [] m g) (k 0), see (s [] m [umi]) (k 0),
      see (s [monsterReborn] [] [immortalRuler]) [.activate 0 (some (.grave .mine 0))]] =
    [some [[], ["不死世界"], ["海", "不死支配者"]], none, none, none] := by decide +kernel

/-! ## 残局 729：魔轰神 利威坦

自己场上有魔轰神 利威坦（攻 3000；在场上被破坏送去墓地的话，墓地最多 3 只「魔轰神」怪兽加入手卡）和里侧表示的雷破（丢弃 1 张手卡，破坏场上 1 张卡），手卡有黑洞，
墓地有魔轰神 路里（攻 200；从手卡丢弃去墓地的话特殊召唤）、魔轰神 加尔巴斯（攻 1500）和魔轰神 乌尔史特斯（攻 1500；自己手卡 2 张以下的话，自己场上的「魔轰神」怪兽攻击力上升 400）；
对手场上有青眼白龙（攻 3000）和里侧表示的炸裂装甲，基本分 2500。

用黑洞把自己的魔轰神 利威坦也破坏，召唤魔轰神 乌尔史特斯；雷破丢弃的是魔轰神 路里，破坏炸裂装甲：1900 + 600。 -/

def puzzle729 (lp : Nat) : State :=
  State.setup { hand := [darkHole], monsters := [fabledLeviathan.toMonster], spellTraps := [raigekiBreak.toSet],
                grave := [fabledLurrie, fabledGallabas, fabledUrustos] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle729_line :
    (puzzle729 2500).isLethal [.activate 0 none, .pass, .pass, .trigger 0 (some (.graves [0, 2] [])), .pass,
      .pass, .activateSet 0 (some (.spellTrap .opp 0)) [0], .pass, .pass, .trigger 0 none, .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle729_wins : (puzzle729 2500).Wins := by win_search

theorem puzzle729_lp2501 : ¬ (puzzle729 2501).Wins := by no_win_search

/-- 被战斗破坏送去墓地时的必发效果：支援犬（自己墓地 1 张「元素英雄」卡和 1 张融合加入手卡，两种都要有；英雄标记不是「元素英雄」卡）、凯尔多（对方墓地正好 2 张卡回到卡组）、
由魔界到现世的巴士（哪一方的墓地都可以，1 只别的怪兽回到卡组）。结果是（自己的手卡、卡组、墓地，对手的卡组、墓地） -/
theorem puzzle729_rules :
    let s := fun (m : Card) (g o : List Card) (w : Card) => State.setup
      { monsters := [m.toMonster], hand := [hinotama], deck := [oops], grave := g }
      { monsters := [w.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet], deck := [umi], grave := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave, t.opp.deck, t.opp.grave].map fun l => l.map (·.name);
    let p := [.pass, .pass];
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0)] ++ p ++ p;
    let u := fun t => b ++ [.trigger 0 (some t)] ++ p;
    let g := [polymerization, elementalHEROSparkman, axeRaider, heroSignal];
    let o := [axeRaider, hinotama, geminiElf];
    let e := blueEyesWhiteDragon;
    [see (s wroughtweiler g [] e) (u (.graves [0, 1] [])), see (s wroughtweiler g [] e) (u (.graves [1, 2] [])),
      see (s wroughtweiler g [] e) (u (.graves [0, 2] [])),
      see (s keldo [] o e) (u (.graves [] [0, 1])), see (s keldo [] o e) (u (.graves [] [0])),
      see (s keldo [axeRaider] o e) (u (.graves [0] [1])),
      see (s tourBusFromTheUnderworld [axeRaider] o e) (u (.graves [0] [])),
      see (s tourBusFromTheUnderworld [axeRaider] o e) (u (.graves [] [2])),
      see (s tourBusFromTheUnderworld [axeRaider] o e) (u (.graves [1] [])),
      see (s tourBusFromTheUnderworld [axeRaider] o e) (u (.graves [] [1]))] =
    [some [["火球", "融合", "元素英雄 电光侠"], ["误爆"], ["巨斧袭击者", "英雄标记", "支援犬"], ["海"], []], none, none, some [["火球"],
      ["误爆"], ["凯尔多"], ["海", "火球", "巨斧袭击者"], ["双生精灵"]], none, none, some [["火球"], ["误爆", "巨斧袭击者"],
      ["由魔界到现世的巴士"], ["海"], ["巨斧袭击者", "火球", "双生精灵"]], some [["火球"], ["误爆"], ["巨斧袭击者", "由魔界到现世的巴士"], ["海",
      "双生精灵"], ["巨斧袭击者", "火球"]], none, none] := by decide +kernel

/-- 破戒僧 鸾亲：被对方的卡从场上送去墓地的话，对方墓地 1 只怪兽除外：被炸裂装甲破坏、被对方的怪兽战斗破坏都可以；自己用加农炮兵解放的话不行。结果是（自己的墓地，对手的墓地、除外的卡） -/
theorem puzzle729_ranshin_rules :
    let s := fun (m : List Monster) (h t o : List Card) => State.setup
      { monsters := m, hand := h, deck := [oops], grave := [geminiElf] }
      { spellTraps := t.map (·.toSet) ++ [mysticalSpaceTyphoon.toSet], monsters := [blueEyesWhiteDragon.toMonster],
        grave := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.grave, t.opp.grave, t.opp.banished].map fun l => l.map (·.name);
    let p := [.pass, .pass];
    let r := anarchistMonkRanshin.toMonster;
    let c := cannonSoldier.toMonster;
    let o := [hinotama, axeRaider];
    let a := [Action.toBattle] ++ p ++ [.attack 0 (some 0)];
    let k := a ++ [.pass, .activateSet 0 none] ++ p;
    let b := fun (i : Nat) => [Action.trigger 0 (some (.graves [] [i]))] ++ p;
    [see (s [r] [] [sakuretsuArmor] o) (k ++ b 1), see (s [r] [] [sakuretsuArmor] o) (k ++ b 0),
      see (s [r] [] [] o) (a ++ p ++ p ++ b 1), see (s [c, r] [] [] o) ([.ignite 0 [1] none] ++ p ++ b 1),
      see (s [c, r] [] [] o) ([.ignite 0 [1] none] ++ p)] =
    [some [["双生精灵", "破戒僧 鸾亲"], ["火球", "炸裂装甲"], ["巨斧袭击者"]], none, some [["双生精灵", "破戒僧 鸾亲"], ["火球"], ["巨斧袭击者"]],
      none, some [["双生精灵", "破戒僧 鸾亲"], ["火球", "巨斧袭击者"], []]] := by decide +kernel

/-- 魔轰神 利威坦：在场上被破坏送去墓地的话，自己墓地最多 3 只「魔轰神」怪兽加入手卡，可以是它自己；同调怪兽回到额外卡组；别的怪兽、4 只都不行；可以不发动。结果是（自己的手卡、墓地、额外卡组） -/
theorem puzzle729_leviathan_rules :
    let s := fun (g : List Card) (o : List Monster) => State.setup
      { monsters := [fabledLeviathan.toMonster], deck := [oops], grave := g, extra := [scrapArchfiend] }
      { monsters := o, spellTraps := [sakuretsuArmor.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave, t.me.extra].map fun l => l.map (·.name);
    let p := [.pass, .pass];
    let k := [Action.toBattle] ++ p ++ [.attack 0 (some 0), .pass, .activateSet 0 none] ++ p;
    let b := fun l => [Action.trigger 0 (some (.graves l []))] ++ p;
    let g := [fabledLurrie, axeRaider, { fabledValkyrus with proper := true }, fabledUrustos, fabledOltro];
    let o := [blueEyesWhiteDragon.toMonster];
    [see (s g o) (k ++ b [0, 2, 3]), see (s g o) (k ++ b [5]), see (s g o) (k ++ b [0, 1]),
      see (s g o) (k ++ b [0, 2, 3, 4]), see (s g o) (k ++ .pass :: p)] =
    [some [["魔轰神 路里", "魔轰神 乌尔史特斯"], ["巨斧袭击者", "魔轰神 欧特罗", "魔轰神 利威坦"], ["废铁死亡恶魔", "魔轰神 瓦尔基鲁斯"]], some [[],
      ["魔轰神 路里", "巨斧袭击者", "魔轰神 瓦尔基鲁斯", "魔轰神 乌尔史特斯", "魔轰神 欧特罗"], ["废铁死亡恶魔", "魔轰神 利威坦"]], none, none, some [[],
      ["魔轰神 路里", "巨斧袭击者", "魔轰神 瓦尔基鲁斯", "魔轰神 乌尔史特斯", "魔轰神 欧特罗", "魔轰神 利威坦"], ["废铁死亡恶魔"]]] := by decide +kernel

/-! ## 残局 730：来自暗黑的军势

自己手卡有暗黑界的取引（双方抽 1 张，然后丢弃 1 张手卡），场上有里侧表示的来自暗黑的军势（墓地 2 只「暗黑界」怪兽加入手卡），卡组有误爆，墓地有暗黑界的尖兵 贝基（攻 1600；被效果从手卡丢弃的话特殊召唤）、
暗黑界的刺客 卡其（被效果从手卡丢弃的话破坏场上 1 只怪兽）、暗黑界的骑士 祖尔（攻 1800）和暗黑界的策士 格林；对手场上有冰霜腕龙（攻 2600），手卡和卡组各有 1 张火球，基本分 1800。

拿回来的是暗黑界的刺客 卡其和暗黑界的骑士 祖尔，丢弃前一只破坏冰霜腕龙，召唤后一只直接攻击。 -/

def puzzle730 (lp : Nat) : State :=
  State.setup { hand := [darkWorldDealings], spellTraps := [theForcesOfDarkness.toSet], deck := [oops],
                grave := [beiigeVanguardOfDarkWorld, kahkkiGuerillaOfDarkWorld, zureKnightOfDarkWorld,
                  grenTacticianOfDarkWorld] }
    { lp, monsters := [frostosaurus.toMonster], hand := [hinotama], deck := [hinotama] }

theorem puzzle730_line :
    (puzzle730 1800).isLethal [.activate 0 none, .pass, .activateSet 0 (some (.graves [1, 2] [])) [], .pass,
      .pass, .choose (some (.discard [0])), .choose (some (.discard [0])), .trigger 0 (some (.monster .opp 0)),
      .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle730_wins : (puzzle730 1800).Wins := by win_search

theorem puzzle730_lp1801 : ¬ (puzzle730 1801).Wins := by no_win_search

/-- 调皮宝贝捣蛋记（密码 43664494）的替身：调皮宝贝喔喔鸡把它从卡组加入手卡。

导入不了（丢弃「调皮宝贝」卡特殊召唤衍生物），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def prankKidsPranks : Card :=
  { name := "调皮宝贝捣蛋记", kind := .spell .continuous .nothing, series := ["Prank-Kids"], ifControl := [{ count := 99 }] }

/-- 调皮宝贝·水滴娃（密码 55725117）的替身：调皮宝贝喔喔鸡的素材，又被它从墓地加入手卡。

导入不了（作为「调皮宝贝」怪兽的素材时的效果），这里只写卡名和数值。 -/
def prankKidsDropsies : Card :=
  { name := "调皮宝贝·水滴娃",
    kind := .monster { level := 2, atk := 1000, dfn := 1000, race := .aqua, attr := .water },
    series := ["Prank-Kids"] }

/-- 调皮宝贝·火灯娃（密码 18236002）的替身：调皮宝贝喔喔鸡的素材，又被它从墓地加入手卡。

导入不了（作为「调皮宝贝」怪兽的素材时的效果），这里只写卡名和数值。 -/
def prankKidsLampsies : Card :=
  { name := "调皮宝贝·火灯娃",
    kind := .monster { level := 3, atk := 1500, dfn := 500, race := .pyro, attr := .fire },
    series := ["Prank-Kids"] }

/-- 调皮宝贝喔喔鸡：连接召唤成功时从卡组把 1 张「调皮宝贝」魔法·陷阱卡加入手卡；解放自己，墓地正好 2 张卡名不同的「调皮宝贝」卡加入手卡，连接怪兽不行。结果是（自己的手卡、卡组、墓地） -/
theorem puzzle730_rules :
    let s := fun (m : List Monster) (d g : List Card) => State.setup
      { monsters := m, deck := d, grave := g, extra := [prankKidsDodoDoodleDoo] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let p := [.pass, .pass];
    let x := { prankKidsDodoDoodleDoo with proper := true };
    let k := fun l => [Action.ignite 0 [0] (some (.graves l []))] ++ p;
    let m := [prankKidsLampsies.toMonster, prankKidsDropsies.toMonster];
    let l := [Action.extraSummon 0 [0, 1] false (.emz false), .trigger 0 none] ++ p;
    let d := [oops, prankKidsPranks];
    let g := [prankKidsLampsies, prankKidsPranks, axeRaider, prankKidsLampsies, x];
    let y := [x.toMonster];
    [see (s m d []) (l ++ [.choose (some (.deck 1 false))]), see (s m [oops] []) (l.take 2),
      see (s m d []) (l ++ [.choose (some (.deck 1 false))] ++ k [0, 1]),
      see (s y d g) (k [0, 1]), see (s y d g) (k [0, 3]), see (s y d g) (k [0, 2]), see (s y d g) (k [0, 4]),
      see (s y d g) (k [0])] =
    [some [["调皮宝贝捣蛋记"], ["误爆"], ["调皮宝贝·火灯娃", "调皮宝贝·水滴娃"]], none, some [["调皮宝贝捣蛋记", "调皮宝贝·火灯娃", "调皮宝贝·水滴娃"],
      ["误爆"], ["调皮宝贝喔喔鸡"]], some [["调皮宝贝·火灯娃", "调皮宝贝捣蛋记"], ["误爆", "调皮宝贝捣蛋记"], ["巨斧袭击者", "调皮宝贝·火灯娃", "调皮宝贝喔喔鸡",
      "调皮宝贝喔喔鸡"]], none, none, none, none] := by decide +kernel

/-- 雷电姐姐：召唤成功时把自己墓地 1 只攻击力 1600 以下的 4 星光属性雷族怪兽除外，雷电姐姐不行。结束阶段把除外的卡加入手卡的部分不在这个模型里（模型只到这一回合的战斗阶段和主要阶段 2 为止）。
结果是（自己的手卡、墓地、除外的卡） -/
theorem puzzle730_sishunder_rules :
    let s := fun (g : List Card) => State.setup
      { hand := [sishunder], deck := [oops], grave := g } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let a := fun l => [Action.summon 0 [], .trigger 0 (some (.graves l [])), .pass, .pass];
    let g := [brohunder, sishunder, wattkid, axeRaider, wattcobra];
    [see (s g) (a [0]), see (s g) (a [4]), see (s g) (a [1]), see (s g) (a [2]), see (s g) (a [0, 4]),
      see (s g) [.summon 0 [], .pass, .pass, .pass]] =
    [some [[], ["雷电姐姐", "电气小子", "巨斧袭击者", "电气眼镜王蛇"], ["雷电哥哥"]], some [[], ["雷电哥哥", "雷电姐姐", "电气小子", "巨斧袭击者"],
      ["电气眼镜王蛇"]], none, none, none, some [[], ["雷电哥哥", "雷电姐姐", "电气小子", "巨斧袭击者", "电气眼镜王蛇"], []]] := by decide +kernel

end YuGiOh.Puzzles
