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

/-! ## 残局 731：灰流丽

自己手卡有增援（从卡组把 1 只 4 星以下的战士族怪兽加入手卡）、愚蠢的埋葬（从卡组把 1 只怪兽送去墓地）和死者苏生，墓地有彩虹鱼（攻 1800），卡组有巨斧袭击者（攻 1700）、恶魔召唤（攻 2500）和埴轮；
对手手卡有灰流丽（丢弃这张卡，把从卡组加入手卡、特殊召唤、送去墓地的效果无效），场上没有卡，基本分 2500。

灰流丽只能无效一张：无效增援的话复活恶魔召唤，2500；无效愚蠢的埋葬的话复活彩虹鱼，再召唤巨斧袭击者，1800 + 1700。 -/

def puzzle731 (lp : Nat) : State :=
  State.setup
    { hand := [reinforcementOfTheArmy, foolishBurial, monsterReborn], deck := [axeRaider, summonedSkull, haniwa],
      grave := [c7ColoredFish] }
    { lp, hand := [ashBlossomJoyousSpring] }

theorem puzzle731_line :
    (puzzle731 2500).isLethal [.activate 0 none, .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass,
      .choose (some (.deck 1 false)), .activate 0 (some (.grave .mine 2)), .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle731_wins : (puzzle731 2500).Wins := by win_search

theorem puzzle731_lp2501 : ¬ (puzzle731 2501).Wins := by no_win_search

/-- 灰流丽（对方的，除了最后两个）：无效增援、强欲之壶、愚蠢的埋葬的效果，那些卡照样送去墓地；这个卡名的效果 1 回合只能用 1 次，第二张不能再用；
无效地狱门的契约书的效果，那张永续魔法留在场上；死者苏生、火球不能连锁；不能连锁对方的灰流丽来保住自己的增援；自己的灰流丽也能连锁自己的增援。
结果是（自己的手卡、墓地、场上的魔法陷阱卡和对方的手卡、墓地） -/
theorem puzzle731_rules :
    let s := fun (h o d : List Card) (t : List SetCard) => State.setup
      { hand := h, deck := d, spellTraps := t } { hand := o, monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.spellTraps.map (·.card), t.me.grave, t.opp.grave].map fun l =>
        l.map (·.name);
    let d := [axeRaider, geminiElf, dDLamia, hyo];
    let f := ashBlossomJoyousSpring;
    let a := Action.activate 0 none;
    [see (s [reinforcementOfTheArmy] [f] d []) [a, a, .pass, .pass],
      see (s [potOfGreed] [f] d []) [a, a, .pass, .pass], see (s [foolishBurial] [f] d []) [a, a, .pass, .pass],
      see (s [reinforcementOfTheArmy, potOfGreed] [f, f] d []) [a, a, .pass, .pass, a, a],
      see (s [reinforcementOfTheArmy, potOfGreed] [f, f] d []) [a, a, .pass, .pass, a, .pass, .pass],
      see (s [] [f] d [faceUp darkContractWithTheGate]) [.activateField 0 0 none, a, .pass, .pass],
      see (s [monsterReborn] [f] d []) [.activate 0 (some (.grave .opp 0)), a],
      see (s [hinotama] [f] d []) [a, a], see (s [reinforcementOfTheArmy, f] [f] d []) [a, a, a, .pass, .pass],
      see (s [reinforcementOfTheArmy, f] [] d []) [a, .pass, a, .pass, .pass]] =
    [some [[], [], [], ["增援"], ["灰流丽"]], some [[], [], [], ["强欲之壶"], ["灰流丽"]], some [[], [], [], ["愚蠢的埋葬"],
      ["灰流丽"]], none, some [["巨斧袭击者", "双生精灵"], [], [], ["增援", "强欲之壶"], ["灰流丽"]], some [[], [], ["地狱门的契约书"], [],
      ["灰流丽"]], none, none, none, some [[], [], [], ["灰流丽", "增援"], []]] := by decide +kernel

/-- 伤害步骤：灰流丽不能连锁巨大老鼠被战斗破坏的效果，屋敷童可以连锁赤蚁被战斗破坏的效果 -/
theorem puzzle731_step_rules :
    let s := fun (h : List Card) (m : Card) => State.setup
      { hand := h, monsters := [curseOfDragon.toMonster] }
      { monsters := [m.toMonster], deck := [giantSoldierOfStone, hyo], grave := [cyberTechAlligator, petitDragon] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map fun l => l.map (·.name));
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let a := Action.activate 0 none;
    [see (s [ashBlossomJoyousSpring] giantRat) (b ++ [.trigger 0 none, a]),
      see (s [ashBlossomJoyousSpring] giantRat)
        (b ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]),
      see (s [ghostBelleHauntedMansion] fireAntAscator)
        (b ++ [.trigger 0 (some (.grave .opp 0)), a, .pass, .pass])] =
    [none, some ([8000, 7400], [["岩石巨兵"], [], ["电子科技翼龙", "小龙", "巨大老鼠"]]), some ([8000, 6700], [[], ["屋敷童"],
      ["电子科技翼龙", "小龙", "赤蚁"]])] := by decide +kernel

/-- 屋敷童：无效死者苏生、沉默的死者（复活的怪兽不能攻击）、死者转生、活死人的呼声、马头鬼在墓地发动的效果、D.D.乌鸦；无效的只是发动，活死人的呼声送去墓地；增援、特殊召唤除外的怪兽的龙岚还归不能连锁；
这个卡名的效果 1 回合只能用 1 次 -/
theorem puzzle731_ghost_rules :
    let s := fun (h g : List Card) (t : List SetCard) (o : List Card) => State.setup
      { hand := h, deck := [hyo], grave := g, spellTraps := t, banished := [axeRaider] }
      { hand := o, grave := [geminiElf], monsters := [battleOx.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.spellTraps.map (·.card), t.me.grave, t.opp.grave].map fun l =>
        l.map (·.name);
    let f := ghostBelleHauntedMansion;
    let g := [mezuki, clownZombie, haniwa];
    let a := Action.activate 0 none;
    let c := fun i => some (Target.grave .mine i);
    [see (s [monsterReborn] g [] [f]) [.activate 0 (c 0), a, .pass, .pass],
      see (s [silentDoom] g [] [f]) [.activate 0 (c 1), a, .pass, .pass],
      see (s [monsterReincarnation, hyo] g [] [f]) [.activate 0 (c 0) [0], a, .pass, .pass],
      see (s [] g [callOfTheHaunted.toSet] [f]) [.activateSet 0 (c 0), a, .pass, .pass],
      see (s [] g [] [f]) [.activateGrave 0 (some (.grave .mine 0)), a, .pass, .pass],
      see (s [dDCrow] g [] [f]) [.activate 0 (some (.grave .opp 0)), a, .pass, .pass],
      see (s [reinforcementOfTheArmy] g [] [f]) [a, a],
      see (s [] g [stormDragonsReturn.toSet] [f]) [.activateSet 0 (some (.banished .mine 0)), a],
      see (s [monsterReborn, silentDoom] g [] [f, f]) [.activate 0 (c 0), a, .pass, .pass, .activate 0 (c 1), a]] =
    [some [[], [], [], ["马头鬼", "杀人小丑僵尸", "埴轮", "死者苏生"], ["双生精灵", "屋敷童"]], some [[], [], [], ["马头鬼", "杀人小丑僵尸",
      "埴轮", "沉默的死者"], ["双生精灵", "屋敷童"]], some [[], [], [], ["马头鬼", "杀人小丑僵尸", "埴轮", "冰", "死者转生"], ["双生精灵",
      "屋敷童"]], some [[], [], [], ["马头鬼", "杀人小丑僵尸", "埴轮", "活死人的呼声"], ["双生精灵", "屋敷童"]], some [[], [], [],
      ["杀人小丑僵尸", "埴轮"], ["双生精灵", "屋敷童"]], some [[], [], [], ["马头鬼", "杀人小丑僵尸", "埴轮", "D.D.乌鸦"], ["双生精灵", "屋敷童"]],
      none, none, none] := by decide +kernel

/-- 骷髅大王：对方在墓地发动的效果无效，怪兽的（马头鬼）和魔法卡的（银河旋风）都行；从手卡发动的死者苏生不行；自己墓地的效果不行 -/
theorem puzzle731_skull_rules :
    let s := fun (h g : List Card) (o : List Card) => State.setup
      { hand := h, grave := g } { hand := o, spellTraps := [faceUp insectBarrier] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.me.grave, t.me.banished, t.opp.grave].map
        fun l => l.map (·.name);
    let f := skullMeister;
    let g := [mezuki, clownZombie, { galaxyCyclone with old := true }];
    let a := Action.activate 0 none;
    [see (s [] g [f]) [.activateGrave 0 (some (.grave .mine 0)), a, .pass, .pass],
      see (s [] g [f]) [.activateGrave 2 (some (.spellTrap .opp 0)), a, .pass, .pass],
      see (s [monsterReborn] g [f]) [.activate 0 (some (.grave .mine 0)), a],
      see (s [f] g []) [.activateGrave 0 (some (.grave .mine 0)), .pass, a]] =
    [some [[], ["除虫网"], ["杀人小丑僵尸", "银河旋风"], ["马头鬼"], ["骷髅大王"]], some [[], ["除虫网"], ["马头鬼", "杀人小丑僵尸"], ["银河旋风"],
      ["骷髅大王"]], none, none] := by decide +kernel

/-- 废品栗子球从手卡、从场上都能送去墓地，把给与自己伤害的火球、加农炮兵的效果、自业自得无效并破坏；生命协调体从手卡丢弃，无效火球，
已经在场上表侧表示的质量加速器的效果不是「把卡发动」，不行；强欲之壶不行；两张都不能连锁自己的火球 -/
theorem puzzle731_burn_rules :
    let s := fun (h o : List Card) (m n : List Monster) (t : List SetCard) => State.setup
      { hand := h, monsters := m, spellTraps := t } { hand := o, monsters := n };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.spellTraps.map (·.card),
        t.me.grave, t.opp.grave].map fun l => l.map (·.name));
    let k := junkuriboh; let w := lifeforceHarmonizer; let a := Action.activate 0 none;
    let c := [cannonSoldier.toMonster, hyo.toMonster]; let r := [faceUp massDriver];
    [see (s [hinotama] [k] [] [] []) [a, a, .pass, .pass],
      see (s [hinotama] [] [] [k.toMonster] []) [a, .quick 0 none [0], .pass, .pass],
      see (s [hinotama] [w] [] [] []) [a, a, .pass, .pass],
      see (s [] [k] c [] []) [.ignite 0 [1] none, a, .pass, .pass],
      see (s [] [w] c [] r) [.activateField 0 0 none [0], a, .pass, .pass],
      see (s [potOfGreed] [k] [] [] []) [a, a], see (s [potOfGreed] [w] [] [] []) [a, a],
      see (s [] [k] [] [hyo.toMonster] [justDesserts.toSet]) [.activateSet 0 none, a, .pass, .pass],
      see (s [hinotama, w] [] [] [] []) [a, .pass, a], see (s [hinotama, k] [] [] [] []) [a, .pass, a]] =
    [some ([8000, 8000], [[], [], [], ["火球"], ["废品栗子球"]]), some ([8000, 8000], [[], [], [], ["火球"],
      ["废品栗子球"]]), some ([8000, 8000], [[], [], [], ["火球"], ["生命协调体"]]), some ([8000, 8000], [[], [], [], ["冰",
      "加农炮兵"], ["废品栗子球"]]), none, none, none, some ([8000, 8000], [[], ["冰"], [], ["自业自得"], ["废品栗子球"]]), none,
      none] := by decide +kernel

/-! ## 残局 732：星尘龙

自己场上有双生精灵（攻 1900）和巨斧袭击者（攻 1700），手卡有雷击和突进（攻击力上升 700）；对手场上有星尘龙（攻 2500；解放这张卡，把要破坏场上的卡的发动无效并破坏）和守备表示的圣精灵（守 2000），基本分 1900。

对手用星尘龙无效雷击的话，星尘龙自己也离开了场上；剩下的圣精灵由攻击力 2400 的巨斧袭击者破坏，双生精灵直接攻击：1900。 -/

def puzzle732 (lp : Nat) : State :=
  State.setup
    { hand := [raigeki, rushRecklessly], monsters := [geminiElf.toMonster, axeRaider.toMonster] }
    { lp, monsters := [stardustDragon.toMonster, mysticalElf.toMonster .defense] }

theorem puzzle732_line :
    (puzzle732 1900).isLethal [.activate 0 none, .quick 0 none [0], .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle732_wins : (puzzle732 1900).Wins := by win_search

theorem puzzle732_lp1901 : ¬ (puzzle732 1901).Wins := by no_win_search

/-- 星尘龙：无效雷击、流氓佣兵部队的效果、大风暴，都要先解放它自己；火球、强制脱出装置不破坏卡，不行；第一只星尘龙把雷击无效并破坏，雷击是正在发动的魔法卡，第二只不能再连锁；
废品栗子球无效的是场上的加农炮兵的效果的话，自己的星尘龙可以连锁，加农炮兵的伤害照样给与；无效的是火球的发动的话不行；也能连锁自己的灵魂捕获者。
结果是（自己的怪兽、对方的怪兽、对方的魔法陷阱卡、自己的墓地、对方的墓地） -/
theorem puzzle732_rules :
    let s := fun (h o : List Card) (m n : List Card) (t u : List SetCard) => State.setup
      { hand := h, monsters := m.map (·.toMonster), spellTraps := t }
      { hand := o, monsters := n.map (·.toMonster), spellTraps := u, deck := [haniwa] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.me.grave,
        t.opp.grave].map fun l => l.map (·.name);
    let d := stardustDragon; let a := Action.activate 0 none; let q := Action.quick 0 none [0];
    let p := [Action.pass, .pass];
    [see (s [raigeki] [] [] [d, hyo] [] []) ([a, q] ++ p),
      see (s [] [] [exiledForce] [d, hyo] [] []) ([.ignite 0 [0] (some (.monster .opp 1)), q] ++ p),
      see (s [heavyStorm] [] [] [d] [] [mirrorForce.toSet]) ([a, q] ++ p),
      see (s [hinotama] [] [] [d] [] []) [a, q],
      see (s [compulsoryEvacuationDevice] [] [] [d, hyo] [] []) [.activate 0 (some (.monster .opp 1)), q],
      see (s [raigeki] [] [] [d, d] [] []) [a, q, .pass, q],
      see (s [] [junkuriboh] [d, cannonSoldier, hyo] [] [] []) ([.ignite 1 [2] none, a, q] ++ p),
      see (s [hinotama] [junkuriboh] [d] [] [] []) [a, a, q],
      see (s [soulTaker] [] [d] [hyo] [] []) ([.activate 0 (some (.monster .opp 0)), .pass, q] ++ p)] =
    [some [[], ["冰"], [], ["雷击"], ["星尘龙"]], some [[], ["冰"], [], ["流氓佣兵部队"], ["星尘龙"]], some [[], [],
      ["神圣防护罩 -反射镜力-"], ["大风暴"], ["星尘龙"]], none, none, none, some [["加农炮兵"], [], [], ["冰", "星尘龙"], ["废品栗子球"]],
      none, some [[], ["冰"], [], ["星尘龙", "灵魂捕获者"], []]] := by decide +kernel

/-- 航空母舰机人：以它的控制者场上的魔法、陷阱卡为对象、要破坏魔法陷阱卡的旋风、雷破、入魔鲸人的效果可以无效，以怪兽为对象的雷破、没有对象的大风暴不行；
物质猎鹰：怪兽的效果要破坏魔法、陷阱卡的话可以无效（自己的怪兽的也行），要破坏怪兽的流氓佣兵部队、不是怪兽的效果的旋风不行 -/
theorem puzzle732_road_rules :
    let s := fun (h o : List Card) (m n : List Card) (t u : List SetCard) => State.setup
      { hand := h, monsters := m.map (·.toMonster), spellTraps := t }
      { hand := o, monsters := n.map (·.toMonster), spellTraps := u };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.opp.hand,
        t.me.grave, t.opp.grave].map fun l => l.map (·.name);
    let c := carrierroid; let f := primeMaterialFalcon; let a := Action.activate 0 none;
    let q := Action.quick 0 none [0]; let p := [Action.pass, .pass];
    let t := some (Target.spellTrap .opp 0); let b := insectBarrier;
    [see (s [mysticalSpaceTyphoon] [hyo] [] [c] [] [b.toSet]) ([.activate 0 t, q] ++ p),
      see (s [haniwa] [hyo] [] [c] [raigekiBreak.toSet] [b.toSet]) ([.activateSet 0 t [0], q] ++ p),
      see (s [haniwa] [hyo] [] [c] [raigekiBreak.toSet] [b.toSet]) [.activateSet 0 (some (.monster .opp 0)) [0], q],
      see (s [heavyStorm] [hyo] [] [c] [] [b.toSet]) [a, q],
      see (s [] [hyo] [evilswarmKetos] [c] [] [b.toSet]) ([.ignite 0 [0] t, q] ++ p),
      see (s [] [hyo] [evilswarmKetos] [f] [] [b.toSet]) ([.ignite 0 [0] t, q] ++ p),
      see (s [] [hyo] [exiledForce] [f] [] [b.toSet]) [.ignite 0 [0] (some (.monster .opp 0)), q],
      see (s [mysticalSpaceTyphoon] [hyo] [] [f] [] [b.toSet]) [.activate 0 t, q],
      see (s [hyo] [] [f, evilswarmKetos] [] [] [b.toSet]) ([.ignite 1 [1] t, .pass, q] ++ p)] =
    [some [[], ["航空母舰机人"], ["除虫网"], [], ["旋风"], ["冰"]], some [[], ["航空母舰机人"], ["除虫网"], [], ["埴轮", "雷破"], ["冰"]],
      none, none, some [[], ["航空母舰机人"], ["除虫网"], [], ["入魔鲸人"], ["冰"]], some [[], ["物质猎鹰"], ["除虫网"], [],
      ["入魔鲸人"], ["冰"]], none, none, some [["物质猎鹰"], [], ["除虫网"], [], ["入魔鲸人", "冰"], []]] := by decide +kernel

/-- 自然地星狮：只以场上 1 张卡为对象的突进、月之书可以无效；以墓地的卡为对象的死者苏生、没有对象的黑洞、以 2 张卡为对象的神鸟攻击、没有对象的质量加速器不行；没有手卡的话不行；自己的突进也行。
结果是（自己的怪兽和对方的怪兽的攻击力，自己的墓地和对方的墓地） -/
theorem puzzle732_star_rules :
    let s := fun (h o : List Card) (m n : List Card) (t u : List SetCard) => State.setup
      { hand := h, monsters := m.map (·.toMonster), spellTraps := t, grave := [axeRaider] }
      { hand := o, monsters := n.map (·.toMonster), spellTraps := u };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.atksOf .mine, t.atksOf .opp], [t.me.grave, t.opp.grave].map fun l => l.map (·.name));
    let g := naturiaGaiastrio; let q := Action.quick 0 none [0]; let p := [Action.pass, .pass];
    [see (s [rushRecklessly] [hyo] [geminiElf] [g] [] []) ([.activate 0 (some (.monster .mine 0)), q] ++ p),
      see (s [bookOfMoon] [hyo] [] [g] [] []) ([.activate 0 (some (.monster .opp 0)), q] ++ p),
      see (s [monsterReborn] [hyo] [] [g] [] []) [.activate 0 (some (.grave .mine 0)), q],
      see (s [darkHole] [hyo] [] [g] [] []) [.activate 0 none, q],
      see (s [] [hyo] [harpieLady] [g, hyo] [icarusAttack.toSet] [])
        [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩])) [0], q],
      see (s [rushRecklessly] [] [geminiElf] [g] [] []) [.activate 0 (some (.monster .mine 0)), q],
      see (s [rushRecklessly, haniwa] [] [g] [] [] []) ([.activate 0 (some (.monster .mine 0)), .pass, q] ++ p),
      see (s [] [hyo] [cannonSoldier] [g] [faceUp massDriver] []) [.activateField 0 0 none [0], q]] =
    [some ([[1900], [3200]], [["巨斧袭击者", "突进"], ["冰"]]), some ([[], [3200]], [["巨斧袭击者", "月之书"], ["冰"]]), none,
      none, none, none, some ([[3200], []], [["巨斧袭击者", "埴轮", "突进"], []]), none] := by decide +kernel

/-! ## 残局 733：星光大道

自己场上有双生精灵（攻 1900）、巨斧袭击者（攻 1700）和里侧表示的星光大道（要让自己场上的卡 2 张以上破坏的效果发动时，那个效果无效并破坏，那之后可以从额外卡组把星尘龙特殊召唤），手卡有黑洞，
额外卡组有星尘龙（攻 2500）；对手场上没有卡，基本分 6100。

黑洞是自己发动的也可以：用星光大道连锁自己的黑洞，1900 + 1700 + 2500。 -/

def puzzle733 (lp : Nat) : State :=
  State.setup
    { hand := [darkHole], monsters := [geminiElf.toMonster, axeRaider.toMonster], spellTraps := [starlightRoad.toSet],
      extra := [stardustDragon] }
    { lp }

theorem puzzle733_line :
    (puzzle733 6100).isLethal [.activate 0 none, .pass, .activateSet 0 none [], .pass, .pass,
      .choose (some (.fusion 0 [] [] false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle733_wins : (puzzle733 6100).Wins := by win_search

theorem puzzle733_lp6101 : ¬ (puzzle733 6101).Wins := by no_win_search

/-- 星光大道：雷击要破坏它的控制者的 2 只怪兽的话可以发动，那之后星尘龙从额外卡组特殊召唤（攻击表示、守备表示都行，也可以不特殊召唤）；自己场上只有 1 张卡要破坏的话不行（黑洞破坏双方各 1 只也不行）；
大风暴的话，正在发动的星光大道自己不算；神圣防护罩 -反射镜力-也行，战斗阶段特殊召唤的星尘龙马上能攻击 -/
theorem puzzle733_rules :
    let s := fun (h m : List Card) (n : List Card) (t u : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), spellTraps := t.map (·.toSet), extra := [stardustDragon] }
      { monsters := n.map (·.toMonster), spellTraps := u.map (·.toSet), extra := [stardustDragon] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.me.grave,
        t.opp.grave].map fun l => l.map (·.name);
    let r := starlightRoad; let a := Action.activate 0 none; let u := Action.activateSet 0 none;
    let p := [Action.pass, .pass]; let e := fun d => Action.choose (some (.fusion 0 [] [] d .main));
    [see (s [raigeki] [] [hyo, haniwa] [] [r]) ([a, u] ++ p ++ [e false]),
      see (s [raigeki] [] [hyo, haniwa] [] [r]) ([a, u] ++ p ++ [.choose none]),
      see (s [raigeki] [] [hyo] [] [r]) [a, u], see (s [darkHole] [axeRaider] [hyo] [] [r]) [a, u],
      see (s [heavyStorm] [] [hyo] [] [r, mirrorForce]) ([a, u] ++ p ++ [e true]),
      see (s [heavyStorm] [] [hyo] [] [r]) [a, u],
      see (s [] [axeRaider, battleOx] [hyo] [r] [mirrorForce])
        ([.toBattle, .pass, .pass, .attack 0 (some 0), .pass, u, u] ++ p ++ [e false] ++ p ++ [.attack 2 none] ++ p ++
          p)] =
    [some [[], ["冰", "埴轮", "星尘龙"], [], ["雷击"], ["星光大道"]], some [[], ["冰", "埴轮"], [], ["雷击"], ["星光大道"]], none,
      none, some [[], ["冰", "星尘龙"], ["神圣防护罩 -反射镜力-"], ["大风暴"], ["星光大道"]], none, some [["巨斧袭击者", "牛头人", "星尘龙"],
      [], [], ["星光大道"], ["神圣防护罩 -反射镜力-", "冰"]]] := by decide +kernel

/-- 反大革命：场上的卡要破坏 2 张以上就行，不管是谁的（黑洞破坏双方各 1 只），那张卡除外；冰帝 美比乌斯选 2 张的话也行，它是在场上发动效果的怪兽，也除外；只破坏 1 张、伤害不行。
结果是（自己的怪兽、对方的怪兽、对方的魔法陷阱卡、自己的墓地、自己除外的卡、对方的墓地） -/
theorem puzzle733_over_rules :
    let s := fun (h m : List Card) (n : List Card) (u : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster) }
      { monsters := n.map (·.toMonster), spellTraps := u.map (·.toSet) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.me.grave,
        t.me.banished, t.opp.grave].map fun l => l.map (·.name);
    let r := theHugeRevolutionIsOver; let a := Action.activate 0 none; let u := Action.activateSet 0 none;
    let p := [Action.pass, .pass]; let b := [r, umi, mirrorForce];
    let c := Target.cards [⟨.opp, false, 1⟩, ⟨.opp, false, 2⟩];
    [see (s [raigeki] [] [hyo, haniwa] [r]) ([a, u] ++ p), see (s [darkHole] [axeRaider] [hyo] [r]) ([a, u] ++ p),
      see (s [raigeki] [] [hyo] [r]) [a, u], see (s [heavyStorm] [] [] [r]) [a, u],
      see (s [mobiusTheFrostMonarch] [axeRaider] [] b) ([.summon 0 [0], .trigger 0 (some c), u] ++ p),
      see (s [hinotama] [] [hyo, haniwa] [r]) [a, u]] =
    [some [[], ["冰", "埴轮"], [], [], ["雷击"], ["反大革命"]], some [["巨斧袭击者"], ["冰"], [], [], ["黑洞"], ["反大革命"]], none,
      none, some [[], [], ["海", "神圣防护罩 -反射镜力-"], ["巨斧袭击者"], ["冰帝 美比乌斯"], ["反大革命"]], none] := by decide +kernel

/-- 我身作盾：支付 1500 基本分，把要破坏怪兽的雷击、神圣防护罩 -反射镜力-无效并破坏；要破坏魔法陷阱卡的大风暴不行；基本分正好 1500 也可以支付（决斗输掉），1400 不行；
不能连锁自己的地碎，也不能不在连锁里发动 -/
theorem puzzle733_shield_rules :
    let s := fun (h : List Card) (lp : Nat) (n : List Card) (u : List Card) => State.setup
      { hand := h, monsters := [axeRaider.toMonster], spellTraps := [insectBarrier.toSet], lp }
      { monsters := n.map (·.toMonster), spellTraps := u.map (·.toSet) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card),
        t.me.grave, t.opp.grave].map fun l => l.map (·.name));
    let r := myBodyAsAShield; let a := Action.activate 0 none; let u := Action.activateSet 0 none;
    let p := [Action.pass, .pass]; let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, u];
    [see (s [raigeki] 8000 [hyo] [r]) ([a, u] ++ p), see (s [heavyStorm] 8000 [hyo] [r]) [a, u],
      see (s [r] 8000 [hyo] [mirrorForce]) (b ++ [a] ++ p ++ p),
      see (s [r] 1500 [hyo] [mirrorForce]) (b ++ [a]), see (s [r] 1400 [hyo] [mirrorForce]) (b ++ [a]),
      see (s [r, smashingGround] 8000 [hyo] []) [.activate 1 none, .pass, a], see (s [r] 8000 [hyo] []) [a]] =
    [some ([8000, 6500], [["巨斧袭击者"], ["冰"], [], ["雷击"], ["我身作盾"]]), none, some ([6500, 7100], [["巨斧袭击者"], [],
      [], ["我身作盾"], ["神圣防护罩 -反射镜力-", "冰"]]), some ([0, 8000], [["巨斧袭击者"], ["冰"], [], [], []]), none, none,
      none] := by decide +kernel

/-- 王家的诅咒：只以场上 1 张魔法陷阱卡为对象的旋风、雷破可以无效；以 2 张为对象的双龙卷、没有对象的大风暴、怪兽的效果（入魔鲸人）、以怪兽为对象的雷破不行。阿努比斯的裁决（丢弃 1 张手卡）：
大风暴、旋风可以无效，那之后可以破坏对方场上 1 只表侧表示的怪兽，给与那只怪兽的攻击力数值的伤害；陷阱卡、破坏怪兽的雷击不行 -/
theorem puzzle733_curse_rules :
    let s := fun (h m : List Card) (t : List Card) (o : List Card) (n u : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), spellTraps := t.map (·.toSet) }
      { hand := o, monsters := n.map (·.toMonster), spellTraps := u.map (·.toSet) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card),
        t.me.grave, t.opp.grave].map fun l => l.map (·.name));
    let r := curseOfRoyal; let j := judgmentOfAnubis; let a := Action.activate 0 none;
    let u := Action.activateSet 0 none; let v := Action.activateSet 0 none [0];
    let p := [Action.pass, .pass]; let c := some (Target.spellTrap .opp 1); let b := umi;
    let w := Target.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩];
    [see (s [mysticalSpaceTyphoon] [] [] [] [] [r, b]) ([.activate 0 c, u] ++ p),
      see (s [twinTwisters, hyo] [] [] [] [] [r, b]) [.activate 0 (some w) [0], u],
      see (s [heavyStorm] [] [] [] [] [r, b]) [a, u],
      see (s [] [evilswarmKetos] [] [] [] [r, b]) [.ignite 0 [0] c, u],
      see (s [hyo] [] [raigekiBreak] [] [haniwa] [r, b]) ([.activateSet 0 c [0], u] ++ p),
      see (s [hyo] [] [raigekiBreak] [] [haniwa] [r, b]) [.activateSet 0 (some (.monster .opp 0)) [0], u],
      see (s [heavyStorm] [axeRaider] [] [hyo] [] [j, b]) ([a, v] ++ p ++ [.choose (some (.monster .mine 0))]),
      see (s [heavyStorm] [axeRaider] [] [hyo] [] [j, b]) ([a, v] ++ p ++ [.choose none]),
      see (s [mysticalSpaceTyphoon] [] [] [hyo] [] [j, b]) ([.activate 0 c, v] ++ p),
      see (s [hyo] [] [raigekiBreak] [hyo] [] [j, b]) [.activateSet 0 c [0], v],
      see (s [raigeki] [] [] [hyo] [haniwa] [j, b]) [a, v]] =
    [some ([8000, 8000], [[], [], ["海"], ["旋风"], ["王家的诅咒"]]), none, none, none, some ([8000, 8000], [[], ["埴轮"],
      ["海"], ["冰", "雷破"], ["王家的诅咒"]]), none, some ([6300, 8000], [[], [], ["海"], ["巨斧袭击者", "大风暴"], ["冰",
      "阿努比斯的裁决"]]), some ([8000, 8000], [["巨斧袭击者"], [], ["海"], ["大风暴"], ["冰", "阿努比斯的裁决"]]), some ([8000, 8000],
      [[], [], ["海"], ["旋风"], ["冰", "阿努比斯的裁决"]]), none, none] := by decide +kernel

/-- 六尺琼勾玉：自己场上有「六武众」怪兽的话，把对方要破坏卡的雷击、流氓佣兵部队的效果、大风暴无效并破坏；没有「六武众」怪兽、火球不行 -/
theorem puzzle733_magatama_rules :
    let s := fun (h m : List Card) (n u : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster) }
      { monsters := n.map (·.toMonster), spellTraps := u.map (·.toSet) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.me.grave,
        t.opp.grave].map fun l => l.map (·.name);
    let r := musakaniMagatama; let a := Action.activate 0 none; let u := Action.activateSet 0 none;
    let p := [Action.pass, .pass]; let k := chamberlainOfTheSixSamurai;
    [see (s [raigeki] [] [k] [r]) ([a, u] ++ p), see (s [raigeki] [] [hyo] [r]) [a, u],
      see (s [] [exiledForce] [k] [r]) ([.ignite 0 [0] (some (.monster .opp 0)), u] ++ p),
      see (s [heavyStorm] [] [k] [r, umi]) ([a, u] ++ p),
      see (s [hinotama] [] [k] [r]) [a, u]] =
    [some [[], ["六武众的侍从"], [], ["雷击"], ["六尺琼勾玉"]], none, some [[], ["六武众的侍从"], [], ["流氓佣兵部队"], ["六尺琼勾玉"]],
      some [[], ["六武众的侍从"], ["海"], ["大风暴"], ["六尺琼勾玉"]], none] := by decide +kernel

/-! ## 残局 734：反查

自己场上有恶魔召唤（攻 2500）、双生精灵（攻 1900）和里侧表示的反查（陷阱卡的发动无效，那张卡回到卡组）；对手场上只有里侧表示的魔法筒，基本分 4400。

哪一次攻击遇到魔法筒都连锁反查：2500 + 1900。 -/

def puzzle734 (lp : Nat) : State :=
  State.setup
    { monsters := [summonedSkull.toMonster, geminiElf.toMonster], spellTraps := [wiretap.toSet] }
    { lp, spellTraps := [magicCylinder.toSet] }

theorem puzzle734_line :
    (puzzle734 4400).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
      .activateSet 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle734_wins : (puzzle734 4400).Wins := by win_search

theorem puzzle734_lp4401 : ¬ (puzzle734 4401).Wins := by no_win_search

/-- 神星因子：把自己场上 1 只「星骑士」怪兽送去墓地，别的怪兽不行；那之后抽 1 张，所以卡组没有卡的话不能发动；在墓地发动的马头鬼已经除外了，破坏不了，抽卡照样抽。
神之摄理：丢弃的卡要和发动的效果种类相同（火球丢弃魔法卡，加农炮兵的效果丢弃怪兽卡） -/
theorem puzzle734_rules :
    let s := fun (h m g : List Card) (o n d : List Card) (u : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g }
      { hand := o, monsters := n.map (·.toMonster), spellTraps := u.map (·.toSet), deck := d };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.hand, t.me.grave, t.me.banished, t.opp.hand, t.opp.monsters.map (·.toCard),
        t.opp.grave].map fun l => l.map (·.name));
    let v := satellarknightDeneb; let a := Action.activate 0 none; let u := fun l => Action.activateSet 0 none l;
    let p := [Action.pass, .pass]; let g := [mezuki, clownZombie]; let b := [stellarnovaAlpha];
    let k := [ultimateProvidence];
    [see (s [raigeki] [] [] [] [v, hyo] [haniwa] b) ([a, u [0]] ++ p),
      see (s [raigeki] [] [] [] [v, hyo] [haniwa] b) [a, u [1]],
      see (s [raigeki] [] [] [] [v, hyo] [] b) [a, u [0]],
      see (s [] [] g [] [v] [haniwa] b) ([.activateGrave 0 (some (.grave .mine 0)), u [0]] ++ p),
      see (s [hinotama] [] [] [hyo, ookazi] [] [] k) ([a, u [1]] ++ p),
      see (s [hinotama] [] [] [hyo, ookazi] [] [] k) [a, u [0]],
      see (s [] [cannonSoldier, geminiElf] [] [hyo, ookazi] [] [] k) ([.ignite 0 [1] none, u [0]] ++ p),
      see (s [] [cannonSoldier, geminiElf] [] [hyo, ookazi] [] [] k) [.ignite 0 [1] none, u [1]]] =
    [some ([8000, 8000], [[], ["雷击"], [], ["埴轮"], ["冰"], ["星因士 天津四", "神星因子"]]), none, none, some ([8000, 8000],
      [[], ["杀人小丑僵尸"], ["马头鬼"], [], [], ["星因士 天津四", "神星因子"]]), some ([8000, 8000], [[], ["火球"], [], ["冰"], [],
      ["昼夜的大火灾", "神之摄理"]]), none, some ([8000, 8000], [[], ["双生精灵", "加农炮兵"], [], ["昼夜的大火灾"], [], ["冰",
      "神之摄理"]]), none] := by decide +kernel

/-- 解码语者（密码 1861629）的替身：电脑网冲突要自己场上有「码语者」怪兽。

导入不了（把连接端的怪兽解放、无效以自己场上的卡为对象的效果），这里只写卡名、数值和连接标记。 -/
def decodeTalker : Card :=
  { name := "解码语者",
    kind := .monster { level := 0, atk := 2300, dfn := 0, race := .cyberse, attr := .dark,
                       extra := some (.link [.bottomLeft, .top, .bottomRight] 3 false {}) },
    series := ["Code Talker"] }

/-- 电脑网冲突（自己场上要有「码语者」怪兽）：火球除外，对方这个回合不能再发动火球，别的卡可以；这个卡名的卡 1 回合只能发动 1 张。封魔的咒印（丢弃 1 张魔法卡）：破坏的魔法卡的同名卡对方也不能再发动。
看破的极意：发动的卡在它的控制者看来的对方墓地里要有同名卡，自己墓地的不算 -/
theorem puzzle734_ban_rules :
    let s := fun (h m g : List Card) (t : List SetCard) (o : List Card) (n : List Monster) (og u : List Card) =>
      State.setup { hand := h, monsters := m.map (·.toMonster), grave := g, spellTraps := t }
        { hand := o, monsters := n, spellTraps := u.map (·.toSet), grave := og };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.hand, t.me.deck, t.me.grave, t.me.banished, t.opp.grave].map fun l =>
        l.map (·.name));
    let a := Action.activate 0 none; let u := fun l => Action.activateSet 0 none l; let p := [Action.pass, .pass];
    let k := [{ decodeTalker.toMonster with zone := .emz true }]; let b := [cynetConflict];
    let c := [cursedSealOfTheForbiddenSpell]; let f := [hinotama, hinotama, ookazi];
    [see (s f [] [] [] [] k [] b) ([a, u []] ++ p), see (s f [] [] [] [] k [] b) ([a, u []] ++ p ++ [a]),
      see (s f [] [] [] [] k [] b) ([a, u []] ++ p ++ [.activate 1 none] ++ p),
      see (s f [] [] [] [] [hyo.toMonster] [] b) [a, u []],
      see (s f [] [] [] [] k [] (b ++ b)) ([a, u []] ++ p ++ [.activate 1 none, u []]),
      see (s f [] [] [] [hyo, sparks] [] [] c) ([a, u [1]] ++ p ++ [a]),
      see (s f [] [] [] [hyo, sparks] [] [] c) ([a, u [1]] ++ p ++ [.activate 1 none] ++ p),
      see (s f [] [] [] [hyo, sparks] [] [] c) [a, u [0]],
      see (s f [] [] [] [] [] [hinotama] [showdownOfTheSecretSenseScrollTechniques]) ([a, u []] ++ p),
      see (s f [] [hinotama] [] [] [] [ookazi] [showdownOfTheSecretSenseScrollTechniques]) ([a, u []] ++ p)] =
    [some ([8000, 8000], [["火球", "昼夜的大火灾"], [], [], ["火球"], ["电脑网冲突"]]), none, some ([8000, 7200], [["火球"], [],
      ["昼夜的大火灾"], ["火球"], ["电脑网冲突"]]), none, none, none, some ([8000, 7200], [["火球"], [], ["火球", "昼夜的大火灾"], [],
      ["火星", "封魔的咒印"]]), none, none, some ([8000, 8000], [["火球", "昼夜的大火灾"], [], ["火球", "火球"], [], ["昼夜的大火灾",
      "看破的极意"]])] := by decide +kernel

/-- 透破拔：手卡、墓地发动的怪兽的效果无效，那只怪兽除外；已经作为代价丢弃的 D.D.乌鸦不在手卡了，留在墓地；场上的加农炮兵不行。
反查：陷阱卡回到卡组（活死人的呼声也是），魔法卡不行 -/
theorem puzzle734_debunk_rules :
    let s := fun (h m g : List Card) (t : List SetCard) (d u : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, spellTraps := t, deck := d }
      { monsters := [axeRaider.toMonster], spellTraps := u.map (·.toSet), grave := [geminiElf] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.hand, t.me.deck, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished,
        t.opp.grave].map fun l => l.map (·.name));
    let u := Action.activateSet 0 none; let p := [Action.pass, .pass];
    let k := [debunk]; let w := [wiretap]; let j := jarOfGreed.toSet;
    [see (s [dDLamia, darkContractWithTheGate] [] [] [] [] k) ([.rise false 0 none [2], u] ++ p),
      see (s [darkContractWithTheGate] [] [dDLamia] [] [] k) ([.rise true 0 none [2], u] ++ p),
      see (s [dDCrow] [] [] [] [] k) ([.activate 0 (some (.grave .opp 0)), u] ++ p),
      see (s [] [] [mezuki, clownZombie] [] [] k) ([.activateGrave 0 (some (.grave .mine 0)), u] ++ p),
      see (s [] [cannonSoldier, hyo] [] [] [] k) [.ignite 0 [1] none, u],
      see (s [] [] [] [j] [haniwa, geminiElf] w) ([.activateSet 0 none, u] ++ p),
      see (s [] [] [hyo] [callOfTheHaunted.toSet] [haniwa] w) ([.activateSet 0 (some (.grave .mine 0)), u] ++ p),
      see (s [hinotama] [] [] [] [haniwa] w) [.activate 0 none, u]] =
    [some ([8000, 8000], [[], [], [], ["地狱门的契约书"], ["DD 拉弥亚"], ["双生精灵", "透破拔"]]), some ([8000, 8000], [[], [],
      [], ["地狱门的契约书"], ["DD 拉弥亚"], ["双生精灵", "透破拔"]]), some ([8000, 8000], [[], [], [], ["D.D.乌鸦"], [], ["双生精灵",
      "透破拔"]]), some ([8000, 8000], [[], [], [], ["杀人小丑僵尸"], ["马头鬼"], ["双生精灵", "透破拔"]]), none, some ([8000,
      8000], [[], ["埴轮", "双生精灵", "强欲之瓶"], [], [], [], ["双生精灵", "反查"]]), some ([8000, 8000], [[], ["埴轮",
      "活死人的呼声"], [], ["冰"], [], ["双生精灵", "反查"]]), none] := by decide +kernel

/-- 黄金卿 黄金国巫妖（密码 95440946）的替身：永久辉煌的黄金乡要自己场上有「黄金国巫妖」怪兽。

导入不了（从手卡把它和 1 张魔法、陷阱卡送去墓地，再选场上的卡送去墓地），这里只写卡名和数值。 -/
def eldlichTheGoldenLord : Card :=
  { name := "黄金卿 黄金国巫妖",
    kind := .monster { level := 10, atk := 2500, dfn := 2800, race := .zombie, attr := .light },
    series := ["Eldlich"] }

/-- 反射之圣刻印要解放「圣刻」怪兽；妖仙兽的秘技要自己场上有「妖仙兽」卡，而且没有别的表侧表示的怪兽；吸血鬼的支配要「吸血鬼」怪兽，破坏的是怪兽的话回复它的原本攻击力；
永久辉煌的黄金乡要自己场上有「黄金国巫妖」怪兽，再解放 1 只不死族怪兽（解放黄金卿 黄金国巫妖自己也行）；英雄规则2 只能无效以墓地的卡为对象的效果（死者苏生、马头鬼） -/
theorem puzzle734_counter_rules :
    let s := fun (h m : List Card) (g n : List Card) (r : Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, spellTraps := [umi.toSet] }
      { monsters := n.map (·.toMonster), spellTraps := [r.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map
        fun l => l.map (·.name));
    let u := fun l => Action.activateSet 0 none l; let p := [Action.pass, .pass]; let a := Action.activate 0 none;
    let i := Action.ignite 0 [1] none; let k := [cannonSoldier, axeRaider]; let h := hieraticSealOfReflection;
    let y := yosenjusSecretMove; let j := yosenjuMagat; let v := vampireDomination; let w := vampireHunter;
    let g := goldenLandForever; let e := eldlichTheGoldenLord; let b := Action.activate 0 (some (.grave .mine 0));
    let f := [hinotama]; let q := [hieraticSealOfTheDragonKing]; let r := herosRule2;
    [see (s f [] [] (hyo :: q) h) ([a, u [1]] ++ p), see (s f [] [] (hyo :: q) h) [a, u [0]],
      see (s [] k [] q h) ([i, u [0]] ++ p), see (s f [] [] [j] y) ([a, u []] ++ p),
      see (s f [] [] [j, hyo] y) [a, u []], see (s f [] [] [hyo] y) [a, u []],
      see (s [] k [] [j] y) ([i, u []] ++ p), see (s [] k [] [w] v) ([i, u []] ++ p),
      see (s f [] [] [w] v) ([a, u []] ++ p), see (s f [] [] [hyo] v) [a, u []],
      see (s f [] [] [e, clownZombie] g) ([a, u [1]] ++ p), see (s f [] [] [e] g) ([a, u [0]] ++ p),
      see (s f [] [] [clownZombie] g) [a, u [0]], see (s f [] [] [e, hyo] g) [a, u [1]],
      see (s [monsterReborn] [] [hyo] [] r) ([b, u []] ++ p), see (s f [] [hyo] [] r) [a, u []],
      see (s [] [] [mezuki, clownZombie] [] r) ([.activateGrave 0 (some (.grave .mine 0)), u []] ++ p)] =
    [some ([8000, 8000], [[], ["冰"], ["火球"], ["龙王之圣刻印", "反射之圣刻印"]]), none, some ([8000, 8000], [[], [],
      ["巨斧袭击者", "加农炮兵"], ["龙王之圣刻印", "反射之圣刻印"]]), some ([8000, 8000], [[], ["妖仙兽 凶旋岚"], ["火球"], ["妖仙兽的秘技"]]),
      none, none, some ([8000, 8000], [[], ["妖仙兽 凶旋岚"], ["巨斧袭击者", "加农炮兵"], ["妖仙兽的秘技"]]), some ([8000, 9400],
      [[], ["吸血鬼杀手"], ["巨斧袭击者", "加农炮兵"], ["吸血鬼的支配"]]), some ([8000, 8000], [[], ["吸血鬼杀手"], ["火球"], ["吸血鬼的支配"]]),
      none, some ([8000, 8000], [[], ["黄金卿 黄金国巫妖"], ["火球"], ["杀人小丑僵尸", "永久辉煌的黄金乡"]]), some ([8000, 8000], [[],
      [], ["火球"], ["黄金卿 黄金国巫妖", "永久辉煌的黄金乡"]]), none, none, some ([8000, 8000], [[], [], ["冰", "死者苏生"],
      ["英雄规则2"]]), none, some ([8000, 8000], [[], [], ["杀人小丑僵尸"], ["英雄规则2"]])] := by decide +kernel

/-- 魔偶甜点·布丁公主（密码 74641045）的替身：魔偶甜点茶休的「那之后」要自己场上有它。

导入不了（被对方破坏送去墓地的话回到卡组），这里写卡名、数值和「自己墓地没有怪兽的话攻击力·守备力上升 800」。 -/
def madolchePuddingcess : Card :=
  { name := "魔偶甜点·布丁公主",
    kind := .monster { level := 5, atk := 1000, dfn := 1000, race := .fairy, attr := .earth,
                       fluxes := [{ me := true, atkUp := 800, defUp := 800,
                                    whens := [.count { f := {}, myGrave := true } 0 (some 0)] }] },
    series := ["Madolche"] }

/-- 魔偶甜点茶休：自己墓地没有怪兽才能发动，魔法卡回到手卡，自己场上有魔偶甜点·布丁公主的话可以再破坏对方场上 1 张卡（自己的卡不能选），怪兽的效果不行。
龙星的九支：发动的卡回到卡组，那之后一定要选自己场上 1 张表侧表示的「龙星」卡破坏（盖放的卡、别的怪兽不能选，也不能不选）；流氓佣兵部队已经解放了，回不了卡组，后面的破坏也没有 -/
theorem puzzle734_back_rules :
    let s := fun (h m : List Card) (g n : List Card) (r : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), spellTraps := [umi.toSet], deck := [haniwa] }
      { monsters := n.map (·.toMonster), spellTraps := r.map (·.toSet), grave := g };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.spellTraps.map (·.card), t.me.grave, t.me.deck,
        t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.opp.grave].map fun l => l.map (·.name));
    let u := Action.activateSet 0 none; let p := [Action.pass, .pass]; let a := Action.activate 0 none;
    let i := Action.ignite 0 [1] none; let k := [cannonSoldier, axeRaider]; let t := [madolcheTeaBreak];
    let d := [ninePillarsOfYangZing, insectBarrier]; let x := madolchePuddingcess; let f := [hinotama, ookazi];
    let z := { name := "地龙星-狴犴",
               kind := .monster { level := 3, atk := 1600, dfn := 0, race := .wyrm, attr := .earth },
               series := ["Yang Zing"] };
    let c := fun w j => Action.choose (some (.monster w j));
    [see (s f [axeRaider] [] [] t) ([a, u] ++ p), see (s f [axeRaider] [hinotama] [] t) ([a, u] ++ p),
      see (s f [axeRaider] [hyo] [] t) [a, u], see (s [] k [] [] t) [i, u],
      see (s f [axeRaider] [] [x] t) ([a, u] ++ p ++ [c .mine 0]),
      see (s f [axeRaider] [] [x] t) ([a, u] ++ p ++ [.choose (some (.spellTrap .mine 0))]),
      see (s f [axeRaider] [] [x] t) ([a, u] ++ p ++ [.choose none]),
      see (s f [axeRaider] [] [x] t) ([a, u] ++ p ++ [c .opp 0]),
      see (s f [] [] [z, hyo] d) ([a, u] ++ p ++ [c .opp 0]), see (s f [] [] [z, hyo] d) ([a, u] ++ p ++ [c .opp 1]),
      see (s f [] [] [z, hyo] d) ([a, u] ++ p ++ [.choose none]), see (s f [] [] [hyo] d) [a, u],
      see (s [] k [] [z] d) ([i, u] ++ p ++ [c .opp 0]),
      see (s [] [exiledForce] [] [z, hyo] d) ([.ignite 0 [0] (some (.monster .opp 1)), u] ++ p)] =
    [some [["昼夜的大火灾", "火球"], ["巨斧袭击者"], ["海"], [], ["埴轮"], [], [], ["魔偶甜点茶休"]], some [["昼夜的大火灾", "火球"],
      ["巨斧袭击者"], ["海"], [], ["埴轮"], [], [], ["火球", "魔偶甜点茶休"]], none, none, some [["昼夜的大火灾", "火球"], [], ["海"],
      ["巨斧袭击者"], ["埴轮"], ["魔偶甜点·布丁公主"], [], ["魔偶甜点茶休"]], some [["昼夜的大火灾", "火球"], ["巨斧袭击者"], [], ["海"], ["埴轮"],
      ["魔偶甜点·布丁公主"], [], ["魔偶甜点茶休"]], some [["昼夜的大火灾", "火球"], ["巨斧袭击者"], ["海"], [], ["埴轮"], ["魔偶甜点·布丁公主"], [],
      ["魔偶甜点茶休"]], none, some [["昼夜的大火灾"], [], ["海"], [], ["埴轮", "火球"], ["冰"], ["除虫网"], ["龙星的九支", "地龙星-狴犴"]],
      none, none, none, some [[], [], ["海"], ["巨斧袭击者"], ["埴轮", "加农炮兵"], [], ["除虫网"], ["龙星的九支", "地龙星-狴犴"]],
      some [[], [], ["海"], ["流氓佣兵部队"], ["埴轮"], ["地龙星-狴犴", "冰"], ["除虫网"], ["龙星的九支"]]] := by decide +kernel

/-! ## 残局 735：帝之敕命

自己手卡有热辣辣弓手（攻 1200；召唤成功的话给与 500 伤害），卡组最上面是火星（200 伤害）；对手场上有表侧表示的帝之敕命（召唤成功时发动的怪兽的效果的发动无效，那之后发动的玩家抽 1 张），基本分 1400。

对手把热辣辣弓手的效果无效的话，自己抽到火星：200 + 1200。 -/

def puzzle735 (lp : Nat) : State :=
  State.setup
    { hand := [achachaArcher], deck := [sparks, haniwa] }
    { lp, spellTraps := [faceUp byOrderOfTheEmperor] }

theorem puzzle735_line :
    (puzzle735 1400).isLethal [.summon 0 [], .trigger 0 none, .activateField 0 0 none [], .pass, .pass,
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle735_wins : (puzzle735 1400).Wins := by win_search

theorem puzzle735_lp1401 : ¬ (puzzle735 1401).Wins := by no_win_search

/-- 超量诛罚：自己场上有超量怪兽的话，丢弃 1 张手卡，把 5 星以上的怪兽的效果无效并破坏；没有超量怪兽、没有手卡、4 星的加农炮兵都不行；1 回合 1 次 -/
theorem puzzle735_rules :
    let s := fun (m n : List Card) (o : List Card) => State.setup
      { monsters := m.map (·.toMonster) }
      { hand := o, monsters := n.map (·.toMonster), spellTraps := [faceUp xyzWrath] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card),
        t.me.grave, t.opp.grave].map fun l => l.map (·.name));
    let c := superConductorTyranno; let e := enishiShiensChancellor; let x := bladeArmorNinja; let o := [hinotama, hyo];
    let u := fun i => Action.activateField 0 0 none [i]; let p := [Action.pass, .pass];
    let b := some (Target.monster .opp 0);
    let i := Action.ignite 0 [1] none;
    [see (s [c, axeRaider] [x] o) ([i, u 0] ++ p), see (s [c, axeRaider] [axeRaider] o) [i, u 0],
      see (s [c, axeRaider] [x] []) [i, u 0], see (s [cannonSoldier, axeRaider] [x] o) [i, u 0],
      see (s [e] [x] o) ([.ignite 0 [] b, u 1] ++ p),
      see (s [e, c, axeRaider] [x] o) ([.ignite 0 [] b, u 1] ++ p ++ [i] ++ p),
      see (s [e, c, axeRaider] [x] o) ([.ignite 0 [] b, u 1] ++ p ++ [i, u 0])] =
    [some ([8000, 8000], [[], ["机甲忍者 刃心"], ["超量诛罚"], ["巨斧袭击者", "超传导恐兽"], ["火球"]]), none, none, none,
      some ([8000, 8000], [[], ["机甲忍者 刃心"], ["超量诛罚"], ["紫炎的老中 缘"], ["冰"]]), some ([8000, 7000], [["超传导恐兽"],
      ["机甲忍者 刃心"], ["超量诛罚"], ["紫炎的老中 缘", "巨斧袭击者"], ["冰"]]), none] := by decide +kernel

/-- 帝之敕命：热辣辣弓手、音速鸟召唤成功时发动的效果的发动无效，发动的玩家抽 1 张；自己的帝之敕命对自己的怪兽也能用；加农炮兵的效果、魔法卡不行，对方的帝之敕命的效果也不能用它来无效 -/
theorem puzzle735_order_rules :
    let s := fun (h m : List Card) (t u : List SetCard) => State.setup
      { hand := h, monsters := m.map (·.toMonster), deck := [hyo, sonicBird, blackMagicRitual], spellTraps := t }
      { hand := [haniwa], spellTraps := u, deck := [hyo] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.hand, t.me.monsters.map (·.toCard), t.me.spellTraps.map (·.card),
        t.opp.spellTraps.map (·.card), t.me.grave].map fun l => l.map (·.name));
    let r := faceUp byOrderOfTheEmperor; let u := Action.activateField 0 0 none []; let p := [Action.pass, .pass];
    let a := [Action.summon 0 [], .trigger 0 none];
    [see (s [achachaArcher] [] [] [r]) (a ++ [u] ++ p), see (s [achachaArcher] [] [] [r]) (a ++ p),
      see (s [sonicBird] [] [] [r]) (a ++ [u] ++ p), see (s [achachaArcher] [] [r] []) (a ++ [.pass, u] ++ p),
      see (s [] [cannonSoldier, axeRaider] [] [r]) [.ignite 0 [1] none, u],
      see (s [hinotama] [] [] [r]) [.activate 0 none, u],
      see (s [achachaArcher] [] [r] [r]) (a ++ [u, u])] =
    [some ([8000, 8000], [["冰"], ["热辣辣弓手"], [], ["帝之敕命"], []]), some ([8000, 7500], [[], ["热辣辣弓手"], [],
      ["帝之敕命"], []]), some ([8000, 8000], [["冰"], ["音速鸟"], [], ["帝之敕命"], []]), some ([8000, 8000], [["冰"],
      ["热辣辣弓手"], ["帝之敕命"], [], []]), none, none, none] := by decide +kernel

/-- 王者的看破（自己场上要有 7 星以上的通常怪兽）：召唤、魔法卡的发动无效，6 星的恶魔召唤不够，怪兽的效果不行。
龙辉巧流星群（自己场上要有仪式怪兽）：对方召唤、特殊召唤的怪兽回到卡组，这个卡名的卡 1 回合只能发动 1 张，魔法卡不行。
角笛粉碎：要无效召唤的反冲、神之宣告可以无效，怪兽召唤成功；神之宣告无效的是魔法卡的发动的话不行 -/
theorem puzzle735_horn_rules :
    let s := fun (h m : List Card) (t : List Card) (n u : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), spellTraps := t.map (·.toSet), deck := [haniwa] }
      { monsters := n.map (·.toMonster), spellTraps := u.map (·.toSet) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.grave, t.me.deck, t.opp.monsters.map (·.toCard), t.opp.grave].map fun l =>
        l.map (·.name));
    let u := Action.activateSet 0 none; let p := [Action.pass, .pass]; let a := Action.activate 0 none;
    let b := Action.summon 0 []; let v := [championsVigilance]; let w := [blueEyesWhiteDragon];
    let k := [cannonSoldier, axeRaider]; let i := Action.ignite 0 [1] none; let d := [drytronMeteorShower];
    let r := [heraldOfPerfection]; let h := [smashingHorn]; let c := [forcedBack];
    [see (s [hyo] [] [] w v) ([b, u] ++ p), see (s [hyo] [] [] [summonedSkull] v) [b, u],
      see (s [hinotama] [] [] w v) ([a, u] ++ p), see (s [] k [] w v) [i, u],
      see (s [hyo] [] [] r d) ([b, u] ++ p), see (s [hyo] [] [] w d) [b, u], see (s [hinotama] [] [] r d) [a, u],
      see (s [cyberDragon, hyo] [] [] r (d ++ d)) ([.proc 0 false [], u] ++ p ++ [b] ++ p),
      see (s [cyberDragon, hyo] [] [] r (d ++ d)) ([.proc 0 false [], u] ++ p ++ [b, u]),
      see (s [hyo] [] h [] c) ([b, u, u] ++ p), see (s [hyo] [] [] [] c) ([b, u] ++ p),
      see (s [hinotama] [] h [] [solemnJudgment]) [a, u, u], see (s [hyo] [] h [] [solemnJudgment]) ([b, u, u] ++ p),
      see (s [hyo] [] h [] [raigekiBreak]) [b, u]] =
    [some [[], ["冰"], ["埴轮"], ["青眼白龙"], ["王者的看破"]], none, some [[], ["火球"], ["埴轮"], ["青眼白龙"], ["王者的看破"]], none,
      some [[], [], ["埴轮", "冰"], ["神光之宣告者"], ["龙辉巧流星群"]], none, none, some [["冰"], [], ["埴轮", "电子龙"],
      ["神光之宣告者"], ["龙辉巧流星群"]], none, some [["冰"], ["角笛粉碎"], ["埴轮"], [], ["反冲"]], some [[], [], ["埴轮"], [],
      ["反冲"]], none, some [["冰"], ["角笛粉碎"], ["埴轮"], [], ["神之宣告"]], none] := by decide +kernel

/-! ## 残局 736：神光之宣告者

自己手卡有恶魔根源（攻 2500；解放手卡·场上 1 只「恶魔」怪兽，从手卡特殊召唤；特殊召唤的话，从手卡·卡组·墓地把 1 只攻击力 2500 的恶魔族·6 星怪兽特殊召唤）、恶魔士兵和地割，卡组有恶魔召唤（攻 2500）和埴轮；
对手场上有神光之宣告者（攻 1800；从手卡把 1 只天使族怪兽送去墓地，把自己的发动无效并破坏），手卡只有 1 张幸福恋人（天使族），基本分 3200。

先用地割：对手把它无效的话，手卡的天使族怪兽就用完了，恶魔根源和恶魔召唤都能上场，700 + 2500。先特殊召唤恶魔根源的话会被无效，那样只剩下地割。 -/

def puzzle736 (lp : Nat) : State :=
  State.setup
    { hand := [archfiendsOrigin, archfiendSoldier, fissure], deck := [summonedSkull, haniwa] }
    { lp, hand := [happyLover], monsters := [heraldOfPerfection.toMonster] }

theorem puzzle736_line :
    (puzzle736 3200).isLethal [.activate 2 none, .quick 0 none [0], .pass, .pass, .rise false 0 none [2], .pass,
      .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle736_wins : (puzzle736 3200).Wins := by win_search

theorem puzzle736_lp3201 : ¬ (puzzle736 3201).Wins := by no_win_search

/-- 天位骑士：以它为对象的收缩、流氓佣兵部队的效果、强制脱出装置，丢弃相同种类的手卡就无效；种类不对、没有以它为对象（地碎）不行；1 回合 1 次 -/
theorem puzzle736_rules :
    let s := fun (h m : List Card) (t : List SetCard) (o : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), spellTraps := t }
      { hand := o, monsters := [arcanaKnightJoker.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.atksOf .mine, t.atksOf .opp], [t.me.hand, t.me.grave, t.opp.hand, t.opp.grave].map fun l => l.map (·.name));
    let o := [hinotama, hyo, sakuretsuArmor]; let u := fun i => Action.quick 0 none [i];
    let p := [Action.pass, .pass]; let b := some (Target.monster .opp 0); let a := Action.activate 0 b;
    let e := compulsoryEvacuationDevice.toSet;
    [see (s [shrink] [] [] o) ([a, u 0] ++ p), see (s [shrink] [] [] o) [a, u 1], see (s [shrink] [] [] o) [a, u 2],
      see (s [] [exiledForce] [] o) ([.ignite 0 [0] b, u 1] ++ p), see (s [] [exiledForce] [] o) [.ignite 0 [0] b, u 0],
      see (s [] [] [e] o) ([.activateSet 0 b, u 2] ++ p), see (s [] [] [e] o) [.activateSet 0 b, u 0],
      see (s [smashingGround] [] [] o) [.activate 0 none, u 0],
      see (s [shrink, bookOfMoon] [] [] [hinotama, ookazi]) ([a, u 0] ++ p ++ [a] ++ p),
      see (s [shrink, bookOfMoon] [] [] [hinotama, ookazi]) ([a, u 0] ++ p ++ [a, u 0])] =
    [some ([[], [3800]], [[], ["收缩"], ["冰", "炸裂装甲"], ["火球"]]), none, none, some ([[], [3800]], [[], ["流氓佣兵部队"],
      ["火球", "炸裂装甲"], ["冰"]]), none, some ([[], [3800]], [[], ["强制脱出装置"], ["火球", "冰"], ["炸裂装甲"]]), none, none,
      some ([[], [3800]], [[], ["收缩", "月之书"], ["昼夜的大火灾"], ["火球"]]), none] := by decide +kernel

/-- 召唤兽 梅尔卡巴：把相同种类的 1 张手卡送去墓地，发动无效，那张卡除外；解放了自己的流氓佣兵部队留在墓地；1 回合 1 次 -/
theorem puzzle736_mechaba_rules :
    let s := fun (h m : List Card) (t : List SetCard) (o : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), spellTraps := t, deck := [haniwa] }
      { hand := o, monsters := [invokedMechaba.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.me.banished,
        t.opp.hand, t.opp.grave].map fun l => l.map (·.name));
    let o := [hinotama, hyo, sakuretsuArmor]; let u := fun i => Action.quick 0 none [i];
    let p := [Action.pass, .pass]; let b := some (Target.monster .opp 0); let a := Action.activate 0 none;
    [see (s [hinotama] [] [] o) ([a, u 0] ++ p), see (s [hinotama] [] [] o) [a, u 1],
      see (s [] [cannonSoldier, axeRaider] [] o) ([.ignite 0 [1] none, u 1] ++ p),
      see (s [] [exiledForce] [] o) ([.ignite 0 [0] b, u 1] ++ p),
      see (s [] [] [jarOfGreed.toSet] o) ([.activateSet 0 none, u 2] ++ p),
      see (s [] [] [jarOfGreed.toSet] o) [.activateSet 0 none, u 0],
      see (s [hinotama, ookazi] [] [] [hinotama, sparks]) ([a, u 0] ++ p ++ [a, u 0])] =
    [some ([8000, 8000], [[], ["召唤兽 梅尔卡巴"], [], ["火球"], ["冰", "炸裂装甲"], ["火球"]]), none, some ([8000, 8000], [[],
      ["召唤兽 梅尔卡巴"], ["巨斧袭击者"], ["加农炮兵"], ["火球", "炸裂装甲"], ["冰"]]), some ([8000, 8000], [[], ["召唤兽 梅尔卡巴"],
      ["流氓佣兵部队"], [], ["火球", "炸裂装甲"], ["冰"]]), some ([8000, 8000], [[], ["召唤兽 梅尔卡巴"], [], ["强欲之瓶"], ["火球", "冰"],
      ["炸裂装甲"]]), none, none] := by decide +kernel

/-- 神影依·舍金纳迦：特殊召唤的怪兽在场上发动的效果才能无效，手卡要有「影依」卡；那之后送去墓地的必须是「影依」卡，影依兽被效果送去墓地的话抽 1 张；流氓佣兵部队解放了自己，看它发动时的样子，也能无效，但是没有破坏它，就不送去墓地；
它被送去墓地的话，把墓地的与神之假身的接触加入手卡 -/
theorem puzzle736_shekhinaga_rules :
    let s := fun (h : List Card) (m : List Monster) (o g : List Card) => State.setup
      { hand := h, monsters := m }
      { hand := o, monsters := [elShaddollShekhinaga.toMonster], deck := [haniwa], grave := g };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.hand, t.opp.grave].map fun l =>
        l.map (·.name);
    let k := cannonSoldier.toMonster; let x := axeRaider.toMonster; let y := special k;
    let i := Action.ignite 0 [1] none; let u := Action.quick 0 none []; let p := [Action.pass, .pass];
    let d := fun n => Action.choose (some (.discard [n])); let f := [elShaddollFusion];
    [see (s [] [y, x] [hyo, elShaddollFusion] []) ([i, u] ++ p ++ [d 1]),
      see (s [] [y, x] [hyo, elShaddollFusion] []) ([i, u] ++ p ++ [d 0]),
      see (s [] [k, x] [hyo, elShaddollFusion] []) [i, u], see (s [] [y, x] [hyo] []) [i, u],
      see (s [] [y, x] [shaddollBeast] []) ([i, u] ++ p ++ [d 0, .trigger 0 none] ++ p),
      see (s [] [special exiledForce.toMonster] [elShaddollFusion] [])
        ([.ignite 0 [0] (some (.monster .opp 0)), u] ++ p),
      see (s [smashingGround] [] [] f) ([.activate 0 none] ++ p ++ [.trigger 0 (some (.grave .opp 0))] ++ p),
      see (s [hinotama] [] f []) [.activate 0 none, u]] =
    [some [[], ["神影依·舍金纳迦"], ["巨斧袭击者", "加农炮兵"], ["冰"], ["与神之假身的接触"]], none, none, none, some [[], ["神影依·舍金纳迦"],
      ["巨斧袭击者", "加农炮兵"], ["埴轮"], ["影依兽"]], some [[], ["神影依·舍金纳迦"], ["流氓佣兵部队"], ["与神之假身的接触"], []], some [[], [],
      ["地碎"], ["与神之假身的接触"], ["神影依·舍金纳迦"]], none] := by decide +kernel

/-- 青眼光龙：墓地每有 1 只龙族怪兽攻击力上升 300；以它为对象的效果都无效，没有次数限制；没有以它为对象的地碎不行；解放自己场上的青眼究极龙才能特殊召唤，青眼白龙不行 -/
theorem puzzle736_shining_rules :
    let s := fun (h m n : List Card) (g : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g }
      { monsters := n.map (·.toMonster), grave := g };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.atksOf .mine, t.atksOf .opp], [t.me.grave, t.opp.grave].map fun l => l.map (·.name));
    let g := [hyozanryu, axeRaider, babyDragon]; let w := blueEyesShiningDragon; let u := Action.quick 0 none [];
    let p := [Action.pass, .pass]; let b := some (Target.monster .opp 0); let a := Action.activate 0 b;
    [see (s [] [] [w] g) [], see (s [shrink, bookOfMoon] [] [w] g) ([a, u] ++ p ++ [a, u] ++ p),
      see (s [] [exiledForce] [w] g) ([.ignite 0 [0] b, u] ++ p),
      see (s [smashingGround] [] [w] g) [.activate 0 none, u],
      see (s [rushRecklessly] [w] [] g) ([.activate 0 (some (.monster .mine 0)), .pass, u] ++ p),
      see (s [w] [blueEyesUltimateDragon] [] g) ([.proc 0 false [0]] ++ p),
      see (s [w] [blueEyesWhiteDragon] [] g) [.proc 0 false [0]]] =
    [some ([[], [3600]], [["钻石龙", "巨斧袭击者", "宝贝龙"], ["钻石龙", "巨斧袭击者", "宝贝龙"]]), some ([[], [3600]], [["钻石龙",
      "巨斧袭击者", "宝贝龙", "收缩", "月之书"], ["钻石龙", "巨斧袭击者", "宝贝龙"]]), some ([[], [3600]], [["钻石龙", "巨斧袭击者", "宝贝龙",
      "流氓佣兵部队"], ["钻石龙", "巨斧袭击者", "宝贝龙"]]), none, some ([[3600], []], [["钻石龙", "巨斧袭击者", "宝贝龙", "突进"], ["钻石龙",
      "巨斧袭击者", "宝贝龙"]]), some ([[3900], []], [["钻石龙", "巨斧袭击者", "宝贝龙", "青眼究极龙"], ["钻石龙", "巨斧袭击者", "宝贝龙"]]),
      none] := by decide +kernel

/-- 神光之宣告者：从手卡把 1 只天使族怪兽送去墓地，把对方的发动无效并破坏，没有次数限制，天使族怪兽用完就没有了 -/
theorem puzzle736_herald_rules :
    let s := fun (h m : List Card) (o : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster) } { hand := o, monsters := [heraldOfPerfection.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.hand, t.me.grave,
        t.opp.grave].map fun l => l.map (·.name));
    let q := fun j => Action.quick 0 none [j]; let p := [Action.pass, .pass]; let a := Action.activate 0 none;
    let i := Action.ignite 0 [1] none; let k := [cannonSoldier, axeRaider];
    let o := [hyo, happyLover, dunamesDarkWitch];
    [see (s [raigeki] [] o) ([a, q 1] ++ p), see (s [raigeki] [] o) [a, q 0], see (s [] k o) ([i, q 2] ++ p),
      see (s [raigeki, hinotama] [] o) ([a, q 1] ++ p ++ [a, q 1] ++ p),
      see (s [raigeki, hinotama, sparks] [] o) ([a, q 1] ++ p ++ [a, q 1] ++ p ++ [a] ++ p)] =
    [some ([8000, 8000], [[], ["神光之宣告者"], ["冰", "神力女武神"], ["雷击"], ["幸福恋人"]]), none, some ([8000, 8000], [[],
      ["神光之宣告者"], ["冰", "幸福恋人"], ["巨斧袭击者", "加农炮兵"], ["神力女武神"]]), some ([8000, 8000], [[], ["神光之宣告者"], ["冰"],
      ["雷击", "火球"], ["幸福恋人", "神力女武神"]]), some ([8000, 7800], [[], ["神光之宣告者"], ["冰"], ["雷击", "火球", "火星"],
      ["幸福恋人", "神力女武神"]])] := by decide +kernel

/-- 恶魔根源：解放手卡或者场上 1 只「恶魔」怪兽，从手卡特殊召唤，1 回合 1 次；特殊召唤的话，从卡组、手卡、墓地（刚解放的也行）把恶魔召唤特殊召唤，攻击力 2400 的塔瓦弯刀恶魔不行；
自己场上有恶魔召唤的话，对方的怪兽的效果的发动无效并破坏，1 回合 1 次 -/
theorem puzzle736_origin_rules :
    let s := fun (h m : List Card) (g d : List Card) (n : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, deck := d } { monsters := n.map (·.toMonster) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.deck, t.opp.monsters.map (·.toCard), t.opp.grave].map
        fun l => l.map (·.name));
    let q := fun j => Action.quick j none []; let p := [Action.pass, .pass]; let i := Action.ignite 0 [1] none;
    let o := archfiendsOrigin; let a := archfiendSoldier; let k := summonedSkull; let x := axeRaider;
    let r := fun j => [Action.rise false 0 none [j]] ++ p; let c := cannonSoldier; let t := Action.trigger 0 none;
    let e := fun w => Action.choose (some w);
    [see (s [o, hyo, a] [] [] [haniwa, k] []) (r 6 ++ [t] ++ p ++ [e (.deck 1 false)]),
      see (s [o, k] [a] [] [] []) (r 0 ++ [t] ++ p ++ [e (.hand 0 true)]),
      see (s [o] [k] [] [] []) (r 0 ++ [t] ++ p ++ [e (.gy 0 false)]),
      see (s [o, hyo, a] [] [] [] []) [.rise false 0 none [2]],
      see (s [o, o, a, a] [] [] [] []) (r 6 ++ [.rise false 0 none [2]]),
      see (s [o, a] [] [] [haniwa, beastOfTalwar] []) (r 2 ++ [t]),
      see (s [] [c, x] [] [] [o, k]) ([i, q 0] ++ p), see (s [] [c, x] [] [] [o, a]) [i, q 0],
      see (s [] [c, c, x, x] [] [] [o, o, k]) ([.ignite 0 [2] none, q 0] ++ p ++ [.ignite 0 [1] none, q 1])] =
    [some [["冰"], ["恶魔根源", "恶魔召唤"], ["恶魔士兵"], ["埴轮"], [], []], some [[], ["恶魔根源", "恶魔召唤"], ["恶魔士兵"], [], [],
      []], some [[], ["恶魔根源", "恶魔召唤"], [], [], [], []], none, none, none, some [[], [], ["巨斧袭击者", "加农炮兵"], [],
      ["恶魔根源", "恶魔召唤"], []], none, none] := by decide +kernel

/-! ## 残局 737：健忘

自己场上有加农炮兵（攻 1400；解放 1 只怪兽，给与 500 伤害）、双生精灵（攻 1900）和巨斧袭击者（攻 1700）；对手场上有里侧表示的健忘（表侧攻击表示的怪兽发动的效果无效，那只怪兽变成守备表示），基本分 6000。

先用三只怪兽攻击，主要阶段 2 再解放：健忘只能无效一次，1400 + 1900 + 1700 + 500 + 500。 -/

def puzzle737 (lp : Nat) : State :=
  State.setup
    { monsters := [cannonSoldier.toMonster, geminiElf.toMonster, axeRaider.toMonster] }
    { lp, spellTraps := [memoryLoss.toSet] }

theorem puzzle737_line :
    (puzzle737 6000).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass, .toMain2,
      .ignite 0 [1] none, .activateSet 0 none, .pass, .pass, .ignite 0 [1] none, .pass, .pass,
      .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

theorem puzzle737_wins : (puzzle737 6000).Wins := by win_search

theorem puzzle737_lp6001 : ¬ (puzzle737 6001).Wins := by no_win_search

/-- 虫惑的落穴：这个回合特殊召唤的怪兽在场上发动的效果无效，那只怪兽破坏；解放了自己、已经不在场上的也可以，这时候没有怪兽破坏；以前特殊召唤的、这个回合通常召唤的怪兽不行 -/
theorem puzzle737_rules :
    let s := fun (h : List Card) (m : List Monster) (g u : List Card) => State.setup
      { hand := h, monsters := m, grave := g }
      { hand := [mysticalElf], monsters := [hyo.toMonster], spellTraps := u.map (·.toSet) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map
        fun l => l.map (·.name));
    let k := cannonSoldier; let i := Action.ignite 0 [0] none; let u := Action.activateSet 0 none;
    let p := [Action.pass, .pass]; let r := [traptrixTrapHoleNightmare];
    let b := Action.activate 0 (some (.grave .mine 0));
    [see (s [monsterReborn] [] [k] r) ([b] ++ p ++ [i, u] ++ p),
      see (s [monsterReborn] [axeRaider.toMonster] [k] r) ([b] ++ p ++ [.ignite 1 [0] none, u] ++ p),
      see (s [] [special k.toMonster, axeRaider.toMonster] [] r) [.ignite 0 [1] none, u],
      see (s [k] [axeRaider.toMonster] [] r) ([.summon 0 []] ++ p ++ [.ignite 1 [0] none, u]),
      see (s [monsterReborn] [k.toMonster] [axeRaider] r) ([b] ++ p ++ [.ignite 0 [1] none, u]),
      see (s [] [special k.toMonster] [] r) [i, u]] =
    [some ([8000, 8000], [[], ["冰"], ["死者苏生", "加农炮兵"], ["虫惑的落穴"]]), some ([8000, 8000], [[], ["冰"], ["死者苏生",
      "巨斧袭击者", "加农炮兵"], ["虫惑的落穴"]]), none, none, none, none] := by decide +kernel

/-- 健忘：对方表侧攻击表示的加农炮兵的效果无效，变成守备表示；守备表示的、解放了自己已经不在场上的、连接怪兽（不能变成守备表示）、手卡的 D.D.乌鸦不行 -/
theorem puzzle737_memory_rules :
    let s := fun (h : List Card) (m : List Monster) (g : List Card) (u : List Card) => State.setup
      { hand := h, monsters := m, grave := g, spellTraps := [brandedBeast.toFaceUp none] }
      { monsters := [hyo.toMonster], spellTraps := u.map (·.toSet) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], t.me.monsters.map (·.pos == .attack), [t.me.monsters.map (·.toCard),
        t.me.grave, t.opp.grave].map fun l => l.map (·.name));
    let k := cannonSoldier; let x := axeRaider.toMonster; let i := Action.ignite 0 [1] none;
    let u := Action.activateSet 0 none; let p := [Action.pass, .pass]; let r := [memoryLoss];
    let g := [cyberseWhiteHat];
    [see (s [] [k.toMonster, x] [] r) ([i, u] ++ p), see (s [] [k.toMonster .defense, x] [] r) [i, u],
      see (s [] [exiledForce.toMonster] [] r) [.ignite 0 [0] (some (.monster .opp 0)), u],
      see (s [] [{ splashMage.toMonster with zone := .emz true }] g r) [.ignite 0 [] (some (.grave .mine 0)), u],
      see (s [dDCrow] [x] g r) [.activate 0 (some (.grave .mine 0)), u]] =
    [some ([8000, 8000], [false], [["加农炮兵"], ["巨斧袭击者"], ["健忘"]]), none, none, none, none] := by decide +kernel

/-- 墓穴洞：手卡（D.D.乌鸦、DD 拉弥亚）、墓地（马头鬼）的怪兽的效果无效，给与 2000 伤害；场上的怪兽（解放了自己的也是）、魔法卡不行 -/
theorem puzzle737_hole_rules :
    let s := fun (h m g : List Card) (n u : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g }
      { monsters := n.map (·.toMonster), spellTraps := u.map (·.toSet), grave := [hyo], deck := [haniwa, changeSlime] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.me.banished,
        t.opp.deck, t.opp.grave].map fun l => l.map (·.name));
    let u := Action.activateSet 0 none; let p := [Action.pass, .pass]; let r := [gravediggersTrapHole];
    [see (s [dDCrow] [] [] [] r) ([.activate 0 (some (.grave .opp 0)), u] ++ p),
      see (s [] [] [mezuki, clownZombie] [] r) ([.activateGrave 0 (some (.grave .mine 0)), u] ++ p),
      see (s [] [cannonSoldier, axeRaider] [] [] r) [.ignite 0 [1] none, u],
      see (s [] [exiledForce] [] [hyo] r) [.ignite 0 [0] (some (.monster .opp 0)), u],
      see (s [dDLamia, darkContractWithTheGate] [] [] [] r) ([.rise false 0 none [2], u] ++ p),
      see (s [hinotama] [] [] [] r) [.activate 0 none, u]] =
    [some ([6000, 8000], [[], [], ["D.D.乌鸦"], [], ["埴轮", "变形史莱姆"], ["冰", "墓穴洞"]]), some ([6000, 8000], [[], [],
      ["杀人小丑僵尸"], ["马头鬼"], ["埴轮", "变形史莱姆"], ["冰", "墓穴洞"]]), none, none, some ([6000, 8000], [[], [],
      ["地狱门的契约书"], [], ["埴轮", "变形史莱姆"], ["冰", "墓穴洞"]]), none] := by decide +kernel

/-- 替罪的黑暗：要破坏场上的卡的雷击、旋风、流氓佣兵部队的效果无效，那之后一定要从卡组把 1 只 3 星以下的暗属性怪兽送去墓地；卡组没有的话不能发动；火球不行 -/
theorem puzzle737_dark_rules :
    let s := fun (h m : List Card) (d n u : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster) }
      { monsters := n.map (·.toMonster), spellTraps := u.map (·.toSet), deck := d };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.me.grave,
        t.opp.deck, t.opp.grave].map fun l => l.map (·.name);
    let u := Action.activateSet 0 none; let p := [Action.pass, .pass]; let r := [darkSacrifice, umi];
    let d := [clownZombie, axeRaider, hyo, skullServant]; let a := Action.activate 0 none;
    let c := fun i => Action.choose (some (.deck i false));
    [see (s [raigeki] [] d [hyo] r) ([a, u] ++ p ++ [c 0]), see (s [raigeki] [] d [hyo] r) ([a, u] ++ p ++ [c 3]),
      see (s [raigeki] [] d [hyo] r) ([a, u] ++ p ++ [c 1]), see (s [raigeki] [] d [hyo] r) ([a, u] ++ p ++ [c 2]),
      see (s [raigeki] [] d [hyo] r) ([a, u] ++ p ++ [.choose none]), see (s [raigeki] [] [axeRaider] [hyo] r) [a, u],
      see (s [mysticalSpaceTyphoon] [] d [] r) ([.activate 0 (some (.spellTrap .opp 1)), u] ++ p ++ [c 0]),
      see (s [] [exiledForce] d [hyo] r) ([.ignite 0 [0] (some (.monster .opp 0)), u] ++ p ++ [c 0]),
      see (s [hinotama] [] d [hyo] r) [a, u]] =
    [some [[], ["冰"], ["海"], ["雷击"], ["巨斧袭击者", "冰", "白骨"], ["替罪的黑暗", "杀人小丑僵尸"]], some [[], ["冰"], ["海"], ["雷击"],
      ["杀人小丑僵尸", "巨斧袭击者", "冰"], ["替罪的黑暗", "白骨"]], none, none, none, none, some [[], [], ["海"], ["旋风"], ["巨斧袭击者",
      "冰", "白骨"], ["替罪的黑暗", "杀人小丑僵尸"]], some [[], ["冰"], ["海"], ["流氓佣兵部队"], ["巨斧袭击者", "冰", "白骨"], ["替罪的黑暗",
      "杀人小丑僵尸"]], none] := by decide +kernel

/-! ## 残局 738：来自墓场的呼声

自己手卡有死者苏生，场上有里侧表示的活死人的呼声，墓地有恶魔召唤（攻 2500）和巨斧袭击者（攻 1700）；对手场上只有里侧表示的来自墓场的呼声（死者苏生的效果无效），基本分 2500。

死者苏生会被无效，恶魔召唤留给活死人的呼声：2500。 -/

def puzzle738 (lp : Nat) : State :=
  State.setup
    { hand := [monsterReborn], spellTraps := [callOfTheHaunted.toSet], grave := [summonedSkull, axeRaider] }
    { lp, spellTraps := [callOfTheGrave.toSet] }

theorem puzzle738_line :
    (puzzle738 2500).isLethal [.activate 0 (some (.grave .mine 0)), .activateSet 0 none, .pass, .pass,
      .activateSet 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle738_wins : (puzzle738 2500).Wins := by win_search

theorem puzzle738_lp2501 : ¬ (puzzle738 2501).Wins := by no_win_search

/-- 来自墓场的呼声只能连锁死者苏生（沉默的死者、雷击不行）；避雷针只能连锁雷击，无效之后对方的怪兽全部破坏 -/
theorem puzzle738_rules :
    let s := fun (h g : List Card) (n : List Monster) (u : List Card) => State.setup
      { hand := h, monsters := [axeRaider, battleOx].map (·.toMonster), grave := g }
      { monsters := n, spellTraps := u.map (·.toSet) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.me.grave,
        t.opp.grave].map fun l => l.map (·.name);
    let u := Action.activateSet 0 none; let p := [Action.pass, .pass]; let a := Action.activate 0 none;
    let b := Action.activate 0 (some (.grave .mine 0)); let g := [geminiElf]; let r := [antiRaigeki];
    let n := [hyo.toMonster];
    [see (s [monsterReborn] g n [callOfTheGrave]) ([b, u] ++ p), see (s [silentDoom] g n [callOfTheGrave]) [b, u],
      see (s [raigeki] g n [callOfTheGrave]) [a, u], see (s [raigeki] g n r) ([a, u] ++ p),
      see (s [darkHole] g n r) [a, u], see (s [raigeki] g n [antiRaigeki, starlightRoad]) ([a, u] ++ p ++ [a])] =
    [some [["巨斧袭击者", "牛头人"], ["冰"], [], ["双生精灵", "死者苏生"], ["来自墓场的呼声"]], none, none, some [[], ["冰"], [],
      ["双生精灵", "巨斧袭击者", "牛头人", "雷击"], ["避雷针"]], none, none] := by decide +kernel

/-- 狮鹫之翼只能连锁鹰身女妖的羽毛扫（大风暴不行），无效之后对方的魔法陷阱卡全部破坏；盗壶者只能连锁强欲之壶（贪欲之壶、迷途的羔羊不行），无效之后自己抽 1 张，
自己的强欲之壶也行；从手卡发动只能在自己的回合 -/
theorem puzzle738_wing_rules :
    let s := fun (h : List Card) (t u o : List Card) => State.setup
      { hand := h, spellTraps := t.map (·.toSet), deck := [haniwa, hyo, beanSoldier] }
      { hand := o, spellTraps := u.map (·.toSet), deck := [changeSlime, mysticalElf] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.spellTraps.map (·.card), t.opp.hand, t.opp.spellTraps.map (·.card), t.me.grave, t.opp.grave].map
        fun l => l.map (·.name);
    let u := Action.activateSet 0 none; let p := [Action.pass, .pass]; let a := Action.activate 0 none;
    let r := [gryphonWing, umi]; let t := [insectBarrier, mirrorForce]; let j := [jarRobber];
    [see (s [harpiesFeatherDuster] t r []) ([a, u] ++ p), see (s [heavyStorm] t r []) [a, u],
      see (s [potOfGreed] [] j []) ([a, u] ++ p), see (s [potOfAvarice] [] j []) [a, u],
      see (s [strayLambs] [] j []) [a, u], see (s [potOfGreed, jarRobber] [] [] []) ([a, .pass, a] ++ p),
      see (s [jarRobber] [] [] []) [a], see (s [potOfGreed] [] [] j) [a, a]] =
    [some [[], [], [], ["海"], ["除虫网", "神圣防护罩 -反射镜力-", "鹰身女妖的羽毛扫"], ["狮鹫之翼"]], none, some [[], [], ["变形史莱姆"], [],
      ["强欲之壶"], ["盗壶者"]], none, none, some [["埴轮"], [], [], [], ["盗壶者", "强欲之壶"], []], none, none] := by decide +kernel

/-! ## 残局 739：封狼雷坊

自己场上有加农炮兵（攻 1400；解放 1 只怪兽，给与 500 伤害）和封狼雷坊（攻 1900；从场上送去墓地的话，从手卡把 1 只雷族怪兽守备表示特殊召唤），手卡有雷魔神-桑迦（7 星，雷族）；对手场上没有卡，基本分 4800。

攻击之后在主要阶段 2 解放封狼雷坊，特殊召唤的雷魔神-桑迦再作一次代价，最后解放加农炮兵自己：1900 + 1400 + 500 + 500 + 500。 -/

def puzzle739 (lp : Nat) : State :=
  State.setup
    { hand := [sangaOfTheThunder], monsters := [cannonSoldier.toMonster, thunderclapMonk.toMonster] }
    { lp }

theorem puzzle739_line :
    (puzzle739 4800).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .toMain2, .ignite 0 [1] none, .pass, .pass, .trigger 0 none,
      .pass, .pass, .choose (some (.hand 0 true)), .ignite 0 [1] none, .pass, .pass, .ignite 0 [0] none, .pass,
      .pass] = true := by decide +kernel

theorem puzzle739_wins : (puzzle739 4800).Wins := by win_search

theorem puzzle739_lp4801 : ¬ (puzzle739 4801).Wins := by no_win_search

/-- 光子飞奔保镖：对方场上的怪兽的效果无效，给与 1000 伤害，1 回合 1 次；解放了自己的流氓佣兵部队也行；伤害步骤不行。
No.104 假面魔蹈士 闪光：战斗阶段对方的怪兽的效果的发动无效，给与 800 伤害，伤害步骤也行，主要阶段不行 -/
theorem puzzle739_rules :
    let s := fun (m n : List Monster) => State.setup
      { monsters := m, deck := [skullServant, haniwa] } { monsters := n, spellTraps := [umi.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave,
        t.opp.deck, t.me.deck].map fun l => l.map (·.name));
    let x := fun (c : Card) => { c.toMonster with xyzMats := [(hyo, false), (petitDragon, false)] };
    let i := Action.ignite 0 [1] none; let u := Action.quick 0 none [0]; let p := [Action.pass, .pass];
    let k := cannonSoldier.toMonster; let r := axeRaider.toMonster; let n := [x number104Masquerade];
    let f := [x photonStrikeBounzer]; let d := allyOfJusticeCoreDestroyer.toMonster;
    let b := [Action.toBattle] ++ p ++ [.attack 0 (some 0)] ++ p ++ [.trigger 0 none];
    [see (s [k, r] f) ([i, u] ++ p), see (s [k, r, k] f) ([i, u] ++ p ++ [.ignite 1 [0] none, u]),
      see (s [exiledForce.toMonster] f) ([.ignite 0 [0] (some (.monster .opp 0)), u] ++ p), see (s [d] f) (b ++ [u]),
      see (s [d] n) (b ++ [u] ++ p), see (s [k, r] n) [i, u]] =
    [some ([7000, 8000], [["加农炮兵"], ["光子飞奔保镖"], ["巨斧袭击者"], ["冰"], [], ["白骨", "埴轮"]]), none, some ([7000, 8000],
      [[], ["光子飞奔保镖"], ["流氓佣兵部队"], ["冰"], [], ["白骨", "埴轮"]]), none, some ([7200, 8000], [["正义盟军 核灭虫"],
      ["No.104 假面魔蹈士 闪光"], [], ["冰"], [], ["白骨", "埴轮"]]), none] := by decide +kernel

/-- No.74 魔力小丑-失剑：以它为对象的效果的发动无效并破坏，那之后可以选场上 1 张卡破坏（可以不选）；流氓佣兵部队已经解放了，没有破坏，所以不能选；没有以它为对象的效果不行。
No.104 假面魔蹈士 闪光的起动效果：对方卡组最上面的卡送去墓地 -/
theorem puzzle739_blades_rules :
    let s := fun (h : List Card) (m n : List Monster) => State.setup
      { hand := h, monsters := m, spellTraps := [umi.toSet] } { monsters := n, deck := [skullServant] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.spellTraps.map (·.card), t.me.grave,
        t.opp.grave].map fun l => l.map (·.name);
    let x := fun (c : Card) => { c.toMonster with xyzMats := [(hyo, false), (petitDragon, false)] };
    let u := fun j => Action.quick 0 none [j]; let p := [Action.pass, .pass]; let n := [x number74MasterOfBlades];
    let r := axeRaider.toMonster; let k := cannonSoldier.toMonster; let a := Action.activate 0 (some (.monster .opp 0));
    let b := fun w => Action.choose (some w); let e := exiledForce.toMonster;
    [see (s [shrink] [r] n) ([a, u 0] ++ p ++ [b (.monster .mine 0)]),
      see (s [shrink] [r] n) ([a, u 1] ++ p ++ [b (.spellTrap .mine 0)]),
      see (s [shrink] [r] n) ([a, u 0] ++ p ++ [.choose none]),
      see (s [] [e, r] n) ([.ignite 0 [0] (some (.monster .opp 0)), u 0] ++ p),
      see (s [smashingGround] [r] n) [.activate 0 none, u 0], see (s [] [k, r] n) [.ignite 0 [1] none, u 0],
      see (s [] [x number104Masquerade] []) ([.ignite 0 [] none] ++ p)] =
    [some [[], ["No.74 魔力小丑-失剑"], ["海"], ["巨斧袭击者", "收缩"], ["冰"]], some [["巨斧袭击者"], ["No.74 魔力小丑-失剑"], [], ["海",
      "收缩"], ["小龙"]], some [["巨斧袭击者"], ["No.74 魔力小丑-失剑"], ["海"], ["收缩"], ["冰"]], some [["巨斧袭击者"],
      ["No.74 魔力小丑-失剑"], ["海"], ["流氓佣兵部队"], ["冰"]], none, none, some [["No.104 假面魔蹈士 闪光"], [], ["海"], [],
      ["白骨"]]] := by decide +kernel

/-- 正义使者：对方场上特殊召唤的怪兽的效果的发动无效，不破坏，1 回合 1 次；通常召唤的不行。封狼雷坊：特殊召唤的它解放，对方的怪兽的效果的发动无效并破坏，
送去墓地的话从手卡把 1 只雷族怪兽守备表示特殊召唤；不是特殊召唤的不行；各效果 1 回合 1 次 -/
theorem puzzle739_bringer_rules :
    let s := fun (m n : List Monster) (o : List Card) => State.setup
      { monsters := m } { hand := o, monsters := n };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.hand, t.me.grave, t.opp.grave].map fun l =>
        l.map (·.name);
    let i := Action.ignite 0 [1] none; let p := [Action.pass, .pass]; let u := Action.quick 0 none [];
    let v := Action.quick 0 none [0]; let k := cannonSoldier.toMonster; let y := special k;
    let r := axeRaider.toMonster; let j := justiceBringer.toMonster; let w := thunderclapMonk.toMonster;
    let z := special w; let o := [mysticalElf, wattkid, thunderKid];
    [see (s [y, r] [j] []) ([i, u] ++ p), see (s [k, r] [j] []) [i, u],
      see (s [y, r, y] [j] []) ([i, u] ++ p ++ [i, u]),
      see (s [k, r] [z] o) ([i, v] ++ p ++ [.trigger 0 none] ++ p ++ [.choose (some (.hand 1 false))]),
      see (s [k, r] [z] o) ([i, v] ++ p ++ [.trigger 0 none] ++ p ++ [.choose (some (.hand 1 true))]),
      see (s [k, r] [z] o) ([i, v] ++ p ++ [.trigger 0 none] ++ p ++ [.choose (some (.hand 0 true))]),
      see (s [k, r] [z] o) ([i, v] ++ p ++ [.pass]), see (s [k, r] [w] o) [i, v],
      see (s [k, r, k] [z, z] o) ([i, v] ++ p ++ [.pass] ++ p ++ [i, v])] =
    [some [["加农炮兵"], ["正义使者"], [], ["巨斧袭击者"], []], none, none, none, some [[], ["电气小子"], ["圣精灵", "雷电小子"],
      ["巨斧袭击者", "加农炮兵"], ["封狼雷坊"]], none, some [[], [], ["圣精灵", "电气小子", "雷电小子"], ["巨斧袭击者", "加农炮兵"], ["封狼雷坊"]],
      none, none] := by decide +kernel

/-! ## 残局 740：月光红狐

自己场上有月光苍猫（攻 1600）和月光黄鼬（攻 800），手卡有愚蠢的埋葬，卡组有月光红狐（被效果送去墓地的话，对方场上 1 只怪兽的攻击力直到回合结束时变成 0；自己场上的「月光」怪兽成为效果的对象时，把墓地的这张卡除外，那个发动无效，
双方回复 1000 基本分）和埴轮；对手场上有青眼白龙（攻 3000）和里侧表示的强制脱出装置，基本分 1400。

强制脱出装置对着月光苍猫的话，用月光红狐无效，对手也回复 1000：1600 + 800 - 1000。对着月光黄鼬的话不用无效，1600 就够了。 -/

def puzzle740 (lp : Nat) : State :=
  State.setup
    { hand := [foolishBurial], monsters := [lunalightBlueCat.toMonster, lunalightYellowMarten.toMonster],
      deck := [lunalightCrimsonFox, haniwa] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] }

theorem puzzle740_line :
    (puzzle740 1400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .activateSet 0 (some (.monster .mine 0)), .activateGrave 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle740_wins : (puzzle740 1400).Wins := by win_search

theorem puzzle740_lp1401 : ¬ (puzzle740 1401).Wins := by no_win_search

/-- 墓地的武神器-边津、月光红狐、超重武者 影法师-C 除外：以自己场上的「武神」「月光」「超重武者」怪兽为对象的收缩、流氓佣兵部队的效果无效；别的怪兽、没有对象的效果（地碎、雷击）不行；
月光红狐的话双方回复 1000 基本分 -/
theorem puzzle740_rules :
    let s := fun (h m n g : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster) } { monsters := n.map (·.toMonster), grave := g };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], t.atksOf .opp, [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave,
        t.opp.grave, t.opp.banished].map fun l => l.map (·.name));
    let u := Action.activateGrave 0 none []; let p := [Action.pass, .pass]; let b := some (Target.monster .opp 0);
    let a := Action.activate 0 b; let t := [bujingiTurtle]; let x := [lunalightCrimsonFox];
    let f := [superheavySamuraiFlutist]; let y := [bujinYamato]; let l := [lunalightBlueCat];
    let w := [superheavySamuraiBigWaraji]; let e := [exiledForce]; let i := Action.ignite 0 [0] b;
    [see (s [shrink] [] y t) ([a, u] ++ p), see (s [shrink] [] [hyo] t) [a, u], see (s [] e y t) ([i, u] ++ p),
      see (s [smashingGround] [] y t) [.activate 0 none, u],
      see (s [shrink] [] l x) ([a, u] ++ p), see (s [] e l x) ([i, u] ++ p),
      see (s [shrink] [] y x) [a, u],
      see (s [shrink] [] w f) ([a, u] ++ p), see (s [] e w f) ([i, u] ++ p),
      see (s [raigeki] [] w f) [.activate 0 none, u]] =
    [some ([8000, 8000], [1800], [[], ["武神-倭"], ["收缩"], [], ["武神器-边津"]]), none, some ([8000, 8000], [1800], [[],
      ["武神-倭"], ["流氓佣兵部队"], [], ["武神器-边津"]]), none, some ([9000, 9000], [1600], [[], ["月光苍猫"], ["收缩"], [],
      ["月光红狐"]]), some ([9000, 9000], [1600], [[], ["月光苍猫"], ["流氓佣兵部队"], [], ["月光红狐"]]), none, some ([8000,
      8000], [800], [[], ["超重武者 大草鞋-G"], ["收缩"], [], ["超重武者 影法师-C"]]), some ([8000, 8000], [800], [[],
      ["超重武者 大草鞋-G"], ["流氓佣兵部队"], [], ["超重武者 影法师-C"]]), none] := by decide +kernel

/-- 月光红狐被效果送去墓地（给死者的供物）的话，对方 1 只怪兽的攻击力变成 0；作为代价解放的不行。超重武者 影法师-C：解放自己，从手卡特殊召唤 1 只「超重武者」怪兽 -/
theorem puzzle740_fox_rules :
    let s := fun (h m g n : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g } { monsters := n.map (·.toMonster) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.atksOf .opp, [t.me.monsters.map (·.toCard), t.me.hand, t.me.grave, t.me.banished].map fun l => l.map (·.name));
    let a := Action.activate 0 (some (.monster .mine 0)); let p := [Action.pass, .pass];
    let b := some (Target.monster .opp 0); let x := lunalightCrimsonFox; let f := superheavySamuraiFlutist;
    [see (s [offeringsToTheDoomed, shrink] [x] [] [axeRaider]) ([a] ++ p ++ [.trigger 0 b] ++ p),
      see (s [] [cannonSoldier, x] [] [axeRaider]) ([.ignite 0 [1] none] ++ p ++ [.trigger 0 b]),
      see (s [superheavySamuraiScales, hyo] [f] [] []) ([.ignite 0 [0] none] ++ p ++ [.choose (some (.hand 0 true))]),
      see (s [superheavySamuraiScales, hyo] [f] [] []) ([.ignite 0 [0] none] ++ p ++ [.choose (some (.hand 1 true))]),
      see (s [hyo] [f] [] []) [.ignite 0 [0] none]] =
    [some ([0], [[], ["收缩"], ["月光红狐", "给死者的供物"], []]), none, some ([], [["超重武者 天秤B-N"], ["冰"], ["超重武者 影法师-C"],
      []]), none, none] := by decide +kernel

/-! ## 残局 741：奇迹融合

自己手卡有奇迹融合（自己的场上·墓地的怪兽作为融合素材除外，把 1 只「元素英雄」融合怪兽融合召唤），场上有电光侠（攻 1600），墓地有火焰翼侠、电光侠和羽翼侠，
额外卡组有闪光火焰翼侠（攻 2500，自己墓地每有 1 张「元素英雄」卡上升 300；战斗破坏怪兽的话给与那只怪兽的攻击力的伤害）和大龙卷侠；对手场上有冰霜腕龙（攻 2600），基本分 4400。

素材都从墓地除外，场上的电光侠留着攻击；羽翼侠留在墓地，闪光火焰翼侠有 2800：200 + 2600 + 1600。 -/

def puzzle741 (lp : Nat) : State :=
  State.setup
    { hand := [miracleFusion], monsters := [elementalHEROSparkman.toMonster],
      grave := [{ elementalHEROFlameWingman with proper := true }, elementalHEROSparkman, elementalHEROAvian],
      extra := [elementalHEROShiningFlareWingman, elementalHEROGreatTornado] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle741_line :
    (puzzle741 4400).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main [1, 7])), .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle741_wins : (puzzle741 4400).Wins := by win_search

theorem puzzle741_lp4401 : ¬ (puzzle741 4401).Wins := by no_win_search

/-- 奇迹融合：素材两张都从墓地除外，一张从场上一张从墓地，场上的里侧表示的怪兽也可以；手卡的怪兽、对方墓地的怪兽不行；只能融合召唤「元素英雄」怪兽；
正好是融合怪兽卡写的那几只素材，不能多。结果是（自己的手卡、怪兽、墓地、除外的卡、额外卡组和对方的墓地） -/
theorem puzzle741_rules :
    let s := fun (h : List Card) (m : List Monster) (g x : List Card) => State.setup
      { hand := h, monsters := m, grave := g, extra := x, deck := [haniwa, petitDragon] }
      { grave := [elementalHEROAvian], monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished, t.me.extra, t.opp.grave].map fun l =>
        l.map (·.name);
    let f := fun (e : Nat) hs fs xs => Action.choose (some (.fusion e hs fs false .main xs));
    let x := [elementalHEROGreatTornado, elementalHERONovaMaster, gemKnightZirconia];
    let a := [Action.activate 0 none, .pass, .pass];
    let k := elementalHEROSparkman; let w := elementalHEROAvian; let b := elementalHEROBurstinatrix;
    [see (s [miracleFusion] [] [k, w] x) (a ++ [f 0 [] [] [1, 7]]),
      see (s [miracleFusion] [k.toMonster] [w] x) (a ++ [f 0 [] [0] [1]]),
      see (s [miracleFusion] [k.toMonster .faceDown] [b] x) (a ++ [f 1 [] [0] [1]]),
      see (s [miracleFusion, k] [] [w, b] x) (a ++ [f 0 [0] [] [1]]),
      see (s [miracleFusion] [k.toMonster] [b] x) (a ++ [f 0 [] [0] [2]]),
      see (s [miracleFusion] [] [gemKnightGarnet, alphaTheMagnetWarrior] x) a,
      see (s [miracleFusion] [] [k, w, b] x) (a ++ [f 0 [] [] [1, 7, 13]]),
      see (s [miracleFusion] [] [k, w, b] x) (a ++ [f 1 [] [] [1, 13]]),
      see (s [miracleFusion, w] [k.toMonster] [] x) a] =
    [some [[], ["元素英雄 大龙卷侠"], ["奇迹融合"], ["元素英雄 电光侠", "元素英雄 羽翼侠"], ["元素英雄 新星主", "宝石骑士·仿钻"], ["元素英雄 羽翼侠"]],
      some [[], ["元素英雄 大龙卷侠"], ["奇迹融合"], ["元素英雄 羽翼侠", "元素英雄 电光侠"], ["元素英雄 新星主", "宝石骑士·仿钻"], ["元素英雄 羽翼侠"]],
      some [[], ["元素英雄 新星主"], ["奇迹融合"], ["元素英雄 爆热女郎", "元素英雄 电光侠"], ["元素英雄 大龙卷侠", "宝石骑士·仿钻"], ["元素英雄 羽翼侠"]],
      none, none, none, none, some [[], ["元素英雄 新星主"], ["元素英雄 羽翼侠", "奇迹融合"], ["元素英雄 电光侠", "元素英雄 爆热女郎"],
      ["元素英雄 大龙卷侠", "宝石骑士·仿钻"], ["元素英雄 羽翼侠"]], none] := by decide +kernel

/-- 平行世界融合：除外的「元素英雄」怪兽回到卡组；墓地的怪兽不行；发动的回合不能用别的效果特殊召唤，先特殊召唤过也不能发动，通常召唤不受影响 -/
theorem puzzle741_parallel_rules :
    let s := fun (h b g x : List Card) => State.setup
      { hand := h, grave := g, banished := b, extra := x, deck := [haniwa, petitDragon] }
      { banished := [elementalHEROAvian], monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished, t.me.deck, t.me.extra].map fun l =>
        l.map (·.name);
    let f := fun (e : Nat) xs => Action.choose (some (.fusion e [] [] false .main xs));
    let x := [elementalHEROGreatTornado, elementalHERONovaMaster];
    let a := [Action.activate 0 none, .pass, .pass];
    let k := elementalHEROSparkman; let w := elementalHEROAvian; let b := elementalHEROBurstinatrix;
    let c := some (Target.grave .mine 0); let u := [Action.trigger 0 none, .pass, .pass];
    [see (s [parallelWorldFusion] [k, w, b] [] x) (a ++ [f 0 [3, 9]]),
      see (s [parallelWorldFusion] [k, w, b] [] x) (a ++ [f 1 [3, 15]]),
      see (s [parallelWorldFusion] [k] [w] x) a,
      see (s [parallelWorldFusion, monsterReborn] [k, w] [axeRaider] x)
        (a ++ [f 0 [3, 9]] ++ u ++ [.activate 0 c]),
      see (s [monsterReborn, parallelWorldFusion] [k, w] [axeRaider] x) [.activate 0 c, .pass, .pass, .activate 0 none],
      see (s [monsterReborn, parallelWorldFusion] [k, w] [axeRaider] x) [.activate 0 c, .pass, .pass],
      see (s [parallelWorldFusion, geminiElf] [k, w] [] x) (a ++ [f 0 [3, 9]] ++ u ++ [.summon 0 [], .pass, .pass])] =
    [some [[], ["元素英雄 大龙卷侠"], ["平行世界融合"], ["元素英雄 爆热女郎"], ["埴轮", "小龙", "元素英雄 羽翼侠", "元素英雄 电光侠"], ["元素英雄 新星主"]],
      some [[], ["元素英雄 新星主"], ["平行世界融合"], ["元素英雄 羽翼侠"], ["埴轮", "小龙", "元素英雄 爆热女郎", "元素英雄 电光侠"], ["元素英雄 大龙卷侠"]],
      none, none, none, some [["平行世界融合"], ["巨斧袭击者"], ["死者苏生"], ["元素英雄 电光侠", "元素英雄 羽翼侠"], ["埴轮", "小龙"],
      ["元素英雄 大龙卷侠", "元素英雄 新星主"]], some [[], ["元素英雄 大龙卷侠", "双生精灵"], ["平行世界融合"], [], ["埴轮", "小龙", "元素英雄 羽翼侠",
      "元素英雄 电光侠"], ["元素英雄 新星主"]]] := by decide +kernel

/-! ## 残局 742：龙之镜

自己手卡有愚蠢的埋葬（从卡组把 1 只怪兽送去墓地）和龙之镜（从自己的场上·墓地把龙族融合怪兽卡决定的融合素材怪兽除外，把那只融合怪兽融合召唤），场上有双生精灵（攻 1900），墓地有真红眼黑龙和 2 只青眼白龙，
卡组有恶魔召唤和青眼白龙，额外卡组有暗黑魔龙（攻 3200）和青眼究极龙（攻 4500）；对手场上没有卡，基本分 6400。

把第 3 只青眼白龙送去墓地，融合召唤青眼究极龙：4500 + 1900。 -/

def puzzle742 (lp : Nat) : State :=
  State.setup
    { hand := [foolishBurial, dragonsMirror], monsters := [geminiElf.toMonster],
      grave := [redEyesBlackDragon, blueEyesWhiteDragon, blueEyesWhiteDragon],
      deck := [summonedSkull, blueEyesWhiteDragon], extra := [blackSkullDragon, blueEyesUltimateDragon] }
    { lp }

theorem puzzle742_line :
    (puzzle742 6400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)), .activate 0 none,
      .pass, .pass, .choose (some (.fusion 1 [] [] false .main [7, 13, 19])), .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle742_wins : (puzzle742 6400).Wins := by win_search

theorem puzzle742_lp6401 : ¬ (puzzle742 6401).Wins := by no_win_search

/-- 龙之镜、圆融魔术、超载融合从场上·墓地把素材除外，除外的怪兽不能作素材；它们分别只能融合召唤龙族、魔法师族、机械族·暗属性的怪兽；龙之镜没有「1 回合只能发动 1 张」 -/
theorem puzzle742_rules :
    let s := fun (h : List Card) (m g b x : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, banished := b, extra := x, deck := [haniwa] }
      { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished, t.me.deck].map fun l => l.map (·.name);
    let f := fun fs xs => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] fs false .main xs))];
    let k := summonedSkull; let r := redEyesBlackDragon; let d := [blackSkullDragon];
    [see (s [dragonsMirror] [r] [k] [] d) (f [0] [1]), see (s [dragonsMirror] [] [k, r] [] d) (f [] [1, 7]),
      see (s [dragonsMirror] [r] [] [k] d) (f [0] [3]),
      see (s [dragonsMirror] [] [mysticalElf, curtainOfTheDarkOnes] [] [kamionwizard]) [.activate 0 none],
      see (s [magicalizedFusion] [] [mysticalElf, curtainOfTheDarkOnes] [] [kamionwizard]) (f [] [1, 7]),
      see (s [magicalizedFusion] [mysticalElf] [curtainOfTheDarkOnes] [] [kamionwizard]) (f [0] [1]),
      see (s [magicalizedFusion] [] [k, r] [] d) [.activate 0 none],
      see (s [overloadFusion] [cannonSoldier] [gigaTechWolf] [] [labyrinthTank]) (f [0] [1]),
      see (s [overloadFusion] [cyberDragon] [cyberDragon] [] [cyberTwinDragon]) [.activate 0 none],
      see (s [dragonsMirror, dragonsMirror] [] [k, r, k, r] [] (d ++ d)) (f [] [1, 7] ++ f [] [1, 7])] =
    [some [[], ["暗黑魔龙"], ["龙之镜"], ["恶魔召唤", "真红眼黑龙"], ["埴轮"]], some [[], ["暗黑魔龙"], ["龙之镜"], ["恶魔召唤",
      "真红眼黑龙"], ["埴轮"]], none, none, some [[], ["混沌男巫"], ["圆融魔术"], ["圣精灵", "黑魔族的幕帘"], ["埴轮"]], some [[],
      ["混沌男巫"], ["圆融魔术"], ["黑魔族的幕帘", "圣精灵"], ["埴轮"]], none, some [[], ["迷宫的魔战车"], ["超载融合"], ["高科技狼",
      "加农炮兵"], ["埴轮"]], none, some [[], ["暗黑魔龙", "暗黑魔龙"], ["龙之镜", "龙之镜"], ["恶魔召唤", "真红眼黑龙", "恶魔召唤",
      "真红眼黑龙"], ["埴轮"]]] := by decide +kernel

/-- 雷龙融合、原石融合的素材从场上·墓地·除外状态回到卡组，手卡的怪兽不行；原石融合只能融合召唤龙族怪兽，素材里要有通常怪兽（加农炮兵和长枪龙都是效果怪兽，不行）；
雷龙融合送去墓地的回合不能用墓地的效果，之后把它除外，从卡组检索 1 只雷族怪兽；两个效果分开算次数；原石融合在墓地的效果要有 5 星以上的「原石」怪兽 -/
theorem puzzle742_deck_rules :
    let s := fun (h : List Card) (m g b x : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, banished := b, extra := x,
        deck := [haniwa, wattkid, thunderKid] } { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished, t.me.deck].map fun l => l.map (·.name);
    let f := fun fs xs => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] fs false .main xs))];
    let t := thunderDragonFusion; let g := gemKnightGarnet; let w := megaThunderball; let p := [gemKnightPrismaura];
    let k := summonedSkull; let r := redEyesBlackDragon; let d := [blackSkullDragon];
    let e := Action.activateGrave 0 none; let c := fun i => [Action.pass, .pass, .choose (some (.deck i false))];
    [see (s [t] [g] [w] [] p) (f [0] [1]), see (s [t] [] [g] [w] p) (f [] [1, 3]),
      see (s [t, w] [g] [] [] p) [.activate 0 none],
      see (s [t] [g] [w] [] p) (f [0] [1] ++ [e]), see (s [] [] [t] [] []) (e :: c 1),
      see (s [] [] [t] [] []) (e :: c 2),
      see (s [t] [g] [w, t] [] p) (f [0] [1] ++ [e] ++ c 1),
      see (s [primiteFusion] [r] [k] [] d) (f [0] [1]), see (s [primiteFusion] [] [r] [k] d) (f [] [1, 3]),
      see (s [primiteFusion] [cannonSoldier] [spearDragon] [] [panzerDragon]) [.activate 0 none],
      see (s [primiteFusion] [r] [k] [] d) (f [0] [1] ++ [e])] =
    [some [[], ["宝石骑士·光棱晶"], ["雷龙融合"], [], ["埴轮", "电气小子", "雷电小子", "宝石骑士·红榴", "大雷电球"]], some [[], ["宝石骑士·光棱晶"],
      ["雷龙融合"], [], ["埴轮", "电气小子", "雷电小子", "宝石骑士·红榴", "大雷电球"]], none, none, some [["电气小子"], [], [], ["雷龙融合"],
      ["埴轮", "雷电小子"]], some [["雷电小子"], [], [], ["雷龙融合"], ["埴轮", "电气小子"]], some [["电气小子"], ["宝石骑士·光棱晶"],
      ["雷龙融合"], ["雷龙融合"], ["埴轮", "雷电小子", "宝石骑士·红榴", "大雷电球"]], some [[], ["暗黑魔龙"], ["原石融合"], [], ["埴轮", "电气小子",
      "雷电小子", "真红眼黑龙", "恶魔召唤"]], some [[], ["暗黑魔龙"], ["原石融合"], [], ["埴轮", "电气小子", "雷电小子", "真红眼黑龙", "恶魔召唤"]],
      none, none] := by decide +kernel

/-- 转临的守护龙：素材全部是连接怪兽才行；1 回合只能发动 1 张。这里用两只宝石骑士·幽晶原核（岩石族的「宝石骑士」怪兽）融合召唤宝石骑士·仿钻 -/
theorem puzzle742_link_rules :
    let s := fun (h : List Card) (m : List Monster) (g x : List Card) => State.setup
      { hand := h, monsters := m, grave := g.map ({ · with proper := true }), extra := x }
      { monsters := [axeRaider.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let f := fun fs xs => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] fs false .main xs))];
    let q := gemKnightPhantomQuartz; let z := [gemKnightZirconia]; let g := guardragonReincarnation;
    [see (s [g] [q.toMonster] [q] z) (f [0] [1]), see (s [g] [] [q, q] z) (f [] [1, 7]),
      see (s [g] [q.toMonster] [alphaTheMagnetWarrior] z) [.activate 0 none],
      see (s [g] [q.toMonster, alphaTheMagnetWarrior.toMonster] [q] z) (f [1] [1]),
      see (s [g] [gaiaSaberTheLightningShadow.toMonster] [hibernationDragon] [panzerDragon]) [.activate 0 none],
      see (s [g, g] [] [q, q, q, q] (z ++ z)) (f [] [1, 7] ++ [.activate 0 none])] =
    [some [[], ["宝石骑士·仿钻"], ["转临的守护龙"], ["宝石骑士·幽晶原核", "宝石骑士·幽晶原核"]], some [[], ["宝石骑士·仿钻"], ["转临的守护龙"],
      ["宝石骑士·幽晶原核", "宝石骑士·幽晶原核"]], none, none, none, none] := by decide +kernel

/-- 幽合-幽鬼融合：素材是自己场上的不死族怪兽；自己基本分比对方少的场合，手卡·卡组·墓地的不死族怪兽可以有最多 1 只除外作为素材，两只都这样不行 -/
theorem puzzle742_ghost_rules :
    let s := fun (n : Nat) (h m g d : List Card) => State.setup
      { lp := n, hand := h, monsters := m.map (·.toMonster), grave := g, extra := [greatMammothOfGoldfine],
        deck := d } { lp := 3000, monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished, t.me.deck].map fun l => l.map (·.name);
    let f := fun hs fs xs => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 hs fs false .main xs))];
    let k := theSnakeHair; let z := dragonZombie; let g := ghostFusion;
    [see (s 2000 [g] [k] [z] []) (f [] [0] [1]), see (s 2000 [g] [k] [] [z]) (f [] [0] [4]),
      see (s 2000 [g, z] [k] [] []) (f [0] [0] []), see (s 3000 [g, z] [k] [z] [z]) [.activate 0 none],
      see (s 3000 [g] [k, z] [] []) (f [] [0, 1] []), see (s 2000 [g, z] [] [k] []) [.activate 0 none]] =
    [some [[], ["金色的魔象"], ["美杜莎的亡灵", "幽合-幽鬼融合"], ["龙僵尸"], []], some [[], ["金色的魔象"], ["美杜莎的亡灵", "幽合-幽鬼融合"],
      ["龙僵尸"], []], some [[], ["金色的魔象"], ["美杜莎的亡灵", "幽合-幽鬼融合"], ["龙僵尸"], []], none, some [[], ["金色的魔象"],
      ["美杜莎的亡灵", "龙僵尸", "幽合-幽鬼融合"], [], []], none] := by decide +kernel

/-- 武器洞：把卡组最上面的卡送去墓地，再从卡组或墓地把 1 张装备魔法卡加入手卡（刚送去墓地的也行）；发动的回合不能通常召唤，召唤过也不能发动；没有装备魔法卡、卡组没有卡都不能发动 -/
theorem puzzle742_armory_rules :
    let s := fun (h g d : List Card) => State.setup { hand := h, grave := g, deck := d }
      { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let c := hiddenArmory; let e := unitedWeStand; let m := blackPendant;
    let u := [Action.activate 0 none, .pass, .pass];
    [see (s [c, hyo] [] [haniwa, axeRaider, e]) (u ++ [.choose (some (.deck 1 false))]),
      see (s [c, hyo] [m] [haniwa, axeRaider]) (u ++ [.choose (some (.gy 0 false))]),
      see (s [c, hyo] [] [e, haniwa]) (u ++ [.choose (some (.gy 0 false))]),
      see (s [c, hyo] [m] [haniwa, axeRaider]) (u ++ [.choose (some (.gy 0 false)), .summon 0 []]),
      see (s [c, hyo] [m] [haniwa, axeRaider]) [.summon 1 [], .pass, .pass, .activate 0 none],
      see (s [c] [] [haniwa, ookazi]) [.activate 0 none], see (s [c] [m] []) [.activate 0 none]] =
    [some [["冰", "团结之力"], [], ["巨斧袭击者"], ["埴轮", "武器洞"]], some [["冰", "黑项链"], [], ["巨斧袭击者"], ["埴轮", "武器洞"]],
      some [["冰", "团结之力"], [], ["埴轮"], ["武器洞"]], none, none, none, none] := by decide +kernel

/-! ## 残局 743：超融合

自己手卡有超融合（丢弃 1 张手卡才能发动；不能对应这张卡的发动让效果发动；自己·对方场上的怪兽作为融合素材）和埴轮，
场上有电光侠（攻 1600）和巨斧袭击者（攻 1700），额外卡组有幽冥女郎（攻 2500，自己墓地每有 1 只「元素英雄」怪兽上升 100）；
对手场上有黑魔术师（攻 2500）和里侧表示的魔法干扰阵，手卡有幸福恋人，基本分 4300。

电光侠和对手的黑魔术师作素材，对手的魔法干扰阵不能连锁：2600 + 1700。 -/

def puzzle743 (lp : Nat) : State :=
  State.setup
    { hand := [superPolymerization, haniwa],
      monsters := [elementalHEROSparkman.toMonster, axeRaider.toMonster], extra := [elementalHEROEscuridao] }
    { lp, hand := [happyLover], monsters := [darkMagician.toMonster], spellTraps := [magicJammer.toSet] }

theorem puzzle743_line :
    (puzzle743 4300).isLethal [.activate 0 none [0], .pass, .pass,
      .choose (some (.fusion 0 [] [0] false .main [0])), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle743_wins : (puzzle743 4300).Wins := by win_search

theorem puzzle743_lp4301 : ¬ (puzzle743 4301).Wins := by no_win_search

/-- 超融合：对方场上的表侧表示的怪兽也能作素材，全部用对方的也行，里侧表示的不行；对方的素材送去对方的墓地；手卡的怪兽不能作素材；没有别的手卡不能发动；
对方不能连锁魔法干扰阵、神之宣告，它们能连锁普通的融合。结果是（自己的手卡、怪兽、对方的怪兽、自己的墓地、对方的墓地） -/
theorem puzzle743_rules :
    let s := fun (h : List Card) (m n : List Monster) (x : List Card) => State.setup
      { hand := h, monsters := m, extra := x }
      { hand := [hyo], monsters := n, spellTraps := [magicJammer.toSet, solemnJudgment.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map fun l =>
        l.map (·.name);
    let f := fun (e : Nat) hs fs xs => Action.choose (some (.fusion e hs fs false .main xs));
    let x := [elementalHEROEscuridao, gemKnightZirconia]; let c := superPolymerization;
    let k := elementalHEROSparkman.toMonster; let d := darkMagician.toMonster; let g := gemKnightGarnet.toMonster;
    let r := alphaTheMagnetWarrior.toMonster; let a := [Action.activate 0 none [0]]; let p := [Action.pass, .pass];
    [see (s [c, haniwa] [k] [d] x) (a ++ p ++ [f 0 [] [0] [0]]),
      see (s [c, haniwa] [] [k, d] x) (a ++ p ++ [f 0 [] [] [0, 6]]),
      see (s [c, haniwa] [k, g] [r, axeRaider.toMonster] x) (a ++ p ++ [f 1 [] [1] [0]]),
      see (s [c, haniwa] [k, g] [r, axeRaider.toMonster] x) (a ++ p ++ [f 1 [] [1] [6]]),
      see (s [c, haniwa] [k] [{ d with pos := .faceDown }] x) a, see (s [c, elementalHEROSparkman] [d] [] x) a,
      see (s [c] [k] [d] x) [.activate 0 none],
      see (s [c, haniwa] [k] [d] x) (a ++ [.activateSet 0 none [0]]),
      see (s [c, haniwa] [k] [d] x) (a ++ [.activateSet 1 none]),
      see (s [polymerization, haniwa] [k, opticlops.toMonster] [] x) [.activate 0 none, .activateSet 0 none [0]]] =
    [some [[], ["元素英雄 幽冥女郎"], [], ["埴轮", "元素英雄 电光侠", "超融合"], ["黑魔术师"]], some [[], ["元素英雄 幽冥女郎"], [], ["埴轮",
      "超融合"], ["元素英雄 电光侠", "黑魔术师"]], some [[], ["元素英雄 电光侠", "宝石骑士·仿钻"], ["巨斧袭击者"], ["埴轮", "宝石骑士·红榴",
      "超融合"], ["磁石战士α"]], none, none, none, none, none, none, some [["埴轮"], ["元素英雄 电光侠", "红色独眼巨人"], [], [],
      ["冰"]]] := by decide +kernel

/-- 捕食霸种融合：场上（哪一边都行）有「捕食植物」怪兽才能发动；素材里要有自己场上的 2 只以上的暗属性怪兽；里侧表示的「捕食植物」怪兽不算；1 回合只能发动 1 张。
ygopro 的脚本没有检查那 2 只是暗属性，这里按卡文写 -/
theorem puzzle743_plant_rules :
    let s := fun (h : List Card) (m n : List Monster) (x : List Card) => State.setup
      { hand := h, monsters := m, extra := x } { monsters := n };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.opp.grave].map fun l =>
        l.map (·.name);
    let f := fun (e : Nat) fs xs =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.fusion e [] fs false .main xs))];
    let x := [elementalHEROEscuridao]; let c := predaprimeFusion;
    let k := elementalHEROShadowMist.toMonster;
    let q := predaplantCordyceps.toMonster; let d := opticlops.toMonster;
    [see (s [c] [k, q] [] x) (f 0 [0, 1] []), see (s [c] [k, d] [q] x) (f 0 [0, 1] []),
      see (s [c] [k, d] [] x) [.activate 0 none],
      see (s [c] [k, q] [d] x) (f 0 [0] [0]), see (s [c] [k, { q with pos := .faceDown }] [] x) [.activate 0 none],
      see (s [c, c] [k, d, k, q] [] (x ++ x)) (f 0 [0, 1] [] ++ [.activate 0 none])] =
    [some [[], ["元素英雄 幽冥女郎"], [], ["元素英雄 影雾女郎", "捕食植物 冬虫夏草", "捕食霸种融合"], []], some [[], ["元素英雄 幽冥女郎"],
      ["捕食植物 冬虫夏草"], ["元素英雄 影雾女郎", "红色独眼巨人", "捕食霸种融合"], []], none, none, none, none] := by decide +kernel

/-- 佚乐之堕天使：手卡·场上·墓地的怪兽作为素材除外，只能融合召唤天使族·暗属性的怪兽，攻击力上升 1000；对方场上的怪兽只有融合召唤「堕天使」怪兽的时候才能作素材，这里融合召唤的是无之毕竟，都不行。
结果是（自己的怪兽的攻击力，自己的手卡、怪兽、对方的怪兽、自己的墓地、自己的除外的卡、对方的除外的卡） -/
theorem puzzle743_darklord_rules :
    let s := fun (h g : List Card) (m n : List Monster) => State.setup
      { hand := h, monsters := m, grave := g, extra := [allvainTheEssenceOfVanity] } { monsters := n };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.atksOf .mine, [t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave,
        t.me.banished, t.opp.banished].map fun l => l.map (·.name));
    let f := fun hs fs xs =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 hs fs false .main xs))];
    let c := darklordDance; let a := axeRaider; let g := geminiElf;
    [see (s [c, a] [] [g.toMonster] []) (f [0] [0] []), see (s [c] [a, g] [] []) (f [] [] [1, 7]),
      see (s [c, a] [g] [] [darklordDjehuty.toMonster]) (f [0] [] [1]),
      see (s [c, a] [] [] [g.toMonster]) [.activate 0 none],
      see (s [c, a] [] [] [darklordDjehuty.toMonster]) [.activate 0 none],
      see (s [polymerization, a] [] [g.toMonster] []) (f [0] [0] [])] =
    [some ([1000], [[], ["无之毕竟"], [], ["佚乐之堕天使"], ["巨斧袭击者", "双生精灵"], []]), some ([1000], [[], ["无之毕竟"], [],
      ["佚乐之堕天使"], ["巨斧袭击者", "双生精灵"], []]), some ([1000], [[], ["无之毕竟"], ["堕天使 杰胡提"], ["佚乐之堕天使"], ["巨斧袭击者",
      "双生精灵"], []]), none, none, some ([0], [[], ["无之毕竟"], [], ["巨斧袭击者", "双生精灵", "融合"], [], []])] := by decide +kernel

/-- 破坏剑士融合、炽焰融合的素材也可以是对方场上的怪兽，但是只能融合召唤以「破坏之剑士」为素材的怪兽、「转生炎兽」怪兽，别的融合怪兽不行（能融合召唤的怪兽都还没有导入）；
破坏剑士融合在墓地的话，把 1 张手卡送去墓地就能加入手卡，1 回合 1 次 -/
theorem puzzle743_buster_rules :
    let s := fun (h g : List Card) (m n : List Monster) => State.setup
      { hand := h, monsters := m, grave := g, extra := [elementalHEROEscuridao] } { monsters := n };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let c := destructionSwordsmanFusion; let k := elementalHEROSparkman.toMonster; let d := busterBlader.toMonster;
    let e := fun (i : Nat) j => [Action.activateGrave i none [j], .pass, .pass];
    [see (s [c] [] [k, opticlops.toMonster] [d]) [.activate 0 none],
      see (s [fusionOfFire] [] [k, opticlops.toMonster] [d]) [.activate 0 none],
      see (s [haniwa, hyo] [c] [] []) (e 0 1), see (s [haniwa] [c, axeRaider] [] []) (e 0 0),
      see (s [] [c] [] []) [.activateGrave 0 none [0]],
      see (s [haniwa, hyo] [c, c] [] []) (e 0 0 ++ [.activateGrave 0 none [0]])] =
    [none, none, some [["埴轮", "破坏剑士融合"], [], ["冰"]], some [["破坏剑士融合"], [], ["巨斧袭击者", "埴轮"]], none,
      none] := by decide +kernel

/-- 魔女术的创造、魔女术的怠工、魔女术混乱融合：检索、复活「魔女术」怪兽，用「魔女术」怪兽作素材融合（素材里没有它不行）；这个卡名的效果 1 回合只能用 1 次，发动被魔法干扰阵无效了也算用过，不能再发动第二张 -/
theorem puzzle743_craft_rules :
    let s := fun (h g d x : List Card) => State.setup { hand := h, grave := g, deck := d, extra := x }
      { monsters := [hyo.toMonster], spellTraps := [magicJammer.toSet], hand := [hyo] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let p := [Action.pass, .pass]; let u := Action.activate 0 none :: p; let w := witchcrafterHaine;
    let e := witchcrafterEdel;
    let f := fun hs => Action.choose (some (.fusion 0 hs [] false .main));
    let q := Action.choose (some (.deck 1 false));
    let c := witchcrafterCreation; let h := witchcrafterHoliday; let v := witchcrafterConfusionConfession;
    let k := elementalHEROSparkman; let b := elementalHEROClayman; let x := [elementalHEROEscuridao];
    [see (s [c] [] [haniwa, w, e] []) (u ++ [q]), see (s [c, c] [] [haniwa, w, e] []) (u ++ [q, .activate 0 none]),
      see (s [c, c] [] [haniwa, w, e] []) [.activate 0 none, .activateSet 0 none [0], .pass, .pass, .activate 0 none],
      see (s [h] [axeRaider, e] [] []) (.activate 0 (some (.grave .mine 1)) :: p),
      see (s [h] [axeRaider, e] [] []) [.activate 0 (some (.grave .mine 0))],
      see (s [v, k, w] [] [] x) (u ++ [f [0, 1]]), see (s [v, k, opticlops] [] [] x) [.activate 0 none],
      see (s [v, k, b, w] [] [] [elementalHEROThunderGiant]) [.activate 0 none]] =
    [some [["魔女术工匠·服装女巫"], [], ["埴轮", "魔女术工匠·宝石女巫"], ["魔女术的创造"]], none, none, some [[], ["魔女术工匠·宝石女巫"], [],
      ["巨斧袭击者", "魔女术的怠工"]], none, some [[], ["元素英雄 幽冥女郎"], [], ["元素英雄 电光侠", "魔女术工匠·服装女巫", "魔女术混乱融合"]], none,
      none] := by decide +kernel

/-! ## 残局 744：影依融合

自己手卡有影依融合（自己的手卡·场上的怪兽作为融合素材；对方场上有从额外卡组特殊召唤的怪兽的话，自己卡组的怪兽也可以），场上有巨斧袭击者（攻 1700），
卡组有昼夜的大火灾（800 伤害）、影依兽（被效果送去墓地的话抽 1 张）和神力女武神（光属性），
额外卡组有神影依·拿非利（攻 2800；和特殊召唤的怪兽战斗的伤害步骤开始时，那只怪兽破坏）；对手场上有从额外卡组特殊召唤的大地之骑士 盖亚骑士（攻 2600），基本分 2500。

素材用卡组的影依兽和神力女武神：影依兽抽到昼夜的大火灾，拿非利破坏大地之骑士 盖亚骑士，800 + 1700。 -/

def puzzle744 (lp : Nat) : State :=
  State.setup
    { hand := [shaddollFusion], monsters := [axeRaider.toMonster],
      deck := [ookazi, shaddollBeast, dunamesDarkWitch], extra := [elShaddollConstruct] }
    { lp, monsters := [special gaiaKnightTheForceOfEarth.toMonster .extra] }

theorem puzzle744_line :
    (puzzle744 2500).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main [10, 16])), .pass, .trigger 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle744_wins : (puzzle744 2500).Wins := by win_search

theorem puzzle744_lp2501 : ¬ (puzzle744 2501).Wins := by no_win_search

/-- 影依融合：对方场上有从额外卡组特殊召唤的怪兽的场合，卡组的怪兽也能作素材；影依刺猬被效果送去墓地，检索「影依」怪兽；从手卡特殊召唤的、不是特殊召唤的怪兽都不行，变成里侧表示的（月之书）也不再算；
手卡·场上的素材一直可以用；没有凑齐素材不能发动；1 回合只能发动 1 张 -/
theorem puzzle744_rules :
    let s := fun (h m d x : List Card) (n : List Monster) => State.setup
      { hand := h, monsters := m.map (·.toMonster), deck := d, extra := x } { monsters := n };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let f := fun (e : Nat) hs fs xs =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.fusion e hs fs false .main xs))];
    let c := shaddollFusion; let h := shaddollHedgehog; let w := dunamesDarkWitch; let g := giantSoldierOfStone;
    let x := [elShaddollShekhinaga]; let d := [h, haniwa, g, hyo];
    let e := special gaiaKnightTheForceOfEarth.toMonster .extra;
    [see (s [c] [] d x [e]) (f 0 [] [] [4, 16] ++ [.pass, .pass, .pass]),
      see (s [c, h] [] [hyo, g] x [e]) (f 0 [0] [] [10] ++ [.pass, .pass, .pass]),
      see (s [c, h] [w] d x [e]) (f 0 [0] [0] []), see (s [c, h] [g] d x [e]) (f 0 [0] [0] [] ++ [.pass, .pass, .pass]),
      see (s [c, bookOfMoon] [] d x [e]) [.activate 1 (some (.monster .opp 0)), .pass, .pass, .activate 0 none],
      see (s [c] [] d x [gaiaKnightTheForceOfEarth.toMonster]) [.activate 0 none],
      see (s [c] [] d x [special axeRaider.toMonster]) [.activate 0 none],
      see (s [c] [] [h] x [e]) [.activate 0 none],
      see (s [c, c] [] (d ++ [shaddollBeast]) x [e])
        (f 0 [] [] [4, 16] ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 2 false))]),
      see (s [c, c] [] [h, h, haniwa, haniwa, g, g, hyo, hyo] (x ++ x) [e])
        (f 0 [] [] [4, 28] ++ [.pass, .pass, .pass, .activate 0 none])] =
    [some [[], ["神影依·舍金纳迦"], ["埴轮", "冰"], ["影依刺猬", "岩石巨兵", "影依融合"]], some [[], ["神影依·舍金纳迦"], ["冰"], ["影依刺猬",
      "岩石巨兵", "影依融合"]], none, some [[], ["神影依·舍金纳迦"], ["影依刺猬", "埴轮", "岩石巨兵", "冰"], ["影依刺猬", "岩石巨兵", "影依融合"]],
      none, none, none, none, some [["影依融合", "影依兽"], ["神影依·舍金纳迦"], ["埴轮", "冰"], ["影依刺猬", "岩石巨兵", "影依融合"]],
      none] := by decide +kernel

/-- 古代的机械融合：场上的古代的机械巨人作素材的话，卡组的怪兽也能作素材；场上有它但是不用它作素材、它在手卡里都不行；古代的机械混沌巨人要 4 只「古代的机械」怪兽 -/
theorem puzzle744_gear_rules :
    let s := fun (h m d : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), deck := d, extra := [chaosAncientGearGiant] }
      { monsters := [axeRaider.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let f := fun hs fs xs => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 hs fs false .main xs))];
    let c := ancientGearFusion; let g := ancientGearGolem; let k := ancientGearKnight; let b := ancientGearBeast;
    let o := ancientGearSoldier; let i := ancientGear;
    [see (s [c] [g] [k, haniwa, b, o]) (f [] [0] [4, 16, 22]), see (s [c, i] [g, k] [b]) (f [0] [0, 1] [4]),
      see (s [c] [k] [g, b, o, i]) [.activate 0 none], see (s [c, g] [k] [b, o, i]) [.activate 0 none],
      see (s [c, g, i] [k, b] []) (f [0, 1] [0, 1] []), see (s [c] [g, k] [b, o]) (f [] [0] [4, 10]),
      see (s [c, i] [g, k] [b, o]) (f [0] [1] [4, 10])] =
    [some [[], ["古代的机械混沌巨人"], ["埴轮"], ["古代的机械骑士", "古代的机械兽", "古代的机械士兵", "古代的机械巨人", "古代的机械融合"]], some [[],
      ["古代的机械混沌巨人"], [], ["古代的齿车", "古代的机械兽", "古代的机械巨人", "古代的机械骑士", "古代的机械融合"]], none, none, some [[],
      ["古代的机械混沌巨人"], [], ["古代的机械巨人", "古代的齿车", "古代的机械骑士", "古代的机械兽", "古代的机械融合"]], none, none] := by decide +kernel

/-- 绘札融合：自己场上有王后骑士、卫兵骑士、国王骑士的其中一只的话，卡组的怪兽可以有最多 1 只作素材；用不着把场上的那只作素材（雷霆巨人）；1 回合只能发动 1 张 -/
theorem puzzle744_face_rules :
    let s := fun (h m d : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), deck := d, extra := [arcanaKnightJoker, elementalHEROThunderGiant] }
      { monsters := [axeRaider.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let f := fun (e : Nat) hs fs xs =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.fusion e hs fs false .main xs))];
    let c := faceCardFusion; let q := queensKnight; let j := jacksKnight; let k := kingsKnight;
    [see (s [c, j] [q] [haniwa, k]) (f 0 [0] [0] [10]), see (s [c, j] [q] [k, k]) (f 0 [0] [0] [4, 10]),
      see (s [c] [q] [j, k]) [.activate 0 none], see (s [c, q, j] [axeRaider] [k]) [.activate 0 none],
      see (s [c, elementalHEROSparkman] [k] [elementalHEROClayman]) (f 1 [0] [] [4]),
      see (s [c, j, k] [q] []) (f 0 [0, 1] [0] []),
      see (s [c, c, j, k, j, k] [q, q] []) (f 0 [1, 2] [0] [] ++ [.activate 0 none])] =
    [some [[], ["天位骑士"], ["埴轮"], ["卫兵骑士", "国王骑士", "王后骑士", "绘札融合"]], none, none, none, some [[], ["国王骑士",
      "元素英雄 雷霆巨人"], [], ["元素英雄 电光侠", "元素英雄 黏土侠", "绘札融合"]], some [[], ["天位骑士"], [], ["卫兵骑士", "国王骑士", "王后骑士",
      "绘札融合"]], none] := by decide +kernel

/-- 异色眼融合：手卡·场上的怪兽作素材，只能融合召唤龙族怪兽；1 回合只能发动 1 张。从额外卡组用「异色眼」怪兽作素材的部分写了规则，但是还没有导入能用它的融合怪兽 -/
theorem puzzle744_eyes_rules :
    let s := fun (h m x : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), extra := x }
      { monsters := [axeRaider.toMonster, geminiElf.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.extra, t.me.grave].map fun l => l.map (·.name);
    let f := fun hs fs xs => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 hs fs false .main xs))];
    let c := oddEyesFusion; let k := summonedSkull; let r := redEyesBlackDragon; let d := [blackSkullDragon];
    [see (s [c, k, r] [] d) (f [0, 1] [] []), see (s [c, k] [r] d) (f [0] [0] []),
      see (s [c, elementalHEROSparkman, elementalHEROClayman] [] [elementalHEROThunderGiant]) [.activate 0 none],
      see (s [c, k] [] d) [.activate 0 none],
      see (s [c, c, k, r, k, r] [] (d ++ d)) (f [1, 2] [] [] ++ [.activate 0 none])] =
    [some [[], ["暗黑魔龙"], [], ["恶魔召唤", "真红眼黑龙", "异色眼融合"]], some [[], ["暗黑魔龙"], [], ["恶魔召唤", "真红眼黑龙", "异色眼融合"]],
      none, none, none] := by decide +kernel

/-- 甲虫合体 六虫锹甲斗士：昆虫族怪兽特殊召唤的话从手卡特殊召唤，召唤不行，别的种族的不行，1 回合 1 次；攻击力上升场上的其他的昆虫族怪兽（对方的也算）的数量 ×300。
结果是（自己的手卡、怪兽、墓地，自己的怪兽的攻击力） -/
theorem puzzle744_beetle_rules :
    let s := fun (h : List Card) (m : List Monster) (o : List SetCard) (g : List Card) => State.setup
      { hand := h, grave := g, monsters := m } { hand := [hyo], monsters := [bigInsect.toMonster], spellTraps := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name),
        t.me.monsters.map fun m => t.atkOf .mine m);
    let c := humongousHiveHegemonZexstagger; let b := beetrooperAssaultRoller; let p := [Action.pass, .pass];
    let r := Action.proc 1 false [0]; let t := Action.trigger 0 none; let i := bigInsect;
    [see (s [c, b] [] [] [i]) ([r, t] ++ p), see (s [c, i] [] [] []) [.summon 1 [], t],
      see (s [c, c, b] [] [] [i]) ([.proc 2 false [0], t] ++ p ++ [t]),
      see (s [c, monsterReborn] [] [] [i]) (.activate 1 (some (.grave .mine 0)) :: p ++ [t] ++ p),
      see (s [c, monsterReborn] [] [] [axeRaider]) (.activate 1 (some (.grave .mine 0)) :: p ++ [t])] =
    [some ([[], ["骑甲虫 突击滚球兵", "甲虫合体 六虫锹甲斗士"], []], [1800, 2100]), none, none, some ([[], ["巨大蚂蚁",
      "甲虫合体 六虫锹甲斗士"], ["死者苏生"]], [1200, 2100]), none] := by decide +kernel

/-- 骑甲虫空杀舞队：场上有表侧表示的「骑甲虫」怪兽，把对方的怪兽的效果的发动无效并破坏；别的昆虫族怪兽不行；1 回合 1 次。
结果是（对方的基本分，发动的一方的怪兽，有骑甲虫的一方的怪兽和墓地） -/
theorem puzzle744_sting_rules :
    let s := fun (m : List Monster) (a : List SetCard) => State.setup
      { hand := [hyo], monsters := [cannonSoldier.toMonster, axeRaider.toMonster, exiledForce.toMonster] }
      { monsters := m, spellTraps := a };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard),
        t.opp.grave].map fun l => l.map (·.name));
    let c := beetrooperFlySting.toSet; let b := beetrooperAssaultRoller.toMonster; let p := [Action.pass, .pass];
    let i := Action.ignite 0 [1] none; let q := Action.activateSet 0 none;
    [see (s [b] [c]) ([i, q] ++ p), see (s [bigInsect.toMonster] [c]) [i, q],
      see (s [{ b with pos := .faceDown }] [c]) [i, q], see (s [b, bigInsect.toMonster] [c, c]) ([i, q] ++ p ++ [i, q]),
      see (s [b] [c]) ([.ignite 2 [2] (some (.monster .opp 0)), q] ++ p)] =
    [some (8000, [["流氓佣兵部队"], ["骑甲虫 突击滚球兵"], ["骑甲虫空杀舞队"]]), none, none, none, some (8000, [["加农炮兵", "巨斧袭击者"],
      ["骑甲虫 突击滚球兵"], ["骑甲虫空杀舞队"]])] := by decide +kernel

/-! ## 残局 745：月光融合

自己手卡有月光融合（自己的手卡·场上的怪兽作为融合素材；对方场上有从额外卡组特殊召唤的怪兽的话，自己的卡组·额外卡组的「月光」怪兽也可以有最多 1 只）、
月光红狐（被效果送去墓地的话，对方场上 1 只怪兽的攻击力直到回合结束时变成 0）和月光苍猫，
额外卡组有月光舞狮子姬（攻 3500，可以作 2 次攻击）和月光舞豹姬；对手场上有从额外卡组特殊召唤的大地之骑士 盖亚骑士（攻 2600），基本分 7000。

月光舞豹姬从额外卡组送去墓地，和手卡的 2 只一起作素材；月光红狐让对手的怪兽变成 0：3500 + 3500。 -/

/-- 月光舞豹姬（密码 97165977）的替身：月光舞狮子姬的素材，月光融合可以把它从额外卡组送去墓地。

导入不了（对方怪兽的「第 1 次战斗不会被破坏」、全部各作 2 次攻击），这里只写卡名、数值和素材。 -/
def lunalightPantherDancer : Card :=
  { name := "月光舞豹姬",
    kind := .monster
      { level := 8, atk := 2800, dfn := 2500, race := .beastWarrior, attr := .dark, noSpecial := true,
        extra := some (.fusion [{ name := some "月光舞猫姬" }, { series := some "Lunalight" }]) },
    series := ["Lunalight"] }

def puzzle745 (lp : Nat) : State :=
  State.setup
    { hand := [lunalightFusion, lunalightCrimsonFox, lunalightBlueCat],
      extra := [lunalightLeoDancer, lunalightPantherDancer] }
    { lp, monsters := [special gaiaKnightTheForceOfEarth.toMonster .extra] }

theorem puzzle745_line :
    (puzzle745 7000).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.fusion 0 [0, 1] [] false .main [11])), .trigger 0 (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle745_wins : (puzzle745 7000).Wins := by win_search

theorem puzzle745_lp7001 : ¬ (puzzle745 7001).Wins := by no_win_search

/-- 月光融合：对方场上有从额外卡组特殊召唤的怪兽的场合，卡组·额外卡组的「月光」怪兽可以有最多 1 只作素材，不能卡组、额外卡组各 1 只；
对方的怪兽不是从额外卡组特殊召唤的、变成了里侧表示的不行；1 回合只能发动 1 张 -/
theorem puzzle745_rules :
    let s := fun (h m d x : List Card) (n : List Monster) => State.setup
      { hand := h, monsters := m.map (·.toMonster), deck := d, extra := x } { monsters := n };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.extra, t.me.grave].map fun l => l.map (·.name);
    let f := fun (e : Nat) hs fs xs =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.fusion e hs fs false .main xs))];
    let c := lunalightFusion; let b := lunalightBlueCat; let p := lunalightPantherDancer;
    let x := [lunalightLeoDancer, p]; let e := special gaiaKnightTheForceOfEarth.toMonster .extra;
    [see (s [c, b] [b] [haniwa] x [e]) (f 0 [0] [0] [11]), see (s [c, b] [] [b] x [e]) (f 0 [0] [] [4, 11]),
      see (s [c, b, b] [] [] x [gaiaKnightTheForceOfEarth.toMonster]) [.activate 0 none],
      see (s [c, b, b] [] [] x [axeRaider.toMonster]) [.activate 0 none],
      see (s [c, b, b] [] [] x [e]) (f 0 [0, 1] [] [11]),
      see (s [c, b, b, bookOfMoon] [] [] x [e])
        [.activate 3 (some (.monster .opp 0)), .pass, .pass, .activate 0 none],
      see (s [c, c, b, b, b, b] [] [] (x ++ x) [e]) (f 0 [1, 2] [] [11] ++ [.activate 0 none])] =
    [some [[], ["月光舞狮子姬"], ["埴轮"], [], ["月光苍猫", "月光舞豹姬", "月光苍猫", "月光融合"]], none, none, none, some [[],
      ["月光舞狮子姬"], [], [], ["月光苍猫", "月光苍猫", "月光舞豹姬", "月光融合"]], none, none] := by decide +kernel

/-- 魔神王的契约书：发动之后就能用它的效果，手卡·场上的怪兽作素材融合召唤恶魔族怪兽，这个卡名 1 回合 1 次；墓地的怪兽只有融合召唤「DD」怪兽的时候才能作素材，狩魂魔人不行 -/
theorem puzzle745_contract_rules :
    let s := fun (h m g x : List Card) (a : List SetCard) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, extra := x, spellTraps := a }
      { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.spellTraps.map (·.card), t.me.grave].map fun l => l.map (·.name);
    let c := darkContractWithTheSwampKing; let k := lordOfTheLamp; let i := invaderFromAnotherDimension;
    let x := [soulHunter]; let p := [Action.pass, .pass]; let a := fun j => Action.activateField j 0 none;
    let f := fun hs fs => Action.choose (some (.fusion 0 hs fs false .main)); let y := frenziedPanda;
    let z := ryuKishin;
    [see (s [c, k] [i] [] x []) (.activate 0 none :: p ++ [a 0] ++ p ++ [f [0] [0]]),
      see (s [k] [i] [] x [faceUp c]) (a 0 :: p ++ [f [0] [0]]), see (s [k] [] [i] x [faceUp c]) [a 0],
      see (s [axeRaider, geminiElf] [] [] [elementalHEROGaia] [faceUp c]) [a 0],
      see (s [k, i, y, z] [] [] [soulHunter, barox] [faceUp c, faceUp c]) (a 0 :: p ++ [f [0, 1] [], a 1])] =
    [some [[], ["狩魂魔人"], ["魔神王的契约书"], ["神灯魔人", "来自异次元的侵略者"]], some [[], ["狩魂魔人"], ["魔神王的契约书"], ["神灯魔人",
      "来自异次元的侵略者"]], none, none, none] := by decide +kernel

/-- 魔玩具融合、固定音型、“艾”慕融合、电脑网融合、破坏剑的追忆能融合召唤（特殊召唤）的怪兽都还没有导入，拿着凑得齐幽冥女郎的素材也不能发动；普通的融合可以 -/
theorem puzzle745_refused_rules :
    let s := fun (h m g d x : List Card) (o : List SetCard) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, deck := d, extra := x, spellTraps := o }
      { monsters := [hyo.toMonster, trafficGhost.toMonster] };
    let see := fun (a : State) l => (a.run l).isSome;
    let k := elementalHEROSparkman; let w := opticlops; let x := [elementalHEROEscuridao];
    let a := Action.activate 0 none;
    [see (s [polymerization, k] [w] [] [] x []) [a], see (s [frightfurFusion, k] [w] [k] [] x []) [a],
      see (s [ostinato, k, w] [] [] [k, w] x []) [a], see (s [aILoveFusion, k, pikariIgnister] [w] [] [] x []) [a],
      see (s [cynetFusion, k] [w, pikariIgnister] [trafficGhost] [] x []) [a],
      see (s [axeRaider] [] [k, w] [] x [destructionSwordMemories.toSet]) [.activateSet 0 none [0]]] =
    [true, false, false, false, false, false] := by decide +kernel

/-! ## 残局 746：宝石骑士·幽晶原核

自己场上有宝石骑士·幽晶原核（连接怪兽，攻 1450；支付 1000 基本分，自己的墓地·除外状态的怪兽作为融合素材回到卡组，把 1 只「宝石骑士」融合怪兽融合召唤，那只怪兽这个回合不能直接攻击），墓地有宝石骑士·红榴和磁石战士α，
额外卡组有宝石骑士·仿钻（攻 2900）；对手场上有小龙（攻 600），基本分 3750。

仿钻不能直接攻击，先破坏小龙：2300 + 1450。 -/

def puzzle746 (lp : Nat) : State :=
  State.setup
    { monsters := [gemKnightPhantomQuartz.toMonster], grave := [gemKnightGarnet, alphaTheMagnetWarrior],
      extra := [gemKnightZirconia] }
    { lp, monsters := [petitDragon.toMonster] }

theorem puzzle746_line :
    (puzzle746 3750).isLethal [.ignite 0 [] none, .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main [1, 7])), .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle746_wins : (puzzle746 3750).Wins := by win_search

theorem puzzle746_lp3751 : ¬ (puzzle746 3751).Wins := by no_win_search

/-- 宝石骑士·幽晶原核：支付 1000 基本分，素材从墓地·除外状态回到卡组；基本分不够、素材在场上不行；1 回合 1 次；融合召唤的怪兽不能直接攻击，但是能攻击怪兽，别的怪兽能直接攻击 -/
theorem puzzle746_rules :
    let s := fun (n : Nat) (m g b : List Card) (o : List Monster) => State.setup
      { lp := n, monsters := m.map (·.toMonster), grave := g, banished := b, extra := [gemKnightZirconia],
        deck := [haniwa] } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.toCard), t.me.grave, t.me.banished, t.me.deck].map fun l =>
        l.map (·.name));
    let q := gemKnightPhantomQuartz; let k := gemKnightGarnet; let r := alphaTheMagnetWarrior;
    let i := Action.ignite 0 [] none; let u := [i, .pass, .pass];
    let f := fun xs => [Action.choose (some (.fusion 0 [] [] false .main xs))];
    let b := [Action.toBattle, .pass, .pass]; let p := [Action.pass, .pass, .pass, .pass];
    let h := hyo.toMonster;
    [see (s 2000 [q] [k, r] [] []) (u ++ f [1, 7]), see (s 2000 [q] [k] [r] []) (u ++ f [1, 3]),
      see (s 900 [q] [k, r] [] []) [i],
      see (s 2000 [q, k] [r] [] []) [i], see (s 2000 [q] [k, r] [] []) (u ++ f [1, 7] ++ [i]),
      see (s 2000 [q] [k, r] [] []) (u ++ f [1, 7] ++ b ++ [.attack 1 none]),
      see (s 2000 [q] [k, r] [] []) (u ++ f [1, 7] ++ b ++ [.attack 0 none] ++ p),
      see (s 2000 [q] [k, r] [] [h]) (u ++ f [1, 7] ++ b ++ [.attack 1 (some 0)] ++ p)] =
    [some ([1000, 8000], [["宝石骑士·幽晶原核", "宝石骑士·仿钻"], [], [], ["埴轮", "磁石战士α", "宝石骑士·红榴"]]), some ([1000, 8000],
      [["宝石骑士·幽晶原核", "宝石骑士·仿钻"], [], [], ["埴轮", "宝石骑士·红榴", "磁石战士α"]]), none, none, none, none, some ([1000,
      6550], [["宝石骑士·幽晶原核", "宝石骑士·仿钻"], [], [], ["埴轮", "磁石战士α", "宝石骑士·红榴"]]), some ([1000, 5900], [["宝石骑士·幽晶原核",
      "宝石骑士·仿钻"], [], [], ["埴轮", "磁石战士α", "宝石骑士·红榴"]])] := by decide +kernel

/-- 宝石骑士·幽晶原核连接召唤的话，从卡组把 1 张「宝石骑士」卡（魔法卡也可以）加入手卡；素材要两只「宝石」怪兽 -/
theorem puzzle746_link_rules :
    let s := fun (m d : List Card) => State.setup
      { monsters := m.map (·.toMonster), deck := d, extra := [gemKnightPhantomQuartz] } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let e := Action.extraSummon 0 [0, 1] false (.emz false); let k := gemKnightGarnet; let l := gemKnightLapis;
    let c := fun i => [Action.trigger 0 none, .pass, .pass, .choose (some (.deck i false))];
    [see (s [k, l] [haniwa, gemKnightFusion, gemKnightTourmaline]) (e :: c 1),
      see (s [k, l] [haniwa, gemKnightFusion, gemKnightTourmaline]) (e :: c 2),
      see (s [k, l] [haniwa, gemKnightFusion]) (e :: c 0), see (s [k, haniwa] [gemKnightFusion]) (e :: c 0),
      see (s [axeRaider, geminiElf] [gemKnightFusion]) [e]] =
    [some [["宝石骑士融合"], ["宝石骑士·幽晶原核"], ["埴轮", "宝石骑士·黄碧"], ["宝石骑士·红榴", "宝石骑士·小琉"]], some [["宝石骑士·黄碧"],
      ["宝石骑士·幽晶原核"], ["埴轮", "宝石骑士融合"], ["宝石骑士·红榴", "宝石骑士·小琉"]], none, none, none] := by decide +kernel

/-- 吸光融合：从卡组把 1 张「宝石骑士」卡加入手卡，那之后可以把手卡·场上的怪兽作为素材除外，融合召唤「宝石骑士」怪兽（刚加入手卡的也行），不融合也可以；
墓地的怪兽不能作素材；发动的回合只能特殊召唤「宝石骑士」怪兽：先复活过宝石骑士·红榴还能发动，之后复活杀人小丑僵尸不行，复活红榴可以 -/
theorem puzzle746_absorb_rules :
    let s := fun (h m g d : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, deck := d,
        extra := [gemKnightZirconia, gemKnightZirconia] } { monsters := [axeRaider.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let c := absorbFusion; let k := gemKnightGarnet; let r := alphaTheMagnetWarrior; let t := gemKnightTourmaline;
    let a := [Action.activate 0 none, .pass, .pass]; let d := [haniwa, k, t];
    let f := fun hs fs => Action.choose (some (.fusion 0 hs fs false .main));
    let v := fun i => Action.activate i (some (.grave .mine 0));
    let n := fun i => Action.choose (some (.deck i false));
    [see (s [c, r] [] [] d) (a ++ [n 1, f [0, 1] []]), see (s [c] [r] [] d) (a ++ [n 2, f [0] [0]]),
      see (s [c, r] [] [] d) (a ++ [n 1, .choose none]), see (s [c, r] [] [] d) (a ++ [n 0]),
      see (s [c, r] [] [k] [t]) (a ++ [n 0, .choose (some (.fusion 0 [0] [] false .main [1]))]),
      see (s [monsterReborn, c, r] [] [k] d) [v 0, .pass, .pass, .activate 0 none],
      see (s [c, r, monsterReborn] [] [clownZombie] d) (a ++ [n 1, .choose none, v 1]),
      see (s [c, r, monsterReborn] [] [k] d) (a ++ [n 1, .choose none, v 1, .pass, .pass])] =
    [some [[], ["宝石骑士·仿钻"], ["埴轮", "宝石骑士·黄碧"], ["吸光融合"], ["磁石战士α", "宝石骑士·红榴"]], some [[], ["宝石骑士·仿钻"], ["埴轮",
      "宝石骑士·红榴"], ["吸光融合"], ["宝石骑士·黄碧", "磁石战士α"]], some [["磁石战士α", "宝石骑士·红榴"], [], ["埴轮", "宝石骑士·黄碧"], ["吸光融合"],
      []], none, none, some [["磁石战士α"], ["宝石骑士·红榴"], ["埴轮", "宝石骑士·红榴", "宝石骑士·黄碧"], ["死者苏生"], []], none,
      some [["磁石战士α", "宝石骑士·红榴"], ["宝石骑士·红榴"], ["埴轮", "宝石骑士·黄碧"], ["吸光融合", "死者苏生"], []]] := by decide +kernel

/-- 炼装融合：只能融合召唤「炼装」怪兽，绯金红巨甲要一只「炼装」怪兽和两只攻击力 3000 以下的怪兽；在墓地的话，回到卡组再抽 1 张，1 回合 1 次；卡组没有卡的话不能发动 -/
theorem puzzle746_metal_rules :
    let s := fun (h m g d : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, deck := d, extra := [metalfoesCrimsonite] }
      { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let c := metalfoesFusion; let e := fun i => [Action.activateGrave i none, .pass, .pass]; let a := metalfoesAdamante;
    let f := fun hs fs => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 hs fs false .main))];
    [see (s [c, axeRaider, geminiElf] [a] [] []) (f [0, 1] [0]), see (s [c, axeRaider] [a] [] []) [.activate 0 none],
      see (s [c, axeRaider, geminiElf] [opticlops] [] []) [.activate 0 none],
      see (s [] [] [c, axeRaider] [hyo, haniwa]) (e 0), see (s [] [] [c] []) (e 0),
      see (s [] [] [c, c] [hyo, haniwa]) (e 0 ++ [.activateGrave 0 none])] =
    [some [[], ["炼装勇士·绯金红巨甲"], [], ["巨斧袭击者", "双生精灵", "炼装勇士·精金超人", "炼装融合"]], none, none, some [["冰"], [], ["埴轮",
      "炼装融合"], ["巨斧袭击者"]], none, none] := by decide +kernel

/-! ## 残局 747：恐龙底座

自己基本分 1000，手卡有恐龙底座（自己基本分比对方少的场合，从手卡特殊召唤；包含场上的这张卡的手卡·场上的怪兽作为融合素材，融合召唤）、羽翼侠和巨斧袭击者（攻 1700），
额外卡组有大地侠（攻 2200；融合召唤成功时，对方场上 1 只怪兽的攻击力直到回合结束时变成一半，这张卡上升那个数值）；对手场上有电子科技翼龙（攻 2500），基本分 3900。

恐龙底座特殊召唤，不占通常召唤；它是地属性，和羽翼侠融合成大地侠，自己 3450，对手的怪兽 1250，再召唤巨斧袭击者：2200 + 1700。 -/

def puzzle747 (lp : Nat) : State :=
  State.setup
    { lp := 1000, hand := [dynaBase, elementalHEROAvian, axeRaider], extra := [elementalHEROGaia] }
    { lp, monsters := [cyberTechAlligator.toMonster] }

theorem puzzle747_line :
    (puzzle747 3900).isLethal [.summon 2 [], .pass, .pass, .rise false 0 none [], .pass, .pass,
      .ignite 1 [] none, .pass, .pass, .choose (some (.fusion 0 [0] [1] false .main)),
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle747_wins : (puzzle747 3900).Wins := by win_search

theorem puzzle747_lp3901 : ¬ (puzzle747 3901).Wins := by no_win_search

/-- 恐龙底座：自己基本分比对方少才能从手卡特殊召唤，一样多不行；素材要包含场上的它自己；两个效果都是这个卡名 1 回合 1 次 -/
theorem puzzle747_rules :
    let s := fun (n : Nat) (h m x : List Card) (o : List Monster) => State.setup
      { lp := n, hand := h, monsters := m.map (·.toMonster), extra := x } { lp := 2000, monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let i := fun k => [Action.ignite k [] none, .pass, .pass];
    let f := fun hs fs => [Action.choose (some (.fusion 0 hs fs false .main))];
    let c := dynaBase; let r := [Action.rise false 0 none, .pass, .pass]; let x := [panzerDragon]; let d := spearDragon;
    [see (s 1000 [c, d] [] x []) r, see (s 2000 [c, d] [] x []) [.rise false 0 none],
      see (s 1000 [c, d] [] x []) (r ++ i 0 ++ f [0] [0]), see (s 1000 [c, c, d] [] x []) (r ++ [.rise false 0 none]),
      see (s 1000 [d] [c] x []) (i 0 ++ f [0] [0]), see (s 1000 [] [c, d] x []) (i 0 ++ f [] [0, 1]),
      see (s 1000 [d] [c, oniTankT34] x []) (i 0 ++ f [0] [1]),
      see (s 1000 [] [c, oniTankT34] x []) [.ignite 0 [] none],
      see (s 1000 [d, d] [c, c] (x ++ x) []) (i 0 ++ f [0] [0] ++ [.ignite 0 [] none])] =
    [some [["长枪龙"], ["恐龙底座"], []], none, some [[], ["重装机甲 装甲车龙"], ["长枪龙", "恐龙底座"]], none, some [[],
      ["重装机甲 装甲车龙"], ["长枪龙", "恐龙底座"]], some [[], ["重装机甲 装甲车龙"], ["恐龙底座", "长枪龙"]], none, none, none] := by decide +kernel

/-- 花骑士团的骏马：召唤成功的话检索光属性的「圣骑士」怪兽；它自己（风属性）和电光侠融合成大龙卷侠；没有它自己的素材不行，仿钻要的素材也不行 -/
theorem puzzle747_horse_rules :
    let s := fun (h m d x : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), deck := d, extra := x } { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let i := fun k => [Action.ignite k [] none, .pass, .pass];
    let f := fun hs fs => [Action.choose (some (.fusion 0 hs fs false .main))];
    let c := horseOfTheFloralKnights; let x := [elementalHEROGreatTornado]; let k := elementalHEROSparkman;
    let d := [nobleKnightGawayn, haniwa]; let w := elementalHEROAvian;
    let u := fun j => [Action.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck j false))];
    [see (s [c] [] d []) (u 0), see (s [c] [] d []) (u 1),
      see (s [c, k] [] d x) (u 0 ++ i 0 ++ f [0] [0] ++ [.trigger 0 none, .pass, .pass]),
      see (s [] [c, k] [] x) (i 0 ++ f [] [0, 1] ++ [.trigger 0 none, .pass, .pass]),
      see (s [k] [c, w] [] x) (i 0 ++ f [0] [1]),
      see (s [k] [c] [] [gemKnightZirconia]) [.ignite 0 [] none]] =
    [some [["圣骑士 高文"], ["花骑士团的骏马"], ["埴轮"], []], none, some [["圣骑士 高文"], ["元素英雄 大龙卷侠"], ["埴轮"], ["元素英雄 电光侠",
      "花骑士团的骏马"]], some [[], ["元素英雄 大龙卷侠"], [], ["花骑士团的骏马", "元素英雄 电光侠"]], none, none] := by decide +kernel

/-- 古代的机械猎犬：召唤成功的话给与 600 伤害；「古代的机械」怪兽的融合召唤不一定要用它自己；它攻击的时候对方的吸收盾不能发动 -/
theorem puzzle747_hound_rules :
    let s := fun (h m x : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), extra := x }
      { monsters := [hyo.toMonster], spellTraps := [drainingShield.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name));
    let i := fun k => [Action.ignite k [] none, .pass, .pass];
    let f := fun hs fs => [Action.choose (some (.fusion 0 hs fs false .main))]; let p := [Action.pass, .pass];
    let c := ancientGearHuntingHound; let x := [chaosAncientGearGiant]; let k := ancientGearKnight;
    let g := ancientGear;
    [see (s [c] [] []) ([.summon 0 [], .trigger 0 none] ++ p),
      see (s [c, k, k] [g] x) ([.summon 0 [], .trigger 0 none] ++ p ++ i 1 ++ f [0, 1] [0, 1]),
      see (s [k, k, g, g] [c] x) (i 0 ++ f [0, 1, 2, 3] []), see (s [k, k] [c] x) [.ignite 0 [] none],
      see (s [] [c] []) ([.toBattle] ++ p ++ [.attack 0 (some 0), .pass, .activateSet 0 none])] =
    [some ([8000, 7400], [[], ["古代的机械猎犬"], []]), some ([8000, 7400], [[], ["古代的机械混沌巨人"], ["古代的机械骑士", "古代的机械骑士",
      "古代的齿车", "古代的机械猎犬"]]), some ([8000, 8000], [[], ["古代的机械猎犬", "古代的机械混沌巨人"], ["古代的机械骑士", "古代的机械骑士", "古代的齿车",
      "古代的齿车"]]), none, none] := by decide +kernel

/-- 机光龙-电子龙：自己场上没有怪兽才能从手卡特殊召唤；特殊召唤成功的话，把对方场上 1 只效果怪兽的效果无效（通常怪兽不能作对象），用死者苏生特殊召唤的也行，这个卡名 1 回合 1 次；机械族怪兽的融合召唤要包含它自己。
结果是（双方的基本分，对方的怪兽的效果无效了没有，自己的手卡、怪兽、墓地） -/
theorem puzzle747_dragon_rules :
    let s := fun (h m x g : List Card) (n : List Monster) => State.setup
      { hand := h, monsters := m.map (·.toMonster), extra := x, grave := g } { monsters := n };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], t.opp.monsters.map (·.muted), [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map
        fun l => l.map (·.name));
    let i := fun k => [Action.ignite k [] none, .pass, .pass]; let p := [Action.pass, .pass];
    let f := fun hs fs => [Action.choose (some (.fusion 0 hs fs false .main))];
    let c := cyberDragonTheLuminousMechDragon; let x := [panzerDragon]; let d := spearDragon;
    let n := giantRat.toMonster;
    let r := Action.proc 0 false []; let t := Action.trigger 0 (some (.monster .opp 0));
    [see (s [c] [] [] [] [n]) ([r, t] ++ p), see (s [c] [axeRaider] [] [] [n]) [r],
      see (s [c] [] [] [] [hyo.toMonster]) [r, t],
      see (s [c, d] [] x [] [n]) ([r, t] ++ p ++ i 0 ++ f [0] [0]), see (s [d] [c] x [] []) (i 0 ++ f [0] [0]),
      see (s [d] [c, oniTankT34] x [] []) (i 0 ++ f [0] [1]),
      see (s [c, c] [] [] [] [n]) ([r, t] ++ p ++ [.proc 0 false []]),
      see (s [monsterReborn] [] [] [c] [n]) ([.activate 0 (some (.grave .mine 0))] ++ p ++ [t] ++ p)] =
    [some ([8000, 8000], [true], [[], ["机光龙-电子龙"], []]), none, none, some ([8000, 8000], [true], [[],
      ["重装机甲 装甲车龙"], ["长枪龙", "机光龙-电子龙"]]), some ([8000, 8000], [], [[], ["重装机甲 装甲车龙"], ["长枪龙", "机光龙-电子龙"]]),
      none, none, some ([8000, 8000], [true], [[], ["机光龙-电子龙"], ["死者苏生"]])] := by decide +kernel

/-- 狱炎诅咒之龙：召唤·特殊召唤成功的话破坏场上 1 张场地魔法卡，自己的、对方的、里侧表示的都行，别的陷阱卡不行；融合素材只能用场上的，要包含它自己。
结果是（自己的手卡、怪兽、魔法陷阱卡，对方的魔法陷阱卡，自己的墓地） -/
theorem puzzle747_curse_rules :
    let s := fun (h m x g : List Card) (a b : List SetCard) => State.setup
      { hand := h, monsters := m.map (·.toMonster), extra := x, grave := g, spellTraps := a } { spellTraps := b };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.spellTraps.map (·.card), t.opp.spellTraps.map (·.card),
        t.me.grave].map fun l => l.map (·.name);
    let i := fun k => [Action.ignite k [] none, .pass, .pass]; let p := [Action.pass, .pass];
    let f := fun hs fs => [Action.choose (some (.fusion 0 hs fs false .main))];
    let c := curseOfDragonfire; let x := [panzerDragon]; let m := oniTankT34; let u := [faceUp umi];
    let r := [Action.activate 0 (some (.grave .mine 0))] ++ p;
    let t := fun w k => Action.trigger 0 (some (.cards [⟨w, false, k⟩]));
    [see (s [monsterReborn] [] [] [c] [] u) (r ++ [t .opp 0] ++ p),
      see (s [monsterReborn] [] [] [c] u []) (r ++ [t .mine 0] ++ p),
      see (s [monsterReborn] [] [] [c] [] [sakuretsuArmor.toSet]) (r ++ [t .opp 0]),
      see (s [c] [axeRaider] [] [] [] [umi.toSet]) ([.summon 0 [0], t .opp 0] ++ p),
      see (s [] [c, m] x [] [] []) (i 0 ++ f [] [0, 1]),
      see (s [m] [c] x [] [] []) [.ignite 0 [] none], see (s [] [c, spearDragon, m] x [] [] []) (i 0 ++ f [] [1, 2])] =
    [some [[], ["狱炎诅咒之龙"], [], [], ["死者苏生"]], some [[], ["狱炎诅咒之龙"], [], [], ["死者苏生", "海"]], none,
      some [[], ["狱炎诅咒之龙"], [], [], ["巨斧袭击者"]], some [[], ["重装机甲 装甲车龙"], [], [], ["狱炎诅咒之龙", "鬼坦克T-34"]],
      none, none] := by decide +kernel

/-- 幻奏的歌姬 索普拉诺：特殊召唤成功的话，把墓地 1 只同名卡以外的「幻奏」怪兽加入手卡；召唤成功不行。它只能融合召唤「幻奏」怪兽，守墓的灵术师要场上有王家长眠之谷，这两样都还没有导入，所以都不能发动 -/
theorem puzzle747_song_rules :
    let s := fun (h m x g : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), extra := x, grave := g } { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let c := sopranoTheMelodiousSongstress; let a := ariaTheMelodiousDiva; let p := [Action.pass, .pass];
    let r := [Action.activate 0 (some (.grave .mine 0))] ++ p;
    let t := fun k => Action.trigger 0 (some (.grave .mine k));
    [see (s [monsterReborn] [] [] [c, a]) (r ++ [t 0] ++ p), see (s [monsterReborn] [] [] [c, c]) (r ++ [t 0]),
      see (s [monsterReborn] [] [] [c, axeRaider]) (r ++ [t 0]), see (s [c] [] [] [a]) [.summon 0 [], t 0],
      see (s [] [c, a] [elShaddollConstruct] []) [.ignite 0 [] none],
      see (s [mysticalElf] [gravekeepersSpiritualist, curtainOfTheDarkOnes] [kamionwizard] []) [.ignite 0 [] none]] =
    [some [["幻奏的音女 阿莉娅"], ["幻奏的歌姬 索普拉诺"], ["死者苏生"]], none, none, none, none, none] := by decide +kernel

/-! ## 残局 748：赫之圣女 卡尔特西娅

自己场上有赫之圣女 卡尔特西娅（攻 1500；自己·对方的主要阶段，自己的手卡·场上的怪兽作为融合素材，把 1 只 8 星以上的融合怪兽融合召唤），手卡有热辣辣弓手（攻 1200；召唤成功时给与 500 伤害）和电光侠，
额外卡组有新星主（攻 2600，8 星）；对手场上只有里侧表示的落穴（召唤的攻击力 1000 以上的怪兽破坏），基本分 4600。

召唤热辣辣弓手，对手用落穴的话连锁融合：热辣辣弓手和电光侠作素材送去墓地，落穴落空，500 + 2600 + 1500。 -/

def puzzle748 (lp : Nat) : State :=
  State.setup
    { hand := [achachaArcher, elementalHEROSparkman], monsters := [blazingCartesiaTheVirtuous.toMonster],
      extra := [elementalHERONovaMaster], deck := [haniwa, petitDragon] }
    { lp, spellTraps := [trapHole.toSet] }

theorem puzzle748_line :
    (puzzle748 4600).isLethal [.summon 0 [], .trigger 0 none, .activateSet 0 none, .quick 0 none [], .pass,
      .pass, .choose (some (.fusion 0 [0] [1] false .main)), .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle748_wins : (puzzle748 4600).Wins := by win_search

theorem puzzle748_lp4601 : ¬ (puzzle748 4601).Wins := by no_win_search

/-- 阿不思的落胤（密码 68468459）的替身：烙印融合、白之烙印的素材，赫之圣女 卡尔特西娅的条件也看它。

导入不了（诱发效果的代价是丢弃 1 张手卡），这里只写卡名和数值。 -/
def fallenOfAlbaz : Card :=
  { name := "阿不思的落胤", kind := .monster { level := 4, atk := 1800, dfn := 0, race := .dragon, attr := .dark } }

/-- 赫之圣女 卡尔特西娅：阿不思的落胤在墓地、在场上表侧表示的话能从手卡特殊召唤，里侧表示的不行；融合召唤不一定要用它自己作素材，只能是 8 星以上的怪兽（雷霆巨人 6 星不行），战斗阶段不能发动，这个卡名 1 回合 1 次；
对方用落穴的时候连锁融合召唤，把爆热女郎作为素材，落穴就落空了 -/
theorem puzzle748_rules :
    let s := fun (h g : List Card) (m : List Monster) (x : List Card) (o : List SetCard) => State.setup
      { hand := h, grave := g, monsters := m, extra := x, deck := [haniwa] } { spellTraps := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.opp.grave].map fun l => l.map (·.name);
    let c := blazingCartesiaTheVirtuous; let a := fallenOfAlbaz; let p := [Action.pass, .pass];
    let r := Action.rise false 0 none; let q := Action.quick 0 none []; let x := [elementalHERONovaMaster];
    let f := fun hs fs => [Action.choose (some (.fusion 0 hs fs false .main))];
    let k := elementalHEROSparkman; let b := elementalHEROBurstinatrix; let m := c.toMonster;
    [see (s [c] [a] [] [] []) (r :: p), see (s [c] [] [a.toMonster] [] []) (r :: p),
      see (s [c] [axeRaider] [] [] []) [r],
      see (s [c] [] [a.toMonster .faceDown] [] []) [r], see (s [c, c] [a] [] [] []) (r :: p ++ [r]),
      see (s [k, b] [] [m] x []) (q :: p ++ f [0, 1] []), see (s [k] [] [m, b.toMonster] x []) (q :: p ++ f [0] [1]),
      see (s [k, elementalHEROClayman] [] [m] [elementalHEROThunderGiant] []) [q],
      see (s [k, b] [] [m] x []) ([.toBattle] ++ p ++ [.attack 0 none, .pass, q]),
      see (s [k, b, k, b] [] [m] (x ++ x) []) (q :: p ++ f [0, 1] [] ++ [q]),
      see (s [k, b] [] [m] x [trapHole.toSet])
        ([.summon 1 [], .pass, .activateSet 0 none, q] ++ p ++ f [0] [1]),
      see (s [k, b] [] [m] x [trapHole.toSet]) ([.summon 1 [], .pass, .activateSet 0 none] ++ p)] =
    [some [[], ["赫之圣女 卡尔特西娅"], ["阿不思的落胤"], []], some [[], ["阿不思的落胤", "赫之圣女 卡尔特西娅"], [], []], none, none,
      none, some [[], ["赫之圣女 卡尔特西娅", "元素英雄 新星主"], ["元素英雄 电光侠", "元素英雄 爆热女郎"], []], some [[],
      ["赫之圣女 卡尔特西娅", "元素英雄 新星主"], ["元素英雄 电光侠", "元素英雄 爆热女郎"], []], none, none, none, some [[],
      ["赫之圣女 卡尔特西娅", "元素英雄 新星主"], ["元素英雄 电光侠", "元素英雄 爆热女郎"], ["落穴"]], some [["元素英雄 电光侠"], ["赫之圣女 卡尔特西娅"],
      ["元素英雄 爆热女郎"], ["落穴"]]] := by decide +kernel

/-- 黄金荣耀-滚球手：自己基本分比对方少才能从手卡特殊召唤，1 回合 1 次；只能融合召唤「黄金荣耀」怪兽（还没有导入） -/
theorem puzzle748_gold_rules :
    let s := fun (n : Nat) (h m : List Card) => State.setup
      { lp := n, hand := h, monsters := m.map (·.toMonster), extra := [elementalHERONovaMaster] }
      { lp := 2000, monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard)].map fun l => l.map (·.name);
    let c := goldPrideRollerBaller; let r := [Action.rise false 0 none, .pass, .pass];
    [see (s 1000 [c, axeRaider] []) r, see (s 2000 [c, axeRaider] []) [.rise false 0 none],
      see (s 3000 [c, axeRaider] []) [.rise false 0 none], see (s 1000 [c, c] []) (r ++ [.rise false 0 none]),
      see (s 1000 [elementalHEROSparkman, elementalHEROBurstinatrix] [c]) [.quick 0 none []]] =
    [some [["巨斧袭击者"], ["黄金荣耀-滚球手"]], none, none, none, none] := by decide +kernel

/-! ## 残局 749：二重融合

自己手卡有二重融合（支付 500 基本分；自己的手卡·场上的怪兽作为融合素材，把 1 只融合怪兽融合召唤，那之后可以再来一次）、电光侠、羽翼侠、宝石骑士·红榴和磁石战士α，
额外卡组有大龙卷侠（攻 2800；融合召唤成功的话，对方场上的全部表侧表示怪兽的攻击力·守备力变成一半）和宝石骑士·仿钻（攻 2900）；对手场上有恶魔召唤（攻 2500），基本分 4450。

一张卡融合两次，恶魔召唤只剩 1250，两只怪兽都攻击：2800 + 2900 - 1250。 -/

def puzzle749 (lp : Nat) : State :=
  State.setup
    { hand := [doubleFusion, elementalHEROSparkman, elementalHEROAvian, gemKnightGarnet, alphaTheMagnetWarrior],
      extra := [elementalHEROGreatTornado, gemKnightZirconia] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle749_line :
    (puzzle749 4450).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false .main)),
      .choose (some (.fusion 0 [0, 1] [] false .main)), .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle749_wins : (puzzle749 4450).Wins := by win_search

theorem puzzle749_lp4451 : ¬ (puzzle749 4451).Wins := by no_win_search

/-- 二重融合：第二次融合可以用第一次融合召唤的火焰翼侠作素材，也可以不融合；第一次融合召唤新星主以后凑不齐第二次的素材，就到此为止；基本分不到 500、没有凑齐素材不能发动；没有「1 回合只能发动 1 张」。
结果是（自己的基本分，自己的手卡、怪兽、额外卡组、墓地） -/
theorem puzzle749_rules :
    let s := fun (n : Nat) (h m x : List Card) => State.setup
      { lp := n, hand := h, monsters := m.map (·.toMonster), extra := x, deck := [haniwa, petitDragon] }
      { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, [t.me.hand, t.me.monsters.map (·.toCard), t.me.extra, t.me.grave].map fun l => l.map (·.name));
    let c := doubleFusion; let k := elementalHEROSparkman; let w := elementalHEROAvian;
    let b := elementalHEROBurstinatrix;
    let f := fun (e : Nat) hs fs => Action.choose (some (.fusion e hs fs false .main));
    let x := [elementalHEROFlameWingman, elementalHEROShiningFlareWingman, elementalHERONovaMaster];
    let u := [Action.activate 0 none, .pass, .pass];
    [see (s 2000 [c, w, b, k] [] x) (u ++ [f 0 [0, 1] [], f 0 [0] [0]]),
      see (s 2000 [c, w, b, k] [] x) (u ++ [f 0 [0, 1] [], .choose none]),
      see (s 2000 [c, w, b, k] [] x) (u ++ [f 2 [1, 2] []]),
      see (s 2000 [c, w, b, k] [] x) (u ++ [f 2 [1, 2] [], f 0 [0] [0]]),
      see (s 400 [c, w, b, k] [] x) [.activate 0 none],
      see (s 2000 [c, w, k] [] x) [.activate 0 none],
      see (s 2000 [c, c, w, b, k] [] x)
        (u ++ [f 0 [1, 2] [], .choose none, .activate 0 none, .pass, .pass, f 0 [0] [0]])] =
    [some (1500, [[], ["元素英雄 闪光火焰翼侠"], ["元素英雄 新星主"], ["元素英雄 羽翼侠", "元素英雄 爆热女郎", "二重融合", "元素英雄 电光侠",
      "元素英雄 火焰翼侠"]]), some (1500, [["元素英雄 电光侠"], ["元素英雄 火焰翼侠"], ["元素英雄 闪光火焰翼侠", "元素英雄 新星主"], ["元素英雄 羽翼侠",
      "元素英雄 爆热女郎", "二重融合"]]), some (1500, [["元素英雄 羽翼侠"], ["元素英雄 新星主"], ["元素英雄 火焰翼侠", "元素英雄 闪光火焰翼侠"],
      ["元素英雄 爆热女郎", "元素英雄 电光侠", "二重融合"]]), none, none, none, some (1000, [[], ["元素英雄 闪光火焰翼侠"], ["元素英雄 新星主"],
      ["元素英雄 羽翼侠", "元素英雄 爆热女郎", "二重融合", "元素英雄 电光侠", "元素英雄 火焰翼侠", "二重融合"]])] := by decide +kernel

/-- 暗黑融合：只能融合召唤恶魔族怪兽；那只怪兽这个回合不能成为对方的效果的对象（强制脱出装置只能对着别的怪兽），用融合出来的可以；不取对象的神圣防护罩 -反射镜力- 照样破坏它。
结果是（自己的手卡、怪兽、墓地和对方的墓地） -/
theorem puzzle749_dark_rules :
    let s := fun (h m : List Card) (o : List SetCard) => State.setup
      { hand := h, monsters := m.map (·.toMonster), extra := [soulHunter, gemKnightZirconia] }
      { hand := [hyo], spellTraps := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.opp.grave].map fun l => l.map (·.name);
    let c := darkFusion; let k := lordOfTheLamp; let i := invaderFromAnotherDimension;
    let o := [compulsoryEvacuationDevice.toSet];
    let u := [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0] [0] false .main)), .toBattle, .pass];
    let d := fun j => Action.activateSet 0 (some (.monster .mine j));
    [see (s [c, k] [i] o) (u ++ [d 0]), see (s [c, k] [i, axeRaider] o) (u ++ [d 0, .pass, .pass]),
      see (s [c, k] [i, axeRaider] o) (u ++ [d 1]), see (s [polymerization, k] [i] o) (u ++ [d 0, .pass, .pass]),
      see (s [c, k] [i] [mirrorForce.toSet]) (u ++ [.pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]),
      see (s [c, gemKnightGarnet, alphaTheMagnetWarrior] [] o) [.activate 0 none]] =
    [none, some [["巨斧袭击者"], ["狩魂魔人"], ["神灯魔人", "来自异次元的侵略者", "暗黑融合"], ["强制脱出装置"]], none, some [[], [], ["神灯魔人",
      "来自异次元的侵略者", "融合"], ["强制脱出装置"]], some [[], [], ["神灯魔人", "来自异次元的侵略者", "暗黑融合", "狩魂魔人"], ["神圣防护罩 -反射镜力-"]],
      none] := by decide +kernel

/-- 电子负载融合：场上的、除外的电子龙回到卡组（包含场上当作电子龙的原始电子龙，除外的原始电子龙不当作），手卡的不行；这个回合只有融合召唤的怪兽能攻击，
攻击宣言时发动的话，别的怪兽正在进行的攻击也停下来；只能融合召唤以电子龙为素材的怪兽；1 回合只能发动 1 张。
电子暗黑冲击！要的铠黑龙-电子暗黑龙还没有导入，不能发动。结果是（对方的基本分，自己的手卡、怪兽、卡组、墓地、除外的卡） -/
theorem puzzle749_cyber_rules :
    let s := fun (h m b x : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), banished := b, extra := x, deck := [haniwa] }
      { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave, t.me.banished].map fun l =>
        l.map (·.name));
    let c := cyberloadFusion; let d := cyberDragon; let x := [cyberTwinDragon]; let e := protoCyberDragon;
    let f := fun fs xs => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] fs false .main xs))];
    let b := [Action.toBattle, .pass, .pass]; let p := [Action.pass, .pass, .pass, .pass];
    [see (s [c] [d] [d] x) (f [0] [3]), see (s [c] [d, e] [] x) (f [0, 1] []),
      see (s [c] [] [d, haniwa, d] x) (f [] [3, 15]),
      see (s [c, d] [d] [] x) [.activate 0 none], see (s [c] [d] [e] x) [.activate 0 none],
      see (s [c] [axeRaider, d] [d] x) (f [1] [3] ++ b ++ [.attack 0 (some 0)]),
      see (s [c] [axeRaider, d] [d] x) (f [1] [3] ++ b ++ [.attack 1 (some 0)] ++ p),
      see (s [c] [axeRaider, d] [d] x)
        (b ++ [.attack 0 (some 0), .activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [1] false .main [3]))]),
      see (s [c] [oniTankT34, spearDragon] [] [panzerDragon]) [.activate 0 none],
      see (s [cyberdarkImpact] [d] [d] x) [.activate 0 none],
      see (s [c, c] [d, d] [d, d] (x ++ x)) (f [0] [3] ++ [.activate 0 none])] =
    [some (8000, [[], ["电子双生龙"], ["埴轮", "电子龙", "电子龙"], ["电子负载融合"], []]), some (8000, [[], ["电子双生龙"], ["埴轮",
      "电子龙", "原始电子龙"], ["电子负载融合"], []]), some (8000, [[], ["电子双生龙"], ["埴轮", "电子龙", "电子龙"], ["电子负载融合"], ["埴轮"]]),
      none, none, none, some (6000, [[], ["巨斧袭击者", "电子双生龙"], ["埴轮", "电子龙", "电子龙"], ["电子负载融合"], []]), some (8000,
      [[], ["巨斧袭击者", "电子双生龙"], ["埴轮", "电子龙", "电子龙"], ["电子负载融合"], []]), none, none, none] := by decide +kernel

/-- 融合命运只能融合召唤以「命运英雄」怪兽为素材的怪兽，D-融合的素材都要是「命运英雄」怪兽，所以都不能融合召唤幽冥女郎（影雾女郎和暗属性的命运英雄 扣杀人），普通的融合可以 -/
theorem puzzle749_destiny_rules :
    let s := fun (h m d : List Card) (o : List SetCard) => State.setup
      { hand := h, monsters := m.map (·.toMonster), deck := d, extra := [elementalHEROEscuridao], spellTraps := o }
      { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let k := elementalHEROShadowMist; let d := destinyHERODunker;
    [see (s [fusionDestiny, k, d] [] [k, d] []) [.activate 0 none],
      see (s [] [k, d] [] [dFusion.toSet]) [.activateSet 0 none],
      see (s [] [d, d] [] [dFusion.toSet]) [.activateSet 0 none],
      see (s [polymerization, k, d] [] [] [])
        [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false .main))]] =
    [none, none, none, some [[], ["元素英雄 幽冥女郎"], [], ["元素英雄 影雾女郎", "命运英雄 扣杀人", "融合"]]] := by decide +kernel

/-! ## 残局 750：烙印融合

自己手卡有烙印融合（自己的手卡·卡组·场上的怪兽 2 只作为融合素材，把以「阿不思的落胤」为融合素材的 1 只融合怪兽融合召唤），卡组有阿不思的落胤、电光侠（光属性）和埴轮，
额外卡组有烙印龙 白界龙（攻 2500；融合召唤的话，自己的手卡·场上·墓地的怪兽作为融合素材除外，把 1 只 8 星以下的融合怪兽融合召唤）和幽冥女郎（攻 2500）；对手场上有紫翠玉龙（攻 2000），基本分 3000。

素材都来自卡组；它们到了墓地，又作为白界龙的效果的素材除外，融合召唤幽冥女郎：500 + 2500。 -/

def puzzle750 (lp : Nat) : State :=
  State.setup
    { hand := [brandedFusion], deck := [fallenOfAlbaz, elementalHEROSparkman, haniwa],
      extra := [albionTheBrandedDragon, elementalHEROEscuridao] }
    { lp, monsters := [alexandriteDragon.toMonster] }

theorem puzzle750_line :
    (puzzle750 3000).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main [4, 10])), .trigger 0 none, .pass, .pass,
      .choose (some (.fusion 0 [] [] false .main [1, 7])), .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle750_wins : (puzzle750 3000).Wins := by win_search

theorem puzzle750_lp3001 : ¬ (puzzle750 3001).Wins := by no_win_search

/-- 烙印融合：素材从卡组、手卡、场上选，正好 2 只，只能是以阿不思的落胤为素材的怪兽，墓地的不行；发动的回合从额外卡组只能特殊召唤融合怪兽：之后不能连接召唤流量幽灵，先连接召唤过也不能发动；从墓地特殊召唤可以。
结果是（自己的手卡、怪兽、卡组、墓地、除外的卡） -/
theorem puzzle750_rules :
    let s := fun (h m g d x : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, deck := d, extra := x } { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let f := fun hs fs xs => [Action.choose (some (.fusion 0 hs fs false .main xs))];
    let c := brandedFusion; let a := fallenOfAlbaz; let w := dunamesDarkWitch; let p := [Action.pass, .pass];
    let u := Action.activate 0 none :: p; let x := [albionTheBrandedDragon, trafficGhost];
    let l := Action.extraSummon 0 [0, 1, 2] false (.emz false);
    [see (s [c] [] [] [a, haniwa, w] x) (u ++ f [] [] [4, 16]), see (s [c, a] [] [] [haniwa, w] x) (u ++ f [0] [] [10]),
      see (s [c, w] [a] [] [haniwa] x) (u ++ f [0] [0] []), see (s [c] [] [a] [w] x) [.activate 0 none],
      see (s [c] [] [] [elementalHEROSparkman, elementalHEROAvian] [elementalHEROGreatTornado]) [.activate 0 none],
      see (s [c] [cannonSoldier, geminiElf, battleOx] [] [a, w] (x ++ [gatewayDragon])) (u ++ f [] [] [4, 10] ++ [l]),
      see (s [c, monsterReborn] [] [axeRaider] [a, w] x)
        (u ++ f [] [] [4, 10] ++ [.pass, .pass, .pass, .activate 0 (some (.grave .mine 0))] ++ p),
      see (s [c] [cannonSoldier, geminiElf, battleOx] [] [a, w] [trafficGhost, albionTheBrandedDragon])
        ([l] ++ p ++ [.activate 0 none])] =
    [some [[], ["烙印龙 白界龙"], ["埴轮"], ["阿不思的落胤", "神力女武神", "烙印融合"], []], some [[], ["烙印龙 白界龙"], ["埴轮"], ["阿不思的落胤",
      "神力女武神", "烙印融合"], []], some [[], ["烙印龙 白界龙"], ["埴轮"], ["神力女武神", "阿不思的落胤", "烙印融合"], []], none, none, none,
      some [[], ["烙印龙 白界龙", "巨斧袭击者"], [], ["阿不思的落胤", "神力女武神", "烙印融合", "死者苏生"], []], none] := by decide +kernel

/-- 烙印龙 白界龙：融合召唤成功的话，手卡·场上（包含它自己）·墓地的怪兽作为素材除外，融合召唤 8 星以下的怪兽；9 星的暗黑魔龙、另一只白界龙、没有凑齐素材都不行；可以不发动 -/
theorem puzzle750_albion_rules :
    let s := fun (h m g x : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, extra := albionTheBrandedDragon :: x }
      { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let f := fun (e : Nat) hs fs xs => [Action.choose (some (.fusion e hs fs false .main xs))];
    let c := polymerization; let a := fallenOfAlbaz; let w := dunamesDarkWitch; let p := [Action.pass, .pass];
    let k := elementalHEROSparkman; let t := Action.trigger 0 none; let e := elementalHEROEscuridao;
    let u := Action.activate 0 none :: p ++ f 0 [0, 1] [] [];
    [see (s [c, a, k] [] [] [e]) (u ++ [t] ++ p ++ f 0 [] [] [1, 7]),
      see (s [c, a, w] [] [k] [e]) (u ++ [t] ++ p ++ f 0 [] [0] [1]),
      see (s [c, a, w, k] [] [] [e]) (u ++ [t] ++ p ++ f 0 [0] [] [1]),
      see (s [c, a, w] [] [summonedSkull, redEyesBlackDragon] [blackSkullDragon]) (u ++ [t]),
      see (s [c, a, w] [] [a, w] [albionTheBrandedDragon]) (u ++ [t]),
      see (s [c, a, w] [] [] [e]) (u ++ [t]), see (s [c, a, k] [] [] [e]) (u ++ [.pass])] =
    [some [[], ["烙印龙 白界龙", "元素英雄 幽冥女郎"], ["融合"], ["阿不思的落胤", "元素英雄 电光侠"]], some [[], ["元素英雄 幽冥女郎"],
      ["阿不思的落胤", "神力女武神", "融合"], ["元素英雄 电光侠", "烙印龙 白界龙"]], some [[], ["烙印龙 白界龙", "元素英雄 幽冥女郎"], ["神力女武神",
      "融合"], ["元素英雄 电光侠", "阿不思的落胤"]], none, none, none, some [[], ["烙印龙 白界龙"], ["阿不思的落胤", "元素英雄 电光侠", "融合"],
      []]] := by decide +kernel

/-- 白之烙印：素材里要有龙族怪兽；用了阿不思的落胤（手卡·场上·墓地都算）的话，墓地的怪兽也能除外作素材，没有用它的话不行；1 回合 1 次 -/
theorem puzzle750_white_rules :
    let s := fun (h m g x : List Card) => State.setup
      { hand := h, monsters := m.map (·.toMonster), grave := g, extra := x } { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let f := fun (e : Nat) hs fs xs => Action.choose (some (.fusion e hs fs false .main xs));
    let c := brandedInWhite; let a := fallenOfAlbaz; let u := [Action.activate 0 none, .pass, .pass];
    let k := elementalHEROSparkman; let x := [elementalHEROEscuridao]; let r := redEyesBlackDragon; let y := opticlops;
    [see (s [c] [] [a, k] x) (u ++ [f 0 [] [] [1, 7]]), see (s [c, k] [a] [y] x) (u ++ [f 0 [0] [0] []]),
      see (s [c, k] [a] [y] x) (u ++ [f 0 [0] [] [1]]), see (s [c, k] [y] [] x) [.activate 0 none],
      see (s [c, k, r] [] [] x) (u ++ [f 0 [0, 1] [] []]), see (s [c, k] [] [r] x) [.activate 0 none],
      see (s [c, summonedSkull] [a] [r] [blackSkullDragon]) [.activate 0 none],
      see (s [c, c, k, r, k, r] [] [] (x ++ x)) (u ++ [f 0 [1, 2] [] [], .activate 0 none])] =
    [some [[], ["元素英雄 幽冥女郎"], ["白之烙印"], ["阿不思的落胤", "元素英雄 电光侠"]], some [[], ["元素英雄 幽冥女郎"], ["红色独眼巨人", "元素英雄 电光侠",
      "阿不思的落胤", "白之烙印"], []], none, none, some [[], ["元素英雄 幽冥女郎"], ["元素英雄 电光侠", "真红眼黑龙", "白之烙印"], []], none,
      none, none] := by decide +kernel

/-- 刻魔的咏圣：检索光属性的恶魔族怪兽，那之后丢弃 1 张手卡（刚检索的也行），1 回合 1 次；它在墓地的效果、罗睺星辰、计都星辰、秘异三变联体的产声要的卡还没有导入，都不能发动 -/
theorem puzzle750_tract_rules :
    let s := fun (h g d : List Card) (o : List SetCard) => State.setup
      { hand := h, grave := g, deck := d, extra := [elementalHEROEscuridao], spellTraps := o,
        monsters := [elementalHEROSparkman.toMonster, opticlops.toMonster] } { monsters := [hyo.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let c := fiendsmithsTract; let u := [Action.activate 0 none, .pass, .pass];
    let n := fun i => Action.choose (some (.deck i false)); let q := fun i => Action.choose (some (.discard [i]));
    [see (s [c, axeRaider] [] [haniwa, fabledKushano] []) (u ++ [n 1, q 0]),
      see (s [c, axeRaider] [] [haniwa, fabledKushano] []) (u ++ [n 1, q 1]),
      see (s [c, axeRaider] [] [haniwa, sangan] []) [.activate 0 none], see (s [] [c] [] []) [.activateGrave 0 none],
      see (s [c, c] [] [fabledKushano, fabledOltro] []) (u ++ [n 0, q 1, .activate 0 none]),
      see (s [rahuDracotail] [] [haniwa] []) [.activate 0 none],
      see (s [ketuDracotail] [] [haniwa] []) [.activate 0 none],
      see (s [] [] [] [myutantCry.toSet]) [.activateSet 0 none]] =
    [some [["魔轰神 库沙诺"], ["埴轮"], ["刻魔的咏圣", "巨斧袭击者"]], some [["巨斧袭击者"], ["埴轮"], ["刻魔的咏圣", "魔轰神 库沙诺"]], none, none,
      none, none, none, none] := by decide +kernel

end YuGiOh.Puzzles
