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

end YuGiOh.Puzzles
