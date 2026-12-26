import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 701～725

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 701：进化光焰

自己场上有原始电子龙（攻 1100；在场上当作「电子龙」），手卡有进化光焰（自己场上有「电子龙」才能发动，破坏对方场上 1 张卡；这回合「电子龙」不能攻击）、融合和电子龙，
额外卡组有电子双生龙（攻 2800；可以攻击 2 次）；对手场上有冰霜腕龙（攻 2600）和里侧表示的神圣防护罩 -反射镜力-，基本分 3000。

进化光焰破坏神圣防护罩 -反射镜力-，不能攻击的原始电子龙当作「电子龙」拿去融合：200 + 2800。 -/

def puzzle701 (lp : Nat) : State :=
  State.setup { monsters := [protoCyberDragon.toMonster], hand := [evolutionBurst, polymerization, cyberDragon],
                extra := [cyberTwinDragon] }
    { lp, monsters := [frostosaurus.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle701_line :
    (puzzle701 3000).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .activate 0 none, .pass,
      .pass, .choose (some (.fusion 0 [0] [0] false)), .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle701_wins : (puzzle701 3000).Wins := by win_search

theorem puzzle701_lp3001 : ¬ (puzzle701 3001).Wins := by no_win_search

/-- 进化光焰：在场上当作「电子龙」的原始电子龙也可以，里侧表示的、被禁忌的圣杯无效的不行（卡名变回原来的）；这回合「电子龙」不能攻击，巨斧袭击者可以。
这回合「电子龙」已经攻击过的话不能发动，**攻击过的那只已经不在场上也一样**；攻击过的是别的怪兽的话可以。结果是（自己的怪兽，对手的怪兽，自己的墓地） -/
theorem puzzle701_rules :
    let s := fun (m : List Monster) (h : List Card) (o : Monster) => State.setup
      { monsters := m, hand := evolutionBurst :: h } { monsters := [o], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let b := [Action.activate 0 (some (.monster .opp 0)), .pass, .pass];
    let d := fun i => [Action.toBattle, .pass, .pass, .attack i none, .pass, .pass, .pass, .pass];
    let e := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .toMain2];
    let p := protoCyberDragon.toMonster;
    let c := cyberDragon.toMonster;
    let x := axeRaider.toMonster;
    let g := frostosaurus.toMonster;
    [see (s [p, x] [] g) (b ++ d 1), see (s [p, x] [] g) (b ++ d 0), see (s [c, x] [] g) (b ++ d 0),
      see (s [x] [] g) b, see (s [protoCyberDragon.toMonster .faceDown, x] [] g) b,
      see (s [p, x] [forbiddenChalice] g) ([.activate 1 (some (.monster .mine 0)), .pass, .pass] ++ b),
      see (s [p, c] [] g) (e ++ b), see (s [x, c] [] g) (e ++ b)] =
    [some [["原始电子龙", "巨斧袭击者"], [], ["进化光焰"]], none, none, none, none, none, none, some [["电子龙"], [], ["巨斧袭击者",
      "进化光焰"]]] := by decide +kernel

/-- **在场上当作「死亡青蛙」**（魔知青蛙、粹蛙）：3 只可以发动死之合唱（恶魔青蛙不算），在场上可以作三死青蛙的融合素材，手卡的魔知青蛙不行。魔知青蛙从场上送去墓地时从卡组·墓地把
1 只别的「青蛙」怪兽加入手卡（选魔知青蛙不行）。粹蛙把墓地 1 只「青蛙」怪兽除外，从墓地特殊召唤，不能把自己除外；它不能作为同调素材，同样 2 星的魔知青蛙可以。
结果是（自己的手卡、怪兽，对手的怪兽，自己除外的卡） -/
theorem puzzle701_frog_rules :
    let s := fun (h g d : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, deck := d, monsters := m, extra := [d3SFrog, armadesKeeperOfBoundaries] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.banished].map fun l =>
        l.map (·.name);
    let a := fun i => [Action.activate i none, .pass, .pass];
    let u := dupeFrog.toMonster;
    let r := ronintoadin.toMonster;
    let q := [submarineFrog, dupeFrog, beelzeFrog];
    let n := [Action.activate 0 none, .pass, .pass, .trigger 0 none, .pass, .pass];
    let o := [Action.rise true 0 none [0], .pass, .pass];
    [see (s [desCroaking] [] [] [u, r, u]) (a 0), see (s [desCroaking] [] [] [u, r, beelzeFrog.toMonster]) (a 0),
      see (s [polymerization] [] [] [u, r, u]) (a 0 ++ [.choose (some (.fusion 0 [] [0, 1, 2] false .main))]),
      see (s [polymerization, dupeFrog] [] [] [u, r]) (a 0),
      see (s [darkHole] [submarineFrog] q [u]) (n ++ [.choose (some (.deck 2 false))]),
      see (s [darkHole] [submarineFrog] q [u]) (n ++ [.choose (some (.gy 0 false))]),
      see (s [darkHole] [submarineFrog] q [u]) (n ++ [.choose (some (.deck 1 false))]),
      see (s [] [ronintoadin, submarineFrog] [] [darkResonator.toMonster]) o,
      see (s [] [ronintoadin, submarineFrog] [] [darkResonator.toMonster]) (o ++ [.extraSummon 1 [0, 1] false .main]),
      see (s [] [] [] [darkResonator.toMonster, u]) [.extraSummon 1 [0, 1] false .main, .pass, .pass],
      see (s [] [ronintoadin, ronintoadin, axeRaider] [] [u]) o] =
    [some [[], ["魔知青蛙", "粹蛙", "魔知青蛙"], [], []], none, some [[], ["三死青蛙"], ["巨斧袭击者"], []], none, some [["恶魔青蛙"],
      [], [], []], some [["未知青蛙"], [], [], []], none, some [[], ["暗黑共鸣者", "粹蛙"], ["巨斧袭击者"], ["未知青蛙"]], none,
      some [[], ["幻层守护者 阿玛迪斯"], ["巨斧袭击者"], []], none] := by decide +kernel

/-- 「不能选择其他怪兽作为攻击对象」：魔知青蛙挡住别的怪兽，被禁忌的圣杯无效、里侧表示的话不挡；机甲狙击兵只挡住别的「机甲」怪兽，亚马逊宠物虎只挡住别的「亚马逊」怪兽，
它们自己和冰照样可以攻击。结果是（自己的怪兽，对手的怪兽） -/
theorem puzzle701_screen_rules :
    let s := fun (m : Monster) (o : List Monster) (h : List Card) => State.setup { monsters := [m], hand := h }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard)].map fun l => l.map (·.name);
    let k := fun i => [Action.toBattle, .pass, .pass, .attack 0 (some i), .pass, .pass, .pass, .pass];
    let c := fun i => [Action.activate 0 (some (.monster .opp i)), .pass, .pass];
    let g := frostosaurus.toMonster;
    let q := [dupeFrog.toMonster, hyo.toMonster];
    let z := [machinaSniper.toMonster, machinaSoldier.toMonster, hyo.toMonster];
    let w := [amazonessTiger.toMonster, amazonessPaladin.toMonster, hyo.toMonster];
    [see (s g q []) (k 0), see (s g q []) (k 1), see (s g q [forbiddenChalice]) (c 0 ++ k 1),
      see (s g [dupeFrog.toMonster .faceDown, hyo.toMonster] []) (k 1),
      see (s g z []) (k 0), see (s g z []) (k 1), see (s g z []) (k 2), see (s g z [forbiddenChalice]) (c 0 ++ k 1),
      see (s g w []) (k 0), see (s g w []) (k 1), see (s g w []) (k 2)] =
    [some [["冰霜腕龙"], ["冰"]], none, some [["冰霜腕龙"], ["魔知青蛙"]], some [["冰霜腕龙"], ["魔知青蛙"]], some [["冰霜腕龙"],
      ["机甲士兵", "冰"]], none, some [["冰霜腕龙"], ["机甲狙击兵", "机甲士兵"]], some [["冰霜腕龙"], ["机甲狙击兵", "冰"]], some [["冰霜腕龙"],
      ["亚马逊圣战士", "冰"]], none, some [["冰霜腕龙"], ["亚马逊宠物虎", "亚马逊圣战士"]]] := by decide +kernel

/-- 怪兽现在的卡名：元素英雄 次新宇侠再度召唤之后当作「元素英雄 新宇侠」，被禁忌的圣杯无效之后又变回来；原始电子龙表侧表示的时候才当作「电子龙」 -/
theorem puzzle701_neos_rules :
    let s := fun (m : Monster) (h : List Card) => State.setup { monsters := [m], hand := h }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.call);
    let a := elementalHERONeosAlius.toMonster;
    let g := [Action.again 0, .pass, .pass];
    [see (s a []) [], see (s a []) g,
      see (s a [forbiddenChalice]) (g ++ [.activate 0 (some (.monster .mine 0)), .pass, .pass]),
      see (s (protoCyberDragon.toMonster .faceDown) []) [],
      see (s (protoCyberDragon.toMonster .faceDown) []) [.changePosition 0, .pass, .pass]] =
    [some ["元素英雄 次新宇侠"], some ["元素英雄 新宇侠"], some ["元素英雄 次新宇侠"], some ["原始电子龙"], some ["电子龙"]] := by decide +kernel

/-! ## 残局 702：鹰身女妖的宠物龙

自己场上有鹰身女妖的宠物龙（攻 2000；场上每有 1 只「鹰身女郎」攻击力上升 300）和鹰身女郎（攻 1300），手卡有鹰身女郎1（攻 1300；当作「鹰身女郎」；风属性怪兽攻击力上升 300）
和死者苏生，墓地有鹰身女王（攻 1900；在场上·墓地当作「鹰身女郎」）和元素英雄 新宇侠（攻 2500）；对手场上有青眼白龙（攻 3000），基本分 5600。

特殊召唤的要是鹰身女王，不是攻击力更高的元素英雄 新宇侠：宠物龙变成 3200，200 + 1600 + 1600 + 2200。 -/

def puzzle702 (lp : Nat) : State :=
  State.setup { monsters := [harpiesPetDragon.toMonster, harpieLady.toMonster],
                hand := [harpieLady1, monsterReborn], grave := [harpieQueen, elementalHERONeos] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle702_line :
    (puzzle702 5600).isLethal [.activate 1 (some (.grave .mine 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass, .attack 3 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle702_wins : (puzzle702 5600).Wins := by win_search

theorem puzzle702_lp5601 : ¬ (puzzle702 5601).Wins := by no_win_search

/-- 鹰身女妖的狩猎场（Harpies' Hunting Ground）· 场地魔法 · 密码 75782277

场上的鸟兽族怪兽攻击力·守备力上升 200；「鹰身女郎」或「鹰身女郎三姐妹」召唤·特殊召唤时，召唤的玩家破坏场上 1 张魔法·陷阱卡。

导入不了，这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）：鹰身女王的效果只把它从卡组加入手卡。 -/
def harpiesHuntingGround : Card :=
  { name := "鹰身女妖的狩猎场", kind := .spell .field .nothing, ifControl := [{ count := 99 }] }

/-- 规则上当作「鹰身女郎」的鹰身女郎 电子紧身装束、鹰身女郎1 在卡组也算（鸟面人可以加入手卡），鹰身女王只在场上·墓地算，在卡组不算。电子紧身衣可以装备给鹰身女郎1 和鹰身女王，鸟面人不行；
鹰身女妖的宠物龙双方场上的都算，里侧表示的不算；鹰身女郎1 让双方的风属性怪兽攻击力上升 300。鹰身女王从手卡丢弃，把鹰身女妖的狩猎场加入手卡，别的卡不行。
结果是（手卡和卡组，双方的攻击力） -/
theorem puzzle702_rules :
    let s := fun (m o : List Monster) (h d : List Card) => State.setup { monsters := m, hand := h, deck := d }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ((t.me.hand ++ t.me.deck).map (·.name), t.atksOf .mine ++ t.atksOf .opp);
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass];
    let d := [cyberHarpieLady, harpieLady1, harpieLady, harpieQueen];
    let j := fun i => see (s [birdface.toMonster] [frostosaurus.toMonster] [] d)
      (b ++ [.choose (some (.deck i false))]);
    let m := [harpiesPetDragon, harpieLady1, harpieQueen, birdface].map (·.toMonster);
    let q := fun i => see (s m [cyberHarpieLady.toMonster] [cyberShield] [])
      [.activate 0 (some (.monster .mine i)), .pass, .pass];
    let h := [Action.activate 0 none, .pass, .pass, .choose (some (.deck 1 false))];
    [j 0, j 1, j 2, j 3, q 1, q 2, q 3,
      see (s [harpiesPetDragon.toMonster, harpieQueen.toMonster .faceDown] [harpieQueen.toMonster] [] []) [],
      see (s [] [] [harpieQueen] [hyo, harpiesHuntingGround]) h, see (s [] [] [harpieQueen] [hyo, cyberShield]) h] =
    [some (["鹰身女郎 电子紧身装束", "鹰身女郎1", "鹰身女郎", "鹰身女王"], [2600]), some (["鹰身女郎1", "鹰身女郎 电子紧身装束", "鹰身女郎", "鹰身女王"],
      [2600]), some (["鹰身女郎", "鹰身女郎 电子紧身装束", "鹰身女郎1", "鹰身女王"], [2600]), none, some ([], [3200, 2100, 2200, 1900,
      2100]), some ([], [3200, 1600, 2700, 1900, 2100]), none, some ([], [2300, 1900, 1900]), some (["鹰身女妖的狩猎场",
      "冰"], []), none] := by decide +kernel

/-! ## 残局 703：巨龙

自己手卡有巨龙（攻 2000；自己场上有怪兽的话不能召唤；没有别的龙族怪兽的话不能攻击）、死者苏生和突进，墓地有猎龙（攻 1700）和紫翠玉龙（攻 2000）；
对手场上有守备表示的筮龟（守 1100；攻击力 1900 以上的怪兽不能攻击），基本分 2700。

先召唤巨龙，再特殊召唤攻击力低的猎龙去打筮龟，巨龙加上突进直接攻击。 -/

def puzzle703 (lp : Nat) : State :=
  State.setup { hand := [caveDragon, monsterReborn, rushRecklessly], grave := [hunterDragon, alexandriteDragon] }
    { lp, monsters := [goraTurtle.toMonster .defense] }

theorem puzzle703_line :
    (puzzle703 2700).isLethal [.summon 0 [], .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle703_wins : (puzzle703 2700).Wins := by win_search

theorem puzzle703_lp2701 : ¬ (puzzle703 2701).Wins := by no_win_search

/-- 巨龙：自己场上有怪兽（里侧表示的也算）的话不能召唤，可以放置，对方场上的不算；自己场上没有别的表侧表示的龙族怪兽的话不能攻击，对方场上的龙族怪兽不算。
结果是（自己的怪兽，对手的怪兽，对手的基本分） -/
theorem puzzle703_rules :
    let s := fun (m o : List Monster) => State.setup { monsters := m, hand := [caveDragon] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.opp.monsters.map (·.name), t.opp.lp);
    let n := [Action.summon 0 [], .pass, .pass];
    let k := fun t => [Action.toBattle, .pass, .pass, .attack 0 t, .pass, .pass, .pass, .pass];
    let c := caveDragon.toMonster;
    let h := hyo.toMonster;
    [see (s [] [h]) n, see (s [h] []) n, see (s [hyo.toMonster .faceDown] []) n, see (s [h] []) [.set 0 []],
      see (s [c] []) (k none), see (s [c] [h]) (k (some 0)), see (s [c, lusterDragon.toMonster] [h]) (k (some 0)),
      see (s [c, lusterDragon.toMonster .faceDown] [h]) (k (some 0)), see (s [c, h] [h]) (k (some 0)),
      see (s [c] [lusterDragon.toMonster .defense]) (k (some 0))] =
    [some (["巨龙"], ["冰"], 8000), none, none, some (["冰", "巨龙"], [], 8000), none, none, some (["巨龙", "蓝宝石龙"], [],
      6800), none, none, none] := by decide +kernel

/-- 筮龟：双方攻击力 1900 以上的怪兽都不能攻击，看的是现在的攻击力（突进让 1700 的巨斧袭击者变成 2400 也不行）；里侧表示的、被禁忌的圣杯无效的没有这个效果 -/
theorem puzzle703_lock_rules :
    let s := fun (m o : List Monster) (h : List Card) => State.setup { monsters := m, hand := h }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.opp.monsters.map (·.name), t.opp.lp);
    let k := fun i => [Action.toBattle, .pass, .pass, .attack i (some 0), .pass, .pass, .pass, .pass];
    let u := fun t => [Action.activate 0 (some t), .pass, .pass];
    let g := goraTurtle.toMonster .defense;
    let e := geminiElf.toMonster;
    let x := axeRaider.toMonster;
    [see (s [e] [g] []) (k 0), see (s [x] [g] []) (k 0),
      see (s [x] [g] [rushRecklessly]) (u (.monster .mine 0) ++ k 0),
      see (s [e] [g] [forbiddenChalice]) (u (.monster .opp 0) ++ k 0),
      see (s [e] [goraTurtle.toMonster .faceDown] []) (k 0),
      see (s [goraTurtle.toMonster, e, x] [hyo.toMonster] []) (k 1),
      see (s [goraTurtle.toMonster, e, x] [hyo.toMonster] []) (k 2)] =
    [none, some (["巨斧袭击者"], [], 8000), none, some (["双生精灵"], [], 8000), some (["双生精灵"], [], 8000), none,
      some (["筮龟", "双生精灵", "巨斧袭击者"], [], 7100)] := by decide +kernel

/-- 冰结界的术者：自己场上有别的「冰结界」怪兽的话，双方 4 星以上的怪兽都不能攻击，3 星的、没有等级的超量怪兽可以。冰结界的守护阵只限制对方，攻击力和它的守备力 1600 相同也不行。
光子三角翼飞机：对方场上有 2 只的话自己不能攻击，它们自己的控制者可以 -/
theorem puzzle703_ice_rules :
    let s := fun (m o : List Monster) => State.setup { monsters := m }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.opp.monsters.map (·.name), t.opp.lp);
    let k := fun i => [Action.toBattle, .pass, .pass, .attack i (some 0), .pass, .pass, .pass, .pass];
    let m := [axeRaider.toMonster, jerryBeansMan.toMonster, special leviairTheSeaDragon.toMonster .extra];
    let c := cryomancerOfTheIceBarrier.toMonster;
    let d := defenderOfTheIceBarrier.toMonster .defense;
    let i := dewdarkOfTheIceBarrier.toMonster;
    let n := [inpachi.toMonster, dragonZombie.toMonster, armoredZombie.toMonster];
    let p := photonDeltaWing.toMonster .defense;
    let h := hyo.toMonster;
    [see (s m [i, c]) (k 0), see (s m [i, c]) (k 1), see (s m [i, c]) (k 2), see (s m [h, c]) (k 0),
      see (s [c, i, axeRaider.toMonster] [h]) (k 2), see (s [c, i, axeRaider.toMonster] [h]) (k 0),
      see (s n [i, d]) (k 0), see (s n [i, d]) (k 1), see (s n [i, d]) (k 2), see (s n [h, d]) (k 0),
      see (s [d, i, inpachi.toMonster] [h]) (k 2), see (s [h] [p, p]) (k 0), see (s m [p, h]) (k 0),
      see (s [photonDeltaWing.toMonster, p] [h]) (k 0)] =
    [none, some (["巨斧袭击者", "软糖豆人", "虚空海龙 利维艾尔"], ["冰结界的术者"], 7450), some (["巨斧袭击者", "软糖豆人", "虚空海龙 利维艾尔"],
      ["冰结界的术者"], 7400), some (["巨斧袭击者", "软糖豆人", "虚空海龙 利维艾尔"], ["冰结界的术者"], 7100), none, some (["冰结界的术者",
      "冰结界的水影", "巨斧袭击者"], [], 7500), none, none, some (["大木人18", "龙僵尸", "铠武者僵尸"], ["冰结界的守护阵"], 7700),
      some (["大木人18", "龙僵尸", "铠武者僵尸"], ["冰结界的守护阵"], 7200), some (["冰结界的守护阵", "冰结界的水影", "大木人18"], [],
      7200), none, some (["巨斧袭击者", "软糖豆人", "虚空海龙 利维艾尔"], ["冰"], 8000), some (["光子三角翼飞机", "光子三角翼飞机"], [],
      7000)] := by decide +kernel

/-- 光子三角翼飞机召唤成功时从手卡·卡组把另一只守备表示特殊召唤，不能攻击表示；之后这回合只能特殊召唤光属性怪兽（巨斧袭击者不行，神力女武神可以）。
光子斩击者：自己场上没有怪兽才能特殊召唤，不能通常召唤；自己场上有别的怪兽（里侧表示的也算）的话不能攻击。结果是（怪兽和表示形式，对手的基本分） -/
theorem puzzle703_photon_rules :
    let s := fun (m o : List Monster) (h d : List Card) => State.setup
      { monsters := m, hand := h, deck := d, grave := [axeRaider, dunamesDarkWitch] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos), t.opp.lp);
    let k := [Action.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass];
    let w := photonDeltaWing;
    let n := [Action.summon 0 [], .trigger 0 none, .pass, .pass];
    let r := fun i => [Action.activate 0 (some (.grave .mine i)), .pass, .pass];
    let h := hyo.toMonster;
    let t := photonThrasher.toMonster;
    [see (s [] [] [w, w] [w]) (n ++ [.choose (some (.deck 0 true))]),
      see (s [] [] [w, w] [w]) (n ++ [.choose (some (.hand 0 true))]),
      see (s [] [] [w, w] [w]) (n ++ [.choose (some (.deck 0 false))]),
      see (s [] [] [w, monsterReborn] [w]) (n ++ [.choose (some (.deck 0 true))] ++ r 0),
      see (s [] [] [w, monsterReborn] [w]) (n ++ [.choose (some (.deck 0 true))] ++ r 1),
      see (s [] [h] [photonThrasher] []) [.proc 0 false [], .pass, .pass],
      see (s [hyo.toMonster .faceDown] [] [photonThrasher] []) [.proc 0 false [], .pass, .pass],
      see (s [] [] [photonThrasher] []) [.summon 0 [], .pass, .pass], see (s [t] [] [] []) k,
      see (s [t, h] [] [] []) k, see (s [t, hyo.toMonster .faceDown] [] [] []) k] =
    [some ([("光子三角翼飞机", .attack), ("光子三角翼飞机", .defense)], 8000), some ([("光子三角翼飞机", .attack), ("光子三角翼飞机",
      .defense)], 8000), none, none, some ([("光子三角翼飞机", .attack), ("光子三角翼飞机", .defense), ("神力女武神",
      .attack)], 8000), some ([("光子斩击者", .attack)], 8000), none, none, some ([("光子斩击者", .attack)], 5900),
      none, none] := by decide +kernel

/-! ## 残局 704：暗黑烈焰龙

自己手卡有愚蠢的埋葬、死者苏生和突进，卡组有暗黑烈焰龙（攻 1200；从墓地特殊召唤的话攻守变成 2 倍；战斗破坏怪兽的话给与对方它的原本攻击力数值的伤害）
和真红眼黑龙（攻 2400）；对手场上有宇宙女王（攻 2900）和守备表示的青眼白龙（守 2500），基本分 3100。

送去墓地的是暗黑烈焰龙：2400 + 700 打倒宇宙女王，200 + 2900。 -/

def puzzle704 (lp : Nat) : State :=
  State.setup { hand := [foolishBurial, monsterReborn, rushRecklessly],
                deck := [darkblazeDragon, redEyesBlackDragon] }
    { lp, monsters := [cosmoQueen.toMonster, blueEyesWhiteDragon.toMonster .defense] }

theorem puzzle704_line :
    (puzzle704 3100).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle704_wins : (puzzle704 3100).Wins := by win_search

theorem puzzle704_lp3101 : ¬ (puzzle704 3101).Wins := by no_win_search

/-- 暗黑烈焰龙从墓地特殊召唤成功的场合（必发）攻守变成原本的 2 倍，从对方墓地叫来的也一样，上级召唤的没有；战斗破坏守备表示的黑魔术师也给与 2500 伤害。
被破坏的怪兽先被禁忌的圣杯加 400 也只看原本攻击力；自己被禁忌的圣杯无效的话攻守回到 1200（加 400）、1000。结果是（怪兽，对手的基本分，攻击力和守备力） -/
theorem puzzle704_rules :
    let s := fun (m o : List Monster) (h : List Card) => State.setup
      { monsters := m, hand := h, grave := [darkblazeDragon] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet], grave := [darkblazeDragon] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.opp.lp, t.atksOf .mine ++ t.defsOf .mine);
    let r := fun w => [Action.activate 0 (some (.grave w 0)), .pass, .pass, .trigger 0 none, .pass, .pass];
    let k := fun i => [Action.toBattle, .pass, .pass, .attack i (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass];
    let d := darkMagician.toMonster .defense;
    let two := [hyo.toMonster, haniwa.toMonster];
    [see (s [] [d] [monsterReborn]) (r .mine), see (s [] [d] [monsterReborn]) (r .opp),
      see (s [] [d] [monsterReborn]) (r .mine ++ k 0),
      see (s [] [d] [monsterReborn, forbiddenChalice])
        (r .mine ++ [.activate 0 (some (.monster .opp 0)), .pass, .pass] ++ k 0),
      see (s [] [d] [monsterReborn, forbiddenChalice])
        (r .mine ++ [.activate 0 (some (.monster .mine 0)), .pass, .pass]),
      see (s two [] [darkblazeDragon]) [.summon 0 [0, 1], .pass, .pass],
      see (s two [] [darkblazeDragon]) [.summon 0 [0, 1], .trigger 0 none]] =
    [some (["暗黑烈焰龙"], 8000, [2400, 2000]), some (["暗黑烈焰龙"], 8000, [2400, 2000]), some (["暗黑烈焰龙"], 5500, [2400,
      2000]), some (["暗黑烈焰龙"], 5500, [2400, 2000]), some (["暗黑烈焰龙"], 8000, [1600, 1000]), some (["暗黑烈焰龙"], 8000,
      [1200, 1000]), none] := by decide +kernel

/-- 忍法 空蝉之术（Ninjitsu Art of Decoy）· 永续陷阱 · 密码 89628781

以自己场上 1 只表侧表示的「忍者」怪兽为对象，那只怪兽不会被战斗破坏。

导入不了，这里只写卡名和种类，写成总是不能发动：忍者头领 半藏的效果只把它从卡组加入手卡。 -/
def ninjitsuArtOfDecoy : Card :=
  { name := "忍法 空蝉之术", kind := .trap .continuous .free .nothing, series := ["Ninjitsu Art"],
    ifControl := [{ count := 99 }] }

/-- **一只怪兽的两个诱发效果**（忍者头领 半藏）：召唤成功时拿「忍法」卡，反转召唤·特殊召唤成功时拿「忍者」怪兽（忍者头领 半藏不行），两种时候互相不能拿对方的卡；都可以不发动。
结果是（怪兽，手卡） -/
theorem puzzle704_hanzo_rules :
    let s := fun (m : List Monster) (h g : List Card) => State.setup
      { monsters := m, hand := h, grave := g,
        deck := [ninjitsuArtOfDecoy, ninjaGrandmasterSasuke, ninjaGrandmasterHanzo, axeRaider] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.hand].map fun l => l.map (·.name);
    let t := fun i => [Action.trigger 0 none, .pass, .pass, .choose (some (.deck i false))];
    let n := s [] [ninjaGrandmasterHanzo] [];
    let r := s [] [monsterReborn] [ninjaGrandmasterHanzo];
    let q := fun i => Action.activate 0 (some (.grave .mine 0)) :: .pass :: .pass :: t i;
    let f := s [ninjaGrandmasterHanzo.toMonster .faceDown] [] [];
    [see n (.summon 0 [] :: t 0), see n (.summon 0 [] :: t 1), see r (q 1), see r (q 0), see r (q 2),
      see f (.changePosition 0 :: t 1), see f (.changePosition 0 :: t 0),
      see n [.summon 0 [], .pass, .pass, .pass], see n (.summon 0 [] :: t 0 ++ [.trigger 0 none])] =
    [some [["忍者头领 半藏"], ["忍法 空蝉之术"]], none, some [["忍者头领 半藏"], ["忍者头领 佐助"]], none, none, some [["忍者头领 半藏"],
      ["忍者头领 佐助"]], none, some [["忍者头领 半藏"], []], none] := by decide +kernel

/-- 红莲共鸣者：召唤时从手卡把 1 只 4 星以下的怪兽特殊召唤（攻击、守备表示都可以，5 星的电子龙不行，手卡没有的话不能发动）；特殊召唤时选场上 1 只表侧表示的怪兽，回复它的攻击力数值的基本分，
自己也可以，里侧表示的不行。结果是（怪兽和表示形式，自己的基本分） -/
theorem puzzle704_resonator_rules :
    let s := fun (m o : List Monster) (h : List Card) => State.setup
      { monsters := m, hand := h, grave := [redResonator] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos), t.me.lp);
    let h := [redResonator, hyo, cyberDragon];
    let n := [Action.summon 0 [], .trigger 0 none, .pass, .pass];
    let r := fun t => [Action.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 t, .pass, .pass];
    let o := [frostosaurus.toMonster, axeRaider.toMonster .faceDown];
    [see (s [] o h) (n ++ [.choose (some (.hand 0 false))]), see (s [] o h) (n ++ [.choose (some (.hand 0 true))]),
      see (s [] o h) (n ++ [.choose (some (.hand 1 false))]), see (s [] o [redResonator, cyberDragon]) n,
      see (s [] o [monsterReborn]) (r (some (.monster .opp 0))),
      see (s [] o [monsterReborn]) (r (some (.monster .mine 0))),
      see (s [] o [monsterReborn]) (r (some (.monster .opp 1))), see (s [] o [monsterReborn, hyo]) (r none)] =
    [some ([("红莲共鸣者", .attack), ("冰", .attack)], 8000), some ([("红莲共鸣者", .attack), ("冰", .defense)],
      8000), none, none, some ([("红莲共鸣者", .attack)], 10600), some ([("红莲共鸣者", .attack)], 8600), none,
      none] := by decide +kernel

/-! ## 残局 705：由魔界到现世的死亡导游

自己场上有银河海蛇（2 星调整，攻 1000），手卡有由魔界到现世的死亡导游（攻 1000；召唤时从手卡·卡组把 1 只 3 星恶魔族怪兽特殊召唤，它不能作为同调素材），
卡组有暗黑共鸣者和另一只死亡导游，除外的卡有紫翠玉龙（攻 2000），额外卡组有虚空海龙 利维艾尔（攻 1800；取除 1 个素材，把 1 只除外的 4 星以下的怪兽特殊召唤）
和魔力人造人（攻 2400）；对手有里侧表示的炸裂装甲，基本分 2800。

超量召唤虚空海龙 利维艾尔、叫回紫翠玉龙，三只里被炸裂装甲破坏 1 只也够：最少还有 1000 + 1800。 -/

def puzzle705 (lp : Nat) : State :=
  State.setup { monsters := [galaxySerpent.toMonster], hand := [tourGuideFromTheUnderworld],
                deck := [darkResonator, tourGuideFromTheUnderworld], banished := [alexandriteDragon],
                extra := [leviairTheSeaDragon, magicalAndroid] }
    { lp, spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle705_line :
    (puzzle705 2800).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .extraSummon 0 [1, 2] false, .pass, .pass, .ignite 1 [0] (some (.banished .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle705_wins : (puzzle705 2800).Wins := by win_search

theorem puzzle705_lp2801 : ¬ (puzzle705 2801).Wins := by no_win_search

/-- 由魔界到现世的死亡导游：从手卡·卡组把 1 只 3 星恶魔族怪兽特殊召唤（冰、1 星的锁链共鸣者不行），它的效果无效，**不能作为同调素材**，超量素材可以；死亡导游自己、本来就在场上的暗黑共鸣者
可以作同调素材。结果是（怪兽和效果是不是无效，手卡的数量） -/
theorem puzzle705_rules :
    let s := fun (m : List Monster) (h : List Card) => State.setup
      { monsters := m, hand := tourGuideFromTheUnderworld :: h,
        deck := [tourGuideFromTheUnderworld, hyo, chainResonator, darkResonator],
        extra := [magicalAndroid, number17LeviathanDragon] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.muted), t.me.hand.length);
    let n := fun x => [Action.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some x)];
    let e := fun i l => [Action.extraSummon i l false .main, .pass, .pass];
    let g := [galaxySerpent.toMonster];
    [see (s [] []) (n (.deck 0 false)), see (s [] []) (n (.deck 1 false)), see (s [] []) (n (.deck 2 false)),
      see (s [] [darkResonator]) (n (.hand 0 true)), see (s g []) (n (.deck 0 false) ++ e 0 [0, 1]),
      see (s g []) (n (.deck 0 false) ++ e 0 [0, 2]), see (s g []) (n (.deck 0 false) ++ e 1 [1, 2]),
      see (s [haniwa.toMonster] []) (n (.deck 3 false) ++ e 0 [0, 2]),
      see (s [haniwa.toMonster, darkResonator.toMonster] []) (n (.deck 3 false) ++ e 0 [0, 1])] =
    [some ([("由魔界到现世的死亡导游", false), ("由魔界到现世的死亡导游", true)], 0), none, none, some ([("由魔界到现世的死亡导游", false),
      ("暗黑共鸣者", true)], 0), some ([("由魔界到现世的死亡导游", true), ("魔力人造人", false)], 0), none, some ([("银河海蛇",
      false), ("No.17 海恶龙", false)], 0), none, some ([("由魔界到现世的死亡导游", false), ("暗黑共鸣者", true), ("魔力人造人",
      false)], 0)] := by decide +kernel

/-- 混沌之女神：把手卡 1 只光属性怪兽送去墓地，特殊召唤墓地 1 只 5 星以上的暗属性怪兽（4 星的恶魔士兵、光属性的青眼白龙不行，代价不能用水属性的冰），1 回合 1 次；
那只怪兽不能作为同调素材，本来就在场上的黑魔术师可以。结果是（怪兽，墓地） -/
theorem puzzle705_goddess_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { monsters := special chaosGoddess.toMonster .extra :: flamvellGuard.toMonster :: m, hand := h,
        grave := [darkMagician, archfiendSoldier, blueEyesWhiteDragon], extra := [colossalFighter] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let g := fun c i => [Action.ignite 0 [c] (some (.grave .mine i)), .pass, .pass];
    let e := [Action.extraSummon 0 [1, 2] false .main, .pass, .pass];
    let h := [mysticalElf, hyo];
    [see (s h []) (g 0 0), see (s h []) (g 0 1), see (s h []) (g 0 2), see (s h []) (g 1 0), see (s h []) (g 0 0 ++ e),
      see (s h [darkMagician.toMonster]) e, see (s [mysticalElf, mysticalElf] []) (g 0 0 ++ g 0 0)] =
    [some [["混沌之女神", "炎狱护卫龙", "黑魔术师"], ["恶魔士兵", "青眼白龙", "圣精灵"]], none, none, none, none, some [["混沌之女神",
      "巨人斗士"], ["黑魔术师", "恶魔士兵", "青眼白龙", "炎狱护卫龙", "黑魔术师"]], none] := by decide +kernel

/-! ## 残局 706：豹鲨和鹰鲨

自己手卡有豹鲨（5 星，攻 1100）、鹰鲨（5 星，攻 1000）和地割（破坏对方攻击力最低的怪兽），额外卡组有鲨鱼要塞（攻 2400；取除 1 个素材，这回合自己 1 只怪兽可以攻击 2 次）
和终焉守护者 阿德琉斯（攻 2600）；豹鲨、鹰鲨在对方场上有 2 只以上的怪兽时可以不用解放作召唤，自己场上有另一只的话可以从手卡特殊召唤。
对手场上有鬼坦克T-34（攻 1400）和荒野盗龙（攻 1500），基本分 3300。

先召唤豹鲨再用地割，特殊召唤鹰鲨，超量召唤鲨鱼要塞，攻击 2 次：900 + 2400。 -/

def puzzle706 (lp : Nat) : State :=
  State.setup { hand := [pantherShark, eagleShark, fissure], extra := [sharkFortress, adreusKeeperOfArmageddon] }
    { lp, monsters := [oniTankT34.toMonster, uraby.toMonster] }

theorem puzzle706_line :
    (puzzle706 3300).isLethal [.summon 0 [], .pass, .pass, .activate 1 none, .pass, .pass, .proc 0 false [],
      .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass, .ignite 0 [0] (some (.monster .mine 0)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle706_wins : (puzzle706 3300).Wins := by win_search

theorem puzzle706_lp3301 : ¬ (puzzle706 3301).Wins := by no_win_search

/-- 豹鲨、鹰鲨：对方场上的怪兽只有 1 只的话还是要解放；自己场上已经有表侧表示的豹鲨的话不能再召唤一只，可以放置，已经有的是里侧表示的话可以召唤；另一只要表侧表示才能从手卡特殊召唤。
结果是（怪兽，表示形式） -/
theorem puzzle706_rules :
    let s := fun (m o : List Monster) (h : List Card) => State.setup { monsters := m, hand := h }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map fun m => (m.name, m.pos);
    let n := fun l => [Action.summon 0 l, .pass, .pass];
    let p := [Action.proc 0 false [], .pass, .pass];
    let a := pantherShark;
    let b := eagleShark;
    let h := hyo.toMonster;
    [see (s [] [h, h] [a]) (n []), see (s [] [h] [a]) (n []), see (s [h] [h] [a]) (n [0]),
      see (s [a.toMonster] [h, h] [a]) (n []), see (s [a.toMonster, h] [h] [a]) [.set 0 [1]],
      see (s [a.toMonster .faceDown] [h, h] [a]) (n []), see (s [a.toMonster] [h] [b]) p,
      see (s [a.toMonster .faceDown] [h] [b]) p, see (s [b.toMonster] [h] [a]) p,
      see (s [a.toMonster, b.toMonster] [h] [b]) p] =
    [some [("豹鲨", .attack)], none, some [("豹鲨", .attack)], none, some [("豹鲨", .attack), ("豹鲨", .faceDown)],
      some [("豹鲨", .faceDown), ("豹鲨", .attack)], some [("豹鲨", .attack), ("鹰鲨", .attack)], none, some [("鹰鲨",
      .attack), ("豹鲨", .attack)], none] := by decide +kernel

/-- **自己场上只能有 1 只表侧表示存在**（武神-倭）：死者苏生、召唤、反转召唤都不能让第二只表侧表示，里侧表示的、对方场上的不算；场上的那只被禁忌的圣杯无效了也还是不行。
在场上当作「亚马逊宠物虎」的亚马逊宠物仔虎也算 1 只。**在场上只能有 1 只**（雷-神）：对方场上的也算 -/
theorem puzzle706_sole_rules :
    let s := fun (m o : List Monster) (h g : List Card) => State.setup { monsters := m, hand := h, grave := g }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let r := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    let n := [Action.summon 0 [], .pass, .pass];
    let y := bujinYamato;
    let t := amazonessTiger;
    let j := raiJin;
    [see (s [y.toMonster] [] [monsterReborn] [y]) r, see (s [y.toMonster .faceDown] [] [monsterReborn] [y]) r,
      see (s [] [y.toMonster] [monsterReborn] [y]) r, see (s [y.toMonster] [] [y] []) n,
      see (s [y.toMonster] [] [forbiddenChalice, y] [])
        (Action.activate 0 (some (.monster .mine 0)) :: .pass :: .pass :: n),
      see (s [y.toMonster, y.toMonster .faceDown] [] [] []) [.changePosition 1, .pass, .pass],
      see (s [t.toMonster] [] [t] []) n, see (s [amazonessBabyTiger.toMonster] [] [t] []) n,
      see (s [amazonessBabyTiger.toMonster .faceDown] [] [t] []) n,
      see (s [] [j.toMonster] [j] []) n, see (s [] [j.toMonster .faceDown] [j] []) n,
      see (s [] [j.toMonster] [monsterReborn] [j]) r] =
    [none, some ["武神-倭", "武神-倭"], some ["武神-倭"], none, none, none, none, none, some ["亚马逊宠物仔虎", "亚马逊宠物虎"], none,
      some ["雷-神"], none] := by decide +kernel

/-- 从手卡特殊召唤，而且自己场上只能有 1 只：稻荷火和恶魔食魔兽要自己场上的魔法师族怪兽，六武众的师范要自己场上的「六武众」怪兽，秩序守护者要自己场上 2 只表侧表示的光属性怪兽；
对方场上的不算 -/
theorem puzzle706_proc_rules :
    let s := fun (m o : List Monster) (c : Card) => State.setup { monsters := m, hand := [c] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let p := [Action.proc 0 false [], .pass, .pass];
    let e := mysticalElf.toMonster;
    let g := grandmasterOfTheSixSamurai;
    let k := legendarySixSamuraiKageki.toMonster;
    let o := guardianOfOrder;
    [see (s [e] [] inariFire) p, see (s [e, inariFire.toMonster] [] inariFire) p, see (s [] [e] inariFire) p,
      see (s [e] [] nefariousArchfiendEaterOfNefariousness) p,
      see (s [e, nefariousArchfiendEaterOfNefariousness.toMonster] [] nefariousArchfiendEaterOfNefariousness) p,
      see (s [k] [] g) p, see (s [k, g.toMonster] [] g) p, see (s [] [k] g) p,
      see (s [e, geminiElf.toMonster] [] o) p, see (s [e, dunamesDarkWitch.toMonster] [] o) p,
      see (s [e, o.toMonster] [] o) p, see (s [e] [e] o) p] =
    [some ["圣精灵", "稻荷火"], none, none, some ["圣精灵", "恶魔食魔兽"], none, some ["真六武众-阴鬼", "六武众的师范"], none, none, none,
      some ["圣精灵", "神力女武神", "秩序守护者"], none, none] := by decide +kernel

/-- 先史遗产 图拉守护者要表侧表示的场地魔法卡；太阳风帆船要自己场上没有怪兽，这样特殊召唤的话原本攻守变成一半，上级召唤的不变，对方场上有太阳风帆船的话也不行；
雷-神让自己的光属性怪兽攻击力上升自己墓地的光属性怪兽数量×100，对方的不变。结果是（怪兽，攻击力和守备力） -/
theorem puzzle706_field_rules :
    let s := fun (m o : List Monster) (t : List SetCard) (h g : List Card) => State.setup
      { monsters := m, hand := h, grave := g, spellTraps := t }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.atksOf .mine ++ t.defsOf .mine);
    let p := [Action.proc 0 false [], .pass, .pass];
    let u := chronomalyTulaGuardian;
    let w := solarWindJammer;
    let f := [faceUp yami];
    let h := hyo.toMonster;
    let g := [mysticalElf, dunamesDarkWitch, hyo];
    [see (s [] [] f [u] []) p, see (s [] [] [] [u] []) p, see (s [] [] [yami.toSet] [u] []) p,
      see (s [u.toMonster] [] f [u] []) p, see (s [] [h] [] [w] []) p, see (s [h] [] [] [w] []) p,
      see (s [h] [] [] [w] []) [.summon 0 [0], .pass, .pass], see (s [] [w.toMonster] [] [w] []) p,
      see (s [raiJin.toMonster, mysticalElf.toMonster, h] [mysticalElf.toMonster] [] [] g) []] =
    [some (["先史遗产 图拉守护者"], [1800, 900]), none, none, none, some (["太阳风帆船"], [400, 1200]), none, some (["太阳风帆船"],
      [800, 2400]), none, some (["雷-神", "圣精灵", "冰"], [200, 1000, 800, 1000, 2000, 1200])] := by decide +kernel

/-- 亚马逊宠物仔虎：自己的「亚马逊」怪兽召唤·特殊召唤的场合从手卡·墓地特殊召唤，1 回合 1 次；召唤的是亚马逊宠物虎的话墓地的它出不来，因为它在场上也当作「亚马逊宠物虎」；别的怪兽召唤的话没有。
自己墓地每有 1 张「亚马逊」卡攻击力上升 100。结果是（怪兽，在场上的卡名，攻击力） -/
theorem puzzle706_tiger_rules :
    let s := fun (h g : List Card) => State.setup { hand := h, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.monsters.map (·.call), t.atksOf .mine);
    let b := amazonessBabyTiger;
    let p := amazonessPaladin;
    let n := [Action.summon 0 [], .trigger 0 none, .pass, .pass];
    let r := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass];
    [see (s [p, b] [amazonessFighter, amazonessQueen, hyo]) n, see (s [p] [b, amazonessQueen]) n,
      see (s [monsterReborn, b] [p]) r, see (s [amazonessTiger] [b]) n, see (s [axeRaider, b] []) n,
      see (s [p, b, b] []) [.summon 0 [], .trigger 0 none, .trigger 0 none]] =
    [some (["亚马逊圣战士", "亚马逊宠物仔虎"], ["亚马逊圣战士", "亚马逊宠物虎"], [1900, 700]), some (["亚马逊圣战士", "亚马逊宠物仔虎"], ["亚马逊圣战士",
      "亚马逊宠物虎"], [1900, 600]), some (["亚马逊圣战士", "亚马逊宠物仔虎"], ["亚马逊圣战士", "亚马逊宠物虎"], [1900, 500]), none, none,
      none] := by decide +kernel

/-! ## 残局 707：浮鵺城

自己场上有曼陀罗天使号手（4 星调整，攻 1900）和火山先生（5 星，攻 2100），手卡有另一只曼陀罗天使号手，墓地有暗黑魔龙（9 星，攻 3200），额外卡组有浮鵺城（攻 0；同调召唤成功时把
墓地 1 只 9 星怪兽特殊召唤；这回合召唤·特殊召唤的 8 星以下的怪兽不能攻击）；对手场上有青眼白龙（攻 3000），基本分 2100。

同调素材用这回合召唤的那只曼陀罗天使号手，原来就在场上的那只还可以攻击：200 + 1900。 -/

def puzzle707 (lp : Nat) : State :=
  State.setup { monsters := [angelTrumpeter.toMonster, mrVolcano.toMonster],
                hand := [angelTrumpeter], grave := [{ blackSkullDragon with proper := true }],
                extra := [cloudcastle] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle707_line :
    (puzzle707 2100).isLethal [.summon 0 [], .pass, .pass, .extraSummon 0 [1, 2] false .main,
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 2 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle707_wins : (puzzle707 2100).Wins := by win_search

theorem puzzle707_lp2101 : ¬ (puzzle707 2101).Wins := by no_win_search

/-- 浮鵺城：特殊召唤墓地 1 只 9 星怪兽（7 星的黑魔术师不行）；这回合召唤·特殊召唤的 8 星以下的怪兽不能攻击，9 星的、没有等级的超量怪兽、反转召唤的、本来就在场上的可以；
浮鵺城的效果被禁忌的圣杯无效的话都可以。结果是（怪兽，对手的基本分） -/
theorem puzzle707_rules :
    let s := fun (m o : List Monster) (h : List Card) => State.setup
      { monsters := m, hand := h, extra := [cloudcastle, number50BlackshipOfCorn],
        grave := [{ blackSkullDragon with proper := true }, darkMagician] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters.map (·.name), t.opp.lp);
    let e := fun i => [Action.extraSummon 0 [0, 1] false .main, .trigger 0 (some (.grave .mine i)), .pass, .pass];
    let k := fun i => [Action.toBattle, .pass, .pass, .attack i none, .pass, .pass, .pass, .pass];
    let n := [Action.summon 0 [], .pass, .pass];
    let a := [angelTrumpeter, mrVolcano, hyo].map (·.toMonster);
    let f := [angelTrumpeter.toMonster, mrVolcano.toMonster, hyo.toMonster .faceDown];
    let x := [angelTrumpeter, mrVolcano, axeRaider, geminiElf].map (·.toMonster);
    let c := special cloudcastle.toMonster .extra;
    [see (s a [] []) (e 0 ++ k 0), see (s a [] []) (e 0 ++ k 2), see (s a [] []) (e 1),
      see (s a [] [axeRaider]) (e 0 ++ n ++ k 3), see (s f [] []) (e 0 ++ [.changePosition 0, .pass, .pass] ++ k 0),
      see (s a [] [monsterReborn]) (e 0 ++ [.activate 0 (some (.grave .mine 0)), .pass, .pass] ++ k 3),
      see (s x [] []) (e 0 ++ [.extraSummon 0 [0, 1] false .main, .pass, .pass] ++ k 2),
      see (s [c, hyo.toMonster] [] [axeRaider, forbiddenChalice])
        (n ++ [.activate 0 (some (.monster .mine 0)), .pass, .pass] ++ k 2),
      see (s [c, hyo.toMonster] [] [axeRaider]) (n ++ k 2)] =
    [some (["冰", "浮鵺城", "暗黑魔龙"], 7200), some (["冰", "浮鵺城", "暗黑魔龙"], 4800), none, none, some (["冰", "浮鵺城",
      "暗黑魔龙"], 7200), none, some (["浮鵺城", "暗黑魔龙", "No.50 黑玉米号"], 5900), some (["浮鵺城", "冰", "巨斧袭击者"], 6300),
      none] := by decide +kernel

/-- 对方场上的浮鵺城也一样限制自己这回合召唤的怪兽。结果是（自己的怪兽，自己的基本分） -/
theorem puzzle707_foe_rules :
    let s := fun (m : List Monster) (h : List Card) => State.setup { monsters := m, hand := h }
      { monsters := [special (cloudcastle.toMonster .defense) .extra], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters.map (·.name), t.me.lp);
    let k := fun i => [Action.toBattle, .pass, .pass, .attack i (some 0), .pass, .pass, .pass, .pass];
    let n := [Action.summon 0 [], .pass, .pass];
    [see (s [axeRaider.toMonster] [geminiElf]) (n ++ k 0), see (s [axeRaider.toMonster] [geminiElf]) (n ++ k 1)] =
    [some (["巨斧袭击者", "双生精灵"], 6700), none] := by decide +kernel

/-- 废铁哥布林（Scrap Goblin）· 地属性 · 兽战士族 · 3 星 · 攻 0 / 守 500 · 调整 · 效果怪兽 · 密码 83135907

不会被战斗破坏；表侧守备表示的这张卡成为攻击对象的战斗阶段结束时，这张卡破坏；被「废铁」卡的效果破坏送去墓地时，可以把自己墓地 1 只「废铁哥布林」以外的「废铁」怪兽加入手卡。

导入不了（战斗阶段结束时的效果），这里只写数值和「不会被战斗破坏」：废铁奇美拉要从墓地把「废铁」调整特殊召唤。 -/
def scrapGoblin : Card :=
  { name := "废铁哥布林",
    kind := .monster { level := 3, atk := 0, dfn := 500, race := .beastWarrior, attr := .earth, tuner := true,
                       battleProof := some {} },
    series := ["Scrap"] }

/-- **作为同调素材的限制**（废铁奇美拉）：只能用于「废铁」怪兽的同调召唤，另外的素材也必须全部是「废铁」怪兽；召唤成功时把墓地 1 只「废铁」调整特殊召唤，不是调整的废铁搜索鸟不行 -/
theorem puzzle707_scrap_rules :
    let s := fun (m : List Monster) (h : List Card) => State.setup
      { monsters := m, hand := h, grave := [scrapGoblin, scrapSearcher],
        extra := [scrapArchfiend, gaiaKnightTheForceOfEarth] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let n := fun i => [Action.summon 0 [], .trigger 0 (some (.grave .mine i)), .pass, .pass];
    let e := fun i => [Action.extraSummon i [0, 1] false .main, .pass, .pass];
    let c := scrapChimera.toMonster;
    let g := scrapGoblin.toMonster;
    let x := axeRaider.toMonster;
    [see (s [] [scrapChimera]) (n 0), see (s [] [scrapChimera]) (n 1), see (s [] [scrapChimera]) (n 0 ++ e 0),
      see (s [darkResonator.toMonster, c] []) (e 0), see (s [darkResonator.toMonster, x] []) (e 0),
      see (s [g, x] []) (e 0), see (s [galaxySerpent.toMonster, c] []) (e 1),
      see (s [galaxySerpent.toMonster, x] []) (e 1)] =
    [some ["废铁奇美拉", "废铁哥布林"], none, some ["废铁死亡恶魔"], none, some ["废铁死亡恶魔"], some ["废铁死亡恶魔"], none,
      some ["大地之骑士 盖亚骑士"]] := by decide +kernel

/-- XX-剑士 波加特骑士：只能用于「X-剑士」怪兽的同调召唤；召唤时从手卡把 1 只 4 星以下的「X-剑士」怪兽特殊召唤（6 星的 XX-剑士 福特罗尔、巨斧袭击者不行）。
救世龙只能用于「救世」怪兽的同调召唤，同样 1 星的炎狱护卫龙没有限制 -/
theorem puzzle707_saber_rules :
    let s := fun (m : List Monster) (h : List Card) => State.setup
      { monsters := m, hand := h, extra := [xSaberWayne, armadesKeeperOfBoundaries] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let n := fun i => [Action.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand i false))];
    let e := fun i => [Action.extraSummon i [0, 1] false .main, .pass, .pass];
    let b := xXSaberBoggartKnight;
    let h := [b, xSaberAnuPiranha, xXSaberFaultroll, axeRaider];
    let p := xSaberPalomuro.toMonster;
    [see (s [] h) (n 0), see (s [] h) (n 1), see (s [] h) (n 2), see (s [p, b.toMonster] []) (e 0),
      see (s [p, b.toMonster] []) (e 1), see (s [p, axeRaider.toMonster] []) (e 1),
      see (s [majesticDragon.toMonster, axeRaider.toMonster] []) (e 1),
      see (s [flamvellGuard.toMonster, axeRaider.toMonster] []) (e 1)] =
    [some ["XX-剑士 波加特骑士", "X-剑士 安娜佩瑞拉"], none, none, some ["X-剑士 韦恩"], none, some ["幻层守护者 阿玛迪斯"], none,
      some ["幻层守护者 阿玛迪斯"]] := by decide +kernel

/-- 炎星师-张天：召唤成功时把墓地 1 只守备力 200 以下的 3 星炎属性怪兽守备表示特殊召唤，这回合只有兽战士族怪兽可以攻击；不发动的话都可以。先攻击、在主要阶段 2 发动没有问题。
只能用于兽战士族怪兽的同调召唤（天狼王 苍狼星可以，大地之骑士 盖亚骑士不行）。结果是（怪兽和表示形式，对手的基本分） -/
theorem puzzle707_spirit_rules :
    let s := fun (m : List Monster) (h : List Card) => State.setup
      { monsters := m, hand := h, grave := [brotherhoodOfTheFireFistSpirit, hyo],
        extra := [celestialWolfLordBlueSirius, gaiaKnightTheForceOfEarth] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos), t.opp.lp);
    let p := brotherhoodOfTheFireFistSpirit;
    let n := fun i => [Action.summon 0 [], .trigger 0 (some (.grave .mine i)), .pass, .pass];
    let k := fun i => [Action.toBattle, .pass, .pass, .attack i none, .pass, .pass, .pass, .pass];
    let e := fun i => [Action.extraSummon i [0, 1] false .main, .pass, .pass];
    let m := [battleOx.toMonster, axeRaider.toMonster];
    [see (s m [p]) (n 0 ++ k 0), see (s m [p]) (n 0 ++ k 1), see (s m [p]) (n 1),
      see (s m [p]) ([.summon 0 [], .pass, .pass, .pass] ++ k 1), see (s m [p]) (k 1 ++ [.toMain2] ++ n 0),
      see (s [p.toMonster, hyo.toMonster] []) (e 0), see (s [p.toMonster, hyo.toMonster] []) (e 1)] =
    [some ([("牛头人", .attack), ("巨斧袭击者", .attack), ("炎星师-张天", .attack), ("炎星师-张天", .defense)], 6300), none, none,
      some ([("牛头人", .attack), ("巨斧袭击者", .attack), ("炎星师-张天", .attack)], 6300), some ([("牛头人", .attack),
      ("巨斧袭击者", .attack), ("炎星师-张天", .attack), ("炎星师-张天", .defense)], 6300), some ([("天狼王 苍狼星", .attack)],
      8000), none] := by decide +kernel

/-- 黑羽-上弦之灭弓鸟只能用于「黑羽」怪兽的同调召唤；黑羽-东云之东风只有特殊召唤的不能作为同调素材，通常召唤的可以 -/
theorem puzzle707_blackwing_rules :
    let s := fun (m : List Monster) (h : List Card) => State.setup
      { monsters := m, hand := h, grave := [blackwingKochiTheDaybreak],
        extra := [blackwingArmedWing, gaiaKnightTheForceOfEarth, scrapArchfiend] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    let e := fun i => [Action.extraSummon i [0, 1] false .main, .pass, .pass];
    let p := [blackwingPinakiTheWaxingMoon.toMonster, hyo.toMonster];
    let h := [hyo.toMonster];
    [see (s p []) (e 0), see (s p []) (e 1), see (s [darkResonator.toMonster, hyo.toMonster] []) (e 1),
      see (s h [monsterReborn]) ([.activate 0 (some (.grave .mine 0)), .pass, .pass] ++ e 2),
      see (s h [blackwingKochiTheDaybreak]) ([.summon 0 [], .pass, .pass] ++ e 2)] =
    [some ["黑羽-兵翼鸦"], none, some ["大地之骑士 盖亚骑士"], none, some ["废铁死亡恶魔"]] := by decide +kernel

/-- 英豪挑战者 双长枪兵：召唤成功时从手卡·墓地把另一只守备表示特殊召唤，不能攻击表示；作超量素材只能用于战士族怪兽（机甲忍者 刃心可以，No.50 黑玉米号不行），不能作为同调素材。
结果是（怪兽，表示形式） -/
theorem puzzle707_lance_rules :
    let s := fun (m : List Monster) (h : List Card) => State.setup
      { monsters := m, hand := h, grave := [heroicChallengerDoubleLance],
        extra := [bladeArmorNinja, number50BlackshipOfCorn, gaiaKnightTheForceOfEarth] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map fun m => (m.name, m.pos);
    let d := heroicChallengerDoubleLance;
    let n := fun x => [Action.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some x)];
    let e := fun i => [Action.extraSummon i [0, 1] false .main, .pass, .pass];
    [see (s [] [d, d]) (n (.hand 0 true)), see (s [] [d, d]) (n (.gy 0 true)), see (s [] [d, d]) (n (.gy 0 false)),
      see (s [] [d]) (n (.gy 0 true) ++ e 0), see (s [] [d]) (n (.gy 0 true) ++ e 1),
      see (s [axeRaider.toMonster, geminiElf.toMonster] []) (e 1),
      see (s [galaxySerpent.toMonster, d.toMonster] []) (e 2)] =
    [some [("英豪挑战者 双长枪兵", .attack), ("英豪挑战者 双长枪兵", .defense)], some [("英豪挑战者 双长枪兵", .attack), ("英豪挑战者 双长枪兵",
      .defense)], none, some [("机甲忍者 刃心", .attack)], none, some [("No.50 黑玉米号", .attack)], none] := by decide +kernel

/-- 诅咒之吸血鬼（Vampire's Curse）· 暗属性 · 不死族 · 6 星 · 攻 2000 / 守 800 · 效果怪兽 · 密码 34294855

被战斗破坏送去墓地时，可以支付 500 基本分，在下个回合的准备阶段特殊召唤，攻击力上升 500。

导入不了（下个回合的准备阶段的效果），这里只写数值：影之吸血鬼从卡组特殊召唤它。 -/
def vampiresCurse : Card :=
  { name := "诅咒之吸血鬼",
    kind := .monster { level := 6, atk := 2000, dfn := 800, race := .zombie, attr := .dark },
    series := ["Vampire"] }

/-- 影之吸血鬼：召唤成功时从手卡·卡组把 1 只别的暗属性「吸血鬼」怪兽特殊召唤，这回合只有那只怪兽可以攻击；它和垃圾王作超量素材都只能用于暗属性怪兽，火山先生和诅咒之龙没有限制。
垃圾王支付 2000 基本分特殊召唤，不够的话不行。结果是（怪兽，自己的基本分，对手的基本分） -/
theorem puzzle707_vampire_rules :
    let s := fun (lp : Nat) (m : List Monster) (h : List Card) => State.setup
      { lp, monsters := m, hand := h, deck := [vampiresCurse, shadowVampire, dragonZombie],
        extra := [adreusKeeperOfArmageddon, number12CrimsonShadowArmorNinja] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.me.monsters.map (·.name), t.me.lp, t.opp.lp);
    let v := shadowVampire;
    let n := fun i => [Action.summon 0 [0], .trigger 0 none, .pass, .pass, .choose (some (.deck i false))];
    let k := fun i => [Action.toBattle, .pass, .pass, .attack i none, .pass, .pass, .pass, .pass];
    let e := fun i => [Action.extraSummon i [0, 1] false .main, .pass, .pass];
    let m := [hyo.toMonster, axeRaider.toMonster];
    let p := [Action.proc 0 false [], .pass, .pass];
    [see (s 8000 m [v]) (n 0 ++ k 2), see (s 8000 m [v]) (n 0 ++ k 1), see (s 8000 m [v]) (n 0 ++ k 0),
      see (s 8000 m [v]) (n 1), see (s 8000 m [v]) (n 2),
      see (s 8000 [v.toMonster, curseOfDragon.toMonster] []) (e 0),
      see (s 8000 [v.toMonster, curseOfDragon.toMonster] []) (e 1),
      see (s 8000 [garbageLord.toMonster, curseOfDragon.toMonster] []) (e 1),
      see (s 8000 [garbageLord.toMonster, curseOfDragon.toMonster] []) (e 0),
      see (s 8000 [mrVolcano.toMonster, curseOfDragon.toMonster] []) (e 1),
      see (s 8000 [] [garbageLord]) p, see (s 1900 [] [garbageLord]) p] =
    [some (["巨斧袭击者", "影之吸血鬼", "诅咒之吸血鬼"], 8000, 6000), none, none, none, none, some (["终焉守护者 阿德琉斯"], 8000, 8000),
      none, none, some (["终焉守护者 阿德琉斯"], 8000, 8000), some (["No.12 机甲忍者 红影"], 8000, 8000), some (["垃圾王"], 6000,
      8000), none] := by decide +kernel

/-! ## 残局 708：神影依·拿非利

自己场上有冰霜腕龙（攻 2600），手卡有融合、影依兽（被效果送去墓地的话抽 1 张卡）和电子龙，卡组最上面是火球（500 伤害），下面是另一只影依兽，额外卡组有神影依·拿非利（攻 2800；和特殊召唤的
怪兽战斗的伤害步骤开始时把那只怪兽破坏）；对手场上有特殊召唤的青眼白龙（攻 3000），基本分 3100。

融合素材的影依兽抽到火球；神影依·拿非利破坏青眼白龙，冰霜腕龙直接攻击：500 + 2600。 -/

def puzzle708 (lp : Nat) : State :=
  State.setup { monsters := [frostosaurus.toMonster], hand := [polymerization, shaddollBeast, cyberDragon],
                deck := [hinotama, shaddollBeast], extra := [elShaddollConstruct] }
    { lp, monsters := [special blueEyesWhiteDragon.toMonster] }

theorem puzzle708_line :
    (puzzle708 3100).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)),
      .pass, .trigger 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle708_wins : (puzzle708 3100).Wins := by win_search

theorem puzzle708_lp3101 : ¬ (puzzle708 3101).Wins := by no_win_search

/-- 神影依·拿非利：要 1 只「影依」怪兽和 1 只光属性怪兽；特殊召唤的场合从卡组把 1 张「影依」卡（魔法卡也可以，冰不行）送去墓地，送去的影依刺猬再把影依兽加入手卡；
和特殊召唤的怪兽（里侧表示的也算）战斗的伤害步骤开始时把它破坏，双生精灵是通常召唤的，没有；被送去墓地的场合把墓地 1 张「影依」魔法·陷阱卡加入手卡，怪兽不行。
结果是（自己的怪兽，对手的怪兽，自己的手卡，墓地） -/
theorem puzzle708_rules :
    let s := fun (m o : List Monster) (h g : List Card) => State.setup
      { monsters := m, hand := h, grave := g, deck := [shaddollHedgehog, elShaddollFusion, hyo, shaddollBeast],
        extra := [elShaddollConstruct] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand, t.me.grave].map fun l =>
        l.map (·.name);
    let h := [polymerization, shaddollBeast, dunamesDarkWitch, axeRaider];
    let f := fun l => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 l [] false .main))];
    let d := fun i => [Action.trigger 0 none, .pass, .pass, .pass, .choose (some (.deck i false))];
    let k := fun i => [Action.toBattle, .pass, .pass, .attack 0 (some i), .pass, .pass];
    let c := special elShaddollConstruct.toMonster .extra;
    let o := [special blueEyesWhiteDragon.toMonster, geminiElf.toMonster,
      special (frostosaurus.toMonster .faceDown) .grave];
    let t := [Action.trigger 0 none, .pass, .pass];
    let b := [Action.activate 0 none, .pass, .pass];
    let g := [elShaddollFusion, shaddollHedgehog];
    [see (s [] [] h []) (f [0, 1] ++ d 1), see (s [] [] h []) (f [0, 1] ++ d 2), see (s [] [] h []) (f [1, 2]),
      see (s [] [] h []) (f [0, 1] ++ d 0 ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 2 false))]),
      see (s [c] o [] []) (k 0 ++ t), see (s [c] o [] []) (k 1 ++ t), see (s [c] o [] []) (k 1 ++ [.pass, .pass]),
      see (s [c] o [] []) (k 2 ++ t),
      see (s [c] [] [darkHole] g) (b ++ [.trigger 0 (some (.grave .mine 0)), .pass, .pass]),
      see (s [c] [] [darkHole] g) (b ++ [.trigger 0 (some (.grave .mine 1)), .pass, .pass])] =
    [some [["神影依·拿非利"], [], ["巨斧袭击者"], ["影依兽", "神力女武神", "融合", "与神之假身的接触"]], none, none, some [["神影依·拿非利"], [],
      ["巨斧袭击者", "影依兽"], ["影依兽", "神力女武神", "融合", "影依刺猬"]], some [["神影依·拿非利"], ["双生精灵", "冰霜腕龙"], [], []], none,
      some [["神影依·拿非利"], ["青眼白龙", "冰霜腕龙"], [], []], some [["神影依·拿非利"], ["青眼白龙", "双生精灵"], [], []], some [[], [],
      ["与神之假身的接触"], ["影依刺猬", "神影依·拿非利", "黑洞"]], none] := by decide +kernel

/-! ## 残局 709：王战之咒 伐拉

自己手卡有王战之咒 伐拉（攻 2500；把 1 张别的「王战」手卡送去墓地特殊召唤自己；特殊召唤成功的场合从手卡·墓地把 1 只别的「王战」怪兽特殊召唤）、轰界王战 哈尔王（攻 3000）、
突进和巨斧袭击者（攻 1700）；对手场上有青眼白龙（攻 3000），基本分 4900。

代价和特殊召唤的是同一张轰界王战 哈尔王，让它和青眼白龙同归于尽：2500 + 2400。 -/

/-- 轰界王战 哈尔王（Harr, Generaider Boss of Storms）· 暗属性 · 魔法师族 · 9 星 · 攻 3000 / 守 3000 · 效果怪兽 · 密码 68199168

自己场上只能有 1 只表侧表示；对方在抽卡阶段以外从卡组把卡加入手卡的场合，1 回合 1 次，可以让对方选自己手卡·场上 1 只怪兽送去墓地；
魔法·陷阱·怪兽的效果发动时，可以把自己 2 只「王战」怪兽·魔法师族怪兽解放，那个发动无效并破坏。

导入不了（两个即时效果），这里只写数值和「场上只能有 1 张」：王战之咒 伐拉要「王战」卡做代价和特殊召唤的对象。 -/
def harrGeneraiderBossOfStorms : Card :=
  { name := "轰界王战 哈尔王",
    kind := .monster { level := 9, atk := 3000, dfn := 3000, race := .spellcaster, attr := .dark, sole := .own },
    series := ["Generaider"] }

def puzzle709 (lp : Nat) : State :=
  State.setup { hand := [valaSeidhrOfTheGeneraiderBosses, harrGeneraiderBossOfStorms, rushRecklessly, axeRaider] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle709_line :
    (puzzle709 4900).isLethal [.summon 3 [], .pass, .pass, .activate 2 (some (.monster .mine 0)), .pass, .pass,
      .rise false 0 none [0], .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.gy 1 false)),
      .toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle709_wins : (puzzle709 4900).Wins := by win_search

theorem puzzle709_lp4901 : ¬ (puzzle709 4901).Wins := by no_win_search

/-- 王战之咒 伐拉：在手卡、在墓地都可以把自己特殊召唤，代价要别的「王战」手卡，自己场上有表侧表示的伐拉的话不行；特殊召唤成功的场合再从手卡·墓地把 1 只别的「王战」怪兽特殊召唤，
伐拉不行，自己场上已经有轰界王战 哈尔王的话也不行。这样特殊召唤的它离场的场合除外，死者苏生叫出来的去墓地；两个效果 1 回合各 1 次，另一只也不行。
结果是（怪兽，手卡，墓地，除外的卡） -/
theorem puzzle709_rules :
    let s := fun (m : List Monster) (h g : List Card) => State.setup { monsters := m, hand := h, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.hand, t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let v := valaSeidhrOfTheGeneraiderBosses;
    let b := harrGeneraiderBossOfStorms;
    let r := fun g i => [Action.rise g 0 none [i], .pass, .pass];
    let t := fun x => [Action.trigger 0 none, .pass, .pass, .choose (some x)];
    let e := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    [see (s [] [v, b, axeRaider] []) (r false 0 ++ t (.gy 0 false)), see (s [] [v, b, axeRaider] []) (r false 1),
      see (s [] [v, b, b] []) (r false 0 ++ t (.hand 0 true)), see (s [] [b] [v]) (r true 0 ++ t (.gy 0 false)),
      see (s [] [v, v] []) (r false 0 ++ [.trigger 0 none]),
      see (s [v.toMonster] [v, b] []) (r false 0), see (s [v.toMonster .faceDown] [v, b] []) (r false 0),
      see (s [] [monsterReborn, b] [v]) (e ++ t (.hand 0 false)),
      see (s [b.toMonster] [v, b] []) (r false 0 ++ [.trigger 0 none]),
      see (s [] [v, b, darkHole] []) (r false 0 ++ [.pass, .pass, .pass, .activate 0 none, .pass, .pass]),
      see (s [] [monsterReborn, b, darkHole] [v]) (e ++ [.pass, .pass, .pass, .activate 1 none, .pass, .pass]),
      see (s [] [v, v, b, b, darkHole] [])
        (r false 1 ++ [.pass, .pass, .pass, .activate 2 none, .pass, .pass] ++ r false 0)] =
    [some [["王战之咒 伐拉", "轰界王战 哈尔王"], ["巨斧袭击者"], [], []], none, some [["王战之咒 伐拉", "轰界王战 哈尔王"], [], ["轰界王战 哈尔王"],
      []], some [["王战之咒 伐拉", "轰界王战 哈尔王"], [], [], []], none, none, some [["王战之咒 伐拉", "王战之咒 伐拉"], [],
      ["轰界王战 哈尔王"], []], some [["王战之咒 伐拉", "轰界王战 哈尔王"], [], ["死者苏生"], []], none, some [[], [], ["轰界王战 哈尔王",
      "黑洞"], ["王战之咒 伐拉"]], some [[], ["轰界王战 哈尔王"], ["死者苏生", "王战之咒 伐拉", "黑洞"], []], none] := by decide +kernel

/-- 淘气仙星·曼珠诗华（Trickstar Lycoris）· 光属性 · 天使族 · 3 星 · 攻 1600 / 守 1200 · 效果怪兽 · 密码 35199656

可以把手卡的这张卡给对方看，以自己场上 1 只「淘气仙星」怪兽为对象，把这张卡特殊召唤，那只怪兽回到手卡（双方回合都可以）；每次卡加入对方的手卡，给与对方每张 200 伤害。

导入不了，这里只写数值：它给淘气仙星·蒂瓦丽迪丝做连接素材。 -/
def trickstarLycoris : Card :=
  { name := "淘气仙星·曼珠诗华",
    kind := .monster { level := 3, atk := 1600, dfn := 1200, race := .fairy, attr := .light },
    series := ["Trickstar"] }

/-- 淘气仙星·蒂瓦丽迪丝：素材要 2 只 3 星以下的「淘气仙星」怪兽，自己场上已经有 1 只的话不行；特殊召唤成功的场合可以给与 200 伤害，对方召唤·特殊召唤怪兽的话（必发）再给与 200 伤害，
自己召唤的没有。结果是（自己的怪兽，对手的怪兽，对手的基本分） -/
theorem puzzle709_trickstar_rules :
    let s := fun (m : List Monster) => State.setup
      { monsters := m, hand := [hyo], extra := [trickstarDivaridis], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { spellTraps := [callOfTheHaunted.toSet], grave := [axeRaider] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.opp.monsters.map (·.name), t.opp.lp);
    let m := [trickstarLycoris, trickstarLycoris, elementalHERONeos].map (·.toMonster);
    let e := fun l => Action.extraSummon 0 l false (.emz false);
    let d := special trickstarDivaridis.toMonster .extra;
    let t := [Action.trigger 0 none, .pass, .pass];
    let c := [Action.toBattle, .pass, .activateSet 0 (some (.grave .opp 0)), .pass, .pass];
    [see (s m) (e [0, 1] :: t), see (s m) [e [0, 1], .pass, .pass, .pass], see (s m) [e [0, 2]],
      see (s [d]) (c ++ t), see (s [d]) (Action.summon 0 [] :: t),
      see (s (d :: m)) [e [1, 2]]] =
    [some (["元素英雄 新宇侠", "淘气仙星·蒂瓦丽迪丝"], [], 7800), some (["元素英雄 新宇侠", "淘气仙星·蒂瓦丽迪丝"], [], 8000), none,
      some (["淘气仙星·蒂瓦丽迪丝"], ["巨斧袭击者"], 7800), none, none] := by decide +kernel

/-! ## 残局 710：黑炎弹

自己场上有真红眼黑龙（攻 2400），手卡有黑炎弹（给与对方真红眼黑龙的原本攻击力数值的伤害；这回合「真红眼黑龙」不能攻击）、融合和恶魔召唤，额外卡组有暗黑魔龙（攻 3200）；
对手场上有宇宙女王（攻 2900），基本分 2700。

不能攻击的真红眼黑龙拿去融合，暗黑魔龙打倒宇宙女王：2400 + 300。 -/

def puzzle710 (lp : Nat) : State :=
  State.setup { monsters := [redEyesBlackDragon.toMonster], hand := [infernoFireBlast, polymerization, summonedSkull],
                extra := [blackSkullDragon] }
    { lp, monsters := [cosmoQueen.toMonster] }

theorem puzzle710_line :
    (puzzle710 2700).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 none, .pass,
      .pass, .choose (some (.fusion 0 [0] [0] false)), .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle710_wins : (puzzle710 2700).Wins := by win_search

theorem puzzle710_lp2701 : ¬ (puzzle710 2701).Wins := by no_win_search

/-- 黑炎弹：伤害是原本攻击力（突进加的 700 不算），巨斧袭击者、里侧表示的真红眼黑龙不能作对象；这回合所有的「真红眼黑龙」不能攻击，别的怪兽可以。这回合有「真红眼黑龙」攻击过的话
不能发动，那只已经被破坏、场上剩下的是另一只也一样；攻击过的是巨斧袭击者的话可以 -/
theorem puzzle710_rules :
    let s := fun (m o : List Monster) (h : List Card) => State.setup { monsters := m, hand := h }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.opp.monsters.map (·.name), t.opp.lp);
    let r := redEyesBlackDragon.toMonster;
    let x := axeRaider.toMonster;
    let g := blueEyesWhiteDragon.toMonster;
    let h := [infernoFireBlast];
    let b := fun i => [Action.activate 0 (some (.monster .mine i)), .pass, .pass];
    let k := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass, .pass, .pass];
    let c := [Action.activate 1 (some (.monster .mine 0)), .pass, .pass];
    [see (s [r, x] [] h) (b 0 ++ k 1 none), see (s [r, x] [] h) (b 0 ++ k 0 none), see (s [r, x] [] h) (b 1),
      see (s [redEyesBlackDragon.toMonster .faceDown] [] h) (b 0),
      see (s [r] [] [infernoFireBlast, rushRecklessly]) (c ++ b 0),
      see (s [r, r] [g] h) (k 0 (some 0) ++ [.toMain2] ++ b 0),
      see (s [x, r] [g] h) (k 0 (some 0) ++ [.toMain2] ++ b 0),
      see (s [r, x] [g] h) (k 1 (some 0) ++ [.toMain2] ++ b 0)] =
    [some (["真红眼黑龙", "巨斧袭击者"], [], 3900), none, none, none, some (["真红眼黑龙"], [], 5600), none, some (["真红眼黑龙"],
      ["青眼白龙"], 5600), some (["真红眼黑龙"], ["青眼白龙"], 5600)] := by decide +kernel

/-- 毁灭之爆裂疾风弹：自己场上有青眼白龙才能发动，对方的怪兽全部破坏，里侧表示的也一样，这回合青眼白龙不能攻击、攻击过的话不能发动。
不幸：给与对方表侧表示的怪兽的原本攻击力一半的伤害，这回合自己的怪兽都不能攻击，已经有怪兽攻击过的话不能发动（那只不在场上了也一样），里侧表示的、自己的怪兽不行 -/
theorem puzzle710_burst_rules :
    let s := fun (m : List Monster) (h : List Card) => State.setup { monsters := m, hand := h }
      { monsters := [cosmoQueen.toMonster, darkMagician.toMonster .faceDown, hyo.toMonster .defense],
        spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.opp.monsters.map (·.name), t.opp.lp);
    let g := blueEyesWhiteDragon.toMonster;
    let x := axeRaider.toMonster;
    let h := [burstStreamOfDestruction];
    let b := [Action.activate 0 none, .pass, .pass];
    let k := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass, .pass, .pass];
    [see (s [g, x] h) (b ++ k 1 none), see (s [g, x] h) (b ++ k 0 none), see (s [x] h) b,
      see (s [g, x] h) (k 0 (some 0) ++ [.toMain2] ++ b), see (s [g, x] h) (k 1 (some 0) ++ [.toMain2] ++ b),
      see (s [g, x] [misfortune]) (.activate 0 (some (.monster .opp 0)) :: .pass :: .pass :: k 1 (some 2)),
      see (s [g, x] [misfortune]) [.activate 0 (some (.monster .opp 0)), .pass, .pass],
      see (s [g, x] [misfortune]) [.activate 0 (some (.monster .opp 1))],
      see (s [g, x] [misfortune]) [.activate 0 (some (.monster .mine 0))],
      see (s [x, g] [misfortune]) (k 0 (some 0) ++ [.toMain2, .activate 0 (some (.monster .opp 0))])] =
    [some (["青眼白龙", "巨斧袭击者"], [], 6300), none, none, none, some (["青眼白龙"], [], 8000), none, some (["青眼白龙",
      "巨斧袭击者"], ["宇宙女王", "黑魔术师", "冰"], 6550), none, none, none] := by decide +kernel

/-- 无力的证明：自己场上有表侧表示的 7 星以上的怪兽才能发动（超量怪兽没有等级，不行），对方表侧表示的 5 星以下的怪兽全部破坏，里侧表示的、超量怪兽不会；这回合自己的怪兽都不能攻击，
攻击过的话不能发动 -/
theorem puzzle710_proof_rules :
    let s := fun (m : List Monster) => State.setup { monsters := m, spellTraps := [proofOfPowerlessness.toSet] }
      { monsters := [mrVolcano.toMonster, cosmoQueen.toMonster, hyo.toMonster .faceDown,
          special leviairTheSeaDragon.toMonster .extra], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.opp.monsters.map (·.name), t.opp.lp);
    let g := blueEyesWhiteDragon.toMonster;
    let x := axeRaider.toMonster;
    let b := [Action.activateSet 0 none, .pass, .pass];
    let k := fun i t => [Action.toBattle, .pass, .pass, .attack i (some t), .pass, .pass, .pass, .pass];
    [see (s [g, x]) b, see (s [g, x]) (b ++ k 0 0), see (s [g, x]) (k 0 1), see (s [x]) b,
      see (s [g, x]) (k 0 0 ++ [.toMain2] ++ b),
      see (s [special leviairTheSeaDragon.toMonster .extra]) b] =
    [some (["青眼白龙", "巨斧袭击者"], ["宇宙女王", "冰", "虚空海龙 利维艾尔"], 8000), none, some (["青眼白龙", "巨斧袭击者"], ["火山先生", "冰",
      "虚空海龙 利维艾尔"], 7900), none, none, none] := by decide +kernel

/-- 「这个效果发动的场合，这个回合这张卡不能攻击」：火山利刃（500 伤害）、火山重锤（自己墓地每有 1 只「火山」怪兽 200 伤害，没有的话不能发动）、天魔神 恩莱兹（把场上 1 只表侧表示的怪兽除外）、
食大食蚁兽蚁（代替攻击，把对方 1 张魔法·陷阱卡破坏），1 回合 1 次；别的怪兽可以攻击。结果是（自己的怪兽，对手的怪兽、除外的卡，对手的魔法陷阱卡的数量，对手的基本分） -/
theorem puzzle710_ignition_rules :
    let s := fun (m : List Monster) (g : List Card) => State.setup { monsters := m, grave := g }
      { monsters := [cosmoQueen.toMonster, darkMagician.toMonster .faceDown],
        spellTraps := [mysticalSpaceTyphoon.toSet, mirrorForce.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.banished].map fun l => l.map (·.name),
        t.opp.spellTraps.length, t.opp.lp);
    let i := fun r => [Action.ignite 0 [] r, .pass, .pass];
    let k := fun j => [Action.toBattle, .pass, .pass, .attack j (some 0), .pass, .pass];
    let x := axeRaider.toMonster;
    let v := volcanicSlicer.toMonster;
    let h := volcanicHammerer.toMonster;
    let e := skyScourgeEnrise.toMonster;
    let a := anteatereatingant.toMonster;
    let g := [volcanicRat, volcanicRocket, hyo];
    [see (s [v, x] []) (i none), see (s [v, x] []) (i none ++ k 0), see (s [v, x] []) (i none ++ k 1),
      see (s [v, x] []) (i none ++ i none), see (s [h] g) (i none), see (s [h] [hyo]) (i none),
      see (s [e] []) (i (some (.monster .opp 0)) ++ k 0), see (s [e] []) (i (some (.monster .opp 0))),
      see (s [e] []) (i (some (.monster .opp 1))),
      see (s [a] []) (i (some (.spellTrap .opp 1))), see (s [a] []) (i (some (.spellTrap .opp 1)) ++ k 0),
      see (s [a] []) (i (some (.monster .opp 0)))] =
    [some ([["火山利刃", "巨斧袭击者"], ["宇宙女王", "黑魔术师"], []], 2, 7500), none, some ([["火山利刃", "巨斧袭击者"], ["宇宙女王",
      "黑魔术师"], []], 2, 7500), none, some ([["火山重锤"], ["宇宙女王", "黑魔术师"], []], 2, 7600), none, none,
      some ([["天魔神 恩莱兹"], ["黑魔术师"], ["宇宙女王"]], 2, 8000), none, some ([["食大食蚁兽蚁"], ["宇宙女王", "黑魔术师"], []], 1,
      8000), none, none] := by decide +kernel

/-- 不能通常召唤的怪兽：天魔神 恩莱兹把墓地 3 只光属性天使族怪兽和 1 只暗属性恶魔族怪兽除外，少 1 只不行，解放 2 只怪兽也不行（青眼白龙可以）；食大食蚁兽蚁把自己场上 2 张魔法·陷阱卡送去墓地。
结果是（怪兽，墓地，除外的卡） -/
theorem puzzle710_nomi_rules :
    let s := fun (m : List Monster) (c : Card) (g : List Card) (t : List SetCard) => State.setup
      { monsters := m, hand := [c], grave := g, spellTraps := t } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let p := fun l => [Action.proc 0 false l, .pass, .pass];
    let e := skyScourgeEnrise;
    let a := anteatereatingant;
    let g := [dunamesDarkWitch, happyLover, dunamesDarkWitch, archfiendSoldier];
    let t := [mirrorForce.toSet, sakuretsuArmor.toSet, wasteland.toSet];
    let m := [hyo.toMonster, haniwa.toMonster];
    [see (s [] e g []) (p [0, 1, 2, 3]), see (s [] e (g.drop 1) []) (p [0, 1, 2]),
      see (s m e g []) [.summon 0 [0, 1], .pass, .pass],
      see (s m blueEyesWhiteDragon g []) [.summon 0 [0, 1], .pass, .pass],
      see (s [] a [] t) (p [1, 5]), see (s [] a [] t) (p [1]), see (s [] a [] [mirrorForce.toSet]) (p [1])] =
    [some [["天魔神 恩莱兹"], [], ["神力女武神", "幸福恋人", "神力女武神", "恶魔士兵"]], none, none, some [["青眼白龙"], ["神力女武神",
      "幸福恋人", "神力女武神", "恶魔士兵", "冰", "埴轮"], []], some [["食大食蚁兽蚁"], ["神圣防护罩 -反射镜力-", "炸裂装甲"], []], none,
      none] := by decide +kernel

/-- 熔岩裁决王：把墓地 1 只「熔岩」怪兽除外，给与 1000 伤害；这回合两只熔岩裁决王都不能攻击，攻击过的话不能发动。朱罗纪瓜巴龙战斗破坏怪兽时从卡组把 1 只攻击力 1700 以下的「朱罗纪」怪兽
特殊召唤，它这回合不能攻击。链·修理工战斗破坏怪兽给与 300 伤害；把墓地 1 只 4 星以下的别的「链」怪兽特殊召唤，用了的回合它自己不能攻击，攻击过的话不能发动。
结果是（怪兽，除外的卡的数量，对手的基本分） -/
theorem puzzle710_laval_rules :
    let s := fun (m o : List Monster) (g : List Card) => State.setup
      { monsters := m, grave := g, deck := [jurracIguanon, jurracAeolo, jurracTyrannus, axeRaider] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.banished.length, t.opp.lp);
    let l := lavalJudgmentLord.toMonster;
    let x := axeRaider.toMonster;
    let h := hyo.toMonster;
    let g := [lavalPhlogis, hyo, lavalLakesideLady];
    let i := fun c => [Action.ignite 0 [c] none, .pass, .pass];
    let k := fun i t => [Action.toBattle, .pass, .pass, .attack i t, .pass, .pass, .pass, .pass];
    let u := jurracGuaiba.toMonster;
    let c := ironChainRepairman.toMonster;
    let t := [Action.trigger 0 none, .pass, .pass];
    let d := fun i => [Action.choose (some (.deck i false))];
    let f := [ironChainBlaster, ironChainRepairman, hyo];
    let r := fun i => [Action.ignite 0 [] (some (.grave .mine i)), .pass, .pass];
    [see (s [l, x] [] g) (i 0 ++ k 1 none), see (s [l, x] [] g) (i 0 ++ k 0 none),
      see (s [l, l] [] g) (i 0 ++ k 1 none), see (s [l, x] [] g) (i 1),
      see (s [l, x] [h] g) (k 0 (some 0) ++ [.toMain2] ++ i 0),
      see (s [l, x] [h] g) (k 1 (some 0) ++ [.toMain2] ++ i 0),
      see (s [u] [h] []) (k 0 (some 0) ++ t ++ d 0), see (s [u] [h] []) (k 0 (some 0) ++ t ++ d 2),
      see (s [u] [h] []) (k 0 (some 0) ++ t ++ d 0 ++ [.attack 1 none]),
      see (s [c] [h] f) (k 0 (some 0) ++ t), see (s [c, x] [h] f) (r 0 ++ k 1 (some 0)),
      see (s [c] [h] f) (r 0 ++ k 0 (some 0)), see (s [c] [h] f) (r 1), see (s [c] [h] f) (r 2),
      see (s [c] [h] f) (k 0 (some 0) ++ t ++ [.toMain2] ++ r 0)] =
    [some (["熔岩裁决王", "巨斧袭击者"], 1, 5300), none, none, none, none, some (["熔岩裁决王", "巨斧袭击者"], 1, 6100),
      some (["朱罗纪瓜巴龙", "朱罗纪禽龙"], 0, 7100), none, none, some (["链·修理工"], 0, 6900), some (["链·修理工", "巨斧袭击者",
      "链·射击手"], 0, 7100), none, none, none, none] := by decide +kernel

/-- 六武众的师范被对方的效果（雷破、炸裂装甲）破坏的场合，把墓地 1 只「六武众」怪兽加入手卡，刚被破坏的它自己也可以，冰不行；自己的黑洞破坏的话没有。结果是（怪兽，手卡，墓地） -/
theorem puzzle710_shien_rules :
    let s := fun (m : List Monster) (h g : List Card) => State.setup { monsters := m, hand := h, grave := g }
      { monsters := [hyo.toMonster], spellTraps := [raigekiBreak.toSet, sakuretsuArmor.toSet], hand := [hyo] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.hand, t.me.grave].map fun l => l.map (·.name);
    let m := grandmasterOfTheSixSamurai.toMonster;
    let k := legendarySixSamuraiKageki;
    let t := fun i => [Action.trigger 0 (some (.grave .mine i)), .pass, .pass];
    let b := [Action.toBattle, .pass, .activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass];
    [see (s [m] [] [k, hyo]) (b ++ t 0), see (s [m] [] [hyo, k]) (b ++ t 2), see (s [m] [] [hyo]) (b ++ t 0),
      see (s [m] [darkHole] [k]) [.activate 0 none, .pass, .pass],
      see (s [m] [darkHole] [k]) [.activate 0 none, .pass, .pass, .trigger 0 (some (.grave .mine 0))],
      see (s [m, k.toMonster] [] [hyo]) ([.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 1 none,
        .pass, .pass] ++ t 1)] =
    [some [[], ["真六武众-阴鬼"], ["冰", "六武众的师范"]], some [[], ["六武众的师范"], ["冰", "真六武众-阴鬼"]], none, some [[], [],
      ["真六武众-阴鬼", "六武众的师范", "黑洞"]], none, some [["真六武众-阴鬼"], ["六武众的师范"], ["冰"]]] := by decide +kernel

/-- 炸弹先生（Blast Juggler）· 炎属性 · 机械族 · 3 星 · 攻 800 / 守 900 · 效果怪兽 · 密码 70138455

只有自己的准备阶段的效果（把自己解放，破坏 2 只表侧表示的攻击力 1000 以下的怪兽）。

准备阶段在模型里没有，这里只写数值：它是机械恐龙的融合素材。 -/
def blastJuggler : Card :=
  { name := "炸弹先生", kind := .monster { level := 3, atk := 800, dfn := 900, race := .machine, attr := .fire } }

/-- 暗黑魔龙要恶魔召唤和真红眼黑龙，里侧表示的也可以，恶魔士兵不行；机械恐龙要双头恐龙王和炸弹先生。结果是（怪兽，手卡，墓地） -/
theorem puzzle710_fusion_rules :
    let s := fun (m : List Monster) (h : List Card) => State.setup
      { monsters := m, hand := polymerization :: h, extra := [blackSkullDragon, cyberSaurus] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.hand, t.me.grave].map fun l => l.map (·.name);
    let f := fun e h m => [Action.activate 0 none, .pass, .pass, .choose (some (.fusion e h m false .main))];
    let r := twoHeadedKingRex;
    let j := blastJuggler;
    let k := redEyesBlackDragon;
    [see (s [] [summonedSkull, k]) (f 0 [0, 1] []), see (s [k.toMonster .faceDown] [summonedSkull]) (f 0 [0] [0]),
      see (s [] [archfiendSoldier, k]) (f 0 [0, 1] []), see (s [] [r, j]) (f 1 [0, 1] []),
      see (s [] [r, k, summonedSkull]) (f 1 [0, 1] [])] =
    [some [["暗黑魔龙"], [], ["恶魔召唤", "真红眼黑龙", "融合"]], some [["暗黑魔龙"], [], ["恶魔召唤", "真红眼黑龙", "融合"]], none,
      some [["机械恐龙"], [], ["双头恐龙王", "炸弹先生", "融合"]], none] := by decide +kernel

end YuGiOh.Puzzles
