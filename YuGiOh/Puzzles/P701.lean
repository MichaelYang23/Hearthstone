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

/-! ## 残局 711：重力击龙和巨刃斩龙

自己场上有重力击龙（攻 2400；把自己 1 张表侧表示的永续魔法卡送去墓地，破坏对方 1 只怪兽）、巨刃斩龙（攻 2400；同样的代价，破坏对方 1 张魔法·陷阱卡）、
勇气的旗印（自己的战斗阶段中自己的怪兽攻击力上升 200）和除虫网，手卡有枪管供给点（永续魔法，在这里没有用处）；对手场上有青眼白龙（攻 3000）和里侧表示的神圣防护罩 -反射镜力-，
基本分 5200。

先把枪管供给点发动出来，它和除虫网作代价，留下勇气的旗印：2600 + 2600。 -/

def puzzle711 (lp : Nat) : State :=
  State.setup { monsters := [graviCrushDragon.toMonster, magnaSlashDragon.toMonster], hand := [borrelSupplier],
                spellTraps := [faceUp bannerOfCourage, faceUp insectBarrier] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle711_line :
    (puzzle711 5200).isLethal [.activate 0 none, .pass, .pass, .ignite 0 [5] (some (.monster .opp 0)), .pass,
      .pass, .ignite 1 [5] (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle711_wins : (puzzle711 5200).Wins := by win_search

theorem puzzle711_lp5201 : ¬ (puzzle711 5201).Wins := by no_win_search

/-- 重力击龙、巨刃斩龙：代价是自己 1 张表侧表示的永续魔法卡，里侧表示的、场地魔法卡不行，一次也只能送 1 张；次数没有限制。对象只能是对方的卡，里侧表示的怪兽也可以。里侧表示的巨刃斩龙不能发动。
结果是（自己的魔法陷阱卡、墓地，对手的怪兽、魔法陷阱卡） -/
theorem puzzle711_rules :
    let s := fun (m : List Monster) (t : List SetCard) (o : List Monster) => State.setup
      { monsters := m, spellTraps := t, grave := [axeRaider] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet, sakuretsuArmor.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.spellTraps.map (·.card), t.me.grave, t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card)].map
        fun l => l.map (·.name);
    let a := fun k t => [Action.ignite 0 [k] (some t), .pass, .pass];
    let g := graviCrushDragon.toMonster;
    let m := magnaSlashDragon.toMonster;
    let b := faceUp bannerOfCourage;
    let i := faceUp insectBarrier;
    let o := [blueEyesWhiteDragon.toMonster, axeRaider.toMonster .faceDown];
    [see (s [g] [b] o) (a 1 (.monster .opp 0)), see (s [g] [b, i] o) (a 5 (.monster .opp 1)),
      see (s [g] [b, i] o) (a 1 (.monster .opp 0) ++ a 1 (.monster .opp 0)),
      see (s [g] [insectBarrier.toSet] o) (a 1 (.monster .opp 0)),
      see (s [g] [faceUp yami] o) (a 1 (.monster .opp 0)),
      see (s [g] [b, i] o) [.ignite 0 [1, 5] (some (.monster .opp 0))], see (s [g] [b] []) (a 1 (.monster .mine 0)),
      see (s [m] [b] o) (a 1 (.spellTrap .opp 1)), see (s [m] [b, i] o) (a 1 (.spellTrap .mine 0)),
      see (s [magnaSlashDragon.toMonster .faceDown] [b] o) (a 1 (.spellTrap .opp 1))] =
    [some [[], ["巨斧袭击者", "勇气的旗印"], ["巨斧袭击者"], ["旋风", "炸裂装甲"]], some [["勇气的旗印"], ["巨斧袭击者", "除虫网"], ["青眼白龙"],
      ["旋风", "炸裂装甲"]], some [[], ["巨斧袭击者", "勇气的旗印", "除虫网"], [], ["旋风", "炸裂装甲"]], none, none, none, none,
      some [[], ["巨斧袭击者", "勇气的旗印"], ["青眼白龙", "巨斧袭击者"], ["旋风"]], none, none] := by decide +kernel

/-- 代价是给对方看手卡 1 张卡：魔导弓士 拉穆尔看的要是「魔导书」魔法卡，手卡还要有 4 星以下的魔法师族怪兽；核成原始骑士看的要是「核成兽的钢核」，从卡组特殊召唤的不能是另一只核成原始骑士。
看过的卡留在手卡里；都是 1 回合 1 次。结果是（自己的手卡、怪兽、墓地） -/
theorem puzzle711_reveal_rules :
    let s := fun (h d : List Card) (m : List Monster) => State.setup { hand := h, deck := d, monsters := m }
      { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let a := fun k => [Action.ignite 0 [k] none, .pass, .pass];
    let h := fun j => [Action.choose (some (.hand j false))];
    let c := fun j => [Action.choose (some (.deck j false))];
    let l := amoresOfProphecy.toMonster;
    let u := koakiMeiruUrnight.toMonster;
    let i : Card := { name := "核成兽的钢核", kind := .spell .normal .nothing, series := ["Koa'ki Meiru"],
                      ifControl := [{ count := 99 }] };
    let g := [mysticalElf, spellbookOfSecrets, darkMagician, spellbookOfWisdom];
    let d := [koakiMeiruUrnight, koakiMeiruWall, koakiMeiruDrago, axeRaider];
    [see (s g [] [l]) (a 6 ++ h 0), see (s g [] [l]) (a 14 ++ h 0), see (s g [] [l]) (a 2),
      see (s g [] [l]) (a 6 ++ h 2),
      see (s [spellbookOfSecrets, darkMagician] [] [l]) (a 2), see (s (mysticalElf :: g) [] [l]) (a 10 ++ h 0 ++ a 6),
      see (s [i] d [u]) (a 2 ++ c 1), see (s [i] d [u]) (a 2 ++ c 0),
      see (s [axeRaider] d [u]) (a 2), see (s [i] d [u]) (a 2 ++ c 2 ++ a 2),
      see (s [i] [koakiMeiruUrnight, axeRaider] [u]) (a 2)] =
    [some [["奥义之魔导书", "黑魔术师", "律法之魔导书"], ["魔导弓士 拉穆尔", "圣精灵"], []], some [["奥义之魔导书", "黑魔术师", "律法之魔导书"],
      ["魔导弓士 拉穆尔", "圣精灵"], []], none, none, none, none, some [["核成兽的钢核"], ["核成原始骑士", "核成墙人"], []], none, none,
      none, none] := by decide +kernel

/-! ## 残局 712：海龙-泰达路斯

自己场上有海龙-泰达路斯（攻 2600；把自己场上表侧表示的「海」送去墓地，场上的其他卡全部破坏）和游击风筝（攻 1600；送去墓地的话给与 500 伤害），手卡有海和死者苏生；
对手场上有青眼白龙（攻 3000）、冰霜腕龙（攻 2600）和里侧表示的神圣防护罩 -反射镜力-，基本分 6100。

死者苏生留到最后，把对方墓地的青眼白龙特殊召唤：500 + 2600 + 3000。 -/

def puzzle712 (lp : Nat) : State :=
  State.setup { monsters := [leviaDragonDaedalus.toMonster, guerillaKite.toMonster], hand := [umi, monsterReborn] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, frostosaurus.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle712_line :
    (puzzle712 6100).isLethal [.activate 0 none, .pass, .pass, .ignite 0 [1] none, .pass, .pass,
      .trigger 0 none, .pass, .pass, .activate 0 (some (.grave .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle712_wins : (puzzle712 6100).Wins := by win_search

theorem puzzle712_lp6101 : ¬ (puzzle712 6101).Wins := by no_win_search

/-- 海龙-泰达路斯：除了它自己，双方场上的怪兽（里侧表示的也算）、魔法陷阱卡全部破坏；作代价的要是表侧表示的「海」，里侧表示的、别的场地魔法卡不行，手卡的也不行。
结果是（自己的怪兽、魔法陷阱卡、墓地，对手的怪兽、魔法陷阱卡） -/
theorem puzzle712_rules :
    let s := fun (m : List Monster) (h : List Card) (t : List SetCard) (o : List Monster) (q : List SetCard) =>
      State.setup { monsters := m, hand := h, spellTraps := t } { monsters := o, spellTraps := q };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.spellTraps.map (·.card), t.me.grave, t.opp.monsters.map (·.toCard),
        t.opp.spellTraps.map (·.card)].map fun l => l.map (·.name);
    let a := fun k => [Action.ignite 0 [k] none, .pass, .pass];
    let d := leviaDragonDaedalus.toMonster;
    let u := faceUp umi;
    let q := [mirrorForce.toSet, sakuretsuArmor.toSet];
    [see (s [d, axeRaider.toMonster] [] [oops.toSet, u] [blueEyesWhiteDragon.toMonster] q) (a 5),
      see (s [d] [umi] [] [blueEyesWhiteDragon.toMonster .faceDown] q) ([.activate 0 none, .pass, .pass] ++ a 1),
      see (s [d] [] [u] [] []) (a 1), see (s [d] [] [u] [] [mirrorForce.toSet]) (a 1),
      see (s [d] [] [umi.toSet] [axeRaider.toMonster] q) (a 1),
      see (s [d] [] [faceUp yami] [axeRaider.toMonster] q) (a 1),
      see (s [d] [umi] [] [axeRaider.toMonster] q) [.ignite 0 [2] none]] =
    [some [["海龙-泰达路斯"], [], ["海", "巨斧袭击者", "误爆"], [], []], some [["海龙-泰达路斯"], [], ["海"], [], []],
      some [["海龙-泰达路斯"], [], ["海"], [], []], some [["海龙-泰达路斯"], [], ["海"], [], []], none, none,
      none] := by decide +kernel

/-- 电子独角仙：代价是自己 1 张表侧表示的魔法·陷阱卡（场地魔法卡也可以，里侧表示的不行）；特殊召唤的要是墓地 4 星以下的昆虫族怪兽，守备表示。这个卡名的效果 1 回合只能用 1 次，
第二只电子独角仙也不行。结果是（怪兽和表示形式，自己的魔法陷阱卡、墓地） -/
theorem puzzle712_beetron_rules :
    let s := fun (m : List Monster) (t : List SetCard) (g : List Card) => State.setup
      { monsters := m, spellTraps := t, grave := g }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos), [t.me.spellTraps.map (·.card), t.me.grave].map fun l =>
        l.map (·.name));
    let a := fun (i k j : Nat) => [Action.ignite i [k] (some (.grave .mine j)), .pass, .pass];
    let b := beetron.toMonster;
    let g := [kuwagata, herculesBeetle, kwagarHercules, beetron, axeRaider];
    [see (s [b] [faceUp bannerOfCourage] g) (a 0 1 0), see (s [b] [faceUp yami] g) (a 0 1 3),
      see (s [b] [insectBarrier.toSet] g) (a 0 1 0), see (s [b] [faceUp bannerOfCourage] g) (a 0 1 1),
      see (s [b] [faceUp bannerOfCourage] g) (a 0 1 4),
      see (s [b, b] [faceUp bannerOfCourage, faceUp insectBarrier] g) (a 0 1 0 ++ a 1 1 3),
      see (s [b] [mysticalSpaceTyphoon.toSet, faceUp insectBarrier] g) (a 0 5 0)] =
    [some ([("电子独角仙", .attack), ("锹甲阿尔法", .defense)], [[], ["大力独角仙", "锹甲独角仙", "电子独角仙", "巨斧袭击者", "勇气的旗印"]]),
      some ([("电子独角仙", .attack), ("电子独角仙", .defense)], [[], ["锹甲阿尔法", "大力独角仙", "锹甲独角仙", "巨斧袭击者", "暗"]]), none,
      none, none, none, some ([("电子独角仙", .attack), ("锹甲阿尔法", .defense)], [["旋风"], ["大力独角仙", "锹甲独角仙", "电子独角仙",
      "巨斧袭击者", "除虫网"]])] := by decide +kernel

/-- 小蜜蜂解放自己和另一只表侧表示的昆虫族怪兽，抽 2 张卡（另一只小蜜蜂、里侧表示的都不行，卡组只有 1 张的话不能发动）。滑动触控王冠人：
支付 1000 基本分，场上要有另外 2 只表侧表示的电子界族怪兽，手卡要是 0 张。结果是（双方的基本分，自己的手卡、怪兽、墓地） -/
theorem puzzle712_bee_rules :
    let s := fun (h d : List Card) (m : List Monster) => State.setup { hand := h, deck := d, monsters := m }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name));
    let a := fun ts => [Action.ignite 0 ts none, .pass, .pass];
    let b := beeListSoldier.toMonster;
    let k := kuwagata.toMonster;
    let f := flickClown.toMonster;
    let c := draconnet.toMonster;
    let d := [hinotama, axeRaider, darkHole];
    [see (s [] d [b, k]) (a [0, 1]), see (s [] d [b, b]) (a [0, 1]), see (s [] d [b]) (a [0]),
      see (s [] d [b, kuwagata.toMonster .faceDown]) (a [0, 1]),
      see (s [] d [b, axeRaider.toMonster]) (a [0, 1]), see (s [] [hinotama] [b, k]) (a [0, 1]),
      see (s [] d [f, c, c]) (a []), see (s [] d [f, c]) (a []), see (s [hinotama] d [f, c, c]) (a []),
      see (s [] d [f, c, draconnet.toMonster .faceDown]) (a [])] =
    [some ([8000, 8000], [["火球", "巨斧袭击者"], [], ["小蜜蜂", "锹甲阿尔法"]]), none, none, none, none, none, some ([7000,
      8000], [["火球"], ["滑动触控王冠人", "网络小龙", "网络小龙"], []]), none, none, none] := by decide +kernel

/-- 奈芙提斯之凤凰神（密码 61441708）的替身：奈芙提斯之引导者从手卡·卡组特殊召唤它。

导入不了（准备阶段的效果），这里只写卡名和数值。 -/
def sacredPhoenixOfNephthys : Card :=
  { name := "奈芙提斯之凤凰神",
    kind := .monster { level := 8, atk := 2400, dfn := 1600, race := .wingedBeast, attr := .fire },
    series := ["Nephthys"] }

/-- 奈芙提斯之引导者：另一只怪兽里侧表示的也可以，但自己一定要解放；从手卡、卡组都可以特殊召唤，都没有的话不能发动。结果是（自己的手卡、卡组、怪兽、墓地） -/
theorem puzzle712_nephthys_rules :
    let s := fun (h d : List Card) (m : List Monster) => State.setup { hand := h, deck := d, monsters := m }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let a := fun ts => [Action.ignite 0 ts none, .pass, .pass];
    let n := handOfNephthys.toMonster;
    let x := axeRaider.toMonster;
    let p := sacredPhoenixOfNephthys;
    [see (s [hinotama] [hinotama, p] [n, x]) (a [0, 1] ++ [.choose (some (.deck 1 false))]),
      see (s [hinotama, p] [] [n, axeRaider.toMonster .faceDown]) (a [0, 1] ++ [.choose (some (.hand 1 false))]),
      see (s [p] [] [n]) (a [0]), see (s [] [hinotama] [n, x]) (a [0, 1]), see (s [p] [] [n, x, x]) (a [1, 2])] =
    [some [["火球"], ["火球"], ["奈芙提斯之凤凰神"], ["奈芙提斯之引导者", "巨斧袭击者"]], some [["火球"], [], ["奈芙提斯之凤凰神"], ["奈芙提斯之引导者",
      "巨斧袭击者"]], none, none, none] := by decide +kernel

/-! ## 残局 713：幻影英雄 仿生人

自己手卡有幻影英雄 仿生人（攻 1000；召唤成功的场合从卡组把 1 只「英雄」怪兽送去墓地；把墓地 1 只「英雄」怪兽除外，从卡组把「融合」加入手卡）、元素英雄 电光侠、元素英雄 黏土侠
和火球（500 伤害），卡组有融合和元素英雄 新宇侠，额外卡组有元素英雄 雷霆巨人（攻 2400；丢弃 1 张手卡，把原本攻击力比它低的 1 只怪兽破坏）；对手场上有鹰身女妖的宠物龙
（攻 2000；场上每有 1 只「鹰身女郎」攻击力上升 300）和鹰身女郎（攻 1300），基本分 2100。

火球不拿来给与伤害，丢弃它破坏鹰身女妖的宠物龙：1100 + 1000。 -/

def puzzle713 (lp : Nat) : State :=
  State.setup { hand := [visionHEROVyon, elementalHEROSparkman, elementalHEROClayman, hinotama],
                deck := [polymerization, elementalHERONeos], extra := [elementalHEROThunderGiant] }
    { lp, monsters := [harpiesPetDragon.toMonster, harpieLady.toMonster] }

theorem puzzle713_line :
    (puzzle713 2100).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false)), .activate 3 none, .pass, .pass,
      .choose (some (.fusion 0 [0, 1] [] false)), .ignite 1 [0] (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle713_wins : (puzzle713 2100).Wins := by win_search

theorem puzzle713_lp2101 : ¬ (puzzle713 2101).Wins := by no_win_search

/-- 幻影英雄 仿生人：召唤成功的场合从卡组送去墓地的要是「英雄」怪兽；除外的要是墓地的「英雄」怪兽，1 回合 1 次，卡组没有「融合」的话不能发动。结果是（自己的手卡、卡组、墓地、除外的卡） -/
theorem puzzle713_rules :
    let s := fun (h d g : List Card) (o : List Monster) => State.setup
      { hand := h, deck := d, grave := g, monsters := [axeRaider.toMonster] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let v := [Action.summon 0 []];
    let y := [Action.trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))];
    let c := fun k => [Action.ignite 1 [k] none, .pass, .pass, .choose (some (.deck 0 false))];
    let d := [polymerization, elementalHEROSparkman, axeRaider, polymerization];
    [see (s [visionHEROVyon] d [] []) (v ++ y), see (s [visionHEROVyon] d [] []) (v ++ y ++ c 0),
      see (s [visionHEROVyon] d [] []) (v ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 2 false))]),
      see (s [visionHEROVyon] d [axeRaider] []) (v ++ y ++ c 0),
      see (s [visionHEROVyon] d [visionHEROVyon] []) (v ++ y ++ c 0 ++ c 0),
      see (s [visionHEROVyon] [axeRaider, elementalHEROSparkman] [visionHEROVyon] [])
        (v ++ [.pass, .pass, .pass, .ignite 1 [0] none])] =
    [some [[], ["融合", "巨斧袭击者", "融合"], ["元素英雄 电光侠"], []], some [["融合"], ["巨斧袭击者", "融合"], [], ["元素英雄 电光侠"]], none,
      none, none, none] := by decide +kernel

/-- 元素英雄 雷霆巨人：比的是对象的**原本攻击力**（鹰身女妖的宠物龙现在是 2600，原本 2000）和它自己**现在的攻击力**，相同的不行，先用突进加 700 的话 3000 的也可以；对象可以是自己的怪兽，里侧表示的不行；
1 回合 1 次。发动之后被收缩减半的话，处理时再比一次，不破坏。结果是（自己的手卡、怪兽，对手的怪兽） -/
theorem puzzle713_giant_rules :
    let s := fun (h : List Card) (m o : List Monster) (q : List SetCard) => State.setup
      { hand := h, monsters := m } { monsters := o, spellTraps := q };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard)].map fun l => l.map (·.name);
    let a := fun (w : Side) i => [Action.ignite 0 [0] (some (.monster w i)), .pass, .pass];
    let t := elementalHEROThunderGiant.toMonster;
    let q := [mysticalSpaceTyphoon.toSet];
    let p := harpiesPetDragon.toMonster;
    let l := harpieLady.toMonster;
    let x := axeRaider.toMonster;
    [see (s [hinotama] [t] [p, l, l] q) (a .opp 0), see (s [hinotama, hinotama] [t] [p, l] q) (a .opp 0 ++ a .opp 0),
      see (s [hinotama] [t, x] [p, l] q) (a .mine 1),
      see (s [hinotama] [t, x] [axeRaider.toMonster .faceDown] q) (a .opp 0),
      see (s [hinotama] [t] [lusterDragon2.toMonster, x] q) (a .opp 0),
      see (s [rushRecklessly, hinotama] [t] [lusterDragon2.toMonster] q)
        ([.activate 0 (some (.monster .mine 0)), .pass, .pass] ++ a .opp 0),
      see (s [rushRecklessly, hinotama] [t] [blueEyesWhiteDragon.toMonster, x] q)
        ([.activate 0 (some (.monster .mine 0)), .pass, .pass] ++ a .opp 0),
      see (s [] [t] [x] q) [.ignite 0 [] (some (.monster .opp 0))],
      see (s [hinotama] [t] [gemKnightTourmaline.toMonster] [shrink.toSet])
        [.ignite 0 [0] (some (.monster .opp 0)), .activateSet 0 (some (.monster .mine 0)), .pass, .pass]] =
    [some [[], ["元素英雄 雷霆巨人"], ["鹰身女郎", "鹰身女郎"]], none, some [[], ["元素英雄 雷霆巨人"], ["鹰身女妖的宠物龙", "鹰身女郎"]], none,
      none, some [[], ["元素英雄 雷霆巨人"], []], some [[], ["元素英雄 雷霆巨人"], ["巨斧袭击者"]], none, some [[], ["元素英雄 雷霆巨人"],
      ["宝石骑士·黄碧"]]] := by decide +kernel

/-- 溟界的呼蛟（密码 23837054）的替身：溟界之滓-纳娅把它从卡组加入手卡。

导入不了（墓地的「溟界」怪兽有 8 种以上的话可以换一个效果），这里只写卡名和种类。 -/
def ogdoadicCalling : Card :=
  { name := "溟界的呼蛟", kind := .trap .normal .free .nothing, series := ["Ogdoadic"], ifControl := [{ count := 99 }] }

/-- 妒绝之咒眼（密码 6494106）的替身：咒眼之眷属 巴西利乌斯把它从卡组送去墓地。

导入不了（对象的数量看「太阴之咒眼」在不在场上），这里只写卡名和种类。 -/
def evilEyeDefeat : Card :=
  { name := "妒绝之咒眼", kind := .trap .normal .free .nothing, series := ["Evil Eye"], ifControl := [{ count := 99 }] }

/-- 溟界之滓-纳娅：从手卡送去墓地，把卡组 1 只爬虫类族·光属性怪兽送去墓地，和召唤成功时的效果 1 回合各 1 次。咒眼之眷属 巴西利乌斯：自己场上有表侧表示的「咒眼」怪兽的话从手卡特殊召唤，这个方法 1 回合 1 次；
从卡组送去墓地的要是「咒眼」魔法·陷阱卡，这个卡名的效果 1 回合 1 次。结果是（自己的手卡、卡组、怪兽、墓地） -/
theorem puzzle713_nauya_rules :
    let s := fun (h d : List Card) (m : List Monster) => State.setup { hand := h, deck := d, monsters := m }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let p := [Action.proc 0 false [], .pass, .pass];
    let a := fun i => [Action.ignite i [] none, .pass, .pass];
    let c := fun j => [Action.choose (some (.deck j false))];
    let t := [Action.trigger 0 none, .pass, .pass];
    let y := nauyaTheOgdoadicRemnant;
    let b := basiliusFamiliarOfTheEvilEye;
    let d := [ogdoadicCalling, evilEyeDefeat, wormTentacles, evilEyeDefeat];
    let e := [wormTentacles, axeRaider, alienAmmonite];
    let v := [Action.activate 0 none, .pass, .pass];
    [see (s [y] d []) ([.summon 0 []] ++ t ++ c 0), see (s [y] d []) ([.summon 0 []] ++ t ++ c 1),
      see (s [y, y] d []) ([.summon 0 []] ++ t ++ c 0 ++ v ++ c 1),
      see (s [b] d [b.toMonster]) (p ++ a 0 ++ c 1), see (s [b] d [b.toMonster]) (p ++ a 0 ++ c 1 ++ a 1),
      see (s [b, b] d [b.toMonster]) (p ++ p), see (s [b] d [b.toMonster .faceDown]) p,
      see (s [] [ogdoadicCalling] [b.toMonster]) (a 0), see (s [b] d []) p, see (s [y] e []) (v ++ c 0),
      see (s [y] e []) (v ++ c 1), see (s [y, y] e []) (v ++ c 0 ++ v)] =
    [some [["溟界的呼蛟"], ["妒绝之咒眼", "腾塔克尔斯异虫", "妒绝之咒眼"], ["溟界之滓-纳娅"], []], none, some [["溟界的呼蛟"], ["妒绝之咒眼",
      "妒绝之咒眼"], ["溟界之滓-纳娅"], ["溟界之滓-纳娅", "腾塔克尔斯异虫"]], some [[], ["溟界的呼蛟", "腾塔克尔斯异虫", "妒绝之咒眼"], ["咒眼之眷属 巴西利乌斯",
      "咒眼之眷属 巴西利乌斯"], ["妒绝之咒眼"]], none, none, none, none, none, some [[], ["巨斧袭击者", "外星菊石"], [], ["溟界之滓-纳娅",
      "腾塔克尔斯异虫"]], none, none] := by decide +kernel

/-! ## 残局 714：魔轰神 加尔巴斯

自己场上有魔轰神 加尔巴斯（攻 1500；丢弃 1 张手卡，把守备力不比它的攻击力高的对方 1 只怪兽破坏，次数没有限制），手卡有魔轰神 路里（攻 200；从手卡丢弃去墓地的话特殊召唤）
和魔轰神 葛琳萝（攻 1700；自己场上有「魔轰神」怪兽的话可以把它从手卡丢弃，从卡组把 1 只别的「魔轰神」怪兽加入手卡），卡组有另一只魔轰神 路里；对手场上有曼陀林草龙（攻 2500 / 守 1000）
和恶魔召唤（攻 2500 / 守 1200），基本分 1900。

不召唤魔轰神 葛琳萝，用它的效果换来第二只魔轰神 路里：1500 + 200 + 200。 -/

def puzzle714 (lp : Nat) : State :=
  State.setup { monsters := [fabledGallabas.toMonster], hand := [fabledLurrie, fabledGrimro], deck := [fabledLurrie] }
    { lp, monsters := [mandragon.toMonster, summonedSkull.toMonster] }

theorem puzzle714_line :
    (puzzle714 1900).isLethal [.activate 1 none, .pass, .pass, .choose (some (.deck 0 false)),
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .trigger 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle714_wins : (puzzle714 1900).Wins := by win_search

theorem puzzle714_lp1901 : ¬ (puzzle714 1901).Wins := by no_win_search

/-- 魔轰神 加尔巴斯：对象的**守备力**不能比它现在的攻击力高（用突进加 700 之后，守备力 1700 的也可以）；只能是对方表侧表示的怪兽，没有守备力的连接怪兽不行；次数没有限制。丢弃的魔轰神 路里照样特殊召唤。
结果是（自己的手卡、怪兽、墓地，对手的怪兽） -/
theorem puzzle714_rules :
    let s := fun (h : List Card) (m : Monster) (o : List Monster) => State.setup
      { hand := h, monsters := [m, axeRaider.toMonster] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.opp.monsters.map (·.toCard)].map fun l =>
        l.map (·.name);
    let a := fun (w : Side) k i => [Action.ignite 0 [k] (some (.monster w i)), .pass, .pass];
    let g := fabledGallabas.toMonster;
    let o := [frostosaurus.toMonster, mandragon.toMonster, darkfireSoldier1.toMonster];
    let l := [Action.trigger 0 none, .pass, .pass];
    let r := fun i => [Action.activate i (some (.monster .mine 0)), .pass, .pass];
    [see (s [fabledLurrie, hinotama] g o) (a .opp 0 1 ++ l),
      see (s [hinotama, hinotama] g o) (a .opp 0 1 ++ a .opp 0 1), see (s [hinotama] g o) (a .opp 0 0),
      see (s [rushRecklessly, hinotama] g o) (r 0 ++ a .opp 0 0), see (s [hinotama] g o) (a .mine 0 1),
      see (s [hinotama] g [axeRaider.toMonster .faceDown]) (a .opp 0 0),
      see (s [hinotama] g [{ trafficGhost.toMonster with zone := .emz false }]) (a .opp 0 0),
      see (s [hinotama] g [harpiesPetDragon.toMonster, kwagarHercules.toMonster .defense]) (a .opp 0 1),
      see (s [hinotama] g [sabersaurus.toMonster, angelTrumpeter.toMonster]) (a .opp 0 0)] =
    [some [["火球"], ["魔轰神 加尔巴斯", "巨斧袭击者", "魔轰神 路里"], [], ["冰霜腕龙", "燃烧士兵"]], some [[], ["魔轰神 加尔巴斯", "巨斧袭击者"],
      ["火球", "火球"], ["冰霜腕龙"]], none, some [[], ["魔轰神 加尔巴斯", "巨斧袭击者"], ["突进", "火球"], ["曼陀林草龙", "燃烧士兵"]], none,
      none, none, none, some [[], ["魔轰神 加尔巴斯", "巨斧袭击者"], ["火球"], ["曼陀罗天使号手"]]] := by decide +kernel

/-- 流浪勇者 弗里德：除外的要是墓地 2 只光属性怪兽；对象的攻击力要比它高（同样 1700 的不行），自己的怪兽也可以，里侧表示的不行；1 回合 1 次。结果是（自己的怪兽、墓地、除外的卡，对手的怪兽） -/
theorem puzzle714_freed_rules :
    let s := fun (g : List Card) (m o : List Monster) => State.setup
      { grave := g, monsters := freedTheBraveWanderer.toMonster :: m }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.grave, t.me.banished, t.opp.monsters.map (·.toCard)].map fun l =>
        l.map (·.name);
    let a := fun (w : Side) k i => [Action.ignite 0 k (some (.monster w i)), .pass, .pass];
    let g := [mysticalElf, axeRaider, galaxySerpent, cyberDragon, dunamesDarkWitch];
    let b := blueEyesWhiteDragon.toMonster;
    [see (s g [] [axeRaider.toMonster, b]) (a .opp [0, 2] 1), see (s g [] [axeRaider.toMonster, b]) (a .opp [0, 2] 0),
      see (s g [frostosaurus.toMonster] []) (a .mine [2, 3] 1),
      see (s g [] [b, b]) (a .opp [0, 2] 1 ++ a .opp [1, 2] 0),
      see (s g [] [b]) (a .opp [0, 1] 0), see (s g [] [b]) (a .opp [0] 0),
      see (s g [] [blueEyesWhiteDragon.toMonster .faceDown]) (a .opp [0, 2] 0)] =
    [some [["流浪勇者 弗里德"], ["巨斧袭击者", "电子龙", "神力女武神"], ["圣精灵", "银河海蛇"], ["巨斧袭击者"]], none, some [["流浪勇者 弗里德"],
      ["圣精灵", "巨斧袭击者", "神力女武神", "冰霜腕龙"], ["银河海蛇", "电子龙"], []], none, none, none, none] := by decide +kernel

/-- 魔轰神 葛琳萝：自己场上要有表侧表示的「魔轰神」怪兽，加入手卡的不能是另一只魔轰神 葛琳萝；次数没有限制，召唤到场上的那只自己也算「魔轰神」怪兽。结果是（自己的手卡、卡组、墓地） -/
theorem puzzle714_grimro_rules :
    let s := fun (h d : List Card) (m : List Monster) => State.setup { hand := h, deck := d, monsters := m }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let a := [Action.activate 0 none, .pass, .pass];
    let c := fun i => [Action.choose (some (.deck i false))];
    let g := fabledGrimro;
    let d := [axeRaider, fabledGrimro, fabledKushano, fabledLurrie];
    let m := [fabledGallabas.toMonster];
    [see (s [g] d m) (a ++ c 2), see (s [g] d m) (a ++ c 1), see (s [g] d m) (a ++ c 0),
      see (s [g] d [axeRaider.toMonster]) a, see (s [g] d [fabledGallabas.toMonster .faceDown]) a,
      see (s [g, g] d m) (a ++ c 2 ++ a ++ c 2), see (s [g] [axeRaider, fabledGrimro] m) a,
      see (s [g, g] d []) [.summon 0 [], .pass, .pass, .activate 0 none, .pass, .pass, .choose (some
        (.deck 3 false))]] =
    [some [["魔轰神 库沙诺"], ["巨斧袭击者", "魔轰神 葛琳萝", "魔轰神 路里"], ["魔轰神 葛琳萝"]], none, none, none, none, some [["魔轰神 库沙诺",
      "魔轰神 路里"], ["巨斧袭击者", "魔轰神 葛琳萝"], ["魔轰神 葛琳萝", "魔轰神 葛琳萝"]], none, some [["魔轰神 路里"], ["巨斧袭击者", "魔轰神 葛琳萝",
      "魔轰神 库沙诺"], ["魔轰神 葛琳萝"]]] := by decide +kernel

/-! ## 残局 715：宝石骑士·翠玉

自己场上有宝石骑士·翠玉（攻 1800；把它和自己 1 只通常怪兽除外，从墓地把 1 只「宝石骑士」融合怪兽特殊召唤）和宝石骑士·黄碧（攻 1600，通常怪兽），手卡有宝石骑士·紫翠（攻 1800；
解放它，从卡组把 1 只「宝石骑士」通常怪兽特殊召唤）和另一只宝石骑士·黄碧，卡组有宝石骑士·红榴（攻 1900，通常怪兽），墓地有宝石骑士·光棱晶（攻 2450；把手卡 1 张「宝石骑士」卡送去墓地，
破坏场上 1 张表侧表示的卡）；对手场上有青眼白龙（攻 3000），基本分 4350。

召唤的是宝石骑士·紫翠，手卡的宝石骑士·黄碧留作宝石骑士·光棱晶的代价：2450 + 1900。 -/

def puzzle715 (lp : Nat) : State :=
  State.setup { monsters := [gemKnightEmerald.toMonster, gemKnightTourmaline.toMonster],
                hand := [gemKnightAlexandrite, gemKnightTourmaline], deck := [gemKnightGarnet],
                grave := [{ gemKnightPrismaura with proper := true }] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle715_line :
    (puzzle715 4350).isLethal [.summon 0 [], .pass, .pass, .ignite 0 [0, 1] (some (.grave .mine 0)), .pass,
      .pass, .ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false)),
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle715_wins : (puzzle715 4350).Wins := by win_search

theorem puzzle715_lp4351 : ¬ (puzzle715 4351).Wins := by no_win_search

/-- 宝石骑士·紫翠从卡组特殊召唤的要是「宝石骑士」通常怪兽。宝石骑士·翠玉除外的要是自己和 1 只表侧表示的通常怪兽（衍生物也可以；宝石骑士·紫翠是效果怪兽，不行），从墓地特殊召唤的要是正规融合召唤过的「宝石骑士」
融合怪兽。结果是（自己的怪兽、卡组、墓地、除外的卡） -/
theorem puzzle715_rules :
    let s := fun (m : List Monster) (d g : List Card) => State.setup { monsters := m, deck := d, grave := g }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.deck, t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let e := fun ts j => [Action.ignite 0 ts (some (.grave .mine j)), .pass, .pass];
    let x := [Action.ignite 0 [0] none, .pass, .pass];
    let c := fun i => [Action.choose (some (.deck i false))];
    let a := gemKnightAlexandrite.toMonster;
    let m := gemKnightEmerald.toMonster;
    let n := gemKnightGarnet.toMonster;
    let d := [gemKnightGarnet, gemKnightEmerald, axeRaider];
    let g := [gemKnightGarnet, { gemKnightPrismaura with proper := true }];
    [see (s [a] d []) (x ++ c 0), see (s [a] d []) (x ++ c 1), see (s [a] d []) (x ++ c 2),
      see (s [m, n] [] g) (e [0, 1] 1), see (s [m, n] [] g) (e [0, 1] 0), see (s [m, a, n] [] g) (e [0, 1] 1),
      see (s [m, a, n] [] g) (e [0, 2] 1), see (s [m, axeRaider.toMonster .faceDown] [] g) (e [0, 1] 1),
      see (s [m, axeRaider.toMonster] [] g) (e [0] 1),
      see (s [m, axeRaider.toMonster] [] [gemKnightPrismaura]) (e [0, 1] 0),
      see (State.setup { hand := [oneTimePasscode], monsters := [m], grave := g } {})
        ([.activate 0 none, .pass, .pass] ++ e [0, 1] 1)] =
    [some [["宝石骑士·红榴"], ["宝石骑士·翠玉", "巨斧袭击者"], ["宝石骑士·紫翠"], []], none, none, some [["宝石骑士·光棱晶"], [], ["宝石骑士·红榴"],
      ["宝石骑士·翠玉", "宝石骑士·红榴"]], none, none, some [["宝石骑士·紫翠", "宝石骑士·光棱晶"], [], ["宝石骑士·红榴"], ["宝石骑士·翠玉",
      "宝石骑士·红榴"]], none, none, none, some [["宝石骑士·光棱晶"], [], ["宝石骑士·红榴", "动态密码"], ["宝石骑士·翠玉"]]] := by decide +kernel

/-- 魊影之链（密码 45792753）的替身：魊影的守人 伊诺克把它从卡组加入手卡。

导入不了（特殊召唤除外的、手卡、卡组、墓地的「魊影」怪兽），这里只写卡名和种类。 -/
def ghotiChain : Card :=
  { name := "魊影之链", kind := .trap .normal .free .nothing, series := ["Ghoti"], ifControl := [{ count := 99 }] }

/-- 魊影的守人 伊诺克：除外的鱼族怪兽从手卡、场上（表侧表示）选都可以，也可以是它自己；从卡组拿的要是「魊影」陷阱卡；召唤成功的场合把除外状态的 1 只 4 星以下的鱼族怪兽特殊召唤，叫回来的怪兽又可以拿来作代价；
两个效果 1 回合各 1 次。结果是（自己的手卡、卡组、怪兽、除外的卡） -/
theorem puzzle715_ghoti_rules :
    let s := fun (h d b : List Card) (m : List Monster) => State.setup
      { hand := h, deck := d, banished := b, monsters := m }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.monsters.map (·.toCard), t.me.banished].map fun l => l.map (·.name);
    let a := fun k => [Action.ignite 0 [k] none, .pass, .pass];
    let c := fun i => [Action.choose (some (.deck i false))];
    let e := eanocSentryOfTheGhoti;
    let m := e.toMonster;
    let d := [sakuretsuArmor, ghotiChain, ghotiChain];
    [see (s [greatWhite] d [] [m]) (a 2 ++ c 1), see (s [greatWhite] d [] [m]) (a 0 ++ c 1),
      see (s [greatWhite] d [] [m]) (a 2 ++ c 0), see (s [axeRaider] d [] [m]) (a 2),
      see (s [] d [] [m, greatWhite.toMonster .faceDown]) (a 4),
      see (s [] d [] [m, greatWhite.toMonster]) (a 4 ++ c 2),
      see (s [greatWhite, greatWhite] d [] [m]) (a 2 ++ c 1 ++ a 2),
      see (s [e] d [greatWhite] [axeRaider.toMonster])
        ([.summon 0 [0], .trigger 0 (some (.banished .mine 0)), .pass, .pass] ++ a 4 ++ c 1),
      see (s [e] d [e] [axeRaider.toMonster]) [.summon 0 [0], .trigger 0 (some (.banished .mine 0))]] =
    [some [["魊影之链"], ["炸裂装甲", "魊影之链"], ["魊影的守人 伊诺克"], ["大白鲨"]], some [["大白鲨", "魊影之链"], ["炸裂装甲", "魊影之链"], [],
      ["魊影的守人 伊诺克"]], none, none, none, some [["魊影之链"], ["炸裂装甲", "魊影之链"], ["魊影的守人 伊诺克"], ["大白鲨"]], none,
      some [["魊影之链"], ["炸裂装甲", "魊影之链"], ["魊影的守人 伊诺克"], ["大白鲨"]], none] := by decide +kernel

/-! ## 残局 716：劫持翼龙

自己场上有劫持翼龙（攻 1800；把它和自己 1 只机械族怪兽除外，从墓地把 1 只暗属性怪兽特殊召唤）、巨斧袭击者（攻 1700）和鬼坦克T-34（机械族，攻 1400），手卡有电子麒麟（机械族，攻 300），
墓地有宇宙女王（暗属性，攻 2900）和青眼白龙（光属性，攻 3000）；对手场上有冰霜腕龙（攻 2600），基本分 3400。

召唤电子麒麟来除外，留下鬼坦克T-34：300 + 1700 + 1400。 -/

def puzzle716 (lp : Nat) : State :=
  State.setup { monsters := [jackWyvern.toMonster, axeRaider.toMonster, oniTankT34.toMonster], hand := [cyberKirin],
                grave := [cosmoQueen, blueEyesWhiteDragon] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle716_line :
    (puzzle716 3400).isLethal [.summon 0 [], .pass, .pass, .ignite 0 [0, 3] (some (.grave .mine 0)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle716_wins : (puzzle716 3400).Wins := by win_search

theorem puzzle716_lp3401 : ¬ (puzzle716 3401).Wins := by no_win_search

/-- 劫持翼龙：除外的要是自己和另一只表侧表示的机械族怪兽，特殊召唤的要是暗属性怪兽；这个卡名的效果 1 回合只能用 1 次。电子麒麟解放自己之后，这回合自己受到的效果伤害是 0（魔法筒的 1400 也是）。
结果是（自己的基本分，自己的怪兽、墓地、除外的卡） -/
theorem puzzle716_rules :
    let s := fun (m : List Monster) (g : List Card) => State.setup
      { monsters := m, grave := g, lp := 2000 }
      { monsters := [axeRaider.toMonster], spellTraps := [magicCylinder.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp], [t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name));
    let a := fun ts j => [Action.ignite 0 ts (some (.grave .mine j)), .pass, .pass];
    let k := [Action.ignite 0 [0] none, .pass, .pass];
    let b := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass];
    let j := jackWyvern.toMonster;
    let t := oniTankT34.toMonster;
    let g := [cosmoQueen, blueEyesWhiteDragon, redEyesBlackDragon];
    [see (s [j, t] g) (a [0, 1] 0), see (s [j, t] g) (a [0, 1] 1), see (s [j, axeRaider.toMonster] g) (a [0, 1] 0),
      see (s [j, oniTankT34.toMonster .faceDown] g) (a [0, 1] 0), see (s [j] g) (a [0] 0),
      see (s [j, j, t, t] g) (a [0, 2] 0 ++ a [0, 1] 1),
      see (s [cyberKirin.toMonster, t] []) (k ++ b), see (s [t, cyberKirin.toMonster] []) b] =
    [some ([2000], [["宇宙女王"], ["青眼白龙", "真红眼黑龙"], ["劫持翼龙", "鬼坦克T-34"]]), none, none, none, none, none,
      some ([2000], [["鬼坦克T-34"], ["电子麒麟"], []]), some ([600], [["鬼坦克T-34", "电子麒麟"], [], []])] := by decide +kernel

/-- 落单佣兵部队：自己场上有别的怪兽（里侧表示的也算）的话不能发动；对方里侧表示的怪兽也可以得到控制权。发动之后这回合不能进行战斗阶段、不能特殊召唤，通常召唤可以。结果是（自己的怪兽，对手的怪兽，自己的墓地） -/
theorem puzzle716_force_rules :
    let s := fun (h : List Card) (m o : List Monster) => State.setup { hand := h, monsters := m }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let a := fun i => [Action.ignite 0 [0] (some (.take .opp i .main)), .pass, .pass];
    let f := missingForce.toMonster;
    let b := blueEyesWhiteDragon.toMonster;
    let x := axeRaider.toMonster;
    [see (s [] [f] [b, x]) (a 0), see (s [] [f, x] [b]) (a 0),
      see (s [] [f, axeRaider.toMonster .faceDown] [b]) (a 0),
      see (s [] [f] [axeRaider.toMonster .faceDown]) (a 0), see (s [] [f] [b]) (a 0 ++ [.toBattle]),
      see (s [monsterReborn] [f] [b]) (a 0 ++ [.activate 0 (some (.grave .mine 0))]),
      see (s [axeRaider] [f] [b]) (a 0 ++ [.summon 0 [], .pass, .pass])] =
    [some [["青眼白龙"], ["巨斧袭击者"], ["落单佣兵部队"]], none, none, some [["巨斧袭击者"], [], ["落单佣兵部队"]], none, none,
      some [["青眼白龙", "巨斧袭击者"], [], ["落单佣兵部队"]]] := by decide +kernel

/-- 齿轮齿轮武库人：自己场上每有 1 只「齿轮齿轮」怪兽（它自己也算）攻击力上升 200；解放自己，从卡组把 1 只别的「齿轮齿轮」怪兽守备表示特殊召唤。节式阳极雷火沸动机：代价是手卡·场上任意 1 张卡（里侧表示的、
它自己也可以），特殊召唤的「雷火沸动」怪兽不能是节式阳极雷火沸动机，1 回合 1 次；墓地有超量怪兽的话从手卡特殊召唤，之后这回合从额外卡组只能特殊召唤 4 阶的超量怪兽。
结果是（怪兽和表示形式，攻击力，自己的手卡、卡组、墓地） -/
theorem puzzle716_geargia_rules :
    let s := fun (h d g : List Card) (m : List Monster) => State.setup
      { hand := h, deck := d, grave := g, monsters := m, extra := [darkRebellionXyzDragon, leviairTheSeaDragon] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos), t.atksOf .mine, [t.me.hand, t.me.deck, t.me.grave].map fun l =>
        l.map (·.name));
    let a := fun ts => [Action.ignite 0 ts none, .pass, .pass];
    let r := fun k j => [Action.ignite 0 [k] (some (.grave .mine j)), .pass, .pass];
    let c := fun i => [Action.choose (some (.deck i true))];
    let w := geargiarsenal.toMonster;
    let n := nodeRyzeal.toMonster;
    let d := [geargiarsenal, geargiaccelerator, axeRaider];
    let q := [swordRyzeal, nodeRyzeal, axeRaider];
    let x := axeRaider.toMonster;
    [see (s [] d [] [w, w]) (a [0] ++ c 1), see (s [] d [] [w]) (a [0] ++ c 0), see (s [] d [] [w, x]) (a [1]),
      see (s [hinotama] [] q [n]) (r 2 0), see (s [hinotama] [] q [n]) (r 2 1), see (s [hinotama] [] q [n]) (r 0 0),
      see (s [] [] q [n, axeRaider.toMonster .faceDown]) (r 4 0), see (s [] [] [swordRyzeal, swordRyzeal] [n, x, x])
        (r 4 0 ++ r 4 0),
      see (s [nodeRyzeal] [] [{ darkRebellionXyzDragon with proper := true }] []) [.proc 0 false [],
        .pass, .pass], see (s [nodeRyzeal] [] [axeRaider] []) [.proc 0 false []],
      see (s [nodeRyzeal] [] [{ darkRebellionXyzDragon with proper := true }] [jerryBeansMan.toMonster,
        jerryBeansMan.toMonster]) [.proc 0 false [], .pass, .pass, .extraSummon 1 [0, 1] false .main]] =
    [some ([("齿轮齿轮武库人", .attack), ("齿轮齿轮加速人", .defense)], [1900, 1400], [[], ["齿轮齿轮武库人", "巨斧袭击者"],
      ["齿轮齿轮武库人"]]), none, none, some ([("节式阳极雷火沸动机", .attack), ("剑式阴极雷火沸动机", .defense)], [1400, 1500], [[], [],
      ["节式阳极雷火沸动机", "巨斧袭击者", "火球"]]), none, some ([("剑式阴极雷火沸动机", .defense)], [1500], [["火球"], [], ["节式阳极雷火沸动机",
      "巨斧袭击者", "节式阳极雷火沸动机"]]), some ([("节式阳极雷火沸动机", .attack), ("剑式阴极雷火沸动机", .defense)], [1400, 1500], [[], [],
      ["节式阳极雷火沸动机", "巨斧袭击者", "巨斧袭击者"]]), none, some ([("节式阳极雷火沸动机", .attack)], [1400], [[], [], ["暗叛逆超量龙"]]),
      none, none] := by decide +kernel

/-! ## 残局 717：真六武众-瑞穂

自己场上有真六武众-竹刀（攻 1500；被解放的话把墓地 1 只「六武众」怪兽加入手卡），手卡有真六武众-瑞穂（攻 1600；自己场上有真六武众-竹刀的话可以从手卡特殊召唤；解放 1 只别的「六武众」怪兽，
破坏场上 1 张卡），墓地有六武众的师范（攻 2100；自己场上有「六武众」怪兽的话可以从手卡特殊召唤）；对手场上有巨斧袭击者（攻 1700）和里侧表示的炸裂装甲，基本分 2000。

解放真六武众-竹刀，破坏的是炸裂装甲，拿回来的六武众的师范打倒巨斧袭击者：400 + 1600。 -/

def puzzle717 (lp : Nat) : State :=
  State.setup { monsters := [legendarySixSamuraiShinai.toMonster], hand := [legendarySixSamuraiMizuho],
                grave := [grandmasterOfTheSixSamurai] }
    { lp, monsters := [axeRaider.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle717_line :
    (puzzle717 2000).isLethal [.summon 0 [], .pass, .pass, .ignite 1 [0] (some (.spellTrap .opp 0)), .pass,
      .pass, .trigger 0 (some (.grave .mine 0)), .pass, .pass, .proc 0 false [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle717_wins : (puzzle717 2000).Wins := by win_search

theorem puzzle717_lp2001 : ¬ (puzzle717 2001).Wins := by no_win_search

/-- 真六武众-瑞穂：自己场上有表侧表示的真六武众-竹刀的话从手卡特殊召唤（别的「六武众」怪兽不行）；解放的要是另一只「六武众」怪兽，1 回合 1 次，场上哪张卡都可以破坏。六武众的先导：场上要有另一只表侧表示的「六武众」怪兽，
解放的可以是它自己，次数没有限制。解放真六武众-竹刀的话，从墓地把 1 只「六武众」怪兽加入手卡。结果是（自己的手卡、怪兽，对手的怪兽、魔法陷阱卡） -/
theorem puzzle717_rules :
    let s := fun (h g : List Card) (m : List Monster) => State.setup { hand := h, grave := g, monsters := m }
      { monsters := [blueEyesWhiteDragon.toMonster, axeRaider.toMonster .faceDown],
        spellTraps := [mysticalSpaceTyphoon.toSet, sakuretsuArmor.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card)].map
        fun l => l.map (·.name);
    let p := [Action.proc 0 false [], .pass, .pass];
    let a := fun i k t => [Action.ignite i [k] (some t), .pass, .pass];
    let n := legendarySixSamuraiShinai.toMonster;
    let z := legendarySixSamuraiMizuho.toMonster;
    let f := handOfTheSixSamurai.toMonster;
    let x := axeRaider.toMonster;
    let w := legendarySixSamuraiMizuho;
    [see (s [w] [] [n]) (p ++ a 1 0 (.spellTrap .opp 1)), see (s [w] [] [f]) p,
      see (s [w] [] [legendarySixSamuraiShinai.toMonster .faceDown]) p,
      see (s [w] [w] [n]) (p ++ a 1 0 (.monster .opp 0) ++ [.trigger 0 (some (.grave .mine 0)), .pass, .pass]),
      see (s [] [] [z, f]) (a 0 0 (.monster .opp 0)), see (s [] [] [z, x]) (a 0 1 (.monster .opp 0)),
      see (s [] [] [z, f, f]) (a 0 2 (.monster .opp 1) ++ a 0 1 (.monster .opp 0)),
      see (s [] [] [f, z]) (a 0 0 (.monster .opp 1)), see (s [] [] [f, z]) (a 0 1 (.monster .opp 1)),
      see (s [] [] [f, x]) (a 0 0 (.monster .opp 1)),
      see (s [] [] [f, legendarySixSamuraiMizuho.toMonster .faceDown]) (a 0 1 (.monster .opp 1)),
      see (s [] [] [f, z, legendarySixSamuraiMizuho.toMonster .faceDown]) (a 0 2 (.monster .opp 1) ++ a 0 1
        (.monster .opp 0))] =
    [some [[], ["真六武众-瑞穂"], ["青眼白龙", "巨斧袭击者"], ["旋风"]], none, none, some [["真六武众-瑞穂"], ["真六武众-瑞穂"], ["巨斧袭击者"],
      ["旋风", "炸裂装甲"]], none, none, none, some [[], ["真六武众-瑞穂"], ["青眼白龙"], ["旋风", "炸裂装甲"]], some [[], ["六武众的先导"],
      ["青眼白龙"], ["旋风", "炸裂装甲"]], none, none, some [[], ["六武众的先导"], [], ["旋风", "炸裂装甲"]]] := by decide +kernel

/-- 灰灭之都 奥布西地暮（密码 3055018）的替身：它在场地区存在的场合，灰灭都的先驱能从手卡特殊召唤。

导入不了（自己的回合对方特殊召唤的怪兽变成炎族），这里只写卡名和种类。 -/
def obsidimTheAshenedCity : Card :=
  { name := "灰灭之都 奥布西地暮", kind := .spell .field .nothing, series := ["Ashened"] }

/-- 灰灭都的先驱：「灰灭之都 奥布西地暮」在哪一方的场地区域都可以，这个方法的特殊召唤 1 回合 1 次；对方场上要有表侧表示的攻击力 2800 以上的怪兽，对象是对方场上哪张卡都可以；这个卡名的效果 1 回合 1 次。
结果是（自己的手卡、怪兽，对手的怪兽、手卡） -/
theorem puzzle717_city_rules :
    let s := fun (h : List Card) (m o : List Monster) (t : List SetCard) => State.setup
      { hand := h, monsters := m } { monsters := o, spellTraps := t ++ [sakuretsuArmor.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.hand].map fun l =>
        l.map (·.name);
    let p := [Action.proc 0 false [], .pass, .pass];
    let a := fun i t => [Action.ignite i [i] (some t), .pass, .pass];
    let h := spearheadOfTheAshenedCity;
    let c := faceUp obsidimTheAshenedCity;
    let b := blueEyesWhiteDragon.toMonster;
    [see (s [h, h] [] [b] [c]) (p ++ a 0 (.monster .opp 0)), see (s [h, h] [] [b] [c]) (p ++ p),
      see (s [h] [] [b] []) p,
      see (s [obsidimTheAshenedCity, h] [] [b] []) ([.activate 0 none, .pass, .pass] ++ p),
      see (s [] [h.toMonster] [cyberTechAlligator.toMonster] []) (a 0 (.monster .opp 0)),
      see (s [] [h.toMonster] [blueEyesWhiteDragon.toMonster .faceDown] []) (a 0 (.monster .opp 0)),
      see (s [] [h.toMonster] [b] []) (a 0 (.spellTrap .opp 0)),
      see (s [] [h.toMonster, h.toMonster] [b, b] []) (a 0 (.monster .opp 0) ++ a 0 (.monster .opp 0))] =
    [some [["灰灭都的先驱"], [], [], ["青眼白龙"]], none, none, some [[], ["灰灭都的先驱"], ["青眼白龙"], []], none, none, some [[],
      [], ["青眼白龙"], ["炸裂装甲"]], none] := by decide +kernel

/-- 雅乐朋克 和琴（密码 50642380）的替身：能朋克 世阿弥把它从卡组加入手卡、把它的攻击力上升。

导入不了（场上的怪兽成为对象时的诱发即时效果），这里只写卡名和数值。 -/
def gagakuPUNKWaGon : Card :=
  { name := "雅乐朋克 和琴",
    kind := .monster { level := 3, atk := 900, dfn := 600, race := .psychic, attr := .earth, tuner := true },
    series := ["P.U.N.K."] }

/-- 能朋克 世阿弥：支付 600 基本分（基本分只有 500 的话不能发动），从卡组拿的不能是另一只能朋克 世阿弥，1 回合 1 次；从手卡作为代价丢弃去墓地也可以让自己场上 1 只「朋克」怪兽的攻击力上升 600，别的怪兽不行。
结果是（自己的基本分和怪兽的攻击力，自己的手卡、卡组、墓地） -/
theorem puzzle717_punk_rules :
    let s := fun (h d : List Card) (m : List Monster) (lp : Nat) => State.setup
      { hand := h, deck := d, monsters := m, lp := lp }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp :: t.atksOf .mine, [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name));
    let a := [Action.ignite 0 [] none, .pass, .pass];
    let c := fun i => [Action.choose (some (.deck i false))];
    let z := nohPUNKZeAmin.toMonster;
    let g := gagakuPUNKWaGon;
    let d := [nohPUNKZeAmin, g, axeRaider];
    let w := fun (m : List Monster) => State.setup
      { hand := [nohPUNKZeAmin], monsters := m, spellTraps := [raigekiBreak.toSet] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let r := [Action.activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass];
    let t := [Action.trigger 0 (some (.monster .mine 0)), .pass, .pass];
    [see (s [] d [z] 8000) (a ++ c 1), see (s [] d [z] 8000) (a ++ c 0), see (s [] d [z] 500) a,
      see (s [] (g :: d) [z, z] 8000) (a ++ c 0 ++ [.ignite 1 [] none]),
      see (w [g.toMonster, axeRaider.toMonster]) (r ++ t), see (w [axeRaider.toMonster, g.toMonster]) (r ++ t)] =
    [some ([7400, 600], [["雅乐朋克 和琴"], ["能朋克 世阿弥", "巨斧袭击者"], []]), none, none, none, some ([8000, 1500, 1700],
      [[], [], ["能朋克 世阿弥", "雷破"]]), none] := by decide +kernel

/-! ## 残局 718：键战士

自己场上有次世代控制员（3 星调整，攻 1400），手卡有键战士（2 星，攻 1000；1 回合 1 次，等级变成 3），除外的卡有紫翠玉龙（攻 2000），额外卡组有虚空海龙 利维艾尔（3 阶，攻 1800；取除 1 个素材，
把 1 只除外的 4 星以下的怪兽特殊召唤）和大地之骑士 盖亚骑士（6 星同调，攻 2600）；对手有里侧表示的炸裂装甲，基本分 1800。

等级变成 3 之后同调召唤只有一只怪兽，会被炸裂装甲破坏；超量召唤的话有两只，最少还有 1800。 -/

def puzzle718 (lp : Nat) : State :=
  State.setup { monsters := [genexController.toMonster], hand := [keyManTheKeyWarrior],
                banished := [alexandriteDragon], extra := [leviairTheSeaDragon, gaiaKnightTheForceOfEarth] }
    { lp, spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle718_line :
    (puzzle718 1800).isLethal [.summon 0 [], .pass, .pass, .ignite 1 [] none, .pass, .pass,
      .extraSummon 0 [0, 1] false, .pass, .pass, .ignite 0 [0] (some (.banished .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle718_wins : (puzzle718 1800).Wins := by win_search

theorem puzzle718_lp1801 : ¬ (puzzle718 1801).Wins := by no_win_search

/-- 键战士的等级变成 3 之后，可以作 3 阶超量怪兽、6 星同调怪兽的素材，等级已经是 3 的话不能再发动。急袭猛禽-驱逐伯劳：只有召唤·特殊召唤的回合才能发动，原来就在场上的不行，1 回合 1 次；
手卡没有 4 星以下的「急袭猛禽」怪兽的话不能发动，被死者苏生特殊召唤的回合也可以。结果是（怪兽和等级，手卡） -/
theorem puzzle718_rules :
    let s := fun (h d g : List Card) (m : List Monster) => State.setup
      { hand := h, deck := d, grave := g, monsters := m, extra := [leviairTheSeaDragon, gaiaKnightTheForceOfEarth] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.level), t.me.hand.map (·.name));
    let k := keyManTheKeyWarrior.toMonster;
    let c := genexController.toMonster;
    let v := raidraptorVanishingLanius;
    let u := [Action.ignite 0 [] none, .pass, .pass];
    let r := fun i => [Action.ignite 0 [] none, .pass, .pass, .choose (some (.hand i false))];
    let n := [Action.summon 0 [], .pass, .pass];
    [see (s [] [] [] [k, c]) u, see (s [] [] [] [k, c]) (u ++ u),
      see (s [] [] [] [k, c]) (u ++ [.extraSummon 0 [0, 1] false .main, .pass, .pass]),
      see (s [] [] [] [k, c]) [.extraSummon 0 [0, 1] false .main],
      see (s [] [] [] [k, c]) (u ++ [.extraSummon 1 [0, 1] false .main, .pass, .pass]),
      see (s [v, v, raidraptorHeelEagle] [] [] []) (n ++ r 1),
      see (s [v, v, raidraptorHeelEagle] [] [] []) (n ++ r 0 ++ [.ignite 1 [] none, .pass, .pass, .choose
        (some (.hand 0 false))]),
      see (s [v] [] [] [v.toMonster]) [.ignite 0 [] none], see (s [v, axeRaider] [] [] []) (n ++ [.ignite 0 [] none]),
      see (s [monsterReborn, v] [] [v] []) ([.activate 0 (some (.grave .mine 0)), .pass, .pass] ++ r 0)] =
    [some ([("键战士", 3), ("次世代控制员", 3)], []), none, some ([("虚空海龙 利维艾尔", 0)], []), none,
      some ([("大地之骑士 盖亚骑士", 6)], []), some ([("急袭猛禽-驱逐伯劳", 4), ("急袭猛禽-反派雕", 3)], ["急袭猛禽-驱逐伯劳"]),
      some ([("急袭猛禽-驱逐伯劳", 4), ("急袭猛禽-驱逐伯劳", 4), ("急袭猛禽-反派雕", 3)], []), none, none, some ([("急袭猛禽-驱逐伯劳", 4),
      ("急袭猛禽-驱逐伯劳", 4)], [])] := by decide +kernel

/-- 龙宫的双使者丢弃的要是怪兽，从卡组特殊召唤的要是 4 星以下的幻龙族怪兽；月牙龙-新月龙丢弃的哪张卡都可以，从卡组加入手卡的要是龙族·暗属性·7 星怪兽。这两个卡名的效果 1 回合都只能用 1 次。
结果是（自己的手卡、怪兽、墓地） -/
theorem puzzle718_deck_rules :
    let s := fun (h d : List Card) (m : List Monster) => State.setup { hand := h, deck := d, monsters := m }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let a := fun i k => [Action.ignite i [k] none, .pass, .pass];
    let c := fun i => [Action.choose (some (.deck i false))];
    let p := giantPairfish.toMonster;
    let k := mikazukinoyaibaTheMoonFangDragon.toMonster;
    let d := [mysteryShellDragon, metaphysArmedDragon, redEyesBlackDragon, darkMagician, alLumiraj];
    let h := [hinotama, axeRaider, axeRaider];
    [see (s h d [p]) (a 0 1 ++ c 0), see (s h d [p]) (a 0 0), see (s h d [p]) (a 0 1 ++ c 1),
      see (s h d [p, p]) (a 0 1 ++ c 0 ++ a 1 1), see (s h d [k]) (a 0 0 ++ c 2), see (s h d [k]) (a 0 0 ++ c 3),
      see (s h d [k, k]) (a 0 0 ++ c 2 ++ a 0 0), see (s [] d [k]) [.ignite 0 [] none],
      see (s h [darkMagician] [k]) (a 0 0)] =
    [some [["火球", "巨斧袭击者"], ["龙宫的双使者", "幻壳龙"], ["巨斧袭击者"]], none, none, none, some [["巨斧袭击者", "巨斧袭击者", "真红眼黑龙"],
      ["月牙龙-新月龙"], ["火球"]], none, none, none, none] := by decide +kernel

/-- 女武神六女把对方卡组最上面 2 张卡送去墓地，对方卡组只有 1 张的话不能发动。女武神五女：自己场上要有别的表侧表示的「女武神」怪兽，从卡组把 1 张魔法·陷阱卡送去墓地；对方除外的怪兽每有 1 只（魔法卡不算），
自己的「女武神」怪兽攻击力上升 200。这两个卡名的效果 1 回合都只能用 1 次。结果是（攻击力，双方的卡组、墓地） -/
theorem puzzle718_valkyrie_rules :
    let s := fun (d : List Card) (m : List Monster) (e o : List Card) => State.setup { deck := d, monsters := m }
      { deck := e, banished := o, monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.atksOf .mine, [t.me.deck, t.me.grave, t.opp.deck, t.opp.grave].map fun l => l.map (·.name));
    let a := fun i => [Action.ignite i [] none, .pass, .pass];
    let c := fun i => [Action.choose (some (.deck i false))];
    let x := valkyrieSechste.toMonster;
    let f := valkyrieFunfte.toMonster;
    let e := [hinotama, axeRaider, darkHole];
    let d := [axeRaider, monsterReborn, sakuretsuArmor];
    [see (s [] [x] e []) (a 0), see (s [] [x] [hinotama] []) (a 0), see (s [] [x, x] (e ++ e) []) (a 0 ++ a 1),
      see (s d [f, x] e [axeRaider, darkHole]) (a 0 ++ c 2), see (s d [f, x] e []) (a 0 ++ c 0),
      see (s d [f, f] e [axeRaider]) (a 0), see (s d [f, valkyrieSechste.toMonster .faceDown] e []) (a 0),
      see (s (d ++ d) [f, x, f] e []) (a 0 ++ c 1 ++ a 2)] =
    [some ([0], [[], [], ["黑洞"], ["火球", "巨斧袭击者"]]), none, none, some ([1000, 200], [["巨斧袭击者", "死者苏生"], ["炸裂装甲"],
      ["火球", "巨斧袭击者", "黑洞"], []]), none, none, none, none] := by decide +kernel

/-! ## 残局 719：纹章兽 双头蛇

自己手卡有纹章兽 双头蛇（攻 1700；把手卡 1 只别的「纹章兽」怪兽丢弃，从手卡特殊召唤；1 回合 1 次，丢弃 1 只「纹章兽」怪兽，攻击力上升 800）、纹章兽 狮子（攻 2000；
被送去墓地的话从卡组把 1 只别的「纹章兽」怪兽加入手卡）和纹章兽 独角兽（攻 1100），卡组有纹章兽 阿伯康韦龙（攻 1800）和纹章兽 伯纳斯猎鹰；对手场上有牛头人（攻 1700），基本分 2600。

先丢弃纹章兽 狮子，拿到纹章兽 阿伯康韦龙来召唤，再丢弃纹章兽 独角兽：800 + 1800。 -/

def puzzle719 (lp : Nat) : State :=
  State.setup { hand := [heraldicBeastAmphisbaena, heraldicBeastLeo, heraldicBeastUnicorn],
                deck := [heraldicBeastAberconway, heraldicBeastBernersFalcon] }
    { lp, monsters := [battleOx.toMonster] }

theorem puzzle719_line :
    (puzzle719 2600).isLethal [.rise false 0 none [0], .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .summon 1 [], .pass, .pass, .ignite 0 [0] none, .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle719_wins : (puzzle719 2600).Wins := by win_search

theorem puzzle719_lp2601 : ¬ (puzzle719 2601).Wins := by no_win_search

/-- 纹章兽 双头蛇：两个效果丢弃的都要是「纹章兽」怪兽，从手卡特殊召唤自己不能丢弃它自己，攻击力上升 800 的效果 1 回合 1 次。暗黑十字军把手卡 1 只暗属性怪兽送去墓地，攻击力上升 400，次数没有限制；
废品剑士把墓地 1 只「废品」怪兽除外（同一系列的魔法卡不行），攻击力上升 400，次数没有限制。结果是（攻击力，自己的手卡、墓地、除外的卡） -/
theorem puzzle719_rules :
    let s := fun (h g d : List Card) (m : List Monster) => State.setup
      { hand := h, grave := g, deck := d, monsters := m }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.atksOf .mine, [t.me.hand, t.me.grave, t.me.banished].map fun l => l.map (·.name));
    let a := fun k => [Action.ignite 0 [k] none, .pass, .pass];
    let r := [Action.rise false 0 none [0], .pass, .pass];
    let u := heraldicBeastUnicorn;
    let b := heraldicBeastAmphisbaena;
    let c := darkCrusader.toMonster;
    let j := junkBlader.toMonster;
    [see (s [b, u, u] [] [] []) (r ++ a 0), see (s [b, u, u, u] [] [] []) (r ++ a 0 ++ a 0),
      see (s [b, axeRaider] [] [] []) r, see (s [b, heraldicBeastLeo] [] [u] [])
        (r ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))] ++ a 0),
      see (s [redEyesBlackDragon, darkMagician, axeRaider] [] [] [c]) (a 0 ++ a 0),
      see (s [redEyesBlackDragon, darkMagician, axeRaider] [] [] [c]) (a 2),
      see (s [] [junkServant, axeRaider, junkForward] [] [j]) (a 0 ++ a 1),
      see (s [] [junkServant, axeRaider, junkForward] [] [j]) (a 1),
      see (s [] [junkBox] [] [j]) (a 0), see (s [b] [] [] [b.toMonster]) (a 0 ++ [.toBattle])] =
    [some ([2500], [[], ["纹章兽 独角兽", "纹章兽 独角兽"], []]), none, none, some ([2500], [[], ["纹章兽 狮子", "纹章兽 独角兽"],
      []]), some ([2400], [["巨斧袭击者"], ["真红眼黑龙", "黑魔术师"], []]), none, some ([2600], [[], ["巨斧袭击者"], ["废品从者",
      "废品前锋"]]), none, none, some ([2500], [[], ["纹章兽 双头蛇"], []])] := by decide +kernel

/-- 四只同调怪兽。神圣骑士 珀耳修斯改变对方 1 只表侧表示怪兽的表示形式，攻击守备表示的怪兽给与贯通伤害；调整以外的素材要是光属性。龙骑兵团骑士-赤枪龙骑士从卡组拿 1 只 4 星以下的龙族·鸟兽族怪兽，那之后丢弃 1 只
龙族·鸟兽族怪兽。念力通灵保健师把墓地 1 只念动力族怪兽除外，回复 1200 基本分，1 回合 1 次。璎珞帝华-帝王贝母从手卡·墓地把 1 只 5 星以上的植物族怪兽守备表示特殊召唤，这个卡名的效果 1 回合 1 次。
结果是（双方的基本分，双方的怪兽、其中守备表示的怪兽、自己的手卡、墓地） -/
theorem puzzle719_synchro_rules :
    let s := fun (h d g : List Card) (m o : List Monster) => State.setup
      { hand := h, deck := d, grave := g, monsters := m, extra := [avengingKnightParshath, dragunityKnightGaeDearg,
        psychicLifetrancer, periallisEmpressOfBlossoms] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      let ms := t.me.monsters ++ t.opp.monsters
      ([t.me.lp, t.opp.lp], [ms.map (·.name), (ms.filter (·.pos == .defense)).map (·.name),
        t.me.hand.map (·.name), t.me.grave.map (·.name)]);
    let e := fun k => [Action.extraSummon k [0, 1] false .main, .pass, .pass];
    let a := [Action.ignite 0 [] (some (.monster .opp 0)), .pass, .pass];
    let g := [Action.ignite 0 [] none, .pass, .pass];
    let v := galaxySerpent.toMonster;
    let f := harpieLady.toMonster;
    let t := angelTrumpeter.toMonster;
    let x := axeRaider.toMonster;
    [see (s [] [] [] [t, dunamesDarkWitch.toMonster] [x]) (e 0 ++ a ++ [.toBattle, .pass, .pass, .attack 0 (some 0),
        .pass, .pass, .pass, .pass]),
      see (s [] [] [] [t, x] [x]) [.extraSummon 0 [0, 1] false .main],
      see (s [] [] [] [t, dunamesDarkWitch.toMonster] [axeRaider.toMonster .faceDown]) (e 0 ++ [.ignite 0 []
        (some (.monster .opp 0))]),
      see (s [takuhee] [axeRaider, alexandriteDragon] [] [v, f] [x])
        (e 1 ++ g ++ [.choose (some (.deck 1 false)), .choose (some (.discard [0]))]),
      see (s [takuhee] [axeRaider, alexandriteDragon] [] [v, f] [x])
        (e 1 ++ g ++ [.choose (some (.deck 0 false))]),
      see (s [] [] [chosenByTheWorldChalice, chosenByTheWorldChalice] [psychicLifetrancer.toMonster] [x])
        [.ignite 0 [1] none, .pass, .pass],
      see (s [] [] [chosenByTheWorldChalice, chosenByTheWorldChalice] [psychicLifetrancer.toMonster] [x])
        [.ignite 0 [1] none, .pass, .pass, .ignite 0 [0] none],
      see (s [] [] [axeRaider] [psychicLifetrancer.toMonster] [x]) [.ignite 0 [0] none],
      see (s [talayaPrincessOfCherryBlossoms] [] [jerryBeansMan] [periallisEmpressOfBlossoms.toMonster] [x])
        (g ++ [.choose (some (.hand 0 true))]),
      see (s [] [] [mandragon, mandragon] [periallisEmpressOfBlossoms.toMonster, periallisEmpressOfBlossoms.toMonster]
        [x])
        (g ++ [.choose (some (.gy 0 true)), .ignite 1 [] none]),
      see (s [] [] [jerryBeansMan] [periallisEmpressOfBlossoms.toMonster] [x]) [.ignite 0 [] none]] =
    [some ([8000, 6550], [["神圣骑士 珀耳修斯"], [], [], ["曼陀罗天使号手", "神力女武神"]]), none, none, some ([8000, 8000],
      [["龙骑兵团骑士-赤枪龙骑士", "巨斧袭击者"], [], ["紫翠玉龙"], ["银河海蛇", "鹰身女郎", "橐蜚"]]), none, some ([9200, 8000], [["念力通灵保健师",
      "巨斧袭击者"], [], [], ["被星杯所选中者"]]), none, none, some ([8000, 8000], [["璎珞帝华-帝王贝母", "樱姬 塔利亚", "巨斧袭击者"],
      ["樱姬 塔利亚"], [], ["软糖豆人"]]), none, none] := by decide +kernel

/-- 蛮族的狂宴LV5（密码 55416843）的替身：野蛮人0号把它从卡组加入手卡。

导入不了（从手卡·墓地特殊召唤最多 2 只），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def feastOfTheWildLV5 : Card :=
  { name := "蛮族的狂宴LV5", kind := .spell .normal .nothing, series := ["LV"], ifControl := [{ count := 99 }] }

/-- 野蛮人0号：召唤成功的场合从卡组把「蛮族的狂宴LV5」加入手卡；自己场上的「野蛮人」怪兽（它自己也算）攻击力上升 500；解放自己，从手卡把 1 只战士族·8 星怪兽特殊召唤（宇宙女王不是战士族），这个卡名的效果 1 回合 1 次。
结果是（双方的攻击力，自己的手卡、卡组、墓地） -/
theorem puzzle719_cadet_rules :
    let s := fun (h d : List Card) (m : List Monster) => State.setup
      { hand := h, deck := d, monsters := m }
      { monsters := [frostosaurus.toMonster, axeRaider.toMonster .faceDown],
        spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.atksOf .mine, t.atksOf .opp], [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name));
    let a := [Action.ignite 0 [0] none, .pass, .pass];
    let h := fun i => [Action.choose (some (.hand i false))];
    let c := battleguardCadet;
    let t := [Action.trigger 0 none, .pass, .pass];
    [see (s [c] [feastOfTheWildLV5] [lavaBattleguard.toMonster]) ([.summon 0 []] ++ t ++
        [.choose (some (.deck 0 false))]),
      see (s [cosmoQueen, guardianOfOrder] [] [c.toMonster]) (a ++ h 1),
      see (s [cosmoQueen, guardianOfOrder] [] [c.toMonster]) (a ++ h 0),
      see (s [cosmoQueen] [] [c.toMonster]) a,
      see (s [guardianOfOrder, guardianOfOrder] [] [c.toMonster, c.toMonster]) (a ++ h 0 ++ a)] =
    [some ([[2050, 550], [2600, 1700]], [["蛮族的狂宴LV5"], [], []]), some ([[2500], [2600, 1700]], [["宇宙女王"], [],
      ["野蛮人0号"]]), none, none, none] := by decide +kernel

/-! ## 残局 720：腾塔克尔斯异虫

自己场上有腾塔克尔斯异虫（攻 1700；把墓地 1 只「异虫」的爬虫类族怪兽除外，这回合可以攻击 2 次），手卡有灰灭都的先驱（攻 1700；对方场上有攻击力 2800 以上的怪兽的话可以解放自己，
把对方场上 1 张卡弹回手卡）和愚蠢的埋葬，卡组有异虫王和游击风筝（送去墓地的话给与 500 伤害）；对手场上有青眼白龙（攻 3000）和荒野盗龙（攻 1500），基本分 1900。

弹回青眼白龙，送去墓地的是异虫王，腾塔克尔斯异虫攻击 2 次：200 + 1700。 -/

def puzzle720 (lp : Nat) : State :=
  State.setup { monsters := [wormTentacles.toMonster], hand := [spearheadOfTheAshenedCity, foolishBurial],
                deck := [wormKing, guerillaKite] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, uraby.toMonster] }

theorem puzzle720_line :
    (puzzle720 1900).isLethal [.activate 1 none, .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [],
      .pass, .pass, .ignite 0 [0] none, .pass, .pass, .ignite 1 [1] (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle720_wins : (puzzle720 1900).Wins := by win_search

theorem puzzle720_lp1901 : ¬ (puzzle720 1901).Wins := by no_win_search

/-- 腾塔克尔斯异虫：除外的要是墓地「异虫」的爬虫类族怪兽，这回合可以攻击 2 次；1 回合 1 次；没有发动的话只能攻击 1 次；主要阶段 2 已经不能进入战斗阶段，
不能发动。结果是（双方的基本分，自己的墓地、除外的卡，对手的怪兽） -/
theorem puzzle720_rules :
    let s := fun (m : List Monster) (g : List Card) => State.setup { monsters := m, grave := g }
      { monsters := [axeRaider.toMonster, clownZombie.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.grave, t.me.banished, t.opp.monsters.map (·.toCard)].map fun l =>
        l.map (·.name));
    let a := fun k => [Action.ignite 0 [k] none, .pass, .pass];
    let b := [Action.attack 0 (some 1), .pass, .pass, .pass, .pass];
    let w := wormTentacles.toMonster;
    let g := [wormKing, crocodile, axeRaider, wormBarses];
    [see (s [w] g) (a 0 ++ [.toBattle, .pass, .pass] ++ b ++ [.attack 0 (some 0), .pass, .pass, .pass, .pass]),
      see (s [w] g) ([.toBattle, .pass, .pass] ++ b ++ [.attack 0 (some 0)]), see (s [w] g) (a 1),
      see (s [w] g) (a 0 ++ a 2),
      see (s [w] g) (a 0 ++ [.toBattle, .pass, .pass, .toMain2] ++ a 2), see (s [w] [crocodile]) (a 0)] =
    [some ([8000, 7650], [["卡骆鳄鱼", "巨斧袭击者", "巴尔萨斯异虫", "腾塔克尔斯异虫"], ["异虫王"], []]), none, none, none, none,
      none] := by decide +kernel

/-! ## 残局 721：贪欲之壶

自己场上有次世代控制员（3 星调整，攻 1400），手卡有贪欲之壶（墓地 5 只怪兽洗回卡组，抽 2 张），卡组只有巨斧袭击者（4 星，攻 1700）和火球（500 伤害），额外卡组是空的，
墓地有废铁死亡恶魔（7 星同调，攻 2700）、大地之骑士 盖亚骑士、幻层守护者 阿玛迪斯、虚空海龙 利维艾尔和No.17 海恶龙；对手场上有恶魔士兵（攻 1900），基本分 1300。

5 只都是额外卡组的怪兽，回到额外卡组，所以抽到的一定是卡组原来的 2 张卡，和洗牌无关；然后可以同调召唤：800 + 500。 -/

def puzzle721 (lp : Nat) : State :=
  State.setup { monsters := [genexController.toMonster], hand := [potOfAvarice], deck := [axeRaider, hinotama],
                grave := [scrapArchfiend, gaiaKnightTheForceOfEarth, armadesKeeperOfBoundaries, leviairTheSeaDragon,
                  number17LeviathanDragon].map ({ · with proper := true }) }
    { lp, monsters := [archfiendSoldier.toMonster] }

theorem puzzle721_line :
    (puzzle721 1300).isLethal [.activate 0 (some (.graves [0, 1, 2, 3, 4] [])), .pass, .pass, .activate 1 none,
      .pass, .pass, .summon 0 [], .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle721_wins : (puzzle721 1300).Wins := by win_search

theorem puzzle721_lp1301 : ¬ (puzzle721 1301).Wins := by no_win_search

/-- 贪欲之壶：对象正好是 5 只怪兽（少 1 只、多 1 只、有魔法卡都不行），卡组至少要有 2 张。额外卡组的怪兽回到额外卡组，抽的是原来的卡组最上面 2 张。对手的 D.D.乌鸦除外了不是对象的卡没有影响；
除外了其中 1 只的话，剩下的 4 只也不回到卡组，不能抽卡。结果是（自己的手卡、卡组、墓地、额外卡组） -/
theorem puzzle721_rules :
    let s := fun (d g : List Card) => State.setup
      { hand := [potOfAvarice], deck := d, grave := g, extra := [scrapArchfiend] }
      { hand := [dDCrow], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave, t.me.extra].map fun l => l.map (·.name);
    let k := { gaiaKnightTheForceOfEarth with proper := true };
    let d := [smashingGround, hinotama, fissure];
    let g := [axeRaider, geminiElf, k, battleOx, darkHole, hyo, haniwa];
    let a := fun (l : List Nat) => [Action.activate 0 (some (.graves l []))];
    [see (s d g) (a [0, 1, 2, 3, 5] ++ [.pass, .pass]), see (s d g) (a [0, 1, 2, 3]),
      see (s d g) (a [0, 1, 2, 3, 5, 6]), see (s d g) (a [0, 1, 2, 3, 4]), see (s [hinotama] g) (a [0, 1, 2, 3, 5]),
      see (s d g) (a [0, 1, 2, 3, 5] ++ [.activate 0 (some (.grave .mine 6)), .pass, .pass]),
      see (s d g) (a [0, 1, 2, 3, 5] ++ [.activate 0 (some (.grave .mine 1)), .pass, .pass])] =
    [some [["地碎", "火球"], ["地割", "冰", "牛头人", "双生精灵", "巨斧袭击者"], ["黑洞", "埴轮", "贪欲之壶"], ["废铁死亡恶魔", "大地之骑士 盖亚骑士"]],
      none, none, none, none, some [["地碎", "火球"], ["地割", "冰", "牛头人", "双生精灵", "巨斧袭击者"], ["黑洞", "贪欲之壶"],
      ["废铁死亡恶魔", "大地之骑士 盖亚骑士"]], some [[], ["地碎", "火球", "地割"], ["巨斧袭击者", "大地之骑士 盖亚骑士", "牛头人", "黑洞", "冰", "埴轮",
      "贪欲之壶"], ["废铁死亡恶魔"]]] := by decide +kernel

/-- 贪欲之瓶：5 张什么卡都可以，除了贪欲之瓶；卡组空的时候不能发动，对方墓地的卡不能选，自己只有 4 张能选的话也不能发动；1 回合只能发动 1 张。结果是（自己的手卡、卡组、墓地） -/
theorem puzzle721_jar_rules :
    let s := fun (t : List SetCard) (d g o : List Card) => State.setup
      { spellTraps := t, deck := d, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet], grave := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let d := [smashingGround, fissure];
    let g := [axeRaider, hinotama, jarOfAvarice, umi, mirrorForce, geminiElf, hyo, darkHole, oops, haniwa,
      ookazi, sparks];
    let a := fun (l : List Nat) => [Action.activateSet 0 (some (.graves l []))];
    let j := jarOfAvarice.toSet;
    [see (s [j] d g []) (a [0, 1, 3, 4, 5] ++ [.pass, .pass]), see (s [j] d g []) (a [0, 1, 2, 3, 4]),
      see (s [j] [] g []) (a [0, 1, 3, 4, 5]), see (s [j] d (g.take 5) [axeRaider]) (a [0, 1, 3, 4]),
      see (s [j] d (g.take 5) [axeRaider]) [.activateSet 0 (some (.graves [0, 1, 3, 4] [0]))],
      see (s [j, j] d g []) (a [0, 1, 3, 4, 5] ++ [.pass, .pass] ++ a [1, 2, 3, 4, 5])] =
    [some [["地碎"], ["地割", "双生精灵", "神圣防护罩 -反射镜力-", "海", "火球", "巨斧袭击者"], ["贪欲之瓶", "冰", "黑洞", "误爆", "埴轮", "昼夜的大火灾",
      "火星", "贪欲之瓶"]], none, none, none, none, none] := by decide +kernel

/-- 炎龙星-狻猊（密码 30106950）的替身：龙星的辉迹把它从墓地洗回卡组。

导入不了（对方回合的同调召唤），这里只写卡名和数值。 -/
def suanniFireOfTheYangZing : Card :=
  { name := "炎龙星-狻猊",
    kind := .monster { level := 4, atk := 1900, dfn := 0, race := .wyrm, attr := .fire },
    series := ["Yang Zing"] }

/-- 地龙星-狴犴（密码 66500065）的替身：龙星的辉迹把它从墓地洗回卡组。

导入不了（对方回合的同调召唤），这里只写卡名和数值。 -/
def bianEarthOfTheYangZing : Card :=
  { name := "地龙星-狴犴",
    kind := .monster { level := 3, atk := 1600, dfn := 0, race := .wyrm, attr := .earth },
    series := ["Yang Zing"] }

/-- 剑斗归还（3 张「剑斗兽」卡，抽 1 张）、龙星的辉迹（3 只「龙星」怪兽，抽 2 张，卡组只有 1 张的话不能发动）、念力聚能（3 只念动力族怪兽，抽 2 张）、TGX3-DX2（3 只「科技属」怪兽，抽 2 张；
同调怪兽回到额外卡组）：种类不对、数量不够都不能发动。结果是（自己的手卡、卡组、墓地） -/
theorem puzzle721_series_rules :
    let s := fun (h : List Card) (t : List SetCard) (d g : List Card) => State.setup
      { hand := h, spellTraps := t, deck := d, grave := g } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let d := [smashingGround, fissure, hinotama];
    let a := fun (l : List Nat) => [Action.activate 0 (some (.graves l [])), .pass, .pass];
    let u := fun (l : List Nat) => [Action.activateSet 0 (some (.graves l [])), .pass, .pass];
    let b := gladiatorBeastAndal;
    let y := [bianEarthOfTheYangZing, suanniFireOfTheYangZing, mysteryShellDragon, bianEarthOfTheYangZing];
    let p := [chosenByTheWorldChalice, mekkKnightAvram, axeRaider, superQuantumBlueLayer];
    let q := [tGWarwolf, tGRushRhino, axeRaider, { tGHyperLibrarian with proper := true }];
    [see (s [gladiatorsReturn] [] d [b, axeRaider, b, b]) (a [0, 2, 3]),
      see (s [gladiatorsReturn] [] d [b, axeRaider, b, b]) (a [0, 1, 2]),
      see (s [yangZingPath] [] d y) (a [0, 1, 3]), see (s [yangZingPath] [] d y) (a [0, 1, 2]),
      see (s [yangZingPath] [] [hinotama] y) (a [0, 1, 3]),
      see (s [] [psychicOverload.toSet] d p) (u [0, 1, 3]), see (s [] [psychicOverload.toSet] d p) (u [0, 1, 2]),
      see (s [] [tGX3DX2.toSet] d q) (u [0, 1, 3]), see (s [] [tGX3DX2.toSet] d q) (u [0, 1])] =
    [some [["地碎"], ["地割", "火球", "剑斗兽 独眼斗", "剑斗兽 独眼斗", "剑斗兽 独眼斗"], ["巨斧袭击者", "剑斗归还"]], none, some [["地碎", "地割"],
      ["火球", "地龙星-狴犴", "炎龙星-狻猊", "地龙星-狴犴"], ["幻壳龙", "龙星的辉迹"]], none, none, some [["地碎", "地割"], ["火球",
      "超级量子战士 蓝光层", "机界骑士 亚伯拉姆", "被星杯所选中者"], ["巨斧袭击者", "念力聚能"]], none, some [["地碎", "地割"], ["火球", "科技属 突冲犀牛",
      "科技属 狼人"], ["巨斧袭击者", "TGX3-DX2"]], none] := by decide +kernel

/-- 召唤成功时的效果：炎帝近卫兵（必发，4 只炎族怪兽，抽 2 张）、星因士 天狼星（5 只「星因士」怪兽，抽 1 张；卡组空的时候不能发动；被 D.D.乌鸦除外了 1 只的话什么都不回到卡组）、代谢鲨（2 只鱼族怪兽；
被除外了 1 只的话剩下的还是回到卡组）、特快机人（2 只别的「机人」怪兽加入手卡）。结果是（自己的手卡、卡组、墓地） -/
theorem puzzle721_summon_rules :
    let s := fun (h d g : List Card) => State.setup
      { hand := h, deck := d, grave := g } { spellTraps := [mysticalSpaceTyphoon.toSet], hand := [dDCrow] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let d := [smashingGround, fissure, hinotama];
    let a := fun (l : List Nat) => [Action.summon 0 [], .trigger 0 (some (.graves l []))];
    let f := [blazingInpachi, darkfireSoldier1, hinotamaSoul, gemKnightGarnet, axeRaider];
    let t := [satellarknightDeneb, satellarknightAltair, satellarknightVega, axeRaider, satellarknightRigel,
      satellarknightSirius];
    let w := [greatWhite, c7ColoredFish, aquaSnake];
    let r := [cycroid, tGWarwolf, steamroid, expressroid];
    let z := State.setup { hand := [satellarknightSirius], grave := t, spellTraps := [mysticalSpaceTyphoon.toSet] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    [see (s [royalFirestormGuards] d f) (a [0, 1, 2, 3] ++ [.pass, .pass]),
      see (s [royalFirestormGuards] d f) (a [0, 1, 2, 4]),
      see (s [satellarknightSirius] d t) (a [0, 1, 2, 4, 5] ++ [.pass, .pass]),
      see (s [satellarknightSirius] d t) (a [0, 1, 2, 3, 4]), see z (a [0, 1, 2, 4, 5]),
      see (s [satellarknightSirius] d t) (a [0, 1, 2, 4, 5] ++
        [.activate 0 (some (.grave .mine 4)), .pass, .pass]),
      see (s [metaboShark] d w) (a [0, 1] ++ [.pass, .pass]), see (s [metaboShark] d w) (a [0, 2]),
      see (s [metaboShark] d w) (a [0, 1] ++ [.activate 0 (some (.grave .mine 1)), .pass, .pass]),
      see (s [expressroid] d r) (a [0, 2] ++ [.pass, .pass]), see (s [expressroid] d r) (a [0, 3])] =
    [some [["地碎", "地割"], ["火球", "宝石骑士·红榴", "史汀", "燃烧士兵", "火炎木人18"], ["巨斧袭击者"]], none, some [["地碎"], ["地割", "火球",
      "星因士 天狼星", "星因士 参宿七", "星因士 织女一", "星因士 河鼓二", "星因士 天津四"], ["巨斧袭击者"]], none, none, some [[], ["地碎", "地割",
      "火球"], ["星因士 天津四", "星因士 河鼓二", "星因士 织女一", "巨斧袭击者", "星因士 天狼星"]], some [[], ["地碎", "地割", "火球", "彩虹鱼", "大白鲨"],
      ["水蛇"]], none, some [[], ["地碎", "地割", "火球", "大白鲨"], ["水蛇"]], some [["单车机人", "蒸汽机人"], ["地碎", "地割", "火球"],
      ["科技属 狼人", "特快机人"]], none] := by decide +kernel

/-- 1 回合 1 次的起动效果：冰结界的输送部队（2 只「冰结界」怪兽，双方各抽 1 张，所以双方的卡组都要有卡）、自然栗子（2 只「自然」怪兽，抽 1 张；召唤成功时可以从卡组把 1 只「自然」怪兽送去墓地）、
雷古勒斯（1 张场地魔法卡，不抽卡）。结果是（自己的手卡、卡组、墓地，对手的手卡） -/
theorem puzzle721_ignite_rules :
    let s := fun (m h d g o : List Card) => State.setup
      { monsters := m.map (·.toMonster), hand := h, deck := d, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet], deck := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave, t.opp.hand].map fun l => l.map (·.name);
    let d := [smashingGround, fissure, hinotama];
    let a := fun (l : List Nat) => [Action.ignite 0 [] (some (.graves l [])), .pass, .pass];
    let i := [dewdarkOfTheIceBarrier, axeRaider, pilgrimOfTheIceBarrier, cryomancerOfTheIceBarrier,
      strategistOfTheIceBarrier];
    let n := [naturiaCosmobeet, axeRaider, naturiaGuardian];
    [see (s [caravanOfTheIceBarrier] [] d i [umi]) (a [0, 2]), see (s [caravanOfTheIceBarrier] [] d i [umi]) (a [0, 1]),
      see (s [caravanOfTheIceBarrier] [] d i []) (a [0, 2]), see (s [caravanOfTheIceBarrier] [] [] i [umi]) (a [0, 2]),
      see (s [caravanOfTheIceBarrier] [] d i [umi, umi]) (a [0, 2] ++ a [1, 2]),
      see (s [naturiaMarron] [] d n []) (a [0, 2]), see (s [naturiaMarron] [] [] n []) (a [0, 2]),
      see (s [] [naturiaMarron] (d ++ [axeRaider, naturiaCosmobeet, naturiaGuardian]) n [])
        ([.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 4 false))] ++ a [0, 3]),
      see (s [regulus] [] d [darkHole, umi, axeRaider] []) (a [1]),
      see (s [regulus] [] d [darkHole, umi, axeRaider] []) (a [0])] =
    [some [["地碎"], ["地割", "火球", "冰结界的修验者", "冰结界的水影"], ["巨斧袭击者", "冰结界的术者", "冰结界的军师"], ["海"]], none, none, none,
      none, some [["地碎"], ["地割", "火球", "自然守护者", "自然甜菜菊"], ["巨斧袭击者"], []], none, some [["地碎"], ["地割", "火球",
      "巨斧袭击者", "自然守护者", "自然甜菜菊", "自然甜菜菊"], ["巨斧袭击者", "自然守护者"], []], some [[], ["地碎", "地割", "火球", "海"], ["黑洞",
      "巨斧袭击者"], []], none] := by decide +kernel

/-- 反转效果：光道贼猫 雷喵（1 只「光道」怪兽，抽 1 张；卡组空的时候也必须发动，抽到的就是刚回到卡组的那张）、死亡精怪（自己墓地 1 张卡，对方墓地的不行）。结果是（自己的手卡、卡组、墓地） -/
theorem puzzle721_flip_rules :
    let s := fun (m : Card) (d g o : List Card) => State.setup
      { monsters := [m.toMonster .faceDown], deck := d, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet], grave := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let d := [smashingGround, fissure];
    let a := fun t => [Action.changePosition 0, .trigger 0 (some t), .pass, .pass];
    let g := [axeRaider, jainLightswornPaladin, hinotama, shireLightswornSpirit];
    let r := rinyanLightswornRogue;
    [see (s r d g []) (a (.graves [1] [])), see (s r d g []) (a (.graves [0] [])),
      see (s r [] g []) (a (.graves [3] [])), see (s r d g []) (a (.graves [1, 3] [])),
      see (s desFeralImp d g [geminiElf]) (a (.graves [2] [])),
      see (s desFeralImp d g [geminiElf]) (a (.graves [] [0]))] =
    [some [["地碎"], ["地割", "光道圣骑士 简"], ["巨斧袭击者", "火球", "光道圣灵 夏尔"]], none, some [["光道圣灵 夏尔"], [],
      ["巨斧袭击者", "光道圣骑士 简", "火球"]], none, some [[], ["地碎", "地割", "火球"], ["巨斧袭击者", "光道圣骑士 简", "光道圣灵 夏尔"]],
      none] := by decide +kernel

/-! ## 残局 722：暗之量产工厂

自己手卡有暗之量产工厂（墓地 2 只通常怪兽加入手卡）和融合，额外卡组有元素英雄 火焰翼侠（攻 2100；战斗破坏怪兽送去墓地的话，给与那只怪兽的攻击力数值的伤害）和元素英雄 雷霆巨人（攻 2400），
墓地有元素英雄 电光侠、元素英雄 羽翼侠、元素英雄 黏土侠、元素英雄 爆热女郎和紫翠玉龙（攻 2000）；对手场上有牛头人（攻 1700）和守备表示的圣精灵（攻 800 / 守 2000），基本分 2100。

拿回来的是元素英雄 羽翼侠和元素英雄 爆热女郎：400 + 1700。 -/

def puzzle722 (lp : Nat) : State :=
  State.setup { hand := [darkFactoryOfMassProduction, polymerization],
                extra := [elementalHEROFlameWingman, elementalHEROThunderGiant],
                grave := [elementalHEROSparkman, elementalHEROAvian, elementalHEROClayman, elementalHEROBurstinatrix,
                  alexandriteDragon] }
    { lp, monsters := [battleOx.toMonster, mysticalElf.toMonster .defense] }

theorem puzzle722_line :
    (puzzle722 2100).isLethal [.activate 0 (some (.graves [1, 3] [])), .pass, .pass, .activate 0 none, .pass,
      .pass, .choose (some (.fusion 0 [0, 1] [] false)), .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass] = true := by decide +kernel

theorem puzzle722_wins : (puzzle722 2100).Wins := by win_search

theorem puzzle722_lp2101 : ¬ (puzzle722 2101).Wins := by no_win_search

/-- 暗之量产工厂（2 只通常怪兽）、海上打捞（2 只攻击力 1500 以下的水属性怪兽）：正好 2 只，融合怪兽、效果怪兽不是通常怪兽。对手的 D.D.乌鸦除外了其中 1 只的话，剩下的那只还是加入手卡；
额外卡组的怪兽回到额外卡组。结果是（自己的手卡、墓地、额外卡组） -/
theorem puzzle722_rules :
    let s := fun (h g : List Card) => State.setup
      { hand := h, deck := [oops], grave := g }
      { hand := [dDCrow], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave, t.me.extra].map fun l => l.map (·.name);
    let a := fun (l : List Nat) => [Action.activate 0 (some (.graves l [])), .pass, .pass];
    let f := darkFactoryOfMassProduction;
    let g := [axeRaider, sabersaurus, { gemKnightPearl with proper := true }, geminiElf, darkResonator, hinotama];
    let w := [aquaSnake, { elementalHEROMariner with proper := true }, greatWhite, hyo, hinotama];
    [see (s [f, hinotama] g) (a [0, 3]), see (s [f] g) (a [0, 2]), see (s [f] g) (a [0, 4]), see (s [f] g) (a [0]),
      see (s [f] g) (a [0, 1, 3]),
      see (s [f] g) [.activate 0 (some (.graves [0, 3] [])), .activate 0 (some (.grave .mine 0)), .pass, .pass],
      see (s [f] g) [.activate 0 (some (.graves [0, 3] [])), .activate 0 (some (.grave .mine 1)), .pass, .pass],
      see (s [salvage] w) (a [1, 3]), see (s [salvage] w) (a [0, 2])] =
    [some [["火球", "巨斧袭击者", "双生精灵"], ["剑角龙", "宝石骑士·珍珠", "暗黑共鸣者", "火球", "暗之量产工厂"], []], none, none, none, none,
      some [["双生精灵"], ["剑角龙", "宝石骑士·珍珠", "暗黑共鸣者", "火球", "暗之量产工厂"], []], some [["巨斧袭击者", "双生精灵"], ["宝石骑士·珍珠",
      "暗黑共鸣者", "火球", "暗之量产工厂"], []], some [["冰"], ["水蛇", "大白鲨", "火球", "海上打捞"], ["元素英雄 水手侠"]], none] := by decide +kernel

/-- 电池回收（攻击力 1500 以下的雷族怪兽）、噩梦再临（守备力 0 的暗属性怪兽；连接怪兽没有守备力，流量幽灵不能选）、星圣的超新生（「星圣」怪兽；这回合不能进行战斗阶段）、
守墓的石板（「守墓」怪兽）、急速充电器（4 星以下的「电池人」怪兽）。结果是（自己的手卡、墓地） -/
theorem puzzle722_pairs_rules :
    let s := fun (h g : List Card) => State.setup
      { hand := h, deck := [oops], grave := g, monsters := [axeRaider.toMonster] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave].map fun l => l.map (·.name);
    let a := fun (l : List Nat) => [Action.activate 0 (some (.graves l [])), .pass, .pass];
    let u := [wattkid, sangaOfTheThunder, batteryman9Volt, thunderKid, axeRaider];
    let n := [armoredZombie, axeRaider, dragonZombie, summonedSkull, trafficGhost];
    let c := [constellarAcubens, axeRaider, constellarSheratan, { constellarOmega with proper := true }];
    let k := [gravekeepersGuard, axeRaider, gravekeepersSpy];
    let b := [batteryman9Volt, wattkid, batterymanAA, batterymanCharger];
    [see (s [recyclingBatteries] u) (a [0, 2]), see (s [recyclingBatteries] u) (a [0, 1]),
      see (s [recurringNightmare] n) (a [0, 2]), see (s [recurringNightmare] n) (a [0, 3]),
      see (s [recurringNightmare] n) (a [0, 4]),
      see (s [constellarStarCradle] c) (a [0, 3]), see (s [constellarStarCradle] c) (a [0, 1]),
      see (s [constellarStarCradle] c) (a [0, 2] ++ [.toBattle]),
      see (s [gravekeepersStele] k) (a [0, 2]), see (s [gravekeepersStele] k) (a [0, 1]),
      see (s [quickCharger] b) (a [0, 2]), see (s [quickCharger] b) (a [0, 1]), see (s [quickCharger] b) (a [0, 3])] =
    [some [["电气小子", "电池人-角型"], ["雷魔神-桑迦", "雷电小子", "巨斧袭击者", "电池回收"]], none, some [["铠武者僵尸", "龙僵尸"], ["巨斧袭击者",
      "恶魔召唤", "流量幽灵", "噩梦再临"]], none, none, some [["星圣·柳宿增三"], ["巨斧袭击者", "星圣·娄宿一", "星圣的超新生"]], none, none,
      some [["守墓的番兵", "守墓的侦察者"], ["巨斧袭击者", "守墓的石板"]], none, some [["电池人-角型", "电池人-单三型"], ["电气小子", "充电池人",
      "急速充电器"]], none, none] := by decide +kernel

/-- 暗黑爆发（1 只攻击力 1500 以下的暗属性怪兽）、救魔之标（1 只魔法师族效果怪兽，1 回合只能发动 1 张）、石油采掘（最多 2 只卡名不同的 4 星以下的炎属性怪兽，1 回合只能发动 1 张）。
结果是（自己的手卡、墓地） -/
theorem puzzle722_one_rules :
    let s := fun (h g : List Card) => State.setup
      { hand := h, deck := [oops], grave := g } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave].map fun l => l.map (·.name);
    let a := fun t => [Action.activate 0 (some t), .pass, .pass];
    let g := [armoredZombie, summonedSkull, darkResonator, dunamesDarkWitch];
    let m := [strategistOfTheIceBarrier, mysticalElf, axeRaider, gravekeepersSpy];
    let o := [darkfireSoldier1, darkfireSoldier1, hinotamaSoul, mrVolcano, axeRaider, fireyarou];
    [see (s [darkEruption] g) (a (.grave .mine 2)), see (s [darkEruption] g) (a (.grave .mine 1)),
      see (s [darkEruption] g) (a (.grave .mine 3)),
      see (s [dwimmeredPath, dwimmeredPath] m) (a (.grave .mine 0)),
      see (s [dwimmeredPath, dwimmeredPath] m) (a (.grave .mine 1)),
      see (s [dwimmeredPath, dwimmeredPath] m) (a (.grave .mine 0) ++ a (.grave .mine 2)),
      see (s [oil] o) (a (.graves [0, 2] [])), see (s [oil] o) (a (.graves [5] [])),
      see (s [oil] o) (a (.graves [0, 1] [])), see (s [oil] o) (a (.graves [0, 3] [])),
      see (s [oil, oil] o) (a (.graves [0] []) ++ a (.graves [1] []))] =
    [some [["暗黑共鸣者"], ["铠武者僵尸", "恶魔召唤", "神力女武神", "暗黑爆发"]], none, none, some [["救魔之标", "冰结界的军师"], ["圣精灵",
      "巨斧袭击者", "守墓的侦察者", "救魔之标"]], none, none, some [["燃烧士兵", "史汀"], ["燃烧士兵", "火山先生", "巨斧袭击者", "炎之魔神", "石油采掘"]],
      some [["炎之魔神"], ["燃烧士兵", "燃烧士兵", "史汀", "火山先生", "巨斧袭击者", "石油采掘"]], none, none, none] := by decide +kernel

/-- 假面变化（密码 21143940）的替身：假面充能把它从墓地加入手卡。

导入不了（把怪兽送去墓地，再从额外卡组特殊召唤相同属性的「假面英雄」怪兽），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）。 -/
def maskChange : Card :=
  { name := "假面变化", kind := .spell .quick .nothing, series := ["Change"], ifControl := [{ count := 99 }] }

/-- 地缚神 卡帕克·阿普（密码 46263076）的替身：地缚神的复活把它从墓地加入手卡。

导入不了（场上没有场地魔法就破坏），这里只写卡名和数值。 -/
def earthboundImmortalCcapacApu : Card :=
  { name := "地缚神 卡帕克·阿普",
    kind := .monster { level := 10, atk := 3000, dfn := 2500, race := .fiend, attr := .dark },
    series := ["Earthbound", "Earthbound Immortal"] }

/-- 两种卡各 1 张：假面充能（1 只「英雄」怪兽和 1 张「变化」速攻魔法卡；怪兽被 D.D.乌鸦除外了的话，魔法卡还是加入手卡）、地缚神的复活（丢弃 1 张手卡，1 只「地缚神」怪兽和 1 张场地魔法卡；
对象可以是刚丢弃的场地魔法卡，但丢弃之前墓地里就要有场地魔法卡）。死者转生拿回来的融合怪兽也回到额外卡组。结果是（自己的手卡、墓地、额外卡组） -/
theorem puzzle722_two_rules :
    let s := fun (h g : List Card) => State.setup
      { hand := h, deck := [oops], grave := g }
      { hand := [dDCrow], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave, t.me.extra].map fun l => l.map (·.name);
    let a := fun (l c : List Nat) => [Action.activate 0 (some (.graves l [])) c];
    let g := [elementalHEROSparkman, maskChange, { elementalHEROFlameWingman with proper := true },
      mysticalSpaceTyphoon, axeRaider];
    let e := [earthboundImmortalCcapacApu, umi, axeRaider];
    let r := earthboundImmortalRevival;
    let p := [.pass, .pass];
    [see (s [maskCharge] g) (a [0, 1] [] ++ p), see (s [maskCharge] g) (a [1, 2] [] ++ p),
      see (s [maskCharge] g) (a [0, 2] []), see (s [maskCharge] g) (a [0, 3] []), see (s [maskCharge] g) (a [1, 4] []),
      see (s [maskCharge] g) (a [0, 1] [] ++ [.activate 0 (some (.grave .mine 0)), .pass, .pass]),
      see (s [r, yami, hinotama] e) (a [0, 1] [1] ++ p), see (s [r, yami, hinotama] e) (a [0, 3] [0] ++ p),
      see (s [r, yami, hinotama] e) (a [0, 2] [0]), see (s [r] e) (a [0, 1] []),
      see (s [monsterReincarnation, hinotama] g) ([.activate 0 (some (.grave .mine 2)) [0]] ++ p)] =
    [some [["元素英雄 电光侠", "假面变化"], ["元素英雄 火焰翼侠", "旋风", "巨斧袭击者", "假面充能"], []], some [["假面变化"], ["元素英雄 电光侠", "旋风",
      "巨斧袭击者", "假面充能"], ["元素英雄 火焰翼侠"]], none, none, none, some [["假面变化"], ["元素英雄 火焰翼侠", "旋风", "巨斧袭击者", "假面充能"],
      []], some [["暗", "地缚神 卡帕克·阿普", "海"], ["巨斧袭击者", "火球", "地缚神的复活"], []], some [["火球", "地缚神 卡帕克·阿普", "暗"],
      ["海", "巨斧袭击者", "地缚神的复活"], []], none, none, some [[], ["元素英雄 电光侠", "假面变化", "旋风", "巨斧袭击者", "火球", "死者转生"],
      ["元素英雄 火焰翼侠"]]] := by decide +kernel

/-! ## 残局 723：噩梦再临

自己手卡有噩梦再临（墓地 2 只守备力 0 的暗属性怪兽加入手卡）和火球（500 伤害），墓地有限界龙 施瓦西龙（攻 2000；对方场上有攻击力 2000 以上的怪兽的话可以从手卡特殊召唤）、铠武者僵尸（攻 1500）、
迷雾恶魔（5 星，攻 2400；可以不用解放作召唤）、巨斧袭击者和过迟的兽人（攻 2200；召唤的回合不能攻击）；对手场上有诅咒之龙（攻 2000）和牛头人（攻 1700），基本分 1200。

拿回来的是限界龙 施瓦西龙和迷雾恶魔，一只特殊召唤，一只召唤：400 + 300 + 500。 -/

def puzzle723 (lp : Nat) : State :=
  State.setup { hand := [recurringNightmare, hinotama],
                grave := [schwarzschildLimitDragon, armoredZombie, mistArchfiend, axeRaider, tardyOrc] }
    { lp, monsters := [curseOfDragon.toMonster, battleOx.toMonster] }

theorem puzzle723_line :
    (puzzle723 1200).isLethal [.activate 0 (some (.graves [0, 2] [])), .pass, .pass, .activate 0 none, .pass,
      .pass, .summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle723_wins : (puzzle723 1200).Wins := by win_search

theorem puzzle723_lp1201 : ¬ (puzzle723 1201).Wins := by no_win_search

/-- 陷阱卡：来自暗黑的军势（2 只「暗黑界」怪兽加入手卡，魔法卡不行）、仪水镜的瞑想术（给对方看手卡 1 张仪式魔法卡，2 只「遗式」怪兽加入手卡）、希望之光（2 只光属性怪兽回到卡组）、
火山充能（最多 3 只「火山」怪兽回到卡组，陷阱卡不行）。结果是（自己的手卡、卡组、墓地） -/
theorem puzzle723_rules :
    let s := fun (h : List Card) (c : Card) (g : List Card) => State.setup
      { hand := h, spellTraps := [c.toSet], deck := [oops], grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let a := fun (l c : List Nat) => [Action.activateSet 0 (some (.graves l [])) c, .pass, .pass];
    let d := [zureKnightOfDarkWorld, axeRaider, grenTacticianOfDarkWorld, darkWorldDealings];
    let g := [gishkiAbyss, axeRaider, gishkiBeast];
    let w := [mysticalElf, axeRaider, alexandriteDragon, hinotama];
    let v := [volcanicRat, volcanicSlicer, axeRaider, volcanicRocket, volcanicRecharge];
    [see (s [] theForcesOfDarkness d) (a [0, 2] []), see (s [] theForcesOfDarkness d) (a [0, 3] []),
      see (s [hinotama, blackLusterRitual] aquamirrorMeditation g) (a [0, 2] [6]),
      see (s [hinotama, blackLusterRitual] aquamirrorMeditation g) (a [0, 1] [6]),
      see (s [hinotama] aquamirrorMeditation g) (a [0, 2] []),
      see (s [] rayOfHope w) (a [0, 2] []), see (s [] rayOfHope w) (a [0, 1] []),
      see (s [] volcanicRecharge v) (a [0, 1, 3] []), see (s [] volcanicRecharge v) (a [1] []),
      see (s [] volcanicRecharge v) (a [0, 4] [])] =
    [some [["暗黑界的骑士 祖尔", "暗黑界的策士 格林"], ["误爆"], ["巨斧袭击者", "暗黑界的取引", "来自暗黑的军势"]], none, some [["火球", "混沌的仪式",
      "遗式深渊鲛", "遗式兽"], ["误爆"], ["巨斧袭击者", "仪水镜的瞑想术"]], none, none, some [[], ["误爆", "紫翠玉龙", "圣精灵"], ["巨斧袭击者",
      "火球", "希望之光"]], none, some [[], ["误爆", "火山火箭弹", "火山利刃", "火山鼠"], ["巨斧袭击者", "火山充能", "火山充能"]], some [[],
      ["误爆", "火山利刃"], ["火山鼠", "巨斧袭击者", "火山火箭弹", "火山充能", "火山充能"]], none] := by decide +kernel

/-- 补充要员：自己墓地有 5 只以上的怪兽才能发动，最多 3 只攻击力 1500 以下的效果怪兽以外的怪兽加入手卡。结果是（自己的手卡、墓地） -/
theorem puzzle723_backup_rules :
    let s := fun (g : List Card) => State.setup
      { spellTraps := [backupSoldier.toSet], deck := [oops], grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave].map fun l => l.map (·.name);
    let a := fun (l : List Nat) => [Action.activateSet 0 (some (.graves l [])), .pass, .pass];
    let g := [mysticalElf, axeRaider, darkResonator, hinotama, charcoalInpachi, hyo];
    [see (s g) (a [0, 4, 5]), see (s g) (a [4]), see (s g) (a [0, 1]), see (s g) (a [0, 2]),
      see (s (g.take 5)) (a [0, 4])] =
    [some [["圣精灵", "大木炭18", "冰"], ["巨斧袭击者", "暗黑共鸣者", "火球", "补充要员"]], some [["大木炭18"], ["圣精灵", "巨斧袭击者", "暗黑共鸣者",
      "火球", "冰", "补充要员"]], none, none, none] := by decide +kernel

/-- 双方墓地的卡：转生的预言（正好 2 张，哪一方的都可以，各自回到持有者的卡组）、愚蠢的转生（对方墓地 1 张卡）、恶魔的叹息（对方墓地 1 只怪兽，之后可以从自己的卡组把 1 只恶魔族怪兽送去墓地；卡组里没有也能发动）。
结果是（自己的卡组、墓地，对手的卡组、墓地、额外卡组） -/
theorem puzzle723_both_rules :
    let s := fun (h : List Card) (t : List SetCard) (d g o e : List Card) => State.setup
      { hand := h, spellTraps := t, deck := d, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet], deck := [umi], grave := o, extra := e };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.deck, t.me.grave, t.opp.deck, t.opp.grave, t.opp.extra].map fun l => l.map (·.name);
    let p := [.pass, .pass];
    let u := fun t => [Action.activateSet 0 (some t)] ++ p;
    let a := fun t => [Action.activate 0 (some t)] ++ p;
    let g := [axeRaider, hinotama];
    let k := { gaiaKnightTheForceOfEarth with proper := true };
    let o := [geminiElf, k, darkHole];
    let x := theTransmigrationProphecy.toSet;
    let f := fiendGriefing.toSet;
    let d := [oops, archfiendSoldier];
    [see (s [] [x] [oops] g o []) (u (.graves [1] [1])), see (s [] [x] [oops] g o []) (u (.graves [] [0, 2])),
      see (s [] [x] [oops] g o []) (u (.graves [] [0])), see (s [] [x] [oops] g o []) (u (.graves [0, 1] [0])),
      see (s [foolishReturn] [] [oops] g o []) (a (.graves [] [2])),
      see (s [foolishReturn] [] [oops] g o []) (a (.graves [0] [])),
      see (s [] [f] d g o []) (u (.graves [] [0]) ++ [.choose (some (.deck 1 false))]),
      see (s [] [f] d g o []) (u (.graves [] [1]) ++ [.choose none]),
      see (s [] [f] [oops] g o []) (u (.graves [] [0])), see (s [] [f] d g o []) (u (.graves [] [2])),
      see (s [] [f] d g o []) (u (.graves [0] []))] =
    [some [["误爆", "火球"], ["巨斧袭击者", "转生的预言"], ["海"], ["双生精灵", "黑洞"], ["大地之骑士 盖亚骑士"]], some [["误爆"], ["巨斧袭击者",
      "火球", "转生的预言"], ["海", "黑洞", "双生精灵"], ["大地之骑士 盖亚骑士"], []], none, none, some [["误爆"], ["巨斧袭击者", "火球",
      "愚蠢的转生"], ["海", "黑洞"], ["双生精灵", "大地之骑士 盖亚骑士"], []], none, some [["误爆"], ["巨斧袭击者", "火球", "恶魔的叹息", "恶魔士兵"],
      ["海", "双生精灵"], ["大地之骑士 盖亚骑士", "黑洞"], []], some [["误爆", "恶魔士兵"], ["巨斧袭击者", "火球", "恶魔的叹息"], ["海"], ["双生精灵",
      "黑洞"], ["大地之骑士 盖亚骑士"]], some [["误爆"], ["巨斧袭击者", "火球", "恶魔的叹息"], ["海", "双生精灵"], ["大地之骑士 盖亚骑士", "黑洞"], []],
      none, none] := by decide +kernel

/-- 四次元之墓：正好 2 只「LV」怪兽，磁力召唤圆 LV2 是魔法卡，不行；其中 1 只被 D.D.乌鸦除外了的话，剩下的还是回到卡组。结果是（自己的卡组、墓地） -/
theorem puzzle723_lv_rules :
    let s := fun (g : List Card) => State.setup
      { hand := [theGraveyardInTheFourthDimension], deck := [oops], grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet], hand := [dDCrow] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.deck, t.me.grave].map fun l => l.map (·.name);
    let a := fun (l : List Nat) => [Action.activate 0 (some (.graves l []))];
    let g := [armedDragonLV3, axeRaider, horusTheBlackFlameDragonLV6, magnetCircleLV2];
    [see (s g) (a [0, 2] ++ [.pass, .pass]), see (s g) (a [0, 1]), see (s g) (a [0, 3]), see (s g) (a [0]),
      see (s g) (a [0, 2] ++ [.activate 0 (some (.grave .mine 2)), .pass, .pass])] =
    [some [["误爆", "荷鲁斯之黑炎龙 LV6", "武装龙 LV3"], ["巨斧袭击者", "磁力召唤圆 LV2", "四次元之墓"]], none, none, none, some [["误爆",
      "武装龙 LV3"], ["巨斧袭击者", "磁力召唤圆 LV2", "四次元之墓"]]] := by decide +kernel

/-! ## 残局 724：薰风的旋风

自己场上只有里侧表示的薰风的旋风（自己场上没有怪兽的话可以发动：墓地 2 只「薰风」怪兽洗回卡组，然后从卡组把 1 只守备力 1000 以下的「薰风」怪兽特殊召唤），手卡有冰（攻 800），卡组有薰风鹏（攻 500），
墓地有薰风鹫（攻 1000）、薰风的贤者 温达尔（攻 2000 / 守 1000）和薰风的疾风 莉兹（攻 1900 / 守 1400）；对手场上有巨斧袭击者（攻 1700），基本分 1100。

洗回卡组的薰风的贤者 温达尔马上就能特殊召唤；冰要等场上的陷阱用完再召唤：300 + 800。 -/

def puzzle724 (lp : Nat) : State :=
  State.setup { hand := [hyo], deck := [gustoGulldo], grave := [gustoCodor, windaarSageOfGusto, reezeWhirlwindOfGusto],
                spellTraps := [whirlwindOfGusto.toSet] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle724_line :
    (puzzle724 1100).isLethal [.activateSet 0 (some (.graves [0, 1] [])) [], .pass, .pass,
      .choose (some (.deck 1 false)), .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle724_wins : (puzzle724 1100).Wins := by win_search

theorem puzzle724_lp1101 : ¬ (puzzle724 1101).Wins := by no_win_search

/-- 薰风的旋风：自己场上有怪兽的话不能发动；发动的时候卡组里就要有守备力 1000 以下的「薰风」怪兽，洗回去的不算；特殊召唤的可以是刚洗回去的，守备力 1400 的薰风的疾风 莉兹不行。
其中 1 只被 D.D.乌鸦除外了的话，什么都不处理。结果是（怪兽和表示形式，自己的卡组、墓地） -/
theorem puzzle724_rules :
    let s := fun (m : List Monster) (d g : List Card) => State.setup
      { spellTraps := [whirlwindOfGusto.toSet], monsters := m, deck := d, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet], hand := [dDCrow] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos), [t.me.deck, t.me.grave].map fun l => l.map (·.name));
    let a := fun (l : List Nat) => [Action.activateSet 0 (some (.graves l []))];
    let p := [.pass, .pass];
    let g := [windaarSageOfGusto, axeRaider, reezeWhirlwindOfGusto, gustoCodor];
    let d := [oops, gustoGulldo];
    [see (s [] d g) (a [0, 2] ++ p ++ [.choose (some (.deck 3 false))]),
      see (s [] d g) (a [0, 2] ++ p ++ [.choose (some (.deck 1 true))]),
      see (s [] d g) (a [0, 2] ++ p ++ [.choose (some (.deck 2 false))]),
      see (s [] [oops] g) (a [0, 3]), see (s [axeRaider.toMonster] d g) (a [0, 2]), see (s [] d g) (a [0, 1]),
      see (s [] d g) (a [0, 2] ++ [.activate 0 (some (.grave .mine 0))] ++ p),
      see (s [] d g) (a [0, 2] ++ [.activate 0 (some (.grave .mine 1))] ++ p ++ [.choose (some (.deck 1 true))])] =
    [some ([("薰风的贤者 温达尔", .attack)], [["误爆", "薰风鹏", "薰风的疾风 莉兹"], ["巨斧袭击者", "薰风鹫", "薰风的旋风"]]), some ([("薰风鹏",
      .defense)], [["误爆", "薰风的疾风 莉兹", "薰风的贤者 温达尔"], ["巨斧袭击者", "薰风鹫", "薰风的旋风"]]), none, none, none, none,
      some ([], [["误爆", "薰风鹏"], ["巨斧袭击者", "薰风的疾风 莉兹", "薰风鹫", "薰风的旋风"]]), some ([("薰风鹏", .defense)], [["误爆",
      "薰风的疾风 莉兹", "薰风的贤者 温达尔"], ["薰风鹫", "薰风的旋风"]])] := by decide +kernel

/-- 烈风之空牙团（自己墓地 1 只「空牙团」怪兽守备表示特殊召唤，1 回合只能发动 1 张）、降灵的仪式（自己墓地 1 只「守墓」怪兽特殊召唤）：对方墓地的都不行。结果是（怪兽和表示形式，自己的手卡、墓地） -/
theorem puzzle724_reborn_rules :
    let s := fun (h : List Card) (t : List SetCard) (g o : List Card) => State.setup
      { hand := h, spellTraps := t, deck := [oops], grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet], grave := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos), [t.me.hand, t.me.grave].map fun l => l.map (·.name));
    let p := [.pass, .pass];
    let a := fun t => [Action.activate 0 (some t)] ++ p;
    let u := fun t => [Action.activateSet 0 (some t)] ++ p;
    let m := mayhemFurHire;
    let r := riteOfSpirit.toSet;
    let g := [axeRaider, sealStrategistFurHire, beatBladesmanFurHire, gravekeepersSpearSoldier, gravekeepersGuard];
    [see (s [m, m] [] g []) (a (.grave .mine 1)), see (s [m, m] [] g []) (a (.grave .mine 0)),
      see (s [m, m] [] g []) (a (.grave .mine 1) ++ a (.grave .mine 1)),
      see (s [m, m] [] g [sealStrategistFurHire]) (a (.grave .opp 0)),
      see (s [] [r] g []) (u (.grave .mine 3)), see (s [] [r] g []) (u (.grave .mine 0)),
      see (s [] [r] g [gravekeepersSpy]) (u (.grave .opp 0))] =
    [some ([("空牙团的参谋 西尔", .defense)], [["烈风之空牙团"], ["巨斧袭击者", "空牙团的剑士 比特", "守墓的长枪兵", "守墓的番兵", "烈风之空牙团"]]), none,
      none, none, some ([("守墓的长枪兵", .attack)], [[], ["巨斧袭击者", "空牙团的参谋 西尔", "空牙团的剑士 比特", "守墓的番兵", "降灵的仪式"]]),
      none, none] := by decide +kernel

/-! ## 残局 725：磁力变换

自己场上有里侧表示的磁力变换（墓地最多 3 只 4 星以下的「磁石战士」怪兽加入手卡），墓地有另一张磁力变换（把它除外，除外的 1 只 4 星以下的「磁石战士」怪兽特殊召唤；送去墓地的回合不能用）、磁石战士α（攻 1400）
和磁石战士γ（攻 1500），除外的卡有磁石战士β（攻 1700）；对手场上有冰（攻 800），基本分 2400。

场上的那张拿回磁石战士γ来召唤，墓地的那张把磁石战士β特殊召唤：900 + 1500。 -/

def puzzle725 (lp : Nat) : State :=
  State.setup { grave := [magnetConversion, alphaTheMagnetWarrior, gammaTheMagnetWarrior],
                banished := [betaTheMagnetWarrior],
                spellTraps := [magnetConversion.toSet] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle725_line :
    (puzzle725 2400).isLethal [.activateSet 0 (some (.graves [2] [])) [], .pass, .pass,
      .activateGrave 0 (some (.banished .mine 0)) [], .pass, .pass, .summon 0 [], .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle725_wins : (puzzle725 2400).Wins := by win_search

theorem puzzle725_lp2401 : ¬ (puzzle725 2401).Wins := by no_win_search

/-- 磁力变换：最多 3 只，要是 4 星以下的「磁石战士」怪兽；墓地的效果把除外的 1 只特殊召唤，送去墓地的回合不能用。结果是（自己的手卡、怪兽、墓地、除外的卡） -/
theorem puzzle725_rules :
    let s := fun (t : List SetCard) (g b : List Card) => State.setup
      { spellTraps := t, deck := [oops], grave := g, banished := b }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let p := [.pass, .pass];
    let u := fun (l : List Nat) => [Action.activateSet 0 (some (.graves l []))] ++ p;
    let k := fun (i j : Nat) => [Action.activateGrave i (some (.banished .mine j))] ++ p;
    let c := magnetConversion;
    let g := [alphaTheMagnetWarrior, betaTheElectromagnetWarrior, axeRaider, gammaTheMagnetWarrior,
      alphaTheMagnetWarrior];
    [see (s [c.toSet] g []) (u [0, 1, 3]), see (s [c.toSet] g []) (u [4]), see (s [c.toSet] g []) (u [0, 1, 3, 4]),
      see (s [c.toSet] g []) (u [0, 2]), see (s [] [axeRaider, c] g) (k 1 1), see (s [] [axeRaider, c] g) (k 1 2),
      see (s [c.toSet] g g) (u [0] ++ k 4 1)] =
    [some [["磁石战士α", "电磁石战士β", "磁石战士γ"], [], ["巨斧袭击者", "磁石战士α", "磁力变换"], []], some [["磁石战士α"], [], ["磁石战士α",
      "电磁石战士β", "巨斧袭击者", "磁石战士γ", "磁力变换"], []], none, none, some [[], ["电磁石战士β"], ["巨斧袭击者"], ["磁石战士α", "巨斧袭击者",
      "磁石战士γ", "磁石战士α", "磁力变换"]], none, none] := by decide +kernel

/-- 「这个卡名的①②的效果 1 回合各能使用 1 次」：溟界之滓-纳娅从手卡送去墓地，把卡组的 1 只光属性爬虫类族怪兽送去墓地，同一回合还能用另一只（或者同一只）召唤·特殊召唤成功时的效果，
但是第二只不能再从手卡发动，召唤成功时的效果也不能用第二次。结果是（自己的手卡、怪兽、墓地） -/
theorem puzzle725_nauya_rules :
    let y := nauyaTheOgdoadicRemnant;
    let s := State.setup { hand := [y, y, monsterReborn], deck := [crocodile, ogdoadicCalling, crocodile, oops] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun l => (s.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let p := [.pass, .pass];
    let h := [Action.activate 0 none] ++ p ++ [.choose (some (.deck 0 false))];
    let c := [Action.trigger 0 none] ++ p ++ [.choose (some (.deck 0 false))];
    [see (h ++ .summon 0 [] :: c), see (h ++ [.activate 0 none]), see (h ++ .summon 0 [] :: .pass :: p),
      see (h ++ [.activate 1 (some (.grave .mine 0))] ++ p ++ c),
      see (h ++ [.activate 1 (some (.grave .mine 0))] ++ p ++ c ++ [.summon 0 [], .trigger 0 none])] =
    [some [["死者苏生", "溟界的呼蛟"], ["溟界之滓-纳娅"], ["溟界之滓-纳娅", "卡骆鳄鱼"]], none, some [["死者苏生"], ["溟界之滓-纳娅"], ["溟界之滓-纳娅",
      "卡骆鳄鱼"]], some [["溟界之滓-纳娅", "溟界的呼蛟"], ["溟界之滓-纳娅"], ["卡骆鳄鱼", "死者苏生"]], none] := by decide +kernel

/-- 对着自己发动的陷阱卡，连锁墓地里另一张磁力变换：它除外之后，墓地里剩下的对象的位置变了，但还是同一张卡，照样加入手卡、回到卡组。除外的那张也是对象的话：
贪欲之瓶 5 张都要在，什么都不做；转生的预言只处理剩下的那张。结果是（自己的手卡、怪兽、卡组、墓地、除外的卡） -/
theorem puzzle725_chain_rules :
    let c := magnetConversion;
    let s := fun (t : Card) (g : List Card) => State.setup
      { spellTraps := [t.toSet], deck := [oops, darkHole], grave := g, banished := [betaTheMagnetWarrior] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (t : Card) (g : List Card) (l : List Nat) (i : Nat) =>
      ((s t g).run [.activateSet 0 (some (.graves l [])), .pass, .activateGrave i (some (.banished .mine 0)), .pass,
        .pass]).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck, t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let x := gammaTheMagnetWarrior;
    let y := alphaTheMagnetWarrior;
    [see c [c, axeRaider, y, x] [2, 3] 0, see c [y, c, x] [0, 2] 1,
      see jarOfAvarice [axeRaider, c, hyo, umi, x] [0, 1, 2, 3, 4] 1,
      see jarOfAvarice [axeRaider, c, hyo, umi, x, oops] [0, 2, 3, 4, 5] 1,
      see theTransmigrationProphecy [axeRaider, c, x] [1, 2] 1] =
    [some [["磁石战士α", "磁石战士γ"], ["磁石战士β"], ["误爆", "黑洞"], ["巨斧袭击者", "磁力变换"], ["磁力变换"]], some [["磁石战士α", "磁石战士γ"],
      ["磁石战士β"], ["误爆", "黑洞"], ["磁力变换"], ["磁力变换"]], some [[], ["磁石战士β"], ["误爆", "黑洞"], ["巨斧袭击者", "冰", "海",
      "磁石战士γ", "贪欲之瓶"], ["磁力变换"]], some [["误爆"], ["磁石战士β"], ["黑洞", "误爆", "磁石战士γ", "海", "冰", "巨斧袭击者"], ["贪欲之瓶"],
      ["磁力变换"]], some [[], ["磁石战士β"], ["误爆", "黑洞", "磁石战士γ"], ["巨斧袭击者", "转生的预言"], ["磁力变换"]]] := by decide +kernel

end YuGiOh.Puzzles
