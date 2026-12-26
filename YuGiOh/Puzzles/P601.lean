import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 601～625

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 601：最古式念导

自己基本分 2000，场上有机界骑士 亚伯拉姆（念动力族，攻 2000）和力量注射师（念动力族，攻 1300，支付 600 基本分让念动力族怪兽的攻击力上升 500），
手卡有 2 张最古式念导（自己场上有念动力族怪兽时，破坏场上 1 张卡，自己受到 1000 伤害）；对手场上有紫翠玉龙（攻 2000），盖放着炸裂装甲，基本分 2300。

破坏紫翠玉龙的话，炸裂装甲会破坏机界骑士。破坏炸裂装甲，基本分变成 1000，再支付 600：机界骑士战斗破坏紫翠玉龙（500），力量注射师直接攻击（1800）。
第二张最古式念导是诱饵：再发动一张的话，自己的基本分就不够了。 -/

def puzzle601 (lp : Nat) : State :=
  State.setup { lp := 2000, monsters := [mekkKnightAvram.toMonster, powerInjector.toMonster],
                hand := [psychokinesis, psychokinesis] }
    { lp, monsters := [alexandriteDragon.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle601_line :
    (puzzle601 2300).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .ignite 1 [] none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle601_wins : (puzzle601 2300).Wins := by win_search

theorem puzzle601_lp2301 : ¬ (puzzle601 2301).Wins := by no_win_search

/-- 最古式念导需要自己场上有表侧表示的念动力族怪兽，可以破坏自己的卡；伤害只在真的破坏了的时候受到：连锁中对象已经离场、对象不会被破坏（两只武神器-道返互相保护）的话没有伤害。
结果是（双方的基本分，双方场上的怪兽和魔法·陷阱卡） -/
theorem puzzle601_rules :
    let s := fun (n : Nat) (m : List Monster) (o : List Monster) => State.setup
      { lp := n, monsters := m, hand := [psychokinesis], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := o, spellTraps := [sakuretsuArmor.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name) ++ p.spellTraps.map (·.card.name));
    let a := s 2000 [mekkKnightAvram.toMonster] [alexandriteDragon.toMonster];
    let w := s 2000 [mekkKnightAvram.toMonster] [bujingiWarg.toMonster .defense, bujingiWarg.toMonster .defense];
    [see a [.activate 0 (some (.monster .opp 0)), .pass, .pass],
      see a [.activate 0 (some (.monster .mine 0)), .pass, .pass],
      see a [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass],
      see a [.activate 0 (some (.spellTrap .opp 0)), .pass, .activateSet 0 (some (.spellTrap .opp 0)), .pass, .pass],
      see (s 1000 [mekkKnightAvram.toMonster] [alexandriteDragon.toMonster])
        [.activate 0 (some (.monster .opp 0)), .pass, .pass],
      see w [.activate 0 (some (.monster .opp 0)), .pass, .pass],
      see (s 2000 [axeRaider.toMonster] [alexandriteDragon.toMonster]) [.activate 0 (some (.monster .opp 0))],
      see (s 2000 [mekkKnightAvram.toMonster .faceDown] [alexandriteDragon.toMonster])
        [.activate 0 (some (.monster .opp 0))]] =
    [some ([1000, 8000], [["机界骑士 亚伯拉姆", "旋风"], ["炸裂装甲", "旋风"]]), some ([1000, 8000], [["旋风"], ["紫翠玉龙", "炸裂装甲",
      "旋风"]]), some ([1000, 8000], [["机界骑士 亚伯拉姆", "旋风"], ["紫翠玉龙", "旋风"]]), some ([2000, 8000], [["机界骑士 亚伯拉姆"],
      ["紫翠玉龙", "旋风"]]), some ([0, 8000], [["机界骑士 亚伯拉姆", "旋风"], ["炸裂装甲", "旋风"]]), some ([2000, 8000],
      [["机界骑士 亚伯拉姆", "旋风"], ["武神器-道返", "武神器-道返", "炸裂装甲", "旋风"]]), none, none] := by decide +kernel

/-- 本阵强袭破坏自己 1 只怪兽（里侧表示的也行），那之后把对方卡组最上面 2 张卡送去墓地，只剩 1 张的话送 1 张；没有破坏成功的话不送。
结果是（自己的怪兽，自己的墓地，对方的墓地，对方的卡组） -/
theorem puzzle601_ghq_rules :
    let s := fun (m : List Monster) (d : List Card) => State.setup
      { hand := [hyo], monsters := m, spellTraps := [assaultOnGHQ.toSet, mysticalSpaceTyphoon.toSet] }
      { hand := [hyo], monsters := [axeRaider.toMonster], deck := d,
        spellTraps := [raigekiBreak.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.grave.map (·.name), t.opp.grave.map (·.name), t.opp.deck.map (·.name)];
    let d := [geminiElf, hyo, axeRaider];
    let a := s [axeRaider.toMonster, summonedSkull.toMonster .faceDown] d;
    let w := s [bujingiWarg.toMonster .defense, bujingiWarg.toMonster .defense] d;
    [see a [.activateSet 0 (some (.monster .mine 0)), .pass, .pass],
      see a [.activateSet 0 (some (.monster .mine 1)), .pass, .pass],
      see a [.activateSet 0 (some (.monster .opp 0))],
      see a [.activateSet 0 (some (.monster .mine 0)), .activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass],
      see w [.activateSet 0 (some (.monster .mine 0)), .pass, .pass],
      see (s [axeRaider.toMonster] [geminiElf]) [.activateSet 0 (some (.monster .mine 0)), .pass, .pass]] =
    [some [["恶魔召唤"], ["巨斧袭击者", "本阵强袭"], ["双生精灵", "冰"], ["巨斧袭击者"]], some [["巨斧袭击者"], ["恶魔召唤", "本阵强袭"], ["双生精灵",
      "冰"], ["巨斧袭击者"]], none, some [["恶魔召唤"], ["巨斧袭击者", "本阵强袭"], ["冰", "雷破"], ["双生精灵", "冰", "巨斧袭击者"]],
      some [["武神器-道返", "武神器-道返"], ["本阵强袭"], [], ["双生精灵", "冰", "巨斧袭击者"]], some [[], ["巨斧袭击者", "本阵强袭"], ["双生精灵"],
      []]] := by decide +kernel

/-! ## 残局 602：灵魂捕获者、粉碎践踏

自己场上有紫翠玉龙（攻 2000），手卡有灵魂捕获者（破坏对方 1 只表侧表示怪兽，那之后对方回复 1000 基本分）、
粉碎践踏（自己场上有龙族怪兽时，破坏 1 张魔法·陷阱卡，给与那张卡的控制者 500 伤害）和加农炮兵（攻 1400，解放 1 只怪兽给与 500 伤害）；
对手场上有恶魔召唤（攻 2500），盖放着炸裂装甲，基本分 3900。

灵魂捕获者让对手的基本分变成 4900，粉碎践踏给与 500 伤害，两只怪兽直接攻击 3400，最后把两只怪兽都解放。粉碎践踏要在紫翠玉龙还在的时候发动。 -/

def puzzle602 (lp : Nat) : State :=
  State.setup { monsters := [alexandriteDragon.toMonster], hand := [soulTaker, stampingDestruction, cannonSoldier] }
    { lp, monsters := [summonedSkull.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle602_line :
    (puzzle602 3900).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .toMain2,
      .ignite 1 [0] none, .pass, .pass, .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

theorem puzzle602_wins : (puzzle602 3900).Wins := by win_search

theorem puzzle602_lp3901 : ¬ (puzzle602 3901).Wins := by no_win_search

/-- 灵魂捕获者只能选对方表侧表示的怪兽，破坏之后对方回复 1000；因为是「那之后」，对方的自然茄子的「可以」的诱发效果错过时点。给死者的供物只破坏，自然茄子可以发动。灵魂捕获者的对象变成里侧表示的话不破坏，也不回复。
粉碎践踏需要自己场上有龙族怪兽，伤害给与那张卡的控制者（自己的卡就是自己）；对象已经离场的话没有伤害。结果是（双方的基本分，[对方的怪兽，对方的手卡，对方的墓地，自己盖放的卡]） -/
theorem puzzle602_rules :
    let s := fun (h : Card) (m : Card) => State.setup
      { monsters := [m.toMonster], hand := [h], spellTraps := [bookOfMoon.toSet, mysticalSpaceTyphoon.toSet] }
      { monsters := [naturiaEggplant.toMonster], grave := [naturiaCliff],
        spellTraps := [sakuretsuArmor.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.opp.monsters.map (·.name), t.opp.hand.map (·.name), t.opp.grave.map (·.name),
        t.me.spellTraps.map (·.card.name)]);
    let a := s soulTaker alexandriteDragon;
    let b := s offeringsToTheDoomed alexandriteDragon;
    let c := s stampingDestruction alexandriteDragon;
    let hit := [Action.activate 0 (some (.monster .opp 0)), .pass, .pass];
    [see a hit,
      see a (hit ++ [.trigger 0 (some (.grave .opp 0))]),
      see b (hit ++ [.trigger 0 (some (.grave .opp 0)), .pass, .pass]),
      see a [.activate 0 (some (.monster .opp 0)), .pass, .activateSet 0 (some (.monster .opp 0)), .pass, .pass],
      see a [.activate 0 (some (.monster .mine 0))],
      see b [.activate 0 (some (.monster .mine 0)), .pass, .pass],
      see c [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass],
      see c [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass],
      see c [.activate 0 (some (.spellTrap .opp 0)), .pass, .activateSet 1 (some (.spellTrap .opp 0)), .pass, .pass],
      see (s stampingDestruction axeRaider) [.activate 0 (some (.spellTrap .opp 0))]] =
    [some ([8000, 9000], [[], [], ["自然壁", "自然茄子"], ["月之书", "旋风"]]), none, some ([8000, 8000], [[], ["自然壁"],
      ["自然茄子"], ["月之书", "旋风"]]), some ([8000, 8000], [["自然茄子"], [], ["自然壁"], ["旋风"]]), none, some ([8000, 8000],
      [["自然茄子"], [], ["自然壁"], ["月之书", "旋风"]]), some ([8000, 7500], [["自然茄子"], [], ["自然壁", "炸裂装甲"], ["月之书",
      "旋风"]]), some ([7500, 8000], [["自然茄子"], [], ["自然壁"], ["旋风"]]), some ([8000, 8000], [["自然茄子"], [], ["自然壁",
      "炸裂装甲"], ["月之书"]]), none] := by decide +kernel

/-! ## 残局 603：太阳交换

自己场上有光道龙 格拉古尼斯（攻 2000，墓地每有 1 种「光道」怪兽攻击力上升 300，贯穿），手卡有太阳交换（丢弃 1 只「光道」怪兽，抽 2 张，那之后从自己卡组上面把 2 张卡送去墓地）和
光道圣骑士 简（攻 1800）；卡组从上面开始是死者苏生、巨斧袭击者（攻 1700）、光道圣灵 夏尔和双生精灵（攻 1900）；对手场上有守备表示的岩石巨兵（守 2000），基本分 4200。

丢弃简，抽到死者苏生和巨斧袭击者，夏尔和双生精灵送去墓地。墓地有 2 种「光道」怪兽，格拉古尼斯的攻击力是 2600；死者苏生要特殊召唤双生精灵，
特殊召唤简的话格拉古尼斯的攻击力会下降。 -/

def puzzle603 (lp : Nat) : State :=
  State.setup { monsters := [gragonithLightswornDragon.toMonster],
                hand := [solarRecharge, jainLightswornPaladin],
                deck := [monsterReborn, axeRaider, shireLightswornSpirit, geminiElf] }
    { lp, monsters := [giantSoldierOfStone.toMonster .defense] }

theorem puzzle603_line :
    (puzzle603 4200).isLethal [.activate 0 none [0], .pass, .pass, .activate 0 (some (.grave .mine 3)), .pass,
      .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle603_wins : (puzzle603 4200).Wins := by win_search

theorem puzzle603_lp4201 : ¬ (puzzle603 4201).Wins := by no_win_search

/-- 太阳交换要丢弃「光道」怪兽，自己的卡组不到 4 张的话不能发动；先抽 2 张，那之后把 2 张送去墓地；发动被无效的话都不处理。
结果是（双方的基本分，[自己的手卡，自己的卡组，自己的墓地]） -/
theorem puzzle603_rules :
    let s := fun (h d : List Card) (o : SetCard) => State.setup
      { hand := solarRecharge :: h, deck := d, monsters := [axeRaider.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := [axeRaider.toMonster], spellTraps := [o, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.hand, t.me.deck, t.me.grave].map (·.map (·.name)));
    let d := [monsterReborn, geminiElf, shireLightswornSpirit, hyo, solitude];
    let a := s [jainLightswornPaladin, hyo] d sakuretsuArmor.toSet;
    [see a [.activate 0 none [0], .pass, .pass],
      see a [.activate 0 none [1]],
      see (s [jainLightswornPaladin, hyo] d solemnJudgment.toSet)
        [.activate 0 none [0], .activateSet 0 none, .pass, .pass],
      see (s [jainLightswornPaladin] (d.take 4) sakuretsuArmor.toSet) [.activate 0 none [0], .pass, .pass],
      see (s [jainLightswornPaladin] (d.take 3) sakuretsuArmor.toSet) [.activate 0 none [0]],
      see (s [hyo] d sakuretsuArmor.toSet) [.activate 0 none [0]]] =
    [some ([8000, 8000], [["冰", "死者苏生", "双生精灵"], ["孤寂"], ["光道圣骑士 简", "太阳交换", "光道圣灵 夏尔", "冰"]]), none,
      some ([8000, 4000], [["冰"], ["死者苏生", "双生精灵", "光道圣灵 夏尔", "冰", "孤寂"], ["光道圣骑士 简", "太阳交换"]]), some ([8000,
      8000], [["死者苏生", "双生精灵"], [], ["光道圣骑士 简", "太阳交换", "光道圣灵 夏尔", "冰"]]), none, none] := by decide +kernel

/-! ## 残局 604：隆隆隆巨人

自己场上有巨斧袭击者（攻 1700），手卡有隆隆隆巨人（攻 2000，召唤成功时从墓地把 1 只「隆隆隆」怪兽守备表示特殊召唤，那之后这张卡变成守备表示），
墓地有隆隆隆石人（4 星）和隆隆隆幽灵（4 星），额外卡组有宝石骑士·珍珠（4 星怪兽 × 2，攻 2600）；对手场上有紫翠玉龙（攻 2000），基本分 2300。

发动效果的话隆隆隆巨人变成守备表示，不能攻击；用隆隆隆巨人和特殊召唤的怪兽把宝石骑士·珍珠超量召唤，战斗破坏紫翠玉龙（600），巨斧袭击者再直接攻击（1700）。 -/

def puzzle604 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [gogogoGiant], grave := [gogogoGolem, gogogoGhost],
                extra := [gemKnightPearl] }
    { lp, monsters := [alexandriteDragon.toMonster] }

theorem puzzle604_line :
    (puzzle604 2300).isLethal [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .extraSummon 0 [1, 2] false, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle604_wins : (puzzle604 2300).Wins := by win_search

theorem puzzle604_lp2301 : ¬ (puzzle604 2301).Wins := by no_win_search

/-- 隆隆隆巨人把墓地的「隆隆隆」怪兽守备表示特殊召唤，那之后自己变成守备表示；对象被 D.D.乌鸦除外的话不变，自己已经是里侧表示的话也不变。隆隆隆幽灵特殊召唤成功的场合只能选隆隆隆石人，
那之后自己变成守备表示；从隆隆隆巨人的效果特殊召唤出来也可以发动。超重武者 磁石-Q 召唤成功时从手卡把 4 星以下的「超重武者」怪兽特殊召唤，那之后变成守备表示。
结果是（双方的墓地，自己的怪兽和表示形式） -/
theorem puzzle604_rules :
    let s := fun (h g : List Card) (x : SetCard) => State.setup
      { hand := h, grave := g, monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { hand := [dDCrow], monsters := [axeRaider.toMonster], spellTraps := [x, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.grave, t.opp.grave].map (·.map (·.name)), t.me.monsters.map fun m => (m.name, m.pos));
    let g := s [gogogoGiant] [gogogoGolem, axeRaider, gogogoGhost] bookOfMoon.toSet;
    let r := s [monsterReborn] [gogogoGhost, gogogoGolem, gogogoGiant] bookOfMoon.toSet;
    let q := s [superheavySamuraiMagnet, superheavySamuraiScales, superheavySamuraiBigWaraji] [] bookOfMoon.toSet;
    let up := Action.summon 0 [];
    let call := [Action.trigger 0 (some (.grave .mine 0)), .pass, .pass];
    [see g (up :: call),
      see g [up, .pass, .pass, .pass],
      see g [up, .trigger 0 (some (.grave .mine 1))],
      see g [up, .trigger 0 (some (.grave .mine 0)), .activate 0 (some (.grave .mine 0)), .pass, .pass],
      see g [up, .trigger 0 (some (.grave .mine 0)), .activateSet 0 (some (.monster .mine 1)), .pass, .pass],
      see g (up :: [.trigger 0 (some (.grave .mine 2)), .pass, .pass] ++ call),
      see r ([.activate 0 (some (.grave .mine 0)), .pass, .pass] ++ call),
      see r [.activate 0 (some (.grave .mine 2)), .pass, .pass, .trigger 0 (some (.grave .mine 0))],
      see q [up, .trigger 0 none, .pass, .pass, .choose (some (.hand 0 true))],
      see q [up, .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false))],
      see q [up, .trigger 0 none, .pass, .pass, .choose (some (.hand 1 true))]] =
    [some ([["巨斧袭击者", "隆隆隆幽灵"], []], [("巨斧袭击者", .attack), ("隆隆隆巨人", .defense), ("隆隆隆石人", .defense)]),
      some ([["隆隆隆石人", "巨斧袭击者", "隆隆隆幽灵"], []], [("巨斧袭击者", .attack), ("隆隆隆巨人", .attack)]), none, some ([["巨斧袭击者",
      "隆隆隆幽灵"], ["D.D.乌鸦"]], [("巨斧袭击者", .attack), ("隆隆隆巨人", .attack)]), some ([["巨斧袭击者", "隆隆隆幽灵"], ["月之书"]],
      [("巨斧袭击者", .attack), ("隆隆隆巨人", .faceDown), ("隆隆隆石人", .defense)]), some ([["巨斧袭击者"], []], [("巨斧袭击者",
      .attack), ("隆隆隆巨人", .defense), ("隆隆隆幽灵", .defense), ("隆隆隆石人", .defense)]), some ([["隆隆隆巨人", "死者苏生"], []],
      [("巨斧袭击者", .attack), ("隆隆隆幽灵", .defense), ("隆隆隆石人", .defense)]), none, some ([[], []], [("巨斧袭击者",
      .attack), ("超重武者 磁石-Q", .defense), ("超重武者 天秤B-N", .defense)]), some ([[], []], [("巨斧袭击者", .attack),
      ("超重武者 磁石-Q", .defense), ("超重武者 天秤B-N", .attack)]), none] := by decide +kernel

/-- 电池人-角型召唤、特殊召唤成功时从卡组把「电池人」怪兽加入手卡，自己的攻击力·守备力变成原本的 2 倍；自己变成里侧表示的话只加入手卡；卡组没有「电池人」怪兽的话不能发动。
结果是（[手卡，卡组]，[攻击力，守备力]，表示形式） -/
theorem puzzle604_battery_rules :
    let s := fun (h g d : List Card) => State.setup
      { hand := h, grave := g, deck := d, spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := [axeRaider.toMonster], spellTraps := [bookOfMoon.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand.map (·.name), t.me.deck.map (·.name)], [t.atksOf .mine, t.me.monsters.map (t.defOf .mine ·)],
        t.me.monsters.map (·.pos));
    let d := [hyo, batterymanAAA, geminiElf];
    let a := s [batteryman9Volt] [] d;
    let r := s [monsterReborn] [batteryman9Volt] d;
    let up := Action.summon 0 [];
    let pick := Action.choose (some (.deck 1 false));
    [see a [up, .trigger 0 none, .pass, .pass, pick],
      see a [up, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))],
      see a [up, .pass, .pass, .pass],
      see a [up, .trigger 0 none, .activateSet 0 (some (.monster .mine 0)), .pass, .pass, pick],
      see r [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass, pick],
      see (s [batteryman9Volt] [] [hyo]) [up, .trigger 0 none]] =
    [some ([["电池人-单四型"], ["冰", "双生精灵"]], [[2000], [2000]], [.attack]), none, some ([[], ["冰", "电池人-单四型",
      "双生精灵"]], [[1000], [1000]], [.attack]), some ([["电池人-单四型"], ["冰", "双生精灵"]], [[1000], [1000]],
      [.faceDown]), some ([["电池人-单四型"], ["冰", "双生精灵"]], [[2000], [2000]], [.attack]), none] := by decide +kernel

/-! ## 残局 605：斩机方程式

自己场上有巨斧袭击者（攻 1700），手卡有斩机方程式（从墓地把 1 只「斩机」怪兽特殊召唤，攻击力上升 1000）和斩机 减武（把手卡的自己特殊召唤，1 只怪兽的攻击力下降 1000，这回合不能攻击），
墓地有斩机 加武（攻 1000）和双生精灵；对手场上有恶魔召唤（攻 2500），基本分 2200。

斩机 加武特殊召唤之后攻击力是 2000，减武让恶魔召唤的攻击力变成 1500：巨斧袭击者战斗破坏恶魔召唤（200），加武直接攻击（2000）。 -/

def puzzle605 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [mathmechEquation, mathmechSubtraction],
                grave := [mathmechAddition, geminiElf] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle605_line :
    (puzzle605 2200).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass,
      .rise false 0 (some (.monster .opp 0)) [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle605_wins : (puzzle605 2200).Wins := by win_search

theorem puzzle605_lp2201 : ¬ (puzzle605 2201).Wins := by no_win_search

/-- 斩机方程式特殊召唤的怪兽攻击力上升 1000，1 回合只能发动 1 张，只能选「斩机」怪兽；对象被 D.D.乌鸦除外的话什么都不发生。
结果是（[自己的手卡，自己的墓地，对方的墓地]，[自己的攻击力，对方的攻击力，双方的基本分]） -/
theorem puzzle605_rules :
    let s := fun (h g : List Card) (x : SetCard) => State.setup
      { hand := h, grave := g, spellTraps := [mysticalSpaceTyphoon.toSet] }
      { hand := [dDCrow], monsters := [axeRaider.toMonster], spellTraps := [x, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        [t.atksOf .mine, t.atksOf .opp, [t.me.lp, t.opp.lp]]);
    let a := s [mathmechEquation, mathmechEquation] [mathmechAddition, axeRaider, mathmechSubtraction];
    let b := a solemnJudgment.toSet;
    let c := a bookOfMoon.toSet;
    let go := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    [see b go,
      see b [.activate 0 (some (.grave .mine 1))],
      see b [.activate 0 (some (.grave .mine 2)), .pass, .pass],
      see b (go ++ [.activate 0 (some (.grave .mine 1))]),
      see b [.activate 0 (some (.grave .mine 0)), .activateSet 0 none, .pass, .pass],
      see c [.activate 0 (some (.grave .mine 0)), .activate 0 (some (.grave .mine 0)), .pass, .pass],
      see c (go ++ [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass])] =
    [some ([["斩机方程式"], ["巨斧袭击者", "斩机 减武", "斩机方程式"], []], [[2000], [1700], [8000, 8000]]), none,
      some ([["斩机方程式"], ["斩机 加武", "巨斧袭击者", "斩机方程式"], []], [[2000], [1700], [8000, 8000]]), none,
      some ([["斩机方程式"], ["斩机 加武", "巨斧袭击者", "斩机 减武", "斩机方程式"], ["神之宣告"]], [[], [1700], [8000, 4000]]),
      some ([["斩机方程式"], ["巨斧袭击者", "斩机 减武", "斩机方程式"], ["D.D.乌鸦"]], [[], [1700], [8000, 8000]]), some ([["斩机方程式"],
      ["巨斧袭击者", "斩机 减武", "斩机方程式"], ["巨斧袭击者"]], [[2000], [], [8000, 7700]])] := by decide +kernel

/-! ## 残局 606：艾尔斯岩的日出

自己场上有巨噬者X（攻 2000），手卡有艾尔斯岩的日出（从墓地把 1 只兽族怪兽特殊召唤，对方场上的怪兽的攻击力下降自己墓地的兽族·鸟兽族·植物族怪兽数量 × 200）和愚蠢的埋葬，
墓地有银牙狼（兽族，攻 1200）和鹰身女郎（鸟兽族），卡组有曼陀林草龙（植物族）、巨大树熊（兽族，攻 2700）和巨斧袭击者；
对手场上有恶魔召唤（攻 2500）和紫翠玉龙（攻 2000），基本分 1100。

用愚蠢的埋葬把巨大树熊送去墓地，再把它特殊召唤：墓地还剩 2 只，紫翠玉龙的攻击力变成 1600，巨大树熊攻击它给与 1100。把曼陀林草龙送去墓地的话下降得一样多，但是没有攻击力够高的怪兽。 -/

def puzzle606 (lp : Nat) : State :=
  State.setup { monsters := [megalosmasherX.toMonster], hand := [ayersRockSunrise, foolishBurial],
                grave := [silverFang, harpieLady], deck := [mandragon, bigKoala, axeRaider] }
    { lp, monsters := [summonedSkull.toMonster, alexandriteDragon.toMonster] }

theorem puzzle606_line :
    (puzzle606 1100).isLethal [.activate 1 none, .pass, .pass, .choose (some (.deck 1 false)),
      .activate 0 (some (.grave .mine 2)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 1), .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle606_wins : (puzzle606 1100).Wins := by win_search

theorem puzzle606_lp1101 : ¬ (puzzle606 1101).Wins := by no_win_search

/-- 艾尔斯岩的日出特殊召唤兽族怪兽之后，对方表侧表示的怪兽攻击力下降，数的是处理时自己墓地的兽族、鸟兽族、植物族怪兽，特殊召唤的那只已经不在墓地；里侧表示的怪兽不变，最低是 0。
对象被 D.D.乌鸦除外的话攻击力也不下降，除外别的怪兽的话少数 1 只。结果是（[自己的墓地，对方的墓地]，[自己的攻击力，对方的攻击力，双方的基本分]） -/
theorem puzzle606_rules :
    let s := fun (g : List Card) (o : List Monster) (x : SetCard) => State.setup
      { hand := [ayersRockSunrise], grave := g, monsters := [axeRaider.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet] }
      { hand := [dDCrow], monsters := o, grave := [silverFang], spellTraps := [x, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.grave, t.opp.grave].map (·.map (·.name)), [t.atksOf .mine, t.atksOf .opp, [t.me.lp, t.opp.lp]]);
    let g := [silverFang, harpieLady, mandragon, axeRaider];
    let o := [summonedSkull.toMonster, bigKoala.toMonster .faceDown, hyo.toMonster .defense];
    let a := s g o solemnJudgment.toSet;
    [see a [.activate 0 (some (.grave .mine 0)), .pass, .pass],
      see a [.activate 0 (some (.grave .mine 1))],
      see a [.activate 0 (some (.grave .mine 0)), .activateSet 0 none, .pass, .pass],
      see a [.activate 0 (some (.grave .mine 0)), .activate 0 (some (.grave .mine 0)), .pass, .pass],
      see a [.activate 0 (some (.grave .mine 0)), .activate 0 (some (.grave .mine 2)), .pass, .pass],
      see (s [silverFang] o bookOfMoon.toSet) [.activate 0 (some (.grave .mine 0)), .pass, .pass],
      see (s [silverFang, axeRaider, bigKoala, mandragon, harpieLady, harpieLady, silverFang] [hyo.toMonster]
        bookOfMoon.toSet) [.activate 0 (some (.grave .mine 0)), .pass, .pass]] =
    [some ([["鹰身女郎", "曼陀林草龙", "巨斧袭击者", "艾尔斯岩的日出"], ["银牙狼"]], [[1700, 1200], [2100, 2700, 400], [8000, 8000]]),
      none, some ([["银牙狼", "鹰身女郎", "曼陀林草龙", "巨斧袭击者", "艾尔斯岩的日出"], ["银牙狼", "神之宣告"]], [[1700], [2500, 2700, 800],
      [8000, 4000]]), some ([["鹰身女郎", "曼陀林草龙", "巨斧袭击者", "艾尔斯岩的日出"], ["银牙狼", "D.D.乌鸦"]], [[1700], [2500, 2700,
      800], [8000, 8000]]), some ([["鹰身女郎", "巨斧袭击者", "艾尔斯岩的日出"], ["银牙狼", "D.D.乌鸦"]], [[1700, 1200], [2300, 2700,
      600], [8000, 8000]]), some ([["艾尔斯岩的日出"], ["银牙狼"]], [[1700, 1200], [2500, 2700, 800], [8000, 8000]]),
      some ([["巨斧袭击者", "巨大树熊", "曼陀林草龙", "鹰身女郎", "鹰身女郎", "银牙狼", "艾尔斯岩的日出"], ["银牙狼"]], [[1700, 1200], [0], [8000,
      8000]])] := by decide +kernel

/-! ## 残局 607：力量结合

自己场上有电子龙（攻 2100），手卡有力量结合（把机械族融合怪兽融合召唤，攻击力上升原本攻击力的数值）和 2 只电子龙，额外卡组有电子双生龙（电子龙 × 2，攻 2800，可以攻击两次）和
电子终结龙（电子龙 × 3，攻 4000，贯穿）；对手场上有青眼白龙（攻 3000）和守备表示的岩石巨兵（守 2000），基本分 8200。

用手卡的 2 只电子龙融合召唤电子双生龙，攻击力是 5600。场上的电子龙先攻击岩石巨兵，电子双生龙攻击青眼白龙（2600），再直接攻击（5600）。
电子终结龙的攻击力是 8000，但是只能攻击一次。 -/

def puzzle607 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster], hand := [powerBond, cyberDragon, cyberDragon],
                extra := [cyberTwinDragon, cyberEndDragon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, giantSoldierOfStone.toMonster .defense] }

theorem puzzle607_line :
    (puzzle607 8200).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)),
      .toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle607_wins : (puzzle607 8200).Wins := by win_search

theorem puzzle607_lp8201 : ¬ (puzzle607 8201).Wins := by no_win_search

/-- 力量结合用手卡、场上的怪兽把机械族融合怪兽融合召唤，攻击力上升原本攻击力的数值（电子双生龙 5600，电子终结龙 8000）；不是机械族的火焰翼侠不能选，素材不够的话不能发动。
收缩只把原本攻击力减半，上升的数值不变（4200）；变成里侧表示的话上升的数值消失。结果是（[自己的手卡，自己的墓地，自己的怪兽]，[自己的攻击力，双方的基本分]） -/
theorem puzzle607_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := powerBond :: h, monsters := m, extra := [cyberTwinDragon, cyberEndDragon, elementalHEROFlameWingman],
        spellTraps := [bookOfMoon.toSet, mysticalSpaceTyphoon.toSet] }
      { monsters := [axeRaider.toMonster], spellTraps := [solemnJudgment.toSet, shrink.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand.map (·.name), t.me.grave.map (·.name), t.me.monsters.map (·.name)],
        [t.atksOf .mine, [t.me.lp, t.opp.lp]]);
    let a := s [cyberDragon, axeRaider] [cyberDragon.toMonster];
    let b := s [cyberDragon, cyberDragon] [cyberDragon.toMonster];
    let go := [Action.activate 0 none, .pass, .pass];
    let twin := Action.choose (some (.fusion 0 [0] [0] false .main));
    [see a (go ++ [twin]),
      see b (go ++ [.choose (some (.fusion 1 [0, 1] [0] false .main))]),
      see b (go ++ [.choose (some (.fusion 0 [0, 1] [] true .main))]),
      see a (go ++ [.choose (some (.fusion 1 [0] [0] false .main))]),
      see a [.activate 0 none, .activateSet 0 none, .pass, .pass],
      see (s [cyberDragon, axeRaider] []) [.activate 0 none],
      see a (go ++ [twin, .toBattle, .pass, .activateSet 1 (some (.monster .mine 0)), .pass, .pass]),
      see a (go ++ [twin, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]),
      see a (go ++ [twin, .activateSet 0 (some (.monster .mine 0)), .pass, .pass])] =
    [some ([["巨斧袭击者"], ["电子龙", "电子龙", "力量结合"], ["电子双生龙"]], [[5600], [8000, 8000]]), some ([[], ["电子龙", "电子龙",
      "电子龙", "力量结合"], ["电子终结龙"]], [[8000], [8000, 8000]]), some ([[], ["电子龙", "电子龙", "力量结合"], ["电子龙", "电子双生龙"]],
      [[2100, 5600], [8000, 8000]]), none, some ([["电子龙", "巨斧袭击者"], ["力量结合"], ["电子龙"]], [[2100], [8000, 4000]]),
      none, some ([["巨斧袭击者"], ["电子龙", "电子龙", "力量结合"], ["电子双生龙"]], [[4200], [8000, 8000]]), some ([["巨斧袭击者"],
      ["电子龙", "电子龙", "力量结合"], ["电子双生龙"]], [[5600], [8000, 4100]]), some ([["巨斧袭击者"], ["电子龙", "电子龙", "力量结合",
      "月之书"], ["电子双生龙"]], [[2800], [8000, 8000]])] := by decide +kernel

/-! ## 残局 608：混沌No.15 机关傀儡-连环杀手

自己场上有混沌No.15 机关傀儡-连环杀手（攻 2500，取除 1 个超量素材，破坏对方场上 1 张卡，破坏的是怪兽的话再给与那只怪兽原本攻击力数值的伤害）和双生精灵（攻 1900）；
对手场上有青眼白龙（攻 3000）和冰（攻 800），盖放着炸裂装甲，基本分 4100。

破坏青眼白龙给与 3000 伤害，剩下的 1100 靠攻击：先用连环杀手攻击冰，炸裂装甲破坏它的话双生精灵再攻击冰（1100）；对手不发动的话连环杀手的战斗伤害是 1700。 -/

/-- 有 3 个超量素材的混沌No.15 机关傀儡-连环杀手 -/
def hunter : Monster :=
  { numberC15GimmickPuppetGiantHunter.toMonster with
    xyzMats := [(wingweaver, false), (darkMagician, false), (summonedSkull, false)] }

def puzzle608 (lp : Nat) : State :=
  State.setup { monsters := [hunter, geminiElf.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, hyo.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle608_line :
    (puzzle608 4100).isLethal [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle608_wins : (puzzle608 4100).Wins := by win_search

theorem puzzle608_lp4101 : ¬ (puzzle608 4101).Wins := by no_win_search

/-- 混沌No.15 机关傀儡-连环杀手破坏怪兽的话再给与原本攻击力数值的伤害：里侧表示的怪兽看卡上写的攻击力，写着「?」的当作 0；破坏魔法·陷阱卡、没有破坏成功、对象已经离场的话没有伤害。
1 回合 1 次，只能选对方的卡。结果是（双方的基本分，[自己的墓地，对方的墓地，对方的怪兽]） -/
theorem puzzle608_rules :
    let s := fun (o : List Monster) => State.setup
      { monsters := [hunter], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := o, spellTraps := [sakuretsuArmor.toSet, raigekiBreak.toSet], hand := [hyo] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.grave, t.opp.grave].map (·.map (·.name)) ++ [t.opp.monsters.map (·.name)]);
    let a := s [blueEyesWhiteDragon.toMonster .faceDown, fortuneLadyEarth.toMonster, axeRaider.toMonster .defense];
    [see a [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass],
      see a [.ignite 0 [2] (some (.monster .opp 1)), .pass, .pass],
      see a [.ignite 0 [1] (some (.monster .opp 2)), .pass, .pass],
      see a [.ignite 0 [0] (some (.spellTrap .opp 0)), .pass, .pass],
      see a [.ignite 0 [0] (some (.monster .mine 0))],
      see a [.ignite 0 [0] (some (.monster .opp 2)), .activateSet 1 (some (.monster .opp 2)) [0], .pass, .pass],
      see a [.ignite 0 [0] (some (.monster .opp 2)), .pass, .pass, .ignite 0 [0] (some (.monster .opp 0))],
      see (s [bujingiWarg.toMonster .defense, bujingiWarg.toMonster .defense])
        [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass]] =
    [some ([8000, 5000], [["织翼者"], ["青眼白龙"], ["命运女郎·厄希", "巨斧袭击者"]]), some ([8000, 8000], [["恶魔召唤"], ["命运女郎·厄希"],
      ["青眼白龙", "巨斧袭击者"]]), some ([8000, 6300], [["黑魔术师"], ["巨斧袭击者"], ["青眼白龙", "命运女郎·厄希"]]), some ([8000, 8000],
      [["织翼者"], ["炸裂装甲"], ["青眼白龙", "命运女郎·厄希", "巨斧袭击者"]]), none, some ([8000, 8000], [["织翼者"], ["冰", "巨斧袭击者",
      "雷破"], ["青眼白龙", "命运女郎·厄希"]]), none, some ([8000, 8000], [["织翼者"], [], ["武神器-道返", "武神器-道返"]])] := by decide +kernel

/-! ## 残局 609：因果切断、星因士 河鼓二

自己场上有星因士 天津四（攻 1500），盖放着因果切断（丢弃 1 张手卡，把对方 1 只表侧表示怪兽除外，再把对方墓地的同名卡全部除外），手卡有星因士 河鼓二（攻 1700，召唤成功时从墓地把
1 只「星骑士」怪兽守备表示特殊召唤，这回合「星骑士」以外的自己怪兽不能攻击）和星因士 左旗一（召唤、特殊召唤成功时给与 1000 伤害）；对手场上有青眼白龙（攻 3000），基本分 4200。

丢弃左旗一把青眼白龙除外，召唤河鼓二把左旗一从墓地特殊召唤（1000），天津四和河鼓二直接攻击（3200）。 -/

def puzzle609 (lp : Nat) : State :=
  State.setup { monsters := [satellarknightDeneb.toMonster], hand := [satellarknightAltair, satellarknightAlsahm],
                spellTraps := [karmaCut.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle609_line :
    (puzzle609 4200).isLethal [.activateSet 0 (some (.monster .opp 0)) [1], .pass, .pass, .summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle609_wins : (puzzle609 4200).Wins := by win_search

theorem puzzle609_lp4201 : ¬ (puzzle609 4201).Wins := by no_win_search

/-- 因果切断丢弃 1 张手卡，把对方表侧表示的怪兽除外，再把对方墓地的同名卡全部除外（自己墓地的不动）；对象变成里侧表示的话两件事都不处理；没有手卡的话不能发动。
结果是（[自己的手卡，自己的墓地，对方的墓地，对方除外的卡]，对方的怪兽） -/
theorem puzzle609_rules :
    let s := fun (h : List Card) => State.setup
      { hand := h, spellTraps := [karmaCut.toSet, mysticalSpaceTyphoon.toSet] }
      { monsters := [axeRaider.toMonster, geminiElf.toMonster .faceDown],
        grave := [axeRaider, hyo, axeRaider, geminiElf], spellTraps := [bookOfMoon.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.grave, t.opp.grave, t.opp.banished].map (·.map (·.name)), t.opp.monsters.map (·.name));
    let a := s [hyo, axeRaider];
    [see a [.activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass],
      see a [.activateSet 0 (some (.monster .opp 0)) [1], .activateSet 0 (some (.monster .opp 0)), .pass, .pass],
      see a [.activateSet 0 (some (.monster .opp 1)) [0]],
      see a [.activateSet 0 (some (.monster .opp 0))],
      see (s []) [.activateSet 0 (some (.monster .opp 0))]] =
    [some ([["巨斧袭击者"], ["冰", "因果切断"], ["冰", "双生精灵"], ["巨斧袭击者", "巨斧袭击者", "巨斧袭击者"]], ["双生精灵"]), some ([["冰"],
      ["巨斧袭击者", "因果切断"], ["巨斧袭击者", "冰", "巨斧袭击者", "双生精灵", "月之书"], []], ["巨斧袭击者", "双生精灵"]), none, none, none] := by
      decide +kernel

/-- 发动了星因士 河鼓二的效果的回合，「星骑士」以外的自己怪兽不能攻击，「星骑士」怪兽可以；对象被 D.D.乌鸦除外、没有特殊召唤成功的话也一样。没有发动效果的话都可以攻击。河鼓二自己不能选。
结果是（双方的基本分，自己的怪兽和表示形式） -/
theorem puzzle609_altair_rules :
    let a := State.setup
      { hand := [satellarknightAltair], grave := [satellarknightAlsahm, satellarknightAltair, hyo],
        monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { hand := [dDCrow], spellTraps := [bookOfMoon.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], t.me.monsters.map fun m => (m.name, m.pos));
    let up := [Action.summon 0 [], .trigger 0 (some (.grave .mine 0))];
    let call := up ++ [.pass, .pass, .trigger 0 none, .pass, .pass];
    let crow := up ++ [.activate 0 (some (.grave .mine 0)), .pass, .pass];
    let hit := fun i => [Action.toBattle, .pass, .pass, .attack i none, .pass, .pass, .pass, .pass];
    [see call, see (call ++ hit 0), see (call ++ hit 1),
      see ([.summon 0 [], .pass, .pass, .pass] ++ hit 0),
      see crow, see (crow ++ hit 0), see (crow ++ hit 1),
      see [.summon 0 [], .trigger 0 (some (.grave .mine 1))],
      see [.summon 0 [], .trigger 0 (some (.grave .mine 2))]] =
    [some ([8000, 7000], [("巨斧袭击者", .attack), ("星因士 河鼓二", .attack), ("星因士 左旗一", .defense)]), none, some ([8000,
      5300], [("巨斧袭击者", .attack), ("星因士 河鼓二", .attack), ("星因士 左旗一", .defense)]), some ([8000, 6300], [("巨斧袭击者",
      .attack), ("星因士 河鼓二", .attack)]), some ([8000, 8000], [("巨斧袭击者", .attack), ("星因士 河鼓二", .attack)]), none,
      some ([8000, 6300], [("巨斧袭击者", .attack), ("星因士 河鼓二", .attack)]), none, none] := by decide +kernel

/-- 齿轮齿轮钻地人召唤成功时从卡组把 4 星的机械族·地属性怪兽加入手卡，这回合自己不能攻击宣言，也只能特殊召唤机械族怪兽。不发动的话、发动被天罚无效的话没有这些限制。
结果是（双方的基本分，[自己的手卡，自己的怪兽]） -/
theorem puzzle609_gear_rules :
    let s := fun (x : SetCard) => State.setup
      { hand := [geargiauger, monsterReborn], grave := [axeRaider, inpachi], monsters := [golgoil.toMonster],
        deck := [hyo, groundAttackerBugroth, geargiaccelerator], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { hand := [hyo], spellTraps := [x, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.hand.map (·.name), t.me.monsters.map (·.name)]);
    let a := s bookOfMoon.toSet;
    let up := Action.summon 0 [];
    let call := [up, .trigger 0 none, .pass, .pass, .choose (some (.deck 2 false))];
    let no := [up, .trigger 0 none, .activateSet 0 none [0], .pass, .pass];
    let hit := [Action.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass];
    [see a call, see a (call ++ hit),
      see a (call ++ [.activate 0 (some (.grave .mine 0))]),
      see a (call ++ [.activate 0 (some (.grave .mine 1)), .pass, .pass]),
      see a [up, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))],
      see a ([up, .pass, .pass, .pass] ++ hit),
      see a [up, .pass, .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass, .pass],
      see (s divineWrath.toSet) (no ++ hit),
      see (s divineWrath.toSet) (no ++ [.activate 0 (some (.grave .mine 0)), .pass, .pass])] =
    [some ([8000, 8000], [["死者苏生", "齿轮齿轮加速人"], ["钢铁魔人", "齿轮齿轮钻地人"]]), none, none, some ([8000, 8000],
      [["齿轮齿轮加速人"], ["钢铁魔人", "齿轮齿轮钻地人", "大木人18"]]), none, some ([8000, 7100], [["死者苏生"], ["钢铁魔人", "齿轮齿轮钻地人"]]),
      some ([8000, 8000], [[], ["钢铁魔人", "齿轮齿轮钻地人", "巨斧袭击者"]]), some ([8000, 7100], [["死者苏生"], ["钢铁魔人"]]),
      some ([8000, 8000], [[], ["钢铁魔人", "巨斧袭击者"]])] := by decide +kernel

/-- 飞溅闪屏法师把墓地的电子界族怪兽守备表示特殊召唤，那只怪兽的效果无效化（控件小子的诱发效果不能发动），这回合自己只能特殊召唤电子界族怪兽；对象被 D.D.乌鸦除外的话限制也有。
卡名的效果 1 回合 1 次；没有不能攻击的限制。结果是（双方的基本分，自己的怪兽、表示形式、效果是不是被无效） -/
theorem puzzle609_splash_rules :
    let a := State.setup
      { hand := [monsterReborn], grave := [mathmechAddition, axeRaider, widgetKid, leotron],
        monsters := [{ splashMage.toMonster with zone := .emz false }], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { hand := [dDCrow], spellTraps := [sakuretsuArmor.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], t.me.monsters.map fun m => (m.name, m.pos, m.muted));
    let call := [Action.ignite 0 [] (some (.grave .mine 0)), .pass, .pass];
    let crow := [Action.ignite 0 [] (some (.grave .mine 0)), .activate 0 (some (.grave .mine 0)), .pass, .pass];
    [see call,
      see [.ignite 0 [] (some (.grave .mine 2)), .pass, .pass, .trigger 0 none],
      see (call ++ [.ignite 0 [] (some (.grave .mine 1))]),
      see (call ++ [.activate 0 (some (.grave .mine 2)), .pass, .pass]),
      see (call ++ [.activate 0 (some (.grave .mine 0))]),
      see (crow ++ [.activate 0 (some (.grave .mine 2)), .pass, .pass]),
      see (crow ++ [.activate 0 (some (.grave .mine 0))]),
      see [.activate 0 (some (.grave .mine 1)), .pass, .pass],
      see [.ignite 0 [] (some (.grave .mine 1))],
      see (call ++ [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass])] =
    [some ([8000, 8000], [("飞溅闪屏法师", .attack, false), ("斩机 加武", .defense, true)]), none, none, some ([8000,
      8000], [("飞溅闪屏法师", .attack, false), ("斩机 加武", .defense, true), ("骑狮机兽", .attack, false)]), none,
      some ([8000, 8000], [("飞溅闪屏法师", .attack, false), ("骑狮机兽", .attack, false)]), none, some ([8000, 8000],
      [("飞溅闪屏法师", .attack, false), ("巨斧袭击者", .attack, false)]), none, some ([8000, 6900], [("飞溅闪屏法师", .attack,
      false), ("斩机 加武", .defense, true)])] := by decide +kernel

/-- 水舞台装置让自己的水属性怪兽攻击力·守备力上升 300；从场上送去墓地的场合可以把墓地 1 只水族怪兽特殊召唤，这回合自己只能特殊召唤水族怪兽，对象被 D.D.乌鸦除外的话限制也有；不发动的话没有限制。
结果是（自己的怪兽，[攻击力，守备力]） -/
theorem puzzle609_aquarium_rules :
    let a := State.setup
      { hand := [monsterReborn], grave := [kappaAvenger, axeRaider, fireKraken], monsters := [c7ColoredFish.toMonster],
        spellTraps := [faceUp aquariumSet, mysticalSpaceTyphoon.toSet, mysticalSpaceTyphoon.toSet] }
      { hand := [dDCrow], spellTraps := [bookOfMoon.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), [t.atksOf .mine, t.me.monsters.map (t.defOf .mine ·)]);
    let gone := [Action.activateSet 1 (some (.spellTrap .mine 0)), .pass, .pass];
    let call := gone ++ [.trigger 0 (some (.grave .mine 0)), .pass, .pass];
    let crow := gone ++ [.trigger 0 (some (.grave .mine 0)), .activate 0 (some (.grave .mine 0)), .pass, .pass];
    [see [], see call,
      see (call ++ [.activate 0 (some (.grave .mine 0))]),
      see (call ++ [.activate 0 (some (.grave .mine 1)), .pass, .pass]),
      see (gone ++ [.trigger 0 (some (.grave .mine 1))]),
      see (gone ++ [.pass, .pass, .pass, .activate 0 (some (.grave .mine 1)), .pass, .pass]),
      see (crow ++ [.activate 0 (some (.grave .mine 0))])] =
    [some (["彩虹鱼"], [[2100], [1100]]), some (["彩虹鱼", "复仇的河童"], [[1800, 1200], [800, 900]]), none, some (["彩虹鱼",
      "复仇的河童", "火焰乌贼"], [[1800, 1200, 1600], [800, 900, 1500]]), none, some (["彩虹鱼", "巨斧袭击者"], [[1800, 1700],
      [800, 1150]]), none] := by decide +kernel

/-! ## 残局 610：暗之诱惑、凡人的施舍

自己手卡有暗之诱惑（抽 2 张，那之后把手卡 1 只暗属性怪兽除外，没有的话手卡全部送去墓地）和狂暴恶魔（暗属性，攻 1800），盖放着凡人的施舍（抽 2 张，那之后把手卡 1 只通常怪兽除外，
没有的话手卡全部送去墓地）；卡组从上面开始是死者苏生、紫翠玉龙（通常怪兽，攻 2000）、双生精灵（通常怪兽，攻 1900）和心变；对手场上有幻壳龙（攻 2000），基本分 4000。

暗之诱惑只能把狂暴恶魔除外；凡人的施舍抽到双生精灵和心变，除外双生精灵。用心变得到幻壳龙，召唤紫翠玉龙，两只一起直接攻击。 -/

def puzzle610 (lp : Nat) : State :=
  State.setup { hand := [allureOfDarkness, madArchfiend], spellTraps := [commonCharity.toSet],
                deck := [monsterReborn, alexandriteDragon, geminiElf, changeOfHeart] }
    { lp, monsters := [mysteryShellDragon.toMonster] }

theorem puzzle610_line :
    (puzzle610 4000).isLethal [.activate 0 none, .pass, .pass, .choose (some (.discard [0])),
      .activateSet 0 none [], .pass, .pass, .choose (some (.discard [2])),
      .activate 2 (some (.take .opp 0 .main)), .pass, .pass, .summon 1 [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle610_wins : (puzzle610 4000).Wins := by win_search

theorem puzzle610_lp4001 : ¬ (puzzle610 4001).Wins := by no_win_search

/-- 暗之诱惑抽 2 张之后一定要把手卡 1 只暗属性怪兽除外（凡人的施舍是 1 只通常怪兽），没有的话手卡全部送去墓地：这不是丢弃，魔轰神兽 凯希的效果不诱发。卡组不到 2 张的话不能发动，发动被无效的话都不处理。
结果是（自己的手卡，卡组，墓地，除外的卡） -/
theorem puzzle610_rules :
    let s := fun (h d : List Card) (x : SetCard) => State.setup
      { hand := h, deck := d, spellTraps := [commonCharity.toSet, mysticalSpaceTyphoon.toSet] }
      { monsters := [axeRaider.toMonster], spellTraps := [x, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.grave, t.me.banished].map (·.map (·.name));
    let d := [summonedSkull, hyo, geminiElf, solitude];
    let e := [jainLightswornPaladin, gogogoGolem, geminiElf, solitude];
    let a := s [allureOfDarkness, theFabledCatsith] d sakuretsuArmor.toSet;
    let b := s [allureOfDarkness, theFabledCatsith] e sakuretsuArmor.toSet;
    let go := [Action.activate 0 none, .pass, .pass];
    let set := [Action.activateSet 0 none, .pass, .pass];
    [see a (go ++ [.choose (some (.discard [1]))]),
      see a (go ++ [.choose (some (.discard [2]))]),
      see a (go ++ [.choose none]),
      see b go,
      see b (go ++ [.trigger 0 (some (.monster .opp 0))]),
      see (s [allureOfDarkness] d solemnJudgment.toSet) [.activate 0 none, .activateSet 0 none, .pass, .pass],
      see (s [allureOfDarkness] [hyo] sakuretsuArmor.toSet) [.activate 0 none],
      see (s [theFabledCatsith, axeRaider] d sakuretsuArmor.toSet) (set ++ [.choose (some (.discard [1]))]),
      see (s [theFabledCatsith, axeRaider] d sakuretsuArmor.toSet) (set ++ [.choose (some (.discard [0]))]),
      see (s [theFabledCatsith] e sakuretsuArmor.toSet) set] =
    [some [["魔轰神兽 凯希", "冰"], ["双生精灵", "孤寂"], ["暗之诱惑"], ["恶魔召唤"]], none, none, some [[], ["双生精灵", "孤寂"],
      ["魔轰神兽 凯希", "光道圣骑士 简", "隆隆隆石人", "暗之诱惑"], []], none, some [[], ["恶魔召唤", "冰", "双生精灵", "孤寂"], ["暗之诱惑"], []],
      none, some [["魔轰神兽 凯希", "恶魔召唤", "冰"], ["双生精灵", "孤寂"], ["凡人的施舍"], ["巨斧袭击者"]], none, some [[], ["双生精灵",
      "孤寂"], ["魔轰神兽 凯希", "光道圣骑士 简", "隆隆隆石人", "凡人的施舍"], []]] := by decide +kernel

/-! ## 残局 611：暗黑界之雷

自己场上有巨斧袭击者（攻 1700），手卡有暗黑界之雷（破坏场上盖放的 1 张卡，那之后选自己 1 张手卡丢弃）、
魔轰神兽 凯希（攻 800，从手卡丢弃去墓地的场合破坏场上 1 张表侧表示的卡）和双生精灵（攻 1900）；对手场上有紫翠玉龙（攻 2000），盖放着炸裂装甲，基本分 3600。

暗黑界之雷破坏炸裂装甲，那之后丢弃魔轰神兽 凯希，凯希的效果再破坏紫翠玉龙：一张卡解决两个障碍，两只怪兽直接攻击。
先召唤凯希，或者丢弃双生精灵，都不够。 -/

def puzzle611 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [darkWorldLightning, theFabledCatsith, geminiElf] }
    { lp, monsters := [alexandriteDragon.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle611_line :
    (puzzle611 3600).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .choose (some (.discard [0])), .trigger 0 (some (.monster .opp 0)), .pass, .pass, .summon 0 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle611_wins : (puzzle611 3600).Wins := by win_search

theorem puzzle611_lp3601 : ¬ (puzzle611 3601).Wins := by no_win_search

/-- 暗黑界之雷破坏盖放的卡（怪兽、魔法·陷阱卡都可以），那之后自己选 1 张手卡丢弃：一定要丢弃，丢弃的魔轰神兽 凯希的效果会诱发；不能以表侧表示的卡为对象。
对象连锁发动、已经离场的话没有破坏，也不丢弃；手卡只有它自己的话不能发动；发动被神之宣告无效的话都不处理。
结果是（[自己的手卡，自己的墓地，对方的墓地]，对方的怪兽，双方的基本分） -/
theorem puzzle611_rules :
    let s := fun (h : List Card) (x : SetCard) => State.setup
      { hand := darkWorldLightning :: h, monsters := [axeRaider.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := [alexandriteDragon.toMonster, hyo.toMonster .faceDown], spellTraps := [sakuretsuArmor.toSet, x] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)), t.opp.monsters.map (·.name), [t.me.lp, t.opp.lp]);
    let a := s [geminiElf, theFabledCatsith] mirrorForce.toSet;
    let hit := [Action.activate 0 (some (.spellTrap .opp 0)), .pass, .pass];
    [see a (hit ++ [.choose (some (.discard [0]))]),
      see a (hit ++ [.choose (some (.discard [1])), .trigger 0 (some (.monster .opp 0)), .pass, .pass]),
      see a [.activate 0 (some (.monster .opp 1)), .pass, .pass, .choose (some (.discard [0]))],
      see a [.activate 0 (some (.monster .opp 0))],
      see a (hit ++ [.choose none]),
      see a [.activate 0 (some (.spellTrap .opp 0)), .pass, .activateSet 0 (some (.spellTrap .opp 0)), .pass, .pass],
      see (s [] mirrorForce.toSet) [.activate 0 (some (.spellTrap .opp 0))],
      see (s [geminiElf] solemnJudgment.toSet)
        [.activate 0 (some (.spellTrap .opp 0)), .activateSet 1 none, .pass, .pass]] =
    [some ([["魔轰神兽 凯希"], ["暗黑界之雷", "双生精灵"], ["炸裂装甲"]], ["紫翠玉龙", "冰"], [8000, 8000]), some ([["双生精灵"], ["暗黑界之雷",
      "魔轰神兽 凯希"], ["炸裂装甲", "紫翠玉龙"]], ["冰"], [8000, 8000]), some ([["魔轰神兽 凯希"], ["暗黑界之雷", "双生精灵"], ["冰"]],
      ["紫翠玉龙"], [8000, 8000]), none, none, some ([["双生精灵", "魔轰神兽 凯希"], ["旋风", "暗黑界之雷"], ["炸裂装甲"]], ["紫翠玉龙",
      "冰"], [8000, 8000]), none, some ([["双生精灵"], ["暗黑界之雷"], ["神之宣告"]], ["紫翠玉龙", "冰"], [8000, 4000])] := by
      decide +kernel

/-- 暗黑界的援军把墓地 4 星以下的恶魔族怪兽特殊召唤，那之后从手卡选 1 只恶魔族怪兽丢弃（暗黑界的策士 格林的效果会诱发，破坏 1 张魔法·陷阱卡）；不能丢弃别的种族的怪兽。
对象被 D.D.乌鸦除外、没有特殊召唤成功的话不丢弃；手卡没有恶魔族怪兽的话不能发动。结果是（[自己的手卡，自己的墓地，对方的墓地]，自己的怪兽和对方盖放的卡） -/
theorem puzzle611_reinforce_rules :
    let s := fun (h : List Card) => State.setup
      { hand := chargeIntoADarkWorld :: h, grave := [laJinnTheMysticalGenieOfTheLamp, axeRaider],
        spellTraps := [mysticalSpaceTyphoon.toSet] }
      { hand := [dDCrow], monsters := [axeRaider.toMonster],
        spellTraps := [sakuretsuArmor.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.grave, t.opp.grave].map (·.map (·.name)),
        t.me.monsters.map (·.name) ++ t.opp.spellTraps.map (·.card.name));
    let a := s [feralImp, axeRaider, grenTacticianOfDarkWorld];
    let go := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    [see a (go ++ [.choose (some (.discard [0]))]),
      see a (go ++ [.choose (some (.discard [1]))]),
      see a (go ++ [.choose (some (.discard [2])), .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass]),
      see a [.activate 0 (some (.grave .mine 1))],
      see a [.activate 0 (some (.grave .mine 0)), .activate 0 (some (.grave .mine 0)), .pass, .pass],
      see (s [axeRaider]) [.activate 0 (some (.grave .mine 0))]] =
    [some ([["巨斧袭击者", "暗黑界的策士 格林"], ["巨斧袭击者", "暗黑界的援军", "小精怪"], []], ["灯之魔精", "炸裂装甲", "旋风"]), none,
      some ([["小精怪", "巨斧袭击者"], ["巨斧袭击者", "暗黑界的援军", "暗黑界的策士 格林"], ["炸裂装甲"]], ["灯之魔精", "旋风"]), none,
      some ([["小精怪", "巨斧袭击者", "暗黑界的策士 格林"], ["巨斧袭击者", "暗黑界的援军"], ["D.D.乌鸦"]], ["炸裂装甲", "旋风"]), none] := by
      decide +kernel

/-- 暗黑回廊把「暗黑界」怪兽加入手卡，那之后选 1 张手卡丢弃，可以是刚加入手卡的那只（暗黑界的刺客 卡其的效果会诱发，破坏 1 只怪兽）；没有别的手卡也能发动。
1 回合只能发动 1 张；卡组没有「暗黑界」怪兽的话不能发动。结果是（[自己的手卡，自己的卡组，自己的墓地]，对方的怪兽） -/
theorem puzzle611_corridor_rules :
    let s := fun (h d : List Card) => State.setup
      { hand := darkCorridor :: h, deck := d, monsters := [axeRaider.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := [alexandriteDragon.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.deck, t.me.grave].map (·.map (·.name)), t.opp.monsters.map (·.name));
    let d := [geminiElf, kahkkiGuerillaOfDarkWorld, zureKnightOfDarkWorld];
    let a := s [hyo, darkCorridor] d;
    let go := [Action.activate 0 none, .pass, .pass];
    [see a (go ++ [.choose (some (.deck 1 false)), .choose (some (.discard [0]))]),
      see a (go ++ [.choose (some (.deck 1 false)), .choose (some (.discard [2])),
        .trigger 0 (some (.monster .opp 0)), .pass, .pass]),
      see a (go ++ [.choose (some (.deck 0 false))]),
      see a (go ++ [.choose (some (.deck 1 false)), .choose none]),
      see a (go ++ [.choose (some (.deck 2 false)), .choose (some (.discard [0])), .activate 0 none]),
      see (s [] d) (go ++ [.choose (some (.deck 2 false)), .choose (some (.discard [0]))]),
      see (s [hyo] [geminiElf]) [.activate 0 none]] =
    [some ([["暗黑回廊", "暗黑界的刺客 卡其"], ["双生精灵", "暗黑界的骑士 祖尔"], ["暗黑回廊", "冰"]], ["紫翠玉龙"]), some ([["冰", "暗黑回廊"],
      ["双生精灵", "暗黑界的骑士 祖尔"], ["暗黑回廊", "暗黑界的刺客 卡其"]], []), none, none, none, some ([[], ["双生精灵", "暗黑界的刺客 卡其"],
      ["暗黑回廊", "暗黑界的骑士 祖尔"]], ["紫翠玉龙"]), none] := by decide +kernel

/-! ## 残局 612：世代交替

自己场上有隆隆隆巨人（攻 2000，召唤成功时从墓地把 1 只「隆隆隆」怪兽守备表示特殊召唤）和巨斧袭击者（攻 1700），盖放着世代交替
（破坏自己场上 1 只表侧表示怪兽，那之后从卡组把 1 张同名卡加入手卡）；卡组有隆隆隆巨人、隆隆隆石人和巨斧袭击者，额外卡组有宝石骑士·珍珠（4 星怪兽 × 2，攻 2600）；
对手场上没有怪兽，基本分 4300。

破坏隆隆隆巨人，把第二张隆隆隆巨人加入手卡召唤，墓地的那只再特殊召唤：1 只变成 2 只，超量召唤宝石骑士·珍珠（2600），再加上巨斧袭击者（1700）。 -/

def puzzle612 (lp : Nat) : State :=
  State.setup { monsters := [gogogoGiant.toMonster, axeRaider.toMonster], spellTraps := [generationShift.toSet],
                deck := [gogogoGiant, gogogoGolem, axeRaider], extra := [gemKnightPearl] }
    { lp }

theorem puzzle612_line :
    (puzzle612 4300).isLethal [.activateSet 0 (some (.monster .mine 0)) [], .pass, .pass,
      .choose (some (.deck 0 false)), .summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .extraSummon 0 [1, 2] false, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle612_wins : (puzzle612 4300).Wins := by win_search

theorem puzzle612_lp4301 : ¬ (puzzle612 4301).Wins := by no_win_search

/-- 世代交替破坏自己表侧表示的怪兽，那之后从卡组把 1 张同名卡加入手卡；不能选别的卡，也不能不选。卡组没有同名卡的怪兽、里侧表示的怪兽、对方的怪兽都不能当对象。
对象已经离场、没有破坏成功（两只武神器-道返互相保护）的话不加入手卡；自然茄子的「可以」的诱发效果错过时点。结果是 [自己的怪兽，自己的手卡，自己的卡组，自己的墓地] -/
theorem puzzle612_rules :
    let s := fun (m : List Monster) (d : List Card) => State.setup
      { monsters := m, deck := d, spellTraps := [generationShift.toSet, mysticalSpaceTyphoon.toSet],
        grave := [naturiaCliff] }
      { hand := [hyo], monsters := [geminiElf.toMonster], spellTraps := [raigekiBreak.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.deck.map (·.name), t.me.grave.map (·.name)]);
    let a := s [geminiElf.toMonster, axeRaider.toMonster, hyo.toMonster .faceDown] [geminiElf, hyo, geminiElf];
    let hit := fun i => [Action.activateSet 0 (some (.monster .mine i)), .pass, .pass];
    [see a (hit 0 ++ [.choose (some (.deck 2 false))]),
      see a (hit 0 ++ [.choose (some (.deck 1 false))]),
      see a (hit 0 ++ [.choose none]),
      see a [.activateSet 0 (some (.monster .mine 1))],
      see a [.activateSet 0 (some (.monster .mine 2))],
      see a [.activateSet 0 (some (.monster .opp 0))],
      see a [.activateSet 0 (some (.monster .mine 0)), .activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass],
      see (s [bujingiWarg.toMonster .defense, bujingiWarg.toMonster .defense] [bujingiWarg]) (hit 0),
      see (s [naturiaEggplant.toMonster] [naturiaEggplant]) (hit 0 ++ [.choose (some (.deck 0 false))]),
      see (s [naturiaEggplant.toMonster] [naturiaEggplant]) (hit 0 ++ [.choose (some (.deck 0 false)),
        .trigger 0 (some (.grave .mine 0))])] =
    [some [["巨斧袭击者", "冰"], ["双生精灵"], ["冰", "双生精灵"], ["自然壁", "双生精灵", "世代交替"]], none, none, none, none, none,
      some [["巨斧袭击者", "冰"], [], ["双生精灵", "冰", "双生精灵"], ["自然壁", "双生精灵", "世代交替"]], some [["武神器-道返", "武神器-道返"], [],
      ["武神器-道返"], ["自然壁", "世代交替"]], some [[], ["自然茄子"], [], ["自然壁", "自然茄子", "世代交替"]], none] := by decide +kernel

/-- 恶魔之技破坏场上 1 张卡，那之后可以从卡组把 1 只恶魔族怪兽送去墓地；自己场上要有表侧表示的恶魔族怪兽。破坏自己的自然茄子时，不送恶魔族怪兽去墓地的话它的诱发效果可以发动，
送的话错过时点。没有破坏成功、卡组没有恶魔族怪兽的话没有后半句。结果是 [自己的怪兽，自己的手卡，自己的卡组，自己的墓地，对方的墓地] -/
theorem puzzle612_glitch_rules :
    let s := fun (m o : List Monster) (d : List Card) => State.setup
      { monsters := m, deck := d, spellTraps := [archfiendsGhastlyGlitch.toSet], grave := [naturiaCliff] }
      { monsters := o, spellTraps := [sakuretsuArmor.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.deck.map (·.name), t.me.grave.map (·.name),
        t.opp.grave.map (·.name)]);
    let a := s [laJinnTheMysticalGenieOfTheLamp.toMonster, naturiaEggplant.toMonster] [geminiElf.toMonster]
      [hyo, summonedSkull, geminiElf];
    let w := s [laJinnTheMysticalGenieOfTheLamp.toMonster]
      [bujingiWarg.toMonster .defense, bujingiWarg.toMonster .defense] [summonedSkull];
    let hit := [Action.activateSet 0 (some (.monster .opp 0)), .pass, .pass];
    let own := [Action.activateSet 0 (some (.monster .mine 1)), .pass, .pass];
    [see a (hit ++ [.choose (some (.deck 1 false))]),
      see a (hit ++ [.choose none]),
      see a (hit ++ [.choose (some (.deck 0 false))]),
      see a (own ++ [.choose none, .trigger 0 (some (.grave .mine 0)), .pass, .pass]),
      see a (own ++ [.choose (some (.deck 1 false)), .trigger 0 (some (.grave .mine 0))]),
      see w hit,
      see (s [laJinnTheMysticalGenieOfTheLamp.toMonster] [geminiElf.toMonster] [hyo]) hit,
      see (s [laJinnTheMysticalGenieOfTheLamp.toMonster .faceDown] [geminiElf.toMonster] [hyo])
        [.activateSet 0 (some (.monster .opp 0))],
      see (s [axeRaider.toMonster] [geminiElf.toMonster] [summonedSkull])
        [.activateSet 0 (some (.monster .opp 0))]] =
    [some [["灯之魔精", "自然茄子"], [], ["冰", "双生精灵"], ["自然壁", "恶魔之技", "恶魔召唤"], ["双生精灵"]], some [["灯之魔精", "自然茄子"], [],
      ["冰", "恶魔召唤", "双生精灵"], ["自然壁", "恶魔之技"], ["双生精灵"]], none, some [["灯之魔精"], ["自然壁"], ["冰", "恶魔召唤", "双生精灵"],
      ["自然茄子", "恶魔之技"], []], none, some [["灯之魔精"], [], ["恶魔召唤"], ["自然壁", "恶魔之技"], []], some [["灯之魔精"], [],
      ["冰"], ["自然壁", "恶魔之技"], ["双生精灵"]], none, none] := by decide +kernel

/-! ## 残局 613：苦涩的决断

自己手卡有苦涩的决断（从卡组把 1 只 4 星以下的通常怪兽送去墓地，再把 1 只同名怪兽加入手卡）和死者苏生；卡组有双生精灵（攻 1900）、2 张紫翠玉龙（攻 2000）和 2 张恶魔召唤（6 星），
额外卡组有宝石骑士·珍珠（攻 2600）；对手场上有巨斧袭击者（攻 1700），基本分 2300。

双生精灵在卡组只有 1 张，恶魔召唤的等级太高，能选的只有紫翠玉龙：一张送去墓地用死者苏生特殊召唤，一张加入手卡召唤，战斗破坏巨斧袭击者（300）之后再直接攻击（2000）。
超量召唤宝石骑士·珍珠的话只有 900。 -/

def puzzle613 (lp : Nat) : State :=
  State.setup { hand := [painfulDecision, monsterReborn], extra := [gemKnightPearl],
                deck := [geminiElf, alexandriteDragon, alexandriteDragon, summonedSkull, summonedSkull] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle613_line :
    (puzzle613 2300).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle613_wins : (puzzle613 2300).Wins := by win_search

theorem puzzle613_lp2301 : ¬ (puzzle613 2301).Wins := by no_win_search

/-- 苦涩的决断从卡组把 1 只 4 星以下的通常怪兽送去墓地，把同名怪兽加入手卡；卡组只有 1 张的怪兽、效果怪兽、5 星以上的怪兽都不能选，都没有的话不能发动。
一定要选；1 回合只能发动 1 张。结果是 [自己的手卡，自己的卡组，自己的墓地] -/
theorem puzzle613_rules :
    let s := fun (d : List Card) => State.setup
      { hand := [painfulDecision, painfulDecision], deck := d, monsters := [axeRaider.toMonster] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.deck, t.me.grave].map (·.map (·.name)));
    let a := s [geminiElf, hyo, naturiaEggplant, hyo, blueEyesWhiteDragon, naturiaEggplant, blueEyesWhiteDragon];
    let go := fun i => [Action.activate 0 none, .pass, .pass, .choose (some (.deck i false))];
    [see a (go 1), see a (go 3), see a (go 0), see a (go 2), see a (go 4),
      see a [.activate 0 none, .pass, .pass, .choose none],
      see a (go 1 ++ [.activate 0 none]),
      see (s [geminiElf, hyo]) [.activate 0 none]] =
    [some [["苦涩的决断", "冰"], ["双生精灵", "自然茄子", "青眼白龙", "自然茄子", "青眼白龙"], ["冰", "苦涩的决断"]], some [["苦涩的决断", "冰"],
      ["双生精灵", "自然茄子", "青眼白龙", "自然茄子", "青眼白龙"], ["冰", "苦涩的决断"]], none, none, none, none, none, none] := by
      decide +kernel

/-! ## 残局 614：龙之灵庙

自己手卡有龙之灵庙（从卡组把 1 只龙族怪兽送去墓地，送去墓地的是龙族通常怪兽的话，可以再送 1 只龙族怪兽）和暗黑武装龙
（攻 2800，自己墓地的暗属性怪兽正好 3 只的场合才能特殊召唤；除外墓地 1 只暗属性怪兽，破坏场上 1 张卡），墓地有狂暴恶魔（暗属性）；
卡组有紫翠玉龙（光属性通常怪兽）、真红眼黑龙（暗属性通常怪兽）和异界的棘紫龙（暗属性效果怪兽）；对手场上有紫翠玉龙，盖放着炸裂装甲，基本分 2800。

先送真红眼黑龙：它是通常怪兽，所以可以再送异界的棘紫龙，暗属性怪兽正好 3 只。先送异界的棘紫龙的话没有第二只。暗黑武装龙破坏对手的两张卡之后直接攻击。 -/

def puzzle614 (lp : Nat) : State :=
  State.setup { hand := [dragonShrine, darkArmedDragon], grave := [madArchfiend],
                deck := [alexandriteDragon, redEyesBlackDragon, interplanetarypurplythornyDragon] }
    { lp, monsters := [alexandriteDragon.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle614_line :
    (puzzle614 2800).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .choose (some (.deck 1 false)), .proc 0 false [], .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)),
      .pass, .pass, .ignite 0 [0] (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle614_wins : (puzzle614 2800).Wins := by win_search

theorem puzzle614_lp2801 : ¬ (puzzle614 2801).Wins := by no_win_search

/-- 龙之灵庙从卡组把 1 只龙族怪兽送去墓地；是通常怪兽的话可以再送 1 只（地狱帝王龙这样的二重怪兽在墓地当作通常怪兽，也可以），不是的话就到此为止。
不能选别的种族；1 回合只能发动 1 张。结果是 [自己的手卡，自己的卡组，自己的墓地] -/
theorem puzzle614_rules :
    let s := fun (d : List Card) => State.setup
      { hand := [dragonShrine, dragonShrine], deck := d, monsters := [axeRaider.toMonster] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.deck, t.me.grave].map (·.map (·.name)));
    let a := s [redEyesBlackDragon, alexandriteDragon, interplanetarypurplythornyDragon, chthonianEmperorDragon,
      axeRaider];
    let go := fun i => [Action.activate 0 none, .pass, .pass, .choose (some (.deck i false))];
    [see a (go 0 ++ [.choose (some (.deck 1 false))]),
      see a (go 0 ++ [.choose none]),
      see a (go 0 ++ [.choose (some (.deck 3 false))]),
      see a (go 2),
      see a (go 3 ++ [.choose (some (.deck 0 false))]),
      see a (go 4),
      see a (go 2 ++ [.activate 0 none]),
      see (s [redEyesBlackDragon, axeRaider]) (go 0)] =
    [some [["龙之灵庙"], ["紫翠玉龙", "地狱帝王龙", "巨斧袭击者"], ["真红眼黑龙", "龙之灵庙", "异界的棘紫龙"]], some [["龙之灵庙"], ["紫翠玉龙",
      "异界的棘紫龙", "地狱帝王龙", "巨斧袭击者"], ["真红眼黑龙", "龙之灵庙"]], none, some [["龙之灵庙"], ["真红眼黑龙", "紫翠玉龙", "地狱帝王龙",
      "巨斧袭击者"], ["异界的棘紫龙", "龙之灵庙"]], some [["龙之灵庙"], ["紫翠玉龙", "异界的棘紫龙", "巨斧袭击者"], ["地狱帝王龙", "龙之灵庙", "真红眼黑龙"]],
      none, none, some [["龙之灵庙"], ["巨斧袭击者"], ["真红眼黑龙", "龙之灵庙"]]] := by decide +kernel

/-! ## 残局 615：红玉之宝札

自己手卡有红玉之宝札（把手卡 1 只 7 星「真红眼」怪兽送去墓地，抽 2 张，那之后可以从卡组把 1 只 7 星「真红眼」怪兽送去墓地）、真红眼黑龙（攻 2400）和双生精灵（攻 1900）；
卡组从上面开始是死者苏生、真红眼暗龙（攻 2400，解放 1 只「真红眼黑龙」从手卡特殊召唤，自己墓地每有 1 只龙族怪兽攻击力上升 300）和真红眼黑龙；对手场上没有怪兽，基本分 4900。

抽到死者苏生和真红眼暗龙，再把卡组的真红眼黑龙送去墓地。死者苏生特殊召唤一只真红眼黑龙，解放它特殊召唤真红眼暗龙：墓地有 2 只龙族怪兽，攻击力是 3000。
不把卡组的真红眼黑龙送去墓地的话少 300。 -/

def puzzle615 (lp : Nat) : State :=
  State.setup { hand := [cardsOfTheRedStone, redEyesBlackDragon, geminiElf],
                deck := [monsterReborn, redEyesDarknessDragon, redEyesBlackDragon] }
    { lp }

theorem puzzle615_line :
    (puzzle615 4900).isLethal [.activate 0 none [0], .pass, .pass, .choose (some (.deck 0 false)),
      .activate 1 (some (.grave .mine 0)), .pass, .pass, .summon 0 [], .pass, .pass, .proc 0 false [0], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle615_wins : (puzzle615 4900).Wins := by win_search

theorem puzzle615_lp4901 : ¬ (puzzle615 4901).Wins := by no_win_search

/-- 红玉之宝札把手卡 1 只 7 星「真红眼」怪兽送去墓地作为代价，抽 2 张，那之后可以从卡组把 1 只 7 星「真红眼」怪兽送去墓地；刚抽到手卡的那只不能送。
卡组不到 2 张的话不能发动；发动被神之宣告无效的话，代价照样支付，后面都不处理。结果是 [自己的手卡，自己的卡组，自己的墓地] -/
theorem puzzle615_rules :
    let s := fun (d : List Card) (x : SetCard) => State.setup
      { hand := [cardsOfTheRedStone, redEyesBlackDragon, hyo], deck := d, monsters := [axeRaider.toMonster] }
      { monsters := [axeRaider.toMonster], spellTraps := [x, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.deck, t.me.grave].map (·.map (·.name)));
    let d := [geminiElf, axeRaider, redEyesBlackDragon, hyo];
    let a := s d sakuretsuArmor.toSet;
    let go := [Action.activate 0 none [0], .pass, .pass];
    [see a (go ++ [.choose (some (.deck 0 false))]),
      see a (go ++ [.choose none]),
      see a (go ++ [.choose (some (.deck 1 false))]),
      see a [.activate 0 none [1]],
      see (s [redEyesBlackDragon, hyo, geminiElf] sakuretsuArmor.toSet) go,
      see (s [redEyesBlackDragon] sakuretsuArmor.toSet) [.activate 0 none [0]],
      see (s d solemnJudgment.toSet) [.activate 0 none [0], .activateSet 0 none, .pass, .pass]] =
    [some [["冰", "双生精灵", "巨斧袭击者"], ["冰"], ["真红眼黑龙", "红玉之宝札", "真红眼黑龙"]], some [["冰", "双生精灵", "巨斧袭击者"], ["真红眼黑龙",
      "冰"], ["真红眼黑龙", "红玉之宝札"]], none, none, some [["冰", "真红眼黑龙", "冰"], ["双生精灵"], ["真红眼黑龙", "红玉之宝札"]], none,
      some [["冰"], ["双生精灵", "巨斧袭击者", "真红眼黑龙", "冰"], ["真红眼黑龙", "红玉之宝札"]]] := by decide +kernel

/-! ## 残局 616：同调贪欲

自己场上有巨人斗士（攻 2800）和魔力人造人（攻 2400），手卡有同调贪欲（场上有同调怪兽时抽 1 张，有 3 只以上的话可以再抽 1 张）和地割（破坏对方攻击力最低的 1 只表侧表示怪兽）；
卡组从上面开始是火球（给与 500 伤害）、昼夜的大火灾（给与 800 伤害）和冰；对手场上有幻层守护者 阿玛迪斯（同调怪兽，攻 2300），基本分 6500。

对方的同调怪兽也算数：要先发动同调贪欲抽 2 张，再用地割破坏幻层守护者 阿玛迪斯。先破坏的话场上只有 2 只同调怪兽，抽不到昼夜的大火灾。 -/

def puzzle616 (lp : Nat) : State :=
  State.setup { monsters := [colossalFighter.toMonster, magicalAndroid.toMonster], hand := [synchroCreed, fissure],
                deck := [hinotama, ookazi, hyo] }
    { lp, monsters := [armadesKeeperOfBoundaries.toMonster] }

theorem puzzle616_line :
    (puzzle616 6500).isLethal [.activate 0 none, .pass, .pass, .choose (some (.alt 0)), .activate 0 none, .pass,
      .pass, .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle616_wins : (puzzle616 6500).Wins := by win_search

theorem puzzle616_lp6501 : ¬ (puzzle616 6501).Wins := by no_win_search

/-- 同调贪欲在场上有同调怪兽时才能发动，抽 1 张；处理时场上有 3 只以上同调怪兽（双方的都算）的话可以再抽 1 张。连锁雷破破坏 1 只、只剩 2 只的话不能再抽；卡组没有卡了也不能。
1 回合只能发动 1 张。结果是 [自己的手卡，自己的卡组，自己的墓地，对方的墓地] -/
theorem puzzle616_rules :
    let s := fun (m o : List Monster) (d : List Card) => State.setup
      { hand := [synchroCreed, synchroCreed], deck := d, monsters := m }
      { hand := [hyo], monsters := o, spellTraps := [raigekiBreak.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.deck, t.me.grave, t.opp.grave].map (·.map (·.name)));
    let x := colossalFighter.toMonster;
    let y := magicalAndroid.toMonster;
    let d := [geminiElf, axeRaider, hyo];
    let a := s [x, y] [x] d;
    let go := [Action.activate 0 none, .pass, .pass];
    [see a (go ++ [.choose (some (.alt 0))]),
      see a (go ++ [.choose none]),
      see a (go ++ [.choose none, .activate 0 none]),
      see a [.activate 0 none, .activateSet 0 (some (.monster .mine 1)) [0], .pass, .pass],
      see (s [axeRaider.toMonster] [x] d) go,
      see (s [x, y] [axeRaider.toMonster] d) go,
      see (s [x, y] [x] [geminiElf]) go,
      see (s [axeRaider.toMonster] [axeRaider.toMonster] d) [.activate 0 none]] =
    [some [["同调贪欲", "双生精灵", "巨斧袭击者"], ["冰"], ["同调贪欲"], []], some [["同调贪欲", "双生精灵"], ["巨斧袭击者", "冰"], ["同调贪欲"],
      []], none, some [["同调贪欲", "双生精灵"], ["巨斧袭击者", "冰"], ["魔力人造人", "同调贪欲"], ["冰", "雷破"]], some [["同调贪欲",
      "双生精灵"], ["巨斧袭击者", "冰"], ["同调贪欲"], []], some [["同调贪欲", "双生精灵"], ["巨斧袭击者", "冰"], ["同调贪欲"], []],
      some [["同调贪欲", "双生精灵"], [], ["同调贪欲"], []], none] := by decide +kernel

/-! ## 残局 617：熔岩谷龙骑士

自己场上有熔岩谷龙骑士（攻 2500，1 回合 1 次，从卡组把 1 只「熔岩」怪兽加入手卡，那之后从手卡选 1 只「熔岩」怪兽送去墓地），手卡有熔岩炎树海的妖女（攻 300），
墓地有熔岩炮手和熔岩枪杖手；卡组有熔岩风神翼龙（攻 1300）、熔岩焚烧者（攻 2100，自己墓地的「熔岩」怪兽有 3 种以上的场合可以从手卡特殊召唤）和双生精灵；
对手场上没有怪兽，基本分 4600。

把熔岩焚烧者加入手卡，那之后把手卡的熔岩炎树海的妖女送去墓地：墓地的「熔岩」怪兽正好 3 种，熔岩焚烧者可以特殊召唤。 -/

def puzzle617 (lp : Nat) : State :=
  State.setup { monsters := [lavalvalDragun.toMonster], hand := [lavalForestSprite],
                grave := [lavalCannon, lavalLancelord], deck := [lavalCoatl, lavalBurner, geminiElf] }
    { lp }

theorem puzzle617_line :
    (puzzle617 4600).isLethal [.ignite 0 [] none, .pass, .pass, .choose (some (.deck 1 false)),
      .choose (some (.discard [0])), .proc 0 false [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle617_wins : (puzzle617 4600).Wins := by win_search

theorem puzzle617_lp4601 : ¬ (puzzle617 4601).Wins := by no_win_search

/-- 熔岩谷龙骑士 1 回合 1 次，从卡组把 1 只「熔岩」怪兽加入手卡，那之后从手卡选 1 只「熔岩」怪兽送去墓地：可以是刚加入手卡的那只，不能是别的怪兽，也不能不选。
发动被天罚无效的话都不处理；卡组没有「熔岩」怪兽的话不能发动。结果是 [自己的怪兽，自己的手卡，自己的卡组，自己的墓地] -/
theorem puzzle617_rules :
    let s := fun (d : List Card) => State.setup
      { hand := [lavalBurner, hyo], deck := d, monsters := [lavalvalDragun.toMonster] }
      { hand := [hyo], monsters := [axeRaider.toMonster],
        spellTraps := [divineWrath.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.deck.map (·.name), t.me.grave.map (·.name)]);
    let a := s [lavalCannon, geminiElf, lavalForestSprite];
    let go := [Action.ignite 0 [] none, .pass, .pass];
    [see a (go ++ [.choose (some (.deck 0 false)), .choose (some (.discard [0]))]),
      see a (go ++ [.choose (some (.deck 0 false)), .choose (some (.discard [2]))]),
      see a (go ++ [.choose (some (.deck 0 false)), .choose (some (.discard [1]))]),
      see a (go ++ [.choose (some (.deck 0 false)), .choose none]),
      see a (go ++ [.choose (some (.deck 1 false))]),
      see a (go ++ [.choose (some (.deck 0 false)), .choose (some (.discard [2])), .ignite 0 [] none]),
      see a [.ignite 0 [] none, .activateSet 0 none [0], .pass, .pass],
      see (s [geminiElf]) [.ignite 0 [] none]] =
    [some [["熔岩谷龙骑士"], ["冰", "熔岩炮手"], ["双生精灵", "熔岩炎树海的妖女"], ["熔岩焚烧者"]], some [["熔岩谷龙骑士"], ["熔岩焚烧者", "冰"],
      ["双生精灵", "熔岩炎树海的妖女"], ["熔岩炮手"]], none, none, none, none, some [[], ["熔岩焚烧者", "冰"], ["熔岩炮手", "双生精灵",
      "熔岩炎树海的妖女"], ["熔岩谷龙骑士"]], none] := by decide +kernel

/-! ## 残局 618：木天蓼仙狸

自己场上有木天蓼仙狸（风属性，2 星，把自己解放，把墓地 1 只 2 星怪兽特殊召唤，那之后可以从手卡把 1 只属性不同的 2 星怪兽特殊召唤），手卡有银河海蛇（光属性，2 星，调整，攻 1000）和
巨斧袭击者（4 星，攻 1700），墓地有杀人小丑僵尸（暗属性，2 星，攻 1350）和埴轮（地属性，2 星，攻 500），额外卡组有大地之骑士 盖亚骑士（6 星，攻 2600）和巨人斗士（8 星，攻 2800）；
对手场上有紫翠玉龙（攻 2000），基本分 1950。

特殊召唤杀人小丑僵尸和银河海蛇，召唤巨斧袭击者，用 4 星和 2 星的怪兽同调召唤盖亚骑士：战斗破坏紫翠玉龙（600），杀人小丑僵尸直接攻击（1350）。
三只都当素材同调召唤巨人斗士的话只有 800。 -/

def puzzle618 (lp : Nat) : State :=
  State.setup { monsters := [silvervineSenri.toMonster], hand := [galaxySerpent, axeRaider],
                grave := [clownZombie, haniwa], extra := [gaiaKnightTheForceOfEarth, colossalFighter] }
    { lp, monsters := [alexandriteDragon.toMonster] }

theorem puzzle618_line :
    (puzzle618 1950).isLethal [.summon 1 [], .pass, .pass, .ignite 0 [0] (some (.grave .mine 0)), .pass, .pass,
      .choose (some (.hand 0 false)), .extraSummon 0 [0, 2] false, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle618_wins : (puzzle618 1950).Wins := by win_search

theorem puzzle618_lp1951 : ¬ (puzzle618 1951).Wins := by no_win_search

/-- 木天蓼仙狸把自己解放，把墓地「木天蓼仙狸」以外的 1 只 2 星怪兽特殊召唤，那之后可以从手卡把 1 只属性不同的 2 星怪兽特殊召唤（表示形式自己选）；属性相同的、不是 2 星的都不能选。
对象被 D.D.乌鸦除外的话不能从手卡特殊召唤；卡名的效果 1 回合 1 次。结果是（[自己的手卡，自己的墓地]，自己的怪兽和表示形式） -/
theorem puzzle618_rules :
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, monsters := [silvervineSenri.toMonster, silvervineSenri.toMonster] }
      { hand := [dDCrow], monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.grave].map (·.map (·.name)), t.me.monsters.map fun m => (m.name, m.pos));
    let a := s [atlanteanPikeman, clownZombie, hyo] [clownZombie, hyo, silvervineSenri];
    let go := [Action.ignite 0 [0] (some (.grave .mine 0)), .pass, .pass];
    [see a (go ++ [.choose (some (.hand 0 false))]),
      see a (go ++ [.choose (some (.hand 0 true))]),
      see a (go ++ [.choose none]),
      see a (go ++ [.choose (some (.hand 1 false))]),
      see a (go ++ [.choose (some (.hand 2 false))]),
      see a [.ignite 0 [0] (some (.grave .mine 1))],
      see a [.ignite 0 [0] (some (.grave .mine 2))],
      see a [.ignite 0 [0] (some (.grave .mine 0)), .activate 0 (some (.grave .mine 0)), .pass, .pass],
      see a (go ++ [.choose none, .ignite 0 [0] (some (.grave .mine 0))]),
      see (s [clownZombie] [clownZombie]) go] =
    [some ([["杀人小丑僵尸", "冰"], ["冰", "木天蓼仙狸", "木天蓼仙狸"]], [("木天蓼仙狸", .attack), ("杀人小丑僵尸", .attack), ("海皇的长枪兵",
      .attack)]), some ([["杀人小丑僵尸", "冰"], ["冰", "木天蓼仙狸", "木天蓼仙狸"]], [("木天蓼仙狸", .attack), ("杀人小丑僵尸", .attack),
      ("海皇的长枪兵", .defense)]), some ([["海皇的长枪兵", "杀人小丑僵尸", "冰"], ["冰", "木天蓼仙狸", "木天蓼仙狸"]], [("木天蓼仙狸", .attack),
      ("杀人小丑僵尸", .attack)]), none, none, none, none, some ([["海皇的长枪兵", "杀人小丑僵尸", "冰"], ["冰", "木天蓼仙狸", "木天蓼仙狸"]],
      [("木天蓼仙狸", .attack)]), none, some ([["杀人小丑僵尸"], ["木天蓼仙狸"]], [("木天蓼仙狸", .attack),
      ("杀人小丑僵尸", .attack)])] := by
      decide +kernel

/-! ## 残局 619：迅捷翻车鱼

自己场上有迅捷翻车鱼（攻 1000，被战斗破坏送去墓地时从卡组把 1 只鱼族怪兽送去墓地，那之后可以从卡组把 1 只「迅捷翻车鱼」特殊召唤）和双生精灵（攻 1900），
卡组有 2 张迅捷翻车鱼、彩虹鱼、神鱼（都是鱼族）和冰；对手场上有巨斧袭击者（攻 1700）和 2 只暗黑蝙蝠（攻 1000），基本分 1200。

迅捷翻车鱼和暗黑蝙蝠同归于尽，从卡组特殊召唤的那只还能攻击，再和第二只暗黑蝙蝠同归于尽；双生精灵战斗破坏巨斧袭击者（200），第三只迅捷翻车鱼直接攻击（1000）。
每次送去墓地的要选别的鱼族怪兽，把迅捷翻车鱼自己送去墓地的话就不够了。 -/

def puzzle619 (lp : Nat) : State :=
  State.setup { monsters := [nimbleSunfish.toMonster, geminiElf.toMonster],
                deck := [nimbleSunfish, nimbleSunfish, c7ColoredFish, bottomDweller, hyo] }
    { lp, monsters := [axeRaider.toMonster, darkBat.toMonster, darkBat.toMonster] }

theorem puzzle619_line :
    (puzzle619 1200).isLethal [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 2 false)), .choose (some (.deck 0 false)),
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)), .choose (some (.deck 0 false)),
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle619_wins : (puzzle619 1200).Wins := by win_search

theorem puzzle619_lp1201 : ¬ (puzzle619 1201).Wins := by no_win_search

/-- 迅捷翻车鱼被战斗破坏时从卡组把 1 只鱼族怪兽送去墓地，那之后可以从卡组把 1 只「迅捷翻车鱼」特殊召唤（表示形式自己选），特殊召唤的那只可以攻击；都不能选别的怪兽。
卡组没有「迅捷翻车鱼」的话就到此为止。结果是（[自己的卡组，自己的墓地]，自己的怪兽和表示形式） -/
theorem puzzle619_rules :
    let s := fun (d : List Card) => State.setup
      { deck := d, monsters := [nimbleSunfish.toMonster] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.deck, t.me.grave].map (·.map (·.name)), t.me.monsters.map fun m => (m.name, m.pos));
    let a := s [hyo, nimbleSunfish, c7ColoredFish, nimbleSunfish];
    let go := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass];
    [see a (go ++ [.choose (some (.deck 2 false)), .choose (some (.deck 1 false))]),
      see a (go ++ [.choose (some (.deck 2 false)), .choose (some (.deck 1 true))]),
      see a (go ++ [.choose (some (.deck 2 false)), .choose none]),
      see a (go ++ [.choose (some (.deck 2 false)), .choose (some (.deck 0 false))]),
      see a (go ++ [.choose (some (.deck 1 false)), .choose (some (.deck 2 false)), .attack 0 (some 0), .pass, .pass,
        .pass, .pass]),
      see a (go ++ [.choose (some (.deck 0 false))]),
      see (s [hyo, c7ColoredFish]) (go ++ [.choose (some (.deck 1 false))])] =
    [some ([["冰", "迅捷翻车鱼"], ["迅捷翻车鱼", "彩虹鱼"]], [("迅捷翻车鱼", .attack)]), some ([["冰", "迅捷翻车鱼"], ["迅捷翻车鱼", "彩虹鱼"]],
      [("迅捷翻车鱼", .defense)]), some ([["冰", "迅捷翻车鱼", "迅捷翻车鱼"], ["迅捷翻车鱼", "彩虹鱼"]], []), none, some ([["冰", "彩虹鱼"],
      ["迅捷翻车鱼", "迅捷翻车鱼", "迅捷翻车鱼"]], []), none, some ([["冰"], ["迅捷翻车鱼", "彩虹鱼"]], [])] := by decide +kernel

/-- 白兵战型援助机器人战斗破坏怪兽的话抽 1 张，那之后选 1 张手卡放回卡组最下面，可以是刚抽到的那张；一定要选。结果是（[自己的手卡，自己的卡组]，双方的基本分） -/
theorem puzzle619_robo_rules :
    let s := fun (h d : List Card) => State.setup
      { hand := h, deck := d, monsters := [helpingRoboForCombat.toMonster] }
      { monsters := [silverFang.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.deck].map (·.map (·.name)), [t.me.lp, t.opp.lp]);
    let a := s [hyo] [geminiElf, axeRaider];
    let go := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass];
    [see a (go ++ [.choose (some (.discard [0]))]),
      see a (go ++ [.choose (some (.discard [1]))]),
      see a (go ++ [.choose none]),
      see (s [] [geminiElf, axeRaider]) (go ++ [.choose (some (.discard [0]))])] =
    [some ([["双生精灵"], ["巨斧袭击者", "冰"]], [8000, 7600]), some ([["冰"], ["巨斧袭击者", "双生精灵"]], [8000, 7600]), none,
      some ([[], ["巨斧袭击者", "双生精灵"]], [8000, 7600])] := by decide +kernel

/-! ## 残局 620：魔装机关车 迪科伊奇

自己场上有里侧守备表示的魔装机关车 迪科伊奇（攻 1400，反转：抽 1 张，再抽自己场上表侧表示的「魔货物车辆 博科伊奇」数量的卡）和魔货物车辆 博科伊奇（攻 500），手卡还有 1 只博科伊奇；
卡组从上面开始是冰、巨斧袭击者、限制解除（自己场上全部表侧表示的机械族怪兽攻击力变成 2 倍）和双生精灵；对手场上没有怪兽，基本分 4800。

先召唤第二只博科伊奇，再反转召唤迪科伊奇：场上有 2 只博科伊奇，一共抽 3 张，抽到限制解除，三只机械族怪兽的攻击力合计是 2400 的 2 倍。 -/

def puzzle620 (lp : Nat) : State :=
  State.setup { monsters := [dekoichiTheBattlechantedLocomotive.toMonster .faceDown,
                             bokoichiTheFreighteningCar.toMonster],
                hand := [bokoichiTheFreighteningCar], deck := [hyo, axeRaider, limiterRemoval, geminiElf] }
    { lp }

theorem puzzle620_line :
    (puzzle620 4800).isLethal [.summon 0 [], .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass,
      .activate 2 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle620_wins : (puzzle620 4800).Wins := by win_search

theorem puzzle620_lp4801 : ¬ (puzzle620 4801).Wins := by no_win_search

/-- 魔装机关车 迪科伊奇反转的话抽 1 张，再抽自己场上表侧表示的「魔货物车辆 博科伊奇」数量的卡：里侧表示的、对方场上的都不算。数的是处理时的数量，连锁雷破破坏 1 只的话少抽 1 张。
结果是 [自己的手卡，自己的卡组] -/
theorem puzzle620_rules :
    let s := fun (m o : List Monster) => State.setup
      { monsters := dekoichiTheBattlechantedLocomotive.toMonster .faceDown :: m,
        deck := [geminiElf, axeRaider, hyo, solitude, silverFang] }
      { hand := [hyo], monsters := o, spellTraps := [raigekiBreak.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => [t.me.hand.map (·.name), t.me.deck.map (·.name)];
    let b := bokoichiTheFreighteningCar.toMonster;
    let c := bokoichiTheFreighteningCar.toMonster .faceDown;
    let go := [Action.changePosition 0, .trigger 0 none, .pass, .pass];
    [see (s [b, c] []) go, see (s [b, b] []) go, see (s [axeRaider.toMonster] [b]) go,
      see (s [b, b] [])
        [.changePosition 0, .trigger 0 none, .activateSet 0 (some (.monster .mine 1)) [0], .pass, .pass]] =
    [some [["双生精灵", "巨斧袭击者"], ["冰", "孤寂", "银牙狼"]], some [["双生精灵", "巨斧袭击者", "冰"], ["孤寂", "银牙狼"]], some [["双生精灵"],
      ["巨斧袭击者", "冰", "孤寂", "银牙狼"]], some [["双生精灵", "巨斧袭击者"], ["冰", "孤寂", "银牙狼"]]] := by decide +kernel

/-- 虚空之龙轮从卡组把 1 只幻龙族怪兽送去墓地；不能选别的种族，1 回合只能发动 1 张。后半句的「天威」怪兽还没有收录，所以现在只处理前半句。结果是 [自己的手卡，自己的卡组，自己的墓地] -/
theorem puzzle620_vessel_rules :
    let s := fun (d : List Card) => State.setup
      { hand := [vesselForTheDragonCycle, vesselForTheDragonCycle], deck := d, monsters := [axeRaider.toMonster] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.deck, t.me.grave].map (·.map (·.name)));
    let a := s [mysteryShellDragon, alexandriteDragon, unmaskedDragon];
    let go := fun i => [Action.activate 0 none, .pass, .pass, .choose (some (.deck i false))];
    [see a (go 0), see a (go 1), see a (go 2), see a (go 0 ++ [.activate 0 none]),
      see (s [alexandriteDragon]) [.activate 0 none]] =
    [some [["虚空之龙轮"], ["紫翠玉龙", "破面龙"], ["幻壳龙", "虚空之龙轮"]], none, some [["虚空之龙轮"], ["幻壳龙", "紫翠玉龙"], ["破面龙",
      "虚空之龙轮"]], none, none] := by decide +kernel

/-! ## 残局 621：阿修罗

自己场上有巨斧袭击者（攻 1700），盖放着突进（这个回合攻击力上升 700），手卡有阿修罗（攻 1700，可以向对方场上的全部怪兽各作 1 次攻击）
和双生精灵（攻 1900）；对手场上有冰（攻 800）、复仇的河童（攻 1200）和双生精灵，基本分 5000。

召唤阿修罗，突进给它用，攻击力变成 2400：三只怪兽一只一只攻击过去（1600、1200、500），巨斧袭击者再直接攻击。
召唤双生精灵的话对手的怪兽破坏不完。 -/

def puzzle621 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [asuraPriest, geminiElf],
                spellTraps := [rushRecklessly.toSet] }
    { lp, monsters := [hyo.toMonster, kappaAvenger.toMonster, geminiElf.toMonster] }

theorem puzzle621_line :
    (puzzle621 5000).isLethal [.summon 0 [], .pass, .pass, .activateSet 0 (some (.monster .mine 1)) [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle621_wins : (puzzle621 5000).Wins := by win_search

theorem puzzle621_lp5001 : ¬ (puzzle621 5001).Wins := by no_win_search

/-- **向对方怪兽全部各作 1 次攻击**（阿修罗）：每只怪兽 1 次，中间别的怪兽攻击过也可以；同一只（暗黑共鸣者 1 回合 1 次不会被战斗破坏）不能攻击 2 次。
攻击过怪兽以后不能再直接攻击；直接攻击的话只有 1 次。没有这个效果的巨斧袭击者只能攻击 1 次。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle621_rules :
    let s := fun (a : Monster) (ms : List Monster) => State.setup
      { monsters := [a, axeRaider.toMonster] } { monsters := ms };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let a := s asuraPriest.toMonster [hyo.toMonster, darkResonator.toMonster, haniwa.toMonster];
    let b := s asuraPriest.toMonster [haniwa.toMonster, solitude.toMonster];
    [see a (go 0 (some 0) ++ go 0 (some 0) ++ go 0 (some 1)),
      see a (go 0 (some 0) ++ go 0 (some 0) ++ go 0 (some 0)),
      see a (go 0 (some 1) ++ go 1 (some 1) ++ go 0 (some 0)),
      see b (go 0 (some 0) ++ go 0 (some 0) ++ go 1 none),
      see b (go 0 (some 0) ++ go 0 (some 0) ++ go 0 none),
      see (s asuraPriest.toMonster []) (go 0 none ++ go 1 none),
      see (s asuraPriest.toMonster []) (go 0 none ++ go 0 none),
      see (s axeRaider.toMonster [haniwa.toMonster, solitude.toMonster]) (go 0 (some 0) ++ go 0 (some 0))] =
    [some ([8000, 5500], [["阿修罗", "巨斧袭击者"], ["暗黑共鸣者"]]), none, some ([8000, 6300], [["阿修罗", "巨斧袭击者"], ["埴轮"]]),
      some ([8000, 4450], [["阿修罗", "巨斧袭击者"], []]), none, some ([8000, 4600], [["阿修罗", "巨斧袭击者"], []]), none,
      none] := by decide +kernel

/-- 同样的效果：贵甲螳螂（二重怪兽，再度召唤之后才有）、朱罗纪单脊龙、究极恐兽 -/
theorem puzzle621_more_rules :
    let s := fun (a : Card) (h : List Card) => State.setup { monsters := [a.toMonster], hand := h }
      { monsters := [hyo.toMonster, geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (x : State) l => (x.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let bp := [Action.toBattle, .pass, .pass];
    [see (s grasschopper []) ([.again 0, .pass, .pass] ++ bp ++ go 0 (some 0) ++ go 0 (some 0)),
      see (s grasschopper []) (bp ++ go 0 (some 0) ++ go 0 (some 0)),
      see (s jurracMonoloph [rushRecklessly]) ([.activate 0 (some (.monster .mine 0)), .pass, .pass] ++ bp ++
        go 0 (some 1) ++ go 0 (some 0)),
      see (s ultimateTyranno []) (bp ++ go 0 (some 1) ++ go 0 (some 0))] =
    [some ([8000, 6000], [["贵甲螳螂"], []]), none, some ([8000, 6300], [["朱罗纪单脊龙"], []]), some ([8000, 4700],
      [["究极恐兽"], []])] := by decide +kernel

/-- 元素英雄 荒野锯齿侠：融合召唤之后向对方怪兽全部各作 1 次攻击，之后不能直接攻击 -/
theorem puzzle621_wildedge_rules :
    let s := State.setup { monsters := [elementalHEROBladedge.toMonster],
                           hand := [polymerization, elementalHEROWildheart], extra := [elementalHEROWildedge] }
      { monsters := [hyo.toMonster, geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun l => (s.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let bp := [Action.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0] [0] false .main)),
      .toBattle, .pass, .pass];
    [see (bp ++ go 0 (some 0) ++ go 0 (some 0)), see (bp ++ go 0 (some 0) ++ go 0 (some 0) ++ go 0 none)] =
    [some ([8000, 5500], [["元素英雄 荒野锯齿侠"], []]), none] := by decide +kernel

/-- **神机王 乌尔**：向对方怪兽全部各作 1 次攻击，对方受到的战斗伤害是 0（直接攻击也是），自己受到的不变 -/
theorem puzzle621_ur_rules :
    let s := fun (ms : List Monster) => State.setup { monsters := [machineLordUr.toMonster, axeRaider.toMonster] }
      { monsters := ms };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    [see (s [hyo.toMonster, haniwa.toMonster]) (go 0 (some 0) ++ go 0 (some 0) ++ go 1 none),
      see (s [hyo.toMonster, geminiElf.toMonster]) (go 0 (some 1)), see (s []) (go 0 none ++ go 1 none),
      see (s [mysticalElf.toMonster .defense]) (go 0 (some 0) ++ go 0 (some 0))] =
    [some ([8000, 6300], [["神机王 乌尔", "巨斧袭击者"], []]), some ([7700, 8000], [["巨斧袭击者"], ["冰", "双生精灵"]]),
      some ([8000, 6300], [["神机王 乌尔", "巨斧袭击者"], []]), none] := by decide +kernel

/-- **召唤兽 普尔加托里奥**：对方场上的卡（盖放的、魔法·陷阱卡都算）每有 1 张攻击力上升 200，破坏一张就少 200；贯穿伤害按那时的攻击力算。
结果是（[对方的基本分，自己怪兽的攻击力]，双方的怪兽） -/
theorem puzzle621_purgatrio_rules :
    let s := State.setup { monsters := [invokedPurgatrio.toMonster] }
      { monsters := [hyo.toMonster .defense, giantSoldierOfStone.toMonster .defense, haniwa.toMonster .faceDown],
        spellTraps := [sakuretsuArmor.toSet, mirrorForce.toSet] };
    let see := fun l => (s.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.opp.lp, (t.atksOf .mine).headD 0], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    [see [], see (go 0 (some 0)), see (go 0 (some 0) ++ go 0 (some 0)),
      see (go 0 (some 0) ++ go 0 (some 1) ++ go 0 (some 0)),
      see (go 0 (some 0) ++ [.attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass])] =
    [some ([8000, 3300], [["召唤兽 普尔加托里奥"], ["冰", "岩石巨兵", "埴轮"]]), some ([5900, 3100], [["召唤兽 普尔加托里奥"], ["岩石巨兵",
      "埴轮"]]), some ([4800, 2900], [["召唤兽 普尔加托里奥"], ["埴轮"]]), some ([2400, 2700], [["召唤兽 普尔加托里奥"], []]),
      some ([5900, 0], [[], ["岩石巨兵", "埴轮"]])] := by decide +kernel

/-! ## 残局 622：究极恐兽

自己场上有究极恐兽（攻 3000，可以向对方怪兽全部各作 1 次攻击；它能攻击的时候，「究极恐兽」以外的怪兽不能攻击）和
巨斧袭击者（攻 1700），手卡有双生精灵（攻 1900）和地割；对手场上有青眼白龙（攻 3000）、冰（攻 800）和守备表示的孤寂（守 1000），基本分 5800。

究极恐兽先攻击完：冰（2200）、孤寂，最后和青眼白龙同归于尽。它不在场上了，对手场上也没有怪兽了，另外两只直接攻击。
巨斧袭击者先攻击是不行的。 -/

def puzzle622 (lp : Nat) : State :=
  State.setup { monsters := [ultimateTyranno.toMonster, axeRaider.toMonster], hand := [geminiElf, fissure] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, hyo.toMonster, solitude.toMonster .defense] }

theorem puzzle622_line :
    (puzzle622 5800).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 1), .pass,
      .pass, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle622_wins : (puzzle622 5800).Wins := by win_search

theorem puzzle622_lp5801 : ¬ (puzzle622 5801).Wins := by no_win_search

/-- **究极恐兽能攻击的时候，「究极恐兽」以外的怪兽不能攻击**：它把对方的怪兽都攻击过以后别的怪兽才能攻击；有 2 只究极恐兽的话两只都要攻击完。
守备表示、里侧表示的究极恐兽不能攻击，不妨碍别的怪兽 -/
theorem puzzle622_rules :
    let s := fun (a b : Monster) (o : List SetCard) => State.setup
      { monsters := [a, b, axeRaider.toMonster] }
      { monsters := [hyo.toMonster, giantSoldierOfStone.toMonster .defense], spellTraps := o };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let t := ultimateTyranno.toMonster;
    let a := s t geminiElf.toMonster [];
    [see a (go 0 (some 0) ++ go 0 (some 0) ++ go 1 none ++ go 2 none),
      see a (go 2 (some 0)),
      see a (go 0 (some 0) ++ go 2 (some 0)),
      see (s t t []) (go 1 (some 0) ++ go 0 (some 0) ++ go 2 none),
      see (s t t []) (go 1 (some 0) ++ go 2 (some 0)),
      see (s (ultimateTyranno.toMonster .defense) geminiElf.toMonster []) (go 2 (some 0)),
      see (s (ultimateTyranno.toMonster .faceDown) geminiElf.toMonster []) (go 2 (some 0))] =
    [some ([8000, 2200], [["究极恐兽", "双生精灵", "巨斧袭击者"], []]), none, none, some ([8000, 4100], [["究极恐兽", "究极恐兽",
      "巨斧袭击者"], []]), none, some ([8000, 7100], [["究极恐兽", "双生精灵", "巨斧袭击者"], ["岩石巨兵"]]), some ([8000, 7100],
      [["究极恐兽", "双生精灵", "巨斧袭击者"], ["岩石巨兵"]])] := by decide +kernel

/-- **星光体障壁把攻击变成直接攻击**：究极恐兽的第 1 次攻击可以，之后它不能再向怪兽攻击，别的怪兽就能攻击了。第 2 次攻击它已经不能直接攻击，
所以要重新选择攻击对象：可以选还没有攻击过的怪兽（原来的那只也可以），也可以不攻击，那样就算直接攻击过了 -/
theorem puzzle622_barrier_rules :
    let s := State.setup { monsters := [ultimateTyranno.toMonster, axeRaider.toMonster] }
      { monsters := [hyo.toMonster, haniwa.toMonster, mysticalElf.toMonster .defense],
        spellTraps := [faceUp astralBarrier] };
    let see := fun l => (s.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass, .pass];
    let turn := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .trigger 0 none, .pass, .pass];
    [see (turn 0 (some 0) ++ [.pass, .pass]),
      see (turn 0 (some 0) ++ [.pass, .pass] ++ go 1 (some 0)),
      see (turn 0 (some 0) ++ [.pass, .pass, .attack 0 (some 0)]),
      see (go 0 (some 0) ++ turn 0 (some 0) ++ [.attack 0 (some 0), .pass, .pass, .pass, .pass]),
      see (go 0 (some 0) ++ turn 0 (some 0) ++ [.attack 0 (some 1), .pass, .pass, .pass, .pass]),
      see (go 0 (some 0) ++ turn 0 (some 0) ++ [.pass, .attack 0 (some 0)]),
      see (go 0 (some 0) ++ turn 0 (some 0) ++ [.pass] ++ go 1 (some 0))] =
    [some ([8000, 5000], [["究极恐兽", "巨斧袭击者"], ["冰", "埴轮", "圣精灵"]]), some ([8000, 4100], [["究极恐兽", "巨斧袭击者"],
      ["埴轮", "圣精灵"]]), none, some ([8000, 3300], [["究极恐兽", "巨斧袭击者"], ["圣精灵"]]), some ([8000, 5800], [["究极恐兽",
      "巨斧袭击者"], ["埴轮"]]), none, some ([8000, 4600], [["究极恐兽", "巨斧袭击者"], ["圣精灵"]])] := by decide +kernel

/-! ## 残局 623：熔岩双杀手

自己场上有熔岩炎树海的妖女（炎属性，2 星调整）和死神回力镖（炎属性，3 星），墓地有熔岩炮手和熔岩风神翼龙，手卡有双生精灵（攻 1900），
额外卡组有熔岩双杀手（攻 2400；自己墓地的「熔岩」怪兽有 2 只以上的话向守备表示怪兽攻击之后只再 1 次可以继续攻击，3 只以上的话有贯穿伤害）；
对手场上有守备表示的冰（守 1200）和岩石巨兵（守 2000），基本分 4700。

作为素材的熔岩炎树海的妖女去了墓地，「熔岩」怪兽正好 3 只，它的效果再让熔岩双杀手的攻击力上升 600。
熔岩双杀手连着攻击两只守备表示怪兽（1800、1000），双生精灵直接攻击。 -/

def puzzle623 (lp : Nat) : State :=
  State.setup { monsters := [lavalForestSprite.toMonster, dokuroyaiba.toMonster], grave := [lavalCannon, lavalCoatl],
                hand := [geminiElf], extra := [lavalDualSlasher] }
    { lp, monsters := [hyo.toMonster .defense, giantSoldierOfStone.toMonster .defense] }

theorem puzzle623_line :
    (puzzle623 4700).isLethal [.summon 0 [], .pass, .pass, .extraSummon 0 [0, 1] false, .trigger 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle623_wins : (puzzle623 4700).Wins := by win_search

theorem puzzle623_lp4701 : ¬ (puzzle623 4701).Wins := by no_win_search

/-- **双剑破坏者**：向守备表示怪兽（里侧守备表示也是）攻击之后只再 1 次可以继续攻击，没有破坏那只怪兽也可以，还可以攻击同一只；没有第 3 次。
向攻击表示怪兽攻击的话没有；中间别的怪兽攻击过的话也没有了。巨斧袭击者没有这个效果 -/
theorem puzzle623_rules :
    let s := fun (ms : List Monster) => State.setup
      { monsters := [twinSwordMarauder.toMonster, axeRaider.toMonster] } { monsters := ms };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let a := s [hyo.toMonster .defense, haniwa.toMonster .faceDown, solitude.toMonster];
    let b := s [giantSoldierOfStone.toMonster .defense];
    [see a (go 0 (some 0) ++ go 0 (some 1)),
      see a (go 0 (some 0) ++ go 0 (some 0) ++ go 0 (some 0)),
      see a (go 0 (some 1) ++ go 0 (some 0)),
      see a (go 0 (some 2) ++ go 0 (some 0)),
      see a (go 0 (some 0) ++ go 1 (some 1) ++ go 0 (some 0)),
      see b (go 0 (some 0) ++ go 0 (some 0)),
      see (s [hyo.toMonster .defense]) (go 0 (some 0) ++ go 0 none ++ go 1 none),
      see (s [hyo.toMonster .defense]) (go 1 (some 0) ++ go 1 none)] =
    [some ([8000, 7050], [["双剑破坏者", "巨斧袭击者"], ["埴轮"]]), none, some ([8000, 6500], [["双剑破坏者", "巨斧袭击者"], ["孤寂"]]),
      none, none, some ([7200, 8000], [["双剑破坏者", "巨斧袭击者"], ["岩石巨兵"]]), some ([8000, 4300], [["双剑破坏者", "巨斧袭击者"],
      []]), none] := by decide +kernel

/-- **熔岩双杀手**：自己墓地的「熔岩」怪兽有 2 只以上才能继续攻击（别的怪兽不算），3 只以上才有贯穿伤害 -/
theorem puzzle623_laval_rules :
    let s := fun (g : List Card) => State.setup
      { monsters := [lavalDualSlasher.toMonster], grave := g }
      { monsters := [hyo.toMonster .defense, haniwa.toMonster .defense] };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    [see (s [lavalCannon, axeRaider, axeRaider]) (go 0 (some 0)),
      see (s [lavalCannon, axeRaider, axeRaider]) (go 0 (some 0) ++ go 0 (some 0)),
      see (s [lavalCannon, lavalCannon]) (go 0 (some 0) ++ go 0 (some 0)),
      see (s [lavalCannon, lavalCannon, lavalBurner]) (go 0 (some 0) ++ go 0 (some 0))] =
    [some ([8000, 8000], [["熔岩双杀手"], ["埴轮"]]), none, some ([8000, 8000], [["熔岩双杀手"], []]), some ([8000, 4900],
      [["熔岩双杀手"], []])] := by decide +kernel

/-! ## 残局 624：混沌战士 -开辟的使者-

自己场上有核成双刀手（攻 2000，战斗破坏对方怪兽的场合只再 1 次可以继续攻击），墓地有圣精灵（光属性）和小精怪（暗属性），
手卡有混沌战士 -开辟的使者-（攻 3000，把墓地的光·暗属性怪兽各 1 只除外特殊召唤；战斗破坏对方怪兽时只再 1 次可以继续攻击）和双生精灵；
对手场上有双生精灵（攻 1900）和恶魔召唤（攻 2500），基本分 5500。

核成双刀手破坏双生精灵（100），混沌战士破坏恶魔召唤（500）：后者继续攻击就是直接攻击（3000），加上手卡召唤的双生精灵（1900）正好。
除外恶魔召唤的话混沌战士这回合不能攻击。 -/

def puzzle624 (lp : Nat) : State :=
  State.setup { monsters := [koakiMeiruBergzak.toMonster], grave := [mysticalElf, feralImp],
                hand := [blackLusterSoldierEnvoyOfTheBeginning, geminiElf] }
    { lp, monsters := [geminiElf.toMonster, summonedSkull.toMonster] }

theorem puzzle624_line :
    (puzzle624 5500).isLethal [.summon 1 [], .pass, .pass, .proc 0 false [0, 1], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .pass, .pass, .pass, .attack 2 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle624_wins : (puzzle624 5500).Wins := by win_search

theorem puzzle624_lp5501 : ¬ (puzzle624 5501).Wins := by no_win_search

/-- **战斗破坏对方怪兽的场合，只再 1 次可以继续攻击**（核成双刀手）：破坏了怪兽才能发动，第 2 次攻击破坏了怪兽也不能再发动，不发动的话不能继续攻击。
处理以后别的怪兽先攻击的话就没有了。没有破坏怪兽、和对方的怪兽同归于尽的话不能发动。对方场上没有怪兽了的话可以直接攻击 -/
theorem puzzle624_rules :
    let s := fun (x : SetCard) (ms : List Monster) => State.setup
      { monsters := [koakiMeiruBergzak.toMonster, axeRaider.toMonster] } { monsters := ms, spellTraps := [x] };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let again := [Action.trigger 0 none, .pass, .pass];
    let a := s mysticalSpaceTyphoon.toSet [hyo.toMonster, geminiElf.toMonster, haniwa.toMonster .defense];
    [see a (go 0 (some 0) ++ again ++ go 0 (some 0) ++ go 1 (some 0)),
      see a (go 0 (some 0) ++ again ++ go 0 (some 0) ++ [.trigger 0 none]),
      see a (go 0 (some 0) ++ [.pass, .pass, .pass] ++ go 0 (some 0)),
      see a (go 0 (some 0) ++ [.pass, .pass, .pass] ++ go 1 (some 1)),
      see a (go 0 (some 0) ++ again ++ go 1 (some 1)),
      see a (go 0 (some 0) ++ again ++ go 1 (some 1) ++ go 0 (some 0)),
      see (s mysticalSpaceTyphoon.toSet [mysticalElf.toMonster .defense]) (go 0 (some 0) ++ go 0 (some 0)),
      see (s mysticalSpaceTyphoon.toSet [alexandriteDragon.toMonster, hyo.toMonster])
        (go 0 (some 0) ++ [.trigger 0 none]),
      see (s mysticalSpaceTyphoon.toSet [hyo.toMonster]) (go 0 (some 0) ++ again ++ go 0 none)] =
    [some ([8000, 6700], [["核成双刀手", "巨斧袭击者"], []]), none, none, some ([8000, 6800], [["核成双刀手", "巨斧袭击者"],
      ["双生精灵"]]), some ([8000, 6800], [["核成双刀手", "巨斧袭击者"], ["双生精灵"]]), none, none, none, some ([8000, 4800],
      [["核成双刀手", "巨斧袭击者"], []])] := by decide +kernel

/-- **混沌战士 -开辟的使者-**：除外墓地的光属性和暗属性怪兽各 1 只特殊召唤，不能通常召唤。1 回合 1 次，除外场上 1 只怪兽（里侧表示的也可以），
那个回合不能攻击；攻击过的回合不能发动。结果的第二个部分是自己的怪兽、对方的怪兽、双方除外的卡 -/
theorem puzzle624_envoy_rules :
    let s := fun (g : List Card) => State.setup
      { hand := [blackLusterSoldierEnvoyOfTheBeginning], grave := g, monsters := [axeRaider.toMonster] }
      { monsters := [hyo.toMonster, summonedSkull.toMonster .faceDown], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (x : State) l => (x.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.name), t.opp.monsters.map (·.name), t.me.banished.map (·.name),
        t.opp.banished.map (·.name)]);
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let a := s [mysticalElf, feralImp];
    let up := [Action.proc 0 false [0, 1], .pass, .pass];
    [see a up, see (s [mysticalElf, geminiElf]) up, see a [.summon 0 [0]],
      see a (up ++ [.ignite 1 [] (some (.monster .opp 1)), .pass, .pass]),
      see a (up ++ [.ignite 1 [] (some (.monster .opp 0)), .pass, .pass, .ignite 1 [] (some (.monster .opp 0))]),
      see a (up ++ [.ignite 1 [] (some (.monster .opp 1)), .pass, .pass, .toBattle, .pass, .pass] ++ go 1 (some 0)),
      see a (up ++ [.toBattle, .pass, .pass] ++ go 1 (some 0) ++ [.trigger 0 none, .pass, .pass] ++ go 1 (some 0)),
      see a (up ++ [.toBattle, .pass, .pass] ++ go 1 (some 0) ++ [.trigger 0 none, .pass, .pass, .toMain2]),
      see a (up ++ [.toBattle, .pass, .pass] ++ go 1 (some 0) ++ [.trigger 0 none, .pass, .pass, .toMain2,
        .ignite 1 [] (some (.monster .opp 0))])] =
    [some ([8000, 8000], [["巨斧袭击者", "混沌战士 -开辟的使者-"], ["冰", "恶魔召唤"], ["圣精灵", "小精怪"], []]), none, none,
      some ([8000, 8000], [["巨斧袭击者", "混沌战士 -开辟的使者-"], ["冰"], ["圣精灵", "小精怪"], ["恶魔召唤"]]), none, none,
      some ([8000, 5800], [["巨斧袭击者", "混沌战士 -开辟的使者-"], [], ["圣精灵", "小精怪"], []]), some ([8000, 5800], [["巨斧袭击者",
      "混沌战士 -开辟的使者-"], ["恶魔召唤"], ["圣精灵", "小精怪"], []]), none] := by decide +kernel

/-! ## 残局 625：元素龙

自己场上有元素龙（攻 1500；场上有炎属性怪兽的话攻击力上升 500，有风属性怪兽的话战斗破坏对方怪兽时只再 1 次可以继续攻击），
手卡有暗黑蝙蝠（风属性，攻 1000）、死神回力镖（炎属性，攻 1000）和突进；对手场上有机械猎鹰（风属性，攻 1400）和双生精灵（攻 1900），基本分 3100。

风属性的怪兽对手场上就有，所以召唤炎属性的死神回力镖。要先破坏双生精灵：先破坏机械猎鹰的话，场上没有风属性怪兽了，不能继续攻击。 -/

def puzzle625 (lp : Nat) : State :=
  State.setup { monsters := [elementDragon.toMonster], hand := [darkBat, dokuroyaiba, rushRecklessly] }
    { lp, monsters := [cyberFalcon.toMonster, geminiElf.toMonster] }

theorem puzzle625_line :
    (puzzle625 3100).isLethal [.activate 2 (some (.monster .mine 0)), .pass, .pass, .summon 1 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle625_wins : (puzzle625 3100).Wins := by win_search

theorem puzzle625_lp3101 : ¬ (puzzle625 3101).Wins := by no_win_search

/-- **元素龙**：场上（双方都算）有炎属性怪兽的话攻击力上升 500；有风属性怪兽的话战斗破坏对方怪兽时可以继续攻击。
破坏的就是场上唯一的风属性怪兽的话不能发动；里侧表示的怪兽不算。结果是（[对方的基本分，自己怪兽的攻击力]，双方的怪兽） -/
theorem puzzle625_rules :
    let s := fun (b : Card) (ms : List Monster) => State.setup
      { monsters := [elementDragon.toMonster, b.toMonster] } { monsters := ms };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.opp.lp, (t.atksOf .mine).headD 0], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let again := [Action.trigger 0 none, .pass, .pass];
    [see (s darkBat [hyo.toMonster, flamvellGuard.toMonster]) (go 0 (some 1) ++ again ++ go 0 (some 0)),
      see (s axeRaider [hyo.toMonster, darkBat.toMonster]) (go 0 (some 0) ++ again ++ go 0 (some 0)),
      see (s axeRaider [hyo.toMonster, darkBat.toMonster]) (go 0 (some 1)),
      see (s axeRaider [hyo.toMonster, darkBat.toMonster]) (go 0 (some 1) ++ go 0 (some 0)),
      see (s axeRaider [hyo.toMonster, darkBat.toMonster]) (go 0 (some 1) ++ [.trigger 0 none]),
      see (s dokuroyaiba [hyo.toMonster, haniwa.toMonster]) (go 0 (some 0)),
      see (s dokuroyaiba [hyo.toMonster, haniwa.toMonster]) (go 0 (some 0) ++ go 0 (some 0)),
      see (s dokuroyaiba [hyo.toMonster, darkBat.toMonster .faceDown]) (go 0 (some 0) ++ [.trigger 0 none])] =
    [some ([5400, 1500], [["元素龙", "暗黑蝙蝠"], []]), some ([6800, 1500], [["元素龙", "巨斧袭击者"], []]), some ([7500,
      1500], [["元素龙", "巨斧袭击者"], ["冰"]]), none, none, some ([6800, 2000], [["元素龙", "死神回力镖"], ["埴轮"]]), none,
      none] := by decide +kernel

end YuGiOh.Puzzles
