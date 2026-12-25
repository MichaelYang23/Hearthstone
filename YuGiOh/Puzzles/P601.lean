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

end YuGiOh.Puzzles
