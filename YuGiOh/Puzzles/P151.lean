import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 151～175

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 151：浮上和食恶餐刀鬼

手卡是食恶餐刀鬼（2 星，600 攻。召唤成功时，可以以自己墓地「食恶餐刀鬼」以外的 1 只「食恶」怪兽为对象，特殊召唤）
和浮上（通常魔法：以自己墓地 1 只 3 星以下的鱼族·海龙族·水族怪兽为对象，守备表示特殊召唤），墓地里有另一只食恶餐刀鬼和
海皇的长枪兵（2 星海龙族，1400 攻），额外卡组是 LAN喙嘴龙（连接 2，1200 攻。怪兽 2 只）。双方场上都没有卡。

通常召唤食恶餐刀鬼（效果选不了另一只食恶餐刀鬼，不能发动），浮上守备表示特殊召唤海皇的长枪兵；两只连接召唤 LAN喙嘴龙，
直接攻击：1200。长枪兵是守备表示，不能攻击：不连接召唤的话只有 600。 -/

def puzzle151 (lp : Nat) : State :=
  State.setup { hand := [malicevorousKnife, surface], grave := [malicevorousKnife, atlanteanPikeman],
                extra := [lANphorhynchus] } { lp }

/-- 通常召唤食恶餐刀鬼，效果不发动（双方再各让过一次）；浮上以墓地的第 1 张（海皇的长枪兵）为对象；
连接召唤 LAN喙嘴龙（放在左边的额外怪兽区），直接攻击 -/
theorem puzzle151_line :
    (puzzle151 1200).isLethal [.summon 0 [], .pass, .pass, .pass, .activate 0 (some (.grave .mine 1)), .pass, .pass,
      .extraSummon 0 [0, 1] false (.emz false), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle151_wins : (puzzle151 1200).Wins := by win_search

theorem puzzle151_lp1201 : ¬ (puzzle151 1201).Wins := by no_win_search

/-- 食恶餐刀鬼的效果选不了另一只食恶餐刀鬼（「……以外」），也选不了不是「食恶」的长枪兵；浮上守备表示特殊召唤，
选不了不是鱼族·海龙族·水族的食恶餐刀鬼。极星灵 暗精灵（5 星，解放 1 只上级召唤）的效果把墓地的「极星」怪兽加入手卡，
选不了不是「极星」的怪兽；天轮之葬送士的效果把墓地的光属性 1 星怪兽攻击表示特殊召唤，选不了地属性的格斗战士 阿提米特 -/
theorem puzzle151_rules :
    ((puzzle151 8000).run [.summon 0 []]).map
      (fun s => (s.pending.map Pend.name, (s.step (.trigger 0 (some (.grave .mine 0)))).isSome,
        (s.step (.trigger 0 (some (.grave .mine 1)))).isSome)) = some (["食恶餐刀鬼"], false, false) ∧
    ((puzzle151 8000).run [.summon 0 [], .pass, .pass, .pass, .activate 0 (some (.grave .mine 1)), .pass,
      .pass]).map (fun s => s.me.monsters.map fun m => (m.name, m.pos)) =
      some [("食恶餐刀鬼", .attack), ("海皇的长枪兵", .defense)] ∧
    (puzzle151 8000).run [.activate 1 (some (.grave .mine 0))] = none ∧
    ((State.setup { hand := [svartalfOfTheNordicAlfar], monsters := [battleWarrior.toMonster],
                    grave := [svartalfOfTheNordicAlfar] } {}).run [.summon 0 [0], .trigger 0 (some (.grave .mine 0)),
      .pass, .pass]).map (fun s => (s.me.hand.map Card.name, s.me.grave.map Card.name)) =
      some (["极星灵 暗精灵"], ["格斗战士 阿提米特"]) ∧
    (State.setup { hand := [svartalfOfTheNordicAlfar], monsters := [battleWarrior.toMonster],
                   grave := [svartalfOfTheNordicAlfar] } {}).run [.summon 0 [0], .trigger 0 (some (.grave .mine 1))] =
      none ∧
    ((State.setup { hand := [guidingLight], grave := [keyMace, battleWarrior] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map (fun s => s.me.monsters.map fun m => (m.name, m.pos)) =
      some [("天轮之葬送士", .attack), ("心钥妖精", .attack)] ∧
    (State.setup { hand := [guidingLight], grave := [keyMace, battleWarrior] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 1))] = none := by decide

/-! # 第四十六部分：效果无效

「特殊召唤，但是效果无效化」（`TrigEffect.reborn f dfn true`、`SummonFrom.negate`）和「以场上 1 只表侧表示怪兽为对象，
攻击力上升 400，效果无效」（`Effect.pump { negate := true }`）。和 ygopro 一样（`EFFECT_DISABLE`、`EFFECT_DISABLE_EFFECT`）：

* 效果无效的怪兽没有持续效果：贯穿、直接攻击、不会被战斗破坏这些都没有了；等级、攻击力和守备力不变；
* 起动效果、诱发效果照样能发动，代价照付，但是什么都不做：解放自己作为代价、处理时已经不在场上了也一样
  （ygopro 在支付代价之前给这一环 `EFFECT_DISABLE_CHAIN`）；
* 「效果无效化」的特殊召唤（特殊召唤的同时效果无效）：特殊召唤成功时的诱发效果照样诱发（必发效果照样发动），处理时什么都不做；
* 已经在连锁上的效果，发动的怪兽在处理时效果无效了的话，这个效果也无效（禁忌的圣杯的 `Duel.NegateRelatedChain`）；
* 怪兽离开场上（送去墓地、回到手卡）以后，效果无效就没有了：再特殊召唤的话效果是有的。

收录的卡：废品同调士、黑色炸弹球、锁猫、怒气冲冲的队长、起重鹤、同调士探索者（以墓地的怪兽为对象）；黑羽-苍炎之修罗
（从卡组）；缔结契约的龙之战士（从手卡或卡组）；禁忌的圣杯（速攻魔法）。 -/

/-! ## 残局 152：黑色炸弹球和废铁死亡恶魔

手卡是黑色炸弹球（3 星暗属性机械族调整，100 攻。召唤成功时，可以以自己墓地 1 只 4 星暗属性机械族怪兽为对象，
效果无效守备表示特殊召唤），墓地里有加农炮兵（4 星暗属性机械族，1400 攻。解放 1 只怪兽，给与对方 500 伤害）和
黑羽-黑枪之布拉斯特（4 星暗属性鸟兽族），额外卡组是废铁死亡恶魔（7 星同调，2700 攻。调整＋调整以外的怪兽 1 只以上）。
双方场上都没有卡。

通常召唤黑色炸弹球，效果特殊召唤加农炮兵；两只同调召唤废铁死亡恶魔，直接攻击：2700。
加农炮兵的效果无效：可以解放怪兽发动效果，但是不给与伤害（解放自己也一样）；守备表示，也不能攻击。 -/

def puzzle152 (lp : Nat) : State :=
  State.setup { hand := [blackSalvo], grave := [cannonSoldier, blackwingBoraTheSpear], extra := [scrapArchfiend] }
    { lp }

/-- 通常召唤黑色炸弹球，效果以墓地的第 0 张（加农炮兵）为对象；同调召唤废铁死亡恶魔，直接攻击 -/
theorem puzzle152_line :
    (puzzle152 2700).isLethal [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .extraSummon 0 [0, 1] false, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle152_wins : (puzzle152 2700).Wins := by win_search

theorem puzzle152_lp2701 : ¬ (puzzle152 2701).Wins := by no_win_search

/-- 加农炮兵守备表示特殊召唤，效果无效：解放黑色炸弹球或者自己发动效果都不给与伤害；
不能改变表示形式；黑色炸弹球选不了鸟兽族的布拉斯特；同调素材送去墓地的加农炮兵是原来的卡。
废品同调士效果无效守备表示特殊召唤的虹蜥（特殊召唤成功时抽 1 张，必发）照样诱发、发动，但是不抽卡，
死者苏生的话抽 1 张；废品同调士选不了 4 星的加农炮兵；死者苏生特殊召唤的加农炮兵发动效果给与 500 伤害 -/
theorem puzzle152_rules :
    ((puzzle152 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, m.pos, m.base.isSome), s.pending.map Pend.name)) =
      some ([("黑色炸弹球", .attack, false), ("加农炮兵", .defense, true)], []) ∧
    ((puzzle152 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .ignite 1 [0] none, .pass,
      .pass]).map (fun s => (s.opp.lp, s.me.monsters.map Monster.name)) = some (8000, ["加农炮兵"]) ∧
    ((puzzle152 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .ignite 1 [1] none, .pass,
      .pass]).map (fun s => (s.opp.lp, s.me.monsters.map Monster.name)) = some (8000, ["黑色炸弹球"]) ∧
    (puzzle152 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .changePosition 1] =
      none ∧
    (puzzle152 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 1))] = none ∧
    ((puzzle152 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .extraSummon 0 [0, 1] false, .pass, .pass]).map (fun s => s.me.grave.map fun c => (c.name,
        c.kind == cannonSoldier.kind)) =
      some [("黑羽-黑枪之布拉斯特", false), ("黑色炸弹球", false), ("加农炮兵", true)] ∧
    ((State.setup { hand := [junkSynchron], grave := [ipiria, cannonSoldier], deck := [blackwingBoraTheSpear] }
      {}).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, m.pos), s.pending.map Pend.name)) =
      some ([("废品同调士", .attack), ("虹蜥", .defense)], ["虹蜥"]) ∧
    ((State.setup { hand := [junkSynchron], grave := [ipiria, cannonSoldier], deck := [blackwingBoraTheSpear] }
      {}).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.length, s.me.deck.length)) = some (0, 1) ∧
    ((State.setup { hand := [monsterReborn], grave := [ipiria], deck := [blackwingBoraTheSpear] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => s.me.hand.map Card.name) = some ["黑羽-黑枪之布拉斯特"] ∧
    (State.setup { hand := [junkSynchron], grave := [ipiria, cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 1))] = none ∧
    ((State.setup { hand := [monsterReborn], grave := [cannonSoldier], monsters := [ipiria.toMonster] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .ignite 1 [0] none, .pass, .pass]).map
      (fun s => s.opp.lp) = some 7500 := by decide

/-! ## 残局 153：禁忌的圣杯和冰结界的修验者

手卡是禁忌的圣杯（速攻魔法：以场上 1 只表侧表示怪兽为对象，直到回合结束时攻击力上升 400，效果无效），自己场上是
绿宝石龙（2400 攻）和紫翠玉龙（2000 攻），对方场上是冰结界的修验者（1500 攻。不会被攻击力 1900 以上的怪兽战斗破坏）。

禁忌的圣杯以修验者为对象：修验者攻击力 1900，效果无效；紫翠玉龙攻击修验者（100），绿宝石龙直接攻击（2400）：2500。
不用禁忌的圣杯的话修验者不会被战斗破坏：只有 900＋500＝1400。 -/

def puzzle153 (lp : Nat) : State :=
  State.setup { hand := [forbiddenChalice], monsters := [lusterDragon2.toMonster, alexandriteDragon.toMonster] }
    { lp, monsters := [pilgrimOfTheIceBarrier.toMonster] }

/-- 禁忌的圣杯以对方的第 0 只怪兽（修验者）为对象；紫翠玉龙攻击修验者，绿宝石龙直接攻击 -/
theorem puzzle153_line :
    (puzzle153 2500).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle153_wins : (puzzle153 2500).Wins := by win_search

theorem puzzle153_lp2501 : ¬ (puzzle153 2501).Wins := by no_win_search

/-- 不用禁忌的圣杯的话修验者不会被战斗破坏；禁忌的圣杯处理后修验者攻击力 1900，效果无效，不会被战斗破坏的效果没有了；
加农炮兵的效果发动以后连锁禁忌的圣杯：加农炮兵的效果无效，不给与伤害 -/
theorem puzzle153_rules :
    ((puzzle153 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.opp.monsters.map Monster.name, s.opp.lp)) = some (["冰结界的修验者"], 7100) ∧
    ((puzzle153 8000).run [.activate 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => s.opp.monsters.map fun m => (m.atk, m.base.isSome, m.spec.battleProof.isSome)) =
      some [(1900, true, false)] ∧
    ((State.setup { hand := [forbiddenChalice], monsters := [cannonSoldier.toMonster, alexandriteDragon.toMonster] }
      {}).run [.ignite 0 [1] none, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.monsters.map fun m => (m.base.isSome, m.atk))) = some (8000, [(true, 1800)]) ∧
    ((State.setup { hand := [forbiddenChalice], monsters := [cannonSoldier.toMonster, alexandriteDragon.toMonster] }
      {}).run [.ignite 0 [1] none, .pass, .pass]).map (fun s => s.opp.lp) = some 7500 := by decide

/-! ## 残局 154：缔结契约的龙之战士和长枪鳞虫

手卡是战线复归，卡组里有长枪鳞虫（4 星龙族，1800 攻。贯穿），自己场上是缔结契约的龙之战士（4 星龙族，1500 攻。
1 回合 1 次，丢弃 1 张手卡，从手卡·卡组把「缔结契约的龙之战士」以外的 1 只 4 星以下的龙族怪兽效果无效特殊召唤）和
另一只长枪鳞虫，对方场上是两只守备表示的格斗战士 阿提米特（守备 1000）。

龙之战士丢弃战线复归，从卡组特殊召唤长枪鳞虫（效果无效，没有贯穿）；有贯穿的长枪鳞虫攻击阿提米特（800），
龙之战士攻击另一只阿提米特，效果无效的长枪鳞虫直接攻击（1800）：2600。
两只长枪鳞虫都有贯穿的话可以 800＋800＋1500＝3100：效果无效的长枪鳞虫攻击守备表示的阿提米特不贯穿。 -/

def puzzle154 (lp : Nat) : State :=
  State.setup
    { hand := [backToTheFront], deck := [lancerLindwurm],
      monsters := [dragonicWarrior.toMonster, lancerLindwurm.toMonster] }
    { lp, monsters := [battleWarrior.toMonster .defense, battleWarrior.toMonster .defense] }

/-- 龙之战士丢弃手卡的第 0 张（战线复归），特殊召唤卡组的第 0 张（长枪鳞虫，攻击表示）；
有贯穿的长枪鳞虫和龙之战士攻击阿提米特，效果无效的长枪鳞虫直接攻击 -/
theorem puzzle154_line :
    (puzzle154 2600).isLethal [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false)), .toBattle, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle154_wins : (puzzle154 2600).Wins := by win_search

theorem puzzle154_lp2601 : ¬ (puzzle154 2601).Wins := by no_win_search

/-- 卡组特殊召唤的长枪鳞虫效果无效，没有贯穿；龙之战士的效果 1 回合只能使用 1 次，选不了「缔结契约的龙之战士」，
卡组里只有「缔结契约的龙之战士」的话不能发动；可以守备表示特殊召唤，也可以从手卡特殊召唤 -/
theorem puzzle154_rules :
    ((puzzle154 8000).run [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.monsters.map fun m => (m.base.isSome, m.spec.piercing), s.me.grave.map Card.name)) =
      some ([(false, false), (false, true), (true, false)], ["战线复归"]) ∧
    (State.setup
      { hand := [lancerLindwurm, backToTheFront], deck := [dragonicWarrior, lancerLindwurm],
        monsters := [dragonicWarrior.toMonster] } {}).run
      [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false))] = none ∧
    (State.setup
      { hand := [lancerLindwurm, backToTheFront], deck := [dragonicWarrior, lancerLindwurm],
        monsters := [dragonicWarrior.toMonster] } {}).run
      [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 1 false)), .ignite 0 [0] none] = none ∧
    (State.setup { hand := [backToTheFront], deck := [dragonicWarrior], monsters := [dragonicWarrior.toMonster] }
      {}).run [.ignite 0 [0] none] = none ∧
    ((State.setup { hand := [backToTheFront], deck := [lancerLindwurm], monsters := [dragonicWarrior.toMonster] }
      {}).run [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 true))]).map
      (fun s => s.me.monsters.map fun m => (m.pos, m.base.isSome)) = some [(.attack, false), (.defense, true)] ∧
    ((State.setup { hand := [backToTheFront, lancerLindwurm], monsters := [dragonicWarrior.toMonster] }
      {}).run [.ignite 0 [0] none, .pass, .pass, .choose (some (.hand 0 false))]).map
      (fun s => (s.me.monsters.map fun m => m.base.isSome, s.me.hand.length)) = some ([false, true], 0) := by decide

/-- 同调士探索者效果无效特殊召唤墓地的「同调士」怪兽，选不了加农炮兵；起重鹤效果无效特殊召唤墓地的 3 星怪兽；
锁猫效果无效守备表示特殊召唤墓地的 1 星兽族怪兽，选不了 3 星的阿提米特；怒气冲冲的队长效果无效守备表示特殊召唤的
加农炮兵发动效果不给与伤害（解放队长、解放自己都一样）；黑羽-苍炎之修罗诱发了，但是卡组里只有不能特殊召唤的布利扎德和攻击力 1700 的布拉斯特，不能发动 -/
theorem puzzle154_reborn :
    ((State.setup { hand := [synchronExplorer], grave := [junkSynchron, cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos, m.base.isSome)) =
      some [("同调士探索者", .attack, false), ("废品同调士", .attack, true)] ∧
    (State.setup { hand := [synchronExplorer], grave := [junkSynchron, cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 1))] = none ∧
    ((State.setup { hand := [craneCrane], grave := [kaibaman, cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos, m.base.isSome)) =
      some [("起重鹤", .attack, false), ("正义的同伴 海马侠", .attack, true)] ∧
    (State.setup { hand := [craneCrane], grave := [kaibaman, cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 1))] = none ∧
    ((State.setup { hand := [lockCat], grave := [bunilla, battleWarrior] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos, m.base.isSome)) =
      some [("锁猫", .attack, false), ("小白兔", .defense, true)] ∧
    (State.setup { hand := [lockCat], grave := [bunilla, battleWarrior] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 1))] = none ∧
    ((State.setup { hand := [motivatingCaptain], grave := [cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .ignite 1 [0] none, .pass, .pass]).map (fun s => s.opp.lp) =
      some 8000 ∧
    ((State.setup { hand := [motivatingCaptain], grave := [cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .ignite 1 [1] none, .pass, .pass]).map (fun s => s.opp.lp) =
      some 8000 ∧
    ((State.setup { monsters := [blackwingShuraTheBlueFlame.toMonster],
                    deck := [blackwingBlizzardTheFarNorth, blackwingBoraTheSpear] }
      { monsters := [battleWarrior.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass]).map (fun s => (s.pending.map Pend.name, s.opp.monsters.length)) =
      some (["黑羽-苍炎之修罗"], 0) ∧
    (State.setup { monsters := [blackwingShuraTheBlueFlame.toMonster],
                   deck := [blackwingBlizzardTheFarNorth, blackwingBoraTheSpear] }
      { monsters := [battleWarrior.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .trigger 0 none] = none := by decide

/-! # 第四十七部分：「被丢弃时」的效果

「这张卡被丢弃去墓地时」的诱发效果（`TrigWhen.discarded byEffect byOpp`）。和 ygopro 一样：

* 暗黑界的刺客 卡其（以场上 1 只怪兽为对象破坏）、暗黑界的策士 格林（以场上 1 张魔法·陷阱卡为对象破坏）：
  被**效果**丢弃才诱发（脚本的条件 `bit.band(r,0x4040)==0x4040`，`REASON_EFFECT＋REASON_DISCARD`）：
  天使的施舍、手札抹杀、变形壶；作为代价丢弃（闪电旋涡、缔结契约的龙之战士……）、诡术师的召唤规则丢弃都不诱发；
* 魔轰神兽 凯希（以场上 1 张表侧表示的卡为对象破坏）：只要是丢弃（`bit.band(r,REASON_DISCARD)~=0`）就诱发，
  作为代价丢弃、诡术师的召唤规则丢弃（`REASON_SPSUMMON＋REASON_DISCARD`）也诱发；
* 电蛇（抽 2 张）、伊比（给与对方 1000 伤害）：被**对方**的卡的效果从手卡丢弃才诱发（`rp==1-tp`）：
  对方的变形壶、自己的手札抹杀丢弃对方的电蛇和伊比；
* 「把手卡送去墓地」的代价不是丢弃（脚本只给 `REASON_COST`）：卡片反转者、电脑网挖矿、疾行机人刮刮乐、魔法再生
  （`Card.sendCost`）、命运英雄 扣杀人、冰结界的军师、树熊海獭树熊（`IgnAbility.send`）送去墓地的卡不诱发；
* 都是必发效果，能发动就一定要发动。效果丢弃的卡在效果处理完以后诱发，和同时诱发的别的效果按 SEGOC 的顺序组成连锁
  （回合玩家的先）；作为代价丢弃的卡在发动时诱发，这一环的连锁处理完以后才发动。 -/

/-! ## 残局 155：天使的施舍和暗黑界

手卡是天使的施舍，卡组从上往下是暗黑界的刺客 卡其、暗黑界的策士 格林、豌豆战士（1400 攻），自己场上是
紫翠玉龙（2000 攻）。对方场上是守备表示的神秘精灵（守备 2000）和盖放的神圣防护罩 -反射镜力-
（对方怪兽宣言攻击时，对方场上攻击表示的怪兽全部破坏）。

天使的施舍抽 3 张，丢弃卡其和格林：卡其破坏神秘精灵，格林破坏反射镜力。通常召唤豌豆战士，两只直接攻击：3400。
丢弃豌豆战士的话少了一只攻击的怪兽（卡其、格林只有 300 攻）；只丢弃卡其或者格林的话，不是反射镜力把攻击的怪兽全部破坏，
就是紫翠玉龙打不破神秘精灵。 -/

def puzzle155 (lp : Nat) : State :=
  State.setup
    { hand := [gracefulCharity], deck := [kahkkiGuerillaOfDarkWorld, grenTacticianOfDarkWorld, beanSoldier],
      monsters := [alexandriteDragon.toMonster] }
    { lp, monsters := [mysticalElf.toMonster .defense], spellTraps := [mirrorForce.toSet] }

/-- 天使的施舍丢弃第 0 张（卡其）和第 1 张（格林）：卡其以神秘精灵为对象，格林以反射镜力为对象；
通常召唤豌豆战士，两只直接攻击 -/
theorem puzzle155_line :
    (puzzle155 3400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 1])),
      .trigger 0 (some (.monster .opp 0)), .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass, .summon 0 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle155_wins : (puzzle155 3400).Wins := by win_search

theorem puzzle155_lp3401 : ¬ (puzzle155 3401).Wins := by no_win_search

/-- 卡其、格林必须发动（不能放弃）：卡其只能以怪兽为对象（自己的也行），格林只能以魔法·陷阱卡为对象；
只丢弃卡其的话只有卡其诱发；以自己的紫翠玉龙为对象的话破坏它。作为代价丢弃（闪电旋涡）的卡其不诱发；
自己的天使的施舍丢弃的电蛇、伊比不诱发（要被对方的效果丢弃）。
手札抹杀：自己的卡其诱发，自己的电蛇不诱发，对方的电蛇和伊比诱发（自己的先组成连锁）：
对方抽 1＋2 张，自己受到 1000 伤害 -/
theorem puzzle155_rules :
    ((puzzle155 8000).run [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 1]))]).map
      (fun s => (s.pending.map Pend.name, (s.step .pass).isSome,
        [some (Target.monster .mine 0), some (.monster .opp 0), some (.spellTrap .opp 0), none].map fun t =>
          ((s.step (.trigger 0 t)).isSome, (s.step (.trigger 1 t)).isSome))) =
      some (["暗黑界的刺客 卡其", "暗黑界的策士 格林"], false,
        [(true, false), (true, false), (false, true), (false, false)]) ∧
    ((puzzle155 8000).run [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 2]))]).map
      (fun s => (s.pending.map Pend.name, s.me.hand.map Card.name)) =
      some (["暗黑界的刺客 卡其"], ["暗黑界的策士 格林"]) ∧
    ((puzzle155 8000).run [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 2])),
      .trigger 0 (some (.monster .mine 0)), .pass, .pass]).map (fun s => (s.me.monsters.length, s.me.grave.map Card.name)) =
      some (0, ["暗黑界的刺客 卡其", "豌豆战士", "天使的施舍", "紫翠玉龙"]) ∧
    ((State.setup { hand := [lightningVortex, kahkkiGuerillaOfDarkWorld, grenTacticianOfDarkWorld] }
      { monsters := [alexandriteDragon.toMonster] }).run [.activate 0 none [0], .pass, .pass]).map
      (fun s => (s.pending.map Pend.name, s.me.grave.map Card.name, s.opp.monsters.length)) =
      some ([], ["暗黑界的刺客 卡其", "闪电旋涡"], 0) ∧
    ((State.setup { hand := [gracefulCharity, electricSnake, minar], deck := [beanSoldier, beanSoldier, beanSoldier] }
      {}).run [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 1]))]).map
      (fun s => (s.pending.map Pend.name, s.opp.lp)) = some ([], 8000) ∧
    ((State.setup
      { hand := [cardDestruction, kahkkiGuerillaOfDarkWorld, electricSnake], deck := [beanSoldier, beanSoldier, beanSoldier] }
      { hand := [electricSnake, minar], deck := [beanSoldier, beanSoldier, beanSoldier, beanSoldier],
        monsters := [alexandriteDragon.toMonster] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => s.pending.map fun p => (p.who, p.name)) =
      some [(.mine, "暗黑界的刺客 卡其"), (.opp, "电蛇"), (.opp, "伊比")] ∧
    ((State.setup
      { hand := [cardDestruction, kahkkiGuerillaOfDarkWorld, electricSnake], deck := [beanSoldier, beanSoldier, beanSoldier] }
      { hand := [electricSnake, minar], deck := [beanSoldier, beanSoldier, beanSoldier, beanSoldier],
        monsters := [alexandriteDragon.toMonster] }).run [.activate 0 none, .pass, .pass,
      .trigger 0 (some (.monster .opp 0)), .trigger 0 none, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.hand.length, s.opp.monsters.length, s.chain.length)) = some (7000, 4, 0, 0) := by
  decide

/-! ## 残局 156：诡术师和魔轰神兽 凯希

手卡是诡术师（5 星，2000 攻。丢弃 1 张手卡，从手卡特殊召唤）、魔轰神兽 凯希（800 攻）、暗黑界的刺客 卡其（300 攻），
自己场上没有卡。对方场上是表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击）。

诡术师丢弃凯希特殊召唤：凯希诱发，破坏和平使者。通常召唤卡其，两只直接攻击：2300。
丢弃卡其的话卡其不诱发（不是被效果丢弃），诡术师不能攻击，只有通常召唤的凯希 800。 -/

def puzzle156 (lp : Nat) : State :=
  State.setup { hand := [theTricky, theFabledCatsith, kahkkiGuerillaOfDarkWorld] }
    { lp, spellTraps := [messengerOfPeace.toFaceUp] }

/-- 诡术师丢弃第 0 张（除去诡术师以后的手卡：凯希），凯希以和平使者为对象；通常召唤卡其，两只直接攻击 -/
theorem puzzle156_line :
    (puzzle156 2300).isLethal [.proc 0 false [0], .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass, .summon 0 [],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle156_wins : (puzzle156 2300).Wins := by win_search

theorem puzzle156_lp2301 : ¬ (puzzle156 2301).Wins := by no_win_search

/-- 诡术师丢弃卡其的话不诱发；凯希只能以表侧表示的卡为对象（盖放的反射镜力、里侧表示的神秘精灵不行，
自己的诡术师可以）。作为代价丢弃也诱发：闪电旋涡、缔结契约的龙之战士的连锁处理完以后发动；
「把手卡送去墓地」的卡片反转者、树熊海獭树熊不诱发 -/
theorem puzzle156_rules :
    ((puzzle156 8000).run [.proc 0 false [1]]).map (fun s => s.pending.map Pend.name) = some [] ∧
    ((State.setup { hand := [theTricky, theFabledCatsith] }
      { spellTraps := [mirrorForce.toSet, messengerOfPeace.toFaceUp], monsters := [mysticalElf.toMonster .faceDown] }).run
      [.proc 0 false [0]]).map (fun s =>
        [some (Target.spellTrap .opp 0), some (.spellTrap .opp 1), some (.monster .opp 0), some (.monster .mine 0),
          none].map fun t => (s.step (.trigger 0 t)).isSome) = some [false, true, false, true, false] ∧
    ((State.setup { hand := [lightningVortex, theFabledCatsith] }
      { spellTraps := [messengerOfPeace.toFaceUp], monsters := [alexandriteDragon.toMonster] }).run
      [.activate 0 none [0]]).map (fun s => (s.pending.map Pend.name, s.chain.length)) = some ([], 1) ∧
    ((State.setup { hand := [lightningVortex, theFabledCatsith] }
      { spellTraps := [messengerOfPeace.toFaceUp], monsters := [alexandriteDragon.toMonster] }).run
      [.activate 0 none [0], .pass, .pass, .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.spellTraps.length, s.opp.monsters.length, s.me.grave.map Card.name)) =
      some (0, 0, ["魔轰神兽 凯希", "闪电旋涡"]) ∧
    ((State.setup { hand := [theFabledCatsith], deck := [lancerLindwurm], monsters := [dragonicWarrior.toMonster] }
      { spellTraps := [messengerOfPeace.toFaceUp] }).run
      [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false))]).map (fun s => s.pending.map Pend.name) =
      some ["魔轰神兽 凯希"] ∧
    ((State.setup { hand := [cardRotator, theFabledCatsith] }
      { spellTraps := [messengerOfPeace.toFaceUp], monsters := [alexandriteDragon.toMonster] }).run
      [.activate 0 none [0], .pass, .pass]).map (fun s => (s.pending.map Pend.name, s.me.grave.map Card.name)) =
      some ([], ["魔轰神兽 凯希", "卡片反转者"]) ∧
    ((State.setup { hand := [theFabledCatsith], monsters := [koaloKoala.toMonster] }
      { spellTraps := [messengerOfPeace.toFaceUp], monsters := [alexandriteDragon.toMonster] }).run
      [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass]).map (fun s => (s.pending.map Pend.name, s.opp.monsters.length)) =
      some ([], 0) := by decide +kernel

/-! ## 残局 157：对方的变形壶和伊比

手卡是伊比（3 星，850 攻。被对方的卡的效果从手卡丢弃时，给与对方 1000 伤害）和豌豆战士（4 星，1400 攻），
自己场上是基因狼人（2000 攻），卡组是 5 张蟹龟（仪式怪兽，不能通常召唤）。对方场上是里侧守备表示的变形壶
（守备 600。反转：双方丢弃全部手卡，各抽 5 张），卡组是 5 张蟹龟。

通常召唤豌豆战士，攻击变形壶：变形壶反转，伊比被对方的效果丢弃，给与对方 1000 伤害；基因狼人直接攻击：3000。
通常召唤伊比的话只有基因狼人的 2000；基因狼人攻击变形壶的话只有 1000＋1400。 -/

def puzzle157 (lp : Nat) : State :=
  State.setup
    { hand := [minar, beanSoldier], monsters := [geneWarpedWarwolf.toMonster],
      deck := [crabTurtle, crabTurtle, crabTurtle, crabTurtle, crabTurtle] }
    { lp, monsters := [morphingJar.toMonster .faceDown], deck := [crabTurtle, crabTurtle, crabTurtle, crabTurtle, crabTurtle] }

/-- 通常召唤第 1 张（豌豆战士），攻击变形壶；对方发动变形壶的效果，自己发动伊比的效果；基因狼人直接攻击 -/
theorem puzzle157_line :
    (puzzle157 3000).isLethal [.summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .pass, .pass, .trigger 0 none, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle157_wins : (puzzle157 3000).Wins := by win_search

theorem puzzle157_lp3001 : ¬ (puzzle157 3001).Wins := by no_win_search

/-- 变形壶的效果必须发动；丢弃的豌豆战士没有效果，伊比诱发。电蛇（被对方的卡的效果从手卡丢弃时抽 2 张）也被丢弃的话
两个都诱发：给与对方 1000 伤害，抽 5＋2 张。自己的手札抹杀、自己反转召唤的变形壶丢弃的伊比和电蛇不诱发，
对方手卡里的伊比诱发，给与自己 1000 伤害 -/
theorem puzzle157_rules :
    ((puzzle157 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) =
      some ([(.opp, "变形壶")], false) ∧
    ((puzzle157 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass]).map (fun s => s.pending.map fun p => (p.who, p.name)) = some [(.mine, "伊比")] ∧
    ((State.setup
      { hand := [minar, electricSnake], monsters := [geneWarpedWarwolf.toMonster],
        deck := [crabTurtle, crabTurtle, crabTurtle, crabTurtle, crabTurtle, ookazi, hinotama] }
      { monsters := [morphingJar.toMonster .faceDown], deck := [crabTurtle, crabTurtle, crabTurtle, crabTurtle, crabTurtle] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => s.pending.map fun p => (p.who, p.name)) = some [(.mine, "伊比"), (.mine, "电蛇")] ∧
    ((State.setup
      { hand := [minar, electricSnake], monsters := [geneWarpedWarwolf.toMonster],
        deck := [crabTurtle, crabTurtle, crabTurtle, crabTurtle, crabTurtle, ookazi, hinotama] }
      { monsters := [morphingJar.toMonster .faceDown], deck := [crabTurtle, crabTurtle, crabTurtle, crabTurtle, crabTurtle] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
        .trigger 0 none, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.hand.map Card.name |>.drop 5)) = some (7000, ["昼夜的大火灾", "火球"]) ∧
    ((State.setup { hand := [cardDestruction, minar, electricSnake], deck := [beanSoldier, beanSoldier] }
      { hand := [minar], deck := [beanSoldier] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => s.pending.map fun p => (p.who, p.name)) = some [(.opp, "伊比")] ∧
    ((State.setup
      { hand := [minar, electricSnake], deck := [beanSoldier, beanSoldier, beanSoldier, beanSoldier, beanSoldier],
        monsters := [morphingJar.toMonster .faceDown] }
      { hand := [minar], deck := [beanSoldier, beanSoldier, beanSoldier, beanSoldier, beanSoldier] }).run
      [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => s.pending.map fun p => (p.who, p.name)) = some [(.opp, "伊比")] ∧
    ((State.setup
      { hand := [minar, electricSnake], deck := [beanSoldier, beanSoldier, beanSoldier, beanSoldier, beanSoldier],
        monsters := [morphingJar.toMonster .faceDown] }
      { hand := [minar], deck := [beanSoldier, beanSoldier, beanSoldier, beanSoldier, beanSoldier] }).run
      [.changePosition 0, .trigger 0 none, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.lp)) = some (7000, 8000) := by decide +kernel

/-! # 第四十八部分：诱发效果的「全部破坏」

诱发效果把满足条件的怪兽全部破坏（`TrigEffect.destroyMonsters mine opp f`，和魔法卡的全部破坏一样是 `Effect.destroyMonsters`）。
和 ygopro 一样：

* 狂怒大地、寂静深渊、地狱日珥、死亡旋风、暗冥之魂、光明之灵：被战斗破坏送去墓地时，双方场上里侧表示的怪兽和
  这张卡的属性以外的怪兽全部破坏（`c:IsFacedown() or c:GetAttribute()~=ATTRIBUTE_EARTH`：里侧表示的怪兽不看属性，
  `MonsterFilter.notAttrs`）；自己的怪兽也会被破坏，同归于尽的时候也诱发；
* 电磁蚊（反转）：双方场上表侧表示的机械族怪兽全部破坏（`c:IsFaceup() and c:IsRace(RACE_MACHINE)`），里侧表示的不破坏；
* 死之四星瓢虫（反转）：对方场上表侧表示的 4 星怪兽全部破坏（`c:IsFaceup() and c:IsLevel(4)`，`tp,0,LOCATION_MZONE`）；
  超量怪兽没有等级，不破坏；自己的 4 星怪兽也不破坏；
* 都是必发效果。ygopro 什么都破坏不了的时候也发动（`if chk==0 then return true end`），模型不发动（`State.refFor`，
  和抽卡的诱发效果卡组里没有卡的时候一样）；这里的残局里诱发的时候总有要破坏的怪兽。 -/

/-! ## 残局 158：狂怒大地自爆

自己场上是狂怒大地（地属性，2000 攻）、紫翠玉龙（光属性，2000 攻）、基因狼人（地属性，2000 攻）。
对方场上是青眼白龙（3000 攻）、攻击表示的圣精灵（光属性，800 攻）和里侧守备表示的岩石巨兵（地属性，守备 2000）。

紫翠玉龙先攻击圣精灵（1200），再让狂怒大地攻击青眼白龙被战斗破坏：青眼白龙、里侧表示的岩石巨兵（里侧表示的不看属性）和
自己的紫翠玉龙都被破坏，基因狼人直接攻击（2000）：3200。先让狂怒大地自爆的话紫翠玉龙来不及攻击，只有 2000；
基因狼人攻击圣精灵的话只有 1200。 -/

def puzzle158 (lp : Nat) : State :=
  State.setup
    { monsters := [ragingEarth.toMonster, alexandriteDragon.toMonster, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, mysticalElf.toMonster, giantSoldierOfStone.toMonster .faceDown] }

/-- 紫翠玉龙（第 1 只）攻击圣精灵，狂怒大地攻击青眼白龙，狂怒大地的效果发动，剩下的基因狼人直接攻击 -/
theorem puzzle158_line :
    (puzzle158 3200).isLethal [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle158_wins : (puzzle158 3200).Wins := by win_search

theorem puzzle158_lp3201 : ¬ (puzzle158 3201).Wins := by no_win_search

/-- 狂怒大地的效果必须发动（不能放弃）；结算之后自己场上只剩基因狼人，对方场上没有怪兽。自己里侧表示的紫翠玉龙也被破坏，
对方表侧表示的岩石巨兵（地属性）不破坏，里侧表示的圣精灵被破坏 -/
theorem puzzle158_rules :
    ((puzzle158 8000).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) =
      some ([(.mine, "狂怒大地")], false) ∧
    ((puzzle158 8000).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (1, 0, ["狂怒大地", "紫翠玉龙"], ["圣精灵", "青眼白龙", "岩石巨兵"]) ∧
    ((State.setup { monsters := [ragingEarth.toMonster, alexandriteDragon.toMonster .faceDown] }
      { monsters := [blueEyesWhiteDragon.toMonster, giantSoldierOfStone.toMonster, mysticalElf.toMonster .faceDown] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (0, 1, ["狂怒大地", "紫翠玉龙"], ["青眼白龙", "圣精灵"]) := by decide

/-! ## 残局 159：对方的寂静深渊

自己场上是青眼白龙（光属性，3000 攻）、基因狼人（地属性，2000 攻）、海龙神（水属性，1800 攻）。
对方场上是寂静深渊（水属性，2000 攻。被战斗破坏送去墓地时，双方场上里侧表示的怪兽和水属性以外的怪兽全部破坏）。

谁战斗破坏寂静深渊，自己场上水属性以外的怪兽都会被破坏。青眼白龙攻击寂静深渊（1000），青眼白龙和基因狼人被破坏，
海龙神直接攻击（1800）：2800。基因狼人和寂静深渊同归于尽也诱发，只剩海龙神的 1800。 -/

def puzzle159 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, geneWarpedWarwolf.toMonster, kairyuShin.toMonster] }
    { lp, monsters := [silentAbyss.toMonster] }

/-- 青眼白龙攻击寂静深渊；对方发动寂静深渊的效果；剩下的海龙神直接攻击 -/
theorem puzzle159_line :
    (puzzle159 2800).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle159_wins : (puzzle159 2800).Wins := by win_search

theorem puzzle159_lp2801 : ¬ (puzzle159 2801).Wins := by no_win_search

/-- 寂静深渊的效果必须发动；结算之后自己场上只剩海龙神。基因狼人和寂静深渊同归于尽也诱发。
自己里侧表示的海龙神（水属性）也被破坏，表侧表示的大白鲨（水属性）不破坏 -/
theorem puzzle159_rules :
    ((puzzle159 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) =
      some ([(.opp, "寂静深渊")], false) ∧
    ((puzzle159 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (1, 0, ["青眼白龙", "基因狼人"], ["寂静深渊"]) ∧
    ((puzzle159 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some ([(.opp, "寂静深渊")], ["基因狼人"], ["寂静深渊"]) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster, kairyuShin.toMonster .faceDown, greatWhite.toMonster] }
      { monsters := [silentAbyss.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .trigger 0 none, .pass, .pass]).map (fun s => (s.me.monsters.length, s.me.grave.map Card.name)) =
      some (1, ["青眼白龙", "海龙神"]) := by decide

/-! ## 残局 160：死之四星瓢虫

自己场上是里侧守备表示的死之四星瓢虫（800 攻。反转：对方场上表侧表示的 4 星怪兽全部破坏）和基因狼人（4 星，2000 攻）。
对方场上是恶魔士兵（4 星，1900 攻）、暗黑之狂犬（4 星，1900 攻）、杂技猴（3 星，1000 攻）。

反转召唤死之四星瓢虫，破坏恶魔士兵和暗黑之狂犬（自己的基因狼人不破坏）；基因狼人攻击杂技猴（1000），
死之四星瓢虫直接攻击（800）：1800。不反转召唤的话只有基因狼人攻击杂技猴的 1000。 -/

def puzzle160 (lp : Nat) : State :=
  State.setup { monsters := [c4StarredLadybugOfDoom.toMonster .faceDown, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [archfiendSoldier.toMonster, madDogOfDarkness.toMonster, acrobatMonkey.toMonster] }

/-- 反转召唤死之四星瓢虫，发动效果；基因狼人（第 1 只）攻击杂技猴，死之四星瓢虫直接攻击 -/
theorem puzzle160_line :
    (puzzle160 1800).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle160_wins : (puzzle160 1800).Wins := by win_search

theorem puzzle160_lp1801 : ¬ (puzzle160 1801).Wins := by no_win_search

/-- 死之四星瓢虫的效果必须发动；结算之后自己的基因狼人（4 星）还在，对方只剩杂技猴（3 星）。
对方里侧表示的圣精灵（4 星）、宝石骑士·珍珠（超量怪兽，4 阶）、岩石巨兵（3 星）不破坏，表侧表示的圣精灵被破坏 -/
theorem puzzle160_rules :
    ((puzzle160 8000).run [.changePosition 0]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) =
      some ([(.mine, "死之四星瓢虫")], false) ∧
    ((puzzle160 8000).run [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.opp.grave.map Card.name)) =
      some (2, 1, ["恶魔士兵", "暗黑之狂犬"]) ∧
    ((State.setup { monsters := [c4StarredLadybugOfDoom.toMonster .faceDown] }
      { monsters := [mysticalElf.toMonster .faceDown, gemKnightPearl.toMonster, mysticalElf.toMonster,
          giantSoldierOfStone.toMonster] }).run [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map Card.name)) = some (3, ["圣精灵"]) := by decide

/-! ## 残局 161：对方里侧表示的电磁蚊

自己场上是机械猎手（机械族，1850 攻）、基因狼人（兽战士族，2000 攻）。对方场上是里侧守备表示的电磁蚊
（守备 1000。反转：双方场上表侧表示的机械族怪兽全部破坏）和电子龙（机械族，2100 攻）。

用机械猎手攻击电磁蚊：电磁蚊反转，电子龙和机械猎手都被破坏，基因狼人直接攻击：2000。
基因狼人攻击电磁蚊的话，机械猎手被破坏了，没有怪兽能再攻击。 -/

def puzzle161 (lp : Nat) : State :=
  State.setup { monsters := [mechanicalchaser.toMonster, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [magneticMosquito.toMonster .faceDown, cyberDragon.toMonster] }

/-- 机械猎手攻击电磁蚊；对方发动电磁蚊的效果；基因狼人直接攻击 -/
theorem puzzle161_line :
    (puzzle161 2000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle161_wins : (puzzle161 2000).Wins := by win_search

theorem puzzle161_lp2001 : ¬ (puzzle161 2001).Wins := by no_win_search

/-- 要被战斗破坏的电磁蚊的反转效果也要发动；结算之后双方的机械族怪兽都被破坏，然后电磁蚊才被战斗破坏。
自己反转召唤电磁蚊：自己的 X-首领加农和对方的电子龙被破坏，对方里侧表示的杂技猴（机械族）不破坏 -/
theorem puzzle161_rules :
    ((puzzle161 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) =
      some ([(.opp, "电磁蚊")], false) ∧
    ((puzzle161 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (1, 0, ["机械猎手"], ["电子龙", "电磁蚊"]) ∧
    ((State.setup { monsters := [magneticMosquito.toMonster .faceDown, xHeadCannon.toMonster] }
      { monsters := [cyberDragon.toMonster, acrobatMonkey.toMonster .faceDown] }).run
      [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (1, 1, ["X-首领加农"], ["电子龙"]) := by decide

/-! # 第四十九部分：诱发效果的发动条件

「……的场合，这张卡召唤成功时」的诱发效果有发动条件（`TrigAbility.cond`，ygopro 脚本的 `SetCondition`），
在发动的时候检查（`State.trigCond`、`State.trigRef`）。和 ygopro 一样：

* 国王骑士：自己场上有表侧表示的「王后骑士」（`c:IsFaceup() and c:IsCode(25652259)`，`TrigCond.control`），
  从卡组特殊召唤「卫兵骑士」；里侧表示的王后骑士不算；
* 自然南瓜：对方场上有怪兽（`GetFieldGroupCount(tp,0,LOCATION_MZONE)~=0`，里侧表示的也算，`TrigCond.oppHas`），
  从手卡特殊召唤「自然」怪兽；
* 锁链共鸣者：场上有表侧表示的同调怪兽（`tp,LOCATION_MZONE,LOCATION_MZONE`，对方的也算，`TrigCond.synchro`），
  从卡组特殊召唤「锁链共鸣者」以外的「共鸣者」怪兽；
* 机甲士兵：自己场上没有别的怪兽（`GetFieldGroupCount(tp,LOCATION_MZONE,0)==1`，`TrigCond.alone`），
  从手卡特殊召唤「机甲士兵」以外的「机甲」怪兽（收录的卡里没有别的「机甲」怪兽，这里的残局不用）。

这一部分还用到几种新收录的特殊召唤的诱发效果：氢素龙（战斗破坏对方怪兽送去墓地时，从卡组特殊召唤「氢素龙」）、
炎狱地狱犬、薰风鹫（同样的时点，从卡组特殊召唤守备力在某个数值以下的怪兽）、军队龙（被战斗破坏送去墓地时，必发，
从卡组特殊召唤「军队龙」）、地狱治安警察（同样必发，从卡组特殊召唤 1 星恶魔族怪兽）、魔装战士 地虎（通常召唤成功时，
从手卡守备表示特殊召唤 4 星以下的通常怪兽）。 -/

/-! ## 残局 162：国王骑士

自己场上是里侧守备表示的王后骑士（1500 攻），手卡是国王骑士（1600 攻），卡组里是卫兵骑士（1900 攻）；
对方场上什么都没有。

先反转召唤王后骑士，再通常召唤国王骑士，用它的效果从卡组特殊召唤卫兵骑士，三只一起直接攻击：
1500 + 1600 + 1900 = 5000。先通常召唤国王骑士的话王后骑士还是里侧表示，效果不能发动，只有 3100。 -/

def puzzle162 (lp : Nat) : State :=
  State.setup { monsters := [queensKnight.toMonster .faceDown], hand := [kingsKnight], deck := [jacksKnight] } { lp }

/-- 反转召唤王后骑士，通常召唤国王骑士，发动效果特殊召唤卫兵骑士，三只直接攻击 -/
theorem puzzle162_line :
    (puzzle162 5000).isLethal [.changePosition 0, .pass, .pass, .summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle162_wins : (puzzle162 5000).Wins := by win_search

theorem puzzle162_lp5001 : ¬ (puzzle162 5001).Wins := by no_win_search

/-- 王后骑士还是里侧表示的时候国王骑士的效果不能发动（只能不发动）；反转召唤之后能发动，结算之后自己场上是
三只表侧表示的骑士。一开始就是表侧表示的王后骑士也可以 -/
theorem puzzle162_rules :
    ((puzzle162 8000).run [.summon 0 []]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step (.trigger 0 none)).isSome, (s.step .pass).isSome)) =
      some ([(.mine, "国王骑士")], false, true) ∧
    ((puzzle162 8000).run [.changePosition 0, .pass, .pass, .summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false))]).map (fun s => (s.me.monsters.map fun m => (m.name, m.faceUp), s.me.deck.length)) =
      some ([("王后骑士", true), ("国王骑士", true), ("卫兵骑士", true)], 0) ∧
    ((State.setup { monsters := [queensKnight.toMonster], hand := [kingsKnight], deck := [jacksKnight] } {}).run
      [.summon 0 []]).map (fun s => (s.step (.trigger 0 none)).isSome) = some true := by decide

/-! ## 残局 163：自然南瓜和雷击

手卡是自然南瓜（1400 攻）、自然蜻蜓（1200 攻）、雷击；对方场上是里侧守备表示的岩石巨兵（守备 2000）。

先通常召唤自然南瓜（对方场上有怪兽，里侧表示的也算），用它的效果从手卡特殊召唤自然蜻蜓，再发动雷击破坏岩石巨兵，
两只直接攻击：1400 + 1200 = 2600。先发动雷击的话对方场上没有怪兽了，自然南瓜的效果不能发动，只有 1400。 -/

def puzzle163 (lp : Nat) : State :=
  State.setup { hand := [naturiaPumpkin, naturiaDragonfly, raigeki] }
    { lp, monsters := [giantSoldierOfStone.toMonster .faceDown] }

/-- 通常召唤自然南瓜，发动效果特殊召唤自然蜻蜓，发动雷击，两只直接攻击 -/
theorem puzzle163_line :
    (puzzle163 2600).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle163_wins : (puzzle163 2600).Wins := by win_search

theorem puzzle163_lp2601 : ¬ (puzzle163 2601).Wins := by no_win_search

/-- 先发动雷击的话自然南瓜的效果不能发动；后发动的话结算之后自己场上是自然南瓜和自然蜻蜓。
魔装战士 地虎的效果守备表示特殊召唤 4 星以下的通常怪兽（火炎木人18）：不能攻击表示，也不能选 5 星的彼者 -/
theorem puzzle163_rules :
    ((puzzle163 8000).run [.activate 2 none, .pass, .pass, .summon 0 []]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step (.trigger 0 none)).isSome, s.opp.monsters.length)) =
      some ([(.mine, "自然南瓜")], false, 0) ∧
    ((puzzle163 8000).run [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false))]).map
      (fun s => s.me.monsters.map (·.name)) = some ["自然南瓜", "自然蜻蜓"] ∧
    ((State.setup { hand := [terratigerTheEmpoweredWarrior, blazingInpachi, aitsu] } {}).run
      [.summon 0 [], .trigger 0 none, .pass, .pass]).map
      (fun s => ((s.step (.choose (some (.hand 0 true)))).map fun t => t.me.monsters.map fun m => (m.name, m.pos),
                 (s.step (.choose (some (.hand 0 false)))).isSome, (s.step (.choose (some (.hand 1 true)))).isSome)) =
      some (some [("魔装战士 地虎", .attack), ("火炎木人18", .defense)], false, false) := by decide

/-! ## 残局 164：对方的同调怪兽

自己场上是基因狼人（2000 攻），手卡是锁链共鸣者（100 攻），卡组里是暗黑共鸣者（1300 攻）；
对方场上是表侧守备表示的大地之骑士 盖亚骑士（同调怪兽，守备 800）。

对方的同调怪兽也满足锁链共鸣者的条件：通常召唤锁链共鸣者，从卡组特殊召唤暗黑共鸣者。暗黑共鸣者攻击盖亚骑士把它破坏，
基因狼人和锁链共鸣者直接攻击：2000 + 100 = 2100。让基因狼人去破坏盖亚骑士的话只有 1300 + 100 = 1400。 -/

def puzzle164 (lp : Nat) : State :=
  State.setup { monsters := [geneWarpedWarwolf.toMonster], hand := [chainResonator], deck := [darkResonator] }
    { lp, monsters := [gaiaKnightTheForceOfEarth.toMonster .defense] }

/-- 通常召唤锁链共鸣者，发动效果特殊召唤暗黑共鸣者；暗黑共鸣者（第 3 只）攻击盖亚骑士，另外两只直接攻击 -/
theorem puzzle164_line :
    (puzzle164 2100).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle164_wins : (puzzle164 2100).Wins := by win_search

theorem puzzle164_lp2101 : ¬ (puzzle164 2101).Wins := by no_win_search

/-- 里侧表示的同调怪兽不算；自己场上的同调怪兽也可以；场上没有同调怪兽的话不能发动 -/
theorem puzzle164_rules :
    ((State.setup { hand := [chainResonator], deck := [darkResonator] }
      { monsters := [gaiaKnightTheForceOfEarth.toMonster .faceDown] }).run [.summon 0 []]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step (.trigger 0 none)).isSome)) =
      some ([(.mine, "锁链共鸣者")], false) ∧
    ((State.setup
        { monsters := [gaiaKnightTheForceOfEarth.toMonster], hand := [chainResonator], deck := [darkResonator] } {}).run
      [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => s.me.monsters.map (·.name)) = some ["大地之骑士 盖亚骑士", "锁链共鸣者", "暗黑共鸣者"] ∧
    ((State.setup { monsters := [geneWarpedWarwolf.toMonster], hand := [chainResonator], deck := [darkResonator] } {}).run
      [.summon 0 []]).map (fun s => (s.step (.trigger 0 none)).isSome) = some false := by decide

/-! ## 残局 165：氢素龙接力

自己场上是氢素龙（1600 攻），卡组里还有 2 只氢素龙；对方场上是圣精灵（800 攻）、杂技猴（1000 攻）。

氢素龙战斗破坏对方的怪兽送去墓地时，可以从卡组特殊召唤 1 只氢素龙；战斗阶段特殊召唤的氢素龙这回合还可以攻击。
第 1 只攻击圣精灵（800），第 2 只攻击杂技猴（600），第 3 只直接攻击（1600）：3000。 -/

def puzzle165 (lp : Nat) : State :=
  State.setup { monsters := [hydrogeddon.toMonster], deck := [hydrogeddon, hydrogeddon] }
    { lp, monsters := [mysticalElf.toMonster, acrobatMonkey.toMonster] }

/-- 每只氢素龙战斗破坏对方的怪兽之后发动效果，特殊召唤的下一只接着攻击 -/
theorem puzzle165_line :
    (puzzle165 3000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle165_wins : (puzzle165 3000).Wins := by win_search

theorem puzzle165_lp3001 : ¬ (puzzle165 3001).Wins := by no_win_search

/-- 破坏守备表示的怪兽也诱发（没有伤害）。炎狱地狱犬不能特殊召唤另一只炎狱地狱犬，可以特殊召唤火炎木人18
（炎属性，守备 0）；薰风鹫特殊召唤退电之刺卫（风属性念动力族，守备 1000） -/
theorem puzzle165_rules :
    ((State.setup { monsters := [hydrogeddon.toMonster], deck := [hydrogeddon] }
      { monsters := [kozaky.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), s.opp.lp)) = some ([(.mine, "氢素龙")], 8000) ∧
    ((State.setup { monsters := [flamvellFiredog.toMonster], deck := [flamvellFiredog, blazingInpachi] }
      { monsters := [mysticalElf.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => ((s.step (.choose (some (.deck 0 false)))).isSome,
                 (s.step (.choose (some (.deck 1 false)))).map fun t => t.me.monsters.map (·.name))) =
      some (false, some ["炎狱地狱犬", "火炎木人18"]) ∧
    ((State.setup { monsters := [gustoCodor.toMonster], deck := [stingerTheElectricExpeller] }
      { monsters := [mysticalElf.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => s.me.monsters.map (·.name)) = some ["薰风鹫", "退电之刺卫"] := by decide

/-! ## 残局 166：对方的军队龙

自己场上是青眼白龙（3000 攻）、基因狼人（2000 攻）；对方场上是军队龙（700 攻），卡组里还有 2 只军队龙。

军队龙被战斗破坏送去墓地时必须从卡组特殊召唤 1 只军队龙，表示形式由对方选：对方会选守备表示（守备 800），
之后的攻击都没有伤害。所以要用青眼白龙去打攻击表示的第 1 只军队龙：3000 − 700 = 2300；基因狼人先打的话只有 1300。 -/

def puzzle166 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [troopDragon.toMonster], deck := [troopDragon, troopDragon] }

/-- 青眼白龙攻击军队龙 -/
theorem puzzle166_line :
    (puzzle166 2300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle166_wins : (puzzle166 2300).Wins := by win_search

theorem puzzle166_lp2301 : ¬ (puzzle166 2301).Wins := by no_win_search

/-- 军队龙的效果必须发动（不能不发动）；卡组里没有军队龙的话不能发动（只能不发动）。地狱治安警察同样必须发动，
从卡组特殊召唤平庸鬼（1 星恶魔族），表示形式由对方选 -/
theorem puzzle166_rules :
    ((puzzle166 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) = some ([(.opp, "军队龙")], false) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster] } { monsters := [troopDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step (.trigger 0 none)).isSome, (s.step .pass).isSome)) =
      some ([(.opp, "军队龙")], false, true) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster] }
      { monsters := [stygianSecurity.toMonster], deck := [kozaky] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) =
      some ([(.opp, "地狱治安警察")], false) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster] }
      { monsters := [stygianSecurity.toMonster], deck := [kozaky] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
       .choose (some (.deck 0 true))]).map (fun s => s.opp.monsters.map fun m => (m.name, m.pos)) =
      some [("平庸鬼", .defense)] := by decide

/-! # 第五十部分：伤害步骤开始时

「伤害步骤开始时，这张卡攻击……的场合」的诱发效果（ygopro 脚本的 `EVENT_BATTLE_START`，`TrigWhen.battleStart`）：
攻击宣言的连锁处理完、攻击还有效的时候，攻击怪兽的这种效果诱发（`State.battleStart`），先处理这个连锁
（`AttackStep.started`），之后攻击还有效才进入伤害计算。发动条件看攻击对象（`TrigCond.foe`），效果破坏攻击对象
（`Effect.destroyFoe`，处理时再检查一次）。和 ygopro 的脚本一样，这些效果都是必发的（`EFFECT_TYPE_TRIGGER_F`）：

* 一刀两断侍：攻击里侧守备表示的怪兽（`d:IsFacedown() and d:IsDefensePos()`），处理时那只怪兽还在战斗中
  （`d:IsRelateToBattle()`）就破坏，不翻开；
* 忍者头领 佐助、刷拉拉骑士：攻击表侧守备表示的怪兽（`d:IsFaceup() and d:IsDefensePos()`、
  `d:IsPosition(POS_FACEUP_DEFENSE)`），处理时还是守备表示（`d:IsDefensePos()`）就破坏；
* 燃烧拳击手 击后脑勺拳手：攻击守备表示的怪兽（`d:IsDefensePos()`，里侧的也算）；
* 纳米破坏者：攻击表侧表示的 3 星以下的怪兽（`d:IsFaceup() and d:IsLevelBelow(3)`，攻击表示的也算）。

攻击对象被破坏之后不进行伤害计算，攻击怪兽也不能再攻击。 -/

/-! ## 残局 167：一刀两断侍

自己场上是一刀两断侍（500 攻）、基因狼人（2000 攻）；对方场上是里侧守备表示的食人虫（反转时破坏场上 1 只怪兽）。

一刀两断侍攻击里侧守备表示的食人虫，伤害步骤开始时把它破坏，食人虫没有翻开，反转效果不发动；基因狼人直接攻击：2000。
让基因狼人去攻击的话食人虫会翻开，反转效果破坏自己的怪兽。 -/

def puzzle167 (lp : Nat) : State :=
  State.setup { monsters := [sasukeSamurai.toMonster, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [manEaterBug.toMonster .faceDown] }

/-- 一刀两断侍攻击食人虫，发动效果把它破坏；基因狼人直接攻击 -/
theorem puzzle167_line :
    (puzzle167 2000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle167_wins : (puzzle167 2000).Wins := by win_search

theorem puzzle167_lp2001 : ¬ (puzzle167 2001).Wins := by no_win_search

/-- 效果必须发动（不能不发动），食人虫还是里侧表示；破坏之后战斗结束。攻击表侧守备表示的怪兽不诱发，直接进入伤害计算；
效果破坏的杀人番茄不是被战斗破坏，自己的效果不诱发 -/
theorem puzzle167_rules :
    ((puzzle167 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome, s.opp.monsters.map (·.pos))) =
      some ([(.mine, "一刀两断侍")], false, [.faceDown]) ∧
    ((puzzle167 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass,
      .pass]).map (fun s => (s.opp.monsters.length, s.opp.grave.map (·.name), s.pending.length, s.battle.isSome)) =
      some (0, ["食人虫"], 0, false) ∧
    ((State.setup { monsters := [sasukeSamurai.toMonster] } { monsters := [manEaterBug.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map (fun s => (s.pending.length, s.window)) =
      some (0, some .damageCalc) ∧
    ((State.setup { monsters := [sasukeSamurai.toMonster] }
      { monsters := [mysticTomato.toMonster .faceDown], deck := [mysticTomato] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.pending.length, s.opp.grave.map (·.name), s.battle.isSome)) = some (0, ["杀人番茄"], false) := by
  decide

/-! ## 残局 168：守备表示的分工

自己场上是刷拉拉骑士（1600 攻）、忍者头领 佐助（1800 攻）、一刀两断侍（500 攻）；对方场上是表侧守备表示的千年盾
（守备 3000）、里侧守备表示的迷宫壁（守备 3000）。

刷拉拉骑士和忍者头领 佐助只能破坏表侧守备表示的怪兽，一刀两断侍只能破坏里侧守备表示的怪兽。一刀两断侍攻击迷宫壁，
刷拉拉骑士攻击千年盾，忍者头领 佐助直接攻击：1800。让忍者头领 佐助去攻击千年盾的话只有 1600。 -/

def puzzle168 (lp : Nat) : State :=
  State.setup { monsters := [zubabaKnight.toMonster, ninjaGrandmasterSasuke.toMonster, sasukeSamurai.toMonster] }
    { lp, monsters := [millenniumShield.toMonster .defense, labyrinthWall.toMonster .faceDown] }

/-- 一刀两断侍（第 3 只）攻击迷宫壁，刷拉拉骑士攻击千年盾，各自发动效果；忍者头领 佐助直接攻击 -/
theorem puzzle168_line :
    (puzzle168 1800).isLethal [.toBattle, .pass, .pass, .attack 2 (some 1), .pass, .pass, .trigger 0 none, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle168_wins : (puzzle168 1800).Wins := by win_search

theorem puzzle168_lp1801 : ¬ (puzzle168 1801).Wins := by no_win_search

/-- 刷拉拉骑士攻击里侧守备表示的迷宫壁不诱发；忍者头领 佐助攻击攻击表示的平庸鬼不诱发；
忍者头领 佐助破坏千年盾没有伤害，战斗结束 -/
theorem puzzle168_rules :
    ((puzzle168 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass]).map
      (fun s => (s.pending.length, s.window)) = some (0, some .damageCalc) ∧
    ((State.setup { monsters := [ninjaGrandmasterSasuke.toMonster] } { monsters := [kozaky.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map (fun s => (s.pending.length, s.window)) =
      some (0, some .damageCalc) ∧
    ((puzzle168 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .trigger 0 none, .pass,
      .pass]).map (fun s => (s.opp.monsters.map (·.name), s.opp.lp, s.battle.isSome)) =
      some (["迷宫壁"], 8000, false) := by decide

/-! ## 残局 169：纳米破坏者

自己场上是燃烧拳击手 击后脑勺拳手（800 攻）、纳米破坏者（1600 攻）、基因狼人（2000 攻）；
对方场上是里侧守备表示的迷宫壁（守备 3000）、攻击表示的平庸鬼（1 星，400 攻）。

击后脑勺拳手攻击迷宫壁把它破坏，基因狼人攻击平庸鬼（1600），纳米破坏者直接攻击（1600）：3200。
纳米破坏者攻击平庸鬼的话效果会把它破坏，没有伤害，只有 2000。 -/

def puzzle169 (lp : Nat) : State :=
  State.setup
    { monsters := [battlinBoxerRabbitPuncher.toMonster, nanobreaker.toMonster, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [labyrinthWall.toMonster .faceDown, kozaky.toMonster] }

/-- 击后脑勺拳手攻击迷宫壁，发动效果；基因狼人攻击平庸鬼，纳米破坏者直接攻击 -/
theorem puzzle169_line :
    (puzzle169 3200).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass,
      .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle169_wins : (puzzle169 3200).Wins := by win_search

theorem puzzle169_lp3201 : ¬ (puzzle169 3201).Wins := by no_win_search

/-- 纳米破坏者攻击平庸鬼：效果破坏它，没有伤害；攻击里侧表示的迷宫壁、表侧表示的 4 星怪兽（圣精灵）不诱发。
击后脑勺拳手攻击攻击表示的平庸鬼不诱发，正常战斗 -/
theorem puzzle169_rules :
    ((puzzle169 8000).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .trigger 0 none, .pass,
      .pass]).map (fun s => (s.opp.monsters.map (·.name), s.opp.lp, s.battle.isSome)) = some (["迷宫壁"], 8000, false) ∧
    ((puzzle169 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass]).map
      (fun s => (s.pending.length, s.window)) = some (0, some .damageCalc) ∧
    ((State.setup { monsters := [nanobreaker.toMonster] } { monsters := [mysticalElf.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map (fun s => (s.pending.length, s.window)) =
      some (0, some .damageCalc) ∧
    ((puzzle169 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.opp.monsters.map (·.name), s.opp.lp)) = some (0, ["迷宫壁"], 7600) := by decide

/-! # 第五十一部分：从手卡发动的起动效果

「把这张卡从手卡丢弃才能发动」「把这张卡从手卡送去墓地才能发动」的起动效果（ygopro 脚本的 `EFFECT_TYPE_IGNITION`、
`SetRange(LOCATION_HAND)`，`Trigger.main`）：只能在自己的主要阶段、开放状态下发动，速度 1，不能连锁别的卡和效果
（`State.timingOk_main`、`State.canActivate_main`）。代价是这张卡自己（`Duel.SendtoGrave(c,REASON_COST+REASON_DISCARD)`；
垃圾食人魔是 `REASON_COST`，不是丢弃）。

* 守墓的司令官、亚特兰蒂斯的战士、嗜杀恐龙、赫卡忒利斯、爆裂兽、垃圾食人魔：从卡组把 1 张指定卡名的卡加入手卡
  （`Duel.GetFirstMatchingCard`，`Effect.search`；卡组里没有的话不能发动）；
* 电虫、傀儡植物、傀儡虫：以对方场上 1 只表侧表示的指定种族的怪兽为对象（`c:IsFaceup() and c:IsRace(...)`），
  得到它的控制权直到结束阶段（`Duel.GetControl(tc,tp,PHASE_END,1)`，`Effect.control`；结算时再检查表侧表示和种族）。

垃圾食人魔的「这个卡名的效果 1 回合只能使用 1 次」（`SetCountLimit(1,18698739)`，`Card.once`）：发动时记下卡名，
被无效也算用过（`State.resolveBody_negated_monster_locked`）。 -/

/-! ## 残局 170：侏罗纪世界

自己场上是剑角龙（恐龙族，1900 攻）和巨噬者X（恐龙族，2000 攻），手卡是嗜杀恐龙（恐龙族，4 星，1800 攻），
卡组里有侏罗纪世界（场地魔法：恐龙族怪兽的攻击力、守备力上升 300）。对手场上是攻击表示的电子龙（2100 攻）。

通常召唤嗜杀恐龙的话谁也打不过电子龙。把嗜杀恐龙丢弃，从卡组把侏罗纪世界加入手卡并发动：剑角龙 2200、
巨噬者X 2300。巨噬者X 攻击电子龙（200），剑角龙直接攻击（2200）：2400。 -/

def puzzle170 (lp : Nat) : State :=
  State.setup { monsters := [sabersaurus.toMonster, megalosmasherX.toMonster], hand := [destroyersaurus],
                deck := [jurassicWorld] }
    { lp, monsters := [cyberDragon.toMonster] }

/-- 丢弃嗜杀恐龙，检索侏罗纪世界并发动；巨噬者X 攻击电子龙，剑角龙直接攻击 -/
theorem puzzle170_line :
    (puzzle170 2400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)), .activate 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle170_wins : (puzzle170 2400).Wins := by win_search

theorem puzzle170_lp2401 : ¬ (puzzle170 2401).Wins := by no_win_search

/-- 结算之后侏罗纪世界在手卡，嗜杀恐龙在墓地（这个效果没有 1 回合 1 次的限制）。不能连锁：发动之后对手放弃连锁，
自己不能再发动第 2 张嗜杀恐龙；战斗阶段不能发动；卡组里没有侏罗纪世界的话不能发动 -/
theorem puzzle170_rules :
    ((puzzle170 8000).run [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.hand.map (·.name), s.me.grave.map (·.name), s.me.deck.length, s.me.locked)) =
      some (["侏罗纪世界"], ["嗜杀恐龙"], 0, []) ∧
    ((State.setup { hand := [destroyersaurus, destroyersaurus], deck := [jurassicWorld, jurassicWorld] } {}).run
      [.activate 0 none, .pass]).map (fun s => (s.priority, s.window, (s.step (.activate 0 none)).isSome)) =
      some (.mine, some .activation, false) ∧
    ((puzzle170 8000).run [.toBattle, .pass, .pass]).map (fun s => (s.step (.activate 0 none)).isSome) = some false ∧
    ((State.setup { hand := [destroyersaurus] } {}).step (.activate 0 none)).isSome = false := by decide

/-! ## 残局 171：电虫和傀儡虫

自己场上没有怪兽，手卡是电虫（以对方场上 1 只表侧表示的机械族·龙族怪兽为对象）和傀儡虫（恶魔族·不死族，
3 星，1000 攻）。对手场上是攻击表示的电子龙（机械族，2100 攻）和里侧守备表示的平庸鬼（恶魔族，守备 400）。

傀儡虫不能拿里侧表示的平庸鬼。用电虫得到电子龙，通常召唤傀儡虫攻击平庸鬼把它破坏，电子龙直接攻击：2100。
只用电子龙的话它要先去打平庸鬼，没有伤害。 -/

def puzzle171 (lp : Nat) : State :=
  State.setup { hand := [electricVirus, marionetteMite] }
    { lp, monsters := [cyberDragon.toMonster, kozaky.toMonster .faceDown] }

/-- 电虫得到电子龙；通常召唤傀儡虫攻击平庸鬼，电子龙直接攻击 -/
theorem puzzle171_line :
    (puzzle171 2100).isLethal [.activate 0 (some (.take .opp 0 .main)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle171_wins : (puzzle171 2100).Wins := by win_search

theorem puzzle171_lp2101 : ¬ (puzzle171 2101).Wins := by no_win_search

/-- 电虫结算之后电子龙在自己场上，电虫在墓地。傀儡虫不能以里侧表示的平庸鬼为对象（表侧表示的可以），
电虫不能以平庸鬼（恶魔族）为对象；傀儡植物只能拿战士族·魔法师族（巨斧袭击者可以，电子龙不行） -/
theorem puzzle171_rules :
    ((puzzle171 8000).run [.activate 0 (some (.take .opp 0 .main)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.map (·.name), s.me.grave.map (·.name))) =
      some (["电子龙"], ["平庸鬼"], ["电虫"]) ∧
    ((puzzle171 8000).step (.activate 1 (some (.take .opp 1 .main)))).isSome = false ∧
    ((State.setup { hand := [marionetteMite] } { monsters := [kozaky.toMonster] }).step
      (.activate 0 (some (.take .opp 0 .main)))).isSome = true ∧
    ((State.setup { hand := [electricVirus] } { monsters := [kozaky.toMonster] }).step
      (.activate 0 (some (.take .opp 0 .main)))).isSome = false ∧
    [cyberDragon, axeRaider].map (fun c => ((State.setup { hand := [puppetPlant] } { monsters := [c.toMonster] }).step
      (.activate 0 (some (.take .opp 0 .main)))).isSome) = [false, true] := by decide

/-- 只有卡名和数值的垃圾王（密码 44682448；5 星暗属性恶魔族，0 / 2400），只是垃圾食人魔检索的对象。
它的效果（支付 2000 基本分从手卡特殊召唤）模型没有收录，所以差分测试把它当作假想的卡，不比较用到它的定理 -/
def garbageLordStub : Card :=
  { name := "垃圾王", kind := .monster { level := 5, atk := 0, dfn := 2400, race := .fiend, attr := .dark } }

/-- **垃圾食人魔：这个卡名的效果 1 回合只能使用 1 次，被无效也算用过**。卡组里放 2 张 `garbageLordStub`。
发动一次之后第 2 张垃圾食人魔不能发动；对手用天罚（丢弃 1 张手卡）把发动无效的话也一样
（魔法陷阱卡的「1 回合只能发动 1 张」被无效就不算：`puzzle50_negated`） -/
theorem garbageOgre_once :
    ((State.setup { hand := [garbageOgre, garbageOgre], deck := [garbageLordStub, garbageLordStub] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.hand.map (·.name), s.me.locked, (s.step (.activate 0 none)).isSome)) =
      some (["垃圾食人魔", "垃圾王"], ["垃圾食人魔"], false) ∧
    ((State.setup { hand := [garbageOgre, garbageOgre], deck := [garbageLordStub, garbageLordStub] }
      { hand := [kozaky], spellTraps := [divineWrath.toSet] }).run
      [.activate 0 none, .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.deck.length, s.opp.grave.map (·.name), s.me.locked, s.window.isNone,
        (s.step (.activate 0 none)).isSome)) =
      some (["垃圾食人魔"], 2, ["平庸鬼", "天罚"], ["垃圾食人魔"], true, false) := by decide

/-! # 第五十二部分：破坏攻击力最高（最低）的 1 只怪兽

「攻击力最高的 1 只怪兽破坏（相同的话自己选）」（`Effect.destroyTop`，`Top`）：不取对象，满足条件的怪兽至少有 1 只
才能发动（ygopro 脚本 `target` 里的 `IsExistingMatchingCard`），结算时才看谁最高（`GetMaxGroup`、`GetMinGroup`），
最高的有几只相同时发动的一方从中选 1 只（`if tg:GetCount()>1 then ... tg:Select(tp,1,1,nil)`）。

* 槌击：双方场上的表侧攻击表示怪兽（`IsPosition(POS_FACEUP_ATTACK)`），攻击力最高；
* 万能地雷 阔剑式：对方怪兽的攻击宣言时，对方场上的表侧攻击表示怪兽（`IsFaceup() and IsAttackPos()`），攻击力最高；
* 地碎：对方场上的表侧表示怪兽，守备力最高（`IsDefenseAbove(0)`：连接怪兽没有守备力，不算）；
* 地割：对方场上的表侧表示怪兽，攻击力最低。 -/

/-! ## 残局 172：槌击

自己场上是攻击表示的蓝宝石龙（1900 攻），手卡是槌击。对手场上是攻击表示的双生精灵（1900 攻）。

槌击破坏双方场上攻击力最高的 1 只：两只都是 1900，相同的话自己选。选对手的双生精灵，蓝宝石龙直接攻击：1900。 -/

def puzzle172 (lp : Nat) : State :=
  State.setup { monsters := [lusterDragon.toMonster], hand := [hammerShot] }
    { lp, monsters := [geminiElf.toMonster] }

/-- 发动槌击，最高的有 2 只：选对手的双生精灵；蓝宝石龙直接攻击 -/
theorem puzzle172_line :
    (puzzle172 1900).isLethal [.activate 0 none, .pass, .pass, .choose (some (.monster .opp 0)), .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle172_wins : (puzzle172 1900).Wins := by win_search

theorem puzzle172_lp1901 : ¬ (puzzle172 1901).Wins := by no_win_search

/-- 结算到槌击时停下来，由自己选（不能不选），两只都可以选；选自己的蓝宝石龙的话破坏的是它。
最高的只有 1 只（紫翠玉龙 2000）的话不停下来，直接破坏它；守备表示、里侧表示的怪兽不算，没有攻击表示的怪兽时不能发动 -/
theorem puzzle172_rules :
    ((puzzle172 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, s.actor, (s.step (.choose none)).isSome,
        (s.step (.choose (some (.monster .mine 0)))).isSome, (s.step (.choose (some (.monster .opp 0)))).isSome)) =
      some (true, .mine, false, true, true) ∧
    ((puzzle172 8000).run [.activate 0 none, .pass, .pass, .choose (some (.monster .mine 0))]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.map (·.name), s.me.grave.map (·.name))) =
      some ([], ["双生精灵"], ["蓝宝石龙", "槌击"]) ∧
    ((State.setup { monsters := [lusterDragon.toMonster], hand := [hammerShot] }
      { monsters := [alexandriteDragon.toMonster, kozaky.toMonster] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, s.me.monsters.map (·.name), s.opp.monsters.map (·.name))) =
      some (false, ["蓝宝石龙"], ["平庸鬼"]) ∧
    ((State.setup { monsters := [lusterDragon.toMonster .defense], hand := [hammerShot] }
      { monsters := [summonedSkull.toMonster .faceDown, geminiElf.toMonster .defense] }).step
      (.activate 0 none)).isSome = false := by decide

/-! ## 残局 173：地碎和地割

自己场上是攻击表示的血腥魔兽人（1900 攻），手卡是地割（对方场上攻击力最低的 1 只）和地碎（守备力最高的 1 只）。
对手场上是表侧守备表示的迷宫壁（0 / 3000）和连接怪兽 LAN喙嘴龙（1200 攻）。

迷宫壁攻击力最低、守备力也最高。先发动地碎破坏迷宫壁，地割再破坏 LAN喙嘴龙，血腥魔兽人直接攻击：1900。
先发动地割的话破坏的是迷宫壁，地碎就不能发动了（连接怪兽没有守备力），只能攻击 LAN喙嘴龙（700）。 -/

def puzzle173 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster], hand := [fissure, smashingGround] }
    { lp, monsters := [labyrinthWall.toMonster .defense, lANphorhynchus.toMonster (zone := .emz false)] }

/-- 先发动地碎破坏迷宫壁，再发动地割破坏 LAN喙嘴龙；血腥魔兽人直接攻击 -/
theorem puzzle173_line :
    (puzzle173 1900).isLethal [.activate 1 none, .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle173_wins : (puzzle173 1900).Wins := by win_search

theorem puzzle173_lp1901 : ¬ (puzzle173 1901).Wins := by no_win_search

/-- 先发动地割的话，攻击力最低的是守备表示的迷宫壁（0），之后对手场上只剩连接怪兽，没有守备力，地碎不能发动。
先发动地碎也是破坏迷宫壁（守备力最高）。地割不看里侧表示的怪兽：对手场上是里侧表示的平庸鬼和双生精灵的话破坏双生精灵 -/
theorem puzzle173_rules :
    ((puzzle173 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.name), (s.step (.activate 0 none)).isSome)) =
      some (["LAN喙嘴龙"], false) ∧
    ((puzzle173 8000).run [.activate 1 none, .pass, .pass]).map (fun s => s.opp.monsters.map (·.name)) =
      some ["LAN喙嘴龙"] ∧
    ((State.setup { hand := [fissure] } { monsters := [kozaky.toMonster .faceDown, geminiElf.toMonster] }).run
      [.activate 0 none, .pass, .pass]).map (fun s => s.opp.monsters.map (·.name)) = some ["平庸鬼"] := by decide

/-! ## 残局 174：万能地雷 阔剑式

自己场上是攻击表示的恶魔召唤（2500 攻）和双生精灵（1900 攻），手卡是旋风。对手盖放着万能地雷 阔剑式
（对方怪兽的攻击宣言时，对方场上攻击力最高的 1 只攻击表示怪兽破坏）。

直接攻击的话，第一次攻击宣言时对手就会破坏恶魔召唤，最多 1900 伤害。先用旋风破坏万能地雷 阔剑式，
两只怪兽直接攻击：4400。 -/

def puzzle174 (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster, geminiElf.toMonster], hand := [mysticalSpaceTyphoon] }
    { lp, spellTraps := [widespreadRuin.toSet] }

/-- 先用旋风破坏盖放的万能地雷 阔剑式，恶魔召唤和双生精灵直接攻击 -/
theorem puzzle174_line :
    (puzzle174 4400).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle174_wins : (puzzle174 4400).Wins := by win_search

theorem puzzle174_lp4401 : ¬ (puzzle174 4401).Wins := by no_win_search

/-- 自己场上是攻击力相同的蓝宝石龙和双生精灵（都是 1900），对手盖放着万能地雷 阔剑式 -/
def widespreadRuinTie : State :=
  State.setup { monsters := [lusterDragon.toMonster, geminiElf.toMonster] } { spellTraps := [widespreadRuin.toSet] }

/-- 不先破坏万能地雷 阔剑式的话：恶魔召唤攻击时对手发动，攻击力最高的恶魔召唤被破坏，这次攻击结束。
攻击力相同的 2 只时，结算时由对手（发动的一方）选，只能选自己场上的怪兽：选没有攻击的蓝宝石龙的话攻击继续，
选攻击的双生精灵的话这次攻击结束 -/
theorem puzzle174_rules :
    ((puzzle174 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.battle.isSome, s.opp.lp, s.opp.grave.map (·.name))) =
      some (["双生精灵"], false, 8000, ["万能地雷 阔剑式"]) ∧
    (widespreadRuinTie.run [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, s.actor, (s.step (.choose (some (.monster .opp 0)))).isSome)) =
      some (true, .opp, false) ∧
    (widespreadRuinTie.run [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .pass, .pass,
      .choose (some (.monster .mine 0))]).map (fun t => (t.me.monsters.map (·.name), t.battle.isSome)) =
      some (["双生精灵"], true) ∧
    (widespreadRuinTie.run [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .pass, .pass,
      .choose (some (.monster .mine 1))]).map (fun t => (t.me.monsters.map (·.name), t.battle.isSome)) =
      some (["蓝宝石龙"], false) := by decide

/-! # 第五十三部分：从卡组送去墓地

「从卡组把 1 只怪兽送去墓地」（`Effect.dump`、`TrigEffect.dump`）：不取对象，卡组里有满足条件的卡才能发动
（ygopro 脚本 `target` 里的 `IsExistingMatchingCard(…,tp,LOCATION_DECK,0,1,nil)`），结算时才从卡组选
（`SelectMatchingCard`），送去墓地（`SendtoGrave(g,REASON_EFFECT)`）。

* 愚蠢的埋葬：怪兽；愚蠢的副葬：魔法·陷阱卡（这个卡名的卡 1 回合只能发动 1 张）；
* 终末之骑士：召唤·反转召唤·特殊召唤成功时可以发动，暗属性怪兽；龙骑兵团-军事官：通常召唤·特殊召唤成功时，
  3 星以下的龙族怪兽；机关傀儡-剪刀臂：通常召唤成功时，「机关傀儡」怪兽；
  堕天使 乌科巴克、星因士 天市右垣七：「1 回合只能使用 1 次」；
* 沙尘之骑士：反转时必发，地属性怪兽。 -/

/-! ## 残局 175：愚蠢的埋葬

手卡是愚蠢的埋葬和死者苏生，卡组是强欲之壶、黑魔术师（2500 攻）和青眼白龙（3000 攻）。对手场上没有卡。

愚蠢的埋葬把青眼白龙送去墓地，死者苏生把它特殊召唤，直接攻击：3000。送黑魔术师的话只有 2500。 -/

def puzzle175 (lp : Nat) : State :=
  State.setup { hand := [foolishBurial, monsterReborn], deck := [potOfGreed, darkMagician, blueEyesWhiteDragon] }
    { lp }

/-- 愚蠢的埋葬选卡组的青眼白龙，死者苏生特殊召唤它，直接攻击 -/
theorem puzzle175_line :
    (puzzle175 3000).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 2 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle175_wins : (puzzle175 3000).Wins := by win_search

theorem puzzle175_lp3001 : ¬ (puzzle175 3001).Wins := by no_win_search

/-- 结算到愚蠢的埋葬时停下来，由自己选（不能不选），只能选卡组的怪兽：强欲之壶选不到。
选的卡从卡组送去墓地，放在愚蠢的埋葬前面（愚蠢的埋葬结算完才送去墓地）。卡组里没有怪兽的话不能发动。
愚蠢的副葬选魔法·陷阱卡（黑魔术师选不到），发动之后这回合不能再发动同名卡 -/
theorem puzzle175_rules :
    ((puzzle175 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, s.actor, (s.step (.choose none)).isSome,
        (s.step (.choose (some (.deck 0 false)))).isSome, (s.step (.choose (some (.deck 1 false)))).isSome,
        (s.step (.choose (some (.deck 1 true)))).isSome)) =
      some (true, .mine, false, false, true, false) ∧
    ((puzzle175 8000).run [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
      (fun s => (s.me.deck.map (·.name), s.me.grave.map (·.name), s.me.hand.map (·.name))) =
      some (["强欲之壶", "青眼白龙"], ["黑魔术师", "愚蠢的埋葬"], ["死者苏生"]) ∧
    ((State.setup { hand := [foolishBurial], deck := [potOfGreed] } {}).step (.activate 0 none)).isSome = false ∧
    ((State.setup { hand := [foolishBurialGoods], deck := [darkMagician, potOfGreed] } {}).run
      [.activate 0 none, .pass, .pass]).map
      (fun s => ((s.step (.choose (some (.deck 0 false)))).isSome, (s.step (.choose (some (.deck 1 false)))).isSome)) =
      some (false, true) ∧
    ((State.setup { hand := [foolishBurialGoods], deck := [darkMagician, potOfGreed] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
      (fun s => (s.me.grave.map (·.name), s.me.locked)) = some (["强欲之壶", "愚蠢的副葬"], ["愚蠢的副葬"]) := by
  decide

end YuGiOh.Puzzles
