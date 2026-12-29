import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 176～200

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 176：终末之骑士

手卡是终末之骑士（1400 攻）和死者苏生，卡组是青眼白龙（光属性）、栗子球和黑魔术师（都是暗属性）。对手场上没有卡。

通常召唤终末之骑士，诱发效果把黑魔术师送去墓地，死者苏生特殊召唤它，两只怪兽直接攻击：1400 + 2500 = 3900。
青眼白龙不是暗属性，选不到。 -/

def puzzle176 (lp : Nat) : State :=
  State.setup { hand := [armageddonKnight, monsterReborn], deck := [blueEyesWhiteDragon, kuriboh, darkMagician] }
    { lp }

/-- 通常召唤终末之骑士，发动诱发效果，选黑魔术师；死者苏生特殊召唤黑魔术师，两只直接攻击 -/
theorem puzzle176_line :
    (puzzle176 3900).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 2 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle176_wins : (puzzle176 3900).Wins := by win_search

theorem puzzle176_lp3901 : ¬ (puzzle176 3901).Wins := by no_win_search

/-- 终末之骑士的效果是选发效果（可以不发动），结算时只能选暗属性怪兽（青眼白龙选不到）；卡组里没有暗属性怪兽的话
不能发动。机关傀儡-剪刀臂只在通常召唤成功时诱发：用死者苏生特殊召唤的话没有要处理的效果。
龙骑兵团-军事官特殊召唤成功时也诱发，只能选 3 星以下的龙族怪兽（青眼白龙 8 星，选不到；宝贝龙 3 星） -/
theorem puzzle176_rules :
    ((puzzle176 8000).run [.summon 0 []]).map
      (fun s => (s.pending.length, (s.step .pass).isSome, (s.step (.trigger 0 none)).isSome)) = some (1, true, true) ∧
    ((puzzle176 8000).run [.summon 0 [], .trigger 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, (s.step (.choose (some (.deck 0 false)))).isSome,
        (s.step (.choose (some (.deck 1 false)))).isSome)) = some (true, false, true) ∧
    ((State.setup { hand := [armageddonKnight], deck := [blueEyesWhiteDragon] } {}).run [.summon 0 []]).map
      (fun s => (s.step (.trigger 0 none)).isSome) = some false ∧
    ((State.setup
        { hand := [monsterReborn], grave := [gimmickPuppetScissorArms], deck := [gimmickPuppetHumptyDumpty] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.pending.length, s.me.monsters.map (·.name))) = some (0, ["机关傀儡-剪刀臂"]) ∧
    ((State.setup { hand := [gimmickPuppetScissorArms], deck := [gimmickPuppetHumptyDumpty] } {}).run
      [.summon 0 []]).map (fun s => (s.step (.trigger 0 none)).isSome) = some true ∧
    ((State.setup { hand := [monsterReborn], grave := [dragunityTribus], deck := [blueEyesWhiteDragon, babyDragon] }
      {}).run [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, (s.step (.choose (some (.deck 0 false)))).isSome,
        (s.step (.choose (some (.deck 1 false)))).isSome)) = some (true, false, true) := by decide

/-! ## 残局 177：沙尘之骑士

自己场上里侧守备表示的沙尘之骑士（1400 攻），手卡是死者苏生，卡组是黑魔术师（暗属性）、岩石巨兵（地属性，1300 攻）
和暗黑骑士 盖亚（地属性，2300 攻）。对手场上没有卡。

反转召唤沙尘之骑士，反转效果（必发）把暗黑骑士 盖亚送去墓地，死者苏生特殊召唤它，两只怪兽直接攻击：
1400 + 2300 = 3700。黑魔术师不是地属性，选不到。 -/

def puzzle177 (lp : Nat) : State :=
  State.setup
    { monsters := [dustKnight.toMonster .faceDown], hand := [monsterReborn],
      deck := [darkMagician, giantSoldierOfStone, gaiaTheFierceKnight] }
    { lp }

/-- 反转召唤沙尘之骑士，反转效果选暗黑骑士 盖亚；死者苏生特殊召唤它，两只直接攻击 -/
theorem puzzle177_line :
    (puzzle177 3700).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.deck 2 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle177_wins : (puzzle177 3700).Wins := by win_search

theorem puzzle177_lp3701 : ¬ (puzzle177 3701).Wins := by no_win_search

/-- 反转效果是必发效果（不能不发动），结算时必须选（不能不选），只能选地属性怪兽（黑魔术师选不到）。
卡组里没有地属性怪兽的话模型里不发动（ygopro 的脚本不检查，照样发动、什么都不送：见 `scripts/difftest/README.md`） -/
theorem puzzle177_rules :
    (puzzle177 8000).run [.changePosition 0, .pass] = none ∧
    ((puzzle177 8000).run [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, (s.step (.choose none)).isSome, (s.step (.choose (some (.deck 0 false)))).isSome,
        (s.step (.choose (some (.deck 1 false)))).isSome)) = some (true, false, false, true) ∧
    ((State.setup { monsters := [dustKnight.toMonster .faceDown], deck := [darkMagician] } {}).run
      [.changePosition 0]).map (fun s => ((s.step (.trigger 0 none)).isSome, (s.step .pass).isSome)) =
      some (false, true) := by decide

/-! # 第五十四部分：除外卡组最上面的卡、除外墓地的卡的代价

两种新的代价（`Cost`）：

* 「把自己卡组上面 10 张卡里侧表示除外」（`Cost.banishTop`，强欲而贪欲之壶）：不用选，自己卡组至少有 12 张卡
  才能发动（ygopro 脚本的代价：`GetFieldGroupCount(tp,LOCATION_DECK,0)>=12`，抽 2 张的卡也要留下）；
* 「把自己墓地 3 只「我我我」怪兽除外」（`Cost.banishGY`，我我我抽卡、偷偷靠近的黑暗、深海咏叹调、终结之始）：
  发动时选墓地的哪几张（`Action.activate` 的第三个参数，这时是墓地的编号；ygopro 是 `SelectMatchingCard` 之后
  `Remove(g,POS_FACEUP,REASON_COST)`）。终结之始还要自己墓地有 7 只以上暗属性怪兽（`need`）。
  这些都是通常魔法（只能作为连锁 1 发动），连锁上没有以墓地的卡为对象的环，墓地的卡离开不用换算对象的位置。

另外，检索、特殊召唤的模板现在也认「4 星的……怪兽」（正好那个等级）：偷偷靠近的黑暗、龙棋战术
（解放 2 只龙族怪兽，从卡组特殊召唤 1 只 8 星的龙族怪兽）。 -/

/-! ## 残局 178：强欲而贪欲之壶

手卡是强欲而贪欲之壶和强欲之壶，卡组 12 张：最上面是岩石巨兵（1300 攻）、宝贝龙（1200 攻），然后 8 张岩石巨兵，
最下面两张是暗黑之海龙兵（1800 攻）和宝贝龙。对手场上没有卡。

两张壶只能用一张：先用强欲之壶的话卡组只剩 10 张，强欲而贪欲之壶发动不了；先用强欲而贪欲之壶的话卡组空了，
强欲之壶发动不了。强欲而贪欲之壶除外上面 10 张，抽到暗黑之海龙兵：1800。强欲之壶只能抽到岩石巨兵：1300。 -/

def puzzle178 (lp : Nat) : State :=
  State.setup
    { hand := [potOfDesires, potOfGreed],
      deck := [giantSoldierOfStone, babyDragon, giantSoldierOfStone, giantSoldierOfStone, giantSoldierOfStone,
        giantSoldierOfStone, giantSoldierOfStone, giantSoldierOfStone, giantSoldierOfStone, giantSoldierOfStone,
        seaSerpentWarriorOfDarkness, babyDragon] }
    { lp }

/-- 强欲而贪欲之壶除外卡组上面 10 张、抽 2 张，召唤暗黑之海龙兵直接攻击 -/
theorem puzzle178_line :
    (puzzle178 1800).isLethal [.activate 0 none, .pass, .pass, .summon 1 [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle178_wins : (puzzle178 1800).Wins := by win_search

theorem puzzle178_lp1801 : ¬ (puzzle178 1801).Wins := by no_win_search

/-- 发动强欲而贪欲之壶时（代价）卡组最上面的 10 张卡就除外了，剩下的 2 张结算时抽；「1 回合只能发动 1 张」。
先用强欲之壶的话卡组只剩 10 张，不能发动（要 12 张）；卡组 11 张的时候也不能发动；
用了强欲而贪欲之壶之后卡组空了，强欲之壶也不能发动 -/
theorem puzzle178_rules :
    ((puzzle178 8000).step (.activate 0 none)).map
      (fun s => (s.me.deck.map (·.name), s.me.banished.length, s.chain.length)) =
      some (["暗黑之海龙兵", "宝贝龙"], 10, 1) ∧
    ((puzzle178 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.deck.length, s.me.locked, (s.step (.activate 0 none)).isSome)) =
      some (["强欲之壶", "暗黑之海龙兵", "宝贝龙"], 0, ["强欲而贪欲之壶"], false) ∧
    ((puzzle178 8000).run [.activate 1 none, .pass, .pass]).map
      (fun s => (s.me.deck.length, (s.step (.activate 0 none)).isSome)) = some (10, false) ∧
    ((puzzle178 8000).run [.activate 1 none, .pass, .pass, .activate 0 none]).isSome = false ∧
    ((puzzle178 8000).run [.activate 0 none, .pass, .pass, .activate 0 none]).isSome = false ∧
    ((State.setup { hand := [potOfDesires], deck := List.replicate 11 babyDragon } {}).run
      [.activate 0 none]).isSome = false := by decide

/-! ## 残局 179：我我我抽卡

手卡是我我我抽卡和死者苏生，墓地是我我我书记、黑魔术师（2500 攻）、我我我书记、我我我书记，
卡组是暗黑之海龙兵（1800 攻）和宝贝龙。对手场上没有卡。

我我我抽卡除外墓地的 3 只我我我书记（黑魔术师不是「我我我」怪兽，不能除外），抽 2 张；
死者苏生特殊召唤黑魔术师（现在是墓地的第 1 张），召唤暗黑之海龙兵，两只直接攻击：2500 + 1800 = 4300。 -/

def puzzle179 (lp : Nat) : State :=
  State.setup
    { hand := [gagagadraw, monsterReborn], grave := [gagagaClerk, darkMagician, gagagaClerk, gagagaClerk],
      deck := [seaSerpentWarriorOfDarkness, babyDragon] }
    { lp }

/-- 我我我抽卡除外墓地第 1、3、4 张（3 只我我我书记）；死者苏生特殊召唤黑魔术师，召唤暗黑之海龙兵，两只直接攻击 -/
theorem puzzle179_line :
    (puzzle179 4300).isLethal [.activate 0 none [0, 2, 3], .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass,
      .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle179_wins : (puzzle179 4300).Wins := by win_search

theorem puzzle179_lp4301 : ¬ (puzzle179 4301).Wins := by no_win_search

/-- 除外的正好是 3 只「我我我」怪兽（选了黑魔术师、只选 2 只都不行），发动时就从墓地除外了；
墓地里「我我我」怪兽不到 3 只的话不能发动。深海咏叹调：除外 1 只水属性怪兽（栗子球是暗属性），
结算时只能选 4 星以下的海龙族怪兽（海龙神 5 星），「1 回合只能发动 1 张」 -/
theorem puzzle179_rules :
    ((puzzle179 8000).run [.activate 0 none [0, 1, 2]]).isSome = false ∧
    ((puzzle179 8000).run [.activate 0 none [0, 2]]).isSome = false ∧
    ((puzzle179 8000).step (.activate 0 none [0, 2, 3])).map
      (fun s => (s.me.grave.map (·.name), s.me.banished.map (·.name))) =
      some (["黑魔术师"], ["我我我书记", "我我我书记", "我我我书记"]) ∧
    ((State.setup
        { hand := [gagagadraw], grave := [gagagaClerk, darkMagician, gagagaClerk],
          deck := [babyDragon, babyDragon] } {}).run [.activate 0 none [0, 2]]).isSome = false ∧
    ((State.setup
        { hand := [deepSeaAria, deepSeaAria], grave := [seaSerpentWarriorOfDarkness, kuriboh],
          deck := [kairyuShin, seaSerpentWarriorOfDarkness] } {}).run [.activate 0 none [1]]).isSome = false ∧
    ((State.setup
        { hand := [deepSeaAria, deepSeaAria], grave := [seaSerpentWarriorOfDarkness, kuriboh],
          deck := [kairyuShin, seaSerpentWarriorOfDarkness] } {}).run [.activate 0 none [0], .pass, .pass]).map
      (fun s => ((s.step (.choose (some (.deck 0 false)))).isSome, (s.step (.choose (some (.deck 1 false)))).isSome,
        s.me.locked)) = some (false, true, ["深海咏叹调"]) ∧
    ((State.setup
        { hand := [deepSeaAria, deepSeaAria], grave := [seaSerpentWarriorOfDarkness, kuriboh],
          deck := [kairyuShin, seaSerpentWarriorOfDarkness] } {}).run
      [.activate 0 none [0], .pass, .pass, .choose (some (.deck 0 false))]).isSome = false := by decide

/-! ## 残局 180：偷偷靠近的黑暗

手卡是偷偷靠近的黑暗和死者苏生，墓地是栗子球、黑魔术师（2500 攻）、栗子球（都是暗属性），
卡组是黑魔术师（7 星）和恶魔士兵（4 星暗属性，1900 攻）。对手场上没有卡。

偷偷靠近的黑暗除外 2 只栗子球（留下黑魔术师），检索恶魔士兵；死者苏生特殊召唤黑魔术师，召唤恶魔士兵，
两只直接攻击：2500 + 1900 = 4400。除外了黑魔术师的话死者苏生只能特殊召唤栗子球（300 攻）。 -/

def puzzle180 (lp : Nat) : State :=
  State.setup
    { hand := [creepingDarkness, monsterReborn], grave := [kuriboh, darkMagician, kuriboh],
      deck := [darkMagician, archfiendSoldier] }
    { lp }

/-- 偷偷靠近的黑暗除外墓地第 1、3 张（2 只栗子球），选卡组的恶魔士兵；死者苏生特殊召唤黑魔术师，
召唤恶魔士兵，两只直接攻击 -/
theorem puzzle180_line :
    (puzzle180 4400).isLethal [.activate 0 none [0, 2], .pass, .pass, .choose (some (.deck 1 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle180_wins : (puzzle180 4400).Wins := by win_search

theorem puzzle180_lp4401 : ¬ (puzzle180 4401).Wins := by no_win_search

/-- 除外的是 2 只暗属性怪兽（青眼白龙是光属性），结算时只能选 4 星的暗属性怪兽（黑魔术师 7 星）。
终结之始：自己墓地有 7 只以上暗属性怪兽才能发动（只有 6 只的话，即使能除外 5 只也不行），除外 5 只，抽 3 张；
卡组不到 3 张的话不能发动 -/
theorem puzzle180_rules :
    ((puzzle180 8000).run [.activate 0 none [0, 2], .pass, .pass]).map
      (fun s => (s.me.grave.map (·.name), s.me.banished.map (·.name), (s.step (.choose (some (.deck 0 false)))).isSome,
        (s.step (.choose (some (.deck 1 false)))).isSome)) =
      some (["黑魔术师"], ["栗子球", "栗子球"], false, true) ∧
    ((puzzle180 8000).run [.activate 0 none [0, 2], .pass, .pass, .choose (some (.deck 0 false))]).isSome = false ∧
    ((State.setup
        { hand := [creepingDarkness], grave := [kuriboh, blueEyesWhiteDragon, darkMagician],
          deck := [archfiendSoldier] } {}).run [.activate 0 none [0, 1]]).isSome = false ∧
    ((State.setup
        { hand := [theBeginningOfTheEnd],
          grave := [kuriboh, darkMagician, kuriboh, kuriboh, kuriboh, kuriboh, archfiendSoldier],
          deck := [babyDragon, babyDragon, babyDragon] } {}).run [.activate 0 none [0, 2, 3, 4, 5], .pass, .pass]).map
      (fun s => (s.me.grave.map (·.name), s.me.hand.length)) = some (["黑魔术师", "恶魔士兵", "终结之始"], 3) ∧
    ((State.setup
        { hand := [theBeginningOfTheEnd],
          grave := [kuriboh, darkMagician, kuriboh, kuriboh, kuriboh, kuriboh, giantSoldierOfStone],
          deck := [babyDragon, babyDragon, babyDragon] } {}).run [.activate 0 none [0, 2, 3, 4, 5]]).isSome = false ∧
    ((State.setup
        { hand := [theBeginningOfTheEnd],
          grave := [kuriboh, darkMagician, kuriboh, kuriboh, kuriboh, kuriboh, archfiendSoldier],
          deck := [babyDragon, babyDragon] } {}).run [.activate 0 none [0, 2, 3, 4, 5]]).isSome = false := by decide

/-! ## 残局 181：龙棋战术

自己场上表侧攻击表示的宝贝龙（1200 攻）和里侧守备表示的宝贝龙，手卡是龙棋战术，卡组是真红眼黑龙（7 星）和
青眼白龙（8 星，3000 攻）。对手场上没有卡。

两只宝贝龙攻击（里侧的要先反转召唤）只有 2400。龙棋战术解放两只宝贝龙（里侧的也可以），从卡组特殊召唤青眼白龙，
直接攻击：3000。真红眼黑龙不是 8 星，选不到。 -/

def puzzle181 (lp : Nat) : State :=
  State.setup
    { monsters := [babyDragon.toMonster, babyDragon.toMonster .faceDown], hand := [dragonicTactics],
      deck := [redEyesBlackDragon, blueEyesWhiteDragon] }
    { lp }

/-- 龙棋战术解放两只宝贝龙，选卡组的青眼白龙特殊召唤，直接攻击 -/
theorem puzzle181_line :
    (puzzle181 3000).isLethal [.activate 0 none [0, 1], .pass, .pass, .choose (some (.deck 1 false)), .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle181_wins : (puzzle181 3000).Wins := by win_search

theorem puzzle181_lp3001 : ¬ (puzzle181 3001).Wins := by no_win_search

/-- 解放的两只送去墓地，结算时只能选 8 星的龙族怪兽（真红眼黑龙 7 星）；解放的要都是龙族（岩石巨兵是岩石族），
卡组里没有 8 星的龙族怪兽的话不能发动 -/
theorem puzzle181_rules :
    ((puzzle181 8000).run [.activate 0 none [0, 1], .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.grave.map (·.name), (s.step (.choose (some (.deck 0 false)))).isSome,
        (s.step (.choose (some (.deck 1 false)))).isSome)) =
      some ([], ["宝贝龙", "宝贝龙"], false, true) ∧
    ((puzzle181 8000).run [.activate 0 none [0, 1], .pass, .pass, .choose (some (.deck 0 false))]).isSome = false ∧
    ((State.setup
        { monsters := [babyDragon.toMonster, giantSoldierOfStone.toMonster], hand := [dragonicTactics],
          deck := [blueEyesWhiteDragon] } {}).run [.activate 0 none [0, 1]]).isSome = false ∧
    ((State.setup
        { monsters := [babyDragon.toMonster, babyDragon.toMonster], hand := [dragonicTactics],
          deck := [redEyesBlackDragon] } {}).run [.activate 0 none [0, 1]]).isSome = false := by decide

/-! # 第五十五部分：破坏了的话抽卡、按破坏的怪兽数给与伤害，代价是解放怪兽的破坏

* 「那张卡破坏，破坏了的话抽 1 张」（`Effect.destroyCard` 的第三个参数，鱼弹突击、粗人对刺）：自己卡组没有卡的话
  不能发动（ygopro 脚本的 `IsPlayerCanDraw(tp,1)`）；对象在结算前已经离场的话什么都不做，也不抽卡。
* 「破坏，给与对方破坏的怪兽数量 × 300 的伤害」（`Effect.destroyMonsters` 的 `burn`，雷轰）：里侧表示的怪兽、
  衍生物也算；「送去墓地的水属性怪兽数量 × 500」（`grave`，冰晶）不算衍生物和灵摆怪兽（它们不去墓地）。
  冰晶只破坏表侧表示的水属性怪兽（ygopro 脚本的 `IsFaceup() and IsAttribute(ATTRIBUTE_WATER)`），自己的也破坏。
* 代价是解放怪兽、以场上的卡为对象的魔法陷阱卡（弩弓部队、电脑网交叉清除、威风妖怪旋风、威风妖怪龙卷，还有上面两张）：
  先解放再选对象，对象的编号是解放之后的局面里的（发动的卡、解放的怪兽、装备在它上面的卡都不能选；
  ygopro 脚本的 `desfilter` 也排除它们）。威风妖怪旋风、龙卷要解放「风属性的魔法师族」怪兽，两个条件都要满足。 -/

/-! ## 残局 182：雷轰

自己场上有巨斧袭击者（1700 攻），手卡是替罪羊（速攻魔法：4 只衍生物）和雷轰（通常魔法：破坏自己场上的所有怪兽，
每只给与对方 300 伤害）。对手场上没有卡。

巨斧袭击者直接攻击：1700。主要阶段 2 发动替罪羊，再发动雷轰破坏自己场上的 5 只怪兽：5 × 300 = 1500，一共 3200。
在主要阶段 1 就用雷轰的话巨斧袭击者没法攻击了，只有 1500。 -/

def puzzle182 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [scapegoat, thunderCrash] } { lp }

/-- 巨斧袭击者直接攻击，主要阶段 2 发动替罪羊和雷轰 -/
theorem puzzle182_line :
    (puzzle182 3200).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .toMain2,
      .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass] = true := by decide

theorem puzzle182_wins : (puzzle182 3200).Wins := by win_search

theorem puzzle182_lp3201 : ¬ (puzzle182 3201).Wins := by no_win_search

/-- 衍生物也算被破坏的怪兽（不进墓地）；里侧表示的怪兽也破坏、也算。雷轰要自己场上有怪兽才能发动
（只有对手场上有怪兽不行），是通常魔法，战斗阶段不能发动 -/
theorem puzzle182_rules :
    ((puzzle182 8000).run [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.monsters.length, s.me.grave.map (·.name))) =
      some (6500, 0, ["替罪羊", "巨斧袭击者", "雷轰"]) ∧
    ((State.setup { monsters := [kuriboh.toMonster .faceDown, axeRaider.toMonster], hand := [thunderCrash] } {}).run
      [.activate 0 none, .pass, .pass]).map (fun s => (s.opp.lp, s.me.grave.map (·.name))) =
      some (7400, ["栗子球", "巨斧袭击者", "雷轰"]) ∧
    ((State.setup { hand := [thunderCrash] } { monsters := [axeRaider.toMonster] }).run
      [.activate 0 none]).isSome = false ∧
    ((puzzle182 8000).run [.toBattle, .pass, .pass, .activate 1 none]).isSome = false := by decide

/-! ## 残局 183：冰晶

自己场上有大白鲨（水属性，1600 攻）和巨斧袭击者（地属性，1700 攻），盖放着冰晶（通常陷阱：破坏场上所有表侧表示的
水属性怪兽，每只送去墓地的给与对方 500 伤害）。对手场上有表侧攻击表示的要塞鲸（水属性，2350 攻）和
海原的女战士（水属性，1300 攻）。

冰晶连自己的大白鲨一起破坏：3 × 500 = 1500；巨斧袭击者直接攻击：1700，一共 3200。
先用大白鲨攻击海原的女战士（300）再发动冰晶的话只破坏 2 只（1000），一共 3000。 -/

def puzzle183 (lp : Nat) : State :=
  State.setup { monsters := [greatWhite.toMonster, axeRaider.toMonster], spellTraps := [diamondDust.toSet] }
    { lp, monsters := [fortressWhale.toMonster, amazonOfTheSeas.toMonster] }

/-- 发动冰晶破坏 3 只水属性怪兽，巨斧袭击者直接攻击 -/
theorem puzzle183_line :
    (puzzle183 3200).isLethal [.activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass] = true := by decide

theorem puzzle183_wins : (puzzle183 3200).Wins := by win_search

theorem puzzle183_lp3201 : ¬ (puzzle183 3201).Wins := by no_win_search

/-- 双方的水属性怪兽都破坏；里侧表示的水属性怪兽不破坏，场上没有表侧表示的水属性怪兽的话不能发动 -/
theorem puzzle183_rules :
    ((puzzle183 8000).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.monsters.map (·.name), s.opp.grave.map (·.name))) =
      some (6500, ["巨斧袭击者"], ["要塞鲸", "海原的女战士"]) ∧
    ((State.setup { monsters := [axeRaider.toMonster], spellTraps := [diamondDust.toSet] }
        { monsters := [amazonOfTheSeas.toMonster .faceDown, fortressWhale.toMonster] }).run
      [.activateSet 0 none, .pass, .pass]).map (fun s => (s.opp.lp, s.opp.monsters.map (·.name))) =
      some (7500, ["海原的女战士"]) ∧
    ((State.setup { monsters := [axeRaider.toMonster], spellTraps := [diamondDust.toSet] }
        { monsters := [amazonOfTheSeas.toMonster .faceDown] }).run [.activateSet 0 none]).isSome = false := by decide

/-! ## 残局 184：粗人对刺

自己场上有精灵剑士（战士族，1400 攻）和青眼白龙（龙族，3000 攻），盖放着粗人对刺（通常陷阱：解放 1 只战士族怪兽，
以场上 1 张卡为对象，那张卡破坏，破坏了的话抽 1 张），卡组是火球（500 伤害）。对手场上盖放着神圣防护罩 -反射镜力-。

攻击的话对手发动反射镜力，两只都破坏。粗人对刺解放精灵剑士（青眼白龙不是战士族）破坏反射镜力，抽到火球：
青眼白龙直接攻击 3000，火球 500，一共 3500。 -/

def puzzle184 (lp : Nat) : State :=
  State.setup
    { monsters := [celticGuardian.toMonster, blueEyesWhiteDragon.toMonster], spellTraps := [expendableDai.toSet],
      deck := [hinotama] }
    { lp, spellTraps := [mirrorForce.toSet] }

/-- 粗人对刺解放精灵剑士、破坏反射镜力，发动抽到的火球，青眼白龙直接攻击 -/
theorem puzzle184_line :
    (puzzle184 3500).isLethal [.activateSet 0 (some (.spellTrap .opp 0)) [0], .pass, .pass, .activate 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle184_wins : (puzzle184 3500).Wins := by win_search

theorem puzzle184_lp3501 : ¬ (puzzle184 3501).Wins := by no_win_search

/-- 解放的要是战士族；卡组没有卡的话不能发动。对象的编号是解放之后的局面里的：解放精灵剑士之后自己场上的第 0 只是
青眼白龙。对象在结算前离场的话不抽卡：对手连锁发动火灵术-「红」解放了作为对象的火炎木人18。
鱼弹突击（解放 1 只鱼族怪兽）一样：解放大白鲨、以自己的魔法陷阱区的第 0 张为对象，那是反射镜力（鱼弹突击自己已经不算）。
精灵剑士攻击、粗人对刺把它解放的话，青眼白龙变成了守备表示时对手不能发动反射镜力（没有攻击表示的怪兽可以破坏），
青眼白龙是攻击表示的话可以 -/
theorem puzzle184_rules :
    ((puzzle184 8000).run [.activateSet 0 (some (.spellTrap .opp 0)) [1]]).isSome = false ∧
    ((State.setup { monsters := [celticGuardian.toMonster], spellTraps := [expendableDai.toSet] }
        { spellTraps := [mirrorForce.toSet] }).run [.activateSet 0 (some (.spellTrap .opp 0)) [0]]).isSome = false ∧
    ((puzzle184 8000).run [.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.monsters.length, s.me.grave.map (·.name))) =
      some (["火球"], 0, ["精灵剑士", "青眼白龙", "粗人对刺"]) ∧
    ((State.setup { monsters := [celticGuardian.toMonster], spellTraps := [expendableDai.toSet], deck := [hinotama] }
        { monsters := [blazingInpachi.toMonster], spellTraps := [spiritualFireArtKurenai.toSet] }).run
      [.activateSet 0 (some (.monster .opp 0)) [0], .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.hand.length, s.me.deck.length, s.me.lp)) = some (0, 1, 6150) ∧
    ((State.setup
        { monsters := [greatWhite.toMonster], spellTraps := [fishDepthCharge.toSet, mirrorForce.toSet],
          deck := [hinotama] } {}).run [.activateSet 0 (some (.spellTrap .mine 0)) [0], .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.spellTraps.length, s.me.grave.map (·.name))) =
      some (["火球"], 0, ["大白鲨", "神圣防护罩 -反射镜力-", "鱼弹突击"]) ∧
    ((puzzle184 8000).run [.changePosition 1, .toBattle, .pass, .pass, .attack 0 none,
      .activateSet 0 (some (.monster .mine 0)) [0], .activateSet 0 none]).isSome = false ∧
    ((puzzle184 8000).run [.toBattle, .pass, .pass, .attack 0 none, .activateSet 0 (some (.monster .mine 0)) [0],
      .activateSet 0 none]).isSome = true := by decide +kernel

/-! ## 残局 185：弩弓部队

自己场上有里侧守备表示的栗子球和黑魔术师（2500 攻），盖放着弩弓部队（通常陷阱：解放 1 只怪兽，以对方场上 1 张卡为对象，
那张卡破坏）。对手场上盖放着魔法筒。

黑魔术师攻击的话对手发动魔法筒。弩弓部队解放里侧表示的栗子球（里侧的也可以），破坏魔法筒，黑魔术师直接攻击：2500。
把栗子球反转召唤、两只都攻击的话对手用魔法筒挡住黑魔术师，只有 300。 -/

def puzzle185 (lp : Nat) : State :=
  State.setup
    { monsters := [kuriboh.toMonster .faceDown, darkMagician.toMonster], spellTraps := [ballistaSquad.toSet] }
    { lp, spellTraps := [magicCylinder.toSet] }

/-- 弩弓部队解放里侧表示的栗子球、破坏魔法筒，黑魔术师直接攻击 -/
theorem puzzle185_line :
    (puzzle185 2500).isLethal [.activateSet 0 (some (.spellTrap .opp 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle185_wins : (puzzle185 2500).Wins := by win_search

theorem puzzle185_lp2501 : ¬ (puzzle185 2501).Wins := by no_win_search

/-- 弩弓部队只能以对方场上的卡为对象。电脑网交叉清除（速攻魔法）：解放的要是电子界族（黑魔术师不行），
解放骑狮机兽之后自己场上的第 0 只是黑魔术师 -/
theorem puzzle185_rules :
    ((puzzle185 8000).run [.activateSet 0 (some (.monster .mine 0)) [1]]).isSome = false ∧
    ((State.setup { monsters := [leotron.toMonster, darkMagician.toMonster], hand := [cynetCrosswipe] } {}).run
      [.activate 0 (some (.monster .mine 0)) [1]]).isSome = false ∧
    ((State.setup { monsters := [leotron.toMonster, darkMagician.toMonster], hand := [cynetCrosswipe] } {}).run
      [.activate 0 (some (.monster .mine 0)) [0], .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map (·.name))) =
      some (0, ["骑狮机兽", "黑魔术师", "电脑网交叉清除"]) := by decide

/-! ## 残局 186：威风妖怪旋风

自己场上有霞之谷的看守者（风属性魔法师族，1500 攻）和暗黑骑士 盖亚（2300 攻），手卡是威风妖怪旋风（速攻魔法：
解放 1 只风属性魔法师族怪兽，以对方场上 1 只怪兽为对象，那只怪兽破坏）。对手场上有表侧攻击表示的食人玩偶（1200 攻）
和守备表示的千年盾（3000 守）。

霞之谷的看守者攻击食人玩偶（300），然后在战斗阶段发动威风妖怪旋风解放它、破坏千年盾，盖亚直接攻击：2300，一共 2600。
先发动威风妖怪旋风的话，盖亚只能攻击食人玩偶：1100。 -/

def puzzle186 (lp : Nat) : State :=
  State.setup { monsters := [mistValleyWatcher.toMonster, gaiaTheFierceKnight.toMonster], hand := [majespecterCyclone] }
    { lp, monsters := [stuffedAnimal.toMonster, millenniumShield.toMonster .defense] }

/-- 霞之谷的看守者攻击食人玩偶，再发动威风妖怪旋风解放它、破坏千年盾，盖亚直接攻击 -/
theorem puzzle186_line :
    (puzzle186 2600).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activate 0 (some (.monster .opp 0)) [0], .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle186_wins : (puzzle186 2600).Wins := by win_search

theorem puzzle186_lp2601 : ¬ (puzzle186 2601).Wins := by no_win_search

/-- 解放的要是风属性的魔法师族：飞鱼（风属性鱼族）、黑魔术师（暗属性魔法师族）都不行；
对象只能是对方场上的怪兽（自己的怪兽、对方的魔法陷阱卡都不行）。威风妖怪龙卷（通常陷阱）把对象除外，不进墓地 -/
theorem puzzle186_rules :
    ((State.setup { monsters := [flyingFish.toMonster, darkMagician.toMonster], hand := [majespecterCyclone] }
        { monsters := [axeRaider.toMonster] }).run [.activate 0 (some (.monster .opp 0)) [0]]).isSome = false ∧
    ((State.setup { monsters := [flyingFish.toMonster, darkMagician.toMonster], hand := [majespecterCyclone] }
        { monsters := [axeRaider.toMonster] }).run [.activate 0 (some (.monster .opp 0)) [1]]).isSome = false ∧
    ((State.setup { monsters := [mistValleyWatcher.toMonster, darkMagician.toMonster], hand := [majespecterCyclone] }
        { monsters := [axeRaider.toMonster], spellTraps := [mirrorForce.toSet] }).run
      [.activate 0 (some (.monster .mine 0)) [0]]).isSome = false ∧
    ((State.setup { monsters := [mistValleyWatcher.toMonster, darkMagician.toMonster], hand := [majespecterCyclone] }
        { monsters := [axeRaider.toMonster], spellTraps := [mirrorForce.toSet] }).run
      [.activate 0 (some (.spellTrap .opp 0)) [0]]).isSome = false ∧
    ((State.setup { monsters := [mistValleyWatcher.toMonster], spellTraps := [majespecterTornado.toSet] }
        { monsters := [millenniumShield.toMonster .defense] }).run
      [.activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass]).map
      (fun s => (s.opp.banished.map (·.name), s.opp.grave.length, s.me.grave.map (·.name))) =
      some (["千年盾"], 0, ["霞之谷的看守者", "威风妖怪龙卷"]) := by decide

/-! ## 残局 187：二重旋风

自己场上有黑魔术师（2500 攻）、暗黑骑士 盖亚（2300 攻）和表侧表示的超重力网（永续陷阱：场上 4 星以上的怪兽
不能攻击），手卡是二重旋风（速攻魔法：以自己场上 1 张魔法·陷阱卡和对方场上 1 张魔法·陷阱卡为对象，那些卡破坏）。
对手场上盖放着神圣防护罩 -反射镜力-。

二重旋风破坏自己的超重力网和对手的反射镜力，两只怪兽直接攻击：4800。 -/

def puzzle187 (lp : Nat) : State :=
  State.setup
    { monsters := [darkMagician.toMonster, gaiaTheFierceKnight.toMonster], spellTraps := [gravityBind.toFaceUp],
      hand := [doubleCyclone] }
    { lp, spellTraps := [mirrorForce.toSet] }

/-- 二重旋风破坏超重力网和反射镜力，两只怪兽直接攻击 -/
theorem puzzle187_line :
    (puzzle187 4800).isLethal [.activate 0 (some (.cards [⟨.mine, false, 0⟩, ⟨.opp, false, 0⟩])) [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle187_wins : (puzzle187 4800).Wins := by win_search

theorem puzzle187_lp4801 : ¬ (puzzle187 4801).Wins := by no_win_search

/-- 第一个对象是自己的魔法·陷阱卡、第二个是对方的：以自己的怪兽为对象、顺序反过来、只选对方的 1 张都不行；
自己场上没有别的魔法·陷阱卡的话不能发动。结算之后两张都进了墓地 -/
theorem puzzle187_rules :
    ((puzzle187 8000).run [.activate 0 (some (.cards [⟨.mine, false, 0⟩, ⟨.opp, false, 0⟩])) [], .pass, .pass]).map
      (fun s => (s.me.grave.map (·.name), s.opp.grave.map (·.name))) =
      some (["超重力网", "二重旋风"], ["神圣防护罩 -反射镜力-"]) ∧
    ((puzzle187 8000).run [.activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.opp, false, 0⟩])) []]).isSome = false ∧
    ((puzzle187 8000).run [.activate 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.mine, false, 0⟩])) []]).isSome = false ∧
    ((puzzle187 8000).run [.activate 0 (some (.cards [⟨.opp, false, 0⟩])) []]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], hand := [doubleCyclone] }
        { spellTraps := [mirrorForce.toSet] }).run
      [.activate 0 (some (.cards [⟨.mine, false, 0⟩, ⟨.opp, false, 0⟩])) []]).isSome = false := by decide +kernel

/-! ## 残局 188：超兽的咆哮

自己场上有精灵剑士（1400 攻）和青眼白龙（3000 攻），手卡是超兽的咆哮（速攻魔法：以自己场上 1 只怪兽和对方场上
1 张卡为对象，那些卡破坏；这个卡名的卡 1 回合只能发动 1 张）。对手场上有表侧攻击表示的食人玩偶（1200 攻）和
守备表示的千年盾（3000 守）。

精灵剑士攻击食人玩偶（200），然后在战斗阶段发动超兽的咆哮破坏精灵剑士和千年盾，青眼白龙直接攻击：3000，
一共 3200。先发动的话青眼白龙只能攻击食人玩偶：1800。 -/

def puzzle188 (lp : Nat) : State :=
  State.setup
    { monsters := [celticGuardian.toMonster, blueEyesWhiteDragon.toMonster], hand := [finalBringerOfTheEndTimes] }
    { lp, monsters := [stuffedAnimal.toMonster, millenniumShield.toMonster .defense] }

/-- 精灵剑士攻击食人玩偶，超兽的咆哮破坏精灵剑士和千年盾，青眼白龙直接攻击 -/
theorem puzzle188_line :
    (puzzle188 3200).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.opp, true, 0⟩])) [], .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle188_wins : (puzzle188 3200).Wins := by win_search

theorem puzzle188_lp3201 : ¬ (puzzle188 3201).Wins := by no_win_search

/-- 两个对象都是对方的、都是自己的都不行；这个卡名的卡 1 回合只能发动 1 张：第一张结算之后第二张不能发动 -/
theorem puzzle188_rules :
    ((puzzle188 8000).run [.activate 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩])) []]).isSome = false ∧
    ((puzzle188 8000).run [.activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.mine, true, 1⟩])) []]).isSome = false ∧
    ((State.setup
        { monsters := [celticGuardian.toMonster, blueEyesWhiteDragon.toMonster],
          hand := [finalBringerOfTheEndTimes, finalBringerOfTheEndTimes] }
        { monsters := [stuffedAnimal.toMonster, millenniumShield.toMonster .defense] }).run
      [.activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.opp, true, 0⟩])) [], .pass, .pass,
       .activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.opp, true, 0⟩])) []]).isSome = false := by decide +kernel

/-! ## 残局 189：神鸟攻击

自己场上有鹰身女郎（鸟兽族，1300 攻）和黑魔术师（2500 攻），盖放着神鸟攻击（通常陷阱：解放自己场上 1 只鸟兽族怪兽，
以场上 2 张卡为对象，那些卡破坏）。对手场上有守备表示的千年盾（3000 守），盖放着魔法筒。

神鸟攻击解放鹰身女郎，破坏千年盾和魔法筒，黑魔术师直接攻击：2500。 -/

def puzzle189 (lp : Nat) : State :=
  State.setup { monsters := [harpieLady.toMonster, darkMagician.toMonster], spellTraps := [icarusAttack.toSet] }
    { lp, monsters := [millenniumShield.toMonster .defense], spellTraps := [magicCylinder.toSet] }

/-- 神鸟攻击解放鹰身女郎，破坏千年盾和魔法筒，黑魔术师直接攻击 -/
theorem puzzle189_line :
    (puzzle189 2500).isLethal [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])) [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle189_wins : (puzzle189 2500).Wins := by win_search

theorem puzzle189_lp2501 : ¬ (puzzle189 2501).Wins := by no_win_search

/-- 两张盖放的崩界的守护龙（通常陷阱：解放自己场上 1 只龙族怪兽，以场上 2 张卡为对象，那些卡破坏；
这个卡名的卡 1 回合只能发动 1 张） -/
def guardragonField : State :=
  State.setup
    { monsters := [blueEyesWhiteDragon.toMonster, blueEyesWhiteDragon.toMonster, darkMagician.toMonster],
      spellTraps := [guardragonCataclysm.toSet, guardragonCataclysm.toSet] }
    { monsters := [millenniumShield.toMonster .defense, stuffedAnimal.toMonster],
      spellTraps := [magicCylinder.toSet, mirrorForce.toSet] }

/-- 神鸟攻击解放的要是鸟兽族（黑魔术师不行），对象要正好 2 张。崩界的守护龙解放的要是龙族（黑魔术师不行），
对象的编号是解放之后的；第一张结算之后，第二张不能发动 -/
theorem puzzle189_rules :
    ((puzzle189 8000).run [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])) [1]]).isSome = false ∧
    ((puzzle189 8000).run [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩])) [0]]).isSome = false ∧
    (guardragonField.run [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])) [2]]).isSome = false ∧
    (guardragonField.run [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])) [0], .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.map (·.name), s.opp.spellTraps.length)) =
      some (["青眼白龙", "黑魔术师"], ["食人玩偶"], 1) ∧
    (guardragonField.run [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])) [0], .pass, .pass,
      .activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])) [0]]).isSome = false := by decide +kernel

/-! ## 残局 190：双龙卷

自己场上有黑魔术师（2500 攻），手卡是双龙卷（速攻魔法：丢弃 1 张手卡，以场上最多 2 张魔法·陷阱卡为对象，
那些卡破坏）和火球（通常魔法：给与对方 500 伤害）。对手场上盖放着神圣防护罩 -反射镜力- 和魔法筒。

把火球作为代价丢弃，双龙卷破坏两张陷阱卡，黑魔术师直接攻击：2500。用火球的话只有 500。 -/

def puzzle190 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [twinTwisters, hinotama] }
    { lp, spellTraps := [mirrorForce.toSet, magicCylinder.toSet] }

/-- 丢弃火球，双龙卷破坏反射镜力和魔法筒，黑魔术师直接攻击 -/
theorem puzzle190_line :
    (puzzle190 2500).isLethal [.activate 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩])) [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle190_wins : (puzzle190 2500).Wins := by win_search

theorem puzzle190_lp2501 : ¬ (puzzle190 2501).Wins := by no_win_search

/-- 只选 1 张也可以；两张的顺序反过来不算另一种选法；不能以怪兽为对象；要丢弃 1 张手卡
（先用了火球就没有可以丢弃的手卡了） -/
theorem puzzle190_rules :
    ((puzzle190 8000).run [.activate 0 (some (.cards [⟨.opp, false, 1⟩])) [0], .pass, .pass]).map
      (fun s => (s.me.grave.map (·.name), s.opp.grave.map (·.name))) =
      some (["火球", "双龙卷"], ["魔法筒"]) ∧
    ((puzzle190 8000).run [.activate 0 (some (.cards [⟨.opp, false, 1⟩, ⟨.opp, false, 0⟩])) [0]]).isSome = false ∧
    ((puzzle190 8000).run [.activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.opp, false, 0⟩])) [0]]).isSome = false ∧
    ((puzzle190 8000).run [.activate 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩])) []]).isSome = false ∧
    ((puzzle190 8000).run [.activate 1 none [], .pass, .pass,
      .activate 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩])) []]).isSome = false := by
  decide +kernel

/-! ## 残局 191：沙尘之大风暴

自己手卡是两张火球（给与对方 500 伤害），盖放着沙尘之大风暴（通常陷阱：以场上最多 2 张魔法·陷阱卡为对象，
那些卡破坏；这张卡发动的回合，自己不能进行战斗阶段）。对手手卡有两张卡，盖放着两张魔法干扰阵（反击陷阱：
丢弃 1 张手卡，魔法卡的发动无效并破坏）。

沙尘之大风暴破坏两张魔法干扰阵，两张火球：1000。不发动的话两张火球都会被无效，只破坏 1 张的话只有 500。 -/

def puzzle191 (lp : Nat) : State :=
  State.setup { hand := [hinotama, hinotama], spellTraps := [heavyStormDuster.toSet] }
    { lp, hand := [kuriboh, kuriboh], spellTraps := [magicJammer.toSet, magicJammer.toSet] }

/-- 沙尘之大风暴破坏两张魔法干扰阵，再发动两张火球 -/
theorem puzzle191_line :
    (puzzle191 1000).isLethal [.activateSet 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩])) [], .pass, .pass,
      .activate 0 none [], .pass, .pass, .activate 0 none [], .pass, .pass] = true := by decide +kernel

theorem puzzle191_wins : (puzzle191 1000).Wins := by win_search

theorem puzzle191_lp1001 : ¬ (puzzle191 1001).Wins := by no_win_search

/-- 发动之后这回合不能进入战斗阶段；盖放的卡不能以自己为对象；进行过战斗阶段的话不能发动
（没进行过的话可以） -/
theorem puzzle191_rules :
    ((puzzle191 8000).run [.activateSet 0 (some (.cards [⟨.opp, false, 0⟩])) [], .pass, .pass, .toBattle]).isSome =
      false ∧
    ((puzzle191 8000).run [.activateSet 0 (some (.cards [⟨.mine, false, 0⟩])) []]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], spellTraps := [heavyStormDuster.toSet] }
        { spellTraps := [magicJammer.toSet] }).run
      [.toBattle, .pass, .pass, .toMain2, .activateSet 0 (some (.cards [⟨.opp, false, 0⟩])) []]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], spellTraps := [heavyStormDuster.toSet] }
        { spellTraps := [magicJammer.toSet] }).run
      [.activateSet 0 (some (.cards [⟨.opp, false, 0⟩])) []]).isSome = true := by
  decide +kernel

/-! ## 残局 192：死亡流星

自己场上有黑魔术师（2500 攻），手卡是死亡流星（通常魔法：对方基本分比 3000 多的场合才能发动，给与对方 1000 伤害）。
对手场上没有卡。

先发动死亡流星（对方 3500，比 3000 多），再直接攻击：3500。先攻击的话对方只剩 1000，主要阶段 2 就发动不了死亡流星了。
对方的基本分是 3000 的话反而赢不了：死亡流星发动不了，只有直接攻击的 2500（2500 以下又能赢）。 -/

def puzzle192 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [meteorOfDestruction] } { lp }

/-- 死亡流星给与 1000 伤害，黑魔术师直接攻击 -/
theorem puzzle192_line :
    (puzzle192 3500).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle192_wins : (puzzle192 3500).Wins := by win_search

theorem puzzle192_lp3501 : ¬ (puzzle192 3501).Wins := by no_win_search

theorem puzzle192_lp3000 : ¬ (puzzle192 3000).Wins := by no_win_search

theorem puzzle192_lp2500 : (puzzle192 2500).Wins := by win_search

/-- 对方 3001 可以发动、3000 不行；先攻击的话主要阶段 2 发动不了；给与对方 1000 伤害 -/
theorem puzzle192_rules :
    ((puzzle192 3001).run [.activate 0 none]).isSome = true ∧
    ((puzzle192 3000).run [.activate 0 none]).isSome = false ∧
    ((puzzle192 3500).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .toMain2,
      .activate 0 none]).isSome = false ∧
    ((puzzle192 8000).run [.activate 0 none, .pass, .pass]).map (fun s => s.opp.lp) = some 7000 := by
  decide

/-! ## 残局 193：古之叶

自己基本分 8500，手卡是红色药剂（回复 500 基本分）和古之叶（通常魔法：自己基本分 9000 以上的场合，支付 2000 基本分，
抽 2 张），卡组是两张火球（给与对方 500 伤害）。对手场上没有卡。

红色药剂回复到 9000，古之叶支付 2000 抽 2 张火球：1000。8500 的时候古之叶发动不了。 -/

def puzzle193 (lp : Nat) : State :=
  State.setup { lp := 8500, hand := [redMedicine, ancientLeaf], deck := [hinotama, hinotama] } { lp }

/-- 红色药剂回复到 9000，古之叶抽 2 张火球 -/
theorem puzzle193_line :
    (puzzle193 1000).isLethal [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .activate 0 none, .pass,
      .pass, .activate 0 none, .pass, .pass] = true := by decide

theorem puzzle193_wins : (puzzle193 1000).Wins := by win_search

theorem puzzle193_lp1001 : ¬ (puzzle193 1001).Wins := by no_win_search

/-- 8500 的时候古之叶发动不了；发动之后自己 7000，抽到两张火球；卡组只有 1 张的话发动不了 -/
theorem puzzle193_rules :
    ((puzzle193 8000).run [.activate 1 none]).isSome = false ∧
    ((puzzle193 8000).run [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.hand.map (·.name), s.me.deck.length)) = some (7000, ["火球", "火球"], 0) ∧
    ((State.setup { lp := 9000, hand := [ancientLeaf], deck := [hinotama] } {}).run [.activate 0 none]).isSome =
      false := by
  decide

/-! ## 残局 194：生命转换

自己基本分只有 100。自己场上有黑魔术师（2500 攻），盖着生命转换（通常陷阱：双方基本分相差 8000 以上的场合才能发动，
双方的基本分变成 3000），手卡是火球（给与对方 500 伤害）。对手基本分 8100。

生命转换让对方变成 3000，火球和直接攻击：3000。对方的基本分越多越好：8099 的话相差不到 8000，生命转换发动不了，
赢不了；20000 的话也是变成 3000，能赢。对方 3001～8099 都赢不了。 -/

def puzzle194 (lp : Nat) : State :=
  State.setup { lp := 100, monsters := [darkMagician.toMonster], hand := [hinotama],
                spellTraps := [lifeEqualizer.toSet] } { lp }

/-- 生命转换让对方变成 3000，火球和黑魔术师直接攻击 -/
theorem puzzle194_line :
    (puzzle194 8100).isLethal [.activateSet 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle194_wins : (puzzle194 8100).Wins := by win_search

theorem puzzle194_lp8099 : ¬ (puzzle194 8099).Wins := by no_win_search

theorem puzzle194_lp20000 : (puzzle194 20000).Wins := by win_search

theorem puzzle194_lp3001 : ¬ (puzzle194 3001).Wins := by no_win_search

/-- 相差 7999 发动不了；对方 20000 也变成 3000；自己多 8000 以上也能发动（双方都变成 3000） -/
theorem puzzle194_rules :
    ((puzzle194 8099).run [.activateSet 0 none]).isSome = false ∧
    ((puzzle194 20000).run [.activateSet 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) =
      some (3000, 3000) ∧
    ((State.setup { lp := 9000, spellTraps := [lifeEqualizer.toSet] } { lp := 1000 }).run
      [.activateSet 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) = some (3000, 3000) := by
  decide

/-! ## 残局 195：对手的生命转换和宇宙旋风

自己基本分 9999，场上有黑魔术师（2500 攻），手卡是旋风（速攻魔法：以场上 1 张魔法·陷阱卡为对象破坏）和
宇宙旋风（速攻魔法：支付 1000 基本分，以场上 1 张魔法·陷阱卡为对象除外）。对手基本分 1000，盖着生命转换
（双方基本分相差 8000 以上的场合才能发动，双方的基本分变成 3000）。

双方相差 8999，对手随时可以发动生命转换，变成 3000 的话黑魔术师就打不死了。宇宙旋风的代价在发动时就支付了：
自己变成 8999，相差不到 8000，对手已经不能连锁生命转换；再直接攻击：2500。用旋风的话对手连锁生命转换。
自己基本分是 10000 的话，支付 1000 之后还相差 8000，赢不了。 -/

def puzzle195 (lp : Nat) : State :=
  State.setup { lp, monsters := [darkMagician.toMonster], hand := [mysticalSpaceTyphoon, cosmicCyclone] }
    { lp := 1000, spellTraps := [lifeEqualizer.toSet] }

/-- 宇宙旋风支付 1000 基本分（对手不能连锁生命转换），黑魔术师直接攻击 -/
theorem puzzle195_line :
    (puzzle195 9999).isLethal [.activate 1 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle195_wins : (puzzle195 9999).Wins := by win_search

theorem puzzle195_lp10000 : ¬ (puzzle195 10000).Wins := by no_win_search

/-- 旋风的话对手连锁生命转换，双方都变成 3000；宇宙旋风支付了代价之后对手不能连锁生命转换 -/
theorem puzzle195_rules :
    ((puzzle195 9000).run [.activate 0 (some (.spellTrap .opp 0)), .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.lp)) = some (3000, 3000) ∧
    ((puzzle195 9000).run [.activate 1 (some (.spellTrap .opp 0)), .activateSet 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 196：伤停补时和洗脑

自己基本分只有 100。自己场上有黑魔术师（2500 攻），盖着伤停补时（通常陷阱：对方基本分 4000 以上的场合，
自己的基本分变成比对方少 1000），手卡是洗脑（支付 800 基本分，得到对方 1 只表侧表示怪兽的控制权）。
对手基本分 5500，场上有青眼白龙（3000 攻）。

伤停补时让自己变成 4500，才付得起洗脑的 800；拿过青眼白龙，两只都直接攻击：5500。
对方的基本分不到 4000 的话伤停补时发动不了，反而赢不了。 -/

def puzzle196 (lp : Nat) : State :=
  State.setup { lp := 100, monsters := [darkMagician.toMonster], hand := [brainControl],
                spellTraps := [lossTime.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 伤停补时让自己变成 4500，洗脑拿过青眼白龙，两只直接攻击 -/
theorem puzzle196_line :
    (puzzle196 5500).isLethal [.activateSet 0 none, .pass, .pass, .activate 0 (some (.take .opp 0 .main)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle196_wins : (puzzle196 5500).Wins := by win_search

theorem puzzle196_lp5501 : ¬ (puzzle196 5501).Wins := by no_win_search

theorem puzzle196_lp3999 : ¬ (puzzle196 3999).Wins := by no_win_search

/-- 对方不到 4000 发动不了；基本分 100 付不起洗脑；发动之后自己 4500；已经比对方少 1000 的话发动不了 -/
theorem puzzle196_rules :
    ((puzzle196 3999).run [.activateSet 0 none]).isSome = false ∧
    ((puzzle196 5500).run [.activate 0 (some (.take .opp 0 .main))]).isSome = false ∧
    ((puzzle196 5500).run [.activateSet 0 none, .pass, .pass]).map (fun s => s.me.lp) = some 4500 ∧
    ((State.setup { lp := 4000, spellTraps := [lossTime.toSet] } { lp := 5000 }).run [.activateSet 0 none]).isSome =
      false := by
  decide

/-! ## 残局 197：对活路的希望

自己基本分 1500，场上有青眼白龙（3000 攻），盖着对活路的希望（通常陷阱：对方基本分比自己多 1000 以上的场合，
支付 1000 基本分，双方基本分每相差 2000 抽 1 张），卡组是死亡流星（对方基本分比 3000 多的场合，1000 伤害）和
昼夜的大火灾（800 伤害）。对手基本分 4800。

支付 1000 之后相差 4300，抽 2 张；先发动死亡流星，再发动昼夜的大火灾，青眼白龙直接攻击：4800。
抽几张看的是支付了代价之后的基本分：支付之前只相差 3300，只够抽 1 张。 -/

def puzzle197 (lp : Nat) : State :=
  State.setup { lp := 1500, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [hopeForEscape.toSet],
                deck := [meteorOfDestruction, ookazi] } { lp }

/-- 对活路的希望抽 2 张，死亡流星、昼夜的大火灾，青眼白龙直接攻击 -/
theorem puzzle197_line :
    (puzzle197 4800).isLethal [.activateSet 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .activate 0 none,
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle197_wins : (puzzle197 4800).Wins := by win_search

theorem puzzle197_lp4801 : ¬ (puzzle197 4801).Wins := by no_win_search

/-- 对方没有多 1000 以上的话发动不了；支付之后自己 500，抽到死亡流星和昼夜的大火灾；对方 4000 的话只抽 1 张；
卡组只有 1 张的话发动不了（支付之前只相差 3300，只抽 1 张；支付之后相差 4300，要抽 2 张） -/
theorem puzzle197_rules :
    ((puzzle197 2499).run [.activateSet 0 none]).isSome = false ∧
    ((puzzle197 4800).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.hand.map (·.name))) = some (500, ["死亡流星", "昼夜的大火灾"]) ∧
    ((puzzle197 4000).run [.activateSet 0 none, .pass, .pass]).map (fun s => s.me.hand.map (·.name)) =
      some ["死亡流星"] ∧
    ((State.setup { lp := 1500, spellTraps := [hopeForEscape.toSet], deck := [ookazi] } { lp := 4800 }).run
      [.activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 198：英豪礼物

自己场上有两只青眼白龙（3000 攻）和黑魔术师（2500 攻），盖着英豪礼物（通常陷阱：对方基本分 2000 以下的场合，
对方的基本分变成 8000，自己抽 2 张；1 回合只能发动 1 张），卡组是两张旋风。对手基本分 2000，
盖着神圣防护罩 -反射镜力- 和魔法筒。

直接攻击的话反射镜力把怪兽全破坏。英豪礼物让对方变成 8000、抽 2 张旋风，破坏反射镜力和魔法筒，三只直接攻击：8500。
对方 2001 的话英豪礼物发动不了，赢不了。 -/

def puzzle198 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, blueEyesWhiteDragon.toMonster, darkMagician.toMonster],
                spellTraps := [heroicGift.toSet], deck := [mysticalSpaceTyphoon, mysticalSpaceTyphoon] }
    { lp, spellTraps := [mirrorForce.toSet, magicCylinder.toSet] }

/-- 英豪礼物抽 2 张旋风，破坏反射镜力和魔法筒，三只直接攻击 -/
theorem puzzle198_line :
    (puzzle198 2000).isLethal [.activateSet 0 none, .pass, .pass, .activate 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle198_wins : (puzzle198 2000).Wins := by win_search

theorem puzzle198_lp2001 : ¬ (puzzle198 2001).Wins := by no_win_search

/-- 对方变成 8000，自己抽 2 张；同一方的身份转换连锁两张只交换一次；双方基本分一样的话身份转换发动不了；卡组只有 1 张的话英豪礼物发动不了 -/
theorem puzzle198_rules :
    ((puzzle198 2000).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.hand.length)) = some (8000, 2) ∧
    ((State.setup { lp := 5000, hand := [tradingPlaces, tradingPlaces] } { lp := 1000 }).run
      [.activate 0 none, .pass, .activate 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) =
      some (1000, 5000) ∧
    ((State.setup { hand := [tradingPlaces] } {}).run [.activate 0 none]).isSome = false ∧
    ((State.setup { spellTraps := [heroicGift.toSet], deck := [hinotama] } { lp := 1000 }).run
      [.activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 199：伏兵和雷击

手卡是血腥魔兽人（1900 攻）和雷击（对方场上的怪兽全部破坏）。对手场上有青眼白龙（3000 攻），盖着伏兵（通常陷阱：
对方通常召唤、反转召唤怪兽时，从手卡把 1 只 4 星以下的暗属性怪兽特殊召唤），手卡是碎块人（暗属性 4 星，
850 攻 / 1800 守），1900 基本分。

先发动雷击的话，之后召唤血腥魔兽人时对手用伏兵叫出守备表示的碎块人挡住攻击。要先召唤：伏兵只能在召唤成功时发动，
对手这时不发动就没有机会了；发动的话，之后的雷击把青眼白龙和碎块人一起破坏，血腥魔兽人直接攻击：1900。 -/

def puzzle199 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup { hand := [vorseRaider, raigeki] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], hand := [blocker], spellTraps := oppSet }

/-- 召唤血腥魔兽人，对手发动伏兵、守备表示特殊召唤碎块人；雷击破坏两只，直接攻击 -/
theorem puzzle199_line :
    (puzzle199 [hiddenSoldiers.toSet] 1900).isLethal [.summon 0 [], .pass, .activateSet 0 none, .pass, .pass,
      .choose (some (.hand 0 true)), .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass] = true := by decide

theorem puzzle199_wins : (puzzle199 [hiddenSoldiers.toSet] 1900).Wins := by win_search

theorem puzzle199_lp1901 : ¬ (puzzle199 [hiddenSoldiers.toSet] 1901).Wins := by no_win_search

/-- 先发动雷击的话赢不了（对手没有伏兵的话可以） -/
theorem puzzle199_raigeki_first :
    (puzzle199 [hiddenSoldiers.toSet] 1900).hasWinAfter [.activate 1 none, .pass, .pass] = false ∧
    (puzzle199 [] 1900).hasWinAfter [.activate 1 none, .pass, .pass] = true := by decide +kernel

/-- 伏兵结算时对手选碎块人和表示形式；手卡没有能特殊召唤的怪兽的话伏兵不能发动；召唤之前（开放状态）也不能发动 -/
theorem puzzle199_rules :
    ((puzzle199 [hiddenSoldiers.toSet] 1900).run [.summon 0 [], .pass, .activateSet 0 none, .pass, .pass,
      .choose (some (.hand 0 true))]).map (fun s => s.opp.monsters.map fun m => (m.name, m.pos)) =
      some [("青眼白龙", .attack), ("碎块人", .defense)] ∧
    ((State.setup { hand := [vorseRaider] } { spellTraps := [hiddenSoldiers.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 none]).isSome = false ∧
    ((puzzle199 [hiddenSoldiers.toSet] 1900).run [.toBattle, .pass, .activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 200：自己的激流葬

自己盖着激流葬（通常陷阱：怪兽召唤·反转召唤·特殊召唤时，场上的怪兽全部破坏），手卡是血腥魔兽人（1900 攻）和
死者苏生。对手场上有青眼白龙（3000 攻）和黑魔术师（2500 攻），3000 基本分。

激流葬哪一方召唤都能发动：召唤血腥魔兽人，自己马上发动激流葬，双方的怪兽全部破坏；再用死者苏生把对手墓地的
青眼白龙特殊召唤，直接攻击：3000。没有怪兽召唤的时候激流葬不能发动，墓地里没有怪兽的时候死者苏生也不能发动。 -/

def puzzle200 (mineSet : List SetCard) (lp : Nat) : State :=
  State.setup { hand := [vorseRaider, monsterReborn], spellTraps := mineSet }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster] }

/-- 召唤血腥魔兽人，发动激流葬；死者苏生特殊召唤对手墓地的青眼白龙，直接攻击 -/
theorem puzzle200_line :
    (puzzle200 [torrentialTribute.toSet] 3000).isLethal [.summon 0 [], .activateSet 0 none, .pass, .pass,
      .activate 0 (some (.grave .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle200_wins : (puzzle200 [torrentialTribute.toSet] 3000).Wins := by win_search

theorem puzzle200_lp3001 : ¬ (puzzle200 [torrentialTribute.toSet] 3001).Wins := by no_win_search

theorem puzzle200_no_trap : ¬ (puzzle200 [] 1).Wins := by no_win_search

/-- 召唤之前不能发动；激流葬结算之后双方的怪兽都进了墓地；对手的激流葬也能响应自己的召唤 -/
theorem puzzle200_rules :
    ((puzzle200 [torrentialTribute.toSet] 3000).run [.activateSet 0 none]).isSome = false ∧
    ((puzzle200 [torrentialTribute.toSet] 3000).run [.summon 0 [], .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.me.grave.map (·.name), s.opp.grave.map (·.name))) =
      some (0, 0, ["血腥魔兽人", "激流葬"], ["青眼白龙", "黑魔术师"]) ∧
    ((State.setup { hand := [vorseRaider] } { spellTraps := [torrentialTribute.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 none, .pass, .pass]).map (fun s => s.me.monsters.length) = some 0 := by
  decide

end YuGiOh.Puzzles
