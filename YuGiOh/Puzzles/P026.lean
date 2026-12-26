import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 26～50

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 26：弹射龟的「1 回合 1 次」

先攻的第一个回合，自己场上有弹射龟（1 回合 1 次：解放 1 只怪兽，给与对方那只怪兽攻击力一半的伤害）
和两只青眼白龙（3000 攻）。

弹射龟这回合只能发动一次：解放一只青眼白龙，1500。
手卡有月之书的话：先解放一只青眼白龙（1500），再用月之书把弹射龟变成里侧守备表示，
反转召唤之后它是一张「新的」卡，又可以发动一次：再解放另一只青眼白龙，一共 3000。 -/

def puzzle26 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand, monsters := [catapultTurtle.toMonster, blueEyesWhiteDragon.toMonster,
    blueEyesWhiteDragon.toMonster] } { lp } (firstTurn := true)

/-- 发动过一次之后，这回合不能再发动 -/
theorem puzzle26_once :
    (puzzle26 [] 1500).run [.ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none] = none := by decide

theorem puzzle26_wins : (puzzle26 [] 1500).Wins := by win_search

theorem puzzle26_lp1501 : ¬ (puzzle26 [] 1501).Wins := by no_win_search

theorem puzzle26_book_line :
    (puzzle26 [bookOfMoon] 3000).isLethal [.ignite 0 [1] none, .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .changePosition 0, .pass, .pass,
      .ignite 0 [1] none, .pass, .pass] = true := by decide +kernel

theorem puzzle26_book : (puzzle26 [bookOfMoon] 3000).Wins := by win_search

theorem puzzle26_book_lp3001 : ¬ (puzzle26 [bookOfMoon] 3001).Wins := by no_win_search

/-! ## 残局 27：流氓佣兵部队破坏自己的植物少女

自己场上有流氓佣兵部队（解放这张卡，以场上 1 只怪兽为对象，破坏）和植物少女，卡组只有彩虹花（400 攻，可以直接攻击）；
对手场上有两只青眼白龙。

用流氓佣兵部队破坏一只青眼白龙的话，另一只还挡着，植物少女打不出伤害。
破坏**自己的**植物少女：它是连锁上唯一的一环，破坏是最后发生的事，植物少女**不会**错过时点，检索彩虹花；
通常召唤彩虹花直接攻击，400。流氓佣兵部队解放自己作为代价之后才选对象，所以不能以自己为对象。 -/

def puzzle27 (lp : Nat) : State :=
  State.setup { monsters := [exiledForce.toMonster, botanicalGirl.toMonster], deck := [rainbowFlower] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, blueEyesWhiteDragon.toMonster] }

/-- 对象的编号是支付代价之后的位置：解放了流氓佣兵部队之后，自己场上只剩植物少女（第 0 只） -/
theorem puzzle27_no_self_target :
    ((puzzle27 400).step (.ignite 0 [0] (some (.monster .mine 1)))).isNone = true := by decide

theorem puzzle27_trigger :
    ((puzzle27 400).run [.ignite 0 [0] (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.pending.map (·.name), s.me.monsters.length)) = some (["植物少女"], 0) := by decide

theorem puzzle27_line :
    (puzzle27 400).isLethal [.ignite 0 [0] (some (.monster .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle27_wins : (puzzle27 400).Wins := by win_search

theorem puzzle27_lp401 : ¬ (puzzle27 401).Wins := by no_win_search

/-! # 第六部分：诱发即时效果

怪兽的诱发即时效果（咒文速度 2）由有优先权的一方从场上表侧表示的怪兽发动（`.quick 第几只怪兽 对象 代价`，
代价写法和起动效果的一样：解放这张卡是 `[这只怪兽的编号]`，没有代价的话不写）：
对手的诱发即时效果也写在动作里，轮到对手表态的时候 `.quick 0 none [0]` 是对手解放自己第 0 只怪兽、发动它的效果。
开放状态下只有回合玩家能发动；有对象的效果，对象的编号是**支付代价之后**的场上的位置。
代价是解放这张卡的效果（零点守卫士、陷阱处理班 A组、魔力吸收球体），对手随时都能连锁，破坏它也来不及；
「1 回合 1 次」的效果（雷魔神-桑迦）这回合只能发动一次。 -/

/-! ## 残局 28：零点守卫士

对手场上有零点守卫士（0 攻。解放这张卡：这个回合自己的怪兽不会被战斗破坏，自己不受战斗伤害，对方回合也能发动）。
自己场上有青眼白龙，手卡是雷击（破坏对方场上全部怪兽）和昼夜的大火灾（800 伤害）。

零点守卫士表侧表示的话，雷击发动之后对手连锁解放它（代价，雷击什么也破坏不了），这回合对手不受战斗伤害，
只剩昼夜的大火灾的 800。零点守卫士里侧守备表示的话不能发动效果：雷击破坏它，青眼白龙直接攻击，3000 + 800。 -/

def puzzle28 (pos : Position) (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [raigeki, ookazi] }
    { lp, monsters := [zeroGardna.toMonster pos] }

/-- 对手连锁雷击解放零点守卫士：雷击结算时对手场上已经没有怪兽，这回合对手不受战斗伤害 -/
theorem puzzle28_response :
    ((puzzle28 .attack 800).run [.activate 0 none, .quick 0 none [0], .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map Card.name, s.opp.noBattleDamage)) =
      some (0, ["零点守卫士"], true) := by decide

theorem puzzle28_line : (puzzle28 .attack 800).isLethal [.activate 1 none, .pass, .pass] = true := by decide

theorem puzzle28_wins : (puzzle28 .attack 800).Wins := by win_search

theorem puzzle28_lp801 : ¬ (puzzle28 .attack 801).Wins := by no_win_search

/-- 里侧表示的零点守卫士不能发动效果 -/
theorem puzzle28_face_down :
    ((puzzle28 .faceDown 3800).run [.activate 0 none, .quick 0 none [0]]).isNone = true := by decide

theorem puzzle28_face_down_line :
    (puzzle28 .faceDown 3800).isLethal [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle28_face_down_wins : (puzzle28 .faceDown 3800).Wins := by win_search

theorem puzzle28_face_down_lp3801 : ¬ (puzzle28 .faceDown 3801).Wins := by no_win_search

/-! ## 残局 29：陷阱处理班 A组

对手 3000 基本分，盖放着神圣防护罩 -反射镜力-。自己场上有陷阱处理班 A组（300 攻。对方发动陷阱卡时，
解放这张卡：那次发动无效并破坏，对方回合也能发动）和青眼白龙。

青眼白龙攻击，对手发动神圣防护罩，连锁解放陷阱处理班 A组，神圣防护罩无效，3000。
先用陷阱处理班 A组攻击的话，对手对它发动神圣防护罩，解放它之后这次攻击就停止了，还是只有青眼白龙的 3000。
陷阱处理班 A组换成精灵剑士（1400 攻）的话，神圣防护罩把两只都破坏，一点伤害也打不出。 -/

def puzzle29 (mine : Card) (lp : Nat) : State :=
  State.setup { monsters := [mine.toMonster, blueEyesWhiteDragon.toMonster] }
    { lp, spellTraps := [mirrorForce.toSet] }

/-- 神圣防护罩无效并破坏，陷阱处理班 A组作为代价送去墓地，青眼白龙留在场上 -/
theorem puzzle29_negate :
    ((puzzle29 aTeamTrapDisposalUnit 3000).run [.toBattle, .pass, .pass, .attack 1 none, .pass,
      .activateSet 0 none, .quick 0 none [0], .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (["青眼白龙"], ["陷阱处理班 A组"], ["神圣防护罩 -反射镜力-"]) := by decide

theorem puzzle29_line :
    (puzzle29 aTeamTrapDisposalUnit 3000).isLethal [.toBattle, .pass, .pass, .attack 1 none, .pass,
      .activateSet 0 none, .quick 0 none [0], .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle29_wins : (puzzle29 aTeamTrapDisposalUnit 3000).Wins := by win_search

theorem puzzle29_lp3001 : ¬ (puzzle29 aTeamTrapDisposalUnit 3001).Wins := by no_win_search

theorem puzzle29_without : ¬ (puzzle29 celticGuardian 1).Wins := by no_win_search

/-! ## 残局 30：魔力吸收球体

对手场上有魔力吸收球体（900 攻。对方回合，对方发动魔法卡时，解放这张卡：那次发动无效并破坏）和青眼白龙。
自己场上有青眼白龙，手卡是雷击。

先发动雷击的话，对手解放魔力吸收球体让雷击无效，两只青眼白龙同归于尽，打不出伤害。
不发动雷击，用青眼白龙攻击魔力吸收球体：3000 − 900 = 2100。 -/

def puzzle30 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [raigeki] }
    { lp, monsters := [maryokutai.toMonster, blueEyesWhiteDragon.toMonster] }

/-- 雷击无效：对手只失去了魔力吸收球体，青眼白龙还在 -/
theorem puzzle30_negate :
    ((puzzle30 2100).run [.activate 0 none, .quick 0 none [0], .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.name), s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (["青眼白龙"], ["雷击"], ["魔力吸收球体"]) := by decide

theorem puzzle30_line :
    (puzzle30 2100).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle30_wins : (puzzle30 2100).Wins := by win_search

theorem puzzle30_lp2101 : ¬ (puzzle30 2101).Wins := by no_win_search

/-- 「对方回合才能发动」：自己的魔力吸收球体在自己的回合不能发动 -/
theorem puzzle30_own_turn :
    ((State.setup { monsters := [maryokutai.toMonster], hand := [raigeki] }
      { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.activate 0 none, .pass, .quick 0 none [0]]).isNone = true := by
  decide

/-! ## 残局 31：雷魔神-桑迦

对手场上有雷魔神-桑迦（2600 攻。这张卡被攻击的伤害计算时，以攻击的怪兽为对象：那只怪兽的攻击力只在这次伤害计算时
变成 0；表侧表示在场上只能使用 1 次），自己场上有两只青眼白龙。

第一只青眼白龙攻击，伤害计算时对手发动雷魔神-桑迦，青眼白龙攻击力变成 0 被反杀（自己受到 2600 伤害）；
第二只攻击，桑迦的效果已经用过了，3000 − 2600 = 400。
手卡有突进（攻击力上升 700）的话，要留给第二只攻击的青眼白龙：3700 − 2600 = 1100。 -/

def puzzle31 (hand : List Card) (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, blueEyesWhiteDragon.toMonster], hand }
    { lp, monsters := [sangaOfTheThunder.toMonster] }

/-- 第一次攻击：自己的青眼白龙被战斗破坏，自己受到 2600 伤害，对手没有受到伤害 -/
theorem puzzle31_first :
    ((puzzle31 [] 400).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .quick 0 none,
      .pass, .pass]).map (fun s => (s.me.lp, s.me.monsters.length, s.opp.lp)) = some (5400, 1, 400) := by decide

/-- 第二次攻击时不能再发动 -/
theorem puzzle31_once :
    ((puzzle31 [] 400).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .quick 0 none,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .quick 0 none]).isNone = true := by decide

theorem puzzle31_wins : (puzzle31 [] 400).Wins := by win_search

theorem puzzle31_lp401 : ¬ (puzzle31 [] 401).Wins := by no_win_search

theorem puzzle31_rush_line :
    (puzzle31 [rushRecklessly] 1100).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .quick 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle31_rush : (puzzle31 [rushRecklessly] 1100).Wins := by win_search

theorem puzzle31_rush_lp1101 : ¬ (puzzle31 [rushRecklessly] 1101).Wins := by no_win_search

/-! # 第七部分：怪兽效果的发动无效

「怪兽的效果发动时」（死灵骑士、核成守护者、无偿交换）：连锁上最后一环是怪兽的效果的时候才能发动，
包括手坑、诱发效果、起动效果和诱发即时效果。发动无效的话，那一环不再处理；在场上发动的效果，
「那只怪兽破坏」（还表侧表示在场上的话：变成里侧表示的怪兽是另一张卡了）。
死灵骑士的效果是**必发**的（卡的文本是「発動する」，没有「できる」）：能发动的时候必须发动，不能放弃，
也不能先发动别的卡（`State.must_quick`）。无偿交换让对方抽 1 张，对方卡组没有卡的话不能发动。 -/

/-! ## 残局 32：死灵骑士和栗子球

自己场上有死灵骑士（1900 攻。怪兽的效果发动时，解放这张卡：那次发动无效，那只怪兽破坏。不能特殊召唤）
和青眼白龙；对手 3000 基本分，场上没有怪兽，手卡有栗子球。

青眼白龙直接攻击，伤害计算时对手丢弃栗子球，死灵骑士必须连锁（必发），解放自己，栗子球的效果无效：3000。
两只都攻击的话，对手对第一次攻击用栗子球；第一只是死灵骑士的话，无效栗子球要解放攻击中的死灵骑士，
这次攻击就没有了，所以最多 3000。死灵骑士换成精灵剑士（1400 攻）的话，栗子球挡住青眼白龙，只有 1400。 -/

def puzzle32 (mine : Card) (lp : Nat) : State :=
  State.setup { monsters := [mine.toMonster, blueEyesWhiteDragon.toMonster] } { lp, hand := [kuriboh] }

theorem puzzle32_line :
    (puzzle32 doomcaliberKnight 3000).isLethal [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .activate 0 none, .quick 0 none [0], .pass, .pass] = true := by decide

theorem puzzle32_wins : (puzzle32 doomcaliberKnight 3000).Wins := by win_search

theorem puzzle32_lp3001 : ¬ (puzzle32 doomcaliberKnight 3001).Wins := by no_win_search

theorem puzzle32_without : (puzzle32 celticGuardian 1400).Wins ∧ ¬ (puzzle32 celticGuardian 1401).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 死灵骑士的效果是必发的：对手发动栗子球之后，自己不能放弃 -/
theorem puzzle32_forced :
    ((puzzle32 doomcaliberKnight 3000).run [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .activate 0 none, .pass]).isNone = true := by decide

/-- 「不能特殊召唤」：死者苏生不能以墓地里的死灵骑士为对象 -/
theorem puzzle32_no_reborn :
    ((State.setup { hand := [monsterReborn] } { grave := [doomcaliberKnight] }).step
      (.activate 0 (some (.grave .opp 0)))).isNone = true := by decide

/-! ## 残局 33：对手的死灵骑士和食人虫

自己场上有里侧守备表示的食人虫（反转：以场上 1 只怪兽为对象破坏）和青眼白龙；对手场上有死灵骑士。

反转召唤食人虫，以死灵骑士为对象发动效果，对手必须连锁解放死灵骑士（必发）：食人虫的效果无效，食人虫被破坏。
不过对手场上也空了，青眼白龙直接攻击，3000 正好。 -/

def puzzle33 (lp : Nat) : State :=
  State.setup { monsters := [manEaterBug.toMonster .faceDown, blueEyesWhiteDragon.toMonster] }
    { lp, monsters := [doomcaliberKnight.toMonster] }

/-- 食人虫的效果无效，食人虫被破坏；死灵骑士作为代价送去墓地 -/
theorem puzzle33_negate :
    ((puzzle33 3000).run [.changePosition 0, .trigger 0 (some (.monster .opp 0)), .quick 0 none [0], .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.length, s.me.grave.map Card.name,
        s.opp.grave.map Card.name)) =
      some (["青眼白龙"], 0, ["食人虫"], ["死灵骑士"]) := by decide

theorem puzzle33_line :
    (puzzle33 3000).isLethal [.changePosition 0, .trigger 0 (some (.monster .opp 0)), .quick 0 none [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle33_wins : (puzzle33 3000).Wins := by win_search

theorem puzzle33_lp3001 : ¬ (puzzle33 3001).Wins := by no_win_search

/-! ## 残局 34：无偿交换

先攻的第一个回合，自己场上有加农炮兵和两只精灵剑士，卡组只有昼夜的大火灾（800 伤害）；对手盖放着无偿交换
（反击陷阱。对方发动怪兽的效果时：对方抽 1 张，那次发动无效，那只怪兽破坏）。

加农炮兵的效果被无偿交换无效，加农炮兵被破坏，一点伤害也没有；但是无偿交换让自己抽到了昼夜的大火灾：
800 正好。卡组是空的话，对手反而不能发动无偿交换（要让自己抽 1 张，官方的补充说明）：
加农炮兵解放两只精灵剑士再解放自己，1500。 -/

def puzzle34 (deck : List Card) (lp : Nat) : State :=
  State.setup { monsters := [cannonSoldier.toMonster, celticGuardian.toMonster, celticGuardian.toMonster], deck }
    { lp, spellTraps := [recallCard.toSet] } (firstTurn := true)

/-- 加农炮兵被破坏，解放的精灵剑士也回不来了；自己抽到昼夜的大火灾 -/
theorem puzzle34_negate :
    ((puzzle34 [ookazi] 800).run [.ignite 0 [1] none, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.hand.map Card.name, s.me.grave.map Card.name)) =
      some (["精灵剑士"], ["昼夜的大火灾"], ["精灵剑士", "加农炮兵"]) := by decide

theorem puzzle34_line :
    (puzzle34 [ookazi] 800).isLethal [.ignite 0 [1] none, .activateSet 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass] = true := by decide

theorem puzzle34_wins : (puzzle34 [ookazi] 800).Wins := by win_search

theorem puzzle34_lp801 : ¬ (puzzle34 [ookazi] 801).Wins := by no_win_search

theorem puzzle34_empty_deck : (puzzle34 [] 1500).Wins ∧ ¬ (puzzle34 [] 1501).Wins :=
  ⟨by win_search, by no_win_search⟩

/-! ## 残局 35：月之书和死灵骑士

先攻的第一个回合，自己场上有加农炮兵和两只精灵剑士，手卡是月之书；对手场上有死灵骑士。

先发动月之书，把死灵骑士变成里侧守备表示：月之书是魔法卡，死灵骑士不能无效它；里侧表示的怪兽不能发动效果。
然后加农炮兵解放两只精灵剑士，再解放自己：500 × 3 = 1500 正好。没有月之书的话，1 点伤害也打不出。

加农炮兵的效果被死灵骑士连锁（必发）之后，再对加农炮兵自己发动月之书的话：加农炮兵变成里侧表示，是另一张卡了，
**不会**被死灵骑士破坏；反转召唤之后还能发动两次，但只有 1000。 -/

def puzzle35 (hand : List Card) (lp : Nat) : State :=
  State.setup { monsters := [cannonSoldier.toMonster, celticGuardian.toMonster, celticGuardian.toMonster], hand }
    { lp, monsters := [doomcaliberKnight.toMonster] } (firstTurn := true)

theorem puzzle35_line :
    (puzzle35 [bookOfMoon] 1500).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass,
      .ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none, .pass, .pass, .ignite 0 [0] none, .pass, .pass] = true := by
  decide +kernel

theorem puzzle35_wins : (puzzle35 [bookOfMoon] 1500).Wins := by win_search

theorem puzzle35_lp1501 : ¬ (puzzle35 [bookOfMoon] 1501).Wins := by no_win_search

theorem puzzle35_without : ¬ (puzzle35 [] 1).Wins := by no_win_search

/-- 被无效的加农炮兵变成了里侧表示，没有被破坏；不用月之书的话被破坏 -/
theorem puzzle35_face_down :
    ((puzzle35 [bookOfMoon] 1500).run [.ignite 0 [1] none, .quick 0 none [0], .activate 0 (some (.monster .mine 0)),
      .pass, .pass]).map (fun s => s.me.monsters.map fun m => (m.name, m.pos)) =
      some [("加农炮兵", .faceDown), ("精灵剑士", .attack)] ∧
    ((puzzle35 [bookOfMoon] 1500).run [.ignite 0 [1] none, .quick 0 none [0], .pass, .pass]).map
      (fun s => s.me.monsters.map (·.name)) = some ["精灵剑士"] := by decide +kernel

theorem puzzle35_save_line :
    (puzzle35 [bookOfMoon] 1000).isLethal [.ignite 0 [1] none, .quick 0 none [0], .activate 0 (some (.monster .mine 0)),
      .pass, .pass, .changePosition 0, .pass, .pass, .ignite 0 [1] none, .pass, .pass,
      .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

/-- 这样打的话，对手 1001 基本分就赢不了了 -/
theorem puzzle35_save_lp1001 :
    ∀ t, (puzzle35 [bookOfMoon] 1001).run [.ignite 0 [1] none, .quick 0 none [0],
      .activate 0 (some (.monster .mine 0)), .pass, .pass] = some t → ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! # 第八部分：丢弃手卡的代价和叠返

天罚（怪兽的效果发动时，丢弃 1 张手卡：那次发动无效，那只怪兽破坏）、魔法干扰阵（魔法卡发动时，丢弃 1 张手卡：
那次发动无效，那张卡破坏）：发动时选丢弃哪一张手卡，没有手卡就不能发动。
叠返（通常召唤时发动的怪兽效果发动时：那次发动无效，那只怪兽破坏）：反转召唤时的效果不能无效。 -/

/-! ## 残局 36：天罚和栗子球

自己场上有加农炮兵（解放 1 只怪兽：给与对方 500 伤害）和青眼白龙；对手场上没有怪兽，盖着天罚，手卡是栗子球。

天罚要丢弃 1 张手卡，对手唯一的手卡是栗子球：两张只能用一张。先在主要阶段 1 发动加农炮兵的话，
解放青眼白龙就被天罚无效（加农炮兵也被破坏），解放自己的话对手不管它，留着栗子球挡青眼白龙，只有 500。
所以先进入战斗阶段：加农炮兵直接攻击 1400，青眼白龙被栗子球挡住；主要阶段 2 对手没有手卡了，天罚发动不了，
加农炮兵解放青眼白龙、再解放自己：1400 + 500 + 500 = 2400 正好。
对手手卡还有一张精灵剑士的话，丢弃它发动天罚，只有 1400；对手没有手卡的话，天罚发动不了：3000 + 1400 + 500 + 500 = 5400。 -/

def puzzle36 (hand : List Card) (lp : Nat) : State :=
  State.setup { monsters := [cannonSoldier.toMonster, blueEyesWhiteDragon.toMonster] }
    { lp, hand, spellTraps := [divineWrath.toSet] }

theorem puzzle36_line :
    (puzzle36 [kuriboh] 2400).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .activate 0 none, .pass, .pass, .toMain2, .ignite 0 [1] none, .pass, .pass,
      .ignite 0 [0] none, .pass, .pass] = true := by decide

theorem puzzle36_wins : (puzzle36 [kuriboh] 2400).Wins := by win_search

theorem puzzle36_lp2401 : ¬ (puzzle36 [kuriboh] 2401).Wins := by no_win_search

theorem puzzle36_two_cards : (puzzle36 [kuriboh, celticGuardian] 1400).Wins ∧
    ¬ (puzzle36 [kuriboh, celticGuardian] 1401).Wins := ⟨by win_search, by no_win_search⟩

theorem puzzle36_no_hand : (puzzle36 [] 5400).Wins ∧ ¬ (puzzle36 [] 5401).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 栗子球用掉之后，对手没有手卡可以丢弃，天罚发动不了 -/
theorem puzzle36_no_wrath :
    ((puzzle36 [kuriboh] 2400).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .activate 0 none, .pass, .pass, .toMain2, .ignite 0 [1] none]).map
      (fun s => (s.opp.hand.length, (s.step (.activateSet 0 none [0])).isSome,
        (s.step (.activateSet 0 none [])).isSome)) = some (0, false, false) := by decide

/-! ## 残局 37：魔法干扰阵和月之书

自己场上有青眼白龙，盖着魔法干扰阵，手卡是昼夜的大火灾（800 伤害）；对手 3000 基本分，盖着月之书。

先发动昼夜的大火灾的话，对手连锁月之书把青眼白龙变成里侧表示，手卡空了，魔法干扰阵发动不了：只有 800。
所以留着昼夜的大火灾：青眼白龙攻击，对手发动月之书，丢弃昼夜的大火灾发动魔法干扰阵，3000 正好。
没有手卡的话 1 点伤害也打不出。 -/

def puzzle37 (hand : List Card) (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand, spellTraps := [magicJammer.toSet] }
    { lp, spellTraps := [bookOfMoon.toSet] }

theorem puzzle37_line :
    (puzzle37 [ookazi] 3000).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 (some (.monster .mine 0)), .activateSet 0 none [0], .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle37_wins : (puzzle37 [ookazi] 3000).Wins := by win_search

theorem puzzle37_lp3001 : ¬ (puzzle37 [ookazi] 3001).Wins := by no_win_search

theorem puzzle37_without : ¬ (puzzle37 [] 1).Wins := by no_win_search

/-- 先发动昼夜的大火灾、对手连锁月之书的话，手卡空了，魔法干扰阵发动不了；
留着的话，丢弃它发动魔法干扰阵，昼夜的大火灾送去墓地 -/
theorem puzzle37_discard :
    ((puzzle37 [ookazi] 3000).run [.activate 0 none, .activateSet 0 (some (.monster .mine 0)),
      .activateSet 0 none [0]]).isNone ∧
    ((puzzle37 [ookazi] 3000).run [.toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 (some (.monster .mine 0)), .activateSet 0 none [0]]).map
      (fun s => (s.me.hand.length, s.me.grave.map Card.name)) = some (0, ["昼夜的大火灾"]) := by decide

/-! ## 残局 38：叠返

先攻的第一个回合，自己场上有里侧守备表示的热辣辣弓手（召唤·反转召唤成功时给与对方 500 伤害），
手卡也是热辣辣弓手；对手盖着叠返。

通常召唤的热辣辣弓手的效果会被叠返无效（热辣辣弓手被破坏）；反转召唤的热辣辣弓手的效果叠返无效不了：
只有 500，正好。 -/

def puzzle38 (lp : Nat) : State :=
  State.setup { monsters := [achachaArcher.toMonster .faceDown], hand := [achachaArcher] }
    { lp, spellTraps := [pullingTheRug.toSet] } (firstTurn := true)

theorem puzzle38_line : (puzzle38 500).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass] = true := by
  decide

theorem puzzle38_wins : (puzzle38 500).Wins := by win_search

theorem puzzle38_lp501 : ¬ (puzzle38 501).Wins := by no_win_search

/-- 反转召唤时的效果，叠返不能发动；通常召唤时的效果被叠返无效，那只热辣辣弓手被破坏 -/
theorem puzzle38_rug :
    ((puzzle38 500).run [.changePosition 0, .trigger 0 none, .activateSet 0 none]).isNone ∧
    ((puzzle38 500).run [.summon 0 [], .trigger 0 none, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.pos), s.me.grave.map Card.name, s.opp.lp)) =
      some ([.faceDown], ["热辣辣弓手"], 500) := by decide

/-! # 第九部分：检索和特殊召唤的魔法卡

星球改造（从卡组把 1 张场地魔法加入手卡）、增援、化石调查、召唤师的技艺（从卡组把 1 只满足条件的怪兽加入手卡）、
古之规则、磁力召唤圆 LV2、假种子、光子引导（从手卡把 1 只满足条件的怪兽特殊召唤）：
加入手卡、特殊召唤的是哪一张，效果结算时才选（`.choose`），不满足条件的卡选不了。
效果特殊召唤不占用通常召唤的次数，落穴也不能响应。 -/

/-! ## 残局 39：星球改造

自己场上有精灵剑士（地属性战士族，1400 攻）和魔法剑士 尼奥（光属性魔法师族，1700 攻），手卡是星球改造；
卡组里有大地力量（地属性怪兽攻击力上升 500）、草原（战士族、兽战士族攻击力上升 200）、
暗黑地带（暗属性怪兽攻击力上升 500）和光芒冲击（光属性怪兽攻击力上升 500）。
对手场上有攻击表示的破坏的石人（地属性岩石族，1500 攻）。

场地魔法对双方的怪兽都有效：拿大地力量的话，精灵剑士变成 1900，破坏的石人也变成 2000，谁都打不过它。
拿光芒冲击：尼奥变成 2200，打倒破坏的石人（700），精灵剑士直接攻击（1400），2100 正好。
卡组里只有大地力量的话，干脆不发动它：尼奥打倒破坏的石人（200），精灵剑士直接攻击，1600；只有草原的话 1800。 -/

/-- 卡组里的 4 张场地魔法 -/
def fieldSpells : List Card := [gaiaPower, sogen, mysticPlasmaZone, luminousSpark]

def puzzle39 (deck : List Card) (lp : Nat) : State :=
  State.setup { hand := [terraforming], deck, monsters := [celticGuardian.toMonster, neoTheMagicSwordsman.toMonster] }
    { lp, monsters := [destroyerGolem.toMonster] }

/-- 星球改造结算时选卡组的第 3 张（光芒冲击），发动它，尼奥攻击破坏的石人，精灵剑士直接攻击 -/
theorem puzzle39_line :
    (puzzle39 fieldSpells 2100).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 3 false)),
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle39_wins : (puzzle39 fieldSpells 2100).Wins := by win_search

theorem puzzle39_lp2101 : ¬ (puzzle39 fieldSpells 2101).Wins := by no_win_search

theorem puzzle39_gaia_power : (puzzle39 [gaiaPower] 1600).Wins ∧ ¬ (puzzle39 [gaiaPower] 1601).Wins :=
  ⟨by win_search, by no_win_search⟩

theorem puzzle39_sogen : (puzzle39 [sogen] 1800).Wins ∧ ¬ (puzzle39 [sogen] 1801).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 星球改造只能拿场地魔法，拿不了怪兽 -/
theorem puzzle39_no_monster :
    ((puzzle39 (alexandriteDragon :: fieldSpells) 2100).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).isNone := by decide

/-! ## 残局 40：光子引导和神圣防护罩

自己场上有精灵剑士（1400 攻），手卡是光子引导（速攻魔法：从手卡把 1 只 4 星以下的光属性怪兽攻击表示特殊召唤）
和紫翠玉龙（光属性，2000 攻）；对手盖着神圣防护罩 -反射镜力-。

在主要阶段把紫翠玉龙召唤出来的话，神圣防护罩会把两只一起破坏。光子引导是速攻魔法，战斗阶段也能发动：
先用精灵剑士攻击，对手发动神圣防护罩的话，再用光子引导特殊召唤紫翠玉龙攻击（2000）；
对手不发动的话，精灵剑士打进 1400，紫翠玉龙攻击时对手才发动。对手会选少的那个：1400 正好。
没有光子引导的话 1 点伤害也打不出。 -/

def puzzle40 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand, monsters := [celticGuardian.toMonster] } { lp, spellTraps := [mirrorForce.toSet] }

/-- 对手对精灵剑士的攻击发动神圣防护罩的话：战斗阶段发动光子引导，特殊召唤紫翠玉龙攻击 -/
theorem puzzle40_line :
    (puzzle40 [photonLead, alexandriteDragon] 2000).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle40_wins : (puzzle40 [photonLead, alexandriteDragon] 1400).Wins := by win_search

theorem puzzle40_lp1401 : ¬ (puzzle40 [photonLead, alexandriteDragon] 1401).Wins := by no_win_search

theorem puzzle40_without : ¬ (puzzle40 [alexandriteDragon] 1).Wins := by no_win_search

/-! ## 残局 41：召唤师的技艺、古之规则和落穴

手卡是召唤师的技艺（从卡组把 1 只 5 星以上的通常怪兽加入手卡）、古之规则（从手卡把 1 只 5 星以上的通常怪兽特殊召唤）
和紫翠玉龙（4 星，2000 攻）；卡组里有超传导恐兽（8 星，3300 攻，效果怪兽）和青眼白龙（8 星，3000 攻，通常怪兽）。
对手盖着落穴（对方通常召唤、反转召唤攻击力 1000 以上的怪兽时，把它破坏）。

召唤师的技艺只能拿青眼白龙（超传导恐兽是效果怪兽），古之规则把它特殊召唤出来，落穴不能响应特殊召唤；
通常召唤的紫翠玉龙会被落穴破坏：3000 正好。对手没有落穴的话 5000。 -/

def puzzle41 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup
    { hand := [summonersArt, ancientRules, alexandriteDragon], deck := [superConductorTyranno, blueEyesWhiteDragon] }
    { lp, spellTraps := oppSet }

/-- 召唤师的技艺拿卡组的第 1 张（青眼白龙），古之规则特殊召唤手卡的第 1 张（青眼白龙） -/
theorem puzzle41_line :
    (puzzle41 [trapHole.toSet] 3000).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle41_wins : (puzzle41 [trapHole.toSet] 3000).Wins := by win_search

theorem puzzle41_lp3001 : ¬ (puzzle41 [trapHole.toSet] 3001).Wins := by no_win_search

theorem puzzle41_no_trap : (puzzle41 [] 5000).Wins ∧ ¬ (puzzle41 [] 5001).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 召唤师的技艺拿不了超传导恐兽（效果怪兽），古之规则特殊召唤不了紫翠玉龙（4 星） -/
theorem puzzle41_filters :
    ((puzzle41 [trapHole.toSet] 3000).run [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).isNone ∧
    ((puzzle41 [trapHole.toSet] 3000).run [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .activate 0 none, .pass, .pass, .choose (some (.hand 0 false))]).isNone := by decide

/-! # 第十部分：按系列检索和特殊召唤

「从卡组把 1 只「元素英雄」怪兽加入手卡」（E-紧急呼唤）这样按系列（字段）选卡的效果，选的卡必须属于那个系列
（`Card.series`，按卡牌数据填）。宝石犰狳属于「宝石」系列，但不是「宝石骑士」。 -/

/-! ## 残局 42：E-紧急呼唤和古之规则

自己场上有精灵剑士（1400 攻）和元素英雄 羽翼侠（1000 攻），手卡是 E-紧急呼唤（从卡组把 1 只「元素英雄」怪兽加入手卡）
和古之规则；卡组里有青眼白龙、元素英雄 金刃侠（7 星，2600 攻，贯穿，效果怪兽）、元素英雄 新宇侠（7 星，2500 攻，通常怪兽）
和元素英雄 电光侠（4 星，1600 攻）。对手场上有里侧守备表示的睡狮子（守备力 1700）。

对手场上有怪兽，就得先打倒睡狮子才能直接攻击，电光侠的 1600 打不过它。E-紧急呼唤拿新宇侠，古之规则特殊召唤它
（金刃侠是效果怪兽，古之规则叫不出来；青眼白龙不是元素英雄，E-紧急呼唤拿不了），新宇侠打倒睡狮子，
精灵剑士和羽翼侠直接攻击：2400 正好。没有古之规则的话，只能拿金刃侠、解放精灵剑士和羽翼侠上级召唤，贯穿只有 900。 -/

/-- 卡组：青眼白龙、元素英雄 金刃侠、元素英雄 新宇侠、元素英雄 电光侠 -/
def heroDeck : List Card := [blueEyesWhiteDragon, elementalHEROBladedge, elementalHERONeos, elementalHEROSparkman]

def puzzle42 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand, deck := heroDeck, monsters := [celticGuardian.toMonster, elementalHEROAvian.toMonster] }
    { lp, monsters := [sleepingLion.toMonster .faceDown] }

/-- E-紧急呼唤拿卡组的第 2 张（新宇侠），古之规则特殊召唤它；新宇侠攻击睡狮子，另外两只直接攻击 -/
theorem puzzle42_line :
    (puzzle42 [eEmergencyCall, ancientRules] 2400).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.deck 2 false)), .activate 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle42_wins : (puzzle42 [eEmergencyCall, ancientRules] 2400).Wins := by win_search

theorem puzzle42_lp2401 : ¬ (puzzle42 [eEmergencyCall, ancientRules] 2401).Wins := by no_win_search

theorem puzzle42_bladedge : (puzzle42 [eEmergencyCall] 900).Wins ∧ ¬ (puzzle42 [eEmergencyCall] 901).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- E-紧急呼唤拿不了青眼白龙（不是元素英雄） -/
theorem puzzle42_not_hero :
    ((puzzle42 [eEmergencyCall, ancientRules] 2400).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).isNone := by decide

/-! ## 残局 43：守墓的侦察者

自己场上有里侧守备表示的守墓的侦察者（1200 攻。反转：从卡组把 1 只攻击力 1500 以下的「守墓」怪兽特殊召唤），
卡组里有守墓的侦察者、青眼白龙和守墓的长枪兵（1500 攻，贯穿）；对手场上有里侧守备表示的埴轮（守备力 500）。

反转召唤守墓的侦察者，效果特殊召唤守墓的长枪兵；长枪兵攻击埴轮，贯穿 1000，侦察者直接攻击 1200：2200 正好。
反过来让侦察者打倒埴轮、长枪兵直接攻击的话只有 1500。卡组里只有守墓的侦察者的话 1200。 -/

def puzzle43 (deck : List Card) (lp : Nat) : State :=
  State.setup { deck, monsters := [gravekeepersSpy.toMonster .faceDown] } { lp, monsters := [haniwa.toMonster .faceDown] }

/-- 卡组：守墓的侦察者、青眼白龙、守墓的长枪兵 -/
def gravekeeperDeck : List Card := [gravekeepersSpy, blueEyesWhiteDragon, gravekeepersSpearSoldier]

/-- 反转召唤，效果特殊召唤卡组的第 2 张（长枪兵）；长枪兵攻击埴轮，侦察者直接攻击 -/
theorem puzzle43_line :
    (puzzle43 gravekeeperDeck 2200).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 2 false)), .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle43_wins : (puzzle43 gravekeeperDeck 2200).Wins := by win_search

theorem puzzle43_lp2201 : ¬ (puzzle43 gravekeeperDeck 2201).Wins := by no_win_search

theorem puzzle43_spy_only : (puzzle43 [gravekeepersSpy] 1200).Wins ∧ ¬ (puzzle43 [gravekeepersSpy] 1201).Wins :=
  ⟨by win_search, by no_win_search⟩

/-! ## 残局 44：宝石犰狳、落穴和叠返

手卡是宝石犰狳（1700 攻；通常召唤成功时，可以从卡组把 1 只「宝石骑士」怪兽加入手卡）和古之规则，
卡组里有宝石犰狳、宝石骑士·红榴（4 星，1900 攻）和宝石骑士·白晶（7 星，2450 攻，通常怪兽）。

对手什么都没有的话：宝石犰狳拿白晶，古之规则特殊召唤它，1700 + 2450 = 4150。宝石犰狳不是「宝石骑士」，拿不了另一张宝石犰狳。
对手盖着落穴：落穴破坏宝石犰狳，但宝石犰狳的效果照样结算，拿来的白晶照样能特殊召唤：2450。
对手盖着叠返：发动效果的话，叠返让它无效并破坏宝石犰狳，什么都拿不到；所以干脆不发动，宝石犰狳直接攻击：1700。 -/

def puzzle44 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup { hand := [gemArmadillo, ancientRules], deck := [gemArmadillo, gemKnightGarnet, gemKnightCrystal] }
    { lp, spellTraps := oppSet }

/-- 对手对宝石犰狳的效果连锁落穴；效果结算时拿卡组的第 2 张（白晶），古之规则特殊召唤它 -/
theorem puzzle44_line :
    (puzzle44 [trapHole.toSet] 2450).isLethal [.summon 0 [], .trigger 0 none, .activateSet 0 none, .pass, .pass,
      .choose (some (.deck 2 false)), .activate 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle44_trap_hole : (puzzle44 [trapHole.toSet] 2450).Wins ∧ ¬ (puzzle44 [trapHole.toSet] 2451).Wins :=
  ⟨by win_search, by no_win_search⟩

theorem puzzle44_no_trap : (puzzle44 [] 4150).Wins ∧ ¬ (puzzle44 [] 4151).Wins :=
  ⟨by win_search, by no_win_search⟩

theorem puzzle44_rug : (puzzle44 [pullingTheRug.toSet] 1700).Wins ∧ ¬ (puzzle44 [pullingTheRug.toSet] 1701).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 宝石犰狳拿不了另一张宝石犰狳；对手用叠返的话，宝石犰狳被破坏，什么都没拿到 -/
theorem puzzle44_filters :
    ((puzzle44 [] 4150).run [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).isNone ∧
    ((puzzle44 [pullingTheRug.toSet] 1700).run [.summon 0 [], .trigger 0 none, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.hand.map Card.name, s.me.grave.map Card.name)) =
      some (0, ["古之规则"], ["宝石犰狳"]) := by decide


/-! # 第十一部分：按系列选卡，包括魔法陷阱卡

「从卡组把 1 张「卡通」卡加入手卡」（卡通目录）这样的效果，选的不只是怪兽：这个系列的魔法卡、陷阱卡也可以
（`CardSort.any`）；「1 张装备魔法卡」（名工 虎铁）、「1 张场地魔法卡」（惑星探查车）只选这种魔法卡（`CardSort.spell`），
「1 张「宝玉」魔法·陷阱卡」（虹之桥梁）只选这个系列的魔法卡和陷阱卡（`CardSort.spellTrap`）。
系列记在卡上（`Card.series`），魔法陷阱卡也有。 -/

/-! ## 残局 45：卡通目录

手卡是卡通目录（从卡组把 1 张「卡通」卡加入手卡）和强欲之壶，卡组从上到下是卡通鳄鱼（4 星，800 攻，通常怪兽）、
卡通目录、昼夜的大火灾、昼夜的大火灾（给与对手 800 伤害）。对手什么都没有。

卡通目录本身也是「卡通」卡：先用卡通目录拿另一张卡通目录，再用它拿卡通鳄鱼，卡组只剩两张昼夜的大火灾，
强欲之壶正好把它们抽上来：800 + 800，再加上卡通鳄鱼直接攻击 800，2400 正好。
先拿卡通鳄鱼的话，强欲之壶抽到的是卡通目录和一张昼夜的大火灾，卡组里再没有「卡通」卡，抽到的卡通目录发动不了。 -/

/-- 卡组：卡通鳄鱼、卡通目录、昼夜的大火灾、昼夜的大火灾 -/
def toonDeck : List Card := [toonAlligator, toonTableOfContents, ookazi, ookazi]

def puzzle45 (lp : Nat) : State :=
  State.setup { hand := [toonTableOfContents, potOfGreed], deck := toonDeck } { lp }

/-- 卡通目录拿卡组的第 1 张（卡通目录），它再拿第 0 张（卡通鳄鱼）；强欲之壶抽两张昼夜的大火灾 -/
theorem puzzle45_line :
    (puzzle45 2400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .activate 1 none, .pass, .pass, .choose (some (.deck 0 false)), .activate 0 none, .pass, .pass,
      .activate 1 none, .pass, .pass, .activate 1 none, .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle45_wins : (puzzle45 2400).Wins := by win_search

theorem puzzle45_lp2401 : ¬ (puzzle45 2401).Wins := by no_win_search

/-- 卡通目录拿到的卡通目录在手卡里（魔法卡也能拿）；昼夜的大火灾不是「卡通」卡，拿不了 -/
theorem puzzle45_filters :
    ((puzzle45 2400).run [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
      (fun s => (s.me.hand.map Card.name, s.me.deck.map Card.name)) =
      some (["强欲之壶", "卡通目录"], ["卡通鳄鱼", "昼夜的大火灾", "昼夜的大火灾"]) ∧
    ((puzzle45 2400).run [.activate 0 none, .pass, .pass, .choose (some (.deck 2 false))]).isNone := by decide

/-! ## 残局 46：名工 虎铁

自己场上有里侧守备表示的名工 虎铁（炎属性兽战士族，500 攻。反转：从卡组把 1 张装备魔法卡加入手卡）和精灵剑士
（地属性战士族，1400 攻）。卡组里有传说之剑（战士族，攻击力上升 300）、魔性之月（兽战士族，攻击力上升 300）、
昼夜的大火灾和灼热之枪（炎属性，攻击力上升 400）。对手什么都没有。

反转召唤名工 虎铁，拿灼热之枪装备给它：900 + 1400 = 2300 正好。传说之剑装备精灵剑士、魔性之月装备虎铁都只有 2200；
昼夜的大火灾不是装备魔法，拿不了。 -/

/-- 卡组：传说之剑、魔性之月、昼夜的大火灾、灼热之枪 -/
def equipDeck : List Card := [legendarySword, mysticalMoon, ookazi, burningSpear]

def puzzle46 (deck : List Card) (lp : Nat) : State :=
  State.setup { deck, monsters := [ironBlacksmithKotetsu.toMonster .faceDown, celticGuardian.toMonster] } { lp }

/-- 反转召唤，效果拿卡组的第 3 张（灼热之枪），装备给名工 虎铁，两只怪兽直接攻击 -/
theorem puzzle46_line :
    (puzzle46 equipDeck 2300).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 3 false)), .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle46_wins : (puzzle46 equipDeck 2300).Wins := by win_search

theorem puzzle46_lp2301 : ¬ (puzzle46 equipDeck 2301).Wins := by no_win_search

/-- 没有灼热之枪的话 2200 -/
theorem puzzle46_no_spear :
    (puzzle46 [legendarySword, mysticalMoon, ookazi] 2200).Wins ∧
      ¬ (puzzle46 [legendarySword, mysticalMoon, ookazi] 2201).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 名工 虎铁拿不了昼夜的大火灾（通常魔法，不是装备魔法） -/
theorem puzzle46_not_equip :
    ((puzzle46 equipDeck 2300).run [.changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 2 false))]).isNone := by decide

/-! ## 残局 47：惑星探查车

自己场上有惑星探查车（地属性机械族，1000 攻。起动效果：把这张卡解放，从卡组把 1 张场地魔法卡加入手卡）
和两只魔法剑士 尼奥（光属性，1700 攻），对手场上有攻击表示的双生精灵（地属性，1900 攻）。
卡组里有大地力量（地属性攻击力上升 500）、酸雨（地属性攻击力下降 500）、昼夜的大火灾和光芒冲击（光属性攻击力上升 500）。

不发动效果的话谁也打不过双生精灵。惑星探查车自己是地属性，但大地力量也让双生精灵变成 2400；
酸雨让双生精灵变成 1400：300 + 1700 = 2000；光芒冲击让两只魔法剑士 尼奥变成 2200：300 + 2200 = 2500 正好。 -/

/-- 卡组：大地力量、酸雨、昼夜的大火灾、光芒冲击 -/
def fieldDeck : List Card := [gaiaPower, acidicDownpour, ookazi, luminousSpark]

def puzzle47 (deck : List Card) (lp : Nat) : State :=
  State.setup { deck, monsters := [planetPathfinder.toMonster, neoTheMagicSwordsman.toMonster,
    neoTheMagicSwordsman.toMonster] } { lp, monsters := [geminiElf.toMonster] }

/-- 解放惑星探查车（代价是解放自己：`.ignite 0 [0] none`），拿卡组的第 3 张（光芒冲击）发动；
一只魔法剑士 尼奥攻击双生精灵，另一只直接攻击 -/
theorem puzzle47_line :
    (puzzle47 fieldDeck 2500).isLethal [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 3 false)),
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle47_wins : (puzzle47 fieldDeck 2500).Wins := by win_search

theorem puzzle47_lp2501 : ¬ (puzzle47 fieldDeck 2501).Wins := by no_win_search

/-- 没有光芒冲击的话，酸雨最好：2000；只有大地力量的话一点伤害也给不了 -/
theorem puzzle47_no_spark :
    (puzzle47 [gaiaPower, acidicDownpour, ookazi] 2000).Wins ∧
      ¬ (puzzle47 [gaiaPower, acidicDownpour, ookazi] 2001).Wins ∧ ¬ (puzzle47 [gaiaPower, ookazi] 1).Wins :=
  ⟨by win_search, by no_win_search, by no_win_search⟩

/-- 惑星探查车拿不了昼夜的大火灾（不是场地魔法） -/
theorem puzzle47_not_field :
    ((puzzle47 fieldDeck 2500).run [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 2 false))]).isNone := by
  decide

/-- **虹之桥梁**（从卡组把 1 张「宝玉」魔法·陷阱卡加入手卡）：卡组里的卡通目录、灼热之枪是魔法卡但不是「宝玉」，
青眼白龙是怪兽，都拿不了，所以发动不了 -/
theorem rainbowBridge_needs_crystal :
    ((State.setup { hand := [rainbowBridge], deck := [toonTableOfContents, burningSpear, blueEyesWhiteDragon] } {}).run
      [.activate 0 none]).isNone := by decide


/-! # 第十二部分：「除了……以外」和按陷阱卡的种类选卡

「从卡组把「子狸 当当」以外的 1 只兽族·2 星怪兽特殊召唤」这样的效果，写在「除了……以外」里的卡名不能选
（`CardFilter.except`）。「1 张反击陷阱」这样的条件只选这种陷阱卡（`CardSort.trap`）。 -/

/-! ## 残局 48：子狸 当当

自己场上有里侧守备表示的子狸 当当（兽族 2 星，0 攻。反转：从卡组把「子狸 当当」以外的 1 只兽族·2 星怪兽特殊召唤），
手卡是青眼白龙；卡组里有子狸 当当和巴比伦（兽族 2 星，700 攻）。对手什么都没有。

反转召唤子狸 当当，效果特殊召唤巴比伦，解放它们两只上级召唤青眼白龙：3000 正好。
效果不能特殊召唤另一只子狸 当当；卡组里只有子狸 当当的话，效果什么也叫不出来，一点伤害也给不了。 -/

def puzzle48 (deck : List Card) (lp : Nat) : State :=
  State.setup { hand := [blueEyesWhiteDragon], deck, monsters := [babyRaccoonTantan.toMonster .faceDown] } { lp }

/-- 反转召唤，效果特殊召唤卡组的第 1 张（巴比伦）；解放两只上级召唤青眼白龙，直接攻击 -/
theorem puzzle48_line :
    (puzzle48 [babyRaccoonTantan, meotoko] 3000).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 1 false)), .summon 0 [0, 1], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle48_wins : (puzzle48 [babyRaccoonTantan, meotoko] 3000).Wins := by win_search

theorem puzzle48_lp3001 : ¬ (puzzle48 [babyRaccoonTantan, meotoko] 3001).Wins := by no_win_search

/-- 效果特殊召唤不了另一只子狸 当当；卡组里只有子狸 当当的话一点伤害也给不了 -/
theorem puzzle48_except :
    ((puzzle48 [babyRaccoonTantan, meotoko] 3000).run [.changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false))]).isNone ∧ ¬ (puzzle48 [babyRaccoonTantan] 1).Wins :=
  ⟨by decide, by decide +kernel⟩

/-! ## 残局 49：武器召唤师

自己场上有里侧守备表示的武器召唤师（1600 攻。反转：从卡组把 1 张「守护者」卡加入手卡，
除了精灵剑士、守城的翼龙、翼龙、冥界的番人、可靠的守护者），手卡是光子引导（从手卡把 1 只光属性 4 星以下的怪兽
攻击表示特殊召唤）和精灵剑士（1400 攻）；卡组里有精灵剑士、核成守护者（地属性 4 星，1900 攻）、
金属守护者（5 星，1150 攻）和王室前的守护者（光属性 4 星，1650 攻）。对手什么都没有。

反转召唤武器召唤师，拿王室前的守护者，用光子引导特殊召唤它，再通常召唤手卡的精灵剑士：1600 + 1650 + 1400 = 4650 正好。
拿攻击力更高的核成守护者的话，只能通常召唤它或者精灵剑士其中一只：3500。卡组里的精灵剑士不能拿。 -/

/-- 卡组：精灵剑士、核成守护者、金属守护者、王室前的守护者 -/
def guardianDeck : List Card := [celticGuardian, koakiMeiruGuardian, metalGuardian, guardianOfTheThroneRoom]

def puzzle49 (lp : Nat) : State :=
  State.setup { hand := [photonLead, celticGuardian], monsters := [arsenalSummoner.toMonster .faceDown], deck := guardianDeck }
    { lp }

/-- 反转召唤，效果拿卡组的第 3 张（王室前的守护者），光子引导特殊召唤它，通常召唤精灵剑士，三只直接攻击 -/
theorem puzzle49_line :
    (puzzle49 4650).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.deck 3 false)),
      .activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle49_wins : (puzzle49 4650).Wins := by win_search

theorem puzzle49_lp4651 : ¬ (puzzle49 4651).Wins := by no_win_search

/-- 武器召唤师拿不了卡组里的精灵剑士 -/
theorem puzzle49_except :
    ((puzzle49 4650).run [.changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false))]).isNone := by decide

/-- **雷电哥哥**（光属性雷族 4 星。通常召唤成功时，可以从卡组把「雷电哥哥」以外的 1 只雷族·光属性·4 星怪兽加入手卡）：
卡组里只有另一只雷电哥哥和王室前的守护者（光属性 4 星，但是机械族）的话，效果发动不了 -/
theorem brohunder_except :
    ((State.setup { hand := [brohunder], deck := [brohunder, guardianOfTheThroneRoom] } {}).run
      [.summon 0 [], .trigger 0 none]).isNone := by decide

/-- **按陷阱卡的种类选卡**：「1 张反击陷阱」的条件选得到魔法干扰阵和叠返（反击陷阱），
选不到神圣防护罩 -反射镜力-（通常陷阱）和活死人的呼声（永续陷阱） -/
theorem counterTrap_filter :
    [mirrorForce, magicJammer, pullingTheRug, callOfTheHaunted].map ({ sort := .trap (some .counter) } : CardFilter).matches =
      [false, true, true, false] := by decide

/-! # 第十三部分：「这个卡名的卡 1 回合只能发动 1 张」

篝火（从卡组把 1 只 4 星以下的炎族怪兽加入手卡）这样的卡，发动过一张，这回合就不能再发动同名卡了
（`Card.once`）。不过发动被无效的话这次不算，还能再发动同名卡（`State.resolveBody_negated_once`）：
ygopro 也是这样处理的（`EFFECT_COUNT_CODE_OATH`），官方 Q&A 对「限制魔法・陷阱卡发动次数的效果」也是这样裁定的
（fid 11730：发动被无效的那一回合还能再发动一次）。怪兽效果的「1 回合只能使用 1 次」不一样，被无效也算用过（`State.used`）。 -/

/-! ## 残局 50：两张篝火

手卡是两张篝火（或者篝火和增援：从卡组把 1 只 4 星以下的战士族怪兽加入手卡）；卡组里有火炎木人18（炎族 4 星，1850 攻）
和暗魔界的战士 暗黑之剑（战士族 4 星，1800 攻）。对手盖着魔法干扰阵（魔法卡发动时，丢弃 1 张手卡发动，
那个发动无效并破坏），手卡是青眼白龙。

两张篝火是两次机会：第一张被魔法干扰阵无效的话，这次发动不算，第二张照样能发动，拿到火炎木人18：1850 正好。
对手不无效第一张的话，第一张就拿到了火炎木人18（这时第二张不能发动了）。
篝火和增援反而差一些：对手无效篝火，增援只能拿暗黑之剑，1800。 -/

def puzzle50 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand, deck := [blazingInpachi, darkBlade] }
    { lp, hand := [blueEyesWhiteDragon], spellTraps := [magicJammer.toSet] }

/-- 发动篝火，对手丢弃青眼白龙发动魔法干扰阵无效它；再发动另一张篝火拿火炎木人18，通常召唤，直接攻击 -/
theorem puzzle50_line :
    (puzzle50 [bonfire, bonfire] 1850).isLethal [.activate 0 none, .activateSet 0 none [0], .pass, .pass,
      .activate 0 none, .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle50_wins : (puzzle50 [bonfire, bonfire] 1850).Wins := by win_search

theorem puzzle50_lp1851 : ¬ (puzzle50 [bonfire, bonfire] 1851).Wins := by no_win_search

/-- 第一张篝火被无效之后，记下的卡名去掉了，第二张篝火可以发动 -/
theorem puzzle50_negated :
    ((puzzle50 [bonfire, bonfire] 1850).run [.activate 0 none, .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.locked, s.me.hand.map Card.name, (s.step (.activate 0 none)).isSome)) =
      some ([], ["篝火"], true) := by decide

/-- 第一张篝火结算了（拿到火炎木人18）的话，篝火这个卡名记着，第二张篝火这回合不能发动 -/
theorem puzzle50_resolved :
    ((puzzle50 [bonfire, bonfire] 1850).run [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.locked, s.me.hand.map Card.name, (s.step (.activate 0 none)).isSome)) =
      some (["篝火"], ["篝火", "火炎木人18"], false) := by decide

/-- 篝火和增援只能打出 1800：对手无效篝火，增援拿暗黑之剑 -/
theorem puzzle50_reinforcement :
    (puzzle50 [bonfire, reinforcementOfTheArmy] 1800).Wins ∧ ¬ (puzzle50 [bonfire, reinforcementOfTheArmy] 1801).Wins :=
  ⟨by win_search, by no_win_search⟩

end YuGiOh.Puzzles
