import YuGiOh.Theorems
import YuGiOh.RealCards

/-!
# 游戏王：用真实卡牌出的残局

每个残局都是「这回合能不能赢」的问题，卡全部来自 `RealCards.lean`（由真实卡牌数据生成）。
对手可以用盖放的陷阱卡、速攻魔法和手卡里的手坑响应，所以「能赢」的意思是 `State.Wins`：
**无论对手怎么应对**，回合玩家都有办法让对手的基本分变成 0。

结论都用 `decide +kernel` 证明：Lean 的内核把博弈树搜索（`State.hasWin`）完整地算一遍。
搜索的可靠性和完备性都已经证明过（`State.hasWin_iff`），所以

* `p.Wins` 的意思是「有必胜的打法」，
* `¬ p.Wins` 的意思是「**无论回合玩家怎么打，对手都有办法不输**」，不是「我们试过的打法都不行」。

动作里的编号都从 0 开始：`.summon 0 []` 是通常召唤第 0 张手卡、不解放；
`.activate 1 (some (.monster .mine 0))` 是发动第 1 张手卡，对象是自己的第 0 只怪兽；
`.activateSet 0 none` 是发动魔法与陷阱区里的第 0 张卡。注意每用掉一张卡，后面的编号都会往前移一位。
一串动作里双方的动作写在一起：每打开一个响应窗口，双方都要表态，不连锁就写 `.pass`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! # 第一部分：对手没有可以响应的卡

第一阶段的六个残局。对手什么都没有，但每个响应窗口里双方仍然要轮流放弃。 -/

/-! ## 残局 1：两次攻击 + 突进

对手 3400 基本分，场上没有怪兽。手卡是隼骑士（1000 攻，可以攻击两次）和突进。
通常召唤隼骑士，用突进让它的攻击力变成 1700，进入战斗阶段攻击两次，1700 × 2 = 3400。 -/

def puzzle1 : State := State.setup { hand := [hayabusaKnight, rushRecklessly] } { lp := 3400 }

/-- 一条完整的打法：召唤成功、发动突进、进入战斗阶段、每次攻击宣言和伤害计算前，双方都放弃连锁 -/
theorem puzzle1_line :
    puzzle1.isLethal [.summon 0 [], .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle1_wins : puzzle1.Wins := by decide +kernel

/-! ## 残局 2：黑洞 + 死者苏生

对手场上有一只青眼白龙（3000 攻）。手卡是黑洞、死者苏生、紫翠玉龙（4 星，2000 攻）。
黑洞把双方的怪兽全部破坏，死者苏生把对手墓地的青眼白龙特殊召唤到自己场上，再通常召唤紫翠玉龙，
两只怪兽直接攻击，3000 + 2000 = 5000。对手多 100 基本分就赢不了了。 -/

def puzzle2 (lp : Nat) : State :=
  State.setup { hand := [darkHole, monsterReborn, alexandriteDragon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle2_wins : (puzzle2 5000).Wins := by decide +kernel

theorem puzzle2_plus100 : ¬ (puzzle2 5100).Wins := by decide +kernel

/-! ## 残局 3：先攻的第一个回合

先攻玩家的第一个回合不能进行战斗阶段。自己场上有青眼白龙，手卡是昼夜的大火灾（800 伤害）和火星（200 伤害）。 -/

def puzzle3 (lp : Nat) : State :=
  State.setup { hand := [ookazi, sparks], monsters := [blueEyesWhiteDragon.toMonster] } { lp }
    (firstTurn := true)

theorem puzzle3_wins : (puzzle3 1000).Wins := by decide +kernel

theorem puzzle3_no_win : ¬ (puzzle3 1100).Wins := by decide +kernel

/-! ## 残局 4：贯穿 + 『守备』封禁

对手 1300 基本分，场上有一只里侧守备表示的岩石巨兵（1300 攻 / 2000 守）。
自己场上有元素英雄 金刃侠（2600 攻，贯穿）。直接攻击里侧的岩石巨兵，贯穿伤害只有 2600 - 2000 = 600；
先用『守备』封禁把它变成攻击表示，再攻击：2600 - 1300 = 1300。 -/

def puzzle4 (hand : List Card) : State :=
  State.setup { hand, monsters := [elementalHEROBladedge.toMonster] }
    { lp := 1300, monsters := [giantSoldierOfStone.toMonster .faceDown] }

theorem puzzle4_wins : (puzzle4 [stopDefense]).Wins := by decide +kernel

theorem puzzle4_without_spell : ¬ (puzzle4 []).Wins := by decide +kernel

/-! ## 残局 5：强欲之壶

局面是公开信息，卡组的顺序也是已知的。对手 1300 基本分。手卡只有强欲之壶，
卡组最上面两张是火球（500 伤害）和昼夜的大火灾（800 伤害）。 -/

def puzzle5 : State :=
  State.setup { hand := [potOfGreed], deck := [hinotama, ookazi, blueEyesWhiteDragon] } { lp := 1300 }

theorem puzzle5_wins : puzzle5.Wins := by decide +kernel

/-! ## 残局 6：解放召唤

自己场上有魔法灯（400 攻）和百足虫（300 攻），手卡是青眼白龙（8 星）。
两只小怪兽直接攻击只有 700 伤害；把它们解放掉上级召唤青眼白龙，直接攻击 3000。 -/

def puzzle6 : State :=
  State.setup { hand := [blueEyesWhiteDragon], monsters := [mysticLamp.toMonster, leghul.toMonster] }
    { lp := 3000 }

theorem puzzle6_wins : puzzle6.Wins := by decide +kernel

/-- 解放的数量必须正好：8 星怪兽只解放 1 只是不合法的 -/
theorem puzzle6_one_tribute : puzzle6.step (.summon 0 [0]) = none := by decide

/-! # 第二部分：对手会响应 -/

/-! ## 残局 7：先拆陷阱，再攻击

对手 3000 基本分，盖放着神圣防护罩 -反射镜力-（对方怪兽宣言攻击时，破坏对方场上全部攻击表示怪兽）。
自己场上有青眼白龙，手卡是旋风。

神圣防护罩只能在宣言攻击时发动，所以在主要阶段发动旋风时，对手没有办法连锁它，只能看着它被破坏。
先攻击的话，对手发动神圣防护罩，青眼白龙被破坏，旋风也救不了它。 -/

def puzzle7 (hand : List Card) : State :=
  State.setup { hand, monsters := [blueEyesWhiteDragon.toMonster] }
    { lp := 3000, spellTraps := [mirrorForce.toSet] }

/-- 一条打法：旋风破坏神圣防护罩（对手不能连锁），然后直接攻击 -/
theorem puzzle7_line :
    (puzzle7 [mysticalSpaceTyphoon]).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle7_wins : (puzzle7 [mysticalSpaceTyphoon]).Wins := by decide +kernel

theorem puzzle7_without_mst : ¬ (puzzle7 []).Wins := by decide +kernel

/-- 先攻击就晚了：宣言攻击之后，无论怎么打，对手都有办法不输 -/
theorem puzzle7_attack_first :
    ∀ t, (puzzle7 [mysticalSpaceTyphoon]).run [.toBattle, .pass, .pass, .attack 0 none] = some t →
      ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-- 对手的应对：发动神圣防护罩，青眼白龙被破坏 -/
theorem puzzle7_mirror_force :
    ((puzzle7 [mysticalSpaceTyphoon]).run [.toBattle, .pass, .pass, .attack 0 none,
      .pass, .activateSet 0 none, .pass, .pass]).map (·.me.monsters.length) = some 0 := by decide

/-! ## 残局 8：栗子球

对手 3000 基本分，手卡里有栗子球（伤害计算时丢弃，这次战斗不受伤害）。
自己场上有青眼白龙（3000 攻）和黑魔导（2500 攻），手卡是突进（速攻魔法，攻击力上升 700）。

栗子球只能挡一次攻击。没有突进的话，对手用栗子球挡下青眼白龙，黑魔导的 2500 不够；
有突进的话，被栗子球挡下的是哪一只，另一只都能造成 3000 以上的伤害。 -/

def puzzle8 (hand : List Card) : State :=
  State.setup { hand, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster] }
    { lp := 3000, hand := [kuriboh] }

theorem puzzle8_wins : (puzzle8 [rushRecklessly]).Wins := by decide +kernel

theorem puzzle8_without_rush : ¬ (puzzle8 []).Wins := by decide +kernel

/-! ## 残局 9：盗贼的七道具对魔法筒

对手 3000 基本分，盖放着魔法筒（攻击无效，给与攻击怪兽攻击力数值的伤害）。
自己场上有青眼白龙，魔法与陷阱区盖放着盗贼的七道具（反击陷阱：支付 1000 基本分，无效陷阱卡的发动）。

青眼白龙攻击时对手发动魔法筒，自己连锁盗贼的七道具把它无效，攻击继续，3000 伤害。
但如果自己只剩 1000 基本分：支付代价之后基本分是 0，自己先输了。 -/

def puzzle9 (lp : Nat) : State :=
  State.setup { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [sevenToolsOfTheBandit.toSet] }
    { lp := 3000, spellTraps := [magicCylinder.toSet] }

theorem puzzle9_wins : (puzzle9 3000).Wins := by decide +kernel

theorem puzzle9_lp1000 : ¬ (puzzle9 1000).Wins := by decide +kernel

theorem puzzle9_lp1001 : (puzzle9 1001).Wins := by decide +kernel

/-! ## 残局 10：拆不掉的威吓之咆哮

对手 3000 基本分，盖放着威吓之咆哮（这回合对方不能宣言攻击）。自己场上有青眼白龙，手卡是旋风。

和残局 7 不同，威吓之咆哮没有发动时点的限制：对旋风连锁发动就行。旋风最后结算时，它已经不在场上了。
要赢，得用盗贼的七道具无效它的发动。 -/

def puzzle10 (sets : List SetCard) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [mysticalSpaceTyphoon], spellTraps := sets }
    { lp := 3000, spellTraps := [threateningRoar.toSet] }

/-- 对手的应对：对旋风连锁发动威吓之咆哮。连锁结算之后，自己这回合不能宣言攻击 -/
theorem puzzle10_roar :
    ((puzzle10 []).run [.activate 0 (some (.spellTrap .opp 0)), .activateSet 0 none, .pass, .pass]).map
      (·.me.cannotAttack) = some true := by decide

theorem puzzle10_no_win : ¬ (puzzle10 []).Wins := by decide +kernel

theorem puzzle10_seven_tools : (puzzle10 [sevenToolsOfTheBandit.toSet]).Wins := by decide +kernel

/-! ## 残局 11：落穴管不了特殊召唤

对手盖放着落穴（对方通常召唤、反转召唤攻击力 1000 以上的怪兽时，破坏它）。
自己的墓地里有青眼白龙，手卡是变形斗士·狼人（4 星，1900 攻）和死者苏生。

通常召唤的狼人会被落穴破坏，死者苏生特殊召唤的青眼白龙不会。对手 3000 基本分的话，青眼白龙直接攻击就够了；
4900 基本分需要两只怪兽都打到，落穴不会放过狼人。 -/

def puzzle11 (lp : Nat) : State :=
  State.setup { hand := [geneWarpedWarwolf, monsterReborn], grave := [blueEyesWhiteDragon] }
    { lp, spellTraps := [trapHole.toSet] }

theorem puzzle11_wins : (puzzle11 3000).Wins := by decide +kernel

theorem puzzle11_no_win : ¬ (puzzle11 4900).Wins := by decide +kernel

/-! ## 残局 12：魔宫的贿赂

对手盖放着魔宫的贿赂（反击陷阱：对方发动魔法、陷阱卡时，无效那次发动，对方抽 1 张）。
手卡是昼夜的大火灾（800）、火球（500）、火星（200），卡组最上面是另一张火球。

手卡的伤害一共 1500。对手 1300 基本分时，对手无效昼夜的大火灾，只剩 700，再抽到的火球也只到 1200；
对手 1200 基本分时，正好够：被无效哪一张都不怕，**贿赂让自己抽的那张卡**补上了差额。
卡组是空的话，1200 也赢不了。 -/

def puzzle12 (lp : Nat) (deck : List Card) : State :=
  State.setup { hand := [ookazi, hinotama, sparks], deck } { lp, spellTraps := [darkBribe.toSet] }

theorem puzzle12_wins : (puzzle12 1200 [hinotama]).Wins := by decide +kernel

theorem puzzle12_no_win : ¬ (puzzle12 1300 [hinotama]).Wins := by decide +kernel

theorem puzzle12_empty_deck : ¬ (puzzle12 1200 []).Wins := by decide +kernel

end YuGiOh.Puzzles
