import YuGiOh.Theorems
import YuGiOh.RealCards

/-!
# 游戏王：用真实卡牌出的残局

每个残局都是「这回合能不能斩杀」的问题，卡全部来自 `RealCards.lean`（由真实卡牌数据生成）。

* 能斩杀的，给出一串动作，用 `decide` 让 Lean 执行规则检查它确实合法、确实斩杀；
* 不能斩杀的，用 `State.no_lethal` 证明：`State.hasLethal` 在预算（`TurnBound.lean`）
  以内搜索了**所有**动作序列，`decide +kernel` 让 Lean 的内核把这个搜索重新算一遍。
  搜索器的完备性和预算的上界都已经证明过，所以结论是「**无论怎么打都斩杀不了**」，
  而不是「我们试过的打法都不行」。

动作里的编号都从 0 开始：`.summon 0 []` 是通常召唤第 0 张手卡、不解放；
`.activate 1 (some (.monster .mine 0))` 是发动第 1 张手卡，对象是自己的第 0 只怪兽。
注意每用掉一张手卡，后面的手卡编号都会往前移一位。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 1：两次攻击 + 突进

对手 3400 基本分，场上没有怪兽。手卡是隼骑士（1000 攻，可以攻击两次）和突进。

解法：通常召唤隼骑士，用突进让它的攻击力变成 1700，进入战斗阶段攻击两次，1700 × 2 = 3400。
-/

def puzzle1 : State :=
  { me := { hand := [hayabusaKnight, rushRecklessly] }
    opp := { lp := 3400 } }

theorem puzzle1_lethal :
    puzzle1.isLethal [.summon 0 [], .activate 0 (some (.monster .mine 0)), .toBattle,
      .attack 0 none, .attack 0 none] = true := by decide

/-- 突进也可以在战斗阶段发动（它是速攻魔法），但必须在第一次攻击之前：
攻击一次之后再发动，伤害只有 1000 + 1700 = 2700 -/
theorem puzzle1_late :
    puzzle1.isLethal [.summon 0 [], .toBattle, .attack 0 none,
      .activate 0 (some (.monster .mine 0)), .attack 0 none] = false := by decide

/-! ## 残局 2：黑洞 + 死者苏生

对手 5000 基本分，场上有一只青眼白龙（3000 攻）。手卡是黑洞、死者苏生、紫翠玉龙（4 星，2000 攻）。

解法：黑洞把双方的怪兽全部破坏，青眼白龙进了**对手的**墓地；死者苏生以对手墓地的青眼白龙为对象，
在自己场上特殊召唤；通常召唤紫翠玉龙；两只怪兽直接攻击，3000 + 2000 = 5000。
-/

def puzzle2 : State :=
  { me := { hand := [darkHole, monsterReborn, alexandriteDragon] }
    opp := { lp := 5000, monsters := [blueEyesWhiteDragon.toMonster] } }

theorem puzzle2_lethal :
    puzzle2.isLethal [.activate 0 none, .activate 0 (some (.grave .opp 0)), .summon 0 [],
      .toBattle, .attack 0 none, .attack 1 none] = true := by decide

/-- 对手多 100 基本分就斩杀不了了：无论按什么顺序、以什么为对象发动、召唤还是盖放、攻击谁，
伤害都到不了 5100 -/
theorem puzzle2_plus100_no_lethal :
    ∀ as, ({ puzzle2 with opp := { puzzle2.opp with lp := 5100 } } : State).isLethal as = false :=
  State.no_lethal (by decide +kernel)

/-! ## 残局 3：先攻的第一个回合

先攻玩家的第一个回合不能进行战斗阶段。自己场上有青眼白龙，手卡是昼夜的大火灾（800 伤害）和火星（200 伤害）。
对手 1000 基本分的话，两张烧血魔法正好斩杀；1100 基本分的话，场上的青眼白龙也帮不上忙。
-/

def puzzle3 (lp : Nat) : State :=
  { me := { hand := [ookazi, sparks], monsters := [blueEyesWhiteDragon.toMonster] }
    opp := { lp }, firstTurn := true }

theorem puzzle3_lethal : (puzzle3 1000).isLethal [.activate 0 none, .activate 0 none] = true := by
  decide

theorem puzzle3_no_lethal : ∀ as, (puzzle3 1100).isLethal as = false :=
  State.no_lethal (by decide +kernel)

/-- 这个结论也可以直接从一般的规则定理 `State.firstTurn_no_attack` 得到一部分：
这个局面下任何合法的动作序列里都没有攻击 -/
theorem puzzle3_no_attack (lp : Nat) {as : List Action} {t : State}
    (h : (puzzle3 lp).run as = some t) : ∀ a ∈ as, a.isAttack = false :=
  (State.firstTurn_no_attack h rfl (by simp [puzzle3])).1

/-! ## 残局 4：贯穿 + 『守备』封禁

对手 1300 基本分，场上有一只里侧守备表示的岩石巨兵（1300 攻 / 2000 守）。
自己场上有元素英雄 金刃侠（2600 攻，贯穿），手卡是『守备』封禁。

直接攻击里侧的岩石巨兵：它被翻开，贯穿伤害只有 2600 - 2000 = 600。
先用『守备』封禁把它变成攻击表示，再攻击：2600 - 1300 = 1300，正好斩杀。
-/

def puzzle4 : State :=
  { me := { hand := [stopDefense], monsters := [elementalHEROBladedge.toMonster] }
    opp := { lp := 1300, monsters := [giantSoldierOfStone.toMonster .faceDown] } }

theorem puzzle4_lethal :
    puzzle4.isLethal [.activate 0 (some (.monster .opp 0)), .toBattle, .attack 0 (some 0)] = true := by
  decide

theorem puzzle4_pierce_only :
    puzzle4.isLethal [.toBattle, .attack 0 (some 0)] = false := by decide

/-- 没有『守备』封禁就斩杀不了 -/
theorem puzzle4_without_spell :
    ∀ as, ({ puzzle4 with me := { puzzle4.me with hand := [] } } : State).isLethal as = false :=
  State.no_lethal (by decide +kernel)

/-! ## 残局 5：强欲之壶

局面是公开信息，所以卡组的顺序也是已知的。对手 1300 基本分。手卡只有强欲之壶，
卡组最上面两张是火球（500 伤害）和昼夜的大火灾（800 伤害）。
-/

def puzzle5 : State :=
  { me := { hand := [potOfGreed], deck := [hinotama, ookazi, blueEyesWhiteDragon] }
    opp := { lp := 1300 } }

theorem puzzle5_lethal :
    puzzle5.isLethal [.activate 0 none, .activate 0 none, .activate 0 none] = true := by decide

/-! ## 残局 6：解放召唤

对手 3000 基本分，场上没有怪兽。自己场上有魔法灯（400 攻）和百足虫（300 攻），手卡是青眼白龙（8 星）。

两只小怪兽直接攻击只有 700 伤害；把它们解放掉上级召唤青眼白龙，直接攻击 3000。
-/

def puzzle6 : State :=
  { me := { hand := [blueEyesWhiteDragon], monsters := [mysticLamp.toMonster, leghul.toMonster] }
    opp := { lp := 3000 } }

theorem puzzle6_lethal :
    puzzle6.isLethal [.summon 0 [0, 1], .toBattle, .attack 0 none] = true := by decide

/-- 解放的数量必须正好：8 星怪兽只解放 1 只是不合法的 -/
theorem puzzle6_one_tribute : puzzle6.step (.summon 0 [0]) = none := by decide

end YuGiOh.Puzzles
