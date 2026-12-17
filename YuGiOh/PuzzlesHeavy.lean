import YuGiOh.Zones
import YuGiOh.RealCards

/-!
# 游戏王：内存用得最多的残局

和 `Puzzles.lean` 一样的残局（同一个命名空间 `YuGiOh.Puzzles`，差分测试照样收集），只是单独放在这个文件里：
一个文件里的定理是同时证明的，内存叠在一起。这里的残局一道就要很多内存（残局 42 的「2401 赢不了」一次检查整个局面的话
约 11 GB；现在按第一步分开检查，`State.no_win_split`，编译这个文件的峰值约 5.4 GB），
`Puzzles.lean` 导入这个文件，所以先编译这里，再编译别的残局，峰值不会叠加。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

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

theorem puzzle42_wins : (puzzle42 [eEmergencyCall, ancientRules] 2400).Wins := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- 按第一步分开检查（`State.no_win_split`），每次内核检查的内存少很多 -/
theorem puzzle42_lp2401 : ¬ (puzzle42 [eEmergencyCall, ancientRules] 2401).Wins := by
  refine State.no_win_split [.activate 0 none [], .changePosition 0, .changePosition 1, .toBattle] ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide +kernel

theorem puzzle42_bladedge : (puzzle42 [eEmergencyCall] 900).Wins ∧ ¬ (puzzle42 [eEmergencyCall] 901).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- E-紧急呼唤拿不了青眼白龙（不是元素英雄） -/
theorem puzzle42_not_hero :
    ((puzzle42 [eEmergencyCall, ancientRules] 2400).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).isNone := by decide

end YuGiOh.Puzzles
