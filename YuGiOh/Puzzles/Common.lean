import YuGiOh.Zones
import YuGiOh.RealCards
import YuGiOh.SplitSearch

/-!
# 游戏王：几个残局文件都要用的定义
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-- 收录的怪兽效果都是规则允许发动的那几种（`IgnAbility.ok`、`QuickAbility.ok`、`TrigAbility.ok`）：没有哪张卡收录了
效果，却因为回合必定结束的证明（`TurnBound.lean`）管不了它而永远不能发动 -/
theorem monsters_ok : (monsters ++ extraMonsters).all (fun c => match c.kind with
    | .monster m => m.ignition.all (·.ok) && m.quick.all (·.ok) && m.trigger.all (·.ok)
    | _ => false) = true := by decide +kernel

/-- 表侧表示放在魔法与陷阱区的卡 -/
def faceUp (c : Card) : SetCard := { c.toSet with faceUp := true }

/-- 黑羽-东云之东风（Blackwing - Kochi the Daybreak）· 调整·效果怪兽 · 密码 41902352

特殊召唤的这张卡不能作为同调素材。

导入不了（模型没有这种限制），这里照着它的数值写：残局 73 里没有同调召唤，用不到它的效果。
差分测试把它当作真卡（`DiffTest.standIns`）。 -/
def kochiTheDaybreak : Card :=
  { name := "黑羽-东云之东风",
    kind := .monster { level := 4, atk := 700, dfn := 1500, race := .wingedBeast, attr := .dark, tuner := true },
    series := ["Blackwing"] }

end YuGiOh.Puzzles
