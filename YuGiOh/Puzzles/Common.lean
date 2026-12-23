import YuGiOh.Zones
import YuGiOh.RealCards
import YuGiOh.SplitSearch

/-!
# 游戏王：几个残局文件都要用的定义
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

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
