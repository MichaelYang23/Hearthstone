import YuGiOh.Zones
import YuGiOh.RealCards
import YuGiOh.SplitSearch

/-!
# 游戏王：几个残局文件都要用的定义
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-- 收录的手坑的效果都是规则允许发动的（`CardKind.effect?`、`Card.altEffect`）：没有哪张卡收录了效果，却因为回合必定结束的证明
（`TurnBound.lean`）管不了它而永远不能发动。怪兽在场上、墓地的效果没有这种限制，会让局面变大的效果用掉
`Player.effectsLeft` -/
theorem monsters_ok : (monsters ++ extraMonsters).all (fun c => match c.kind with
    | .monster m => m.handTrap.isNone || c.kind.effect?.isSome
    | _ => false) = true := by decide +kernel

/-- 收录的魔法卡、陷阱卡的效果（每一个可以选的效果，从场上送去墓地时的效果）也一样。后半句要再选卡的卡（`Follow.picks`），
前半句是「安全」的效果，或者发动时就选了对象（`Effect.reborn`），所以后半句总是处理得到（`Link.heavy`）；
墓地的效果（`GraveFx.follow`）也一样 -/
theorem spellTraps_ok : (spells ++ traps).all (fun c =>
    c.kind.effect?.isSome && (c.leaveFx.isNone || c.leaveAbility.isSome) &&
      (!c.follow.any Follow.picks || c.kind.effect?.all fun e =>
        e.safe || match e with | .reborn .. => true | _ => false) &&
      (c.graveFx.all fun g => !g.follow.any Follow.picks || g.effect.safe) &&
      (List.range c.alt.length).all fun k => (c.altEffect k).isSome) = true := by decide +kernel

/-- 表侧表示放在魔法与陷阱区的卡 -/
def faceUp (c : Card) : SetCard := { c.toSet with faceUp := true }

/-- 特殊召唤的怪兽（`Monster.sp`）：`o` 是从哪里特殊召唤的（不写的话是手卡） -/
def special (m : Monster) (o : Birth := .hand) : Monster := { m with sp := some o }

/-- 黑羽-东云之东风（Blackwing - Kochi the Daybreak）· 调整·效果怪兽 · 密码 41902352

特殊召唤的这张卡不能作为同调素材。

导入不了（模型没有这种限制），这里照着它的数值写：残局 73 里没有同调召唤，用不到它的效果。
差分测试把它当作真卡（`DiffTest.standIns`）。 -/
def kochiTheDaybreak : Card :=
  { name := "黑羽-东云之东风",
    kind := .monster { level := 4, atk := 700, dfn := 1500, race := .wingedBeast, attr := .dark, tuner := true },
    series := ["Blackwing"] }

end YuGiOh.Puzzles
