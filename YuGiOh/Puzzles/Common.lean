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
`Player.effectsLeft`。怪兽卡从手卡发动的效果的栏目在 `Card` 和 `MonsterSpec.handUse` 里写的一样，所以回到手卡时恢复原样
（`Card.handUse_back`） -/
theorem monsters_ok : (monsters ++ extraMonsters).all (fun c => match c.kind with
    | .monster m => (m.handTrap.isNone || c.kind.effect?.isSome) && c.handUse == m.handUse
    | _ => false) = true := by decide +kernel

/-- 收录的魔法卡、陷阱卡的效果（每一个可以选的效果，从场上送去墓地时的效果）也一样；后半句要再选卡的卡（`Next.pick`），
后半句是「安全」的效果，所以总是处理得到（`State.sequel`）；墓地的效果（`GraveFx.follow`）也一样。
前半句会让局面变大的话，发动时另外用掉次数（`Card.fee`） -/
theorem spellTraps_ok : (spells ++ traps).all (fun c =>
    let ok := fun (f : Follow) => match f.next with | .pick e .. => e.safe | _ => true
    c.kind.effect?.isSome && (c.leaveFx.isNone || c.leaveAbility.isSome) && c.follow.all ok &&
      (c.graveFx.all fun g => g.follow.all ok && g.on.all fun w => w.follow.all ok) &&
      (List.range c.alt.length).all fun k => (c.altEffect k).isSome) = true := by decide +kernel

/-- 表侧表示放在魔法与陷阱区的卡 -/
def faceUp (c : Card) : SetCard := { c.toSet with faceUp := true }

/-- 特殊召唤的怪兽（`Monster.sp`）：`o` 是从哪里特殊召唤的（不写的话是手卡） -/
def special (m : Monster) (o : Birth := .hand) : Monster := { m with sp := some o }

end YuGiOh.Puzzles
