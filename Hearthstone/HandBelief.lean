import Hearthstone.Random

/-!
# 对手的每张手牌留了多久（第 18 条）
-/

namespace Hearthstone.Hidden

open Hearthstone

/-- 当前玩家做了动作 `a` 以后，他的每张手牌的记录（和手牌的顺序一样）：打出第 `i` 张就去掉第 `i` 条，
做完以后手牌有 `n` 张，多出来的是新抽的，记成 `fresh`，接在后面 -/
def trackHand {α : Type} (fresh : α) (slots : List α) (a : Action) (n : Nat) : List α :=
  let r := match a with
    | .play i _ _ _ => slots.eraseIdx i
    | _ => slots
  r ++ List.replicate (n - r.length) fresh

end Hearthstone.Hidden
