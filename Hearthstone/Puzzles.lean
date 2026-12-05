import Hearthstone.Cards
import Hearthstone.Solver
import Hearthstone.TurnBound

/-!
# 斩杀谜题

每道题都给出：
* 一个局面；
* 一个斩杀序列，以及 Lean 对它的检查（`by decide`：Lean 的内核把这串动作从头执行一遍）；
* 一些「怎么打都不行」的结论。它们由搜索器的完备性（`Solver.lean`）
  和回合内动作数的上界（`TurnBound.lean`）保证，不限步数。

想看搜索器找到的解，可以把文件里的 `#eval` 打开。
-/

namespace Hearthstone.Puzzles

open Hearthstone Hearthstone.Cards

/-! ## 谜题一：先解嘲讽

对手 8 血，场上一个 2/3 嘲讽。
我方 6 费，场上一个可以攻击的 4/4；手牌：冰刺（2 费 3 伤）、突袭者（3 费 3/1 冲锋）、火花（1 费 2 伤）。
-/

def puzzle1 : State where
  me :=
    { mana := 6, maxMana := 6
      hand := [iceShard, raider, spark]
      board := [{ name := "老兵", atk := 4, hp := 4, maxHp := 4 }] }
  opp :=
    { hero := { hp := 8 }
      board := [{ name := "卫士", atk := 2, hp := 3, maxHp := 3, taunt := true }] }

/-- 解法：冰刺解掉嘲讽，然后全部打脸：4 + 3 + 2 = 9 ≥ 8。
注意每打出一张牌，后面手牌的编号会前移。 -/
def solution1 : List Action :=
  [ .play 0 (some (.minion .enemy 0)),   -- 冰刺打死 2/3 嘲讽
    .attack 0 (.hero .enemy),            -- 老兵打脸，对手 8 → 4
    .play 0 none,                        -- 突袭者（冲锋）
    .attack 1 (.hero .enemy),            -- 突袭者打脸，对手 4 → 1
    .play 0 (some (.hero .enemy)) ]      -- 火花打脸，对手 1 → 0

theorem puzzle1_lethal : puzzle1.isLethal solution1 = true := by decide

/-- 搜索器（`findLethal 5 puzzle1`）找到的另一种解法：
法术全部打脸，让老兵去撞嘲讽，突袭者打脸：3 + 2 + 3 = 8。 -/
def solution1' : List Action :=
  [ .play 0 (some (.hero .enemy)),       -- 冰刺打脸，对手 8 → 5
    .play 0 none,                        -- 突袭者（冲锋）
    .play 0 (some (.hero .enemy)),       -- 火花打脸，对手 5 → 3
    .attack 0 (.minion .enemy 0),        -- 老兵撞死 2/3 嘲讽
    .attack 1 (.hero .enemy) ]           -- 突袭者打脸，对手 3 → 0

theorem puzzle1_lethal' : puzzle1.isLethal solution1' = true := by decide

/-- 不存在 4 步以内的斩杀：所以这道题最短也要 5 步 -/
theorem puzzle1_no_short_lethal :
    ∀ as : List Action, as.length ≤ 4 → puzzle1.isLethal as = false :=
  noLethalAfter_spec (pre := []) (by decide)

-- #eval findLethal 5 puzzle1

/-! ## 谜题二：圣盾与顺序

对手 5 血，场上一个 2/2 嘲讽圣盾。
我方 2 费，场上一个 3/3 和一个 2/2（都可以攻击）；手牌：火花（1 费 2 伤）、弓箭手（1 费 1/1，战吼 1 伤）。

关键是不能把火花的 2 点伤害浪费在圣盾上：圣盾要用弓箭手的 1 点伤害去破。
-/

def puzzle2 : State where
  me :=
    { mana := 2, maxMana := 2
      hand := [spark, archer]
      board := [{ name := "战士", atk := 3, hp := 3, maxHp := 3 },
                { name := "学徒", atk := 2, hp := 2, maxHp := 2 }] }
  opp :=
    { hero := { hp := 5 }
      board := [{ name := "圣盾卫士", atk := 2, hp := 2, maxHp := 2,
                  taunt := true, divineShield := true }] }

def solution2 : List Action :=
  [ .play 1 (some (.minion .enemy 0)),   -- 弓箭手战吼破盾
    .play 0 (some (.minion .enemy 0)),   -- 火花打死嘲讽
    .attack 0 (.hero .enemy),            -- 3/3 打脸，对手 5 → 2
    .attack 1 (.hero .enemy) ]           -- 2/2 打脸，对手 2 → 0

theorem puzzle2_lethal : puzzle2.isLethal solution2 = true := by decide

/-- 搜索器（`findLethal 4 puzzle2`）找到的另一种解法：火花直接打脸，
弓箭手破盾，2/2 撞死嘲讽，3/3 打脸：2 + 3 = 5。 -/
def solution2' : List Action :=
  [ .play 0 (some (.hero .enemy)),       -- 火花打脸，对手 5 → 3
    .play 0 (some (.minion .enemy 0)),   -- 弓箭手战吼破盾
    .attack 1 (.minion .enemy 0),        -- 2/2 撞死嘲讽（同归于尽）
    .attack 0 (.hero .enemy) ]           -- 3/3 打脸，对手 3 → 0

theorem puzzle2_lethal' : puzzle2.isLethal solution2' = true := by decide

/-- 火花打在圣盾上就不行：如果第一步用火花去打嘲讽（2 点伤害被圣盾吃掉），
之后这回合无论怎么打都斩杀不了（不限步数）。 -/
theorem puzzle2_spark_first_fails :
    ∀ as : List Action, puzzle2.isLethal (.play 0 (some (.minion .enemy 0)) :: as) = false :=
  State.no_lethal_after (pre := [.play 0 (some (.minion .enemy 0))]) (by decide)

-- #eval findLethal 4 puzzle2

/-! ## 谜题三：伤害够，但斩杀不了

对手 7 血 3 甲（有效生命 10），场上一个 1/1 嘲讽圣盾。
我方 5 费，场上一个 3/3 和一个 2/2（都可以攻击）；手牌：火球（4 费 6 伤）、火花（1 费 2 伤）。

伤害加起来是 6 + 2 + 3 + 2 = 13，看起来够打 10 点。但嘲讽圣盾要先拆掉：
破盾和击杀至少要用掉两次伤害，打到脸上的最多只有 9 点。
-/

def puzzle3 : State where
  me :=
    { mana := 5, maxMana := 5
      hand := [fireball, spark]
      board := [{ name := "战士", atk := 3, hp := 3, maxHp := 3 },
                { name := "学徒", atk := 2, hp := 2, maxHp := 2 }] }
  opp :=
    { hero := { hp := 7, armor := 3 }
      board := [{ name := "盾卫", atk := 1, hp := 1, maxHp := 1,
                  taunt := true, divineShield := true }] }

/-- 这回合不存在斩杀：任意长度、任意顺序的打法都不行 -/
theorem puzzle3_no_lethal : ∀ as : List Action, puzzle3.isLethal as = false :=
  State.no_lethal (by decide)

/-- 对照：如果对手没有护甲、只有 9 点生命，就能斩杀。所以「最多打 9 点」这个上限是精确的。 -/
theorem puzzle3_without_armor :
    ∃ as : List Action,
      ({ puzzle3 with opp := { puzzle3.opp with hero := { hp := 9 } } } : State).isLethal as = true :=
  by decide

end Hearthstone.Puzzles
