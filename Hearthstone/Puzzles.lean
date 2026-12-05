import Hearthstone.Cards
import Hearthstone.Solver
import Hearthstone.TurnBound
import Hearthstone.Random

/-!
# 斩杀谜题

每道题都给出：
* 一个局面；
* 一个斩杀序列，以及 Lean 对它的检查（`by decide`：Lean 的内核把这串动作从头执行一遍）；
* 一些「怎么打都不行」的结论。它们由搜索器的完备性（`Solver.lean`）
  和回合内动作数的上界（`TurnBound.lean`）保证，不限步数。

谜题五、六有随机效果，答案是一个精确的概率（`Random.lean`），由 `decide +kernel` 让内核算出。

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

/-! ## 谜题四：亡语连锁

对手 4 血，场上一个 1/1 爆破虫（亡语：对**它的**敌方英雄，也就是我方英雄，造成 2 点伤害）。
我方 3 血、1 费，手牌只有火花（1 费 2 伤）；场上三个本回合不能攻击的随从：
火药桶 0/1（亡语：对所有随从造成 1 点伤害）和两个爆破虫 1/1（亡语：对敌方英雄造成 2 点伤害）。

解法是用火花打**自己的**火药桶：火药桶死亡 → 亡语打死场上所有 1 血随从 →
我方两个爆破虫的亡语打对手 4 点（斩杀），敌方爆破虫的亡语打我 2 点（剩 1 血）。
-/

/-- 火药桶（本回合不能攻击） -/
def kegMinion : Minion :=
  { name := "火药桶", atk := 0, hp := 1, maxHp := 1, exhausted := true,
    deathrattle := some (.damageAllMinions 1) }

/-- 爆破虫（本回合不能攻击） -/
def bugMinion : Minion :=
  { name := "爆破虫", atk := 1, hp := 1, maxHp := 1, exhausted := true,
    deathrattle := some (.damageEnemyHero 2) }

def puzzle4 : State where
  me :=
    { hero := { hp := 3 }, mana := 1, maxMana := 1
      hand := [spark]
      board := [kegMinion, bugMinion, bugMinion] }
  opp :=
    { hero := { hp := 4 }
      board := [bugMinion] }

/-- 火花打自己的火药桶 -/
def solution4 : List Action := [.play 0 (some (.minion .friendly 0))]

theorem puzzle4_lethal : puzzle4.isLethal solution4 = true := by decide

/-- 如果我方只有 2 点生命：连锁打死对手的同时，敌方亡语也会打死我方，双方同时死亡是平局。
所以这时不存在斩杀。 -/
def puzzle4LowHealth : State := { puzzle4 with me := { puzzle4.me with hero := { hp := 2 } } }

theorem puzzle4LowHealth_no_lethal : ∀ as : List Action, puzzle4LowHealth.isLethal as = false :=
  State.no_lethal (by decide)

/-- 如果火药桶没有亡语：不存在斩杀。连锁是必需的。 -/
def puzzle4NoChain : State :=
  { puzzle4 with me := { puzzle4.me with
      board := [{ kegMinion with deathrattle := none }, bugMinion, bugMinion] } }

theorem puzzle4NoChain_no_lethal : ∀ as : List Action, puzzle4NoChain.isLethal as = false :=
  State.no_lethal (by decide)

/-! ## 谜题五：先随机，后决定

对手 3 血，场上一个 1/1 嘲讽和一个 0/1 小鬼。
我方 1 费，场上一个可以攻击的 3/3；手牌只有飞弹（1 费，3 枚飞弹，每枚对一个随机敌方角色造成 1 点伤害）。

* 先用 3/3 撞死嘲讽，再放飞弹：飞弹在英雄和小鬼之间随机，3 枚必须全中英雄，概率 1/8；
* 先放飞弹，看结果再决定：只要有一枚打中嘲讽，嘲讽就死了，3/3 可以打脸 3 点；
  嘲讽没被打中的话，3/3 只能去撞嘲讽，这时要 3 枚全中英雄。概率 89/108，约 82%。

先放飞弹的好处是**看到随机结果之后再做决定**。`winProb` 是逐步做决定的（expectimax），
所以这种「根据结果调整打法」自动被算在里面。
-/

def puzzle5 : State where
  me :=
    { mana := 1, maxMana := 1
      hand := [missiles]
      board := [{ name := "战士", atk := 3, hp := 3, maxHp := 3 }] }
  opp :=
    { hero := { hp := 3 }
      board := [{ name := "卫士", atk := 1, hp := 1, maxHp := 1, taunt := true },
                { name := "小鬼", atk := 0, hp := 1, maxHp := 1 }] }

/-- 最优打法的斩杀概率是 89/108 -/
theorem puzzle5_prob : puzzle5.lethalProb = 89 / 108 := by decide +kernel

/-- 先放飞弹：达到最优 -/
theorem puzzle5_missiles_first : puzzle5.lethalProbAfter (.play 0 none) = 89 / 108 := by
  decide +kernel

/-- 先撞嘲讽：只有 1/8 -/
theorem puzzle5_attack_first :
    puzzle5.lethalProbAfter (.attack 0 (.minion .enemy 0)) = 1 / 8 := by
  decide +kernel

/-- 不靠运气的斩杀不存在 -/
theorem puzzle5_no_sure_lethal : ∀ as : List Action, puzzle5.isLethal as = false :=
  State.no_lethal (by decide)

/-! ## 谜题六：先用确定的伤害，给随机伤害让路

对手 6 血，场上一个 1/2 嘲讽。
我方 2 费，场上一个可以攻击的 3/3；手牌：飞弹（1 费）、火花（1 费 2 伤）。

* 火花打死嘲讽，对手场上就只剩英雄，飞弹没有别的目标：3/3 打脸 3 点 + 3 枚飞弹 3 点 = 6，**必杀**；
* 先放飞弹：概率 5/8；
* 火花打脸：概率 1/2。

这个必杀用到了随机法术，所以确定性引擎找不到它（`hasLethal = false`）；概率引擎算出的概率是 1。
-/

def puzzle6 : State where
  me :=
    { mana := 2, maxMana := 2
      hand := [missiles, spark]
      board := [{ name := "战士", atk := 3, hp := 3, maxHp := 3 }] }
  opp :=
    { hero := { hp := 6 }
      board := [{ name := "卫士", atk := 1, hp := 2, maxHp := 2, taunt := true }] }

theorem puzzle6_prob : puzzle6.lethalProb = 1 := by decide +kernel

/-- 火花打嘲讽：必杀 -/
theorem puzzle6_spark_taunt : puzzle6.lethalProbAfter (.play 1 (some (.minion .enemy 0))) = 1 := by
  decide +kernel

/-- 先放飞弹：5/8 -/
theorem puzzle6_missiles_first : puzzle6.lethalProbAfter (.play 0 none) = 5 / 8 := by
  decide +kernel

/-- 火花打脸：1/2 -/
theorem puzzle6_spark_face : puzzle6.lethalProbAfter (.play 1 (some (.hero .enemy))) = 1 / 2 := by
  decide +kernel

/-- 确定性引擎不打随机牌，所以它说「没有斩杀」 -/
theorem puzzle6_no_deterministic_lethal : puzzle6.hasLethal = false := by decide

/-! ## 两个引擎是一致的

确定性引擎找到的斩杀，在概率引擎里的概率一定是 1（`State.lethalProb_of_hasLethal`）。
所以谜题一的斩杀概率是 1，不需要再算一遍概率：
-/

theorem puzzle1_prob : puzzle1.lethalProb = 1 := State.lethalProb_of_hasLethal (by decide)

end Hearthstone.Puzzles
