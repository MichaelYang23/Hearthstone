import Hearthstone.RealCards
import Hearthstone.Solver
import Hearthstone.TurnBound
import Hearthstone.Random

/-!
# 斩杀谜题

题目里的卡牌都是游戏里的真实卡牌（`RealCards.lean`，数据来自 HearthstoneJSON）。
为了出题，同一道题里可能混用不同职业的牌。场上的随从用 `Card.toMinion` 从卡牌摆出来。

每道题都给出：
* 一个局面；
* 一个斩杀序列，以及 Lean 对它的检查（`by decide`：Lean 的内核把这串动作从头执行一遍）；
* 一些「怎么打都不行」的结论。它们由搜索器的完备性（`Solver.lean`）
  和回合内动作数的上界（`TurnBound.lean`）保证，不限步数。

谜题五、六、九有随机效果，答案是一个精确的概率（`Random.lean`），由 `decide +kernel` 让内核算出。
谜题七到九展示新加入的关键词：吸血、剧毒、风怒、扰魔、法术伤害。

想看搜索器找到的解，可以把文件里的 `#eval` 打开。
-/

namespace Hearthstone.Puzzles

open Hearthstone Hearthstone.RealCards

/-! ## 谜题一：谁去撞嘲讽

对手 11 血，场上一个铁鬃灰熊（3/3 嘲讽）。
我方 6 费，场上一个可以攻击的冰风雪人（4/5）；手牌：狼骑兵（3 费 3/1 冲锋）、
心灵震爆（2 费，对敌方英雄造成 5 点伤害）、神圣惩击（经典模式版本，1 费，造成 2 点伤害）。

伤害一共 4 + 3 + 5 + 2 = 14，灰熊要吃掉 3 点，剩下 11 点刚好够。
顺手的打法是让雪人去撞嘲讽、狼骑兵冲脸，但这样打脸只有 3 + 5 + 2 = 10 点。
正解是让**狼骑兵**去撞灰熊：3 点伤害刚好打死它，雪人的 4 点留给对手：4 + 5 + 2 = 11。
-/

def puzzle1 : State where
  me :=
    { mana := 6, maxMana := 6
      hand := [wolfrider, mindBlast, holySmite_vanilla]
      board := [chillwindYeti.toMinion] }
  opp :=
    { hero := { hp := 11 }
      board := [ironfurGrizzly.toMinion] }

/-- 解法。注意每打出一张牌，后面手牌的编号会前移；新随从放在场上最右边。 -/
def solution1 : List Action :=
  [ .play 0 none,                        -- 狼骑兵（冲锋）
    .attack 1 (.minion .enemy 0),        -- 狼骑兵撞死灰熊
    .attack 0 (.hero .enemy),            -- 雪人打脸，对手 11 → 7
    .play 0 none,                        -- 心灵震爆，对手 7 → 2
    .play 0 (some (.hero .enemy)) ]      -- 神圣惩击打脸，对手 2 → 0

theorem puzzle1_lethal : puzzle1.isLethal solution1 = true := by decide

/-- 第一步让雪人去撞灰熊，之后这回合无论怎么打都斩杀不了（不限步数） -/
theorem puzzle1_yeti_trade_fails :
    ∀ as : List Action, puzzle1.isLethal (.attack 0 (.minion .enemy 0) :: as) = false :=
  State.no_lethal_after (pre := [.attack 0 (.minion .enemy 0)]) (by decide)

/-- 不存在 4 步以内的斩杀：所以这道题最短也要 5 步 -/
theorem puzzle1_no_short_lethal :
    ∀ as : List Action, as.length ≤ 4 → puzzle1.isLethal as = false :=
  noLethalAfter_spec (pre := []) (by decide)

-- #eval findLethal 5 puzzle1

/-! ## 谜题二：圣盾与顺序

对手 5 血，场上一个吵吵机器人（1/2 嘲讽圣盾）。
我方 2 费，场上一个血沼迅猛龙（3/2）和一个淡水鳄（2/3），都可以攻击；
手牌：奥术射击（1 费，造成 2 点伤害）、精灵弓箭手（1 费 1/1，战吼：造成 1 点伤害）。

关键是不能把奥术射击的 2 点伤害浪费在圣盾上：圣盾要用精灵弓箭手的 1 点伤害去破。
-/

def puzzle2 : State where
  me :=
    { mana := 2, maxMana := 2
      hand := [arcaneShot, elvenArcher]
      board := [bloodfenRaptor.toMinion, riverCrocolisk.toMinion] }
  opp :=
    { hero := { hp := 5 }
      board := [annoyOTron.toMinion] }

def solution2 : List Action :=
  [ .play 1 (some (.minion .enemy 0)),   -- 精灵弓箭手战吼破盾
    .play 0 (some (.minion .enemy 0)),   -- 奥术射击打死吵吵机器人
    .attack 0 (.hero .enemy),            -- 迅猛龙打脸，对手 5 → 2
    .attack 1 (.hero .enemy) ]           -- 淡水鳄打脸，对手 2 → 0

theorem puzzle2_lethal : puzzle2.isLethal solution2 = true := by decide

/-- 搜索器（`findLethal 4 puzzle2`）找到的另一种解法：奥术射击直接打脸，
精灵弓箭手破盾，淡水鳄撞死吵吵机器人，迅猛龙打脸：2 + 3 = 5。 -/
def solution2' : List Action :=
  [ .play 0 (some (.hero .enemy)),       -- 奥术射击打脸，对手 5 → 3
    .play 0 (some (.minion .enemy 0)),   -- 精灵弓箭手战吼破盾
    .attack 1 (.minion .enemy 0),        -- 淡水鳄撞死吵吵机器人
    .attack 0 (.hero .enemy) ]           -- 迅猛龙打脸，对手 3 → 0

theorem puzzle2_lethal' : puzzle2.isLethal solution2' = true := by decide

/-- 奥术射击打在圣盾上就不行：如果第一步用奥术射击去打吵吵机器人（2 点伤害被圣盾吃掉），
之后这回合无论怎么打都斩杀不了（不限步数）。 -/
theorem puzzle2_shot_first_fails :
    ∀ as : List Action, puzzle2.isLethal (.play 0 (some (.minion .enemy 0)) :: as) = false :=
  State.no_lethal_after (pre := [.play 0 (some (.minion .enemy 0))]) (by decide)

-- #eval findLethal 4 puzzle2

/-! ## 谜题三：伤害够，但斩杀不了

对手 7 血 3 甲（有效生命 10），场上一个正义保护者（1/1 嘲讽圣盾）。
我方 5 费，场上一个血沼迅猛龙（3/2）和一个淡水鳄（2/3），都可以攻击；
手牌：火球术（4 费，造成 6 点伤害）、奥术射击（1 费，造成 2 点伤害）。

伤害加起来是 6 + 2 + 3 + 2 = 13，看起来够打 10 点。但嘲讽圣盾要先拆掉：
破盾和击杀至少要用掉两次伤害，打到脸上的最多只有 9 点。
-/

def puzzle3 : State where
  me :=
    { mana := 5, maxMana := 5
      hand := [fireball, arcaneShot]
      board := [bloodfenRaptor.toMinion, riverCrocolisk.toMinion] }
  opp :=
    { hero := { hp := 7, armor := 3 }
      board := [righteousProtector.toMinion] }

/-- 这回合不存在斩杀：任意长度、任意顺序的打法都不行 -/
theorem puzzle3_no_lethal : ∀ as : List Action, puzzle3.isLethal as = false :=
  State.no_lethal (by decide)

/-- 对照：如果对手没有护甲、只有 9 点生命，就能斩杀。所以「最多打 9 点」这个上限是精确的。 -/
theorem puzzle3_without_armor :
    ∃ as : List Action,
      ({ puzzle3 with opp := { puzzle3.opp with hero := { hp := 9 } } } : State).isLethal as = true :=
  by decide

/-! ## 谜题四：亡语连锁

对手 4 血，场上一个麻风侏儒（2/1，亡语：对**它的**敌方英雄，也就是我方英雄，造成 2 点伤害）。
我方 3 血。这回合已经打出了恩佐斯的触须（1/1，亡语：对所有随从造成 1 点伤害）和两个麻风侏儒，
它们都还不能攻击；法力用完了，手里只剩月火术（0 费，造成 1 点伤害）。

解法是用月火术打**自己的**恩佐斯的触须：触须死亡 → 亡语打死场上所有麻风侏儒 →
我方两个麻风侏儒的亡语打对手 4 点（斩杀），敌方麻风侏儒的亡语打我 2 点（剩 1 血）。
-/

def puzzle4 : State where
  me :=
    { hero := { hp := 3 }, mana := 0, maxMana := 3
      hand := [moonfire]
      board := [tentacleOfNzoth.toMinion false, leperGnome.toMinion false,
                leperGnome.toMinion false] }
  opp :=
    { hero := { hp := 4 }
      board := [leperGnome.toMinion] }

/-- 月火术打自己的恩佐斯的触须 -/
def solution4 : List Action := [.play 0 (some (.minion .friendly 0))]

theorem puzzle4_lethal : puzzle4.isLethal solution4 = true := by decide

/-- 如果我方只有 2 点生命：连锁打死对手的同时，敌方亡语也会打死我方，双方同时死亡是平局。
所以这时不存在斩杀。 -/
def puzzle4LowHealth : State := { puzzle4 with me := { puzzle4.me with hero := { hp := 2 } } }

theorem puzzle4LowHealth_no_lethal : ∀ as : List Action, puzzle4LowHealth.isLethal as = false :=
  State.no_lethal (by decide)

/-- 如果把恩佐斯的触须换成没有亡语的小精灵（1/1）：不存在斩杀。连锁是必需的。 -/
def puzzle4NoChain : State :=
  { puzzle4 with me := { puzzle4.me with
      board := [wisp.toMinion false, leperGnome.toMinion false, leperGnome.toMinion false] } }

theorem puzzle4NoChain_no_lethal : ∀ as : List Action, puzzle4NoChain.isLethal as = false :=
  State.no_lethal (by decide)

/-! ## 谜题五：先随机，后决定

对手 3 血，场上一个赛场观众（2/1 嘲讽）和一个小精灵（1/1）。
我方 1 费，场上一个可以攻击的血沼迅猛龙（3/2）；手牌只有奥术飞弹
（1 费，造成 3 点伤害，随机分配到所有敌人身上：3 枚飞弹，每枚打一个随机的敌方角色）。

* 先用迅猛龙撞死嘲讽，再放飞弹：飞弹在英雄和小精灵之间随机，3 枚必须全中英雄，概率 1/8；
* 先放飞弹，看结果再决定：只要有一枚打中嘲讽，嘲讽就死了，迅猛龙可以打脸 3 点；
  嘲讽没被打中的话，迅猛龙只能去撞嘲讽，这时要 3 枚全中英雄。概率 89/108，约 82%。

先放飞弹的好处是**看到随机结果之后再做决定**。`winProb` 是逐步做决定的（expectimax），
所以这种「根据结果调整打法」自动被算在里面。
-/

def puzzle5 : State where
  me :=
    { mana := 1, maxMana := 1
      hand := [arcaneMissiles]
      board := [bloodfenRaptor.toMinion] }
  opp :=
    { hero := { hp := 3 }
      board := [tournamentAttendee.toMinion, wisp.toMinion] }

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

对手 6 血，场上一个闪金镇步兵（1/2 嘲讽）。
我方 2 费，场上一个可以攻击的血沼迅猛龙（3/2）；手牌：奥术飞弹（1 费）、奥术射击（1 费，造成 2 点伤害）。

* 奥术射击打死嘲讽，对手场上就只剩英雄，飞弹没有别的目标：迅猛龙打脸 3 点 + 3 枚飞弹 3 点 = 6，**必杀**；
* 先放飞弹：概率 5/8；
* 奥术射击打脸：概率 1/2。

这个必杀用到了随机法术，所以确定性引擎找不到它（`hasLethal = false`）；概率引擎算出的概率是 1。
-/

def puzzle6 : State where
  me :=
    { mana := 2, maxMana := 2
      hand := [arcaneMissiles, arcaneShot]
      board := [bloodfenRaptor.toMinion] }
  opp :=
    { hero := { hp := 6 }
      board := [goldshireFootman.toMinion] }

theorem puzzle6_prob : puzzle6.lethalProb = 1 := by decide +kernel

/-- 奥术射击打嘲讽：必杀 -/
theorem puzzle6_shot_taunt : puzzle6.lethalProbAfter (.play 1 (some (.minion .enemy 0))) = 1 := by
  decide +kernel

/-- 先放飞弹：5/8 -/
theorem puzzle6_missiles_first : puzzle6.lethalProbAfter (.play 0 none) = 5 / 8 := by
  decide +kernel

/-- 奥术射击打脸：1/2 -/
theorem puzzle6_shot_face : puzzle6.lethalProbAfter (.play 1 (some (.hero .enemy))) = 1 / 2 := by
  decide +kernel

/-- 确定性引擎不打随机牌，所以它说「没有斩杀」 -/
theorem puzzle6_no_deterministic_lethal : puzzle6.hasLethal = false := by decide

/-! ## 谜题七：吸血续命

对手 4 血，没有随从。我方只剩 3 血，3 费，场上一个可以攻击的死鳞骑士（1/1 吸血）；
手牌：地狱烈焰（3 费，对**所有**角色造成 3 点伤害）。

地狱烈焰也会打我方英雄。先放地狱烈焰，双方同时死亡，是平局，不算斩杀。
正解是先让死鳞骑士打脸：吸血给我方恢复 1 点（3 → 4），对手 4 → 3；
再放地狱烈焰：对手 3 → 0，我方 4 → 1。
-/

def puzzle7 : State where
  me :=
    { hero := { hp := 3 }, mana := 3, maxMana := 3
      hand := [hellfire]
      board := [deadscaleKnight.toMinion] }
  opp := { hero := { hp := 4 } }

def solution7 : List Action :=
  [ .attack 0 (.hero .enemy),   -- 死鳞骑士打脸，吸血：我方 3 → 4，对手 4 → 3
    .play 0 none ]              -- 地狱烈焰：对手 3 → 0，我方 4 → 1

theorem puzzle7_lethal : puzzle7.isLethal solution7 = true := by decide

/-- 先放地狱烈焰：之后无论怎么打都赢不了 -/
theorem puzzle7_hellfire_first_fails :
    ∀ as : List Action, puzzle7.isLethal (.play 0 none :: as) = false :=
  State.no_lethal_after (pre := [.play 0 none]) (by decide)

/-- 把死鳞骑士换成没有吸血的小精灵（1/1）：不存在斩杀。吸血是必需的。 -/
def puzzle7NoLifesteal : State :=
  { puzzle7 with me := { puzzle7.me with board := [wisp.toMinion] } }

theorem puzzle7NoLifesteal_no_lethal : ∀ as : List Action, puzzle7NoLifesteal.isLethal as = false :=
  State.no_lethal (by decide)

/-! ## 谜题八：剧毒开路，风怒打脸

对手 12 血，场上一个深渊滑行者索苟斯（5/9 嘲讽**扰魔**）。
我方 4 费，场上两个可以攻击的随从：自动漩涡打击装置（3/2 **风怒**）和深渊巨蟒（2/1 **剧毒**）；
手牌：火球术（4 费，造成 6 点伤害）。

索苟斯有扰魔，火球术选不了它，只能打脸。9 点生命的嘲讽靠普通攻击拆不掉，
但剧毒随从只要碰到它就能消灭它。之后风怒随从可以打脸两次：6 + 3 + 3 = 12。
-/

def puzzle8 : State where
  me :=
    { mana := 4, maxMana := 4
      hand := [fireball]
      board := [whirlingZapOMatic.toMinion, pitSnake.toMinion] }
  opp :=
    { hero := { hp := 12 }
      board := [soggothTheSlitherer.toMinion] }

def solution8 : List Action :=
  [ .play 0 (some (.hero .enemy)),      -- 火球术打脸，对手 12 → 6
    .attack 1 (.minion .enemy 0),       -- 深渊巨蟒（剧毒）消灭索苟斯
    .attack 0 (.hero .enemy),           -- 风怒第一次，对手 6 → 3
    .attack 0 (.hero .enemy) ]          -- 风怒第二次，对手 3 → 0

theorem puzzle8_lethal : puzzle8.isLethal solution8 = true := by decide

/-- 扰魔：火球术不能以索苟斯为目标 -/
theorem puzzle8_fireball_elusive : puzzle8.step (.play 0 (some (.minion .enemy 0))) = none := by
  decide

/-- 让风怒随从去撞索苟斯：之后无论怎么打都斩杀不了 -/
theorem puzzle8_zap_trade_fails :
    ∀ as : List Action, puzzle8.isLethal (.attack 0 (.minion .enemy 0) :: as) = false :=
  State.no_lethal_after (pre := [.attack 0 (.minion .enemy 0)]) (by decide)

/-- 把深渊巨蟒换成攻击力更高、但没有剧毒的血沼迅猛龙（3/2）：不存在斩杀。剧毒是必需的。 -/
def puzzle8NoPoison : State :=
  { puzzle8 with me := { puzzle8.me with
      board := [whirlingZapOMatic.toMinion, bloodfenRaptor.toMinion] } }

theorem puzzle8NoPoison_no_lethal : ∀ as : List Action, puzzle8NoPoison.isLethal as = false :=
  State.no_lethal (by decide)

/-! ## 谜题九：法术伤害多一枚飞弹

对手 6 血，场上一个小精灵（1/1）。
我方 3 费，场上一个可以攻击的血沼迅猛龙（3/2）；
手牌：狗头人地卜师（2 费 2/2，**法术伤害 +1**）、奥术飞弹（1 费，3 枚飞弹）。

法术伤害 +1 让奥术飞弹多发射一枚。迅猛龙打脸（6 → 3），地卜师上场，再放 4 枚飞弹：
小精灵最多挡掉 1 枚（它挨一下就死了），至少 3 枚打中英雄，**必杀**。

* 不下地卜师直接放飞弹：3 枚必须全中英雄，概率 1/8；
* 迅猛龙去撞小精灵：剩下的伤害最多 4 点，概率 0。
-/

def puzzle9 : State where
  me :=
    { mana := 3, maxMana := 3
      hand := [koboldGeomancer, arcaneMissiles]
      board := [bloodfenRaptor.toMinion] }
  opp :=
    { hero := { hp := 6 }
      board := [wisp.toMinion] }

theorem puzzle9_prob : puzzle9.lethalProb = 1 := by decide +kernel

/-- 迅猛龙先打脸：必杀（之后先下地卜师，再放飞弹） -/
theorem puzzle9_face_first : puzzle9.lethalProbAfter (.attack 0 (.hero .enemy)) = 1 := by
  decide +kernel

/-- 不下地卜师，先放飞弹：1/8 -/
theorem puzzle9_missiles_first : puzzle9.lethalProbAfter (.play 1 none) = 1 / 8 := by
  decide +kernel

/-- 迅猛龙撞小精灵：0 -/
theorem puzzle9_trade_first : puzzle9.lethalProbAfter (.attack 0 (.minion .enemy 0)) = 0 := by
  decide +kernel

/-! ## 两个引擎是一致的

确定性引擎找到的斩杀，在概率引擎里的概率一定是 1（`State.lethalProb_of_hasLethal`）。
所以谜题一的斩杀概率是 1，不需要再算一遍概率：
-/

theorem puzzle1_prob : puzzle1.lethalProb = 1 := State.lethalProb_of_hasLethal (by decide)

end Hearthstone.Puzzles
