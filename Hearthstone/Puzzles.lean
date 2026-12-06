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

谜题五、六、九、十四有随机效果，答案是一个精确的概率（`Random.lean`），由 `decide +kernel` 让内核算出。
谜题七到九展示关键词：吸血、剧毒、风怒、扰魔、法术伤害。
谜题十到十四展示触发器、召唤和临时攻击力：回合结束时的触发器、敌我双方的受伤触发器、
攻击触发器、施法触发器、「在本回合中」的攻击力、为对手召唤随从。
谜题十五到十九展示复生、武器和英雄攻击、免疫、英雄技能，以及死亡、治疗触发器。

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
  State.no_lethal_after (pre := [.attack 0 (.minion .enemy 0)]) (by decide +kernel)

/-- 不存在 4 步以内的斩杀：所以这道题最短也要 5 步 -/
theorem puzzle1_no_short_lethal :
    ∀ as : List Action, as.length ≤ 4 → puzzle1.isLethal as = false :=
  noLethalAfter_spec (pre := []) (by decide +kernel)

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
  State.no_lethal_after (pre := [.play 0 (some (.minion .enemy 0))]) (by decide +kernel)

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
  State.no_lethal (by decide +kernel)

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
  State.no_lethal (by decide +kernel)

/-- 如果把恩佐斯的触须换成没有亡语的小精灵（1/1）：不存在斩杀。连锁是必需的。 -/
def puzzle4NoChain : State :=
  { puzzle4 with me := { puzzle4.me with
      board := [wisp.toMinion false, leperGnome.toMinion false, leperGnome.toMinion false] } }

theorem puzzle4NoChain_no_lethal : ∀ as : List Action, puzzle4NoChain.isLethal as = false :=
  State.no_lethal (by decide +kernel)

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
  State.no_lethal (by decide +kernel)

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
theorem puzzle6_no_deterministic_lethal : puzzle6.hasLethal = false := by decide +kernel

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
  State.no_lethal_after (pre := [.play 0 none]) (by decide +kernel)

/-- 把死鳞骑士换成没有吸血的小精灵（1/1）：不存在斩杀。吸血是必需的。 -/
def puzzle7NoLifesteal : State :=
  { puzzle7 with me := { puzzle7.me with board := [wisp.toMinion] } }

theorem puzzle7NoLifesteal_no_lethal : ∀ as : List Action, puzzle7NoLifesteal.isLethal as = false :=
  State.no_lethal (by decide +kernel)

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
  State.no_lethal_after (pre := [.attack 0 (.minion .enemy 0)]) (by decide +kernel)

/-- 把深渊巨蟒换成攻击力更高、但没有剧毒的血沼迅猛龙（3/2）：不存在斩杀。剧毒是必需的。 -/
def puzzle8NoPoison : State :=
  { puzzle8 with me := { puzzle8.me with
      board := [whirlingZapOMatic.toMinion, bloodfenRaptor.toMinion] } }

theorem puzzle8NoPoison_no_lethal : ∀ as : List Action, puzzle8NoPoison.isLethal as = false :=
  State.no_lethal (by decide +kernel)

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

/-! ## 谜题十：回合结束时的最后一击

对手 6 血，场上一个铁鬃灰熊（3/3 嘲讽）。
我方 5 费，场上一个可以攻击的冰风雪人（4/5）；手牌：毒蛇守卫（2 费 0/2，
**在你的回合结束时**，对敌方英雄造成 2 点伤害）、狼骑兵（3 费 3/1 冲锋）。

场上的攻击力一共 4 + 3 = 7，但灰熊要挡掉一个随从。差的伤害由毒蛇守卫在回合结束时补上：
狼骑兵撞死灰熊，雪人打脸（6 → 2），毒蛇守卫上场，回合结束时 2 → 0。
让雪人去撞灰熊就不够了：3 + 2 = 5。

斩杀的定义（`State.isLethal`）算上了回合结束时的触发器（`State.wins`）：
动作做完的时候对手还有 2 血，但这已经是斩杀。
-/

def puzzle10 : State where
  me :=
    { mana := 5, maxMana := 5
      hand := [serpentWard, wolfrider]
      board := [chillwindYeti.toMinion] }
  opp :=
    { hero := { hp := 6 }
      board := [ironfurGrizzly.toMinion] }

def solution10 : List Action :=
  [ .play 1 none,                      -- 狼骑兵（冲锋）
    .attack 1 (.minion .enemy 0),      -- 狼骑兵撞死灰熊
    .attack 0 (.hero .enemy),          -- 雪人打脸，对手 6 → 2
    .play 0 none ]                     -- 毒蛇守卫；回合结束时对手 2 → 0

theorem puzzle10_lethal : puzzle10.isLethal solution10 = true := by decide

/-- 动作做完时对手还有 2 血（`won` 为假），斩杀来自回合结束时的触发器（`wins` 为真） -/
theorem puzzle10_alive_until_end :
    (puzzle10.run solution10).map (fun s => (s.opp.hero.hp, s.won, s.wins)) = some (2, false, true) := by
  decide

/-- 让雪人去撞灰熊：之后无论怎么打都斩杀不了 -/
theorem puzzle10_yeti_trade_fails :
    ∀ as : List Action, puzzle10.isLethal (.attack 0 (.minion .enemy 0) :: as) = false :=
  State.no_lethal_after (pre := [.attack 0 (.minion .enemy 0)]) (by decide +kernel)

/-- 把毒蛇守卫换成同样 2 费、身材更好的血沼迅猛龙（3/2，但这回合不能攻击）：不存在斩杀 -/
def puzzle10NoWard : State :=
  { puzzle10 with me := { puzzle10.me with hand := [bloodfenRaptor, wolfrider] } }

theorem puzzle10NoWard_no_lethal : ∀ as : List Action, puzzle10NoWard.isLethal as = false :=
  State.no_lethal (by decide +kernel)

/-! ## 谜题十一：别碰霍格

对手 10 血，场上：艾尔文灾星霍格（6/6，**每当这个随从受到伤害**，召唤一个 2/2 并具有嘲讽的豺狼人）、
赛场观众（2/1 嘲讽）、闪金镇步兵（1/2 嘲讽）。
我方 2 费，场上三个可以攻击的随从：冰风雪人（4/5）、血沼迅猛龙（3/2）、
失心农夫（1/1，**每当这个随从攻击**，对敌方英雄造成 2 点伤害）；
手牌：魔爆术（2 费，对所有敌方随从造成 1 点伤害）、奥术射击（1 费，造成 2 点伤害）、
月火术（0 费，造成 1 点伤害）。

魔爆术一下就能打死观众、把步兵打到 1 血，看起来最省事。但它也打到了霍格，
霍格马上召唤一个嘲讽的豺狼人，随从的伤害就被挡住了。
正解是用奥术射击和月火术分别解决两个嘲讽，三个随从全部打脸：4 + 3 + 2 + 1 = 10。

如果把霍格换成没有触发器的石拳食人魔（6/7），魔爆术开局就能斩杀：对手的触发器是这道题的关键。
-/

def puzzle11 : State where
  me :=
    { mana := 2, maxMana := 2
      hand := [arcaneExplosion, arcaneShot, moonfire]
      board := [chillwindYeti.toMinion, bloodfenRaptor.toMinion, wretchedTiller.toMinion] }
  opp :=
    { hero := { hp := 10 }
      board := [hoggerDoomOfElwynn.toMinion, tournamentAttendee.toMinion, goldshireFootman.toMinion] }

def solution11 : List Action :=
  [ .play 1 (some (.minion .enemy 2)),   -- 奥术射击打死步兵
    .play 1 (some (.minion .enemy 1)),   -- 月火术打死观众
    .attack 0 (.hero .enemy),            -- 雪人，对手 10 → 6
    .attack 1 (.hero .enemy),            -- 迅猛龙，6 → 3
    .attack 2 (.hero .enemy) ]           -- 农夫：攻击时触发 3 → 1，攻击 1 → 0

theorem puzzle11_lethal : puzzle11.isLethal solution11 = true := by decide

/-- 魔爆术之后，对手场上多了一个豺狼人（嘲讽） -/
theorem puzzle11_gnoll :
    (puzzle11.step (.play 0 none)).map (fun s => s.opp.board.map (·.name)) =
      some ["艾尔文灾星霍格", "闪金镇步兵", "豺狼人"] := by
  decide

/-- 先放魔爆术：之后无论怎么打都斩杀不了 -/
theorem puzzle11_explosion_fails :
    ∀ as : List Action, puzzle11.isLethal (.play 0 none :: as) = false :=
  State.no_lethal_after (pre := [.play 0 none]) (by decide +kernel)

/-- 把霍格换成石拳食人魔（6/7，没有触发器） -/
def puzzle11Ogre : State :=
  { puzzle11 with opp := { puzzle11.opp with
      board := [boulderfistOgre.toMinion, tournamentAttendee.toMinion, goldshireFootman.toMinion] } }

/-- 对食人魔，魔爆术开局可以斩杀：月火术打脸，农夫撞死只剩 1 血的步兵（触发器照样打脸），雪人和迅猛龙打脸 -/
theorem puzzle11Ogre_explosion_works :
    puzzle11Ogre.isLethal
      [.play 0 none, .play 1 (some (.hero .enemy)), .attack 2 (.minion .enemy 1),
       .attack 0 (.hero .enemy), .attack 1 (.hero .enemy)] = true := by
  decide

/-! ## 谜题十二：越疼越强

对手 10 血，场上：赛场观众（2/1 嘲讽）和两个小精灵（1/1）。
我方 1 费，场上两个可以攻击的随从：暴乱狂战士（2/4，**每当一个随从受到伤害**，获得 +1 攻击力）、
血沼迅猛龙（3/2）；手牌：旋风斩（1 费，对**所有**随从造成 1 点伤害）。

旋风斩同时伤到 5 个随从（包括我方的两个），每一个都让狂战士 +1：2 + 5 = 7；
敌方随从全部死亡，7 + 3 = 10。
先让迅猛龙去撞嘲讽就不够了：那一下只伤到两个随从，迅猛龙自己也死了。
-/

def puzzle12 : State where
  me :=
    { mana := 1, maxMana := 1
      hand := [whirlwind]
      board := [frothingBerserker.toMinion, bloodfenRaptor.toMinion] }
  opp :=
    { hero := { hp := 10 }
      board := [tournamentAttendee.toMinion, wisp.toMinion, wisp.toMinion] }

def solution12 : List Action :=
  [ .play 0 none,                 -- 旋风斩：5 个随从受伤，狂战士 2 → 7 攻击力
    .attack 0 (.hero .enemy),     -- 狂战士，对手 10 → 3
    .attack 1 (.hero .enemy) ]    -- 迅猛龙，3 → 0

theorem puzzle12_lethal : puzzle12.isLethal solution12 = true := by decide

/-- 旋风斩之后，我方随从的攻击力：狂战士 7，迅猛龙 3 -/
theorem puzzle12_frothing :
    (puzzle12.step (.play 0 none)).map (fun s => s.me.board.map (·.atk)) = some [7, 3] := by
  decide

/-- 先让迅猛龙撞观众：之后无论怎么打都斩杀不了 -/
theorem puzzle12_trade_first_fails :
    ∀ as : List Action, puzzle12.isLethal (.attack 1 (.minion .enemy 0) :: as) = false :=
  State.no_lethal_after (pre := [.attack 1 (.minion .enemy 0)]) (by decide +kernel)

/-! ## 谜题十三：先施法，后攻击

对手 12 血，场上一个闪金镇步兵（1/2 嘲讽）。
我方 1 费，场上两个可以攻击的随从：魔瘾者（1/3，每当你施放一个法术，**在本回合中**获得 +2 攻击力）、
法力浮龙（1/3，每当你施放一个法术，获得 +1 攻击力）；
手牌：月火术、奥术射击、月火术（0 费 1 点伤害、1 费 2 点伤害、0 费 1 点伤害）。

三个法术让魔瘾者 +6、法力浮龙 +3：7 + 4 = 11，再加上一点法术伤害。要先把法术放完、再攻击：
两个月火术和奥术射击里，用两个解决步兵，剩下一个打脸。

回合结束后，魔瘾者的 +6 失效，变回 1 点攻击力；法力浮龙的 +3 是永久的。
-/

def puzzle13 : State where
  me :=
    { mana := 1, maxMana := 1
      hand := [moonfire, arcaneShot, moonfire]
      board := [manaAddict.toMinion, manaWyrm.toMinion] }
  opp :=
    { hero := { hp := 12 }
      board := [goldshireFootman.toMinion] }

def solution13 : List Action :=
  [ .play 0 (some (.minion .enemy 0)),   -- 月火术打步兵（2 → 1）
    .play 0 (some (.minion .enemy 0)),   -- 奥术射击打死步兵
    .play 0 (some (.hero .enemy)),       -- 月火术打脸，对手 12 → 11
    .attack 0 (.hero .enemy),            -- 魔瘾者 1 + 6 = 7，11 → 4
    .attack 1 (.hero .enemy) ]           -- 法力浮龙 1 + 3 = 4，4 → 0

theorem puzzle13_lethal : puzzle13.isLethal solution13 = true := by decide

/-- 奥术射击打死步兵之后马上让魔瘾者打脸：之后无论怎么打都斩杀不了 -/
theorem puzzle13_attack_early_fails :
    ∀ as : List Action,
      puzzle13.isLethal (.play 1 (some (.minion .enemy 0)) :: .attack 0 (.hero .enemy) :: as) = false :=
  State.no_lethal_after (pre := [.play 1 (some (.minion .enemy 0)), .attack 0 (.hero .enemy)]) (by decide +kernel)

/-- 回合结束后，魔瘾者回到 1 点攻击力，法力浮龙保持 4 点 -/
theorem puzzle13_temp_expires :
    (puzzle13.run solution13).map (fun s => s.endTurn.opp.board.map (·.atk)) = some [1, 4] := by
  decide

/-! ## 谜题十四：先飞弹，后火车王

对手 9 血，没有随从。我方 6 费，手牌：火车王里诺艾（5 费 6/2 冲锋，
战吼：为你的对手召唤两条 1/1 的雏龙）、奥术飞弹（1 费，3 枚飞弹）。

6 + 3 = 9，伤害刚好够。先下火车王，对手多了两条雏龙，飞弹可能打到雏龙身上：
三枚都打脸的概率只有 1/27。先放飞弹，对面没有随从，三枚必定全中，再下火车王打脸：**必杀**。
-/

def puzzle14 : State where
  me :=
    { mana := 6, maxMana := 6
      hand := [leeroyJenkins, arcaneMissiles] }
  opp := { hero := { hp := 9 } }

theorem puzzle14_prob : puzzle14.lethalProb = 1 := by decide +kernel

/-- 先下火车王：1/27 -/
theorem puzzle14_leeroy_first : puzzle14.lethalProbAfter (.play 0 none) = 1 / 27 := by
  decide +kernel

/-- 先放飞弹：必杀 -/
theorem puzzle14_missiles_first : puzzle14.lethalProbAfter (.play 1 none) = 1 := by
  decide +kernel

/-- 不靠运气的斩杀不存在：确定性引擎不打出随机法术 -/
theorem puzzle14_no_deterministic_lethal : puzzle14.hasLethal = false := by decide +kernel

/-! ## 谜题十五：死两次的木乃伊

对手 4 血，场上两个铁鬃灰熊（3/3 嘲讽）。我方 4 费，场上一个可以攻击的冰风雪人（4/5）；
手牌：焦躁的木乃伊（4 费 3/2，**突袭**，**复生**）、狼骑兵（3 费 3/1 冲锋）。

狼骑兵和雪人各解决一个灰熊，就没有伤害打脸了。木乃伊撞死第一个灰熊，自己也死了，
但它有复生：以 1 点生命值回到场上。回来的是一个新的随从，仍然有突袭，可以再撞死第二个灰熊。
两个嘲讽都没了，雪人打脸 4 点。
-/

def puzzle15 : State where
  me :=
    { mana := 4, maxMana := 4
      hand := [restlessMummy, wolfrider]
      board := [chillwindYeti.toMinion] }
  opp :=
    { hero := { hp := 4 }
      board := [ironfurGrizzly.toMinion, ironfurGrizzly.toMinion] }

def solution15 : List Action :=
  [ .play 0 none,                      -- 焦躁的木乃伊（突袭）
    .attack 1 (.minion .enemy 0),      -- 木乃伊和灰熊同归于尽，木乃伊复生为 3/1
    .attack 1 (.minion .enemy 0),      -- 复生的木乃伊撞死第二个灰熊
    .attack 0 (.hero .enemy) ]         -- 雪人打脸，4 → 0

theorem puzzle15_lethal : puzzle15.isLethal solution15 = true := by decide

/-- 第一次攻击之后：木乃伊以 3/1 回到场上，这回合刚上场但有突袭，不再有复生 -/
theorem puzzle15_reborn :
    (puzzle15.run (solution15.take 2)).map
      (fun s => s.me.board.map fun m => (m.name, (m.atk, m.hp), m.sick, m.rush, m.reborn.isSome)) =
      some [("冰风雪人", (4, 5), false, false, false), ("焦躁的木乃伊", (3, 1), true, true, false)] := by
  decide

/-- 先打出狼骑兵：之后无论怎么打都斩杀不了 -/
theorem puzzle15_wolfrider_fails :
    ∀ as : List Action, puzzle15.isLethal (.play 1 none :: as) = false :=
  State.no_lethal_after (pre := [.play 1 none]) (by decide +kernel)

/-! ## 谜题十六：换一把武器

对手 11 血，场上：两个鱼人木乃伊（1/1 **复生**）和一个小精灵（1/1）。
我方 6 费，场上一个可以攻击的腐肉食尸鬼（3/3，**每当一个随从死亡**，获得 +1 攻击力）；
手牌：血刃剃刀（4 费 2/2 武器，**战吼和亡语**：对所有随从造成 1 点伤害）、炽炎战斧（2 费 3/2 武器）。

血刃剃刀的战吼打死三个随从，食尸鬼 +3；两个鱼人木乃伊复生回来。
再装备炽炎战斧：装备新武器会摧毁旧武器，血刃剃刀的**亡语**再打一遍，复生回来的两个木乃伊又死了，食尸鬼再 +2。
食尸鬼 3 + 5 = 8，英雄拿着战斧打 3：8 + 3 = 11。

先装备战斧、再装备剃刀，战斧没有亡语；先用剃刀攻击、再换战斧，英雄这回合已经攻击过了。两种都不够。
-/

def puzzle16 : State where
  me :=
    { mana := 6, maxMana := 6
      hand := [bloodRazor, fieryWarAxe]
      board := [flesheatingGhoul.toMinion] }
  opp :=
    { hero := { hp := 11 }
      board := [murmy.toMinion, murmy.toMinion, wisp.toMinion] }

def solution16 : List Action :=
  [ .play 0 none,                 -- 血刃剃刀：战吼打死三个随从，食尸鬼 3 → 6
    .play 0 none,                 -- 炽炎战斧：剃刀被摧毁，亡语打死复生的两个木乃伊，食尸鬼 6 → 8
    .attack 0 (.hero .enemy),     -- 食尸鬼打脸，11 → 3
    .heroAttack (.hero .enemy) ]  -- 英雄拿战斧打脸，3 → 0

theorem puzzle16_lethal : puzzle16.isLethal solution16 = true := by decide

/-- 装备血刃剃刀之后：食尸鬼 6/2，对手场上是复生回来的两个 1/1 鱼人木乃伊 -/
theorem puzzle16_after_razor :
    (puzzle16.step (.play 0 none)).map
      (fun s => (s.me.board.map fun m => (m.atk, m.hp), s.opp.board.map fun m => (m.name, m.hp))) =
      some ([(6, 2)], [("鱼人木乃伊", 1), ("鱼人木乃伊", 1)]) := by
  decide

/-- 先装备战斧：之后无论怎么打都斩杀不了 -/
theorem puzzle16_axe_first_fails :
    ∀ as : List Action, puzzle16.isLethal (.play 1 none :: as) = false :=
  State.no_lethal_after (pre := [.play 1 none]) (by decide +kernel)

/-- 装备剃刀后先用它打脸，再换战斧：之后无论怎么打都斩杀不了 -/
theorem puzzle16_attack_before_swap_fails :
    ∀ as : List Action,
      puzzle16.isLethal (.play 0 none :: .heroAttack (.hero .enemy) :: as) = false :=
  State.no_lethal_after (pre := [.play 0 none, .heroAttack (.hero .enemy)]) (by decide +kernel)

/-! ## 谜题十七：免疫

对手 5 血，场上一个邪灵拷问者（5/4 嘲讽）。我方英雄只剩 5 血；3 费，
场上两个可以攻击的随从：血沼迅猛龙（3/2）、淡水鳄（2/3）；
手牌：英勇打击（2 费，在本回合中使你的英雄获得 +4 攻击力）、
冷酷追杀（3 费，在本回合中使你的英雄获得 +4 攻击力并**免疫**）。

两个随从合力撞死拷问者，就只剩英雄的 4 点打脸，差 1 点。所以要让英雄去撞拷问者，随从打脸。
但英雄攻击随从会受到反击：拷问者的 5 点伤害正好打死我方英雄，游戏直接输掉。
冷酷追杀让英雄在这回合免疫，攻击时不受伤害。
-/

def puzzle17 : State where
  me :=
    { hero := { hp := 5 }
      mana := 3, maxMana := 3
      hand := [heroicStrike, relentlessPursuit]
      board := [bloodfenRaptor.toMinion, riverCrocolisk.toMinion] }
  opp :=
    { hero := { hp := 5 }
      board := [evilHeckler.toMinion] }

def solution17 : List Action :=
  [ .play 1 none,                       -- 冷酷追杀：英雄 4 攻击力，免疫
    .heroAttack (.minion .enemy 0),     -- 英雄撞死拷问者，自己不受伤害
    .attack 0 (.hero .enemy),           -- 迅猛龙，5 → 2
    .attack 1 (.hero .enemy) ]          -- 淡水鳄，2 → 0

theorem puzzle17_lethal : puzzle17.isLethal solution17 = true := by decide

/-- 打完之后我方英雄还是 5 血 -/
theorem puzzle17_unhurt :
    (puzzle17.run solution17).map (fun s => s.me.hero.hp) = some 5 := by
  decide

/-- 用英勇打击去撞拷问者：我方英雄死亡，游戏结束 -/
theorem puzzle17_heroic_strike_dies :
    (puzzle17.run [.play 0 none, .heroAttack (.minion .enemy 0)]).map
      (fun s => (s.me.hero.hp, s.gameOver)) = some (0, true) := by
  decide

/-- 打出英勇打击：之后无论怎么打都斩杀不了 -/
theorem puzzle17_heroic_strike_fails :
    ∀ as : List Action, puzzle17.isLethal (.play 0 none :: as) = false :=
  State.no_lethal_after (pre := [.play 0 none]) (by decide +kernel)

/-! ## 谜题十八：火焰冲击

对手 4 血，场上一个白骨怨灵（2/5 嘲讽，**复生**）。
我方 3 费，英雄技能是火焰冲击（2 费，造成 1 点伤害）；
场上两个可以攻击的随从：冰风雪人（4/5）、血沼迅猛龙（3/2）；手牌：奥术射击（1 费，造成 2 点伤害）。

白骨怨灵要死两次：第一次 5 点，复生回来的 2/1 还有嘲讽，还要 1 点。
雪人的 4 点要留着打脸，所以第一次靠奥术射击加迅猛龙（2 + 3 = 5），第二次靠火焰冲击。
英雄技能每回合只能用一次，所以火焰冲击要留给复生回来的那个。
-/

def puzzle18 : State where
  me :=
    { mana := 3, maxMana := 3
      hand := [arcaneShot]
      board := [chillwindYeti.toMinion, bloodfenRaptor.toMinion]
      heroPower := some HeroPowers.fireblast }
  opp :=
    { hero := { hp := 4 }
      board := [boneWraith.toMinion] }

def solution18 : List Action :=
  [ .play 0 (some (.minion .enemy 0)),       -- 奥术射击，怨灵 5 → 3
    .attack 1 (.minion .enemy 0),            -- 迅猛龙撞死怨灵（迅猛龙也死了），怨灵复生为 2/1
    .heroPower (some (.minion .enemy 0)),    -- 火焰冲击打死复生的怨灵
    .attack 0 (.hero .enemy) ]               -- 雪人打脸，4 → 0

theorem puzzle18_lethal : puzzle18.isLethal solution18 = true := by decide

/-- 怨灵第一次死亡之后：以 2/1 回到场上，仍有嘲讽，不再有复生 -/
theorem puzzle18_reborn :
    (puzzle18.run (solution18.take 2)).map
      (fun s => s.opp.board.map fun m => (m.atk, m.hp, m.taunt, m.reborn.isSome)) =
      some [(2, 1, true, false)] := by
  decide

/-- 让雪人去撞怨灵：之后无论怎么打都斩杀不了 -/
theorem puzzle18_yeti_trade_fails :
    ∀ as : List Action, puzzle18.isLethal (.attack 0 (.minion .enemy 0) :: as) = false :=
  State.no_lethal_after (pre := [.attack 0 (.minion .enemy 0)]) (by decide +kernel)

/-- 法力再多，英雄技能一回合也只能用一次 -/
theorem puzzle18_hero_power_once :
    ({ puzzle18 with me := { puzzle18.me with mana := 10 } } : State).run
      [.heroPower (some (.hero .enemy)), .heroPower (some (.hero .enemy))] = none := by
  decide

/-! ## 谜题十九：先受伤，再治疗

对手 9 血，场上一个闪金镇步兵（1/2 嘲讽）。我方 1 费，
场上两个可以攻击的随从：圣光护卫者（1/2，**每当一个角色获得治疗**，获得 +2 攻击力）、冰风雪人（4/5）；
手牌：旋风斩（1 费，对所有随从造成 1 点伤害）、治疗之环（0 费，为所有随从恢复 4 点生命值）、
月火术（0 费，造成 1 点伤害）。

满血的角色不会「获得治疗」，所以先放治疗之环什么也不会发生。要先用旋风斩让随从受伤：
护卫者和雪人各受 1 点伤害，步兵剩 1 血，月火术补掉它；再放治疗之环，治好两个随从，护卫者 1 + 4 = 5。
5 + 4 = 9。

旋风斩之后马上放治疗之环，步兵也被治好了：护卫者多 +2，但步兵回到 2 血，月火术打不死它，
雪人只能去撞嘲讽：7 + 1 = 8，差 1 点。
-/

def puzzle19 : State where
  me :=
    { mana := 1, maxMana := 1
      hand := [whirlwind, circleOfHealing, moonfire]
      board := [lightwarden.toMinion, chillwindYeti.toMinion] }
  opp :=
    { hero := { hp := 9 }
      board := [goldshireFootman.toMinion] }

def solution19 : List Action :=
  [ .play 0 none,                        -- 旋风斩：三个随从各受 1 点伤害
    .play 1 (some (.minion .enemy 0)),   -- 月火术打死步兵
    .play 0 none,                        -- 治疗之环：治好两个随从，护卫者 1 → 5
    .attack 0 (.hero .enemy),            -- 护卫者，9 → 4
    .attack 1 (.hero .enemy) ]           -- 雪人，4 → 0

theorem puzzle19_lethal : puzzle19.isLethal solution19 = true := by decide

/-- 先放治疗之环：没有受伤的角色，护卫者的攻击力不变 -/
theorem puzzle19_heal_first_nothing :
    (puzzle19.step (.play 1 none)).map (fun s => s.me.board.map (·.atk)) = some [1, 4] := by
  decide

/-- 先放治疗之环：之后无论怎么打都斩杀不了 -/
theorem puzzle19_heal_first_fails :
    ∀ as : List Action, puzzle19.isLethal (.play 1 none :: as) = false :=
  State.no_lethal_after (pre := [.play 1 none]) (by decide +kernel)

/-- 旋风斩之后马上放治疗之环：之后无论怎么打都斩杀不了 -/
theorem puzzle19_heal_footman_fails :
    ∀ as : List Action, puzzle19.isLethal (.play 0 none :: .play 0 none :: as) = false :=
  State.no_lethal_after (pre := [.play 0 none, .play 0 none]) (by decide +kernel)

/-! ## 规则细节：召唤触发器和死亡触发器

英勇狂热者（2/1，每当你召唤一个随从，获得 +1 攻击力）在场时使用白银之手（召唤两个 1/1 的白银之手新兵）：
召唤了两个随从，狂热者 +2。英雄技能召唤的随从也算。
-/

theorem brazenZealot_silverHand :
    (({ me := { mana := 2, maxMana := 2, board := [brazenZealot.toMinion],
                heroPower := some HeroPowers.theSilverHand },
        opp := {} } : State).step (.heroPower none)).map (fun s => s.me.board.map fun m => (m.name, m.atk)) =
      some [("英勇狂热者", 4), ("白银之手新兵", 1), ("白银之手新兵", 1)] := by
  decide

/-- 诅咒教派领袖（4/2，每当你的其他随从死亡，抽一张牌）在场时，旋风斩打死两个我方小精灵：抽两张牌 -/
theorem cultMaster_whirlwind :
    (({ me := { mana := 1, maxMana := 1, hand := [whirlwind], deck := [moonfire, arcaneShot, wisp],
                board := [cultMaster.toMinion, wisp.toMinion, wisp.toMinion] },
        opp := {} } : State).step (.play 0 none)).map (fun s => (s.me.hand.map (·.name), s.me.deck.length)) =
      some (["月火术", "奥术射击"], 1) := by
  decide

/-! ## 规则细节：施法触发器在法术结算之前

紫罗兰教师（3/5，每当你施放一个法术，召唤一个 1/1 的紫罗兰学徒）在场时施放旋风斩：
学徒先被召唤出来，然后被旋风斩打死。教师受到 1 点伤害，场上只剩它自己。
-/

theorem violetTeacher_whirlwind :
    (({ me := { mana := 1, maxMana := 1, hand := [whirlwind], board := [violetTeacher.toMinion] },
        opp := {} } : State).step (.play 0 none)).map (fun s => s.me.board.map fun m => (m.atk, m.hp)) =
      some [(3, 4)] := by
  decide

/-! ## 两个引擎是一致的

确定性引擎找到的斩杀，在概率引擎里的概率一定是 1（`State.lethalProb_of_hasLethal`）。
所以谜题一的斩杀概率是 1，不需要再算一遍概率：
-/

theorem puzzle1_prob : puzzle1.lethalProb = 1 := State.lethalProb_of_hasLethal (by decide +kernel)

end Hearthstone.Puzzles
