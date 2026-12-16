import Hearthstone.Hidden
import Hearthstone.RobustLethal
import Hearthstone.ProbLethal
import Hearthstone.SecretBelief
import Hearthstone.RealCards

/-!
# 隐藏信息的例子

两个例子，卡牌都是游戏里的真实卡牌：

* **不知道是哪个奥秘**：对手的奥秘可能是法术反制，也可能是蒸发。每一种情况单独看都有斩杀，
  但没有一个固定的动作序列在两种情况下都能斩杀；先打一个法术试探，看它有没有被反制，再决定怎么打，
  就两种情况都能斩杀。如果奥秘还可能是寒冰屏障，就没有万全之策了。
  对局里用的带记忆的判定（`RobustLethal.lean` 的 `robustExact`）在这个例子上找到的也是这样的打法。
  斩杀成功的概率最大的打法（`ProbLethal.lean` 的 `probExact`）在加上寒冰屏障以后，拿到的是另外两个世界。
* **不知道对手手里是什么**：对手手里两张牌、下回合再抽一张，每张都可能是火球术、寒冰箭或奥术射击，
  一共 18 种可能。拿随从换掉对方的随从，18 种可能里对手都杀不死我；打脸的话，有 11 种可能会被斩杀。
-/

namespace Hearthstone.HiddenExamples

open Hearthstone Hearthstone.RealCards Hearthstone.Hidden

/-- 奥秘牌里的奥秘 -/
def secretOf (c : Card) : Secret :=
  match c.kind with
  | .secret s => s
  | _ => { name := c.name, trigger := .spellCast, action := .counter }

/-! ## 例一：法术反制还是蒸发

对手是法师，9 血，场上没有随从，有一个奥秘。我方 5 费，场上一个可以攻击的作战傀儡（7/7），
手牌：奥术射击（1 费，造成 2 点伤害）、石牙野猪（1 费，1/1 冲锋）、火球术（4 费，造成 6 点伤害）。

* 如果是法术反制（对手施放法术时反制它）：先用奥术射击「垫」掉反制，火球术 6 + 傀儡 7 = 13；
* 如果是蒸发（随从攻击你的英雄时消灭它）：先让野猪打脸「垫」掉蒸发，奥术射击 2 + 傀儡 7 = 9。

两种垫法都要花 1 费，加上火球术就超了 5 费。固定的序列只能二选一，所以总有一种情况不够：
不垫反制，第一个法术会被反制；不垫蒸发，傀儡会被消灭。

先用奥术射击打脸：被反制了，奥秘就是法术反制，接着火球术和傀儡打脸（9 → 0）；
没被反制（对手 9 → 7，奥秘还在），奥秘就是蒸发，接着野猪打脸被蒸发消灭，傀儡打脸（7 → 0）。
-/

/-- 对手的奥秘是 `sec` 的那个世界 -/
def secretWorld (sec : Card) : State where
  me :=
    { mana := 5, maxMana := 5
      hand := [arcaneShot, stonetuskBoar, fireball]
      board := [warGolem.toMinion] }
  opp :=
    { hero := { hp := 9 }
      secrets := [secretOf sec] }

/-- 两个可能的世界：它们看起来完全一样 -/
def secretWorlds : List State := [secretWorld counterspell, secretWorld vaporize]

theorem secretWorlds_look_same :
    view (secretWorld counterspell) = view (secretWorld vaporize) := by decide

/-- 每个世界单独看都有斩杀 -/
theorem secret_each_lethal : ∀ w ∈ secretWorlds, ∃ as, w.isLethal as = true := by
  intro w hw
  apply (State.hasLethal_iff w).mp
  simp only [secretWorlds, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> decide +kernel

/-- 先用奥术射击试探，看到结果再决定 -/
def probe : Strategy View :=
  .act (.play 0 (some (.hero .enemy))) fun v =>        -- 奥术射击打脸
    if v.oppSecrets = 0 then                           -- 被反制了：是法术反制
      .act (.play 1 (some (.hero .enemy))) fun _ =>    -- 火球术打脸（手牌：石牙野猪、火球术）
      .act (.attack 0 (.hero .enemy)) fun _ => .stop   -- 作战傀儡打脸
    else                                               -- 没被反制：是蒸发
      .act (.play 0 none) fun _ =>                     -- 石牙野猪
      .act (.attack 1 (.hero .enemy)) fun _ =>         -- 野猪打脸，被蒸发消灭
      .act (.attack 0 (.hero .enemy)) fun _ => .stop   -- 作战傀儡打脸

/-- 这个策略在两个世界里都能斩杀 -/
theorem probe_wins : ∀ w ∈ secretWorlds, probe.Wins view w := by
  intro w hw
  apply (Strategy.winsB_iff view probe w).mp
  simp only [secretWorlds, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> decide

/-- 搜索也能找到这样的策略 -/
theorem secret_adaptive : ∃ σ : Strategy View, ∀ w ∈ secretWorlds, σ.Wins view w :=
  (robustLethal_iff view secretWorlds).mp (by decide +kernel)

/-- 但没有一个固定的动作序列在两个世界里都能斩杀 -/
theorem secret_no_fixed : ¬ ∃ as : List Action, ∀ w ∈ secretWorlds, w.isLethal as = true := by
  rw [← robustLethal_blind_iff]
  decide +kernel

/-- 先用野猪打脸试探蒸发不行：如果其实是法术反制，之后怎么打都斩杀不了 -/
theorem secret_boar_first_fails :
    ∀ as, (secretWorld counterspell).isLethal ([.play 1 none, .attack 1 (.hero .enemy)] ++ as) = false :=
  State.no_lethal_after (by decide +kernel)

/-- 奥秘还可能是寒冰屏障（受到致命伤害时防止伤害，本回合免疫）：那个世界本身就杀不死，
所以没有万全之策 -/
theorem secret_iceBlock_hopeless :
    ¬ ∃ σ : Strategy View, ∀ w ∈ secretWorlds ++ [secretWorld iceBlock], σ.Wins view w :=
  no_strategy_of_world view (w := secretWorld iceBlock) (by simp) (by decide +kernel)

/-! ### 带记忆的判定（`RobustLethal.lean`）在例一上

对局里用的是带记忆的版本 `robustExact`。它返回万全之策在第一个世界里走的那一串：
* 第一个世界是法术反制：奥术射击打脸（被反制）、火球术打脸、傀儡打脸；
* 第一个世界是蒸发：奥术射击打脸（没被反制）、石牙野猪、野猪打脸（被蒸发消灭）、傀儡打脸；
* 加上寒冰屏障的世界：没有万全之策。

这几行是运行检查（`#guard`），不是证明：`robustExact` 的递归不是结构递归，内核不直接算它。
它的可靠、完备在 `RobustLethal.lean` 里证明了。 -/

#guard (robustExact 100000 secretWorlds).1 ==
  .found [.play 0 (some (.hero .enemy)), .play 1 (some (.hero .enemy)), .attack 0 (.hero .enemy)]

#guard (robustExact 100000 [secretWorld vaporize, secretWorld counterspell]).1 ==
  .found [.play 0 (some (.hero .enemy)), .play 0 none, .attack 1 (.hero .enemy), .attack 0 (.hero .enemy)]

#guard (robustExact 100000 (secretWorlds ++ [secretWorld iceBlock])).1 == .none

/-! ### 斩杀成功的概率最大的打法（`ProbLethal.lean`）在例一上

每个世界配一个权重，`probExact` 返回斩杀的世界的权重之和的最大值，和拿到它的策略在第一个世界里走的那一串：
* 法术反制、蒸发各 1：最大值 2，就是全部，走的和 `robustExact` 一样；
* 再加上寒冰屏障，权重 3、1、5：最大值 4（法术反制和蒸发的两个世界），寒冰屏障的世界拿不到；
* 寒冰屏障的世界排第一（权重 5、3、1）：最大值还是 4，走的是这个策略在寒冰屏障的世界里的那一串
  （奥术射击没被反制，就当成蒸发打）。

也是运行检查；`probExact` 的结论在 `ProbLethal.lean` 里证明了。 -/

#guard (probExact 100000 (secretWorlds.zip [1, 1])).1 ==
  some (2, [.play 0 (some (.hero .enemy)), .play 1 (some (.hero .enemy)), .attack 0 (.hero .enemy)])

#guard (probExact 100000 ((secretWorlds ++ [secretWorld iceBlock]).zip [3, 1, 5])).1 ==
  some (4, [.play 0 (some (.hero .enemy)), .play 1 (some (.hero .enemy)), .attack 0 (.hero .enemy)])

#guard (probExact 100000 (([secretWorld iceBlock] ++ secretWorlds).zip [5, 3, 1])).1 ==
  some (4, [.play 0 (some (.hero .enemy)), .play 0 none, .attack 1 (.hero .enemy)])

/-! ### 记着对手的奥秘可能是哪几组（`SecretBelief.lean`）在例一上

我方记着对手的奥秘是「法术反制」或「蒸发」。用奥术射击打脸以后（`noteStep`）：

* 真正的是蒸发：没被反制，法术反制那一组换进去会被反制、结果不一样，去掉，只剩蒸发；
* 真正的是法术反制：被反制了，蒸发那一组换进去不会被反制，去掉；法术反制那一组触发以后什么也不剩。

也是运行检查；更新不会去掉真正的奥秘在 `SecretBelief.lean` 里证明了（`noteStep_tracks`）。 -/

/-- 真正的奥秘是 `sec`，我方记着「法术反制或蒸发」 -/
def believed (sec : Card) : State :=
  setBelief (secretWorld sec) (some [[secretOf counterspell], [secretOf vaporize]])

/-- 奥术射击打脸以后记着的组 -/
def afterShot (sec : Card) : Option (Option (List (List Secret))) :=
  let a : Action := .play 0 (some (.hero .enemy))
  ((believed sec).step a).map fun s' => (noteStep (fun x => x.step a) (believed sec) s').opp.secretBelief

#guard afterShot vaporize == some (some [[secretOf vaporize]])

#guard afterShot counterspell == some (some [[]])

/-! ## 例二：不管对手手里是什么，都杀不死我

我方 10 血，场上一个可以攻击的血沼迅猛龙（3/2）。对手是法师，场上也有一个血沼迅猛龙，
手里两张牌，下回合再抽一张（下回合有 5 费）。这三张牌每张都可能是火球术（4 费 6 点）、
寒冰箭（2 费 3 点）或奥术射击（1 费 2 点）：手牌不计顺序 6 种，抽到的牌 3 种，一共 18 种可能。

* 拿迅猛龙换掉对方的迅猛龙（两个都死）：18 种可能里对手都杀不死我（5 费的法术最多 8 点）；
* 迅猛龙打脸：对手的迅猛龙还在，3 + 8 > 10，18 种可能里有 11 种会被斩杀。

「对手杀不死我」是对对手的回合做完整搜索得到的，包括对手所有的出牌顺序和目标。
-/

/-- 对手的牌可能是这三种 -/
def oppPool : List Card := [fireball, frostbolt, arcaneShot]

/-- 不计顺序的两张手牌 -/
def handPairs : List Card → List (List Card)
  | [] => []
  | c :: cs => (c :: cs).map (fun d => [c, d]) ++ handPairs cs

/-- 对手手牌是 `hand`、下回合抽到 `draw` 的那个世界 -/
def handWorld (hand : List Card) (draw : Card) : State where
  me :=
    { hero := { hp := 10 }, mana := 5, maxMana := 5
      board := [bloodfenRaptor.toMinion] }
  opp :=
    { hero := { hp := 30 }, maxMana := 4
      hand := hand, deck := [draw]
      board := [bloodfenRaptor.toMinion] }

def handWorlds : List State := (handPairs oppPool).flatMap fun h => oppPool.map fun c => handWorld h c

theorem handWorlds_length : handWorlds.length = 18 := by decide

/-- 所有世界看起来都一样（对手的手牌和牌库只看得到张数） -/
theorem handWorlds_look_same : ∀ w ∈ handWorlds, view w = view (handWorld [fireball, fireball] fireball) := by
  decide

/-- 换掉对方的迅猛龙 -/
def trade : List Action := [.attack 0 (.minion .enemy 0)]

/-- 迅猛龙打脸 -/
def face : List Action := [.attack 0 (.hero .enemy)]

/-- 换掉对方的迅猛龙再结束回合：不管对手手里是什么，他在他的回合都杀不死我 -/
theorem trade_safe : ∀ w ∈ handWorlds, ∃ s, w.run trade = some s ∧ ∀ bs, s.endTurn.isLethal bs = false :=
  safeAfter_spec (by decide +kernel)

/-- 打脸的话：对手拿着火球术和奥术射击、抽到寒冰箭时，火球术和奥术射击打脸，迅猛龙打脸，6 + 2 + 3 > 10 -/
theorem face_loses : ((handWorld [fireball, arcaneShot] frostbolt).run face).map
    (fun s => s.endTurn.isLethal [.play 0 (some (.hero .enemy)), .play 0 (some (.hero .enemy)),
      .attack 0 (.hero .enemy)]) = some true := by
  decide

/-- 打脸的话，18 种可能里有 11 种会被对手斩杀 -/
theorem face_threats :
    (handWorlds.filter fun w => match w.run face with
      | some s => oppThreat s
      | none => false).length = 11 := by
  decide +kernel

end Hearthstone.HiddenExamples
