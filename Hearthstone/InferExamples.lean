import Hearthstone.Sim

/-!
# 推断对手卡组的例子

八套牌（`Sim.lean`，每个职业两种），先验一样。看得到对手的职业，从他亮出来的牌推断他用的是哪一种
（`Infer.lean`）。下面每个结论都是 `decide` 直接算出来的。
-/

namespace Hearthstone.InferExamples

open Hearthstone Hearthstone.Sim Hearthstone.RealCards Hearthstone.Infer

/-- 一套牌对应的候选：卡名和先验（一样，都是 1） -/
def arch (d : Deck) : Arch := { name := d.name, cards := d.cards.map (·.name), prior := 1 }

def hunters : List Arch := [arch aggroHunter, arch secretHunter]
def mages : List Arch := [arch controlMage, arch tempoMage]
def warriors : List Arch := [arch midWarrior, arch controlWarrior]
def paladins : List Arch := [arch shieldPaladin, arch aggroPaladin]

/-! ## 一张牌就能说明很多 -/

/-- 对手是猎人，亮出一张奥术射击：快攻猎人里有两张，奥秘猎人里一张，后验 2/3 对 1/3 -/
theorem hunter_arcaneShot : posterior hunters [arcaneShot.name] = [2/3, 1/3] := by decide +kernel

/-- **第二张奥术射击就确定了**：奥秘猎人只带了一张 -/
theorem hunter_arcaneShot_twice : posterior hunters [arcaneShot.name, arcaneShot.name] = [1, 0] := by
  decide +kernel

/-- 亮出一张毒蛇陷阱：快攻猎人里没有，一定是奥秘猎人 -/
theorem hunter_snakeTrap : posterior hunters [snakeTrap.name] = [0, 1] := by decide +kernel

/-- 两种卡组里一样多的牌不提供信息：两种法师都带两张寒冰箭、两张火球术 -/
theorem mage_shared : posterior mages [frostbolt.name, fireball.name] = [1/2, 1/2] := by decide +kernel

/-- 王者祝福：圣盾骑士两张，快攻骑士一张 -/
theorem paladin_kings : posterior paladins [blessingOfKings.name] = [2/3, 1/3] := by decide +kernel

/-- 王者祝福之后再亮出一张银色侍从（两种骑士都带两张）：后验不变 -/
theorem paladin_kings_squire : posterior paladins [blessingOfKings.name, argentSquire.name] = [2/3, 1/3] := by
  decide +kernel

/-- 凶暴猿猴：中速战士两张，控制战士一张；斩杀（都是两张）不改变后验 -/
theorem warrior_monkey_execute : posterior warriors [fierceMonkey.name, execute.name] = [2/3, 1/3] := by
  decide +kernel

/-- 亮出两张不同的、只在一种卡组里的牌，另一种就被排除了：
法力浮龙只有节奏法师有，烈焰风暴只有控制法师有，**两张都亮出来就矛盾了**，后验没有定义（总权重是 0）。
真实对局里不会出现；模拟里这时按「补全时可能和亮出来的牌对不上」处理（`determinizeFrom`）。 -/
theorem mage_contradiction : total mages [manaWyrm.name, flamestrike.name] = 0 := by decide +kernel

/-! ## 一张一张更新 = 一次性更新（`posterior_update`），这里直接算一遍 -/

theorem hunter_step :
    posterior (hunters.map (update [arcaneShot.name])) [arcaneShot.name]
      = posterior hunters [arcaneShot.name, arcaneShot.name] := by decide +kernel

/-! ## 场上的奥秘也是证据

对手场上有奥秘，看不到是哪一张，但能知道个数：快攻猎人一张奥秘都没有，所以对手猎人有奥秘就一定是奥秘猎人
（`deckWeight`：没亮出来的牌里不同名的奥秘不够，权重是 0）。 -/

theorem secret_rules_out_aggro : deckWeight [] 1 aggroHunter 1 = 0 := by decide +kernel
theorem secret_keeps_secretHunter : deckWeight [] 1 secretHunter 1 = 1 := by decide +kernel

/-- 奥秘猎人有三种奥秘（毒蛇陷阱、爆炸陷阱、狙击）：
同时有三个奥秘还可以，但两种已经都亮出来过两张（打完了），就只剩一种，同时有两个奥秘不可能 -/
theorem secret_count :
    deckWeight [] 3 secretHunter 1 = 1 ∧
    deckWeight [snakeTrap.name, snakeTrap.name, explosiveTrap.name, explosiveTrap.name] 2 secretHunter 1 = 0 := by
  decide +kernel

end Hearthstone.InferExamples
