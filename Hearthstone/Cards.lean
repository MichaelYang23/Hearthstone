import Hearthstone.Basic

/-!
# 示例卡池

一组通用的示例卡牌，用来演示规则和写残局。名字是随手起的；
要加入真实的卡牌，只需要按同样的格式写出费用和效果。
-/

namespace Hearthstone.Cards

open Hearthstone

/-! ## 法术 -/

/-- 1 费：造成 2 点伤害 -/
def spark : Card := { name := "火花", cost := 1, kind := .spell (.damage 2) }

/-- 2 费：造成 3 点伤害 -/
def iceShard : Card := { name := "冰刺", cost := 2, kind := .spell (.damage 3) }

/-- 4 费：造成 6 点伤害 -/
def fireball : Card := { name := "火球", cost := 4, kind := .spell (.damage 6) }

/-- 2 费：对所有敌方随从造成 1 点伤害 -/
def flameRing : Card := { name := "烈焰环", cost := 2, kind := .spell (.damageEnemyMinions 1) }

/-- 4 费：对所有敌人造成 2 点伤害 -/
def holyFire : Card := { name := "圣火", cost := 4, kind := .spell (.damageAllEnemies 2) }

/-- 4 费：使一个随从获得 +4/+4 -/
def empower : Card := { name := "强化", cost := 4, kind := .spell (.buff 4 4) }

/-- 3 费：抽两张牌 -/
def insight : Card := { name := "洞察", cost := 3, kind := .spell (.draw 2) }

/-- 1 费：发射 3 枚飞弹，每枚对一个随机敌方角色造成 1 点伤害（随机法术，见 `Random.lean`） -/
def missiles : Card := { name := "飞弹", cost := 1, kind := .randomSpell (.missiles 3) }

/-! ## 随从 -/

/-- 1 费 1/1，战吼：造成 1 点伤害 -/
def archer : Card :=
  { name := "弓箭手", cost := 1, kind := .minion { atk := 1, hp := 1, battlecry := some (.damage 1) } }

/-- 3 费 3/1，冲锋 -/
def raider : Card :=
  { name := "突袭者", cost := 3, kind := .minion { atk := 3, hp := 1, charge := true } }

/-- 2 费 2/3，嘲讽 -/
def guard : Card :=
  { name := "卫士", cost := 2, kind := .minion { atk := 2, hp := 3, taunt := true } }

/-- 2 费 2/2，嘲讽，圣盾 -/
def shieldGuard : Card :=
  { name := "圣盾卫士", cost := 2,
    kind := .minion { atk := 2, hp := 2, taunt := true, divineShield := true } }

/-- 4 费 4/4 -/
def veteran : Card :=
  { name := "老兵", cost := 4, kind := .minion { atk := 4, hp := 4 } }

/-- 1 费 1/1，亡语：对敌方英雄造成 2 点伤害 -/
def boomBug : Card :=
  { name := "爆破虫", cost := 1,
    kind := .minion { atk := 1, hp := 1, deathrattle := some (.damageEnemyHero 2) } }

/-- 1 费 0/1，亡语：对所有随从造成 1 点伤害 -/
def powderKeg : Card :=
  { name := "火药桶", cost := 1,
    kind := .minion { atk := 0, hp := 1, deathrattle := some (.damageAllMinions 1) } }

end Hearthstone.Cards
