import Hearthstone.Basic

/-!
# 真实卡牌（自动生成）

**这个文件由 `scripts/import_cards.py generate` 生成，请不要手动修改。**

数据来自 HearthstoneJSON（游戏版本 258741），保存在 `data/hearthstone/cards.json`。
这里只收录规则引擎能**精确**表示的卡牌：卡牌的英文描述必须完整匹配脚本里的某个模板，
而且不含引擎没有实现的机制。其余卡牌和它们缺少的机制见 `data/hearthstone/COVERAGE.md`。

每张卡牌的定义名取自英文名（驼峰式）。同名但数值不同的版本（比如经典模式的旧版本）
加上扩展包后缀，比如 `flamestrike_vanilla`。卡牌的 `name` 字段是简体中文名。

与真实游戏的差别都来自引擎本身（见 `Rules.lean`），例如没有法术伤害、
同时死亡的亡语按站位而不是按打出顺序结算。
-/

namespace Hearthstone.RealCards

open Hearthstone

/-- 浆岩暴怒者 · Am'gam Rager（中立，3 费随从，1/5）

卡牌 id：`OG_248`（OG） -/
def amgamRager : Card :=
  { name := "浆岩暴怒者", cost := 3,
    kind := .minion { atk := 1, hp := 5 } }

/-- 强音雷象 · Amplified Elekk（中立，10 费随从，6/12）

嘲讽。亡语：对所有敌方随从造成3点伤害。 / Taunt Deathrattle: Deal 3 damage to all enemy minions.

卡牌 id：`ETC_086`（BATTLE_OF_THE_BANDS） -/
def amplifiedElekk : Card :=
  { name := "强音雷象", cost := 10,
    kind := .minion { atk := 6, hp := 12, taunt := true, deathrattle := some (.damageEnemyMinions 3) } }

/-- 远古之树 · Ancient of Blossoms（中立，6 费随从，3/8）

嘲讽 / Taunt

卡牌 id：`CFM_854`（GANGS） -/
def ancientOfBlossoms : Card :=
  { name := "远古之树", cost := 6,
    kind := .minion { atk := 3, hp := 8, taunt := true } }

/-- 远古图腾 · Ancient Totem（中立，0 费随从，0/3）

卡牌 id：`TTN_710`（TITANS） -/
def ancientTotem : Card :=
  { name := "远古图腾", cost := 0,
    kind := .minion { atk := 0, hp := 3 } }

/-- 吵吵机器人 · Annoy-o-Tron（中立，2 费随从，1/2）

嘲讽 圣盾 / Taunt Divine Shield

卡牌 id：`CORE_GVG_085`（CORE）、`GVG_085`（GVG） -/
def annoyOTron : Card :=
  { name := "吵吵机器人", cost := 2,
    kind := .minion { atk := 1, hp := 2, taunt := true, divineShield := true } }

/-- 阿诺玛鲁斯 · Anomalus（法师，8 费随从，8/6）

亡语：对所有随从造成8点伤害。 / Deathrattle: Deal 8 damage to all minions.

卡牌 id：`OG_120`（OG） -/
def anomalus : Card :=
  { name := "阿诺玛鲁斯", cost := 8,
    kind := .minion { atk := 8, hp := 6, deathrattle := some (.damageAllMinions 8) } }

/-- 魔爆术 · Arcane Explosion（法师，2 费法术）

对所有敌方随从造成1点伤害。 / Deal 1 damage to all enemy minions.

卡牌 id：`CS2_025`（LEGACY）、`VAN_CS2_025`（VANILLA） -/
def arcaneExplosion : Card :=
  { name := "魔爆术", cost := 2,
    kind := .spell (.damageEnemyMinions 1) }

/-- 奥术智慧 · Arcane Intellect（法师，3 费法术）

抽两张牌。 / Draw 2 cards.

卡牌 id：`CORE_CS2_023`（CORE）、`CS2_023`（LEGACY）、`VAN_CS2_023`（VANILLA） -/
def arcaneIntellect : Card :=
  { name := "奥术智慧", cost := 3,
    kind := .spell (.draw 2) }

/-- 奥术飞弹 · Arcane Missiles（法师，1 费法术）

造成3点伤害，随机分配到所有敌人身上。 / Deal 3 damage randomly split among all enemies.

卡牌 id：`EX1_277`（LEGACY）、`VAN_EX1_277`（VANILLA） -/
def arcaneMissiles : Card :=
  { name := "奥术飞弹", cost := 1,
    kind := .randomSpell (.missiles 3) }

/-- 奥术仆从 · Arcane Servant（中立，2 费随从，2/3）

卡牌 id：`DAL_092`（DALARAN） -/
def arcaneServant : Card :=
  { name := "奥术仆从", cost := 2,
    kind := .minion { atk := 2, hp := 3 } }

/-- 奥术射击 · Arcane Shot（猎人，1 费法术）

造成2点伤害。 / Deal 2 damage.

卡牌 id：`CORE_DS1_185`（CORE）、`DS1_185`（LEGACY）、`VAN_DS1_185`（VANILLA） -/
def arcaneShot : Card :=
  { name := "奥术射击", cost := 1,
    kind := .spell (.damage 2) }

/-- 竞技场财宝箱 · Arena Treasure Chest（中立，4 费随从，0/4）

亡语：抽两张牌。 / Deathrattle: Draw 2 cards.

卡牌 id：`TRL_525`（TROLL） -/
def arenaTreasureChest : Card :=
  { name := "竞技场财宝箱", cost := 4,
    kind := .minion { atk := 0, hp := 4, deathrattle := some (.draw 2) } }

/-- 银色指挥官 · Argent Commander（中立，6 费随从，4/2）

冲锋 圣盾 / Charge Divine Shield

卡牌 id：`EX1_067`（EXPERT1）、`VAN_EX1_067`（VANILLA） -/
def argentCommander : Card :=
  { name := "银色指挥官", cost := 6,
    kind := .minion { atk := 4, hp := 2, charge := true, divineShield := true } }

/-- 银色骑手 · Argent Horserider（中立，3 费随从，2/1）

冲锋 圣盾 / Charge Divine Shield

卡牌 id：`AT_087`（TGT） -/
def argentHorserider : Card :=
  { name := "银色骑手", cost := 3,
    kind := .minion { atk := 2, hp := 1, charge := true, divineShield := true } }

/-- 银色侍从 · Argent Squire（中立，1 费随从，1/1）

圣盾 / Divine Shield

卡牌 id：`EX1_008`（EXPERT1）、`VAN_EX1_008`（VANILLA）、`CORE_EX1_008`（CORE_HIDDEN） -/
def argentSquire : Card :=
  { name := "银色侍从", cost := 1,
    kind := .minion { atk := 1, hp := 1, divineShield := true } }

/-- 复仇之怒 · Avenging Wrath（圣骑士，6 费法术）

造成8点伤害，随机分配到所有敌人身上。 / Deal 8 damage randomly split among all enemies.

卡牌 id：`EX1_384`（EXPERT1）、`VAN_EX1_384`（VANILLA） -/
def avengingWrath : Card :=
  { name := "复仇之怒", cost := 6,
    kind := .randomSpell (.missiles 8) }

/-- 后街男巫 · Backstreet Leper（中立，3 费随从，3/1）

亡语：对敌方英雄造成2点伤害。 / Deathrattle: Deal 2 damage to the enemy hero.

卡牌 id：`CFM_646`（GANGS） -/
def backstreetLeper : Card :=
  { name := "后街男巫", cost := 3,
    kind := .minion { atk := 3, hp := 1, deathrattle := some (.damageEnemyHero 2) } }

/-- 雏龙巨婴 · Big Ol' Whelp（中立，5 费随从，5/5）

战吼：抽一张牌。 / Battlecry: Draw a card.

卡牌 id：`DRG_054`（DRAGONS） -/
def bigOlWhelp : Card :=
  { name := "雏龙巨婴", cost := 5,
    kind := .minion { atk := 5, hp := 5, battlecry := some (.draw 1) } }

/-- 灼光战斗法师 · Blazing Battlemage（中立，1 费随从，2/2）

卡牌 id：`DRG_239`（DRAGONS） -/
def blazingBattlemage : Card :=
  { name := "灼光战斗法师", cost := 1,
    kind := .minion { atk := 2, hp := 2 } }

/-- 王者祝福 · Blessing of Kings（圣骑士，4 费法术）

使一个随从获得+4/+4。（+4攻击力/+4生命值） / Give a minion +4/+4. (+4 Attack/+4 Health)

卡牌 id：`CS2_092`（LEGACY）、`VAN_CS2_092`（VANILLA）、`CORE_CS2_092`（CORE_HIDDEN） -/
def blessingOfKings : Card :=
  { name := "王者祝福", cost := 4,
    kind := .spell (.buff 4 4) }

/-- 血沼迅猛龙 · Bloodfen Raptor（中立，2 费随从，3/2）

卡牌 id：`CS2_172`（LEGACY）、`VAN_CS2_172`（VANILLA） -/
def bloodfenRaptor : Card :=
  { name := "血沼迅猛龙", cost := 2,
    kind := .minion { atk := 3, hp := 2 } }

/-- 吹箭鱼人 · Blowgill Sniper（中立，2 费随从，2/1）

战吼：造成1点伤害。 / Battlecry: Deal 1 damage.

卡牌 id：`CFM_647`（GANGS） -/
def blowgillSniper : Card :=
  { name := "吹箭鱼人", cost := 2,
    kind := .minion { atk := 2, hp := 1, battlecry := some (.damage 1) } }

/-- 蓝鳃战士 · Bluegill Warrior（中立，2 费随从，2/1）

冲锋 / Charge

卡牌 id：`CS2_173`（LEGACY）、`VAN_CS2_173`（VANILLA） -/
def bluegillWarrior : Card :=
  { name := "蓝鳃战士", cost := 2,
    kind := .minion { atk := 2, hp := 1, charge := true } }

/-- 毒沼爬行者 · Bog Creeper（中立，7 费随从，6/8）

嘲讽 / Taunt

卡牌 id：`OG_153`（OG） -/
def bogCreeper : Card :=
  { name := "毒沼爬行者", cost := 7,
    kind := .minion { atk := 6, hp := 8, taunt := true } }

/-- 藏宝海湾保镖 · Booty Bay Bodyguard（中立，5 费随从，5/4）

嘲讽 / Taunt

卡牌 id：`CS2_187`（LEGACY）、`VAN_CS2_187`（VANILLA） -/
def bootyBayBodyguard : Card :=
  { name := "藏宝海湾保镖", cost := 5,
    kind := .minion { atk := 5, hp := 4, taunt := true } }

/-- 石拳食人魔 · Boulderfist Ogre（中立，6 费随从，6/7）

卡牌 id：`Core_CS2_200`（CORE）、`CS2_200`（LEGACY）、`VAN_CS2_200`（VANILLA） -/
def boulderfistOgre : Card :=
  { name := "石拳食人魔", cost := 6,
    kind := .minion { atk := 6, hp := 7 } }

/-- 机械推土牛 · Bull Dozer（中立，9 费随从，9/7）

圣盾 / Divine Shield

卡牌 id：`BOT_534`（BOOMSDAY） -/
def bullDozer : Card :=
  { name := "机械推土牛", cost := 9,
    kind := .minion { atk := 9, hp := 7, divineShield := true } }

/-- 俘获的冰虫 · Captured Jormungar（中立，7 费随从，5/9）

卡牌 id：`AT_102`（TGT） -/
def capturedJormungar : Card :=
  { name := "俘获的冰虫", cost := 7,
    kind := .minion { atk := 5, hp := 9 } }

/-- 腐肉虫 · Carrion Grub（猎人，3 费随从，2/5）

卡牌 id：`OG_325`（OG） -/
def carrionGrub : Card :=
  { name := "腐肉虫", cost := 3,
    kind := .minion { atk := 2, hp := 5 } }

/-- 混乱新星 · Chaos Nova（恶魔猎手，5 费法术）

对所有随从造成4点伤害。 / Deal 4 damage to all minions.

卡牌 id：`BT_235`（LEGACY）、`CORE_BT_235`（CORE_HIDDEN） -/
def chaosNova : Card :=
  { name := "混乱新星", cost := 5,
    kind := .spell (.damageAllMinions 4) }

/-- 冰风雪人 · Chillwind Yeti（中立，4 费随从，4/5）

卡牌 id：`CS2_182`（LEGACY）、`VAN_CS2_182`（VANILLA）、`CORE_CS2_182`（CORE_HIDDEN） -/
def chillwindYeti : Card :=
  { name := "冰风雪人", cost := 4,
    kind := .minion { atk := 4, hp := 5 } }

/-- 燃烬风暴 · Cinderstorm（法师，3 费法术）

造成5点伤害，随机分配到所有敌人身上。 / Deal 5 damage randomly split among all enemies.

卡牌 id：`GIL_147`（GILNEAS） -/
def cinderstorm : Card :=
  { name := "燃烬风暴", cost := 3,
    kind := .randomSpell (.missiles 5) }

/-- 奉献 · Consecration（圣骑士，3 费法术）

对所有敌人造成2点伤害。 / Deal 2 damage to all enemies.

卡牌 id：`CORE_CS2_093`（CORE）、`CS2_093`（LEGACY） -/
def consecration : Card :=
  { name := "奉献", cost := 3,
    kind := .spell (.damageAllEnemies 2) }

/-- 奉献 · Consecration（圣骑士，4 费法术）

对所有敌人造成2点伤害。 / Deal 2 damage to all enemies.

卡牌 id：`VAN_CS2_093`（VANILLA） -/
def consecration_vanilla : Card :=
  { name := "奉献", cost := 4,
    kind := .spell (.damageAllEnemies 2) }

/-- 熔火恶犬 · Core Hound（中立，7 费随从，9/5）

卡牌 id：`CS2_201`（LEGACY）、`VAN_CS2_201`（VANILLA） -/
def coreHound : Card :=
  { name := "熔火恶犬", cost := 7,
    kind := .minion { atk := 9, hp := 5 } }

/-- 达拉然圣剑士 · Dalaran Crusader（中立，5 费随从，5/4）

圣盾 / Divine Shield

卡牌 id：`DAL_085`（DALARAN） -/
def dalaranCrusader : Card :=
  { name := "达拉然圣剑士", cost := 5,
    kind := .minion { atk := 5, hp := 4, divineShield := true } }

/-- 课桌小鬼 · Desk Imp（中立，0 费随从，1/1）

卡牌 id：`SCH_145`（SCHOLOMANCE） -/
def deskImp : Card :=
  { name := "课桌小鬼", cost := 0,
    kind := .minion { atk := 1, hp := 1 } }

/-- 厄运鼹鼠 · Dire Mole（中立，1 费随从，1/3）

卡牌 id：`LOOT_258`（LOOTAPALOOZA） -/
def direMole : Card :=
  { name := "厄运鼹鼠", cost := 1,
    kind := .minion { atk := 1, hp := 3 } }

/-- 神圣暴怒者 · Divine Rager（中立，4 费随从，5/1）

圣盾 / Divine Shield

卡牌 id：`SCH_143`（SCHOLOMANCE） -/
def divineRager : Card :=
  { name := "神圣暴怒者", cost := 4,
    kind := .minion { atk := 5, hp := 1, divineShield := true } }

/-- 神圣之力 · Divine Strength（圣骑士，1 费法术）

使一个随从获得+1/+2。 / Give a minion +1/+2.

卡牌 id：`OG_223`（OG） -/
def divineStrength : Card :=
  { name := "神圣之力", cost := 1,
    kind := .spell (.buff 1 2) }

/-- 暮色野猪 · Duskboar（中立，2 费随从，4/1）

卡牌 id：`OG_326`（OG） -/
def duskboar : Card :=
  { name := "暮色野猪", cost := 2,
    kind := .minion { atk := 4, hp := 1 } }

/-- 大地亡魂 · Earth Revenant（萨满祭司，4 费随从，2/6）

嘲讽，战吼：对所有敌方随从造成1点伤害。 / Taunt Battlecry: Deal 1 damage to all enemy minions.

卡牌 id：`BAR_750`（THE_BARRENS） -/
def earthRevenant : Card :=
  { name := "大地亡魂", cost := 4,
    kind := .minion { atk := 2, hp := 6, taunt := true, battlecry := some (.damageEnemyMinions 1) } }

/-- 惊骇恐魔 · Eldritch Horror（中立，8 费随从，6/10）

卡牌 id：`OG_142`（OG） -/
def eldritchHorror : Card :=
  { name := "惊骇恐魔", cost := 8,
    kind := .minion { atk := 6, hp := 10 } }

/-- 精灵弓箭手 · Elven Archer（中立，1 费随从，1/1）

战吼：造成1点伤害。 / Battlecry: Deal 1 damage.

卡牌 id：`CORE_CS2_189`（CORE）、`CS2_189`（LEGACY）、`VAN_CS2_189`（VANILLA） -/
def elvenArcher : Card :=
  { name := "精灵弓箭手", cost := 1,
    kind := .minion { atk := 1, hp := 1, battlecry := some (.damage 1) } }

/-- 魔法乌鸦 · Enchanted Raven（德鲁伊，1 费随从，2/2）

卡牌 id：`KAR_300`（KARA）、`CORE_KAR_300`（CORE_HIDDEN） -/
def enchantedRaven : Card :=
  { name := "魔法乌鸦", cost := 1,
    kind := .minion { atk := 2, hp := 2 } }

/-- 邪灵拷问者 · Evil Heckler（中立，4 费随从，5/4）

嘲讽 / Taunt

卡牌 id：`AT_114`（TGT） -/
def evilHeckler : Card :=
  { name := "邪灵拷问者", cost := 4,
    kind := .minion { atk := 5, hp := 4, taunt := true } }

/-- 自爆肿胀蝠 · Exploding Bloatbat（猎人，4 费随从，2/1）

亡语：对所有敌方随从造成2点伤害。 / Deathrattle: Deal 2 damage to all enemy minions.

卡牌 id：`ICC_021`（ICECROWN）、`CORE_ICC_021`（CORE_HIDDEN） -/
def explodingBloatbat : Card :=
  { name := "自爆肿胀蝠", cost := 4,
    kind := .minion { atk := 2, hp := 1, deathrattle := some (.damageEnemyMinions 2) } }

/-- 自爆绵羊 · Explosive Sheep（中立，2 费随从，1/1）

亡语：对所有随从造成2点伤害。 / Deathrattle: Deal 2 damage to all minions.

卡牌 id：`GVG_076`（GVG）、`CORE_GVG_076`（CORE_HIDDEN） -/
def explosiveSheep : Card :=
  { name := "自爆绵羊", cost := 2,
    kind := .minion { atk := 1, hp := 1, deathrattle := some (.damageAllMinions 2) } }

/-- 无面巨兽 · Faceless Behemoth（中立，10 费随从，10/10）

卡牌 id：`OG_141`（OG） -/
def facelessBehemoth : Card :=
  { name := "无面巨兽", cost := 10,
    kind := .minion { atk := 10, hp := 10 } }

/-- 恐怖末日守卫 · Fearsome Doomguard（术士，7 费随从，6/8）

卡牌 id：`AT_020`（TGT） -/
def fearsomeDoomguard : Card :=
  { name := "恐怖末日守卫", cost := 7,
    kind := .minion { atk := 6, hp := 8 } }

/-- 沼泽爬行者 · Fen Creeper（中立，5 费随从，3/6）

嘲讽 / Taunt

卡牌 id：`CS1_069`（EXPERT1）、`VAN_CS1_069`（VANILLA） -/
def fenCreeper : Card :=
  { name := "沼泽爬行者", cost := 5,
    kind := .minion { atk := 3, hp := 6, taunt := true } }

/-- 凶暴猿猴 · Fierce Monkey（战士，3 费随从，3/4）

嘲讽 / Taunt

卡牌 id：`LOE_022`（LOE） -/
def fierceMonkey : Card :=
  { name := "凶暴猿猴", cost := 3,
    kind := .minion { atk := 3, hp := 4, taunt := true } }

/-- 鱼排斗士 · Filletfighter（潜行者，1 费随从，3/1）

战吼：造成1点伤害。 / Battlecry: Deal 1 damage.

卡牌 id：`TSC_963`（THE_SUNKEN_CITY） -/
def filletfighter : Card :=
  { name := "鱼排斗士", cost := 1,
    kind := .minion { atk := 3, hp := 1, battlecry := some (.damage 1) } }

/-- 火元素 · Fire Elemental（萨满祭司，6 费随从，6/5）

战吼：造成4点伤害。 / Battlecry: Deal 4 damage.

卡牌 id：`CORE_CS2_042`（CORE）、`CS2_042`（LEGACY） -/
def fireElemental : Card :=
  { name := "火元素", cost := 6,
    kind := .minion { atk := 6, hp := 5, battlecry := some (.damage 4) } }

/-- 火元素 · Fire Elemental（萨满祭司，6 费随从，6/5）

战吼：造成3点伤害。 / Battlecry: Deal 3 damage.

卡牌 id：`VAN_CS2_042`（VANILLA） -/
def fireElemental_vanilla : Card :=
  { name := "火元素", cost := 6,
    kind := .minion { atk := 6, hp := 5, battlecry := some (.damage 3) } }

/-- 火羽凤凰 · Fire Plume Phoenix（中立，4 费随从，3/4）

战吼：造成3点伤害。 / Battlecry: Deal 3 damage.

卡牌 id：`CORE_UNG_084`（CORE）、`UNG_084`（UNGORO） -/
def firePlumePhoenix : Card :=
  { name := "火羽凤凰", cost := 4,
    kind := .minion { atk := 3, hp := 4, battlecry := some (.damage 3) } }

/-- 火球术 · Fireball（法师，4 费法术）

造成6点伤害。 / Deal 6 damage.

卡牌 id：`CORE_CS2_029`（CORE）、`CS2_029`（LEGACY）、`VAN_CS2_029`（VANILLA） -/
def fireball : Card :=
  { name := "火球术", cost := 4,
    kind := .spell (.damage 6) }

/-- 烈焰风暴 · Flamestrike（法师，7 费法术）

对所有敌方随从造成5点伤害。 / Deal 5 damage to all enemy minions.

卡牌 id：`CORE_CS2_032`（CORE）、`CS2_032`（LEGACY） -/
def flamestrike : Card :=
  { name := "烈焰风暴", cost := 7,
    kind := .spell (.damageEnemyMinions 5) }

/-- 烈焰风暴 · Flamestrike（法师，7 费法术）

对所有敌方随从造成4点伤害。 / Deal 4 damage to all enemy minions.

卡牌 id：`VAN_CS2_032`（VANILLA） -/
def flamestrike_vanilla : Card :=
  { name := "烈焰风暴", cost := 7,
    kind := .spell (.damageEnemyMinions 4) }

/-- 强袭坦克 · Force-Tank MAX（中立，8 费随从，7/7）

圣盾 / Divine Shield

卡牌 id：`GVG_079`（GVG） -/
def forceTankMax : Card :=
  { name := "强袭坦克", cost := 8,
    kind := .minion { atk := 7, hp := 7, divineShield := true } }

/-- 疲倦的大一新生 · Frazzled Freshman（牧师，1 费随从，1/4）

卡牌 id：`SCH_137`（SCHOLOMANCE） -/
def frazzledFreshman : Card :=
  { name := "疲倦的大一新生", cost := 1,
    kind := .minion { atk := 1, hp := 4 } }

/-- 霜狼步兵 · Frostwolf Grunt（中立，2 费随从，2/2）

嘲讽 / Taunt

卡牌 id：`CS2_121`（LEGACY）、`VAN_CS2_121`（VANILLA） -/
def frostwolfGrunt : Card :=
  { name := "霜狼步兵", cost := 2,
    kind := .minion { atk := 2, hp := 2, taunt := true } }

/-- 暴怒的双头巨人 · Furious Ettin（中立，7 费随从，5/9）

嘲讽 / Taunt

卡牌 id：`GIL_120`（GILNEAS） -/
def furiousEttin : Card :=
  { name := "暴怒的双头巨人", cost := 7,
    kind := .minion { atk := 5, hp := 9, taunt := true } }

/-- 巨型乳齿象 · Giant Mastodon（中立，9 费随从，6/12）

嘲讽 / Taunt

卡牌 id：`UNG_071`（UNGORO） -/
def giantMastodon : Card :=
  { name := "巨型乳齿象", cost := 9,
    kind := .minion { atk := 6, hp := 12, taunt := true } }

/-- 诺莫瑞根步兵 · Gnomeregan Infantry（中立，3 费随从，1/4）

冲锋，嘲讽 / Charge Taunt

卡牌 id：`GVG_098`（GVG） -/
def gnomereganInfantry : Card :=
  { name := "诺莫瑞根步兵", cost := 3,
    kind := .minion { atk := 1, hp := 4, taunt := true, charge := true } }

/-- 侏儒发明家 · Gnomish Inventor（中立，4 费随从，2/4）

战吼：抽一张牌。 / Battlecry: Draw a card.

卡牌 id：`CS2_147`（LEGACY）、`VAN_CS2_147`（VANILLA） -/
def gnomishInventor : Card :=
  { name := "侏儒发明家", cost := 4,
    kind := .minion { atk := 2, hp := 4, battlecry := some (.draw 1) } }

/-- 地精炸弹 · Goblin Bomb（中立，1 费随从，0/2）

亡语：对敌方英雄造成2点伤害。 / Deathrattle: Deal 2 damage to the enemy hero.

卡牌 id：`BOT_031`（BOOMSDAY） -/
def goblinBomb : Card :=
  { name := "地精炸弹", cost := 1,
    kind := .minion { atk := 0, hp := 2, deathrattle := some (.damageEnemyHero 2) } }

/-- 闪金镇步兵 · Goldshire Footman（中立，1 费随从，1/2）

嘲讽 / Taunt

卡牌 id：`CS1_042`（LEGACY）、`VAN_CS1_042`（VANILLA） -/
def goldshireFootman : Card :=
  { name := "闪金镇步兵", cost := 1,
    kind := .minion { atk := 1, hp := 2, taunt := true } }

/-- 重装佣兵 · Hired Gun（中立，3 费随从，4/3）

嘲讽 / Taunt

卡牌 id：`CFM_653`（GANGS） -/
def hiredGun : Card :=
  { name := "重装佣兵", cost := 3,
    kind := .minion { atk := 4, hp := 3, taunt := true } }

/-- 神圣惩击 · Holy Smite（牧师，1 费法术）

造成2点伤害。 / Deal 2 damage.

卡牌 id：`VAN_CS1_130`（VANILLA） -/
def holySmite : Card :=
  { name := "神圣惩击", cost := 1,
    kind := .spell (.damage 2) }

/-- 冰霜暴怒者 · Ice Rager（中立，3 费随从，5/2）

卡牌 id：`AT_092`（TGT）、`CORE_AT_092`（CORE_HIDDEN） -/
def iceRager : Card :=
  { name := "冰霜暴怒者", cost := 3,
    kind := .minion { atk := 5, hp := 2 } }

/-- 埃隆巴克保护者 · Ironbark Protector（德鲁伊，8 费随从，8/8）

嘲讽 / Taunt

卡牌 id：`CS2_232`（LEGACY）、`VAN_CS2_232`（VANILLA） -/
def ironbarkProtector : Card :=
  { name := "埃隆巴克保护者", cost := 8,
    kind := .minion { atk := 8, hp := 8, taunt := true } }

/-- 铁炉堡火枪手 · Ironforge Rifleman（中立，3 费随从，2/2）

战吼：造成1点伤害。 / Battlecry: Deal 1 damage.

卡牌 id：`CS2_141`（LEGACY）、`VAN_CS2_141`（VANILLA） -/
def ironforgeRifleman : Card :=
  { name := "铁炉堡火枪手", cost := 3,
    kind := .minion { atk := 2, hp := 2, battlecry := some (.damage 1) } }

/-- 铁鬃灰熊 · Ironfur Grizzly（中立，3 费随从，3/3）

嘲讽 / Taunt

卡牌 id：`CS2_125`（LEGACY）、`VAN_CS2_125`（VANILLA） -/
def ironfurGrizzly : Card :=
  { name := "铁鬃灰熊", cost := 3,
    kind := .minion { atk := 3, hp := 3, taunt := true } }

/-- 暴龙王克鲁什 · King Krush（猎人，9 费随从，8/8）

冲锋 / Charge

卡牌 id：`EX1_543`（EXPERT1）、`VAN_EX1_543`（VANILLA）、`CORE_EX1_543`（CORE_HIDDEN） -/
def kingKrush : Card :=
  { name := "暴龙王克鲁什", cost := 9,
    kind := .minion { atk := 8, hp := 8, charge := true } }

/-- 狗头人沙漠步兵 · Kobold Sandtrooper（中立，2 费随从，2/1）

亡语：对敌方英雄造成3点伤害。 / Deathrattle: Deal 3 damage to the enemy hero.

卡牌 id：`ULD_184`（ULDUM） -/
def koboldSandtrooper : Card :=
  { name := "狗头人沙漠步兵", cost := 2,
    kind := .minion { atk := 2, hp := 1, deathrattle := some (.damageEnemyHero 3) } }

/-- 库卡隆精英卫士 · Kor'kron Elite（战士，4 费随从，4/3）

冲锋 / Charge

卡牌 id：`NEW1_011`（LEGACY）、`VAN_NEW1_011`（VANILLA） -/
def korkronElite : Card :=
  { name := "库卡隆精英卫士", cost := 4,
    kind := .minion { atk := 4, hp := 3, charge := true } }

/-- 麻风侏儒 · Leper Gnome（中立，1 费随从，2/1）

亡语：对敌方英雄造成2点伤害。 / Deathrattle: Deal 2 damage to the enemy hero.

卡牌 id：`EX1_029`（EXPERT1）、`VAN_EX1_029`（VANILLA） -/
def leperGnome : Card :=
  { name := "麻风侏儒", cost := 1,
    kind := .minion { atk := 2, hp := 1, deathrattle := some (.damageEnemyHero 2) } }

/-- 活化纪念碑 · Living Monument（中立，10 费随从，10/10）

嘲讽 / Taunt

卡牌 id：`ULD_193`（ULDUM） -/
def livingMonument : Card :=
  { name := "活化纪念碑", cost := 10,
    kind := .minion { atk := 10, hp := 10, taunt := true } }

/-- 战利品贮藏者 · Loot Hoarder（中立，2 费随从，2/1）

亡语：抽一张牌。 / Deathrattle: Draw a card.

卡牌 id：`CORE_EX1_096`（CORE）、`EX1_096`（EXPERT1）、`VAN_EX1_096`（VANILLA） -/
def lootHoarder : Card :=
  { name := "战利品贮藏者", cost := 2,
    kind := .minion { atk := 2, hp := 1, deathrattle := some (.draw 1) } }

/-- 竞技场主宰 · Lord of the Arena（中立，6 费随从，6/5）

嘲讽 / Taunt

卡牌 id：`CS2_162`（LEGACY）、`VAN_CS2_162`（VANILLA） -/
def lordOfTheArena : Card :=
  { name := "竞技场主宰", cost := 6,
    kind := .minion { atk := 6, hp := 5, taunt := true } }

/-- 迷失的陆行鸟 · Lost Tallstrider（中立，4 费随从，5/4）

卡牌 id：`GVG_071`（GVG） -/
def lostTallstrider : Card :=
  { name := "迷失的陆行鸟", cost := 4,
    kind := .minion { atk := 5, hp := 4 } }

/-- 岩浆暴怒者 · Magma Rager（中立，3 费随从，5/1）

卡牌 id：`CS2_118`（LEGACY）、`VAN_CS2_118`（VANILLA） -/
def magmaRager : Card :=
  { name := "岩浆暴怒者", cost := 3,
    kind := .minion { atk := 5, hp := 1 } }

/-- 克苏恩面具 · Mask of C'Thun（法师，7 费法术）

造成10点伤害，随机分配到所有敌人身上。 / Deal 10 damage randomly split among all enemies.

卡牌 id：`DMF_103`（DARKMOON_FAIRE） -/
def maskOfCthun : Card :=
  { name := "克苏恩面具", cost := 7,
    kind := .randomSpell (.missiles 10) }

/-- 癫狂的游客 · Midway Maniac（术士，2 费随从，1/5）

嘲讽 / Taunt

卡牌 id：`DMF_114`（DARKMOON_FAIRE） -/
def midwayManiac : Card :=
  { name := "癫狂的游客", cost := 2,
    kind := .minion { atk := 1, hp := 5, taunt := true } }

/-- 心灵震爆 · Mind Blast（牧师，2 费法术）

对敌方英雄造成5点伤害。 / Deal 5 damage to the enemy hero.

卡牌 id：`DS1_233`（LEGACY）、`VAN_DS1_233`（VANILLA） -/
def mindBlast : Card :=
  { name := "心灵震爆", cost := 2,
    kind := .spell (.damageEnemyHero 5) }

/-- 魔古山守望者 · Mogu'shan Warden（中立，4 费随从，1/7）

嘲讽 / Taunt

卡牌 id：`EX1_396`（EXPERT1）、`VAN_EX1_396`（VANILLA） -/
def mogushanWarden : Card :=
  { name := "魔古山守望者", cost := 4,
    kind := .minion { atk := 1, hp := 7, taunt := true } }

/-- 月火术 · Moonfire（德鲁伊，0 费法术）

造成1点伤害。 / Deal 1 damage.

卡牌 id：`CS2_008`（LEGACY）、`VAN_CS2_008`（VANILLA）、`Core_CS2_008`（CORE_HIDDEN） -/
def moonfire : Card :=
  { name := "月火术", cost := 0,
    kind := .spell (.damage 1) }

/-- 莫什奥格执行者 · Mosh'Ogg Enforcer（中立，8 费随从，2/14）

嘲讽 圣盾 / Taunt Divine Shield

卡牌 id：`TRL_513`（TROLL） -/
def moshoggEnforcer : Card :=
  { name := "莫什奥格执行者", cost := 8,
    kind := .minion { atk := 2, hp := 14, taunt := true, divineShield := true } }

/-- 鱼人袭击者 · Murloc Raider（中立，1 费随从，2/1）

卡牌 id：`CS2_168`（LEGACY）、`VAN_CS2_168`（VANILLA） -/
def murlocRaider : Card :=
  { name := "鱼人袭击者", cost := 1,
    kind := .minion { atk := 2, hp := 1 } }

/-- 鱼人宝宝 · Murloc Tinyfin（中立，0 费随从，1/1）

卡牌 id：`LOEA10_3`（LOE）、`CORE_LOEA10_3`（CORE_HIDDEN） -/
def murlocTinyfin : Card :=
  { name := "鱼人宝宝", cost := 0,
    kind := .minion { atk := 1, hp := 1 } }

/-- 海军水雷 · Naval Mine（中立，2 费随从，0/2）

亡语：对敌方英雄造成4点伤害。 / Deathrattle: Deal 4 damage to the enemy hero.

卡牌 id：`TSC_001`（THE_SUNKEN_CITY） -/
def navalMine : Card :=
  { name := "海军水雷", cost := 2,
    kind := .minion { atk := 0, hp := 2, deathrattle := some (.damageEnemyHero 4) } }

/-- 夜刃刺客 · Nightblade（中立，5 费随从，4/4）

战吼：对敌方英雄造成3点伤害。 / Battlecry: Deal 3 damage to the enemy hero.

卡牌 id：`EX1_593`（LEGACY）、`VAN_EX1_593`（VANILLA） -/
def nightblade : Card :=
  { name := "夜刃刺客", cost := 5,
    kind := .minion { atk := 4, hp := 4, battlecry := some (.damageEnemyHero 3) } }

/-- 北海海怪 · North Sea Kraken（中立，9 费随从，9/7）

战吼：造成4点伤害。 / Battlecry: Deal 4 damage.

卡牌 id：`AT_103`（TGT） -/
def northSeaKraken : Card :=
  { name := "北海海怪", cost := 9,
    kind := .minion { atk := 9, hp := 7, battlecry := some (.damage 4) } }

/-- 工程师学徒 · Novice Engineer（中立，2 费随从，1/1）

战吼：抽一张牌。 / Battlecry: Draw a card.

卡牌 id：`EX1_015`（LEGACY）、`VAN_EX1_015`（VANILLA） -/
def noviceEngineer : Card :=
  { name := "工程师学徒", cost := 2,
    kind := .minion { atk := 1, hp := 1, battlecry := some (.draw 1) } }

/-- 绿洲钳嘴龟 · Oasis Snapjaw（中立，4 费随从，2/7）

卡牌 id：`CS2_119`（LEGACY）、`VAN_CS2_119`（VANILLA） -/
def oasisSnapjaw : Card :=
  { name := "绿洲钳嘴龟", cost := 4,
    kind := .minion { atk := 2, hp := 7 } }

/-- 八爪巨怪 · Octosari（中立，8 费随从，8/8）

亡语：抽八张牌。 / Deathrattle: Draw 8 cards.

卡牌 id：`ULD_177`（ULDUM）、`CORE_ULD_177`（CORE_HIDDEN） -/
def octosari : Card :=
  { name := "八爪巨怪", cost := 8,
    kind := .minion { atk := 8, hp := 8, deathrattle := some (.draw 8) } }

/-- 深坑鳄鱼 · Pit Crocolisk（中立，8 费随从，5/6）

战吼：造成5点伤害。 / Battlecry: Deal 5 damage.

卡牌 id：`ULD_190`（ULDUM） -/
def pitCrocolisk : Card :=
  { name := "深坑鳄鱼", cost := 8,
    kind := .minion { atk := 5, hp := 6, battlecry := some (.damage 5) } }

/-- 格斗士 · Pit Fighter（中立，5 费随从，5/6）

卡牌 id：`AT_101`（TGT） -/
def pitFighter : Card :=
  { name := "格斗士", cost := 5,
    kind := .minion { atk := 5, hp := 6 } }

/-- 被感染的贮藏者 · Polluted Hoarder（中立，4 费随从，4/2）

亡语：抽一张牌。 / Deathrattle: Draw a card.

卡牌 id：`OG_323`（OG） -/
def pollutedHoarder : Card :=
  { name := "被感染的贮藏者", cost := 4,
    kind := .minion { atk := 4, hp := 2, deathrattle := some (.draw 1) } }

/-- 自负的演员 · Pompous Thespian（中立，2 费随从，3/2）

嘲讽 / Taunt

卡牌 id：`KAR_011`（KARA） -/
def pompousThespian : Card :=
  { name := "自负的演员", cost := 2,
    kind := .minion { atk := 3, hp := 2, taunt := true } }

/-- 能量灌注 · Power Infusion（牧师，4 费法术）

使一个随从获得+2/+6。 / Give a minion +2/+6.

卡牌 id：`EX1_194`（LEGACY）、`CORE_EX1_194`（CORE_HIDDEN） -/
def powerInfusion : Card :=
  { name := "能量灌注", cost := 4,
    kind := .spell (.buff 2 6) }

/-- 真言术：触 · Power Word: Tentacles（牧师，5 费法术）

使一个随从获得+2/+6。 / Give a minion +2/+6.

卡牌 id：`OG_094`（OG） -/
def powerWordTentacles : Card :=
  { name := "真言术：触", cost := 5,
    kind := .spell (.buff 2 6) }

/-- 闹闹机器人 · Psych-o-Tron（中立，5 费随从，3/4）

嘲讽 圣盾 / Taunt Divine Shield

卡牌 id：`OG_145`（OG） -/
def psychOTron : Card :=
  { name := "闹闹机器人", cost := 5,
    kind := .minion { atk := 3, hp := 4, taunt := true, divineShield := true } }

/-- 公辩律师 · Public Defender（战士，2 费随从，0/7）

嘲讽 / Taunt

卡牌 id：`CFM_300`（GANGS） -/
def publicDefender : Card :=
  { name := "公辩律师", cost := 2,
    kind := .minion { atk := 0, hp := 7, taunt := true } }

/-- 淤泥践踏者 · Puddlestomper（中立，2 费随从，3/2）

卡牌 id：`GVG_064`（GVG） -/
def puddlestomper : Card :=
  { name := "淤泥践踏者", cost := 2,
    kind := .minion { atk := 3, hp := 2 } }

/-- 炎爆术 · Pyroblast（法师，10 费法术）

造成10点伤害。 / Deal 10 damage.

卡牌 id：`EX1_279`（EXPERT1）、`VAN_EX1_279`（VANILLA）、`CORE_EX1_279`（CORE_HIDDEN） -/
def pyroblast : Card :=
  { name := "炎爆术", cost := 10,
    kind := .spell (.damage 10) }

/-- 鲁莽火箭兵 · Reckless Rocketeer（中立，6 费随从，5/2）

冲锋 / Charge

卡牌 id：`CS2_213`（LEGACY）、`VAN_CS2_213`（VANILLA） -/
def recklessRocketeer : Card :=
  { name := "鲁莽火箭兵", cost := 6,
    kind := .minion { atk := 5, hp := 2, charge := true } }

/-- 正义保护者 · Righteous Protector（圣骑士，1 费随从，1/1）

嘲讽 圣盾 / Taunt Divine Shield

卡牌 id：`CORE_ICC_038`（CORE）、`ICC_038`（ICECROWN） -/
def righteousProtector : Card :=
  { name := "正义保护者", cost := 1,
    kind := .minion { atk := 1, hp := 1, taunt := true, divineShield := true } }

/-- 淡水鳄 · River Crocolisk（中立，2 费随从，2/3）

卡牌 id：`CS2_120`（LEGACY）、`VAN_CS2_120`（VANILLA）、`CORE_CS2_120`（CORE_HIDDEN） -/
def riverCrocolisk : Card :=
  { name := "淡水鳄", cost := 2,
    kind := .minion { atk := 2, hp := 3 } }

/-- 岩石暴怒者 · Rock Rager（中立，2 费随从，5/1）

嘲讽 / Taunt

卡牌 id：`DMF_044`（DARKMOON_FAIRE） -/
def rockRager : Card :=
  { name := "岩石暴怒者", cost := 2,
    kind := .minion { atk := 5, hp := 1, taunt := true } }

/-- 符文蛋 · Runic Egg（中立，1 费随从，0/2）

亡语：抽一张牌。 / Deathrattle: Draw a card.

卡牌 id：`KAR_029`（KARA） -/
def runicEgg : Card :=
  { name := "符文蛋", cost := 1,
    kind := .minion { atk := 0, hp := 2, deathrattle := some (.draw 1) } }

/-- 熟练的水手 · Salty Dog（中立，5 费随从，7/4）

卡牌 id：`GVG_070`（GVG） -/
def saltyDog : Card :=
  { name := "熟练的水手", cost := 5,
    kind := .minion { atk := 7, hp := 4 } }

/-- 流沙巨口 · Sandmaw（中立，3 费随从，7/2）

卡牌 id：`TIME_053`（TIME_TRAVEL） -/
def sandmaw : Card :=
  { name := "流沙巨口", cost := 3,
    kind := .minion { atk := 7, hp := 2 } }

/-- 血色十字军战士 · Scarlet Crusader（中立，3 费随从，3/1）

圣盾 / Divine Shield

卡牌 id：`EX1_020`（EXPERT1）、`VAN_EX1_020`（VANILLA） -/
def scarletCrusader : Card :=
  { name := "血色十字军战士", cost := 3,
    kind := .minion { atk := 3, hp := 1, divineShield := true } }

/-- 森金持盾卫士 · Sen'jin Shieldmasta（中立，4 费随从，3/5）

嘲讽 / Taunt

卡牌 id：`CORE_CS2_179`（CORE）、`CS2_179`（LEGACY）、`VAN_CS2_179`（VANILLA） -/
def senjinShieldmasta : Card :=
  { name := "森金持盾卫士", cost := 4,
    kind := .minion { atk := 3, hp := 5, taunt := true } }

/-- 暗影之灵 · Shadowed Spirit（牧师，3 费随从，4/3）

亡语：对敌方英雄造成3点伤害。 / Deathrattle: Deal 3 damage to the enemy hero.

卡牌 id：`LEG_CS3_013`（LEGACY）、`CS3_013`（CORE_HIDDEN） -/
def shadowedSpirit : Card :=
  { name := "暗影之灵", cost := 3,
    kind := .minion { atk := 4, hp := 3, deathrattle := some (.damageEnemyHero 3) } }

/-- 持盾卫士 · Shieldbearer（中立，1 费随从，0/4）

嘲讽 / Taunt

卡牌 id：`EX1_405`（EXPERT1）、`VAN_EX1_405`（VANILLA） -/
def shieldbearer : Card :=
  { name := "持盾卫士", cost := 1,
    kind := .minion { atk := 0, hp := 4, taunt := true } }

/-- 护盾机器人 · Shielded Minibot（圣骑士，2 费随从，2/2）

圣盾 / Divine Shield

卡牌 id：`GVG_058`（GVG） -/
def shieldedMinibot : Card :=
  { name := "护盾机器人", cost := 2,
    kind := .minion { atk := 2, hp := 2, divineShield := true } }

/-- 银背族长 · Silverback Patriarch（中立，3 费随从，1/4）

嘲讽 / Taunt

卡牌 id：`CS2_127`（LEGACY）、`VAN_CS2_127`（VANILLA） -/
def silverbackPatriarch : Card :=
  { name := "银背族长", cost := 3,
    kind := .minion { atk := 1, hp := 4, taunt := true } }

/-- 银月城卫兵 · Silvermoon Guardian（中立，4 费随从，3/3）

圣盾 / Divine Shield

卡牌 id：`EX1_023`（EXPERT1）、`VAN_EX1_023`（VANILLA） -/
def silvermoonGuardian : Card :=
  { name := "银月城卫兵", cost := 4,
    kind := .minion { atk := 3, hp := 3, divineShield := true } }

/-- 影袭 · Sinister Strike（潜行者，1 费法术）

对敌方英雄造成3点伤害。 / Deal 3 damage to the enemy hero.

卡牌 id：`CS2_075`（LEGACY）、`VAN_CS2_075`（VANILLA）、`CORE_CS2_075`（CORE_HIDDEN） -/
def sinisterStrike : Card :=
  { name := "影袭", cost := 1,
    kind := .spell (.damageEnemyHero 3) }

/-- 贪睡巨龙 · Sleepy Dragon（中立，9 费随从，6/12）

嘲讽 / Taunt

卡牌 id：`CORE_LOOT_137`（CORE）、`LOOT_137`（LOOTAPALOOZA） -/
def sleepyDragon : Card :=
  { name := "贪睡巨龙", cost := 9,
    kind := .minion { atk := 6, hp := 12, taunt := true } }

/-- 雪鳍企鹅 · Snowflipper Penguin（中立，0 费随从，1/1）

卡牌 id：`ICC_023`（ICECROWN）、`CORE_ICC_023`（CORE_HIDDEN） -/
def snowflipperPenguin : Card :=
  { name := "雪鳍企鹅", cost := 0,
    kind := .minion { atk := 1, hp := 1 } }

/-- 蜘蛛坦克 · Spider Tank（中立，3 费随从，3/4）

卡牌 id：`GVG_044`（GVG）、`CORE_GVG_044`（CORE_HIDDEN） -/
def spiderTank : Card :=
  { name := "蜘蛛坦克", cost := 3,
    kind := .minion { atk := 3, hp := 4 } }

/-- 弹簧火箭犬 · Spring Rocket（中立，3 费随从，2/1）

战吼：造成2点伤害。 / Battlecry: Deal 2 damage.

卡牌 id：`BOT_308`（BOOMSDAY） -/
def springRocket : Card :=
  { name := "弹簧火箭犬", cost := 3,
    kind := .minion { atk := 2, hp := 1, battlecry := some (.damage 2) } }

/-- 疾跑 · Sprint（潜行者，5 费法术）

抽四张牌。 / Draw 4 cards.

卡牌 id：`CS2_077`（LEGACY）、`CORE_CS2_077`（CORE_HIDDEN） -/
def sprint : Card :=
  { name := "疾跑", cost := 5,
    kind := .spell (.draw 4) }

/-- 疾跑 · Sprint（潜行者，7 费法术）

抽四张牌。 / Draw 4 cards.

卡牌 id：`VAN_CS2_077`（VANILLA） -/
def sprint_vanilla : Card :=
  { name := "疾跑", cost := 7,
    kind := .spell (.draw 4) }

/-- 裂地触须 · Squirming Tentacle（中立，3 费随从，2/4）

嘲讽 / Taunt

卡牌 id：`OG_327`（OG） -/
def squirmingTentacle : Card :=
  { name := "裂地触须", cost := 3,
    kind := .minion { atk := 2, hp := 4, taunt := true } }

/-- 剑龙 · Stegodon（中立，4 费随从，2/6）

嘲讽 / Taunt

卡牌 id：`UNG_810`（UNGORO） -/
def stegodon : Card :=
  { name := "剑龙", cost := 4,
    kind := .minion { atk := 2, hp := 6, taunt := true } }

/-- 石牙野猪 · Stonetusk Boar（中立，1 费随从，1/1）

冲锋 / Charge

卡牌 id：`CS2_171`（LEGACY）、`VAN_CS2_171`（VANILLA） -/
def stonetuskBoar : Card :=
  { name := "石牙野猪", cost := 1,
    kind := .minion { atk := 1, hp := 1, charge := true } }

/-- 雷矛特种兵 · Stormpike Commando（中立，5 费随从，4/2）

战吼：造成2点伤害。 / Battlecry: Deal 2 damage.

卡牌 id：`CS2_150`（LEGACY）、`VAN_CS2_150`（VANILLA） -/
def stormpikeCommando : Card :=
  { name := "雷矛特种兵", cost := 5,
    kind := .minion { atk := 4, hp := 2, battlecry := some (.damage 2) } }

/-- 暴风城骑士 · Stormwind Knight（中立，4 费随从，2/5）

冲锋 / Charge

卡牌 id：`CS2_131`（LEGACY）、`VAN_CS2_131`（VANILLA） -/
def stormwindKnight : Card :=
  { name := "暴风城骑士", cost := 4,
    kind := .minion { atk := 2, hp := 5, charge := true } }

/-- 烈日行者 · Sunwalker（中立，6 费随从，4/5）

嘲讽 圣盾 / Taunt Divine Shield

卡牌 id：`EX1_032`（EXPERT1）、`VAN_EX1_032`（VANILLA） -/
def sunwalker : Card :=
  { name := "烈日行者", cost := 6,
    kind := .minion { atk := 4, hp := 5, taunt := true, divineShield := true } }

/-- 活动假人 · Target Dummy（中立，0 费随从，0/2）

嘲讽 / Taunt

卡牌 id：`GVG_093`（GVG） -/
def targetDummy : Card :=
  { name := "活动假人", cost := 0,
    kind := .minion { atk := 0, hp := 2, taunt := true } }

/-- 恩佐斯的触须 · Tentacle of N'Zoth（中立，1 费随从，1/1）

亡语：对所有随从造成1点伤害。 / Deathrattle: Deal 1 damage to all minions.

卡牌 id：`OG_151`（OG） -/
def tentacleOfNzoth : Card :=
  { name := "恩佐斯的触须", cost := 1,
    kind := .minion { atk := 1, hp := 1, deathrattle := some (.damageAllMinions 1) } }

/-- 赛场观众 · Tournament Attendee（中立，1 费随从，2/1）

嘲讽 / Taunt

卡牌 id：`AT_097`（TGT） -/
def tournamentAttendee : Card :=
  { name := "赛场观众", cost := 1,
    kind := .minion { atk := 2, hp := 1, taunt := true } }

/-- 宝藏守卫 · Treasure Guard（中立，3 费随从，1/5）

嘲讽，亡语：抽一张牌。 / Taunt Deathrattle: Draw a card.

卡牌 id：`TSC_938`（THE_SUNKEN_CITY） -/
def treasureGuard : Card :=
  { name := "宝藏守卫", cost := 3,
    kind := .minion { atk := 1, hp := 5, taunt := true, deathrattle := some (.draw 1) } }

/-- 坑道爆破师 · Tunnel Blaster（中立，7 费随从，3/7）

嘲讽，亡语：对所有随从造成3点伤害。 / Taunt Deathrattle: Deal 3 damage to all minions.

卡牌 id：`DAL_775`（DALARAN） -/
def tunnelBlaster : Card :=
  { name := "坑道爆破师", cost := 7,
    kind := .minion { atk := 3, hp := 7, taunt := true, deathrattle := some (.damageAllMinions 3) } }

/-- 暮光烈焰召唤者 · Twilight Flamecaller（法师，3 费随从，2/2）

战吼：对所有敌方随从造成1点伤害。 / Battlecry: Deal 1 damage to all enemy minions.

卡牌 id：`OG_083`（OG） -/
def twilightFlamecaller : Card :=
  { name := "暮光烈焰召唤者", cost := 3,
    kind := .minion { atk := 2, hp := 2, battlecry := some (.damageEnemyMinions 1) } }

/-- 超巨摩天龙 · Ultragigasaur（中立，11 费随从，14/28）

卡牌 id：`TLC_248`（THE_LOST_CITY） -/
def ultragigasaur : Card :=
  { name := "超巨摩天龙", cost := 11,
    kind := .minion { atk := 14, hp := 28 } }

/-- 摩天龙 · Ultrasaur（中立，10 费随从，7/14）

卡牌 id：`UNG_806`（UNGORO） -/
def ultrasaur : Card :=
  { name := "摩天龙", cost := 10,
    kind := .minion { atk := 7, hp := 14 } }

/-- 破铜烂铁机器人 · Unpowered Steambot（中立，4 费随从，0/9）

嘲讽 / Taunt

卡牌 id：`GIL_809`（GILNEAS） -/
def unpoweredSteambot : Card :=
  { name := "破铜烂铁机器人", cost := 4,
    kind := .minion { atk := 0, hp := 9, taunt := true } }

/-- 蹒跚的食尸鬼 · Unstable Ghoul（中立，2 费随从，1/3）

嘲讽，亡语：对所有随从造成1点伤害。 / Taunt. Deathrattle: Deal 1 damage to all minions.

卡牌 id：`FP1_024`（NAXX） -/
def unstableGhoul : Card :=
  { name := "蹒跚的食尸鬼", cost := 2,
    kind := .minion { atk := 1, hp := 3, taunt := true, deathrattle := some (.damageAllMinions 1) } }

/-- 可升级机器人 · Upgradeable Framebot（中立，2 费随从，1/5）

卡牌 id：`BOT_309`（BOOMSDAY） -/
def upgradeableFramebot : Card :=
  { name := "可升级机器人", cost := 2,
    kind := .minion { atk := 1, hp := 5 } }

/-- 虚空行者 · Voidwalker（术士，1 费随从，1/3）

嘲讽 / Taunt

卡牌 id：`CS2_065`（LEGACY）、`VAN_CS2_065`（VANILLA）、`CORE_CS2_065`（CORE_HIDDEN） -/
def voidwalker : Card :=
  { name := "虚空行者", cost := 1,
    kind := .minion { atk := 1, hp := 3, taunt := true } }

/-- 火山药水 · Volcanic Potion（法师，3 费法术）

对所有随从造成2点伤害。 / Deal 2 damage to all minions.

卡牌 id：`CFM_065`（GANGS） -/
def volcanicPotion : Card :=
  { name := "火山药水", cost := 3,
    kind := .spell (.damageAllMinions 2) }

/-- 作战傀儡 · War Golem（中立，7 费随从，7/7）

卡牌 id：`CS2_186`（LEGACY）、`VAN_CS2_186`（VANILLA） -/
def warGolem : Card :=
  { name := "作战傀儡", cost := 7,
    kind := .minion { atk := 7, hp := 7 } }

/-- 蜡油元素 · Wax Elemental（中立，1 费随从，0/2）

嘲讽 圣盾 / Taunt Divine Shield

卡牌 id：`LOOT_117`（LOOTAPALOOZA） -/
def waxElemental : Card :=
  { name := "蜡油元素", cost := 1,
    kind := .minion { atk := 0, hp := 2, taunt := true, divineShield := true } }

/-- 旋风斩 · Whirlwind（战士，1 费法术）

对所有随从造成1点伤害。 / Deal 1 damage to ALL minions.

卡牌 id：`EX1_400`（LEGACY）、`VAN_EX1_400`（VANILLA）、`CORE_EX1_400`（CORE_HIDDEN） -/
def whirlwind : Card :=
  { name := "旋风斩", cost := 1,
    kind := .spell (.damageAllMinions 1) }

/-- 小精灵 · Wisp（中立，0 费随从，1/1）

卡牌 id：`CS2_231`（EXPERT1）、`VAN_CS2_231`（VANILLA）、`CORE_CS2_231`（CORE_HIDDEN） -/
def wisp : Card :=
  { name := "小精灵", cost := 0,
    kind := .minion { atk := 1, hp := 1 } }

/-- 狼骑兵 · Wolfrider（中立，3 费随从，3/1）

冲锋 / Charge

卡牌 id：`CS2_124`（LEGACY）、`VAN_CS2_124`（VANILLA） -/
def wolfrider : Card :=
  { name := "狼骑兵", cost := 3,
    kind := .minion { atk := 3, hp := 1, charge := true } }

/-- 狼人欺诈者 · Worgen Greaser（中立，4 费随从，6/5）

卡牌 id：`CFM_665`（GANGS）、`WON_366`（WONDERS） -/
def worgenGreaser : Card :=
  { name := "狼人欺诈者", cost := 4,
    kind := .minion { atk := 6, hp := 5 } }

/-- 收录的所有卡牌（每个定义一项） -/
def all : List Card :=
  [amgamRager,
   amplifiedElekk,
   ancientOfBlossoms,
   ancientTotem,
   annoyOTron,
   anomalus,
   arcaneExplosion,
   arcaneIntellect,
   arcaneMissiles,
   arcaneServant,
   arcaneShot,
   arenaTreasureChest,
   argentCommander,
   argentHorserider,
   argentSquire,
   avengingWrath,
   backstreetLeper,
   bigOlWhelp,
   blazingBattlemage,
   blessingOfKings,
   bloodfenRaptor,
   blowgillSniper,
   bluegillWarrior,
   bogCreeper,
   bootyBayBodyguard,
   boulderfistOgre,
   bullDozer,
   capturedJormungar,
   carrionGrub,
   chaosNova,
   chillwindYeti,
   cinderstorm,
   consecration,
   consecration_vanilla,
   coreHound,
   dalaranCrusader,
   deskImp,
   direMole,
   divineRager,
   divineStrength,
   duskboar,
   earthRevenant,
   eldritchHorror,
   elvenArcher,
   enchantedRaven,
   evilHeckler,
   explodingBloatbat,
   explosiveSheep,
   facelessBehemoth,
   fearsomeDoomguard,
   fenCreeper,
   fierceMonkey,
   filletfighter,
   fireElemental,
   fireElemental_vanilla,
   firePlumePhoenix,
   fireball,
   flamestrike,
   flamestrike_vanilla,
   forceTankMax,
   frazzledFreshman,
   frostwolfGrunt,
   furiousEttin,
   giantMastodon,
   gnomereganInfantry,
   gnomishInventor,
   goblinBomb,
   goldshireFootman,
   hiredGun,
   holySmite,
   iceRager,
   ironbarkProtector,
   ironforgeRifleman,
   ironfurGrizzly,
   kingKrush,
   koboldSandtrooper,
   korkronElite,
   leperGnome,
   livingMonument,
   lootHoarder,
   lordOfTheArena,
   lostTallstrider,
   magmaRager,
   maskOfCthun,
   midwayManiac,
   mindBlast,
   mogushanWarden,
   moonfire,
   moshoggEnforcer,
   murlocRaider,
   murlocTinyfin,
   navalMine,
   nightblade,
   northSeaKraken,
   noviceEngineer,
   oasisSnapjaw,
   octosari,
   pitCrocolisk,
   pitFighter,
   pollutedHoarder,
   pompousThespian,
   powerInfusion,
   powerWordTentacles,
   psychOTron,
   publicDefender,
   puddlestomper,
   pyroblast,
   recklessRocketeer,
   righteousProtector,
   riverCrocolisk,
   rockRager,
   runicEgg,
   saltyDog,
   sandmaw,
   scarletCrusader,
   senjinShieldmasta,
   shadowedSpirit,
   shieldbearer,
   shieldedMinibot,
   silverbackPatriarch,
   silvermoonGuardian,
   sinisterStrike,
   sleepyDragon,
   snowflipperPenguin,
   spiderTank,
   springRocket,
   sprint,
   sprint_vanilla,
   squirmingTentacle,
   stegodon,
   stonetuskBoar,
   stormpikeCommando,
   stormwindKnight,
   sunwalker,
   targetDummy,
   tentacleOfNzoth,
   tournamentAttendee,
   treasureGuard,
   tunnelBlaster,
   twilightFlamecaller,
   ultragigasaur,
   ultrasaur,
   unpoweredSteambot,
   unstableGhoul,
   upgradeableFramebot,
   voidwalker,
   volcanicPotion,
   warGolem,
   waxElemental,
   whirlwind,
   wisp,
   wolfrider,
   worgenGreaser]

/-- 按卡牌 id 查找：同一张卡的每个版本各占一项 -/
def byId : List (String × Card) :=
  [("AT_020", fearsomeDoomguard),
   ("AT_087", argentHorserider),
   ("AT_092", iceRager),
   ("AT_097", tournamentAttendee),
   ("AT_101", pitFighter),
   ("AT_102", capturedJormungar),
   ("AT_103", northSeaKraken),
   ("AT_114", evilHeckler),
   ("BAR_750", earthRevenant),
   ("BOT_031", goblinBomb),
   ("BOT_308", springRocket),
   ("BOT_309", upgradeableFramebot),
   ("BOT_534", bullDozer),
   ("BT_235", chaosNova),
   ("CFM_065", volcanicPotion),
   ("CFM_300", publicDefender),
   ("CFM_646", backstreetLeper),
   ("CFM_647", blowgillSniper),
   ("CFM_653", hiredGun),
   ("CFM_665", worgenGreaser),
   ("CFM_854", ancientOfBlossoms),
   ("CORE_AT_092", iceRager),
   ("CORE_BT_235", chaosNova),
   ("CORE_CS2_023", arcaneIntellect),
   ("CORE_CS2_029", fireball),
   ("CORE_CS2_032", flamestrike),
   ("CORE_CS2_042", fireElemental),
   ("CORE_CS2_065", voidwalker),
   ("CORE_CS2_075", sinisterStrike),
   ("CORE_CS2_077", sprint),
   ("CORE_CS2_092", blessingOfKings),
   ("CORE_CS2_093", consecration),
   ("CORE_CS2_120", riverCrocolisk),
   ("CORE_CS2_179", senjinShieldmasta),
   ("CORE_CS2_182", chillwindYeti),
   ("CORE_CS2_189", elvenArcher),
   ("CORE_CS2_231", wisp),
   ("CORE_DS1_185", arcaneShot),
   ("CORE_EX1_008", argentSquire),
   ("CORE_EX1_096", lootHoarder),
   ("CORE_EX1_194", powerInfusion),
   ("CORE_EX1_279", pyroblast),
   ("CORE_EX1_400", whirlwind),
   ("CORE_EX1_543", kingKrush),
   ("CORE_GVG_044", spiderTank),
   ("CORE_GVG_076", explosiveSheep),
   ("CORE_GVG_085", annoyOTron),
   ("CORE_ICC_021", explodingBloatbat),
   ("CORE_ICC_023", snowflipperPenguin),
   ("CORE_ICC_038", righteousProtector),
   ("CORE_KAR_300", enchantedRaven),
   ("CORE_LOEA10_3", murlocTinyfin),
   ("CORE_LOOT_137", sleepyDragon),
   ("CORE_ULD_177", octosari),
   ("CORE_UNG_084", firePlumePhoenix),
   ("CS1_042", goldshireFootman),
   ("CS1_069", fenCreeper),
   ("CS2_008", moonfire),
   ("CS2_023", arcaneIntellect),
   ("CS2_025", arcaneExplosion),
   ("CS2_029", fireball),
   ("CS2_032", flamestrike),
   ("CS2_042", fireElemental),
   ("CS2_065", voidwalker),
   ("CS2_075", sinisterStrike),
   ("CS2_077", sprint),
   ("CS2_092", blessingOfKings),
   ("CS2_093", consecration),
   ("CS2_118", magmaRager),
   ("CS2_119", oasisSnapjaw),
   ("CS2_120", riverCrocolisk),
   ("CS2_121", frostwolfGrunt),
   ("CS2_124", wolfrider),
   ("CS2_125", ironfurGrizzly),
   ("CS2_127", silverbackPatriarch),
   ("CS2_131", stormwindKnight),
   ("CS2_141", ironforgeRifleman),
   ("CS2_147", gnomishInventor),
   ("CS2_150", stormpikeCommando),
   ("CS2_162", lordOfTheArena),
   ("CS2_168", murlocRaider),
   ("CS2_171", stonetuskBoar),
   ("CS2_172", bloodfenRaptor),
   ("CS2_173", bluegillWarrior),
   ("CS2_179", senjinShieldmasta),
   ("CS2_182", chillwindYeti),
   ("CS2_186", warGolem),
   ("CS2_187", bootyBayBodyguard),
   ("CS2_189", elvenArcher),
   ("CS2_200", boulderfistOgre),
   ("CS2_201", coreHound),
   ("CS2_213", recklessRocketeer),
   ("CS2_231", wisp),
   ("CS2_232", ironbarkProtector),
   ("CS3_013", shadowedSpirit),
   ("Core_CS2_008", moonfire),
   ("Core_CS2_200", boulderfistOgre),
   ("DAL_085", dalaranCrusader),
   ("DAL_092", arcaneServant),
   ("DAL_775", tunnelBlaster),
   ("DMF_044", rockRager),
   ("DMF_103", maskOfCthun),
   ("DMF_114", midwayManiac),
   ("DRG_054", bigOlWhelp),
   ("DRG_239", blazingBattlemage),
   ("DS1_185", arcaneShot),
   ("DS1_233", mindBlast),
   ("ETC_086", amplifiedElekk),
   ("EX1_008", argentSquire),
   ("EX1_015", noviceEngineer),
   ("EX1_020", scarletCrusader),
   ("EX1_023", silvermoonGuardian),
   ("EX1_029", leperGnome),
   ("EX1_032", sunwalker),
   ("EX1_067", argentCommander),
   ("EX1_096", lootHoarder),
   ("EX1_194", powerInfusion),
   ("EX1_277", arcaneMissiles),
   ("EX1_279", pyroblast),
   ("EX1_384", avengingWrath),
   ("EX1_396", mogushanWarden),
   ("EX1_400", whirlwind),
   ("EX1_405", shieldbearer),
   ("EX1_543", kingKrush),
   ("EX1_593", nightblade),
   ("FP1_024", unstableGhoul),
   ("GIL_120", furiousEttin),
   ("GIL_147", cinderstorm),
   ("GIL_809", unpoweredSteambot),
   ("GVG_044", spiderTank),
   ("GVG_058", shieldedMinibot),
   ("GVG_064", puddlestomper),
   ("GVG_070", saltyDog),
   ("GVG_071", lostTallstrider),
   ("GVG_076", explosiveSheep),
   ("GVG_079", forceTankMax),
   ("GVG_085", annoyOTron),
   ("GVG_093", targetDummy),
   ("GVG_098", gnomereganInfantry),
   ("ICC_021", explodingBloatbat),
   ("ICC_023", snowflipperPenguin),
   ("ICC_038", righteousProtector),
   ("KAR_011", pompousThespian),
   ("KAR_029", runicEgg),
   ("KAR_300", enchantedRaven),
   ("LEG_CS3_013", shadowedSpirit),
   ("LOEA10_3", murlocTinyfin),
   ("LOE_022", fierceMonkey),
   ("LOOT_117", waxElemental),
   ("LOOT_137", sleepyDragon),
   ("LOOT_258", direMole),
   ("NEW1_011", korkronElite),
   ("OG_083", twilightFlamecaller),
   ("OG_094", powerWordTentacles),
   ("OG_120", anomalus),
   ("OG_141", facelessBehemoth),
   ("OG_142", eldritchHorror),
   ("OG_145", psychOTron),
   ("OG_151", tentacleOfNzoth),
   ("OG_153", bogCreeper),
   ("OG_223", divineStrength),
   ("OG_248", amgamRager),
   ("OG_323", pollutedHoarder),
   ("OG_325", carrionGrub),
   ("OG_326", duskboar),
   ("OG_327", squirmingTentacle),
   ("SCH_137", frazzledFreshman),
   ("SCH_143", divineRager),
   ("SCH_145", deskImp),
   ("TIME_053", sandmaw),
   ("TLC_248", ultragigasaur),
   ("TRL_513", moshoggEnforcer),
   ("TRL_525", arenaTreasureChest),
   ("TSC_001", navalMine),
   ("TSC_938", treasureGuard),
   ("TSC_963", filletfighter),
   ("TTN_710", ancientTotem),
   ("ULD_177", octosari),
   ("ULD_184", koboldSandtrooper),
   ("ULD_190", pitCrocolisk),
   ("ULD_193", livingMonument),
   ("UNG_071", giantMastodon),
   ("UNG_084", firePlumePhoenix),
   ("UNG_806", ultrasaur),
   ("UNG_810", stegodon),
   ("VAN_CS1_042", goldshireFootman),
   ("VAN_CS1_069", fenCreeper),
   ("VAN_CS1_130", holySmite),
   ("VAN_CS2_008", moonfire),
   ("VAN_CS2_023", arcaneIntellect),
   ("VAN_CS2_025", arcaneExplosion),
   ("VAN_CS2_029", fireball),
   ("VAN_CS2_032", flamestrike_vanilla),
   ("VAN_CS2_042", fireElemental_vanilla),
   ("VAN_CS2_065", voidwalker),
   ("VAN_CS2_075", sinisterStrike),
   ("VAN_CS2_077", sprint_vanilla),
   ("VAN_CS2_092", blessingOfKings),
   ("VAN_CS2_093", consecration_vanilla),
   ("VAN_CS2_118", magmaRager),
   ("VAN_CS2_119", oasisSnapjaw),
   ("VAN_CS2_120", riverCrocolisk),
   ("VAN_CS2_121", frostwolfGrunt),
   ("VAN_CS2_124", wolfrider),
   ("VAN_CS2_125", ironfurGrizzly),
   ("VAN_CS2_127", silverbackPatriarch),
   ("VAN_CS2_131", stormwindKnight),
   ("VAN_CS2_141", ironforgeRifleman),
   ("VAN_CS2_147", gnomishInventor),
   ("VAN_CS2_150", stormpikeCommando),
   ("VAN_CS2_162", lordOfTheArena),
   ("VAN_CS2_168", murlocRaider),
   ("VAN_CS2_171", stonetuskBoar),
   ("VAN_CS2_172", bloodfenRaptor),
   ("VAN_CS2_173", bluegillWarrior),
   ("VAN_CS2_179", senjinShieldmasta),
   ("VAN_CS2_182", chillwindYeti),
   ("VAN_CS2_186", warGolem),
   ("VAN_CS2_187", bootyBayBodyguard),
   ("VAN_CS2_189", elvenArcher),
   ("VAN_CS2_200", boulderfistOgre),
   ("VAN_CS2_201", coreHound),
   ("VAN_CS2_213", recklessRocketeer),
   ("VAN_CS2_231", wisp),
   ("VAN_CS2_232", ironbarkProtector),
   ("VAN_DS1_185", arcaneShot),
   ("VAN_DS1_233", mindBlast),
   ("VAN_EX1_008", argentSquire),
   ("VAN_EX1_015", noviceEngineer),
   ("VAN_EX1_020", scarletCrusader),
   ("VAN_EX1_023", silvermoonGuardian),
   ("VAN_EX1_029", leperGnome),
   ("VAN_EX1_032", sunwalker),
   ("VAN_EX1_067", argentCommander),
   ("VAN_EX1_096", lootHoarder),
   ("VAN_EX1_277", arcaneMissiles),
   ("VAN_EX1_279", pyroblast),
   ("VAN_EX1_384", avengingWrath),
   ("VAN_EX1_396", mogushanWarden),
   ("VAN_EX1_400", whirlwind),
   ("VAN_EX1_405", shieldbearer),
   ("VAN_EX1_543", kingKrush),
   ("VAN_EX1_593", nightblade),
   ("VAN_NEW1_011", korkronElite),
   ("WON_366", worgenGreaser)]

end Hearthstone.RealCards
