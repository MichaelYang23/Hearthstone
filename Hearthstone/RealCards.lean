import Hearthstone.Basic

/-!
# 真实卡牌（自动生成）

**这个文件由 `scripts/import_cards.py generate` 生成，请不要手动修改。**

数据来自 HearthstoneJSON（游戏版本 258741），保存在 `data/hearthstone/cards.json`。
这里只收录规则引擎能**精确**表示的卡牌：卡牌的英文描述必须完整匹配脚本里的某个模板，
而且不含引擎没有实现的机制。其余卡牌和它们缺少的机制见 `data/hearthstone/COVERAGE.md`。

每张卡牌的定义名取自英文名（驼峰式）。同名但数值不同的版本（比如经典模式的旧版本）
加上扩展包后缀，比如 `flamestrike_vanilla`。卡牌的 `name` 字段是简体中文名。

与真实游戏的差别都来自引擎本身（见 `Rules.lean`），例如同时死亡的亡语、同时触发的触发器
按站位而不是按打出顺序结算，召唤的随从总是放在最右边。吸血、剧毒、潜行在引擎里只在战斗中
起作用，所以战吼、亡语或触发器会造成伤害的吸血、剧毒、潜行随从没有收录。

连击牌和抉择牌写成两半（`.combo 平时 连击` / `.choose 第一种 第二种`），每一半都按普通卡牌的模板
翻译：随从的连击效果写成战吼，「连击：获得+1/+1」写成更高的身材；抉择「变形成为……」的随从
保留原来的卡名。奥秘写成 `.secret`，它的 `name` 也是中文卡名（同名的奥秘不能同时生效）。

过载写在 `overload` 里（「过载：（2）」必须是描述的最后一句）。发现写在 `discover` 里，
必须是卡牌的最后一个效果：随从的战吼只能是发现本身，法术可以先有别的效果
（「造成2点伤害。发现一张法术牌。」）；只有发现的法术，效果写成 `.draw 0`（什么也不做）。
收录的发现只有这几种：从卡池（残局给出的 `Player.pool`）发现法术、随从、武器、
某个费用的牌或嘲讽随从；从牌库发现（抽出选中的牌）；发现牌库中的牌的复制。

召唤的衍生物在 `Tokens` 里：它的描述必须只有引擎支持的关键词，
而且数据里同名同身材的衍生物必须只有这一种（见 `scripts/import_cards.py` 的 `find_token`）。
描述里的名字和衍生物真名不一样的（豹子戏法「召唤一只4/2的猎豹」召唤的是「绅士豹」）没有收录。

`HeroPowers` 是各职业的基本英雄技能（和它们的升级版）中引擎能表示的那些；
英雄技能装备的武器在 `Weapons` 里。英雄技能的伤害不受法术伤害影响。
-/

namespace Hearthstone.RealCards

open Hearthstone

/-! ## 衍生物 -/

namespace Tokens

/-- 贝恩·血蹄 · Baine Bloodhoof（4/5）。衍生物 id：`VAN_EX1_110t`（VANILLA） -/
def baineBloodhoof_4_5 : Token :=
  { name := "贝恩·血蹄", atk := 4, hp := 5 }

/-- 贝恩·血蹄 · Baine Bloodhoof（5/5）。衍生物 id：`EX1_110t`（EXPERT1） -/
def baineBloodhoof_5_5 : Token :=
  { name := "贝恩·血蹄", atk := 5, hp := 5 }

/-- 甲虫 · Beetle（3/3，嘲讽）。衍生物 id：`RLK_654t`（RETURN_OF_THE_LICH_KING） -/
def beetle : Token :=
  { name := "甲虫", atk := 3, hp := 3, taunt := true, tribes := [.beast] }

/-- 大灰狼 · Big Bad Wolf（3/2）。衍生物 id：`KAR_005a`（KARA） -/
def bigBadWolf : Token :=
  { name := "大灰狼", atk := 3, hp := 2, tribes := [.beast] }

/-- 野猪 · Boar（1/1）。衍生物 id：`CS2_boar`（LEGACY） -/
def boar : Token :=
  { name := "野猪", atk := 1, hp := 1, tribes := [.beast] }

/-- 城堡石墙 · Castle Wall（0/5，嘲讽）。衍生物 id：`SW_076t`（STORMWIND） -/
def castleWall : Token :=
  { name := "城堡石墙", atk := 0, hp := 5, taunt := true }

/-- 损坏的傀儡 · Damaged Golem（2/1）。衍生物 id：`skele21`（EXPERT1） -/
def damagedGolem : Token :=
  { name := "损坏的傀儡", atk := 2, hp := 1, tribes := [.mech] }

/-- 防御者 · Defender（2/1）。衍生物 id：`EX1_130a`（EXPERT1） -/
def defender_2_1_draenei : Token :=
  { name := "防御者", atk := 2, hp := 1, tribes := [.draenei] }

/-- 防御者 · Defender（2/1）。衍生物 id：`VAN_EX1_130a`（VANILLA） -/
def defender_2_1_noType : Token :=
  { name := "防御者", atk := 2, hp := 1 }

/-- 迪菲亚强盗 · Defias Bandit（2/1）。衍生物 id：`EX1_131t`（EXPERT1） -/
def defiasBandit : Token :=
  { name := "迪菲亚强盗", atk := 2, hp := 1 }

/-- 恶魔生物 · Demonspawn（5/8，嘲讽）。衍生物 id：`BAR_072t`（THE_BARRENS） -/
def demonspawn : Token :=
  { name := "恶魔生物", atk := 5, hp := 8, taunt := true, tribes := [.demon] }

/-- 魔暴龙 · Devilsaur（5/5）。衍生物 id：`EX1_tk29`（EXPERT1） -/
def devilsaur : Token :=
  { name := "魔暴龙", atk := 5, hp := 5, tribes := [.beast] }

/-- 龙骑士 · Dragonrider（3/4）。衍生物 id：`BT_726t`（BLACK_TEMPLE） -/
def dragonrider : Token :=
  { name := "龙骑士", atk := 3, hp := 4 }

/-- 无面破坏者 · Faceless Destroyer（5/5）。衍生物 id：`OG_272t`（OG） -/
def facelessDestroyer : Token :=
  { name := "无面破坏者", atk := 5, hp := 5 }

/-- 邪能兽 · Felbeast（1/1）。衍生物 id：`VAC_940t`（ISLAND_VACATION） -/
def felbeast : Token :=
  { name := "邪能兽", atk := 1, hp := 1, tribes := [.demon] }

/-- 邪爆巨像 · Felcracked Colossus（7/7，嘲讽）。衍生物 id：`BT_155t`（BLACK_TEMPLE） -/
def felcrackedColossus : Token :=
  { name := "邪爆巨像", atk := 7, hp := 7, taunt := true, tribes := [.elemental] }

/-- 邪翼蝠 · Felwing（1/1）。衍生物 id：`BT_922t`（DEMON_HUNTER_INITIATE） -/
def felwing : Token :=
  { name := "邪翼蝠", atk := 1, hp := 1, tribes := [.demon] }

/-- 自由的矿工 · Free Agent（0/3，嘲讽）。衍生物 id：`TRL_363t`（TROLL） -/
def freeAgent : Token :=
  { name := "自由的矿工", atk := 0, hp := 3, taunt := true, tribes := [.draenei] }

/-- 青蛙 · Frog（0/1，嘲讽）。衍生物 id：`hexfrog`（LEGACY） -/
def frog : Token :=
  { name := "青蛙", atk := 0, hp := 1, taunt := true, tribes := [.beast] }

/-- 巨鼠 · Giant Rat（2/3）。衍生物 id：`LOOT_069t`（LOOTAPALOOZA） -/
def giantRat : Token :=
  { name := "巨鼠", atk := 2, hp := 3, tribes := [.beast] }

/-- 豺狼人 · Gnoll（2/2，嘲讽）。衍生物 id：`NEW1_040t`（EXPERT1） -/
def gnoll : Token :=
  { name := "豺狼人", atk := 2, hp := 2, taunt := true }

/-- 肉虫 · Grub（1/1）。衍生物 id：`LOOT_153t1`（LOOTAPALOOZA） -/
def grub : Token :=
  { name := "肉虫", atk := 1, hp := 1, tribes := [.beast] }

/-- 倒霉的管理员 · Hapless Handler（4/4）。衍生物 id：`SCH_340t`（SCHOLOMANCE） -/
def haplessHandler : Token :=
  { name := "倒霉的管理员", atk := 4, hp := 4 }

/-- 神圣元素 · Holy Elemental（6/6，嘲讽）。衍生物 id：`DMF_238t`（DARKMOON_FAIRE） -/
def holyElemental : Token :=
  { name := "神圣元素", atk := 6, hp := 6, taunt := true, tribes := [.elemental] }

/-- 赛场新秀 · Hotshot（5/5）。衍生物 id：`TRL_151t`（TROLL） -/
def hotshot : Token :=
  { name := "赛场新秀", atk := 5, hp := 5 }

/-- 女猎手 · Huntress（1/1）。衍生物 id：`BT_159t`（BLACK_TEMPLE） -/
def huntress : Token :=
  { name := "女猎手", atk := 1, hp := 1 }

/-- 土狼 · Hyena（2/2）。衍生物 id：`EX1_534t`（EXPERT1） -/
def hyena : Token :=
  { name := "土狼", atk := 2, hp := 2, tribes := [.beast] }

/-- 小鬼 · Imp（1/1）。衍生物 id：`CORE_GIL_191t`（CORE） -/
def imp : Token :=
  { name := "小鬼", atk := 1, hp := 1, tribes := [.demon] }

/-- 机械袋鼠宝宝 · Jo-E Bot（1/1）。衍生物 id：`BOT_445t`（BOOMSDAY） -/
def joEBot : Token :=
  { name := "机械袋鼠宝宝", atk := 1, hp := 1, tribes := [.mech, .beast] }

/-- 獒犬 · Mastiff（1/1）。衍生物 id：`OG_061t`（OG） -/
def mastiff : Token :=
  { name := "獒犬", atk := 1, hp := 1, tribes := [.beast] }

/-- 机械巨龙 · Mechanical Dragon（7/7）。衍生物 id：`BOT_066t`（BOOMSDAY） -/
def mechanicalDragon : Token :=
  { name := "机械巨龙", atk := 7, hp := 7, tribes := [.mech, .dragon] }

/-- 机械幼龙 · Mechanical Dragonling（2/1）。衍生物 id：`EX1_025t`（LEGACY） -/
def mechanicalDragonling : Token :=
  { name := "机械幼龙", atk := 2, hp := 1, tribes := [.mech, .dragon] }

/-- 微型机器人 · Microbot（1/1）。衍生物 id：`BOT_312t`（BOOMSDAY） -/
def microbot : Token :=
  { name := "微型机器人", atk := 1, hp := 1, tribes := [.mech] }

/-- 泥沼怪 · Muckling（2/1）。衍生物 id：`GIL_682t`（GILNEAS） -/
def muckling : Token :=
  { name := "泥沼怪", atk := 2, hp := 1 }

/-- 鱼人 · Murloc（1/1）。衍生物 id：`PRO_001at`（LEGACY） -/
def murloc : Token :=
  { name := "鱼人", atk := 1, hp := 1, tribes := [.murloc] }

/-- 鱼人斥候 · Murloc Scout（1/1）。衍生物 id：`CORE_EX1_506a`（CORE） -/
def murlocScout : Token :=
  { name := "鱼人斥候", atk := 1, hp := 1, tribes := [.murloc] }

/-- 蛛魔 · Nerubian（4/4）。衍生物 id：`FP1_007t`（EXPERT1） -/
def nerubian_4_4_undead : Token :=
  { name := "蛛魔", atk := 4, hp := 4, tribes := [.undead] }

/-- 软泥怪 · Ooze（1/1，嘲讽）。衍生物 id：`OG_156a`（OG） -/
def ooze : Token :=
  { name := "软泥怪", atk := 1, hp := 1, taunt := true }

/-- 猎豹 · Panther（3/2）。衍生物 id：`EX1_160t`（EXPERT1） -/
def panther : Token :=
  { name := "猎豹", atk := 3, hp := 2, tribes := [.beast] }

/-- 皮普·急智 · Pip Quickwit（3/3）。衍生物 id：`EX1_finkle`（EXPERT1） -/
def pipQuickwit : Token :=
  { name := "皮普·急智", atk := 3, hp := 3 }

/-- 迅猛龙 · Raptor（1/1）。衍生物 id：`UNG_076t1`（UNGORO） -/
def raptor_1_1 : Token :=
  { name := "迅猛龙", atk := 1, hp := 1, tribes := [.beast] }

/-- 老鼠 · Rat（1/1）。衍生物 id：`CFM_316t`（GANGS） -/
def rat : Token :=
  { name := "老鼠", atk := 1, hp := 1, tribes := [.beast] }

/-- 机械暴龙 · Robosaur（8/8）。衍生物 id：`BOT_537t`（BOOMSDAY） -/
def robosaur : Token :=
  { name := "机械暴龙", atk := 8, hp := 8, tribes := [.mech, .beast] }

/-- 暴牙破坏者 · Rumbletusk Breaker（3/2）。衍生物 id：`TRL_531t`（TROLL） -/
def rumbletuskBreaker : Token :=
  { name := "暴牙破坏者", atk := 3, hp := 2 }

/-- 树苗 · Sapling（1/1）。衍生物 id：`AT_037t`（TGT） -/
def sapling : Token :=
  { name := "树苗", atk := 1, hp := 1 }

/-- 甲虫 · Scarab（1/1）。衍生物 id：`TRL_503t`（TROLL） -/
def scarab_1_1 : Token :=
  { name := "甲虫", atk := 1, hp := 1, tribes := [.beast] }

/-- 甲虫 · Scarab（1/1，嘲讽）。衍生物 id：`LOE_009t`（LOE） -/
def scarab_1_1_taunt : Token :=
  { name := "甲虫", atk := 1, hp := 1, taunt := true, tribes := [.beast] }

/-- 海蛇 · Sea Serpent（3/4）。衍生物 id：`ULD_174t`（ULDUM） -/
def seaSerpent : Token :=
  { name := "海蛇", atk := 3, hp := 4, tribes := [.beast] }

/-- 暗影兽 · Shadowbeast（1/1）。衍生物 id：`OG_241a`（OG） -/
def shadowbeast : Token :=
  { name := "暗影兽", atk := 1, hp := 1 }

/-- 白银之手新兵 · Silver Hand Recruit（1/1）。衍生物 id：`CS2_101t`（LEGACY） -/
def silverHandRecruit_1_1_noType : Token :=
  { name := "白银之手新兵", atk := 1, hp := 1 }

/-- 骷髅 · Skeleton（1/1）。衍生物 id：`ICC_026t`（ICECROWN） -/
def skeleton_1_1_undead : Token :=
  { name := "骷髅", atk := 1, hp := 1, tribes := [.undead] }

/-- 泥浆怪 · Slime（2/2）。衍生物 id：`OG_249a`（OG） -/
def slime : Token :=
  { name := "泥浆怪", atk := 2, hp := 2 }

/-- 蛇 · Snake（1/1）。衍生物 id：`EX1_554t`（EXPERT1） -/
def snake : Token :=
  { name := "蛇", atk := 1, hp := 1, tribes := [.beast] }

/-- 鬼灵蜘蛛 · Spectral Spider（1/1）。衍生物 id：`FP1_002t`（NAXX） -/
def spectralSpider : Token :=
  { name := "鬼灵蜘蛛", atk := 1, hp := 1, tribes := [.undead, .beast] }

/-- 蜘蛛 · Spider（1/1）。衍生物 id：`OG_216a`（OG） -/
def spider : Token :=
  { name := "蜘蛛", atk := 1, hp := 1, tribes := [.beast] }

/-- 幽灵狼 · Spirit Wolf（2/3，嘲讽）。衍生物 id：`EX1_tk11`（EXPERT1） -/
def spiritWolf_2_3_taunt_beastundead : Token :=
  { name := "幽灵狼", atk := 2, hp := 3, taunt := true, tribes := [.undead, .beast] }

/-- 幽灵狼 · Spirit Wolf（2/3，嘲讽）。衍生物 id：`VAN_EX1_tk11`（VANILLA） -/
def spiritWolf_2_3_taunt_noType : Token :=
  { name := "幽灵狼", atk := 2, hp := 3, taunt := true }

/-- 侍从 · Squire（2/2）。衍生物 id：`CS2_152`（EXPERT1） -/
def squire : Token :=
  { name := "侍从", atk := 2, hp := 2 }

/-- 家仆 · Steward（1/1）。衍生物 id：`KAR_044a`（KARA） -/
def steward : Token :=
  { name := "家仆", atk := 1, hp := 1 }

/-- 蟾蜍 · Toad（2/4，嘲讽）。衍生物 id：`TRL_351t`（TROLL） -/
def toad : Token :=
  { name := "蟾蜍", atk := 2, hp := 4, taunt := true, tribes := [.beast] }

/-- 树人 · Treant（2/2）。衍生物 id：`EX1_tk9`（EXPERT1） -/
def treant_2_2 : Token :=
  { name := "树人", atk := 2, hp := 2 }

/-- 风滚草 · Tumbleweed（6/6）。衍生物 id：`WW_090t`（WILD_WEST） -/
def tumbleweed : Token :=
  { name := "风滚草", atk := 6, hp := 6 }

/-- 亡灵农夫 · Undead Peasant（2/2）。衍生物 id：`RLK_070t`（RETURN_OF_THE_LICH_KING） -/
def undeadPeasant : Token :=
  { name := "亡灵农夫", atk := 2, hp := 2, tribes := [.undead] }

/-- 保险柜 · Vault Safe（0/5，嘲讽）。衍生物 id：`DAL_088t2`（DALARAN） -/
def vaultSafe : Token :=
  { name := "保险柜", atk := 0, hp := 5, taunt := true, tribes := [.mech] }

/-- 复仇卷轴 · Vengeful Scroll（1/1）。衍生物 id：`DAL_566t`（DALARAN） -/
def vengefulScroll : Token :=
  { name := "复仇卷轴", atk := 1, hp := 1 }

/-- 紫罗兰学徒 · Violet Apprentice（1/1）。衍生物 id：`NEW1_026t`（EXPERT1） -/
def violetApprentice : Token :=
  { name := "紫罗兰学徒", atk := 1, hp := 1 }

/-- 雏龙 · Whelp（1/1）。衍生物 id：`ds1_whelptoken`（EXPERT1） -/
def whelp_1_1_dragon : Token :=
  { name := "雏龙", atk := 1, hp := 1, tribes := [.dragon] }

/-- 小精灵 · Wisp（1/1）。衍生物 id：`OG_195c`（OG） -/
def wisp : Token :=
  { name := "小精灵", atk := 1, hp := 1, tribes := [.undead] }

/-- 狼 · Wolf（3/3）。衍生物 id：`LOOT_077t`（LOOTAPALOOZA） -/
def wolf : Token :=
  { name := "狼", atk := 3, hp := 3, tribes := [.beast] }

/-- 僵尸 · Zombie（1/1，嘲讽）。衍生物 id：`TRL_131t`（TROLL） -/
def zombie : Token :=
  { name := "僵尸", atk := 1, hp := 1, taunt := true, tribes := [.undead] }

end Tokens

/-! ## 英雄技能装备的武器 -/

namespace Weapons

/-- 浸毒匕首 · Poisoned Dagger（2/2）。武器 id：`AT_132_ROGUEt`（TGT） -/
def poisonedDagger : Weapon :=
  { name := "浸毒匕首", atk := 2, durability := 2 }

/-- 邪恶短刀 · Wicked Knife（1/2）。武器 id：`CS2_082`（LEGACY） -/
def wickedKnife : Weapon :=
  { name := "邪恶短刀", atk := 1, durability := 2 }

end Weapons

/-! ## 英雄技能 -/

namespace HeroPowers

/-- 全副武装！ · Armor Up!（战士，2 费英雄技能）

获得2点护甲值。 / Gain 2 Armor.

英雄技能 id：`HERO_01bp`（LEGACY） -/
def armorUp : HeroPower :=
  { name := "全副武装！", cost := 2, effect := some (.gainArmor 2) }

/-- 铜墙铁壁！ · Tank Up!（战士，2 费英雄技能）

获得4点护甲值。 / Gain 4 Armor.

英雄技能 id：`HERO_01bp2`（LEGACY） -/
def tankUp : HeroPower :=
  { name := "铜墙铁壁！", cost := 2, effect := some (.gainArmor 4) }

/-- 匕首精通 · Dagger Mastery（潜行者，2 费英雄技能）

装备一把1/2的匕首。 / Equip a 1/2 Dagger.

英雄技能 id：`HERO_03bp`（LEGACY） -/
def daggerMastery : HeroPower :=
  { name := "匕首精通", cost := 2, equip := some Weapons.wickedKnife }

/-- 浸毒匕首 · Poisoned Daggers（潜行者，2 费英雄技能）

装备一把2/2的匕首。 / Equip a 2/2 Weapon.

英雄技能 id：`HERO_03bp2`（LEGACY） -/
def poisonedDaggers : HeroPower :=
  { name := "浸毒匕首", cost := 2, equip := some Weapons.poisonedDagger }

/-- 援军 · Reinforce（圣骑士，2 费英雄技能）

召唤一个1/1的白银之手新兵。 / Summon a 1/1 Silver Hand Recruit.

英雄技能 id：`HERO_04bp`（LEGACY） -/
def reinforce : HeroPower :=
  { name := "援军", cost := 2, effect := some (.summon 1 Tokens.silverHandRecruit_1_1_noType false) }

/-- 白银之手 · The Silver Hand（圣骑士，2 费英雄技能）

召唤两个1/1的白银之手新兵。 / Summon two 1/1 Silver Hand Recruits.

英雄技能 id：`HERO_04bp2`（LEGACY） -/
def theSilverHand : HeroPower :=
  { name := "白银之手", cost := 2, effect := some (.summon 2 Tokens.silverHandRecruit_1_1_noType false) }

/-- 稳固射击 · Steady Shot（猎人，2 费英雄技能）

对敌方英雄造成2点伤害。 / Deal 2 damage to the enemy hero.

英雄技能 id：`HERO_05bp`（LEGACY） -/
def steadyShot : HeroPower :=
  { name := "稳固射击", cost := 2, effect := some (.all .enemyHeroOnly [.damage 2]) }

/-- 弩炮射击 · Ballista Shot（猎人，2 费英雄技能）

对敌方英雄造成3点伤害。 / Deal 3 damage to the enemy hero.

英雄技能 id：`HERO_05bp2`（LEGACY） -/
def ballistaShot : HeroPower :=
  { name := "弩炮射击", cost := 2, effect := some (.all .enemyHeroOnly [.damage 3]) }

/-- 变形 · Shapeshift（德鲁伊，2 费英雄技能）

本回合+1攻击力。+1护甲值。 / +1 Attack this turn. +1 Armor.

英雄技能 id：`HERO_06bp`（LEGACY） -/
def shapeshift : HeroPower :=
  { name := "变形", cost := 2, effect := some (.both (.all .myHeroOnly [.tempAtk 1]) (.gainArmor 1)) }

/-- 恐怖变形 · Dire Shapeshift（德鲁伊，2 费英雄技能）

本回合+2攻击力。+2护甲值。 / +2 Attack this turn. +2 Armor.

英雄技能 id：`HERO_06bp2`（LEGACY） -/
def direShapeshift : HeroPower :=
  { name := "恐怖变形", cost := 2, effect := some (.both (.all .myHeroOnly [.tempAtk 2]) (.gainArmor 2)) }

/-- 生命分流 · Life Tap（术士，2 费英雄技能）

抽一张牌并受到2点伤害。 / Draw a card and take 2 damage.

英雄技能 id：`HERO_07bp`（LEGACY） -/
def lifeTap : HeroPower :=
  { name := "生命分流", cost := 2, effect := some (.both (.draw 1) (.all .myHeroOnly [.damage 2])) }

/-- 灵魂分流 · Soul Tap（术士，2 费英雄技能）

抽一张牌。 / Draw a card.

英雄技能 id：`HERO_07bp2`（LEGACY） -/
def soulTap : HeroPower :=
  { name := "灵魂分流", cost := 2, effect := some (.draw 1) }

/-- 火焰冲击 · Fireblast（法师，2 费英雄技能）

造成1点伤害。 / Deal 1 damage.

英雄技能 id：`HERO_08bp`（LEGACY） -/
def fireblast : HeroPower :=
  { name := "火焰冲击", cost := 2, effect := some (.target .character [.damage 1]) }

/-- 二级火焰冲击 · Fireblast Rank 2（法师，2 费英雄技能）

造成2点伤害。 / Deal 2 damage.

英雄技能 id：`HERO_08bp2`（LEGACY） -/
def fireblastRank2 : HeroPower :=
  { name := "二级火焰冲击", cost := 2, effect := some (.target .character [.damage 2]) }

/-- 次级治疗术 · Lesser Heal（牧师，2 费英雄技能）

恢复2点生命值。 / Restore 2 Health.

英雄技能 id：`HERO_09bp`（LEGACY） -/
def lesserHeal : HeroPower :=
  { name := "次级治疗术", cost := 2, effect := some (.target .character [.heal 2]) }

/-- 治疗术 · Heal（牧师，2 费英雄技能）

恢复4点生命值。 / Restore 4 Health.

英雄技能 id：`HERO_09bp2`（LEGACY） -/
def heal : HeroPower :=
  { name := "治疗术", cost := 2, effect := some (.target .character [.heal 4]) }

/-- 恶魔之爪 · Demon Claws（恶魔猎手，1 费英雄技能）

在本回合中+1攻击力。 / +1 Attack this turn.

英雄技能 id：`HERO_10bp`（LEGACY） -/
def demonClaws : HeroPower :=
  { name := "恶魔之爪", cost := 1, effect := some (.all .myHeroOnly [.tempAtk 1]) }

/-- 恶魔之咬 · Demon's Bite（恶魔猎手，1 费英雄技能）

在本回合中+2攻击力。 / +2 Attack this turn.

英雄技能 id：`HERO_10bp2`（LEGACY） -/
def demonsBite : HeroPower :=
  { name := "恶魔之咬", cost := 1, effect := some (.all .myHeroOnly [.tempAtk 2]) }

end HeroPowers

/-! ## 卡牌 -/

/-- 憎恶 · Abomination（中立，5 费随从，4/4）

嘲讽，亡语：对所有角色造成2点伤害。 / Taunt. Deathrattle: Deal 2 damage to ALL characters.

卡牌 id：`EX1_097`（EXPERT1） -/
def abomination : Card :=
  { name := "憎恶", cost := 5,
    kind := .minion { atk := 4, hp := 4, taunt := true, tribes := [.undead], deathrattle := some (.all .everyone [.damage 2]) } }

/-- 憎恶 · Abomination（中立，5 费随从，4/4）

嘲讽，亡语：对所有角色造成2点伤害。 / Taunt. Deathrattle: Deal 2 damage to ALL characters.

卡牌 id：`VAN_EX1_097`（VANILLA） -/
def abomination_vanilla : Card :=
  { name := "憎恶", cost := 5,
    kind := .minion { atk := 4, hp := 4, taunt := true, deathrattle := some (.all .everyone [.damage 2]) } }

/-- 叫嚣的中士 · Abusive Sergeant（中立，1 费随从，1/1）

战吼：在本回合中，使一个随从获得+2攻击力。 / Battlecry: Give a minion +2 Attack this turn.

卡牌 id：`CORE_CS2_188`（CORE）、`CS2_188`（EXPERT1） -/
def abusiveSergeant : Card :=
  { name := "叫嚣的中士", cost := 1,
    kind := .minion { atk := 1, hp := 1, battlecry := some (.target .minion [.tempAtk 2]) } }

/-- 叫嚣的中士 · Abusive Sergeant（中立，1 费随从，2/1）

战吼：在本回合中，使一个随从获得+2攻击力。 / Battlecry: Give a minion +2 Attack this turn.

卡牌 id：`VAN_CS2_188`（VANILLA） -/
def abusiveSergeant_vanilla : Card :=
  { name := "叫嚣的中士", cost := 1,
    kind := .minion { atk := 2, hp := 1, battlecry := some (.target .minion [.tempAtk 2]) } }

/-- 阿彻鲁斯老兵 · Acherus Veteran（中立，1 费随从，2/1）

战吼：使一个友方随从获得+1攻击力。 / Battlecry: Give a friendly minion +1 Attack.

卡牌 id：`ICC_092`（ICECROWN）、`CORE_ICC_092`（CORE_HIDDEN） -/
def acherusVeteran : Card :=
  { name := "阿彻鲁斯老兵", cost := 1,
    kind := .minion { atk := 2, hp := 1, tribes := [.undead], battlecry := some (.target .friendlyMinion [.buff 1 0]) } }

/-- 酷虐侍僧 · Acolyte of Agony（牧师，3 费随从，3/3）

吸血 / Lifesteal

卡牌 id：`ICC_212`（ICECROWN）、`CORE_ICC_212`（CORE_HIDDEN） -/
def acolyteOfAgony : Card :=
  { name := "酷虐侍僧", cost := 3,
    kind := .minion { atk := 3, hp := 3, lifesteal := true, tribes := [.undead] } }

/-- 苦痛侍僧 · Acolyte of Pain（中立，3 费随从，1/4）

每当本随从受到伤害，抽一张牌。 / Whenever this minion takes damage, draw a card.

卡牌 id：`CORE_EX1_007`（CORE）、`EX1_007`（EXPERT1）、`WON_357`（WONDERS） -/
def acolyteOfPain : Card :=
  { name := "苦痛侍僧", cost := 3,
    kind := .minion { atk := 1, hp := 4, trigger := some { event := .selfDamaged, reaction := .draw 1 } } }

/-- 苦痛侍僧 · Acolyte of Pain（中立，3 费随从，1/3）

每当本随从受到伤害，抽一张牌。 / Whenever this minion takes damage, draw a card.

卡牌 id：`VAN_EX1_007`（VANILLA） -/
def acolyteOfPain_vanilla : Card :=
  { name := "苦痛侍僧", cost := 3,
    kind := .minion { atk := 1, hp := 3, trigger := some { event := .selfDamaged, reaction := .draw 1 } } }

/-- 针灸 · Acupuncture（牧师，1 费法术）

对双方英雄造成4点伤害。 / Deal 4 damage to both heroes.

卡牌 id：`VAC_419`（ISLAND_VACATION） -/
def acupuncture : Card :=
  { name := "针灸", cost := 1,
    kind := .spell (.all .heroes [.damage 4]) }

/-- 空气元素 · Air Elemental（萨满祭司，1 费随从，3/1）

扰魔 / Elusive

卡牌 id：`UNG_019`（UNGORO）、`Core_UNG_019`（CORE_HIDDEN） -/
def airElemental : Card :=
  { name := "空气元素", cost := 1,
    kind := .minion { atk := 3, hp := 1, elusive := true, tribes := [.elemental] } }

/-- 风领主奥拉基尔 · Al'Akir the Windlord（萨满祭司，8 费随从，3/6）

冲锋，圣盾，嘲讽，风怒 / Charge, Divine Shield, Taunt, Windfury

卡牌 id：`NEW1_010`（EXPERT1）、`CORE_NEW1_010`（CORE_HIDDEN） -/
def alakirTheWindlord : Card :=
  { name := "风领主奥拉基尔", cost := 8,
    kind := .minion { atk := 3, hp := 6, taunt := true, charge := true, divineShield := true, windfury := true, tribes := [.elemental] } }

/-- 风领主奥拉基尔 · Al'Akir the Windlord（萨满祭司，8 费随从，3/5）

冲锋，圣盾，嘲讽，风怒 / Charge, Divine Shield, Taunt, Windfury

卡牌 id：`VAN_NEW1_010`（VANILLA） -/
def alakirTheWindlord_vanilla : Card :=
  { name := "风领主奥拉基尔", cost := 8,
    kind := .minion { atk := 3, hp := 5, taunt := true, charge := true, divineShield := true, windfury := true } }

/-- 奥达奇战刃 · Aldrachi Warblades（恶魔猎手，3 费武器，2/2）

吸血 / Lifesteal

卡牌 id：`CORE_BT_921`（CORE）、`BT_921`（LEGACY） -/
def aldrachiWarblades : Card :=
  { name := "奥达奇战刃", cost := 3,
    kind := .weapon { atk := 2, durability := 2, lifesteal := true } }

/-- 全地形虚空猎犬 · All Terrain Voidhound（恶魔猎手，7 费随从，5/8）

每当本随从攻击时，使你的英雄在本回合中获得+5攻击力。 / Whenever this attacks, give your hero +5 Attack this turn.

卡牌 id：`VAC_930`（ISLAND_VACATION） -/
def allTerrainVoidhound : Card :=
  { name := "全地形虚空猎犬", cost := 7,
    kind := .minion { atk := 5, hp := 8, tribes := [.demon], trigger := some { event := .attacks, reaction := .hero true [.tempAtk 5] } } }

/-- 阿曼尼战熊 · Amani War Bear（中立，7 费随从，5/7）

突袭 嘲讽 / Rush Taunt

卡牌 id：`TRL_550`（TROLL） -/
def amaniWarBear : Card :=
  { name := "阿曼尼战熊", cost := 7,
    kind := .minion { atk := 5, hp := 7, taunt := true, rush := true, tribes := [.beast] } }

/-- 琥珀看守者 · Amber Watcher（圣骑士，5 费随从，4/6）

战吼： 恢复8点生命值。 / Battlecry: Restore 8 Health.

卡牌 id：`DRG_226`（DRAGONS）、`CORE_DRG_226`（CORE_HIDDEN） -/
def amberWatcher : Card :=
  { name := "琥珀看守者", cost := 5,
    kind := .minion { atk := 4, hp := 6, tribes := [.dragon], battlecry := some (.target .character [.heal 8]) } }

/-- 浆岩暴怒者 · Am'gam Rager（中立，3 费随从，1/5）

卡牌 id：`OG_248`（OG） -/
def amgamRager : Card :=
  { name := "浆岩暴怒者", cost := 3,
    kind := .minion { atk := 1, hp := 5, tribes := [.undead] } }

/-- 两栖药剂 · Amphibious Elixir（萨满祭司，2 费法术）

恢复5点生命值。发现一张法术牌。 / Restore 5 Health. Discover a spell.

卡牌 id：`WW_080`（WILD_WEST） -/
def amphibiousElixir : Card :=
  { name := "两栖药剂", cost := 2,
    kind := .spell (.target .character [.heal 5]),
    discover := some { source := .pool, filter := .spell } }

/-- 强音雷象 · Amplified Elekk（中立，10 费随从，6/12）

嘲讽。亡语：对所有敌方随从造成3点伤害。 / Taunt Deathrattle: Deal 3 damage to all enemy minions.

卡牌 id：`ETC_086`（BATTLE_OF_THE_BANDS） -/
def amplifiedElekk : Card :=
  { name := "强音雷象", cost := 10,
    kind := .minion { atk := 6, hp := 12, taunt := true, tribes := [.beast], deathrattle := some (.all .enemyMinionsOnly [.damage 3]) } }

/-- 先祖守护者 · Ancestral Guardian（圣骑士，4 费随从，4/2）

吸血，复生 / Lifesteal Reborn

卡牌 id：`ULD_207`（ULDUM） -/
def ancestralGuardian : Card :=
  { name := "先祖守护者", cost := 4,
    kind := .minion { atk := 4, hp := 2, lifesteal := true, reborn := true, tribes := [.undead] } }

/-- 先祖知识 · Ancestral Knowledge（萨满祭司，2 费法术）

抽两张牌。过载：（1） / Draw 2 cards. Overload: (1)

卡牌 id：`AT_053`（TGT）、`CORE_AT_053`（CORE_HIDDEN） -/
def ancestralKnowledge : Card :=
  { name := "先祖知识", cost := 2,
    kind := .spell (.draw 2),
    overload := 1 }

/-- 远古之树 · Ancient of Blossoms（中立，6 费随从，3/8）

嘲讽 / Taunt

卡牌 id：`CFM_854`（GANGS） -/
def ancientOfBlossoms : Card :=
  { name := "远古之树", cost := 6,
    kind := .minion { atk := 3, hp := 8, taunt := true } }

/-- 知识古树 · Ancient of Lore（德鲁伊，7 费随从，7/7）

抉择：抽两张牌；或者恢复7点生命值。 / Choose One - Draw 2 cards; or Restore 7 Health.

卡牌 id：`NEW1_008`（EXPERT1）、`CORE_NEW1_008`（CORE_HIDDEN） -/
def ancientOfLore : Card :=
  { name := "知识古树", cost := 7,
    kind := .choose (.minion { atk := 7, hp := 7, battlecry := some (.draw 2) }) (.minion { atk := 7, hp := 7, battlecry := some (.target .character [.heal 7]) }) }

/-- 知识古树 · Ancient of Lore（德鲁伊，7 费随从，5/5）

抉择：抽两张牌；或者恢复5点生命值。 / Choose One - Draw 2 cards; or Restore 5 Health.

卡牌 id：`VAN_NEW1_008`（VANILLA） -/
def ancientOfLore_vanilla : Card :=
  { name := "知识古树", cost := 7,
    kind := .choose (.minion { atk := 5, hp := 5, battlecry := some (.draw 2) }) (.minion { atk := 5, hp := 5, battlecry := some (.target .character [.heal 5]) }) }

/-- 战争古树 · Ancient of War（德鲁伊，7 费随从，5/5）

抉择： +5攻击力；或者+5生命值并具有嘲讽。 / Choose One - +5 Attack; or +5 Health and Taunt.

卡牌 id：`EX1_178`（EXPERT1）、`VAN_EX1_178`（VANILLA）、`CORE_EX1_178`（CORE_HIDDEN） -/
def ancientOfWar : Card :=
  { name := "战争古树", cost := 7,
    kind := .choose (.minion { atk := 10, hp := 5 }) (.minion { atk := 5, hp := 10, taunt := true }) }

/-- 远古图腾 · Ancient Totem（中立，0 费随从，0/3）

卡牌 id：`TTN_710`（TITANS） -/
def ancientTotem : Card :=
  { name := "远古图腾", cost := 0,
    kind := .minion { atk := 0, hp := 3, tribes := [.totem] } }

/-- 吵吵机器人 · Annoy-o-Tron（中立，2 费随从，1/2）

嘲讽 圣盾 / Taunt Divine Shield

卡牌 id：`CORE_GVG_085`（CORE）、`GVG_085`（GVG） -/
def annoyOTron : Card :=
  { name := "吵吵机器人", cost := 2,
    kind := .minion { atk := 1, hp := 2, taunt := true, divineShield := true, tribes := [.mech] } }

/-- 电镀机械熊仔 · Anodized Robo Cub（德鲁伊，2 费随从，2/2）

嘲讽，抉择： +1攻击力；或者+1生命值。 / Taunt. Choose One - +1 Attack; or +1 Health.

卡牌 id：`GVG_030`（GVG） -/
def anodizedRoboCub : Card :=
  { name := "电镀机械熊仔", cost := 2,
    kind := .choose (.minion { atk := 3, hp := 2, taunt := true, tribes := [.mech, .beast] }) (.minion { atk := 2, hp := 3, taunt := true, tribes := [.mech, .beast] }) }

/-- 阿诺玛鲁斯 · Anomalus（法师，8 费随从，8/6）

亡语：对所有随从造成8点伤害。 / Deathrattle: Deal 8 damage to all minions.

卡牌 id：`OG_120`（OG） -/
def anomalus : Card :=
  { name := "阿诺玛鲁斯", cost := 8,
    kind := .minion { atk := 8, hp := 6, tribes := [.elemental], deathrattle := some (.all .allMinions [.damage 8]) } }

/-- 老式治疗机器人 · Antique Healbot（中立，5 费随从，3/3）

战吼：为你的英雄恢复8点生命值。 / Battlecry: Restore 8 Health to your hero.

卡牌 id：`GVG_069`（GVG） -/
def antiqueHealbot : Card :=
  { name := "老式治疗机器人", cost := 5,
    kind := .minion { atk := 3, hp := 3, tribes := [.mech], battlecry := some (.all .myHeroOnly [.heal 8]) } }

/-- 奥术吞噬者 · Arcane Devourer（中立，8 费随从，4/8）

每当你施放一个法术，便获得+2/+2。 / Whenever you cast a spell, gain +2/+2.

卡牌 id：`EX1_187`（LEGACY）、`CORE_EX1_187`（CORE_HIDDEN） -/
def arcaneDevourer : Card :=
  { name := "奥术吞噬者", cost := 8,
    kind := .minion { atk := 4, hp := 8, tribes := [.elemental], trigger := some { event := .castSpell, reaction := .gain 2 2 } } }

/-- 魔爆术 · Arcane Explosion（法师，2 费法术）

对所有敌方随从造成1点伤害。 / Deal 1 damage to all enemy minions.

卡牌 id：`CS2_025`（LEGACY）、`VAN_CS2_025`（VANILLA） -/
def arcaneExplosion : Card :=
  { name := "魔爆术", cost := 2,
    kind := .spell (.all .enemyMinionsOnly [.damage 1]) }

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

/-- 施法者克星X-21 · Arcane Nullifier X-21（中立，4 费随从，2/5）

嘲讽。扰魔 / Taunt Elusive

卡牌 id：`GVG_091`（GVG） -/
def arcaneNullifierX21 : Card :=
  { name := "施法者克星X-21", cost := 4,
    kind := .minion { atk := 2, hp := 5, taunt := true, elusive := true, tribes := [.mech] } }

/-- 奥术仆从 · Arcane Servant（中立，2 费随从，2/3）

卡牌 id：`DAL_092`（DALARAN） -/
def arcaneServant : Card :=
  { name := "奥术仆从", cost := 2,
    kind := .minion { atk := 2, hp := 3, tribes := [.elemental] } }

/-- 奥术射击 · Arcane Shot（猎人，1 费法术）

造成2点伤害。 / Deal 2 damage.

卡牌 id：`CORE_DS1_185`（CORE）、`DS1_185`（LEGACY）、`VAN_DS1_185`（VANILLA） -/
def arcaneShot : Card :=
  { name := "奥术射击", cost := 1,
    kind := .spell (.target .character [.damage 2]) }

/-- 奥金斧 · Arcanite Reaper（战士，5 费武器，5/2）

卡牌 id：`CS2_112`（LEGACY）、`VAN_CS2_112`（VANILLA） -/
def arcaniteReaper : Card :=
  { name := "奥金斧", cost := 5,
    kind := .weapon { atk := 5, durability := 2 } }

/-- 大法师 · Archmage（中立，6 费随从，4/7）

法术伤害+1 / Spell Damage +1

卡牌 id：`CS2_155`（LEGACY）、`VAN_CS2_155`（VANILLA） -/
def archmage : Card :=
  { name := "大法师", cost := 6,
    kind := .minion { atk := 4, hp := 7, spellDamage := 1 } }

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

/-- 铸甲师 · Armorsmith（战士，2 费随从，1/4）

每当一个友方随从受到伤害，便获得1点护甲值。 / Whenever a friendly minion takes damage, gain 1 Armor.

卡牌 id：`EX1_402`（EXPERT1）、`VAN_EX1_402`（VANILLA）、`CORE_EX1_402`（CORE_HIDDEN） -/
def armorsmith : Card :=
  { name := "铸甲师", cost := 2,
    kind := .minion { atk := 1, hp := 4, trigger := some { event := .friendlyDamaged, reaction := .gainArmor 1 } } }

/-- 灰舌将领 · Ashtongue Battlelord（恶魔猎手，4 费随从，3/5）

嘲讽，吸血 / Taunt Lifesteal

卡牌 id：`BT_423`（BLACK_TEMPLE）、`CORE_BT_423`（CORE_HIDDEN） -/
def ashtongueBattlelord : Card :=
  { name := "灰舌将领", cost := 4,
    kind := .minion { atk := 3, hp := 5, taunt := true, lifesteal := true, tribes := [.draenei] } }

/-- 刺杀 · Assassinate（潜行者，4 费法术）

消灭一个敌方随从。 / Destroy an enemy minion.

卡牌 id：`CORE_CS2_076`（CORE）、`CS2_076`（LEGACY） -/
def assassinate : Card :=
  { name := "刺杀", cost := 4,
    kind := .spell (.target .enemyMinion [.destroy]) }

/-- 刺杀 · Assassinate（潜行者，5 费法术）

消灭一个敌方随从。 / Destroy an enemy minion.

卡牌 id：`VAN_CS2_076`（VANILLA） -/
def assassinate_vanilla : Card :=
  { name := "刺杀", cost := 5,
    kind := .spell (.target .enemyMinion [.destroy]) }

/-- 刺客之刃 · Assassin's Blade（潜行者，4 费武器，2/5）

卡牌 id：`CS2_080`（LEGACY）、`CORE_CS2_080`（CORE_HIDDEN） -/
def assassinsBlade : Card :=
  { name := "刺客之刃", cost := 4,
    kind := .weapon { atk := 2, durability := 5 } }

/-- 刺客之刃 · Assassin's Blade（潜行者，5 费武器，3/4）

卡牌 id：`VAN_CS2_080`（VANILLA） -/
def assassinsBlade_vanilla : Card :=
  { name := "刺客之刃", cost := 5,
    kind := .weapon { atk := 3, durability := 4 } }

/-- 噬渊律师 · Attorney-at-Maw（德鲁伊，2 费随从，1/3）

抉择：沉默一个随从；或者使一个随从在本回合中获得免疫。 / Choose One - Silence a minion; or Give a minion Immune this turn.

卡牌 id：`MAW_025`（REVENDRETH）、`CORE_MAW_025`（CORE_HIDDEN） -/
def attorneyAtMaw : Card :=
  { name := "噬渊律师", cost := 2,
    kind := .choose (.minion { atk := 1, hp := 3, battlecry := some (.target .minion [.silence]) }) (.minion { atk := 1, hp := 3, battlecry := some (.target .minion [.immune]) }) }

/-- 毁灭化身 · Avatar of Destruction（萨满祭司，9 费随从，9/9）

嘲讽。亡语：对所有敌方随从造成9点伤害。 / Taunt Deathrattle: Deal 9 damage to all enemy minions.

卡牌 id：`FIR_778`（EMERALD_DREAM） -/
def avatarOfDestruction : Card :=
  { name := "毁灭化身", cost := 9,
    kind := .minion { atk := 9, hp := 9, taunt := true, tribes := [.elemental], deathrattle := some (.all .enemyMinionsOnly [.damage 9]) } }

/-- 复仇之怒 · Avenging Wrath（圣骑士，6 费法术）

造成8点伤害，随机分配到所有敌人身上。 / Deal 8 damage randomly split among all enemies.

卡牌 id：`EX1_384`（EXPERT1）、`VAN_EX1_384`（VANILLA） -/
def avengingWrath : Card :=
  { name := "复仇之怒", cost := 6,
    kind := .randomSpell (.missiles 8) }

/-- 掷斧者 · Axe Flinger（战士，4 费随从，2/6）

每当本随从受到伤害，对敌方英雄造成2点伤害。 / Whenever this minion takes damage, deal 2 damage to the enemy hero.

卡牌 id：`BRM_016`（BRM）、`WON_338`（WONDERS） -/
def axeFlinger : Card :=
  { name := "掷斧者", cost := 4,
    kind := .minion { atk := 2, hp := 6, trigger := some { event := .selfDamaged, reaction := .hero false [.damage 2] } } }

/-- 碧蓝幼龙 · Azure Drake（中立，5 费随从，4/5）

法术伤害+1，战吼：抽一张牌。 / Spell Damage +1 Battlecry: Draw a card.

卡牌 id：`EX1_284`（EXPERT1）、`CORE_EX1_284`（CORE_HIDDEN） -/
def azureDrake : Card :=
  { name := "碧蓝幼龙", cost := 5,
    kind := .minion { atk := 4, hp := 5, spellDamage := 1, tribes := [.dragon], battlecry := some (.draw 1) } }

/-- 碧蓝幼龙 · Azure Drake（中立，5 费随从，4/4）

法术伤害+1，战吼：抽一张牌。 / Spell Damage +1 Battlecry: Draw a card.

卡牌 id：`VAN_EX1_284`（VANILLA） -/
def azureDrake_vanilla : Card :=
  { name := "碧蓝幼龙", cost := 5,
    kind := .minion { atk := 4, hp := 4, spellDamage := 1, tribes := [.dragon], battlecry := some (.draw 1) } }

/-- 赛车回火 · Backfire（术士，3 费法术）

抽三张牌。对你的英雄造成3点伤害。 / Draw 3 cards. Deal 3 damage to your hero.

卡牌 id：`YOP_033`（DARKMOON_FAIRE） -/
def backfire : Card :=
  { name := "赛车回火", cost := 3,
    kind := .spell (.both (.draw 3) (.all .myHeroOnly [.damage 3])) }

/-- 后院保镖 · Backroom Bouncer（中立，4 费随从，4/4）

每当一个友方随从死亡，便获得+1攻击力。 / Whenever a friendly minion dies, gain +1 Attack.

卡牌 id：`CFM_658`（GANGS） -/
def backroomBouncer : Card :=
  { name := "后院保镖", cost := 4,
    kind := .minion { atk := 4, hp := 4, trigger := some { event := .friendlyDies, reaction := .gain 1 0 } } }

/-- 背刺 · Backstab（潜行者，0 费法术）

对一个未受伤的随从造成2点伤害。 / Deal 2 damage to an undamaged minion.

卡牌 id：`CORE_CS2_072`（CORE）、`CS2_072`（LEGACY）、`VAN_CS2_072`（VANILLA） -/
def backstab : Card :=
  { name := "背刺", cost := 0,
    kind := .spell (.target (.such .minion (.undamaged)) [.damage 2]) }

/-- 后街男巫 · Backstreet Leper（中立，3 费随从，3/1）

亡语：对敌方英雄造成2点伤害。 / Deathrattle: Deal 2 damage to the enemy hero.

卡牌 id：`CFM_646`（GANGS） -/
def backstreetLeper : Card :=
  { name := "后街男巫", cost := 3,
    kind := .minion { atk := 3, hp := 1, deathrattle := some (.all .enemyHeroOnly [.damage 2]) } }

/-- 树皮术 · Barkskin（德鲁伊，1 费法术）

使一个随从获得+3生命值。获得3点护甲值。 / Give a minion +3 Health. Gain 3 Armor.

卡牌 id：`LOOT_047`（LOOTAPALOOZA） -/
def barkskin : Card :=
  { name := "树皮术", cost := 1,
    kind := .spell (.both (.target .minion [.buff 0 3]) (.gainArmor 3)) }

/-- 怒袭 · Bash（战士，2 费法术）

造成3点伤害。获得3点护甲值。 / Deal 3 damage. Gain 3 Armor.

卡牌 id：`CORE_AT_064`（CORE）、`AT_064`（TGT） -/
def bash : Card :=
  { name := "怒袭", cost := 2,
    kind := .spell (.both (.target .character [.damage 3]) (.gainArmor 3)) }

/-- 战斗邪犬 · Battlefiend（恶魔猎手，1 费随从，1/2）

在你的英雄攻击后，获得+1攻击力。 / After your hero attacks, gain +1 Attack.

卡牌 id：`CORE_BT_351`（CORE）、`BT_351`（DEMON_HUNTER_INITIATE） -/
def battlefiend : Card :=
  { name := "战斗邪犬", cost := 1,
    kind := .minion { atk := 1, hp := 2, tribes := [.demon], trigger := some { event := .heroAttacks, reaction := .gain 1 0 } } }

/-- 历战先锋 · Battleworn Vanguard（恶魔猎手，2 费随从，2/2）

在你的英雄攻击后，召唤两只1/1的邪翼蝠。 / After your hero attacks, summon two 1/1 Felwings.

卡牌 id：`AV_118`（ALTERAC_VALLEY） -/
def battlewornVanguard : Card :=
  { name := "历战先锋", cost := 2,
    kind := .minion { atk := 2, hp := 2, trigger := some { event := .heroAttacks, reaction := .summon 2 Tokens.felwing } } }

/-- 瓶装闪电 · Beakered Lightning（萨满祭司，0 费法术）

对所有随从造成1点伤害。过载：（2） / Deal 1 damage to all minions. Overload: (2)

卡牌 id：`BOT_246`（BOOMSDAY） -/
def beakeredLightning : Card :=
  { name := "瓶装闪电", cost := 0,
    kind := .spell (.all .allMinions [.damage 1]),
    overload := 2 }

/-- 欢快的同伴 · Beaming Sidekick（中立，1 费随从，1/2）

战吼：使一个友方随从获得+2生命值。 / Battlecry: Give a friendly minion +2 Health.

卡牌 id：`CORE_ULD_191`（CORE）、`ULD_191`（ULDUM） -/
def beamingSidekick : Card :=
  { name := "欢快的同伴", cost := 1,
    kind := .minion { atk := 1, hp := 2, battlecry := some (.target .friendlyMinion [.buff 0 2]) } }

/-- 熊鲨 · Bearshark（猎人，3 费随从，4/3）

扰魔 / Elusive

卡牌 id：`ICC_419`（ICECROWN）、`CORE_ICC_419`（CORE_HIDDEN） -/
def bearshark : Card :=
  { name := "熊鲨", cost := 3,
    kind := .minion { atk := 4, hp := 3, elusive := true, tribes := [.undead, .beast] } }

/-- 甲虫通灵术 · Beetlemancy（德鲁伊，5 费法术）

抉择：获得12点护甲值；或者召唤两只3/3并具有嘲讽的甲虫。 / Choose One - Gain 12 Armor; or Summon two 3/3 Beetles with Taunt.

卡牌 id：`RLK_654`（RETURN_OF_THE_LICH_KING） -/
def beetlemancy : Card :=
  { name := "甲虫通灵术", cost := 5,
    kind := .choose (.spell (.gainArmor 12)) (.spell (.summon 2 Tokens.beetle false)) }

/-- 和蔼的灯神 · Benevolent Djinn（圣骑士，3 费随从，2/4）

在你的回合结束时，为你的英雄恢复3点生命值。 / At the end of your turn, restore 3 Health to your hero.

卡牌 id：`LOOT_398`（LOOTAPALOOZA） -/
def benevolentDjinn : Card :=
  { name := "和蔼的灯神", cost := 3,
    kind := .minion { atk := 2, hp := 4, tribes := [.elemental], trigger := some { event := .endOfTurn, reaction := .hero true [.heal 3] } } }

/-- 王牌猎人 · Big Game Hunter（中立，3 费随从，4/2）

战吼： 消灭一个攻击力大于或等于7的随从。 / Battlecry: Destroy a minion with 7 or more Attack.

卡牌 id：`VAN_EX1_005`（VANILLA） -/
def bigGameHunter : Card :=
  { name := "王牌猎人", cost := 3,
    kind := .minion { atk := 4, hp := 2, battlecry := some (.target (.such .minion (.atkAtLeast 7)) [.destroy]) } }

/-- 雏龙巨婴 · Big Ol' Whelp（中立，5 费随从，5/5）

战吼：抽一张牌。 / Battlecry: Draw a card.

卡牌 id：`DRG_054`（DRAGONS） -/
def bigOlWhelp : Card :=
  { name := "雏龙巨婴", cost := 5,
    kind := .minion { atk := 5, hp := 5, tribes := [.dragon], battlecry := some (.draw 1) } }

/-- 怒鳍猎潮者 · Bilefin Tidehunter（中立，2 费随从，2/1）

战吼：召唤一个1/1并具有嘲讽的软泥怪。 / Battlecry: Summon a 1/1 Ooze with Taunt.

卡牌 id：`OG_156`（OG） -/
def bilefinTidehunter : Card :=
  { name := "怒鳍猎潮者", cost := 2,
    kind := .minion { atk := 2, hp := 1, tribes := [.murloc], battlecry := some (.summon 1 Tokens.ooze false) } }

/-- 撕咬 · Bite（德鲁伊，4 费法术）

使你的英雄获得4点护甲值，并在本回合中获得+4攻击力。 / Give your hero +4 Attack this turn. Gain 4 Armor.

卡牌 id：`EX1_570`（EXPERT1）、`VAN_EX1_570`（VANILLA） -/
def bite : Card :=
  { name := "撕咬", cost := 4,
    kind := .spell (.both (.all .myHeroOnly [.tempAtk 4]) (.gainArmor 4)) }

/-- 苦潮多头蛇 · Bittertide Hydra（中立，5 费随从，8/8）

每当本随从受到伤害，对你的英雄造成3点伤害。 / Whenever this minion takes damage, deal 3 damage to your hero.

卡牌 id：`UNG_087`（UNGORO） -/
def bittertideHydra : Card :=
  { name := "苦潮多头蛇", cost := 5,
    kind := .minion { atk := 8, hp := 8, tribes := [.beast], trigger := some { event := .selfDamaged, reaction := .hero true [.damage 3] } } }

/-- 执刃教徒 · Bladed Cultist（潜行者，1 费随从，1/2）

连击：获得+1/+1。 / Combo: Gain +1/+1.

卡牌 id：`OG_070`（OG）、`CORE_OG_070`（CORE_HIDDEN） -/
def bladedCultist : Card :=
  { name := "执刃教徒", cost := 1,
    kind := .combo (.minion { atk := 1, hp := 2 }) (.minion { atk := 2, hp := 3 }) }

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
    kind := .spell (.target .minion [.buff 4 4]) }

/-- 力量祝福 · Blessing of Might（圣骑士，1 费法术）

使一个随从获得+3攻击力。 / Give a minion +3 Attack.

卡牌 id：`CS2_087`（LEGACY）、`VAN_CS2_087`（VANILLA） -/
def blessingOfMight : Card :=
  { name := "力量祝福", cost := 1,
    kind := .spell (.target .minion [.buff 3 0]) }

/-- 暴风雪 · Blizzard（法师，6 费法术）

对所有敌方随从造成2点伤害，并使其冻结。 / Deal 2 damage to all enemy minions and Freeze them.

卡牌 id：`CORE_CS2_028`（CORE）、`CS2_028`（EXPERT1）、`VAN_CS2_028`（VANILLA） -/
def blizzard : Card :=
  { name := "暴风雪", cost := 6,
    kind := .spell (.all .enemyMinionsOnly [.damage 2, .freeze]) }

/-- 饱腹巨蟒 · Bloated Python（猎人，3 费随从，1/2）

亡语：召唤一个4/4的倒霉的管理员。 / Deathrattle: Summon a 4/4 Hapless Handler.

卡牌 id：`SCH_340`（SCHOLOMANCE） -/
def bloatedPython : Card :=
  { name := "饱腹巨蟒", cost := 3,
    kind := .minion { atk := 1, hp := 2, tribes := [.beast], deathrattle := some (.summon 1 Tokens.haplessHandler false) } }

/-- 膨水鳐 · Bloatray（中立，1 费随从，1/2）

剧毒 / Poisonous

卡牌 id：`BE_193`（BE） -/
def bloatray : Card :=
  { name := "膨水鳐", cost := 1,
    kind := .minion { atk := 1, hp := 2, poisonous := true, tribes := [.beast] } }

/-- 血刃剃刀 · Blood Razor（战士，4 费武器，2/2）

战吼，亡语： 对所有随从造成1点伤害。 / Battlecry and Deathrattle: Deal 1 damage to all minions.

卡牌 id：`ICC_064`（ICECROWN）、`CORE_ICC_064`（CORE_HIDDEN） -/
def bloodRazor : Card :=
  { name := "血刃剃刀", cost := 4,
    kind := .weapon { atk := 2, durability := 2, battlecry := some (.all .allMinions [.damage 1]), deathrattle := some (.all .allMinions [.damage 1]) } }

/-- 鲜血巨魔工兵 · Blood Troll Sapper（术士，7 费随从，5/8）

在一个友方随从死亡后，对敌方英雄造成2点伤害。 / After a friendly minion dies, deal 2 damage to the enemy hero.

卡牌 id：`TRL_257`（TROLL） -/
def bloodTrollSapper : Card :=
  { name := "鲜血巨魔工兵", cost := 7,
    kind := .minion { atk := 5, hp := 8, trigger := some { event := .friendlyDies, reaction := .hero false [.damage 2] } } }

/-- 血缚小鬼 · Bloodbound Imp（术士，2 费随从，2/5）

每当本随从攻击时，对你的英雄造成2点伤害。 / Whenever this attacks, deal 2 damage to your hero.

卡牌 id：`SW_084`（STORMWIND）、`CORE_FIX_SW_084`（CORE_HIDDEN） -/
def bloodboundImp : Card :=
  { name := "血缚小鬼", cost := 2,
    kind := .minion { atk := 2, hp := 5, tribes := [.demon], trigger := some { event := .attacks, reaction := .hero true [.damage 2] } } }

/-- 血爪 · Bloodclaw（圣骑士，1 费武器，2/2）

战吼：对你的英雄造成5点伤害。 / Battlecry: Deal 5 damage to your hero.

卡牌 id：`TRL_543`（TROLL） -/
def bloodclaw : Card :=
  { name := "血爪", cost := 1,
    kind := .weapon { atk := 2, durability := 2, battlecry := some (.all .myHeroOnly [.damage 5]) } }

/-- 血沼迅猛龙 · Bloodfen Raptor（中立，2 费随从，3/2）

卡牌 id：`CS2_172`（LEGACY）、`VAN_CS2_172`（VANILLA） -/
def bloodfenRaptor : Card :=
  { name := "血沼迅猛龙", cost := 2,
    kind := .minion { atk := 3, hp := 2, tribes := [.beast] } }

/-- 浴血骑士 · Bloodied Knight（中立，3 费随从，4/5）

在你的回合结束时，对你的英雄造成2点伤害。 / At the end of your turn, deal 2 damage to your hero.

卡牌 id：`RLK_926`（RETURN_OF_THE_LICH_KING） -/
def bloodiedKnight : Card :=
  { name := "浴血骑士", cost := 3,
    kind := .minion { atk := 4, hp := 5, trigger := some { event := .endOfTurn, reaction := .hero true [.damage 2] } } }

/-- 嗜血 · Bloodlust（萨满祭司，5 费法术）

在本回合中，使你的所有随从获得+3攻击力。 / Give your minions +3 Attack this turn.

卡牌 id：`CS2_046`（LEGACY）、`VAN_CS2_046`（VANILLA）、`CORE_CS2_046`（CORE_HIDDEN） -/
def bloodlust : Card :=
  { name := "嗜血", cost := 5,
    kind := .spell (.all .myMinionsOnly [.tempAtk 3]) }

/-- 血法师萨尔诺斯 · Bloodmage Thalnos（中立，2 费随从，1/1）

法术伤害+1，亡语：抽一张牌。 / Spell Damage +1 Deathrattle: Draw a card.

卡牌 id：`CORE_EX1_012`（CORE）、`EX1_012`（EXPERT1） -/
def bloodmageThalnos : Card :=
  { name := "血法师萨尔诺斯", cost := 2,
    kind := .minion { atk := 1, hp := 1, spellDamage := 1, tribes := [.undead], deathrattle := some (.draw 1) } }

/-- 血法师萨尔诺斯 · Bloodmage Thalnos（中立，2 费随从，1/1）

法术伤害+1，亡语：抽一张牌。 / Spell Damage +1 Deathrattle: Draw a card.

卡牌 id：`VAN_EX1_012`（VANILLA） -/
def bloodmageThalnos_vanilla : Card :=
  { name := "血法师萨尔诺斯", cost := 2,
    kind := .minion { atk := 1, hp := 1, spellDamage := 1, deathrattle := some (.draw 1) } }

/-- 血帆征兵员 · Bloodsail Recruiter（中立，2 费随从，4/1）

战吼： 发现一张海盗牌。 / Battlecry: Discover a Pirate.

卡牌 id：`VAC_430`（ISLAND_VACATION） -/
def bloodsailRecruiter : Card :=
  { name := "血帆征兵员", cost := 2,
    kind := .minion { atk := 4, hp := 1, tribes := [.pirate] },
    discover := some { source := .pool, filter := (.tribe .pirate) } }

/-- 血虫 · Bloodworm（中立，5 费随从，4/4）

吸血 / Lifesteal

卡牌 id：`ICC_905`（ICECROWN）、`CORE_ICC_905`（CORE_HIDDEN） -/
def bloodworm : Card :=
  { name := "血虫", cost := 5,
    kind := .minion { atk := 4, hp := 4, lifesteal := true, tribes := [.beast] } }

/-- 吹箭鱼人 · Blowgill Sniper（中立，2 费随从，2/1）

战吼：造成1点伤害。 / Battlecry: Deal 1 damage.

卡牌 id：`CFM_647`（GANGS） -/
def blowgillSniper : Card :=
  { name := "吹箭鱼人", cost := 2,
    kind := .minion { atk := 2, hp := 1, tribes := [.murloc], battlecry := some (.target .character [.damage 1]) } }

/-- 蓝鳃战士 · Bluegill Warrior（中立，2 费随从，2/1）

冲锋 / Charge

卡牌 id：`CS2_173`（LEGACY）、`VAN_CS2_173`（VANILLA） -/
def bluegillWarrior : Card :=
  { name := "蓝鳃战士", cost := 2,
    kind := .minion { atk := 2, hp := 1, charge := true, tribes := [.murloc] } }

/-- 毒沼爬行者 · Bog Creeper（中立，7 费随从，6/8）

嘲讽 / Taunt

卡牌 id：`OG_153`（OG） -/
def bogCreeper : Card :=
  { name := "毒沼爬行者", cost := 7,
    kind := .minion { atk := 6, hp := 8, taunt := true } }

/-- 白骨怨灵 · Bone Wraith（中立，4 费随从，2/5）

嘲讽，复生 / Taunt Reborn

卡牌 id：`ULD_275`（ULDUM） -/
def boneWraith : Card :=
  { name := "白骨怨灵", cost := 4,
    kind := .minion { atk := 2, hp := 5, taunt := true, reborn := true, tribes := [.undead] } }

/-- 噬骨殴斗者 · Bonechewer Brawler（中立，2 费随从，2/3）

嘲讽 每当本随从受到伤害，便获得+2攻击力。 / Taunt Whenever this minion takes damage, gain +2 Attack.

卡牌 id：`BT_715`（BLACK_TEMPLE） -/
def bonechewerBrawler : Card :=
  { name := "噬骨殴斗者", cost := 2,
    kind := .minion { atk := 2, hp := 3, taunt := true, trigger := some { event := .selfDamaged, reaction := .gain 2 0 } } }

/-- 噬骨先锋 · Bonechewer Vanguard（中立，7 费随从，4/10）

嘲讽 每当本随从受到伤害，便获得+2攻击力。 / Taunt Whenever this minion takes damage, gain +2 Attack.

卡牌 id：`BT_716`（BLACK_TEMPLE） -/
def bonechewerVanguard : Card :=
  { name := "噬骨先锋", cost := 7,
    kind := .minion { atk := 4, hp := 10, taunt := true, trigger := some { event := .selfDamaged, reaction := .gain 2 0 } } }

/-- 暴烈枭兽 · Boomkin（德鲁伊，5 费随从，4/5）

抉择：为你的英雄恢复8点生命值；或者造成4点伤害。 / Choose One - Restore 8 Health to your hero; or Deal 4 damage.

卡牌 id：`CORE_ONY_018`（CORE）、`ONY_018`（ALTERAC_VALLEY） -/
def boomkin : Card :=
  { name := "暴烈枭兽", cost := 5,
    kind := .choose (.minion { atk := 4, hp := 5, battlecry := some (.all .myHeroOnly [.heal 8]) }) (.minion { atk := 4, hp := 5, battlecry := some (.target .character [.damage 4]) }) }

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

/-- 铜管元素 · Brass Elemental（萨满祭司，4 费随从，3/3）

突袭，圣盾，嘲讽，风怒 / Rush, Divine Shield, Taunt, Windfury

卡牌 id：`ETC_357`（BATTLE_OF_THE_BANDS） -/
def brassElemental : Card :=
  { name := "铜管元素", cost := 4,
    kind := .minion { atk := 3, hp := 3, taunt := true, divineShield := true, rush := true, windfury := true, tribes := [.elemental] } }

/-- 英勇狂热者 · Brazen Zealot（圣骑士，1 费随从，2/1）

每当你召唤一个随从，获得+1攻击力。 / Whenever you summon a minion, gain +1 Attack.

卡牌 id：`ULD_145`（ULDUM） -/
def brazenZealot : Card :=
  { name := "英勇狂热者", cost := 1,
    kind := .minion { atk := 2, hp := 1, trigger := some { event := .summoned, reaction := .gain 1 0 } } }

/-- 青铜龙探险者 · Bronze Explorer（圣骑士，3 费随从，3/3）

吸血 战吼：发现一张龙牌。 / Lifesteal Battlecry: Discover a Dragon.

卡牌 id：`DRG_229`（DRAGONS）、`CORE_DRG_229`（CORE_HIDDEN） -/
def bronzeExplorer : Card :=
  { name := "青铜龙探险者", cost := 3,
    kind := .minion { atk := 3, hp := 3, lifesteal := true, tribes := [.dragon] },
    discover := some { source := .pool, filter := (.tribe .dragon) } }

/-- 机械推土牛 · Bull Dozer（中立，9 费随从，9/7）

圣盾 / Divine Shield

卡牌 id：`BOT_534`（BOOMSDAY） -/
def bullDozer : Card :=
  { name := "机械推土牛", cost := 9,
    kind := .minion { atk := 9, hp := 7, divineShield := true, tribes := [.mech, .beast] } }

/-- 推土壮汉 · Burly Shovelfist（中立，9 费随从，9/9）

突袭 / Rush

卡牌 id：`DAL_760`（DALARAN） -/
def burlyShovelfist : Card :=
  { name := "推土壮汉", cost := 9,
    kind := .minion { atk := 9, hp := 9, rush := true } }

/-- 火刃侍僧 · Burning Blade Acolyte（中立，5 费随从，1/1）

亡语：召唤一个5/8并具有嘲讽的恶魔生物。 / Deathrattle: Summon a 5/8 Demonspawn with Taunt.

卡牌 id：`BAR_072`（THE_BARRENS） -/
def burningBladeAcolyte : Card :=
  { name := "火刃侍僧", cost := 5,
    kind := .minion { atk := 1, hp := 1, deathrattle := some (.summon 1 Tokens.demonspawn false) } }

/-- 仙人掌暴怒者 · Cactus Rager（中立，2 费随从，5/1）

剧毒 / Poisonous

卡牌 id：`WW_376`（WILD_WEST） -/
def cactusRager : Card :=
  { name := "仙人掌暴怒者", cost := 2,
    kind := .minion { atk := 5, hp := 1, poisonous := true } }

/-- 凯恩·血蹄 · Cairne Bloodhoof（中立，6 费随从，5/5）

嘲讽。亡语：召唤一个5/5的贝恩·血蹄。 / Taunt Deathrattle: Summon a 5/5 Baine Bloodhoof.

卡牌 id：`CORE_EX1_110`（CORE）、`EX1_110`（EXPERT1） -/
def cairneBloodhoof : Card :=
  { name := "凯恩·血蹄", cost := 6,
    kind := .minion { atk := 5, hp := 5, taunt := true, deathrattle := some (.summon 1 Tokens.baineBloodhoof_5_5 false) } }

/-- 凯恩·血蹄 · Cairne Bloodhoof（中立，6 费随从，4/5）

亡语：召唤一个4/5的贝恩·血蹄。 / Deathrattle: Summon a 4/5 Baine Bloodhoof.

卡牌 id：`VAN_EX1_110`（VANILLA） -/
def cairneBloodhoof_vanilla : Card :=
  { name := "凯恩·血蹄", cost := 6,
    kind := .minion { atk := 4, hp := 5, deathrattle := some (.summon 1 Tokens.baineBloodhoof_4_5 false) } }

/-- 神奇四鱼 · Call in the Finishers（萨满祭司，3 费法术）

召唤四个1/1的鱼人。 / Summon four 1/1 Murlocs.

卡牌 id：`CFM_310`（GANGS）、`WON_086`（WONDERS） -/
def callInTheFinishers : Card :=
  { name := "神奇四鱼", cost := 3,
    kind := .spell (.summon 4 Tokens.murloc false) }

/-- 蜡烛弓 · Candleshot（猎人，1 费武器，1/3）

你的英雄在攻击时免疫。 / Your hero is Immune while attacking.

卡牌 id：`LOOT_222`（LOOTAPALOOZA）、`CORE_LOOT_222`（CORE_HIDDEN） -/
def candleshot : Card :=
  { name := "蜡烛弓", cost := 1,
    kind := .weapon { atk := 1, durability := 3, immuneAttacking := true } }

/-- 夺烛木乃伊 · Candletaker（中立，3 费随从，3/2）

复生 / Reborn

卡牌 id：`ULD_205`（ULDUM） -/
def candletaker : Card :=
  { name := "夺烛木乃伊", cost := 3,
    kind := .minion { atk := 3, hp := 2, reborn := true, tribes := [.undead] } }

/-- 俘获的冰虫 · Captured Jormungar（中立，7 费随从，5/9）

卡牌 id：`AT_102`（TGT） -/
def capturedJormungar : Card :=
  { name := "俘获的冰虫", cost := 7,
    kind := .minion { atk := 5, hp := 9, tribes := [.beast] } }

/-- 货物保镖 · Cargo Guard（战士，3 费随从，2/4）

在你的回合结束时，获得3点护甲值。 / At the end of your turn, gain 3 Armor.

卡牌 id：`SW_030`（STORMWIND）、`CORE_SW_030`（CORE_HIDDEN） -/
def cargoGuard : Card :=
  { name := "货物保镖", cost := 3,
    kind := .minion { atk := 2, hp := 4, tribes := [.pirate], trigger := some { event := .endOfTurn, reaction := .gainArmor 3 } } }

/-- 腐肉虫 · Carrion Grub（猎人，3 费随从，2/5）

卡牌 id：`OG_325`（OG） -/
def carrionGrub : Card :=
  { name := "腐肉虫", cost := 3,
    kind := .minion { atk := 2, hp := 5, tribes := [.beast] } }

/-- 坩埚元素 · Cauldron Elemental（中立，8 费随从，7/7）

你的其他元素拥有+2攻击力。 / Your other Elementals have +2 Attack.

卡牌 id：`GIL_119`（GILNEAS） -/
def cauldronElemental : Card :=
  { name := "坩埚元素", cost := 8,
    kind := .minion { atk := 7, hp := 7, tribes := [.elemental], aura := some (.tribeAtk .elemental 2) } }

/-- 混乱新星 · Chaos Nova（恶魔猎手，5 费法术）

对所有随从造成4点伤害。 / Deal 4 damage to all minions.

卡牌 id：`BT_235`（LEGACY）、`CORE_BT_235`（CORE_HIDDEN） -/
def chaosNova : Card :=
  { name := "混乱新星", cost := 5,
    kind := .spell (.all .allMinions [.damage 4]) }

/-- 混乱打击 · Chaos Strike（恶魔猎手，2 费法术）

在本回合中，使你的英雄获得+2攻击力。抽一张牌。 / Give your hero +2 Attack this turn. Draw a card.

卡牌 id：`CORE_BT_035`（CORE）、`BT_035`（LEGACY） -/
def chaosStrike : Card :=
  { name := "混乱打击", cost := 2,
    kind := .spell (.both (.all .myHeroOnly [.tempAtk 2]) (.draw 1)) }

/-- 寒刃勇士 · Chillblade Champion（圣骑士，4 费随从，3/2）

冲锋，吸血 / Charge Lifesteal

卡牌 id：`ICC_820`（ICECROWN）、`CORE_ICC_820`（CORE_HIDDEN） -/
def chillbladeChampion : Card :=
  { name := "寒刃勇士", cost := 4,
    kind := .minion { atk := 3, hp := 2, charge := true, lifesteal := true, tribes := [.undead] } }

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

/-- 治疗之环 · Circle of Healing（牧师，0 费法术）

为所有随从恢复4点生命值。 / Restore 4 Health to ALL minions.

卡牌 id：`EX1_621`（EXPERT1）、`VAN_EX1_621`（VANILLA） -/
def circleOfHealing : Card :=
  { name := "治疗之环", cost := 0,
    kind := .spell (.all .allMinions [.heal 4]) }

/-- 城市建筑师 · City Architect（中立，6 费随从，4/4）

战吼： 召唤两个0/5并具有嘲讽的城堡石墙。 / Battlecry: Summon two 0/5 Castle Walls with Taunt.

卡牌 id：`SW_076`（STORMWIND） -/
def cityArchitect : Card :=
  { name := "城市建筑师", cost := 6,
    kind := .minion { atk := 4, hp := 4, battlecry := some (.summon 2 Tokens.castleWall false) } }

/-- 爪击 · Claw（德鲁伊，1 费法术）

使你的英雄获得2点护甲值，并在本回合中获得+2攻击力。 / Give your hero +2 Attack this turn. Gain 2 Armor.

卡牌 id：`CS2_005`（LEGACY）、`VAN_CS2_005`（VANILLA） -/
def claw : Card :=
  { name := "爪击", cost := 1,
    kind := .spell (.both (.all .myHeroOnly [.tempAtk 2]) (.gainArmor 2)) }

/-- 隐鳞药剂师 · Cloakscale Chemist（中立，2 费随从，1/2）

潜行 圣盾 / Stealth Divine Shield

卡牌 id：`BOT_414`（BOOMSDAY） -/
def cloakscaleChemist : Card :=
  { name := "隐鳞药剂师", cost := 2,
    kind := .minion { atk := 1, hp := 2, divineShield := true, stealth := true } }

/-- 发条骑士 · Clockwork Knight（中立，5 费随从，5/5）

战吼：使一个友方机械获得+1/+1。 / Battlecry: Give a friendly Mech +1/+1.

卡牌 id：`AT_096`（TGT） -/
def clockworkKnight : Card :=
  { name := "发条骑士", cost := 5,
    kind := .minion { atk := 5, hp := 5, tribes := [.mech], battlecry := some (.target (.such .friendlyMinion (.tribe .mech)) [.buff 1 1]) } }

/-- 冷血 · Cold Blood（潜行者，1 费法术）

使一个随从获得+2攻击力；连击：改为获得+4攻击力。 / Give a minion +2 Attack. Combo: +4 Attack instead.

卡牌 id：`CS2_073`（EXPERT1）、`VAN_CS2_073`（VANILLA） -/
def coldBlood : Card :=
  { name := "冷血", cost := 1,
    kind := .combo (.spell (.target .minion [.buff 2 0])) (.spell (.target .minion [.buff 4 0])) }

/-- 冷齿雪人 · Coldtooth Yeti（潜行者，3 费随从，1/5）

连击： 获得+3攻击力。 / Combo: Gain +3 Attack.

卡牌 id：`AV_201`（ALTERAC_VALLEY） -/
def coldtoothYeti : Card :=
  { name := "冷齿雪人", cost := 3,
    kind := .combo (.minion { atk := 1, hp := 5 }) (.minion { atk := 4, hp := 5 }) }

/-- 月亮巨人守护者 · Colossus of the Moon（中立，10 费随从，10/10）

圣盾，复生 / Divine Shield Reborn

卡牌 id：`ULD_721`（ULDUM） -/
def colossusOfTheMoon : Card :=
  { name := "月亮巨人守护者", cost := 10,
    kind := .minion { atk := 10, hp := 10, divineShield := true, reborn := true, tribes := [.undead] } }

/-- 奉献 · Consecration（圣骑士，3 费法术）

对所有敌人造成2点伤害。 / Deal 2 damage to all enemies.

卡牌 id：`CORE_CS2_093`（CORE）、`CS2_093`（LEGACY） -/
def consecration : Card :=
  { name := "奉献", cost := 3,
    kind := .spell (.all .enemies [.damage 2]) }

/-- 奉献 · Consecration（圣骑士，4 费法术）

对所有敌人造成2点伤害。 / Deal 2 damage to all enemies.

卡牌 id：`VAN_CS2_093`（VANILLA） -/
def consecration_vanilla : Card :=
  { name := "奉献", cost := 4,
    kind := .spell (.all .enemies [.damage 2]) }

/-- 酷炫的食尸鬼 · Cool Ghoul（死亡骑士、圣骑士，4 费随从，3/1）

圣盾，复生 / Divine Shield Reborn

卡牌 id：`JAM_007`（BATTLE_OF_THE_BANDS） -/
def coolGhoul : Card :=
  { name := "酷炫的食尸鬼", cost := 4,
    kind := .minion { atk := 3, hp := 1, divineShield := true, reborn := true, tribes := [.undead] } }

/-- 熔火恶犬 · Core Hound（中立，7 费随从，9/5）

卡牌 id：`CS2_201`（LEGACY） -/
def coreHound : Card :=
  { name := "熔火恶犬", cost := 7,
    kind := .minion { atk := 9, hp := 5, tribes := [.elemental, .beast] } }

/-- 熔火恶犬 · Core Hound（中立，7 费随从，9/5）

卡牌 id：`VAN_CS2_201`（VANILLA） -/
def coreHound_vanilla : Card :=
  { name := "熔火恶犬", cost := 7,
    kind := .minion { atk := 9, hp := 5, tribes := [.beast] } }

/-- 身陷绝境的哨卫 · Cornered Sentry（战士，2 费随从，2/6）

嘲讽，战吼： 为你的对手召唤三只1/1的迅猛龙。 / Taunt. Battlecry: Summon three 1/1 Raptors for your opponent.

卡牌 id：`UNG_926`（UNGORO） -/
def corneredSentry : Card :=
  { name := "身陷绝境的哨卫", cost := 2,
    kind := .minion { atk := 2, hp := 6, taunt := true, tribes := [.draenei], battlecry := some (.summon 3 Tokens.raptor_1_1 true) } }

/-- 堕落的灰烬使者 · Corrupted Ashbringer（死亡骑士，6 费武器，5/2）

吸血 / Lifesteal

卡牌 id：`RLK_067`（CORE）、`LEG_RLK_067`（CORE_HIDDEN） -/
def corruptedAshbringer : Card :=
  { name := "堕落的灰烬使者", cost := 6,
    kind := .weapon { atk := 5, durability := 2, lifesteal := true } }

/-- 腐化治疗机器人 · Corrupted Healbot（中立，5 费随从，6/6）

亡语：为敌方英雄恢复8点生命值。 / Deathrattle: Restore 8 Health to the enemy hero.

卡牌 id：`OG_147`（OG） -/
def corruptedHealbot : Card :=
  { name := "腐化治疗机器人", cost := 5,
    kind := .minion { atk := 6, hp := 6, tribes := [.mech], deathrattle := some (.all .enemyHeroOnly [.heal 8]) } }

/-- 伪造的幸运币 · Counterfeit Coin（潜行者，0 费法术）

在本回合中，获得一个法力水晶。 / Gain 1 Mana Crystal this turn only.

卡牌 id：`CFM_630`（GANGS） -/
def counterfeitCoin : Card :=
  { name := "伪造的幸运币", cost := 0,
    kind := .spell (.gainMana 1) }

/-- 法术反制 · Counterspell（法师，3 费法术）

奥秘：当你的对手施放一个法术时，反制该法术。 / Secret: When your opponent casts a spell, Counter it.

卡牌 id：`CORE_EX1_287`（CORE）、`EX1_287`（EXPERT1）、`VAN_EX1_287`（VANILLA） -/
def counterspell : Card :=
  { name := "法术反制", cost := 3,
    kind := .secret { name := "法术反制", trigger := .spellCast, action := .counter } }

/-- 疯狂的药剂师 · Crazed Chemist（潜行者，5 费随从，4/4）

连击：使一个友方随从获得+4攻击力。 / Combo: Give a friendly minion +4 Attack.

卡牌 id：`CORE_BOT_576`（CORE）、`BOT_576`（BOOMSDAY） -/
def crazedChemist : Card :=
  { name := "疯狂的药剂师", cost := 5,
    kind := .combo (.minion { atk := 4, hp := 4 }) (.minion { atk := 4, hp := 4, battlecry := some (.target .friendlyMinion [.buff 4 0]) }) }

/-- 小动物看护者 · Critter Caretaker（中立，1 费随从，2/2）

在你的回合结束时，为双方英雄各恢复3点生命值。 / At the end of your turn, restore 3 Health to both heroes.

卡牌 id：`EDR_971`（EMERALD_DREAM） -/
def critterCaretaker : Card :=
  { name := "小动物看护者", cost := 1,
    kind := .minion { atk := 2, hp := 2, trigger := some { event := .endOfTurn, reaction := .area .heroes [.heal 3] } } }

/-- 粉碎之手 · Crushing Hand（萨满祭司，2 费法术）

对一个随从造成8点伤害。过载：（3） / Deal 8 damage to a minion. Overload: (3)

卡牌 id：`LOOT_060`（LOOTAPALOOZA） -/
def crushingHand : Card :=
  { name := "粉碎之手", cost := 2,
    kind := .spell (.target .minion [.damage 8]),
    overload := 3 }

/-- 地穴领主 · Crypt Lord（德鲁伊，3 费随从，1/6）

嘲讽 在你召唤一个随从后，获得+1生命值。 / Taunt After you summon a minion, gain +1 Health.

卡牌 id：`ICC_808`（ICECROWN）、`CORE_ICC_808`（CORE_HIDDEN） -/
def cryptLord : Card :=
  { name := "地穴领主", cost := 3,
    kind := .minion { atk := 1, hp := 6, taunt := true, tribes := [.undead], trigger := some { event := .summoned, reaction := .gain 0 1 } } }

/-- 水晶之力 · Crystal Power（德鲁伊，1 费法术）

抉择：对一个随从造成2点伤害；或者恢复5点生命值。 / Choose One - Deal 2 damage to a minion; or Restore 5 Health.

卡牌 id：`DAL_350`（DALARAN） -/
def crystalPower : Card :=
  { name := "水晶之力", cost := 1,
    kind := .choose (.spell (.target .minion [.damage 2])) (.spell (.target .character [.heal 5])) }

/-- 晶石魔像 · Crystalline Golem（中立，4 费随从，2/5）

嘲讽。复生。亡语：为你的英雄恢复3点生命值。 / Taunt, Reborn Deathrattle: Restore 3 Health to your hero.

卡牌 id：`BE_861`（BE） -/
def crystallineGolem : Card :=
  { name := "晶石魔像", cost := 4,
    kind := .minion { atk := 2, hp := 5, taunt := true, reborn := true, tribes := [.elemental], deathrattle := some (.all .myHeroOnly [.heal 3]) } }

/-- 晶化师 · Crystallizer（中立，1 费随从，1/3）

战吼：对你的英雄造成5点伤害。获得5点护甲值。 / Battlecry: Deal 5 damage to your hero. Gain 5 Armor.

卡牌 id：`BOT_447`（BOOMSDAY） -/
def crystallizer : Card :=
  { name := "晶化师", cost := 1,
    kind := .minion { atk := 1, hp := 3, battlecry := some (.both (.all .myHeroOnly [.damage 5]) (.gainArmor 5)) } }

/-- 诅咒教派领袖 · Cult Master（中立，4 费随从，4/2）

在一个友方随从死亡后，抽一张牌。 / After a friendly minion dies, draw a card.

卡牌 id：`EX1_595`（EXPERT1） -/
def cultMaster : Card :=
  { name := "诅咒教派领袖", cost := 4,
    kind := .minion { atk := 4, hp := 2, tribes := [.undead], trigger := some { event := .friendlyDies, reaction := .draw 1 } } }

/-- 诅咒教派领袖 · Cult Master（中立，4 费随从，4/2）

在一个友方随从死亡后，抽一张牌。 / After a friendly minion dies, draw a card.

卡牌 id：`VAN_EX1_595`（VANILLA） -/
def cultMaster_vanilla : Card :=
  { name := "诅咒教派领袖", cost := 4,
    kind := .minion { atk := 4, hp := 2, trigger := some { event := .friendlyDies, reaction := .draw 1 } } }

/-- 达拉然圣剑士 · Dalaran Crusader（中立，5 费随从，5/4）

圣盾 / Divine Shield

卡牌 id：`DAL_085`（DALARAN） -/
def dalaranCrusader : Card :=
  { name := "达拉然圣剑士", cost := 5,
    kind := .minion { atk := 5, hp := 4, divineShield := true } }

/-- 达拉然法师 · Dalaran Mage（中立，3 费随从，1/4）

法术伤害+1 / Spell Damage +1

卡牌 id：`EX1_582`（LEGACY）、`VAN_EX1_582`（VANILLA） -/
def dalaranMage : Card :=
  { name := "达拉然法师", cost := 3,
    kind := .minion { atk := 1, hp := 4, spellDamage := 1 } }

/-- 黑铁矮人 · Dark Iron Dwarf（中立，4 费随从，4/4）

战吼：在本回合中，使一个随从获得+2攻击力。 / Battlecry: Give a minion +2 Attack this turn.

卡牌 id：`EX1_046`（EXPERT1）、`VAN_EX1_046`（VANILLA）、`CORE_EX1_046`（CORE_HIDDEN） -/
def darkIronDwarf : Card :=
  { name := "黑铁矮人", cost := 4,
    kind := .minion { atk := 4, hp := 4, battlecry := some (.target .minion [.tempAtk 2]) } }

/-- 黑暗契约 · Dark Pact（术士，1 费法术）

消灭一个友方随从。为你的英雄恢复8点生命值。 / Destroy a friendly minion. Restore 8 Health to your hero.

卡牌 id：`LOOT_017`（LOOTAPALOOZA） -/
def darkPact : Card :=
  { name := "黑暗契约", cost := 1,
    kind := .spell (.both (.target .friendlyMinion [.destroy]) (.all .myHeroOnly [.heal 8])) }

/-- 黑市摊贩 · Dark Peddler（术士，2 费随从，2/3）

战吼：发现一张法力值消耗为（1）的卡牌。 / Battlecry: Discover a 1-Cost card.

卡牌 id：`CORE_WON_096`（CORE）、`LOE_023`（LOE）、`WON_096`（WONDERS） -/
def darkPeddler : Card :=
  { name := "黑市摊贩", cost := 2,
    kind := .minion { atk := 2, hp := 3, tribes := [.undead] },
    discover := some { source := .pool, filter := (.cost 1) } }

/-- 暗鳞治愈者 · Darkscale Healer（中立，5 费随从，4/5）

战吼：为所有友方角色恢复2点生命值。 / Battlecry: Restore 2 Health to all friendly characters.

卡牌 id：`DS1_055`（LEGACY） -/
def darkscaleHealer : Card :=
  { name := "暗鳞治愈者", cost := 5,
    kind := .minion { atk := 4, hp := 5, tribes := [.naga], battlecry := some (.all .friendlies [.heal 2]) } }

/-- 暗鳞治愈者 · Darkscale Healer（中立，5 费随从，4/5）

战吼：为所有友方角色恢复2点生命值。 / Battlecry: Restore 2 Health to all friendly characters.

卡牌 id：`VAN_DS1_055`（VANILLA） -/
def darkscaleHealer_vanilla : Card :=
  { name := "暗鳞治愈者", cost := 5,
    kind := .minion { atk := 4, hp := 5, battlecry := some (.all .friendlies [.heal 2]) } }

/-- 夜色镇炼金师 · Darkshire Alchemist（牧师，5 费随从，5/5）

战吼： 恢复5点生命值。 / Battlecry: Restore 5 Health.

卡牌 id：`OG_234`（OG）、`WON_315`（WONDERS） -/
def darkshireAlchemist : Card :=
  { name := "夜色镇炼金师", cost := 5,
    kind := .minion { atk := 5, hp := 5, battlecry := some (.target .character [.heal 5]) } }

/-- 夜色镇议员 · Darkshire Councilman（术士，3 费随从，1/5）

在你召唤一个随从后，获得+1攻击力。 / After you summon a minion, gain +1 Attack.

卡牌 id：`OG_113`（OG） -/
def darkshireCouncilman : Card :=
  { name := "夜色镇议员", cost := 3,
    kind := .minion { atk := 1, hp := 5, trigger := some { event := .summoned, reaction := .gain 1 0 } } }

/-- 暗矛狂战士 · Darkspear Berserker（中立，4 费随从，5/7）

亡语：对你的英雄造成5点伤害。 / Deathrattle: Deal 5 damage to your hero.

卡牌 id：`BAR_027`（THE_BARRENS） -/
def darkspearBerserker : Card :=
  { name := "暗矛狂战士", cost := 4,
    kind := .minion { atk := 5, hp := 7, deathrattle := some (.all .myHeroOnly [.damage 5]) } }

/-- 死鳞骑士 · Deadscale Knight（中立，1 费随从，1/1）

吸血 / Lifesteal

卡牌 id：`ICC_220`（ICECROWN）、`CORE_ICC_220`（CORE_HIDDEN） -/
def deadscaleKnight : Card :=
  { name := "死鳞骑士", cost := 1,
    kind := .minion { atk := 1, hp := 1, lifesteal := true, tribes := [.undead, .murloc] } }

/-- 死亡之咬 · Death's Bite（战士，4 费武器，4/2）

亡语：对所有随从造成1点伤害。 / Deathrattle: Deal 1 damage to all minions.

卡牌 id：`FP1_021`（NAXX） -/
def deathsBite : Card :=
  { name := "死亡之咬", cost := 4,
    kind := .weapon { atk := 4, durability := 2, deathrattle := some (.all .allMinions [.damage 1]) } }

/-- 亡首教徒 · Death's Head Cultist（中立，3 费随从，2/4）

嘲讽。亡语：为你的英雄恢复4点生命值。 / Taunt Deathrattle: Restore 4 Health to your hero.

卡牌 id：`BAR_026`（THE_BARRENS） -/
def deathsHeadCultist : Card :=
  { name := "亡首教徒", cost := 3,
    kind := .minion { atk := 2, hp := 4, taunt := true, tribes := [.quilboar], deathrattle := some (.all .myHeroOnly [.heal 4]) } }

/-- 亡语者 · Deathspeaker（中立，3 费随从，2/4）

战吼：在本回合中，使一个友方随从获得免疫。 / Battlecry: Give a friendly minion Immune this turn.

卡牌 id：`ICC_467`（ICECROWN）、`CORE_ICC_467`（CORE_HIDDEN） -/
def deathspeaker : Card :=
  { name := "亡语者", cost := 3,
    kind := .minion { atk := 2, hp := 4, tribes := [.undead], battlecry := some (.target .friendlyMinion [.immune]) } }

/-- 迪菲亚头目 · Defias Ringleader（潜行者，2 费随从，3/2）

连击：召唤一个2/1的迪菲亚强盗。 / Combo: Summon a 2/1 Defias Bandit.

卡牌 id：`CORE_EX1_131`（CORE）、`EX1_131`（EXPERT1）、`VAN_EX1_131`（VANILLA） -/
def defiasRingleader : Card :=
  { name := "迪菲亚头目", cost := 2,
    kind := .combo (.minion { atk := 3, hp := 2 }) (.minion { atk := 3, hp := 2, battlecry := some (.summon 1 Tokens.defiasBandit false) }) }

/-- 恶魔融合 · Demonfuse（术士，2 费法术）

使一个恶魔获得+3/+3。 / Give a Demon +3/+3.

卡牌 id：`AT_024`（TGT）、`WON_093`（WONDERS） -/
def demonfuse : Card :=
  { name := "恶魔融合", cost := 2,
    kind := .spell (.target (.such .minion (.tribe .demon)) [.buff 3 3]) }

/-- 癫狂的医生 · Deranged Doctor（中立，8 费随从，8/8）

亡语：为你的英雄恢复8点生命值。 / Deathrattle: Restore 8 Health to your hero.

卡牌 id：`GIL_118`（GILNEAS） -/
def derangedDoctor : Card :=
  { name := "癫狂的医生", cost := 8,
    kind := .minion { atk := 8, hp := 8, deathrattle := some (.all .myHeroOnly [.heal 8]) } }

/-- 课桌小鬼 · Desk Imp（中立，0 费随从，1/1）

卡牌 id：`SCH_145`（SCHOLOMANCE） -/
def deskImp : Card :=
  { name := "课桌小鬼", cost := 0,
    kind := .minion { atk := 1, hp := 1, tribes := [.demon] } }

/-- 绝望祷言 · Desperate Prayer（牧师，0 费法术）

为双方英雄恢复5点生命值。 / Restore 5 Health to each hero.

卡牌 id：`BAR_309`（THE_BARRENS） -/
def desperatePrayer : Card :=
  { name := "绝望祷言", cost := 0,
    kind := .spell (.all .heroes [.heal 5]) }

/-- 卑鄙的恐惧魔王 · Despicable Dreadlord（术士，5 费随从，4/6）

在你的回合结束时，对所有敌方随从造成1点伤害。 / At the end of your turn, deal 1 damage to all enemy minions.

卡牌 id：`ICC_075`（ICECROWN）、`CORE_ICC_075`（CORE_HIDDEN） -/
def despicableDreadlord : Card :=
  { name := "卑鄙的恐惧魔王", cost := 5,
    kind := .minion { atk := 4, hp := 6, tribes := [.demon], trigger := some { event := .endOfTurn, reaction := .area .enemyMinionsOnly [.damage 1] } } }

/-- 毁灭打击 · Devastate（战士，1 费法术）

对一个受伤的随从造成4点伤害。 / Deal 4 damage to a damaged minion.

卡牌 id：`TRL_321`（TROLL） -/
def devastate : Card :=
  { name := "毁灭打击", cost := 1,
    kind := .spell (.target (.such .minion (.damaged)) [.damage 4]) }

/-- 魔暴龙蛋 · Devilsaur Egg（中立，3 费随从，0/3）

亡语：召唤一个5/5的魔暴龙。 / Deathrattle: Summon a 5/5 Devilsaur.

卡牌 id：`UNG_083`（UNGORO） -/
def devilsaurEgg : Card :=
  { name := "魔暴龙蛋", cost := 3,
    kind := .minion { atk := 0, hp := 3, deathrattle := some (.summon 1 Tokens.devilsaur false) } }

/-- 厄运鼹鼠 · Dire Mole（中立，1 费随从，1/3）

卡牌 id：`LOOT_258`（LOOTAPALOOZA） -/
def direMole : Card :=
  { name := "厄运鼹鼠", cost := 1,
    kind := .minion { atk := 1, hp := 3, tribes := [.beast] } }

/-- 恐狼前锋 · Dire Wolf Alpha（中立，2 费随从，2/2）

相邻的随从拥有+1攻击力。 / Adjacent minions have +1 Attack.

卡牌 id：`CORE_EX1_162`（CORE）、`EX1_162`（EXPERT1）、`VAN_EX1_162`（VANILLA） -/
def direWolfAlpha : Card :=
  { name := "恐狼前锋", cost := 2,
    kind := .minion { atk := 2, hp := 2, tribes := [.beast], aura := some (.adjacentAtk 1) } }

/-- 邪恶计谋 · Dirty Tricks（潜行者，2 费法术）

奥秘：在你的对手施放一个法术后，抽两张牌。 / Secret: After your opponent casts a spell, draw 2 cards.

卡牌 id：`BT_709`（BLACK_TEMPLE） -/
def dirtyTricks : Card :=
  { name := "邪恶计谋", cost := 2,
    kind := .secret { name := "邪恶计谋", trigger := .afterSpell, action := .effect (.draw 2) } }

/-- 神圣赞美诗 · Divine Hymn（牧师，2 费法术）

为所有友方角色恢复6点生命值。 / Restore 6 Health to all friendly characters.

卡牌 id：`GIL_661`（GILNEAS） -/
def divineHymn : Card :=
  { name := "神圣赞美诗", cost := 2,
    kind := .spell (.all .friendlies [.heal 6]) }

/-- 神圣暴怒者 · Divine Rager（中立，4 费随从，5/1）

圣盾 / Divine Shield

卡牌 id：`SCH_143`（SCHOLOMANCE） -/
def divineRager : Card :=
  { name := "神圣暴怒者", cost := 4,
    kind := .minion { atk := 5, hp := 1, divineShield := true, tribes := [.elemental] } }

/-- 神圣之力 · Divine Strength（圣骑士，1 费法术）

使一个随从获得+1/+2。 / Give a minion +1/+2.

卡牌 id：`OG_223`（OG） -/
def divineStrength : Card :=
  { name := "神圣之力", cost := 1,
    kind := .spell (.target .minion [.buff 1 2]) }

/-- 毁灭之锤 · Doomhammer（萨满祭司，5 费武器，2/8）

风怒，过载：（2） / Windfury, Overload: (2)

卡牌 id：`EX1_567`（EXPERT1）、`VAN_EX1_567`（VANILLA）、`CORE_EX1_567`（CORE_HIDDEN） -/
def doomhammer : Card :=
  { name := "毁灭之锤", cost := 5,
    kind := .weapon { atk := 2, durability := 8, windfury := true },
    overload := 2 }

/-- 机械幼龙技工 · Dragonling Mechanic（中立，4 费随从，2/4）

战吼：召唤一个2/1的机械幼龙。 / Battlecry: Summon a 2/1 Mechanical Dragonling.

卡牌 id：`EX1_025`（LEGACY）、`VAN_EX1_025`（VANILLA） -/
def dragonlingMechanic : Card :=
  { name := "机械幼龙技工", cost := 4,
    kind := .minion { atk := 2, hp := 4, battlecry := some (.summon 1 Tokens.mechanicalDragonling false) } }

/-- 龙喉巡天者 · Dragonmaw Sky Stalker（中立，6 费随从，5/6）

亡语：召唤一个3/4的龙骑士。 / Deathrattle: Summon a 3/4 Dragonrider.

卡牌 id：`BT_726`（BLACK_TEMPLE） -/
def dragonmawSkyStalker : Card :=
  { name := "龙喉巡天者", cost := 6,
    kind := .minion { atk := 5, hp := 6, tribes := [.dragon], deathrattle := some (.summon 1 Tokens.dragonrider false) } }

/-- 屠龙者 · Dragonslayer（中立，3 费随从，4/3）

战吼：对一条龙造成6点伤害。 / Battlecry: Deal 6 damage to a Dragon.

卡牌 id：`LOOT_132`（LOOTAPALOOZA） -/
def dragonslayer : Card :=
  { name := "屠龙者", cost := 3,
    kind := .minion { atk := 4, hp := 3, battlecry := some (.target (.such .minion (.tribe .dragon)) [.damage 6]) } }

/-- 吸取生命 · Drain Life（术士，3 费法术）

造成2点伤害，为你的英雄恢复2点生命值。 / Deal 2 damage. Restore 2 Health to your hero.

卡牌 id：`CS2_061`（LEGACY）、`VAN_CS2_061`（VANILLA） -/
def drainLife : Card :=
  { name := "吸取生命", cost := 3,
    kind := .spell (.both (.target .character [.damage 2]) (.all .myHeroOnly [.heal 2])) }

/-- 达卡莱防御者 · Drakkari Defender（萨满祭司，3 费随从，2/8）

嘲讽，过载：（3） / Taunt Overload: (3)

卡牌 id：`ICC_081`（ICECROWN）、`CORE_ICC_081`（CORE_HIDDEN） -/
def drakkariDefender : Card :=
  { name := "达卡莱防御者", cost := 3,
    kind := .minion { atk := 2, hp := 8, taunt := true },
    overload := 3 }

/-- 恐鳞 · Dreadscale（猎人，3 费随从，4/2）

在你的回合结束时，对所有敌人造成1点伤害。 / At the end of your turn, deal 1 damage to all enemies.

卡牌 id：`AT_063t`（TGT）、`WON_025`（WONDERS） -/
def dreadscale : Card :=
  { name := "恐鳞", cost := 3,
    kind := .minion { atk := 4, hp := 2, tribes := [.beast], trigger := some { event := .endOfTurn, reaction := .area .enemies [.damage 1] } } }

/-- 梦境暴怒者 · Dream Rager（中立，3 费随从，5/1）

扰魔 / Elusive

卡牌 id：`EDR_598`（EMERALD_DREAM） -/
def dreamRager : Card :=
  { name := "梦境暴怒者", cost := 3,
    kind := .minion { atk := 5, hp := 1, elusive := true } }

/-- 利爪德鲁伊 · Druid of the Claw（德鲁伊，6 费随从，4/6）

抉择：变形成为7/6并具有突袭；或者变形成为4/9并具有嘲讽。 / Choose One - Transform into a 7/6 with Rush; or a 4/9 with Taunt.

卡牌 id：`EX1_165`（EXPERT1）、`CORE_EX1_165`（CORE_HIDDEN） -/
def druidOfTheClaw : Card :=
  { name := "利爪德鲁伊", cost := 6,
    kind := .choose (.minion { atk := 7, hp := 6, rush := true }) (.minion { atk := 4, hp := 9, taunt := true }) }

/-- 利爪德鲁伊 · Druid of the Claw（德鲁伊，5 费随从，4/4）

抉择：冲锋；或者获得+2生命值并具有嘲讽。 / Choose One - Charge; or +2 Health and Taunt.

卡牌 id：`VAN_EX1_165`（VANILLA） -/
def druidOfTheClaw_vanilla : Card :=
  { name := "利爪德鲁伊", cost := 5,
    kind := .choose (.minion { atk := 4, hp := 4, charge := true }) (.minion { atk := 4, hp := 6, taunt := true }) }

/-- 烈焰德鲁伊 · Druid of the Flame（德鲁伊，3 费随从，2/2）

抉择：变形成为5/2的随从；或者变形成为2/5的随从。 / Choose One - Transform into a 5/2 minion; or a 2/5 minion.

卡牌 id：`BRM_010`（BRM） -/
def druidOfTheFlame : Card :=
  { name := "烈焰德鲁伊", cost := 3,
    kind := .choose (.minion { atk := 5, hp := 2 }) (.minion { atk := 2, hp := 5 }) }

/-- 暗礁德鲁伊 · Druid of the Reef（德鲁伊，1 费随从，1/1）

抉择：变形成为3/1并具有突袭的鲨鱼；或者变形成为1/3并具有嘲讽的海龟。 / Choose One - Transform into a 3/1 Shark with Rush; or a 1/3 Turtle with Taunt.

卡牌 id：`DED_001`（STORMWIND） -/
def druidOfTheReef : Card :=
  { name := "暗礁德鲁伊", cost := 1,
    kind := .choose (.minion { atk := 3, hp := 1, rush := true }) (.minion { atk := 1, hp := 3, taunt := true }) }

/-- 刃牙德鲁伊 · Druid of the Saber（德鲁伊，2 费随从，2/1）

抉择：变形成为2/1并具有冲锋；或者变形成为3/2并具有潜行。 / Choose One - Transform into a 2/1 with Charge; or a 3/2 with Stealth.

卡牌 id：`AT_042`（TGT） -/
def druidOfTheSaber : Card :=
  { name := "刃牙德鲁伊", cost := 2,
    kind := .choose (.minion { atk := 2, hp := 1, charge := true }) (.minion { atk := 3, hp := 2, stealth := true }) }

/-- 镰刀德鲁伊 · Druid of the Scythe（德鲁伊，3 费随从，2/2）

抉择：变形成为4/2并具有突袭；或者变形成为2/4并具有嘲讽。 / Choose One - Transform into a 4/2 with Rush; or a 2/4 with Taunt.

卡牌 id：`GIL_188`（GILNEAS） -/
def druidOfTheScythe : Card :=
  { name := "镰刀德鲁伊", cost := 3,
    kind := .choose (.minion { atk := 4, hp := 2, rush := true }) (.minion { atk := 2, hp := 4, taunt := true }) }

/-- 虫群德鲁伊 · Druid of the Swarm（德鲁伊，2 费随从，1/2）

抉择：变形成为1/2并具有剧毒；或者变形成为1/5并具有嘲讽。 / Choose One - Transform into a 1/2 with Poisonous; or a 1/5 with Taunt.

卡牌 id：`ICC_051`（ICECROWN）、`CORE_ICC_051`（CORE_HIDDEN） -/
def druidOfTheSwarm : Card :=
  { name := "虫群德鲁伊", cost := 2,
    kind := .choose (.minion { atk := 1, hp := 2, poisonous := true }) (.minion { atk := 1, hp := 5, taunt := true }) }

/-- 暮色野猪 · Duskboar（中立，2 费随从，4/1）

卡牌 id：`OG_326`（OG） -/
def duskboar : Card :=
  { name := "暮色野猪", cost := 2,
    kind := .minion { atk := 4, hp := 1, tribes := [.beast] } }

/-- 尘魔 · Dust Devil（萨满祭司，1 费随从，3/1）

风怒，过载：（2） / Windfury. Overload: (2)

卡牌 id：`EX1_243`（EXPERT1） -/
def dustDevil : Card :=
  { name := "尘魔", cost := 1,
    kind := .minion { atk := 3, hp := 1, windfury := true, tribes := [.elemental] },
    overload := 2 }

/-- 尘魔 · Dust Devil（萨满祭司，1 费随从，3/1）

风怒，过载：（2） / Windfury. Overload: (2)

卡牌 id：`VAN_EX1_243`（VANILLA） -/
def dustDevil_vanilla : Card :=
  { name := "尘魔", cost := 1,
    kind := .minion { atk := 3, hp := 1, windfury := true },
    overload := 2 }

/-- 电磁脉冲特工 · E.M.P. Operative（中立，5 费随从，3/3）

战吼： 消灭一个机械。 / Battlecry: Destroy a Mech.

卡牌 id：`BOT_540`（BOOMSDAY） -/
def eMPOperative : Card :=
  { name := "电磁脉冲特工", cost := 5,
    kind := .minion { atk := 3, hp := 3, battlecry := some (.target (.such .minion (.tribe .mech)) [.destroy]) } }

/-- 土元素 · Earth Elemental（萨满祭司，5 费随从，7/9）

嘲讽，过载：（2） / Taunt Overload: (2)

卡牌 id：`CORE_EX1_250`（CORE）、`EX1_250`（EXPERT1） -/
def earthElemental : Card :=
  { name := "土元素", cost := 5,
    kind := .minion { atk := 7, hp := 9, taunt := true, tribes := [.elemental] },
    overload := 2 }

/-- 土元素 · Earth Elemental（萨满祭司，5 费随从，7/8）

嘲讽，过载：（3） / Taunt. Overload: (3)

卡牌 id：`VAN_EX1_250`（VANILLA） -/
def earthElemental_vanilla : Card :=
  { name := "土元素", cost := 5,
    kind := .minion { atk := 7, hp := 8, taunt := true },
    overload := 3 }

/-- 大地亡魂 · Earth Revenant（萨满祭司，4 费随从，2/6）

嘲讽，战吼：对所有敌方随从造成1点伤害。 / Taunt Battlecry: Deal 1 damage to all enemy minions.

卡牌 id：`BAR_750`（THE_BARRENS） -/
def earthRevenant : Card :=
  { name := "大地亡魂", cost := 4,
    kind := .minion { atk := 2, hp := 6, taunt := true, tribes := [.elemental], battlecry := some (.all .enemyMinionsOnly [.damage 1]) } }

/-- 大地震击 · Earth Shock（萨满祭司，1 费法术）

沉默一个随从，然后对其造成1点伤害。 / Silence a minion, then deal 1 damage to it.

卡牌 id：`EX1_245`（EXPERT1）、`VAN_EX1_245`（VANILLA） -/
def earthShock : Card :=
  { name := "大地震击", cost := 1,
    kind := .spell (.target .minion [.silence, .damage 1]) }

/-- 土石幼龙 · Earthen Drake（中立，5 费随从，4/4）

在你的回合结束时，对敌方英雄造成4点伤害。 / At the end of your turn, deal 4 damage to the enemy hero.

卡牌 id：`CATA_999`（CATACLYSM） -/
def earthenDrake : Card :=
  { name := "土石幼龙", cost := 5,
    kind := .minion { atk := 4, hp := 4, tribes := [.elemental, .dragon], trigger := some { event := .endOfTurn, reaction := .hero false [.damage 4] } } }

/-- 大地之环先知 · Earthen Ring Farseer（中立，3 费随从，3/3）

战吼： 恢复3点生命值。 / Battlecry: Restore 3 Health.

卡牌 id：`CS2_117`（EXPERT1）、`VAN_CS2_117`（VANILLA）、`CORE_CS2_117`（CORE_HIDDEN） -/
def earthenRingFarseer : Card :=
  { name := "大地之环先知", cost := 3,
    kind := .minion { atk := 3, hp := 3, battlecry := some (.target .character [.heal 3]) } }

/-- 古怪的铭文师 · Eccentric Scribe（中立，6 费随从，6/4）

亡语：召唤四个1/1的复仇卷轴。 / Deathrattle: Summon four 1/1 Vengeful Scrolls.

卡牌 id：`DAL_566`（DALARAN） -/
def eccentricScribe : Card :=
  { name := "古怪的铭文师", cost := 6,
    kind := .minion { atk := 6, hp := 4, deathrattle := some (.summon 4 Tokens.vengefulScroll false) } }

/-- 卑劣的窃蛋者 · Eggnapper（中立，3 费随从，3/1）

亡语：召唤两个1/1的迅猛龙。 / Deathrattle: Summon two 1/1 Raptors.

卡牌 id：`UNG_076`（UNGORO） -/
def eggnapper : Card :=
  { name := "卑劣的窃蛋者", cost := 3,
    kind := .minion { atk := 3, hp := 1, deathrattle := some (.summon 2 Tokens.raptor_1_1 false) } }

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
    kind := .minion { atk := 1, hp := 1, battlecry := some (.target .character [.damage 1]) } }

/-- 翡翠龙探险者 · Emerald Explorer（德鲁伊，6 费随从，4/8）

嘲讽 战吼：发现一张龙牌。 / Taunt Battlecry: Discover a Dragon.

卡牌 id：`DRG_313`（DRAGONS） -/
def emeraldExplorer : Card :=
  { name := "翡翠龙探险者", cost := 6,
    kind := .minion { atk := 4, hp := 8, taunt := true, tribes := [.dragon] },
    discover := some { source := .pool, filter := (.tribe .dragon) } }

/-- 翡翠掠夺者 · Emerald Reaver（中立，1 费随从，2/1）

战吼：对每个英雄造成1点伤害。 / Battlecry: Deal 1 damage to each hero.

卡牌 id：`UNG_803`（UNGORO） -/
def emeraldReaver : Card :=
  { name := "翡翠掠夺者", cost := 1,
    kind := .minion { atk := 2, hp := 1, tribes := [.beast], battlecry := some (.all .heroes [.damage 1]) } }

/-- 翡翠天爪枭 · Emerald Skytalon（中立，1 费随从，2/1）

突袭 / Rush

卡牌 id：`LEG_CS3_037`（LEGACY）、`CS3_037`（CORE_HIDDEN） -/
def emeraldSkytalon : Card :=
  { name := "翡翠天爪枭", cost := 1,
    kind := .minion { atk := 2, hp := 1, rush := true, tribes := [.elemental, .beast] } }

/-- 帝王眼镜蛇 · Emperor Cobra（中立，3 费随从，2/3）

剧毒 / Poisonous

卡牌 id：`EX1_170`（EXPERT1） -/
def emperorCobra : Card :=
  { name := "帝王眼镜蛇", cost := 3,
    kind := .minion { atk := 2, hp := 3, poisonous := true, tribes := [.beast] } }

/-- 魔法乌鸦 · Enchanted Raven（德鲁伊，1 费随从，2/2）

卡牌 id：`KAR_300`（KARA）、`CORE_KAR_300`（CORE_HIDDEN） -/
def enchantedRaven : Card :=
  { name := "魔法乌鸦", cost := 1,
    kind := .minion { atk := 2, hp := 2, tribes := [.beast] } }

/-- 恒金巡游者 · Eternium Rover（战士，1 费随从，1/3）

每当本随从受到伤害，获得2点护甲值。 / Whenever this minion takes damage, gain 2 Armor.

卡牌 id：`BOT_059`（BOOMSDAY） -/
def eterniumRover : Card :=
  { name := "恒金巡游者", cost := 1,
    kind := .minion { atk := 1, hp := 3, tribes := [.mech], trigger := some { event := .selfDamaged, reaction := .gainArmor 2 } } }

/-- 虚灵巫师 · Ethereal Conjurer（法师，5 费随从，6/4）

战吼：发现一张法术牌。 / Battlecry: Discover a spell.

卡牌 id：`LOE_003`（LOE）、`CORE_LOE_003`（CORE_HIDDEN） -/
def etherealConjurer : Card :=
  { name := "虚灵巫师", cost := 5,
    kind := .minion { atk := 6, hp := 4 },
    discover := some { source := .pool, filter := .spell } }

/-- 辟法奇美拉 · Evasive Chimaera（中立，2 费随从，2/1）

剧毒。扰魔 / Poisonous Elusive

卡牌 id：`DRG_066`（DRAGONS） -/
def evasiveChimaera : Card :=
  { name := "辟法奇美拉", cost := 2,
    kind := .minion { atk := 2, hp := 1, poisonous := true, elusive := true, tribes := [.beast] } }

/-- 辟法龙人 · Evasive Drakonid（中立，7 费随从，7/7）

嘲讽。扰魔 / Taunt Elusive

卡牌 id：`DRG_310`（DRAGONS） -/
def evasiveDrakonid : Card :=
  { name := "辟法龙人", cost := 7,
    kind := .minion { atk := 7, hp := 7, taunt := true, elusive := true, tribes := [.dragon] } }

/-- 辟法灵龙 · Evasive Feywing（中立，4 费随从，5/4）

扰魔 / Elusive

卡牌 id：`DRG_073`（DRAGONS） -/
def evasiveFeywing : Card :=
  { name := "辟法灵龙", cost := 4,
    kind := .minion { atk := 5, hp := 4, elusive := true, tribes := [.dragon] } }

/-- 辟法巨龙 · Evasive Wyrm（中立，6 费随从，5/4）

突袭。圣盾。扰魔 / Rush Divine Shield Elusive

卡牌 id：`CORE_DRG_079`（CORE）、`DRG_079`（DRAGONS） -/
def evasiveWyrm : Card :=
  { name := "辟法巨龙", cost := 6,
    kind := .minion { atk := 5, hp := 4, divineShield := true, rush := true, elusive := true, tribes := [.dragon] } }

/-- 常青雄鹿 · Evergreen Stag（德鲁伊，6 费随从，6/7）

扰魔。吸血。嘲讽 / Elusive Lifesteal Taunt

卡牌 id：`EDR_272`（EMERALD_DREAM） -/
def evergreenStag : Card :=
  { name := "常青雄鹿", cost := 6,
    kind := .minion { atk := 6, hp := 7, taunt := true, lifesteal := true, elusive := true, tribes := [.beast] } }

/-- 邪灵拷问者 · Evil Heckler（中立，4 费随从，5/4）

嘲讽 / Taunt

卡牌 id：`AT_114`（TGT） -/
def evilHeckler : Card :=
  { name := "邪灵拷问者", cost := 4,
    kind := .minion { atk := 5, hp := 4, taunt := true } }

/-- 刺骨 · Eviscerate（潜行者，2 费法术）

造成2点伤害；连击：改为造成4点伤害。 / Deal 2 damage. Combo: Deal 4 damage instead.

卡牌 id：`EX1_124`（EXPERT1）、`VAN_EX1_124`（VANILLA）、`CORE_EX1_124`（CORE_HIDDEN） -/
def eviscerate : Card :=
  { name := "刺骨", cost := 2,
    kind := .combo (.spell (.target .character [.damage 2])) (.spell (.target .character [.damage 4])) }

/-- 斩杀 · Execute（战士，1 费法术）

消灭一个受伤的敌方随从。 / Destroy a damaged enemy minion.

卡牌 id：`CORE_CS2_108`（CORE）、`CS2_108`（LEGACY）、`VAN_CS2_108`（VANILLA） -/
def execute : Card :=
  { name := "斩杀", cost := 1,
    kind := .spell (.target (.such .enemyMinion (.damaged)) [.destroy]) }

/-- 自爆肿胀蝠 · Exploding Bloatbat（猎人，4 费随从，2/1）

亡语：对所有敌方随从造成2点伤害。 / Deathrattle: Deal 2 damage to all enemy minions.

卡牌 id：`ICC_021`（ICECROWN）、`CORE_ICC_021`（CORE_HIDDEN） -/
def explodingBloatbat : Card :=
  { name := "自爆肿胀蝠", cost := 4,
    kind := .minion { atk := 2, hp := 1, tribes := [.beast], deathrattle := some (.all .enemyMinionsOnly [.damage 2]) } }

/-- 自爆绵羊 · Explosive Sheep（中立，2 费随从，1/1）

亡语：对所有随从造成2点伤害。 / Deathrattle: Deal 2 damage to all minions.

卡牌 id：`GVG_076`（GVG）、`CORE_GVG_076`（CORE_HIDDEN） -/
def explosiveSheep : Card :=
  { name := "自爆绵羊", cost := 2,
    kind := .minion { atk := 1, hp := 1, tribes := [.mech, .beast], deathrattle := some (.all .allMinions [.damage 2]) } }

/-- 爆炸陷阱 · Explosive Trap（猎人，2 费法术）

奥秘：当你的英雄受到攻击，对所有敌人造成2点伤害。 / Secret: When your hero is attacked, deal 2 damage to all enemies.

卡牌 id：`CORE_EX1_610`（CORE）、`EX1_610`（EXPERT1）、`VAN_EX1_610`（VANILLA） -/
def explosiveTrap : Card :=
  { name := "爆炸陷阱", cost := 2,
    kind := .secret { name := "爆炸陷阱", trigger := .heroAttacked, action := .effect (.all .enemies [.damage 2]) } }

/-- 无面巨兽 · Faceless Behemoth（中立，10 费随从，10/10）

卡牌 id：`OG_141`（OG） -/
def facelessBehemoth : Card :=
  { name := "无面巨兽", cost := 10,
    kind := .minion { atk := 10, hp := 10 } }

/-- 精灵龙 · Faerie Dragon（中立，2 费随从，3/2）

扰魔 / Elusive

卡牌 id：`CORE_NEW1_023`（CORE）、`NEW1_023`（EXPERT1）、`VAN_NEW1_023`（VANILLA） -/
def faerieDragon : Card :=
  { name := "精灵龙", cost := 2,
    kind := .minion { atk := 3, hp := 2, elusive := true, tribes := [.dragon] } }

/-- 可靠的灯泡 · Faithful Lumi（中立，1 费随从，1/1）

战吼：使一个友方机械获得+1/+1。 / Battlecry: Give a friendly Mech +1/+1.

卡牌 id：`BOT_079`（BOOMSDAY） -/
def faithfulLumi : Card :=
  { name := "可靠的灯泡", cost := 1,
    kind := .minion { atk := 1, hp := 1, tribes := [.mech], battlecry := some (.target (.such .friendlyMinion (.tribe .mech)) [.buff 1 1]) } }

/-- 堕落残阳祭司 · Fallen Sun Cleric（中立，2 费随从，2/1）

战吼：使一个友方随从获得+1/+1。 / Battlecry: Give a friendly minion +1/+1.

卡牌 id：`ICC_094`（ICECROWN）、`CORE_ICC_094`（CORE_HIDDEN） -/
def fallenSunCleric : Card :=
  { name := "堕落残阳祭司", cost := 2,
    kind := .minion { atk := 2, hp := 1, tribes := [.undead], battlecry := some (.target .friendlyMinion [.buff 1 1]) } }

/-- 刀扇 · Fan of Knives（潜行者，2 费法术）

对所有敌方随从造成1点伤害，抽一张牌。 / Deal 1 damage to all enemy minions. Draw a card.

卡牌 id：`CORE_EX1_129`（CORE）、`EX1_129`（LEGACY） -/
def fanOfKnives : Card :=
  { name := "刀扇", cost := 2,
    kind := .spell (.both (.all .enemyMinionsOnly [.damage 1]) (.draw 1)) }

/-- 刀扇 · Fan of Knives（潜行者，3 费法术）

对所有敌方随从造成1点伤害，抽一张牌。 / Deal 1 damage to all enemy minions. Draw a card.

卡牌 id：`VAN_EX1_129`（VANILLA） -/
def fanOfKnives_vanilla : Card :=
  { name := "刀扇", cost := 3,
    kind := .spell (.both (.all .enemyMinionsOnly [.damage 1]) (.draw 1)) }

/-- 炫目火鸟 · Fantastic Firebird（中立，4 费随从，3/5）

风怒 / Windfury

卡牌 id：`DMF_190`（DARKMOON_FAIRE） -/
def fantasticFirebird : Card :=
  { name := "炫目火鸟", cost := 4,
    kind := .minion { atk := 3, hp := 5, windfury := true, tribes := [.elemental, .beast] } }

/-- 恐怖末日守卫 · Fearsome Doomguard（术士，7 费随从，6/8）

卡牌 id：`AT_020`（TGT） -/
def fearsomeDoomguard : Card :=
  { name := "恐怖末日守卫", cost := 7,
    kind := .minion { atk := 6, hp := 8, tribes := [.demon] } }

/-- 邪火药水 · Felfire Potion（术士，6 费法术）

对所有角色造成5点伤害。 / Deal 5 damage to all characters.

卡牌 id：`CFM_094`（GANGS） -/
def felfirePotion : Card :=
  { name := "邪火药水", cost := 6,
    kind := .spell (.all .everyone [.damage 5]) }

/-- 邪能响尾蛇 · Felrattler（恶魔猎手，3 费随从，3/2）

突袭。亡语：对所有敌方随从造成1点伤害。 / Rush Deathrattle: Deal 1 damage to all enemy minions.

卡牌 id：`CORE_WC_701`（CORE）、`WC_701`（THE_BARRENS） -/
def felrattler : Card :=
  { name := "邪能响尾蛇", cost := 3,
    kind := .minion { atk := 3, hp := 2, rush := true, tribes := [.beast], deathrattle := some (.all .enemyMinionsOnly [.damage 1]) } }

/-- 邪魂审判官 · Felsoul Inquisitor（中立，4 费随从，1/6）

嘲讽，吸血 / Lifesteal Taunt

卡牌 id：`GIL_527`（GILNEAS） -/
def felsoulInquisitor : Card :=
  { name := "邪魂审判官", cost := 4,
    kind := .minion { atk := 1, hp := 6, taunt := true, lifesteal := true, tribes := [.demon] } }

/-- 沼泽爬行者 · Fen Creeper（中立，5 费随从，3/6）

嘲讽 / Taunt

卡牌 id：`CS1_069`（EXPERT1）、`VAN_CS1_069`（VANILLA） -/
def fenCreeper : Card :=
  { name := "沼泽爬行者", cost := 5,
    kind := .minion { atk := 3, hp := 6, taunt := true } }

/-- 野性之怒 · Feral Rage（德鲁伊，3 费法术）

抉择：使你的英雄在本回合中获得+4攻击力；或者获得8点护甲值。 / Choose One - Give your hero +4 Attack this turn; or Gain 8 Armor.

卡牌 id：`CORE_OG_047`（CORE）、`OG_047`（OG） -/
def feralRage : Card :=
  { name := "野性之怒", cost := 3,
    kind := .choose (.spell (.all .myHeroOnly [.tempAtk 4])) (.spell (.gainArmor 8)) }

/-- 野性狼魂 · Feral Spirit（萨满祭司，3 费法术）

召唤两只2/3并具有嘲讽的幽灵狼。过载：（1） / Summon two 2/3 Spirit Wolves with Taunt. Overload: (1)

卡牌 id：`EX1_248`（EXPERT1）、`CORE_EX1_248`（CORE_HIDDEN） -/
def feralSpirit : Card :=
  { name := "野性狼魂", cost := 3,
    kind := .spell (.summon 2 Tokens.spiritWolf_2_3_taunt_beastundead false),
    overload := 1 }

/-- 野性狼魂 · Feral Spirit（萨满祭司，3 费法术）

召唤两只2/3并具有嘲讽的幽灵狼。过载：（2） / Summon two 2/3 Spirit Wolves with Taunt. Overload: (2)

卡牌 id：`VAN_EX1_248`（VANILLA） -/
def feralSpirit_vanilla : Card :=
  { name := "野性狼魂", cost := 3,
    kind := .spell (.summon 2 Tokens.spiritWolf_2_3_taunt_noType false),
    overload := 2 }

/-- 恶魔法阵 · Fiendish Circle（术士，3 费法术）

召唤四个1/1的小鬼。 / Summon four 1/1 Imps.

卡牌 id：`GIL_191`（GILNEAS）、`CORE_GIL_191`（CORE_HIDDEN） -/
def fiendishCircle : Card :=
  { name := "恶魔法阵", cost := 3,
    kind := .spell (.summon 4 Tokens.imp false) }

/-- 凶暴猿猴 · Fierce Monkey（战士，3 费随从，3/4）

嘲讽 / Taunt

卡牌 id：`LOE_022`（LOE） -/
def fierceMonkey : Card :=
  { name := "凶暴猿猴", cost := 3,
    kind := .minion { atk := 3, hp := 4, taunt := true, tribes := [.beast] } }

/-- 炽炎战斧 · Fiery War Axe（战士，2 费武器，3/2）

卡牌 id：`CS2_106`（LEGACY）、`VAN_CS2_106`（VANILLA）、`CORE_CS2_106`（CORE_HIDDEN） -/
def fieryWarAxe : Card :=
  { name := "炽炎战斧", cost := 2,
    kind := .weapon { atk := 3, durability := 2 } }

/-- 鱼排斗士 · Filletfighter（潜行者，1 费随从，3/1）

战吼：造成1点伤害。 / Battlecry: Deal 1 damage.

卡牌 id：`TSC_963`（THE_SUNKEN_CITY） -/
def filletfighter : Card :=
  { name := "鱼排斗士", cost := 1,
    kind := .minion { atk := 3, hp := 1, tribes := [.pirate], battlecry := some (.target .character [.damage 1]) } }

/-- 火元素 · Fire Elemental（萨满祭司，6 费随从，6/5）

战吼：造成4点伤害。 / Battlecry: Deal 4 damage.

卡牌 id：`CORE_CS2_042`（CORE）、`CS2_042`（LEGACY） -/
def fireElemental : Card :=
  { name := "火元素", cost := 6,
    kind := .minion { atk := 6, hp := 5, tribes := [.elemental], battlecry := some (.target .character [.damage 4]) } }

/-- 火元素 · Fire Elemental（萨满祭司，6 费随从，6/5）

战吼：造成3点伤害。 / Battlecry: Deal 3 damage.

卡牌 id：`VAN_CS2_042`（VANILLA） -/
def fireElemental_vanilla : Card :=
  { name := "火元素", cost := 6,
    kind := .minion { atk := 6, hp := 5, battlecry := some (.target .character [.damage 3]) } }

/-- 火羽凤凰 · Fire Plume Phoenix（中立，4 费随从，3/4）

战吼：造成3点伤害。 / Battlecry: Deal 3 damage.

卡牌 id：`CORE_UNG_084`（CORE）、`UNG_084`（UNGORO） -/
def firePlumePhoenix : Card :=
  { name := "火羽凤凰", cost := 4,
    kind := .minion { atk := 3, hp := 4, tribes := [.elemental, .beast], battlecry := some (.target .character [.damage 3]) } }

/-- 火球术 · Fireball（法师，4 费法术）

造成6点伤害。 / Deal 6 damage.

卡牌 id：`CORE_CS2_029`（CORE）、`CS2_029`（LEGACY）、`VAN_CS2_029`（VANILLA） -/
def fireball : Card :=
  { name := "火球术", cost := 4,
    kind := .spell (.target .character [.damage 6]) }

/-- 泡沫元素 · Fizzy Elemental（德鲁伊，9 费随从，10/10）

突袭 嘲讽 / Rush Taunt

卡牌 id：`DMF_059`（DARKMOON_FAIRE） -/
def fizzyElemental : Card :=
  { name := "泡沫元素", cost := 9,
    kind := .minion { atk := 10, hp := 10, taunt := true, rush := true, tribes := [.elemental] } }

/-- 擎旗奔行者 · Flag Runner（恶魔猎手，3 费随从，1/6）

每当一个友方随从死亡，便获得+1攻击力。 / Whenever a friendly minion dies, gain +1 Attack.

卡牌 id：`AV_261`（ALTERAC_VALLEY） -/
def flagRunner : Card :=
  { name := "擎旗奔行者", cost := 3,
    kind := .minion { atk := 1, hp := 6, trigger := some { event := .friendlyDies, reaction := .gain 1 0 } } }

/-- 烈焰小鬼 · Flame Imp（术士，1 费随从，3/2）

战吼：对你的英雄造成3点伤害。 / Battlecry: Deal 3 damage to your hero.

卡牌 id：`CORE_EX1_319`（CORE）、`EX1_319`（EXPERT1）、`VAN_EX1_319`（VANILLA） -/
def flameImp : Card :=
  { name := "烈焰小鬼", cost := 1,
    kind := .minion { atk := 3, hp := 2, tribes := [.demon], battlecry := some (.all .myHeroOnly [.damage 3]) } }

/-- 炎枪术 · Flame Lance（法师，5 费法术）

对一个随从造成25点伤害。 / Deal 25 damage to a minion.

卡牌 id：`AT_001`（TGT）、`WON_341`（WONDERS） -/
def flameLance : Card :=
  { name := "炎枪术", cost := 5,
    kind := .spell (.target .minion [.damage 25]) }

/-- 烈焰风暴 · Flamestrike（法师，7 费法术）

对所有敌方随从造成5点伤害。 / Deal 5 damage to all enemy minions.

卡牌 id：`CORE_CS2_032`（CORE）、`CS2_032`（LEGACY） -/
def flamestrike : Card :=
  { name := "烈焰风暴", cost := 7,
    kind := .spell (.all .enemyMinionsOnly [.damage 5]) }

/-- 烈焰风暴 · Flamestrike（法师，7 费法术）

对所有敌方随从造成4点伤害。 / Deal 4 damage to all enemy minions.

卡牌 id：`VAN_CS2_032`（VANILLA） -/
def flamestrike_vanilla : Card :=
  { name := "烈焰风暴", cost := 7,
    kind := .spell (.all .enemyMinionsOnly [.damage 4]) }

/-- 火舌图腾 · Flametongue Totem（萨满祭司，2 费随从，0/3）

相邻的随从拥有+2攻击力。 / Adjacent minions have +2 Attack.

卡牌 id：`EX1_565`（LEGACY）、`VAN_EX1_565`（VANILLA）、`CORE_EX1_565`（CORE_HIDDEN） -/
def flametongueTotem : Card :=
  { name := "火舌图腾", cost := 2,
    kind := .minion { atk := 0, hp := 3, tribes := [.totem], aura := some (.adjacentAtk 2) } }

/-- 投火无面者 · Flamewreathed Faceless（萨满祭司，4 费随从，7/7）

过载：（2） / Overload: (2)

卡牌 id：`OG_024`（OG） -/
def flamewreathedFaceless : Card :=
  { name := "投火无面者", cost := 4,
    kind := .minion { atk := 7, hp := 7 },
    overload := 2 }

/-- 侧翼打击 · Flanking Strike（猎人，4 费法术）

对一个随从造成3点伤害。召唤一只3/3的狼。 / Deal 3 damage to a minion. Summon a 3/3 Wolf.

卡牌 id：`LOOT_077`（LOOTAPALOOZA） -/
def flankingStrike : Card :=
  { name := "侧翼打击", cost := 4,
    kind := .spell (.both (.target .minion [.damage 3]) (.summon 1 Tokens.wolf false)) }

/-- 快速治疗 · Flash Heal（牧师，1 费法术）

恢复5点生命值。 / Restore 5 Health.

卡牌 id：`CORE_AT_055`（CORE）、`AT_055`（TGT） -/
def flashHeal : Card :=
  { name := "快速治疗", cost := 1,
    kind := .spell (.target .character [.heal 5]) }

/-- 圣光闪现 · Flash of Light（圣骑士，2 费法术）

恢复4点生命值。抽一张牌。 / Restore 4 Health. Draw a card.

卡牌 id：`CORE_TRL_307`（CORE）、`TRL_307`（TROLL） -/
def flashOfLight : Card :=
  { name := "圣光闪现", cost := 2,
    kind := .spell (.both (.target .character [.heal 4]) (.draw 1)) }

/-- 腐肉食尸鬼 · Flesheating Ghoul（中立，3 费随从，3/3）

每当一个随从死亡，便获得+1攻击力。 / Whenever a minion dies, gain +1 Attack.

卡牌 id：`tt_004`（EXPERT1）、`CORE_tt_004`（CORE_HIDDEN） -/
def flesheatingGhoul : Card :=
  { name := "腐肉食尸鬼", cost := 3,
    kind := .minion { atk := 3, hp := 3, tribes := [.undead], trigger := some { event := .anyDies, reaction := .gain 1 0 } } }

/-- 腐肉食尸鬼 · Flesheating Ghoul（中立，3 费随从，2/3）

每当一个随从死亡，便获得+1攻击力。 / Whenever a minion dies, gain +1 Attack.

卡牌 id：`VAN_tt_004`（VANILLA） -/
def flesheatingGhoul_vanilla : Card :=
  { name := "腐肉食尸鬼", cost := 3,
    kind := .minion { atk := 2, hp := 3, trigger := some { event := .anyDies, reaction := .gain 1 0 } } }

/-- 飞行器 · Flying Machine（中立，3 费随从，1/4）

风怒 / Windfury

卡牌 id：`GVG_084`（GVG） -/
def flyingMachine : Card :=
  { name := "飞行器", cost := 3,
    kind := .minion { atk := 1, hp := 4, windfury := true, tribes := [.mech] } }

/-- 专注意志 · Focused Will（牧师，1 费法术）

沉默一个随从，然后使其获得+3生命值。 / Silence a minion, then give it +3 Health.

卡牌 id：`CS3_027`（LEGACY）、`CORE_CS3_027`（CORE_HIDDEN） -/
def focusedWill : Card :=
  { name := "专注意志", cost := 1,
    kind := .spell (.target .minion [.silence, .buff 0 3]) }

/-- 为了奎尔萨拉斯！ · For Quel'Thalas!（圣骑士，2 费法术）

使一个友方随从获得+3攻击力。在本回合中，使你的英雄获得+2攻击力。 / Give a friendly minion +3 Attack. Give your hero +2 Attack this turn.

卡牌 id：`RLK_918`（RETURN_OF_THE_LICH_KING） -/
def forQuelthalas : Card :=
  { name := "为了奎尔萨拉斯！", cost := 2,
    kind := .spell (.both (.target .friendlyMinion [.buff 3 0]) (.all .myHeroOnly [.tempAtk 2])) }

/-- 强袭坦克 · Force-Tank MAX（中立，8 费随从，7/7）

圣盾 / Divine Shield

卡牌 id：`GVG_079`（GVG） -/
def forceTankMax : Card :=
  { name := "强袭坦克", cost := 8,
    kind := .minion { atk := 7, hp := 7, divineShield := true, tribes := [.mech] } }

/-- 退役冠军 · Former Champ（中立，5 费随从，1/1）

战吼：召唤一个5/5的赛场新秀。 / Battlecry: Summon a 5/5 Hotshot.

卡牌 id：`TRL_151`（TROLL） -/
def formerChamp : Card :=
  { name := "退役冠军", cost := 5,
    kind := .minion { atk := 1, hp := 1, battlecry := some (.summon 1 Tokens.hotshot false) } }

/-- 疲倦的大一新生 · Frazzled Freshman（牧师，1 费随从，1/4）

卡牌 id：`SCH_137`（SCHOLOMANCE） -/
def frazzledFreshman : Card :=
  { name := "疲倦的大一新生", cost := 1,
    kind := .minion { atk := 1, hp := 4 } }

/-- 热心的酒保 · Friendly Bartender（中立，2 费随从，2/3）

在你的回合结束时，为你的英雄恢复1点生命值。 / At the end of your turn, restore 1 Health to your hero.

卡牌 id：`CFM_654`（GANGS） -/
def friendlyBartender : Card :=
  { name := "热心的酒保", cost := 2,
    kind := .minion { atk := 2, hp := 3, trigger := some { event := .endOfTurn, reaction := .hero true [.heal 1] } } }

/-- 惊恐的仆从 · Frightened Flunky（战士，2 费随从，2/3）

嘲讽，战吼： 发现一张具有嘲讽的随从牌。 / Taunt Battlecry: Discover a Taunt minion.

卡牌 id：`ULD_195`（ULDUM）、`CORE_ULD_195`（CORE_HIDDEN） -/
def frightenedFlunky : Card :=
  { name := "惊恐的仆从", cost := 2,
    kind := .minion { atk := 2, hp := 3, taunt := true },
    discover := some { source := .pool, filter := .tauntMinion } }

/-- 冰冷的雪地狗头人 · Frigid Snobold（中立，4 费随从，2/6）

法术伤害+1 / Spell Damage +1

卡牌 id：`AT_093`（TGT） -/
def frigidSnobold : Card :=
  { name := "冰冷的雪地狗头人", cost := 4,
    kind := .minion { atk := 2, hp := 6, spellDamage := 1 } }

/-- 冰霜元素 · Frost Elemental（中立，6 费随从，5/5）

战吼： 冻结一个角色。 / Battlecry: Freeze a character.

卡牌 id：`EX1_283`（EXPERT1） -/
def frostElemental : Card :=
  { name := "冰霜元素", cost := 6,
    kind := .minion { atk := 5, hp := 5, tribes := [.elemental], battlecry := some (.target .character [.freeze]) } }

/-- 冰霜元素 · Frost Elemental（中立，6 费随从，5/5）

战吼： 冻结一个角色。 / Battlecry: Freeze a character.

卡牌 id：`VAN_EX1_283`（VANILLA） -/
def frostElemental_vanilla : Card :=
  { name := "冰霜元素", cost := 6,
    kind := .minion { atk := 5, hp := 5, battlecry := some (.target .character [.freeze]) } }

/-- 冰霜新星 · Frost Nova（法师，3 费法术）

冻结所有敌方随从。 / Freeze all enemy minions.

卡牌 id：`CS2_026`（LEGACY）、`VAN_CS2_026`（VANILLA） -/
def frostNova : Card :=
  { name := "冰霜新星", cost := 3,
    kind := .spell (.all .enemyMinionsOnly [.freeze]) }

/-- 冰霜震击 · Frost Shock（萨满祭司，1 费法术）

对一个敌方角色造成1点伤害，并使其冻结。 / Deal 1 damage to an enemy character and Freeze it.

卡牌 id：`CS2_037`（LEGACY）、`VAN_CS2_037`（VANILLA） -/
def frostShock : Card :=
  { name := "冰霜震击", cost := 1,
    kind := .spell (.target .enemyCharacter [.damage 1, .freeze]) }

/-- 寒冰箭 · Frostbolt（法师，2 费法术）

对一个角色造成3点伤害，并使其冻结。 / Deal 3 damage to a character and Freeze it.

卡牌 id：`CORE_CS2_024`（CORE）、`CS2_024`（LEGACY）、`VAN_CS2_024`（VANILLA） -/
def frostbolt : Card :=
  { name := "寒冰箭", cost := 2,
    kind := .spell (.target .character [.damage 3, .freeze]) }

/-- 霜狼步兵 · Frostwolf Grunt（中立，2 费随从，2/2）

嘲讽 / Taunt

卡牌 id：`CS2_121`（LEGACY）、`VAN_CS2_121`（VANILLA） -/
def frostwolfGrunt : Card :=
  { name := "霜狼步兵", cost := 2,
    kind := .minion { atk := 2, hp := 2, taunt := true } }

/-- 暴乱狂战士 · Frothing Berserker（战士，3 费随从，2/4）

每当一个随从受到伤害，便获得+1攻击力。 / Whenever a minion takes damage, gain +1 Attack.

卡牌 id：`CORE_EX1_604`（CORE）、`EX1_604`（EXPERT1）、`VAN_EX1_604`（VANILLA） -/
def frothingBerserker : Card :=
  { name := "暴乱狂战士", cost := 3,
    kind := .minion { atk := 2, hp := 4, trigger := some { event := .anyDamaged, reaction := .gain 1 0 } } }

/-- 菌菇附魔师 · Fungal Enchanter（中立，3 费随从，3/3）

战吼：为所有友方角色恢复2点生命值。 / Battlecry: Restore 2 Health to all friendly characters.

卡牌 id：`LOOT_388`（LOOTAPALOOZA） -/
def fungalEnchanter : Card :=
  { name := "菌菇附魔师", cost := 3,
    kind := .minion { atk := 3, hp := 3, battlecry := some (.all .friendlies [.heal 2]) } }

/-- 暴怒的双头巨人 · Furious Ettin（中立，7 费随从，5/9）

嘲讽 / Taunt

卡牌 id：`GIL_120`（GILNEAS） -/
def furiousEttin : Card :=
  { name := "暴怒的双头巨人", cost := 7,
    kind := .minion { atk := 5, hp := 9, taunt := true } }

/-- 加基森拍卖师 · Gadgetzan Auctioneer（中立，7 费随从，4/4）

每当你施放一个法术，抽一张牌。 / Whenever you cast a spell, draw a card.

卡牌 id：`EX1_095`（EXPERT1）、`CORE_EX1_095`（CORE_HIDDEN） -/
def gadgetzanAuctioneer : Card :=
  { name := "加基森拍卖师", cost := 7,
    kind := .minion { atk := 4, hp := 4, trigger := some { event := .castSpell, reaction := .draw 1 } } }

/-- 加基森拍卖师 · Gadgetzan Auctioneer（中立，5 费随从，4/4）

每当你施放一个法术，抽一张牌。 / Whenever you cast a spell, draw a card.

卡牌 id：`VAN_EX1_095`（VANILLA） -/
def gadgetzanAuctioneer_vanilla : Card :=
  { name := "加基森拍卖师", cost := 5,
    kind := .minion { atk := 4, hp := 4, trigger := some { event := .castSpell, reaction := .draw 1 } } }

/-- 加基森名媛 · Gadgetzan Socialite（中立，2 费随从，2/2）

战吼： 恢复2点生命值。 / Battlecry: Restore 2 Health.

卡牌 id：`CFM_659`（GANGS） -/
def gadgetzanSocialite : Card :=
  { name := "加基森名媛", cost := 2,
    kind := .minion { atk := 2, hp := 2, battlecry := some (.target .character [.heal 2]) } }

/-- 幽灵战马 · Ghostly Charger（圣骑士，5 费随从，3/4）

圣盾，突袭 / Divine Shield Rush

卡牌 id：`GIL_545`（GILNEAS） -/
def ghostlyCharger : Card :=
  { name := "幽灵战马", cost := 5,
    kind := .minion { atk := 3, hp := 4, divineShield := true, rush := true, tribes := [.undead, .beast] } }

/-- 鬼魅攻击 · Ghostly Strike（潜行者，1 费法术）

造成1点伤害。连击：抽一张牌。 / Deal 1 damage. Combo: Draw a card.

卡牌 id：`RLK_573`（RETURN_OF_THE_LICH_KING） -/
def ghostlyStrike : Card :=
  { name := "鬼魅攻击", cost := 1,
    kind := .combo (.spell (.target .character [.damage 1])) (.spell (.both (.target .character [.damage 1]) (.draw 1))) }

/-- 巨型乳齿象 · Giant Mastodon（中立，9 费随从，6/12）

嘲讽 / Taunt

卡牌 id：`UNG_071`（UNGORO） -/
def giantMastodon : Card :=
  { name := "巨型乳齿象", cost := 9,
    kind := .minion { atk := 6, hp := 12, taunt := true, tribes := [.beast] } }

/-- 巨型风滚草！ · Giant Tumbleweed!!!（萨满祭司，7 费法术）

对所有随从造成6点伤害。召唤一个6/6的风滚草。 / Deal 6 damage to all minions. Summon a 6/6 Tumbleweed.

卡牌 id：`WW_090`（WILD_WEST） -/
def giantTumbleweed : Card :=
  { name := "巨型风滚草！", cost := 7,
    kind := .spell (.both (.all .allMinions [.damage 6]) (.summon 1 Tokens.tumbleweed false)) }

/-- 巨型黄蜂 · Giant Wasp（中立，3 费随从，2/2）

潜行 剧毒 / Stealth Poisonous

卡牌 id：`UNG_814`（UNGORO） -/
def giantWasp : Card :=
  { name := "巨型黄蜂", cost := 3,
    kind := .minion { atk := 2, hp := 2, poisonous := true, stealth := true, tribes := [.beast] } }

/-- 海地精猎手 · Gilblin Stalker（中立，2 费随从，2/3）

潜行 / Stealth

卡牌 id：`GVG_081`（GVG） -/
def gilblinStalker : Card :=
  { name := "海地精猎手", cost := 2,
    kind := .minion { atk := 2, hp := 3, stealth := true } }

/-- 角斗士的长弓 · Gladiator's Longbow（猎人，7 费武器，5/2）

你的英雄在攻击时免疫。 / Your hero is Immune while attacking.

卡牌 id：`DS1_188`（EXPERT1）、`VAN_DS1_188`（VANILLA） -/
def gladiatorsLongbow : Card :=
  { name := "角斗士的长弓", cost := 7,
    kind := .weapon { atk := 5, durability := 2, immuneAttacking := true } }

/-- 铁齿铜牙 · Gnash（德鲁伊，3 费法术）

使你的英雄获得3点护甲值，并在本回合中获得+3攻击力。 / Give your hero +3 Attack this turn. Gain 3 Armor.

卡牌 id：`ICC_079`（ICECROWN）、`CORE_ICC_079`（CORE_HIDDEN） -/
def gnash : Card :=
  { name := "铁齿铜牙", cost := 3,
    kind := .spell (.both (.all .myHeroOnly [.tempAtk 3]) (.gainArmor 3)) }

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
    kind := .minion { atk := 0, hp := 2, tribes := [.mech], deathrattle := some (.all .enemyHeroOnly [.damage 2]) } }

/-- 淘金客 · Gold Panner（中立，2 费随从，1/2）

在你的回合结束时，抽一张牌。 / At the end of your turn, draw a card.

卡牌 id：`WW_391`（WILD_WEST） -/
def goldPanner : Card :=
  { name := "淘金客", cost := 2,
    kind := .minion { atk := 1, hp := 2, trigger := some { event := .endOfTurn, reaction := .draw 1 } } }

/-- 金甲虫 · Golden Scarab（中立，3 费随从，2/2）

战吼：发现一张法力值消耗为（4）的卡牌。 / Battlecry: Discover a 4-Cost card.

卡牌 id：`ULD_188`（ULDUM） -/
def goldenScarab : Card :=
  { name := "金甲虫", cost := 3,
    kind := .minion { atk := 2, hp := 2, tribes := [.beast] },
    discover := some { source := .pool, filter := (.cost 4) } }

/-- 闪金镇步兵 · Goldshire Footman（中立，1 费随从，1/2）

嘲讽 / Taunt

卡牌 id：`CS1_042`（LEGACY）、`VAN_CS1_042`（VANILLA） -/
def goldshireFootman : Card :=
  { name := "闪金镇步兵", cost := 1,
    kind := .minion { atk := 1, hp := 2, taunt := true } }

/-- 拼接骑士 · Grafted Knight（死亡骑士，2 费随从，3/4）

吸血 / Lifesteal

卡牌 id：`BE_285`（BE） -/
def graftedKnight : Card :=
  { name := "拼接骑士", cost := 2,
    kind := .minion { atk := 3, hp := 4, lifesteal := true } }

/-- 冷酷的死灵法师 · Grim Necromancer（中立，4 费随从，2/4）

战吼：召唤两个1/1的骷髅。 / Battlecry: Summon two 1/1 Skeletons.

卡牌 id：`ICC_026`（ICECROWN）、`CORE_ICC_026`（CORE_HIDDEN） -/
def grimNecromancer : Card :=
  { name := "冷酷的死灵法师", cost := 4,
    kind := .minion { atk := 2, hp := 4, tribes := [.undead], battlecry := some (.summon 2 Tokens.skeleton_1_1_undead false) } }

/-- 残酷集结 · Grim Rally（术士，1 费法术）

消灭一个友方随从。使你的所有随从获得+1/+1。 / Destroy a friendly minion. Give your minions +1/+1.

卡牌 id：`TRL_249`（TROLL） -/
def grimRally : Card :=
  { name := "残酷集结", cost := 1,
    kind := .spell (.both (.target .friendlyMinion [.destroy]) (.all .myMinionsOnly [.buff 1 1])) }

/-- 牺牲魔典 · Grimoire of Sacrifice（术士，1 费法术）

消灭一个友方随从。对所有敌方随从造成2点伤害。 / Destroy a friendly minion. Deal 2 damage to all enemy minions.

卡牌 id：`BAR_910`（THE_BARRENS） -/
def grimoireOfSacrifice : Card :=
  { name := "牺牲魔典", cost := 1,
    kind := .spell (.both (.target .friendlyMinion [.destroy]) (.all .enemyMinionsOnly [.damage 2])) }

/-- 暗鳞先知 · Grimscale Oracle（中立，1 费随从，1/1）

你的其他鱼人拥有+1攻击力。 / Your other Murlocs have +1 Attack.

卡牌 id：`EX1_508`（LEGACY） -/
def grimscaleOracle : Card :=
  { name := "暗鳞先知", cost := 1,
    kind := .minion { atk := 1, hp := 1, tribes := [.murloc], aura := some (.tribeAtk .murloc 1) } }

/-- 功夫大师 · Grook Fu Master（中立，5 费随从，3/5）

风怒 / Windfury

卡牌 id：`CFM_666`（GANGS） -/
def grookFuMaster : Card :=
  { name := "功夫大师", cost := 5,
    kind := .minion { atk := 3, hp := 5, windfury := true } }

/-- 畸变的龙鹰 · Grotesque Dragonhawk（中立，7 费随从，5/5）

风怒 / Windfury

卡牌 id：`OG_152`（OG） -/
def grotesqueDragonhawk : Card :=
  { name := "畸变的龙鹰", cost := 7,
    kind := .minion { atk := 5, hp := 5, windfury := true, tribes := [.beast] } }

/-- 列王守卫 · Guardian of Kings（圣骑士，7 费随从，5/7）

嘲讽，战吼：为你的英雄恢复6点生命值。 / Taunt Battlecry: Restore 6 Health to your hero.

卡牌 id：`CS2_088`（LEGACY）、`CORE_CS2_088`（CORE_HIDDEN） -/
def guardianOfKings : Card :=
  { name := "列王守卫", cost := 7,
    kind := .minion { atk := 5, hp := 7, taunt := true, battlecry := some (.all .myHeroOnly [.heal 6]) } }

/-- 列王守卫 · Guardian of Kings（圣骑士，7 费随从，5/6）

战吼：为你的英雄恢复6点生命值。 / Battlecry: Restore 6 Health to your hero.

卡牌 id：`VAN_CS2_088`（VANILLA） -/
def guardianOfKings_vanilla : Card :=
  { name := "列王守卫", cost := 7,
    kind := .minion { atk := 5, hp := 6, battlecry := some (.all .myHeroOnly [.heal 6]) } }

/-- 古拉巴什狂暴者 · Gurubashi Berserker（中立，5 费随从，2/8）

每当本随从受到伤害，获得+3攻击力。 / Whenever this minion takes damage, gain +3 Attack.

卡牌 id：`EX1_399`（LEGACY）、`CORE_EX1_399`（CORE_HIDDEN） -/
def gurubashiBerserker : Card :=
  { name := "古拉巴什狂暴者", cost := 5,
    kind := .minion { atk := 2, hp := 8, trigger := some { event := .selfDamaged, reaction := .gain 3 0 } } }

/-- 古拉巴什狂暴者 · Gurubashi Berserker（中立，5 费随从，2/7）

每当本随从受到伤害，获得+3攻击力。 / Whenever this minion takes damage, gain +3 Attack.

卡牌 id：`VAN_EX1_399`（VANILLA） -/
def gurubashiBerserker_vanilla : Card :=
  { name := "古拉巴什狂暴者", cost := 5,
    kind := .minion { atk := 2, hp := 7, trigger := some { event := .selfDamaged, reaction := .gain 3 0 } } }

/-- 旋翼机 · Gyrocopter（中立，6 费随从，4/5）

突袭，风怒 / Rush Windfury

卡牌 id：`DRG_061`（DRAGONS） -/
def gyrocopter : Card :=
  { name := "旋翼机", cost := 6,
    kind := .minion { atk := 4, hp := 5, rush := true, windfury := true, tribes := [.mech] } }

/-- 纳鲁之锤 · Hammer of the Naaru（圣骑士，6 费武器，3/3）

战吼：召唤一个6/6并具有嘲讽的神圣元素。 / Battlecry: Summon a 6/6 Holy Elemental with Taunt.

卡牌 id：`DMF_238`（DARKMOON_FAIRE）、`CORE_DMF_238`（CORE_HIDDEN） -/
def hammerOfTheNaaru : Card :=
  { name := "纳鲁之锤", cost := 6,
    kind := .weapon { atk := 3, durability := 3, battlecry := some (.summon 1 Tokens.holyElemental false) } }

/-- 愤怒之锤 · Hammer of Wrath（圣骑士，3 费法术）

造成3点伤害。抽一张牌。 / Deal 3 damage. Draw a card.

卡牌 id：`CORE_CS2_094`（CORE）、`CS2_094`（LEGACY） -/
def hammerOfWrath : Card :=
  { name := "愤怒之锤", cost := 3,
    kind := .spell (.both (.target .character [.damage 3]) (.draw 1)) }

/-- 愤怒之锤 · Hammer of Wrath（圣骑士，4 费法术）

造成3点伤害。抽一张牌。 / Deal 3 damage. Draw a card.

卡牌 id：`VAN_CS2_094`（VANILLA） -/
def hammerOfWrath_vanilla : Card :=
  { name := "愤怒之锤", cost := 4,
    kind := .spell (.both (.target .character [.damage 3]) (.draw 1)) }

/-- 阿达尔之手 · Hand of A'dal（圣骑士，2 费法术）

使一个随从获得+2/+1。抽一张牌。 / Give a minion +2/+1. Draw a card.

卡牌 id：`CORE_BT_292`（CORE）、`BT_292`（BLACK_TEMPLE） -/
def handOfAdal : Card :=
  { name := "阿达尔之手", cost := 2,
    kind := .spell (.both (.target .minion [.buff 2 1]) (.draw 1)) }

/-- 麦田傀儡 · Harvest Golem（中立，3 费随从，2/3）

亡语：召唤一个2/1的损坏的傀儡。 / Deathrattle: Summon a 2/1 Damaged Golem.

卡牌 id：`EX1_556`（EXPERT1）、`VAN_EX1_556`（VANILLA） -/
def harvestGolem : Card :=
  { name := "麦田傀儡", cost := 3,
    kind := .minion { atk := 2, hp := 3, tribes := [.mech], deathrattle := some (.summon 1 Tokens.damagedGolem false) } }

/-- 鬼灵爬行者 · Haunted Creeper（中立，2 费随从，1/2）

亡语：召唤两只1/1的鬼灵蜘蛛。 / Deathrattle: Summon two 1/1 Spectral Spiders.

卡牌 id：`FP1_002`（NAXX） -/
def hauntedCreeper : Card :=
  { name := "鬼灵爬行者", cost := 2,
    kind := .minion { atk := 1, hp := 2, tribes := [.beast], deathrattle := some (.summon 2 Tokens.spectralSpider false) } }

/-- 治疗之触 · Healing Touch（德鲁伊，3 费法术）

恢复8点生命值。 / Restore 8 Health.

卡牌 id：`CS2_007`（LEGACY）、`VAN_CS2_007`（VANILLA） -/
def healingTouch : Card :=
  { name := "治疗之触", cost := 3,
    kind := .spell (.target .character [.heal 8]) }

/-- 乱齿土狼 · Hecklefang Hyena（中立，2 费随从，2/4）

战吼：对你的英雄造成3点伤害。 / Battlecry: Deal 3 damage to your hero.

卡牌 id：`BAR_745`（THE_BARRENS） -/
def hecklefangHyena : Card :=
  { name := "乱齿土狼", cost := 2,
    kind := .minion { atk := 2, hp := 4, tribes := [.beast], battlecry := some (.all .myHeroOnly [.damage 3]) } }

/-- 地狱烈焰 · Hellfire（术士，3 费法术）

对所有角色造成3点伤害。 / Deal 3 damage to ALL characters.

卡牌 id：`CORE_CS2_062`（CORE）、`CS2_062`（LEGACY） -/
def hellfire : Card :=
  { name := "地狱烈焰", cost := 3,
    kind := .spell (.all .everyone [.damage 3]) }

/-- 地狱烈焰 · Hellfire（术士，4 费法术）

对所有角色造成3点伤害。 / Deal 3 damage to ALL characters.

卡牌 id：`VAN_CS2_062`（VANILLA） -/
def hellfire_vanilla : Card :=
  { name := "地狱烈焰", cost := 4,
    kind := .spell (.all .everyone [.damage 3]) }

/-- 赫米特·奈辛瓦里 · Hemet Nesingwary（中立，5 费随从，6/3）

战吼： 消灭一个野兽。 / Battlecry: Destroy a Beast.

卡牌 id：`GVG_120`（GVG） -/
def hemetNesingwary : Card :=
  { name := "赫米特·奈辛瓦里", cost := 5,
    kind := .minion { atk := 6, hp := 3, battlecry := some (.target (.such .minion (.tribe .beast)) [.destroy]) } }

/-- 荆棘帮斗猪 · Hench-Clan Hogsteed（中立，2 费随从，2/1）

突袭，亡语：召唤一个1/1的鱼人。 / Rush Deathrattle: Summon a 1/1 Murloc.

卡牌 id：`DAL_743`（DALARAN） -/
def henchClanHogsteed : Card :=
  { name := "荆棘帮斗猪", cost := 2,
    kind := .minion { atk := 2, hp := 1, rush := true, tribes := [.beast], deathrattle := some (.summon 1 Tokens.murloc false) } }

/-- 荆棘帮箭猪 · Hench-Clan Shadequill（牧师，4 费随从，4/7）

亡语：为敌方英雄恢复5点生命值。 / Deathrattle: Restore 5 Health to the enemy hero.

卡牌 id：`DAL_040`（DALARAN） -/
def henchClanShadequill : Card :=
  { name := "荆棘帮箭猪", cost := 4,
    kind := .minion { atk := 4, hp := 7, tribes := [.quilboar], deathrattle := some (.all .enemyHeroOnly [.heal 5]) } }

/-- 荆棘帮小偷 · Hench-Clan Sneak（中立，3 费随从，3/3）

潜行 / Stealth

卡牌 id：`DAL_090`（DALARAN） -/
def henchClanSneak : Card :=
  { name := "荆棘帮小偷", cost := 3,
    kind := .minion { atk := 3, hp := 3, stealth := true, tribes := [.quilboar] } }

/-- 英勇打击 · Heroic Strike（战士，2 费法术）

在本回合中，使你的英雄获得+4攻击力。 / Give your hero +4 Attack this turn.

卡牌 id：`CS2_105`（LEGACY）、`VAN_CS2_105`（VANILLA） -/
def heroicStrike : Card :=
  { name := "英勇打击", cost := 2,
    kind := .spell (.all .myHeroOnly [.tempAtk 4]) }

/-- 隐藏宝石 · Hidden Gem（牧师、潜行者，2 费随从，2/2）

潜行。在你的回合结束时，为所有友方角色恢复2点生命值。 / Stealth At the end of your turn, restore 2 Health to all friendly characters.

卡牌 id：`DEEP_023`（WILD_WEST） -/
def hiddenGem : Card :=
  { name := "隐藏宝石", cost := 2,
    kind := .minion { atk := 2, hp := 2, stealth := true, tribes := [.elemental], trigger := some { event := .endOfTurn, reaction := .area .friendlies [.heal 2] } } }

/-- 隐秘的智慧 · Hidden Wisdom（圣骑士，1 费法术）

奥秘：当你的对手在一回合中使用三张牌后，抽两张牌。 / Secret: After your opponent plays three cards in a turn, draw 2 cards.

卡牌 id：`GIL_903`（GILNEAS） -/
def hiddenWisdom : Card :=
  { name := "隐秘的智慧", cost := 1,
    kind := .secret { name := "隐秘的智慧", trigger := .thirdCard, action := .effect (.draw 2) } }

/-- 角鹰兽 · Hippogryph（中立，4 费随从，2/6）

突袭 嘲讽 / Rush Taunt

卡牌 id：`DRG_065`（DRAGONS） -/
def hippogryph : Card :=
  { name := "角鹰兽", cost := 4,
    kind := .minion { atk := 2, hp := 6, taunt := true, rush := true, tribes := [.beast] } }

/-- 重装佣兵 · Hired Gun（中立，3 费随从，4/3）

嘲讽 / Taunt

卡牌 id：`CFM_653`（GANGS） -/
def hiredGun : Card :=
  { name := "重装佣兵", cost := 3,
    kind := .minion { atk := 4, hp := 3, taunt := true } }

/-- 霍格 · Hogger（中立，6 费随从，4/4）

在你的回合结束时，召唤一个2/2并具有嘲讽的豺狼人。 / At the end of your turn, summon a 2/2 Gnoll with Taunt.

卡牌 id：`NEW1_040`（EXPERT1）、`VAN_NEW1_040`（VANILLA） -/
def hogger : Card :=
  { name := "霍格", cost := 6,
    kind := .minion { atk := 4, hp := 4, trigger := some { event := .endOfTurn, reaction := .summon 1 Tokens.gnoll } } }

/-- 艾尔文灾星霍格 · Hogger, Doom of Elwynn（中立，7 费随从，6/6）

每当本随从受到伤害，召唤一个2/2并具有嘲讽的豺狼人。 / Whenever this minion takes damage, summon a 2/2 Gnoll with Taunt.

卡牌 id：`OG_318`（OG） -/
def hoggerDoomOfElwynn : Card :=
  { name := "艾尔文灾星霍格", cost := 7,
    kind := .minion { atk := 6, hp := 6, trigger := some { event := .selfDamaged, reaction := .summon 1 Tokens.gnoll } } }

/-- 神圣之火 · Holy Fire（牧师，6 费法术）

造成5点伤害。为你的英雄恢复5点生命值。 / Deal 5 damage. Restore 5 Health to your hero.

卡牌 id：`EX1_624`（EXPERT1）、`VAN_EX1_624`（VANILLA） -/
def holyFire : Card :=
  { name := "神圣之火", cost := 6,
    kind := .spell (.both (.target .character [.damage 5]) (.all .myHeroOnly [.heal 5])) }

/-- 圣光术 · Holy Light（圣骑士，2 费法术）

为你的英雄恢复8点生命值。 / Restore 8 Health to your hero.

卡牌 id：`CS2_089`（LEGACY）、`CORE_CS2_089`（CORE_HIDDEN） -/
def holyLight : Card :=
  { name := "圣光术", cost := 2,
    kind := .spell (.all .myHeroOnly [.heal 8]) }

/-- 圣光术 · Holy Light（圣骑士，2 费法术）

恢复6点生命值。 / Restore 6 Health.

卡牌 id：`VAN_CS2_089`（VANILLA） -/
def holyLight_vanilla : Card :=
  { name := "圣光术", cost := 2,
    kind := .spell (.target .character [.heal 6]) }

/-- 神圣新星 · Holy Nova（牧师，3 费法术）

对所有敌方随从造成2点伤害，为所有友方角色恢复2点生命值。 / Deal 2 damage to all enemy minions. Restore 2 Health to all friendly characters.

卡牌 id：`CORE_CS1_112`（CORE）、`CS1_112`（LEGACY） -/
def holyNova : Card :=
  { name := "神圣新星", cost := 3,
    kind := .spell (.both (.all .enemyMinionsOnly [.damage 2]) (.all .friendlies [.heal 2])) }

/-- 神圣新星 · Holy Nova（牧师，5 费法术）

对所有敌人造成2点伤害，为所有友方角色恢复2点生命值。 / Deal 2 damage to all enemies. Restore 2 Health to all friendly characters.

卡牌 id：`VAN_CS1_112`（VANILLA） -/
def holyNova_vanilla : Card :=
  { name := "神圣新星", cost := 5,
    kind := .spell (.both (.all .enemies [.damage 2]) (.all .friendlies [.heal 2])) }

/-- 神圣涟漪 · Holy Ripple（牧师，2 费法术）

对所有敌人造成1点伤害，为所有友方角色恢复1点生命值。 / Deal 1 damage to all enemies. Restore 1 Health to all friendly characters.

卡牌 id：`ULD_272`（ULDUM） -/
def holyRipple : Card :=
  { name := "神圣涟漪", cost := 2,
    kind := .spell (.both (.all .enemies [.damage 1]) (.all .friendlies [.heal 1])) }

/-- 神圣惩击 · Holy Smite（牧师，1 费法术）

对一个随从造成3点伤害。 / Deal 3 damage to a minion.

卡牌 id：`CORE_CS1_130`（CORE）、`CS1_130`（LEGACY） -/
def holySmite : Card :=
  { name := "神圣惩击", cost := 1,
    kind := .spell (.target .minion [.damage 3]) }

/-- 神圣惩击 · Holy Smite（牧师，1 费法术）

造成2点伤害。 / Deal 2 damage.

卡牌 id：`VAN_CS1_130`（VANILLA） -/
def holySmite_vanilla : Card :=
  { name := "神圣惩击", cost := 1,
    kind := .spell (.target .character [.damage 2]) }

/-- 钩镰弯刀 · Hooked Scimitar（潜行者，3 费武器，2/2）

连击：获得+2攻击力。 / Combo: Gain +2 Attack.

卡牌 id：`ULD_285`（ULDUM） -/
def hookedScimitar : Card :=
  { name := "钩镰弯刀", cost := 3,
    kind := .combo (.weapon { atk := 2, durability := 2 }) (.weapon { atk := 4, durability := 2 }) }

/-- 温泉守卫 · Hot Spring Guardian（萨满祭司，3 费随从，2/4）

嘲讽，战吼： 恢复3点生命值。 / Taunt Battlecry: Restore 3 Health.

卡牌 id：`UNG_938`（UNGORO） -/
def hotSpringGuardian : Card :=
  { name := "温泉守卫", cost := 3,
    kind := .minion { atk := 2, hp := 4, taunt := true, tribes := [.elemental], battlecry := some (.target .character [.heal 3]) } }

/-- 寒冰护体 · Ice Barrier（法师，3 费法术）

奥秘：当你的英雄受到攻击时，获得8点护甲值。 / Secret: When your hero is attacked, gain 8 Armor.

卡牌 id：`CORE_EX1_289`（CORE）、`EX1_289`（EXPERT1）、`VAN_EX1_289`（VANILLA） -/
def iceBarrier : Card :=
  { name := "寒冰护体", cost := 3,
    kind := .secret { name := "寒冰护体", trigger := .heroAttacked, action := .effect (.gainArmor 8) } }

/-- 寒冰屏障 · Ice Block（法师，3 费法术）

奥秘：当你的英雄将要承受致命伤害时，防止这些伤害，并使其在本回合中免疫。 / Secret: When your hero takes fatal damage, prevent it and become Immune this turn.

卡牌 id：`EX1_295`（EXPERT1）、`VAN_EX1_295`（VANILLA） -/
def iceBlock : Card :=
  { name := "寒冰屏障", cost := 3,
    kind := .secret { name := "寒冰屏障", trigger := .fatalDamage, action := .preventFatal } }

/-- 冰霜暴怒者 · Ice Rager（中立，3 费随从，5/2）

卡牌 id：`AT_092`（TGT）、`CORE_AT_092`（CORE_HIDDEN） -/
def iceRager : Card :=
  { name := "冰霜暴怒者", cost := 3,
    kind := .minion { atk := 5, hp := 2, tribes := [.elemental] } }

/-- 冰冷触摸 · Icy Touch（死亡骑士，1 费法术）

对一个敌人造成2点伤害，并使其冻结。 / Deal 2 damage to an enemy and Freeze it.

卡牌 id：`RLK_038`（PATH_OF_ARTHAS） -/
def icyTouch : Card :=
  { name := "冰冷触摸", cost := 1,
    kind := .spell (.target .enemyCharacter [.damage 2, .freeze]) }

/-- 小鬼首领 · Imp Gang Boss（术士，3 费随从，2/4）

每当本随从受到伤害，召唤一个1/1的小鬼。 / Whenever this minion takes damage, summon a 1/1 Imp.

卡牌 id：`BRM_006`（BRM）、`CORE_BRM_006`（CORE_HIDDEN） -/
def impGangBoss : Card :=
  { name := "小鬼首领", cost := 3,
    kind := .minion { atk := 2, hp := 4, tribes := [.demon], trigger := some { event := .selfDamaged, reaction := .summon 1 Tokens.imp } } }

/-- 被感染的农夫 · Infected Peasant（中立，2 费随从，2/1）

亡语：召唤一个2/2的亡灵农夫。 / Deathrattle: Summon a 2/2 Undead Peasant.

卡牌 id：`RLK_070`（RETURN_OF_THE_LICH_KING） -/
def infectedPeasant : Card :=
  { name := "被感染的农夫", cost := 2,
    kind := .minion { atk := 2, hp := 1, deathrattle := some (.summon 1 Tokens.undeadPeasant false) } }

/-- 被感染的牛头人 · Infested Tauren（中立，4 费随从，2/3）

嘲讽 亡语：召唤一个2/2的泥浆怪。 / Taunt Deathrattle: Summon a 2/2 Slime.

卡牌 id：`OG_249`（OG） -/
def infestedTauren : Card :=
  { name := "被感染的牛头人", cost := 4,
    kind := .minion { atk := 2, hp := 3, taunt := true, deathrattle := some (.summon 1 Tokens.slime false) } }

/-- 寄生恶狼 · Infested Wolf（猎人，4 费随从，3/3）

亡语：召唤两只1/1的蜘蛛。 / Deathrattle: Summon two 1/1 Spiders.

卡牌 id：`OG_216`（OG） -/
def infestedWolf : Card :=
  { name := "寄生恶狼", cost := 4,
    kind := .minion { atk := 3, hp := 3, tribes := [.beast], deathrattle := some (.summon 2 Tokens.spider false) } }

/-- 心中的恶魔 · Inner Demon（恶魔猎手，8 费法术）

在本回合中，使你的英雄获得+8攻击力。 / Give your hero +8 Attack this turn.

卡牌 id：`BT_512`（LEGACY） -/
def innerDemon : Card :=
  { name := "心中的恶魔", cost := 8,
    kind := .spell (.all .myHeroOnly [.tempAtk 8]) }

/-- 激活 · Innervate（德鲁伊，0 费法术）

在本回合中，获得一个法力水晶。 / Gain 1 Mana Crystal this turn only.

卡牌 id：`CORE_EX1_169`（CORE）、`EX1_169`（LEGACY） -/
def innervate : Card :=
  { name := "激活", cost := 0,
    kind := .spell (.gainMana 1) }

/-- 激活 · Innervate（德鲁伊，0 费法术）

在本回合中，获得两个法力水晶。 / Gain 2 Mana Crystals this turn only.

卡牌 id：`VAN_EX1_169`（VANILLA） -/
def innervate_vanilla : Card :=
  { name := "激活", cost := 0,
    kind := .spell (.gainMana 2) }

/-- 铜皮铁甲 · Iron Hide（战士，1 费法术）

获得5点护甲值。 / Gain 5 Armor.

卡牌 id：`UNG_923`（UNGORO） -/
def ironHide : Card :=
  { name := "铜皮铁甲", cost := 1,
    kind := .spell (.gainArmor 5) }

/-- 埃隆巴克保护者 · Ironbark Protector（德鲁伊，8 费随从，8/8）

嘲讽 / Taunt

卡牌 id：`CS2_232`（LEGACY）、`VAN_CS2_232`（VANILLA） -/
def ironbarkProtector : Card :=
  { name := "埃隆巴克保护者", cost := 8,
    kind := .minion { atk := 8, hp := 8, taunt := true } }

/-- 铁喙猫头鹰 · Ironbeak Owl（中立，3 费随从，2/1）

战吼： 沉默一个随从。 / Battlecry: Silence a minion.

卡牌 id：`CS2_203`（EXPERT1）、`CORE_CS2_203`（CORE_HIDDEN） -/
def ironbeakOwl : Card :=
  { name := "铁喙猫头鹰", cost := 3,
    kind := .minion { atk := 2, hp := 1, tribes := [.beast], battlecry := some (.target .minion [.silence]) } }

/-- 铁喙猫头鹰 · Ironbeak Owl（中立，2 费随从，2/1）

战吼： 沉默一个随从。 / Battlecry: Silence a minion.

卡牌 id：`VAN_CS2_203`（VANILLA） -/
def ironbeakOwl_vanilla : Card :=
  { name := "铁喙猫头鹰", cost := 2,
    kind := .minion { atk := 2, hp := 1, tribes := [.beast], battlecry := some (.target .minion [.silence]) } }

/-- 铁炉堡火枪手 · Ironforge Rifleman（中立，3 费随从，2/2）

战吼：造成1点伤害。 / Battlecry: Deal 1 damage.

卡牌 id：`CS2_141`（LEGACY）、`VAN_CS2_141`（VANILLA） -/
def ironforgeRifleman : Card :=
  { name := "铁炉堡火枪手", cost := 3,
    kind := .minion { atk := 2, hp := 2, battlecry := some (.target .character [.damage 1]) } }

/-- 铁鬃灰熊 · Ironfur Grizzly（中立，3 费随从，3/3）

嘲讽 / Taunt

卡牌 id：`CS2_125`（LEGACY）、`VAN_CS2_125`（VANILLA） -/
def ironfurGrizzly : Card :=
  { name := "铁鬃灰熊", cost := 3,
    kind := .minion { atk := 3, hp := 3, taunt := true, tribes := [.beast] } }

/-- 宝石甲虫 · Jeweled Scarab（中立，2 费随从，1/1）

战吼：发现一张法力值消耗为（3）的卡牌。 / Battlecry: Discover a 3-Cost card.

卡牌 id：`LOE_029`（LOE） -/
def jeweledScarab : Card :=
  { name := "宝石甲虫", cost := 2,
    kind := .minion { atk := 1, hp := 1, tribes := [.beast] },
    discover := some { source := .pool, filter := (.cost 3) } }

/-- 锦鱼人水语者 · Jinyu Waterspeaker（萨满祭司，4 费随从，4/6）

战吼：恢复6点生命值。过载：（1） / Battlecry: Restore 6 Health. Overload: (1)

卡牌 id：`CFM_061`（GANGS）、`CORE_CFM_061`（CORE_HIDDEN） -/
def jinyuWaterspeaker : Card :=
  { name := "锦鱼人水语者", cost := 4,
    kind := .minion { atk := 4, hp := 6, battlecry := some (.target .character [.heal 6]) },
    overload := 1 }

/-- 踏实的大三学姐 · Judicious Junior（圣骑士，6 费随从，4/9）

吸血 / Lifesteal

卡牌 id：`SCH_712`（SCHOLOMANCE） -/
def judiciousJunior : Card :=
  { name := "踏实的大三学姐", cost := 6,
    kind := .minion { atk := 4, hp := 9, lifesteal := true } }

/-- 丛林猎豹 · Jungle Panther（中立，3 费随从，4/2）

潜行 / Stealth

卡牌 id：`EX1_017`（EXPERT1）、`VAN_EX1_017`（VANILLA）、`CORE_EX1_017`（CORE_HIDDEN） -/
def junglePanther : Card :=
  { name := "丛林猎豹", cost := 3,
    kind := .minion { atk := 4, hp := 2, stealth := true, tribes := [.beast] } }

/-- 暗金教窃歌者 · Kabal Songstealer（牧师，5 费随从，5/5）

战吼： 沉默一个随从。 / Battlecry: Silence a minion.

卡牌 id：`CFM_657`（GANGS） -/
def kabalSongstealer : Card :=
  { name := "暗金教窃歌者", cost := 5,
    kind := .minion { atk := 5, hp := 5, battlecry := some (.target .minion [.silence]) } }

/-- 暗金教鸦人祭司 · Kabal Talonpriest（牧师，3 费随从，3/4）

战吼：使一个友方随从获得+3生命值。 / Battlecry: Give a friendly minion +3 Health.

卡牌 id：`CFM_626`（GANGS） -/
def kabalTalonpriest : Card :=
  { name := "暗金教鸦人祭司", cost := 3,
    kind := .minion { atk := 3, hp := 4, battlecry := some (.target .friendlyMinion [.buff 0 3]) } }

/-- 丛林守护者 · Keeper of the Grove（德鲁伊，4 费随从，2/4）

抉择：造成2点伤害；或者沉默一个随从。 / Choose One - Deal 2 damage; or Silence a minion.

卡牌 id：`EX1_166`（EXPERT1）、`VAN_EX1_166`（VANILLA） -/
def keeperOfTheGrove : Card :=
  { name := "丛林守护者", cost := 4,
    kind := .choose (.minion { atk := 2, hp := 4, battlecry := some (.target .character [.damage 2]) }) (.minion { atk := 2, hp := 4, battlecry := some (.target .minion [.silence]) }) }

/-- 卡塔图防御者 · Khartut Defender（中立，6 费随从，3/4）

嘲讽，复生。亡语：为你的英雄恢复3点生命值。 / Taunt, Reborn Deathrattle: Restore 3 Health to your hero.

卡牌 id：`ULD_208`（ULDUM） -/
def khartutDefender : Card :=
  { name := "卡塔图防御者", cost := 6,
    kind := .minion { atk := 3, hp := 4, taunt := true, reborn := true, tribes := [.undead], deathrattle := some (.all .myHeroOnly [.heal 3]) } }

/-- 慈祥的外婆 · Kindly Grandmother（猎人，2 费随从，1/1）

亡语：召唤一只3/2的大灰狼。 / Deathrattle: Summon a 3/2 Big Bad Wolf.

卡牌 id：`KAR_005`（KARA） -/
def kindlyGrandmother : Card :=
  { name := "慈祥的外婆", cost := 2,
    kind := .minion { atk := 1, hp := 1, tribes := [.beast], deathrattle := some (.summon 1 Tokens.bigBadWolf false) } }

/-- 暴龙王克鲁什 · King Krush（猎人，9 费随从，8/8）

冲锋 / Charge

卡牌 id：`EX1_543`（EXPERT1）、`VAN_EX1_543`（VANILLA）、`CORE_EX1_543`（CORE_HIDDEN） -/
def kingKrush : Card :=
  { name := "暴龙王克鲁什", cost := 9,
    kind := .minion { atk := 8, hp := 8, charge := true, tribes := [.beast] } }

/-- 小刀商贩 · Knife Vendor（中立，4 费随从，3/4）

战吼：对每个英雄造成4点伤害。 / Battlecry: Deal 4 damage to each hero.

卡牌 id：`DMF_066`（DARKMOON_FAIRE） -/
def knifeVendor : Card :=
  { name := "小刀商贩", cost := 4,
    kind := .minion { atk := 3, hp := 4, battlecry := some (.all .heroes [.damage 4]) } }

/-- 狗头人地卜师 · Kobold Geomancer（中立，2 费随从，2/2）

法术伤害+1 / Spell Damage +1

卡牌 id：`CS2_142`（LEGACY）、`VAN_CS2_142`（VANILLA）、`CORE_CS2_142`（CORE_HIDDEN） -/
def koboldGeomancer : Card :=
  { name := "狗头人地卜师", cost := 2,
    kind := .minion { atk := 2, hp := 2, spellDamage := 1 } }

/-- 狗头人图书管理员 · Kobold Librarian（术士，1 费随从，2/1）

战吼： 抽一张牌。对你的英雄造成2点伤害。 / Battlecry: Draw a card. Deal 2 damage to your hero.

卡牌 id：`LOOT_014`（LOOTAPALOOZA） -/
def koboldLibrarian : Card :=
  { name := "狗头人图书管理员", cost := 1,
    kind := .minion { atk := 2, hp := 1, battlecry := some (.both (.draw 1) (.all .myHeroOnly [.damage 2])) } }

/-- 狗头人沙漠步兵 · Kobold Sandtrooper（中立，2 费随从，2/1）

亡语：对敌方英雄造成3点伤害。 / Deathrattle: Deal 3 damage to the enemy hero.

卡牌 id：`ULD_184`（ULDUM） -/
def koboldSandtrooper : Card :=
  { name := "狗头人沙漠步兵", cost := 2,
    kind := .minion { atk := 2, hp := 1, deathrattle := some (.all .enemyHeroOnly [.damage 3]) } }

/-- 库卡隆精英卫士 · Kor'kron Elite（战士，4 费随从，4/3）

冲锋 / Charge

卡牌 id：`NEW1_011`（LEGACY）、`VAN_NEW1_011`（VANILLA） -/
def korkronElite : Card :=
  { name := "库卡隆精英卫士", cost := 4,
    kind := .minion { atk := 4, hp := 3, charge := true } }

/-- 库尔提拉斯教士 · Kul Tiran Chaplain（牧师，2 费随从，2/3）

战吼：使一个友方随从获得+2生命值。 / Battlecry: Give a friendly minion +2 Health.

卡牌 id：`EX1_195`（LEGACY）、`CORE_EX1_195`（CORE_HIDDEN） -/
def kulTiranChaplain : Card :=
  { name := "库尔提拉斯教士", cost := 2,
    kind := .minion { atk := 2, hp := 3, battlecry := some (.target .friendlyMinion [.buff 0 2]) } }

/-- 研究伙伴 · Lab Partner（法师，1 费随从，1/3）

法术伤害+1 / Spell Damage +1

卡牌 id：`SCH_310`（SCHOLOMANCE） -/
def labPartner : Card :=
  { name := "研究伙伴", cost := 1,
    kind := .minion { atk := 1, hp := 3, spellDamage := 1 } }

/-- 持枪侍从 · Lance Carrier（中立，2 费随从，1/2）

战吼：使一个友方随从获得+2攻击力。 / Battlecry: Give a friendly minion +2 Attack.

卡牌 id：`AT_084`（TGT） -/
def lanceCarrier : Card :=
  { name := "持枪侍从", cost := 2,
    kind := .minion { atk := 1, hp := 2, battlecry := some (.target .friendlyMinion [.buff 2 0]) } }

/-- 熔岩爆裂 · Lava Burst（萨满祭司，3 费法术）

造成5点伤害，过载：（2） / Deal 5 damage. Overload: (2)

卡牌 id：`EX1_241`（EXPERT1）、`VAN_EX1_241`（VANILLA） -/
def lavaBurst : Card :=
  { name := "熔岩爆裂", cost := 3,
    kind := .spell (.target .character [.damage 5]),
    overload := 2 }

/-- 圣疗术 · Lay on Hands（圣骑士，6 费法术）

恢复8点生命值，抽三张牌。 / Restore 8 Health. Draw 3 cards.

卡牌 id：`EX1_354`（EXPERT1）、`WON_048`（WONDERS） -/
def layOnHands : Card :=
  { name := "圣疗术", cost := 6,
    kind := .spell (.both (.target .character [.heal 8]) (.draw 3)) }

/-- 圣疗术 · Lay on Hands（圣骑士，8 费法术）

恢复8点生命值，抽三张牌。 / Restore 8 Health. Draw 3 cards.

卡牌 id：`VAN_EX1_354`（VANILLA） -/
def layOnHands_vanilla : Card :=
  { name := "圣疗术", cost := 8,
    kind := .spell (.both (.target .character [.heal 8]) (.draw 3)) }

/-- 火车王里诺艾 · Leeroy Jenkins（中立，5 费随从，6/2）

冲锋，战吼： 为你的对手召唤两条1/1的雏龙。 / Charge. Battlecry: Summon two 1/1 Whelps for your opponent.

卡牌 id：`EX1_116`（EXPERT1）、`CORE_EX1_116`（CORE_HIDDEN） -/
def leeroyJenkins : Card :=
  { name := "火车王里诺艾", cost := 5,
    kind := .minion { atk := 6, hp := 2, charge := true, battlecry := some (.summon 2 Tokens.whelp_1_1_dragon true) } }

/-- 火车王里诺艾 · Leeroy Jenkins（中立，4 费随从，6/2）

冲锋，战吼： 为你的对手召唤两条1/1的雏龙。 / Charge. Battlecry: Summon two 1/1 Whelps for your opponent.

卡牌 id：`VAN_EX1_116`（VANILLA） -/
def leeroyJenkins_vanilla : Card :=
  { name := "火车王里诺艾", cost := 4,
    kind := .minion { atk := 6, hp := 2, charge := true, battlecry := some (.summon 2 Tokens.whelp_1_1_dragon true) } }

/-- 麻风侏儒 · Leper Gnome（中立，1 费随从，2/1）

亡语：对敌方英雄造成2点伤害。 / Deathrattle: Deal 2 damage to the enemy hero.

卡牌 id：`EX1_029`（EXPERT1）、`VAN_EX1_029`（VANILLA） -/
def leperGnome : Card :=
  { name := "麻风侏儒", cost := 1,
    kind := .minion { atk := 2, hp := 1, deathrattle := some (.all .enemyHeroOnly [.damage 2]) } }

/-- 吸血蚊 · Lifedrinker（中立，4 费随从，3/3）

战吼：对敌方英雄造成3点伤害。为你的英雄恢复3点生命值。 / Battlecry: Deal 3 damage to the enemy hero. Restore 3 Health to your hero.

卡牌 id：`CORE_GIL_622`（CORE）、`GIL_622`（GILNEAS） -/
def lifedrinker : Card :=
  { name := "吸血蚊", cost := 4,
    kind := .minion { atk := 3, hp := 3, tribes := [.beast], battlecry := some (.both (.all .enemyHeroOnly [.damage 3]) (.all .myHeroOnly [.heal 3])) } }

/-- 闪电箭 · Lightning Bolt（萨满祭司，1 费法术）

造成3点伤害，过载：（1） / Deal 3 damage. Overload: (1)

卡牌 id：`CORE_EX1_238`（CORE）、`EX1_238`（EXPERT1）、`VAN_EX1_238`（VANILLA） -/
def lightningBolt : Card :=
  { name := "闪电箭", cost := 1,
    kind := .spell (.target .character [.damage 3]),
    overload := 1 }

/-- 闪电风暴 · Lightning Storm（萨满祭司，3 费法术）

对所有敌方随从造成3点伤害，过载：（1） / Deal 3 damage to all enemy minions. Overload: (1)

卡牌 id：`CORE_EX1_259`（CORE）、`EX1_259`（EXPERT1） -/
def lightningStorm : Card :=
  { name := "闪电风暴", cost := 3,
    kind := .spell (.all .enemyMinionsOnly [.damage 3]),
    overload := 1 }

/-- 圣光的正义 · Light's Justice（圣骑士，1 费武器，1/4）

卡牌 id：`CS2_091`（LEGACY）、`VAN_CS2_091`（VANILLA） -/
def lightsJustice : Card :=
  { name := "圣光的正义", cost := 1,
    kind := .weapon { atk := 1, durability := 4 } }

/-- 光沐元素 · Lightshower Elemental（牧师，6 费随从，6/6）

嘲讽。亡语：为所有友方角色恢复8点生命值。 / Taunt Deathrattle: Restore 8 Health to all friendly characters.

卡牌 id：`CORE_BAR_310`（CORE）、`BAR_310`（THE_BARRENS） -/
def lightshowerElemental : Card :=
  { name := "光沐元素", cost := 6,
    kind := .minion { atk := 6, hp := 6, taunt := true, tribes := [.elemental], deathrattle := some (.all .friendlies [.heal 8]) } }

/-- 圣光护卫者 · Lightwarden（中立，1 费随从，1/2）

每当一个角色获得治疗，便获得+2攻击力。 / Whenever a character is healed, gain +2 Attack.

卡牌 id：`EX1_001`（EXPERT1） -/
def lightwarden : Card :=
  { name := "圣光护卫者", cost := 1,
    kind := .minion { atk := 1, hp := 2, tribes := [.draenei], trigger := some { event := .characterHealed, reaction := .gain 2 0 } } }

/-- 圣光护卫者 · Lightwarden（中立，1 费随从，1/2）

每当一个角色获得治疗，便获得+2攻击力。 / Whenever a character is healed, gain +2 Attack.

卡牌 id：`VAN_EX1_001`（VANILLA） -/
def lightwarden_vanilla : Card :=
  { name := "圣光护卫者", cost := 1,
    kind := .minion { atk := 1, hp := 2, trigger := some { event := .characterHealed, reaction := .gain 2 0 } } }

/-- 活化纪念碑 · Living Monument（中立，10 费随从，10/10）

嘲讽 / Taunt

卡牌 id：`ULD_193`（ULDUM） -/
def livingMonument : Card :=
  { name := "活化纪念碑", cost := 10,
    kind := .minion { atk := 10, hp := 10, taunt := true } }

/-- 活体根须 · Living Roots（德鲁伊，1 费法术）

抉择：造成2点伤害；或者召唤两个1/1的树苗。 / Choose One - Deal 2 damage; or Summon two 1/1 Saplings.

卡牌 id：`CORE_AT_037`（CORE）、`AT_037`（TGT） -/
def livingRoots : Card :=
  { name := "活体根须", cost := 1,
    kind := .choose (.spell (.target .character [.damage 2])) (.spell (.summon 2 Tokens.sapling false)) }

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

/-- 迷失的幽魂 · Lost Spirit（中立，2 费随从，1/1）

亡语：使你的所有随从获得+1攻击力。 / Deathrattle: Give your minions +1 Attack.

卡牌 id：`GIL_513`（GILNEAS） -/
def lostSpirit : Card :=
  { name := "迷失的幽魂", cost := 2,
    kind := .minion { atk := 1, hp := 1, tribes := [.undead], deathrattle := some (.all .myMinionsOnly [.buff 1 0]) } }

/-- 迷失的陆行鸟 · Lost Tallstrider（中立，4 费随从，5/4）

卡牌 id：`GVG_071`（GVG） -/
def lostTallstrider : Card :=
  { name := "迷失的陆行鸟", cost := 4,
    kind := .minion { atk := 5, hp := 4, tribes := [.beast] } }

/-- 迈克斯纳 · Maexxna（中立，6 费随从，2/8）

剧毒 / Poisonous

卡牌 id：`FP1_010`（NAXX） -/
def maexxna : Card :=
  { name := "迈克斯纳", cost := 6,
    kind := .minion { atk := 2, hp := 8, poisonous := true, tribes := [.beast] } }

/-- 岩浆暴怒者 · Magma Rager（中立，3 费随从，5/1）

卡牌 id：`CS2_118`（LEGACY） -/
def magmaRager : Card :=
  { name := "岩浆暴怒者", cost := 3,
    kind := .minion { atk := 5, hp := 1, tribes := [.elemental] } }

/-- 岩浆暴怒者 · Magma Rager（中立，3 费随从，5/1）

卡牌 id：`VAN_CS2_118`（VANILLA） -/
def magmaRager_vanilla : Card :=
  { name := "岩浆暴怒者", cost := 3,
    kind := .minion { atk := 5, hp := 1 } }

/-- 魔瘾者 · Mana Addict（中立，2 费随从，1/3）

在本回合中，每当你施放一个法术，便获得+2攻击力。 / Whenever you cast a spell, gain +2 Attack this turn.

卡牌 id：`EX1_055`（EXPERT1）、`VAN_EX1_055`（VANILLA） -/
def manaAddict : Card :=
  { name := "魔瘾者", cost := 2,
    kind := .minion { atk := 1, hp := 3, trigger := some { event := .castSpell, reaction := .gainTemp 2 } } }

/-- 法力之池 · Mana Reservoir（中立，2 费随从，0/6）

法术伤害+1 / Spell Damage +1

卡牌 id：`DAL_748`（DALARAN） -/
def manaReservoir : Card :=
  { name := "法力之池", cost := 2,
    kind := .minion { atk := 0, hp := 6, spellDamage := 1, tribes := [.elemental] } }

/-- 法力之潮图腾 · Mana Tide Totem（萨满祭司，3 费随从，0/3）

在你的回合结束时，抽一张牌。 / At the end of your turn, draw a card.

卡牌 id：`EX1_575`（EXPERT1）、`VAN_EX1_575`（VANILLA）、`CORE_EX1_575`（CORE_HIDDEN） -/
def manaTideTotem : Card :=
  { name := "法力之潮图腾", cost := 3,
    kind := .minion { atk := 0, hp := 3, tribes := [.totem], trigger := some { event := .endOfTurn, reaction := .draw 1 } } }

/-- 法力浮龙 · Mana Wyrm（法师，1 费随从，1/3）

每当你施放一个法术，便获得+1攻击力。 / Whenever you cast a spell, gain +1 Attack.

卡牌 id：`NEW1_012`（EXPERT1）、`VAN_NEW1_012`（VANILLA）、`WON_031`（WONDERS） -/
def manaWyrm : Card :=
  { name := "法力浮龙", cost := 1,
    kind := .minion { atk := 1, hp := 3, trigger := some { event := .castSpell, reaction := .gain 1 0 } } }

/-- 玉莲印记 · Mark of the Lotus（德鲁伊，1 费法术）

使你所有的随从获得+1/+1。 / Give your minions +1/+1.

卡牌 id：`CFM_614`（GANGS） -/
def markOfTheLotus : Card :=
  { name := "玉莲印记", cost := 1,
    kind := .spell (.all .myMinionsOnly [.buff 1 1]) }

/-- 标记射击 · Marked Shot（猎人，4 费法术）

对一个随从造成4点伤害。发现一张法术牌。 / Deal 4 damage to a minion. Discover a spell.

卡牌 id：`DAL_371`（DALARAN）、`CORE_DAL_371`（CORE_HIDDEN） -/
def markedShot : Card :=
  { name := "标记射击", cost := 4,
    kind := .spell (.target .minion [.damage 4]),
    discover := some { source := .pool, filter := .spell } }

/-- 克苏恩面具 · Mask of C'Thun（法师，7 费法术）

造成10点伤害，随机分配到所有敌人身上。 / Deal 10 damage randomly split among all enemies.

卡牌 id：`DMF_103`（DARKMOON_FAIRE） -/
def maskOfCthun : Card :=
  { name := "克苏恩面具", cost := 7,
    kind := .randomSpell (.missiles 10) }

/-- 群体驱散 · Mass Dispel（牧师，4 费法术）

沉默所有敌方随从，抽一张牌。 / Silence all enemy minions. Draw a card.

卡牌 id：`EX1_626`（EXPERT1）、`VAN_EX1_626`（VANILLA） -/
def massDispel : Card :=
  { name := "群体驱散", cost := 4,
    kind := .spell (.both (.all .enemyMinionsOnly [.silence]) (.draw 1)) }

/-- 机械雏龙 · Mechanical Whelp（中立，6 费随从，2/2）

亡语：召唤一个7/7的机械巨龙。 / Deathrattle: Summon a 7/7 Mechanical Dragon.

卡牌 id：`BOT_066`（BOOMSDAY） -/
def mechanicalWhelp : Card :=
  { name := "机械雏龙", cost := 6,
    kind := .minion { atk := 2, hp := 2, tribes := [.mech, .dragon], deathrattle := some (.summon 1 Tokens.mechanicalDragon false) } }

/-- 机械蛋 · Mechano-Egg（圣骑士，5 费随从，0/5）

亡语：召唤一个8/8的机械暴龙。 / Deathrattle: Summon an 8/8 Robosaur.

卡牌 id：`BOT_537`（BOOMSDAY） -/
def mechanoEgg : Card :=
  { name := "机械蛋", cost := 5,
    kind := .minion { atk := 0, hp := 5, tribes := [.mech], deathrattle := some (.summon 1 Tokens.robosaur false) } }

/-- 机械袋鼠 · Mecharoo（中立，1 费随从，1/1）

亡语：召唤一个1/1的机械袋鼠宝宝。 / Deathrattle: Summon a 1/1 Jo-E Bot.

卡牌 id：`BOT_445`（BOOMSDAY） -/
def mecharoo : Card :=
  { name := "机械袋鼠", cost := 1,
    kind := .minion { atk := 1, hp := 1, tribes := [.mech, .beast], deathrattle := some (.summon 1 Tokens.joEBot false) } }

/-- 微机操控者 · Microtech Controller（中立，3 费随从，2/1）

战吼：召唤两个1/1的微型机器人。 / Battlecry: Summon two 1/1 Microbots.

卡牌 id：`BOT_535`（BOOMSDAY） -/
def microtechController : Card :=
  { name := "微机操控者", cost := 3,
    kind := .minion { atk := 2, hp := 1, battlecry := some (.summon 2 Tokens.microbot false) } }

/-- 癫狂的游客 · Midway Maniac（术士，2 费随从，1/5）

嘲讽 / Taunt

卡牌 id：`DMF_114`（DARKMOON_FAIRE） -/
def midwayManiac : Card :=
  { name := "癫狂的游客", cost := 2,
    kind := .minion { atk := 1, hp := 5, taunt := true, tribes := [.demon] } }

/-- 心灵震爆 · Mind Blast（牧师，2 费法术）

对敌方英雄造成5点伤害。 / Deal 5 damage to the enemy hero.

卡牌 id：`DS1_233`（LEGACY）、`VAN_DS1_233`（VANILLA） -/
def mindBlast : Card :=
  { name := "心灵震爆", cost := 2,
    kind := .spell (.all .enemyHeroOnly [.damage 5]) }

/-- 小个子法师 · Mini-Mage（中立，3 费随从，3/1）

潜行，法术伤害+1 / Stealth Spell Damage +1

卡牌 id：`GVG_109`（GVG）、`CORE_GVG_109`（CORE_HIDDEN） -/
def miniMage : Card :=
  { name := "小个子法师", cost := 3,
    kind := .minion { atk := 3, hp := 1, stealth := true, spellDamage := 1 } }

/-- 亡灵药剂师 · Mistress of Mixtures（中立，1 费随从，2/2）

亡语：为每个英雄恢复4点生命值。 / Deathrattle: Restore 4 Health to each hero.

卡牌 id：`CFM_120`（GANGS）、`CORE_CFM_120`（CORE_HIDDEN） -/
def mistressOfMixtures : Card :=
  { name := "亡灵药剂师", cost := 1,
    kind := .minion { atk := 2, hp := 2, tribes := [.undead], deathrattle := some (.all .heroes [.heal 4]) } }

/-- 迷雾行者 · Mistrunner（萨满祭司，5 费随从，4/4）

战吼：使一个友方随从获得+3/+3。过载：（1） / Battlecry: Give a friendly minion +3/+3. Overload: (1)

卡牌 id：`YOP_022`（DARKMOON_FAIRE） -/
def mistrunner : Card :=
  { name := "迷雾行者", cost := 5,
    kind := .minion { atk := 4, hp := 4, battlecry := some (.target .friendlyMinion [.buff 3 3]) },
    overload := 1 }

/-- 莫尔葛熔魔 · Mo'arg Forgefiend（中立，8 费随从，8/8）

嘲讽，亡语：获得8点护甲值。 / Taunt Deathrattle: Gain 8 Armor.

卡牌 id：`CORE_SW_068`（CORE）、`SW_068`（STORMWIND） -/
def moargForgefiend : Card :=
  { name := "莫尔葛熔魔", cost := 8,
    kind := .minion { atk := 8, hp := 8, taunt := true, tribes := [.mech, .demon], deathrattle := some (.gainArmor 8) } }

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
    kind := .spell (.target .character [.damage 1]) }

/-- 月亮井 · Moonwell（牧师，6 费法术）

对所有敌方角色造成4点伤害。为所有友方角色恢复4点生命值。 / Deal 4 damage to all enemy characters. Restore 4 Health to all friendly characters.

卡牌 id：`EDR_476`（EMERALD_DREAM） -/
def moonwell : Card :=
  { name := "月亮井", cost := 6,
    kind := .spell (.both (.all .enemies [.damage 4]) (.all .friendlies [.heal 4])) }

/-- 莫罗斯 · Moroes（中立，3 费随从，1/1）

潜行 在你的回合结束时，召唤一个1/1的家仆。 / Stealth At the end of your turn, summon a 1/1 Steward.

卡牌 id：`KAR_044`（KARA） -/
def moroes : Card :=
  { name := "莫罗斯", cost := 3,
    kind := .minion { atk := 1, hp := 1, stealth := true, trigger := some { event := .endOfTurn, reaction := .summon 1 Tokens.steward } } }

/-- 莫什奥格执行者 · Mosh'Ogg Enforcer（中立，8 费随从，2/14）

嘲讽 圣盾 / Taunt Divine Shield

卡牌 id：`TRL_513`（TROLL） -/
def moshoggEnforcer : Card :=
  { name := "莫什奥格执行者", cost := 8,
    kind := .minion { atk := 2, hp := 14, taunt := true, divineShield := true } }

/-- 否决动议 · Motion Denied（猎人，2 费法术）

奥秘：在你的对手在一回合中使用三张牌后，对敌方英雄造成6点伤害。 / Secret: After your opponent plays three cards in a turn, deal 6 damage to the enemy hero.

卡牌 id：`MAW_010`（REVENDRETH）、`CORE_MAW_010`（CORE_HIDDEN） -/
def motionDenied : Card :=
  { name := "否决动议", cost := 2,
    kind := .secret { name := "否决动议", trigger := .thirdCard, action := .effect (.all .enemyHeroOnly [.damage 6]) } }

/-- 泥沼狩猎者 · Muck Hunter（中立，5 费随从，5/8）

突袭，战吼：为你的对手召唤两个2/1的泥沼怪。 / Rush Battlecry: Summon two 2/1 Mucklings for your opponent.

卡牌 id：`GIL_682`（GILNEAS） -/
def muckHunter : Card :=
  { name := "泥沼狩猎者", cost := 5,
    kind := .minion { atk := 5, hp := 8, rush := true, battlecry := some (.summon 2 Tokens.muckling true) } }

/-- 鱼人袭击者 · Murloc Raider（中立，1 费随从，2/1）

卡牌 id：`CS2_168`（LEGACY）、`VAN_CS2_168`（VANILLA） -/
def murlocRaider : Card :=
  { name := "鱼人袭击者", cost := 1,
    kind := .minion { atk := 2, hp := 1, tribes := [.murloc] } }

/-- 鱼人猎潮者 · Murloc Tidehunter（中立，2 费随从，2/1）

战吼：召唤一个1/1的鱼人斥候。 / Battlecry: Summon a 1/1 Murloc Scout.

卡牌 id：`CORE_EX1_506`（CORE）、`EX1_506`（LEGACY）、`VAN_EX1_506`（VANILLA） -/
def murlocTidehunter : Card :=
  { name := "鱼人猎潮者", cost := 2,
    kind := .minion { atk := 2, hp := 1, tribes := [.murloc], battlecry := some (.summon 1 Tokens.murlocScout false) } }

/-- 鱼人宝宝 · Murloc Tinyfin（中立，0 费随从，1/1）

卡牌 id：`LOEA10_3`（LOE）、`CORE_LOEA10_3`（CORE_HIDDEN） -/
def murlocTinyfin : Card :=
  { name := "鱼人宝宝", cost := 0,
    kind := .minion { atk := 1, hp := 1, tribes := [.murloc] } }

/-- 鱼人领军 · Murloc Warleader（中立，3 费随从，3/3）

你的其他鱼人拥有+2攻击力。 / Your other Murlocs have +2 Attack.

卡牌 id：`CORE_EX1_507`（CORE）、`EX1_507`（EXPERT1） -/
def murlocWarleader : Card :=
  { name := "鱼人领军", cost := 3,
    kind := .minion { atk := 3, hp := 3, tribes := [.murloc], aura := some (.tribeAtk .murloc 2) } }

/-- 鱼人木乃伊 · Murmy（中立，1 费随从，1/1）

复生 / Reborn

卡牌 id：`CORE_ULD_723`（CORE）、`ULD_723`（ULDUM） -/
def murmy : Card :=
  { name := "鱼人木乃伊", cost := 1,
    kind := .minion { atk := 1, hp := 1, reborn := true, tribes := [.undead, .murloc] } }

/-- 海军水雷 · Naval Mine（中立，2 费随从，0/2）

亡语：对敌方英雄造成4点伤害。 / Deathrattle: Deal 4 damage to the enemy hero.

卡牌 id：`TSC_001`（THE_SUNKEN_CITY） -/
def navalMine : Card :=
  { name := "海军水雷", cost := 2,
    kind := .minion { atk := 0, hp := 2, tribes := [.mech], deathrattle := some (.all .enemyHeroOnly [.damage 4]) } }

/-- 尼斐塞特鞭笞者 · Neferset Thrasher（术士，3 费随从，4/5）

每当本随从攻击时，对你的英雄造成3点伤害。 / Whenever this attacks, deal 3 damage to your hero.

卡牌 id：`ULD_161`（ULDUM） -/
def nefersetThrasher : Card :=
  { name := "尼斐塞特鞭笞者", cost := 3,
    kind := .minion { atk := 4, hp := 5, trigger := some { event := .attacks, reaction := .hero true [.damage 3] } } }

/-- 蛛魔之卵 · Nerubian Egg（中立，2 费随从，0/2）

亡语：召唤一个4/4的蛛魔。 / Deathrattle: Summon a 4/4 Nerubian.

卡牌 id：`FP1_007`（NAXX）、`CORE_FP1_007`（CORE_HIDDEN） -/
def nerubianEgg : Card :=
  { name := "蛛魔之卵", cost := 2,
    kind := .minion { atk := 0, hp := 2, deathrattle := some (.summon 1 Tokens.nerubian_4_4_undead false) } }

/-- 虚无行者 · Netherwalker（恶魔猎手，2 费随从，2/2）

战吼：发现一张恶魔牌。 / Battlecry: Discover a Demon.

卡牌 id：`CORE_BT_321`（CORE）、`BT_321`（BLACK_TEMPLE） -/
def netherwalker : Card :=
  { name := "虚无行者", cost := 2,
    kind := .minion { atk := 2, hp := 2 },
    discover := some { source := .pool, filter := (.tribe .demon) } }

/-- 永不屈服 · Never Surrender!（圣骑士，1 费法术）

奥秘：当你的对手施放一个法术时，使你的所有随从获得+2生命值。 / Secret: When your opponent casts a spell, give your minions +2 Health.

卡牌 id：`DAL_570`（DALARAN） -/
def neverSurrender : Card :=
  { name := "永不屈服", cost := 1,
    kind := .secret { name := "永不屈服", trigger := .spellCast, action := .effect (.all .myMinionsOnly [.buff 0 2]) } }

/-- 暗夜嗥狼 · Night Howler（中立，4 费随从，3/4）

每当本随从受到伤害，获得+2攻击力。 / Whenever this minion takes damage, gain +2 Attack.

卡牌 id：`ICC_031`（ICECROWN）、`CORE_ICC_031`（CORE_HIDDEN） -/
def nightHowler : Card :=
  { name := "暗夜嗥狼", cost := 4,
    kind := .minion { atk := 3, hp := 4, trigger := some { event := .selfDamaged, reaction := .gain 2 0 } } }

/-- 夜刃刺客 · Nightblade（中立，5 费随从，4/4）

战吼：对敌方英雄造成3点伤害。 / Battlecry: Deal 3 damage to the enemy hero.

卡牌 id：`EX1_593`（LEGACY）、`VAN_EX1_593`（VANILLA） -/
def nightblade : Card :=
  { name := "夜刃刺客", cost := 5,
    kind := .minion { atk := 4, hp := 4, battlecry := some (.all .enemyHeroOnly [.damage 3]) } }

/-- 崇高牺牲 · Noble Sacrifice（圣骑士，1 费法术）

奥秘：当一个敌人攻击时，召唤一个2/1的防御者，并使其成为攻击的目标。 / Secret: When an enemy attacks, summon a 2/1 Defender as the new target.

卡牌 id：`EX1_130`（EXPERT1）、`CORE_EX1_130`（CORE_HIDDEN） -/
def nobleSacrifice : Card :=
  { name := "崇高牺牲", cost := 1,
    kind := .secret { name := "崇高牺牲", trigger := .attacked, action := .redirect Tokens.defender_2_1_draenei } }

/-- 崇高牺牲 · Noble Sacrifice（圣骑士，1 费法术）

奥秘：当一个敌人攻击时，召唤一个2/1的防御者，并使其成为攻击的目标。 / Secret: When an enemy attacks, summon a 2/1 Defender as the new target.

卡牌 id：`VAN_EX1_130`（VANILLA） -/
def nobleSacrifice_vanilla : Card :=
  { name := "崇高牺牲", cost := 1,
    kind := .secret { name := "崇高牺牲", trigger := .attacked, action := .redirect Tokens.defender_2_1_noType } }

/-- 北海海怪 · North Sea Kraken（中立，9 费随从，9/7）

战吼：造成4点伤害。 / Battlecry: Deal 4 damage.

卡牌 id：`AT_103`（TGT） -/
def northSeaKraken : Card :=
  { name := "北海海怪", cost := 9,
    kind := .minion { atk := 9, hp := 7, tribes := [.beast], battlecry := some (.target .character [.damage 4]) } }

/-- 北郡牧师 · Northshire Cleric（牧师，1 费随从，1/3）

每当一个随从获得治疗时，抽一张牌。 / Whenever a minion is healed, draw a card.

卡牌 id：`CS2_235`（LEGACY）、`VAN_CS2_235`（VANILLA）、`CORE_CS2_235`（CORE_HIDDEN） -/
def northshireCleric : Card :=
  { name := "北郡牧师", cost := 1,
    kind := .minion { atk := 1, hp := 3, trigger := some { event := .minionHealed, reaction := .draw 1 } } }

/-- 工程师学徒 · Novice Engineer（中立，2 费随从，1/1）

战吼：抽一张牌。 / Battlecry: Draw a card.

卡牌 id：`EX1_015`（LEGACY）、`VAN_EX1_015`（VANILLA） -/
def noviceEngineer : Card :=
  { name := "工程师学徒", cost := 2,
    kind := .minion { atk := 1, hp := 1, battlecry := some (.draw 1) } }

/-- 电击学徒 · Novice Zapper（萨满祭司，1 费随从，3/2）

法术伤害+1 过载：（1） / Spell Damage +1 Overload: (1)

卡牌 id：`CS3_007`（CORE） -/
def noviceZapper : Card :=
  { name := "电击学徒", cost := 1,
    kind := .minion { atk := 3, hp := 2, spellDamage := 1 },
    overload := 1 }

/-- 绿洲钳嘴龟 · Oasis Snapjaw（中立，4 费随从，2/7）

卡牌 id：`CS2_119`（LEGACY）、`VAN_CS2_119`（VANILLA） -/
def oasisSnapjaw : Card :=
  { name := "绿洲钳嘴龟", cost := 4,
    kind := .minion { atk := 2, hp := 7, tribes := [.beast] } }

/-- 黑曜石毁灭者 · Obsidian Destroyer（战士，7 费随从，7/7）

在你的回合结束时，召唤一只1/1并具有嘲讽的甲虫。 / At the end of your turn, summon a 1/1 Scarab with Taunt.

卡牌 id：`LOE_009`（LOE） -/
def obsidianDestroyer : Card :=
  { name := "黑曜石毁灭者", cost := 7,
    kind := .minion { atk := 7, hp := 7, trigger := some { event := .endOfTurn, reaction := .summon 1 Tokens.scarab_1_1_taunt } } }

/-- OC91战车 · OC91 Chariot（中立，5 费随从，5/5）

在你使用一张随从牌后，抽一张牌。 / After you play a minion, draw a card.

卡牌 id：`BE_701`（BE） -/
def oc91Chariot : Card :=
  { name := "OC91战车", cost := 5,
    kind := .minion { atk := 5, hp := 5, tribes := [.mech], trigger := some { event := .played, reaction := .draw 1 } } }

/-- 八爪巨怪 · Octosari（中立，8 费随从，8/8）

亡语：抽八张牌。 / Deathrattle: Draw 8 cards.

卡牌 id：`ULD_177`（ULDUM）、`CORE_ULD_177`（CORE_HIDDEN） -/
def octosari : Card :=
  { name := "八爪巨怪", cost := 8,
    kind := .minion { atk := 8, hp := 8, tribes := [.beast], deathrattle := some (.draw 8) } }

/-- 食人魔法师 · Ogre Magi（中立，4 费随从，4/4）

法术伤害+1 / Spell Damage +1

卡牌 id：`CS2_197`（LEGACY）、`VAN_CS2_197`（VANILLA） -/
def ogreMagi : Card :=
  { name := "食人魔法师", cost := 4,
    kind := .minion { atk := 4, hp := 4, spellDamage := 1 } }

/-- 凶险梦魇 · Ominous Nightmares（战士，1 费法术）

抉择：对所有随从造成1点伤害；或者使一个受伤的随从获得+2/+2。 / Choose One - Deal 1 damage to all minions; or Give a damaged minion +2/+2.

卡牌 id：`EDR_570`（EMERALD_DREAM） -/
def ominousNightmares : Card :=
  { name := "凶险梦魇", cost := 1,
    kind := .choose (.spell (.all .allMinions [.damage 1])) (.spell (.target (.such .minion (.damaged)) [.buff 2 2])) }

/-- 搜寻猎物 · On the Hunt（猎人，1 费法术）

造成1点伤害。召唤一个1/1的獒犬。 / Deal 1 damage. Summon a 1/1 Mastiff.

卡牌 id：`OG_061`（OG） -/
def onTheHunt : Card :=
  { name := "搜寻猎物", cost := 1,
    kind := .spell (.both (.target .character [.damage 1]) (.summon 1 Tokens.mastiff false)) }

/-- 暴躁的巨龟 · Ornery Tortoise（中立，3 费随从，3/5）

战吼：对你的英雄造成5点伤害。 / Battlecry: Deal 5 damage to your hero.

卡牌 id：`TRL_546`（TROLL） -/
def orneryTortoise : Card :=
  { name := "暴躁的巨龟", cost := 3,
    kind := .minion { atk := 3, hp := 5, tribes := [.beast], battlecry := some (.all .myHeroOnly [.damage 5]) } }

/-- 溢流 · Overflow（德鲁伊，7 费法术）

为所有角色恢复5点生命值。抽五张牌。 / Restore 5 Health to all characters. Draw 5 cards.

卡牌 id：`ULD_273`（ULDUM） -/
def overflow : Card :=
  { name := "溢流", cost := 7,
    kind := .spell (.both (.all .everyone [.heal 5]) (.draw 5)) }

/-- 花园猎豹 · Park Panther（德鲁伊，4 费随从，4/4）

突袭 每当本随从攻击时，使你的英雄在本回合中获得+3攻击力。 / Rush. Whenever this attacks, give your hero +3 Attack this turn.

卡牌 id：`SW_431`（STORMWIND）、`CORE_SW_431`（CORE_HIDDEN） -/
def parkPanther : Card :=
  { name := "花园猎豹", cost := 4,
    kind := .minion { atk := 4, hp := 4, rush := true, tribes := [.beast], trigger := some { event := .attacks, reaction := .hero true [.tempAtk 3] } } }

/-- 派对邪犬 · Party Fiend（术士，1 费随从，1/1）

战吼：召唤两只1/1的邪能兽。对你的英雄造成3点伤害。 / Battlecry: Summon two 1/1 Felbeasts. Deal 3 damage to your hero.

卡牌 id：`VAC_940`（ISLAND_VACATION） -/
def partyFiend : Card :=
  { name := "派对邪犬", cost := 1,
    kind := .minion { atk := 1, hp := 1, tribes := [.demon], battlecry := some (.both (.summon 2 Tokens.felbeast false) (.all .myHeroOnly [.damage 3])) } }

/-- 耐心的刺客 · Patient Assassin（潜行者，2 费随从，1/2）

潜行 剧毒 / Stealth Poisonous

卡牌 id：`EX1_522`（EXPERT1）、`CORE_EX1_522`（CORE_HIDDEN） -/
def patientAssassin : Card :=
  { name := "耐心的刺客", cost := 2,
    kind := .minion { atk := 1, hp := 2, poisonous := true, stealth := true } }

/-- 毁灭之刃 · Perdition's Blade（潜行者，3 费武器，2/2）

战吼：造成1点伤害。连击：改为造成2点伤害。 / Battlecry: Deal 1 damage. Combo: Deal 2 instead.

卡牌 id：`EX1_133`（EXPERT1）、`VAN_EX1_133`（VANILLA） -/
def perditionsBlade : Card :=
  { name := "毁灭之刃", cost := 3,
    kind := .combo (.weapon { atk := 2, durability := 2, battlecry := some (.target .character [.damage 1]) }) (.weapon { atk := 2, durability := 2, battlecry := some (.target .character [.damage 2]) }) }

/-- 深坑鳄鱼 · Pit Crocolisk（中立，8 费随从，5/6）

战吼：造成5点伤害。 / Battlecry: Deal 5 damage.

卡牌 id：`ULD_190`（ULDUM） -/
def pitCrocolisk : Card :=
  { name := "深坑鳄鱼", cost := 8,
    kind := .minion { atk := 5, hp := 6, tribes := [.beast], battlecry := some (.target .character [.damage 5]) } }

/-- 格斗士 · Pit Fighter（中立，5 费随从，5/6）

卡牌 id：`AT_101`（TGT） -/
def pitFighter : Card :=
  { name := "格斗士", cost := 5,
    kind := .minion { atk := 5, hp := 6 } }

/-- 深渊领主 · Pit Lord（术士，4 费随从，5/6）

战吼：对你的英雄造成5点伤害。 / Battlecry: Deal 5 damage to your hero.

卡牌 id：`EX1_313`（EXPERT1）、`VAN_EX1_313`（VANILLA） -/
def pitLord : Card :=
  { name := "深渊领主", cost := 4,
    kind := .minion { atk := 5, hp := 6, tribes := [.demon], battlecry := some (.all .myHeroOnly [.damage 5]) } }

/-- 深渊巨蟒 · Pit Snake（潜行者，1 费随从，2/1）

剧毒 / Poisonous

卡牌 id：`LOE_010`（LOE） -/
def pitSnake : Card :=
  { name := "深渊巨蟒", cost := 1,
    kind := .minion { atk := 2, hp := 1, poisonous := true, tribes := [.beast] } }

/-- 硬壳甲虫 · Plated Beetle（中立，2 费随从，2/3）

亡语：获得3点护甲值。 / Deathrattle: Gain 3 Armor.

卡牌 id：`CORE_LOOT_413`（CORE）、`LOOT_413`（LOOTAPALOOZA） -/
def platedBeetle : Card :=
  { name := "硬壳甲虫", cost := 2,
    kind := .minion { atk := 2, hp := 3, tribes := [.beast], deathrattle := some (.gainArmor 3) } }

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

/-- 立体书 · Pop-Up Book（萨满祭司，1 费法术）

造成2点伤害。召唤两只0/1并具有嘲讽的青蛙。 / Deal 2 damage. Summon two 0/1 Frogs with Taunt.

卡牌 id：`TOY_508`（WHIZBANGS_WORKSHOP） -/
def popUpBook : Card :=
  { name := "立体书", cost := 1,
    kind := .spell (.both (.target .character [.damage 2]) (.summon 2 Tokens.frog false)) }

/-- 着魔村民 · Possessed Villager（术士，1 费随从，1/1）

亡语：召唤一个1/1的暗影兽。 / Deathrattle: Summon a 1/1 Shadowbeast.

卡牌 id：`OG_241`（OG）、`CORE_OG_241`（CORE_HIDDEN） -/
def possessedVillager : Card :=
  { name := "着魔村民", cost := 1,
    kind := .minion { atk := 1, hp := 1, deathrattle := some (.summon 1 Tokens.shadowbeast false) } }

/-- 药水商人 · Potion Vendor（中立，1 费随从，1/1）

战吼：为所有友方角色恢复2点生命值。 / Battlecry: Restore 2 Health to all friendly characters.

卡牌 id：`DAL_544`（DALARAN） -/
def potionVendor : Card :=
  { name := "药水商人", cost := 1,
    kind := .minion { atk := 1, hp := 1, battlecry := some (.all .friendlies [.heal 2]) } }

/-- 飞扑 · Pounce（德鲁伊，0 费法术）

在本回合中，使你的英雄获得+2攻击力。 / Give your hero +2 Attack this turn.

卡牌 id：`TRL_243`（TROLL）、`CORE_TRL_243`（CORE_HIDDEN） -/
def pounce : Card :=
  { name := "飞扑", cost := 0,
    kind := .spell (.all .myHeroOnly [.tempAtk 2]) }

/-- 能量灌注 · Power Infusion（牧师，4 费法术）

使一个随从获得+2/+6。 / Give a minion +2/+6.

卡牌 id：`EX1_194`（LEGACY）、`CORE_EX1_194`（CORE_HIDDEN） -/
def powerInfusion : Card :=
  { name := "能量灌注", cost := 4,
    kind := .spell (.target .minion [.buff 2 6]) }

/-- 野性之力 · Power of the Wild（德鲁伊，2 费法术）

抉择：使你的所有随从获得+1/+1；或者召唤一只3/2的猎豹。 / Choose One - Give your minions +1/+1; or Summon a 3/2 Panther.

卡牌 id：`CORE_EX1_160`（CORE）、`EX1_160`（EXPERT1）、`VAN_EX1_160`（VANILLA） -/
def powerOfTheWild : Card :=
  { name := "野性之力", cost := 2,
    kind := .choose (.spell (.all .myMinionsOnly [.buff 1 1])) (.spell (.summon 1 Tokens.panther false)) }

/-- 真言术：盾 · Power Word: Shield（牧师，1 费法术）

使一个随从获得+2生命值。抽一张牌。 / Give a minion +2 Health. Draw a card.

卡牌 id：`CORE_CS2_004`（CORE）、`CS2_004`（LEGACY）、`VAN_CS2_004`（VANILLA） -/
def powerWordShield : Card :=
  { name := "真言术：盾", cost := 1,
    kind := .spell (.both (.target .minion [.buff 0 2]) (.draw 1)) }

/-- 真言术：触 · Power Word: Tentacles（牧师，5 费法术）

使一个随从获得+2/+6。 / Give a minion +2/+6.

卡牌 id：`OG_094`（OG） -/
def powerWordTentacles : Card :=
  { name := "真言术：触", cost := 5,
    kind := .spell (.target .minion [.buff 2 6]) }

/-- 狮群之怒 · Pride's Fury（德鲁伊，4 费法术）

使你的所有随从获得+1/+3。 / Give your minions +1/+3.

卡牌 id：`BAR_534`（THE_BARRENS） -/
def pridesFury : Card :=
  { name := "狮群之怒", cost := 4,
    kind := .spell (.all .myMinionsOnly [.buff 1 3]) }

/-- 宴会牧师 · Priest of the Feast（牧师，4 费随从，3/6）

每当你施放一个法术，为你的英雄恢复3点生命值。 / Whenever you cast a spell, restore 3 Health to your hero.

卡牌 id：`KAR_035`（KARA） -/
def priestOfTheFeast : Card :=
  { name := "宴会牧师", cost := 4,
    kind := .minion { atk := 3, hp := 6, trigger := some { event := .castSpell, reaction := .hero true [.heal 3] } } }

/-- 艾露恩的女祭司 · Priestess of Elune（中立，6 费随从，5/4）

战吼：为你的英雄恢复4点生命值。 / Battlecry: Restore 4 Health to your hero.

卡牌 id：`EX1_583`（EXPERT1）、`VAN_EX1_583`（VANILLA） -/
def priestessOfElune : Card :=
  { name := "艾露恩的女祭司", cost := 6,
    kind := .minion { atk := 5, hp := 4, battlecry := some (.all .myHeroOnly [.heal 4]) } }

/-- 蛮鱼图腾 · Primalfin Totem（萨满祭司，2 费随从，0/3）

在你的回合结束时，召唤一个1/1的鱼人。 / At the end of your turn, summon a 1/1 Murloc.

卡牌 id：`UNG_201`（UNGORO） -/
def primalfinTotem : Card :=
  { name := "蛮鱼图腾", cost := 2,
    kind := .minion { atk := 0, hp := 3, tribes := [.totem], trigger := some { event := .endOfTurn, reaction := .summon 1 Tokens.murloc } } }

/-- 始生龙探险者 · Primordial Explorer（猎人，3 费随从，2/3）

剧毒。战吼：发现一张龙牌。 / Poisonous Battlecry: Discover a Dragon.

卡牌 id：`DRG_254`（DRAGONS） -/
def primordialExplorer : Card :=
  { name := "始生龙探险者", cost := 3,
    kind := .minion { atk := 2, hp := 3, poisonous := true, tribes := [.dragon] },
    discover := some { source := .pool, filter := (.tribe .dragon) } }

/-- 始生浮龙 · Primordial Wyrm（中立，1 费随从，2/1）

在你使用一张随从牌后，获得+1生命值。 / After you play a minion, gain +1 Health.

卡牌 id：`BE_255`（BE） -/
def primordialWyrm : Card :=
  { name := "始生浮龙", cost := 1,
    kind := .minion { atk := 2, hp := 1, tribes := [.beast], trigger := some { event := .played, reaction := .gain 0 1 } } }

/-- 闹闹机器人 · Psych-o-Tron（中立，5 费随从，3/4）

嘲讽 圣盾 / Taunt Divine Shield

卡牌 id：`OG_145`（OG） -/
def psychOTron : Card :=
  { name := "闹闹机器人", cost := 5,
    kind := .minion { atk := 3, hp := 4, taunt := true, divineShield := true, tribes := [.mech] } }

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
    kind := .minion { atk := 3, hp := 2, tribes := [.murloc] } }

/-- 刺豚拳手 · Pufferfist（中立，3 费随从，3/4）

在你的英雄攻击后，对所有敌人造成1点伤害。 / After your hero attacks, deal 1 damage to all enemies.

卡牌 id：`TSC_002`（THE_SUNKEN_CITY） -/
def pufferfist : Card :=
  { name := "刺豚拳手", cost := 3,
    kind := .minion { atk := 3, hp := 4, tribes := [.pirate], trigger := some { event := .heroAttacks, reaction := .area .enemies [.damage 1] } } }

/-- 净化 · Purify（牧师，2 费法术）

沉默一个友方随从，抽一张牌。 / Silence a friendly minion. Draw a card.

卡牌 id：`KAR_013`（KARA） -/
def purify : Card :=
  { name := "净化", cost := 2,
    kind := .spell (.both (.target .friendlyMinion [.silence]) (.draw 1)) }

/-- 净化之力 · Purifying Power（牧师，2 费法术）

沉默所有友方随从，然后使其获得+1/+2。 / Silence all friendly minions, then give them +1/+2.

卡牌 id：`TOY_384`（WHIZBANGS_WORKSHOP） -/
def purifyingPower : Card :=
  { name := "净化之力", cost := 2,
    kind := .spell (.all .myMinionsOnly [.silence, .buff 1 2]) }

/-- 炎爆术 · Pyroblast（法师，10 费法术）

造成10点伤害。 / Deal 10 damage.

卡牌 id：`EX1_279`（EXPERT1）、`VAN_EX1_279`（VANILLA）、`CORE_EX1_279`（CORE_HIDDEN） -/
def pyroblast : Card :=
  { name := "炎爆术", cost := 10,
    kind := .spell (.target .character [.damage 10]) }

/-- 痛苦女王 · Queen of Pain（术士，2 费随从，1/4）

吸血 / Lifesteal

卡牌 id：`GVG_018`（GVG） -/
def queenOfPain : Card :=
  { name := "痛苦女王", cost := 2,
    kind := .minion { atk := 1, hp := 4, lifesteal := true, tribes := [.demon] } }

/-- 狂暴的狼人 · Rabid Worgen（战士，3 费随从，3/3）

突袭 / Rush

卡牌 id：`GIL_113`（GILNEAS） -/
def rabidWorgen : Card :=
  { name := "狂暴的狼人", cost := 3,
    kind := .minion { atk := 3, hp := 3, rush := true } }

/-- 圣光闪耀 · Radiance（牧师，1 费法术）

为你的英雄恢复5点生命值。 / Restore 5 Health to your hero.

卡牌 id：`EX1_192`（LEGACY） -/
def radiance : Card :=
  { name := "圣光闪耀", cost := 1,
    kind := .spell (.all .myHeroOnly [.heal 5]) }

/-- 光照元素 · Radiant Elemental（牧师，2 费随从，2/3）

你的法术的法力值消耗减少（1）点（但不能少于1点）。 / Your spells cost (1) less (but not less than 1).

卡牌 id：`UNG_034`（UNGORO）、`CORE_UNG_034`（CORE_HIDDEN） -/
def radiantElemental : Card :=
  { name := "光照元素", cost := 2,
    kind := .minion { atk := 2, hp := 3, tribes := [.elemental], aura := some (.spellCost 1 true) } }

/-- 团队领袖 · Raid Leader（中立，3 费随从，2/3）

你的其他随从拥有+1攻击力。 / Your other minions have +1 Attack.

卡牌 id：`CORE_CS2_122`（CORE）、`CS2_122`（LEGACY） -/
def raidLeader : Card :=
  { name := "团队领袖", cost := 3,
    kind := .minion { atk := 2, hp := 3, aura := some (.othersAtk 1) } }

/-- 团队领袖 · Raid Leader（中立，3 费随从，2/2）

你的其他随从拥有+1攻击力。 / Your other minions have +1 Attack.

卡牌 id：`VAN_CS2_122`（VANILLA） -/
def raidLeader_vanilla : Card :=
  { name := "团队领袖", cost := 3,
    kind := .minion { atk := 2, hp := 2, aura := some (.othersAtk 1) } }

/-- 火焰之雨 · Rain of Fire（术士，1 费法术）

对所有角色造成1点伤害。 / Deal 1 damage to all characters.

卡牌 id：`DRG_206`（DRAGONS） -/
def rainOfFire : Card :=
  { name := "火焰之雨", cost := 1,
    kind := .spell (.all .everyone [.damage 1]) }

/-- 蟾蜍雨 · Rain of Toads（萨满祭司，6 费法术）

召唤三个2/4并具有嘲讽的蟾蜍。过载：（3） / Summon three 2/4 Toads with Taunt. Overload: (3)

卡牌 id：`TRL_351`（TROLL） -/
def rainOfToads : Card :=
  { name := "蟾蜍雨", cost := 6,
    kind := .spell (.summon 3 Tokens.toad false),
    overload := 3 }

/-- 虹彩闪鳞纳迦 · Rainbow Glowscale（中立，2 费随从，2/3）

法术伤害+1 / Spell Damage +1

卡牌 id：`TSC_053`（THE_SUNKEN_CITY） -/
def rainbowGlowscale : Card :=
  { name := "虹彩闪鳞纳迦", cost := 2,
    kind := .minion { atk := 2, hp := 3, spellDamage := 1, tribes := [.naga] } }

/-- 狂暴 · Rampage（战士，2 费法术）

使一个受伤的随从获得+3/+3。 / Give a damaged minion +3/+3.

卡牌 id：`CS2_104`（EXPERT1）、`VAN_CS2_104`（VANILLA） -/
def rampage : Card :=
  { name := "狂暴", cost := 2,
    kind := .spell (.target (.such .minion (.damaged)) [.buff 3 3]) }

/-- 拉文霍德刺客 · Ravenholdt Assassin（中立，7 费随从，7/5）

潜行 / Stealth

卡牌 id：`CS2_161`（EXPERT1）、`VAN_CS2_161`（VANILLA） -/
def ravenholdtAssassin : Card :=
  { name := "拉文霍德刺客", cost := 7,
    kind := .minion { atk := 7, hp := 5, stealth := true } }

/-- 剃刀猎手 · Razorfen Hunter（中立，3 费随从，2/3）

战吼：召唤一个1/1的野猪。 / Battlecry: Summon a 1/1 Boar.

卡牌 id：`CS2_196`（LEGACY）、`VAN_CS2_196`（VANILLA） -/
def razorfenHunter : Card :=
  { name := "剃刀猎手", cost := 3,
    kind := .minion { atk := 2, hp := 3, battlecry := some (.summon 1 Tokens.boar false) } }

/-- 鲁莽火箭兵 · Reckless Rocketeer（中立，6 费随从，5/2）

冲锋 / Charge

卡牌 id：`CS2_213`（LEGACY）、`VAN_CS2_213`（VANILLA） -/
def recklessRocketeer : Card :=
  { name := "鲁莽火箭兵", cost := 6,
    kind := .minion { atk := 5, hp := 2, charge := true } }

/-- 猩红法力浮龙 · Red Mana Wyrm（中立，5 费随从，2/6）

每当你施放一个法术，便获得+2攻击力。 / Whenever you cast a spell, gain +2 Attack.

卡牌 id：`CFM_060`（GANGS） -/
def redManaWyrm : Card :=
  { name := "猩红法力浮龙", cost := 5,
    kind := .minion { atk := 2, hp := 6, trigger := some { event := .castSpell, reaction := .gain 2 0 } } }

/-- 红鳃锋颚战士 · Redgill Razorjaw（中立，2 费随从，3/1）

突袭 / Rush

卡牌 id：`CS3_038`（CORE） -/
def redgillRazorjaw : Card :=
  { name := "红鳃锋颚战士", cost := 2,
    kind := .minion { atk := 3, hp := 1, rush := true, tribes := [.murloc] } }

/-- 零食商贩 · Refreshment Vendor（中立，4 费随从，3/5）

战吼：为每个英雄恢复4点生命值。 / Battlecry: Restore 4 Health to each hero.

卡牌 id：`AT_111`（TGT） -/
def refreshmentVendor : Card :=
  { name := "零食商贩", cost := 4,
    kind := .minion { atk := 3, hp := 5, battlecry := some (.all .heroes [.heal 4]) } }

/-- 再生 · Regenerate（牧师，0 费法术）

恢复3点生命值。 / Restore 3 Health.

卡牌 id：`TRL_128`（TROLL） -/
def regenerate : Card :=
  { name := "再生", cost := 0,
    kind := .spell (.target .character [.heal 3]) }

/-- 进击的募援官 · Reinforcement Rallier（猎人，1 费随从，2/2）

扰魔 / Elusive

卡牌 id：`CATA_558`（CATACLYSM） -/
def reinforcementRallier : Card :=
  { name := "进击的募援官", cost := 1,
    kind := .minion { atk := 2, hp := 2, elusive := true } }

/-- 冷酷追杀 · Relentless Pursuit（恶魔猎手，3 费法术）

在本回合中，使你的英雄获得+4攻击力和免疫。 / Give your hero +4 Attack and Immune this turn.

卡牌 id：`DMF_219`（DARKMOON_FAIRE） -/
def relentlessPursuit : Card :=
  { name := "冷酷追杀", cost := 3,
    kind := .spell (.all .myHeroOnly [.tempAtk 4, .immune]) }

/-- 冷酷严冬 · Remorseless Winter（死亡骑士，4 费法术）

对所有敌人造成2点伤害。抽一张牌。 / Deal 2 damage to all enemies. Draw a card.

卡牌 id：`RLK_709`（CORE） -/
def remorselessWinter : Card :=
  { name := "冷酷严冬", cost := 4,
    kind := .spell (.both (.all .enemies [.damage 2]) (.draw 1)) }

/-- 复苏 · Renew（牧师，1 费法术）

恢复3点生命值。发现一张法术牌。 / Restore 3 Health. Discover a spell.

卡牌 id：`BT_252`（BLACK_TEMPLE） -/
def renew : Card :=
  { name := "复苏", cost := 1,
    kind := .spell (.target .character [.heal 3]),
    discover := some { source := .pool, filter := .spell } }

/-- 焦躁的木乃伊 · Restless Mummy（战士，4 费随从，3/2）

突袭，复生 / Rush Reborn

卡牌 id：`ULD_206`（ULDUM） -/
def restlessMummy : Card :=
  { name := "焦躁的木乃伊", cost := 4,
    kind := .minion { atk := 3, hp := 2, rush := true, reborn := true, tribes := [.undead] } }

/-- 正义保护者 · Righteous Protector（圣骑士，1 费随从，1/1）

嘲讽 圣盾 / Taunt Divine Shield

卡牌 id：`CORE_ICC_038`（CORE）、`ICC_038`（ICECROWN） -/
def righteousProtector : Card :=
  { name := "正义保护者", cost := 1,
    kind := .minion { atk := 1, hp := 1, taunt := true, divineShield := true } }

/-- 冒进的艇长 · Risky Skipper（战士，1 费随从，1/3）

在你使用一张随从牌后，对所有随从造成1点伤害。 / After you play a minion, deal 1 damage to all minions.

卡牌 id：`YOD_022`（YEAR_OF_THE_DRAGON） -/
def riskySkipper : Card :=
  { name := "冒进的艇长", cost := 1,
    kind := .minion { atk := 1, hp := 3, tribes := [.pirate], trigger := some { event := .played, reaction := .area .allMinions [.damage 1] } } }

/-- 淡水鳄 · River Crocolisk（中立，2 费随从，2/3）

卡牌 id：`CS2_120`（LEGACY）、`VAN_CS2_120`（VANILLA）、`CORE_CS2_120`（CORE_HIDDEN） -/
def riverCrocolisk : Card :=
  { name := "淡水鳄", cost := 2,
    kind := .minion { atk := 2, hp := 3, tribes := [.beast] } }

/-- 岩石暴怒者 · Rock Rager（中立，2 费随从，5/1）

嘲讽 / Taunt

卡牌 id：`DMF_044`（DARKMOON_FAIRE） -/
def rockRager : Card :=
  { name := "岩石暴怒者", cost := 2,
    kind := .minion { atk := 5, hp := 1, taunt := true, tribes := [.elemental] } }

/-- 火箭跳蛙 · Rocket Hopper（萨满祭司，5 费随从，10/10）

突袭。过载：（4） / Rush Overload: (4)

卡牌 id：`MIS_306`（WHIZBANGS_WORKSHOP） -/
def rocketHopper : Card :=
  { name := "火箭跳蛙", cost := 5,
    kind := .minion { atk := 10, hp := 10, rush := true, tribes := [.beast] },
    overload := 4 }

/-- 石塘猎人 · Rockpool Hunter（中立，2 费随从，2/3）

战吼：使一个友方鱼人获得+1/+1。 / Battlecry: Give a friendly Murloc +1/+1.

卡牌 id：`UNG_073`（UNGORO） -/
def rockpoolHunter : Card :=
  { name := "石塘猎人", cost := 2,
    kind := .minion { atk := 2, hp := 3, tribes := [.murloc], battlecry := some (.target (.such .friendlyMinion (.tribe .murloc)) [.buff 1 1]) } }

/-- 老鼠窝 · Rodent Nest（猎人，4 费随从，2/2）

亡语：召唤五只1/1的老鼠。 / Deathrattle: Summon five 1/1 Rats.

卡牌 id：`SW_455`（STORMWIND） -/
def rodentNest : Card :=
  { name := "老鼠窝", cost := 4,
    kind := .minion { atk := 2, hp := 2, deathrattle := some (.summon 5 Tokens.rat false) } }

/-- 腐烂的苹果树 · Rotten Applebaum（中立，5 费随从，4/6）

嘲讽。亡语：为你的英雄恢复6点生命值。 / Taunt Deathrattle: Restore 6 Health to your hero.

卡牌 id：`GIL_667`（GILNEAS）、`CORE_GIL_667`（CORE_HIDDEN） -/
def rottenApplebaum : Card :=
  { name := "腐烂的苹果树", cost := 5,
    kind := .minion { atk := 4, hp := 6, taunt := true, tribes := [.undead], deathrattle := some (.all .myHeroOnly [.heal 6]) } }

/-- 暴牙震颤者 · Rumbletusk Shaker（中立，4 费随从，3/2）

亡语：召唤一个3/2的暴牙破坏者。 / Deathrattle: Summon a 3/2 Rumbletusk Breaker.

卡牌 id：`TRL_531`（TROLL） -/
def rumbletuskShaker : Card :=
  { name := "暴牙震颤者", cost := 4,
    kind := .minion { atk := 3, hp := 2, deathrattle := some (.summon 1 Tokens.rumbletuskBreaker false) } }

/-- 符文宝珠 · Runed Orb（法师，2 费法术）

造成2点伤害。发现一张法术牌。 / Deal 2 damage. Discover a spell.

卡牌 id：`CORE_BAR_541`（CORE）、`BAR_541`（THE_BARRENS） -/
def runedOrb : Card :=
  { name := "符文宝珠", cost := 2,
    kind := .spell (.target .character [.damage 2]),
    discover := some { source := .pool, filter := .spell } }

/-- 符文蛋 · Runic Egg（中立，1 费随从，0/2）

亡语：抽一张牌。 / Deathrattle: Draw a card.

卡牌 id：`KAR_029`（KARA） -/
def runicEgg : Card :=
  { name := "符文蛋", cost := 1,
    kind := .minion { atk := 0, hp := 2, deathrattle := some (.draw 1) } }

/-- 生锈的回收机器人 · Rusty Recycler（中立，5 费随从，2/6）

嘲讽，吸血 / Taunt Lifesteal

卡牌 id：`BOT_050`（BOOMSDAY） -/
def rustyRecycler : Card :=
  { name := "生锈的回收机器人", cost := 5,
    kind := .minion { atk := 2, hp := 6, taunt := true, lifesteal := true, tribes := [.mech] } }

/-- 剑齿追猎者 · Sabretooth Stalker（中立，6 费随从，8/2）

潜行 / Stealth

卡牌 id：`UNG_812`（UNGORO） -/
def sabretoothStalker : Card :=
  { name := "剑齿追猎者", cost := 6,
    kind := .minion { atk := 8, hp := 2, stealth := true, tribes := [.beast] } }

/-- 牺牲契约 · Sacrificial Pact（术士，0 费法术）

消灭一个友方恶魔，为你的英雄恢复5点生命值。 / Destroy a friendly Demon. Restore 5 Health to your hero.

卡牌 id：`NEW1_003`（LEGACY） -/
def sacrificialPact : Card :=
  { name := "牺牲契约", cost := 0,
    kind := .spell (.both (.target (.such .friendlyMinion (.tribe .demon)) [.destroy]) (.all .myHeroOnly [.heal 5])) }

/-- 牺牲契约 · Sacrificial Pact（术士，0 费法术）

消灭一个恶魔，为你的英雄恢复5点生命值。 / Destroy a Demon. Restore 5 Health to your hero.

卡牌 id：`VAN_NEW1_003`（VANILLA） -/
def sacrificialPact_vanilla : Card :=
  { name := "牺牲契约", cost := 0,
    kind := .spell (.both (.target (.such .minion (.tribe .demon)) [.destroy]) (.all .myHeroOnly [.heal 5])) }

/-- 机械保险箱 · Safeguard（中立，6 费随从，4/5）

嘲讽，亡语：召唤一个0/5并具有嘲讽的保险柜。 / Taunt Deathrattle: Summon a 0/5 Vault Safe with Taunt.

卡牌 id：`DAL_088`（DALARAN） -/
def safeguard : Card :=
  { name := "机械保险箱", cost := 6,
    kind := .minion { atk := 4, hp := 5, taunt := true, tribes := [.mech], deathrattle := some (.summon 1 Tokens.vaultSafe false) } }

/-- 熟练的水手 · Salty Dog（中立，5 费随从，7/4）

卡牌 id：`GVG_070`（GVG） -/
def saltyDog : Card :=
  { name := "熟练的水手", cost := 5,
    kind := .minion { atk := 7, hp := 4, tribes := [.pirate] } }

/-- 沙地苦工 · Sand Drudge（牧师，3 费随从，3/3）

每当你施放一个法术，召唤一个1/1并具有嘲讽的僵尸。 / Whenever you cast a spell, summon a 1/1 Zombie with Taunt.

卡牌 id：`TRL_131`（TROLL） -/
def sandDrudge : Card :=
  { name := "沙地苦工", cost := 3,
    kind := .minion { atk := 3, hp := 3, tribes := [.undead], trigger := some { event := .castSpell, reaction := .summon 1 Tokens.zombie } } }

/-- 流沙巨口 · Sandmaw（中立，3 费随从，7/2）

卡牌 id：`TIME_053`（TIME_TRAVEL） -/
def sandmaw : Card :=
  { name := "流沙巨口", cost := 3,
    kind := .minion { atk := 7, hp := 2, tribes := [.elemental, .beast] } }

/-- 沙暴元素 · Sandstorm Elemental（萨满祭司，2 费随从，2/2）

战吼：对所有敌方随从造成1点伤害。过载：（1） / Battlecry: Deal 1 damage to all enemy minions. Overload: (1)

卡牌 id：`ULD_158`（ULDUM） -/
def sandstormElemental : Card :=
  { name := "沙暴元素", cost := 2,
    kind := .minion { atk := 2, hp := 2, tribes := [.elemental], battlecry := some (.all .enemyMinionsOnly [.damage 1]) },
    overload := 1 }

/-- 血色士兵 · Sanguine Soldier（圣骑士，1 费随从，2/1）

圣盾。战吼：对你的英雄造成2点伤害。 / Divine Shield Battlecry: Deal 2 damage to your hero.

卡牌 id：`RLK_921`（RETURN_OF_THE_LICH_KING） -/
def sanguineSoldier : Card :=
  { name := "血色士兵", cost := 1,
    kind := .minion { atk := 2, hp := 1, divineShield := true, battlecry := some (.all .myHeroOnly [.damage 2]) } }

/-- 萨隆铁矿监工 · Saronite Taskmaster（中立，1 费随从，2/3）

亡语：为你的对手召唤一个0/3并具有嘲讽的自由的矿工。 / Deathrattle: Summon a 0/3 Free Agent with Taunt for your opponent.

卡牌 id：`TRL_363`（TROLL） -/
def saroniteTaskmaster : Card :=
  { name := "萨隆铁矿监工", cost := 1,
    kind := .minion { atk := 2, hp := 3, deathrattle := some (.summon 1 Tokens.freeAgent true) } }

/-- 臃肿的蛇颈龙 · Sated Threshadon（中立，7 费随从，5/8）

嘲讽。亡语：召唤三个1/1的鱼人。 / Taunt Deathrattle: Summon three 1/1 Murlocs.

卡牌 id：`UNG_010`（UNGORO） -/
def satedThreshadon : Card :=
  { name := "臃肿的蛇颈龙", cost := 7,
    kind := .minion { atk := 5, hp := 8, taunt := true, tribes := [.beast], deathrattle := some (.summon 3 Tokens.murloc false) } }

/-- 长鬃草原狮 · Savannah Highmane（猎人，6 费随从，7/5）

亡语：召唤两只2/2的土狼。 / Deathrattle: Summon two 2/2 Hyenas.

卡牌 id：`EX1_534`（EXPERT1）、`CORE_EX1_534`（CORE_HIDDEN） -/
def savannahHighmane : Card :=
  { name := "长鬃草原狮", cost := 6,
    kind := .minion { atk := 7, hp := 5, tribes := [.beast], deathrattle := some (.summon 2 Tokens.hyena false) } }

/-- 长鬃草原狮 · Savannah Highmane（猎人，6 费随从，6/5）

亡语：召唤两只2/2的土狼。 / Deathrattle: Summon two 2/2 Hyenas.

卡牌 id：`VAN_EX1_534`（VANILLA） -/
def savannahHighmane_vanilla : Card :=
  { name := "长鬃草原狮", cost := 6,
    kind := .minion { atk := 6, hp := 5, tribes := [.beast], deathrattle := some (.summon 2 Tokens.hyena false) } }

/-- 破鳞盾卫 · Scalebreaker Bulwark（圣骑士，6 费随从，3/6）

在你的回合结束时，对所有敌人造成2点伤害。 / At the end of your turn, deal 2 damage to all enemies.

卡牌 id：`CATA_475`（CATACLYSM） -/
def scalebreakerBulwark : Card :=
  { name := "破鳞盾卫", cost := 6,
    kind := .minion { atk := 3, hp := 6, trigger := some { event := .endOfTurn, reaction := .area .enemies [.damage 2] } } }

/-- 甲虫卵 · Scarab Egg（中立，2 费随从，0/2）

亡语：召唤三只1/1的甲虫。 / Deathrattle: Summon three 1/1 Scarabs.

卡牌 id：`TRL_503`（TROLL） -/
def scarabEgg : Card :=
  { name := "甲虫卵", cost := 2,
    kind := .minion { atk := 0, hp := 2, deathrattle := some (.summon 3 Tokens.scarab_1_1 false) } }

/-- 甲虫钥匙链 · Scarab Keychain（中立，1 费随从，1/1）

战吼：发现一张法力值消耗为（2）的卡牌。 / Battlecry: Discover a 2-Cost card.

卡牌 id：`TOY_006`（WHIZBANGS_WORKSHOP） -/
def scarabKeychain : Card :=
  { name := "甲虫钥匙链", cost := 1,
    kind := .minion { atk := 1, hp := 1, tribes := [.beast] },
    discover := some { source := .pool, filter := (.cost 2) } }

/-- 血色十字军战士 · Scarlet Crusader（中立，3 费随从，3/1）

圣盾 / Divine Shield

卡牌 id：`EX1_020`（EXPERT1）、`VAN_EX1_020`（VANILLA） -/
def scarletCrusader : Card :=
  { name := "血色十字军战士", cost := 3,
    kind := .minion { atk := 3, hp := 1, divineShield := true } }

/-- 纵火眼魔 · Scorching Observer（中立，9 费随从，7/9）

突袭。吸血 / Rush Lifesteal

卡牌 id：`EDR_486`（EMERALD_DREAM） -/
def scorchingObserver : Card :=
  { name := "纵火眼魔", cost := 9,
    kind := .minion { atk := 7, hp := 9, rush := true, lifesteal := true, tribes := [.demon] } }

/-- 机械异种蝎 · Scorp-o-matic（中立，2 费随从，1/2）

战吼： 消灭一个攻击力小于或等于1的随从。 / Battlecry: Destroy a minion with 1 or less Attack.

卡牌 id：`LOOT_111`（LOOTAPALOOZA） -/
def scorpOMatic : Card :=
  { name := "机械异种蝎", cost := 2,
    kind := .minion { atk := 1, hp := 2, tribes := [.mech, .beast], battlecry := some (.target (.such .minion (.atkAtMost 1)) [.destroy]) } }

/-- 废料场巨像 · Scrapyard Colossus（中立，10 费随从，7/7）

嘲讽，亡语：召唤一个7/7并具有嘲讽的邪爆巨像。 / Taunt Deathrattle: Summon a 7/7 Felcracked Colossus with Taunt.

卡牌 id：`BT_155`（BLACK_TEMPLE） -/
def scrapyardColossus : Card :=
  { name := "废料场巨像", cost := 10,
    kind := .minion { atk := 7, hp := 7, taunt := true, tribes := [.elemental], deathrattle := some (.summon 1 Tokens.felcrackedColossus false) } }

/-- 废旧螺栓机甲 · Screwjank Clunker（战士，4 费随从，2/5）

战吼：使一个友方机械获得+2/+2。 / Battlecry: Give a friendly Mech +2/+2.

卡牌 id：`GVG_055`（GVG） -/
def screwjankClunker : Card :=
  { name := "废旧螺栓机甲", cost := 4,
    kind := .minion { atk := 2, hp := 5, tribes := [.mech], battlecry := some (.target (.such .friendlyMinion (.tribe .mech)) [.buff 2 2]) } }

/-- 灼热裂隙 · Searing Fissure（战士，2 费法术）

对所有随从造成1点伤害。在本回合中，使你的英雄获得+3攻击力。 / Deal 1 damage to all minions. Give your hero +3 Attack this turn.

卡牌 id：`CATA_582`（CATACLYSM） -/
def searingFissure : Card :=
  { name := "灼热裂隙", cost := 2,
    kind := .spell (.both (.all .allMinions [.damage 1]) (.all .myHeroOnly [.tempAtk 3])) }

/-- 森金持盾卫士 · Sen'jin Shieldmasta（中立，4 费随从，3/5）

嘲讽 / Taunt

卡牌 id：`CORE_CS2_179`（CORE）、`CS2_179`（LEGACY）、`VAN_CS2_179`（VANILLA） -/
def senjinShieldmasta : Card :=
  { name := "森金持盾卫士", cost := 4,
    kind := .minion { atk := 3, hp := 5, taunt := true } }

/-- 海蛇蛋 · Serpent Egg（中立，2 费随从，0/3）

亡语：召唤一条3/4的海蛇。 / Deathrattle: Summon a 3/4 Sea Serpent.

卡牌 id：`ULD_174`（ULDUM） -/
def serpentEgg : Card :=
  { name := "海蛇蛋", cost := 2,
    kind := .minion { atk := 0, hp := 3, deathrattle := some (.summon 1 Tokens.seaSerpent false) } }

/-- 毒蛇守卫 · Serpent Ward（中立，2 费随从，0/2）

在你的回合结束时，对敌方英雄造成2点伤害。 / At the end of your turn, deal 2 damage to the enemy hero.

卡牌 id：`TRL_057`（TROLL） -/
def serpentWard : Card :=
  { name := "毒蛇守卫", cost := 2,
    kind := .minion { atk := 0, hp := 2, tribes := [.totem], trigger := some { event := .endOfTurn, reaction := .hero false [.damage 2] } } }

/-- 祖拉玛特的仆从 · Servant of Zuramat（牧师，1 费随从，1/2）

战吼： 沉默一个随从。 / Battlecry: Silence a minion.

卡牌 id：`BE_228`（BE） -/
def servantOfZuramat : Card :=
  { name := "祖拉玛特的仆从", cost := 1,
    kind := .minion { atk := 1, hp := 2, battlecry := some (.target .minion [.silence]) } }

/-- 下水道爬行者 · Sewer Crawler（中立，3 费随从，1/1）

战吼：召唤一个2/3的巨鼠。 / Battlecry: Summon a 2/3 Giant Rat.

卡牌 id：`LOOT_069`（LOOTAPALOOZA） -/
def sewerCrawler : Card :=
  { name := "下水道爬行者", cost := 3,
    kind := .minion { atk := 1, hp := 1, battlecry := some (.summon 1 Tokens.giantRat false) } }

/-- 下水道小鬼 · Sewer Imp（中立，6 费随从，4/6）

嘲讽。亡语：对所有敌人造成2点伤害。 / Taunt Deathrattle: Deal 2 damage to all enemies.

卡牌 id：`JAIL_007`（ESCAPEFROM_VIOLET_HOLD） -/
def sewerImp : Card :=
  { name := "下水道小鬼", cost := 6,
    kind := .minion { atk := 4, hp := 6, taunt := true, tribes := [.demon], deathrattle := some (.all .enemies [.damage 2]) } }

/-- 时光之末的阴影 · Shade of the End Time（潜行者、萨满祭司，3 费随从，3/3）

潜行。法术伤害+1 / Stealth Spell Damage +1

卡牌 id：`END_031`（TIME_TRAVEL） -/
def shadeOfTheEndTime : Card :=
  { name := "时光之末的阴影", cost := 3,
    kind := .minion { atk := 3, hp := 3, stealth := true, spellDamage := 1, tribes := [.undead] } }

/-- 影踪骁骑兵 · Shado-Pan Rider（潜行者，5 费随从，3/7）

连击： 获得+4攻击力。 / Combo: Gain +4 Attack.

卡牌 id：`AT_028`（TGT）、`WON_316`（WONDERS） -/
def shadoPanRider : Card :=
  { name := "影踪骁骑兵", cost := 5,
    kind := .combo (.minion { atk := 3, hp := 7 }) (.minion { atk := 7, hp := 7 }) }

/-- 暗影箭 · Shadow Bolt（术士，3 费法术）

对一个随从造成4点伤害。 / Deal 4 damage to a minion.

卡牌 id：`CS2_057`（LEGACY）、`VAN_CS2_057`（VANILLA） -/
def shadowBolt : Card :=
  { name := "暗影箭", cost := 3,
    kind := .spell (.target .minion [.damage 4]) }

/-- 暗影暴怒者 · Shadow Rager（潜行者，3 费随从，5/1）

潜行 / Stealth

卡牌 id：`CFM_636`（GANGS） -/
def shadowRager : Card :=
  { name := "暗影暴怒者", cost := 3,
    kind := .minion { atk := 5, hp := 1, stealth := true, tribes := [.undead] } }

/-- 暗影视界 · Shadow Visions（牧师，2 费法术）

从你的牌库中发现一张法术牌的复制。 / Discover a copy of a spell in your deck.

卡牌 id：`UNG_029`（UNGORO） -/
def shadowVisions : Card :=
  { name := "暗影视界", cost := 2,
    kind := .spell (.draw 0),
    discover := some { source := .deckCopy, filter := .spell } }

/-- 暗言术：灭 · Shadow Word: Death（牧师，2 费法术）

消灭一个攻击力大于或等于5的随从。 / Destroy a minion with 5 or more Attack.

卡牌 id：`EX1_622`（LEGACY）、`CORE_EX1_622`（CORE_HIDDEN） -/
def shadowWordDeath : Card :=
  { name := "暗言术：灭", cost := 2,
    kind := .spell (.target (.such .minion (.atkAtLeast 5)) [.destroy]) }

/-- 暗言术：灭 · Shadow Word: Death（牧师，3 费法术）

消灭一个攻击力大于或等于5的随从。 / Destroy a minion with 5 or more Attack.

卡牌 id：`VAN_EX1_622`（VANILLA） -/
def shadowWordDeath_vanilla : Card :=
  { name := "暗言术：灭", cost := 3,
    kind := .spell (.target (.such .minion (.atkAtLeast 5)) [.destroy]) }

/-- 暗言术：痛 · Shadow Word: Pain（牧师，2 费法术）

消灭一个攻击力小于或等于3的随从。 / Destroy a minion with 3 or less Attack.

卡牌 id：`CS2_234`（LEGACY）、`VAN_CS2_234`（VANILLA）、`CORE_CS2_234`（CORE_HIDDEN） -/
def shadowWordPain : Card :=
  { name := "暗言术：痛", cost := 2,
    kind := .spell (.target (.such .minion (.atkAtMost 3)) [.destroy]) }

/-- 暗影之刃 · Shadowblade（潜行者，3 费武器，3/2）

战吼：在本回合中，你的英雄免疫。 / Battlecry: Your hero is Immune this turn.

卡牌 id：`ICC_850`（ICECROWN）、`CORE_ICC_850`（CORE_HIDDEN） -/
def shadowblade : Card :=
  { name := "暗影之刃", cost := 3,
    kind := .weapon { atk := 3, durability := 2, battlecry := some (.all .myHeroOnly [.immune]) } }

/-- 暗影投弹手 · Shadowbomber（牧师，1 费随从，3/1）

战吼：对每个英雄造成3点伤害。 / Battlecry: Deal 3 damage to each hero.

卡牌 id：`GVG_009`（GVG）、`WON_062`（WONDERS） -/
def shadowbomber : Card :=
  { name := "暗影投弹手", cost := 1,
    kind := .minion { atk := 3, hp := 1, battlecry := some (.all .heroes [.damage 3]) } }

/-- 暗影之灵 · Shadowed Spirit（牧师，3 费随从，4/3）

亡语：对敌方英雄造成3点伤害。 / Deathrattle: Deal 3 damage to the enemy hero.

卡牌 id：`LEG_CS3_013`（LEGACY）、`CS3_013`（CORE_HIDDEN） -/
def shadowedSpirit : Card :=
  { name := "暗影之灵", cost := 3,
    kind := .minion { atk := 4, hp := 3, tribes := [.undead], deathrattle := some (.all .enemyHeroOnly [.damage 3]) } }

/-- 影蹄杀手 · Shadowhoof Slayer（恶魔猎手，1 费随从，2/1）

战吼：在本回合中，使你的英雄获得+1攻击力。 / Battlecry: Give your hero +1 Attack this turn.

卡牌 id：`BT_142`（LEGACY） -/
def shadowhoofSlayer : Card :=
  { name := "影蹄杀手", cost := 1,
    kind := .minion { atk := 2, hp := 1, tribes := [.demon], battlecry := some (.all .myHeroOnly [.tempAtk 1]) } }

/-- 蹒跚的肉用僵尸 · Shambling Chow（恶魔猎手，1 费随从，2/3）

突袭。亡语：对你的英雄造成4点伤害。 / Rush Deathrattle: Deal 4 damage to your hero.

卡牌 id：`NX2_024`（RETURN_OF_THE_LICH_KING） -/
def shamblingChow : Card :=
  { name := "蹒跚的肉用僵尸", cost := 1,
    kind := .minion { atk := 2, hp := 3, rush := true, tribes := [.undead], deathrattle := some (.all .myHeroOnly [.damage 4]) } }

/-- 破碎残阳祭司 · Shattered Sun Cleric（中立，3 费随从，3/2）

战吼：使一个友方随从获得+1/+1。 / Battlecry: Give a friendly minion +1/+1.

卡牌 id：`EX1_019`（LEGACY）、`VAN_EX1_019`（VANILLA） -/
def shatteredSunCleric : Card :=
  { name := "破碎残阳祭司", cost := 3,
    kind := .minion { atk := 3, hp := 2, battlecry := some (.target .friendlyMinion [.buff 1 1]) } }

/-- 变形神龟 · Shellshifter（德鲁伊，4 费随从，3/3）

抉择：变形成为5/3并具有潜行；或者变形成为3/5并具有嘲讽。 / Choose One - Transform into a 5/3 with Stealth; or a 3/5 with Taunt.

卡牌 id：`UNG_101`（UNGORO） -/
def shellshifter : Card :=
  { name := "变形神龟", cost := 4,
    kind := .choose (.minion { atk := 5, hp := 3, stealth := true }) (.minion { atk := 3, hp := 5, taunt := true }) }

/-- 盾牌格挡 · Shield Block（战士，2 费法术）

获得5点护甲值。抽一张牌。 / Gain 5 Armor. Draw a card.

卡牌 id：`CORE_EX1_606`（CORE）、`EX1_606`（LEGACY） -/
def shieldBlock : Card :=
  { name := "盾牌格挡", cost := 2,
    kind := .spell (.both (.gainArmor 5) (.draw 1)) }

/-- 盾牌格挡 · Shield Block（战士，3 费法术）

获得5点护甲值。抽一张牌。 / Gain 5 Armor. Draw a card.

卡牌 id：`VAN_EX1_606`（VANILLA） -/
def shieldBlock_vanilla : Card :=
  { name := "盾牌格挡", cost := 3,
    kind := .spell (.both (.gainArmor 5) (.draw 1)) }

/-- 阿斯卡拉之盾 · Shield of Askara（牧师，6 费随从，4/8）

嘲讽 吸血。圣盾 / Taunt Divine Shield Lifesteal

卡牌 id：`GDB_452`（SPACE） -/
def shieldOfAskara : Card :=
  { name := "阿斯卡拉之盾", cost := 6,
    kind := .minion { atk := 4, hp := 8, taunt := true, divineShield := true, lifesteal := true, tribes := [.draenei] } }

/-- 持盾卫士 · Shieldbearer（中立，1 费随从，0/4）

嘲讽 / Taunt

卡牌 id：`EX1_405`（EXPERT1） -/
def shieldbearer : Card :=
  { name := "持盾卫士", cost := 1,
    kind := .minion { atk := 0, hp := 4, taunt := true, tribes := [.draenei] } }

/-- 持盾卫士 · Shieldbearer（中立，1 费随从，0/4）

嘲讽 / Taunt

卡牌 id：`VAN_EX1_405`（VANILLA） -/
def shieldbearer_vanilla : Card :=
  { name := "持盾卫士", cost := 1,
    kind := .minion { atk := 0, hp := 4, taunt := true } }

/-- 护盾机器人 · Shielded Minibot（圣骑士，2 费随从，2/2）

圣盾 / Divine Shield

卡牌 id：`GVG_058`（GVG） -/
def shieldedMinibot : Card :=
  { name := "护盾机器人", cost := 2,
    kind := .minion { atk := 2, hp := 2, divineShield := true, tribes := [.mech] } }

/-- 盾甲侍女 · Shieldmaiden（战士，5 费随从，5/5）

战吼： 获得5点护甲值。 / Battlecry: Gain 5 Armor.

卡牌 id：`GVG_053`（GVG）、`CORE_GVG_053`（CORE_HIDDEN） -/
def shieldmaiden : Card :=
  { name := "盾甲侍女", cost := 5,
    kind := .minion { atk := 5, hp := 5, battlecry := some (.gainArmor 5) } }

/-- 毒刃 · Shiv（潜行者，2 费法术）

造成1点伤害。抽一张牌。 / Deal 1 damage. Draw a card.

卡牌 id：`CORE_EX1_278`（CORE）、`EX1_278`（LEGACY）、`VAN_EX1_278`（VANILLA） -/
def shiv : Card :=
  { name := "毒刃", cost := 2,
    kind := .spell (.both (.target .character [.damage 1]) (.draw 1)) }

/-- 炮火机甲 · Shotbot（圣骑士，2 费随从，2/2）

复生 / Reborn

卡牌 id：`YOD_010`（YEAR_OF_THE_DRAGON） -/
def shotbot : Card :=
  { name := "炮火机甲", cost := 2,
    kind := .minion { atk := 2, hp := 2, reborn := true, tribes := [.mech] } }

/-- 砸场游客 · Showstopper（中立，2 费随从，3/2）

亡语：沉默所有随从。 / Deathrattle: Silence all minions.

卡牌 id：`DMF_191`（DARKMOON_FAIRE） -/
def showstopper : Card :=
  { name := "砸场游客", cost := 2,
    kind := .minion { atk := 3, hp := 2, deathrattle := some (.all .allMinions [.silence]) } }

/-- 蘑菇酿酒师 · Shroom Brewer（中立，4 费随从，4/4）

战吼： 恢复4点生命值。 / Battlecry: Restore 4 Health.

卡牌 id：`LOOT_291`（LOOTAPALOOZA） -/
def shroomBrewer : Card :=
  { name := "蘑菇酿酒师", cost := 4,
    kind := .minion { atk := 4, hp := 4, battlecry := some (.target .character [.heal 4]) } }

/-- 军情七处特工 · SI:7 Agent（潜行者，3 费随从，3/3）

连击：造成3点伤害。 / Combo: Deal 3 damage.

卡牌 id：`CORE_EX1_134`（CORE）、`EX1_134`（EXPERT1） -/
def si7Agent : Card :=
  { name := "军情七处特工", cost := 3,
    kind := .combo (.minion { atk := 3, hp := 3 }) (.minion { atk := 3, hp := 3, battlecry := some (.target .character [.damage 3]) }) }

/-- 军情七处特工 · SI:7 Agent（潜行者，3 费随从，3/3）

连击：造成2点伤害。 / Combo: Deal 2 damage.

卡牌 id：`VAN_EX1_134`（VANILLA） -/
def si7Agent_vanilla : Card :=
  { name := "军情七处特工", cost := 3,
    kind := .combo (.minion { atk := 3, hp := 3 }) (.minion { atk := 3, hp := 3, battlecry := some (.target .character [.damage 2]) }) }

/-- 攻城恶魔 · Siegebreaker（术士，7 费随从，5/8）

嘲讽 你的其他恶魔拥有+1攻击力。 / Taunt Your other Demons have +1 Attack.

卡牌 id：`EX1_185`（LEGACY） -/
def siegebreaker : Card :=
  { name := "攻城恶魔", cost := 7,
    kind := .minion { atk := 5, hp := 8, taunt := true, tribes := [.demon], aura := some (.tribeAtk .demon 1) } }

/-- 沉默 · Silence（牧师，0 费法术）

沉默一个随从。 / Silence a minion.

卡牌 id：`EX1_332`（EXPERT1）、`VAN_EX1_332`（VANILLA） -/
def silence : Card :=
  { name := "沉默", cost := 0,
    kind := .spell (.target .minion [.silence]) }

/-- 沉默的骑士 · Silent Knight（中立，3 费随从，2/2）

潜行 圣盾 / Stealth Divine Shield

卡牌 id：`AT_095`（TGT） -/
def silentKnight : Card :=
  { name := "沉默的骑士", cost := 3,
    kind := .minion { atk := 2, hp := 2, divineShield := true, stealth := true } }

/-- 白银之手骑士 · Silver Hand Knight（中立，5 费随从，4/4）

战吼：召唤一个2/2的侍从。 / Battlecry: Summon a 2/2 Squire.

卡牌 id：`CS2_151`（EXPERT1）、`VAN_CS2_151`（VANILLA） -/
def silverHandKnight : Card :=
  { name := "白银之手骑士", cost := 5,
    kind := .minion { atk := 4, hp := 4, battlecry := some (.summon 1 Tokens.squire false) } }

/-- 银背族长 · Silverback Patriarch（中立，3 费随从，1/4）

嘲讽 / Taunt

卡牌 id：`CS2_127`（LEGACY）、`VAN_CS2_127`（VANILLA） -/
def silverbackPatriarch : Card :=
  { name := "银背族长", cost := 3,
    kind := .minion { atk := 1, hp := 4, taunt := true, tribes := [.beast] } }

/-- 银怒坚兵 · Silverfury Stalwart（战士，6 费随从，4/8）

突袭。扰魔。嘲讽 / Rush Elusive Taunt

卡牌 id：`RLK_602`（RETURN_OF_THE_LICH_KING） -/
def silverfuryStalwart : Card :=
  { name := "银怒坚兵", cost := 6,
    kind := .minion { atk := 4, hp := 8, taunt := true, rush := true, elusive := true } }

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
    kind := .spell (.all .enemyHeroOnly [.damage 3]) }

/-- 罪碑图腾 · Sinstone Totem（中立，1 费随从，0/3）

在你的回合结束时，获得+1生命值。 / At the end of your turn, gain +1 Health.

卡牌 id：`REV_839`（REVENDRETH）、`CORE_REV_839`（CORE_HIDDEN） -/
def sinstoneTotem : Card :=
  { name := "罪碑图腾", cost := 1,
    kind := .minion { atk := 0, hp := 3, tribes := [.totem], trigger := some { event := .endOfTurn, reaction := .gain 0 1 } } }

/-- 灵魂虹吸 · Siphon Soul（术士，4 费法术）

消灭一个随从，为你的英雄恢复3点生命值。 / Destroy a minion. Restore 3 Health to your hero.

卡牌 id：`CORE_EX1_309`（CORE）、`EX1_309`（EXPERT1） -/
def siphonSoul : Card :=
  { name := "灵魂虹吸", cost := 4,
    kind := .spell (.both (.target .minion [.destroy]) (.all .myHeroOnly [.heal 3])) }

/-- 灵魂虹吸 · Siphon Soul（术士，6 费法术）

消灭一个随从，为你的英雄恢复3点生命值。 / Destroy a minion. Restore 3 Health to your hero.

卡牌 id：`VAN_EX1_309`（VANILLA） -/
def siphonSoul_vanilla : Card :=
  { name := "灵魂虹吸", cost := 6,
    kind := .spell (.both (.target .minion [.destroy]) (.all .myHeroOnly [.heal 3])) }

/-- 空中私掠者 · Skyvateer（潜行者，2 费随从，1/3）

潜行 亡语：抽一张牌。 / Stealth Deathrattle: Draw a card.

卡牌 id：`YOD_016`（YEAR_OF_THE_DRAGON） -/
def skyvateer : Card :=
  { name := "空中私掠者", cost := 2,
    kind := .minion { atk := 1, hp := 3, stealth := true, tribes := [.pirate], deathrattle := some (.draw 1) } }

/-- 贪睡巨龙 · Sleepy Dragon（中立，9 费随从，6/12）

嘲讽 / Taunt

卡牌 id：`CORE_LOOT_137`（CORE）、`LOOT_137`（LOOTAPALOOZA） -/
def sleepyDragon : Card :=
  { name := "贪睡巨龙", cost := 9,
    kind := .minion { atk := 6, hp := 12, taunt := true, tribes := [.dragon] } }

/-- 毒蛇陷阱 · Snake Trap（猎人，2 费法术）

奥秘：当你的随从受到攻击时，召唤三条1/1的蛇。 / Secret: When one of your minions is attacked, summon three 1/1 Snakes.

卡牌 id：`EX1_554`（EXPERT1）、`VAN_EX1_554`（VANILLA）、`CORE_EX1_554`（CORE_HIDDEN） -/
def snakeTrap : Card :=
  { name := "毒蛇陷阱", cost := 2,
    kind := .secret { name := "毒蛇陷阱", trigger := .minionAttacked, action := .effect (.summon 3 Tokens.snake false) } }

/-- 狙击 · Snipe（猎人，2 费法术）

奥秘：在你的对手使用一张随从牌后，对该随从造成6点伤害。 / Secret: After your opponent plays a minion, deal 6 damage to it.

卡牌 id：`EX1_609`（EXPERT1）、`WON_018`（WONDERS） -/
def snipe : Card :=
  { name := "狙击", cost := 2,
    kind := .secret { name := "狙击", trigger := .minionPlayed, action := .damageIt 6 } }

/-- 狙击 · Snipe（猎人，2 费法术）

奥秘：在你的对手使用一张随从牌后，对该随从造成4点伤害。 / Secret: After your opponent plays a minion, deal 4 damage to it.

卡牌 id：`VAN_EX1_609`（VANILLA） -/
def snipe_vanilla : Card :=
  { name := "狙击", cost := 2,
    kind := .secret { name := "狙击", trigger := .minionPlayed, action := .damageIt 4 } }

/-- 雪鳍企鹅 · Snowflipper Penguin（中立，0 费随从，1/1）

卡牌 id：`ICC_023`（ICECROWN）、`CORE_ICC_023`（CORE_HIDDEN） -/
def snowflipperPenguin : Card :=
  { name := "雪鳍企鹅", cost := 0,
    kind := .minion { atk := 1, hp := 1, tribes := [.beast] } }

/-- 深渊滑行者索苟斯 · Soggoth the Slitherer（中立，9 费随从，5/9）

嘲讽。扰魔 / Taunt Elusive

卡牌 id：`OG_340`（OG） -/
def soggothTheSlitherer : Card :=
  { name := "深渊滑行者索苟斯", cost := 9,
    kind := .minion { atk := 5, hp := 9, taunt := true, elusive := true } }

/-- 巫师学徒 · Sorcerer's Apprentice（法师，2 费随从，3/2）

你的法术的法力值消耗减少（1）点（但不能少于1点）。 / Your spells cost (1) less (but not less than 1).

卡牌 id：`EX1_608`（EXPERT1） -/
def sorcerersApprentice : Card :=
  { name := "巫师学徒", cost := 2,
    kind := .minion { atk := 3, hp := 2, aura := some (.spellCost 1 true) } }

/-- 巫师学徒 · Sorcerer's Apprentice（法师，2 费随从，3/2）

你的法术的法力值消耗减少（1）点。 / Your spells cost (1) less.

卡牌 id：`VAN_EX1_608`（VANILLA） -/
def sorcerersApprentice_vanilla : Card :=
  { name := "巫师学徒", cost := 2,
    kind := .minion { atk := 3, hp := 2, aura := some (.spellCost 1 false) } }

/-- 播种施肥 · Sow the Soil（德鲁伊，1 费法术）

抉择：使你的所有随从获得+1攻击力；或者召唤一个2/2的树人。 / Choose One - Give your minions +1 Attack; or Summon a 2/2 Treant.

卡牌 id：`SW_422`（STORMWIND） -/
def sowTheSoil : Card :=
  { name := "播种施肥", cost := 1,
    kind := .choose (.spell (.all .myMinionsOnly [.buff 1 0])) (.spell (.summon 1 Tokens.treant_2_2 false)) }

/-- 恩佐斯的子嗣 · Spawn of N'Zoth（中立，3 费随从，2/2）

亡语：使你的所有随从获得+1/+1。 / Deathrattle: Give your minions +1/+1.

卡牌 id：`OG_256`（OG） -/
def spawnOfNzoth : Card :=
  { name := "恩佐斯的子嗣", cost := 3,
    kind := .minion { atk := 2, hp := 2, deathrattle := some (.all .myMinionsOnly [.buff 1 1]) } }

/-- 鬼灵骑士 · Spectral Knight（中立，5 费随从，4/6）

扰魔 / Elusive

卡牌 id：`FP1_008`（NAXX） -/
def spectralKnight : Card :=
  { name := "鬼灵骑士", cost := 5,
    kind := .minion { atk := 4, hp := 6, elusive := true, tribes := [.undead] } }

/-- 鬼灵学徒 · Spectral Trainee（法师，3 费随从，1/4）

在你施放一个法术后，对所有敌方随从造成1点伤害。 / After you cast a spell, deal 1 damage to all enemy minions.

卡牌 id：`NX2_002`（RETURN_OF_THE_LICH_KING） -/
def spectralTrainee : Card :=
  { name := "鬼灵学徒", cost := 3,
    kind := .minion { atk := 1, hp := 4, tribes := [.undead], trigger := some { event := .afterSpell, reaction := .area .enemyMinionsOnly [.damage 1] } } }

/-- 破法者 · Spellbreaker（中立，4 费随从，4/3）

战吼： 沉默一个随从。 / Battlecry: Silence a minion.

卡牌 id：`EX1_048`（EXPERT1）、`VAN_EX1_048`（VANILLA） -/
def spellbreaker : Card :=
  { name := "破法者", cost := 4,
    kind := .minion { atk := 4, hp := 3, battlecry := some (.target .minion [.silence]) } }

/-- 蜘蛛骑手 · Spider Rider（德鲁伊，2 费随从，1/4）

在你的英雄攻击后，抽一张牌。 / After your hero attacks, draw a card.

卡牌 id：`JAIL_872`（ESCAPEFROM_VIOLET_HOLD） -/
def spiderRider : Card :=
  { name := "蜘蛛骑手", cost := 2,
    kind := .minion { atk := 1, hp := 4, trigger := some { event := .heroAttacks, reaction := .draw 1 } } }

/-- 蜘蛛坦克 · Spider Tank（中立，3 费随从，3/4）

卡牌 id：`GVG_044`（GVG）、`CORE_GVG_044`（CORE_HIDDEN） -/
def spiderTank : Card :=
  { name := "蜘蛛坦克", cost := 3,
    kind := .minion { atk := 3, hp := 4, tribes := [.mech] } }

/-- 弹簧火箭犬 · Spring Rocket（中立，3 费随从，2/1）

战吼：造成2点伤害。 / Battlecry: Deal 2 damage.

卡牌 id：`BOT_308`（BOOMSDAY） -/
def springRocket : Card :=
  { name := "弹簧火箭犬", cost := 3,
    kind := .minion { atk := 2, hp := 1, tribes := [.mech], battlecry := some (.target .character [.damage 2]) } }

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

/-- 间谍女郎 · Spymistress（潜行者，1 费随从，3/1）

潜行 / Stealth

卡牌 id：`CORE_BT_701`（CORE）、`BT_701`（BLACK_TEMPLE） -/
def spymistress : Card :=
  { name := "间谍女郎", cost := 1,
    kind := .minion { atk := 3, hp := 1, stealth := true } }

/-- 裂地触须 · Squirming Tentacle（中立，3 费随从，2/4）

嘲讽 / Taunt

卡牌 id：`OG_327`（OG） -/
def squirmingTentacle : Card :=
  { name := "裂地触须", cost := 3,
    kind := .minion { atk := 2, hp := 4, taunt := true } }

/-- 末日使者之杖 · Staff of the Endbringer（死亡骑士，3 费武器，1/6）

亡语：消灭所有随从。 / Deathrattle: Destroy all minions.

卡牌 id：`TLC_EVENT_402`（EVENT） -/
def staffOfTheEndbringer : Card :=
  { name := "末日使者之杖", cost := 3,
    kind := .weapon { atk := 1, durability := 6, deathrattle := some (.all .allMinions [.destroy]) } }

/-- 星辰坠落 · Starfall（德鲁伊，5 费法术）

抉择：对一个随从造成5点伤害；或者对所有敌方随从造成2点伤害。 / Choose One - Deal 5 damage to a minion; or 2 damage to all enemy minions.

卡牌 id：`NEW1_007`（EXPERT1）、`VAN_NEW1_007`（VANILLA） -/
def starfall : Card :=
  { name := "星辰坠落", cost := 5,
    kind := .choose (.spell (.target .minion [.damage 5])) (.spell (.all .enemyMinionsOnly [.damage 2])) }

/-- 星火术 · Starfire（德鲁伊，6 费法术）

造成5点伤害。抽一张牌。 / Deal 5 damage. Draw a card.

卡牌 id：`EX1_173`（LEGACY）、`VAN_EX1_173`（VANILLA） -/
def starfire : Card :=
  { name := "星火术", cost := 6,
    kind := .spell (.both (.target .character [.damage 5]) (.draw 1)) }

/-- 静电震击 · Static Shock（萨满祭司，0 费法术）

对一个随从造成1点伤害。在本回合中，使你的英雄获得+1攻击力。 / Deal 1 damage to a minion. Give your hero +1 Attack this turn.

卡牌 id：`TIME_218`（TIME_TRAVEL） -/
def staticShock : Card :=
  { name := "静电震击", cost := 0,
    kind := .spell (.both (.target .minion [.damage 1]) (.all .myHeroOnly [.tempAtk 1])) }

/-- 钢铁暴怒者 · Steel Rager（中立，4 费随从，5/1）

突袭 / Rush

卡牌 id：`BOT_603`（BOOMSDAY） -/
def steelRager : Card :=
  { name := "钢铁暴怒者", cost := 4,
    kind := .minion { atk := 5, hp := 1, rush := true, tribes := [.elemental, .mech] } }

/-- 剑龙 · Stegodon（中立，4 费随从，2/6）

嘲讽 / Taunt

卡牌 id：`UNG_810`（UNGORO） -/
def stegodon : Card :=
  { name := "剑龙", cost := 4,
    kind := .minion { atk := 2, hp := 6, taunt := true, tribes := [.beast] } }

/-- 卷轴管理者 · Steward of Scrolls（中立，5 费随从，4/4）

法术伤害+1 战吼：发现一张法术牌。 / Spell Damage +1 Battlecry: Discover a spell.

卡牌 id：`SCH_245`（SCHOLOMANCE） -/
def stewardOfScrolls : Card :=
  { name := "卷轴管理者", cost := 5,
    kind := .minion { atk := 4, hp := 4, spellDamage := 1, tribes := [.elemental] },
    discover := some { source := .pool, filter := .spell } }

/-- 缝合追踪者 · Stitched Tracker（猎人，3 费随从，2/2）

战吼： 从你的牌库中发现一张随从牌的复制。 / Battlecry: Discover a copy of a minion in your deck.

卡牌 id：`ICC_415`（ICECROWN）、`CORE_ICC_415`（CORE_HIDDEN） -/
def stitchedTracker : Card :=
  { name := "缝合追踪者", cost := 3,
    kind := .minion { atk := 2, hp := 2, tribes := [.undead] },
    discover := some { source := .deckCopy, filter := .minion } }

/-- 岩石幼龙 · Stone Drake（中立，6 费随从，2/8）

圣盾，嘲讽，吸血，扰魔。 / Divine Shield, Taunt, Lifesteal, Elusive

卡牌 id：`DEEP_006`（WILD_WEST） -/
def stoneDrake : Card :=
  { name := "岩石幼龙", cost := 6,
    kind := .minion { atk := 2, hp := 8, taunt := true, divineShield := true, lifesteal := true, elusive := true, tribes := [.elemental, .dragon] } }

/-- 石丘防御者 · Stonehill Defender（中立，3 费随从，1/5）

嘲讽，战吼： 发现一张具有嘲讽的随从牌。 / Taunt Battlecry: Discover a Taunt minion.

卡牌 id：`Core_UNG_072`（CORE）、`UNG_072`（UNGORO） -/
def stonehillDefender : Card :=
  { name := "石丘防御者", cost := 3,
    kind := .minion { atk := 1, hp := 5, taunt := true },
    discover := some { source := .pool, filter := .tauntMinion } }

/-- 石皮蜥蜴 · Stoneskin Basilisk（中立，3 费随从，1/1）

圣盾 剧毒 / Divine Shield Poisonous

卡牌 id：`LOOT_125`（LOOTAPALOOZA）、`CORE_LOOT_125`（CORE_HIDDEN） -/
def stoneskinBasilisk : Card :=
  { name := "石皮蜥蜴", cost := 3,
    kind := .minion { atk := 1, hp := 1, divineShield := true, poisonous := true, tribes := [.beast] } }

/-- 石牙野猪 · Stonetusk Boar（中立，1 费随从，1/1）

冲锋 / Charge

卡牌 id：`CS2_171`（LEGACY）、`VAN_CS2_171`（VANILLA） -/
def stonetuskBoar : Card :=
  { name := "石牙野猪", cost := 1,
    kind := .minion { atk := 1, hp := 1, charge := true, tribes := [.beast] } }

/-- 雷暴术 · Stormcrack（萨满祭司，2 费法术）

对一个随从造成4点伤害，过载：（1） / Deal 4 damage to a minion. Overload: (1)

卡牌 id：`OG_206`（OG） -/
def stormcrack : Card :=
  { name := "雷暴术", cost := 2,
    kind := .spell (.target .minion [.damage 4]),
    overload := 1 }

/-- 雷铸战斧 · Stormforged Axe（萨满祭司，2 费武器，2/3）

过载：（1） / Overload: (1)

卡牌 id：`EX1_247`（EXPERT1）、`VAN_EX1_247`（VANILLA） -/
def stormforgedAxe : Card :=
  { name := "雷铸战斧", cost := 2,
    kind := .weapon { atk := 2, durability := 3 },
    overload := 1 }

/-- 雷矛特种兵 · Stormpike Commando（中立，5 费随从，4/2）

战吼：造成2点伤害。 / Battlecry: Deal 2 damage.

卡牌 id：`CS2_150`（LEGACY）、`VAN_CS2_150`（VANILLA） -/
def stormpikeCommando : Card :=
  { name := "雷矛特种兵", cost := 5,
    kind := .minion { atk := 4, hp := 2, battlecry := some (.target .character [.damage 2]) } }

/-- 风暴狂怒 · Storm's Wrath（萨满祭司，1 费法术）

使你的所有随从获得+1/+1。过载：（1） / Give your minions +1/+1. Overload: (1)

卡牌 id：`DRG_215`（DRAGONS） -/
def stormsWrath : Card :=
  { name := "风暴狂怒", cost := 1,
    kind := .spell (.all .myMinionsOnly [.buff 1 1]),
    overload := 1 }

/-- 风暴打击 · Stormstrike（萨满祭司，3 费法术）

对一个随从造成3点伤害。在本回合中，使你的英雄获得+3攻击力。 / Deal 3 damage to a minion. Give your hero +3 Attack this turn.

卡牌 id：`DMF_702`（DARKMOON_FAIRE） -/
def stormstrike : Card :=
  { name := "风暴打击", cost := 3,
    kind := .spell (.both (.target .minion [.damage 3]) (.all .myHeroOnly [.tempAtk 3])) }

/-- 风暴看守 · Stormwatcher（中立，7 费随从，4/8）

风怒 / Windfury

卡牌 id：`UNG_813`（UNGORO）、`CORE_UNG_813`（CORE_HIDDEN） -/
def stormwatcher : Card :=
  { name := "风暴看守", cost := 7,
    kind := .minion { atk := 4, hp := 8, windfury := true, tribes := [.elemental] } }

/-- 暴风城海盗 · Stormwind Freebooter（战士，3 费随从，3/4）

战吼：在本回合中，使你的英雄获得+2攻击力。 / Battlecry: Give your hero +2 Attack this turn.

卡牌 id：`SW_093`（STORMWIND） -/
def stormwindFreebooter : Card :=
  { name := "暴风城海盗", cost := 3,
    kind := .minion { atk := 3, hp := 4, tribes := [.pirate], battlecry := some (.all .myHeroOnly [.tempAtk 2]) } }

/-- 暴风城骑士 · Stormwind Knight（中立，4 费随从，2/5）

冲锋 / Charge

卡牌 id：`CS2_131`（LEGACY）、`VAN_CS2_131`（VANILLA） -/
def stormwindKnight : Card :=
  { name := "暴风城骑士", cost := 4,
    kind := .minion { atk := 2, hp := 5, charge := true } }

/-- 荆棘谷猛虎 · Stranglethorn Tiger（中立，5 费随从，5/5）

潜行 / Stealth

卡牌 id：`CORE_EX1_028`（CORE）、`EX1_028`（EXPERT1）、`VAN_EX1_028`（VANILLA） -/
def stranglethornTiger : Card :=
  { name := "荆棘谷猛虎", cost := 5,
    kind := .minion { atk := 5, hp := 5, stealth := true, tribes := [.beast] } }

/-- 倔强的蜗牛 · Stubborn Gastropod（中立，2 费随从，1/3）

嘲讽 剧毒 / Taunt Poisonous

卡牌 id：`UNG_808`（UNGORO） -/
def stubbornGastropod : Card :=
  { name := "倔强的蜗牛", cost := 2,
    kind := .minion { atk := 1, hp := 3, taunt := true, poisonous := true, tribes := [.beast] } }

/-- 烈日行者 · Sunwalker（中立，6 费随从，4/5）

嘲讽 圣盾 / Taunt Divine Shield

卡牌 id：`EX1_032`（EXPERT1）、`VAN_EX1_032`（VANILLA） -/
def sunwalker : Card :=
  { name := "烈日行者", cost := 6,
    kind := .minion { atk := 4, hp := 5, taunt := true, divineShield := true } }

/-- 沼泽水蛭 · Swamp Leech（中立，1 费随从，2/1）

吸血 / Lifesteal

卡牌 id：`CORE_GIL_558`（CORE）、`GIL_558`（GILNEAS） -/
def swampLeech : Card :=
  { name := "沼泽水蛭", cost := 1,
    kind := .minion { atk := 2, hp := 1, lifesteal := true, tribes := [.beast] } }

/-- 剑盾猛攻 · Sword and Board（战士，1 费法术）

对一个随从造成2点伤害。获得2点护甲值。 / Deal 2 damage to a minion. Gain 2 Armor.

卡牌 id：`BT_233`（BLACK_TEMPLE） -/
def swordAndBoard : Card :=
  { name := "剑盾猛攻", cost := 1,
    kind := .spell (.both (.target .minion [.damage 2]) (.gainArmor 2)) }

/-- 被污染的狂热者 · Tainted Zealot（中立，2 费随从，1/1）

圣盾 法术伤害+1 / Divine Shield Spell Damage +1

卡牌 id：`ICC_913`（ICECROWN）、`CORE_ICC_913`（CORE_HIDDEN） -/
def taintedZealot : Card :=
  { name := "被污染的狂热者", cost := 2,
    kind := .minion { atk := 1, hp := 1, divineShield := true, spellDamage := 1, tribes := [.undead] } }

/-- 活动假人 · Target Dummy（中立，0 费随从，0/2）

嘲讽 / Taunt

卡牌 id：`GVG_093`（GVG） -/
def targetDummy : Card :=
  { name := "活动假人", cost := 0,
    kind := .minion { atk := 0, hp := 2, taunt := true, tribes := [.mech] } }

/-- 圣殿执行者 · Temple Enforcer（牧师，5 费随从，5/6）

战吼：使一个友方随从获得+3生命值。 / Battlecry: Give a friendly minion +3 Health.

卡牌 id：`EX1_623`（EXPERT1）、`CORE_EX1_623`（CORE_HIDDEN） -/
def templeEnforcer : Card :=
  { name := "圣殿执行者", cost := 5,
    kind := .minion { atk := 5, hp := 6, battlecry := some (.target .friendlyMinion [.buff 0 3]) } }

/-- 圣殿执行者 · Temple Enforcer（牧师，6 费随从，6/6）

战吼：使一个友方随从获得+3生命值。 / Battlecry: Give a friendly minion +3 Health.

卡牌 id：`VAN_EX1_623`（VANILLA） -/
def templeEnforcer_vanilla : Card :=
  { name := "圣殿执行者", cost := 6,
    kind := .minion { atk := 6, hp := 6, battlecry := some (.target .friendlyMinion [.buff 0 3]) } }

/-- 恩佐斯的触须 · Tentacle of N'Zoth（中立，1 费随从，1/1）

亡语：对所有随从造成1点伤害。 / Deathrattle: Deal 1 damage to all minions.

卡牌 id：`OG_151`（OG） -/
def tentacleOfNzoth : Card :=
  { name := "恩佐斯的触须", cost := 1,
    kind := .minion { atk := 1, hp := 1, deathrattle := some (.all .allMinions [.damage 1]) } }

/-- 逃脱的恐惧卫士 · Terrorguard Escapee（中立，3 费随从，3/7）

战吼：为你的对手召唤三个1/1的女猎手。 / Battlecry: Summon three 1/1 Huntresses for your opponent.

卡牌 id：`BT_159`（BLACK_TEMPLE） -/
def terrorguardEscapee : Card :=
  { name := "逃脱的恐惧卫士", cost := 3,
    kind := .minion { atk := 3, hp := 7, tribes := [.demon], battlecry := some (.summon 3 Tokens.huntress true) } }

/-- 比斯巨兽 · The Beast（中立，6 费随从，9/7）

亡语： 为你的对手召唤一个3/3的皮普·急智。 / Deathrattle: Summon a 3/3 Pip Quickwit for your opponent.

卡牌 id：`EX1_577`（EXPERT1） -/
def theBeast : Card :=
  { name := "比斯巨兽", cost := 6,
    kind := .minion { atk := 9, hp := 7, tribes := [.elemental, .beast], deathrattle := some (.summon 1 Tokens.pipQuickwit true) } }

/-- 比斯巨兽 · The Beast（中立，6 费随从，9/7）

亡语： 为你的对手召唤一个3/3的皮普·急智。 / Deathrattle: Summon a 3/3 Pip Quickwit for your opponent.

卡牌 id：`VAN_EX1_577`（VANILLA） -/
def theBeast_vanilla : Card :=
  { name := "比斯巨兽", cost := 6,
    kind := .minion { atk := 9, hp := 7, tribes := [.beast], deathrattle := some (.summon 1 Tokens.pipQuickwit true) } }

/-- 厚皮科多兽 · Thickhide Kodo（德鲁伊，4 费随从，3/5）

嘲讽，亡语：获得5点护甲值。 / Taunt Deathrattle: Gain 5 Armor.

卡牌 id：`BAR_535`（THE_BARRENS）、`CORE_BAR_535`（CORE_HIDDEN） -/
def thickhideKodo : Card :=
  { name := "厚皮科多兽", cost := 4,
    kind := .minion { atk := 3, hp := 5, taunt := true, tribes := [.beast], deathrattle := some (.gainArmor 5) } }

/-- 萨尔玛先知 · Thrallmar Farseer（中立，3 费随从，2/3）

风怒 / Windfury

卡牌 id：`EX1_021`（EXPERT1）、`VAN_EX1_021`（VANILLA） -/
def thrallmarFarseer : Card :=
  { name := "萨尔玛先知", cost := 3,
    kind := .minion { atk := 2, hp := 3, windfury := true } }

/-- 暗中生长 · Thrive in the Shadows（牧师，2 费法术）

从你的牌库中发现一张法术牌。 / Discover a spell from your deck.

卡牌 id：`LEG_CS3_028`（LEGACY）、`CS3_028`（CORE_HIDDEN） -/
def thriveInTheShadows : Card :=
  { name := "暗中生长", cost := 2,
    kind := .spell (.draw 0),
    discover := some { source := .deck, filter := .spell } }

/-- 潮汐亡魂 · Tidal Revenant（战士，8 费随从，5/8）

战吼：造成5点伤害。获得8点护甲值。 / Battlecry: Deal 5 damage. Gain 8 Armor.

卡牌 id：`TID_716`（THE_SUNKEN_CITY） -/
def tidalRevenant : Card :=
  { name := "潮汐亡魂", cost := 8,
    kind := .minion { atk := 5, hp := 8, tribes := [.elemental], battlecry := some (.both (.target .character [.damage 5]) (.gainArmor 8)) } }

/-- 森林狼 · Timber Wolf（猎人，1 费随从，1/2）

你的其他野兽拥有+1攻击力。 / Your other Beasts have +1 Attack.

卡牌 id：`DS1_175`（LEGACY） -/
def timberWolf : Card :=
  { name := "森林狼", cost := 1,
    kind := .minion { atk := 1, hp := 2, tribes := [.beast], aura := some (.tribeAtk .beast 1) } }

/-- 森林狼 · Timber Wolf（猎人，1 费随从，1/1）

你的其他野兽拥有+1攻击力。 / Your other Beasts have +1 Attack.

卡牌 id：`VAN_DS1_175`（VANILLA） -/
def timberWolf_vanilla : Card :=
  { name := "森林狼", cost := 1,
    kind := .minion { atk := 1, hp := 1, tribes := [.beast], aura := some (.tribeAtk .beast 1) } }

/-- 墓穴蜘蛛 · Tomb Spider（中立，4 费随从，3/3）

战吼：发现一张野兽牌。 / Battlecry: Discover a Beast.

卡牌 id：`LOE_047`（LOE） -/
def tombSpider : Card :=
  { name := "墓穴蜘蛛", cost := 4,
    kind := .minion { atk := 3, hp := 3, tribes := [.beast] },
    discover := some { source := .pool, filter := (.tribe .beast) } }

/-- 图腾魔像 · Totem Golem（萨满祭司，2 费随从，3/4）

过载：（1） / Overload: (1)

卡牌 id：`CORE_AT_052`（CORE）、`AT_052`（TGT） -/
def totemGolem : Card :=
  { name := "图腾魔像", cost := 2,
    kind := .minion { atk := 3, hp := 4, tribes := [.totem] },
    overload := 1 }

/-- 赛场观众 · Tournament Attendee（中立，1 费随从，2/1）

嘲讽 / Taunt

卡牌 id：`AT_097`（TGT） -/
def tournamentAttendee : Card :=
  { name := "赛场观众", cost := 1,
    kind := .minion { atk := 2, hp := 1, taunt := true } }

/-- 追踪术 · Tracking（猎人，1 费法术）

从你的牌库中发现一张牌。 / Discover a card from your deck.

卡牌 id：`CORE_DS1_184`（CORE）、`DS1_184`（LEGACY） -/
def tracking : Card :=
  { name := "追踪术", cost := 1,
    kind := .spell (.draw 0),
    discover := some { source := .deck, filter := .any } }

/-- 旅行医者 · Traveling Healer（中立，4 费随从，3/2）

圣盾，战吼：恢复3点生命值。 / Divine Shield Battlecry: Restore 3 Health.

卡牌 id：`DAL_078`（DALARAN） -/
def travelingHealer : Card :=
  { name := "旅行医者", cost := 4,
    kind := .minion { atk := 3, hp := 2, divineShield := true, battlecry := some (.target .character [.heal 3]) } }

/-- 宝藏守卫 · Treasure Guard（中立，3 费随从，1/5）

嘲讽，亡语：抽一张牌。 / Taunt Deathrattle: Draw a card.

卡牌 id：`TSC_938`（THE_SUNKEN_CITY） -/
def treasureGuard : Card :=
  { name := "宝藏守卫", cost := 3,
    kind := .minion { atk := 1, hp := 5, taunt := true, tribes := [.naga], deathrattle := some (.draw 1) } }

/-- 三条七 · Triple Sevens（潜行者，7 费法术）

对一个随从造成7点伤害。抽7张牌。 / Deal 7 damage to a minion. Draw 7 cards.

卡牌 id：`WW_410`（WILD_WEST） -/
def tripleSevens : Card :=
  { name := "三条七", cost := 7,
    kind := .spell (.both (.target .minion [.damage 7]) (.draw 7)) }

/-- 流亡穴居人 · Trogg Exile（中立，3 费随从，4/4）

突袭。战吼：对你的英雄造成4点伤害。 / Rush Battlecry: Deal 4 damage to your hero.

卡牌 id：`TTN_832`（TITANS） -/
def troggExile : Card :=
  { name := "流亡穴居人", cost := 3,
    kind := .minion { atk := 4, hp := 4, rush := true, battlecry := some (.all .myHeroOnly [.damage 4]) } }

/-- 穴居人食菌者 · Trogg Gloomeater（中立，5 费随从，1/5）

嘲讽 剧毒 / Taunt Poisonous

卡牌 id：`LOOT_315`（LOOTAPALOOZA） -/
def troggGloomeater : Card :=
  { name := "穴居人食菌者", cost := 5,
    kind := .minion { atk := 1, hp := 5, taunt := true, poisonous := true } }

/-- 坑道爆破师 · Tunnel Blaster（中立，7 费随从，3/7）

嘲讽，亡语：对所有随从造成3点伤害。 / Taunt Deathrattle: Deal 3 damage to all minions.

卡牌 id：`DAL_775`（DALARAN） -/
def tunnelBlaster : Card :=
  { name := "坑道爆破师", cost := 7,
    kind := .minion { atk := 3, hp := 7, taunt := true, deathrattle := some (.all .allMinions [.damage 3]) } }

/-- 暮光烈焰召唤者 · Twilight Flamecaller（法师，3 费随从，2/2）

战吼：对所有敌方随从造成1点伤害。 / Battlecry: Deal 1 damage to all enemy minions.

卡牌 id：`OG_083`（OG） -/
def twilightFlamecaller : Card :=
  { name := "暮光烈焰召唤者", cost := 3,
    kind := .minion { atk := 2, hp := 2, battlecry := some (.all .enemyMinionsOnly [.damage 1]) } }

/-- 暮色奔行豹 · Twilight Runner（德鲁伊，5 费随从，5/4）

潜行 每当本随从攻击，抽两张牌。 / Stealth Whenever this attacks, draw 2 cards.

卡牌 id：`SCH_616`（SCHOLOMANCE） -/
def twilightRunner : Card :=
  { name := "暮色奔行豹", cost := 5,
    kind := .minion { atk := 5, hp := 4, stealth := true, tribes := [.beast], trigger := some { event := .attacks, reaction := .draw 2 } } }

/-- 暮光召唤师 · Twilight Summoner（中立，4 费随从，1/1）

亡语：召唤一个5/5的无面破坏者。 / Deathrattle: Summon a 5/5 Faceless Destroyer.

卡牌 id：`OG_272`（OG） -/
def twilightSummoner : Card :=
  { name := "暮光召唤师", cost := 4,
    kind := .minion { atk := 1, hp := 1, deathrattle := some (.summon 1 Tokens.facelessDestroyer false) } }

/-- 扭曲的狼人 · Twisted Worgen（中立，2 费随从，3/1）

潜行 / Stealth

卡牌 id：`OG_247`（OG） -/
def twistedWorgen : Card :=
  { name := "扭曲的狼人", cost := 2,
    kind := .minion { atk := 3, hp := 1, stealth := true } }

/-- 扭曲虚空 · Twisting Nether（术士，8 费法术）

消灭所有随从。 / Destroy all minions.

卡牌 id：`VAN_EX1_312`（VANILLA） -/
def twistingNether : Card :=
  { name := "扭曲虚空", cost := 8,
    kind := .spell (.all .allMinions [.destroy]) }

/-- 泰拉图斯 · Tyrantus（德鲁伊，10 费随从，14/14）

嘲讽。扰魔 / Taunt Elusive

卡牌 id：`UNG_852`（UNGORO） -/
def tyrantus : Card :=
  { name := "泰拉图斯", cost := 10,
    kind := .minion { atk := 14, hp := 14, taunt := true, elusive := true, tribes := [.beast] } }

/-- 超巨摩天龙 · Ultragigasaur（中立，11 费随从，14/28）

卡牌 id：`TLC_248`（THE_LOST_CITY） -/
def ultragigasaur : Card :=
  { name := "超巨摩天龙", cost := 11,
    kind := .minion { atk := 14, hp := 28, tribes := [.beast] } }

/-- 摩天龙 · Ultrasaur（中立，10 费随从，7/14）

卡牌 id：`UNG_806`（UNGORO） -/
def ultrasaur : Card :=
  { name := "摩天龙", cost := 10,
    kind := .minion { atk := 7, hp := 14, tribes := [.beast] } }

/-- 棕红之翼 · Umberwing（恶魔猎手，2 费武器，1/2）

战吼：召唤两只1/1的邪翼蝠。 / Battlecry: Summon two 1/1 Felwings.

卡牌 id：`BT_922`（DEMON_HUNTER_INITIATE）、`CORE_BT_922`（CORE_HIDDEN） -/
def umberwing : Card :=
  { name := "棕红之翼", cost := 2,
    kind := .weapon { atk := 1, durability := 2, battlecry := some (.summon 2 Tokens.felwing false) } }

/-- 幽暗城勇士 · Undercity Valiant（潜行者，2 费随从，3/2）

连击：造成1点伤害。 / Combo: Deal 1 damage.

卡牌 id：`AT_030`（TGT） -/
def undercityValiant : Card :=
  { name := "幽暗城勇士", cost := 2,
    kind := .combo (.minion { atk := 3, hp := 2, tribes := [.undead] }) (.minion { atk := 3, hp := 2, tribes := [.undead], battlecry := some (.target .character [.damage 1]) }) }

/-- 无证药剂师 · Unlicensed Apothecary（术士，3 费随从，5/5）

在你召唤一个随从后，对你的英雄造成5点伤害。 / After you summon a minion, deal 5 damage to your hero.

卡牌 id：`CFM_900`（GANGS） -/
def unlicensedApothecary : Card :=
  { name := "无证药剂师", cost := 3,
    kind := .minion { atk := 5, hp := 5, tribes := [.demon], trigger := some { event := .summoned, reaction := .hero true [.damage 5] } } }

/-- 破铜烂铁机器人 · Unpowered Steambot（中立，4 费随从，0/9）

嘲讽 / Taunt

卡牌 id：`GIL_809`（GILNEAS） -/
def unpoweredSteambot : Card :=
  { name := "破铜烂铁机器人", cost := 4,
    kind := .minion { atk := 0, hp := 9, taunt := true, tribes := [.mech] } }

/-- 蹒跚的食尸鬼 · Unstable Ghoul（中立，2 费随从，1/3）

嘲讽，亡语：对所有随从造成1点伤害。 / Taunt. Deathrattle: Deal 1 damage to all minions.

卡牌 id：`FP1_024`（NAXX） -/
def unstableGhoul : Card :=
  { name := "蹒跚的食尸鬼", cost := 2,
    kind := .minion { atk := 1, hp := 3, taunt := true, tribes := [.undead], deathrattle := some (.all .allMinions [.damage 1]) } }

/-- 可升级机器人 · Upgradeable Framebot（中立，2 费随从，1/5）

卡牌 id：`BOT_309`（BOOMSDAY） -/
def upgradeableFramebot : Card :=
  { name := "可升级机器人", cost := 2,
    kind := .minion { atk := 1, hp := 5, tribes := [.mech] } }

/-- 蒸发 · Vaporize（法师，3 费法术）

奥秘：当一个随从攻击你的英雄，将其消灭。 / Secret: When a minion attacks your hero, destroy it.

卡牌 id：`EX1_594`（EXPERT1）、`VAN_EX1_594`（VANILLA） -/
def vaporize : Card :=
  { name := "蒸发", cost := 3,
    kind := .secret { name := "蒸发", trigger := .minionAttacksHero, action := .destroyIt } }

/-- 制毒师 · Venomancer（中立，5 费随从，2/5）

剧毒 / Poisonous

卡牌 id：`ICC_032`（ICECROWN）、`CORE_ICC_032`（CORE_HIDDEN） -/
def venomancer : Card :=
  { name := "制毒师", cost := 5,
    kind := .minion { atk := 2, hp := 5, poisonous := true, tribes := [.undead] } }

/-- 剧毒魔蝎 · Venomous Scorpid（中立，3 费随从，1/3）

剧毒 战吼：发现一张法术牌。 / Poisonous Battlecry: Discover a spell.

卡牌 id：`BAR_065`（THE_BARRENS） -/
def venomousScorpid : Card :=
  { name := "剧毒魔蝎", cost := 3,
    kind := .minion { atk := 1, hp := 3, poisonous := true, tribes := [.beast] },
    discover := some { source := .pool, filter := .spell } }

/-- 毒袭之弓 · Venomstrike Bow（猎人，4 费武器，1/2）

剧毒 / Poisonous

卡牌 id：`WC_037`（THE_BARRENS） -/
def venomstrikeBow : Card :=
  { name := "毒袭之弓", cost := 4,
    kind := .weapon { atk := 1, durability := 2, poisonous := true } }

/-- 凶恶的鳞皮兽 · Vicious Scalehide（中立，2 费随从，1/3）

吸血，突袭 / Lifesteal Rush

卡牌 id：`GIL_143`（GILNEAS） -/
def viciousScalehide : Card :=
  { name := "凶恶的鳞皮兽", cost := 2,
    kind := .minion { atk := 1, hp := 3, rush := true, lifesteal := true, tribes := [.beast] } }

/-- 邪巢诱捕蛛 · Vilebrood Skitterer（猎人，5 费随从，1/3）

剧毒，突袭 / Poisonous Rush

卡牌 id：`GIL_562`（GILNEAS） -/
def vilebroodSkitterer : Card :=
  { name := "邪巢诱捕蛛", cost := 5,
    kind := .minion { atk := 1, hp := 3, rush := true, poisonous := true, tribes := [.beast] } }

/-- 邪犬 · Vilefiend（中立，2 费随从，2/2）

吸血 / Lifesteal

卡牌 id：`ULD_450`（ULDUM） -/
def vilefiend : Card :=
  { name := "邪犬", cost := 2,
    kind := .minion { atk := 2, hp := 2, lifesteal := true, tribes := [.demon] } }

/-- 邪脊吞噬者 · Vilespine Slayer（潜行者，5 费随从，3/4）

连击： 消灭一个随从。 / Combo: Destroy a minion.

卡牌 id：`UNG_064`（UNGORO） -/
def vilespineSlayer : Card :=
  { name := "邪脊吞噬者", cost := 5,
    kind := .combo (.minion { atk := 3, hp := 4 }) (.minion { atk := 3, hp := 4, battlecry := some (.target .minion [.destroy]) }) }

/-- 紫罗兰教师 · Violet Teacher（中立，4 费随从，3/5）

每当你施放一个法术，召唤一个1/1的紫罗兰学徒。 / Whenever you cast a spell, summon a 1/1 Violet Apprentice.

卡牌 id：`NEW1_026`（EXPERT1）、`VAN_NEW1_026`（VANILLA）、`CORE_NEW1_026`（CORE_HIDDEN） -/
def violetTeacher : Card :=
  { name := "紫罗兰教师", cost := 4,
    kind := .minion { atk := 3, hp := 5, trigger := some { event := .castSpell, reaction := .summon 1 Tokens.violetApprentice } } }

/-- 紫罗兰典狱官 · Violet Warden（中立，6 费随从，4/7）

嘲讽 法术伤害+1 / Taunt Spell Damage +1

卡牌 id：`DAL_096`（DALARAN） -/
def violetWarden : Card :=
  { name := "紫罗兰典狱官", cost := 6,
    kind := .minion { atk := 4, hp := 7, taunt := true, spellDamage := 1 } }

/-- 紫色岩虫 · Violet Wurm（中立，8 费随从，7/7）

亡语：召唤七只1/1的肉虫。 / Deathrattle: Summon seven 1/1 Grubs.

卡牌 id：`LOOT_153`（LOOTAPALOOZA） -/
def violetWurm : Card :=
  { name := "紫色岩虫", cost := 8,
    kind := .minion { atk := 7, hp := 7, tribes := [.beast], deathrattle := some (.summon 7 Tokens.grub false) } }

/-- 兔妖教头 · Virmen Sensei（德鲁伊，4 费随从，4/4）

战吼：使一个友方野兽获得+3/+3。 / Battlecry: Give a friendly Beast +3/+3.

卡牌 id：`CFM_816`（GANGS）、`WON_300`（WONDERS） -/
def virmenSensei : Card :=
  { name := "兔妖教头", cost := 4,
    kind := .minion { atk := 4, hp := 4, battlecry := some (.target (.such .friendlyMinion (.tribe .beast)) [.buff 3 3]) } }

/-- 活力图腾 · Vitality Totem（萨满祭司，2 费随从，0/3）

在你的回合结束时，为你的英雄恢复4点生命值。 / At the end of your turn, restore 4 Health to your hero.

卡牌 id：`GVG_039`（GVG） -/
def vitalityTotem : Card :=
  { name := "活力图腾", cost := 2,
    kind := .minion { atk := 0, hp := 3, tribes := [.totem], trigger := some { event := .endOfTurn, reaction := .hero true [.heal 4] } } }

/-- 虚空行者 · Voidwalker（术士，1 费随从，1/3）

嘲讽 / Taunt

卡牌 id：`CS2_065`（LEGACY）、`VAN_CS2_065`（VANILLA）、`CORE_CS2_065`（CORE_HIDDEN） -/
def voidwalker : Card :=
  { name := "虚空行者", cost := 1,
    kind := .minion { atk := 1, hp := 3, taunt := true, tribes := [.demon] } }

/-- 火山药水 · Volcanic Potion（法师，3 费法术）

对所有随从造成2点伤害。 / Deal 2 damage to all minions.

卡牌 id：`CFM_065`（GANGS） -/
def volcanicPotion : Card :=
  { name := "火山药水", cost := 3,
    kind := .spell (.all .allMinions [.damage 2]) }

/-- 巫医 · Voodoo Doctor（中立，1 费随从，2/1）

战吼： 恢复2点生命值。 / Battlecry: Restore 2 Health.

卡牌 id：`CORE_EX1_011`（CORE）、`EX1_011`（LEGACY）、`VAN_EX1_011`（VANILLA） -/
def voodooDoctor : Card :=
  { name := "巫医", cost := 1,
    kind := .minion { atk := 2, hp := 1, battlecry := some (.target .character [.heal 2]) } }

/-- 粗俗的矮劣魔 · Vulgar Homunculus（术士，2 费随从，2/4）

嘲讽。战吼：对你的英雄造成2点伤害。 / Taunt Battlecry: Deal 2 damage to your hero.

卡牌 id：`CORE_LOOT_013`（CORE）、`LOOT_013`（LOOTAPALOOZA） -/
def vulgarHomunculus : Card :=
  { name := "粗俗的矮劣魔", cost := 2,
    kind := .minion { atk := 2, hp := 4, taunt := true, tribes := [.demon], battlecry := some (.all .myHeroOnly [.damage 2]) } }

/-- 走跳板 · Walk the Plank（潜行者，4 费法术）

消灭一个未受伤的随从。 / Destroy an undamaged minion.

卡牌 id：`TRL_157`（TROLL） -/
def walkThePlank : Card :=
  { name := "走跳板", cost := 4,
    kind := .spell (.target (.such .minion (.undamaged)) [.destroy]) }

/-- 活动喷泉 · Walking Fountain（萨满祭司，8 费随从，4/8）

吸血，突袭，风怒 / Lifesteal, Rush, Windfury

卡牌 id：`DAL_047`（DALARAN） -/
def walkingFountain : Card :=
  { name := "活动喷泉", cost := 8,
    kind := .minion { atk := 4, hp := 8, rush := true, windfury := true, lifesteal := true, tribes := [.elemental] } }

/-- 作战傀儡 · War Golem（中立，7 费随从，7/7）

卡牌 id：`CS2_186`（LEGACY）、`VAN_CS2_186`（VANILLA） -/
def warGolem : Card :=
  { name := "作战傀儡", cost := 7,
    kind := .minion { atk := 7, hp := 7 } }

/-- 战歌侦察骑兵 · Warsong Outrider（战士，4 费随从，5/4）

突袭 / Rush

卡牌 id：`CS3_030`（LEGACY）、`CORE_CS3_030`（CORE_HIDDEN） -/
def warsongOutrider : Card :=
  { name := "战歌侦察骑兵", cost := 4,
    kind := .minion { atk := 5, hp := 4, rush := true } }

/-- 废土刺客 · Wasteland Assassin（中立，5 费随从，4/2）

潜行，复生 / Stealth Reborn

卡牌 id：`ULD_274`（ULDUM） -/
def wastelandAssassin : Card :=
  { name := "废土刺客", cost := 5,
    kind := .minion { atk := 4, hp := 2, stealth := true, reborn := true, tribes := [.undead] } }

/-- 废土巨蝎 · Wasteland Scorpid（中立，7 费随从，3/9）

剧毒 / Poisonous

卡牌 id：`ULD_194`（ULDUM） -/
def wastelandScorpid : Card :=
  { name := "废土巨蝎", cost := 7,
    kind := .minion { atk := 3, hp := 9, poisonous := true, tribes := [.beast] } }

/-- 蜡油元素 · Wax Elemental（中立，1 费随从，0/2）

嘲讽 圣盾 / Taunt Divine Shield

卡牌 id：`LOOT_117`（LOOTAPALOOZA） -/
def waxElemental : Card :=
  { name := "蜡油元素", cost := 1,
    kind := .minion { atk := 0, hp := 2, taunt := true, divineShield := true, tribes := [.elemental] } }

/-- 青铜雏龙 · Whelp of the Bronze（中立，3 费随从，4/1）

吸血。圣盾 / Lifesteal Divine Shield

卡牌 id：`TIME_056`（TIME_TRAVEL） -/
def whelpOfTheBronze : Card :=
  { name := "青铜雏龙", cost := 3,
    kind := .minion { atk := 4, hp := 1, divineShield := true, lifesteal := true, tribes := [.dragon] } }

/-- 永恒雏龙 · Whelp of the Infinite（中立，3 费随从，1/4）

剧毒。复生 / Poisonous Reborn

卡牌 id：`TIME_045`（TIME_TRAVEL） -/
def whelpOfTheInfinite : Card :=
  { name := "永恒雏龙", cost := 3,
    kind := .minion { atk := 1, hp := 4, poisonous := true, reborn := true, tribes := [.dragon] } }

/-- 自动漩涡打击装置 · Whirling Zap-o-matic（萨满祭司，2 费随从，3/2）

风怒 / Windfury

卡牌 id：`GVG_037`（GVG） -/
def whirlingZapOMatic : Card :=
  { name := "自动漩涡打击装置", cost := 2,
    kind := .minion { atk := 3, hp := 2, windfury := true, tribes := [.mech] } }

/-- 旋风斩 · Whirlwind（战士，1 费法术）

对所有随从造成1点伤害。 / Deal 1 damage to ALL minions.

卡牌 id：`EX1_400`（LEGACY）、`VAN_EX1_400`（VANILLA）、`CORE_EX1_400`（CORE_HIDDEN） -/
def whirlwind : Card :=
  { name := "旋风斩", cost := 1,
    kind := .spell (.all .allMinions [.damage 1]) }

/-- 燃鬃·自走炮 · Wickerflame Burnbristle（圣骑士，3 费随从，3/3）

嘲讽 吸血。圣盾 / Taunt Divine Shield Lifesteal

卡牌 id：`CFM_815`（GANGS）、`WON_312`（WONDERS） -/
def wickerflameBurnbristle : Card :=
  { name := "燃鬃·自走炮", cost := 3,
    kind := .minion { atk := 3, hp := 3, taunt := true, divineShield := true, lifesteal := true } }

/-- 狂野炎术师 · Wild Pyromancer（中立，2 费随从，3/2）

在你施放一个法术后，对所有随从造成1点伤害。 / After you cast a spell, deal 1 damage to ALL minions.

卡牌 id：`CORE_NEW1_020`（CORE）、`NEW1_020`（EXPERT1） -/
def wildPyromancer : Card :=
  { name := "狂野炎术师", cost := 2,
    kind := .minion { atk := 3, hp := 2, tribes := [.undead], trigger := some { event := .afterSpell, reaction := .area .allMinions [.damage 1] } } }

/-- 狂野炎术师 · Wild Pyromancer（中立，2 费随从，3/2）

在你施放一个法术后，对所有随从造成1点伤害。 / After you cast a spell, deal 1 damage to ALL minions.

卡牌 id：`VAN_NEW1_020`（VANILLA） -/
def wildPyromancer_vanilla : Card :=
  { name := "狂野炎术师", cost := 2,
    kind := .minion { atk := 3, hp := 2, trigger := some { event := .afterSpell, reaction := .area .allMinions [.damage 1] } } }

/-- 风怒鹰身人 · Windfury Harpy（中立，6 费随从，4/5）

风怒 / Windfury

卡牌 id：`EX1_033`（EXPERT1）、`VAN_EX1_033`（VANILLA） -/
def windfuryHarpy : Card :=
  { name := "风怒鹰身人", cost := 6,
    kind := .minion { atk := 4, hp := 5, windfury := true } }

/-- 飞翼守护者 · Winged Guardian（德鲁伊，7 费随从，6/8）

嘲讽。复生。扰魔 / Taunt Reborn Elusive

卡牌 id：`YOD_003`（YEAR_OF_THE_DRAGON） -/
def wingedGuardian : Card :=
  { name := "飞翼守护者", cost := 7,
    kind := .minion { atk := 6, hp := 8, taunt := true, elusive := true, reborn := true, tribes := [.beast] } }

/-- 小精灵 · Wisp（中立，0 费随从，1/1）

卡牌 id：`CS2_231`（EXPERT1）、`CORE_CS2_231`（CORE_HIDDEN） -/
def wisp : Card :=
  { name := "小精灵", cost := 0,
    kind := .minion { atk := 1, hp := 1, tribes := [.undead] } }

/-- 小精灵 · Wisp（中立，0 费随从，1/1）

卡牌 id：`VAN_CS2_231`（VANILLA） -/
def wisp_vanilla : Card :=
  { name := "小精灵", cost := 0,
    kind := .minion { atk := 1, hp := 1 } }

/-- 上古之神的小精灵 · Wisps of the Old Gods（德鲁伊，7 费法术）

抉择：召唤七个1/1的小精灵；或者使你的所有随从获得+2/+2。 / Choose One - Summon seven 1/1 Wisps; or Give your minions +2/+2.

卡牌 id：`OG_195`（OG） -/
def wispsOfTheOldGods : Card :=
  { name := "上古之神的小精灵", cost := 7,
    kind := .choose (.spell (.summon 7 Tokens.wisp false)) (.spell (.all .myMinionsOnly [.buff 2 2])) }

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

/-- 狼人渗透者 · Worgen Infiltrator（中立，1 费随从，2/1）

潜行 / Stealth

卡牌 id：`CORE_EX1_010`（CORE）、`EX1_010`（EXPERT1）、`VAN_EX1_010`（VANILLA） -/
def worgenInfiltrator : Card :=
  { name := "狼人渗透者", cost := 1,
    kind := .minion { atk := 2, hp := 1, stealth := true } }

/-- 被缚的魔像 · Wrapped Golem（中立，7 费随从，7/5）

复生 在你的回合结束时，召唤一只1/1并具有嘲讽的甲虫。 / Reborn At the end of your turn, summon a 1/1 Scarab with Taunt.

卡牌 id：`ULD_215`（ULDUM） -/
def wrappedGolem : Card :=
  { name := "被缚的魔像", cost := 7,
    kind := .minion { atk := 7, hp := 5, reborn := true, tribes := [.undead], trigger := some { event := .endOfTurn, reaction := .summon 1 Tokens.scarab_1_1_taunt } } }

/-- 愤怒 · Wrath（德鲁伊，2 费法术）

抉择： 对一个随从造成3点伤害；或者造成1点伤害并抽一张牌。 / Choose One - Deal 3 damage to a minion; or 1 damage and draw a card.

卡牌 id：`CORE_EX1_154`（CORE）、`EX1_154`（EXPERT1）、`VAN_EX1_154`（VANILLA） -/
def wrath : Card :=
  { name := "愤怒", cost := 2,
    kind := .choose (.spell (.target .minion [.damage 3])) (.spell (.both (.target .minion [.damage 1]) (.draw 1))) }

/-- 失心农夫 · Wretched Tiller（中立，1 费随从，1/1）

每当本随从攻击时，对敌方英雄造成2点伤害。 / Whenever this minion attacks, deal 2 damage to the enemy hero.

卡牌 id：`ICC_468`（ICECROWN）、`CORE_ICC_468`（CORE_HIDDEN） -/
def wretchedTiller : Card :=
  { name := "失心农夫", cost := 1,
    kind := .minion { atk := 1, hp := 1, tribes := [.undead], trigger := some { event := .attacks, reaction := .hero false [.damage 2] } } }

/-- 幼龙鹰 · Young Dragonhawk（中立，1 费随从，1/1）

风怒 / Windfury

卡牌 id：`CS2_169`（EXPERT1）、`VAN_CS2_169`（VANILLA） -/
def youngDragonhawk : Card :=
  { name := "幼龙鹰", cost := 1,
    kind := .minion { atk := 1, hp := 1, windfury := true, tribes := [.beast] } }

/-- 肉用僵尸 · Zombie Chow（中立，1 费随从，2/3）

亡语：为敌方英雄恢复5点生命值。 / Deathrattle: Restore 5 Health to the enemy hero.

卡牌 id：`FP1_001`（NAXX） -/
def zombieChow : Card :=
  { name := "肉用僵尸", cost := 1,
    kind := .minion { atk := 2, hp := 3, tribes := [.undead], deathrattle := some (.all .enemyHeroOnly [.heal 5]) } }

/-- 收录的所有卡牌（每个定义一项） -/
def all : List Card :=
  [abomination,
   abomination_vanilla,
   abusiveSergeant,
   abusiveSergeant_vanilla,
   acherusVeteran,
   acolyteOfAgony,
   acolyteOfPain,
   acolyteOfPain_vanilla,
   acupuncture,
   airElemental,
   alakirTheWindlord,
   alakirTheWindlord_vanilla,
   aldrachiWarblades,
   allTerrainVoidhound,
   amaniWarBear,
   amberWatcher,
   amgamRager,
   amphibiousElixir,
   amplifiedElekk,
   ancestralGuardian,
   ancestralKnowledge,
   ancientOfBlossoms,
   ancientOfLore,
   ancientOfLore_vanilla,
   ancientOfWar,
   ancientTotem,
   annoyOTron,
   anodizedRoboCub,
   anomalus,
   antiqueHealbot,
   arcaneDevourer,
   arcaneExplosion,
   arcaneIntellect,
   arcaneMissiles,
   arcaneNullifierX21,
   arcaneServant,
   arcaneShot,
   arcaniteReaper,
   archmage,
   arenaTreasureChest,
   argentCommander,
   argentHorserider,
   argentSquire,
   armorsmith,
   ashtongueBattlelord,
   assassinate,
   assassinate_vanilla,
   assassinsBlade,
   assassinsBlade_vanilla,
   attorneyAtMaw,
   avatarOfDestruction,
   avengingWrath,
   axeFlinger,
   azureDrake,
   azureDrake_vanilla,
   backfire,
   backroomBouncer,
   backstab,
   backstreetLeper,
   barkskin,
   bash,
   battlefiend,
   battlewornVanguard,
   beakeredLightning,
   beamingSidekick,
   bearshark,
   beetlemancy,
   benevolentDjinn,
   bigGameHunter,
   bigOlWhelp,
   bilefinTidehunter,
   bite,
   bittertideHydra,
   bladedCultist,
   blazingBattlemage,
   blessingOfKings,
   blessingOfMight,
   blizzard,
   bloatedPython,
   bloatray,
   bloodRazor,
   bloodTrollSapper,
   bloodboundImp,
   bloodclaw,
   bloodfenRaptor,
   bloodiedKnight,
   bloodlust,
   bloodmageThalnos,
   bloodmageThalnos_vanilla,
   bloodsailRecruiter,
   bloodworm,
   blowgillSniper,
   bluegillWarrior,
   bogCreeper,
   boneWraith,
   bonechewerBrawler,
   bonechewerVanguard,
   boomkin,
   bootyBayBodyguard,
   boulderfistOgre,
   brassElemental,
   brazenZealot,
   bronzeExplorer,
   bullDozer,
   burlyShovelfist,
   burningBladeAcolyte,
   cactusRager,
   cairneBloodhoof,
   cairneBloodhoof_vanilla,
   callInTheFinishers,
   candleshot,
   candletaker,
   capturedJormungar,
   cargoGuard,
   carrionGrub,
   cauldronElemental,
   chaosNova,
   chaosStrike,
   chillbladeChampion,
   chillwindYeti,
   cinderstorm,
   circleOfHealing,
   cityArchitect,
   claw,
   cloakscaleChemist,
   clockworkKnight,
   coldBlood,
   coldtoothYeti,
   colossusOfTheMoon,
   consecration,
   consecration_vanilla,
   coolGhoul,
   coreHound,
   coreHound_vanilla,
   corneredSentry,
   corruptedAshbringer,
   corruptedHealbot,
   counterfeitCoin,
   counterspell,
   crazedChemist,
   critterCaretaker,
   crushingHand,
   cryptLord,
   crystalPower,
   crystallineGolem,
   crystallizer,
   cultMaster,
   cultMaster_vanilla,
   dalaranCrusader,
   dalaranMage,
   darkIronDwarf,
   darkPact,
   darkPeddler,
   darkscaleHealer,
   darkscaleHealer_vanilla,
   darkshireAlchemist,
   darkshireCouncilman,
   darkspearBerserker,
   deadscaleKnight,
   deathsBite,
   deathsHeadCultist,
   deathspeaker,
   defiasRingleader,
   demonfuse,
   derangedDoctor,
   deskImp,
   desperatePrayer,
   despicableDreadlord,
   devastate,
   devilsaurEgg,
   direMole,
   direWolfAlpha,
   dirtyTricks,
   divineHymn,
   divineRager,
   divineStrength,
   doomhammer,
   dragonlingMechanic,
   dragonmawSkyStalker,
   dragonslayer,
   drainLife,
   drakkariDefender,
   dreadscale,
   dreamRager,
   druidOfTheClaw,
   druidOfTheClaw_vanilla,
   druidOfTheFlame,
   druidOfTheReef,
   druidOfTheSaber,
   druidOfTheScythe,
   druidOfTheSwarm,
   duskboar,
   dustDevil,
   dustDevil_vanilla,
   eMPOperative,
   earthElemental,
   earthElemental_vanilla,
   earthRevenant,
   earthShock,
   earthenDrake,
   earthenRingFarseer,
   eccentricScribe,
   eggnapper,
   eldritchHorror,
   elvenArcher,
   emeraldExplorer,
   emeraldReaver,
   emeraldSkytalon,
   emperorCobra,
   enchantedRaven,
   eterniumRover,
   etherealConjurer,
   evasiveChimaera,
   evasiveDrakonid,
   evasiveFeywing,
   evasiveWyrm,
   evergreenStag,
   evilHeckler,
   eviscerate,
   execute,
   explodingBloatbat,
   explosiveSheep,
   explosiveTrap,
   facelessBehemoth,
   faerieDragon,
   faithfulLumi,
   fallenSunCleric,
   fanOfKnives,
   fanOfKnives_vanilla,
   fantasticFirebird,
   fearsomeDoomguard,
   felfirePotion,
   felrattler,
   felsoulInquisitor,
   fenCreeper,
   feralRage,
   feralSpirit,
   feralSpirit_vanilla,
   fiendishCircle,
   fierceMonkey,
   fieryWarAxe,
   filletfighter,
   fireElemental,
   fireElemental_vanilla,
   firePlumePhoenix,
   fireball,
   fizzyElemental,
   flagRunner,
   flameImp,
   flameLance,
   flamestrike,
   flamestrike_vanilla,
   flametongueTotem,
   flamewreathedFaceless,
   flankingStrike,
   flashHeal,
   flashOfLight,
   flesheatingGhoul,
   flesheatingGhoul_vanilla,
   flyingMachine,
   focusedWill,
   forQuelthalas,
   forceTankMax,
   formerChamp,
   frazzledFreshman,
   friendlyBartender,
   frightenedFlunky,
   frigidSnobold,
   frostElemental,
   frostElemental_vanilla,
   frostNova,
   frostShock,
   frostbolt,
   frostwolfGrunt,
   frothingBerserker,
   fungalEnchanter,
   furiousEttin,
   gadgetzanAuctioneer,
   gadgetzanAuctioneer_vanilla,
   gadgetzanSocialite,
   ghostlyCharger,
   ghostlyStrike,
   giantMastodon,
   giantTumbleweed,
   giantWasp,
   gilblinStalker,
   gladiatorsLongbow,
   gnash,
   gnomereganInfantry,
   gnomishInventor,
   goblinBomb,
   goldPanner,
   goldenScarab,
   goldshireFootman,
   graftedKnight,
   grimNecromancer,
   grimRally,
   grimoireOfSacrifice,
   grimscaleOracle,
   grookFuMaster,
   grotesqueDragonhawk,
   guardianOfKings,
   guardianOfKings_vanilla,
   gurubashiBerserker,
   gurubashiBerserker_vanilla,
   gyrocopter,
   hammerOfTheNaaru,
   hammerOfWrath,
   hammerOfWrath_vanilla,
   handOfAdal,
   harvestGolem,
   hauntedCreeper,
   healingTouch,
   hecklefangHyena,
   hellfire,
   hellfire_vanilla,
   hemetNesingwary,
   henchClanHogsteed,
   henchClanShadequill,
   henchClanSneak,
   heroicStrike,
   hiddenGem,
   hiddenWisdom,
   hippogryph,
   hiredGun,
   hogger,
   hoggerDoomOfElwynn,
   holyFire,
   holyLight,
   holyLight_vanilla,
   holyNova,
   holyNova_vanilla,
   holyRipple,
   holySmite,
   holySmite_vanilla,
   hookedScimitar,
   hotSpringGuardian,
   iceBarrier,
   iceBlock,
   iceRager,
   icyTouch,
   impGangBoss,
   infectedPeasant,
   infestedTauren,
   infestedWolf,
   innerDemon,
   innervate,
   innervate_vanilla,
   ironHide,
   ironbarkProtector,
   ironbeakOwl,
   ironbeakOwl_vanilla,
   ironforgeRifleman,
   ironfurGrizzly,
   jeweledScarab,
   jinyuWaterspeaker,
   judiciousJunior,
   junglePanther,
   kabalSongstealer,
   kabalTalonpriest,
   keeperOfTheGrove,
   khartutDefender,
   kindlyGrandmother,
   kingKrush,
   knifeVendor,
   koboldGeomancer,
   koboldLibrarian,
   koboldSandtrooper,
   korkronElite,
   kulTiranChaplain,
   labPartner,
   lanceCarrier,
   lavaBurst,
   layOnHands,
   layOnHands_vanilla,
   leeroyJenkins,
   leeroyJenkins_vanilla,
   leperGnome,
   lifedrinker,
   lightningBolt,
   lightningStorm,
   lightsJustice,
   lightshowerElemental,
   lightwarden,
   lightwarden_vanilla,
   livingMonument,
   livingRoots,
   lootHoarder,
   lordOfTheArena,
   lostSpirit,
   lostTallstrider,
   maexxna,
   magmaRager,
   magmaRager_vanilla,
   manaAddict,
   manaReservoir,
   manaTideTotem,
   manaWyrm,
   markOfTheLotus,
   markedShot,
   maskOfCthun,
   massDispel,
   mechanicalWhelp,
   mechanoEgg,
   mecharoo,
   microtechController,
   midwayManiac,
   mindBlast,
   miniMage,
   mistressOfMixtures,
   mistrunner,
   moargForgefiend,
   mogushanWarden,
   moonfire,
   moonwell,
   moroes,
   moshoggEnforcer,
   motionDenied,
   muckHunter,
   murlocRaider,
   murlocTidehunter,
   murlocTinyfin,
   murlocWarleader,
   murmy,
   navalMine,
   nefersetThrasher,
   nerubianEgg,
   netherwalker,
   neverSurrender,
   nightHowler,
   nightblade,
   nobleSacrifice,
   nobleSacrifice_vanilla,
   northSeaKraken,
   northshireCleric,
   noviceEngineer,
   noviceZapper,
   oasisSnapjaw,
   obsidianDestroyer,
   oc91Chariot,
   octosari,
   ogreMagi,
   ominousNightmares,
   onTheHunt,
   orneryTortoise,
   overflow,
   parkPanther,
   partyFiend,
   patientAssassin,
   perditionsBlade,
   pitCrocolisk,
   pitFighter,
   pitLord,
   pitSnake,
   platedBeetle,
   pollutedHoarder,
   pompousThespian,
   popUpBook,
   possessedVillager,
   potionVendor,
   pounce,
   powerInfusion,
   powerOfTheWild,
   powerWordShield,
   powerWordTentacles,
   pridesFury,
   priestOfTheFeast,
   priestessOfElune,
   primalfinTotem,
   primordialExplorer,
   primordialWyrm,
   psychOTron,
   publicDefender,
   puddlestomper,
   pufferfist,
   purify,
   purifyingPower,
   pyroblast,
   queenOfPain,
   rabidWorgen,
   radiance,
   radiantElemental,
   raidLeader,
   raidLeader_vanilla,
   rainOfFire,
   rainOfToads,
   rainbowGlowscale,
   rampage,
   ravenholdtAssassin,
   razorfenHunter,
   recklessRocketeer,
   redManaWyrm,
   redgillRazorjaw,
   refreshmentVendor,
   regenerate,
   reinforcementRallier,
   relentlessPursuit,
   remorselessWinter,
   renew,
   restlessMummy,
   righteousProtector,
   riskySkipper,
   riverCrocolisk,
   rockRager,
   rocketHopper,
   rockpoolHunter,
   rodentNest,
   rottenApplebaum,
   rumbletuskShaker,
   runedOrb,
   runicEgg,
   rustyRecycler,
   sabretoothStalker,
   sacrificialPact,
   sacrificialPact_vanilla,
   safeguard,
   saltyDog,
   sandDrudge,
   sandmaw,
   sandstormElemental,
   sanguineSoldier,
   saroniteTaskmaster,
   satedThreshadon,
   savannahHighmane,
   savannahHighmane_vanilla,
   scalebreakerBulwark,
   scarabEgg,
   scarabKeychain,
   scarletCrusader,
   scorchingObserver,
   scorpOMatic,
   scrapyardColossus,
   screwjankClunker,
   searingFissure,
   senjinShieldmasta,
   serpentEgg,
   serpentWard,
   servantOfZuramat,
   sewerCrawler,
   sewerImp,
   shadeOfTheEndTime,
   shadoPanRider,
   shadowBolt,
   shadowRager,
   shadowVisions,
   shadowWordDeath,
   shadowWordDeath_vanilla,
   shadowWordPain,
   shadowblade,
   shadowbomber,
   shadowedSpirit,
   shadowhoofSlayer,
   shamblingChow,
   shatteredSunCleric,
   shellshifter,
   shieldBlock,
   shieldBlock_vanilla,
   shieldOfAskara,
   shieldbearer,
   shieldbearer_vanilla,
   shieldedMinibot,
   shieldmaiden,
   shiv,
   shotbot,
   showstopper,
   shroomBrewer,
   si7Agent,
   si7Agent_vanilla,
   siegebreaker,
   silence,
   silentKnight,
   silverHandKnight,
   silverbackPatriarch,
   silverfuryStalwart,
   silvermoonGuardian,
   sinisterStrike,
   sinstoneTotem,
   siphonSoul,
   siphonSoul_vanilla,
   skyvateer,
   sleepyDragon,
   snakeTrap,
   snipe,
   snipe_vanilla,
   snowflipperPenguin,
   soggothTheSlitherer,
   sorcerersApprentice,
   sorcerersApprentice_vanilla,
   sowTheSoil,
   spawnOfNzoth,
   spectralKnight,
   spectralTrainee,
   spellbreaker,
   spiderRider,
   spiderTank,
   springRocket,
   sprint,
   sprint_vanilla,
   spymistress,
   squirmingTentacle,
   staffOfTheEndbringer,
   starfall,
   starfire,
   staticShock,
   steelRager,
   stegodon,
   stewardOfScrolls,
   stitchedTracker,
   stoneDrake,
   stonehillDefender,
   stoneskinBasilisk,
   stonetuskBoar,
   stormcrack,
   stormforgedAxe,
   stormpikeCommando,
   stormsWrath,
   stormstrike,
   stormwatcher,
   stormwindFreebooter,
   stormwindKnight,
   stranglethornTiger,
   stubbornGastropod,
   sunwalker,
   swampLeech,
   swordAndBoard,
   taintedZealot,
   targetDummy,
   templeEnforcer,
   templeEnforcer_vanilla,
   tentacleOfNzoth,
   terrorguardEscapee,
   theBeast,
   theBeast_vanilla,
   thickhideKodo,
   thrallmarFarseer,
   thriveInTheShadows,
   tidalRevenant,
   timberWolf,
   timberWolf_vanilla,
   tombSpider,
   totemGolem,
   tournamentAttendee,
   tracking,
   travelingHealer,
   treasureGuard,
   tripleSevens,
   troggExile,
   troggGloomeater,
   tunnelBlaster,
   twilightFlamecaller,
   twilightRunner,
   twilightSummoner,
   twistedWorgen,
   twistingNether,
   tyrantus,
   ultragigasaur,
   ultrasaur,
   umberwing,
   undercityValiant,
   unlicensedApothecary,
   unpoweredSteambot,
   unstableGhoul,
   upgradeableFramebot,
   vaporize,
   venomancer,
   venomousScorpid,
   venomstrikeBow,
   viciousScalehide,
   vilebroodSkitterer,
   vilefiend,
   vilespineSlayer,
   violetTeacher,
   violetWarden,
   violetWurm,
   virmenSensei,
   vitalityTotem,
   voidwalker,
   volcanicPotion,
   voodooDoctor,
   vulgarHomunculus,
   walkThePlank,
   walkingFountain,
   warGolem,
   warsongOutrider,
   wastelandAssassin,
   wastelandScorpid,
   waxElemental,
   whelpOfTheBronze,
   whelpOfTheInfinite,
   whirlingZapOMatic,
   whirlwind,
   wickerflameBurnbristle,
   wildPyromancer,
   wildPyromancer_vanilla,
   windfuryHarpy,
   wingedGuardian,
   wisp,
   wisp_vanilla,
   wispsOfTheOldGods,
   wolfrider,
   worgenGreaser,
   worgenInfiltrator,
   wrappedGolem,
   wrath,
   wretchedTiller,
   youngDragonhawk,
   zombieChow]

/-- 收录的所有英雄技能 -/
def heroPowers : List HeroPower :=
  [HeroPowers.armorUp,
   HeroPowers.tankUp,
   HeroPowers.daggerMastery,
   HeroPowers.poisonedDaggers,
   HeroPowers.reinforce,
   HeroPowers.theSilverHand,
   HeroPowers.steadyShot,
   HeroPowers.ballistaShot,
   HeroPowers.shapeshift,
   HeroPowers.direShapeshift,
   HeroPowers.lifeTap,
   HeroPowers.soulTap,
   HeroPowers.fireblast,
   HeroPowers.fireblastRank2,
   HeroPowers.lesserHeal,
   HeroPowers.heal,
   HeroPowers.demonClaws,
   HeroPowers.demonsBite]

/-- 按卡牌 id 查找：同一张卡的每个版本各占一项 -/
def byId : List (String × Card) :=
  [("AT_001", flameLance),
   ("AT_020", fearsomeDoomguard),
   ("AT_024", demonfuse),
   ("AT_028", shadoPanRider),
   ("AT_030", undercityValiant),
   ("AT_037", livingRoots),
   ("AT_042", druidOfTheSaber),
   ("AT_052", totemGolem),
   ("AT_053", ancestralKnowledge),
   ("AT_055", flashHeal),
   ("AT_063t", dreadscale),
   ("AT_064", bash),
   ("AT_084", lanceCarrier),
   ("AT_087", argentHorserider),
   ("AT_092", iceRager),
   ("AT_093", frigidSnobold),
   ("AT_095", silentKnight),
   ("AT_096", clockworkKnight),
   ("AT_097", tournamentAttendee),
   ("AT_101", pitFighter),
   ("AT_102", capturedJormungar),
   ("AT_103", northSeaKraken),
   ("AT_111", refreshmentVendor),
   ("AT_114", evilHeckler),
   ("AV_118", battlewornVanguard),
   ("AV_201", coldtoothYeti),
   ("AV_261", flagRunner),
   ("BAR_026", deathsHeadCultist),
   ("BAR_027", darkspearBerserker),
   ("BAR_065", venomousScorpid),
   ("BAR_072", burningBladeAcolyte),
   ("BAR_309", desperatePrayer),
   ("BAR_310", lightshowerElemental),
   ("BAR_534", pridesFury),
   ("BAR_535", thickhideKodo),
   ("BAR_541", runedOrb),
   ("BAR_745", hecklefangHyena),
   ("BAR_750", earthRevenant),
   ("BAR_910", grimoireOfSacrifice),
   ("BE_193", bloatray),
   ("BE_228", servantOfZuramat),
   ("BE_255", primordialWyrm),
   ("BE_285", graftedKnight),
   ("BE_701", oc91Chariot),
   ("BE_861", crystallineGolem),
   ("BOT_031", goblinBomb),
   ("BOT_050", rustyRecycler),
   ("BOT_059", eterniumRover),
   ("BOT_066", mechanicalWhelp),
   ("BOT_079", faithfulLumi),
   ("BOT_246", beakeredLightning),
   ("BOT_308", springRocket),
   ("BOT_309", upgradeableFramebot),
   ("BOT_414", cloakscaleChemist),
   ("BOT_445", mecharoo),
   ("BOT_447", crystallizer),
   ("BOT_534", bullDozer),
   ("BOT_535", microtechController),
   ("BOT_537", mechanoEgg),
   ("BOT_540", eMPOperative),
   ("BOT_576", crazedChemist),
   ("BOT_603", steelRager),
   ("BRM_006", impGangBoss),
   ("BRM_010", druidOfTheFlame),
   ("BRM_016", axeFlinger),
   ("BT_035", chaosStrike),
   ("BT_142", shadowhoofSlayer),
   ("BT_155", scrapyardColossus),
   ("BT_159", terrorguardEscapee),
   ("BT_233", swordAndBoard),
   ("BT_235", chaosNova),
   ("BT_252", renew),
   ("BT_292", handOfAdal),
   ("BT_321", netherwalker),
   ("BT_351", battlefiend),
   ("BT_423", ashtongueBattlelord),
   ("BT_512", innerDemon),
   ("BT_701", spymistress),
   ("BT_709", dirtyTricks),
   ("BT_715", bonechewerBrawler),
   ("BT_716", bonechewerVanguard),
   ("BT_726", dragonmawSkyStalker),
   ("BT_921", aldrachiWarblades),
   ("BT_922", umberwing),
   ("CATA_475", scalebreakerBulwark),
   ("CATA_558", reinforcementRallier),
   ("CATA_582", searingFissure),
   ("CATA_999", earthenDrake),
   ("CFM_060", redManaWyrm),
   ("CFM_061", jinyuWaterspeaker),
   ("CFM_065", volcanicPotion),
   ("CFM_094", felfirePotion),
   ("CFM_120", mistressOfMixtures),
   ("CFM_300", publicDefender),
   ("CFM_310", callInTheFinishers),
   ("CFM_614", markOfTheLotus),
   ("CFM_626", kabalTalonpriest),
   ("CFM_630", counterfeitCoin),
   ("CFM_636", shadowRager),
   ("CFM_646", backstreetLeper),
   ("CFM_647", blowgillSniper),
   ("CFM_653", hiredGun),
   ("CFM_654", friendlyBartender),
   ("CFM_657", kabalSongstealer),
   ("CFM_658", backroomBouncer),
   ("CFM_659", gadgetzanSocialite),
   ("CFM_665", worgenGreaser),
   ("CFM_666", grookFuMaster),
   ("CFM_815", wickerflameBurnbristle),
   ("CFM_816", virmenSensei),
   ("CFM_854", ancientOfBlossoms),
   ("CFM_900", unlicensedApothecary),
   ("CORE_AT_037", livingRoots),
   ("CORE_AT_052", totemGolem),
   ("CORE_AT_053", ancestralKnowledge),
   ("CORE_AT_055", flashHeal),
   ("CORE_AT_064", bash),
   ("CORE_AT_092", iceRager),
   ("CORE_BAR_310", lightshowerElemental),
   ("CORE_BAR_535", thickhideKodo),
   ("CORE_BAR_541", runedOrb),
   ("CORE_BOT_576", crazedChemist),
   ("CORE_BRM_006", impGangBoss),
   ("CORE_BT_035", chaosStrike),
   ("CORE_BT_235", chaosNova),
   ("CORE_BT_292", handOfAdal),
   ("CORE_BT_321", netherwalker),
   ("CORE_BT_351", battlefiend),
   ("CORE_BT_423", ashtongueBattlelord),
   ("CORE_BT_701", spymistress),
   ("CORE_BT_921", aldrachiWarblades),
   ("CORE_BT_922", umberwing),
   ("CORE_CFM_061", jinyuWaterspeaker),
   ("CORE_CFM_120", mistressOfMixtures),
   ("CORE_CS1_112", holyNova),
   ("CORE_CS1_130", holySmite),
   ("CORE_CS2_004", powerWordShield),
   ("CORE_CS2_023", arcaneIntellect),
   ("CORE_CS2_024", frostbolt),
   ("CORE_CS2_028", blizzard),
   ("CORE_CS2_029", fireball),
   ("CORE_CS2_032", flamestrike),
   ("CORE_CS2_042", fireElemental),
   ("CORE_CS2_046", bloodlust),
   ("CORE_CS2_062", hellfire),
   ("CORE_CS2_065", voidwalker),
   ("CORE_CS2_072", backstab),
   ("CORE_CS2_075", sinisterStrike),
   ("CORE_CS2_076", assassinate),
   ("CORE_CS2_077", sprint),
   ("CORE_CS2_080", assassinsBlade),
   ("CORE_CS2_088", guardianOfKings),
   ("CORE_CS2_089", holyLight),
   ("CORE_CS2_092", blessingOfKings),
   ("CORE_CS2_093", consecration),
   ("CORE_CS2_094", hammerOfWrath),
   ("CORE_CS2_106", fieryWarAxe),
   ("CORE_CS2_108", execute),
   ("CORE_CS2_117", earthenRingFarseer),
   ("CORE_CS2_120", riverCrocolisk),
   ("CORE_CS2_122", raidLeader),
   ("CORE_CS2_142", koboldGeomancer),
   ("CORE_CS2_179", senjinShieldmasta),
   ("CORE_CS2_182", chillwindYeti),
   ("CORE_CS2_188", abusiveSergeant),
   ("CORE_CS2_189", elvenArcher),
   ("CORE_CS2_203", ironbeakOwl),
   ("CORE_CS2_231", wisp),
   ("CORE_CS2_234", shadowWordPain),
   ("CORE_CS2_235", northshireCleric),
   ("CORE_CS3_027", focusedWill),
   ("CORE_CS3_030", warsongOutrider),
   ("CORE_DAL_371", markedShot),
   ("CORE_DMF_238", hammerOfTheNaaru),
   ("CORE_DRG_079", evasiveWyrm),
   ("CORE_DRG_226", amberWatcher),
   ("CORE_DRG_229", bronzeExplorer),
   ("CORE_DS1_184", tracking),
   ("CORE_DS1_185", arcaneShot),
   ("CORE_EX1_007", acolyteOfPain),
   ("CORE_EX1_008", argentSquire),
   ("CORE_EX1_010", worgenInfiltrator),
   ("CORE_EX1_011", voodooDoctor),
   ("CORE_EX1_012", bloodmageThalnos),
   ("CORE_EX1_017", junglePanther),
   ("CORE_EX1_028", stranglethornTiger),
   ("CORE_EX1_046", darkIronDwarf),
   ("CORE_EX1_095", gadgetzanAuctioneer),
   ("CORE_EX1_096", lootHoarder),
   ("CORE_EX1_110", cairneBloodhoof),
   ("CORE_EX1_116", leeroyJenkins),
   ("CORE_EX1_124", eviscerate),
   ("CORE_EX1_129", fanOfKnives),
   ("CORE_EX1_130", nobleSacrifice),
   ("CORE_EX1_131", defiasRingleader),
   ("CORE_EX1_134", si7Agent),
   ("CORE_EX1_154", wrath),
   ("CORE_EX1_160", powerOfTheWild),
   ("CORE_EX1_162", direWolfAlpha),
   ("CORE_EX1_165", druidOfTheClaw),
   ("CORE_EX1_169", innervate),
   ("CORE_EX1_178", ancientOfWar),
   ("CORE_EX1_187", arcaneDevourer),
   ("CORE_EX1_194", powerInfusion),
   ("CORE_EX1_195", kulTiranChaplain),
   ("CORE_EX1_238", lightningBolt),
   ("CORE_EX1_248", feralSpirit),
   ("CORE_EX1_250", earthElemental),
   ("CORE_EX1_259", lightningStorm),
   ("CORE_EX1_278", shiv),
   ("CORE_EX1_279", pyroblast),
   ("CORE_EX1_284", azureDrake),
   ("CORE_EX1_287", counterspell),
   ("CORE_EX1_289", iceBarrier),
   ("CORE_EX1_309", siphonSoul),
   ("CORE_EX1_319", flameImp),
   ("CORE_EX1_399", gurubashiBerserker),
   ("CORE_EX1_400", whirlwind),
   ("CORE_EX1_402", armorsmith),
   ("CORE_EX1_506", murlocTidehunter),
   ("CORE_EX1_507", murlocWarleader),
   ("CORE_EX1_522", patientAssassin),
   ("CORE_EX1_534", savannahHighmane),
   ("CORE_EX1_543", kingKrush),
   ("CORE_EX1_554", snakeTrap),
   ("CORE_EX1_565", flametongueTotem),
   ("CORE_EX1_567", doomhammer),
   ("CORE_EX1_575", manaTideTotem),
   ("CORE_EX1_604", frothingBerserker),
   ("CORE_EX1_606", shieldBlock),
   ("CORE_EX1_610", explosiveTrap),
   ("CORE_EX1_622", shadowWordDeath),
   ("CORE_EX1_623", templeEnforcer),
   ("CORE_FIX_SW_084", bloodboundImp),
   ("CORE_FP1_007", nerubianEgg),
   ("CORE_GIL_191", fiendishCircle),
   ("CORE_GIL_558", swampLeech),
   ("CORE_GIL_622", lifedrinker),
   ("CORE_GIL_667", rottenApplebaum),
   ("CORE_GVG_044", spiderTank),
   ("CORE_GVG_053", shieldmaiden),
   ("CORE_GVG_076", explosiveSheep),
   ("CORE_GVG_085", annoyOTron),
   ("CORE_GVG_109", miniMage),
   ("CORE_ICC_021", explodingBloatbat),
   ("CORE_ICC_023", snowflipperPenguin),
   ("CORE_ICC_026", grimNecromancer),
   ("CORE_ICC_031", nightHowler),
   ("CORE_ICC_032", venomancer),
   ("CORE_ICC_038", righteousProtector),
   ("CORE_ICC_051", druidOfTheSwarm),
   ("CORE_ICC_064", bloodRazor),
   ("CORE_ICC_075", despicableDreadlord),
   ("CORE_ICC_079", gnash),
   ("CORE_ICC_081", drakkariDefender),
   ("CORE_ICC_092", acherusVeteran),
   ("CORE_ICC_094", fallenSunCleric),
   ("CORE_ICC_212", acolyteOfAgony),
   ("CORE_ICC_220", deadscaleKnight),
   ("CORE_ICC_415", stitchedTracker),
   ("CORE_ICC_419", bearshark),
   ("CORE_ICC_467", deathspeaker),
   ("CORE_ICC_468", wretchedTiller),
   ("CORE_ICC_808", cryptLord),
   ("CORE_ICC_820", chillbladeChampion),
   ("CORE_ICC_850", shadowblade),
   ("CORE_ICC_905", bloodworm),
   ("CORE_ICC_913", taintedZealot),
   ("CORE_KAR_300", enchantedRaven),
   ("CORE_LOEA10_3", murlocTinyfin),
   ("CORE_LOE_003", etherealConjurer),
   ("CORE_LOOT_013", vulgarHomunculus),
   ("CORE_LOOT_125", stoneskinBasilisk),
   ("CORE_LOOT_137", sleepyDragon),
   ("CORE_LOOT_222", candleshot),
   ("CORE_LOOT_413", platedBeetle),
   ("CORE_MAW_010", motionDenied),
   ("CORE_MAW_025", attorneyAtMaw),
   ("CORE_NEW1_008", ancientOfLore),
   ("CORE_NEW1_010", alakirTheWindlord),
   ("CORE_NEW1_020", wildPyromancer),
   ("CORE_NEW1_023", faerieDragon),
   ("CORE_NEW1_026", violetTeacher),
   ("CORE_OG_047", feralRage),
   ("CORE_OG_070", bladedCultist),
   ("CORE_OG_241", possessedVillager),
   ("CORE_ONY_018", boomkin),
   ("CORE_REV_839", sinstoneTotem),
   ("CORE_SW_030", cargoGuard),
   ("CORE_SW_068", moargForgefiend),
   ("CORE_SW_431", parkPanther),
   ("CORE_TRL_243", pounce),
   ("CORE_TRL_307", flashOfLight),
   ("CORE_ULD_177", octosari),
   ("CORE_ULD_191", beamingSidekick),
   ("CORE_ULD_195", frightenedFlunky),
   ("CORE_ULD_723", murmy),
   ("CORE_UNG_034", radiantElemental),
   ("CORE_UNG_084", firePlumePhoenix),
   ("CORE_UNG_813", stormwatcher),
   ("CORE_WC_701", felrattler),
   ("CORE_WON_096", darkPeddler),
   ("CORE_tt_004", flesheatingGhoul),
   ("CS1_042", goldshireFootman),
   ("CS1_069", fenCreeper),
   ("CS1_112", holyNova),
   ("CS1_130", holySmite),
   ("CS2_004", powerWordShield),
   ("CS2_005", claw),
   ("CS2_007", healingTouch),
   ("CS2_008", moonfire),
   ("CS2_023", arcaneIntellect),
   ("CS2_024", frostbolt),
   ("CS2_025", arcaneExplosion),
   ("CS2_026", frostNova),
   ("CS2_028", blizzard),
   ("CS2_029", fireball),
   ("CS2_032", flamestrike),
   ("CS2_037", frostShock),
   ("CS2_042", fireElemental),
   ("CS2_046", bloodlust),
   ("CS2_057", shadowBolt),
   ("CS2_061", drainLife),
   ("CS2_062", hellfire),
   ("CS2_065", voidwalker),
   ("CS2_072", backstab),
   ("CS2_073", coldBlood),
   ("CS2_075", sinisterStrike),
   ("CS2_076", assassinate),
   ("CS2_077", sprint),
   ("CS2_080", assassinsBlade),
   ("CS2_087", blessingOfMight),
   ("CS2_088", guardianOfKings),
   ("CS2_089", holyLight),
   ("CS2_091", lightsJustice),
   ("CS2_092", blessingOfKings),
   ("CS2_093", consecration),
   ("CS2_094", hammerOfWrath),
   ("CS2_104", rampage),
   ("CS2_105", heroicStrike),
   ("CS2_106", fieryWarAxe),
   ("CS2_108", execute),
   ("CS2_112", arcaniteReaper),
   ("CS2_117", earthenRingFarseer),
   ("CS2_118", magmaRager),
   ("CS2_119", oasisSnapjaw),
   ("CS2_120", riverCrocolisk),
   ("CS2_121", frostwolfGrunt),
   ("CS2_122", raidLeader),
   ("CS2_124", wolfrider),
   ("CS2_125", ironfurGrizzly),
   ("CS2_127", silverbackPatriarch),
   ("CS2_131", stormwindKnight),
   ("CS2_141", ironforgeRifleman),
   ("CS2_142", koboldGeomancer),
   ("CS2_147", gnomishInventor),
   ("CS2_150", stormpikeCommando),
   ("CS2_151", silverHandKnight),
   ("CS2_155", archmage),
   ("CS2_161", ravenholdtAssassin),
   ("CS2_162", lordOfTheArena),
   ("CS2_168", murlocRaider),
   ("CS2_169", youngDragonhawk),
   ("CS2_171", stonetuskBoar),
   ("CS2_172", bloodfenRaptor),
   ("CS2_173", bluegillWarrior),
   ("CS2_179", senjinShieldmasta),
   ("CS2_182", chillwindYeti),
   ("CS2_186", warGolem),
   ("CS2_187", bootyBayBodyguard),
   ("CS2_188", abusiveSergeant),
   ("CS2_189", elvenArcher),
   ("CS2_196", razorfenHunter),
   ("CS2_197", ogreMagi),
   ("CS2_200", boulderfistOgre),
   ("CS2_201", coreHound),
   ("CS2_203", ironbeakOwl),
   ("CS2_213", recklessRocketeer),
   ("CS2_231", wisp),
   ("CS2_232", ironbarkProtector),
   ("CS2_234", shadowWordPain),
   ("CS2_235", northshireCleric),
   ("CS3_007", noviceZapper),
   ("CS3_013", shadowedSpirit),
   ("CS3_027", focusedWill),
   ("CS3_028", thriveInTheShadows),
   ("CS3_030", warsongOutrider),
   ("CS3_037", emeraldSkytalon),
   ("CS3_038", redgillRazorjaw),
   ("Core_CS2_008", moonfire),
   ("Core_CS2_200", boulderfistOgre),
   ("Core_UNG_019", airElemental),
   ("Core_UNG_072", stonehillDefender),
   ("DAL_040", henchClanShadequill),
   ("DAL_047", walkingFountain),
   ("DAL_078", travelingHealer),
   ("DAL_085", dalaranCrusader),
   ("DAL_088", safeguard),
   ("DAL_090", henchClanSneak),
   ("DAL_092", arcaneServant),
   ("DAL_096", violetWarden),
   ("DAL_350", crystalPower),
   ("DAL_371", markedShot),
   ("DAL_544", potionVendor),
   ("DAL_566", eccentricScribe),
   ("DAL_570", neverSurrender),
   ("DAL_743", henchClanHogsteed),
   ("DAL_748", manaReservoir),
   ("DAL_760", burlyShovelfist),
   ("DAL_775", tunnelBlaster),
   ("DED_001", druidOfTheReef),
   ("DEEP_006", stoneDrake),
   ("DEEP_023", hiddenGem),
   ("DMF_044", rockRager),
   ("DMF_059", fizzyElemental),
   ("DMF_066", knifeVendor),
   ("DMF_103", maskOfCthun),
   ("DMF_114", midwayManiac),
   ("DMF_190", fantasticFirebird),
   ("DMF_191", showstopper),
   ("DMF_219", relentlessPursuit),
   ("DMF_238", hammerOfTheNaaru),
   ("DMF_702", stormstrike),
   ("DRG_054", bigOlWhelp),
   ("DRG_061", gyrocopter),
   ("DRG_065", hippogryph),
   ("DRG_066", evasiveChimaera),
   ("DRG_073", evasiveFeywing),
   ("DRG_079", evasiveWyrm),
   ("DRG_206", rainOfFire),
   ("DRG_215", stormsWrath),
   ("DRG_226", amberWatcher),
   ("DRG_229", bronzeExplorer),
   ("DRG_239", blazingBattlemage),
   ("DRG_254", primordialExplorer),
   ("DRG_310", evasiveDrakonid),
   ("DRG_313", emeraldExplorer),
   ("DS1_055", darkscaleHealer),
   ("DS1_175", timberWolf),
   ("DS1_184", tracking),
   ("DS1_185", arcaneShot),
   ("DS1_188", gladiatorsLongbow),
   ("DS1_233", mindBlast),
   ("EDR_272", evergreenStag),
   ("EDR_476", moonwell),
   ("EDR_486", scorchingObserver),
   ("EDR_570", ominousNightmares),
   ("EDR_598", dreamRager),
   ("EDR_971", critterCaretaker),
   ("END_031", shadeOfTheEndTime),
   ("ETC_086", amplifiedElekk),
   ("ETC_357", brassElemental),
   ("EX1_001", lightwarden),
   ("EX1_007", acolyteOfPain),
   ("EX1_008", argentSquire),
   ("EX1_010", worgenInfiltrator),
   ("EX1_011", voodooDoctor),
   ("EX1_012", bloodmageThalnos),
   ("EX1_015", noviceEngineer),
   ("EX1_017", junglePanther),
   ("EX1_019", shatteredSunCleric),
   ("EX1_020", scarletCrusader),
   ("EX1_021", thrallmarFarseer),
   ("EX1_023", silvermoonGuardian),
   ("EX1_025", dragonlingMechanic),
   ("EX1_028", stranglethornTiger),
   ("EX1_029", leperGnome),
   ("EX1_032", sunwalker),
   ("EX1_033", windfuryHarpy),
   ("EX1_046", darkIronDwarf),
   ("EX1_048", spellbreaker),
   ("EX1_055", manaAddict),
   ("EX1_067", argentCommander),
   ("EX1_095", gadgetzanAuctioneer),
   ("EX1_096", lootHoarder),
   ("EX1_097", abomination),
   ("EX1_110", cairneBloodhoof),
   ("EX1_116", leeroyJenkins),
   ("EX1_124", eviscerate),
   ("EX1_129", fanOfKnives),
   ("EX1_130", nobleSacrifice),
   ("EX1_131", defiasRingleader),
   ("EX1_133", perditionsBlade),
   ("EX1_134", si7Agent),
   ("EX1_154", wrath),
   ("EX1_160", powerOfTheWild),
   ("EX1_162", direWolfAlpha),
   ("EX1_165", druidOfTheClaw),
   ("EX1_166", keeperOfTheGrove),
   ("EX1_169", innervate),
   ("EX1_170", emperorCobra),
   ("EX1_173", starfire),
   ("EX1_178", ancientOfWar),
   ("EX1_185", siegebreaker),
   ("EX1_187", arcaneDevourer),
   ("EX1_192", radiance),
   ("EX1_194", powerInfusion),
   ("EX1_195", kulTiranChaplain),
   ("EX1_238", lightningBolt),
   ("EX1_241", lavaBurst),
   ("EX1_243", dustDevil),
   ("EX1_245", earthShock),
   ("EX1_247", stormforgedAxe),
   ("EX1_248", feralSpirit),
   ("EX1_250", earthElemental),
   ("EX1_259", lightningStorm),
   ("EX1_277", arcaneMissiles),
   ("EX1_278", shiv),
   ("EX1_279", pyroblast),
   ("EX1_283", frostElemental),
   ("EX1_284", azureDrake),
   ("EX1_287", counterspell),
   ("EX1_289", iceBarrier),
   ("EX1_295", iceBlock),
   ("EX1_309", siphonSoul),
   ("EX1_313", pitLord),
   ("EX1_319", flameImp),
   ("EX1_332", silence),
   ("EX1_354", layOnHands),
   ("EX1_384", avengingWrath),
   ("EX1_396", mogushanWarden),
   ("EX1_399", gurubashiBerserker),
   ("EX1_400", whirlwind),
   ("EX1_402", armorsmith),
   ("EX1_405", shieldbearer),
   ("EX1_506", murlocTidehunter),
   ("EX1_507", murlocWarleader),
   ("EX1_508", grimscaleOracle),
   ("EX1_522", patientAssassin),
   ("EX1_534", savannahHighmane),
   ("EX1_543", kingKrush),
   ("EX1_554", snakeTrap),
   ("EX1_556", harvestGolem),
   ("EX1_565", flametongueTotem),
   ("EX1_567", doomhammer),
   ("EX1_570", bite),
   ("EX1_575", manaTideTotem),
   ("EX1_577", theBeast),
   ("EX1_582", dalaranMage),
   ("EX1_583", priestessOfElune),
   ("EX1_593", nightblade),
   ("EX1_594", vaporize),
   ("EX1_595", cultMaster),
   ("EX1_604", frothingBerserker),
   ("EX1_606", shieldBlock),
   ("EX1_608", sorcerersApprentice),
   ("EX1_609", snipe),
   ("EX1_610", explosiveTrap),
   ("EX1_621", circleOfHealing),
   ("EX1_622", shadowWordDeath),
   ("EX1_623", templeEnforcer),
   ("EX1_624", holyFire),
   ("EX1_626", massDispel),
   ("FIR_778", avatarOfDestruction),
   ("FP1_001", zombieChow),
   ("FP1_002", hauntedCreeper),
   ("FP1_007", nerubianEgg),
   ("FP1_008", spectralKnight),
   ("FP1_010", maexxna),
   ("FP1_021", deathsBite),
   ("FP1_024", unstableGhoul),
   ("GDB_452", shieldOfAskara),
   ("GIL_113", rabidWorgen),
   ("GIL_118", derangedDoctor),
   ("GIL_119", cauldronElemental),
   ("GIL_120", furiousEttin),
   ("GIL_143", viciousScalehide),
   ("GIL_147", cinderstorm),
   ("GIL_188", druidOfTheScythe),
   ("GIL_191", fiendishCircle),
   ("GIL_513", lostSpirit),
   ("GIL_527", felsoulInquisitor),
   ("GIL_545", ghostlyCharger),
   ("GIL_558", swampLeech),
   ("GIL_562", vilebroodSkitterer),
   ("GIL_622", lifedrinker),
   ("GIL_661", divineHymn),
   ("GIL_667", rottenApplebaum),
   ("GIL_682", muckHunter),
   ("GIL_809", unpoweredSteambot),
   ("GIL_903", hiddenWisdom),
   ("GVG_009", shadowbomber),
   ("GVG_018", queenOfPain),
   ("GVG_030", anodizedRoboCub),
   ("GVG_037", whirlingZapOMatic),
   ("GVG_039", vitalityTotem),
   ("GVG_044", spiderTank),
   ("GVG_053", shieldmaiden),
   ("GVG_055", screwjankClunker),
   ("GVG_058", shieldedMinibot),
   ("GVG_064", puddlestomper),
   ("GVG_069", antiqueHealbot),
   ("GVG_070", saltyDog),
   ("GVG_071", lostTallstrider),
   ("GVG_076", explosiveSheep),
   ("GVG_079", forceTankMax),
   ("GVG_081", gilblinStalker),
   ("GVG_084", flyingMachine),
   ("GVG_085", annoyOTron),
   ("GVG_091", arcaneNullifierX21),
   ("GVG_093", targetDummy),
   ("GVG_098", gnomereganInfantry),
   ("GVG_109", miniMage),
   ("GVG_120", hemetNesingwary),
   ("ICC_021", explodingBloatbat),
   ("ICC_023", snowflipperPenguin),
   ("ICC_026", grimNecromancer),
   ("ICC_031", nightHowler),
   ("ICC_032", venomancer),
   ("ICC_038", righteousProtector),
   ("ICC_051", druidOfTheSwarm),
   ("ICC_064", bloodRazor),
   ("ICC_075", despicableDreadlord),
   ("ICC_079", gnash),
   ("ICC_081", drakkariDefender),
   ("ICC_092", acherusVeteran),
   ("ICC_094", fallenSunCleric),
   ("ICC_212", acolyteOfAgony),
   ("ICC_220", deadscaleKnight),
   ("ICC_415", stitchedTracker),
   ("ICC_419", bearshark),
   ("ICC_467", deathspeaker),
   ("ICC_468", wretchedTiller),
   ("ICC_808", cryptLord),
   ("ICC_820", chillbladeChampion),
   ("ICC_850", shadowblade),
   ("ICC_905", bloodworm),
   ("ICC_913", taintedZealot),
   ("JAIL_007", sewerImp),
   ("JAIL_872", spiderRider),
   ("JAM_007", coolGhoul),
   ("KAR_005", kindlyGrandmother),
   ("KAR_011", pompousThespian),
   ("KAR_013", purify),
   ("KAR_029", runicEgg),
   ("KAR_035", priestOfTheFeast),
   ("KAR_044", moroes),
   ("KAR_300", enchantedRaven),
   ("LEG_CS3_013", shadowedSpirit),
   ("LEG_CS3_028", thriveInTheShadows),
   ("LEG_CS3_037", emeraldSkytalon),
   ("LEG_RLK_067", corruptedAshbringer),
   ("LOEA10_3", murlocTinyfin),
   ("LOE_003", etherealConjurer),
   ("LOE_009", obsidianDestroyer),
   ("LOE_010", pitSnake),
   ("LOE_022", fierceMonkey),
   ("LOE_023", darkPeddler),
   ("LOE_029", jeweledScarab),
   ("LOE_047", tombSpider),
   ("LOOT_013", vulgarHomunculus),
   ("LOOT_014", koboldLibrarian),
   ("LOOT_017", darkPact),
   ("LOOT_047", barkskin),
   ("LOOT_060", crushingHand),
   ("LOOT_069", sewerCrawler),
   ("LOOT_077", flankingStrike),
   ("LOOT_111", scorpOMatic),
   ("LOOT_117", waxElemental),
   ("LOOT_125", stoneskinBasilisk),
   ("LOOT_132", dragonslayer),
   ("LOOT_137", sleepyDragon),
   ("LOOT_153", violetWurm),
   ("LOOT_222", candleshot),
   ("LOOT_258", direMole),
   ("LOOT_291", shroomBrewer),
   ("LOOT_315", troggGloomeater),
   ("LOOT_388", fungalEnchanter),
   ("LOOT_398", benevolentDjinn),
   ("LOOT_413", platedBeetle),
   ("MAW_010", motionDenied),
   ("MAW_025", attorneyAtMaw),
   ("MIS_306", rocketHopper),
   ("NEW1_003", sacrificialPact),
   ("NEW1_007", starfall),
   ("NEW1_008", ancientOfLore),
   ("NEW1_010", alakirTheWindlord),
   ("NEW1_011", korkronElite),
   ("NEW1_012", manaWyrm),
   ("NEW1_020", wildPyromancer),
   ("NEW1_023", faerieDragon),
   ("NEW1_026", violetTeacher),
   ("NEW1_040", hogger),
   ("NX2_002", spectralTrainee),
   ("NX2_024", shamblingChow),
   ("OG_024", flamewreathedFaceless),
   ("OG_047", feralRage),
   ("OG_061", onTheHunt),
   ("OG_070", bladedCultist),
   ("OG_083", twilightFlamecaller),
   ("OG_094", powerWordTentacles),
   ("OG_113", darkshireCouncilman),
   ("OG_120", anomalus),
   ("OG_141", facelessBehemoth),
   ("OG_142", eldritchHorror),
   ("OG_145", psychOTron),
   ("OG_147", corruptedHealbot),
   ("OG_151", tentacleOfNzoth),
   ("OG_152", grotesqueDragonhawk),
   ("OG_153", bogCreeper),
   ("OG_156", bilefinTidehunter),
   ("OG_195", wispsOfTheOldGods),
   ("OG_206", stormcrack),
   ("OG_216", infestedWolf),
   ("OG_223", divineStrength),
   ("OG_234", darkshireAlchemist),
   ("OG_241", possessedVillager),
   ("OG_247", twistedWorgen),
   ("OG_248", amgamRager),
   ("OG_249", infestedTauren),
   ("OG_256", spawnOfNzoth),
   ("OG_272", twilightSummoner),
   ("OG_318", hoggerDoomOfElwynn),
   ("OG_323", pollutedHoarder),
   ("OG_325", carrionGrub),
   ("OG_326", duskboar),
   ("OG_327", squirmingTentacle),
   ("OG_340", soggothTheSlitherer),
   ("ONY_018", boomkin),
   ("REV_839", sinstoneTotem),
   ("RLK_038", icyTouch),
   ("RLK_067", corruptedAshbringer),
   ("RLK_070", infectedPeasant),
   ("RLK_573", ghostlyStrike),
   ("RLK_602", silverfuryStalwart),
   ("RLK_654", beetlemancy),
   ("RLK_709", remorselessWinter),
   ("RLK_918", forQuelthalas),
   ("RLK_921", sanguineSoldier),
   ("RLK_926", bloodiedKnight),
   ("SCH_137", frazzledFreshman),
   ("SCH_143", divineRager),
   ("SCH_145", deskImp),
   ("SCH_245", stewardOfScrolls),
   ("SCH_310", labPartner),
   ("SCH_340", bloatedPython),
   ("SCH_616", twilightRunner),
   ("SCH_712", judiciousJunior),
   ("SW_030", cargoGuard),
   ("SW_068", moargForgefiend),
   ("SW_076", cityArchitect),
   ("SW_084", bloodboundImp),
   ("SW_093", stormwindFreebooter),
   ("SW_422", sowTheSoil),
   ("SW_431", parkPanther),
   ("SW_455", rodentNest),
   ("TID_716", tidalRevenant),
   ("TIME_045", whelpOfTheInfinite),
   ("TIME_053", sandmaw),
   ("TIME_056", whelpOfTheBronze),
   ("TIME_218", staticShock),
   ("TLC_248", ultragigasaur),
   ("TLC_EVENT_402", staffOfTheEndbringer),
   ("TOY_006", scarabKeychain),
   ("TOY_384", purifyingPower),
   ("TOY_508", popUpBook),
   ("TRL_057", serpentWard),
   ("TRL_128", regenerate),
   ("TRL_131", sandDrudge),
   ("TRL_151", formerChamp),
   ("TRL_157", walkThePlank),
   ("TRL_243", pounce),
   ("TRL_249", grimRally),
   ("TRL_257", bloodTrollSapper),
   ("TRL_307", flashOfLight),
   ("TRL_321", devastate),
   ("TRL_351", rainOfToads),
   ("TRL_363", saroniteTaskmaster),
   ("TRL_503", scarabEgg),
   ("TRL_513", moshoggEnforcer),
   ("TRL_525", arenaTreasureChest),
   ("TRL_531", rumbletuskShaker),
   ("TRL_543", bloodclaw),
   ("TRL_546", orneryTortoise),
   ("TRL_550", amaniWarBear),
   ("TSC_001", navalMine),
   ("TSC_002", pufferfist),
   ("TSC_053", rainbowGlowscale),
   ("TSC_938", treasureGuard),
   ("TSC_963", filletfighter),
   ("TTN_710", ancientTotem),
   ("TTN_832", troggExile),
   ("ULD_145", brazenZealot),
   ("ULD_158", sandstormElemental),
   ("ULD_161", nefersetThrasher),
   ("ULD_174", serpentEgg),
   ("ULD_177", octosari),
   ("ULD_184", koboldSandtrooper),
   ("ULD_188", goldenScarab),
   ("ULD_190", pitCrocolisk),
   ("ULD_191", beamingSidekick),
   ("ULD_193", livingMonument),
   ("ULD_194", wastelandScorpid),
   ("ULD_195", frightenedFlunky),
   ("ULD_205", candletaker),
   ("ULD_206", restlessMummy),
   ("ULD_207", ancestralGuardian),
   ("ULD_208", khartutDefender),
   ("ULD_215", wrappedGolem),
   ("ULD_272", holyRipple),
   ("ULD_273", overflow),
   ("ULD_274", wastelandAssassin),
   ("ULD_275", boneWraith),
   ("ULD_285", hookedScimitar),
   ("ULD_450", vilefiend),
   ("ULD_721", colossusOfTheMoon),
   ("ULD_723", murmy),
   ("UNG_010", satedThreshadon),
   ("UNG_019", airElemental),
   ("UNG_029", shadowVisions),
   ("UNG_034", radiantElemental),
   ("UNG_064", vilespineSlayer),
   ("UNG_071", giantMastodon),
   ("UNG_072", stonehillDefender),
   ("UNG_073", rockpoolHunter),
   ("UNG_076", eggnapper),
   ("UNG_083", devilsaurEgg),
   ("UNG_084", firePlumePhoenix),
   ("UNG_087", bittertideHydra),
   ("UNG_101", shellshifter),
   ("UNG_201", primalfinTotem),
   ("UNG_803", emeraldReaver),
   ("UNG_806", ultrasaur),
   ("UNG_808", stubbornGastropod),
   ("UNG_810", stegodon),
   ("UNG_812", sabretoothStalker),
   ("UNG_813", stormwatcher),
   ("UNG_814", giantWasp),
   ("UNG_852", tyrantus),
   ("UNG_923", ironHide),
   ("UNG_926", corneredSentry),
   ("UNG_938", hotSpringGuardian),
   ("VAC_419", acupuncture),
   ("VAC_430", bloodsailRecruiter),
   ("VAC_930", allTerrainVoidhound),
   ("VAC_940", partyFiend),
   ("VAN_CS1_042", goldshireFootman),
   ("VAN_CS1_069", fenCreeper),
   ("VAN_CS1_112", holyNova_vanilla),
   ("VAN_CS1_130", holySmite_vanilla),
   ("VAN_CS2_004", powerWordShield),
   ("VAN_CS2_005", claw),
   ("VAN_CS2_007", healingTouch),
   ("VAN_CS2_008", moonfire),
   ("VAN_CS2_023", arcaneIntellect),
   ("VAN_CS2_024", frostbolt),
   ("VAN_CS2_025", arcaneExplosion),
   ("VAN_CS2_026", frostNova),
   ("VAN_CS2_028", blizzard),
   ("VAN_CS2_029", fireball),
   ("VAN_CS2_032", flamestrike_vanilla),
   ("VAN_CS2_037", frostShock),
   ("VAN_CS2_042", fireElemental_vanilla),
   ("VAN_CS2_046", bloodlust),
   ("VAN_CS2_057", shadowBolt),
   ("VAN_CS2_061", drainLife),
   ("VAN_CS2_062", hellfire_vanilla),
   ("VAN_CS2_065", voidwalker),
   ("VAN_CS2_072", backstab),
   ("VAN_CS2_073", coldBlood),
   ("VAN_CS2_075", sinisterStrike),
   ("VAN_CS2_076", assassinate_vanilla),
   ("VAN_CS2_077", sprint_vanilla),
   ("VAN_CS2_080", assassinsBlade_vanilla),
   ("VAN_CS2_087", blessingOfMight),
   ("VAN_CS2_088", guardianOfKings_vanilla),
   ("VAN_CS2_089", holyLight_vanilla),
   ("VAN_CS2_091", lightsJustice),
   ("VAN_CS2_092", blessingOfKings),
   ("VAN_CS2_093", consecration_vanilla),
   ("VAN_CS2_094", hammerOfWrath_vanilla),
   ("VAN_CS2_104", rampage),
   ("VAN_CS2_105", heroicStrike),
   ("VAN_CS2_106", fieryWarAxe),
   ("VAN_CS2_108", execute),
   ("VAN_CS2_112", arcaniteReaper),
   ("VAN_CS2_117", earthenRingFarseer),
   ("VAN_CS2_118", magmaRager_vanilla),
   ("VAN_CS2_119", oasisSnapjaw),
   ("VAN_CS2_120", riverCrocolisk),
   ("VAN_CS2_121", frostwolfGrunt),
   ("VAN_CS2_122", raidLeader_vanilla),
   ("VAN_CS2_124", wolfrider),
   ("VAN_CS2_125", ironfurGrizzly),
   ("VAN_CS2_127", silverbackPatriarch),
   ("VAN_CS2_131", stormwindKnight),
   ("VAN_CS2_141", ironforgeRifleman),
   ("VAN_CS2_142", koboldGeomancer),
   ("VAN_CS2_147", gnomishInventor),
   ("VAN_CS2_150", stormpikeCommando),
   ("VAN_CS2_151", silverHandKnight),
   ("VAN_CS2_155", archmage),
   ("VAN_CS2_161", ravenholdtAssassin),
   ("VAN_CS2_162", lordOfTheArena),
   ("VAN_CS2_168", murlocRaider),
   ("VAN_CS2_169", youngDragonhawk),
   ("VAN_CS2_171", stonetuskBoar),
   ("VAN_CS2_172", bloodfenRaptor),
   ("VAN_CS2_173", bluegillWarrior),
   ("VAN_CS2_179", senjinShieldmasta),
   ("VAN_CS2_182", chillwindYeti),
   ("VAN_CS2_186", warGolem),
   ("VAN_CS2_187", bootyBayBodyguard),
   ("VAN_CS2_188", abusiveSergeant_vanilla),
   ("VAN_CS2_189", elvenArcher),
   ("VAN_CS2_196", razorfenHunter),
   ("VAN_CS2_197", ogreMagi),
   ("VAN_CS2_200", boulderfistOgre),
   ("VAN_CS2_201", coreHound_vanilla),
   ("VAN_CS2_203", ironbeakOwl_vanilla),
   ("VAN_CS2_213", recklessRocketeer),
   ("VAN_CS2_231", wisp_vanilla),
   ("VAN_CS2_232", ironbarkProtector),
   ("VAN_CS2_234", shadowWordPain),
   ("VAN_CS2_235", northshireCleric),
   ("VAN_DS1_055", darkscaleHealer_vanilla),
   ("VAN_DS1_175", timberWolf_vanilla),
   ("VAN_DS1_185", arcaneShot),
   ("VAN_DS1_188", gladiatorsLongbow),
   ("VAN_DS1_233", mindBlast),
   ("VAN_EX1_001", lightwarden_vanilla),
   ("VAN_EX1_005", bigGameHunter),
   ("VAN_EX1_007", acolyteOfPain_vanilla),
   ("VAN_EX1_008", argentSquire),
   ("VAN_EX1_010", worgenInfiltrator),
   ("VAN_EX1_011", voodooDoctor),
   ("VAN_EX1_012", bloodmageThalnos_vanilla),
   ("VAN_EX1_015", noviceEngineer),
   ("VAN_EX1_017", junglePanther),
   ("VAN_EX1_019", shatteredSunCleric),
   ("VAN_EX1_020", scarletCrusader),
   ("VAN_EX1_021", thrallmarFarseer),
   ("VAN_EX1_023", silvermoonGuardian),
   ("VAN_EX1_025", dragonlingMechanic),
   ("VAN_EX1_028", stranglethornTiger),
   ("VAN_EX1_029", leperGnome),
   ("VAN_EX1_032", sunwalker),
   ("VAN_EX1_033", windfuryHarpy),
   ("VAN_EX1_046", darkIronDwarf),
   ("VAN_EX1_048", spellbreaker),
   ("VAN_EX1_055", manaAddict),
   ("VAN_EX1_067", argentCommander),
   ("VAN_EX1_095", gadgetzanAuctioneer_vanilla),
   ("VAN_EX1_096", lootHoarder),
   ("VAN_EX1_097", abomination_vanilla),
   ("VAN_EX1_110", cairneBloodhoof_vanilla),
   ("VAN_EX1_116", leeroyJenkins_vanilla),
   ("VAN_EX1_124", eviscerate),
   ("VAN_EX1_129", fanOfKnives_vanilla),
   ("VAN_EX1_130", nobleSacrifice_vanilla),
   ("VAN_EX1_131", defiasRingleader),
   ("VAN_EX1_133", perditionsBlade),
   ("VAN_EX1_134", si7Agent_vanilla),
   ("VAN_EX1_154", wrath),
   ("VAN_EX1_160", powerOfTheWild),
   ("VAN_EX1_162", direWolfAlpha),
   ("VAN_EX1_165", druidOfTheClaw_vanilla),
   ("VAN_EX1_166", keeperOfTheGrove),
   ("VAN_EX1_169", innervate_vanilla),
   ("VAN_EX1_173", starfire),
   ("VAN_EX1_178", ancientOfWar),
   ("VAN_EX1_238", lightningBolt),
   ("VAN_EX1_241", lavaBurst),
   ("VAN_EX1_243", dustDevil_vanilla),
   ("VAN_EX1_245", earthShock),
   ("VAN_EX1_247", stormforgedAxe),
   ("VAN_EX1_248", feralSpirit_vanilla),
   ("VAN_EX1_250", earthElemental_vanilla),
   ("VAN_EX1_277", arcaneMissiles),
   ("VAN_EX1_278", shiv),
   ("VAN_EX1_279", pyroblast),
   ("VAN_EX1_283", frostElemental_vanilla),
   ("VAN_EX1_284", azureDrake_vanilla),
   ("VAN_EX1_287", counterspell),
   ("VAN_EX1_289", iceBarrier),
   ("VAN_EX1_295", iceBlock),
   ("VAN_EX1_309", siphonSoul_vanilla),
   ("VAN_EX1_312", twistingNether),
   ("VAN_EX1_313", pitLord),
   ("VAN_EX1_319", flameImp),
   ("VAN_EX1_332", silence),
   ("VAN_EX1_354", layOnHands_vanilla),
   ("VAN_EX1_384", avengingWrath),
   ("VAN_EX1_396", mogushanWarden),
   ("VAN_EX1_399", gurubashiBerserker_vanilla),
   ("VAN_EX1_400", whirlwind),
   ("VAN_EX1_402", armorsmith),
   ("VAN_EX1_405", shieldbearer_vanilla),
   ("VAN_EX1_506", murlocTidehunter),
   ("VAN_EX1_534", savannahHighmane_vanilla),
   ("VAN_EX1_543", kingKrush),
   ("VAN_EX1_554", snakeTrap),
   ("VAN_EX1_556", harvestGolem),
   ("VAN_EX1_565", flametongueTotem),
   ("VAN_EX1_567", doomhammer),
   ("VAN_EX1_570", bite),
   ("VAN_EX1_575", manaTideTotem),
   ("VAN_EX1_577", theBeast_vanilla),
   ("VAN_EX1_582", dalaranMage),
   ("VAN_EX1_583", priestessOfElune),
   ("VAN_EX1_593", nightblade),
   ("VAN_EX1_594", vaporize),
   ("VAN_EX1_595", cultMaster_vanilla),
   ("VAN_EX1_604", frothingBerserker),
   ("VAN_EX1_606", shieldBlock_vanilla),
   ("VAN_EX1_608", sorcerersApprentice_vanilla),
   ("VAN_EX1_609", snipe_vanilla),
   ("VAN_EX1_610", explosiveTrap),
   ("VAN_EX1_621", circleOfHealing),
   ("VAN_EX1_622", shadowWordDeath_vanilla),
   ("VAN_EX1_623", templeEnforcer_vanilla),
   ("VAN_EX1_624", holyFire),
   ("VAN_EX1_626", massDispel),
   ("VAN_NEW1_003", sacrificialPact_vanilla),
   ("VAN_NEW1_007", starfall),
   ("VAN_NEW1_008", ancientOfLore_vanilla),
   ("VAN_NEW1_010", alakirTheWindlord_vanilla),
   ("VAN_NEW1_011", korkronElite),
   ("VAN_NEW1_012", manaWyrm),
   ("VAN_NEW1_020", wildPyromancer_vanilla),
   ("VAN_NEW1_023", faerieDragon),
   ("VAN_NEW1_026", violetTeacher),
   ("VAN_NEW1_040", hogger),
   ("VAN_tt_004", flesheatingGhoul_vanilla),
   ("WC_037", venomstrikeBow),
   ("WC_701", felrattler),
   ("WON_018", snipe),
   ("WON_025", dreadscale),
   ("WON_031", manaWyrm),
   ("WON_048", layOnHands),
   ("WON_062", shadowbomber),
   ("WON_086", callInTheFinishers),
   ("WON_093", demonfuse),
   ("WON_096", darkPeddler),
   ("WON_300", virmenSensei),
   ("WON_312", wickerflameBurnbristle),
   ("WON_315", darkshireAlchemist),
   ("WON_316", shadoPanRider),
   ("WON_338", axeFlinger),
   ("WON_341", flameLance),
   ("WON_357", acolyteOfPain),
   ("WON_366", worgenGreaser),
   ("WW_080", amphibiousElixir),
   ("WW_090", giantTumbleweed),
   ("WW_376", cactusRager),
   ("WW_391", goldPanner),
   ("WW_410", tripleSevens),
   ("YOD_003", wingedGuardian),
   ("YOD_010", shotbot),
   ("YOD_016", skyvateer),
   ("YOD_022", riskySkipper),
   ("YOP_022", mistrunner),
   ("YOP_033", backfire),
   ("tt_004", flesheatingGhoul)]

end Hearthstone.RealCards
