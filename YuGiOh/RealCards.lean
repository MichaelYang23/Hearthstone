import YuGiOh.Basic

/-!
# 游戏王：真实卡牌

**由 `scripts/import_yugioh.py generate` 从 `data/yugioh/cards.json` 生成，请不要手动修改。**
数据日期 2026-12-05。卡名和效果文本 © Studio Dice/SHUEISHA, TV TOKYO, KONAMI；中文译名来自百鸽（ygocdb.com）。

只收录这一阶段的模型（`Basic.lean`）能**精确**表示的卡：

* 通常怪兽（不含灵摆怪兽）：687 张；
* 效果只有贯穿、直接攻击、两次攻击这几种能力的效果怪兽：20 张，要求英文效果文本的**每一句**都是这几种能力的固定写法之一；
* 手坑（效果是从手卡丢弃发动的一个诱发即时效果）：2 张；
* 效果能用 `Effect` 表示的通常魔法和速攻魔法：23 张；
* 效果能用 `Trigger` 和 `Effect` 表示的通常陷阱和反击陷阱：13 张。

手坑、魔法和陷阱要求英文效果文本**整段**符合一个模板（比如「Draw 2 cards.」）。
每张卡的标识符由英文名转成驼峰式，`name` 字段是中文名。完整的统计见 `data/yugioh/COVERAGE.md`。
-/

namespace YuGiOh.RealCards

/-! ## 怪兽 -/

/-- 3万年的白龟（30,000-Year White Turtle）· 水属性 · 水族 · 5 星 · 攻 1250 / 守 2100 · 通常怪兽 · 密码 11714098 -/
def c30000YearWhiteTurtle : Card :=
  { name := "3万年的白龟", kind := .monster { level := 5, atk := 1250, dfn := 2100 } }

/-- 彩虹鱼（7 Colored Fish）· 水属性 · 鱼族 · 4 星 · 攻 1800 / 守 800 · 通常怪兽 · 密码 23771716 -/
def c7ColoredFish : Card :=
  { name := "彩虹鱼", kind := .monster { level := 4, atk := 1800, dfn := 800 } }

/-- 绝对的王者-大盗掠龙（Absolute King - Megaplunder）· 地属性 · 恐龙族 · 6 星 · 攻 2000 / 守 1500 · 通常怪兽 · 密码 27553701 -/
def absoluteKingMegaplunder : Card :=
  { name := "绝对的王者-大盗掠龙", kind := .monster { level := 6, atk := 2000, dfn := 1500 } }

/-- 开在深渊的花（Abyss Flower）· 地属性 · 植物族 · 2 星 · 攻 750 / 守 400 · 通常怪兽 · 密码 40387124 -/
def abyssFlower : Card :=
  { name := "开在深渊的花", kind := .monster { level := 2, atk := 750, dfn := 400 } }

/-- 酸液爬虫（Acid Crawler）· 地属性 · 昆虫族 · 3 星 · 攻 900 / 守 700 · 通常怪兽 · 密码 77568553 -/
def acidCrawler : Card :=
  { name := "酸液爬虫", kind := .monster { level := 3, atk := 900, dfn := 700 } }

/-- 杂技猴（Acrobat Monkey）· 地属性 · 机械族 · 3 星 · 攻 1000 / 守 1800 · 通常怪兽 · 密码 47372349 -/
def acrobatMonkey : Card :=
  { name := "杂技猴", kind := .monster { level := 3, atk := 1000, dfn := 1800 } }

/-- 空气吸收者（Air Eater）· 风属性 · 恶魔族 · 6 星 · 攻 2100 / 守 1600 · 通常怪兽 · 密码 8353769 -/
def airEater : Card :=
  { name := "空气吸收者", kind := .monster { level := 6, atk := 2100, dfn := 1600 } }

/-- 彼者（Aitsu）· 炎属性 · 天使族 · 5 星 · 攻 100 / 守 100 · 通常怪兽 · 密码 48202661 -/
def aitsu : Card :=
  { name := "彼者", kind := .monster { level := 5, atk := 100, dfn := 100 } }

/-- 红A（Akakieisu）· 暗属性 · 魔法师族 · 3 星 · 攻 1000 / 守 800 · 通常怪兽 · 密码 38035986 -/
def akakieisu : Card :=
  { name := "红A", kind := .monster { level := 3, atk := 1000, dfn := 800 } }

/-- 卡库塔斯（Akihiron）· 水属性 · 水族 · 5 星 · 攻 1700 / 守 1400 · 通常怪兽 · 密码 36904469 -/
def akihiron : Card :=
  { name := "卡库塔斯", kind := .monster { level := 5, atk := 1700, dfn := 1400 } }

/-- 紫翠玉龙（Alexandrite Dragon）· 光属性 · 龙族 · 4 星 · 攻 2000 / 守 100 · 通常怪兽 · 密码 43096270 -/
def alexandriteDragon : Card :=
  { name := "紫翠玉龙", kind := .monster { level := 4, atk := 2000, dfn := 100 } }

/-- 外星人士兵（Alien Shocktrooper）· 地属性 · 爬虫类族 · 4 星 · 攻 1900 / 守 800 · 通常怪兽 · 密码 97127906 -/
def alienShocktrooper : Card :=
  { name := "外星人士兵", kind := .monster { level := 4, atk := 1900, dfn := 800 } }

/-- 锯足锹形虫（Alinsection）· 地属性 · 昆虫族 · 3 星 · 攻 950 / 守 700 · 通常怪兽 · 密码 70924884 -/
def alinsection : Card :=
  { name := "锯足锹形虫", kind := .monster { level := 3, atk := 950, dfn := 700 } }

/-- 翼龙战士（Alligator's Sword）· 地属性 · 兽族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 64428736 -/
def alligatorsSword : Card :=
  { name := "翼龙战士", kind := .monster { level := 4, atk := 1500, dfn := 1200 } }

/-- 盟军·头脑（Ally Mind）· 暗属性 · 机械族 · 5 星 · 攻 1800 / 守 1400 · 调整 · 通常怪兽 · 密码 40155554 -/
def allyMind : Card :=
  { name := "盟军·头脑", kind := .monster { level := 5, atk := 1800, dfn := 1400 } }

/-- 正义盟军 辉剑鸟（Ally of Justice Clausolas）· 暗属性 · 机械族 · 6 星 · 攻 2300 / 守 1200 · 通常怪兽 · 密码 89386122 -/
def allyOfJusticeClausolas : Card :=
  { name := "正义盟军 辉剑鸟", kind := .monster { level := 6, atk := 2300, dfn := 1200 } }

/-- 磁石战士α（Alpha The Magnet Warrior）· 地属性 · 岩石族 · 4 星 · 攻 1400 / 守 1700 · 通常怪兽 · 密码 99785935 -/
def alphaTheMagnetWarrior : Card :=
  { name := "磁石战士α", kind := .monster { level := 4, atk := 1400, dfn := 1700 } }

/-- 海原的女战士（Amazon of the Seas）· 水属性 · 鱼族 · 4 星 · 攻 1300 / 守 1400 · 通常怪兽 · 密码 17968114 -/
def amazonOfTheSeas : Card :=
  { name := "海原的女战士", kind := .monster { level := 4, atk := 1300, dfn := 1400 } }

/-- 半鱼兽（Amphibian Beast）· 水属性 · 鱼族 · 6 星 · 攻 2400 / 守 2000 · 通常怪兽 · 密码 67371383 -/
def amphibianBeast : Card :=
  { name := "半鱼兽", kind := .monster { level := 6, atk := 2400, dfn := 2000 } }

/-- 魔天老（Ancient Brain）· 暗属性 · 恶魔族 · 3 星 · 攻 1000 / 守 700 · 通常怪兽 · 密码 42431843 -/
def ancientBrain : Card :=
  { name := "魔天老", kind := .monster { level := 3, atk := 1000, dfn := 700 } }

/-- 古代精灵（Ancient Elf）· 光属性 · 魔法师族 · 4 星 · 攻 1450 / 守 1200 · 通常怪兽 · 密码 93221206 -/
def ancientElf : Card :=
  { name := "古代精灵", kind := .monster { level := 4, atk := 1450, dfn := 1200 } }

/-- 太古之壶（Ancient Jar）· 地属性 · 岩石族 · 1 星 · 攻 400 / 守 200 · 通常怪兽 · 密码 81492226 -/
def ancientJar : Card :=
  { name := "太古之壶", kind := .monster { level := 1, atk := 400, dfn := 200 } }

/-- 古代的蜥蜴战士（Ancient Lizard Warrior）· 地属性 · 爬虫类族 · 4 星 · 攻 1400 / 守 1100 · 通常怪兽 · 密码 43230671 -/
def ancientLizardWarrior : Card :=
  { name := "古代的蜥蜴战士", kind := .monster { level := 4, atk := 1400, dfn := 1100 } }

/-- 大森林的长老（Ancient One of the Deep Forest）· 地属性 · 兽族 · 6 星 · 攻 1800 / 守 1900 · 通常怪兽 · 密码 14015067 -/
def ancientOneOfTheDeepForest : Card :=
  { name := "大森林的长老", kind := .monster { level := 6, atk := 1800, dfn := 1900 } }

/-- 古代魔导士（Ancient Sorcerer）· 暗属性 · 魔法师族 · 4 星 · 攻 1000 / 守 1300 · 通常怪兽 · 密码 36821538 -/
def ancientSorcerer : Card :=
  { name := "古代魔导士", kind := .monster { level := 4, atk := 1000, dfn := 1300 } }

/-- 钢铁之心（Ancient Tool）· 暗属性 · 机械族 · 5 星 · 攻 1700 / 守 1400 · 通常怪兽 · 密码 49587396 -/
def ancientTool : Card :=
  { name := "钢铁之心", kind := .monster { level := 5, atk := 1700, dfn := 1400 } }

/-- 悟道的老树（Ancient Tree of Enlightenment）· 地属性 · 植物族 · 3 星 · 攻 600 / 守 1500 · 通常怪兽 · 密码 86421986 -/
def ancientTreeOfEnlightenment : Card :=
  { name := "悟道的老树", kind := .monster { level := 3, atk := 600, dfn := 1500 } }

/-- 曼陀罗天使号手（Angel Trumpeter）· 地属性 · 植物族 · 4 星 · 攻 1900 / 守 1600 · 调整 · 通常怪兽 · 密码 87979586 -/
def angelTrumpeter : Card :=
  { name := "曼陀罗天使号手", kind := .monster { level := 4, atk := 1900, dfn := 1600 } }

/-- 异宇宙龙（Anotherverse Dragon）· 光属性 · 龙族 · 8 星 · 攻 2500 / 守 2000 · 通常怪兽 · 密码 47484352 -/
def anotherverseDragon : Card :=
  { name := "异宇宙龙", kind := .monster { level := 8, atk := 2500, dfn := 2000 } }

/-- 异宇宙暴食魔（Anotherverse Gluttonia）· 暗属性 · 恶魔族 · 8 星 · 攻 2500 / 守 2000 · 通常怪兽 · 密码 86893702 -/
def anotherverseGluttonia : Card :=
  { name := "异宇宙暴食魔", kind := .monster { level := 8, atk := 2500, dfn := 2000 } }

/-- 异宇宙暮阳神（Anotherverse Solaria）· 炎属性 · 炎族 · 8 星 · 攻 2500 / 守 2000 · 通常怪兽 · 密码 63028558 -/
def anotherverseSolaria : Card :=
  { name := "异宇宙暮阳神", kind := .monster { level := 8, atk := 2500, dfn := 2000 } }

/-- 异宇宙军神（Anotherverse Stratios）· 地属性 · 战士族 · 8 星 · 攻 2500 / 守 2000 · 通常怪兽 · 密码 10949074 -/
def anotherverseStratios : Card :=
  { name := "异宇宙军神", kind := .monster { level := 8, atk := 2500, dfn := 2000 } }

/-- 暗杀者（Ansatsu）· 地属性 · 战士族 · 5 星 · 攻 1700 / 守 1200 · 通常怪兽 · 密码 48365709 -/
def ansatsu : Card :=
  { name := "暗杀者", kind := .monster { level := 5, atk := 1700, dfn := 1200 } }

/-- 恐龙人（Anthrosaurus）· 地属性 · 恐龙族 · 3 星 · 攻 1000 / 守 850 · 通常怪兽 · 密码 89904598 -/
def anthrosaurus : Card :=
  { name := "恐龙人", kind := .monster { level := 3, atk := 1000, dfn := 850 } }

/-- 水魔道士（Aqua Madoor）· 水属性 · 魔法师族 · 4 星 · 攻 1200 / 守 2000 · 通常怪兽 · 密码 85639257 -/
def aquaMadoor : Card :=
  { name := "水魔道士", kind := .monster { level := 4, atk := 1200, dfn := 2000 } }

/-- 水蛇（Aqua Snake）· 水属性 · 水族 · 3 星 · 攻 1050 / 守 900 · 通常怪兽 · 密码 12436646 -/
def aquaSnake : Card :=
  { name := "水蛇", kind := .monster { level := 3, atk := 1050, dfn := 900 } }

/-- 恶魔海狸（Archfiend Marmot of Nefariousness）· 地属性 · 兽族 · 2 星 · 攻 400 / 守 600 · 通常怪兽 · 密码 75889523 -/
def archfiendMarmotOfNefariousness : Card :=
  { name := "恶魔海狸", kind := .monster { level := 2, atk := 400, dfn := 600 } }

/-- 恶魔之镜（Archfiend Mirror）· 暗属性 · 恶魔族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 15150371 -/
def archfiendMirror : Card :=
  { name := "恶魔之镜", kind := .monster { level := 2, atk := 700, dfn := 600 } }

/-- 恶魔士兵（Archfiend Soldier）· 暗属性 · 恶魔族 · 4 星 · 攻 1900 / 守 1500 · 通常怪兽 · 密码 49881766 -/
def archfiendSoldier : Card :=
  { name := "恶魔士兵", kind := .monster { level := 4, atk := 1900, dfn := 1500 } }

/-- 阿罗妮（Arlownay）· 地属性 · 植物族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 14708569 -/
def arlownay : Card :=
  { name := "阿罗妮", kind := .monster { level := 3, atk := 800, dfn := 1000 } }

/-- 菊石骑士（Arma Knight）· 水属性 · 水族 · 4 星 · 攻 1000 / 守 1200 · 通常怪兽 · 密码 36151751 -/
def armaKnight : Card :=
  { name := "菊石骑士", kind := .monster { level := 4, atk := 1000, dfn := 1200 } }

/-- 铠甲剑尾战士（Armaill）· 地属性 · 战士族 · 3 星 · 攻 700 / 守 1300 · 通常怪兽 · 密码 53153481 -/
def armaill : Card :=
  { name := "铠甲剑尾战士", kind := .monster { level := 3, atk := 700, dfn := 1300 } }

/-- 铠蜥蜴（Armored Lizard）· 地属性 · 爬虫类族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 15480588 -/
def armoredLizard : Card :=
  { name := "铠蜥蜴", kind := .monster { level := 4, atk := 1500, dfn := 1200 } }

/-- 铠鼠（Armored Rat）· 地属性 · 兽族 · 3 星 · 攻 950 / 守 1100 · 通常怪兽 · 密码 16246527 -/
def armoredRat : Card :=
  { name := "铠鼠", kind := .monster { level := 3, atk := 950, dfn := 1100 } }

/-- 甲化海星（Armored Starfish）· 水属性 · 水族 · 4 星 · 攻 850 / 守 1400 · 通常怪兽 · 密码 17535588 -/
def armoredStarfish : Card :=
  { name := "甲化海星", kind := .monster { level := 4, atk := 850, dfn := 1400 } }

/-- 铠武者僵尸（Armored Zombie）· 暗属性 · 不死族 · 3 星 · 攻 1500 / 守 0 · 通常怪兽 · 密码 20277860 -/
def armoredZombie : Card :=
  { name := "铠武者僵尸", kind := .monster { level := 3, atk := 1500, dfn := 0 } }

/-- 海皇的长枪兵（Atlantean Pikeman）· 水属性 · 海龙族 · 2 星 · 攻 1400 / 守 0 · 通常怪兽 · 密码 26976414 -/
def atlanteanPikeman : Card :=
  { name := "海皇的长枪兵", kind := .monster { level := 2, atk := 1400, dfn := 0 } }

/-- 巨斧袭击者（Axe Raider）· 地属性 · 战士族 · 4 星 · 攻 1700 / 守 1150 · 通常怪兽 · 密码 48305365 -/
def axeRaider : Card :=
  { name := "巨斧袭击者", kind := .monster { level := 4, atk := 1700, dfn := 1150 } }

/-- 密林的黑龙王（B. Dragon Jungle King）· 地属性 · 龙族 · 6 星 · 攻 2100 / 守 1800 · 通常怪兽 · 密码 89832901 -/
def bDragonJungleKing : Card :=
  { name := "密林的黑龙王", kind := .monster { level := 6, atk := 2100, dfn := 1800 } }

/-- 宝贝龙（Baby Dragon）· 风属性 · 龙族 · 3 星 · 攻 1200 / 守 700 · 通常怪兽 · 密码 88819587 -/
def babyDragon : Card :=
  { name := "宝贝龙", kind := .monster { level := 3, atk := 1200, dfn := 700 } }

/-- 邪剑男爵（Baron of the Fiend Sword）· 暗属性 · 恶魔族 · 4 星 · 攻 1550 / 守 800 · 通常怪兽 · 密码 86325596 -/
def baronOfTheFiendSword : Card :=
  { name := "邪剑男爵", kind := .monster { level := 4, atk := 1550, dfn := 800 } }

/-- 枪管百合（Barrel Lily）· 地属性 · 植物族 · 3 星 · 攻 1100 / 守 600 · 通常怪兽 · 密码 67841515 -/
def barrelLily : Card :=
  { name := "枪管百合", kind := .monster { level := 3, atk := 1100, dfn := 600 } }

/-- 机枪岩（Barrel Rock）· 地属性 · 岩石族 · 4 星 · 攻 1000 / 守 1300 · 通常怪兽 · 密码 10476868 -/
def barrelRock : Card :=
  { name := "机枪岩", kind := .monster { level := 4, atk := 1000, dfn := 1300 } }

/-- 昆虫人（Basic Insect）· 地属性 · 昆虫族 · 2 星 · 攻 500 / 守 700 · 通常怪兽 · 密码 89091579 -/
def basicInsect : Card :=
  { name := "昆虫人", kind := .monster { level := 2, atk := 500, dfn := 700 } }

/-- 机械蝙蝠（Bat）· 风属性 · 机械族 · 1 星 · 攻 300 / 守 350 · 通常怪兽 · 密码 72076281 -/
def bat : Card :=
  { name := "机械蝙蝠", kind := .monster { level := 1, atk := 300, dfn := 350 } }

/-- 战斗橄榄球员（Battle Footballer）· 炎属性 · 机械族 · 4 星 · 攻 1000 / 守 2100 · 通常怪兽 · 密码 48094997 -/
def battleFootballer : Card :=
  { name := "战斗橄榄球员", kind := .monster { level := 4, atk := 1000, dfn := 2100 } }

/-- 牛头人（Battle Ox）· 地属性 · 兽战士族 · 4 星 · 攻 1700 / 守 1000 · 通常怪兽 · 密码 5053103 -/
def battleOx : Card :=
  { name := "牛头人", kind := .monster { level := 4, atk := 1700, dfn := 1000 } }

/-- 牛魔人（Battle Steer）· 地属性 · 兽战士族 · 5 星 · 攻 1800 / 守 1300 · 通常怪兽 · 密码 18246479 -/
def battleSteer : Card :=
  { name := "牛魔人", kind := .monster { level := 5, atk := 1800, dfn := 1300 } }

/-- 格斗战士 阿提米特（Battle Warrior）· 地属性 · 战士族 · 3 星 · 攻 700 / 守 1000 · 通常怪兽 · 密码 55550921 -/
def battleWarrior : Card :=
  { name := "格斗战士 阿提米特", kind := .monster { level := 3, atk := 700, dfn := 1000 } }

/-- 鸟嘴蛇（Beaked Snake）· 地属性 · 爬虫类族 · 3 星 · 攻 800 / 守 900 · 通常怪兽 · 密码 6103114 -/
def beakedSnake : Card :=
  { name := "鸟嘴蛇", kind := .monster { level := 3, atk := 800, dfn := 900 } }

/-- 豌豆战士（Bean Soldier）· 地属性 · 植物族 · 4 星 · 攻 1400 / 守 1300 · 通常怪兽 · 密码 84990171 -/
def beanSoldier : Card :=
  { name := "豌豆战士", kind := .monster { level := 4, atk := 1400, dfn := 1300 } }

/-- 塔瓦弯刀恶魔（Beast of Talwar）· 暗属性 · 恶魔族 · 6 星 · 攻 2400 / 守 2150 · 通常怪兽 · 密码 11761845 -/
def beastOfTalwar : Card :=
  { name := "塔瓦弯刀恶魔", kind := .monster { level := 6, atk := 2400, dfn := 2150 } }

/-- 美丽的魔物使（Beautiful Beast Trainer）· 地属性 · 战士族 · 5 星 · 攻 1750 / 守 1500 · 通常怪兽 · 密码 29616941 -/
def beautifulBeastTrainer : Card :=
  { name := "美丽的魔物使", kind := .monster { level := 5, atk := 1750, dfn := 1500 } }

/-- 斩首的美女（Beautiful Headhuntress）· 地属性 · 战士族 · 4 星 · 攻 1600 / 守 800 · 通常怪兽 · 密码 16899564 -/
def beautifulHeadhuntress : Card :=
  { name := "斩首的美女", kind := .monster { level := 4, atk := 1600, dfn := 800 } }

/-- 路易斯（Beaver Warrior）· 地属性 · 兽战士族 · 4 星 · 攻 1200 / 守 1500 · 通常怪兽 · 密码 32452818 -/
def beaverWarrior : Card :=
  { name := "路易斯", kind := .monster { level := 4, atk := 1200, dfn := 1500 } }

/-- 被星杯所劝诱者（Beckoned by the World Chalice）· 地属性 · 战士族 · 4 星 · 攻 1800 / 守 0 · 通常怪兽 · 密码 58400390 -/
def beckonedByTheWorldChalice : Card :=
  { name := "被星杯所劝诱者", kind := .monster { level := 4, atk := 1800, dfn := 0 } }

/-- 大肚海蛇（Behegon）· 水属性 · 水族 · 4 星 · 攻 1350 / 守 1000 · 通常怪兽 · 密码 94022093 -/
def behegon : Card :=
  { name := "大肚海蛇", kind := .monster { level := 4, atk := 1350, dfn := 1000 } }

/-- 磁石战士β（Beta The Magnet Warrior）· 地属性 · 岩石族 · 4 星 · 攻 1700 / 守 1600 · 通常怪兽 · 密码 39256679 -/
def betaTheMagnetWarrior : Card :=
  { name := "磁石战士β", kind := .monster { level := 4, atk := 1700, dfn := 1600 } }

/-- 巨大蚂蚁（Big Insect）· 地属性 · 昆虫族 · 4 星 · 攻 1200 / 守 1500 · 通常怪兽 · 密码 53606874 -/
def bigInsect : Card :=
  { name := "巨大蚂蚁", kind := .monster { level := 4, atk := 1200, dfn := 1500 } }

/-- 巨大树熊（Big Koala）· 地属性 · 兽族 · 7 星 · 攻 2700 / 守 2000 · 通常怪兽 · 密码 42129512 -/
def bigKoala : Card :=
  { name := "巨大树熊", kind := .monster { level := 7, atk := 2700, dfn := 2000 } }

/-- 封印之锁（Binding Chain）· 光属性 · 天使族 · 3 星 · 攻 1000 / 守 1100 · 通常怪兽 · 密码 8058240 -/
def bindingChain : Card :=
  { name := "封印之锁", kind := .monster { level := 3, atk := 1000, dfn := 1100 } }

/-- 生化植物（Bio Plant）· 暗属性 · 恶魔族 · 3 星 · 攻 600 / 守 1300 · 通常怪兽 · 密码 7670542 -/
def bioPlant : Card :=
  { name := "生化植物", kind := .monster { level := 3, atk := 600, dfn := 1300 } }

/-- 生化僧侣（Bio-Mage）· 光属性 · 天使族 · 3 星 · 攻 1150 / 守 1000 · 通常怪兽 · 密码 58696829 -/
def bioMage : Card :=
  { name := "生化僧侣", kind := .monster { level := 3, atk := 1150, dfn := 1000 } }

/-- 比特机灵（Bitron）· 地属性 · 电子界族 · 2 星 · 攻 200 / 守 2000 · 通常怪兽 · 密码 36211150 -/
def bitron : Card :=
  { name := "比特机灵", kind := .monster { level := 2, atk := 200, dfn := 2000 } }

/-- 混沌战士（Black Luster Soldier）· 地属性 · 战士族 · 8 星 · 攻 3000 / 守 2500 · 通常怪兽 · 密码 无 -/
def blackLusterSoldier : Card :=
  { name := "混沌战士", kind := .monster { level := 8, atk := 3000, dfn := 2500 } }

/-- 暗黑之龙王（Blackland Fire Dragon）· 暗属性 · 龙族 · 4 星 · 攻 1500 / 守 800 · 通常怪兽 · 密码 87564352 -/
def blacklandFireDragon : Card :=
  { name := "暗黑之龙王", kind := .monster { level := 4, atk := 1500, dfn := 800 } }

/-- 利刃滑冰者（Blade Skater）· 地属性 · 战士族 · 4 星 · 攻 1400 / 守 1500 · 通常怪兽 · 密码 97023549 -/
def bladeSkater : Card :=
  { name := "利刃滑冰者", kind := .monster { level := 4, atk := 1400, dfn := 1500 } }

/-- 火炎木人18（Blazing Inpachi）· 炎属性 · 炎族 · 4 星 · 攻 1850 / 守 0 · 通常怪兽 · 密码 5464695 -/
def blazingInpachi : Card :=
  { name := "火炎木人18", kind := .monster { level := 4, atk := 1850, dfn := 0 } }

/-- 碎块人（Blocker）· 暗属性 · 机械族 · 4 星 · 攻 850 / 守 1800 · 通常怪兽 · 密码 34743446 -/
def blocker : Card :=
  { name := "碎块人", kind := .monster { level := 4, atk := 850, dfn := 1800 } }

/-- 青色眼银僵尸（Blue-Eyed Silver Zombie）· 暗属性 · 不死族 · 3 星 · 攻 900 / 守 700 · 通常怪兽 · 密码 35282433 -/
def blueEyedSilverZombie : Card :=
  { name := "青色眼银僵尸", kind := .monster { level := 3, atk := 900, dfn := 700 } }

/-- 青眼白龙（Blue-Eyes White Dragon）· 光属性 · 龙族 · 8 星 · 攻 3000 / 守 2500 · 通常怪兽 · 密码 89631139 -/
def blueEyesWhiteDragon : Card :=
  { name := "青眼白龙", kind := .monster { level := 8, atk := 3000, dfn := 2500 } }

/-- 苍翼冠鸟（Blue-Winged Crown）· 风属性 · 鸟兽族 · 4 星 · 攻 1600 / 守 1200 · 通常怪兽 · 密码 41396436 -/
def blueWingedCrown : Card :=
  { name := "苍翼冠鸟", kind := .monster { level := 4, atk := 1600, dfn := 1200 } }

/-- 魔货物车辆 博科伊奇（Bokoichi the Freightening Car）· 暗属性 · 机械族 · 2 星 · 攻 500 / 守 500 · 通常怪兽 · 密码 8715625 -/
def bokoichiTheFreighteningCar : Card :=
  { name := "魔货物车辆 博科伊奇", kind := .monster { level := 2, atk := 500, dfn := 500 } }

/-- 电击蜗牛（Bolt Escargot）· 水属性 · 雷族 · 5 星 · 攻 1400 / 守 1500 · 通常怪兽 · 密码 12146024 -/
def boltEscargot : Card :=
  { name := "电击蜗牛", kind := .monster { level := 5, atk := 1400, dfn := 1500 } }

/-- 电击企鹅（Bolt Penguin）· 水属性 · 雷族 · 3 星 · 攻 1100 / 守 800 · 通常怪兽 · 密码 48531733 -/
def boltPenguin : Card :=
  { name := "电击企鹅", kind := .monster { level := 3, atk := 1100, dfn := 800 } }

/-- 骨鼠（Bone Mouse）· 暗属性 · 不死族 · 1 星 · 攻 400 / 守 300 · 通常怪兽 · 密码 21239280 -/
def boneMouse : Card :=
  { name := "骨鼠", kind := .monster { level := 1, atk := 400, dfn := 300 } }

/-- 骨海马（Boneheimer）· 水属性 · 水族 · 3 星 · 攻 850 / 守 400 · 通常怪兽 · 密码 98456117 -/
def boneheimer : Card :=
  { name := "骨海马", kind := .monster { level := 3, atk := 850, dfn := 400 } }

/-- 书之精灵（Boo Koo）· 暗属性 · 魔法师族 · 2 星 · 攻 650 / 守 500 · 通常怪兽 · 密码 68963107 -/
def booKoo : Card :=
  { name := "书之精灵", kind := .monster { level := 2, atk := 650, dfn := 500 } }

/-- 神鱼（Bottom Dweller）· 水属性 · 鱼族 · 5 星 · 攻 1650 / 守 1700 · 通常怪兽 · 密码 81386177 -/
def bottomDweller : Card :=
  { name := "神鱼", kind := .monster { level := 5, atk := 1650, dfn := 1700 } }

/-- 岩石龟（Boulder Tortoise）· 水属性 · 水族 · 6 星 · 攻 1450 / 守 2200 · 通常怪兽 · 密码 9540040 -/
def boulderTortoise : Card :=
  { name := "岩石龟", kind := .monster { level := 6, atk := 1450, dfn := 2200 } }

/-- 剪刀勇士（Brave Scizzar）· 暗属性 · 机械族 · 4 星 · 攻 1300 / 守 1000 · 通常怪兽 · 密码 74277583 -/
def braveScizzar : Card :=
  { name := "剪刀勇士", kind := .monster { level := 4, atk := 1300, dfn := 1000 } }

/-- 勒库纳斯之吸雷 闪电比熊犬（Brise the Lightning Lampreyer of Lukunas）· 光属性 · 雷族 · 1 星 · 攻 100 / 守 2100 · 通常怪兽 · 密码 80222045 -/
def briseTheLightningLampreyerOfLukunas : Card :=
  { name := "勒库纳斯之吸雷 闪电比熊犬", kind := .monster { level := 1, atk := 100, dfn := 2100 } }

/-- 小白兔（Bunilla）· 地属性 · 兽族 · 1 星 · 攻 150 / 守 2050 · 通常怪兽 · 密码 69380702 -/
def bunilla : Card :=
  { name := "小白兔", kind := .monster { level := 1, atk := 150, dfn := 2050 } }

/-- 强盗鼠（Burglar）· 地属性 · 兽族 · 3 星 · 攻 850 / 守 800 · 通常怪兽 · 密码 6297941 -/
def burglar : Card :=
  { name := "强盗鼠", kind := .monster { level := 3, atk := 850, dfn := 800 } }

/-- 命运之蜡烛（Candle of Fate）· 暗属性 · 恶魔族 · 2 星 · 攻 600 / 守 600 · 通常怪兽 · 密码 47695416 -/
def candleOfFate : Card :=
  { name := "命运之蜡烛", kind := .monster { level := 2, atk := 600, dfn := 600 } }

/-- 精灵剑士（Celtic Guardian）· 地属性 · 战士族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 91152256 -/
def celticGuardian : Card :=
  { name := "精灵剑士", kind := .monster { level := 4, atk := 1400, dfn := 1200 } }

/-- 六武众的侍从（Chamberlain of the Six Samurai）· 地属性 · 战士族 · 3 星 · 攻 200 / 守 2000 · 通常怪兽 · 密码 44430454 -/
def chamberlainOfTheSixSamurai : Card :=
  { name := "六武众的侍从", kind := .monster { level := 3, atk := 200, dfn := 2000 } }

/-- 变形史莱姆（Change Slime）· 水属性 · 水族 · 1 星 · 攻 400 / 守 300 · 通常怪兽 · 密码 18914778 -/
def changeSlime : Card :=
  { name := "变形史莱姆", kind := .monster { level := 1, atk := 400, dfn := 300 } }

/-- 大木炭18（Charcoal Inpachi）· 炎属性 · 炎族 · 1 星 · 攻 100 / 守 2100 · 通常怪兽 · 密码 13179332 -/
def charcoalInpachi : Card :=
  { name := "大木炭18", kind := .monster { level := 1, atk := 100, dfn := 2100 } }

/-- 被星杯所选中者（Chosen by the World Chalice）· 炎属性 · 念动力族 · 3 星 · 攻 1600 / 守 0 · 通常怪兽 · 密码 22916281 -/
def chosenByTheWorldChalice : Card :=
  { name := "被星杯所选中者", kind := .monster { level := 3, atk := 1600, dfn := 0 } }

/-- 格斗鼠 吱助（Chu-Ske the Mouse Fighter）· 地属性 · 兽族 · 3 星 · 攻 1200 / 守 0 · 通常怪兽 · 密码 8508055 -/
def chuSkeTheMouseFighter : Card :=
  { name := "格斗鼠 吱助", kind := .monster { level := 3, atk := 1200, dfn := 0 } }

/-- 魔键铳士-克莱维斯（Clavkiys, the Magikey Skyblaster）· 暗属性 · 战士族 · 4 星 · 攻 1900 / 守 1900 · 通常怪兽 · 密码 98234196 -/
def clavkiysTheMagikeySkyblaster : Card :=
  { name := "魔键铳士-克莱维斯", kind := .monster { level := 4, atk := 1900, dfn := 1900 } }

/-- 利爪杀手（Claw Reacher）· 暗属性 · 恶魔族 · 3 星 · 攻 1000 / 守 800 · 通常怪兽 · 密码 41218256 -/
def clawReacher : Card :=
  { name := "利爪杀手", kind := .monster { level := 3, atk := 1000, dfn := 800 } }

/-- 云魔物-小烟球（Cloudian - Smoke Ball）· 水属性 · 天使族 · 1 星 · 攻 200 / 守 600 · 通常怪兽 · 密码 80825553 -/
def cloudianSmokeBall : Card :=
  { name := "云魔物-小烟球", kind := .monster { level := 1, atk := 200, dfn := 600 } }

/-- 杀人小丑僵尸（Clown Zombie）· 暗属性 · 不死族 · 2 星 · 攻 1350 / 守 0 · 通常怪兽 · 密码 92667214 -/
def clownZombie : Card :=
  { name := "杀人小丑僵尸", kind := .monster { level := 2, atk := 1350, dfn := 0 } }

/-- 死亡鲨（Corroding Shark）· 暗属性 · 不死族 · 3 星 · 攻 1100 / 守 700 · 通常怪兽 · 密码 34290067 -/
def corrodingShark : Card :=
  { name := "死亡鲨", kind := .monster { level := 3, atk := 1100, dfn := 700 } }

/-- 宇宙女王（Cosmo Queen）· 暗属性 · 魔法师族 · 8 星 · 攻 2900 / 守 2450 · 通常怪兽 · 密码 38999506 -/
def cosmoQueen : Card :=
  { name := "宇宙女王", kind := .monster { level := 8, atk := 2900, dfn := 2450 } }

/-- 伏地龙（Crawling Dragon）· 地属性 · 龙族 · 5 星 · 攻 1600 / 守 1400 · 通常怪兽 · 密码 67494157 -/
def crawlingDragon : Card :=
  { name := "伏地龙", kind := .monster { level := 5, atk := 1600, dfn := 1400 } }

/-- 贪尸龙（Crawling Dragon #2）· 地属性 · 恐龙族 · 4 星 · 攻 1600 / 守 1200 · 通常怪兽 · 密码 38289717 -/
def crawlingDragon2 : Card :=
  { name := "贪尸龙", kind := .monster { level := 4, atk := 1600, dfn := 1200 } }

/-- 狂鱼（Crazy Fish）· 水属性 · 鱼族 · 4 星 · 攻 1600 / 守 1200 · 通常怪兽 · 密码 53713014 -/
def crazyFish : Card :=
  { name := "狂鱼", kind := .monster { level := 4, atk := 1600, dfn := 1200 } }

/-- 卡骆鳄鱼（Crocodile）· 光属性 · 爬虫类族 · 3 星 · 攻 1300 / 守 1300 · 通常怪兽 · 密码 77699839 -/
def crocodile : Card :=
  { name := "卡骆鳄鱼", kind := .monster { level := 3, atk := 1300, dfn := 1300 } }

/-- 乌鸦天狗（Crow Goblin）· 风属性 · 鸟兽族 · 5 星 · 攻 1850 / 守 1600 · 通常怪兽 · 密码 77998771 -/
def crowGoblin : Card :=
  { name := "乌鸦天狗", kind := .monster { level := 5, atk := 1850, dfn := 1600 } }

/-- 领取星杯的巫女（Crowned by the World Chalice）· 水属性 · 魔法师族 · 2 星 · 攻 0 / 守 2100 · 通常怪兽 · 密码 95511642 -/
def crownedByTheWorldChalice : Card :=
  { name := "领取星杯的巫女", kind := .monster { level := 2, atk := 0, dfn := 2100 } }

/-- 诅咒之龙（Curse of Dragon）· 暗属性 · 龙族 · 5 星 · 攻 2000 / 守 1500 · 通常怪兽 · 密码 28279543 -/
def curseOfDragon : Card :=
  { name := "诅咒之龙", kind := .monster { level := 5, atk := 2000, dfn := 1500 } }

/-- 黑魔族的幕帘（Curtain of the Dark Ones）· 暗属性 · 魔法师族 · 2 星 · 攻 600 / 守 500 · 通常怪兽 · 密码 22026707 -/
def curtainOfTheDarkOnes : Card :=
  { name := "黑魔族的幕帘", kind := .monster { level := 2, atk := 600, dfn := 500 } }

/-- 突击兵（Cyber Commander）· 暗属性 · 机械族 · 2 星 · 攻 750 / 守 700 · 通常怪兽 · 密码 6400512 -/
def cyberCommander : Card :=
  { name := "突击兵", kind := .monster { level := 2, atk := 750, dfn := 700 } }

/-- 机械猎鹰（Cyber Falcon）· 风属性 · 机械族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 30655537 -/
def cyberFalcon : Card :=
  { name := "机械猎鹰", kind := .monster { level := 4, atk := 1400, dfn := 1200 } }

/-- 机械士兵（Cyber Soldier）· 暗属性 · 机械族 · 5 星 · 攻 1500 / 守 1700 · 通常怪兽 · 密码 44865098 -/
def cyberSoldier : Card :=
  { name := "机械士兵", kind := .monster { level := 5, atk := 1500, dfn := 1700 } }

/-- 魔界的机械兵（Cyber Soldier of Darkworld）· 暗属性 · 机械族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 75559356 -/
def cyberSoldierOfDarkworld : Card :=
  { name := "魔界的机械兵", kind := .monster { level := 4, atk := 1400, dfn := 1200 } }

/-- 电子科技翼龙（Cyber-Tech Alligator）· 风属性 · 机械族 · 5 星 · 攻 2500 / 守 1600 · 通常怪兽 · 密码 48766543 -/
def cyberTechAlligator : Card :=
  { name := "电子科技翼龙", kind := .monster { level := 5, atk := 2500, dfn := 1600 } }

/-- 单车机人（Cycroid）· 地属性 · 机械族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 45945685 -/
def cycroid : Card :=
  { name := "单车机人", kind := .monster { level := 3, atk := 800, dfn := 1000 } }

/-- 龙人（D. Human）· 地属性 · 战士族 · 4 星 · 攻 1300 / 守 1100 · 通常怪兽 · 密码 81057959 -/
def dHuman : Card :=
  { name := "龙人", kind := .monster { level := 4, atk := 1300, dfn := 1100 } }

/-- 异次元的驯兽师（D.D. Trainer）· 暗属性 · 恶魔族 · 1 星 · 攻 100 / 守 2000 · 通常怪兽 · 密码 86498013 -/
def dDTrainer : Card :=
  { name := "异次元的驯兽师", kind := .monster { level := 1, atk := 100, dfn := 2000 } }

/-- 舞蹈精灵（Dancing Elf）· 风属性 · 天使族 · 1 星 · 攻 300 / 守 200 · 通常怪兽 · 密码 59983499 -/
def dancingElf : Card :=
  { name := "舞蹈精灵", kind := .monster { level := 1, atk := 300, dfn := 200 } }

/-- 暗之暗杀者（Dark Assailant）· 暗属性 · 不死族 · 4 星 · 攻 1200 / 守 1200 · 通常怪兽 · 密码 41949033 -/
def darkAssailant : Card :=
  { name := "暗之暗杀者", kind := .monster { level := 4, atk := 1200, dfn := 1200 } }

/-- 暗黑蝙蝠（Dark Bat）· 风属性 · 鸟兽族 · 3 星 · 攻 1000 / 守 1000 · 通常怪兽 · 密码 67049542 -/
def darkBat : Card :=
  { name := "暗黑蝙蝠", kind := .monster { level := 3, atk := 1000, dfn := 1000 } }

/-- 暗魔界的战士 暗黑之剑（Dark Blade）· 暗属性 · 战士族 · 4 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 11321183 -/
def darkBlade : Card :=
  { name := "暗魔界的战士 暗黑之剑", kind := .monster { level := 4, atk := 1800, dfn := 1500 } }

/-- 暗黑奇美拉（Dark Chimera）· 暗属性 · 恶魔族 · 5 星 · 攻 1610 / 守 1460 · 通常怪兽 · 密码 32344688 -/
def darkChimera : Card :=
  { name := "暗黑奇美拉", kind := .monster { level := 5, atk := 1610, dfn := 1460 } }

/-- 暗黑灰羚（Dark Gray）· 地属性 · 兽族 · 3 星 · 攻 800 / 守 900 · 通常怪兽 · 密码 9159938 -/
def darkGray : Card :=
  { name := "暗黑灰羚", kind := .monster { level := 3, atk := 800, dfn := 900 } }

/-- 深渊的冥王（Dark King of the Abyss）· 暗属性 · 恶魔族 · 3 星 · 攻 1200 / 守 800 · 通常怪兽 · 密码 53375573 -/
def darkKingOfTheAbyss : Card :=
  { name := "深渊的冥王", kind := .monster { level := 3, atk := 1200, dfn := 800 } }

/-- 黑魔术师（Dark Magician）· 暗属性 · 魔法师族 · 7 星 · 攻 2500 / 守 2100 · 通常怪兽 · 密码 36996508 / 46986414 -/
def darkMagician : Card :=
  { name := "黑魔术师", kind := .monster { level := 7, atk := 2500, dfn := 2100 } }

/-- 暗黑植物（Dark Plant）· 暗属性 · 植物族 · 1 星 · 攻 300 / 守 400 · 通常怪兽 · 密码 13193642 -/
def darkPlant : Card :=
  { name := "暗黑植物", kind := .monster { level := 1, atk := 300, dfn := 400 } }

/-- 暗黑囚犯（Dark Prisoner）· 暗属性 · 恶魔族 · 3 星 · 攻 600 / 守 1000 · 通常怪兽 · 密码 89558090 -/
def darkPrisoner : Card :=
  { name := "暗黑囚犯", kind := .monster { level := 3, atk := 600, dfn := 1000 } }

/-- 暗黑兔（Dark Rabbit）· 暗属性 · 兽族 · 4 星 · 攻 1100 / 守 1500 · 通常怪兽 · 密码 99261403 -/
def darkRabbit : Card :=
  { name := "暗黑兔", kind := .monster { level := 4, atk := 1100, dfn := 1500 } }

/-- 暗影（Dark Shade）· 风属性 · 恶魔族 · 3 星 · 攻 1000 / 守 1000 · 通常怪兽 · 密码 40196604 -/
def darkShade : Card :=
  { name := "暗影", kind := .monster { level := 3, atk := 1000, dfn := 1000 } }

/-- 暗黑魔神 梦魇（Dark Titan of Terror）· 暗属性 · 恶魔族 · 4 星 · 攻 1300 / 守 1100 · 通常怪兽 · 密码 89494469 -/
def darkTitanOfTerror : Card :=
  { name := "暗黑魔神 梦魇", kind := .monster { level := 4, atk := 1300, dfn := 1100 } }

/-- 女武神（Dark Witch）· 光属性 · 天使族 · 5 星 · 攻 1800 / 守 1700 · 通常怪兽 · 密码 35565537 -/
def darkWitch : Card :=
  { name := "女武神", kind := .monster { level := 5, atk := 1800, dfn := 1700 } }

/-- 燃烧士兵（Darkfire Soldier #1）· 炎属性 · 炎族 · 4 星 · 攻 1700 / 守 1150 · 通常怪兽 · 密码 5388481 -/
def darkfireSoldier1 : Card :=
  { name := "燃烧士兵", kind := .monster { level := 4, atk := 1700, dfn := 1150 } }

/-- 炎之剑豪（Darkfire Soldier #2）· 炎属性 · 炎族 · 4 星 · 攻 1700 / 守 1100 · 通常怪兽 · 密码 78861134 -/
def darkfireSoldier2 : Card :=
  { name := "炎之剑豪", kind := .monster { level := 4, atk := 1700, dfn := 1100 } }

/-- 魔界之棘（Darkworld Thorns）· 地属性 · 植物族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 43500484 -/
def darkworldThorns : Card :=
  { name := "魔界之棘", kind := .monster { level := 3, atk := 1200, dfn := 900 } }

/-- 破坏的石人（Destroyer Golem）· 地属性 · 岩石族 · 4 星 · 攻 1500 / 守 1000 · 通常怪兽 · 密码 73481154 -/
def destroyerGolem : Card :=
  { name := "破坏的石人", kind := .monster { level := 4, atk := 1500, dfn := 1000 } }

/-- 大炮达磨（Dharma Cannon）· 暗属性 · 机械族 · 2 星 · 攻 900 / 守 500 · 通常怪兽 · 密码 96967123 -/
def dharmaCannon : Card :=
  { name := "大炮达磨", kind := .monster { level := 2, atk := 900, dfn := 500 } }

/-- 骰子犰狳（Dice Armadillo）· 地属性 · 机械族 · 5 星 · 攻 1650 / 守 1800 · 通常怪兽 · 密码 69893315 -/
def diceArmadillo : Card :=
  { name := "骰子犰狳", kind := .monster { level := 5, atk := 1650, dfn := 1800 } }

/-- 鸟嘴兽（Dig Beak）· 地属性 · 兽族 · 2 星 · 攻 500 / 守 800 · 通常怪兽 · 密码 29948642 -/
def digBeak : Card :=
  { name := "鸟嘴兽", kind := .monster { level := 2, atk := 500, dfn := 800 } }

/-- 数字机灵（Digitron）· 地属性 · 电子界族 · 2 星 · 攻 1500 / 守 0 · 通常怪兽 · 密码 32295838 -/
def digitron : Card :=
  { name := "数字机灵", kind := .monster { level := 2, atk := 1500, dfn := 0 } }

/-- 皮蒂（Dipity）· 光属性 · 恶魔族 · 4 星 · 攻 0 / 守 0 · 通常怪兽 · 密码 46533533 -/
def dipity : Card :=
  { name := "皮蒂", kind := .monster { level := 4, atk := 0, dfn := 0 } }

/-- 圆盘魔术师（Disk Magician）· 暗属性 · 机械族 · 4 星 · 攻 1350 / 守 1000 · 通常怪兽 · 密码 76446915 -/
def diskMagician : Card :=
  { name := "圆盘魔术师", kind := .monster { level := 4, atk := 1350, dfn := 1000 } }

/-- 岩浆人（Dissolverock）· 地属性 · 岩石族 · 3 星 · 攻 900 / 守 1000 · 通常怪兽 · 密码 40826495 -/
def dissolverock : Card :=
  { name := "岩浆人", kind := .monster { level := 3, atk := 900, dfn := 1000 } }

/-- 神龙 末日龙（Divine Dragon Ragnarok）· 光属性 · 龙族 · 4 星 · 攻 1500 / 守 1000 · 通常怪兽 · 密码 62113340 -/
def divineDragonRagnarok : Card :=
  { name := "神龙 末日龙", kind := .monster { level := 4, atk := 1500, dfn := 1000 } }

/-- 风之番人 精（Djinn the Watcher of the Wind）· 风属性 · 魔法师族 · 3 星 · 攻 700 / 守 900 · 通常怪兽 · 密码 97843505 -/
def djinnTheWatcherOfTheWind : Card :=
  { name := "风之番人 精", kind := .monster { level := 3, atk := 700, dfn := 900 } }

/-- 死神骷髅（Dokuroizo the Grim Reaper）· 暗属性 · 不死族 · 3 星 · 攻 900 / 守 1200 · 通常怪兽 · 密码 25882881 -/
def dokuroizoTheGrimReaper : Card :=
  { name := "死神骷髅", kind := .monster { level := 3, atk := 900, dfn := 1200 } }

/-- 死神回力镖（Dokuroyaiba）· 炎属性 · 恶魔族 · 3 星 · 攻 1000 / 守 400 · 通常怪兽 · 密码 30325729 -/
def dokuroyaiba : Card :=
  { name := "死神回力镖", kind := .monster { level := 3, atk := 1000, dfn := 400 } }

/-- 人偶怪兽 熊仔（Doll Monster Bear-Bear）· 风属性 · 兽族 · 4 星 · 攻 0 / 守 0 · 通常怪兽 · 密码 18106132 -/
def dollMonsterBearBear : Card :=
  { name := "人偶怪兽 熊仔", kind := .monster { level := 4, atk := 0, dfn := 0 } }

/-- 人偶怪兽 小姑娘（Doll Monster Miss Mädchen）· 光属性 · 天使族 · 4 星 · 攻 0 / 守 0 · 通常怪兽 · 密码 72717433 -/
def dollMonsterMissMadchen : Card :=
  { name := "人偶怪兽 小姑娘", kind := .monster { level := 4, atk := 0, dfn := 0 } }

/-- 死之沉默天使 多玛（Doma The Angel of Silence）· 暗属性 · 天使族 · 5 星 · 攻 1600 / 守 1400 · 通常怪兽 · 密码 16972957 -/
def domaTheAngelOfSilence : Card :=
  { name := "死之沉默天使 多玛", kind := .monster { level := 5, atk := 1600, dfn := 1400 } }

/-- 树精（Doriado）· 地属性 · 魔法师族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 84916669 -/
def doriado : Card :=
  { name := "树精", kind := .monster { level := 4, atk := 1200, dfn := 1400 } }

/-- 多隆（Doron）· 地属性 · 战士族 · 2 星 · 攻 900 / 守 500 · 通常怪兽 · 密码 756652 -/
def doron : Card :=
  { name := "多隆", kind := .monster { level := 2, atk := 900, dfn := 500 } }

/-- 泥浆兽（Dorover）· 水属性 · 水族 · 3 星 · 攻 900 / 守 800 · 通常怪兽 · 密码 24194033 -/
def dorover : Card :=
  { name := "泥浆兽", kind := .monster { level := 3, atk := 900, dfn := 800 } }

/-- 龙核的咒灵者（Dragon Core Hexer）· 暗属性 · 龙族 · 8 星 · 攻 2300 / 守 3000 · 调整 · 通常怪兽 · 密码 38955728 -/
def dragonCoreHexer : Card :=
  { name := "龙核的咒灵者", kind := .monster { level := 8, atk := 2300, dfn := 3000 } }

/-- 龙魂之石像（Dragon Statue）· 地属性 · 战士族 · 3 星 · 攻 1100 / 守 900 · 通常怪兽 · 密码 9197735 -/
def dragonStatue : Card :=
  { name := "龙魂之石像", kind := .monster { level := 3, atk := 1100, dfn := 900 } }

/-- 龙僵尸（Dragon Zombie）· 暗属性 · 不死族 · 3 星 · 攻 1600 / 守 0 · 通常怪兽 · 密码 66672569 -/
def dragonZombie : Card :=
  { name := "龙僵尸", kind := .monster { level := 3, atk := 1600, dfn := 0 } }

/-- 魔龙阁-邪灵恶龙（Draluvice the Diabolic Dragon Fortress）· 暗属性 · 龙族 · 7 星 · 攻 2300 / 守 2500 · 调整 · 通常怪兽 · 密码 11212437 -/
def draluviceTheDiabolicDragonFortress : Card :=
  { name := "魔龙阁-邪灵恶龙", kind := .monster { level := 7, atk := 2300, dfn := 2500 } }

/-- 大嘴鸟（Droll Bird）· 风属性 · 鸟兽族 · 2 星 · 攻 600 / 守 500 · 通常怪兽 · 密码 97973387 -/
def drollBird : Card :=
  { name := "大嘴鸟", kind := .monster { level := 2, atk := 600, dfn := 500 } }

/-- 鲜血吮吸者（Drooling Lizard）· 地属性 · 爬虫类族 · 3 星 · 攻 900 / 守 800 · 通常怪兽 · 密码 16353197 -/
def droolingLizard : Card :=
  { name := "鲜血吮吸者", kind := .monster { level := 3, atk := 900, dfn := 800 } }

/-- 神力女武神（Dunames Dark Witch）· 光属性 · 天使族 · 4 星 · 攻 1800 / 守 1050 · 通常怪兽 · 密码 12493482 -/
def dunamesDarkWitch : Card :=
  { name := "神力女武神", kind := .monster { level := 4, atk := 1800, dfn := 1050 } }

/-- 迷宫的蠕虫（Dungeon Worm）· 地属性 · 昆虫族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 51228280 -/
def dungeonWorm : Card :=
  { name := "迷宫的蠕虫", kind := .monster { level := 5, atk := 1800, dfn := 1500 } }

/-- 束缚于土地的亡灵（Earthbound Spirit）· 地属性 · 恶魔族 · 4 星 · 攻 500 / 守 2000 · 通常怪兽 · 密码 67105242 -/
def earthboundSpirit : Card :=
  { name := "束缚于土地的亡灵", kind := .monster { level := 4, atk := 500, dfn := 2000 } }

/-- 艾尔丁（Eldeen）· 光属性 · 魔法师族 · 3 星 · 攻 950 / 守 1000 · 通常怪兽 · 密码 6367785 -/
def eldeen : Card :=
  { name := "艾尔丁", kind := .monster { level := 3, atk := 950, dfn := 1000 } }

/-- 元素英雄 羽翼侠（Elemental HERO Avian）· 风属性 · 战士族 · 3 星 · 攻 1000 / 守 1000 · 通常怪兽 · 密码 21844576 -/
def elementalHEROAvian : Card :=
  { name := "元素英雄 羽翼侠", kind := .monster { level := 3, atk := 1000, dfn := 1000 } }

/-- 元素英雄 爆热女郎（Elemental HERO Burstinatrix）· 炎属性 · 战士族 · 3 星 · 攻 1200 / 守 800 · 通常怪兽 · 密码 58932615 -/
def elementalHEROBurstinatrix : Card :=
  { name := "元素英雄 爆热女郎", kind := .monster { level := 3, atk := 1200, dfn := 800 } }

/-- 元素英雄 黏土侠（Elemental HERO Clayman）· 地属性 · 战士族 · 4 星 · 攻 800 / 守 2000 · 通常怪兽 · 密码 84327329 -/
def elementalHEROClayman : Card :=
  { name := "元素英雄 黏土侠", kind := .monster { level := 4, atk := 800, dfn := 2000 } }

/-- 元素英雄 新宇侠（Elemental HERO Neos）· 光属性 · 战士族 · 7 星 · 攻 2500 / 守 2000 · 通常怪兽 · 密码 89943723 -/
def elementalHERONeos : Card :=
  { name := "元素英雄 新宇侠", kind := .monster { level := 7, atk := 2500, dfn := 2000 } }

/-- 元素英雄 电光侠（Elemental HERO Sparkman）· 光属性 · 战士族 · 4 星 · 攻 1600 / 守 1400 · 通常怪兽 · 密码 20721928 -/
def elementalHEROSparkman : Card :=
  { name := "元素英雄 电光侠", kind := .monster { level := 4, atk := 1600, dfn := 1400 } }

/-- 未熟的恶魔（Embryonic Beast）· 暗属性 · 恶魔族 · 2 星 · 攻 500 / 守 750 · 通常怪兽 · 密码 64154377 -/
def embryonicBeast : Card :=
  { name := "未熟的恶魔", kind := .monster { level := 2, atk := 500, dfn := 750 } }

/-- 水陆的帝王（Emperor of the Land and Sea）· 水属性 · 爬虫类族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 11250655 -/
def emperorOfTheLandAndSea : Card :=
  { name := "水陆的帝王", kind := .monster { level := 5, atk := 1800, dfn := 1500 } }

/-- 女帝螳螂（Empress Mantis）· 风属性 · 昆虫族 · 6 星 · 攻 2200 / 守 1400 · 通常怪兽 · 密码 58818411 -/
def empressMantis : Card :=
  { name := "女帝螳螂", kind := .monster { level := 6, atk := 2200, dfn := 1400 } }

/-- 恍惚的人鱼（Enchanting Mermaid）· 水属性 · 鱼族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 75376965 -/
def enchantingMermaid : Card :=
  { name := "恍惚的人鱼", kind := .monster { level := 3, atk := 1200, dfn := 900 } }

/-- 入魔鬼·血石（Evilswarm Heliotrope）· 暗属性 · 岩石族 · 4 星 · 攻 1950 / 守 650 · 通常怪兽 · 密码 77542832 -/
def evilswarmHeliotrope : Card :=
  { name := "入魔鬼·血石", kind := .monster { level := 4, atk := 1950, dfn := 650 } }

/-- 复印者（Eyearmor）· 地属性 · 战士族 · 2 星 · 攻 600 / 守 500 · 通常怪兽 · 密码 64511793 -/
def eyearmor : Card :=
  { name := "复印者", kind := .monster { level := 2, atk := 600, dfn := 500 } }

/-- 妖精龙（Fairy Dragon）· 风属性 · 龙族 · 4 星 · 攻 1100 / 守 1200 · 通常怪兽 · 密码 20315854 -/
def fairyDragon : Card :=
  { name := "妖精龙", kind := .monster { level := 4, atk := 1100, dfn := 1200 } }

/-- 泉之妖精（Fairy of the Fountain）· 水属性 · 水族 · 4 星 · 攻 1600 / 守 1100 · 通常怪兽 · 密码 81563416 -/
def fairyOfTheFountain : Card :=
  { name := "泉之妖精", kind := .monster { level := 4, atk := 1600, dfn := 1100 } }

/-- 妖精的赠礼（Fairy's Gift）· 光属性 · 魔法师族 · 4 星 · 攻 1400 / 守 1000 · 通常怪兽 · 密码 68401546 -/
def fairysGift : Card :=
  { name := "妖精的赠礼", kind := .monster { level := 4, atk := 1400, dfn := 1000 } }

/-- 天使魔女（Fairywitch）· 暗属性 · 魔法师族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 37160778 -/
def fairywitch : Card :=
  { name := "天使魔女", kind := .monster { level := 3, atk := 800, dfn := 1000 } }

/-- 圣鸟（Faith Bird）· 风属性 · 鸟兽族 · 4 星 · 攻 1500 / 守 1100 · 通常怪兽 · 密码 75582395 -/
def faithBird : Card :=
  { name := "圣鸟", kind := .monster { level := 4, atk := 1500, dfn := 1100 } }

/-- 小精怪（Feral Imp）· 暗属性 · 恶魔族 · 4 星 · 攻 1300 / 守 1400 · 通常怪兽 · 密码 41392891 -/
def feralImp : Card :=
  { name := "小精怪", kind := .monster { level := 4, atk := 1300, dfn := 1400 } }

/-- 恶魔乌贼（Fiend Kraken）· 水属性 · 水族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 77456781 -/
def fiendKraken : Card :=
  { name := "恶魔乌贼", kind := .monster { level := 4, atk := 1200, dfn := 1400 } }

/-- 吸收绝对鸟（Fiend Reflection #1）· 风属性 · 鸟兽族 · 4 星 · 攻 1300 / 守 1400 · 通常怪兽 · 密码 68870276 -/
def fiendReflection1 : Card :=
  { name := "吸收绝对鸟", kind := .monster { level := 4, atk := 1300, dfn := 1400 } }

/-- 镜子幻象鸟（Fiend Reflection #2）· 光属性 · 鸟兽族 · 4 星 · 攻 1100 / 守 1400 · 通常怪兽 · 密码 2863439 -/
def fiendReflection2 : Card :=
  { name := "镜子幻象鸟", kind := .monster { level := 4, atk := 1100, dfn := 1400 } }

/-- 恶魔蝎（Fiend Scorpion）· 地属性 · 昆虫族 · 2 星 · 攻 900 / 守 200 · 通常怪兽 · 密码 26566878 -/
def fiendScorpion : Card :=
  { name := "恶魔蝎", kind := .monster { level := 2, atk := 900, dfn := 200 } }

/-- 被诅咒的魔剑（Fiend Sword）· 暗属性 · 战士族 · 4 星 · 攻 1400 / 守 800 · 通常怪兽 · 密码 22855882 -/
def fiendSword : Card :=
  { name := "被诅咒的魔剑", kind := .monster { level := 4, atk := 1400, dfn := 800 } }

/-- 死者之腕（Fiend's Hand）· 暗属性 · 不死族 · 2 星 · 攻 600 / 守 600 · 通常怪兽 · 密码 52800428 -/
def fiendsHand : Card :=
  { name := "死者之腕", kind := .monster { level := 2, atk := 600, dfn := 600 } }

/-- 火眼（Fire Eye）· 炎属性 · 炎族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 88435542 -/
def fireEye : Card :=
  { name := "火眼", kind := .monster { level := 2, atk := 800, dfn := 600 } }

/-- 火焰乌贼（Fire Kraken）· 炎属性 · 水族 · 4 星 · 攻 1600 / 守 1500 · 通常怪兽 · 密码 46534755 -/
def fireKraken : Card :=
  { name := "火焰乌贼", kind := .monster { level := 4, atk := 1600, dfn := 1500 } }

/-- 火焰恶魔（Fire Reaper）· 暗属性 · 不死族 · 2 星 · 攻 700 / 守 500 · 通常怪兽 · 密码 53581214 -/
def fireReaper : Card :=
  { name := "火焰恶魔", kind := .monster { level := 2, atk := 700, dfn := 500 } }

/-- 火炎草（Firegrass）· 地属性 · 植物族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 53293545 -/
def firegrass : Card :=
  { name := "火炎草", kind := .monster { level := 2, atk := 700, dfn := 600 } }

/-- 火翼飞马（Firewing Pegasus）· 炎属性 · 兽族 · 6 星 · 攻 2250 / 守 1800 · 通常怪兽 · 密码 27054370 -/
def firewingPegasus : Card :=
  { name := "火翼飞马", kind := .monster { level := 6, atk := 2250, dfn := 1800 } }

/-- 炎之魔神（Fireyarou）· 炎属性 · 炎族 · 4 星 · 攻 1300 / 守 1000 · 通常怪兽 · 密码 71407486 -/
def fireyarou : Card :=
  { name := "炎之魔神", kind := .monster { level := 4, atk := 1300, dfn := 1000 } }

/-- 火焰地狱犬（Flame Cerebrus）· 炎属性 · 炎族 · 6 星 · 攻 2100 / 守 1800 · 通常怪兽 · 密码 60862676 -/
def flameCerebrus : Card :=
  { name := "火焰地狱犬", kind := .monster { level := 6, atk := 2100, dfn := 1800 } }

/-- 火焰杀手（Flame Champion）· 炎属性 · 炎族 · 5 星 · 攻 1900 / 守 1300 · 通常怪兽 · 密码 42599677 -/
def flameChampion : Card :=
  { name := "火焰杀手", kind := .monster { level := 5, atk := 1900, dfn := 1300 } }

/-- 火焰舞者（Flame Dancer）· 炎属性 · 炎族 · 2 星 · 攻 550 / 守 450 · 通常怪兽 · 密码 12883044 -/
def flameDancer : Card :=
  { name := "火焰舞者", kind := .monster { level := 2, atk := 550, dfn := 450 } }

/-- 火焰操纵者（Flame Manipulator）· 炎属性 · 魔法师族 · 3 星 · 攻 900 / 守 1000 · 通常怪兽 · 密码 34460851 -/
def flameManipulator : Card :=
  { name := "火焰操纵者", kind := .monster { level := 3, atk := 900, dfn := 1000 } }

/-- 火焰毒蛇（Flame Viper）· 地属性 · 炎族 · 2 星 · 攻 400 / 守 450 · 通常怪兽 · 密码 2830619 -/
def flameViper : Card :=
  { name := "火焰毒蛇", kind := .monster { level := 2, atk := 400, dfn := 450 } }

/-- 炎狱护卫龙（Flamvell Guard）· 炎属性 · 龙族 · 1 星 · 攻 100 / 守 2000 · 调整 · 通常怪兽 · 密码 21615956 -/
def flamvellGuard : Card :=
  { name := "炎狱护卫龙", kind := .monster { level := 1, atk := 100, dfn := 2000 } }

/-- 飞鱼（Flying Fish）· 风属性 · 鱼族 · 4 星 · 攻 800 / 守 500 · 通常怪兽 · 密码 31987274 -/
def flyingFish : Card :=
  { name := "飞鱼", kind := .monster { level := 4, atk := 800, dfn := 500 } }

/-- 飞螳螂（Flying Kamakiri #2）· 风属性 · 昆虫族 · 4 星 · 攻 1500 / 守 800 · 通常怪兽 · 密码 3134241 -/
def flyingKamakiri2 : Card :=
  { name := "飞螳螂", kind := .monster { level := 4, atk := 1500, dfn := 800 } }

/-- 飞企鹅（Flying Penguin）· 水属性 · 水族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 5628232 -/
def flyingPenguin : Card :=
  { name := "飞企鹅", kind := .monster { level := 4, atk := 1200, dfn := 1000 } }

/-- 杀人熊猫（Frenzied Panda）· 地属性 · 兽族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 98818516 -/
def frenziedPanda : Card :=
  { name := "杀人熊猫", kind := .monster { level := 4, atk := 1200, dfn := 1000 } }

/-- 冰霜腕龙（Frostosaurus）· 水属性 · 恐龙族 · 6 星 · 攻 2600 / 守 1700 · 通常怪兽 · 密码 6631034 -/
def frostosaurus : Card :=
  { name := "冰霜腕龙", kind := .monster { level := 6, atk := 2600, dfn := 1700 } }

/-- 魔界植物（Fungi of the Musk）· 暗属性 · 恶魔族 · 1 星 · 攻 400 / 守 300 · 通常怪兽 · 密码 53830602 -/
def fungiOfTheMusk : Card :=
  { name := "魔界植物", kind := .monster { level := 1, atk := 400, dfn := 300 } }

/-- 齿轮战士（Gadget Soldier）· 炎属性 · 机械族 · 6 星 · 攻 1800 / 守 2000 · 通常怪兽 · 密码 86281779 -/
def gadgetSoldier : Card :=
  { name := "齿轮战士", kind := .monster { level := 6, atk := 1800, dfn := 2000 } }

/-- 魔蜥义豪（Gagagigo）· 水属性 · 爬虫类族 · 4 星 · 攻 1850 / 守 1000 · 通常怪兽 · 密码 49003308 -/
def gagagigo : Card :=
  { name := "魔蜥义豪", kind := .monster { level := 4, atk := 1850, dfn := 1000 } }

/-- 暗黑骑士 盖亚（Gaia The Fierce Knight）· 地属性 · 战士族 · 7 星 · 攻 2300 / 守 2100 · 通常怪兽 · 密码 6368038 -/
def gaiaTheFierceKnight : Card :=
  { name := "暗黑骑士 盖亚", kind := .monster { level := 7, atk := 2300, dfn := 2100 } }

/-- 银河海蛇（Galaxy Serpent）· 光属性 · 龙族 · 2 星 · 攻 1000 / 守 0 · 调整 · 通常怪兽 · 密码 11066358 -/
def galaxySerpent : Card :=
  { name := "银河海蛇", kind := .monster { level := 2, atk := 1000, dfn := 0 } }

/-- 磁石战士γ（Gamma The Magnet Warrior）· 地属性 · 岩石族 · 4 星 · 攻 1500 / 守 1800 · 通常怪兽 · 密码 11549357 -/
def gammaTheMagnetWarrior : Card :=
  { name := "磁石战士γ", kind := .monster { level := 4, atk := 1500, dfn := 1800 } }

/-- 蟹蛛（Ganigumo）· 地属性 · 昆虫族 · 2 星 · 攻 600 / 守 800 · 通常怪兽 · 密码 34536276 -/
def ganigumo : Card :=
  { name := "蟹蛛", kind := .monster { level := 2, atk := 600, dfn := 800 } }

/-- 甘尼许巨象（Garnecia Elefantis）· 地属性 · 兽战士族 · 7 星 · 攻 2400 / 守 2000 · 通常怪兽 · 密码 49888191 -/
def garneciaElefantis : Card :=
  { name := "甘尼许巨象", kind := .monster { level := 7, atk := 2400, dfn := 2000 } }

/-- 加鲁撒斯（Garoozis）· 炎属性 · 兽战士族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 14977074 -/
def garoozis : Card :=
  { name := "加鲁撒斯", kind := .monster { level := 5, atk := 1800, dfn := 1500 } }

/-- 加尔瓦斯（Garvas）· 地属性 · 兽族 · 6 星 · 攻 2000 / 守 1700 · 通常怪兽 · 密码 69780745 -/
def garvas : Card :=
  { name := "加尔瓦斯", kind := .monster { level := 6, atk := 2000, dfn := 1700 } }

/-- 地狱之门（Gate Deeg）· 暗属性 · 兽族 · 3 星 · 攻 700 / 守 800 · 通常怪兽 · 密码 49258578 -/
def gateDeeg : Card :=
  { name := "地狱之门", kind := .monster { level := 3, atk := 700, dfn := 800 } }

/-- 看门人（Gatekeeper）· 暗属性 · 机械族 · 5 星 · 攻 1500 / 守 1800 · 通常怪兽 · 密码 19737320 -/
def gatekeeper : Card :=
  { name := "看门人", kind := .monster { level := 5, atk := 1500, dfn := 1800 } }

/-- 幻兽王 加泽尔（Gazelle the King of Mythical Beasts）· 地属性 · 兽族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 5818798 -/
def gazelleTheKingOfMythicalBeasts : Card :=
  { name := "幻兽王 加泽尔", kind := .monster { level := 4, atk := 1500, dfn := 1200 } }

/-- 宝石骑士·白晶（Gem-Knight Crystal）· 地属性 · 岩石族 · 7 星 · 攻 2450 / 守 1950 · 通常怪兽 · 密码 76908448 -/
def gemKnightCrystal : Card :=
  { name := "宝石骑士·白晶", kind := .monster { level := 7, atk := 2450, dfn := 1950 } }

/-- 宝石骑士·红榴（Gem-Knight Garnet）· 地属性 · 炎族 · 4 星 · 攻 1900 / 守 0 · 通常怪兽 · 密码 91731841 -/
def gemKnightGarnet : Card :=
  { name := "宝石骑士·红榴", kind := .monster { level := 4, atk := 1900, dfn := 0 } }

/-- 宝石骑士·小琉（Gem-Knight Lapis）· 地属性 · 岩石族 · 3 星 · 攻 1200 / 守 100 · 通常怪兽 · 密码 99645428 -/
def gemKnightLapis : Card :=
  { name := "宝石骑士·小琉", kind := .monster { level := 3, atk := 1200, dfn := 100 } }

/-- 宝石骑士·青玉（Gem-Knight Sapphire）· 地属性 · 水族 · 4 星 · 攻 0 / 守 2100 · 通常怪兽 · 密码 27126980 -/
def gemKnightSapphire : Card :=
  { name := "宝石骑士·青玉", kind := .monster { level := 4, atk := 0, dfn := 2100 } }

/-- 宝石骑士·黄碧（Gem-Knight Tourmaline）· 地属性 · 雷族 · 4 星 · 攻 1600 / 守 1800 · 通常怪兽 · 密码 54620698 -/
def gemKnightTourmaline : Card :=
  { name := "宝石骑士·黄碧", kind := .monster { level := 4, atk := 1600, dfn := 1800 } }

/-- 双生精灵（Gemini Elf）· 地属性 · 魔法师族 · 4 星 · 攻 1900 / 守 900 · 通常怪兽 · 密码 69140098 -/
def geminiElf : Card :=
  { name := "双生精灵", kind := .monster { level := 4, atk := 1900, dfn := 900 } }

/-- 基因狼人（Gene-Warped Warwolf）· 地属性 · 兽战士族 · 4 星 · 攻 2000 / 守 100 · 通常怪兽 · 密码 69247929 -/
def geneWarpedWarwolf : Card :=
  { name := "基因狼人", kind := .monster { level := 4, atk := 2000, dfn := 100 } }

/-- 次世代控制员（Genex Controller）· 暗属性 · 机械族 · 3 星 · 攻 1400 / 守 1200 · 调整 · 通常怪兽 · 密码 68505803 -/
def genexController : Card :=
  { name := "次世代控制员", kind := .monster { level := 3, atk := 1400, dfn := 1200 } }

/-- 戏法师（Genin）· 光属性 · 魔法师族 · 3 星 · 攻 600 / 守 900 · 通常怪兽 · 密码 49370026 -/
def genin : Card :=
  { name := "戏法师", kind := .monster { level := 3, atk := 600, dfn := 900 } }

/-- 贪食的食尸鬼（Ghoul with an Appetite）· 暗属性 · 不死族 · 4 星 · 攻 1600 / 守 1200 · 通常怪兽 · 密码 95265975 -/
def ghoulWithAnAppetite : Card :=
  { name := "贪食的食尸鬼", kind := .monster { level := 4, atk := 1600, dfn := 1200 } }

/-- 吸血跳蚤（Giant Flea）· 地属性 · 昆虫族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 41762634 -/
def giantFlea : Card :=
  { name := "吸血跳蚤", kind := .monster { level := 4, atk := 1500, dfn := 1200 } }

/-- 机械巨兵（Giant Mech-Soldier）· 地属性 · 机械族 · 6 星 · 攻 1750 / 守 1900 · 通常怪兽 · 密码 72299832 -/
def giantMechSoldier : Card :=
  { name := "机械巨兵", kind := .monster { level := 6, atk := 1750, dfn := 1900 } }

/-- 海鳞蛇（Giant Red Seasnake）· 水属性 · 水族 · 4 星 · 攻 1800 / 守 800 · 通常怪兽 · 密码 58831685 -/
def giantRedSeasnake : Card :=
  { name := "海鳞蛇", kind := .monster { level := 4, atk := 1800, dfn := 800 } }

/-- 冻土带的大蝎（Giant Scorpion of the Tundra）· 地属性 · 昆虫族 · 3 星 · 攻 1100 / 守 1000 · 通常怪兽 · 密码 41403766 -/
def giantScorpionOfTheTundra : Card :=
  { name := "冻土带的大蝎", kind := .monster { level := 3, atk := 1100, dfn := 1000 } }

/-- 岩石巨兵（Giant Soldier of Stone）· 地属性 · 岩石族 · 3 星 · 攻 1300 / 守 2000 · 通常怪兽 · 密码 13039848 -/
def giantSoldierOfStone : Card :=
  { name := "岩石巨兵", kind := .monster { level := 3, atk := 1300, dfn := 2000 } }

/-- 食火的大龟（Giant Turtle Who Feeds on Flames）· 水属性 · 水族 · 5 星 · 攻 1400 / 守 1800 · 通常怪兽 · 密码 96981563 -/
def giantTurtleWhoFeedsOnFlames : Card :=
  { name := "食火的大龟", kind := .monster { level := 5, atk := 1400, dfn := 1800 } }

/-- 歧蜥·魔蜥义豪（Giga Gagagigo）· 水属性 · 爬虫类族 · 5 星 · 攻 2450 / 守 1500 · 通常怪兽 · 密码 43793530 -/
def gigaGagagigo : Card :=
  { name := "歧蜥·魔蜥义豪", kind := .monster { level := 5, atk := 2450, dfn := 1500 } }

/-- 高科技狼（Giga-Tech Wolf）· 炎属性 · 机械族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 8471389 -/
def gigaTechWolf : Card :=
  { name := "高科技狼", kind := .monster { level := 4, atk := 1200, dfn := 1400 } }

/-- 铁球巨人（Giganto）· 暗属性 · 机械族 · 5 星 · 攻 1700 / 守 1800 · 通常怪兽 · 密码 33621868 -/
def giganto : Card :=
  { name := "铁球巨人", kind := .monster { level := 5, atk := 1700, dfn := 1800 } }

/-- 义豪灵蜥（Gigobyte）· 水属性 · 爬虫类族 · 1 星 · 攻 350 / 守 300 · 通常怪兽 · 密码 53776525 -/
def gigobyte : Card :=
  { name := "义豪灵蜥", kind := .monster { level := 1, atk := 350, dfn := 300 } }

/-- 屠杀巨灵（Gil Garth）· 暗属性 · 恶魔族 · 4 星 · 攻 1800 / 守 1200 · 通常怪兽 · 密码 38445524 -/
def gilGarth : Card :=
  { name := "屠杀巨灵", kind := .monster { level := 4, atk := 1800, dfn := 1200 } }

/-- 断头台锹甲（Girochin Kuwagata）· 风属性 · 昆虫族 · 4 星 · 攻 1700 / 守 1000 · 通常怪兽 · 密码 84620194 -/
def girochinKuwagata : Card :=
  { name := "断头台锹甲", kind := .monster { level := 4, atk := 1700, dfn := 1000 } }

/-- 剑斗兽 独眼斗（Gladiator Beast Andal）· 地属性 · 兽战士族 · 4 星 · 攻 1900 / 守 1500 · 通常怪兽 · 密码 90582719 -/
def gladiatorBeastAndal : Card :=
  { name := "剑斗兽 独眼斗", kind := .monster { level := 4, atk := 1900, dfn := 1500 } }

/-- 落空哥布林（Goblin Calligrapher）· 暗属性 · 恶魔族 · 1 星 · 攻 400 / 守 400 · 通常怪兽 · 密码 12057781 -/
def goblinCalligrapher : Card :=
  { name := "落空哥布林", kind := .monster { level := 1, atk := 400, dfn := 400 } }

/-- 巨歧蜥·魔蜥义豪（Gogiga Gagagigo）· 水属性 · 爬虫类族 · 8 星 · 攻 2950 / 守 2800 · 通常怪兽 · 密码 39674352 -/
def gogigaGagagigo : Card :=
  { name := "巨歧蜥·魔蜥义豪", kind := .monster { level := 8, atk := 2950, dfn := 2800 } }

/-- 蟑螂球（Gokibore）· 地属性 · 昆虫族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 15367030 -/
def gokibore : Card :=
  { name := "蟑螂球", kind := .monster { level := 4, atk := 1200, dfn := 1400 } }

/-- 钢铁魔人（Golgoil）· 地属性 · 机械族 · 4 星 · 攻 900 / 守 1600 · 通常怪兽 · 密码 7526150 -/
def golgoil : Card :=
  { name := "钢铁魔人", kind := .monster { level := 4, atk := 900, dfn := 1600 } }

/-- 戈耳工蛋（Gorgon Egg）· 暗属性 · 恶魔族 · 3 星 · 攻 300 / 守 1300 · 通常怪兽 · 密码 11793047 -/
def gorgonEgg : Card :=
  { name := "戈耳工蛋", kind := .monster { level := 3, atk := 300, dfn := 1300 } }

/-- 超时空战斗机 V形蛇（Gradius）· 光属性 · 机械族 · 4 星 · 攻 1200 / 守 800 · 通常怪兽 · 密码 10992251 -/
def gradius : Card :=
  { name := "超时空战斗机 V形蛇", kind := .monster { level := 4, atk := 1200, dfn := 800 } }

/-- 假面咒术师 诅咒之喉（Grand Tiki Elder）· 暗属性 · 恶魔族 · 4 星 · 攻 1500 / 守 800 · 通常怪兽 · 密码 13676474 -/
def grandTikiElder : Card :=
  { name := "假面咒术师 诅咒之喉", kind := .monster { level := 4, atk := 1500, dfn := 800 } }

/-- 捕猎蛇（Grappler）· 水属性 · 爬虫类族 · 4 星 · 攻 1300 / 守 1200 · 通常怪兽 · 密码 2906250 -/
def grappler : Card :=
  { name := "捕猎蛇", kind := .monster { level := 4, atk := 1300, dfn := 1200 } }

/-- 招手的墓场（Graveyard and the Hand of Invitation）· 暗属性 · 不死族 · 3 星 · 攻 700 / 守 900 · 通常怪兽 · 密码 27094595 -/
def graveyardAndTheHandOfInvitation : Card :=
  { name := "招手的墓场", kind := .monster { level := 3, atk := 700, dfn := 900 } }

/-- 大型肉畜（Great Angus）· 炎属性 · 兽族 · 4 星 · 攻 1800 / 守 600 · 通常怪兽 · 密码 11813953 -/
def greatAngus : Card :=
  { name := "大型肉畜", kind := .monster { level := 4, atk := 1800, dfn := 600 } }

/-- 大嘴（Great Bill）· 地属性 · 兽族 · 4 星 · 攻 1250 / 守 1300 · 通常怪兽 · 密码 55691901 -/
def greatBill : Card :=
  { name := "大嘴", kind := .monster { level := 4, atk := 1250, dfn := 1300 } }

/-- 大白鲨（Great White）· 水属性 · 鱼族 · 4 星 · 攻 1600 / 守 800 · 通常怪兽 · 密码 13429800 -/
def greatWhite : Card :=
  { name := "大白鲨", kind := .monster { level := 4, atk := 1600, dfn := 800 } }

/-- 绿树之灵王（Green Phantom King）· 地属性 · 植物族 · 3 星 · 攻 500 / 守 1600 · 通常怪兽 · 密码 22910685 -/
def greenPhantomKing : Card :=
  { name := "绿树之灵王", kind := .monster { level := 3, atk := 500, dfn := 1600 } }

/-- 狮鹫兽卫（Griffore）· 地属性 · 兽族 · 4 星 · 攻 1200 / 守 1500 · 通常怪兽 · 密码 53829412 -/
def griffore : Card :=
  { name := "狮鹫兽卫", kind := .monster { level := 4, atk := 1200, dfn := 1500 } }

/-- 陆战型战斗艇（Ground Attacker Bugroth）· 地属性 · 机械族 · 4 星 · 攻 1500 / 守 1000 · 通常怪兽 · 密码 58314394 -/
def groundAttackerBugroth : Card :=
  { name := "陆战型战斗艇", kind := .monster { level := 4, atk := 1500, dfn := 1000 } }

/-- 杀人污泥（Gruesome Goo）· 水属性 · 水族 · 3 星 · 攻 1300 / 守 700 · 通常怪兽 · 密码 65623423 -/
def gruesomeGoo : Card :=
  { name := "杀人污泥", kind := .monster { level := 3, atk := 1300, dfn := 700 } }

/-- 冥界的番人（Guardian of the Labyrinth）· 地属性 · 战士族 · 4 星 · 攻 1000 / 守 1200 · 通常怪兽 · 密码 89272878 -/
def guardianOfTheLabyrinth : Card :=
  { name := "冥界的番人", kind := .monster { level := 4, atk := 1000, dfn := 1200 } }

/-- 王室前的守护者（Guardian of the Throne Room）· 光属性 · 机械族 · 4 星 · 攻 1650 / 守 1600 · 通常怪兽 · 密码 47879985 -/
def guardianOfTheThroneRoom : Card :=
  { name := "王室前的守护者", kind := .monster { level := 4, atk := 1650, dfn := 1600 } }

/-- 守护龙 朱斯提亚（Guardragon Justicia）· 水属性 · 龙族 · 2 星 · 攻 0 / 守 2100 · 调整 · 通常怪兽 · 密码 11012154 -/
def guardragonJusticia : Card :=
  { name := "守护龙 朱斯提亚", kind := .monster { level := 2, atk := 0, dfn := 2100 } }

/-- 舍利军贯（Gunkan Suship Shari）· 炎属性 · 水族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 24639891 -/
def gunkanSushipShari : Card :=
  { name := "舍利军贯", kind := .monster { level := 4, atk := 2000, dfn := 0 } }

/-- 逆转之女神（Gyakutenno Megami）· 光属性 · 天使族 · 6 星 · 攻 1800 / 守 2000 · 通常怪兽 · 密码 31122090 -/
def gyakutennoMegami : Card :=
  { name := "逆转之女神", kind := .monster { level := 6, atk := 1800, dfn := 2000 } }

/-- 埴轮（Haniwa）· 地属性 · 岩石族 · 2 星 · 攻 500 / 守 500 · 通常怪兽 · 密码 84285623 -/
def haniwa : Card :=
  { name := "埴轮", kind := .monster { level := 2, atk := 500, dfn := 500 } }

/-- 幸福恋人（Happy Lover）· 光属性 · 天使族 · 2 星 · 攻 800 / 守 500 · 通常怪兽 · 密码 99030164 -/
def happyLover : Card :=
  { name := "幸福恋人", kind := .monster { level := 2, atk := 800, dfn := 500 } }

/-- 坚硬铠甲（Hard Armor）· 地属性 · 战士族 · 3 星 · 攻 300 / 守 1200 · 通常怪兽 · 密码 20060230 -/
def hardArmor : Card :=
  { name := "坚硬铠甲", kind := .monster { level := 3, atk := 300, dfn := 1200 } }

/-- 鹰身少女（Harpie Girl）· 风属性 · 鸟兽族 · 2 星 · 攻 500 / 守 500 · 通常怪兽 · 密码 34100324 -/
def harpieGirl : Card :=
  { name := "鹰身少女", kind := .monster { level := 2, atk := 500, dfn := 500 } }

/-- 鹰身女郎（Harpie Lady）· 风属性 · 鸟兽族 · 4 星 · 攻 1300 / 守 1400 · 通常怪兽 · 密码 76812113 -/
def harpieLady : Card :=
  { name := "鹰身女郎", kind := .monster { level := 4, atk := 1300, dfn := 1400 } }

/-- 无头骑士（Headless Knight）· 地属性 · 恶魔族 · 4 星 · 攻 1450 / 守 1700 · 通常怪兽 · 密码 5434080 -/
def headlessKnight : Card :=
  { name := "无头骑士", kind := .monster { level := 4, atk := 1450, dfn := 1700 } }

/-- 大力独角仙（Hercules Beetle）· 地属性 · 昆虫族 · 5 星 · 攻 1500 / 守 2000 · 通常怪兽 · 密码 52584282 -/
def herculesBeetle : Card :=
  { name := "大力独角仙", kind := .monster { level := 5, atk := 1500, dfn := 2000 } }

/-- 东方英雄（Hero of the East）· 地属性 · 战士族 · 3 星 · 攻 1100 / 守 1000 · 通常怪兽 · 密码 89987208 -/
def heroOfTheEast : Card :=
  { name := "东方英雄", kind := .monster { level := 3, atk := 1100, dfn := 1000 } }

/-- 响女（Hibikime）· 地属性 · 战士族 · 4 星 · 攻 1450 / 守 1000 · 通常怪兽 · 密码 64501875 -/
def hibikime : Card :=
  { name := "响女", kind := .monster { level := 4, atk := 1450, dfn := 1000 } }

/-- 神龙之圣刻印（Hieratic Seal of the Sun Dragon Overlord）· 光属性 · 龙族 · 8 星 · 攻 0 / 守 0 · 通常怪兽 · 密码 13140300 -/
def hieraticSealOfTheSunDragonOverlord : Card :=
  { name := "神龙之圣刻印", kind := .monster { level := 8, atk := 0, dfn := 0 } }

/-- 满潮鱼人（High Tide Gyojin）· 水属性 · 水族 · 4 星 · 攻 1650 / 守 1300 · 通常怪兽 · 密码 54579801 -/
def highTideGyojin : Card :=
  { name := "满潮鱼人", kind := .monster { level := 4, atk := 1650, dfn := 1300 } }

/-- 史汀（Hinotama Soul）· 炎属性 · 炎族 · 2 星 · 攻 600 / 守 500 · 通常怪兽 · 密码 96851799 -/
def hinotamaSoul : Card :=
  { name := "史汀", kind := .monster { level := 2, atk := 600, dfn := 500 } }

/-- 海星葵（Hitodenchak）· 水属性 · 水族 · 2 星 · 攻 600 / 守 700 · 通常怪兽 · 密码 46718686 -/
def hitodenchak : Card :=
  { name := "海星葵", kind := .monster { level := 2, atk := 600, dfn := 700 } }

/-- 独眼巨人（Hitotsu-Me Giant）· 地属性 · 兽战士族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 76184692 -/
def hitotsuMeGiant : Card :=
  { name := "独眼巨人", kind := .monster { level := 4, atk := 1200, dfn := 1000 } }

/-- 全息投影者（Holograh）· 地属性 · 机械族 · 3 星 · 攻 1100 / 守 700 · 通常怪兽 · 密码 10859908 -/
def holograh : Card :=
  { name := "全息投影者", kind := .monster { level := 3, atk := 1100, dfn := 700 } }

/-- 小鬼（Horn Imp）· 暗属性 · 恶魔族 · 4 星 · 攻 1300 / 守 1000 · 通常怪兽 · 密码 69669405 -/
def hornImp : Card :=
  { name := "小鬼", kind := .monster { level := 4, atk := 1300, dfn := 1000 } }

/-- 生命之沙漏（Hourglass of Life）· 光属性 · 天使族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 8783685 -/
def hourglassOfLife : Card :=
  { name := "生命之沙漏", kind := .monster { level := 2, atk := 700, dfn := 600 } }

/-- 人形史莱姆（Humanoid Slime）· 水属性 · 水族 · 4 星 · 攻 800 / 守 2000 · 通常怪兽 · 密码 46821314 -/
def humanoidSlime : Card :=
  { name := "人形史莱姆", kind := .monster { level := 4, atk := 800, dfn := 2000 } }

/-- 猎龙（Hunter Dragon）· 暗属性 · 龙族 · 3 星 · 攻 1700 / 守 100 · 通常怪兽 · 密码 96005454 -/
def hunterDragon : Card :=
  { name := "猎龙", kind := .monster { level := 3, atk := 1700, dfn := 100 } }

/-- 猎手蜘蛛（Hunter Spider）· 地属性 · 昆虫族 · 5 星 · 攻 1600 / 守 1400 · 通常怪兽 · 密码 80141480 -/
def hunterSpider : Card :=
  { name := "猎手蜘蛛", kind := .monster { level := 5, atk := 1600, dfn := 1400 } }

/-- 飓风怪（Hurricail）· 风属性 · 魔法师族 · 2 星 · 攻 900 / 守 200 · 通常怪兽 · 密码 15042735 -/
def hurricail : Card :=
  { name := "飓风怪", kind := .monster { level := 2, atk := 900, dfn := 200 } }

/-- 冰（Hyo）· 水属性 · 战士族 · 3 星 · 攻 800 / 守 1200 · 通常怪兽 · 密码 38982356 -/
def hyo : Card :=
  { name := "冰", kind := .monster { level := 3, atk := 800, dfn := 1200 } }

/-- 兵主部（Hyosube）· 水属性 · 水族 · 4 星 · 攻 1500 / 守 900 · 通常怪兽 · 密码 2118022 -/
def hyosube : Card :=
  { name := "兵主部", kind := .monster { level := 4, atk := 1500, dfn := 900 } }

/-- 钻石龙（Hyozanryu）· 光属性 · 龙族 · 7 星 · 攻 2100 / 守 2800 · 通常怪兽 · 密码 62397231 -/
def hyozanryu : Card :=
  { name := "钻石龙", kind := .monster { level := 7, atk := 2100, dfn := 2800 } }

/-- 冻水（Ice Water）· 水属性 · 水族 · 3 星 · 攻 1150 / 守 900 · 通常怪兽 · 密码 20848593 -/
def iceWater : Card :=
  { name := "冻水", kind := .monster { level := 3, atk := 1150, dfn := 900 } }

/-- 火马天龙（Ignihorse Dragonis）· 炎属性 · 海龙族 · 7 星 · 攻 2400 / 守 1000 · 通常怪兽 · 密码 28103028 -/
def ignihorseDragonis : Card :=
  { name := "火马天龙", kind := .monster { level := 7, atk := 2400, dfn := 1000 } }

/-- 塞壬（Ill Witch）· 光属性 · 魔法师族 · 5 星 · 攻 1600 / 守 1500 · 通常怪兽 · 密码 81686058 -/
def illWitch : Card :=
  { name := "塞壬", kind := .monster { level := 5, atk := 1600, dfn := 1500 } }

/-- 无脸幻想师（Illusionist Faceless Mage）· 暗属性 · 魔法师族 · 5 星 · 攻 1200 / 守 2200 · 通常怪兽 · 密码 28546905 -/
def illusionistFacelessMage : Card :=
  { name := "无脸幻想师", kind := .monster { level := 5, atk := 1200, dfn := 2200 } }

/-- 大木人18（Inpachi）· 地属性 · 机械族 · 4 星 · 攻 1600 / 守 1900 · 通常怪兽 · 密码 97923414 -/
def inpachi : Card :=
  { name := "大木人18", kind := .monster { level := 4, atk := 1600, dfn := 1900 } }

/-- 甲虫装甲骑士（Insect Knight）· 地属性 · 昆虫族 · 4 星 · 攻 1900 / 守 1500 · 通常怪兽 · 密码 35052053 -/
def insectKnight : Card :=
  { name := "甲虫装甲骑士", kind := .monster { level := 4, atk := 1900, dfn := 1500 } }

/-- 来自异次元的侵略者（Invader from Another Dimension）· 暗属性 · 恶魔族 · 4 星 · 攻 950 / 守 1400 · 通常怪兽 · 密码 28450915 -/
def invaderFromAnotherDimension : Card :=
  { name := "来自异次元的侵略者", kind := .monster { level := 4, atk := 950, dfn := 1400 } }

/-- 岛龟（Island Turtle）· 水属性 · 水族 · 4 星 · 攻 1100 / 守 2000 · 通常怪兽 · 密码 4042268 -/
def islandTurtle : Card :=
  { name := "岛龟", kind := .monster { level := 4, atk := 1100, dfn := 2000 } }

/-- 卫兵骑士（Jack's Knight）· 光属性 · 战士族 · 5 星 · 攻 1900 / 守 1000 · 通常怪兽 · 密码 90876561 -/
def jacksKnight : Card :=
  { name := "卫兵骑士", kind := .monster { level := 5, atk := 1900, dfn := 1000 } }

/-- 水母（Jellyfish）· 水属性 · 水族 · 4 星 · 攻 1200 / 守 1500 · 通常怪兽 · 密码 14851496 -/
def jellyfish : Card :=
  { name := "水母", kind := .monster { level := 4, atk := 1200, dfn := 1500 } }

/-- 软糖豆人（Jerry Beans Man）· 地属性 · 植物族 · 3 星 · 攻 1750 / 守 0 · 通常怪兽 · 密码 23635815 -/
def jerryBeansMan : Card :=
  { name := "软糖豆人", kind := .monster { level := 3, atk := 1750, dfn := 0 } }

/-- 转职的魔镜（Job-Change Mirror）· 暗属性 · 恶魔族 · 3 星 · 攻 800 / 守 1300 · 通常怪兽 · 密码 55337339 -/
def jobChangeMirror : Card :=
  { name := "转职的魔镜", kind := .monster { level := 3, atk := 800, dfn := 1300 } }

/-- 街头眼艺幻术师（Jongleur-Ghoul Illusionist）· 暗属性 · 幻想魔族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 47894537 -/
def jongleurGhoulIllusionist : Card :=
  { name := "街头眼艺幻术师", kind := .monster { level := 4, atk := 2000, dfn := 0 } }

/-- 审判者（Judge Man）· 地属性 · 战士族 · 6 星 · 攻 2200 / 守 1500 · 通常怪兽 · 密码 30113682 -/
def judgeMan : Card :=
  { name := "审判者", kind := .monster { level := 6, atk := 2200, dfn := 1500 } }

/-- 打大喷嚏的河马龙（Kabazauls）· 水属性 · 恐龙族 · 4 星 · 攻 1700 / 守 1500 · 通常怪兽 · 密码 51934376 -/
def kabazauls : Card :=
  { name := "打大喷嚏的河马龙", kind := .monster { level := 4, atk := 1700, dfn := 1500 } }

/-- 紫炎的影武者（Kagemusha of the Blue Flame）· 地属性 · 战士族 · 2 星 · 攻 800 / 守 400 · 通常怪兽 · 密码 15401633 -/
def kagemushaOfTheBlueFlame : Card :=
  { name := "紫炎的影武者", kind := .monster { level := 2, atk := 800, dfn := 400 } }

/-- 暗影战士（Kageningen）· 暗属性 · 战士族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 80600490 -/
def kageningen : Card :=
  { name := "暗影战士", kind := .monster { level := 2, atk := 800, dfn := 600 } }

/-- 海龙神（Kairyu-Shin）· 水属性 · 海龙族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 76634149 -/
def kairyuShin : Card :=
  { name := "海龙神", kind := .monster { level := 5, atk := 1800, dfn := 1500 } }

/-- 螳螂杀手（Kamakiriman）· 地属性 · 昆虫族 · 4 星 · 攻 1150 / 守 1400 · 通常怪兽 · 密码 68928540 -/
def kamakiriman : Card :=
  { name := "螳螂杀手", kind := .monster { level := 4, atk := 1150, dfn := 1400 } }

/-- 女剑士 迦南（Kanan the Swordmistress）· 地属性 · 战士族 · 4 星 · 攻 1400 / 守 1400 · 通常怪兽 · 密码 12829151 -/
def kananTheSwordmistress : Card :=
  { name := "女剑士 迦南", kind := .monster { level := 4, atk := 1400, dfn := 1400 } }

/-- 甲壳蟹（Kanikabuto）· 水属性 · 水族 · 3 星 · 攻 650 / 守 900 · 通常怪兽 · 密码 84103702 -/
def kanikabuto : Card :=
  { name := "甲壳蟹", kind := .monster { level := 3, atk := 650, dfn := 900 } }

/-- 复仇的河童（Kappa Avenger）· 水属性 · 水族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 48109103 -/
def kappaAvenger : Card :=
  { name := "复仇的河童", kind := .monster { level := 3, atk := 1200, dfn := 900 } }

/-- 青虫（Kattapillar）· 地属性 · 昆虫族 · 1 星 · 攻 250 / 守 300 · 通常怪兽 · 密码 81179446 -/
def kattapillar : Card :=
  { name := "青虫", kind := .monster { level := 1, atk := 250, dfn := 300 } }

/-- 心钥妖精（Key Mace）· 光属性 · 天使族 · 1 星 · 攻 400 / 守 300 · 通常怪兽 · 密码 1929294 -/
def keyMace : Card :=
  { name := "心钥妖精", kind := .monster { level := 1, atk := 400, dfn := 300 } }

/-- 心锁妖精（Key Mace #2）· 暗属性 · 恶魔族 · 4 星 · 攻 1050 / 守 1200 · 通常怪兽 · 密码 20541432 -/
def keyMace2 : Card :=
  { name := "心锁妖精", kind := .monster { level := 4, atk := 1050, dfn := 1200 } }

/-- 杀人蜂（Killer Needle）· 风属性 · 昆虫族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 88979991 -/
def killerNeedle : Card :=
  { name := "杀人蜂", kind := .monster { level := 4, atk := 1200, dfn := 1000 } }

/-- 烟之王（King Fog）· 暗属性 · 恶魔族 · 3 星 · 攻 1000 / 守 900 · 通常怪兽 · 密码 84686841 -/
def kingFog : Card :=
  { name := "烟之王", kind := .monster { level := 3, atk := 1000, dfn := 900 } }

/-- 暗魔界的霸王（King of Yamimakai）· 暗属性 · 恶魔族 · 5 星 · 攻 2000 / 守 1530 · 通常怪兽 · 密码 69455834 -/
def kingOfYamimakai : Card :=
  { name := "暗魔界的霸王", kind := .monster { level := 5, atk := 2000, dfn := 1530 } }

/-- 魔物狩人（Kojikocy）· 地属性 · 战士族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 1184620 -/
def kojikocy : Card :=
  { name := "魔物狩人", kind := .monster { level := 4, atk := 1500, dfn := 1200 } }

/-- 屎壳郎（Korogashi）· 地属性 · 昆虫族 · 2 星 · 攻 550 / 守 400 · 通常怪兽 · 密码 32569498 -/
def korogashi : Card :=
  { name := "屎壳郎", kind := .monster { level := 2, atk := 550, dfn := 400 } }

/-- 恶魔龙（Koumori Dragon）· 暗属性 · 龙族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 67724379 -/
def koumoriDragon : Card :=
  { name := "恶魔龙", kind := .monster { level := 4, atk := 1500, dfn := 1200 } }

/-- 平庸鬼（Kozaky）· 暗属性 · 恶魔族 · 1 星 · 攻 400 / 守 400 · 通常怪兽 · 密码 99171160 -/
def kozaky : Card :=
  { name := "平庸鬼", kind := .monster { level := 1, atk := 400, dfn := 400 } }

/-- 鳄鱼人（Krokodilus）· 水属性 · 爬虫类族 · 4 星 · 攻 1100 / 守 1200 · 通常怪兽 · 密码 76512652 -/
def krokodilus : Card :=
  { name := "鳄鱼人", kind := .monster { level := 4, atk := 1100, dfn := 1200 } }

/-- 蜘蛛男（Kumootoko）· 地属性 · 昆虫族 · 3 星 · 攻 700 / 守 1400 · 通常怪兽 · 密码 56283725 -/
def kumootoko : Card :=
  { name := "蜘蛛男", kind := .monster { level := 3, atk := 700, dfn := 1400 } }

/-- 鸭人（Kurama）· 风属性 · 鸟兽族 · 3 星 · 攻 800 / 守 800 · 通常怪兽 · 密码 85705804 -/
def kurama : Card :=
  { name := "鸭人", kind := .monster { level := 3, atk := 800, dfn := 800 } }

/-- 锹甲阿尔法（Kuwagata α）· 地属性 · 昆虫族 · 4 星 · 攻 1250 / 守 1000 · 通常怪兽 · 密码 60802233 -/
def kuwagata : Card :=
  { name := "锹甲阿尔法", kind := .monster { level := 4, atk := 1250, dfn := 1000 } }

/-- 灯之魔精（La Jinn the Mystical Genie of the Lamp）· 暗属性 · 恶魔族 · 4 星 · 攻 1800 / 守 1000 · 通常怪兽 · 密码 97590747 -/
def laJinnTheMysticalGenieOfTheLamp : Card :=
  { name := "灯之魔精", kind := .monster { level := 4, atk := 1800, dfn := 1000 } }

/-- 雷云怪（LaLa Li-oon）· 风属性 · 雷族 · 2 星 · 攻 600 / 守 600 · 通常怪兽 · 密码 9430387 -/
def laLaLiOon : Card :=
  { name := "雷云怪", kind := .monster { level := 2, atk := 600, dfn := 600 } }

/-- 月之魔法师（LaMoon）· 光属性 · 魔法师族 · 5 星 · 攻 1200 / 守 1700 · 通常怪兽 · 密码 75850803 -/
def laMoon : Card :=
  { name := "月之魔法师", kind := .monster { level := 5, atk := 1200, dfn := 1700 } }

/-- 拉长石龙（Labradorite Dragon）· 暗属性 · 龙族 · 6 星 · 攻 0 / 守 2400 · 调整 · 通常怪兽 · 密码 62514770 -/
def labradoriteDragon : Card :=
  { name := "拉长石龙", kind := .monster { level := 6, atk := 0, dfn := 2400 } }

/-- 迷宫壁（Labyrinth Wall）· 地属性 · 岩石族 · 5 星 · 攻 0 / 守 3000 · 通常怪兽 · 密码 67284908 -/
def labyrinthWall : Card :=
  { name := "迷宫壁", kind := .monster { level := 5, atk := 0, dfn := 3000 } }

/-- 高等女祭司（Lady of Faith）· 光属性 · 魔法师族 · 3 星 · 攻 1100 / 守 800 · 通常怪兽 · 密码 17358176 -/
def ladyOfFaith : Card :=
  { name := "高等女祭司", kind := .monster { level := 3, atk := 1100, dfn := 800 } }

/-- 拉瓦斯（Larvas）· 地属性 · 兽族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 94675535 -/
def larvas : Card :=
  { name := "拉瓦斯", kind := .monster { level := 3, atk := 800, dfn := 1000 } }

/-- 笑花（Laughing Flower）· 地属性 · 植物族 · 2 星 · 攻 900 / 守 500 · 通常怪兽 · 密码 42591472 -/
def laughingFlower : Card :=
  { name := "笑花", kind := .monster { level := 2, atk := 900, dfn := 500 } }

/-- TM-1火箭炮蜘蛛（Launcher Spider）· 炎属性 · 机械族 · 7 星 · 攻 2200 / 守 2500 · 通常怪兽 · 密码 87322377 -/
def launcherSpider : Card :=
  { name := "TM-1火箭炮蜘蛛", kind := .monster { level := 7, atk := 2200, dfn := 2500 } }

/-- 被封印者的左腕（Left Arm of the Forbidden One）· 暗属性 · 魔法师族 · 1 星 · 攻 200 / 守 300 · 通常怪兽 · 密码 7902349 -/
def leftArmOfTheForbiddenOne : Card :=
  { name := "被封印者的左腕", kind := .monster { level := 1, atk := 200, dfn := 300 } }

/-- 被封印者的左足（Left Leg of the Forbidden One）· 暗属性 · 魔法师族 · 1 星 · 攻 200 / 守 300 · 通常怪兽 · 密码 44519536 -/
def leftLegOfTheForbiddenOne : Card :=
  { name := "被封印者的左足", kind := .monster { level := 1, atk := 200, dfn := 300 } }

/-- 传说的决斗场（Legendary Dueling Field）· 地属性 · 机械族 · 5 星 · 攻 0 / 守 3000 · 通常怪兽 · 密码 55343172 -/
def legendaryDuelingField : Card :=
  { name := "传说的决斗场", kind := .monster { level := 5, atk := 0, dfn := 3000 } }

/-- 狮子男巫（Leo Wizard）· 地属性 · 魔法师族 · 5 星 · 攻 1350 / 守 1200 · 通常怪兽 · 密码 4392470 -/
def leoWizard : Card :=
  { name := "狮子男巫", kind := .monster { level := 5, atk := 1350, dfn := 1200 } }

/-- 狮子王（Leogun）· 地属性 · 兽族 · 5 星 · 攻 1750 / 守 1550 · 通常怪兽 · 密码 10538007 -/
def leogun : Card :=
  { name := "狮子王", kind := .monster { level := 5, atk := 1750, dfn := 1550 } }

/-- 骑狮机兽（Leotron）· 地属性 · 电子界族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 47226949 -/
def leotron : Card :=
  { name := "骑狮机兽", kind := .monster { level := 4, atk := 2000, dfn := 0 } }

/-- 下级龙（Lesser Dragon）· 风属性 · 龙族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 55444629 -/
def lesserDragon : Card :=
  { name := "下级龙", kind := .monster { level := 4, atk := 1200, dfn := 1000 } }

/-- 带来光明的使者 路西法（Light Bringer Lucifer）· 暗属性 · 天使族 · 6 星 · 攻 2600 / 守 1800 · 通常怪兽 · 密码 21251800 -/
def lightBringerLucifer : Card :=
  { name := "带来光明的使者 路西法", kind := .monster { level := 6, atk := 2600, dfn := 1800 } }

/-- 雷鳗（Lightning Conger）· 水属性 · 雷族 · 3 星 · 攻 350 / 守 750 · 通常怪兽 · 密码 27671321 -/
def lightningConger : Card :=
  { name := "雷鳗", kind := .monster { level := 3, atk := 350, dfn := 750 } }

/-- 液体兽（Liquid Beast）· 水属性 · 水族 · 3 星 · 攻 950 / 守 800 · 通常怪兽 · 密码 93108297 -/
def liquidBeast : Card :=
  { name := "液体兽", kind := .monster { level := 3, atk := 950, dfn := 800 } }

/-- 青玉眼怪（Lisark）· 地属性 · 兽族 · 4 星 · 攻 1300 / 守 1300 · 通常怪兽 · 密码 55210709 -/
def lisark : Card :=
  { name := "青玉眼怪", kind := .monster { level := 4, atk := 1300, dfn := 1300 } }

/-- 小霸王龙（Little D）· 地属性 · 恐龙族 · 3 星 · 攻 1100 / 守 700 · 通常怪兽 · 密码 42625254 -/
def littleD : Card :=
  { name := "小霸王龙", kind := .monster { level := 3, atk := 1100, dfn := 700 } }

/-- 有生命的花瓶（Living Vase）· 地属性 · 植物族 · 3 星 · 攻 900 / 守 1100 · 通常怪兽 · 密码 34320307 -/
def livingVase : Card :=
  { name := "有生命的花瓶", kind := .monster { level := 3, atk := 900, dfn := 1100 } }

/-- 蜥蜴兵（Lizard Soldier）· 风属性 · 龙族 · 3 星 · 攻 1100 / 守 800 · 通常怪兽 · 密码 20831168 -/
def lizardSoldier : Card :=
  { name := "蜥蜴兵", kind := .monster { level := 3, atk := 1100, dfn := 800 } }

/-- 杰米亚之神（Lord of Zemia）· 暗属性 · 恶魔族 · 4 星 · 攻 1300 / 守 1000 · 通常怪兽 · 密码 81618817 -/
def lordOfZemia : Card :=
  { name := "杰米亚之神", kind := .monster { level := 4, atk := 1300, dfn := 1000 } }

/-- 神灯魔人（Lord of the Lamp）· 暗属性 · 恶魔族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 99510761 -/
def lordOfTheLamp : Card :=
  { name := "神灯魔人", kind := .monster { level := 4, atk := 1400, dfn := 1200 } }

/-- 神圣能量（Lucky Trinket）· 光属性 · 魔法师族 · 2 星 · 攻 600 / 守 800 · 通常怪兽 · 密码 3985011 -/
def luckyTrinket : Card :=
  { name := "神圣能量", kind := .monster { level := 2, atk := 600, dfn := 800 } }

/-- 月之女神 艾露塞姆（Lunar Queen Elzaim）· 光属性 · 天使族 · 3 星 · 攻 750 / 守 1100 · 通常怪兽 · 密码 62210247 -/
def lunarQueenElzaim : Card :=
  { name := "月之女神 艾露塞姆", kind := .monster { level := 3, atk := 750, dfn := 1100 } }

/-- 太空咒语兔（Lunar Rabbit Omajinai）· 光属性 · 魔法师族 · 1 星 · 攻 0 / 守 1500 · 调整 · 通常怪兽 · 密码 47643326 -/
def lunarRabbitOmajinai : Card :=
  { name := "太空咒语兔", kind := .monster { level := 1, atk := 0, dfn := 1500 } }

/-- 蓝宝石龙（Luster Dragon）· 风属性 · 龙族 · 4 星 · 攻 1900 / 守 1600 · 通常怪兽 · 密码 11091375 -/
def lusterDragon : Card :=
  { name := "蓝宝石龙", kind := .monster { level := 4, atk := 1900, dfn := 1600 } }

/-- 绿宝石龙（Luster Dragon #2）· 风属性 · 龙族 · 6 星 · 攻 2400 / 守 1400 · 通常怪兽 · 密码 17658803 -/
def lusterDragon2 : Card :=
  { name := "绿宝石龙", kind := .monster { level := 6, atk := 2400, dfn := 1400 } }

/-- 磁力战士1号（M-Warrior #1）· 地属性 · 战士族 · 3 星 · 攻 1000 / 守 500 · 通常怪兽 · 密码 56342351 -/
def mWarrior1 : Card :=
  { name := "磁力战士1号", kind := .monster { level := 3, atk := 1000, dfn := 500 } }

/-- 磁力战士2号（M-Warrior #2）· 地属性 · 战士族 · 3 星 · 攻 500 / 守 1000 · 通常怪兽 · 密码 92731455 -/
def mWarrior2 : Card :=
  { name := "磁力战士2号", kind := .monster { level := 3, atk := 500, dfn := 1000 } }

/-- 魔加农（Mabarrel）· 暗属性 · 恶魔族 · 5 星 · 攻 1700 / 守 1400 · 通常怪兽 · 密码 98795934 -/
def mabarrel : Card :=
  { name := "魔加农", kind := .monster { level := 5, atk := 1700, dfn := 1400 } }

/-- 机器攻击者（Machine Attacker）· 地属性 · 机械族 · 5 星 · 攻 1600 / 守 1300 · 通常怪兽 · 密码 38116136 -/
def machineAttacker : Card :=
  { name := "机器攻击者", kind := .monster { level := 5, atk := 1600, dfn := 1300 } }

/-- 暗黑之狂犬（Mad Dog of Darkness）· 暗属性 · 兽族 · 4 星 · 攻 1900 / 守 1400 · 通常怪兽 · 密码 79182538 -/
def madDogOfDarkness : Card :=
  { name := "暗黑之狂犬", kind := .monster { level := 4, atk := 1900, dfn := 1400 } }

/-- 狂怒龙虾（Mad Lobster）· 水属性 · 水族 · 3 星 · 攻 1700 / 守 1000 · 通常怪兽 · 密码 97240270 -/
def madLobster : Card :=
  { name := "狂怒龙虾", kind := .monster { level := 3, atk := 1700, dfn := 1000 } }

/-- 魔人铳（Madjinn Gunn）· 暗属性 · 恶魔族 · 2 星 · 攻 600 / 守 800 · 通常怪兽 · 密码 43905751 -/
def madjinnGunn : Card :=
  { name := "魔人铳", kind := .monster { level := 2, atk := 600, dfn := 800 } }

/-- 魔法幽灵（Magical Ghost）· 暗属性 · 不死族 · 4 星 · 攻 1300 / 守 1400 · 通常怪兽 · 密码 46474915 -/
def magicalGhost : Card :=
  { name := "魔法幽灵", kind := .monster { level := 4, atk := 1300, dfn := 1400 } }

/-- 月光少女（Maiden of the Moonlight）· 光属性 · 魔法师族 · 4 星 · 攻 1500 / 守 1300 · 通常怪兽 · 密码 79629370 -/
def maidenOfTheMoonlight : Card :=
  { name := "月光少女", kind := .monster { level := 4, atk := 1500, dfn := 1300 } }

/-- 猛犸的墓场（Mammoth Graveyard）· 地属性 · 恐龙族 · 3 星 · 攻 1200 / 守 800 · 通常怪兽 · 密码 40374923 -/
def mammothGraveyard : Card :=
  { name := "猛犸的墓场", kind := .monster { level := 3, atk := 1200, dfn := 800 } }

/-- 食人花（Man Eater）· 地属性 · 植物族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 93553943 -/
def manEater : Card :=
  { name := "食人花", kind := .monster { level := 2, atk := 800, dfn := 600 } }

/-- 食人植物（Man-Eating Plant）· 地属性 · 植物族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 49127943 -/
def manEatingPlant : Card :=
  { name := "食人植物", kind := .monster { level := 2, atk := 800, dfn := 600 } }

/-- 食人宝石箱（Man-Eating Treasure Chest）· 暗属性 · 恶魔族 · 4 星 · 攻 1600 / 守 1000 · 通常怪兽 · 密码 13723605 -/
def manEatingTreasureChest : Card :=
  { name := "食人宝石箱", kind := .monster { level := 4, atk := 1600, dfn := 1000 } }

/-- 传说的剑豪 正树（Masaki the Legendary Swordsman）· 地属性 · 战士族 · 4 星 · 攻 1100 / 守 1100 · 通常怪兽 · 密码 44287299 -/
def masakiTheLegendarySwordsman : Card :=
  { name := "传说的剑豪 正树", kind := .monster { level := 4, atk := 1100, dfn := 1100 } }

/-- 假面道化（Masked Clown）· 暗属性 · 战士族 · 2 星 · 攻 500 / 守 700 · 通常怪兽 · 密码 77581312 -/
def maskedClown : Card :=
  { name := "假面道化", kind := .monster { level := 2, atk := 500, dfn := 700 } }

/-- 主人与能手（Master & Expert）· 地属性 · 兽族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 75499502 -/
def masterExpert : Card :=
  { name := "主人与能手", kind := .monster { level := 4, atk := 1200, dfn := 1000 } }

/-- 达人僵尸（Master Kyonshee）· 地属性 · 不死族 · 4 星 · 攻 1750 / 守 1000 · 通常怪兽 · 密码 24530661 -/
def masterKyonshee : Card :=
  { name := "达人僵尸", kind := .monster { level := 4, atk := 1750, dfn := 1000 } }

/-- 电子鱼（Mech Bass）· 水属性 · 机械族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 50176820 -/
def mechBass : Card :=
  { name := "电子鱼", kind := .monster { level := 5, atk := 1800, dfn := 1500 } }

/-- 僵尸鬼灯（Mech Mole Zombie）· 暗属性 · 不死族 · 2 星 · 攻 500 / 守 400 · 通常怪兽 · 密码 63545455 -/
def mechMoleZombie : Card :=
  { name := "僵尸鬼灯", kind := .monster { level := 2, atk := 500, dfn := 400 } }

/-- 机械变色龙（Mechaleon）· 水属性 · 爬虫类族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 94412545 -/
def mechaleon : Card :=
  { name := "机械变色龙", kind := .monster { level := 2, atk := 800, dfn := 600 } }

/-- 机械蜗牛（Mechanical Snail）· 暗属性 · 机械族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 34442949 -/
def mechanicalSnail : Card :=
  { name := "机械蜗牛", kind := .monster { level := 3, atk := 800, dfn := 1000 } }

/-- 机械猎手（Mechanicalchaser）· 暗属性 · 机械族 · 4 星 · 攻 1850 / 守 800 · 通常怪兽 · 密码 7359741 -/
def mechanicalchaser : Card :=
  { name := "机械猎手", kind := .monster { level := 4, atk := 1850, dfn := 800 } }

/-- 暗黑拿破仑（Meda Bat）· 暗属性 · 恶魔族 · 2 星 · 攻 800 / 守 400 · 通常怪兽 · 密码 76211194 -/
def medaBat : Card :=
  { name := "暗黑拿破仑", kind := .monster { level := 2, atk := 800, dfn := 400 } }

/-- 大雷电球（Mega Thunderball）· 风属性 · 雷族 · 2 星 · 攻 750 / 守 600 · 通常怪兽 · 密码 21817254 -/
def megaThunderball : Card :=
  { name := "大雷电球", kind := .monster { level := 2, atk := 750, dfn := 600 } }

/-- 巨噬者X（Megalosmasher X）· 水属性 · 恐龙族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 81823360 -/
def megalosmasherX : Card :=
  { name := "巨噬者X", kind := .monster { level := 4, atk := 2000, dfn := 0 } }

/-- 超音速之眼（Megasonic Eye）· 暗属性 · 机械族 · 5 星 · 攻 1500 / 守 1800 · 通常怪兽 · 密码 7562372 -/
def megasonicEye : Card :=
  { name := "超音速之眼", kind := .monster { level := 5, atk := 1500, dfn := 1800 } }

/-- 巨身多角龙（Megazowler）· 地属性 · 恐龙族 · 6 星 · 攻 1800 / 守 2000 · 通常怪兽 · 密码 75390004 -/
def megazowler : Card :=
  { name := "巨身多角龙", kind := .monster { level := 6, atk := 1800, dfn := 2000 } }

/-- 梅基拉斯之光（Megirus Light）· 暗属性 · 恶魔族 · 3 星 · 攻 900 / 守 600 · 通常怪兽 · 密码 23032273 -/
def megirusLight : Card :=
  { name := "梅基拉斯之光", kind := .monster { level := 3, atk := 900, dfn := 600 } }

/-- 机界骑士 亚伯拉姆（Mekk-Knight Avram）· 光属性 · 念动力族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 84754430 -/
def mekkKnightAvram : Card :=
  { name := "机界骑士 亚伯拉姆", kind := .monster { level := 4, atk := 2000, dfn := 0 } }

/-- 梅尔基多四面兽（Melchid the Four-Face Beast）· 暗属性 · 恶魔族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 86569121 -/
def melchidTheFourFaceBeast : Card :=
  { name := "梅尔基多四面兽", kind := .monster { level := 4, atk := 1500, dfn := 1200 } }

/-- 童话动物·小兔子（Melffy Rabby）· 地属性 · 兽族 · 2 星 · 攻 0 / 守 2100 · 通常怪兽 · 密码 20129614 -/
def melffyRabby : Card :=
  { name := "童话动物·小兔子", kind := .monster { level := 2, atk := 0, dfn := 2100 } }

/-- 巴比伦（Meotoko）· 地属性 · 兽族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 53832650 -/
def meotoko : Card :=
  { name := "巴比伦", kind := .monster { level := 2, atk := 700, dfn := 600 } }

/-- 铁钢装甲虫（Metal Armored Bug）· 地属性 · 昆虫族 · 8 星 · 攻 2800 / 守 1500 · 通常怪兽 · 密码 65957473 -/
def metalArmoredBug : Card :=
  { name := "铁钢装甲虫", kind := .monster { level := 8, atk := 2800, dfn := 1500 } }

/-- 金属鱼（Metal Fish）· 水属性 · 机械族 · 5 星 · 攻 1600 / 守 1900 · 通常怪兽 · 密码 55998462 -/
def metalFish : Card :=
  { name := "金属鱼", kind := .monster { level := 5, atk := 1600, dfn := 1900 } }

/-- 金属守护者（Metal Guardian）· 暗属性 · 恶魔族 · 5 星 · 攻 1150 / 守 2150 · 通常怪兽 · 密码 68339286 -/
def metalGuardian : Card :=
  { name := "金属守护者", kind := .monster { level := 5, atk := 1150, dfn := 2150 } }

/-- 玄化武装龙（Metaphys Armed Dragon）· 光属性 · 幻龙族 · 7 星 · 攻 2800 / 守 1000 · 通常怪兽 · 密码 89189982 -/
def metaphysArmedDragon : Card :=
  { name := "玄化武装龙", kind := .monster { level := 7, atk := 2800, dfn := 1000 } }

/-- 流星之龙（Meteor Dragon）· 地属性 · 龙族 · 6 星 · 攻 1800 / 守 2000 · 通常怪兽 · 密码 64271667 -/
def meteorDragon : Card :=
  { name := "流星之龙", kind := .monster { level := 6, atk := 1800, dfn := 2000 } }

/-- 午夜恶魔（Midnight Fiend）· 暗属性 · 恶魔族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 83678433 -/
def midnightFiend : Card :=
  { name := "午夜恶魔", kind := .monster { level := 2, atk := 800, dfn := 600 } }

/-- 强力守卫（Mighty Guard）· 地属性 · 机械族 · 4 星 · 攻 500 / 守 1200 · 通常怪兽 · 密码 62327910 -/
def mightyGuard : Card :=
  { name := "强力守卫", kind := .monster { level := 4, atk := 500, dfn := 1200 } }

/-- 新月龙（Mikazukinoyaiba）· 暗属性 · 龙族 · 7 星 · 攻 2200 / 守 2350 · 通常怪兽 · 密码 38277918 -/
def mikazukinoyaiba : Card :=
  { name := "新月龙", kind := .monster { level := 7, atk := 2200, dfn := 2350 } }

/-- 千年石人（Millennium Golem）· 地属性 · 岩石族 · 6 星 · 攻 2000 / 守 2200 · 通常怪兽 · 密码 47986555 -/
def millenniumGolem : Card :=
  { name := "千年石人", kind := .monster { level := 6, atk := 2000, dfn := 2200 } }

/-- 千年盾（Millennium Shield）· 地属性 · 战士族 · 5 星 · 攻 0 / 守 3000 · 通常怪兽 · 密码 32012841 -/
def millenniumShield : Card :=
  { name := "千年盾", kind := .monster { level := 5, atk := 0, dfn := 3000 } }

/-- Minjal Khery Hebet（Minjal Khery Hebet）· 暗属性 · 不死族 · 6 星 · 攻 1900 / 守 0 · 通常怪兽 · 密码 无 -/
def minjalKheryHebet : Card :=
  { name := "Minjal Khery Hebet", kind := .monster { level := 6, atk := 1900, dfn := 0 } }

/-- 岩之战士（Minomushi Warrior）· 地属性 · 岩石族 · 4 星 · 攻 1300 / 守 1200 · 通常怪兽 · 密码 46864967 -/
def minomushiWarrior : Card :=
  { name := "岩之战士", kind := .monster { level := 4, atk := 1300, dfn := 1200 } }

/-- 奈耳（Misairuzame）· 水属性 · 鱼族 · 5 星 · 攻 1400 / 守 1600 · 通常怪兽 · 密码 33178416 -/
def misairuzame : Card :=
  { name := "奈耳", kind := .monster { level := 5, atk := 1400, dfn := 1600 } }

/-- 霞之谷的看守者（Mist Valley Watcher）· 风属性 · 魔法师族 · 4 星 · 攻 1500 / 守 1900 · 通常怪兽 · 密码 29054481 -/
def mistValleyWatcher : Card :=
  { name := "霞之谷的看守者", kind := .monster { level := 4, atk := 1500, dfn := 1900 } }

/-- 悠悠（Mokey Mokey）· 光属性 · 天使族 · 1 星 · 攻 300 / 守 100 · 通常怪兽 · 密码 27288416 -/
def mokeyMokey : Card :=
  { name := "悠悠", kind := .monster { level := 1, atk := 300, dfn := 100 } }

/-- 熔岩大巨人（Molten Behemoth）· 炎属性 · 炎族 · 5 星 · 攻 1000 / 守 2200 · 通常怪兽 · 密码 17192817 -/
def moltenBehemoth : Card :=
  { name := "熔岩大巨人", kind := .monster { level := 5, atk := 1000, dfn := 2200 } }

/-- 蒙·拉瓦斯（Mon Larvas）· 地属性 · 兽族 · 4 星 · 攻 1300 / 守 1400 · 通常怪兽 · 密码 7225792 -/
def monLarvas : Card :=
  { name := "蒙·拉瓦斯", kind := .monster { level := 4, atk := 1300, dfn := 1400 } }

/-- 怪兽蛋（Monster Egg）· 地属性 · 战士族 · 3 星 · 攻 600 / 守 900 · 通常怪兽 · 密码 36121917 -/
def monsterEgg : Card :=
  { name := "怪兽蛋", kind := .monster { level := 3, atk := 600, dfn := 900 } }

/-- 地狱的魔物使（Monster Tamer）· 地属性 · 战士族 · 5 星 · 攻 1800 / 守 1600 · 通常怪兽 · 密码 97612389 -/
def monsterTamer : Card :=
  { name := "地狱的魔物使", kind := .monster { level := 5, atk := 1800, dfn := 1600 } }

/-- 巨大怪鸟（Monstrous Bird）· 风属性 · 鸟兽族 · 6 星 · 攻 2000 / 守 1900 · 通常怪兽 · 密码 35712107 -/
def monstrousBird : Card :=
  { name := "巨大怪鸟", kind := .monster { level := 6, atk := 2000, dfn := 1900 } }

/-- 怪龟（Monsturtle）· 水属性 · 水族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 15820147 -/
def monsturtle : Card :=
  { name := "怪龟", kind := .monster { level := 3, atk := 800, dfn := 1000 } }

/-- 月之使者（Moon Envoy）· 光属性 · 战士族 · 4 星 · 攻 1100 / 守 1000 · 通常怪兽 · 密码 45909477 -/
def moonEnvoy : Card :=
  { name := "月之使者", kind := .monster { level := 4, atk := 1100, dfn := 1000 } }

/-- 莫林芬（Morinphen）· 暗属性 · 恶魔族 · 5 星 · 攻 1550 / 守 1300 · 通常怪兽 · 密码 55784832 -/
def morinphen : Card :=
  { name := "莫林芬", kind := .monster { level := 5, atk := 1550, dfn := 1300 } }

/-- 山岳斗士（Mountain Warrior）· 地属性 · 兽战士族 · 3 星 · 攻 600 / 守 1000 · 通常怪兽 · 密码 4931562 -/
def mountainWarrior : Card :=
  { name := "山岳斗士", kind := .monster { level := 3, atk := 600, dfn := 1000 } }

/-- 火山先生（Mr. Volcano）· 炎属性 · 炎族 · 5 星 · 攻 2100 / 守 1300 · 通常怪兽 · 密码 31477025 -/
def mrVolcano : Card :=
  { name := "火山先生", kind := .monster { level := 5, atk := 2100, dfn := 1300 } }

/-- 缪斯天使（Muse-A）· 光属性 · 天使族 · 3 星 · 攻 850 / 守 900 · 通常怪兽 · 密码 69992868 -/
def museA : Card :=
  { name := "缪斯天使", kind := .monster { level := 3, atk := 850, dfn := 900 } }

/-- 蘑菇人（Mushroom Man）· 地属性 · 植物族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 14181608 -/
def mushroomMan : Card :=
  { name := "蘑菇人", kind := .monster { level := 2, atk := 800, dfn := 600 } }

/-- 谜之手（Mystery Hand）· 暗属性 · 恶魔族 · 2 星 · 攻 500 / 守 500 · 通常怪兽 · 密码 62793020 -/
def mysteryHand : Card :=
  { name := "谜之手", kind := .monster { level := 2, atk := 500, dfn := 500 } }

/-- 幻壳龙（Mystery Shell Dragon）· 暗属性 · 幻龙族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 18108166 -/
def mysteryShellDragon : Card :=
  { name := "幻壳龙", kind := .monster { level := 4, atk := 2000, dfn := 0 } }

/-- 狂战士（Mystic Clown）· 暗属性 · 恶魔族 · 4 星 · 攻 1500 / 守 1000 · 通常怪兽 · 密码 47060154 -/
def mysticClown : Card :=
  { name := "狂战士", kind := .monster { level := 4, atk := 1500, dfn := 1000 } }

/-- 人马兽（Mystic Horseman）· 地属性 · 兽族 · 4 星 · 攻 1300 / 守 1550 · 通常怪兽 · 密码 68516705 -/
def mysticHorseman : Card :=
  { name := "人马兽", kind := .monster { level := 4, atk := 1300, dfn := 1550 } }

/-- 神圣之锁（Mystical Capture Chain）· 光属性 · 天使族 · 2 星 · 攻 700 / 守 700 · 通常怪兽 · 密码 63515678 -/
def mysticalCaptureChain : Card :=
  { name := "神圣之锁", kind := .monster { level := 2, atk := 700, dfn := 700 } }

/-- 圣精灵（Mystical Elf）· 光属性 · 魔法师族 · 4 星 · 攻 800 / 守 2000 · 通常怪兽 · 密码 15025844 -/
def mysticalElf : Card :=
  { name := "圣精灵", kind := .monster { level := 4, atk := 800, dfn := 2000 } }

/-- 催眠羊（Mystical Sheep #2）· 地属性 · 兽族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 83464209 -/
def mysticalSheep2 : Card :=
  { name := "催眠羊", kind := .monster { level := 3, atk := 800, dfn := 1000 } }

/-- 神圣球体（Mystical Shine Ball）· 光属性 · 天使族 · 2 星 · 攻 500 / 守 500 · 通常怪兽 · 密码 39552864 -/
def mysticalShineBall : Card :=
  { name := "神圣球体", kind := .monster { level := 2, atk := 500, dfn := 500 } }

/-- 猎头魔人（Neck Hunter）· 暗属性 · 恶魔族 · 6 星 · 攻 1750 / 守 1900 · 通常怪兽 · 密码 70084224 -/
def neckHunter : Card :=
  { name := "猎头魔人", kind := .monster { level := 6, atk := 1750, dfn := 1900 } }

/-- 时间魔人 独眼死灵师（Necrolancer the Time-lord）· 暗属性 · 魔法师族 · 3 星 · 攻 800 / 守 900 · 通常怪兽 · 密码 61454890 -/
def necrolancerTheTimeLord : Card :=
  { name := "时间魔人 独眼死灵师", kind := .monster { level := 3, atk := 800, dfn := 900 } }

/-- 猫妖精（Nekogal #1）· 地属性 · 兽族 · 3 星 · 攻 1100 / 守 900 · 通常怪兽 · 密码 1761063 -/
def nekogal1 : Card :=
  { name := "猫妖精", kind := .monster { level := 3, atk := 1100, dfn := 900 } }

/-- 猫女郎（Nekogal #2）· 地属性 · 兽战士族 · 6 星 · 攻 1900 / 守 2000 · 通常怪兽 · 密码 43352213 -/
def nekogal2 : Card :=
  { name := "猫女郎", kind := .monster { level := 6, atk := 1900, dfn := 2000 } }

/-- 睡眠之子（Nemuriko）· 暗属性 · 魔法师族 · 3 星 · 攻 800 / 守 700 · 通常怪兽 · 密码 90963488 -/
def nemuriko : Card :=
  { name := "睡眠之子", kind := .monster { level := 3, atk := 800, dfn := 700 } }

/-- 新水魔道士（Neo Aqua Madoor）· 水属性 · 魔法师族 · 6 星 · 攻 1200 / 守 3000 · 通常怪兽 · 密码 49563947 -/
def neoAquaMadoor : Card :=
  { name := "新水魔道士", kind := .monster { level := 6, atk := 1200, dfn := 3000 } }

/-- 新虫（Neo Bug）· 地属性 · 昆虫族 · 4 星 · 攻 1800 / 守 1700 · 通常怪兽 · 密码 16587243 -/
def neoBug : Card :=
  { name := "新虫", kind := .monster { level := 4, atk := 1800, dfn := 1700 } }

/-- 魔法剑士 尼奥（Neo the Magic Swordsman）· 光属性 · 魔法师族 · 4 星 · 攻 1700 / 守 1000 · 通常怪兽 · 密码 50930991 -/
def neoTheMagicSwordsman : Card :=
  { name := "魔法剑士 尼奥", kind := .monster { level := 4, atk := 1700, dfn := 1000 } }

/-- 蜥蜴骑士（Night Lizard）· 水属性 · 水族 · 4 星 · 攻 1150 / 守 1300 · 通常怪兽 · 密码 78402798 -/
def nightLizard : Card :=
  { name := "蜥蜴骑士", kind := .monster { level := 4, atk := 1150, dfn := 1300 } }

/-- 梦魇蝎（Nightmare Scorpion）· 地属性 · 昆虫族 · 3 星 · 攻 900 / 守 800 · 通常怪兽 · 密码 88643173 -/
def nightmareScorpion : Card :=
  { name := "梦魇蝎", kind := .monster { level := 3, atk := 900, dfn := 800 } }

/-- 忍犬 奇狗（Nin-Ken Dog）· 风属性 · 兽战士族 · 4 星 · 攻 1800 / 守 1000 · 通常怪兽 · 密码 11987744 -/
def ninKenDog : Card :=
  { name := "忍犬 奇狗", kind := .monster { level := 4, atk := 1800, dfn := 1000 } }

/-- 胖鸡（Niwatori）· 地属性 · 鸟兽族 · 3 星 · 攻 900 / 守 800 · 通常怪兽 · 密码 7805359 -/
def niwatori : Card :=
  { name := "胖鸡", kind := .monster { level := 3, atk := 900, dfn := 800 } }

/-- 圣骑士 阿托利斯（Noble Knight Artorigus）· 光属性 · 战士族 · 4 星 · 攻 1800 / 守 1800 · 通常怪兽 · 密码 92125819 -/
def nobleKnightArtorigus : Card :=
  { name := "圣骑士 阿托利斯", kind := .monster { level := 4, atk := 1800, dfn := 1800 } }

/-- 邪恶老鼠（Obese Marmot of Nefariousness）· 地属性 · 兽族 · 3 星 · 攻 750 / 守 800 · 通常怪兽 · 密码 56713552 -/
def obeseMarmotOfNefariousness : Card :=
  { name := "邪恶老鼠", kind := .monster { level := 3, atk := 750, dfn := 800 } }

/-- 章鱼怪（Octoberser）· 水属性 · 水族 · 5 星 · 攻 1600 / 守 1400 · 通常怪兽 · 密码 74637266 -/
def octoberser : Card :=
  { name := "章鱼怪", kind := .monster { level := 5, atk := 1600, dfn := 1400 } }

/-- 耳天使（Ocubeam）· 光属性 · 天使族 · 5 星 · 攻 1550 / 守 1650 · 通常怪兽 · 密码 86088138 -/
def ocubeam : Card :=
  { name := "耳天使", kind := .monster { level := 5, atk := 1550, dfn := 1650 } }

/-- 黑影之鬼王（Ogre of the Black Shadow）· 地属性 · 兽战士族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 45121025 -/
def ogreOfTheBlackShadow : Card :=
  { name := "黑影之鬼王", kind := .monster { level := 4, atk := 1200, dfn := 1400 } }

/-- 扰乱·黑（Ojama Black）· 光属性 · 兽族 · 2 星 · 攻 0 / 守 1000 · 通常怪兽 · 密码 79335209 -/
def ojamaBlack : Card :=
  { name := "扰乱·黑", kind := .monster { level := 2, atk := 0, dfn := 1000 } }

/-- 扰乱·绿（Ojama Green）· 光属性 · 兽族 · 2 星 · 攻 0 / 守 1000 · 通常怪兽 · 密码 12482652 -/
def ojamaGreen : Card :=
  { name := "扰乱·绿", kind := .monster { level := 2, atk := 0, dfn := 1000 } }

/-- 扰乱·黄（Ojama Yellow）· 光属性 · 兽族 · 2 星 · 攻 0 / 守 1000 · 通常怪兽 · 密码 42941100 -/
def ojamaYellow : Card :=
  { name := "扰乱·黄", kind := .monster { level := 2, atk := 0, dfn := 1000 } }

/-- 狩魂者（One Who Hunts Souls）· 地属性 · 兽战士族 · 4 星 · 攻 1100 / 守 1000 · 通常怪兽 · 密码 3606209 -/
def oneWhoHuntsSouls : Card :=
  { name := "狩魂者", kind := .monster { level := 4, atk := 1100, dfn := 1000 } }

/-- 独眼盾龙（One-Eyed Shield Dragon）· 风属性 · 龙族 · 3 星 · 攻 700 / 守 1300 · 通常怪兽 · 密码 33064647 -/
def oneEyedShieldDragon : Card :=
  { name := "独眼盾龙", kind := .monster { level := 3, atk := 700, dfn := 1300 } }

/-- 鬼坦克T-34（Oni Tank T-34）· 地属性 · 机械族 · 4 星 · 攻 1400 / 守 1700 · 通常怪兽 · 密码 66927994 -/
def oniTankT34 : Card :=
  { name := "鬼坦克T-34", kind := .monster { level := 4, atk := 1400, dfn := 1700 } }

/-- 受弹压的民众（Oppressed People）· 水属性 · 水族 · 1 星 · 攻 400 / 守 2000 · 通常怪兽 · 密码 58538870 -/
def oppressedPeople : Card :=
  { name := "受弹压的民众", kind := .monster { level := 1, atk := 400, dfn := 2000 } }

/-- 红色独眼巨人（Opticlops）· 暗属性 · 恶魔族 · 4 星 · 攻 1800 / 守 1700 · 通常怪兽 · 密码 14531242 -/
def opticlops : Card :=
  { name := "红色独眼巨人", kind := .monster { level := 4, atk := 1800, dfn := 1700 } }

/-- 战神 奥利安（Orion the Battle King）· 光属性 · 天使族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 2971090 -/
def orionTheBattleKing : Card :=
  { name := "战神 奥利安", kind := .monster { level := 5, atk := 1800, dfn := 1500 } }

/-- 电波英雄（Oscillo Hero）· 地属性 · 战士族 · 3 星 · 攻 1250 / 守 700 · 通常怪兽 · 密码 82065276 -/
def oscilloHero : Card :=
  { name := "电波英雄", kind := .monster { level := 3, atk := 1250, dfn := 700 } }

/-- 机关炮装甲车（Overdrive）· 地属性 · 机械族 · 4 星 · 攻 1600 / 守 1500 · 通常怪兽 · 密码 2311603 -/
def overdrive : Card :=
  { name := "机关炮装甲车", kind := .monster { level := 4, atk := 1600, dfn := 1500 } }

/-- PSY骨架驱动者（PSY-Frame Driver）· 光属性 · 念动力族 · 6 星 · 攻 2500 / 守 0 · 通常怪兽 · 密码 49036338 -/
def pSYFrameDriver : Card :=
  { name := "PSY骨架驱动者", kind := .monster { level := 6, atk := 2500, dfn := 0 } }

/-- 苍白兽（Pale Beast）· 地属性 · 兽族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 21263083 -/
def paleBeast : Card :=
  { name := "苍白兽", kind := .monster { level := 4, atk := 1500, dfn := 1200 } }

/-- 鹦鹉龙（Parrot Dragon）· 风属性 · 龙族 · 5 星 · 攻 2000 / 守 1300 · 通常怪兽 · 密码 62762898 -/
def parrotDragon : Card :=
  { name := "鹦鹉龙", kind := .monster { level := 5, atk := 2000, dfn := 1300 } }

/-- 孔雀（Peacock）· 风属性 · 鸟兽族 · 5 星 · 攻 1700 / 守 1500 · 通常怪兽 · 密码 20624263 -/
def peacock : Card :=
  { name := "孔雀", kind := .monster { level := 5, atk := 1700, dfn := 1500 } }

/-- 单摆刃拷问机械（Pendulum Machine）· 暗属性 · 机械族 · 6 星 · 攻 1750 / 守 2000 · 通常怪兽 · 密码 24433920 -/
def pendulumMachine : Card :=
  { name := "单摆刃拷问机械", kind := .monster { level := 6, atk := 1750, dfn := 2000 } }

/-- 流离的饥民（People Running About）· 炎属性 · 炎族 · 2 星 · 攻 600 / 守 600 · 通常怪兽 · 密码 12143771 -/
def peopleRunningAbout : Card :=
  { name := "流离的饥民", kind := .monster { level := 2, atk := 600, dfn := 600 } }

/-- 吟幽狮神 佩桑塔（Pesanta the Titan of Troubadours）· 暗属性 · 幻想魔族 · 8 星 · 攻 2500 / 守 2500 · 通常怪兽 · 密码 66429798 -/
def pesantaTheTitanOfTroubadours : Card :=
  { name := "吟幽狮神 佩桑塔", kind := .monster { level := 8, atk := 2500, dfn := 2500 } }

/-- 小天使（Petit Angel）· 光属性 · 天使族 · 3 星 · 攻 600 / 守 900 · 通常怪兽 · 密码 38142739 -/
def petitAngel : Card :=
  { name := "小天使", kind := .monster { level := 3, atk := 600, dfn := 900 } }

/-- 小龙（Petit Dragon）· 风属性 · 龙族 · 2 星 · 攻 600 / 守 700 · 通常怪兽 · 密码 75356564 -/
def petitDragon : Card :=
  { name := "小龙", kind := .monster { level := 2, atk := 600, dfn := 700 } }

/-- 飞蛾宝宝（Petit Moth）· 地属性 · 昆虫族 · 1 星 · 攻 300 / 守 200 · 通常怪兽 · 密码 58192742 -/
def petitMoth : Card :=
  { name := "飞蛾宝宝", kind := .monster { level := 1, atk := 300, dfn := 200 } }

/-- 幻煌龙 螺旋（Phantasm Spiral Dragon）· 水属性 · 幻龙族 · 8 星 · 攻 2900 / 守 2900 · 通常怪兽 · 密码 56649609 -/
def phantasmSpiralDragon : Card :=
  { name := "幻煌龙 螺旋", kind := .monster { level := 8, atk := 2900, dfn := 2900 } }

/-- 萨塔那（Phantom Dewan）· 暗属性 · 魔法师族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 77603950 -/
def phantomDewan : Card :=
  { name := "萨塔那", kind := .monster { level := 2, atk := 700, dfn := 600 } }

/-- 幽灵（Phantom Ghost）· 暗属性 · 不死族 · 2 星 · 攻 600 / 守 800 · 通常怪兽 · 密码 61201220 -/
def phantomGhost : Card :=
  { name := "幽灵", kind := .monster { level := 2, atk := 600, dfn := 800 } }

/-- 幻之狮鹫（Phantom Gryphon）· 风属性 · 鸟兽族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 74852097 -/
def phantomGryphon : Card :=
  { name := "幻之狮鹫", kind := .monster { level := 4, atk := 2000, dfn := 0 } }

/-- 法老的仆人（Pharaoh's Servant）· 暗属性 · 不死族 · 2 星 · 攻 900 / 守 0 · 通常怪兽 · 密码 52550973 -/
def pharaohsServant : Card :=
  { name := "法老的仆人", kind := .monster { level := 2, atk := 900, dfn := 0 } }

/-- 王家的守护者（Pharaonic Protector）· 地属性 · 不死族 · 2 星 · 攻 900 / 守 0 · 通常怪兽 · 密码 89959682 -/
def pharaonicProtector : Card :=
  { name := "王家的守护者", kind := .monster { level := 2, atk := 900, dfn := 0 } }

/-- 戏法壶（Pot the Trick）· 地属性 · 岩石族 · 2 星 · 攻 400 / 守 400 · 通常怪兽 · 密码 55567161 -/
def potTheTrick : Card :=
  { name := "戏法壶", kind := .monster { level := 2, atk := 400, dfn := 400 } }

/-- 薯薯与片片（Potato & Chips）· 地属性 · 植物族 · 2 星 · 攻 200 / 守 200 · 通常怪兽 · 密码 54112932 -/
def potatoChips : Card :=
  { name := "薯薯与片片", kind := .monster { level := 2, atk := 200, dfn := 200 } }

/-- 球骑士三人娘（Power Pro Knight Sisters）· 光属性 · 战士族 · 4 星 · 攻 1200 / 守 2400 · 通常怪兽 · 密码 68075840 -/
def powerProKnightSisters : Card :=
  { name := "球骑士三人娘", kind := .monster { level := 4, atk := 1200, dfn := 2400 } }

/-- 力量棒球女郎三姐妹（Power Pro Lady Sisters）· 风属性 · 鸟兽族 · 6 星 · 攻 1950 / 守 2100 · 通常怪兽 · 密码 49858495 -/
def powerProLadySisters : Card :=
  { name := "力量棒球女郎三姐妹", kind := .monster { level := 6, atk := 1950, dfn := 2100 } }

/-- 硬毛鼠（Prevent Rat）· 地属性 · 兽族 · 4 星 · 攻 500 / 守 2000 · 通常怪兽 · 密码 549481 -/
def preventRat : Card :=
  { name := "硬毛鼠", kind := .monster { level := 4, atk := 500, dfn := 2000 } }

/-- 棱镜人（Prisman）· 光属性 · 岩石族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 80234301 -/
def prisman : Card :=
  { name := "棱镜人", kind := .monster { level := 3, atk := 800, dfn := 1000 } }

/-- 王座守护者（Protector of the Throne）· 地属性 · 战士族 · 4 星 · 攻 800 / 守 1500 · 通常怪兽 · 密码 10071456 -/
def protectorOfTheThrone : Card :=
  { name := "王座守护者", kind := .monster { level := 4, atk := 800, dfn := 1500 } }

/-- 原型机灵（Protron）· 地属性 · 电子界族 · 1 星 · 攻 100 / 守 100 · 通常怪兽 · 密码 24154052 -/
def protron : Card :=
  { name := "原型机灵", kind := .monster { level := 1, atk := 100, dfn := 100 } }

/-- 念力河童（Psychic Kappa）· 水属性 · 水族 · 2 星 · 攻 400 / 守 1000 · 通常怪兽 · 密码 7892180 -/
def psychicKappa : Card :=
  { name := "念力河童", kind := .monster { level := 2, atk := 400, dfn := 1000 } }

/-- 女王鸟（Queen Bird）· 风属性 · 鸟兽族 · 5 星 · 攻 1200 / 守 2000 · 通常怪兽 · 密码 73081602 -/
def queenBird : Card :=
  { name := "女王鸟", kind := .monster { level := 5, atk := 1200, dfn := 2000 } }

/-- 红叶之女王（Queen of Autumn Leaves）· 地属性 · 植物族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 4179849 -/
def queenOfAutumnLeaves : Card :=
  { name := "红叶之女王", kind := .monster { level := 5, atk := 1800, dfn := 1500 } }

/-- 王后骑士（Queen's Knight）· 光属性 · 战士族 · 4 星 · 攻 1500 / 守 1600 · 通常怪兽 · 密码 25652259 -/
def queensKnight : Card :=
  { name := "王后骑士", kind := .monster { level := 4, atk := 1500, dfn := 1600 } }

/-- 兔龙（Rabidragon）· 光属性 · 龙族 · 8 星 · 攻 2950 / 守 2900 · 通常怪兽 · 密码 95788410 -/
def rabidragon : Card :=
  { name := "兔龙", kind := .monster { level := 8, atk := 2950, dfn := 2900 } }

/-- 彩虹人鱼（Rainbow Marine Mermaid）· 水属性 · 鱼族 · 5 星 · 攻 1550 / 守 1700 · 通常怪兽 · 密码 29402771 -/
def rainbowMarineMermaid : Card :=
  { name := "彩虹人鱼", kind := .monster { level := 5, atk := 1550, dfn := 1700 } }

/-- 北风与太阳（Ray & Temperature）· 光属性 · 天使族 · 3 星 · 攻 1000 / 守 1000 · 通常怪兽 · 密码 85309439 -/
def rayTemperature : Card :=
  { name := "北风与太阳", kind := .monster { level := 3, atk := 1000, dfn := 1000 } }

/-- 拉弓的人鱼（Red Archery Girl）· 水属性 · 水族 · 4 星 · 攻 1400 / 守 1500 · 通常怪兽 · 密码 65570596 -/
def redArcheryGirl : Card :=
  { name := "拉弓的人鱼", kind := .monster { level := 4, atk := 1400, dfn := 1500 } }

/-- 真红眼黑龙（Red-Eyes Black Dragon）· 暗属性 · 龙族 · 7 星 · 攻 2400 / 守 2000 · 通常怪兽 · 密码 74677422 -/
def redEyesBlackDragon : Card :=
  { name := "真红眼黑龙", kind := .monster { level := 7, atk := 2400, dfn := 2000 } }

/-- 暗黑界的番兵 兰治（Renge, Gatekeeper of Dark World）· 暗属性 · 恶魔族 · 4 星 · 攻 100 / 守 2100 · 通常怪兽 · 密码 60606759 -/
def rengeGatekeeperOfDarkWorld : Card :=
  { name := "暗黑界的番兵 兰治", kind := .monster { level := 4, atk := 100, dfn := 2100 } }

/-- 赤剑之莱蒙多斯（Rhaimundos of the Red Sword）· 地属性 · 战士族 · 4 星 · 攻 1200 / 守 1300 · 通常怪兽 · 密码 62403074 -/
def rhaimundosOfTheRedSword : Card :=
  { name := "赤剑之莱蒙多斯", kind := .monster { level := 4, atk := 1200, dfn := 1300 } }

/-- 被封印者的右腕（Right Arm of the Forbidden One）· 暗属性 · 魔法师族 · 1 星 · 攻 200 / 守 300 · 通常怪兽 · 密码 70903634 -/
def rightArmOfTheForbiddenOne : Card :=
  { name := "被封印者的右腕", kind := .monster { level := 1, atk := 200, dfn := 300 } }

/-- 被封印者的右足（Right Leg of the Forbidden One）· 暗属性 · 魔法师族 · 1 星 · 攻 200 / 守 300 · 通常怪兽 · 密码 8124921 -/
def rightLegOfTheForbiddenOne : Card :=
  { name := "被封印者的右足", kind := .monster { level := 1, atk := 200, dfn := 300 } }

/-- 稀有金属女郎（Robolady）· 地属性 · 机械族 · 3 星 · 攻 450 / 守 900 · 通常怪兽 · 密码 92421852 -/
def robolady : Card :=
  { name := "稀有金属女郎", kind := .monster { level := 3, atk := 450, dfn := 900 } }

/-- 机械军曹（Robotic Knight）· 炎属性 · 机械族 · 4 星 · 攻 1600 / 守 1800 · 通常怪兽 · 密码 44203504 -/
def roboticKnight : Card :=
  { name := "机械军曹", kind := .monster { level := 4, atk := 1600, dfn := 1800 } }

/-- 稀有金属战士（Roboyarou）· 地属性 · 机械族 · 3 星 · 攻 900 / 守 450 · 通常怪兽 · 密码 38916461 -/
def roboyarou : Card :=
  { name := "稀有金属战士", kind := .monster { level := 3, atk := 900, dfn := 450 } }

/-- 岩窟魔人（Rock Ogre Grotto #1）· 地属性 · 岩石族 · 3 星 · 攻 800 / 守 1200 · 通常怪兽 · 密码 68846917 -/
def rockOgreGrotto1 : Card :=
  { name := "岩窟魔人", kind := .monster { level := 3, atk := 800, dfn := 1200 } }

/-- 大地战士（Rock Ogre Grotto #2）· 地属性 · 岩石族 · 3 星 · 攻 700 / 守 1400 · 通常怪兽 · 密码 62193699 -/
def rockOgreGrotto2 : Card :=
  { name := "大地战士", kind := .monster { level := 3, atk := 700, dfn := 1400 } }

/-- 岩石之精灵（Rock Spirit）· 地属性 · 魔法师族 · 5 星 · 攻 1650 / 守 1900 · 通常怪兽 · 密码 82818645 -/
def rockSpirit : Card :=
  { name := "岩石之精灵", kind := .monster { level := 5, atk := 1650, dfn := 1900 } }

/-- 神圣人偶（Rogue Doll）· 光属性 · 魔法师族 · 4 星 · 攻 1600 / 守 1000 · 通常怪兽 · 密码 91939608 -/
def rogueDoll : Card :=
  { name := "神圣人偶", kind := .monster { level := 4, atk := 1600, dfn := 1000 } }

/-- 根潭鱼人（Root Water）· 水属性 · 鱼族 · 3 星 · 攻 900 / 守 800 · 通常怪兽 · 密码 39004808 -/
def rootWater : Card :=
  { name := "根潭鱼人", kind := .monster { level := 3, atk := 900, dfn := 800 } }

/-- 王家守卫（Royal Guard）· 地属性 · 机械族 · 6 星 · 攻 1900 / 守 2200 · 通常怪兽 · 密码 39239728 -/
def royalGuard : Card :=
  { name := "王家守卫", kind := .monster { level := 6, atk := 1900, dfn := 2200 } }

/-- 粗暴帝王（Rude Kaiser）· 地属性 · 兽战士族 · 5 星 · 攻 1800 / 守 1600 · 通常怪兽 · 密码 26378150 -/
def rudeKaiser : Card :=
  { name := "粗暴帝王", kind := .monster { level := 5, atk := 1800, dfn := 1600 } }

/-- 石像怪（Ryu-Kishin）· 暗属性 · 恶魔族 · 3 星 · 攻 1000 / 守 500 · 通常怪兽 · 密码 15303296 -/
def ryuKishin : Card :=
  { name := "石像怪", kind := .monster { level := 3, atk := 1000, dfn := 500 } }

/-- 强化石像怪（Ryu-Kishin Powered）· 暗属性 · 恶魔族 · 4 星 · 攻 1600 / 守 1200 · 通常怪兽 · 密码 24611934 -/
def ryuKishinPowered : Card :=
  { name := "强化石像怪", kind := .monster { level := 4, atk := 1600, dfn := 1200 } }

/-- 蛋龙（Ryu-Ran）· 炎属性 · 龙族 · 7 星 · 攻 2200 / 守 2600 · 通常怪兽 · 密码 2964201 -/
def ryuRan : Card :=
  { name := "蛋龙", kind := .monster { level := 7, atk := 2200, dfn := 2600 } }

/-- 剑角龙（Sabersaurus）· 地属性 · 恐龙族 · 4 星 · 攻 1900 / 守 500 · 通常怪兽 · 密码 37265642 -/
def sabersaurus : Card :=
  { name := "剑角龙", kind := .monster { level := 4, atk := 1900, dfn := 500 } }

/-- 暗道化师 扎奇（Saggi the Dark Clown）· 暗属性 · 魔法师族 · 3 星 · 攻 600 / 守 1500 · 通常怪兽 · 密码 66602787 -/
def saggiTheDarkClown : Card :=
  { name := "暗道化师 扎奇", kind := .monster { level := 3, atk := 600, dfn := 1500 } }

/-- 沙石怪（Sand Stone）· 地属性 · 岩石族 · 5 星 · 攻 1300 / 守 1600 · 通常怪兽 · 密码 73051941 -/
def sandStone : Card :=
  { name := "沙石怪", kind := .monster { level := 5, atk := 1300, dfn := 1600 } }

/-- 科学特殊兵（Science Soldier）· 暗属性 · 战士族 · 3 星 · 攻 800 / 守 800 · 通常怪兽 · 密码 67532912 -/
def scienceSoldier : Card :=
  { name := "科学特殊兵", kind := .monster { level := 3, atk := 800, dfn := 800 } }

/-- 深海切割手（Sea Kamen）· 水属性 · 水族 · 4 星 · 攻 1100 / 守 1300 · 通常怪兽 · 密码 71746462 -/
def seaKamen : Card :=
  { name := "深海切割手", kind := .monster { level := 4, atk := 1100, dfn := 1300 } }

/-- 海之龙王（Sea King Dragon）· 水属性 · 海龙族 · 6 星 · 攻 2000 / 守 1700 · 通常怪兽 · 密码 23659124 -/
def seaKingDragon : Card :=
  { name := "海之龙王", kind := .monster { level := 6, atk := 2000, dfn := 1700 } }

/-- 暗黑之海龙兵（Sea Serpent Warrior of Darkness）· 水属性 · 海龙族 · 4 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 42071342 -/
def seaSerpentWarriorOfDarkness : Card :=
  { name := "暗黑之海龙兵", kind := .monster { level := 4, atk := 1800, dfn := 1500 } }

/-- 封印师 明晴（Sealmaster Meisei）· 暗属性 · 魔法师族 · 3 星 · 攻 1100 / 守 900 · 通常怪兽 · 密码 2468169 -/
def sealmasterMeisei : Card :=
  { name := "封印师 明晴", kind := .monster { level := 3, atk := 1100, dfn := 900 } }

/-- 黑暗随从者（Sectarian of Secrets）· 暗属性 · 魔法师族 · 2 星 · 攻 700 / 守 500 · 通常怪兽 · 密码 15507080 -/
def sectarianOfSecrets : Card :=
  { name := "黑暗随从者", kind := .monster { level := 2, atk := 700, dfn := 500 } }

/-- 圣夜龙（Seiyaryu）· 光属性 · 龙族 · 7 星 · 攻 2500 / 守 2300 · 通常怪兽 · 密码 6740720 -/
def seiyaryu : Card :=
  { name := "圣夜龙", kind := .monster { level := 7, atk := 2500, dfn := 2300 } }

/-- 千年原人（Sengenjin）· 地属性 · 兽战士族 · 8 星 · 攻 2750 / 守 2500 · 通常怪兽 · 密码 76232340 -/
def sengenjin : Card :=
  { name := "千年原人", kind := .monster { level := 8, atk := 2750, dfn := 2500 } }

/-- 守卫海洋的战士（Sentinel of the Seas）· 水属性 · 水族 · 4 星 · 攻 1300 / 守 1000 · 通常怪兽 · 密码 85448931 -/
def sentinelOfTheSeas : Card :=
  { name := "守卫海洋的战士", kind := .monster { level := 4, atk := 1300, dfn := 1000 } }

/-- 恶魔蛇（Serpent Marauder）· 地属性 · 爬虫类族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 82742611 -/
def serpentMarauder : Card :=
  { name := "恶魔蛇", kind := .monster { level := 2, atk := 700, dfn := 600 } }

/-- 邪恶骑士龙（Serpent Night Dragon）· 暗属性 · 龙族 · 7 星 · 攻 2350 / 守 2400 · 通常怪兽 · 密码 66516792 -/
def serpentNightDragon : Card :=
  { name := "邪恶骑士龙", kind := .monster { level := 7, atk := 2350, dfn := 2400 } }

/-- 地狱亡灵（Shadow Specter）· 暗属性 · 不死族 · 1 星 · 攻 500 / 守 200 · 通常怪兽 · 密码 40575313 -/
def shadowSpecter : Card :=
  { name := "地狱亡灵", kind := .monster { level := 1, atk := 500, dfn := 200 } }

/-- 形体抓取者（Shapesnatch）· 暗属性 · 机械族 · 5 星 · 攻 1200 / 守 1700 · 通常怪兽 · 密码 4035199 -/
def shapesnatch : Card :=
  { name := "形体抓取者", kind := .monster { level := 5, atk := 1200, dfn := 1700 } }

/-- 光辉深渊（Shining Abyss）· 光属性 · 天使族 · 4 星 · 攻 1600 / 守 1800 · 通常怪兽 · 密码 87303357 -/
def shiningAbyss : Card :=
  { name := "光辉深渊", kind := .monster { level := 4, atk := 1600, dfn := 1800 } }

/-- 友谊天使（Shining Friendship）· 光属性 · 天使族 · 4 星 · 攻 1300 / 守 1100 · 通常怪兽 · 密码 82085619 -/
def shiningFriendship : Card :=
  { name := "友谊天使", kind := .monster { level := 4, atk := 1300, dfn := 1100 } }

/-- G战队 黑亮（Shiny Black "C" Squadder）· 地属性 · 昆虫族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 4148264 -/
def shinyBlackCSquadder : Card :=
  { name := "G战队 黑亮", kind := .monster { level := 4, atk := 2000, dfn := 0 } }

/-- 铁铲粉碎机（Shovel Crusher）· 地属性 · 机械族 · 3 星 · 攻 900 / 守 1200 · 通常怪兽 · 密码 71950093 -/
def shovelCrusher : Card :=
  { name := "铁铲粉碎机", kind := .monster { level := 3, atk := 900, dfn := 1200 } }

/-- 银牙狼（Silver Fang）· 地属性 · 兽族 · 3 星 · 攻 1200 / 守 800 · 通常怪兽 · 密码 90357090 -/
def silverFang : Card :=
  { name := "银牙狼", kind := .monster { level := 3, atk := 1200, dfn := 800 } }

/-- 骨犬 小栗子（Skull Dog Marron）· 地属性 · 兽族 · 4 星 · 攻 1350 / 守 2000 · 通常怪兽 · 密码 86652646 -/
def skullDogMarron : Card :=
  { name := "骨犬 小栗子", kind := .monster { level := 4, atk := 1350, dfn := 2000 } }

/-- 海贼船 血骸骨号（Skull Mariner）· 水属性 · 战士族 · 4 星 · 攻 1600 / 守 900 · 通常怪兽 · 密码 5265750 -/
def skullMariner : Card :=
  { name := "海贼船 血骸骨号", kind := .monster { level := 4, atk := 1600, dfn := 900 } }

/-- 天空猎手（Skull Red Bird）· 风属性 · 鸟兽族 · 4 星 · 攻 1550 / 守 1200 · 通常怪兽 · 密码 10202894 -/
def skullRedBird : Card :=
  { name := "天空猎手", kind := .monster { level := 4, atk := 1550, dfn := 1200 } }

/-- 白骨（Skull Servant）· 暗属性 · 不死族 · 1 星 · 攻 300 / 守 200 · 通常怪兽 · 密码 32274490 -/
def skullServant : Card :=
  { name := "白骨", kind := .monster { level := 1, atk := 300, dfn := 200 } }

/-- 死亡潜行者（Skull Stalker）· 暗属性 · 战士族 · 3 星 · 攻 900 / 守 800 · 通常怪兽 · 密码 54844990 -/
def skullStalker : Card :=
  { name := "死亡潜行者", kind := .monster { level := 3, atk := 900, dfn := 800 } }

/-- 天空龙（Sky Dragon）· 风属性 · 龙族 · 6 星 · 攻 1900 / 守 1800 · 通常怪兽 · 密码 95288024 -/
def skyDragon : Card :=
  { name := "天空龙", kind := .monster { level := 6, atk := 1900, dfn := 1800 } }

/-- 鸟人（Sky Scout）· 风属性 · 鸟兽族 · 4 星 · 攻 1800 / 守 600 · 通常怪兽 · 密码 30532390 -/
def skyScout : Card :=
  { name := "鸟人", kind := .monster { level := 4, atk := 1800, dfn := 600 } }

/-- 睡狮子（Sleeping Lion）· 地属性 · 兽族 · 4 星 · 攻 700 / 守 1700 · 通常怪兽 · 密码 40200834 -/
def sleepingLion : Card :=
  { name := "睡狮子", kind := .monster { level := 4, atk := 700, dfn := 1700 } }

/-- 蛙形史莱姆（Slime Toad）· 水属性 · 水族 · 2 星 · 攻 700 / 守 500 · 通常怪兽 · 密码 68638985 -/
def slimeToad : Card :=
  { name := "蛙形史莱姆", kind := .monster { level := 2, atk := 700, dfn := 500 } }

/-- 角子老虎机AM-7（Slot Machine）· 暗属性 · 机械族 · 7 星 · 攻 2000 / 守 2300 · 通常怪兽 · 密码 3797883 -/
def slotMachine : Card :=
  { name := "角子老虎机AM-7", kind := .monster { level := 7, atk := 2000, dfn := 2300 } }

/-- 蛇椰树（Snakeyashi）· 地属性 · 植物族 · 4 星 · 攻 1000 / 守 1200 · 通常怪兽 · 密码 29802344 -/
def snakeyashi : Card :=
  { name := "蛇椰树", kind := .monster { level := 4, atk := 1000, dfn := 1200 } }

/-- 他者（Soitsu）· 风属性 · 天使族 · 3 星 · 攻 0 / 守 0 · 通常怪兽 · 密码 60246171 -/
def soitsu : Card :=
  { name := "他者", kind := .monster { level := 3, atk := 0, dfn := 0 } }

/-- 孤寂（Solitude）· 地属性 · 兽战士族 · 3 星 · 攻 1050 / 守 1000 · 通常怪兽 · 密码 84794011 -/
def solitude : Card :=
  { name := "孤寂", kind := .monster { level := 3, atk := 1050, dfn := 1000 } }

/-- 音速鸭（Sonic Duck）· 风属性 · 鸟兽族 · 3 星 · 攻 1700 / 守 700 · 通常怪兽 · 密码 84696266 -/
def sonicDuck : Card :=
  { name := "音速鸭", kind := .monster { level := 3, atk := 1700, dfn := 700 } }

/-- 音女（Sonic Maid）· 地属性 · 战士族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 38942059 -/
def sonicMaid : Card :=
  { name := "音女", kind := .monster { level := 3, atk := 1200, dfn := 900 } }

/-- 死亡巫师（Sorcerer of the Doomed）· 暗属性 · 魔法师族 · 4 星 · 攻 1450 / 守 1200 · 通常怪兽 · 密码 49218300 -/
def sorcererOfTheDoomed : Card :=
  { name := "死亡巫师", kind := .monster { level := 4, atk := 1450, dfn := 1200 } }

/-- 魂虎（Soul Tiger）· 地属性 · 兽族 · 4 星 · 攻 0 / 守 2100 · 通常怪兽 · 密码 15734813 -/
def soulTiger : Card :=
  { name := "魂虎", kind := .monster { level := 4, atk := 0, dfn := 2100 } }

/-- 食魂鱼（Souleater）· 地属性 · 鱼族 · 4 星 · 攻 1200 / 守 0 · 通常怪兽 · 密码 31242786 -/
def souleater : Card :=
  { name := "食魂鱼", kind := .monster { level := 4, atk := 1200, dfn := 0 } }

/-- 怨念集合体（Souls of the Forgotten）· 暗属性 · 恶魔族 · 2 星 · 攻 900 / 守 200 · 通常怪兽 · 密码 4920010 -/
def soulsOfTheForgotten : Card :=
  { name := "怨念集合体", kind := .monster { level := 2, atk := 900, dfn := 200 } }

/-- 太空翻车鱼（Space Mambo）· 水属性 · 鱼族 · 4 星 · 攻 1700 / 守 1000 · 通常怪兽 · 密码 36119641 -/
def spaceMambo : Card :=
  { name := "太空翻车鱼", kind := .monster { level := 4, atk := 1700, dfn := 1000 } }

/-- 蛇女郎（Spherous Lady）· 地属性 · 岩石族 · 3 星 · 攻 400 / 守 1400 · 通常怪兽 · 密码 52121290 -/
def spherousLady : Card :=
  { name := "蛇女郎", kind := .monster { level := 3, atk := 400, dfn := 1400 } }

/-- 尖刺海龙（Spike Seadra）· 水属性 · 海龙族 · 5 星 · 攻 1600 / 守 1300 · 通常怪兽 · 密码 85326399 -/
def spikeSeadra : Card :=
  { name := "尖刺海龙", kind := .monster { level := 5, atk := 1600, dfn := 1300 } }

/-- 尖钉头（Spikebot）· 暗属性 · 机械族 · 5 星 · 攻 1800 / 守 1700 · 通常怪兽 · 密码 87511987 -/
def spikebot : Card :=
  { name := "尖钉头", kind := .monster { level := 5, atk := 1800, dfn := 1700 } }

/-- 恶魔蜗牛（Spiked Snail）· 暗属性 · 昆虫族 · 3 星 · 攻 700 / 守 1300 · 通常怪兽 · 密码 98075147 -/
def spikedSnail : Card :=
  { name := "恶魔蜗牛", kind := .monster { level := 3, atk := 700, dfn := 1300 } }

/-- 螺旋龙（Spiral Serpent）· 水属性 · 海龙族 · 8 星 · 攻 2900 / 守 2900 · 通常怪兽 · 密码 32626733 -/
def spiralSerpent : Card :=
  { name := "螺旋龙", kind := .monster { level := 8, atk := 2900, dfn := 2900 } }

/-- 书之精灵 飞鹰主教（Spirit of the Books）· 风属性 · 鸟兽族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 14037717 -/
def spiritOfTheBooks : Card :=
  { name := "书之精灵 飞鹰主教", kind := .monster { level := 4, atk := 1400, dfn := 1200 } }

/-- 竖琴精灵（Spirit of the Harp）· 光属性 · 天使族 · 4 星 · 攻 800 / 守 2000 · 通常怪兽 · 密码 80770678 -/
def spiritOfTheHarp : Card :=
  { name := "竖琴精灵", kind := .monster { level := 4, atk := 800, dfn := 2000 } }

/-- 山之精灵（Spirit of the Mountain）· 地属性 · 魔法师族 · 5 星 · 攻 1300 / 守 1800 · 通常怪兽 · 密码 34690519 -/
def spiritOfTheMountain : Card :=
  { name := "山之精灵", kind := .monster { level := 5, atk := 1300, dfn := 1800 } }

/-- 风之精灵（Spirit of the Winds）· 风属性 · 魔法师族 · 5 星 · 攻 1700 / 守 1400 · 通常怪兽 · 密码 54615781 -/
def spiritOfTheWinds : Card :=
  { name := "风之精灵", kind := .monster { level := 5, atk := 1700, dfn := 1400 } }

/-- 隐密天使-摇篮镰天使（Stealth Angecradle）· 暗属性 · 天使族 · 8 星 · 攻 2700 / 守 2700 · 通常怪兽 · 密码 64413994 -/
def stealthAngecradle : Card :=
  { name := "隐密天使-摇篮镰天使", kind := .monster { level := 8, atk := 2700, dfn := 2700 } }

/-- 包烤蒸骑-B公牛枪炮（Steam Knight - BULLauncher）· 炎属性 · 兽战士族 · 4 星 · 攻 1800 / 守 200 · 通常怪兽 · 密码 98588427 -/
def steamKnightBULLauncher : Card :=
  { name := "包烤蒸骑-B公牛枪炮", kind := .monster { level := 4, atk := 1800, dfn := 200 } }

/-- 包烤蒸骑-汉堡排（Steam Knight - Hamburk）· 炎属性 · 战士族 · 8 星 · 攻 2500 / 守 200 · 通常怪兽 · 密码 23923758 -/
def steamKnightHamburk : Card :=
  { name := "包烤蒸骑-汉堡排", kind := .monster { level := 8, atk := 2500, dfn := 200 } }

/-- 钢铁巨神像（Steel Ogre Grotto #1）· 地属性 · 机械族 · 5 星 · 攻 1400 / 守 1800 · 通常怪兽 · 密码 29172562 -/
def steelOgreGrotto1 : Card :=
  { name := "钢铁巨神像", kind := .monster { level := 5, atk := 1400, dfn := 1800 } }

/-- 铁腕巨人（Steel Ogre Grotto #2）· 地属性 · 机械族 · 6 星 · 攻 1900 / 守 2200 · 通常怪兽 · 密码 90908427 -/
def steelOgreGrotto2 : Card :=
  { name := "铁腕巨人", kind := .monster { level := 6, atk := 1900, dfn := 2200 } }

/-- 退电之刺卫（Stinger the Electric Expeller）· 风属性 · 念动力族 · 3 星 · 攻 800 / 守 1000 · 调整 · 通常怪兽 · 密码 57649113 -/
def stingerTheElectricExpeller : Card :=
  { name := "退电之刺卫", kind := .monster { level := 3, atk := 800, dfn := 1000 } }

/-- 岩石犰狳（Stone Armadiller）· 地属性 · 岩石族 · 3 星 · 攻 800 / 守 1200 · 通常怪兽 · 密码 63432835 -/
def stoneArmadiller : Card :=
  { name := "岩石犰狳", kind := .monster { level := 3, atk := 800, dfn := 1200 } }

/-- 岩石龙（Stone Dragon）· 地属性 · 岩石族 · 7 星 · 攻 2000 / 守 2300 · 通常怪兽 · 密码 68171737 -/
def stoneDragon : Card :=
  { name := "岩石龙", kind := .monster { level := 7, atk := 2000, dfn := 2300 } }

/-- 岩石幽灵（Stone Ghost）· 地属性 · 岩石族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 72269672 -/
def stoneGhost : Card :=
  { name := "岩石幽灵", kind := .monster { level := 4, atk := 1200, dfn := 1000 } }

/-- 岩石巨人（Stone Ogre Grotto）· 地属性 · 岩石族 · 5 星 · 攻 1600 / 守 1500 · 通常怪兽 · 密码 15023985 -/
def stoneOgreGrotto : Card :=
  { name := "岩石巨人", kind := .monster { level := 5, atk := 1600, dfn := 1500 } }

/-- 食人玩偶（Stuffed Animal）· 地属性 · 战士族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 71068263 -/
def stuffedAnimal : Card :=
  { name := "食人玩偶", kind := .monster { level := 3, atk := 1200, dfn := 900 } }

/-- 女夜魔骑士（Succubus Knight）· 暗属性 · 战士族 · 5 星 · 攻 1650 / 守 1300 · 通常怪兽 · 密码 55291359 -/
def succubusKnight : Card :=
  { name := "女夜魔骑士", kind := .monster { level := 5, atk := 1650, dfn := 1300 } }

/-- 恶魔召唤（Summoned Skull）· 暗属性 · 恶魔族 · 6 星 · 攻 2500 / 守 1200 · 通常怪兽 · 密码 70781052 -/
def summonedSkull : Card :=
  { name := "恶魔召唤", kind := .monster { level := 6, atk := 2500, dfn := 1200 } }

/-- 圣种之地灵（Sunseed Genius Loci）· 地属性 · 植物族 · 1 星 · 攻 0 / 守 600 · 通常怪兽 · 密码 27520594 -/
def sunseedGeniusLoci : Card :=
  { name := "圣种之地灵", kind := .monster { level := 1, atk := 0, dfn := 600 } }

/-- 阴暗处的协力者（Supporter in the Shadows）· 地属性 · 战士族 · 3 星 · 攻 1000 / 守 1000 · 通常怪兽 · 密码 41422426 -/
def supporterInTheShadows : Card :=
  { name := "阴暗处的协力者", kind := .monster { level := 3, atk := 1000, dfn := 1000 } }

/-- 抑制压缩对撞员（Suppression Collider）· 暗属性 · 电子界族 · 8 星 · 攻 2800 / 守 2600 · 通常怪兽 · 密码 92176681 -/
def suppressionCollider : Card :=
  { name := "抑制压缩对撞员", kind := .monster { level := 8, atk := 2800, dfn := 2600 } }

/-- 剑龙（Sword Arm of Dragon）· 地属性 · 恐龙族 · 6 星 · 攻 1750 / 守 2030 · 通常怪兽 · 密码 13069066 -/
def swordArmOfDragon : Card :=
  { name := "剑龙", kind := .monster { level := 6, atk := 1750, dfn := 2030 } }

/-- 杀人机器（Sword Slasher）· 暗属性 · 机械族 · 5 星 · 攻 1450 / 守 1500 · 通常怪兽 · 密码 73911410 -/
def swordSlasher : Card :=
  { name := "杀人机器", kind := .monster { level := 5, atk := 1450, dfn := 1500 } }

/-- 地星剑士（Swordsman of Landstar）· 地属性 · 战士族 · 3 星 · 攻 500 / 守 1200 · 通常怪兽 · 密码 3573512 -/
def swordsmanOfLandstar : Card :=
  { name := "地星剑士", kind := .monster { level := 3, atk := 500, dfn := 1200 } }

/-- 复仇的潜行剑士（Swordstalker）· 暗属性 · 战士族 · 6 星 · 攻 2000 / 守 1600 · 通常怪兽 · 密码 50005633 -/
def swordstalker : Card :=
  { name := "复仇的潜行剑士", kind := .monster { level := 6, atk := 2000, dfn := 1600 } }

/-- 法兰克斯（Synchar）· 地属性 · 兽族 · 3 星 · 攻 800 / 守 900 · 通常怪兽 · 密码 75646173 -/
def synchar : Card :=
  { name := "法兰克斯", kind := .monster { level := 3, atk := 800, dfn := 900 } }

/-- 塔库利米诺斯（Takriminos）· 水属性 · 海龙族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 44073668 -/
def takriminos : Card :=
  { name := "塔库利米诺斯", kind := .monster { level := 4, atk := 1500, dfn := 1200 } }

/-- 橐蜚（Takuhee）· 风属性 · 鸟兽族 · 4 星 · 攻 1450 / 守 1000 · 通常怪兽 · 密码 3170832 -/
def takuhee : Card :=
  { name := "橐蜚", kind := .monster { level := 4, atk := 1450, dfn := 1000 } }

/-- 阴阳师 道（Tao the Chanter）· 地属性 · 魔法师族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 46247516 -/
def taoTheChanter : Card :=
  { name := "阴阳师 道", kind := .monster { level := 3, atk := 1200, dfn := 900 } }

/-- 海马兽（Tatsunootoshigo）· 地属性 · 兽族 · 5 星 · 攻 1350 / 守 1600 · 通常怪兽 · 密码 47922711 -/
def tatsunootoshigo : Card :=
  { name := "海马兽", kind := .monster { level := 5, atk := 1350, dfn := 1600 } }

/-- 骷髅寺院（Temple of Skulls）· 暗属性 · 不死族 · 4 星 · 攻 900 / 守 1300 · 通常怪兽 · 密码 732302 -/
def templeOfSkulls : Card :=
  { name := "骷髅寺院", kind := .monster { level := 4, atk := 900, dfn := 1300 } }

/-- 温柔天使（Tenderness）· 光属性 · 天使族 · 3 星 · 攻 700 / 守 1400 · 通常怪兽 · 密码 57935140 -/
def tenderness : Card :=
  { name := "温柔天使", kind := .monster { level := 3, atk := 700, dfn := 1400 } }

/-- 藤蔓植物（Tentacle Plant）· 水属性 · 植物族 · 2 星 · 攻 500 / 守 600 · 通常怪兽 · 密码 60715406 -/
def tentaclePlant : Card :=
  { name := "藤蔓植物", kind := .monster { level := 2, atk := 500, dfn := 600 } }

/-- 魔人 泰拉（Terra the Terrible）· 暗属性 · 恶魔族 · 4 星 · 攻 1200 / 守 1300 · 通常怪兽 · 密码 63308047 -/
def terraTheTerrible : Card :=
  { name := "魔人 泰拉", kind := .monster { level := 4, atk := 1200, dfn := 1300 } }

/-- 灭绝国王鲑（Terrorking Salmon）· 水属性 · 鱼族 · 5 星 · 攻 2400 / 守 1000 · 通常怪兽 · 密码 78060096 -/
def terrorkingSalmon : Card :=
  { name := "灭绝国王鲑", kind := .monster { level := 5, atk := 2400, dfn := 1000 } }

/-- 食命者（That Which Feeds on Life）· 暗属性 · 恶魔族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 52367652 -/
def thatWhichFeedsOnLife : Card :=
  { name := "食命者", kind := .monster { level := 4, atk := 1200, dfn := 1000 } }

/-- 第13人的埋葬者（The 13th Grave）· 暗属性 · 不死族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 32864 -/
def the13thGrave : Card :=
  { name := "第13人的埋葬者", kind := .monster { level := 3, atk := 1200, dfn := 900 } }

/-- 独眼白虎（The All-Seeing White Tiger）· 风属性 · 兽族 · 3 星 · 攻 1300 / 守 500 · 通常怪兽 · 密码 32269855 -/
def theAllSeeingWhiteTiger : Card :=
  { name := "独眼白虎", kind := .monster { level := 3, atk := 1300, dfn := 500 } }

/-- 魅惑的怪盗（The Bewitching Phantom Thief）· 暗属性 · 魔法师族 · 2 星 · 攻 700 / 守 700 · 通常怪兽 · 密码 24348204 -/
def theBewitchingPhantomThief : Card :=
  { name := "魅惑的怪盗", kind := .monster { level := 2, atk := 700, dfn := 700 } }

/-- 乌尔素姆之魔龙王（The Dark Dragon Lord of Ultum）· 地属性 · 龙族 · 8 星 · 攻 2000 / 守 2000 · 通常怪兽 · 密码 64537714 -/
def theDarkDragonLordOfUltum : Card :=
  { name := "乌尔素姆之魔龙王", kind := .monster { level := 8, atk := 2000, dfn := 2000 } }

/-- 洞穴的潜龙（The Dragon Dwelling in the Cave）· 风属性 · 龙族 · 4 星 · 攻 1300 / 守 2000 · 通常怪兽 · 密码 93346024 -/
def theDragonDwellingInTheCave : Card :=
  { name := "洞穴的潜龙", kind := .monster { level := 4, atk := 1300, dfn := 2000 } }

/-- 死亡之足（The Drdek）· 暗属性 · 恶魔族 · 3 星 · 攻 700 / 守 800 · 通常怪兽 · 密码 8944575 -/
def theDrdek : Card :=
  { name := "死亡之足", kind := .monster { level := 3, atk := 700, dfn := 800 } }

/-- 死灵伯爵（The Earl of Demise）· 暗属性 · 恶魔族 · 5 星 · 攻 2000 / 守 700 · 通常怪兽 · 密码 66989694 -/
def theEarlOfDemise : Card :=
  { name := "死灵伯爵", kind := .monster { level := 5, atk := 2000, dfn := 700 } }

/-- 愤怒的海王（The Furious Sea King）· 水属性 · 水族 · 3 星 · 攻 800 / 守 700 · 通常怪兽 · 密码 18710707 -/
def theFuriousSeaKing : Card :=
  { name := "愤怒的海王", kind := .monster { level := 3, atk := 800, dfn := 700 } }

/-- 梦魔的亡灵（The Gross Ghost of Fled Dreams）· 暗属性 · 恶魔族 · 4 星 · 攻 1300 / 守 1800 · 通常怪兽 · 密码 68049471 -/
def theGrossGhostOfFledDreams : Card :=
  { name := "梦魔的亡灵", kind := .monster { level := 4, atk := 1300, dfn := 1800 } }

/-- 魔导绅士-J（The Illusory Gentleman）· 暗属性 · 魔法师族 · 4 星 · 攻 1500 / 守 1600 · 通常怪兽 · 密码 83764996 -/
def theIllusoryGentleman : Card :=
  { name := "魔导绅士-J", kind := .monster { level := 4, atk := 1500, dfn := 1600 } }

/-- 审判之手（The Judgement Hand）· 地属性 · 战士族 · 3 星 · 攻 1400 / 守 700 · 通常怪兽 · 密码 28003512 -/
def theJudgementHand : Card :=
  { name := "审判之手", kind := .monster { level := 3, atk := 1400, dfn := 700 } }

/-- 泽塔次元的魔术王（The Magical King of Dimension Zeta）· 暗属性 · 魔法师族 · 4 星 · 攻 1600 / 守 1600 · 调整 · 通常怪兽 · 密码 42026772 -/
def theMagicalKingOfDimensionZeta : Card :=
  { name := "泽塔次元的魔术王", kind := .monster { level := 4, atk := 1600, dfn := 1600 } }

/-- 溶化的赤影（The Melting Red Shadow）· 水属性 · 水族 · 2 星 · 攻 500 / 守 700 · 通常怪兽 · 密码 98898173 -/
def theMeltingRedShadow : Card :=
  { name := "溶化的赤影", kind := .monster { level := 2, atk := 500, dfn := 700 } }

/-- 绘画中的潜藏者（The Portrait's Secret）· 地属性 · 恶魔族 · 4 星 · 攻 1200 / 守 1500 · 通常怪兽 · 密码 32541773 -/
def thePortraitsSecret : Card :=
  { name := "绘画中的潜藏者", kind := .monster { level := 4, atk := 1200, dfn := 1500 } }

/-- 司暗的影子（The Shadow Who Controls the Dark）· 暗属性 · 恶魔族 · 3 星 · 攻 800 / 守 700 · 通常怪兽 · 密码 63125616 -/
def theShadowWhoControlsTheDark : Card :=
  { name := "司暗的影子", kind := .monster { level := 3, atk := 800, dfn := 700 } }

/-- 美杜莎的亡灵（The Snake Hair）· 暗属性 · 不死族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 29491031 -/
def theSnakeHair : Card :=
  { name := "美杜莎的亡灵", kind := .monster { level := 4, atk := 1500, dfn := 1200 } }

/-- 复活节岛石像（The Statue of Easter Island）· 地属性 · 岩石族 · 4 星 · 攻 1100 / 守 1400 · 通常怪兽 · 密码 10262698 -/
def theStatueOfEasterIsland : Card :=
  { name := "复活节岛石像", kind := .monster { level := 4, atk := 1100, dfn := 1400 } }

/-- 泥浆潜居者（The Thing That Hides in the Mud）· 地属性 · 岩石族 · 4 星 · 攻 1200 / 守 1300 · 通常怪兽 · 密码 18180762 -/
def theThingThatHidesInTheMud : Card :=
  { name := "泥浆潜居者", kind := .monster { level := 4, atk := 1200, dfn := 1300 } }

/-- 彷徨的亡者（The Wandering Doomed）· 暗属性 · 不死族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 93788854 -/
def theWanderingDoomed : Card :=
  { name := "彷徨的亡者", kind := .monster { level := 2, atk := 800, dfn := 600 } }

/-- 千眼邪教神（Thousand-Eyes Idol）· 暗属性 · 魔法师族 · 1 星 · 攻 0 / 守 0 · 通常怪兽 · 密码 27125110 -/
def thousandEyesIdol : Card :=
  { name := "千眼邪教神", kind := .monster { level := 1, atk := 0, dfn := 0 } }

/-- 三头基多（Three-Headed Geedo）· 暗属性 · 恶魔族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 78423643 -/
def threeHeadedGeedo : Card :=
  { name := "三头基多", kind := .monster { level := 4, atk := 1200, dfn := 1400 } }

/-- 2人3脚僵尸（Three-Legged Zombies）· 暗属性 · 不死族 · 3 星 · 攻 1100 / 守 800 · 通常怪兽 · 密码 33734439 -/
def threeLeggedZombies : Card :=
  { name := "2人3脚僵尸", kind := .monster { level := 3, atk := 1100, dfn := 800 } }

/-- 雷电小子（Thunder Kid）· 风属性 · 雷族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 15510988 -/
def thunderKid : Card :=
  { name := "雷电小子", kind := .monster { level := 2, atk := 700, dfn := 600 } }

/-- 老虎斧战士（Tiger Axe）· 地属性 · 兽战士族 · 4 星 · 攻 1300 / 守 1100 · 通常怪兽 · 密码 49791927 -/
def tigerAxe : Card :=
  { name := "老虎斧战士", kind := .monster { level := 4, atk := 1300, dfn := 1100 } }

/-- 蛤蟆仙人（Toad Master）· 水属性 · 水族 · 3 星 · 攻 1000 / 守 1000 · 通常怪兽 · 密码 62671448 -/
def toadMaster : Card :=
  { name := "蛤蟆仙人", kind := .monster { level := 3, atk := 1000, dfn := 1000 } }

/-- 撞击兽（Togex）· 地属性 · 兽族 · 5 星 · 攻 1600 / 守 1800 · 通常怪兽 · 密码 33878931 -/
def togex : Card :=
  { name := "撞击兽", kind := .monster { level := 5, atk := 1600, dfn := 1800 } }

/-- 友伴恐龙（Tomozaurus）· 地属性 · 恐龙族 · 2 星 · 攻 500 / 守 400 · 通常怪兽 · 密码 46457856 -/
def tomozaurus : Card :=
  { name := "友伴恐龙", kind := .monster { level := 2, atk := 500, dfn := 400 } }

/-- 舌鱼（Tongyo）· 水属性 · 鱼族 · 4 星 · 攻 1350 / 守 800 · 通常怪兽 · 密码 69572024 -/
def tongyo : Card :=
  { name := "舌鱼", kind := .monster { level := 4, atk := 1350, dfn := 800 } }

/-- 卡通鳄鱼（Toon Alligator）· 水属性 · 爬虫类族 · 4 星 · 攻 800 / 守 1600 · 通常怪兽 · 密码 59383041 -/
def toonAlligator : Card :=
  { name := "卡通鳄鱼", kind := .monster { level := 4, atk := 800, dfn := 1600 } }

/-- 犀牛（Torike）· 地属性 · 兽族 · 3 星 · 攻 1200 / 守 600 · 通常怪兽 · 密码 80813021 -/
def torike : Card :=
  { name := "犀牛", kind := .monster { level := 3, atk := 1200, dfn := 600 } }

/-- 虎纹龙（Trakodon）· 地属性 · 恐龙族 · 3 星 · 攻 1300 / 守 800 · 通常怪兽 · 密码 42348802 -/
def trakodon : Card :=
  { name := "虎纹龙", kind := .monster { level := 3, atk := 1300, dfn := 800 } }

/-- 魔法剑士 特兰斯（Trance the Magic Swordsman）· 地属性 · 魔法师族 · 6 星 · 攻 2600 / 守 200 · 通常怪兽 · 密码 14214060 -/
def tranceTheMagicSwordsman : Card :=
  { name := "魔法剑士 特兰斯", kind := .monster { level := 6, atk := 2600, dfn := 200 } }

/-- 特伦特（Trent）· 地属性 · 植物族 · 5 星 · 攻 1500 / 守 1800 · 通常怪兽 · 密码 78780140 -/
def trent : Card :=
  { name := "特伦特", kind := .monster { level := 5, atk := 1500, dfn := 1800 } }

/-- 三角魔龙（Tri-Horned Dragon）· 暗属性 · 龙族 · 8 星 · 攻 2850 / 守 2350 · 通常怪兽 · 密码 39111158 -/
def triHornedDragon : Card :=
  { name := "三角魔龙", kind := .monster { level := 8, atk := 2850, dfn := 2350 } }

/-- 地狱的裁判（Trial of Nightmare）· 暗属性 · 恶魔族 · 4 星 · 攻 1300 / 守 900 · 通常怪兽 · 密码 77827521 -/
def trialOfNightmare : Card :=
  { name := "地狱的裁判", kind := .monster { level := 4, atk := 1300, dfn := 900 } }

/-- 地雷兽（Tripwire Beast）· 地属性 · 雷族 · 4 星 · 攻 1200 / 守 1300 · 通常怪兽 · 密码 45042329 -/
def tripwireBeast : Card :=
  { name := "地雷兽", kind := .monster { level := 4, atk := 1200, dfn := 1300 } }

/-- 调整战士（Tune Warrior）· 地属性 · 战士族 · 3 星 · 攻 1600 / 守 200 · 调整 · 通常怪兽 · 密码 74093656 -/
def tuneWarrior : Card :=
  { name := "调整战士", kind := .monster { level := 3, atk := 1600, dfn := 200 } }

/-- 龟鸟（Turtle Bird）· 水属性 · 水族 · 6 星 · 攻 1900 / 守 1700 · 通常怪兽 · 密码 72929454 -/
def turtleBird : Card :=
  { name := "龟鸟", kind := .monster { level := 6, atk := 1900, dfn := 1700 } }

/-- 龟狸（Turtle Raccoon）· 水属性 · 水族 · 3 星 · 攻 700 / 守 900 · 通常怪兽 · 密码 17441953 -/
def turtleRaccoon : Card :=
  { name := "龟狸", kind := .monster { level := 3, atk := 700, dfn := 900 } }

/-- 龟虎（Turtle Tiger）· 水属性 · 水族 · 4 星 · 攻 1000 / 守 1500 · 通常怪兽 · 密码 37313348 -/
def turtleTiger : Card :=
  { name := "龟虎", kind := .monster { level := 4, atk := 1000, dfn := 1500 } }

/-- 小水怪（Turu-Purun）· 水属性 · 水族 · 2 星 · 攻 450 / 守 500 · 通常怪兽 · 密码 59053232 -/
def turuPurun : Card :=
  { name := "小水怪", kind := .monster { level := 2, atk := 450, dfn := 500 } }

/-- 格洛斯（Twin Long Rods #1）· 水属性 · 水族 · 3 星 · 攻 900 / 守 700 · 通常怪兽 · 密码 60589682 -/
def twinLongRods1 : Card :=
  { name := "格洛斯", kind := .monster { level := 3, atk := 900, dfn := 700 } }

/-- 双尾（Twin Long Rods #2）· 水属性 · 水族 · 3 星 · 攻 850 / 守 700 · 通常怪兽 · 密码 29692206 -/
def twinLongRods2 : Card :=
  { name := "双尾", kind := .monster { level := 3, atk := 850, dfn := 700 } }

/-- 爆炎龙（Twin-Headed Fire Dragon）· 炎属性 · 炎族 · 6 星 · 攻 2200 / 守 1700 · 通常怪兽 · 密码 78984772 -/
def twinHeadedFireDragon : Card :=
  { name := "爆炎龙", kind := .monster { level := 6, atk := 2200, dfn := 1700 } }

/-- 双头恐龙王（Two-Headed King Rex）· 地属性 · 恐龙族 · 4 星 · 攻 1600 / 守 1200 · 通常怪兽 · 密码 94119974 -/
def twoHeadedKingRex : Card :=
  { name := "双头恐龙王", kind := .monster { level := 4, atk := 1600, dfn := 1200 } }

/-- 双口的暗之支配者（Two-Mouth Darkruler）· 地属性 · 恐龙族 · 3 星 · 攻 900 / 守 700 · 通常怪兽 · 密码 57305373 -/
def twoMouthDarkruler : Card :=
  { name := "双口的暗之支配者", kind := .monster { level := 3, atk := 900, dfn := 700 } }

/-- 大炮鸟（Tyhone）· 风属性 · 鸟兽族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 72842870 -/
def tyhone : Card :=
  { name := "大炮鸟", kind := .monster { level := 4, atk := 1200, dfn := 1400 } }

/-- 鲜红之龙（Tyhone #2）· 炎属性 · 龙族 · 6 星 · 攻 1700 / 守 1900 · 通常怪兽 · 密码 56789759 -/
def tyhone2 : Card :=
  { name := "鲜红之龙", kind := .monster { level := 6, atk := 1700, dfn := 1900 } }

/-- 单轮车人（Unicycular）· 地属性 · 机械族 · 1 星 · 攻 100 / 守 100 · 通常怪兽 · 密码 57308711 -/
def unicycular : Card :=
  { name := "单轮车人", kind := .monster { level := 1, atk := 100, dfn := 100 } }

/-- 团结的反抗军（United Resistance）· 风属性 · 雷族 · 3 星 · 攻 1000 / 守 400 · 通常怪兽 · 密码 85936485 -/
def unitedResistance : Card :=
  { name := "团结的反抗军", kind := .monster { level := 3, atk := 1000, dfn := 400 } }

/-- 恶之无名战士（Unknown Warrior of Fiend）· 暗属性 · 战士族 · 3 星 · 攻 1000 / 守 500 · 通常怪兽 · 密码 97360116 -/
def unknownWarriorOfFiend : Card :=
  { name := "恶之无名战士", kind := .monster { level := 3, atk := 1000, dfn := 500 } }

/-- 荒野盗龙（Uraby）· 地属性 · 恐龙族 · 4 星 · 攻 1500 / 守 800 · 通常怪兽 · 密码 1784619 -/
def uraby : Card :=
  { name := "荒野盗龙", kind := .monster { level := 4, atk := 1500, dfn := 800 } }

/-- 牛鬼（Ushi Oni）· 暗属性 · 恶魔族 · 6 星 · 攻 2150 / 守 1950 · 通常怪兽 · 密码 48649353 -/
def ushiOni : Card :=
  { name := "牛鬼", kind := .monster { level := 6, atk := 2150, dfn := 1950 } }

/-- V-喷气虎（V-Tiger Jet）· 光属性 · 机械族 · 4 星 · 攻 1600 / 守 1800 · 通常怪兽 · 密码 51638941 -/
def vTigerJet : Card :=
  { name := "V-喷气虎", kind := .monster { level := 4, atk := 1600, dfn := 1800 } }

/-- 蛇毒眼镜蛇（Venom Cobra）· 地属性 · 爬虫类族 · 4 星 · 攻 100 / 守 2000 · 通常怪兽 · 密码 22499463 -/
def venomCobra : Card :=
  { name := "蛇毒眼镜蛇", kind := .monster { level := 4, atk := 100, dfn := 2000 } }

/-- 暴雨怪（Violent Rain）· 水属性 · 水族 · 4 星 · 攻 1550 / 守 800 · 通常怪兽 · 密码 94042337 -/
def violentRain : Card :=
  { name := "暴雨怪", kind := .monster { level := 4, atk := 1550, dfn := 800 } }

/-- 女夜魔战士（Vishwar Randi）· 暗属性 · 战士族 · 3 星 · 攻 900 / 守 700 · 通常怪兽 · 密码 78556320 -/
def vishwarRandi : Card :=
  { name := "女夜魔战士", kind := .monster { level := 3, atk := 900, dfn := 700 } }

/-- 火山鼠（Volcanic Rat）· 炎属性 · 炎族 · 1 星 · 攻 500 / 守 500 · 通常怪兽 · 密码 33112041 -/
def volcanicRat : Card :=
  { name := "火山鼠", kind := .monster { level := 1, atk := 500, dfn := 500 } }

/-- 血腥魔兽人（Vorse Raider）· 暗属性 · 兽战士族 · 4 星 · 攻 1900 / 守 1200 · 通常怪兽 · 密码 14898066 -/
def vorseRaider : Card :=
  { name := "血腥魔兽人", kind := .monster { level := 4, atk := 1900, dfn := 1200 } }

/-- 战士 戴·格雷法（Warrior Dai Grepher）· 地属性 · 战士族 · 4 星 · 攻 1700 / 守 1600 · 通常怪兽 · 密码 75953262 -/
def warriorDaiGrepher : Card :=
  { name := "战士 戴·格雷法", kind := .monster { level := 4, atk := 1700, dfn := 1600 } }

/-- 杰拉的战士（Warrior of Zera）· 地属性 · 战士族 · 4 星 · 攻 1600 / 守 1600 · 通常怪兽 · 密码 66073051 -/
def warriorOfZera : Card :=
  { name := "杰拉的战士", kind := .monster { level := 4, atk := 1600, dfn := 1600 } }

/-- 水元素（Water Element）· 水属性 · 水族 · 3 星 · 攻 900 / 守 700 · 通常怪兽 · 密码 3732747 -/
def waterElement : Card :=
  { name := "水元素", kind := .monster { level := 3, atk := 900, dfn := 700 } }

/-- 水之少女（Water Girl）· 水属性 · 水族 · 4 星 · 攻 1250 / 守 1000 · 通常怪兽 · 密码 55014050 -/
def waterGirl : Card :=
  { name := "水之少女", kind := .monster { level := 4, atk := 1250, dfn := 1000 } }

/-- 水之魔导师（Water Magician）· 水属性 · 水族 · 4 星 · 攻 1400 / 守 1000 · 通常怪兽 · 密码 93343894 -/
def waterMagician : Card :=
  { name := "水之魔导师", kind := .monster { level := 4, atk := 1400, dfn := 1000 } }

/-- 水之舞女（Water Omotics）· 水属性 · 水族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 2483611 -/
def waterOmotics : Card :=
  { name := "水之舞女", kind := .monster { level := 4, atk := 1400, dfn := 1200 } }

/-- 水精灵（Water Spirit）· 水属性 · 水族 · 1 星 · 攻 400 / 守 1200 · 调整 · 通常怪兽 · 密码 487395 -/
def waterSpirit : Card :=
  { name := "水精灵", kind := .monster { level := 1, atk := 400, dfn := 1200 } }

/-- 温蒂妮（Waterdragon Fairy）· 水属性 · 水族 · 3 星 · 攻 1100 / 守 700 · 通常怪兽 · 密码 66836598 -/
def waterdragonFairy : Card :=
  { name := "温蒂妮", kind := .monster { level := 3, atk := 1100, dfn := 700 } }

/-- 电气尾龙（Wattaildragon）· 光属性 · 龙族 · 6 星 · 攻 2500 / 守 1000 · 通常怪兽 · 密码 87151205 -/
def wattaildragon : Card :=
  { name := "电气尾龙", kind := .monster { level := 6, atk := 2500, dfn := 1000 } }

/-- 电气小子（Wattkid）· 光属性 · 雷族 · 3 星 · 攻 1000 / 守 500 · 通常怪兽 · 密码 27324313 -/
def wattkid : Card :=
  { name := "电气小子", kind := .monster { level := 3, atk := 1000, dfn := 500 } }

/-- 气象控制员（Weather Control）· 光属性 · 天使族 · 2 星 · 攻 600 / 守 400 · 通常怪兽 · 密码 37243151 -/
def weatherControl : Card :=
  { name := "气象控制员", kind := .monster { level := 2, atk := 600, dfn := 400 } }

/-- 气象精灵（Wetha）· 水属性 · 水族 · 3 星 · 攻 1000 / 守 900 · 通常怪兽 · 密码 96643568 -/
def wetha : Card :=
  { name := "气象精灵", kind := .monster { level := 3, atk := 1000, dfn := 900 } }

/-- 鞭尾石像怪（Whiptail Crow）· 暗属性 · 恶魔族 · 4 星 · 攻 1650 / 守 1600 · 通常怪兽 · 密码 91996584 -/
def whiptailCrow : Card :=
  { name := "鞭尾石像怪", kind := .monster { level := 4, atk := 1650, dfn := 1600 } }

/-- 白海豚（White Dolphin）· 水属性 · 鱼族 · 2 星 · 攻 500 / 守 400 · 通常怪兽 · 密码 92409659 -/
def whiteDolphin : Card :=
  { name := "白海豚", kind := .monster { level := 2, atk := 500, dfn := 400 } }

/-- 白尘妖（White Duston）· 光属性 · 恶魔族 · 1 星 · 攻 0 / 守 1000 · 通常怪兽 · 密码 3557275 -/
def whiteDuston : Card :=
  { name := "白尘妖", kind := .monster { level := 1, atk := 0, dfn := 1000 } }

/-- 魔头邪龙（Wicked Dragon with the Ersatz Head）· 风属性 · 龙族 · 3 星 · 攻 900 / 守 900 · 通常怪兽 · 密码 2957055 -/
def wickedDragonWithTheErsatzHead : Card :=
  { name := "魔头邪龙", kind := .monster { level := 3, atk := 900, dfn := 900 } }

/-- 威尔米（Wilmee）· 地属性 · 兽族 · 4 星 · 攻 1000 / 守 1200 · 通常怪兽 · 密码 92391084 -/
def wilmee : Card :=
  { name := "威尔米", kind := .monster { level := 4, atk := 1000, dfn := 1200 } }

/-- 飞鹰（Wing Eagle）· 风属性 · 鸟兽族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 47319141 -/
def wingEagle : Card :=
  { name := "飞鹰", kind := .monster { level := 5, atk := 1800, dfn := 1500 } }

/-- 翼蛋精灵（Wing Egg Elf）· 光属性 · 天使族 · 3 星 · 攻 500 / 守 1300 · 通常怪兽 · 密码 98582704 -/
def wingEggElf : Card :=
  { name := "翼蛋精灵", kind := .monster { level := 3, atk := 500, dfn := 1300 } }

/-- 暗黑杀手（Winged Cleaver）· 地属性 · 昆虫族 · 2 星 · 攻 700 / 守 700 · 通常怪兽 · 密码 39175982 -/
def wingedCleaver : Card :=
  { name := "暗黑杀手", kind := .monster { level := 2, atk := 700, dfn := 700 } }

/-- 守城的翼龙（Winged Dragon, Guardian of the Fortress #1）· 风属性 · 龙族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 87796900 -/
def wingedDragonGuardianOfTheFortress1 : Card :=
  { name := "守城的翼龙", kind := .monster { level := 4, atk := 1400, dfn := 1200 } }

/-- 翼龙（Winged Dragon, Guardian of the Fortress #2）· 风属性 · 鸟兽族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 57405307 -/
def wingedDragonGuardianOfTheFortress2 : Card :=
  { name := "翼龙", kind := .monster { level := 4, atk := 1200, dfn := 1000 } }

/-- 诞生的天使（Winged Egg of New Life）· 光属性 · 天使族 · 5 星 · 攻 1400 / 守 1700 · 通常怪兽 · 密码 42418084 -/
def wingedEggOfNewLife : Card :=
  { name := "诞生的天使", kind := .monster { level := 5, atk := 1400, dfn := 1700 } }

/-- 邪炎之翼（Wings of Wicked Flame）· 炎属性 · 炎族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 92944626 -/
def wingsOfWickedFlame : Card :=
  { name := "邪炎之翼", kind := .monster { level := 2, atk := 700, dfn := 600 } }

/-- 织翼者（Wingweaver）· 光属性 · 天使族 · 7 星 · 攻 2750 / 守 2400 · 通常怪兽 · 密码 31447217 -/
def wingweaver : Card :=
  { name := "织翼者", kind := .monster { level := 7, atk := 2750, dfn := 2400 } }

/-- 魔人 死亡撒旦（Witty Phantom）· 暗属性 · 恶魔族 · 4 星 · 攻 1400 / 守 1300 · 通常怪兽 · 密码 36304921 -/
def wittyPhantom : Card :=
  { name := "魔人 死亡撒旦", kind := .monster { level := 4, atk := 1400, dfn := 1300 } }

/-- 狼（Wolf）· 地属性 · 兽族 · 3 星 · 攻 1200 / 守 800 · 通常怪兽 · 密码 49417509 -/
def wolf : Card :=
  { name := "狼", kind := .monster { level := 3, atk := 1200, dfn := 800 } }

/-- 贝奥武夫狼（Wolf Axwielder）· 地属性 · 兽战士族 · 4 星 · 攻 1650 / 守 1000 · 通常怪兽 · 密码 56369281 -/
def wolfAxwielder : Card :=
  { name := "贝奥武夫狼", kind := .monster { level := 4, atk := 1650, dfn := 1000 } }

/-- 木灵小丑（Wood Clown）· 地属性 · 战士族 · 3 星 · 攻 800 / 守 1200 · 通常怪兽 · 密码 17511156 -/
def woodClown : Card :=
  { name := "木灵小丑", kind := .monster { level := 3, atk := 800, dfn := 1200 } }

/-- 森之尸（Wood Remains）· 暗属性 · 不死族 · 3 星 · 攻 1000 / 守 900 · 通常怪兽 · 密码 17733394 -/
def woodRemains : Card :=
  { name := "森之尸", kind := .monster { level := 3, atk := 1000, dfn := 900 } }

/-- 人造木人18（Woodborg Inpachi）· 炎属性 · 机械族 · 5 星 · 攻 500 / 守 2500 · 通常怪兽 · 密码 35322812 -/
def woodborgInpachi : Card :=
  { name := "人造木人18", kind := .monster { level := 5, atk := 500, dfn := 2500 } }

/-- 鳞虫（Worm Drake）· 地属性 · 爬虫类族 · 4 星 · 攻 1400 / 守 1500 · 通常怪兽 · 密码 73216412 -/
def wormDrake : Card :=
  { name := "鳞虫", kind := .monster { level := 4, atk := 1400, dfn := 1500 } }

/-- 鱼战士（Wow Warrior）· 水属性 · 鱼族 · 4 星 · 攻 1250 / 守 900 · 通常怪兽 · 密码 69750536 -/
def wowWarrior : Card :=
  { name := "鱼战士", kind := .monster { level := 4, atk := 1250, dfn := 900 } }

/-- 阁楼上的妖怪（Wretched Ghost of the Attic）· 暗属性 · 恶魔族 · 2 星 · 攻 550 / 守 400 · 通常怪兽 · 密码 17238333 -/
def wretchedGhostOfTheAttic : Card :=
  { name := "阁楼上的妖怪", kind := .monster { level := 2, atk := 550, dfn := 400 } }

/-- X-首领加农（X-Head Cannon）· 光属性 · 机械族 · 4 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 62651957 -/
def xHeadCannon : Card :=
  { name := "X-首领加农", kind := .monster { level := 4, atk := 1800, dfn := 1500 } }

/-- X-剑士 安娜佩瑞拉（X-Saber Anu Piranha）· 地属性 · 战士族 · 4 星 · 攻 1800 / 守 1100 · 通常怪兽 · 密码 23115241 -/
def xSaberAnuPiranha : Card :=
  { name := "X-剑士 安娜佩瑞拉", kind := .monster { level := 4, atk := 1800, dfn := 1100 } }

/-- 切割机器人（Yaiba Robo）· 暗属性 · 机械族 · 4 星 · 攻 1000 / 守 1300 · 通常怪兽 · 密码 10315429 -/
def yaibaRobo : Card :=
  { name := "切割机器人", kind := .monster { level := 4, atk := 1000, dfn := 1300 } }

/-- 三头巨龙（Yamadron）· 炎属性 · 龙族 · 5 星 · 攻 1600 / 守 1800 · 通常怪兽 · 密码 70345785 -/
def yamadron : Card :=
  { name := "三头巨龙", kind := .monster { level := 5, atk := 1600, dfn := 1800 } }

/-- 八俣龙绘卷（Yamatano Dragon Scroll）· 风属性 · 龙族 · 2 星 · 攻 900 / 守 300 · 通常怪兽 · 密码 76704943 -/
def yamatanoDragonScroll : Card :=
  { name := "八俣龙绘卷", kind := .monster { level := 2, atk := 900, dfn := 300 } }

/-- 宝箱鬼（Yaranzo）· 暗属性 · 不死族 · 4 星 · 攻 1300 / 守 1500 · 通常怪兽 · 密码 71280811 -/
def yaranzo : Card :=
  { name := "宝箱鬼", kind := .monster { level := 4, atk := 1300, dfn := 1500 } }

/-- 椰树（Yashinoki）· 地属性 · 植物族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 41061625 -/
def yashinoki : Card :=
  { name := "椰树", kind := .monster { level := 2, atk := 800, dfn := 600 } }

/-- 尤蒙刚德（Yormungarde）· 地属性 · 爬虫类族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 17115745 -/
def yormungarde : Card :=
  { name := "尤蒙刚德", kind := .monster { level := 3, atk := 1200, dfn := 900 } }

/-- 铠武者 斩鬼（Zanki）· 地属性 · 战士族 · 5 星 · 攻 1500 / 守 1700 · 通常怪兽 · 密码 30090452 -/
def zanki : Card :=
  { name := "铠武者 斩鬼", kind := .monster { level := 5, atk := 1500, dfn := 1700 } }

/-- 龙虾怪（Zarigun）· 水属性 · 水族 · 2 星 · 攻 600 / 守 700 · 通常怪兽 · 密码 10598400 -/
def zarigun : Card :=
  { name := "龙虾怪", kind := .monster { level := 2, atk := 600, dfn := 700 } }

/-- 恶魔兽灵（Zoa）· 暗属性 · 恶魔族 · 7 星 · 攻 2600 / 守 1900 · 通常怪兽 · 密码 24311372 -/
def zoa : Card :=
  { name := "恶魔兽灵", kind := .monster { level := 7, atk := 2600, dfn := 1900 } }

/-- 僵尸男孩（Zombino）· 地属性 · 不死族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 14575467 -/
def zombino : Card :=
  { name := "僵尸男孩", kind := .monster { level := 4, atk := 2000, dfn := 0 } }

/-- 暗黑界的骑士 祖尔（Zure, Knight of Dark World）· 暗属性 · 恶魔族 · 4 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 7459013 -/
def zureKnightOfDarkWorld : Card :=
  { name := "暗黑界的骑士 祖尔", kind := .monster { level := 4, atk := 1800, dfn := 1500 } }

/-- 栗子球（Kuriboh）· 暗属性 · 恶魔族 · 1 星 · 攻 300 / 守 200 · 效果怪兽 · 密码 40640057 · 手坑

①：对方怪兽的攻击要让自己受到战斗伤害的伤害计算时，把这张卡从手卡丢弃才能发动。那次战斗发生的对自己的战斗伤害变成0。

During damage calculation, if your opponent's monster attacks (Quick Effect): You can discard this card; you take no battle damage from that battle. -/
def kuriboh : Card :=
  { name := "栗子球", kind := .monster { level := 1, atk := 300, dfn := 200, handTrap := some (.damageCalc, .noBattleDamage) } }

/-- 速攻稻草人（Swift Scarecrow）· 地属性 · 机械族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 18964575 · 手坑

①：对方回合的直接攻击宣言时，把这张卡从手卡丢弃才能发动。那次攻击无效。那之后，战斗阶段结束。

When an opponent's monster declares a direct attack (Quick Effect): You can discard this card; negate the attack, then end the Battle Phase. -/
def swiftScarecrow : Card :=
  { name := "速攻稻草人", kind := .monster { level := 1, atk := 0, dfn := 0, handTrap := some ((.attack true), (.negateAttack true .none)) } }

/-- 咬噬龙（Bitelon）· 水属性 · 爬虫类族 · 6 星 · 攻 2400 / 守 1000 · 效果怪兽 · 密码 44702857 · 贯穿

这张卡攻击守备表示怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def bitelon : Card :=
  { name := "咬噬龙", kind := .monster { level := 6, atk := 2400, dfn := 1000, piercing := true } }

/-- 暗黑三角怪鸟龙（Dark Driceratops）· 地属性 · 恐龙族 · 6 星 · 攻 2400 / 守 1500 · 效果怪兽 · 密码 65287621 · 贯穿

这张卡攻击守备表示的怪兽时，攻击力超出部分对对方造成战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage. -/
def darkDriceratops : Card :=
  { name := "暗黑三角怪鸟龙", kind := .monster { level := 6, atk := 2400, dfn := 1500, piercing := true } }

/-- 元素英雄 金刃侠（Elemental HERO Bladedge）· 地属性 · 战士族 · 7 星 · 攻 2600 / 守 1800 · 效果怪兽 · 密码 59793705 · 贯穿

①：这张卡向守备表示怪兽攻击的场合，给与对方为攻击力超过那个守备力的数值的战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage. -/
def elementalHEROBladedge : Card :=
  { name := "元素英雄 金刃侠", kind := .monster { level := 7, atk := 2600, dfn := 1800, piercing := true } }

/-- 守墓的长枪兵（Gravekeeper's Spear Soldier）· 暗属性 · 魔法师族 · 4 星 · 攻 1500 / 守 1000 · 效果怪兽 · 密码 63695531 · 贯穿

这张卡攻击守备表示的怪兽时，若这张卡的攻击力高于守备怪兽的守备力，则超过部分的数值对对方造成战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def gravekeepersSpearSoldier : Card :=
  { name := "守墓的长枪兵", kind := .monster { level := 4, atk := 1500, dfn := 1000, piercing := true } }

/-- 隼骑士（Hayabusa Knight）· 地属性 · 战士族 · 3 星 · 攻 1000 / 守 700 · 效果怪兽 · 密码 21015833 · 两次攻击

①：这张卡在同1次的战斗阶段中可以作2次攻击。

This card can make a second attack during each Battle Phase. -/
def hayabusaKnight : Card :=
  { name := "隼骑士", kind := .monster { level := 3, atk := 1000, dfn := 700, doubleAttack := true } }

/-- 人造人7号（Jinzo #7）· 暗属性 · 机械族 · 2 星 · 攻 500 / 守 400 · 效果怪兽 · 密码 32809211 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster can attack your opponent's Life Points directly. -/
def jinzo7 : Card :=
  { name := "人造人7号", kind := .monster { level := 2, atk := 500, dfn := 400, directAttack := true } }

/-- 枪兵龙人（Lancer Dragonute）· 暗属性 · 龙族 · 4 星 · 攻 1500 / 守 1800 · 效果怪兽 · 密码 11125718 · 贯穿

①：这张卡向守备表示怪兽攻击的场合，给与攻击力超过那个守备力的数值的战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def lancerDragonute : Card :=
  { name := "枪兵龙人", kind := .monster { level := 4, atk := 1500, dfn := 1800, piercing := true } }

/-- 长枪鳞虫（Lancer Lindwurm）· 风属性 · 龙族 · 4 星 · 攻 1800 / 守 1200 · 效果怪兽 · 密码 46272804 · 贯穿

①：这张卡向守备表示怪兽攻击的场合，给与攻击力超过那个守备力的数值的战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def lancerLindwurm : Card :=
  { name := "长枪鳞虫", kind := .monster { level := 4, atk := 1800, dfn := 1200, piercing := true } }

/-- 百足虫（Leghul）· 地属性 · 昆虫族 · 1 星 · 攻 300 / 守 350 · 效果怪兽 · 密码 12472242 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster may attack your opponent's Life Points directly. -/
def leghul : Card :=
  { name := "百足虫", kind := .monster { level := 1, atk := 300, dfn := 350, directAttack := true } }

/-- 猛进的剑角兽（Mad Sword Beast）· 地属性 · 恐龙族 · 4 星 · 攻 1400 / 守 1200 · 效果怪兽 · 密码 79870141 · 贯穿

攻击守备表示的怪兽时，这张卡的攻击力超过守备表示怪兽的守备力，对方受到这个超过的数值的战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage. -/
def madSwordBeast : Card :=
  { name := "猛进的剑角兽", kind := .monster { level := 4, atk := 1400, dfn := 1200, piercing := true } }

/-- 魔法灯（Mystic Lamp）· 暗属性 · 魔法师族 · 1 星 · 攻 400 / 守 300 · 效果怪兽 · 密码 98049915 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster can attack your opponent's Life Points directly. -/
def mysticLamp : Card :=
  { name := "魔法灯", kind := .monster { level := 1, atk := 400, dfn := 300, directAttack := true } }

/-- 梦魇马（Nightmare Horse）· 暗属性 · 不死族 · 2 星 · 攻 500 / 守 400 · 效果怪兽 · 密码 59290628 · 直接攻击

这张卡在对方场上存在怪兽的状态下也能对对方进行直接攻击。

This card can attack your opponent's Life Points directly even if there is a monster on your opponent's side of the field. -/
def nightmareHorse : Card :=
  { name := "梦魇马", kind := .monster { level := 2, atk := 500, dfn := 400, directAttack := true } }

/-- 巨口（Ooguchi）· 水属性 · 水族 · 1 星 · 攻 300 / 守 250 · 效果怪兽 · 密码 58861941 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster may attack your opponent's Life Points directly. -/
def ooguchi : Card :=
  { name := "巨口", kind := .monster { level := 1, atk := 300, dfn := 250, directAttack := true } }

/-- 幻兽 野角驼鹿（Phantom Beast Wild-Horn）· 地属性 · 兽战士族 · 4 星 · 攻 1700 / 守 0 · 效果怪兽 · 密码 7576264 · 贯穿

这张卡攻击守备表示怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage. -/
def phantomBeastWildHorn : Card :=
  { name := "幻兽 野角驼鹿", kind := .monster { level := 4, atk := 1700, dfn := 0, piercing := true } }

/-- 女王的影武者（Queen's Double）· 地属性 · 战士族 · 1 星 · 攻 350 / 守 300 · 效果怪兽 · 密码 5901497 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster may attack your opponent's Life Points directly. -/
def queensDouble : Card :=
  { name := "女王的影武者", kind := .monster { level := 1, atk := 350, dfn := 300, directAttack := true } }

/-- 彩虹花（Rainbow Flower）· 地属性 · 植物族 · 2 星 · 攻 400 / 守 500 · 效果怪兽 · 密码 21347810 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster may attack your opponent's Life Points directly. -/
def rainbowFlower : Card :=
  { name := "彩虹花", kind := .monster { level := 2, atk := 400, dfn := 500, directAttack := true } }

/-- 剑角甲虫（Saber Beetle）· 地属性 · 昆虫族 · 6 星 · 攻 2400 / 守 600 · 效果怪兽 · 密码 49645921 · 贯穿

这张卡攻击守备表示的怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

During battle between this attacking card and a Defense Position monster whose DEF is lower than the ATK of this card, inflict the difference as Battle Damage to your opponent. -/
def saberBeetle : Card :=
  { name := "剑角甲虫", kind := .monster { level := 6, atk := 2400, dfn := 600, piercing := true } }

/-- 异形的从者（Servant of Catabolism）· 光属性 · 水族 · 3 星 · 攻 700 / 守 500 · 效果怪兽 · 密码 2792265 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster may attack your opponent's Life Points directly. -/
def servantOfCatabolism : Card :=
  { name := "异形的从者", kind := .monster { level := 3, atk := 700, dfn := 500, directAttack := true } }

/-- 未知青蛙（Submarine Frog）· 水属性 · 水族 · 2 星 · 攻 1200 / 守 600 · 效果怪兽 · 密码 63948258 · 贯穿

这张卡向守备表示怪兽攻击时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

During battle between this attacking card and a Defense Position monster whose DEF is lower than the ATK of this card, inflict the difference as Battle Damage to your opponent. -/
def submarineFrog : Card :=
  { name := "未知青蛙", kind := .monster { level := 2, atk := 1200, dfn := 600, piercing := true } }

/-- 双头猛兽（Twinheaded Beast）· 炎属性 · 兽族 · 6 星 · 攻 1700 / 守 1900 · 效果怪兽 · 密码 82035781 · 两次攻击

①：这张卡在同1次的战斗阶段中可以作2次攻击。

This card can attack twice during the same Battle Phase. -/
def twinheadedBeast : Card :=
  { name := "双头猛兽", kind := .monster { level := 6, atk := 1700, dfn := 1900, doubleAttack := true } }

/-! ## 魔法 -/

/-- 一骑加势（Back-Up Rider）· 通常魔法 · 密码 68833958

①：以场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力直到回合结束时上升1500。

Target 1 face-up monster on the field; it gains 1500 ATK until the end of this turn. -/
def backUpRider : Card :=
  { name := "一骑加势", kind := .spell false (.pump 1500) }

/-- 蓝色药剂（Blue Medicine）· 通常魔法 · 密码 20871001

①：自己回复400基本分。

Increase your Life Points by 400 points. -/
def blueMedicine : Card :=
  { name := "蓝色药剂", kind := .spell false (.gainLP 400) }

/-- 月之书（Book of Moon）· 速攻魔法 · 密码 14087893

①：以场上1只表侧表示怪兽为对象才能发动。那只怪兽变成里侧守备表示。

Target 1 face-up monster on the field; change that target to face-down Defense Position. -/
def bookOfMoon : Card :=
  { name := "月之书", kind := .spell true .toFaceDown }

/-- 宇宙旋风（Cosmic Cyclone）· 速攻魔法 · 密码 8267140

①：支付1000基本分，以场上1张魔法·陷阱卡为对象才能发动。那张卡除外。

Pay 1000 LP, then target 1 Spell/Trap on the field; banish it. -/
def cosmicCyclone : Card :=
  { name := "宇宙旋风", kind := .spell true (.removeSpellTrap true) (.payLP 1000) }

/-- 黑洞（Dark Hole）· 通常魔法 · 密码 53129443

①：场上的怪兽全部破坏。

Destroy all monsters on the field. -/
def darkHole : Card :=
  { name := "黑洞", kind := .spell false (.destroyMonsters true true) }

/-- 治疗之神 迪安·凯特（Dian Keto the Cure Master）· 通常魔法 · 密码 84257639

①：自己回复1000基本分。

Increase your Life Points by 1000 points. -/
def dianKetoTheCureMaster : Card :=
  { name := "治疗之神 迪安·凯特", kind := .spell false (.gainLP 1000) }

/-- 火刑（Final Flame）· 通常魔法 · 密码 73134081

给与对方基本分600分的伤害。

Inflict 600 points of damage to your opponent's Life Points. -/
def finalFlame : Card :=
  { name := "火刑", kind := .spell false (.damage 600 0) }

/-- 哥布林的秘药（Goblin's Secret Remedy）· 通常魔法 · 密码 11868825

①：自己回复600基本分。

Increase your Life Points by 600 points. -/
def goblinsSecretRemedy : Card :=
  { name := "哥布林的秘药", kind := .spell false (.gainLP 600) }

/-- 鹰身女妖的羽毛扫（Harpie's Feather Duster）· 通常魔法 · 密码 18144506

①：对方场上的魔法·陷阱卡全部破坏。

Destroy all Spells and Traps your opponent controls. -/
def harpiesFeatherDuster : Card :=
  { name := "鹰身女妖的羽毛扫", kind := .spell false (.destroySpellTraps false true) }

/-- 大风暴（Heavy Storm）· 通常魔法 · 密码 19613556

①：场上的魔法·陷阱卡全部破坏。

Destroy all Spell and Trap Cards on the field. -/
def heavyStorm : Card :=
  { name := "大风暴", kind := .spell false (.destroySpellTraps true true) }

/-- 火球（Hinotama）· 通常魔法 · 密码 46130346

①：给与对方500伤害。

Inflict 500 damage to your opponent. -/
def hinotama : Card :=
  { name := "火球", kind := .spell false (.damage 500 0) }

/-- 死者苏生（Monster Reborn）· 通常魔法 · 密码 83764718

①：以自己或对方的墓地1只怪兽为对象才能发动。那只怪兽在自己场上特殊召唤。

Target 1 monster in either GY; Special Summon it. -/
def monsterReborn : Card :=
  { name := "死者苏生", kind := .spell false .reborn }

/-- 旋风（Mystical Space Typhoon）· 速攻魔法 · 密码 5318639

①：以场上1张魔法·陷阱卡为对象才能发动。那张卡破坏。

Target 1 Spell/Trap on the field; destroy that target. -/
def mysticalSpaceTyphoon : Card :=
  { name := "旋风", kind := .spell true (.removeSpellTrap false) }

/-- 昼夜的大火灾（Ookazi）· 通常魔法 · 密码 19523799

给与对方基本分800分伤害。

Inflict 800 damage to your opponent. -/
def ookazi : Card :=
  { name := "昼夜的大火灾", kind := .spell false (.damage 800 0) }

/-- 强欲之壶（Pot of Greed）· 通常魔法 · 密码 55144522

①：自己抽2张。

Draw 2 cards. -/
def potOfGreed : Card :=
  { name := "强欲之壶", kind := .spell false (.draw 2) }

/-- 雷击（Raigeki）· 通常魔法 · 密码 12580477

①：对方场上的怪兽全部破坏。

Destroy all monsters your opponent controls. -/
def raigeki : Card :=
  { name := "雷击", kind := .spell false (.destroyMonsters false true) }

/-- 雷鸣（Raimei）· 通常魔法 · 密码 56260110

对方受到300分的伤害。

Decrease your opponent's Life Points by 300 points. -/
def raimei : Card :=
  { name := "雷鸣", kind := .spell false (.damage 300 0) }

/-- 红色药剂（Red Medicine）· 通常魔法 · 密码 38199696

自己的基本分回复500。

Increase your Life Points by 500 points. -/
def redMedicine : Card :=
  { name := "红色药剂", kind := .spell false (.gainLP 500) }

/-- 突进（Rush Recklessly）· 速攻魔法 · 密码 70046172

①：以场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力直到回合结束时上升700。

Target 1 face-up monster on the field; it gains 700 ATK until the end of this turn. -/
def rushRecklessly : Card :=
  { name := "突进", kind := .spell true (.pump 700) }

/-- 天使的鲜血（Soul of the Pure）· 通常魔法 · 密码 47852924

自己回复800点的基本分。

Increase your Life Points by 800 points. -/
def soulOfThePure : Card :=
  { name := "天使的鲜血", kind := .spell false (.gainLP 800) }

/-- 火星（Sparks）· 通常魔法 · 密码 76103675

给与对方基本分200分伤害。

Inflict 200 points of damage to your opponent's Life Points. -/
def sparks : Card :=
  { name := "火星", kind := .spell false (.damage 200 0) }

/-- 『守备』封禁（Stop Defense）· 通常魔法 · 密码 63102017

①：以对方场上1只守备表示怪兽为对象才能发动。那只对方怪兽变成表侧攻击表示。

Target 1 Defense Position monster your opponent controls; change that target to Attack Position. -/
def stopDefense : Card :=
  { name := "『守备』封禁", kind := .spell false .toAttack }

/-- 火炎地狱（Tremendous Fire）· 通常魔法 · 密码 46918794

对方受到1000分的伤害，自己受到500分的伤害。

Inflict 1000 points of damage to your opponent's Life Points and 500 points of damage to your Life Points. -/
def tremendousFire : Card :=
  { name := "火炎地狱", kind := .spell false (.damage 1000 500) }

/-! ## 陷阱 -/

/-- 魔宫的贿赂（Dark Bribe）· 反击陷阱 · 密码 77538567

①：对方把魔法·陷阱卡发动时才能发动。那个发动无效并破坏。对方抽1张。

When your opponent activates a Spell/Trap Card: Your opponent draws 1 card, also negate the Spell/Trap activation, and if you do, destroy it. -/
def darkBribe : Card :=
  { name := "魔宫的贿赂", kind := .trap true .oppSpellTrap (.negateActivation true) }

/-- 邪恶防护罩 -暗黑之力-（Dark Mirror Force）· 通常陷阱 · 密码 20522190

对方怪兽的攻击宣言时才能发动。对方场上守备表示存在的怪兽全部从游戏中除外。

When an opponent's monster declares an attack: Banish all Defense Position monsters your opponent controls. -/
def darkMirrorForce : Card :=
  { name := "邪恶防护罩 -暗黑之力-", kind := .trap false (.attack false) (.massRemoval false true) }

/-- 次元幽闭（Dimensional Prison）· 通常陷阱 · 密码 70342110

对方怪兽的攻击宣言时，选择1只攻击怪兽才能发动。选择的攻击怪兽从游戏中除外。

When an opponent's monster declares an attack: Target that attacking monster; banish that target. -/
def dimensionalPrison : Card :=
  { name := "次元幽闭", kind := .trap false (.attack false) (.removeAttacker true 0) }

/-- 吸收盾（Draining Shield）· 通常陷阱 · 密码 43250041

①：对方怪兽的攻击宣言时，以1只攻击怪兽为对象才能发动。那只攻击怪兽的攻击无效，自己回复那只怪兽的攻击力数值的基本分。

If an opponent's monster declares an attack: Target the attacking monster; negate that attack, and if you do, gain LP equal to that target's ATK. -/
def drainingShield : Card :=
  { name := "吸收盾", kind := .trap false (.attack false) (.negateAttack false .heal) }

/-- 魔法筒（Magic Cylinder）· 通常陷阱 · 密码 62279055

①：对方怪兽的攻击宣言时，以1只攻击怪兽为对象才能发动。那只攻击怪兽的攻击无效，给与对方那个攻击力数值的伤害。

When an opponent's monster declares an attack: Target the attacking monster; negate the attack, and if you do, inflict damage to your opponent equal to its ATK. -/
def magicCylinder : Card :=
  { name := "魔法筒", kind := .trap false (.attack false) (.negateAttack false .damage) }

/-- 神圣防护罩 -反射镜力-（Mirror Force）· 通常陷阱 · 密码 44095762

①：对方怪兽的攻击宣言时才能发动。对方场上的攻击表示怪兽全部破坏。

When an opponent's monster declares an attack: Destroy all your opponent's Attack Position monsters. -/
def mirrorForce : Card :=
  { name := "神圣防护罩 -反射镜力-", kind := .trap false (.attack false) (.massRemoval true false) }

/-- 攻击无力化（Negate Attack）· 反击陷阱 · 密码 14315573

①：对方怪兽的攻击宣言时，以那1只攻击怪兽为对象才能发动。那次攻击无效。那之后，战斗阶段结束。

When an opponent's monster declares an attack: Target the attacking monster; negate the attack, then end the Battle Phase. -/
def negateAttack : Card :=
  { name := "攻击无力化", kind := .trap true (.attack false) (.negateAttack true .none) }

/-- 炸裂装甲（Sakuretsu Armor）· 通常陷阱 · 密码 56120475

①：对方怪兽的攻击宣言时，以1只攻击怪兽为对象才能发动。那只攻击怪兽破坏。

When an opponent's monster declares an attack: Target the attacking monster; destroy that target. -/
def sakuretsuArmor : Card :=
  { name := "炸裂装甲", kind := .trap false (.attack false) (.removeAttacker false 0) }

/-- 盗贼的七道具（Seven Tools of the Bandit）· 反击陷阱 · 密码 3819470

①：陷阱卡发动时，支付1000基本分才能发动。那个发动无效并破坏。

When a Trap Card is activated: Pay 1000 LP; negate the activation, and if you do, destroy it. -/
def sevenToolsOfTheBandit : Card :=
  { name := "盗贼的七道具", kind := .trap true .trapActivated (.negateActivation false) (.payLP 1000) }

/-- 威吓之咆哮（Threatening Roar）· 通常陷阱 · 密码 36361633

①：这个回合对方不能攻击宣言。

Your opponent cannot declare an attack this turn. -/
def threateningRoar : Card :=
  { name := "威吓之咆哮", kind := .trap false .free .noAttacks }

/-- 落穴（Trap Hole）· 通常陷阱 · 密码 4206964

①：对方对攻击力1000以上的怪兽的召唤·反转召唤成功时，以那1只怪兽为对象才能发动。那只攻击力1000以上的怪兽破坏。

When your opponent Normal or Flip Summons a monster with 1000 or more ATK: Target that monster; destroy that target. -/
def trapHole : Card :=
  { name := "落穴", kind := .trap false (.summon 1000) .destroySummoned }

/-- 毒蝎的陷阱（Trap of the Poisonous Scorpion）· 通常陷阱 · 密码 212652

①：对方怪兽的直接攻击宣言时才能发动。那只怪兽破坏。那之后，给与对方300伤害。

When an opponent's monster declares a direct attack: Destroy it, then inflict 300 damage to your opponent. -/
def trapOfThePoisonousScorpion : Card :=
  { name := "毒蝎的陷阱", kind := .trap false (.attack true) (.removeAttacker false 300) }

/-- 和睦的使者（Waboku）· 通常陷阱 · 密码 12607053

①：这个回合，自己怪兽不会被战斗破坏，自己受到的战斗伤害变成0。

You take no battle damage this turn. Your monsters cannot be destroyed by battle this turn. -/
def waboku : Card :=
  { name := "和睦的使者", kind := .trap false .free .waboku }

/-- 这个文件里的全部怪兽 -/
def monsters : List Card := [
  c30000YearWhiteTurtle,
  c7ColoredFish,
  absoluteKingMegaplunder,
  abyssFlower,
  acidCrawler,
  acrobatMonkey,
  airEater,
  aitsu,
  akakieisu,
  akihiron,
  alexandriteDragon,
  alienShocktrooper,
  alinsection,
  alligatorsSword,
  allyMind,
  allyOfJusticeClausolas,
  alphaTheMagnetWarrior,
  amazonOfTheSeas,
  amphibianBeast,
  ancientBrain,
  ancientElf,
  ancientJar,
  ancientLizardWarrior,
  ancientOneOfTheDeepForest,
  ancientSorcerer,
  ancientTool,
  ancientTreeOfEnlightenment,
  angelTrumpeter,
  anotherverseDragon,
  anotherverseGluttonia,
  anotherverseSolaria,
  anotherverseStratios,
  ansatsu,
  anthrosaurus,
  aquaMadoor,
  aquaSnake,
  archfiendMarmotOfNefariousness,
  archfiendMirror,
  archfiendSoldier,
  arlownay,
  armaKnight,
  armaill,
  armoredLizard,
  armoredRat,
  armoredStarfish,
  armoredZombie,
  atlanteanPikeman,
  axeRaider,
  bDragonJungleKing,
  babyDragon,
  baronOfTheFiendSword,
  barrelLily,
  barrelRock,
  basicInsect,
  bat,
  battleFootballer,
  battleOx,
  battleSteer,
  battleWarrior,
  beakedSnake,
  beanSoldier,
  beastOfTalwar,
  beautifulBeastTrainer,
  beautifulHeadhuntress,
  beaverWarrior,
  beckonedByTheWorldChalice,
  behegon,
  betaTheMagnetWarrior,
  bigInsect,
  bigKoala,
  bindingChain,
  bioPlant,
  bioMage,
  bitron,
  blackLusterSoldier,
  blacklandFireDragon,
  bladeSkater,
  blazingInpachi,
  blocker,
  blueEyedSilverZombie,
  blueEyesWhiteDragon,
  blueWingedCrown,
  bokoichiTheFreighteningCar,
  boltEscargot,
  boltPenguin,
  boneMouse,
  boneheimer,
  booKoo,
  bottomDweller,
  boulderTortoise,
  braveScizzar,
  briseTheLightningLampreyerOfLukunas,
  bunilla,
  burglar,
  candleOfFate,
  celticGuardian,
  chamberlainOfTheSixSamurai,
  changeSlime,
  charcoalInpachi,
  chosenByTheWorldChalice,
  chuSkeTheMouseFighter,
  clavkiysTheMagikeySkyblaster,
  clawReacher,
  cloudianSmokeBall,
  clownZombie,
  corrodingShark,
  cosmoQueen,
  crawlingDragon,
  crawlingDragon2,
  crazyFish,
  crocodile,
  crowGoblin,
  crownedByTheWorldChalice,
  curseOfDragon,
  curtainOfTheDarkOnes,
  cyberCommander,
  cyberFalcon,
  cyberSoldier,
  cyberSoldierOfDarkworld,
  cyberTechAlligator,
  cycroid,
  dHuman,
  dDTrainer,
  dancingElf,
  darkAssailant,
  darkBat,
  darkBlade,
  darkChimera,
  darkGray,
  darkKingOfTheAbyss,
  darkMagician,
  darkPlant,
  darkPrisoner,
  darkRabbit,
  darkShade,
  darkTitanOfTerror,
  darkWitch,
  darkfireSoldier1,
  darkfireSoldier2,
  darkworldThorns,
  destroyerGolem,
  dharmaCannon,
  diceArmadillo,
  digBeak,
  digitron,
  dipity,
  diskMagician,
  dissolverock,
  divineDragonRagnarok,
  djinnTheWatcherOfTheWind,
  dokuroizoTheGrimReaper,
  dokuroyaiba,
  dollMonsterBearBear,
  dollMonsterMissMadchen,
  domaTheAngelOfSilence,
  doriado,
  doron,
  dorover,
  dragonCoreHexer,
  dragonStatue,
  dragonZombie,
  draluviceTheDiabolicDragonFortress,
  drollBird,
  droolingLizard,
  dunamesDarkWitch,
  dungeonWorm,
  earthboundSpirit,
  eldeen,
  elementalHEROAvian,
  elementalHEROBurstinatrix,
  elementalHEROClayman,
  elementalHERONeos,
  elementalHEROSparkman,
  embryonicBeast,
  emperorOfTheLandAndSea,
  empressMantis,
  enchantingMermaid,
  evilswarmHeliotrope,
  eyearmor,
  fairyDragon,
  fairyOfTheFountain,
  fairysGift,
  fairywitch,
  faithBird,
  feralImp,
  fiendKraken,
  fiendReflection1,
  fiendReflection2,
  fiendScorpion,
  fiendSword,
  fiendsHand,
  fireEye,
  fireKraken,
  fireReaper,
  firegrass,
  firewingPegasus,
  fireyarou,
  flameCerebrus,
  flameChampion,
  flameDancer,
  flameManipulator,
  flameViper,
  flamvellGuard,
  flyingFish,
  flyingKamakiri2,
  flyingPenguin,
  frenziedPanda,
  frostosaurus,
  fungiOfTheMusk,
  gadgetSoldier,
  gagagigo,
  gaiaTheFierceKnight,
  galaxySerpent,
  gammaTheMagnetWarrior,
  ganigumo,
  garneciaElefantis,
  garoozis,
  garvas,
  gateDeeg,
  gatekeeper,
  gazelleTheKingOfMythicalBeasts,
  gemKnightCrystal,
  gemKnightGarnet,
  gemKnightLapis,
  gemKnightSapphire,
  gemKnightTourmaline,
  geminiElf,
  geneWarpedWarwolf,
  genexController,
  genin,
  ghoulWithAnAppetite,
  giantFlea,
  giantMechSoldier,
  giantRedSeasnake,
  giantScorpionOfTheTundra,
  giantSoldierOfStone,
  giantTurtleWhoFeedsOnFlames,
  gigaGagagigo,
  gigaTechWolf,
  giganto,
  gigobyte,
  gilGarth,
  girochinKuwagata,
  gladiatorBeastAndal,
  goblinCalligrapher,
  gogigaGagagigo,
  gokibore,
  golgoil,
  gorgonEgg,
  gradius,
  grandTikiElder,
  grappler,
  graveyardAndTheHandOfInvitation,
  greatAngus,
  greatBill,
  greatWhite,
  greenPhantomKing,
  griffore,
  groundAttackerBugroth,
  gruesomeGoo,
  guardianOfTheLabyrinth,
  guardianOfTheThroneRoom,
  guardragonJusticia,
  gunkanSushipShari,
  gyakutennoMegami,
  haniwa,
  happyLover,
  hardArmor,
  harpieGirl,
  harpieLady,
  headlessKnight,
  herculesBeetle,
  heroOfTheEast,
  hibikime,
  hieraticSealOfTheSunDragonOverlord,
  highTideGyojin,
  hinotamaSoul,
  hitodenchak,
  hitotsuMeGiant,
  holograh,
  hornImp,
  hourglassOfLife,
  humanoidSlime,
  hunterDragon,
  hunterSpider,
  hurricail,
  hyo,
  hyosube,
  hyozanryu,
  iceWater,
  ignihorseDragonis,
  illWitch,
  illusionistFacelessMage,
  inpachi,
  insectKnight,
  invaderFromAnotherDimension,
  islandTurtle,
  jacksKnight,
  jellyfish,
  jerryBeansMan,
  jobChangeMirror,
  jongleurGhoulIllusionist,
  judgeMan,
  kabazauls,
  kagemushaOfTheBlueFlame,
  kageningen,
  kairyuShin,
  kamakiriman,
  kananTheSwordmistress,
  kanikabuto,
  kappaAvenger,
  kattapillar,
  keyMace,
  keyMace2,
  killerNeedle,
  kingFog,
  kingOfYamimakai,
  kojikocy,
  korogashi,
  koumoriDragon,
  kozaky,
  krokodilus,
  kumootoko,
  kurama,
  kuwagata,
  laJinnTheMysticalGenieOfTheLamp,
  laLaLiOon,
  laMoon,
  labradoriteDragon,
  labyrinthWall,
  ladyOfFaith,
  larvas,
  laughingFlower,
  launcherSpider,
  leftArmOfTheForbiddenOne,
  leftLegOfTheForbiddenOne,
  legendaryDuelingField,
  leoWizard,
  leogun,
  leotron,
  lesserDragon,
  lightBringerLucifer,
  lightningConger,
  liquidBeast,
  lisark,
  littleD,
  livingVase,
  lizardSoldier,
  lordOfZemia,
  lordOfTheLamp,
  luckyTrinket,
  lunarQueenElzaim,
  lunarRabbitOmajinai,
  lusterDragon,
  lusterDragon2,
  mWarrior1,
  mWarrior2,
  mabarrel,
  machineAttacker,
  madDogOfDarkness,
  madLobster,
  madjinnGunn,
  magicalGhost,
  maidenOfTheMoonlight,
  mammothGraveyard,
  manEater,
  manEatingPlant,
  manEatingTreasureChest,
  masakiTheLegendarySwordsman,
  maskedClown,
  masterExpert,
  masterKyonshee,
  mechBass,
  mechMoleZombie,
  mechaleon,
  mechanicalSnail,
  mechanicalchaser,
  medaBat,
  megaThunderball,
  megalosmasherX,
  megasonicEye,
  megazowler,
  megirusLight,
  mekkKnightAvram,
  melchidTheFourFaceBeast,
  melffyRabby,
  meotoko,
  metalArmoredBug,
  metalFish,
  metalGuardian,
  metaphysArmedDragon,
  meteorDragon,
  midnightFiend,
  mightyGuard,
  mikazukinoyaiba,
  millenniumGolem,
  millenniumShield,
  minjalKheryHebet,
  minomushiWarrior,
  misairuzame,
  mistValleyWatcher,
  mokeyMokey,
  moltenBehemoth,
  monLarvas,
  monsterEgg,
  monsterTamer,
  monstrousBird,
  monsturtle,
  moonEnvoy,
  morinphen,
  mountainWarrior,
  mrVolcano,
  museA,
  mushroomMan,
  mysteryHand,
  mysteryShellDragon,
  mysticClown,
  mysticHorseman,
  mysticalCaptureChain,
  mysticalElf,
  mysticalSheep2,
  mysticalShineBall,
  neckHunter,
  necrolancerTheTimeLord,
  nekogal1,
  nekogal2,
  nemuriko,
  neoAquaMadoor,
  neoBug,
  neoTheMagicSwordsman,
  nightLizard,
  nightmareScorpion,
  ninKenDog,
  niwatori,
  nobleKnightArtorigus,
  obeseMarmotOfNefariousness,
  octoberser,
  ocubeam,
  ogreOfTheBlackShadow,
  ojamaBlack,
  ojamaGreen,
  ojamaYellow,
  oneWhoHuntsSouls,
  oneEyedShieldDragon,
  oniTankT34,
  oppressedPeople,
  opticlops,
  orionTheBattleKing,
  oscilloHero,
  overdrive,
  pSYFrameDriver,
  paleBeast,
  parrotDragon,
  peacock,
  pendulumMachine,
  peopleRunningAbout,
  pesantaTheTitanOfTroubadours,
  petitAngel,
  petitDragon,
  petitMoth,
  phantasmSpiralDragon,
  phantomDewan,
  phantomGhost,
  phantomGryphon,
  pharaohsServant,
  pharaonicProtector,
  potTheTrick,
  potatoChips,
  powerProKnightSisters,
  powerProLadySisters,
  preventRat,
  prisman,
  protectorOfTheThrone,
  protron,
  psychicKappa,
  queenBird,
  queenOfAutumnLeaves,
  queensKnight,
  rabidragon,
  rainbowMarineMermaid,
  rayTemperature,
  redArcheryGirl,
  redEyesBlackDragon,
  rengeGatekeeperOfDarkWorld,
  rhaimundosOfTheRedSword,
  rightArmOfTheForbiddenOne,
  rightLegOfTheForbiddenOne,
  robolady,
  roboticKnight,
  roboyarou,
  rockOgreGrotto1,
  rockOgreGrotto2,
  rockSpirit,
  rogueDoll,
  rootWater,
  royalGuard,
  rudeKaiser,
  ryuKishin,
  ryuKishinPowered,
  ryuRan,
  sabersaurus,
  saggiTheDarkClown,
  sandStone,
  scienceSoldier,
  seaKamen,
  seaKingDragon,
  seaSerpentWarriorOfDarkness,
  sealmasterMeisei,
  sectarianOfSecrets,
  seiyaryu,
  sengenjin,
  sentinelOfTheSeas,
  serpentMarauder,
  serpentNightDragon,
  shadowSpecter,
  shapesnatch,
  shiningAbyss,
  shiningFriendship,
  shinyBlackCSquadder,
  shovelCrusher,
  silverFang,
  skullDogMarron,
  skullMariner,
  skullRedBird,
  skullServant,
  skullStalker,
  skyDragon,
  skyScout,
  sleepingLion,
  slimeToad,
  slotMachine,
  snakeyashi,
  soitsu,
  solitude,
  sonicDuck,
  sonicMaid,
  sorcererOfTheDoomed,
  soulTiger,
  souleater,
  soulsOfTheForgotten,
  spaceMambo,
  spherousLady,
  spikeSeadra,
  spikebot,
  spikedSnail,
  spiralSerpent,
  spiritOfTheBooks,
  spiritOfTheHarp,
  spiritOfTheMountain,
  spiritOfTheWinds,
  stealthAngecradle,
  steamKnightBULLauncher,
  steamKnightHamburk,
  steelOgreGrotto1,
  steelOgreGrotto2,
  stingerTheElectricExpeller,
  stoneArmadiller,
  stoneDragon,
  stoneGhost,
  stoneOgreGrotto,
  stuffedAnimal,
  succubusKnight,
  summonedSkull,
  sunseedGeniusLoci,
  supporterInTheShadows,
  suppressionCollider,
  swordArmOfDragon,
  swordSlasher,
  swordsmanOfLandstar,
  swordstalker,
  synchar,
  takriminos,
  takuhee,
  taoTheChanter,
  tatsunootoshigo,
  templeOfSkulls,
  tenderness,
  tentaclePlant,
  terraTheTerrible,
  terrorkingSalmon,
  thatWhichFeedsOnLife,
  the13thGrave,
  theAllSeeingWhiteTiger,
  theBewitchingPhantomThief,
  theDarkDragonLordOfUltum,
  theDragonDwellingInTheCave,
  theDrdek,
  theEarlOfDemise,
  theFuriousSeaKing,
  theGrossGhostOfFledDreams,
  theIllusoryGentleman,
  theJudgementHand,
  theMagicalKingOfDimensionZeta,
  theMeltingRedShadow,
  thePortraitsSecret,
  theShadowWhoControlsTheDark,
  theSnakeHair,
  theStatueOfEasterIsland,
  theThingThatHidesInTheMud,
  theWanderingDoomed,
  thousandEyesIdol,
  threeHeadedGeedo,
  threeLeggedZombies,
  thunderKid,
  tigerAxe,
  toadMaster,
  togex,
  tomozaurus,
  tongyo,
  toonAlligator,
  torike,
  trakodon,
  tranceTheMagicSwordsman,
  trent,
  triHornedDragon,
  trialOfNightmare,
  tripwireBeast,
  tuneWarrior,
  turtleBird,
  turtleRaccoon,
  turtleTiger,
  turuPurun,
  twinLongRods1,
  twinLongRods2,
  twinHeadedFireDragon,
  twoHeadedKingRex,
  twoMouthDarkruler,
  tyhone,
  tyhone2,
  unicycular,
  unitedResistance,
  unknownWarriorOfFiend,
  uraby,
  ushiOni,
  vTigerJet,
  venomCobra,
  violentRain,
  vishwarRandi,
  volcanicRat,
  vorseRaider,
  warriorDaiGrepher,
  warriorOfZera,
  waterElement,
  waterGirl,
  waterMagician,
  waterOmotics,
  waterSpirit,
  waterdragonFairy,
  wattaildragon,
  wattkid,
  weatherControl,
  wetha,
  whiptailCrow,
  whiteDolphin,
  whiteDuston,
  wickedDragonWithTheErsatzHead,
  wilmee,
  wingEagle,
  wingEggElf,
  wingedCleaver,
  wingedDragonGuardianOfTheFortress1,
  wingedDragonGuardianOfTheFortress2,
  wingedEggOfNewLife,
  wingsOfWickedFlame,
  wingweaver,
  wittyPhantom,
  wolf,
  wolfAxwielder,
  woodClown,
  woodRemains,
  woodborgInpachi,
  wormDrake,
  wowWarrior,
  wretchedGhostOfTheAttic,
  xHeadCannon,
  xSaberAnuPiranha,
  yaibaRobo,
  yamadron,
  yamatanoDragonScroll,
  yaranzo,
  yashinoki,
  yormungarde,
  zanki,
  zarigun,
  zoa,
  zombino,
  zureKnightOfDarkWorld,
  kuriboh,
  swiftScarecrow,
  bitelon,
  darkDriceratops,
  elementalHEROBladedge,
  gravekeepersSpearSoldier,
  hayabusaKnight,
  jinzo7,
  lancerDragonute,
  lancerLindwurm,
  leghul,
  madSwordBeast,
  mysticLamp,
  nightmareHorse,
  ooguchi,
  phantomBeastWildHorn,
  queensDouble,
  rainbowFlower,
  saberBeetle,
  servantOfCatabolism,
  submarineFrog,
  twinheadedBeast]

/-- 这个文件里的全部魔法卡 -/
def spells : List Card := [
  backUpRider,
  blueMedicine,
  bookOfMoon,
  cosmicCyclone,
  darkHole,
  dianKetoTheCureMaster,
  finalFlame,
  goblinsSecretRemedy,
  harpiesFeatherDuster,
  heavyStorm,
  hinotama,
  monsterReborn,
  mysticalSpaceTyphoon,
  ookazi,
  potOfGreed,
  raigeki,
  raimei,
  redMedicine,
  rushRecklessly,
  soulOfThePure,
  sparks,
  stopDefense,
  tremendousFire]

/-- 这个文件里的全部陷阱卡 -/
def traps : List Card := [
  darkBribe,
  darkMirrorForce,
  dimensionalPrison,
  drainingShield,
  magicCylinder,
  mirrorForce,
  negateAttack,
  sakuretsuArmor,
  sevenToolsOfTheBandit,
  threateningRoar,
  trapHole,
  trapOfThePoisonousScorpion,
  waboku]

end YuGiOh.RealCards
