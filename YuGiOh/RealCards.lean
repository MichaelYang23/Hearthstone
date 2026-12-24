import YuGiOh.Basic

/-!
# 游戏王：真实卡牌

**由 `scripts/import_yugioh.py generate` 从 `data/yugioh/cards.json` 生成，请不要手动修改。**
数据日期 2026-12-05。卡名和效果文本 © Studio Dice/SHUEISHA, TV TOKYO, KONAMI；中文译名来自百鸽（ygocdb.com）。

只收录这一阶段的模型（`Basic.lean`）能**精确**表示的卡：

* 通常怪兽（灵摆怪兽只收录没有灵摆效果的）：691 张；
* 没有效果的仪式怪兽（`MonsterSpec.ritual`；效果文本只是「可以用……仪式召唤」这样的提示）：15 张；
* 效果只有贯穿、直接攻击、两次攻击（连击战士：主要阶段 1 有 2 环以上的连锁时；人鱼骑士：「海」在场时）、按张数上升或下降攻击力（`StatPer`，破坏之剑士、机械王、姆卡姆卡、秒杀之暗杀者）、给场上的怪兽加减攻击力（`Boost`，总剑司令 加特姆士、超级流星）、不会被战斗破坏（`BattleProof`，翻弄敌人的精灵剑士、旋翼机人；`Shield`，亚马逊女王）、不能成为效果的对象或者不会被效果破坏（`Ward`，荷鲁斯的仆人、异次元龙）、不受……的效果影响（`Exempt`，天下人 紫炎、深海战士）、看条件和数量的持续的攻击力·守备力变化（`Flux`，黑魔术少女）、这张卡进行的战斗中不受战斗伤害（重型战士）、召唤规则的特殊召唤（`Proc`，电子龙、诡术师、熔岩焚烧者）、可以作为 2 只的数量解放（帝王海马）、可以不用解放作召唤（电子鲨）这几种能力的效果怪兽：330 张，要求英文效果文本的**每一句**都是这几种能力的固定写法之一；
* 灵魂怪兽（`MonsterSpec.spirit`）：14 张，已经算在上面和下面的效果怪兽里：「不能特殊召唤」加上「召唤·反转的回合的结束阶段回到手卡」（在建模的回合之外）去掉之后，剩下的部分照上面和下面的条件判断；
* 手坑（效果是把这张卡从手卡丢弃或者送去墓地发动的一个诱发即时效果）：8 张；
* 效果是一个从手卡发动的起动效果（把这张卡从手卡丢弃或者送去墓地，在自己的主要阶段发动；`Trigger.main`）的效果怪兽：10 张（守墓的司令官、电虫……）；
* 效果是一个诱发效果（`TrigAbility`）的效果怪兽：335 张（反转效果、召唤成功时、反转召唤成功时、召唤·反转时、被战斗破坏时、从场上送去墓地时、战斗破坏对方怪兽时、给与战斗伤害时、被丢弃去墓地时、伤害步骤开始时、伤害计算后、伤害步骤结束时）；
* 效果是一个起动效果（`IgnAbility`）的效果怪兽：88 张（解放怪兽给与伤害、解放自己破坏卡、从手卡特殊召唤指定的怪兽……；「1 回合 1 次：可以把这张卡变成里侧守备表示」的还可以再有一个反转召唤成功时的诱发效果，两边都算）；
* 效果是一个从场上发动的诱发即时效果（`QuickAbility`）的效果怪兽：10 张（零点守卫士、陷阱处理班 A组、魔力吸收球体、雷魔神-桑迦、死灵骑士……）；
* 额外卡组的怪兽（融合、同调、超量、连接怪兽，不含灵摆怪兽）：154 张，要求英文效果文本的第一行（素材）符合一个模板（`ExtraKind`），其余的部分和上面的怪兽一样（非效果怪兽没有其余的部分）；
* 效果能用 `Effect`（留在场上的卡还有持续效果 `Aura`）表示的魔法卡：340 张（通常、速攻、永续、装备、场地、仪式魔法）；
* 效果能用 `Trigger`、`Effect` 和 `Aura` 表示的陷阱卡：195 张（通常、反击、永续陷阱）；
* 上面的卡里，最后还有一个把墓地的这张卡除外发动的效果（`GraveFx`）的：14 张（银河旋风、马头鬼……）；
* 上面的魔法陷阱卡里，最后还有一个这张卡离场时诱发的效果（`LeaveFx`）的：5 张（黑项链、风魔手里剑……）；
* 上面的卡里，有的句子只说抽卡阶段、准备阶段或者结束阶段的事（在建模的回合之外），没有写进来的：114 张（其中 44 张怪兽没有别的效果）；其余的句子照上面的条件判断。结束阶段给与对方伤害的卡不收录，因为这个伤害在同一个回合里就能分出胜负。

手坑、诱发效果、起动效果、诱发即时效果、魔法和陷阱要求英文效果文本**整段**符合一个模板（比如「Draw 2 cards.」）。
每张卡的标识符由英文名转成驼峰式，`name` 字段是中文名。完整的统计见 `data/yugioh/COVERAGE.md`。
-/

namespace YuGiOh.RealCards

/-! ## 怪兽 -/

/-- 3万年的白龟（30,000-Year White Turtle）· 水属性 · 水族 · 5 星 · 攻 1250 / 守 2100 · 通常怪兽 · 密码 11714098 -/
def c30000YearWhiteTurtle : Card :=
  { name := "3万年的白龟", kind := .monster { level := 5, atk := 1250, dfn := 2100, race := .aqua, attr := .water, normal := true } }

/-- 彩虹鱼（7 Colored Fish）· 水属性 · 鱼族 · 4 星 · 攻 1800 / 守 800 · 通常怪兽 · 密码 23771716 -/
def c7ColoredFish : Card :=
  { name := "彩虹鱼", kind := .monster { level := 4, atk := 1800, dfn := 800, race := .fish, attr := .water, normal := true } }

/-- 陷阱处理班 A组（A-Team: Trap Disposal Unit）· 炎属性 · 机械族 · 2 星 · 攻 300 / 守 400 · 效果怪兽 · 密码 13026402 · 诱发即时效果

这个效果可以在对方回合使用。对方发动陷阱时，可以把表侧表示的这张卡作祭品，陷阱的发动无效并且破坏。

This effect can be used during either player's turn. When your opponent activates a Trap Card, Tribute this face-up card to negate the activation of the Trap Card and destroy it. -/
def aTeamTrapDisposalUnit : Card :=
  { name := "陷阱处理班 A组", kind := .monster { level := 2, atk := 300, dfn := 400, race := .machine, attr := .fire, quick := some { trigger := .oppTrap, effect := .negateActivation false, tribute := true } } }

/-- 绝对的王者-大盗掠龙（Absolute King - Megaplunder）· 地属性 · 恐龙族 · 6 星 · 攻 2000 / 守 1500 · 通常怪兽 · 密码 27553701 -/
def absoluteKingMegaplunder : Card :=
  { name := "绝对的王者-大盗掠龙", kind := .monster { level := 6, atk := 2000, dfn := 1500, race := .dinosaur, attr := .earth, normal := true } }

/-- 开在深渊的花（Abyss Flower）· 地属性 · 植物族 · 2 星 · 攻 750 / 守 400 · 通常怪兽 · 密码 40387124 -/
def abyssFlower : Card :=
  { name := "开在深渊的花", kind := .monster { level := 2, atk := 750, dfn := 400, race := .plant, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 酸液爬虫（Acid Crawler）· 地属性 · 昆虫族 · 3 星 · 攻 900 / 守 700 · 通常怪兽 · 密码 77568553 -/
def acidCrawler : Card :=
  { name := "酸液爬虫", kind := .monster { level := 3, atk := 900, dfn := 700, race := .insect, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 杂技猴（Acrobat Monkey）· 地属性 · 机械族 · 3 星 · 攻 1000 / 守 1800 · 通常怪兽 · 密码 47372349 -/
def acrobatMonkey : Card :=
  { name := "杂技猴", kind := .monster { level := 3, atk := 1000, dfn := 1800, race := .machine, attr := .earth, normal := true } }

/-- 空气吸收者（Air Eater）· 风属性 · 恶魔族 · 6 星 · 攻 2100 / 守 1600 · 通常怪兽 · 密码 8353769 -/
def airEater : Card :=
  { name := "空气吸收者", kind := .monster { level := 6, atk := 2100, dfn := 1600, race := .fiend, attr := .wind, normal := true } }

/-- 彼者（Aitsu）· 炎属性 · 天使族 · 5 星 · 攻 100 / 守 100 · 通常怪兽 · 密码 48202661 -/
def aitsu : Card :=
  { name := "彼者", kind := .monster { level := 5, atk := 100, dfn := 100, race := .fairy, attr := .fire, normal := true }, series := ["itsu"] }

/-- 红A（Akakieisu）· 暗属性 · 魔法师族 · 3 星 · 攻 1000 / 守 800 · 通常怪兽 · 密码 38035986 -/
def akakieisu : Card :=
  { name := "红A", kind := .monster { level := 3, atk := 1000, dfn := 800, race := .spellcaster, attr := .dark, normal := true } }

/-- 卡库塔斯（Akihiron）· 水属性 · 水族 · 5 星 · 攻 1700 / 守 1400 · 通常怪兽 · 密码 36904469 -/
def akihiron : Card :=
  { name := "卡库塔斯", kind := .monster { level := 5, atk := 1700, dfn := 1400, race := .aqua, attr := .water, normal := true } }

/-- 紫翠玉龙（Alexandrite Dragon）· 光属性 · 龙族 · 4 星 · 攻 2000 / 守 100 · 通常怪兽 · 密码 43096270 -/
def alexandriteDragon : Card :=
  { name := "紫翠玉龙", kind := .monster { level := 4, atk := 2000, dfn := 100, race := .dragon, attr := .light, normal := true }, series := ["Gem Dragon"] }

/-- 外星人士兵（Alien Shocktrooper）· 地属性 · 爬虫类族 · 4 星 · 攻 1900 / 守 800 · 通常怪兽 · 密码 97127906 -/
def alienShocktrooper : Card :=
  { name := "外星人士兵", kind := .monster { level := 4, atk := 1900, dfn := 800, race := .reptile, attr := .earth, normal := true }, series := ["Alien"] }

/-- 锯足锹形虫（Alinsection）· 地属性 · 昆虫族 · 3 星 · 攻 950 / 守 700 · 通常怪兽 · 密码 70924884 -/
def alinsection : Card :=
  { name := "锯足锹形虫", kind := .monster { level := 3, atk := 950, dfn := 700, race := .insect, attr := .earth, normal := true } }

/-- 翼龙战士（Alligator's Sword）· 地属性 · 兽族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 64428736 -/
def alligatorsSword : Card :=
  { name := "翼龙战士", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .beast, attr := .earth, normal := true } }

/-- 盟军·头脑（Ally Mind）· 暗属性 · 机械族 · 5 星 · 攻 1800 / 守 1400 · 调整 · 通常怪兽 · 密码 40155554 -/
def allyMind : Card :=
  { name := "盟军·头脑", kind := .monster { level := 5, atk := 1800, dfn := 1400, race := .machine, attr := .dark, normal := true, tuner := true } }

/-- 正义盟军 辉剑鸟（Ally of Justice Clausolas）· 暗属性 · 机械族 · 6 星 · 攻 2300 / 守 1200 · 通常怪兽 · 密码 89386122 -/
def allyOfJusticeClausolas : Card :=
  { name := "正义盟军 辉剑鸟", kind := .monster { level := 6, atk := 2300, dfn := 1200, race := .machine, attr := .dark, normal := true }, series := ["Ally of Justice"] }

/-- 磁石战士α（Alpha The Magnet Warrior）· 地属性 · 岩石族 · 4 星 · 攻 1400 / 守 1700 · 通常怪兽 · 密码 99785935 -/
def alphaTheMagnetWarrior : Card :=
  { name := "磁石战士α", kind := .monster { level := 4, atk := 1400, dfn := 1700, race := .rock, attr := .earth, normal := true }, series := ["Magnet", "Magnet Warrior", "Warrior"] }

/-- 海原的女战士（Amazon of the Seas）· 水属性 · 鱼族 · 4 星 · 攻 1300 / 守 1400 · 通常怪兽 · 密码 17968114 -/
def amazonOfTheSeas : Card :=
  { name := "海原的女战士", kind := .monster { level := 4, atk := 1300, dfn := 1400, race := .fish, attr := .water, normal := true }, series := ["Recolored counterpart"] }

/-- 亚马逊童军（Amazoness Scouts）· 地属性 · 战士族 · 2 星 · 攻 500 / 守 1100 · 效果怪兽 · 密码 71209500 · 诱发即时效果

把这张卡解放发动。自己场上表侧表示存在的名字带有「亚马逊」的怪兽在这个回合不会成为效果怪兽的效果的对象，不会被魔法·陷阱·效果怪兽的效果破坏。这个效果在对方回合也能发动。

(Quick Effect): You can Tribute this card; this turn, neither player can target "Amazoness" monsters you currently control with monster effects, also they cannot be destroyed by card effects. -/
def amazonessScouts : Card :=
  { name := "亚马逊童军", kind := .monster { level := 2, atk := 500, dfn := 1100, race := .warrior, attr := .earth, quick := some { trigger := .free, effect := .ward (.now { series := some "Amazoness" }) [{ target := true, kinds := [.monster] }, { destroy := true }], tribute := true } }, series := ["Amazoness"] }

/-- 半鱼兽（Amphibian Beast）· 水属性 · 鱼族 · 6 星 · 攻 2400 / 守 2000 · 通常怪兽 · 密码 67371383 -/
def amphibianBeast : Card :=
  { name := "半鱼兽", kind := .monster { level := 6, atk := 2400, dfn := 2000, race := .fish, attr := .water, normal := true } }

/-- 魔天老（Ancient Brain）· 暗属性 · 恶魔族 · 3 星 · 攻 1000 / 守 700 · 通常怪兽 · 密码 42431843 -/
def ancientBrain : Card :=
  { name := "魔天老", kind := .monster { level := 3, atk := 1000, dfn := 700, race := .fiend, attr := .dark, normal := true } }

/-- 古代精灵（Ancient Elf）· 光属性 · 魔法师族 · 4 星 · 攻 1450 / 守 1200 · 通常怪兽 · 密码 93221206 -/
def ancientElf : Card :=
  { name := "古代精灵", kind := .monster { level := 4, atk := 1450, dfn := 1200, race := .spellcaster, attr := .light, normal := true } }

/-- 太古之壶（Ancient Jar）· 地属性 · 岩石族 · 1 星 · 攻 400 / 守 200 · 通常怪兽 · 密码 81492226 -/
def ancientJar : Card :=
  { name := "太古之壶", kind := .monster { level := 1, atk := 400, dfn := 200, race := .rock, attr := .earth, normal := true } }

/-- 古代的蜥蜴战士（Ancient Lizard Warrior）· 地属性 · 爬虫类族 · 4 星 · 攻 1400 / 守 1100 · 通常怪兽 · 密码 43230671 -/
def ancientLizardWarrior : Card :=
  { name := "古代的蜥蜴战士", kind := .monster { level := 4, atk := 1400, dfn := 1100, race := .reptile, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 大森林的长老（Ancient One of the Deep Forest）· 地属性 · 兽族 · 6 星 · 攻 1800 / 守 1900 · 通常怪兽 · 密码 14015067 -/
def ancientOneOfTheDeepForest : Card :=
  { name := "大森林的长老", kind := .monster { level := 6, atk := 1800, dfn := 1900, race := .beast, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 古代魔导士（Ancient Sorcerer）· 暗属性 · 魔法师族 · 4 星 · 攻 1000 / 守 1300 · 通常怪兽 · 密码 36821538 -/
def ancientSorcerer : Card :=
  { name := "古代魔导士", kind := .monster { level := 4, atk := 1000, dfn := 1300, race := .spellcaster, attr := .dark, normal := true }, series := ["Prophecy"] }

/-- 钢铁之心（Ancient Tool）· 暗属性 · 机械族 · 5 星 · 攻 1700 / 守 1400 · 通常怪兽 · 密码 49587396 -/
def ancientTool : Card :=
  { name := "钢铁之心", kind := .monster { level := 5, atk := 1700, dfn := 1400, race := .machine, attr := .dark, normal := true }, series := ["Heart"] }

/-- 悟道的老树（Ancient Tree of Enlightenment）· 地属性 · 植物族 · 3 星 · 攻 600 / 守 1500 · 通常怪兽 · 密码 86421986 -/
def ancientTreeOfEnlightenment : Card :=
  { name := "悟道的老树", kind := .monster { level := 3, atk := 600, dfn := 1500, race := .plant, attr := .earth, normal := true } }

/-- 曼陀罗天使号手（Angel Trumpeter）· 地属性 · 植物族 · 4 星 · 攻 1900 / 守 1600 · 调整 · 通常怪兽 · 密码 87979586 -/
def angelTrumpeter : Card :=
  { name := "曼陀罗天使号手", kind := .monster { level := 4, atk := 1900, dfn := 1600, race := .plant, attr := .earth, normal := true, tuner := true } }

/-- 异宇宙龙（Anotherverse Dragon）· 光属性 · 龙族 · 8 星 · 攻 2500 / 守 2000 · 通常怪兽 · 密码 47484352 -/
def anotherverseDragon : Card :=
  { name := "异宇宙龙", kind := .monster { level := 8, atk := 2500, dfn := 2000, race := .dragon, attr := .light, normal := true }, series := ["Anotherverse"] }

/-- 异宇宙暴食魔（Anotherverse Gluttonia）· 暗属性 · 恶魔族 · 8 星 · 攻 2500 / 守 2000 · 通常怪兽 · 密码 86893702 -/
def anotherverseGluttonia : Card :=
  { name := "异宇宙暴食魔", kind := .monster { level := 8, atk := 2500, dfn := 2000, race := .fiend, attr := .dark, normal := true }, series := ["Anotherverse"] }

/-- 异宇宙暮阳神（Anotherverse Solaria）· 炎属性 · 炎族 · 8 星 · 攻 2500 / 守 2000 · 通常怪兽 · 密码 63028558 -/
def anotherverseSolaria : Card :=
  { name := "异宇宙暮阳神", kind := .monster { level := 8, atk := 2500, dfn := 2000, race := .pyro, attr := .fire, normal := true }, series := ["Anotherverse"] }

/-- 异宇宙军神（Anotherverse Stratios）· 地属性 · 战士族 · 8 星 · 攻 2500 / 守 2000 · 通常怪兽 · 密码 10949074 -/
def anotherverseStratios : Card :=
  { name := "异宇宙军神", kind := .monster { level := 8, atk := 2500, dfn := 2000, race := .warrior, attr := .earth, normal := true }, series := ["Anotherverse"] }

/-- 暗杀者（Ansatsu）· 地属性 · 战士族 · 5 星 · 攻 1700 / 守 1200 · 通常怪兽 · 密码 48365709 -/
def ansatsu : Card :=
  { name := "暗杀者", kind := .monster { level := 5, atk := 1700, dfn := 1200, race := .warrior, attr := .earth, normal := true } }

/-- 恐龙人（Anthrosaurus）· 地属性 · 恐龙族 · 3 星 · 攻 1000 / 守 850 · 通常怪兽 · 密码 89904598 -/
def anthrosaurus : Card :=
  { name := "恐龙人", kind := .monster { level := 3, atk := 1000, dfn := 850, race := .dinosaur, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 水魔道士（Aqua Madoor）· 水属性 · 魔法师族 · 4 星 · 攻 1200 / 守 2000 · 通常怪兽 · 密码 85639257 -/
def aquaMadoor : Card :=
  { name := "水魔道士", kind := .monster { level := 4, atk := 1200, dfn := 2000, race := .spellcaster, attr := .water, normal := true }, series := ["Madoor"] }

/-- 水蛇（Aqua Snake）· 水属性 · 水族 · 3 星 · 攻 1050 / 守 900 · 通常怪兽 · 密码 12436646 -/
def aquaSnake : Card :=
  { name := "水蛇", kind := .monster { level := 3, atk := 1050, dfn := 900, race := .aqua, attr := .water, normal := true } }

/-- 恶魔海狸（Archfiend Marmot of Nefariousness）· 地属性 · 兽族 · 2 星 · 攻 400 / 守 600 · 通常怪兽 · 密码 75889523 -/
def archfiendMarmotOfNefariousness : Card :=
  { name := "恶魔海狸", kind := .monster { level := 2, atk := 400, dfn := 600, race := .beast, attr := .earth, normal := true }, series := ["Archfiend"] }

/-- 恶魔之镜（Archfiend Mirror）· 暗属性 · 恶魔族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 15150371 -/
def archfiendMirror : Card :=
  { name := "恶魔之镜", kind := .monster { level := 2, atk := 700, dfn := 600, race := .fiend, attr := .dark, normal := true }, series := ["Archfiend"] }

/-- 恶魔士兵（Archfiend Soldier）· 暗属性 · 恶魔族 · 4 星 · 攻 1900 / 守 1500 · 通常怪兽 · 密码 49881766 -/
def archfiendSoldier : Card :=
  { name := "恶魔士兵", kind := .monster { level := 4, atk := 1900, dfn := 1500, race := .fiend, attr := .dark, normal := true }, series := ["Archfiend"] }

/-- 阿罗妮（Arlownay）· 地属性 · 植物族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 14708569 -/
def arlownay : Card :=
  { name := "阿罗妮", kind := .monster { level := 3, atk := 800, dfn := 1000, race := .plant, attr := .earth, normal := true } }

/-- 菊石骑士（Arma Knight）· 水属性 · 水族 · 4 星 · 攻 1000 / 守 1200 · 通常怪兽 · 密码 36151751 -/
def armaKnight : Card :=
  { name := "菊石骑士", kind := .monster { level := 4, atk := 1000, dfn := 1200, race := .aqua, attr := .water, normal := true } }

/-- 铠甲剑尾战士（Armaill）· 地属性 · 战士族 · 3 星 · 攻 700 / 守 1300 · 通常怪兽 · 密码 53153481 -/
def armaill : Card :=
  { name := "铠甲剑尾战士", kind := .monster { level := 3, atk := 700, dfn := 1300, race := .warrior, attr := .earth, normal := true } }

/-- 武装龙 LV3（Armed Dragon LV3）· 风属性 · 龙族 · 3 星 · 攻 1200 / 守 900 · 效果怪兽 · 密码 980973 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：自己准备阶段，把场上的这张卡送去墓地才能发动。从手卡·卡组把1只「武装龙 LV5」特殊召唤。

During your Standby Phase: You can send this card to the GY; Special Summon 1 "Armed Dragon LV5" from your hand or Deck. -/
def armedDragonLV3 : Card :=
  { name := "武装龙 LV3", kind := .monster { level := 3, atk := 1200, dfn := 900, race := .dragon, attr := .wind }, series := ["Armed Dragon", "LV"] }

/-- 铠蜥蜴（Armored Lizard）· 地属性 · 爬虫类族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 15480588 -/
def armoredLizard : Card :=
  { name := "铠蜥蜴", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .reptile, attr := .earth, normal := true } }

/-- 铠鼠（Armored Rat）· 地属性 · 兽族 · 3 星 · 攻 950 / 守 1100 · 通常怪兽 · 密码 16246527 -/
def armoredRat : Card :=
  { name := "铠鼠", kind := .monster { level := 3, atk := 950, dfn := 1100, race := .beast, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 甲化海星（Armored Starfish）· 水属性 · 水族 · 4 星 · 攻 850 / 守 1400 · 通常怪兽 · 密码 17535588 -/
def armoredStarfish : Card :=
  { name := "甲化海星", kind := .monster { level := 4, atk := 850, dfn := 1400, race := .aqua, attr := .water, normal := true }, series := ["Recolored counterpart"] }

/-- 铠武者僵尸（Armored Zombie）· 暗属性 · 不死族 · 3 星 · 攻 1500 / 守 0 · 通常怪兽 · 密码 20277860 -/
def armoredZombie : Card :=
  { name := "铠武者僵尸", kind := .monster { level := 3, atk := 1500, dfn := 0, race := .zombie, attr := .dark, normal := true }, series := ["Zombie counterpart"] }

/-- 海皇的长枪兵（Atlantean Pikeman）· 水属性 · 海龙族 · 2 星 · 攻 1400 / 守 0 · 通常怪兽 · 密码 26976414 -/
def atlanteanPikeman : Card :=
  { name := "海皇的长枪兵", kind := .monster { level := 2, atk := 1400, dfn := 0, race := .seaSerpent, attr := .water, normal := true }, series := ["Atlantean"] }

/-- 巨斧袭击者（Axe Raider）· 地属性 · 战士族 · 4 星 · 攻 1700 / 守 1150 · 通常怪兽 · 密码 48305365 -/
def axeRaider : Card :=
  { name := "巨斧袭击者", kind := .monster { level := 4, atk := 1700, dfn := 1150, race := .warrior, attr := .earth, normal := true } }

/-- 密林的黑龙王（B. Dragon Jungle King）· 地属性 · 龙族 · 6 星 · 攻 2100 / 守 1800 · 通常怪兽 · 密码 89832901 -/
def bDragonJungleKing : Card :=
  { name := "密林的黑龙王", kind := .monster { level := 6, atk := 2100, dfn := 1800, race := .dragon, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 宝贝龙（Baby Dragon）· 风属性 · 龙族 · 3 星 · 攻 1200 / 守 700 · 通常怪兽 · 密码 88819587 -/
def babyDragon : Card :=
  { name := "宝贝龙", kind := .monster { level := 3, atk := 1200, dfn := 700, race := .dragon, attr := .wind, normal := true } }

/-- 邪剑男爵（Baron of the Fiend Sword）· 暗属性 · 恶魔族 · 4 星 · 攻 1550 / 守 800 · 通常怪兽 · 密码 86325596 -/
def baronOfTheFiendSword : Card :=
  { name := "邪剑男爵", kind := .monster { level := 4, atk := 1550, dfn := 800, race := .fiend, attr := .dark, normal := true } }

/-- 枪管百合（Barrel Lily）· 地属性 · 植物族 · 3 星 · 攻 1100 / 守 600 · 通常怪兽 · 密码 67841515 -/
def barrelLily : Card :=
  { name := "枪管百合", kind := .monster { level := 3, atk := 1100, dfn := 600, race := .plant, attr := .earth, normal := true } }

/-- 机枪岩（Barrel Rock）· 地属性 · 岩石族 · 4 星 · 攻 1000 / 守 1300 · 通常怪兽 · 密码 10476868 -/
def barrelRock : Card :=
  { name := "机枪岩", kind := .monster { level := 4, atk := 1000, dfn := 1300, race := .rock, attr := .earth, normal := true } }

/-- 昆虫人（Basic Insect）· 地属性 · 昆虫族 · 2 星 · 攻 500 / 守 700 · 通常怪兽 · 密码 89091579 -/
def basicInsect : Card :=
  { name := "昆虫人", kind := .monster { level := 2, atk := 500, dfn := 700, race := .insect, attr := .earth, normal := true } }

/-- 机械蝙蝠（Bat）· 风属性 · 机械族 · 1 星 · 攻 300 / 守 350 · 通常怪兽 · 密码 72076281 -/
def bat : Card :=
  { name := "机械蝙蝠", kind := .monster { level := 1, atk := 300, dfn := 350, race := .machine, attr := .wind, normal := true } }

/-- 战斗橄榄球员（Battle Footballer）· 炎属性 · 机械族 · 4 星 · 攻 1000 / 守 2100 · 通常怪兽 · 密码 48094997 -/
def battleFootballer : Card :=
  { name := "战斗橄榄球员", kind := .monster { level := 4, atk := 1000, dfn := 2100, race := .machine, attr := .fire, normal := true } }

/-- 牛头人（Battle Ox）· 地属性 · 兽战士族 · 4 星 · 攻 1700 / 守 1000 · 通常怪兽 · 密码 5053103 -/
def battleOx : Card :=
  { name := "牛头人", kind := .monster { level := 4, atk := 1700, dfn := 1000, race := .beastWarrior, attr := .earth, normal := true } }

/-- 牛魔人（Battle Steer）· 地属性 · 兽战士族 · 5 星 · 攻 1800 / 守 1300 · 通常怪兽 · 密码 18246479 -/
def battleSteer : Card :=
  { name := "牛魔人", kind := .monster { level := 5, atk := 1800, dfn := 1300, race := .beastWarrior, attr := .earth, normal := true }, series := ["Djinn"] }

/-- 格斗战士 阿提米特（Battle Warrior）· 地属性 · 战士族 · 3 星 · 攻 700 / 守 1000 · 通常怪兽 · 密码 55550921 -/
def battleWarrior : Card :=
  { name := "格斗战士 阿提米特", kind := .monster { level := 3, atk := 700, dfn := 1000, race := .warrior, attr := .earth, normal := true } }

/-- 鸟嘴蛇（Beaked Snake）· 地属性 · 爬虫类族 · 3 星 · 攻 800 / 守 900 · 通常怪兽 · 密码 6103114 -/
def beakedSnake : Card :=
  { name := "鸟嘴蛇", kind := .monster { level := 3, atk := 800, dfn := 900, race := .reptile, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 豌豆战士（Bean Soldier）· 地属性 · 植物族 · 4 星 · 攻 1400 / 守 1300 · 通常怪兽 · 密码 84990171 -/
def beanSoldier : Card :=
  { name := "豌豆战士", kind := .monster { level := 4, atk := 1400, dfn := 1300, race := .plant, attr := .earth, normal := true } }

/-- 塔瓦弯刀恶魔（Beast of Talwar）· 暗属性 · 恶魔族 · 6 星 · 攻 2400 / 守 2150 · 通常怪兽 · 密码 11761845 -/
def beastOfTalwar : Card :=
  { name := "塔瓦弯刀恶魔", kind := .monster { level := 6, atk := 2400, dfn := 2150, race := .fiend, attr := .dark, normal := true }, series := ["Archfiend"] }

/-- 美丽的魔物使（Beautiful Beast Trainer）· 地属性 · 战士族 · 5 星 · 攻 1750 / 守 1500 · 通常怪兽 · 密码 29616941 -/
def beautifulBeastTrainer : Card :=
  { name := "美丽的魔物使", kind := .monster { level := 5, atk := 1750, dfn := 1500, race := .warrior, attr := .earth, normal := true } }

/-- 斩首的美女（Beautiful Headhuntress）· 地属性 · 战士族 · 4 星 · 攻 1600 / 守 800 · 通常怪兽 · 密码 16899564 -/
def beautifulHeadhuntress : Card :=
  { name := "斩首的美女", kind := .monster { level := 4, atk := 1600, dfn := 800, race := .warrior, attr := .earth, normal := true } }

/-- 路易斯（Beaver Warrior）· 地属性 · 兽战士族 · 4 星 · 攻 1200 / 守 1500 · 通常怪兽 · 密码 32452818 -/
def beaverWarrior : Card :=
  { name := "路易斯", kind := .monster { level := 4, atk := 1200, dfn := 1500, race := .beastWarrior, attr := .earth, normal := true } }

/-- 被星杯所劝诱者（Beckoned by the World Chalice）· 地属性 · 战士族 · 4 星 · 攻 1800 / 守 0 · 通常怪兽 · 密码 58400390 -/
def beckonedByTheWorldChalice : Card :=
  { name := "被星杯所劝诱者", kind := .monster { level := 4, atk := 1800, dfn := 0, race := .warrior, attr := .earth, normal := true }, series := ["World Chalice"] }

/-- 大肚海蛇（Behegon）· 水属性 · 水族 · 4 星 · 攻 1350 / 守 1000 · 通常怪兽 · 密码 94022093 -/
def behegon : Card :=
  { name := "大肚海蛇", kind := .monster { level := 4, atk := 1350, dfn := 1000, race := .aqua, attr := .water, normal := true } }

/-- 磁石战士β（Beta The Magnet Warrior）· 地属性 · 岩石族 · 4 星 · 攻 1700 / 守 1600 · 通常怪兽 · 密码 39256679 -/
def betaTheMagnetWarrior : Card :=
  { name := "磁石战士β", kind := .monster { level := 4, atk := 1700, dfn := 1600, race := .rock, attr := .earth, normal := true }, series := ["Magnet", "Magnet Warrior", "Warrior"] }

/-- 巨大蚂蚁（Big Insect）· 地属性 · 昆虫族 · 4 星 · 攻 1200 / 守 1500 · 通常怪兽 · 密码 53606874 -/
def bigInsect : Card :=
  { name := "巨大蚂蚁", kind := .monster { level := 4, atk := 1200, dfn := 1500, race := .insect, attr := .earth, normal := true } }

/-- 巨大树熊（Big Koala）· 地属性 · 兽族 · 7 星 · 攻 2700 / 守 2000 · 通常怪兽 · 密码 42129512 -/
def bigKoala : Card :=
  { name := "巨大树熊", kind := .monster { level := 7, atk := 2700, dfn := 2000, race := .beast, attr := .earth, normal := true }, series := ["Koala"] }

/-- 封印之锁（Binding Chain）· 光属性 · 天使族 · 3 星 · 攻 1000 / 守 1100 · 通常怪兽 · 密码 8058240 -/
def bindingChain : Card :=
  { name := "封印之锁", kind := .monster { level := 3, atk := 1000, dfn := 1100, race := .fairy, attr := .light, normal := true }, series := ["Recolored counterpart"] }

/-- 生化植物（Bio Plant）· 暗属性 · 恶魔族 · 3 星 · 攻 600 / 守 1300 · 通常怪兽 · 密码 7670542 -/
def bioPlant : Card :=
  { name := "生化植物", kind := .monster { level := 3, atk := 600, dfn := 1300, race := .fiend, attr := .dark, normal := true } }

/-- 生化僧侣（Bio-Mage）· 光属性 · 天使族 · 3 星 · 攻 1150 / 守 1000 · 通常怪兽 · 密码 58696829 -/
def bioMage : Card :=
  { name := "生化僧侣", kind := .monster { level := 3, atk := 1150, dfn := 1000, race := .fairy, attr := .light, normal := true } }

/-- 比特机灵（Bitron）· 地属性 · 电子界族 · 2 星 · 攻 200 / 守 2000 · 通常怪兽 · 密码 36211150 -/
def bitron : Card :=
  { name := "比特机灵", kind := .monster { level := 2, atk := 200, dfn := 2000, race := .cyberse, attr := .earth, normal := true } }

/-- 混沌战士（Black Luster Soldier）· 地属性 · 战士族 · 8 星 · 攻 3000 / 守 2500 · 通常怪兽 · 密码 无 -/
def blackLusterSoldier : Card :=
  { name := "混沌战士", kind := .monster { level := 8, atk := 3000, dfn := 2500, race := .warrior, attr := .earth, normal := true }, series := ["Chaos", "Black Luster Soldier"] }

/-- 暗黑之龙王（Blackland Fire Dragon）· 暗属性 · 龙族 · 4 星 · 攻 1500 / 守 800 · 通常怪兽 · 密码 87564352 -/
def blacklandFireDragon : Card :=
  { name := "暗黑之龙王", kind := .monster { level := 4, atk := 1500, dfn := 800, race := .dragon, attr := .dark, normal := true } }

/-- 利刃滑冰者（Blade Skater）· 地属性 · 战士族 · 4 星 · 攻 1400 / 守 1500 · 通常怪兽 · 密码 97023549 -/
def bladeSkater : Card :=
  { name := "利刃滑冰者", kind := .monster { level := 4, atk := 1400, dfn := 1500, race := .warrior, attr := .earth, normal := true }, series := ["Cyber Girl"] }

/-- 火炎木人18（Blazing Inpachi）· 炎属性 · 炎族 · 4 星 · 攻 1850 / 守 0 · 通常怪兽 · 密码 5464695 -/
def blazingInpachi : Card :=
  { name := "火炎木人18", kind := .monster { level := 4, atk := 1850, dfn := 0, race := .pyro, attr := .fire, normal := true }, series := ["Inpachi"] }

/-- 碎块人（Blocker）· 暗属性 · 机械族 · 4 星 · 攻 850 / 守 1800 · 通常怪兽 · 密码 34743446 -/
def blocker : Card :=
  { name := "碎块人", kind := .monster { level := 4, atk := 850, dfn := 1800, race := .machine, attr := .dark, normal := true } }

/-- 青色眼银僵尸（Blue-Eyed Silver Zombie）· 暗属性 · 不死族 · 3 星 · 攻 900 / 守 700 · 通常怪兽 · 密码 35282433 -/
def blueEyedSilverZombie : Card :=
  { name := "青色眼银僵尸", kind := .monster { level := 3, atk := 900, dfn := 700, race := .zombie, attr := .dark, normal := true } }

/-- 青眼白龙（Blue-Eyes White Dragon）· 光属性 · 龙族 · 8 星 · 攻 3000 / 守 2500 · 通常怪兽 · 密码 89631139 -/
def blueEyesWhiteDragon : Card :=
  { name := "青眼白龙", kind := .monster { level := 8, atk := 3000, dfn := 2500, race := .dragon, attr := .light, normal := true }, series := ["-Eyes Dragon", "Blue-Eyes"] }

/-- 苍翼冠鸟（Blue-Winged Crown）· 风属性 · 鸟兽族 · 4 星 · 攻 1600 / 守 1200 · 通常怪兽 · 密码 41396436 -/
def blueWingedCrown : Card :=
  { name := "苍翼冠鸟", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .wingedBeast, attr := .wind, normal := true }, series := ["Recolored counterpart"] }

/-- 魔货物车辆 博科伊奇（Bokoichi the Freightening Car）· 暗属性 · 机械族 · 2 星 · 攻 500 / 守 500 · 通常怪兽 · 密码 8715625 -/
def bokoichiTheFreighteningCar : Card :=
  { name := "魔货物车辆 博科伊奇", kind := .monster { level := 2, atk := 500, dfn := 500, race := .machine, attr := .dark, normal := true } }

/-- 电击蜗牛（Bolt Escargot）· 水属性 · 雷族 · 5 星 · 攻 1400 / 守 1500 · 通常怪兽 · 密码 12146024 -/
def boltEscargot : Card :=
  { name := "电击蜗牛", kind := .monster { level := 5, atk := 1400, dfn := 1500, race := .thunder, attr := .water, normal := true } }

/-- 电击企鹅（Bolt Penguin）· 水属性 · 雷族 · 3 星 · 攻 1100 / 守 800 · 通常怪兽 · 密码 48531733 -/
def boltPenguin : Card :=
  { name := "电击企鹅", kind := .monster { level := 3, atk := 1100, dfn := 800, race := .thunder, attr := .water, normal := true }, series := ["Penguin"] }

/-- 骨鼠（Bone Mouse）· 暗属性 · 不死族 · 1 星 · 攻 400 / 守 300 · 通常怪兽 · 密码 21239280 -/
def boneMouse : Card :=
  { name := "骨鼠", kind := .monster { level := 1, atk := 400, dfn := 300, race := .zombie, attr := .dark, normal := true } }

/-- 骨海马（Boneheimer）· 水属性 · 水族 · 3 星 · 攻 850 / 守 400 · 通常怪兽 · 密码 98456117 -/
def boneheimer : Card :=
  { name := "骨海马", kind := .monster { level := 3, atk := 850, dfn := 400, race := .aqua, attr := .water, normal := true } }

/-- 书之精灵（Boo Koo）· 暗属性 · 魔法师族 · 2 星 · 攻 650 / 守 500 · 通常怪兽 · 密码 68963107 -/
def booKoo : Card :=
  { name := "书之精灵", kind := .monster { level := 2, atk := 650, dfn := 500, race := .spellcaster, attr := .dark, normal := true } }

/-- 神鱼（Bottom Dweller）· 水属性 · 鱼族 · 5 星 · 攻 1650 / 守 1700 · 通常怪兽 · 密码 81386177 -/
def bottomDweller : Card :=
  { name := "神鱼", kind := .monster { level := 5, atk := 1650, dfn := 1700, race := .fish, attr := .water, normal := true } }

/-- 岩石龟（Boulder Tortoise）· 水属性 · 水族 · 6 星 · 攻 1450 / 守 2200 · 通常怪兽 · 密码 9540040 -/
def boulderTortoise : Card :=
  { name := "岩石龟", kind := .monster { level := 6, atk := 1450, dfn := 2200, race := .aqua, attr := .water, normal := true } }

/-- 弩弓手（Bowganian）· 暗属性 · 机械族 · 3 星 · 攻 1300 / 守 1000 · 效果怪兽 · 密码 52090844 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：自己准备阶段发动。给与对方600伤害。

Once per turn, during your Standby Phase: Inflict 600 damage to your opponent. -/
def bowganian : Card :=
  { name := "弩弓手", kind := .monster { level := 3, atk := 1300, dfn := 1000, race := .machine, attr := .dark } }

/-- 大脑破坏虫（Brain Crusher）· 暗属性 · 昆虫族 · 7 星 · 攻 2400 / 守 1500 · 效果怪兽 · 密码 81919143 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡战斗破坏对方怪兽送去墓地的场合，可以使破坏的1只怪兽在那个回合的结束阶段时从墓地特殊召唤到自己场上。这个效果1回合只能使用1次。

Once per turn, during the End Phase, if this card destroyed an opponent's monster by battle and sent it to the GY this turn while you controlled it: You can target 1 of those destroyed monsters in the GY; Special Summon that target. -/
def brainCrusher : Card :=
  { name := "大脑破坏虫", kind := .monster { level := 7, atk := 2400, dfn := 1500, race := .insect, attr := .dark } }

/-- 剪刀勇士（Brave Scizzar）· 暗属性 · 机械族 · 4 星 · 攻 1300 / 守 1000 · 通常怪兽 · 密码 74277583 -/
def braveScizzar : Card :=
  { name := "剪刀勇士", kind := .monster { level := 4, atk := 1300, dfn := 1000, race := .machine, attr := .dark, normal := true } }

/-- 勒库纳斯之吸雷 闪电比熊犬（Brise the Lightning Lampreyer of Lukunas）· 光属性 · 雷族 · 1 星 · 攻 100 / 守 2100 · 通常怪兽 · 密码 80222045 -/
def briseTheLightningLampreyerOfLukunas : Card :=
  { name := "勒库纳斯之吸雷 闪电比熊犬", kind := .monster { level := 1, atk := 100, dfn := 2100, race := .thunder, attr := .light, normal := true } }

/-- 小白兔（Bunilla）· 地属性 · 兽族 · 1 星 · 攻 150 / 守 2050 · 通常怪兽 · 密码 69380702 -/
def bunilla : Card :=
  { name := "小白兔", kind := .monster { level := 1, atk := 150, dfn := 2050, race := .beast, attr := .earth, normal := true } }

/-- 强盗鼠（Burglar）· 地属性 · 兽族 · 3 星 · 攻 850 / 守 800 · 通常怪兽 · 密码 6297941 -/
def burglar : Card :=
  { name := "强盗鼠", kind := .monster { level := 3, atk := 850, dfn := 800, race := .beast, attr := .earth, normal := true } }

/-- 命运之蜡烛（Candle of Fate）· 暗属性 · 恶魔族 · 2 星 · 攻 600 / 守 600 · 通常怪兽 · 密码 47695416 -/
def candleOfFate : Card :=
  { name := "命运之蜡烛", kind := .monster { level := 2, atk := 600, dfn := 600, race := .fiend, attr := .dark, normal := true } }

/-- 精灵剑士（Celtic Guardian）· 地属性 · 战士族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 91152256 -/
def celticGuardian : Card :=
  { name := "精灵剑士", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .warrior, attr := .earth, normal := true }, series := ["Celtic Guard"] }

/-- 仪式之钟（Ceremonial Bell）· 光属性 · 魔法师族 · 3 星 · 攻 0 / 守 1850 · 效果怪兽 · 密码 20228463 · 双方的手卡在模型里本来就都看得见，公开手卡的效果没有写进来

只要这张卡在场上表侧表示存在，双方玩家把手卡全部持续公开。

Both players must keep their hands revealed. -/
def ceremonialBell : Card :=
  { name := "仪式之钟", kind := .monster { level := 3, atk := 0, dfn := 1850, race := .spellcaster, attr := .light } }

/-- 六武众的侍从（Chamberlain of the Six Samurai）· 地属性 · 战士族 · 3 星 · 攻 200 / 守 2000 · 通常怪兽 · 密码 44430454 -/
def chamberlainOfTheSixSamurai : Card :=
  { name := "六武众的侍从", kind := .monster { level := 3, atk := 200, dfn := 2000, race := .warrior, attr := .earth, normal := true }, series := ["Six Samurai"] }

/-- 变形史莱姆（Change Slime）· 水属性 · 水族 · 1 星 · 攻 400 / 守 300 · 通常怪兽 · 密码 18914778 -/
def changeSlime : Card :=
  { name := "变形史莱姆", kind := .monster { level := 1, atk := 400, dfn := 300, race := .aqua, attr := .water, normal := true }, series := ["Change"] }

/-- 大木炭18（Charcoal Inpachi）· 炎属性 · 炎族 · 1 星 · 攻 100 / 守 2100 · 通常怪兽 · 密码 13179332 -/
def charcoalInpachi : Card :=
  { name := "大木炭18", kind := .monster { level := 1, atk := 100, dfn := 2100, race := .pyro, attr := .fire, normal := true }, series := ["Inpachi"] }

/-- 被星杯所选中者（Chosen by the World Chalice）· 炎属性 · 念动力族 · 3 星 · 攻 1600 / 守 0 · 通常怪兽 · 密码 22916281 -/
def chosenByTheWorldChalice : Card :=
  { name := "被星杯所选中者", kind := .monster { level := 3, atk := 1600, dfn := 0, race := .psychic, attr := .fire, normal := true }, series := ["World Chalice"] }

/-- 格斗鼠 吱助（Chu-Ske the Mouse Fighter）· 地属性 · 兽族 · 3 星 · 攻 1200 / 守 0 · 通常怪兽 · 密码 8508055 -/
def chuSkeTheMouseFighter : Card :=
  { name := "格斗鼠 吱助", kind := .monster { level := 3, atk := 1200, dfn := 0, race := .beast, attr := .earth, normal := true }, series := ["Monk"] }

/-- 魔键铳士-克莱维斯（Clavkiys, the Magikey Skyblaster）· 暗属性 · 战士族 · 4 星 · 攻 1900 / 守 1900 · 通常怪兽 · 密码 98234196 -/
def clavkiysTheMagikeySkyblaster : Card :=
  { name := "魔键铳士-克莱维斯", kind := .monster { level := 4, atk := 1900, dfn := 1900, race := .warrior, attr := .dark, normal := true }, series := ["Magikey", "Skyblaster"] }

/-- 利爪杀手（Claw Reacher）· 暗属性 · 恶魔族 · 3 星 · 攻 1000 / 守 800 · 通常怪兽 · 密码 41218256 -/
def clawReacher : Card :=
  { name := "利爪杀手", kind := .monster { level := 3, atk := 1000, dfn := 800, race := .fiend, attr := .dark, normal := true }, series := ["Fan-Made Cards"] }

/-- 云魔物-小烟球（Cloudian - Smoke Ball）· 水属性 · 天使族 · 1 星 · 攻 200 / 守 600 · 通常怪兽 · 密码 80825553 -/
def cloudianSmokeBall : Card :=
  { name := "云魔物-小烟球", kind := .monster { level := 1, atk := 200, dfn := 600, race := .fairy, attr := .water, normal := true }, series := ["Cloudian"] }

/-- 杀人小丑僵尸（Clown Zombie）· 暗属性 · 不死族 · 2 星 · 攻 1350 / 守 0 · 通常怪兽 · 密码 92667214 -/
def clownZombie : Card :=
  { name := "杀人小丑僵尸", kind := .monster { level := 2, atk := 1350, dfn := 0, race := .zombie, attr := .dark, normal := true }, series := ["Zombie counterpart"] }

/-- 死亡鲨（Corroding Shark）· 暗属性 · 不死族 · 3 星 · 攻 1100 / 守 700 · 通常怪兽 · 密码 34290067 -/
def corrodingShark : Card :=
  { name := "死亡鲨", kind := .monster { level := 3, atk := 1100, dfn := 700, race := .zombie, attr := .dark, normal := true }, series := ["Shark"] }

/-- 宇宙女王（Cosmo Queen）· 暗属性 · 魔法师族 · 8 星 · 攻 2900 / 守 2450 · 通常怪兽 · 密码 38999506 -/
def cosmoQueen : Card :=
  { name := "宇宙女王", kind := .monster { level := 8, atk := 2900, dfn := 2450, race := .spellcaster, attr := .dark, normal := true } }

/-- 伏地龙（Crawling Dragon）· 地属性 · 龙族 · 5 星 · 攻 1600 / 守 1400 · 通常怪兽 · 密码 67494157 -/
def crawlingDragon : Card :=
  { name := "伏地龙", kind := .monster { level := 5, atk := 1600, dfn := 1400, race := .dragon, attr := .earth, normal := true } }

/-- 贪尸龙（Crawling Dragon #2）· 地属性 · 恐龙族 · 4 星 · 攻 1600 / 守 1200 · 通常怪兽 · 密码 38289717 -/
def crawlingDragon2 : Card :=
  { name := "贪尸龙", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .dinosaur, attr := .earth, normal := true } }

/-- 狂鱼（Crazy Fish）· 水属性 · 鱼族 · 4 星 · 攻 1600 / 守 1200 · 通常怪兽 · 密码 53713014 -/
def crazyFish : Card :=
  { name := "狂鱼", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .fish, attr := .water, normal := true } }

/-- 卡骆鳄鱼（Crocodile）· 光属性 · 爬虫类族 · 3 星 · 攻 1300 / 守 1300 · 通常怪兽 · 密码 77699839 -/
def crocodile : Card :=
  { name := "卡骆鳄鱼", kind := .monster { level := 3, atk := 1300, dfn := 1300, race := .reptile, attr := .light, normal := true } }

/-- 乌鸦天狗（Crow Goblin）· 风属性 · 鸟兽族 · 5 星 · 攻 1850 / 守 1600 · 通常怪兽 · 密码 77998771 -/
def crowGoblin : Card :=
  { name := "乌鸦天狗", kind := .monster { level := 5, atk := 1850, dfn := 1600, race := .wingedBeast, attr := .wind, normal := true }, series := ["Recolored counterpart"] }

/-- 领取星杯的巫女（Crowned by the World Chalice）· 水属性 · 魔法师族 · 2 星 · 攻 0 / 守 2100 · 通常怪兽 · 密码 95511642 -/
def crownedByTheWorldChalice : Card :=
  { name := "领取星杯的巫女", kind := .monster { level := 2, atk := 0, dfn := 2100, race := .spellcaster, attr := .water, normal := true }, series := ["World Chalice"] }

/-- 人鱼公主（Cure Mermaid）· 水属性 · 鱼族 · 4 星 · 攻 1500 / 守 800 · 效果怪兽 · 密码 85802526 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

只要这张卡在自己场上表侧表示的存在，每次自己的准备阶段回复800基本分。

As long as this card remains face-up on your side of the field, increase your Life Points by 800 points during each of your Standby Phases. -/
def cureMermaid : Card :=
  { name := "人鱼公主", kind := .monster { level := 4, atk := 1500, dfn := 800, race := .fish, attr := .water } }

/-- 诅咒之龙（Curse of Dragon）· 暗属性 · 龙族 · 5 星 · 攻 2000 / 守 1500 · 通常怪兽 · 密码 28279543 -/
def curseOfDragon : Card :=
  { name := "诅咒之龙", kind := .monster { level := 5, atk := 2000, dfn := 1500, race := .dragon, attr := .dark, normal := true }, series := ["Curse of Dragon"] }

/-- 黑魔族的幕帘（Curtain of the Dark Ones）· 暗属性 · 魔法师族 · 2 星 · 攻 600 / 守 500 · 通常怪兽 · 密码 22026707 -/
def curtainOfTheDarkOnes : Card :=
  { name := "黑魔族的幕帘", kind := .monster { level := 2, atk := 600, dfn := 500, race := .spellcaster, attr := .dark, normal := true } }

/-- 电子化恶魔（Cyber Archfiend）· 暗属性 · 恶魔族 · 4 星 · 攻 1000 / 守 2000 · 效果怪兽 · 密码 59907935 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己的抽卡阶段开始时，若自己手卡为0张的场合，经过通常抽卡后可以再抽1张。自己的结束阶段时手卡有1张以上的场合，这张卡破坏。

At the beginning of your Draw Phase, if you have no cards in your hand, draw 1 more card in addition to your normal draw. During your End Phase, if you have 1 or more card(s) in your hand, destroy this card. -/
def cyberArchfiend : Card :=
  { name := "电子化恶魔", kind := .monster { level := 4, atk := 1000, dfn := 2000, race := .fiend, attr := .dark }, series := ["Cyber", "Archfiend"] }

/-- 突击兵（Cyber Commander）· 暗属性 · 机械族 · 2 星 · 攻 750 / 守 700 · 通常怪兽 · 密码 6400512 -/
def cyberCommander : Card :=
  { name := "突击兵", kind := .monster { level := 2, atk := 750, dfn := 700, race := .machine, attr := .dark, normal := true } }

/-- 机械猎鹰（Cyber Falcon）· 风属性 · 机械族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 30655537 -/
def cyberFalcon : Card :=
  { name := "机械猎鹰", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .machine, attr := .wind, normal := true } }

/-- 机械士兵（Cyber Soldier）· 暗属性 · 机械族 · 5 星 · 攻 1500 / 守 1700 · 通常怪兽 · 密码 44865098 -/
def cyberSoldier : Card :=
  { name := "机械士兵", kind := .monster { level := 5, atk := 1500, dfn := 1700, race := .machine, attr := .dark, normal := true } }

/-- 魔界的机械兵（Cyber Soldier of Darkworld）· 暗属性 · 机械族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 75559356 -/
def cyberSoldierOfDarkworld : Card :=
  { name := "魔界的机械兵", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .machine, attr := .dark, normal := true } }

/-- 电子科技翼龙（Cyber-Tech Alligator）· 风属性 · 机械族 · 5 星 · 攻 2500 / 守 1600 · 通常怪兽 · 密码 48766543 -/
def cyberTechAlligator : Card :=
  { name := "电子科技翼龙", kind := .monster { level := 5, atk := 2500, dfn := 1600, race := .machine, attr := .wind, normal := true } }

/-- 单车机人（Cycroid）· 地属性 · 机械族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 45945685 -/
def cycroid : Card :=
  { name := "单车机人", kind := .monster { level := 3, atk := 800, dfn := 1000, race := .machine, attr := .earth, normal := true }, series := ["roid"] }

/-- 龙人（D. Human）· 地属性 · 战士族 · 4 星 · 攻 1300 / 守 1100 · 通常怪兽 · 密码 81057959 -/
def dHuman : Card :=
  { name := "龙人", kind := .monster { level := 4, atk := 1300, dfn := 1100, race := .warrior, attr := .earth, normal := true } }

/-- 异次元的驯兽师（D.D. Trainer）· 暗属性 · 恶魔族 · 1 星 · 攻 100 / 守 2000 · 通常怪兽 · 密码 86498013 -/
def dDTrainer : Card :=
  { name := "异次元的驯兽师", kind := .monster { level := 1, atk := 100, dfn := 2000, race := .fiend, attr := .dark, normal := true }, series := ["D.D."] }

/-- 舞蹈精灵（Dancing Elf）· 风属性 · 天使族 · 1 星 · 攻 300 / 守 200 · 通常怪兽 · 密码 59983499 -/
def dancingElf : Card :=
  { name := "舞蹈精灵", kind := .monster { level := 1, atk := 300, dfn := 200, race := .fairy, attr := .wind, normal := true } }

/-- 舞蹈妖精（Dancing Fairy）· 风属性 · 天使族 · 4 星 · 攻 1700 / 守 1000 · 效果怪兽 · 密码 90925163 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

只要这张卡在自己场上表侧守备表示存在，每次自己的准备阶段回复1000基本分。

As long as this card remains in face-up Defense Position on your side of the field, increase your Life Points by 1000 points during each of your Standby Phases. -/
def dancingFairy : Card :=
  { name := "舞蹈妖精", kind := .monster { level := 4, atk := 1700, dfn := 1000, race := .fairy, attr := .wind } }

/-- 暗之暗杀者（Dark Assailant）· 暗属性 · 不死族 · 4 星 · 攻 1200 / 守 1200 · 通常怪兽 · 密码 41949033 -/
def darkAssailant : Card :=
  { name := "暗之暗杀者", kind := .monster { level := 4, atk := 1200, dfn := 1200, race := .zombie, attr := .dark, normal := true } }

/-- 暗黑蝙蝠（Dark Bat）· 风属性 · 鸟兽族 · 3 星 · 攻 1000 / 守 1000 · 通常怪兽 · 密码 67049542 -/
def darkBat : Card :=
  { name := "暗黑蝙蝠", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .wingedBeast, attr := .wind, normal := true } }

/-- 暗魔界的战士 暗黑之剑（Dark Blade）· 暗属性 · 战士族 · 4 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 11321183 -/
def darkBlade : Card :=
  { name := "暗魔界的战士 暗黑之剑", kind := .monster { level := 4, atk := 1800, dfn := 1500, race := .warrior, attr := .dark, normal := true }, series := ["Dark Blade"] }

/-- 暗黑奇美拉（Dark Chimera）· 暗属性 · 恶魔族 · 5 星 · 攻 1610 / 守 1460 · 通常怪兽 · 密码 32344688 -/
def darkChimera : Card :=
  { name := "暗黑奇美拉", kind := .monster { level := 5, atk := 1610, dfn := 1460, race := .fiend, attr := .dark, normal := true }, series := ["PaniK's monsters"] }

/-- 暗黑灰羚（Dark Gray）· 地属性 · 兽族 · 3 星 · 攻 800 / 守 900 · 通常怪兽 · 密码 9159938 -/
def darkGray : Card :=
  { name := "暗黑灰羚", kind := .monster { level := 3, atk := 800, dfn := 900, race := .beast, attr := .earth, normal := true } }

/-- 深渊的冥王（Dark King of the Abyss）· 暗属性 · 恶魔族 · 3 星 · 攻 1200 / 守 800 · 通常怪兽 · 密码 53375573 -/
def darkKingOfTheAbyss : Card :=
  { name := "深渊的冥王", kind := .monster { level := 3, atk := 1200, dfn := 800, race := .fiend, attr := .dark, normal := true } }

/-- 黑魔术师（Dark Magician）· 暗属性 · 魔法师族 · 7 星 · 攻 2500 / 守 2100 · 通常怪兽 · 密码 36996508 / 46986414 -/
def darkMagician : Card :=
  { name := "黑魔术师", kind := .monster { level := 7, atk := 2500, dfn := 2100, race := .spellcaster, attr := .dark, normal := true }, series := ["Dark Magician"] }

/-- 暗黑植物（Dark Plant）· 暗属性 · 植物族 · 1 星 · 攻 300 / 守 400 · 通常怪兽 · 密码 13193642 -/
def darkPlant : Card :=
  { name := "暗黑植物", kind := .monster { level := 1, atk := 300, dfn := 400, race := .plant, attr := .dark, normal := true } }

/-- 暗黑囚犯（Dark Prisoner）· 暗属性 · 恶魔族 · 3 星 · 攻 600 / 守 1000 · 通常怪兽 · 密码 89558090 -/
def darkPrisoner : Card :=
  { name := "暗黑囚犯", kind := .monster { level := 3, atk := 600, dfn := 1000, race := .fiend, attr := .dark, normal := true } }

/-- 暗黑兔（Dark Rabbit）· 暗属性 · 兽族 · 4 星 · 攻 1100 / 守 1500 · 通常怪兽 · 密码 99261403 -/
def darkRabbit : Card :=
  { name := "暗黑兔", kind := .monster { level := 4, atk := 1100, dfn := 1500, race := .beast, attr := .dark, normal := true } }

/-- 暗影（Dark Shade）· 风属性 · 恶魔族 · 3 星 · 攻 1000 / 守 1000 · 通常怪兽 · 密码 40196604 -/
def darkShade : Card :=
  { name := "暗影", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .fiend, attr := .wind, normal := true }, series := ["Fan-Made Cards"] }

/-- 暗黑魔神 梦魇（Dark Titan of Terror）· 暗属性 · 恶魔族 · 4 星 · 攻 1300 / 守 1100 · 通常怪兽 · 密码 89494469 -/
def darkTitanOfTerror : Card :=
  { name := "暗黑魔神 梦魇", kind := .monster { level := 4, atk := 1300, dfn := 1100, race := .fiend, attr := .dark, normal := true } }

/-- 女武神（Dark Witch）· 光属性 · 天使族 · 5 星 · 攻 1800 / 守 1700 · 通常怪兽 · 密码 35565537 -/
def darkWitch : Card :=
  { name := "女武神", kind := .monster { level := 5, atk := 1800, dfn := 1700, race := .fairy, attr := .light, normal := true }, series := ["Recolored counterpart"] }

/-- 燃烧士兵（Darkfire Soldier #1）· 炎属性 · 炎族 · 4 星 · 攻 1700 / 守 1150 · 通常怪兽 · 密码 5388481 -/
def darkfireSoldier1 : Card :=
  { name := "燃烧士兵", kind := .monster { level := 4, atk := 1700, dfn := 1150, race := .pyro, attr := .fire, normal := true } }

/-- 炎之剑豪（Darkfire Soldier #2）· 炎属性 · 炎族 · 4 星 · 攻 1700 / 守 1100 · 通常怪兽 · 密码 78861134 -/
def darkfireSoldier2 : Card :=
  { name := "炎之剑豪", kind := .monster { level := 4, atk := 1700, dfn := 1100, race := .pyro, attr := .fire, normal := true } }

/-- 魔界之棘（Darkworld Thorns）· 地属性 · 植物族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 43500484 -/
def darkworldThorns : Card :=
  { name := "魔界之棘", kind := .monster { level := 3, atk := 1200, dfn := 900, race := .plant, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 命运英雄 顽强人（Destiny HERO - Captain Tenacious）· 暗属性 · 战士族 · 3 星 · 攻 800 / 守 800 · 效果怪兽 · 密码 77608643 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：这张卡在怪兽区域存在的状态，其他的自己的「命运英雄」怪兽被战斗破坏送去墓地的场合，下次的自己准备阶段以那之内的1只为对象才能发动。那只怪兽在自己场上特殊召唤。

Once per turn, during your Standby Phase: You can target 1 "Destiny HERO" monster in your Graveyard that was destroyed by battle since your last Standby Phase, if you controlled this face-up card when the target was destroyed; Special Summon that target. -/
def destinyHEROCaptainTenacious : Card :=
  { name := "命运英雄 顽强人", kind := .monster { level := 3, atk := 800, dfn := 800, race := .warrior, attr := .dark }, series := ["Destiny HERO", "HERO"] }

/-- 命运英雄 破灭人（Destiny HERO - Fear Monger）· 暗属性 · 战士族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 80744121 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡被战斗破坏送去墓地的场合，下次自己回合的准备阶段时，自己墓地存在的「命运英雄 破灭人」以外的1只名字带有「命运英雄」的怪兽在自己场上特殊召唤。

During your Standby Phase, if this card is in your GY because it was destroyed by battle and sent there since your last Standby Phase: Target 1 "Destiny HERO" monster in your GY, except "Destiny HERO - Fear Monger"; Special Summon that target. -/
def destinyHEROFearMonger : Card :=
  { name := "命运英雄 破灭人", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .warrior, attr := .dark }, series := ["Destiny HERO", "HERO"] }

/-- 破坏的石人（Destroyer Golem）· 地属性 · 岩石族 · 4 星 · 攻 1500 / 守 1000 · 通常怪兽 · 密码 73481154 -/
def destroyerGolem : Card :=
  { name := "破坏的石人", kind := .monster { level := 4, atk := 1500, dfn := 1000, race := .rock, attr := .earth, normal := true } }

/-- 大炮达磨（Dharma Cannon）· 暗属性 · 机械族 · 2 星 · 攻 900 / 守 500 · 通常怪兽 · 密码 96967123 -/
def dharmaCannon : Card :=
  { name := "大炮达磨", kind := .monster { level := 2, atk := 900, dfn := 500, race := .machine, attr := .dark, normal := true } }

/-- 骰子犰狳（Dice Armadillo）· 地属性 · 机械族 · 5 星 · 攻 1650 / 守 1800 · 通常怪兽 · 密码 69893315 -/
def diceArmadillo : Card :=
  { name := "骰子犰狳", kind := .monster { level := 5, atk := 1650, dfn := 1800, race := .machine, attr := .earth, normal := true } }

/-- 鸟嘴兽（Dig Beak）· 地属性 · 兽族 · 2 星 · 攻 500 / 守 800 · 通常怪兽 · 密码 29948642 -/
def digBeak : Card :=
  { name := "鸟嘴兽", kind := .monster { level := 2, atk := 500, dfn := 800, race := .beast, attr := .earth, normal := true } }

/-- 数字机灵（Digitron）· 地属性 · 电子界族 · 2 星 · 攻 1500 / 守 0 · 通常怪兽 · 密码 32295838 -/
def digitron : Card :=
  { name := "数字机灵", kind := .monster { level := 2, atk := 1500, dfn := 0, race := .cyberse, attr := .earth, normal := true } }

/-- 皮蒂（Dipity）· 光属性 · 恶魔族 · 4 星 · 攻 0 / 守 0 · 通常怪兽 · 密码 46533533 -/
def dipity : Card :=
  { name := "皮蒂", kind := .monster { level := 4, atk := 0, dfn := 0, race := .fiend, attr := .light, normal := true } }

/-- 圆盘魔术师（Disk Magician）· 暗属性 · 机械族 · 4 星 · 攻 1350 / 守 1000 · 通常怪兽 · 密码 76446915 -/
def diskMagician : Card :=
  { name := "圆盘魔术师", kind := .monster { level := 4, atk := 1350, dfn := 1000, race := .machine, attr := .dark, normal := true }, series := ["Recolored counterpart"] }

/-- 岩浆人（Dissolverock）· 地属性 · 岩石族 · 3 星 · 攻 900 / 守 1000 · 通常怪兽 · 密码 40826495 -/
def dissolverock : Card :=
  { name := "岩浆人", kind := .monster { level := 3, atk := 900, dfn := 1000, race := .rock, attr := .earth, normal := true } }

/-- 神龙 末日龙（Divine Dragon Ragnarok）· 光属性 · 龙族 · 4 星 · 攻 1500 / 守 1000 · 通常怪兽 · 密码 62113340 -/
def divineDragonRagnarok : Card :=
  { name := "神龙 末日龙", kind := .monster { level := 4, atk := 1500, dfn := 1000, race := .dragon, attr := .light, normal := true }, series := ["Divine Dragon"] }

/-- 风之番人 精（Djinn the Watcher of the Wind）· 风属性 · 魔法师族 · 3 星 · 攻 700 / 守 900 · 通常怪兽 · 密码 97843505 -/
def djinnTheWatcherOfTheWind : Card :=
  { name := "风之番人 精", kind := .monster { level := 3, atk := 700, dfn := 900, race := .spellcaster, attr := .wind, normal := true } }

/-- 死神骷髅（Dokuroizo the Grim Reaper）· 暗属性 · 不死族 · 3 星 · 攻 900 / 守 1200 · 通常怪兽 · 密码 25882881 -/
def dokuroizoTheGrimReaper : Card :=
  { name := "死神骷髅", kind := .monster { level := 3, atk := 900, dfn := 1200, race := .zombie, attr := .dark, normal := true } }

/-- 死神回力镖（Dokuroyaiba）· 炎属性 · 恶魔族 · 3 星 · 攻 1000 / 守 400 · 通常怪兽 · 密码 30325729 -/
def dokuroyaiba : Card :=
  { name := "死神回力镖", kind := .monster { level := 3, atk := 1000, dfn := 400, race := .fiend, attr := .fire, normal := true } }

/-- 人偶怪兽 熊仔（Doll Monster Bear-Bear）· 风属性 · 兽族 · 4 星 · 攻 0 / 守 0 · 通常怪兽 · 密码 18106132 -/
def dollMonsterBearBear : Card :=
  { name := "人偶怪兽 熊仔", kind := .monster { level := 4, atk := 0, dfn := 0, race := .beast, attr := .wind, normal := true }, series := ["Doll Monster"] }

/-- 人偶怪兽 小姑娘（Doll Monster Miss Mädchen）· 光属性 · 天使族 · 4 星 · 攻 0 / 守 0 · 通常怪兽 · 密码 72717433 -/
def dollMonsterMissMadchen : Card :=
  { name := "人偶怪兽 小姑娘", kind := .monster { level := 4, atk := 0, dfn := 0, race := .fairy, attr := .light, normal := true }, series := ["Doll Monster"] }

/-- 死之沉默天使 多玛（Doma The Angel of Silence）· 暗属性 · 天使族 · 5 星 · 攻 1600 / 守 1400 · 通常怪兽 · 密码 16972957 -/
def domaTheAngelOfSilence : Card :=
  { name := "死之沉默天使 多玛", kind := .monster { level := 5, atk := 1600, dfn := 1400, race := .fairy, attr := .dark, normal := true } }

/-- 死灵骑士（Doomcaliber Knight）· 暗属性 · 恶魔族 · 4 星 · 攻 1900 / 守 1800 · 效果怪兽 · 密码 78700060 · 诱发即时效果

这张卡不能特殊召唤。
①：怪兽的效果发动时，把这张卡解放发动。那个发动无效并破坏。

Cannot be Special Summoned. When a monster effect is activated (Quick Effect): Tribute this face-up card; negate the activation, and if you do, destroy that monster. -/
def doomcaliberKnight : Card :=
  { name := "死灵骑士", kind := .monster { level := 4, atk := 1900, dfn := 1800, race := .fiend, attr := .dark, quick := some { trigger := (.monsterEffect false), effect := .negateActivation false, tribute := true, forced := true }, noSpecial := true } }

/-- 树精（Doriado）· 地属性 · 魔法师族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 84916669 -/
def doriado : Card :=
  { name := "树精", kind := .monster { level := 4, atk := 1200, dfn := 1400, race := .spellcaster, attr := .earth, normal := true }, series := ["Doriado"] }

/-- 多隆（Doron）· 地属性 · 战士族 · 2 星 · 攻 900 / 守 500 · 通常怪兽 · 密码 756652 -/
def doron : Card :=
  { name := "多隆", kind := .monster { level := 2, atk := 900, dfn := 500, race := .warrior, attr := .earth, normal := true }, series := ["Fan-Made Cards"] }

/-- 泥浆兽（Dorover）· 水属性 · 水族 · 3 星 · 攻 900 / 守 800 · 通常怪兽 · 密码 24194033 -/
def dorover : Card :=
  { name := "泥浆兽", kind := .monster { level := 3, atk := 900, dfn := 800, race := .aqua, attr := .water, normal := true } }

/-- 龙核的咒灵者（Dragon Core Hexer）· 暗属性 · 龙族 · 8 星 · 攻 2300 / 守 3000 · 调整 · 通常怪兽 · 密码 38955728 -/
def dragonCoreHexer : Card :=
  { name := "龙核的咒灵者", kind := .monster { level := 8, atk := 2300, dfn := 3000, race := .dragon, attr := .dark, normal := true, tuner := true } }

/-- 龙魂之石像（Dragon Statue）· 地属性 · 战士族 · 3 星 · 攻 1100 / 守 900 · 通常怪兽 · 密码 9197735 -/
def dragonStatue : Card :=
  { name := "龙魂之石像", kind := .monster { level := 3, atk := 1100, dfn := 900, race := .warrior, attr := .earth, normal := true } }

/-- 龙僵尸（Dragon Zombie）· 暗属性 · 不死族 · 3 星 · 攻 1600 / 守 0 · 通常怪兽 · 密码 66672569 -/
def dragonZombie : Card :=
  { name := "龙僵尸", kind := .monster { level := 3, atk := 1600, dfn := 0, race := .zombie, attr := .dark, normal := true }, series := ["Zombie counterpart"] }

/-- 魔龙阁-邪灵恶龙（Draluvice the Diabolic Dragon Fortress）· 暗属性 · 龙族 · 7 星 · 攻 2300 / 守 2500 · 调整 · 通常怪兽 · 密码 11212437 -/
def draluviceTheDiabolicDragonFortress : Card :=
  { name := "魔龙阁-邪灵恶龙", kind := .monster { level := 7, atk := 2300, dfn := 2500, race := .dragon, attr := .dark, normal := true, tuner := true } }

/-- 大嘴鸟（Droll Bird）· 风属性 · 鸟兽族 · 2 星 · 攻 600 / 守 500 · 通常怪兽 · 密码 97973387 -/
def drollBird : Card :=
  { name := "大嘴鸟", kind := .monster { level := 2, atk := 600, dfn := 500, race := .wingedBeast, attr := .wind, normal := true } }

/-- 鲜血吮吸者（Drooling Lizard）· 地属性 · 爬虫类族 · 3 星 · 攻 900 / 守 800 · 通常怪兽 · 密码 16353197 -/
def droolingLizard : Card :=
  { name := "鲜血吮吸者", kind := .monster { level := 3, atk := 900, dfn := 800, race := .reptile, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 神力女武神（Dunames Dark Witch）· 光属性 · 天使族 · 4 星 · 攻 1800 / 守 1050 · 通常怪兽 · 密码 12493482 -/
def dunamesDarkWitch : Card :=
  { name := "神力女武神", kind := .monster { level := 4, atk := 1800, dfn := 1050, race := .fairy, attr := .light, normal := true } }

/-- 迷宫的蠕虫（Dungeon Worm）· 地属性 · 昆虫族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 51228280 -/
def dungeonWorm : Card :=
  { name := "迷宫的蠕虫", kind := .monster { level := 5, atk := 1800, dfn := 1500, race := .insect, attr := .earth, normal := true }, series := ["Worm"] }

/-- 矮星龙 恒行星龙（Dwarf Star Dragon Planeter）· 光属性 · 龙族 · 4 星 · 攻 1700 / 守 1200 · 效果怪兽 · 密码 67310848 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：这张卡召唤的回合的结束阶段才能发动。从卡组把1只光属性或者暗属性的7星怪兽加入手卡。

Once per turn, during the End Phase, if this card was Normal Summoned this turn: You can add 1 Level 7 LIGHT or DARK monster from your Deck to your hand. -/
def dwarfStarDragonPlaneter : Card :=
  { name := "矮星龙 恒行星龙", kind := .monster { level := 4, atk := 1700, dfn := 1200, race := .dragon, attr := .light } }

/-- 束缚于土地的亡灵（Earthbound Spirit）· 地属性 · 恶魔族 · 4 星 · 攻 500 / 守 2000 · 通常怪兽 · 密码 67105242 -/
def earthboundSpirit : Card :=
  { name := "束缚于土地的亡灵", kind := .monster { level := 4, atk := 500, dfn := 2000, race := .fiend, attr := .earth, normal := true } }

/-- 黑魔导师 库兰（Ebon Magician Curran）· 暗属性 · 魔法师族 · 2 星 · 攻 1200 / 守 0 · 效果怪兽 · 密码 46128076 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己的准备阶段时，给与对方基本分对方场上存在的怪兽数×300分数值的伤害。

During your Standby Phase, inflict 300 damage to your opponent for each monster they control. -/
def ebonMagicianCurran : Card :=
  { name := "黑魔导师 库兰", kind := .monster { level := 2, atk := 1200, dfn := 0, race := .spellcaster, attr := .dark }, series := ["Prophecy"] }

/-- 艾尔丁（Eldeen）· 光属性 · 魔法师族 · 3 星 · 攻 950 / 守 1000 · 通常怪兽 · 密码 6367785 -/
def eldeen : Card :=
  { name := "艾尔丁", kind := .monster { level := 3, atk := 950, dfn := 1000, race := .spellcaster, attr := .light, normal := true } }

/-- 元素英雄 羽翼侠（Elemental HERO Avian）· 风属性 · 战士族 · 3 星 · 攻 1000 / 守 1000 · 通常怪兽 · 密码 21844576 -/
def elementalHEROAvian : Card :=
  { name := "元素英雄 羽翼侠", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .warrior, attr := .wind, normal := true }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 爆热女郎（Elemental HERO Burstinatrix）· 炎属性 · 战士族 · 3 星 · 攻 1200 / 守 800 · 通常怪兽 · 密码 58932615 -/
def elementalHEROBurstinatrix : Card :=
  { name := "元素英雄 爆热女郎", kind := .monster { level := 3, atk := 1200, dfn := 800, race := .warrior, attr := .fire, normal := true }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 黏土侠（Elemental HERO Clayman）· 地属性 · 战士族 · 4 星 · 攻 800 / 守 2000 · 通常怪兽 · 密码 84327329 -/
def elementalHEROClayman : Card :=
  { name := "元素英雄 黏土侠", kind := .monster { level := 4, atk := 800, dfn := 2000, race := .warrior, attr := .earth, normal := true }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 新宇侠（Elemental HERO Neos）· 光属性 · 战士族 · 7 星 · 攻 2500 / 守 2000 · 通常怪兽 · 密码 89943723 -/
def elementalHERONeos : Card :=
  { name := "元素英雄 新宇侠", kind := .monster { level := 7, atk := 2500, dfn := 2000, race := .warrior, attr := .light, normal := true }, series := ["Elemental HERO", "HERO", "Neos"] }

/-- 元素英雄 海洋侠（Elemental HERO Ocean）· 水属性 · 战士族 · 4 星 · 攻 1500 / 守 1200 · 效果怪兽 · 密码 37195861 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：1回合1次，自己准备阶段以自己的场上·墓地1只「英雄」怪兽为对象才能发动。那只自己的「英雄」怪兽回到持有者手卡。

Once per turn, during your Standby Phase: You can target 1 "HERO" monster you control or in your Graveyard; return that target to the hand. -/
def elementalHEROOcean : Card :=
  { name := "元素英雄 海洋侠", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .warrior, attr := .water }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 电光侠（Elemental HERO Sparkman）· 光属性 · 战士族 · 4 星 · 攻 1600 / 守 1400 · 通常怪兽 · 密码 20721928 -/
def elementalHEROSparkman : Card :=
  { name := "元素英雄 电光侠", kind := .monster { level := 4, atk := 1600, dfn := 1400, race := .warrior, attr := .light, normal := true }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 森林侠（Elemental HERO Woodsman）· 地属性 · 战士族 · 4 星 · 攻 1000 / 守 2000 · 效果怪兽 · 密码 75434695 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：1回合1次，自己准备阶段才能发动。选自己的卡组·墓地1张「融合」加入手卡。

Once per turn, during your Standby Phase: You can add 1 "Polymerization" from your Deck or Graveyard to your hand. -/
def elementalHEROWoodsman : Card :=
  { name := "元素英雄 森林侠", kind := .monster { level := 4, atk := 1000, dfn := 2000, race := .warrior, attr := .earth }, series := ["Elemental HERO", "HERO"] }

/-- 未熟的恶魔（Embryonic Beast）· 暗属性 · 恶魔族 · 2 星 · 攻 500 / 守 750 · 通常怪兽 · 密码 64154377 -/
def embryonicBeast : Card :=
  { name := "未熟的恶魔", kind := .monster { level := 2, atk := 500, dfn := 750, race := .fiend, attr := .dark, normal := true } }

/-- 水陆的帝王（Emperor of the Land and Sea）· 水属性 · 爬虫类族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 11250655 -/
def emperorOfTheLandAndSea : Card :=
  { name := "水陆的帝王", kind := .monster { level := 5, atk := 1800, dfn := 1500, race := .reptile, attr := .water, normal := true }, series := ["Monarch"] }

/-- 女帝螳螂（Empress Mantis）· 风属性 · 昆虫族 · 6 星 · 攻 2200 / 守 1400 · 通常怪兽 · 密码 58818411 -/
def empressMantis : Card :=
  { name := "女帝螳螂", kind := .monster { level := 6, atk := 2200, dfn := 1400, race := .insect, attr := .wind, normal := true } }

/-- 恍惚的人鱼（Enchanting Mermaid）· 水属性 · 鱼族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 75376965 -/
def enchantingMermaid : Card :=
  { name := "恍惚的人鱼", kind := .monster { level := 3, atk := 1200, dfn := 900, race := .fish, attr := .water, normal := true } }

/-- 入魔鬼·血石（Evilswarm Heliotrope）· 暗属性 · 岩石族 · 4 星 · 攻 1950 / 守 650 · 通常怪兽 · 密码 77542832 -/
def evilswarmHeliotrope : Card :=
  { name := "入魔鬼·血石", kind := .monster { level := 4, atk := 1950, dfn := 650, race := .rock, attr := .dark, normal := true }, series := ["lswarm"] }

/-- 复印者（Eyearmor）· 地属性 · 战士族 · 2 星 · 攻 600 / 守 500 · 通常怪兽 · 密码 64511793 -/
def eyearmor : Card :=
  { name := "复印者", kind := .monster { level := 2, atk := 600, dfn := 500, race := .warrior, attr := .earth, normal := true } }

/-- 妖精龙（Fairy Dragon）· 风属性 · 龙族 · 4 星 · 攻 1100 / 守 1200 · 通常怪兽 · 密码 20315854 -/
def fairyDragon : Card :=
  { name := "妖精龙", kind := .monster { level := 4, atk := 1100, dfn := 1200, race := .dragon, attr := .wind, normal := true }, series := ["Recolored counterpart"] }

/-- 泉之妖精（Fairy of the Fountain）· 水属性 · 水族 · 4 星 · 攻 1600 / 守 1100 · 通常怪兽 · 密码 81563416 -/
def fairyOfTheFountain : Card :=
  { name := "泉之妖精", kind := .monster { level := 4, atk := 1600, dfn := 1100, race := .aqua, attr := .water, normal := true }, series := ["Recolored counterpart"] }

/-- 妖精的赠礼（Fairy's Gift）· 光属性 · 魔法师族 · 4 星 · 攻 1400 / 守 1000 · 通常怪兽 · 密码 68401546 -/
def fairysGift : Card :=
  { name := "妖精的赠礼", kind := .monster { level := 4, atk := 1400, dfn := 1000, race := .spellcaster, attr := .light, normal := true } }

/-- 天使魔女（Fairywitch）· 暗属性 · 魔法师族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 37160778 -/
def fairywitch : Card :=
  { name := "天使魔女", kind := .monster { level := 3, atk := 800, dfn := 1000, race := .spellcaster, attr := .dark, normal := true } }

/-- 圣鸟（Faith Bird）· 风属性 · 鸟兽族 · 4 星 · 攻 1500 / 守 1100 · 通常怪兽 · 密码 75582395 -/
def faithBird : Card :=
  { name := "圣鸟", kind := .monster { level := 4, atk := 1500, dfn := 1100, race := .wingedBeast, attr := .wind, normal := true } }

/-- 小精怪（Feral Imp）· 暗属性 · 恶魔族 · 4 星 · 攻 1300 / 守 1400 · 通常怪兽 · 密码 41392891 -/
def feralImp : Card :=
  { name := "小精怪", kind := .monster { level := 4, atk := 1300, dfn := 1400, race := .fiend, attr := .dark, normal := true } }

/-- 恶魔乌贼（Fiend Kraken）· 水属性 · 水族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 77456781 -/
def fiendKraken : Card :=
  { name := "恶魔乌贼", kind := .monster { level := 4, atk := 1200, dfn := 1400, race := .aqua, attr := .water, normal := true } }

/-- 吸收绝对鸟（Fiend Reflection #1）· 风属性 · 鸟兽族 · 4 星 · 攻 1300 / 守 1400 · 通常怪兽 · 密码 68870276 -/
def fiendReflection1 : Card :=
  { name := "吸收绝对鸟", kind := .monster { level := 4, atk := 1300, dfn := 1400, race := .wingedBeast, attr := .wind, normal := true }, series := ["Recolored counterpart"] }

/-- 镜子幻象鸟（Fiend Reflection #2）· 光属性 · 鸟兽族 · 4 星 · 攻 1100 / 守 1400 · 通常怪兽 · 密码 2863439 -/
def fiendReflection2 : Card :=
  { name := "镜子幻象鸟", kind := .monster { level := 4, atk := 1100, dfn := 1400, race := .wingedBeast, attr := .light, normal := true } }

/-- 恶魔蝎（Fiend Scorpion）· 地属性 · 昆虫族 · 2 星 · 攻 900 / 守 200 · 通常怪兽 · 密码 26566878 -/
def fiendScorpion : Card :=
  { name := "恶魔蝎", kind := .monster { level := 2, atk := 900, dfn := 200, race := .insect, attr := .earth, normal := true } }

/-- 被诅咒的魔剑（Fiend Sword）· 暗属性 · 战士族 · 4 星 · 攻 1400 / 守 800 · 通常怪兽 · 密码 22855882 -/
def fiendSword : Card :=
  { name := "被诅咒的魔剑", kind := .monster { level := 4, atk := 1400, dfn := 800, race := .warrior, attr := .dark, normal := true } }

/-- 死者之腕（Fiend's Hand）· 暗属性 · 不死族 · 2 星 · 攻 600 / 守 600 · 通常怪兽 · 密码 52800428 -/
def fiendsHand : Card :=
  { name := "死者之腕", kind := .monster { level := 2, atk := 600, dfn := 600, race := .zombie, attr := .dark, normal := true } }

/-- 火眼（Fire Eye）· 炎属性 · 炎族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 88435542 -/
def fireEye : Card :=
  { name := "火眼", kind := .monster { level := 2, atk := 800, dfn := 600, race := .pyro, attr := .fire, normal := true } }

/-- 火焰乌贼（Fire Kraken）· 炎属性 · 水族 · 4 星 · 攻 1600 / 守 1500 · 通常怪兽 · 密码 46534755 -/
def fireKraken : Card :=
  { name := "火焰乌贼", kind := .monster { level := 4, atk := 1600, dfn := 1500, race := .aqua, attr := .fire, normal := true } }

/-- 火蛋白石头龙头领（Fire Opal Head）· 炎属性 · 恐龙族 · 6 星 · 攻 2500 / 守 1000 · 灵摆 · 通常怪兽 · 刻度 0 · 密码 28363749 -/
def fireOpalHead : Card :=
  { name := "火蛋白石头龙头领", kind := .monster { level := 6, atk := 2500, dfn := 1000, race := .dinosaur, attr := .fire, normal := true, scale := some 0 } }

/-- 火焰恶魔（Fire Reaper）· 暗属性 · 不死族 · 2 星 · 攻 700 / 守 500 · 通常怪兽 · 密码 53581214 -/
def fireReaper : Card :=
  { name := "火焰恶魔", kind := .monster { level := 2, atk := 700, dfn := 500, race := .zombie, attr := .dark, normal := true } }

/-- 火炎草（Firegrass）· 地属性 · 植物族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 53293545 -/
def firegrass : Card :=
  { name := "火炎草", kind := .monster { level := 2, atk := 700, dfn := 600, race := .plant, attr := .earth, normal := true } }

/-- 火翼飞马（Firewing Pegasus）· 炎属性 · 兽族 · 6 星 · 攻 2250 / 守 1800 · 通常怪兽 · 密码 27054370 -/
def firewingPegasus : Card :=
  { name := "火翼飞马", kind := .monster { level := 6, atk := 2250, dfn := 1800, race := .beast, attr := .fire, normal := true } }

/-- 炎之魔神（Fireyarou）· 炎属性 · 炎族 · 4 星 · 攻 1300 / 守 1000 · 通常怪兽 · 密码 71407486 -/
def fireyarou : Card :=
  { name := "炎之魔神", kind := .monster { level := 4, atk := 1300, dfn := 1000, race := .pyro, attr := .fire, normal := true } }

/-- 火焰地狱犬（Flame Cerebrus）· 炎属性 · 炎族 · 6 星 · 攻 2100 / 守 1800 · 通常怪兽 · 密码 60862676 -/
def flameCerebrus : Card :=
  { name := "火焰地狱犬", kind := .monster { level := 6, atk := 2100, dfn := 1800, race := .pyro, attr := .fire, normal := true } }

/-- 火焰杀手（Flame Champion）· 炎属性 · 炎族 · 5 星 · 攻 1900 / 守 1300 · 通常怪兽 · 密码 42599677 -/
def flameChampion : Card :=
  { name := "火焰杀手", kind := .monster { level := 5, atk := 1900, dfn := 1300, race := .pyro, attr := .fire, normal := true } }

/-- 火焰舞者（Flame Dancer）· 炎属性 · 炎族 · 2 星 · 攻 550 / 守 450 · 通常怪兽 · 密码 12883044 -/
def flameDancer : Card :=
  { name := "火焰舞者", kind := .monster { level := 2, atk := 550, dfn := 450, race := .pyro, attr := .fire, normal := true } }

/-- 火焰操纵者（Flame Manipulator）· 炎属性 · 魔法师族 · 3 星 · 攻 900 / 守 1000 · 通常怪兽 · 密码 34460851 -/
def flameManipulator : Card :=
  { name := "火焰操纵者", kind := .monster { level := 3, atk := 900, dfn := 1000, race := .spellcaster, attr := .fire, normal := true } }

/-- 焰虎（Flame Tiger）· 炎属性 · 兽族 · 4 星 · 攻 1800 / 守 0 · 效果怪兽 · 密码 66499018 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡在墓地存在，自己场上没有怪兽存在的场合，自己的抽卡阶段时作为进行通常抽卡的代替才能发动。这张卡从墓地特殊召唤。这个效果特殊召唤的这张卡从场上离开的场合从游戏中除外。

During your Draw Phase, if this card is in your Graveyard and you control no monsters, instead of conducting your normal draw: You can Special Summon this card, and if you do, banish it when it leaves the field. -/
def flameTiger : Card :=
  { name := "焰虎", kind := .monster { level := 4, atk := 1800, dfn := 0, race := .beast, attr := .fire } }

/-- 火焰毒蛇（Flame Viper）· 地属性 · 炎族 · 2 星 · 攻 400 / 守 450 · 通常怪兽 · 密码 2830619 -/
def flameViper : Card :=
  { name := "火焰毒蛇", kind := .monster { level := 2, atk := 400, dfn := 450, race := .pyro, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 炎狱护卫龙（Flamvell Guard）· 炎属性 · 龙族 · 1 星 · 攻 100 / 守 2000 · 调整 · 通常怪兽 · 密码 21615956 -/
def flamvellGuard : Card :=
  { name := "炎狱护卫龙", kind := .monster { level := 1, atk := 100, dfn := 2000, race := .dragon, attr := .fire, normal := true, tuner := true }, series := ["Flamvell"] }

/-- 闪光之骑士（Flash Knight）· 光属性 · 战士族 · 4 星 · 攻 1800 / 守 600 · 灵摆 · 通常怪兽 · 刻度 7 · 密码 17390179 -/
def flashKnight : Card :=
  { name := "闪光之骑士", kind := .monster { level := 4, atk := 1800, dfn := 600, race := .warrior, attr := .light, normal := true, scale := some 7 } }

/-- 飞鱼（Flying Fish）· 风属性 · 鱼族 · 4 星 · 攻 800 / 守 500 · 通常怪兽 · 密码 31987274 -/
def flyingFish : Card :=
  { name := "飞鱼", kind := .monster { level := 4, atk := 800, dfn := 500, race := .fish, attr := .wind, normal := true } }

/-- 飞螳螂（Flying Kamakiri #2）· 风属性 · 昆虫族 · 4 星 · 攻 1500 / 守 800 · 通常怪兽 · 密码 3134241 -/
def flyingKamakiri2 : Card :=
  { name := "飞螳螂", kind := .monster { level := 4, atk := 1500, dfn := 800, race := .insect, attr := .wind, normal := true } }

/-- 飞企鹅（Flying Penguin）· 水属性 · 水族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 5628232 -/
def flyingPenguin : Card :=
  { name := "飞企鹅", kind := .monster { level := 4, atk := 1200, dfn := 1000, race := .aqua, attr := .water, normal := true }, series := ["Penguin"] }

/-- 圆盘 姆斯基型（Flying Saucer Muusik'i）· 光属性 · 机械族 · 5 星 · 攻 1000 / 守 2000 · 效果怪兽 · 密码 97697678 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

只要这张卡在场上表侧表示存在，可以代替自己的抽卡阶段通常的抽卡，从卡组选择1张名字带有「外星」的卡加入手卡。

While this card is face-up on the field, you can select and add 1 "Alien" card from your Deck to your hand instead of conducting your normal draw during your Draw Phase. -/
def flyingSaucerMuusiki : Card :=
  { name := "圆盘 姆斯基型", kind := .monster { level := 5, atk := 1000, dfn := 2000, race := .machine, attr := .light } }

/-- 杀人熊猫（Frenzied Panda）· 地属性 · 兽族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 98818516 -/
def frenziedPanda : Card :=
  { name := "杀人熊猫", kind := .monster { level := 4, atk := 1200, dfn := 1000, race := .beast, attr := .earth, normal := true } }

/-- 前线观察员（Frontline Observer）· 地属性 · 机械族 · 4 星 · 攻 1000 / 守 1500 · 效果怪兽 · 密码 12451640 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：这张卡召唤成功的回合的结束阶段才能发动。从卡组把1只地属性灵摆怪兽加入手卡。
②：这张卡召唤成功的场合，下次的自己回合的结束阶段，把这张卡解放才能发动。从卡组把1只地属性怪兽加入手卡。

During the End Phase, if this card was Normal Summoned this turn: You can add 1 EARTH Pendulum Monster from your Deck to your hand. If this card was Normal Summoned, during the End Phase of the Summoning player's next turn: You can Tribute this card; add 1 EARTH monster from your Deck to your hand. -/
def frontlineObserver : Card :=
  { name := "前线观察员", kind := .monster { level := 4, atk := 1000, dfn := 1500, race := .machine, attr := .earth } }

/-- 冰霜腕龙（Frostosaurus）· 水属性 · 恐龙族 · 6 星 · 攻 2600 / 守 1700 · 通常怪兽 · 密码 6631034 -/
def frostosaurus : Card :=
  { name := "冰霜腕龙", kind := .monster { level := 6, atk := 2600, dfn := 1700, race := .dinosaur, attr := .water, normal := true } }

/-- 魔界植物（Fungi of the Musk）· 暗属性 · 恶魔族 · 1 星 · 攻 400 / 守 300 · 通常怪兽 · 密码 53830602 -/
def fungiOfTheMusk : Card :=
  { name := "魔界植物", kind := .monster { level := 1, atk := 400, dfn := 300, race := .fiend, attr := .dark, normal := true } }

/-- 齿轮战士（Gadget Soldier）· 炎属性 · 机械族 · 6 星 · 攻 1800 / 守 2000 · 通常怪兽 · 密码 86281779 -/
def gadgetSoldier : Card :=
  { name := "齿轮战士", kind := .monster { level := 6, atk := 1800, dfn := 2000, race := .machine, attr := .fire, normal := true }, series := ["Gadget"] }

/-- 魔蜥义豪（Gagagigo）· 水属性 · 爬虫类族 · 4 星 · 攻 1850 / 守 1000 · 通常怪兽 · 密码 49003308 -/
def gagagigo : Card :=
  { name := "魔蜥义豪", kind := .monster { level := 4, atk := 1850, dfn := 1000, race := .reptile, attr := .water, normal := true }, series := ["Gigo"] }

/-- 暗黑骑士 盖亚（Gaia The Fierce Knight）· 地属性 · 战士族 · 7 星 · 攻 2300 / 守 2100 · 通常怪兽 · 密码 6368038 -/
def gaiaTheFierceKnight : Card :=
  { name := "暗黑骑士 盖亚", kind := .monster { level := 7, atk := 2300, dfn := 2100, race := .warrior, attr := .earth, normal := true }, series := ["Gaia The Fierce Knight"] }

/-- 银河海蛇（Galaxy Serpent）· 光属性 · 龙族 · 2 星 · 攻 1000 / 守 0 · 调整 · 通常怪兽 · 密码 11066358 -/
def galaxySerpent : Card :=
  { name := "银河海蛇", kind := .monster { level := 2, atk := 1000, dfn := 0, race := .dragon, attr := .light, normal := true, tuner := true }, series := ["Galaxy"] }

/-- 迦楼加鲁之尸炼魔（Gallugallud the Endless Enigma）· 炎属性 · 恶魔族 · 6 星 · 攻 2000 / 守 2000 · 灵摆 · 通常怪兽 · 刻度 9 · 密码 32872239 -/
def gallugalludTheEndlessEnigma : Card :=
  { name := "迦楼加鲁之尸炼魔", kind := .monster { level := 6, atk := 2000, dfn := 2000, race := .fiend, attr := .fire, normal := true, scale := some 9 } }

/-- 磁石战士γ（Gamma The Magnet Warrior）· 地属性 · 岩石族 · 4 星 · 攻 1500 / 守 1800 · 通常怪兽 · 密码 11549357 -/
def gammaTheMagnetWarrior : Card :=
  { name := "磁石战士γ", kind := .monster { level := 4, atk := 1500, dfn := 1800, race := .rock, attr := .earth, normal := true }, series := ["Magnet", "Magnet Warrior", "Warrior"] }

/-- 蟹蛛（Ganigumo）· 地属性 · 昆虫族 · 2 星 · 攻 600 / 守 800 · 通常怪兽 · 密码 34536276 -/
def ganigumo : Card :=
  { name := "蟹蛛", kind := .monster { level := 2, atk := 600, dfn := 800, race := .insect, attr := .earth, normal := true } }

/-- 甘尼许巨象（Garnecia Elefantis）· 地属性 · 兽战士族 · 7 星 · 攻 2400 / 守 2000 · 通常怪兽 · 密码 49888191 -/
def garneciaElefantis : Card :=
  { name := "甘尼许巨象", kind := .monster { level := 7, atk := 2400, dfn := 2000, race := .beastWarrior, attr := .earth, normal := true } }

/-- 加鲁撒斯（Garoozis）· 炎属性 · 兽战士族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 14977074 -/
def garoozis : Card :=
  { name := "加鲁撒斯", kind := .monster { level := 5, atk := 1800, dfn := 1500, race := .beastWarrior, attr := .fire, normal := true } }

/-- 加尔瓦斯（Garvas）· 地属性 · 兽族 · 6 星 · 攻 2000 / 守 1700 · 通常怪兽 · 密码 69780745 -/
def garvas : Card :=
  { name := "加尔瓦斯", kind := .monster { level := 6, atk := 2000, dfn := 1700, race := .beast, attr := .earth, normal := true } }

/-- 地狱之门（Gate Deeg）· 暗属性 · 兽族 · 3 星 · 攻 700 / 守 800 · 通常怪兽 · 密码 49258578 -/
def gateDeeg : Card :=
  { name := "地狱之门", kind := .monster { level := 3, atk := 700, dfn := 800, race := .beast, attr := .dark, normal := true } }

/-- 看门人（Gatekeeper）· 暗属性 · 机械族 · 5 星 · 攻 1500 / 守 1800 · 通常怪兽 · 密码 19737320 -/
def gatekeeper : Card :=
  { name := "看门人", kind := .monster { level := 5, atk := 1500, dfn := 1800, race := .machine, attr := .dark, normal := true } }

/-- 幻兽王 加泽尔（Gazelle the King of Mythical Beasts）· 地属性 · 兽族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 5818798 -/
def gazelleTheKingOfMythicalBeasts : Card :=
  { name := "幻兽王 加泽尔", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .beast, attr := .earth, normal := true }, series := ["Chimera", "Phantom Beast"] }

/-- 宝石骑士·白晶（Gem-Knight Crystal）· 地属性 · 岩石族 · 7 星 · 攻 2450 / 守 1950 · 通常怪兽 · 密码 76908448 -/
def gemKnightCrystal : Card :=
  { name := "宝石骑士·白晶", kind := .monster { level := 7, atk := 2450, dfn := 1950, race := .rock, attr := .earth, normal := true }, series := ["Gem-", "Gem-Knight"] }

/-- 宝石骑士·红榴（Gem-Knight Garnet）· 地属性 · 炎族 · 4 星 · 攻 1900 / 守 0 · 通常怪兽 · 密码 91731841 -/
def gemKnightGarnet : Card :=
  { name := "宝石骑士·红榴", kind := .monster { level := 4, atk := 1900, dfn := 0, race := .pyro, attr := .earth, normal := true }, series := ["Gem-", "Gem-Knight"] }

/-- 宝石骑士·小琉（Gem-Knight Lapis）· 地属性 · 岩石族 · 3 星 · 攻 1200 / 守 100 · 通常怪兽 · 密码 99645428 -/
def gemKnightLapis : Card :=
  { name := "宝石骑士·小琉", kind := .monster { level := 3, atk := 1200, dfn := 100, race := .rock, attr := .earth, normal := true }, series := ["Gem-", "Gem-Knight"] }

/-- 宝石骑士·青玉（Gem-Knight Sapphire）· 地属性 · 水族 · 4 星 · 攻 0 / 守 2100 · 通常怪兽 · 密码 27126980 -/
def gemKnightSapphire : Card :=
  { name := "宝石骑士·青玉", kind := .monster { level := 4, atk := 0, dfn := 2100, race := .aqua, attr := .earth, normal := true }, series := ["Gem-", "Gem-Knight"] }

/-- 宝石骑士·黄碧（Gem-Knight Tourmaline）· 地属性 · 雷族 · 4 星 · 攻 1600 / 守 1800 · 通常怪兽 · 密码 54620698 -/
def gemKnightTourmaline : Card :=
  { name := "宝石骑士·黄碧", kind := .monster { level := 4, atk := 1600, dfn := 1800, race := .thunder, attr := .earth, normal := true }, series := ["Gem-", "Gem-Knight"] }

/-- 双生精灵（Gemini Elf）· 地属性 · 魔法师族 · 4 星 · 攻 1900 / 守 900 · 通常怪兽 · 密码 69140098 -/
def geminiElf : Card :=
  { name := "双生精灵", kind := .monster { level := 4, atk := 1900, dfn := 900, race := .spellcaster, attr := .earth, normal := true } }

/-- 基因狼人（Gene-Warped Warwolf）· 地属性 · 兽战士族 · 4 星 · 攻 2000 / 守 100 · 通常怪兽 · 密码 69247929 -/
def geneWarpedWarwolf : Card :=
  { name := "基因狼人", kind := .monster { level := 4, atk := 2000, dfn := 100, race := .beastWarrior, attr := .earth, normal := true } }

/-- 冰结界的虎将 健陀罗（General Gantala of the Ice Barrier）· 水属性 · 战士族 · 7 星 · 攻 2700 / 守 2000 · 效果怪兽 · 密码 53921056 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：自己结束阶段，以「冰结界的虎将 健陀罗」以外的自己墓地1只「冰结界」怪兽为对象才能发动。那只怪兽特殊召唤。

Once per turn, during your End Phase: You can target 1 "Ice Barrier" monster in your GY, except "General Gantala of the Ice Barrier"; Special Summon it. -/
def generalGantalaOfTheIceBarrier : Card :=
  { name := "冰结界的虎将 健陀罗", kind := .monster { level := 7, atk := 2700, dfn := 2000, race := .warrior, attr := .water }, series := ["Ice Barrier"] }

/-- 次世代控制员（Genex Controller）· 暗属性 · 机械族 · 3 星 · 攻 1400 / 守 1200 · 调整 · 通常怪兽 · 密码 68505803 -/
def genexController : Card :=
  { name := "次世代控制员", kind := .monster { level := 3, atk := 1400, dfn := 1200, race := .machine, attr := .dark, normal := true, tuner := true }, series := ["Genex"] }

/-- 次世代中子人（Genex Neutron）· 光属性 · 机械族 · 4 星 · 攻 1800 / 守 1200 · 效果怪兽 · 密码 19182751 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：这张卡召唤的回合的结束阶段才能发动。从卡组把1只机械族调整加入手卡。

Once per turn, during the End Phase, if this card was Normal Summoned this turn: You can add 1 Machine-Type Tuner monster from your Deck to your hand. -/
def genexNeutron : Card :=
  { name := "次世代中子人", kind := .monster { level := 4, atk := 1800, dfn := 1200, race := .machine, attr := .light }, series := ["Genex"] }

/-- 戏法师（Genin）· 光属性 · 魔法师族 · 3 星 · 攻 600 / 守 900 · 通常怪兽 · 密码 49370026 -/
def genin : Card :=
  { name := "戏法师", kind := .monster { level := 3, atk := 600, dfn := 900, race := .spellcaster, attr := .light, normal := true }, series := ["Fan-Made Cards"] }

/-- 杰尔尼亚（Gernia）· 暗属性 · 不死族 · 4 星 · 攻 1300 / 守 1200 · 效果怪兽 · 密码 77936940 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：场上的表侧表示的这张卡被对方的效果破坏送去墓地的场合，下次的自己准备阶段发动。这张卡从墓地特殊召唤。

Once per turn, during your next Standby Phase after this face-up card you control was destroyed by an opponent's card effect and sent to your GY: Special Summon it from your GY. -/
def gernia : Card :=
  { name := "杰尔尼亚", kind := .monster { level := 4, atk := 1300, dfn := 1200, race := .zombie, attr := .dark } }

/-- 贪食的食尸鬼（Ghoul with an Appetite）· 暗属性 · 不死族 · 4 星 · 攻 1600 / 守 1200 · 通常怪兽 · 密码 95265975 -/
def ghoulWithAnAppetite : Card :=
  { name := "贪食的食尸鬼", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .zombie, attr := .dark, normal := true }, series := ["Recolored counterpart"] }

/-- 吸血跳蚤（Giant Flea）· 地属性 · 昆虫族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 41762634 -/
def giantFlea : Card :=
  { name := "吸血跳蚤", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .insect, attr := .earth, normal := true } }

/-- 机械巨兵（Giant Mech-Soldier）· 地属性 · 机械族 · 6 星 · 攻 1750 / 守 1900 · 通常怪兽 · 密码 72299832 -/
def giantMechSoldier : Card :=
  { name := "机械巨兵", kind := .monster { level := 6, atk := 1750, dfn := 1900, race := .machine, attr := .earth, normal := true } }

/-- 海鳞蛇（Giant Red Seasnake）· 水属性 · 水族 · 4 星 · 攻 1800 / 守 800 · 通常怪兽 · 密码 58831685 -/
def giantRedSeasnake : Card :=
  { name := "海鳞蛇", kind := .monster { level := 4, atk := 1800, dfn := 800, race := .aqua, attr := .water, normal := true } }

/-- 冻土带的大蝎（Giant Scorpion of the Tundra）· 地属性 · 昆虫族 · 3 星 · 攻 1100 / 守 1000 · 通常怪兽 · 密码 41403766 -/
def giantScorpionOfTheTundra : Card :=
  { name := "冻土带的大蝎", kind := .monster { level := 3, atk := 1100, dfn := 1000, race := .insect, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 岩石巨兵（Giant Soldier of Stone）· 地属性 · 岩石族 · 3 星 · 攻 1300 / 守 2000 · 通常怪兽 · 密码 13039848 -/
def giantSoldierOfStone : Card :=
  { name := "岩石巨兵", kind := .monster { level := 3, atk := 1300, dfn := 2000, race := .rock, attr := .earth, normal := true } }

/-- 食火的大龟（Giant Turtle Who Feeds on Flames）· 水属性 · 水族 · 5 星 · 攻 1400 / 守 1800 · 通常怪兽 · 密码 96981563 -/
def giantTurtleWhoFeedsOnFlames : Card :=
  { name := "食火的大龟", kind := .monster { level := 5, atk := 1400, dfn := 1800, race := .aqua, attr := .water, normal := true }, series := ["Recolored counterpart"] }

/-- 歧蜥·魔蜥义豪（Giga Gagagigo）· 水属性 · 爬虫类族 · 5 星 · 攻 2450 / 守 1500 · 通常怪兽 · 密码 43793530 -/
def gigaGagagigo : Card :=
  { name := "歧蜥·魔蜥义豪", kind := .monster { level := 5, atk := 2450, dfn := 1500, race := .reptile, attr := .water, normal := true }, series := ["Gigo"] }

/-- 高科技狼（Giga-Tech Wolf）· 炎属性 · 机械族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 8471389 -/
def gigaTechWolf : Card :=
  { name := "高科技狼", kind := .monster { level := 4, atk := 1200, dfn := 1400, race := .machine, attr := .fire, normal := true } }

/-- 铁球巨人（Giganto）· 暗属性 · 机械族 · 5 星 · 攻 1700 / 守 1800 · 通常怪兽 · 密码 33621868 -/
def giganto : Card :=
  { name := "铁球巨人", kind := .monster { level := 5, atk := 1700, dfn := 1800, race := .machine, attr := .dark, normal := true } }

/-- 义豪灵蜥（Gigobyte）· 水属性 · 爬虫类族 · 1 星 · 攻 350 / 守 300 · 通常怪兽 · 密码 53776525 -/
def gigobyte : Card :=
  { name := "义豪灵蜥", kind := .monster { level := 1, atk := 350, dfn := 300, race := .reptile, attr := .water, normal := true }, series := ["Gigo"] }

/-- 屠杀巨灵（Gil Garth）· 暗属性 · 恶魔族 · 4 星 · 攻 1800 / 守 1200 · 通常怪兽 · 密码 38445524 -/
def gilGarth : Card :=
  { name := "屠杀巨灵", kind := .monster { level := 4, atk := 1800, dfn := 1200, race := .fiend, attr := .dark, normal := true } }

/-- 断头台锹甲（Girochin Kuwagata）· 风属性 · 昆虫族 · 4 星 · 攻 1700 / 守 1000 · 通常怪兽 · 密码 84620194 -/
def girochinKuwagata : Card :=
  { name := "断头台锹甲", kind := .monster { level := 4, atk := 1700, dfn := 1000, race := .insect, attr := .wind, normal := true } }

/-- 剑斗兽 独眼斗（Gladiator Beast Andal）· 地属性 · 兽战士族 · 4 星 · 攻 1900 / 守 1500 · 通常怪兽 · 密码 90582719 -/
def gladiatorBeastAndal : Card :=
  { name := "剑斗兽 独眼斗", kind := .monster { level := 4, atk := 1900, dfn := 1500, race := .beastWarrior, attr := .earth, normal := true }, series := ["Gladiator", "Gladiator Beast"] }

/-- 落空哥布林（Goblin Calligrapher）· 暗属性 · 恶魔族 · 1 星 · 攻 400 / 守 400 · 通常怪兽 · 密码 12057781 -/
def goblinCalligrapher : Card :=
  { name := "落空哥布林", kind := .monster { level := 1, atk := 400, dfn := 400, race := .fiend, attr := .dark, normal := true }, series := ["Goblin"] }

/-- 巨歧蜥·魔蜥义豪（Gogiga Gagagigo）· 水属性 · 爬虫类族 · 8 星 · 攻 2950 / 守 2800 · 通常怪兽 · 密码 39674352 -/
def gogigaGagagigo : Card :=
  { name := "巨歧蜥·魔蜥义豪", kind := .monster { level := 8, atk := 2950, dfn := 2800, race := .reptile, attr := .water, normal := true }, series := ["Gigo"] }

/-- 蟑螂球（Gokibore）· 地属性 · 昆虫族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 15367030 -/
def gokibore : Card :=
  { name := "蟑螂球", kind := .monster { level := 4, atk := 1200, dfn := 1400, race := .insect, attr := .earth, normal := true } }

/-- 黄金瓢虫（Golden Ladybug）· 光属性 · 昆虫族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 87102774 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己的准备阶段时，可以把手卡的这张卡给对方玩家观看，自己回复500基本分。这个效果使用的场合，直到结束阶段时把手卡的这张卡公开。这个效果1回合只能使用1次。

During your Standby Phase: You can reveal this card in your hand, and it will remain revealed until the end of this turn; gain 500 LP. -/
def goldenLadybug : Card :=
  { name := "黄金瓢虫", kind := .monster { level := 1, atk := 0, dfn := 0, race := .insect, attr := .light } }

/-- 钢铁魔人（Golgoil）· 地属性 · 机械族 · 4 星 · 攻 900 / 守 1600 · 通常怪兽 · 密码 7526150 -/
def golgoil : Card :=
  { name := "钢铁魔人", kind := .monster { level := 4, atk := 900, dfn := 1600, race := .machine, attr := .earth, normal := true } }

/-- 戈耳工蛋（Gorgon Egg）· 暗属性 · 恶魔族 · 3 星 · 攻 300 / 守 1300 · 通常怪兽 · 密码 11793047 -/
def gorgonEgg : Card :=
  { name := "戈耳工蛋", kind := .monster { level := 3, atk := 300, dfn := 1300, race := .fiend, attr := .dark, normal := true } }

/-- 超时空战斗机 V形蛇（Gradius）· 光属性 · 机械族 · 4 星 · 攻 1200 / 守 800 · 通常怪兽 · 密码 10992251 -/
def gradius : Card :=
  { name := "超时空战斗机 V形蛇", kind := .monster { level := 4, atk := 1200, dfn := 800, race := .machine, attr := .light, normal := true }, series := ["Konami Arcade Games"] }

/-- 假面咒术师 诅咒之喉（Grand Tiki Elder）· 暗属性 · 恶魔族 · 4 星 · 攻 1500 / 守 800 · 通常怪兽 · 密码 13676474 -/
def grandTikiElder : Card :=
  { name := "假面咒术师 诅咒之喉", kind := .monster { level := 4, atk := 1500, dfn := 800, race := .fiend, attr := .dark, normal := true }, series := ["Mask"] }

/-- 捕猎蛇（Grappler）· 水属性 · 爬虫类族 · 4 星 · 攻 1300 / 守 1200 · 通常怪兽 · 密码 2906250 -/
def grappler : Card :=
  { name := "捕猎蛇", kind := .monster { level := 4, atk := 1300, dfn := 1200, race := .reptile, attr := .water, normal := true } }

/-- 招手的墓场（Graveyard and the Hand of Invitation）· 暗属性 · 不死族 · 3 星 · 攻 700 / 守 900 · 通常怪兽 · 密码 27094595 -/
def graveyardAndTheHandOfInvitation : Card :=
  { name := "招手的墓场", kind := .monster { level := 3, atk := 700, dfn := 900, race := .zombie, attr := .dark, normal := true } }

/-- 大型肉畜（Great Angus）· 炎属性 · 兽族 · 4 星 · 攻 1800 / 守 600 · 通常怪兽 · 密码 11813953 -/
def greatAngus : Card :=
  { name := "大型肉畜", kind := .monster { level := 4, atk := 1800, dfn := 600, race := .beast, attr := .fire, normal := true } }

/-- 大嘴（Great Bill）· 地属性 · 兽族 · 4 星 · 攻 1250 / 守 1300 · 通常怪兽 · 密码 55691901 -/
def greatBill : Card :=
  { name := "大嘴", kind := .monster { level := 4, atk := 1250, dfn := 1300, race := .beast, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 大白鲨（Great White）· 水属性 · 鱼族 · 4 星 · 攻 1600 / 守 800 · 通常怪兽 · 密码 13429800 -/
def greatWhite : Card :=
  { name := "大白鲨", kind := .monster { level := 4, atk := 1600, dfn := 800, race := .fish, attr := .water, normal := true } }

/-- 绿树之灵王（Green Phantom King）· 地属性 · 植物族 · 3 星 · 攻 500 / 守 1600 · 通常怪兽 · 密码 22910685 -/
def greenPhantomKing : Card :=
  { name := "绿树之灵王", kind := .monster { level := 3, atk := 500, dfn := 1600, race := .plant, attr := .earth, normal := true } }

/-- 狮鹫兽卫（Griffore）· 地属性 · 兽族 · 4 星 · 攻 1200 / 守 1500 · 通常怪兽 · 密码 53829412 -/
def griffore : Card :=
  { name := "狮鹫兽卫", kind := .monster { level := 4, atk := 1200, dfn := 1500, race := .beast, attr := .earth, normal := true } }

/-- 陆战型战斗艇（Ground Attacker Bugroth）· 地属性 · 机械族 · 4 星 · 攻 1500 / 守 1000 · 通常怪兽 · 密码 58314394 -/
def groundAttackerBugroth : Card :=
  { name := "陆战型战斗艇", kind := .monster { level := 4, atk := 1500, dfn := 1000, race := .machine, attr := .earth, normal := true }, series := ["Bugroth"] }

/-- 杀人污泥（Gruesome Goo）· 水属性 · 水族 · 3 星 · 攻 1300 / 守 700 · 通常怪兽 · 密码 65623423 -/
def gruesomeGoo : Card :=
  { name := "杀人污泥", kind := .monster { level := 3, atk := 1300, dfn := 700, race := .aqua, attr := .water, normal := true }, series := ["Recolored counterpart"] }

/-- 冥界的番人（Guardian of the Labyrinth）· 地属性 · 战士族 · 4 星 · 攻 1000 / 守 1200 · 通常怪兽 · 密码 89272878 -/
def guardianOfTheLabyrinth : Card :=
  { name := "冥界的番人", kind := .monster { level := 4, atk := 1000, dfn := 1200, race := .warrior, attr := .earth, normal := true } }

/-- 王室前的守护者（Guardian of the Throne Room）· 光属性 · 机械族 · 4 星 · 攻 1650 / 守 1600 · 通常怪兽 · 密码 47879985 -/
def guardianOfTheThroneRoom : Card :=
  { name := "王室前的守护者", kind := .monster { level := 4, atk := 1650, dfn := 1600, race := .machine, attr := .light, normal := true }, series := ["Guardian"] }

/-- 守护龙 朱斯提亚（Guardragon Justicia）· 水属性 · 龙族 · 2 星 · 攻 0 / 守 2100 · 调整 · 通常怪兽 · 密码 11012154 -/
def guardragonJusticia : Card :=
  { name := "守护龙 朱斯提亚", kind := .monster { level := 2, atk := 0, dfn := 2100, race := .dragon, attr := .water, normal := true, tuner := true }, series := ["Guardragon"] }

/-- 舍利军贯（Gunkan Suship Shari）· 炎属性 · 水族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 24639891 -/
def gunkanSushipShari : Card :=
  { name := "舍利军贯", kind := .monster { level := 4, atk := 2000, dfn := 0, race := .aqua, attr := .fire, normal := true }, series := ["Gunkan"] }

/-- 逆转之女神（Gyakutenno Megami）· 光属性 · 天使族 · 6 星 · 攻 1800 / 守 2000 · 通常怪兽 · 密码 31122090 -/
def gyakutennoMegami : Card :=
  { name := "逆转之女神", kind := .monster { level := 6, atk := 1800, dfn := 2000, race := .fairy, attr := .light, normal := true } }

/-- 埴轮（Haniwa）· 地属性 · 岩石族 · 2 星 · 攻 500 / 守 500 · 通常怪兽 · 密码 84285623 -/
def haniwa : Card :=
  { name := "埴轮", kind := .monster { level := 2, atk := 500, dfn := 500, race := .rock, attr := .earth, normal := true } }

/-- 幸福恋人（Happy Lover）· 光属性 · 天使族 · 2 星 · 攻 800 / 守 500 · 通常怪兽 · 密码 99030164 -/
def happyLover : Card :=
  { name := "幸福恋人", kind := .monster { level := 2, atk := 800, dfn := 500, race := .fairy, attr := .light, normal := true } }

/-- 坚硬铠甲（Hard Armor）· 地属性 · 战士族 · 3 星 · 攻 300 / 守 1200 · 通常怪兽 · 密码 20060230 -/
def hardArmor : Card :=
  { name := "坚硬铠甲", kind := .monster { level := 3, atk := 300, dfn := 1200, race := .warrior, attr := .earth, normal := true }, series := ["Fan-Made Cards"] }

/-- 鹰身少女（Harpie Girl）· 风属性 · 鸟兽族 · 2 星 · 攻 500 / 守 500 · 通常怪兽 · 密码 34100324 -/
def harpieGirl : Card :=
  { name := "鹰身少女", kind := .monster { level := 2, atk := 500, dfn := 500, race := .wingedBeast, attr := .wind, normal := true }, series := ["Harpie"] }

/-- 鹰身女郎（Harpie Lady）· 风属性 · 鸟兽族 · 4 星 · 攻 1300 / 守 1400 · 通常怪兽 · 密码 76812113 -/
def harpieLady : Card :=
  { name := "鹰身女郎", kind := .monster { level := 4, atk := 1300, dfn := 1400, race := .wingedBeast, attr := .wind, normal := true }, series := ["Harpie", "Harpie Lady"] }

/-- 无头骑士（Headless Knight）· 地属性 · 恶魔族 · 4 星 · 攻 1450 / 守 1700 · 通常怪兽 · 密码 5434080 -/
def headlessKnight : Card :=
  { name := "无头骑士", kind := .monster { level := 4, atk := 1450, dfn := 1700, race := .fiend, attr := .earth, normal := true } }

/-- 大力独角仙（Hercules Beetle）· 地属性 · 昆虫族 · 5 星 · 攻 1500 / 守 2000 · 通常怪兽 · 密码 52584282 -/
def herculesBeetle : Card :=
  { name := "大力独角仙", kind := .monster { level := 5, atk := 1500, dfn := 2000, race := .insect, attr := .earth, normal := true } }

/-- 东方英雄（Hero of the East）· 地属性 · 战士族 · 3 星 · 攻 1100 / 守 1000 · 通常怪兽 · 密码 89987208 -/
def heroOfTheEast : Card :=
  { name := "东方英雄", kind := .monster { level := 3, atk := 1100, dfn := 1000, race := .warrior, attr := .earth, normal := true } }

/-- 响女（Hibikime）· 地属性 · 战士族 · 4 星 · 攻 1450 / 守 1000 · 通常怪兽 · 密码 64501875 -/
def hibikime : Card :=
  { name := "响女", kind := .monster { level := 4, atk := 1450, dfn := 1000, race := .warrior, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 神龙之圣刻印（Hieratic Seal of the Sun Dragon Overlord）· 光属性 · 龙族 · 8 星 · 攻 0 / 守 0 · 通常怪兽 · 密码 13140300 -/
def hieraticSealOfTheSunDragonOverlord : Card :=
  { name := "神龙之圣刻印", kind := .monster { level := 8, atk := 0, dfn := 0, race := .dragon, attr := .light, normal := true }, series := ["Hieratic"] }

/-- 满潮鱼人（High Tide Gyojin）· 水属性 · 水族 · 4 星 · 攻 1650 / 守 1300 · 通常怪兽 · 密码 54579801 -/
def highTideGyojin : Card :=
  { name := "满潮鱼人", kind := .monster { level := 4, atk := 1650, dfn := 1300, race := .aqua, attr := .water, normal := true }, series := ["Recolored counterpart"] }

/-- 史汀（Hinotama Soul）· 炎属性 · 炎族 · 2 星 · 攻 600 / 守 500 · 通常怪兽 · 密码 96851799 -/
def hinotamaSoul : Card :=
  { name := "史汀", kind := .monster { level := 2, atk := 600, dfn := 500, race := .pyro, attr := .fire, normal := true } }

/-- 海星葵（Hitodenchak）· 水属性 · 水族 · 2 星 · 攻 600 / 守 700 · 通常怪兽 · 密码 46718686 -/
def hitodenchak : Card :=
  { name := "海星葵", kind := .monster { level := 2, atk := 600, dfn := 700, race := .aqua, attr := .water, normal := true } }

/-- 独眼巨人（Hitotsu-Me Giant）· 地属性 · 兽战士族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 76184692 -/
def hitotsuMeGiant : Card :=
  { name := "独眼巨人", kind := .monster { level := 4, atk := 1200, dfn := 1000, race := .beastWarrior, attr := .earth, normal := true } }

/-- 全息投影者（Holograh）· 地属性 · 机械族 · 3 星 · 攻 1100 / 守 700 · 通常怪兽 · 密码 10859908 -/
def holograh : Card :=
  { name := "全息投影者", kind := .monster { level := 3, atk := 1100, dfn := 700, race := .machine, attr := .earth, normal := true } }

/-- 小鬼（Horn Imp）· 暗属性 · 恶魔族 · 4 星 · 攻 1300 / 守 1000 · 通常怪兽 · 密码 69669405 -/
def hornImp : Card :=
  { name := "小鬼", kind := .monster { level := 4, atk := 1300, dfn := 1000, race := .fiend, attr := .dark, normal := true } }

/-- 生命之沙漏（Hourglass of Life）· 光属性 · 天使族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 8783685 -/
def hourglassOfLife : Card :=
  { name := "生命之沙漏", kind := .monster { level := 2, atk := 700, dfn := 600, race := .fairy, attr := .light, normal := true } }

/-- 人形史莱姆（Humanoid Slime）· 水属性 · 水族 · 4 星 · 攻 800 / 守 2000 · 通常怪兽 · 密码 46821314 -/
def humanoidSlime : Card :=
  { name := "人形史莱姆", kind := .monster { level := 4, atk := 800, dfn := 2000, race := .aqua, attr := .water, normal := true }, series := ["Slime"] }

/-- 猎龙（Hunter Dragon）· 暗属性 · 龙族 · 3 星 · 攻 1700 / 守 100 · 通常怪兽 · 密码 96005454 -/
def hunterDragon : Card :=
  { name := "猎龙", kind := .monster { level := 3, atk := 1700, dfn := 100, race := .dragon, attr := .dark, normal := true } }

/-- 猎手蜘蛛（Hunter Spider）· 地属性 · 昆虫族 · 5 星 · 攻 1600 / 守 1400 · 通常怪兽 · 密码 80141480 -/
def hunterSpider : Card :=
  { name := "猎手蜘蛛", kind := .monster { level := 5, atk := 1600, dfn := 1400, race := .insect, attr := .earth, normal := true }, series := ["Recolored counterpart", "Spider"] }

/-- 飓风怪（Hurricail）· 风属性 · 魔法师族 · 2 星 · 攻 900 / 守 200 · 通常怪兽 · 密码 15042735 -/
def hurricail : Card :=
  { name := "飓风怪", kind := .monster { level := 2, atk := 900, dfn := 200, race := .spellcaster, attr := .wind, normal := true } }

/-- 冰（Hyo）· 水属性 · 战士族 · 3 星 · 攻 800 / 守 1200 · 通常怪兽 · 密码 38982356 -/
def hyo : Card :=
  { name := "冰", kind := .monster { level := 3, atk := 800, dfn := 1200, race := .warrior, attr := .water, normal := true } }

/-- 兵主部（Hyosube）· 水属性 · 水族 · 4 星 · 攻 1500 / 守 900 · 通常怪兽 · 密码 2118022 -/
def hyosube : Card :=
  { name := "兵主部", kind := .monster { level := 4, atk := 1500, dfn := 900, race := .aqua, attr := .water, normal := true }, series := ["Recolored counterpart"] }

/-- 钻石龙（Hyozanryu）· 光属性 · 龙族 · 7 星 · 攻 2100 / 守 2800 · 通常怪兽 · 密码 62397231 -/
def hyozanryu : Card :=
  { name := "钻石龙", kind := .monster { level := 7, atk := 2100, dfn := 2800, race := .dragon, attr := .light, normal := true }, series := ["Gem Dragon"] }

/-- 冻水（Ice Water）· 水属性 · 水族 · 3 星 · 攻 1150 / 守 900 · 通常怪兽 · 密码 20848593 -/
def iceWater : Card :=
  { name := "冻水", kind := .monster { level := 3, atk := 1150, dfn := 900, race := .aqua, attr := .water, normal := true } }

/-- 火马天龙（Ignihorse Dragonis）· 炎属性 · 海龙族 · 7 星 · 攻 2400 / 守 1000 · 通常怪兽 · 密码 28103028 -/
def ignihorseDragonis : Card :=
  { name := "火马天龙", kind := .monster { level := 7, atk := 2400, dfn := 1000, race := .seaSerpent, attr := .fire, normal := true } }

/-- 塞壬（Ill Witch）· 光属性 · 魔法师族 · 5 星 · 攻 1600 / 守 1500 · 通常怪兽 · 密码 81686058 -/
def illWitch : Card :=
  { name := "塞壬", kind := .monster { level := 5, atk := 1600, dfn := 1500, race := .spellcaster, attr := .light, normal := true }, series := ["Recolored counterpart"] }

/-- 无脸幻想师（Illusionist Faceless Mage）· 暗属性 · 魔法师族 · 5 星 · 攻 1200 / 守 2200 · 通常怪兽 · 密码 28546905 -/
def illusionistFacelessMage : Card :=
  { name := "无脸幻想师", kind := .monster { level := 5, atk := 1200, dfn := 2200, race := .spellcaster, attr := .dark, normal := true } }

/-- 大木人18（Inpachi）· 地属性 · 机械族 · 4 星 · 攻 1600 / 守 1900 · 通常怪兽 · 密码 97923414 -/
def inpachi : Card :=
  { name := "大木人18", kind := .monster { level := 4, atk := 1600, dfn := 1900, race := .machine, attr := .earth, normal := true }, series := ["Inpachi"] }

/-- 甲虫装甲骑士（Insect Knight）· 地属性 · 昆虫族 · 4 星 · 攻 1900 / 守 1500 · 通常怪兽 · 密码 35052053 -/
def insectKnight : Card :=
  { name := "甲虫装甲骑士", kind := .monster { level := 4, atk := 1900, dfn := 1500, race := .insect, attr := .earth, normal := true }, series := ["Indestructible Insects"] }

/-- 来自异次元的侵略者（Invader from Another Dimension）· 暗属性 · 恶魔族 · 4 星 · 攻 950 / 守 1400 · 通常怪兽 · 密码 28450915 -/
def invaderFromAnotherDimension : Card :=
  { name := "来自异次元的侵略者", kind := .monster { level := 4, atk := 950, dfn := 1400, race := .fiend, attr := .dark, normal := true }, series := ["D.D.", "Recolored counterpart"] }

/-- 岛龟（Island Turtle）· 水属性 · 水族 · 4 星 · 攻 1100 / 守 2000 · 通常怪兽 · 密码 4042268 -/
def islandTurtle : Card :=
  { name := "岛龟", kind := .monster { level := 4, atk := 1100, dfn := 2000, race := .aqua, attr := .water, normal := true } }

/-- 卫兵骑士（Jack's Knight）· 光属性 · 战士族 · 5 星 · 攻 1900 / 守 1000 · 通常怪兽 · 密码 90876561 -/
def jacksKnight : Card :=
  { name := "卫兵骑士", kind := .monster { level := 5, atk := 1900, dfn := 1000, race := .warrior, attr := .light, normal := true }, series := ["Three Musketeers of Face Cards"] }

/-- 水母（Jellyfish）· 水属性 · 水族 · 4 星 · 攻 1200 / 守 1500 · 通常怪兽 · 密码 14851496 -/
def jellyfish : Card :=
  { name := "水母", kind := .monster { level := 4, atk := 1200, dfn := 1500, race := .aqua, attr := .water, normal := true } }

/-- 软糖豆人（Jerry Beans Man）· 地属性 · 植物族 · 3 星 · 攻 1750 / 守 0 · 通常怪兽 · 密码 23635815 -/
def jerryBeansMan : Card :=
  { name := "软糖豆人", kind := .monster { level := 3, atk := 1750, dfn := 0, race := .plant, attr := .earth, normal := true } }

/-- 转职的魔镜（Job-Change Mirror）· 暗属性 · 恶魔族 · 3 星 · 攻 800 / 守 1300 · 通常怪兽 · 密码 55337339 -/
def jobChangeMirror : Card :=
  { name := "转职的魔镜", kind := .monster { level := 3, atk := 800, dfn := 1300, race := .fiend, attr := .dark, normal := true } }

/-- 街头眼艺幻术师（Jongleur-Ghoul Illusionist）· 暗属性 · 幻想魔族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 47894537 -/
def jongleurGhoulIllusionist : Card :=
  { name := "街头眼艺幻术师", kind := .monster { level := 4, atk := 2000, dfn := 0, race := .illusion, attr := .dark, normal := true } }

/-- 审判者（Judge Man）· 地属性 · 战士族 · 6 星 · 攻 2200 / 守 1500 · 通常怪兽 · 密码 30113682 -/
def judgeMan : Card :=
  { name := "审判者", kind := .monster { level := 6, atk := 2200, dfn := 1500, race := .warrior, attr := .earth, normal := true } }

/-- 朱罗纪恐兽（Jurrac Dino）· 炎属性 · 恐龙族 · 3 星 · 攻 1700 / 守 800 · 调整 · 效果怪兽 · 密码 17948378 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：这张卡战斗破坏对方怪兽的回合的结束阶段，把自己场上1只「朱罗纪」怪兽解放才能发动。自己抽2张。

Once during each player's End Phase, if this card destroyed an opponent's monster by battle this turn, you can Tribute 1 "Jurrac" monster to draw 2 cards. -/
def jurracDino : Card :=
  { name := "朱罗纪恐兽", kind := .monster { level := 3, atk := 1700, dfn := 800, race := .dinosaur, attr := .fire, tuner := true }, series := ["Jurrac"] }

/-- 打大喷嚏的河马龙（Kabazauls）· 水属性 · 恐龙族 · 4 星 · 攻 1700 / 守 1500 · 通常怪兽 · 密码 51934376 -/
def kabazauls : Card :=
  { name := "打大喷嚏的河马龙", kind := .monster { level := 4, atk := 1700, dfn := 1500, race := .dinosaur, attr := .water, normal := true } }

/-- 紫炎的影武者（Kagemusha of the Blue Flame）· 地属性 · 战士族 · 2 星 · 攻 800 / 守 400 · 通常怪兽 · 密码 15401633 -/
def kagemushaOfTheBlueFlame : Card :=
  { name := "紫炎的影武者", kind := .monster { level := 2, atk := 800, dfn := 400, race := .warrior, attr := .earth, normal := true }, series := ["Shien"] }

/-- 暗影战士（Kageningen）· 暗属性 · 战士族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 80600490 -/
def kageningen : Card :=
  { name := "暗影战士", kind := .monster { level := 2, atk := 800, dfn := 600, race := .warrior, attr := .dark, normal := true } }

/-- 海龙神（Kairyu-Shin）· 水属性 · 海龙族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 76634149 -/
def kairyuShin : Card :=
  { name := "海龙神", kind := .monster { level := 5, atk := 1800, dfn := 1500, race := .seaSerpent, attr := .water, normal := true }, series := ["Kairyu-Shin"] }

/-- 螳螂杀手（Kamakiriman）· 地属性 · 昆虫族 · 4 星 · 攻 1150 / 守 1400 · 通常怪兽 · 密码 68928540 -/
def kamakiriman : Card :=
  { name := "螳螂杀手", kind := .monster { level := 4, atk := 1150, dfn := 1400, race := .insect, attr := .earth, normal := true } }

/-- 女剑士 迦南（Kanan the Swordmistress）· 地属性 · 战士族 · 4 星 · 攻 1400 / 守 1400 · 通常怪兽 · 密码 12829151 -/
def kananTheSwordmistress : Card :=
  { name := "女剑士 迦南", kind := .monster { level := 4, atk := 1400, dfn := 1400, race := .warrior, attr := .earth, normal := true } }

/-- 甲壳蟹（Kanikabuto）· 水属性 · 水族 · 3 星 · 攻 650 / 守 900 · 通常怪兽 · 密码 84103702 -/
def kanikabuto : Card :=
  { name := "甲壳蟹", kind := .monster { level := 3, atk := 650, dfn := 900, race := .aqua, attr := .water, normal := true } }

/-- 复仇的河童（Kappa Avenger）· 水属性 · 水族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 48109103 -/
def kappaAvenger : Card :=
  { name := "复仇的河童", kind := .monster { level := 3, atk := 1200, dfn := 900, race := .aqua, attr := .water, normal := true } }

/-- 青虫（Kattapillar）· 地属性 · 昆虫族 · 1 星 · 攻 250 / 守 300 · 通常怪兽 · 密码 81179446 -/
def kattapillar : Card :=
  { name := "青虫", kind := .monster { level := 1, atk := 250, dfn := 300, race := .insect, attr := .earth, normal := true } }

/-- 风魔神-修迦（Kazejin）· 风属性 · 魔法师族 · 7 星 · 攻 2400 / 守 2200 · 效果怪兽 · 密码 62340868 · 诱发即时效果

①：只在这张卡在场上表侧表示存在才有1次，这张卡被攻击的伤害计算时，以1只攻击怪兽为对象才能发动。那只攻击怪兽的攻击力变成0。

Once while face-up on the field, during damage calculation in your opponent's turn, if this card is being attacked (Quick Effect): You can target the attacking monster; make that target's ATK 0 during damage calculation only. -/
def kazejin : Card :=
  { name := "风魔神-修迦", kind := .monster { level := 7, atk := 2400, dfn := 2200, race := .spellcaster, attr := .wind, quick := some { trigger := .damageCalc, effect := .zeroAttacker, once := true, oppTurn := true, attacked := true } } }

/-- 心钥妖精（Key Mace）· 光属性 · 天使族 · 1 星 · 攻 400 / 守 300 · 通常怪兽 · 密码 1929294 -/
def keyMace : Card :=
  { name := "心钥妖精", kind := .monster { level := 1, atk := 400, dfn := 300, race := .fairy, attr := .light, normal := true } }

/-- 心锁妖精（Key Mace #2）· 暗属性 · 恶魔族 · 4 星 · 攻 1050 / 守 1200 · 通常怪兽 · 密码 20541432 -/
def keyMace2 : Card :=
  { name := "心锁妖精", kind := .monster { level := 4, atk := 1050, dfn := 1200, race := .fiend, attr := .dark, normal := true }, series := ["Recolored counterpart"] }

/-- 杀人蜂（Killer Needle）· 风属性 · 昆虫族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 88979991 -/
def killerNeedle : Card :=
  { name := "杀人蜂", kind := .monster { level := 4, atk := 1200, dfn := 1000, race := .insect, attr := .wind, normal := true } }

/-- 烟之王（King Fog）· 暗属性 · 恶魔族 · 3 星 · 攻 1000 / 守 900 · 通常怪兽 · 密码 84686841 -/
def kingFog : Card :=
  { name := "烟之王", kind := .monster { level := 3, atk := 1000, dfn := 900, race := .fiend, attr := .dark, normal := true } }

/-- 暗魔界的霸王（King of Yamimakai）· 暗属性 · 恶魔族 · 5 星 · 攻 2000 / 守 1530 · 通常怪兽 · 密码 69455834 -/
def kingOfYamimakai : Card :=
  { name := "暗魔界的霸王", kind := .monster { level := 5, atk := 2000, dfn := 1530, race := .fiend, attr := .dark, normal := true }, series := ["PaniK's monsters"] }

/-- 核成孕妇蔷薇（Koa'ki Meiru Gravirose）· 炎属性 · 植物族 · 4 星 · 攻 1900 / 守 1300 · 效果怪兽 · 密码 41201555 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡的控制者在每次自己的结束阶段从手卡把1张「核成兽的钢核」送去墓地或把手卡1只植物族怪兽给对方观看。或者都不进行让这张卡破坏。自己的准备阶段时只有1次，可以从自己卡组把1只3星以下的怪兽送去墓地。

During each of your End Phases, destroy this card unless you send 1 "Iron Core of Koa'ki Meiru" from your hand to the Graveyard or reveal 1 Plant-Type monster in you hand. During each of your Standby Phases, you can send 1 Level 3 or lower monster from your Deck to your Graveyard. -/
def koakiMeiruGravirose : Card :=
  { name := "核成孕妇蔷薇", kind := .monster { level := 4, atk := 1900, dfn := 1300, race := .plant, attr := .fire }, series := ["Koa'ki Meiru", "Rose"] }

/-- 核成守护者（Koa'ki Meiru Guardian）· 地属性 · 岩石族 · 4 星 · 攻 1900 / 守 1200 · 效果怪兽 · 密码 45041488 · 诱发即时效果 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡的控制者在每次自己结束阶段从手卡把1张「核成兽的钢核」送去墓地、把手卡1只岩石族怪兽给对方观看或把这张卡破坏。
①：怪兽的效果发动时，把这张卡解放才能发动。那个发动无效并破坏。

During each of your End Phases, destroy this card unless you send 1 "Iron Core of Koa'ki Meiru" from your hand to the GY or reveal 1 Rock monster in your hand. When a monster effect is activated (Quick Effect): You can Tribute this card; negate the activation, and if you do, destroy that monster. -/
def koakiMeiruGuardian : Card :=
  { name := "核成守护者", kind := .monster { level := 4, atk := 1900, dfn := 1200, race := .rock, attr := .earth, quick := some { trigger := (.monsterEffect false), effect := .negateActivation false, tribute := true } }, series := ["Koa'ki Meiru", "Guardian"] }

/-- 魔物狩人（Kojikocy）· 地属性 · 战士族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 1184620 -/
def kojikocy : Card :=
  { name := "魔物狩人", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .warrior, attr := .earth, normal := true } }

/-- 屎壳郎（Korogashi）· 地属性 · 昆虫族 · 2 星 · 攻 550 / 守 400 · 通常怪兽 · 密码 32569498 -/
def korogashi : Card :=
  { name := "屎壳郎", kind := .monster { level := 2, atk := 550, dfn := 400, race := .insect, attr := .earth, normal := true } }

/-- 恶魔龙（Koumori Dragon）· 暗属性 · 龙族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 67724379 -/
def koumoriDragon : Card :=
  { name := "恶魔龙", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .dragon, attr := .dark, normal := true } }

/-- 平庸鬼（Kozaky）· 暗属性 · 恶魔族 · 1 星 · 攻 400 / 守 400 · 通常怪兽 · 密码 99171160 -/
def kozaky : Card :=
  { name := "平庸鬼", kind := .monster { level := 1, atk := 400, dfn := 400, race := .fiend, attr := .dark, normal := true } }

/-- 鳄鱼人（Krokodilus）· 水属性 · 爬虫类族 · 4 星 · 攻 1100 / 守 1200 · 通常怪兽 · 密码 76512652 -/
def krokodilus : Card :=
  { name := "鳄鱼人", kind := .monster { level := 4, atk := 1100, dfn := 1200, race := .reptile, attr := .water, normal := true } }

/-- 蜘蛛男（Kumootoko）· 地属性 · 昆虫族 · 3 星 · 攻 700 / 守 1400 · 通常怪兽 · 密码 56283725 -/
def kumootoko : Card :=
  { name := "蜘蛛男", kind := .monster { level := 3, atk := 700, dfn := 1400, race := .insect, attr := .earth, normal := true } }

/-- 鸭人（Kurama）· 风属性 · 鸟兽族 · 3 星 · 攻 800 / 守 800 · 通常怪兽 · 密码 85705804 -/
def kurama : Card :=
  { name := "鸭人", kind := .monster { level := 3, atk := 800, dfn := 800, race := .wingedBeast, attr := .wind, normal := true } }

/-- 盗贼栗子（Kuribandit）· 暗属性 · 恶魔族 · 3 星 · 攻 1000 / 守 700 · 效果怪兽 · 密码 16404809 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：这张卡召唤的回合的结束阶段，把这张卡解放才能发动。从自己卡组上面把5张卡翻开。可以从那之中选1张魔法·陷阱卡加入手卡。剩下的卡送去墓地。

During the End Phase, if this card was Normal Summoned this turn: You can Tribute this card; excavate the top 5 cards of your Deck, you can add 1 excavated Spell/Trap to your hand, also send the remaining cards to the GY. -/
def kuribandit : Card :=
  { name := "盗贼栗子", kind := .monster { level := 3, atk := 1000, dfn := 700, race := .fiend, attr := .dark } }

/-- 锹甲阿尔法（Kuwagata α）· 地属性 · 昆虫族 · 4 星 · 攻 1250 / 守 1000 · 通常怪兽 · 密码 60802233 -/
def kuwagata : Card :=
  { name := "锹甲阿尔法", kind := .monster { level := 4, atk := 1250, dfn := 1000, race := .insect, attr := .earth, normal := true } }

/-- 灯之魔精（La Jinn the Mystical Genie of the Lamp）· 暗属性 · 恶魔族 · 4 星 · 攻 1800 / 守 1000 · 通常怪兽 · 密码 97590747 -/
def laJinnTheMysticalGenieOfTheLamp : Card :=
  { name := "灯之魔精", kind := .monster { level := 4, atk := 1800, dfn := 1000, race := .fiend, attr := .dark, normal := true } }

/-- 雷云怪（LaLa Li-oon）· 风属性 · 雷族 · 2 星 · 攻 600 / 守 600 · 通常怪兽 · 密码 9430387 -/
def laLaLiOon : Card :=
  { name := "雷云怪", kind := .monster { level := 2, atk := 600, dfn := 600, race := .thunder, attr := .wind, normal := true } }

/-- 月之魔法师（LaMoon）· 光属性 · 魔法师族 · 5 星 · 攻 1200 / 守 1700 · 通常怪兽 · 密码 75850803 -/
def laMoon : Card :=
  { name := "月之魔法师", kind := .monster { level := 5, atk := 1200, dfn := 1700, race := .spellcaster, attr := .light, normal := true } }

/-- 拉长石龙（Labradorite Dragon）· 暗属性 · 龙族 · 6 星 · 攻 0 / 守 2400 · 调整 · 通常怪兽 · 密码 62514770 -/
def labradoriteDragon : Card :=
  { name := "拉长石龙", kind := .monster { level := 6, atk := 0, dfn := 2400, race := .dragon, attr := .dark, normal := true, tuner := true }, series := ["Gem Dragon"] }

/-- 迷宫壁（Labyrinth Wall）· 地属性 · 岩石族 · 5 星 · 攻 0 / 守 3000 · 通常怪兽 · 密码 67284908 -/
def labyrinthWall : Card :=
  { name := "迷宫壁", kind := .monster { level := 5, atk := 0, dfn := 3000, race := .rock, attr := .earth, normal := true }, series := ["Labyrinth Wall"] }

/-- 高等女祭司（Lady of Faith）· 光属性 · 魔法师族 · 3 星 · 攻 1100 / 守 800 · 通常怪兽 · 密码 17358176 -/
def ladyOfFaith : Card :=
  { name := "高等女祭司", kind := .monster { level := 3, atk := 1100, dfn := 800, race := .spellcaster, attr := .light, normal := true }, series := ["Recolored counterpart"] }

/-- 拉瓦斯（Larvas）· 地属性 · 兽族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 94675535 -/
def larvas : Card :=
  { name := "拉瓦斯", kind := .monster { level := 3, atk := 800, dfn := 1000, race := .beast, attr := .earth, normal := true }, series := ["Fan-Made Cards"] }

/-- 笑花（Laughing Flower）· 地属性 · 植物族 · 2 星 · 攻 900 / 守 500 · 通常怪兽 · 密码 42591472 -/
def laughingFlower : Card :=
  { name := "笑花", kind := .monster { level := 2, atk := 900, dfn := 500, race := .plant, attr := .earth, normal := true } }

/-- TM-1火箭炮蜘蛛（Launcher Spider）· 炎属性 · 机械族 · 7 星 · 攻 2200 / 守 2500 · 通常怪兽 · 密码 87322377 -/
def launcherSpider : Card :=
  { name := "TM-1火箭炮蜘蛛", kind := .monster { level := 7, atk := 2200, dfn := 2500, race := .machine, attr := .fire, normal := true } }

/-- 被封印者的左腕（Left Arm of the Forbidden One）· 暗属性 · 魔法师族 · 1 星 · 攻 200 / 守 300 · 通常怪兽 · 密码 7902349 -/
def leftArmOfTheForbiddenOne : Card :=
  { name := "被封印者的左腕", kind := .monster { level := 1, atk := 200, dfn := 300, race := .spellcaster, attr := .dark, normal := true }, series := ["Forbidden One"] }

/-- 被封印者的左足（Left Leg of the Forbidden One）· 暗属性 · 魔法师族 · 1 星 · 攻 200 / 守 300 · 通常怪兽 · 密码 44519536 -/
def leftLegOfTheForbiddenOne : Card :=
  { name := "被封印者的左足", kind := .monster { level := 1, atk := 200, dfn := 300, race := .spellcaster, attr := .dark, normal := true }, series := ["Forbidden One"] }

/-- 传说的决斗场（Legendary Dueling Field）· 地属性 · 机械族 · 5 星 · 攻 0 / 守 3000 · 通常怪兽 · 密码 55343172 -/
def legendaryDuelingField : Card :=
  { name := "传说的决斗场", kind := .monster { level := 5, atk := 0, dfn := 3000, race := .machine, attr := .earth, normal := true } }

/-- 传说的恶魔（Legendary Fiend）· 暗属性 · 恶魔族 · 6 星 · 攻 1500 / 守 1800 · 效果怪兽 · 密码 99747800 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：自己准备阶段发动。这张卡的攻击力上升700。

Once per turn, during your Standby Phase: This card gains 700 ATK. -/
def legendaryFiend : Card :=
  { name := "传说的恶魔", kind := .monster { level := 6, atk := 1500, dfn := 1800, race := .fiend, attr := .dark } }

/-- 狮子男巫（Leo Wizard）· 地属性 · 魔法师族 · 5 星 · 攻 1350 / 守 1200 · 通常怪兽 · 密码 4392470 -/
def leoWizard : Card :=
  { name := "狮子男巫", kind := .monster { level := 5, atk := 1350, dfn := 1200, race := .spellcaster, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 狮子王（Leogun）· 地属性 · 兽族 · 5 星 · 攻 1750 / 守 1550 · 通常怪兽 · 密码 10538007 -/
def leogun : Card :=
  { name := "狮子王", kind := .monster { level := 5, atk := 1750, dfn := 1550, race := .beast, attr := .earth, normal := true } }

/-- 骑狮机兽（Leotron）· 地属性 · 电子界族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 47226949 -/
def leotron : Card :=
  { name := "骑狮机兽", kind := .monster { level := 4, atk := 2000, dfn := 0, race := .cyberse, attr := .earth, normal := true } }

/-- 下级龙（Lesser Dragon）· 风属性 · 龙族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 55444629 -/
def lesserDragon : Card :=
  { name := "下级龙", kind := .monster { level := 4, atk := 1200, dfn := 1000, race := .dragon, attr := .wind, normal := true }, series := ["Recolored counterpart"] }

/-- 带来光明的使者 路西法（Light Bringer Lucifer）· 暗属性 · 天使族 · 6 星 · 攻 2600 / 守 1800 · 通常怪兽 · 密码 21251800 -/
def lightBringerLucifer : Card :=
  { name := "带来光明的使者 路西法", kind := .monster { level := 6, atk := 2600, dfn := 1800, race := .fairy, attr := .dark, normal := true } }

/-- 雷鳗（Lightning Conger）· 水属性 · 雷族 · 3 星 · 攻 350 / 守 750 · 通常怪兽 · 密码 27671321 -/
def lightningConger : Card :=
  { name := "雷鳗", kind := .monster { level := 3, atk := 350, dfn := 750, race := .thunder, attr := .water, normal := true } }

/-- 液体兽（Liquid Beast）· 水属性 · 水族 · 3 星 · 攻 950 / 守 800 · 通常怪兽 · 密码 93108297 -/
def liquidBeast : Card :=
  { name := "液体兽", kind := .monster { level := 3, atk := 950, dfn := 800, race := .aqua, attr := .water, normal := true }, series := ["Recolored counterpart"] }

/-- 青玉眼怪（Lisark）· 地属性 · 兽族 · 4 星 · 攻 1300 / 守 1300 · 通常怪兽 · 密码 55210709 -/
def lisark : Card :=
  { name := "青玉眼怪", kind := .monster { level := 4, atk := 1300, dfn := 1300, race := .beast, attr := .earth, normal := true } }

/-- 小霸王龙（Little D）· 地属性 · 恐龙族 · 3 星 · 攻 1100 / 守 700 · 通常怪兽 · 密码 42625254 -/
def littleD : Card :=
  { name := "小霸王龙", kind := .monster { level := 3, atk := 1100, dfn := 700, race := .dinosaur, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 小翼守卫（Little-Winguard）· 风属性 · 战士族 · 4 星 · 攻 1400 / 守 1800 · 效果怪兽 · 密码 90790253 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡在自己的结束阶段时可以变更表示形式1次。

Once per turn, during your End Phase: You can change the battle position of this card. -/
def littleWinguard : Card :=
  { name := "小翼守卫", kind := .monster { level := 4, atk := 1400, dfn := 1800, race := .warrior, attr := .wind } }

/-- 有生命的花瓶（Living Vase）· 地属性 · 植物族 · 3 星 · 攻 900 / 守 1100 · 通常怪兽 · 密码 34320307 -/
def livingVase : Card :=
  { name := "有生命的花瓶", kind := .monster { level := 3, atk := 900, dfn := 1100, race := .plant, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 蜥蜴兵（Lizard Soldier）· 风属性 · 龙族 · 3 星 · 攻 1100 / 守 800 · 通常怪兽 · 密码 20831168 -/
def lizardSoldier : Card :=
  { name := "蜥蜴兵", kind := .monster { level := 3, atk := 1100, dfn := 800, race := .dragon, attr := .wind, normal := true } }

/-- 杰米亚之神（Lord of Zemia）· 暗属性 · 恶魔族 · 4 星 · 攻 1300 / 守 1000 · 通常怪兽 · 密码 81618817 -/
def lordOfZemia : Card :=
  { name := "杰米亚之神", kind := .monster { level := 4, atk := 1300, dfn := 1000, race := .fiend, attr := .dark, normal := true } }

/-- 神灯魔人（Lord of the Lamp）· 暗属性 · 恶魔族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 99510761 -/
def lordOfTheLamp : Card :=
  { name := "神灯魔人", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .fiend, attr := .dark, normal := true }, series := ["Djinn"] }

/-- 神圣能量（Lucky Trinket）· 光属性 · 魔法师族 · 2 星 · 攻 600 / 守 800 · 通常怪兽 · 密码 3985011 -/
def luckyTrinket : Card :=
  { name := "神圣能量", kind := .monster { level := 2, atk := 600, dfn := 800, race := .spellcaster, attr := .light, normal := true } }

/-- 月之女神 艾露塞姆（Lunar Queen Elzaim）· 光属性 · 天使族 · 3 星 · 攻 750 / 守 1100 · 通常怪兽 · 密码 62210247 -/
def lunarQueenElzaim : Card :=
  { name := "月之女神 艾露塞姆", kind := .monster { level := 3, atk := 750, dfn := 1100, race := .fairy, attr := .light, normal := true } }

/-- 太空咒语兔（Lunar Rabbit Omajinai）· 光属性 · 魔法师族 · 1 星 · 攻 0 / 守 1500 · 调整 · 通常怪兽 · 密码 47643326 -/
def lunarRabbitOmajinai : Card :=
  { name := "太空咒语兔", kind := .monster { level := 1, atk := 0, dfn := 1500, race := .spellcaster, attr := .light, normal := true, tuner := true } }

/-- 蓝宝石龙（Luster Dragon）· 风属性 · 龙族 · 4 星 · 攻 1900 / 守 1600 · 通常怪兽 · 密码 11091375 -/
def lusterDragon : Card :=
  { name := "蓝宝石龙", kind := .monster { level := 4, atk := 1900, dfn := 1600, race := .dragon, attr := .wind, normal := true }, series := ["Gem Dragon"] }

/-- 绿宝石龙（Luster Dragon #2）· 风属性 · 龙族 · 6 星 · 攻 2400 / 守 1400 · 通常怪兽 · 密码 17658803 -/
def lusterDragon2 : Card :=
  { name := "绿宝石龙", kind := .monster { level := 6, atk := 2400, dfn := 1400, race := .dragon, attr := .wind, normal := true }, series := ["Gem Dragon"] }

/-- 磁力战士1号（M-Warrior #1）· 地属性 · 战士族 · 3 星 · 攻 1000 / 守 500 · 通常怪兽 · 密码 56342351 -/
def mWarrior1 : Card :=
  { name := "磁力战士1号", kind := .monster { level := 3, atk := 1000, dfn := 500, race := .warrior, attr := .earth, normal := true } }

/-- 磁力战士2号（M-Warrior #2）· 地属性 · 战士族 · 3 星 · 攻 500 / 守 1000 · 通常怪兽 · 密码 92731455 -/
def mWarrior2 : Card :=
  { name := "磁力战士2号", kind := .monster { level := 3, atk := 500, dfn := 1000, race := .warrior, attr := .earth, normal := true } }

/-- 魔加农（Mabarrel）· 暗属性 · 恶魔族 · 5 星 · 攻 1700 / 守 1400 · 通常怪兽 · 密码 98795934 -/
def mabarrel : Card :=
  { name := "魔加农", kind := .monster { level := 5, atk := 1700, dfn := 1400, race := .fiend, attr := .dark, normal := true } }

/-- 机器攻击者（Machine Attacker）· 地属性 · 机械族 · 5 星 · 攻 1600 / 守 1300 · 通常怪兽 · 密码 38116136 -/
def machineAttacker : Card :=
  { name := "机器攻击者", kind := .monster { level := 5, atk := 1600, dfn := 1300, race := .machine, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 暗黑之狂犬（Mad Dog of Darkness）· 暗属性 · 兽族 · 4 星 · 攻 1900 / 守 1400 · 通常怪兽 · 密码 79182538 -/
def madDogOfDarkness : Card :=
  { name := "暗黑之狂犬", kind := .monster { level := 4, atk := 1900, dfn := 1400, race := .beast, attr := .dark, normal := true }, series := ["Dog Marron"] }

/-- 狂怒龙虾（Mad Lobster）· 水属性 · 水族 · 3 星 · 攻 1700 / 守 1000 · 通常怪兽 · 密码 97240270 -/
def madLobster : Card :=
  { name := "狂怒龙虾", kind := .monster { level := 3, atk := 1700, dfn := 1000, race := .aqua, attr := .water, normal := true } }

/-- 魔人铳（Madjinn Gunn）· 暗属性 · 恶魔族 · 2 星 · 攻 600 / 守 800 · 通常怪兽 · 密码 43905751 -/
def madjinnGunn : Card :=
  { name := "魔人铳", kind := .monster { level := 2, atk := 600, dfn := 800, race := .fiend, attr := .dark, normal := true } }

/-- 魔法幽灵（Magical Ghost）· 暗属性 · 不死族 · 4 星 · 攻 1300 / 守 1400 · 通常怪兽 · 密码 46474915 -/
def magicalGhost : Card :=
  { name := "魔法幽灵", kind := .monster { level := 4, atk := 1300, dfn := 1400, race := .zombie, attr := .dark, normal := true } }

/-- 月光少女（Maiden of the Moonlight）· 光属性 · 魔法师族 · 4 星 · 攻 1500 / 守 1300 · 通常怪兽 · 密码 79629370 -/
def maidenOfTheMoonlight : Card :=
  { name := "月光少女", kind := .monster { level := 4, atk := 1500, dfn := 1300, race := .spellcaster, attr := .light, normal := true }, series := ["Recolored counterpart"] }

/-- 增幅的恶意（Malice Ascendant）· 暗属性 · 不死族 · 4 星 · 攻 700 / 守 1000 · 效果怪兽 · 密码 14255590 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

只要这张卡在场上表侧表示存在，对方回合的准备阶段时自己墓地存在的「增幅的恶意」的数量的对方卡组最上面的卡送去墓地。

During your opponent's Standby Phase, send 1 card from the top of their Deck to the Graveyard for each "Malice Ascendant" in your Graveyard. -/
def maliceAscendant : Card :=
  { name := "增幅的恶意", kind := .monster { level := 4, atk := 700, dfn := 1000, race := .zombie, attr := .dark } }

/-- 怨念之杀人人偶（Malice Doll of Demise）· 暗属性 · 恶魔族 · 4 星 · 攻 1600 / 守 1700 · 效果怪兽 · 密码 72657739 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡因永续魔法的效果从场上送去墓地的场合，自己的回合的准备阶段时从墓地特殊召唤。

During your next Standby Phase after this card was sent from the field to the Graveyard by the effect of a Continuous Spell Card: Special Summon this card from the Graveyard. -/
def maliceDollOfDemise : Card :=
  { name := "怨念之杀人人偶", kind := .monster { level := 4, atk := 1600, dfn := 1700, race := .fiend, attr := .dark } }

/-- 猛犸的墓场（Mammoth Graveyard）· 地属性 · 恐龙族 · 3 星 · 攻 1200 / 守 800 · 通常怪兽 · 密码 40374923 -/
def mammothGraveyard : Card :=
  { name := "猛犸的墓场", kind := .monster { level := 3, atk := 1200, dfn := 800, race := .dinosaur, attr := .earth, normal := true } }

/-- 食人花（Man Eater）· 地属性 · 植物族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 93553943 -/
def manEater : Card :=
  { name := "食人花", kind := .monster { level := 2, atk := 800, dfn := 600, race := .plant, attr := .earth, normal := true } }

/-- 食人植物（Man-Eating Plant）· 地属性 · 植物族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 49127943 -/
def manEatingPlant : Card :=
  { name := "食人植物", kind := .monster { level := 2, atk := 800, dfn := 600, race := .plant, attr := .earth, normal := true } }

/-- 食人宝石箱（Man-Eating Treasure Chest）· 暗属性 · 恶魔族 · 4 星 · 攻 1600 / 守 1000 · 通常怪兽 · 密码 13723605 -/
def manEatingTreasureChest : Card :=
  { name := "食人宝石箱", kind := .monster { level := 4, atk := 1600, dfn := 1000, race := .fiend, attr := .dark, normal := true } }

/-- 曼陀林草龙（Mandragon）· 地属性 · 植物族 · 5 星 · 攻 2500 / 守 1000 · 灵摆 · 通常怪兽 · 刻度 2 · 密码 19474136 -/
def mandragon : Card :=
  { name := "曼陀林草龙", kind := .monster { level := 5, atk := 2500, dfn := 1000, race := .plant, attr := .earth, normal := true, scale := some 2 } }

/-- 暗黑之蝎尾狮（Manticore of Darkness）· 炎属性 · 兽战士族 · 6 星 · 攻 2300 / 守 1000 · 效果怪兽 · 密码 77121851 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡被送去墓地的回合的结束阶段时，从自己的手卡·场上把1只兽族·兽战士族·鸟兽族怪兽送去墓地才能发动。这张卡从墓地特殊召唤。

During the End Phase, if this card is in the GY because it was sent there this turn: You can send 1 Beast, Beast-Warrior, or Winged Beast monster from your hand or face-up field to the GY; Special Summon this card from your GY. -/
def manticoreOfDarkness : Card :=
  { name := "暗黑之蝎尾狮", kind := .monster { level := 6, atk := 2300, dfn := 1000, race := .beastWarrior, attr := .fire } }

/-- 魔力吸收球体（Maryokutai）· 水属性 · 水族 · 3 星 · 攻 900 / 守 900 · 效果怪兽 · 密码 71466592 · 诱发即时效果

对方把魔法卡发动时，可以把自己场上表侧表示存在的这张卡解放，那个发动无效并破坏。这个效果在对方回合才能发动。

During your opponent's turn, when your opponent activates a Spell Card (Quick Effect): You can Tribute this card; negate the activation, and if you do, destroy it. -/
def maryokutai : Card :=
  { name := "魔力吸收球体", kind := .monster { level := 3, atk := 900, dfn := 900, race := .aqua, attr := .water, quick := some { trigger := .oppSpell, effect := .negateActivation false, tribute := true, oppTurn := true } } }

/-- 传说的剑豪 正树（Masaki the Legendary Swordsman）· 地属性 · 战士族 · 4 星 · 攻 1100 / 守 1100 · 通常怪兽 · 密码 44287299 -/
def masakiTheLegendarySwordsman : Card :=
  { name := "传说的剑豪 正树", kind := .monster { level := 4, atk := 1100, dfn := 1100, race := .warrior, attr := .earth, normal := true } }

/-- 假面道化（Masked Clown）· 暗属性 · 战士族 · 2 星 · 攻 500 / 守 700 · 通常怪兽 · 密码 77581312 -/
def maskedClown : Card :=
  { name := "假面道化", kind := .monster { level := 2, atk := 500, dfn := 700, race := .warrior, attr := .dark, normal := true } }

/-- 主人与能手（Master & Expert）· 地属性 · 兽族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 75499502 -/
def masterExpert : Card :=
  { name := "主人与能手", kind := .monster { level := 4, atk := 1200, dfn := 1000, race := .beast, attr := .earth, normal := true } }

/-- 达人僵尸（Master Kyonshee）· 地属性 · 不死族 · 4 星 · 攻 1750 / 守 1000 · 通常怪兽 · 密码 24530661 -/
def masterKyonshee : Card :=
  { name := "达人僵尸", kind := .monster { level := 4, atk := 1750, dfn := 1000, race := .zombie, attr := .earth, normal := true } }

/-- 电子鱼（Mech Bass）· 水属性 · 机械族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 50176820 -/
def mechBass : Card :=
  { name := "电子鱼", kind := .monster { level := 5, atk := 1800, dfn := 1500, race := .machine, attr := .water, normal := true } }

/-- 僵尸鬼灯（Mech Mole Zombie）· 暗属性 · 不死族 · 2 星 · 攻 500 / 守 400 · 通常怪兽 · 密码 63545455 -/
def mechMoleZombie : Card :=
  { name := "僵尸鬼灯", kind := .monster { level := 2, atk := 500, dfn := 400, race := .zombie, attr := .dark, normal := true } }

/-- 机械变色龙（Mechaleon）· 水属性 · 爬虫类族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 94412545 -/
def mechaleon : Card :=
  { name := "机械变色龙", kind := .monster { level := 2, atk := 800, dfn := 600, race := .reptile, attr := .water, normal := true } }

/-- 机械蜗牛（Mechanical Snail）· 暗属性 · 机械族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 34442949 -/
def mechanicalSnail : Card :=
  { name := "机械蜗牛", kind := .monster { level := 3, atk := 800, dfn := 1000, race := .machine, attr := .dark, normal := true }, series := ["Recolored counterpart"] }

/-- 机械猎手（Mechanicalchaser）· 暗属性 · 机械族 · 4 星 · 攻 1850 / 守 800 · 通常怪兽 · 密码 7359741 -/
def mechanicalchaser : Card :=
  { name := "机械猎手", kind := .monster { level := 4, atk := 1850, dfn := 800, race := .machine, attr := .dark, normal := true } }

/-- 暗黑拿破仑（Meda Bat）· 暗属性 · 恶魔族 · 2 星 · 攻 800 / 守 400 · 通常怪兽 · 密码 76211194 -/
def medaBat : Card :=
  { name := "暗黑拿破仑", kind := .monster { level := 2, atk := 800, dfn := 400, race := .fiend, attr := .dark, normal := true } }

/-- 大雷电球（Mega Thunderball）· 风属性 · 雷族 · 2 星 · 攻 750 / 守 600 · 通常怪兽 · 密码 21817254 -/
def megaThunderball : Card :=
  { name := "大雷电球", kind := .monster { level := 2, atk := 750, dfn := 600, race := .thunder, attr := .wind, normal := true } }

/-- 巨噬者X（Megalosmasher X）· 水属性 · 恐龙族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 81823360 -/
def megalosmasherX : Card :=
  { name := "巨噬者X", kind := .monster { level := 4, atk := 2000, dfn := 0, race := .dinosaur, attr := .water, normal := true } }

/-- 超音速之眼（Megasonic Eye）· 暗属性 · 机械族 · 5 星 · 攻 1500 / 守 1800 · 通常怪兽 · 密码 7562372 -/
def megasonicEye : Card :=
  { name := "超音速之眼", kind := .monster { level := 5, atk := 1500, dfn := 1800, race := .machine, attr := .dark, normal := true } }

/-- 巨身多角龙（Megazowler）· 地属性 · 恐龙族 · 6 星 · 攻 1800 / 守 2000 · 通常怪兽 · 密码 75390004 -/
def megazowler : Card :=
  { name := "巨身多角龙", kind := .monster { level := 6, atk := 1800, dfn := 2000, race := .dinosaur, attr := .earth, normal := true } }

/-- 梅基拉斯之光（Megirus Light）· 暗属性 · 恶魔族 · 3 星 · 攻 900 / 守 600 · 通常怪兽 · 密码 23032273 -/
def megirusLight : Card :=
  { name := "梅基拉斯之光", kind := .monster { level := 3, atk := 900, dfn := 600, race := .fiend, attr := .dark, normal := true } }

/-- 机界骑士 亚伯拉姆（Mekk-Knight Avram）· 光属性 · 念动力族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 84754430 -/
def mekkKnightAvram : Card :=
  { name := "机界骑士 亚伯拉姆", kind := .monster { level := 4, atk := 2000, dfn := 0, race := .psychic, attr := .light, normal := true }, series := ["Mekk-Knight"] }

/-- 梅尔基多四面兽（Melchid the Four-Face Beast）· 暗属性 · 恶魔族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 86569121 -/
def melchidTheFourFaceBeast : Card :=
  { name := "梅尔基多四面兽", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .fiend, attr := .dark, normal := true }, series := ["Mask"] }

/-- 童话动物·小兔子（Melffy Rabby）· 地属性 · 兽族 · 2 星 · 攻 0 / 守 2100 · 通常怪兽 · 密码 20129614 -/
def melffyRabby : Card :=
  { name := "童话动物·小兔子", kind := .monster { level := 2, atk := 0, dfn := 2100, race := .beast, attr := .earth, normal := true }, series := ["Melffy"] }

/-- 巴比伦（Meotoko）· 地属性 · 兽族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 53832650 -/
def meotoko : Card :=
  { name := "巴比伦", kind := .monster { level := 2, atk := 700, dfn := 600, race := .beast, attr := .earth, normal := true } }

/-- 铁钢装甲虫（Metal Armored Bug）· 地属性 · 昆虫族 · 8 星 · 攻 2800 / 守 1500 · 通常怪兽 · 密码 65957473 -/
def metalArmoredBug : Card :=
  { name := "铁钢装甲虫", kind := .monster { level := 8, atk := 2800, dfn := 1500, race := .insect, attr := .earth, normal := true } }

/-- 金属鱼（Metal Fish）· 水属性 · 机械族 · 5 星 · 攻 1600 / 守 1900 · 通常怪兽 · 密码 55998462 -/
def metalFish : Card :=
  { name := "金属鱼", kind := .monster { level := 5, atk := 1600, dfn := 1900, race := .machine, attr := .water, normal := true } }

/-- 金属守护者（Metal Guardian）· 暗属性 · 恶魔族 · 5 星 · 攻 1150 / 守 2150 · 通常怪兽 · 密码 68339286 -/
def metalGuardian : Card :=
  { name := "金属守护者", kind := .monster { level := 5, atk := 1150, dfn := 2150, race := .fiend, attr := .dark, normal := true }, series := ["Guardian", "PaniK's monsters"] }

/-- 玄化武装龙（Metaphys Armed Dragon）· 光属性 · 幻龙族 · 7 星 · 攻 2800 / 守 1000 · 通常怪兽 · 密码 89189982 -/
def metaphysArmedDragon : Card :=
  { name := "玄化武装龙", kind := .monster { level := 7, atk := 2800, dfn := 1000, race := .wyrm, attr := .light, normal := true }, series := ["Armed Dragon", "Metaphys"] }

/-- 流星之龙（Meteor Dragon）· 地属性 · 龙族 · 6 星 · 攻 1800 / 守 2000 · 通常怪兽 · 密码 64271667 -/
def meteorDragon : Card :=
  { name := "流星之龙", kind := .monster { level := 6, atk := 1800, dfn := 2000, race := .dragon, attr := .earth, normal := true } }

/-- 午夜恶魔（Midnight Fiend）· 暗属性 · 恶魔族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 83678433 -/
def midnightFiend : Card :=
  { name := "午夜恶魔", kind := .monster { level := 2, atk := 800, dfn := 600, race := .fiend, attr := .dark, normal := true } }

/-- 强力守卫（Mighty Guard）· 地属性 · 机械族 · 4 星 · 攻 500 / 守 1200 · 通常怪兽 · 密码 62327910 -/
def mightyGuard : Card :=
  { name := "强力守卫", kind := .monster { level := 4, atk := 500, dfn := 1200, race := .machine, attr := .earth, normal := true } }

/-- 新月龙（Mikazukinoyaiba）· 暗属性 · 龙族 · 7 星 · 攻 2200 / 守 2350 · 通常怪兽 · 密码 38277918 -/
def mikazukinoyaiba : Card :=
  { name := "新月龙", kind := .monster { level := 7, atk := 2200, dfn := 2350, race := .dragon, attr := .dark, normal := true } }

/-- 千年石人（Millennium Golem）· 地属性 · 岩石族 · 6 星 · 攻 2000 / 守 2200 · 通常怪兽 · 密码 47986555 -/
def millenniumGolem : Card :=
  { name := "千年石人", kind := .monster { level := 6, atk := 2000, dfn := 2200, race := .rock, attr := .earth, normal := true }, series := ["Millennium", "Sennen"] }

/-- 千年盾（Millennium Shield）· 地属性 · 战士族 · 5 星 · 攻 0 / 守 3000 · 通常怪兽 · 密码 32012841 -/
def millenniumShield : Card :=
  { name := "千年盾", kind := .monster { level := 5, atk := 0, dfn := 3000, race := .warrior, attr := .earth, normal := true }, series := ["Millennium", "Sennen"] }

/-- 极星天 密弥尔（Mimir of the Nordic Ascendant）· 暗属性 · 天使族 · 2 星 · 攻 600 / 守 0 · 效果怪兽 · 密码 76348260 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己场上有名字带有「极星」的怪兽表侧表示存在的场合，自己的准备阶段开始时只有1次，从手卡把1张魔法卡送去墓地才能发动。墓地存在的这张卡特殊召唤。

Once per turn, at the start of your Standby Phase, if you control a "Nordic" monster and this card is in your GY: You can send 1 Spell from your hand to the GY; Special Summon this card. -/
def mimirOfTheNordicAscendant : Card :=
  { name := "极星天 密弥尔", kind := .monster { level := 2, atk := 600, dfn := 0, race := .fairy, attr := .dark }, series := ["Nordic", "Nordic Ascendant"] }

/-- 本性暴露（Mind on Air）· 暗属性 · 魔法师族 · 6 星 · 攻 1000 / 守 1600 · 效果怪兽 · 密码 66690411 · 双方的手卡在模型里本来就都看得见，公开手卡的效果没有写进来

只要这张卡在场上表侧表示存在，对方必须永续公开手卡。

Your opponent must play with their hand revealed. -/
def mindOnAir : Card :=
  { name := "本性暴露", kind := .monster { level := 6, atk := 1000, dfn := 1600, race := .spellcaster, attr := .dark } }

/-- Minjal Khery Hebet（Minjal Khery Hebet）· 暗属性 · 不死族 · 6 星 · 攻 1900 / 守 0 · 通常怪兽 · 密码 无 -/
def minjalKheryHebet : Card :=
  { name := "Minjal Khery Hebet", kind := .monster { level := 6, atk := 1900, dfn := 0, race := .zombie, attr := .dark, normal := true } }

/-- 岩之战士（Minomushi Warrior）· 地属性 · 岩石族 · 4 星 · 攻 1300 / 守 1200 · 通常怪兽 · 密码 46864967 -/
def minomushiWarrior : Card :=
  { name := "岩之战士", kind := .monster { level := 4, atk := 1300, dfn := 1200, race := .rock, attr := .earth, normal := true } }

/-- 奈耳（Misairuzame）· 水属性 · 鱼族 · 5 星 · 攻 1400 / 守 1600 · 通常怪兽 · 密码 33178416 -/
def misairuzame : Card :=
  { name := "奈耳", kind := .monster { level := 5, atk := 1400, dfn := 1600, race := .fish, attr := .water, normal := true } }

/-- 霞之谷的看守者（Mist Valley Watcher）· 风属性 · 魔法师族 · 4 星 · 攻 1500 / 守 1900 · 通常怪兽 · 密码 29054481 -/
def mistValleyWatcher : Card :=
  { name := "霞之谷的看守者", kind := .monster { level := 4, atk := 1500, dfn := 1900, race := .spellcaster, attr := .wind, normal := true }, series := ["Mist Valley"] }

/-- 悠悠（Mokey Mokey）· 光属性 · 天使族 · 1 星 · 攻 300 / 守 100 · 通常怪兽 · 密码 27288416 -/
def mokeyMokey : Card :=
  { name := "悠悠", kind := .monster { level := 1, atk := 300, dfn := 100, race := .fairy, attr := .light, normal := true }, series := ["Mokey Mokey"] }

/-- 熔岩大巨人（Molten Behemoth）· 炎属性 · 炎族 · 5 星 · 攻 1000 / 守 2200 · 通常怪兽 · 密码 17192817 -/
def moltenBehemoth : Card :=
  { name := "熔岩大巨人", kind := .monster { level := 5, atk := 1000, dfn := 2200, race := .pyro, attr := .fire, normal := true } }

/-- 蒙·拉瓦斯（Mon Larvas）· 地属性 · 兽族 · 4 星 · 攻 1300 / 守 1400 · 通常怪兽 · 密码 7225792 -/
def monLarvas : Card :=
  { name := "蒙·拉瓦斯", kind := .monster { level := 4, atk := 1300, dfn := 1400, race := .beast, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 怪兽蛋（Monster Egg）· 地属性 · 战士族 · 3 星 · 攻 600 / 守 900 · 通常怪兽 · 密码 36121917 -/
def monsterEgg : Card :=
  { name := "怪兽蛋", kind := .monster { level := 3, atk := 600, dfn := 900, race := .warrior, attr := .earth, normal := true } }

/-- 地狱的魔物使（Monster Tamer）· 地属性 · 战士族 · 5 星 · 攻 1800 / 守 1600 · 通常怪兽 · 密码 97612389 -/
def monsterTamer : Card :=
  { name := "地狱的魔物使", kind := .monster { level := 5, atk := 1800, dfn := 1600, race := .warrior, attr := .earth, normal := true } }

/-- 巨大怪鸟（Monstrous Bird）· 风属性 · 鸟兽族 · 6 星 · 攻 2000 / 守 1900 · 通常怪兽 · 密码 35712107 -/
def monstrousBird : Card :=
  { name := "巨大怪鸟", kind := .monster { level := 6, atk := 2000, dfn := 1900, race := .wingedBeast, attr := .wind, normal := true } }

/-- 怪龟（Monsturtle）· 水属性 · 水族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 15820147 -/
def monsturtle : Card :=
  { name := "怪龟", kind := .monster { level := 3, atk := 800, dfn := 1000, race := .aqua, attr := .water, normal := true } }

/-- 月之使者（Moon Envoy）· 光属性 · 战士族 · 4 星 · 攻 1100 / 守 1000 · 通常怪兽 · 密码 45909477 -/
def moonEnvoy : Card :=
  { name := "月之使者", kind := .monster { level := 4, atk := 1100, dfn := 1000, race := .warrior, attr := .light, normal := true } }

/-- 莫林芬（Morinphen）· 暗属性 · 恶魔族 · 5 星 · 攻 1550 / 守 1300 · 通常怪兽 · 密码 55784832 -/
def morinphen : Card :=
  { name := "莫林芬", kind := .monster { level := 5, atk := 1550, dfn := 1300, race := .fiend, attr := .dark, normal := true } }

/-- 山岳斗士（Mountain Warrior）· 地属性 · 兽战士族 · 3 星 · 攻 600 / 守 1000 · 通常怪兽 · 密码 4931562 -/
def mountainWarrior : Card :=
  { name := "山岳斗士", kind := .monster { level := 3, atk := 600, dfn := 1000, race := .beastWarrior, attr := .earth, normal := true } }

/-- 火山先生（Mr. Volcano）· 炎属性 · 炎族 · 5 星 · 攻 2100 / 守 1300 · 通常怪兽 · 密码 31477025 -/
def mrVolcano : Card :=
  { name := "火山先生", kind := .monster { level := 5, atk := 2100, dfn := 1300, race := .pyro, attr := .fire, normal := true } }

/-- 缪斯天使（Muse-A）· 光属性 · 天使族 · 3 星 · 攻 850 / 守 900 · 通常怪兽 · 密码 69992868 -/
def museA : Card :=
  { name := "缪斯天使", kind := .monster { level := 3, atk := 850, dfn := 900, race := .fairy, attr := .light, normal := true }, series := ["Recolored counterpart"] }

/-- 蘑菇人（Mushroom Man）· 地属性 · 植物族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 14181608 -/
def mushroomMan : Card :=
  { name := "蘑菇人", kind := .monster { level := 2, atk := 800, dfn := 600, race := .plant, attr := .earth, normal := true } }

/-- 谜之手（Mystery Hand）· 暗属性 · 恶魔族 · 2 星 · 攻 500 / 守 500 · 通常怪兽 · 密码 62793020 -/
def mysteryHand : Card :=
  { name := "谜之手", kind := .monster { level := 2, atk := 500, dfn := 500, race := .fiend, attr := .dark, normal := true } }

/-- 幻壳龙（Mystery Shell Dragon）· 暗属性 · 幻龙族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 18108166 -/
def mysteryShellDragon : Card :=
  { name := "幻壳龙", kind := .monster { level := 4, atk := 2000, dfn := 0, race := .wyrm, attr := .dark, normal := true } }

/-- 狂战士（Mystic Clown）· 暗属性 · 恶魔族 · 4 星 · 攻 1500 / 守 1000 · 通常怪兽 · 密码 47060154 -/
def mysticClown : Card :=
  { name := "狂战士", kind := .monster { level := 4, atk := 1500, dfn := 1000, race := .fiend, attr := .dark, normal := true } }

/-- 人马兽（Mystic Horseman）· 地属性 · 兽族 · 4 星 · 攻 1300 / 守 1550 · 通常怪兽 · 密码 68516705 -/
def mysticHorseman : Card :=
  { name := "人马兽", kind := .monster { level := 4, atk := 1300, dfn := 1550, race := .beast, attr := .earth, normal := true } }

/-- 神圣之锁（Mystical Capture Chain）· 光属性 · 天使族 · 2 星 · 攻 700 / 守 700 · 通常怪兽 · 密码 63515678 -/
def mysticalCaptureChain : Card :=
  { name := "神圣之锁", kind := .monster { level := 2, atk := 700, dfn := 700, race := .fairy, attr := .light, normal := true } }

/-- 圣精灵（Mystical Elf）· 光属性 · 魔法师族 · 4 星 · 攻 800 / 守 2000 · 通常怪兽 · 密码 15025844 -/
def mysticalElf : Card :=
  { name := "圣精灵", kind := .monster { level := 4, atk := 800, dfn := 2000, race := .spellcaster, attr := .light, normal := true } }

/-- 催眠羊（Mystical Sheep #2）· 地属性 · 兽族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 83464209 -/
def mysticalSheep2 : Card :=
  { name := "催眠羊", kind := .monster { level := 3, atk := 800, dfn := 1000, race := .beast, attr := .earth, normal := true } }

/-- 神圣球体（Mystical Shine Ball）· 光属性 · 天使族 · 2 星 · 攻 500 / 守 500 · 通常怪兽 · 密码 39552864 -/
def mysticalShineBall : Card :=
  { name := "神圣球体", kind := .monster { level := 2, atk := 500, dfn := 500, race := .fairy, attr := .light, normal := true } }

/-- 猎头魔人（Neck Hunter）· 暗属性 · 恶魔族 · 6 星 · 攻 1750 / 守 1900 · 通常怪兽 · 密码 70084224 -/
def neckHunter : Card :=
  { name := "猎头魔人", kind := .monster { level := 6, atk := 1750, dfn := 1900, race := .fiend, attr := .dark, normal := true } }

/-- 时间魔人 独眼死灵师（Necrolancer the Time-lord）· 暗属性 · 魔法师族 · 3 星 · 攻 800 / 守 900 · 通常怪兽 · 密码 61454890 -/
def necrolancerTheTimeLord : Card :=
  { name := "时间魔人 独眼死灵师", kind := .monster { level := 3, atk := 800, dfn := 900, race := .spellcaster, attr := .dark, normal := true }, series := ["Djinn"] }

/-- 猫妖精（Nekogal #1）· 地属性 · 兽族 · 3 星 · 攻 1100 / 守 900 · 通常怪兽 · 密码 1761063 -/
def nekogal1 : Card :=
  { name := "猫妖精", kind := .monster { level := 3, atk := 1100, dfn := 900, race := .beast, attr := .earth, normal := true } }

/-- 猫女郎（Nekogal #2）· 地属性 · 兽战士族 · 6 星 · 攻 1900 / 守 2000 · 通常怪兽 · 密码 43352213 -/
def nekogal2 : Card :=
  { name := "猫女郎", kind := .monster { level := 6, atk := 1900, dfn := 2000, race := .beastWarrior, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 睡眠之子（Nemuriko）· 暗属性 · 魔法师族 · 3 星 · 攻 800 / 守 700 · 通常怪兽 · 密码 90963488 -/
def nemuriko : Card :=
  { name := "睡眠之子", kind := .monster { level := 3, atk := 800, dfn := 700, race := .spellcaster, attr := .dark, normal := true } }

/-- 新水魔道士（Neo Aqua Madoor）· 水属性 · 魔法师族 · 6 星 · 攻 1200 / 守 3000 · 通常怪兽 · 密码 49563947 -/
def neoAquaMadoor : Card :=
  { name := "新水魔道士", kind := .monster { level := 6, atk := 1200, dfn := 3000, race := .spellcaster, attr := .water, normal := true }, series := ["Madoor"] }

/-- 新虫（Neo Bug）· 地属性 · 昆虫族 · 4 星 · 攻 1800 / 守 1700 · 通常怪兽 · 密码 16587243 -/
def neoBug : Card :=
  { name := "新虫", kind := .monster { level := 4, atk := 1800, dfn := 1700, race := .insect, attr := .earth, normal := true } }

/-- 新炎狱金翅鸟（Neo Flamvell Garuda）· 炎属性 · 炎族 · 3 星 · 攻 1200 / 守 1800 · 效果怪兽 · 密码 65156847 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己的结束阶段时，这张卡以外的名字带有「炎狱」的怪兽在自己场上表侧表示存在的场合，选择对方墓地存在的1张卡从游戏中除外。

Once per turn, during your End Phase, if you control another "Flamvell" monster: Target 1 card in your opponent's GY; banish it. -/
def neoFlamvellGaruda : Card :=
  { name := "新炎狱金翅鸟", kind := .monster { level := 3, atk := 1200, dfn := 1800, race := .pyro, attr := .fire }, series := ["Flamvell"] }

/-- 魔法剑士 尼奥（Neo the Magic Swordsman）· 光属性 · 魔法师族 · 4 星 · 攻 1700 / 守 1000 · 通常怪兽 · 密码 50930991 -/
def neoTheMagicSwordsman : Card :=
  { name := "魔法剑士 尼奥", kind := .monster { level := 4, atk := 1700, dfn := 1000, race := .spellcaster, attr := .light, normal := true } }

/-- 蜥蜴骑士（Night Lizard）· 水属性 · 水族 · 4 星 · 攻 1150 / 守 1300 · 通常怪兽 · 密码 78402798 -/
def nightLizard : Card :=
  { name := "蜥蜴骑士", kind := .monster { level := 4, atk := 1150, dfn := 1300, race := .aqua, attr := .water, normal := true }, series := ["Recolored counterpart"] }

/-- 梦魇蝎（Nightmare Scorpion）· 地属性 · 昆虫族 · 3 星 · 攻 900 / 守 800 · 通常怪兽 · 密码 88643173 -/
def nightmareScorpion : Card :=
  { name := "梦魇蝎", kind := .monster { level := 3, atk := 900, dfn := 800, race := .insect, attr := .earth, normal := true } }

/-- 忍犬 奇狗（Nin-Ken Dog）· 风属性 · 兽战士族 · 4 星 · 攻 1800 / 守 1000 · 通常怪兽 · 密码 11987744 -/
def ninKenDog : Card :=
  { name := "忍犬 奇狗", kind := .monster { level := 4, atk := 1800, dfn := 1000, race := .beastWarrior, attr := .wind, normal := true } }

/-- 胖鸡（Niwatori）· 地属性 · 鸟兽族 · 3 星 · 攻 900 / 守 800 · 通常怪兽 · 密码 7805359 -/
def niwatori : Card :=
  { name := "胖鸡", kind := .monster { level := 3, atk := 900, dfn := 800, race := .wingedBeast, attr := .earth, normal := true } }

/-- 圣骑士 阿托利斯（Noble Knight Artorigus）· 光属性 · 战士族 · 4 星 · 攻 1800 / 守 1800 · 通常怪兽 · 密码 92125819 -/
def nobleKnightArtorigus : Card :=
  { name := "圣骑士 阿托利斯", kind := .monster { level := 4, atk := 1800, dfn := 1800, race := .warrior, attr := .light, normal := true }, series := ["Noble Knight", "Artorigus"] }

/-- 邪恶老鼠（Obese Marmot of Nefariousness）· 地属性 · 兽族 · 3 星 · 攻 750 / 守 800 · 通常怪兽 · 密码 56713552 -/
def obeseMarmotOfNefariousness : Card :=
  { name := "邪恶老鼠", kind := .monster { level := 3, atk := 750, dfn := 800, race := .beast, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 章鱼怪（Octoberser）· 水属性 · 水族 · 5 星 · 攻 1600 / 守 1400 · 通常怪兽 · 密码 74637266 -/
def octoberser : Card :=
  { name := "章鱼怪", kind := .monster { level := 5, atk := 1600, dfn := 1400, race := .aqua, attr := .water, normal := true } }

/-- 耳天使（Ocubeam）· 光属性 · 天使族 · 5 星 · 攻 1550 / 守 1650 · 通常怪兽 · 密码 86088138 -/
def ocubeam : Card :=
  { name := "耳天使", kind := .monster { level := 5, atk := 1550, dfn := 1650, race := .fairy, attr := .light, normal := true } }

/-- 黑影之鬼王（Ogre of the Black Shadow）· 地属性 · 兽战士族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 45121025 -/
def ogreOfTheBlackShadow : Card :=
  { name := "黑影之鬼王", kind := .monster { level := 4, atk := 1200, dfn := 1400, race := .beastWarrior, attr := .earth, normal := true } }

/-- 扰乱·黑（Ojama Black）· 光属性 · 兽族 · 2 星 · 攻 0 / 守 1000 · 通常怪兽 · 密码 79335209 -/
def ojamaBlack : Card :=
  { name := "扰乱·黑", kind := .monster { level := 2, atk := 0, dfn := 1000, race := .beast, attr := .light, normal := true }, series := ["Ojama"] }

/-- 扰乱·绿（Ojama Green）· 光属性 · 兽族 · 2 星 · 攻 0 / 守 1000 · 通常怪兽 · 密码 12482652 -/
def ojamaGreen : Card :=
  { name := "扰乱·绿", kind := .monster { level := 2, atk := 0, dfn := 1000, race := .beast, attr := .light, normal := true }, series := ["Ojama"] }

/-- 扰乱·黄（Ojama Yellow）· 光属性 · 兽族 · 2 星 · 攻 0 / 守 1000 · 通常怪兽 · 密码 42941100 -/
def ojamaYellow : Card :=
  { name := "扰乱·黄", kind := .monster { level := 2, atk := 0, dfn := 1000, race := .beast, attr := .light, normal := true }, series := ["Ojama"] }

/-- 狩魂者（One Who Hunts Souls）· 地属性 · 兽战士族 · 4 星 · 攻 1100 / 守 1000 · 通常怪兽 · 密码 3606209 -/
def oneWhoHuntsSouls : Card :=
  { name := "狩魂者", kind := .monster { level := 4, atk := 1100, dfn := 1000, race := .beastWarrior, attr := .earth, normal := true } }

/-- 独眼盾龙（One-Eyed Shield Dragon）· 风属性 · 龙族 · 3 星 · 攻 700 / 守 1300 · 通常怪兽 · 密码 33064647 -/
def oneEyedShieldDragon : Card :=
  { name := "独眼盾龙", kind := .monster { level := 3, atk := 700, dfn := 1300, race := .dragon, attr := .wind, normal := true } }

/-- 鬼坦克T-34（Oni Tank T-34）· 地属性 · 机械族 · 4 星 · 攻 1400 / 守 1700 · 通常怪兽 · 密码 66927994 -/
def oniTankT34 : Card :=
  { name := "鬼坦克T-34", kind := .monster { level := 4, atk := 1400, dfn := 1700, race := .machine, attr := .earth, normal := true } }

/-- 受弹压的民众（Oppressed People）· 水属性 · 水族 · 1 星 · 攻 400 / 守 2000 · 通常怪兽 · 密码 58538870 -/
def oppressedPeople : Card :=
  { name := "受弹压的民众", kind := .monster { level := 1, atk := 400, dfn := 2000, race := .aqua, attr := .water, normal := true }, series := ["Huge Revolution"] }

/-- 红色独眼巨人（Opticlops）· 暗属性 · 恶魔族 · 4 星 · 攻 1800 / 守 1700 · 通常怪兽 · 密码 14531242 -/
def opticlops : Card :=
  { name := "红色独眼巨人", kind := .monster { level := 4, atk := 1800, dfn := 1700, race := .fiend, attr := .dark, normal := true } }

/-- 战神 奥利安（Orion the Battle King）· 光属性 · 天使族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 2971090 -/
def orionTheBattleKing : Card :=
  { name := "战神 奥利安", kind := .monster { level := 5, atk := 1800, dfn := 1500, race := .fairy, attr := .light, normal := true } }

/-- 电波英雄（Oscillo Hero）· 地属性 · 战士族 · 3 星 · 攻 1250 / 守 700 · 通常怪兽 · 密码 82065276 -/
def oscilloHero : Card :=
  { name := "电波英雄", kind := .monster { level := 3, atk := 1250, dfn := 700, race := .warrior, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 机关炮装甲车（Overdrive）· 地属性 · 机械族 · 4 星 · 攻 1600 / 守 1500 · 通常怪兽 · 密码 2311603 -/
def overdrive : Card :=
  { name := "机关炮装甲车", kind := .monster { level := 4, atk := 1600, dfn := 1500, race := .machine, attr := .earth, normal := true } }

/-- PSY骨架驱动者（PSY-Frame Driver）· 光属性 · 念动力族 · 6 星 · 攻 2500 / 守 0 · 通常怪兽 · 密码 49036338 -/
def pSYFrameDriver : Card :=
  { name := "PSY骨架驱动者", kind := .monster { level := 6, atk := 2500, dfn := 0, race := .psychic, attr := .light, normal := true }, series := ["PSY-Frame"] }

/-- 苍白兽（Pale Beast）· 地属性 · 兽族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 21263083 -/
def paleBeast : Card :=
  { name := "苍白兽", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .beast, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 鹦鹉龙（Parrot Dragon）· 风属性 · 龙族 · 5 星 · 攻 2000 / 守 1300 · 通常怪兽 · 密码 62762898 -/
def parrotDragon : Card :=
  { name := "鹦鹉龙", kind := .monster { level := 5, atk := 2000, dfn := 1300, race := .dragon, attr := .wind, normal := true } }

/-- 巡逻机器人（Patrol Robo）· 地属性 · 机械族 · 3 星 · 攻 1100 / 守 900 · 效果怪兽 · 密码 76775123 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

只要这张卡在场上表侧表示存在，自己的准备阶段可以把对方场上盖放的1张卡确认。

During your Standby Phase, you can look at 1 face-down card that's been Set by your opponent as long as this card remains face-up on the field. -/
def patrolRobo : Card :=
  { name := "巡逻机器人", kind := .monster { level := 3, atk := 1100, dfn := 900, race := .machine, attr := .earth }, series := ["Recolored counterpart"] }

/-- 孔雀（Peacock）· 风属性 · 鸟兽族 · 5 星 · 攻 1700 / 守 1500 · 通常怪兽 · 密码 20624263 -/
def peacock : Card :=
  { name := "孔雀", kind := .monster { level := 5, atk := 1700, dfn := 1500, race := .wingedBeast, attr := .wind, normal := true } }

/-- 单摆刃拷问机械（Pendulum Machine）· 暗属性 · 机械族 · 6 星 · 攻 1750 / 守 2000 · 通常怪兽 · 密码 24433920 -/
def pendulumMachine : Card :=
  { name := "单摆刃拷问机械", kind := .monster { level := 6, atk := 1750, dfn := 2000, race := .machine, attr := .dark, normal := true } }

/-- 流离的饥民（People Running About）· 炎属性 · 炎族 · 2 星 · 攻 600 / 守 600 · 通常怪兽 · 密码 12143771 -/
def peopleRunningAbout : Card :=
  { name := "流离的饥民", kind := .monster { level := 2, atk := 600, dfn := 600, race := .pyro, attr := .fire, normal := true }, series := ["Huge Revolution"] }

/-- 娱乐伙伴 鞭子蛇（Performapal Whip Snake）· 地属性 · 爬虫类族 · 4 星 · 攻 1700 / 守 900 · 效果怪兽 · 密码 79967395 · 诱发即时效果

①：1回合1次，以场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力·守备力直到回合结束时交换。这个效果在双方的主要阶段才能发动。

Once per turn, during either player's Main Phase: You can target 1 face-up monster on the field; switch its current ATK and DEF until the end of this turn. -/
def performapalWhipSnake : Card :=
  { name := "娱乐伙伴 鞭子蛇", kind := .monster { level := 4, atk := 1700, dfn := 900, race := .reptile, attr := .earth, quick := some { trigger := .free, effect := .setStat { who := (.one {}), val := .swap, dfn := true }, once := true, mainOnly := true } }, series := ["Performapal"] }

/-- 吟幽狮神 佩桑塔（Pesanta the Titan of Troubadours）· 暗属性 · 幻想魔族 · 8 星 · 攻 2500 / 守 2500 · 通常怪兽 · 密码 66429798 -/
def pesantaTheTitanOfTroubadours : Card :=
  { name := "吟幽狮神 佩桑塔", kind := .monster { level := 8, atk := 2500, dfn := 2500, race := .illusion, attr := .dark, normal := true } }

/-- 小天使（Petit Angel）· 光属性 · 天使族 · 3 星 · 攻 600 / 守 900 · 通常怪兽 · 密码 38142739 -/
def petitAngel : Card :=
  { name := "小天使", kind := .monster { level := 3, atk := 600, dfn := 900, race := .fairy, attr := .light, normal := true } }

/-- 小龙（Petit Dragon）· 风属性 · 龙族 · 2 星 · 攻 600 / 守 700 · 通常怪兽 · 密码 75356564 -/
def petitDragon : Card :=
  { name := "小龙", kind := .monster { level := 2, atk := 600, dfn := 700, race := .dragon, attr := .wind, normal := true } }

/-- 飞蛾宝宝（Petit Moth）· 地属性 · 昆虫族 · 1 星 · 攻 300 / 守 200 · 通常怪兽 · 密码 58192742 -/
def petitMoth : Card :=
  { name := "飞蛾宝宝", kind := .monster { level := 1, atk := 300, dfn := 200, race := .insect, attr := .earth, normal := true }, series := ["Moth"] }

/-- 幻煌龙 螺旋（Phantasm Spiral Dragon）· 水属性 · 幻龙族 · 8 星 · 攻 2900 / 守 2900 · 通常怪兽 · 密码 56649609 -/
def phantasmSpiralDragon : Card :=
  { name := "幻煌龙 螺旋", kind := .monster { level := 8, atk := 2900, dfn := 2900, race := .wyrm, attr := .water, normal := true }, series := ["Phantasm Spiral"] }

/-- 萨塔那（Phantom Dewan）· 暗属性 · 魔法师族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 77603950 -/
def phantomDewan : Card :=
  { name := "萨塔那", kind := .monster { level := 2, atk := 700, dfn := 600, race := .spellcaster, attr := .dark, normal := true } }

/-- 幽灵（Phantom Ghost）· 暗属性 · 不死族 · 2 星 · 攻 600 / 守 800 · 通常怪兽 · 密码 61201220 -/
def phantomGhost : Card :=
  { name := "幽灵", kind := .monster { level := 2, atk := 600, dfn := 800, race := .zombie, attr := .dark, normal := true } }

/-- 幻之狮鹫（Phantom Gryphon）· 风属性 · 鸟兽族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 74852097 -/
def phantomGryphon : Card :=
  { name := "幻之狮鹫", kind := .monster { level := 4, atk := 2000, dfn := 0, race := .wingedBeast, attr := .wind, normal := true } }

/-- 法老的仆人（Pharaoh's Servant）· 暗属性 · 不死族 · 2 星 · 攻 900 / 守 0 · 通常怪兽 · 密码 52550973 -/
def pharaohsServant : Card :=
  { name := "法老的仆人", kind := .monster { level := 2, atk := 900, dfn := 0, race := .zombie, attr := .dark, normal := true }, series := ["Sarcophagus"] }

/-- 王家的守护者（Pharaonic Protector）· 地属性 · 不死族 · 2 星 · 攻 900 / 守 0 · 通常怪兽 · 密码 89959682 -/
def pharaonicProtector : Card :=
  { name := "王家的守护者", kind := .monster { level := 2, atk := 900, dfn := 0, race := .zombie, attr := .earth, normal := true }, series := ["Sarcophagus"] }

/-- 戏法壶（Pot the Trick）· 地属性 · 岩石族 · 2 星 · 攻 400 / 守 400 · 通常怪兽 · 密码 55567161 -/
def potTheTrick : Card :=
  { name := "戏法壶", kind := .monster { level := 2, atk := 400, dfn := 400, race := .rock, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 薯薯与片片（Potato & Chips）· 地属性 · 植物族 · 2 星 · 攻 200 / 守 200 · 通常怪兽 · 密码 54112932 -/
def potatoChips : Card :=
  { name := "薯薯与片片", kind := .monster { level := 2, atk := 200, dfn := 200, race := .plant, attr := .earth, normal := true } }

/-- 球骑士三人娘（Power Pro Knight Sisters）· 光属性 · 战士族 · 4 星 · 攻 1200 / 守 2400 · 通常怪兽 · 密码 68075840 -/
def powerProKnightSisters : Card :=
  { name := "球骑士三人娘", kind := .monster { level := 4, atk := 1200, dfn := 2400, race := .warrior, attr := .light, normal := true } }

/-- 力量棒球女郎三姐妹（Power Pro Lady Sisters）· 风属性 · 鸟兽族 · 6 星 · 攻 1950 / 守 2100 · 通常怪兽 · 密码 49858495 -/
def powerProLadySisters : Card :=
  { name := "力量棒球女郎三姐妹", kind := .monster { level := 6, atk := 1950, dfn := 2100, race := .wingedBeast, attr := .wind, normal := true } }

/-- 捕食植物 冬虫夏草（Predaplant Cordyceps）· 暗属性 · 植物族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 7161742 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：自己准备阶段把墓地的这张卡除外，以自己墓地2只4星以下的「捕食植物」怪兽为对象才能发动。那些怪兽特殊召唤。这个效果的发动后，直到回合结束时自己不能通常召唤，不是融合怪兽不能特殊召唤。

During your Standby Phase: You can banish this card from your Graveyard, then target 2 Level 4 or lower "Predaplant" monsters in your Graveyard; Special Summon them, also, for the rest of this turn, you cannot Special Summon monsters, except Fusion Monsters, nor Normal Summon/Set any monsters. -/
def predaplantCordyceps : Card :=
  { name := "捕食植物 冬虫夏草", kind := .monster { level := 1, atk := 0, dfn := 0, race := .plant, attr := .dark }, series := ["Predap", "Predaplant"] }

/-- 硬毛鼠（Prevent Rat）· 地属性 · 兽族 · 4 星 · 攻 500 / 守 2000 · 通常怪兽 · 密码 549481 -/
def preventRat : Card :=
  { name := "硬毛鼠", kind := .monster { level := 4, atk := 500, dfn := 2000, race := .beast, attr := .earth, normal := true } }

/-- 棱镜人（Prisman）· 光属性 · 岩石族 · 3 星 · 攻 800 / 守 1000 · 通常怪兽 · 密码 80234301 -/
def prisman : Card :=
  { name := "棱镜人", kind := .monster { level := 3, atk := 800, dfn := 1000, race := .rock, attr := .light, normal := true } }

/-- 王座守护者（Protector of the Throne）· 地属性 · 战士族 · 4 星 · 攻 800 / 守 1500 · 通常怪兽 · 密码 10071456 -/
def protectorOfTheThrone : Card :=
  { name := "王座守护者", kind := .monster { level := 4, atk := 800, dfn := 1500, race := .warrior, attr := .earth, normal := true } }

/-- 原型机灵（Protron）· 地属性 · 电子界族 · 1 星 · 攻 100 / 守 100 · 通常怪兽 · 密码 24154052 -/
def protron : Card :=
  { name := "原型机灵", kind := .monster { level := 1, atk := 100, dfn := 100, race := .cyberse, attr := .earth, normal := true } }

/-- 念力河童（Psychic Kappa）· 水属性 · 水族 · 2 星 · 攻 400 / 守 1000 · 通常怪兽 · 密码 7892180 -/
def psychicKappa : Card :=
  { name := "念力河童", kind := .monster { level := 2, atk := 400, dfn := 1000, race := .aqua, attr := .water, normal := true } }

/-- 女王鸟（Queen Bird）· 风属性 · 鸟兽族 · 5 星 · 攻 1200 / 守 2000 · 通常怪兽 · 密码 73081602 -/
def queenBird : Card :=
  { name := "女王鸟", kind := .monster { level := 5, atk := 1200, dfn := 2000, race := .wingedBeast, attr := .wind, normal := true } }

/-- 红叶之女王（Queen of Autumn Leaves）· 地属性 · 植物族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 4179849 -/
def queenOfAutumnLeaves : Card :=
  { name := "红叶之女王", kind := .monster { level := 5, atk := 1800, dfn := 1500, race := .plant, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 王后骑士（Queen's Knight）· 光属性 · 战士族 · 4 星 · 攻 1500 / 守 1600 · 通常怪兽 · 密码 25652259 -/
def queensKnight : Card :=
  { name := "王后骑士", kind := .monster { level := 4, atk := 1500, dfn := 1600, race := .warrior, attr := .light, normal := true }, series := ["Three Musketeers of Face Cards"] }

/-- 兔龙（Rabidragon）· 光属性 · 龙族 · 8 星 · 攻 2950 / 守 2900 · 通常怪兽 · 密码 95788410 -/
def rabidragon : Card :=
  { name := "兔龙", kind := .monster { level := 8, atk := 2950, dfn := 2900, race := .dragon, attr := .light, normal := true } }

/-- 彩虹人鱼（Rainbow Marine Mermaid）· 水属性 · 鱼族 · 5 星 · 攻 1550 / 守 1700 · 通常怪兽 · 密码 29402771 -/
def rainbowMarineMermaid : Card :=
  { name := "彩虹人鱼", kind := .monster { level := 5, atk := 1550, dfn := 1700, race := .fish, attr := .water, normal := true } }

/-- 北风与太阳（Ray & Temperature）· 光属性 · 天使族 · 3 星 · 攻 1000 / 守 1000 · 通常怪兽 · 密码 85309439 -/
def rayTemperature : Card :=
  { name := "北风与太阳", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .fairy, attr := .light, normal := true } }

/-- 拉弓的人鱼（Red Archery Girl）· 水属性 · 水族 · 4 星 · 攻 1400 / 守 1500 · 通常怪兽 · 密码 65570596 -/
def redArcheryGirl : Card :=
  { name := "拉弓的人鱼", kind := .monster { level := 4, atk := 1400, dfn := 1500, race := .aqua, attr := .water, normal := true } }

/-- 真红眼黑龙（Red-Eyes Black Dragon）· 暗属性 · 龙族 · 7 星 · 攻 2400 / 守 2000 · 通常怪兽 · 密码 74677422 -/
def redEyesBlackDragon : Card :=
  { name := "真红眼黑龙", kind := .monster { level := 7, atk := 2400, dfn := 2000, race := .dragon, attr := .dark, normal := true }, series := ["-Eyes Dragon", "Red-Eyes"] }

/-- 暗黑界的番兵 兰治（Renge, Gatekeeper of Dark World）· 暗属性 · 恶魔族 · 4 星 · 攻 100 / 守 2100 · 通常怪兽 · 密码 60606759 -/
def rengeGatekeeperOfDarkWorld : Card :=
  { name := "暗黑界的番兵 兰治", kind := .monster { level := 4, atk := 100, dfn := 2100, race := .fiend, attr := .dark, normal := true }, series := ["Dark World"] }

/-- 赤剑之莱蒙多斯（Rhaimundos of the Red Sword）· 地属性 · 战士族 · 4 星 · 攻 1200 / 守 1300 · 通常怪兽 · 密码 62403074 -/
def rhaimundosOfTheRedSword : Card :=
  { name := "赤剑之莱蒙多斯", kind := .monster { level := 4, atk := 1200, dfn := 1300, race := .warrior, attr := .earth, normal := true } }

/-- 被封印者的右腕（Right Arm of the Forbidden One）· 暗属性 · 魔法师族 · 1 星 · 攻 200 / 守 300 · 通常怪兽 · 密码 70903634 -/
def rightArmOfTheForbiddenOne : Card :=
  { name := "被封印者的右腕", kind := .monster { level := 1, atk := 200, dfn := 300, race := .spellcaster, attr := .dark, normal := true }, series := ["Forbidden One"] }

/-- 被封印者的右足（Right Leg of the Forbidden One）· 暗属性 · 魔法师族 · 1 星 · 攻 200 / 守 300 · 通常怪兽 · 密码 8124921 -/
def rightLegOfTheForbiddenOne : Card :=
  { name := "被封印者的右足", kind := .monster { level := 1, atk := 200, dfn := 300, race := .spellcaster, attr := .dark, normal := true }, series := ["Forbidden One"] }

/-- 稀有金属女郎（Robolady）· 地属性 · 机械族 · 3 星 · 攻 450 / 守 900 · 通常怪兽 · 密码 92421852 -/
def robolady : Card :=
  { name := "稀有金属女郎", kind := .monster { level := 3, atk := 450, dfn := 900, race := .machine, attr := .earth, normal := true }, series := ["Robo"] }

/-- 机械军曹（Robotic Knight）· 炎属性 · 机械族 · 4 星 · 攻 1600 / 守 1800 · 通常怪兽 · 密码 44203504 -/
def roboticKnight : Card :=
  { name := "机械军曹", kind := .monster { level := 4, atk := 1600, dfn := 1800, race := .machine, attr := .fire, normal := true } }

/-- 稀有金属战士（Roboyarou）· 地属性 · 机械族 · 3 星 · 攻 900 / 守 450 · 通常怪兽 · 密码 38916461 -/
def roboyarou : Card :=
  { name := "稀有金属战士", kind := .monster { level := 3, atk := 900, dfn := 450, race := .machine, attr := .earth, normal := true }, series := ["Robo"] }

/-- 岩窟魔人（Rock Ogre Grotto #1）· 地属性 · 岩石族 · 3 星 · 攻 800 / 守 1200 · 通常怪兽 · 密码 68846917 -/
def rockOgreGrotto1 : Card :=
  { name := "岩窟魔人", kind := .monster { level := 3, atk := 800, dfn := 1200, race := .rock, attr := .earth, normal := true }, series := ["Djinn"] }

/-- 大地战士（Rock Ogre Grotto #2）· 地属性 · 岩石族 · 3 星 · 攻 700 / 守 1400 · 通常怪兽 · 密码 62193699 -/
def rockOgreGrotto2 : Card :=
  { name := "大地战士", kind := .monster { level := 3, atk := 700, dfn := 1400, race := .rock, attr := .earth, normal := true } }

/-- 岩石之精灵（Rock Spirit）· 地属性 · 魔法师族 · 5 星 · 攻 1650 / 守 1900 · 通常怪兽 · 密码 82818645 -/
def rockSpirit : Card :=
  { name := "岩石之精灵", kind := .monster { level := 5, atk := 1650, dfn := 1900, race := .spellcaster, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 神圣人偶（Rogue Doll）· 光属性 · 魔法师族 · 4 星 · 攻 1600 / 守 1000 · 通常怪兽 · 密码 91939608 -/
def rogueDoll : Card :=
  { name := "神圣人偶", kind := .monster { level := 4, atk := 1600, dfn := 1000, race := .spellcaster, attr := .light, normal := true } }

/-- 根潭鱼人（Root Water）· 水属性 · 鱼族 · 3 星 · 攻 900 / 守 800 · 通常怪兽 · 密码 39004808 -/
def rootWater : Card :=
  { name := "根潭鱼人", kind := .monster { level := 3, atk := 900, dfn := 800, race := .fish, attr := .water, normal := true } }

/-- 王家守卫（Royal Guard）· 地属性 · 机械族 · 6 星 · 攻 1900 / 守 2200 · 通常怪兽 · 密码 39239728 -/
def royalGuard : Card :=
  { name := "王家守卫", kind := .monster { level := 6, atk := 1900, dfn := 2200, race := .machine, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 粗暴帝王（Rude Kaiser）· 地属性 · 兽战士族 · 5 星 · 攻 1800 / 守 1600 · 通常怪兽 · 密码 26378150 -/
def rudeKaiser : Card :=
  { name := "粗暴帝王", kind := .monster { level := 5, atk := 1800, dfn := 1600, race := .beastWarrior, attr := .earth, normal := true } }

/-- 石像怪（Ryu-Kishin）· 暗属性 · 恶魔族 · 3 星 · 攻 1000 / 守 500 · 通常怪兽 · 密码 15303296 -/
def ryuKishin : Card :=
  { name := "石像怪", kind := .monster { level := 3, atk := 1000, dfn := 500, race := .fiend, attr := .dark, normal := true }, series := ["Ryu-Kishin"] }

/-- 强化石像怪（Ryu-Kishin Powered）· 暗属性 · 恶魔族 · 4 星 · 攻 1600 / 守 1200 · 通常怪兽 · 密码 24611934 -/
def ryuKishinPowered : Card :=
  { name := "强化石像怪", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .fiend, attr := .dark, normal := true }, series := ["Ryu-Kishin"] }

/-- 蛋龙（Ryu-Ran）· 炎属性 · 龙族 · 7 星 · 攻 2200 / 守 2600 · 通常怪兽 · 密码 2964201 -/
def ryuRan : Card :=
  { name := "蛋龙", kind := .monster { level := 7, atk := 2200, dfn := 2600, race := .dragon, attr := .fire, normal := true } }

/-- 剑角龙（Sabersaurus）· 地属性 · 恐龙族 · 4 星 · 攻 1900 / 守 500 · 通常怪兽 · 密码 37265642 -/
def sabersaurus : Card :=
  { name := "剑角龙", kind := .monster { level := 4, atk := 1900, dfn := 500, race := .dinosaur, attr := .earth, normal := true }, series := ["Saber"] }

/-- 暗道化师 扎奇（Saggi the Dark Clown）· 暗属性 · 魔法师族 · 3 星 · 攻 600 / 守 1500 · 通常怪兽 · 密码 66602787 -/
def saggiTheDarkClown : Card :=
  { name := "暗道化师 扎奇", kind := .monster { level := 3, atk := 600, dfn := 1500, race := .spellcaster, attr := .dark, normal := true } }

/-- 献祭之莲（Samsara Lotus）· 暗属性 · 植物族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 5592689 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己的结束阶段时这张卡在墓地存在，自己场上没有魔法·陷阱卡存在的场合，可以在自己场上表侧攻击表示特殊召唤。这张卡在场上表侧表示存在的场合，每次自己的准备阶段控制者受到1000分伤害。

During your End Phase, if you control no Spell or Trap Cards, you can Special Summon this card from your Graveyard in face-up Attack Position. This card's controller takes 1000 damage during each of their Standby Phases. -/
def samsaraLotus : Card :=
  { name := "献祭之莲", kind := .monster { level := 1, atk := 0, dfn := 0, race := .plant, attr := .dark }, series := ["Relinquished"] }

/-- 沙石怪（Sand Stone）· 地属性 · 岩石族 · 5 星 · 攻 1300 / 守 1600 · 通常怪兽 · 密码 73051941 -/
def sandStone : Card :=
  { name := "沙石怪", kind := .monster { level := 5, atk := 1300, dfn := 1600, race := .rock, attr := .earth, normal := true } }

/-- 雷魔神-桑迦（Sanga of the Thunder）· 光属性 · 雷族 · 7 星 · 攻 2600 / 守 2200 · 效果怪兽 · 密码 25955164 · 诱发即时效果

①：只在这张卡在场上表侧表示存在才有1次，这张卡被攻击的伤害计算时，以1只攻击怪兽为对象才能发动。那只攻击怪兽的攻击力变成0。

Once while face-up on the field, during damage calculation in your opponent's turn, if this card is being attacked (Quick Effect): You can target the attacking monster; make that target's ATK 0 during damage calculation only. -/
def sangaOfTheThunder : Card :=
  { name := "雷魔神-桑迦", kind := .monster { level := 7, atk := 2600, dfn := 2200, race := .thunder, attr := .light, quick := some { trigger := .damageCalc, effect := .zeroAttacker, once := true, oppTurn := true, attacked := true } } }

/-- 科学特殊兵（Science Soldier）· 暗属性 · 战士族 · 3 星 · 攻 800 / 守 800 · 通常怪兽 · 密码 67532912 -/
def scienceSoldier : Card :=
  { name := "科学特殊兵", kind := .monster { level := 3, atk := 800, dfn := 800, race := .warrior, attr := .dark, normal := true } }

/-- 深海切割手（Sea Kamen）· 水属性 · 水族 · 4 星 · 攻 1100 / 守 1300 · 通常怪兽 · 密码 71746462 -/
def seaKamen : Card :=
  { name := "深海切割手", kind := .monster { level := 4, atk := 1100, dfn := 1300, race := .aqua, attr := .water, normal := true } }

/-- 海之龙王（Sea King Dragon）· 水属性 · 海龙族 · 6 星 · 攻 2000 / 守 1700 · 通常怪兽 · 密码 23659124 -/
def seaKingDragon : Card :=
  { name := "海之龙王", kind := .monster { level := 6, atk := 2000, dfn := 1700, race := .seaSerpent, attr := .water, normal := true } }

/-- 暗黑之海龙兵（Sea Serpent Warrior of Darkness）· 水属性 · 海龙族 · 4 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 42071342 -/
def seaSerpentWarriorOfDarkness : Card :=
  { name := "暗黑之海龙兵", kind := .monster { level := 4, atk := 1800, dfn := 1500, race := .seaSerpent, attr := .water, normal := true } }

/-- 封印师 明晴（Sealmaster Meisei）· 暗属性 · 魔法师族 · 3 星 · 攻 1100 / 守 900 · 通常怪兽 · 密码 2468169 -/
def sealmasterMeisei : Card :=
  { name := "封印师 明晴", kind := .monster { level := 3, atk := 1100, dfn := 900, race := .spellcaster, attr := .dark, normal := true }, series := ["Name-Inverted Spiritualist"] }

/-- 黑暗随从者（Sectarian of Secrets）· 暗属性 · 魔法师族 · 2 星 · 攻 700 / 守 500 · 通常怪兽 · 密码 15507080 -/
def sectarianOfSecrets : Card :=
  { name := "黑暗随从者", kind := .monster { level := 2, atk := 700, dfn := 500, race := .spellcaster, attr := .dark, normal := true } }

/-- 圣夜龙（Seiyaryu）· 光属性 · 龙族 · 7 星 · 攻 2500 / 守 2300 · 通常怪兽 · 密码 6740720 -/
def seiyaryu : Card :=
  { name := "圣夜龙", kind := .monster { level := 7, atk := 2500, dfn := 2300, race := .dragon, attr := .light, normal := true } }

/-- 千年原人（Sengenjin）· 地属性 · 兽战士族 · 8 星 · 攻 2750 / 守 2500 · 通常怪兽 · 密码 76232340 -/
def sengenjin : Card :=
  { name := "千年原人", kind := .monster { level := 8, atk := 2750, dfn := 2500, race := .beastWarrior, attr := .earth, normal := true }, series := ["Millennium", "Sennen"] }

/-- 守卫海洋的战士（Sentinel of the Seas）· 水属性 · 水族 · 4 星 · 攻 1300 / 守 1000 · 通常怪兽 · 密码 85448931 -/
def sentinelOfTheSeas : Card :=
  { name := "守卫海洋的战士", kind := .monster { level := 4, atk := 1300, dfn := 1000, race := .aqua, attr := .water, normal := true } }

/-- 恶魔蛇（Serpent Marauder）· 地属性 · 爬虫类族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 82742611 -/
def serpentMarauder : Card :=
  { name := "恶魔蛇", kind := .monster { level := 2, atk := 700, dfn := 600, race := .reptile, attr := .earth, normal := true } }

/-- 邪恶骑士龙（Serpent Night Dragon）· 暗属性 · 龙族 · 7 星 · 攻 2350 / 守 2400 · 通常怪兽 · 密码 66516792 -/
def serpentNightDragon : Card :=
  { name := "邪恶骑士龙", kind := .monster { level := 7, atk := 2350, dfn := 2400, race := .dragon, attr := .dark, normal := true } }

/-- 地狱亡灵（Shadow Specter）· 暗属性 · 不死族 · 1 星 · 攻 500 / 守 200 · 通常怪兽 · 密码 40575313 -/
def shadowSpecter : Card :=
  { name := "地狱亡灵", kind := .monster { level := 1, atk := 500, dfn := 200, race := .zombie, attr := .dark, normal := true } }

/-- 形体抓取者（Shapesnatch）· 暗属性 · 机械族 · 5 星 · 攻 1200 / 守 1700 · 通常怪兽 · 密码 4035199 -/
def shapesnatch : Card :=
  { name := "形体抓取者", kind := .monster { level := 5, atk := 1200, dfn := 1700, race := .machine, attr := .dark, normal := true } }

/-- 光辉深渊（Shining Abyss）· 光属性 · 天使族 · 4 星 · 攻 1600 / 守 1800 · 通常怪兽 · 密码 87303357 -/
def shiningAbyss : Card :=
  { name := "光辉深渊", kind := .monster { level := 4, atk := 1600, dfn := 1800, race := .fairy, attr := .light, normal := true }, series := ["Abyss-"] }

/-- 友谊天使（Shining Friendship）· 光属性 · 天使族 · 4 星 · 攻 1300 / 守 1100 · 通常怪兽 · 密码 82085619 -/
def shiningFriendship : Card :=
  { name := "友谊天使", kind := .monster { level := 4, atk := 1300, dfn := 1100, race := .fairy, attr := .light, normal := true }, series := ["Recolored counterpart"] }

/-- G战队 黑亮（Shiny Black "C" Squadder）· 地属性 · 昆虫族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 4148264 -/
def shinyBlackCSquadder : Card :=
  { name := "G战队 黑亮", kind := .monster { level := 4, atk := 2000, dfn := 0, race := .insect, attr := .earth, normal := true }, series := ["\"C\""] }

/-- 铁铲粉碎机（Shovel Crusher）· 地属性 · 机械族 · 3 星 · 攻 900 / 守 1200 · 通常怪兽 · 密码 71950093 -/
def shovelCrusher : Card :=
  { name := "铁铲粉碎机", kind := .monster { level := 3, atk := 900, dfn := 1200, race := .machine, attr := .earth, normal := true } }

/-- 银牙狼（Silver Fang）· 地属性 · 兽族 · 3 星 · 攻 1200 / 守 800 · 通常怪兽 · 密码 90357090 -/
def silverFang : Card :=
  { name := "银牙狼", kind := .monster { level := 3, atk := 1200, dfn := 800, race := .beast, attr := .earth, normal := true } }

/-- 骨犬 小栗子（Skull Dog Marron）· 地属性 · 兽族 · 4 星 · 攻 1350 / 守 2000 · 通常怪兽 · 密码 86652646 -/
def skullDogMarron : Card :=
  { name := "骨犬 小栗子", kind := .monster { level := 4, atk := 1350, dfn := 2000, race := .beast, attr := .earth, normal := true }, series := ["Dog Marron"] }

/-- 海贼船 血骸骨号（Skull Mariner）· 水属性 · 战士族 · 4 星 · 攻 1600 / 守 900 · 通常怪兽 · 密码 5265750 -/
def skullMariner : Card :=
  { name := "海贼船 血骸骨号", kind := .monster { level := 4, atk := 1600, dfn := 900, race := .warrior, attr := .water, normal := true } }

/-- 天空猎手（Skull Red Bird）· 风属性 · 鸟兽族 · 4 星 · 攻 1550 / 守 1200 · 通常怪兽 · 密码 10202894 -/
def skullRedBird : Card :=
  { name := "天空猎手", kind := .monster { level := 4, atk := 1550, dfn := 1200, race := .wingedBeast, attr := .wind, normal := true } }

/-- 白骨（Skull Servant）· 暗属性 · 不死族 · 1 星 · 攻 300 / 守 200 · 通常怪兽 · 密码 32274490 -/
def skullServant : Card :=
  { name := "白骨", kind := .monster { level := 1, atk := 300, dfn := 200, race := .zombie, attr := .dark, normal := true }, series := ["Wight"] }

/-- 死亡潜行者（Skull Stalker）· 暗属性 · 战士族 · 3 星 · 攻 900 / 守 800 · 通常怪兽 · 密码 54844990 -/
def skullStalker : Card :=
  { name := "死亡潜行者", kind := .monster { level := 3, atk := 900, dfn := 800, race := .warrior, attr := .dark, normal := true } }

/-- 天空龙（Sky Dragon）· 风属性 · 龙族 · 6 星 · 攻 1900 / 守 1800 · 通常怪兽 · 密码 95288024 -/
def skyDragon : Card :=
  { name := "天空龙", kind := .monster { level := 6, atk := 1900, dfn := 1800, race := .dragon, attr := .wind, normal := true } }

/-- 鸟人（Sky Scout）· 风属性 · 鸟兽族 · 4 星 · 攻 1800 / 守 600 · 通常怪兽 · 密码 30532390 -/
def skyScout : Card :=
  { name := "鸟人", kind := .monster { level := 4, atk := 1800, dfn := 600, race := .wingedBeast, attr := .wind, normal := true } }

/-- 睡狮子（Sleeping Lion）· 地属性 · 兽族 · 4 星 · 攻 700 / 守 1700 · 通常怪兽 · 密码 40200834 -/
def sleepingLion : Card :=
  { name := "睡狮子", kind := .monster { level := 4, atk := 700, dfn := 1700, race := .beast, attr := .earth, normal := true } }

/-- 蛙形史莱姆（Slime Toad）· 水属性 · 水族 · 2 星 · 攻 700 / 守 500 · 通常怪兽 · 密码 68638985 -/
def slimeToad : Card :=
  { name := "蛙形史莱姆", kind := .monster { level := 2, atk := 700, dfn := 500, race := .aqua, attr := .water, normal := true } }

/-- 角子老虎机AM-7（Slot Machine）· 暗属性 · 机械族 · 7 星 · 攻 2000 / 守 2300 · 通常怪兽 · 密码 3797883 -/
def slotMachine : Card :=
  { name := "角子老虎机AM-7", kind := .monster { level := 7, atk := 2000, dfn := 2300, race := .machine, attr := .dark, normal := true } }

/-- 蛇椰树（Snakeyashi）· 地属性 · 植物族 · 4 星 · 攻 1000 / 守 1200 · 通常怪兽 · 密码 29802344 -/
def snakeyashi : Card :=
  { name := "蛇椰树", kind := .monster { level := 4, atk := 1000, dfn := 1200, race := .plant, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 他者（Soitsu）· 风属性 · 天使族 · 3 星 · 攻 0 / 守 0 · 通常怪兽 · 密码 60246171 -/
def soitsu : Card :=
  { name := "他者", kind := .monster { level := 3, atk := 0, dfn := 0, race := .fairy, attr := .wind, normal := true }, series := ["itsu"] }

/-- 孤寂（Solitude）· 地属性 · 兽战士族 · 3 星 · 攻 1050 / 守 1000 · 通常怪兽 · 密码 84794011 -/
def solitude : Card :=
  { name := "孤寂", kind := .monster { level := 3, atk := 1050, dfn := 1000, race := .beastWarrior, attr := .earth, normal := true } }

/-- 音速鸭（Sonic Duck）· 风属性 · 鸟兽族 · 3 星 · 攻 1700 / 守 700 · 通常怪兽 · 密码 84696266 -/
def sonicDuck : Card :=
  { name := "音速鸭", kind := .monster { level := 3, atk := 1700, dfn := 700, race := .wingedBeast, attr := .wind, normal := true } }

/-- 音女（Sonic Maid）· 地属性 · 战士族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 38942059 -/
def sonicMaid : Card :=
  { name := "音女", kind := .monster { level := 3, atk := 1200, dfn := 900, race := .warrior, attr := .earth, normal := true } }

/-- 死亡巫师（Sorcerer of the Doomed）· 暗属性 · 魔法师族 · 4 星 · 攻 1450 / 守 1200 · 通常怪兽 · 密码 49218300 -/
def sorcererOfTheDoomed : Card :=
  { name := "死亡巫师", kind := .monster { level := 4, atk := 1450, dfn := 1200, race := .spellcaster, attr := .dark, normal := true } }

/-- 魂虎（Soul Tiger）· 地属性 · 兽族 · 4 星 · 攻 0 / 守 2100 · 通常怪兽 · 密码 15734813 -/
def soulTiger : Card :=
  { name := "魂虎", kind := .monster { level := 4, atk := 0, dfn := 2100, race := .beast, attr := .earth, normal := true } }

/-- 食魂鱼（Souleater）· 地属性 · 鱼族 · 4 星 · 攻 1200 / 守 0 · 通常怪兽 · 密码 31242786 -/
def souleater : Card :=
  { name := "食魂鱼", kind := .monster { level := 4, atk := 1200, dfn := 0, race := .fish, attr := .earth, normal := true } }

/-- 怨念集合体（Souls of the Forgotten）· 暗属性 · 恶魔族 · 2 星 · 攻 900 / 守 200 · 通常怪兽 · 密码 4920010 -/
def soulsOfTheForgotten : Card :=
  { name := "怨念集合体", kind := .monster { level := 2, atk := 900, dfn := 200, race := .fiend, attr := .dark, normal := true } }

/-- 太空翻车鱼（Space Mambo）· 水属性 · 鱼族 · 4 星 · 攻 1700 / 守 1000 · 通常怪兽 · 密码 36119641 -/
def spaceMambo : Card :=
  { name := "太空翻车鱼", kind := .monster { level := 4, atk := 1700, dfn := 1000, race := .fish, attr := .water, normal := true } }

/-- 产卵短吻鳄（Spawn Alligator）· 水属性 · 爬虫类族 · 5 星 · 攻 2200 / 守 1000 · 效果怪兽 · 密码 39984786 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

把爬虫类族怪兽解放对这张卡的上级召唤成功的场合，把1只为这张卡的上级召唤而解放的怪兽在那个回合的结束阶段时从墓地往自己场上特殊召唤。

During the End Phase of the turn this card was Tribute Summoned by Tributing a Reptile-Type monster: Target 1 monster that was used for the Tribute Summon of this card; Special Summon it from the Graveyard. -/
def spawnAlligator : Card :=
  { name := "产卵短吻鳄", kind := .monster { level := 5, atk := 2200, dfn := 1000, race := .reptile, attr := .water } }

/-- 蛇女郎（Spherous Lady）· 地属性 · 岩石族 · 3 星 · 攻 400 / 守 1400 · 通常怪兽 · 密码 52121290 -/
def spherousLady : Card :=
  { name := "蛇女郎", kind := .monster { level := 3, atk := 400, dfn := 1400, race := .rock, attr := .earth, normal := true } }

/-- 尖刺海龙（Spike Seadra）· 水属性 · 海龙族 · 5 星 · 攻 1600 / 守 1300 · 通常怪兽 · 密码 85326399 -/
def spikeSeadra : Card :=
  { name := "尖刺海龙", kind := .monster { level := 5, atk := 1600, dfn := 1300, race := .seaSerpent, attr := .water, normal := true } }

/-- 尖钉头（Spikebot）· 暗属性 · 机械族 · 5 星 · 攻 1800 / 守 1700 · 通常怪兽 · 密码 87511987 -/
def spikebot : Card :=
  { name := "尖钉头", kind := .monster { level := 5, atk := 1800, dfn := 1700, race := .machine, attr := .dark, normal := true } }

/-- 恶魔蜗牛（Spiked Snail）· 暗属性 · 昆虫族 · 3 星 · 攻 700 / 守 1300 · 通常怪兽 · 密码 98075147 -/
def spikedSnail : Card :=
  { name := "恶魔蜗牛", kind := .monster { level := 3, atk := 700, dfn := 1300, race := .insect, attr := .dark, normal := true } }

/-- 螺旋龙（Spiral Serpent）· 水属性 · 海龙族 · 8 星 · 攻 2900 / 守 2900 · 通常怪兽 · 密码 32626733 -/
def spiralSerpent : Card :=
  { name := "螺旋龙", kind := .monster { level := 8, atk := 2900, dfn := 2900, race := .seaSerpent, attr := .water, normal := true } }

/-- 书之精灵 飞鹰主教（Spirit of the Books）· 风属性 · 鸟兽族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 14037717 -/
def spiritOfTheBooks : Card :=
  { name := "书之精灵 飞鹰主教", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .wingedBeast, attr := .wind, normal := true } }

/-- 微风之精灵（Spirit of the Breeze）· 风属性 · 天使族 · 3 星 · 攻 0 / 守 1800 · 效果怪兽 · 密码 53530069 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

只要这张卡在自己场上表侧攻击表示存在，每次自己的准备阶段回复1000基本分。

As long as this card remains in face-up Attack Position on your side of the field, increase your Life Points by 1000 points during each of your Standby Phases. -/
def spiritOfTheBreeze : Card :=
  { name := "微风之精灵", kind := .monster { level := 3, atk := 0, dfn := 1800, race := .fairy, attr := .wind } }

/-- 竖琴精灵（Spirit of the Harp）· 光属性 · 天使族 · 4 星 · 攻 800 / 守 2000 · 通常怪兽 · 密码 80770678 -/
def spiritOfTheHarp : Card :=
  { name := "竖琴精灵", kind := .monster { level := 4, atk := 800, dfn := 2000, race := .fairy, attr := .light, normal := true } }

/-- 山之精灵（Spirit of the Mountain）· 地属性 · 魔法师族 · 5 星 · 攻 1300 / 守 1800 · 通常怪兽 · 密码 34690519 -/
def spiritOfTheMountain : Card :=
  { name := "山之精灵", kind := .monster { level := 5, atk := 1300, dfn := 1800, race := .spellcaster, attr := .earth, normal := true } }

/-- 风之精灵（Spirit of the Winds）· 风属性 · 魔法师族 · 5 星 · 攻 1700 / 守 1400 · 通常怪兽 · 密码 54615781 -/
def spiritOfTheWinds : Card :=
  { name := "风之精灵", kind := .monster { level := 5, atk := 1700, dfn := 1400, race := .spellcaster, attr := .wind, normal := true } }

/-- 隐密天使-摇篮镰天使（Stealth Angecradle）· 暗属性 · 天使族 · 8 星 · 攻 2700 / 守 2700 · 通常怪兽 · 密码 64413994 -/
def stealthAngecradle : Card :=
  { name := "隐密天使-摇篮镰天使", kind := .monster { level := 8, atk := 2700, dfn := 2700, race := .fairy, attr := .dark, normal := true } }

/-- 包烤蒸骑-B公牛枪炮（Steam Knight - BULLauncher）· 炎属性 · 兽战士族 · 4 星 · 攻 1800 / 守 200 · 通常怪兽 · 密码 98588427 -/
def steamKnightBULLauncher : Card :=
  { name := "包烤蒸骑-B公牛枪炮", kind := .monster { level := 4, atk := 1800, dfn := 200, race := .beastWarrior, attr := .fire, normal := true } }

/-- 包烤蒸骑-汉堡排（Steam Knight - Hamburk）· 炎属性 · 战士族 · 8 星 · 攻 2500 / 守 200 · 通常怪兽 · 密码 23923758 -/
def steamKnightHamburk : Card :=
  { name := "包烤蒸骑-汉堡排", kind := .monster { level := 8, atk := 2500, dfn := 200, race := .warrior, attr := .fire, normal := true } }

/-- 钢铁巨神像（Steel Ogre Grotto #1）· 地属性 · 机械族 · 5 星 · 攻 1400 / 守 1800 · 通常怪兽 · 密码 29172562 -/
def steelOgreGrotto1 : Card :=
  { name := "钢铁巨神像", kind := .monster { level := 5, atk := 1400, dfn := 1800, race := .machine, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 铁腕巨人（Steel Ogre Grotto #2）· 地属性 · 机械族 · 6 星 · 攻 1900 / 守 2200 · 通常怪兽 · 密码 90908427 -/
def steelOgreGrotto2 : Card :=
  { name := "铁腕巨人", kind := .monster { level := 6, atk := 1900, dfn := 2200, race := .machine, attr := .earth, normal := true } }

/-- 退电之刺卫（Stinger the Electric Expeller）· 风属性 · 念动力族 · 3 星 · 攻 800 / 守 1000 · 调整 · 通常怪兽 · 密码 57649113 -/
def stingerTheElectricExpeller : Card :=
  { name := "退电之刺卫", kind := .monster { level := 3, atk := 800, dfn := 1000, race := .psychic, attr := .wind, normal := true, tuner := true } }

/-- 岩石犰狳（Stone Armadiller）· 地属性 · 岩石族 · 3 星 · 攻 800 / 守 1200 · 通常怪兽 · 密码 63432835 -/
def stoneArmadiller : Card :=
  { name := "岩石犰狳", kind := .monster { level := 3, atk := 800, dfn := 1200, race := .rock, attr := .earth, normal := true } }

/-- 岩石龙（Stone Dragon）· 地属性 · 岩石族 · 7 星 · 攻 2000 / 守 2300 · 通常怪兽 · 密码 68171737 -/
def stoneDragon : Card :=
  { name := "岩石龙", kind := .monster { level := 7, atk := 2000, dfn := 2300, race := .rock, attr := .earth, normal := true } }

/-- 岩石幽灵（Stone Ghost）· 地属性 · 岩石族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 72269672 -/
def stoneGhost : Card :=
  { name := "岩石幽灵", kind := .monster { level := 4, atk := 1200, dfn := 1000, race := .rock, attr := .earth, normal := true } }

/-- 岩石巨人（Stone Ogre Grotto）· 地属性 · 岩石族 · 5 星 · 攻 1600 / 守 1500 · 通常怪兽 · 密码 15023985 -/
def stoneOgreGrotto : Card :=
  { name := "岩石巨人", kind := .monster { level := 5, atk := 1600, dfn := 1500, race := .rock, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 食人玩偶（Stuffed Animal）· 地属性 · 战士族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 71068263 -/
def stuffedAnimal : Card :=
  { name := "食人玩偶", kind := .monster { level := 3, atk := 1200, dfn := 900, race := .warrior, attr := .earth, normal := true } }

/-- 女夜魔骑士（Succubus Knight）· 暗属性 · 战士族 · 5 星 · 攻 1650 / 守 1300 · 通常怪兽 · 密码 55291359 -/
def succubusKnight : Card :=
  { name := "女夜魔骑士", kind := .monster { level := 5, atk := 1650, dfn := 1300, race := .warrior, attr := .dark, normal := true }, series := ["Recolored counterpart"] }

/-- 水魔神-斯迦（Suijin）· 水属性 · 水族 · 7 星 · 攻 2500 / 守 2400 · 效果怪兽 · 密码 98434877 · 诱发即时效果

①：只在这张卡在场上表侧表示存在才有1次，这张卡被攻击的伤害计算时，以1只攻击怪兽为对象才能发动。那只攻击怪兽的攻击力变成0。

Once while face-up on the field, during damage calculation in your opponent's turn, if this card is being attacked (Quick Effect): You can target the attacking monster; make that target's ATK 0 during damage calculation only. -/
def suijin : Card :=
  { name := "水魔神-斯迦", kind := .monster { level := 7, atk := 2500, dfn := 2400, race := .aqua, attr := .water, quick := some { trigger := .damageCalc, effect := .zeroAttacker, once := true, oppTurn := true, attacked := true } } }

/-- 恶魔召唤（Summoned Skull）· 暗属性 · 恶魔族 · 6 星 · 攻 2500 / 守 1200 · 通常怪兽 · 密码 70781052 -/
def summonedSkull : Card :=
  { name := "恶魔召唤", kind := .monster { level := 6, atk := 2500, dfn := 1200, race := .fiend, attr := .dark, normal := true }, series := ["Archfiend", "Skull Archfiend"] }

/-- 圣种之地灵（Sunseed Genius Loci）· 地属性 · 植物族 · 1 星 · 攻 0 / 守 600 · 通常怪兽 · 密码 27520594 -/
def sunseedGeniusLoci : Card :=
  { name := "圣种之地灵", kind := .monster { level := 1, atk := 0, dfn := 600, race := .plant, attr := .earth, normal := true }, series := ["Sunseed"] }

/-- 阴暗处的协力者（Supporter in the Shadows）· 地属性 · 战士族 · 3 星 · 攻 1000 / 守 1000 · 通常怪兽 · 密码 41422426 -/
def supporterInTheShadows : Card :=
  { name := "阴暗处的协力者", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .warrior, attr := .earth, normal := true } }

/-- 抑制压缩对撞员（Suppression Collider）· 暗属性 · 电子界族 · 8 星 · 攻 2800 / 守 2600 · 通常怪兽 · 密码 92176681 -/
def suppressionCollider : Card :=
  { name := "抑制压缩对撞员", kind := .monster { level := 8, atk := 2800, dfn := 2600, race := .cyberse, attr := .dark, normal := true } }

/-- 剑龙（Sword Arm of Dragon）· 地属性 · 恐龙族 · 6 星 · 攻 1750 / 守 2030 · 通常怪兽 · 密码 13069066 -/
def swordArmOfDragon : Card :=
  { name := "剑龙", kind := .monster { level := 6, atk := 1750, dfn := 2030, race := .dinosaur, attr := .earth, normal := true } }

/-- 杀人机器（Sword Slasher）· 暗属性 · 机械族 · 5 星 · 攻 1450 / 守 1500 · 通常怪兽 · 密码 73911410 -/
def swordSlasher : Card :=
  { name := "杀人机器", kind := .monster { level := 5, atk := 1450, dfn := 1500, race := .machine, attr := .dark, normal := true } }

/-- 地星剑士（Swordsman of Landstar）· 地属性 · 战士族 · 3 星 · 攻 500 / 守 1200 · 通常怪兽 · 密码 3573512 -/
def swordsmanOfLandstar : Card :=
  { name := "地星剑士", kind := .monster { level := 3, atk := 500, dfn := 1200, race := .warrior, attr := .earth, normal := true } }

/-- 复仇的潜行剑士（Swordstalker）· 暗属性 · 战士族 · 6 星 · 攻 2000 / 守 1600 · 通常怪兽 · 密码 50005633 -/
def swordstalker : Card :=
  { name := "复仇的潜行剑士", kind := .monster { level := 6, atk := 2000, dfn := 1600, race := .warrior, attr := .dark, normal := true } }

/-- 法兰克斯（Synchar）· 地属性 · 兽族 · 3 星 · 攻 800 / 守 900 · 通常怪兽 · 密码 75646173 -/
def synchar : Card :=
  { name := "法兰克斯", kind := .monster { level := 3, atk := 800, dfn := 900, race := .beast, attr := .earth, normal := true } }

/-- 塔库利米诺斯（Takriminos）· 水属性 · 海龙族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 44073668 -/
def takriminos : Card :=
  { name := "塔库利米诺斯", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .seaSerpent, attr := .water, normal := true } }

/-- 橐蜚（Takuhee）· 风属性 · 鸟兽族 · 4 星 · 攻 1450 / 守 1000 · 通常怪兽 · 密码 3170832 -/
def takuhee : Card :=
  { name := "橐蜚", kind := .monster { level := 4, atk := 1450, dfn := 1000, race := .wingedBeast, attr := .wind, normal := true }, series := ["Recolored counterpart"] }

/-- 阴阳师 道（Tao the Chanter）· 地属性 · 魔法师族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 46247516 -/
def taoTheChanter : Card :=
  { name := "阴阳师 道", kind := .monster { level := 3, atk := 1200, dfn := 900, race := .spellcaster, attr := .earth, normal := true } }

/-- 海马兽（Tatsunootoshigo）· 地属性 · 兽族 · 5 星 · 攻 1350 / 守 1600 · 通常怪兽 · 密码 47922711 -/
def tatsunootoshigo : Card :=
  { name := "海马兽", kind := .monster { level := 5, atk := 1350, dfn := 1600, race := .beast, attr := .earth, normal := true } }

/-- 骷髅寺院（Temple of Skulls）· 暗属性 · 不死族 · 4 星 · 攻 900 / 守 1300 · 通常怪兽 · 密码 732302 -/
def templeOfSkulls : Card :=
  { name := "骷髅寺院", kind := .monster { level := 4, atk := 900, dfn := 1300, race := .zombie, attr := .dark, normal := true } }

/-- 温柔天使（Tenderness）· 光属性 · 天使族 · 3 星 · 攻 700 / 守 1400 · 通常怪兽 · 密码 57935140 -/
def tenderness : Card :=
  { name := "温柔天使", kind := .monster { level := 3, atk := 700, dfn := 1400, race := .fairy, attr := .light, normal := true }, series := ["Recolored counterpart"] }

/-- 藤蔓植物（Tentacle Plant）· 水属性 · 植物族 · 2 星 · 攻 500 / 守 600 · 通常怪兽 · 密码 60715406 -/
def tentaclePlant : Card :=
  { name := "藤蔓植物", kind := .monster { level := 2, atk := 500, dfn := 600, race := .plant, attr := .water, normal := true }, series := ["Recolored counterpart"] }

/-- 魔人 泰拉（Terra the Terrible）· 暗属性 · 恶魔族 · 4 星 · 攻 1200 / 守 1300 · 通常怪兽 · 密码 63308047 -/
def terraTheTerrible : Card :=
  { name := "魔人 泰拉", kind := .monster { level := 4, atk := 1200, dfn := 1300, race := .fiend, attr := .dark, normal := true }, series := ["Djinn"] }

/-- 灭绝国王鲑（Terrorking Salmon）· 水属性 · 鱼族 · 5 星 · 攻 2400 / 守 1000 · 通常怪兽 · 密码 78060096 -/
def terrorkingSalmon : Card :=
  { name := "灭绝国王鲑", kind := .monster { level := 5, atk := 2400, dfn := 1000, race := .fish, attr := .water, normal := true } }

/-- 食命者（That Which Feeds on Life）· 暗属性 · 恶魔族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 52367652 -/
def thatWhichFeedsOnLife : Card :=
  { name := "食命者", kind := .monster { level := 4, atk := 1200, dfn := 1000, race := .fiend, attr := .dark, normal := true } }

/-- 第13人的埋葬者（The 13th Grave）· 暗属性 · 不死族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 32864 -/
def the13thGrave : Card :=
  { name := "第13人的埋葬者", kind := .monster { level := 3, atk := 1200, dfn := 900, race := .zombie, attr := .dark, normal := true } }

/-- 英知之代行者 墨丘利（The Agent of Wisdom - Mercury）· 光属性 · 天使族 · 4 星 · 攻 0 / 守 1700 · 效果怪兽 · 密码 38730226 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：对方回合结束时，这张卡在自己的怪兽区域表侧表示存在，自己手卡是0张的场合，下次的自己准备阶段发动。自己从卡组抽1张。

Once per turn, during your Standby Phase, if you controlled this face-up card in your Monster Zone and had no cards in your hand at the end of the opponent's last turn: Draw 1 card. -/
def theAgentOfWisdomMercury : Card :=
  { name := "英知之代行者 墨丘利", kind := .monster { level := 4, atk := 0, dfn := 1700, race := .fairy, attr := .light }, series := ["The Agent"] }

/-- 独眼白虎（The All-Seeing White Tiger）· 风属性 · 兽族 · 3 星 · 攻 1300 / 守 500 · 通常怪兽 · 密码 32269855 -/
def theAllSeeingWhiteTiger : Card :=
  { name := "独眼白虎", kind := .monster { level := 3, atk := 1300, dfn := 500, race := .beast, attr := .wind, normal := true } }

/-- 魅惑的怪盗（The Bewitching Phantom Thief）· 暗属性 · 魔法师族 · 2 星 · 攻 700 / 守 700 · 通常怪兽 · 密码 24348204 -/
def theBewitchingPhantomThief : Card :=
  { name := "魅惑的怪盗", kind := .monster { level := 2, atk := 700, dfn := 700, race := .spellcaster, attr := .dark, normal := true } }

/-- 乌尔素姆之魔龙王（The Dark Dragon Lord of Ultum）· 地属性 · 龙族 · 8 星 · 攻 2000 / 守 2000 · 通常怪兽 · 密码 64537714 -/
def theDarkDragonLordOfUltum : Card :=
  { name := "乌尔素姆之魔龙王", kind := .monster { level := 8, atk := 2000, dfn := 2000, race := .dragon, attr := .earth, normal := true } }

/-- 洞穴的潜龙（The Dragon Dwelling in the Cave）· 风属性 · 龙族 · 4 星 · 攻 1300 / 守 2000 · 通常怪兽 · 密码 93346024 -/
def theDragonDwellingInTheCave : Card :=
  { name := "洞穴的潜龙", kind := .monster { level := 4, atk := 1300, dfn := 2000, race := .dragon, attr := .wind, normal := true } }

/-- 死亡之足（The Drdek）· 暗属性 · 恶魔族 · 3 星 · 攻 700 / 守 800 · 通常怪兽 · 密码 8944575 -/
def theDrdek : Card :=
  { name := "死亡之足", kind := .monster { level := 3, atk := 700, dfn := 800, race := .fiend, attr := .dark, normal := true } }

/-- 死灵伯爵（The Earl of Demise）· 暗属性 · 恶魔族 · 5 星 · 攻 2000 / 守 700 · 通常怪兽 · 密码 66989694 -/
def theEarlOfDemise : Card :=
  { name := "死灵伯爵", kind := .monster { level := 5, atk := 2000, dfn := 700, race := .fiend, attr := .dark, normal := true } }

/-- 愤怒的海王（The Furious Sea King）· 水属性 · 水族 · 3 星 · 攻 800 / 守 700 · 通常怪兽 · 密码 18710707 -/
def theFuriousSeaKing : Card :=
  { name := "愤怒的海王", kind := .monster { level := 3, atk := 800, dfn := 700, race := .aqua, attr := .water, normal := true } }

/-- 梦魔的亡灵（The Gross Ghost of Fled Dreams）· 暗属性 · 恶魔族 · 4 星 · 攻 1300 / 守 1800 · 通常怪兽 · 密码 68049471 -/
def theGrossGhostOfFledDreams : Card :=
  { name := "梦魔的亡灵", kind := .monster { level := 4, atk := 1300, dfn := 1800, race := .fiend, attr := .dark, normal := true } }

/-- 魔导绅士-J（The Illusory Gentleman）· 暗属性 · 魔法师族 · 4 星 · 攻 1500 / 守 1600 · 通常怪兽 · 密码 83764996 -/
def theIllusoryGentleman : Card :=
  { name := "魔导绅士-J", kind := .monster { level := 4, atk := 1500, dfn := 1600, race := .spellcaster, attr := .dark, normal := true }, series := ["Prophecy"] }

/-- 审判之手（The Judgement Hand）· 地属性 · 战士族 · 3 星 · 攻 1400 / 守 700 · 通常怪兽 · 密码 28003512 -/
def theJudgementHand : Card :=
  { name := "审判之手", kind := .monster { level := 3, atk := 1400, dfn := 700, race := .warrior, attr := .earth, normal := true } }

/-- 泽塔次元的魔术王（The Magical King of Dimension Zeta）· 暗属性 · 魔法师族 · 4 星 · 攻 1600 / 守 1600 · 调整 · 通常怪兽 · 密码 42026772 -/
def theMagicalKingOfDimensionZeta : Card :=
  { name := "泽塔次元的魔术王", kind := .monster { level := 4, atk := 1600, dfn := 1600, race := .spellcaster, attr := .dark, normal := true, tuner := true } }

/-- 溶化的赤影（The Melting Red Shadow）· 水属性 · 水族 · 2 星 · 攻 500 / 守 700 · 通常怪兽 · 密码 98898173 -/
def theMeltingRedShadow : Card :=
  { name := "溶化的赤影", kind := .monster { level := 2, atk := 500, dfn := 700, race := .aqua, attr := .water, normal := true } }

/-- 绘画中的潜藏者（The Portrait's Secret）· 地属性 · 恶魔族 · 4 星 · 攻 1200 / 守 1500 · 通常怪兽 · 密码 32541773 -/
def thePortraitsSecret : Card :=
  { name := "绘画中的潜藏者", kind := .monster { level := 4, atk := 1200, dfn := 1500, race := .fiend, attr := .earth, normal := true } }

/-- 司暗的影子（The Shadow Who Controls the Dark）· 暗属性 · 恶魔族 · 3 星 · 攻 800 / 守 700 · 通常怪兽 · 密码 63125616 -/
def theShadowWhoControlsTheDark : Card :=
  { name := "司暗的影子", kind := .monster { level := 3, atk := 800, dfn := 700, race := .fiend, attr := .dark, normal := true } }

/-- 美杜莎的亡灵（The Snake Hair）· 暗属性 · 不死族 · 4 星 · 攻 1500 / 守 1200 · 通常怪兽 · 密码 29491031 -/
def theSnakeHair : Card :=
  { name := "美杜莎的亡灵", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .zombie, attr := .dark, normal := true } }

/-- 复活节岛石像（The Statue of Easter Island）· 地属性 · 岩石族 · 4 星 · 攻 1100 / 守 1400 · 通常怪兽 · 密码 10262698 -/
def theStatueOfEasterIsland : Card :=
  { name := "复活节岛石像", kind := .monster { level := 4, atk := 1100, dfn := 1400, race := .rock, attr := .earth, normal := true } }

/-- 泥浆潜居者（The Thing That Hides in the Mud）· 地属性 · 岩石族 · 4 星 · 攻 1200 / 守 1300 · 通常怪兽 · 密码 18180762 -/
def theThingThatHidesInTheMud : Card :=
  { name := "泥浆潜居者", kind := .monster { level := 4, atk := 1200, dfn := 1300, race := .rock, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 彷徨的亡者（The Wandering Doomed）· 暗属性 · 不死族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 93788854 -/
def theWanderingDoomed : Card :=
  { name := "彷徨的亡者", kind := .monster { level := 2, atk := 800, dfn := 600, race := .zombie, attr := .dark, normal := true }, series := ["Recolored counterpart"] }

/-- 邪恶蠕虫兽（The Wicked Worm Beast）· 地属性 · 兽族 · 3 星 · 攻 1400 / 守 700 · 效果怪兽 · 密码 6285791 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：自己结束阶段发动。场上的表侧表示的这张卡回到持有者手卡。

Once per turn, during your End Phase: Return this face-up card to the hand. -/
def theWickedWormBeast : Card :=
  { name := "邪恶蠕虫兽", kind := .monster { level := 3, atk := 1400, dfn := 700, race := .beast, attr := .earth }, series := ["Worm"] }

/-- 千眼邪教神（Thousand-Eyes Idol）· 暗属性 · 魔法师族 · 1 星 · 攻 0 / 守 0 · 通常怪兽 · 密码 27125110 -/
def thousandEyesIdol : Card :=
  { name := "千眼邪教神", kind := .monster { level := 1, atk := 0, dfn := 0, race := .spellcaster, attr := .dark, normal := true } }

/-- 三头基多（Three-Headed Geedo）· 暗属性 · 恶魔族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 78423643 -/
def threeHeadedGeedo : Card :=
  { name := "三头基多", kind := .monster { level := 4, atk := 1200, dfn := 1400, race := .fiend, attr := .dark, normal := true } }

/-- 2人3脚僵尸（Three-Legged Zombies）· 暗属性 · 不死族 · 3 星 · 攻 1100 / 守 800 · 通常怪兽 · 密码 33734439 -/
def threeLeggedZombies : Card :=
  { name := "2人3脚僵尸", kind := .monster { level := 3, atk := 1100, dfn := 800, race := .zombie, attr := .dark, normal := true } }

/-- 雷电小子（Thunder Kid）· 风属性 · 雷族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 15510988 -/
def thunderKid : Card :=
  { name := "雷电小子", kind := .monster { level := 2, atk := 700, dfn := 600, race := .thunder, attr := .wind, normal := true } }

/-- 老虎斧战士（Tiger Axe）· 地属性 · 兽战士族 · 4 星 · 攻 1300 / 守 1100 · 通常怪兽 · 密码 49791927 -/
def tigerAxe : Card :=
  { name := "老虎斧战士", kind := .monster { level := 4, atk := 1300, dfn := 1100, race := .beastWarrior, attr := .earth, normal := true } }

/-- 蛤蟆仙人（Toad Master）· 水属性 · 水族 · 3 星 · 攻 1000 / 守 1000 · 通常怪兽 · 密码 62671448 -/
def toadMaster : Card :=
  { name := "蛤蟆仙人", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .aqua, attr := .water, normal := true } }

/-- 撞击兽（Togex）· 地属性 · 兽族 · 5 星 · 攻 1600 / 守 1800 · 通常怪兽 · 密码 33878931 -/
def togex : Card :=
  { name := "撞击兽", kind := .monster { level := 5, atk := 1600, dfn := 1800, race := .beast, attr := .earth, normal := true } }

/-- 友伴恐龙（Tomozaurus）· 地属性 · 恐龙族 · 2 星 · 攻 500 / 守 400 · 通常怪兽 · 密码 46457856 -/
def tomozaurus : Card :=
  { name := "友伴恐龙", kind := .monster { level := 2, atk := 500, dfn := 400, race := .dinosaur, attr := .earth, normal := true } }

/-- 舌鱼（Tongyo）· 水属性 · 鱼族 · 4 星 · 攻 1350 / 守 800 · 通常怪兽 · 密码 69572024 -/
def tongyo : Card :=
  { name := "舌鱼", kind := .monster { level := 4, atk := 1350, dfn := 800, race := .fish, attr := .water, normal := true } }

/-- 卡通鳄鱼（Toon Alligator）· 水属性 · 爬虫类族 · 4 星 · 攻 800 / 守 1600 · 通常怪兽 · 密码 59383041 -/
def toonAlligator : Card :=
  { name := "卡通鳄鱼", kind := .monster { level := 4, atk := 800, dfn := 1600, race := .reptile, attr := .water, normal := true }, series := ["Toon"] }

/-- 犀牛（Torike）· 地属性 · 兽族 · 3 星 · 攻 1200 / 守 600 · 通常怪兽 · 密码 80813021 -/
def torike : Card :=
  { name := "犀牛", kind := .monster { level := 3, atk := 1200, dfn := 600, race := .beast, attr := .earth, normal := true } }

/-- 虎纹龙（Trakodon）· 地属性 · 恐龙族 · 3 星 · 攻 1300 / 守 800 · 通常怪兽 · 密码 42348802 -/
def trakodon : Card :=
  { name := "虎纹龙", kind := .monster { level := 3, atk := 1300, dfn := 800, race := .dinosaur, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 魔法剑士 特兰斯（Trance the Magic Swordsman）· 地属性 · 魔法师族 · 6 星 · 攻 2600 / 守 200 · 通常怪兽 · 密码 14214060 -/
def tranceTheMagicSwordsman : Card :=
  { name := "魔法剑士 特兰斯", kind := .monster { level := 6, atk := 2600, dfn := 200, race := .spellcaster, attr := .earth, normal := true } }

/-- 特伦特（Trent）· 地属性 · 植物族 · 5 星 · 攻 1500 / 守 1800 · 通常怪兽 · 密码 78780140 -/
def trent : Card :=
  { name := "特伦特", kind := .monster { level := 5, atk := 1500, dfn := 1800, race := .plant, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 三角魔龙（Tri-Horned Dragon）· 暗属性 · 龙族 · 8 星 · 攻 2850 / 守 2350 · 通常怪兽 · 密码 39111158 -/
def triHornedDragon : Card :=
  { name := "三角魔龙", kind := .monster { level := 8, atk := 2850, dfn := 2350, race := .dragon, attr := .dark, normal := true } }

/-- 地狱的裁判（Trial of Nightmare）· 暗属性 · 恶魔族 · 4 星 · 攻 1300 / 守 900 · 通常怪兽 · 密码 77827521 -/
def trialOfNightmare : Card :=
  { name := "地狱的裁判", kind := .monster { level := 4, atk := 1300, dfn := 900, race := .fiend, attr := .dark, normal := true } }

/-- 三连星之特利恩（Triple Star Trion）· 光属性 · 战士族 · 1 星 · 攻 100 / 守 100 · 效果怪兽 · 密码 34796454 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡作为上级召唤的解放送去墓地的回合的结束阶段时，这张卡可以从墓地特殊召唤。

During the End Phase, if this card is in the Graveyard because it was sent there this turn as a Tribute for a successful Tribute Summon: You can Special Summon this card from your Graveyard. -/
def tripleStarTrion : Card :=
  { name := "三连星之特利恩", kind := .monster { level := 1, atk := 100, dfn := 100, race := .warrior, attr := .light } }

/-- 地雷兽（Tripwire Beast）· 地属性 · 雷族 · 4 星 · 攻 1200 / 守 1300 · 通常怪兽 · 密码 45042329 -/
def tripwireBeast : Card :=
  { name := "地雷兽", kind := .monster { level := 4, atk := 1200, dfn := 1300, race := .thunder, attr := .earth, normal := true } }

/-- 调整战士（Tune Warrior）· 地属性 · 战士族 · 3 星 · 攻 1600 / 守 200 · 调整 · 通常怪兽 · 密码 74093656 -/
def tuneWarrior : Card :=
  { name := "调整战士", kind := .monster { level := 3, atk := 1600, dfn := 200, race := .warrior, attr := .earth, normal := true, tuner := true }, series := ["Warrior"] }

/-- 龟鸟（Turtle Bird）· 水属性 · 水族 · 6 星 · 攻 1900 / 守 1700 · 通常怪兽 · 密码 72929454 -/
def turtleBird : Card :=
  { name := "龟鸟", kind := .monster { level := 6, atk := 1900, dfn := 1700, race := .aqua, attr := .water, normal := true } }

/-- 龟狸（Turtle Raccoon）· 水属性 · 水族 · 3 星 · 攻 700 / 守 900 · 通常怪兽 · 密码 17441953 -/
def turtleRaccoon : Card :=
  { name := "龟狸", kind := .monster { level := 3, atk := 700, dfn := 900, race := .aqua, attr := .water, normal := true } }

/-- 龟虎（Turtle Tiger）· 水属性 · 水族 · 4 星 · 攻 1000 / 守 1500 · 通常怪兽 · 密码 37313348 -/
def turtleTiger : Card :=
  { name := "龟虎", kind := .monster { level := 4, atk := 1000, dfn := 1500, race := .aqua, attr := .water, normal := true }, series := ["Fan-Made Cards"] }

/-- 小水怪（Turu-Purun）· 水属性 · 水族 · 2 星 · 攻 450 / 守 500 · 通常怪兽 · 密码 59053232 -/
def turuPurun : Card :=
  { name := "小水怪", kind := .monster { level := 2, atk := 450, dfn := 500, race := .aqua, attr := .water, normal := true } }

/-- 格洛斯（Twin Long Rods #1）· 水属性 · 水族 · 3 星 · 攻 900 / 守 700 · 通常怪兽 · 密码 60589682 -/
def twinLongRods1 : Card :=
  { name := "格洛斯", kind := .monster { level := 3, atk := 900, dfn := 700, race := .aqua, attr := .water, normal := true }, series := ["Fan-Made Cards"] }

/-- 双尾（Twin Long Rods #2）· 水属性 · 水族 · 3 星 · 攻 850 / 守 700 · 通常怪兽 · 密码 29692206 -/
def twinLongRods2 : Card :=
  { name := "双尾", kind := .monster { level := 3, atk := 850, dfn := 700, race := .aqua, attr := .water, normal := true }, series := ["Recolored counterpart"] }

/-- 爆炎龙（Twin-Headed Fire Dragon）· 炎属性 · 炎族 · 6 星 · 攻 2200 / 守 1700 · 通常怪兽 · 密码 78984772 -/
def twinHeadedFireDragon : Card :=
  { name := "爆炎龙", kind := .monster { level := 6, atk := 2200, dfn := 1700, race := .pyro, attr := .fire, normal := true } }

/-- 双头恐龙王（Two-Headed King Rex）· 地属性 · 恐龙族 · 4 星 · 攻 1600 / 守 1200 · 通常怪兽 · 密码 94119974 -/
def twoHeadedKingRex : Card :=
  { name := "双头恐龙王", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .dinosaur, attr := .earth, normal := true }, series := ["King Rex"] }

/-- 双口的暗之支配者（Two-Mouth Darkruler）· 地属性 · 恐龙族 · 3 星 · 攻 900 / 守 700 · 通常怪兽 · 密码 57305373 -/
def twoMouthDarkruler : Card :=
  { name := "双口的暗之支配者", kind := .monster { level := 3, atk := 900, dfn := 700, race := .dinosaur, attr := .earth, normal := true } }

/-- 大炮鸟（Tyhone）· 风属性 · 鸟兽族 · 4 星 · 攻 1200 / 守 1400 · 通常怪兽 · 密码 72842870 -/
def tyhone : Card :=
  { name := "大炮鸟", kind := .monster { level := 4, atk := 1200, dfn := 1400, race := .wingedBeast, attr := .wind, normal := true }, series := ["Fan-Made Cards"] }

/-- 鲜红之龙（Tyhone #2）· 炎属性 · 龙族 · 6 星 · 攻 1700 / 守 1900 · 通常怪兽 · 密码 56789759 -/
def tyhone2 : Card :=
  { name := "鲜红之龙", kind := .monster { level := 6, atk := 1700, dfn := 1900, race := .dragon, attr := .fire, normal := true }, series := ["Recolored counterpart"] }

/-- 单轮车人（Unicycular）· 地属性 · 机械族 · 1 星 · 攻 100 / 守 100 · 通常怪兽 · 密码 57308711 -/
def unicycular : Card :=
  { name := "单轮车人", kind := .monster { level := 1, atk := 100, dfn := 100, race := .machine, attr := .earth, normal := true }, series := ["cular"] }

/-- 团结的反抗军（United Resistance）· 风属性 · 雷族 · 3 星 · 攻 1000 / 守 400 · 通常怪兽 · 密码 85936485 -/
def unitedResistance : Card :=
  { name := "团结的反抗军", kind := .monster { level := 3, atk := 1000, dfn := 400, race := .thunder, attr := .wind, normal := true }, series := ["Huge Revolution"] }

/-- 恶之无名战士（Unknown Warrior of Fiend）· 暗属性 · 战士族 · 3 星 · 攻 1000 / 守 500 · 通常怪兽 · 密码 97360116 -/
def unknownWarriorOfFiend : Card :=
  { name := "恶之无名战士", kind := .monster { level := 3, atk := 1000, dfn := 500, race := .warrior, attr := .dark, normal := true } }

/-- 荒野盗龙（Uraby）· 地属性 · 恐龙族 · 4 星 · 攻 1500 / 守 800 · 通常怪兽 · 密码 1784619 -/
def uraby : Card :=
  { name := "荒野盗龙", kind := .monster { level := 4, atk := 1500, dfn := 800, race := .dinosaur, attr := .earth, normal := true } }

/-- 牛鬼（Ushi Oni）· 暗属性 · 恶魔族 · 6 星 · 攻 2150 / 守 1950 · 通常怪兽 · 密码 48649353 -/
def ushiOni : Card :=
  { name := "牛鬼", kind := .monster { level := 6, atk := 2150, dfn := 1950, race := .fiend, attr := .dark, normal := true } }

/-- V-喷气虎（V-Tiger Jet）· 光属性 · 机械族 · 4 星 · 攻 1600 / 守 1800 · 通常怪兽 · 密码 51638941 -/
def vTigerJet : Card :=
  { name := "V-喷气虎", kind := .monster { level := 4, atk := 1600, dfn := 1800, race := .machine, attr := .light, normal := true }, series := ["A-to-Z"] }

/-- 蛇毒眼镜蛇（Venom Cobra）· 地属性 · 爬虫类族 · 4 星 · 攻 100 / 守 2000 · 通常怪兽 · 密码 22499463 -/
def venomCobra : Card :=
  { name := "蛇毒眼镜蛇", kind := .monster { level := 4, atk := 100, dfn := 2000, race := .reptile, attr := .earth, normal := true }, series := ["Venom"] }

/-- 暴雨怪（Violent Rain）· 水属性 · 水族 · 4 星 · 攻 1550 / 守 800 · 通常怪兽 · 密码 94042337 -/
def violentRain : Card :=
  { name := "暴雨怪", kind := .monster { level := 4, atk := 1550, dfn := 800, race := .aqua, attr := .water, normal := true }, series := ["Recolored counterpart"] }

/-- 女夜魔战士（Vishwar Randi）· 暗属性 · 战士族 · 3 星 · 攻 900 / 守 700 · 通常怪兽 · 密码 78556320 -/
def vishwarRandi : Card :=
  { name := "女夜魔战士", kind := .monster { level := 3, atk := 900, dfn := 700, race := .warrior, attr := .dark, normal := true } }

/-- 火山鼠（Volcanic Rat）· 炎属性 · 炎族 · 1 星 · 攻 500 / 守 500 · 通常怪兽 · 密码 33112041 -/
def volcanicRat : Card :=
  { name := "火山鼠", kind := .monster { level := 1, atk := 500, dfn := 500, race := .pyro, attr := .fire, normal := true }, series := ["Volcanic"] }

/-- 血腥魔兽人（Vorse Raider）· 暗属性 · 兽战士族 · 4 星 · 攻 1900 / 守 1200 · 通常怪兽 · 密码 14898066 -/
def vorseRaider : Card :=
  { name := "血腥魔兽人", kind := .monster { level := 4, atk := 1900, dfn := 1200, race := .beastWarrior, attr := .dark, normal := true } }

/-- 战士 戴·格雷法（Warrior Dai Grepher）· 地属性 · 战士族 · 4 星 · 攻 1700 / 守 1600 · 通常怪兽 · 密码 75953262 -/
def warriorDaiGrepher : Card :=
  { name := "战士 戴·格雷法", kind := .monster { level := 4, atk := 1700, dfn := 1600, race := .warrior, attr := .earth, normal := true }, series := ["Grepher"] }

/-- 杰拉的战士（Warrior of Zera）· 地属性 · 战士族 · 4 星 · 攻 1600 / 守 1600 · 通常怪兽 · 密码 66073051 -/
def warriorOfZera : Card :=
  { name := "杰拉的战士", kind := .monster { level := 4, atk := 1600, dfn := 1600, race := .warrior, attr := .earth, normal := true }, series := ["Zera"] }

/-- 水元素（Water Element）· 水属性 · 水族 · 3 星 · 攻 900 / 守 700 · 通常怪兽 · 密码 3732747 -/
def waterElement : Card :=
  { name := "水元素", kind := .monster { level := 3, atk := 900, dfn := 700, race := .aqua, attr := .water, normal := true } }

/-- 水之少女（Water Girl）· 水属性 · 水族 · 4 星 · 攻 1250 / 守 1000 · 通常怪兽 · 密码 55014050 -/
def waterGirl : Card :=
  { name := "水之少女", kind := .monster { level := 4, atk := 1250, dfn := 1000, race := .aqua, attr := .water, normal := true } }

/-- 水之魔导师（Water Magician）· 水属性 · 水族 · 4 星 · 攻 1400 / 守 1000 · 通常怪兽 · 密码 93343894 -/
def waterMagician : Card :=
  { name := "水之魔导师", kind := .monster { level := 4, atk := 1400, dfn := 1000, race := .aqua, attr := .water, normal := true }, series := ["Prophecy"] }

/-- 水之舞女（Water Omotics）· 水属性 · 水族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 2483611 -/
def waterOmotics : Card :=
  { name := "水之舞女", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .aqua, attr := .water, normal := true } }

/-- 水精灵（Water Spirit）· 水属性 · 水族 · 1 星 · 攻 400 / 守 1200 · 调整 · 通常怪兽 · 密码 487395 -/
def waterSpirit : Card :=
  { name := "水精灵", kind := .monster { level := 1, atk := 400, dfn := 1200, race := .aqua, attr := .water, normal := true, tuner := true } }

/-- 温蒂妮（Waterdragon Fairy）· 水属性 · 水族 · 3 星 · 攻 1100 / 守 700 · 通常怪兽 · 密码 66836598 -/
def waterdragonFairy : Card :=
  { name := "温蒂妮", kind := .monster { level := 3, atk := 1100, dfn := 700, race := .aqua, attr := .water, normal := true } }

/-- 电气尾龙（Wattaildragon）· 光属性 · 龙族 · 6 星 · 攻 2500 / 守 1000 · 通常怪兽 · 密码 87151205 -/
def wattaildragon : Card :=
  { name := "电气尾龙", kind := .monster { level := 6, atk := 2500, dfn := 1000, race := .dragon, attr := .light, normal := true }, series := ["Watt"] }

/-- 电气小子（Wattkid）· 光属性 · 雷族 · 3 星 · 攻 1000 / 守 500 · 通常怪兽 · 密码 27324313 -/
def wattkid : Card :=
  { name := "电气小子", kind := .monster { level := 3, atk := 1000, dfn := 500, race := .thunder, attr := .light, normal := true }, series := ["Watt"] }

/-- 气象控制员（Weather Control）· 光属性 · 天使族 · 2 星 · 攻 600 / 守 400 · 通常怪兽 · 密码 37243151 -/
def weatherControl : Card :=
  { name := "气象控制员", kind := .monster { level := 2, atk := 600, dfn := 400, race := .fairy, attr := .light, normal := true } }

/-- 气象精灵（Wetha）· 水属性 · 水族 · 3 星 · 攻 1000 / 守 900 · 通常怪兽 · 密码 96643568 -/
def wetha : Card :=
  { name := "气象精灵", kind := .monster { level := 3, atk := 1000, dfn := 900, race := .aqua, attr := .water, normal := true } }

/-- 鞭尾石像怪（Whiptail Crow）· 暗属性 · 恶魔族 · 4 星 · 攻 1650 / 守 1600 · 通常怪兽 · 密码 91996584 -/
def whiptailCrow : Card :=
  { name := "鞭尾石像怪", kind := .monster { level := 4, atk := 1650, dfn := 1600, race := .fiend, attr := .dark, normal := true }, series := ["Recolored counterpart"] }

/-- 白海豚（White Dolphin）· 水属性 · 鱼族 · 2 星 · 攻 500 / 守 400 · 通常怪兽 · 密码 92409659 -/
def whiteDolphin : Card :=
  { name := "白海豚", kind := .monster { level := 2, atk := 500, dfn := 400, race := .fish, attr := .water, normal := true }, series := ["White"] }

/-- 白尘妖（White Duston）· 光属性 · 恶魔族 · 1 星 · 攻 0 / 守 1000 · 通常怪兽 · 密码 3557275 -/
def whiteDuston : Card :=
  { name := "白尘妖", kind := .monster { level := 1, atk := 0, dfn := 1000, race := .fiend, attr := .light, normal := true }, series := ["Duston"] }

/-- 白魔导士 绒儿（White Magician Pikeru）· 光属性 · 魔法师族 · 2 星 · 攻 1200 / 守 0 · 效果怪兽 · 密码 81383947 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

在自己的准备阶段时，回复数值与自己场上存在的怪兽数量×400点等同的基本分。

During your Standby Phase: Gain 400 LP for each monster you control. -/
def whiteMagicianPikeru : Card :=
  { name := "白魔导士 绒儿", kind := .monster { level := 2, atk := 1200, dfn := 0, race := .spellcaster, attr := .light }, series := ["Prophecy"] }

/-- 魔头邪龙（Wicked Dragon with the Ersatz Head）· 风属性 · 龙族 · 3 星 · 攻 900 / 守 900 · 通常怪兽 · 密码 2957055 -/
def wickedDragonWithTheErsatzHead : Card :=
  { name := "魔头邪龙", kind := .monster { level := 3, atk := 900, dfn := 900, race := .dragon, attr := .wind, normal := true } }

/-- 威尔米（Wilmee）· 地属性 · 兽族 · 4 星 · 攻 1000 / 守 1200 · 通常怪兽 · 密码 92391084 -/
def wilmee : Card :=
  { name := "威尔米", kind := .monster { level := 4, atk := 1000, dfn := 1200, race := .beast, attr := .earth, normal := true } }

/-- 飞鹰（Wing Eagle）· 风属性 · 鸟兽族 · 5 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 47319141 -/
def wingEagle : Card :=
  { name := "飞鹰", kind := .monster { level := 5, atk := 1800, dfn := 1500, race := .wingedBeast, attr := .wind, normal := true } }

/-- 翼蛋精灵（Wing Egg Elf）· 光属性 · 天使族 · 3 星 · 攻 500 / 守 1300 · 通常怪兽 · 密码 98582704 -/
def wingEggElf : Card :=
  { name := "翼蛋精灵", kind := .monster { level := 3, atk := 500, dfn := 1300, race := .fairy, attr := .light, normal := true } }

/-- 暗黑杀手（Winged Cleaver）· 地属性 · 昆虫族 · 2 星 · 攻 700 / 守 700 · 通常怪兽 · 密码 39175982 -/
def wingedCleaver : Card :=
  { name := "暗黑杀手", kind := .monster { level := 2, atk := 700, dfn := 700, race := .insect, attr := .earth, normal := true } }

/-- 守城的翼龙（Winged Dragon, Guardian of the Fortress #1）· 风属性 · 龙族 · 4 星 · 攻 1400 / 守 1200 · 通常怪兽 · 密码 87796900 -/
def wingedDragonGuardianOfTheFortress1 : Card :=
  { name := "守城的翼龙", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .dragon, attr := .wind, normal := true } }

/-- 翼龙（Winged Dragon, Guardian of the Fortress #2）· 风属性 · 鸟兽族 · 4 星 · 攻 1200 / 守 1000 · 通常怪兽 · 密码 57405307 -/
def wingedDragonGuardianOfTheFortress2 : Card :=
  { name := "翼龙", kind := .monster { level := 4, atk := 1200, dfn := 1000, race := .wingedBeast, attr := .wind, normal := true }, series := ["Recolored counterpart"] }

/-- 诞生的天使（Winged Egg of New Life）· 光属性 · 天使族 · 5 星 · 攻 1400 / 守 1700 · 通常怪兽 · 密码 42418084 -/
def wingedEggOfNewLife : Card :=
  { name := "诞生的天使", kind := .monster { level := 5, atk := 1400, dfn := 1700, race := .fairy, attr := .light, normal := true }, series := ["Recolored counterpart"] }

/-- 邪炎之翼（Wings of Wicked Flame）· 炎属性 · 炎族 · 2 星 · 攻 700 / 守 600 · 通常怪兽 · 密码 92944626 -/
def wingsOfWickedFlame : Card :=
  { name := "邪炎之翼", kind := .monster { level := 2, atk := 700, dfn := 600, race := .pyro, attr := .fire, normal := true } }

/-- 织翼者（Wingweaver）· 光属性 · 天使族 · 7 星 · 攻 2750 / 守 2400 · 通常怪兽 · 密码 31447217 -/
def wingweaver : Card :=
  { name := "织翼者", kind := .monster { level := 7, atk := 2750, dfn := 2400, race := .fairy, attr := .light, normal := true } }

/-- 魔人 死亡撒旦（Witty Phantom）· 暗属性 · 恶魔族 · 4 星 · 攻 1400 / 守 1300 · 通常怪兽 · 密码 36304921 -/
def wittyPhantom : Card :=
  { name := "魔人 死亡撒旦", kind := .monster { level := 4, atk := 1400, dfn := 1300, race := .fiend, attr := .dark, normal := true }, series := ["Djinn"] }

/-- 狼（Wolf）· 地属性 · 兽族 · 3 星 · 攻 1200 / 守 800 · 通常怪兽 · 密码 49417509 -/
def wolf : Card :=
  { name := "狼", kind := .monster { level := 3, atk := 1200, dfn := 800, race := .beast, attr := .earth, normal := true } }

/-- 贝奥武夫狼（Wolf Axwielder）· 地属性 · 兽战士族 · 4 星 · 攻 1650 / 守 1000 · 通常怪兽 · 密码 56369281 -/
def wolfAxwielder : Card :=
  { name := "贝奥武夫狼", kind := .monster { level := 4, atk := 1650, dfn := 1000, race := .beastWarrior, attr := .earth, normal := true } }

/-- 木灵小丑（Wood Clown）· 地属性 · 战士族 · 3 星 · 攻 800 / 守 1200 · 通常怪兽 · 密码 17511156 -/
def woodClown : Card :=
  { name := "木灵小丑", kind := .monster { level := 3, atk := 800, dfn := 1200, race := .warrior, attr := .earth, normal := true } }

/-- 森之尸（Wood Remains）· 暗属性 · 不死族 · 3 星 · 攻 1000 / 守 900 · 通常怪兽 · 密码 17733394 -/
def woodRemains : Card :=
  { name := "森之尸", kind := .monster { level := 3, atk := 1000, dfn := 900, race := .zombie, attr := .dark, normal := true } }

/-- 人造木人18（Woodborg Inpachi）· 炎属性 · 机械族 · 5 星 · 攻 500 / 守 2500 · 通常怪兽 · 密码 35322812 -/
def woodborgInpachi : Card :=
  { name := "人造木人18", kind := .monster { level := 5, atk := 500, dfn := 2500, race := .machine, attr := .fire, normal := true }, series := ["Inpachi"] }

/-- 鳞虫（Worm Drake）· 地属性 · 爬虫类族 · 4 星 · 攻 1400 / 守 1500 · 通常怪兽 · 密码 73216412 -/
def wormDrake : Card :=
  { name := "鳞虫", kind := .monster { level := 4, atk := 1400, dfn := 1500, race := .reptile, attr := .earth, normal := true }, series := ["Worm"] }

/-- 鱼战士（Wow Warrior）· 水属性 · 鱼族 · 4 星 · 攻 1250 / 守 900 · 通常怪兽 · 密码 69750536 -/
def wowWarrior : Card :=
  { name := "鱼战士", kind := .monster { level := 4, atk := 1250, dfn := 900, race := .fish, attr := .water, normal := true } }

/-- 阁楼上的妖怪（Wretched Ghost of the Attic）· 暗属性 · 恶魔族 · 2 星 · 攻 550 / 守 400 · 通常怪兽 · 密码 17238333 -/
def wretchedGhostOfTheAttic : Card :=
  { name := "阁楼上的妖怪", kind := .monster { level := 2, atk := 550, dfn := 400, race := .fiend, attr := .dark, normal := true }, series := ["Recolored counterpart"] }

/-- X-首领加农（X-Head Cannon）· 光属性 · 机械族 · 4 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 62651957 -/
def xHeadCannon : Card :=
  { name := "X-首领加农", kind := .monster { level := 4, atk := 1800, dfn := 1500, race := .machine, attr := .light, normal := true }, series := ["A-to-Z"] }

/-- X-剑士 安娜佩瑞拉（X-Saber Anu Piranha）· 地属性 · 战士族 · 4 星 · 攻 1800 / 守 1100 · 通常怪兽 · 密码 23115241 -/
def xSaberAnuPiranha : Card :=
  { name := "X-剑士 安娜佩瑞拉", kind := .monster { level := 4, atk := 1800, dfn := 1100, race := .warrior, attr := .earth, normal := true }, series := ["Saber", "X-Saber"] }

/-- XX-剑士 暗黑之魂（XX-Saber Darksoul）· 地属性 · 兽族 · 3 星 · 攻 100 / 守 100 · 效果怪兽 · 密码 31383545 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：这张卡从自己场上送去墓地的回合的结束阶段才能发动。从卡组把1只「X-剑士」怪兽加入手卡。

Once per turn, during the End Phase, if this card is in the GY because it was sent there from your field this turn: You can add 1 "X-Saber" monster from your Deck to your hand. -/
def xXSaberDarksoul : Card :=
  { name := "XX-剑士 暗黑之魂", kind := .monster { level := 3, atk := 100, dfn := 100, race := .beast, attr := .earth }, series := ["Saber", "X-Saber", "XX-Saber"] }

/-- 切割机器人（Yaiba Robo）· 暗属性 · 机械族 · 4 星 · 攻 1000 / 守 1300 · 通常怪兽 · 密码 10315429 -/
def yaibaRobo : Card :=
  { name := "切割机器人", kind := .monster { level := 4, atk := 1000, dfn := 1300, race := .machine, attr := .dark, normal := true } }

/-- 三头巨龙（Yamadron）· 炎属性 · 龙族 · 5 星 · 攻 1600 / 守 1800 · 通常怪兽 · 密码 70345785 -/
def yamadron : Card :=
  { name := "三头巨龙", kind := .monster { level := 5, atk := 1600, dfn := 1800, race := .dragon, attr := .fire, normal := true } }

/-- 八俣龙绘卷（Yamatano Dragon Scroll）· 风属性 · 龙族 · 2 星 · 攻 900 / 守 300 · 通常怪兽 · 密码 76704943 -/
def yamatanoDragonScroll : Card :=
  { name := "八俣龙绘卷", kind := .monster { level := 2, atk := 900, dfn := 300, race := .dragon, attr := .wind, normal := true } }

/-- 宝箱鬼（Yaranzo）· 暗属性 · 不死族 · 4 星 · 攻 1300 / 守 1500 · 通常怪兽 · 密码 71280811 -/
def yaranzo : Card :=
  { name := "宝箱鬼", kind := .monster { level := 4, atk := 1300, dfn := 1500, race := .zombie, attr := .dark, normal := true } }

/-- 椰树（Yashinoki）· 地属性 · 植物族 · 2 星 · 攻 800 / 守 600 · 通常怪兽 · 密码 41061625 -/
def yashinoki : Card :=
  { name := "椰树", kind := .monster { level := 2, atk := 800, dfn := 600, race := .plant, attr := .earth, normal := true } }

/-- 尤蒙刚德（Yormungarde）· 地属性 · 爬虫类族 · 3 星 · 攻 1200 / 守 900 · 通常怪兽 · 密码 17115745 -/
def yormungarde : Card :=
  { name := "尤蒙刚德", kind := .monster { level := 3, atk := 1200, dfn := 900, race := .reptile, attr := .earth, normal := true }, series := ["Recolored counterpart"] }

/-- 铠武者 斩鬼（Zanki）· 地属性 · 战士族 · 5 星 · 攻 1500 / 守 1700 · 通常怪兽 · 密码 30090452 -/
def zanki : Card :=
  { name := "铠武者 斩鬼", kind := .monster { level := 5, atk := 1500, dfn := 1700, race := .warrior, attr := .earth, normal := true } }

/-- 龙虾怪（Zarigun）· 水属性 · 水族 · 2 星 · 攻 600 / 守 700 · 通常怪兽 · 密码 10598400 -/
def zarigun : Card :=
  { name := "龙虾怪", kind := .monster { level := 2, atk := 600, dfn := 700, race := .aqua, attr := .water, normal := true } }

/-- 零点守卫士（Zero Gardna）· 地属性 · 战士族 · 4 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 93816465 · 诱发即时效果

把这张卡解放发动。这个回合自己怪兽不会被战斗破坏，和对方怪兽的战斗发生的对自己的战斗伤害变成0。这个效果在对方回合也能发动。

You can Tribute this card to activate its effect. If you do, monsters you control cannot be destroyed by battle, and you take no Battle Damage, during this turn. This effect can be activated during either player's turn. -/
def zeroGardna : Card :=
  { name := "零点守卫士", kind := .monster { level := 4, atk := 0, dfn := 0, race := .warrior, attr := .earth, quick := some { trigger := .free, effect := .waboku, tribute := true } } }

/-- 恶魔兽灵（Zoa）· 暗属性 · 恶魔族 · 7 星 · 攻 2600 / 守 1900 · 通常怪兽 · 密码 24311372 -/
def zoa : Card :=
  { name := "恶魔兽灵", kind := .monster { level := 7, atk := 2600, dfn := 1900, race := .fiend, attr := .dark, normal := true } }

/-- 僵尸男孩（Zombino）· 地属性 · 不死族 · 4 星 · 攻 2000 / 守 0 · 通常怪兽 · 密码 14575467 -/
def zombino : Card :=
  { name := "僵尸男孩", kind := .monster { level := 4, atk := 2000, dfn := 0, race := .zombie, attr := .earth, normal := true } }

/-- 暗黑界的骑士 祖尔（Zure, Knight of Dark World）· 暗属性 · 恶魔族 · 4 星 · 攻 1800 / 守 1500 · 通常怪兽 · 密码 7459013 -/
def zureKnightOfDarkWorld : Card :=
  { name := "暗黑界的骑士 祖尔", kind := .monster { level := 4, atk := 1800, dfn := 1500, race := .fiend, attr := .dark, normal := true }, series := ["Dark World"] }

/-- 正义盟军 无限虫（Ally of Justice Unlimiter）· 暗属性 · 机械族 · 2 星 · 攻 600 / 守 200 · 效果怪兽 · 密码 82377606 · 起动效果

把这张卡解放发动。自己场上表侧表示存在的1只名字带有「正义盟军」的怪兽的原本攻击力直到这个回合的结束阶段时变成2倍。

You can Tribute this card, then target 1 "Ally of Justice" monster you control; that target's ATK becomes double its original ATK until the end of this turn. -/
def allyOfJusticeUnlimiter : Card :=
  { name := "正义盟军 无限虫", kind := .monster { level := 2, atk := 600, dfn := 200, race := .machine, attr := .dark, ignition := some { effect := .trig (.setStat { who := (.one { side := some .mine, series := some "Ally of Justice" }), val := (.orig 2) }), cost := .self } }, series := ["Ally of Justice"] }

/-- 亚马逊射手（Amazoness Archer）· 地属性 · 战士族 · 4 星 · 攻 1400 / 守 1000 · 效果怪兽 · 密码 91869203 · 起动效果

①：把自己场上2只怪兽解放才能发动。给与对方1200伤害。

You can Tribute 2 monsters; inflict 1200 damage to your opponent. -/
def amazonessArcher : Card :=
  { name := "亚马逊射手", kind := .monster { level := 4, atk := 1400, dfn := 1000, race := .warrior, attr := .earth, ignition := some { effect := .trig (.damage 1200 0), cost := .tribute 2 { faceDown := true } } }, series := ["Amazoness"] }

/-- 对空放花（Anti-Aircraft Flower）· 地属性 · 植物族 · 3 星 · 攻 0 / 守 1600 · 效果怪兽 · 密码 65064143 · 起动效果

每祭掉自己场上1只昆虫族怪兽，给与对方基本分800分的伤害。

By tributing 1 Insect-Type monster on your side of the field, inflict 800 points of damage to your opponent's Life Points. -/
def antiAircraftFlower : Card :=
  { name := "对空放花", kind := .monster { level := 3, atk := 0, dfn := 1600, race := .plant, attr := .earth, ignition := some { effect := .trig (.damage 800 0), cost := .tribute 1 { races := [.insect], faceDown := true } } } }

/-- 水伶女·龙鱼（Aquaactress Arowana）· 水属性 · 水族 · 6 星 · 攻 2000 / 守 2000 · 效果怪兽 · 密码 92053608 · 起动效果

①：1回合1次，自己主要阶段才能发动。从卡组把1只「水伶女」怪兽加入手卡。

Once per turn: You can add 1 "Aquaactress" monster from your Deck to your hand. -/
def aquaactressArowana : Card :=
  { name := "水伶女·龙鱼", kind := .monster { level := 6, atk := 2000, dfn := 2000, race := .aqua, attr := .water, ignition := some { effect := .trig (.search { series := some "Aquaactress" } false), once := true } }, series := ["Aquaactress"] }

/-- 水伶女·孔雀鱼（Aquaactress Guppy）· 水属性 · 水族 · 2 星 · 攻 600 / 守 600 · 效果怪兽 · 密码 66668900 · 起动效果

①：1回合1次，自己主要阶段才能发动。从手卡把1只「水伶女」怪兽特殊召唤。

Once per turn: You can Special Summon 1 "Aquaactress" monster from your hand. -/
def aquaactressGuppy : Card :=
  { name := "水伶女·孔雀鱼", kind := .monster { level := 2, atk := 600, dfn := 600, race := .aqua, attr := .water, ignition := some { effect := .trig (.summonCard .hand { series := some "Aquaactress" } none), once := true } }, series := ["Aquaactress"] }

/-- 水伶女·灯鱼（Aquaactress Tetra）· 水属性 · 水族 · 1 星 · 攻 300 / 守 300 · 效果怪兽 · 密码 39260991 · 起动效果

①：1回合1次，自己主要阶段才能发动。从卡组把1张「水族馆」卡加入手卡。

Once per turn: You can add 1 "Aquarium" card from your Deck to your hand. -/
def aquaactressTetra : Card :=
  { name := "水伶女·灯鱼", kind := .monster { level := 1, atk := 300, dfn := 300, race := .aqua, attr := .water, ignition := some { effect := .trig (.search { series := some "Aquarium", sort := .any } false), once := true } }, series := ["Aquaactress"] }

/-- 甲蜂（Armored Bee）· 风属性 · 昆虫族 · 4 星 · 攻 1600 / 守 1200 · 效果怪兽 · 密码 86915847 · 起动效果

1回合1次，选择对方场上表侧表示存在的1只怪兽才能发动。选择的对方怪兽的攻击力直到结束阶段时变成一半数值。

Once per turn: You can target 1 face-up monster your opponent controls; halve that target's ATK until the End Phase. -/
def armoredBee : Card :=
  { name := "甲蜂", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .insect, attr := .wind, ignition := some { effect := .trig (.setStat { who := (.one { side := some .opp }), val := .half }), once := true } } }

/-- 钢铁指猴（Aye-Iron）· 地属性 · 机械族 · 4 星 · 攻 1600 / 守 1800 · 效果怪兽 · 密码 42969214 · 起动效果

1回合1次，自己的主要阶段时可以让这张卡的攻击力上升400。这个效果发动的回合，这张卡不能攻击。

Once per turn: You can have this card gain 400 ATK. This card cannot attack the turn you activate this effect. -/
def ayeIron : Card :=
  { name := "钢铁指猴", kind := .monster { level := 4, atk := 1600, dfn := 1800, race := .machine, attr := .earth, ignition := some { effect := .trig (.grow { n := 400 }), once := true, noAttack := true } } }

/-- 黑龙之雏（Black Dragon's Chick）· 暗属性 · 龙族 · 1 星 · 攻 800 / 守 500 · 效果怪兽 · 密码 36262024 · 起动效果

把自己场上表侧表示存在的这张卡送去墓地才能发动。从手卡把1只「真红眼黑龙」特殊召唤。

You can send this face-up card you control to the GY; Special Summon 1 "Red-Eyes Black Dragon" from your hand. -/
def blackDragonsChick : Card :=
  { name := "黑龙之雏", kind := .monster { level := 1, atk := 800, dfn := 500, race := .dragon, attr := .dark, ignition := some { effect := .trig (.summonCard .hand { name := some "真红眼黑龙" } none), cost := .self true } } }

/-- 黑羽-龙卷之哈里肯（Blackwing - Hurricane the Tornado）· 暗属性 · 鸟兽族 · 1 星 · 攻 0 / 守 0 · 调整 · 效果怪兽 · 密码 36442179 · 起动效果

①：1回合1次，以场上1只同调怪兽为对象才能发动。这张卡的攻击力直到回合结束时变成和作为对象的怪兽的攻击力相同。

Once per turn: You can target 1 Synchro Monster on the field; this card's ATK becomes that monster's current ATK, until the end of this turn. -/
def blackwingHurricaneTheTornado : Card :=
  { name := "黑羽-龙卷之哈里肯", kind := .monster { level := 1, atk := 0, dfn := 0, race := .wingedBeast, attr := .dark, tuner := true, ignition := some { effect := .trig (.setStat { own := true, who := (.one { type := some .synchro }), val := .same, copy := true }), once := true } }, series := ["Blackwing"] }

/-- 加农炮兵（Cannon Soldier）· 暗属性 · 机械族 · 4 星 · 攻 1400 / 守 1300 · 效果怪兽 · 密码 11384280 · 起动效果

可以把自己场上存在的1只怪兽解放，给与对方基本分500分伤害。

You can Tribute 1 monster; inflict 500 damage to your opponent. -/
def cannonSoldier : Card :=
  { name := "加农炮兵", kind := .monster { level := 4, atk := 1400, dfn := 1300, race := .machine, attr := .dark, ignition := some { effect := .trig (.damage 500 0), cost := .tribute 1 { faceDown := true } } } }

/-- 大型加农炮兵（Cannon Soldier MK-2）· 地属性 · 机械族 · 5 星 · 攻 1900 / 守 1200 · 效果怪兽 · 密码 14702066 · 起动效果

每把自己场上存在的2只怪兽作为祭品，给与对方基本分1500分伤害。

You can Tribute 2 monsters to inflict 1500 damage to your opponent. -/
def cannonSoldierMK2 : Card :=
  { name := "大型加农炮兵", kind := .monster { level := 5, atk := 1900, dfn := 1200, race := .machine, attr := .earth, ignition := some { effect := .trig (.damage 1500 0), cost := .tribute 2 { faceDown := true } } } }

/-- 卡片除外士（Card Ejector）· 地属性 · 魔法师族 · 3 星 · 攻 400 / 守 400 · 效果怪兽 · 密码 26701483 · 起动效果

选择对方墓地存在的1张卡从游戏中除外。这个效果1回合只能使用1次。

Once per turn: You can target 1 card in your opponent's Graveyard; banish that target. -/
def cardEjector : Card :=
  { name := "卡片除外士", kind := .monster { level := 3, atk := 400, dfn := 400, race := .spellcaster, attr := .earth, ignition := some { effect := .trig (.banishGrave { sort := .any }), once := true } } }

/-- 弹射龟（Catapult Turtle）· 水属性 · 水族 · 5 星 · 攻 1000 / 守 2000 · 效果怪兽 · 密码 95727991 · 起动效果

1回合1次，把自己场上1只怪兽解放才能发动。给与对方基本分解放的怪兽的攻击力一半数值的伤害。

Once per turn: You can Tribute 1 monster; inflict damage to your opponent equal to half the Tributed monster's ATK on the field. -/
def catapultTurtle : Card :=
  { name := "弹射龟", kind := .monster { level := 5, atk := 1000, dfn := 2000, race := .aqua, attr := .water, ignition := some { effect := .halfTributeAtk, cost := .tribute 1 { faceDown := true }, once := true } } }

/-- 急匆匆弓手（Chachaka Archer）· 风属性 · 战士族 · 6 星 · 攻 1200 / 守 1800 · 效果怪兽 · 密码 83021423 · 起动效果

1回合1次，选择场上1张魔法·陷阱卡才能发动。选择的卡破坏。

Once per turn: You can target 1 Spell/Trap Card on the field; destroy it. -/
def chachakaArcher : Card :=
  { name := "急匆匆弓手", kind := .monster { level := 6, atk := 1200, dfn := 1800, race := .warrior, attr := .wind, ignition := some { effect := .trig .destroySpellTrap, once := true } } }

/-- 贤者 喀戎（Chiron the Mage）· 地属性 · 兽战士族 · 4 星 · 攻 1800 / 守 1000 · 效果怪兽 · 密码 16956455 · 起动效果

从手卡丢弃1张魔法卡。对方场上的1张魔法·陷阱卡破坏。这个效果1回合只能使用1次。

Once per turn: You can discard 1 Spell, then target 1 Spell/Trap your opponent controls; destroy that target. -/
def chironTheMage : Card :=
  { name := "贤者 喀戎", kind := .monster { level := 4, atk := 1800, dfn := 1000, race := .beastWarrior, attr := .earth, ignition := some { effect := .trig (.destroyCard { monsters := false, side := some .opp }), cost := .discard 1 { sort := .spell none }, once := true } } }

/-- 先史遗产 卡布雷拉投石机（Chronomaly Cabrera Trebuchet）· 地属性 · 岩石族 · 4 星 · 攻 0 / 守 1800 · 效果怪兽 · 密码 20154092 · 起动效果

1回合1次，把这张卡以外的自己场上1只名字带有「先史遗产」的怪兽解放，选择对方场上表侧表示存在的1只怪兽才能发动。选择的怪兽的攻击力直到结束阶段时变成0。

Once per turn: You can Tribute 1 other "Chronomaly" monster, then target 1 face-up monster your opponent controls; its ATK becomes 0 until the End Phase. -/
def chronomalyCabreraTrebuchet : Card :=
  { name := "先史遗产 卡布雷拉投石机", kind := .monster { level := 4, atk := 0, dfn := 1800, race := .rock, attr := .earth, ignition := some { effect := .trig (.setStat { who := (.one { side := some .opp }), val := (.const 0) }), cost := .tribute 1 { series := some "Chronomaly", faceDown := true, others := true }, once := true } }, series := ["Chronomaly"] }

/-- 电子化体操员（Cyber Gymnast）· 地属性 · 战士族 · 4 星 · 攻 800 / 守 1800 · 效果怪兽 · 密码 76763417 · 起动效果

①：1回合1次，丢弃1张手卡，以对方场上1只表侧攻击表示怪兽为对象才能发动。那只对方的表侧攻击表示怪兽破坏。

Once per turn: You can discard 1 card, then target 1 Attack Position monster your opponent controls; destroy that target. -/
def cyberGymnast : Card :=
  { name := "电子化体操员", kind := .monster { level := 4, atk := 800, dfn := 1800, race := .warrior, attr := .earth, ignition := some { effect := .trig (.destroyMonster { side := some .opp, defense := some false }), cost := .discard 1 { sort := .any }, once := true } }, series := ["Cyber", "Cyber Girl"] }

/-- 电控魔术师（Cybernetic Magician）· 光属性 · 魔法师族 · 6 星 · 攻 2400 / 守 1000 · 效果怪兽 · 密码 59023523 · 起动效果

丢弃1张手卡。直到这个回合的结束阶段前，把场上表侧表示存在的1只怪兽的攻击力变为2000。

You can discard 1 card to target 1 face-up monster on the field; that target's ATK becomes 2000 until the End Phase. -/
def cyberneticMagician : Card :=
  { name := "电控魔术师", kind := .monster { level := 6, atk := 2400, dfn := 1000, race := .spellcaster, attr := .light, ignition := some { effect := .trig (.setStat { nonzero := true, own := true, who := (.one {}), val := (.const 2000) }), cost := .discard 1 { sort := .any } } }, series := ["Cybernetic"] }

/-- 深海清道鲎（Deep Sweeper）· 水属性 · 鱼族 · 4 星 · 攻 1600 / 守 1300 · 效果怪兽 · 密码 8649148 · 起动效果

把这张卡解放才能发动。选择场上1张魔法·陷阱卡破坏。

You can Tribute this card, then target 1 Spell/Trap Card on the field; destroy that target. -/
def deepSweeper : Card :=
  { name := "深海清道鲎", kind := .monster { level := 4, atk := 1600, dfn := 1300, race := .fish, attr := .water, ignition := some { effect := .trig .destroySpellTrap, cost := .self } } }

/-- 命运英雄 扣杀人（Destiny HERO - Dunker）· 暗属性 · 战士族 · 4 星 · 攻 1200 / 守 1700 · 效果怪兽 · 密码 93431862 · 起动效果

可以从手卡把1张名字带有「命运英雄」的卡送去墓地，给与对方基本分500分伤害。

You can send 1 "Destiny HERO" card from your hand to the Graveyard; inflict 500 damage to your opponent. -/
def destinyHERODunker : Card :=
  { name := "命运英雄 扣杀人", kind := .monster { level := 4, atk := 1200, dfn := 1700, race := .warrior, attr := .dark, ignition := some { effect := .trig (.damage 500 0), cost := .discard 1 { series := some "Destiny HERO", sort := .any }, send := true } }, series := ["Destiny HERO", "HERO"] }

/-- 缔结契约的龙之战士（Dragonic Warrior）· 炎属性 · 龙族 · 4 星 · 攻 1500 / 守 1000 · 效果怪兽 · 密码 3837261 · 起动效果

这个卡名的效果1回合只能使用1次。
①：丢弃1张手卡才能发动。除「缔结契约的龙之战士」外的1只4星以下的龙族怪兽从手卡·卡组特殊召唤。这个效果特殊召唤的怪兽的效果无效化。

You can discard 1 card; Special Summon 1 Level 4 or lower Dragon monster from your hand or Deck, except "Dragonic Warrior", but negate its effects. You can only use this effect of "Dragonic Warrior" once per turn. -/
def dragonicWarrior : Card :=
  { name := "缔结契约的龙之战士", kind := .monster { level := 4, atk := 1500, dfn := 1000, race := .dragon, attr := .fire, ignition := some { effect := .trig (.summonCard { fromHand := true, fromDeck := true, negate := true } { races := [.dragon], maxLevel := 4, except := ["缔结契约的龙之战士"] } none), cost := .discard 1 { sort := .any }, nameOnce := true } }, series := ["Warrior"] }

/-- 死镰杀手（Dreadscythe Harvester）· 风属性 · 昆虫族 · 8 星 · 攻 2300 / 守 1600 · 效果怪兽 · 密码 66973070 · 起动效果

①：把这张卡以外的自己场上1只昆虫族怪兽解放才能发动。这张卡的攻击力直到回合结束时上升500。

You can Tribute 1 Insect-Type monster to have this card gain 500 ATK until the end of the turn. -/
def dreadscytheHarvester : Card :=
  { name := "死镰杀手", kind := .monster { level := 8, atk := 2300, dfn := 1600, race := .insect, attr := .wind, ignition := some { effect := .trig (.grow { n := 500 }), cost := .tribute 1 { races := [.insect], faceDown := true, others := true } } } }

/-- 入魔鲸人（Evilswarm Ketos）· 暗属性 · 水族 · 4 星 · 攻 1750 / 守 1050 · 效果怪兽 · 密码 40921545 · 起动效果

把这张卡解放发动。选择对方场上存在的1张魔法·陷阱卡破坏。

You can Tribute this card, then target 1 Spell/Trap Card your opponent controls; destroy that target. -/
def evilswarmKetos : Card :=
  { name := "入魔鲸人", kind := .monster { level := 4, atk := 1750, dfn := 1050, race := .aqua, attr := .dark, ignition := some { effect := .trig (.destroyCard { monsters := false, side := some .opp }), cost := .self } }, series := ["lswarm"] }

/-- 入魔鬼灯人（Evilswarm O'lantern）· 暗属性 · 炎族 · 4 星 · 攻 1650 / 守 1250 · 效果怪兽 · 密码 72429240 · 起动效果

把这张卡解放发动。选择对方场上表侧表示存在的1只怪兽破坏。

You can Tribute this card, then target 1 face-up monster your opponent controls; destroy that target. -/
def evilswarmOlantern : Card :=
  { name := "入魔鬼灯人", kind := .monster { level := 4, atk := 1650, dfn := 1250, race := .pyro, attr := .dark, ignition := some { effect := .trig (.destroyMonster { side := some .opp }), cost := .self } }, series := ["lswarm"] }

/-- 流氓佣兵部队（Exiled Force）· 地属性 · 战士族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 74131780 · 起动效果

①：把这张卡解放，以场上1只怪兽为对象才能发动。那只怪兽破坏。

You can Tribute this card, then target 1 monster on the field; destroy that target. -/
def exiledForce : Card :=
  { name := "流氓佣兵部队", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .warrior, attr := .earth, ignition := some { effect := .trig (.destroyMonster { faceDown := true }), cost := .self } }, series := ["Force"] }

/-- 魔机马达·Ω（Fiendish Engine Ω）· 暗属性 · 机械族 · 8 星 · 攻 2800 / 守 2000 · 效果怪兽 · 密码 82556058 · 起动效果 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：1回合1次，自己主要阶段才能发动。这张卡的攻击力直到回合结束时上升1000。
②：这张卡的①的效果发动的场合，结束阶段发动。这张卡破坏。
③：自己结束阶段发动。在自己场上把1只「马达衍生物」（机械族·地·1星·攻/守200）攻击表示特殊召唤。

During your End Phase: Special Summon 1 "Engine Token" (Machine-Type/EARTH/Level 1/ATK 200/DEF 200) in Attack Position. Once per turn: You can have this card gain 1000 ATK until the End Phase. During the End Phase, if this effect of this card was used: Destroy this card. -/
def fiendishEngine : Card :=
  { name := "魔机马达·Ω", kind := .monster { level := 8, atk := 2800, dfn := 2000, race := .machine, attr := .dark, ignition := some { effect := .trig (.grow { n := 1000 }), once := true } }, series := ["Motor"] }

/-- 炎狱弓手（Flamvell Archer）· 炎属性 · 炎族 · 3 星 · 攻 1000 / 守 200 · 调整 · 效果怪兽 · 密码 54326448 · 起动效果

把自己场上表侧表示存在的1只炎族怪兽解放发动。场上存在的名字带有「炎狱」的怪兽的攻击力直到结束阶段时上升800。这个效果1回合只能使用1次。

Once per turn, you can Tribute 1 face-up Pyro-Type monster you control to have all "Flamvell" monsters on the field gain 800 ATK until the End Phase. -/
def flamvellArcher : Card :=
  { name := "炎狱弓手", kind := .monster { level := 3, atk := 1000, dfn := 200, race := .pyro, attr := .fire, tuner := true, ignition := some { effect := .trig (.raise { f := { series := some "Flamvell" }, n := 800, need := true }), cost := .tribute 1 { races := [.pyro] }, once := true } }, series := ["Flamvell"] }

/-- 机动城的齿轮巨人（Gear Golem the Moving Fortress）· 地属性 · 机械族 · 4 星 · 攻 800 / 守 2200 · 效果怪兽 · 密码 30190809 · 起动效果

这个效果在主要阶段一才能发动。支付800基本分。本回合这张卡可以对对方进行直接攻击。

Once per turn, during your Main Phase 1: You can pay 800 LP; this card can attack your opponent directly this turn. -/
def gearGolemTheMovingFortress : Card :=
  { name := "机动城的齿轮巨人", kind := .monster { level := 4, atk := 800, dfn := 2200, race := .machine, attr := .earth, ignition := some { effect := .trig .direct, cost := .payLP 800, once := true } } }

/-- 盟军·次世代冷冻兵（Genex Ally Solid）· 暗属性 · 机械族 · 2 星 · 攻 500 / 守 1200 · 效果怪兽 · 密码 83500096 · 起动效果

①：1回合1次，把自己场上1只表侧表示的水属性「次世代」怪兽送去墓地才能发动。自己抽2张。

Once per turn, you can send 1 face-up WATER "Genex" monster you control to the Graveyard to draw 2 cards. -/
def genexAllySolid : Card :=
  { name := "盟军·次世代冷冻兵", kind := .monster { level := 2, atk := 500, dfn := 1200, race := .machine, attr := .dark, ignition := some { effect := .trig (.draw 2), cost := .tribute 1 { attrs := [.water], series := some "Genex" } true, once := true } }, series := ["Genex"] }

/-- 次世代博士（Genex Doctor）· 暗属性 · 魔法师族 · 3 星 · 攻 1500 / 守 1000 · 效果怪兽 · 密码 89211486 · 起动效果

①：把自己场上1只表侧表示的「次世代控制员」解放，以场上1张卡为对象才能发动。那张卡破坏。

You can Tribute 1 face-up "Genex Controller" to select and destroy 1 card on the field. -/
def genexDoctor : Card :=
  { name := "次世代博士", kind := .monster { level := 3, atk := 1500, dfn := 1000, race := .spellcaster, attr := .dark, ignition := some { effect := .trig (.destroyCard {}), cost := .tribute 1 { names := ["次世代控制员"] } } }, series := ["Genex"] }

/-- 光鳞飞鱼（Golden Flying Fish）· 光属性 · 鱼族 · 4 星 · 攻 1700 / 守 1000 · 效果怪兽 · 密码 76203291 · 起动效果

把自己场上存在的这张卡以外的1只鱼族怪兽解放发动。场上1张卡破坏。

You can Tribute 1 other Fish-Type monster, then target 1 card on the field; destroy that target. -/
def goldenFlyingFish : Card :=
  { name := "光鳞飞鱼", kind := .monster { level := 4, atk := 1700, dfn := 1000, race := .fish, attr := .light, ignition := some { effect := .trig (.destroyCard {}), cost := .tribute 1 { races := [.fish], faceDown := true, others := true } } } }

/-- 守墓的重炮手（Gravekeeper's Cannonholder）· 暗属性 · 魔法师族 · 4 星 · 攻 1400 / 守 1200 · 效果怪兽 · 密码 99877698 · 起动效果

每祭掉自己场上1只名称中含有「守墓」的怪兽，给与对方基本分700分的伤害。使用这个效果的场合不能使用「守墓的重炮手」作为祭品。

You can Tribute 1 "Gravekeeper's" monster, except "Gravekeeper's Cannonholder"; inflict 700 damage to your opponent. -/
def gravekeepersCannonholder : Card :=
  { name := "守墓的重炮手", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .spellcaster, attr := .dark, ignition := some { effect := .trig (.damage 700 0), cost := .tribute 1 { series := some "Gravekeeper's", faceDown := true, notNames := ["守墓的重炮手"] } } }, series := ["Gravekeeper's"] }

/-- 守墓的末裔（Gravekeeper's Descendant）· 暗属性 · 魔法师族 · 4 星 · 攻 1500 / 守 1200 · 效果怪兽 · 密码 30213599 · 起动效果

把这张卡以外的自己场上表侧表示存在的1只名字带有「守墓」的怪兽解放才能发动。选择对方场上1张卡破坏。

You can Tribute 1 other face-up "Gravekeeper's" monster, then target 1 card your opponent controls; destroy that target. -/
def gravekeepersDescendant : Card :=
  { name := "守墓的末裔", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .spellcaster, attr := .dark, ignition := some { effect := .trig (.destroyCard { side := some .opp }), cost := .tribute 1 { series := some "Gravekeeper's", others := true } } }, series := ["Gravekeeper's"] }

/-- 灰翼龙（Gray Wing）· 风属性 · 龙族 · 3 星 · 攻 1300 / 守 700 · 效果怪兽 · 密码 29618570 · 起动效果

在主要阶段一丢弃1张手卡。这张卡在那个回合的战斗阶段中可以2次攻击。

Discard 1 card from your hand during your Main Phase 1. This monster can attack twice during the Battle Phase of this turn. -/
def grayWing : Card :=
  { name := "灰翼龙", kind := .monster { level := 3, atk := 1300, dfn := 700, race := .dragon, attr := .wind, ignition := some { effect := .trig .twice, cost := .discard 1 { sort := .any } } } }

/-- 链·射击手（Iron Chain Blaster）· 地属性 · 战士族 · 2 星 · 攻 1100 / 守 0 · 效果怪兽 · 密码 26157485 · 起动效果

把自己场上存在的1只名字带有「链」的怪兽送去墓地发动。给与对方基本分800分伤害。这个效果1回合只能使用1次。

Once per turn, you can send 1 "Iron Chain" monster you control to the Graveyard to inflict 800 damage to your opponent. -/
def ironChainBlaster : Card :=
  { name := "链·射击手", kind := .monster { level := 2, atk := 1100, dfn := 0, race := .warrior, attr := .earth, ignition := some { effect := .trig (.damage 800 0), cost := .tribute 1 { series := some "Iron Chain" } true, once := true } }, series := ["Iron Chain"] }

/-- 正义的同伴 海马侠（Kaibaman）· 光属性 · 战士族 · 3 星 · 攻 200 / 守 700 · 效果怪兽 · 密码 34627841 · 起动效果

把这张卡解放才能发动。从手卡把1只「青眼白龙」特殊召唤。

You can Tribute this card; Special Summon 1 "Blue-Eyes White Dragon" from your hand. -/
def kaibaman : Card :=
  { name := "正义的同伴 海马侠", kind := .monster { level := 3, atk := 200, dfn := 700, race := .warrior, attr := .light, ignition := some { effect := .trig (.summonCard .hand { name := some "青眼白龙" } none), cost := .self } } }

/-- 空手道家（Karate Man）· 地属性 · 战士族 · 3 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 23289281 · 起动效果

1回合1次，自己的主要阶段时才能发动。这张卡的攻击力直到结束阶段时变成原本攻击力2倍的数值。这个效果使用的场合，这张卡在结束阶段时破坏。

You can double the original ATK of this card once per turn. If you used this effect, destroy this card during the End Phase. -/
def karateMan : Card :=
  { name := "空手道家", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .warrior, attr := .earth, ignition := some { effect := .trig (.setStat { who := .me, val := (.orig 2), own := true }), once := true } } }

/-- 孤火花（Lonefire Blossom）· 炎属性 · 植物族 · 3 星 · 攻 500 / 守 1400 · 效果怪兽 · 密码 48686504 · 起动效果

①：1回合1次，把自己场上1只表侧表示的植物族怪兽解放才能发动。从卡组把1只植物族怪兽特殊召唤。

Once per turn: You can Tribute 1 face-up Plant monster; Special Summon 1 Plant monster from your Deck. -/
def lonefireBlossom : Card :=
  { name := "孤火花", kind := .monster { level := 3, atk := 500, dfn := 1400, race := .plant, attr := .fire, ignition := some { effect := .trig (.summonCard .deck { races := [.plant] } none), cost := .tribute 1 { races := [.plant] }, once := true } } }

/-- 投人的巨魔（Man-Thro' Tro'）· 地属性 · 兽战士族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 43714890 · 起动效果

每祭掉自己场上1只通常怪兽（衍生物除外），给与对方基本分800分的伤害。

By Tributing 1 Normal Monster (except a Token) on your side of the field, inflict 800 points of damage to your opponent's Life Points. -/
def manThroTro : Card :=
  { name := "投人的巨魔", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .beastWarrior, attr := .earth, ignition := some { effect := .trig (.damage 800 0), cost := .tribute 1 { type := some .normal, noToken := true, faceDown := true } } } }

/-- 石像迎击炮（Moai Interceptor Cannons）· 地属性 · 岩石族 · 4 星 · 攻 1100 / 守 2000 · 效果怪兽 · 密码 45159319 · 起动效果

这张卡1个回合1次可以变成里侧守备表示。

Once per turn, you can flip this card into face-down Defense Position. -/
def moaiInterceptorCannons : Card :=
  { name := "石像迎击炮", kind := .monster { level := 4, atk := 1100, dfn := 2000, race := .rock, attr := .earth, ignition := some { effect := .trig .turnSet, once := true } } }

/-- 幻奏的音姬 天才之莫扎特（Mozarta the Melodious Maestra）· 光属性 · 天使族 · 8 星 · 攻 2600 / 守 2000 · 效果怪兽 · 密码 3395226 · 起动效果

这张卡的效果发动的回合，自己不能把光属性以外的怪兽特殊召唤。
①：1回合1次，自己主要阶段才能发动。从手卡把1只天使族·光属性怪兽特殊召唤。

Once per turn: You can Special Summon 1 LIGHT Fairy-Type monster from your hand. You cannot Special Summon other monsters the turn you activate this effect, except for LIGHT monsters. -/
def mozartaTheMelodiousMaestra : Card :=
  { name := "幻奏的音姬 天才之莫扎特", kind := .monster { level := 8, atk := 2600, dfn := 2000, race := .fairy, attr := .light, ignition := some { effect := .trig (.summonCard .hand { attrs := [.light], races := [.fairy] } none), once := true, oath := { noSpecial := true, spExcept := some { attrs := [.light] } } } }, series := ["Melodious", "Melodious Maestra"] }

/-- 新空间侠·天空蜂鸟（Neo-Spacian Air Hummingbird）· 风属性 · 鸟兽族 · 3 星 · 攻 800 / 守 600 · 效果怪兽 · 密码 54959865 · 起动效果

①：1回合1次，自己主要阶段才能发动。自己回复对方手卡数量×500基本分。

Once per turn: You can gain 500 LP for each card in your opponent's hand. -/
def neoSpacianAirHummingbird : Card :=
  { name := "新空间侠·天空蜂鸟", kind := .monster { level := 3, atk := 800, dfn := 600, race := .wingedBeast, attr := .wind, ignition := some { effect := .trig (.tally 500 { oppHand := true } true), once := true } }, series := ["Neo-Spacian"] }

/-- 凤凰花种（Phoenixian Seed）· 炎属性 · 植物族 · 2 星 · 攻 800 / 守 0 · 效果怪兽 · 密码 96553688 · 起动效果

把自己场上表侧表示存在的这张卡送去墓地发动。从自己手卡把1只「凤凰石蒜花」特殊召唤。

You can send this face-up card to the Graveyard to Special Summon 1 "Phoenixian Cluster Amaryllis" from your hand. -/
def phoenixianSeed : Card :=
  { name := "凤凰花种", kind := .monster { level := 2, atk := 800, dfn := 0, race := .plant, attr := .fire, ignition := some { effect := .trig (.summonCard .hand { name := some "凤凰石蒜花" } none), cost := .self true } } }

/-- 光子充能人（Photon Chargeman）· 光属性 · 战士族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 2618045 · 起动效果

1回合1次，自己的主要阶段时才能发动。这张卡的攻击力直到下次的自己的准备阶段时变成原本攻击力的2倍。这个效果发动的回合，这张卡不能攻击。

Once per turn: You can make this card's ATK become double its original ATK, until your next Standby Phase. This card cannot attack the turn you activate this effect. -/
def photonChargeman : Card :=
  { name := "光子充能人", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .warrior, attr := .light, ignition := some { effect := .trig (.setStat { who := .me, val := (.orig 2), own := true }), once := true, noAttack := true } }, series := ["Photon"] }

/-- 光子蜥蜴（Photon Lizard）· 光属性 · 龙族 · 3 星 · 攻 900 / 守 1200 · 效果怪兽 · 密码 38973775 · 起动效果

把这张卡解放才能发动。从卡组把1只4星以下的名字带有「光子」的怪兽加入手卡。「光子蜥蜴」的效果1回合只能使用1次。

You can Tribute this card; add 1 Level 4 or lower "Photon" monster from your Deck to your hand. You can only use this effect of "Photon Lizard" once per turn. -/
def photonLizard : Card :=
  { name := "光子蜥蜴", kind := .monster { level := 3, atk := 900, dfn := 1200, race := .dragon, attr := .light, ignition := some { effect := .trig (.search { series := some "Photon", maxLevel := 4 } false), cost := .self, nameOnce := true } }, series := ["Photon"] }

/-- 疫病狼（Plague Wolf）· 暗属性 · 不死族 · 3 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 55696885 · 起动效果 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：1回合1次，自己主要阶段才能发动。这张卡的攻击力直到回合结束时变成原本攻击力的2倍。
②：这张卡的①的效果发动的场合，结束阶段发动。这张卡破坏。

Once per turn: You can make this card's ATK become double its original ATK until the end of this turn. Once per turn, during the End Phase, if this effect was activated: Destroy this card. -/
def plagueWolf : Card :=
  { name := "疫病狼", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .zombie, attr := .dark, ignition := some { effect := .trig (.setStat { who := .me, val := (.orig 2), own := true }), once := true } } }

/-- 惑星探查车（Planet Pathfinder）· 地属性 · 机械族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 97526666 · 起动效果

①：把这张卡解放才能发动。从卡组把1张场地魔法卡加入手卡。

You can Tribute this card; add 1 Field Spell from your Deck to your hand. -/
def planetPathfinder : Card :=
  { name := "惑星探查车", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .machine, attr := .earth, ignition := some { effect := .trig (.search { sort := .spell (some .field) } false), cost := .self } } }

/-- 凭依的血魂（Possessed Dark Soul）· 暗属性 · 恶魔族 · 3 星 · 攻 1200 / 守 800 · 效果怪兽 · 密码 52860176 · 起动效果

这张卡做祭品。得到对方场上的全部3星以下的怪兽的控制权。

You can Tribute this face-up card; take control of all face-up Level 3 or lower monsters your opponent currently controls. -/
def possessedDarkSoul : Card :=
  { name := "凭依的血魂", kind := .monster { level := 3, atk := 1200, dfn := 800, race := .fiend, attr := .dark, ignition := some { effect := .trig (.controlAll { maxLevel := 3, minLevel := 1 }), cost := .self } }, series := ["Possessed"] }

/-- 力量注射师（Power Injector）· 地属性 · 念动力族 · 4 星 · 攻 1300 / 守 1400 · 效果怪兽 · 密码 89547299 · 起动效果

支付600基本分发动。那个回合中场上表侧表示存在的全部念动力族怪兽的攻击力上升500。这个效果1回合只能使用1次。

Once per turn you can pay 600 Life Points to have all face-up Psychic-Type monsters gain 500 ATK during this turn. -/
def powerInjector : Card :=
  { name := "力量注射师", kind := .monster { level := 4, atk := 1300, dfn := 1400, race := .psychic, attr := .earth, ignition := some { effect := .trig (.raise { opp := true, f := { races := [.psychic] }, n := 500, need := true }), cost := .payLP 600, once := true } } }

/-- 念力跳跃者（Psychic Jumper）· 地属性 · 念动力族 · 2 星 · 攻 100 / 守 1500 · 调整 · 效果怪兽 · 密码 52430902 · 起动效果

支付1000基本分并选择对方场上表侧表示存在的1只怪兽，那只怪兽和「念力跳跃者」以外的自己场上表侧表示存在的1只念动力族怪兽的控制权交换。选择的怪兽在这个回合不能作表示形式的改变。这个效果1回合只能使用1次。

Once per turn: You can pay 1000 LP, then target 1 face-up monster your opponent controls and 1 Psychic-Type monster you control, except "Psychic Jumper"; switch control of both those targets, and if you do, their battle positions cannot be changed this turn. -/
def psychicJumper : Card :=
  { name := "念力跳跃者", kind := .monster { level := 2, atk := 100, dfn := 1500, race := .psychic, attr := .earth, tuner := true, ignition := some { effect := .trig (.swap { races := [.psychic], notNames := ["念力跳跃者"] } {} true true), cost := .payLP 1000, once := true } } }

/-- 薰风的疾风 莉兹（Reeze, Whirlwind of Gusto）· 风属性 · 念动力族 · 5 星 · 攻 1900 / 守 1400 · 效果怪兽 · 密码 36331074 · 起动效果

让1张手卡回到卡组最下面，选择对方场上存在的1只怪兽和自己场上表侧表示存在的1只名字带有「薰风」的怪兽发动。选择的怪兽的控制权交换。这个效果1回合只能使用1次。

Once per turn: You can return 1 card from your hand to the bottom of the Deck to target 1 monster your opponent controls and 1 face-up "Gusto" monster you control; switch control of both monsters. -/
def reezeWhirlwindOfGusto : Card :=
  { name := "薰风的疾风 莉兹", kind := .monster { level := 5, atk := 1900, dfn := 1400, race := .psychic, attr := .wind, ignition := some { effect := .trig (.swap { series := some "Gusto" } { faceDown := true }), cost := .bottom 1 { sort := .any }, once := true } }, series := ["Gusto"] }

/-- 爬虫妖女·美杜莎（Reptilianne Medusa）· 暗属性 · 爬虫类族 · 6 星 · 攻 2200 / 守 800 · 效果怪兽 · 密码 89810518 · 起动效果

把1张手卡送去墓地，选择对方场上表侧表示存在的1只怪兽发动。选择怪兽攻击力变成0，变成不能把表示形式改变。

Send 1 card from your hand to the Graveyard and select 1 face-up monster your opponent controls. The ATK of the selected monster becomes 0, and it cannot change its battle position. -/
def reptilianneMedusa : Card :=
  { name := "爬虫妖女·美杜莎", kind := .monster { level := 6, atk := 2200, dfn := 800, race := .reptile, attr := .dark, ignition := some { effect := .trig (.setStat { who := (.one { side := some .opp }), val := (.const 0), noTurn := true }), cost := .discard 1 { sort := .any }, send := true } }, series := ["Reptilianne"] }

/-- 侍刀男爵（Samurai Sword Baron）· 地属性 · 战士族 · 4 星 · 攻 1600 / 守 1200 · 效果怪兽 · 密码 14344682 · 起动效果

1回合1次，选择对方场上守备表示存在的1只怪兽才能发动。选择的怪兽变成表侧攻击表示。

Once per turn, you can select 1 Defense Position monster your opponent controls. Change it to face-up Attack Position. -/
def samuraiSwordBaron : Card :=
  { name := "侍刀男爵", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .warrior, attr := .earth, ignition := some { effect := .trig (.repos false true { dfn := true, down := some true }), once := true } } }

/-- 电力军曹（Sergeant Electro）· 炎属性 · 机械族 · 4 星 · 攻 1600 / 守 1300 · 效果怪兽 · 密码 43359262 · 起动效果

①：1回合1次，以对方的魔法与陷阱区域盖放的1张卡为对象才能发动。这张卡得到以下效果。
●只要这张卡在怪兽区域存在，作为对象的盖放的卡不能发动。

Once per turn: You can target 1 Set card in your opponent's Spell & Trap Zone; while this card is face-up on the field, its target(s) cannot be activated. -/
def sergeantElectro : Card :=
  { name := "电力军曹", kind := .monster { level := 4, atk := 1600, dfn := 1300, race := .machine, attr := .fire, ignition := some { effect := .trig (.jam [{ monsters := false, side := some .opp, faceUp := false, noField := true }] true), once := true } } }

/-- 圣音女祭司（Shadowpriestess of Ohm）· 暗属性 · 魔法师族 · 4 星 · 攻 1700 / 守 1600 · 效果怪兽 · 密码 27869883 · 起动效果

可以把自己场上表侧表示存在的1只暗属性怪兽作为祭品，给与对方基本分800分伤害。

You can Tribute 1 face-up DARK monster you control to inflict 800 damage to your opponent. -/
def shadowpriestessOfOhm : Card :=
  { name := "圣音女祭司", kind := .monster { level := 4, atk := 1700, dfn := 1600, race := .spellcaster, attr := .dark, ignition := some { effect := .trig (.damage 800 0), cost := .tribute 1 { attrs := [.dark] } } } }

/-- 疾行机人 弹珠机卡丁车（Speedroid Pachingo-Kart）· 风属性 · 机械族 · 4 星 · 攻 1800 / 守 1000 · 效果怪兽 · 密码 85034450 · 起动效果

①：1回合1次，从手卡丢弃1只机械族怪兽，以场上1只怪兽为对象才能发动。那只怪兽破坏。

Once per turn: You can discard 1 Machine-Type monster, then target 1 monster on the field; destroy it. -/
def speedroidPachingoKart : Card :=
  { name := "疾行机人 弹珠机卡丁车", kind := .monster { level := 4, atk := 1800, dfn := 1000, race := .machine, attr := .wind, ignition := some { effect := .trig (.destroyMonster { faceDown := true }), cost := .discard 1 { races := [.machine] }, once := true } }, series := ["roid", "Speedroid"] }

/-- 冰结界的军师（Strategist of the Ice Barrier）· 水属性 · 魔法师族 · 4 星 · 攻 1600 / 守 1600 · 效果怪兽 · 密码 50032342 · 起动效果

①：1回合1次，从手卡把1只「冰结界」怪兽送去墓地才能发动。自己抽1张。

Once per turn: You can send 1 "Ice Barrier" monster from your hand to the GY; draw 1 card. -/
def strategistOfTheIceBarrier : Card :=
  { name := "冰结界的军师", kind := .monster { level := 4, atk := 1600, dfn := 1600, race := .spellcaster, attr := .water, ignition := some { effect := .trig (.draw 1), cost := .discard 1 { series := some "Ice Barrier" }, once := true, send := true } }, series := ["Ice Barrier"] }

/-- 超传导恐兽（Super Conductor Tyranno）· 光属性 · 恐龙族 · 8 星 · 攻 3300 / 守 1400 · 效果怪兽 · 密码 85520851 · 起动效果

①：1回合1次，把自己场上1只怪兽解放才能发动。给与对方1000伤害。这个效果发动的回合，这张卡不能攻击宣言。

Once per turn: You can Tribute 1 monster; inflict 1000 damage to your opponent. This card cannot declare an attack the turn this effect is activated. -/
def superConductorTyranno : Card :=
  { name := "超传导恐兽", kind := .monster { level := 8, atk := 3300, dfn := 1400, race := .dinosaur, attr := .light, ignition := some { effect := .trig (.damage 1000 0), cost := .tribute 1 { faceDown := true }, once := true, noAttack := true } } }

/-- 创世者的化身（The Creator Incarnate）· 光属性 · 战士族 · 4 星 · 攻 1600 / 守 1500 · 效果怪兽 · 密码 97093037 · 起动效果

可以把这张卡作祭品，从手卡特殊召唤1只「创世神」。

You can Tribute this card; Special Summon 1 "The Creator" from your hand. -/
def theCreatorIncarnate : Card :=
  { name := "创世者的化身", kind := .monster { level := 4, atk := 1600, dfn := 1500, race := .warrior, attr := .light, ignition := some { effect := .trig (.summonCard .hand { name := some "创世神" } none), cost := .self } } }

/-- 三眼死灵（Three-Eyed Ghost）· 暗属性 · 恶魔族 · 3 星 · 攻 900 / 守 800 · 效果怪兽 · 密码 31464658 · 起动效果

这个卡名的效果1回合只能使用1次。
①：把场上的这张卡送去墓地才能发动。从卡组把1只暗属性·10星怪兽加入手卡。

You can send this card from the field to the GY; add 1 Level 10 DARK monster from your Deck to your hand. You can only use this effect of "Three-Eyed Ghost" once per turn. -/
def threeEyedGhost : Card :=
  { name := "三眼死灵", kind := .monster { level := 3, atk := 900, dfn := 800, race := .fiend, attr := .dark, ignition := some { effect := .trig (.search { attrs := [.dark], minLevel := 10, maxLevel := 10 } false), cost := .self true, nameOnce := true } } }

/-- 哈·迪斯的使魔（Winged Minion）· 暗属性 · 恶魔族 · 2 星 · 攻 700 / 守 700 · 效果怪兽 · 密码 89258225 · 起动效果

这张卡做祭品。选择场上表侧表示存在的1只恶魔族怪兽。只要那只怪兽表侧表示在场上存在，攻击力·守备力上升700。

Tribute this card, then target 1 Fiend monster on the field; it gains 700 ATK/DEF while face-up in the Monster Zone. -/
def wingedMinion : Card :=
  { name := "哈·迪斯的使魔", kind := .monster { level := 2, atk := 700, dfn := 700, race := .fiend, attr := .dark, ignition := some { effect := .trig (.pump { f := { races := [.fiend] }, n := 700, dfn := true }), cost := .self } } }

/-- 死之四星瓢虫（4-Starred Ladybug of Doom）· 风属性 · 昆虫族 · 3 星 · 攻 800 / 守 1200 · 效果怪兽 · 密码 83994646 · 诱发效果（反转）

反转：对方场上表侧表示存在的4星怪兽全部破坏。

FLIP: Destroy all Level 4 monsters your opponent controls. -/
def c4StarredLadybugOfDoom : Card :=
  { name := "死之四星瓢虫", kind := .monster { level := 3, atk := 800, dfn := 1200, race := .insect, attr := .wind, trigger := some { when := .flip, effect := .destroyMonsters false true { minLevel := 4, maxLevel := 4 } } } }

/-- 热辣辣弓手（Achacha Archer）· 炎属性 · 战士族 · 3 星 · 攻 1200 / 守 600 · 效果怪兽 · 密码 98865920 · 诱发效果（通常召唤、反转召唤成功时）

这张卡召唤·反转召唤成功时，给与对方基本分500分伤害。

When this card is Normal or Flip Summoned: Inflict 500 damage to your opponent. -/
def achachaArcher : Card :=
  { name := "热辣辣弓手", kind := .monster { level := 3, atk := 1200, dfn := 600, race := .warrior, attr := .fire, trigger := some { when := (.summoned true), effect := .damage 500 0 } } }

/-- 外星菊石（Alien Ammonite）· 光属性 · 爬虫类族 · 1 星 · 攻 500 / 守 200 · 调整 · 效果怪兽 · 密码 652362 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时，以自己墓地1只4星以下的「外星」怪兽为对象才能发动。那只怪兽特殊召唤。这个效果特殊召唤的怪兽在结束阶段破坏。

When this card is Normal Summoned: You can target 1 Level 4 or lower "Alien" monster in your GY; Special Summon it, but destroy it during the End Phase. -/
def alienAmmonite : Card :=
  { name := "外星菊石", kind := .monster { level := 1, atk := 500, dfn := 200, race := .reptile, attr := .light, tuner := true, trigger := some { when := (.summoned false), effect := .reborn { series := some "Alien", maxLevel := 4 } false, optional := true, canMiss := true } }, series := ["Alien"] }

/-- 正义盟军 核灭虫（Ally of Justice Core Destroyer）· 暗属性 · 机械族 · 3 星 · 攻 1200 / 守 200 · 效果怪兽 · 密码 36629203 · 诱发效果（战斗的伤害步骤开始时，和表侧表示的 `{ attrs := [.light] }` 怪兽战斗）

这张卡和光属性怪兽进行战斗的场合，不进行伤害计算把那只怪兽破坏。

At the start of the Damage Step, if this card battles a LIGHT monster: Destroy that monster. -/
def allyOfJusticeCoreDestroyer : Card :=
  { name := "正义盟军 核灭虫", kind := .monster { level := 3, atk := 1200, dfn := 200, race := .machine, attr := .dark, trigger := some { when := (.clash .start none), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := (.foe [.attack, .defense] { attrs := [.light] }) } }, series := ["Ally of Justice"] }

/-- 正义盟军 擒敌乌贼（Ally of Justice Enemy Catcher）· 暗属性 · 机械族 · 6 星 · 攻 1800 / 守 1800 · 效果怪兽 · 密码 45033006 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，直到这个回合的结束阶段时可以得到对方场上里侧守备表示存在的1只怪兽的控制权。

When this card is Normal Summoned: You can target 1 face-down Defense Position monster your opponent controls; take control of that target until the End Phase. -/
def allyOfJusticeEnemyCatcher : Card :=
  { name := "正义盟军 擒敌乌贼", kind := .monster { level := 6, atk := 1800, dfn := 1800, race := .machine, attr := .dark, trigger := some { when := (.summoned false), effect := .control { faceDown := true } { only := .faceDown }, optional := true, canMiss := true } }, series := ["Ally of Justice"] }

/-- 正义盟军 未知轰击象（Ally of Justice Unknown Crusher）· 暗属性 · 机械族 · 3 星 · 攻 1200 / 守 800 · 效果怪兽 · 密码 22371016 · 诱发效果（战斗的伤害计算后，和表侧表示的 `{ attrs := [.light] }` 怪兽战斗）

这张卡和光属性怪兽进行战斗时，把那只怪兽从游戏中除外。

When this card battles a LIGHT monster, remove that monster from play after damage calculation. -/
def allyOfJusticeUnknownCrusher : Card :=
  { name := "正义盟军 未知轰击象", kind := .monster { level := 3, atk := 1200, dfn := 800, race := .machine, attr := .dark, trigger := some { when := (.clash .after none), effect := .banishFoe false, cond := (.foe [.attack, .defense] { attrs := [.light] }) } }, series := ["Ally of Justice"] }

/-- 亚马逊贤者（Amazoness Sage）· 地属性 · 战士族 · 4 星 · 攻 1400 / 守 700 · 效果怪兽 · 密码 53162898 · 诱发效果（攻击的伤害步骤结束时，这张卡还在场上）

①：这张卡攻击的伤害步骤结束时，若这张卡在怪兽区域存在，以对方场上1张魔法·陷阱卡为对象发动。那张对方的卡破坏。

At the end of the Damage Step, if this card attacked and is still on the field: Target 1 Spell/Trap your opponent controls; destroy that target. -/
def amazonessSage : Card :=
  { name := "亚马逊贤者", kind := .monster { level := 4, atk := 1400, dfn := 700, race := .warrior, attr := .earth, trigger := some { when := (.clash .stop (some true)), effect := .destroyCard { monsters := false, side := some .opp }, cond := .standing } }, series := ["Amazoness"] }

/-- 战士猿（Ape Fighter）· 暗属性 · 兽族 · 4 星 · 攻 1900 / 守 1200 · 效果怪兽 · 密码 41098335 · 诱发效果（战斗破坏对方怪兽时）

这张卡战斗破坏对方怪兽的场合，这张卡的攻击力上升300。这张卡在自己回合没有进行攻击的场合，这个效果上升的数值在那个回合的结束阶段时回到0。

If this card destroys an opponent's monster by battle: This card gains 300 ATK. If this card does not attack during your turn, the ATK gained from this effect returns to 0 during the End Phase of that turn. -/
def apeFighter : Card :=
  { name := "战士猿", kind := .monster { level := 4, atk := 1900, dfn := 1200, race := .beast, attr := .dark, trigger := some { when := (.destroysByBattle false), effect := .grow { n := 300 } } }, series := ["Ape"] }

/-- 奥火法师（Arcane Apprentice）· 炎属性 · 魔法师族 · 2 星 · 攻 1000 / 守 400 · 调整 · 效果怪兽 · 密码 40048324 · 诱发效果（作为同调素材送去墓地时）

这张卡被同调怪兽的同调召唤使用送去墓地的场合，可以从自己卡组把1张「爆裂模式」加入手卡。

If this card is sent to the GY as Synchro Material: You can add 1 "Assault Mode Activate" from your Deck to your hand. -/
def arcaneApprentice : Card :=
  { name := "奥火法师", kind := .monster { level := 2, atk := 1000, dfn := 400, race := .spellcaster, attr := .fire, tuner := true, trigger := some { when := (.material .synchro {}), effect := .search { name := some "爆裂模式", sort := .trap none } false, optional := true } } }

/-- 终末之骑士（Armageddon Knight）· 暗属性 · 战士族 · 4 星 · 攻 1400 / 守 1200 · 效果怪兽 · 密码 28985331 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

①：这张卡召唤·反转召唤·特殊召唤成功时才能发动。从卡组把1只暗属性怪兽送去墓地。

When this card is Summoned: You can send 1 DARK monster from your Deck to the GY. -/
def armageddonKnight : Card :=
  { name := "终末之骑士", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .warrior, attr := .dark, trigger := some { when := (.spSummoned true true), effect := .dump { attrs := [.dark] }, optional := true, canMiss := true } }, series := ["Attribute Knight"] }

/-- 铠龙-武装龙-（Armed Dragon, the Armored Dragon）· 风属性 · 龙族 · 4 星 · 攻 1900 / 守 1400 · 效果怪兽 · 密码 75220074 · 诱发效果（战斗破坏对方怪兽时）

①：这张卡战斗破坏对方怪兽时才能发动。从手卡·卡组把「铠龙-武装龙-」以外的1只5星以下的龙族·风属性怪兽特殊召唤。这个效果特殊召唤的怪兽在这个回合不能直接攻击。

When this card destroys an opponent's monster by battle: You can Special Summon 1 Level 5 or lower WIND Dragon monster from your hand or Deck, except "Armed Dragon, the Armored Dragon", but it cannot attack directly this turn. -/
def armedDragonTheArmoredDragon : Card :=
  { name := "铠龙-武装龙-", kind := .monster { level := 4, atk := 1900, dfn := 1400, race := .dragon, attr := .wind, trigger := some { when := (.destroysByBattle false), effect := .summonCard { fromHand := true, fromDeck := true, limit := .noDirect } { attrs := [.wind], races := [.dragon], maxLevel := 5, except := ["铠龙-武装龙-"] } none, optional := true, canMiss := true } }, series := ["Armed Dragon"] }

/-- 战甲机人 铠电合（Armoroid）· 地属性 · 机械族 · 8 星 · 攻 2700 / 守 2000 · 效果怪兽 · 密码 73333463 · 诱发效果（把 `{ series := some "roid" }` 怪兽解放作上级召唤成功时）

①：把「机人」怪兽解放让这张卡上级召唤成功的场合发动。场上的魔法·陷阱卡全部除外。

If this card is Tribute Summoned by Tributing at least 1 "roid" monster: Banish all Spells and Traps on the field. -/
def armoroid : Card :=
  { name := "战甲机人 铠电合", kind := .monster { level := 8, atk := 2700, dfn := 2000, race := .machine, attr := .earth, trigger := some { when := (.raised { series := some "roid" }), effect := .sweep { ban := true } } }, series := ["roid"] }

/-- 魔装战士 火鸟（Arnis, the Empowered Warrior）· 炎属性 · 战士族 · 4 星 · 攻 1700 / 守 1200 · 效果怪兽 · 密码 29687169 · 诱发效果（被对方攻击的怪兽战斗破坏送去墓地时）

①：这张卡被对方怪兽的攻击破坏送去墓地时才能发动。从卡组把1只攻击力1500以下的魔法师族怪兽攻击表示特殊召唤。

When this card you control is destroyed by battle with an opponent's attacking monster and sent to your Graveyard: You can Special Summon 1 Spellcaster-Type monster with 1500 or less ATK from your Deck in Attack Position. -/
def arnisTheEmpoweredWarrior : Card :=
  { name := "魔装战士 火鸟", kind := .monster { level := 4, atk := 1700, dfn := 1200, race := .warrior, attr := .fire, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { races := [.spellcaster], maxAtk := some 1500 } (some .attack), optional := true, canMiss := true, cond := .attacked } }, series := ["Empower", "Empowered Warrior"] }

/-- 武器召唤师（Arsenal Summoner）· 风属性 · 魔法师族 · 4 星 · 攻 1600 / 守 1600 · 效果怪兽 · 密码 85489096 · 诱发效果（反转）

①：这张卡反转的场合发动。从卡组把1张「守护者」卡加入手卡。

FLIP: Add 1 "Guardian" card from your Deck to your hand, except "Celtic Guardian", "Winged Dragon, Guardian of the Fortress #1", "Winged Dragon, Guardian of the Fortress #2", "Guardian of the Labyrinth", or "The Reliable Guardian". -/
def arsenalSummoner : Card :=
  { name := "武器召唤师", kind := .monster { level := 4, atk := 1600, dfn := 1600, race := .spellcaster, attr := .wind, trigger := some { when := .flip, effect := .search { series := some "Guardian", sort := .any, except := ["精灵剑士", "守城的翼龙", "翼龙", "冥界的番人", "可靠的守护者"] } false } } }

/-- 突击枪犬（Assault Dog）· 地属性 · 兽族 · 4 星 · 攻 1200 / 守 800 · 效果怪兽 · 密码 72714226 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地时才能发动。从卡组把「突击枪犬」任意数量特殊召唤。

When this card is destroyed by battle and sent to the GY: You can Special Summon any number of "Assault Dog" from your Deck. -/
def assaultDog : Card :=
  { name := "突击枪犬", kind := .monster { level := 4, atk := 1200, dfn := 800, race := .beast, attr := .earth, trigger := some { when := .battleDestroyed, effect := .swarm { f := { name := some "突击枪犬" } }, optional := true, canMiss := true } } }

/-- 攻击吸取者（Attack Gainer）· 地属性 · 战士族 · 1 星 · 攻 0 / 守 0 · 调整 · 效果怪兽 · 密码 31175914 · 诱发效果（作为同调素材送去墓地时）

这张卡作为同调召唤的素材送去墓地的场合，对方场上表侧表示存在的1只怪兽的攻击力直到结束阶段时下降1000。

If this card is sent to the Graveyard as a Synchro Material Monster, select 1 face-up monster your opponent controls. The selected opponent's monster loses 1000 ATK until the End Phase. -/
def attackGainer : Card :=
  { name := "攻击吸取者", kind := .monster { level := 1, atk := 0, dfn := 0, race := .warrior, attr := .earth, tuner := true, trigger := some { when := (.material .synchro {}), effect := .pump { f := { side := some .opp }, up := false, n := 1000 } } } }

/-- 地灵使 奥丝（Aussa the Earth Charmer）· 地属性 · 魔法师族 · 3 星 · 攻 500 / 守 1500 · 效果怪兽 · 密码 37970940 · 诱发效果（反转）

①：这张卡反转的场合，以对方场上1只地属性怪兽为对象发动。这只怪兽表侧表示存在期间，得到作为对象的怪兽的控制权。

FLIP: Target 1 EARTH monster your opponent controls; take control of that monster while this card is face-up on the field. -/
def aussaTheEarthCharmer : Card :=
  { name := "地灵使 奥丝", kind := .monster { level := 3, atk := 500, dfn := 1500, race := .spellcaster, attr := .earth, trigger := some { when := .flip, effect := .control { attrs := [.earth] } { how := .hold } } }, series := ["Charmer"] }

/-- 子狸 当当（Baby Raccoon Tantan）· 地属性 · 兽族 · 2 星 · 攻 0 / 守 800 · 效果怪兽 · 密码 28118128 · 诱发效果（反转）

反转：从卡组把「子狸 当当」以外的1只兽族·2星怪兽特殊召唤。

FLIP: Special Summon 1 Level 2 Beast-Type monster from your Deck, except "Baby Raccoon Tantan". -/
def babyRaccoonTantan : Card :=
  { name := "子狸 当当", kind := .monster { level := 2, atk := 0, dfn := 800, race := .beast, attr := .earth, trigger := some { when := .flip, effect := .summonCard .deck { races := [.beast], minLevel := 2, maxLevel := 2, except := ["子狸 当当"] } none } } }

/-- 小角龙（Babycerasaurus）· 地属性 · 恐龙族 · 2 星 · 攻 500 / 守 500 · 效果怪兽 · 密码 36042004 · 诱发效果（被卡的效果破坏送去墓地时）

①：这张卡被效果破坏送去墓地的场合发动。从卡组把1只4星以下的恐龙族怪兽特殊召唤。

If this card is destroyed by card effect and sent to the GY: Special Summon 1 Level 4 or lower Dinosaur monster from your Deck. -/
def babycerasaurus : Card :=
  { name := "小角龙", kind := .monster { level := 2, atk := 500, dfn := 500, race := .dinosaur, attr := .earth, trigger := some { when := (.destroyed true false), effect := .summonCard .deck { races := [.dinosaur], maxLevel := 4 } none } } }

/-- 燃烧拳击手 击后脑勺拳手（Battlin' Boxer Rabbit Puncher）· 炎属性 · 战士族 · 3 星 · 攻 800 / 守 1000 · 效果怪兽 · 密码 61679541 · 诱发效果（攻击的伤害步骤开始时，攻击对象是守备表示的怪兽）

这张卡向守备表示怪兽攻击的场合，不进行伤害计算把那只怪兽破坏。

At the start of the Damage Step, if this card attacks a Defense Position monster: Destroy that monster. -/
def battlinBoxerRabbitPuncher : Card :=
  { name := "燃烧拳击手 击后脑勺拳手", kind := .monster { level := 3, atk := 800, dfn := 1000, race := .warrior, attr := .fire, trigger := some { when := (.clash .start (some true)), effect := .destroyFoe [.defense, .faceDown] { faceDown := true }, cond := (.foe [.defense, .faceDown] { faceDown := true }) } }, series := ["Battlin' Boxer"] }

/-- 巴风特（Berfomet）· 暗属性 · 恶魔族 · 5 星 · 攻 1400 / 守 1800 · 效果怪兽 · 密码 77207191 · 诱发效果（通常召唤、反转召唤成功时）

①：这张卡召唤·反转召唤时才能发动。从卡组把1只「幻兽王 加泽尔」加入手卡。

When this card is Normal or Flip Summoned: You can add 1 "Gazelle the King of Mythical Beasts" from your Deck to your hand. -/
def berfomet : Card :=
  { name := "巴风特", kind := .monster { level := 5, atk := 1400, dfn := 1800, race := .fiend, attr := .dark, trigger := some { when := (.summoned true), effect := .search { name := some "幻兽王 加泽尔" } false, optional := true, canMiss := true } }, series := ["Chimera"] }

/-- 二角兽（Bicorn Re'em）· 暗属性 · 兽族 · 4 星 · 攻 800 / 守 1600 · 效果怪兽 · 密码 58685438 · 诱发效果（作为同调素材送去墓地时）

这张卡作为同调召唤的素材送去墓地的场合，从对方卡组上面把2张卡送去墓地。

If this card is sent to the Graveyard as a Synchro Material Monster for a Synchro Summon, send the top 2 cards from your opponent's Deck to the Graveyard. -/
def bicornReem : Card :=
  { name := "二角兽", kind := .monster { level := 4, atk := 800, dfn := 1600, race := .beast, attr := .dark, trigger := some { when := (.material .synchro {}), effect := .mill 0 2 } } }

/-- 二轮车人（Bicular）· 地属性 · 机械族 · 2 星 · 攻 200 / 守 200 · 效果怪兽 · 密码 83392426 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从自己的手卡或者卡组把1只「单轮车人」在自己场上特殊召唤。

When this card is destroyed by battle and sent to the Graveyard, you can Special Summon 1 "Unicycular" from your hand or Deck. -/
def bicular : Card :=
  { name := "二轮车人", kind := .monster { level := 2, atk := 200, dfn := 200, race := .machine, attr := .earth, trigger := some { when := .battleDestroyed, effect := .summonCard .handOrDeck { name := some "单轮车人" } none, optional := true, canMiss := true } }, series := ["cular"] }

/-- 鸟面人（Birdface）· 风属性 · 鸟兽族 · 4 星 · 攻 1600 / 守 1600 · 效果怪兽 · 密码 45547649 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，从卡组选1张「鹰身女郎」加入手卡。之后洗切卡组。

When this card is destroyed by battle and sent to the GY: You can add 1 "Harpie Lady" from your Deck to your hand. -/
def birdface : Card :=
  { name := "鸟面人", kind := .monster { level := 4, atk := 1600, dfn := 1600, race := .wingedBeast, attr := .wind, trigger := some { when := .battleDestroyed, effect := .search { name := some "鹰身女郎" } false, optional := true, canMiss := true } } }

/-- 黑色炸弹球（Black Salvo）· 暗属性 · 机械族 · 3 星 · 攻 100 / 守 1100 · 调整 · 效果怪兽 · 密码 88671720 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以把自己墓地存在的1只机械族·暗属性的4星怪兽表侧守备表示特殊召唤。这个效果特殊召唤的效果怪兽的效果无效化。

When this card is Normal Summoned: You can target 1 Level 4 DARK Machine-Type monster in your Graveyard; Special Summon that target in Defense Position, but its effects are negated. -/
def blackSalvo : Card :=
  { name := "黑色炸弹球", kind := .monster { level := 3, atk := 100, dfn := 1100, race := .machine, attr := .dark, tuner := true, trigger := some { when := (.summoned false), effect := .reborn { attrs := [.dark], races := [.machine], minLevel := 4, maxLevel := 4 } true true, optional := true, canMiss := true } } }

/-- 黑羽-空风之精（Blackwing - Jin the Rain Shadow）· 暗属性 · 鸟兽族 · 1 星 · 攻 600 / 守 500 · 调整 · 效果怪兽 · 密码 38562933 · 诱发效果（战斗的伤害步骤开始时，和这张卡战斗的怪兽是表侧表示、守备力在这张卡的攻击力以下）

和持有这张卡的攻击力以下的守备力的场上表侧表示存在的怪兽进行战斗的场合，不进行伤害计算把那只怪兽破坏。

If this card battles a face-up monster with DEF equal to or less than this card's ATK, destroy that monster at the start of the Damage Step (without damage calculation). -/
def blackwingJinTheRainShadow : Card :=
  { name := "黑羽-空风之精", kind := .monster { level := 1, atk := 600, dfn := 500, race := .wingedBeast, attr := .dark, tuner := true, trigger := some { when := (.clash .start none), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := .overpowers } }, series := ["Blackwing"] }

/-- 黑羽-苍炎之修罗（Blackwing - Shura the Blue Flame）· 暗属性 · 鸟兽族 · 4 星 · 攻 1800 / 守 1200 · 效果怪兽 · 密码 58820853 · 诱发效果（战斗破坏对方怪兽送去墓地时）

①：这张卡战斗破坏对方怪兽送去墓地时才能发动。从卡组把1只攻击力1500以下的「黑羽」怪兽特殊召唤。这个效果特殊召唤的怪兽的效果无效化。

When this card destroys an opponent's monster by battle and sends it to the Graveyard: You can Special Summon 1 "Blackwing" monster with 1500 or less ATK from your Deck, but its effects are negated. -/
def blackwingShuraTheBlueFlame : Card :=
  { name := "黑羽-苍炎之修罗", kind := .monster { level := 4, atk := 1800, dfn := 1200, race := .wingedBeast, attr := .dark, trigger := some { when := (.destroysByBattle true), effect := .summonCard { fromDeck := true, negate := true } { series := some "Blackwing", maxAtk := some 1500 } none, optional := true, canMiss := true } }, series := ["Blackwing"] }

/-- 冰结界的番人 冰凤（Blizzed, Defender of the Ice Barrier）· 水属性 · 水族 · 1 星 · 攻 300 / 守 500 · 效果怪兽 · 密码 60161788 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地的场合发动。自己抽1张。

If this card is destroyed by battle and sent to the GY: Draw 1 card. -/
def blizzedDefenderOfTheIceBarrier : Card :=
  { name := "冰结界的番人 冰凤", kind := .monster { level := 1, atk := 300, dfn := 500, race := .aqua, attr := .water, trigger := some { when := .battleDestroyed, effect := .draw 1 } }, series := ["Ice Barrier"] }

/-- 吸血者（Blood Sucker）· 暗属性 · 不死族 · 4 星 · 攻 1300 / 守 1500 · 效果怪兽 · 密码 97783659 · 诱发效果（给与对方战斗伤害时）

这张卡给与对方基本分战斗伤害时，从对方卡组上面把1张卡送去墓地。

If this card inflicts battle damage to your opponent: Send the top card of their Deck to the GY. -/
def bloodSucker : Card :=
  { name := "吸血者", kind := .monster { level := 4, atk := 1300, dfn := 1500, race := .zombie, attr := .dark, trigger := some { when := (.battleDamage false), effect := .mill 0 1 } } }

/-- 青龙召唤士（Blue Dragon Summoner）· 风属性 · 魔法师族 · 4 星 · 攻 1500 / 守 600 · 效果怪兽 · 密码 55969226 · 诱发效果（从场上送去墓地时）

①：这张卡从场上送去墓地的场合才能发动。从卡组把1只龙族·战士族·魔法师族的通常怪兽加入手卡。

If this card is sent from the field to the GY: You can add 1 Dragon, Warrior, or Spellcaster Normal Monster from your Deck to your hand. -/
def blueDragonSummoner : Card :=
  { name := "青龙召唤士", kind := .monster { level := 4, atk := 1500, dfn := 600, race := .spellcaster, attr := .wind, trigger := some { when := .toGrave, effect := .search { races := [.dragon, .warrior, .spellcaster], normal := true } false, optional := true } }, series := ["Summoner"] }

/-- 植物少女（Botanical Girl）· 水属性 · 植物族 · 3 星 · 攻 1300 / 守 1100 · 效果怪兽 · 密码 84824601 · 诱发效果（从场上送去墓地时）

这张卡从场上送去墓地时，可以从自己卡组把1只守备力1000以下的植物族怪兽加入手卡。

When this card is sent from the field to the Graveyard, you can add 1 Plant-Type monster with 1000 or less DEF from your Deck to your hand. -/
def botanicalGirl : Card :=
  { name := "植物少女", kind := .monster { level := 3, atk := 1300, dfn := 1100, race := .plant, attr := .water, trigger := some { when := .toGrave, effect := .search { races := [.plant], maxDef := some 1000 } false, optional := true, canMiss := true } } }

/-- 雷电哥哥（Brohunder）· 光属性 · 雷族 · 4 星 · 攻 900 / 守 400 · 效果怪兽 · 密码 27217742 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从卡组把「雷电哥哥」以外的1只雷族·光属性·4星怪兽加入手卡。

When this card is Normal Summoned: You can add 1 Level 4 LIGHT Thunder-Type monster from your Deck to your hand, except "Brohunder". -/
def brohunder : Card :=
  { name := "雷电哥哥", kind := .monster { level := 4, atk := 900, dfn := 400, race := .thunder, attr := .light, trigger := some { when := (.summoned false), effect := .search { attrs := [.light], races := [.thunder], minLevel := 4, maxLevel := 4, except := ["雷电哥哥"] } false, optional := true, canMiss := true } }, series := ["hunder"] }

/-- 邪帝 盖乌斯（Caius the Shadow Monarch）· 暗属性 · 恶魔族 · 6 星 · 攻 2400 / 守 1000 · 效果怪兽 · 密码 9748752 · 诱发效果（通常召唤成功时）

①：这张卡上级召唤成功的场合，以场上1张卡为对象发动。那张卡除外，除外的卡是暗属性怪兽卡的场合，给与对方1000伤害。

If this card is Tribute Summoned: Target 1 card on the field; banish that target, and if you do, inflict 1000 damage to your opponent if it is a DARK monster. -/
def caiusTheShadowMonarch : Card :=
  { name := "邪帝 盖乌斯", kind := .monster { level := 6, atk := 2400, dfn := 1000, race := .fiend, attr := .dark, trigger := some { when := (.summoned false), effect := .destroyCard {} true (some ({ attrs := [.dark] }, 1000)) } }, series := ["Monarch"] }

/-- 锁链共鸣者（Chain Resonator）· 光属性 · 恶魔族 · 1 星 · 攻 100 / 守 100 · 调整 · 效果怪兽 · 密码 13764881 · 诱发效果（通常召唤成功时，场上有表侧表示的同调怪兽）

①：场上有同调怪兽存在，这张卡召唤成功时才能发动。从卡组把「锁链共鸣者」以外的1只「共鸣者」怪兽特殊召唤。

When this card is Normal Summoned while a Synchro Monster is on the field: You can Special Summon 1 "Resonator" monster from your Deck, except "Chain Resonator". -/
def chainResonator : Card :=
  { name := "锁链共鸣者", kind := .monster { level := 1, atk := 100, dfn := 100, race := .fiend, attr := .light, tuner := true, trigger := some { when := (.summoned false), effect := .summonCard .deck { series := some "Resonator", except := ["锁链共鸣者"] } none, optional := true, canMiss := true, cond := .synchro } }, series := ["Resonator"] }

/-- 电动刃虫（Chainsaw Insect）· 地属性 · 昆虫族 · 4 星 · 攻 2400 / 守 0 · 效果怪兽 · 密码 77252217 · 诱发效果（战斗的伤害步骤结束时）

这张卡进行战斗的场合，伤害步骤结束时对方玩家抽1张卡。

If this card battled, at the end of the Damage Step: Your opponent draws 1 card. -/
def chainsawInsect : Card :=
  { name := "电动刃虫", kind := .monster { level := 4, atk := 2400, dfn := 0, race := .insect, attr := .earth, trigger := some { when := (.clash .stop none), effect := .draws 0 1 } } }

/-- 变更同调士（Changer Synchron）· 暗属性 · 机械族 · 1 星 · 攻 0 / 守 0 · 调整 · 效果怪兽 · 密码 25652655 · 诱发效果（作为同调素材送去墓地时）

这张卡被同调怪兽的同调召唤使用送去墓地的场合，选择对方场上存在的1只怪兽把表示形式变更。

If this card is sent to the Graveyard for a Synchro Summon, select 1 monster your opponent controls and change its battle position. -/
def changerSynchron : Card :=
  { name := "变更同调士", kind := .monster { level := 1, atk := 0, dfn := 0, race := .machine, attr := .dark, tuner := true, trigger := some { when := (.material .synchro {}), effect := .repos false true { atk := true, dfn := true, down := some true } } }, series := ["Change", "Synchro", "Synchron"] }

/-- 混沌终结王（Chaos-End Master）· 光属性 · 战士族 · 3 星 · 攻 1500 / 守 1000 · 调整 · 效果怪兽 · 密码 46609443 · 诱发效果（战斗破坏对方怪兽送去墓地时）

这张卡战斗破坏对方怪兽送去墓地时，可以从卡组把1只5星以上而攻击力1600以下的怪兽特殊召唤。

When this card destroys an opponent's monster by battle and sends it to the Graveyard, you can Special Summon 1 Level 5 or higher monster with 1600 or less ATK from your Deck. -/
def chaosEndMaster : Card :=
  { name := "混沌终结王", kind := .monster { level := 3, atk := 1500, dfn := 1000, race := .warrior, attr := .light, tuner := true, trigger := some { when := (.destroysByBattle true), effect := .summonCard .deck { minLevel := 5, maxAtk := some 1600 } none, optional := true, canMiss := true } }, series := ["Chaos"] }

/-- 星圣·柳宿增三（Constellar Acubens）· 光属性 · 机械族 · 4 星 · 攻 800 / 守 2000 · 效果怪兽 · 密码 43513897 · 诱发效果（通常召唤、特殊召唤成功时）

这张卡召唤·特殊召唤成功时，自己场上的全部名字带有「星圣」的怪兽的攻击力上升500。

When this card is Normal or Special Summoned: All "Constellar" monsters you currently control gain 500 ATK. -/
def constellarAcubens : Card :=
  { name := "星圣·柳宿增三", kind := .monster { level := 4, atk := 800, dfn := 2000, race := .machine, attr := .light, trigger := some { when := (.spSummoned true false), effect := .raise { f := { series := some "Constellar" }, n := 500 } } }, series := ["Constellar"] }

/-- 星圣·毕宿五（Constellar Aldebaran）· 光属性 · 兽战士族 · 3 星 · 攻 1300 / 守 800 · 效果怪兽 · 密码 15871676 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以从手卡把1只名字带有「星圣」的3星怪兽特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 Level 3 "Constellar" monster from your hand. -/
def constellarAldebaran : Card :=
  { name := "星圣·毕宿五", kind := .monster { level := 3, atk := 1300, dfn := 800, race := .beastWarrior, attr := .light, trigger := some { when := (.summoned false), effect := .summonCard .hand { series := some "Constellar", minLevel := 3, maxLevel := 3 } none, optional := true, canMiss := true } }, series := ["Constellar"] }

/-- 星圣·牛宿二（Constellar Algiedi）· 光属性 · 魔法师族 · 4 星 · 攻 1600 / 守 1400 · 效果怪兽 · 密码 41269771 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从手卡把1只4星「星圣」怪兽特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 Level 4 "Constellar" monster from your hand. -/
def constellarAlgiedi : Card :=
  { name := "星圣·牛宿二", kind := .monster { level := 4, atk := 1600, dfn := 1400, race := .spellcaster, attr := .light, trigger := some { when := (.summoned false), effect := .summonCard .hand { series := some "Constellar", minLevel := 4, maxLevel := 4 } none, optional := true, canMiss := true } }, series := ["Constellar"] }

/-- 星圣·外屏七（Constellar Alrescha）· 光属性 · 战士族 · 6 星 · 攻 2200 / 守 1200 · 效果怪兽 · 密码 16906241 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以从手卡把1只名字带有「星圣」的怪兽表侧守备表示特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 "Constellar" monster from your hand in face-up Defense Position. -/
def constellarAlrescha : Card :=
  { name := "星圣·外屏七", kind := .monster { level := 6, atk := 2200, dfn := 1200, race := .warrior, attr := .light, trigger := some { when := (.summoned false), effect := .summonCard .hand { series := some "Constellar" } (some .defense), optional := true, canMiss := true } }, series := ["Constellar"] }

/-- 星圣·娄宿一（Constellar Sheratan）· 光属性 · 兽族 · 3 星 · 攻 700 / 守 1900 · 效果怪兽 · 密码 78486968 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从卡组把1只「星圣」怪兽加入手卡。

When this card is Normal Summoned: You can add 1 "Constellar" monster from your Deck to your hand. -/
def constellarSheratan : Card :=
  { name := "星圣·娄宿一", kind := .monster { level := 3, atk := 700, dfn := 1900, race := .beast, attr := .light, trigger := some { when := (.summoned false), effect := .search { series := some "Constellar" } false, optional := true, canMiss := true } }, series := ["Constellar"] }

/-- 星圣·角宿一（Constellar Virgo）· 光属性 · 天使族 · 5 星 · 攻 2300 / 守 1600 · 效果怪兽 · 密码 40143123 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以从手卡把1只名字带有「星圣」的5星怪兽表侧守备表示特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 Level 5 "Constellar" monster from your hand in face-up Defense Position. -/
def constellarVirgo : Card :=
  { name := "星圣·角宿一", kind := .monster { level := 5, atk := 2300, dfn := 1600, race := .fairy, attr := .light, trigger := some { when := (.summoned false), effect := .summonCard .hand { series := some "Constellar", minLevel := 5, maxLevel := 5 } (some .defense), optional := true, canMiss := true } }, series := ["Constellar"] }

/-- 星圣·氐宿四（Constellar Zubeneschamali）· 光属性 · 机械族 · 5 星 · 攻 2100 / 守 1400 · 效果怪兽 · 密码 14759024 · 诱发效果（通常召唤、特殊召唤成功时）

这张卡召唤·特殊召唤成功时，可以从自己卡组把1只名字带有「星圣」的怪兽加入手卡。

When this card is Normal or Special Summoned: You can add 1 "Constellar" monster from your Deck to your hand. -/
def constellarZubeneschamali : Card :=
  { name := "星圣·氐宿四", kind := .monster { level := 5, atk := 2100, dfn := 1400, race := .machine, attr := .light, trigger := some { when := (.spSummoned true false), effect := .search { series := some "Constellar" } false, optional := true, canMiss := true } }, series := ["Constellar"] }

/-- 模仿的幻想师（Copycat）· 光属性 · 魔法师族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 26376390 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

这张卡召唤·反转召唤·特殊召唤成功时，选择对方场上表侧表示存在的1只怪兽发动。这张卡的攻击力·守备力变成和选择的怪兽的原本的攻击力·守备力相同数值。

If this card is Summoned: Target 1 face-up monster your opponent controls; this card's ATK/DEF become equal to that monster's original ATK/DEF. -/
def copycat : Card :=
  { name := "模仿的幻想师", kind := .monster { level := 1, atk := 0, dfn := 0, race := .spellcaster, attr := .light, trigger := some { when := (.spSummoned true true), effect := .setStat { who := (.one { side := some .opp }), val := (.orig 1), dfn := true, own := true, copy := true } } } }

/-- 起重鹤（Crane Crane）· 地属性 · 鸟兽族 · 3 星 · 攻 300 / 守 900 · 效果怪兽 · 密码 28637168 · 诱发效果（通常召唤成功时）

这个卡名的效果1回合只能使用1次。
①：这张卡召唤成功时，以自己墓地1只3星怪兽为对象才能发动。那只怪兽特殊召唤。这个效果特殊召唤的怪兽的效果无效化。

When this card is Normal Summoned: You can target 1 Level 3 monster in your GY; Special Summon that target, but negate its effects. You can only use this effect of "Crane Crane" once per turn. -/
def craneCrane : Card :=
  { name := "起重鹤", kind := .monster { level := 3, atk := 300, dfn := 900, race := .wingedBeast, attr := .earth, trigger := some { when := (.summoned false), effect := .reborn { minLevel := 3, maxLevel := 3 } false true, optional := true, once := true, canMiss := true } } }

/-- 死亡兔（Creepy Coney）· 地属性 · 兽族 · 3 星 · 攻 1000 / 守 1900 · 效果怪兽 · 密码 49144107 · 诱发效果（反转）

反转：衍生物以外的自己场上表侧表示存在的通常怪兽每有1只，给与对方基本分1000分伤害。

FLIP: Inflict 1000 damage to your opponent for each face-up Normal Monster you control, except Tokens. -/
def creepyConey : Card :=
  { name := "死亡兔", kind := .monster { level := 3, atk := 1000, dfn := 1900, race := .beast, attr := .earth, trigger := some { when := .flip, effect := .tally 1000 { f := some { normal := true }, mine := true, faceUp := true, noTokens := true, need := false } } } }

/-- 电子化女主角（Cyber Prima）· 光属性 · 战士族 · 6 星 · 攻 2300 / 守 1600 · 效果怪兽 · 密码 2158562 · 诱发效果（通常召唤成功时）

①：这张卡上级召唤的场合发动。场上的表侧表示的魔法卡全部破坏。

If this card is Tribute Summoned: Destroy all face-up Spells on the field. -/
def cyberPrima : Card :=
  { name := "电子化女主角", kind := .monster { level := 6, atk := 2300, dfn := 1600, race := .warrior, attr := .light, trigger := some { when := (.summoned false), effect := .sweep { faceDown := false, f := { sort := .spell none } } } }, series := ["Cyber", "Cyber Girl"] }

/-- D少年组（D-Boyz）· 暗属性 · 恶魔族 · 1 星 · 攻 100 / 守 1000 · 效果怪兽 · 密码 79279397 · 诱发效果（反转）

反转：可以从卡组把「D少年组」任意数量表侧攻击表示特殊召唤。那之后，自己受到这个效果特殊召唤的怪兽数量×1000的数值的伤害。

FLIP: You can Special Summon any number of "D-Boyz" from your Deck in Attack Position, then you take 1000 damage for each monster Special Summoned by this effect. -/
def dBoyz : Card :=
  { name := "D少年组", kind := .monster { level := 1, atk := 100, dfn := 1000, race := .fiend, attr := .dark, trigger := some { when := .flip, effect := .swarm { f := { name := some "D少年组" }, pos := some .attack, hurt := 1000 }, optional := true } } }

/-- D.D.暗杀者（D.D. Assailant）· 地属性 · 战士族 · 4 星 · 攻 1700 / 守 1600 · 效果怪兽 · 密码 70074904 · 诱发效果（战斗的伤害计算后，这张卡要被和怪兽的战斗破坏）

①：这张卡被和对方怪兽的战斗破坏的伤害计算后发动。那些进行战斗的各自怪兽除外。

After damage calculation, when this card is destroyed by battle with an opponent's monster: Banish that monster, also banish this card. -/
def dDAssailant : Card :=
  { name := "D.D.暗杀者", kind := .monster { level := 4, atk := 1700, dfn := 1600, race := .warrior, attr := .earth, trigger := some { when := (.clash .after none), effect := .banishFoe true, cond := (.felled false) } }, series := ["D.D."] }

/-- 异次元的案内人（D.D. Guide）· 暗属性 · 战士族 · 4 星 · 攻 1400 / 守 1000 · 效果怪兽 · 密码 52702748 · 诱发效果（通常召唤成功时） · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡召唤成功时，这张卡的控制权转移给对方。每次结束阶段，对方选择这张卡的控制者的墓地里的1张卡从游戏中除外。

When this card is Normal Summoned, give control of it to your opponent. During each player's End Phase, your opponent selects 1 card from the Graveyard of this card's controller and removes it from play. -/
def dDGuide : Card :=
  { name := "异次元的案内人", kind := .monster { level := 4, atk := 1400, dfn := 1000, race := .warrior, attr := .dark, trigger := some { when := (.summoned false), effect := .giveSelf } }, series := ["D.D."] }

/-- 异次元的战士（D.D. Warrior）· 地属性 · 战士族 · 4 星 · 攻 1200 / 守 1000 · 效果怪兽 · 密码 37043180 · 诱发效果（战斗的伤害计算后，和怪兽战斗）

①：这张卡和怪兽进行战斗的伤害计算后发动。那些进行战斗的各自怪兽除外。

After damage calculation, if this card battled a monster: Banish that monster, also banish this card. -/
def dDWarrior : Card :=
  { name := "异次元的战士", kind := .monster { level := 4, atk := 1200, dfn := 1000, race := .warrior, attr := .earth, trigger := some { when := (.clash .after none), effect := .banishFoe true, cond := (.foe [.attack, .defense, .faceDown] { faceDown := true }) } }, series := ["D.D."] }

/-- 异次元的女战士（D.D. Warrior Lady）· 光属性 · 战士族 · 4 星 · 攻 1500 / 守 1600 · 效果怪兽 · 密码 7572887 · 诱发效果（战斗的伤害计算后，和怪兽战斗）

①：这张卡和对方怪兽进行战斗的伤害计算后才能发动。那些进行战斗的各自怪兽除外。

After damage calculation, when this card battles an opponent's monster: You can banish that monster, also banish this card. -/
def dDWarriorLady : Card :=
  { name := "异次元的女战士", kind := .monster { level := 4, atk := 1500, dfn := 1600, race := .warrior, attr := .light, trigger := some { when := (.clash .after none), effect := .banishFoe true, optional := true, cond := (.foe [.attack, .defense, .faceDown] { faceDown := true }) } }, series := ["D.D.", "Warrior Lady"] }

/-- 壁虱宝宝（Danipon）· 地属性 · 昆虫族 · 2 星 · 攻 600 / 守 600 · 效果怪兽 · 密码 48588176 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从自己卡组把1只守备力1000以下的昆虫族怪兽加入手卡。

When this card is destroyed by battle and sent to the GY: You can add 1 Insect monster with 1000 or less DEF from your Deck to your hand. -/
def danipon : Card :=
  { name := "壁虱宝宝", kind := .monster { level := 2, atk := 600, dfn := 600, race := .insect, attr := .earth, trigger := some { when := .battleDestroyed, effect := .search { races := [.insect], maxDef := some 1000 } false, optional := true, canMiss := true } } }

/-- 暗黑胶体人（Dark Jeroid）· 暗属性 · 恶魔族 · 4 星 · 攻 1200 / 守 1500 · 效果怪兽 · 密码 90980792 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

这张卡召唤·反转召唤·特殊召唤成功时，选择场上1只表侧表示怪兽。只要那只怪兽在场上表侧表示存在，攻击力下降800。

If this card is Summoned: Target 1 face-up monster on the field; it loses 800 ATK. -/
def darkJeroid : Card :=
  { name := "暗黑胶体人", kind := .monster { level := 4, atk := 1200, dfn := 1500, race := .fiend, attr := .dark, trigger := some { when := (.spSummoned true true), effect := .pump { up := false, n := 800 } } }, series := ["roid"] }

/-- 暗黑之宝箱怪 LV1（Dark Mimic LV1）· 暗属性 · 恶魔族 · 1 星 · 攻 100 / 守 1000 · 效果怪兽 · 密码 74713516 · 诱发效果（反转） · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

反转：从卡组抽1张卡。此外，自己的准备阶段时，可以把表侧表示的这张卡送去墓地，从手卡·卡组特殊召唤1只「暗黑之宝箱怪 LV3」

FLIP: Draw 1 card.
Once per turn, during your Standby Phase: You can send this card to the GY; Special Summon 1 "Dark Mimic LV3" from your hand or Deck. -/
def darkMimicLV1 : Card :=
  { name := "暗黑之宝箱怪 LV1", kind := .monster { level := 1, atk := 100, dfn := 1000, race := .fiend, attr := .dark, trigger := some { when := .flip, effect := .draw 1 } }, series := ["LV"] }

/-- 黑蝎盗掘团（Dark Scorpion Burglars）· 暗属性 · 战士族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 40933924 · 诱发效果（给与对方战斗伤害时）

这张卡给与对方玩家战斗伤害时，对方从卡组选择1张魔法卡送去墓地，之后卡组洗切。

When this card inflicts Battle Damage to your opponent: Your opponent sends 1 Spell Card from their Deck to the Graveyard. -/
def darkScorpionBurglars : Card :=
  { name := "黑蝎盗掘团", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .warrior, attr := .dark, trigger := some { when := (.battleDamage false), effect := .foeDump { sort := .spell none } } }, series := ["Dark Scorpion"] }

/-- 堕天使 乌科巴克（Darklord Ukoback）· 暗属性 · 天使族 · 3 星 · 攻 700 / 守 1000 · 效果怪兽 · 密码 92807548 · 诱发效果（通常召唤、特殊召唤成功时）

「堕天使 乌科巴克」的效果1回合只能使用1次。
①：这张卡召唤·特殊召唤成功的场合才能发动。从卡组把1张「堕天使」卡送去墓地。

If this card is Normal or Special Summoned: You can send 1 "Darklord" card from your Deck to the GY. You can only use this effect of "Darklord Ukoback" once per turn. -/
def darklordUkoback : Card :=
  { name := "堕天使 乌科巴克", kind := .monster { level := 3, atk := 700, dfn := 1000, race := .fairy, attr := .dark, trigger := some { when := (.spSummoned true false), effect := .dump { series := some "Darklord", sort := .any }, optional := true, once := true } }, series := ["Darklord"] }

/-- 暗海救生圈（Darksea Float）· 暗属性 · 机械族 · 1 星 · 攻 0 / 守 300 · 效果怪兽 · 密码 70054514 · 诱发效果（场上被卡的效果破坏送去墓地时）

场上存在的这张卡被卡的效果破坏送去墓地时，从自己卡组抽1张卡。

When this card on the field is destroyed by a card effect and sent to the Graveyard, the owner of this card draws 1 card. -/
def darkseaFloat : Card :=
  { name := "暗海救生圈", kind := .monster { level := 1, atk := 0, dfn := 300, race := .machine, attr := .dark, trigger := some { when := (.destroyed true true), effect := .draw 1 } } }

/-- 暗海救生艇（Darksea Rescue）· 暗属性 · 机械族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 34659866 · 诱发效果（作为同调素材送去墓地时）

这张卡被同调怪兽的同调召唤使用送去墓地的场合，从自己卡组抽1张卡。

If this card is used for a Synchro Summon and sent to the Graveyard, the owner of this card draws 1 card. -/
def darkseaRescue : Card :=
  { name := "暗海救生艇", kind := .monster { level := 1, atk := 0, dfn := 0, race := .machine, attr := .dark, trigger := some { when := (.material .synchro {}), effect := .draw 1 } } }

/-- 破晓者（Daybreaker）· 光属性 · 战士族 · 4 星 · 攻 1700 / 守 0 · 效果怪兽 · 密码 29116732 · 诱发效果（特殊召唤成功时）

这张卡特殊召唤成功时，可以从手卡把1只「破晓者」特殊召唤。

When this card is Special Summoned: You can Special Summon 1 "Daybreaker" from your hand. -/
def daybreaker : Card :=
  { name := "破晓者", kind := .monster { level := 4, atk := 1700, dfn := 0, race := .warrior, attr := .light, trigger := some { when := (.spSummoned false false), effect := .summonCard .hand { name := some "破晓者" } none, optional := true, canMiss := true } } }

/-- 深海歌后（Deep Sea Diva）· 水属性 · 海龙族 · 2 星 · 攻 200 / 守 400 · 调整 · 效果怪兽 · 密码 78868119 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从卡组把1只3星以下的海龙族怪兽特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 Level 3 or lower Sea Serpent monster from your Deck. -/
def deepSeaDiva : Card :=
  { name := "深海歌后", kind := .monster { level := 2, atk := 200, dfn := 400, race := .seaSerpent, attr := .water, tuner := true, trigger := some { when := (.summoned false), effect := .summonCard .deck { races := [.seaSerpent], maxLevel := 3 } none, optional := true, canMiss := true } }, series := ["Deep Sea"] }

/-- 深海大鳗（Deepsea Macrotrema）· 水属性 · 鱼族 · 1 星 · 攻 600 / 守 100 · 效果怪兽 · 密码 13314457 · 诱发效果（从场上送去墓地时）

这张卡从场上送去墓地时，自己场上表侧表示存在的全部水属性怪兽的攻击力直到结束阶段时上升500。

When this card is sent from the field to the Graveyard, all face-up WATER monsters you control gain 500 ATK until the end of this turn. -/
def deepseaMacrotrema : Card :=
  { name := "深海大鳗", kind := .monster { level := 1, atk := 600, dfn := 100, race := .fish, attr := .water, trigger := some { when := .toGrave, effect := .raise { f := { attrs := [.water] }, n := 500 } } } }

/-- 死亡树熊（Des Koala）· 暗属性 · 兽族 · 3 星 · 攻 1100 / 守 1800 · 效果怪兽 · 密码 69579761 · 诱发效果（反转）

①：这张卡反转的场合发动。给与对方为对方手卡数量×400伤害。

FLIP: Inflict 400 damage to your opponent for each card in their hand. -/
def desKoala : Card :=
  { name := "死亡树熊", kind := .monster { level := 3, atk := 1100, dfn := 1800, race := .beast, attr := .dark, trigger := some { when := .flip, effect := .tally 400 { oppHand := true, need := false } } }, series := ["Koala"] }

/-- 死魔袋獾（Desmanian Devil）· 地属性 · 兽族 · 4 星 · 攻 1700 / 守 1400 · 效果怪兽 · 密码 42908201 · 诱发效果（战斗破坏对方怪兽时）

①：这张卡战斗破坏对方怪兽时才能发动。从卡组把1只4星以下的兽族怪兽加入手卡。

When this card destroys an opponent's monster by battle: You can add 1 Level 4 or lower Beast monster from your Deck to your hand. -/
def desmanianDevil : Card :=
  { name := "死魔袋獾", kind := .monster { level := 4, atk := 1700, dfn := 1400, race := .beast, attr := .earth, trigger := some { when := (.destroysByBattle false), effect := .search { races := [.beast], maxLevel := 4 } false, optional := true, canMiss := true } } }

/-- 死亡旋风（Destruction Cyclone）· 风属性 · 爬虫类族 · 7 星 · 攻 2000 / 守 1500 · 效果怪兽 · 密码 59235795 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，场上表侧表示存在的风属性怪兽以外的怪兽全部破坏。

When this card is destroyed by battle and sent to the Graveyard, destroy all face-down and non-WIND monsters. -/
def destructionCyclone : Card :=
  { name := "死亡旋风", kind := .monster { level := 7, atk := 2000, dfn := 1500, race := .reptile, attr := .wind, trigger := some { when := .battleDestroyed, effect := .destroyMonsters true true { faceDown := true, notAttrs := [.wind] } } }, series := ["Attribute Reptile"] }

/-- 暗灵使 达克（Dharc the Dark Charmer）· 暗属性 · 魔法师族 · 3 星 · 攻 500 / 守 1500 · 效果怪兽 · 密码 19327348 · 诱发效果（反转）

①：这张卡反转的场合，以对方场上1只暗属性怪兽为对象发动。这只怪兽表侧表示存在期间，得到那只怪兽的控制权。

FLIP: Take control of 1 DARK monster your opponent controls, while this card remains face-up on the field. -/
def dharcTheDarkCharmer : Card :=
  { name := "暗灵使 达克", kind := .monster { level := 3, atk := 500, dfn := 1500, race := .spellcaster, attr := .dark, trigger := some { when := .flip, effect := .control { attrs := [.dark] } { how := .hold } } }, series := ["Charmer"] }

/-- 圣导骑士 伊什扎克（Divine Knight Ishzark）· 光属性 · 战士族 · 6 星 · 攻 2300 / 守 1800 · 效果怪兽 · 密码 57902462 · 诱发效果（战斗的伤害计算后，和这张卡战斗的怪兽要被战斗破坏）

这张卡战斗破坏怪兽时，那只怪兽从游戏中除外。

After damage calculation, when this card destroys a monster by battle: Banish that monster. -/
def divineKnightIshzark : Card :=
  { name := "圣导骑士 伊什扎克", kind := .monster { level := 6, atk := 2300, dfn := 1800, race := .warrior, attr := .light, trigger := some { when := (.clash .after none), effect := .banishFoe false, cond := (.felled true) } } }

/-- 首领龟（Don Turtle）· 水属性 · 爬虫类族 · 3 星 · 攻 1100 / 守 1200 · 效果怪兽 · 密码 3493978 · 诱发效果（通常召唤、反转召唤成功时）

这张卡召唤·反转召唤成功时，可以从自己的手卡特殊召唤任意数量的「首领龟」上场。

When this card is Normal Summoned or Flip Summoned, you can Special Summon any number of "Don Turtle"(s) from your hand. -/
def donTurtle : Card :=
  { name := "首领龟", kind := .monster { level := 3, atk := 1100, dfn := 1200, race := .reptile, attr := .water, trigger := some { when := (.summoned true), effect := .swarm { f := { name := some "首领龟" }, fromHand := true }, optional := true, canMiss := true } } }

/-- 魔犬 八鬼犬（Doomdog Octhros）· 暗属性 · 恶魔族 · 3 星 · 攻 800 / 守 800 · 效果怪兽 · 密码 58616392 · 诱发效果（从场上送去墓地时）

这个卡名的效果1回合只能使用1次。
①：这张卡从场上送去墓地的场合发动。从卡组把1只恶魔族·8星怪兽加入手卡。

If this card is sent from the field to the GY: Add 1 Level 8 Fiend monster from your Deck to your hand. You can only use this effect of "Doomdog Octhros" once per turn. -/
def doomdogOcthros : Card :=
  { name := "魔犬 八鬼犬", kind := .monster { level := 3, atk := 800, dfn := 800, race := .fiend, attr := .dark, trigger := some { when := .toGrave, effect := .search { races := [.fiend], minLevel := 8, maxLevel := 8 } false, once := true } } }

/-- 网络小龙（Draconnet）· 暗属性 · 电子界族 · 3 星 · 攻 1400 / 守 1200 · 效果怪兽 · 密码 62706865 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从手卡·卡组把1只2星以下的通常怪兽守备表示特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 Level 2 or lower Normal Monster from your hand or Deck in Defense Position. -/
def draconnet : Card :=
  { name := "网络小龙", kind := .monster { level := 3, atk := 1400, dfn := 1200, race := .cyberse, attr := .dark, trigger := some { when := (.summoned false), effect := .summonCard .handOrDeck { maxLevel := 2, normal := true } (some .defense), optional := true, canMiss := true } } }

/-- 龙骑手（Dragon Manipulator）· 地属性 · 战士族 · 3 星 · 攻 700 / 守 800 · 效果怪兽 · 密码 63018132 · 诱发效果（反转）

反转：在回合结束前得到对方场上的1只表侧表示存在的龙族怪兽。

FLIP: Take control of 1 face-up Dragon-Type monster on your opponent's side of the field until the end of the End Phase. -/
def dragonManipulator : Card :=
  { name := "龙骑手", kind := .monster { level := 3, atk := 700, dfn := 800, race := .warrior, attr := .earth, trigger := some { when := .flip, effect := .control { races := [.dragon] } } } }

/-- 龙骑兵团-军事官（Dragunity Tribus）· 风属性 · 鸟兽族 · 1 星 · 攻 500 / 守 300 · 效果怪兽 · 密码 81962318 · 诱发效果（通常召唤、特殊召唤成功时）

这张卡召唤·特殊召唤成功时，可以从自己卡组把1只3星以下的龙族怪兽送去墓地。

When this card is Normal or Special Summoned: You can send 1 Level 3 or lower Dragon monster from your Deck to the GY. -/
def dragunityTribus : Card :=
  { name := "龙骑兵团-军事官", kind := .monster { level := 1, atk := 500, dfn := 300, race := .wingedBeast, attr := .wind, trigger := some { when := (.spSummoned true false), effect := .dump { races := [.dragon], maxLevel := 3 }, optional := true, canMiss := true } }, series := ["Dragunity"] }

/-- 惧龙（Dread Dragon）· 炎属性 · 龙族 · 2 星 · 攻 1100 / 守 400 · 调整 · 效果怪兽 · 密码 51925772 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地时才能发动。从卡组把1只3星以下的龙族怪兽加入手卡。

When this card is destroyed by battle and sent to the Graveyard, you can add 1 Level 3 or lower Dragon-Type monster from your Deck to your hand. -/
def dreadDragon : Card :=
  { name := "惧龙", kind := .monster { level := 2, atk := 1100, dfn := 400, race := .dragon, attr := .fire, tuner := true, trigger := some { when := .battleDestroyed, effect := .search { races := [.dragon], maxLevel := 3 } false, optional := true, canMiss := true } } }

/-- 替身石人（Dummy Golem）· 地属性 · 岩石族 · 2 星 · 攻 800 / 守 800 · 效果怪兽 · 密码 13532663 · 诱发效果（反转）

反转：对方选择所控制的1只怪兽。选择怪兽和这张卡的控制权交换。

FLIP: Your opponent selects 1 monster they control. Switch control of the selected monster and this card. -/
def dummyGolem : Card :=
  { name := "替身石人", kind := .monster { level := 2, atk := 800, dfn := 800, race := .rock, attr := .earth, trigger := some { when := .flip, effect := .cede } } }

/-- 沙尘之骑士（Dust Knight）· 地属性 · 战士族 · 4 星 · 攻 1400 / 守 1200 · 效果怪兽 · 密码 35195612 · 诱发效果（反转）

反转：从卡组把1只地属性怪兽送去墓地。

FLIP: Send 1 EARTH monster from your Deck to the Graveyard. -/
def dustKnight : Card :=
  { name := "沙尘之骑士", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .warrior, attr := .earth, trigger := some { when := .flip, effect := .dump { attrs := [.earth] } } }, series := ["Attribute Knight"] }

/-- 电蛇（Electric Snake）· 光属性 · 雷族 · 3 星 · 攻 800 / 守 900 · 效果怪兽 · 密码 11324436 · 诱发效果（被对方的效果从手卡丢弃去墓地时）

这张卡被对方的卡的效果从手卡丢弃去墓地时，从自己卡组抽2张卡。

When this card is discarded from your hand to the Graveyard by an effect of a card controlled by your opponent, draw 2 cards from your Deck. -/
def electricSnake : Card :=
  { name := "电蛇", kind := .monster { level := 3, atk := 800, dfn := 900, race := .thunder, attr := .light, trigger := some { when := (.discarded true true), effect := .draw 2 } } }

/-- 水灵使 艾莉娅（Eria the Water Charmer）· 水属性 · 魔法师族 · 3 星 · 攻 500 / 守 1500 · 效果怪兽 · 密码 74364659 · 诱发效果（反转）

①：这张卡反转的场合，以对方场上1只水属性怪兽为对象发动。这只怪兽表侧表示存在期间，得到作为对象的怪兽的控制权。

FLIP: Target 1 WATER monster your opponent controls; take control of that monster while this card is face-up on the field. -/
def eriaTheWaterCharmer : Card :=
  { name := "水灵使 艾莉娅", kind := .monster { level := 3, atk := 500, dfn := 1500, race := .spellcaster, attr := .water, trigger := some { when := .flip, effect := .control { attrs := [.water] } { how := .hold } } }, series := ["Charmer"] }

/-- 进化虫·圣诱蛇（Evoltile Najasho）· 炎属性 · 爬虫类族 · 2 星 · 攻 100 / 守 2000 · 效果怪兽 · 密码 88095331 · 诱发效果（场上的这张卡被解放时）

场上的这张卡被解放的场合，可以从卡组把1只名字带有「进化龙」的怪兽特殊召唤。

If this card on the field is Tributed: You can Special Summon 1 "Evolsaur" monster from your Deck. -/
def evoltileNajasho : Card :=
  { name := "进化虫·圣诱蛇", kind := .monster { level := 2, atk := 100, dfn := 2000, race := .reptile, attr := .fire, trigger := some { when := .tributed, effect := .summonCard .deck { series := some "Evolsaur" } none, optional := true } }, series := ["Evol", "Evoltile"] }

/-- 进化虫·半甲齿龟（Evoltile Odonto）· 炎属性 · 爬虫类族 · 2 星 · 攻 500 / 守 1200 · 效果怪兽 · 密码 28877602 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以从手卡把1只名字带有「进化龙」的怪兽特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 "Evolsaur" monster from your hand. -/
def evoltileOdonto : Card :=
  { name := "进化虫·半甲齿龟", kind := .monster { level := 2, atk := 500, dfn := 1200, race := .reptile, attr := .fire, trigger := some { when := (.summoned false), effect := .summonCard .hand { series := some "Evolsaur" } none, optional := true, canMiss := true } }, series := ["Evol", "Evoltile"] }

/-- 进化虫·西洛仙蜥（Evoltile Westlo）· 炎属性 · 爬虫类族 · 3 星 · 攻 700 / 守 1900 · 效果怪兽 · 密码 81873903 · 诱发效果（反转）

反转：从自己卡组把1只名字带有「进化龙」的怪兽特殊召唤。

FLIP: Special Summon 1 "Evolsaur" monster from your Deck. -/
def evoltileWestlo : Card :=
  { name := "进化虫·西洛仙蜥", kind := .monster { level := 3, atk := 700, dfn := 1900, race := .reptile, attr := .fire, trigger := some { when := .flip, effect := .summonCard .deck { series := some "Evolsaur" } none } }, series := ["Evol", "Evoltile"] }

/-- 地狱日珥（Firestorm Prominence）· 炎属性 · 爬虫类族 · 7 星 · 攻 2000 / 守 1500 · 效果怪兽 · 密码 13846680 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，场上表侧表示存在的炎属性怪兽以外的怪兽全部破坏。

When this card is destroyed by battle and sent to the Graveyard, destroy all face-down and non-FIRE monsters. -/
def firestormProminence : Card :=
  { name := "地狱日珥", kind := .monster { level := 7, atk := 2000, dfn := 1500, race := .reptile, attr := .fire, trigger := some { when := .battleDestroyed, effect := .destroyMonsters true true { faceDown := true, notAttrs := [.fire] } } }, series := ["Attribute Reptile"] }

/-- 炎狱恶魔（Flamvell Fiend）· 炎属性 · 恶魔族 · 5 星 · 攻 2100 / 守 1200 · 效果怪兽 · 密码 91711547 · 诱发效果（给与对方战斗伤害时）

这张卡给与对方基本分战斗伤害时，给与对方基本分自己墓地存在的炎族怪兽数量×200的数值的伤害。

When this card inflicts Battle Damage to your opponent, inflict 200 damage to your opponent for each Pyro-Type monster in your Graveyard. -/
def flamvellFiend : Card :=
  { name := "炎狱恶魔", kind := .monster { level := 5, atk := 2100, dfn := 1200, race := .fiend, attr := .fire, trigger := some { when := (.battleDamage false), effect := .tally 200 { myGrave := some { races := [.pyro] }, need := false } } }, series := ["Flamvell"] }

/-- 炎狱地狱犬（Flamvell Firedog）· 炎属性 · 兽族 · 4 星 · 攻 1900 / 守 200 · 效果怪兽 · 密码 23297235 · 诱发效果（战斗破坏对方怪兽送去墓地时）

①：这张卡战斗破坏对方怪兽送去墓地时才能发动。从卡组把「炎狱地狱犬」以外的1只守备力200以下的炎属性怪兽特殊召唤。

When this card destroys an opponent's monster by battle and sends it to the GY: You can Special Summon 1 FIRE monster with 200 or less DEF from your Deck, except "Flamvell Firedog". -/
def flamvellFiredog : Card :=
  { name := "炎狱地狱犬", kind := .monster { level := 4, atk := 1900, dfn := 200, race := .beast, attr := .fire, trigger := some { when := (.destroysByBattle true), effect := .summonCard .deck { attrs := [.fire], maxDef := some 200, except := ["炎狱地狱犬"] } none, optional := true, canMiss := true } }, series := ["Flamvell"] }

/-- 炎狱龙人（Flamvell Grunika）· 炎属性 · 龙族 · 4 星 · 攻 1700 / 守 200 · 效果怪兽 · 密码 77372241 · 诱发效果（战斗破坏对方怪兽送去墓地时）

这张卡战斗破坏怪兽送去墓地时，给与对方基本分破坏怪兽的等级×200的数值的伤害。

If this card destroys a monster by battle and sends it to the GY: Inflict damage to your opponent equal to the original Level of the destroyed monster x 200. -/
def flamvellGrunika : Card :=
  { name := "炎狱龙人", kind := .monster { level := 4, atk := 1700, dfn := 200, race := .dragon, attr := .fire, trigger := some { when := (.destroysByBattle true), effect := .foe (.level 200) false } }, series := ["Flamvell"] }

/-- 鲜花同调士（Fleur Synchron）· 光属性 · 机械族 · 2 星 · 攻 400 / 守 200 · 调整 · 效果怪兽 · 密码 19642774 · 诱发效果（作为同调素材送去墓地时）

①：这张卡作为同调素材送去墓地的场合才能发动。从手卡把1只2星以下的怪兽特殊召唤。

If this card is sent to the GY as Synchro Material: You can Special Summon 1 Level 2 or lower monster from your hand. -/
def fleurSynchron : Card :=
  { name := "鲜花同调士", kind := .monster { level := 2, atk := 400, dfn := 200, race := .machine, attr := .light, tuner := true, trigger := some { when := (.material .synchro {}), effect := .summonCard .hand { maxLevel := 2 } none, optional := true } }, series := ["Synchro", "Synchron", "Fleur"] }

/-- 蜻蜓（Flying Kamakiri #1）· 风属性 · 昆虫族 · 4 星 · 攻 1400 / 守 900 · 效果怪兽 · 密码 84834865 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从自己卡组把1只攻击力1500以下的风属性怪兽在自己场上表侧攻击表示特殊召唤。

When this card is destroyed by battle and sent to the GY: You can Special Summon 1 WIND monster with 1500 or less ATK from your Deck in Attack Position. -/
def flyingKamakiri1 : Card :=
  { name := "蜻蜓", kind := .monster { level := 4, atk := 1400, dfn := 900, race := .insect, attr := .wind, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { attrs := [.wind], maxAtk := some 1500 } (some .attack), optional := true, canMiss := true } }, series := ["Attribute Summoner"] }

/-- 长毛兽化石（Fossil Tusker）· 地属性 · 岩石族 · 4 星 · 攻 1800 / 守 0 · 效果怪兽 · 密码 17706537 · 诱发效果（战斗破坏对方怪兽送去墓地时）

这张卡战斗破坏对方怪兽送去墓地时，给与对方基本分400分伤害。

If this card destroys an opponent's monster by battle and sends it to the GY: Inflict 400 damage to your opponent. -/
def fossilTusker : Card :=
  { name := "长毛兽化石", kind := .monster { level := 4, atk := 1800, dfn := 0, race := .rock, attr := .earth, trigger := some { when := (.destroysByBattle true), effect := .damage 400 0 } } }

/-- 加把劲枪兵（Ganbara Lancer）· 光属性 · 战士族 · 5 星 · 攻 1000 / 守 2000 · 效果怪兽 · 密码 65758454 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以从自己的手卡·墓地选1只「加把劲枪兵」表侧守备表示特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 "Ganbara Lancer" from your hand or Graveyard in face-up Defense Position. -/
def ganbaraLancer : Card :=
  { name := "加把劲枪兵", kind := .monster { level := 5, atk := 1000, dfn := 2000, race := .warrior, attr := .light, trigger := some { when := (.summoned false), effect := .summonCard .handOrGrave { name := some "加把劲枪兵" } (some .defense), optional := true, canMiss := true } } }

/-- 宝石犰狳（Gem-Armadillo）· 地属性 · 岩石族 · 4 星 · 攻 1700 / 守 500 · 效果怪兽 · 密码 27004302 · 诱发效果（通常召唤成功时）

①：这张卡召唤时才能发动。从卡组把1只「宝石骑士」怪兽加入手卡。

When this card is Normal Summoned: You can add 1 "Gem-Knight" monster from your Deck to your hand. -/
def gemArmadillo : Card :=
  { name := "宝石犰狳", kind := .monster { level := 4, atk := 1700, dfn := 500, race := .rock, attr := .earth, trigger := some { when := (.summoned false), effect := .search { series := some "Gem-Knight" } false, optional := true, canMiss := true } }, series := ["Gem-"] }

/-- 宝石龟（Gem-Turtle）· 地属性 · 岩石族 · 4 星 · 攻 0 / 守 2000 · 效果怪兽 · 密码 64734090 · 诱发效果（反转）

反转：可以从自己卡组把1张「宝石骑士融合」加入手卡。

FLIP: You can add 1 "Gem-Knight Fusion" from your Deck to your hand. -/
def gemTurtle : Card :=
  { name := "宝石龟", kind := .monster { level := 4, atk := 0, dfn := 2000, race := .rock, attr := .earth, trigger := some { when := .flip, effect := .search { name := some "宝石骑士融合", sort := .spell none } false, optional := true } }, series := ["Gem-"] }

/-- 次世代军队（Genex Army）· 地属性 · 机械族 · 6 星 · 攻 2300 / 守 1300 · 效果怪兽 · 密码 93211836 · 诱发效果（把 `{ series := some "Genex" }` 怪兽解放作上级召唤成功时）

①：这张卡把「次世代」怪兽解放作上级召唤时，以对方场上1张卡为对象才能发动。那张对方的卡破坏。

When this card is Tribute Summoned by Tributing a "Genex" monster, you can destroy 1 card your opponent controls. -/
def genexArmy : Card :=
  { name := "次世代军队", kind := .monster { level := 6, atk := 2300, dfn := 1300, race := .machine, attr := .earth, trigger := some { when := (.raised { series := some "Genex" }), effect := .destroyCard { side := some .opp }, optional := true, canMiss := true } }, series := ["Genex"] }

/-- 次世代鼓风人（Genex Blastfan）· 风属性 · 魔法师族 · 4 星 · 攻 1600 / 守 1300 · 效果怪兽 · 密码 24432029 · 诱发效果（特殊召唤成功时）

①：这张卡特殊召唤时才能发动。从卡组把1只暗属性「次世代」怪兽加入手卡。

When this card is Special Summoned, you can add 1 DARK "Genex" monster from your Deck to your hand. -/
def genexBlastfan : Card :=
  { name := "次世代鼓风人", kind := .monster { level := 4, atk := 1600, dfn := 1300, race := .spellcaster, attr := .wind, trigger := some { when := (.spSummoned false false), effect := .search { attrs := [.dark], series := some "Genex" } false, optional := true, canMiss := true } }, series := ["Genex"] }

/-- 次世代搜索员（Genex Searcher）· 地属性 · 机械族 · 4 星 · 攻 1600 / 守 400 · 效果怪兽 · 密码 67483216 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地时才能发动。从卡组把1只攻击力1500以下的「次世代」怪兽攻击表示特殊召唤。

When this card is destroyed by battle and sent to the Graveyard, you can Special Summon 1 "Genex" monster with 1500 or less ATK from your Deck in face-up Attack Position. -/
def genexSearcher : Card :=
  { name := "次世代搜索员", kind := .monster { level := 4, atk := 1600, dfn := 400, race := .machine, attr := .earth, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { series := some "Genex", maxAtk := some 1500 } (some .attack), optional := true, canMiss := true } }, series := ["Genex"] }

/-- 月风魔（Getsu Fuhma）· 暗属性 · 战士族 · 4 星 · 攻 1700 / 守 1200 · 效果怪兽 · 密码 21887179 · 诱发效果（战斗的伤害步骤结束时，和表侧表示的 `{ races := [.fiend, .zombie] }` 怪兽战斗）

与这张卡进行战斗的恶魔族·不死族怪兽在伤害步骤终了时被破坏。

If this card battles a Fiend or Zombie-Type monster, destroy that monster at the end of the Damage Step. -/
def getsuFuhma : Card :=
  { name := "月风魔", kind := .monster { level := 4, atk := 1700, dfn := 1200, race := .warrior, attr := .dark, trigger := some { when := (.clash .stop none), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := (.foe [.attack, .defense] { races := [.fiend, .zombie] }) } } }

/-- 巨型病毒（Giant Germ）· 暗属性 · 恶魔族 · 2 星 · 攻 1000 / 守 100 · 效果怪兽 · 密码 95178994 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地的场合发动。给与对方500伤害。那之后，可以从卡组把「巨型病毒」任意数量攻击表示特殊召唤。

When this card is destroyed by battle and sent to the Graveyard: Inflict 500 damage to your opponent, then you can Special Summon any number of "Giant Germs" from your Deck in face-up Attack Position. -/
def giantGerm : Card :=
  { name := "巨型病毒", kind := .monster { level := 2, atk := 1000, dfn := 100, race := .fiend, attr := .dark, trigger := some { when := .battleDestroyed, effect := .swarm { f := { name := some "巨型病毒" }, pos := some .attack, opt := true, burn := 500 } } } }

/-- 巨大老鼠（Giant Rat）· 地属性 · 兽族 · 4 星 · 攻 1400 / 守 1450 · 效果怪兽 · 密码 97017120 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地时才能发动。从卡组把1只攻击力1500以下的地属性怪兽攻击表示特殊召唤。

When this card is destroyed by battle and sent to the GY: You can Special Summon 1 EARTH monster with 1500 or less ATK from your Deck in Attack Position. -/
def giantRat : Card :=
  { name := "巨大老鼠", kind := .monster { level := 4, atk := 1400, dfn := 1450, race := .beast, attr := .earth, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { attrs := [.earth], maxAtk := some 1500 } (some .attack), optional := true, canMiss := true } }, series := ["Attribute Summoner"] }

/-- 机关傀儡-小矮蛋（Gimmick Puppet Humpty Dumpty）· 暗属性 · 机械族 · 4 星 · 攻 0 / 守 100 · 效果怪兽 · 密码 8226374 · 诱发效果（通常召唤、特殊召唤成功时）

这个卡名的效果1回合只能使用1次。
①：这张卡召唤·特殊召唤成功时才能发动。从手卡把1只「机关傀儡」怪兽特殊召唤。

When this card is Normal or Special Summoned: You can Special Summon 1 "Gimmick Puppet" monster from your hand. You can only use this effect of "Gimmick Puppet Humpty Dumpty" once per turn. -/
def gimmickPuppetHumptyDumpty : Card :=
  { name := "机关傀儡-小矮蛋", kind := .monster { level := 4, atk := 0, dfn := 100, race := .machine, attr := .dark, trigger := some { when := (.spSummoned true false), effect := .summonCard .hand { series := some "Gimmick Puppet" } none, optional := true, once := true, canMiss := true } }, series := ["Gimmick Puppet", "Puppet"] }

/-- 机关傀儡-剪刀臂（Gimmick Puppet Scissor Arms）· 暗属性 · 机械族 · 4 星 · 攻 1200 / 守 600 · 效果怪兽 · 密码 29216967 · 诱发效果（通常召唤成功时）

①：这张卡召唤时才能发动。从卡组把1只「机关傀儡」怪兽送去墓地。

When this card is Normal Summoned: You can send 1 "Gimmick Puppet" monster from your Deck to the Graveyard. -/
def gimmickPuppetScissorArms : Card :=
  { name := "机关傀儡-剪刀臂", kind := .monster { level := 4, atk := 1200, dfn := 600, race := .machine, attr := .dark, trigger := some { when := (.summoned false), effect := .dump { series := some "Gimmick Puppet" }, optional := true, canMiss := true } }, series := ["Gimmick Puppet", "Puppet"] }

/-- 遗式深渊鲛（Gishki Abyss）· 水属性 · 鱼族 · 2 星 · 攻 800 / 守 500 · 效果怪兽 · 密码 67111213 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

①：这张卡召唤·反转召唤·特殊召唤成功时才能发动。从卡组把「遗式深渊鲛」以外的1只守备力1000以下的「遗式」怪兽加入手卡。

When this card is Summoned: You can add 1 "Gishki" monster with 1000 or less DEF from your Deck to your hand, except "Gishki Abyss". -/
def gishkiAbyss : Card :=
  { name := "遗式深渊鲛", kind := .monster { level := 2, atk := 800, dfn := 500, race := .fish, attr := .water, trigger := some { when := (.spSummoned true true), effect := .search { series := some "Gishki", maxDef := some 1000, except := ["遗式深渊鲛"] } false, optional := true, canMiss := true } }, series := ["Abyss-", "Gishki"] }

/-- 遗式术师·艾莉娅儿（Gishki Ariel）· 水属性 · 魔法师族 · 4 星 · 攻 1000 / 守 1800 · 效果怪兽 · 密码 92784374 · 诱发效果（反转）

反转：可以从卡组把1只名字带有「遗式」的怪兽加入手卡。

FLIP: You can add 1 "Gishki" monster from your Deck to your hand. -/
def gishkiAriel : Card :=
  { name := "遗式术师·艾莉娅儿", kind := .monster { level := 4, atk := 1000, dfn := 1800, race := .spellcaster, attr := .water, trigger := some { when := .flip, effect := .search { series := some "Gishki" } false, optional := true } }, series := ["Gishki"] }

/-- 遗式兽（Gishki Beast）· 水属性 · 兽族 · 4 星 · 攻 1500 / 守 1300 · 效果怪兽 · 密码 36227804 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以选择自己墓地存在的1只4星以下的名字带有「遗式」的怪兽表侧守备表示特殊召唤。

When this card is Normal Summoned: You can target 1 Level 4 or lower "Gishki" monster in your Graveyard; Special Summon that target in face-up Defense Position. -/
def gishkiBeast : Card :=
  { name := "遗式兽", kind := .monster { level := 4, atk := 1500, dfn := 1300, race := .beast, attr := .water, trigger := some { when := (.summoned false), effect := .reborn { series := some "Gishki", maxLevel := 4 } true, optional := true, canMiss := true } }, series := ["Gishki"] }

/-- 蟑螂宝宝（Gokipon）· 地属性 · 昆虫族 · 2 星 · 攻 800 / 守 800 · 效果怪兽 · 密码 14472500 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从卡组选择1只攻击力1500以下的昆虫族怪兽加入自己手卡。

When this card is destroyed by battle and sent to the GY: You can add 1 Insect monster with 1500 or less ATK from your Deck to your hand. -/
def gokipon : Card :=
  { name := "蟑螂宝宝", kind := .monster { level := 2, atk := 800, dfn := 800, race := .insect, attr := .earth, trigger := some { when := .battleDestroyed, effect := .search { races := [.insect], maxAtk := some 1500 } false, optional := true, canMiss := true } } }

/-- 地帝 格兰玛格（Granmarg the Rock Monarch）· 地属性 · 岩石族 · 6 星 · 攻 2400 / 守 1000 · 效果怪兽 · 密码 60229110 · 诱发效果（通常召唤成功时）

①：这张卡上级召唤成功的场合，以场上盖放的1张卡为对象发动。盖放的那张卡破坏。

If this card is Tribute Summoned: Target 1 Set card on the field; destroy that target. -/
def granmargTheRockMonarch : Card :=
  { name := "地帝 格兰玛格", kind := .monster { level := 6, atk := 2400, dfn := 1000, race := .rock, attr := .earth, trigger := some { when := (.summoned false), effect := .destroyCard { faceUp := false } } }, series := ["Monarch"] }

/-- 墓场蠕动者（Grave Squirmer）· 暗属性 · 恶魔族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 48343627 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地的场合，以场上1张卡为对象发动。那张卡破坏。

If this card is destroyed by battle and sent to the GY: Target 1 card on the field; destroy that target. -/
def graveSquirmer : Card :=
  { name := "墓场蠕动者", kind := .monster { level := 1, atk := 0, dfn := 0, race := .fiend, attr := .dark, trigger := some { when := .battleDestroyed, effect := .destroyCard {} } } }

/-- 守墓的咒术师（Gravekeeper's Curse）· 暗属性 · 魔法师族 · 3 星 · 攻 800 / 守 800 · 效果怪兽 · 密码 50712728 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

这张卡召唤·反转召唤·特殊召唤时，给与对方玩家基本分500分的伤害。

If this card is Summoned: Inflict 500 damage to your opponent. -/
def gravekeepersCurse : Card :=
  { name := "守墓的咒术师", kind := .monster { level := 3, atk := 800, dfn := 800, race := .spellcaster, attr := .dark, trigger := some { when := (.spSummoned true true), effect := .damage 500 0 } }, series := ["Gravekeeper's"] }

/-- 守墓的侦察者（Gravekeeper's Spy）· 暗属性 · 魔法师族 · 4 星 · 攻 1200 / 守 2000 · 效果怪兽 · 密码 24317029 · 诱发效果（反转）

反转：从自己的卡组中特殊召唤1张攻击力1500以下名称中带有「守墓」的怪兽卡。

FLIP: Special Summon 1 "Gravekeeper's" monster with 1500 or less ATK from your Deck. -/
def gravekeepersSpy : Card :=
  { name := "守墓的侦察者", kind := .monster { level := 4, atk := 1200, dfn := 2000, race := .spellcaster, attr := .dark, trigger := some { when := .flip, effect := .summonCard .deck { series := some "Gravekeeper's", maxAtk := some 1500 } none } }, series := ["Gravekeeper's"] }

/-- 重力球（Gravitic Orb）· 暗属性 · 恶魔族 · 3 星 · 攻 1100 / 守 700 · 效果怪兽 · 密码 29216198 · 诱发效果（反转）

反转：对方场上存在的表侧表示怪兽全部的表示形式改变。

FLIP: Change the battle positions of all face-up monsters your opponent controls. -/
def graviticOrb : Card :=
  { name := "重力球", kind := .monster { level := 3, atk := 1100, dfn := 700, race := .fiend, attr := .dark, trigger := some { when := .flip, effect := .positions false true { atk := true, dfn := true } } } }

/-- 绿色零件（Green Gadget）· 地属性 · 机械族 · 4 星 · 攻 1400 / 守 600 · 效果怪兽 · 密码 41172955 · 诱发效果（通常召唤、特殊召唤成功时）

①：这张卡召唤·特殊召唤成功时才能发动。从卡组把1只「红色零件」加入手卡。

When this card is Normal or Special Summoned: You can add 1 "Red Gadget" from your Deck to your hand. -/
def greenGadget : Card :=
  { name := "绿色零件", kind := .monster { level := 4, atk := 1400, dfn := 600, race := .machine, attr := .earth, trigger := some { when := (.spSummoned true false), effect := .search { name := some "红色零件" } false, optional := true, canMiss := true } }, series := ["Gadget"] }

/-- 玄武召唤士（Green Turtle Summoner）· 水属性 · 魔法师族 · 3 星 · 攻 400 / 守 1500 · 效果怪兽 · 密码 54747648 · 诱发效果（反转）

①：这张卡反转的场合，以对方场上1只怪兽为对象发动。那只怪兽破坏。

FLIP: Target 1 monster your opponent controls; destroy it. -/
def greenTurtleSummoner : Card :=
  { name := "玄武召唤士", kind := .monster { level := 3, atk := 400, dfn := 1500, race := .spellcaster, attr := .water, trigger := some { when := .flip, effect := .destroyMonster { side := some .opp, faceDown := true } } }, series := ["Summoner"] }

/-- 暗黑界的策士 格林（Gren, Tactician of Dark World）· 暗属性 · 恶魔族 · 2 星 · 攻 300 / 守 500 · 效果怪兽 · 密码 51232472 · 诱发效果（被效果丢弃去墓地时）

①：这张卡被效果从手卡丢弃去墓地的场合，以场上1张魔法·陷阱卡为对象发动。那张卡破坏。

If this card is discarded to the GY by card effect: Target 1 Spell/Trap on the field; destroy it. -/
def grenTacticianOfDarkWorld : Card :=
  { name := "暗黑界的策士 格林", kind := .monster { level := 2, atk := 300, dfn := 500, race := .fiend, attr := .dark, trigger := some { when := (.discarded true false), effect := .destroySpellTrap } }, series := ["Dark World"] }

/-- 守护天使 贞德（Guardian Angel Joan）· 光属性 · 天使族 · 7 星 · 攻 2800 / 守 2000 · 效果怪兽 · 密码 68007326 · 诱发效果（战斗破坏对方怪兽送去墓地时）

①：这张卡战斗破坏怪兽送去墓地的场合发动。自己基本分回复那只怪兽的原本攻击力的数值。

When this card destroys a monster by battle and sends it to the GY: Gain LP equal to that monster's original ATK in the GY. -/
def guardianAngelJoan : Card :=
  { name := "守护天使 贞德", kind := .monster { level := 7, atk := 2800, dfn := 2000, race := .fairy, attr := .light, trigger := some { when := (.destroysByBattle true), effect := .foe (.atk false) true } }, series := ["Guardian"] }

/-- 游击风筝（Guerilla Kite）· 炎属性 · 恶魔族 · 4 星 · 攻 1600 / 守 200 · 调整 · 效果怪兽 · 密码 54629413 · 诱发效果（从场上送去墓地时）

「游击风筝」的效果1回合只能使用1次。
①：这张卡从场上送去墓地的场合发动。给与对方500伤害。

If this card is sent from the field to the Graveyard: Inflict 500 damage to your opponent. You can only use this effect of "Guerilla Kite" once per turn. -/
def guerillaKite : Card :=
  { name := "游击风筝", kind := .monster { level := 4, atk := 1600, dfn := 200, race := .fiend, attr := .fire, tuner := true, trigger := some { when := .toGrave, effect := .damage 500 0, once := true } } }

/-- 天轮之葬送士（Guiding Light）· 光属性 · 天使族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 69865139 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时，以自己墓地1只光属性·1星怪兽为对象才能发动。那只光属性怪兽特殊召唤。

When this card is Normal Summoned: You can target 1 Level 1 LIGHT monster in your GY; Special Summon that target. -/
def guidingLight : Card :=
  { name := "天轮之葬送士", kind := .monster { level := 1, atk := 0, dfn := 0, race := .fairy, attr := .light, trigger := some { when := (.summoned false), effect := .reborn { attrs := [.light], minLevel := 1, maxLevel := 1 } false, optional := true, canMiss := true } } }

/-- 薰风鹫（Gusto Codor）· 风属性 · 鸟兽族 · 3 星 · 攻 1000 / 守 400 · 效果怪兽 · 密码 9897998 · 诱发效果（战斗破坏对方怪兽送去墓地时）

这张卡战斗破坏对方怪兽送去墓地时，可以从自己卡组把1只守备力1500以下的念动力族·风属性怪兽特殊召唤。

When this card destroys an opponent's monster by battle and sends it to the Graveyard: You can Special Summon 1 WIND Psychic-Type monster with 1500 or less DEF from your Deck. -/
def gustoCodor : Card :=
  { name := "薰风鹫", kind := .monster { level := 3, atk := 1000, dfn := 400, race := .wingedBeast, attr := .wind, trigger := some { when := (.destroysByBattle true), effect := .summonCard .deck { attrs := [.wind], races := [.psychic], maxDef := some 1500 } none, optional := true, canMiss := true } }, series := ["Gusto"] }

/-- 薰风鹏（Gusto Gulldo）· 风属性 · 鸟兽族 · 3 星 · 攻 500 / 守 500 · 调整 · 效果怪兽 · 密码 65277087 · 诱发效果（从场上送去墓地时）

这张卡从场上送去墓地时，可以从自己卡组把1只2星以下的名字带有「薰风」的怪兽特殊召唤。

When this card is sent from the field to the Graveyard: You can Special Summon 1 Level 2 or lower "Gusto" monster from your Deck. -/
def gustoGulldo : Card :=
  { name := "薰风鹏", kind := .monster { level := 3, atk := 500, dfn := 500, race := .wingedBeast, attr := .wind, tuner := true, trigger := some { when := .toGrave, effect := .summonCard .deck { series := some "Gusto", maxLevel := 2 } none, optional := true, canMiss := true } }, series := ["Gusto"] }

/-- 薰风松鼠（Gusto Squirro）· 风属性 · 雷族 · 2 星 · 攻 0 / 守 1800 · 调整 · 效果怪兽 · 密码 336369 · 诱发效果（被卡的效果破坏送去墓地时）

这张卡被卡的效果破坏送去墓地时，可以从自己卡组把1只5星以上的名字带有「薰风」的怪兽特殊召唤。

When this card is destroyed by a card effect and sent to the Graveyard: You can Special Summon 1 Level 5 or higher "Gusto" monster from your Deck. -/
def gustoSquirro : Card :=
  { name := "薰风松鼠", kind := .monster { level := 2, atk := 0, dfn := 1800, race := .thunder, attr := .wind, tuner := true, trigger := some { when := (.destroyed true false), effect := .summonCard .deck { series := some "Gusto", minLevel := 5 } none, optional := true, canMiss := true } }, series := ["Gusto"] }

/-- 纹章兽 巴西利斯克（Heraldic Beast Basilisk）· 地属性 · 兽族 · 4 星 · 攻 1000 / 守 1400 · 效果怪兽 · 密码 56921677 · 诱发效果（战斗的伤害计算后，和怪兽战斗）

这张卡和对方怪兽进行战斗的伤害计算后，那只对方怪兽破坏。

After damage calculation: Destroy any opponent's monster that battles this card. -/
def heraldicBeastBasilisk : Card :=
  { name := "纹章兽 巴西利斯克", kind := .monster { level := 4, atk := 1000, dfn := 1400, race := .beast, attr := .earth, trigger := some { when := (.clash .after none), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := (.foe [.attack, .defense, .faceDown] { faceDown := true }) } }, series := ["Heraldic", "Heraldic Beast"] }

/-- 英雄小子（Hero Kid）· 地属性 · 战士族 · 2 星 · 攻 300 / 守 600 · 效果怪兽 · 密码 32679370 · 诱发效果（特殊召唤成功时）

这张卡特殊召唤成功时，可以从卡组特殊召唤任意数量的「英雄小子」。

When this card is Special Summoned: You can Special Summon any number of "Hero Kid"(s) from your Deck. -/
def heroKid : Card :=
  { name := "英雄小子", kind := .monster { level := 2, atk := 300, dfn := 600, race := .warrior, attr := .earth, trigger := some { when := (.spSummoned false false), effect := .swarm { f := { name := some "英雄小子" } }, optional := true, canMiss := true } } }

/-- 火灵使 希塔（Hiita the Fire Charmer）· 炎属性 · 魔法师族 · 3 星 · 攻 500 / 守 1500 · 效果怪兽 · 密码 759393 · 诱发效果（反转）

①：这张卡反转的场合，以对方场上1只炎属性怪兽为对象发动。这只怪兽表侧表示存在期间，得到作为对象的怪兽的控制权。

FLIP: Target 1 FIRE monster your opponent controls; take control of that monster while this card is face-up on the field. -/
def hiitaTheFireCharmer : Card :=
  { name := "火灵使 希塔", kind := .monster { level := 3, atk := 500, dfn := 1500, race := .spellcaster, attr := .fire, trigger := some { when := .flip, effect := .control { attrs := [.fire] } { how := .hold } } }, series := ["Charmer"] }

/-- 共鸣虫（Howling Insect）· 地属性 · 昆虫族 · 3 星 · 攻 1200 / 守 1300 · 效果怪兽 · 密码 93107608 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从卡组选择1只攻击力1500以下的昆虫族怪兽特殊召唤到自己场上。之后卡组洗切。

When this card is destroyed by battle and sent to the GY: You can Special Summon 1 Insect monster with 1500 or less ATK from your Deck. -/
def howlingInsect : Card :=
  { name := "共鸣虫", kind := .monster { level := 3, atk := 1200, dfn := 1300, race := .insect, attr := .earth, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { races := [.insect], maxAtk := some 1500 } none, optional := true, canMiss := true } } }

/-- 氢素龙（Hydrogeddon）· 水属性 · 恐龙族 · 4 星 · 攻 1600 / 守 1000 · 效果怪兽 · 密码 22587018 · 诱发效果（战斗破坏对方怪兽送去墓地时）

①：这张卡战斗破坏对方怪兽送去墓地时才能发动。从卡组把1只「氢素龙」特殊召唤。

When this card destroys an opponent's monster by battle and sends it to the GY: You can Special Summon 1 "Hydrogeddon" from your Deck. -/
def hydrogeddon : Card :=
  { name := "氢素龙", kind := .monster { level := 4, atk := 1600, dfn := 1000, race := .dinosaur, attr := .water, trigger := some { when := (.destroysByBattle true), effect := .summonCard .deck { name := some "氢素龙" } none, optional := true, canMiss := true } } }

/-- 魔装战士 水龟（Hydrotortoise, the Empowered Warrior）· 水属性 · 战士族 · 3 星 · 攻 1400 / 守 900 · 效果怪兽 · 密码 82176812 · 诱发效果（反转）

①：这张卡反转的场合，以对方场上1张魔法·陷阱卡为对象发动。那张卡破坏。

FLIP: Target 1 Spell/Trap Card your opponent controls; destroy it. -/
def hydrotortoiseTheEmpoweredWarrior : Card :=
  { name := "魔装战士 水龟", kind := .monster { level := 3, atk := 1400, dfn := 900, race := .warrior, attr := .water, trigger := some { when := .flip, effect := .destroyCard { monsters := false, side := some .opp } } }, series := ["Empower", "Empowered Warrior"] }

/-- 鬣狗（Hyena）· 地属性 · 兽族 · 3 星 · 攻 1000 / 守 300 · 效果怪兽 · 密码 22873798 · 诱发效果（被战斗破坏送去墓地时）

这张卡因战斗送去墓地时，可以把卡组的「鬣狗」特殊召唤到场上。之后卡组洗切。

When this card is destroyed by battle and sent to the Graveyard: You can Special Summon any number of "Hyenas" from your Deck. -/
def hyena : Card :=
  { name := "鬣狗", kind := .monster { level := 3, atk := 1000, dfn := 300, race := .beast, attr := .earth, trigger := some { when := .battleDestroyed, effect := .swarm { f := { name := some "鬣狗" } }, optional := true, canMiss := true } } }

/-- 高超同调士（Hyper Synchron）· 光属性 · 机械族 · 4 星 · 攻 1600 / 守 800 · 调整 · 效果怪兽 · 密码 40348946 · 诱发效果（作为 `{ races := [.dragon] }` 怪兽的同调素材送去墓地时）

这张卡被龙族怪兽的同调召唤使用送去墓地的场合，这张卡为同调素材的同调怪兽的攻击力上升800，结束阶段时从游戏中除外。

If this card is sent to the Graveyard for the Synchro Summon of a Dragon-Type monster: That monster gains 800 ATK, also banish that face-up monster during the End Phase. -/
def hyperSynchron : Card :=
  { name := "高超同调士", kind := .monster { level := 4, atk := 1600, dfn := 800, race := .machine, attr := .light, tuner := true, trigger := some { when := (.material .synchro { races := [.dragon] }), effect := .grow { n := 800, mat := true } } }, series := ["Synchro", "Synchron"] }

/-- 古代鲨 超巨齿鲨（Hyper-Ancient Shark Megalodon）· 水属性 · 鱼族 · 8 星 · 攻 2900 / 守 1300 · 效果怪兽 · 密码 10532969 · 诱发效果（给与对方战斗伤害时）

这张卡给与对方基本分战斗伤害时，可以选择对方场上1只怪兽破坏。

When this card inflicts battle damage to your opponent: You can target 1 monster your opponent controls; destroy that target. -/
def hyperAncientSharkMegalodon : Card :=
  { name := "古代鲨 超巨齿鲨", kind := .monster { level := 8, atk := 2900, dfn := 1300, race := .fish, attr := .water, trigger := some { when := (.battleDamage false), effect := .destroyMonster { side := some .opp, faceDown := true }, optional := true, canMiss := true } }, series := ["Shark"] }

/-- 王座侵略者（Invader of the Throne）· 地属性 · 战士族 · 4 星 · 攻 1350 / 守 1700 · 效果怪兽 · 密码 3056267 · 诱发效果（反转，不在战斗阶段）

反转：选择对方场上存在的1只怪兽，那只怪兽和这张卡的控制权交换。这个效果在战斗阶段不能发动。

FLIP: Target 1 monster your opponent controls; switch control of it with this card. This effect cannot be activated during the Battle Phase. -/
def invaderOfTheThrone : Card :=
  { name := "王座侵略者", kind := .monster { level := 4, atk := 1350, dfn := 1700, race := .warrior, attr := .earth, trigger := some { when := .flip, effect := .swapSelf, cond := .noBattle } }, series := ["Recolored counterpart"] }

/-- 虹蜥（Ipiria）· 地属性 · 爬虫类族 · 2 星 · 攻 500 / 守 500 · 效果怪兽 · 密码 70744296 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

这个卡名的效果1回合只能使用1次。
①：这张卡召唤·反转召唤·特殊召唤成功的场合发动。自己从卡组抽1张。

If this card is Summoned: Draw 1 card. You can only use this effect of "Ipiria" once per turn. -/
def ipiria : Card :=
  { name := "虹蜥", kind := .monster { level := 2, atk := 500, dfn := 500, race := .reptile, attr := .earth, trigger := some { when := (.spSummoned true true), effect := .draw 1, once := true } } }

/-- 名工 虎铁（Iron Blacksmith Kotetsu）· 炎属性 · 兽战士族 · 2 星 · 攻 500 / 守 500 · 效果怪兽 · 密码 73431236 · 诱发效果（反转）

①：这张卡反转的场合发动。从卡组把1张装备魔法卡加入手卡。

FLIP: Add 1 Equip Spell from your Deck to your hand. -/
def ironBlacksmithKotetsu : Card :=
  { name := "名工 虎铁", kind := .monster { level := 2, atk := 500, dfn := 500, race := .beastWarrior, attr := .fire, trigger := some { when := .flip, effect := .search { sort := .spell (some .equip) } false } } }

/-- 外界异物（Jowls of Dark Demise）· 水属性 · 恶魔族 · 2 星 · 攻 200 / 守 100 · 效果怪兽 · 密码 5257687 · 诱发效果（反转）

反转：在回合结束前得到对方场上1只怪兽的控制权。得到控制权的那只怪兽攻击的场合，可以直接攻击对方玩家。

FLIP: Target 1 monster your opponent controls; gain control of it (until the End Phase), and if you do, it can attack your opponent directly this turn. -/
def jowlsOfDarkDemise : Card :=
  { name := "外界异物", kind := .monster { level := 2, atk := 200, dfn := 100, race := .fiend, attr := .water, trigger := some { when := .flip, effect := .control { faceDown := true } { how := .direct } } } }

/-- 废品同调士（Junk Synchron）· 暗属性 · 战士族 · 3 星 · 攻 1300 / 守 500 · 调整 · 效果怪兽 · 密码 63977008 · 诱发效果（通常召唤成功时）

①：这张卡召唤时，以自己墓地1只2星以下的怪兽为对象才能发动。那只怪兽守备表示特殊召唤。这个效果特殊召唤的怪兽的效果无效化。

When this card is Normal Summoned: You can target 1 Level 2 or lower monster in your GY; Special Summon that target in Defense Position, but negate its effects. -/
def junkSynchron : Card :=
  { name := "废品同调士", kind := .monster { level := 3, atk := 1300, dfn := 500, race := .warrior, attr := .dark, tuner := true, trigger := some { when := (.summoned false), effect := .reborn { maxLevel := 2 } true true, optional := true, canMiss := true } }, series := ["Junk", "Synchro", "Synchron"] }

/-- KA-2 死亡钳（KA-2 Des Scissors）· 暗属性 · 机械族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 52768103 · 诱发效果（战斗破坏对方怪兽送去墓地时）

这张卡战斗破坏怪兽并将其送去墓地时，对对方基本分造成数值等同于被破坏怪兽等级×500点的伤害。

When this card destroys a monster and sends it to the Graveyard as a result of battle, inflict damage to your opponent's Life Points equal to the Level of the destroyed monster x 500 points. -/
def kA2DesScissors : Card :=
  { name := "KA-2 死亡钳", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .machine, attr := .dark, trigger := some { when := (.destroysByBattle true), effect := .foe (.level 500) false } } }

/-- 暗黑界的刺客 卡其（Kahkki, Guerilla of Dark World）· 暗属性 · 恶魔族 · 2 星 · 攻 300 / 守 500 · 效果怪兽 · 密码 25847467 · 诱发效果（被效果丢弃去墓地时）

①：这张卡被效果从手卡丢弃去墓地的场合，以场上1只怪兽为对象发动。那只怪兽破坏。

If this card is discarded to the GY by card effect: Target 1 monster on the field; destroy it. -/
def kahkkiGuerillaOfDarkWorld : Card :=
  { name := "暗黑界的刺客 卡其", kind := .monster { level := 2, atk := 300, dfn := 500, race := .fiend, attr := .dark, trigger := some { when := (.discarded true false), effect := .destroyMonster { faceDown := true } } }, series := ["Dark World"] }

/-- 袋鼠冠军（Kangaroo Champ）· 地属性 · 兽族 · 4 星 · 攻 800 / 守 700 · 效果怪兽 · 密码 95789089 · 诱发效果（战斗的伤害步骤结束时，和怪兽战斗）

与这张卡进行战斗的怪兽，战斗伤害计算后变为守备表示。

A monster that battles with this card is changed to Defense Position after damage calculation. -/
def kangarooChamp : Card :=
  { name := "袋鼠冠军", kind := .monster { level := 4, atk := 800, dfn := 700, race := .beast, attr := .earth, trigger := some { when := (.clash .stop none), effect := .tireFoe, cond := (.foe [.attack, .defense, .faceDown] { faceDown := true }) } }, series := ["Kangaroo"] }

/-- 机巧蜘蛛（Karakuri Spider）· 地属性 · 机械族 · 2 星 · 攻 400 / 守 500 · 效果怪兽 · 密码 45688586 · 诱发效果（攻击的伤害计算后，和表侧表示的 `{ attrs := [.dark] }` 怪兽战斗）

这张卡攻击的怪兽是暗属性的场合，那只怪兽破坏，伤害的计算适用。

If this card attacks a DARK monster, destroy the attack target after damage calculation. -/
def karakuriSpider : Card :=
  { name := "机巧蜘蛛", kind := .monster { level := 2, atk := 400, dfn := 500, race := .machine, attr := .earth, trigger := some { when := (.clash .after (some true)), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := (.foe [.attack, .defense] { attrs := [.dark] }) } }, series := ["Karakuri"] }

/-- 钥匙鼠（Key Mouse）· 地属性 · 兽族 · 1 星 · 攻 100 / 守 100 · 调整 · 效果怪兽 · 密码 135598 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从自己卡组把1只3星以下的兽族怪兽加入手卡。

When this card is destroyed by battle and sent to the Graveyard, you can add 1 Level 3 or lower Beast-Type monster from your Deck to your hand. -/
def keyMouse : Card :=
  { name := "钥匙鼠", kind := .monster { level := 1, atk := 100, dfn := 100, race := .beast, attr := .earth, tuner := true, trigger := some { when := .battleDestroyed, effect := .search { races := [.beast], maxLevel := 3 } false, optional := true, canMiss := true } } }

/-- 国王骑士（King's Knight）· 光属性 · 战士族 · 4 星 · 攻 1600 / 守 1400 · 效果怪兽 · 密码 64788463 · 诱发效果（通常召唤成功时，自己场上有表侧表示的「王后骑士」）

①：自己场上有「王后骑士」存在，这张卡召唤成功时才能发动。从卡组把1只「卫兵骑士」特殊召唤。

When this card is Normal Summoned while you control "Queen's Knight": You can Special Summon 1 "Jack's Knight" from your Deck. -/
def kingsKnight : Card :=
  { name := "国王骑士", kind := .monster { level := 4, atk := 1600, dfn := 1400, race := .warrior, attr := .light, trigger := some { when := (.summoned false), effect := .summonCard .deck { name := some "卫兵骑士" } none, optional := true, canMiss := true, cond := (.control { name := some "王后骑士" }) } }, series := ["Three Musketeers of Face Cards"] }

/-- 调试瓢虫女郎（Lady Debug）· 光属性 · 电子界族 · 4 星 · 攻 1700 / 守 1400 · 效果怪兽 · 密码 16188701 · 诱发效果（通常召唤、特殊召唤成功时）

这个卡名的效果1回合只能使用1次。
①：这张卡召唤·特殊召唤的场合才能发动。从卡组把1只3星以下的电子界族怪兽加入手卡。

If this card is Normal or Special Summoned: You can add 1 Level 3 or lower Cyberse monster from your Deck to your hand. You can only use this effect of "Lady Debug" once per turn. -/
def ladyDebug : Card :=
  { name := "调试瓢虫女郎", kind := .monster { level := 4, atk := 1700, dfn := 1400, race := .cyberse, attr := .light, trigger := some { when := (.spSummoned true false), effect := .search { races := [.cyberse], maxLevel := 3 } false, optional := true, once := true } } }

/-- 熔岩炎树海的妖女（Laval Forest Sprite）· 炎属性 · 炎族 · 2 星 · 攻 300 / 守 200 · 调整 · 效果怪兽 · 密码 15169262 · 诱发效果（从场上送去墓地时）

这张卡从场上送去墓地时，自己场上表侧表示存在的名字带有「熔岩」的怪兽的攻击力直到结束阶段时上升自己墓地存在的名字带有「熔岩」的怪兽数量×200的数值。

When this card is sent from the field to the Graveyard: All face-up "Laval" monsters you currently control gain 200 ATK for each "Laval" monster in your Graveyard, until the End Phase. -/
def lavalForestSprite : Card :=
  { name := "熔岩炎树海的妖女", kind := .monster { level := 2, atk := 300, dfn := 200, race := .pyro, attr := .fire, tuner := true, trigger := some { when := .toGrave, effect := .raise { f := { series := some "Laval" }, n := 200, per := some { myGrave := some { series := some "Laval" }, need := false } } } }, series := ["Laval"] }

/-- 锁猫（Lock Cat）· 地属性 · 兽族 · 3 星 · 攻 1200 / 守 1000 · 效果怪兽 · 密码 52346240 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以选择自己墓地存在的1只1星的兽族怪兽表侧守备表示特殊召唤。这个效果特殊召唤的怪兽的效果无效化。

When this card is Normal Summoned, you can select 1 Level 1 Beast-Type monster in your Graveyard and Special Summon it in face-up Defense Position. Its effects are negated. -/
def lockCat : Card :=
  { name := "锁猫", kind := .monster { level := 3, atk := 1200, dfn := 1000, race := .beast, attr := .earth, trigger := some { when := (.summoned false), effect := .reborn { races := [.beast], minLevel := 1, maxLevel := 1 } true true, optional := true, canMiss := true } } }

/-- 光灵使 莱娜（Lyna the Light Charmer）· 光属性 · 魔法师族 · 3 星 · 攻 500 / 守 1500 · 效果怪兽 · 密码 73318863 · 诱发效果（反转）

①：这张卡反转的场合，以对方场上1只光属性怪兽为对象发动。这只怪兽表侧表示存在期间，得到那只怪兽的控制权。

FLIP: Take control of 1 LIGHT monster your opponent controls, while this card is face-up on the field. -/
def lynaTheLightCharmer : Card :=
  { name := "光灵使 莱娜", kind := .monster { level := 3, atk := 500, dfn := 1500, race := .spellcaster, attr := .light, trigger := some { when := .flip, effect := .control { attrs := [.light] } { how := .hold } } }, series := ["Charmer"] }

/-- 机甲卫兵（Machina Defender）· 地属性 · 机械族 · 4 星 · 攻 1200 / 守 1800 · 效果怪兽 · 密码 96384007 · 诱发效果（反转）

①：这张卡反转的场合发动。从卡组把1只「督战官 科文顿」加入手卡。

FLIP: Add 1 "Commander Covington" from your Deck to your hand. -/
def machinaDefender : Card :=
  { name := "机甲卫兵", kind := .monster { level := 4, atk := 1200, dfn := 1800, race := .machine, attr := .earth, trigger := some { when := .flip, effect := .search { name := some "督战官 科文顿" } false } }, series := ["Machina"] }

/-- 机甲士兵（Machina Soldier）· 地属性 · 机械族 · 4 星 · 攻 1600 / 守 1500 · 效果怪兽 · 密码 60999392 · 诱发效果（通常召唤成功时，自己场上没有别的怪兽）

①：自己场上没有其他怪兽存在，这张卡召唤成功时才能发动。从手卡把「机甲士兵」以外的1只「机甲」怪兽特殊召唤。

When this card is Normal Summoned while you control no other monsters: You can Special Summon 1 "Machina" monster from your hand, except "Machina Soldier". -/
def machinaSoldier : Card :=
  { name := "机甲士兵", kind := .monster { level := 4, atk := 1600, dfn := 1500, race := .machine, attr := .earth, trigger := some { when := (.summoned false), effect := .summonCard .hand { series := some "Machina", except := ["机甲士兵"] } none, optional := true, canMiss := true, cond := .alone } }, series := ["Machina"] }

/-- 炎龙（Magna Drago）· 炎属性 · 龙族 · 2 星 · 攻 1400 / 守 600 · 调整 · 效果怪兽 · 密码 36750412 · 诱发效果（给与对方战斗伤害时）

①：这张卡给与对方战斗伤害的场合发动。这张卡的攻击力上升200。

If this card inflicts battle damage to your opponent: It gains 200 ATK. -/
def magnaDrago : Card :=
  { name := "炎龙", kind := .monster { level := 2, atk := 1400, dfn := 600, race := .dragon, attr := .fire, tuner := true, trigger := some { when := (.battleDamage false), effect := .grow { n := 200 } } } }

/-- 电磁蚊（Magnetic Mosquito）· 光属性 · 昆虫族 · 3 星 · 攻 300 / 守 1000 · 效果怪兽 · 密码 50074522 · 诱发效果（反转）

反转：场上表侧表示存在的机械族怪兽全部破坏。

FLIP: Destroy all Machine monsters on the field. -/
def magneticMosquito : Card :=
  { name := "电磁蚊", kind := .monster { level := 3, atk := 300, dfn := 1000, race := .insect, attr := .light, trigger := some { when := .flip, effect := .destroyMonsters true true { races := [.machine] } } } }

/-- 光神机-闪空（Majestic Mech - Senku）· 光属性 · 天使族 · 4 星 · 攻 1000 / 守 500 · 效果怪兽 · 密码 32918479 · 诱发效果（直接攻击给与对方战斗伤害时） · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡直接攻击给与对方基本分战斗伤害时，从自己卡组抽1张卡。这张卡在召唤·反转召唤·特殊召唤的回合的结束阶段时，这张卡送去墓地。

When this card inflicts Battle Damage to your opponent by a direct attack: Draw 1 card. During the End Phase of the turn this card was Summoned: Send it to the Graveyard. -/
def majesticMechSenku : Card :=
  { name := "光神机-闪空", kind := .monster { level := 4, atk := 1000, dfn := 500, race := .fairy, attr := .light, trigger := some { when := (.battleDamage true), effect := .draw 1 } }, series := ["Majestic Mech"] }

/-- 食恶餐刀鬼（Malicevorous Knife）· 暗属性 · 恶魔族 · 2 星 · 攻 600 / 守 100 · 效果怪兽 · 密码 98780137 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以从自己墓地选择「食恶餐刀鬼」以外的1只名字带有「食恶」的怪兽特殊召唤。

When this card is Normal Summoned: You can target 1 "Malicevorous" monster in your Graveyard except "Malicevorous Knife"; Special Summon that target. -/
def malicevorousKnife : Card :=
  { name := "食恶餐刀鬼", kind := .monster { level := 2, atk := 600, dfn := 100, race := .fiend, attr := .dark, trigger := some { when := (.summoned false), effect := .reborn { series := some "Malicevorous", except := ["食恶餐刀鬼"] } false, optional := true, canMiss := true } }, series := ["Malicevorous"] }

/-- 食人虫（Man-Eater Bug）· 地属性 · 昆虫族 · 2 星 · 攻 450 / 守 600 · 效果怪兽 · 密码 54652250 · 诱发效果（反转）

①：这张卡反转的场合，以场上1只怪兽为对象发动。那只怪兽破坏。

FLIP: Target 1 monster on the field; destroy it. -/
def manEaterBug : Card :=
  { name := "食人虫", kind := .monster { level := 2, atk := 450, dfn := 600, race := .insect, attr := .earth, trigger := some { when := .flip, effect := .destroyMonster { faceDown := true } } }, series := ["Man-Eater Bug"] }

/-- 假面龙（Masked Dragon）· 炎属性 · 龙族 · 3 星 · 攻 1400 / 守 1100 · 效果怪兽 · 密码 39191307 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地时才能发动。从卡组把1只攻击力1500以下的龙族怪兽特殊召唤。

When this card is destroyed by battle and sent to the Graveyard: You can Special Summon 1 Dragon-Type monster with 1500 or less ATK from your Deck. -/
def maskedDragon : Card :=
  { name := "假面龙", kind := .monster { level := 3, atk := 1400, dfn := 1100, race := .dragon, attr := .fire, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { races := [.dragon], maxAtk := some 1500 } none, optional := true, canMiss := true } } }

/-- 假面魔道士（Masked Sorcerer）· 暗属性 · 魔法师族 · 4 星 · 攻 900 / 守 1400 · 效果怪兽 · 密码 10189126 · 诱发效果（给与对方战斗伤害时）

这张卡造成对方玩家基本分伤害的时候，自己抽1张卡。

When this card inflicts Battle Damage to your opponent's Life Points, draw 1 card from your Deck. -/
def maskedSorcerer : Card :=
  { name := "假面魔道士", kind := .monster { level := 4, atk := 900, dfn := 1400, race := .spellcaster, attr := .dark, trigger := some { when := (.battleDamage false), effect := .draw 1 } } }

/-- 水精鳞-深渊琳德（Mermail Abysslinde）· 水属性 · 水族 · 3 星 · 攻 1500 / 守 1200 · 效果怪兽 · 密码 23899727 · 诱发效果（场上被破坏送去墓地时）

场上的这张卡被破坏送去墓地的场合，可以从卡组把「水精鳞-深渊琳德」以外的1只名字带有「水精鳞」的怪兽特殊召唤。「水精鳞-深渊琳德」的效果1回合只能使用1次。

If this card on the field is destroyed and sent to the GY: You can Special Summon 1 "Mermail" monster from your Deck, except "Mermail Abysslinde". You can only use this effect of "Mermail Abysslinde" once per turn. -/
def mermailAbysslinde : Card :=
  { name := "水精鳞-深渊琳德", kind := .monster { level := 3, atk := 1500, dfn := 1200, race := .aqua, attr := .water, trigger := some { when := (.destroyed false true), effect := .summonCard .deck { series := some "Mermail", except := ["水精鳞-深渊琳德"] } none, optional := true, once := true } }, series := ["Abyss-", "Mermail"] }

/-- 千年蝎（Millennium Scorpion）· 地属性 · 昆虫族 · 5 星 · 攻 2000 / 守 1800 · 效果怪兽 · 密码 82482194 · 诱发效果（战斗破坏对方怪兽送去墓地时）

每次这张卡战斗破坏对方场上1只怪兽送去墓地的场合，这张卡攻击力上升500。

Each time this card destroys 1 monster on your opponent's side of the field by battle and sends it to the Graveyard, this card gains 500 ATK. -/
def millenniumScorpion : Card :=
  { name := "千年蝎", kind := .monster { level := 5, atk := 2000, dfn := 1800, race := .insect, attr := .earth, trigger := some { when := (.destroysByBattle true), effect := .grow { n := 500 } } }, series := ["Millennium", "Mireniamu"] }

/-- 伊比（Minar）· 地属性 · 昆虫族 · 3 星 · 攻 850 / 守 750 · 效果怪兽 · 密码 32539892 · 诱发效果（被对方的效果从手卡丢弃去墓地时）

这张卡被对方的卡的效果从手卡丢弃去墓地时，给与对方基本分1000分伤害。

When this card is discarded directly from your hand to the Graveyard by an effect of a card controlled by your opponent, inflict 1000 points of damage to your opponent's Life Points. -/
def minar : Card :=
  { name := "伊比", kind := .monster { level := 3, atk := 850, dfn := 750, race := .insect, attr := .earth, trigger := some { when := (.discarded true true), effect := .damage 1000 0 } } }

/-- 地雷石人（Mine Golem）· 地属性 · 岩石族 · 3 星 · 攻 1000 / 守 1900 · 效果怪兽 · 密码 76321376 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，给与对方基本分500分伤害。

When this card is destroyed by battle and sent to the Graveyard, inflict 500 damage to your opponent. -/
def mineGolem : Card :=
  { name := "地雷石人", kind := .monster { level := 3, atk := 1000, dfn := 1900, race := .rock, attr := .earth, trigger := some { when := .battleDestroyed, effect := .damage 500 0 } } }

/-- 冰帝 美比乌斯（Mobius the Frost Monarch）· 水属性 · 水族 · 6 星 · 攻 2400 / 守 1000 · 效果怪兽 · 密码 4929256 · 诱发效果（通常召唤成功时）

①：这张卡上级召唤成功时，以场上最多2张魔法·陷阱卡为对象才能发动。那些卡破坏。

When this card is Tribute Summoned: You can target up to 2 Spells/Traps on the field; destroy those targets. -/
def mobiusTheFrostMonarch : Card :=
  { name := "冰帝 美比乌斯", kind := .monster { level := 6, atk := 2400, dfn := 1000, race := .aqua, attr := .water, trigger := some { when := (.summoned false), effect := .destroyCards [{ monsters := false }, { monsters := false }] true, optional := true, canMiss := true } }, series := ["Monarch"] }

/-- 月光蝶（Moonlit Papillon）· 光属性 · 昆虫族 · 4 星 · 攻 1200 / 守 1600 · 效果怪兽 · 密码 16366944 · 诱发效果（从场上送去墓地时）

这张卡从场上送去墓地时，可以从卡组把1只4星以下的名字带有「幻蝶刺客」的怪兽特殊召唤。

When this card is sent from the field to the Graveyard: You can Special Summon 1 Level 4 or lower "Butterspy" monster from your Deck. -/
def moonlitPapillon : Card :=
  { name := "月光蝶", kind := .monster { level := 4, atk := 1200, dfn := 1600, race := .insect, attr := .light, trigger := some { when := .toGrave, effect := .summonCard .deck { series := some "Butterspy", maxLevel := 4 } none, optional := true, canMiss := true } } }

/-- 变形壶（Morphing Jar）· 地属性 · 岩石族 · 2 星 · 攻 700 / 守 600 · 效果怪兽 · 密码 33508719 · 诱发效果（反转）

①：这张卡反转的场合发动。有手卡的玩家把那些手卡全部丢弃。双方从卡组抽5张。

FLIP: Both players discard as many cards as possible from their hands, then each player draws 5 cards. -/
def morphingJar : Card :=
  { name := "变形壶", kind := .monster { level := 2, atk := 700, dfn := 600, race := .rock, attr := .earth, trigger := some { when := .flip, effect := .handReset (some 5) } }, series := ["Jar", "Recolored counterpart"] }

/-- 母灰熊（Mother Grizzly）· 水属性 · 兽战士族 · 4 星 · 攻 1400 / 守 1000 · 效果怪兽 · 密码 57839750 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地时才能发动。从卡组把1只攻击力1500以下的水属性怪兽攻击表示特殊召唤。

When this card is destroyed by battle and sent to the GY: You can Special Summon 1 WATER monster with 1500 or less ATK from your Deck, in Attack Position. -/
def motherGrizzly : Card :=
  { name := "母灰熊", kind := .monster { level := 4, atk := 1400, dfn := 1000, race := .beastWarrior, attr := .water, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { attrs := [.water], maxAtk := some 1500 } (some .attack), optional := true, canMiss := true } }, series := ["Attribute Summoner"] }

/-- 怒气冲冲的队长（Motivating Captain）· 地属性 · 战士族 · 1 星 · 攻 400 / 守 1200 · 效果怪兽 · 密码 18837926 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时，以自己墓地1只4星以下的怪兽为对象才能发动。那只怪兽守备表示特殊召唤。这个效果特殊召唤的怪兽的效果无效化。

When this card is Normal Summoned: You can target 1 Level 4 or lower monster in your GY; Special Summon it in Defense Position, but it has its effects negated. -/
def motivatingCaptain : Card :=
  { name := "怒气冲冲的队长", kind := .monster { level := 1, atk := 400, dfn := 1200, race := .warrior, attr := .earth, trigger := some { when := (.summoned false), effect := .reborn { maxLevel := 4 } true true, optional := true, canMiss := true } }, series := ["Captain"] }

/-- 杀人马铃薯（Mystic Potato）· 暗属性 · 植物族 · 4 星 · 攻 1400 / 守 1100 · 效果怪兽 · 密码 97534104 · 诱发效果（场上被卡的效果破坏送去墓地时）

①：场上的这张卡被效果破坏送去墓地的场合才能发动。除「杀人马铃薯」外的1只攻击力1500以下的暗属性怪兽从卡组攻击表示特殊召唤。

If this card on the field is destroyed by card effect and sent to the GY: You can Special Summon 1 DARK monster with 1500 or less ATK from your Deck in Attack Position, except "Mystic Potato". -/
def mysticPotato : Card :=
  { name := "杀人马铃薯", kind := .monster { level := 4, atk := 1400, dfn := 1100, race := .plant, attr := .dark, trigger := some { when := (.destroyed true true), effect := .summonCard .deck { attrs := [.dark], maxAtk := some 1500, except := ["杀人马铃薯"] } (some .attack), optional := true } } }

/-- 谜之剑士 LV2（Mystic Swordsman LV2）· 地属性 · 战士族 · 2 星 · 攻 900 / 守 0 · 效果怪兽 · 密码 47507260 · 诱发效果（攻击的伤害步骤开始时，攻击对象是里侧守备表示的怪兽） · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

攻击里侧守备表示怪兽的场合，不进行伤害计算，那只怪兽以里侧守备表示的状态直接破坏。这张卡战斗破坏怪兽的回合的结束阶段，可以把这张卡送去墓地，从手卡·卡组特殊召唤1只「谜之剑士 LV4」

At the start of the Damage Step, if this card attacked a face-down Defense Position monster: Destroy that monster. During the End Phase, if this card destroyed a monster by battle this turn: You can send this face-up card to the Graveyard; Special Summon 1 "Mystic Swordsman LV4" from your hand or Deck. -/
def mysticSwordsmanLV2 : Card :=
  { name := "谜之剑士 LV2", kind := .monster { level := 2, atk := 900, dfn := 0, race := .warrior, attr := .earth, trigger := some { when := (.clash .start (some true)), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := (.foe [.faceDown] { faceDown := true }) } }, series := ["Mystic Swordsman", "LV"] }

/-- 杀人番茄（Mystic Tomato）· 暗属性 · 植物族 · 4 星 · 攻 1400 / 守 1100 · 效果怪兽 · 密码 83011277 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地时才能发动。从卡组把1只攻击力1500以下的暗属性怪兽攻击表示特殊召唤。

When this card is destroyed by battle and sent to the GY: You can Special Summon 1 DARK monster with 1500 or less ATK from your Deck in Attack Position. -/
def mysticTomato : Card :=
  { name := "杀人番茄", kind := .monster { level := 4, atk := 1400, dfn := 1100, race := .plant, attr := .dark, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { attrs := [.dark], maxAtk := some 1500 } (some .attack), optional := true, canMiss := true } }, series := ["Attribute Summoner"] }

/-- 纳米破坏者（Nanobreaker）· 地属性 · 机械族 · 4 星 · 攻 1600 / 守 1800 · 效果怪兽 · 密码 70948327 · 诱发效果（攻击的伤害步骤开始时，攻击对象是表侧表示的 3 星以下的怪兽）

这张卡攻击3星以下的表侧表示怪兽的场合，不进行伤害计算把那只怪兽直接破坏。

If this card attacks a face-up Level 3 or lower monster, destroy the monster immediately with this card's effect without applying damage calculation. -/
def nanobreaker : Card :=
  { name := "纳米破坏者", kind := .monster { level := 4, atk := 1600, dfn := 1800, race := .machine, attr := .earth, trigger := some { when := (.clash .start (some true)), effect := .destroyFoe [.attack, .defense] { minLevel := 1, maxLevel := 3 }, cond := (.foe [.attack, .defense] { minLevel := 1, maxLevel := 3 }) } } }

/-- 自然壁（Naturia Cliff）· 地属性 · 岩石族 · 4 星 · 攻 1500 / 守 1000 · 效果怪兽 · 密码 33866130 · 诱发效果（从场上送去墓地时）

这张卡从场上送去墓地时，可以从自己卡组把1只4星以下的名字带有「自然」的怪兽在自己场上表侧攻击表示特殊召唤。

When this card is sent from the field to the GY: You can Special Summon 1 Level 4 or lower "Naturia" monster from your Deck in Attack Position. -/
def naturiaCliff : Card :=
  { name := "自然壁", kind := .monster { level := 4, atk := 1500, dfn := 1000, race := .rock, attr := .earth, trigger := some { when := .toGrave, effect := .summonCard .deck { series := some "Naturia", maxLevel := 4 } (some .attack), optional := true, canMiss := true } }, series := ["Naturia"] }

/-- 自然南瓜（Naturia Pumpkin）· 地属性 · 植物族 · 4 星 · 攻 1400 / 守 800 · 效果怪兽 · 密码 96653775 · 诱发效果（通常召唤成功时，对方场上有怪兽）

对方场上有怪兽存在的场合这张卡召唤成功时，可以从手卡把1只名字带有「自然」的怪兽特殊召唤。

When this card is Normal Summoned while your opponent controls a monster: You can Special Summon 1 "Naturia" monster from your hand. -/
def naturiaPumpkin : Card :=
  { name := "自然南瓜", kind := .monster { level := 4, atk := 1400, dfn := 800, race := .plant, attr := .earth, trigger := some { when := (.summoned false), effect := .summonCard .hand { series := some "Naturia" } none, optional := true, canMiss := true, cond := .oppHas } }, series := ["Naturia"] }

/-- 死之花（Necro Fleur）· 暗属性 · 植物族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 99000151 · 诱发效果（被卡的效果破坏送去墓地时）

①：这张卡被效果破坏送去墓地的场合才能发动。从卡组把1只「时花之魔女」特殊召唤。

If this card is destroyed by card effect and sent to the GY: You can Special Summon 1 "Sorciere de Fleur" from your Deck. -/
def necroFleur : Card :=
  { name := "死之花", kind := .monster { level := 1, atk := 0, dfn := 0, race := .plant, attr := .dark, trigger := some { when := (.destroyed true false), effect := .summonCard .deck { name := some "时花之魔女" } none, optional := true } }, series := ["Fleur"] }

/-- 钢针螯（Needle Burrower）· 暗属性 · 机械族 · 5 星 · 攻 1700 / 守 1700 · 效果怪兽 · 密码 98162242 · 诱发效果（战斗破坏对方怪兽送去墓地时）

这张卡战斗破坏怪兽并将其送去墓地时，对对方基本分造成数值等同于被破坏怪兽等级×500点的伤害。

When this card destroys a monster and sends it to the Graveyard as a result of battle, inflict damage to your opponent's Life Points equal to the Level of the destroyed monster x 500 points. -/
def needleBurrower : Card :=
  { name := "钢针螯", kind := .monster { level := 5, atk := 1700, dfn := 1700, race := .machine, attr := .dark, trigger := some { when := (.destroysByBattle true), effect := .foe (.level 500) false } } }

/-- 针虫（Needle Worm）· 地属性 · 昆虫族 · 2 星 · 攻 750 / 守 600 · 效果怪兽 · 密码 81843628 · 诱发效果（反转）

反转：对方卡组最上面的5张卡送去墓地。

FLIP: Send the top 5 cards of your opponent's Deck to the GY. -/
def needleWorm : Card :=
  { name := "针虫", kind := .monster { level := 2, atk := 750, dfn := 600, race := .insect, attr := .earth, trigger := some { when := .flip, effect := .mill 0 5 } }, series := ["Recolored counterpart", "Worm"] }

/-- 阴间领路人（Newdoria）· 暗属性 · 恶魔族 · 4 星 · 攻 1200 / 守 800 · 效果怪兽 · 密码 4335645 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地的场合，以场上1只怪兽为对象发动。那只怪兽破坏。

If this card is destroyed by battle and sent to the GY: Target 1 monster on the field; destroy that target. -/
def newdoria : Card :=
  { name := "阴间领路人", kind := .monster { level := 4, atk := 1200, dfn := 800, race := .fiend, attr := .dark, trigger := some { when := .battleDestroyed, effect := .destroyMonster { faceDown := true } } } }

/-- 夜尽巫师（Night's End Sorcerer）· 暗属性 · 魔法师族 · 2 星 · 攻 1300 / 守 400 · 调整 · 效果怪兽 · 密码 36107810 · 诱发效果（特殊召唤成功时）

①：这张卡特殊召唤成功时，以对方墓地最多2张卡为对象才能发动。那些卡除外。

When this card is Special Summoned: You can target up to 2 cards in your opponent's GY; banish them. -/
def nightsEndSorcerer : Card :=
  { name := "夜尽巫师", kind := .monster { level := 2, atk := 1300, dfn := 400, race := .spellcaster, attr := .dark, tuner := true, trigger := some { when := (.spSummoned false false), effect := .banishGraves { sort := .any } 2, optional := true, canMiss := true } } }

/-- 迅捷河狸（Nimble Beaver）· 水属性 · 兽族 · 2 星 · 攻 400 / 守 100 · 效果怪兽 · 密码 68353324 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从自己的卡组·墓地选1只3星以下的「迅捷」怪兽特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 Level 3 or lower "Nimble" monster from your Deck or GY. -/
def nimbleBeaver : Card :=
  { name := "迅捷河狸", kind := .monster { level := 2, atk := 400, dfn := 100, race := .beast, attr := .water, trigger := some { when := (.summoned false), effect := .summonCard .deckOrGrave { series := some "Nimble", maxLevel := 3 } none, optional := true, canMiss := true } }, series := ["Nimble"] }

/-- 迅捷鼯鼠（Nimble Momonga）· 地属性 · 兽族 · 2 星 · 攻 1000 / 守 100 · 效果怪兽 · 密码 22567609 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，自己回复1000基本分。并且可以再从卡组把「迅捷鼯鼠」任意数量里侧守备表示特殊召唤。

If this card is destroyed by battle and sent to the GY: Gain 1000 LP, then you can Special Summon any number of "Nimble Momonga" from your Deck in face-down Defense Position. -/
def nimbleMomonga : Card :=
  { name := "迅捷鼯鼠", kind := .monster { level := 2, atk := 1000, dfn := 100, race := .beast, attr := .earth, trigger := some { when := .battleDestroyed, effect := .swarm { f := { name := some "迅捷鼯鼠" }, pos := some .faceDown, opt := true, heal := 1000 } } }, series := ["Nimble"] }

/-- 忍者头领 佐助（Ninja Grandmaster Sasuke）· 光属性 · 战士族 · 4 星 · 攻 1800 / 守 1000 · 效果怪兽 · 密码 4041838 · 诱发效果（攻击的伤害步骤开始时，攻击对象是表侧守备表示的怪兽）

这张卡攻击表侧守备表示的怪兽的场合，不进入伤害计算，那只怪兽直接破坏。

At the start of the Damage Step, if this card attacks a face-up Defense Position monster: Destroy that monster. -/
def ninjaGrandmasterSasuke : Card :=
  { name := "忍者头领 佐助", kind := .monster { level := 4, atk := 1800, dfn := 1000, race := .warrior, attr := .light, trigger := some { when := (.clash .start (some true)), effect := .destroyFoe [.defense, .faceDown] { faceDown := true }, cond := (.foe [.defense] {}) } }, series := ["Ninja"] }

/-- 氮素同调士（Nitro Synchron）· 炎属性 · 机械族 · 2 星 · 攻 300 / 守 100 · 调整 · 效果怪兽 · 密码 96182448 · 诱发效果（作为 `{ series := some "Nitro" }` 怪兽的同调素材送去墓地时）

这张卡被名字带有「氮素」的同调怪兽的同调召唤使用送去墓地的场合，从自己卡组抽1张卡。

If this card is sent to the Graveyard for the Synchro Summon of a "Nitro" Synchro Monster: Draw 1 card. -/
def nitroSynchron : Card :=
  { name := "氮素同调士", kind := .monster { level := 2, atk := 300, dfn := 100, race := .machine, attr := .fire, tuner := true, trigger := some { when := (.material .synchro { series := some "Nitro" }), effect := .draw 1 } }, series := ["Nitro", "Synchro", "Synchron"] }

/-- 异色眼龙（Odd-Eyes Dragon）· 暗属性 · 龙族 · 7 星 · 攻 2500 / 守 2000 · 效果怪兽 · 密码 53025096 · 诱发效果（战斗破坏对方怪兽送去墓地时）

①：这张卡战斗破坏对方怪兽送去墓地的场合发动。给与对方那只怪兽的原本攻击力一半数值的伤害。

If this card destroys an opponent's monster by battle and sends it to the Graveyard: Inflict damage to your opponent equal to half the original ATK of that monster in the Graveyard. -/
def oddEyesDragon : Card :=
  { name := "异色眼龙", kind := .monster { level := 7, atk := 2500, dfn := 2000, race := .dragon, attr := .dark, trigger := some { when := (.destroysByBattle true), effect := .foe (.atk true) false } }, series := ["-Eyes Dragon", "Odd-Eyes"] }

/-- 执着的老魔术师（Old Vindictive Magician）· 暗属性 · 魔法师族 · 2 星 · 攻 450 / 守 600 · 效果怪兽 · 密码 45141844 · 诱发效果（反转）

①：这张卡反转的场合，以对方场上1只怪兽为对象发动。那只对方怪兽破坏。

FLIP: Target 1 monster your opponent controls; destroy that target. -/
def oldVindictiveMagician : Card :=
  { name := "执着的老魔术师", kind := .monster { level := 2, atk := 450, dfn := 600, race := .spellcaster, attr := .dark, trigger := some { when := .flip, effect := .destroyMonster { side := some .opp, faceDown := true } } }, series := ["Magician"] }

/-- 娱乐伙伴 助手驴（Performapal Friendonkey）· 地属性 · 兽族 · 3 星 · 攻 1600 / 守 600 · 效果怪兽 · 密码 96606246 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从自己的手卡·墓地选1只4星以下的「娱乐伙伴」怪兽特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 Level 4 or lower "Performapal" monster from your hand or Graveyard. -/
def performapalFriendonkey : Card :=
  { name := "娱乐伙伴 助手驴", kind := .monster { level := 3, atk := 1600, dfn := 600, race := .beast, attr := .earth, trigger := some { when := (.summoned false), effect := .summonCard .handOrGrave { series := some "Performapal", maxLevel := 4 } none, optional := true, canMiss := true } }, series := ["Performapal"] }

/-- 小翼龙（Petiteranodon）· 地属性 · 恐龙族 · 2 星 · 攻 500 / 守 500 · 效果怪兽 · 密码 82946847 · 诱发效果（被卡的效果破坏送去墓地时）

①：这张卡被效果破坏送去墓地的场合发动。从卡组把1只4星以上的恐龙族怪兽特殊召唤。这个效果特殊召唤的怪兽在这个回合不能攻击。

If this card is destroyed by card effect and sent to the GY: Special Summon 1 Level 4 or higher Dinosaur monster from your Deck, but it cannot attack this turn. -/
def petiteranodon : Card :=
  { name := "小翼龙", kind := .monster { level := 2, atk := 500, dfn := 500, race := .dinosaur, attr := .earth, trigger := some { when := (.destroyed true false), effect := .summonCard { fromDeck := true, limit := .noAttack } { races := [.dinosaur], minLevel := 4 } none } } }

/-- 幻影魔术士（Phantom Magician）· 暗属性 · 魔法师族 · 3 星 · 攻 600 / 守 700 · 效果怪兽 · 密码 24103628 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从自己卡组把1只攻击力1000以下的名字带有「英雄」的怪兽表侧守备表示特殊召唤。

When this card is destroyed by battle and sent to the Graveyard: You can Special Summon 1 "HERO" monster with 1000 or less ATK from your Deck in face-up Defense Position. -/
def phantomMagician : Card :=
  { name := "幻影魔术士", kind := .monster { level := 3, atk := 600, dfn := 700, race := .spellcaster, attr := .dark, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { series := some "HERO", maxAtk := some 1000 } (some .defense), optional := true, canMiss := true } } }

/-- 光子帝王（Photon Caesar）· 光属性 · 战士族 · 8 星 · 攻 2000 / 守 2800 · 效果怪兽 · 密码 13492423 · 诱发效果（通常召唤、反转召唤成功时）

这张卡召唤·反转召唤成功时，可以从自己的手卡·卡组把1只「光子帝王」特殊召唤。

When this card is Normal or Flip Summoned: You can Special Summon 1 "Photon Caesar" from your hand or Deck. -/
def photonCaesar : Card :=
  { name := "光子帝王", kind := .monster { level := 8, atk := 2000, dfn := 2800, race := .warrior, attr := .light, trigger := some { when := (.summoned true), effect := .summonCard .handOrDeck { name := some "光子帝王" } none, optional := true, canMiss := true } }, series := ["Photon"] }

/-- 光子翼龙（Photon Wyvern）· 光属性 · 龙族 · 7 星 · 攻 2500 / 守 2000 · 效果怪兽 · 密码 55758589 · 诱发效果（通常召唤、反转召唤成功时）

①：这张卡召唤·反转召唤成功的场合发动。对方场上盖放的卡全部破坏。

When this card is Normal or Flip Summoned: Destroy all Set cards your opponent controls. -/
def photonWyvern : Card :=
  { name := "光子翼龙", kind := .monster { level := 7, atk := 2500, dfn := 2000, race := .dragon, attr := .light, trigger := some { when := (.summoned true), effect := .sweep { mine := false, monsters := true, faceUp := false } } }, series := ["Photon"] }

/-- 剧毒木乃伊（Poison Mummy）· 地属性 · 不死族 · 4 星 · 攻 1000 / 守 1800 · 效果怪兽 · 密码 43716289 · 诱发效果（反转）

反转：给与对方500基本分伤害。

FLIP: Inflict 500 damage to your opponent. -/
def poisonMummy : Card :=
  { name := "剧毒木乃伊", kind := .monster { level := 4, atk := 1000, dfn := 1800, race := .zombie, attr := .earth, trigger := some { when := .flip, effect := .damage 500 0 } } }

/-- 袖珍龙（Poki Draco）· 炎属性 · 龙族 · 3 星 · 攻 200 / 守 100 · 效果怪兽 · 密码 8175346 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以从自己卡组把1只「袖珍龙」加入手卡。

When this card is Normal Summoned: You can add 1 "Poki Draco" from your Deck to your hand. -/
def pokiDraco : Card :=
  { name := "袖珍龙", kind := .monster { level := 3, atk := 200, dfn := 100, race := .dragon, attr := .fire, trigger := some { when := (.summoned false), effect := .search { name := some "袖珍龙" } false, optional := true, canMiss := true } } }

/-- 剑之女王（Princess of Tsurugi）· 风属性 · 战士族 · 3 星 · 攻 900 / 守 700 · 效果怪兽 · 密码 51371017 · 诱发效果（反转）

反转：对方场上每存在1张魔法·陷阱，对方受到500分的伤害。

FLIP: Inflict 500 points of damage to your opponent's Life Points for each Spell and Trap Card on your opponent's side of the field. -/
def princessOfTsurugi : Card :=
  { name := "剑之女王", kind := .monster { level := 3, atk := 900, dfn := 700, race := .warrior, attr := .wind, trigger := some { when := .flip, effect := .tally 500 { oppSpellTraps := true, need := false } } } }

/-- 念力王牌机师（Psychic Ace）· 暗属性 · 念动力族 · 2 星 · 攻 1000 / 守 0 · 效果怪兽 · 密码 84453939 · 诱发效果（场上的这张卡被解放时）

①：怪兽区域的这张卡被解放的场合，以场上1张卡为对象才能发动。那张卡破坏。

If this card in the Monster Zone is Tributed: You can target 1 card on the field; destroy it. -/
def psychicAce : Card :=
  { name := "念力王牌机师", kind := .monster { level := 2, atk := 1000, dfn := 0, race := .psychic, attr := .dark, trigger := some { when := .tributed, effect := .destroyCard {}, optional := true } } }

/-- 念力帝皇（Psychic Emperor）· 光属性 · 念动力族 · 6 星 · 攻 2400 / 守 1000 · 效果怪兽 · 密码 77600660 · 诱发效果（通常召唤、特殊召唤成功时）

这张卡召唤·特殊召唤成功时，自己墓地存在的念动力族怪兽每有1只，自己回复500基本分。

When this card is Normal or Special Summoned, gain 500 Life Points for each Psychic-Type monster in your Graveyard. -/
def psychicEmperor : Card :=
  { name := "念力帝皇", kind := .monster { level := 6, atk := 2400, dfn := 1000, race := .psychic, attr := .light, trigger := some { when := (.spSummoned true false), effect := .tally 500 { myGrave := some { races := [.psychic] }, need := false } true } } }

/-- 金字塔龟（Pyramid Turtle）· 地属性 · 不死族 · 4 星 · 攻 1200 / 守 1400 · 效果怪兽 · 密码 77044671 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地时才能发动。从卡组把1只守备力2000以下的不死族怪兽特殊召唤。

When this card is destroyed by battle and sent to the GY: You can Special Summon 1 Zombie monster with 2000 or less DEF from your Deck. -/
def pyramidTurtle : Card :=
  { name := "金字塔龟", kind := .monster { level := 4, atk := 1200, dfn := 1400, race := .zombie, attr := .earth, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { races := [.zombie], maxDef := some 2000 } none, optional := true, canMiss := true } } }

/-- 速攻扳手骑士（Quick-Span Knight）· 地属性 · 机械族 · 3 星 · 攻 1000 / 守 800 · 调整 · 效果怪兽 · 密码 11287364 · 诱发效果（作为同调素材送去墓地时）

这张卡被同调怪兽的同调召唤使用送去墓地的场合，对方场上表侧表示存在的1只怪兽的攻击力下降500。

If this card is sent to the Graveyard for a Synchro Summon: Target 1 face-up monster your opponent controls; that target loses 500 ATK. -/
def quickSpanKnight : Card :=
  { name := "速攻扳手骑士", kind := .monster { level := 3, atk := 1000, dfn := 800, race := .machine, attr := .earth, tuner := true, trigger := some { when := (.material .synchro {}), effect := .pump { f := { side := some .opp }, up := false, n := 500 } } } }

/-- 真次世代破碎机（R-Genex Crusher）· 地属性 · 机械族 · 2 星 · 攻 800 / 守 800 · 效果怪兽 · 密码 65149697 · 诱发效果（通常召唤成功时）

①：这张卡召唤时才能发动。从卡组把1只4星「真次世代」怪兽加入手卡。

When this card is Normal Summoned, you can add 1 Level 4 "R-Genex" monster from your Deck to your hand. -/
def rGenexCrusher : Card :=
  { name := "真次世代破碎机", kind := .monster { level := 2, atk := 800, dfn := 800, race := .machine, attr := .earth, trigger := some { when := (.summoned false), effect := .search { series := some "R-Genex", minLevel := 4, maxLevel := 4 } false, optional := true, canMiss := true } }, series := ["Genex", "R-Genex"] }

/-- 真次世代锅炉人（R-Genex Magma）· 炎属性 · 炎族 · 3 星 · 攻 1000 / 守 200 · 效果怪兽 · 密码 1533292 · 诱发效果（通常召唤成功时）

①：这张卡召唤时才能发动。从卡组把1只2星「真次世代」怪兽加入手卡。

When this card is Normal Summoned, you can add 1 Level 2 "R-Genex" monster from your Deck to your hand. -/
def rGenexMagma : Card :=
  { name := "真次世代锅炉人", kind := .monster { level := 3, atk := 1000, dfn := 200, race := .pyro, attr := .fire, trigger := some { when := (.summoned false), effect := .search { series := some "R-Genex", minLevel := 2, maxLevel := 2 } false, optional := true, canMiss := true } }, series := ["Genex", "R-Genex"] }

/-- 真次世代协调员（R-Genex Overseer）· 暗属性 · 魔法师族 · 2 星 · 攻 200 / 守 100 · 调整 · 效果怪兽 · 密码 32744558 · 诱发效果（通常召唤、特殊召唤成功时）

①：这张卡召唤·特殊召唤时才能发动。从手卡把1只3星以下的「次世代」怪兽特殊召唤。

When this card is Normal or Special Summoned, you can Special Summon 1 Level 3 or lower "Genex" monster from your hand. -/
def rGenexOverseer : Card :=
  { name := "真次世代协调员", kind := .monster { level := 2, atk := 200, dfn := 100, race := .spellcaster, attr := .dark, tuner := true, trigger := some { when := (.spSummoned true false), effect := .summonCard .hand { series := some "Genex", maxLevel := 3 } none, optional := true, canMiss := true } }, series := ["Genex", "R-Genex"] }

/-- 真次世代涡轮人（R-Genex Turbo）· 风属性 · 机械族 · 4 星 · 攻 1500 / 守 1300 · 效果怪兽 · 密码 6256844 · 诱发效果（通常召唤成功时）

①：这张卡召唤时才能发动。从卡组把1只1星「次世代」怪兽加入手卡。

When this card is Normal Summoned, you can add 1 Level 1 "Genex" monster from your Deck to your hand. -/
def rGenexTurbo : Card :=
  { name := "真次世代涡轮人", kind := .monster { level := 4, atk := 1500, dfn := 1300, race := .machine, attr := .wind, trigger := some { when := (.summoned false), effect := .search { series := some "Genex", minLevel := 1, maxLevel := 1 } false, optional := true, canMiss := true } }, series := ["Genex", "R-Genex"] }

/-- 光明之灵（Radiant Spirit）· 光属性 · 爬虫类族 · 7 星 · 攻 2000 / 守 1500 · 效果怪兽 · 密码 12624008 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，场上表侧表示存在的光属性怪兽以外的怪兽全部破坏。

When this card is destroyed by battle and sent to the Graveyard, destroy all face-down and non-LIGHT monsters. -/
def radiantSpirit : Card :=
  { name := "光明之灵", kind := .monster { level := 7, atk := 2000, dfn := 1500, race := .reptile, attr := .light, trigger := some { when := .battleDestroyed, effect := .destroyMonsters true true { faceDown := true, notAttrs := [.light] } } }, series := ["Attribute Reptile"] }

/-- 幻惑之大花草（Rafflesia Seduction）· 地属性 · 植物族 · 2 星 · 攻 300 / 守 900 · 效果怪兽 · 密码 31440542 · 诱发效果（反转）

反转：直到回合结束前，得到对方场上的1只表侧表示的怪兽的控制权。

FLIP: Take control of 1 face-up monster on your opponent's side of the field until the end of this turn. -/
def rafflesiaSeduction : Card :=
  { name := "幻惑之大花草", kind := .monster { level := 2, atk := 300, dfn := 900, race := .plant, attr := .earth, trigger := some { when := .flip, effect := .control {} } } }

/-- 狂怒大地（Raging Earth）· 地属性 · 爬虫类族 · 7 星 · 攻 2000 / 守 1500 · 效果怪兽 · 密码 50957346 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，场上表侧表示存在的地属性怪兽以外的怪兽全部破坏。

When this card is destroyed by battle and sent to the Graveyard, destroy all face-down and non-EARTH monsters. -/
def ragingEarth : Card :=
  { name := "狂怒大地", kind := .monster { level := 7, atk := 2000, dfn := 1500, race := .reptile, attr := .earth, trigger := some { when := .battleDestroyed, effect := .destroyMonsters true true { faceDown := true, notAttrs := [.earth] } } }, series := ["Attribute Reptile"] }

/-- 雷-鸣（Rai-Mei）· 光属性 · 雷族 · 3 星 · 攻 1400 / 守 1200 · 效果怪兽 · 密码 63223467 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从自己卡组把1只2星以下的光属性怪兽加入手卡。

When this card is destroyed by battle and sent to the Graveyard, you can add 1 Level 2 or lower LIGHT monster from your Deck to your hand. -/
def raiMei : Card :=
  { name := "雷-鸣", kind := .monster { level := 3, atk := 1400, dfn := 1200, race := .thunder, attr := .light, trigger := some { when := .battleDestroyed, effect := .search { attrs := [.light], maxLevel := 2 } false, optional := true, canMiss := true } } }

/-- 剃刀蜥蜴（Razor Lizard）· 地属性 · 爬虫类族 · 3 星 · 攻 1500 / 守 300 · 效果怪兽 · 密码 18372968 · 诱发效果（攻击的伤害步骤开始时，攻击对象是里侧守备表示的怪兽，自己场上有别的表侧表示的 `{ races := [.reptile] }` 怪兽）

只要自己场上有这张卡以外的爬虫类族怪兽表侧表示存在，这张卡攻击里侧守备表示怪兽的场合，不进行伤害计算以里侧守备表示的状态把那只怪兽破坏。

While you control another Reptile-Type monster, if this card attacks a face-down Defense Position monster, destroy the monster immediately with this card's effect without flipping it face-up or applying damage calculation. -/
def razorLizard : Card :=
  { name := "剃刀蜥蜴", kind := .monster { level := 3, atk := 1500, dfn := 300, race := .reptile, attr := .earth, trigger := some { when := (.clash .start (some true)), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := (.and (.foe [.faceDown] { faceDown := true }) (.ally { races := [.reptile] })) } } }

/-- 红色零件（Red Gadget）· 地属性 · 机械族 · 4 星 · 攻 1300 / 守 1500 · 效果怪兽 · 密码 86445415 · 诱发效果（通常召唤、特殊召唤成功时）

①：这张卡召唤·特殊召唤成功时才能发动。从卡组把1只「黄色零件」加入手卡。

When this card is Normal or Special Summoned: You can add 1 "Yellow Gadget" from your Deck to your hand. -/
def redGadget : Card :=
  { name := "红色零件", kind := .monster { level := 4, atk := 1300, dfn := 1500, race := .machine, attr := .earth, trigger := some { when := (.spSummoned true false), effect := .search { name := some "黄色零件" } false, optional := true, canMiss := true } }, series := ["Gadget"] }

/-- 朱雀召唤士（Red Sparrow Summoner）· 炎属性 · 魔法师族 · 4 星 · 攻 1600 / 守 1300 · 效果怪兽 · 密码 81354330 · 诱发效果（被对方攻击的怪兽战斗破坏送去墓地时）

①：这张卡被对方怪兽的攻击破坏送去墓地时才能发动。从卡组把1只攻击力1500以下的战士族怪兽攻击表示特殊召唤。

When this card you control is destroyed by battle with an opponent's attacking monster and sent to your Graveyard: You can Special Summon 1 Warrior-Type monster with 1500 or less ATK from your Deck in Attack Position. -/
def redSparrowSummoner : Card :=
  { name := "朱雀召唤士", kind := .monster { level := 4, atk := 1600, dfn := 1300, race := .spellcaster, attr := .fire, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { races := [.warrior], maxAtk := some 1500 } (some .attack), optional := true, canMiss := true, cond := .attacked } }, series := ["Summoner"] }

/-- 爬虫妖蛇（Reptilianne Viper）· 暗属性 · 爬虫类族 · 2 星 · 攻 0 / 守 0 · 调整 · 效果怪兽 · 密码 42303365 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时，以对方场上1只攻击力0的怪兽为对象才能发动。得到那只攻击力0的怪兽的控制权。

When this card is Normal Summoned, you can select and take control of 1 face-up monster with 0 ATK your opponent controls. -/
def reptilianneViper : Card :=
  { name := "爬虫妖蛇", kind := .monster { level := 2, atk := 0, dfn := 0, race := .reptile, attr := .dark, tuner := true, trigger := some { when := (.summoned false), effect := .control {} { only := .noAtk }, optional := true, canMiss := true } }, series := ["Reptilianne"] }

/-- 复仇的女战士 罗丝（Rose, Warrior of Revenge）· 炎属性 · 战士族 · 4 星 · 攻 1600 / 守 600 · 调整 · 效果怪兽 · 密码 1557341 · 诱发效果（给与对方战斗伤害时）

①：这张卡给与对方战斗伤害的场合发动。给与对方300伤害。

When this card inflicts battle damage to your opponent: Inflict 300 damage to your opponent. -/
def roseWarriorOfRevenge : Card :=
  { name := "复仇的女战士 罗丝", kind := .monster { level := 4, atk := 1600, dfn := 600, race := .warrior, attr := .fire, tuner := true, trigger := some { when := (.battleDamage false), effect := .damage 300 0 } }, series := ["Rose"] }

/-- 王家骑士（Royal Knight）· 光属性 · 天使族 · 3 星 · 攻 1300 / 守 800 · 效果怪兽 · 密码 68280530 · 诱发效果（战斗破坏对方怪兽送去墓地时）

这张卡战斗破坏怪兽送去墓地时，自己基本分回复破坏怪兽的守备力的数值。

When this card destroys a monster by battle and sends it to the Graveyard, gain Life Points equal to the DEF of the destroyed monster. -/
def royalKnight : Card :=
  { name := "王家骑士", kind := .monster { level := 3, atk := 1300, dfn := 800, race := .fairy, attr := .light, trigger := some { when := (.destroysByBattle true), effect := .foe .dfn true } } }

/-- 龙骨鬼（Ryu Kokki）· 暗属性 · 不死族 · 6 星 · 攻 2400 / 守 2000 · 效果怪兽 · 密码 57281778 · 诱发效果（战斗的伤害步骤结束时，和表侧表示的 `{ races := [.warrior, .spellcaster] }` 怪兽战斗）

和这张卡进行战斗的怪兽是战士族·魔法师族的场合，伤害步骤结束时把那只怪兽破坏。

At the end of the Damage Step, if this card battled a Warrior or Spellcaster monster: Destroy that monster. -/
def ryuKokki : Card :=
  { name := "龙骨鬼", kind := .monster { level := 6, atk := 2400, dfn := 2000, race := .zombie, attr := .dark, trigger := some { when := (.clash .stop none), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := (.foe [.attack, .defense] { races := [.warrior, .spellcaster] }) } } }

/-- 石像怪道化师（Ryu-Kishin Clown）· 暗属性 · 恶魔族 · 2 星 · 攻 800 / 守 500 · 效果怪兽 · 密码 42647539 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

这张卡片召唤·反转召唤·特殊召唤时可以使对方1只表侧表示的怪兽的表示形式改变。

When this card is Summoned: Target 1 face-up monster on the field; change its battle position. -/
def ryuKishinClown : Card :=
  { name := "石像怪道化师", kind := .monster { level := 2, atk := 800, dfn := 500, race := .fiend, attr := .dark, trigger := some { when := (.spSummoned true true), effect := .repos true true { atk := true, dfn := true } } }, series := ["Ryu-Kishin"] }

/-- 圣鸟 仙鹤（Sacred Crane）· 光属性 · 鸟兽族 · 4 星 · 攻 1600 / 守 400 · 效果怪兽 · 密码 30914564 · 诱发效果（特殊召唤成功时）

①：这张卡特殊召唤成功的场合发动。自己从卡组抽1张。

If this card is Special Summoned: Draw 1 card. -/
def sacredCrane : Card :=
  { name := "圣鸟 仙鹤", kind := .monster { level := 4, atk := 1600, dfn := 400, race := .wingedBeast, attr := .light, trigger := some { when := (.spSummoned false false), effect := .draw 1 } } }

/-- 静寂之圣者（Sage of Silence）· 光属性 · 魔法师族 · 4 星 · 攻 1400 / 守 1000 · 效果怪兽 · 密码 26669055 · 诱发效果（战斗破坏对方怪兽时）

这张卡战斗破坏对方怪兽的场合，对方玩家在下个回合不能发动魔法卡。

If this card destroys an opponent's monster by battle, your opponent cannot activate Spell Cards during the next turn. -/
def sageOfSilence : Card :=
  { name := "静寂之圣者", kind := .monster { level := 4, atk := 1400, dfn := 1000, race := .spellcaster, attr := .light, trigger := some { when := (.destroysByBattle false), effect := .later } } }

/-- 平稳之贤者（Sage of Stillness）· 光属性 · 魔法师族 · 4 星 · 攻 1400 / 守 1000 · 效果怪兽 · 密码 62054060 · 诱发效果（战斗破坏对方怪兽时）

这张卡战斗破坏对方怪兽的场合，对方玩家在下个回合不能发动陷阱卡。

If this card destroys an opponent's monster by battle, your opponent cannot activate Trap Cards during the next turn. -/
def sageOfStillness : Card :=
  { name := "平稳之贤者", kind := .monster { level := 4, atk := 1400, dfn := 1000, race := .spellcaster, attr := .light, trigger := some { when := (.destroysByBattle false), effect := .later } } }

/-- 三眼怪（Sangan）· 暗属性 · 恶魔族 · 3 星 · 攻 1000 / 守 600 · 效果怪兽 · 密码 26202165 · 诱发效果（从场上送去墓地时）

这个卡名的效果1回合只能使用1次。
①：这张卡从场上送去墓地的场合发动。从卡组把1只攻击力1500以下的怪兽加入手卡。这个回合，自己不能把这个效果加入手卡的卡以及那些同名卡的效果发动。

If this card is sent from the field to the GY: Add 1 monster with 1500 or less ATK from your Deck to your hand, but you cannot activate cards, or the effects of cards, with that name for the rest of this turn. You can only use this effect of "Sangan" once per turn. -/
def sangan : Card :=
  { name := "三眼怪", kind := .monster { level := 3, atk := 1000, dfn := 600, race := .fiend, attr := .dark, trigger := some { when := .toGrave, effect := .search { maxAtk := some 1500 } true, once := true } } }

/-- 一刀两断侍（Sasuke Samurai）· 风属性 · 战士族 · 2 星 · 攻 500 / 守 800 · 效果怪兽 · 密码 16222645 · 诱发效果（攻击的伤害步骤开始时，攻击对象是里侧守备表示的怪兽）

这张卡攻击里侧守备表示的怪兽的场合，不进行伤害计算，里侧守备表示的怪兽以本来的里侧守备形式直接破坏。

At the start of the Damage Step, if this card attacks a face-down Defense Position monster: Destroy that face-down monster. -/
def sasukeSamurai : Card :=
  { name := "一刀两断侍", kind := .monster { level := 2, atk := 500, dfn := 800, race := .warrior, attr := .wind, trigger := some { when := (.clash .start (some true)), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := (.foe [.faceDown] { faceDown := true }) } }, series := ["Sasuke Samurai"] }

/-- 星因士 左旗一（Satellarknight Alsahm）· 光属性 · 战士族 · 4 星 · 攻 1400 / 守 1800 · 效果怪兽 · 密码 65056481 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

「星因士 左旗一」的效果1回合只能使用1次。
①：这张卡召唤·反转召唤·特殊召唤成功的场合才能发动。给与对方1000伤害。

If this card is Summoned: You can inflict 1000 damage to your opponent. You can only use this effect of "Satellarknight Alsahm" once per turn. -/
def satellarknightAlsahm : Card :=
  { name := "星因士 左旗一", kind := .monster { level := 4, atk := 1400, dfn := 1800, race := .warrior, attr := .light, trigger := some { when := (.spSummoned true true), effect := .damage 1000 0, optional := true, once := true } }, series := ["tellarknight"] }

/-- 星因士 天津四（Satellarknight Deneb）· 光属性 · 战士族 · 4 星 · 攻 1500 / 守 1000 · 效果怪兽 · 密码 75878039 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

这个卡名的效果1回合只能使用1次。
①：这张卡召唤·反转召唤·特殊召唤的场合才能发动。从卡组把「星因士 天津四」以外的1只「星骑士」怪兽加入手卡。

If this card is Summoned: You can add 1 "tellarknight" monster from your Deck to your hand, except "Satellarknight Deneb". You can only use this effect of "Satellarknight Deneb" once per turn. -/
def satellarknightDeneb : Card :=
  { name := "星因士 天津四", kind := .monster { level := 4, atk := 1500, dfn := 1000, race := .warrior, attr := .light, trigger := some { when := (.spSummoned true true), effect := .search { series := some "tellarknight", except := ["星因士 天津四"] } false, optional := true, once := true } }, series := ["tellarknight"] }

/-- 星因士 参宿七（Satellarknight Rigel）· 光属性 · 战士族 · 4 星 · 攻 1900 / 守 700 · 效果怪兽 · 密码 13851202 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

「星因士 参宿七」的效果1回合只能使用1次。
①：这张卡召唤·反转召唤·特殊召唤成功的场合，以场上1只「星骑士」怪兽为对象才能发动。那只怪兽攻击力上升500，结束阶段送去墓地。

If this card is Summoned: You can target 1 "tellarknight" monster on the field; it gains 500 ATK, but send it to the Graveyard during the End Phase. You can only use this effect of "Satellarknight Rigel" once per turn. -/
def satellarknightRigel : Card :=
  { name := "星因士 参宿七", kind := .monster { level := 4, atk := 1900, dfn := 700, race := .warrior, attr := .light, trigger := some { when := (.spSummoned true true), effect := .pump { f := { series := some "tellarknight" }, n := 500 }, optional := true, once := true } }, series := ["tellarknight"] }

/-- 星因士 天市右垣七（Satellarknight Unukalhai）· 光属性 · 战士族 · 4 星 · 攻 1800 / 守 1000 · 效果怪兽 · 密码 1050186 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

「星因士 天市右垣七」的效果1回合只能使用1次。
①：这张卡召唤·反转召唤·特殊召唤成功的场合才能发动。从卡组把「星因士 天市右垣七」以外的1张「星骑士」卡送去墓地。

If this card is Summoned: You can send 1 "tellarknight" card from your Deck to the Graveyard, except "Satellarknight Unukalhai". You can only use this effect of "Satellarknight Unukalhai" once per turn. -/
def satellarknightUnukalhai : Card :=
  { name := "星因士 天市右垣七", kind := .monster { level := 4, atk := 1800, dfn := 1000, race := .warrior, attr := .light, trigger := some { when := (.spSummoned true true), effect := .dump { series := some "tellarknight", sort := .any, except := ["星因士 天市右垣七"] }, optional := true, once := true } }, series := ["tellarknight"] }

/-- 星因士 织女一（Satellarknight Vega）· 光属性 · 战士族 · 4 星 · 攻 1200 / 守 1600 · 效果怪兽 · 密码 38667773 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

这个卡名的效果1回合只能使用1次。
①：这张卡召唤·反转召唤·特殊召唤的场合才能发动。从手卡把「星因士 织女一」以外的1只「星骑士」怪兽特殊召唤。

If this card is Summoned: You can Special Summon 1 "tellarknight" monster from your hand, except "Satellarknight Vega". You can only use this effect of "Satellarknight Vega" once per turn. -/
def satellarknightVega : Card :=
  { name := "星因士 织女一", kind := .monster { level := 4, atk := 1200, dfn := 1600, race := .warrior, attr := .light, trigger := some { when := (.spSummoned true true), effect := .summonCard .hand { series := some "tellarknight", except := ["星因士 织女一"] } none, optional := true, once := true } }, series := ["tellarknight"] }

/-- 暗黑界的斥候 斯卡（Scarr, Scout of Dark World）· 暗属性 · 恶魔族 · 2 星 · 攻 500 / 守 500 · 效果怪兽 · 密码 5498296 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地的场合发动。从卡组把1只4星以下的「暗黑界」怪兽加入手卡。

If this card is destroyed by battle and sent to the GY: Add 1 Level 4 or lower "Dark World" monster from your Deck to your hand. -/
def scarrScoutOfDarkWorld : Card :=
  { name := "暗黑界的斥候 斯卡", kind := .monster { level := 2, atk := 500, dfn := 500, race := .fiend, attr := .dark, trigger := some { when := .battleDestroyed, effect := .search { series := some "Dark World", maxLevel := 4 } false } }, series := ["Dark World"] }

/-- 恶魔驯服者（Shadow Tamer）· 地属性 · 战士族 · 3 星 · 攻 800 / 守 700 · 效果怪兽 · 密码 37620434 · 诱发效果（反转）

反转：在回合结束前得到对方场上的1只表侧表示存在的恶魔族怪兽。

(This card is always treated as an "Archfiend" card.)
FLIP: Target 1 Fiend-Type monster your opponent controls; take control of that target until the End Phase. -/
def shadowTamer : Card :=
  { name := "恶魔驯服者", kind := .monster { level := 3, atk := 800, dfn := 700, race := .warrior, attr := .earth, trigger := some { when := .flip, effect := .control { races := [.fiend] } } }, series := ["Archfiend"] }

/-- 紫炎的足轻（Shien's Footsoldier）· 地属性 · 战士族 · 2 星 · 攻 700 / 守 300 · 效果怪兽 · 密码 99675356 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从卡组把1只3星以下的名字带有「六武众」的怪兽特殊召唤。

When this card is destroyed by battle and sent to the Graveyard: You can Special Summon 1 Level 3 or lower "Six Samurai" monster from your Deck. -/
def shiensFootsoldier : Card :=
  { name := "紫炎的足轻", kind := .monster { level := 2, atk := 700, dfn := 300, race := .warrior, attr := .earth, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { series := some "Six Samurai", maxLevel := 3 } none, optional := true, canMiss := true } }, series := ["Shien"] }

/-- 光辉天使（Shining Angel）· 光属性 · 天使族 · 4 星 · 攻 1400 / 守 800 · 效果怪兽 · 密码 95956346 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从卡组把1只攻击力1500以下的光属性怪兽表侧攻击表示特殊召唤。

When this card is destroyed by battle and sent to the GY: You can Special Summon 1 LIGHT monster with 1500 or less ATK from your Deck in Attack Position. -/
def shiningAngel : Card :=
  { name := "光辉天使", kind := .monster { level := 4, atk := 1400, dfn := 800, race := .fairy, attr := .light, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { attrs := [.light], maxAtk := some 1500 } (some .attack), optional := true, canMiss := true } }, series := ["Attribute Summoner"] }

/-- 寂静深渊（Silent Abyss）· 水属性 · 爬虫类族 · 7 星 · 攻 2000 / 守 1500 · 效果怪兽 · 密码 86442081 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，场上表侧表示存在的水属性怪兽以外的怪兽全部破坏。

When this card is destroyed by battle and sent to the Graveyard, destroy all face-down and non-WATER monsters. -/
def silentAbyss : Card :=
  { name := "寂静深渊", kind := .monster { level := 7, atk := 2000, dfn := 1500, race := .reptile, attr := .water, trigger := some { when := .battleDestroyed, effect := .destroyMonsters true true { faceDown := true, notAttrs := [.water] } } }, series := ["Abyss-", "Attribute Reptile"] }

/-- 暗黑链齿怪（Sinister Sprocket）· 暗属性 · 恶魔族 · 1 星 · 攻 400 / 守 0 · 调整 · 效果怪兽 · 密码 61632317 · 诱发效果（作为 `{ attrs := [.dark] }` 怪兽的同调素材送去墓地时）

这张卡被暗属性的同调怪兽的同调召唤使用送去墓地的场合，可以把场上表侧表示存在的1张魔法或者陷阱卡破坏。

If this card is sent to the Graveyard for the Synchro Summon of a DARK Synchro Monster, you can destroy 1 face-up Spell or Trap Card. -/
def sinisterSprocket : Card :=
  { name := "暗黑链齿怪", kind := .monster { level := 1, atk := 400, dfn := 0, race := .fiend, attr := .dark, tuner := true, trigger := some { when := (.material .synchro { attrs := [.dark] }), effect := .destroyCard { monsters := false, faceDown := false }, optional := true } } }

/-- 骸骨天使（Skelengel）· 光属性 · 天使族 · 2 星 · 攻 900 / 守 400 · 效果怪兽 · 密码 60694662 · 诱发效果（反转）

①：这张卡反转的场合发动。自己从卡组抽1张。

FLIP: Draw 1 card. -/
def skelengel : Card :=
  { name := "骸骨天使", kind := .monster { level := 2, atk := 900, dfn := 400, race := .fairy, attr := .light, trigger := some { when := .flip, effect := .draw 1 } } }

/-- 骷髅骑士（Skull Knight #2）· 暗属性 · 恶魔族 · 3 星 · 攻 1000 / 守 1200 · 效果怪兽 · 密码 15653824 · 诱发效果（为 `{ races := [.fiend] }` 怪兽的上级召唤而解放时）

用这张卡做祭品召唤恶魔族怪兽的场合，从卡组特殊召唤1张「骷髅骑士」上场。之后卡组洗切。

If you Tribute Summon a Fiend-Type monster by Tributing this monster, Special Summon 1 "Skull Knight #2" from your Deck. Then shuffle your Deck. -/
def skullKnight2 : Card :=
  { name := "骷髅骑士", kind := .monster { level := 3, atk := 1000, dfn := 1200, race := .fiend, attr := .dark, trigger := some { when := (.material .tribute { races := [.fiend] }), effect := .summonCard .deck { name := some "骷髅骑士" } none } } }

/-- 嗅探龙（Sniffer Dragon）· 暗属性 · 龙族 · 2 星 · 攻 800 / 守 400 · 效果怪兽 · 密码 27877771 · 诱发效果（通常召唤、特殊召唤成功时）

这个卡名的效果1回合只能使用1次。
①：这张卡召唤·特殊召唤成功的场合才能发动。从卡组把1只「嗅探龙」加入手卡。

If this card is Normal or Special Summoned: You can add 1 "Sniffer Dragon" from your Deck to your hand. You can only use this effect of "Sniffer Dragon" once per turn. -/
def snifferDragon : Card :=
  { name := "嗅探龙", kind := .monster { level := 2, atk := 800, dfn := 400, race := .dragon, attr := .dark, trigger := some { when := (.spSummoned true false), effect := .search { name := some "嗅探龙" } false, optional := true, once := true } } }

/-- 雪人食人怪（Snowman Eater）· 水属性 · 水族 · 3 星 · 攻 0 / 守 1900 · 效果怪兽 · 密码 91133740 · 诱发效果（反转）

这张卡反转时，选择场上表侧表示存在的1只怪兽破坏。

If this card is flipped face-up: Target 1 face-up monster on the field; destroy that target. -/
def snowmanEater : Card :=
  { name := "雪人食人怪", kind := .monster { level := 3, atk := 0, dfn := 1900, race := .aqua, attr := .water, trigger := some { when := .flip, effect := .destroyCard { spellTraps := false, faceDown := false } } } }

/-- 音速鸟（Sonic Bird）· 风属性 · 鸟兽族 · 4 星 · 攻 1400 / 守 1000 · 效果怪兽 · 密码 57617178 · 诱发效果（通常召唤、反转召唤成功时）

①：这张卡召唤·反转召唤成功时才能发动。从卡组把1张仪式魔法卡加入手卡。

When this card is Normal or Flip Summoned: You can add 1 Ritual Spell from your Deck to your hand. -/
def sonicBird : Card :=
  { name := "音速鸟", kind := .monster { level := 4, atk := 1400, dfn := 1000, race := .wingedBeast, attr := .wind, trigger := some { when := (.summoned true), effect := .search { sort := .spell (some .ritual) } false, optional := true, canMiss := true } } }

/-- 声波干扰虫（Sonic Jammer）· 风属性 · 机械族 · 2 星 · 攻 350 / 守 650 · 效果怪兽 · 密码 84550200 · 诱发效果（反转）

反转：到下一个结束阶段终了时为止，对方不能发动魔法卡。

FLIP: Your opponent cannot activate any Spell Cards until the end of the End Phase of the next turn. -/
def sonicJammer : Card :=
  { name := "声波干扰虫", kind := .monster { level := 2, atk := 350, dfn := 650, race := .machine, attr := .wind, trigger := some { when := .flip, effect := .gag false true { spells := true } } } }

/-- 疾行机人 双球悠悠（Speedroid Double Yoyo）· 风属性 · 机械族 · 4 星 · 攻 1400 / 守 1400 · 效果怪兽 · 密码 53054833 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时，以自己墓地1只3星以下的「疾行机人」怪兽为对象才能发动。那只怪兽特殊召唤。

When this card is Normal Summoned: You can target 1 Level 3 or lower "Speedroid" monster in your GY; Special Summon it. -/
def speedroidDoubleYoyo : Card :=
  { name := "疾行机人 双球悠悠", kind := .monster { level := 4, atk := 1400, dfn := 1400, race := .machine, attr := .wind, trigger := some { when := (.summoned false), effect := .reborn { series := some "Speedroid", maxLevel := 3 } false, optional := true, canMiss := true } }, series := ["roid", "Speedroid"] }

/-- 魔导书士 巴特尔（Spellbook Magician of Prophecy）· 水属性 · 魔法师族 · 2 星 · 攻 500 / 守 400 · 效果怪兽 · 密码 14824019 · 诱发效果（召唤·反转时）

①：这张卡召唤·反转的场合发动。从卡组把1张「魔导书」魔法卡加入手卡。

If this card is Normal Summoned or flipped face-up: Add 1 "Spellbook" Spell from your Deck to your hand. -/
def spellbookMagicianOfProphecy : Card :=
  { name := "魔导书士 巴特尔", kind := .monster { level := 2, atk := 500, dfn := 400, race := .spellcaster, attr := .water, trigger := some { when := .summonedOrFlip, effect := .search { series := some "Spellbook", sort := .spell none } false } }, series := ["Spellbook", "Prophecy"] }

/-- 光天使 天翼（Star Seraph Scout）· 光属性 · 天使族 · 4 星 · 攻 1200 / 守 1800 · 效果怪兽 · 密码 8875971 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以从手卡把1只名字带有「光天使」的怪兽特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 "Star Seraph" monster from your hand. -/
def starSeraphScout : Card :=
  { name := "光天使 天翼", kind := .monster { level := 4, atk := 1200, dfn := 1800, race := .fairy, attr := .light, trigger := some { when := (.summoned false), effect := .summonCard .hand { series := some "Star Seraph" } none, optional := true, canMiss := true } }, series := ["Star Seraph"] }

/-- 侵入魔鬼的呼唤者（Steelswarm Caller）· 暗属性 · 恶魔族 · 4 星 · 攻 1700 / 守 0 · 效果怪兽 · 密码 53116300 · 诱发效果（为 `{ series := some "Steelswarm" }` 怪兽的上级召唤而解放时）

把这张卡解放对名字带有「侵入魔鬼」的怪兽的上级召唤成功时，可以从自己卡组把1只4星以下的名字带有「侵入魔鬼」的怪兽特殊召唤。

When a "Steelswarm" monster is Tribute Summoned face-up by Tributing this card: You can Special Summon 1 Level 4 or lower "Steelswarm" monster from your Deck. -/
def steelswarmCaller : Card :=
  { name := "侵入魔鬼的呼唤者", kind := .monster { level := 4, atk := 1700, dfn := 0, race := .fiend, attr := .dark, trigger := some { when := (.material .tribute { series := some "Steelswarm" }), effect := .summonCard .deck { series := some "Steelswarm", maxLevel := 4 } none, optional := true, canMiss := true } }, series := ["Steelswarm", "lswarm"] }

/-- 地狱治安警察（Stygian Security）· 暗属性 · 恶魔族 · 1 星 · 攻 100 / 守 600 · 调整 · 效果怪兽 · 密码 50732780 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地的场合发动。从卡组把1只恶魔族·1星怪兽特殊召唤。

If this card is destroyed by battle and sent to the Graveyard: Special Summon 1 Level 1 Fiend-Type monster from your Deck. -/
def stygianSecurity : Card :=
  { name := "地狱治安警察", kind := .monster { level := 1, atk := 100, dfn := 600, race := .fiend, attr := .dark, tuner := true, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { races := [.fiend], minLevel := 1, maxLevel := 1 } none } }, series := ["Stygian"] }

/-- 阳光妖精（Sunny Pixie）· 光属性 · 魔法师族 · 1 星 · 攻 300 / 守 400 · 调整 · 效果怪兽 · 密码 73837870 · 诱发效果（作为 `{ attrs := [.light] }` 怪兽的同调素材送去墓地时）

这张卡被光属性的同调怪兽的同调召唤使用送去墓地的场合，自己回复1000基本分。

If this card is sent to the Graveyard for the Synchro Summon of a LIGHT Synchro Monster: Gain 1000 Life Points. -/
def sunnyPixie : Card :=
  { name := "阳光妖精", kind := .monster { level := 1, atk := 300, dfn := 400, race := .spellcaster, attr := .light, tuner := true, trigger := some { when := (.material .synchro { attrs := [.light] }), effect := .gainLP 1000 } } }

/-- 极星灵 暗精灵（Svartalf of the Nordic Alfar）· 暗属性 · 魔法师族 · 5 星 · 攻 1400 / 守 1600 · 调整 · 效果怪兽 · 密码 77060848 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以选择自己墓地存在的1只名字带有「极星」的怪兽加入手卡。

When this card is Normal Summoned: You can target 1 "Nordic" monster in your GY; add that target to your hand. -/
def svartalfOfTheNordicAlfar : Card :=
  { name := "极星灵 暗精灵", kind := .monster { level := 5, atk := 1400, dfn := 1600, race := .spellcaster, attr := .dark, tuner := true, trigger := some { when := (.summoned false), effect := .recover { series := some "Nordic" }, optional := true, canMiss := true } }, series := ["Nordic", "Nordic Alfar"] }

/-- 同调融合者（Synchro Fusionist）· 暗属性 · 魔法师族 · 2 星 · 攻 800 / 守 600 · 效果怪兽 · 密码 15839054 · 诱发效果（作为同调素材送去墓地时）

①：这张卡作为同调素材送去墓地的场合才能发动。从卡组把1张「融合」魔法卡加入手卡。

If this card is sent to the Graveyard as a Synchro Material Monster, you can add 1 Spell Card from your Deck to your hand with "Polymerization" or "Fusion" in the card name, except "Diffusion Wave-Motion". -/
def synchroFusionist : Card :=
  { name := "同调融合者", kind := .monster { level := 2, atk := 800, dfn := 600, race := .spellcaster, attr := .dark, trigger := some { when := (.material .synchro {}), effect := .search { series := some "Polymerization", orSeries := some "Fusion", sort := .spell none } false, optional := true } }, series := ["Synchro"] }

/-- 同调士探索者（Synchron Explorer）· 地属性 · 机械族 · 2 星 · 攻 0 / 守 700 · 效果怪兽 · 密码 36643046 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时，以自己墓地1只「同调士」怪兽为对象才能发动。那只怪兽特殊召唤。这个效果特殊召唤的怪兽的效果无效化。

When this card is Normal Summoned: You can target 1 "Synchron" monster in your GY; Special Summon that target, but negate its effects. -/
def synchronExplorer : Card :=
  { name := "同调士探索者", kind := .monster { level := 2, atk := 0, dfn := 700, race := .machine, attr := .earth, trigger := some { when := (.summoned false), effect := .reborn { series := some "Synchron" } false true, optional := true, canMiss := true } }, series := ["Synchro", "Synchron"] }

/-- 科技属 喷气猎鹰（T.G. Jet Falcon）· 风属性 · 鸟兽族 · 3 星 · 攻 1400 / 守 1200 · 调整 · 效果怪兽 · 密码 37300735 · 诱发效果（作为同调素材送去墓地时）

这张卡作为同调召唤的素材送去墓地的场合，给与对方基本分500分伤害。

If this card is sent to the Graveyard as a Synchro Material: Inflict 500 damage to your opponent. -/
def tGJetFalcon : Card :=
  { name := "科技属 喷气猎鹰", kind := .monster { level := 3, atk := 1400, dfn := 1200, race := .wingedBeast, attr := .wind, tuner := true, trigger := some { when := (.material .synchro {}), effect := .damage 500 0 } }, series := ["T.G."] }

/-- 魔装战士 地虎（Terratiger, the Empowered Warrior）· 地属性 · 战士族 · 4 星 · 攻 1800 / 守 1200 · 效果怪兽 · 密码 56681873 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从手卡把1只4星以下的通常怪兽守备表示特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 Level 4 or lower Normal Monster from your hand in Defense Position. -/
def terratigerTheEmpoweredWarrior : Card :=
  { name := "魔装战士 地虎", kind := .monster { level := 4, atk := 1800, dfn := 1200, race := .warrior, attr := .earth, trigger := some { when := (.summoned false), effect := .summonCard .hand { maxLevel := 4, normal := true } (some .defense), optional := true, canMiss := true } }, series := ["Empower", "Empowered Warrior"] }

/-- 奴隶猿（Test Ape）· 地属性 · 兽族 · 2 星 · 攻 700 / 守 300 · 效果怪兽 · 密码 3030892 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从卡组把1只名字带有「剑斗兽」的4星以下怪兽在自己场上特殊召唤。

When this card is destroyed by battle and sent to the Graveyard, you can Special Summon 1 Level 4 or lower "Gladiator Beast" monster from your Deck. -/
def testApe : Card :=
  { name := "奴隶猿", kind := .monster { level := 2, atk := 700, dfn := 300, race := .beast, attr := .earth, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { series := some "Gladiator Beast", maxLevel := 4 } none, optional := true, canMiss := true } }, series := ["Test"] }

/-- 提婆（Teva）· 光属性 · 战士族 · 5 星 · 攻 2000 / 守 1500 · 效果怪兽 · 密码 16469012 · 诱发效果（通常召唤成功时）

①：这张卡上级召唤成功的场合发动。下次的对方回合，对方不能攻击宣言。

When this card is Tribute Summoned successfully, your opponent cannot declare an attack during his/her next turn. -/
def teva : Card :=
  { name := "提婆", kind := .monster { level := 5, atk := 2000, dfn := 1500, race := .warrior, attr := .light, trigger := some { when := (.summoned false), effect := .later } } }

/-- 恶魔烹调师（The Bistro Butcher）· 暗属性 · 恶魔族 · 4 星 · 攻 1800 / 守 1000 · 效果怪兽 · 密码 71107816 · 诱发效果（给与对方战斗伤害时）

这张卡给与对方战斗伤害时，对方在卡组最上面抽2张卡。

When this card inflicts Battle Damage to your opponent's Life Points, your opponent draws 2 cards from their Deck. -/
def theBistroButcher : Card :=
  { name := "恶魔烹调师", kind := .monster { level := 4, atk := 1800, dfn := 1000, race := .fiend, attr := .dark, trigger := some { when := (.battleDamage false), effect := .draws 0 2 } } }

/-- 魔轰神兽 凯希（The Fabled Catsith）· 光属性 · 兽族 · 1 星 · 攻 800 / 守 600 · 调整 · 效果怪兽 · 密码 56399890 · 诱发效果（被丢弃去墓地时）

①：这张卡从手卡丢弃去墓地的场合，以场上1张表侧表示卡为对象发动。那张表侧表示卡破坏。

If this card is discarded to the GY: Target 1 face-up card on the field; destroy that target. -/
def theFabledCatsith : Card :=
  { name := "魔轰神兽 凯希", kind := .monster { level := 1, atk := 800, dfn := 600, race := .beast, attr := .light, tuner := true, trigger := some { when := (.discarded false false), effect := .destroyCard { faceDown := false } } }, series := ["Fabled"] }

/-- 千根针（Thousand Needles）· 地属性 · 兽族 · 4 星 · 攻 1000 / 守 1800 · 效果怪兽 · 密码 33977496 · 诱发效果（被攻击的伤害步骤结束时，这张卡是守备表示、守备力比攻击怪兽的攻击力高）

守备表示的这张卡受到攻击时，若这张卡的守备力超过对方攻击怪兽的攻击力，伤害步骤结束时那只攻击怪兽破坏。

When this Defense Position card is attacked and if the DEF of this card is higher than the ATK of the attacking monster, destroy the attacking monster at the end of the Damage Step. -/
def thousandNeedles : Card :=
  { name := "千根针", kind := .monster { level := 4, atk := 1000, dfn := 1800, race := .beast, attr := .earth, trigger := some { when := (.clash .stop (some false)), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := .outlasts } }, series := ["Thousand Needles"] }

/-- 三千根针（Three Thousand Needles）· 地属性 · 兽族 · 8 星 · 攻 3000 / 守 1800 · 效果怪兽 · 密码 7852878 · 诱发效果（被攻击的伤害步骤结束时，这张卡是守备表示、守备力比攻击怪兽的攻击力高）

守备表示的这张卡受到攻击的场合，若这张卡的守备力超过对方攻击怪兽的攻击力，伤害步骤结束时那只攻击怪兽破坏。

At the end of the Damage Step, if this Defense Position card was attacked by a monster whose ATK is lower than this card's DEF: Destroy the attacking monster. -/
def threeThousandNeedles : Card :=
  { name := "三千根针", kind := .monster { level := 8, atk := 3000, dfn := 1800, race := .beast, attr := .earth, trigger := some { when := (.clash .stop (some false)), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := .outlasts } }, series := ["Thousand Needles"] }

/-- 虎龙（Tiger Dragon）· 地属性 · 龙族 · 6 星 · 攻 2400 / 守 1800 · 效果怪兽 · 密码 10097168 · 诱发效果（把 `{ races := [.dragon] }` 怪兽解放作上级召唤成功时）

把龙族怪兽解放对这张卡的上级召唤成功时，可以把对方的魔法与陷阱卡区域盖放的最多2张卡破坏。

When this card is Tribute Summoned by Tributing a Dragon monster: You can target up to 2 Set cards in your opponent's Spell & Trap Zone; destroy those targets. -/
def tigerDragon : Card :=
  { name := "虎龙", kind := .monster { level := 6, atk := 2400, dfn := 1800, race := .dragon, attr := .earth, trigger := some { when := (.raised { races := [.dragon] }), effect := .destroyCards [{ monsters := false, side := some .opp, faceUp := false, noField := true }, { monsters := false, side := some .opp, faceUp := false, noField := true }] true, optional := true, canMiss := true } } }

/-- 铁皮金鱼（Tin Goldfish）· 水属性 · 机械族 · 4 星 · 攻 800 / 守 2000 · 效果怪兽 · 密码 18063928 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从手卡把1只4星怪兽特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 Level 4 monster from your hand. -/
def tinGoldfish : Card :=
  { name := "铁皮金鱼", kind := .monster { level := 4, atk := 800, dfn := 2000, race := .machine, attr := .water, trigger := some { when := (.summoned false), effect := .summonCard .hand { minLevel := 4, maxLevel := 4 } none, optional := true, canMiss := true } } }

/-- 三轮车人（Tricular）· 地属性 · 机械族 · 3 星 · 攻 300 / 守 300 · 效果怪兽 · 密码 20797524 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从自己的手卡或者卡组把1只「二轮车人」在自己场上特殊召唤。

When this card is destroyed by battle and sent to the Graveyard, you can Special Summon 1 "Bicular" from your hand or Deck. -/
def tricular : Card :=
  { name := "三轮车人", kind := .monster { level := 3, atk := 300, dfn := 300, race := .machine, attr := .earth, trigger := some { when := .battleDestroyed, effect := .summonCard .handOrDeck { name := some "二轮车人" } none, optional := true, canMiss := true } }, series := ["cular"] }

/-- 三叉戟战士（Trident Warrior）· 光属性 · 战士族 · 4 星 · 攻 1800 / 守 1200 · 效果怪兽 · 密码 20474741 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从手卡把1只3星怪兽特殊召唤。

When this card is Normal Summoned: You can Special Summon 1 Level 3 monster from your hand. -/
def tridentWarrior : Card :=
  { name := "三叉戟战士", kind := .monster { level := 4, atk := 1800, dfn := 1200, race := .warrior, attr := .light, trigger := some { when := (.summoned false), effect := .summonCard .hand { minLevel := 3, maxLevel := 3 } none, optional := true, canMiss := true } }, series := ["Warrior"] }

/-- 军队龙（Troop Dragon）· 风属性 · 龙族 · 2 星 · 攻 700 / 守 800 · 效果怪兽 · 密码 55013285 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地的场合，从卡组选1张「军队龙」在自己的场上特殊召唤。之后卡组洗切。

If this card is destroyed by battle and sent to the GY: Special Summon 1 "Troop Dragon" from your Deck. -/
def troopDragon : Card :=
  { name := "军队龙", kind := .monster { level := 2, atk := 700, dfn := 800, race := .dragon, attr := .wind, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { name := some "军队龙" } none } } }

/-- 两千根针（Two Thousand Needles）· 地属性 · 兽族 · 5 星 · 攻 2000 / 守 1800 · 效果怪兽 · 密码 83228073 · 诱发效果（被攻击的伤害步骤结束时，这张卡是守备表示、守备力比攻击怪兽的攻击力高）

守备表示的这张卡受到攻击时，若这张卡的守备力超过对方攻击怪兽的攻击力，伤害计算后那只攻击怪兽破坏。

When this Defense Position card is attacked and the ATK of the attacking monster is lower than the DEF of this card, destroy the attacking monster at the end of the Damage Step. -/
def twoThousandNeedles : Card :=
  { name := "两千根针", kind := .monster { level := 5, atk := 2000, dfn := 1800, race := .beast, attr := .earth, trigger := some { when := (.clash .stop (some false)), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := .outlasts } }, series := ["Thousand Needles"] }

/-- 飞碟龟（UFO Turtle）· 炎属性 · 机械族 · 4 星 · 攻 1400 / 守 1200 · 效果怪兽 · 密码 60806437 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从卡组把1只攻击力1500以下的炎属性怪兽表侧攻击表示特殊召唤。

When this card is destroyed by battle and sent to the GY: You can Special Summon 1 FIRE monster with 1500 or less ATK from your Deck, in Attack Position. -/
def uFOTurtle : Card :=
  { name := "飞碟龟", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .machine, attr := .fire, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { attrs := [.fire], maxAtk := some 1500 } (some .attack), optional := true, canMiss := true } }, series := ["Attribute Summoner"] }

/-- 飞碟机人（UFOroid）· 光属性 · 机械族 · 6 星 · 攻 1200 / 守 1200 · 效果怪兽 · 密码 7602840 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从卡组把1只攻击力1500以下的机械族怪兽表侧攻击表示特殊召唤，那之后卡组洗切。

When this card is destroyed by battle and sent to the GY: You can Special Summon 1 Machine monster with 1500 or less ATK from your Deck in face-up Attack Position. -/
def uFOroid : Card :=
  { name := "飞碟机人", kind := .monster { level := 6, atk := 1200, dfn := 1200, race := .machine, attr := .light, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { races := [.machine], maxAtk := some 1500 } (some .attack), optional := true, canMiss := true } }, series := ["roid"] }

/-- 超热血本垒打王（Ultimate Baseball Homerun King）· 炎属性 · 战士族 · 4 星 · 攻 1500 / 守 300 · 效果怪兽 · 密码 28736826 · 诱发效果（战斗破坏对方怪兽时）

①：这张卡战斗破坏对方怪兽时才能发动。这张卡的攻击力上升1000。

When this card destroys an opponent's monster by battle: You can make this card gain 1000 ATK. -/
def ultimateBaseballHomerunKing : Card :=
  { name := "超热血本垒打王", kind := .monster { level := 4, atk := 1500, dfn := 300, race := .warrior, attr := .fire, trigger := some { when := (.destroysByBattle false), effect := .grow { n := 1000 }, optional := true, canMiss := true } } }

/-- 暗冥之魂（Umbral Soul）· 暗属性 · 爬虫类族 · 7 星 · 攻 2000 / 守 1500 · 效果怪兽 · 密码 86229493 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，场上表侧表示存在的暗属性怪兽以外的怪兽全部破坏。

When this card is destroyed by battle and sent to the Graveyard, destroy all face-down and non-DARK monsters. -/
def umbralSoul : Card :=
  { name := "暗冥之魂", kind := .monster { level := 7, atk := 2000, dfn := 1500, race := .reptile, attr := .dark, trigger := some { when := .battleDestroyed, effect := .destroyMonsters true true { faceDown := true, notAttrs := [.dark] } } }, series := ["Attribute Reptile", "Darkness"] }

/-- 破面龙（Unmasked Dragon）· 炎属性 · 幻龙族 · 3 星 · 攻 1400 / 守 1100 · 效果怪兽 · 密码 24218047 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地时才能发动。从卡组把1只守备力1500以下的幻龙族怪兽特殊召唤。

When this card is destroyed by battle and sent to the GY: You can Special Summon 1 Wyrm monster with 1500 or less DEF from your Deck. -/
def unmaskedDragon : Card :=
  { name := "破面龙", kind := .monster { level := 3, atk := 1400, dfn := 1100, race := .wyrm, attr := .fire, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { races := [.wyrm], maxDef := some 1500 } none, optional := true, canMiss := true } } }

/-- 吸血鬼杀手（Vampire Hunter）· 暗属性 · 战士族 · 4 星 · 攻 1600 / 守 1600 · 效果怪兽 · 密码 80485722 · 诱发效果（战斗的伤害步骤开始时，和表侧表示的 `{ attrs := [.dark] }` 怪兽战斗）

这张卡和暗属性怪兽进行战斗的场合，不进行伤害计算把那只怪兽破坏。

At the start of the Damage Step, if this card battles a DARK monster: Destroy that monster. -/
def vampireHunter : Card :=
  { name := "吸血鬼杀手", kind := .monster { level := 4, atk := 1600, dfn := 1600, race := .warrior, attr := .dark, trigger := some { when := (.clash .start none), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := (.foe [.attack, .defense] { attrs := [.dark] }) } }, series := ["Vampire"] }

/-- 吸血树熊（Vampiric Koala）· 地属性 · 兽族 · 4 星 · 攻 1800 / 守 1500 · 效果怪兽 · 密码 1371589 · 诱发效果（和怪兽战斗给与对方战斗伤害时）

这张卡和怪兽的战斗给与对方基本分战斗伤害时，自己基本分回复给与的战斗伤害的数值。

If this card inflicts battle damage to your opponent by battle with a monster: Gain LP equal to the battle damage inflicted. -/
def vampiricKoala : Card :=
  { name := "吸血树熊", kind := .monster { level := 4, atk := 1800, dfn := 1500, race := .beast, attr := .earth, trigger := some { when := .clashDamage, effect := .hurtGain } }, series := ["Koala"] }

/-- 血兰（Vampiric Orchis）· 地属性 · 植物族 · 4 星 · 攻 1700 / 守 1000 · 效果怪兽 · 密码 46571052 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，可以从手卡特殊召唤1只「死亡石斛」。

When this card is Normal Summoned: You can Special Summon 1 "Des Dendle" from your hand. -/
def vampiricOrchis : Card :=
  { name := "血兰", kind := .monster { level := 4, atk := 1700, dfn := 1000, race := .plant, attr := .earth, trigger := some { when := (.summoned false), effect := .summonCard .hand { name := some "死亡石斛" } none, optional := true, canMiss := true } } }

/-- 堇菜之魔女（Violet Witch）· 暗属性 · 魔法师族 · 4 星 · 攻 1100 / 守 1200 · 效果怪兽 · 密码 62379337 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，从自己卡组把1只守备力1500以下的植物族怪兽加入手卡。

If this card is destroyed by battle and sent to the Graveyard: Add 1 Plant-Type monster with 1500 or less DEF from your Deck to your hand. -/
def violetWitch : Card :=
  { name := "堇菜之魔女", kind := .monster { level := 4, atk := 1100, dfn := 1200, race := .spellcaster, attr := .dark, trigger := some { when := .battleDestroyed, effect := .search { races := [.plant], maxDef := some 1500 } false } } }

/-- 大日立方体（Vylon Cube）· 光属性 · 机械族 · 3 星 · 攻 800 / 守 800 · 调整 · 效果怪兽 · 密码 41431329 · 诱发效果（作为 `{ attrs := [.light] }` 怪兽的同调素材送去墓地时）

这张卡被光属性怪兽的同调召唤使用送去墓地的场合，可以从自己卡组选择1张装备魔法卡加入手卡。

If this card is sent to the Graveyard for the Synchro Summon of a LIGHT monster: You can add 1 Equip Spell Card from your Deck to your hand. -/
def vylonCube : Card :=
  { name := "大日立方体", kind := .monster { level := 3, atk := 800, dfn := 800, race := .machine, attr := .light, tuner := true, trigger := some { when := (.material .synchro { attrs := [.light] }), effect := .search { sort := .spell (some .equip) } false, optional := true } }, series := ["Vylon"] }

/-- 荒野的女战士（Warrior Lady of the Wasteland）· 地属性 · 战士族 · 4 星 · 攻 1100 / 守 1200 · 效果怪兽 · 密码 5438492 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地时才能发动。从卡组把1只攻击力1500以下的战士族·地属性怪兽攻击表示特殊召唤。

When this card is destroyed by battle and sent to the GY: You can Special Summon 1 EARTH Warrior monster with 1500 or less ATK from your Deck, in Attack Position. -/
def warriorLadyOfTheWasteland : Card :=
  { name := "荒野的女战士", kind := .monster { level := 4, atk := 1100, dfn := 1200, race := .warrior, attr := .earth, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { attrs := [.earth], races := [.warrior], maxAtk := some 1500 } (some .attack), optional := true, canMiss := true } }, series := ["Warrior Lady"] }

/-- 电气金鱼（Wattbetta）· 光属性 · 雷族 · 2 星 · 攻 100 / 守 0 · 调整 · 效果怪兽 · 密码 18407024 · 诱发效果（直接攻击给与对方战斗伤害时）

这张卡直接攻击给与对方基本分战斗伤害时，对方选择1张手卡丢弃。

When this card inflicts Battle Damage to your opponent by a direct attack, your opponent discards 1 card of their choice. -/
def wattbetta : Card :=
  { name := "电气金鱼", kind := .monster { level := 2, atk := 100, dfn := 0, race := .thunder, attr := .light, tuner := true, trigger := some { when := (.battleDamage true), effect := .foeDiscard } }, series := ["Watt"] }

/-- 真空鼬鼠（Whirlwind Weasel）· 风属性 · 兽族 · 3 星 · 攻 500 / 守 1500 · 效果怪兽 · 密码 93730409 · 诱发效果（反转）

①：这张卡反转的场合发动。这个回合，对方不能把魔法·陷阱卡发动。

FLIP: Your opponent cannot activate any Spell or Trap Cards for the rest of this turn. -/
def whirlwindWeasel : Card :=
  { name := "真空鼬鼠", kind := .monster { level := 3, atk := 500, dfn := 1500, race := .beast, attr := .wind, trigger := some { when := .flip, effect := .gag false true { spells := true, traps := true } } } }

/-- 白衣忍者（White Ninja）· 光属性 · 战士族 · 4 星 · 攻 1500 / 守 800 · 效果怪兽 · 密码 1571945 · 诱发效果（反转）

反转：破坏场上1只守备表示的怪兽。

FLIP: Target 1 Defense Position monster on the field; destroy that target. -/
def whiteNinja : Card :=
  { name := "白衣忍者", kind := .monster { level := 4, atk := 1500, dfn := 800, race := .warrior, attr := .light, trigger := some { when := .flip, effect := .destroyMonster { faceDown := true, defense := some true } } }, series := ["Ninja"] }

/-- 控件小子（Widget Kid）· 地属性 · 电子界族 · 3 星 · 攻 1500 / 守 900 · 效果怪兽 · 密码 10705656 · 诱发效果（通常召唤、特殊召唤成功时）

这个卡名的效果1回合只能使用1次。
①：这张卡召唤·特殊召唤成功的场合才能发动。从手卡把1只电子界族怪兽守备表示特殊召唤。

If this card is Normal or Special Summoned: You can Special Summon 1 Cyberse monster from your hand in Defense Position. You can only use this effect of "Widget Kid" once per turn. -/
def widgetKid : Card :=
  { name := "控件小子", kind := .monster { level := 3, atk := 1500, dfn := 900, race := .cyberse, attr := .earth, trigger := some { when := (.spSummoned true false), effect := .summonCard .hand { races := [.cyberse] } (some .defense), optional := true, once := true } } }

/-- 发条蜜蜂（Wind-Up Honeybee）· 地属性 · 昆虫族 · 1 星 · 攻 100 / 守 300 · 效果怪兽 · 密码 93451636 · 诱发效果（被战斗破坏送去墓地时）

这张卡被战斗破坏送去墓地时，可以从卡组把1只4星以下的名字带有「发条」的怪兽特殊召唤。

When this card is destroyed by battle and sent to the Graveyard: You can Special Summon 1 Level 4 or lower "Wind-Up" monster from your Deck. -/
def windUpHoneybee : Card :=
  { name := "发条蜜蜂", kind := .monster { level := 1, atk := 100, dfn := 300, race := .insect, attr := .earth, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { series := some "Wind-Up", maxLevel := 4 } none, optional := true, canMiss := true } }, series := ["Wind-Up"] }

/-- 羽翼栗子球（Winged Kuriboh）· 光属性 · 天使族 · 1 星 · 攻 300 / 守 200 · 效果怪兽 · 密码 57116033 · 诱发效果（场上被破坏送去墓地时）

①：场上的这张卡被破坏送去墓地的场合发动。这个回合，自己受到的战斗伤害变成0。

If this card on the field is destroyed and sent to the GY: For the rest of this turn, you take no battle damage. -/
def wingedKuriboh : Card :=
  { name := "羽翼栗子球", kind := .monster { level := 1, atk := 300, dfn := 200, race := .fairy, attr := .light, trigger := some { when := (.destroyed false true), effect := .relief { avoid := true } } }, series := ["Kuriboh", "Winged Kuriboh"] }

/-- 黑森林的魔女（Witch of the Black Forest）· 暗属性 · 魔法师族 · 4 星 · 攻 1100 / 守 1200 · 效果怪兽 · 密码 78010363 · 诱发效果（从场上送去墓地时）

这个卡名的效果1回合只能使用1次。
①：这张卡从场上送去墓地的场合发动。从卡组把1只守备力1500以下的怪兽加入手卡。这个回合，自己不能把这个效果加入手卡的卡以及那些同名卡的效果发动。

If this card is sent from the field to the GY: Add 1 monster with 1500 or less DEF from your Deck to your hand, but you cannot activate cards, or the effects of cards, with that name for the rest of this turn. You can only use this effect of "Witch of the Black Forest" once per turn. -/
def witchOfTheBlackForest : Card :=
  { name := "黑森林的魔女", kind := .monster { level := 4, atk := 1100, dfn := 1200, race := .spellcaster, attr := .dark, trigger := some { when := .toGrave, effect := .search { maxDef := some 1500 } true, once := true } }, series := ["Recolored counterpart"] }

/-- 阿波克立普斯异虫（Worm Apocalypse）· 光属性 · 爬虫类族 · 1 星 · 攻 300 / 守 200 · 效果怪兽 · 密码 88650530 · 诱发效果（反转）

反转：场上的1张魔法或者陷阱卡破坏。

FLIP: Target 1 Spell/Trap Card on the field; destroy that target. -/
def wormApocalypse : Card :=
  { name := "阿波克立普斯异虫", kind := .monster { level := 1, atk := 300, dfn := 200, race := .reptile, attr := .light, trigger := some { when := .flip, effect := .destroySpellTrap } }, series := ["Worm"] }

/-- 巴尔萨斯异虫（Worm Barses）· 光属性 · 爬虫类族 · 3 星 · 攻 1400 / 守 1500 · 效果怪兽 · 密码 15658249 · 诱发效果（通常召唤成功时）

这张卡召唤成功时，把场上守备表示存在的1只怪兽变成表侧攻击表示。

When this card is Normal Summoned: Target 1 Defense Position monster; change that target to face-up Attack Position. -/
def wormBarses : Card :=
  { name := "巴尔萨斯异虫", kind := .monster { level := 3, atk := 1400, dfn := 1500, race := .reptile, attr := .light, trigger := some { when := (.summoned false), effect := .repos true true { dfn := true, down := some true } } }, series := ["Worm"] }

/-- 卡尔塔罗斯异虫（Worm Cartaros）· 光属性 · 爬虫类族 · 4 星 · 攻 1200 / 守 500 · 效果怪兽 · 密码 51043243 · 诱发效果（反转）

反转：从自己卡组把1只4星以下的名字带有「异虫」的爬虫类族怪兽加入手卡。

FLIP: Add 1 Level 4 or lower Reptile-Type "Worm" monster from your Deck to your hand. -/
def wormCartaros : Card :=
  { name := "卡尔塔罗斯异虫", kind := .monster { level := 4, atk := 1200, dfn := 500, race := .reptile, attr := .light, trigger := some { when := .flip, effect := .search { races := [.reptile], series := some "Worm", maxLevel := 4 } false } }, series := ["Worm"] }

/-- 迪米克雷斯异虫（Worm Dimikles）· 光属性 · 爬虫类族 · 4 星 · 攻 1700 / 守 1400 · 效果怪兽 · 密码 88438982 · 诱发效果（反转）

反转：只要这张卡在场上表侧表示存在，这张卡的攻击力·守备力上升300。

FLIP: This card gains 300 ATK and DEF. -/
def wormDimikles : Card :=
  { name := "迪米克雷斯异虫", kind := .monster { level := 4, atk := 1700, dfn := 1400, race := .reptile, attr := .light, trigger := some { when := .flip, effect := .grow { n := 300, dfn := true } } }, series := ["Worm"] }

/-- 风灵使 薇茵（Wynn the Wind Charmer）· 风属性 · 魔法师族 · 3 星 · 攻 500 / 守 1500 · 效果怪兽 · 密码 37744402 · 诱发效果（反转）

①：这张卡反转的场合，以对方场上1只风属性怪兽为对象发动。这只怪兽表侧表示存在期间，得到作为对象的怪兽的控制权。

FLIP: Target 1 WIND monster your opponent controls; take control of that monster while this card is face-up on the field. -/
def wynnTheWindCharmer : Card :=
  { name := "风灵使 薇茵", kind := .monster { level := 3, atk := 500, dfn := 1500, race := .spellcaster, attr := .wind, trigger := some { when := .flip, effect := .control { attrs := [.wind] } { how := .hold } } }, series := ["Charmer"] }

/-- XX-剑士 埃默斯布莱德（XX-Saber Emmersblade）· 地属性 · 昆虫族 · 3 星 · 攻 1300 / 守 800 · 效果怪兽 · 密码 42737833 · 诱发效果（被战斗破坏送去墓地时）

①：这张卡被战斗破坏送去墓地时才能发动。从卡组把1只4星以下的「X-剑士」怪兽特殊召唤。

When this card is destroyed by battle and sent to the GY: You can Special Summon 1 Level 4 or lower "X-Saber" monster from your Deck. -/
def xXSaberEmmersblade : Card :=
  { name := "XX-剑士 埃默斯布莱德", kind := .monster { level := 3, atk := 1300, dfn := 800, race := .insect, attr := .earth, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { series := some "X-Saber", maxLevel := 4 } none, optional := true, canMiss := true } }, series := ["Saber", "X-Saber", "XX-Saber"] }

/-- 黄色零件（Yellow Gadget）· 地属性 · 机械族 · 4 星 · 攻 1200 / 守 1200 · 效果怪兽 · 密码 13839120 · 诱发效果（通常召唤、特殊召唤成功时）

①：这张卡召唤·特殊召唤成功时才能发动。从卡组把1只「绿色零件」加入手卡。

When this card is Normal or Special Summoned: You can add 1 "Green Gadget" from your Deck to your hand. -/
def yellowGadget : Card :=
  { name := "黄色零件", kind := .monster { level := 4, atk := 1200, dfn := 1200, race := .machine, attr := .earth, trigger := some { when := (.spSummoned true false), effect := .search { name := some "绿色零件" } false, optional := true, canMiss := true } }, series := ["Gadget"] }

/-- 妖仙兽 凶旋岚（Yosenju Magat）· 风属性 · 兽族 · 6 星 · 攻 2000 / 守 100 · 效果怪兽 · 密码 49249907 · 诱发效果（通常召唤成功时） · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：这张卡召唤成功的场合才能发动。从卡组把「妖仙兽 凶旋岚」以外的1只「妖仙兽」怪兽特殊召唤。
②：这张卡特殊召唤的回合的结束阶段发动。这张卡回到持有者手卡。

If this card is Normal Summoned: You can Special Summon 1 "Yosenju" monster from your Deck, except "Yosenju Magat". During the End Phase, if this card was Special Summoned this turn: Return it to the hand. -/
def yosenjuMagat : Card :=
  { name := "妖仙兽 凶旋岚", kind := .monster { level := 6, atk := 2000, dfn := 100, race := .beast, attr := .wind, trigger := some { when := (.summoned false), effect := .summonCard .deck { series := some "Yosenju", except := ["妖仙兽 凶旋岚"] } none, optional := true } }, series := ["Yosenju"] }

/-- 雷帝 扎博尔格（Zaborg the Thunder Monarch）· 光属性 · 雷族 · 5 星 · 攻 2400 / 守 1000 · 效果怪兽 · 密码 51945556 · 诱发效果（通常召唤成功时）

①：这张卡上级召唤成功的场合，以场上1只怪兽为对象发动。那只怪兽破坏。

If this card is Tribute Summoned: Target 1 monster on the field; destroy that target. -/
def zaborgTheThunderMonarch : Card :=
  { name := "雷帝 扎博尔格", kind := .monster { level := 5, atk := 2400, dfn := 1000, race := .thunder, attr := .light, trigger := some { when := (.summoned false), effect := .destroyMonster { faceDown := true } } }, series := ["Monarch"] }

/-- 刷拉拉骑士（Zubaba Knight）· 地属性 · 战士族 · 3 星 · 攻 1600 / 守 900 · 效果怪兽 · 密码 97896503 · 诱发效果（攻击的伤害步骤开始时，攻击对象是表侧守备表示的怪兽）

①：这张卡向表侧守备表示怪兽攻击的伤害步骤开始时发动。那只怪兽破坏。

At the start of the Damage Step, if this card attacks a face-up Defense Position monster: Destroy that monster. -/
def zubabaKnight : Card :=
  { name := "刷拉拉骑士", kind := .monster { level := 3, atk := 1600, dfn := 900, race := .warrior, attr := .earth, trigger := some { when := (.clash .start (some true)), effect := .destroyFoe [.defense, .faceDown] { faceDown := true }, cond := (.foe [.defense] {}) } }, series := ["Zubaba"] }

/-- 死亡骆驼（Des Lacooda）· 地属性 · 不死族 · 3 星 · 攻 500 / 守 600 · 效果怪兽 · 密码 2326738 · 诱发效果（反转召唤成功时） · 起动效果

①：自己主要阶段才能发动。这张卡变成里侧守备表示（1回合只有1次）。
②：这张卡反转召唤成功的场合发动。自己从卡组抽1张。

Once per turn: You can change this card to face-down Defense Position. If this card is Flip Summoned: Draw 1 card. -/
def desLacooda : Card :=
  { name := "死亡骆驼", kind := .monster { level := 3, atk := 500, dfn := 600, race := .zombie, attr := .earth, trigger := some { when := .flipSummoned, effect := .draw 1 }, ignition := some { effect := .trig .turnSet, once := true } } }

/-- 花花矮蛋（Humpty Grumpty）· 暗属性 · 不死族 · 3 星 · 攻 1400 / 守 0 · 效果怪兽 · 密码 71415349 · 诱发效果（反转召唤成功时） · 起动效果

①：自己主要阶段才能发动。这张卡变成里侧守备表示（1回合只有1次）。
②：这张卡反转召唤成功的场合发动。这张卡的攻击力直到回合结束时上升800。

Once per turn: You can change this card to face-down Defense Position. If this card is Flip Summoned: It gains 800 ATK until the end of this turn. -/
def humptyGrumpty : Card :=
  { name := "花花矮蛋", kind := .monster { level := 3, atk := 1400, dfn := 0, race := .zombie, attr := .dark, trigger := some { when := .flipSummoned, effect := .grow { n := 800 } }, ignition := some { effect := .trig .turnSet, once := true } } }

/-- 朱罗纪暴龙（Jurrac Tyrannus）· 炎属性 · 恐龙族 · 7 星 · 攻 2500 / 守 1400 · 效果怪兽 · 密码 62701967 · 诱发效果（战斗破坏对方怪兽送去墓地时） · 起动效果

可以把自己场上存在的1只恐龙族怪兽解放，这张卡的攻击力上升500。这张卡战斗破坏对方怪兽送去墓地时，这张卡的攻击力上升300。

You can Tribute 1 Dinosaur monster; this card gains 500 ATK. If this card destroys an opponent's monster by battle and sends it to the GY: This card gains 300 ATK. -/
def jurracTyrannus : Card :=
  { name := "朱罗纪暴龙", kind := .monster { level := 7, atk := 2500, dfn := 1400, race := .dinosaur, attr := .fire, trigger := some { when := (.destroysByBattle true), effect := .grow { n := 300 } }, ignition := some { effect := .trig (.grow { n := 500 }), cost := .tribute 1 { races := [.dinosaur], faceDown := true, others := true } } }, series := ["Jurrac"] }

/-- 美杜莎蠕虫（Medusa Worm）· 地属性 · 岩石族 · 2 星 · 攻 500 / 守 600 · 效果怪兽 · 密码 2694423 · 诱发效果（反转召唤成功时） · 起动效果

这张卡1个回合1次可以变成里侧守备表示。这张卡反转召唤成功时，对方场上1只怪兽破坏。

Once per turn: You can flip this card to face-down Defense Position. If this card is Flip Summoned: Target 1 monster your opponent controls; destroy that target. -/
def medusaWorm : Card :=
  { name := "美杜莎蠕虫", kind := .monster { level := 2, atk := 500, dfn := 600, race := .rock, attr := .earth, trigger := some { when := .flipSummoned, effect := .destroyMonster { side := some .opp, faceDown := true } }, ignition := some { effect := .trig .turnSet, once := true } }, series := ["Worm"] }

/-- 隐形鸟（Stealth Bird）· 暗属性 · 鸟兽族 · 3 星 · 攻 700 / 守 1700 · 效果怪兽 · 密码 3510565 · 诱发效果（反转召唤成功时） · 起动效果

①：自己主要阶段才能发动。这张卡变成里侧守备表示（1回合只有1次）。
②：这张卡反转召唤成功的场合发动。给与对方1000伤害。

Once per turn: You can change this card to face-down Defense Position. When this card is Flip Summoned: Inflict 1000 damage to your opponent. -/
def stealthBird : Card :=
  { name := "隐形鸟", kind := .monster { level := 3, atk := 700, dfn := 1700, race := .wingedBeast, attr := .dark, trigger := some { when := .flipSummoned, effect := .damage 1000 0 }, ignition := some { effect := .trig .turnSet, once := true } } }

/-- 蝗虫的军势（Swarm of Locusts）· 暗属性 · 昆虫族 · 3 星 · 攻 1000 / 守 500 · 效果怪兽 · 密码 41872150 · 诱发效果（反转召唤成功时） · 起动效果

这张卡1个回合可以有1次变回里侧守备表示。这张卡反转召唤成功时，破坏对方场上1张魔法·陷阱卡。

Once per turn: You can change this card to face-down Defense Position. If this card is Flip Summoned: Target 1 Spell/Trap your opponent controls; destroy that target. -/
def swarmOfLocusts : Card :=
  { name := "蝗虫的军势", kind := .monster { level := 3, atk := 1000, dfn := 500, race := .insect, attr := .dark, trigger := some { when := .flipSummoned, effect := .destroyCard { monsters := false, side := some .opp } }, ignition := some { effect := .trig .turnSet, once := true } }, series := ["Swarm of"] }

/-- 圣甲虫群（Swarm of Scarabs）· 暗属性 · 昆虫族 · 3 星 · 攻 500 / 守 1000 · 效果怪兽 · 密码 15383415 · 诱发效果（反转召唤成功时） · 起动效果

这张卡1个回合可以有1次变回里侧守备表示。这张卡反转召唤成功时，破坏对方场上1只怪兽。

Once per turn: You can change this card to face-down Defense Position. If this card is Flip Summoned: Target 1 monster your opponent controls; destroy that target. -/
def swarmOfScarabs : Card :=
  { name := "圣甲虫群", kind := .monster { level := 3, atk := 500, dfn := 1000, race := .insect, attr := .dark, trigger := some { when := .flipSummoned, effect := .destroyMonster { side := some .opp, faceDown := true } }, ignition := some { effect := .trig .turnSet, once := true } }, series := ["Swarm of"] }

/-- 正义盟军 周期解读虫（Ally of Justice Cycle Reader）· 暗属性 · 机械族 · 3 星 · 攻 1000 / 守 1000 · 调整 · 效果怪兽 · 密码 8233522 · 手坑

把这张卡从手卡丢弃去墓地发动。选择对方墓地存在的最多2只光属性怪兽从游戏中除外。这个效果在对方回合也能发动。

(Quick Effect): You can discard this card to the GY, then target up to 2 LIGHT monsters in your opponent's GY; banish those targets. -/
def allyOfJusticeCycleReader : Card :=
  { name := "正义盟军 周期解读虫", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .machine, attr := .dark, tuner := true, handTrap := some (.free, (.banishGraves { attrs := [.light] } 2)) }, series := ["Ally of Justice"] }

/-- 爆裂兽（Assault Beast）· 地属性 · 兽战士族 · 4 星 · 攻 1900 / 守 1200 · 效果怪兽 · 密码 3431737 · 从手卡发动的起动效果

①：把这张卡从手卡丢弃去墓地才能发动。从卡组把1张「爆裂模式」加入手卡。

You can discard this card to the GY; add 1 "Assault Mode Activate" from your Deck to your hand. -/
def assaultBeast : Card :=
  { name := "爆裂兽", kind := .monster { level := 4, atk := 1900, dfn := 1200, race := .beastWarrior, attr := .earth, handTrap := some (.main, (.search { name := some "爆裂模式", sort := .trap none } false false)) } }

/-- 护罩共鸣者（Barrier Resonator）· 光属性 · 恶魔族 · 1 星 · 攻 300 / 守 800 · 调整 · 效果怪兽 · 密码 89127526 · 手坑

把这张卡从手卡送去墓地，选择自己场上表侧表示存在的1只调整发动。选择的怪兽在这个回合不会被战斗破坏，选择的怪兽的战斗发生的对自己的战斗伤害变成0。这个效果在对方回合也能发动。

(Quick Effect): You can send this card from your hand to the GY, then target 1 Tuner you control; this turn, it cannot be destroyed by battle, also you take no battle damage from attacks involving it. -/
def barrierResonator : Card :=
  { name := "护罩共鸣者", kind := .monster { level := 1, atk := 300, dfn := 800, race := .fiend, attr := .light, tuner := true, handTrap := some (.free, (.ward (.one { type := some .tuner, side := some .mine } false) [{ battle := true, calm := true }])) }, series := ["Resonator"] }

/-- D.D.乌鸦（D.D. Crow）· 暗属性 · 鸟兽族 · 1 星 · 攻 100 / 守 100 · 效果怪兽 · 密码 24508238 · 手坑

①：自己·对方回合，把这张卡从手卡丢弃去墓地，以对方墓地1张卡为对象才能发动。那张卡除外。

(Quick Effect): You can discard this card to the GY, then target 1 card in your opponent's GY; banish that target. -/
def dDCrow : Card :=
  { name := "D.D.乌鸦", kind := .monster { level := 1, atk := 100, dfn := 100, race := .wingedBeast, attr := .dark, handTrap := some (.free, (.banishGrave { sort := .any })) }, series := ["D.D."] }

/-- 嗜杀恐龙（Destroyersaurus）· 地属性 · 恐龙族 · 4 星 · 攻 1800 / 守 1100 · 效果怪兽 · 密码 80186010 · 从手卡发动的起动效果

把这张卡从手卡丢弃去墓地。从卡组把1张「侏罗纪世界」加入手卡。

You can discard this card to the GY; add 1 "Jurassic World" from your Deck to your hand. -/
def destroyersaurus : Card :=
  { name := "嗜杀恐龙", kind := .monster { level := 4, atk := 1800, dfn := 1100, race := .dinosaur, attr := .earth, handTrap := some (.main, (.search { name := some "侏罗纪世界", sort := .spell none } false false)) }, series := ["Field Searcher"] }

/-- 电虫（Electric Virus）· 光属性 · 雷族 · 3 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 24725825 · 从手卡发动的起动效果

①：把这张卡从手卡丢弃去墓地，以对方场上1只龙族·机械族怪兽为对象才能发动。那只龙族·机械族怪兽的控制权直到结束阶段得到。

You can discard this card to the GY, then target 1 Machine or Dragon monster your opponent controls; take control of that target until the End Phase. -/
def electricVirus : Card :=
  { name := "电虫", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .thunder, attr := .light, handTrap := some (.main, (.control { races := [.machine, .dragon] })) }, series := ["Worm"] }

/-- 炎狱婴儿（Flamvell Baby）· 炎属性 · 炎族 · 1 星 · 攻 800 / 守 200 · 调整 · 效果怪兽 · 密码 13761956 · 从手卡发动的起动效果

自己的主要阶段时，把这张卡从手卡送去墓地发动。自己场上表侧表示存在的1只炎属性怪兽的攻击力上升400。

You can send this card from your hand to the GY, then target 1 FIRE monster you control; that target gains 400 ATK. -/
def flamvellBaby : Card :=
  { name := "炎狱婴儿", kind := .monster { level := 1, atk := 800, dfn := 200, race := .pyro, attr := .fire, tuner := true, handTrap := some (.main, (.pump { f := { attrs := [.fire], side := some .mine }, n := 400 })) }, series := ["Flamvell"] }

/-- 垃圾食人魔（Garbage Ogre）· 暗属性 · 恶魔族 · 3 星 · 攻 800 / 守 1300 · 效果怪兽 · 密码 18698739 · 从手卡发动的起动效果（1 回合 1 次）

自己的主要阶段时，把这张卡从手卡送去墓地才能发动。从卡组把1只「垃圾王」加入手卡。「垃圾食人魔」的效果1回合只能使用1次。

You can send this card from your hand to the Graveyard; add 1 "Garbage Lord" from your Deck to your hand. You can only use the effect of "Garbage Ogre" once per turn. -/
def garbageOgre : Card :=
  { name := "垃圾食人魔", kind := .monster { level := 3, atk := 800, dfn := 1300, race := .fiend, attr := .dark, handTrap := some (.main, (.search { name := some "垃圾王" } false false)) }, series := ["Garbage"], once := true }

/-- 守墓的司令官（Gravekeeper's Commandant）· 地属性 · 魔法师族 · 4 星 · 攻 1600 / 守 1500 · 效果怪兽 · 密码 17393207 · 从手卡发动的起动效果

把这张卡从手卡丢弃去墓地才能发动。从卡组把1张「王家长眠之谷」加入手卡。

You can discard this card to the GY; add 1 "Necrovalley" from your Deck to your hand. -/
def gravekeepersCommandant : Card :=
  { name := "守墓的司令官", kind := .monster { level := 4, atk := 1600, dfn := 1500, race := .spellcaster, attr := .earth, handTrap := some (.main, (.search { name := some "王家长眠之谷", sort := .spell none } false false)) }, series := ["Gravekeeper's", "Field Searcher"] }

/-- 羽翼棉花（Hanewata）· 光属性 · 天使族 · 1 星 · 攻 200 / 守 300 · 调整 · 效果怪兽 · 密码 20450925 · 手坑

①：把这张卡从手卡丢弃才能发动。这个回合，自己受到的效果伤害变成0。这个效果在对方回合也能发动。

(Quick Effect): You can discard this card; you take no effect damage this turn. -/
def hanewata : Card :=
  { name := "羽翼棉花", kind := .monster { level := 1, atk := 200, dfn := 300, race := .fairy, attr := .light, tuner := true, handTrap := some (.free, (.relief { hurt := some { battle := false } })) } }

/-- 赫卡忒利斯（Hecatrice）· 光属性 · 天使族 · 4 星 · 攻 1500 / 守 1100 · 效果怪兽 · 密码 74968065 · 从手卡发动的起动效果

①：自己主要阶段把这张卡从手卡丢弃去墓地才能发动。从卡组把1张「神之居城-瓦尔哈拉」加入手卡。

You can discard this card to the GY; add 1 "Valhalla, Hall of the Fallen" from your Deck to your hand. -/
def hecatrice : Card :=
  { name := "赫卡忒利斯", kind := .monster { level := 4, atk := 1500, dfn := 1100, race := .fairy, attr := .light, handTrap := some (.main, (.search { name := some "神之居城-瓦尔哈拉", sort := .spell none } false false)) } }

/-- 英豪挑战者 剑盾兵（Heroic Challenger - Swordshield）· 地属性 · 战士族 · 4 星 · 攻 0 / 守 2000 · 效果怪兽 · 密码 52370835 · 手坑（自己场上有「Heroic」怪兽）

自己场上有名字带有「英豪」的怪兽存在的场合，把这张卡从手卡送去墓地才能发动。这个回合，战斗发生的对自己的战斗伤害变成0，自己场上的名字带有「英豪」的怪兽不会被战斗破坏。这个效果在对方回合也能发动。

During either player's turn, if you control a face-up "Heroic" monster: You can send this card from your hand to the Graveyard; for the rest of this turn, you take no Battle Damage and "Heroic" monsters you control cannot be destroyed by battle. -/
def heroicChallengerSwordshield : Card :=
  { name := "英豪挑战者 剑盾兵", kind := .monster { level := 4, atk := 0, dfn := 2000, race := .warrior, attr := .earth, handTrap := some (.free, (.relief { avoid := true, field := some ({ series := some "Heroic" }, { battle := true }) })) }, series := ["Heroic", "Heroic Challenger"], ifControl := [{ filter := { series := some "Heroic" } }] }

/-- 栗子球（Kuriboh）· 暗属性 · 恶魔族 · 1 星 · 攻 300 / 守 200 · 效果怪兽 · 密码 40640057 · 手坑

①：对方怪兽的攻击要让自己受到战斗伤害的伤害计算时，把这张卡从手卡丢弃才能发动。那次战斗发生的对自己的战斗伤害变成0。

During damage calculation, if your opponent's monster attacks (Quick Effect): You can discard this card; you take no battle damage from that battle. -/
def kuriboh : Card :=
  { name := "栗子球", kind := .monster { level := 1, atk := 300, dfn := 200, race := .fiend, attr := .dark, handTrap := some (.damageCalc, .noBattleDamage) }, series := ["Kuriboh"] }

/-- 傀儡虫（Marionette Mite）· 暗属性 · 昆虫族 · 3 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 87514539 · 从手卡发动的起动效果

①：把这张卡从手卡丢弃去墓地，以对方场上1只恶魔族·不死族怪兽为对象才能发动。那只恶魔族·不死族怪兽的控制权直到结束阶段得到。

You can discard this card to the GY, then target 1 Fiend or Zombie monster your opponent controls; take control of that target until the End Phase. -/
def marionetteMite : Card :=
  { name := "傀儡虫", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .insect, attr := .dark, handTrap := some (.main, (.control { races := [.fiend, .zombie] })) } }

/-- 傀儡植物（Puppet Plant）· 地属性 · 植物族 · 3 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 51119924 · 从手卡发动的起动效果

把这张卡从手卡丢弃去墓地。直到这个回合的结束阶段时，得到对方场上表侧表示存在的1只战士族或者魔法师族怪兽的控制权。

You can discard this card to the GY, then target 1 Warrior or Spellcaster monster your opponent controls; take control of that target until the End Phase. -/
def puppetPlant : Card :=
  { name := "傀儡植物", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .plant, attr := .earth, handTrap := some (.main, (.control { races := [.warrior, .spellcaster] })) }, series := ["Puppet"] }

/-- 红莲守卫者（Red Gardna）· 炎属性 · 恶魔族 · 4 星 · 攻 0 / 守 2000 · 效果怪兽 · 密码 72318602 · 手坑（自己场上有「Red Dragon Archfiend」怪兽）

①：自己场上有「红莲魔」怪兽存在，对方的魔法·陷阱·怪兽的效果发动时，把这张卡从手卡送去墓地才能发动。这个回合，自己场上的怪兽不会被对方的效果破坏。

During either player's turn, when your opponent activates a card or effect while you control a "Red Dragon Archfiend" monster: You can send this card from your hand to the Graveyard; this turn, monsters you control cannot be destroyed by your opponent's card effects. -/
def redGardna : Card :=
  { name := "红莲守卫者", kind := .monster { level := 4, atk := 0, dfn := 2000, race := .fiend, attr := .fire, handTrap := some ((.chaining { opp := true, card := some { sort := .any }, monster := true, other := true }), (.ward (.field { faceDown := true }) [{ destroy := true, foe := true }])) }, ifControl := [{ filter := { series := some "Red Dragon Archfiend" } }] }

/-- 速攻稻草人（Swift Scarecrow）· 地属性 · 机械族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 18964575 · 手坑

①：对方回合的直接攻击宣言时，把这张卡从手卡丢弃才能发动。那次攻击无效。那之后，战斗阶段结束。

When an opponent's monster declares a direct attack (Quick Effect): You can discard this card; negate the attack, then end the Battle Phase. -/
def swiftScarecrow : Card :=
  { name := "速攻稻草人", kind := .monster { level := 1, atk := 0, dfn := 0, race := .machine, attr := .earth, handTrap := some ((.attack true), (.negateAttack true .none false)) } }

/-- 亚特兰蒂斯的战士（Warrior of Atlantis）· 水属性 · 水族 · 4 星 · 攻 1900 / 守 1200 · 效果怪兽 · 密码 43797906 · 从手卡发动的起动效果

①：把这张卡从手卡丢弃去墓地才能发动。从卡组把1张「传说之都 亚特兰蒂斯」加入手卡。

You can discard this card to the GY; add 1 "A Legendary Ocean" from your Deck to your hand. -/
def warriorOfAtlantis : Card :=
  { name := "亚特兰蒂斯的战士", kind := .monster { level := 4, atk := 1900, dfn := 1200, race := .aqua, attr := .water, handTrap := some (.main, (.search { name := some "传说之都 亚特兰蒂斯", sort := .spell none } false false)) }, series := ["Field Searcher"] }

/-- 光角幻兔（Al-Lumi'raj）· 风属性 · 幻龙族 · 3 星 · 攻 1600 / 守 1000 · 调整 · 效果怪兽 · 密码 25795273 · 场上的怪兽攻击力·守备力下降 300 × 自己的等级，场上的怪兽攻击力·守备力下降 300 × 自己的阶级

①：只要这张卡在怪兽区域存在，场上的怪兽的攻击力·守备力下降那怪兽的等级或者阶级×300。

All monsters on the field lose ATK and DEF equal to their own Level/Rank x 300. -/
def alLumiraj : Card :=
  { name := "光角幻兔", kind := .monster { level := 3, atk := 1600, dfn := 1000, race := .wyrm, attr := .wind, fluxes := [{ atkDown := 300, defDown := 300, per := some { f := {}, me := true, sum := some .level } }, { atkDown := 300, defDown := 300, per := some { f := {}, me := true, sum := some .rank } }], tuner := true } }

/-- 正义盟军 雷剑兵（Ally of Justice Garadholg）· 暗属性 · 机械族 · 4 星 · 攻 1600 / 守 400 · 效果怪兽 · 密码 25771826 · 这张卡和光属性的表侧表示怪兽战斗的场合，伤害步骤内攻击力上升 200

这张卡和光属性怪兽进行战斗的场合，伤害步骤内这张卡的攻击力上升200。

If this card battles a LIGHT monster, it gains 200 ATK during the Damage Step only. -/
def allyOfJusticeGaradholg : Card :=
  { name := "正义盟军 雷剑兵", kind := .monster { level := 4, atk := 1600, dfn := 400, race := .machine, attr := .dark, inBattle := [{ when := (.battlesAttr [.light]), atkUp := 200 }] }, series := ["Ally of Justice"] }

/-- 正义盟军 D.D.阻隔虫（Ally of Justice Quarantine）· 暗属性 · 机械族 · 4 星 · 攻 1700 / 守 1200 · 效果怪兽 · 密码 72845813 · 双方不能把光属性怪兽特殊召唤

只要这张卡在场上表侧表示存在，双方不能把光属性怪兽特殊召唤。

Neither player can Special Summon LIGHT monsters. -/
def allyOfJusticeQuarantine : Card :=
  { name := "正义盟军 D.D.阻隔虫", kind := .monster { level := 4, atk := 1700, dfn := 1200, race := .machine, attr := .dark, spLock := some { noSpecial := true, spExcept := some { notAttrs := [.light] } } }, series := ["Ally of Justice", "D.D."] }

/-- 正义盟军 风哮怪（Ally of Justice Rudra）· 暗属性 · 机械族 · 5 星 · 攻 1900 / 守 1200 · 效果怪兽 · 密码 52265835 · 这张卡和光属性的表侧表示怪兽战斗的场合，伤害步骤内攻击力上升 700

这张卡和光属性怪兽进行战斗的场合，伤害步骤内这张卡的攻击力上升700。

If this card battles a LIGHT monster, it gains 700 ATK during the Damage Step only. -/
def allyOfJusticeRudra : Card :=
  { name := "正义盟军 风哮怪", kind := .monster { level := 5, atk := 1900, dfn := 1200, race := .machine, attr := .dark, inBattle := [{ when := (.battlesAttr [.light]), atkUp := 700 }] }, series := ["Ally of Justice"] }

/-- 森之圣兽 羊驼驯鹿（Alpacaribou, Mystical Beast of the Forest）· 地属性 · 兽族 · 7 星 · 攻 2700 / 守 2100 · 效果怪兽 · 密码 77797992 · 这张卡攻击表示时，自己场上表侧攻击表示的 `{ races := [.wingedBeast, .insect, .plant], side := some .mine, defense := some false }` 怪兽不会被战斗破坏；这张卡守备表示时，自己场上表侧守备表示的 `{ races := [.wingedBeast, .insect, .plant], side := some .mine, defense := some true }` 怪兽不能成为效果的对象、不会被效果破坏

这张卡得到这张卡的表示形式的以下效果。
●攻击表示：自己场上表侧攻击表示存在的鸟兽族·昆虫族·植物族怪兽不会被战斗破坏。
●守备表示：自己场上表侧守备表示存在的鸟兽族·昆虫族·植物族怪兽不会成为卡的效果的对象，不会被卡的效果破坏。

● While in Attack Position: Attack Position Winged Beast, Insect, and Plant-Type monsters you control cannot be destroyed by battle.
● While in Defense Position: Defense Position Winged Beast, Insect, and Plant-Type monsters you control cannot be targeted by, or be destroyed by, card effects. -/
def alpacaribouMysticalBeastOfTheForest : Card :=
  { name := "森之圣兽 羊驼驯鹿", kind := .monster { level := 7, atk := 2700, dfn := 2100, race := .beast, attr := .earth, shields := [{ f := { races := [.wingedBeast, .insect, .plant], side := some .mine, defense := some false }, pos := some .attack, ward := { battle := true } }, { f := { races := [.wingedBeast, .insect, .plant], side := some .mine, defense := some true }, pos := some .defense, ward := { target := true, destroy := true } }] }, series := ["Mystical Beast of the Forest"] }

/-- 幻变骚灵·延迟菲芬尼拉（Altergeist Fifinellag）· 暗属性 · 魔法师族 · 2 星 · 攻 0 / 守 1000 · 调整 · 效果怪兽 · 密码 12977245 · 自己场上同名卡以外的表侧表示的 `{ series := some "Altergeist" }` 怪兽不能成为对方的效果的对象、对方不能选择它们作为攻击对象

①：只要这张卡在怪兽区域存在，对方不能选择「幻变骚灵·延迟菲芬尼拉」以外的自己场上的「幻变骚灵」怪兽作为攻击对象，也不能作为效果的对象。

Monsters your opponent controls cannot target "Altergeist" monsters you control for attacks, except "Altergeist Fifinellag", also your opponent cannot target "Altergeist" monsters you control with card effects, except "Altergeist Fifinellag". -/
def altergeistFifinellag : Card :=
  { name := "幻变骚灵·延迟菲芬尼拉", kind := .monster { level := 2, atk := 0, dfn := 1000, race := .spellcaster, attr := .dark, shields := [{ f := { series := some "Altergeist", side := some .mine }, others := true, ward := { target := true, foe := true } }], screen := some (.unlike { series := some "Altergeist" }), tuner := true }, series := ["Altergeist"] }

/-- 亚马逊格斗战士（Amazoness Fighter）· 地属性 · 战士族 · 4 星 · 攻 1500 / 守 1300 · 效果怪兽 · 密码 55821894 · 这张卡进行的战斗中自己不受战斗伤害

这张卡进行战斗时，这张卡的控制者所受的战斗伤害为零。

You take no battle damage from attacks involving this card. -/
def amazonessFighter : Card :=
  { name := "亚马逊格斗战士", kind := .monster { level := 4, atk := 1500, dfn := 1300, race := .warrior, attr := .earth, noBattleDamage := true }, series := ["Amazoness"] }

/-- 亚马逊圣战士（Amazoness Paladin）· 地属性 · 战士族 · 4 星 · 攻 1700 / 守 300 · 效果怪兽 · 密码 47480070 · 自己场上每有 1 只 `{ series := some "Amazoness" }` 怪兽攻击力上升 100

自己场上每存在1张名称中含有「亚马逊」的怪兽卡，这张卡的攻击力上升100点。

Gains 100 ATK for each "Amazoness" monster you control. -/
def amazonessPaladin : Card :=
  { name := "亚马逊圣战士", kind := .monster { level := 4, atk := 1700, dfn := 300, race := .warrior, attr := .earth, atkPer := some { f := { series := some "Amazoness" }, n := 100, myField := true } }, series := ["Amazoness"] }

/-- 亚马逊女王（Amazoness Queen）· 地属性 · 战士族 · 6 星 · 攻 2400 / 守 1800 · 效果怪兽 · 密码 15951532 · 自己场上表侧表示的 `{ series := some "Amazoness", side := some .mine }` 怪兽不会被战斗破坏

①：只要这张卡在怪兽区域存在，自己的「亚马逊」怪兽不会被战斗破坏。

"Amazoness" monsters you control cannot be destroyed by battle. -/
def amazonessQueen : Card :=
  { name := "亚马逊女王", kind := .monster { level := 6, atk := 2400, dfn := 1800, race := .warrior, attr := .earth, shields := [{ f := { series := some "Amazoness", side := some .mine } }] }, series := ["Amazoness"] }

/-- 古代的齿车（Ancient Gear）· 地属性 · 机械族 · 2 星 · 攻 100 / 守 800 · 效果怪兽 · 密码 31557782 · 召唤规则的特殊召唤（自己场上有表侧表示的 `{ name := some "古代的齿车" }` 怪兽，只能表侧攻击表示）

自己场上有「古代的齿车」表侧表示存在时，这张卡可以从手卡以攻击表示特殊召唤。

If you control an "Ancient Gear", you can Special Summon this card (from your hand) in Attack Position. -/
def ancientGear : Card :=
  { name := "古代的齿车", kind := .monster { level := 2, atk := 100, dfn := 800, race := .machine, attr := .earth, proc := some { cond := .control { name := some "古代的齿车" } 1 false, pos := some .attack } }, series := ["Ancient Gear"] }

/-- 古代的机械巨人（Ancient Gear Golem）· 地属性 · 机械族 · 8 星 · 攻 3000 / 守 3000 · 效果怪兽 · 密码 83104731 · 不能特殊召唤、这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动、贯穿

这张卡不能特殊召唤。
①：这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动。
②：这张卡向守备表示怪兽攻击的场合，给与对方为攻击力超过那个守备力的数值的战斗伤害。

Cannot be Special Summoned. If this card attacks, your opponent cannot activate any Spell/Trap Cards until the end of the Damage Step. If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def ancientGearGolem : Card :=
  { name := "古代的机械巨人", kind := .monster { level := 8, atk := 3000, dfn := 3000, race := .machine, attr := .earth, noSpecial := true, noSTOnAttack := true, piercing := true }, series := ["Ancient Gear", "Ancient Gear Golem"] }

/-- 古代的机械士兵（Ancient Gear Soldier）· 地属性 · 机械族 · 4 星 · 攻 1300 / 守 1300 · 效果怪兽 · 密码 56094445 · 这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动

①：这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动。

If this card attacks, your opponent cannot activate any Spell/Trap Cards until the end of the Damage Step. -/
def ancientGearSoldier : Card :=
  { name := "古代的机械士兵", kind := .monster { level := 4, atk := 1300, dfn := 1300, race := .machine, attr := .earth, noSTOnAttack := true }, series := ["Ancient Gear"] }

/-- 水之精灵 阿库艾丽娅（Aqua Spirit）· 水属性 · 水族 · 4 星 · 攻 1600 / 守 1200 · 效果怪兽 · 密码 40916023 · 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.water] }]`） · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡不能通常召唤。从自己墓地把1只水属性怪兽除外的场合可以特殊召唤。
①：对方准备阶段，以对方场上1只表侧表示怪兽为对象才能发动。那只对方的表侧表示怪兽的表示形式变更。这个回合，那只怪兽不能把表示形式变更。

Cannot be Normal Summoned/Set. Must first be Special Summoned (from your hand) by banishing 1 WATER monster from your GY. Once per turn, during your opponent's Standby Phase: You can target 1 face-up monster your opponent controls; change that target's battle position, and if you do, it cannot change its battle position for the rest of this turn. -/
def aquaSpirit : Card :=
  { name := "水之精灵 阿库艾丽娅", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .aqua, attr := .water, nomi := true, proc := some { cost := .banish [{ attrs := [.water] }] } }, series := ["Attribute Spirit"] }

/-- 海皇的突击兵（Atlantean Attack Squad）· 水属性 · 海龙族 · 3 星 · 攻 1400 / 守 0 · 效果怪兽 · 密码 8078366 · 自己场上有这张卡以外的鱼族海龙族水族怪兽的场合，这张卡攻击力上升 800

自己场上有这张卡以外的鱼族·海龙族·水族怪兽存在的场合，这张卡的攻击力上升800。

This card gains 800 ATK while you control a face-up Fish, Sea Serpent, or Aqua-Type monster other than this card. -/
def atlanteanAttackSquad : Card :=
  { name := "海皇的突击兵", kind := .monster { level := 3, atk := 1400, dfn := 0, race := .seaSerpent, attr := .water, fluxes := [{ me := true, atkUp := 800, whens := [.count { f := { races := [.fish, .seaSerpent, .aqua] }, myField := true, other := true } 1] }] }, series := ["Atlantean"] }

/-- 巨斧龙人（Axe Dragonute）· 暗属性 · 龙族 · 4 星 · 攻 2000 / 守 1200 · 效果怪兽 · 密码 84914462 · 攻击的场合伤害步骤结束时变成守备表示

①：这张卡攻击的场合，伤害步骤结束时变成守备表示。

If this card attacks, it is changed to Defense Position at the end of the Damage Step. -/
def axeDragonute : Card :=
  { name := "巨斧龙人", kind := .monster { level := 4, atk := 2000, dfn := 1200, race := .dragon, attr := .dark, defAfterAttack := true } }

/-- 备份秘书（Backup Secretary）· 光属性 · 电子界族 · 3 星 · 攻 1200 / 守 800 · 效果怪兽 · 密码 63528891 · 召唤规则的特殊召唤（自己场上有表侧表示的 `{ races := [.cyberse] }` 怪兽，1 回合 1 次）

这个卡名的①的方法的特殊召唤1回合只能有1次。
①：自己场上有电子界族怪兽存在的场合，这张卡可以从手卡特殊召唤。

If you control a Cyberse monster, you can Special Summon this card (from your hand). You can only Special Summon "Backup Secretary" once per turn this way. -/
def backupSecretary : Card :=
  { name := "备份秘书", kind := .monster { level := 3, atk := 1200, dfn := 800, race := .cyberse, attr := .light, proc := some { cond := .control { races := [.cyberse] } 1 false, once := true } }, series := ["Backup"] }

/-- 深渊之结界像（Barrier Statue of the Abyss）· 暗属性 · 恶魔族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 84478195 · 双方不能把暗属性以外的怪兽特殊召唤

①：只要这张卡在怪兽区域存在，双方不是暗属性怪兽不能特殊召唤。

Neither player can Special Summon monsters, except DARK monsters. -/
def barrierStatueOfTheAbyss : Card :=
  { name := "深渊之结界像", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .fiend, attr := .dark, spLock := some { noSpecial := true, spExcept := some { attrs := [.dark] } } }, series := ["Barrier Statue"] }

/-- 干旱之结界像（Barrier Statue of the Drought）· 地属性 · 岩石族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 19740112 · 双方不能把地属性以外的怪兽特殊召唤

①：只要这张卡在怪兽区域存在，双方不是地属性怪兽不能特殊召唤。

Neither player can Special Summon monsters, except EARTH monsters. -/
def barrierStatueOfTheDrought : Card :=
  { name := "干旱之结界像", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .rock, attr := .earth, spLock := some { noSpecial := true, spExcept := some { attrs := [.earth] } } }, series := ["Barrier Statue"] }

/-- 闪光之结界像（Barrier Statue of the Heavens）· 光属性 · 天使族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 46145256 · 双方不能把光属性以外的怪兽特殊召唤

①：只要这张卡在怪兽区域存在，双方不是光属性怪兽不能特殊召唤。

Neither player can Special Summon monsters, except LIGHT monsters. -/
def barrierStatueOfTheHeavens : Card :=
  { name := "闪光之结界像", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .fairy, attr := .light, spLock := some { noSpecial := true, spExcept := some { attrs := [.light] } } }, series := ["Barrier Statue"] }

/-- 业火之结界像（Barrier Statue of the Inferno）· 炎属性 · 炎族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 47961808 · 双方不能把炎属性以外的怪兽特殊召唤

①：只要这张卡在怪兽区域存在，双方不是炎属性怪兽不能特殊召唤。

Neither player can Special Summon monsters, except FIRE monsters. -/
def barrierStatueOfTheInferno : Card :=
  { name := "业火之结界像", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .pyro, attr := .fire, spLock := some { noSpecial := true, spExcept := some { attrs := [.fire] } } }, series := ["Barrier Statue"] }

/-- 烈风之结界像（Barrier Statue of the Stormwinds）· 风属性 · 鸟兽族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 73356503 · 双方不能把风属性以外的怪兽特殊召唤

①：只要这张卡在怪兽区域存在，双方不是风属性怪兽不能特殊召唤。

Neither player can Special Summon monsters, except WIND monsters. -/
def barrierStatueOfTheStormwinds : Card :=
  { name := "烈风之结界像", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .wingedBeast, attr := .wind, spLock := some { noSpecial := true, spExcept := some { attrs := [.wind] } } }, series := ["Barrier Statue"] }

/-- 豪雨之结界像（Barrier Statue of the Torrent）· 水属性 · 水族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 10963799 · 双方不能把水属性以外的怪兽特殊召唤

只要这张卡在场上表侧表示存在，双方不能把水属性以外的怪兽特殊召唤。

Neither player can Special Summon monsters, except WATER monsters. -/
def barrierStatueOfTheTorrent : Card :=
  { name := "豪雨之结界像", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .aqua, attr := .water, spLock := some { noSpecial := true, spExcept := some { attrs := [.water] } } }, series := ["Barrier Statue"] }

/-- 电池人-单三型（Batteryman AA）· 光属性 · 雷族 · 3 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 63142001 · 自己场上的「Batteryman AA」都是攻击表示的场合，这张卡攻击力上升 1000 × 自己场上的「Batteryman AA」怪兽的数量；自己场上的「Batteryman AA」都是守备表示的场合，这张卡守备力上升 1000 × 自己场上的「Batteryman AA」怪兽的数量

●自己场上的「电池人-单三型」全部攻击表示的场合，每存在1张「电池人-单三型」这张卡的攻击力上升1000。
●自己场上的「电池人-单三型」全部守备表示的场合，每存在1张「电池人-单三型」这张卡的守备力上升1000。

If all "Batteryman AA"(s) you control are in Attack Position, this card gains 1000 ATK for each. If all "Batteryman AA"(s) you control are in Defense Position, this card gains 1000 DEF for each. -/
def batterymanAA : Card :=
  { name := "电池人-单三型", kind := .monster { level := 3, atk := 0, dfn := 0, race := .thunder, attr := .light, fluxes := [{ me := true, atkUp := 1000, per := some { f := { name := some "电池人-单三型" }, myField := true }, whens := [.count { f := { name := some "电池人-单三型" }, myField := true, stance := some true } 0 (some 0)], fixed := true }, { me := true, defUp := 1000, per := some { f := { name := some "电池人-单三型" }, myField := true }, whens := [.count { f := { name := some "电池人-单三型" }, myField := true, stance := some false } 0 (some 0)], fixed := true }] }, series := ["Batteryman"] }

/-- 电池人-单二型（Batteryman C）· 光属性 · 雷族 · 2 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 19733961 · 自己场上的「Batteryman C」都是攻击表示的场合，自己场上表侧表示的 `{ races := [.machine], side := some .mine }` 怪兽攻击力上升 500；自己场上的「Batteryman C」都是守备表示的场合，自己场上表侧表示的 `{ races := [.machine], side := some .mine }` 怪兽守备力上升 500

●当自己场上的「电池人-单二型」全部攻击表示的场合：每有1只「电池人-单二型」，自己场上的全部机械族怪兽攻击力上升500。
●当自己场上的「电池人-单二型」全部守备表示的场合：每有1只「电池人-单二型」，自己场上的全部机械族怪兽守备力上升500。

If all "Batteryman C"(s) you control are in Attack Position, all Machine-Type monsters you control gain 500 ATK for each "Batteryman C" you control. If all "Batteryman C"(s) you control are in Defense Position, all Machine-Type monsters you control gain 500 DEF for each "Batteryman C" you control. -/
def batterymanC : Card :=
  { name := "电池人-单二型", kind := .monster { level := 2, atk := 0, dfn := 0, race := .thunder, attr := .light, fluxes := [{ f := { races := [.machine], side := some .mine }, atkUp := 500, whens := [.count { f := { name := some "电池人-单二型" }, myField := true, stance := some true } 0 (some 0)], fixed := true }, { f := { races := [.machine], side := some .mine }, defUp := 500, whens := [.count { f := { name := some "电池人-单二型" }, myField := true, stance := some false } 0 (some 0)], fixed := true }] }, series := ["Batteryman"] }

/-- 恶魔青蛙（Beelze Frog）· 水属性 · 水族 · 3 星 · 攻 1200 / 守 800 · 效果怪兽 · 密码 49522489 · 自己墓地每有 1 只 `{ name := some "恶魂邪苦止" }` 怪兽攻击力上升 300

这张卡的攻击力上升自己墓地存在的「恶魂邪苦止」的数量×300的数值。

This card gains 300 ATK for each "T.A.D.P.O.L.E." in your Graveyard. -/
def beelzeFrog : Card :=
  { name := "恶魔青蛙", kind := .monster { level := 3, atk := 1200, dfn := 800, race := .aqua, attr := .water, atkPer := some { f := { name := some "恶魂邪苦止" }, n := 300, myGrave := true } }, series := ["Frog"] }

/-- 暗之侯爵 彼列（Belial - Marquis of Darkness）· 暗属性 · 恶魔族 · 8 星 · 攻 2800 / 守 2400 · 效果怪兽 · 密码 33655493 · 自己场上同名卡以外的表侧表示的怪兽不能成为对方的魔法·陷阱卡的效果的对象、对方不能选择它们作为攻击对象

只要这张卡在场上表侧表示存在，对方不能选择「暗之侯爵 彼列」以外的自己场上表侧表示存在的怪兽作为攻击对象，也不能作为魔法·陷阱卡的效果的对象。

Your opponent cannot target any face-up monster you control, except "Belial - Marquis of Darkness", for an attack, or with Spell/Trap effects. -/
def belialMarquisOfDarkness : Card :=
  { name := "暗之侯爵 彼列", kind := .monster { level := 8, atk := 2800, dfn := 2400, race := .fiend, attr := .dark, shields := [{ f := { side := some .mine }, others := true, ward := { target := true, foe := true, kinds := [.spell, .trap] } }], screen := some (.unlike {}) } }

/-- 巨角猛犸（Big-Tusked Mammoth）· 地属性 · 兽族 · 5 星 · 攻 2000 / 守 1000 · 效果怪兽 · 密码 59380081 · 对方场上的怪兽在召唤·反转召唤·特殊召唤的回合不能攻击

只要这张卡在场上表侧表示存在，对方场上怪兽召唤·反转召唤·特殊召唤的回合不能攻击。

Monsters your opponent controls cannot attack the turn they are Summoned. -/
def bigTuskedMammoth : Card :=
  { name := "巨角猛犸", kind := .monster { level := 5, atk := 2000, dfn := 1000, race := .beast, attr := .earth, lockAttack := some { side := some .opp, fresh := true } } }

/-- 咬噬龙（Bitelon）· 水属性 · 爬虫类族 · 6 星 · 攻 2400 / 守 1000 · 效果怪兽 · 密码 44702857 · 贯穿

这张卡攻击守备表示怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def bitelon : Card :=
  { name := "咬噬龙", kind := .monster { level := 6, atk := 2400, dfn := 1000, race := .reptile, attr := .water, piercing := true } }

/-- 暗黑迅猛龙（Black Veloci）· 地属性 · 恐龙族 · 4 星 · 攻 1800 / 守 300 · 效果怪兽 · 密码 52319752 · 这张卡被对方怪兽攻击的场合，伤害步骤内攻击力下降 400；这张卡攻击对方怪兽的场合，伤害步骤内攻击力上升 400

这张卡向对方怪兽攻击的场合，伤害步骤内攻击力上升400。这张卡被对方怪兽攻击的场合，伤害步骤内攻击力下降400。

If this card attacks an opponent's monster, this card gains 400 ATK during the Damage Step only. If this card is attacked by an opponent's monster, this card loses 400 ATK during the Damage Step only. -/
def blackVeloci : Card :=
  { name := "暗黑迅猛龙", kind := .monster { level := 4, atk := 1800, dfn := 300, race := .dinosaur, attr := .earth, inBattle := [{ when := .attacked, atkDown := 400 }, { when := .attacksMonster, atkUp := 400 }] }, series := ["Black"] }

/-- 黑羽-黑枪之布拉斯特（Blackwing - Bora the Spear）· 暗属性 · 鸟兽族 · 4 星 · 攻 1700 / 守 800 · 效果怪兽 · 密码 49003716 · 贯穿、召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Blackwing", except := ["黑羽-黑枪之布拉斯特"] }` 怪兽）

①：自己场上有「黑羽-黑枪之布拉斯特」以外的「黑羽」怪兽存在的场合，这张卡可以从手卡特殊召唤。
②：这张卡向守备表示怪兽攻击的场合，给与攻击力超过那个守备力的数值的战斗伤害。

If you control a "Blackwing" monster other than "Blackwing - Bora the Spear", you can Special Summon this card (from your hand). If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def blackwingBoraTheSpear : Card :=
  { name := "黑羽-黑枪之布拉斯特", kind := .monster { level := 4, atk := 1700, dfn := 800, race := .wingedBeast, attr := .dark, piercing := true, proc := some { cond := .control { series := some "Blackwing", except := ["黑羽-黑枪之布拉斯特"] } 1 false } }, series := ["Blackwing"] }

/-- 刃蝇（Bladefly）· 风属性 · 昆虫族 · 2 星 · 攻 600 / 守 700 · 效果怪兽 · 密码 28470714 · 场上表侧表示的 `{ attrs := [.wind] }` 怪兽攻击力上升 500，场上表侧表示的 `{ attrs := [.earth] }` 怪兽攻击力下降 400

只要这张卡在场上表侧表示存在，全部风属性的怪兽攻击力上升500。地属性的怪兽攻击力下降400。

As long as this card remains face-up on the field, increase the ATK of all WIND monsters by 500 points and decrease the ATK of all EARTH monsters by 400 points. -/
def bladefly : Card :=
  { name := "刃蝇", kind := .monster { level := 2, atk := 600, dfn := 700, race := .insect, attr := .wind, boosts := [{ f := { attrs := [.wind] }, atkUp := 500 }, { f := { attrs := [.earth] }, atkDown := 400 }] }, series := ["Attribute Booster", "Recolored counterpart"] }

/-- 盲信的哥布林（Blindly Loyal Goblin）· 地属性 · 战士族 · 4 星 · 攻 1800 / 守 1500 · 效果怪兽 · 密码 35215622 · 控制权不能变更

只要这张卡在场上表侧表示存在，控制权不会被转移。

As long as this card remains face-up on the field, control of this card cannot switch. -/
def blindlyLoyalGoblin : Card :=
  { name := "盲信的哥布林", kind := .monster { level := 4, atk := 1800, dfn := 1500, race := .warrior, attr := .earth, steady := true }, series := ["Goblin"] }

/-- 雪暴公主（Blizzard Princess）· 水属性 · 魔法师族 · 8 星 · 攻 2800 / 守 2100 · 效果怪兽 · 密码 28348537 · 这张卡通常召唤之后，这回合对方不能发动魔法·陷阱卡、这张卡可以把 1 只 `{ races := [.spellcaster] }` 怪兽解放作上级召唤

这张卡可以把1只魔法师族怪兽解放表侧攻击表示上级召唤。这张卡召唤成功的回合，对方不能把魔法·陷阱卡发动。

You can Tribute Summon this card in face-up Attack Position by Tributing 1 Spellcaster-Type monster. After this card was Normal Summoned, your opponent cannot activate Spell/Trap Cards for the rest of that turn. -/
def blizzardPrincess : Card :=
  { name := "雪暴公主", kind := .monster { level := 8, atk := 2800, dfn := 2100, race := .spellcaster, attr := .water, sumGag := some { spells := true, traps := true }, oneTribute := some { f := { races := [.spellcaster] } } } }

/-- 起动士兵 死亡旋转者（Boot-Up Soldier - Dread Dynamo）· 地属性 · 机械族 · 4 星 · 攻 0 / 守 2000 · 效果怪兽 · 密码 13316346 · 自己场上有「Gadget」怪兽的场合，这张卡攻击力上升 2000

只要自己场上有名字带有「零件」的怪兽表侧表示存在，这张卡的攻击力上升2000。

While you control a "Gadget" monster, this card gains 2000 ATK. -/
def bootUpSoldierDreadDynamo : Card :=
  { name := "起动士兵 死亡旋转者", kind := .monster { level := 4, atk := 0, dfn := 2000, race := .machine, attr := .earth, fluxes := [{ me := true, atkUp := 2000, whens := [.count { f := { series := some "Gadget" }, myField := true } 1] }] }, series := ["Boot-Up"] }

/-- 植物狮子（Botanical Lion）· 地属性 · 植物族 · 4 星 · 攻 1600 / 守 2000 · 效果怪兽 · 密码 20546916 · 自己场上每有 1 只 `{ races := [.plant] }` 怪兽攻击力上升 300、控制权不能变更

自己场上表侧表示存在的植物族怪兽每有1只，这张卡的攻击力上升300。这张卡只要在场上表侧表示存在，控制权不能变更。

This card gains 300 ATK for each Plant-Type monster you control. Control of this face-up card on the field cannot switch. -/
def botanicalLion : Card :=
  { name := "植物狮子", kind := .monster { level := 4, atk := 1600, dfn := 2000, race := .plant, attr := .earth, atkPer := some { f := { races := [.plant] }, n := 300, myField := true }, steady := true } }

/-- 武神器-冲津（Bujingi Fox）· 光属性 · 兽族 · 4 星 · 攻 200 / 守 2100 · 效果怪兽 · 密码 23857661 · 墓地发动的效果

把墓地的这张卡从游戏中除外，从手卡把1只名字带有「武神」的怪兽送去墓地才能发动。这个回合，自己受到的全部伤害变成0。这个效果在对方回合也能发动。

During either player's turn: You can banish this card from your Graveyard and send 1 "Bujin" monster from your hand to the Graveyard; you take no damage this turn. -/
def bujingiFox : Card :=
  { name := "武神器-冲津", kind := .monster { level := 4, atk := 200, dfn := 2100, race := .beast, attr := .light, graveFx := some { trigger := .free, effect := .relief { hurt := some {} }, cost := .discard 1 { series := some "Bujin" }, send := true } }, series := ["Bujin"] }

/-- 武神器-道返（Bujingi Warg）· 光属性 · 兽族 · 4 星 · 攻 1200 / 守 1900 · 效果怪兽 · 密码 80555062 · 这张卡守备表示时，自己场上这张卡以外的表侧表示的 `{ series := some "Bujin", side := some .mine }` 怪兽不会被效果破坏

①：只要这张卡在怪兽区域守备表示存在，这张卡以外的自己场上的「武神」怪兽不会被效果破坏。

While this card is in face-up Defense Position, other "Bujin" monsters you control cannot be destroyed by card effects. -/
def bujingiWarg : Card :=
  { name := "武神器-道返", kind := .monster { level := 4, atk := 1200, dfn := 1900, race := .beast, attr := .light, shields := [{ f := { series := some "Bujin", side := some .mine }, other := true, pos := some .defense, ward := { destroy := true } }] }, series := ["Bujin"] }

/-- 武神器-足（Bujingi Wolf）· 光属性 · 兽族 · 4 星 · 攻 1100 / 守 2000 · 效果怪兽 · 密码 32202803 · 自己场上这张卡以外的表侧表示的 `{ races := [.beast, .beastWarrior, .wingedBeast], side := some .mine }` 怪兽不会被战斗破坏

只要这张卡在场上表侧表示存在，这张卡以外的自己场上的兽族·兽战士族·鸟兽族怪兽不会被战斗破坏。

Other Beast, Beast-Warrior, and Winged Beast-Type monsters you control cannot be destroyed by battle. -/
def bujingiWolf : Card :=
  { name := "武神器-足", kind := .monster { level := 4, atk := 1100, dfn := 2000, race := .beast, attr := .light, shields := [{ f := { races := [.beast, .beastWarrior, .wingedBeast], side := some .mine }, other := true }] }, series := ["Bujin"] }

/-- 破坏之剑士（Buster Blader）· 地属性 · 战士族 · 7 星 · 攻 2600 / 守 2300 · 效果怪兽 · 密码 78193831 · 对方场上·墓地每有 1 只 `{ races := [.dragon] }` 怪兽攻击力上升 500

①：这张卡的攻击力上升对方的场上·墓地的龙族怪兽数量×500。

Gains 500 ATK for each Dragon monster your opponent controls or is in their GY. -/
def busterBlader : Card :=
  { name := "破坏之剑士", kind := .monster { level := 7, atk := 2600, dfn := 2300, race := .warrior, attr := .earth, atkPer := some { f := { races := [.dragon] }, n := 500, oppField := true, oppGrave := true } }, series := ["Buster Blader"] }

/-- 乌爪鸦（Caligo Claw Crow）· 暗属性 · 鸟兽族 · 2 星 · 攻 900 / 守 600 · 效果怪兽 · 密码 67692580 · 召唤规则的特殊召唤（自己场上有表侧表示的 `{ attrs := [.dark] }` 怪兽，1 回合 1 次）

这个卡名的①的方法的特殊召唤1回合只能有1次。
①：自己场上有暗属性怪兽存在的场合，这张卡可以从手卡特殊召唤。

If you control a DARK monster, you can Special Summon this card (from your hand). You can only Special Summon "Caligo Claw Crow" once per turn this way. -/
def caligoClawCrow : Card :=
  { name := "乌爪鸦", kind := .monster { level := 2, atk := 900, dfn := 600, race := .wingedBeast, attr := .dark, proc := some { cond := .control { attrs := [.dark] } 1 false, once := true } } }

/-- 炮弹枪贝（Cannonball Spear Shellfish）· 水属性 · 水族 · 2 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 95614612 · 只要「海」在场上表侧表示存在，这张卡不受魔法卡的效果影响

当场上存在「海」时，这张卡不受魔法效果的影响。

While "Umi" is face-up on the field, this card is unaffected by any Spell Cards. -/
def cannonballSpearShellfish : Card :=
  { name := "炮弹枪贝", kind := .monster { level := 2, atk := 1000, dfn := 1000, race := .aqua, attr := .water, exempts := [{ me := true, immune := { kinds := [.spell] }, whens := [.count { f := { name := some "海", sort := .spell none }, mySpellTraps := true, oppSpellTraps := true } 1] }] } }

/-- 混沌死灵师（Chaos Necromancer）· 暗属性 · 恶魔族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 1434352 · 自己墓地的怪兽每有 1 只攻击力上升 300

这张卡的攻击力为自己墓地里存在的怪兽卡数量×300点的数值。

The ATK of this card is the number of Monster Cards in your Graveyard x 300. -/
def chaosNecromancer : Card :=
  { name := "混沌死灵师", kind := .monster { level := 1, atk := 0, dfn := 0, race := .fiend, attr := .dark, atkPer := some { f := {}, n := 300, myGrave := true } }, series := ["Chaos"] }

/-- 先史遗产 玛雅机器（Chronomaly Mayan Machine）· 地属性 · 机械族 · 3 星 · 攻 1500 / 守 700 · 效果怪兽 · 密码 25163248 · 上级召唤 `{ races := [.machine] }` 怪兽的场合，这张卡可以作为 2 只的数量解放

机械族怪兽上级召唤的场合，这张卡可以作为2只的数量解放。

This card can be treated as 2 Tributes for the Tribute Summon of a Machine-Type monster. -/
def chronomalyMayanMachine : Card :=
  { name := "先史遗产 玛雅机器", kind := .monster { level := 3, atk := 1500, dfn := 700, race := .machine, attr := .earth, doubleTribute := some { races := [.machine] } }, series := ["Chronomaly"] }

/-- 先史遗产 摩艾石像（Chronomaly Moai）· 地属性 · 岩石族 · 5 星 · 攻 1800 / 守 1600 · 效果怪兽 · 密码 87430304 · 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Chronomaly" }` 怪兽，只能表侧守备表示）

自己场上有名字带有「先史遗产」的怪兽存在的场合，这张卡可以从手卡表侧守备表示特殊召唤。

If you control a face-up "Chronomaly" monster, you can Special Summon this card (from your hand) in face-up Defense Position. -/
def chronomalyMoai : Card :=
  { name := "先史遗产 摩艾石像", kind := .monster { level := 5, atk := 1800, dfn := 1600, race := .rock, attr := .earth, proc := some { cond := .control { series := some "Chronomaly" } 1 false, pos := some .defense } }, series := ["Chronomaly"] }

/-- 连击战士（Combo Fighter）· 风属性 · 战士族 · 4 星 · 攻 1600 / 守 800 · 效果怪兽 · 密码 8806072 · 自己的主要阶段 1 有 2 环以上的连锁发生过的场合，这回合可以攻击 2 次

这张卡在场上表侧表示存在时自己回合的主要阶段一有连锁发生的场合，只在这个回合这张卡可以在同1次战斗阶段作2次攻击。

If a Chain (of 2 or more Links) occurred in your Main Phase 1, this card can attack twice during the Battle Phase this turn. -/
def comboFighter : Card :=
  { name := "连击战士", kind := .monster { level := 4, atk := 1600, dfn := 800, race := .warrior, attr := .wind, combo := true } }

/-- 连击大师（Combo Master）· 风属性 · 战士族 · 5 星 · 攻 2200 / 守 1500 · 效果怪兽 · 密码 44800181 · 自己的主要阶段 1 有 2 环以上的连锁发生过的场合，这回合可以攻击 2 次

这张卡在场上表侧表示存在时自己回合的主要阶段一有连锁发生的场合，只在这个回合这张卡可以在同1次战斗阶段作2次攻击。

If a Chain (of 2 or more Links) occurred in your Main Phase 1, this card can attack twice during the Battle Phase this turn. -/
def comboMaster : Card :=
  { name := "连击大师", kind := .monster { level := 5, atk := 2200, dfn := 1500, race := .warrior, attr := .wind, combo := true } }

/-- 指挥骑士（Command Knight）· 炎属性 · 战士族 · 4 星 · 攻 1200 / 守 1900 · 效果怪兽 · 密码 10375182 · 自己场上表侧表示的 `{ races := [.warrior], side := some .mine }` 怪兽攻击力上升 400、自己场上有这张卡以外的怪兽存在的场合，对方不能选择这张卡作为攻击对象

①：只要这张卡在怪兽区域存在，自己场上的战士族怪兽的攻击力上升400。
②：只要自己场上有其他怪兽存在，对方怪兽不能选择这张卡作为攻击对象。

All Warrior monsters you control gain 400 ATK. If you control another monster, monsters your opponent controls cannot target this card for attacks. -/
def commandKnight : Card :=
  { name := "指挥骑士", kind := .monster { level := 4, atk := 1200, dfn := 1900, race := .warrior, attr := .fire, boosts := [{ f := { races := [.warrior], side := some .mine }, atkUp := 400 }], screen := some (.self { faceDown := true }) } }

/-- 总剑司令 加特姆士（Commander Gottoms, Swordmaster）· 地属性 · 兽战士族 · 6 星 · 攻 2100 / 守 1600 · 效果怪兽 · 密码 53388413 · 自己场上表侧表示的 `{ series := some "Saber", side := some .mine }` 怪兽攻击力上升 400

只要这张卡在场上表侧表示存在，自己场上表侧表示存在的名字带有「剑士」的怪兽的攻击力上升400。

All face-up "Saber" monsters you control gain 400 ATK. -/
def commanderGottomsSwordmaster : Card :=
  { name := "总剑司令 加特姆士", kind := .monster { level := 6, atk := 2100, dfn := 1600, race := .beastWarrior, attr := .earth, boosts := [{ f := { series := some "Saber", side := some .mine }, atkUp := 400 }] }, series := ["Gottoms"] }

/-- 共同战斗的地星剑士（Comrade Swordsman of Landstar）· 地属性 · 战士族 · 3 星 · 攻 500 / 守 1200 · 调整 · 效果怪兽 · 密码 83602069 · 自己场上表侧表示的 `{ races := [.warrior], side := some .mine }` 怪兽攻击力上升 400

只要这张卡在场上表侧表示存在，自己场上表侧表示存在的战士族怪兽的攻击力上升400。

All Warrior-Type monsters you control gain 400 ATK. -/
def comradeSwordsmanOfLandstar : Card :=
  { name := "共同战斗的地星剑士", kind := .monster { level := 3, atk := 500, dfn := 1200, race := .warrior, attr := .earth, boosts := [{ f := { races := [.warrior], side := some .mine }, atkUp := 400 }], tuner := true } }

/-- 偷偷靠近的恶魔蝠鲼（Creeping Doom Manta）· 水属性 · 鱼族 · 3 星 · 攻 1300 / 守 1200 · 效果怪兽 · 密码 52571838 · 召唤成功时陷阱卡不能发动

这张卡召唤成功时，陷阱卡不能发动。

When this card is Normal Summoned successfully, no Trap Cards can be activated. -/
def creepingDoomManta : Card :=
  { name := "偷偷靠近的恶魔蝠鲼", kind := .monster { level := 3, atk := 1300, dfn := 1200, race := .fish, attr := .water, sumNoTraps := true } }

/-- 电子龙（Cyber Dragon）· 光属性 · 机械族 · 5 星 · 攻 2100 / 守 1600 · 效果怪兽 · 密码 70095154 · 召唤规则的特殊召唤（只有对方场上有怪兽）

①：只有对方场上才有怪兽存在的场合，这张卡可以从手卡特殊召唤。

If only your opponent controls a monster, you can Special Summon this card (from your hand). -/
def cyberDragon : Card :=
  { name := "电子龙", kind := .monster { level := 5, atk := 2100, dfn := 1600, race := .machine, attr := .light, proc := some { cond := .noMonsters true } }, series := ["Cyber", "Cyber Dragon"] }

/-- 电子鲨（Cyber Shark）· 水属性 · 鱼族 · 5 星 · 攻 2100 / 守 2000 · 效果怪兽 · 密码 32393580 · 自己场上有表侧表示的 `{ attrs := [.water] }` 怪兽的场合，这张卡可以不用解放作召唤

自己场上有水属性怪兽表侧表示存在的场合，这张卡可以不用解放作召唤。

If you control a WATER monster, you can Normal Summon this card without Tributing. -/
def cyberShark : Card :=
  { name := "电子鲨", kind := .monster { level := 5, atk := 2100, dfn := 2000, race := .fish, attr := .water, freeSummon := some (.control { attrs := [.water] } 1 false) }, series := ["Cyber", "Shark"] }

/-- 电子化芭蕾裙（Cyber Tutu）· 地属性 · 战士族 · 3 星 · 攻 1000 / 守 800 · 效果怪兽 · 密码 49375719 · 对方场上的怪兽的攻击力都比这张卡高的场合，这张卡可以直接攻击

①：对方场上的怪兽只有持有比这张卡高的攻击力的怪兽的场合，这张卡可以向对方直接攻击。

If the ATK of each monster your opponent controls is higher than this card's, this card can attack directly. -/
def cyberTutu : Card :=
  { name := "电子化芭蕾裙", kind := .monster { level := 3, atk := 1000, dfn := 800, race := .warrior, attr := .earth, directIf := some (.foeHigher) }, series := ["Cyber", "Cyber Girl"] }

/-- 电控独眼巨人（Cybernetic Cyclopean）· 地属性 · 兽战士族 · 4 星 · 攻 1400 / 守 200 · 效果怪兽 · 密码 96428622 · 自己没有手卡的场合，这张卡攻击力上升 1000

只要自己手卡数目是0张，这张卡的攻击力上升1000。

While you have no cards in your hand, this card gains 1000 ATK. -/
def cyberneticCyclopean : Card :=
  { name := "电控独眼巨人", kind := .monster { level := 4, atk := 1400, dfn := 200, race := .beastWarrior, attr := .earth, fluxes := [{ me := true, atkUp := 1000, whens := [.count { f := { sort := .any }, myHand := true } 0 (some 0)] }] }, series := ["Cybernetic"] }

/-- 暗黑三角怪鸟龙（Dark Driceratops）· 地属性 · 恐龙族 · 6 星 · 攻 2400 / 守 1500 · 效果怪兽 · 密码 65287621 · 贯穿

这张卡攻击守备表示的怪兽时，攻击力超出部分对对方造成战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage. -/
def darkDriceratops : Card :=
  { name := "暗黑三角怪鸟龙", kind := .monster { level := 6, atk := 2400, dfn := 1500, race := .dinosaur, attr := .earth, piercing := true } }

/-- 暗构体（Dark Effigy）· 暗属性 · 恶魔族 · 4 星 · 攻 1500 / 守 0 · 效果怪兽 · 密码 81755371 · 上级召唤 `{ attrs := [.dark], normal := true }` 怪兽的场合，这张卡可以作为 2 只的数量解放

暗属性的通常怪兽祭品召唤的场合，这1只怪兽可以作为2只的数量的祭品。

If you Tribute Summon a DARK Normal Monster, you can treat this 1 monster as 2 Tributes. -/
def darkEffigy : Card :=
  { name := "暗构体", kind := .monster { level := 4, atk := 1500, dfn := 0, race := .fiend, attr := .dark, doubleTribute := some { attrs := [.dark], normal := true } }, series := ["Effigy"] }

/-- 黑魔术少女（Dark Magician Girl）· 暗属性 · 魔法师族 · 6 星 · 攻 2000 / 守 1700 · 效果怪兽 · 密码 38033121 · 这张卡攻击力上升 300 × 双方墓地的「Dark Magician」「Magician of Black Chaos」的数量

①：这张卡的攻击力上升双方墓地的「黑魔术师」「黑混沌之魔术师」数量×300。

Gains 300 ATK for every "Dark Magician" or "Magician of Black Chaos" in the GYs. -/
def darkMagicianGirl : Card :=
  { name := "黑魔术少女", kind := .monster { level := 6, atk := 2000, dfn := 1700, race := .spellcaster, attr := .dark, fluxes := [{ me := true, atkUp := 300, per := some { f := { name := some "黑魔术师" }, myGrave := true, oppGrave := true } }, { me := true, atkUp := 300, per := some { f := { name := some "黑混沌之魔术师" }, myGrave := true, oppGrave := true } }] }, series := ["Dark Magician", "Dark Magician Girl", "Magician Girl"] }

/-- 暗黑共鸣者（Dark Resonator）· 暗属性 · 恶魔族 · 3 星 · 攻 1300 / 守 300 · 调整 · 效果怪兽 · 密码 97021916 · 每回合 1 次不会被战斗破坏

①：这张卡1回合只有1次不会被战斗破坏。

The first time this card would be destroyed by battle each turn, it is not destroyed. -/
def darkResonator : Card :=
  { name := "暗黑共鸣者", kind := .monster { level := 3, atk := 1300, dfn := 300, race := .fiend, attr := .dark, battleProof := some { times := some 1 }, tuner := true }, series := ["Resonator"] }

/-- 暗冥破坏神（Darkness Destroyer）· 暗属性 · 恶魔族 · 7 星 · 攻 2300 / 守 1800 · 效果怪兽 · 密码 93709215 · 不能特殊召唤、两次攻击、贯穿

这张卡不能特殊召唤。这张卡攻击守备表示怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。这张卡在同1次的战斗阶段中可以作2次攻击。

Cannot be Special Summoned. This card can attack twice during each Battle Phase. If this card attacks a Defense Position monster, inflict piercing Battle Damage to your opponent. -/
def darknessDestroyer : Card :=
  { name := "暗冥破坏神", kind := .monster { level := 7, atk := 2300, dfn := 1800, race := .fiend, attr := .dark, noSpecial := true, doubleAttack := true, piercing := true }, series := ["Darkness"] }

/-- 冲刺战士（Dash Warrior）· 风属性 · 战士族 · 3 星 · 攻 600 / 守 1200 · 效果怪兽 · 密码 34257001 · 这张卡攻击的场合，伤害步骤内攻击力上升 1200

这张卡攻击的场合，伤害步骤内这张卡的攻击力上升1200。

If this card attacks, it gains 1200 ATK during the Damage Step only. -/
def dashWarrior : Card :=
  { name := "冲刺战士", kind := .monster { level := 3, atk := 600, dfn := 1200, race := .warrior, attr := .wind, inBattle := [{ when := .attacks, atkUp := 1200 }] }, series := ["Warrior"] }

/-- 深海战士（Deepsea Warrior）· 水属性 · 战士族 · 5 星 · 攻 1600 / 守 1800 · 效果怪兽 · 密码 24128274 · 只要「海」在场上表侧表示存在，这张卡不受魔法卡的效果影响

只要「海」在场上存在，这张卡不会受到魔法的效果。

As long as "Umi" is face-up on the field, this card is unaffected by any Spell Cards. -/
def deepseaWarrior : Card :=
  { name := "深海战士", kind := .monster { level := 5, atk := 1600, dfn := 1800, race := .warrior, attr := .water, exempts := [{ me := true, immune := { kinds := [.spell] }, whens := [.count { f := { name := some "海", sort := .spell none }, mySpellTraps := true, oppSpellTraps := true } 1] }] } }

/-- 深鲨（Depth Shark）· 水属性 · 鱼族 · 5 星 · 攻 1400 / 守 0 · 效果怪兽 · 密码 37798171 · 自己场上没有怪兽的场合，这张卡可以不用解放作召唤 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己场上没有怪兽存在的场合，这张卡可以不用解放作召唤。对方的准备阶段时1次，这张卡的攻击力直到结束阶段时变成2倍。

If you control no monsters, you can Normal Summon this card without Tributing. Once per turn, during your opponent's Standby Phase: This card's ATK becomes double its current ATK until the end of this turn. -/
def depthShark : Card :=
  { name := "深鲨", kind := .monster { level := 5, atk := 1400, dfn := 0, race := .fish, attr := .water, freeSummon := some (.noMonsters false) }, series := ["Shark"] }

/-- 死亡袋熊（Des Wombat）· 地属性 · 兽族 · 3 星 · 攻 1600 / 守 300 · 效果怪兽 · 密码 9637706 · 自己不受效果伤害

只要这张卡在场上表侧表示存在，控制者受到的卡的效果的伤害为0。

You take no effect damage. -/
def desWombat : Card :=
  { name := "死亡袋熊", kind := .monster { level := 3, atk := 1600, dfn := 300, race := .beast, attr := .earth, noEffectDamage := true } }

/-- 冰结界的水影（Dewdark of the Ice Barrier）· 水属性 · 水族 · 2 星 · 攻 1200 / 守 800 · 调整 · 效果怪兽 · 密码 90311614 · 自己场上的表侧表示的怪兽只有 2 星以下的怪兽的场合，这张卡可以直接攻击

①：自己场上的表侧表示怪兽只有2星以下的怪兽的场合，这张卡可以直接攻击。

If the only face-up monsters you control are Level 2 or lower, this card can attack your opponent directly. -/
def dewdarkOfTheIceBarrier : Card :=
  { name := "冰结界的水影", kind := .monster { level := 2, atk := 1200, dfn := 800, race := .aqua, attr := .water, directIf := some (.ownLevel 2), tuner := true }, series := ["Ice Barrier"] }

/-- 光之精灵 狄阿娜（Diana the Light Spirit）· 光属性 · 雷族 · 4 星 · 攻 1700 / 守 1000 · 效果怪兽 · 密码 17257342 · 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.light] }]`） · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡不能通常召唤。从自己墓地把1只光属性怪兽除外的场合可以特殊召唤。
①：对方结束阶段发动。自己回复1000基本分。

Cannot be Normal Summoned/Set. Must first be Special Summoned (from your hand) by banishing 1 LIGHT monster from your GY. Once per turn, during your opponent's End Phase: Gain 1000 LP. -/
def dianaTheLightSpirit : Card :=
  { name := "光之精灵 狄阿娜", kind := .monster { level := 4, atk := 1700, dfn := 1000, race := .thunder, attr := .light, nomi := true, proc := some { cost := .banish [{ attrs := [.light] }] } }, series := ["Attribute Spirit"] }

/-- 异次元龙（Different Dimension Dragon）· 光属性 · 龙族 · 5 星 · 攻 1200 / 守 1500 · 效果怪兽 · 密码 50939127 · 这张卡不会被不取对象的魔法·陷阱卡的效果破坏、和攻击力 1900 以下的怪兽战斗时不会被战斗破坏

这张卡不会被不指定对象的魔法、陷阱卡的效果破坏。这张卡不会被攻击力1900以下的怪兽战斗破坏。

This card cannot be destroyed by Spell/Trap effects that do not target it. This card cannot be destroyed by battle with a monster that has 1900 or less ATK. -/
def differentDimensionDragon : Card :=
  { name := "异次元龙", kind := .monster { level := 5, atk := 1200, dfn := 1500, race := .dragon, attr := .light, shields := [{ me := true, ward := { destroy := true, kinds := [.spell, .trap], loose := true } }], battleProof := some { maxAtk := some 1900 } }, series := ["D.D."] }

/-- 躲避龙（Dodger Dragon）· 风属性 · 龙族 · 4 星 · 攻 1900 / 守 1200 · 效果怪兽 · 密码 47013502 · 这张卡的通常召唤不会被无效、这张卡通常召唤之后，这回合对方不能发动反击陷阱卡

这张卡的召唤不会被无效化。这张卡召唤成功的回合，对方不能把反击陷阱卡发动。

This card's Normal Summon cannot be negated. After this card was Normal Summoned, your opponent cannot activate Counter Trap Cards for the rest of that turn. -/
def dodgerDragon : Card :=
  { name := "躲避龙", kind := .monster { level := 4, atk := 1900, dfn := 1200, race := .dragon, attr := .wind, sureSummon := true, sumGag := some { counters := true } } }

/-- 怒怒怒机器人（Dododo Bot）· 地属性 · 机械族 · 4 星 · 攻 1800 / 守 1900 · 效果怪兽 · 密码 19700943 · 这张卡不能通常召唤，可以盖放、这张卡攻击的场合，直到伤害步骤结束时不受其他卡的效果影响

这张卡通常召唤的场合，必须里侧守备表示盖放。这张卡攻击的场合，这张卡直到伤害步骤结束时不受这张卡以外的卡的效果影响。

Cannot be Normal Summoned (but can be Normal Set). If this card attacks, it is unaffected by other card effects until the end of the Damage Step. -/
def dododoBot : Card :=
  { name := "怒怒怒机器人", kind := .monster { level := 4, atk := 1800, dfn := 1900, race := .machine, attr := .earth, setOnly := true, exempts := [{ me := true, immune := {}, whens := [.attacks] }] }, series := ["Dododo"] }

/-- 双价体（Double Coston）· 暗属性 · 不死族 · 4 星 · 攻 1700 / 守 1650 · 效果怪兽 · 密码 44436472 · 上级召唤 `{ attrs := [.dark] }` 怪兽的场合，这张卡可以作为 2 只的数量解放

①：暗属性怪兽上级召唤的场合，这张卡可以作为2只的数量解放。

This card can be treated as 2 Tributes for the Tribute Summon of a DARK monster. -/
def doubleCoston : Card :=
  { name := "双价体", kind := .monster { level := 4, atk := 1700, dfn := 1650, race := .zombie, attr := .dark, doubleTribute := some { attrs := [.dark] } } }

/-- 钢钻龙（Drillago）· 暗属性 · 机械族 · 4 星 · 攻 1600 / 守 1100 · 效果怪兽 · 密码 99050989 · 对方场上只有攻击力 1600 以上的表侧表示的怪兽的场合，这张卡可以直接攻击

对方场上只有表侧表示的攻击力1600以上的怪兽存在的场合，这张卡可以对对方玩家进行直接攻击。

If the only cards your opponent controls are face-up monsters with 1600 or more ATK, this card can attack your opponent directly. -/
def drillago : Card :=
  { name := "钢钻龙", kind := .monster { level := 4, atk := 1600, dfn := 1100, race := .machine, attr := .dark, directIf := some (.foeStrong 1600) } }

/-- 龙脉栖息者（Dweller in the Depths）· 地属性 · 龙族 · 3 星 · 攻 1500 / 守 700 · 效果怪兽 · 密码 46508640 · 自己的魔法与陷阱区的表侧表示的永续魔法每有 1 张攻击力上升 300

①：这张卡的攻击力上升自己的魔法与陷阱区域的永续魔法卡数量×300。

Gains 300 ATK for each Continuous Spell in your Spell & Trap Zone. -/
def dwellerInTheDepths : Card :=
  { name := "龙脉栖息者", kind := .monster { level := 3, atk := 1500, dfn := 700, race := .dragon, attr := .earth, atkPer := some { f := { sort := .spell (some .continuous) }, n := 300, mySpellTraps := true } } }

/-- 鹰眼（Eagle Eye）· 风属性 · 鸟兽族 · 3 星 · 攻 1300 / 守 1200 · 效果怪兽 · 密码 53693416 · 召唤成功时陷阱卡不能发动

这张卡召唤成功时，陷阱卡不能发动。

When this card is Normal Summoned successfully, no Trap Cards can be activated. -/
def eagleEye : Card :=
  { name := "鹰眼", kind := .monster { level := 3, atk := 1300, dfn := 1200, race := .wingedBeast, attr := .wind, sumNoTraps := true } }

/-- 机甲忍者 地（Earth Armor Ninja）· 地属性 · 战士族 · 5 星 · 攻 1600 / 守 1200 · 效果怪兽 · 密码 22812068 · 召唤规则的特殊召唤（只有对方场上有怪兽）

对方场上有怪兽存在，自己场上没有怪兽存在的场合，这张卡可以从手卡特殊召唤。

If your opponent controls a monster and you control no monsters, you can Special Summon this card (from your hand). -/
def earthArmorNinja : Card :=
  { name := "机甲忍者 地", kind := .monster { level := 5, atk := 1600, dfn := 1200, race := .warrior, attr := .earth, proc := some { cond := .noMonsters true } }, series := ["Armor Ninja", "Ninja"] }

/-- 地构体（Earth Effigy）· 地属性 · 岩石族 · 4 星 · 攻 100 / 守 2000 · 效果怪兽 · 密码 53461122 · 上级召唤 `{ attrs := [.earth], normal := true }` 怪兽的场合，这张卡可以作为 2 只的数量解放

地属性的通常怪兽祭品召唤的场合，这1只怪兽可以作为2只的数量的祭品。

This card can be treated as 2 Tributes for the Tribute Summon of an EARTH Normal Monster. -/
def earthEffigy : Card :=
  { name := "地构体", kind := .monster { level := 4, atk := 100, dfn := 2000, race := .rock, attr := .earth, doubleTribute := some { attrs := [.earth], normal := true } }, series := ["Effigy"] }

/-- 六武众的隐退者（Elder of the Six Samurai）· 地属性 · 战士族 · 3 星 · 攻 400 / 守 0 · 效果怪兽 · 密码 61737116 · 召唤规则的特殊召唤（只有对方场上有怪兽）

对方场上有怪兽存在，自己场上没有怪兽存在的场合，这张卡可以从手卡特殊召唤。

If your opponent controls a monster and you control no monsters, you can Special Summon this card (from your hand). -/
def elderOfTheSixSamurai : Card :=
  { name := "六武众的隐退者", kind := .monster { level := 3, atk := 400, dfn := 0, race := .warrior, attr := .earth, proc := some { cond := .noMonsters true } }, series := ["Six Samurai"] }

/-- 元素英雄 金刃侠（Elemental HERO Bladedge）· 地属性 · 战士族 · 7 星 · 攻 2600 / 守 1800 · 效果怪兽 · 密码 59793705 · 贯穿

①：这张卡向守备表示怪兽攻击的场合，给与对方为攻击力超过那个守备力的数值的战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage. -/
def elementalHEROBladedge : Card :=
  { name := "元素英雄 金刃侠", kind := .monster { level := 7, atk := 2600, dfn := 1800, race := .warrior, attr := .earth, piercing := true }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 炽热侠（Elemental HERO Heat）· 炎属性 · 炎族 · 4 星 · 攻 1600 / 守 1200 · 效果怪兽 · 密码 98266377 · 自己场上每有 1 只 `{ series := some "Elemental HERO" }` 怪兽攻击力上升 200

①：这张卡的攻击力上升自己场上的「元素英雄」怪兽数量×200。

This card gains 200 ATK for each "Elemental HERO" monster you control. -/
def elementalHEROHeat : Card :=
  { name := "元素英雄 炽热侠", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .pyro, attr := .fire, atkPer := some { f := { series := some "Elemental HERO" }, n := 200, myField := true } }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 荒野侠（Elemental HERO Wildheart）· 地属性 · 战士族 · 4 星 · 攻 1500 / 守 1600 · 效果怪兽 · 密码 86188410 · 这张卡不受陷阱卡的效果影响

①：这张卡只要在怪兽区域存在，不受陷阱卡的效果影响。

Unaffected by Trap effects. -/
def elementalHEROWildheart : Card :=
  { name := "元素英雄 荒野侠", kind := .monster { level := 4, atk := 1500, dfn := 1600, race := .warrior, attr := .earth, exempts := [{ me := true, immune := { kinds := [.trap] } }] }, series := ["Elemental HERO", "HERO"] }

/-- 激昂的姆卡姆卡（Enraged Muka Muka）· 地属性 · 岩石族 · 5 星 · 攻 1200 / 守 600 · 效果怪兽 · 密码 91862578 · 自己的手卡每有 1 张攻击力和守备力上升 400

自己每有1张手卡，这张卡攻击力·守备力各上升400。

Gains 400 ATK/DEF for each card in your hand. -/
def enragedMukaMuka : Card :=
  { name := "激昂的姆卡姆卡", kind := .monster { level := 5, atk := 1200, dfn := 600, race := .rock, attr := .earth, atkPer := some { f := { sort := .any }, n := 400, myHand := true, dfn := true } } }

/-- 电子化明星（Etoile Cyber）· 地属性 · 战士族 · 4 星 · 攻 1200 / 守 1600 · 效果怪兽 · 密码 11460577 · 这张卡直接攻击的场合，伤害步骤内攻击力上升 500

①：这张卡直接攻击的伤害步骤内，攻击力上升500。

If this card attacks directly, it gains 500 ATK during the Damage Step only. -/
def etoileCyber : Card :=
  { name := "电子化明星", kind := .monster { level := 4, atk := 1200, dfn := 1600, race := .warrior, attr := .earth, inBattle := [{ when := .direct, atkUp := 500 }] }, series := ["Cyber", "Cyber Girl"] }

/-- 邪心英雄 地狱小魔（Evil HERO Infernal Prodigy）· 暗属性 · 恶魔族 · 2 星 · 攻 300 / 守 600 · 效果怪兽 · 密码 50304345 · 召唤规则的特殊召唤（自己场上没有怪兽，只能表侧攻击表示） · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：自己场上没有怪兽存在的场合，这张卡可以从手卡攻击表示特殊召唤。
②：把这张卡解放让「英雄」怪兽上级召唤成功的回合的结束阶段发动。自己从卡组抽1张。

If you control no monsters, you can Special Summon this card (from your hand) in Attack Position. Once per turn, during the End Phase, if this card was Tributed this turn to Tribute Summon a "HERO" monster: Draw 1 card. -/
def evilHEROInfernalProdigy : Card :=
  { name := "邪心英雄 地狱小魔", kind := .monster { level := 2, atk := 300, dfn := 600, race := .fiend, attr := .dark, proc := some { cond := .noMonsters false, pos := some .attack } }, series := ["Evil HERO", "HERO"] }

/-- 邪心英雄 恶刃魔（Evil HERO Malicious Edge）· 地属性 · 恶魔族 · 7 星 · 攻 2600 / 守 1800 · 效果怪兽 · 密码 58554959 · 对方场上有 1 只以上怪兽的场合，这张卡可以把 1 只怪兽解放作上级召唤、贯穿

对方场上有怪兽存在的场合，这张卡可以把1只怪兽解放表侧表示上级召唤。
①：这张卡向守备表示怪兽攻击的场合，给与攻击力超过那个守备力的数值的战斗伤害。

If your opponent controls a monster, you can Tribute Summon this card face-up with 1 Tribute. If this card attacks a Defense Position monster, inflict piercing battle damage. -/
def evilHEROMaliciousEdge : Card :=
  { name := "邪心英雄 恶刃魔", kind := .monster { level := 7, atk := 2600, dfn := 1800, race := .fiend, attr := .earth, oneTribute := some { cond := .oppAtLeast 1 }, piercing := true }, series := ["Evil HERO", "HERO"] }

/-- 入魔曼德拉草（Evilswarm Mandragora）· 暗属性 · 植物族 · 4 星 · 攻 1550 / 守 1450 · 效果怪兽 · 密码 8814959 · 召唤规则的特殊召唤（对方场上的怪兽比自己多）

①：对方场上的怪兽数量比自己场上的怪兽多的场合，这张卡可以从手卡特殊召唤。

If your opponent controls more monsters than you do, you can Special Summon this card (from your hand). -/
def evilswarmMandragora : Card :=
  { name := "入魔曼德拉草", kind := .monster { level := 4, atk := 1550, dfn := 1450, race := .plant, attr := .dark, proc := some { cond := .oppMore 1 } }, series := ["lswarm"] }

/-- 魔轰神 乌尔史特斯（Fabled Urustos）· 光属性 · 恶魔族 · 4 星 · 攻 1500 / 守 200 · 效果怪兽 · 密码 73040500 · 自己的手卡在 2 张以下的场合，自己场上表侧表示的 `{ series := some "Fabled", side := some .mine }` 怪兽攻击力上升 400

自己手卡是2张以下的场合，自己场上表侧表示存在的名字带有「魔轰神」的怪兽的攻击力上升400。

While you have 2 or less cards in your hand, all face-up "Fabled" monsters you control gain 400 ATK. -/
def fabledUrustos : Card :=
  { name := "魔轰神 乌尔史特斯", kind := .monster { level := 4, atk := 1500, dfn := 200, race := .fiend, attr := .light, fluxes := [{ f := { series := some "Fabled", side := some .mine }, atkUp := 400, whens := [.count { f := { sort := .any }, myHand := true } 0 (some 2)] }] }, series := ["Fabled"] }

/-- 妖精王 奥布朗（Fairy King Truesdale）· 水属性 · 植物族 · 6 星 · 攻 2200 / 守 1500 · 效果怪兽 · 密码 45425051 · 这张卡守备表示的场合，自己场上表侧表示的 `{ races := [.plant], side := some .mine }` 怪兽攻击力·守备力上升 500

①：只要这张卡在怪兽区域守备表示存在，自己场上的植物族怪兽的攻击力·守备力上升500。

While this card is in Defense Position, all Plant-Type monsters you control gain 500 ATK and DEF. -/
def fairyKingTruesdale : Card :=
  { name := "妖精王 奥布朗", kind := .monster { level := 6, atk := 2200, dfn := 1500, race := .plant, attr := .water, fluxes := [{ f := { races := [.plant], side := some .mine }, atkUp := 500, defUp := 500, whens := [.pos .defense] }] } }

/-- 火焰支配者（Flame Ruler）· 炎属性 · 炎族 · 4 星 · 攻 1500 / 守 1600 · 效果怪兽 · 密码 41089128 · 上级召唤 `{ attrs := [.fire] }` 怪兽的场合，这张卡可以作为 2 只的数量解放

祭品召唤炎属性怪兽的场合，这只怪兽1只作为2只份的祭品使用。

This card can be treated as 2 Tributes for the Tribute Summon of a FIRE monster. -/
def flameRuler : Card :=
  { name := "火焰支配者", kind := .monster { level := 4, atk := 1500, dfn := 1600, race := .pyro, attr := .fire, doubleTribute := some { attrs := [.fire] } } }

/-- 炎狱魔术师（Flamvell Magician）· 炎属性 · 魔法师族 · 4 星 · 攻 1400 / 守 200 · 调整 · 效果怪兽 · 密码 95621257 · 自己场上有「Ally of Justice」怪兽的场合，这张卡攻击力上升 400

只要自己场上有名字带有「正义盟军」的怪兽存在，这张卡的攻击力上升400。

Gains 400 ATK while you control an "Ally of Justice" monster. -/
def flamvellMagician : Card :=
  { name := "炎狱魔术师", kind := .monster { level := 4, atk := 1400, dfn := 200, race := .spellcaster, attr := .fire, fluxes := [{ me := true, atkUp := 400, whens := [.count { f := { series := some "Ally of Justice" }, myField := true } 1] }], tuner := true }, series := ["Flamvell"] }

/-- 秒杀之暗杀者（Flash Assailant）· 暗属性 · 恶魔族 · 4 星 · 攻 2000 / 守 2000 · 效果怪兽 · 密码 96890582 · 自己的手卡每有 1 张攻击力和守备力下降 400

这张卡的攻击力·守备力下降自己手卡数量×400的数值。

Decrease the ATK and DEF of this card by 400 points for each card in your hand. -/
def flashAssailant : Card :=
  { name := "秒杀之暗杀者", kind := .monster { level := 4, atk := 2000, dfn := 2000, race := .fiend, attr := .dark, atkPer := some { f := { sort := .any }, n := 400, myHand := true, down := true, dfn := true } } }

/-- 重型战士（Fortress Warrior）· 地属性 · 战士族 · 2 星 · 攻 600 / 守 1200 · 效果怪兽 · 密码 66288028 · 每回合 1 次不会被战斗破坏、这张卡进行的战斗中自己不受战斗伤害

这张卡的战斗发生的对自己的战斗伤害变成0。这张卡1回合只有1次不会被战斗破坏。

You take no battle damage from attacks involving this card. Once per turn, this card cannot be destroyed by battle. -/
def fortressWarrior : Card :=
  { name := "重型战士", kind := .monster { level := 2, atk := 600, dfn := 1200, race := .warrior, attr := .earth, battleProof := some { times := some 1 }, noBattleDamage := true }, series := ["Warrior"] }

/-- 命运女郎·厄希（Fortune Lady Earth）· 地属性 · 魔法师族 · 6 星 · 攻 ? / 守 ? · 效果怪兽 · 密码 82971335 · 攻击力和守备力是这张卡的等级 × 400 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡的攻击力·守备力变成这张卡的等级×400的数值。自己的准备阶段时，这张卡的等级上升1星（等级最多12星）。这张卡的等级上升时，给与对方基本分400分伤害。

This card's ATK and DEF are equal to its Level x 400. During each of your Standby Phases, increase the Level of this card by 1 (max 12). When the Level of this card increases, inflict 400 damage to your opponent. -/
def fortuneLadyEarth : Card :=
  { name := "命运女郎·厄希", kind := .monster { level := 6, atk := 0, dfn := 0, race := .spellcaster, attr := .earth, anyAtk := true, anyDfn := true, atkPer := some { f := {}, n := 400, me := true, sum := some .level, dfn := true } }, series := ["Fortune Lady"] }

/-- 可变机兽 炮手龙（Fusilier Dragon, the Dual-Mode Beast）· 暗属性 · 机械族 · 7 星 · 攻 2800 / 守 2000 · 效果怪兽 · 密码 51632798 · 这张卡可以不用解放作召唤、不用解放作召唤的方法也能盖放、用这个方法出场的话，原本的攻击力·守备力变成 1400/1000

①：这张卡可以不用解放作通常召唤。
②：这张卡的①的方法通常召唤的这张卡的原本的攻击力·守备力变成一半。

You can Normal Summon/Set this card without Tributing, but its original ATK and DEF become halved. -/
def fusilierDragonTheDualModeBeast : Card :=
  { name := "可变机兽 炮手龙", kind := .monster { level := 7, atk := 2800, dfn := 2000, race := .machine, attr := .dark, freeSummon := some .free, freeSet := true, madeStat := some (1400, 1000) }, series := ["Gun Dragon"] }

/-- 我我我书记（Gagaga Clerk）· 地属性 · 战士族 · 2 星 · 攻 400 / 守 800 · 效果怪兽 · 密码 44250812 · 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Gagaga", except := ["我我我书记"] }` 怪兽）

①：自己场上有「我我我书记」以外的「我我我」怪兽存在的场合，这张卡可以从手卡特殊召唤。

If you control a "Gagaga" monster other than "Gagaga Clerk", you can Special Summon this card (from your hand). -/
def gagagaClerk : Card :=
  { name := "我我我书记", kind := .monster { level := 2, atk := 400, dfn := 800, race := .warrior, attr := .earth, proc := some { cond := .control { series := some "Gagaga", except := ["我我我书记"] } 1 false } }, series := ["Gagaga"] }

/-- 风之精灵 迦楼罗（Garuda the Wind Spirit）· 风属性 · 鸟兽族 · 4 星 · 攻 1600 / 守 1200 · 效果怪兽 · 密码 12800777 · 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.wind] }]`） · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡不能通常召唤。从自己墓地把1只风属性怪兽除外的场合可以特殊召唤。
①：对方结束阶段，以对方场上1只表侧表示怪兽为对象才能发动。那只对方的表侧表示怪兽的表示形式变更。

Cannot be Normal Summoned/Set. Must first be Special Summoned (from your hand) by banishing 1 WIND monster from your GY. Once per turn, during your opponent's End Phase: You can target 1 face-up monster your opponent controls; change that target's battle position. -/
def garudaTheWindSpirit : Card :=
  { name := "风之精灵 迦楼罗", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .wingedBeast, attr := .wind, nomi := true, proc := some { cost := .banish [{ attrs := [.wind] }] } }, series := ["Attribute Spirit"] }

/-- 二重召唤师（Gemini Summoner）· 水属性 · 魔法师族 · 4 星 · 攻 1500 / 守 0 · 效果怪兽 · 密码 19041767 · 每回合 1 次不会被战斗破坏 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

对方的结束阶段时只有1次支付500基本分才能发动。把手卡或者自己场上表侧表示存在的1只二重怪兽通常召唤。此外，这张卡1回合只有1次不会被战斗破坏。

Once per turn, during your opponent's End Phase: You can pay 500 LP; Normal Summon/Set 1 Gemini monster from your hand or Normal Summon 1 face-up Gemini monster you control. The first time this card would be destroyed by battle each turn, it is not destroyed. -/
def geminiSummoner : Card :=
  { name := "二重召唤师", kind := .monster { level := 4, atk := 1500, dfn := 0, race := .spellcaster, attr := .water, battleProof := some { times := some 1 } } }

/-- 盟军·次世代集电人（Genex Ally Powercell）· 暗属性 · 机械族 · 4 星 · 攻 1700 / 守 0 · 效果怪兽 · 密码 94622638 · 自己场上的和这张卡同属性的其他表侧表示的怪兽攻击力上升 500

①：只要这张卡在怪兽区域存在，持有和这张卡相同属性的自己场上的其他怪兽的攻击力上升500。

Other face-up monsters you control with the same Attribute as this card gain 500 ATK. -/
def genexAllyPowercell : Card :=
  { name := "盟军·次世代集电人", kind := .monster { level := 4, atk := 1700, dfn := 0, race := .machine, attr := .dark, fluxes := [{ f := { side := some .mine }, other := true, sameAttr := true, atkUp := 500 }] }, series := ["Genex"] }

/-- 次世代热炉人（Genex Furnace）· 炎属性 · 炎族 · 5 星 · 攻 2000 / 守 1300 · 效果怪兽 · 密码 53944920 · 自己场上有表侧表示的 `{ name := some "次世代控制员" }` 怪兽的场合，这张卡可以不用解放作召唤

①：自己场上有「次世代控制员」存在的场合，这张卡可以不用解放作召唤。

If you control a face-up "Genex Controller", you can Normal Summon this card without Tributing. -/
def genexFurnace : Card :=
  { name := "次世代热炉人", kind := .monster { level := 5, atk := 2000, dfn := 1300, race := .pyro, attr := .fire, freeSummon := some (.control { name := some "次世代控制员" } 1 false) }, series := ["Genex"] }

/-- 次世代涡轮机（Genex Turbine）· 地属性 · 机械族 · 4 星 · 攻 1400 / 守 1300 · 效果怪兽 · 密码 52222372 · 自己场上表侧表示的 `{ series := some "Genex", side := some .mine }` 怪兽攻击力上升 400

①：只要这张卡在怪兽区域存在，自己场上的「次世代」怪兽的攻击力上升400。

All face-up "Genex" monsters you control gain 400 ATK. -/
def genexTurbine : Card :=
  { name := "次世代涡轮机", kind := .monster { level := 4, atk := 1400, dfn := 1300, race := .machine, attr := .earth, boosts := [{ f := { series := some "Genex", side := some .mine }, atkUp := 400 }] }, series := ["Genex"] }

/-- 灵魂护送船（Ghost Ship）· 光属性 · 恶魔族 · 5 星 · 攻 1900 / 守 1000 · 效果怪兽 · 密码 33347467 · 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.light] }]`）

这张卡不能通常召唤。把自己墓地存在的1只光属性怪兽从游戏中除外的场合可以特殊召唤。

Cannot be Normal Summoned or Set. Must first be Special Summoned (from your hand) by banishing 1 LIGHT monster from your Graveyard. -/
def ghostShip : Card :=
  { name := "灵魂护送船", kind := .monster { level := 5, atk := 1900, dfn := 1000, race := .fiend, attr := .light, nomi := true, proc := some { cost := .banish [{ attrs := [.light] }] } } }

/-- 哥布林突击部队（Goblin Attack Force）· 地属性 · 战士族 · 4 星 · 攻 2300 / 守 0 · 效果怪兽 · 密码 78658564 · 攻击的场合战斗阶段结束时变成守备表示

①：这张卡攻击的场合，战斗阶段结束时变成守备表示，直到下次的自己回合的结束时不能把表示形式变更。

If this card attacks, it is changed to Defense Position at the end of the Battle Phase, and its battle position cannot be changed until the End Phase of your next turn. -/
def goblinAttackForce : Card :=
  { name := "哥布林突击部队", kind := .monster { level := 4, atk := 2300, dfn := 0, race := .warrior, attr := .earth, defAtBattleEnd := true }, series := ["Goblin"] }

/-- 哥布林精英部队（Goblin Elite Attack Force）· 地属性 · 恶魔族 · 4 星 · 攻 2200 / 守 1500 · 效果怪兽 · 密码 85306040 · 攻击的场合战斗阶段结束时变成守备表示

①：这张卡攻击的场合，战斗阶段结束时变成守备表示，直到下次的自己回合的结束时不能把表示形式变更。

If this card attacks, it is changed to Defense Position at the end of the Battle Phase, and its battle position cannot be changed until the end of your next turn. -/
def goblinEliteAttackForce : Card :=
  { name := "哥布林精英部队", kind := .monster { level := 4, atk := 2200, dfn := 1500, race := .fiend, attr := .earth, defAtBattleEnd := true }, series := ["Goblin"] }

/-- 隆隆隆石人（Gogogo Golem）· 地属性 · 岩石族 · 4 星 · 攻 1800 / 守 1500 · 效果怪兽 · 密码 62476815 · 这张卡守备表示时每回合 1 次不会被战斗破坏

①：守备表示的这张卡1回合只有1次不会被战斗破坏。

Once per turn, this Defense Position card cannot be destroyed by battle. -/
def gogogoGolem : Card :=
  { name := "隆隆隆石人", kind := .monster { level := 4, atk := 1800, dfn := 1500, race := .rock, attr := .earth, battleProof := some { times := some 1, pos := some .defense } }, series := ["Gogogo"] }

/-- 黄金人工生命体（Golden Homunculus）· 光属性 · 战士族 · 6 星 · 攻 1500 / 守 1500 · 效果怪兽 · 密码 27408609 · 自己除外状态的卡每有 1 张攻击力和守备力上升 300

这张卡的攻击力·守备力上升从游戏中除外的自己的卡数量×300的数值。

Gains 300 ATK/DEF for each of your banished cards. -/
def goldenHomunculus : Card :=
  { name := "黄金人工生命体", kind := .monster { level := 6, atk := 1500, dfn := 1500, race := .warrior, attr := .light, atkPer := some { f := { sort := .any }, n := 300, myBanished := true, dfn := true } } }

/-- 石龙（Golem Dragon）· 地属性 · 龙族 · 4 星 · 攻 200 / 守 2000 · 效果怪兽 · 密码 9666558 · 对方不能选择这张卡以外的表侧表示的 `{ races := [.dragon] }` 怪兽作为攻击对象

只要这张卡在场上表侧表示存在，对方不能选择表侧表示存在的其他的龙族怪兽作为攻击对象。

Your opponent cannot target face-up Dragon-Type monsters for attacks, except this one. -/
def golemDragon : Card :=
  { name := "石龙", kind := .monster { level := 4, atk := 200, dfn := 2000, race := .dragon, attr := .earth, screen := some (.others { races := [.dragon] }) } }

/-- 光道龙 格拉古尼斯（Gragonith, Lightsworn Dragon）· 光属性 · 龙族 · 6 星 · 攻 2000 / 守 1600 · 效果怪兽 · 密码 21785144 · 这张卡攻击力·守备力上升 300 × 自己墓地的卡名不同的「Lightsworn」怪兽的数量、贯穿 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡的攻击力·守备力上升自己墓地存在的名字带有「光道」的怪兽卡种类×300的数值。这张卡攻击守备表示怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。这张卡在自己场上表侧表示存在的场合，每次自己的结束阶段，从卡组上面把3张卡送去墓地。

This card gains 300 ATK and DEF for each "Lightsworn" monster with a different name in your Graveyard. If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. During each of your End Phases: Send the top 3 cards of your Deck to the Graveyard. -/
def gragonithLightswornDragon : Card :=
  { name := "光道龙 格拉古尼斯", kind := .monster { level := 6, atk := 2000, dfn := 1600, race := .dragon, attr := .light, fluxes := [{ me := true, atkUp := 300, defUp := 300, per := some { f := { series := some "Lightsworn" }, myGrave := true, distinct := true } }], piercing := true }, series := ["Lightsworn"] }

/-- 幻灵草（Grass Phantom）· 水属性 · 植物族 · 3 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 41249545 · 自己墓地每有 1 只 `{ name := some "幻灵草" }` 怪兽攻击力上升 500

这张卡的攻击力上升自己墓地存在的「幻灵草」的数量×500的数值。

This card gains 500 ATK for each "Grass Phantom" in your Graveyard. -/
def grassPhantom : Card :=
  { name := "幻灵草", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .plant, attr := .water, atkPer := some { f := { name := some "幻灵草" }, n := 500, myGrave := true } }, series := ["Phantom Knights"] }

/-- 守墓的异端者（Gravekeeper's Heretic）· 暗属性 · 魔法师族 · 4 星 · 攻 1800 / 守 1500 · 效果怪兽 · 密码 46955770 · 只要「王家长眠之谷」在场上表侧表示存在，这张卡不受其他卡的效果影响

①：只要这张卡在怪兽区域存在，并在场上有「王家长眠之谷」存在，这张卡不受这张卡以外的效果影响。

This card on the field is unaffected by all other card effects, as long as "Necrovalley" is also on the field. -/
def gravekeepersHeretic : Card :=
  { name := "守墓的异端者", kind := .monster { level := 4, atk := 1800, dfn := 1500, race := .spellcaster, attr := .dark, exempts := [{ me := true, immune := {}, whens := [.count { f := { name := some "王家长眠之谷", sort := .spell none }, mySpellTraps := true, oppSpellTraps := true } 1] }] }, series := ["Gravekeeper's"] }

/-- 守墓的长枪兵（Gravekeeper's Spear Soldier）· 暗属性 · 魔法师族 · 4 星 · 攻 1500 / 守 1000 · 效果怪兽 · 密码 63695531 · 贯穿

这张卡攻击守备表示的怪兽时，若这张卡的攻击力高于守备怪兽的守备力，则超过部分的数值对对方造成战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def gravekeepersSpearSoldier : Card :=
  { name := "守墓的长枪兵", kind := .monster { level := 4, atk := 1500, dfn := 1000, race := .spellcaster, attr := .dark, piercing := true }, series := ["Gravekeeper's"] }

/-- 红莲魔兽 塔·伊沙（Gren Maju Da Eiza）· 炎属性 · 恶魔族 · 3 星 · 攻 ? / 守 ? · 效果怪兽 · 密码 36584821 · 攻击力和守备力是自己除外状态的卡的数量 × 400

①：这张卡的攻击力·守备力变成自己的除外状态的卡数量×400。

This card's ATK/DEF become the number of your banished cards x 400. -/
def grenMajuDaEiza : Card :=
  { name := "红莲魔兽 塔·伊沙", kind := .monster { level := 3, atk := 0, dfn := 0, race := .fiend, attr := .fire, anyAtk := true, anyDfn := true, atkPer := some { f := { sort := .any }, n := 400, myBanished := true, dfn := true } }, series := ["Maju"] }

/-- 旋翼机人（Gyroid）· 风属性 · 机械族 · 3 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 18325492 · 每回合 1 次不会被战斗破坏

这张卡1回合1次不会被战斗破坏。（伤害计算适用）。

The first time this card would be destroyed by battle each turn, it is not destroyed. -/
def gyroid : Card :=
  { name := "旋翼机人", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .machine, attr := .wind, battleProof := some { times := some 1 } }, series := ["roid"] }

/-- 入侵蠕虫（Hack Worm）· 暗属性 · 机械族 · 1 星 · 攻 400 / 守 0 · 效果怪兽 · 密码 97466712 · 召唤规则的特殊召唤（对方场上没有怪兽）

①：对方场上没有怪兽存在的场合，这张卡可以从手卡特殊召唤。

If your opponent controls no monsters, you can Special Summon this card (from your hand). -/
def hackWorm : Card :=
  { name := "入侵蠕虫", kind := .monster { level := 1, atk := 400, dfn := 0, race := .machine, attr := .dark, proc := some { cond := .oppNone } }, series := ["Worm"] }

/-- 携手魔人（Hand-Holding Genie）· 暗属性 · 恶魔族 · 4 星 · 攻 1000 / 守 1600 · 效果怪兽 · 密码 94535485 · 守备力上升自己场上的其他表侧守备表示的怪兽的原本守备力的合计、对方不能选择这张卡以外的怪兽作为攻击对象

①：只要这张卡在怪兽区域存在，对方不能选择其他怪兽作为攻击对象。
②：这张卡的守备力上升这张卡以外的自己场上的表侧守备表示怪兽的原本守备力的合计数值。

Monsters your opponent controls cannot target monsters for attacks, except this one. Gains DEF equal to the combined original DEF of all other face-up Defense Position monsters you control. -/
def handHoldingGenie : Card :=
  { name := "携手魔人", kind := .monster { level := 4, atk := 1000, dfn := 1600, race := .fiend, attr := .dark, fluxes := [{ me := true, defUp := 1, per := some { f := {}, myField := true, other := true, stance := some true, sum := some .dfn } }], screen := some (.others { faceDown := true }) }, series := ["Djinn"] }

/-- 鹰身女妖的宠物龙（Harpie's Pet Dragon）· 风属性 · 龙族 · 7 星 · 攻 2000 / 守 2500 · 效果怪兽 · 密码 52040216 · 这张卡攻击力·守备力上升 300 × 场上的「Harpie Lady」的数量

①：这张卡的攻击力·守备力上升场上的「鹰身女郎」数量×300。

Gains 300 ATK/DEF for each "Harpie Lady" on the field. -/
def harpiesPetDragon : Card :=
  { name := "鹰身女妖的宠物龙", kind := .monster { level := 7, atk := 2000, dfn := 2500, race := .dragon, attr := .wind, fluxes := [{ me := true, atkUp := 300, defUp := 300, per := some { f := { name := some "鹰身女郎" }, myField := true, oppField := true } }] }, series := ["Harpie"] }

/-- 隼骑士（Hayabusa Knight）· 地属性 · 战士族 · 3 星 · 攻 1000 / 守 700 · 效果怪兽 · 密码 21015833 · 两次攻击

①：这张卡在同1次的战斗阶段中可以作2次攻击。

This card can make a second attack during each Battle Phase. -/
def hayabusaKnight : Card :=
  { name := "隼骑士", kind := .monster { level := 3, atk := 1000, dfn := 700, race := .warrior, attr := .earth, doubleAttack := true } }

/-- 原始太阳 赫利俄斯（Helios - The Primordial Sun）· 光属性 · 炎族 · 4 星 · 攻 ? / 守 ? · 效果怪兽 · 密码 54493213 · 攻击力和守备力是双方除外状态的怪兽的数量 × 100

①：这张卡的攻击力·守备力变成除外状态的怪兽数量×100。

This card's ATK/DEF become the number of banished monsters x 100. -/
def heliosThePrimordialSun : Card :=
  { name := "原始太阳 赫利俄斯", kind := .monster { level := 4, atk := 0, dfn := 0, race := .pyro, attr := .light, anyAtk := true, anyDfn := true, atkPer := some { f := {}, n := 100, myBanished := true, oppBanished := true, dfn := true } }, series := ["Helios"] }

/-- 双子太阳 赫利俄斯（Helios Duo Megistus）· 光属性 · 炎族 · 6 星 · 攻 ? / 守 ? · 效果怪兽 · 密码 80887952 · 召唤规则的特殊召唤（解放 1 只 `{ name := some "原始太阳 赫利俄斯" }` 怪兽）、攻击力和守备力是双方除外状态的怪兽的数量 × 200 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡可以用自己场上的1只「原始太阳 赫利俄斯」作为祭品特殊召唤。这张卡的攻击力·守备力为从游戏中除外的怪兽卡数量×200的数值。这张卡被战斗破坏送去墓地的场合，结束阶段时攻击力·守备力上升300并特殊召唤。

You can Special Summon this card (from your hand) by Tributing 1 "Helios - The Primordial Sun". This card's ATK/DEF become the number of banished monsters x 200. During the End Phase, if this card is in the GY because it was destroyed by battle and sent there this turn: You can Special Summon this card, and it gains 300 ATK/DEF. -/
def heliosDuoMegistus : Card :=
  { name := "双子太阳 赫利俄斯", kind := .monster { level := 6, atk := 0, dfn := 0, race := .pyro, attr := .light, anyAtk := true, anyDfn := true, proc := some { cost := .tribute { name := some "原始太阳 赫利俄斯" } }, atkPer := some { f := {}, n := 200, myBanished := true, oppBanished := true, dfn := true } }, series := ["Helios"] }

/-- 纹章兽 野迩（Heraldic Beast Eale）· 地属性 · 兽族 · 4 星 · 攻 1000 / 守 1800 · 效果怪兽 · 密码 82315772 · 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Heraldic Beast" }` 怪兽 2 只以上）

自己场上有名字带有「纹章兽」的怪兽2只以上存在的场合，这张卡可以从手卡特殊召唤。

If you control 2 or more "Heraldic Beast" monsters, you can Special Summon this card (from your hand). -/
def heraldicBeastEale : Card :=
  { name := "纹章兽 野迩", kind := .monster { level := 4, atk := 1000, dfn := 1800, race := .beast, attr := .earth, proc := some { cond := .control { series := some "Heraldic Beast" } 2 false } }, series := ["Heraldic", "Heraldic Beast"] }

/-- 荷鲁斯之黑炎龙 LV4（Horus the Black Flame Dragon LV4）· 炎属性 · 龙族 · 4 星 · 攻 1600 / 守 1000 · 效果怪兽 · 密码 75830094 · 控制权不能变更 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

只要这张卡在自己场上表侧表示存在，控制权不会被变更。这张卡战斗破坏怪兽的回合的结束阶段时，可以把这张卡送去墓地，从手卡·卡组特殊召唤1只「荷鲁斯之黑炎龙 LV6」。

Control of this face-up card cannot switch. During the End Phase, if this card destroyed a monster by battle this turn: You can send this face-up card to the Graveyard; Special Summon 1 "Horus the Black Flame Dragon LV6" from your hand or Deck. -/
def horusTheBlackFlameDragonLV4 : Card :=
  { name := "荷鲁斯之黑炎龙 LV4", kind := .monster { level := 4, atk := 1600, dfn := 1000, race := .dragon, attr := .fire, steady := true }, series := ["Horus", "Horus the Black Flame Dragon", "LV"] }

/-- 荷鲁斯之黑炎龙 LV6（Horus the Black Flame Dragon LV6）· 炎属性 · 龙族 · 6 星 · 攻 2300 / 守 1600 · 效果怪兽 · 密码 11224103 · 这张卡不受魔法卡的效果影响 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

只要这张卡在自己场上表侧表示存在，不会受到魔法效果的影响。这张卡战斗破坏怪兽的回合的结束阶段时，可以把这张卡送去墓地，从手卡·卡组特殊召唤1只「荷鲁斯之黑炎龙 LV8」。

This card is unaffected by Spell effects. During the End Phase, if this card destroyed a monster by battle this turn: You can send this face-up card to the Graveyard; Special Summon 1 "Horus the Black Flame Dragon LV8" from your hand or Deck. -/
def horusTheBlackFlameDragonLV6 : Card :=
  { name := "荷鲁斯之黑炎龙 LV6", kind := .monster { level := 6, atk := 2300, dfn := 1600, race := .dragon, attr := .fire, exempts := [{ me := true, immune := { kinds := [.spell] } }] }, series := ["Horus", "Horus the Black Flame Dragon", "LV"] }

/-- 荷鲁斯的仆人（Horus' Servant）· 炎属性 · 兽战士族 · 1 星 · 攻 100 / 守 100 · 效果怪兽 · 密码 9264485 · 场上表侧表示的 `{ series := some "Horus the Black Flame Dragon" }` 怪兽不能成为对方的效果的对象

①：只要这张卡在怪兽区域存在，对方不能把场上的「荷鲁斯之黑炎龙」卡作为效果的对象。

Your opponent cannot target face-up "Horus the Black Flame Dragon" monsters with Spells, Traps, or card effects. -/
def horusServant : Card :=
  { name := "荷鲁斯的仆人", kind := .monster { level := 1, atk := 100, dfn := 100, race := .beastWarrior, attr := .fire, shields := [{ f := { series := some "Horus the Black Flame Dragon" }, ward := { target := true, foe := true } }] }, series := ["Horus"] }

/-- 超级流星（Hoshiningen）· 光属性 · 天使族 · 2 星 · 攻 500 / 守 700 · 效果怪兽 · 密码 67629977 · 场上表侧表示的 `{ attrs := [.light] }` 怪兽攻击力上升 500，场上表侧表示的 `{ attrs := [.dark] }` 怪兽攻击力下降 400

①：场上的光属性怪兽的攻击力上升500，暗属性怪兽的攻击力下降400。

All LIGHT monsters on the field gain 500 ATK, also all DARK monsters on the field lose 400 ATK. -/
def hoshiningen : Card :=
  { name := "超级流星", kind := .monster { level := 2, atk := 500, dfn := 700, race := .fairy, attr := .light, boosts := [{ f := { attrs := [.light] }, atkUp := 500 }, { f := { attrs := [.dark] }, atkDown := 400 }] }, series := ["Attribute Booster"] }

/-- 地狱大百足（Hundred-Footed Horror）· 暗属性 · 昆虫族 · 7 星 · 攻 2600 / 守 1300 · 效果怪兽 · 密码 36029076 · 只有对方场上有怪兽的场合，这张卡可以不用解放作召唤、用这个方法出场的话，原本的攻击力·守备力变成 1300/1300

对方场上有怪兽存在，自己场上没有怪兽存在的场合，这张卡可以不用解放作召唤。这个方法召唤的这张卡的原本攻击力变成1300。

If your opponent controls a monster and you control no monsters, you can Normal Summon this card without Tributing, but its original ATK becomes 1300. -/
def hundredFootedHorror : Card :=
  { name := "地狱大百足", kind := .monster { level := 7, atk := 2600, dfn := 1300, race := .insect, attr := .dark, freeSummon := some (.noMonsters true), madeStat := some (1300, 1300) } }

/-- 因幡之白兔（Inaba White Rabbit）· 地属性 · 兽族 · 3 星 · 攻 700 / 守 500 · 效果怪兽 · 密码 77084837 · 不能特殊召唤、只能直接攻击

这张卡不能特殊召唤。召唤·反转的回合的结束阶段时回到主人的手卡。对方场上存在怪兽也只能直接攻击对方玩家。

This card cannot be Special Summoned. This card returns to the owner's hand during the End Phase of the turn that this card is Normal Summoned or flipped face-up. This monster attacks your opponent's Life Points directly. -/
def inabaWhiteRabbit : Card :=
  { name := "因幡之白兔", kind := .monster { level := 3, atk := 700, dfn := 500, race := .beast, attr := .earth, noSpecial := true, directAttack := true, onlyDirect := true, spirit := true } }

/-- 永火弓手（Infernity Archer）· 暗属性 · 恶魔族 · 6 星 · 攻 2000 / 守 1000 · 效果怪兽 · 密码 18724123 · 自己手卡是 0 张的场合，这张卡可以直接攻击

自己手卡是0张的场合，这张卡可以直接攻击对方玩家。

If you have no cards in your hand, this card can attack your opponent directly. -/
def infernityArcher : Card :=
  { name := "永火弓手", kind := .monster { level := 6, atk := 2000, dfn := 1000, race := .fiend, attr := .dark, directIf := some (.noHand) }, series := ["Infernity"] }

/-- 永火兽（Infernity Beast）· 暗属性 · 兽族 · 3 星 · 攻 1600 / 守 1200 · 效果怪兽 · 密码 7264861 · 自己没有手卡、这张卡攻击的场合，直到伤害步骤结束时对方不能发动魔法·陷阱卡

自己手卡是0张的场合，得到以下效果。这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动。

If this card attacks while you have no cards in your hand, your opponent cannot activate any Spell or Trap Cards until after the Damage Step. -/
def infernityBeast : Card :=
  { name := "永火兽", kind := .monster { level := 3, atk := 1600, dfn := 1200, race := .beast, attr := .dark, hold := some { what := { spells := true, traps := true }, attacks := true, noHand := true } }, series := ["Infernity"] }

/-- 永火守护者（Infernity Guardian）· 暗属性 · 恶魔族 · 4 星 · 攻 1200 / 守 1700 · 效果怪兽 · 密码 51566770 · 自己没有手卡时，这张卡不会被战斗破坏、不会被效果破坏

自己手卡是0张的场合，场上表侧表示存在的这张卡不会被战斗以及卡的效果破坏。

While you have no cards in your hand, this face-up card cannot be destroyed by battle or by card effects. -/
def infernityGuardian : Card :=
  { name := "永火守护者", kind := .monster { level := 4, atk := 1200, dfn := 1700, race := .fiend, attr := .dark, shields := [{ me := true, noHand := true, ward := { battle := true, destroy := true } }] }, series := ["Infernity", "Guardian"] }

/-- 空中的昆虫兵（Insect Soldiers of the Sky）· 风属性 · 昆虫族 · 3 星 · 攻 1000 / 守 800 · 效果怪兽 · 密码 7019529 · 这张卡攻击风属性的表侧表示怪兽的场合，伤害步骤内攻击力上升 1000

攻击风属性的怪兽时，伤害阶段时攻击力上升1000。

The ATK of this card increases by 1000 points whenever it attacks a WIND monster. -/
def insectSoldiersOfTheSky : Card :=
  { name := "空中的昆虫兵", kind := .monster { level := 3, atk := 1000, dfn := 800, race := .insect, attr := .wind, inBattle := [{ when := (.attacksAttr [.wind]), atkUp := 1000 }] } }

/-- 阻碍番茄（Interceptomato）· 地属性 · 植物族 · 2 星 · 攻 800 / 守 800 · 效果怪兽 · 密码 19113101 · 墓地发动的效果

把墓地的这张卡从游戏中除外才能发动。这个回合，自己受到的效果伤害变成0。这个效果在对方回合才能发动。

During your opponent's turn: You can banish this card from your Graveyard; this turn, any effect damage you take becomes 0 (this is a Quick Effect). -/
def interceptomato : Card :=
  { name := "阻碍番茄", kind := .monster { level := 2, atk := 800, dfn := 800, race := .plant, attr := .earth, graveFx := some { trigger := .free, effect := .relief { hurt := some { battle := false } }, oppTurn := true } } }

/-- 暗黑之侵略者（Invader of Darkness）· 暗属性 · 恶魔族 · 8 星 · 攻 2900 / 守 2500 · 效果怪兽 · 密码 56647086 · 对方不能发动速攻魔法卡

只要这张卡在自己场上以表侧表示存在，对方不能发动速攻魔法卡。

Your opponent cannot activate Quick-Play Spell Cards. -/
def invaderOfDarkness : Card :=
  { name := "暗黑之侵略者", kind := .monster { level := 8, atk := 2900, dfn := 2500, race := .fiend, attr := .dark, hold := some { what := { quickPlays := true } } } }

/-- 侵略之炎（Invasion of Flames）· 炎属性 · 炎族 · 3 星 · 攻 1300 / 守 1200 · 效果怪兽 · 密码 26082229 · 召唤成功时陷阱卡不能发动

这张卡召唤成功时，陷阱卡不能发动。

When this card is Normal Summoned successfully, no Trap Cards can be activated. -/
def invasionOfFlames : Card :=
  { name := "侵略之炎", kind := .monster { level := 3, atk := 1300, dfn := 1200, race := .pyro, attr := .fire, sumNoTraps := true }, series := ["Infestation"] }

/-- 光道圣骑士 简（Jain, Lightsworn Paladin）· 光属性 · 战士族 · 4 星 · 攻 1800 / 守 1200 · 效果怪兽 · 密码 96235275 · 这张卡攻击对方怪兽的场合，伤害步骤内攻击力上升 300 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：这张卡向对方怪兽攻击的伤害步骤内，这张卡的攻击力上升300。
②：自己结束阶段发动。从自己卡组上面把2张卡送去墓地。

If this card attacks an opponent's monster, it gains 300 ATK during the Damage Step only. Once per turn, during your End Phase: Send the top 2 cards of your Deck to the Graveyard. -/
def jainLightswornPaladin : Card :=
  { name := "光道圣骑士 简", kind := .monster { level := 4, atk := 1800, dfn := 1200, race := .warrior, attr := .light, inBattle := [{ when := .attacksMonster, atkUp := 300 }] }, series := ["Lightsworn"] }

/-- 鲛颚人（Jawsman）· 水属性 · 兽战士族 · 6 星 · 攻 2600 / 守 1600 · 效果怪兽 · 密码 50532786 · 这张卡上级召唤的场合，解放的怪兽必须全部是水属性怪兽、不能特殊召唤、自己场上每有 1 只 `{ attrs := [.water] }` 怪兽（这张卡以外）攻击力上升 300

这张卡不能特殊召唤。这张卡上级召唤的场合，解放的怪兽必须是水属性怪兽。这张卡的攻击力上升这张卡以外的自己场上表侧表示存在的水属性怪兽每1只300。

Cannot be Special Summoned. If you Tribute Summon this card, all Tributes must be WATER. This card gains 300 ATK for each face-up WATER monster you control, except this card. -/
def jawsman : Card :=
  { name := "鲛颚人", kind := .monster { level := 6, atk := 2600, dfn := 1600, race := .beastWarrior, attr := .water, tributeAttrs := [.water], noSpecial := true, atkPer := some { f := { attrs := [.water] }, n := 300, myField := true, other := true } } }

/-- 小丑王（Jester Lord）· 暗属性 · 魔法师族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 72992744 · 场上没有别的怪兽的场合，这张卡攻击力上升 1000 × 双方的魔法与陷阱区的卡（场地区域以外）的数量

场上没有这张卡以外的怪兽存在的场合，双方的魔法与陷阱卡区域存在的卡每有1张，这张卡的攻击力上升1000。

While this card is the only monster on the field, it gains 1000 ATK for each card in the Spell & Trap Card Zones. -/
def jesterLord : Card :=
  { name := "小丑王", kind := .monster { level := 1, atk := 0, dfn := 0, race := .spellcaster, attr := .dark, fluxes := [{ me := true, atkUp := 1000, per := some { f := { sort := .any }, mySpellTraps := true, oppSpellTraps := true, faceDown := true, noField := true }, whens := [.count { f := {}, myField := true, oppField := true, other := true, faceDown := true } 0 (some 0)] }] } }

/-- 人造人-念力震慑者（Jinzo）· 暗属性 · 机械族 · 6 星 · 攻 2400 / 守 1500 · 效果怪兽 · 密码 77585513 · 陷阱卡不能发动，场上的陷阱卡的效果无效

①：只要这张卡在怪兽区域存在，双方不能把陷阱卡的效果在场上发动，场上的陷阱卡的效果无效化。

Trap Cards, and their effects on the field, cannot be activated. Negate all Trap effects on the field. -/
def jinzo : Card :=
  { name := "人造人-念力震慑者", kind := .monster { level := 6, atk := 2400, dfn := 1500, race := .machine, attr := .dark, noTraps := true }, series := ["Jinzo"] }

/-- 人造人7号（Jinzo #7）· 暗属性 · 机械族 · 2 星 · 攻 500 / 守 400 · 效果怪兽 · 密码 32809211 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster can attack your opponent's Life Points directly. -/
def jinzo7 : Card :=
  { name := "人造人7号", kind := .monster { level := 2, atk := 500, dfn := 400, race := .machine, attr := .dark, directAttack := true }, series := ["Jinzo"] }

/-- 废品前锋（Junk Forward）· 地属性 · 战士族 · 3 星 · 攻 900 / 守 1500 · 效果怪兽 · 密码 56410040 · 召唤规则的特殊召唤（自己场上没有怪兽）

自己场上没有怪兽存在的场合，这张卡可以从手卡特殊召唤。

If you control no monsters, you can Special Summon this card (from your hand). -/
def junkForward : Card :=
  { name := "废品前锋", kind := .monster { level := 3, atk := 900, dfn := 1500, race := .warrior, attr := .earth, proc := some { cond := .noMonsters false } }, series := ["Junk"] }

/-- 废品从者（Junk Servant）· 地属性 · 战士族 · 4 星 · 攻 1500 / 守 1000 · 效果怪兽 · 密码 78922939 · 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Junk" }` 怪兽）

自己场上有名字带有「废品」的怪兽表侧表示存在的场合，这张卡可以从手卡特殊召唤。

If you control a "Junk" monster, you can Special Summon this card (from your hand). -/
def junkServant : Card :=
  { name := "废品从者", kind := .monster { level := 4, atk := 1500, dfn := 1000, race := .warrior, attr := .earth, proc := some { cond := .control { series := some "Junk" } 1 false } }, series := ["Junk"] }

/-- 朱罗纪原角龙（Jurrac Protops）· 炎属性 · 恐龙族 · 4 星 · 攻 1700 / 守 1200 · 效果怪兽 · 密码 23927545 · 对方场上每有 1 只 `{}` 怪兽（里侧表示的也算）攻击力上升 100

这张卡的攻击力上升对方场上存在的怪兽数量×100的数值。

Gains 100 ATK for each monster your opponent controls. -/
def jurracProtops : Card :=
  { name := "朱罗纪原角龙", kind := .monster { level := 4, atk := 1700, dfn := 1200, race := .dinosaur, attr := .fire, atkPer := some { f := {}, n := 100, oppField := true, faceDown := true } }, series := ["Jurrac"] }

/-- 帝王海马（Kaiser Sea Horse）· 光属性 · 海龙族 · 4 星 · 攻 1700 / 守 1650 · 效果怪兽 · 密码 17444133 · 上级召唤 `{ attrs := [.light] }` 怪兽的场合，这张卡可以作为 2 只的数量解放

①：光属性怪兽上级召唤的场合，这张卡可以作为2只的数量解放。

This card can be treated as 2 Tributes for the Tribute Summon of a LIGHT monster. -/
def kaiserSeaHorse : Card :=
  { name := "帝王海马", kind := .monster { level := 4, atk := 1700, dfn := 1650, race := .seaSerpent, attr := .light, doubleTribute := some { attrs := [.light] } } }

/-- 核成龙（Koa'ki Meiru Drago）· 风属性 · 龙族 · 4 星 · 攻 1900 / 守 1600 · 效果怪兽 · 密码 12435193 · 双方不能把光属性或暗属性怪兽特殊召唤 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡的控制者在每次自己结束阶段从手卡把1张「核成兽的钢核」送去墓地或把手卡1只龙族怪兽给对方观看。或者都不进行让这张卡破坏。
①：只要这张卡在怪兽区域存在，双方不能把光·暗属性怪兽特殊召唤。

During each of your End Phases, destroy this card unless you send 1 "Iron Core of Koa'ki Meiru" from your hand to the GY or reveal 1 Dragon monster in your hand. Neither player can Special Summon LIGHT or DARK monsters. -/
def koakiMeiruDrago : Card :=
  { name := "核成龙", kind := .monster { level := 4, atk := 1900, dfn := 1600, race := .dragon, attr := .wind, spLock := some { noSpecial := true, spExcept := some { notAttrs := [.light, .dark] } } }, series := ["Koa'ki Meiru"] }

/-- 核成魔神 华拉法（Koa'ki Meiru Valafar）· 炎属性 · 恶魔族 · 8 星 · 攻 3000 / 守 2100 · 效果怪兽 · 密码 72258771 · 这张卡不会被陷阱卡的效果破坏、这张卡可以把 1 只 `{ series := some "Koa'ki Meiru" }` 怪兽解放作上级召唤、贯穿 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡的控制者在每次自己的结束阶段从手卡把1张「核成兽的钢核」送去墓地。或者不送去墓地让这张卡破坏。这张卡可以把1只名字带有「核成」的怪兽解放作上级召唤。这张卡攻击守备表示怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。这张卡不会被陷阱卡的效果破坏。

During each of your End Phases, destroy this card unless you send 1 "Iron Core of Koa'ki Meiru" from your hand to the Graveyard. You can Tribute Summon this monster by Tributing 1 "Koa'ki Meiru" monster. This card cannot be destroyed by the effects of Trap Cards. During battle between this attacking card and a Defense Position monster whose DEF is lower than the ATK of this card, inflict the difference as Battle Damage to your opponent. -/
def koakiMeiruValafar : Card :=
  { name := "核成魔神 华拉法", kind := .monster { level := 8, atk := 3000, dfn := 2100, race := .fiend, attr := .fire, shields := [{ me := true, ward := { destroy := true, kinds := [.trap] } }], oneTribute := some { f := { series := some "Koa'ki Meiru" } }, piercing := true }, series := ["Koa'ki Meiru"] }

/-- 枪兵龙人（Lancer Dragonute）· 暗属性 · 龙族 · 4 星 · 攻 1500 / 守 1800 · 效果怪兽 · 密码 11125718 · 贯穿

①：这张卡向守备表示怪兽攻击的场合，给与攻击力超过那个守备力的数值的战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def lancerDragonute : Card :=
  { name := "枪兵龙人", kind := .monster { level := 4, atk := 1500, dfn := 1800, race := .dragon, attr := .dark, piercing := true } }

/-- 长枪鳞虫（Lancer Lindwurm）· 风属性 · 龙族 · 4 星 · 攻 1800 / 守 1200 · 效果怪兽 · 密码 46272804 · 贯穿

①：这张卡向守备表示怪兽攻击的场合，给与攻击力超过那个守备力的数值的战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def lancerLindwurm : Card :=
  { name := "长枪鳞虫", kind := .monster { level := 4, atk := 1800, dfn := 1200, race := .dragon, attr := .wind, piercing := true } }

/-- 野蛮人1号（Lava Battleguard）· 地属性 · 战士族 · 5 星 · 攻 1550 / 守 1800 · 效果怪兽 · 密码 20394040 · 自己场上的表侧表示的 `{ name := some "野蛮人2号" }` 怪兽每有 1 只攻击力上升 500

①：自己场上的「野蛮人2号」每有1只，这张卡的攻击力上升500。

Gains 500 ATK for each "Swamp Battleguard" you control. -/
def lavaBattleguard : Card :=
  { name := "野蛮人1号", kind := .monster { level := 5, atk := 1550, dfn := 1800, race := .warrior, attr := .earth, atkPer := some { f := { name := some "野蛮人2号" }, n := 500, myField := true } }, series := ["Battleguard", "Recolored counterpart"] }

/-- 熔岩焚烧者（Laval Burner）· 炎属性 · 炎族 · 5 星 · 攻 2100 / 守 1000 · 效果怪兽 · 密码 88958576 · 召唤规则的特殊召唤（自己墓地有 3 种以上卡名不同的 `{ series := some "Laval" }` 怪兽）

自己墓地有名字带有「熔岩」的怪兽3种类以上存在的场合，这张卡可以从手卡特殊召唤。

If you have 3 or more "Laval" monsters with different names in your Graveyard, you can Special Summon this card (from your hand). -/
def lavalBurner : Card :=
  { name := "熔岩焚烧者", kind := .monster { level := 5, atk := 2100, dfn := 1000, race := .pyro, attr := .fire, proc := some { cond := .grave { series := some "Laval" } 3 } }, series := ["Laval"] }

/-- 熔岩风神翼龙（Laval Coatl）· 炎属性 · 炎族 · 2 星 · 攻 1300 / 守 700 · 调整 · 效果怪兽 · 密码 45439263 · 召唤规则的特殊召唤（自己墓地有 3 种以上卡名不同的 `{ series := some "Laval" }` 怪兽）

自己墓地有名字带有「熔岩」的怪兽3种类以上存在的场合，这张卡可以从手卡特殊召唤。

If you have 3 or more "Laval" monsters with different names in your Graveyard, you can Special Summon this card (from your hand). -/
def lavalCoatl : Card :=
  { name := "熔岩风神翼龙", kind := .monster { level := 2, atk := 1300, dfn := 700, race := .pyro, attr := .fire, proc := some { cond := .grave { series := some "Laval" } 3 }, tuner := true }, series := ["Laval"] }

/-- 枯鲽叶 替代鲽（Leafplace Plaice）· 暗属性 · 念动力族 · 3 星 · 攻 ? / 守 ? · 效果怪兽 · 密码 50599453 · 对方墓地的卡每有 1 张攻击力和守备力上升 200 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这个卡名的①的效果1回合只能使用1次。
①：这张卡在手卡·墓地存在，对方墓地的卡数量比自己墓地的卡多的场合，自己准备阶段才能发动。这张卡特殊召唤。
②：这张卡的攻击力·守备力上升对方墓地的卡数量×200。

Gains 200 ATK/DEF for each card in your opponent's GY. During your Standby Phase, if this card is in your hand or GY and your opponent has more cards in their GY than you: You can Special Summon this card. You can only use this effect of "Leafplace Plaice" once per turn. -/
def leafplacePlaice : Card :=
  { name := "枯鲽叶 替代鲽", kind := .monster { level := 3, atk := 0, dfn := 0, race := .psychic, attr := .dark, anyAtk := true, anyDfn := true, atkPer := some { f := { sort := .any }, n := 200, oppGrave := true, dfn := true } } }

/-- 百足虫（Leghul）· 地属性 · 昆虫族 · 1 星 · 攻 300 / 守 350 · 效果怪兽 · 密码 12472242 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster may attack your opponent's Life Points directly. -/
def leghul : Card :=
  { name := "百足虫", kind := .monster { level := 1, atk := 300, dfn := 350, race := .insect, attr := .earth, directAttack := true } }

/-- 人狮兽（Leotaur）· 地属性 · 兽战士族 · 4 星 · 攻 1500 / 守 1600 · 效果怪兽 · 密码 98225108 · 这张卡和通常怪兽以外的怪兽战斗的场合，伤害步骤内攻击力上升 500

①：这张卡和通常怪兽以外的怪兽进行战斗的伤害步骤内，这张卡的攻击力上升500。

If this card battles a non-Normal Monster, this card gains 500 ATK during the Damage Step only. -/
def leotaur : Card :=
  { name := "人狮兽", kind := .monster { level := 4, atk := 1500, dfn := 1600, race := .beastWarrior, attr := .earth, inBattle := [{ when := .battlesNonNormal, atkUp := 500 }] } }

/-- 圣构体（Light Effigy）· 光属性 · 天使族 · 4 星 · 攻 1500 / 守 0 · 效果怪兽 · 密码 54766667 · 上级召唤 `{ attrs := [.light], normal := true }` 怪兽的场合，这张卡可以作为 2 只的数量解放

光属性的通常怪兽祭品召唤的场合，这1只怪兽可以作为2只的数量的祭品。

If you Tribute Summon a LIGHT Normal Monster, you can treat this 1 monster as 2 Tributes. -/
def lightEffigy : Card :=
  { name := "圣构体", kind := .monster { level := 4, atk := 1500, dfn := 0, race := .fairy, attr := .light, doubleTribute := some { attrs := [.light], normal := true } }, series := ["Effigy"] }

/-- 小奇美拉（Little Chimera）· 炎属性 · 兽族 · 2 星 · 攻 600 / 守 550 · 效果怪兽 · 密码 68658728 · 场上表侧表示的 `{ attrs := [.fire] }` 怪兽攻击力上升 500，场上表侧表示的 `{ attrs := [.water] }` 怪兽攻击力下降 400

只要这张卡在场上表侧表示存在，场上的炎属性怪兽的攻击力上升500，水属性怪兽的攻击力下降400。

All FIRE monsters on the field gain 500 ATK. All WATER monsters on the field lose 400 ATK. -/
def littleChimera : Card :=
  { name := "小奇美拉", kind := .monster { level := 2, atk := 600, dfn := 550, race := .beast, attr := .fire, boosts := [{ f := { attrs := [.fire] }, atkUp := 500 }, { f := { attrs := [.water] }, atkDown := 400 }] }, series := ["Attribute Booster", "Recolored counterpart"] }

/-- 失落守护者（Lost Guardian）· 地属性 · 岩石族 · 4 星 · 攻 100 / 守 ? · 效果怪兽 · 密码 45871897 · 原本的守备力是自己除外状态的岩石族怪兽的数量 × 700

这张卡原本的守备力，是自己除外的岩石族怪兽数×700。

The original DEF of this card equals the number of your banished Rock-Type monsters x 700. -/
def lostGuardian : Card :=
  { name := "失落守护者", kind := .monster { level := 4, atk := 100, dfn := 0, race := .rock, attr := .earth, anyDfn := true, atkPer := some { f := { races := [.rock] }, n := 700, myBanished := true, base := true, dfn := true, noAtk := true } }, series := ["Guardian"] }

/-- 太阳之战士（Luminous Soldier）· 光属性 · 战士族 · 5 星 · 攻 2100 / 守 1400 · 效果怪兽 · 密码 57482479 · 这张卡和暗属性的表侧表示怪兽战斗的场合，伤害步骤内攻击力上升 500

和暗属性的怪兽战斗的场合，伤害计算阶段这张卡的攻击力上升500。

If this card battles a DARK monster, increase the ATK of this card by 500 points during the Damage Step only. -/
def luminousSoldier : Card :=
  { name := "太阳之战士", kind := .monster { level := 5, atk := 2100, dfn := 1400, race := .warrior, attr := .light, inBattle := [{ when := (.battlesAttr [.dark]), atkUp := 500 }] } }

/-- 暗之精灵 卢娜（Luna the Dark Spirit）· 暗属性 · 恶魔族 · 4 星 · 攻 1600 / 守 1200 · 效果怪兽 · 密码 48596760 · 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.dark] }]`） · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡不能通常召唤。从自己墓地把1只暗属性怪兽除外的场合可以特殊召唤。
①：自己准备阶段发动。给与对方500伤害。

Cannot be Normal Summoned/Set. Must first be Special Summoned (from your hand) by banishing 1 DARK monster from your GY. Once per turn, during your Standby Phase: Inflict 500 damage to your opponent. -/
def lunaTheDarkSpirit : Card :=
  { name := "暗之精灵 卢娜", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .fiend, attr := .dark, nomi := true, proc := some { cost := .banish [{ attrs := [.dark] }] } }, series := ["Attribute Spirit"] }

/-- 机械王（Machine King）· 地属性 · 机械族 · 6 星 · 攻 2200 / 守 2000 · 效果怪兽 · 密码 46700124 · 场上每有 1 只 `{ races := [.machine] }` 怪兽攻击力上升 100

每1只在场上表侧表示存在的机械族怪兽，这张卡的攻击力上升100。

This card gains 100 ATK for each Machine-Type monster on the field. -/
def machineKing : Card :=
  { name := "机械王", kind := .monster { level := 6, atk := 2200, dfn := 2000, race := .machine, attr := .earth, atkPer := some { f := { races := [.machine] }, n := 100, myField := true, oppField := true } }, series := ["Machine King"] }

/-- 机械王-原型（Machine King Prototype）· 地属性 · 机械族 · 3 星 · 攻 1600 / 守 1500 · 效果怪兽 · 密码 89222931 · 场上每有 1 只 `{ races := [.machine] }` 怪兽（这张卡以外）攻击力和守备力上升 100

场上存在的这张卡以外的机械族怪兽每有1只，这张卡的攻击力·守备力上升100。

This card gains 100 ATK and DEF for each Machine-Type monster on the field, except this card. -/
def machineKingPrototype : Card :=
  { name := "机械王-原型", kind := .monster { level := 3, atk := 1600, dfn := 1500, race := .machine, attr := .earth, atkPer := some { f := { races := [.machine] }, n := 100, myField := true, oppField := true, other := true, dfn := true } }, series := ["Machine King"] }

/-- 猛进的剑角兽（Mad Sword Beast）· 地属性 · 恐龙族 · 4 星 · 攻 1400 / 守 1200 · 效果怪兽 · 密码 79870141 · 贯穿

攻击守备表示的怪兽时，这张卡的攻击力超过守备表示怪兽的守备力，对方受到这个超过的数值的战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage. -/
def madSwordBeast : Card :=
  { name := "猛进的剑角兽", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .dinosaur, attr := .earth, piercing := true } }

/-- 魔术女武神（Magician's Valkyria）· 光属性 · 魔法师族 · 4 星 · 攻 1600 / 守 1800 · 效果怪兽 · 密码 80304126 · 对方不能选择这张卡以外的表侧表示的 `{ races := [.spellcaster] }` 怪兽作为攻击对象

①：只要这张卡在怪兽区域存在，对方怪兽不能选择其他的魔法师族怪兽作为攻击对象。

Monsters your opponent controls cannot target face-up Spellcaster monsters for attacks, except this one. -/
def magiciansValkyria : Card :=
  { name := "魔术女武神", kind := .monster { level := 4, atk := 1600, dfn := 1800, race := .spellcaster, attr := .light, screen := some (.others { races := [.spellcaster] }) } }

/-- 摩诃毗卢（Maha Vailo）· 光属性 · 魔法师族 · 4 星 · 攻 1550 / 守 1400 · 效果怪兽 · 密码 93013676 · 这张卡攻击力上升 500 × 这张卡装备着的装备卡的数量

①：这张卡的攻击力上升这张卡装备的装备卡数量×500。

Gains 500 ATK for each Equip Card equipped to this card. -/
def mahaVailo : Card :=
  { name := "摩诃毗卢", kind := .monster { level := 4, atk := 1550, dfn := 1400, race := .spellcaster, attr := .light, fluxes := [{ me := true, atkUp := 500, equips := true }] } }

/-- 光神机-轰龙（Majestic Mech - Goryu）· 光属性 · 天使族 · 8 星 · 攻 2900 / 守 1800 · 效果怪兽 · 密码 95701283 · 这张卡可以把 1 只怪兽解放作上级召唤、贯穿 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡可以用1只祭品作召唤。这个方法召唤的场合，这张卡在结束阶段时送去墓地。此外，这张卡攻击守备表示怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

You can Tribute Summon (but not Set) this card with 1 Tribute. If Summoned this way, during the End Phase: Send it to the Graveyard. If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def majesticMechGoryu : Card :=
  { name := "光神机-轰龙", kind := .monster { level := 8, atk := 2900, dfn := 1800, race := .fairy, attr := .light, oneTribute := some {}, piercing := true }, series := ["Majestic Mech"] }

/-- 光神机-樱火（Majestic Mech - Ohka）· 光属性 · 天使族 · 6 星 · 攻 2400 / 守 1400 · 效果怪兽 · 密码 69303178 · 这张卡可以不用解放作召唤

这张卡可以不用祭品作召唤。这个方法召唤的场合，这张卡在结束阶段时送去墓地。

You can Normal Summon this card without Tributing. If you do, during the End Phase: Send it to the Graveyard. -/
def majesticMechOhka : Card :=
  { name := "光神机-樱火", kind := .monster { level := 6, atk := 2400, dfn := 1400, race := .fairy, attr := .light, freeSummon := some .free }, series := ["Majestic Mech"] }

/-- 武僧大师（Master Monk）· 地属性 · 岩石族 · 5 星 · 攻 1900 / 守 1000 · 效果怪兽 · 密码 49814180 · 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（解放 1 只 `{ name := some "武僧战士" }` 怪兽）、两次攻击

这张卡不能通常召唤。把自己场上存在的1只「武僧战士」做祭品的场合才能特殊召唤。这张卡1回合可以攻击2次。

This card cannot be Normal Summoned or Set. This card cannot be Special Summoned except by Tributing 1 "Monk Fighter". This card can attack twice during the same turn. -/
def masterMonk : Card :=
  { name := "武僧大师", kind := .monster { level := 5, atk := 1900, dfn := 1000, race := .rock, attr := .earth, nomi := true, noSpecial := true, proc := some { cost := .tribute { name := some "武僧战士" } }, doubleAttack := true }, series := ["Monk"] }

/-- 奇袭的又佐（Mataza the Zapper）· 暗属性 · 战士族 · 3 星 · 攻 1300 / 守 800 · 效果怪兽 · 密码 22609617 · 两次攻击、控制权不能变更

这张卡在同1个战斗阶段中可以进行2次攻击。这张卡在场上以表侧表示存在时，控制权不能被变更。

This card can make a second attack during each Battle Phase. Control of this face-up card on the field cannot switch. -/
def matazaTheZapper : Card :=
  { name := "奇袭的又佐", kind := .monster { level := 3, atk := 1300, dfn := 800, race := .warrior, attr := .dark, doubleAttack := true, steady := true } }

/-- 机械猎犬（Mechanical Hound）· 地属性 · 机械族 · 7 星 · 攻 2800 / 守 1500 · 效果怪兽 · 密码 22512237 · 自己没有手卡的场合，对方不能发动魔法卡

只要自己手卡数目是0张，对方不能发动魔法卡。

While you have no cards in your hand, your opponent cannot activate Spell Cards. -/
def mechanicalHound : Card :=
  { name := "机械猎犬", kind := .monster { level := 7, atk := 2800, dfn := 1500, race := .machine, attr := .earth, hold := some { what := { spells := true }, noHand := true } } }

/-- 人鱼骑士（Mermaid Knight）· 水属性 · 水族 · 4 星 · 攻 1500 / 守 700 · 效果怪兽 · 密码 24435369 · 只要「海」在场上表侧表示存在，这张卡在同 1 次的战斗阶段中可以作 2 次攻击

①：只要场上有「海」存在，这张卡在同1次的战斗阶段中可以作2次攻击。

While "Umi" is face-up on the field, this card can attack twice during the same Battle Phase. -/
def mermaidKnight : Card :=
  { name := "人鱼骑士", kind := .monster { level := 4, atk := 1500, dfn := 700, race := .aqua, attr := .water, twiceWith := some "海" } }

/-- 水精鳞-深渊肺鱼兵（Mermail Abysslung）· 水属性 · 鱼族 · 4 星 · 攻 1200 / 守 1800 · 效果怪兽 · 密码 95466842 · 自己场上表侧表示的 `{ attrs := [.water], side := some .mine }` 怪兽攻击力上升 300、对方不能选择这张卡以外的表侧表示的 `{ attrs := [.water] }` 怪兽作为攻击对象

只要这张卡在场上表侧表示存在，对方不能选择其他的水属性怪兽作为攻击对象。此外，只要这张卡在场上表侧表示存在，自己场上的水属性怪兽的攻击力上升300。

Your opponent cannot target face-up WATER monsters for attacks, except this one. All WATER monsters you control gain 300 ATK. -/
def mermailAbysslung : Card :=
  { name := "水精鳞-深渊肺鱼兵", kind := .monster { level := 4, atk := 1200, dfn := 1800, race := .fish, attr := .water, boosts := [{ f := { attrs := [.water], side := some .mine }, atkUp := 300 }], screen := some (.others { attrs := [.water] }) }, series := ["Abyss-", "Mermail"] }

/-- 马头鬼（Mezuki）· 地属性 · 不死族 · 4 星 · 攻 1700 / 守 800 · 效果怪兽 · 密码 92826944 · 墓地发动的效果

①：把墓地的这张卡除外，以自己墓地1只不死族怪兽为对象才能发动。那只不死族怪兽特殊召唤。

You can banish this card from your GY, then target 1 Zombie monster in your GY; Special Summon that target. -/
def mezuki : Card :=
  { name := "马头鬼", kind := .monster { level := 4, atk := 1700, dfn := 800, race := .zombie, attr := .earth, graveFx := some { effect := .reborn true { races := [.zombie] } } }, series := ["Yokai"] }

/-- 金毛犼（Milus Radiant）· 地属性 · 兽族 · 1 星 · 攻 300 / 守 250 · 效果怪兽 · 密码 7489323 · 场上表侧表示的 `{ attrs := [.earth] }` 怪兽攻击力上升 500，场上表侧表示的 `{ attrs := [.wind] }` 怪兽攻击力下降 400

只要这张卡在场上表侧表示存在，全部地属性的怪兽攻击力上升500。风属性的怪兽攻击力下降400。

As long as this card remains face-up on the field, increase the ATK of all EARTH monsters by 500 points and decrease the ATK of all WIND monsters by 400 points. -/
def milusRadiant : Card :=
  { name := "金毛犼", kind := .monster { level := 1, atk := 300, dfn := 250, race := .beast, attr := .earth, boosts := [{ f := { attrs := [.earth] }, atkUp := 500 }, { f := { attrs := [.wind] }, atkDown := 400 }] }, series := ["Attribute Booster"] }

/-- 似耳怪（Mimimic）· 地属性 · 机械族 · 3 星 · 攻 300 / 守 300 · 效果怪兽 · 密码 45651298 · 召唤规则的特殊召唤（对方场上有怪兽、自己场上有表侧表示的 `{ minLevel := 3, maxLevel := 3 }` 怪兽，1 回合 1 次）

对方场上有怪兽存在，自己场上有3星的怪兽存在的场合，这张卡可以从手卡特殊召唤。这个方法的「似耳怪」的特殊召唤1回合只能有1次。

If your opponent controls a monster and you control a Level 3 monster, you can Special Summon this card (from your hand). You can only Special Summon "Mimimic" once per turn this way. -/
def mimimic : Card :=
  { name := "似耳怪", kind := .monster { level := 3, atk := 300, dfn := 300, race := .machine, attr := .earth, proc := some { cond := .control { minLevel := 3, maxLevel := 3 } 1 true, once := true } } }

/-- 幻影之龙（Mirage Dragon）· 光属性 · 龙族 · 4 星 · 攻 1600 / 守 600 · 效果怪兽 · 密码 15960641 · 战斗阶段中对方不能发动陷阱卡

①：只要这张卡在怪兽区域存在，对方在战斗阶段不能把陷阱卡发动。

Your opponent cannot activate Trap Cards during the Battle Phase. -/
def mirageDragon : Card :=
  { name := "幻影之龙", kind := .monster { level := 4, atk := 1600, dfn := 600, race := .dragon, attr := .light, foeNoTrapsInBattle := true } }

/-- 迷雾恶魔（Mist Archfiend）· 暗属性 · 恶魔族 · 5 星 · 攻 2400 / 守 0 · 效果怪兽 · 密码 28601770 · 这张卡可以不用解放作召唤 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：这张卡可以不用解放作召唤。
②：这张卡的①的方法召唤的场合，结束阶段发动。这张卡破坏，自己受到1000伤害。

You can Normal Summon this card without Tributing. Once per turn, during the End Phase, if this card was Summoned this way: Destroy this card, and if you do, take 1000 damage. -/
def mistArchfiend : Card :=
  { name := "迷雾恶魔", kind := .monster { level := 5, atk := 2400, dfn := 0, race := .fiend, attr := .dark, freeSummon := some .free }, series := ["Archfiend"] }

/-- 武僧战士（Monk Fighter）· 地属性 · 岩石族 · 3 星 · 攻 1300 / 守 1000 · 效果怪兽 · 密码 3810071 · 这张卡进行的战斗中自己不受战斗伤害

这张卡进行战斗使控制者受到的战斗伤害为0。

Battle Damage to this card's controller from a battle involving this card becomes 0. -/
def monkFighter : Card :=
  { name := "武僧战士", kind := .monster { level := 3, atk := 1300, dfn := 1000, race := .rock, attr := .earth, noBattleDamage := true }, series := ["Monk"] }

/-- 姆多拉（Mudora）· 地属性 · 天使族 · 4 星 · 攻 1500 / 守 1800 · 效果怪兽 · 密码 82108372 · 自己墓地每有 1 只 `{ races := [.fairy] }` 怪兽攻击力上升 200

自己墓地里每存在1只天使族怪兽，这张卡的攻击力上升200点。

Gains 200 ATK for each Fairy monster in your GY. -/
def mudora : Card :=
  { name := "姆多拉", kind := .monster { level := 4, atk := 1500, dfn := 1800, race := .fairy, attr := .earth, atkPer := some { f := { races := [.fairy] }, n := 200, myGrave := true } } }

/-- 姆卡姆卡（Muka Muka）· 地属性 · 岩石族 · 2 星 · 攻 600 / 守 300 · 效果怪兽 · 密码 46657337 · 自己的手卡每有 1 张攻击力和守备力上升 300

只要这张卡表侧表示在场上存在，控制者手上每有1张卡，这张卡的攻击力·守备力上升300。

Gains 300 ATK/DEF for each card in your hand. -/
def mukaMuka : Card :=
  { name := "姆卡姆卡", kind := .monster { level := 2, atk := 600, dfn := 300, race := .rock, attr := .earth, atkPer := some { f := { sort := .any }, n := 300, myHand := true, dfn := true } } }

/-- 魔法灯（Mystic Lamp）· 暗属性 · 魔法师族 · 1 星 · 攻 400 / 守 300 · 效果怪兽 · 密码 98049915 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster can attack your opponent's Life Points directly. -/
def mysticLamp : Card :=
  { name := "魔法灯", kind := .monster { level := 1, atk := 400, dfn := 300, race := .spellcaster, attr := .dark, directAttack := true } }

/-- 幻水龙（Mythic Water Dragon）· 水属性 · 龙族 · 8 星 · 攻 1000 / 守 2000 · 效果怪兽 · 密码 92841002 · 召唤规则的特殊召唤（自己场上有表侧表示的 `{ attrs := [.earth] }` 怪兽，1 回合 1 次）

自己场上有地属性怪兽存在的场合，这张卡可以从手卡特殊召唤。这个方法的「幻水龙」的特殊召唤1回合只能有1次。

If you control an EARTH monster, you can Special Summon this card (from your hand). You can only Special Summon "Mythic Water Dragon" once per turn this way. -/
def mythicWaterDragon : Card :=
  { name := "幻水龙", kind := .monster { level := 8, atk := 1000, dfn := 2000, race := .dragon, attr := .water, proc := some { cond := .control { attrs := [.earth] } 1 false, once := true } } }

/-- 自然竹笋（Naturia Bamboo Shoot）· 地属性 · 植物族 · 5 星 · 攻 2000 / 守 2000 · 效果怪兽 · 密码 20174189 · 把「Naturia」怪兽解放作上级召唤的这张卡在场的场合，对方不能发动魔法·陷阱卡

把名字带有「自然」的怪兽解放作上级召唤成功的这张卡只要在场上表侧表示存在，对方不能把魔法·陷阱卡发动。

While you control this face-up card that was Tribute Summoned by Tributing a "Naturia" monster, your opponent cannot activate Spell/Trap Cards. -/
def naturiaBambooShoot : Card :=
  { name := "自然竹笋", kind := .monster { level := 5, atk := 2000, dfn := 2000, race := .plant, attr := .earth, hold := some { what := { spells := true, traps := true }, raised := some { series := some "Naturia" } } }, series := ["Naturia"] }

/-- 自然蜻蜓（Naturia Dragonfly）· 地属性 · 昆虫族 · 4 星 · 攻 1200 / 守 400 · 效果怪兽 · 密码 70083723 · 自己墓地每有 1 只 `{ series := some "Naturia" }` 怪兽攻击力上升 200、和攻击力 2000 以上的怪兽战斗时不会被战斗破坏

这张卡不会被和攻击力2000以上的怪兽的战斗破坏。这张卡的攻击力上升自己墓地存在的名字带有「自然」的怪兽数量×200的数值。

Cannot be destroyed by battle with a monster that has 2000 or more ATK. Gains 200 ATK for each "Naturia" monster in your GY. -/
def naturiaDragonfly : Card :=
  { name := "自然蜻蜓", kind := .monster { level := 4, atk := 1200, dfn := 400, race := .insect, attr := .earth, atkPer := some { f := { series := some "Naturia" }, n := 200, myGrave := true }, battleProof := some { minAtk := some 2000 } }, series := ["Naturia"] }

/-- 死灵防御者（Necro Defender）· 暗属性 · 恶魔族 · 2 星 · 攻 0 / 守 800 · 效果怪兽 · 密码 77700347 · 墓地发动的效果

自己的主要阶段时，把墓地存在的这张卡从游戏中除外，选择自己场上存在的1只怪兽才能发动。直到下次的对方的结束阶段时，选择的怪兽不会被战斗破坏，选择的怪兽的战斗发生的对自己的战斗伤害变成0。

During your Main Phase, you can remove from play this card from your Graveyard to select 1 monster you control. Until your opponent's next End Phase, that monster cannot be destroyed by battle, and you take no Battle Damage from battles involving it. -/
def necroDefender : Card :=
  { name := "死灵防御者", kind := .monster { level := 2, atk := 0, dfn := 800, race := .fiend, attr := .dark, graveFx := some { effect := .ward (.one { faceDown := true, side := some .mine } false) [{ battle := true, calm := true }] } } }

/-- 新炎狱剑士（Neo Flamvell Sabre）· 炎属性 · 炎族 · 4 星 · 攻 1500 / 守 200 · 效果怪兽 · 密码 91554542 · 对方墓地的卡在 8 张以上的场合，这张卡攻击力下降 300；对方墓地的卡在 4 张以下的场合，这张卡攻击力上升 600

对方墓地存在的卡是4张以下的场合，这张卡的攻击力上升600。对方墓地存在的卡是8张以上的场合，这张卡的攻击力下降300。

While your opponent has 4 or less cards in their GY, this card gains 600 ATK. While your opponent has 8 or more cards in their GY, this card loses 300 ATK. -/
def neoFlamvellSabre : Card :=
  { name := "新炎狱剑士", kind := .monster { level := 4, atk := 1500, dfn := 200, race := .pyro, attr := .fire, fluxes := [{ me := true, atkDown := 300, whens := [.count { f := { sort := .any }, oppGrave := true } 8], fixed := true }, { me := true, atkUp := 600, whens := [.count { f := { sort := .any }, oppGrave := true } 0 (some 4)], fixed := true }] }, series := ["Flamvell"] }

/-- 新空间侠·火焰甲虫（Neo-Spacian Flare Scarab）· 炎属性 · 昆虫族 · 3 星 · 攻 500 / 守 500 · 效果怪兽 · 密码 89621922 · 对方的魔法与陷阱区的卡（里侧表示的也算）每有 1 张攻击力上升 400

①：这张卡的攻击力上升对方场上的魔法·陷阱卡数量×400。

Gains 400 ATK for each Spell/Trap your opponent controls. -/
def neoSpacianFlareScarab : Card :=
  { name := "新空间侠·火焰甲虫", kind := .monster { level := 3, atk := 500, dfn := 500, race := .insect, attr := .fire, atkPer := some { f := { sort := .any }, n := 400, oppSpellTraps := true, faceDown := true } }, series := ["Neo-Spacian"] }

/-- 深夜急行骑士（Night Express Knight）· 地属性 · 机械族 · 10 星 · 攻 3000 / 守 3000 · 效果怪兽 · 密码 51126152 · 不能从卡组特殊召唤、这张卡可以不用解放作召唤、用这个方法出场的话，原本的攻击力·守备力变成 0/3000

这张卡不能从卡组特殊召唤。
①：这张卡可以不用解放作召唤。
②：这张卡的①的方法召唤的这张卡的原本攻击力变成0。

Cannot be Special Summoned from the Deck. You can Normal Summon this card without Tributing, but its original ATK becomes 0. -/
def nightExpressKnight : Card :=
  { name := "深夜急行骑士", kind := .monster { level := 10, atk := 3000, dfn := 3000, race := .machine, attr := .earth, noSpDeck := true, freeSummon := some .free, madeStat := some (0, 3000) }, series := ["Train"] }

/-- 梦魇马（Nightmare Horse）· 暗属性 · 不死族 · 2 星 · 攻 500 / 守 400 · 效果怪兽 · 密码 59290628 · 直接攻击

这张卡在对方场上存在怪兽的状态下也能对对方进行直接攻击。

This card can attack your opponent's Life Points directly even if there is a monster on your opponent's side of the field. -/
def nightmareHorse : Card :=
  { name := "梦魇马", kind := .monster { level := 2, atk := 500, dfn := 400, race := .zombie, attr := .dark, directAttack := true } }

/-- 圣骑士 高文（Noble Knight Gawayn）· 光属性 · 战士族 · 4 星 · 攻 1900 / 守 500 · 效果怪兽 · 密码 19680539 · 召唤规则的特殊召唤（自己场上有表侧表示的 `{ attrs := [.light], normal := true }` 怪兽，只能表侧守备表示）

自己场上有光属性的通常怪兽存在的场合，这张卡可以从手卡表侧守备表示特殊召唤。

If you control a LIGHT Normal Monster, you can Special Summon this card (from your hand) in Defense Position. -/
def nobleKnightGawayn : Card :=
  { name := "圣骑士 高文", kind := .monster { level := 4, atk := 1900, dfn := 500, race := .warrior, attr := .light, proc := some { cond := .control { attrs := [.light], normal := true } 1 false, pos := some .defense } }, series := ["Noble Knight"] }

/-- 后被称为龟的神（Numen erat Testudo）· 水属性 · 水族 · 5 星 · 攻 1800 / 守 0 · 效果怪兽 · 密码 83061014 · 双方不能把攻击力 1800 以下的怪兽特殊召唤

只要这张卡在场上表侧表示存在，双方不能把攻击力1800以下的怪兽特殊召唤。

Neither player can Special Summon monsters with 1800 or less ATK. -/
def numenEratTestudo : Card :=
  { name := "后被称为龟的神", kind := .monster { level := 5, atk := 1800, dfn := 0, race := .aqua, attr := .water, spLock := some { noSpecial := true, spExcept := some { minAtk := some 1801, orAny := true } } } }

/-- 翻弄敌人的精灵剑士（Obnoxious Celtic Guard）· 地属性 · 战士族 · 4 星 · 攻 1400 / 守 1200 · 效果怪兽 · 密码 52077741 · 和攻击力 1900 以上的怪兽战斗时不会被战斗破坏

①：这张卡不会被和攻击力1900以上的怪兽的战斗破坏。

Cannot be destroyed by battle with a monster that has 1900 or more ATK. -/
def obnoxiousCelticGuard : Card :=
  { name := "翻弄敌人的精灵剑士", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .warrior, attr := .earth, battleProof := some { minAtk := some 1900 } }, series := ["Celtic Guard"] }

/-- 巨口（Ooguchi）· 水属性 · 水族 · 1 星 · 攻 300 / 守 250 · 效果怪兽 · 密码 58861941 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster may attack your opponent's Life Points directly. -/
def ooguchi : Card :=
  { name := "巨口", kind := .monster { level := 1, atk := 300, dfn := 250, race := .aqua, attr := .water, directAttack := true } }

/-- 亲子玉米（Papa-Corn）· 地属性 · 植物族 · 4 星 · 攻 1200 / 守 800 · 效果怪兽 · 密码 73776643 · 场上有场地魔法卡的场合，这张卡攻击力上升 1000

场地魔法卡表侧表示存在的场合，这张卡的攻击力上升1000。

While a Field Spell Card is face-up on the field, this card gains 1000 ATK. -/
def papaCorn : Card :=
  { name := "亲子玉米", kind := .monster { level := 4, atk := 1200, dfn := 800, race := .plant, attr := .earth, fluxes := [{ me := true, atkUp := 1000, whens := [.count { f := { sort := .spell (some .field) }, mySpellTraps := true, oppSpellTraps := true } 1] }] }, series := ["Corn"] }

/-- 寄生体 壁虱（Parasitic Ticky）· 地属性 · 昆虫族 · 1 星 · 攻 ? / 守 ? · 效果怪兽 · 密码 87978805 · 攻击力和守备力是场上的衍生物的数量 × 500

这张卡的攻击力·守备力是场上的衍生物的数量×500的数值。

The ATK and DEF of this card are each equal to the number of tokens on the field x 500. -/
def parasiticTicky : Card :=
  { name := "寄生体 壁虱", kind := .monster { level := 1, atk := 0, dfn := 0, race := .insect, attr := .earth, anyAtk := true, anyDfn := true, atkPer := some { f := {}, n := 500, myField := true, oppField := true, tokens := true, dfn := true } } }

/-- 星间龙 秒差龙（Parsec, the Interstellar Dragon）· 光属性 · 龙族 · 8 星 · 攻 800 / 守 800 · 效果怪兽 · 密码 32872833 · 自己场上有表侧表示的 `{ minLevel := 8, maxLevel := 8 }` 怪兽的场合，这张卡可以不用解放作召唤

自己场上有8星的怪兽存在的场合，这张卡可以不用解放作召唤。

If you control a Level 8 monster, you can Normal Summon this card without Tributing. -/
def parsecTheInterstellarDragon : Card :=
  { name := "星间龙 秒差龙", kind := .monster { level := 8, atk := 800, dfn := 800, race := .dragon, attr := .light, freeSummon := some (.control { minLevel := 8, maxLevel := 8 } 1 false) } }

/-- 月之女战士（Penumbral Soldier Lady）· 暗属性 · 战士族 · 6 星 · 攻 2100 / 守 1400 · 效果怪兽 · 密码 64751286 · 这张卡和光属性的表侧表示怪兽战斗的场合，伤害步骤内攻击力上升 1000

与光属性怪兽战斗的场合，在伤害步骤内这张卡攻击力上升1000。

If this card battles a LIGHT monster, this card gains 1000 ATK during the Damage Step only. -/
def penumbralSoldierLady : Card :=
  { name := "月之女战士", kind := .monster { level := 6, atk := 2100, dfn := 1400, race := .warrior, attr := .dark, inBattle := [{ when := (.battlesAttr [.light]), atkUp := 1000 }] } }

/-- 完美机械王（Perfect Machine King）· 地属性 · 机械族 · 8 星 · 攻 2700 / 守 1500 · 效果怪兽 · 密码 18891691 · 场上每有 1 只 `{ races := [.machine] }` 怪兽（这张卡以外）攻击力上升 500

场上存在的这张卡以外的机械族怪兽每有1只，这张卡的攻击力上升500。

This card gains 500 ATK for each other Machine-Type monster on the field. -/
def perfectMachineKing : Card :=
  { name := "完美机械王", kind := .monster { level := 8, atk := 2700, dfn := 1500, race := .machine, attr := .earth, atkPer := some { f := { races := [.machine] }, n := 500, myField := true, oppField := true, other := true } }, series := ["Machine King"] }

/-- 娱乐伙伴 时事秀舞者（Performapal Revue Dancer）· 光属性 · 魔法师族 · 3 星 · 攻 800 / 守 1000 · 效果怪兽 · 密码 36527535 · 上级召唤 `{ series := some "Performapal" }` 怪兽的场合，这张卡可以作为 2 只的数量解放、召唤规则的特殊召唤（只有对方场上有怪兽）

①：对方场上有怪兽存在，自己场上没有怪兽存在的场合，这张卡可以从手卡特殊召唤。
②：「娱乐伙伴」怪兽上级召唤的场合，这张卡可以作为2只的数量解放。

If your opponent controls a monster and you control no monsters, you can Special Summon this card (from your hand). This card can be treated as 2 Tributes for the Tribute Summon of a "Performapal" monster. -/
def performapalRevueDancer : Card :=
  { name := "娱乐伙伴 时事秀舞者", kind := .monster { level := 3, atk := 800, dfn := 1000, race := .spellcaster, attr := .light, doubleTribute := some { series := some "Performapal" }, proc := some { cond := .noMonsters true } }, series := ["Performapal"] }

/-- 幻兽 雷霆飞马（Phantom Beast Thunder-Pegasus）· 光属性 · 兽战士族 · 4 星 · 攻 700 / 守 2000 · 效果怪兽 · 密码 34961968 · 墓地发动的效果

对方怪兽的攻击宣言时，把墓地的这张卡从游戏中除外，选择自己场上1只名字带有「幻兽」的怪兽才能发动。这个回合，选择的自己怪兽不会被战斗破坏。

When an opponent's monster declares an attack: You can banish this card from your GY, then target 1 "Phantom Beast" monster you control; that monster you control cannot be destroyed by battle this turn. -/
def phantomBeastThunderPegasus : Card :=
  { name := "幻兽 雷霆飞马", kind := .monster { level := 4, atk := 700, dfn := 2000, race := .beastWarrior, attr := .light, graveFx := some { trigger := (.attack false), effect := .ward (.one { series := some "Phantom Beast", side := some .mine } false) [{ battle := true }] } }, series := ["Phantom Beast"] }

/-- 幻兽 野角驼鹿（Phantom Beast Wild-Horn）· 地属性 · 兽战士族 · 4 星 · 攻 1700 / 守 0 · 效果怪兽 · 密码 7576264 · 贯穿

这张卡攻击守备表示怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

If this card attacks a Defense Position monster, inflict piercing battle damage. -/
def phantomBeastWildHorn : Card :=
  { name := "幻兽 野角驼鹿", kind := .monster { level := 4, atk := 1700, dfn := 0, race := .beastWarrior, attr := .earth, piercing := true }, series := ["Phantom Beast"] }

/-- 凤王兽 铠楼罗（Phoenix Beast Gairuda）· 风属性 · 鸟兽族 · 6 星 · 攻 2500 / 守 1200 · 效果怪兽 · 密码 43791861 · 这张卡攻击对方怪兽的场合，伤害步骤内攻击力上升 300

这张卡向对方怪兽攻击的场合，伤害步骤内攻击力上升300。

If this card attacks an opponent's monster, this card gains 300 ATK during the Damage Step only. -/
def phoenixBeastGairuda : Card :=
  { name := "凤王兽 铠楼罗", kind := .monster { level := 6, atk := 2500, dfn := 1200, race := .wingedBeast, attr := .wind, inBattle := [{ when := .attacksMonster, atkUp := 300 }] }, series := ["Sparrow Family"] }

/-- 光子法阵师（Photon Circle）· 光属性 · 魔法师族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 64145892 · 这张卡进行的战斗中自己受到的战斗伤害变成一半

这张卡的战斗发生的对自己的战斗伤害变成一半。

Any Battle Damage you take from battles involving this card is halved. -/
def photonCircle : Card :=
  { name := "光子法阵师", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .spellcaster, attr := .light, halfTakes := true }, series := ["Photon"] }

/-- 光子粉碎者（Photon Crusher）· 光属性 · 战士族 · 4 星 · 攻 2000 / 守 0 · 效果怪兽 · 密码 1362589 · 攻击的场合伤害步骤结束时变成守备表示

①：这张卡攻击的场合，伤害步骤结束时变成守备表示。

If this card attacks, it is changed to Defense Position at the end of the Damage Step. -/
def photonCrusher : Card :=
  { name := "光子粉碎者", kind := .monster { level := 4, atk := 2000, dfn := 0, race := .warrior, attr := .light, defAfterAttack := true }, series := ["Photon"] }

/-- 冰结界的修验者（Pilgrim of the Ice Barrier）· 水属性 · 战士族 · 4 星 · 攻 1500 / 守 1000 · 效果怪兽 · 密码 20700531 · 和攻击力 1900 以上的怪兽战斗时不会被战斗破坏

①：这张卡不会被和攻击力1900以上的怪兽的战斗破坏。

Cannot be destroyed by battle with a monster that has 1900 or more ATK. -/
def pilgrimOfTheIceBarrier : Card :=
  { name := "冰结界的修验者", kind := .monster { level := 4, atk := 1500, dfn := 1000, race := .warrior, attr := .water, battleProof := some { minAtk := some 1900 } }, series := ["Ice Barrier"] }

/-- 漆黑的战士 狼人（Pitch-Black Warwolf）· 暗属性 · 兽战士族 · 4 星 · 攻 1600 / 守 600 · 效果怪兽 · 密码 88975532 · 战斗阶段中对方不能发动陷阱卡

①：只要这张卡在怪兽区域存在，对方在战斗阶段不能把陷阱卡发动。

Your opponent cannot activate Trap Cards during the Battle Phase. -/
def pitchBlackWarwolf : Card :=
  { name := "漆黑的战士 狼人", kind := .monster { level := 4, atk := 1600, dfn := 600, race := .beastWarrior, attr := .dark, foeNoTrapsInBattle := true } }

/-- 强力侵略者（Power Invader）· 暗属性 · 恶魔族 · 5 星 · 攻 2200 / 守 0 · 效果怪兽 · 密码 18842395 · 对方场上有 2 只以上怪兽的场合，这张卡可以不用解放作召唤

对方场上有怪兽2只以上存在的场合，这张卡可以不用解放作召唤。

If your opponent controls 2 or more monsters, you can Normal Summon this card without Tributing. -/
def powerInvader : Card :=
  { name := "强力侵略者", kind := .monster { level := 5, atk := 2200, dfn := 0, race := .fiend, attr := .dark, freeSummon := some (.oppAtLeast 2) } }

/-- 强化调整龙（Powered Tuner）· 水属性 · 龙族 · 4 星 · 攻 1400 / 守 1000 · 效果怪兽 · 密码 50621530 · 这张卡攻击力上升 500 × 场上的表侧表示的调整的数量

这张卡的攻击力上升场上表侧表示存在的调整数量×500的数值。

This card gains 500 ATK for each face-up Tuner monster on the field. -/
def poweredTuner : Card :=
  { name := "强化调整龙", kind := .monster { level := 4, atk := 1400, dfn := 1000, race := .dragon, attr := .water, fluxes := [{ me := true, atkUp := 500, per := some { f := { only := some .tuner }, myField := true, oppField := true } }] } }

/-- 炎神机-紫龙（Pyrotech Mech - Shiryu）· 炎属性 · 炎族 · 8 星 · 攻 2900 / 守 1800 · 效果怪兽 · 密码 61231400 · 这张卡可以把 1 只怪兽解放作上级召唤、贯穿 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡可以把1只怪兽解放作召唤。这个方法召唤的场合，自己在每次结束阶段受到1000分伤害。这张卡向守备表示怪兽攻击时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

You can Tribute Summon this card with 1 Tribute. If Summoned this way, during each End Phase: You take 1000 damage. If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def pyrotechMechShiryu : Card :=
  { name := "炎神机-紫龙", kind := .monster { level := 8, atk := 2900, dfn := 1800, race := .pyro, attr := .fire, oneTribute := some {}, piercing := true } }

/-- 凛天使 蔷薇之女王（Queen Angel of Roses）· 地属性 · 植物族 · 7 星 · 攻 2400 / 守 1300 · 效果怪兽 · 密码 96470883 · 这张卡可以把 1 只 `{ races := [.plant] }` 怪兽解放作上级召唤 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡可以把1只植物族怪兽解放表侧攻击表示上级召唤。自己的准备阶段时只有1次，场上表侧表示存在的1只攻击力最低的怪兽破坏。

You can Tribute Summon this card in face-up Attack Position by Tributing 1 Plant monster. Once per turn, during your Standby Phase: Destroy the 1 face-up monster on the field that has the lowest ATK (your choice, if tied). -/
def queenAngelOfRoses : Card :=
  { name := "凛天使 蔷薇之女王", kind := .monster { level := 7, atk := 2400, dfn := 1300, race := .plant, attr := .earth, oneTribute := some { f := { races := [.plant] } } }, series := ["Rose"] }

/-- 女王的影武者（Queen's Double）· 地属性 · 战士族 · 1 星 · 攻 350 / 守 300 · 效果怪兽 · 密码 5901497 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster may attack your opponent's Life Points directly. -/
def queensDouble : Card :=
  { name := "女王的影武者", kind := .monster { level := 1, atk := 350, dfn := 300, race := .warrior, attr := .earth, directAttack := true }, series := ["Recolored counterpart"] }

/-- 深海之怒（Rage of the Deep Sea）· 水属性 · 鱼族 · 5 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 73778008 · 自己墓地每有 1 只 `{ races := [.fish, .seaSerpent, .aqua] }` 怪兽攻击力和守备力上升 500

这张卡的攻击力·守备力上升自己墓地存在的鱼族·海龙族·水族怪兽数量×500的数值。

This card gains 500 ATK and DEF for each Fish, Sea Serpent, or Aqua-Type monster in your Graveyard. -/
def rageOfTheDeepSea : Card :=
  { name := "深海之怒", kind := .monster { level := 5, atk := 0, dfn := 0, race := .fish, attr := .water, atkPer := some { f := { races := [.fish, .seaSerpent, .aqua] }, n := 500, myGrave := true, dfn := true } } }

/-- 彩虹花（Rainbow Flower）· 地属性 · 植物族 · 2 星 · 攻 400 / 守 500 · 效果怪兽 · 密码 21347810 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster may attack your opponent's Life Points directly. -/
def rainbowFlower : Card :=
  { name := "彩虹花", kind := .monster { level := 2, atk := 400, dfn := 500, race := .plant, attr := .earth, directAttack := true } }

/-- 复王龙EX（Re: EX）· 光属性 · 恐龙族 · 4 星 · 攻 1900 / 守 1200 · 效果怪兽 · 密码 18000338 · 这张卡和额外怪兽区的怪兽战斗的场合，伤害步骤内攻击力·守备力上升 800

①：这张卡和额外怪兽区域的怪兽进行战斗的场合，只在伤害步骤内这张卡的攻击力·守备力上升800。

If this card battles a monster in the Extra Monster Zone, it gains 800 ATK and DEF during the Damage Step only. -/
def reEX : Card :=
  { name := "复王龙EX", kind := .monster { level := 4, atk := 1900, dfn := 1200, race := .dinosaur, attr := .light, inBattle := [{ when := .battlesEmz, atkUp := 800, defUp := 800 }] } }

/-- 再生僵尸（Reborn Zombie）· 暗属性 · 不死族 · 4 星 · 攻 1000 / 守 1600 · 效果怪兽 · 密码 23421244 · 自己没有手卡、这张卡攻击表示时不会被战斗破坏

只要自己手卡是0张，场上攻击表示存在的这张卡不会被战斗破坏。

While you have no cards in your hand and this card is in Attack Position, it cannot be destroyed by battle. -/
def rebornZombie : Card :=
  { name := "再生僵尸", kind := .monster { level := 4, atk := 1000, dfn := 1600, race := .zombie, attr := .dark, battleProof := some { pos := some .attack, noHand := true } } }

/-- 真红眼暗龙（Red-Eyes Darkness Dragon）· 暗属性 · 龙族 · 9 星 · 攻 2400 / 守 2000 · 效果怪兽 · 密码 96561011 · 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（解放 1 只 `{ name := some "真红眼黑龙" }` 怪兽）、自己墓地每有 1 只 `{ races := [.dragon] }` 怪兽攻击力上升 300

这张卡不能通常召唤。把自己场上存在的1只「真红眼黑龙」解放的场合才能特殊召唤。这张卡的攻击力，自己墓地存在的龙族怪兽每有1只上升300。

Cannot be Normal Summoned/Set. Must be Special Summoned (from your hand) by Tributing 1 "Red-Eyes Black Dragon". Gains 300 ATK for each Dragon monster in your GY. -/
def redEyesDarknessDragon : Card :=
  { name := "真红眼暗龙", kind := .monster { level := 9, atk := 2400, dfn := 2000, race := .dragon, attr := .dark, nomi := true, noSpecial := true, proc := some { cost := .tribute { name := some "真红眼黑龙" } }, atkPer := some { f := { races := [.dragon] }, n := 300, myGrave := true } }, series := ["-Eyes Dragon", "Red-Eyes", "Darkness"] }

/-- 火箭弹跳手（Rocket Jumper）· 地属性 · 岩石族 · 3 星 · 攻 1000 / 守 800 · 效果怪兽 · 密码 53890795 · 对方场上只有守备表示的怪兽的场合，这张卡可以直接攻击

当对方场上只有守备表示的怪兽存在时，这张卡可以对对方进行直接攻击。

If the only cards on your opponent's side of the field are Defense Position monsters, this card can attack your opponent's Life Points directly. -/
def rocketJumper : Card :=
  { name := "火箭弹跳手", kind := .monster { level := 3, atk := 1000, dfn := 800, race := .rock, attr := .earth, directIf := some (.foeDefense true) } }

/-- 蔷薇之魔女（Rose Witch）· 地属性 · 植物族 · 4 星 · 攻 1600 / 守 1000 · 效果怪兽 · 密码 23087070 · 上级召唤 `{ races := [.plant] }` 怪兽的场合，这张卡可以作为 2 只的数量解放

植物族怪兽上级召唤的场合，这张卡可以作为2只的数量解放。

This card can be treated as 2 Tributes for the Tribute Summon of a Plant monster. -/
def roseWitch : Card :=
  { name := "蔷薇之魔女", kind := .monster { level := 4, atk := 1600, dfn := 1000, race := .plant, attr := .earth, doubleTribute := some { races := [.plant] } }, series := ["Rose"] }

/-- 剑角甲虫（Saber Beetle）· 地属性 · 昆虫族 · 6 星 · 攻 2400 / 守 600 · 效果怪兽 · 密码 49645921 · 贯穿

这张卡攻击守备表示的怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

During battle between this attacking card and a Defense Position monster whose DEF is lower than the ATK of this card, inflict the difference as Battle Damage to your opponent. -/
def saberBeetle : Card :=
  { name := "剑角甲虫", kind := .monster { level := 6, atk := 2400, dfn := 600, race := .insect, attr := .earth, piercing := true }, series := ["Saber"] }

/-- 冰结界的神精灵（Sacred Spirit of the Ice Barrier）· 水属性 · 不死族 · 4 星 · 攻 1600 / 守 1200 · 效果怪兽 · 密码 44877690 · 不能特殊召唤

这张卡不能特殊召唤。
①：这张卡召唤·反转的回合的结束阶段发动。这张卡回到手卡。自己场上有其他的「冰结界」怪兽存在的场合，作为代替把以下效果发动。
●这张卡召唤·反转的回合的结束阶段，以对方场上1只怪兽为对象发动。那只对方怪兽回到手卡。

Cannot be Special Summoned. Once per turn, during the End Phase, if this card was Normal Summoned or flipped face-up this turn: Return this card to the hand. If you control another "Ice Barrier" monster, this card's End Phase effect instead becomes "Target 1 monster your opponent controls; return it to the hand". -/
def sacredSpiritOfTheIceBarrier : Card :=
  { name := "冰结界的神精灵", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .zombie, attr := .water, noSpecial := true, spirit := true }, series := ["Ice Barrier", "Zombie counterpart"] }

/-- 限界龙 施瓦西龙（Schwarzschild Limit Dragon）· 暗属性 · 龙族 · 8 星 · 攻 2000 / 守 0 · 效果怪兽 · 密码 6930746 · 召唤规则的特殊召唤（对方场上有攻击力 2000 以上的怪兽）

①：对方场上有攻击力2000以上的怪兽存在的场合，这张卡可以从手卡特殊召唤。

If your opponent controls a monster with 2000 or more ATK, you can Special Summon this card (from your hand). -/
def schwarzschildLimitDragon : Card :=
  { name := "限界龙 施瓦西龙", kind := .monster { level := 8, atk := 2000, dfn := 0, race := .dragon, attr := .dark, proc := some { cond := .oppAtk 2000 } } }

/-- 冰结界的御庭番（Secret Guards of the Ice Barrier）· 水属性 · 水族 · 2 星 · 攻 100 / 守 1600 · 效果怪兽 · 密码 27527047 · 自己场上表侧表示的 `{ series := some "Ice Barrier", side := some .mine }` 怪兽不能成为对方的怪兽的效果的对象

①：只要这张卡在怪兽区域存在，对方不能把自己场上的「冰结界」怪兽作为怪兽的效果的对象。

Your opponent cannot target "Ice Barrier" monsters you control with monster effects. -/
def secretGuardsOfTheIceBarrier : Card :=
  { name := "冰结界的御庭番", kind := .monster { level := 2, atk := 100, dfn := 1600, race := .aqua, attr := .water, shields := [{ f := { series := some "Ice Barrier", side := some .mine }, ward := { target := true, foe := true, kinds := [.monster] } }] }, series := ["Ice Barrier"] }

/-- 异形的从者（Servant of Catabolism）· 光属性 · 水族 · 3 星 · 攻 700 / 守 500 · 效果怪兽 · 密码 2792265 · 直接攻击

这张卡可以直接攻击对方玩家。

This monster may attack your opponent's Life Points directly. -/
def servantOfCatabolism : Card :=
  { name := "异形的从者", kind := .monster { level := 3, atk := 700, dfn := 500, race := .aqua, attr := .light, directAttack := true } }

/-- 影之食尸鬼（Shadow Ghoul）· 暗属性 · 不死族 · 5 星 · 攻 1600 / 守 1300 · 效果怪兽 · 密码 30778711 · 自己墓地每有 1 只 `{}` 怪兽攻击力上升 100

自己的墓地每存在1只怪兽，这张卡的攻击力上升100。

Gains 100 ATK for each monster in your GY. -/
def shadowGhoul : Card :=
  { name := "影之食尸鬼", kind := .monster { level := 5, atk := 1600, dfn := 1300, race := .zombie, attr := .dark, atkPer := some { f := {}, n := 100, myGrave := true } } }

/-- 暗之住人 暗影杀手（Shadowslayer）· 暗属性 · 恶魔族 · 4 星 · 攻 1400 / 守 200 · 效果怪兽 · 密码 20939559 · 对方场上的怪兽都是守备表示的场合，这张卡可以直接攻击

对方的怪兽卡区域只有守备表示怪兽的场合，这张卡可以直接攻击对方玩家。

If all monsters your opponent controls are in Defense Position, this card can attack your opponent directly. -/
def shadowslayer : Card :=
  { name := "暗之住人 暗影杀手", kind := .monster { level := 4, atk := 1400, dfn := 200, race := .fiend, attr := .dark, directIf := some (.foeDefense false) } }

/-- 触腕鲨（Sharkraken）· 水属性 · 鱼族 · 6 星 · 攻 2400 / 守 2100 · 效果怪兽 · 密码 71923655 · 召唤规则的特殊召唤（解放 1 只 `{ attrs := [.water] }` 怪兽）

这张卡可以把自己场上1只水属性怪兽解放，从手卡特殊召唤。

You can Special Summon this card (from your hand) by Tributing 1 WATER monster. -/
def sharkraken : Card :=
  { name := "触腕鲨", kind := .monster { level := 6, atk := 2400, dfn := 2100, race := .fish, attr := .water, proc := some { cost := .tribute { attrs := [.water] } } }, series := ["Shark"] }

/-- 盾翼怪鸟（Shield Wing）· 风属性 · 鸟兽族 · 2 星 · 攻 0 / 守 900 · 效果怪兽 · 密码 28859794 · 每回合 2 次不会被战斗破坏

这张卡1回合最多2次不会被战斗破坏。

Twice per turn, this card cannot be destroyed by battle. -/
def shieldWing : Card :=
  { name := "盾翼怪鸟", kind := .monster { level := 2, atk := 0, dfn := 900, race := .wingedBeast, attr := .wind, battleProof := some { times := some 2 } } }

/-- 光道圣灵 夏尔（Shire, Lightsworn Spirit）· 光属性 · 天使族 · 3 星 · 攻 400 / 守 1400 · 效果怪兽 · 密码 2420921 · 这张卡攻击力上升 300 × 自己墓地的卡名不同的「Lightsworn」怪兽的数量 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

墓地中每有1种名字带有「光道」的怪兽卡，这张卡的攻击力就上升300。每次自己的结束阶段时，将自己卡组最上方的2张卡送去墓地。

This card gains 300 ATK for each "Lightsworn" monster with a different name in your Graveyard. During each of your End Phases: Send the top 2 cards of your Deck to the Graveyard. -/
def shireLightswornSpirit : Card :=
  { name := "光道圣灵 夏尔", kind := .monster { level := 3, atk := 400, dfn := 1400, race := .fairy, attr := .light, fluxes := [{ me := true, atkUp := 300, per := some { f := { series := some "Lightsworn" }, myGrave := true, distinct := true } }] }, series := ["Lightsworn"] }

/-- 小走鹃（Sonic Chick）· 地属性 · 鸟兽族 · 1 星 · 攻 300 / 守 300 · 效果怪兽 · 密码 36472900 · 和攻击力 1900 以上的怪兽战斗时不会被战斗破坏

①：这张卡不会被和攻击力1900以上的怪兽的战斗破坏。

Cannot be destroyed by battle with a monster that has 1900 or more ATK. -/
def sonicChick : Card :=
  { name := "小走鹃", kind := .monster { level := 1, atk := 300, dfn := 300, race := .wingedBeast, attr := .earth, battleProof := some { minAtk := some 1900 } } }

/-- 长枪龙（Spear Dragon）· 风属性 · 龙族 · 4 星 · 攻 1900 / 守 0 · 效果怪兽 · 密码 31553716 · 攻击的场合伤害步骤结束时变成守备表示、贯穿

①：这张卡向守备表示怪兽攻击的场合，给与攻击力超过那个守备力的数值的战斗伤害。
②：这张卡攻击的场合，伤害步骤结束时变成守备表示。

If this card attacks a Defense Position monster, inflict piercing battle damage. If this card attacks, it is changed to Defense Position at the end of the Damage Step. -/
def spearDragon : Card :=
  { name := "长枪龙", kind := .monster { level := 4, atk := 1900, dfn := 0, race := .dragon, attr := .wind, defAfterAttack := true, piercing := true } }

/-- 旗鱼战士（Spearfish Soldier）· 风属性 · 海龙族 · 4 星 · 攻 1700 / 守 1100 · 效果怪兽 · 密码 84569017 · 自己除外状态每有 1 只 `{ races := [.fish, .seaSerpent, .aqua] }` 怪兽攻击力上升 100

这张卡的攻击力上升从游戏中除外的自己的鱼族·海龙族·水族怪兽数量×100的数值。

This card gains 100 ATK for each of your banished Fish, Sea Serpent, and Aqua-Type monsters. -/
def spearfishSoldier : Card :=
  { name := "旗鱼战士", kind := .monster { level := 4, atk := 1700, dfn := 1100, race := .seaSerpent, attr := .wind, atkPer := some { f := { races := [.fish, .seaSerpent, .aqua] }, n := 100, myBanished := true } }, series := ["Void Sea"] }

/-- 魔法攻击士（Spell Striker）· 地属性 · 战士族 · 3 星 · 攻 600 / 守 200 · 效果怪兽 · 密码 93187568 · 召唤规则的特殊召唤（从自己墓地除外 `[{ sort := .spell none }]`）、直接攻击、这张卡进行的战斗中自己不受战斗伤害

①：这张卡可以把自己墓地1张魔法卡除外，从手卡特殊召唤。
②：这张卡可以直接攻击。
③：这张卡的战斗发生的对自己的战斗伤害变成0。

You can Special Summon this card (from your hand) by banishing 1 Spell Card from your Graveyard. This card can attack directly. You take no battle damage from attacks involving this card. -/
def spellStriker : Card :=
  { name := "魔法攻击士", kind := .monster { level := 3, atk := 600, dfn := 200, race := .warrior, attr := .earth, proc := some { cost := .banish [{ sort := .spell none }] }, directAttack := true, noBattleDamage := true } }

/-- 刺鱼人（Spined Gillman）· 水属性 · 海龙族 · 3 星 · 攻 1300 / 守 0 · 效果怪兽 · 密码 42463414 · 自己场上表侧表示的 `{ races := [.fish, .seaSerpent, .aqua], side := some .mine }` 怪兽攻击力上升 400

①：只要这张卡在怪兽区域存在，自己场上的鱼族·海龙族·水族怪兽的攻击力上升400。

All Fish, Sea Serpent, and Aqua-Type monsters you control gain 400 ATK. -/
def spinedGillman : Card :=
  { name := "刺鱼人", kind := .monster { level := 3, atk := 1300, dfn := 0, race := .seaSerpent, attr := .water, boosts := [{ f := { races := [.fish, .seaSerpent, .aqua], side := some .mine }, atkUp := 400 }] } }

/-- 炎之精灵 伊夫里特（Spirit of Flames）· 炎属性 · 炎族 · 4 星 · 攻 1700 / 守 1000 · 效果怪兽 · 密码 13522325 · 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.fire] }]`）、自己的战斗阶段，这张卡攻击力上升 300

这张卡不能通常召唤。从自己墓地把1只炎属性怪兽除外的场合可以特殊召唤。
①：这张卡的攻击力在自己战斗阶段内上升300。

Cannot be Normal Summoned/Set. Must first be Special Summoned (from your hand) by banishing 1 FIRE monster from your GY. Gains 300 ATK during your Battle Phase only. -/
def spiritOfFlames : Card :=
  { name := "炎之精灵 伊夫里特", kind := .monster { level := 4, atk := 1700, dfn := 1000, race := .pyro, attr := .fire, nomi := true, proc := some { cost := .banish [{ attrs := [.fire] }] }, fluxes := [{ me := true, atkUp := 300, whens := [.battle true] }] }, series := ["Attribute Spirit"] }

/-- 海星小子（Star Boy）· 水属性 · 水族 · 2 星 · 攻 550 / 守 500 · 效果怪兽 · 密码 8201910 · 场上表侧表示的 `{ attrs := [.water] }` 怪兽攻击力上升 500，场上表侧表示的 `{ attrs := [.fire] }` 怪兽攻击力下降 400

只要这张卡在场上表侧表示存在，全部水属性的怪兽攻击力上升500。炎属性的怪兽攻击力下降400。

As long as this card remains face-up on the field, increase the ATK of all WATER monsters by 500 points and decrease the ATK of all FIRE monsters by 400 points. -/
def starBoy : Card :=
  { name := "海星小子", kind := .monster { level := 2, atk := 550, dfn := 500, race := .aqua, attr := .water, boosts := [{ f := { attrs := [.water] }, atkUp := 500 }, { f := { attrs := [.fire] }, atkDown := 400 }] }, series := ["Attribute Booster"] }

/-- 蒸汽机人（Steamroid）· 地属性 · 机械族 · 4 星 · 攻 1800 / 守 1800 · 效果怪兽 · 密码 44729197 · 这张卡被对方怪兽攻击的场合，伤害步骤内攻击力下降 500；这张卡攻击对方怪兽的场合，伤害步骤内攻击力上升 500

①：这张卡向对方怪兽攻击的伤害步骤内，攻击力上升500。这张卡被对方怪兽攻击的伤害步骤内，攻击力下降500。

If this card attacks an opponent's monster, this card gains 500 ATK during the Damage Step only. If this card is attacked by an opponent's monster, this card loses 500 ATK during the Damage Step only. -/
def steamroid : Card :=
  { name := "蒸汽机人", kind := .monster { level := 4, atk := 1800, dfn := 1800, race := .machine, attr := .earth, inBattle := [{ when := .attacked, atkDown := 500 }, { when := .attacksMonster, atkUp := 500 }] }, series := ["roid"] }

/-- 侵入魔鬼万能态（Steelswarm Genome）· 暗属性 · 恶魔族 · 2 星 · 攻 1000 / 守 0 · 效果怪兽 · 密码 62729173 · 上级召唤 `{ series := some "Steelswarm" }` 怪兽的场合，这张卡可以作为 2 只的数量解放

名字带有「侵入魔鬼」的怪兽上级召唤的场合，这张卡可以作为2只的数量解放。

This card can be treated as 2 Tributes for the Tribute Summon of a "Steelswarm" monster. -/
def steelswarmGenome : Card :=
  { name := "侵入魔鬼万能态", kind := .monster { level := 2, atk := 1000, dfn := 0, race := .fiend, attr := .dark, doubleTribute := some { series := some "Steelswarm" } }, series := ["Steelswarm", "lswarm"] }

/-- 未知青蛙（Submarine Frog）· 水属性 · 水族 · 2 星 · 攻 1200 / 守 600 · 效果怪兽 · 密码 63948258 · 贯穿

这张卡向守备表示怪兽攻击时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

During battle between this attacking card and a Defense Position monster whose DEF is lower than the ATK of this card, inflict the difference as Battle Damage to your opponent. -/
def submarineFrog : Card :=
  { name := "未知青蛙", kind := .monster { level := 2, atk := 1200, dfn := 600, race := .aqua, attr := .water, piercing := true }, series := ["Frog"] }

/-- 雷帝神（Susa Soldier）· 地属性 · 雷族 · 4 星 · 攻 2000 / 守 1600 · 效果怪兽 · 密码 40473581 · 不能特殊召唤、给与对方的战斗伤害变成一半

这张卡不能特殊召唤。召唤·反转回合的结束阶段时回到主人的手卡。这张卡给与对方玩家的战斗伤害减半。

This card cannot be Special Summoned. This card returns to the owner's hand during the End Phase of the turn that this card is Normal Summoned or flipped face-up. The Battle Damage this card inflicts to your opponent's Life Points is halved. -/
def susaSoldier : Card :=
  { name := "雷帝神", kind := .monster { level := 4, atk := 2000, dfn := 1600, race := .thunder, attr := .earth, noSpecial := true, halfDeals := true, spirit := true } }

/-- 野蛮人2号（Swamp Battleguard）· 地属性 · 战士族 · 5 星 · 攻 1800 / 守 1500 · 效果怪兽 · 密码 40453765 · 自己场上的表侧表示的 `{ name := some "野蛮人1号" }` 怪兽每有 1 只攻击力上升 500

①：自己场上的「野蛮人1号」每有1只，这张卡的攻击力上升500。

Gains 500 ATK for each "Lava Battleguard" you control. -/
def swampBattleguard : Card :=
  { name := "野蛮人2号", kind := .monster { level := 5, atk := 1800, dfn := 1500, race := .warrior, attr := .earth, atkPer := some { f := { name := some "野蛮人1号" }, n := 500, myField := true } }, series := ["Battleguard"] }

/-- 疾风之暗黑骑士 盖亚（Swift Gaia the Fierce Knight）· 暗属性 · 战士族 · 7 星 · 攻 2300 / 守 2100 · 效果怪兽 · 密码 16589042 · 这张卡是自己唯一的手卡的场合，这张卡可以不用解放作召唤

①：手卡只有这1张卡的场合，这张卡可以不用解放作召唤。

If this is the only card in your hand, you can Normal Summon this card without Tributing. -/
def swiftGaiaTheFierceKnight : Card :=
  { name := "疾风之暗黑骑士 盖亚", kind := .monster { level := 7, atk := 2300, dfn := 2100, race := .warrior, attr := .dark, freeSummon := some .handOnly }, series := ["Gaia The Fierce Knight"] }

/-- 华丽的潜入工作员（Tactical Espionage Expert）· 地属性 · 战士族 · 3 星 · 攻 1300 / 守 1200 · 效果怪兽 · 密码 89698120 · 召唤成功时陷阱卡不能发动

这张卡召唤成功时，陷阱卡不能发动。

When this card is Normal Summoned successfully, no Trap Cards can be activated. -/
def tacticalEspionageExpert : Card :=
  { name := "华丽的潜入工作员", kind := .monster { level := 3, atk := 1300, dfn := 1200, race := .warrior, attr := .earth, sumNoTraps := true } }

/-- 樱姬 塔利亚（Talaya, Princess of Cherry Blossoms）· 水属性 · 植物族 · 8 星 · 攻 2800 / 守 1200 · 效果怪兽 · 密码 80190753 · 场上这张卡以外的表侧表示的 `{ races := [.plant] }` 怪兽不会被效果破坏、自己场上每有 1 只 `{ races := [.plant] }` 怪兽攻击力上升 100

①：这张卡的攻击力上升自己场上的植物族怪兽数量×100。
②：只要这张卡在怪兽区域存在，这张卡以外的场上的植物族怪兽不会被效果破坏。

Gains 100 ATK for each Plant monster you control. Other Plant monsters on the field cannot be destroyed by card effects. -/
def talayaPrincessOfCherryBlossoms : Card :=
  { name := "樱姬 塔利亚", kind := .monster { level := 8, atk := 2800, dfn := 1200, race := .plant, attr := .water, shields := [{ f := { races := [.plant] }, other := true, ward := { destroy := true } }], atkPer := some { f := { races := [.plant] }, n := 100, myField := true } }, series := ["Plant Princess"] }

/-- 过迟的兽人（Tardy Orc）· 暗属性 · 恶魔族 · 4 星 · 攻 2200 / 守 0 · 效果怪兽 · 密码 64892035 · 这张卡在通常召唤的回合不能攻击

这张卡在召唤的回合不能攻击。

This card cannot attack the turn it is Normal Summoned. -/
def tardyOrc : Card :=
  { name := "过迟的兽人", kind := .monster { level := 4, atk := 2200, dfn := 0, race := .fiend, attr := .dark, lateAttack := true } }

/-- 天下人 紫炎（Tenkabito Shien）· 炎属性 · 炎族 · 4 星 · 攻 1500 / 守 1000 · 效果怪兽 · 密码 41589166 · 这张卡不受陷阱卡的效果影响

这张卡不受陷阱卡的效果影响。

This card is unaffected by the effects of Trap Cards. -/
def tenkabitoShien : Card :=
  { name := "天下人 紫炎", kind := .monster { level := 4, atk := 1500, dfn := 1000, race := .pyro, attr := .fire, exempts := [{ me := true, immune := { kinds := [.trap] } }] }, series := ["Shien"] }

/-- 转身天使（Tenshin）· 光属性 · 天使族 · 2 星 · 攻 800 / 守 100 · 效果怪兽 · 密码 59563768 · 自己场上每有 1 只 `{ minLevel := 2, maxLevel := 2 }` 怪兽攻击力上升 400

这张卡的攻击力上升自己场上表侧表示存在的2星怪兽数量×400的数值。

This card gains 400 ATK for each face-up Level 2 monster you control. -/
def tenshin : Card :=
  { name := "转身天使", kind := .monster { level := 2, atk := 800, dfn := 100, race := .fairy, attr := .light, atkPer := some { f := { minLevel := 2, maxLevel := 2 }, n := 400, myField := true } } }

/-- 曾被称为神的龟（Testudo erat Numen）· 水属性 · 水族 · 1 星 · 攻 0 / 守 1800 · 效果怪兽 · 密码 74952447 · 双方不能把攻击力 1800 以上的怪兽特殊召唤

只要这张卡在场上表侧表示存在，双方不能把攻击力1800以上的怪兽特殊召唤。

Neither player can Special Summon monsters with 1800 or more ATK. -/
def testudoEratNumen : Card :=
  { name := "曾被称为神的龟", kind := .monster { level := 1, atk := 0, dfn := 1800, race := .aqua, attr := .water, spLock := some { noSpecial := true, spExcept := some { maxAtk := some 1799, orAny := true } } } }

/-- 累加器人（The Accumulator）· 光属性 · 雷族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 70410002 · 攻击力上升场上的连接怪兽的连接标记合计 × 300

①：这张卡的攻击力上升场上的连接怪兽的连接标记数量×300。

Gains ATK equal to the combined Link Ratings of all Link Monsters on the field x 300. -/
def theAccumulator : Card :=
  { name := "累加器人", kind := .monster { level := 1, atk := 0, dfn := 0, race := .thunder, attr := .light, atkPer := some { f := {}, n := 300, myField := true, oppField := true, sum := some .link } } }

/-- 计算器人（The Calculator）· 光属性 · 雷族 · 2 星 · 攻 ? / 守 0 · 效果怪兽 · 密码 51196174 · 攻击力是自己场上表侧表示的怪兽的等级合计 × 300

①：这张卡的攻击力变成自己场上的怪兽的等级合计×300。

The ATK of this card is the combined Levels of all face-up monsters you control x 300. -/
def theCalculator : Card :=
  { name := "计算器人", kind := .monster { level := 2, atk := 0, dfn := 0, race := .thunder, attr := .light, anyAtk := true, atkPer := some { f := {}, n := 300, myField := true, sum := some .level } } }

/-- 测量器人（The Calibrator）· 光属性 · 雷族 · 4 星 · 攻 1500 / 守 1500 · 效果怪兽 · 密码 54706054 · 攻击力上升对方场上的超量怪兽的阶级合计 × 300

这张卡的攻击力上升对方场上的超量怪兽的阶级合计×300的数值。

This card gains ATK equal to the combined Ranks of all face-up Xyz Monsters your opponent controls x 300. -/
def theCalibrator : Card :=
  { name := "测量器人", kind := .monster { level := 4, atk := 1500, dfn := 1500, race := .thunder, attr := .light, atkPer := some { f := {}, n := 300, oppField := true, sum := some .rank } } }

/-- 魔导电子巨人（The Fiend Megacyber）· 暗属性 · 战士族 · 6 星 · 攻 2200 / 守 1200 · 效果怪兽 · 密码 66362965 · 召唤规则的特殊召唤（对方场上的怪兽比自己多 2 只以上）

①：自己场上的怪兽数量比对方场上的怪兽少2只以上的场合，这张卡可以从手卡特殊召唤。

If your opponent controls at least 2 more monsters than you do, you can Special Summon this card (from your hand). -/
def theFiendMegacyber : Card :=
  { name := "魔导电子巨人", kind := .monster { level := 6, atk := 2200, dfn := 1200, race := .warrior, attr := .dark, proc := some { cond := .oppMore 2 } }, series := ["Prophecy", "Cyber"] }

/-- 白骨夫人（The Lady in Wight）· 暗属性 · 不死族 · 3 星 · 攻 0 / 守 2200 · 效果怪兽 · 密码 40991587 · 场上同名卡以外的表侧表示的 `{ races := [.zombie], minLevel := 1, maxLevel := 3 }` 怪兽不会被战斗破坏、场上同名卡以外的表侧表示的 `{ races := [.zombie], minLevel := 1, maxLevel := 3 }` 怪兽不受魔法·陷阱卡的效果影响、这张卡在墓地存在的场合，卡名当作「白骨」使用

这张卡的卡名只要在墓地存在当作「白骨」使用。此外，只要这张卡在场上表侧表示存在，「白骨夫人」以外的场上的3星以下的不死族怪兽不会被战斗破坏，也不受魔法·陷阱卡的效果影响。

Face-up Level 3 or lower Zombie monsters on the field, except "The Lady in Wight", cannot be destroyed by battle, also they are unaffected by Spell/Trap Cards and effects. This card's name becomes "Skull Servant" while in the GY. -/
def theLadyInWight : Card :=
  { name := "白骨夫人", kind := .monster { level := 3, atk := 0, dfn := 2200, race := .zombie, attr := .dark, shields := [{ f := { races := [.zombie], minLevel := 1, maxLevel := 3 }, others := true, ward := { battle := true } }], exempts := [{ f := { races := [.zombie], minLevel := 1, maxLevel := 3 }, others := true, immune := { kinds := [.spell, .trap] } }], graveName := some "白骨" }, series := ["Wight"] }

/-- 幻影骑士团 无声靴（The Phantom Knights of Silent Boots）· 暗属性 · 战士族 · 3 星 · 攻 200 / 守 1200 · 效果怪兽 · 密码 36426778 · 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "The Phantom Knights" }` 怪兽，1 回合 1 次）、墓地发动的效果

这个卡名的①的方法的特殊召唤1回合只能有1次，②的效果1回合只能使用1次。
①：自己场上有「幻影骑士团」怪兽存在的场合，这张卡可以从手卡特殊召唤。
②：把墓地的这张卡除外才能发动。从卡组把1张「幻影」魔法·陷阱卡加入手卡。

If you control a "The Phantom Knights" monster, you can Special Summon this card (from your hand). You can only Special Summon "The Phantom Knights of Silent Boots" once per turn this way. You can banish this card from your GY; add 1 "Phantom Knights" Spell/Trap from your Deck to your hand. You can only use this effect of "The Phantom Knights of Silent Boots" once per turn. -/
def thePhantomKnightsOfSilentBoots : Card :=
  { name := "幻影骑士团 无声靴", kind := .monster { level := 3, atk := 200, dfn := 1200, race := .warrior, attr := .dark, proc := some { cond := .control { series := some "The Phantom Knights" } 1 false, once := true }, graveFx := some { effect := .search { series := some "Phantom Knights", sort := .spellTrap } false false, once := true } }, series := ["Phantom Knights", "The Phantom Knights"] }

/-- 岩之精灵 泰坦（The Rock Spirit）· 地属性 · 岩石族 · 4 星 · 攻 1700 / 守 1000 · 效果怪兽 · 密码 76305638 · 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.earth] }]`）、对方的战斗阶段，这张卡攻击力上升 300

这张卡不能通常召唤。自己墓地1只地属性怪兽从游戏中除外特殊召唤上场。这只怪兽在对方的战斗阶段攻击力上升300。

Cannot be Normal Summoned/Set. Must first be Special Summoned (from your hand) by banishing 1 EARTH monster from your GY. Gains 300 ATK during your opponent's Battle Phase only. -/
def theRockSpirit : Card :=
  { name := "岩之精灵 泰坦", kind := .monster { level := 4, atk := 1700, dfn := 1000, race := .rock, attr := .earth, nomi := true, proc := some { cost := .banish [{ attrs := [.earth] }] }, fluxes := [{ me := true, atkUp := 300, whens := [.battle false] }] }, series := ["Attribute Spirit"] }

/-- 诡术师（The Tricky）· 风属性 · 魔法师族 · 5 星 · 攻 2000 / 守 1200 · 效果怪兽 · 密码 14778250 · 召唤规则的特殊召唤（丢弃 1 张手卡）

①：这张卡可以丢弃1张手卡，从手卡特殊召唤。

You can Special Summon this card (from your hand) by discarding 1 card. -/
def theTricky : Card :=
  { name := "诡术师", kind := .monster { level := 5, atk := 2000, dfn := 1200, race := .spellcaster, attr := .wind, proc := some { cost := .discard } } }

/-- 特洛伊木马（The Trojan Horse）· 地属性 · 兽族 · 4 星 · 攻 1600 / 守 1200 · 效果怪兽 · 密码 38479725 · 上级召唤 `{ attrs := [.earth] }` 怪兽的场合，这张卡可以作为 2 只的数量解放

作为地属性怪兽祭品召唤的场合，这只怪兽1只可以作为2只份的祭品使用。

This card can be treated as 2 Tributes for the Tribute Summon of an EARTH monster. -/
def theTrojanHorse : Card :=
  { name := "特洛伊木马", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .beast, attr := .earth, doubleTribute := some { attrs := [.earth] } } }

/-- 太古的白石（The White Stone of Ancients）· 光属性 · 龙族 · 1 星 · 攻 600 / 守 500 · 调整 · 效果怪兽 · 密码 71039903 · 墓地发动的效果 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这个卡名的②的效果1回合只能使用1次。
①：这张卡被送去墓地的回合的结束阶段才能发动。从卡组把1只「青眼」怪兽特殊召唤。
②：把墓地的这张卡除外，以自己墓地1只「青眼」怪兽为对象才能发动。那只怪兽加入手卡。

Once per turn, during the End Phase, if this card is in the GY because it was sent there this turn: You can Special Summon 1 "Blue-Eyes" monster from your Deck. You can banish this card from your GY, then target 1 "Blue-Eyes" monster in your GY; add it to your hand. You can only use this effect of "The White Stone of Ancients" once per turn. -/
def theWhiteStoneOfAncients : Card :=
  { name := "太古的白石", kind := .monster { level := 1, atk := 600, dfn := 500, race := .dragon, attr := .light, graveFx := some { effect := .recover { series := some "Blue-Eyes" }, once := true }, tuner := true } }

/-- 底比斯的梦魇（Theban Nightmare）· 光属性 · 恶魔族 · 4 星 · 攻 1500 / 守 500 · 效果怪兽 · 密码 51838385 · 自己的手卡和魔法与陷阱区都没有卡的场合，这张卡攻击力上升 1500

①：自己手卡和自己的魔法与陷阱区域没有卡存在的场合，这张卡的攻击力上升1500。

Gains 1500 ATK while you have no cards in your hand nor in your Spell & Trap Zones. -/
def thebanNightmare : Card :=
  { name := "底比斯的梦魇", kind := .monster { level := 4, atk := 1500, dfn := 500, race := .fiend, attr := .light, fluxes := [{ me := true, atkUp := 1500, whens := [.count { f := { sort := .any }, myHand := true, mySpellTraps := true, faceDown := true } 0 (some 0)] }] } }

/-- 千眼卵鱼（Thousand-Eyes Jellyfish）· 水属性 · 鱼族 · 5 星 · 攻 300 / 守 2100 · 效果怪兽 · 密码 81434470 · 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（解放 1 只 `{ name := some "海洋怪鱼卫士" }` 怪兽） · 双方的手卡在模型里本来就都看得见，公开手卡的效果没有写进来

这张卡不能通常召唤，把自己场上存在的1只「海洋怪鱼卫士」解放的场合才能特殊召唤。只要这张卡在自己场上表侧表示存在，对方必须把手卡持续公开。

This card cannot be Normal Summoned or Set. This card cannot be Special Summoned except by Tributing 1 "Ocean's Keeper". Your opponent must play with their hand revealed. -/
def thousandEyesJellyfish : Card :=
  { name := "千眼卵鱼", kind := .monster { level := 5, atk := 300, dfn := 2100, race := .fish, attr := .water, nomi := true, noSpecial := true, proc := some { cost := .tribute { name := some "海洋怪鱼卫士" } } } }

/-- 领跑者（Top Runner）· 风属性 · 机械族 · 4 星 · 攻 1100 / 守 800 · 调整 · 效果怪兽 · 密码 53623827 · 自己场上的 `{ side := some .mine, type := some .synchro }` 怪兽攻击力上升 600

只要这张卡在场上表侧表示存在，自己场上表侧表示存在的全部同调怪兽的攻击力上升600。

All face-up Synchro Monsters you control gain 600 ATK. -/
def topRunner : Card :=
  { name := "领跑者", kind := .monster { level := 4, atk := 1100, dfn := 800, race := .machine, attr := .wind, fluxes := [{ f := { side := some .mine, type := some .synchro }, atkUp := 600 }], tuner := true } }

/-- 鱼雷鱼（Torpedo Fish）· 水属性 · 鱼族 · 3 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 90337190 · 只要「海」在场上表侧表示存在，这张卡不受魔法卡的效果影响

当场上存在「海」时，这张卡不受魔法效果的影响。

While "Umi" is face-up on the field, this card is unaffected by any Spell Cards. -/
def torpedoFish : Card :=
  { name := "鱼雷鱼", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .fish, attr := .water, exempts := [{ me := true, immune := { kinds := [.spell] }, whens := [.count { f := { name := some "海", sort := .spell none }, mySpellTraps := true, oppSpellTraps := true } 1] }] } }

/-- 陷阱吞噬者（Trap Eater）· 暗属性 · 恶魔族 · 4 星 · 攻 1900 / 守 1600 · 调整 · 效果怪兽 · 密码 13821299 · 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（把对方场上 1 张表侧表示的 `{ sort := .trap none }` 送去墓地）

这张卡不能通常召唤。把对方场上表侧表示存在的1张陷阱卡送去墓地的场合才能特殊召唤。

Cannot be Normal Summoned/Set. Must be Special Summoned (from your hand) by sending 1 face-up Trap your opponent controls to the GY. -/
def trapEater : Card :=
  { name := "陷阱吞噬者", kind := .monster { level := 4, atk := 1900, dfn := 1600, race := .fiend, attr := .dark, nomi := true, noSpecial := true, proc := some { cost := .send { sort := .trap none } }, tuner := true } }

/-- 对流气圈鸟（Troposphere）· 风属性 · 鸟兽族 · 6 星 · 攻 2400 / 守 2000 · 效果怪兽 · 密码 72144675 · 这张卡上级召唤的场合，解放的怪兽必须是鸟兽族怪兽、这张卡不受陷阱卡的效果影响

这张卡上级召唤的场合，解放的怪兽必须是鸟兽族怪兽。这张卡只要在场上表侧表示存在不受陷阱卡的效果影响。

If you Tribute Summon this card, the Tribute must be Winged Beast-Type. This card is unaffected by the effects of Trap Cards. -/
def troposphere : Card :=
  { name := "对流气圈鸟", kind := .monster { level := 6, atk := 2400, dfn := 2000, race := .wingedBeast, attr := .wind, tributeRaces := [.wingedBeast], exempts := [{ me := true, immune := { kinds := [.trap] } }] }, series := ["Sphere"] }

/-- 双头猛兽（Twinheaded Beast）· 炎属性 · 兽族 · 6 星 · 攻 1700 / 守 1900 · 效果怪兽 · 密码 82035781 · 两次攻击

①：这张卡在同1次的战斗阶段中可以作2次攻击。

This card can attack twice during the same Battle Phase. -/
def twinheadedBeast : Card :=
  { name := "双头猛兽", kind := .monster { level := 6, atk := 1700, dfn := 1900, race := .beast, attr := .fire, doubleAttack := true } }

/-- 无限恐龙（Tyranno Infinity）· 地属性 · 恐龙族 · 4 星 · 攻 ? / 守 0 · 效果怪兽 · 密码 83235263 · 原本的攻击力是自己除外状态的恐龙族怪兽的数量 × 1000

①：这张卡的原本攻击力变成除外的自己的恐龙族怪兽数量×1000。

The original ATK of this card becomes the number of your banished Dinosaur monsters x 1000. -/
def tyrannoInfinity : Card :=
  { name := "无限恐龙", kind := .monster { level := 4, atk := 0, dfn := 0, race := .dinosaur, attr := .earth, anyAtk := true, atkPer := some { f := { races := [.dinosaur] }, n := 1000, myBanished := true, base := true } } }

/-- 究极昆虫 LV1（Ultimate Insect LV1）· 风属性 · 昆虫族 · 1 星 · 攻 0 / 守 0 · 效果怪兽 · 密码 49441499 · 这张卡不受魔法卡的效果影响 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己场上表侧表示存在的这张卡不会受到魔法的效果影响。自己回合的准备阶段时，可以把表侧表示的这张卡送到墓地，从手卡·卡组特殊召唤1只「究极昆虫 LV3」。（召唤·特殊召唤·反转的回合不能使用此效果）

While this card is on the field, it is unaffected by the effects of Spell Cards. During your Standby Phase, by sending this face-up card to the Graveyard, Special Summon 1 "Ultimate Insect LV3" from your hand or Deck. (You cannot activate this effect the turn this card is Normal Summoned, Special Summoned, or flipped face-up.) -/
def ultimateInsectLV1 : Card :=
  { name := "究极昆虫 LV1", kind := .monster { level := 1, atk := 0, dfn := 0, race := .insect, attr := .wind, exempts := [{ me := true, immune := { kinds := [.spell] } }] }, series := ["LV", "Ultimate Insect"] }

/-- 髭须鮟鱇（Unshaven Angler）· 水属性 · 鱼族 · 4 星 · 攻 1500 / 守 1600 · 效果怪兽 · 密码 92084010 · 上级召唤 `{ attrs := [.water] }` 怪兽的场合，这张卡可以作为 2 只的数量解放

作为水属性怪兽祭品召唤的场合，这只怪兽1只可以作为2只份的祭品使用。

This card can be treated as 2 Tributes for the Tribute Summon of a WATER monster. -/
def unshavenAngler : Card :=
  { name := "髭须鮟鱇", kind := .monster { level := 4, atk := 1500, dfn := 1600, race := .fish, attr := .water, doubleTribute := some { attrs := [.water] } } }

/-- 虚无魔人（Vanity's Fiend）· 暗属性 · 恶魔族 · 6 星 · 攻 2400 / 守 1200 · 效果怪兽 · 密码 47084486 · 不能特殊召唤、双方不能特殊召唤怪兽

这张卡不能特殊召唤。
①：只要这张卡在怪兽区域存在，双方不能把怪兽特殊召唤。

Cannot be Special Summoned. Neither player can Special Summon monsters. -/
def vanitysFiend : Card :=
  { name := "虚无魔人", kind := .monster { level := 6, atk := 2400, dfn := 1200, race := .fiend, attr := .dark, noSpecial := true, spLock := some { noSpecial := true } }, series := ["Vanity's"] }

/-- 虚无之统括者（Vanity's Ruler）· 光属性 · 天使族 · 8 星 · 攻 2500 / 守 1600 · 效果怪兽 · 密码 72634965 · 不能特殊召唤、对方不能特殊召唤怪兽

这张卡不能特殊召唤。
①：只要这张卡在怪兽区域存在，对方不能把怪兽特殊召唤。

Cannot be Special Summoned. Your opponent cannot Special Summon monsters. -/
def vanitysRuler : Card :=
  { name := "虚无之统括者", kind := .monster { level := 8, atk := 2500, dfn := 1600, race := .fairy, attr := .light, noSpecial := true, spLock := some { noSpecial := true }, spLockFoe := true }, series := ["Vanity's"] }

/-- 恶龙（Vice Dragon）· 暗属性 · 龙族 · 5 星 · 攻 2000 / 守 2400 · 效果怪兽 · 密码 54343893 · 召唤规则的特殊召唤（只有对方场上有怪兽）、用这个方法出场的话，原本的攻击力·守备力变成 1000/1200

①：只有对方场上才有怪兽存在的场合，这张卡可以从手卡特殊召唤。这个方法特殊召唤的这张卡的原本的攻击力·守备力变成一半。

If only your opponent controls a monster, you can Special Summon this card (from your hand), but its original ATK/DEF become halved. -/
def viceDragon : Card :=
  { name := "恶龙", kind := .monster { level := 5, atk := 2000, dfn := 2400, race := .dragon, attr := .dark, proc := some { cond := .noMonsters true }, madeStat := some (1000, 1200) } }

/-- 大日充能者（Vylon Charger）· 光属性 · 天使族 · 4 星 · 攻 1000 / 守 1000 · 效果怪兽 · 密码 13220032 · 自己场上表侧表示的 `{ attrs := [.light], side := some .mine }` 怪兽攻击力上升 300 × 这张卡装备着的装备卡的数量

自己场上表侧表示存在的光属性怪兽的攻击力上升这张卡装备的装备卡数量×300的数值。

All face-up LIGHT monsters you control gain 300 ATK for each Equip Card equipped to this card. -/
def vylonCharger : Card :=
  { name := "大日充能者", kind := .monster { level := 4, atk := 1000, dfn := 1000, race := .fairy, attr := .light, fluxes := [{ f := { attrs := [.light], side := some .mine }, atkUp := 300, equips := true }] }, series := ["Vylon"] }

/-- 暴风小僧（Whirlwind Prodigy）· 风属性 · 天使族 · 4 星 · 攻 1500 / 守 1600 · 效果怪兽 · 密码 15090429 · 上级召唤 `{ attrs := [.wind] }` 怪兽的场合，这张卡可以作为 2 只的数量解放

祭品召唤风属性怪兽的场合，这只怪兽1只作为2只份的祭品使用。

This card can be treated as 2 Tributes for the Tribute Summon of a WIND monster. -/
def whirlwindProdigy : Card :=
  { name := "暴风小僧", kind := .monster { level := 4, atk := 1500, dfn := 1600, race := .fairy, attr := .wind, doubleTribute := some { attrs := [.wind] } } }

/-- 风构体（Wind Effigy）· 风属性 · 鸟兽族 · 4 星 · 攻 1800 / 守 200 · 效果怪兽 · 密码 99865167 · 上级召唤 `{ attrs := [.wind], normal := true }` 怪兽的场合，这张卡可以作为 2 只的数量解放

风属性的通常怪兽祭品召唤的场合，这1只怪兽可以作为2只的数量的祭品。

This card can be treated as 2 Tributes for the Tribute Summon of a WIND Normal Monster. -/
def windEffigy : Card :=
  { name := "风构体", kind := .monster { level := 4, atk := 1800, dfn := 200, race := .wingedBeast, attr := .wind, doubleTribute := some { attrs := [.wind], normal := true } }, series := ["Effigy"] }

/-- 见习魔女（Witch's Apprentice）· 暗属性 · 魔法师族 · 2 星 · 攻 550 / 守 500 · 效果怪兽 · 密码 80741828 · 场上表侧表示的 `{ attrs := [.dark] }` 怪兽攻击力上升 500，场上表侧表示的 `{ attrs := [.light] }` 怪兽攻击力下降 400

①：场上的暗属性怪兽的攻击力上升500，光属性怪兽的攻击力下降400。

As long as this card remains face-up on the field, increase the ATK of all DARK monsters by 500 points and decrease the ATK of all LIGHT monsters by 400 points. -/
def witchsApprentice : Card :=
  { name := "见习魔女", kind := .monster { level := 2, atk := 550, dfn := 500, race := .spellcaster, attr := .dark, boosts := [{ f := { attrs := [.dark] }, atkUp := 500 }, { f := { attrs := [.light] }, atkDown := 400 }] }, series := ["Attribute Booster", "Recolored counterpart"] }

/-- 森之住人 乌丹（Wodan the Resident of the Forest）· 地属性 · 战士族 · 3 星 · 攻 900 / 守 1200 · 效果怪兽 · 密码 42883273 · 攻击力上升 100 × 场上表侧表示的植物族怪兽的数量

场上每存在1只表侧表示的植物族怪兽，这张卡的攻击力上升100。

Increase this card's ATK by 100 points for every Plant-Type monster that is face-up on the field. -/
def wodanTheResidentOfTheForest : Card :=
  { name := "森之住人 乌丹", kind := .monster { level := 3, atk := 900, dfn := 1200, race := .warrior, attr := .earth, fluxes := [{ me := true, atkUp := 100, per := some { f := { races := [.plant] }, myField := true, oppField := true } }] } }

/-- 深绿之魔弓使（Arcane Archer of the Forest）· 地属性 · 战士族 · 3 星 · 攻 900 / 守 1400 · 效果怪兽 · 密码 55001420 · 自己场上有这张卡以外的表侧表示的 `{ races := [.plant] }` 怪兽存在的场合，对方不能选择这张卡作为攻击对象 · 起动效果

若自己场上有植物族怪兽存在，则这张卡不能被攻击。每祭掉自己场上1只植物族怪兽，就能破坏场上1张魔法·陷阱卡。

While there is a Plant-Type monster on your side of the field, this card cannot be attacked. By Tributing 1 Plant-Type monster on your side of the field, destroy 1 Spell or Trap Card on the field. -/
def arcaneArcherOfTheForest : Card :=
  { name := "深绿之魔弓使", kind := .monster { level := 3, atk := 900, dfn := 1400, race := .warrior, attr := .earth, screen := some (.self { races := [.plant] }), ignition := some { effect := .trig .destroySpellTrap, cost := .tribute 1 { races := [.plant], faceDown := true } } } }

/-- 武装龙 LV10（Armed Dragon LV10）· 风属性 · 龙族 · 10 星 · 攻 3000 / 守 2000 · 效果怪兽 · 密码 59464593 · 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（解放 1 只 `{ name := some "武装龙 LV7" }` 怪兽） · 起动效果

这张卡不能通常召唤。把自己场上1只「武装龙 LV7」解放的场合才能特殊召唤。
①：把1张手卡送去墓地才能发动。对方场上的表侧表示怪兽全部破坏。

Cannot be Normal Summoned/Set. Must be Special Summoned (from your hand) by Tributing 1 "Armed Dragon LV7". You can send 1 card from your hand to the GY; destroy all face-up monsters your opponent controls. -/
def armedDragonLV10 : Card :=
  { name := "武装龙 LV10", kind := .monster { level := 10, atk := 3000, dfn := 2000, race := .dragon, attr := .wind, nomi := true, noSpecial := true, proc := some { cost := .tribute { name := some "武装龙 LV7" } }, ignition := some { effect := .trig (.destroyMonsters false true {}), cost := .discard 1 { sort := .any }, send := true } }, series := ["Armed Dragon", "LV"] }

/-- 狱落鸟（Bird of Paradise Lost）· 暗属性 · 幻龙族 · 8 星 · 攻 2700 / 守 1500 · 调整 · 效果怪兽 · 密码 84845628 · 自己墓地的调整每有 1 张攻击力和守备力上升 100 · 起动效果

①：这张卡的攻击力·守备力上升自己墓地的调整数量×100。
②：1回合1次，把手卡1只调整送去墓地，以对方场上1只怪兽为对象才能发动。那只怪兽的控制权直到结束阶段得到。

This card gains 100 ATK and DEF for each Tuner monster in your Graveyard. Once per turn: You can send 1 Tuner monster from your hand to the Graveyard, then target 1 monster your opponent controls; take control of it until the End Phase. -/
def birdOfParadiseLost : Card :=
  { name := "狱落鸟", kind := .monster { level := 8, atk := 2700, dfn := 1500, race := .wyrm, attr := .dark, atkPer := some { f := { only := some .tuner }, n := 100, myGrave := true, dfn := true }, tuner := true, ignition := some { effect := .trig (.control { faceDown := true } { loose := true }), cost := .discard 1 { only := some .tuner }, once := true, send := true } } }

/-- 混沌巫师（Chaos Sorcerer）· 暗属性 · 魔法师族 · 6 星 · 攻 2300 / 守 2000 · 效果怪兽 · 密码 9596126 · 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.light] }, { attrs := [.dark] }]`） · 起动效果

这张卡不能通常召唤。从自己墓地把光·暗属性怪兽各1只除外的场合可以特殊召唤。
①：1回合1次，以场上1只表侧表示怪兽为对象才能发动（这个效果发动的回合，这张卡不能攻击）。那只表侧表示怪兽除外。

Cannot be Normal Summoned/Set. Must first be Special Summoned (from your hand) by banishing 1 LIGHT and 1 DARK monster from your GY. Once per turn: You can target 1 face-up monster on the field; banish that target. This card cannot attack the turn you activate this effect. -/
def chaosSorcerer : Card :=
  { name := "混沌巫师", kind := .monster { level := 6, atk := 2300, dfn := 2000, race := .spellcaster, attr := .dark, nomi := true, proc := some { cost := .banish [{ attrs := [.light] }, { attrs := [.dark] }] }, ignition := some { effect := .trig (.destroyCard { spellTraps := false, faceDown := false } true), once := true, noAttack := true } }, series := ["Chaos"] }

/-- 母脑鱼（Cranium Fish）· 水属性 · 鱼族 · 6 星 · 攻 2400 / 守 1000 · 效果怪兽 · 密码 18828179 · 召唤规则的特殊召唤（解放 1 只 `{ name := some "海洋怪鱼卫士" }` 怪兽） · 起动效果

这张卡可以把自己场上存在的1只「海洋怪鱼卫士」解放，从手卡特殊召唤。可以从手卡把1只水属性怪兽丢弃去墓地，场上盖放的1张卡破坏。

You can Special Summon this card by Tributing 1 "Ocean's Keeper". You can discard 1 WATER monster to the Graveyard to destroy 1 face-down card. -/
def craniumFish : Card :=
  { name := "母脑鱼", kind := .monster { level := 6, atk := 2400, dfn := 1000, race := .fish, attr := .water, proc := some { cost := .tribute { name := some "海洋怪鱼卫士" } }, ignition := some { effect := .trig (.destroyCard { faceUp := false }), cost := .discard 1 { attrs := [.water] } } } }

/-- 堕天使 迪赛尔（Darklord Desire）· 暗属性 · 天使族 · 10 星 · 攻 3000 / 守 2800 · 效果怪兽 · 密码 55690251 · 不能特殊召唤、这张卡可以把 1 只 `{ races := [.fairy] }` 怪兽解放作上级召唤（盖放也可以） · 起动效果

这张卡不能特殊召唤。这张卡可以把1只天使族怪兽解放作上级召唤。1回合1次，自己的主要阶段时可以把这张卡的攻击力下降1000，对方场上存在的1只怪兽送去墓地。

Cannot be Special Summoned. You can Tribute Summon this card by Tributing 1 Fairy-Type monster. Once per turn: You can target 1 monster your opponent controls; this card loses exactly 1000 ATK, and if it does, send that target to the Graveyard. -/
def darklordDesire : Card :=
  { name := "堕天使 迪赛尔", kind := .monster { level := 10, atk := 3000, dfn := 2800, race := .fairy, attr := .dark, noSpecial := true, oneTribute := some { f := { races := [.fairy] }, set := true }, ignition := some { effect := .trig (.sendMonster { f := { side := some .opp, faceDown := true }, toll := some { up := false, n := 1000 } }), once := true } }, series := ["Darklord"] }

/-- 堕天使 杰拉特（Darklord Zerato）· 暗属性 · 天使族 · 8 星 · 攻 2800 / 守 2300 · 效果怪兽 · 密码 40921744 · 自己墓地有 4 种以上卡名不同的 `{ attrs := [.dark] }` 怪兽的场合，这张卡可以把 1 只 `{ attrs := [.dark] }` 怪兽解放作上级召唤 · 起动效果 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己墓地有暗属性怪兽4种类以上存在的场合，这张卡可以把1只暗属性怪兽解放作上级召唤。
①：从手卡把1只暗属性怪兽送去墓地才能发动。对方场上的怪兽全部破坏。
②：这张卡的①的效果发动的回合的结束阶段发动。这张卡破坏。

If you have 4 or more DARK monsters with different names in your Graveyard, you can Tribute Summon this card by Tributing 1 DARK monster. You can send 1 DARK monster from your hand to the Graveyard; destroy all monsters your opponent controls. Once per turn, during the End Phase, if this effect was activated this turn: Destroy this card. -/
def darklordZerato : Card :=
  { name := "堕天使 杰拉特", kind := .monster { level := 8, atk := 2800, dfn := 2300, race := .fairy, attr := .dark, oneTribute := some { f := { attrs := [.dark] }, cond := .grave { attrs := [.dark] } 4 }, ignition := some { effect := .trig (.destroyMonsters false true { faceDown := true }), cost := .discard 1 { attrs := [.dark] }, send := true } }, series := ["Dark counterpart", "Darklord", "Zera"] }

/-- 荒漠龙卷怪（Desert Twister）· 风属性 · 恶魔族 · 6 星 · 攻 2300 / 守 2000 · 效果怪兽 · 密码 81977953 · 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.wind] }, { attrs := [.wind] }, { attrs := [.earth] }]`） · 起动效果

这张卡不能通常召唤。把自己墓地2只风属性怪兽和1只地属性怪兽从游戏中除外才能特殊召唤。可以丢弃1张手卡把场上1张魔法·陷阱卡破坏。这个效果1回合只能使用1次。

Cannot be Normal Summoned/Set. Must be Special Summoned (from your hand) by banishing 2 WIND and 1 EARTH monsters from your GY. Once per turn: You can discard 1 card, then target 1 Spell/Trap on the field; destroy it. -/
def desertTwister : Card :=
  { name := "荒漠龙卷怪", kind := .monster { level := 6, atk := 2300, dfn := 2000, race := .fiend, attr := .wind, nomi := true, noSpecial := true, proc := some { cost := .banish [{ attrs := [.wind] }, { attrs := [.wind] }, { attrs := [.earth] }] }, ignition := some { effect := .trig (.destroySpellTrap), cost := .discard 1 { sort := .any }, once := true } }, series := ["Cyclone"] }

/-- 紫炎的老中 缘（Enishi, Shien's Chancellor）· 光属性 · 战士族 · 6 星 · 攻 2200 / 守 1200 · 效果怪兽 · 密码 38280762 · 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ series := some "Six Samurai" }, { series := some "Six Samurai" }]`） · 起动效果

这张卡不能通常召唤。把自己墓地2只名字带有「六武众」的怪兽从游戏中除外的场合才能特殊召唤。1回合1次，可以选择场上表侧表示存在的1只怪兽破坏。这个效果发动的回合，这张卡不能攻击宣言。

Cannot be Normal Summoned/Set. Must be Special Summoned (from your hand) by banishing 2 "Six Samurai" monsters from your GY. Once per turn: You can target 1 face-up monster; destroy that target. This card cannot attack the turn this effect is activated. -/
def enishiShiensChancellor : Card :=
  { name := "紫炎的老中 缘", kind := .monster { level := 6, atk := 2200, dfn := 1200, race := .warrior, attr := .light, nomi := true, noSpecial := true, proc := some { cost := .banish [{ series := some "Six Samurai" }, { series := some "Six Samurai" }] }, ignition := some { effect := .trig (.destroyCard { spellTraps := false, faceDown := false }), once := true, noAttack := true } }, series := ["Shien"] }

/-- 冰炎之双龙（Frost and Flame Dragon）· 水属性 · 龙族 · 6 星 · 攻 2300 / 守 2000 · 效果怪兽 · 密码 55589254 · 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.fire] }, { attrs := [.water] }, { attrs := [.water] }]`） · 起动效果

这张卡不能通常召唤。把自己墓地2只水属性怪兽和1只炎属性怪兽从游戏中除外的场合才能特殊召唤。1回合1次，丢弃1张手卡才能发动。选择场上1只怪兽破坏。

Cannot be Normal Summoned/Set. Must be Special Summoned (from your hand) by banishing 1 FIRE and 2 WATER monsters from your GY. Once per turn: You can discard 1 card, then target 1 monster on the field; destroy that target. -/
def frostAndFlameDragon : Card :=
  { name := "冰炎之双龙", kind := .monster { level := 6, atk := 2300, dfn := 2000, race := .dragon, attr := .water, nomi := true, noSpecial := true, proc := some { cost := .banish [{ attrs := [.fire] }, { attrs := [.water] }, { attrs := [.water] }] }, ignition := some { effect := .trig (.destroyMonster { faceDown := true }), cost := .discard 1 { sort := .any }, once := true } } }

/-- 上弦式神（Gearspring Spirit）· 暗属性 · 机械族 · 8 星 · 攻 100 / 守 100 · 效果怪兽 · 密码 45458027 · 不能通常召唤、召唤规则的特殊召唤（自己墓地有怪兽、都满足 `{ races := [.machine] }`） · 起动效果

这张卡不能通常召唤。自己墓地的怪兽只有机械族怪兽的场合可以特殊召唤。
①：1回合1次，以对方场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力直到回合结束时变成0。

Cannot be Normal Summoned/Set. Must first be Special Summoned (from your hand) by having only Machine-Type monsters in your Graveyard (min. 1). Once per turn: You can target 1 face-up monster your opponent controls; its ATK becomes 0 until the End Phase. -/
def gearspringSpirit : Card :=
  { name := "上弦式神", kind := .monster { level := 8, atk := 100, dfn := 100, race := .machine, attr := .dark, nomi := true, proc := some { cond := .graveOnly { races := [.machine] } }, ignition := some { effect := .trig (.setStat { nonzero := true, who := (.one { side := some .opp }), val := (.const 0) }), once := true } }, series := ["Gearspring"] }

/-- 阳炎兽 骏鹰（Hazy Flame Hyppogrif）· 炎属性 · 炎族 · 6 星 · 攻 2100 / 守 200 · 效果怪兽 · 密码 31303283 · 这张卡不能成为对方的效果的对象 · 起动效果

只要这张卡在场上表侧表示存在，对方不能把这张卡作为卡的效果的对象。此外，1回合1次，把自己场上1只炎属性怪兽解放才能发动。这张卡的攻击力上升300。

Your opponent cannot target this card with card effects. Once per turn: You can Tribute 1 other FIRE monster; this card gains 300 ATK. -/
def hazyFlameHyppogrif : Card :=
  { name := "阳炎兽 骏鹰", kind := .monster { level := 6, atk := 2100, dfn := 200, race := .pyro, attr := .fire, shields := [{ me := true, ward := { target := true, foe := true } }], ignition := some { effect := .trig (.grow { n := 300 }), cost := .tribute 1 { attrs := [.fire], faceDown := true, others := true }, once := true } }, series := ["Hazy", "Hazy Flame"] }

/-- 启动炮司令官（Launcher Commander）· 地属性 · 电子界族 · 4 星 · 攻 1700 / 守 1200 · 效果怪兽 · 密码 35911108 · 自己场上表侧表示的其他 `{ races := [.cyberse], side := some .mine }` 怪兽攻击力·守备力上升 300 · 起动效果

①：只要这张卡在怪兽区域存在，这张卡以外的自己场上的电子界族怪兽的攻击力·守备力上升300。
②：1回合1次，把自己场上1只电子界族怪兽解放，以对方场上1只表侧表示怪兽为对象才能发动。那只怪兽破坏。

All other Cyberse monsters you control gain 300 ATK/DEF. Once per turn: You can Tribute 1 Cyberse monster, then target 1 face-up monster your opponent controls; destroy it. -/
def launcherCommander : Card :=
  { name := "启动炮司令官", kind := .monster { level := 4, atk := 1700, dfn := 1200, race := .cyberse, attr := .earth, fluxes := [{ f := { races := [.cyberse], side := some .mine }, other := true, atkUp := 300, defUp := 300 }], ignition := some { effect := .trig (.destroyCard { spellTraps := false, side := some .opp, faceDown := false }), cost := .tribute 1 { races := [.cyberse], faceDown := true }, once := true } } }

/-- 机海龙 蛇颈龙（Mecha Sea Dragon Plesion）· 水属性 · 机械族 · 5 星 · 攻 2300 / 守 1800 · 效果怪兽 · 密码 40160226 · 自己场上有表侧表示的 `{ races := [.seaSerpent] }` 怪兽的场合，这张卡可以不用解放作召唤 · 起动效果

自己场上有海龙族怪兽存在的场合，这张卡可以不用解放作召唤。1回合1次，可以通过把自己场上1只水属性怪兽解放，选择对方场上表侧表示存在的1张卡破坏。

If you control a face-up Sea Serpent-Type monster, you can Normal Summon this card without Tributing. Once per turn: You can Tribute 1 WATER monster to target 1 face-up card your opponent controls; destroy that target. -/
def mechaSeaDragonPlesion : Card :=
  { name := "机海龙 蛇颈龙", kind := .monster { level := 5, atk := 2300, dfn := 1800, race := .machine, attr := .water, freeSummon := some (.control { races := [.seaSerpent] } 1 false), ignition := some { effect := .trig (.destroyCard { side := some .opp, faceDown := false }), cost := .tribute 1 { attrs := [.water], faceDown := true }, once := true } } }

/-- 自然飞蝇（Naturia Fruitfly）· 地属性 · 昆虫族 · 3 星 · 攻 800 / 守 1500 · 效果怪兽 · 密码 11390349 · 对方场上表侧表示的 `{ side := some .opp }` 怪兽攻击力·守备力下降 300 × 自己场上的「Naturia」怪兽的数量 · 起动效果

只要这张卡在自己场上表侧表示存在，对方场上表侧表示存在的怪兽的攻击力·守备力下降自己场上表侧表示存在的名字带有「自然」的怪兽数量×300的数值。1回合1次，可以把对方场上表侧表示存在的1只守备力是0的怪兽的控制权直到结束阶段时得到。

All monsters your opponent controls lose 300 ATK/DEF for each "Naturia" monster you control. Once per turn: You can target 1 monster your opponent controls with 0 DEF; take control of that target until the End Phase. -/
def naturiaFruitfly : Card :=
  { name := "自然飞蝇", kind := .monster { level := 3, atk := 800, dfn := 1500, race := .insect, attr := .earth, fluxes := [{ f := { side := some .opp }, atkDown := 300, defDown := 300, per := some { f := { series := some "Naturia" }, myField := true } }], ignition := some { effect := .trig (.control {} { only := .noDfn }), once := true } }, series := ["Naturia"] }

/-- 贯通海鳝（Piercing Moray）· 水属性 · 鱼族 · 4 星 · 攻 1500 / 守 500 · 效果怪兽 · 密码 69846323 · 贯穿 · 起动效果

1回合1次，自己的主要阶段时把这张卡以外的自己场上1只鱼族·海龙族·水族怪兽解放才能发动。这张卡的攻击力上升600。此外，这张卡向守备表示怪兽攻击时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

Once per turn: You can Tribute 1 other Fish, Sea Serpent, or Aqua monster; this card gains 600 ATK. If this card attacks a Defense Position monster, inflict piercing battle damage. -/
def piercingMoray : Card :=
  { name := "贯通海鳝", kind := .monster { level := 4, atk := 1500, dfn := 500, race := .fish, attr := .water, piercing := true, ignition := some { effect := .trig (.grow { n := 600 }), cost := .tribute 1 { races := [.fish, .seaSerpent, .aqua], faceDown := true, others := true }, once := true } } }

/-- 交换蛙（Substitoad）· 水属性 · 水族 · 1 星 · 攻 100 / 守 2000 · 效果怪兽 · 密码 20663556 · 场上表侧表示的 `{ series := some "Frog" }` 怪兽不会被战斗破坏 · 起动效果

把自己场上存在的1只怪兽作为祭品。从自己卡组选择1只名字带有「青蛙」的怪兽在自己场上特殊召唤。只要这张卡在场上存在，名字带有「青蛙」的怪兽不会被战斗破坏。

You can Tribute 1 monster; Special Summon 1 "Frog" monster from your Deck. "Frog" monsters cannot be destroyed by battle. -/
def substitoad : Card :=
  { name := "交换蛙", kind := .monster { level := 1, atk := 100, dfn := 2000, race := .aqua, attr := .water, shields := [{ f := { series := some "Frog" }, ward := { battle := true } }], ignition := some { effect := .trig (.summonCard .deck { series := some "Frog" } none), cost := .tribute 1 { faceDown := true } } }, series := ["Toad"] }

/-- 超热血球儿（Ultimate Baseball Kid）· 炎属性 · 战士族 · 3 星 · 攻 500 / 守 1000 · 效果怪兽 · 密码 67934141 · 场上每有 1 只 `{ attrs := [.fire] }` 怪兽（这张卡以外）攻击力上升 1000 · 起动效果

场上有这张卡以外的炎属性怪兽存在的场合，每有1张，这张卡的攻击力上升1000。每把这张卡以外的1只炎属性怪兽送去墓地，给与对方基本分500分的伤害。

This card gains 1000 ATK for each face-up FIRE monster on the field, except this card. You can send 1 other face-up FIRE monster you control to the Graveyard; inflict 500 damage to your opponent. -/
def ultimateBaseballKid : Card :=
  { name := "超热血球儿", kind := .monster { level := 3, atk := 500, dfn := 1000, race := .warrior, attr := .fire, atkPer := some { f := { attrs := [.fire] }, n := 1000, myField := true, oppField := true, other := true }, ignition := some { effect := .trig (.damage 500 0), cost := .tribute 1 { attrs := [.fire], others := true } true } } }

/-- 异虫王（Worm King）· 光属性 · 爬虫类族 · 8 星 · 攻 2700 / 守 1100 · 效果怪兽 · 密码 10026986 · 这张卡可以把 1 只 `{ races := [.reptile], series := some "Worm" }` 怪兽解放作上级召唤 · 起动效果

这张卡可以用1只名字带有「异虫」的爬虫类族怪兽解放表侧攻击表示上级召唤。可以把自己场上存在的1只名字带有「异虫」的爬虫类族怪兽解放，对方场上1张卡破坏。

This card can be Tribute Summoned in face-up Attack Position by Tributing 1 Reptile-Type "Worm" monster. You can Tribute 1 Reptile-Type "Worm" monster to select 1 card your opponent controls, and destroy it. -/
def wormKing : Card :=
  { name := "异虫王", kind := .monster { level := 8, atk := 2700, dfn := 1100, race := .reptile, attr := .light, oneTribute := some { f := { races := [.reptile], series := some "Worm" } }, ignition := some { effect := .trig (.destroyCard { side := some .opp }), cost := .tribute 1 { races := [.reptile], series := some "Worm", faceDown := true } } }, series := ["Worm"] }

/-- 天空骑士 珀耳修斯（Airknight Parshath）· 光属性 · 天使族 · 5 星 · 攻 1900 / 守 1400 · 效果怪兽 · 密码 18036057 · 贯穿 · 诱发效果（给与对方战斗伤害时）

①：这张卡向守备表示怪兽攻击的场合，给与攻击力超过那个守备力的数值的战斗伤害。
②：这张卡给与对方战斗伤害的场合发动。自己从卡组抽1张。

If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent. If this card inflicts battle damage to your opponent: Draw 1 card. -/
def airknightParshath : Card :=
  { name := "天空骑士 珀耳修斯", kind := .monster { level := 5, atk := 1900, dfn := 1400, race := .fairy, attr := .light, piercing := true, trigger := some { when := (.battleDamage false), effect := .draw 1 } }, series := ["Parshath"] }

/-- 荒魂（Aratama）· 暗属性 · 恶魔族 · 4 星 · 攻 800 / 守 1800 · 效果怪兽 · 密码 16889337 · 不能特殊召唤 · 诱发效果（召唤·反转时）

这张卡不能特殊召唤。
①：这张卡召唤·反转时才能发动。从卡组把「荒魂」以外的1只灵魂怪兽加入手卡。
②：这张卡召唤·反转的回合的结束阶段发动。这张卡回到手卡。

Cannot be Special Summoned. Once per turn, during the End Phase, if this card was Normal Summoned or flipped face-up this turn: Return this card to the hand. When this card is Normal Summoned or flipped face-up: You can add 1 Spirit monster from your Deck to your hand, except "Aratama". -/
def aratama : Card :=
  { name := "荒魂", kind := .monster { level := 4, atk := 800, dfn := 1800, race := .fiend, attr := .dark, noSpecial := true, spirit := true, trigger := some { when := .summonedOrFlip, effect := .search { only := some .spirit, except := ["荒魂"] } false, optional := true, canMiss := true } } }

/-- 燃烧拳击手 护头拳手（Battlin' Boxer Headgeared）· 炎属性 · 战士族 · 4 星 · 攻 1000 / 守 1800 · 效果怪兽 · 密码 79867938 · 这张卡攻击表示时每回合 1 次不会被战斗破坏 · 诱发效果（通常召唤成功时）

①：这张卡召唤时才能发动。从卡组把1只「燃烧拳击手」怪兽送去墓地。
②：攻击表示的这张卡1回合只有1次不会被战斗破坏。

When this card is Normal Summoned: You can send 1 "Battlin' Boxer" monster from your Deck to the GY. The first time this Attack Position card would be destroyed by battle each turn, it is not destroyed. -/
def battlinBoxerHeadgeared : Card :=
  { name := "燃烧拳击手 护头拳手", kind := .monster { level := 4, atk := 1000, dfn := 1800, race := .warrior, attr := .fire, battleProof := some { times := some 1, pos := some .attack }, trigger := some { when := (.summoned false), effect := .dump { series := some "Battlin' Boxer" }, optional := true, canMiss := true } }, series := ["Battlin' Boxer"] }

/-- 暗黑龙 坍缩星蛇（Black Dragon Collapserpent）· 暗属性 · 龙族 · 4 星 · 攻 1800 / 守 1700 · 效果怪兽 · 密码 61901281 · 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.light] }]`，1 回合 1 次） · 诱发效果（从场上送去墓地时）

这张卡不能通常召唤。从自己墓地把1只光属性怪兽除外的场合才能特殊召唤。这个方法的「暗黑龙 坍缩星蛇」的特殊召唤1回合只能有1次。
①：这张卡从场上送去墓地的场合才能发动。从卡组把1只「辉白龙 暴源翼龙」加入手卡。

Cannot be Normal Summoned/Set. Must be Special Summoned (from your hand) by banishing 1 LIGHT monster from your GY. You can only Special Summon "Black Dragon Collapserpent" once per turn this way. If this card is sent from the field to the GY: You can add 1 "White Dragon Wyverburster" from your Deck to your hand. -/
def blackDragonCollapserpent : Card :=
  { name := "暗黑龙 坍缩星蛇", kind := .monster { level := 4, atk := 1800, dfn := 1700, race := .dragon, attr := .dark, nomi := true, noSpecial := true, proc := some { cost := .banish [{ attrs := [.light] }], once := true }, trigger := some { when := .toGrave, effect := .search { name := some "辉白龙 暴源翼龙" } false, optional := true } } }

/-- 黑羽-极北之布利扎德（Blackwing - Blizzard the Far North）· 暗属性 · 鸟兽族 · 2 星 · 攻 1300 / 守 0 · 调整 · 效果怪兽 · 密码 22835145 · 不能特殊召唤 · 诱发效果（通常召唤成功时）

这张卡不能特殊召唤。
①：这张卡召唤成功时，以自己墓地1只4星以下的「黑羽」怪兽为对象才能发动。那只怪兽守备表示特殊召唤。

Cannot be Special Summoned. When this card is Normal Summoned: You can target 1 Level 4 or lower "Blackwing" monster in your GY; Special Summon that target in Defense Position. -/
def blackwingBlizzardTheFarNorth : Card :=
  { name := "黑羽-极北之布利扎德", kind := .monster { level := 2, atk := 1300, dfn := 0, race := .wingedBeast, attr := .dark, noSpecial := true, tuner := true, trigger := some { when := (.summoned false), effect := .reborn { series := some "Blackwing", maxLevel := 4 } true, optional := true, canMiss := true } }, series := ["Blackwing"] }

/-- 黑羽-突风之颪（Blackwing - Oroshi the Squall）· 暗属性 · 鸟兽族 · 1 星 · 攻 400 / 守 600 · 调整 · 效果怪兽 · 密码 73652465 · 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Blackwing", except := ["黑羽-突风之颪"] }` 怪兽，1 回合 1 次） · 诱发效果（作为同调素材送去墓地时）

这个卡名的①的方法的特殊召唤1回合只能有1次。
①：自己场上有「黑羽-突风之颪」以外的「黑羽」怪兽存在的场合，这张卡可以从手卡特殊召唤。
②：这张卡作为同调素材送去墓地的场合，以场上1只怪兽为对象才能发动。那只怪兽的表示形式变更。

If you control a "Blackwing" monster other than "Blackwing - Oroshi the Squall", you can Special Summon this card (from your hand). You can only Special Summon "Blackwing - Oroshi the Squall" once per turn this way. If this card is sent to the GY as a Synchro Material: You can target 1 monster on the field; change that target's battle position. -/
def blackwingOroshiTheSquall : Card :=
  { name := "黑羽-突风之颪", kind := .monster { level := 1, atk := 400, dfn := 600, race := .wingedBeast, attr := .dark, proc := some { cond := .control { series := some "Blackwing", except := ["黑羽-突风之颪"] } 1 false, once := true }, tuner := true, trigger := some { when := (.material .synchro {}), effect := .repos true true { atk := true, dfn := true, down := some true }, optional := true } }, series := ["Blackwing"] }

/-- 积木蜘蛛（Block Spider）· 地属性 · 昆虫族 · 1 星 · 攻 0 / 守 100 · 效果怪兽 · 密码 79636594 · 对方不能选择这张卡以外的表侧表示的 `{ races := [.insect] }` 怪兽作为攻击对象 · 诱发效果（特殊召唤成功时）

「积木蜘蛛」的②的效果1回合只能使用1次。
①：只要这张卡在怪兽区域存在，对方不能把其他的昆虫族怪兽作为攻击对象。
②：这张卡特殊召唤成功的场合才能发动。从卡组把1只「积木蜘蛛」特殊召唤。

Your opponent cannot target Insect-Type monsters for attacks, except this one. If this card is Special Summoned: You can Special Summon 1 "Block Spider" from your Deck. You can only use this effect of "Block Spider" once per turn. -/
def blockSpider : Card :=
  { name := "积木蜘蛛", kind := .monster { level := 1, atk := 0, dfn := 100, race := .insect, attr := .earth, screen := some (.others { races := [.insect] }), trigger := some { when := (.spSummoned false false), effect := .summonCard .deck { name := some "积木蜘蛛" } none, optional := true, once := true } } }

/-- 电子界白帽客（Cyberse White Hat）· 光属性 · 电子界族 · 6 星 · 攻 1800 / 守 2400 · 效果怪兽 · 密码 46104361 · 召唤规则的特殊召唤（自己场上有 2 只以上同种族的表侧表示怪兽，1 回合 1 次） · 诱发效果（作为连接素材送去墓地时）

这个卡名的①的方法的特殊召唤1回合只能有1次。
①：自己场上有相同种族的怪兽2只以上存在的场合，这张卡可以从手卡特殊召唤。
②：这张卡作为连接素材送去墓地的场合才能发动。对方场上的全部怪兽的攻击力直到回合结束时下降1000。

If you control 2 or more monsters with the same Type, you can Special Summon this card (from your hand). You can only Special Summon "Cyberse White Hat" once per turn this way. If this card is sent to the GY as Link Material: You can make all monsters your opponent currently controls lose 1000 ATK until the end of this turn. -/
def cyberseWhiteHat : Card :=
  { name := "电子界白帽客", kind := .monster { level := 6, atk := 1800, dfn := 2400, race := .cyberse, attr := .light, proc := some { cond := .sameRace 2, once := true }, trigger := some { when := (.material .link {}), effect := .raise { mine := false, opp := true, up := false, n := 1000, need := true }, optional := true } }, series := ["Cyber"] }

/-- 沙尘之恶灵（Dark Dust Spirit）· 地属性 · 不死族 · 6 星 · 攻 2200 / 守 1800 · 效果怪兽 · 密码 89111398 · 不能特殊召唤 · 诱发效果（召唤·反转时）

这张卡不能特殊召唤。召唤·反转的回合的结束阶段时回到主人的手卡。这张卡召唤·反转时，场上的这张卡以外的全部表侧表示的怪兽破坏。

Cannot be Special Summoned. During the End Phase of the turn this card is Normal Summoned or flipped face-up: Return it to the hand. When this card is Normal Summoned or flipped face-up: Destroy all other face-up monsters on the field. -/
def darkDustSpirit : Card :=
  { name := "沙尘之恶灵", kind := .monster { level := 6, atk := 2200, dfn := 1800, race := .zombie, attr := .earth, noSpecial := true, spirit := true, trigger := some { when := .summonedOrFlip, effect := .destroyMonsters true true { others := true } } } }

/-- 文具电子人002（Deskbot 002）· 地属性 · 机械族 · 2 星 · 攻 500 / 守 500 · 效果怪兽 · 密码 59368956 · 自己场上表侧表示的其他 `{ races := [.machine], side := some .mine }` 怪兽攻击力·守备力上升 500 · 诱发效果（特殊召唤成功时）

①：这张卡特殊召唤成功的场合才能发动。从卡组把1张「文具电子人」卡加入手卡。
②：只要这张卡在怪兽区域存在，这张卡以外的自己场上的机械族怪兽的攻击力·守备力上升500。

If this card is Special Summoned: You can add 1 "Deskbot" card from your Deck to your hand. All Machine-Type monsters you control gain 500 ATK and DEF, except this card. -/
def deskbot002 : Card :=
  { name := "文具电子人002", kind := .monster { level := 2, atk := 500, dfn := 500, race := .machine, attr := .earth, fluxes := [{ f := { races := [.machine], side := some .mine }, other := true, atkUp := 500, defUp := 500 }], trigger := some { when := (.spSummoned false false), effect := .search { series := some "Deskbot", sort := .any } false, optional := true } }, series := ["Deskbot"] }

/-- 恶魔铲土虫（Doom Dozer）· 地属性 · 昆虫族 · 8 星 · 攻 2800 / 守 2600 · 效果怪兽 · 密码 76039636 · 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ races := [.insect] }, { races := [.insect] }]`） · 诱发效果（给与对方战斗伤害时）

这张卡不能通常召唤。把自己墓地2只昆虫族怪兽从游戏中除外的场合才能特殊召唤。这张卡给与对方基本分战斗伤害时，从对方卡组最上面把1张卡送去墓地。

Cannot be Normal Summoned/Set. Must be Special Summoned (from your hand) by banishing 2 Insect monsters from your GY. If this card inflicts battle damage to your opponent: Send the top card of their Deck to the GY. -/
def doomDozer : Card :=
  { name := "恶魔铲土虫", kind := .monster { level := 8, atk := 2800, dfn := 2600, race := .insect, attr := .earth, nomi := true, noSpecial := true, proc := some { cost := .banish [{ races := [.insect] }, { races := [.insect] }] }, trigger := some { when := (.battleDamage false), effect := .mill 0 1 } } }

/-- 钻头藤壶（Drill Barnacle）· 水属性 · 水族 · 3 星 · 攻 300 / 守 0 · 效果怪兽 · 密码 24137081 · 直接攻击 · 诱发效果（直接攻击给与对方战斗伤害时）

这张卡可以直接攻击对方玩家。每次这张卡直接攻击给与对方基本分战斗伤害，这张卡的攻击力上升1000。

This card can attack your opponent directly. Each time this card inflicts Battle Damage to your opponent by a direct attack: This card gains 1000 ATK. -/
def drillBarnacle : Card :=
  { name := "钻头藤壶", kind := .monster { level := 3, atk := 300, dfn := 0, race := .aqua, attr := .water, directAttack := true, trigger := some { when := (.battleDamage true), effect := .grow { n := 1000 } } } }

/-- 茫漠的死者（Endless Decay）· 暗属性 · 不死族 · 5 星 · 攻 ? / 守 0 · 效果怪兽 · 密码 7845138 · 召唤规则的特殊召唤（自己的基本分在 2000 以下） · 诱发效果（通常召唤、特殊召唤成功时）

①：自己基本分是2000以下的场合，这张卡可以从手卡特殊召唤。
②：这张卡召唤·特殊召唤成功的场合发动。这张卡的攻击力变成对方基本分一半的数值。

If you have 2000 LP or less, you can Special Summon this card (from your hand). If this card is Normal or Special Summoned: This card's ATK becomes half the opponent's LP. -/
def endlessDecay : Card :=
  { name := "茫漠的死者", kind := .monster { level := 5, atk := 0, dfn := 0, race := .zombie, attr := .dark, anyAtk := true, proc := some { cond := .lpAtMost 2000 }, trigger := some { when := (.spSummoned true false), effect := .setStat { who := .me, val := .foeLP, own := true } } } }

/-- 凤凰（Fenghuang）· 炎属性 · 鸟兽族 · 6 星 · 攻 2100 / 守 1800 · 效果怪兽 · 密码 50866755 · 不能特殊召唤 · 诱发效果（召唤·反转时）

这张卡不能特殊召唤。召唤·反转的回合的结束阶段时回到持有者手卡。这张卡召唤·反转时，对方场上盖放的魔法·陷阱卡全部破坏。

Cannot be Special Summoned. During the End Phase of the turn this card is Normal Summoned or flipped face-up: Return it to the hand. When this card is Normal Summoned or flipped face-up: Destroy all Set Spell/Trap Cards your opponent controls. -/
def fenghuang : Card :=
  { name := "凤凰", kind := .monster { level := 6, atk := 2100, dfn := 1800, race := .wingedBeast, attr := .fire, noSpecial := true, spirit := true, trigger := some { when := .summonedOrFlip, effect := .sweep { mine := false, faceUp := false } } } }

/-- 命运女郎·沃特莉（Fortune Lady Water）· 水属性 · 魔法师族 · 4 星 · 攻 ? / 守 ? · 效果怪兽 · 密码 29088922 · 攻击力和守备力是这张卡的等级 × 300 · 诱发效果（特殊召唤成功时，自己场上有「命运女郎·沃特莉」以外的「Fortune Lady」怪兽） · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：这张卡的攻击力·守备力变成这张卡的等级×300。
②：自己准备阶段发动。这张卡的等级上升1星（最多到12星）。
③：自己场上有「命运女郎·沃特莉」以外的「命运女郎」怪兽存在，这张卡特殊召唤成功的场合发动。自己从卡组抽2张。

This card's ATK/DEF become its Level x 300. Once per turn, during your Standby Phase: Increase this card's Level by 1 (max. 12). If this card is Special Summoned while you control a "Fortune Lady" monster except "Fortune Lady Water": Draw 2 cards. -/
def fortuneLadyWater : Card :=
  { name := "命运女郎·沃特莉", kind := .monster { level := 4, atk := 0, dfn := 0, race := .spellcaster, attr := .water, anyAtk := true, anyDfn := true, atkPer := some { f := {}, n := 300, me := true, sum := some .level, dfn := true }, trigger := some { when := (.spSummoned false false), effect := .draw 2, cond := (.control { series := some "Fortune Lady", except := ["命运女郎·沃特莉"] }) } }, series := ["Fortune Lady"] }

/-- 不死之炎鸟（Fushi No Tori）· 炎属性 · 鸟兽族 · 4 星 · 攻 1200 / 守 0 · 效果怪兽 · 密码 38538445 · 不能特殊召唤 · 诱发效果（给与对方战斗伤害时）

这张卡不能特殊召唤。召唤·反转回合的结束阶段时回到主人的手卡。这张卡给与对方玩家战斗伤害的场合，自己的基本分回复那个战斗伤害的数值。

This card cannot be Special Summoned. This card returns to the owner's hand during the End Phase of the turn that this card is Normal Summoned or flipped face-up. When this card inflicts Battle Damage to your opponent's Life Points, increase your Life Points by an amount equal to the Battle Damage. -/
def fushiNoTori : Card :=
  { name := "不死之炎鸟", kind := .monster { level := 4, atk := 1200, dfn := 0, race := .wingedBeast, attr := .fire, noSpecial := true, spirit := true, trigger := some { when := (.battleDamage false), effect := .hurtGain } } }

/-- 基冈提斯（Gigantes）· 地属性 · 岩石族 · 4 星 · 攻 1900 / 守 1300 · 效果怪兽 · 密码 47606319 · 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.earth] }]`） · 诱发效果（被战斗破坏送去墓地时）

这张卡不能通常召唤。从自己墓地把1只地属性怪兽除外的场合可以特殊召唤。
①：这张卡被战斗破坏送去墓地的场合发动。场上的魔法·陷阱卡全部破坏。

Cannot be Normal Summoned/Set. Must first be Special Summoned (from your hand) by banishing 1 EARTH monster from your GY. If this card is destroyed by battle and sent to the GY: Destroy all Spells and Traps on the field. -/
def gigantes : Card :=
  { name := "基冈提斯", kind := .monster { level := 4, atk := 1900, dfn := 1300, race := .rock, attr := .earth, nomi := true, proc := some { cost := .banish [{ attrs := [.earth] }] }, trigger := some { when := .battleDestroyed, effect := .sweep {} } } }

/-- 伟大天狗（Great Long Nose）· 暗属性 · 兽战士族 · 5 星 · 攻 1900 / 守 1700 · 效果怪兽 · 密码 2356994 · 不能特殊召唤 · 诱发效果（给与对方战斗伤害时）

这张卡不能特殊召唤。召唤·反转回合的结束阶段时回到主人的手卡。这张卡给与对方玩家战斗伤害的场合，跳过下次的对方回合的战斗阶段。

This card cannot be Special Summoned. This card returns to the owner's hand during the End Phase of the turn that this card is Normal Summoned or flipped face-up. If this card inflicts Battle Damage to your opponent's Life Points, your opponent skips their next Battle Phase. -/
def greatLongNose : Card :=
  { name := "伟大天狗", kind := .monster { level := 5, atk := 1900, dfn := 1700, race := .beastWarrior, attr := .dark, noSpecial := true, spirit := true, trigger := some { when := (.battleDamage false), effect := .later } } }

/-- 阳炎兽 刻耳柏洛斯（Hazy Flame Cerbereus）· 炎属性 · 兽族 · 6 星 · 攻 2000 / 守 200 · 效果怪兽 · 密码 38525760 · 这张卡不能成为对方的效果的对象、这张卡可以不用解放作召唤、用这个方法出场的话，原本的攻击力·守备力变成 1000/200 · 诱发效果（被破坏送去墓地时）

这张卡可以不用解放作召唤。这个方法召唤的这张卡的原本攻击力变成1000。只要这张卡在场上表侧表示存在，对方不能把这张卡作为卡的效果的对象。此外，这张卡被破坏送去墓地时，可以从卡组把1张名字带有「阳炎」的卡加入手卡。

You can Normal Summon this card without Tributing, but its original ATK becomes 1000. Your opponent cannot target this card with card effects. When this card is destroyed and sent to the Graveyard: You can add 1 "Hazy" card from your Deck to your hand. -/
def hazyFlameCerbereus : Card :=
  { name := "阳炎兽 刻耳柏洛斯", kind := .monster { level := 6, atk := 2000, dfn := 200, race := .beast, attr := .fire, shields := [{ me := true, ward := { target := true, foe := true } }], freeSummon := some .free, madeStat := some (1000, 200), trigger := some { when := (.destroyed false false), effect := .search { series := some "Hazy", sort := .any } false, optional := true, canMiss := true } }, series := ["Hazy", "Hazy Flame"] }

/-- 火之迦具土（Hino-Kagu-Tsuchi）· 炎属性 · 炎族 · 8 星 · 攻 2800 / 守 2900 · 效果怪兽 · 密码 75745607 · 不能特殊召唤 · 诱发效果（给与对方战斗伤害时）

这张卡不能特殊召唤。召唤·反转的回合的结束阶段时回到持有者手卡。此外，这张卡给与对方玩家战斗伤害时发动。下个回合的抽卡阶段的抽卡前对方把全部手卡丢弃。

Cannot be Special Summoned. During the End Phase of the turn this card is Normal Summoned or flipped face-up: Return it to the hand. If this card inflicts battle damage to your opponent: They discard their entire hand during the Draw Phase of the next turn, before the turn player draws. -/
def hinoKaguTsuchi : Card :=
  { name := "火之迦具土", kind := .monster { level := 8, atk := 2800, dfn := 2900, race := .pyro, attr := .fire, noSpecial := true, spirit := true, trigger := some { when := (.battleDamage false), effect := .later } } }

/-- 拘束足（Holding Legs）· 暗属性 · 恶魔族 · 4 星 · 攻 800 / 守 600 · 效果怪兽 · 密码 70124586 · 墓地发动的效果 · 诱发效果（召唤·反转召唤·特殊召唤成功时）

①：这张卡召唤·反转召唤·特殊召唤成功的场合发动。场上盖放的魔法·陷阱卡全部回到持有者手卡。
②：把墓地的这张卡除外，以对方场上盖放的1张魔法·陷阱卡为对象才能发动。直到下个回合的结束时那张卡不能发动。

If this card is Summoned: Return all Set Spells/Traps on the field to the hand. You can banish this card from your GY, then target 1 Set Spell/Trap your opponent controls; it cannot be activated until the end of the next turn. -/
def holdingLegs : Card :=
  { name := "拘束足", kind := .monster { level := 4, atk := 800, dfn := 600, race := .fiend, attr := .dark, graveFx := some { effect := .jam [{ monsters := false, side := some .opp, faceUp := false }] }, trigger := some { when := (.spSummoned true true), effect := .bounceSets true true } }, series := ["Hole"] }

/-- 因菲尔诺（Inferno）· 炎属性 · 炎族 · 4 星 · 攻 1100 / 守 1900 · 效果怪兽 · 密码 74823665 · 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.fire] }]`） · 诱发效果（战斗破坏对方怪兽送去墓地时）

这张卡不能通常召唤。从自己墓地把1只炎属性怪兽除外的场合可以特殊召唤。
①：这张卡战斗破坏对方怪兽送去墓地的场合发动。给与对方1500伤害。

Cannot be Normal Summoned/Set. Must first be Special Summoned (from your hand) by banishing 1 FIRE monster from your GY. If this card destroys an opponent's monster by battle and sends it to the GY: Inflict 1500 damage to your opponent. -/
def inferno : Card :=
  { name := "因菲尔诺", kind := .monster { level := 4, atk := 1100, dfn := 1900, race := .pyro, attr := .fire, nomi := true, proc := some { cost := .banish [{ attrs := [.fire] }] }, trigger := some { when := (.destroysByBattle true), effect := .damage 1500 0 } } }

/-- 翡翠骑士（Jade Knight）· 光属性 · 机械族 · 4 星 · 攻 1000 / 守 1800 · 效果怪兽 · 密码 44364207 · 这张卡攻击表示时，自己场上攻击力 1200 以下的表侧表示的 `{ races := [.machine], side := some .mine }` 怪兽不会被陷阱卡的效果破坏 · 诱发效果（被战斗破坏送去墓地时）

只要这张卡在自己场上表侧攻击表示存在，自己场上表侧表示存在的攻击力1200以下的机械族怪兽不会被陷阱卡的效果破坏。场上表侧表示存在的这张卡被战斗破坏送去墓地时，可以从自己卡组把1只光属性·机械族的4星怪兽加入手卡。

While this card is in Attack Position, Machine monsters you control with 1200 or less ATK cannot be destroyed by Trap effects. When this card is destroyed by battle and sent to the GY: You can add 1 Level 4 LIGHT Machine monster from your Deck to your hand. -/
def jadeKnight : Card :=
  { name := "翡翠骑士", kind := .monster { level := 4, atk := 1000, dfn := 1800, race := .machine, attr := .light, shields := [{ f := { races := [.machine], side := some .mine }, pos := some .attack, maxAtk := some 1200, ward := { destroy := true, kinds := [.trap] } }], trigger := some { when := .battleDestroyed, effect := .search { attrs := [.light], races := [.machine], minLevel := 4, maxLevel := 4 } false, optional := true, canMiss := true } }, series := ["Konami Arcade Games"] }

/-- 真六武众-阴鬼（Legendary Six Samurai - Kageki）· 风属性 · 战士族 · 3 星 · 攻 200 / 守 2000 · 效果怪兽 · 密码 2511717 · 自己场上有「Six Samurai」（卡名和这张卡不同）怪兽的场合，这张卡攻击力上升 1500 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从手卡把1只4星以下的「六武众」怪兽特殊召唤。
②：自己场上有「真六武众-阴鬼」以外的「六武众」怪兽存在的场合，这张卡的攻击力上升1500。

When this card is Normal Summoned: You can Special Summon 1 Level 4 or lower "Six Samurai" monster from your hand. While you control a "Six Samurai" monster with a different name, this card gains 1500 ATK. -/
def legendarySixSamuraiKageki : Card :=
  { name := "真六武众-阴鬼", kind := .monster { level := 3, atk := 200, dfn := 2000, race := .warrior, attr := .wind, fluxes := [{ me := true, atkUp := 1500, whens := [.count { f := { series := some "Six Samurai", except := ["真六武众-阴鬼"] }, myField := true } 1] }], trigger := some { when := (.summoned false), effect := .summonCard .hand { series := some "Six Samurai", maxLevel := 4 } none, optional := true, canMiss := true } }, series := ["Six Samurai", "Legendary Six Samurai"] }

/-- 磨破罗魏（Maharaghi）· 地属性 · 岩石族 · 4 星 · 攻 1200 / 守 1700 · 效果怪兽 · 密码 40695128 · 不能特殊召唤 · 诱发效果（召唤·反转时）

这张卡不能特殊召唤。召唤·反转的回合的结束阶段时回到持有者手卡。此外，这张卡召唤·反转时发动。下次的自己的抽卡阶段的抽卡前把自己卡组最上面的卡确认再回到卡组最上面或者最下面。

This card cannot be Special Summoned. This card returns to the owner's hand during the End Phase of the turn that this card is Normal Summoned or flipped face-up. If this card is Normal Summoned or flipped face-up, look at 1 card on the top of your Deck during your next Draw Phase (before you draw), and return the card to the top or the bottom of your Deck. -/
def maharaghi : Card :=
  { name := "磨破罗魏", kind := .monster { level := 4, atk := 1200, dfn := 1700, race := .rock, attr := .earth, noSpecial := true, spirit := true, trigger := some { when := .summonedOrFlip, effect := .later } } }

/-- 威风妖怪·乌（Majespecter Crow - Yata）· 风属性 · 魔法师族 · 4 星 · 攻 1000 / 守 1500 · 灵摆 · 效果怪兽 · 刻度 5 · 密码 68395509 · 这张卡不能成为对方的效果的对象、不会被对方的效果破坏 · 诱发效果（通常召唤、特殊召唤成功时）

「威风妖怪·乌」的①的怪兽效果1回合只能使用1次。
①：这张卡召唤·特殊召唤成功时才能发动。从卡组把1张「威风妖怪」魔法卡加入手卡。
②：这张卡只要在怪兽区域存在，不会成为对方的效果的对象，不会被对方的效果破坏。

When this card is Normal or Special Summoned: You can add 1 "Majespecter" Spell from your Deck to your hand. You can only use this effect of "Majespecter Crow - Yata" once per turn. While this card is in your Monster Zone, your opponent cannot target it with card effects, also it cannot be destroyed by your opponent's card effects. -/
def majespecterCrowYata : Card :=
  { name := "威风妖怪·乌", kind := .monster { level := 4, atk := 1000, dfn := 1500, race := .spellcaster, attr := .wind, shields := [{ me := true, ward := { target := true, destroy := true, foe := true } }], scale := some 5, trigger := some { when := (.spSummoned true false), effect := .search { series := some "Majespecter", sort := .spell none } false, optional := true, once := true, canMiss := true } }, series := ["Majespecter"] }

/-- 威风妖怪·狸（Majespecter Raccoon - Bunbuku）· 风属性 · 魔法师族 · 3 星 · 攻 1200 / 守 900 · 灵摆 · 效果怪兽 · 刻度 5 · 密码 31991800 · 这张卡不能成为对方的效果的对象、不会被对方的效果破坏 · 诱发效果（通常召唤、特殊召唤成功时）

这个卡名的①的怪兽效果1回合只能使用1次。
①：这张卡召唤·特殊召唤时才能发动。从卡组把1只「威风妖怪」怪兽加入手卡。
②：只要这张卡在怪兽区域存在，这张卡不会被对方的效果破坏，对方不能把这张卡作为效果的对象。

When this card is Normal or Special Summoned: You can add 1 "Majespecter" monster from your Deck to your hand. You can only use this effect of "Majespecter Raccoon - Bunbuku" once per turn. While this card is in your Monster Zone, your opponent cannot target it with card effects, also it cannot be destroyed by your opponent's card effects. -/
def majespecterRaccoonBunbuku : Card :=
  { name := "威风妖怪·狸", kind := .monster { level := 3, atk := 1200, dfn := 900, race := .spellcaster, attr := .wind, shields := [{ me := true, ward := { target := true, destroy := true, foe := true } }], scale := some 5, trigger := some { when := (.spSummoned true false), effect := .search { series := some "Majespecter" } false, optional := true, once := true, canMiss := true } }, series := ["Majespecter"] }

/-- 冲锋陷阵的队长（Marauding Captain）· 地属性 · 战士族 · 3 星 · 攻 1200 / 守 400 · 效果怪兽 · 密码 2460565 · 对方不能选择这张卡以外的表侧表示的 `{ races := [.warrior] }` 怪兽作为攻击对象 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从手卡把1只4星以下的怪兽特殊召唤。
②：只要这张卡在怪兽区域存在，对方不能选择其他的战士族怪兽作为攻击对象。

Monsters your opponent controls cannot target Warrior monsters for attacks, except this one. When this card is Normal Summoned: You can Special Summon 1 Level 4 or lower monster from your hand. -/
def maraudingCaptain : Card :=
  { name := "冲锋陷阵的队长", kind := .monster { level := 3, atk := 1200, dfn := 400, race := .warrior, attr := .earth, screen := some (.others { races := [.warrior] }), trigger := some { when := (.summoned false), effect := .summonCard .hand { maxLevel := 4 } none, optional := true, canMiss := true } }, series := ["Captain"] }

/-- 棉花糖（Marshmallon）· 光属性 · 天使族 · 3 星 · 攻 300 / 守 500 · 效果怪兽 · 密码 31305911 · 不会被战斗破坏 · 诱发效果（被攻击的伤害计算后，攻击宣言时是里侧守备表示）

①：这张卡不会被战斗破坏。
②：里侧表示的这张卡被攻击的伤害计算后发动。给与攻击的玩家1000伤害。

Cannot be destroyed by battle. After damage calculation, if this card was attacked, and was face-down at the start of the Damage Step: The attacking player takes 1000 damage. -/
def marshmallon : Card :=
  { name := "棉花糖", kind := .monster { level := 3, atk := 300, dfn := 500, race := .fairy, attr := .light, battleProof := some {}, trigger := some { when := (.clash .after (some false)), effect := .damage 1000 0, cond := .hidden } } }

/-- 机皇兵 神陆一型（Meklord Army of Granel）· 地属性 · 机械族 · 4 星 · 攻 1600 / 守 1200 · 效果怪兽 · 密码 2137678 · 场上每有 1 只 `{ series := some "Meklord" }` 怪兽（这张卡以外）攻击力上升 100 · 诱发效果（通常召唤成功时）

这张卡的攻击力上升这张卡以外的场上表侧表示存在的名字带有「机皇」的怪兽数量×100的数值。这张卡召唤成功时，可以选择对方场上表侧表示存在的1只怪兽，那只怪兽的攻击力直到结束阶段时变成一半。

Gains 100 ATK for each "Meklord" monster on the field, except this card. When this card is Normal Summoned: You can target 1 face-up monster your opponent controls; halve that target's ATK, until the end of this turn. -/
def meklordArmyOfGranel : Card :=
  { name := "机皇兵 神陆一型", kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .machine, attr := .earth, atkPer := some { f := { series := some "Meklord" }, n := 100, myField := true, oppField := true, other := true }, trigger := some { when := (.summoned false), effect := .setStat { who := (.one { side := some .opp }), val := .half }, optional := true, canMiss := true } }, series := ["Meklord", "Meklord Army"] }

/-- 机皇兵 神空一型（Meklord Army of Skiel）· 风属性 · 机械族 · 4 星 · 攻 1200 / 守 1000 · 效果怪兽 · 密码 75733063 · 场上每有 1 只 `{ series := some "Meklord" }` 怪兽（这张卡以外）攻击力上升 200 · 诱发效果（被战斗破坏送去墓地时）

这张卡的攻击力上升这张卡以外的场上表侧表示存在的名字带有「机皇」的怪兽数量×200的数值。这张卡被战斗破坏送去墓地时，可以从自己卡组把1只名字带有「机皇兵」的怪兽特殊召唤。

Gains 200 ATK for each "Meklord" monster on the field, except this card. When this card is destroyed by battle and sent to the GY: You can Special Summon 1 "Meklord Army" monster from your Deck. -/
def meklordArmyOfSkiel : Card :=
  { name := "机皇兵 神空一型", kind := .monster { level := 4, atk := 1200, dfn := 1000, race := .machine, attr := .wind, atkPer := some { f := { series := some "Meklord" }, n := 200, myField := true, oppField := true, other := true }, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { series := some "Meklord Army" } none, optional := true, canMiss := true } }, series := ["Meklord", "Meklord Army"] }

/-- 谜之剑士 LV4（Mystic Swordsman LV4）· 地属性 · 战士族 · 4 星 · 攻 1900 / 守 1600 · 效果怪兽 · 密码 74591968 · 这张卡不能通常召唤，可以盖放 · 诱发效果（攻击的伤害步骤开始时，攻击对象是里侧守备表示的怪兽） · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

当这张卡在通常召唤的场合时，必须里侧守备表示出场。攻击里侧守备表示怪兽的场合，不进行战斗伤害，那只怪兽以里侧守备表示的状态直接破坏。这张卡战斗破坏怪兽的回合的结束阶段，可以把这张卡送去墓地，从手卡·卡组特殊召唤1只「谜之剑士 LV6」

Cannot be Normal Summoned (but can be Normal Set). At the start of the Damage Step, if this card attacked a face-down Defense Position monster: Destroy that monster. During the End Phase, if this card destroyed a monster by battle this turn: You can send this face-up card to the Graveyard; Special Summon 1 "Mystic Swordsman LV6" from your hand or Deck. -/
def mysticSwordsmanLV4 : Card :=
  { name := "谜之剑士 LV4", kind := .monster { level := 4, atk := 1900, dfn := 1600, race := .warrior, attr := .earth, setOnly := true, trigger := some { when := (.clash .start (some true)), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := (.foe [.faceDown] { faceDown := true }) } }, series := ["Mystic Swordsman", "LV"] }

/-- 龙宫之姬（Otohime）· 光属性 · 魔法师族 · 3 星 · 攻 0 / 守 100 · 效果怪兽 · 密码 39751093 · 不能特殊召唤 · 诱发效果（召唤·反转时）

这张卡不能特殊召唤。召唤·反转回合的结束阶段时回到主人的手卡。这张卡召唤·反转时，可以选择对方场上的1只表侧表示的怪兽改变表示形式。

Cannot be Special Summoned. During the End Phase of the turn this card is Normal Summoned or flipped face-up: Return it to the hand. When this card is Normal Summoned or flipped face-up: You can target 1 face-up monster your opponent controls; change that target's battle position. -/
def otohime : Card :=
  { name := "龙宫之姬", kind := .monster { level := 3, atk := 0, dfn := 100, race := .spellcaster, attr := .light, noSpecial := true, spirit := true, trigger := some { when := .summonedOrFlip, effect := .repos false true { atk := true, dfn := true }, optional := true, canMiss := true } } }

/-- 光子剑齿虎（Photon Sabre Tiger）· 光属性 · 兽族 · 3 星 · 攻 2000 / 守 300 · 效果怪兽 · 密码 80495985 · 自己场上没有别的同名怪兽的场合，这张卡攻击力下降 800 · 诱发效果（通常召唤、反转召唤成功时）

这张卡召唤·反转召唤成功时，可以从卡组把1只「光子剑齿虎」加入手卡。自己场上没有这张卡以外的「光子剑齿虎」存在的场合，这张卡的攻击力下降800。

When this card is Normal or Flip Summoned: You can add 1 "Photon Sabre Tiger" from your Deck to your hand. If you do not control another "Photon Sabre Tiger", this card loses 800 ATK. -/
def photonSabreTiger : Card :=
  { name := "光子剑齿虎", kind := .monster { level := 3, atk := 2000, dfn := 300, race := .beast, attr := .light, fluxes := [{ me := true, atkDown := 800, whens := [.count { f := { name := some "光子剑齿虎" }, myField := true, other := true } 0 (some 0)] }], trigger := some { when := (.summoned true), effect := .search { name := some "光子剑齿虎" } false, optional := true, canMiss := true } }, series := ["Photon"] }

/-- 棘之妖精（Prickle Fairy）· 地属性 · 植物族 · 4 星 · 攻 300 / 守 2000 · 效果怪兽 · 密码 91559748 · 对方不能选择这张卡以外的表侧表示的 `{ races := [.insect] }` 怪兽作为攻击对象 · 诱发效果（战斗的伤害步骤结束时，和怪兽战斗）

对方不破坏这张卡，就不能对昆虫族怪兽进行攻击。与这张卡进行战斗的怪兽，在伤害步骤终了时变成守备表示。

Your opponent cannot attack Insect monsters. If this card battled a monster, at the end of the Damage Step: Change that monster to Defense Position. -/
def prickleFairy : Card :=
  { name := "棘之妖精", kind := .monster { level := 4, atk := 300, dfn := 2000, race := .plant, attr := .earth, screen := some (.others { races := [.insect] }), trigger := some { when := (.clash .stop none), effect := .tireFoe, cond := (.foe [.attack, .defense, .faceDown] { faceDown := true }) } } }

/-- 逆卷的炎之精灵（Raging Flame Sprite）· 炎属性 · 炎族 · 3 星 · 攻 100 / 守 200 · 效果怪兽 · 密码 90810762 · 直接攻击 · 诱发效果（直接攻击给与对方战斗伤害时）

这张卡可以直接攻击对方玩家。这张卡直接攻击给与对方基本分战斗伤害时，这张卡的攻击力上升1000。

This card can attack directly. If this card inflicts battle damage to your opponent by a direct attack: It gains 1000 ATK. -/
def ragingFlameSprite : Card :=
  { name := "逆卷的炎之精灵", kind := .monster { level := 3, atk := 100, dfn := 200, race := .pyro, attr := .fire, directAttack := true, trigger := some { when := (.battleDamage true), effect := .grow { n := 1000 } } } }

/-- 幻奏的歌姬 索萝（Solo the Melodious Songstress）· 光属性 · 天使族 · 4 星 · 攻 1600 / 守 1000 · 效果怪兽 · 密码 14763299 · 召唤规则的特殊召唤（只有对方场上有怪兽） · 诱发效果（被战斗破坏送去墓地时）

①：对方场上有怪兽存在，自己场上没有怪兽存在的场合，这张卡可以从手卡特殊召唤。
②：这张卡被战斗破坏送去墓地时才能发动。从卡组把「幻奏的歌姬 索萝」以外的1只「幻奏」怪兽特殊召唤。

If your opponent controls a monster and you control no monsters, you can Special Summon this card (from your hand). When this card is destroyed by battle and sent to the Graveyard: You can Special Summon 1 "Melodious" monster from your Deck, except "Solo the Melodious Songstress". -/
def soloTheMelodiousSongstress : Card :=
  { name := "幻奏的歌姬 索萝", kind := .monster { level := 4, atk := 1600, dfn := 1000, race := .fairy, attr := .light, proc := some { cond := .noMonsters true }, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { series := some "Melodious", except := ["幻奏的歌姬 索萝"] } none, optional := true, canMiss := true } }, series := ["Melodious"] }

/-- 疾行机人 竹马高跷（Speedroid Horse Stilts）· 风属性 · 机械族 · 4 星 · 攻 1100 / 守 1100 · 效果怪兽 · 密码 17328157 · 墓地发动的效果 · 诱发效果（通常召唤成功时）

这个卡名的②的效果1回合只能使用1次。
①：这张卡召唤成功时才能发动。从手卡把1只4星以下的「疾行机人」怪兽特殊召唤。
②：把墓地的这张卡除外才能发动。从卡组把1只风属性怪兽送去墓地。这个效果在这张卡送去墓地的回合不能发动。

When this card is Normal Summoned: You can Special Summon 1 Level 4 or lower "Speedroid" monster from your hand. During your Main Phase, except the turn this card was sent to the GY: You can banish this card from your GY; send 1 WIND monster from your Deck to the GY. You can only use this effect of "Speedroid Horse Stilts" once per turn. -/
def speedroidHorseStilts : Card :=
  { name := "疾行机人 竹马高跷", kind := .monster { level := 4, atk := 1100, dfn := 1100, race := .machine, attr := .wind, graveFx := some { effect := .dump { attrs := [.wind] }, notFresh := true, once := true }, trigger := some { when := (.summoned false), effect := .summonCard .hand { series := some "Speedroid", maxLevel := 4 } none, optional := true, canMiss := true } }, series := ["roid", "Speedroid"] }

/-- 疾行机人 贝陀螺集合体（Speedroid Terrortop）· 风属性 · 机械族 · 3 星 · 攻 1200 / 守 600 · 效果怪兽 · 密码 81275020 · 召唤规则的特殊召唤（自己场上没有怪兽） · 诱发效果（通常召唤、特殊召唤成功时）

这个卡名的②的效果1回合只能使用1次。
①：自己场上没有怪兽存在的场合，这张卡可以从手卡特殊召唤。
②：这张卡召唤·特殊召唤成功时才能发动。从卡组把「疾行机人 贝陀螺集合体」以外的1只「疾行机人」怪兽加入手卡。

If you control no monsters, you can Special Summon this card (from your hand). When this card is Normal or Special Summoned: You can add 1 "Speedroid" monster from your Deck to your hand, except "Speedroid Terrortop". You can only use this effect of "Speedroid Terrortop" once per turn. -/
def speedroidTerrortop : Card :=
  { name := "疾行机人 贝陀螺集合体", kind := .monster { level := 3, atk := 1200, dfn := 600, race := .machine, attr := .wind, proc := some { cond := .noMonsters false }, trigger := some { when := (.spSummoned true false), effect := .search { series := some "Speedroid", except := ["疾行机人 贝陀螺集合体"] } false, optional := true, once := true, canMiss := true } }, series := ["roid", "Speedroid"] }

/-- 玩具骑士（Toy Knight）· 地属性 · 机械族 · 4 星 · 攻 200 / 守 1200 · 效果怪兽 · 密码 1826676 · 不能从卡组特殊召唤、召唤规则的特殊召唤（对方场上的怪兽比自己多） · 诱发效果（通常召唤、特殊召唤成功时）

这张卡不能从卡组特殊召唤。对方场上的怪兽数量比自己场上的怪兽数量多的场合，这张卡可以从手卡特殊召唤。这张卡召唤·特殊召唤成功时，可以从手卡把1只「玩具骑士」特殊召唤。

Cannot be Special Summoned from the Deck. If your opponent controls more monsters than you do, you can Special Summon this card (from your hand). When this card is Normal or Special Summoned: You can Special Summon 1 "Toy Knight" from your hand. -/
def toyKnight : Card :=
  { name := "玩具骑士", kind := .monster { level := 4, atk := 200, dfn := 1200, race := .machine, attr := .earth, noSpDeck := true, proc := some { cond := .oppMore 1 }, trigger := some { when := (.spSummoned true false), effect := .summonCard .hand { name := some "玩具骑士" } none, optional := true, canMiss := true } }, series := ["Toy"] }

/-- 夜蔷薇之骑士（Twilight Rose Knight）· 暗属性 · 战士族 · 3 星 · 攻 1000 / 守 1000 · 调整 · 效果怪兽 · 密码 2986553 · 对方不能选择这张卡以外的表侧表示的 `{ races := [.plant] }` 怪兽作为攻击对象 · 诱发效果（通常召唤成功时）

①：这张卡召唤成功时才能发动。从手卡把1只4星以下的植物族怪兽特殊召唤。
②：只要这张卡在怪兽区域存在，对方不能选择植物族怪兽作为攻击对象。

Monsters your opponent controls cannot target Plant monsters for attacks. When this card is Normal Summoned: You can Special Summon 1 Level 4 or lower Plant monster from your hand. -/
def twilightRoseKnight : Card :=
  { name := "夜蔷薇之骑士", kind := .monster { level := 3, atk := 1000, dfn := 1000, race := .warrior, attr := .dark, screen := some (.others { races := [.plant] }), tuner := true, trigger := some { when := (.summoned false), effect := .summonCard .hand { races := [.plant], maxLevel := 4 } none, optional := true, canMiss := true } }, series := ["Rose"] }

/-- 女武神三女（Valkyrie Dritte）· 光属性 · 天使族 · 4 星 · 攻 1000 / 守 1600 · 效果怪兽 · 密码 3026686 · 这张卡攻击力上升 200 × 对方除外状态的怪兽的数量 · 诱发效果（通常召唤、特殊召唤成功时）

这个卡名的①的效果1回合只能使用1次。
①：这张卡召唤·特殊召唤成功的场合才能发动。从卡组把「女武神三女」以外的1张「女武神」卡加入手卡。
②：这张卡的攻击力上升除外的对方怪兽数量×200。

If this card is Normal or Special Summoned: You can add 1 "Valkyrie" card from your Deck to your hand, except "Valkyrie Dritte". You can only use this effect of "Valkyrie Dritte" once per turn. Gains 200 ATK for each of your opponent's banished monsters. -/
def valkyrieDritte : Card :=
  { name := "女武神三女", kind := .monster { level := 4, atk := 1000, dfn := 1600, race := .fairy, attr := .light, fluxes := [{ me := true, atkUp := 200, per := some { f := {}, oppBanished := true } }], trigger := some { when := (.spSummoned true false), effect := .search { series := some "Valkyrie", sort := .any, except := ["女武神三女"] } false, optional := true, once := true } }, series := ["Valkyrie"] }

/-- 电气眼镜王蛇（Wattcobra）· 光属性 · 雷族 · 4 星 · 攻 1000 / 守 500 · 效果怪兽 · 密码 88205593 · 直接攻击 · 诱发效果（直接攻击给与对方战斗伤害时）

这张卡可以直接攻击对方玩家。这张卡直接攻击给与对方基本分战斗伤害时，从自己卡组把1只名字带有「电气」的怪兽加入手卡。

This card can attack your opponent directly. When this card inflicts Battle Damage to your opponent by a direct attack: Add 1 "Watt" monster from your Deck to your hand. -/
def wattcobra : Card :=
  { name := "电气眼镜王蛇", kind := .monster { level := 4, atk := 1000, dfn := 500, race := .thunder, attr := .light, directAttack := true, trigger := some { when := (.battleDamage true), effect := .search { series := some "Watt" } false } }, series := ["Watt"] }

/-- 电气长颈鹿（Wattgiraffe）· 光属性 · 雷族 · 4 星 · 攻 1200 / 守 100 · 效果怪兽 · 密码 402568 · 直接攻击 · 诱发效果（直接攻击给与对方战斗伤害时）

①：这张卡可以直接攻击。
②：这张卡直接攻击给与对方战斗伤害的场合发动。这个回合，对方不能把魔法·陷阱·怪兽的效果发动。

This card can attack directly. If this card inflicts battle damage to your opponent by a direct attack: Your opponent cannot activate cards or effects until the end of this turn. -/
def wattgiraffe : Card :=
  { name := "电气长颈鹿", kind := .monster { level := 4, atk := 1200, dfn := 100, race := .thunder, attr := .light, directAttack := true, trigger := some { when := (.battleDamage true), effect := .gag false true { spells := true, traps := true, quickPlays := true, counters := true, monsters := true, spellFx := true } } }, series := ["Watt"] }

/-- 电气金毛鼹（Wattmole）· 光属性 · 雷族 · 3 星 · 攻 0 / 守 100 · 效果怪兽 · 密码 32548609 · 两次攻击 · 诱发效果（攻击的伤害步骤开始时，攻击对象是里侧守备表示的怪兽）

这张卡在同1次的战斗阶段中可以作2次攻击。这张卡向里侧守备表示怪兽攻击的场合，可以不进行伤害计算以里侧守备表示的状态把那只怪兽破坏。

This card can attack twice during each Battle Phase. If this card attacks a face-down Defense Position monster, you can destroy that monster immediately with this card's effect without flipping it face-up or applying damage calculation. -/
def wattmole : Card :=
  { name := "电气金毛鼹", kind := .monster { level := 3, atk := 0, dfn := 100, race := .thunder, attr := .light, doubleAttack := true, trigger := some { when := (.clash .start (some true)), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, optional := true, cond := (.foe [.faceDown] { faceDown := true }) } }, series := ["Watt"] }

/-- 辉白龙 暴源翼龙（White Dragon Wyverburster）· 光属性 · 龙族 · 4 星 · 攻 1700 / 守 1800 · 效果怪兽 · 密码 99234526 · 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.dark] }]`，1 回合 1 次） · 诱发效果（从场上送去墓地时）

这张卡不能通常召唤。从自己墓地把1只暗属性怪兽除外的场合才能特殊召唤。这个方法的「辉白龙 暴源翼龙」的特殊召唤1回合只能有1次。
①：这张卡从场上送去墓地的场合才能发动。从卡组把1只「暗黑龙 坍缩星蛇」加入手卡。

Cannot be Normal Summoned/Set. Must be Special Summoned (from your hand) by banishing 1 DARK monster from your GY. You can only Special Summon "White Dragon Wyverburster" once per turn this way. If this card is sent from the field to the GY: You can add 1 "Black Dragon Collapserpent" from your Deck to your hand. -/
def whiteDragonWyverburster : Card :=
  { name := "辉白龙 暴源翼龙", kind := .monster { level := 4, atk := 1700, dfn := 1800, race := .dragon, attr := .light, nomi := true, noSpecial := true, proc := some { cost := .banish [{ attrs := [.dark] }], once := true }, trigger := some { when := .toGrave, effect := .search { name := some "暗黑龙 坍缩星蛇" } false, optional := true } } }

/-- XX-剑士 加尔塞姆（XX-Saber Garsem）· 地属性 · 兽族 · 4 星 · 攻 1400 / 守 400 · 效果怪兽 · 密码 77330185 · 自己场上每有 1 只 `{ series := some "X-Saber" }` 怪兽攻击力上升 200 · 诱发效果（场上被卡的效果破坏送去墓地时）

场上存在的这张卡被卡的效果破坏送去墓地时，从自己卡组把1只名字带有「X-剑士」的怪兽加入手卡。这张卡的攻击力上升自己场上表侧表示存在的名字带有「X-剑士」的怪兽数量×200的数值。

Gains 200 ATK for each "X-Saber" monster you control. If this card on the field is destroyed by card effect and sent to the GY: Add 1 "X-Saber" monster from your Deck to your hand. -/
def xXSaberGarsem : Card :=
  { name := "XX-剑士 加尔塞姆", kind := .monster { level := 4, atk := 1400, dfn := 400, race := .beast, attr := .earth, atkPer := some { f := { series := some "X-Saber" }, n := 200, myField := true }, trigger := some { when := (.destroyed true true), effect := .search { series := some "X-Saber" } false } }, series := ["Saber", "X-Saber", "XX-Saber"] }

/-- 八俣大蛇（Yamata Dragon）· 炎属性 · 龙族 · 7 星 · 攻 2600 / 守 3100 · 效果怪兽 · 密码 76862289 · 不能特殊召唤 · 诱发效果（给与对方战斗伤害时）

这张卡不能特殊召唤。
①：这张卡给与对方战斗伤害的场合发动。自己直到手卡变成5张为止从卡组抽卡。
②：这张卡召唤·反转的回合的结束阶段发动。这张卡回到持有者手卡。

This card cannot be Special Summoned. This card returns to its owner's hand during the End Phase of the turn it is Normal Summoned or flipped face-up. When this card inflicts Battle Damage to your opponent, draw cards until you have 5 cards in your hand. -/
def yamataDragon : Card :=
  { name := "八俣大蛇", kind := .monster { level := 7, atk := 2600, dfn := 3100, race := .dragon, attr := .fire, noSpecial := true, spirit := true, trigger := some { when := (.battleDamage false), effect := .drawTo 5 false } } }

/-- 大和神（Yamato-no-Kami）· 暗属性 · 战士族 · 6 星 · 攻 2200 / 守 1200 · 效果怪兽 · 密码 82841979 · 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ only := some .spirit }]`） · 诱发效果（战斗破坏对方怪兽时）

这张卡不能通常召唤。把自己墓地存在的1只灵魂怪兽从游戏中除外的场合才能特殊召唤。特殊召唤的回合的结束阶段时回到持有者手卡。这张卡战斗破坏对方怪兽的场合，可以把对方场上存在的1张魔法或者陷阱卡破坏。

This card cannot be Normal Summoned or Set. This card cannot be Special Summoned except by removing from play 1 Spirit monster from your Graveyard. This card returns to its owner's hand during the End Phase of the turn it is Special Summoned. If this card destroys an opponent's monster by battle, you can destroy 1 Spell or Trap Card your opponent controls. -/
def yamatoNoKami : Card :=
  { name := "大和神", kind := .monster { level := 6, atk := 2200, dfn := 1200, race := .warrior, attr := .dark, nomi := true, noSpecial := true, proc := some { cost := .banish [{ only := some .spirit }] }, spirit := true, trigger := some { when := (.destroysByBattle false), effect := .destroyCard { monsters := false, side := some .opp }, optional := true } } }

/-- 八汰乌（Yata-Garasu）· 风属性 · 恶魔族 · 2 星 · 攻 200 / 守 100 · 效果怪兽 · 密码 3078576 · 不能特殊召唤 · 诱发效果（给与对方战斗伤害时）

这张卡不能特殊召唤。
①：这张卡给与对方战斗伤害的场合发动。下次的对方抽卡阶段跳过。
②：这张卡召唤·反转的回合的结束阶段发动。这张卡回到手卡。

Cannot be Special Summoned. During the End Phase of the turn this card was Normal Summoned or flipped face-up: Return it to the hand. If this card inflicts battle damage to your opponent: Skip the Draw Phase of their next turn. -/
def yataGarasu : Card :=
  { name := "八汰乌", kind := .monster { level := 2, atk := 200, dfn := 100, race := .fiend, attr := .wind, noSpecial := true, spirit := true, trigger := some { when := (.battleDamage false), effect := .later } } }

/-- 暗黑英雄 尸魔侠（Zombyra the Dark）· 暗属性 · 战士族 · 4 星 · 攻 2100 / 守 500 · 效果怪兽 · 密码 88472456 · 不能直接攻击 · 诱发效果（战斗破坏对方怪兽时）

①：这张卡不能直接攻击。
②：这张卡战斗破坏怪兽的场合发动。这张卡的攻击力下降200。

Cannot attack directly. If this card destroys a monster by battle: This card loses 200 ATK. -/
def zombyraTheDark : Card :=
  { name := "暗黑英雄 尸魔侠", kind := .monster { level := 4, atk := 2100, dfn := 500, race := .warrior, attr := .dark, noDirect := some .always, trigger := some { when := (.destroysByBattle false), effect := .grow { up := false, n := 200 } } } }

/-- 混沌战士（Black Luster Soldier）· 地属性 · 战士族 · 8 星 · 攻 3000 / 守 2500 · 仪式怪兽 · 密码 5405694

「混沌的仪式」降临。

You can Ritual Summon this card with "Black Luster Ritual". -/
def blackLusterSoldier5405694 : Card :=
  { name := "混沌战士", kind := .monster { level := 8, atk := 3000, dfn := 2500, race := .warrior, attr := .earth, plain := true, ritual := true }, series := ["Chaos", "Black Luster Soldier"] }

/-- 查克拉（Chakra）· 暗属性 · 恶魔族 · 7 星 · 攻 2450 / 守 2000 · 仪式怪兽 · 密码 65393205

借由「查克拉的复活」降临。必须从场上或者手札，牺牲奉献等级合计为7个以上的卡。

You can Ritual Summon this card with "Resurrection of Chakra". -/
def chakra : Card :=
  { name := "查克拉", kind := .monster { level := 7, atk := 2450, dfn := 2000, race := .fiend, attr := .dark, plain := true, ritual := true } }

/-- 蟹龟（Crab Turtle）· 水属性 · 水族 · 8 星 · 攻 2550 / 守 2500 · 仪式怪兽 · 密码 91782219

「龟的誓言」降临。必须从场地和手卡把等级直到8以上的卡作为祭品。

This monster can only be Ritual Summoned with the Ritual Spell Card, "Turtle Oath". You must also offer monsters whose total Level Stars equal 8 or more as a Tribute from the field or your hand. -/
def crabTurtle : Card :=
  { name := "蟹龟", kind := .monster { level := 8, atk := 2550, dfn := 2500, race := .aqua, attr := .water, plain := true, ritual := true } }

/-- 骷髅骑手（Dokurorider）· 暗属性 · 不死族 · 6 星 · 攻 1900 / 守 1850 · 仪式怪兽 · 密码 99721536

使用「骷髅骑手的复活」特殊召唤。

You can Ritual Summon this card with "Revival of Dokurorider". -/
def dokurorider : Card :=
  { name := "骷髅骑手", kind := .monster { level := 6, atk := 1900, dfn := 1850, race := .zombie, attr := .dark, plain := true, ritual := true }, series := ["Rider"] }

/-- 恶魔镜（Fiend's Mirror）· 暗属性 · 恶魔族 · 6 星 · 攻 2100 / 守 1800 · 仪式怪兽 · 密码 31890399

「恶魔镜的仪式」降临。

You can Ritual Summon this card with "Beastly Mirror Ritual". -/
def fiendsMirror : Card :=
  { name := "恶魔镜", kind := .monster { level := 6, atk := 2100, dfn := 1800, race := .fiend, attr := .dark, plain := true, ritual := true } }

/-- 要塞鲸（Fortress Whale）· 水属性 · 鱼族 · 7 星 · 攻 2350 / 守 2150 · 仪式怪兽 · 密码 62337487

借由「要塞鲸的誓言」降临。必须从场上或者手札，牺牲奉献等级合计为7个以上的卡。

You can Ritual Summon this card with "Fortress Whale's Oath". -/
def fortressWhale : Card :=
  { name := "要塞鲸", kind := .monster { level := 7, atk := 2350, dfn := 2150, race := .fish, attr := .water, plain := true, ritual := true }, series := ["Fortress Whale"] }

/-- 伽玛剑（Garma Sword）· 暗属性 · 战士族 · 7 星 · 攻 2550 / 守 2150 · 仪式怪兽 · 密码 90844184

「伽玛剑的誓言」降临。

This monster can only be Ritual Summoned with the Ritual Spell Card, "Garma Sword Oath". -/
def garmaSword : Card :=
  { name := "伽玛剑", kind := .monster { level := 7, atk := 2550, dfn := 2150, race := .warrior, attr := .dark, plain := true, ritual := true } }

/-- 饥饿的汉堡（Hungry Burger）· 暗属性 · 战士族 · 6 星 · 攻 2000 / 守 1850 · 仪式怪兽 · 密码 30243636

「汉堡的食谱」降临

You can Ritual Summon this card with "Hamburger Recipe". -/
def hungryBurger : Card :=
  { name := "饥饿的汉堡", kind := .monster { level := 6, atk := 2000, dfn := 1850, race := .warrior, attr := .dark, plain := true, ritual := true } }

/-- 标枪甲虫（Javelin Beetle）· 地属性 · 昆虫族 · 8 星 · 攻 2450 / 守 2550 · 仪式怪兽 · 密码 26932788

借由「标枪甲虫的契约」降临。必须从场上或者手札，牺牲奉献等级合计为8个以上的卡。

This card can only be Ritual Summoned with the Ritual Spell Card, "Javelin Beetle Pact". -/
def javelinBeetle : Card :=
  { name := "标枪甲虫", kind := .monster { level := 8, atk := 2450, dfn := 2550, race := .insect, attr := .earth, plain := true, ritual := true } }

/-- 黑混沌之魔术师（Magician of Black Chaos）· 暗属性 · 魔法师族 · 8 星 · 攻 2800 / 守 2600 · 仪式怪兽 · 密码 30208479

「混沌-黑魔术的仪式」降临

You can Ritual Summon this card with "Black Magic Ritual". -/
def magicianOfBlackChaos : Card :=
  { name := "黑混沌之魔术师", kind := .monster { level := 8, atk := 2800, dfn := 2600, race := .spellcaster, attr := .dark, plain := true, ritual := true }, series := ["Chaos"] }

/-- 舞蹈战士（Performance of Sword）· 地属性 · 战士族 · 6 星 · 攻 1950 / 守 1850 · 仪式怪兽 · 密码 4849037

「诱发之舞」降临。必须从场地和手卡把等级直到6以上的卡作为祭品。

You can Ritual Summon this card with "Commencement Dance". -/
def performanceOfSword : Card :=
  { name := "舞蹈战士", kind := .monster { level := 6, atk := 1950, dfn := 1850, race := .warrior, attr := .earth, plain := true, ritual := true } }

/-- 法理守护者（Skull Guardian）· 光属性 · 战士族 · 7 星 · 攻 2050 / 守 2500 · 仪式怪兽 · 密码 3627449

借由「法理的祈祷」降临。必须从场上或者手札，牺牲奉献等级合计为7个以上的卡。

This monster can only be Ritual Summoned with the Ritual Spell Card, "Novox's Prayer". You must also offer monsters whose total Level Stars equal 7 or more as a Tribute from the field or your hand. -/
def skullGuardian : Card :=
  { name := "法理守护者", kind := .monster { level := 7, atk := 2050, dfn := 2500, race := .warrior, attr := .light, plain := true, ritual := true }, series := ["Guardian", "Skull Guardian"] }

/-- 超级战狮（Super War-Lion）· 地属性 · 兽族 · 7 星 · 攻 2300 / 守 2100 · 仪式怪兽 · 密码 33951077

「狮子的仪式」降临。

You can Ritual Summon this card with "War-Lion Ritual". -/
def superWarLion : Card :=
  { name := "超级战狮", kind := .monster { level := 7, atk := 2300, dfn := 2100, race := .beast, attr := .earth, plain := true, ritual := true } }

/-- 假面魔兽 鬼面修道士（The Masked Beast）· 暗属性 · 恶魔族 · 8 星 · 攻 3200 / 守 1800 · 仪式怪兽 · 密码 49064413

「假面魔兽的仪式」降临。

You can Ritual Summon this card with "Curse of the Masked Beast". -/
def theMaskedBeast : Card :=
  { name := "假面魔兽 鬼面修道士", kind := .monster { level := 8, atk := 3200, dfn := 1800, race := .fiend, attr := .dark, plain := true, ritual := true }, series := ["Mask"] }

/-- 杰拉（Zera the Mant）· 暗属性 · 恶魔族 · 8 星 · 攻 2800 / 守 2300 · 仪式怪兽 · 密码 69123138

「杰拉的仪式」降临。

You can Ritual Summon this card with "Zera Ritual". -/
def zeraTheMant : Card :=
  { name := "杰拉", kind := .monster { level := 8, atk := 2800, dfn := 2300, race := .fiend, attr := .dark, plain := true, ritual := true }, series := ["Zera"] }

/-! ## 额外卡组的怪兽 -/

/-- 无之毕竟（Allvain the Essence of Vanity）· 暗属性 · 天使族 · 2 星 · 攻 0 / 守 2100 · 融合怪兽 · 调整 · 密码 3544583

通常怪兽×2

2 Normal Monsters -/
def allvainTheEssenceOfVanity : Card :=
  { name := "无之毕竟", kind := .monster { level := 2, atk := 0, dfn := 2100, race := .fairy, attr := .dark, plain := true, tuner := true, extra := some (.fusion [{ normal := true }, { normal := true }]) } }

/-- 水精龙（Aqua Dragon）· 水属性 · 海龙族 · 6 星 · 攻 2250 / 守 1900 · 融合怪兽 · 密码 86164529

「妖精龙」＋「海原的女战士」＋「区域吞噬者」

"Fairy Dragon" + "Amazon of the Seas" + "Zone Eater" -/
def aquaDragon : Card :=
  { name := "水精龙", kind := .monster { level := 6, atk := 2250, dfn := 1900, race := .seaSerpent, attr := .water, plain := true, extra := some (.fusion [{ name := some "妖精龙" }, { name := some "海原的女战士" }, { name := some "区域吞噬者" }]) } }

/-- 巴洛克斯（Barox）· 暗属性 · 恶魔族 · 5 星 · 攻 1380 / 守 1530 · 融合怪兽 · 密码 6840573

「杀人熊猫」＋「石像怪」

"Frenzied Panda" + "Ryu-Kishin" -/
def barox : Card :=
  { name := "巴洛克斯", kind := .monster { level := 5, atk := 1380, dfn := 1530, race := .fiend, attr := .dark, plain := true, extra := some (.fusion [{ name := some "杀人熊猫" }, { name := some "石像怪" }]) }, series := ["PaniK's monsters"] }

/-- 恶魔箱（Bickuribox）· 暗属性 · 恶魔族 · 7 星 · 攻 2300 / 守 2000 · 融合怪兽 · 密码 25655502

「杀人小丑」＋「梦幻小丑」

"Crass Clown" + "Dream Clown" -/
def bickuribox : Card :=
  { name := "恶魔箱", kind := .monster { level := 7, atk := 2300, dfn := 2000, race := .fiend, attr := .dark, plain := true, extra := some (.fusion [{ name := some "杀人小丑" }, { name := some "梦幻小丑" }]) } }

/-- 青眼究极龙（Blue-Eyes Ultimate Dragon）· 光属性 · 龙族 · 12 星 · 攻 4500 / 守 3800 · 融合怪兽 · 密码 23995346

「青眼白龙」＋「青眼白龙」＋「青眼白龙」

"Blue-Eyes White Dragon" + "Blue-Eyes White Dragon" + "Blue-Eyes White Dragon" -/
def blueEyesUltimateDragon : Card :=
  { name := "青眼究极龙", kind := .monster { level := 12, atk := 4500, dfn := 3800, race := .dragon, attr := .light, plain := true, extra := some (.fusion [{ name := some "青眼白龙" }, { name := some "青眼白龙" }, { name := some "青眼白龙" }]) }, series := ["-Eyes Dragon", "Blue-Eyes"] }

/-- 腕龙（Bracchio-raidus）· 水属性 · 恐龙族 · 6 星 · 攻 2200 / 守 2000 · 融合怪兽 · 密码 16507828

「双头恐龙王」＋「贪尸龙」

"Two-Headed King Rex" + "Crawling Dragon #2" -/
def bracchioRaidus : Card :=
  { name := "腕龙", kind := .monster { level := 6, atk := 2200, dfn := 2000, race := .dinosaur, attr := .water, plain := true, extra := some (.fusion [{ name := some "双头恐龙王" }, { name := some "贪尸龙" }]) } }

/-- 炎之骑士 基拉（Charubin the Fire Knight）· 炎属性 · 炎族 · 3 星 · 攻 1100 / 守 800 · 融合怪兽 · 密码 37421579

「怪兽蛋」＋「史汀」

"Monster Egg" + "Hinotama Soul" -/
def charubinTheFireKnight : Card :=
  { name := "炎之骑士 基拉", kind := .monster { level := 3, atk := 1100, dfn := 800, race := .pyro, attr := .fire, plain := true, extra := some (.fusion [{ name := some "怪兽蛋" }, { name := some "史汀" }]) } }

/-- 红阳鸟（Crimson Sunbird）· 炎属性 · 鸟兽族 · 6 星 · 攻 2300 / 守 1800 · 融合怪兽 · 密码 46696593

「圣鸟」＋「天空猎手」

"Faith Bird" + "Skull Red Bird" -/
def crimsonSunbird : Card :=
  { name := "红阳鸟", kind := .monster { level := 6, atk := 2300, dfn := 1800, race := .wingedBeast, attr := .fire, plain := true, extra := some (.fusion [{ name := some "圣鸟" }, { name := some "天空猎手" }]) } }

/-- 电子终结龙（Cyber End Dragon）· 光属性 · 机械族 · 10 星 · 攻 4000 / 守 2800 · 融合怪兽 · 效果怪兽 · 密码 1546123 · 贯穿

「电子龙」＋「电子龙」＋「电子龙」
这张卡的融合召唤不用上记的卡不能进行。
①：这张卡向守备表示怪兽攻击的场合，给与对方为攻击力超过那个守备力的数值的战斗伤害。

"Cyber Dragon" + "Cyber Dragon" + "Cyber Dragon"
A Fusion Summon of this card can only be done with the above Fusion Materials. If this card attacks a Defense Position monster, inflict piercing battle damage. -/
def cyberEndDragon : Card :=
  { name := "电子终结龙", kind := .monster { level := 10, atk := 4000, dfn := 2800, race := .machine, attr := .light, piercing := true, extra := some (.fusion [{ name := some "电子龙" }, { name := some "电子龙" }, { name := some "电子龙" }]) }, series := ["Cyber"] }

/-- 电子双生龙（Cyber Twin Dragon）· 光属性 · 机械族 · 8 星 · 攻 2800 / 守 2100 · 融合怪兽 · 效果怪兽 · 密码 74157028 · 两次攻击

「电子龙」＋「电子龙」
这张卡的融合召唤不用上记的卡不能进行。
①：这张卡在同1次的战斗阶段中可以作2次攻击。

"Cyber Dragon" + "Cyber Dragon"
A Fusion Summon of this card can only be done with the above Fusion Materials. This card can make a second attack during each Battle Phase. -/
def cyberTwinDragon : Card :=
  { name := "电子双生龙", kind := .monster { level := 8, atk := 2800, dfn := 2100, race := .machine, attr := .light, doubleAttack := true, extra := some (.fusion [{ name := some "电子龙" }, { name := some "电子龙" }]) }, series := ["Cyber"] }

/-- 三死青蛙（D.3.S. Frog）· 水属性 · 水族 · 8 星 · 攻 2500 / 守 2000 · 融合怪兽 · 效果怪兽 · 密码 9910360 · 自己墓地每有 1 只 `{ name := some "黄泉青蛙" }` 怪兽攻击力上升 500

「死亡青蛙」＋「死亡青蛙」＋「死亡青蛙」
这只怪兽融合召唤只能使用上述的卡进行。这张卡的攻击力上升自己墓地存在的「黄泉青蛙」的数量×500的数值。

"Des Frog" + "Des Frog" + "Des Frog"
A Fusion Summon of this card can only be conducted with the above Fusion Material Monsters. This card gains 500 ATK for each "Treeborn Frog" in your Graveyard. -/
def d3SFrog : Card :=
  { name := "三死青蛙", kind := .monster { level := 8, atk := 2500, dfn := 2000, race := .aqua, attr := .water, atkPer := some { f := { name := some "黄泉青蛙" }, n := 500, myGrave := true }, extra := some (.fusion [{ name := some "死亡青蛙" }, { name := some "死亡青蛙" }, { name := some "死亡青蛙" }]) }, series := ["Frog"] }

/-- 黑炎之骑士（Dark Flare Knight）· 暗属性 · 战士族 · 6 星 · 攻 2200 / 守 800 · 融合怪兽 · 效果怪兽 · 密码 13722870 · 这张卡进行的战斗中自己不受战斗伤害 · 诱发效果（被战斗破坏送去墓地时）

「黑魔术师」＋「炎之剑士」
①：这张卡的战斗发生的对自己的战斗伤害变成0。
②：这张卡被战斗破坏送去墓地的场合发动。从手卡·卡组把1只「幻影之骑士」特殊召唤。

"Dark Magician" + "Flame Swordsman"
You take no Battle Damage from battles involving this card. When this card is destroyed by battle and sent to the Graveyard: Special Summon 1 "Mirage Knight" from your hand or Deck. -/
def darkFlareKnight : Card :=
  { name := "黑炎之骑士", kind := .monster { level := 6, atk := 2200, dfn := 800, race := .warrior, attr := .dark, noBattleDamage := true, trigger := some { when := .battleDestroyed, effect := .summonCard .handOrDeck { name := some "幻影之骑士" } none }, extra := some (.fusion [{ name := some "黑魔术师" }, { name := some "炎之剑士" }]) }, series := ["Flame Swordsman"] }

/-- 暗黑火炎龙（Darkfire Dragon）· 暗属性 · 龙族 · 4 星 · 攻 1500 / 守 1250 · 融合怪兽 · 密码 17881964

「火炎草」＋「小龙」

"Firegrass" + "Petit Dragon" -/
def darkfireDragon : Card :=
  { name := "暗黑火炎龙", kind := .monster { level := 4, atk := 1500, dfn := 1250, race := .dragon, attr := .dark, plain := true, extra := some (.fusion [{ name := some "火炎草" }, { name := some "小龙" }]) } }

/-- 深海的潜鲛（Deepsea Shark）· 水属性 · 鱼族 · 5 星 · 攻 1900 / 守 1600 · 融合怪兽 · 密码 28593363

「神鱼」＋「舌鱼」

"Bottom Dweller" + "Tongyo" -/
def deepseaShark : Card :=
  { name := "深海的潜鲛", kind := .monster { level := 5, atk := 1900, dfn := 1600, race := .fish, attr := .water, plain := true, extra := some (.fusion [{ name := some "神鱼" }, { name := some "舌鱼" }]) } }

/-- 究极龙骑士（Dragon Master Knight）· 光属性 · 龙族 · 12 星 · 攻 5000 / 守 5000 · 融合怪兽 · 效果怪兽 · 密码 62873545 · 只能融合召唤、自己场上每有 1 只 `{ races := [.dragon] }` 怪兽（这张卡以外）攻击力上升 500

「混沌战士」＋「青眼究极龙」
这张卡不用融合召唤不能特殊召唤。
①：这张卡的攻击力上升自己场上的其他的龙族怪兽数量×500。

"Black Luster Soldier" + "Blue-Eyes Ultimate Dragon"
Must be Fusion Summoned. This card gains 500 ATK for each Dragon monster you control, except this card. -/
def dragonMasterKnight : Card :=
  { name := "究极龙骑士", kind := .monster { level := 12, atk := 5000, dfn := 5000, race := .dragon, attr := .light, noSpecial := true, atkPer := some { f := { races := [.dragon] }, n := 500, myField := true, other := true }, extra := some (.fusion [{ name := some "混沌战士" }, { name := some "青眼究极龙" }]) } }

/-- 魔装骑士 德拉格尼斯（Dragoness the Wicked Knight）· 风属性 · 战士族 · 3 星 · 攻 1200 / 守 900 · 融合怪兽 · 密码 70681994

「铠甲剑尾战士」＋「独眼盾龙」

"Armaill" + "One-Eyed Shield Dragon" -/
def dragonessTheWickedKnight : Card :=
  { name := "魔装骑士 德拉格尼斯", kind := .monster { level := 3, atk := 1200, dfn := 900, race := .warrior, attr := .wind, plain := true, extra := some (.fusion [{ name := some "铠甲剑尾战士" }, { name := some "独眼盾龙" }]) } }

/-- 元素英雄 幽冥女郎（Elemental HERO Escuridao）· 暗属性 · 战士族 · 8 星 · 攻 2500 / 守 2000 · 融合怪兽 · 效果怪兽 · 密码 33574806 · 只能融合召唤、自己墓地每有 1 只 `{ series := some "Elemental HERO" }` 怪兽攻击力上升 100

名字带有「元素英雄」的怪兽＋暗属性怪兽
这张卡不用融合召唤不能特殊召唤。这张卡的攻击力上升自己墓地存在的名字带有「元素英雄」的怪兽数量×100的数值。

1 "Elemental HERO" monster + 1 DARK monster
Must be Fusion Summoned. Gains 100 ATK for each "Elemental HERO" monster in your GY. -/
def elementalHEROEscuridao : Card :=
  { name := "元素英雄 幽冥女郎", kind := .monster { level := 8, atk := 2500, dfn := 2000, race := .warrior, attr := .dark, noSpecial := true, atkPer := some { f := { series := some "Elemental HERO" }, n := 100, myGrave := true }, extra := some (.fusion [{ series := some "Elemental HERO" }, { attrs := [.dark] }]) }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 火焰翼侠（Elemental HERO Flame Wingman）· 风属性 · 战士族 · 6 星 · 攻 2100 / 守 1200 · 融合怪兽 · 效果怪兽 · 密码 35809262 · 只能融合召唤 · 诱发效果（战斗破坏对方怪兽送去墓地时）

「元素英雄 羽翼侠」＋「元素英雄 爆热女郎」
这张卡不用融合召唤不能特殊召唤。
①：这张卡战斗破坏怪兽送去墓地的场合发动。给与对方那只怪兽的原本攻击力数值的伤害。

"Elemental HERO Avian" + "Elemental HERO Burstinatrix"
Must be Fusion Summoned. When this card destroys a monster by battle and sends it to the GY: Inflict damage to your opponent equal to the ATK of the destroyed monster in the GY. -/
def elementalHEROFlameWingman : Card :=
  { name := "元素英雄 火焰翼侠", kind := .monster { level := 6, atk := 2100, dfn := 1200, race := .warrior, attr := .wind, noSpecial := true, trigger := some { when := (.destroysByBattle true), effect := .foe (.atk false) false }, extra := some (.fusion [{ name := some "元素英雄 羽翼侠" }, { name := some "元素英雄 爆热女郎" }]) }, series := ["Elemental HERO", "HERO", "Wingman"] }

/-- 元素英雄 大地侠（Elemental HERO Gaia）· 地属性 · 战士族 · 6 星 · 攻 2200 / 守 2600 · 融合怪兽 · 效果怪兽 · 密码 16304628 · 只能融合召唤 · 诱发效果（融合召唤成功时）

「元素英雄」怪兽＋地属性怪兽
这张卡不用融合召唤不能特殊召唤。
①：这张卡融合召唤成功的场合，以对方场上1只表侧表示怪兽为对象发动。直到回合结束时，那只怪兽的攻击力变成一半，这张卡的攻击力上升那个数值。

1 "Elemental HERO" monster + 1 EARTH monster
Must be Fusion Summoned. If this card is Fusion Summoned: Target 1 face-up monster your opponent controls; until the end of this turn, its ATK is halved, and if it is, this card gains that lost ATK. -/
def elementalHEROGaia : Card :=
  { name := "元素英雄 大地侠", kind := .monster { level := 6, atk := 2200, dfn := 2600, race := .warrior, attr := .earth, noSpecial := true, trigger := some { when := (.summonedBy .fusion), effect := .setStat { who := (.one { side := some .opp }), val := .half, gain := true } }, extra := some (.fusion [{ series := some "Elemental HERO" }, { attrs := [.earth] }]) }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 大龙卷侠（Elemental HERO Great Tornado）· 风属性 · 战士族 · 8 星 · 攻 2800 / 守 2200 · 融合怪兽 · 效果怪兽 · 密码 3642509 · 只能融合召唤 · 诱发效果（融合召唤成功时）

「元素英雄」怪兽＋风属性怪兽
这张卡不用融合召唤不能特殊召唤。
①：这张卡融合召唤成功的场合发动。对方场上的全部怪兽的攻击力·守备力变成一半。

1 "Elemental HERO" monster + 1 WIND monster
Must be Fusion Summoned and cannot be Special Summoned by other ways. If this card is Fusion Summoned: Halve the ATK and DEF of all face-up monsters your opponent currently controls. -/
def elementalHEROGreatTornado : Card :=
  { name := "元素英雄 大龙卷侠", kind := .monster { level := 8, atk := 2800, dfn := 2200, race := .warrior, attr := .wind, noSpecial := true, trigger := some { when := (.summonedBy .fusion), effect := .setStat { who := (.all false true {} false), val := .half, dfn := true } }, extra := some (.fusion [{ series := some "Elemental HERO" }, { attrs := [.wind] }]) }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 爆裂火焰侠（Elemental HERO Inferno）· 炎属性 · 炎族 · 8 星 · 攻 2300 / 守 1600 · 融合怪兽 · 效果怪兽 · 密码 68745629 · 只能融合召唤、这张卡和水属性的表侧表示怪兽战斗的场合，伤害步骤内攻击力上升 1000

「元素英雄 炽热侠」＋「元素英雄 火焰女郎」
这只怪兽不能作融合召唤以外的特殊召唤。和水属性怪兽战斗的场合，伤害步骤内这只怪兽的攻击力上升1000。

"Elemental HERO Heat" + "Elemental HERO Lady Heat"
Must be Fusion Summoned and cannot be Special Summoned by other ways. If this card battles a WATER monster, this card gains 1000 ATK during the Damage Step only. -/
def elementalHEROInferno : Card :=
  { name := "元素英雄 爆裂火焰侠", kind := .monster { level := 8, atk := 2300, dfn := 1600, race := .pyro, attr := .fire, noSpecial := true, inBattle := [{ when := (.battlesAttr [.water]), atkUp := 1000 }], extra := some (.fusion [{ name := some "元素英雄 炽热侠" }, { name := some "元素英雄 火焰女郎" }]) }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 水手侠（Elemental HERO Mariner）· 水属性 · 战士族 · 5 星 · 攻 1400 / 守 1000 · 融合怪兽 · 效果怪兽 · 密码 14225239 · 只能融合召唤、自己的魔法与陷阱区有盖放的卡存在的场合，这张卡可以直接攻击

「元素英雄 水泡侠」＋「元素英雄 羽翼侠」
这只怪兽不用融合召唤不能特殊召唤。自己的魔法与陷阱卡区域有卡盖放的场合，这张卡可以直接攻击对方玩家。

"Elemental HERO Bubbleman" + "Elemental HERO Avian"
Must be Fusion Summoned. While you have any Set card(s) in your Spell & Trap Zone, this card can attack your opponent directly. -/
def elementalHEROMariner : Card :=
  { name := "元素英雄 水手侠", kind := .monster { level := 5, atk := 1400, dfn := 1000, race := .warrior, attr := .water, noSpecial := true, directIf := some (.ownSet), extra := some (.fusion [{ name := some "元素英雄 水泡侠" }, { name := some "元素英雄 羽翼侠" }]) }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 泥球侠（Elemental HERO Mudballman）· 地属性 · 战士族 · 6 星 · 攻 1900 / 守 3000 · 融合怪兽 · 效果怪兽 · 密码 52031567 · 只能融合召唤

「元素英雄 水泡侠」＋「元素英雄 黏土侠」
这只怪兽不能作融合召唤以外的特殊召唤。

"Elemental HERO Bubbleman" + "Elemental HERO Clayman"
Must be Fusion Summoned and cannot be Special Summoned by other ways. -/
def elementalHEROMudballman : Card :=
  { name := "元素英雄 泥球侠", kind := .monster { level := 6, atk := 1900, dfn := 3000, race := .warrior, attr := .earth, noSpecial := true, extra := some (.fusion [{ name := some "元素英雄 水泡侠" }, { name := some "元素英雄 黏土侠" }]) }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 新星主（Elemental HERO Nova Master）· 炎属性 · 战士族 · 8 星 · 攻 2600 / 守 2100 · 融合怪兽 · 效果怪兽 · 密码 1945387 · 只能融合召唤 · 诱发效果（战斗破坏对方怪兽时）

「元素英雄」怪兽＋炎属性怪兽
这张卡不用融合召唤不能特殊召唤。
①：这张卡战斗破坏对方怪兽的场合发动。自己从卡组抽1张。

1 "Elemental HERO" monster + 1 FIRE monster
Must be Fusion Summoned. If this card destroys an opponent's monster by battle: Draw 1 card. -/
def elementalHERONovaMaster : Card :=
  { name := "元素英雄 新星主", kind := .monster { level := 8, atk := 2600, dfn := 2100, race := .warrior, attr := .fire, noSpecial := true, trigger := some { when := (.destroysByBattle false), effect := .draw 1 }, extra := some (.fusion [{ series := some "Elemental HERO" }, { attrs := [.fire] }]) }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 凤凰人（Elemental HERO Phoenix Enforcer）· 炎属性 · 战士族 · 6 星 · 攻 2100 / 守 1200 · 融合怪兽 · 效果怪兽 · 密码 41436536 · 只能融合召唤、不会被战斗破坏

「元素英雄 羽翼侠」＋「元素英雄 爆热女郎」
这只怪兽不能作融合召唤以外的特殊召唤。这张卡不会被战斗破坏。

"Elemental HERO Avian" + "Elemental HERO Burstinatrix"
Must be Fusion Summoned and cannot be Special Summoned by other ways. This card cannot be destroyed by battle. -/
def elementalHEROPhoenixEnforcer : Card :=
  { name := "元素英雄 凤凰人", kind := .monster { level := 6, atk := 2100, dfn := 1200, race := .warrior, attr := .fire, noSpecial := true, battleProof := some {}, extra := some (.fusion [{ name := some "元素英雄 羽翼侠" }, { name := some "元素英雄 爆热女郎" }]) }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 电离钳侠（Elemental HERO Plasma Vice）· 地属性 · 战士族 · 8 星 · 攻 2600 / 守 2300 · 融合怪兽 · 效果怪兽 · 密码 60493189 · 只能融合召唤、贯穿 · 起动效果

「元素英雄 电光侠」＋「元素英雄 金刃侠」
这只怪兽不能作融合召唤以外的特殊召唤。这张卡攻击守备表示怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。可以丢弃1张手卡把对方场上1只攻击表示怪兽破坏。

"Elemental HERO Sparkman" + "Elemental HERO Bladedge"
Must be Fusion Summoned. If this card attacks a Defense Position monster, inflict piercing battle damage. You can discard 1 card, then target 1 Attack Position monster your opponent controls; destroy that target. -/
def elementalHEROPlasmaVice : Card :=
  { name := "元素英雄 电离钳侠", kind := .monster { level := 8, atk := 2600, dfn := 2300, race := .warrior, attr := .earth, noSpecial := true, piercing := true, ignition := some { effect := .trig (.destroyMonster { side := some .opp, defense := some false }), cost := .discard 1 { sort := .any } }, extra := some (.fusion [{ name := some "元素英雄 电光侠" }, { name := some "元素英雄 金刃侠" }]) }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 闪光火焰翼侠（Elemental HERO Shining Flare Wingman）· 光属性 · 战士族 · 8 星 · 攻 2500 / 守 2100 · 融合怪兽 · 效果怪兽 · 密码 25366484 · 只能融合召唤、自己墓地的 `{ series := some "Elemental HERO", sort := .any }` 卡每有 1 张攻击力上升 300 · 诱发效果（战斗破坏对方怪兽送去墓地时）

「元素英雄 火焰翼侠」＋「元素英雄 电光侠」
这张卡不用融合召唤不能特殊召唤。
①：这张卡的攻击力上升自己墓地的「元素英雄」卡数量×300。
②：这张卡战斗破坏怪兽送去墓地的场合发动。给与对方那只怪兽的原本攻击力数值的伤害。

"Elemental HERO Flame Wingman" + "Elemental HERO Sparkman"
Must be Fusion Summoned. Gains 300 ATK for each "Elemental HERO" card in your GY. If this card destroys a monster by battle and sends it to the GY: Inflict damage to your opponent equal to that monster's original ATK in the GY. -/
def elementalHEROShiningFlareWingman : Card :=
  { name := "元素英雄 闪光火焰翼侠", kind := .monster { level := 8, atk := 2500, dfn := 2100, race := .warrior, attr := .light, noSpecial := true, atkPer := some { f := { series := some "Elemental HERO", sort := .any }, n := 300, myGrave := true }, trigger := some { when := (.destroysByBattle true), effect := .foe (.atk false) false }, extra := some (.fusion [{ name := some "元素英雄 火焰翼侠" }, { name := some "元素英雄 电光侠" }]) }, series := ["Elemental HERO", "HERO", "Wingman"] }

/-- 元素英雄 闪光凤凰人（Elemental HERO Shining Phoenix Enforcer）· 炎属性 · 战士族 · 8 星 · 攻 2500 / 守 2100 · 融合怪兽 · 效果怪兽 · 密码 88820235 · 只能融合召唤、自己墓地的 `{ series := some "Elemental HERO", sort := .any }` 卡每有 1 张攻击力上升 300、不会被战斗破坏

「元素英雄 凤凰人」＋「元素英雄 电光侠」
这只怪兽不能作融合召唤以外的特殊召唤。自己墓地每有1张名字带有「元素英雄」的卡，这张卡的攻击力上升300。这张卡不会被战斗破坏。

"Elemental HERO Phoenix Enforcer" + "Elemental HERO Sparkman"
Must be Fusion Summoned and cannot be Special Summoned by other ways. This card gains 300 ATK for each "Elemental HERO" card in your Graveyard. This card cannot be destroyed by battle. -/
def elementalHEROShiningPhoenixEnforcer : Card :=
  { name := "元素英雄 闪光凤凰人", kind := .monster { level := 8, atk := 2500, dfn := 2100, race := .warrior, attr := .fire, noSpecial := true, atkPer := some { f := { series := some "Elemental HERO", sort := .any }, n := 300, myGrave := true }, battleProof := some {}, extra := some (.fusion [{ name := some "元素英雄 凤凰人" }, { name := some "元素英雄 电光侠" }]) }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 蒸汽医治者（Elemental HERO Steam Healer）· 水属性 · 战士族 · 5 星 · 攻 1800 / 守 1000 · 融合怪兽 · 效果怪兽 · 密码 81197327 · 只能融合召唤 · 诱发效果（战斗破坏对方怪兽送去墓地时）

「元素英雄 爆热女郎」＋「元素英雄 水泡侠」
这张卡不用融合召唤不能特殊召唤。这张卡战斗破坏怪兽送去墓地时，自己基本分回复破坏的怪兽的原本攻击力的数值。

"Elemental HERO Burstinatrix" + "Elemental HERO Bubbleman"
Must be Fusion Summoned. If this card destroys a monster by battle and sends it to the GY: Gain LP equal to that monster's original ATK in the GY. -/
def elementalHEROSteamHealer : Card :=
  { name := "元素英雄 蒸汽医治者", kind := .monster { level := 5, atk := 1800, dfn := 1000, race := .warrior, attr := .water, noSpecial := true, trigger := some { when := (.destroysByBattle true), effect := .foe (.atk false) true }, extra := some (.fusion [{ name := some "元素英雄 爆热女郎" }, { name := some "元素英雄 水泡侠" }]) }, series := ["Elemental HERO", "HERO"] }

/-- 元素英雄 荒野翼侠（Elemental HERO Wild Wingman）· 地属性 · 战士族 · 8 星 · 攻 1900 / 守 2300 · 融合怪兽 · 效果怪兽 · 密码 55615891 · 只能融合召唤 · 起动效果

「元素英雄 荒野侠」＋「元素英雄 羽翼侠」
这只怪兽不能作融合召唤以外的特殊召唤。可以丢弃1张手卡，把场上的1张魔法·陷阱卡破坏。

"Elemental HERO Wildheart" + "Elemental HERO Avian"
Must be Fusion Summoned. You can discard 1 card, then target 1 Spell/Trap on the field; destroy that target. -/
def elementalHEROWildWingman : Card :=
  { name := "元素英雄 荒野翼侠", kind := .monster { level := 8, atk := 1900, dfn := 2300, race := .warrior, attr := .earth, noSpecial := true, ignition := some { effect := .trig (.destroySpellTrap), cost := .discard 1 { sort := .any } }, extra := some (.fusion [{ name := some "元素英雄 荒野侠" }, { name := some "元素英雄 羽翼侠" }]) }, series := ["Elemental HERO", "HERO", "Wingman"] }

/-- 下达裁决的女帝（Empress Judge）· 地属性 · 战士族 · 6 星 · 攻 2100 / 守 1700 · 融合怪兽 · 密码 15237615

「女王的影武者」＋「响女」

"Queen's Double" + "Hibikime" -/
def empressJudge : Card :=
  { name := "下达裁决的女帝", kind := .monster { level := 6, atk := 2100, dfn := 1700, race := .warrior, attr := .earth, plain := true, extra := some (.fusion [{ name := some "女王的影武者" }, { name := some "响女" }]) }, series := ["Recolored counterpart"] }

/-- 火焰幽灵（Flame Ghost）· 暗属性 · 不死族 · 3 星 · 攻 1000 / 守 800 · 融合怪兽 · 密码 58528964

「白骨」＋「岩浆人」

"Skull Servant" + "Dissolverock" -/
def flameGhost : Card :=
  { name := "火焰幽灵", kind := .monster { level := 3, atk := 1000, dfn := 800, race := .zombie, attr := .dark, plain := true, extra := some (.fusion [{ name := some "白骨" }, { name := some "岩浆人" }]) } }

/-- 炎之剑士（Flame Swordsman）· 炎属性 · 战士族 · 5 星 · 攻 1800 / 守 1600 · 融合怪兽 · 密码 45231177

「火焰操纵者」＋「传说的剑豪 正树」

"Flame Manipulator" + "Masaki the Legendary Swordsman" -/
def flameSwordsman : Card :=
  { name := "炎之剑士", kind := .monster { level := 5, atk := 1800, dfn := 1600, race := .warrior, attr := .fire, plain := true, extra := some (.fusion [{ name := some "火焰操纵者" }, { name := some "传说的剑豪 正树" }]) }, series := ["Flame Swordsman"] }

/-- 花狼（Flower Wolf）· 地属性 · 兽族 · 5 星 · 攻 1800 / 守 1400 · 融合怪兽 · 密码 95952802

「银牙狼」＋「魔界之棘」

"Silver Fang" + "Darkworld Thorns" -/
def flowerWolf : Card :=
  { name := "花狼", kind := .monster { level := 5, atk := 1800, dfn := 1400, race := .beast, attr := .earth, plain := true, extra := some (.fusion [{ name := some "银牙狼" }, { name := some "魔界之棘" }]) } }

/-- 融合体（Fusionist）· 地属性 · 兽族 · 3 星 · 攻 900 / 守 700 · 融合怪兽 · 密码 1641882

「小天使」＋「催眠羊」

"Petit Angel" + "Mystical Sheep #2" -/
def fusionist : Card :=
  { name := "融合体", kind := .monster { level := 3, atk := 900, dfn := 700, race := .beast, attr := .earth, plain := true, extra := some (.fusion [{ name := some "小天使" }, { name := some "催眠羊" }]) } }

/-- 龙骑士 盖亚（Gaia the Dragon Champion）· 风属性 · 龙族 · 7 星 · 攻 2600 / 守 2100 · 融合怪兽 · 密码 66889139

「暗黑骑士 盖亚」＋「诅咒之龙」

"Gaia The Fierce Knight" + "Curse of Dragon" -/
def gaiaTheDragonChampion : Card :=
  { name := "龙骑士 盖亚", kind := .monster { level := 7, atk := 2600, dfn := 2100, race := .dragon, attr := .wind, plain := true, extra := some (.fusion [{ name := some "暗黑骑士 盖亚" }, { name := some "诅咒之龙" }]) }, series := ["Gaia the Dragon Champion", "Gaia Knight"] }

/-- 宝石骑士·紫晶（Gem-Knight Amethyst）· 地属性 · 水族 · 7 星 · 攻 1950 / 守 2450 · 融合怪兽 · 效果怪兽 · 密码 71616908 · 诱发效果（从场上送去墓地时）

「宝石骑士」怪兽＋水族怪兽
这张卡用融合召唤才能从额外卡组特殊召唤。
①：这张卡从场上送去墓地的场合发动。场上的里侧表示的魔法·陷阱卡全部回到手卡。

1 "Gem-Knight" monster + 1 Aqua monster
Must first be Fusion Summoned. If this card is sent from the field to the GY: Return all Set Spells/Traps on the field to the hand. -/
def gemKnightAmethyst : Card :=
  { name := "宝石骑士·紫晶", kind := .monster { level := 7, atk := 1950, dfn := 2450, race := .aqua, attr := .earth, trigger := some { when := .toGrave, effect := .bounceSets true true }, extra := some (.fusion [{ series := some "Gem-Knight" }, { races := [.aqua] }]) }, series := ["Gem-", "Gem-Knight"] }

/-- 宝石骑士·橙黄晶（Gem-Knight Citrine）· 地属性 · 炎族 · 7 星 · 攻 2200 / 守 1950 · 融合怪兽 · 效果怪兽 · 密码 67985943 · 这张卡进行战斗的场合，直到伤害步骤结束时对方不能发动魔法·陷阱·怪兽的效果

「宝石骑士」怪兽＋炎族怪兽
这张卡用融合召唤才能从额外卡组特殊召唤。
①：这张卡进行战斗的场合，对方直到伤害步骤结束时魔法·陷阱·怪兽的效果不能发动。

1 "Gem-Knight" monster + 1 Pyro monster
Must first be Fusion Summoned. If this card battles, your opponent cannot activate cards or effects until the end of the Damage Step. -/
def gemKnightCitrine : Card :=
  { name := "宝石骑士·橙黄晶", kind := .monster { level := 7, atk := 2200, dfn := 1950, race := .pyro, attr := .earth, hold := some { what := { spells := true, traps := true, quickPlays := true, counters := true, monsters := true, spellFx := true }, battles := true }, extra := some (.fusion [{ series := some "Gem-Knight" }, { races := [.pyro] }]) }, series := ["Gem-", "Gem-Knight"] }

/-- 宝石骑士·光棱晶（Gem-Knight Prismaura）· 地属性 · 雷族 · 7 星 · 攻 2450 / 守 1400 · 融合怪兽 · 效果怪兽 · 密码 93379652 · 起动效果

「宝石骑士」怪兽＋雷族怪兽
这张卡用融合召唤才能从额外卡组特殊召唤。
①：1回合1次，从手卡把1张「宝石骑士」卡送去墓地，以场上1张表侧表示卡为对象才能发动。那张表侧表示卡破坏。

1 "Gem-Knight" monster + 1 Thunder monster
Must first be Fusion Summoned. Once per turn: You can send 1 "Gem-Knight" card from your hand to the GY, then target 1 face-up card on the field; destroy that target. -/
def gemKnightPrismaura : Card :=
  { name := "宝石骑士·光棱晶", kind := .monster { level := 7, atk := 2450, dfn := 1400, race := .thunder, attr := .earth, ignition := some { effect := .trig (.destroyCard { faceDown := false }), cost := .discard 1 { series := some "Gem-Knight", sort := .any }, once := true, send := true }, extra := some (.fusion [{ series := some "Gem-Knight" }, { races := [.thunder] }]) }, series := ["Gem-", "Gem-Knight"] }

/-- 宝石骑士·仿钻（Gem-Knight Zirconia）· 地属性 · 岩石族 · 8 星 · 攻 2900 / 守 2500 · 融合怪兽 · 密码 8692301

「宝石骑士」怪兽＋岩石族怪兽

1 "Gem-Knight" monster + 1 Rock monster -/
def gemKnightZirconia : Card :=
  { name := "宝石骑士·仿钻", kind := .monster { level := 8, atk := 2900, dfn := 2500, race := .rock, attr := .earth, plain := true, extra := some (.fusion [{ series := some "Gem-Knight" }, { races := [.rock] }]) }, series := ["Gem-", "Gem-Knight"] }

/-- 魔导骑士 基尔提亚（Giltia the D. Knight）· 光属性 · 战士族 · 5 星 · 攻 1850 / 守 1500 · 融合怪兽 · 密码 51828629

「冥界的番人」＋「王座守护者」

"Guardian of the Labyrinth" + "Protector of the Throne" -/
def giltiaTheDKnight : Card :=
  { name := "魔导骑士 基尔提亚", kind := .monster { level := 5, atk := 1850, dfn := 1500, race := .warrior, attr := .light, plain := true, extra := some (.fusion [{ name := some "冥界的番人" }, { name := some "王座守护者" }]) }, series := ["Prophecy"] }

/-- 金色的魔象（Great Mammoth of Goldfine）· 暗属性 · 不死族 · 6 星 · 攻 2200 / 守 1800 · 融合怪兽 · 密码 54622031

「美杜莎的亡灵」＋「龙僵尸」

"The Snake Hair" + "Dragon Zombie" -/
def greatMammothOfGoldfine : Card :=
  { name := "金色的魔象", kind := .monster { level := 6, atk := 2200, dfn := 1800, race := .zombie, attr := .dark, plain := true, extra := some (.fusion [{ name := some "美杜莎的亡灵" }, { name := some "龙僵尸" }]) }, series := ["Recolored counterpart"] }

/-- 人形鳞虫（Humanoid Worm Drake）· 水属性 · 水族 · 7 星 · 攻 2200 / 守 2000 · 融合怪兽 · 密码 5600127

「鳞虫」＋「人形史莱姆」

"Worm Drake" + "Humanoid Slime" -/
def humanoidWormDrake : Card :=
  { name := "人形鳞虫", kind := .monster { level := 7, atk := 2200, dfn := 2000, race := .aqua, attr := .water, plain := true, extra := some (.fusion [{ name := some "鳞虫" }, { name := some "人形史莱姆" }]) } }

/-- 召唤兽 墨瓦腊泥加（Invoked Magellanica）· 地属性 · 岩石族 · 8 星 · 攻 3000 / 守 3300 · 融合怪兽 · 密码 48791583

「召唤师 阿莱斯特」＋地属性怪兽

"Aleister the Invoker" + 1 EARTH monster -/
def invokedMagellanica : Card :=
  { name := "召唤兽 墨瓦腊泥加", kind := .monster { level := 8, atk := 3000, dfn := 3300, race := .rock, attr := .earth, plain := true, extra := some (.fusion [{ name := some "召唤师 阿莱斯特" }, { attrs := [.earth] }]) }, series := ["Invoked"] }

/-- 帝王龙（Kaiser Dragon）· 光属性 · 龙族 · 7 星 · 攻 2300 / 守 2000 · 融合怪兽 · 密码 94566432

「守城的翼龙」＋「妖精龙」

"Winged Dragon, Guardian of the Fortress #1" + "Fairy Dragon" -/
def kaiserDragon : Card :=
  { name := "帝王龙", kind := .monster { level := 7, atk := 2300, dfn := 2000, race := .dragon, attr := .light, plain := true, extra := some (.fusion [{ name := some "守城的翼龙" }, { name := some "妖精龙" }]) } }

/-- 雷神之怒（Kaminari Attack）· 风属性 · 雷族 · 5 星 · 攻 1900 / 守 1400 · 融合怪兽 · 密码 9653271

「耳天使」＋「大雷电球」

"Ocubeam" + "Mega Thunderball" -/
def kaminariAttack : Card :=
  { name := "雷神之怒", kind := .monster { level := 5, atk := 1900, dfn := 1400, race := .thunder, attr := .wind, plain := true, extra := some (.fusion [{ name := some "耳天使" }, { name := some "大雷电球" }]) } }

/-- 混沌男巫（Kamionwizard）· 暗属性 · 魔法师族 · 4 星 · 攻 1300 / 守 1100 · 融合怪兽 · 密码 41544074

「圣精灵」＋「黑魔族的幕帘」

"Mystical Elf" + "Curtain of the Dark Ones" -/
def kamionwizard : Card :=
  { name := "混沌男巫", kind := .monster { level := 4, atk := 1300, dfn := 1100, race := .spellcaster, attr := .dark, plain := true, extra := some (.fusion [{ name := some "圣精灵" }, { name := some "黑魔族的幕帘" }]) }, series := ["Chaos"] }

/-- 炭烧战士（Karbonala Warrior）· 地属性 · 战士族 · 4 星 · 攻 1500 / 守 1200 · 融合怪兽 · 密码 54541900

「磁力战士1号」＋「磁力战士2号」

"M-Warrior #1" + "M-Warrior #2" -/
def karbonalaWarrior : Card :=
  { name := "炭烧战士", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .warrior, attr := .earth, plain := true, extra := some (.fusion [{ name := some "磁力战士1号" }, { name := some "磁力战士2号" }]) } }

/-- 龙魔人 龙骑士之王（King Dragun）· 暗属性 · 龙族 · 7 星 · 攻 2400 / 守 1100 · 融合怪兽 · 效果怪兽 · 密码 13756293 · 场上表侧表示的 `{ races := [.dragon] }` 怪兽不能成为对方的效果的对象 · 起动效果

「龙之支配者」＋「神龙 末日龙」
①：只要这张卡在怪兽区域存在，对方不能把场上的龙族怪兽作为效果的对象。
②：1回合1次，自己主要阶段才能发动。从手卡把1只龙族怪兽特殊召唤。

"Lord of D." + "Divine Dragon Ragnarok"
Your opponent cannot target Dragon monsters with card effects. Once per turn: You can Special Summon 1 Dragon monster from your hand. -/
def kingDragun : Card :=
  { name := "龙魔人 龙骑士之王", kind := .monster { level := 7, atk := 2400, dfn := 1100, race := .dragon, attr := .dark, shields := [{ f := { races := [.dragon] }, ward := { target := true, foe := true } }], ignition := some { effect := .trig (.summonCard .hand { races := [.dragon] } none), once := true }, extra := some (.fusion [{ name := some "龙之支配者" }, { name := some "神龙 末日龙" }]) }, series := ["Djinn"] }

/-- 树熊海獭树熊（Koalo-Koala）· 地属性 · 兽族 · 6 星 · 攻 2800 / 守 200 · 融合怪兽 · 效果怪兽 · 密码 7243511 · 起动效果

「树熊海獭」＋「海獭树熊」
从手卡把1只兽族怪兽送去墓地，选择对方场上存在的1只怪兽发动。选择的怪兽破坏。

"Sea Koala" + "Tree Otter"
You can send 1 Beast-Type monster from your hand to the Graveyard to target 1 monster your opponent controls; destroy it. -/
def koaloKoala : Card :=
  { name := "树熊海獭树熊", kind := .monster { level := 6, atk := 2800, dfn := 200, race := .beast, attr := .earth, ignition := some { effect := .trig (.destroyMonster { side := some .opp, faceDown := true }), cost := .discard 1 { races := [.beast] }, send := true }, extra := some (.fusion [{ name := some "树熊海獭" }, { name := some "海獭树熊" }]) }, series := ["Koala"] }

/-- 锹甲独角仙（Kwagar Hercules）· 地属性 · 昆虫族 · 6 星 · 攻 1900 / 守 1700 · 融合怪兽 · 密码 95144193

「锹甲阿尔法」＋「大力独角仙」

"Kuwagata α" + "Hercules Beetle" -/
def kwagarHercules : Card :=
  { name := "锹甲独角仙", kind := .monster { level := 6, atk := 1900, dfn := 1700, race := .insect, attr := .earth, plain := true, extra := some (.fusion [{ name := some "锹甲阿尔法" }, { name := some "大力独角仙" }]) } }

/-- 迷宫的魔战车（Labyrinth Tank）· 暗属性 · 机械族 · 7 星 · 攻 2400 / 守 2400 · 融合怪兽 · 密码 99551425

「高科技狼」＋「加农炮兵」

"Giga-Tech Wolf" + "Cannon Soldier" -/
def labyrinthTank : Card :=
  { name := "迷宫的魔战车", kind := .monster { level := 7, atk := 2400, dfn := 2400, race := .machine, attr := .dark, plain := true, extra := some (.fusion [{ name := some "高科技狼" }, { name := some "加农炮兵" }]) } }

/-- 黑色食人鲛（Man-eating Black Shark）· 水属性 · 鱼族 · 5 星 · 攻 2100 / 守 1300 · 融合怪兽 · 密码 80727036

「深海切割手」＋「杀人污泥」＋「海原的女战士」

"Sea Kamen" + "Gruesome Goo" + "Amazon of the Seas" -/
def manEatingBlackShark : Card :=
  { name := "黑色食人鲛", kind := .monster { level := 5, atk := 2100, dfn := 1300, race := .fish, attr := .water, plain := true, extra := some (.fusion [{ name := some "深海切割手" }, { name := some "杀人污泥" }, { name := some "海原的女战士" }]) }, series := ["Recolored counterpart"] }

/-- 海兽鱼（Marine Beast）· 水属性 · 鱼族 · 5 星 · 攻 1700 / 守 1600 · 融合怪兽 · 密码 29929832

「水之魔导师」＋「大肚海蛇」

"Water Magician" + "Behegon" -/
def marineBeast : Card :=
  { name := "海兽鱼", kind := .monster { level := 5, atk := 1700, dfn := 1600, race := .fish, attr := .water, plain := true, extra := some (.fusion [{ name := some "水之魔导师" }, { name := some "大肚海蛇" }]) }, series := ["Recolored counterpart"] }

/-- OZ之主（Master of Oz）· 地属性 · 兽族 · 9 星 · 攻 4200 / 守 3700 · 融合怪兽 · 密码 27134689

「巨大树熊」＋「死亡袋鼠」

"Big Koala" + "Des Kangaroo" -/
def masterOfOz : Card :=
  { name := "OZ之主", kind := .monster { level := 9, atk := 4200, dfn := 3700, race := .beast, attr := .earth, plain := true, extra := some (.fusion [{ name := some "巨大树熊" }, { name := some "死亡袋鼠" }]) } }

/-- 奇迹鸟（Mavelus）· 风属性 · 鸟兽族 · 4 星 · 攻 1300 / 守 900 · 融合怪兽 · 密码 59036972

「大炮鸟」＋「邪炎之翼」

"Tyhone" + "Wings of Wicked Flame" -/
def mavelus : Card :=
  { name := "奇迹鸟", kind := .monster { level := 4, atk := 1300, dfn := 900, race := .wingedBeast, attr := .wind, plain := true, extra := some (.fusion [{ name := some "大炮鸟" }, { name := some "邪炎之翼" }]) } }

/-- 金属龙（Metal Dragon）· 风属性 · 机械族 · 6 星 · 攻 1850 / 守 1700 · 融合怪兽 · 密码 9293977

「钢铁巨神像」＋「下级龙」

"Steel Ogre Grotto #1" + "Lesser Dragon" -/
def metalDragon : Card :=
  { name := "金属龙", kind := .monster { level := 6, atk := 1850, dfn := 1700, race := .machine, attr := .wind, plain := true, extra := some (.fusion [{ name := some "钢铁巨神像" }, { name := some "下级龙" }]) } }

/-- 炼装勇士·精金超人（Metalfoes Adamante）· 炎属性 · 念动力族 · 5 星 · 攻 2500 / 守 2500 · 融合怪兽 · 密码 81612598

「炼装」怪兽＋攻击力2500以下的怪兽

1 "Metalfoes" monster + 1 monster with 2500 or less ATK -/
def metalfoesAdamante : Card :=
  { name := "炼装勇士·精金超人", kind := .monster { level := 5, atk := 2500, dfn := 2500, race := .psychic, attr := .fire, plain := true, extra := some (.fusion [{ series := some "Metalfoes" }, { maxAtk := some 2500 }]) }, series := ["Metalfoes"] }

/-- 炼装勇士·绯金红巨甲（Metalfoes Crimsonite）· 炎属性 · 念动力族 · 9 星 · 攻 3000 / 守 3000 · 融合怪兽 · 密码 54401832

「炼装」怪兽＋攻击力3000以下的怪兽×2

1 "Metalfoes" monster + 2 monsters with 3000 or less ATK -/
def metalfoesCrimsonite : Card :=
  { name := "炼装勇士·绯金红巨甲", kind := .monster { level := 9, atk := 3000, dfn := 3000, race := .psychic, attr := .fire, plain := true, extra := some (.fusion [{ series := some "Metalfoes" }, { maxAtk := some 3000 }, { maxAtk := some 3000 }]) }, series := ["Metalfoes"] }

/-- 流星黑龙（Meteor Black Dragon）· 炎属性 · 龙族 · 8 星 · 攻 3500 / 守 2000 · 融合怪兽 · 密码 90660762

「真红眼黑龙」＋「流星之龙」

"Red-Eyes Black Dragon" + "Meteor Dragon" -/
def meteorBlackDragon : Card :=
  { name := "流星黑龙", kind := .monster { level := 8, atk := 3500, dfn := 2000, race := .dragon, attr := .fire, plain := true, extra := some (.fusion [{ name := some "真红眼黑龙" }, { name := some "流星之龙" }]) } }

/-- 音乐家帝王（Musician King）· 光属性 · 魔法师族 · 5 星 · 攻 1750 / 守 1500 · 融合怪兽 · 密码 56907389

「黑森林的魔女」＋「高等女祭司」

"Witch of the Black Forest" + "Lady of Faith" -/
def musicianKing : Card :=
  { name := "音乐家帝王", kind := .monster { level := 5, atk := 1750, dfn := 1500, race := .spellcaster, attr := .light, plain := true, extra := some (.fusion [{ name := some "黑森林的魔女" }, { name := some "高等女祭司" }]) } }

/-- 砂之魔女（Mystical Sand）· 地属性 · 岩石族 · 6 星 · 攻 2100 / 守 1700 · 融合怪兽 · 密码 32751480

「岩石巨兵」＋「古代精灵」

"Giant Soldier of Stone" + "Ancient Elf" -/
def mysticalSand : Card :=
  { name := "砂之魔女", kind := .monster { level := 6, atk := 2100, dfn := 1700, race := .rock, attr := .earth, plain := true, extra := some (.fusion [{ name := some "岩石巨兵" }, { name := some "古代精灵" }]) } }

/-- 重装机甲 装甲车龙（Panzer Dragon）· 光属性 · 机械族 · 5 星 · 攻 1000 / 守 2600 · 融合怪兽 · 效果怪兽 · 密码 72959823 · 诱发效果（被破坏送去墓地时）

机械族怪兽＋龙族怪兽
①：这张卡被破坏送去墓地的场合，以场上1张卡为对象才能发动。那张卡破坏。

1 Machine monster + 1 Dragon monster
If this card is destroyed and sent to the GY: You can target 1 card on the field; destroy it. -/
def panzerDragon : Card :=
  { name := "重装机甲 装甲车龙", kind := .monster { level := 5, atk := 1000, dfn := 2600, race := .machine, attr := .light, trigger := some { when := (.destroyed false false), effect := .destroyCard {}, optional := true }, extra := some (.fusion [{ races := [.machine] }, { races := [.dragon] }]) } }

/-- 尖刺龙（Pragtical）· 地属性 · 恐龙族 · 5 星 · 攻 1900 / 守 1500 · 融合怪兽 · 密码 33691040

「虎纹龙」＋「火焰毒蛇」

"Trakodon" + "Flame Viper" -/
def pragtical : Card :=
  { name := "尖刺龙", kind := .monster { level := 5, atk := 1900, dfn := 1500, race := .dinosaur, attr := .earth, plain := true, extra := some (.fusion [{ name := some "虎纹龙" }, { name := some "火焰毒蛇" }]) } }

/-- 裁决之鹰（Punished Eagle）· 风属性 · 鸟兽族 · 6 星 · 攻 2100 / 守 1800 · 融合怪兽 · 密码 74703140

「苍翼冠鸟」＋「胖鸡」

"Blue-Winged Crown" + "Niwatori" -/
def punishedEagle : Card :=
  { name := "裁决之鹰", kind := .monster { level := 6, atk := 2100, dfn := 1800, race := .wingedBeast, attr := .wind, plain := true, extra := some (.fusion [{ name := some "苍翼冠鸟" }, { name := some "胖鸡" }]) } }

/-- 牛头人马兽（Rabid Horseman）· 地属性 · 兽战士族 · 6 星 · 攻 2000 / 守 1700 · 融合怪兽 · 密码 94905343

「牛头人」＋「人马兽」

"Battle Ox" + "Mystic Horseman" -/
def rabidHorseman : Card :=
  { name := "牛头人马兽", kind := .monster { level := 6, atk := 2000, dfn := 1700, race := .beastWarrior, attr := .earth, plain := true, extra := some (.fusion [{ name := some "牛头人" }, { name := some "人马兽" }]) } }

/-- 珍鱼（Rare Fish）· 水属性 · 鱼族 · 4 星 · 攻 1500 / 守 1200 · 融合怪兽 · 密码 80516007

「融合体」＋「恍惚的人鱼」

"Fusionist" + "Enchanting Mermaid" -/
def rareFish : Card :=
  { name := "珍鱼", kind := .monster { level := 4, atk := 1500, dfn := 1200, race := .fish, attr := .water, plain := true, extra := some (.fusion [{ name := some "融合体" }, { name := some "恍惚的人鱼" }]) } }

/-- 轰鸣的大海蛇（Roaring Ocean Snake）· 水属性 · 水族 · 6 星 · 攻 2100 / 守 1800 · 融合怪兽 · 密码 19066538

「魔法灯」＋「兵主部」

"Mystic Lamp" + "Hyosube" -/
def roaringOceanSnake : Card :=
  { name := "轰鸣的大海蛇", kind := .monster { level := 6, atk := 2100, dfn := 1800, race := .aqua, attr := .water, plain := true, extra := some (.fusion [{ name := some "魔法灯" }, { name := some "兵主部" }]) } }

/-- 栖身蔷薇的恶灵（Rose Spectre of Dunn）· 暗属性 · 植物族 · 6 星 · 攻 2000 / 守 1800 · 融合怪兽 · 密码 32485271

「小精怪」＋「蛇椰树」

"Feral Imp" + "Snakeyashi" -/
def roseSpectreOfDunn : Card :=
  { name := "栖身蔷薇的恶灵", kind := .monster { level := 6, atk := 2000, dfn := 1800, race := .plant, attr := .dark, plain := true, extra := some (.fusion [{ name := some "小精怪" }, { name := some "蛇椰树" }]) }, series := ["Recolored counterpart"] }

/-- 三眼小巫师（Sanwitch）· 暗属性 · 魔法师族 · 6 星 · 攻 2100 / 守 1800 · 融合怪兽 · 密码 53539634

「三眼怪」＋「黑森林的魔女」

"Sangan" + "Witch of the Black Forest" -/
def sanwitch : Card :=
  { name := "三眼小巫师", kind := .monster { level := 6, atk := 2100, dfn := 1800, race := .spellcaster, attr := .dark, plain := true, extra := some (.fusion [{ name := some "三眼怪" }, { name := some "黑森林的魔女" }]) } }

/-- 骸骨龙（Skelgon）· 暗属性 · 不死族 · 6 星 · 攻 1700 / 守 1900 · 融合怪兽 · 密码 32355828

「美杜莎的亡灵」＋「暗黑之龙王」

"The Snake Hair" + "Blackland Fire Dragon" -/
def skelgon : Card :=
  { name := "骸骨龙", kind := .monster { level := 6, atk := 1700, dfn := 1900, race := .zombie, attr := .dark, plain := true, extra := some (.fusion [{ name := some "美杜莎的亡灵" }, { name := some "暗黑之龙王" }]) } }

/-- 骷髅祭司（Skull Knight）· 暗属性 · 魔法师族 · 7 星 · 攻 2650 / 守 2250 · 融合怪兽 · 密码 2504891

「恶魔的智慧」＋「魔天老」

"Tainted Wisdom" + "Ancient Brain" -/
def skullKnight : Card :=
  { name := "骷髅祭司", kind := .monster { level := 7, atk := 2650, dfn := 2250, race := .spellcaster, attr := .dark, plain := true, extra := some (.fusion [{ name := some "恶魔的智慧" }, { name := some "魔天老" }]) } }

/-- 死亡鸟（Skullbird）· 风属性 · 鸟兽族 · 6 星 · 攻 1900 / 守 1700 · 融合怪兽 · 密码 8327462

「橐蜚」＋「骷髅寺院」

"Takuhee" + "Temple of Skulls" -/
def skullbird : Card :=
  { name := "死亡鸟", kind := .monster { level := 6, atk := 1900, dfn := 1700, race := .wingedBeast, attr := .wind, plain := true, extra := some (.fusion [{ name := some "橐蜚" }, { name := some "骷髅寺院" }]) } }

/-- 狩魂魔人（Soul Hunter）· 暗属性 · 恶魔族 · 6 星 · 攻 2200 / 守 1800 · 融合怪兽 · 密码 72869010

「神灯魔人」＋「来自异次元的侵略者」

"Lord of the Lamp" + "Invader from Another Dimension" -/
def soulHunter : Card :=
  { name := "狩魂魔人", kind := .monster { level := 6, atk := 2200, dfn := 1800, race := .fiend, attr := .dark, plain := true, extra := some (.fusion [{ name := some "神灯魔人" }, { name := some "来自异次元的侵略者" }]) } }

/-- 圣女 贞德（St. Joan）· 光属性 · 天使族 · 7 星 · 攻 2800 / 守 2000 · 融合怪兽 · 密码 21175632

「大慈大悲的修女」＋「堕天使 玛丽」

"The Forgiving Maiden" + "Darklord Marie" -/
def stJoan : Card :=
  { name := "圣女 贞德", kind := .monster { level := 7, atk := 2800, dfn := 2000, race := .fairy, attr := .light, plain := true, extra := some (.fusion [{ name := some "大慈大悲的修女" }, { name := some "堕天使 玛丽" }]) } }

/-- 蒸汽旋翼机人（Steam Gyroid）· 地属性 · 机械族 · 6 星 · 攻 2200 / 守 1600 · 融合怪兽 · 密码 5368615

「旋翼机人」＋「蒸汽机人」

"Gyroid" + "Steamroid" -/
def steamGyroid : Card :=
  { name := "蒸汽旋翼机人", kind := .monster { level := 6, atk := 2200, dfn := 1600, race := .machine, attr := .earth, plain := true, extra := some (.fusion [{ name := some "旋翼机人" }, { name := some "蒸汽机人" }]) }, series := ["roid"] }

/-- 超级交通机人-巨大钻头（Super Vehicroid Jumbo Drill）· 地属性 · 机械族 · 8 星 · 攻 3000 / 守 2000 · 融合怪兽 · 效果怪兽 · 密码 36256625 · 贯穿

「蒸汽机人」＋「钻头机人」＋「潜艇机人」
这只怪兽的融合召唤只能用上记的卡进行。这张卡攻击守备表示怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

"Steamroid" + "Drillroid" + "Submarineroid"
A Fusion Summon of this card can only be done with the above Fusion Materials. If this card attacks a Defense Position monster, inflict piercing battle damage. -/
def superVehicroidJumboDrill : Card :=
  { name := "超级交通机人-巨大钻头", kind := .monster { level := 8, atk := 3000, dfn := 2000, race := .machine, attr := .earth, piercing := true, extra := some (.fusion [{ name := some "蒸汽机人" }, { name := some "钻头机人" }, { name := some "潜艇机人" }]) }, series := ["roid", "Vehicroid"] }

/-- 千年龙（Thousand Dragon）· 风属性 · 龙族 · 7 星 · 攻 2400 / 守 2000 · 融合怪兽 · 密码 41462083

「时间魔术师」＋「宝贝龙」

"Time Wizard" + "Baby Dragon" -/
def thousandDragon : Card :=
  { name := "千年龙", kind := .monster { level := 7, atk := 2400, dfn := 2000, race := .dragon, attr := .wind, plain := true, extra := some (.fusion [{ name := some "时间魔术师" }, { name := some "宝贝龙" }]) }, series := ["Aged counterpart"] }

/-- 双头雷龙（Twin-Headed Thunder Dragon）· 光属性 · 雷族 · 7 星 · 攻 2800 / 守 2100 · 融合怪兽 · 密码 54752875

「雷龙」＋「雷龙」

"Thunder Dragon" + "Thunder Dragon" -/
def twinHeadedThunderDragon : Card :=
  { name := "双头雷龙", kind := .monster { level := 7, atk := 2800, dfn := 2100, race := .thunder, attr := .light, plain := true, extra := some (.fusion [{ name := some "雷龙" }, { name := some "雷龙" }]) }, series := ["Recolored counterpart", "Thunder Dragon"] }

/-- 朱雀（Vermillion Sparrow）· 炎属性 · 炎族 · 5 星 · 攻 1900 / 守 1500 · 融合怪兽 · 密码 35752363

「赤剑之莱蒙多斯」＋「炎之魔神」

"Rhaimundos of the Red Sword" + "Fireyarou" -/
def vermillionSparrow : Card :=
  { name := "朱雀", kind := .monster { level := 5, atk := 1900, dfn := 1500, race := .pyro, attr := .fire, plain := true, extra := some (.fusion [{ name := some "赤剑之莱蒙多斯" }, { name := some "炎之魔神" }]) } }

/-- 战场的死装束（Warrior of Tradition）· 地属性 · 战士族 · 6 星 · 攻 1900 / 守 1700 · 融合怪兽 · 密码 56413937

「音女」＋「斩首的美女」

"Sonic Maid" + "Beautiful Headhuntress" -/
def warriorOfTradition : Card :=
  { name := "战场的死装束", kind := .monster { level := 6, atk := 1900, dfn := 1700, race := .warrior, attr := .earth, plain := true, extra := some (.fusion [{ name := some "音女" }, { name := some "斩首的美女" }]) }, series := ["Recolored counterpart"] }

/-- 不死战士（Zombie Warrior）· 暗属性 · 不死族 · 3 星 · 攻 1200 / 守 900 · 融合怪兽 · 密码 31339260

「白骨」＋「格斗战士 阿提米特」

"Skull Servant" + "Battle Warrior" -/
def zombieWarrior : Card :=
  { name := "不死战士", kind := .monster { level := 3, atk := 1200, dfn := 900, race := .zombie, attr := .dark, plain := true, extra := some (.fusion [{ name := some "白骨" }, { name := some "格斗战士 阿提米特" }]) } }

/-- 正义盟军 灾亡虫（Ally of Justice Catastor）· 暗属性 · 机械族 · 5 星 · 攻 2200 / 守 1200 · 同调怪兽 · 效果怪兽 · 密码 26593852 · 诱发效果（战斗的伤害步骤开始时，和表侧表示的 `{ notAttrs := [.dark] }` 怪兽战斗）

调整＋调整以外的怪兽1只以上
①：这张卡和暗属性以外的表侧表示怪兽进行战斗的伤害步骤开始时发动。那只怪兽破坏。

1 Tuner + 1+ non-Tuner monsters
At the start of the Damage Step, if this card battles a face-up non-DARK monster: Destroy that monster. -/
def allyOfJusticeCatastor : Card :=
  { name := "正义盟军 灾亡虫", kind := .monster { level := 5, atk := 2200, dfn := 1200, race := .machine, attr := .dark, trigger := some { when := (.clash .start none), effect := .destroyFoe [.attack, .defense, .faceDown] { faceDown := true }, cond := (.foe [.attack, .defense] { notAttrs := [.dark] }) }, extra := some (.synchro {} {} true) }, series := ["Ally of Justice"] }

/-- 正义盟军 灯眼怪（Ally of Justice Light Gazer）· 暗属性 · 机械族 · 8 星 · 攻 2400 / 守 1600 · 同调怪兽 · 效果怪兽 · 密码 19204398 · 对方墓地每有 1 只 `{ attrs := [.light] }` 怪兽攻击力上升 200

调整＋调整以外的怪兽1只以上
这张卡的攻击力上升对方墓地存在的光属性怪兽数量×200的数值。

1 Tuner + 1 or more non-Tuner monsters
This card gains 200 ATK for each LIGHT monster in your opponent's Graveyard. -/
def allyOfJusticeLightGazer : Card :=
  { name := "正义盟军 灯眼怪", kind := .monster { level := 8, atk := 2400, dfn := 1600, race := .machine, attr := .dark, atkPer := some { f := { attrs := [.light] }, n := 200, oppGrave := true }, extra := some (.synchro {} {} true) }, series := ["Ally of Justice"] }

/-- 不死之魔王 骸骨恶魔（Archfiend Zombie-Skull）· 暗属性 · 不死族 · 6 星 · 攻 2500 / 守 1200 · 同调怪兽 · 效果怪兽 · 密码 59969392 · 自己场上表侧表示的 `{ races := [.zombie], side := some .mine }` 怪兽不会被效果破坏

「僵尸带菌者」＋调整以外的不死族怪兽2只以上
自己场上表侧表示存在的不死族怪兽不会被卡的效果破坏。

"Plaguespreader Zombie" + 2+ non-Tuner Zombie monsters
Zombie monsters you control cannot be destroyed by card effects. -/
def archfiendZombieSkull : Card :=
  { name := "不死之魔王 骸骨恶魔", kind := .monster { level := 6, atk := 2500, dfn := 1200, race := .zombie, attr := .dark, shields := [{ f := { races := [.zombie], side := some .mine }, ward := { destroy := true } }], extra := some (.synchro { name := some "僵尸带菌者" } { races := [.zombie] } true 2) }, series := ["Archfiend", "Zombie counterpart"] }

/-- 幻层守护者 阿玛迪斯（Armades, Keeper of Boundaries）· 光属性 · 恶魔族 · 5 星 · 攻 2300 / 守 1500 · 同调怪兽 · 效果怪兽 · 密码 88033975 · 这张卡进行战斗的场合，直到伤害步骤结束时对方不能发动魔法·陷阱·怪兽的效果

调整＋调整以外的怪兽1只以上
①：这张卡进行战斗的场合，对方直到伤害步骤结束时魔法·陷阱·怪兽的效果不能发动。

1 Tuner + 1+ non-Tuners
If this card battles, your opponent cannot activate cards or effects until the end of the Damage Step. -/
def armadesKeeperOfBoundaries : Card :=
  { name := "幻层守护者 阿玛迪斯", kind := .monster { level := 5, atk := 2300, dfn := 1500, race := .fiend, attr := .light, hold := some { what := { spells := true, traps := true, quickPlays := true, counters := true, monsters := true, spellFx := true }, battles := true }, extra := some (.synchro {} {} true) }, series := ["Keeper"] }

/-- 黑羽-兵翼鸦（Blackwing Armed Wing）· 暗属性 · 鸟兽族 · 6 星 · 攻 2300 / 守 1000 · 同调怪兽 · 效果怪兽 · 密码 76913983 · 这张卡攻击守备表示怪兽的场合，伤害步骤内攻击力上升 500，给与贯穿伤害

「黑羽」调整＋调整以外的怪兽1只以上
①：这张卡向守备表示怪兽攻击的伤害步骤内，这张卡的攻击力上升500。
②：这张卡向守备表示怪兽攻击的场合，给与攻击力超过那个守备力的数值的战斗伤害。

1 "Blackwing" Tuner + 1+ non-Tuner monsters
If this card attacks a Defense Position monster, it gains 500 ATK during the Damage Step only, also inflict piercing battle damage to your opponent. -/
def blackwingArmedWing : Card :=
  { name := "黑羽-兵翼鸦", kind := .monster { level := 6, atk := 2300, dfn := 1000, race := .wingedBeast, attr := .dark, inBattle := [{ when := .attacksDefense, atkUp := 500 }], piercing := true, extra := some (.synchro { series := some "Blackwing" } {} true) }, series := ["Blackwing"] }

/-- 天狼王 苍狼星（Celestial Wolf Lord, Blue Sirius）· 暗属性 · 兽战士族 · 6 星 · 攻 2400 / 守 1500 · 同调怪兽 · 效果怪兽 · 密码 32995007 · 诱发效果（场上被破坏送去墓地时）

调整＋调整以外的怪兽1只以上
场上存在的这张卡被破坏送去墓地时，选择对方场上表侧表示存在的1只怪兽发动。选择的怪兽的攻击力下降2400。

1 Tuner + 1 or more non-Tuner monsters
When this card on the field is destroyed and sent to the Graveyard: Target 1 face-up monster your opponent controls; it loses 2400 ATK. -/
def celestialWolfLordBlueSirius : Card :=
  { name := "天狼王 苍狼星", kind := .monster { level := 6, atk := 2400, dfn := 1500, race := .beastWarrior, attr := .dark, trigger := some { when := (.destroyed false true), effect := .pump { f := { side := some .opp }, up := false, n := 2400 } }, extra := some (.synchro {} {} true) }, series := ["King"] }

/-- 大薰风天鹰（Daigusto Eguls）· 风属性 · 念动力族 · 7 星 · 攻 2600 / 守 1800 · 同调怪兽 · 效果怪兽 · 密码 10755984 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

调整＋调整以外的名字带有「薰风」的怪兽1只以上
1回合1次，自己的结束阶段时可以从自己墓地把1只风属性怪兽从游戏中除外，选择对方场上里侧表示存在的1张卡破坏。

1 Tuner + 1 or more non-Tuner "Gusto" monsters
Once per turn, during your End Phase: You can banish 1 WIND monster from your Graveyard to target 1 face-down card your opponent controls; destroy that target. -/
def daigustoEguls : Card :=
  { name := "大薰风天鹰", kind := .monster { level := 7, atk := 2600, dfn := 1800, race := .psychic, attr := .wind, extra := some (.synchro {} { series := some "Gusto" } true) }, series := ["Gusto"] }

/-- 大薰风飞隼（Daigusto Falcos）· 风属性 · 念动力族 · 4 星 · 攻 1400 / 守 1200 · 同调怪兽 · 效果怪兽 · 密码 34109611 · 诱发效果（同调召唤成功时）

调整＋调整以外的名字带有「薰风」的怪兽1只以上
这张卡同调召唤成功时，场上表侧表示存在的名字带有「薰风」的全部怪兽的攻击力上升600。

1 Tuner + 1 or more non-Tuner "Gusto" monsters
When this card is Synchro Summoned: All "Gusto" monsters currently on the field gain 600 ATK. -/
def daigustoFalcos : Card :=
  { name := "大薰风飞隼", kind := .monster { level := 4, atk := 1400, dfn := 1200, race := .psychic, attr := .wind, trigger := some { when := (.summonedBy .synchro), effect := .raise { mine := true, opp := true, f := { series := some "Gusto" }, n := 600 } }, extra := some (.synchro {} { series := some "Gusto" } true) }, series := ["Gusto"] }

/-- 暗黑终结龙（Dark End Dragon）· 暗属性 · 龙族 · 8 星 · 攻 2600 / 守 2100 · 同调怪兽 · 效果怪兽 · 密码 88643579 · 起动效果

调整＋调整以外的暗属性怪兽1只以上
1回合1次，可以把这张卡的攻击力·守备力下降500，对方场上存在的1只怪兽送去墓地。

1 Tuner + 1+ non-Tuner DARK monsters
Once per turn: You can target 1 monster your opponent controls; this card loses exactly 500 ATK/DEF, and if it does, send that target to the GY. -/
def darkEndDragon : Card :=
  { name := "暗黑终结龙", kind := .monster { level := 8, atk := 2600, dfn := 2100, race := .dragon, attr := .dark, ignition := some { effect := .trig (.sendMonster { f := { side := some .opp, faceDown := true }, still := true, toll := some { up := false, n := 500, dfn := true } }), once := true }, extra := some (.synchro {} { attrs := [.dark] } true) }, series := ["Light and Darkness Dragon"] }

/-- 魔轰神 雷吉恩（Fabled Ragin）· 光属性 · 恶魔族 · 5 星 · 攻 2300 / 守 1800 · 同调怪兽 · 效果怪兽 · 密码 47395382 · 诱发效果（同调召唤成功时）

「魔轰神」调整＋调整以外的怪兽1只以上
①：这张卡同调召唤时才能发动。自己直到手卡变成2张为止抽卡。

1 "Fabled" Tuner + 1+ non-Tuner monsters
When this card is Synchro Summoned: You can draw until you have 2 cards in your hand. -/
def fabledRagin : Card :=
  { name := "魔轰神 雷吉恩", kind := .monster { level := 5, atk := 2300, dfn := 1800, race := .fiend, attr := .light, trigger := some { when := (.summonedBy .synchro), effect := .drawTo 2 true, optional := true, canMiss := true }, extra := some (.synchro { series := some "Fabled" } {} true) }, series := ["Fabled"] }

/-- 魔轰神 瓦尔基鲁斯（Fabled Valkyrus）· 光属性 · 恶魔族 · 8 星 · 攻 2900 / 守 1700 · 同调怪兽 · 效果怪兽 · 密码 54048462 · 起动效果

「魔轰神」调整＋调整以外的怪兽1只以上
①：1回合1次，从手卡丢弃1只恶魔族怪兽才能发动。自己抽1张。

1 "Fabled" Tuner + 1+ non-Tuner monsters
Once per turn: You can discard 1 Fiend monster; draw 1 card. -/
def fabledValkyrus : Card :=
  { name := "魔轰神 瓦尔基鲁斯", kind := .monster { level := 8, atk := 2900, dfn := 1700, race := .fiend, attr := .light, ignition := some { effect := .trig (.draw 1), cost := .discard 1 { races := [.fiend] }, once := true }, extra := some (.synchro { series := some "Fabled" } {} true) }, series := ["Fabled"] }

/-- 炎狱魔神（Flamvell Uruquizas）· 炎属性 · 炎族 · 6 星 · 攻 2100 / 守 400 · 同调怪兽 · 效果怪兽 · 密码 53714009 · 贯穿 · 诱发效果（给与对方战斗伤害时）

调整＋调整以外的怪兽1只以上
这张卡攻击守备表示怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。每次这张卡给与对方基本分战斗伤害，这张卡的攻击力上升300。

1 Tuner + 1+ non-Tuner monsters
If this card attacks a Defense Position monster, inflict piercing battle damage. If this card inflicts battle damage to your opponent: It gains 300 ATK. -/
def flamvellUruquizas : Card :=
  { name := "炎狱魔神", kind := .monster { level := 6, atk := 2100, dfn := 400, race := .pyro, attr := .fire, piercing := true, trigger := some { when := (.battleDamage false), effect := .grow { n := 300 } }, extra := some (.synchro {} {} true) }, series := ["Flamvell"] }

/-- 命运女郎·埃芙莉（Fortune Lady Every）· 光属性 · 魔法师族 · 7 星 · 攻 ? / 守 ? · 同调怪兽 · 效果怪兽 · 密码 70252926 · 攻击力和守备力是这张卡的等级 × 400 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

调整＋调整以外的魔法师族怪兽1只以上
这个卡名的③的效果1回合只能使用1次。
①：这张卡的攻击力·守备力变成这张卡的等级×400。
②：自己准备阶段发动。这张卡的等级上升1星（最多到12星）。那之后，可以选对方场上1只表侧表示怪兽除外。
③：对方结束阶段有这张卡在墓地存在的场合，从自己墓地把这张卡以外的1只魔法师族怪兽除外才能发动。这张卡特殊召唤。

1 Tuner + 1+ non-Tuner Spellcaster monsters
This card's ATK/DEF become its Level x 400. Once per turn, during your Standby Phase: Increase this card's Level by 1 (max. 12), then, you can banish 1 face-up monster your opponent controls. During your opponent's End Phase, if this card is in your GY: You can banish 1 other Spellcaster monster from your GY; Special Summon this card. You can only use this effect of "Fortune Lady Every" once per turn. -/
def fortuneLadyEvery : Card :=
  { name := "命运女郎·埃芙莉", kind := .monster { level := 7, atk := 0, dfn := 0, race := .spellcaster, attr := .light, anyAtk := true, anyDfn := true, atkPer := some { f := {}, n := 400, me := true, sum := some .level, dfn := true }, extra := some (.synchro {} { races := [.spellcaster] } true) }, series := ["Fortune Lady"] }

/-- 大地之骑士 盖亚骑士（Gaia Knight, the Force of Earth）· 地属性 · 战士族 · 6 星 · 攻 2600 / 守 800 · 同调怪兽 · 密码 97204936

调整＋调整以外的怪兽1只以上

1 Tuner + 1 or more non-Tuner monsters -/
def gaiaKnightTheForceOfEarth : Card :=
  { name := "大地之骑士 盖亚骑士", kind := .monster { level := 6, atk := 2600, dfn := 800, race := .warrior, attr := .earth, plain := true, extra := some (.synchro {} {} true) }, series := ["Gaia Knight"] }

/-- 超念导体 比蒙巨兽（HTS Psyhemuth）· 地属性 · 念动力族 · 6 星 · 攻 2400 / 守 1800 · 同调怪兽 · 效果怪兽 · 密码 15028680 · 诱发效果（战斗的伤害计算后，和怪兽战斗）

调整＋调整以外的怪兽1只以上
这张卡和对方怪兽进行过战斗时，可以把那只怪兽和这张卡从游戏中除外。

1 Tuner + 1 or more non-Tuner monsters
After damage calculation, when this card battles an opponent's monster: You can banish that monster, also banish this card. -/
def hTSPsyhemuth : Card :=
  { name := "超念导体 比蒙巨兽", kind := .monster { level := 6, atk := 2400, dfn := 1800, race := .psychic, attr := .earth, trigger := some { when := (.clash .after none), effect := .banishFoe true, optional := true, cond := (.foe [.attack, .defense, .faceDown] { faceDown := true }) }, extra := some (.synchro {} {} true) } }

/-- 废品弓手（Junk Archer）· 地属性 · 战士族 · 7 星 · 攻 2300 / 守 2000 · 同调怪兽 · 效果怪兽 · 密码 42810973 · 起动效果 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

「废品同调士」＋调整以外的怪兽1只以上
1回合1次，选择对方场上存在的1只怪兽才能发动。选择的怪兽从游戏中除外。这个效果除外的怪兽在这个回合的结束阶段时以相同表示形式回到对方场上。

"Junk Synchron" + 1+ non-Tuner monsters
Once per turn: You can target 1 monster your opponent controls; banish it. The banished monster returns to the opponent's field during the End Phase of this turn. -/
def junkArcher : Card :=
  { name := "废品弓手", kind := .monster { level := 7, atk := 2300, dfn := 2000, race := .warrior, attr := .earth, ignition := some { effect := .trig (.destroyCard { spellTraps := false, side := some .opp } true), once := true }, extra := some (.synchro { name := some "废品同调士" } {} true) }, series := ["Junk"] }

/-- 废品战士（Junk Warrior）· 暗属性 · 战士族 · 5 星 · 攻 2300 / 守 1300 · 同调怪兽 · 效果怪兽 · 密码 60800381 · 诱发效果（同调召唤成功时）

「废品同调士」＋调整以外的怪兽1只以上
①：这张卡同调召唤的场合发动。这张卡的攻击力上升自己场上的2星以下的怪兽的攻击力的合计数值。

"Junk Synchron" + 1+ non-Tuner monsters
If this card is Synchro Summoned: It gains ATK equal to the total ATK of all Level 2 or lower monsters you currently control. -/
def junkWarrior : Card :=
  { name := "废品战士", kind := .monster { level := 5, atk := 2300, dfn := 1300, race := .warrior, attr := .dark, trigger := some { when := (.summonedBy .synchro), effect := .grow { sum := some { minLevel := 1, maxLevel := 2 } } }, extra := some (.synchro { name := some "废品同调士" } {} true) }, series := ["Junk", "Warrior"] }

/-- 朱罗纪巨兽龙（Jurrac Giganoto）· 炎属性 · 恐龙族 · 7 星 · 攻 2100 / 守 1800 · 同调怪兽 · 效果怪兽 · 密码 80032567 · 自己场上表侧表示的 `{ series := some "Jurrac", side := some .mine }` 怪兽攻击力上升 200 × 自己墓地的「Jurrac」怪兽的数量

调整＋调整以外的恐龙族怪兽1只以上
①：只要这张卡在怪兽区域存在，自己场上的「朱罗纪」怪兽的攻击力上升自己墓地的「朱罗纪」怪兽数量×200。

1 Tuner + 1+ non-Tuner Dinosaur monsters
"Jurrac" monsters you control gain 200 ATK for each "Jurrac" monster in your GY. -/
def jurracGiganoto : Card :=
  { name := "朱罗纪巨兽龙", kind := .monster { level := 7, atk := 2100, dfn := 1800, race := .dinosaur, attr := .fire, fluxes := [{ f := { series := some "Jurrac", side := some .mine }, atkUp := 200, per := some { f := { series := some "Jurrac" }, myGrave := true } }], extra := some (.synchro {} { races := [.dinosaur] } true) }, series := ["Jurrac"] }

/-- 机巧将军 无零（Karakuri Shogun mdl 00 "Burei"）· 地属性 · 机械族 · 7 星 · 攻 2600 / 守 1900 · 同调怪兽 · 效果怪兽 · 密码 23874409 · 诱发效果（同调召唤成功时） · 起动效果

调整＋调整以外的机械族怪兽1只以上
这张卡同调召唤成功时，可以从自己卡组把1只名字带有「机巧」的怪兽特殊召唤。1回合1次，可以选择场上存在的1只怪兽，把表示形式变更。

1 Tuner + 1 or more non-Tuner Machine-Type monsters
When this card is Synchro Summoned: You can Special Summon 1 "Karakuri" monster from your Deck. Once per turn: You can target 1 monster on the field; change its battle position. -/
def karakuriShogunMdl00Burei : Card :=
  { name := "机巧将军 无零", kind := .monster { level := 7, atk := 2600, dfn := 1900, race := .machine, attr := .earth, trigger := some { when := (.summonedBy .synchro), effect := .summonCard .deck { series := some "Karakuri" } none, optional := true, canMiss := true }, ignition := some { effect := .trig (.repos true true { atk := true, dfn := true, down := some true }), once := true }, extra := some (.synchro {} { races := [.machine] } true) }, series := ["Karakuri"] }

/-- 神树的守护兽-牙王（Leo, the Keeper of the Sacred Tree）· 地属性 · 兽族 · 10 星 · 攻 3100 / 守 1900 · 同调怪兽 · 效果怪兽 · 密码 8561192 · 自己的主要阶段 2 以外，这张卡不能成为对方的效果的对象

调整＋调整以外的怪兽1只以上
这张卡在自己的主要阶段2以外不会成为对方的卡的效果的对象。

1 Tuner + 1+ non-Tuner monsters
Your opponent cannot target this card with card effects, except during your Main Phase 2. -/
def leoTheKeeperOfTheSacredTree : Card :=
  { name := "神树的守护兽-牙王", kind := .monster { level := 10, atk := 3100, dfn := 1900, race := .beast, attr := .earth, shields := [{ me := true, notMain2 := true, ward := { target := true, foe := true } }], extra := some (.synchro {} {} true) } }

/-- 魔力人造人（Magical Android）· 光属性 · 念动力族 · 5 星 · 攻 2400 / 守 1700 · 同调怪兽 · 效果怪兽 · 密码 43385557 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

调整＋调整以外的怪兽1只以上
自己的结束阶段时，回复自己场上表侧表示存在的念动力族怪兽数量×600的数值的基本分。

1 Tuner + 1+ non-Tuner monsters
Once per turn, during your End Phase: Gain 600 LP for each Psychic monster you control. -/
def magicalAndroid : Card :=
  { name := "魔力人造人", kind := .monster { level := 5, atk := 2400, dfn := 1700, race := .psychic, attr := .light, extra := some (.synchro {} {} true) }, series := ["roid"] }

/-- 强劲战士（Mighty Warrior）· 地属性 · 战士族 · 6 星 · 攻 2200 / 守 2000 · 同调怪兽 · 效果怪兽 · 密码 53981499 · 诱发效果（战斗破坏对方怪兽时）

调整＋调整以外的怪兽1只以上
这张卡战斗破坏对方怪兽的场合，给与对方基本分破坏的怪兽的攻击力一半数值的伤害。

1 Tuner + 1 or more non-Tuner monsters
If this card destroys an opponent's monster by battle: Inflict damage to your opponent equal to half the destroyed monster's original ATK. -/
def mightyWarrior : Card :=
  { name := "强劲战士", kind := .monster { level := 6, atk := 2200, dfn := 2000, race := .warrior, attr := .earth, trigger := some { when := (.destroysByBattle false), effect := .foe (.atk true) false }, extra := some (.synchro {} {} true) }, series := ["Warrior"] }

/-- 霞鸟 辉剑鸟（Mist Bird Clausolas）· 风属性 · 鸟兽族 · 3 星 · 攻 0 / 守 2300 · 同调怪兽 · 效果怪兽 · 密码 15240238 · 起动效果

调整＋调整以外的怪兽1只以上
1回合1次，选择对方场上表侧表示存在的1只怪兽才能发动。直到回合结束时选择的怪兽的攻击力变成0，那个效果无效。

1 Tuner + 1 or more non-Tuner monsters
Once per turn: You can target 1 face-up monster your opponent controls; its ATK becomes 0, and if it does, its effects are negated. These changes last until the end of this turn. -/
def mistBirdClausolas : Card :=
  { name := "霞鸟 辉剑鸟", kind := .monster { level := 3, atk := 0, dfn := 2300, race := .wingedBeast, attr := .wind, ignition := some { effect := .trig (.setStat { nonzero := true, again := true, who := (.one { side := some .opp }), val := (.const 0), negate := true }), once := true }, extra := some (.synchro {} {} true) } }

/-- 自然狮面草（Naturia Leodrake）· 地属性 · 兽族 · 9 星 · 攻 3000 / 守 1800 · 同调怪兽 · 密码 16527176

地属性调整＋调整以外的地属性怪兽1只以上

1 EARTH Tuner + 1+ non-Tuner EARTH monsters -/
def naturiaLeodrake : Card :=
  { name := "自然狮面草", kind := .monster { level := 9, atk := 3000, dfn := 1800, race := .beast, attr := .earth, plain := true, extra := some (.synchro { attrs := [.earth] } { attrs := [.earth] } true) }, series := ["Naturia"] }

/-- 极神圣帝 奥丁（Odin, Father of the Aesir）· 光属性 · 天使族 · 10 星 · 攻 4000 / 守 3500 · 同调怪兽 · 效果怪兽 · 密码 93483212 · 起动效果 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

「极星天」调整＋调整以外的怪兽2只以上
①：1回合1次，自己主要阶段才能发动。这张卡直到回合结束时不受魔法·陷阱卡的效果影响。
②：场上的表侧表示的这张卡被对方破坏送去墓地的回合的结束阶段，从自己墓地把1只「极星天」调整除外才能发动。这张卡从墓地特殊召唤。
③：这张卡的②的效果特殊召唤成功时才能发动。自己从卡组抽1张。

1 "Nordic Ascendant" Tuner + 2+ non-Tuner monsters
Once per turn: You can make this card be unaffected by Spell/Trap effects until the end of this turn. Once per turn, during the End Phase, if this face-up card you controlled was destroyed by your opponent's card and sent to your GY this turn: You can banish 1 "Nordic Ascendant" Tuner from your GY; Special Summon this card. When Summoned this way: You can draw 1 card. -/
def odinFatherOfTheAesir : Card :=
  { name := "极神圣帝 奥丁", kind := .monster { level := 10, atk := 4000, dfn := 3500, race := .fairy, attr := .light, ignition := some { effect := .trig (.grow { immune := some { kinds := [.spell, .trap] } }), once := true }, extra := some (.synchro { series := some "Nordic Ascendant" } {} true 2) }, series := ["Aesir"] }

/-- 东方龙（Orient Dragon）· 风属性 · 龙族 · 6 星 · 攻 2300 / 守 1000 · 同调怪兽 · 效果怪兽 · 密码 68124775 · 诱发效果（同调召唤成功时）

调整＋调整以外的怪兽1只以上
这张卡同调召唤成功时，选择对方场上1只同调怪兽从游戏中除外。

1 Tuner + 1 or more non-Tuner monsters
If this card is Synchro Summoned: Target 1 Synchro Monster your opponent controls; banish that target. -/
def orientDragon : Card :=
  { name := "东方龙", kind := .monster { level := 6, atk := 2300, dfn := 1000, race := .dragon, attr := .wind, trigger := some { when := (.summonedBy .synchro), effect := .destroyMonster { side := some .opp, type := some .synchro } true }, extra := some (.synchro {} {} true) } }

/-- 甲化铠骨骼（Powered Inzektron）· 光属性 · 机械族 · 6 星 · 攻 2500 / 守 1600 · 同调怪兽 · 效果怪兽 · 密码 46132282 · 诱发效果（同调召唤成功时）

调整＋调整以外的怪兽1只以上
①：这张卡同调召唤成功的场合发动。这个回合，这张卡不会被战斗·效果破坏，自己受到的全部伤害变成0。

1 Tuner + 1 or more non-Tuner monsters
When this card is Synchro Summoned: This turn, this card cannot be destroyed by battle or by card effects, also you take no damage. -/
def poweredInzektron : Card :=
  { name := "甲化铠骨骼", kind := .monster { level := 6, atk := 2500, dfn := 1600, race := .machine, attr := .light, trigger := some { when := (.summonedBy .synchro), effect := .relief { hurt := some {}, me := some { battle := true, destroy := true } } }, extra := some (.synchro {} {} true) } }

/-- 焰紫龙 巨火虫（Puralis, the Purple Pyrotile）· 炎属性 · 爬虫类族 · 2 星 · 攻 800 / 守 1400 · 同调怪兽 · 调整 · 效果怪兽 · 密码 37038993 · 诱发效果（从场上送去墓地时）

调整＋调整以外的怪兽1只
①：这张卡从场上送去墓地的场合发动。对方场上的全部怪兽的攻击力下降500。

1 Tuner + 1 non-Tuner monster
When this card is sent from the field to the Graveyard: All monsters your opponent currently controls lose 500 ATK. -/
def puralisThePurplePyrotile : Card :=
  { name := "焰紫龙 巨火虫", kind := .monster { level := 2, atk := 800, dfn := 1400, race := .reptile, attr := .fire, tuner := true, trigger := some { when := .toGrave, effect := .raise { mine := false, opp := true, up := false, n := 500 } }, extra := some (.synchro {} {} false) } }

/-- 伤痕战士（Scarred Warrior）· 地属性 · 战士族 · 5 星 · 攻 2100 / 守 1000 · 同调怪兽 · 效果怪兽 · 密码 45298492 · 每回合 1 次不会被战斗破坏、对方不能选择这张卡以外的表侧表示的 `{ races := [.warrior] }` 怪兽作为攻击对象

调整＋调整以外的怪兽1只以上
只要这张卡在场上表侧表示存在，对方不能选择表侧表示存在的其他的战士族怪兽作为攻击对象。此外，这张卡1回合只有1次不会被战斗破坏。

1 Tuner + 1 or more non-Tuner monsters
Your opponent cannot target face-up Warrior-Type monsters for attacks, except this one. Once per turn, if this card would be destroyed by battle, it is not destroyed. -/
def scarredWarrior : Card :=
  { name := "伤痕战士", kind := .monster { level := 5, atk := 2100, dfn := 1000, race := .warrior, attr := .earth, battleProof := some { times := some 1 }, screen := some (.others { races := [.warrior] }), extra := some (.synchro {} {} true) }, series := ["Warrior"] }

/-- 废铁死亡恶魔（Scrap Archfiend）· 地属性 · 恶魔族 · 7 星 · 攻 2700 / 守 1800 · 同调怪兽 · 密码 45815891

调整＋调整以外的怪兽1只以上

1 Tuner + 1 or more non-Tuner monsters -/
def scrapArchfiend : Card :=
  { name := "废铁死亡恶魔", kind := .monster { level := 7, atk := 2700, dfn := 1800, race := .fiend, attr := .earth, plain := true, extra := some (.synchro {} {} true) }, series := ["Scrap", "Archfiend"] }

/-- 旋风之沃泰克斯（Vortex the Whirlwind）· 风属性 · 鸟兽族 · 5 星 · 攻 2100 / 守 700 · 同调怪兽 · 效果怪兽 · 密码 25373678 · 诱发效果（被战斗破坏送去墓地时）

调整＋调整以外的鸟兽族怪兽1只以上
这张卡被战斗破坏送去墓地时，可以从自己卡组把1只4星以下的鸟兽族怪兽特殊召唤。

1 Tuner + 1 or more non-Tuner Winged Beast-Type monsters
When this card is destroyed by battle and sent to the Graveyard, you can Special Summon 1 Level 4 or lower Winged Beast-Type monster from your Deck. -/
def vortexTheWhirlwind : Card :=
  { name := "旋风之沃泰克斯", kind := .monster { level := 5, atk := 2100, dfn := 700, race := .wingedBeast, attr := .wind, trigger := some { when := .battleDestroyed, effect := .summonCard .deck { races := [.wingedBeast], maxLevel := 4 } none, optional := true, canMiss := true }, extra := some (.synchro {} { races := [.wingedBeast] } true) } }

/-- 德尔塔大日（Vylon Delta）· 光属性 · 天使族 · 7 星 · 攻 1700 / 守 2800 · 同调怪兽 · 效果怪兽 · 密码 45215453 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

调整＋调整以外的光属性怪兽1只以上
这张卡表侧守备表示存在的场合，自己的结束阶段时可以从自己卡组选择1张装备魔法卡加入手卡。

1 Tuner + 1 or more non-Tuner LIGHT monsters
If this card is in face-up Defense Position during your End Phase, you can add 1 Equip Spell Card from your Deck to your hand. -/
def vylonDelta : Card :=
  { name := "德尔塔大日", kind := .monster { level := 7, atk := 1700, dfn := 2800, race := .fairy, attr := .light, extra := some (.synchro {} { attrs := [.light] } true) }, series := ["Vylon"] }

/-- X-剑士 韦恩（X-Saber Wayne）· 地属性 · 战士族 · 5 星 · 攻 2100 / 守 400 · 同调怪兽 · 效果怪兽 · 密码 83810690 · 诱发效果（同调召唤成功时）

调整＋调整以外的怪兽1只以上
①：这张卡同调召唤成功时才能发动。从手卡把1只4星以下的战士族怪兽特殊召唤。

1 Tuner + 1 or more non-Tuner monsters
When this card is Synchro Summoned, you can Special Summon 1 Level 4 or lower Warrior-Type monster from your hand. -/
def xSaberWayne : Card :=
  { name := "X-剑士 韦恩", kind := .monster { level := 5, atk := 2100, dfn := 400, race := .warrior, attr := .earth, trigger := some { when := (.summonedBy .synchro), effect := .summonCard .hand { races := [.warrior], maxLevel := 4 } none, optional := true, canMiss := true }, extra := some (.synchro {} {} true) }, series := ["Saber", "X-Saber"] }

/-- XX-剑士 迅雷（XX-Saber Hyunlei）· 地属性 · 战士族 · 6 星 · 攻 2300 / 守 1300 · 同调怪兽 · 效果怪兽 · 密码 2203790 · 诱发效果（同调召唤成功时）

调整＋调整以外的「X-剑士」怪兽1只以上
①：这张卡同调召唤时，以场上最多3张魔法·陷阱卡为对象才能发动。那些卡破坏。

1 Tuner + 1+ non-Tuner "X-Saber" monsters
When this card is Synchro Summoned: You can target up to 3 Spells/Traps on the field; destroy them. -/
def xXSaberHyunlei : Card :=
  { name := "XX-剑士 迅雷", kind := .monster { level := 6, atk := 2300, dfn := 1300, race := .warrior, attr := .earth, trigger := some { when := (.summonedBy .synchro), effect := .destroyCards [{ monsters := false }, { monsters := false }, { monsters := false }] true, optional := true, canMiss := true }, extra := some (.synchro {} { series := some "X-Saber" } true) }, series := ["Saber", "X-Saber", "XX-Saber"] }

/-- 终焉守护者 阿德琉斯（Adreus, Keeper of Armageddon）· 暗属性 · 恶魔族 · 5 阶 · 攻 2600 / 守 1700 · 超量怪兽 · 效果怪兽 · 密码 94119480 · 起动效果

5星怪兽×2
①：1回合1次，把这张卡1个超量素材取除，以对方场上1张表侧表示卡为对象才能发动。那张卡破坏。

2 Level 5 monsters
Once per turn: You can detach 1 material from this card, then target 1 face-up card your opponent controls; destroy it. -/
def adreusKeeperOfArmageddon : Card :=
  { name := "终焉守护者 阿德琉斯", kind := .monster { level := 0, atk := 2600, dfn := 1700, race := .fiend, attr := .dark, ignition := some { effect := .trig (.destroyCard { side := some .opp, faceDown := false }), cost := .detach 1, once := true }, extra := some (.xyz 5 5 2 false {}) }, series := ["Keeper"] }

/-- 炼金魔术师（Alchemic Magician）· 暗属性 · 魔法师族 · 4 阶 · 攻 1500 / 守 1500 · 超量怪兽 · 效果怪兽 · 密码 65301952 · 这张卡攻击力上升 200 × 自己墓地的魔法卡的数量 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

魔法师族4星怪兽×3
这张卡的攻击力上升自己墓地的魔法卡数量×200的数值。此外，自己的结束阶段时1次，把这张卡1个超量素材取除，把1张手卡送去墓地才能发动。从卡组选1张魔法卡，在自己的魔法与陷阱卡区域盖放。

3 Level 4 Spellcaster-Type monsters
This card gains 200 ATK for each Spell Card in your Graveyard. Once per turn, during your End Phase: You can detach 1 Xyz Material from this card and send 1 card from your hand to the Graveyard; choose 1 Spell Card from your Deck, then Set it in your Spell & Trap Card Zone. -/
def alchemicMagician : Card :=
  { name := "炼金魔术师", kind := .monster { level := 0, atk := 1500, dfn := 1500, race := .spellcaster, attr := .dark, fluxes := [{ me := true, atkUp := 200, per := some { f := { sort := .spell none }, myGrave := true } }], extra := some (.xyz 4 4 3 false { races := [.spellcaster] }) } }

/-- 猫鲨（Cat Shark）· 水属性 · 兽族 · 2 阶 · 攻 500 / 守 500 · 超量怪兽 · 效果怪兽 · 密码 84224627 · 有水属性怪兽作为超量素材时不会被战斗破坏 · 诱发即时效果

2星怪兽×2
①：这张卡持有水属性怪兽作为超量素材的场合，这张卡不会被战斗破坏。
②：1回合1次，把这张卡1个超量素材取除，以自己场上1只4阶以下的超量怪兽为对象才能发动。那只怪兽的攻击力·守备力直到回合结束时变成原本数值的2倍。这个效果在对方回合也能发动。

2 Level 2 monsters
While this card has a material attached that was originally WATER, it cannot be destroyed by battle. Once per turn (Quick Effect): You can detach 1 material from this card, then target 1 Rank 4 or lower Xyz Monster you control; its ATK/DEF become double its original ATK/DEF until the end of this turn. -/
def catShark : Card :=
  { name := "猫鲨", kind := .monster { level := 0, atk := 500, dfn := 500, race := .beast, attr := .water, battleProof := some { matAttr := some .water }, quick := some { trigger := .free, effect := .setStat { who := (.one { side := some .mine, type := some .xyz, maxRank := some 4 }), val := (.orig 2), dfn := true }, once := true, detach := 1 }, extra := some (.xyz 2 2 2 false {}) }, series := ["Shark"] }

/-- 星圣·毕星团（Constellar Hyades）· 光属性 · 兽战士族 · 3 阶 · 攻 1900 / 守 1100 · 超量怪兽 · 效果怪兽 · 密码 47579719 · 起动效果

光属性3星怪兽×2
1回合1次，把这张卡1个超量素材取除才能发动。对方场上存在的怪兽全部变成表侧守备表示。

2 Level 3 LIGHT monsters
Once per turn: You can detach 1 Xyz Material from this card; change all monsters your opponent controls to face-up Defense Position. -/
def constellarHyades : Card :=
  { name := "星圣·毕星团", kind := .monster { level := 0, atk := 1900, dfn := 1100, race := .beastWarrior, attr := .light, ignition := some { effect := .trig (.positions false true { atk := true, down := some false }), cost := .detach 1, once := true }, extra := some (.xyz 3 3 2 false { attrs := [.light] }) }, series := ["Constellar"] }

/-- 星圣·欧米伽星云（Constellar Omega）· 光属性 · 兽战士族 · 4 阶 · 攻 2400 / 守 500 · 超量怪兽 · 效果怪兽 · 密码 26329679 · 诱发即时效果

光属性4星怪兽×2
①：自己·对方回合1次，把这张卡1个超量素材取除才能发动。自己场上的全部「星圣」怪兽直到回合结束时不受魔法·陷阱卡的效果影响。

2 Level 4 LIGHT monsters
Once per turn (Quick Effect): You can detach 1 material from this card; "Constellar" monsters you currently control are unaffected by Spell/Trap effects this turn. -/
def constellarOmega : Card :=
  { name := "星圣·欧米伽星云", kind := .monster { level := 0, atk := 2400, dfn := 500, race := .beastWarrior, attr := .light, quick := some { trigger := .free, effect := .raise { f := { series := some "Constellar" }, n := 0, immune := some { kinds := [.spell, .trap] } }, once := true, detach := 1 }, extra := some (.xyz 4 4 2 false { attrs := [.light] }) }, series := ["Constellar"] }

/-- 暗叛逆超量龙（Dark Rebellion Xyz Dragon）· 暗属性 · 龙族 · 4 阶 · 攻 2500 / 守 2000 · 超量怪兽 · 效果怪兽 · 密码 16195942 · 起动效果

4星怪兽×2
①：把这张卡2个超量素材取除，以对方场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力变成一半，这张卡的攻击力上升那个数值。

2 Level 4 monsters
You can detach 2 materials from this card, then target 1 face-up monster your opponent controls; its ATK becomes half its current ATK, and if it does, this card gains that lost ATK. -/
def darkRebellionXyzDragon : Card :=
  { name := "暗叛逆超量龙", kind := .monster { level := 0, atk := 2500, dfn := 2000, race := .dragon, attr := .dark, ignition := some { effect := .trig (.setStat { nonzero := true, who := (.one { side := some .opp }), val := .half, gain := true }), cost := .detach 2 }, extra := some (.xyz 4 4 2 false {}) }, series := ["Four Dimensional Dragons", "Rebellion", "Xyz", "Xyz Dragon"] }

/-- 神龙骑士 闪耀（Divine Dragon Knight Felgrand）· 光属性 · 战士族 · 8 阶 · 攻 2800 / 守 1800 · 超量怪兽 · 效果怪兽 · 密码 1639384 · 诱发即时效果

8星怪兽×2
①：1回合1次，把这张卡1个超量素材取除，以场上1只表侧表示怪兽为对象才能发动。这个回合，作为对象的怪兽效果无效，不受这张卡以外的效果影响。这个效果在对方回合也能发动。

2 Level 8 monsters
Once per turn, during either player's turn: You can detach 1 Xyz Material from this card, then target 1 face-up monster on the field; this turn, its effects are negated, but it is unaffected by other card effects. -/
def divineDragonKnightFelgrand : Card :=
  { name := "神龙骑士 闪耀", kind := .monster { level := 0, atk := 2800, dfn := 1800, race := .warrior, attr := .light, quick := some { trigger := .free, effect := .pump { n := 0, negate := true, immune := some {} }, once := true, detach := 1 }, extra := some (.xyz 8 8 2 false {}) }, series := ["Felgrand"] }

/-- 入魔死神 塔那托斯（Evilswarm Thanatos）· 暗属性 · 恶魔族 · 4 阶 · 攻 2350 / 守 1350 · 超量怪兽 · 效果怪兽 · 密码 65884091 · 诱发即时效果

暗属性4星怪兽×2
1回合1次，把这张卡1个超量素材取除才能发动。这个回合，这张卡不受这张卡以外的怪兽的效果影响。这个效果在对方回合也能发动。

2 Level 4 DARK monsters
Once per turn (Quick Effect): You can detach 1 material from this card; this face-up card is unaffected by other monster effects this turn. -/
def evilswarmThanatos : Card :=
  { name := "入魔死神 塔那托斯", kind := .monster { level := 0, atk := 2350, dfn := 1350, race := .fiend, attr := .dark, quick := some { trigger := .free, effect := .grow { immune := some { kinds := [.monster] } }, once := true, detach := 1 }, extra := some (.xyz 4 4 2 false { attrs := [.dark] }) }, series := ["lswarm"] }

/-- 妖精啦啦队少女（Fairy Cheer Girl）· 光属性 · 天使族 · 4 阶 · 攻 1900 / 守 1500 · 超量怪兽 · 效果怪兽 · 密码 51960178 · 起动效果

天使族4星怪兽×2
把这张卡1个超量素材取除才能发动。从卡组抽1张卡。「妖精啦啦队少女」的效果1回合只能使用1次。

2 Level 4 Fairy-Type monsters
You can detach 1 Xyz Material from this card; draw 1 card. You can only use this effect of "Fairy Cheer Girl" once per turn. -/
def fairyCheerGirl : Card :=
  { name := "妖精啦啦队少女", kind := .monster { level := 0, atk := 1900, dfn := 1500, race := .fairy, attr := .light, ignition := some { effect := .trig (.draw 1), cost := .detach 1, nameOnce := true }, extra := some (.xyz 4 4 2 false { races := [.fairy] }) } }

/-- 妖精王 阿尔维德（Fairy King Albverdich）· 地属性 · 植物族 · 4 阶 · 攻 2300 / 守 1400 · 超量怪兽 · 效果怪兽 · 密码 28290705 · 起动效果

地属性4星怪兽×2
1回合1次，把这张卡1个超量素材取除才能发动。地属性以外的场上的全部怪兽的攻击力·守备力下降500。

2 Level 4 EARTH monsters
Once per turn: You can detach 1 Xyz Material from this card; all non-EARTH monsters currently on the field lose 500 ATK and DEF. -/
def fairyKingAlbverdich : Card :=
  { name := "妖精王 阿尔维德", kind := .monster { level := 0, atk := 2300, dfn := 1400, race := .plant, attr := .earth, ignition := some { effect := .trig (.raise { mine := true, opp := true, f := { notAttrs := [.earth] }, up := false, n := 500, dfn := true, need := true }), cost := .detach 1, once := true }, extra := some (.xyz 4 4 2 false { attrs := [.earth] }) } }

/-- 觉醒的勇士 魔蜥义豪（Gagagigo the Risen）· 水属性 · 爬虫类族 · 4 阶 · 攻 2950 / 守 2800 · 超量怪兽 · 密码 9053187

4星怪兽×3

3 Level 4 monsters -/
def gagagigoTheRisen : Card :=
  { name := "觉醒的勇士 魔蜥义豪", kind := .monster { level := 0, atk := 2950, dfn := 2800, race := .reptile, attr := .water, plain := true, extra := some (.xyz 4 4 3 false {}) }, series := ["Gigo"] }

/-- 手甲射手（Gauntlet Launcher）· 地属性 · 战士族 · 6 阶 · 攻 2400 / 守 2800 · 超量怪兽 · 效果怪兽 · 密码 15561463 · 起动效果

6星怪兽×2
自己的主要阶段时，把这张卡1个超量素材取除，选择对方场上1只怪兽才能发动。选择的怪兽破坏。

2 Level 6 monsters
You can detach 1 Xyz Material from this card, then target 1 monster your opponent controls; destroy it. -/
def gauntletLauncher : Card :=
  { name := "手甲射手", kind := .monster { level := 0, atk := 2400, dfn := 2800, race := .warrior, attr := .earth, ignition := some { effect := .trig (.destroyMonster { side := some .opp, faceDown := true }), cost := .detach 1 }, extra := some (.xyz 6 6 2 false {}) } }

/-- 宝石骑士·珍珠（Gem-Knight Pearl）· 地属性 · 岩石族 · 4 阶 · 攻 2600 / 守 1900 · 超量怪兽 · 密码 71594310

4星怪兽×2

2 Level 4 monsters -/
def gemKnightPearl : Card :=
  { name := "宝石骑士·珍珠", kind := .monster { level := 0, atk := 2600, dfn := 1900, race := .rock, attr := .earth, plain := true, extra := some (.xyz 4 4 2 false {}) }, series := ["Gem-", "Gem-Knight"] }

/-- 钢铁巨兵（Giant Soldier of Steel）· 地属性 · 岩石族 · 3 阶 · 攻 1300 / 守 2000 · 超量怪兽 · 效果怪兽 · 密码 57043117 · 这张卡不受怪兽的效果影响 · 诱发即时效果

岩石族3星怪兽×2
只要这张卡在场上表侧表示存在，这张卡不受这张卡以外的怪兽的效果影响。1回合1次，把这张卡1个超量素材取除才能发动。这张卡的守备力直到结束阶段时上升1000，这个回合，对方的卡的效果发生的对自己的效果伤害变成0。这个效果在对方回合也能发动。

2 Level 3 Rock-Type monsters
This card is unaffected by other monsters' effects. Once per turn, during either player's turn: You can detach 1 Xyz Material from this card; it gains 1000 DEF until the end of this turn, and if it does, you take no effect damage from your opponent's card effects this turn. -/
def giantSoldierOfSteel : Card :=
  { name := "钢铁巨兵", kind := .monster { level := 0, atk := 1300, dfn := 2000, race := .rock, attr := .earth, exempts := [{ me := true, immune := { kinds := [.monster] } }], quick := some { trigger := .free, effect := .relief { hurt := some { battle := false, foe := true }, dfn := 1000 }, once := true, detach := 1 }, extra := some (.xyz 3 3 2 false { races := [.rock] }) } }

/-- 英豪冠军 断钢剑王（Heroic Champion - Excalibur）· 光属性 · 战士族 · 4 阶 · 攻 2000 / 守 2000 · 超量怪兽 · 效果怪兽 · 密码 60645181 · 起动效果

战士族4星怪兽×2
①：1回合1次，把这张卡2个超量素材取除才能发动。这张卡的攻击力直到对方回合结束时变成原本攻击力的2倍。

2 Level 4 Warrior monsters
Once per turn: You can detach 2 materials from this card; this card's ATK becomes double its original ATK until the end of your opponent's turn. -/
def heroicChampionExcalibur : Card :=
  { name := "英豪冠军 断钢剑王", kind := .monster { level := 0, atk := 2000, dfn := 2000, race := .warrior, attr := .light, ignition := some { effect := .trig (.setStat { who := .me, val := (.orig 2), own := true }), cost := .detach 2, once := true }, extra := some (.xyz 4 4 2 false { races := [.warrior] }) }, series := ["Heroic", "Heroic Champion"] }

/-- 零鸟姬 冰鸟女妖（Ice Princess Zereort）· 水属性 · 鸟兽族 · 5 阶 · 攻 2500 / 守 2100 · 超量怪兽 · 效果怪兽 · 密码 13183454 · 起动效果

鸟兽族5星怪兽×2
把这张卡1个超量素材取除，选择对方场上表侧表示存在的1只怪兽才能发动。选择的怪兽的攻击力变成0。

2 Level 5 Winged Beast-Type monsters
You can detach 1 Xyz Material from this card, then target 1 face-up monster your opponent controls; its ATK becomes 0. -/
def icePrincessZereort : Card :=
  { name := "零鸟姬 冰鸟女妖", kind := .monster { level := 0, atk := 2500, dfn := 2100, race := .wingedBeast, attr := .water, ignition := some { effect := .trig (.setStat { nonzero := true, again := true, who := (.one { side := some .opp }), val := (.const 0) }), cost := .detach 1 }, extra := some (.xyz 5 5 2 false { races := [.wingedBeast] }) } }

/-- 耳边风风鸟（Kikinagashi Fucho）· 风属性 · 鸟兽族 · 1 阶 · 攻 0 / 守 0 · 超量怪兽 · 效果怪兽 · 密码 27240101 · 这张卡不受其他卡的效果影响 · 诱发即时效果

1星怪兽×2
①：这张卡只要在怪兽区域存在，不受其他卡的效果影响。
②：1回合1次，把这张卡2个超量素材取除才能发动。这个回合，这张卡不会被战斗破坏，这张卡的战斗发生的对自己的战斗伤害变成0。这个效果在对方回合也能发动。

2 Level 1 monsters
Unaffected by other cards' effects. Once per turn (Quick Effect): You can detach 2 materials from this card; for the rest of this turn, this card cannot be destroyed by battle, also you take no battle damage from attacks involving this card. -/
def kikinagashiFucho : Card :=
  { name := "耳边风风鸟", kind := .monster { level := 0, atk := 0, dfn := 0, race := .wingedBeast, attr := .wind, exempts := [{ me := true, immune := {} }], quick := some { trigger := .free, effect := .relief { me := some { battle := true, calm := true } }, once := true, detach := 2 }, extra := some (.xyz 1 1 2 false {}) } }

/-- 精怪王（King of the Feral Imps）· 暗属性 · 爬虫类族 · 4 阶 · 攻 2300 / 守 2000 · 超量怪兽 · 效果怪兽 · 密码 11398059 · 起动效果

4星怪兽×2
①：1回合1次，把这张卡1个超量素材取除才能发动。从卡组把1只爬虫类族怪兽加入手卡。

2 Level 4 monsters
Once per turn: You can detach 1 material from this card; add 1 Reptile monster from your Deck to your hand. -/
def kingOfTheFeralImps : Card :=
  { name := "精怪王", kind := .monster { level := 0, atk := 2300, dfn := 2000, race := .reptile, attr := .dark, ignition := some { effect := .trig (.search { races := [.reptile] } false), cost := .detach 1, once := true }, extra := some (.xyz 4 4 2 false {}) } }

/-- 失X-剑士 招来者（M-X-Saber Invoker）· 地属性 · 战士族 · 3 阶 · 攻 1600 / 守 500 · 超量怪兽 · 效果怪兽 · 密码 4423206 · 起动效果

3星怪兽×2
①：1回合1次，把这张卡1个超量素材取除才能发动。把1只战士族或兽战士族的地属性·4星怪兽从卡组守备表示特殊召唤。这个效果特殊召唤的怪兽在结束阶段破坏。

2 Level 3 monsters
Once per turn: You can detach 1 material from this card; Special Summon 1 Level 4 EARTH Warrior or Beast-Warrior monster from your Deck, in Defense Position, but destroy it during the End Phase. -/
def mXSaberInvoker : Card :=
  { name := "失X-剑士 招来者", kind := .monster { level := 0, atk := 1600, dfn := 500, race := .warrior, attr := .earth, ignition := some { effect := .trig (.summonCard .deck { attrs := [.earth], races := [.warrior, .beastWarrior], minLevel := 4, maxLevel := 4 } (some .defense)), cost := .detach 1, once := true }, extra := some (.xyz 3 3 2 false {}) }, series := ["Saber", "X-Saber"] }

/-- 机装天使 引擎天兵（Mechquipped Angineer）· 光属性 · 天使族 · 3 阶 · 攻 1800 / 守 1000 · 超量怪兽 · 效果怪兽 · 密码 15914410 · 诱发即时效果

3星怪兽×2
1回合1次，把这张卡1个超量素材取除，选择自己场上表侧攻击表示存在的1只怪兽才能发动。选择的怪兽变成表侧守备表示，这个回合那只怪兽不会被战斗以及卡的效果破坏。这个效果在对方回合也能发动。

2 Level 3 monsters
Once per turn, during either player's turn: You can detach 1 Xyz Material from this card, then target 1 face-up Attack Position monster you control; change it to face-up Defense Position, and if you do, it cannot be destroyed by battle or by card effects this turn. -/
def mechquippedAngineer : Card :=
  { name := "机装天使 引擎天兵", kind := .monster { level := 0, atk := 1800, dfn := 1000, race := .fairy, attr := .light, quick := some { trigger := .free, effect := .ward (.one { side := some .mine } true) [{ battle := true, destroy := true }], once := true, detach := 1 }, extra := some (.xyz 3 3 2 false {}) } }

/-- 风纪宫司 祝词（Norito the Moral Leader）· 光属性 · 魔法师族 · 6 阶 · 攻 2700 / 守 2000 · 超量怪兽 · 效果怪兽 · 密码 14152862 · 诱发即时效果

魔法师族6星怪兽×2
1回合1次，对方把魔法·陷阱卡发动时把这张卡1个超量素材取除才能发动。那个发动无效并破坏。

2 Level 6 Spellcaster monsters
Once per turn, when your opponent activates a Spell/Trap Card (Quick Effect): You can detach 1 material from this card; negate the activation, and if you do, destroy it. -/
def noritoTheMoralLeader : Card :=
  { name := "风纪宫司 祝词", kind := .monster { level := 0, atk := 2700, dfn := 2000, race := .spellcaster, attr := .light, quick := some { trigger := .oppSpellTrap, effect := .negateActivation false, once := true, detach := 1 }, extra := some (.xyz 6 6 2 false { races := [.spellcaster] }) } }

/-- No.11 巨眼（Number 11: Big Eye）· 暗属性 · 魔法师族 · 7 阶 · 攻 2600 / 守 2000 · 超量怪兽 · 效果怪兽 · 密码 80117527 · 起动效果

7星怪兽×2
①：1回合1次，把这张卡1个超量素材取除，以对方场上1只怪兽为对象才能发动（这个效果发动的回合，这张卡不能攻击）。得到那只怪兽的控制权。

2 Level 7 monsters
Once per turn: You can detach 1 material from this card, then target 1 monster your opponent controls; take control of that monster. This card cannot attack the turn this effect is activated. -/
def number11BigEye : Card :=
  { name := "No.11 巨眼", kind := .monster { level := 0, atk := 2600, dfn := 2000, race := .spellcaster, attr := .dark, ignition := some { effect := .trig (.control { faceDown := true } { loose := true }), cost := .detach 1, once := true, noAttack := true }, extra := some (.xyz 7 7 2 false {}) }, series := ["Number", "Number"] }

/-- No.12 机甲忍者 红影（Number 12: Crimson Shadow Armor Ninja）· 地属性 · 战士族 · 5 阶 · 攻 2400 / 守 1700 · 超量怪兽 · 效果怪兽 · 密码 19333131 · 诱发即时效果

5星怪兽×2
①：1回合1次，把这张卡1个超量素材取除才能发动。这个回合，自己场上的「忍者」怪兽不会被战斗·效果破坏。这个效果在对方回合也能发动。

2 Level 5 monsters
Once per turn, during either player's turn: You can detach 1 Xyz Material from this card; this turn, face-up "Ninja" monsters you control cannot be destroyed by battle or by card effects. -/
def number12CrimsonShadowArmorNinja : Card :=
  { name := "No.12 机甲忍者 红影", kind := .monster { level := 0, atk := 2400, dfn := 1700, race := .warrior, attr := .earth, quick := some { trigger := .free, effect := .ward (.field { series := some "Ninja" }) [{ battle := true, destroy := true }], once := true, detach := 1 }, extra := some (.xyz 5 5 2 false {}) }, series := ["Number", "Number", "Ninja", "Armor Ninja"] }

/-- No.17 海恶龙（Number 17: Leviathan Dragon）· 水属性 · 龙族 · 3 阶 · 攻 2000 / 守 0 · 超量怪兽 · 效果怪兽 · 密码 69610924 · 没有超量素材的场合不能直接攻击 · 起动效果

3星怪兽×2
①：没有超量素材的这张卡不能直接攻击。
②：1回合1次，把这张卡1个超量素材取除才能发动。这张卡的攻击力上升500。

2 Level 3 monsters
Cannot attack directly unless it has material. Once per turn: You can detach 1 material from this card; it gains 500 ATK. -/
def number17LeviathanDragon : Card :=
  { name := "No.17 海恶龙", kind := .monster { level := 0, atk := 2000, dfn := 0, race := .dragon, attr := .water, noDirect := some .bare, ignition := some { effect := .trig (.grow { n := 500 }), cost := .detach 1, once := true }, extra := some (.xyz 3 3 2 false {}) }, series := ["Number", "Number"] }

/-- No.20 蚁岩土 辉蚁（Number 20: Giga-Brilliant）· 光属性 · 昆虫族 · 3 阶 · 攻 1800 / 守 1800 · 超量怪兽 · 效果怪兽 · 密码 47805931 · 起动效果

3星怪兽×2
①：1回合1次，把这张卡1个超量素材取除才能发动。自己场上的全部怪兽的攻击力上升300。

2 Level 3 monsters
Once per turn: You can detach 1 material from this card; all monsters you currently control gain 300 ATK. -/
def number20GigaBrilliant : Card :=
  { name := "No.20 蚁岩土 辉蚁", kind := .monster { level := 0, atk := 1800, dfn := 1800, race := .insect, attr := .light, ignition := some { effect := .trig (.raise { n := 300, need := true }), cost := .detach 1, once := true }, extra := some (.xyz 3 3 2 false {}) }, series := ["Number", "Number"] }

/-- No.34 电算机兽 太字节（Number 34: Terror-Byte）· 暗属性 · 机械族 · 3 阶 · 攻 0 / 守 2900 · 超量怪兽 · 效果怪兽 · 密码 32003338 · 起动效果

3星怪兽×3
①：1回合1次，把这张卡1个超量素材取除，以对方场上1只4星以下的攻击表示怪兽为对象才能发动。那只怪兽的控制权直到结束阶段得到。

3 Level 3 monsters
Once per turn: You can detach 1 Xyz Material from this card to target 1 Level 4 or lower Attack Position monster your opponent controls; gain control of it until the End Phase. -/
def number34TerrorByte : Card :=
  { name := "No.34 电算机兽 太字节", kind := .monster { level := 0, atk := 0, dfn := 2900, race := .machine, attr := .dark, ignition := some { effect := .trig (.control { maxLevel := 4, minLevel := 1, defense := some false } { loose := true }), cost := .detach 1, once := true }, extra := some (.xyz 3 3 3 false {}) }, series := ["Number", "Number"] }

/-- No.50 黑玉米号（Number 50: Blackship of Corn）· 暗属性 · 植物族 · 4 阶 · 攻 2100 / 守 1500 · 超量怪兽 · 效果怪兽 · 密码 51735257 · 起动效果

4星怪兽×2
①：1回合1次，把这张卡1个超量素材取除，以持有这张卡的攻击力以下的攻击力的对方场上1只怪兽为对象才能发动。那只怪兽送去墓地，给与对方1000伤害。这个效果发动的回合，这张卡不能攻击。

2 Level 4 monsters
Once per turn: You can detach 1 Xyz Material from this card, then target 1 face-up monster your opponent controls with ATK less than or equal to this card's; send it to the Graveyard, and if you do, inflict 1000 damage to your opponent. This card cannot attack the turn you activate this effect. -/
def number50BlackshipOfCorn : Card :=
  { name := "No.50 黑玉米号", kind := .monster { level := 0, atk := 2100, dfn := 1500, race := .plant, attr := .dark, ignition := some { effect := .sendBelow 1000, cost := .detach 1, once := true, noAttack := true }, extra := some (.xyz 4 4 2 false {}) }, series := ["Number", "Number", "Corn"] }

/-- No.81 超重型炮塔列车 优越多拉炮（Number 81: Superdreadnought Rail Cannon Super Dora）· 地属性 · 机械族 · 10 阶 · 攻 3200 / 守 4000 · 超量怪兽 · 效果怪兽 · 密码 49032236 · 诱发即时效果

10星怪兽×2
①：自己·对方回合1次，把这张卡1个超量素材取除，以场上1只表侧表示怪兽为对象才能发动。那只表侧表示怪兽直到回合结束时不受自身以外的卡的效果影响。

2 Level 10 monsters
Once per turn (Quick Effect): You can detach 1 material from this card, then target 1 face-up monster on the field; that target is unaffected by card effects, except its own, until the end of this turn. -/
def number81SuperdreadnoughtRailCannonSuperDora : Card :=
  { name := "No.81 超重型炮塔列车 优越多拉炮", kind := .monster { level := 0, atk := 3200, dfn := 4000, race := .machine, attr := .earth, quick := some { trigger := .free, effect := .pump { n := 0, immune := some {} }, once := true, detach := 1 }, extra := some (.xyz 10 10 2 false {}) }, series := ["Number", "Number", "Train"] }

/-- No.94 极冰姬 晶零（Number 94: Crystalzero）· 水属性 · 战士族 · 5 阶 · 攻 2200 / 守 1600 · 超量怪兽 · 效果怪兽 · 密码 62070231 · 诱发即时效果

水属性5星怪兽×2
①：把这张卡1个超量素材取除，以场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力直到自己回合的结束时变成一半。这个效果在对方回合也能发动。

2 Level 5 WATER monsters
During either player's turn: You can detach 1 Xyz Material from this card, then target 1 face-up monster on the field; its ATK becomes half its current ATK until the end of your turn. -/
def number94Crystalzero : Card :=
  { name := "No.94 极冰姬 晶零", kind := .monster { level := 0, atk := 2200, dfn := 1600, race := .warrior, attr := .water, quick := some { trigger := .free, effect := .setStat { own := true, who := (.one {}), val := .half }, detach := 1 }, extra := some (.xyz 5 5 2 false { attrs := [.water] }) }, series := ["Number", "Number", "Mythyrian Numbers"] }

/-- 巡死神 收割者（Pilgrim Reaper）· 暗属性 · 不死族 · 6 阶 · 攻 ? / 守 ? · 超量怪兽 · 效果怪兽 · 密码 45742626 · 自己墓地·对方墓地每有 1 只 `{ attrs := [.dark] }` 怪兽攻击力和守备力上升 200 · 起动效果

6星怪兽×2
这个卡名的②的效果1回合只能使用1次。
①：这张卡的攻击力·守备力上升双方墓地的暗属性怪兽数量×200。
②：把这张卡1个超量素材取除才能发动。从双方卡组上面把5张卡送去墓地。

2 Level 6 monsters
Gains 200 ATK/DEF for each DARK monster in the GYs. You can detach 1 material from this card; each player sends the top 5 cards from their Deck to the GY (or their entire Deck, if less than 5). You can only use this effect of "Pilgrim Reaper" once per turn. -/
def pilgrimReaper : Card :=
  { name := "巡死神 收割者", kind := .monster { level := 0, atk := 0, dfn := 0, race := .zombie, attr := .dark, anyAtk := true, anyDfn := true, atkPer := some { f := { attrs := [.dark] }, n := 200, myGrave := true, oppGrave := true, dfn := true }, ignition := some { effect := .trig (.mill 5 5 true), cost := .detach 1, nameOnce := true }, extra := some (.xyz 6 6 2 false {}) } }

/-- 六武众之影-紫炎（Shadow of the Six Samurai - Shien）· 地属性 · 战士族 · 4 阶 · 攻 2500 / 守 400 · 超量怪兽 · 效果怪兽 · 密码 1828513 · 诱发即时效果

4星「六武众」怪兽×2
①：1回合1次，把这张卡1个超量素材取除，以自己场上1只攻击力未满2000的「六武众」怪兽为对象才能发动。那只怪兽的原本攻击力直到回合结束时变成2000。这个效果在对方回合也能发动。

2 Level 4 "Six Samurai" monsters
Once per turn (Quick Effect): You can detach 1 material from this card, then target 1 "Six Samurai" monster you control with less than 2000 ATK; its original ATK becomes 2000 until the end of this turn. -/
def shadowOfTheSixSamuraiShien : Card :=
  { name := "六武众之影-紫炎", kind := .monster { level := 0, atk := 2500, dfn := 400, race := .warrior, attr := .earth, quick := some { trigger := .free, effect := .setStat { who := (.one { series := some "Six Samurai", side := some .mine }), val := (.origTo 2000), below := some 2000 }, once := true, detach := 1 }, extra := some (.xyz 4 4 2 false { series := some "Six Samurai" }) }, series := ["Six Samurai", "Shien"] }

/-- 超次元机器人 银河破坏王（Superdimensional Robot Galaxy Destroyer）· 光属性 · 机械族 · 10 阶 · 攻 5000 / 守 2000 · 超量怪兽 · 效果怪兽 · 密码 66523544 · 起动效果

10星怪兽×3
①：1回合1次，把这张卡1个超量素材取除才能发动（对方不能对应这个效果的发动把魔法·陷阱卡发动）。对方场上的魔法·陷阱卡全部破坏。

3 Level 10 monsters
Once per turn: You can detach 1 material from this card; destroy all Spells and Traps your opponent controls. Your opponent cannot activate Spell/Trap Cards in response to this effect's activation. -/
def superdimensionalRobotGalaxyDestroyer : Card :=
  { name := "超次元机器人 银河破坏王", kind := .monster { level := 0, atk := 5000, dfn := 2000, race := .machine, attr := .light, ignition := some { effect := .trig (.sweep { mine := false }), cost := .detach 1, once := true, limit := { opp := { spells := true, traps := true } } }, extra := some (.xyz 10 10 3 false {}) }, series := ["Galaxy", "Sparrow Family"] }

/-- 超重型炮塔列车 古斯塔夫最大炮（Superdreadnought Rail Cannon Gustav Max）· 地属性 · 机械族 · 10 阶 · 攻 3000 / 守 3000 · 超量怪兽 · 效果怪兽 · 密码 56910167 · 起动效果

10星怪兽×2
①：1回合1次，把这张卡1个超量素材取除才能发动。给与对方2000伤害。

2 Level 10 monsters
Once per turn: You can detach 1 material from this card; inflict 2000 damage to your opponent. -/
def superdreadnoughtRailCannonGustavMax : Card :=
  { name := "超重型炮塔列车 古斯塔夫最大炮", kind := .monster { level := 0, atk := 3000, dfn := 3000, race := .machine, attr := .earth, ignition := some { effect := .trig (.damage 2000 0), cost := .detach 1, once := true }, extra := some (.xyz 10 10 2 false {}) }, series := ["Train"] }

/-- 雷霆终结龙（Thunder End Dragon）· 光属性 · 龙族 · 8 阶 · 攻 3000 / 守 2000 · 超量怪兽 · 效果怪兽 · 密码 698785 · 起动效果

8星通常怪兽×2
1回合1次，把这张卡1个超量素材取除才能发动。这张卡以外的场上存在的怪兽全部破坏。

2 Level 8 Normal Monsters
Once per turn: You can detach 1 Xyz Material from this card; destroy all other monsters on the field. -/
def thunderEndDragon : Card :=
  { name := "雷霆终结龙", kind := .monster { level := 0, atk := 3000, dfn := 2000, race := .dragon, attr := .light, ignition := some { effect := .trig (.destroyMonsters true true { faceDown := true, others := true }), cost := .detach 1, once := true }, extra := some (.xyz 8 8 2 false { normal := true }) } }

/-- 龙卷龙（Tornado Dragon）· 风属性 · 幻龙族 · 4 阶 · 攻 2100 / 守 2000 · 超量怪兽 · 效果怪兽 · 密码 6983839 · 诱发即时效果

4星怪兽×2
①：自己·对方回合1次，把这张卡1个超量素材取除，以场上1张魔法·陷阱卡为对象才能发动。那张卡破坏。

2 Level 4 monsters
Once per turn (Quick Effect): You can detach 1 material from this card, then target 1 Spell/Trap on the field; destroy it. -/
def tornadoDragon : Card :=
  { name := "龙卷龙", kind := .monster { level := 0, atk := 2100, dfn := 2000, race := .wyrm, attr := .wind, quick := some { trigger := .free, effect := .removeSpellTrap false, once := true, detach := 1 }, extra := some (.xyz 4 4 2 false {}) }, series := ["Cyclone"] }

/-- 电影之骑士 盖亚剑士（Gaia Saber, the Lightning Shadow）· 地属性 · 机械族 · LINK-3（⬅⬇➡） · 攻 2600 · 连接怪兽 · 密码 67598234

怪兽2只以上

2+ monsters -/
def gaiaSaberTheLightningShadow : Card :=
  { name := "电影之骑士 盖亚剑士", kind := .monster { level := 0, atk := 2600, dfn := 0, race := .machine, attr := .earth, plain := true, extra := some (.link [.left, .bottom, .right] 2 true {}) }, series := ["Gaia Knight", "Saber"] }

/-- LAN喙嘴龙（LANphorhynchus）· 光属性 · 电子界族 · LINK-2（↙↘） · 攻 1200 · 连接怪兽 · 密码 77637979

怪兽2只

2 monsters -/
def lANphorhynchus : Card :=
  { name := "LAN喙嘴龙", kind := .monster { level := 0, atk := 1200, dfn := 0, race := .cyberse, attr := .light, plain := true, extra := some (.link [.bottomLeft, .bottomRight] 2 false {}) } }

/-- 流量幽灵（Traffic Ghost）· 暗属性 · 电子界族 · LINK-3（↙⬇↘） · 攻 1800 · 连接怪兽 · 密码 41248270

怪兽3只

3 monsters -/
def trafficGhost : Card :=
  { name := "流量幽灵", kind := .monster { level := 0, atk := 1800, dfn := 0, race := .cyberse, attr := .dark, plain := true, extra := some (.link [.bottomLeft, .bottom, .bottomRight] 3 false {}) } }

/-! ## 魔法 -/

/-- 「A」细胞增殖装置（"A" Cell Breeding Device）· 永续魔法 · 密码 34541863 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

每次自己的准备阶段给对方场上表侧表示存在的1只怪兽放置1个A指示物。

During each of your Standby Phases, put 1 A-Counter on 1 face-up monster your opponent controls. -/
def aCellBreedingDevice : Card :=
  { name := "「A」细胞增殖装置", kind := .spell .continuous .nothing }

/-- 独奏的第1乐章（1st Movement Solo）· 通常魔法 · 密码 44256816

「独奏的第1乐章」在1回合只能发动1张，这张卡发动的回合，自己不是「幻奏」怪兽不能特殊召唤。
①：自己场上没有怪兽存在的场合才能发动。从手卡·卡组把1只4星以下的「幻奏」怪兽特殊召唤。

If you control no monsters: Special Summon 1 Level 4 or lower "Melodious" monster from your hand or Deck. You can only activate 1 "1st Movement Solo" per turn. You cannot Special Summon monsters during the turn you activate this card, except "Melodious" monsters. -/
def c1stMovementSolo : Card :=
  { name := "独奏的第1乐章", kind := .spell .normal (.summonCard .handOrDeck { series := some "Melodious", maxLevel := 4 } none), once := true, oath := { noSpecial := true, spExcept := some { series := some "Melodious" } }, ifNoMonsters := true }

/-- 加速之光（Accellight）· 通常魔法 · 密码 34838437

这个卡名的卡在1回合只能发动1张，这张卡发动的回合，自己不能通常召唤。
①：自己场上没有怪兽存在的场合才能发动。从卡组把4星以下的1只「光子」怪兽或者「银河」怪兽特殊召唤。

If you control no monsters: Special Summon 1 Level 4 or lower "Photon" or "Galaxy" monster from your Deck. You can only activate 1 "Accellight" per turn. You cannot Normal Summon/Set during the turn you activate this card. -/
def accellight : Card :=
  { name := "加速之光", kind := .spell .normal (.summonCard .deck { series := some "Photon", orSeries := some "Galaxy", maxLevel := 4 } none), once := true, oath := { noNormal := true }, ifNoMonsters := true }

/-- 酸性风暴（Acid Rain）· 通常魔法 · 密码 21323861

场上表侧表示存在的机械族怪兽全部破坏。

Destroy all Machine monsters on the field. -/
def acidRain : Card :=
  { name := "酸性风暴", kind := .spell .normal (.destroyMonsters true true { races := [.machine] }), series := ["Type Destroyer"] }

/-- 酸雨（Acidic Downpour）· 场地魔法 · 密码 35956022

全部地属性怪兽的攻击力下降500，守备力上升400。

All EARTH monsters lose 500 ATK and gain 400 DEF. -/
def acidicDownpour : Card :=
  { name := "酸雨", kind := .spell .field .nothing (auras := [.stats { attrs := [.earth] } 0 500 400 0]) }

/-- 上级抽卡（Advance Draw）· 通常魔法 · 密码 51630558

把自己场上表侧表示存在的1只8星以上的怪兽解放发动。从自己卡组抽2张卡。

Tribute 1 face-up Level 8 or higher monster you control; draw 2 cards. -/
def advanceDraw : Card :=
  { name := "上级抽卡", kind := .spell .normal (.draw 2) (cost := .tribute 1 { minLevel := 8 }) }

/-- 上级召唤力（Advance Force）· 永续魔法 · 密码 38589847

只要这张卡在场上存在，7星以上的怪兽可以把1只5星以上的怪兽解放作上级召唤。

You can Tribute 1 Level 5 or higher monster to Tribute Summon a Level 7 or higher monster. -/
def advanceForce : Card :=
  { name := "上级召唤力", kind := .spell .continuous .nothing (auras := [.oneTribute { minLevel := 5 }]) }

/-- 亚马逊的斗志（Amazoness Fighting Spirit）· 永续魔法 · 密码 36100154

名字带有「亚马逊」的怪兽向持有比那个攻击力高的攻击力的怪兽攻击的场合，只在伤害计算时攻击怪兽的攻击力上升1000。

If your "Amazoness" monster attacks a monster with higher ATK, the attacking monster gains 1000 ATK during damage calculation only. -/
def amazonessFightingSpirit : Card :=
  { name := "亚马逊的斗志", kind := .spell .continuous .nothing (auras := [.clash { f := { series := some "Amazoness", side := some .mine }, role := some true, weaker := true, atkUp := 1000 }]), series := ["Amazoness"] }

/-- 古代的机械战车（Ancient Gear Tank）· 装备魔法 · 密码 37457534

名字带有「古代的机械」的怪兽才能装备。装备怪兽的攻击力上升600。这张卡被破坏送去墓地时，给与对方基本分600分伤害。

Equip only to an "Ancient Gear" monster. It gains 600 ATK. When this card is destroyed and sent to the Graveyard: Inflict 600 damage to your opponent. -/
def ancientGearTank : Card :=
  { name := "古代的机械战车", kind := .spell .equip (.attach { series := some "Ancient Gear" }) (auras := [.stats {} 600 0 0 0]), series := ["Ancient Gear"], leaveFx := some { effect := .damage 600 0, destroyed := true } }

/-- 古代的整备场（Ancient Gear Workshop）· 通常魔法 · 密码 59811955

①：以自己墓地1只「古代的机械」怪兽为对象才能发动。那只怪兽加入手卡。

Target 1 "Ancient Gear" monster in your Graveyard; add that target to your hand. -/
def ancientGearWorkshop : Card :=
  { name := "古代的整备场", kind := .spell .normal (.recover { series := some "Ancient Gear" }), series := ["Ancient Gear"] }

/-- 古之叶（Ancient Leaf）· 通常魔法 · 密码 11830996

①：自己基本分是9000以上的场合，支付2000基本分才能发动。自己从卡组抽2张。

If you have 9000 or more Life Points, you can pay 2000 Life Points to draw 2 cards. -/
def ancientLeaf : Card :=
  { name := "古之叶", kind := .spell .normal (.draw 2) (cost := .payLP 2000), ifLP := some (.mineAtLeast 9000) }

/-- 古之规则（Ancient Rules）· 通常魔法 · 密码 10667321

从手卡把1只5星以上的通常怪兽特殊召唤。

Special Summon 1 Level 5 or higher Normal Monster from your hand. -/
def ancientRules : Card :=
  { name := "古之规则", kind := .spell .normal (.summonCard .hand { minLevel := 5, normal := true } none) }

/-- 喷水引擎（Aqua Jet）· 通常魔法 · 密码 7653207

①：以自己场上1只鱼族·海龙族·水族怪兽为对象才能发动。那只怪兽的攻击力上升1000。

Target 1 face-up Fish, Sea Serpent, or Aqua-Type monster you control; it gains 1000 ATK. -/
def aquaJet : Card :=
  { name := "喷水引擎", kind := .spell .normal (.pump { f := { races := [.fish, .seaSerpent, .aqua], side := some .mine }, n := 1000 }), series := ["Aqua Jet"] }

/-- 武装龙的霹雳（Armed Dragon Flash）· 速攻魔法 · 密码 34611551

这个卡名的卡在1回合只能发动1张。
①：从卡组把1只3星「武装龙」怪兽守备表示特殊召唤。

Special Summon 1 Level 3 "Armed Dragon" monster from your Deck in Defense Position. You can only activate 1 "Armed Dragon Flash" per turn. -/
def armedDragonFlash : Card :=
  { name := "武装龙的霹雳", kind := .spell .quick (.summonCard .deck { series := some "Armed Dragon", minLevel := 3, maxLevel := 3 } (some .defense)), series := ["Armed Dragon"], once := true }

/-- 一骑加势（Back-Up Rider）· 通常魔法 · 密码 68833958

①：以场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力直到回合结束时上升1500。

Target 1 face-up monster on the field; it gains 1500 ATK until the end of this turn. -/
def backUpRider : Card :=
  { name := "一骑加势", kind := .spell .normal (.pump { n := 1500 }) }

/-- 堕天使的追放（Banishment of the Darklords）· 通常魔法 · 密码 87112784

这个卡名的卡在1回合只能发动1张。
①：从卡组把「堕天使的追放」以外的1张「堕天使」卡加入手卡。

Add 1 "Darklord" card from your Deck to your hand, except "Banishment of the Darklords". You can only activate 1 "Banishment of the Darklords" per turn. -/
def banishmentOfTheDarklords : Card :=
  { name := "堕天使的追放", kind := .spell .normal (.search { series := some "Darklord", sort := .any, except := ["堕天使的追放"] } false false), series := ["Darklord"], once := true }

/-- 勇气的旗印（Banner of Courage）· 永续魔法 · 密码 10012614

①：只要这张卡在魔法与陷阱区域存在，自己场上的怪兽的攻击力只在自己战斗阶段内上升200。

All monsters you control gain 200 ATK during your Battle Phase only. -/
def bannerOfCourage : Card :=
  { name := "勇气的旗印", kind := .spell .continuous .nothing (auras := [.flux { f := { side := some .mine }, atkUp := 200, whens := [.battle true] }]) }

/-- 木鳞龙的鳞片（Barkion's Bark）· 通常魔法 · 密码 11813722

自己场上有名字带有「自然」的怪兽表侧表示存在的场合才能发动。这个回合，对方不能把陷阱卡发动。

Activate only if you control a face-up "Naturia" monster. Your opponent cannot activate Trap Cards this turn. -/
def barkionsBark : Card :=
  { name := "木鳞龙的鳞片", kind := .spell .normal (.gag false true { traps := true }), ifControl := [{ filter := { series := some "Naturia" } }] }

/-- 猛兽之齿（Beast Fangs）· 装备魔法 · 密码 46009906

兽族才能装备。1只装备怪兽的攻击力和守备力上升300。

A Beast-Type monster equipped with this card increases its ATK and DEF by 300 points. -/
def beastFangs : Card :=
  { name := "猛兽之齿", kind := .spell .equip (.attach { races := [.beast] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 恶魔镜的仪式（Beastly Mirror Ritual）· 仪式魔法 · 密码 81933259

「恶魔镜」降临必要。场上和手卡加起来总共6颗星以上的怪兽作祭品。

This card is used to Ritual Summon "Fiend's Mirror". You must also Tribute monsters from the field or your hand whose total Levels equal 6 or more. -/
def beastlyMirrorRitual : Card :=
  { name := "恶魔镜的仪式", kind := .spell .ritual (.ritual { name := some "恶魔镜" } false) }

/-- 混沌的仪式（Black Luster Ritual）· 仪式魔法 · 密码 55761792

「混沌战士」的降临必需。
①：从自己的手卡·场上把等级合计直到8以上的怪兽解放，从手卡把「混沌战士」仪式召唤。

This card is used to Ritual Summon "Black Luster Soldier". You must also Tribute monsters from your hand or field whose total Levels equal 8 or more. -/
def blackLusterRitual : Card :=
  { name := "混沌的仪式", kind := .spell .ritual (.ritual { name := some "混沌战士" } false), series := ["Chaos"] }

/-- 混沌-黑魔术的仪式（Black Magic Ritual）· 仪式魔法 · 密码 76792184

「黑混沌之魔术师」的降临必需。必须从自己的手卡·场上把等级合计直到8以上的怪兽解放。

This card is used to Ritual Summon "Magician of Black Chaos". You must also Tribute monsters from your hand or field whose total Levels equal 8 or more. -/
def blackMagicRitual : Card :=
  { name := "混沌-黑魔术的仪式", kind := .spell .ritual (.ritual { name := some "黑混沌之魔术师" } false), series := ["Chaos"] }

/-- 黑项链（Black Pendant）· 装备魔法 · 密码 65169794

①：装备怪兽的攻击力上升500。
②：这张卡从场上送去墓地的场合发动。给与对方500伤害。

The equipped monster gains 500 ATK. When this card is sent from the field to the Graveyard: Inflict 500 damage to your opponent. -/
def blackPendant : Card :=
  { name := "黑项链", kind := .spell .equip (.attach {}) (auras := [.stats {} 500 0 0 0]), leaveFx := some { effect := .damage 500 0 } }

/-- 黑翼射击（Black-Winged Strafe）· 通常魔法 · 密码 67779172

从手卡把1只名字带有「黑羽」的怪兽送去墓地，选择对方场上守备表示存在的1只怪兽发动。选择的怪兽送去墓地。

Send 1 "Blackwing" monster from your hand to the Graveyard to select 1 Defense Position monster your opponent controls. Send that monster to the Graveyard. -/
def blackWingedStrafe : Card :=
  { name := "黑翼射击", kind := .spell .normal (.sendMonster { f := { side := some .opp, defense := some true, faceDown := true } }) (cost := .discard 1 { series := some "Blackwing" }), sendCost := true }

/-- 『攻击』封禁（Block Attack）· 通常魔法 · 密码 25880422

指定的对方场上的1只表侧表示的怪兽转为守备表示。

Target 1 face-up Attack Position monster your opponent controls; change that target to face-up Defense Position. -/
def blockAttack : Card :=
  { name := "『攻击』封禁", kind := .spell .normal (.repos false true { atk := true }) }

/-- 蓝色药剂（Blue Medicine）· 通常魔法 · 密码 20871001

①：自己回复400基本分。

Increase your Life Points by 400 points. -/
def blueMedicine : Card :=
  { name := "蓝色药剂", kind := .spell .normal (.gainLP 400) }

/-- 破天荒之风（Blustering Winds）· 通常魔法 · 密码 22346472

选择自己场上表侧表示存在的1只怪兽发动。选择的怪兽的攻击力·守备力直到下次的自己的准备阶段时上升1000。

Target 1 face-up monster you control; it gains 1000 ATK and DEF until your next Standby Phase. -/
def blusteringWinds : Card :=
  { name := "破天荒之风", kind := .spell .normal (.pump { f := { side := some .mine }, n := 1000, dfn := true }) }

/-- 篝火（Bonfire）· 通常魔法 · 密码 85106525

这个卡名的卡在1回合只能发动1张。
①：从卡组把1只4星以下的炎族怪兽加入手卡。

Add 1 Level 4 or lower Pyro monster from your Deck to your hand. You can only activate 1 "Bonfire" per turn. -/
def bonfire : Card :=
  { name := "篝火", kind := .spell .normal (.search { races := [.pyro], maxLevel := 4 } false false), once := true }

/-- 月之书（Book of Moon）· 速攻魔法 · 密码 14087893

①：以场上1只表侧表示怪兽为对象才能发动。那只怪兽变成里侧守备表示。

Target 1 face-up monster on the field; change that target to face-down Defense Position. -/
def bookOfMoon : Card :=
  { name := "月之书", kind := .spell .quick .toFaceDown, series := ["Book of"] }

/-- 秘术之书（Book of Secret Arts）· 装备魔法 · 密码 91595718

魔法师族怪兽才能装备。装备怪兽的攻击力·守备力上升300。

A Spellcaster-Type monster equipped with this card increases its ATK and DEF by 300 points. -/
def bookOfSecretArts : Card :=
  { name := "秘术之书", kind := .spell .equip (.attach { races := [.spellcaster] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 太阳之书（Book of Taiyou）· 通常魔法 · 密码 38699854

①：以场上1只里侧表示怪兽为对象才能发动。那只里侧表示怪兽变成表侧攻击表示。

Target 1 face-down monster on the field; change that target to face-up Attack Position. -/
def bookOfTaiyou : Card :=
  { name := "太阳之书", kind := .spell .normal (.repos true true { down := some true }), series := ["Book of"] }

/-- 洗脑（Brain Control）· 通常魔法 · 密码 87910978

①：支付800基本分，以对方场上1只可以通常召唤的表侧表示怪兽为对象才能发动。那只表侧表示怪兽的控制权直到结束阶段得到。

Pay 800 LP, then target 1 face-up monster your opponent controls that can be Normal Summoned/Set; take control of that target until the End Phase. -/
def brainControl : Card :=
  { name := "洗脑", kind := .spell .normal (.control {} { only := .summonable }) (cost := .payLP 800) }

/-- 褒誉之息吹（Breath of Acclamation）· 仪式魔法 · 密码 44221928

风属性仪式怪兽的降临必需。
①：等级合计直到变成和仪式召唤的怪兽相同为止，把自己的手卡·场上的怪兽解放，从手卡把1只风属性仪式怪兽仪式召唤。

This card can be used to Ritual Summon any WIND Ritual Monster. You must also Tribute monsters from your hand or field whose total Levels exactly equal the Level of the Ritual Monster you Ritual Summon. -/
def breathOfAcclamation : Card :=
  { name := "褒誉之息吹", kind := .spell .ritual (.ritual { attrs := [.wind] } true) }

/-- 神之息吹（Breath of Light）· 通常魔法 · 密码 20101223

场上表侧表示存在的岩石族怪兽全部破坏。

Destroy all face-up Rock-Type monsters on the field. -/
def breathOfLight : Card :=
  { name := "神之息吹", kind := .spell .normal (.destroyMonsters true true { races := [.rock] }), series := ["Type Destroyer"] }

/-- 折断的竹光（Broken Bamboo Sword）· 装备魔法 · 密码 41587307

①：装备怪兽的攻击力上升0。

The equipped monster gains 0 ATK. -/
def brokenBambooSword : Card :=
  { name := "折断的竹光", kind := .spell .equip (.attach {}) (auras := [.stats {} 0 0 0 0]), series := ["Bamboo Sword"] }

/-- 强者的苦痛（Burden of the Mighty）· 永续魔法 · 密码 44947065

①：对方场上的怪兽的攻击力下降那怪兽的等级×100。

Each face-up monster your opponent controls loses 100 ATK x its own Level. -/
def burdenOfTheMighty : Card :=
  { name := "强者的苦痛", kind := .spell .continuous .nothing (auras := [.flux { f := { side := some .opp }, atkDown := 100, per := some { f := {}, me := true, sum := some .level } }]) }

/-- 灼热之枪（Burning Spear）· 装备魔法 · 密码 18937875

炎属性的怪兽才能装备。装备的怪兽攻击力上升400，守备力下降200。

A FIRE monster equipped with this card increases its ATK by 400 points and decreases its DEF by 200 points. -/
def burningSpear : Card :=
  { name := "灼热之枪", kind := .spell .equip (.attach { attrs := [.fire] }) (auras := [.stats {} 400 0 0 200]), series := ["Attribute Booster"] }

/-- 手札抹杀（Card Destruction）· 通常魔法 · 密码 72892473

①：有手卡的玩家把那些手卡全部丢弃。那之后，那些玩家抽出自身丢弃的数量。

Both players discard as many cards as possible from their hands, then each player draws the same number of cards they discarded. -/
def cardDestruction : Card :=
  { name := "手札抹杀", kind := .spell .normal (.handReset none) }

/-- 卡片反转者（Card Rotator）· 通常魔法 · 密码 72767833

把1张手卡送去墓地发动。把对方场上存在的全部怪兽的表示形式改变。

Send 1 card from your hand to the Graveyard. Change the battle positions of all monsters your opponent controls. (Face-down Defense Position monsters are flipped to face-up Attack Position.) -/
def cardRotator : Card :=
  { name := "卡片反转者", kind := .spell .normal (.positions false true { atk := true, dfn := true, down := some true }) (cost := .discard 1), sendCost := true }

/-- 卡片商人（Card Trader）· 永续魔法 · 密码 48712195 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己的准备阶段时可以让1张手卡回到卡组，从自己卡组抽1张卡。这个效果1回合只能使用1次。

Once per turn, during your Standby Phase: You can shuffle 1 card from your hand into the Deck; draw 1 card. -/
def cardTrader : Card :=
  { name := "卡片商人", kind := .spell .continuous .nothing }

/-- 削命的宝札（Card of Demise）· 通常魔法 · 密码 59750328 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这个卡名的卡在1回合只能发动1张，这张卡发动的回合，自己不能把怪兽特殊召唤。
①：自己直到手卡变成3张为止从卡组抽卡。这张卡的发动后，直到回合结束时对方受到的全部伤害变成0。这个回合的结束阶段，自己手卡全部送去墓地。

Draw until you have 3 cards in your hand, also for the rest of this turn after this card resolves, your opponent takes no damage. During the End Phase of this turn, send your entire hand to the GY. You can only activate 1 "Card of Demise" per turn. You cannot Special Summon during the turn you activate this card. -/
def cardOfDemise : Card :=
  { name := "削命的宝札", kind := .spell .normal (.drawTo 3 true), series := ["Treasure Cards"], once := true, oath := { noSpecial := true }, mercy := true }

/-- 黑羽之宝札（Cards for Black Feathers）· 通常魔法 · 密码 4168871

从手卡把1只名字带有「黑羽」的怪兽从游戏中除外发动。从自己卡组抽2张卡。这张卡发动的回合，自己不能把怪兽特殊召唤。「黑羽之宝札」在1回合只能发动1张。

Banish 1 "Blackwing" monster from your hand; draw 2 cards. You cannot Special Summon during the turn you activate this card. You can only activate 1 "Cards for Black Feathers" per turn. -/
def cardsForBlackFeathers : Card :=
  { name := "黑羽之宝札", kind := .spell .normal (.draw 2) (cost := .banish 1 { series := some "Blackwing" }), series := ["Treasure Cards"], once := true, oath := { noSpecial := true } }

/-- 心变（Change of Heart）· 通常魔法 · 密码 4031928

①：以对方场上1只怪兽为对象才能发动。那只怪兽的控制权直到结束阶段得到。

Target 1 monster your opponent controls; take control of it until the End Phase. -/
def changeOfHeart : Card :=
  { name := "心变", kind := .spell .normal (.control { faceDown := true }) }

/-- 混沌之种（Chaos Seed）· 通常魔法 · 密码 76766706

自己场上有光属性以及暗属性怪兽存在的场合，选择除外的1只自己的光属性或者暗属性的战士族怪兽才能发动。选择的怪兽加入手卡。「混沌之种」在1回合只能发动1张。

If you control both LIGHT and DARK monster(s): You can target 1 of your banished LIGHT or DARK Warrior-Type monsters; add it to your hand. You can only activate 1 "Chaos Seed" per turn. -/
def chaosSeed : Card :=
  { name := "混沌之种", kind := .spell .normal (.recover { attrs := [.light, .dark], races := [.warrior] } .banished), once := true, ifControl := [{ filter := { attrs := [.light] } }, { filter := { attrs := [.dark] } }] }

/-- 光之援军（Charge of the Light Brigade）· 通常魔法 · 密码 94886282

①：从自己卡组上面把3张卡送去墓地才能发动。从卡组把1只4星以下的「光道」怪兽加入手卡。

Send the top 3 cards of your Deck to the GY; add 1 Level 4 or lower "Lightsworn" monster from your Deck to your hand. -/
def chargeOfTheLightBrigade : Card :=
  { name := "光之援军", kind := .spell .normal (.search { series := some "Lightsworn", maxLevel := 4 } false false) (cost := .mill 3) }

/-- 圣域歌声（Chorus of Sanctuary）· 场地魔法 · 密码 81380218

全部守备表示的怪兽守备力上升500。

Increase the DEF of all Defense Position monsters by 500 points. -/
def chorusOfSanctuary : Card :=
  { name := "圣域歌声", kind := .spell .field .nothing (auras := [.stats { defense := some true } 0 0 500 0]) }

/-- 先史遗产-金字塔眼板（Chronomaly Pyramid Eye Tablet）· 永续魔法 · 密码 26345570

自己场上的名字带有「先史遗产」的怪兽的攻击力上升800。

All "Chronomaly" monsters you control gain 800 ATK. -/
def chronomalyPyramidEyeTablet : Card :=
  { name := "先史遗产-金字塔眼板", kind := .spell .continuous .nothing (auras := [.stats { series := some "Chronomaly", side := some .mine } 800 0 0 0]), series := ["Chronomaly"] }

/-- 地狱联盟（Chthonian Alliance）· 装备魔法 · 密码 46910446

场上每有1只表侧表示存在的和装备怪兽同名的怪兽，装备怪兽攻击力上升800。

The equipped monster gains 800 ATK for each other face-up monster on the field that has the same name it does. -/
def chthonianAlliance : Card :=
  { name := "地狱联盟", kind := .spell .equip (.attach {}) (auras := [.flux { atkUp := 800, per := some { f := {}, myField := true, oppField := true, other := true, sameName := true } }]), series := ["Chthonian"] }

/-- 云魔物的阵雨（Cloudian Squall）· 永续魔法 · 密码 90135989 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

每次自己的准备阶段时给场上表侧表示存在的全部怪兽放置1个雾指示物。

Once per turn, during your Standby Phase: Place 1 Fog Counter on each face-up monster on the field. -/
def cloudianSquall : Card :=
  { name := "云魔物的阵雨", kind := .spell .continuous .nothing, series := ["Cloudian"] }

/-- 大寒气（Cold Feet）· 速攻魔法 · 密码 40383551

这个回合，自己不能作魔法·陷阱卡的效果使用以及发动·盖放。

You cannot activate, Set, or use the effects of any Spell/Trap Cards this turn. -/
def coldFeet : Card :=
  { name := "大寒气", kind := .spell .quick (.gag true false { spells := true, traps := true, spellFx := true }) }

/-- 诱发之舞（Commencement Dance）· 仪式魔法 · 密码 43417563

「舞蹈战士」的降临必需。若不从场地和手卡把等级直到6以上的卡作为祭品，则「舞蹈战士」不能降临。

This card is used to Ritual Summon "Performance of Sword". You must also Tribute monsters from your hand or field whose total Levels equal 6 or more. -/
def commencementDance : Card :=
  { name := "诱发之舞", kind := .spell .ritual (.ritual { name := some "舞蹈战士" } false) }

/-- 与奈落的契约（Contract with the Abyss）· 仪式魔法 · 密码 69035382

暗属性仪式怪兽的降临必需。
①：等级合计直到变成和仪式召唤的怪兽相同为止，把自己的手卡·场上的怪兽解放，从手卡把1只暗属性仪式怪兽仪式召唤。

This card can be used to Ritual Summon any DARK Ritual Monster. You must also Tribute monsters from your hand or field whose total Levels exactly equal the Level of the Ritual Monster you Ritual Summon. -/
def contractWithTheAbyss : Card :=
  { name := "与奈落的契约", kind := .spell .ritual (.ritual { attrs := [.dark] } true) }

/-- 宇宙旋风（Cosmic Cyclone）· 速攻魔法 · 密码 8267140

①：支付1000基本分，以场上1张魔法·陷阱卡为对象才能发动。那张卡除外。

Pay 1000 LP, then target 1 Spell/Trap on the field; banish it. -/
def cosmicCyclone : Card :=
  { name := "宇宙旋风", kind := .spell .quick (.removeSpellTrap true) (cost := .payLP 1000), series := ["Cyclone"] }

/-- 虏获装置（Creature Seizure）· 通常魔法 · 密码 15305240

双方选择自己场上怪兽各1只，那些怪兽的控制权交换。但是这张卡的控制者必须选择自己场上表侧表示存在的通常怪兽。

Each player gives their opponent control of 1 of their monsters (controller's choice). You must choose a face-up Normal Monster. -/
def creatureSeizure : Card :=
  { name := "虏获装置", kind := .spell .normal (.trade { type := some .normal } true) }

/-- 强制转移（Creature Swap）· 通常魔法 · 密码 31036355

①：双方玩家各自选自身场上1只怪兽。那2只怪兽的控制权交换。这个回合，那些怪兽不能把表示形式变更。

Each player chooses 1 monster they control and switches control of those monsters with each other. Those monsters cannot change their battle positions for the rest of this turn. -/
def creatureSwap : Card :=
  { name := "强制转移", kind := .spell .normal (.trade { faceDown := true } false true) }

/-- 偷偷靠近的黑暗（Creeping Darkness）· 通常魔法 · 密码 78811937

把自己墓地2只暗属性怪兽从游戏中除外发动。从卡组把1只暗属性·4星怪兽加入手卡。

Banish 2 DARK monsters from your GY; add 1 Level 4 DARK monster from your Deck to your hand. -/
def creepingDarkness : Card :=
  { name := "偷偷靠近的黑暗", kind := .spell .normal (.search { attrs := [.dark], minLevel := 4, maxLevel := 4 } false false) (cost := .banishGY 2 { attrs := [.dark] }) }

/-- 圣像骑士的晨曲（Crusadia Power）· 速攻魔法 · 密码 96434581

这个卡名的卡在1回合只能发动1张。
①：以自己场上1只「圣像骑士」怪兽为对象才能发动。这个回合，那只「圣像骑士」怪兽不受自身以外的卡的效果影响。

Target 1 "Crusadia" monster you control; that "Crusadia" monster is unaffected by card effects this turn, except its own. You can only activate 1 "Crusadia Power" per turn. -/
def crusadiaPower : Card :=
  { name := "圣像骑士的晨曲", kind := .spell .quick (.pump { f := { series := some "Crusadia", side := some .mine }, n := 0, immune := some {} }), series := ["Crusadia"], once := true }

/-- 水晶阵·潜能（Crystolic Potential）· 场地魔法 · 密码 3576031 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：自己场上的「水晶机巧」怪兽的攻击力·守备力上升300。
②：自己·对方的结束阶段才能发动。自己从卡组抽出这个回合自己同调召唤的「水晶机巧」同调怪兽的数量。

All "Crystron" monsters you control gain 300 ATK and DEF. Once per turn, during the End Phase: You can draw cards equal to the number of "Crystron" Synchro Monsters you Synchro Summoned this turn. -/
def crystolicPotential : Card :=
  { name := "水晶阵·潜能", kind := .spell .field .nothing (auras := [.stats { series := some "Crystron", side := some .mine } 300 0 300 0]) }

/-- 六武众之理（Cunning of the Six Samurai）· 速攻魔法 · 密码 27178262

把自己场上表侧表示存在的1只名字带有「六武众」的怪兽送去墓地才能发动。选择自己或者对方的墓地1只名字带有「六武众」的怪兽在自己场上特殊召唤。

Send 1 face-up "Six Samurai" monster you control to the Graveyard, then target 1 "Six Samurai" monster in either player's Graveyard; Special Summon that target. -/
def cunningOfTheSixSamurai : Card :=
  { name := "六武众之理", kind := .spell .quick (.reborn false { series := some "Six Samurai" }) (cost := .tribute 1 { series := some "Six Samurai" } false true), series := ["Six Samurai"] }

/-- 假面魔兽的仪式（Curse of the Masked Beast）· 仪式魔法 · 密码 94377247

「假面魔兽 鬼面修道士」的降临必需。
①：从自己的手卡·场上把等级合计直到8以上的怪兽解放，从手卡把「假面魔兽 鬼面修道士」仪式召唤。

This card is used to Ritual Summon "The Masked Beast". You must also Tribute monsters from your hand or field whose total Levels equal 8 or more. -/
def curseOfTheMaskedBeast : Card :=
  { name := "假面魔兽的仪式", kind := .spell .ritual (.ritual { name := some "假面魔兽 鬼面修道士" } false), series := ["Mask"] }

/-- 电子紧身衣（Cyber Shield）· 装备魔法 · 密码 63224564

「鹰身女郎」或「鹰身女郎三姐妹」才能装备。
①：装备怪兽的攻击力上升500。

Equip only to "Harpie Lady" or "Harpie Lady Sisters". It gains 500 ATK. -/
def cyberShield : Card :=
  { name := "电子紧身衣", kind := .spell .equip (.attach { names := ["鹰身女郎", "鹰身女郎三姐妹"] }) (auras := [.stats {} 500 0 0 0]), series := ["Cyber"] }

/-- 电脑网交叉清除（Cynet Crosswipe）· 速攻魔法 · 密码 77449773

①：把自己场上1只电子界族怪兽解放，以场上1张卡为对象才能发动。那张卡破坏。

Tribute 1 Cyberse monster, then target 1 card on the field; destroy it. -/
def cynetCrosswipe : Card :=
  { name := "电脑网交叉清除", kind := .spell .quick (.destroyCard {}) (cost := .tribute 1 { races := [.cyberse], faceDown := true }), series := ["Cynet"] }

/-- 电脑网挖矿（Cynet Mining）· 通常魔法 · 密码 57160136

这个卡名的卡在1回合只能发动1张。
①：把1张手卡送去墓地才能发动。从卡组把1只4星以下的电子界族怪兽加入手卡。

Send 1 card from your hand to the GY; add 1 Level 4 or lower Cyberse monster from your Deck to your hand. You can only activate 1 "Cynet Mining" per turn. -/
def cynetMining : Card :=
  { name := "电脑网挖矿", kind := .spell .normal (.search { races := [.cyberse], maxLevel := 4 } false false) (cost := .discard 1), series := ["Cynet"], once := true, sendCost := true }

/-- 异次元复活（D.D.R. - Different Dimension Reincarnation）· 装备魔法 · 密码 9622164

①：丢弃1张手卡，以除外的1只自己怪兽为对象才能把这张卡发动。那只怪兽攻击表示特殊召唤，把这张卡装备。这张卡从场上离开时那只怪兽破坏。

Discard 1 card, then target 1 of your banished monsters; Special Summon it in Attack Position, and equip it with this card. When this card leaves the field, destroy that monster. -/
def dDRDifferentDimensionReincarnation : Card :=
  { name := "异次元复活", kind := .spell .equip (.reborn true (pile := .banished)) (cost := .discard 1), series := ["D.D."], bond := { always := true } }

/-- 黑·魔·导·爆·裂·破（Dark Burning Attack）· 通常魔法 · 密码 49702428

①：自己场上有「黑魔术少女」怪兽存在的场合才能发动。对方场上的表侧表示怪兽全部破坏。

If you control a "Dark Magician Girl" monster: Destroy all face-up monsters your opponent controls. -/
def darkBurningAttack : Card :=
  { name := "黑·魔·导·爆·裂·破", kind := .spell .normal (.destroyMonsters false true {}), series := ["Signature move"], ifControl := [{ filter := { series := some "Dark Magician Girl" } }] }

/-- 黑·爆·裂·破·魔·导（Dark Burning Magic）· 速攻魔法 · 密码 75190122

①：原本卡名是「黑魔术师」和「黑魔术少女」的怪兽在自己场上各存在的场合才能发动。对方场上的卡全部破坏。

If you control monsters whose original names are "Dark Magician" and "Dark Magician Girl": Destroy all cards your opponent controls. -/
def darkBurningMagic : Card :=
  { name := "黑·爆·裂·破·魔·导", kind := .spell .quick (.sweep { mine := false, monsters := true }), series := ["Signature move"], ifControl := [{ filter := { name := some "黑魔术师" } }, { filter := { name := some "黑魔术少女" } }] }

/-- 暗黑都市（Dark City）· 场地魔法 · 密码 53527835

①：「命运英雄」怪兽向持有比那个攻击力高的攻击力的怪兽攻击的场合，攻击怪兽的攻击力只在伤害计算时上升1000。

If a "Destiny HERO" monster attacks a monster with a higher ATK, the attacking monster gains 1000 ATK during damage calculation only. -/
def darkCity : Card :=
  { name := "暗黑都市", kind := .spell .field .nothing (auras := [.clash { f := { series := some "Destiny HERO" }, role := some true, weaker := true, atkUp := 1000 }]) }

/-- 黑核（Dark Core）· 通常魔法 · 密码 70231910

丢弃1张手卡。将场上1只表侧表示的怪兽从游戏中除外。

Discard 1 card, then target 1 face-up monster on the field; banish that target. -/
def darkCore : Card :=
  { name := "黑核", kind := .spell .normal (.destroyCard { spellTraps := false, faceDown := false } true) (cost := .discard 1) }

/-- 暗能量（Dark Energy）· 装备魔法 · 密码 4614116

恶魔族怪兽才能装备。
①：装备怪兽的攻击力·守备力上升300。

Equip only to a Fiend monster. It gains 300 ATK/DEF. -/
def darkEnergy : Card :=
  { name := "暗能量", kind := .spell .equip (.attach { races := [.fiend] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 黑洞（Dark Hole）· 通常魔法 · 密码 53129443

①：场上的怪兽全部破坏。

Destroy all monsters on the field. -/
def darkHole : Card :=
  { name := "黑洞", kind := .spell .normal (.destroyMonsters true true), series := ["Hole"] }

/-- 黑·魔·导（Dark Magic Attack）· 通常魔法 · 密码 2314238

①：自己场上有「黑魔术师」存在的场合才能发动。对方场上的魔法·陷阱卡全部破坏。

If you control "Dark Magician": Destroy all Spells and Traps your opponent controls. -/
def darkMagicAttack : Card :=
  { name := "黑·魔·导", kind := .spell .normal (.destroySpellTraps false true), series := ["Signature move"], ifControl := [{ filter := { name := some "黑魔术师" } }] }

/-- 黑魔术的帷幕（Dark Magic Veil）· 通常魔法 · 密码 82404868

①：支付1000基本分才能发动。从自己的手卡·墓地选1只魔法师族·暗属性怪兽特殊召唤。

Pay 1000 LP; Special Summon 1 DARK Spellcaster-Type monster from your hand or Graveyard. -/
def darkMagicVeil : Card :=
  { name := "黑魔术的帷幕", kind := .spell .normal (.summonCard .handOrGrave { attrs := [.dark], races := [.spellcaster] } none) (cost := .payLP 1000) }

/-- 暗黑灭绝切割（Dark Mambele）· 通常魔法 · 密码 41722932

自己场上有暗属性怪兽3只以上存在的场合才能发动。选择场上表侧表示存在的1张卡从游戏中除外。

If you control 3 or more DARK monsters: Target 1 face-up card on the field; banish that target. -/
def darkMambele : Card :=
  { name := "暗黑灭绝切割", kind := .spell .normal (.destroyCard { faceDown := false } true), series := ["Signature move"], ifControl := [{ filter := { attrs := [.dark] }, count := 3 }] }

/-- 冥王结界波（Dark Ruler No More）· 通常魔法 · 密码 54693926

不能对应这张卡的发动让怪兽的效果发动。
①：对方场上的全部表侧表示怪兽的效果直到回合结束时无效化。这张卡的发动后，直到回合结束时对方受到的全部伤害变成0。

Negate the effects of face-up monsters your opponent currently controls, until the end of this turn, also for the rest of this turn after this card resolves, your opponent takes no damage. Neither player can activate monster effects in response to this card's activation. -/
def darkRulerNoMore : Card :=
  { name := "冥王结界波", kind := .spell .normal (.raise { mine := false, opp := true, n := 0, need := true, negate := true, live := true }), limit := { mine := { monsters := true }, opp := { monsters := true } }, mercy := true }

/-- 暗黑界的取引（Dark World Dealings）· 通常魔法 · 密码 74117290

①：双方各自从卡组抽1张。那之后，抽卡的玩家选自身1张手卡丢弃。

Each player draws 1 card, then each player discards 1 card. -/
def darkWorldDealings : Card :=
  { name := "暗黑界的取引", kind := .spell .normal (.deal { first := 1, lose := 1 }), series := ["Dark World"] }

/-- 暗黑界的书物（Dark World Grimoire）· 永续魔法 · 密码 61623148 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己的结束阶段时手卡数量限制把手卡丢弃去墓地的场合，若那之中包含有怪兽卡可以只把1只在自己场上特殊召唤。

During your End Phase, if you discard a monster(s) to the Graveyard because you had more cards than your hand size limit: You can target 1 of those monsters; Special Summon that target. -/
def darkWorldGrimoire : Card :=
  { name := "暗黑界的书物", kind := .spell .continuous .nothing, series := ["Dark World"] }

/-- 暗之拜访（Darkness Approaches）· 通常魔法 · 密码 80168720

丢弃2张手卡。选择表侧表示的1只怪兽，变成里侧守备表示。

Discard 2 cards from your hand. Select 1 face-up monster and change it to face-down Defense Position. -/
def darknessApproaches : Card :=
  { name := "暗之拜访", kind := .spell .normal .toFaceDown (cost := .discard 2) }

/-- 深海咏叹调（Deep Sea Aria）· 通常魔法 · 密码 72060415

这个卡名的卡在1回合只能发动1张。
①：从自己墓地把1只水属性怪兽除外才能发动。从卡组把1只4星以下的海龙族怪兽加入手卡。

Banish 1 WATER monster from your GY; add 1 Level 4 or lower Sea Serpent monster from your Deck to your hand. You can only activate 1 "Deep Sea Aria" per turn. -/
def deepSeaAria : Card :=
  { name := "深海咏叹调", kind := .spell .normal (.search { races := [.seaSerpent], maxLevel := 4 } false false) (cost := .banishGY 1 { attrs := [.water] }), series := ["Deep Sea"], once := true }

/-- 死之合唱（Des Croaking）· 通常魔法 · 密码 44883830

自己场上有3只「死亡青蛙」表侧表示存在时才能发动。对方场上存在的卡全部破坏。

Activate only while you control 3 face-up "Des Frogs". Destroy all cards your opponent controls. -/
def desCroaking : Card :=
  { name := "死之合唱", kind := .spell .normal (.sweep { mine := false, monsters := true }), ifControl := [{ filter := { name := some "死亡青蛙" }, count := 3 }] }

/-- 命运抽卡（Destiny Draw）· 通常魔法 · 密码 45809008

①：从手卡丢弃1张「命运英雄」卡才能发动。自己从卡组抽2张。

Discard 1 "Destiny HERO" card; draw 2 cards. -/
def destinyDraw : Card :=
  { name := "命运抽卡", kind := .spell .normal (.draw 2) (cost := .discard 1 { series := some "Destiny HERO", sort := .any }) }

/-- 治疗之神 迪安·凯特（Dian Keto the Cure Master）· 通常魔法 · 密码 84257639

①：自己回复1000基本分。

Increase your Life Points by 1000 points. -/
def dianKetoTheCureMaster : Card :=
  { name := "治疗之神 迪安·凯特", kind := .spell .normal (.gainLP 1000) }

/-- 雾动阵·输力（Dinomic Powerload）· 场地魔法 · 密码 41128647

①：场上的「雾动机龙」怪兽的攻击力·守备力上升300。
②：自己的「雾动机龙」怪兽进行战斗的场合，对方直到伤害步骤结束时魔法·陷阱·怪兽的效果不能发动。

All "Dinomist" monsters on the field gain 300 ATK and DEF. If a "Dinomist" monster you control battles, your opponent cannot activate cards or effects until the end of the Damage Step. -/
def dinomicPowerload : Card :=
  { name := "雾动阵·输力", kind := .spell .field .nothing (auras := [.stats { series := some "Dinomist" } 300 0 300 0, .gag (.battles { series := some "Dinomist" }) { spells := true, traps := true, quickPlays := true, counters := true, monsters := true, spellFx := true }]) }

/-- 二重旋风（Double Cyclone）· 速攻魔法 · 密码 75652080

①：以自己场上1张魔法·陷阱卡和对方场上1张魔法·陷阱卡为对象才能发动。那些卡破坏。

Target 1 Spell/Trap you control and 1 Spell/Trap your opponent controls; destroy them. -/
def doubleCyclone : Card :=
  { name := "二重旋风", kind := .spell .quick (.destroyCards [{ monsters := false, side := some .mine }, { monsters := false, side := some .opp }]), series := ["Cyclone"] }

/-- 龙之秘宝（Dragon Treasure）· 装备魔法 · 密码 1435851

龙族才能装备。1只装备怪兽的攻击力·守备力上升300。

A Dragon-Type monster equipped with this card increases its ATK and DEF by 300 points. -/
def dragonTreasure : Card :=
  { name := "龙之秘宝", kind := .spell .equip (.attach { races := [.dragon] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 龙棋战术（Dragonic Tactics）· 通常魔法 · 密码 72549351

把自己场上存在的2只龙族怪兽解放发动。从自己卡组把1只8星的龙族怪兽特殊召唤。

Tribute 2 Dragon monsters; Special Summon 1 Level 8 Dragon monster from your Deck. -/
def dragonicTactics : Card :=
  { name := "龙棋战术", kind := .spell .normal (.summonCard .deck { races := [.dragon], minLevel := 8, maxLevel := 8 } none) (cost := .tribute 2 { races := [.dragon], faceDown := true }) }

/-- 沙尘之结界（Dust Barrier）· 永续魔法 · 密码 31476755 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

场上所有以表侧表示存在的通常怪兽不受对方魔法卡效果的影响。在这张卡发动后的第2个自己的准备阶段时，这张卡被破坏。

Face-up Normal Monsters on the field are unaffected by your opponent's Spell Cards. This card is destroyed during your second Standby Phase after activation. -/
def dustBarrier : Card :=
  { name := "沙尘之结界", kind := .spell .continuous .nothing (auras := [.exempt { normal := true, immune := { foe := true, kinds := [.spell] } }]) }

/-- E-紧急呼唤（E - Emergency Call）· 通常魔法 · 密码 213326

①：从卡组把1只「元素英雄」怪兽加入手卡。

Add 1 "Elemental HERO" monster from your Deck to your hand. -/
def eEmergencyCall : Card :=
  { name := "E-紧急呼唤", kind := .spell .normal (.search { series := some "Elemental HERO" } false false) }

/-- 大地赞颂（Earth Chant）· 仪式魔法 · 密码 59820352

可以使地属性的仪式怪兽降临。特殊召唤时，必须以场上和/或手卡中合计等级与此地属性仪式怪兽等级相同的怪兽作为祭品。

This card can be used to Ritual Summon any EARTH Ritual Monster. You must also Tribute monsters from your hand or field whose total Levels exactly equal the Level of the Ritual Monster you Ritual Summon. -/
def earthChant : Card :=
  { name := "大地赞颂", kind := .spell .ritual (.ritual { attrs := [.earth] } true) }

/-- 地缚旋风（Earthbound Whirlwind）· 通常魔法 · 密码 96907086

自己场上有名字带有「地缚神」的怪兽表侧表示存在的场合才能发动。对方场上存在的魔法·陷阱卡全部破坏。

If you control an "Earthbound Immortal" monster: Destroy all Spells and Traps your opponent controls. -/
def earthboundWhirlwind : Card :=
  { name := "地缚旋风", kind := .spell .normal (.destroySpellTraps false true), series := ["Earthbound"], ifControl := [{ filter := { series := some "Earthbound Immortal" } }] }

/-- 地震（Earthquake）· 通常魔法 · 密码 82828051

场上存在的表侧表示怪兽全部变成守备表示。

Change all face-up monsters on the field to Defense Position. -/
def earthquake : Card :=
  { name := "地震", kind := .spell .normal (.positions true true { atk := true }) }

/-- 土俵间际（Edge of the Ring）· 速攻魔法 · 密码 85636437

①：自己基本分比对方少的场合，以对方场上1只表侧表示怪兽为对象才能发动。给与对方那只怪兽的原本攻击力一半数值的伤害。这张卡的发动后，直到回合结束时对方受到的全部伤害变成0。

If your LP is lower than your opponent's: Target 1 face-up monster your opponent controls; inflict damage to your opponent equal to half of the original ATK of that monster, also, for the rest of this turn after this card resolves, your opponent takes no damage. -/
def edgeOfTheRing : Card :=
  { name := "土俵间际", kind := .spell .quick (.halfHurt { side := some .opp }), ifLP := some (.behind 1), mercy := true }

/-- 与神之假身的接触（El Shaddoll Fusion）· 速攻魔法 · 密码 6417578

这个卡名的卡在1回合只能发动1张。
①：自己的手卡·场上的怪兽作为融合素材，把1只「影依」融合怪兽融合召唤。

Fusion Summon 1 "Shaddoll" Fusion Monster from your Extra Deck, using monsters from your hand or field. You can only activate 1 "El Shaddoll Fusion" per turn. -/
def elShaddollFusion : Card :=
  { name := "与神之假身的接触", kind := .spell .quick (.fusion { series := some "Shaddoll" } true), series := ["Shaddoll", "Fusion"], once := true }

/-- 电击鞭（Electro-Whip）· 装备魔法 · 密码 37820550

雷族才能装备。1只装备怪兽的攻击力·守备力上升300。

A Thunder-Type monster equipped with this card increases its ATK and DEF by 300 points. -/
def electroWhip : Card :=
  { name := "电击鞭", kind := .spell .equip (.attach { races := [.thunder] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 精灵之光（Elf's Light）· 装备魔法 · 密码 39897277

光属性的怪兽才能装备。装备的怪兽攻击力上升400，守备力下降200。

A LIGHT monster equipped with this card increases its ATK by 400 points and decreases its DEF by 200 points. -/
def elfsLight : Card :=
  { name := "精灵之光", kind := .spell .equip (.attach { attrs := [.light] }) (auras := [.stats {} 400 0 0 200]), series := ["Attribute Booster"] }

/-- 龙破坏之证（Emblem of Dragon Destroyer）· 通常魔法 · 密码 6390406

①：从自己的卡组·墓地选1只「破坏之剑士」加入手卡。

Add 1 "Buster Blader" from your Deck or GY to your hand. -/
def emblemOfDragonDestroyer : Card :=
  { name := "龙破坏之证", kind := .spell .normal (.search { name := some "破坏之剑士" } false true) }

/-- 非常食（Emergency Provisions）· 速攻魔法 · 密码 53046408

①：把这张卡以外的自己场上的魔法·陷阱卡任意数量送去墓地才能发动。自己回复因为这张卡发动而送去墓地的卡数量×1000基本分。

Send any number of other Spells/Traps you control to the GY; gain 1000 LP for each card sent to the GY this way. -/
def emergencyProvisions : Card :=
  { name := "非常食", kind := .spell .quick (.gainLP 1000) (cost := .sendST 1 { sort := .spellTrap } false true) }

/-- 紧急瞬间移动（Emergency Teleport）· 速攻魔法 · 密码 67723438

①：从手卡·卡组把1只3星以下的念动力族怪兽特殊召唤。这个效果特殊召唤的怪兽在这个回合的结束阶段除外。

Special Summon 1 Level 3 or lower Psychic monster from your hand or Deck, but banish it during the End Phase of this turn. -/
def emergencyTeleport : Card :=
  { name := "紧急瞬间移动", kind := .spell .quick (.summonCard .handOrDeck { races := [.psychic], maxLevel := 3 } none), series := ["Teleport"] }

/-- 尖刺神的杀虫剂（Eradicating Aerosol）· 通常魔法 · 密码 94716515

场上表侧表示存在的昆虫族怪兽全部破坏。

Destroy all Insect monsters on the field. -/
def eradicatingAerosol : Card :=
  { name := "尖刺神的杀虫剂", kind := .spell .normal (.destroyMonsters true true { races := [.insect] }), series := ["Type Destroyer"] }

/-- 永远的渴水（Eternal Drought）· 通常魔法 · 密码 56606928

场上表侧表示存在的鱼族怪兽全部破坏。

Destroy all face-up Fish-Type monsters on the field. -/
def eternalDrought : Card :=
  { name := "永远的渴水", kind := .spell .normal (.destroyMonsters true true { races := [.fish] }), series := ["Type Destroyer"] }

/-- 多样进化（Evo-Diversity）· 通常魔法 · 密码 88760522

从卡组把1只名字带有「进化虫」或者「进化龙」的怪兽加入手卡。「多样进化」在1回合只能发动1张。

Add 1 "Evoltile" or "Evolsaur" monster from your Deck to your hand. You can only activate 1 "Evo-Diversity" per turn. -/
def evoDiversity : Card :=
  { name := "多样进化", kind := .spell .normal (.search { series := some "Evoltile", orSeries := some "Evolsaur" } false false), series := ["Evo-", "Evol"], once := true }

/-- 恶魔祓除（Exile of the Wicked）· 通常魔法 · 密码 26725158

场上的恶魔族怪兽全部破坏。

Destroy all Fiend monsters on the field. -/
def exileOfTheWicked : Card :=
  { name := "恶魔祓除", kind := .spell .normal (.destroyMonsters true true { races := [.fiend] }), series := ["Type Destroyer"] }

/-- 流星直击（Fairy Meteor Crush）· 装备魔法 · 密码 97687912

装备怪兽攻击守备表示怪兽时，若攻击力超过那个守备力，给与对方基本分那个数值的战斗伤害。

If the equipped monster attacks a Defense Position monster, inflict piercing battle damage to your opponent. -/
def fairyMeteorCrush : Card :=
  { name := "流星直击", kind := .spell .equip (.attach {}) (auras := [.stats {} 0 0 0 0 true]) }

/-- 冒牌英雄（Fake Hero）· 通常魔法 · 密码 78387742

从自己手卡特殊召唤1只名字带有「元素英雄」的怪兽。那只怪兽不能攻击，这个回合的结束阶段时回到持有者手卡。

Special Summon 1 "Elemental HERO" monster from your hand, but it cannot attack, also return it to the hand during the End Phase. -/
def fakeHero : Card :=
  { name := "冒牌英雄", kind := .spell .normal (.summonCard { fromHand := true, limit := .noAttack } { series := some "Elemental HERO" } none) }

/-- 超兽的咆哮（Final Bringer of the End Times）· 速攻魔法 · 密码 54261514

这个卡名的卡在1回合只能发动1张。
①：以自己场上1只怪兽和对方场上1张卡为对象才能发动。那些卡破坏。

Target 1 monster you control and 1 card your opponent controls; destroy them. You can only activate 1 "Final Bringer of the End Times" per turn. -/
def finalBringerOfTheEndTimes : Card :=
  { name := "超兽的咆哮", kind := .spell .quick (.destroyCards [{ spellTraps := false, side := some .mine }, { side := some .opp }]), once := true }

/-- 最终战争（Final Destiny）· 通常魔法 · 密码 18591904

丢弃5张手卡。场上的卡全部破坏。

Discard 5 cards from your hand. Destroy all cards on the field. -/
def finalDestiny : Card :=
  { name := "最终战争", kind := .spell .normal (.sweep { monsters := true }) (cost := .discard 5) }

/-- 火刑（Final Flame）· 通常魔法 · 密码 73134081

给与对方基本分600分的伤害。

Inflict 600 points of damage to your opponent's Life Points. -/
def finalFlame : Card :=
  { name := "火刑", kind := .spell .normal (.damage 600 0) }

/-- 炎舞-「玉衡」（Fire Formation - Gyokkou）· 永续魔法 · 密码 19059929

这张卡的发动时，选择对方场上盖放的1张魔法·陷阱卡。对方不能对应这张卡的发动把选择的卡发动。只要这张卡在场上存在，选择的卡不能发动。此外，只要这张卡在场上存在，自己场上的兽战士族怪兽的攻击力上升100。

Activate this card by targeting 1 Set Spell/Trap your opponent controls. Your opponent cannot activate the targeted card in response to this card's activation. While this card is face-up on the field, that Set card cannot be activated. All Beast-Warrior monsters you control gain 100 ATK. -/
def fireFormationGyokkou : Card :=
  { name := "炎舞-「玉衡」", kind := .spell .continuous (.jam [{ monsters := false, side := some .opp, faceUp := false }] true) (auras := [.stats { races := [.beastWarrior], side := some .mine } 100 0 0 0]), series := ["Fire Formation"], limit := { aimed := true } }

/-- 地割（Fissure）· 通常魔法 · 密码 66788016

①：对方场上1只攻击力最低的怪兽破坏。

Destroy the 1 face-up monster your opponent controls that has the lowest ATK (your choice, if tied). -/
def fissure : Card :=
  { name := "地割", kind := .spell .normal (.destroyTop { low := true }) }

/-- 瞬间融合（Flash Fusion）· 速攻魔法 · 密码 17236839

①：从自己场上把融合怪兽卡决定的融合素材怪兽送去墓地，把那1只融合怪兽从额外卡组融合召唤。这个效果融合召唤的怪兽在结束阶段破坏。

Fusion Summon 1 Fusion Monster from your Extra Deck, using monsters you control as Fusion Material. Destroy it during the End Phase. -/
def flashFusion : Card :=
  { name := "瞬间融合", kind := .spell .quick (.fusion {} false), series := ["Polymerization"] }

/-- 随风翼（Follow Wind）· 装备魔法 · 密码 98252586

鸟兽族怪兽可以装备。装备怪兽的攻击力·守备力上升300。

A Winged Beast-Type monster equipped with this card increases its ATK and DEF by 300 points. -/
def followWind : Card :=
  { name := "随风翼", kind := .spell .equip (.attach { races := [.wingedBeast] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 愚蠢的埋葬（Foolish Burial）· 通常魔法 · 密码 81439173

①：从卡组把1只怪兽送去墓地。

Send 1 monster from your Deck to the GY. -/
def foolishBurial : Card :=
  { name := "愚蠢的埋葬", kind := .spell .normal (.dump {}), series := ["Foolish"] }

/-- 愚蠢的副葬（Foolish Burial Goods）· 通常魔法 · 密码 35726888

这个卡名的卡在1回合只能发动1张。
①：从卡组把1张魔法·陷阱卡送去墓地。

Send 1 Spell/Trap from your Deck to the GY. You can only activate 1 "Foolish Burial Goods" per turn. -/
def foolishBurialGoods : Card :=
  { name := "愚蠢的副葬", kind := .spell .normal (.dump { sort := .spellTrap }), series := ["Foolish"], once := true }

/-- 禁忌的圣杯（Forbidden Chalice）· 速攻魔法 · 密码 25789292

①：以场上1只表侧表示怪兽为对象才能发动。那只怪兽直到回合结束时攻击力上升400，效果无效化。

Target 1 face-up monster on the field; until the end of this turn, that target gains 400 ATK, but its effects are negated. -/
def forbiddenChalice : Card :=
  { name := "禁忌的圣杯", kind := .spell .quick (.pump { n := 400, negate := true }), series := ["Forbidden"] }

/-- 禁忌的圣枪（Forbidden Lance）· 速攻魔法 · 密码 27243130

①：以场上1只表侧表示怪兽为对象才能发动。那只怪兽直到回合结束时攻击力下降800，不受其他的魔法·陷阱卡的效果影响。

Target 1 face-up monster on the field; until the end of this turn, that target loses 800 ATK, but is unaffected by the effects of other Spells/Traps. -/
def forbiddenLance : Card :=
  { name := "禁忌的圣枪", kind := .spell .quick (.pump { up := false, n := 800, immune := some { kinds := [.spell, .trap] } }), series := ["Forbidden"] }

/-- 森（Forest）· 场地魔法 · 密码 87430998

全部昆虫族·兽族·植物族·兽战士族的怪兽攻击力·守备力上升200。

All Insect, Beast, Plant, and Beast-Warrior monsters on the field gain 200 ATK/DEF. -/
def forest : Card :=
  { name := "森", kind := .spell .field .nothing (auras := [.stats { races := [.insect, .beast, .plant, .beastWarrior] } 200 0 200 0]), series := ["Type Booster"] }

/-- 要塞鲸的誓言（Fortress Whale's Oath）· 仪式魔法 · 密码 77454922

「要塞鲸」的降临必要。必须从场上或者手札，牺牲奉献等级合计为7个以上的卡。

This card is used to Ritual Summon "Fortress Whale". You must also Tribute monsters from your hand or field whose total Levels equal 7 or more. -/
def fortressWhalesOath : Card :=
  { name := "要塞鲸的誓言", kind := .spell .ritual (.ritual { name := some "要塞鲸" } false), series := ["Fortress Whale"] }

/-- 化石调查（Fossil Dig）· 通常魔法 · 密码 47325505

①：从卡组把1只6星以下的恐龙族怪兽加入手卡。

Add 1 Level 6 or lower Dinosaur monster from your Deck to your hand. -/
def fossilDig : Card :=
  { name := "化石调查", kind := .spell .normal (.search { races := [.dinosaur], maxLevel := 6 } false false), series := ["Fossil"] }

/-- 风魔手里剑（Fuhma Shuriken）· 装备魔法 · 密码 9373534

名称中含有「忍者」字样的怪兽才能装备这张卡。装备这张卡的怪兽攻击力上升700点。这张卡从场上送去墓地时，给与对方基本分700分的伤害。

Equip only to a "Ninja" monster. It gains 700 ATK. When this card is sent from the field to the Graveyard: Inflict 700 damage to your opponent. -/
def fuhmaShuriken : Card :=
  { name := "风魔手里剑", kind := .spell .equip (.attach { series := some "Ninja" }) (auras := [.stats {} 700 0 0 0]), leaveFx := some { effect := .damage 700 0 } }

/-- 契约履行（Fulfillment of the Contract）· 装备魔法 · 密码 48206762

支付800基本分。从自己墓地选择1只仪式怪兽在自己场上特殊召唤，并装备上这张卡。这张卡破坏时，装备怪兽从游戏中除外。

Activate this card by paying 800 LP, then target 1 Ritual Monster in your GY; Special Summon it and equip it with this card. When this card is destroyed, banish the equipped monster. -/
def fulfillmentOfTheContract : Card :=
  { name := "契约履行", kind := .spell .equip (.reborn true { how := some .ritual }) (cost := .payLP 800), bond := { destroyed := true, banish := true } }

/-- 重炼装融合（Fullmetalfoes Fusion）· 速攻魔法 · 密码 39564736

①：从自己的手卡·场上把「炼装」融合怪兽卡决定的融合素材怪兽送去墓地，把那1只融合怪兽从额外卡组融合召唤。

Fusion Summon 1 "Metalfoes" Fusion Monster from your Extra Deck, using monsters from your hand or field as Fusion Materials. -/
def fullmetalfoesFusion : Card :=
  { name := "重炼装融合", kind := .spell .quick (.fusion { series := some "Metalfoes" } true), series := ["Metalfoes", "Fusion"] }

/-- 我我我学园的紧急联络网（Gagaga Academy Emergency Network）· 通常魔法 · 密码 21715135

这个卡名的卡在1回合只能发动1张，这张卡发动的回合，自己不能作超量召唤以外的特殊召唤。
①：只有对方场上才有怪兽存在的场合才能发动。从卡组把1只「我我我」怪兽特殊召唤。

If your opponent controls a monster and you control no monsters: Special Summon 1 "Gagaga" monster from your Deck. You cannot Special Summon any other monsters, except by Xyz Summon, during the turn you activate this card. You can only activate 1 "Gagaga Academy Emergency Network" per turn. -/
def gagagaAcademyEmergencyNetwork : Card :=
  { name := "我我我学园的紧急联络网", kind := .spell .normal (.summonCard .deck { series := some "Gagaga" } none), series := ["Gagaga"], once := true, oath := { noSpecial := true, spHows := [.xyz], spSelf := true }, ifNoMonsters := true, ifOppMonsters := true }

/-- 我我我电击（Gagagabolt）· 通常魔法 · 密码 17494901

自己场上有名字带有「我我我」的怪兽存在的场合才能发动。选择场上1张卡破坏。

If you control a "Gagaga" monster: Target 1 card on the field; destroy that target. -/
def gagagabolt : Card :=
  { name := "我我我电击", kind := .spell .normal (.destroyCard {}), series := ["Gagaga"], ifControl := [{ filter := { series := some "Gagaga" } }] }

/-- 我我我抽卡（Gagagadraw）· 通常魔法 · 密码 21831848

把自己墓地3只名字带有「我我我」的怪兽从游戏中除外才能发动。从卡组抽2张卡。

Banish 3 "Gagaga" monsters from your Graveyard; draw 2 cards. -/
def gagagadraw : Card :=
  { name := "我我我抽卡", kind := .spell .normal (.draw 2) (cost := .banishGY 3 { series := some "Gagaga" }), series := ["Gagaga"] }

/-- 我我我组队（Gagagatag）· 通常魔法 · 密码 917796

自己场上的全部名字带有「我我我」的怪兽的攻击力直到下次的自己的准备阶段时上升自己场上的名字带有「我我我」的怪兽数量×500的数值。「我我我组队」在1回合只能发动1张。

All "Gagaga" monsters you currently control gain 500 ATK for each "Gagaga" monster you currently control, until your next Standby Phase. You can only activate 1 "Gagagatag" per turn. -/
def gagagatag : Card :=
  { name := "我我我组队", kind := .spell .normal (.raise { f := { series := some "Gagaga" }, n := 500, per := some { f := some { series := some "Gagaga" }, mine := true, faceUp := true, need := false }, need := true }), series := ["Gagaga"], once := true }

/-- 大地力量（Gaia Power）· 场地魔法 · 密码 56594520

全部的地属性的怪兽攻击力上升500，守备力下降400。

Increase the ATK of all EARTH monsters by 500 points and decrease their DEF by 400 points. -/
def gaiaPower : Card :=
  { name := "大地力量", kind := .spell .field .nothing (auras := [.stats { attrs := [.earth] } 500 0 0 400]), series := ["Attribute Booster"] }

/-- 银河旋风（Galaxy Cyclone）· 通常魔法 · 密码 5133471

这个卡名的②的效果1回合只能使用1次。
①：以场上1张里侧表示的魔法·陷阱卡为对象才能发动。那张卡破坏。
②：把这个回合没有送去墓地的这张卡从墓地除外，以场上1张表侧表示的魔法·陷阱卡为对象才能发动。那张卡破坏。

Target 1 Set Spell/Trap on the field; destroy it. During your Main Phase, except the turn this card was sent to the GY: You can banish this card from your GY, then target 1 face-up Spell/Trap on the field; destroy it. You can only use this effect of "Galaxy Cyclone" once per turn. -/
def galaxyCyclone : Card :=
  { name := "银河旋风", kind := .spell .normal (.destroyCard { monsters := false, faceUp := false }), series := ["Cyclone", "Galaxy"], graveFx := some { effect := .destroyCard { monsters := false, faceDown := false }, notFresh := true, once := true } }

/-- 银河远征（Galaxy Expedition）· 通常魔法 · 密码 60222582

这个卡名的卡在1回合只能发动1张。
①：自己场上有5星以上的，「光子」怪兽或「银河」怪兽存在的场合才能发动。从卡组把5星以上的1只「光子」怪兽或「银河」怪兽守备表示特殊召唤。

If you control a Level 5 or higher "Photon" or "Galaxy" monster: Special Summon 1 Level 5 or higher "Photon" or "Galaxy" monster from your Deck in Defense Position. You can only activate 1 "Galaxy Expedition" per turn. -/
def galaxyExpedition : Card :=
  { name := "银河远征", kind := .spell .normal (.summonCard .deck { series := some "Photon", orSeries := some "Galaxy", minLevel := 5 } (some .defense)), series := ["Galaxy"], once := true, ifControl := [{ filter := { series := some "Photon", orSeries := some "Galaxy", minLevel := 5 } }] }

/-- 银河风暴（Galaxy Storm）· 速攻魔法 · 密码 80887714

选择场上存在的1只没有超量素材的超量怪兽破坏。

Target 1 face-up Xyz Monster on the field that has no Xyz Material; destroy that target. -/
def galaxyStorm : Card :=
  { name := "银河风暴", kind := .spell .quick (.destroyMonster { type := some .xyz, noMats := true }), series := ["Galaxy"] }

/-- 伽玛剑的誓言（Garma Sword Oath）· 仪式魔法 · 密码 78577570

「伽玛剑」的降临必需。
①：从自己的手卡·场上把等级合计直到7以上的怪兽解放，从手卡把1只「伽玛剑」仪式召唤。

This card is used to Ritual Summon "Garma Sword". You must also Tribute monsters whose total Levels equal 7 or more from the field or your hand. -/
def garmaSwordOath : Card :=
  { name := "伽玛剑的誓言", kind := .spell .ritual (.ritual { name := some "伽玛剑" } false) }

/-- 世代之力（Generation Force）· 通常魔法 · 密码 87890143

①：自己场上有超量怪兽存在的场合才能发动。从卡组把1张「超量」卡加入手卡。

If you control an Xyz Monster: Add 1 "Xyz" card from your Deck to your hand. -/
def generationForce : Card :=
  { name := "世代之力", kind := .spell .normal (.search { series := some "Xyz", sort := .any } false false), ifControl := [{ filter := { how := some .xyz } }] }

/-- 继承之力（Gift of the Martyr）· 通常魔法 · 密码 98792570

把自己场上1只怪兽送去墓地。选择自己场上1只怪兽。选择的那只怪兽的攻击力，在发动回合的结束阶段前上升送去墓地的那张卡的攻击力的数值。

Send 1 monster you control to the GY, then target 1 face-up monster you control; it gains ATK equal to the original ATK of the sent monster until the end of this turn. -/
def giftOfTheMartyr : Card :=
  { name := "继承之力", kind := .spell .normal (.pump { f := { side := some .mine }, n := 0 }) (cost := .tribute 1 { faceDown := true } true true) }

/-- 剑斗训练所（Gladiator Proving Ground）· 通常魔法 · 密码 35224440

从自己卡组把1只4星以下的名字带有「剑斗兽」的怪兽加入手卡。

Add 1 Level 4 or lower "Gladiator Beast" monster from your Deck to your hand. -/
def gladiatorProvingGround : Card :=
  { name := "剑斗训练所", kind := .spell .normal (.search { series := some "Gladiator Beast", maxLevel := 4 } false false), series := ["Gladiator"] }

/-- 剑斗调教（Gladiator Taming）· 速攻魔法 · 密码 9780364

场上有名字带有「剑斗兽」的怪兽存在的场合，可以从以下效果选择1个发动。
●选择对方场上表侧表示存在的1只怪兽，把表示形式变更。
●选择对方场上1只名字带有「剑斗兽」的怪兽直到结束阶段时得到控制权。

If a face-up "Gladiator Beast" monster is on the field, activate 1 of these effects:
● Select 1 face-up monster your opponent controls, and change its battle position.
● Select 1 face-up "Gladiator Beast" monster your opponent controls, and take control of it until the End Phase. -/
def gladiatorTaming : Card :=
  { name := "剑斗调教", kind := .spell .quick (.repos false true { atk := true, dfn := true }), series := ["Gladiator"], ifControl := [{ filter := { series := some "Gladiator Beast" }, both := true }], alt := [.control { series := some "Gladiator Beast" } { full := true }] }

/-- 哥布林杂耍艺人（Goblin Circus）· 永续魔法 · 密码 18658572 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

每次自己的结束阶段，自己卡组最下面的卡给双方确认，那张卡在自己卡组最上面放置或里侧表示从游戏中除外。

Once per turn, during your End Phase: Reveal the bottom card of your Deck, then place it on the top of the Deck or banish it face-down. -/
def goblinCircus : Card :=
  { name := "哥布林杂耍艺人", kind := .spell .continuous .nothing, series := ["Goblin"] }

/-- 哥布林的秘药（Goblin's Secret Remedy）· 通常魔法 · 密码 11868825

①：自己回复600基本分。

Increase your Life Points by 600 points. -/
def goblinsSecretRemedy : Card :=
  { name := "哥布林的秘药", kind := .spell .normal (.gainLP 600), series := ["Goblin"] }

/-- 黄金色的竹光（Golden Bamboo Sword）· 通常魔法 · 密码 74029853

①：自己场上有「竹光」装备魔法卡存在的场合才能发动。自己从卡组抽2张。

If you control a "Bamboo Sword" Equip Spell: Draw 2 cards. -/
def goldenBambooSword : Card :=
  { name := "黄金色的竹光", kind := .spell .normal (.draw 2), series := ["Bamboo Sword"], ifControl := [{ filter := { series := some "Bamboo Sword", sort := .spell (some .equip) } }] }

/-- 天使的施舍（Graceful Charity）· 通常魔法 · 密码 79571449

①：自己抽3张。那之后，选自己2张手卡丢弃。

Draw 3 cards, then discard 2 cards. -/
def gracefulCharity : Card :=
  { name := "天使的施舍", kind := .spell .normal (.drawDiscard 3 2) }

/-- 掘墓的食尸鬼（Gravedigger Ghoul）· 通常魔法 · 密码 82542267

选择对方的墓地1张到2张的怪兽卡。选择的卡从游戏中除外。

Target up to 2 monsters in your opponent's Graveyard; banish them. -/
def gravediggerGhoul : Card :=
  { name := "掘墓的食尸鬼", kind := .spell .normal (.banishGraves {} 2) }

/-- 狮鹫的羽毛扫（Gryphon's Feather Duster）· 通常魔法 · 密码 34370473

破坏自己场上所有魔法·陷阱卡。自己回复被破坏的卡数量×500基本分。

Destroy all Spell and Trap Cards on your side of the field. Increase your Life Points by the number of destroyed cards x 500 points. -/
def gryphonsFeatherDuster : Card :=
  { name := "狮鹫的羽毛扫", kind := .spell .normal (.sweep { opp := false, gain := 500 }) }

/-- 突风之扇（Gust Fan）· 装备魔法 · 密码 55321970

风属性的怪兽才能装备。装备的怪兽攻击力上升400，守备力下降200。

A WIND monster equipped with this card increases its ATK by 400 points and decreases its DEF by 200 points. -/
def gustFan : Card :=
  { name := "突风之扇", kind := .spell .equip (.attach { attrs := [.wind] }) (auras := [.stats {} 400 0 0 200]), series := ["Attribute Booster"] }

/-- 半封（Half Shut）· 速攻魔法 · 密码 73048641

①：以场上1只表侧表示怪兽为对象才能发动。那只怪兽直到回合结束时攻击力变成一半，不会被战斗破坏。

Target 1 face-up monster on the field; it cannot be destroyed by battle this turn, also its ATK is halved until the end of this turn. -/
def halfShut : Card :=
  { name := "半封", kind := .spell .quick (.setStat { who := (.one {}), val := .half, ward := some { battle := true } }) }

/-- 汉堡的食谱（Hamburger Recipe）· 仪式魔法 · 密码 80811661

「饥饿的汉堡」的降临必需。
①：从自己的手卡·场上把等级合计直到6以上的怪兽解放，从手卡把「饥饿的汉堡」仪式召唤。

This card is used to Ritual Summon "Hungry Burger". You must also Tribute monsters from your hand or field whose total Levels equal 6 or more. -/
def hamburgerRecipe : Card :=
  { name := "汉堡的食谱", kind := .spell .ritual (.ritual { name := some "饥饿的汉堡" } false), series := ["Recipe"] }

/-- 槌击（Hammer Shot）· 通常魔法 · 密码 26412047

①：场上的攻击表示怪兽之内攻击力最高的1只怪兽破坏。

Destroy the 1 Attack Position monster on the field with the highest ATK (your choice, if tied). -/
def hammerShot : Card :=
  { name := "槌击", kind := .spell .normal (.destroyTop { mine := true, atkPos := true }) }

/-- 手札断杀（Hand Destruction）· 速攻魔法 · 密码 74519184

①：双方玩家把2张手卡送去墓地。那之后，各自从卡组抽2张。

Each player sends 2 cards from their hand to the GY, then draws 2 cards. -/
def handDestruction : Card :=
  { name := "手札断杀", kind := .spell .quick (.deal { lose := 2, discard := false, last := 2, turn := true }) }

/-- 鹰身女妖的羽毛扫（Harpie's Feather Duster）· 通常魔法 · 密码 18144506

①：对方场上的魔法·陷阱卡全部破坏。

Destroy all Spells and Traps your opponent controls. -/
def harpiesFeatherDuster : Card :=
  { name := "鹰身女妖的羽毛扫", kind := .spell .normal (.destroySpellTraps false true), series := ["Harpie"] }

/-- 凡人的意志（Heart of the Underdog）· 永续魔法 · 密码 35762283 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

当抽卡阶段抽到的卡是通常怪兽的场合，向对方展示抽到的卡，就可以再抽1张卡。

During your Draw Phase, when you draw a Normal Monster(s): You can reveal it; draw 1 more card. -/
def heartOfTheUnderdog : Card :=
  { name := "凡人的意志", kind := .spell .continuous .nothing }

/-- 大风暴（Heavy Storm）· 通常魔法 · 密码 19613556

①：场上的魔法·陷阱卡全部破坏。

Destroy all Spell and Trap Cards on the field. -/
def heavyStorm : Card :=
  { name := "大风暴", kind := .spell .normal (.destroySpellTraps true true), series := ["Cyclone"] }

/-- 苏生纹章（Heraldry Reborn）· 通常魔法 · 密码 84220251

选择自己墓地1只名字带有「纹章兽」的怪兽才能发动。选择的怪兽特殊召唤。

Target 1 "Heraldic Beast" monster in your GY; Special Summon it. -/
def heraldryReborn : Card :=
  { name := "苏生纹章", kind := .spell .normal (.reborn true { series := some "Heraldic Beast" }), series := ["Heraldry"] }

/-- 英雄之心（Hero Heart）· 通常魔法 · 密码 67951831

选择自己场上1只表侧表示存在的名字带有「元素英雄」的怪兽发动。这个回合选择的怪兽的攻击力变成一半，同1次战斗阶段中可以攻击2次。

Target 1 face-up "Elemental HERO" monster you control; halve its ATK until the end of this turn, but it can attack twice during this turn's Battle Phase. -/
def heroHeart : Card :=
  { name := "英雄之心", kind := .spell .normal (.setStat { who := (.one { side := some .mine, series := some "Elemental HERO" }), val := .half, twice := true }), series := ["Heart"] }

/-- 英豪机会（Heroic Chance）· 通常魔法 · 密码 53466826

选择自己场上1只名字带有「英豪」的怪兽才能发动。这个回合，选择的怪兽攻击力变成2倍，不能向对方玩家直接攻击。「英豪机会」在1回合只能发动1张。

Target 1 face-up "Heroic" monster you control; this turn, double its ATK, but it cannot attack your opponent directly. You can only activate 1 "Heroic Chance" per turn. -/
def heroicChance : Card :=
  { name := "英豪机会", kind := .spell .normal (.setStat { who := (.one { side := some .mine, series := some "Heroic" }), val := .double, noDirect := true }), series := ["Heroic"], once := true }

/-- 局部性飓风（Hey, Trunade!）· 通常魔法 · 密码 64697431

①：场上盖放的魔法·陷阱卡全部回到持有者手卡。

Return all Set Spells and Traps on the field to the hand. -/
def heyTrunade : Card :=
  { name := "局部性飓风", kind := .spell .normal (.bounceSets true true), series := ["Cyclone"] }

/-- 召集之圣刻印（Hieratic Seal of Convocation）· 通常魔法 · 密码 25377819

①：从卡组把1只「圣刻」怪兽加入手卡。

Add 1 "Hieratic" monster from your Deck to your hand. -/
def hieraticSealOfConvocation : Card :=
  { name := "召集之圣刻印", kind := .spell .normal (.search { series := some "Hieratic" } false false), series := ["Hieratic"] }

/-- 超力之圣刻印（Hieratic Seal of Supremacy）· 通常魔法 · 密码 51365514

从手卡把1只名字带有「圣刻」的怪兽特殊召唤。

Special Summon 1 "Hieratic" monster from your hand. -/
def hieraticSealOfSupremacy : Card :=
  { name := "超力之圣刻印", kind := .spell .normal (.summonCard .hand { series := some "Hieratic" } none), series := ["Hieratic"] }

/-- 火球（Hinotama）· 通常魔法 · 密码 46130346

①：给与对方500伤害。

Inflict 500 damage to your opponent. -/
def hinotama : Card :=
  { name := "火球", kind := .spell .normal (.damage 500 0) }

/-- 侵略的泛发感染（Infestation Pandemic）· 速攻魔法 · 密码 27541267

①：自己场上的全部「入魔」怪兽直到回合结束时不受这张卡以外的魔法·陷阱卡的效果影响。

All face-up "lswarm" monsters you currently control are unaffected by other Spell/Trap effects this turn. -/
def infestationPandemic : Card :=
  { name := "侵略的泛发感染", kind := .spell .quick (.raise { f := { series := some "lswarm" }, n := 0, need := true, immune := some { kinds := [.spell, .trap] } }), series := ["Infestation"] }

/-- 附火器的机甲铠（Insect Armor with Laser Cannon）· 装备魔法 · 密码 3492538

昆虫族怪兽才能装备。
①：装备怪兽的攻击力上升700。

Equip only to an Insect monster. It gains 700 ATK. -/
def insectArmorWithLaserCannon : Card :=
  { name := "附火器的机甲铠", kind := .spell .equip (.attach { races := [.insect] }) (auras := [.stats {} 700 0 0 0]) }

/-- 除虫网（Insect Barrier）· 永续魔法 · 密码 23615409

对方场上存在的全部昆虫族的怪兽不能宣言攻击。

Insect monsters your opponent controls cannot declare an attack. -/
def insectBarrier : Card :=
  { name := "除虫网", kind := .spell .continuous .nothing (auras := [.noAttack { races := [.insect], side := some .opp }]) }

/-- 检阅（Inspection）· 永续魔法 · 密码 16227556 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

每次对方的准备阶段可以支付500基本分，随机看对方1张手卡。

During your opponent's Standby Phase, you can randomly select 1 card in your opponent's hand and look at it at the cost of 500 Life Points. -/
def inspection : Card :=
  { name := "检阅", kind := .spell .continuous .nothing }

/-- 简易融合（Instant Fusion）· 通常魔法 · 密码 1845204

这个卡名的卡在1回合只能发动1张。
①：支付1000基本分才能发动。把1只5星以下的融合怪兽当作融合召唤从额外卡组特殊召唤。这个效果特殊召唤的怪兽不能攻击，结束阶段破坏。

Pay 1000 LP; Special Summon 1 Level 5 or lower Fusion Monster from your Extra Deck, but it cannot attack, also it is destroyed during the End Phase. (This is treated as a Fusion Summon.) You can only activate 1 "Instant Fusion" per turn. -/
def instantFusion : Card :=
  { name := "简易融合", kind := .spell .normal (.fromExtra { maxLevel := 5 } true .noAttack) (cost := .payLP 1000), series := ["Fusion"], once := true }

/-- 觉醒（Invigoration）· 装备魔法 · 密码 98374133

地属性的怪兽才能装备。装备的怪兽攻击力上升400，守备力下降200。

An EARTH monster equipped with this card increases its ATK by 400 points and decreases its DEF by 200 points. -/
def invigoration : Card :=
  { name := "觉醒", kind := .spell .equip (.attach { attrs := [.earth] }) (auras := [.stats {} 400 0 0 200]), series := ["Attribute Booster"] }

/-- 钢铁呼唤（Iron Call）· 通常魔法 · 密码 64662453

①：自己场上有机械族怪兽存在的场合，以自己墓地1只4星以下的机械族怪兽为对象才能发动。那只机械族怪兽特殊召唤。这个效果特殊召唤的怪兽的效果无效化，结束阶段破坏。

If you control a Machine monster: Target 1 Level 4 or lower Machine monster in your GY; Special Summon that target, but its effects are negated, also destroy it during the End Phase. -/
def ironCall : Card :=
  { name := "钢铁呼唤", kind := .spell .normal (.reborn true { races := [.machine], maxLevel := 4 } (neg := true)), ifControl := [{ filter := { races := [.machine] } }] }

/-- 标枪甲虫的契约（Javelin Beetle Pact）· 仪式魔法 · 密码 41182875

「标枪甲虫」的降临必要。必须从场上或者手札，牺牲奉献等级合计为8个以上的卡。

This card is used to Ritual Summon "Javelin Beetle". You must also Tribute monsters from the field or your hand whose total Levels equal 8 or more. -/
def javelinBeetlePact : Card :=
  { name := "标枪甲虫的契约", kind := .spell .ritual (.ritual { name := some "标枪甲虫" } false) }

/-- 废料箱（Junk Box）· 通常魔法 · 密码 37745919

①：以自己墓地1只4星以下的「变形斗士」怪兽为对象才能发动。那只怪兽特殊召唤。这个效果特殊召唤的怪兽在这个回合的结束阶段破坏。

Select and Special Summon 1 Level 4 or lower "Morphtronic" monster from your Graveyard. Destroy it during the End Phase. -/
def junkBox : Card :=
  { name := "废料箱", kind := .spell .normal (.reborn true { series := some "Morphtronic", maxLevel := 4 }), series := ["Junk"] }

/-- 废品傀儡（Junk Puppet）· 通常魔法 · 密码 67968069

这个卡名的卡在1回合只能发动1张。
①：以自己墓地1只「机关傀儡」怪兽为对象才能发动。那只怪兽特殊召唤。

Target 1 "Gimmick Puppet" monster in your GY; Special Summon it. You can only activate 1 "Junk Puppet" per turn. -/
def junkPuppet : Card :=
  { name := "废品傀儡", kind := .spell .normal (.reborn true { series := some "Gimmick Puppet" }), series := ["Junk", "Puppet"], once := true }

/-- 侏罗纪世界（Jurassic World）· 场地魔法 · 密码 10080320

场上表侧表示存在的恐龙族怪兽的攻击力·守备力上升300。

All Dinosaur monsters on the field gain 300 ATK/DEF. -/
def jurassicWorld : Card :=
  { name := "侏罗纪世界", kind := .spell .field .nothing (auras := [.stats { races := [.dinosaur] } 300 0 300 0]) }

/-- 地龟的光藓（Landoise's Luminous Moss）· 通常魔法 · 密码 74717840

自己场上有名字带有「自然」的怪兽表侧表示存在的场合才能发动。这个回合，对方的效果怪兽不能把效果发动。

Activate only if you control a face-up "Naturia" monster. The opponent's Effect Monsters cannot activate their effects this turn. -/
def landoisesLuminousMoss : Card :=
  { name := "地龟的光藓", kind := .spell .normal (.gag false true { monsters := true }), ifControl := [{ filter := { series := some "Naturia" } }] }

/-- 镭射炮机甲铠（Laser Cannon Armor）· 装备魔法 · 密码 77007920

昆虫族怪兽才能装备。装备怪兽的攻击力·守备力上升300。

Equip only to an Insect monster. It gains 300 ATK/DEF. -/
def laserCannonArmor : Card :=
  { name := "镭射炮机甲铠", kind := .spell .equip (.attach { races := [.insect] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 魔女狩猎（Last Day of Witch）· 通常魔法 · 密码 90330453

场上表侧表示的魔法师族的怪兽全部破坏。

Destroy all Spellcaster monsters on the field. -/
def lastDayOfWitch : Card :=
  { name := "魔女狩猎", kind := .spell .normal (.destroyMonsters true true { races := [.spellcaster] }), series := ["Type Destroyer"] }

/-- 传说之剑（Legendary Sword）· 装备魔法 · 密码 61854111

战士族才能装备。1只装备怪兽的攻击力和守备力上升300。

Equip only to a Warrior monster. It gains 300 ATK/DEF. -/
def legendarySword : Card :=
  { name := "传说之剑", kind := .spell .equip (.attach { races := [.warrior] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 狮面草的鬃毛（Leodrake's Mane）· 通常魔法 · 密码 57201737

选择自己场上表侧表示存在的1只名字带有「自然」的怪兽发动。选择的怪兽的攻击力直到结束阶段时变成3000，效果无效化。

Select 1 face-up "Naturia" monster you control. Its ATK becomes 3000, and its effects are negated, until the End Phase. -/
def leodrakesMane : Card :=
  { name := "狮面草的鬃毛", kind := .spell .normal (.setStat { who := (.one { side := some .mine, series := some "Naturia" }), val := (.const 3000), negate := true }) }

/-- 救援光（Light of Redemption）· 通常魔法 · 密码 2362787

①：支付800基本分，以除外的1只自己的光属性怪兽为对象才能发动。那只怪兽加入手卡。

Pay 800 Life Points, then target 1 of your banished LIGHT monsters; add that target to your hand. -/
def lightOfRedemption : Card :=
  { name := "救援光", kind := .spell .normal (.recover { attrs := [.light] } .banished) (cost := .payLP 800) }

/-- 闪电风暴（Lightning Storm）· 通常魔法 · 密码 14532163

这个卡名的卡在1回合只能发动1张。
①：自己场上没有表侧表示卡存在的场合，可以从以下效果选择1个发动。
●对方场上的攻击表示怪兽全部破坏。
●对方场上的魔法·陷阱卡全部破坏。

If you control no face-up cards: Activate 1 of these effects;
● Destroy all Attack Position monsters your opponent controls.
● Destroy all Spells and Traps your opponent controls.
You can only activate 1 "Lightning Storm" per turn. -/
def lightningStorm : Card :=
  { name := "闪电风暴", kind := .spell .normal (.massRemoval true false), series := ["Cyclone", "Raigeki"], once := true, ifNoFaceUp := true, alt := [.destroySpellTraps false true] }

/-- 闪电旋涡（Lightning Vortex）· 通常魔法 · 密码 69162969

①：丢弃1张手卡才能发动。对方场上的表侧表示怪兽全部破坏。

Discard 1 card; destroy all face-up monsters your opponent controls. -/
def lightningVortex : Card :=
  { name := "闪电旋涡", kind := .spell .normal (.destroyMonsters false true {}) (cost := .discard 1), series := ["Raigeki"] }

/-- 限制解除（Limiter Removal）· 速攻魔法 · 密码 23171610 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：自己场上的全部机械族怪兽的攻击力直到回合结束时变成2倍。这个回合的结束阶段，这个效果适用中的怪兽破坏。

Double the ATK of all Machine monsters you currently control, until the end of this turn. During the End Phase of this turn, destroy those monsters. -/
def limiterRemoval : Card :=
  { name := "限制解除", kind := .spell .quick (.setStat { who := (.all true false { races := [.machine] } true), val := .double }) }

/-- 光芒冲击（Luminous Spark）· 场地魔法 · 密码 81777047

全部的光属性的怪兽攻击力上升500，守备力下降400。

Increase the ATK of all LIGHT monsters by 500 points and decrease their DEF by 400 points. -/
def luminousSpark : Card :=
  { name := "光芒冲击", kind := .spell .field .nothing (auras := [.stats { attrs := [.light] } 500 0 0 400]), series := ["Attribute Booster"] }

/-- 月华香（Luna Light Perfume）· 通常魔法 · 密码 48444114

①：以自己墓地1只「月光」怪兽为对象才能发动。那只怪兽特殊召唤。
②：把墓地的这张卡除外，丢弃1张手卡才能发动。从卡组把1只「月光」怪兽加入手卡。

Target 1 "Lunalight" monster in your GY; Special Summon it. You can banish this card from your GY, then discard 1 card; add 1 "Lunalight" monster from your Deck to your hand. -/
def lunaLightPerfume : Card :=
  { name := "月华香", kind := .spell .normal (.reborn true { series := some "Lunalight" }), graveFx := some { effect := .search { series := some "Lunalight" } false false, cost := .discard 1 } }

/-- 机械改造工厂（Machine Conversion Factory）· 装备魔法 · 密码 25769732

机械族怪兽可以装备。装备怪兽的攻击力·守备力上升300。

Equip only to a Machine monster. It gains 300 ATK/DEF. -/
def machineConversionFactory : Card :=
  { name := "机械改造工厂", kind := .spell .equip (.attach { races := [.machine] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 魔导师之力（Mage Power）· 装备魔法 · 密码 83746708

①：装备怪兽的攻击力·守备力上升自己场上的魔法·陷阱卡数量×500。

The equipped monster gains 500 ATK/DEF for each Spell/Trap you control. -/
def magePower : Card :=
  { name := "魔导师之力", kind := .spell .equip (.attach {}) (auras := [.per { f := { sort := .any }, n := 500, mySpellTraps := true, dfn := true, faceDown := true }]), series := ["Prophecy"] }

/-- 魔术咒文书（Magic Formula）· 装备魔法 · 密码 67227834

「黑魔术师」「黑魔术少女」才能装备。装备怪兽的攻击力上升700。这张卡从场上送去墓地时，自己回复1000基本分。

Equip only to "Dark Magician" or "Dark Magician Girl". It gains 700 ATK. If this card is sent from the field to the GY: Gain 1000 LP. -/
def magicFormula : Card :=
  { name := "魔术咒文书", kind := .spell .equip (.attach { names := ["黑魔术师", "黑魔术少女"] }) (auras := [.stats {} 700 0 0 0]), leaveFx := some { effect := .gainLP 1000 } }

/-- 魔法花盆（Magic Planter）· 通常魔法 · 密码 1073952

①：把自己场上1张表侧表示的永续陷阱卡送去墓地才能发动。自己抽2张。

Send 1 face-up Continuous Trap you control to the GY; draw 2 cards. -/
def magicPlanter : Card :=
  { name := "魔法花盆", kind := .spell .normal (.draw 2) (cost := .sendST 1 { sort := .trap (some .continuous) } true) }

/-- 魔弹-交叉统治者（Magical Musket - Cross-Domination）· 速攻魔法 · 密码 93356623

这个卡名的卡在1回合只能发动1张。
①：自己场上有「魔弹」怪兽存在的场合，以场上1只表侧表示怪兽为对象才能发动。直到回合结束时，那只怪兽的攻击力·守备力变成0，效果无效化。

If you control a "Magical Musket" monster: Target 1 face-up monster on the field; until the end of this turn, change its ATK/DEF to 0, also it has its effects negated. You can only activate 1 "Magical Musket - Cross-Domination" per turn. -/
def magicalMusketCrossDomination : Card :=
  { name := "魔弹-交叉统治者", kind := .spell .quick (.setStat { who := (.one {}), val := (.const 0), dfn := true, negate := true }), series := ["Magical Musket"], once := true, ifControl := [{ filter := { series := some "Magical Musket" } }] }

/-- 魔法石采掘（Magical Stone Excavation）· 通常魔法 · 密码 98494543

①：丢弃2张手卡，以自己墓地1张魔法卡为对象才能发动。那张卡加入手卡。

Discard 2 cards, then target 1 Spell in your GY; add it to your hand. -/
def magicalStoneExcavation : Card :=
  { name := "魔法石采掘", kind := .spell .normal (.recover { sort := .spell none }) (cost := .discard 2) }

/-- 磁力召唤圆 LV2（Magnet Circle LV2）· 通常魔法 · 密码 94940436

从手卡特殊召唤1只2星以下的机械族怪兽。

Special Summon 1 Level 2 or lower Machine monster from your hand. -/
def magnetCircleLV2 : Card :=
  { name := "磁力召唤圆 LV2", kind := .spell .normal (.summonCard .hand { races := [.machine], maxLevel := 2 } none), series := ["Magnet", "LV"] }

/-- 威风妖怪旋风（Majespecter Cyclone）· 速攻魔法 · 密码 49366157

①：把自己场上1只魔法师族·风属性怪兽解放，以对方场上1只怪兽为对象才能发动。那只怪兽破坏。

Tribute 1 WIND Spellcaster monster, then target 1 monster your opponent controls; destroy it. -/
def majespecterCyclone : Card :=
  { name := "威风妖怪旋风", kind := .spell .quick (.destroyMonster { side := some .opp, faceDown := true }) (cost := .tribute 1 { attrs := [.wind], races := [.spellcaster], faceDown := true }), series := ["Majespecter"] }

/-- 邪气退散（Malice Dispersion）· 速攻魔法 · 密码 13626450

丢弃1张手卡。场上表侧表示存在的永续陷阱卡全部破坏。

Discard 1 card; destroy all face-up Continuous Traps on the field. -/
def maliceDispersion : Card :=
  { name := "邪气退散", kind := .spell .quick (.sweep { faceDown := false, f := { sort := .trap (some .continuous) } }) (cost := .discard 1) }

/-- 最后的进军（March Towards Ragnarok）· 速攻魔法 · 密码 28643791

选择自己场上表侧表示存在的1只名字带有「极神」的怪兽发动。直到这个回合的结束阶段时，选择的怪兽的效果无效化，不受这张卡以外的魔法·陷阱卡的效果影响。

Target 1 "Aesir" monster you control; until the end of this turn, its effects are negated, also that face-up monster is unaffected by the effects of other Spells/Traps. -/
def marchTowardsRagnarok : Card :=
  { name := "最后的进军", kind := .spell .quick (.pump { f := { series := some "Aesir", side := some .mine }, n := 0, negate := true, immune := some { kinds := [.spell, .trap] } }) }

/-- 咒魂之假面（Mask of the Accursed）· 装备魔法 · 密码 56948373 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

这张卡装备的怪兽不能攻击。装备怪兽的控制者在自己的每次的准备阶段受到500分的伤害。

The equipped monster cannot attack. Once per turn, during your Standby Phase: Inflict 500 damage to the controller of the equipped monster. -/
def maskOfTheAccursed : Card :=
  { name := "咒魂之假面", kind := .spell .equip (.attach {}) (auras := [.noAttack {}]), series := ["Mask"] }

/-- 冰结界的纹章（Medallion of the Ice Barrier）· 通常魔法 · 密码 84206435

①：从卡组把1只「冰结界」怪兽加入手卡。

Add 1 "Ice Barrier" monster from your Deck to your hand. -/
def medallionOfTheIceBarrier : Card :=
  { name := "冰结界的纹章", kind := .spell .normal (.search { series := some "Ice Barrier" } false false), series := ["Ice Barrier"] }

/-- 童话动物的追逐游戏（Melffy Tag）· 速攻魔法 · 密码 37256135

这个卡名的卡在1回合只能发动1张。
①：以自己墓地1只「童话动物」怪兽为对象才能发动。那只怪兽特殊召唤。

Target 1 "Melffy" monster in your GY; Special Summon it. You can only activate 1 "Melffy Tag" per turn. -/
def melffyTag : Card :=
  { name := "童话动物的追逐游戏", kind := .spell .quick (.reborn true { series := some "Melffy" }), series := ["Melffy"], once := true }

/-- 和平使者（Messenger of Peace）· 永续魔法 · 密码 44656491 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

场上表侧表示存在的攻击力1500以上的怪兽不能攻击宣言。这张卡的控制者在每次自己的准备阶段支付100基本分。或者不支付100基本分让这张卡破坏。

Monsters with 1500 or more ATK cannot declare an attack. Once per turn, during your Standby Phase, pay 100 LP or destroy this card. -/
def messengerOfPeace : Card :=
  { name := "和平使者", kind := .spell .continuous .nothing (auras := [.noAttack { minAtk := 1500 }]) }

/-- 死亡流星（Meteor of Destruction）· 通常魔法 · 密码 33767325

给与对方基本分1000分伤害。对方基本分是3000以下的场合这张卡不能发动。

If your opponent's Life Points are higher than 3000: Inflict 1000 damage to your opponent. -/
def meteorOfDestruction : Card :=
  { name := "死亡流星", kind := .spell .normal (.damage 1000 0), ifLP := some (.oppAtLeast 3001) }

/-- 精神操作（Mind Control）· 通常魔法 · 密码 37520316

①：以对方场上1只怪兽为对象才能发动。那只怪兽的控制权直到结束阶段得到。这个效果得到控制权的怪兽不能攻击宣言，不能解放。

Target 1 monster your opponent controls; until the End Phase, take control of that target, but it cannot declare an attack or be Tributed. -/
def mindControl : Card :=
  { name := "精神操作", kind := .spell .normal (.control { faceDown := true } { how := .bound }) }

/-- 雾状躯体（Mist Body）· 装备魔法 · 密码 47529357

装备怪兽不会被战斗破坏。

The equipped monster cannot be destroyed by battle. -/
def mistBody : Card :=
  { name := "雾状躯体", kind := .spell .equip (.attach {}) (auras := [.battleProof]) }

/-- 燃烧熔岩（Molten Destruction）· 场地魔法 · 密码 19384334

全部的炎属性的怪兽攻击力上升500，守备力下降400。

Increase the ATK of all FIRE monsters by 500 points and decrease their DEF by 400 points. -/
def moltenDestruction : Card :=
  { name := "燃烧熔岩", kind := .spell .field .nothing (auras := [.stats { attrs := [.fire] } 500 0 0 400]), series := ["Attribute Booster"] }

/-- 死者苏生（Monster Reborn）· 通常魔法 · 密码 83764718

①：以自己或对方的墓地1只怪兽为对象才能发动。那只怪兽在自己场上特殊召唤。

Target 1 monster in either GY; Special Summon it. -/
def monsterReborn : Card :=
  { name := "死者苏生", kind := .spell .normal (.reborn false) }

/-- 死者转生（Monster Reincarnation）· 通常魔法 · 密码 74848038

①：丢弃1张手卡，以自己墓地1只怪兽为对象才能发动。那只怪兽加入手卡。

Discard 1 card, then target 1 monster in your GY; add it to your hand. -/
def monsterReincarnation : Card :=
  { name := "死者转生", kind := .spell .normal (.recover {}) (cost := .discard 1) }

/-- 山（Mountain）· 场地魔法 · 密码 50913601

全部龙族·鸟兽族·雷族的怪兽攻击力·守备力上升200。

All Dragon, Winged Beast, and Thunder monsters on the field gain 200 ATK/DEF. -/
def mountain : Card :=
  { name := "山", kind := .spell .field .nothing (auras := [.stats { races := [.dragon, .wingedBeast, .thunder] } 200 0 200 0]), series := ["Type Booster"] }

/-- 魔钟洞（Mystic Mine）· 场地魔法 · 密码 76375976 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：对方场上的怪兽数量比自己场上的怪兽多的场合，对方不能把怪兽的效果发动，也不能攻击宣言。
②：自己场上的怪兽数量比对方场上的怪兽多的场合，自己不能把怪兽的效果发动，也不能攻击宣言。
③：自己·对方的结束阶段，双方场上的怪兽数量相同的场合发动。这张卡破坏。

If your opponent controls more monsters than you do, your opponent cannot activate monster effects or declare an attack. If you control more monsters than your opponent does, you cannot activate monster effects or declare an attack. Once per turn, during the End Phase, if both players control the same number of monsters: Destroy this card. -/
def mysticMine : Card :=
  { name := "魔钟洞", kind := .spell .field .nothing (auras := [.gag .more { monsters := true }, .moreNoAttack]) }

/-- 暗黑地带（Mystic Plasma Zone）· 场地魔法 · 密码 18161786

全部的暗属性的怪兽攻击力上升500，守备力下降400。

Increase the ATK of all DARK monsters by 500 points and decrease their DEF by 400 points. -/
def mysticPlasmaZone : Card :=
  { name := "暗黑地带", kind := .spell .field .nothing (auras := [.stats { attrs := [.dark] } 500 0 0 400]), series := ["Attribute Booster"] }

/-- 魔性之月（Mystical Moon）· 装备魔法 · 密码 36607978

兽战士族怪兽才能装备。装备怪兽的攻击力·守备力上升300。

Equip only to a Beast-Warrior-Type monster. It gains 300 ATK and DEF. -/
def mysticalMoon : Card :=
  { name := "魔性之月", kind := .spell .equip (.attach { races := [.beastWarrior] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 旋风（Mystical Space Typhoon）· 速攻魔法 · 密码 5318639

①：以场上1张魔法·陷阱卡为对象才能发动。那张卡破坏。

Target 1 Spell/Trap on the field; destroy that target. -/
def mysticalSpaceTyphoon : Card :=
  { name := "旋风", kind := .spell .quick (.removeSpellTrap false), series := ["Cyclone"] }

/-- 夜摄（Night Beam）· 通常魔法 · 密码 89882100

①：以对方场上盖放的1张魔法·陷阱卡为对象才能发动。盖放的那张卡破坏。对方不能对应这张卡的发动把作为对象的卡发动。

Target 1 Set Spell/Trap your opponent controls; destroy that target. Your opponent cannot activate the targeted card in response to this card's activation. -/
def nightBeam : Card :=
  { name := "夜摄", kind := .spell .normal (.destroyCard { monsters := false, side := some .opp, faceUp := false }), limit := { aimed := true } }

/-- 绝对魔法禁止区域（Non-Spellcasting Area）· 永续魔法 · 密码 20065549

场上所有表侧表示的效果怪兽以外的怪兽不受魔法效果的影响。

All face-up monsters, except for Effect Monsters, are unaffected by other Spell effects. -/
def nonSpellcastingArea : Card :=
  { name := "绝对魔法禁止区域", kind := .spell .continuous .nothing (auras := [.exempt { plain := true, immune := { kinds := [.spell] } }]) }

/-- 法理的祈祷（Novox's Prayer）· 仪式魔法 · 密码 43694075

「法理守护者」的降临必要。必须从场上或者手札，牺牲奉献等级合计为7个以上的卡。

This card is used to Ritual Summon "Skull Guardian". You must also offer monsters whose total Level Stars equal 7 or more as a Tribute from the field or your hand. -/
def novoxsPrayer : Card :=
  { name := "法理的祈祷", kind := .spell .ritual (.ritual { name := some "法理守护者" } false) }

/-- O-超越灵魂（O - Oversoul）· 通常魔法 · 密码 63703130

①：以自己墓地1只「元素英雄」通常怪兽为对象才能发动。那只怪兽特殊召唤。

Target 1 "Elemental HERO" Normal Monster in your GY; Special Summon that target. -/
def oOversoul : Card :=
  { name := "O-超越灵魂", kind := .spell .normal (.reborn true { series := some "Elemental HERO", normal := true }) }

/-- 扰乱三角飓风！！（Ojama Delta Hurricane!!）· 通常魔法 · 密码 8251996

当「扰乱·绿」「扰乱·黄」「扰乱·黑」在自己场上以表侧表示存在时这张卡才能发动。破坏对方场上存在的所有卡。

If you control "Ojama Green", "Ojama Yellow", and "Ojama Black": Destroy all cards your opponent controls. -/
def ojamaDeltaHurricane : Card :=
  { name := "扰乱三角飓风！！", kind := .spell .normal (.sweep { mine := false, monsters := true }), series := ["Ojama"], ifControl := [{ filter := { name := some "扰乱·绿" } }, { filter := { name := some "扰乱·黄" } }, { filter := { name := some "扰乱·黑" } }] }

/-- 动态密码（One-Time Passcode）· 通常魔法 · 密码 93104632

这个卡名的卡在1回合只能发动1张。
①：在自己场上把1只「安全令牌衍生物」（电子界族·光·4星·攻/守2000）守备表示特殊召唤。

Special Summon 1 "Security Token" (Cyberse/LIGHT/Level 4/ATK 2000/DEF 2000) in Defense Position. You can only activate 1 "One-Time Passcode" per turn. -/
def oneTimePasscode : Card :=
  { name := "动态密码", kind := .spell .normal (.tokens { name := "安全令牌衍生物", level := 4, atk := 2000, dfn := 2000, race := .cyberse, attr := .light } 1), once := true }

/-- 炎王的急袭（Onslaught of the Fire Kings）· 通常魔法 · 密码 22993208

这个卡名的卡在1回合只能发动1张。
①：只有对方场上才有怪兽存在的场合才能发动。从卡组把1只兽族·兽战士族·鸟兽族的炎属性怪兽特殊召唤。这个效果特殊召唤的怪兽的效果无效化，结束阶段破坏。

If only your opponent controls a monster: Special Summon 1 FIRE Beast, Beast-Warrior, or Winged Beast monster from your Deck, but its effects are negated, also destroy it during the End Phase. You can only activate 1 "Onslaught of the Fire Kings" per turn. -/
def onslaughtOfTheFireKings : Card :=
  { name := "炎王的急袭", kind := .spell .normal (.summonCard { fromDeck := true, negate := true } { attrs := [.fire], races := [.beast, .beastWarrior, .wingedBeast] } none), series := ["Fire King"], once := true, ifNoMonsters := true, ifOppMonsters := true }

/-- 昼夜的大火灾（Ookazi）· 通常魔法 · 密码 19523799

给与对方基本分800分伤害。

Inflict 800 damage to your opponent. -/
def ookazi : Card :=
  { name := "昼夜的大火灾", kind := .spell .normal (.damage 800 0) }

/-- 光学迷彩铠甲（Opti-Camouflage Armor）· 装备魔法 · 密码 44762290

只能给1星的怪兽装备。装备这张卡的怪兽可以对对方进行直接攻击。

You can only equip this card to a Level 1 monster. A monster equipped with this card can attack your opponent's Life Points directly. -/
def optiCamouflageArmor : Card :=
  { name := "光学迷彩铠甲", kind := .spell .equip (.attach { minLevel := 1, maxLevel := 1 }) (auras := [.direct]) }

/-- 异界空间-A地带（Otherworld - The "A" Zone）· 场地魔法 · 密码 60946968

对方怪兽和自己场上存在的名字带有「外星」的怪兽战斗的场合，对方怪兽的攻击力·守备力只在伤害计算时下降300。

If your opponent's monster battles an "Alien" monster you control, the opponent's monster loses 300 ATK and DEF during damage calculation only. -/
def otherworldTheAZone : Card :=
  { name := "异界空间-A地带", kind := .spell .field .nothing (auras := [.clash { f := { side := some .opp }, foe := some { series := some "Alien", side := some .mine, faceDown := true }, atkDown := 300, defDown := 300 }]) }

/-- 所有者的刻印（Owner's Seal）· 通常魔法 · 密码 9720537

①：场上的全部怪兽的控制权回归原本持有者。

Return control of all monsters on the field to their owners. -/
def ownersSeal : Card :=
  { name := "所有者的刻印", kind := .spell .normal .returnAll }

/-- 强制切断（Packet Swap）· 通常魔法 · 密码 75153328

这个卡名的卡在1回合只能发动1张。
①：以连接怪兽以外的自己场上1只表侧表示怪兽和对方场上1只连接怪兽为对象才能发动。那2只怪兽的控制权交换。

Target 1 face-up non-Link Monster you control and 1 Link Monster your opponent controls; switch control of those monsters. You can only activate 1 "Packet Swap" per turn. -/
def packetSwap : Card :=
  { name := "强制切断", kind := .spell .normal (.swap { notType := some .link } { type := some .link }), once := true }

/-- 平行龙卷（Parallel Twister）· 通常魔法 · 密码 83102080

①：把这张卡以外的自己场上1张魔法·陷阱卡送去墓地，以场上1张卡为对象才能发动。那张卡破坏。

Send 1 other Spell/Trap Card you control to the Graveyard, then target 1 card on the field; destroy it. -/
def parallelTwister : Card :=
  { name := "平行龙卷", kind := .spell .normal (.destroyCard {}) (cost := .sendST 1 { sort := .spellTrap }) }

/-- 麻药（Paralyzing Potion）· 装备魔法 · 密码 50152549

机械族以外的怪兽装备可能。装备怪兽不能攻击宣言。

A non Machine-Type monster equipped with this card cannot attack. -/
def paralyzingPotion : Card :=
  { name := "麻药", kind := .spell .equip (.attach { notRaces := [.machine] }) (auras := [.noAttack {}]) }

/-- 守护神之矛（Phalanx Pike）· 装备魔法 · 密码 42709949

装备怪兽的攻击力上升双方墓地存在的和装备怪兽同名的卡数量×900的数值。

The equipped monster gains 900 ATK for each card in either Graveyard that has the same name it does. -/
def phalanxPike : Card :=
  { name := "守护神之矛", kind := .spell .equip (.attach {}) (auras := [.flux { atkUp := 900, per := some { f := { sort := .any }, myGrave := true, oppGrave := true, sameName := true } }]) }

/-- 光子引导（Photon Lead）· 速攻魔法 · 密码 35848254

从手卡把1只4星以下的光属性怪兽表侧攻击表示特殊召唤。

Special Summon 1 Level 4 or lower LIGHT monster from your hand in face-up Attack Position. -/
def photonLead : Card :=
  { name := "光子引导", kind := .spell .quick (.summonCard .hand { attrs := [.light], maxLevel := 4 } (some .attack)), series := ["Photon"] }

/-- 极弱音（Pianissimo）· 速攻魔法 · 密码 70899775

①：以自己场上1只表侧表示怪兽为对象才能发动。这个回合，那只表侧表示怪兽的原本攻击力变成100，不会被战斗·效果破坏。

Target 1 face-up monster you control; this turn, that face-up monster's original ATK becomes 100, also that face-up monster cannot be destroyed by battle or card effects. -/
def pianissimo : Card :=
  { name := "极弱音", kind := .spell .quick (.setStat { who := (.one { side := some .mine }), val := (.origTo 100), ward := some { battle := true, destroy := true }, fresh := true }) }

/-- 提斯蒂娜的嬉戏（Play of the Tistina）· 速攻魔法 · 密码 13070280

这个卡名的卡在1回合只能发动1张。
①：从自己的手卡·墓地把1只「提斯蒂娜」怪兽守备表示特殊召唤。这个效果特殊召唤的怪兽在结束阶段回到手卡。

Special Summon 1 "Tistina" monster from your hand or GY in Defense Position, but return it to the hand during the End Phase. You can only activate 1 "Play of the Tistina" per turn. -/
def playOfTheTistina : Card :=
  { name := "提斯蒂娜的嬉戏", kind := .spell .quick (.summonCard .handOrGrave { series := some "Tistina" } (some .defense)), series := ["Tistina"], once := true }

/-- 剧毒链（Poison Chain）· 永续魔法 · 密码 33302407 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己回合没有进行战斗的场合，结束阶段时可以把自己场上表侧表示存在的名字带有「链」的怪兽数量的卡从对方卡组上面送去墓地。

During the End Phase of your turn, if you did not attack, you can make your opponent send cards equal to the number of face-up "Iron Chain" monsters you control from the top of their Deck to the Graveyard. -/
def poisonChain : Card :=
  { name := "剧毒链", kind := .spell .continuous .nothing }

/-- 隐居者的猛毒药（Poison of the Old Man）· 速攻魔法 · 密码 8842266

①：可以从以下效果选择1个发动。
●自己回复1200基本分。
●给与对方800伤害。

Activate 1 of these effects;
● Gain 1200 LP.
● Inflict 800 damage to your opponent. -/
def poisonOfTheOldMan : Card :=
  { name := "隐居者的猛毒药", kind := .spell .quick (.gainLP 1200), alt := [.damage 800 0] }

/-- 融合（Polymerization）· 通常魔法 · 密码 24094653 / 27847700

①：自己的手卡·场上的怪兽作为融合素材，把1只融合怪兽融合召唤。

Fusion Summon 1 Fusion Monster from your Extra Deck, using monsters from your hand or field. -/
def polymerization : Card :=
  { name := "融合", kind := .spell .normal (.fusion {} true), series := ["Polymerization"] }

/-- 强欲而贪欲之壶（Pot of Desires）· 通常魔法 · 密码 35261759

这个卡名的卡在1回合只能发动1张。
①：从自己卡组上面把10张卡里侧除外才能发动。自己抽2张。

Banish 10 cards from the top of your Deck, face-down; draw 2 cards. You can only activate 1 "Pot of Desires" per turn. -/
def potOfDesires : Card :=
  { name := "强欲而贪欲之壶", kind := .spell .normal (.draw 2) (cost := .banishTop 10 12), series := ["Greed"], once := true }

/-- 强欲之壶（Pot of Greed）· 通常魔法 · 密码 55144522

①：自己抽2张。

Draw 2 cards. -/
def potOfGreed : Card :=
  { name := "强欲之壶", kind := .spell .normal (.draw 2), series := ["Greed"] }

/-- 金满之壶（Pot of Riches）· 通常魔法 · 密码 96598015

这个卡名的卡在1回合只能发动1张，这张卡发动的回合，自己不能作灵摆召唤以外的特殊召唤。
①：从自己的额外卡组的表侧表示的灵摆怪兽以及自己墓地的灵摆怪兽之中选合计3只，回到卡组洗切。那之后，自己从卡组抽2张。

Shuffle 3 Pendulum Monsters into the Deck, from your GY and/or face-up from your Extra Deck, then draw 2 cards. You can only activate 1 "Pot of Riches" per turn. You cannot Special Summon the turn you activate this card, except by Pendulum Summon. -/
def potOfRiches : Card :=
  { name := "金满之壶", kind := .spell .normal .refill, series := ["Greed"], once := true, oath := { noSpecial := true, spHows := [.pendulum false, .pendulum true] } }

/-- 波塞冬之力（Power of Kaishin）· 装备魔法 · 密码 77027445

水族才能装备。1只装备怪兽的攻击力和守备力上升300。

Equip only to an Aqua monster. It gains 300 ATK/DEF. -/
def powerOfKaishin : Card :=
  { name := "波塞冬之力", kind := .spell .equip (.attach { races := [.aqua] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 过早的埋葬（Premature Burial）· 装备魔法 · 密码 70828912

①：支付800基本分，以自己墓地1只怪兽为对象才能把这张卡发动。那只怪兽攻击表示特殊召唤，把这张卡装备。这张卡破坏时那只怪兽破坏。

Activate this card by paying 800 LP, then target 1 monster in your GY; Special Summon it in Attack Position and equip it with this card. When this card is destroyed, destroy the equipped monster. -/
def prematureBurial : Card :=
  { name := "过早的埋葬", kind := .spell .equip (.reborn true) (cost := .payLP 800), bond := { destroyed := true } }

/-- 检疫（Quarantine）· 永续魔法 · 密码 90519313 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

①：自己·对方的结束阶段以对方场上盖放的1张魔法·陷阱卡为对象才能把这个效果发动。把那张卡确认，回到原状。

Once per turn, during the End Phase: You can target 1 Set Spell/Trap Card your opponent controls; reveal it, then return it to its original position. -/
def quarantine : Card :=
  { name := "检疫", kind := .spell .continuous .nothing }

/-- 速攻旋转（Quick Launch）· 速攻魔法 · 密码 31443476

①：从卡组把1只「弹丸」怪兽特殊召唤。这个效果特殊召唤的怪兽不能攻击，结束阶段破坏。

Special Summon 1 "Rokket" monster from your Deck, but it cannot attack, also destroy it during the End Phase. -/
def quickLaunch : Card :=
  { name := "速攻旋转", kind := .spell .quick (.summonCard { fromDeck := true, limit := .noAttack } { series := some "Rokket" } none) }

/-- 狂植物的泛滥（Raging Mad Plants）· 速攻魔法 · 密码 95507060 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己场上表侧表示存在的植物族怪兽的攻击力直到这个回合的结束阶段时上升自己墓地存在的植物族怪兽数量×300的数值。这个回合的结束阶段时，自己场上表侧表示存在的植物族怪兽全部破坏。

All Plant-Type monsters you currently control gain 300 ATK for each Plant-Type monster currently in your Graveyard, until the end of this turn. During the End Phase, destroy all Plant-Type monsters you control. -/
def ragingMadPlants : Card :=
  { name := "狂植物的泛滥", kind := .spell .quick (.raise { f := { races := [.plant] }, n := 300, per := some { myGrave := some { races := [.plant] } }, need := true }) }

/-- 雷击（Raigeki）· 通常魔法 · 密码 12580477

①：对方场上的怪兽全部破坏。

Destroy all monsters your opponent controls. -/
def raigeki : Card :=
  { name := "雷击", kind := .spell .normal (.destroyMonsters false true), series := ["Raigeki"] }

/-- 雷鸣（Raimei）· 通常魔法 · 密码 56260110

对方受到300分的伤害。

Decrease your opponent's Life Points by 300 points. -/
def raimei : Card :=
  { name := "雷鸣", kind := .spell .normal (.damage 300 0) }

/-- 虹之桥梁（Rainbow Bridge）· 通常魔法 · 密码 63945693

①：从卡组把1张「宝玉」魔法·陷阱卡加入手卡。

Add 1 "Crystal" Spell/Trap from your Deck to your hand. -/
def rainbowBridge : Card :=
  { name := "虹之桥梁", kind := .spell .normal (.search { series := some "Crystal", sort := .spellTrap } false false), series := ["Rainbow Bridge"] }

/-- 体温上升（Raise Body Heat）· 装备魔法 · 密码 51267887

恐龙族怪兽可以装备。装备怪兽的攻击力·守备力上升300。

Equip only to a Dinosaur monster. It gains 300 ATK/DEF. -/
def raiseBodyHeat : Card :=
  { name := "体温上升", kind := .spell .equip (.attach { races := [.dinosaur] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 再融合（Re-Fusion）· 装备魔法 · 密码 74694807

①：支付800基本分，以自己墓地1只融合怪兽为对象才能把这张卡发动。那只怪兽特殊召唤，把这张卡装备。这张卡破坏时那只怪兽除外。

Activate this card by paying 800 LP, then target 1 Fusion Monster in your GY; Special Summon it and equip it with this card. When this card is destroyed, banish the equipped monster. -/
def reFusion : Card :=
  { name := "再融合", kind := .spell .equip (.reborn true { how := some .fusion }) (cost := .payLP 800), series := ["Polymerization"], bond := { destroyed := true, banish := true } }

/-- 简素融合（Ready Fusion）· 通常魔法 · 密码 63854005

这个卡名的卡在1回合只能发动1张。
①：支付1000基本分才能发动。除效果怪兽外的1只6星以下的融合怪兽当作融合召唤从额外卡组特殊召唤。这个效果特殊召唤的怪兽不能攻击，结束阶段破坏。

Pay 1000 LP; Special Summon 1 Level 6 or lower non-Effect Fusion Monster from your Extra Deck, but it cannot attack, also destroy it during the End Phase. (This is treated as a Fusion Summon.) You can only activate 1 "Ready Fusion" per turn. -/
def readyFusion : Card :=
  { name := "简素融合", kind := .spell .normal (.fromExtra { maxLevel := 6, only := some .plain } true .noAttack) (cost := .payLP 1000), series := ["Fusion"], once := true }

/-- 死神的大镰-断魂（Reaper Scythe - Dreadscythe）· 装备魔法 · 密码 81954378

「守护者·戴思塞斯」才能装备。
①：装备怪兽的攻击力上升双方墓地的怪兽数量×500。

Equip only to "Guardian Dreadscythe". It gains 500 ATK for each monster in the GYs. -/
def reaperScytheDreadscythe : Card :=
  { name := "死神的大镰-断魂", kind := .spell .equip (.attach { names := ["守护者·戴思塞斯"] }) (auras := [.per { f := {}, n := 500, myGrave := true, oppGrave := true }]) }

/-- 再生（Recycle）· 永续魔法 · 密码 96316857 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

在自己准备阶段支付300基本分，就可从存在于自己墓地的卡里选择1张怪兽卡以外的卡放回卡组最下方。

During your Standby Phase, by paying 300 Life Points, select 1 non-Monster Card in your Graveyard and return it to the bottom of your Deck. -/
def recycle : Card :=
  { name := "再生", kind := .spell .continuous .nothing }

/-- 红色药剂（Red Medicine）· 通常魔法 · 密码 38199696

自己的基本分回复500。

Increase your Life Points by 500 points. -/
def redMedicine : Card :=
  { name := "红色药剂", kind := .spell .normal (.gainLP 500) }

/-- 增援（Reinforcement of the Army）· 通常魔法 · 密码 32807846

①：从卡组把1只4星以下的战士族怪兽加入手卡。

Add 1 Level 4 or lower Warrior monster from your Deck to your hand. -/
def reinforcementOfTheArmy : Card :=
  { name := "增援", kind := .spell .normal (.search { races := [.warrior], maxLevel := 4 } false false) }

/-- 呼唤共鸣者（Resonator Call）· 通常魔法 · 密码 23008320

①：从卡组把1只「共鸣者」怪兽加入手卡。

Add 1 "Resonator" monster from your Deck to your hand. -/
def resonatorCall : Card :=
  { name := "呼唤共鸣者", kind := .spell .normal (.search { series := some "Resonator" } false false), series := ["Resonator"] }

/-- 指挥共鸣者（Resonator Command）· 速攻魔法 · 密码 8559524

这个卡名的卡在1回合只能发动1张。
①：从手卡丢弃1只「共鸣者」怪兽才能发动。从卡组把1只4星以下的恶魔族怪兽加入手卡。

Discard 1 "Resonator" monster; add 1 Level 4 or lower Fiend monster from your Deck to your hand. You can only activate 1 "Resonator Command" per turn. -/
def resonatorCommand : Card :=
  { name := "指挥共鸣者", kind := .spell .quick (.search { races := [.fiend], maxLevel := 4 } false false) (cost := .discard 1 { series := some "Resonator" }), series := ["Resonator"], once := true }

/-- 革命（Restructer Revolution）· 通常魔法 · 密码 99518961

对方受到（对方的手卡数×200）的伤害。

Inflict 200 points of damage to your opponent's Life Points for each card in your opponent's hand. -/
def restructerRevolution : Card :=
  { name := "革命", kind := .spell .normal (.tally 200 { oppHand := true }) }

/-- 查克拉的复活（Resurrection of Chakra）· 仪式魔法 · 密码 39399168

「查克拉」的降临必要。必须从场上或者手札，牺牲奉献等级合计为7个以上的卡。

This card is used to Ritual Summon "Chakra". You must also Tribute monsters from your hand or field whose total Levels equal 7 or more. -/
def resurrectionOfChakra : Card :=
  { name := "查克拉的复活", kind := .spell .ritual (.ritual { name := some "查克拉" } false) }

/-- 骷髅骑手的复活（Revival of Dokurorider）· 仪式魔法 · 密码 31066283

「骷髅骑手」降临必要。场上和手卡加起来总共6颗星以上的怪兽作祭品。

This card is used to Ritual Summon "Dokurorider". You must also Tribute monsters from your hand or field whose total Levels equal 6 or more. -/
def revivalOfDokurorider : Card :=
  { name := "骷髅骑手的复活", kind := .spell .ritual (.ritual { name := some "骷髅骑手" } false), series := ["Rider"] }

/-- 沙漠风暴（Rising Air Current）· 场地魔法 · 密码 45778932

全部的风属性的怪兽攻击力上升500，守备力下降400。

Increase the ATK of all WIND monsters by 500 points and decrease their DEF by 400 points. -/
def risingAirCurrent : Card :=
  { name := "沙漠风暴", kind := .spell .field .nothing (auras := [.stats { attrs := [.wind] } 500 0 0 400]), series := ["Attribute Booster"] }

/-- 限定解除（Ritual Foregone）· 通常魔法 · 密码 65450690

支付1000基本分。从手卡特殊召唤1只仪式怪兽。这个效果特殊召唤的仪式怪兽不能攻击，结束阶段时破坏。「限定解除」在1回合只能发动1张。

Pay 1000 LP; Special Summon 1 Ritual Monster from your hand, but it cannot attack, also destroy it during the End Phase. You can only activate 1 "Ritual Foregone" per turn. -/
def ritualForegone : Card :=
  { name := "限定解除", kind := .spell .normal (.summonCard { fromHand := true, limit := .noAttack, ritual := true } { how := some .ritual } none) (cost := .payLP 1000), once := true }

/-- 突进（Rush Recklessly）· 速攻魔法 · 密码 70046172

①：以场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力直到回合结束时上升700。

Target 1 face-up monster on the field; it gains 700 ATK until the end of this turn. -/
def rushRecklessly : Card :=
  { name := "突进", kind := .spell .quick (.pump { n := 700 }) }

/-- 治安战警队对决（S-Force Showdown）· 速攻魔法 · 密码 69761020

这个卡名的卡在1回合只能发动1张。
①：可以从以下效果选择1个发动。
●从手卡把1只「治安战警队」怪兽守备表示特殊召唤。
●以自己墓地1只「治安战警队」怪兽为对象才能发动。那只怪兽加入手卡。

Activate 1 of the following effects.
● Special Summon 1 "S-Force" monster from your hand in Defense Position.
● Target 1 "S-Force" monster in your GY; add it to your hand.
You can only activate 1 "S-Force Showdown" per turn. -/
def sForceShowdown : Card :=
  { name := "治安战警队对决", kind := .spell .quick (.summonCard .hand { series := some "S-Force" } (some .defense)), series := ["S-Force"], once := true, alt := [.recover { series := some "S-Force" }] }

/-- 剑窖（Saber Vault）· 场地魔法 · 密码 73787254

场上表侧表示存在的名字带有「X-剑士」的怪兽的攻击力上升自身等级×100，守备力下降自身等级×100。

Each face-up "X-Saber" monster on the field gains 100 ATK x its Level, and loses 100 DEF x its Level. -/
def saberVault : Card :=
  { name := "剑窖", kind := .spell .field .nothing (auras := [.flux { f := { series := some "X-Saber" }, atkUp := 100, per := some { f := {}, me := true, sum := some .level } }, .flux { f := { series := some "X-Saber" }, defDown := 100, per := some { f := {}, me := true, sum := some .level } }]), series := ["Saber"] }

/-- 飞龙炎（Salamandra）· 装备魔法 · 密码 32268901

炎属性怪兽才能装备。
①：装备怪兽的攻击力上升700。

Equip only to a FIRE monster. It gains 700 ATK. -/
def salamandra : Card :=
  { name := "飞龙炎", kind := .spell .equip (.attach { attrs := [.fire] }) (auras := [.stats {} 700 0 0 0]), series := ["Salamandra"] }

/-- 替罪羊（Scapegoat）· 速攻魔法 · 密码 73915051

这张卡发动的回合，自己不能用这张卡的效果以外把怪兽召唤·反转召唤·特殊召唤。
①：在自己场上把4只「羊衍生物」（兽族·地·1星·攻/守0）守备表示特殊召唤。这衍生物不能为上级召唤而解放。

Special Summon 4 "Sheep Tokens" (Beast/EARTH/Level 1/ATK 0/DEF 0) in Defense Position. They cannot be Tributed for a Tribute Summon. You cannot Summon other monsters the turn you activate this card (but you can Normal Set). -/
def scapegoat : Card :=
  { name := "替罪羊", kind := .spell .quick (.tokens { name := "羊衍生物", level := 1, atk := 0, dfn := 0, race := .beast, attr := .earth, noTribute := true } 4), oath := { noSpecial := true, spSelf := true, noSummon := true } }

/-- 深红狱防术（Scarlet Security）· 通常魔法 · 密码 50215517

自己场上有「红莲魔龙」表侧表示存在的场合才能发动。对方场上存在的魔法·陷阱卡全部破坏。

If you control a "Red Dragon Archfiend": Destroy all Spell and Trap Cards your opponent controls. -/
def scarletSecurity : Card :=
  { name := "深红狱防术", kind := .spell .normal (.destroySpellTraps false true), ifControl := [{ filter := { name := some "红莲魔龙" } }] }

/-- 六武众的影忍术（Secret Skills of the Six Samurai）· 速攻魔法 · 密码 79968632

这个卡名的卡在1回合只能发动1张。
①：把自己场上1只怪兽送去墓地，以除外的1只自己的「六武众」怪兽为对象才能发动。那只怪兽特殊召唤。

Send 1 monster you control to the GY, then target 1 of your banished "Six Samurai" monsters; Special Summon it. You can only activate 1 "Secret Skills of the Six Samurai" per turn. -/
def secretSkillsOfTheSixSamurai : Card :=
  { name := "六武众的影忍术", kind := .spell .quick (.reborn true { series := some "Six Samurai" } (pile := .banished)) (cost := .tribute 1 { faceDown := true } false true), series := ["Six Samurai"], once := true }

/-- 魔法族之里（Secret Village of the Spellcasters）· 场地魔法 · 密码 68462976

①：只有自己场上才有魔法师族怪兽存在的场合，对方不能把魔法卡发动。
②：自己场上没有魔法师族怪兽存在的场合，自己不能把魔法卡发动。

If only you control a Spellcaster monster, your opponent cannot activate Spell Cards. If you control no Spellcaster monsters, you cannot activate Spell Cards. -/
def secretVillageOfTheSpellcasters : Card :=
  { name := "魔法族之里", kind := .spell .field .nothing (auras := [.gag (.only { races := [.spellcaster] }) { spells := true }]) }

/-- 假种子（Seed of Deception）· 速攻魔法 · 密码 18752938

从手卡把1只2星以下的植物族怪兽特殊召唤。

Special Summon 1 Level 2 or lower Plant-Type monster from your hand. -/
def seedOfDeception : Card :=
  { name := "假种子", kind := .spell .quick (.summonCard .hand { races := [.plant], maxLevel := 2 } none) }

/-- 即神佛（Self-Mummification）· 速攻魔法 · 密码 15103313

选择自己场上存在的1只怪兽送去墓地。

Select 1 monster you control, and send it to the Graveyard. -/
def selfMummification : Card :=
  { name := "即神佛", kind := .spell .quick (.sendMonster { f := { side := some .mine, faceDown := true }, still := true }) }

/-- 右手持盾左手持剑（Shield & Sword）· 通常魔法 · 密码 52097679

这张卡的发动时场上表侧表示存在的全部怪兽的原本攻击力与原本守备力直到结束阶段时交换。

Switch the original ATK and DEF of all face-up monsters currently on the field, until the end of this turn. -/
def shieldSword : Card :=
  { name := "右手持盾左手持剑", kind := .spell .normal (.setStat { who := (.all true true {} true), val := .swapOrig, dfn := true }) }

/-- 盾碎（Shield Crush）· 通常魔法 · 密码 30683373

①：以场上1只守备表示怪兽为对象才能发动。那只守备表示怪兽破坏。

Target 1 Defense Position monster on the field; destroy that target. -/
def shieldCrush : Card :=
  { name := "盾碎", kind := .spell .normal (.destroyMonster { faceDown := true, defense := some true }) }

/-- 紫炎的霞城（Shien's Castle of Mist）· 场地魔法 · 密码 11102908

名字带有「六武众」的怪兽被攻击时，攻击怪兽的攻击力下降500。

When a "Six Samurai" monster is attacked, the attacking monster loses 500 ATK during damage calculation only. -/
def shiensCastleOfMist : Card :=
  { name := "紫炎的霞城", kind := .spell .field .nothing (auras := [.clash { role := some true, foe := some { series := some "Six Samurai", faceDown := true }, atkDown := 500 }]), series := ["Shien"] }

/-- 紫炎的狼烟（Shien's Smoke Signal）· 通常魔法 · 密码 54031490

①：从卡组把1只3星以下的「六武众」怪兽加入手卡。

Add 1 Level 3 or lower "Six Samurai" monster from your Deck to your hand. -/
def shiensSmokeSignal : Card :=
  { name := "紫炎的狼烟", kind := .spell .normal (.search { series := some "Six Samurai", maxLevel := 3 } false false), series := ["Shien"] }

/-- 紫炎的间者（Shien's Spy）· 通常魔法 · 密码 7672244

选择自己场上表侧表示存在的1只怪兽发动。直到这个回合的结束阶段时，选择的卡的控制权移给对方。

Target 1 face-up monster you control; give control of it to your opponent until the End Phase of this turn. -/
def shiensSpy : Card :=
  { name := "紫炎的间者", kind := .spell .normal (.control {} { how := .give }) }

/-- 光之城（Shine Palace）· 装备魔法 · 密码 82878489

光属性怪兽才能装备。
①：装备怪兽的攻击力上升700。

Equip only to a LIGHT monster. It gains 700 ATK. -/
def shinePalace : Card :=
  { name := "光之城", kind := .spell .equip (.attach { attrs := [.light] }) (auras := [.stats {} 700 0 0 0]) }

/-- 流星之弓-烨焰（Shooting Star Bow - Ceal）· 装备魔法 · 密码 95638658

装备这张卡的怪兽攻击力下降1000点。装备这张卡的怪兽可以对对方进行直接攻击。

The equipped monster loses 1000 ATK, but it can attack your opponent directly. -/
def shootingStarBowCeal : Card :=
  { name := "流星之弓-烨焰", kind := .spell .equip (.attach {}) (auras := [.stats {} 0 1000 0 0, .direct]) }

/-- 漏电（Short Circuit）· 通常魔法 · 密码 75967082

自己场上名字带有「电池人」的怪兽有3只以上表侧表示存在的场合才能发动。对方场上存在的卡全部破坏。

Activate only if you control 3 or more "Batteryman" monsters. Destroy all cards your opponent controls. -/
def shortCircuit : Card :=
  { name := "漏电", kind := .spell .normal (.sweep { mine := false, monsters := true }), ifControl := [{ filter := { series := some "Batteryman" }, count := 3 }] }

/-- 收缩（Shrink）· 速攻魔法 · 密码 55713623

①：以场上1只表侧表示怪兽为对象才能发动。那只怪兽的原本攻击力直到回合结束时变成一半。

Target 1 face-up monster on the field; its original ATK becomes halved until the end of this turn. -/
def shrink : Card :=
  { name := "收缩", kind := .spell .quick (.setStat { who := (.one {}), val := .halfOrig }) }

/-- 沉默的死者（Silent Doom）· 通常魔法 · 密码 42534368

①：以自己墓地1只通常怪兽为对象才能发动。那只怪兽守备表示特殊召唤。这个效果特殊召唤的怪兽不能攻击。

Target 1 Normal Monster in your GY; Special Summon it in Defense Position, but it cannot attack. -/
def silentDoom : Card :=
  { name := "沉默的死者", kind := .spell .normal (.reborn true { normal := true } true (lim := .noAttack)) }

/-- 银之弓矢（Silver Bow and Arrow）· 装备魔法 · 密码 1557499

天使族才能装备。1只装备怪兽的攻击力·守备力上升300。

A Fairy-Type monster equipped with this card increases its ATK and DEF by 300 points. -/
def silverBowAndArrow : Card :=
  { name := "银之弓矢", kind := .spell .equip (.attach { races := [.fairy] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 银龙的轰咆（Silver's Cry）· 速攻魔法 · 密码 87025064

这个卡名的卡在1回合只能发动1张。
①：以自己墓地1只龙族通常怪兽为对象才能发动。那只龙族怪兽特殊召唤。

Target 1 Dragon Normal Monster in your GY; Special Summon that target. You can only activate 1 "Silver's Cry" per turn. -/
def silversCry : Card :=
  { name := "银龙的轰咆", kind := .spell .quick (.reborn true { races := [.dragon], normal := true }), once := true }

/-- 摩天楼（Skyscraper）· 场地魔法 · 密码 63035430

①：「元素英雄」怪兽的攻击力只在向持有比自身的攻击力高的攻击力的怪兽攻击的伤害计算时上升1000。

If an "Elemental HERO" monster attacks a monster that has a higher ATK, the attacking monster gains 1000 ATK during damage calculation only. -/
def skyscraper : Card :=
  { name := "摩天楼", kind := .spell .field .nothing (auras := [.clash { f := { series := some "Elemental HERO" }, role := some true, weaker := true, atkUp := 1000 }]), series := ["Skyscraper"] }

/-- 地碎（Smashing Ground）· 通常魔法 · 密码 97169186

①：对方场上1只守备力最高的怪兽破坏。

Destroy the 1 face-up monster your opponent controls with the highest DEF (your choice, if tied). -/
def smashingGround : Card :=
  { name := "地碎", kind := .spell .normal (.destroyTop { dfn := true }) }

/-- 笑容世界（Smile World）· 通常魔法 · 密码 2099841

①：场上的全部怪兽的攻击力直到回合结束时上升场上的怪兽数量×100。

All face-up monsters currently on the field gain 100 ATK for each monster currently on the field, until the end of this turn. -/
def smileWorld : Card :=
  { name := "笑容世界", kind := .spell .normal (.raise { mine := true, opp := true, n := 100, per := some { mine := true, opp := true, need := false }, need := true }), series := ["Smile"] }

/-- 强夺（Snatch Steal）· 装备魔法 · 密码 45986603 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

可以给对方场上的怪兽装备。
①：得到装备怪兽的控制权。
②：对方准备阶段发动。对方回复1000基本分。

Equip only to an opponent's monster. Take control of the equipped monster. Once per turn, during your opponent's Standby Phase: They gain 1000 LP. -/
def snatchSteal : Card :=
  { name := "强夺", kind := .spell .equip (.attach { side := some .opp } true) }

/-- 草原（Sogen）· 场地魔法 · 密码 86318356

全部战士族·兽战士族的怪兽攻击力·守备力上升200。

All Warrior and Beast-Warrior monsters on the field gain 200 ATK/DEF. -/
def sogen : Card :=
  { name := "草原", kind := .spell .field .nothing (auras := [.stats { races := [.warrior, .beastWarrior] } 200 0 200 0]), series := ["Type Booster"] }

/-- 一族的团结（Solidarity）· 永续魔法 · 密码 86780027

①：自己墓地的全部怪兽的原本种族相同的场合，自己场上的那个种族的怪兽的攻击力上升800。

If you have only 1 original Type of monster in your Graveyard, all monsters you control with the same Type gain 800 ATK. -/
def solidarity : Card :=
  { name := "一族的团结", kind := .spell .continuous .nothing (auras := [.flux { f := { side := some .mine }, atkUp := 800, whens := [.kin], fixed := true }]) }

/-- 破邪之魔法壁（Sorcerous Spell Wall）· 场地魔法 · 密码 81231742

①：自己场上的怪兽在自己回合内攻击力上升300，对方回合内守备力上升300。

All monsters you control gain 300 ATK during your turn only. All monsters you control gain 300 DEF during your opponent's turn only. -/
def sorcerousSpellWall : Card :=
  { name := "破邪之魔法壁", kind := .spell .field .nothing (auras := [.flux { f := { side := some .mine }, atkUp := 300, whens := [.turn true], fixed := true }, .flux { f := { side := some .mine }, defUp := 300, whens := [.turn false], fixed := true }]) }

/-- 魂之解放（Soul Release）· 通常魔法 · 密码 5758500

①：以自己·对方的墓地的卡合计最多5张为对象才能发动。那些卡除外。

Target up to 5 cards in any GY(s); banish them. -/
def soulRelease : Card :=
  { name := "魂之解放", kind := .spell .normal (.banishGraves { sort := .any } 5 true) }

/-- 天使的鲜血（Soul of the Pure）· 通常魔法 · 密码 47852924

自己回复800点的基本分。

Increase your Life Points by 800 points. -/
def soulOfThePure : Card :=
  { name := "天使的鲜血", kind := .spell .normal (.gainLP 800) }

/-- 火星（Sparks）· 通常魔法 · 密码 76103675

给与对方基本分200分伤害。

Inflict 200 points of damage to your opponent's Life Points. -/
def sparks : Card :=
  { name := "火星", kind := .spell .normal (.damage 200 0) }

/-- 疾行再生（Speed Recovery）· 通常魔法 · 密码 88204302

①：以自己墓地1只「疾行机人」怪兽为对象才能发动。那只怪兽特殊召唤。
②：把墓地的这张卡除外，以自己墓地1只「疾行机人」怪兽为对象才能发动。那只怪兽加入手卡。这个效果在这张卡送去墓地的回合不能发动。

Target 1 "Speedroid" monster in your GY; Special Summon it. During your Main Phase, except the turn this card was sent to the GY: You can banish this card from your GY, then target 1 "Speedroid" monster in your GY; add it to your hand. -/
def speedRecovery : Card :=
  { name := "疾行再生", kind := .spell .normal (.reborn true { series := some "Speedroid" }), graveFx := some { effect := .recover { series := some "Speedroid" }, notFresh := true } }

/-- 疾行机人刮刮乐（Speedroid Scratch）· 通常魔法 · 密码 29114773

这个卡名的卡在1回合只能发动1张。
①：从手卡把1张「疾行机人」卡送去墓地才能发动。从卡组把1只「疾行机人」怪兽加入手卡。

Send 1 "Speedroid" card from your hand to the GY; add 1 "Speedroid" monster from your Deck to your hand. You can only activate 1 "Speedroid Scratch" per turn. -/
def speedroidScratch : Card :=
  { name := "疾行机人刮刮乐", kind := .spell .normal (.search { series := some "Speedroid" } false false) (cost := .discard 1 { series := some "Speedroid", sort := .any }), series := ["roid", "Speedroid"], once := true, sendCost := true }

/-- 魔法再生（Spell Reproduction）· 通常魔法 · 密码 29228529

将自己手卡中的2张魔法卡送去墓地。从自己墓地里选择1张魔法卡加入手卡。

Send 2 Spells from your hand to the GY, then target 1 Spell in your GY; add it to your hand. -/
def spellReproduction : Card :=
  { name := "魔法再生", kind := .spell .normal (.recover { sort := .spell none }) (cost := .discard 2 { sort := .spell none }), sendCost := true }

/-- 奥义之魔导书（Spellbook of Secrets）· 通常魔法 · 密码 89739383

这个卡名的卡在1回合只能发动1张。
①：从卡组把「奥义之魔导书」以外的1张「魔导书」卡加入手卡。

Add 1 "Spellbook" card from your Deck to your hand, except "Spellbook of Secrets". You can only activate 1 "Spellbook of Secrets" per turn. -/
def spellbookOfSecrets : Card :=
  { name := "奥义之魔导书", kind := .spell .normal (.search { series := some "Spellbook", sort := .any, except := ["奥义之魔导书"] } false false), series := ["Prophecy", "Spellbook"], once := true }

/-- 律法之魔导书（Spellbook of Wisdom）· 速攻魔法 · 密码 88616795

①：可以以场上1只魔法师族怪兽为对象，从以下效果选择1个发动。
●这个回合，那只表侧表示怪兽不受这张卡以外的魔法卡的效果影响。
●这个回合，那只表侧表示怪兽不受陷阱卡的效果影响。

Target 1 Spellcaster monster on the field, then activate 1 of these effects;
● That face-up monster is unaffected by other Spell effects this turn.
● That face-up monster is unaffected by Trap effects this turn. -/
def spellbookOfWisdom : Card :=
  { name := "律法之魔导书", kind := .spell .quick (.pump { f := { races := [.spellcaster] }, n := 0, immune := some { kinds := [.spell] } }), series := ["Spellbook", "Prophecy"], alt := [.pump { f := { races := [.spellcaster] }, n := 0, immune := some { kinds := [.trap] } }] }

/-- 灵子纠缠（Spiritual Entanglement）· 通常魔法 · 密码 28234578

这个卡名的卡在1回合只能发动1张。
①：以对方场上1只表侧表示怪兽为对象才能发动。那只怪兽直到结束阶段除外。

Target 1 face-up monster your opponent controls; banish it until the End Phase. You can only activate 1 "Spiritual Entanglement" per turn. -/
def spiritualEntanglement : Card :=
  { name := "灵子纠缠", kind := .spell .normal (.destroyCard { spellTraps := false, side := some .opp, faceDown := false } true), once := true }

/-- 精灵的祝福（Sprite's Blessing）· 仪式魔法 · 密码 37626500

光属性仪式怪兽的降临必需。
①：等级合计直到变成和仪式召唤的怪兽相同为止，把自己的手卡·场上的怪兽解放，从手卡把1只光属性仪式怪兽仪式召唤。

This card can be used to Ritual Summon any LIGHT Ritual Monster. You must also Tribute monsters from your hand or field whose total Levels exactly equal the Level of the Ritual Monster you Ritual Summon. -/
def spritesBlessing : Card :=
  { name := "精灵的祝福", kind := .spell .ritual (.ritual { attrs := [.light] } true) }

/-- 钢甲壳（Steel Shell）· 装备魔法 · 密码 2370081

水属性怪兽才能装备。装备怪兽的攻击力上升400，守备力下降200。

A WATER monster equipped with this card increases its ATK by 400 points and decreases its DEF by 200 points. -/
def steelShell : Card :=
  { name := "钢甲壳", kind := .spell .equip (.attach { attrs := [.water] }) (auras := [.stats {} 400 0 0 200]), series := ["Attribute Booster"] }

/-- 兴奋剂（Stim-Pack）· 装备魔法 · 密码 83225447 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

装备怪兽的攻击力上升700。自己的每次的准备阶段装备怪兽的攻击力下降200。

The equipped monster gains 700 ATK. During each of your Standby Phases, the equipped monster loses 200 ATK. -/
def stimPack : Card :=
  { name := "兴奋剂", kind := .spell .equip (.attach {}) (auras := [.stats {} 700 0 0 0]) }

/-- 『守备』封禁（Stop Defense）· 通常魔法 · 密码 63102017

①：以对方场上1只守备表示怪兽为对象才能发动。那只对方怪兽变成表侧攻击表示。

Target 1 Defense Position monster your opponent controls; change that target to Attack Position. -/
def stopDefense : Card :=
  { name := "『守备』封禁", kind := .spell .normal .toAttack }

/-- 迷途的羔羊（Stray Lambs）· 通常魔法 · 密码 60764581

这张卡发动的回合，自己不能用这张卡的效果以外把怪兽召唤·反转召唤·特殊召唤。
①：在自己场上把2只「羔羊衍生物」（兽族·地·1星·攻/守0）守备表示特殊召唤。

Special Summon 2 "Lamb Tokens" (Beast/EARTH/Level 1/ATK 0/DEF 0) in Defense Position. You cannot Summon other monsters the turn you activate this card (but you can Set). -/
def strayLambs : Card :=
  { name := "迷途的羔羊", kind := .spell .normal (.tokens { name := "羔羊衍生物", level := 1, atk := 0, dfn := 0, race := .beast, attr := .earth } 2), oath := { noSpecial := true, spSelf := true, noSummon := true } }

/-- 召唤师的技艺（Summoner's Art）· 通常魔法 · 密码 79816536

①：从卡组把1只5星以上的通常怪兽加入手卡。

Add 1 Level 5 or higher Normal Monster from your Deck to your hand. -/
def summonersArt : Card :=
  { name := "召唤师的技艺", kind := .spell .normal (.search { minLevel := 5, normal := true } false false) }

/-- 浮上（Surface）· 通常魔法 · 密码 33057951

①：以自己墓地1只3星以下的鱼族·海龙族·水族怪兽为对象才能发动。那只怪兽守备表示特殊召唤。

Target 1 Level 3 or lower Fish, Sea Serpent, or Aqua monster in your GY; Special Summon it in Defense Position. -/
def surface : Card :=
  { name := "浮上", kind := .spell .normal (.reborn true { races := [.fish, .seaSerpent, .aqua], maxLevel := 3 } true) }

/-- 缝合苏生（Suture Rebirth）· 通常魔法 · 密码 70083592

「缝合苏生」在1回合只能发动1张。
①：以自己墓地1只「毛绒动物」怪兽或者「魔玩具」怪兽为对象才能发动。那只怪兽特殊召唤。这个效果特殊召唤的怪兽的效果无效化。

Target 1 "Fluffal" or "Frightfur" monster in your Graveyard; Special Summon it, but its effects are negated. You can only activate 1 "Suture Rebirth" per turn. -/
def sutureRebirth : Card :=
  { name := "缝合苏生", kind := .spell .normal (.reborn true { series := some "Fluffal", orSeries := some "Frightfur" } (neg := true)), once := true }

/-- 回忆的秋千（Swing of Memories）· 通常魔法 · 密码 96765646

①：以自己墓地1只通常怪兽为对象才能发动。那只怪兽特殊召唤。这个效果特殊召唤的怪兽在这个回合的结束阶段破坏。

Target 1 Normal Monster in your GY; Special Summon it, but destroy it during the End Phase of this turn. -/
def swingOfMemories : Card :=
  { name := "回忆的秋千", kind := .spell .normal (.reborn true { normal := true }) }

/-- 暗之破神剑（Sword of Dark Destruction）· 装备魔法 · 密码 37120512

暗属性的怪兽才能装备。装备的怪兽攻击力上升400，守备力下降200。

Equip only to a DARK monster. It gains 400 ATK and loses 200 DEF. -/
def swordOfDarkDestruction : Card :=
  { name := "暗之破神剑", kind := .spell .equip (.attach { attrs := [.dark] }) (auras := [.stats {} 400 0 0 200]), series := ["Attribute Booster"] }

/-- 精神同调波（Synch Blast Wave）· 通常魔法 · 密码 35537860

自己场上有同调怪兽表侧表示存在的场合才能发动。对方场上存在的1只怪兽破坏。

If you control a Synchro Monster: Target 1 monster your opponent controls; destroy that target. -/
def synchBlastWave : Card :=
  { name := "精神同调波", kind := .spell .normal (.destroyMonster { side := some .opp, faceDown := true }), ifControl := [{ filter := { how := some .synchro } }] }

/-- 同调控制（Synchro Control）· 速攻魔法 · 密码 88289295

这张卡在自己场上以及自己墓地没有同调怪兽存在的场合才能发动。支付1000基本分，选择对方场上表侧表示存在的1只同调怪兽发动。直到自己的结束阶段时，得到选择的怪兽的控制权。

Activate only if you have no Synchro Monsters on your side of the field or in your Graveyard. Pay 1000 Life Points and select 1 face-up Synchro Monster your opponent controls. Take control of the selected monster until the End Phase of your turn. -/
def synchroControl : Card :=
  { name := "同调控制", kind := .spell .quick (.control { type := some .synchro }) (cost := .payLP 1000), series := ["Synchro"], ifControl := [{ filter := { how := some .synchro }, faceDown := true, no := true }], ifGrave := some { f := { how := some .synchro }, most := some 0 } }

/-- TGX300（TGX300）· 永续魔法 · 密码 58258899

自己场上表侧表示存在的名字带有「科技属」的怪兽每有1只，自己场上表侧表示存在的怪兽的攻击力上升300。

All face-up monsters you control gain 300 ATK for each "T.G." monster you control. -/
def tGX300 : Card :=
  { name := "TGX300", kind := .spell .continuous .nothing (auras := [.flux { f := { side := some .mine }, atkUp := 300, per := some { f := { series := some "T.G." }, myField := true } }]) }

/-- 星球改造（Terraforming）· 通常魔法 · 密码 73628505

①：从卡组把1张场地魔法卡加入手卡。

Add 1 Field Spell from your Deck to your hand. -/
def terraforming : Card :=
  { name := "星球改造", kind := .spell .normal (.search { sort := .spell (some .field) } false false) }

/-- 联合军（The A. Forces）· 永续魔法 · 密码 403847

自己场上的战士族怪兽的攻击力上升自己场上的战士族·魔法师族怪兽数量×200的数值。

All Warrior-Type monsters you control gain 200 ATK for each Warrior or Spellcaster-Type monster you control. -/
def theAForces : Card :=
  { name := "联合军", kind := .spell .continuous .nothing (auras := [.flux { f := { races := [.warrior], side := some .mine }, atkUp := 200, per := some { f := { races := [.warrior, .spellcaster] }, myField := true } }]) }

/-- 终结之始（The Beginning of the End）· 通常魔法 · 密码 73680966

①：自己墓地有暗属性怪兽7只以上存在的场合，把那之内的5只除外才能发动。自己从卡组抽3张。

If you have 7 or more DARK monsters in your GY: Banish 5 DARK monsters from your GY; draw 3 cards. -/
def theBeginningOfTheEnd : Card :=
  { name := "终结之始", kind := .spell .normal (.draw 3) (cost := .banishGY 5 { attrs := [.dark] } 7) }

/-- 百兽大行进（The Big March of Animals）· 速攻魔法 · 密码 1689516

自己场上表侧表示的兽族怪兽的攻击力，在结束阶段前提升自己场上兽族怪兽数目×200的数值。

All face-up Beast monsters you control gain 200 ATK for each Beast monster you control, until the end of this turn. -/
def theBigMarchOfAnimals : Card :=
  { name := "百兽大行进", kind := .spell .quick (.raise { f := { races := [.beast] }, n := 200, per := some { f := some { races := [.beast] }, mine := true, faceUp := true, need := false }, need := true }) }

/-- 战士生还（The Warrior Returning Alive）· 通常魔法 · 密码 95281259

①：以自己墓地1只战士族怪兽为对象才能发动。那只战士族怪兽加入手卡。

Target 1 Warrior monster in your GY; add that target to your hand. -/
def theWarriorReturningAlive : Card :=
  { name := "战士生还", kind := .spell .normal (.recover { races := [.warrior] }) }

/-- 千把刀（Thousand Knives）· 通常魔法 · 密码 63391643

①：自己场上有「黑魔术师」存在的场合，以对方场上1只怪兽为对象才能发动。那只对方怪兽破坏。

If you control "Dark Magician": Target 1 monster your opponent controls; destroy that target. -/
def thousandKnives : Card :=
  { name := "千把刀", kind := .spell .normal (.destroyMonster { side := some .opp, faceDown := true }), ifControl := [{ filter := { name := some "黑魔术师" } }] }

/-- 雷轰（Thunder Crash）· 通常魔法 · 密码 69196160

破坏自己场上存在的所有怪兽。对对方造成被破坏的怪兽数量×300点的伤害。

Destroy all monsters you control, and if you do, inflict 300 damage to your opponent for each monster destroyed. -/
def thunderCrash : Card :=
  { name := "雷轰", kind := .spell .normal (.destroyMonsters true false { faceDown := true } 300) }

/-- 漏雷（Thunder Short）· 通常魔法 · 密码 20264508

对方场上存在的怪兽每有1只，给与对方基本分400分伤害。

Inflict 400 damage to your opponent for each monster they control. -/
def thunderShort : Card :=
  { name := "漏雷", kind := .spell .normal (.tally 400 { opp := true }) }

/-- 卡通目录（Toon Table of Contents）· 通常魔法 · 密码 89997728

①：从卡组把1张「卡通」卡加入手卡。

Add 1 "Toon" card from your Deck to your hand. -/
def toonTableOfContents : Card :=
  { name := "卡通目录", kind := .spell .normal (.search { series := some "Toon", sort := .any } false false), series := ["Toon"] }

/-- 抵价购物（Trade-In）· 通常魔法 · 密码 38120068

①：从手卡丢弃1只8星怪兽才能发动。自己抽2张。

Discard 1 Level 8 monster; draw 2 cards. -/
def tradeIn : Card :=
  { name := "抵价购物", kind := .spell .normal (.draw 2) (cost := .discard 1 { minLevel := 8, maxLevel := 8 }) }

/-- 身份转换（Trading Places）· 速攻魔法 · 密码 63875853

①：自己基本分比对方多的场合，双方基本分交换。

If your LP is higher than your opponent's, switch your LP with your opponent. -/
def tradingPlaces : Card :=
  { name := "身份转换", kind := .spell .quick (.lp .swap) }

/-- 火炎地狱（Tremendous Fire）· 通常魔法 · 密码 46918794

对方受到1000分的伤害，自己受到500分的伤害。

Inflict 1000 points of damage to your opponent's Life Points and 500 points of damage to your Life Points. -/
def tremendousFire : Card :=
  { name := "火炎地狱", kind := .spell .normal (.damage 1000 500) }

/-- 牲祭人偶（Tribute Doll）· 通常魔法 · 密码 2903036

祭掉自己场上1只怪兽发动。从手卡特殊召唤1只可以通常召唤的7星怪兽。特殊召唤出的怪兽本回合不能攻击。

Tribute 1 monster; Special Summon 1 Level 7 monster from your hand that can be Normal Summoned/Set. It cannot attack this turn. -/
def tributeDoll : Card :=
  { name := "牲祭人偶", kind := .spell .normal (.summonCard { fromHand := true, limit := .noAttack } { minLevel := 7, maxLevel := 7, only := some .summonable } none) (cost := .tribute 1 { faceDown := true }) }

/-- 对死者的供奉（Tribute to The Doomed）· 通常魔法 · 密码 79759861

①：丢弃1张手卡，以场上1只怪兽为对象才能发动。那只怪兽破坏。

Discard 1 card, then target 1 monster on the field; destroy it. -/
def tributeToTheDoomed : Card :=
  { name := "对死者的供奉", kind := .spell .normal (.destroyMonster { faceDown := true }) (cost := .discard 1) }

/-- 龟的誓言（Turtle Oath）· 仪式魔法 · 密码 76806714

「蟹龟」的降临必需。若不从场地和手卡把等级直到8以上的卡作为祭品，则「蟹龟」不能降临。

This card is used to Ritual Summon "Crab Turtle". You must also offer monsters whose total Level Stars equal 8 or more as a Tribute from the field or your hand. -/
def turtleOath : Card :=
  { name := "龟的誓言", kind := .spell .ritual (.ritual { name := some "蟹龟" } false) }

/-- 闪光之双剑-雷震（Twin Swords of Flashing Light - Tryce）· 装备魔法 · 密码 21900719

从手卡送去墓地1张卡，这张卡才能进行装备。装备这张卡的怪兽攻击力下降500点。装备这张卡的怪兽在同1个战斗阶段中可以进行2次攻击。

Send 1 card from your hand to the Graveyard; equip this card to a monster. It loses 500 ATK, but it can make a second attack during each Battle Phase. -/
def twinSwordsOfFlashingLightTryce : Card :=
  { name := "闪光之双剑-雷震", kind := .spell .equip (.attach {}) (cost := .discard 1) (auras := [.stats {} 0 500 0 0, .twice]), sendCost := true }

/-- 双龙卷（Twin Twisters）· 速攻魔法 · 密码 43898403

①：丢弃1张手卡，以场上最多2张魔法·陷阱卡为对象才能发动。那些卡破坏。

Discard 1 card, then target up to 2 Spells/Traps on the field; destroy them. -/
def twinTwisters : Card :=
  { name := "双龙卷", kind := .spell .quick (.destroyCards [{ monsters := false }, { monsters := false }] true) (cost := .discard 1), series := ["Cyclone"] }

/-- 龙卷（Twister）· 速攻魔法 · 密码 45939841

支付500基本分才能发动。选择场上表侧表示存在的1张魔法·陷阱卡破坏。

Pay 500 LP, then target 1 face-up Spell/Trap on the field; destroy that target. -/
def twister : Card :=
  { name := "龙卷", kind := .spell .quick (.destroyCard { monsters := false, faceDown := false }) (cost := .payLP 500), series := ["Cyclone"] }

/-- 二人小组战斗（Two-Man Cell Battle）· 永续魔法 · 密码 25578802 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

双方在各自的回合的结束阶段只有1次，可以从手卡特殊召唤1只4星的通常怪兽上场。

During each player's End Phase, the turn player can Special Summon 1 Level 4 Normal Monster from their hand. -/
def twoManCellBattle : Card :=
  { name := "二人小组战斗", kind := .spell .continuous .nothing }

/-- 超进化药（Ultra Evolution Pill）· 通常魔法 · 密码 22431243

祭掉自己场上1只爬虫类族怪兽。从手卡特殊召唤1只恐龙族怪兽上场。

Tribute 1 Reptile monster; Special Summon 1 Dinosaur monster from your hand. -/
def ultraEvolutionPill : Card :=
  { name := "超进化药", kind := .spell .normal (.summonCard .hand { races := [.dinosaur] } none) (cost := .tribute 1 { races := [.reptile], faceDown := true }), series := ["Evolution Pill"] }

/-- 海（Umi）· 场地魔法 · 密码 22702055

全部鱼族·海龙族·雷族·水族的怪兽攻击力·守备力上升200。机械族·炎族的怪兽攻击力·守备力下降200。

All Fish, Sea Serpent, Thunder, and Aqua monsters on the field gain 200 ATK/DEF, also all Machine and Pyro monsters on the field lose 200 ATK/DEF. -/
def umi : Card :=
  { name := "海", kind := .spell .field .nothing (auras := [.stats { races := [.fish, .seaSerpent, .thunder, .aqua] } 200 0 200 0, .stats { races := [.machine, .pyro] } 0 200 0 200]), series := ["Umi", "Type Booster"] }

/-- 水世界（Umiiruka）· 场地魔法 · 密码 82999629

全部的水属性的怪兽攻击力上升500，守备力下降400。

Increase the ATK of all WATER monsters by 500 points and decrease their DEF by 400 points. -/
def umiiruka : Card :=
  { name := "水世界", kind := .spell .field .nothing (auras := [.stats { attrs := [.water] } 500 0 0 400]), series := ["Attribute Booster"] }

/-- 难以接受的结果（Unacceptable Result）· 速攻魔法 · 密码 4072687

①：自己场上有魔法师族怪兽存在的场合才能发动。从手卡把1只「占卜魔女」怪兽特殊召唤。

If you control a Spellcaster monster: Special Summon 1 "Fortune Fairy" monster from your hand. -/
def unacceptableResult : Card :=
  { name := "难以接受的结果", kind := .spell .quick (.summonCard .hand { series := some "Fortune Fairy" } none), ifControl := [{ filter := { races := [.spellcaster] } }] }

/-- 粗人预料（Unexpected Dai）· 通常魔法 · 密码 911883

①：自己场上没有怪兽存在的场合才能发动。从卡组把1只4星以下的通常怪兽特殊召唤。

If you control no monsters: Special Summon 1 Level 4 or lower Normal Monster from the Deck. -/
def unexpectedDai : Card :=
  { name := "粗人预料", kind := .spell .normal (.summonCard .deck { maxLevel := 4, normal := true } none), ifNoMonsters := true }

/-- 团结之力（United We Stand）· 装备魔法 · 密码 56747793

①：装备怪兽的攻击力·守备力上升自己场上的表侧表示怪兽数量×800。

The equipped monster gains 800 ATK/DEF for each face-up monster you control. -/
def unitedWeStand : Card :=
  { name := "团结之力", kind := .spell .equip (.attach {}) (auras := [.per { f := {}, n := 800, myField := true, dfn := true }]) }

/-- 成金哥布林（Upstart Goblin）· 通常魔法 · 密码 70368879

①：自己抽1张。那之后，对方回复1000基本分。

Draw 1 card, then your opponent gains 1000 LP. -/
def upstartGoblin : Card :=
  { name := "成金哥布林", kind := .spell .normal (.draws 1 0 1000), series := ["Goblin"] }

/-- 漆黑之帐（Veil of Darkness）· 永续魔法 · 密码 90434926 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己的抽卡阶段抽到的卡是暗属性怪兽的场合，可以把那张卡给对方观看，那张卡送去墓地。那之后，可以从自己卡组抽1张卡。

During your Draw Phase, if you draw a DARK monster(s): You can reveal any number of them; send them to the GY, then you can draw 1 more card. -/
def veilOfDarkness : Card :=
  { name := "漆黑之帐", kind := .spell .continuous .nothing }

/-- 怨灵的湿地带（Vengeful Bog Spirit）· 永续魔法 · 密码 95220856

全场怪兽召唤·反转召唤·特殊召唤的那个回合不能攻击。

Monsters cannot attack the turn they are Summoned. -/
def vengefulBogSpirit : Card :=
  { name := "怨灵的湿地带", kind := .spell .continuous .nothing (auras := [.noAttack { fresh := true }]) }

/-- 魔菌（Vile Germs）· 装备魔法 · 密码 39774685

植物族才能装备。1只装备怪兽的攻击力·守备力上升300。

A Plant-Type monster equipped with this card increases its ATK and DEF by 300 points. -/
def vileGerms : Card :=
  { name := "魔菌", kind := .spell .equip (.attach { races := [.plant] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 紫水晶（Violet Crystal）· 装备魔法 · 密码 15052462

不死族才能装备。1只装备怪兽的攻击力和守备力上升300。

(This card is not treated as a "Crystal" card.)
Equip only to a Zombie monster. It gains 300 ATK/DEF. -/
def violetCrystal : Card :=
  { name := "紫水晶", kind := .spell .equip (.attach { races := [.zombie] }) (auras := [.stats {} 300 0 300 0]), series := ["Type Booster"] }

/-- 大日素材（Vylon Material）· 装备魔法 · 密码 74657662

名字带有「大日」的怪兽才能装备。装备怪兽的攻击力上升600。场上表侧表示存在的这张卡被送去墓地的场合，可以从卡组把1张名字带有「大日」的魔法卡加入手卡。

Equip only to a "Vylon" monster. It gains 600 ATK. If this face-up card is sent from the field to the Graveyard: You can add 1 "Vylon" Spell Card from your Deck to your hand. -/
def vylonMaterial : Card :=
  { name := "大日素材", kind := .spell .equip (.attach { series := some "Vylon" }) (auras := [.stats {} 600 0 0 0]), series := ["Vylon"], leaveFx := some { effect := .search { series := some "Vylon", sort := .spell none } false, optional := true, faceUp := true } }

/-- 狮子的仪式（War-Lion Ritual）· 仪式魔法 · 密码 54539105

「超级战狮」的降临必需。必须从手卡·自己场上把等级合计直到7以上的怪兽解放。

This card is used to Ritual Summon "Super War-Lion". You must also Tribute monsters from your hand or field whose total Levels equal 7 or more. -/
def warLionRitual : Card :=
  { name := "狮子的仪式", kind := .spell .ritual (.ritual { name := some "超级战狮" } false) }

/-- 战士抹杀（Warrior Elimination）· 通常魔法 · 密码 90873992

场上表侧表示存在的战士族怪兽全部破坏。

Destroy all Warrior monsters on the field. -/
def warriorElimination : Card :=
  { name := "战士抹杀", kind := .spell .normal (.destroyMonsters true true { races := [.warrior] }), series := ["Type Destroyer"] }

/-- 荒野（Wasteland）· 场地魔法 · 密码 23424603

全部恐龙族·不死族·岩石族的怪兽攻击力·守备力上升200。

All Dinosaur, Zombie, and Rock monsters on the field gain 200 ATK/DEF. -/
def wasteland : Card :=
  { name := "荒野", kind := .spell .field .nothing (auras := [.stats { races := [.dinosaur, .zombie, .rock] } 200 0 200 0]), series := ["Type Booster"] }

/-- 武器交换（Weapon Change）· 永续魔法 · 密码 10035717 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

此效果只能在自己每回合的准备阶段支付700基本分发动1次。使自己场上1只战士族·机械族怪兽的攻击力与守备力互换直到对方的下一个结束阶段终了时为止。当这张卡被破坏时，此效果无效化。

Once during each of your Standby Phases: You can pay 700 LP, then target 1 Warrior or Machine monster you control; switch the current ATK and DEF of that target until the end of your opponent's next turn. -/
def weaponChange : Card :=
  { name := "武器交换", kind := .spell .continuous .nothing, series := ["Change"] }

/-- 湿地草原（Wetlands）· 场地魔法 · 密码 2084239

全部的水族·水属性·2星以下怪兽的攻击力上升1200。

All Aqua-Type/WATER/Level 2 or lower monsters gain 1200 ATK. -/
def wetlands : Card :=
  { name := "湿地草原", kind := .spell .field .nothing (auras := [.stats { races := [.aqua], attrs := [.water], minLevel := 1, maxLevel := 2 } 1200 0 0 0]) }

/-- 马骨的对价（White Elephant's Gift）· 通常魔法 · 密码 18756904

①：把效果怪兽以外的自己场上1只表侧表示怪兽送去墓地才能发动。自己从卡组抽2张。

Send 1 face-up non-Effect Monster you control to the GY; draw 2 cards. -/
def whiteElephantsGift : Card :=
  { name := "马骨的对价", kind := .spell .normal (.draw 2) (cost := .tribute 1 { noFx := true } false true) }

/-- 奇异三叶草（Wonder Clover）· 通常魔法 · 密码 38568567

选择自己场上表侧表示存在的1只怪兽，从手卡把1只4星的植物族怪兽送去墓地发动。选择怪兽在同1次的战斗阶段中可以作2次攻击。这张卡发动的回合，自己场上存在的其他怪兽不能攻击宣言。

Select 1 face-up monster you control and send 1 Level 4 Plant-Type monster from your hand to the Graveyard. During this turn, the selected monster can attack twice, but other monsters you control cannot declare an attack. -/
def wonderClover : Card :=
  { name := "奇异三叶草", kind := .spell .normal (.pump { f := { side := some .mine }, n := 0, twice := true, solo := true }) (cost := .discard 1 { races := [.plant], minLevel := 4, maxLevel := 4 }), sendCost := true }

/-- 超量爆发（Xyz Burst）· 通常魔法 · 密码 30600344

自己场上有6阶以上的超量怪兽存在的场合才能发动。对方场上盖放的卡全部破坏。

If you control a Rank 6 or higher Xyz Monster: Destroy all Set cards your opponent controls. -/
def xyzBurst : Card :=
  { name := "超量爆发", kind := .spell .normal (.sweep { mine := false, monsters := true, faceUp := false }), series := ["Xyz"], ifControl := [{ filter := { minRank := 6 } }] }

/-- 暗（Yami）· 场地魔法 · 密码 59197169

场上表侧表示存在的恶魔族·魔法师族怪兽的攻击力·守备力上升200。场上表侧表示存在的天使族怪兽的攻击力·守备力下降200。

All Fiend and Spellcaster monsters on the field gain 200 ATK/DEF, also all Fairy monsters on the field lose 200 ATK/DEF. -/
def yami : Card :=
  { name := "暗", kind := .spell .field .nothing (auras := [.stats { races := [.fiend, .spellcaster] } 200 0 200 0, .stats { races := [.fairy] } 0 200 0 200]), series := ["Type Booster"] }

/-- 混沌护盾（Yellow Luster Shield）· 永续魔法 · 密码 4542651

自己场上存在的所有怪兽守备力上升300点。

Increase the DEF of all monsters on your side of the field by 300 points. -/
def yellowLusterShield : Card :=
  { name := "混沌护盾", kind := .spell .continuous .nothing (auras := [.stats { side := some .mine } 0 0 300 0]), series := ["Chaos"] }

/-- 杰拉的仪式（Zera Ritual）· 仪式魔法 · 密码 81756897

召唤「杰拉」降临必要。场上和手卡加起来总共8颗星以上的怪兽作祭品。

This card is used to Ritual Summon "Zera the Mant". You must also Tribute monsters from your hand or field whose total Levels equal 8 or more. -/
def zeraRitual : Card :=
  { name := "杰拉的仪式", kind := .spell .ritual (.ritual { name := some "杰拉" } false), series := ["Zera"] }

/-! ## 陷阱 -/

/-- 深渊激流（Abyss-strom）· 通常陷阱 · 密码 97697447

把自己场上表侧表示存在的「海」送去墓地才能发动。场上的魔法·陷阱卡全部送去墓地。

Send 1 face-up "Umi" you control to the Graveyard; send all Spell and Trap cards on the field to the Graveyard. -/
def abyssStrom : Card :=
  { name := "深渊激流", kind := .trap .normal .free (.sweep { send := true }) (cost := .sendST 1 { name := some "海", sort := .spell none } true), series := ["Abyss-"] }

/-- 魔救共振击（Adamancipator Resonance）· 反击陷阱 · 密码 45730592

①：自己场上有「魔救」同调怪兽存在，怪兽的效果发动时才能发动。那个发动无效并破坏。

When a monster effect is activated, while you control an "Adamancipator" Synchro Monster: Negate the activation, and if you do, destroy it. -/
def adamancipatorResonance : Card :=
  { name := "魔救共振击", kind := .trap .counter (.monsterEffect false) (.negateActivation false), series := ["Adamancipator"], ifControl := [{ filter := { series := some "Adamancipator", how := some .synchro } }] }

/-- 海龙神的加护（Aegis of the Ocean Dragon Lord）· 通常陷阱 · 密码 7935043

直到这个回合的结束阶段时，自己场上表侧表示存在的3星以下的水属性怪兽不会被战斗以及卡的效果破坏。

Until the End Phase, face-up Level 3 or lower WATER monsters you control cannot be destroyed by battle or by card effects. -/
def aegisOfTheOceanDragonLord : Card :=
  { name := "海龙神的加护", kind := .trap .normal .free (.ward (.field { attrs := [.water], minLevel := 1, maxLevel := 3 }) [{ battle := true, destroy := true }]) }

/-- 融合体驱除装置（Anti-Fusion Device）· 通常陷阱 · 密码 72150572

场上表侧表示存在的1只融合怪兽破坏。

Destroy 1 face-up Fusion Monster on the field. -/
def antiFusionDevice : Card :=
  { name := "融合体驱除装置", kind := .trap .normal .free (.destroyMonster { type := some .fusion }), series := ["Polymerization"] }

/-- 水之合唱（Aqua Chorus）· 永续陷阱 · 密码 95132338

①：场上有同名怪兽存在的场上的怪兽的攻击力·守备力上升500。

If there are monsters with the same name on the field, those monsters gain 500 ATK/DEF. -/
def aquaChorus : Card :=
  { name := "水之合唱", kind := .trap .continuous .free .nothing (auras := [.flux { atkUp := 500, defUp := 500, whens := [.count { f := {}, myField := true, oppField := true, other := true, sameName := true } 1], fixed := true }]) }

/-- 水物语-浦岛（Aqua Story - Urashima）· 通常陷阱 · 密码 28325165

①：自己墓地有「水伶女」怪兽存在的场合，以场上1只怪兽为对象才能发动。直到回合结束时，那只怪兽的效果无效化，攻击力·守备力变成100，不受对方的效果影响。

If you have an "Aquaactress" monster in your GY: Target 1 monster on the field; until the end of this turn, its effects are negated, its ATK/DEF become 100, also it is unaffected by your opponent's card effects. -/
def aquaStoryUrashima : Card :=
  { name := "水物语-浦岛", kind := .trap .normal .free (.setStat { who := (.one {}), val := (.const 100), dfn := true, negate := true, immune := some { foe := true } }), ifGrave := some { f := { series := some "Aquaactress" }, least := 1 } }

/-- 仪水镜的幻影术（Aquamirror Illusion）· 通常陷阱 · 密码 64437633

从手卡把1只名字带有「遗式」的仪式怪兽特殊召唤。这个效果特殊召唤的仪式怪兽不能攻击，结束阶段时回到持有者手卡。

Special Summon 1 "Gishki" Ritual Monster from your hand. It cannot attack, and is returned to the hand during the End Phase. -/
def aquamirrorIllusion : Card :=
  { name := "仪水镜的幻影术", kind := .trap .normal .free (.summonCard { fromHand := true, limit := .noAttack, ritual := true } { series := some "Gishki", how := some .ritual } none), series := ["Aquamirror"] }

/-- 铠甲破坏（Armor Break）· 反击陷阱 · 密码 79649195

使装备魔法卡的发动无效，并且将其破坏。

Negate the activation of an Equip Spell Card and destroy it. -/
def armorBreak : Card :=
  { name := "铠甲破坏", kind := .trap .counter (.chaining { card := some { sort := .spell (some .equip) } }) (.negateActivation false) }

/-- 武器库盗贼（Arsenal Robber）· 通常陷阱 · 密码 55348096

对方从卡组里选择1张装备魔法卡送去墓地。

Your opponent selects 1 Equip Spell Card from his/her Deck and sends it to the Graveyard. -/
def arsenalRobber : Card :=
  { name := "武器库盗贼", kind := .trap .normal .free (.foeDump { sort := .spell (some .equip) } true) }

/-- 爆裂反击（Assault Counter）· 反击陷阱 · 密码 76407432

①：自己场上有「/爆裂体」怪兽存在，怪兽的效果·魔法·陷阱卡发动时才能发动。那个发动无效并破坏。

When a Spell/Trap Card, or monster effect, is activated while you control an "/Assault Mode" monster: Negate the activation, and if you do, destroy that card. -/
def assaultCounter : Card :=
  { name := "爆裂反击", kind := .trap .counter (.chaining { card := some { sort := .any }, monster := true }) (.negateActivation false), series := ["Counter"], ifControl := [{ filter := { series := some "/Assault Mode" } }] }

/-- 爆裂斩（Assault Slash）· 通常陷阱 · 密码 40012727

自己场上有名字带有「/爆裂体」的怪兽表侧表示存在的场合才能发动。场上表侧表示存在的怪兽全部破坏。

Activate only while you control an "/Assault Mode" monster. Destroy all face-up monsters on the field. -/
def assaultSlash : Card :=
  { name := "爆裂斩", kind := .trap .normal .free (.destroyMonsters true true {}), ifControl := [{ filter := { series := some "/Assault Mode" } }] }

/-- 战线复归（Back to the Front）· 通常陷阱 · 密码 59919307

①：以自己墓地1只怪兽为对象才能发动。那只怪兽守备表示特殊召唤。

Target 1 monster in your GY; Special Summon it in Defense Position. -/
def backToTheFront : Card :=
  { name := "战线复归", kind := .trap .normal .free (.reborn true {} true) }

/-- 弩弓部队（Ballista Squad）· 通常陷阱 · 密码 80584548

①：把自己场上1只怪兽解放，以对方场上1张卡为对象才能发动。那张卡破坏。

Tribute 1 monster, then target 1 card your opponent controls; destroy it. -/
def ballistaSquad : Card :=
  { name := "弩弓部队", kind := .trap .normal .free (.destroyCard { side := some .opp }) (cost := .tribute 1 { faceDown := true }) }

/-- 竹头木屑（Bamboo Scrap）· 通常陷阱 · 密码 28062325

把自己场上存在的1只植物族怪兽解放发动。在对方场上把2只「植物衍生物」（植物族·地·1星·攻800/守500）守备表示特殊召唤。

Tribute 1 Plant-Type monster. Special Summon 2 "Plant Tokens" (Plant-Type/EARTH/Level 1/ATK 800/DEF 500) to your opponent's side of the field in Defense Position. -/
def bambooScrap : Card :=
  { name := "竹头木屑", kind := .trap .normal .free (.tokens { name := "植物衍生物", level := 1, atk := 800, dfn := 500, race := .plant, attr := .earth } 2 true) (cost := .tribute 1 { races := [.plant], faceDown := true }) }

/-- 正统的血统（Birthright）· 永续陷阱 · 密码 35539880

①：以自己墓地1只通常怪兽为对象才能把这张卡发动。那只怪兽攻击表示特殊召唤。这张卡从场上离开时那只怪兽破坏。那只怪兽从场上离开时这张卡破坏。

Activate this card by targeting 1 Normal Monster in your GY; Special Summon that target in Attack Position. When this card leaves the field, destroy that monster. When that monster leaves the field, destroy this card. -/
def birthright : Card :=
  { name := "正统的血统", kind := .trap .continuous .free (.reborn true { normal := true }), bond := { always := true, strict := true } }

/-- 升天之黑角笛（Black Horn of Heaven）· 反击陷阱 · 密码 50323155

①：对方只把怪兽1只特殊召唤之际才能发动。那次特殊召唤无效，那只怪兽破坏。

When your opponent would Special Summon exactly 1 monster: Negate the Special Summon, and if you do, destroy it. -/
def blackHornOfHeaven : Card :=
  { name := "升天之黑角笛", kind := .trap .counter (.summoning { normal := false, flip := false, opp := true, single := true }) (.negateSummon {} .destroy) }

/-- 黑魔导幻像（Black Illusion）· 通常陷阱 · 密码 32754886

①：自己场上的攻击力2000以上的魔法师族·暗属性怪兽直到回合结束时不会被战斗破坏，效果无效化，不受对方的效果影响。

Until the end of this turn, all DARK Spellcaster-Type monsters with 2000 or more ATK you currently control cannot be destroyed by battle, their effects are negated, also they are unaffected by your opponent's card effects. -/
def blackIllusion : Card :=
  { name := "黑魔导幻像", kind := .trap .normal .free (.raise { f := { attrs := [.dark], races := [.spellcaster] }, n := 0, need := true, minAtk := 2000, negate := true, ward := some { battle := true }, immune := some { foe := true } }) }

/-- 黑翼雷电（Black Thunder）· 通常陷阱 · 密码 52833089

自己场上存在的名字带有「黑羽」的怪兽被战斗破坏送去墓地时才能发动。对方场上存在的卡每有1张，给与对方基本分400分伤害。

Activate only when a "Blackwing" monster you control is destroyed by battle and sent to the Graveyard. Inflict 400 damage to your opponent for each card your opponent controls. -/
def blackThunder : Card :=
  { name := "黑翼雷电", kind := .trap .normal (.battleDestroyed { series := some "Blackwing" } true) (.tally 400 { opp := true, oppSpellTraps := true }) }

/-- 业炎防护罩 -火焰之力-（Blazing Mirror Force）· 通常陷阱 · 密码 75249652

①：对方怪兽的攻击宣言时才能发动。对方场上的攻击表示怪兽全部破坏，自己受到这个效果破坏的怪兽的原本攻击力合计数值一半的伤害。那之后，给与对方为和自己受到的伤害相同数值的伤害。

When an opponent's monster declares an attack: Destroy as many Attack Position monsters your opponent controls as possible, and if you do, take damage equal to half the combined original ATK of those destroyed monsters, then inflict damage to your opponent equal to the damage you took. -/
def blazingMirrorForce : Card :=
  { name := "业炎防护罩 -火焰之力-", kind := .trap .normal (.attack false) (.massRemoval true false 1 true), series := ["Mirror Trap"] }

/-- 奈落的落穴（Bottomless Trap Hole）· 通常陷阱 · 密码 29401950

①：对方把攻击力1500以上的怪兽召唤·反转召唤·特殊召唤时才能发动。那些攻击力1500以上的怪兽破坏并除外。

When your opponent Summons a monster(s) with 1500 or more ATK: Destroy that monster(s) with 1500 or more ATK, and if you do, banish it. -/
def bottomlessTrapHole : Card :=
  { name := "奈落的落穴", kind := .trap .normal (.summon 1500 true) (.destroySummoned 1500 true false), series := ["Trap Hole"] }

/-- 小道里的牲祭（Byroad Sacrifice）· 通常陷阱 · 密码 36935434

自己场上的怪兽被战斗破坏的场合才能发动。从手卡特殊召唤1只「电子食人魔」。

Activate only if a monster on your side of the field is destroyed by battle. Special Summon 1 "Cyber Ogre" from your hand. -/
def byroadSacrifice : Card :=
  { name := "小道里的牲祭", kind := .trap .normal (.battleDestroyed {} false) (.summonCard .hand { name := some "电子食人魔" } none), series := ["Relinquished"] }

/-- 活死人的呼声（Call of the Haunted）· 永续陷阱 · 密码 97077563

①：以自己墓地1只怪兽为对象才能把这张卡发动。那只怪兽攻击表示特殊召唤。这张卡从场上离开时那只怪兽破坏。那只怪兽破坏时这张卡破坏。

Activate this card by targeting 1 monster in your GY; Special Summon that target in Attack Position. When this card leaves the field, destroy that monster. When that monster is destroyed, destroy this card. -/
def callOfTheHaunted : Card :=
  { name := "活死人的呼声", kind := .trap .continuous .free (.reborn true), series := ["Call of the Haunted"] }

/-- 公墓炸弹（Cemetary Bomb）· 通常陷阱 · 密码 51394546

对方受到对方墓地卡数×100的伤害。

Inflict 100 damage to your opponent for each card in their Graveyard. -/
def cemetaryBomb : Card :=
  { name := "公墓炸弹", kind := .trap .normal .free (.tally 100 { oppGrave := true }) }

/-- 混沌落穴（Chaos Trap Hole）· 反击陷阱 · 密码 11593137

支付2000基本分发动。光属性以及暗属性怪兽的召唤·反转召唤·特殊召唤无效并从游戏中除外。

When a LIGHT or DARK monster(s) would be Summoned: Pay 2000 LP; negate the Summon of the LIGHT and DARK monster(s), and if you do, banish it. -/
def chaosTrapHole : Card :=
  { name := "混沌落穴", kind := .trap .counter (.summoning {}) (.negateSummon { attrs := [.light, .dark] } .banish) (cost := .payLP 2000), series := ["Hole", "Chaos"] }

/-- 威风堂堂（Chivalry）· 反击陷阱 · 密码 56532632

战斗阶段中才能发动。对方发动的效果怪兽的效果无效并破坏。

Activate only during the Battle Phase, when the effect of an opponent's Effect Monster is activated. Negate the activation and destroy that card. -/
def chivalry : Card :=
  { name := "威风堂堂", kind := .trap .counter (.chaining { opp := true, monster := true, battle := true }) (.negateActivation false) }

/-- 强制脱出装置（Compulsory Evacuation Device）· 通常陷阱 · 密码 94192409

①：以场上1只怪兽为对象才能发动。那只怪兽回到手卡。

Target 1 monster on the field; return that target to the hand. -/
def compulsoryEvacuationDevice : Card :=
  { name := "强制脱出装置", kind := .trap .normal .free (.bounce { spellTraps := false }) }

/-- 反击反击（Counter Counter）· 反击陷阱 · 密码 42309337

反击陷阱卡的发动无效并破坏。

Negate the activation of a Counter Trap Card, and destroy it. -/
def counterCounter : Card :=
  { name := "反击反击", kind := .trap .counter (.chaining { card := some { sort := .trap (some .counter) } }) (.negateActivation false), series := ["Counter"] }

/-- 老化的诅咒（Curse of Aging）· 通常陷阱 · 密码 41398771

从手卡丢弃1枚卡，在回合终了前，对方场上所有怪兽攻击力·守备力下降500点。

Discard 1 card; all monsters your opponent currently controls lose 500 ATK/DEF until the end of this turn. -/
def curseOfAging : Card :=
  { name := "老化的诅咒", kind := .trap .normal .free (.raise { mine := false, opp := true, up := false, n := 500, dfn := true, need := true }) (cost := .discard 1) }

/-- 电子革命（Cybernetic Revolution）· 通常陷阱 · 密码 18597560

这个卡名的卡在1回合只能发动1张。
①：把自己场上1只「电子龙」解放才能发动。以「电子龙」怪兽为融合素材的1只融合怪兽从额外卡组特殊召唤。这个效果特殊召唤的怪兽不能直接攻击，下个回合的结束阶段破坏。

Tribute 1 "Cyber Dragon"; Special Summon 1 Fusion Monster from your Extra Deck that lists a "Cyber Dragon" monster as material, but it cannot attack directly, and is destroyed during the End Phase of the next turn. You can only activate 1 "Cybernetic Revolution" per turn. -/
def cyberneticRevolution : Card :=
  { name := "电子革命", kind := .trap .normal .free (.fromExtra { only := some (.lists "电子龙" "Cyber Dragon") } false .noDirect) (cost := .tribute 1 { names := ["电子龙"], faceDown := true }), series := ["Cybernetic"], once := true }

/-- D.D.炸药（D.D. Dynamite）· 通常陷阱 · 密码 8628798

给与对方基本分对方除外的卡数×300的伤害。

Inflict 300 damage to your opponent for each of their removed from play cards. -/
def dDDynamite : Card :=
  { name := "D.D.炸药", kind := .trap .normal .free (.tally 300 { oppBanished := true }), series := ["D.D."] }

/-- D2护盾（D2 Shield）· 通常陷阱 · 密码 71249758

选择自己场上表侧守备表示存在的1只怪兽发动。选择的怪兽的守备力变成原本守备力2倍的数值。

Select 1 face-up Defense Position monster you control. Its DEF becomes double its original DEF. -/
def d2Shield : Card :=
  { name := "D2护盾", kind := .trap .normal .free (.setStat { who := (.one { side := some .mine, defense := some true }), val := (.orig 2), atk := false, dfn := true }) }

/-- 魔宫的贿赂（Dark Bribe）· 反击陷阱 · 密码 77538567

①：对方把魔法·陷阱卡发动时才能发动。那个发动无效并破坏。对方抽1张。

When your opponent activates a Spell/Trap Card: Your opponent draws 1 card, also negate the Spell/Trap activation, and if you do, destroy it. -/
def darkBribe : Card :=
  { name := "魔宫的贿赂", kind := .trap .counter .oppSpellTrap (.negateActivation true) }

/-- 邪恶防护罩 -暗黑之力-（Dark Mirror Force）· 通常陷阱 · 密码 20522190

对方怪兽的攻击宣言时才能发动。对方场上守备表示存在的怪兽全部从游戏中除外。

When an opponent's monster declares an attack: Banish all Defense Position monsters your opponent controls. -/
def darkMirrorForce : Card :=
  { name := "邪恶防护罩 -暗黑之力-", kind := .trap .normal (.attack false) (.massRemoval false true), series := ["Mirror Trap"] }

/-- 护卫防壁（Defense Draw）· 通常陷阱 · 密码 24268052

对方回合的战斗伤害计算时才能发动。那次战斗发生的对自己的战斗伤害变成0，从自己卡组抽1张卡。

During your opponent's turn, at damage calculation: Make the battle damage you take from this battle 0, and if you do, draw 1 card. -/
def defenseDraw : Card :=
  { name := "护卫防壁", kind := .trap .normal .damageCalc (.shieldDraw 1) }

/-- 沙漠之光（Desert Sunlight）· 通常陷阱 · 密码 93747864

自己场上的所有怪兽全部变成表侧守备表示。

All monsters on your side of the field are changed to face-up Defense Position. -/
def desertSunlight : Card :=
  { name := "沙漠之光", kind := .trap .normal .free (.positions true false { atk := true, down := some false }) }

/-- 命运标记（Destiny Signal）· 通常陷阱 · 密码 35464895

自己场上的怪兽被战斗破坏送去墓地时才能发动。从自己的手卡·卡组特殊召唤1只名字带有「命运英雄」的4星以下的怪兽。

When a monster you control is destroyed by battle and sent to the GY: Special Summon 1 Level 4 or lower "Destiny HERO" monster from your hand or Deck. -/
def destinySignal : Card :=
  { name := "命运标记", kind := .trap .normal (.battleDestroyed {} true) (.summonCard .handOrDeck { series := some "Destiny HERO", maxLevel := 4 } none) }

/-- 冰晶（Diamond Dust）· 通常陷阱 · 密码 98643358

场上的水属性怪兽全部破坏。那之后，给与对方基本分这个效果破坏送去墓地的水属性怪兽数量×500的数值的伤害。

Destroy as many WATER monsters on the field as possible, then inflict 500 damage to your opponent for each WATER monster destroyed and sent to the Graveyard by this effect. -/
def diamondDust : Card :=
  { name := "冰晶", kind := .trap .normal .free (.destroyMonsters true true { attrs := [.water] } 500 true) }

/-- 次元幽闭（Dimensional Prison）· 通常陷阱 · 密码 70342110

对方怪兽的攻击宣言时，选择1只攻击怪兽才能发动。选择的攻击怪兽从游戏中除外。

When an opponent's monster declares an attack: Target that attacking monster; banish that target. -/
def dimensionalPrison : Card :=
  { name := "次元幽闭", kind := .trap .normal (.attack false) (.removeAttacker true 0) }

/-- 雾动机龙突进（Dinomist Rush）· 通常陷阱 · 密码 41554273

「雾动机龙突进」在1回合只能发动1张。
①：从卡组把1只「雾动机龙」怪兽特殊召唤。这个效果特殊召唤的怪兽不受其他卡的效果影响，结束阶段破坏。

Special Summon 1 "Dinomist" monster from your Deck, and if you do, it is unaffected by other cards' effects, also destroy it during the End Phase. You can only activate 1 "Dinomist Rush" per turn. -/
def dinomistRush : Card :=
  { name := "雾动机龙突进", kind := .trap .normal .free (.summonCard { fromDeck := true, immune := some {} } { series := some "Dinomist" } none), series := ["Dinomist"], once := true }

/-- 失落（Disappear）· 通常陷阱 · 密码 24623598

选择对方墓地的1张卡从游戏中除外。

Remove from play 1 card from your opponent's Graveyard. -/
def disappear : Card :=
  { name := "失落", kind := .trap .normal .free (.banishGrave { sort := .any }) }

/-- 武装解除（Disarmament）· 通常陷阱 · 密码 20727787

将场上的装备卡全部破坏。

Destroy all Equip Cards on the field. -/
def disarmament : Card :=
  { name := "武装解除", kind := .trap .normal .free (.sweep { f := { sort := .spell (some .equip) } }) }

/-- 神罚（Divine Punishment）· 反击陷阱 · 密码 81066751

①：场上有「天空的圣域」存在，怪兽的效果·魔法·陷阱卡发动时才能发动。那个发动无效并破坏。

When a Spell/Trap Card, or monster effect, is activated, while "The Sanctuary in the Sky" is on the field: Negate the activation, and if you do, destroy it. -/
def divinePunishment : Card :=
  { name := "神罚", kind := .trap .counter (.chaining { card := some { sort := .any }, monster := true }) (.negateActivation false), ifControl := [{ filter := { name := some "天空的圣域", sort := .spell none }, both := true }] }

/-- 天罚（Divine Wrath）· 反击陷阱 · 密码 49010598

丢弃1张手卡发动。效果怪兽的效果的发动无效并破坏。

When a monster effect is activated: Discard 1 card; negate the activation, and if you do, destroy that monster. -/
def divineWrath : Card :=
  { name := "天罚", kind := .trap .counter (.monsterEffect false) (.negateActivation false) (cost := .discard 1) }

/-- 牙龙转生（Dragoncarnation）· 通常陷阱 · 密码 5325424

选择从游戏中除外的1只自己的龙族怪兽加入手卡。

Target 1 of your banished Dragon-Type monsters; add that target to your hand. -/
def dragoncarnation : Card :=
  { name := "牙龙转生", kind := .trap .normal .free (.recover { races := [.dragon] } .banished) }

/-- 吸收盾（Draining Shield）· 通常陷阱 · 密码 43250041

①：对方怪兽的攻击宣言时，以1只攻击怪兽为对象才能发动。那只攻击怪兽的攻击无效，自己回复那只怪兽的攻击力数值的基本分。

If an opponent's monster declares an attack: Target the attacking monster; negate that attack, and if you do, gain LP equal to that target's ATK. -/
def drainingShield : Card :=
  { name := "吸收盾", kind := .trap .normal (.attack false) (.negateAttack false .heal) }

/-- 地缚波（Earthbound Wave）· 反击陷阱 · 密码 29934351

自己场上有名字带有「地缚神」的怪兽表侧表示存在的场合才能发动。对方的魔法·陷阱卡的发动无效并破坏。

When your opponent activates a Spell/Trap Card while you control an "Earthbound Immortal" monster: Negate the activation, and if you do, destroy it. -/
def earthboundWave : Card :=
  { name := "地缚波", kind := .trap .counter .oppSpellTrap (.negateActivation false), ifControl := [{ filter := { series := some "Earthbound Immortal" } }] }

/-- 元素充能（Elemental Recharge）· 通常陷阱 · 密码 36586443

自己场上表侧表示存在的名字带有「元素英雄」的怪兽每有1只，自己回复1000基本分。

Gain 1000 Life Points for each face-up "Elemental HERO" monster you control. -/
def elementalRecharge : Card :=
  { name := "元素充能", kind := .trap .normal .free (.tally 1000 { f := some { series := some "Elemental HERO" }, mine := true, faceUp := true } true) }

/-- 紧急物体显形（Emergency Apport）· 通常陷阱 · 密码 43633088

①：以自己的墓地·除外状态的1只5星以下的念动力族怪兽为对象才能发动。那只怪兽特殊召唤。

Target 1 of your Level 5 or lower Psychic monsters that is banished or in your GY; Special Summon it. -/
def emergencyApport : Card :=
  { name := "紧急物体显形", kind := .trap .normal .free (.reborn true { races := [.psychic], maxLevel := 5 } (pile := .both)) }

/-- 暗次元之解放（Escape from the Dark Dimension）· 永续陷阱 · 密码 31550470

①：以除外的1只自己的暗属性怪兽为对象才能把这张卡发动。那只怪兽特殊召唤。这张卡从场上离开时那只怪兽破坏并除外。那只怪兽破坏时这张卡破坏。

Target 1 of your banished DARK monsters; Special Summon that target. When this card leaves the field, destroy that target, and if you do, banish it. When that target is destroyed, destroy this card. -/
def escapeFromTheDarkDimension : Card :=
  { name := "暗次元之解放", kind := .trap .continuous .free (.reborn true { attrs := [.dark] } (pile := .banished)), bond := { always := true, banish := true } }

/-- 突然进化（Evo-Instant）· 通常陷阱 · 密码 24362891

把自己场上1只爬虫类族怪兽解放才能发动。从卡组把1只名字带有「进化龙」的怪兽特殊召唤。

Tribute 1 Reptile-Type monster; Special Summon 1 "Evolsaur" monster from your Deck. -/
def evoInstant : Card :=
  { name := "突然进化", kind := .trap .normal .free (.summonCard .deck { series := some "Evolsaur" } none) (cost := .tribute 1 { races := [.reptile], faceDown := true }), series := ["Evo-", "Evol"] }

/-- 粗人对刺（Expendable Dai）· 通常陷阱 · 密码 84125619

①：把自己场上1只战士族怪兽解放，以场上1张卡为对象才能发动。那张卡破坏，自己从卡组抽1张。

Tribute 1 Warrior monster, then target 1 card on the field; destroy it, and if you do, draw 1 card. -/
def expendableDai : Card :=
  { name := "粗人对刺", kind := .trap .normal .free (.destroyCard {} false 1) (cost := .tribute 1 { races := [.warrior], faceDown := true }) }

/-- 羽翼之风（Feather Wind）· 反击陷阱 · 密码 71060915

自己场上有「元素英雄 羽翼侠」表侧表示存在的场合才能发动。魔法·陷阱卡的发动无效，并把那张卡破坏。

When a Spell/Trap Card is activated while you control a face-up "Elemental HERO Avian": Negate the activation and destroy it. -/
def featherWind : Card :=
  { name := "羽翼之风", kind := .trap .counter (.chaining { card := some { sort := .any } }) (.negateActivation false), ifControl := [{ filter := { name := some "元素英雄 羽翼侠" } }] }

/-- 彼岸的沉溺（Fire Lake of the Burning Abyss）· 通常陷阱 · 密码 36006208

①：把自己场上2只表侧表示的「彼岸」怪兽送去墓地，以场上最多3张卡为对象才能发动。那些卡破坏。

Send 2 face-up "Burning Abyss" monsters you control to the Graveyard, then target up to 3 cards on the field; destroy those targets. -/
def fireLakeOfTheBurningAbyss : Card :=
  { name := "彼岸的沉溺", kind := .trap .normal .free (.destroyCards [{}, {}, {}] true) (cost := .tribute 2 { series := some "Burning Abyss" } false true), series := ["Burning Abyss"] }

/-- 鱼弹突击（Fish Depth Charge）· 通常陷阱 · 密码 58873391

把自己场上存在的1只鱼族怪兽解放发动。场上1张卡破坏，从自己卡组抽1张卡。

Tribute 1 Fish monster, then target 1 card on the field; destroy that target, and if you do, draw 1 card. -/
def fishDepthCharge : Card :=
  { name := "鱼弹突击", kind := .trap .normal .free (.destroyCard {} false 1) (cost := .tribute 1 { races := [.fish], faceDown := true }) }

/-- 反冲（Forced Back）· 反击陷阱 · 密码 43340443

怪兽的召唤·反转召唤无效，那只怪兽回到持有者手卡。

Negate the Normal Summon or Flip Summon of a monster and return it to its owner's hand. -/
def forcedBack : Card :=
  { name := "反冲", kind := .trap .counter (.summoning { special := false }) (.negateSummon {} .hand) }

/-- 我我我防御（Gagagaguard）· 通常陷阱 · 密码 76972801

自己场上有名字带有「我我我」的怪兽2只以上存在的场合才能发动。这个回合，自己场上的怪兽不会被战斗以及卡的效果破坏。

If you control 2 or more face-up "Gagaga" monsters: This turn, monsters you control cannot be destroyed by battle or by card effects. -/
def gagagaguard : Card :=
  { name := "我我我防御", kind := .trap .normal .free (.ward (.field { faceDown := true }) [{ battle := true, destroy := true }]), series := ["Gagaga"], ifControl := [{ filter := { series := some "Gagaga" }, count := 2 }] }

/-- 宝石闪耀能量（Gem Flash Energy）· 永续陷阱 · 密码 57753602 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

每次自己的准备阶段给与对方基本分场上表侧表示存在的永续魔法卡数量×300的数值的伤害。

During each of your Standby Phases, inflict damage to your opponent equal to the number of face-up Continuous Spell Cards on the field x 300. -/
def gemFlashEnergy : Card :=
  { name := "宝石闪耀能量", kind := .trap .continuous .free .nothing, series := ["Gem-"] }

/-- 墓地墓地的怨恨（Ghost of a Grudge）· 通常陷阱 · 密码 67113830

①：对方墓地的卡是8张以上的场合才能发动。对方场上的全部怪兽的攻击力变成0。

If your opponent has 8 or more cards in their Graveyard: The ATK of all monsters your opponent currently controls become 0. -/
def ghostOfAGrudge : Card :=
  { name := "墓地墓地的怨恨", kind := .trap .normal .free (.setStat { who := (.all false true {} true), val := (.const 0), nonzero := true }), ifGrave := some { opp := true, least := 8 } }

/-- 圣精灵的祝福（Gift of The Mystical Elf）· 通常陷阱 · 密码 98299011

①：自己回复场上的怪兽数量×300基本分。

Gain 300 LP for each monster on the field. -/
def giftOfTheMysticalElf : Card :=
  { name := "圣精灵的祝福", kind := .trap .normal .free (.tally 300 { mine := true, opp := true } true) }

/-- 剑斗兽的战车（Gladiator Beast War Chariot）· 反击陷阱 · 密码 96216229

①：自己场上有「剑斗兽」怪兽存在，怪兽的效果发动时才能发动。那个发动无效并破坏。

When a monster effect is activated, while you control a "Gladiator Beast" monster: Negate the activation, and if you do, destroy it. -/
def gladiatorBeastWarChariot : Card :=
  { name := "剑斗兽的战车", kind := .trap .counter (.monsterEffect false) (.negateActivation false), series := ["Gladiator", "Gladiator Beast"], ifControl := [{ filter := { series := some "Gladiator Beast" } }] }

/-- 神之桎梏 格莱普尼尔（Gleipnir, the Fetters of Fenrir）· 通常陷阱 · 密码 14464864

从自己卡组把1只名字带有「极星」的怪兽加入手卡。

Add 1 "Nordic" monster from your Deck to your hand. -/
def gleipnirTheFettersOfFenrir : Card :=
  { name := "神之桎梏 格莱普尼尔", kind := .trap .normal .free (.search { series := some "Nordic" } false false) }

/-- 天使升降术（Graceful Revival）· 永续陷阱 · 密码 98273947

选择自己墓地存在的1只2星以下的怪兽，攻击表示特殊召唤。这张卡不在场上存在时，那只怪兽破坏。那只怪兽从场上离开时这张卡破坏。

Activate this card by targeting 1 Level 2 or lower monster in your Graveyard; Special Summon that target in Attack Position. When this card leaves the field, destroy that monster. When that monster leaves the field, destroy this card. -/
def gracefulRevival : Card :=
  { name := "天使升降术", kind := .trap .continuous .free (.reborn true { maxLevel := 2 }), bond := { always := true, strict := true } }

/-- 盗墓者的报应（Graverobber's Retribution）· 永续陷阱 · 密码 33737664 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

每次自己的准备阶段，每存在1只除外的对方怪兽，对方受到100分的伤害。

During each of your Standby Phases, inflict 100 points of damage to your opponent's Life Points for each of your opponent's monsters that have been removed from play. -/
def graverobbersRetribution : Card :=
  { name := "盗墓者的报应", kind := .trap .continuous .free .nothing }

/-- 超重力网（Gravity Bind）· 永续陷阱 · 密码 85742772

场上的4星以上的怪兽不能攻击。

Level 4 or higher monsters cannot attack. -/
def gravityBind : Card :=
  { name := "超重力网", kind := .trap .continuous .free .nothing (auras := [.noAttack { minLevel := 4 }]) }

/-- 崩界的守护龙（Guardragon Cataclysm）· 通常陷阱 · 密码 47393199

这个卡名的卡在1回合只能发动1张。
①：把自己场上1只龙族怪兽解放，以场上2张卡为对象才能发动。那些卡破坏。

Tribute 1 Dragon monster, then target 2 cards on the field; destroy them. You can only activate 1 "Guardragon Cataclysm" per turn. -/
def guardragonCataclysm : Card :=
  { name := "崩界的守护龙", kind := .trap .normal .free (.destroyCards [{}, {}]) (cost := .tribute 1 { races := [.dragon], faceDown := true }), series := ["Guardragon"], once := true }

/-- 半反击（Half Counter）· 通常陷阱 · 密码 6799227

自己场上存在的怪兽被攻击的场合，那次伤害计算时才能发动。成为攻击对象的1只自己怪兽的攻击力直到结束阶段时上升攻击怪兽的原本攻击力一半的数值。

During damage calculation, if a monster you control is being attacked: Target that monster you control; that target gains ATK equal to half the original ATK of the attacking monster, until the end of this turn. -/
def halfCounter : Card :=
  { name := "半反击", kind := .trap .normal .damageCalc (.pump { f := { side := some .mine }, n := 0, attacked := true, half := true }), series := ["Counter"] }

/-- 神圣生命防护罩（Hallowed Life Barrier）· 通常陷阱 · 密码 88789641

丢弃1张手卡。这张卡发动的回合，对方造成的伤害全部为0。

Discard 1 card; you take no damage from your opponent's cards this turn, also your monsters cannot be destroyed by battle this turn. -/
def hallowedLifeBarrier : Card :=
  { name := "神圣生命防护罩", kind := .trap .normal .free (.relief { hurt := some { foe := true }, calm := true }) (cost := .discard 1) }

/-- 沙尘之大风暴（Heavy Storm Duster）· 通常陷阱 · 密码 23924608

这张卡发动的回合，自己不能进行战斗阶段。
①：以场上最多2张魔法·陷阱卡为对象才能发动。那些卡破坏。

Target up to 2 Spells/Traps on the field; destroy them. You cannot conduct your Battle Phase the turn you activate this card. -/
def heavyStormDuster : Card :=
  { name := "沙尘之大风暴", kind := .trap .normal .free (.destroyCards [{ monsters := false }, { monsters := false }] true), series := ["Cyclone"], oath := { noBattle := true } }

/-- 英雄标记（Hero Signal）· 通常陷阱 · 密码 22020907

①：自己场上的怪兽被战斗破坏送去墓地时才能发动。从手卡·卡组把1只4星以下的「元素英雄」怪兽特殊召唤。

When a monster you control is destroyed by battle and sent to the GY: Special Summon 1 Level 4 or lower "Elemental HERO" monster from your hand or Deck. -/
def heroSignal : Card :=
  { name := "英雄标记", kind := .trap .normal (.battleDestroyed {} true) (.summonCard .handOrDeck { series := some "Elemental HERO", maxLevel := 4 } none) }

/-- 英豪礼物（Heroic Gift）· 通常陷阱 · 密码 95920682

对方基本分是2000以下的场合才能发动。把对方基本分变成8000并从自己卡组抽2张卡。「英豪礼物」在1回合只能发动1张。

If your opponent's Life Points are 2000 or less: Make their Life Points 8000, and if you do, draw 2 cards. You can only activate 1 "Heroic Gift" per turn. -/
def heroicGift : Card :=
  { name := "英豪礼物", kind := .trap .normal .free (.lp (.reset 8000 2)), series := ["Heroic"], once := true, ifLP := some (.oppAtMost 2000) }

/-- 伏兵（Hidden Soldiers）· 通常陷阱 · 密码 2047519

对方把怪兽召唤·反转召唤时才能发动。从手卡把1只4星以下的暗属性怪兽特殊召唤。

When your opponent Normal or Flip Summons a monster: Special Summon 1 Level 4 or lower DARK monster from your hand. -/
def hiddenSoldiers : Card :=
  { name := "伏兵", kind := .trap .normal (.summon 0) (.summonCard .hand { attrs := [.dark], maxLevel := 4 } none) }

/-- 抹杀之圣刻印（Hieratic Seal of Banishment）· 通常陷阱 · 密码 11975962

把自己场上1只名字带有「圣刻」的怪兽解放才能发动。选择对方场上1张卡从游戏中除外。

Tribute 1 "Hieratic" monster, then target 1 card your opponent controls; banish that target. -/
def hieraticSealOfBanishment : Card :=
  { name := "抹杀之圣刻印", kind := .trap .normal .free (.destroyCard { side := some .opp } true) (cost := .tribute 1 { series := some "Hieratic", faceDown := true }), series := ["Hieratic"] }

/-- 对活路的希望（Hope for Escape）· 通常陷阱 · 密码 80036543

①：自己基本分比对方少1000以上的场合，支付1000基本分才能发动。双方基本分差每有2000，自己从卡组抽1张。

If your opponent's LP is at least 1000 higher than yours: Pay 1000 LP; draw 1 card for every 2000 points difference between your LP and your opponent's. -/
def hopeForEscape : Card :=
  { name := "对活路的希望", kind := .trap .normal .free (.lp (.drawGap 2000)) (cost := .payLP 1000), ifLP := some (.behind 1000) }

/-- 升天之角笛（Horn of Heaven）· 反击陷阱 · 密码 98069388

①：自己或对方把怪兽召唤·反转召唤·特殊召唤之际，把自己场上1只怪兽解放才能发动。那个无效，那些怪兽破坏。

When a monster(s) would be Summoned: Tribute 1 monster; negate the Summon, and if you do, destroy that monster(s). -/
def hornOfHeaven : Card :=
  { name := "升天之角笛", kind := .trap .counter (.summoning {}) (.negateSummon {} .destroy) (cost := .tribute 1 { faceDown := true }) }

/-- 人海战术（Human-Wave Tactics）· 永续陷阱 · 密码 30353551 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

在每1个回合的结束阶段时，自己从卡组中选择2星以下的通常怪兽特殊召唤上场，其数量等于在同1回合中自己被战斗破坏的2星以下的通常怪兽的数量。

Once per turn, during the End Phase, if your Level 2 or lower Normal Monster(s) was destroyed by battle this turn: Special Summon Level 2 or lower Normal Monsters from your Deck, equal to the number of your Level 2 or lower Normal Monsters destroyed by battle this turn. -/
def humanWaveTactics : Card :=
  { name := "人海战术", kind := .trap .continuous .free .nothing }

/-- 神鸟攻击（Icarus Attack）· 通常陷阱 · 密码 53567095

①：把自己场上1只鸟兽族怪兽解放，以场上2张卡为对象才能发动。那些卡破坏。

Tribute 1 Winged Beast monster, then target 2 cards on the field; destroy them. -/
def icarusAttack : Card :=
  { name := "神鸟攻击", kind := .trap .normal .free (.destroyCards [{}, {}]) (cost := .tribute 1 { races := [.wingedBeast], faceDown := true }) }

/-- 王家长眠之谷的王墓（Imperial Tombs of Necrovalley）· 反击陷阱 · 密码 90434657

场上有名字带有「守墓」的怪兽以及「王家长眠之谷」存在的场合才能发动。效果怪兽的效果·魔法·陷阱卡的发动无效并破坏。「王家长眠之谷的王墓」在1回合只能发动1张。

When a Spell/Trap Card, or monster effect, is activated, while both a "Gravekeeper's" monster and "Necrovalley" are on the field: Negate the activation, and if you do, destroy it. You can only activate 1 "Imperial Tombs of Necrovalley" per turn. -/
def imperialTombsOfNecrovalley : Card :=
  { name := "王家长眠之谷的王墓", kind := .trap .counter (.chaining { card := some { sort := .any }, monster := true }) (.negateActivation false), series := ["Necrovalley"], once := true, ifControl := [{ filter := { series := some "Gravekeeper's" }, both := true }, { filter := { name := some "王家长眠之谷", sort := .spell none }, both := true }] }

/-- 永火防护罩（Infernity Barrier）· 反击陷阱 · 密码 9059700

自己场上有名字带有「永火」的怪兽表侧攻击表示存在，自己手卡是0张的场合才能发动。对方发动的效果怪兽的效果·魔法·陷阱卡的发动无效并破坏。

When your opponent activates a Spell/Trap Card, or monster effect, while you control a face-up Attack Position "Infernity" monster and have no cards in your hand: Negate the activation, and if you do, destroy that card. -/
def infernityBarrier : Card :=
  { name := "永火防护罩", kind := .trap .counter (.chaining { opp := true, card := some { sort := .any }, monster := true }) (.negateActivation false), series := ["Infernity"], ifControl := [{ filter := { series := some "Infernity" }, attack := true }], ifNoHand := true }

/-- 鼓舞（Inspiration）· 通常陷阱 · 密码 25005816

①：以自己场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力直到回合结束时上升700。

Target 1 face-up monster you control; it gains 700 ATK until the end of this turn. -/
def inspiration : Card :=
  { name := "鼓舞", kind := .trap .normal .free (.pump { f := { side := some .mine }, n := 700 }) }

/-- 亚空间物质传送装置（Interdimensional Matter Transporter）· 通常陷阱 · 密码 36261276

①：以自己场上1只表侧表示怪兽为对象才能发动。那只自己的表侧表示怪兽直到结束阶段除外。

Target 1 face-up monster you control; banish that target until the End Phase. -/
def interdimensionalMatterTransporter : Card :=
  { name := "亚空间物质传送装置", kind := .trap .normal .free (.destroyCard { spellTraps := false, side := some .mine, faceDown := false } true) }

/-- 强欲之瓶（Jar of Greed）· 通常陷阱 · 密码 83968380

①：自己从卡组抽1张。

Draw 1 card. -/
def jarOfGreed : Card :=
  { name := "强欲之瓶", kind := .trap .normal .free (.draw 1), series := ["Greed"] }

/-- 猛力反击（Jolt Counter）· 反击陷阱 · 密码 8316565

自己场上有名字带有「燃烧拳击手」的怪兽存在的场合才能发动。战斗阶段中发动的效果怪兽的效果·魔法·陷阱卡的发动无效并破坏。

During the Battle Phase, when a Spell/Trap Card, or monster effect, is activated while you control a "Battlin' Boxer" monster: Negate the activation, and if you do, destroy that card. -/
def joltCounter : Card :=
  { name := "猛力反击", kind := .trap .counter (.chaining { card := some { sort := .any }, monster := true, battle := true }) (.negateActivation false), series := ["Counter"], ifControl := [{ filter := { series := some "Battlin' Boxer" } }] }

/-- 朱罗纪冲击（Jurrac Impact）· 通常陷阱 · 密码 5479217

①：自己场上有攻击力2500以上的恐龙族怪兽存在的场合才能发动。场上的卡全部破坏。

If you control a Dinosaur monster with 2500 or more ATK: Destroy all cards on the field. -/
def jurracImpact : Card :=
  { name := "朱罗纪冲击", kind := .trap .normal .free (.sweep { monsters := true }), series := ["Jurrac"], ifControl := [{ filter := { races := [.dinosaur] }, minAtk := 2500 }] }

/-- 自业自得（Just Desserts）· 通常陷阱 · 密码 24068492

①：给与对方为对方场上的怪兽数量×500伤害。

Inflict 500 damage to your opponent for each monster they control. -/
def justDesserts : Card :=
  { name := "自业自得", kind := .trap .normal .free (.tally 500 { opp := true }) }

/-- 噩梦之迷宫（Labyrinth of Nightmare）· 永续陷阱 · 密码 66526672 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

在每1个回合的结束阶段时，变更该回合行动玩家场上所有以表侧表示存在的怪兽的表示形式。

Once per turn, during the End Phase: Change the battle positions of all face-up monsters the turn player controls. -/
def labyrinthOfNightmare : Card :=
  { name := "噩梦之迷宫", kind := .trap .continuous .free .nothing }

/-- 生命吸收装置（Life Absorbing Machine）· 永续陷阱 · 密码 14318794 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

每次自己的准备阶段，回复之前的那个自己的回合支付的基本分的一半。

During your Standby Phase, gain Life Points equal to half of the total Life Points you paid during your last turn. -/
def lifeAbsorbingMachine : Card :=
  { name := "生命吸收装置", kind := .trap .continuous .free .nothing }

/-- 生命转换（Life Equalizer）· 通常陷阱 · 密码 17178486

双方基本分有8000以上的相差的场合才能发动。双方基本分变成3000。

Activate only when the difference between both players' Life Points is 8000 or more. Both players' Life Points become 3000. -/
def lifeEqualizer : Card :=
  { name := "生命转换", kind := .trap .normal .free (.lp (.both 3000)), series := ["Change"], ifLP := some (.gap 8000) }

/-- 伤停补时（Loss Time）· 通常陷阱 · 密码 72453068

这个卡名的卡在1回合只能发动1张。
①：对方基本分是4000以上的场合，自己基本分变成比对方少1000的数值。

If your opponent's LP is 4000 or higher, your LP become 1000 less than theirs. You can only activate 1 "Loss Time" per turn. -/
def lossTime : Card :=
  { name := "伤停补时", kind := .trap .normal .free (.lp (.trail 1000 4000)), once := true }

/-- 魔偶甜点佳节（Madolchepalooza）· 通常陷阱 · 密码 23681456

从手卡把名字带有「魔偶甜点」的怪兽任意数量特殊召唤。这个效果特殊召唤的怪兽在结束阶段时回到持有者卡组。

Special Summon any number of "Madolche" monsters from your hand, but shuffle them into the Deck during the End Phase. -/
def madolchepalooza : Card :=
  { name := "魔偶甜点佳节", kind := .trap .normal .free (.swarm { f := { series := some "Madolche" }, fromHand := true }), series := ["Madolche"] }

/-- 魔法筒（Magic Cylinder）· 通常陷阱 · 密码 62279055

①：对方怪兽的攻击宣言时，以1只攻击怪兽为对象才能发动。那只攻击怪兽的攻击无效，给与对方那个攻击力数值的伤害。

When an opponent's monster declares an attack: Target the attacking monster; negate the attack, and if you do, inflict damage to your opponent equal to its ATK. -/
def magicCylinder : Card :=
  { name := "魔法筒", kind := .trap .normal (.attack false) (.negateAttack false .damage) }

/-- 魔法干扰阵（Magic Jammer）· 反击陷阱 · 密码 77414722

①：魔法卡发动时，丢弃1张手卡才能发动。那个发动无效并破坏。

When a Spell Card is activated: Discard 1 card; negate the activation, and if you do, destroy it. -/
def magicJammer : Card :=
  { name := "魔法干扰阵", kind := .trap .counter .spellActivated (.negateActivation false) (cost := .discard 1) }

/-- 魔力爆发（Magical Explosion）· 通常陷阱 · 密码 32723153

自己手卡0张的时候才能发动。给与对方基本分自己墓地存在的魔法卡数量×200分数值的伤害。

Activate only while you have no cards in your hand. Inflict 200 damage to your opponent for each Spell Card in your Graveyard. -/
def magicalExplosion : Card :=
  { name := "魔力爆发", kind := .trap .normal .free (.tally 200 { myGrave := some { sort := .spell none } }), ifNoHand := true }

/-- 魔弹-舞动之针（Magical Musket - Dancing Needle）· 通常陷阱 · 密码 66149377

这个卡名的卡在1回合只能发动1张。
①：自己场上有「魔弹」怪兽存在的场合，以自己·对方的墓地的卡合计最多3张为对象才能发动。那些卡除外。

If you control a "Magical Musket" monster: Target up to 3 cards in the GYs; banish them. You can only activate 1 "Magical Musket - Dancing Needle" per turn. -/
def magicalMusketDancingNeedle : Card :=
  { name := "魔弹-舞动之针", kind := .trap .normal .free (.banishGraves { sort := .any } 3 true), series := ["Magical Musket"], once := true, ifControl := [{ filter := { series := some "Magical Musket" } }] }

/-- 魔弹-亡命之徒（Magical Musket - Desperado）· 通常陷阱 · 密码 20745268

这个卡名的卡在1回合只能发动1张。
①：自己场上有「魔弹」怪兽存在的场合，以场上1张表侧表示卡为对象才能发动。那张卡破坏。

If you control a "Magical Musket" monster: Target 1 face-up card on the field; destroy it. You can only activate 1 "Magical Musket - Desperado" per turn. -/
def magicalMusketDesperado : Card :=
  { name := "魔弹-亡命之徒", kind := .trap .normal .free (.destroyCard { faceDown := false }), series := ["Magical Musket"], once := true, ifControl := [{ filter := { series := some "Magical Musket" } }] }

/-- 魔弹-死者连发（Magical Musket - Last Stand）· 反击陷阱 · 密码 29628180

这个卡名的卡在1回合只能发动1张。
①：自己场上有「魔弹」怪兽存在的场合，对方把魔法·陷阱卡发动时才能发动。那个发动无效并破坏。

When your opponent activates a Spell/Trap Card while you control a "Magical Musket" monster: Negate the activation, and if you do, destroy that card. You can only activate 1 "Magical Musket - Last Stand" per turn. -/
def magicalMusketLastStand : Card :=
  { name := "魔弹-死者连发", kind := .trap .counter .oppSpellTrap (.negateActivation false), series := ["Magical Musket"], once := true, ifControl := [{ filter := { series := some "Magical Musket" } }] }

/-- 威风妖怪大暴风（Majespecter Tempest）· 反击陷阱 · 密码 2572890

①：可以把自己场上1只魔法师族·风属性怪兽解放把以下效果发动。
●怪兽的效果发动时才能发动。那个发动无效并破坏。
●自己或者对方把怪兽特殊召唤之际才能发动。那次特殊召唤无效，那些怪兽破坏。

When a monster(s) would be Special Summoned, or a monster effect is activated: Tribute 1 WIND Spellcaster monster; negate the Summon or activation, and if you do, destroy that card. -/
def majespecterTempest : Card :=
  { name := "威风妖怪大暴风", kind := .trap .counter (.summoning { normal := false, flip := false, alt := .monster }) (.negateSummon {} .destroy) (cost := .tribute 1 { races := [.spellcaster], attrs := [.wind], faceDown := true }), series := ["Majespecter"] }

/-- 威风妖怪龙卷（Majespecter Tornado）· 通常陷阱 · 密码 36183881

①：把自己场上1只魔法师族·风属性怪兽解放，以对方场上1只怪兽为对象才能发动。那只怪兽除外。

Tribute 1 WIND Spellcaster monster, then target 1 monster your opponent controls; banish it. -/
def majespecterTornado : Card :=
  { name := "威风妖怪龙卷", kind := .trap .normal .free (.destroyCard { spellTraps := false, side := some .opp } true) (cost := .tribute 1 { attrs := [.wind], races := [.spellcaster], faceDown := true }), series := ["Majespecter"] }

/-- 邪神之大灾害（Malevolent Catastrophe）· 通常陷阱 · 密码 1224927

①：对方怪兽的攻击宣言时才能发动。场上的魔法·陷阱卡全部破坏。

When an opponent's monster declares an attack: Destroy all Spells and Traps on the field. -/
def malevolentCatastrophe : Card :=
  { name := "邪神之大灾害", kind := .trap .normal (.attack false) (.destroySpellTraps true true), series := ["Cyclone"] }

/-- 弱体化之假面（Mask of Weakness）· 通常陷阱 · 密码 57882509

①：以1只攻击怪兽为对象才能发动。那只攻击怪兽的攻击力直到回合结束时下降700。

Target 1 attacking monster; that target loses 700 ATK until the end of this turn. -/
def maskOfWeakness : Card :=
  { name := "弱体化之假面", kind := .trap .normal .free (.pump { attacking := true, up := false, n := 700 }), series := ["Mask"] }

/-- 肥大化（Massivemorph）· 通常陷阱 · 密码 67820935

①：以对方场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力·守备力变成2倍，不能直接攻击。

Target 1 face-up monster your opponent controls; its ATK and DEF become double its current ATK and DEF, but it cannot attack directly. -/
def massivemorph : Card :=
  { name := "肥大化", kind := .trap .normal .free (.setStat { who := (.one { side := some .opp }), val := .double, dfn := true, noDirect := true }) }

/-- 幻奏的幻像（Melodious Illusion）· 通常陷阱 · 密码 63804637

①：以自己场上1只「幻奏」怪兽为对象才能发动。这个回合，那只自己怪兽不受对方的魔法·陷阱卡的效果影响，同1次的战斗阶段中可以作2次攻击。

Target 1 "Melodious" monster you control; this turn, that face-up monster you control is unaffected by your opponent's Spell/Trap effects, and it can make a second attack during each Battle Phase. -/
def melodiousIllusion : Card :=
  { name := "幻奏的幻像", kind := .trap .normal .free (.pump { f := { series := some "Melodious", side := some .mine }, n := 0, twice := true, anyTime := true, immune := some { foe := true, kinds := [.spell, .trap] } }), series := ["Melodious"] }

/-- 微缩光线（Micro Ray）· 通常陷阱 · 密码 18190572

使场上1张表侧表示怪兽的守备力变成零直到结束阶段终了时为止。

Target 1 face-up monster on the field; that target's DEF becomes 0 until the end of this turn. -/
def microRay : Card :=
  { name := "微缩光线", kind := .trap .normal .free (.setStat { who := (.one {}), val := (.const 0), atk := false, dfn := true }) }

/-- 布朗宁力（Mind Over Matter）· 反击陷阱 · 密码 59718521

把自己场上存在的1只念动力族怪兽解放发动。魔法·陷阱卡的发动、怪兽的召唤·特殊召唤的其中1个无效并破坏。

When a monster would be Normal or Special Summoned, OR a Spell/Trap Card is activated: Tribute 1 Psychic-Type monster; negate the Summon or activation, and if you do, destroy that card. -/
def mindOverMatter : Card :=
  { name := "布朗宁力", kind := .trap .counter (.summoning { flip := false, alt := .spellTrap }) (.negateSummon {} .destroy) (cost := .tribute 1 { races := [.psychic], faceDown := true }) }

/-- 奇迹之光临（Miraculous Descent）· 永续陷阱 · 密码 80551130

①：以除外的1只自己的天使族怪兽为对象才能把这张卡发动。那只怪兽特殊召唤。这张卡从场上离开时那只怪兽破坏。那只怪兽破坏时这张卡破坏。

Target 1 of your banished Fairy monsters; Special Summon it. When this card leaves the field, destroy that monster. When that monster is destroyed, destroy this card. -/
def miraculousDescent : Card :=
  { name := "奇迹之光临", kind := .trap .continuous .free (.reborn true { races := [.fairy] } (pile := .banished)), bond := { always := true } }

/-- 神圣防护罩 -反射镜力-（Mirror Force）· 通常陷阱 · 密码 44095762

①：对方怪兽的攻击宣言时才能发动。对方场上的攻击表示怪兽全部破坏。

When an opponent's monster declares an attack: Destroy all your opponent's Attack Position monsters. -/
def mirrorForce : Card :=
  { name := "神圣防护罩 -反射镜力-", kind := .trap .normal (.attack false) (.massRemoval true false), series := ["Mirror Trap"] }

/-- 神圣之铠 -反射镜甲-（Mirror Mail）· 通常陷阱 · 密码 67232306

自己场上表侧表示存在的怪兽被选择作为攻击对象时才能发动。攻击对象怪兽的攻击力变成和攻击怪兽的攻击力相同。

When a face-up monster you control is targeted for an attack: Its ATK becomes equal to that of the attacking monster. -/
def mirrorMail : Card :=
  { name := "神圣之铠 -反射镜甲-", kind := .trap .normal (.attack false) (.setStat { who := .attacked, val := .same, copy := true }), series := ["Mirror Trap"] }

/-- 炎热旋风壁（Molten Whirlwind Wall）· 永续陷阱 · 密码 37436476

自己场上表侧表示存在的名字带有「熔岩」的怪兽的攻击力上升自己墓地存在的名字带有「熔岩」的怪兽数量×100的数值。

All face-up "Laval" monsters you control gain 100 ATK for each "Laval" monster in your Graveyard. -/
def moltenWhirlwindWall : Card :=
  { name := "炎热旋风壁", kind := .trap .continuous .free .nothing (auras := [.flux { f := { series := some "Laval", side := some .mine }, atkUp := 100, per := some { f := { series := some "Laval" }, myGrave := true } }]) }

/-- 吊顶（Needle Ceiling）· 通常陷阱 · 密码 38411870

全场上的怪兽4只以上存在的场合才能发动。表侧表示的怪兽全部破坏。

If there are 4 or more monsters on the field: Destroy all face-up monsters. -/
def needleCeiling : Card :=
  { name := "吊顶", kind := .trap .normal .free (.destroyMonsters true true {}), ifControl := [{ count := 4, both := true, faceDown := true }] }

/-- 针虫的巢窟（Needlebug Nest）· 通常陷阱 · 密码 84968490

①：从自己卡组上面把5张卡送去墓地。

Send the top 5 cards of your Deck to the GY. -/
def needlebugNest : Card :=
  { name := "针虫的巢窟", kind := .trap .normal .free (.mill 5 0 true) }

/-- 攻击无力化（Negate Attack）· 反击陷阱 · 密码 14315573

①：对方怪兽的攻击宣言时，以那1只攻击怪兽为对象才能发动。那次攻击无效。那之后，战斗阶段结束。

When an opponent's monster declares an attack: Target the attacking monster; negate the attack, then end the Battle Phase. -/
def negateAttack : Card :=
  { name := "攻击无力化", kind := .trap .counter (.attack false) (.negateAttack true .none) }

/-- 进入禁止！No Entry！！（No Entry!!）· 通常陷阱 · 密码 60306104

场上存在的攻击表示怪兽全部变成守备表示。

Change all Attack Position monsters to Defense Position. -/
def noEntry : Card :=
  { name := "进入禁止！No Entry！！", kind := .trap .normal .free (.positions true true { atk := true }) }

/-- 极星宝 梅金吉奥德（Nordic Relic Megingjord）· 通常陷阱 · 密码 86827882

选择自己场上表侧表示存在的1只名字带有「极神」或「极星」的怪兽发动。直到结束阶段时为止，那只怪兽的攻击力·守备力变成原本攻击力·守备力的两倍。这个回合被选择的怪兽不能直接攻击对方玩家。

Target 1 "Aesir" or "Nordic" monster you control; its ATK/DEF become double its original ATK/DEF, until the end of this turn, but it cannot attack your opponent directly this turn. -/
def nordicRelicMegingjord : Card :=
  { name := "极星宝 梅金吉奥德", kind := .trap .normal .free (.setStat { who := (.one { side := some .mine, series := some "Aesir", orSeries := some "Nordic" }), val := (.orig 2), dfn := true, noDirect := true }), series := ["Nordic", "Nordic Relic"] }

/-- 体力增强剂 超级Z（Nutrient Z）· 通常陷阱 · 密码 29389368

①：自己要受到2000以上的战斗伤害的场合，那次伤害计算时才能发动。自己回复4000基本分。

During damage calculation, when you are about to take 2000 or more battle damage: Gain 4000 LP first. -/
def nutrientZ : Card :=
  { name := "体力增强剂 超级Z", kind := .trap .normal (.hurt 2000) (.gainLP 4000) }

/-- 误爆（Oops!）· 通常陷阱 · 密码 55573346

①：以自己场上1张卡为对象才能发动。那张卡破坏。

Target 1 card you control; destroy it. -/
def oops : Card :=
  { name := "误爆", kind := .trap .normal .free (.destroyCard { side := some .mine }) }

/-- 子机猎手（Option Hunter）· 通常陷阱 · 密码 33248692

自己场上的怪兽被战斗破坏送去墓地时发动。自己回复破坏怪兽的原本攻击力的数值的基本分。

Activate only when a monster you control is destroyed by battle and sent to the Graveyard. Gain Life Points equal to the original ATK of the destroyed monster. -/
def optionHunter : Card :=
  { name := "子机猎手", kind := .trap .normal (.battleDestroyed {} true) (.lost (.atk false) true) }

/-- 大气圈外射击（Orbital Bombardment）· 通常陷阱 · 密码 96875080

把自己场上1只名字带有「外星」的怪兽送去墓地发动。场上的1张魔法或者陷阱卡破坏。

Send 1 "Alien" monster from your side of the field to the Graveyard to activate this card. Destroy 1 Spell or Trap Card on the field. -/
def orbitalBombardment : Card :=
  { name := "大气圈外射击", kind := .trap .normal .free (.removeSpellTrap false) (cost := .tribute 1 { series := some "Alien" } false true) }

/-- 过度猛拧（Overwind）· 通常陷阱 · 密码 24920410

选择自己场上表侧表示存在的1只名字带有「发条」的怪兽发动。选择的怪兽的攻击力·守备力变成2倍，这个回合的结束阶段时回到手卡。「过度猛拧」在1回合只能发动1张。

Target 1 face-up "Wind-Up" monster you control; its ATK and DEF are doubled, and it returns to the hand during the End Phase. You can only activate 1 "Overwind" per turn. -/
def overwind : Card :=
  { name := "过度猛拧", kind := .trap .normal .free (.setStat { who := (.one { side := some .mine, series := some "Wind-Up" }), val := .double, dfn := true }), once := true }

/-- 过去的影像（Past Image）· 通常陷阱 · 密码 50292967 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己场上有念动力族怪兽表侧表示存在的场合，选择对方场上存在的1只怪兽才能发动。选择的怪兽从游戏中除外。这个效果除外的怪兽在下次的准备阶段时以相同表示形式回到对方场上。

If you control a face-up Psychic-Type monster: Target 1 monster your opponent controls; banish it. During the next Standby Phase, it returns to the opponent's side of the field in the same Battle Position. -/
def pastImage : Card :=
  { name := "过去的影像", kind := .trap .normal .free (.destroyCard { spellTraps := false, side := some .opp } true), ifControl := [{ filter := { races := [.psychic] } }] }

/-- 惩罚游戏！（Penalty Game!）· 通常陷阱 · 密码 967928

对方的手卡4张的时候，选择下面1个效果发动。
●对方下个抽卡阶段不能抽卡。
●这个回合对方不能发动魔法·陷阱卡。

When your opponent has 4 cards in their hand: Activate 1 of these effects.
● Your opponent cannot draw during their next Draw Phase.
● Your opponent cannot activate Spell/Trap Cards this turn. -/
def penaltyGame : Card :=
  { name := "惩罚游戏！", kind := .trap .normal .free .nothing, ifOppHand := some 4, alt := [.gag false true { spells := true, traps := true }] }

/-- 绒儿的魔法阵（Pikeru's Circle of Enchantment）· 通常陷阱 · 密码 74270067

直到这个回合的结束阶段前，这张卡的控制者受到的卡的效果的伤害为0。

You take no effect damage until the end of this turn. -/
def pikerusCircleOfEnchantment : Card :=
  { name := "绒儿的魔法阵", kind := .trap .normal .free (.relief { hurt := some { battle := false } }) }

/-- 花粉症（Pollinosis）· 反击陷阱 · 密码 91078716

把自己场上存在的1只植物族怪兽解放发动。魔法·陷阱卡的发动、怪兽的召唤·特殊召唤的其中1个无效并破坏。

When a monster(s) would be Normal or Special Summoned, OR a Spell/Trap Card is activated: Tribute 1 Plant monster; negate the Summon or activation, and if you do, destroy that card. -/
def pollinosis : Card :=
  { name := "花粉症", kind := .trap .counter (.summoning { flip := false, alt := .spellTrap }) (.negateSummon {} .destroy) (cost := .tribute 1 { races := [.plant], faceDown := true }) }

/-- 波塞冬之浪（Poseidon Wave）· 通常陷阱 · 密码 25642998

对方怪兽的攻击宣言时才能发动。把1只对方怪兽的攻击无效。自己场上有鱼族·海龙族·水族怪兽表侧表示存在的场合，给与对方基本分那个数量×800的数值的伤害。

When an opponent's monster declares an attack: Target the attacking monster; negate the attack, and if you do, inflict 800 damage to your opponent for each Fish, Sea Serpent, or Aqua-Type monster you control. -/
def poseidonWave : Card :=
  { name := "波塞冬之浪", kind := .trap .normal (.attack false) (.negateAttack false (.tally 800 { f := some { races := [.fish, .seaSerpent, .aqua] }, mine := true, faceUp := true, need := false })) }

/-- 礼物卡（Present Card）· 通常陷阱 · 密码 56119752

「礼物卡」在1回合只能发动1张。
①：对方把手卡全部丢弃。那之后，对方从卡组抽5张。

Your opponent discards their entire hand, then draws 5 cards. You can only activate 1 "Present Card" per turn. -/
def presentCard : Card :=
  { name := "礼物卡", kind := .trap .normal .free (.foeReset 5), once := true }

/-- 念力治愈（Psychic Rejuvenation）· 通常陷阱 · 密码 21488686

自己场上表侧表示存在的念动力族怪兽每有1只，自己回复1000基本分。

Gain 1000 Life Points for each face-up Psychic-Type monster you control. -/
def psychicRejuvenation : Card :=
  { name := "念力治愈", kind := .trap .normal .free (.tally 1000 { f := some { races := [.psychic] }, mine := true, faceUp := true } true) }

/-- 叠返（Pulling the Rug）· 反击陷阱 · 密码 34717238

召唤成功时发动的效果怪兽的发动和效果无效，那只怪兽破坏。

When a monster effect is activated that activates when a monster is Normal Summoned: Negate the activation, and if you do, destroy that monster. -/
def pullingTheRug : Card :=
  { name := "叠返", kind := .trap .counter .summonEffect (.negateActivation false) }

/-- 闪光防护罩 -光明之力-（Radiant Mirror Force）· 通常陷阱 · 密码 21481146

对方场上攻击表示怪兽有3只以上存在的场合，对方的攻击宣言时才能发动。对方场上的攻击表示怪兽全部破坏。

When an opponent's monster declares an attack while they control 3 or more Attack Position monsters: Destroy all Attack Position monsters your opponent controls. -/
def radiantMirrorForce : Card :=
  { name := "闪光防护罩 -光明之力-", kind := .trap .normal (.attack false) (.massRemoval true false 3), series := ["Mirror Trap"] }

/-- 急袭猛禽-战备（Raidraptor - Readiness）· 通常陷阱 · 密码 21648584

①：这个回合，自己场上的「急袭猛禽」怪兽不会被战斗破坏。
②：自己墓地有「急袭猛禽」怪兽存在的场合把墓地的这张卡除外才能发动。这个回合，自己受到的全部伤害变成0。

This turn, "Raidraptor" monsters you control cannot be destroyed by battle. If you have a "Raidraptor" monster in your Graveyard: You can banish this card from your Graveyard; you take no damage this turn. -/
def raidraptorReadiness : Card :=
  { name := "急袭猛禽-战备", kind := .trap .normal .free (.ward (.field { series := some "Raidraptor" }) [{ battle := true }]), series := ["Raidraptor"], graveFx := some { trigger := .free, effect := .relief { hurt := some {} }, ifGrave := some { series := some "Raidraptor" } } }

/-- 雷破（Raigeki Break）· 通常陷阱 · 密码 4178474

①：丢弃1张手卡，以场上1张卡为对象才能发动。那张卡破坏。

Discard 1 card, then target 1 card on the field; destroy it. -/
def raigekiBreak : Card :=
  { name := "雷破", kind := .trap .normal .free (.destroyCard {}) (cost := .discard 1), series := ["Raigeki"] }

/-- 猛禽突风（Raptor's Gust）· 反击陷阱 · 密码 66994718

①：自己场上有「急袭猛禽」卡存在，魔法·陷阱卡发动时才能发动。那个发动无效并破坏。

When a Spell/Trap Card is activated while you control a "Raidraptor" card: Negate the activation, and if you do, destroy that card. -/
def raptorsGust : Card :=
  { name := "猛禽突风", kind := .trap .counter (.chaining { card := some { sort := .any } }) (.negateActivation false), ifControl := [{ filter := { series := some "Raidraptor", sort := .any } }] }

/-- 无偿交换（Recall）· 反击陷阱 · 密码 96404912

①：对方把怪兽的效果发动时才能发动。那个发动无效并破坏。对方从卡组抽1张。

When your opponent activates a monster effect: Your opponent draws 1 card, also negate the activation, and if you do, destroy it. -/
def recallCard : Card :=
  { name := "无偿交换", kind := .trap .counter (.monsterEffect true) (.negateActivation true) }

/-- 无谋的贪心（Reckless Greed）· 通常陷阱 · 密码 37576645

①：自己从卡组抽2张，那之后的自己抽卡阶段跳过2次。

Draw 2 cards and skip your next 2 Draw Phases. -/
def recklessGreed : Card :=
  { name := "无谋的贪心", kind := .trap .normal .free (.draw 2), series := ["Greed"] }

/-- 真红眼之魂（Red-Eyes Spirit）· 通常陷阱 · 密码 44397496

①：以自己墓地1只「真红眼」怪兽为对象才能发动。那只怪兽特殊召唤。

Target 1 "Red-Eyes" monster in your GY; Special Summon it. -/
def redEyesSpirit : Card :=
  { name := "真红眼之魂", kind := .trap .normal .free (.reborn true { series := some "Red-Eyes" }), series := ["Red-Eyes"] }

/-- 休战增援（Reinforce Truth）· 通常陷阱 · 密码 10118318

这张卡发动的回合，自己不能进行战斗阶段。
①：从卡组把1只2星以下的战士族怪兽特殊召唤。

Special Summon 1 Level 2 or lower Warrior-Type monster from your Deck. You cannot conduct your Battle Phase the turn you activate this card. -/
def reinforceTruth : Card :=
  { name := "休战增援", kind := .trap .normal .free (.summonCard .deck { races := [.warrior], maxLevel := 2 } none), oath := { noBattle := true } }

/-- 援军（Reinforcements）· 通常陷阱 · 密码 17814387

①：以场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力直到回合结束时上升500。

Target 1 face-up monster on the field; it gains 500 ATK until the end of this turn. -/
def reinforcements : Card :=
  { name := "援军", kind := .trap .normal .free (.pump { n := 500 }) }

/-- 化石岩之解放（Release from Stone）· 永续陷阱 · 密码 26956670

选择1只被除外的自己的岩石族怪兽在自己场上特殊召唤。这张卡从场上离开时，那只怪兽破坏。那只怪兽破坏时这张卡破坏。

Target 1 of your banished Rock monsters; Special Summon it. When this card leaves the field, destroy that monster. When that monster is destroyed, destroy this card. -/
def releaseFromStone : Card :=
  { name := "化石岩之解放", kind := .trap .continuous .free (.reborn true { races := [.rock] } (pile := .banished)), series := ["Fossil"], bond := { always := true } }

/-- 解放埋伏爆发（Release, Reverse, Burst）· 通常陷阱 · 密码 38777931

把自己场上1只名字带有「希望皇 霍普」的怪兽解放才能发动。对方场上盖放的魔法·陷阱卡全部破坏。

Tribute 1 "Utopia" monster; destroy all Set Spell and Trap Cards your opponent controls. -/
def releaseReverseBurst : Card :=
  { name := "解放埋伏爆发", kind := .trap .normal .free (.sweep { mine := false, faceUp := false }) (cost := .tribute 1 { series := some "Utopia", faceDown := true }) }

/-- 六武众推参！（Return of the Six Samurai）· 通常陷阱 · 密码 46874015

选择自己墓地1只名字带有「六武众」的怪兽才能发动。选择的怪兽从墓地特殊召唤。这个效果特殊召唤的怪兽在这个回合的结束阶段时破坏。

Target 1 "Six Samurai" monster in your GY; Special Summon that target. Destroy it during the End Phase of this turn. -/
def returnOfTheSixSamurai : Card :=
  { name := "六武众推参！", kind := .trap .normal .free (.reborn true { series := some "Six Samurai" }), series := ["Six Samurai"] }

/-- 颠倒眼镜（Reverse Glasses）· 通常陷阱 · 密码 94156050

场上表侧表示存在的全部怪兽的攻击力直到结束阶段时变成一半。

Halve the ATK of all face-up monsters currently on the field, until the End Phase. -/
def reverseGlasses : Card :=
  { name := "颠倒眼镜", kind := .trap .normal .free (.setStat { who := (.all true true {} true), val := .half }) }

/-- 能量提升（Rising Energy）· 通常陷阱 · 密码 78211862

①：丢弃1张手卡，以场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力直到回合结束时上升1500。

Discard 1 card, then target 1 face-up monster on the field; that target gains 1500 ATK until the end of this turn. -/
def risingEnergy : Card :=
  { name := "能量提升", kind := .trap .normal .free (.pump { n := 1500 }) (cost := .discard 1) }

/-- 仪式降临封印之书（Ritual Sealing）· 通常陷阱 · 密码 9145181

场上表侧表示存在的1只仪式怪兽破坏。

Destroy 1 face-up Ritual Monster on the field. -/
def ritualSealing : Card :=
  { name := "仪式降临封印之书", kind := .trap .normal .free (.destroyMonster { type := some .ritual }) }

/-- 王宫的通告（Royal Decree）· 永续陷阱 · 密码 51452091

①：只要这张卡在魔法与陷阱区域存在，场上的其他的陷阱卡的效果无效化。

Negate all other Trap effects on the field. -/
def royalDecree : Card :=
  { name := "王宫的通告", kind := .trap .continuous .free .nothing (auras := [.negateTraps]), series := ["Royal"] }

/-- 王宫的陷落（Royal Surrender）· 反击陷阱 · 密码 56058888

对方发动永续陷阱卡时才能发动。那张卡的发动和效果无效，并且破坏。

Activate only when your opponent activates a Continuous Trap Card. Negate the activation and the effect of the card and destroy it. -/
def royalSurrender : Card :=
  { name := "王宫的陷落", kind := .trap .counter (.chaining { opp := true, card := some { sort := .trap (some .continuous) } }) (.negateActivation false), series := ["Royal"] }

/-- 剑之落穴（Saber Hole）· 反击陷阱 · 密码 44901281

①：自己场上有「X-剑士」怪兽存在，自己或对方把怪兽召唤·反转召唤·特殊召唤之际才能发动。那个无效，那些怪兽破坏。

When a monster(s) would be Summoned, while you control an "X-Saber" monster: Negate the Summon, and if you do, destroy that monster(s). -/
def saberHole : Card :=
  { name := "剑之落穴", kind := .trap .counter (.summoning {}) (.negateSummon {} .destroy), series := ["Hole", "Saber"], ifControl := [{ filter := { series := some "X-Saber" } }] }

/-- 炸裂装甲（Sakuretsu Armor）· 通常陷阱 · 密码 56120475

①：对方怪兽的攻击宣言时，以1只攻击怪兽为对象才能发动。那只攻击怪兽破坏。

When an opponent's monster declares an attack: Target the attacking monster; destroy that target. -/
def sakuretsuArmor : Card :=
  { name := "炸裂装甲", kind := .trap .normal (.attack false) (.removeAttacker false 0) }

/-- 内置式机枪（Secret Barrel）· 通常陷阱 · 密码 27053506

①：给与对方为对方的手卡·场上的卡数量×200伤害。

Inflict 200 damage to your opponent for each card in their hand and for each card they control. -/
def secretBarrel : Card :=
  { name := "内置式机枪", kind := .trap .normal .free (.tally 200 { opp := true, oppSpellTraps := true, oppHand := true }) }

/-- 盗贼的七道具（Seven Tools of the Bandit）· 反击陷阱 · 密码 3819470

①：陷阱卡发动时，支付1000基本分才能发动。那个发动无效并破坏。

When a Trap Card is activated: Pay 1000 LP; negate the activation, and if you do, destroy it. -/
def sevenToolsOfTheBandit : Card :=
  { name := "盗贼的七道具", kind := .trap .counter .trapActivated (.negateActivation false) (cost := .payLP 1000) }

/-- 暗之咒缚（Shadow Spell）· 永续陷阱 · 密码 29267084

以对方场上1只表侧表示怪兽为对象才能把这张卡发动。
①：作为对象的怪兽的攻击力下降700，不能攻击，也不能作表示形式的变更。那只怪兽从场上离开时这张卡破坏。

Activate this card by targeting 1 face-up monster your opponent controls; it loses 700 ATK, also it cannot attack or change its battle position. When it leaves the field, destroy this card. -/
def shadowSpell : Card :=
  { name := "暗之咒缚", kind := .trap .continuous .free (.attach { side := some .opp }) (auras := [.bind 700]), keepsTarget := true }

/-- 盾矛（Shield Spear）· 通常陷阱 · 密码 3244563

①：以场上1只表侧表示怪兽为对象才能发动。那只怪兽的攻击力·守备力直到回合结束时上升400。

Target 1 face-up monster on the field; it gains 400 ATK/DEF until the end of this turn. -/
def shieldSpear : Card :=
  { name := "盾矛", kind := .trap .normal .free (.pump { n := 400, dfn := true }) }

/-- 流星（Shooting Star）· 通常陷阱 · 密码 47264717

①：场上有「星尘」怪兽存在的场合，以场上1张卡为对象才能发动。那张卡破坏。

If a "Stardust" monster is on the field: Target 1 card on the field; destroy that target. -/
def shootingStar : Card :=
  { name := "流星", kind := .trap .normal .free (.destroyCard {}), ifControl := [{ filter := { series := some "Stardust" }, both := true }] }

/-- 二者一两损（Simultaneous Loss）· 通常陷阱 · 密码 92219931

双方互相把自己卡组最上面的1张卡送去墓地。

Each player sends the top card of their Deck to the Graveyard. -/
def simultaneousLoss : Card :=
  { name := "二者一两损", kind := .trap .normal .free (.mill 1 1 true) }

/-- 技能继承（Skill Successor）· 通常陷阱 · 密码 73729209

选择自己场上表侧表示存在的1只怪兽发动。直到这个回合的结束阶段时，选择怪兽的攻击力上升400。此外，可以把墓地存在的这张卡从游戏中除外，自己场上表侧表示存在的1只怪兽的攻击力直到这个回合的结束阶段时上升800。这个效果在这张卡送去墓地的回合不能发动，自己回合才能发动。

Target 1 face-up monster you control; it gains 400 ATK until the end of this turn. During your turn, except the turn this card was sent to the GY: You can banish this card from your GY, then target 1 face-up monster you control; that target gains 800 ATK until the end of this turn. -/
def skillSuccessor : Card :=
  { name := "技能继承", kind := .trap .normal .free (.pump { f := { side := some .mine }, n := 400 }), graveFx := some { trigger := .free, effect := .pump { f := { side := some .mine }, n := 800 }, notFresh := true, myTurn := true } }

/-- 滑流召唤（Slip Summon）· 通常陷阱 · 密码 94484482

对方对怪兽的召唤·反转召唤·特殊召唤成功时才能发动。从手卡把1只4星以下的怪兽表侧守备表示特殊召唤。这个效果特殊召唤的怪兽在结束阶段时回到持有者手卡。

Activate only when your opponent Summons a monster. Special Summon 1 Level 4 or lower monster from your hand in face-up Defense Position. Return it to the owner's hand during the End Phase. -/
def slipSummon : Card :=
  { name := "滑流召唤", kind := .trap .normal (.summon 0 true) (.summonCard .hand { maxLevel := 4 } (some .defense)) }

/-- 太阳射线（Solar Ray）· 通常陷阱 · 密码 44472639

对对方造成数值与自己场上存在的光属性怪兽数量×600点等同的伤害。

Inflict 600 points of damage to your opponent's Life Points for each face-up LIGHT monster on your side of the field. -/
def solarRay : Card :=
  { name := "太阳射线", kind := .trap .normal .free (.tally 600 { f := some { attrs := [.light] }, mine := true, faceUp := true }) }

/-- 神之宣告（Solemn Judgment）· 反击陷阱 · 密码 41420027

①：可以把基本分支付一半把以下效果发动。
●魔法·陷阱卡发动时才能发动。那个发动无效并破坏。
●自己或对方把怪兽召唤·反转召唤·特殊召唤之际才能发动。那个无效，那些怪兽破坏。

When a monster(s) would be Summoned, OR a Spell/Trap Card is activated: Pay half your LP; negate the Summon or activation, and if you do, destroy that card. -/
def solemnJudgment : Card :=
  { name := "神之宣告", kind := .trap .counter (.summoning { alt := .spellTrap }) (.negateSummon {} .destroy) (cost := .halfLP), series := ["Solemn"] }

/-- 神之通告（Solemn Strike）· 反击陷阱 · 密码 40605147

①：可以支付1500基本分把以下效果发动。
●怪兽的效果发动时才能发动。那个发动无效并破坏。
●自己或对方把怪兽特殊召唤之际才能发动。那次特殊召唤无效，那些怪兽破坏。

When a monster(s) would be Special Summoned, OR a monster effect is activated: Pay 1500 LP; negate the Summon or activation, and if you do, destroy that card. -/
def solemnStrike : Card :=
  { name := "神之通告", kind := .trap .counter (.summoning { normal := false, flip := false, alt := .monster }) (.negateSummon {} .destroy) (cost := .payLP 1500), series := ["Solemn"] }

/-- 神之警告（Solemn Warning）· 反击陷阱 · 密码 84749824

①：可以支付2000基本分把以下效果发动。
●包含把怪兽特殊召唤效果的怪兽的效果·魔法·陷阱卡发动时才能发动。那个发动无效并破坏。
●自己或对方把怪兽召唤·反转召唤·特殊召唤之际才能发动。那个无效，那些怪兽破坏。

When a monster(s) would be Summoned, OR when a Spell/Trap Card, or monster effect, is activated that includes an effect that Special Summons a monster(s): Pay 2000 LP; negate the Summon or activation, and if you do, destroy it. -/
def solemnWarning : Card :=
  { name := "神之警告", kind := .trap .counter (.summoning { alt := .summons }) (.negateSummon {} .destroy) (cost := .payLP 2000), series := ["Solemn"] }

/-- 苏生之魂（Soul Resurrection）· 永续陷阱 · 密码 92924317

①：以自己墓地1只通常怪兽为对象才能把这张卡发动。那只怪兽守备表示特殊召唤。这张卡从场上离开时那只怪兽破坏。那只怪兽破坏时这张卡破坏。

Activate this card by targeting 1 Normal Monster in your Graveyard; Special Summon it in Defense Position. When this card leaves the field, destroy that monster. When that monster is destroyed, destroy this card. -/
def soulResurrection : Card :=
  { name := "苏生之魂", kind := .trap .continuous .free (.reborn true { normal := true } true), bond := { always := true } }

/-- 魔力净化（Spell Purification）· 通常陷阱 · 密码 1669772

丢弃1张手卡。场上表侧表示存在的永续魔法全部破坏。

Discard 1 card; destroy all face-up Continuous Spells on the field. -/
def spellPurification : Card :=
  { name := "魔力净化", kind := .trap .normal .free (.sweep { faceDown := false, f := { sort := .spell (some .continuous) } }) (cost := .discard 1) }

/-- 魔力终了宣告（Spell-Stopping Statute）· 反击陷阱 · 密码 10069180

对方发动永续魔法卡时才能发动。那张卡的发动和效果无效，并且破坏。

Activate only when your opponent activates a Continuous Spell Card. Negate the activation and the effect of the card and destroy it. -/
def spellStoppingStatute : Card :=
  { name := "魔力终了宣告", kind := .trap .counter (.chaining { opp := true, card := some { sort := .spell (some .continuous) } }) (.negateActivation false) }

/-- 六芒星之咒缚（Spellbinding Circle）· 永续陷阱 · 密码 18807108

选择对方场上存在的1只怪兽发动。选择的怪兽不能攻击，也不能把表示形式变更。选择的怪兽破坏时，这张卡破坏。

Activate this card by targeting 1 monster your opponent controls; it cannot attack or change its battle position. When that monster is destroyed, destroy this card. -/
def spellbindingCircle : Card :=
  { name := "六芒星之咒缚", kind := .trap .continuous .free (.attach { side := some .opp, faceDown := true }) (auras := [.bind 0]), staysOnLeave := true }

/-- 灵魂障壁（Spirit Barrier）· 永续陷阱 · 密码 53239672

只要自己场上存在怪兽，对这张卡的控制者的战斗伤害变为0。

While you control a monster, you take no battle damage. -/
def spiritBarrier : Card :=
  { name := "灵魂障壁", kind := .trap .continuous .free .nothing (auras := [.calm]) }

/-- 火灵术-「红」（Spiritual Fire Art - Kurenai）· 通常陷阱 · 密码 42945701

①：把自己场上1只炎属性怪兽解放才能发动。给与对方解放的怪兽的原本攻击力数值的伤害。

Tribute 1 FIRE monster; inflict damage to your opponent equal to that monster's original ATK. -/
def spiritualFireArtKurenai : Card :=
  { name := "火灵术-「红」", kind := .trap .normal .free (.damage 0 0) (cost := .tribute 1 { attrs := [.fire], faceDown := true } true), series := ["Spiritual Art", "Spiritual Fire Art"] }

/-- 星尘的残光（Stardust Flash）· 通常陷阱 · 密码 27196937

①：以自己墓地1只「星尘」怪兽为对象才能发动。那只怪兽特殊召唤。

Target 1 "Stardust" monster in your GY; Special Summon it. -/
def stardustFlash : Card :=
  { name := "星尘的残光", kind := .trap .normal .free (.reborn true { series := some "Stardust" }), series := ["Stardust"] }

/-- 龙岚还归（Storm Dragon's Return）· 通常陷阱 · 密码 83195035

这个卡名的卡在1回合只能发动1张。
①：以除外的1只自己或者对方的怪兽为对象才能发动。那只怪兽在自己场上特殊召唤。这个效果特殊召唤的怪兽在结束阶段回到持有者手卡。

Target 1 banished monster; Special Summon it to your field, but return it to the hand during the End Phase. You can only activate 1 "Storm Dragon's Return" per turn. -/
def stormDragonsReturn : Card :=
  { name := "龙岚还归", kind := .trap .normal .free (.reborn false (pile := .banished)), once := true }

/-- 超越天翔（Supersoaring）· 通常陷阱 · 密码 93918159

这个卡名的卡在1回合只能发动1张。
①：从双方墓地的怪兽以及除外中的怪兽之中以1只恐龙族怪兽为对象才能发动。那只怪兽在自己场上特殊召唤。

Target 1 Dinosaur monster that is banished or in either GY; Special Summon it to your field. You can only activate 1 "Supersoaring" per turn. -/
def supersoaring : Card :=
  { name := "超越天翔", kind := .trap .normal .free (.reborn false { races := [.dinosaur] } (pile := .both)), once := true }

/-- 神速之具足（Swiftstrike Armor）· 永续陷阱 · 密码 84613836 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

自己的抽卡阶段时抽到的卡是名字带有「六武众」的怪兽卡的场合，可以把那张卡给对方观看并在自己场上特殊召唤。

During your Draw Phase, each time you draw a "Six Samurai" Monster Card(s): You can reveal it; Special Summon it. -/
def swiftstrikeArmor : Card :=
  { name := "神速之具足", kind := .trap .continuous .free .nothing }

/-- 对调英雄（Switcheroroo）· 通常陷阱 · 密码 30426226

①：双方场上的怪兽数量相同的场合，那些怪兽的控制权全部交换。

If you control the same number of monsters as your opponent, switch control of all those monsters. -/
def switcheroroo : Card :=
  { name := "对调英雄", kind := .trap .normal .free .swapAll }

/-- 同调障壁（Synchro Barrier）· 通常陷阱 · 密码 21879581

把自己场上存在的1只同调怪兽解放发动。直到下个回合的结束阶段时，自己受到的全部伤害变成0。

Tribute 1 Synchro Monster you control. You do not take any damage until the End Phase of the next turn. -/
def synchroBarrier : Card :=
  { name := "同调障壁", kind := .trap .normal .free (.relief { hurt := some {} }) (cost := .tribute 1 { type := some .synchro, faceDown := true }), series := ["Synchro"] }

/-- TG1-EM1（TG1-EM1）· 通常陷阱 · 密码 76641981

选择对方场上存在的1只怪兽和自己场上表侧表示存在的1只名字带有「科技属」的怪兽发动。选择的怪兽的控制权交换。

Target 1 monster your opponent controls and 1 "T.G." monster you control; switch control of both monsters. -/
def tG1EM1 : Card :=
  { name := "TG1-EM1", kind := .trap .normal .free (.swap { series := some "T.G." } { faceDown := true }) }

/-- 强欲的赠物（The Gift of Greed）· 通常陷阱 · 密码 5915629

对方从卡组抽2张卡。

Your opponent draws 2 cards. -/
def theGiftOfGreed : Card :=
  { name := "强欲的赠物", kind := .trap .normal .free (.draws 0 2 0), series := ["Greed"] }

/-- 威吓之咆哮（Threatening Roar）· 通常陷阱 · 密码 36361633

①：这个回合对方不能攻击宣言。

Your opponent cannot declare an attack this turn. -/
def threateningRoar : Card :=
  { name := "威吓之咆哮", kind := .trap .normal .free .noAttacks }

/-- 激流葬（Torrential Tribute）· 通常陷阱 · 密码 53582587

①：怪兽召唤·反转召唤·特殊召唤时才能发动。场上的怪兽全部破坏。

When a monster(s) is Summoned: Destroy all monsters on the field. -/
def torrentialTribute : Card :=
  { name := "激流葬", kind := .trap .normal (.summon 0 true true) (.destroyMonsters true true) }

/-- 落穴（Trap Hole）· 通常陷阱 · 密码 4206964

①：对方对攻击力1000以上的怪兽的召唤·反转召唤成功时，以那1只怪兽为对象才能发动。那只攻击力1000以上的怪兽破坏。

When your opponent Normal or Flip Summons a monster with 1000 or more ATK: Target that monster; destroy that target. -/
def trapHole : Card :=
  { name := "落穴", kind := .trap .normal (.summon 1000) (.destroySummoned 1000), series := ["Trap Hole"] }

/-- 陷阱干扰阵（Trap Jammer）· 反击陷阱 · 密码 19252988

战斗阶段中才能发动。对方发动的陷阱卡的发动无效并破坏。

When your opponent activates a Trap Card during the Battle Phase: Negate the activation, and if you do, destroy it. -/
def trapJammer : Card :=
  { name := "陷阱干扰阵", kind := .trap .counter (.chaining { opp := true, card := some { sort := .trap none }, battle := true, notCalc := true }) (.negateActivation false) }

/-- 毒蝎的陷阱（Trap of the Poisonous Scorpion）· 通常陷阱 · 密码 212652

①：对方怪兽的直接攻击宣言时才能发动。那只怪兽破坏。那之后，给与对方300伤害。

When an opponent's monster declares a direct attack: Destroy it, then inflict 300 damage to your opponent. -/
def trapOfThePoisonousScorpion : Card :=
  { name := "毒蝎的陷阱", kind := .trap .normal (.attack true) (.removeAttacker false 300 false) }

/-- 狡猾的落穴（Treacherous Trap Hole）· 通常陷阱 · 密码 99590524

①：自己墓地没有陷阱卡存在的场合，以场上2只怪兽为对象才能发动。那些怪兽破坏。

If you have no Traps in your GY: Target 2 monsters on the field; destroy those targets. -/
def treacherousTrapHole : Card :=
  { name := "狡猾的落穴", kind := .trap .normal .free (.destroyCards [{ spellTraps := false }, { spellTraps := false }]), series := ["Trap Hole"], ifGrave := some { f := { sort := .trap none }, most := some 0 } }

/-- 调整防护罩（Tuner's Barrier）· 通常陷阱 · 密码 5609226

选择自己场上表侧表示存在的1只调整发动。直到下个回合的结束阶段时，选择的1只调整不会被战斗或者卡的效果破坏。

Select 1 face-up Tuner monster you control. That monster cannot be destroyed by battle or by card effects, until the End Phase of the next turn. -/
def tunersBarrier : Card :=
  { name := "调整防护罩", kind := .trap .normal .free (.ward (.one { type := some .tuner, side := some .mine } false) [{ battle := true, destroy := true }]) }

/-- 暴君的威压（Tyrant's Temper）· 永续陷阱 · 密码 4638410

把自己场上存在的1只怪兽解放发动。只要这张卡在场上存在，场上表侧表示存在的原本持有者是自己的怪兽不受这张卡以外的陷阱卡的效果影响。

Tribute 1 monster to activate this card. All face-up monsters on the field that you own are unaffected by other Trap Cards. -/
def tyrantsTemper : Card :=
  { name := "暴君的威压", kind := .trap .continuous .free .nothing (cost := .tribute 1 { faceDown := true }) (auras := [.exempt { owned := true, immune := { kinds := [.trap] } }]) }

/-- 极炎舞-「辰斗」（Ultimate Fire Formation - Sinto）· 反击陷阱 · 密码 55538156

这个卡名的卡在1回合只能发动1张。
①：自己场上有「炎星」怪兽以及「炎舞」魔法·陷阱卡存在，魔法·陷阱卡发动时才能发动。那个发动无效并破坏。

When a Spell/Trap Card is activated, while you control a "Fire Fist" monster and a "Fire Formation" Spell/Trap: Negate the activation, and if you do, destroy that card. You can only activate 1 "Ultimate Fire Formation - Sinto" per turn. -/
def ultimateFireFormationSinto : Card :=
  { name := "极炎舞-「辰斗」", kind := .trap .counter (.chaining { card := some { sort := .any } }) (.negateActivation false), series := ["Fire Formation"], once := true, ifControl := [{ filter := { series := some "Fire Fist" } }, { filter := { series := some "Fire Formation", sort := .spellTrap } }] }

/-- 天下统一（Unification）· 永续陷阱 · 密码 95352218 · 抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来

双方的准备阶段时，回合玩家从自己场上的怪兽的等级之内选1个，持有那个等级以外的等级的自己场上表侧表示存在的怪兽全部送去墓地。

Once per turn, during each player's Standby Phase: The turn player declares a Level from among the face-up monsters they control, then sends all face-up monsters they control with a different Level to the Graveyard. -/
def unification : Card :=
  { name := "天下统一", kind := .trap .continuous .free .nothing }

/-- 吸血鬼觉醒（Vampire Awakening）· 通常陷阱 · 密码 31189536

这个卡名的卡在1回合只能发动1张。
①：从卡组把1只「吸血鬼」怪兽特殊召唤。这个效果特殊召唤的怪兽在这个回合的结束阶段破坏。

Special Summon 1 "Vampire" monster from your Deck, but destroy it during the End Phase of this turn. You can only activate 1 "Vampire Awakening" per turn. -/
def vampireAwakening : Card :=
  { name := "吸血鬼觉醒", kind := .trap .normal .free (.summonCard .deck { series := some "Vampire" } none), series := ["Vampire"], once := true }

/-- 光之放逐（Vanquishing Light）· 反击陷阱 · 密码 32233746

把自己场上存在的1只名字带有「光道」的怪兽解放发动。怪兽的召唤·反转召唤·特殊召唤无效并破坏。

When a monster(s) would be Summoned: Tribute 1 "Lightsworn" monster; negate the Summon, and if you do, destroy that monster(s). -/
def vanquishingLight : Card :=
  { name := "光之放逐", kind := .trap .counter (.summoning {}) (.negateSummon {} .destroy) (cost := .tribute 1 { series := some "Lightsworn", faceDown := true }) }

/-- 和睦的使者（Waboku）· 通常陷阱 · 密码 12607053

①：这个回合，自己怪兽不会被战斗破坏，自己受到的战斗伤害变成0。

You take no battle damage this turn. Your monsters cannot be destroyed by battle this turn. -/
def waboku : Card :=
  { name := "和睦的使者", kind := .trap .normal .free .waboku }

/-- 分断之壁（Wall of Disruption）· 通常陷阱 · 密码 58169731

①：对方怪兽的攻击宣言时才能发动。对方场上的全部攻击表示怪兽的攻击力下降对方场上的怪兽数量×800。

When an opponent's monster declares an attack: All Attack Position monsters your opponent currently controls lose 800 ATK for each monster they control. -/
def wallOfDisruption : Card :=
  { name := "分断之壁", kind := .trap .normal (.attack false) (.weaken 800 true (some { opp := true, need := false })) }

/-- 电气抵消（Wattcancel）· 反击陷阱 · 密码 56993276

从手卡丢弃1只名字带有「电气」的怪兽发动。对方怪兽的召唤·特殊召唤无效并破坏。

When your opponent would Normal or Special Summon a monster(s): Discard 1 "Watt" monster; negate the Summon, and if you do, destroy that monster(s). -/
def wattcancel : Card :=
  { name := "电气抵消", kind := .trap .counter (.summoning { flip := false, opp := true }) (.negateSummon {} .destroy) (cost := .discard 1 { series := some "Watt" }), series := ["Watt"] }

/-- 电气看守（Wattkeeper）· 通常陷阱 · 密码 32061744

选择自己墓地存在的1只4星以下的名字带有「电气」的怪兽发动。选择的怪兽从墓地特殊召唤。这个效果特殊召唤的怪兽在这个回合的结束阶段时破坏。

Select 1 Level 4 or lower "Watt" monster in your Graveyard. Special Summon that monster from the Graveyard. Destroy it during the End Phase. -/
def wattkeeper : Card :=
  { name := "电气看守", kind := .trap .normal .free (.reborn true { series := some "Watt", maxLevel := 4 }), series := ["Watt"] }

/-- 地磅计量（Weighbridge）· 通常陷阱 · 密码 39103226

①：对方场上的怪兽数量比自己场上的怪兽多2只以上的场合才能发动。对方直到自身场上的怪兽变成1只为止必须送去墓地。

If your opponent controls 2 or more monsters than you do: Your opponent must send monsters they control to the GY so they only control 1 monster. -/
def weighbridge : Card :=
  { name := "地磅计量", kind := .trap .normal .free (.foeKeep 2) }

/-- 万能地雷 阔剑式（Widespread Ruin）· 通常陷阱 · 密码 77754944

①：对方怪兽的攻击宣言时才能发动。对方场上的表侧攻击表示怪兽之内攻击力最高的1只怪兽破坏。

When an opponent's monster declares an attack: Destroy the 1 Attack Position monster your opponent controls with the highest ATK (your choice, if tied). -/
def widespreadRuin : Card :=
  { name := "万能地雷 阔剑式", kind := .trap .normal (.attack false) (.destroyTop { atkPos := true }) }

/-- 伊塔库亚的暴风（Windstorm of Etaqua）· 通常陷阱 · 密码 59744639

①：对方场上的全部表侧表示怪兽的表示形式变更。

Change the battle positions of all face-up monsters your opponent controls. -/
def windstormOfEtaqua : Card :=
  { name := "伊塔库亚的暴风", kind := .trap .normal .free (.positions false true { atk := true, dfn := true }) }

/-- 创星改归（World Reassembly）· 通常陷阱 · 密码 42172465

这个卡名的卡在1回合只能发动1张。
①：从手卡·卡组把1只「星遗物」怪兽特殊召唤。这个效果特殊召唤的怪兽在下个回合的结束阶段破坏。

Special Summon 1 "World Legacy" monster from your hand or Deck, but destroy it during the End Phase of the next turn. You can only activate 1 "World Reassembly" per turn. -/
def worldReassembly : Card :=
  { name := "创星改归", kind := .trap .normal .free (.summonCard .handOrDeck { series := some "World Legacy" } none), once := true }

/-- 心镇壶（Xing Zhen Hu）· 永续陷阱 · 密码 76515293

以场上2张里侧表示的魔法·陷阱卡为对象才能把这张卡发动。
①：只要这张卡在魔法与陷阱区域存在，作为对象的魔法·陷阱卡不能发动。

Activate by selecting 2 Set Spell or Trap Cards on the field. The selected Spell or Trap Cards cannot be activated. -/
def xingZhenHu : Card :=
  { name := "心镇壶", kind := .trap .continuous .free (.jam [{ monsters := false, faceUp := false }, { monsters := false, faceUp := false }] true) }

/-- 心镇壶的复制品（Xing Zhen Hu Replica）· 永续陷阱 · 密码 40736921

选择场上盖放的1张魔法·陷阱卡发动。只要这张卡在场上存在，选择的卡不能发动。不能对应这张卡的发动把魔法·陷阱·效果怪兽的效果发动。

Select 1 Set Spell/Trap Card on the field. It cannot be activated. Cards and effects cannot be activated in response to this card's activation. -/
def xingZhenHuReplica : Card :=
  { name := "心镇壶的复制品", kind := .trap .continuous .free (.jam [{ monsters := false, faceUp := false }] true), keepsTarget := true, limit := { mine := { spells := true, traps := true, quickPlays := true, counters := true, monsters := true, spellFx := true }, opp := { spells := true, traps := true, quickPlays := true, counters := true, monsters := true, spellFx := true } } }

/-- 超量逆转（Xyz Reversal）· 通常陷阱 · 密码 66604523

选择对方场上1只超量怪兽和自己场上1只超量怪兽才能发动。选择的怪兽的控制权交换。

Target 1 face-up Xyz Monster your opponent controls and 1 face-up Xyz Monster you control; switch control of both monsters. -/
def xyzReversal : Card :=
  { name := "超量逆转", kind := .trap .normal .free (.swap { type := some .xyz } { type := some .xyz }), series := ["Xyz"] }

/-- 超量遮护罩（Xyz Veil）· 永续陷阱 · 密码 96457619

只要这张卡在场上存在，双方玩家不能把场上表侧表示存在的持有超量素材的超量怪兽作为卡的效果的对象。

Face-up Xyz Monsters with Xyz Material cannot be targeted by card effects. -/
def xyzVeil : Card :=
  { name := "超量遮护罩", kind := .trap .continuous .free .nothing (auras := [.ward { mats := true } { target := true }]), series := ["Xyz"] }

/-- 重力解除（Zero Gravity）· 通常陷阱 · 密码 83133491

①：场上的全部表侧表示怪兽的表示形式变更。

Change the battle positions of all face-up monsters on the field. -/
def zeroGravity : Card :=
  { name := "重力解除", kind := .trap .normal .free (.positions true true { atk := true, dfn := true }) }

/-- 这个文件里的全部怪兽（主卡组） -/
def monsters : List Card := [
  c30000YearWhiteTurtle,
  c7ColoredFish,
  aTeamTrapDisposalUnit,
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
  amazonessScouts,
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
  armedDragonLV3,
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
  bowganian,
  brainCrusher,
  braveScizzar,
  briseTheLightningLampreyerOfLukunas,
  bunilla,
  burglar,
  candleOfFate,
  celticGuardian,
  ceremonialBell,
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
  cureMermaid,
  curseOfDragon,
  curtainOfTheDarkOnes,
  cyberArchfiend,
  cyberCommander,
  cyberFalcon,
  cyberSoldier,
  cyberSoldierOfDarkworld,
  cyberTechAlligator,
  cycroid,
  dHuman,
  dDTrainer,
  dancingElf,
  dancingFairy,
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
  destinyHEROCaptainTenacious,
  destinyHEROFearMonger,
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
  doomcaliberKnight,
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
  dwarfStarDragonPlaneter,
  earthboundSpirit,
  ebonMagicianCurran,
  eldeen,
  elementalHEROAvian,
  elementalHEROBurstinatrix,
  elementalHEROClayman,
  elementalHERONeos,
  elementalHEROOcean,
  elementalHEROSparkman,
  elementalHEROWoodsman,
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
  fireOpalHead,
  fireReaper,
  firegrass,
  firewingPegasus,
  fireyarou,
  flameCerebrus,
  flameChampion,
  flameDancer,
  flameManipulator,
  flameTiger,
  flameViper,
  flamvellGuard,
  flashKnight,
  flyingFish,
  flyingKamakiri2,
  flyingPenguin,
  flyingSaucerMuusiki,
  frenziedPanda,
  frontlineObserver,
  frostosaurus,
  fungiOfTheMusk,
  gadgetSoldier,
  gagagigo,
  gaiaTheFierceKnight,
  galaxySerpent,
  gallugalludTheEndlessEnigma,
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
  generalGantalaOfTheIceBarrier,
  genexController,
  genexNeutron,
  genin,
  gernia,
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
  goldenLadybug,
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
  jurracDino,
  kabazauls,
  kagemushaOfTheBlueFlame,
  kageningen,
  kairyuShin,
  kamakiriman,
  kananTheSwordmistress,
  kanikabuto,
  kappaAvenger,
  kattapillar,
  kazejin,
  keyMace,
  keyMace2,
  killerNeedle,
  kingFog,
  kingOfYamimakai,
  koakiMeiruGravirose,
  koakiMeiruGuardian,
  kojikocy,
  korogashi,
  koumoriDragon,
  kozaky,
  krokodilus,
  kumootoko,
  kurama,
  kuribandit,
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
  legendaryFiend,
  leoWizard,
  leogun,
  leotron,
  lesserDragon,
  lightBringerLucifer,
  lightningConger,
  liquidBeast,
  lisark,
  littleD,
  littleWinguard,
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
  maliceAscendant,
  maliceDollOfDemise,
  mammothGraveyard,
  manEater,
  manEatingPlant,
  manEatingTreasureChest,
  mandragon,
  manticoreOfDarkness,
  maryokutai,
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
  mimirOfTheNordicAscendant,
  mindOnAir,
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
  neoFlamvellGaruda,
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
  patrolRobo,
  peacock,
  pendulumMachine,
  peopleRunningAbout,
  performapalWhipSnake,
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
  predaplantCordyceps,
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
  samsaraLotus,
  sandStone,
  sangaOfTheThunder,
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
  spawnAlligator,
  spherousLady,
  spikeSeadra,
  spikebot,
  spikedSnail,
  spiralSerpent,
  spiritOfTheBooks,
  spiritOfTheBreeze,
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
  suijin,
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
  theAgentOfWisdomMercury,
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
  theWickedWormBeast,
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
  tripleStarTrion,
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
  whiteMagicianPikeru,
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
  xXSaberDarksoul,
  yaibaRobo,
  yamadron,
  yamatanoDragonScroll,
  yaranzo,
  yashinoki,
  yormungarde,
  zanki,
  zarigun,
  zeroGardna,
  zoa,
  zombino,
  zureKnightOfDarkWorld,
  allyOfJusticeUnlimiter,
  amazonessArcher,
  antiAircraftFlower,
  aquaactressArowana,
  aquaactressGuppy,
  aquaactressTetra,
  armoredBee,
  ayeIron,
  blackDragonsChick,
  blackwingHurricaneTheTornado,
  cannonSoldier,
  cannonSoldierMK2,
  cardEjector,
  catapultTurtle,
  chachakaArcher,
  chironTheMage,
  chronomalyCabreraTrebuchet,
  cyberGymnast,
  cyberneticMagician,
  deepSweeper,
  destinyHERODunker,
  dragonicWarrior,
  dreadscytheHarvester,
  evilswarmKetos,
  evilswarmOlantern,
  exiledForce,
  fiendishEngine,
  flamvellArcher,
  gearGolemTheMovingFortress,
  genexAllySolid,
  genexDoctor,
  goldenFlyingFish,
  gravekeepersCannonholder,
  gravekeepersDescendant,
  grayWing,
  ironChainBlaster,
  kaibaman,
  karateMan,
  lonefireBlossom,
  manThroTro,
  moaiInterceptorCannons,
  mozartaTheMelodiousMaestra,
  neoSpacianAirHummingbird,
  phoenixianSeed,
  photonChargeman,
  photonLizard,
  plagueWolf,
  planetPathfinder,
  possessedDarkSoul,
  powerInjector,
  psychicJumper,
  reezeWhirlwindOfGusto,
  reptilianneMedusa,
  samuraiSwordBaron,
  sergeantElectro,
  shadowpriestessOfOhm,
  speedroidPachingoKart,
  strategistOfTheIceBarrier,
  superConductorTyranno,
  theCreatorIncarnate,
  threeEyedGhost,
  wingedMinion,
  c4StarredLadybugOfDoom,
  achachaArcher,
  alienAmmonite,
  allyOfJusticeCoreDestroyer,
  allyOfJusticeEnemyCatcher,
  allyOfJusticeUnknownCrusher,
  amazonessSage,
  apeFighter,
  arcaneApprentice,
  armageddonKnight,
  armedDragonTheArmoredDragon,
  armoroid,
  arnisTheEmpoweredWarrior,
  arsenalSummoner,
  assaultDog,
  attackGainer,
  aussaTheEarthCharmer,
  babyRaccoonTantan,
  babycerasaurus,
  battlinBoxerRabbitPuncher,
  berfomet,
  bicornReem,
  bicular,
  birdface,
  blackSalvo,
  blackwingJinTheRainShadow,
  blackwingShuraTheBlueFlame,
  blizzedDefenderOfTheIceBarrier,
  bloodSucker,
  blueDragonSummoner,
  botanicalGirl,
  brohunder,
  caiusTheShadowMonarch,
  chainResonator,
  chainsawInsect,
  changerSynchron,
  chaosEndMaster,
  constellarAcubens,
  constellarAldebaran,
  constellarAlgiedi,
  constellarAlrescha,
  constellarSheratan,
  constellarVirgo,
  constellarZubeneschamali,
  copycat,
  craneCrane,
  creepyConey,
  cyberPrima,
  dBoyz,
  dDAssailant,
  dDGuide,
  dDWarrior,
  dDWarriorLady,
  danipon,
  darkJeroid,
  darkMimicLV1,
  darkScorpionBurglars,
  darklordUkoback,
  darkseaFloat,
  darkseaRescue,
  daybreaker,
  deepSeaDiva,
  deepseaMacrotrema,
  desKoala,
  desmanianDevil,
  destructionCyclone,
  dharcTheDarkCharmer,
  divineKnightIshzark,
  donTurtle,
  doomdogOcthros,
  draconnet,
  dragonManipulator,
  dragunityTribus,
  dreadDragon,
  dummyGolem,
  dustKnight,
  electricSnake,
  eriaTheWaterCharmer,
  evoltileNajasho,
  evoltileOdonto,
  evoltileWestlo,
  firestormProminence,
  flamvellFiend,
  flamvellFiredog,
  flamvellGrunika,
  fleurSynchron,
  flyingKamakiri1,
  fossilTusker,
  ganbaraLancer,
  gemArmadillo,
  gemTurtle,
  genexArmy,
  genexBlastfan,
  genexSearcher,
  getsuFuhma,
  giantGerm,
  giantRat,
  gimmickPuppetHumptyDumpty,
  gimmickPuppetScissorArms,
  gishkiAbyss,
  gishkiAriel,
  gishkiBeast,
  gokipon,
  granmargTheRockMonarch,
  graveSquirmer,
  gravekeepersCurse,
  gravekeepersSpy,
  graviticOrb,
  greenGadget,
  greenTurtleSummoner,
  grenTacticianOfDarkWorld,
  guardianAngelJoan,
  guerillaKite,
  guidingLight,
  gustoCodor,
  gustoGulldo,
  gustoSquirro,
  heraldicBeastBasilisk,
  heroKid,
  hiitaTheFireCharmer,
  howlingInsect,
  hydrogeddon,
  hydrotortoiseTheEmpoweredWarrior,
  hyena,
  hyperSynchron,
  hyperAncientSharkMegalodon,
  invaderOfTheThrone,
  ipiria,
  ironBlacksmithKotetsu,
  jowlsOfDarkDemise,
  junkSynchron,
  kA2DesScissors,
  kahkkiGuerillaOfDarkWorld,
  kangarooChamp,
  karakuriSpider,
  keyMouse,
  kingsKnight,
  ladyDebug,
  lavalForestSprite,
  lockCat,
  lynaTheLightCharmer,
  machinaDefender,
  machinaSoldier,
  magnaDrago,
  magneticMosquito,
  majesticMechSenku,
  malicevorousKnife,
  manEaterBug,
  maskedDragon,
  maskedSorcerer,
  mermailAbysslinde,
  millenniumScorpion,
  minar,
  mineGolem,
  mobiusTheFrostMonarch,
  moonlitPapillon,
  morphingJar,
  motherGrizzly,
  motivatingCaptain,
  mysticPotato,
  mysticSwordsmanLV2,
  mysticTomato,
  nanobreaker,
  naturiaCliff,
  naturiaPumpkin,
  necroFleur,
  needleBurrower,
  needleWorm,
  newdoria,
  nightsEndSorcerer,
  nimbleBeaver,
  nimbleMomonga,
  ninjaGrandmasterSasuke,
  nitroSynchron,
  oddEyesDragon,
  oldVindictiveMagician,
  performapalFriendonkey,
  petiteranodon,
  phantomMagician,
  photonCaesar,
  photonWyvern,
  poisonMummy,
  pokiDraco,
  princessOfTsurugi,
  psychicAce,
  psychicEmperor,
  pyramidTurtle,
  quickSpanKnight,
  rGenexCrusher,
  rGenexMagma,
  rGenexOverseer,
  rGenexTurbo,
  radiantSpirit,
  rafflesiaSeduction,
  ragingEarth,
  raiMei,
  razorLizard,
  redGadget,
  redSparrowSummoner,
  reptilianneViper,
  roseWarriorOfRevenge,
  royalKnight,
  ryuKokki,
  ryuKishinClown,
  sacredCrane,
  sageOfSilence,
  sageOfStillness,
  sangan,
  sasukeSamurai,
  satellarknightAlsahm,
  satellarknightDeneb,
  satellarknightRigel,
  satellarknightUnukalhai,
  satellarknightVega,
  scarrScoutOfDarkWorld,
  shadowTamer,
  shiensFootsoldier,
  shiningAngel,
  silentAbyss,
  sinisterSprocket,
  skelengel,
  skullKnight2,
  snifferDragon,
  snowmanEater,
  sonicBird,
  sonicJammer,
  speedroidDoubleYoyo,
  spellbookMagicianOfProphecy,
  starSeraphScout,
  steelswarmCaller,
  stygianSecurity,
  sunnyPixie,
  svartalfOfTheNordicAlfar,
  synchroFusionist,
  synchronExplorer,
  tGJetFalcon,
  terratigerTheEmpoweredWarrior,
  testApe,
  teva,
  theBistroButcher,
  theFabledCatsith,
  thousandNeedles,
  threeThousandNeedles,
  tigerDragon,
  tinGoldfish,
  tricular,
  tridentWarrior,
  troopDragon,
  twoThousandNeedles,
  uFOTurtle,
  uFOroid,
  ultimateBaseballHomerunKing,
  umbralSoul,
  unmaskedDragon,
  vampireHunter,
  vampiricKoala,
  vampiricOrchis,
  violetWitch,
  vylonCube,
  warriorLadyOfTheWasteland,
  wattbetta,
  whirlwindWeasel,
  whiteNinja,
  widgetKid,
  windUpHoneybee,
  wingedKuriboh,
  witchOfTheBlackForest,
  wormApocalypse,
  wormBarses,
  wormCartaros,
  wormDimikles,
  wynnTheWindCharmer,
  xXSaberEmmersblade,
  yellowGadget,
  yosenjuMagat,
  zaborgTheThunderMonarch,
  zubabaKnight,
  desLacooda,
  humptyGrumpty,
  jurracTyrannus,
  medusaWorm,
  stealthBird,
  swarmOfLocusts,
  swarmOfScarabs,
  allyOfJusticeCycleReader,
  assaultBeast,
  barrierResonator,
  dDCrow,
  destroyersaurus,
  electricVirus,
  flamvellBaby,
  garbageOgre,
  gravekeepersCommandant,
  hanewata,
  hecatrice,
  heroicChallengerSwordshield,
  kuriboh,
  marionetteMite,
  puppetPlant,
  redGardna,
  swiftScarecrow,
  warriorOfAtlantis,
  alLumiraj,
  allyOfJusticeGaradholg,
  allyOfJusticeQuarantine,
  allyOfJusticeRudra,
  alpacaribouMysticalBeastOfTheForest,
  altergeistFifinellag,
  amazonessFighter,
  amazonessPaladin,
  amazonessQueen,
  ancientGear,
  ancientGearGolem,
  ancientGearSoldier,
  aquaSpirit,
  atlanteanAttackSquad,
  axeDragonute,
  backupSecretary,
  barrierStatueOfTheAbyss,
  barrierStatueOfTheDrought,
  barrierStatueOfTheHeavens,
  barrierStatueOfTheInferno,
  barrierStatueOfTheStormwinds,
  barrierStatueOfTheTorrent,
  batterymanAA,
  batterymanC,
  beelzeFrog,
  belialMarquisOfDarkness,
  bigTuskedMammoth,
  bitelon,
  blackVeloci,
  blackwingBoraTheSpear,
  bladefly,
  blindlyLoyalGoblin,
  blizzardPrincess,
  bootUpSoldierDreadDynamo,
  botanicalLion,
  bujingiFox,
  bujingiWarg,
  bujingiWolf,
  busterBlader,
  caligoClawCrow,
  cannonballSpearShellfish,
  chaosNecromancer,
  chronomalyMayanMachine,
  chronomalyMoai,
  comboFighter,
  comboMaster,
  commandKnight,
  commanderGottomsSwordmaster,
  comradeSwordsmanOfLandstar,
  creepingDoomManta,
  cyberDragon,
  cyberShark,
  cyberTutu,
  cyberneticCyclopean,
  darkDriceratops,
  darkEffigy,
  darkMagicianGirl,
  darkResonator,
  darknessDestroyer,
  dashWarrior,
  deepseaWarrior,
  depthShark,
  desWombat,
  dewdarkOfTheIceBarrier,
  dianaTheLightSpirit,
  differentDimensionDragon,
  dodgerDragon,
  dododoBot,
  doubleCoston,
  drillago,
  dwellerInTheDepths,
  eagleEye,
  earthArmorNinja,
  earthEffigy,
  elderOfTheSixSamurai,
  elementalHEROBladedge,
  elementalHEROHeat,
  elementalHEROWildheart,
  enragedMukaMuka,
  etoileCyber,
  evilHEROInfernalProdigy,
  evilHEROMaliciousEdge,
  evilswarmMandragora,
  fabledUrustos,
  fairyKingTruesdale,
  flameRuler,
  flamvellMagician,
  flashAssailant,
  fortressWarrior,
  fortuneLadyEarth,
  fusilierDragonTheDualModeBeast,
  gagagaClerk,
  garudaTheWindSpirit,
  geminiSummoner,
  genexAllyPowercell,
  genexFurnace,
  genexTurbine,
  ghostShip,
  goblinAttackForce,
  goblinEliteAttackForce,
  gogogoGolem,
  goldenHomunculus,
  golemDragon,
  gragonithLightswornDragon,
  grassPhantom,
  gravekeepersHeretic,
  gravekeepersSpearSoldier,
  grenMajuDaEiza,
  gyroid,
  hackWorm,
  handHoldingGenie,
  harpiesPetDragon,
  hayabusaKnight,
  heliosThePrimordialSun,
  heliosDuoMegistus,
  heraldicBeastEale,
  horusTheBlackFlameDragonLV4,
  horusTheBlackFlameDragonLV6,
  horusServant,
  hoshiningen,
  hundredFootedHorror,
  inabaWhiteRabbit,
  infernityArcher,
  infernityBeast,
  infernityGuardian,
  insectSoldiersOfTheSky,
  interceptomato,
  invaderOfDarkness,
  invasionOfFlames,
  jainLightswornPaladin,
  jawsman,
  jesterLord,
  jinzo,
  jinzo7,
  junkForward,
  junkServant,
  jurracProtops,
  kaiserSeaHorse,
  koakiMeiruDrago,
  koakiMeiruValafar,
  lancerDragonute,
  lancerLindwurm,
  lavaBattleguard,
  lavalBurner,
  lavalCoatl,
  leafplacePlaice,
  leghul,
  leotaur,
  lightEffigy,
  littleChimera,
  lostGuardian,
  luminousSoldier,
  lunaTheDarkSpirit,
  machineKing,
  machineKingPrototype,
  madSwordBeast,
  magiciansValkyria,
  mahaVailo,
  majesticMechGoryu,
  majesticMechOhka,
  masterMonk,
  matazaTheZapper,
  mechanicalHound,
  mermaidKnight,
  mermailAbysslung,
  mezuki,
  milusRadiant,
  mimimic,
  mirageDragon,
  mistArchfiend,
  monkFighter,
  mudora,
  mukaMuka,
  mysticLamp,
  mythicWaterDragon,
  naturiaBambooShoot,
  naturiaDragonfly,
  necroDefender,
  neoFlamvellSabre,
  neoSpacianFlareScarab,
  nightExpressKnight,
  nightmareHorse,
  nobleKnightGawayn,
  numenEratTestudo,
  obnoxiousCelticGuard,
  ooguchi,
  papaCorn,
  parasiticTicky,
  parsecTheInterstellarDragon,
  penumbralSoldierLady,
  perfectMachineKing,
  performapalRevueDancer,
  phantomBeastThunderPegasus,
  phantomBeastWildHorn,
  phoenixBeastGairuda,
  photonCircle,
  photonCrusher,
  pilgrimOfTheIceBarrier,
  pitchBlackWarwolf,
  powerInvader,
  poweredTuner,
  pyrotechMechShiryu,
  queenAngelOfRoses,
  queensDouble,
  rageOfTheDeepSea,
  rainbowFlower,
  reEX,
  rebornZombie,
  redEyesDarknessDragon,
  rocketJumper,
  roseWitch,
  saberBeetle,
  sacredSpiritOfTheIceBarrier,
  schwarzschildLimitDragon,
  secretGuardsOfTheIceBarrier,
  servantOfCatabolism,
  shadowGhoul,
  shadowslayer,
  sharkraken,
  shieldWing,
  shireLightswornSpirit,
  sonicChick,
  spearDragon,
  spearfishSoldier,
  spellStriker,
  spinedGillman,
  spiritOfFlames,
  starBoy,
  steamroid,
  steelswarmGenome,
  submarineFrog,
  susaSoldier,
  swampBattleguard,
  swiftGaiaTheFierceKnight,
  tacticalEspionageExpert,
  talayaPrincessOfCherryBlossoms,
  tardyOrc,
  tenkabitoShien,
  tenshin,
  testudoEratNumen,
  theAccumulator,
  theCalculator,
  theCalibrator,
  theFiendMegacyber,
  theLadyInWight,
  thePhantomKnightsOfSilentBoots,
  theRockSpirit,
  theTricky,
  theTrojanHorse,
  theWhiteStoneOfAncients,
  thebanNightmare,
  thousandEyesJellyfish,
  topRunner,
  torpedoFish,
  trapEater,
  troposphere,
  twinheadedBeast,
  tyrannoInfinity,
  ultimateInsectLV1,
  unshavenAngler,
  vanitysFiend,
  vanitysRuler,
  viceDragon,
  vylonCharger,
  whirlwindProdigy,
  windEffigy,
  witchsApprentice,
  wodanTheResidentOfTheForest,
  arcaneArcherOfTheForest,
  armedDragonLV10,
  birdOfParadiseLost,
  chaosSorcerer,
  craniumFish,
  darklordDesire,
  darklordZerato,
  desertTwister,
  enishiShiensChancellor,
  frostAndFlameDragon,
  gearspringSpirit,
  hazyFlameHyppogrif,
  launcherCommander,
  mechaSeaDragonPlesion,
  naturiaFruitfly,
  piercingMoray,
  substitoad,
  ultimateBaseballKid,
  wormKing,
  airknightParshath,
  aratama,
  battlinBoxerHeadgeared,
  blackDragonCollapserpent,
  blackwingBlizzardTheFarNorth,
  blackwingOroshiTheSquall,
  blockSpider,
  cyberseWhiteHat,
  darkDustSpirit,
  deskbot002,
  doomDozer,
  drillBarnacle,
  endlessDecay,
  fenghuang,
  fortuneLadyWater,
  fushiNoTori,
  gigantes,
  greatLongNose,
  hazyFlameCerbereus,
  hinoKaguTsuchi,
  holdingLegs,
  inferno,
  jadeKnight,
  legendarySixSamuraiKageki,
  maharaghi,
  majespecterCrowYata,
  majespecterRaccoonBunbuku,
  maraudingCaptain,
  marshmallon,
  meklordArmyOfGranel,
  meklordArmyOfSkiel,
  mysticSwordsmanLV4,
  otohime,
  photonSabreTiger,
  prickleFairy,
  ragingFlameSprite,
  soloTheMelodiousSongstress,
  speedroidHorseStilts,
  speedroidTerrortop,
  toyKnight,
  twilightRoseKnight,
  valkyrieDritte,
  wattcobra,
  wattgiraffe,
  wattmole,
  whiteDragonWyverburster,
  xXSaberGarsem,
  yamataDragon,
  yamatoNoKami,
  yataGarasu,
  zombyraTheDark,
  blackLusterSoldier5405694,
  chakra,
  crabTurtle,
  dokurorider,
  fiendsMirror,
  fortressWhale,
  garmaSword,
  hungryBurger,
  javelinBeetle,
  magicianOfBlackChaos,
  performanceOfSword,
  skullGuardian,
  superWarLion,
  theMaskedBeast,
  zeraTheMant]

/-- 这个文件里的全部额外卡组的怪兽 -/
def extraMonsters : List Card := [
  allvainTheEssenceOfVanity,
  aquaDragon,
  barox,
  bickuribox,
  blueEyesUltimateDragon,
  bracchioRaidus,
  charubinTheFireKnight,
  crimsonSunbird,
  cyberEndDragon,
  cyberTwinDragon,
  d3SFrog,
  darkFlareKnight,
  darkfireDragon,
  deepseaShark,
  dragonMasterKnight,
  dragonessTheWickedKnight,
  elementalHEROEscuridao,
  elementalHEROFlameWingman,
  elementalHEROGaia,
  elementalHEROGreatTornado,
  elementalHEROInferno,
  elementalHEROMariner,
  elementalHEROMudballman,
  elementalHERONovaMaster,
  elementalHEROPhoenixEnforcer,
  elementalHEROPlasmaVice,
  elementalHEROShiningFlareWingman,
  elementalHEROShiningPhoenixEnforcer,
  elementalHEROSteamHealer,
  elementalHEROWildWingman,
  empressJudge,
  flameGhost,
  flameSwordsman,
  flowerWolf,
  fusionist,
  gaiaTheDragonChampion,
  gemKnightAmethyst,
  gemKnightCitrine,
  gemKnightPrismaura,
  gemKnightZirconia,
  giltiaTheDKnight,
  greatMammothOfGoldfine,
  humanoidWormDrake,
  invokedMagellanica,
  kaiserDragon,
  kaminariAttack,
  kamionwizard,
  karbonalaWarrior,
  kingDragun,
  koaloKoala,
  kwagarHercules,
  labyrinthTank,
  manEatingBlackShark,
  marineBeast,
  masterOfOz,
  mavelus,
  metalDragon,
  metalfoesAdamante,
  metalfoesCrimsonite,
  meteorBlackDragon,
  musicianKing,
  mysticalSand,
  panzerDragon,
  pragtical,
  punishedEagle,
  rabidHorseman,
  rareFish,
  roaringOceanSnake,
  roseSpectreOfDunn,
  sanwitch,
  skelgon,
  skullKnight,
  skullbird,
  soulHunter,
  stJoan,
  steamGyroid,
  superVehicroidJumboDrill,
  thousandDragon,
  twinHeadedThunderDragon,
  vermillionSparrow,
  warriorOfTradition,
  zombieWarrior,
  allyOfJusticeCatastor,
  allyOfJusticeLightGazer,
  archfiendZombieSkull,
  armadesKeeperOfBoundaries,
  blackwingArmedWing,
  celestialWolfLordBlueSirius,
  daigustoEguls,
  daigustoFalcos,
  darkEndDragon,
  fabledRagin,
  fabledValkyrus,
  flamvellUruquizas,
  fortuneLadyEvery,
  gaiaKnightTheForceOfEarth,
  hTSPsyhemuth,
  junkArcher,
  junkWarrior,
  jurracGiganoto,
  karakuriShogunMdl00Burei,
  leoTheKeeperOfTheSacredTree,
  magicalAndroid,
  mightyWarrior,
  mistBirdClausolas,
  naturiaLeodrake,
  odinFatherOfTheAesir,
  orientDragon,
  poweredInzektron,
  puralisThePurplePyrotile,
  scarredWarrior,
  scrapArchfiend,
  vortexTheWhirlwind,
  vylonDelta,
  xSaberWayne,
  xXSaberHyunlei,
  adreusKeeperOfArmageddon,
  alchemicMagician,
  catShark,
  constellarHyades,
  constellarOmega,
  darkRebellionXyzDragon,
  divineDragonKnightFelgrand,
  evilswarmThanatos,
  fairyCheerGirl,
  fairyKingAlbverdich,
  gagagigoTheRisen,
  gauntletLauncher,
  gemKnightPearl,
  giantSoldierOfSteel,
  heroicChampionExcalibur,
  icePrincessZereort,
  kikinagashiFucho,
  kingOfTheFeralImps,
  mXSaberInvoker,
  mechquippedAngineer,
  noritoTheMoralLeader,
  number11BigEye,
  number12CrimsonShadowArmorNinja,
  number17LeviathanDragon,
  number20GigaBrilliant,
  number34TerrorByte,
  number50BlackshipOfCorn,
  number81SuperdreadnoughtRailCannonSuperDora,
  number94Crystalzero,
  pilgrimReaper,
  shadowOfTheSixSamuraiShien,
  superdimensionalRobotGalaxyDestroyer,
  superdreadnoughtRailCannonGustavMax,
  thunderEndDragon,
  tornadoDragon,
  gaiaSaberTheLightningShadow,
  lANphorhynchus,
  trafficGhost]

/-- 这个文件里的全部魔法卡 -/
def spells : List Card := [
  aCellBreedingDevice,
  c1stMovementSolo,
  accellight,
  acidRain,
  acidicDownpour,
  advanceDraw,
  advanceForce,
  amazonessFightingSpirit,
  ancientGearTank,
  ancientGearWorkshop,
  ancientLeaf,
  ancientRules,
  aquaJet,
  armedDragonFlash,
  backUpRider,
  banishmentOfTheDarklords,
  bannerOfCourage,
  barkionsBark,
  beastFangs,
  beastlyMirrorRitual,
  blackLusterRitual,
  blackMagicRitual,
  blackPendant,
  blackWingedStrafe,
  blockAttack,
  blueMedicine,
  blusteringWinds,
  bonfire,
  bookOfMoon,
  bookOfSecretArts,
  bookOfTaiyou,
  brainControl,
  breathOfAcclamation,
  breathOfLight,
  brokenBambooSword,
  burdenOfTheMighty,
  burningSpear,
  cardDestruction,
  cardRotator,
  cardTrader,
  cardOfDemise,
  cardsForBlackFeathers,
  changeOfHeart,
  chaosSeed,
  chargeOfTheLightBrigade,
  chorusOfSanctuary,
  chronomalyPyramidEyeTablet,
  chthonianAlliance,
  cloudianSquall,
  coldFeet,
  commencementDance,
  contractWithTheAbyss,
  cosmicCyclone,
  creatureSeizure,
  creatureSwap,
  creepingDarkness,
  crusadiaPower,
  crystolicPotential,
  cunningOfTheSixSamurai,
  curseOfTheMaskedBeast,
  cyberShield,
  cynetCrosswipe,
  cynetMining,
  dDRDifferentDimensionReincarnation,
  darkBurningAttack,
  darkBurningMagic,
  darkCity,
  darkCore,
  darkEnergy,
  darkHole,
  darkMagicAttack,
  darkMagicVeil,
  darkMambele,
  darkRulerNoMore,
  darkWorldDealings,
  darkWorldGrimoire,
  darknessApproaches,
  deepSeaAria,
  desCroaking,
  destinyDraw,
  dianKetoTheCureMaster,
  dinomicPowerload,
  doubleCyclone,
  dragonTreasure,
  dragonicTactics,
  dustBarrier,
  eEmergencyCall,
  earthChant,
  earthboundWhirlwind,
  earthquake,
  edgeOfTheRing,
  elShaddollFusion,
  electroWhip,
  elfsLight,
  emblemOfDragonDestroyer,
  emergencyProvisions,
  emergencyTeleport,
  eradicatingAerosol,
  eternalDrought,
  evoDiversity,
  exileOfTheWicked,
  fairyMeteorCrush,
  fakeHero,
  finalBringerOfTheEndTimes,
  finalDestiny,
  finalFlame,
  fireFormationGyokkou,
  fissure,
  flashFusion,
  followWind,
  foolishBurial,
  foolishBurialGoods,
  forbiddenChalice,
  forbiddenLance,
  forest,
  fortressWhalesOath,
  fossilDig,
  fuhmaShuriken,
  fulfillmentOfTheContract,
  fullmetalfoesFusion,
  gagagaAcademyEmergencyNetwork,
  gagagabolt,
  gagagadraw,
  gagagatag,
  gaiaPower,
  galaxyCyclone,
  galaxyExpedition,
  galaxyStorm,
  garmaSwordOath,
  generationForce,
  giftOfTheMartyr,
  gladiatorProvingGround,
  gladiatorTaming,
  goblinCircus,
  goblinsSecretRemedy,
  goldenBambooSword,
  gracefulCharity,
  gravediggerGhoul,
  gryphonsFeatherDuster,
  gustFan,
  halfShut,
  hamburgerRecipe,
  hammerShot,
  handDestruction,
  harpiesFeatherDuster,
  heartOfTheUnderdog,
  heavyStorm,
  heraldryReborn,
  heroHeart,
  heroicChance,
  heyTrunade,
  hieraticSealOfConvocation,
  hieraticSealOfSupremacy,
  hinotama,
  infestationPandemic,
  insectArmorWithLaserCannon,
  insectBarrier,
  inspection,
  instantFusion,
  invigoration,
  ironCall,
  javelinBeetlePact,
  junkBox,
  junkPuppet,
  jurassicWorld,
  landoisesLuminousMoss,
  laserCannonArmor,
  lastDayOfWitch,
  legendarySword,
  leodrakesMane,
  lightOfRedemption,
  lightningStorm,
  lightningVortex,
  limiterRemoval,
  luminousSpark,
  lunaLightPerfume,
  machineConversionFactory,
  magePower,
  magicFormula,
  magicPlanter,
  magicalMusketCrossDomination,
  magicalStoneExcavation,
  magnetCircleLV2,
  majespecterCyclone,
  maliceDispersion,
  marchTowardsRagnarok,
  maskOfTheAccursed,
  medallionOfTheIceBarrier,
  melffyTag,
  messengerOfPeace,
  meteorOfDestruction,
  mindControl,
  mistBody,
  moltenDestruction,
  monsterReborn,
  monsterReincarnation,
  mountain,
  mysticMine,
  mysticPlasmaZone,
  mysticalMoon,
  mysticalSpaceTyphoon,
  nightBeam,
  nonSpellcastingArea,
  novoxsPrayer,
  oOversoul,
  ojamaDeltaHurricane,
  oneTimePasscode,
  onslaughtOfTheFireKings,
  ookazi,
  optiCamouflageArmor,
  otherworldTheAZone,
  ownersSeal,
  packetSwap,
  parallelTwister,
  paralyzingPotion,
  phalanxPike,
  photonLead,
  pianissimo,
  playOfTheTistina,
  poisonChain,
  poisonOfTheOldMan,
  polymerization,
  potOfDesires,
  potOfGreed,
  potOfRiches,
  powerOfKaishin,
  prematureBurial,
  quarantine,
  quickLaunch,
  ragingMadPlants,
  raigeki,
  raimei,
  rainbowBridge,
  raiseBodyHeat,
  reFusion,
  readyFusion,
  reaperScytheDreadscythe,
  recycle,
  redMedicine,
  reinforcementOfTheArmy,
  resonatorCall,
  resonatorCommand,
  restructerRevolution,
  resurrectionOfChakra,
  revivalOfDokurorider,
  risingAirCurrent,
  ritualForegone,
  rushRecklessly,
  sForceShowdown,
  saberVault,
  salamandra,
  scapegoat,
  scarletSecurity,
  secretSkillsOfTheSixSamurai,
  secretVillageOfTheSpellcasters,
  seedOfDeception,
  selfMummification,
  shieldSword,
  shieldCrush,
  shiensCastleOfMist,
  shiensSmokeSignal,
  shiensSpy,
  shinePalace,
  shootingStarBowCeal,
  shortCircuit,
  shrink,
  silentDoom,
  silverBowAndArrow,
  silversCry,
  skyscraper,
  smashingGround,
  smileWorld,
  snatchSteal,
  sogen,
  solidarity,
  sorcerousSpellWall,
  soulRelease,
  soulOfThePure,
  sparks,
  speedRecovery,
  speedroidScratch,
  spellReproduction,
  spellbookOfSecrets,
  spellbookOfWisdom,
  spiritualEntanglement,
  spritesBlessing,
  steelShell,
  stimPack,
  stopDefense,
  strayLambs,
  summonersArt,
  surface,
  sutureRebirth,
  swingOfMemories,
  swordOfDarkDestruction,
  synchBlastWave,
  synchroControl,
  tGX300,
  terraforming,
  theAForces,
  theBeginningOfTheEnd,
  theBigMarchOfAnimals,
  theWarriorReturningAlive,
  thousandKnives,
  thunderCrash,
  thunderShort,
  toonTableOfContents,
  tradeIn,
  tradingPlaces,
  tremendousFire,
  tributeDoll,
  tributeToTheDoomed,
  turtleOath,
  twinSwordsOfFlashingLightTryce,
  twinTwisters,
  twister,
  twoManCellBattle,
  ultraEvolutionPill,
  umi,
  umiiruka,
  unacceptableResult,
  unexpectedDai,
  unitedWeStand,
  upstartGoblin,
  veilOfDarkness,
  vengefulBogSpirit,
  vileGerms,
  violetCrystal,
  vylonMaterial,
  warLionRitual,
  warriorElimination,
  wasteland,
  weaponChange,
  wetlands,
  whiteElephantsGift,
  wonderClover,
  xyzBurst,
  yami,
  yellowLusterShield,
  zeraRitual]

/-- 这个文件里的全部陷阱卡 -/
def traps : List Card := [
  abyssStrom,
  adamancipatorResonance,
  aegisOfTheOceanDragonLord,
  antiFusionDevice,
  aquaChorus,
  aquaStoryUrashima,
  aquamirrorIllusion,
  armorBreak,
  arsenalRobber,
  assaultCounter,
  assaultSlash,
  backToTheFront,
  ballistaSquad,
  bambooScrap,
  birthright,
  blackHornOfHeaven,
  blackIllusion,
  blackThunder,
  blazingMirrorForce,
  bottomlessTrapHole,
  byroadSacrifice,
  callOfTheHaunted,
  cemetaryBomb,
  chaosTrapHole,
  chivalry,
  compulsoryEvacuationDevice,
  counterCounter,
  curseOfAging,
  cyberneticRevolution,
  dDDynamite,
  d2Shield,
  darkBribe,
  darkMirrorForce,
  defenseDraw,
  desertSunlight,
  destinySignal,
  diamondDust,
  dimensionalPrison,
  dinomistRush,
  disappear,
  disarmament,
  divinePunishment,
  divineWrath,
  dragoncarnation,
  drainingShield,
  earthboundWave,
  elementalRecharge,
  emergencyApport,
  escapeFromTheDarkDimension,
  evoInstant,
  expendableDai,
  featherWind,
  fireLakeOfTheBurningAbyss,
  fishDepthCharge,
  forcedBack,
  gagagaguard,
  gemFlashEnergy,
  ghostOfAGrudge,
  giftOfTheMysticalElf,
  gladiatorBeastWarChariot,
  gleipnirTheFettersOfFenrir,
  gracefulRevival,
  graverobbersRetribution,
  gravityBind,
  guardragonCataclysm,
  halfCounter,
  hallowedLifeBarrier,
  heavyStormDuster,
  heroSignal,
  heroicGift,
  hiddenSoldiers,
  hieraticSealOfBanishment,
  hopeForEscape,
  hornOfHeaven,
  humanWaveTactics,
  icarusAttack,
  imperialTombsOfNecrovalley,
  infernityBarrier,
  inspiration,
  interdimensionalMatterTransporter,
  jarOfGreed,
  joltCounter,
  jurracImpact,
  justDesserts,
  labyrinthOfNightmare,
  lifeAbsorbingMachine,
  lifeEqualizer,
  lossTime,
  madolchepalooza,
  magicCylinder,
  magicJammer,
  magicalExplosion,
  magicalMusketDancingNeedle,
  magicalMusketDesperado,
  magicalMusketLastStand,
  majespecterTempest,
  majespecterTornado,
  malevolentCatastrophe,
  maskOfWeakness,
  massivemorph,
  melodiousIllusion,
  microRay,
  mindOverMatter,
  miraculousDescent,
  mirrorForce,
  mirrorMail,
  moltenWhirlwindWall,
  needleCeiling,
  needlebugNest,
  negateAttack,
  noEntry,
  nordicRelicMegingjord,
  nutrientZ,
  oops,
  optionHunter,
  orbitalBombardment,
  overwind,
  pastImage,
  penaltyGame,
  pikerusCircleOfEnchantment,
  pollinosis,
  poseidonWave,
  presentCard,
  psychicRejuvenation,
  pullingTheRug,
  radiantMirrorForce,
  raidraptorReadiness,
  raigekiBreak,
  raptorsGust,
  recallCard,
  recklessGreed,
  redEyesSpirit,
  reinforceTruth,
  reinforcements,
  releaseFromStone,
  releaseReverseBurst,
  returnOfTheSixSamurai,
  reverseGlasses,
  risingEnergy,
  ritualSealing,
  royalDecree,
  royalSurrender,
  saberHole,
  sakuretsuArmor,
  secretBarrel,
  sevenToolsOfTheBandit,
  shadowSpell,
  shieldSpear,
  shootingStar,
  simultaneousLoss,
  skillSuccessor,
  slipSummon,
  solarRay,
  solemnJudgment,
  solemnStrike,
  solemnWarning,
  soulResurrection,
  spellPurification,
  spellStoppingStatute,
  spellbindingCircle,
  spiritBarrier,
  spiritualFireArtKurenai,
  stardustFlash,
  stormDragonsReturn,
  supersoaring,
  swiftstrikeArmor,
  switcheroroo,
  synchroBarrier,
  tG1EM1,
  theGiftOfGreed,
  threateningRoar,
  torrentialTribute,
  trapHole,
  trapJammer,
  trapOfThePoisonousScorpion,
  treacherousTrapHole,
  tunersBarrier,
  tyrantsTemper,
  ultimateFireFormationSinto,
  unification,
  vampireAwakening,
  vanquishingLight,
  waboku,
  wallOfDisruption,
  wattcancel,
  wattkeeper,
  weighbridge,
  widespreadRuin,
  windstormOfEtaqua,
  worldReassembly,
  xingZhenHu,
  xingZhenHuReplica,
  xyzReversal,
  xyzVeil,
  zeroGravity]

end YuGiOh.RealCards
