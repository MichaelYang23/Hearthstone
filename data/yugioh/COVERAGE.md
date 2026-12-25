# 游戏王：Lean 模型覆盖了哪些真实卡牌

**由 `scripts/import_yugioh.py generate` 生成，请不要手动修改。**

数据日期 2026-12-05。`YuGiOh/RealCards.lean` 收录了 2553 张卡，占全部 14470 张卡（同一张卡的不同密码算一张）的 17.6%。只收录模型能**精确**表示的卡：判断标准是英文效果文本，而不是人工挑选。

## 收录的卡

| 种类 | 收录 | 这一种类共有 | 条件 |
|---|---|---|---|
| 通常怪兽 | 691 | 706 | 灵摆怪兽只收录没有灵摆效果的（刻度、发动到灵摆区和灵摆召唤建模了，灵摆效果还没有） |
| 仪式怪兽 | 18 | 161 | 没有效果的：效果文本只是「可以用……仪式召唤」「只能用仪式魔法卡……仪式召唤」这样的提示；有效果的：去掉这样的提示之后，剩下的部分照效果怪兽的条件判断 |
| 效果怪兽 | 1035 | 6353 | 效果文本的每一句都是贯穿 / 直接攻击 / 两次攻击 / 按张数上升或下降攻击力 / 给场上的怪兽加减攻击力 / 不会被战斗破坏 / 不能成为效果的对象 / 不会被效果破坏 / 不受……的效果影响 / 看条件和数量的持续的攻击力·守备力变化 / 不能通常召唤、可以盖放 / 解放的怪兽必须是…… / 不受战斗伤害 / 给与或者受到的战斗伤害变成一半 / 只能直接攻击 / 召唤规则的特殊召唤 / 可以作为 2 只的数量解放 / 可以不用解放作召唤 / 只在伤害步骤内的攻击力变化 / 封锁陷阱卡 / 封锁特殊召唤 / 召唤成功时陷阱卡不能发动 / 攻击之后变成守备表示 / 连击 / 不能选择为攻击对象 / 有条件的直接攻击 / 攻击时对方魔法·陷阱卡不能发动 / 召唤的回合不能攻击 / 控制权不能变更的固定写法（封锁特殊召唤的前面可以是「这张卡不能特殊召唤」），或者整段符合一个手坑、从手卡发动的起动效果、诱发效果、起动效果、诱发即时效果的模板（也可以是贯穿 / 直接攻击 / 不能选择为攻击对象加上一个诱发效果）；开头是从墓地除外卡作为代价的召唤规则（前面可以是「这张卡不能通常召唤」）的，其余的部分照样判断；最后一句是把墓地的这张卡除外发动的效果（`GraveFx`）的，前面的部分照样判断（可以什么也没有）；有一个从手卡、墓地把自己特殊召唤的效果（`Rise`）的，其余的部分也一样；灵魂怪兽去掉「不能特殊召唤」和结束阶段回到手卡的句子、二重怪兽去掉当作通常怪兽和再度召唤的句子之后，剩下的部分照样判断 |
| 额外卡组的怪兽 | 178 | 2224 | 不含灵摆怪兽；第一行的素材符合一个模板（融合：卡名、系列、种族、属性、攻击力 / 守备力的上限、通常怪兽；同调：1 只调整 + n 只（以上）调整以外的怪兽；超量：同样等级的怪兽 n 只（以上）；连接：怪兽 n 只（以上）），开头可以是「必须融合（同调、超量、连接）召唤」「这张卡的融合召唤不用上记的卡不能进行」这样的召唤条件，其余的部分和效果怪兽的条件一样 |
| 魔法卡 | 398 | 2921 | 通常、速攻、永续、装备、场地、仪式魔法：效果文本整段符合一个模板（仪式魔法：仪式召唤收录了的仪式怪兽，或者某个属性的任意仪式怪兽；最后可以再有一个把墓地的这张卡除外发动的效果，或者一个这张卡离场时诱发的效果；永续、场地魔法还可以有在场上发动的效果，`FieldFx`） |
| 陷阱卡 | 233 | 2105 | 通常、反击、永续陷阱：效果文本整段符合一个模板（最后可以再有一个把墓地的这张卡除外发动的效果，或者一个这张卡离场时诱发的效果；永续陷阱还可以有在场上发动的效果，`FieldFx`） |

### 仪式怪兽

| 卡名 | 英文名 | 等级 | 攻 / 守 |
|---|---|---|---|
| 混沌战士 | Black Luster Soldier | 8 | 3000 / 2500 |
| 查克拉 | Chakra | 7 | 2450 / 2000 |
| 蟹龟 | Crab Turtle | 8 | 2550 / 2500 |
| 骷髅骑手 | Dokurorider | 6 | 1900 / 1850 |
| 恶魔镜 | Fiend's Mirror | 6 | 2100 / 1800 |
| 要塞鲸 | Fortress Whale | 7 | 2350 / 2150 |
| 伽玛剑 | Garma Sword | 7 | 2550 / 2150 |
| 饥饿的汉堡 | Hungry Burger | 6 | 2000 / 1850 |
| 标枪甲虫 | Javelin Beetle | 8 | 2450 / 2550 |
| 黑混沌之魔术师 | Magician of Black Chaos | 8 | 2800 / 2600 |
| 舞蹈战士 | Performance of Sword | 6 | 1950 / 1850 |
| 法理守护者 | Skull Guardian | 7 | 2050 / 2500 |
| 超级战狮 | Super War-Lion | 7 | 2300 / 2100 |
| 假面魔兽 鬼面修道士 | The Masked Beast | 8 | 3200 / 1800 |
| 杰拉 | Zera the Mant | 8 | 2800 / 2300 |
| 终焉之王 迪米斯 | Demise, King of Armageddon | 8 | 2400 / 2000 |
| 破灭之女神 露茵 | Ruin, Queen of Oblivion | 8 | 2300 / 2000 |
| 光子龙之圣骑士 | Paladin of Photon Dragon | 4 | 1900 / 800 |

### 效果怪兽

| 卡名 | 英文名 | 等级 | 攻 / 守 | 能力 |
|---|---|---|---|---|
| 光角幻兔 | Al-Lumi'raj | 3 | 1600 / 1000 | 场上的怪兽攻击力·守备力下降 300 × 自己的等级，场上的怪兽攻击力·守备力下降 300 × 自己的阶级 |
| 正义盟军 宇宙封闭机 | Ally of Justice Cosmic Gateway | 8 | 2400 / 1200 | 召唤规则的特殊召唤（对方场上有 2 只以上怪兽、而且对方的怪兽区里的 `{ attrs := [.light] }` 卡有 1 张以上） |
| 正义盟军 雷剑兵 | Ally of Justice Garadholg | 4 | 1600 / 400 | 这张卡和光属性的表侧表示怪兽战斗的场合，伤害步骤内攻击力上升 200 |
| 正义盟军 D.D.阻隔虫 | Ally of Justice Quarantine | 4 | 1700 / 1200 | 双方不能把光属性怪兽特殊召唤 |
| 正义盟军 风哮怪 | Ally of Justice Rudra | 5 | 1900 / 1200 | 这张卡和光属性的表侧表示怪兽战斗的场合，伤害步骤内攻击力上升 700 |
| 森之圣兽 羊驼驯鹿 | Alpacaribou, Mystical Beast of the Forest | 7 | 2700 / 2100 | 这张卡攻击表示时，自己场上表侧攻击表示的 `{ races := [.wingedBeast, .insect, .plant], side := some .mine, defense := some false }` 怪兽不会被战斗破坏；这张卡守备表示时，自己场上表侧守备表示的 `{ races := [.wingedBeast, .insect, .plant], side := some .mine, defense := some true }` 怪兽不能成为效果的对象、不会被效果破坏 |
| 幻变骚灵·延迟菲芬尼拉 | Altergeist Fifinellag | 2 | 0 / 1000 | 自己场上同名卡以外的表侧表示的 `{ series := some "Altergeist" }` 怪兽不能成为对方的效果的对象、对方不能选择它们作为攻击对象 |
| 亚马逊格斗战士 | Amazoness Fighter | 4 | 1500 / 1300 | 这张卡进行的战斗中自己不受战斗伤害 |
| 亚马逊圣战士 | Amazoness Paladin | 4 | 1700 / 300 | 自己场上每有 1 只 `{ series := some "Amazoness" }` 怪兽攻击力上升 100 |
| 亚马逊女王 | Amazoness Queen | 6 | 2400 / 1800 | 自己场上表侧表示的 `{ series := some "Amazoness", side := some .mine }` 怪兽不会被战斗破坏 |
| 古代的齿车 | Ancient Gear | 2 | 100 / 800 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ name := some "古代的齿车" }` 怪兽，只能表侧攻击表示） |
| 古代的机械巨人 | Ancient Gear Golem | 8 | 3000 / 3000 | 不能特殊召唤、这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动、贯穿 |
| 古代的机械骑士 | Ancient Gear Knight | 4 | 1800 / 500 | 这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动 |
| 古代的机械士兵 | Ancient Gear Soldier | 4 | 1300 / 1300 | 这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动 |
| 水之精灵 阿库艾丽娅 | Aqua Spirit | 4 | 1600 / 1200 | 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.water] }]`） |
| 阿修罗 | Asura Priest | 4 | 1700 / 1200 | 不能特殊召唤、可以向对方场上的全部怪兽各作 1 次攻击 |
| 海皇的突击兵 | Atlantean Attack Squad | 3 | 1400 / 0 | 自己场上有这张卡以外的鱼族海龙族水族怪兽的场合，这张卡攻击力上升 800 |
| 巨斧龙人 | Axe Dragonute | 4 | 2000 / 1200 | 攻击的场合伤害步骤结束时变成守备表示 |
| 备份秘书 | Backup Secretary | 3 | 1200 / 800 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ races := [.cyberse] }` 怪兽，1 回合 1 次） |
| 深渊之结界像 | Barrier Statue of the Abyss | 4 | 1000 / 1000 | 双方不能把暗属性以外的怪兽特殊召唤 |
| 干旱之结界像 | Barrier Statue of the Drought | 4 | 1000 / 1000 | 双方不能把地属性以外的怪兽特殊召唤 |
| 闪光之结界像 | Barrier Statue of the Heavens | 4 | 1000 / 1000 | 双方不能把光属性以外的怪兽特殊召唤 |
| 业火之结界像 | Barrier Statue of the Inferno | 4 | 1000 / 1000 | 双方不能把炎属性以外的怪兽特殊召唤 |
| 烈风之结界像 | Barrier Statue of the Stormwinds | 4 | 1000 / 1000 | 双方不能把风属性以外的怪兽特殊召唤 |
| 豪雨之结界像 | Barrier Statue of the Torrent | 4 | 1000 / 1000 | 双方不能把水属性以外的怪兽特殊召唤 |
| 电池人-单三型 | Batteryman AA | 3 | 0 / 0 | 自己场上的「Batteryman AA」都是攻击表示的场合，这张卡攻击力上升 1000 × 自己场上的「Batteryman AA」怪兽的数量；自己场上的「Batteryman AA」都是守备表示的场合，这张卡守备力上升 1000 × 自己场上的「Batteryman AA」怪兽的数量 |
| 电池人-单二型 | Batteryman C | 2 | 0 / 0 | 自己场上的「Batteryman C」都是攻击表示的场合，自己场上表侧表示的 `{ races := [.machine], side := some .mine }` 怪兽攻击力上升 500；自己场上的「Batteryman C」都是守备表示的场合，自己场上表侧表示的 `{ races := [.machine], side := some .mine }` 怪兽守备力上升 500 |
| 蜂军-连击之双弩蜂 | Battlewasp - Twinbow the Attacker | 3 | 1000 / 500 | 两次攻击、把自己特殊召唤的效果 |
| 燃烧拳击手 练习拳手 | Battlin' Boxer Sparrer | 4 | 1200 / 1400 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Battlin' Boxer" }` 怪兽，之后这回合自己不能进行战斗阶段） |
| 恶魔青蛙 | Beelze Frog | 3 | 1200 / 800 | 自己墓地每有 1 只 `{ name := some "恶魂邪苦止" }` 怪兽攻击力上升 300 |
| 暗之侯爵 彼列 | Belial - Marquis of Darkness | 8 | 2800 / 2400 | 自己场上同名卡以外的表侧表示的怪兽不能成为对方的魔法·陷阱卡的效果的对象、对方不能选择它们作为攻击对象 |
| 巨角猛犸 | Big-Tusked Mammoth | 5 | 2000 / 1000 | 对方场上的怪兽在召唤·反转召唤·特殊召唤的回合不能攻击 |
| 咬噬龙 | Bitelon | 6 | 2400 / 1000 | 贯穿 |
| 暗黑迅猛龙 | Black Veloci | 4 | 1800 / 300 | 这张卡被对方怪兽攻击的场合，伤害步骤内攻击力下降 400；这张卡攻击对方怪兽的场合，伤害步骤内攻击力上升 400 |
| 黑羽-黑枪之布拉斯特 | Blackwing - Bora the Spear | 4 | 1700 / 800 | 贯穿、召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Blackwing", except := ["黑羽-黑枪之布拉斯特"] }` 怪兽） |
| 黑羽-白夜之短剑鸟 | Blackwing - Gladius the Midnight Sun | 3 | 800 / 1500 | 每回合 1 次不会被战斗破坏、召唤规则的特殊召唤（自己的怪兽区里表侧表示的怪兽有正好 1 张、而且自己场上有表侧表示的 `{ series := some "Blackwing", except := ["黑羽-白夜之短剑鸟"] }` 怪兽） |
| 刃蝇 | Bladefly | 2 | 600 / 700 | 场上表侧表示的 `{ attrs := [.wind] }` 怪兽攻击力上升 500，场上表侧表示的 `{ attrs := [.earth] }` 怪兽攻击力下降 400 |
| 盲信的哥布林 | Blindly Loyal Goblin | 4 | 1800 / 1500 | 控制权不能变更 |
| 雪暴公主 | Blizzard Princess | 8 | 2800 / 2100 | 这张卡通常召唤之后，这回合对方不能发动魔法·陷阱卡、这张卡可以把 1 只 `{ races := [.spellcaster] }` 怪兽解放作上级召唤 |
| 幻蝶刺客 英雄翠凤蝶 | Blue Mountain Butterspy | 4 | 0 / 1700 | 不能通常召唤、不能作为同调素材、把自己特殊召唤的效果 |
| 推进战士 | Boost Warrior | 1 | 300 / 200 | 自己场上表侧表示的 `{ races := [.warrior], side := some .mine }` 怪兽攻击力上升 300、召唤规则的特殊召唤（自己场上有表侧表示的 `{ only := some .tuner }` 怪兽，只能表侧守备表示） |
| 起动士兵 死亡旋转者 | Boot-Up Soldier - Dread Dynamo | 4 | 0 / 2000 | 自己场上有「Gadget」怪兽的场合，这张卡攻击力上升 2000 |
| 植物狮子 | Botanical Lion | 4 | 1600 / 2000 | 自己场上每有 1 只 `{ races := [.plant] }` 怪兽攻击力上升 300、控制权不能变更 |
| 机炎星-吴郊狼 | Brotherhood of the Fire Fist - Coyote | 5 | 2000 / 500 | 召唤规则的特殊召唤（自己的魔法与陷阱区里的 `{ series := some "Fire Formation", sort := .spellTrap }` 卡有 1 张以上、而且自己场上没有怪兽） |
| 武神器-道返 | Bujingi Warg | 4 | 1200 / 1900 | 这张卡守备表示时，自己场上这张卡以外的表侧表示的 `{ series := some "Bujin", side := some .mine }` 怪兽不会被效果破坏 |
| 武神器-足 | Bujingi Wolf | 4 | 1100 / 2000 | 自己场上这张卡以外的表侧表示的 `{ races := [.beast, .beastWarrior, .wingedBeast], side := some .mine }` 怪兽不会被战斗破坏 |
| 破坏之剑士 | Buster Blader | 7 | 2600 / 2300 | 对方场上·墓地每有 1 只 `{ races := [.dragon] }` 怪兽攻击力上升 500 |
| 乌爪鸦 | Caligo Claw Crow | 2 | 900 / 600 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ attrs := [.dark] }` 怪兽，1 回合 1 次） |
| 炮弹枪贝 | Cannonball Spear Shellfish | 2 | 1000 / 1000 | 只要「海」在场上表侧表示存在，这张卡不受魔法卡的效果影响 |
| 混沌死灵师 | Chaos Necromancer | 1 | 0 / 0 | 自己墓地的怪兽每有 1 只攻击力上升 300 |
| 校验和龙 | Checksum Dragon | 6 | 400 / 2400 | 这张卡攻击表示时不会被战斗破坏、把自己特殊召唤的效果 |
| 先史遗产 玛雅机器 | Chronomaly Mayan Machine | 3 | 1500 / 700 | 上级召唤 `{ races := [.machine] }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 先史遗产 摩艾石像 | Chronomaly Moai | 5 | 1800 / 1600 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Chronomaly" }` 怪兽，只能表侧守备表示） |
| 先史遗产 摩艾石像搬运器 | Chronomaly Moai Carrier | 5 | 900 / 1800 | 召唤规则的特殊召唤（自己的怪兽区、自己的魔法与陷阱区里的卡（里侧表示的也算）一张都没有、而且对方的怪兽区、对方的魔法与陷阱区里的卡（里侧表示的也算）有 1 张以上） |
| 地狱帝王龙 | Chthonian Emperor Dragon | 6 | 2400 / 1500 | 两次攻击 |
| 连击战士 | Combo Fighter | 4 | 1600 / 800 | 自己的主要阶段 1 有 2 环以上的连锁发生过的场合，这回合可以攻击 2 次 |
| 连击大师 | Combo Master | 5 | 2200 / 1500 | 自己的主要阶段 1 有 2 环以上的连锁发生过的场合，这回合可以攻击 2 次 |
| 指挥骑士 | Command Knight | 4 | 1200 / 1900 | 自己场上表侧表示的 `{ races := [.warrior], side := some .mine }` 怪兽攻击力上升 400、自己场上有这张卡以外的怪兽存在的场合，对方不能选择这张卡作为攻击对象 |
| 总剑司令 加特姆士 | Commander Gottoms, Swordmaster | 6 | 2100 / 1600 | 自己场上表侧表示的 `{ series := some "Saber", side := some .mine }` 怪兽攻击力上升 400 |
| 共同战斗的地星剑士 | Comrade Swordsman of Landstar | 3 | 500 / 1200 | 自己场上表侧表示的 `{ races := [.warrior], side := some .mine }` 怪兽攻击力上升 400 |
| 创造共鸣者 | Creation Resonator | 3 | 800 / 600 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ minLevel := 8, how := some .synchro }` 怪兽） |
| 偷偷靠近的恶魔蝠鲼 | Creeping Doom Manta | 3 | 1300 / 1200 | 召唤成功时陷阱卡不能发动 |
| 电子龙 | Cyber Dragon | 5 | 2100 / 1600 | 召唤规则的特殊召唤（只有对方场上有怪兽） |
| 电子鲨 | Cyber Shark | 5 | 2100 / 2000 | 自己场上有表侧表示的 `{ attrs := [.water] }` 怪兽的场合，这张卡可以不用解放作召唤 |
| 电子化芭蕾裙 | Cyber Tutu | 3 | 1000 / 800 | 对方场上的怪兽的攻击力都比这张卡高的场合，这张卡可以直接攻击 |
| 电控独眼巨人 | Cybernetic Cyclopean | 4 | 1400 / 200 | 自己没有手卡的场合，这张卡攻击力上升 1000 |
| 暗黑三角怪鸟龙 | Dark Driceratops | 6 | 2400 / 1500 | 贯穿 |
| 暗构体 | Dark Effigy | 4 | 1500 / 0 | 上级召唤 `{ attrs := [.dark], normal := true }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 黑魔术少女 | Dark Magician Girl | 6 | 2000 / 1700 | 这张卡攻击力上升 300 × 双方墓地的「Dark Magician」「Magician of Black Chaos」的数量 |
| 暗黑共鸣者 | Dark Resonator | 3 | 1300 / 300 | 每回合 1 次不会被战斗破坏 |
| 暗冥破坏神 | Darkness Destroyer | 7 | 2300 / 1800 | 不能特殊召唤、两次攻击、贯穿 |
| 冲刺战士 | Dash Warrior | 3 | 600 / 1200 | 这张卡攻击的场合，伤害步骤内攻击力上升 1200 |
| 黎明守卫者 | Dawnbreak Gardna | 3 | 1500 / 500 | 再度召唤后原本的攻击力·守备力是 1500/2300 |
| 深海战士 | Deepsea Warrior | 5 | 1600 / 1800 | 只要「海」在场上表侧表示存在，这张卡不受魔法卡的效果影响 |
| 深鲨 | Depth Shark | 5 | 1400 / 0 | 自己场上没有怪兽的场合，这张卡可以不用解放作召唤 |
| 死亡袋熊 | Des Wombat | 3 | 1600 / 300 | 自己不受效果伤害 |
| 命运英雄 双身人 | Destiny HERO - Double Dude | 6 | 1000 / 1000 | 不能特殊召唤、两次攻击 |
| 冰结界的水影 | Dewdark of the Ice Barrier | 2 | 1200 / 800 | 自己场上的表侧表示的怪兽只有 2 星以下的怪兽的场合，这张卡可以直接攻击 |
| 光之精灵 狄阿娜 | Diana the Light Spirit | 4 | 1700 / 1000 | 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.light] }]`） |
| 异次元龙 | Different Dimension Dragon | 5 | 1200 / 1500 | 这张卡不会被不取对象的魔法·陷阱卡的效果破坏、和攻击力 1900 以下的怪兽战斗时不会被战斗破坏 |
| 恐龙摔跤手·塞内加尔摔跤腕龙 | Dinowrestler Rambrachio | 5 | 1600 / 0 | 自己场上这张卡以外的表侧表示的 `{ series := some "Dinowrestler", side := some .mine }` 怪兽不能成为对方的效果的对象、把自己特殊召唤的效果 |
| 躲避龙 | Dodger Dragon | 4 | 1900 / 1200 | 这张卡的通常召唤不会被无效、这张卡通常召唤之后，这回合对方不能发动反击陷阱卡 |
| 怒怒怒机器人 | Dododo Bot | 4 | 1800 / 1900 | 这张卡不能通常召唤，可以盖放、这张卡攻击的场合，直到伤害步骤结束时不受其他卡的效果影响 |
| 双价体 | Double Coston | 4 | 1700 / 1650 | 上级召唤 `{ attrs := [.dark] }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 钢钻龙 | Drillago | 4 | 1600 / 1100 | 对方场上只有攻击力 1600 以上的表侧表示的怪兽的场合，这张卡可以直接攻击 |
| 龙脉栖息者 | Dweller in the Depths | 3 | 1500 / 700 | 自己的魔法与陷阱区的表侧表示的永续魔法每有 1 张攻击力上升 300 |
| 鹰眼 | Eagle Eye | 3 | 1300 / 1200 | 召唤成功时陷阱卡不能发动 |
| 机甲忍者 地 | Earth Armor Ninja | 5 | 1600 / 1200 | 召唤规则的特殊召唤（只有对方场上有怪兽） |
| 地构体 | Earth Effigy | 4 | 100 / 2000 | 上级召唤 `{ attrs := [.earth], normal := true }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 六武众的隐退者 | Elder of the Six Samurai | 3 | 400 / 0 | 召唤规则的特殊召唤（只有对方场上有怪兽） |
| 元素英雄 金刃侠 | Elemental HERO Bladedge | 7 | 2600 / 1800 | 贯穿 |
| 元素英雄 炽热侠 | Elemental HERO Heat | 4 | 1600 / 1200 | 自己场上每有 1 只 `{ series := some "Elemental HERO" }` 怪兽攻击力上升 200 |
| 元素英雄 荒野侠 | Elemental HERO Wildheart | 4 | 1500 / 1600 | 这张卡不受陷阱卡的效果影响 |
| 能量勇士 | Energy Bravery | 4 | 1700 / 1200 | 自己场上再度召唤过的（当作效果怪兽使用的）二重怪兽不会被效果破坏 |
| 激昂的姆卡姆卡 | Enraged Muka Muka | 5 | 1200 / 600 | 自己的手卡每有 1 张攻击力和守备力上升 400 |
| 冰帝家臣 埃舍尔 | Escher the Frost Vassal | 4 | 800 / 1000 | 召唤规则的特殊召唤（对方的魔法与陷阱区里的卡（里侧表示的也算，不算场地区域）有 2 张以上） |
| 电子化明星 | Etoile Cyber | 4 | 1200 / 1600 | 这张卡直接攻击的场合，伤害步骤内攻击力上升 500 |
| 邪心英雄 地狱小魔 | Evil HERO Infernal Prodigy | 2 | 300 / 600 | 召唤规则的特殊召唤（自己场上没有怪兽，只能表侧攻击表示） |
| 邪心英雄 恶刃魔 | Evil HERO Malicious Edge | 7 | 2600 / 1800 | 对方场上有 1 只以上怪兽的场合，这张卡可以把 1 只怪兽解放作上级召唤、贯穿 |
| 入魔曼德拉草 | Evilswarm Mandragora | 4 | 1550 / 1450 | 召唤规则的特殊召唤（对方场上的怪兽比自己多） |
| 魔轰神 乌尔史特斯 | Fabled Urustos | 4 | 1500 / 200 | 自己的手卡在 2 张以下的场合，自己场上表侧表示的 `{ series := some "Fabled", side := some .mine }` 怪兽攻击力上升 400 |
| 妖精王 奥布朗 | Fairy King Truesdale | 6 | 2200 / 1500 | 这张卡守备表示的场合，自己场上表侧表示的 `{ races := [.plant], side := some .mine }` 怪兽攻击力·守备力上升 500 |
| 火焰支配者 | Flame Ruler | 4 | 1500 / 1600 | 上级召唤 `{ attrs := [.fire] }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 炎狱魔术师 | Flamvell Magician | 4 | 1400 / 200 | 自己场上有「Ally of Justice」怪兽的场合，这张卡攻击力上升 400 |
| 秒杀之暗杀者 | Flash Assailant | 4 | 2000 / 2000 | 自己的手卡每有 1 张攻击力和守备力下降 400 |
| 重型战士 | Fortress Warrior | 2 | 600 / 1200 | 每回合 1 次不会被战斗破坏、这张卡进行的战斗中自己不受战斗伤害 |
| 命运女郎·厄希 | Fortune Lady Earth | 6 | ? / ? | 攻击力和守备力是这张卡的等级 × 400 |
| 可变机兽 炮手龙 | Fusilier Dragon, the Dual-Mode Beast | 7 | 2800 / 2000 | 这张卡可以不用解放作召唤、不用解放作召唤的方法也能盖放、用这个方法出场的话，原本的攻击力·守备力变成 1400/1000 |
| 我我我书记 | Gagaga Clerk | 2 | 400 / 800 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Gagaga", except := ["我我我书记"] }` 怪兽） |
| 风之精灵 迦楼罗 | Garuda the Wind Spirit | 4 | 1600 / 1200 | 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.wind] }]`） |
| 二重枪兵 | Gemini Lancer | 4 | 1800 / 1400 | 贯穿 |
| 二重召唤师 | Gemini Summoner | 4 | 1500 / 0 | 每回合 1 次不会被战斗破坏 |
| 盟军·次世代集电人 | Genex Ally Powercell | 4 | 1700 / 0 | 自己场上的和这张卡同属性的其他表侧表示的怪兽攻击力上升 500 |
| 次世代热炉人 | Genex Furnace | 5 | 2000 / 1300 | 自己场上有表侧表示的 `{ name := some "次世代控制员" }` 怪兽的场合，这张卡可以不用解放作召唤 |
| 次世代太阳能人 | Genex Solar | 7 | 2500 / 1500 | 这张卡可以把 1 只 `{ series := some "Genex" }` 怪兽解放作上级召唤、看别的卡的诱发效果 |
| 次世代涡轮机 | Genex Turbine | 4 | 1400 / 1300 | 自己场上表侧表示的 `{ series := some "Genex", side := some .mine }` 怪兽攻击力上升 400 |
| 美西螈绅士 | Gentlemander | 4 | 1200 / 1000 | 对方不能选择这张卡以外的怪兽作为攻击对象、把自己特殊召唤的效果 |
| 灵魂护送船 | Ghost Ship | 5 | 1900 / 1000 | 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.light] }]`） |
| 哥布林突击部队 | Goblin Attack Force | 4 | 2300 / 0 | 攻击的场合战斗阶段结束时变成守备表示 |
| 哥布林精英部队 | Goblin Elite Attack Force | 4 | 2200 / 1500 | 攻击的场合战斗阶段结束时变成守备表示 |
| 巨人 果戈尔 | Goggle Golem | 4 | 1500 / 500 | 再度召唤后原本的攻击力·守备力是 2100/500 |
| 隆隆隆石人 | Gogogo Golem | 4 | 1800 / 1500 | 这张卡守备表示时每回合 1 次不会被战斗破坏 |
| 黄金人工生命体 | Golden Homunculus | 6 | 1500 / 1500 | 自己除外状态的卡每有 1 张攻击力和守备力上升 300 |
| 石龙 | Golem Dragon | 4 | 200 / 2000 | 对方不能选择这张卡以外的表侧表示的 `{ races := [.dragon] }` 怪兽作为攻击对象 |
| 光道龙 格拉古尼斯 | Gragonith, Lightsworn Dragon | 6 | 2000 / 1600 | 这张卡攻击力·守备力上升 300 × 自己墓地的卡名不同的「Lightsworn」怪兽的数量、贯穿 |
| 幻灵草 | Grass Phantom | 3 | 1000 / 1000 | 自己墓地每有 1 只 `{ name := some "幻灵草" }` 怪兽攻击力上升 500 |
| 贵甲螳螂 | Grasschopper | 5 | 2350 / 1000 | 可以向对方场上的全部怪兽各作 1 次攻击 |
| 墓穴食人魔 | Grave Ohja | 4 | 1600 / 1500 | 自己场上有里侧守备表示的怪兽存在的场合，不能选择这张卡作为攻击对象、看别的卡的诱发效果 |
| 守墓的异端者 | Gravekeeper's Heretic | 4 | 1800 / 1500 | 只要「王家长眠之谷」在场上表侧表示存在，这张卡不受其他卡的效果影响 |
| 守墓的长枪兵 | Gravekeeper's Spear Soldier | 4 | 1500 / 1000 | 贯穿 |
| 红莲魔兽 塔·伊沙 | Gren Maju Da Eiza | 3 | ? / ? | 攻击力和守备力是自己除外状态的卡的数量 × 400 |
| 极星兽 古尔法克西 | Guldfaxe of the Nordic Beasts | 4 | 1600 / 1000 | 召唤规则的特殊召唤（对方的怪兽区里的 `{ how := some .synchro }` 卡有 1 张以上、而且自己场上没有怪兽） |
| 旋翼机人 | Gyroid | 3 | 1000 / 1000 | 每回合 1 次不会被战斗破坏 |
| 入侵蠕虫 | Hack Worm | 1 | 400 / 0 | 召唤规则的特殊召唤（对方场上没有怪兽） |
| 携手魔人 | Hand-Holding Genie | 4 | 1000 / 1600 | 守备力上升自己场上的其他表侧守备表示的怪兽的原本守备力的合计、对方不能选择这张卡以外的怪兽作为攻击对象 |
| 鹰身女妖的宠物龙 | Harpie's Pet Dragon | 7 | 2000 / 2500 | 这张卡攻击力·守备力上升 300 × 场上的「Harpie Lady」的数量 |
| 隼骑士 | Hayabusa Knight | 3 | 1000 / 700 | 两次攻击 |
| 原始太阳 赫利俄斯 | Helios - The Primordial Sun | 4 | ? / ? | 攻击力和守备力是双方除外状态的怪兽的数量 × 100 |
| 双子太阳 赫利俄斯 | Helios Duo Megistus | 6 | ? / ? | 召唤规则的特殊召唤（解放 1 只 `{ name := some "原始太阳 赫利俄斯" }` 怪兽）、攻击力和守备力是双方除外状态的怪兽的数量 × 200 |
| 三子太阳 赫利俄斯 | Helios Trice Megistus | 8 | ? / ? | 召唤规则的特殊召唤（解放 1 只 `{ name := some "双子太阳 赫利俄斯" }` 怪兽）、攻击力和守备力是双方除外状态的怪兽的数量 × 300、攻击后对方场上有怪兽的场合，只再 1 次可以继续攻击 |
| 纹章兽 野迩 | Heraldic Beast Eale | 4 | 1000 / 1800 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Heraldic Beast" }` 怪兽 2 只以上） |
| 荷鲁斯之黑炎龙 LV4 | Horus the Black Flame Dragon LV4 | 4 | 1600 / 1000 | 控制权不能变更 |
| 荷鲁斯之黑炎龙 LV6 | Horus the Black Flame Dragon LV6 | 6 | 2300 / 1600 | 这张卡不受魔法卡的效果影响 |
| 荷鲁斯的仆人 | Horus' Servant | 1 | 100 / 100 | 场上表侧表示的 `{ series := some "Horus the Black Flame Dragon" }` 怪兽不能成为对方的效果的对象 |
| 超级流星 | Hoshiningen | 2 | 500 / 700 | 场上表侧表示的 `{ attrs := [.light] }` 怪兽攻击力上升 500，场上表侧表示的 `{ attrs := [.dark] }` 怪兽攻击力下降 400 |
| 地狱大百足 | Hundred-Footed Horror | 7 | 2600 / 1300 | 只有对方场上有怪兽的场合，这张卡可以不用解放作召唤、用这个方法出场的话，原本的攻击力·守备力变成 1300/1300 |
| 因幡之白兔 | Inaba White Rabbit | 3 | 700 / 500 | 不能特殊召唤、只能直接攻击 |
| 永火弓手 | Infernity Archer | 6 | 2000 / 1000 | 自己手卡是 0 张的场合，这张卡可以直接攻击 |
| 永火兽 | Infernity Beast | 3 | 1600 / 1200 | 自己没有手卡、这张卡攻击的场合，直到伤害步骤结束时对方不能发动魔法·陷阱卡 |
| 永火守护者 | Infernity Guardian | 4 | 1200 / 1700 | 自己没有手卡时，这张卡不会被战斗破坏、不会被效果破坏 |
| 空中的昆虫兵 | Insect Soldiers of the Sky | 3 | 1000 / 800 | 这张卡攻击风属性的表侧表示怪兽的场合，伤害步骤内攻击力上升 1000 |
| 暗黑之侵略者 | Invader of Darkness | 8 | 2900 / 2500 | 对方不能发动速攻魔法卡 |
| 侵略之炎 | Invasion of Flames | 3 | 1300 / 1200 | 召唤成功时陷阱卡不能发动 |
| 光道圣骑士 简 | Jain, Lightsworn Paladin | 4 | 1800 / 1200 | 这张卡攻击对方怪兽的场合，伤害步骤内攻击力上升 300 |
| 鲛颚人 | Jawsman | 6 | 2600 / 1600 | 这张卡上级召唤的场合，解放的怪兽必须全部是水属性怪兽、不能特殊召唤、自己场上每有 1 只 `{ attrs := [.water] }` 怪兽（这张卡以外）攻击力上升 300 |
| 小丑王 | Jester Lord | 1 | 0 / 0 | 场上没有别的怪兽的场合，这张卡攻击力上升 1000 × 双方的魔法与陷阱区的卡（场地区域以外）的数量 |
| 人造人-念力震慑者 | Jinzo | 6 | 2400 / 1500 | 陷阱卡不能发动，场上的陷阱卡的效果无效 |
| 人造人7号 | Jinzo #7 | 2 | 500 / 400 | 直接攻击 |
| 废品前锋 | Junk Forward | 3 | 900 / 1500 | 召唤规则的特殊召唤（自己场上没有怪兽） |
| 废品从者 | Junk Servant | 4 | 1500 / 1000 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Junk" }` 怪兽） |
| 朱罗纪单脊龙 | Jurrac Monoloph | 3 | 1500 / 1200 | 可以向对方场上的全部怪兽各作 1 次攻击 |
| 朱罗纪原角龙 | Jurrac Protops | 4 | 1700 / 1200 | 对方场上每有 1 只 `{}` 怪兽（里侧表示的也算）攻击力上升 100 |
| 影无茶骑士 | Kagemucha Knight | 3 | 0 / 0 | 不能作为同调素材、把自己特殊召唤的效果 |
| 影蜥蜴 | Kagetokage | 4 | 1100 / 1500 | 不能通常召唤、不能作为同调素材、把自己特殊召唤的效果 |
| 帝王海马 | Kaiser Sea Horse | 4 | 1700 / 1650 | 上级召唤 `{ attrs := [.light] }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 机巧桶 真九六 | Karakuri Barrel mdl 96 "Shinkuro" | 2 | 400 / 400 | 每回合 1 次不会被战斗破坏、可以攻击的场合必须作出攻击、看别的卡的诱发效果 |
| 机巧无双 八一八 | Karakuri Muso mdl 818 "Haipa" | 4 | 2100 / 1100 | 攻击的场合战斗阶段结束时变成守备表示、可以攻击的场合必须作出攻击、看别的卡的诱发效果 |
| 核成龙 | Koa'ki Meiru Drago | 4 | 1900 / 1600 | 双方不能把光属性或暗属性怪兽特殊召唤 |
| 核成魔神 华拉法 | Koa'ki Meiru Valafar | 8 | 3000 / 2100 | 这张卡不会被陷阱卡的效果破坏、这张卡可以把 1 只 `{ series := some "Koa'ki Meiru" }` 怪兽解放作上级召唤、贯穿 |
| 枪兵龙人 | Lancer Dragonute | 4 | 1500 / 1800 | 贯穿 |
| 长枪鳞虫 | Lancer Lindwurm | 4 | 1800 / 1200 | 贯穿 |
| 野蛮人1号 | Lava Battleguard | 5 | 1550 / 1800 | 自己场上的表侧表示的 `{ name := some "野蛮人2号" }` 怪兽每有 1 只攻击力上升 500 |
| 熔岩焚烧者 | Laval Burner | 5 | 2100 / 1000 | 召唤规则的特殊召唤（自己墓地有 3 种以上卡名不同的 `{ series := some "Laval" }` 怪兽） |
| 熔岩风神翼龙 | Laval Coatl | 2 | 1300 / 700 | 召唤规则的特殊召唤（自己墓地有 3 种以上卡名不同的 `{ series := some "Laval" }` 怪兽） |
| 枯鲽叶 替代鲽 | Leafplace Plaice | 3 | ? / ? | 对方墓地的卡每有 1 张攻击力和守备力上升 200 |
| 百足虫 | Leghul | 1 | 300 / 350 | 直接攻击 |
| 人狮兽 | Leotaur | 4 | 1500 / 1600 | 这张卡和通常怪兽以外的怪兽战斗的场合，伤害步骤内攻击力上升 500 |
| 圣构体 | Light Effigy | 4 | 1500 / 0 | 上级召唤 `{ attrs := [.light], normal := true }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 光芒使者 魔道士 | Lightray Madoor | 6 | 1200 / 3000 | 每回合 1 次不会被战斗破坏、召唤规则的特殊召唤（自己除外的卡里的 `{ attrs := [.light] }` 卡有 3 张以上） |
| 小奇美拉 | Little Chimera | 2 | 600 / 550 | 场上表侧表示的 `{ attrs := [.fire] }` 怪兽攻击力上升 500，场上表侧表示的 `{ attrs := [.water] }` 怪兽攻击力下降 400 |
| 失落守护者 | Lost Guardian | 4 | 100 / ? | 原本的守备力是自己除外状态的岩石族怪兽的数量 × 700 |
| 太阳之战士 | Luminous Soldier | 5 | 2100 / 1400 | 这张卡和暗属性的表侧表示怪兽战斗的场合，伤害步骤内攻击力上升 500 |
| 暗之精灵 卢娜 | Luna the Dark Spirit | 4 | 1600 / 1200 | 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.dark] }]`） |
| 机械王 | Machine King | 6 | 2200 / 2000 | 场上每有 1 只 `{ races := [.machine] }` 怪兽攻击力上升 100 |
| 机械王-原型 | Machine King Prototype | 3 | 1600 / 1500 | 场上每有 1 只 `{ races := [.machine] }` 怪兽（这张卡以外）攻击力和守备力上升 100 |
| 神机王 乌尔 | Machine Lord Ür | 4 | 1600 / 1500 | 可以向对方场上的全部怪兽各作 1 次攻击、这张卡进行的战斗中对方不受战斗伤害 |
| 狂暴恶魔 | Mad Archfiend | 4 | 1800 / 0 | 贯穿、看别的卡的诱发效果 |
| 猛进的剑角兽 | Mad Sword Beast | 4 | 1400 / 1200 | 贯穿 |
| 魔术女武神 | Magician's Valkyria | 4 | 1600 / 1800 | 对方不能选择这张卡以外的表侧表示的 `{ races := [.spellcaster] }` 怪兽作为攻击对象 |
| 摩诃毗卢 | Maha Vailo | 4 | 1550 / 1400 | 这张卡攻击力上升 500 × 这张卡装备着的装备卡的数量 |
| 光神机-轰龙 | Majestic Mech - Goryu | 8 | 2900 / 1800 | 这张卡可以把 1 只怪兽解放作上级召唤、贯穿 |
| 光神机-樱火 | Majestic Mech - Ohka | 6 | 2400 / 1400 | 这张卡可以不用解放作召唤 |
| 武僧大师 | Master Monk | 5 | 1900 / 1000 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（解放 1 只 `{ name := some "武僧战士" }` 怪兽）、两次攻击 |
| 奇袭的又佐 | Mataza the Zapper | 3 | 1300 / 800 | 两次攻击、控制权不能变更 |
| 机械猎犬 | Mechanical Hound | 7 | 2800 / 1500 | 自己没有手卡的场合，对方不能发动魔法卡 |
| 人鱼骑士 | Mermaid Knight | 4 | 1500 / 700 | 只要「海」在场上表侧表示存在，这张卡在同 1 次的战斗阶段中可以作 2 次攻击 |
| 水精鳞-深渊肺鱼兵 | Mermail Abysslung | 4 | 1200 / 1800 | 自己场上表侧表示的 `{ attrs := [.water], side := some .mine }` 怪兽攻击力上升 300、对方不能选择这张卡以外的表侧表示的 `{ attrs := [.water] }` 怪兽作为攻击对象 |
| 真红眼的凶星龙-流星之龙 | Meteor Dragon Red-Eyes Impact | 6 | 1800 / 2000 | 自己场上这张卡以外的表侧表示的 `{ series := some "Red-Eyes", side := some .mine }` 怪兽不会被战斗破坏、不会被效果破坏 |
| 金毛犼 | Milus Radiant | 1 | 300 / 250 | 场上表侧表示的 `{ attrs := [.earth] }` 怪兽攻击力上升 500，场上表侧表示的 `{ attrs := [.wind] }` 怪兽攻击力下降 400 |
| 似耳怪 | Mimimic | 3 | 300 / 300 | 召唤规则的特殊召唤（对方场上有怪兽、自己场上有表侧表示的 `{ minLevel := 3, maxLevel := 3 }` 怪兽，1 回合 1 次） |
| 幻影之龙 | Mirage Dragon | 4 | 1600 / 600 | 战斗阶段中对方不能发动陷阱卡 |
| 迷雾恶魔 | Mist Archfiend | 5 | 2400 / 0 | 这张卡可以不用解放作召唤 |
| 武僧战士 | Monk Fighter | 3 | 1300 / 1000 | 这张卡进行的战斗中自己不受战斗伤害 |
| 姆多拉 | Mudora | 4 | 1500 / 1800 | 自己墓地每有 1 只 `{ races := [.fairy] }` 怪兽攻击力上升 200 |
| 姆卡姆卡 | Muka Muka | 2 | 600 / 300 | 自己的手卡每有 1 张攻击力和守备力上升 300 |
| 魔法灯 | Mystic Lamp | 1 | 400 / 300 | 直接攻击 |
| 幻水龙 | Mythic Water Dragon | 8 | 1000 / 2000 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ attrs := [.earth] }` 怪兽，1 回合 1 次） |
| 自然竹笋 | Naturia Bamboo Shoot | 5 | 2000 / 2000 | 把「Naturia」怪兽解放作上级召唤的这张卡在场的场合，对方不能发动魔法·陷阱卡 |
| 自然豆一族 | Naturia Beans | 2 | 100 / 1200 | 每回合 1 次不会被战斗破坏、看别的卡的诱发效果 |
| 自然蜻蜓 | Naturia Dragonfly | 4 | 1200 / 400 | 自己墓地每有 1 只 `{ series := some "Naturia" }` 怪兽攻击力上升 200、和攻击力 2000 以上的怪兽战斗时不会被战斗破坏 |
| 新炎狱火源 | Neo Flamvell Origin | 2 | 500 / 200 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Flamvell", except := ["新炎狱火源"] }` 怪兽、而且对方墓地里的卡有不超过 3 张） |
| 新炎狱剑士 | Neo Flamvell Sabre | 4 | 1500 / 200 | 对方墓地的卡在 8 张以上的场合，这张卡攻击力下降 300；对方墓地的卡在 4 张以下的场合，这张卡攻击力上升 600 |
| 新空间侠·火焰甲虫 | Neo-Spacian Flare Scarab | 3 | 500 / 500 | 对方的魔法与陷阱区的卡（里侧表示的也算）每有 1 张攻击力上升 400 |
| 深夜急行骑士 | Night Express Knight | 10 | 3000 / 3000 | 不能从卡组特殊召唤、这张卡可以不用解放作召唤、用这个方法出场的话，原本的攻击力·守备力变成 0/3000 |
| 梦魇马 | Nightmare Horse | 2 | 500 / 400 | 直接攻击 |
| 圣骑士 高文 | Noble Knight Gawayn | 4 | 1900 / 500 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ attrs := [.light], normal := true }` 怪兽，只能表侧守备表示） |
| 后被称为龟的神 | Numen erat Testudo | 5 | 1800 / 0 | 双方不能把攻击力 1800 以下的怪兽特殊召唤 |
| 翻弄敌人的精灵剑士 | Obnoxious Celtic Guard | 4 | 1400 / 1200 | 和攻击力 1900 以上的怪兽战斗时不会被战斗破坏 |
| 巨口 | Ooguchi | 1 | 300 / 250 | 直接攻击 |
| 亲子玉米 | Papa-Corn | 4 | 1200 / 800 | 场上有场地魔法卡的场合，这张卡攻击力上升 1000 |
| 寄生体 壁虱 | Parasitic Ticky | 1 | ? / ? | 攻击力和守备力是场上的衍生物的数量 × 500 |
| 星间龙 秒差龙 | Parsec, the Interstellar Dragon | 8 | 800 / 800 | 自己场上有表侧表示的 `{ minLevel := 8, maxLevel := 8 }` 怪兽的场合，这张卡可以不用解放作召唤 |
| 月之女战士 | Penumbral Soldier Lady | 6 | 2100 / 1400 | 这张卡和光属性的表侧表示怪兽战斗的场合，伤害步骤内攻击力上升 1000 |
| 完美机械王 | Perfect Machine King | 8 | 2700 / 1500 | 场上每有 1 只 `{ races := [.machine] }` 怪兽（这张卡以外）攻击力上升 500 |
| 娱乐伙伴 时事秀舞者 | Performapal Revue Dancer | 3 | 800 / 1000 | 上级召唤 `{ series := some "Performapal" }` 怪兽的场合，这张卡可以作为 2 只的数量解放、召唤规则的特殊召唤（只有对方场上有怪兽） |
| 幻兽 野角驼鹿 | Phantom Beast Wild-Horn | 4 | 1700 / 0 | 贯穿 |
| 龙影鱼 雷龙鳐 | Phantom Dragonray Bronto | 4 | 1500 / 1000 | 再度召唤后原本的攻击力·守备力是 2300/1000、攻击的场合战斗阶段结束时变成守备表示 |
| 凤王兽 铠楼罗 | Phoenix Beast Gairuda | 6 | 2500 / 1200 | 这张卡攻击对方怪兽的场合，伤害步骤内攻击力上升 300 |
| 光子法阵师 | Photon Circle | 4 | 1000 / 1000 | 这张卡进行的战斗中自己受到的战斗伤害变成一半 |
| 光子粉碎者 | Photon Crusher | 4 | 2000 / 0 | 攻击的场合伤害步骤结束时变成守备表示 |
| 冰结界的修验者 | Pilgrim of the Ice Barrier | 4 | 1500 / 1000 | 和攻击力 1900 以上的怪兽战斗时不会被战斗破坏 |
| 漆黑的战士 狼人 | Pitch-Black Warwolf | 4 | 1600 / 600 | 战斗阶段中对方不能发动陷阱卡 |
| 强力侵略者 | Power Invader | 5 | 2200 / 0 | 对方场上有 2 只以上怪兽的场合，这张卡可以不用解放作召唤 |
| 强化调整龙 | Powered Tuner | 4 | 1400 / 1000 | 这张卡攻击力上升 500 × 场上的表侧表示的调整的数量 |
| 日珥手 | Prominence Hand | 4 | 600 / 2000 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ name := some "魔术手" }` 怪兽、或者自己场上有表侧表示的 `{ name := some "火焰手" }` 怪兽、或者自己场上有表侧表示的 `{ name := some "寒冰手" }` 怪兽） |
| 炎神机-紫龙 | Pyrotech Mech - Shiryu | 8 | 2900 / 1800 | 这张卡可以把 1 只怪兽解放作上级召唤、贯穿 |
| 凛天使 蔷薇之女王 | Queen Angel of Roses | 7 | 2400 / 1300 | 这张卡可以把 1 只 `{ races := [.plant] }` 怪兽解放作上级召唤 |
| 女王的影武者 | Queen's Double | 1 | 350 / 300 | 直接攻击 |
| 深海之怒 | Rage of the Deep Sea | 5 | 0 / 0 | 自己墓地每有 1 只 `{ races := [.fish, .seaSerpent, .aqua] }` 怪兽攻击力和守备力上升 500 |
| 急袭猛禽-鸣啭伯劳 | Raidraptor - Singing Lanius | 4 | 100 / 100 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ how := some .xyz }` 怪兽，1 回合 1 次） |
| 彩虹花 | Rainbow Flower | 2 | 400 / 500 | 直接攻击 |
| 复王龙EX | Re: EX | 4 | 1900 / 1200 | 这张卡和额外怪兽区的怪兽战斗的场合，伤害步骤内攻击力·守备力上升 800 |
| 再生僵尸 | Reborn Zombie | 4 | 1000 / 1600 | 自己没有手卡、这张卡攻击表示时不会被战斗破坏 |
| 真红眼暗龙 | Red-Eyes Darkness Dragon | 9 | 2400 / 2000 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（解放 1 只 `{ name := some "真红眼黑龙" }` 怪兽）、自己墓地每有 1 只 `{ races := [.dragon] }` 怪兽攻击力上升 300 |
| 火箭弹跳手 | Rocket Jumper | 3 | 1000 / 800 | 对方场上只有守备表示的怪兽的场合，这张卡可以直接攻击 |
| 蔷薇之魔女 | Rose Witch | 4 | 1600 / 1000 | 上级召唤 `{ races := [.plant] }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 剑角甲虫 | Saber Beetle | 6 | 2400 / 600 | 贯穿 |
| 冰结界的神精灵 | Sacred Spirit of the Ice Barrier | 4 | 1600 / 1200 | 不能特殊召唤 |
| 限界龙 施瓦西龙 | Schwarzschild Limit Dragon | 8 | 2000 / 0 | 召唤规则的特殊召唤（对方场上有攻击力 2000 以上的怪兽） |
| 冰结界的御庭番 | Secret Guards of the Ice Barrier | 2 | 100 / 1600 | 自己场上表侧表示的 `{ series := some "Ice Barrier", side := some .mine }` 怪兽不能成为对方的怪兽的效果的对象 |
| 异形的从者 | Servant of Catabolism | 3 | 700 / 500 | 直接攻击 |
| 影之食尸鬼 | Shadow Ghoul | 5 | 1600 / 1300 | 自己墓地每有 1 只 `{}` 怪兽攻击力上升 100 |
| 暗之住人 暗影杀手 | Shadowslayer | 4 | 1400 / 200 | 对方场上的怪兽都是守备表示的场合，这张卡可以直接攻击 |
| 粘鲨印鱼 | Shark Stickers | 3 | 200 / 1000 | 不能作为同调素材、把自己特殊召唤的效果 |
| 触腕鲨 | Sharkraken | 6 | 2400 / 2100 | 召唤规则的特殊召唤（解放 1 只 `{ attrs := [.water] }` 怪兽） |
| 盾翼怪鸟 | Shield Wing | 2 | 0 / 900 | 每回合 2 次不会被战斗破坏 |
| 光道圣灵 夏尔 | Shire, Lightsworn Spirit | 3 | 400 / 1400 | 这张卡攻击力上升 300 × 自己墓地的卡名不同的「Lightsworn」怪兽的数量 |
| 小走鹃 | Sonic Chick | 1 | 300 / 300 | 和攻击力 1900 以上的怪兽战斗时不会被战斗破坏 |
| 吸收精气的骨塔 | Soul-Absorbing Bone Tower | 3 | 400 / 1500 | 自己场上有这张卡以外的表侧表示的 `{ races := [.zombie] }` 怪兽存在的场合，对方不能选择这张卡作为攻击对象、看别的卡的诱发效果 |
| 长枪龙 | Spear Dragon | 4 | 1900 / 0 | 攻击的场合伤害步骤结束时变成守备表示、贯穿 |
| 旗鱼战士 | Spearfish Soldier | 4 | 1700 / 1100 | 自己除外状态每有 1 只 `{ races := [.fish, .seaSerpent, .aqua] }` 怪兽攻击力上升 100 |
| 魔法攻击士 | Spell Striker | 3 | 600 / 200 | 召唤规则的特殊召唤（从自己墓地除外 `[{ sort := .spell none }]`）、直接攻击、这张卡进行的战斗中自己不受战斗伤害 |
| 刺鱼人 | Spined Gillman | 3 | 1300 / 0 | 自己场上表侧表示的 `{ races := [.fish, .seaSerpent, .aqua], side := some .mine }` 怪兽攻击力上升 400 |
| 炎之精灵 伊夫里特 | Spirit of Flames | 4 | 1700 / 1000 | 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.fire] }]`）、自己的战斗阶段，这张卡攻击力上升 300 |
| 海星小子 | Star Boy | 2 | 550 / 500 | 场上表侧表示的 `{ attrs := [.water] }` 怪兽攻击力上升 500，场上表侧表示的 `{ attrs := [.fire] }` 怪兽攻击力下降 400 |
| 星尘小龙 | Stardust Xiaolong | 1 | 100 / 100 | 每回合 1 次不会被战斗破坏、把自己特殊召唤的效果 |
| 蒸汽机人 | Steamroid | 4 | 1800 / 1800 | 这张卡被对方怪兽攻击的场合，伤害步骤内攻击力下降 500；这张卡攻击对方怪兽的场合，伤害步骤内攻击力上升 500 |
| 侵入魔鬼万能态 | Steelswarm Genome | 2 | 1000 / 0 | 上级召唤 `{ series := some "Steelswarm" }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 未知青蛙 | Submarine Frog | 2 | 1200 / 600 | 贯穿 |
| 超重武者 大草鞋-G | Superheavy Samurai Big Waraji | 5 | 800 / 1800 | 上级召唤 `{ races := [.machine] }` 怪兽的场合，这张卡可以作为 2 只的数量解放、召唤规则的特殊召唤（自己墓地里的 `{ sort := .spellTrap }` 卡一张都没有，之后这回合自己不能特殊召唤（除了 `{ series := some "Superheavy Samurai" }` 以外）） |
| 雷帝神 | Susa Soldier | 4 | 2000 / 1600 | 不能特殊召唤、给与对方的战斗伤害变成一半 |
| 野蛮人2号 | Swamp Battleguard | 5 | 1800 / 1500 | 自己场上的表侧表示的 `{ name := some "野蛮人1号" }` 怪兽每有 1 只攻击力上升 500 |
| 疾风之暗黑骑士 盖亚 | Swift Gaia the Fierce Knight | 7 | 2300 / 2100 | 这张卡是自己唯一的手卡的场合，这张卡可以不用解放作召唤 |
| 同调磁铁头 | Synchro Magnet | 3 | 1000 / 600 | 不能通常召唤、把自己特殊召唤的效果 |
| 科技属 推进盗龙 | T.G. Booster Raptor | 1 | 400 / 300 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "T.G." }` 怪兽，1 回合 1 次） |
| 科技属 突冲犀牛 | T.G. Rush Rhino | 4 | 1600 / 800 | 这张卡攻击的场合，伤害步骤内攻击力上升 400 |
| 科技属 突击兵 | T.G. Striker | 2 | 800 / 0 | 召唤规则的特殊召唤（只有对方场上有怪兽） |
| 华丽的潜入工作员 | Tactical Espionage Expert | 3 | 1300 / 1200 | 召唤成功时陷阱卡不能发动 |
| 樱姬 塔利亚 | Talaya, Princess of Cherry Blossoms | 8 | 2800 / 1200 | 场上这张卡以外的表侧表示的 `{ races := [.plant] }` 怪兽不会被效果破坏、自己场上每有 1 只 `{ races := [.plant] }` 怪兽攻击力上升 100 |
| 过迟的兽人 | Tardy Orc | 4 | 2200 / 0 | 这张卡在通常召唤的回合不能攻击 |
| 天下人 紫炎 | Tenkabito Shien | 4 | 1500 / 1000 | 这张卡不受陷阱卡的效果影响 |
| 转身天使 | Tenshin | 2 | 800 / 100 | 自己场上每有 1 只 `{ minLevel := 2, maxLevel := 2 }` 怪兽攻击力上升 400 |
| 曾被称为神的龟 | Testudo erat Numen | 1 | 0 / 1800 | 双方不能把攻击力 1800 以上的怪兽特殊召唤 |
| 累加器人 | The Accumulator | 1 | 0 / 0 | 攻击力上升场上的连接怪兽的连接标记合计 × 300 |
| 计算器人 | The Calculator | 2 | ? / 0 | 攻击力是自己场上表侧表示的怪兽的等级合计 × 300 |
| 测量器人 | The Calibrator | 4 | 1500 / 1500 | 攻击力上升对方场上的超量怪兽的阶级合计 × 300 |
| 魔导电子巨人 | The Fiend Megacyber | 6 | 2200 / 1200 | 召唤规则的特殊召唤（对方场上的怪兽比自己多 2 只以上） |
| 白骨夫人 | The Lady in Wight | 3 | 0 / 2200 | 场上同名卡以外的表侧表示的 `{ races := [.zombie], minLevel := 1, maxLevel := 3 }` 怪兽不会被战斗破坏、场上同名卡以外的表侧表示的 `{ races := [.zombie], minLevel := 1, maxLevel := 3 }` 怪兽不受魔法·陷阱卡的效果影响、这张卡在墓地存在的场合，卡名当作「白骨」使用 |
| 幻影骑士团 无声靴 | The Phantom Knights of Silent Boots | 3 | 200 / 1200 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "The Phantom Knights" }` 怪兽，1 回合 1 次）、墓地发动的效果 |
| 岩之精灵 泰坦 | The Rock Spirit | 4 | 1700 / 1000 | 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.earth] }]`）、对方的战斗阶段，这张卡攻击力上升 300 |
| 诡术师 | The Tricky | 5 | 2000 / 1200 | 召唤规则的特殊召唤（丢弃 1 张手卡） |
| 特洛伊木马 | The Trojan Horse | 4 | 1600 / 1200 | 上级召唤 `{ attrs := [.earth] }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 底比斯的梦魇 | Theban Nightmare | 4 | 1500 / 500 | 自己的手卡和魔法与陷阱区都没有卡的场合，这张卡攻击力上升 1500 |
| 千眼卵鱼 | Thousand-Eyes Jellyfish | 5 | 300 / 2100 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（解放 1 只 `{ name := some "海洋怪鱼卫士" }` 怪兽） |
| 领跑者 | Top Runner | 4 | 1100 / 800 | 自己场上的 `{ side := some .mine, type := some .synchro }` 怪兽攻击力上升 600 |
| 鱼雷鱼 | Torpedo Fish | 3 | 1000 / 1000 | 只要「海」在场上表侧表示存在，这张卡不受魔法卡的效果影响 |
| 陷阱吞噬者 | Trap Eater | 4 | 1900 / 1600 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（把对方场上 1 张表侧表示的 `{ sort := .trap none }` 送去墓地） |
| 对流气圈鸟 | Troposphere | 6 | 2400 / 2000 | 这张卡上级召唤的场合，解放的怪兽必须是鸟兽族怪兽、这张卡不受陷阱卡的效果影响 |
| 双剑破坏者 | Twin-Sword Marauder | 4 | 1600 / 1000 | 贯穿、向守备表示怪兽攻击的场合，只再 1 次可以继续攻击 |
| 双头猛兽 | Twinheaded Beast | 6 | 1700 / 1900 | 两次攻击 |
| 无限恐龙 | Tyranno Infinity | 4 | ? / 0 | 原本的攻击力是自己除外状态的恐龙族怪兽的数量 × 1000 |
| 究极昆虫 LV1 | Ultimate Insect LV1 | 1 | 0 / 0 | 这张卡不受魔法卡的效果影响 |
| 究极恐兽 | Ultimate Tyranno | 8 | 3000 / 2200 | 可以向对方场上的全部怪兽各作 1 次攻击、自己场上有可以攻击的「究极恐兽」的场合，别的怪兽不能攻击 |
| 髭须鮟鱇 | Unshaven Angler | 4 | 1500 / 1600 | 上级召唤 `{ attrs := [.water] }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 虚无魔人 | Vanity's Fiend | 6 | 2400 / 1200 | 不能特殊召唤、双方不能特殊召唤怪兽 |
| 虚无之统括者 | Vanity's Ruler | 8 | 2500 / 1600 | 不能特殊召唤、对方不能特殊召唤怪兽 |
| V形蛇T301 | Vic Viper T301 | 4 | 1200 / 800 | 自己场上表侧表示的其他 `{ attrs := [.light], races := [.machine], side := some .mine }` 怪兽攻击力上升 1200、把自己特殊召唤的效果 |
| 恶龙 | Vice Dragon | 5 | 2000 / 2400 | 召唤规则的特殊召唤（只有对方场上有怪兽）、用这个方法出场的话，原本的攻击力·守备力变成 1000/1200 |
| 大日充能者 | Vylon Charger | 4 | 1000 / 1000 | 自己场上表侧表示的 `{ attrs := [.light], side := some .mine }` 怪兽攻击力上升 300 × 这张卡装备着的装备卡的数量 |
| 暴风小僧 | Whirlwind Prodigy | 4 | 1500 / 1600 | 上级召唤 `{ attrs := [.wind] }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 风构体 | Wind Effigy | 4 | 1800 / 200 | 上级召唤 `{ attrs := [.wind], normal := true }` 怪兽的场合，这张卡可以作为 2 只的数量解放 |
| 见习魔女 | Witch's Apprentice | 2 | 550 / 500 | 场上表侧表示的 `{ attrs := [.dark] }` 怪兽攻击力上升 500，场上表侧表示的 `{ attrs := [.light] }` 怪兽攻击力下降 400 |
| 森之住人 乌丹 | Wodan the Resident of the Forest | 3 | 900 / 1200 | 攻击力上升 100 × 场上表侧表示的植物族怪兽的数量 |
| XX-剑士 加德斯特莱克 | XX-Saber Gardestrike | 5 | 2100 / 1400 | 召唤规则的特殊召唤（自己墓地里的 `{ series := some "X-Saber" }` 卡有 2 张以上、而且自己场上没有怪兽） |
| 深绿之魔弓使 | Arcane Archer of the Forest | 3 | 900 / 1400 | 自己场上有这张卡以外的表侧表示的 `{ races := [.plant] }` 怪兽存在的场合，对方不能选择这张卡作为攻击对象 |
| 武装龙 LV10 | Armed Dragon LV10 | 10 | 3000 / 2000 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（解放 1 只 `{ name := some "武装龙 LV7" }` 怪兽） |
| 狱落鸟 | Bird of Paradise Lost | 8 | 2700 / 1500 | 自己墓地的调整每有 1 张攻击力和守备力上升 100 |
| 黑羽-疾风之盖尔 | Blackwing - Gale the Whirlwind | 3 | 1300 / 400 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Blackwing", except := ["黑羽-疾风之盖尔"] }` 怪兽） |
| 混沌巫师 | Chaos Sorcerer | 6 | 2300 / 2000 | 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.light] }, { attrs := [.dark] }]`） |
| 光波翼机 | Cipher Wing | 4 | 1400 / 1200 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Cipher" }` 怪兽） |
| 母脑鱼 | Cranium Fish | 6 | 2400 / 1000 | 召唤规则的特殊召唤（解放 1 只 `{ name := some "海洋怪鱼卫士" }` 怪兽） |
| 暗黑武装龙 | Dark Armed Dragon | 7 | 2800 / 1000 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（自己墓地里的 `{ attrs := [.dark] }` 卡有正好 3 张） |
| 堕天使 迪赛尔 | Darklord Desire | 10 | 3000 / 2800 | 不能特殊召唤、这张卡可以把 1 只 `{ races := [.fairy] }` 怪兽解放作上级召唤（盖放也可以） |
| 堕天使 杰拉特 | Darklord Zerato | 8 | 2800 / 2300 | 自己墓地有 4 种以上卡名不同的 `{ attrs := [.dark] }` 怪兽的场合，这张卡可以把 1 只 `{ attrs := [.dark] }` 怪兽解放作上级召唤 |
| 荒漠龙卷怪 | Desert Twister | 6 | 2300 / 2000 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.wind] }, { attrs := [.wind] }, { attrs := [.earth] }]`） |
| 紫炎的老中 缘 | Enishi, Shien's Chancellor | 6 | 2200 / 1200 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ series := some "Six Samurai" }, { series := some "Six Samurai" }]`） |
| 冰炎之双龙 | Frost and Flame Dragon | 6 | 2300 / 2000 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.fire] }, { attrs := [.water] }, { attrs := [.water] }]`） |
| 上弦式神 | Gearspring Spirit | 8 | 100 / 100 | 不能通常召唤、召唤规则的特殊召唤（自己墓地有怪兽、都满足 `{ races := [.machine] }`） |
| 机关傀儡-齿轮变速者 | Gimmick Puppet Gear Changer | 1 | 100 / 100 | 不能从卡组特殊召唤 |
| 阳炎兽 骏鹰 | Hazy Flame Hyppogrif | 6 | 2100 / 200 | 这张卡不能成为对方的效果的对象 |
| 裁决之龙 | Judgment Dragon | 8 | 3000 / 2600 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（自己墓地有 4 种以上卡名不同的 `{ series := some "Lightsworn" }` 怪兽） |
| 红莲魔斗士 | Knight of the Red Lotus | 6 | 2100 / 1800 | 召唤规则的特殊召唤（自己墓地里的 `{ normal := true }` 卡有正好 3 张，从自己墓地除外 `[{ normal := true }, { normal := true }]`） |
| 启动炮司令官 | Launcher Commander | 4 | 1700 / 1200 | 自己场上表侧表示的其他 `{ races := [.cyberse], side := some .mine }` 怪兽攻击力·守备力上升 300 |
| 机海龙 蛇颈龙 | Mecha Sea Dragon Plesion | 5 | 2300 / 1800 | 自己场上有表侧表示的 `{ races := [.seaSerpent] }` 怪兽的场合，这张卡可以不用解放作召唤 |
| 自然飞蝇 | Naturia Fruitfly | 3 | 800 / 1500 | 对方场上表侧表示的 `{ side := some .opp }` 怪兽攻击力·守备力下降 300 × 自己场上的「Naturia」怪兽的数量 |
| 贯通海鳝 | Piercing Moray | 4 | 1500 / 500 | 贯穿 |
| 原生蝴蝶 | Primitive Butterfly | 5 | 1200 / 900 | 召唤规则的特殊召唤（自己场上没有怪兽） |
| 交换蛙 | Substitoad | 1 | 100 / 2000 | 场上表侧表示的 `{ series := some "Frog" }` 怪兽不会被战斗破坏 |
| 暗黑创世神 | The Dark Creator | 8 | 2300 / 3000 | 不能通常召唤、召唤规则的特殊召唤（自己墓地里的 `{ attrs := [.dark] }` 卡有 5 张以上、而且自己场上没有怪兽） |
| 超热血球儿 | Ultimate Baseball Kid | 3 | 500 / 1000 | 场上每有 1 只 `{ attrs := [.fire] }` 怪兽（这张卡以外）攻击力上升 1000 |
| 树海的射手 | Woodland Archer | 3 | 1400 / 1300 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（自己墓地里的 `{ normal := true }` 卡有 2 张以上） |
| 异虫王 | Worm King | 8 | 2700 / 1100 | 这张卡可以把 1 只 `{ races := [.reptile], series := some "Worm" }` 怪兽解放作上级召唤 |
| 天空骑士 珀耳修斯 | Airknight Parshath | 5 | 1900 / 1400 | 贯穿 |
| 荒魂 | Aratama | 4 | 800 / 1800 | 不能特殊召唤 |
| 巨大钻土虫 | Aztekipede, the Worm Warrior | 4 | 1900 / 400 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ races := [.insect] }]`） |
| 燃烧拳击手 护头拳手 | Battlin' Boxer Headgeared | 4 | 1000 / 1800 | 这张卡攻击表示时每回合 1 次不会被战斗破坏 |
| 暗黑龙 坍缩星蛇 | Black Dragon Collapserpent | 4 | 1800 / 1700 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.light] }]`，1 回合 1 次） |
| 黑羽-极北之布利扎德 | Blackwing - Blizzard the Far North | 2 | 1300 / 0 | 不能特殊召唤 |
| 黑羽-沙尘之哈麦丹 | Blackwing - Harmattan the Dust | 2 | 800 / 800 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Blackwing", except := ["黑羽-沙尘之哈麦丹"] }` 怪兽，1 回合 1 次） |
| 黑羽-突风之颪 | Blackwing - Oroshi the Squall | 1 | 400 / 600 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Blackwing", except := ["黑羽-突风之颪"] }` 怪兽，1 回合 1 次） |
| 积木蜘蛛 | Block Spider | 1 | 0 / 100 | 对方不能选择这张卡以外的表侧表示的 `{ races := [.insect] }` 怪兽作为攻击对象 |
| 电子界白帽客 | Cyberse White Hat | 6 | 1800 / 2400 | 召唤规则的特殊召唤（自己场上有 2 只以上同种族的表侧表示怪兽，1 回合 1 次） |
| 沙尘之恶灵 | Dark Dust Spirit | 6 | 2200 / 1800 | 不能特殊召唤 |
| 文具电子人002 | Deskbot 002 | 2 | 500 / 500 | 自己场上表侧表示的其他 `{ races := [.machine], side := some .mine }` 怪兽攻击力·守备力上升 500 |
| 恶魔铲土虫 | Doom Dozer | 8 | 2800 / 2600 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ races := [.insect] }, { races := [.insect] }]`） |
| 双头鲨 | Double Shark | 4 | 1200 / 1600 | 两次攻击 |
| 钻头藤壶 | Drill Barnacle | 3 | 300 / 0 | 直接攻击 |
| 元素龙 | Element Dragon | 4 | 1500 / 1200 | 场上有炎属性怪兽的场合，这张卡攻击力上升 500 |
| 茫漠的死者 | Endless Decay | 5 | ? / 0 | 召唤规则的特殊召唤（自己的基本分在 2000 以下） |
| 凤凰 | Fenghuang | 6 | 2100 / 1800 | 不能特殊召唤 |
| 命运女郎·沃特莉 | Fortune Lady Water | 4 | ? / ? | 攻击力和守备力是这张卡的等级 × 300 |
| 不死之炎鸟 | Fushi No Tori | 4 | 1200 / 0 | 不能特殊召唤 |
| 齿轮齿轮加速人 | Geargiaccelerator | 4 | 1400 / 800 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ series := some "Geargia" }` 怪兽，只能表侧守备表示） |
| 二重士兵 | Gemini Soldier | 2 | 500 / 300 | 每回合 1 次不会被战斗破坏 |
| 基冈提斯 | Gigantes | 4 | 1900 / 1300 | 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.earth] }]`） |
| 隆隆隆巨人 | Gogogo Giant | 4 | 2000 / 0 | 攻击的场合战斗阶段结束时变成守备表示 |
| 刚鬼 闪光斧踢蝎 | Gouki Riscorpio | 5 | 2300 / 0 | 自己场上的怪兽全部是表侧表示的 `{ series := some "Gouki" }` 怪兽（没有怪兽也可以）的场合，这张卡可以不用解放作召唤 |
| 地灵神 格兰索尔 | Grandsoil the Elemental Lord | 8 | 2800 / 2200 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（自己墓地里的 `{ attrs := [.earth] }` 卡有正好 5 张） |
| 伟大天狗 | Great Long Nose | 5 | 1900 / 1700 | 不能特殊召唤 |
| 阳炎兽 刻耳柏洛斯 | Hazy Flame Cerbereus | 6 | 2000 / 200 | 这张卡不能成为对方的效果的对象、这张卡可以不用解放作召唤、用这个方法出场的话，原本的攻击力·守备力变成 1000/200 |
| 英豪挑战者 强袭之戟兵 | Heroic Challenger - Assault Halberd | 4 | 1800 / 200 | 贯穿、召唤规则的特殊召唤（只有对方场上有怪兽） |
| 火之迦具土 | Hino-Kagu-Tsuchi | 8 | 2800 / 2900 | 不能特殊召唤 |
| 因菲尔诺 | Inferno | 4 | 1100 / 1900 | 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.fire] }]`） |
| 翡翠骑士 | Jade Knight | 4 | 1000 / 1800 | 这张卡攻击表示时，自己场上攻击力 1200 以下的表侧表示的 `{ races := [.machine], side := some .mine }` 怪兽不会被陷阱卡的效果破坏 |
| 穿孔重机 凿岩台车 | Jumbo Drill | 4 | 1800 / 100 | 贯穿、攻击的场合伤害步骤结束时变成守备表示 |
| 机巧商人 一七七 | Karakuri Merchant mdl 177 "Inashichi" | 2 | 500 / 1500 | 可以攻击的场合必须作出攻击、看别的卡的诱发效果 |
| 机巧忍者 九一九 | Karakuri Ninja mdl 919 "Kuick" | 4 | 1700 / 1500 | 可以攻击的场合必须作出攻击、看别的卡的诱发效果 |
| 机巧兵 二三六 | Karakuri Soldier mdl 236 "Nisamu" | 4 | 1400 / 200 | 可以攻击的场合必须作出攻击、看别的卡的诱发效果 |
| 机巧参谋 二四八 | Karakuri Strategist mdl 248 "Nishipachi" | 3 | 500 / 1600 | 可以攻击的场合必须作出攻击、看别的卡的诱发效果 |
| 熔岩枪杖手 | Laval Lancelord | 6 | 2100 / 200 | 这张卡可以不用解放作召唤 |
| 真六武众-阴鬼 | Legendary Six Samurai - Kageki | 3 | 200 / 2000 | 自己场上有「Six Samurai」（卡名和这张卡不同）怪兽的场合，这张卡攻击力上升 1500 |
| 真六武众-竹刀 | Legendary Six Samurai - Shinai | 3 | 1500 / 1500 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ name := some "真六武众-瑞穂" }` 怪兽） |
| 磨破罗魏 | Maharaghi | 4 | 1200 / 1700 | 不能特殊召唤 |
| 威风妖怪·乌 | Majespecter Crow - Yata | 4 | 1000 / 1500 | 这张卡不能成为对方的效果的对象、不会被对方的效果破坏 |
| 威风妖怪·狸 | Majespecter Raccoon - Bunbuku | 3 | 1200 / 900 | 这张卡不能成为对方的效果的对象、不会被对方的效果破坏 |
| 冲锋陷阵的队长 | Marauding Captain | 3 | 1200 / 400 | 对方不能选择这张卡以外的表侧表示的 `{ races := [.warrior] }` 怪兽作为攻击对象 |
| 棉花糖 | Marshmallon | 3 | 300 / 500 | 不会被战斗破坏 |
| 机皇兵 神陆一型 | Meklord Army of Granel | 4 | 1600 / 1200 | 场上每有 1 只 `{ series := some "Meklord" }` 怪兽（这张卡以外）攻击力上升 100 |
| 机皇兵 神空一型 | Meklord Army of Skiel | 4 | 1200 / 1000 | 场上每有 1 只 `{ series := some "Meklord" }` 怪兽（这张卡以外）攻击力上升 200 |
| 月之魔术师 | Moon Magician | 4 | 1800 / 1500 | 召唤规则的特殊召唤（对方的怪兽区里的 `{ how := some .xyz }` 卡有 1 张以上，1 回合 1 次） |
| 谜之剑士 LV4 | Mystic Swordsman LV4 | 4 | 1900 / 1600 | 这张卡不能通常召唤，可以盖放 |
| 龙宫之姬 | Otohime | 3 | 0 / 100 | 不能特殊召唤 |
| 光灵神 福斯奥拉热 | Phosphorage the Elemental Lord | 8 | 2800 / 2200 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（自己墓地里的 `{ attrs := [.light] }` 卡有正好 5 张） |
| 光子剑齿虎 | Photon Sabre Tiger | 3 | 2000 / 300 | 自己场上没有别的同名怪兽的场合，这张卡攻击力下降 800 |
| 棘之妖精 | Prickle Fairy | 4 | 300 / 2000 | 对方不能选择这张卡以外的表侧表示的 `{ races := [.insect] }` 怪兽作为攻击对象 |
| 灰灭都的巫女 | Priestess of the Ashened City | 4 | 1200 / 1300 | 召唤规则的特殊召唤（自己的魔法与陷阱区、对方的魔法与陷阱区里的 `{ name := some "灰灭之都 奥布西地暮", sort := .spell none }` 卡有 1 张以上，1 回合 1 次） |
| 逆卷的炎之精灵 | Raging Flame Sprite | 3 | 100 / 200 | 直接攻击 |
| 废铁破坏者 | Scrap Breaker | 6 | 2100 / 700 | 召唤规则的特殊召唤（对方场上有 1 只以上怪兽） |
| 幻奏的歌姬 索萝 | Solo the Melodious Songstress | 4 | 1600 / 1000 | 召唤规则的特殊召唤（只有对方场上有怪兽） |
| 鱼叉鲨 | Spear Shark | 4 | 1600 / 1400 | 贯穿 |
| 疾行机人 贝陀螺集合体 | Speedroid Terrortop | 3 | 1200 / 600 | 召唤规则的特殊召唤（自己场上没有怪兽） |
| 卫星闪灵·蓝色喷流灵 | Spright Blue | 2 | 1100 / 1000 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ only := some (.levelRank 2) }` 怪兽，1 回合 1 次） |
| 卫星闪灵·喷流灵 | Spright Jet | 2 | 1300 / 700 | 召唤规则的特殊召唤（自己场上有表侧表示的 `{ only := some (.levelRank 2) }` 怪兽，1 回合 1 次） |
| 超重武者 磁石-Q | Superheavy Samurai Magnet | 4 | 900 / 1900 | 对方不能选择这张卡以外的怪兽作为攻击对象 |
| 超重武者 天秤B-N | Superheavy Samurai Scales | 4 | 800 / 1800 | 召唤规则的特殊召唤（对方场上有 2 只以上怪兽、而且自己场上没有怪兽） |
| 剑式阴极雷火沸动机 | Sword Ryzeal | 4 | 1500 / 200 | 召唤规则的特殊召唤（自己的怪兽区、自己墓地里的 `{ series := some "Ryzeal" }` 卡有 1 张以上，1 回合 1 次，之后这回合自己不能从额外卡组特殊召唤（除了 `{ how := some .xyz, only := some (.levelRank 4) }` 以外）） |
| 同调克隆共鸣者 | Synkron Resonator | 1 | 100 / 100 | 召唤规则的特殊召唤（自己的怪兽区、对方的怪兽区里的 `{ how := some .synchro }` 卡有 1 张以上，1 回合 1 次） |
| 玩具骑士 | Toy Knight | 4 | 200 / 1200 | 不能从卡组特殊召唤、召唤规则的特殊召唤（对方场上的怪兽比自己多） |
| 月读命 | Tsukuyomi | 4 | 1100 / 1400 | 不能特殊召唤 |
| 夜蔷薇之骑士 | Twilight Rose Knight | 3 | 1000 / 1000 | 对方不能选择这张卡以外的表侧表示的 `{ races := [.plant] }` 怪兽作为攻击对象 |
| 暗灵神 翁布雷密拉热 | Umbramirage the Elemental Lord | 8 | 2800 / 2200 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（自己墓地里的 `{ attrs := [.dark] }` 卡有正好 5 张） |
| 女武神三女 | Valkyrie Dritte | 4 | 1000 / 1600 | 这张卡攻击力上升 200 × 对方除外状态的怪兽的数量 |
| 魔装战士 风龙 | Ventdra, the Empowered Warrior | 5 | 2000 / 800 | 直接攻击 |
| 电气眼镜王蛇 | Wattcobra | 4 | 1000 / 500 | 直接攻击 |
| 电气长颈鹿 | Wattgiraffe | 4 | 1200 / 100 | 直接攻击 |
| 电气金毛鼹 | Wattmole | 3 | 0 / 100 | 两次攻击 |
| 辉白龙 暴源翼龙 | White Dragon Wyverburster | 4 | 1700 / 1800 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.dark] }]`，1 回合 1 次） |
| 风灵神 温德罗斯 | Windrose the Elemental Lord | 8 | 2800 / 2200 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（自己墓地里的 `{ attrs := [.wind] }` 卡有正好 5 张） |
| XX-剑士 加尔塞姆 | XX-Saber Garsem | 4 | 1400 / 400 | 自己场上每有 1 只 `{ series := some "X-Saber" }` 怪兽攻击力上升 200 |
| 夜叉 | Yaksha | 4 | 1900 / 1500 | 不能特殊召唤 |
| 八俣大蛇 | Yamata Dragon | 7 | 2600 / 3100 | 不能特殊召唤 |
| 大和神 | Yamato-no-Kami | 6 | 2200 / 1200 | 不能通常召唤、只能用召唤规则特殊召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ only := some .spirit }]`） |
| 八汰乌 | Yata-Garasu | 2 | 200 / 100 | 不能特殊召唤 |
| 暗黑英雄 尸魔侠 | Zombyra the Dark | 4 | 2100 / 500 | 不能直接攻击 |
| 混沌战士 -开辟的使者- | Black Luster Soldier - Envoy of the Beginning | 8 | 3000 / 2500 | 不能通常召唤、召唤规则的特殊召唤（从自己墓地除外 `[{ attrs := [.light] }, { attrs := [.dark] }]`） |

### 二重怪兽

也列在效果怪兽和下面别的表里（按再度召唤之后得到的效果）。

| 卡名 | 英文名 | 等级 | 攻 / 守 |
|---|---|---|---|
| 骑士 迪·格雷法 | Knight Day Grepher | 4 | 1700 / 1600 |
| 炎妖蝶 维尔普斯 | Blazewing Butterfly | 4 | 1500 / 1500 |
| 化合兽 氢素鹰 | Chemicritter Hydron Hawk | 2 | 1400 / 700 |
| 未来侍 | Future Samurai | 4 | 1600 / 1200 |
| 宝石骑士·琥珀 | Gem-Knight Amber | 4 | 1600 / 1400 |
| 宝石骑士·堇青 | Gem-Knight Iolite | 4 | 1300 / 2000 |
| 巨型植物 | Gigaplant | 6 | 2400 / 1200 |
| 龙王之圣刻印 | Hieratic Seal of the Dragon King | 6 | 0 / 0 |
| 灼热王 派隆 | King Pyron | 5 | 1500 / 500 |
| 宝石骑士·红缟 | Gem-Knight Sardonyx | 4 | 1800 / 900 |
| 幸运之吹笛人 | Lucky Pied Piper | 4 | 1500 / 500 |
| 古代的机械骑士 | Ancient Gear Knight | 4 | 1800 / 500 |
| 地狱帝王龙 | Chthonian Emperor Dragon | 6 | 2400 / 1500 |
| 黎明守卫者 | Dawnbreak Gardna | 3 | 1500 / 500 |
| 二重枪兵 | Gemini Lancer | 4 | 1800 / 1400 |
| 巨人 果戈尔 | Goggle Golem | 4 | 1500 / 500 |
| 贵甲螳螂 | Grasschopper | 5 | 2350 / 1000 |
| 真红眼的凶星龙-流星之龙 | Meteor Dragon Red-Eyes Impact | 6 | 1800 / 2000 |
| 龙影鱼 雷龙鳐 | Phantom Dragonray Bronto | 4 | 1500 / 1000 |
| 二重士兵 | Gemini Soldier | 2 | 500 / 300 |

### 手坑

| 卡名 | 英文名 | 等级 | 攻 / 守 | 时点 | `Effect` |
|---|---|---|---|---|---|
| 正义盟军 周期解读虫 | Ally of Justice Cycle Reader | 3 | 1000 / 1000 | 没有条件 | `.banishGraves { attrs := [.light] } 2` |
| 护罩共鸣者 | Barrier Resonator | 1 | 300 / 800 | 没有条件 | `.ward (.one { type := some .tuner, side := some .mine } false) [{ battle := true, calm := true }]` |
| D.D.乌鸦 | D.D. Crow | 1 | 100 / 100 | 没有条件 | `.banishGrave { sort := .any }` |
| 羽翼棉花 | Hanewata | 1 | 200 / 300 | 没有条件 | `.relief { hurt := some { battle := false } }` |
| 英豪挑战者 剑盾兵 | Heroic Challenger - Swordshield | 4 | 0 / 2000 | 没有条件，自己场上有「Heroic」怪兽 | `.relief { avoid := true, field := some ({ series := some "Heroic" }, { battle := true }) }` |
| 栗子球 | Kuriboh | 1 | 300 / 200 | 伤害计算时 | `.noBattleDamage` |
| 红莲守卫者 | Red Gardna | 4 | 0 / 2000 | 对方把卡或者卡的效果发动时，自己场上有「Red Dragon Archfiend」怪兽 | `.ward (.field { faceDown := true }) [{ destroy := true, foe := true }]` |
| 速攻稻草人 | Swift Scarecrow | 1 | 0 / 0 | 对方怪兽宣言直接攻击时 | `.negateAttack true .none false` |

### 从手卡发动的起动效果的怪兽

| 卡名 | 英文名 | 等级 | 攻 / 守 | `Effect` | 1 回合 1 次 |
|---|---|---|---|---|---|
| 爆裂兽 | Assault Beast | 4 | 1900 / 1200 | `.search { name := some "爆裂模式", sort := .trap none } false false` |  |
| 武神器-八握 | Bujingi Swallow | 4 | 1700 / 800 | `.pump { f := { series := some "Bujin", side := some .mine }, n := 0, twice := true, solo := true }` |  |
| 嗜杀恐龙 | Destroyersaurus | 4 | 1800 / 1100 | `.search { name := some "侏罗纪世界", sort := .spell none } false false` |  |
| 电虫 | Electric Virus | 3 | 1000 / 1000 | `.control { races := [.machine, .dragon] }` |  |
| 炎狱婴儿 | Flamvell Baby | 1 | 800 / 200 | `.pump { f := { attrs := [.fire], side := some .mine }, n := 400 }` |  |
| 垃圾食人魔 | Garbage Ogre | 3 | 800 / 1300 | `.search { name := some "垃圾王" } false false` | 按卡名 |
| 守墓的司令官 | Gravekeeper's Commandant | 4 | 1600 / 1500 | `.search { name := some "王家长眠之谷", sort := .spell none } false false` |  |
| 赫卡忒利斯 | Hecatrice | 4 | 1500 / 1100 | `.search { name := some "神之居城-瓦尔哈拉", sort := .spell none } false false` |  |
| 傀儡虫 | Marionette Mite | 3 | 1000 / 1000 | `.control { races := [.fiend, .zombie] }` |  |
| 骚骚虫 | Noisy Gnat | 2 | 700 / 300 | `.setStat { who := (.one { minLevel := 1 }), val := .same, atk := false, lv := some (.op (.up 1)) }` |  |
| 傀儡植物 | Puppet Plant | 3 | 1000 / 1000 | `.control { races := [.warrior, .spellcaster] }` |  |
| 寂寂虫 | Silent Strider | 2 | 300 / 700 | `.setStat { who := (.one { minLevel := 2 }), val := .same, atk := false, lv := some (.op (.down 1)) }` |  |
| 亚特兰蒂斯的战士 | Warrior of Atlantis | 4 | 1900 / 1200 | `.search { name := some "传说之都 亚特兰蒂斯", sort := .spell none } false false` |  |

### 诱发效果怪兽

| 卡名 | 英文名 | 等级 | 攻 / 守 | 时点 | `TrigEffect` | 选发 | 1 回合 1 次 | 会错过时点 |
|---|---|---|---|---|---|---|---|---|
| 死之四星瓢虫 | 4-Starred Ladybug of Doom | 3 | 800 / 1200 | 反转 | `.destroyMonsters false true { minLevel := 4, maxLevel := 4 }` |  |  |  |
| 热辣辣弓手 | Achacha Archer | 3 | 1200 / 600 | 通常召唤、反转召唤成功时 | `.damage 500 0` |  |  |  |
| 机甲忍者 风 | Air Armor Ninja | 4 | 1400 / 1400 | 召唤·反转召唤·特殊召唤成功时 | `.setStat { who := (.one { side := some .mine, minLevel := 1, series := some "Ninja" }), val := .same, atk := false, lv := some (.op (.down 1)) }` | 是 |  | 是 |
| 外星菊石 | Alien Ammonite | 1 | 500 / 200 | 通常召唤成功时 | `.reborn { series := some "Alien", maxLevel := 4 } false` | 是 |  | 是 |
| 正义盟军 核灭虫 | Ally of Justice Core Destroyer | 3 | 1200 / 200 | 战斗的伤害步骤开始时，和表侧表示的 `{ attrs := [.light] }` 怪兽战斗 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 正义盟军 擒敌乌贼 | Ally of Justice Enemy Catcher | 6 | 1800 / 1800 | 通常召唤成功时 | `.control { faceDown := true } { only := .faceDown }` | 是 |  | 是 |
| 正义盟军 未知轰击象 | Ally of Justice Unknown Crusher | 3 | 1200 / 800 | 战斗的伤害计算后，和表侧表示的 `{ attrs := [.light] }` 怪兽战斗 | `.banishFoe false` |  |  |  |
| 亚马逊贤者 | Amazoness Sage | 4 | 1400 / 700 | 攻击的伤害步骤结束时，这张卡还在场上 | `.destroyCard { monsters := false, side := some .opp }` |  |  |  |
| 古之龙 | Ancient Dragon | 4 | 1400 / 1300 | 直接攻击给与对方战斗伤害时 | `.setStat { who := .me, val := .same, atk := false, lv := some (.op (.up 1)), plus := 500, own := true }` | 是 |  | 是 |
| 战士猿 | Ape Fighter | 4 | 1900 / 1200 | 战斗破坏对方怪兽时 | `.grow { n := 300 }` |  |  |  |
| 奥火法师 | Arcane Apprentice | 2 | 1000 / 400 | 作为同调素材送去墓地时 | `.search { name := some "爆裂模式", sort := .trap none } false` | 是 |  |  |
| 恶魔骑兵 | Archfiend Cavalry | 4 | 1900 / 0 | 场上被卡的效果破坏送去墓地时 | `.reborn { series := some "Archfiend", except := ["恶魔骑兵"] } false (lim := .noAttack)` | 是 |  |  |
| 终末之骑士 | Armageddon Knight | 4 | 1400 / 1200 | 召唤·反转召唤·特殊召唤成功时 | `.dump { attrs := [.dark] }` | 是 |  | 是 |
| 铠龙-武装龙- | Armed Dragon, the Armored Dragon | 4 | 1900 / 1400 | 战斗破坏对方怪兽时 | `.summonCard { fromHand := true, fromDeck := true, limit := .noDirect } { attrs := [.wind], races := [.dragon], maxLevel := 5, except := ["铠龙-武装龙-"] } none` | 是 |  | 是 |
| 战甲机人 铠电合 | Armoroid | 8 | 2700 / 2000 | 把 `{ series := some "roid" }` 怪兽解放作上级召唤成功时 | `.sweep { ban := true }` |  |  |  |
| 魔装战士 火鸟 | Arnis, the Empowered Warrior | 4 | 1700 / 1200 | 被对方攻击的怪兽战斗破坏送去墓地时 | `.summonCard .deck { races := [.spellcaster], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 武器召唤师 | Arsenal Summoner | 4 | 1600 / 1600 | 反转 | `.search { series := some "Guardian", sort := .any, except := ["精灵剑士", "守城的翼龙", "翼龙", "冥界的番人", "可靠的守护者"] } false` |  |  |  |
| 突击枪犬 | Assault Dog | 4 | 1200 / 800 | 被战斗破坏送去墓地时 | `.swarm { f := { name := some "突击枪犬" } }` | 是 |  | 是 |
| 攻击吸取者 | Attack Gainer | 1 | 0 / 0 | 作为同调素材送去墓地时 | `.pump { f := { side := some .opp }, up := false, n := 1000 }` |  |  |  |
| 地灵使 奥丝 | Aussa the Earth Charmer | 3 | 500 / 1500 | 反转 | `.control { attrs := [.earth] } { how := .hold }` |  |  |  |
| 子狸 当当 | Baby Raccoon Tantan | 2 | 0 / 800 | 反转 | `.summonCard .deck { races := [.beast], minLevel := 2, maxLevel := 2, except := ["子狸 当当"] } none` |  |  |  |
| 小角龙 | Babycerasaurus | 2 | 500 / 500 | 被卡的效果破坏送去墓地时 | `.summonCard .deck { races := [.dinosaur], maxLevel := 4 } none` |  |  |  |
| 电池人-角型 | Batteryman 9-Volt | 4 | 1000 / 1000 | 召唤·反转召唤·特殊召唤成功时 | `.search { series := some "Batteryman" } false`，接着处理 `{ did := .drew, next := .fx (.setStat { who := .me, val := .orig 2, dfn := true, own := true }) .me }` | 是 | 按卡名 | 是 |
| 电池人-单四型 | Batteryman AAA | 4 | 0 / 0 | 召唤·反转时 | `.summonCard .handOrGrave { name := some "电池人-单四型" } none` | 是 |  | 是 |
| 燃烧拳击手 击后脑勺拳手 | Battlin' Boxer Rabbit Puncher | 3 | 800 / 1000 | 攻击的伤害步骤开始时，攻击对象是守备表示的怪兽 | `.destroyFoe [.defense, .faceDown] { faceDown := true }` |  |  |  |
| 法老的化身 | Beast of the Pharaoh | 3 | 400 / 600 | 作为同调素材送去墓地时 | `.reborn { races := [.zombie], maxLevel := 4 } false` | 是 |  |  |
| 巴风特 | Berfomet | 5 | 1400 / 1800 | 通常召唤、反转召唤成功时 | `.search { name := some "幻兽王 加泽尔" } false` | 是 |  | 是 |
| 二角兽 | Bicorn Re'em | 4 | 800 / 1600 | 作为同调素材送去墓地时 | `.mill 0 2` |  |  |  |
| 二轮车人 | Bicular | 2 | 200 / 200 | 被战斗破坏送去墓地时 | `.summonCard .handOrDeck { name := some "单轮车人" } none` | 是 |  | 是 |
| 鸟面人 | Birdface | 4 | 1600 / 1600 | 被战斗破坏送去墓地时 | `.search { name := some "鹰身女郎" } false` | 是 |  | 是 |
| 黑色炸弹球 | Black Salvo | 3 | 100 / 1100 | 通常召唤成功时 | `.reborn { attrs := [.dark], races := [.machine], minLevel := 4, maxLevel := 4 } true true` | 是 |  | 是 |
| 黑羽-空风之精 | Blackwing - Jin the Rain Shadow | 1 | 600 / 500 | 战斗的伤害步骤开始时，和这张卡战斗的怪兽是表侧表示、守备力在这张卡的攻击力以下 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 黑羽-苍炎之修罗 | Blackwing - Shura the Blue Flame | 4 | 1800 / 1200 | 战斗破坏对方怪兽送去墓地时 | `.summonCard { fromDeck := true, negate := true } { series := some "Blackwing", maxAtk := some 1500 } none` | 是 |  | 是 |
| 冰结界的番人 冰凤 | Blizzed, Defender of the Ice Barrier | 1 | 300 / 500 | 被战斗破坏送去墓地时 | `.draw 1` |  |  |  |
| 吸血者 | Blood Sucker | 4 | 1300 / 1500 | 给与对方战斗伤害时 | `.mill 0 1` |  |  |  |
| 青龙召唤士 | Blue Dragon Summoner | 4 | 1500 / 600 | 从场上送去墓地时 | `.search { races := [.dragon, .warrior, .spellcaster], normal := true } false` | 是 |  |  |
| 植物少女 | Botanical Girl | 3 | 1300 / 1100 | 从场上送去墓地时 | `.search { races := [.plant], maxDef := some 1000 } false` | 是 |  | 是 |
| 星辉龙 | Bright Star Dragon | 4 | 1900 / 1000 | 通常召唤成功时 | `.setStat { who := (.one { minLevel := 1, others := true }), val := .same, atk := false, lv := some (.op (.up 2)) }` | 是 |  | 是 |
| 雷电哥哥 | Brohunder | 4 | 900 / 400 | 通常召唤成功时 | `.search { attrs := [.light], races := [.thunder], minLevel := 4, maxLevel := 4, except := ["雷电哥哥"] } false` | 是 |  | 是 |
| 小仙人掌斗士 | Cactus Fighter | 4 | 1900 / 400 | 战斗破坏对方怪兽时 | `.tokens { name := "针衍生物", level := 1, atk := 500, dfn := 500, race := .plant, attr := .earth } 1 true` |  |  |  |
| 邪帝 盖乌斯 | Caius the Shadow Monarch | 6 | 2400 / 1000 | 通常召唤成功时 | `.destroyCard {} true (some ({ attrs := [.dark] }, 1000))` |  |  |  |
| 锁链共鸣者 | Chain Resonator | 1 | 100 / 100 | 通常召唤成功时，场上有表侧表示的同调怪兽 | `.summonCard .deck { series := some "Resonator", except := ["锁链共鸣者"] } none` | 是 |  | 是 |
| 电动刃虫 | Chainsaw Insect | 4 | 2400 / 0 | 战斗的伤害步骤结束时 | `.draws 0 1` |  |  |  |
| 变更同调士 | Changer Synchron | 1 | 0 / 0 | 作为同调素材送去墓地时 | `.repos false true { atk := true, dfn := true, down := some true }` |  |  |  |
| 混沌终结王 | Chaos-End Master | 3 | 1500 / 1000 | 战斗破坏对方怪兽送去墓地时 | `.summonCard .deck { minLevel := 5, maxAtk := some 1600 } none` | 是 |  | 是 |
| 鼠骨 | Chewbone | 3 | 300 / 300 | 反转 | `.tokens { name := "小鼠骨衍生物", level := 1, atk := 100, dfn := 300, race := .zombie, attr := .earth } 3 true` |  |  |  |
| 星圣·柳宿增三 | Constellar Acubens | 4 | 800 / 2000 | 通常召唤、特殊召唤成功时 | `.raise { f := { series := some "Constellar" }, n := 500 }` |  |  |  |
| 星圣·毕宿五 | Constellar Aldebaran | 3 | 1300 / 800 | 通常召唤成功时 | `.summonCard .hand { series := some "Constellar", minLevel := 3, maxLevel := 3 } none` | 是 |  | 是 |
| 星圣·牛宿二 | Constellar Algiedi | 4 | 1600 / 1400 | 通常召唤成功时 | `.summonCard .hand { series := some "Constellar", minLevel := 4, maxLevel := 4 } none` | 是 |  | 是 |
| 星圣·外屏七 | Constellar Alrescha | 6 | 2200 / 1200 | 通常召唤成功时 | `.summonCard .hand { series := some "Constellar" } (some .defense)` | 是 |  | 是 |
| 星圣·心宿二 | Constellar Antares | 6 | 2400 / 900 | 通常召唤、特殊召唤成功时 | `.recover { series := some "Constellar" }` | 是 |  | 是 |
| 星圣·娄宿一 | Constellar Sheratan | 3 | 700 / 1900 | 通常召唤成功时 | `.search { series := some "Constellar" } false` | 是 |  | 是 |
| 星圣·角宿一 | Constellar Virgo | 5 | 2300 / 1600 | 通常召唤成功时 | `.summonCard .hand { series := some "Constellar", minLevel := 5, maxLevel := 5 } (some .defense)` | 是 |  | 是 |
| 星圣·氐宿四 | Constellar Zubeneschamali | 5 | 2100 / 1400 | 通常召唤、特殊召唤成功时 | `.search { series := some "Constellar" } false` | 是 |  | 是 |
| 模仿的幻想师 | Copycat | 1 | 0 / 0 | 召唤·反转召唤·特殊召唤成功时 | `.setStat { who := (.one { side := some .opp }), val := (.orig 1), dfn := true, own := true, copy := true }` |  |  |  |
| 起重鹤 | Crane Crane | 3 | 300 / 900 | 通常召唤成功时 | `.reborn { minLevel := 3, maxLevel := 3 } false true` | 是 | 按卡名 | 是 |
| 死亡兔 | Creepy Coney | 3 | 1000 / 1900 | 反转 | `.tally 1000 { f := some { normal := true }, mine := true, faceUp := true, noTokens := true, need := false }` |  |  |  |
| 电子化女主角 | Cyber Prima | 6 | 2300 / 1600 | 通常召唤成功时 | `.sweep { faceDown := false, f := { sort := .spell none } }` |  |  |  |
| D少年组 | D-Boyz | 1 | 100 / 1000 | 反转 | `.swarm { f := { name := some "D少年组" }, pos := some .attack, hurt := 1000 }` | 是 |  |  |
| D.D.暗杀者 | D.D. Assailant | 4 | 1700 / 1600 | 战斗的伤害计算后，这张卡要被和怪兽的战斗破坏 | `.banishFoe true` |  |  |  |
| 异次元的案内人 | D.D. Guide | 4 | 1400 / 1000 | 通常召唤成功时 | `.giveSelf` |  |  |  |
| 异次元的战士 | D.D. Warrior | 4 | 1200 / 1000 | 战斗的伤害计算后，和怪兽战斗 | `.banishFoe true` |  |  |  |
| 异次元的女战士 | D.D. Warrior Lady | 4 | 1500 / 1600 | 战斗的伤害计算后，和怪兽战斗 | `.banishFoe true` | 是 |  |  |
| 二足炮台 | DUCKER Mobile Cannon | 3 | 500 / 500 | 反转 | `.recover { minLevel := 4, maxLevel := 4 }` |  |  |  |
| 壁虱宝宝 | Danipon | 2 | 600 / 600 | 被战斗破坏送去墓地时 | `.search { races := [.insect], maxDef := some 1000 } false` | 是 |  | 是 |
| 暗黑胶体人 | Dark Jeroid | 4 | 1200 / 1500 | 召唤·反转召唤·特殊召唤成功时 | `.pump { up := false, n := 800 }` |  |  |  |
| 暗黑之宝箱怪 LV1 | Dark Mimic LV1 | 1 | 100 / 1000 | 反转 | `.draw 1` |  |  |  |
| 黑蝎盗掘团 | Dark Scorpion Burglars | 4 | 1000 / 1000 | 给与对方战斗伤害时 | `.foeDump { sort := .spell none }` |  |  |  |
| 堕天使 乌科巴克 | Darklord Ukoback | 3 | 700 / 1000 | 通常召唤、特殊召唤成功时 | `.dump { series := some "Darklord", sort := .any }` | 是 | 按卡名 |  |
| 暗海救生圈 | Darksea Float | 1 | 0 / 300 | 场上被卡的效果破坏送去墓地时 | `.draw 1` |  |  |  |
| 暗海救生艇 | Darksea Rescue | 1 | 0 / 0 | 作为同调素材送去墓地时 | `.draw 1` |  |  |  |
| 破晓者 | Daybreaker | 4 | 1700 / 0 | 特殊召唤成功时 | `.summonCard .hand { name := some "破晓者" } none` | 是 |  | 是 |
| 深海歌后 | Deep Sea Diva | 2 | 200 / 400 | 通常召唤成功时 | `.summonCard .deck { races := [.seaSerpent], maxLevel := 3 } none` | 是 |  | 是 |
| 深海大鳗 | Deepsea Macrotrema | 1 | 600 / 100 | 从场上送去墓地时 | `.raise { f := { attrs := [.water] }, n := 500 }` |  |  |  |
| 魔装机关车 迪科伊奇 | Dekoichi the Battlechanted Locomotive | 4 | 1400 / 1000 | 反转 | `.draw 1`，接着处理 `{ did := .drew, wait := true, next := .drawPer { filter := { name := some "魔货物车辆 博科伊奇" } } }` |  |  |  |
| 死亡树熊 | Des Koala | 3 | 1100 / 1800 | 反转 | `.tally 400 { oppHand := true, need := false }` |  |  |  |
| 死魔袋獾 | Desmanian Devil | 4 | 1700 / 1400 | 战斗破坏对方怪兽时 | `.search { races := [.beast], maxLevel := 4 } false` | 是 |  | 是 |
| 死亡旋风 | Destruction Cyclone | 7 | 2000 / 1500 | 被战斗破坏送去墓地时 | `.destroyMonsters true true { faceDown := true, notAttrs := [.wind] }` |  |  |  |
| 暗灵使 达克 | Dharc the Dark Charmer | 3 | 500 / 1500 | 反转 | `.control { attrs := [.dark] } { how := .hold }` |  |  |  |
| 圣导骑士 伊什扎克 | Divine Knight Ishzark | 6 | 2300 / 1800 | 战斗的伤害计算后，和这张卡战斗的怪兽要被战斗破坏 | `.banishFoe false` |  |  |  |
| 首领龟 | Don Turtle | 3 | 1100 / 1200 | 通常召唤、反转召唤成功时 | `.swarm { f := { name := some "首领龟" }, fromHand := true }` | 是 |  | 是 |
| 魔犬 八鬼犬 | Doomdog Octhros | 3 | 800 / 800 | 从场上送去墓地时 | `.search { races := [.fiend], minLevel := 8, maxLevel := 8 } false` |  | 按卡名 |  |
| 网络小龙 | Draconnet | 3 | 1400 / 1200 | 通常召唤成功时 | `.summonCard .handOrDeck { maxLevel := 2, normal := true } (some .defense)` | 是 |  | 是 |
| 龙骑手 | Dragon Manipulator | 3 | 700 / 800 | 反转 | `.control { races := [.dragon] }` |  |  |  |
| 龙骑兵团-军事官 | Dragunity Tribus | 1 | 500 / 300 | 通常召唤、特殊召唤成功时 | `.dump { races := [.dragon], maxLevel := 3 }` | 是 |  | 是 |
| 惧龙 | Dread Dragon | 2 | 1100 / 400 | 被战斗破坏送去墓地时 | `.search { races := [.dragon], maxLevel := 3 } false` | 是 |  | 是 |
| 替身石人 | Dummy Golem | 2 | 800 / 800 | 反转 | `.cede` |  |  |  |
| 沙尘之骑士 | Dust Knight | 4 | 1400 / 1200 | 反转 | `.dump { attrs := [.earth] }` |  |  |  |
| 电蛇 | Electric Snake | 3 | 800 / 900 | 被对方的效果从手卡丢弃去墓地时 | `.draw 2` |  |  |  |
| 元素英雄 电流侠 | Elemental HERO Voltic | 4 | 1000 / 1500 | 给与对方战斗伤害时 | `.reborn { series := some "Elemental HERO" } false (pile := .banished)` | 是 |  | 是 |
| 飞象 | Elephun | 2 | 500 / 300 | 被战斗破坏送去墓地时 | `.recover { races := [.beast, .beastWarrior, .wingedBeast], maxLevel := 3 } .banished` | 是 |  | 是 |
| 水灵使 艾莉娅 | Eria the Water Charmer | 3 | 500 / 1500 | 反转 | `.control { attrs := [.water] } { how := .hold }` |  |  |  |
| 入魔巨鹰 赫拉斯 | Evilswarm Hraesvelg | 4 | 1150 / 1850 | 反转 | `.bounce { side := some .opp, faceDown := false }` |  |  |  |
| 进化虫·桥蜥 | Evoltile Gephyro | 1 | 200 / 400 | 被战斗破坏送去墓地时 | `.reborn { series := some "Evolsaur" } false` | 是 |  | 是 |
| 进化虫·圣诱蛇 | Evoltile Najasho | 2 | 100 / 2000 | 场上的这张卡被解放时 | `.summonCard .deck { series := some "Evolsaur" } none` | 是 |  |  |
| 进化虫·半甲齿龟 | Evoltile Odonto | 2 | 500 / 1200 | 通常召唤成功时 | `.summonCard .hand { series := some "Evolsaur" } none` | 是 |  | 是 |
| 进化虫·西洛仙蜥 | Evoltile Westlo | 3 | 700 / 1900 | 反转 | `.summonCard .deck { series := some "Evolsaur" } none` |  |  |  |
| 啸叫战士 | Feedback Warrior | 3 | 800 / 700 | 通常召唤、特殊召唤成功时 | `.setStat { who := (.one { side := some .mine, minLevel := 1 }), val := .same, atk := false, lv := some (.op (.to 3)), lvMoves := true }` | 是 |  | 是 |
| 赤蚁 | Fire Ant Ascator | 3 | 700 / 1300 | 被战斗破坏送去墓地时 | `.reborn { minLevel := 5, maxLevel := 5 } false (neg := true)` | 是 |  | 是 |
| 地狱日珥 | Firestorm Prominence | 7 | 2000 / 1500 | 被战斗破坏送去墓地时 | `.destroyMonsters true true { faceDown := true, notAttrs := [.fire] }` |  |  |  |
| 机甲忍者 火 | Flame Armor Ninja | 4 | 1700 / 1000 | 召唤·反转召唤·特殊召唤成功时 | `.setStat { who := (.one { side := some .mine, minLevel := 1, series := some "Ninja" }), val := .same, atk := false, lv := some (.op (.up 1)) }` | 是 |  | 是 |
| 炎狱恶魔 | Flamvell Fiend | 5 | 2100 / 1200 | 给与对方战斗伤害时 | `.tally 200 { myGrave := some { races := [.pyro] }, need := false }` |  |  |  |
| 炎狱地狱犬 | Flamvell Firedog | 4 | 1900 / 200 | 战斗破坏对方怪兽送去墓地时 | `.summonCard .deck { attrs := [.fire], maxDef := some 200, except := ["炎狱地狱犬"] } none` | 是 |  | 是 |
| 炎狱龙人 | Flamvell Grunika | 4 | 1700 / 200 | 战斗破坏对方怪兽送去墓地时 | `.foe (.level 200) false` |  |  |  |
| 鲜花同调士 | Fleur Synchron | 2 | 400 / 200 | 作为同调素材送去墓地时 | `.summonCard .hand { maxLevel := 2 } none` | 是 |  |  |
| 蜻蜓 | Flying Kamakiri #1 | 4 | 1400 / 900 | 被战斗破坏送去墓地时 | `.summonCard .deck { attrs := [.wind], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 长毛兽化石 | Fossil Tusker | 4 | 1800 / 0 | 战斗破坏对方怪兽送去墓地时 | `.damage 400 0` |  |  |  |
| 工具抓手 | Gadget Arms | 2 | 200 / 400 | 反转 | `.recover { series := some "Morphtronic", sort := .spellTrap }` |  |  |  |
| 爆风蜥蜴 | Gale Lizard | 4 | 1400 / 700 | 反转 | `.bounce { spellTraps := false, side := some .opp }` |  |  |  |
| 加把劲枪兵 | Ganbara Lancer | 5 | 1000 / 2000 | 通常召唤成功时 | `.summonCard .handOrGrave { name := some "加把劲枪兵" } (some .defense)` | 是 |  | 是 |
| 齿轮齿轮人 Mk-2 | Geargiano Mk-II | 3 | 1000 / 500 | 通常召唤、反转召唤成功时 | `.summonCard .handOrGrave { series := some "Geargia" } (some .defense)` | 是 |  | 是 |
| 齿轮齿轮钻地人 | Geargiauger | 4 | 500 / 500 | 通常召唤成功时 | `.search { attrs := [.earth], races := [.machine], minLevel := 4, maxLevel := 4, except := ["齿轮齿轮钻地人"] } false`，接着处理 `{ next := .fx (.swear { noSpecial := true, spExcept := some { races := [.machine] }, noDeclare := true }) }` | 是 |  | 是 |
| 宝石犰狳 | Gem-Armadillo | 4 | 1700 / 500 | 通常召唤成功时 | `.search { series := some "Gem-Knight" } false` | 是 |  | 是 |
| 宝石骑士·红缟 | Gem-Knight Sardonyx | 4 | 1800 / 900 | 战斗破坏对方怪兽送去墓地时 | `.search { series := some "Gem-Knight", sort := .any } false` | 是 |  | 是 |
| 宝石龟 | Gem-Turtle | 4 | 0 / 2000 | 反转 | `.search { name := some "宝石骑士融合", sort := .spell none } false` | 是 |  |  |
| 双蝎 | Gemini Scorpion | 4 | 1600 / 400 | 通常召唤、特殊召唤成功时 | `.summonCard .hand { only := some .gemini, maxLevel := 4 } none` | 是 |  | 是 |
| 次世代军队 | Genex Army | 6 | 2300 / 1300 | 把 `{ series := some "Genex" }` 怪兽解放作上级召唤成功时 | `.destroyCard { side := some .opp }` | 是 |  | 是 |
| 次世代鼓风人 | Genex Blastfan | 4 | 1600 / 1300 | 特殊召唤成功时 | `.search { attrs := [.dark], series := some "Genex" } false` | 是 |  | 是 |
| 次世代搜索员 | Genex Searcher | 4 | 1600 / 400 | 被战斗破坏送去墓地时 | `.summonCard .deck { series := some "Genex", maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 月风魔 | Getsu Fuhma | 4 | 1700 / 1200 | 战斗的伤害步骤结束时，和表侧表示的 `{ races := [.fiend, .zombie] }` 怪兽战斗 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 巨型病毒 | Giant Germ | 2 | 1000 / 100 | 被战斗破坏送去墓地时 | `.swarm { f := { name := some "巨型病毒" }, pos := some .attack, opt := true, burn := 500 }` |  |  |  |
| 巨大老鼠 | Giant Rat | 4 | 1400 / 1450 | 被战斗破坏送去墓地时 | `.summonCard .deck { attrs := [.earth], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 机关傀儡-小矮蛋 | Gimmick Puppet Humpty Dumpty | 4 | 0 / 100 | 通常召唤、特殊召唤成功时 | `.summonCard .hand { series := some "Gimmick Puppet" } none` | 是 | 按卡名 | 是 |
| 机关傀儡-剪刀臂 | Gimmick Puppet Scissor Arms | 4 | 1200 / 600 | 通常召唤成功时 | `.dump { series := some "Gimmick Puppet" }` | 是 |  | 是 |
| 遗式深渊鲛 | Gishki Abyss | 2 | 800 / 500 | 召唤·反转召唤·特殊召唤成功时 | `.search { series := some "Gishki", maxDef := some 1000, except := ["遗式深渊鲛"] } false` | 是 |  | 是 |
| 遗式术师·艾莉娅儿 | Gishki Ariel | 4 | 1000 / 1800 | 反转 | `.search { series := some "Gishki" } false` | 是 |  |  |
| 遗式兽 | Gishki Beast | 4 | 1500 / 1300 | 通常召唤成功时 | `.reborn { series := some "Gishki", maxLevel := 4 } true` | 是 |  | 是 |
| 隆隆隆幽灵 | Gogogo Ghost | 4 | 1900 / 0 | 特殊召唤成功时 | `.reborn { name := some "隆隆隆石人" } true`，接着处理 `{ did := .landed, wait := true, next := .fx (.selfPos { atk := true }) .me }` | 是 | 按卡名 |  |
| 蟑螂宝宝 | Gokipon | 2 | 800 / 800 | 被战斗破坏送去墓地时 | `.search { races := [.insect], maxAtk := some 1500 } false` | 是 |  | 是 |
| 蛇头地狱犬 | Gorgonic Cerberus | 3 | 1300 / 300 | 通常召唤成功时 | `.setStat { who := (.all true false { races := [.rock], minLevel := 1 } true), val := .same, atk := false, lv := some (.op (.to 3)), lvMoves := true }` | 是 |  | 是 |
| 地帝 格兰玛格 | Granmarg the Rock Monarch | 6 | 2400 / 1000 | 通常召唤成功时 | `.destroyCard { faceUp := false }` |  |  |  |
| 强壮钓鱼人 | Grappler Angler | 1 | 100 / 100 | 直接攻击给与对方战斗伤害时 | `.reborn {} true` | 是 |  | 是 |
| 墓场蠕动者 | Grave Squirmer | 1 | 0 / 0 | 被战斗破坏送去墓地时 | `.destroyCard {}` |  |  |  |
| 守墓的咒术师 | Gravekeeper's Curse | 3 | 800 / 800 | 召唤·反转召唤·特殊召唤成功时 | `.damage 500 0` |  |  |  |
| 守墓的番兵 | Gravekeeper's Guard | 4 | 1000 / 1900 | 反转 | `.bounce { spellTraps := false, side := some .opp }` |  |  |  |
| 守墓的侦察者 | Gravekeeper's Spy | 4 | 1200 / 2000 | 反转 | `.summonCard .deck { series := some "Gravekeeper's", maxAtk := some 1500 } none` |  |  |  |
| 重力球 | Gravitic Orb | 3 | 1100 / 700 | 反转 | `.positions false true { atk := true, dfn := true }` |  |  |  |
| 绿色零件 | Green Gadget | 4 | 1400 / 600 | 通常召唤、特殊召唤成功时 | `.search { name := some "红色零件" } false` | 是 |  | 是 |
| 玄武召唤士 | Green Turtle Summoner | 3 | 400 / 1500 | 反转 | `.destroyMonster { side := some .opp, faceDown := true }` |  |  |  |
| 暗黑界的策士 格林 | Gren, Tactician of Dark World | 2 | 300 / 500 | 被效果丢弃去墓地时 | `.destroySpellTrap` |  |  |  |
| 守护天使 贞德 | Guardian Angel Joan | 7 | 2800 / 2000 | 战斗破坏对方怪兽送去墓地时 | `.foe (.atk false) true` |  |  |  |
| 游击风筝 | Guerilla Kite | 4 | 1600 / 200 | 从场上送去墓地时 | `.damage 500 0` |  | 按卡名 |  |
| 天轮之葬送士 | Guiding Light | 1 | 0 / 0 | 通常召唤成功时 | `.reborn { attrs := [.light], minLevel := 1, maxLevel := 1 } false` | 是 |  | 是 |
| 薰风鹫 | Gusto Codor | 3 | 1000 / 400 | 战斗破坏对方怪兽送去墓地时 | `.summonCard .deck { attrs := [.wind], races := [.psychic], maxDef := some 1500 } none` | 是 |  | 是 |
| 薰风鹏 | Gusto Gulldo | 3 | 500 / 500 | 从场上送去墓地时 | `.summonCard .deck { series := some "Gusto", maxLevel := 2 } none` | 是 |  | 是 |
| 薰风松鼠 | Gusto Squirro | 2 | 0 / 1800 | 被卡的效果破坏送去墓地时 | `.summonCard .deck { series := some "Gusto", minLevel := 5 } none` | 是 |  | 是 |
| 哈尼哈尼 | Hane-Hane | 2 | 450 / 500 | 反转 | `.bounce { spellTraps := false }` |  |  |  |
| 智天使 哈维斯特 | Harvest Angel of Wisdom | 4 | 1800 / 1000 | 被战斗破坏送去墓地时 | `.recover { sort := .trap (some .counter) }` | 是 |  | 是 |
| 白兵战型援助机器人 | Helping Robo for Combat | 4 | 1600 / 0 | 战斗破坏对方怪兽时 | `.draw 1`，接着处理 `{ did := .drew, wait := true, next := .pick (.more (.toss { sort := .any } .bottom)) }` |  |  |  |
| 纹章兽 巴西利斯克 | Heraldic Beast Basilisk | 4 | 1000 / 1400 | 战斗的伤害计算后，和怪兽战斗 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 纹章兽 伯纳斯猎鹰 | Heraldic Beast Berners Falcon | 4 | 1000 / 1600 | 召唤·反转召唤·特殊召唤成功时 | `.setStat { who := (.all true false { minLevel := 5 } true), val := .same, atk := false, lv := some (.op (.to 4)) }` | 是 |  | 是 |
| 英雄小子 | Hero Kid | 2 | 300 / 600 | 特殊召唤成功时 | `.swarm { f := { name := some "英雄小子" } }` | 是 |  | 是 |
| 火灵使 希塔 | Hiita the Fire Charmer | 3 | 500 / 1500 | 反转 | `.control { attrs := [.fire] } { how := .hold }` |  |  |  |
| 共鸣虫 | Howling Insect | 3 | 1200 / 1300 | 被战斗破坏送去墓地时 | `.summonCard .deck { races := [.insect], maxAtk := some 1500 } none` | 是 |  | 是 |
| 氢素龙 | Hydrogeddon | 4 | 1600 / 1000 | 战斗破坏对方怪兽送去墓地时 | `.summonCard .deck { name := some "氢素龙" } none` | 是 |  | 是 |
| 魔装战士 水龟 | Hydrotortoise, the Empowered Warrior | 3 | 1400 / 900 | 反转 | `.destroyCard { monsters := false, side := some .opp }` |  |  |  |
| 鬣狗 | Hyena | 3 | 1000 / 300 | 被战斗破坏送去墓地时 | `.swarm { f := { name := some "鬣狗" } }` | 是 |  | 是 |
| 高超同调士 | Hyper Synchron | 4 | 1600 / 800 | 作为 `{ races := [.dragon] }` 怪兽的同调素材送去墓地时 | `.grow { n := 800, mat := true }` |  |  |  |
| 古代鲨 超巨齿鲨 | Hyper-Ancient Shark Megalodon | 8 | 2900 / 1300 | 给与对方战斗伤害时 | `.destroyMonster { side := some .opp, faceDown := true }` | 是 |  | 是 |
| 王座侵略者 | Invader of the Throne | 4 | 1350 / 1700 | 反转，不在战斗阶段 | `.swapSelf` |  |  |  |
| 虹蜥 | Ipiria | 2 | 500 / 500 | 召唤·反转召唤·特殊召唤成功时 | `.draw 1` |  | 按卡名 |  |
| 名工 虎铁 | Iron Blacksmith Kotetsu | 2 | 500 / 500 | 反转 | `.search { sort := .spell (some .equip) } false` |  |  |  |
| 外界异物 | Jowls of Dark Demise | 2 | 200 / 100 | 反转 | `.control { faceDown := true } { how := .direct }` |  |  |  |
| 废品同调士 | Junk Synchron | 3 | 1300 / 500 | 通常召唤成功时 | `.reborn { maxLevel := 2 } true true` | 是 |  | 是 |
| 朱罗纪禽龙 | Jurrac Iguanon | 4 | 1700 / 700 | 战斗破坏对方怪兽时 | `.bounce { side := some .opp, faceUp := false }` | 是 |  |  |
| KA-2 死亡钳 | KA-2 Des Scissors | 4 | 1000 / 1000 | 战斗破坏对方怪兽送去墓地时 | `.foe (.level 500) false` |  |  |  |
| 暗黑界的刺客 卡其 | Kahkki, Guerilla of Dark World | 2 | 300 / 500 | 被效果丢弃去墓地时 | `.destroyMonster { faceDown := true }` |  |  |  |
| 袋鼠冠军 | Kangaroo Champ | 4 | 800 / 700 | 战斗的伤害步骤结束时，和怪兽战斗 | `.tireFoe` |  |  |  |
| 机巧蜘蛛 | Karakuri Spider | 2 | 400 / 500 | 攻击的伤害计算后，和表侧表示的 `{ attrs := [.dark] }` 怪兽战斗 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 钥匙鼠 | Key Mouse | 1 | 100 / 100 | 被战斗破坏送去墓地时 | `.search { races := [.beast], maxLevel := 3 } false` | 是 |  | 是 |
| 国王骑士 | King's Knight | 4 | 1600 / 1400 | 通常召唤成功时，自己场上有表侧表示的「王后骑士」 | `.summonCard .deck { name := some "卫兵骑士" } none` | 是 |  | 是 |
| 核成双刀手 | Koa'ki Meiru Bergzak | 4 | 2000 / 200 | 战斗破坏对方怪兽时 | `.encore` | 是 |  | 是 |
| 核成十字军 | Koa'ki Meiru Crusader | 4 | 1900 / 1300 | 战斗破坏对方怪兽时 | `.recover { series := some "Koa'ki Meiru", sort := .any }` | 是 |  |  |
| 调试瓢虫女郎 | Lady Debug | 4 | 1700 / 1400 | 通常召唤、特殊召唤成功时 | `.search { races := [.cyberse], maxLevel := 3 } false` | 是 | 按卡名 |  |
| 熔岩炮手 | Laval Cannon | 4 | 1600 / 900 | 通常召唤、反转召唤成功时 | `.reborn { series := some "Laval" } false (pile := .banished)` | 是 |  | 是 |
| 熔岩炎树海的妖女 | Laval Forest Sprite | 2 | 300 / 200 | 从场上送去墓地时 | `.raise { f := { series := some "Laval" }, n := 200, per := some { myGrave := some { series := some "Laval" }, need := false } }` |  |  |  |
| 锁猫 | Lock Cat | 3 | 1200 / 1000 | 通常召唤成功时 | `.reborn { races := [.beast], minLevel := 1, maxLevel := 1 } true true` | 是 |  | 是 |
| 毒根王 | Lord Poison | 4 | 1500 / 1000 | 被战斗破坏送去墓地时 | `.reborn { races := [.plant], except := ["毒根王"] } false` |  |  |  |
| 幸运之吹笛人 | Lucky Pied Piper | 4 | 1500 / 500 | 战斗破坏对方怪兽送去墓地时 | `.draw 1` |  |  |  |
| 光灵使 莱娜 | Lyna the Light Charmer | 3 | 500 / 1500 | 反转 | `.control { attrs := [.light] } { how := .hold }` |  |  |  |
| 机甲卫兵 | Machina Defender | 4 | 1200 / 1800 | 反转 | `.search { name := some "督战官 科文顿" } false` |  |  |  |
| 机甲士兵 | Machina Soldier | 4 | 1600 / 1500 | 通常召唤成功时，自己场上没有别的怪兽 | `.summonCard .hand { series := some "Machina", except := ["机甲士兵"] } none` | 是 |  | 是 |
| 魔力送葬士 | Magical Undertaker | 2 | 400 / 400 | 反转 | `.reborn { races := [.spellcaster], maxLevel := 4 } false` | 是 |  |  |
| 圣魔术师 | Magician of Faith | 1 | 300 / 400 | 反转 | `.recover { sort := .spell none }` |  |  |  |
| 炎龙 | Magna Drago | 2 | 1400 / 600 | 给与对方战斗伤害时 | `.grow { n := 200 }` |  |  |  |
| 电磁蚊 | Magnetic Mosquito | 3 | 300 / 1000 | 反转 | `.destroyMonsters true true { races := [.machine] }` |  |  |  |
| 光神机-闪空 | Majestic Mech - Senku | 4 | 1000 / 500 | 直接攻击给与对方战斗伤害时 | `.draw 1` |  |  |  |
| 食恶餐刀鬼 | Malicevorous Knife | 2 | 600 / 100 | 通常召唤成功时 | `.reborn { series := some "Malicevorous", except := ["食恶餐刀鬼"] } false` | 是 |  | 是 |
| 食人虫 | Man-Eater Bug | 2 | 450 / 600 | 反转 | `.destroyMonster { faceDown := true }` |  |  |  |
| 暗之假面 | Mask of Darkness | 2 | 900 / 400 | 反转 | `.recover { sort := .trap none }` |  |  |  |
| 假面龙 | Masked Dragon | 3 | 1400 / 1100 | 被战斗破坏送去墓地时 | `.summonCard .deck { races := [.dragon], maxAtk := some 1500 } none` | 是 |  | 是 |
| 假面魔道士 | Masked Sorcerer | 4 | 900 / 1400 | 给与对方战斗伤害时 | `.draw 1` |  |  |  |
| 魔神 大神机 | Mekanikal Arkfiend | 4 | 100 / 2100 | 给与对方战斗伤害时 | `.summonCard .handOrGrave { normal := true } none` | 是 |  | 是 |
| 水精鳞-深渊琳德 | Mermail Abysslinde | 3 | 1500 / 1200 | 场上被破坏送去墓地时 | `.summonCard .deck { series := some "Mermail", except := ["水精鳞-深渊琳德"] } none` | 是 | 按卡名 |  |
| 千年蝎 | Millennium Scorpion | 5 | 2000 / 1800 | 战斗破坏对方怪兽送去墓地时 | `.grow { n := 500 }` |  |  |  |
| 伊比 | Minar | 3 | 850 / 750 | 被对方的效果从手卡丢弃去墓地时 | `.damage 1000 0` |  |  |  |
| 地雷石人 | Mine Golem | 3 | 1000 / 1900 | 被战斗破坏送去墓地时 | `.damage 500 0` |  |  |  |
| 冰帝 美比乌斯 | Mobius the Frost Monarch | 6 | 2400 / 1000 | 通常召唤成功时 | `.destroyCards [{ monsters := false }, { monsters := false }] true` | 是 |  | 是 |
| 毛扎 | Moja | 1 | 100 / 100 | 被战斗破坏送去墓地时 | `.recover { races := [.beast], minLevel := 4, maxLevel := 4 }` | 是 |  | 是 |
| 月光蝶 | Moonlit Papillon | 4 | 1200 / 1600 | 从场上送去墓地时 | `.summonCard .deck { series := some "Butterspy", maxLevel := 4 } none` | 是 |  | 是 |
| 变形壶 | Morphing Jar | 2 | 700 / 600 | 反转 | `.handReset (some 5)` |  |  |  |
| 母灰熊 | Mother Grizzly | 4 | 1400 / 1000 | 被战斗破坏送去墓地时 | `.summonCard .deck { attrs := [.water], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 怒气冲冲的队长 | Motivating Captain | 1 | 400 / 1200 | 通常召唤成功时 | `.reborn { maxLevel := 4 } true true` | 是 |  | 是 |
| 杀人马铃薯 | Mystic Potato | 4 | 1400 / 1100 | 场上被卡的效果破坏送去墓地时 | `.summonCard .deck { attrs := [.dark], maxAtk := some 1500, except := ["杀人马铃薯"] } (some .attack)` | 是 |  |  |
| 谜之剑士 LV2 | Mystic Swordsman LV2 | 2 | 900 / 0 | 攻击的伤害步骤开始时，攻击对象是里侧守备表示的怪兽 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 杀人番茄 | Mystic Tomato | 4 | 1400 / 1100 | 被战斗破坏送去墓地时 | `.summonCard .deck { attrs := [.dark], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 纳米破坏者 | Nanobreaker | 4 | 1600 / 1800 | 攻击的伤害步骤开始时，攻击对象是表侧表示的 3 星以下的怪兽 | `.destroyFoe [.attack, .defense] { minLevel := 1, maxLevel := 3 }` |  |  |  |
| 自然壁 | Naturia Cliff | 4 | 1500 / 1000 | 从场上送去墓地时 | `.summonCard .deck { series := some "Naturia", maxLevel := 4 } (some .attack)` | 是 |  | 是 |
| 自然茄子 | Naturia Eggplant | 2 | 1000 / 700 | 从场上送去墓地时 | `.recover { series := some "Naturia", except := ["自然茄子"] }` | 是 |  | 是 |
| 自然南瓜 | Naturia Pumpkin | 4 | 1400 / 800 | 通常召唤成功时，对方场上有怪兽 | `.summonCard .hand { series := some "Naturia" } none` | 是 |  | 是 |
| 死之花 | Necro Fleur | 1 | 0 / 0 | 被卡的效果破坏送去墓地时 | `.summonCard .deck { name := some "时花之魔女" } none` | 是 |  |  |
| 钢针螯 | Needle Burrower | 5 | 1700 / 1700 | 战斗破坏对方怪兽送去墓地时 | `.foe (.level 500) false` |  |  |  |
| 针虫 | Needle Worm | 2 | 750 / 600 | 反转 | `.mill 0 5` |  |  |  |
| 阴间领路人 | Newdoria | 4 | 1200 / 800 | 被战斗破坏送去墓地时 | `.destroyMonster { faceDown := true }` |  |  |  |
| 夜尽巫师 | Night's End Sorcerer | 2 | 1300 / 400 | 特殊召唤成功时 | `.banishGraves { sort := .any } 2` | 是 |  | 是 |
| 迅捷河狸 | Nimble Beaver | 2 | 400 / 100 | 通常召唤成功时 | `.summonCard .deckOrGrave { series := some "Nimble", maxLevel := 3 } none` | 是 |  | 是 |
| 迅捷鼯鼠 | Nimble Momonga | 2 | 1000 / 100 | 被战斗破坏送去墓地时 | `.swarm { f := { name := some "迅捷鼯鼠" }, pos := some .faceDown, opt := true, heal := 1000 }` |  |  |  |
| 迅捷翻车鱼 | Nimble Sunfish | 2 | 1000 / 100 | 被战斗破坏送去墓地时 | `.dump { races := [.fish] }`，接着处理 `{ did := .picked, wait := true, next := .pick (.summonCard .deck { name := some "迅捷翻车鱼" } none) true }` |  |  |  |
| 忍者头领 佐助 | Ninja Grandmaster Sasuke | 4 | 1800 / 1000 | 攻击的伤害步骤开始时，攻击对象是表侧守备表示的怪兽 | `.destroyFoe [.defense, .faceDown] { faceDown := true }` |  |  |  |
| 氮素同调士 | Nitro Synchron | 2 | 300 / 100 | 作为 `{ series := some "Nitro" }` 怪兽的同调素材送去墓地时 | `.draw 1` |  |  |  |
| 异色眼龙 | Odd-Eyes Dragon | 7 | 2500 / 2000 | 战斗破坏对方怪兽送去墓地时 | `.foe (.atk true) false` |  |  |  |
| 执着的老魔术师 | Old Vindictive Magician | 2 | 450 / 600 | 反转 | `.destroyMonster { side := some .opp, faceDown := true }` |  |  |  |
| 企鹅士兵 | Penguin Soldier | 2 | 750 / 500 | 反转 | `.bounceCards [{ spellTraps := false }, { spellTraps := false }] true` | 是 |  |  |
| 娱乐伙伴 助手驴 | Performapal Friendonkey | 3 | 1600 / 600 | 通常召唤成功时 | `.summonCard .handOrGrave { series := some "Performapal", maxLevel := 4 } none` | 是 |  | 是 |
| 小翼龙 | Petiteranodon | 2 | 500 / 500 | 被卡的效果破坏送去墓地时 | `.summonCard { fromDeck := true, limit := .noAttack } { races := [.dinosaur], minLevel := 4 } none` |  |  |  |
| 幻影魔术士 | Phantom Magician | 3 | 600 / 700 | 被战斗破坏送去墓地时 | `.summonCard .deck { series := some "HERO", maxAtk := some 1000 } (some .defense)` | 是 |  | 是 |
| 光子帝王 | Photon Caesar | 8 | 2000 / 2800 | 通常召唤、反转召唤成功时 | `.summonCard .handOrDeck { name := some "光子帝王" } none` | 是 |  | 是 |
| 光子翼龙 | Photon Wyvern | 7 | 2500 / 2000 | 通常召唤、反转召唤成功时 | `.sweep { mine := false, monsters := true, faceUp := false }` |  |  |  |
| 剧毒木乃伊 | Poison Mummy | 4 | 1000 / 1800 | 反转 | `.damage 500 0` |  |  |  |
| 袖珍龙 | Poki Draco | 3 | 200 / 100 | 通常召唤成功时 | `.search { name := some "袖珍龙" } false` | 是 |  | 是 |
| 占术姬 弓箭风精 | Prediction Princess Arrowsylph | 4 | 1000 / 1400 | 反转 | `.search { sort := .spell (some .ritual) } false true` | 是 |  |  |
| 占术姬 水晶球水精 | Prediction Princess Crystaldine | 5 | 1400 / 2200 | 反转 | `.search { only := some .ritual } false true` | 是 |  |  |
| 剑之女王 | Princess of Tsurugi | 3 | 900 / 700 | 反转 | `.tally 500 { oppSpellTraps := true, need := false }` |  |  |  |
| 念力王牌机师 | Psychic Ace | 2 | 1000 / 0 | 场上的这张卡被解放时 | `.destroyCard {}` | 是 |  |  |
| 念力帝皇 | Psychic Emperor | 6 | 2400 / 1000 | 通常召唤、特殊召唤成功时 | `.tally 500 { myGrave := some { races := [.psychic] }, need := false } true` |  |  |  |
| 金字塔龟 | Pyramid Turtle | 4 | 1200 / 1400 | 被战斗破坏送去墓地时 | `.summonCard .deck { races := [.zombie], maxDef := some 2000 } none` | 是 |  | 是 |
| 速攻扳手骑士 | Quick-Span Knight | 3 | 1000 / 800 | 作为同调素材送去墓地时 | `.pump { f := { side := some .opp }, up := false, n := 500 }` |  |  |  |
| 真次世代破碎机 | R-Genex Crusher | 2 | 800 / 800 | 通常召唤成功时 | `.search { series := some "R-Genex", minLevel := 4, maxLevel := 4 } false` | 是 |  | 是 |
| 真次世代锅炉人 | R-Genex Magma | 3 | 1000 / 200 | 通常召唤成功时 | `.search { series := some "R-Genex", minLevel := 2, maxLevel := 2 } false` | 是 |  | 是 |
| 真次世代协调员 | R-Genex Overseer | 2 | 200 / 100 | 通常召唤、特殊召唤成功时 | `.summonCard .hand { series := some "Genex", maxLevel := 3 } none` | 是 |  | 是 |
| 真次世代涡轮人 | R-Genex Turbo | 4 | 1500 / 1300 | 通常召唤成功时 | `.search { series := some "Genex", minLevel := 1, maxLevel := 1 } false` | 是 |  | 是 |
| 光明之灵 | Radiant Spirit | 7 | 2000 / 1500 | 被战斗破坏送去墓地时 | `.destroyMonsters true true { faceDown := true, notAttrs := [.light] }` |  |  |  |
| 幻惑之大花草 | Rafflesia Seduction | 2 | 300 / 900 | 反转 | `.control {}` |  |  |  |
| 狂怒大地 | Raging Earth | 7 | 2000 / 1500 | 被战斗破坏送去墓地时 | `.destroyMonsters true true { faceDown := true, notAttrs := [.earth] }` |  |  |  |
| 雷-鸣 | Rai-Mei | 3 | 1400 / 1200 | 被战斗破坏送去墓地时 | `.search { attrs := [.light], maxLevel := 2 } false` | 是 |  | 是 |
| 剃刀蜥蜴 | Razor Lizard | 3 | 1500 / 300 | 攻击的伤害步骤开始时，攻击对象是里侧守备表示的怪兽，自己场上有别的表侧表示的 `{ races := [.reptile] }` 怪兽 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 重建鹿 | Rebuildeer | 4 | 1800 / 800 | 战斗破坏对方怪兽时 | `.reborn { races := [.cyberse], maxAtk := some 1500 } false` | 是 |  | 是 |
| 红色零件 | Red Gadget | 4 | 1300 / 1500 | 通常召唤、特殊召唤成功时 | `.search { name := some "黄色零件" } false` | 是 |  | 是 |
| 朱雀召唤士 | Red Sparrow Summoner | 4 | 1600 / 1300 | 被对方攻击的怪兽战斗破坏送去墓地时 | `.summonCard .deck { races := [.warrior], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 爬虫妖蛇 | Reptilianne Viper | 2 | 0 / 0 | 通常召唤成功时 | `.control {} { only := .noAtk }` | 是 |  | 是 |
| 复仇的女战士 罗丝 | Rose, Warrior of Revenge | 4 | 1600 / 600 | 给与对方战斗伤害时 | `.damage 300 0` |  |  |  |
| 王家骑士 | Royal Knight | 3 | 1300 / 800 | 战斗破坏对方怪兽送去墓地时 | `.foe .dfn true` |  |  |  |
| 龙骨鬼 | Ryu Kokki | 6 | 2400 / 2000 | 战斗的伤害步骤结束时，和表侧表示的 `{ races := [.warrior, .spellcaster] }` 怪兽战斗 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 石像怪道化师 | Ryu-Kishin Clown | 2 | 800 / 500 | 召唤·反转召唤·特殊召唤成功时 | `.repos true true { atk := true, dfn := true }` |  |  |  |
| 圣鸟 仙鹤 | Sacred Crane | 4 | 1600 / 400 | 特殊召唤成功时 | `.draw 1` |  |  |  |
| 静寂之圣者 | Sage of Silence | 4 | 1400 / 1000 | 战斗破坏对方怪兽时 | `.later` |  |  |  |
| 平稳之贤者 | Sage of Stillness | 4 | 1400 / 1000 | 战斗破坏对方怪兽时 | `.later` |  |  |  |
| 打捞战士 | Salvage Warrior | 5 | 1900 / 1600 | 通常召唤成功时 | `.summonCard .handOrGrave { only := some .tuner } none` | 是 |  | 是 |
| 三眼怪 | Sangan | 3 | 1000 / 600 | 从场上送去墓地时 | `.search { maxAtk := some 1500 } true` |  | 按卡名 |  |
| 一刀两断侍 | Sasuke Samurai | 2 | 500 / 800 | 攻击的伤害步骤开始时，攻击对象是里侧守备表示的怪兽 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 星因士 左旗一 | Satellarknight Alsahm | 4 | 1400 / 1800 | 召唤·反转召唤·特殊召唤成功时 | `.damage 1000 0` | 是 | 按卡名 |  |
| 星因士 河鼓二 | Satellarknight Altair | 4 | 1700 / 1300 | 召唤·反转召唤·特殊召唤成功时 | `.reborn { series := some "tellarknight", except := ["星因士 河鼓二"] } true`，接着处理 `{ next := .fx (.swear { atkOnly := some { series := some "tellarknight" } }) }` | 是 | 按卡名 |  |
| 星因士 天津四 | Satellarknight Deneb | 4 | 1500 / 1000 | 召唤·反转召唤·特殊召唤成功时 | `.search { series := some "tellarknight", except := ["星因士 天津四"] } false` | 是 | 按卡名 |  |
| 星因士 参宿七 | Satellarknight Rigel | 4 | 1900 / 700 | 召唤·反转召唤·特殊召唤成功时 | `.pump { f := { series := some "tellarknight" }, n := 500 }` | 是 | 按卡名 |  |
| 星因士 天市右垣七 | Satellarknight Unukalhai | 4 | 1800 / 1000 | 召唤·反转召唤·特殊召唤成功时 | `.dump { series := some "tellarknight", sort := .any, except := ["星因士 天市右垣七"] }` | 是 | 按卡名 |  |
| 星因士 织女一 | Satellarknight Vega | 4 | 1200 / 1600 | 召唤·反转召唤·特殊召唤成功时 | `.summonCard .hand { series := some "tellarknight", except := ["星因士 织女一"] } none` | 是 | 按卡名 |  |
| 暗黑界的斥候 斯卡 | Scarr, Scout of Dark World | 2 | 500 / 500 | 被战斗破坏送去墓地时 | `.search { series := some "Dark World", maxLevel := 4 } false` |  |  |  |
| 恶魔驯服者 | Shadow Tamer | 3 | 800 / 700 | 反转 | `.control { races := [.fiend] }` |  |  |  |
| 紫炎的足轻 | Shien's Footsoldier | 2 | 700 / 300 | 被战斗破坏送去墓地时 | `.summonCard .deck { series := some "Six Samurai", maxLevel := 3 } none` | 是 |  | 是 |
| 光辉天使 | Shining Angel | 4 | 1400 / 800 | 被战斗破坏送去墓地时 | `.summonCard .deck { attrs := [.light], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 寂静深渊 | Silent Abyss | 7 | 2000 / 1500 | 被战斗破坏送去墓地时 | `.destroyMonsters true true { faceDown := true, notAttrs := [.water] }` |  |  |  |
| 暗黑链齿怪 | Sinister Sprocket | 1 | 400 / 0 | 作为 `{ attrs := [.dark] }` 怪兽的同调素材送去墓地时 | `.destroyCard { monsters := false, faceDown := false }` | 是 |  |  |
| 骸骨天使 | Skelengel | 2 | 900 / 400 | 反转 | `.draw 1` |  |  |  |
| 骷髅骑士 | Skull Knight #2 | 3 | 1000 / 1200 | 为 `{ races := [.fiend] }` 怪兽的上级召唤而解放时 | `.summonCard .deck { name := some "骷髅骑士" } none` |  |  |  |
| 嗅探龙 | Sniffer Dragon | 2 | 800 / 400 | 通常召唤、特殊召唤成功时 | `.search { name := some "嗅探龙" } false` | 是 | 按卡名 |  |
| 雪人食人怪 | Snowman Eater | 3 | 0 / 1900 | 反转 | `.destroyCard { spellTraps := false, faceDown := false }` |  |  |  |
| 音速鸟 | Sonic Bird | 4 | 1400 / 1000 | 通常召唤、反转召唤成功时 | `.search { sort := .spell (some .ritual) } false` | 是 |  | 是 |
| 声波干扰虫 | Sonic Jammer | 2 | 350 / 650 | 反转 | `.gag false true { spells := true }` |  |  |  |
| 疾行机人 双球悠悠 | Speedroid Double Yoyo | 4 | 1400 / 1400 | 通常召唤成功时 | `.reborn { series := some "Speedroid", maxLevel := 3 } false` | 是 |  | 是 |
| 魔导书士 巴特尔 | Spellbook Magician of Prophecy | 2 | 500 / 400 | 召唤·反转时 | `.search { series := some "Spellbook", sort := .spell none } false` |  |  |  |
| 呼魂者 | Spirit Caller | 3 | 1000 / 1000 | 反转 | `.reborn { maxLevel := 3, normal := true } false` | 是 |  |  |
| 光天使 天翼 | Star Seraph Scout | 4 | 1200 / 1800 | 通常召唤成功时 | `.summonCard .hand { series := some "Star Seraph" } none` | 是 |  | 是 |
| 侵入魔鬼的呼唤者 | Steelswarm Caller | 4 | 1700 / 0 | 为 `{ series := some "Steelswarm" }` 怪兽的上级召唤而解放时 | `.summonCard .deck { series := some "Steelswarm", maxLevel := 4 } none` | 是 |  | 是 |
| 地狱治安警察 | Stygian Security | 1 | 100 / 600 | 被战斗破坏送去墓地时 | `.summonCard .deck { races := [.fiend], minLevel := 1, maxLevel := 1 } none` |  |  |  |
| 阳光妖精 | Sunny Pixie | 1 | 300 / 400 | 作为 `{ attrs := [.light] }` 怪兽的同调素材送去墓地时 | `.gainLP 1000` |  |  |  |
| 超重武者 鼓-3 | Superheavy Samurai Drum | 1 | 300 / 300 | 场上被破坏送去墓地时 | `.reborn { series := some "Superheavy Samurai", except := ["超重武者 鼓-3"] } false` | 是 | 按卡名 |  |
| 极星灵 暗精灵 | Svartalf of the Nordic Alfar | 5 | 1400 / 1600 | 通常召唤成功时 | `.recover { series := some "Nordic" }` | 是 |  | 是 |
| 同调融合者 | Synchro Fusionist | 2 | 800 / 600 | 作为同调素材送去墓地时 | `.search { series := some "Polymerization", orSeries := some "Fusion", sort := .spell none } false` | 是 |  |  |
| 同调士探索者 | Synchron Explorer | 2 | 0 / 700 | 通常召唤成功时 | `.reborn { series := some "Synchron" } false true` | 是 |  | 是 |
| 科技属 喷气猎鹰 | T.G. Jet Falcon | 3 | 1400 / 1200 | 作为同调素材送去墓地时 | `.damage 500 0` |  |  |  |
| 魔装战士 地虎 | Terratiger, the Empowered Warrior | 4 | 1800 / 1200 | 通常召唤成功时 | `.summonCard .hand { maxLevel := 4, normal := true } (some .defense)` | 是 |  | 是 |
| 奴隶猿 | Test Ape | 2 | 700 / 300 | 被战斗破坏送去墓地时 | `.summonCard .deck { series := some "Gladiator Beast", maxLevel := 4 } none` | 是 |  | 是 |
| 提婆 | Teva | 5 | 2000 / 1500 | 通常召唤成功时 | `.later` |  |  |  |
| 恶魔烹调师 | The Bistro Butcher | 4 | 1800 / 1000 | 给与对方战斗伤害时 | `.draws 0 2` |  |  |  |
| 魔轰神兽 凯希 | The Fabled Catsith | 1 | 800 / 600 | 被丢弃去墓地时 | `.destroyCard { faceDown := false }` |  |  |  |
| 千根针 | Thousand Needles | 4 | 1000 / 1800 | 被攻击的伤害步骤结束时，这张卡是守备表示、守备力比攻击怪兽的攻击力高 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 三千根针 | Three Thousand Needles | 8 | 3000 / 1800 | 被攻击的伤害步骤结束时，这张卡是守备表示、守备力比攻击怪兽的攻击力高 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 虎龙 | Tiger Dragon | 6 | 2400 / 1800 | 把 `{ races := [.dragon] }` 怪兽解放作上级召唤成功时 | `.destroyCards [{ monsters := false, side := some .opp, faceUp := false, noField := true }, { monsters := false, side := some .opp, faceUp := false, noField := true }] true` | 是 |  | 是 |
| 铁皮金鱼 | Tin Goldfish | 4 | 800 / 2000 | 通常召唤成功时 | `.summonCard .hand { minLevel := 4, maxLevel := 4 } none` | 是 |  | 是 |
| 三轮车人 | Tricular | 3 | 300 / 300 | 被战斗破坏送去墓地时 | `.summonCard .handOrDeck { name := some "二轮车人" } none` | 是 |  | 是 |
| 三叉戟战士 | Trident Warrior | 4 | 1800 / 1200 | 通常召唤成功时 | `.summonCard .hand { minLevel := 3, maxLevel := 3 } none` | 是 |  | 是 |
| 军队龙 | Troop Dragon | 2 | 700 / 800 | 被战斗破坏送去墓地时 | `.summonCard .deck { name := some "军队龙" } none` |  |  |  |
| 两千根针 | Two Thousand Needles | 5 | 2000 / 1800 | 被攻击的伤害步骤结束时，这张卡是守备表示、守备力比攻击怪兽的攻击力高 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 飞碟龟 | UFO Turtle | 4 | 1400 / 1200 | 被战斗破坏送去墓地时 | `.summonCard .deck { attrs := [.fire], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 飞碟机人 | UFOroid | 6 | 1200 / 1200 | 被战斗破坏送去墓地时 | `.summonCard .deck { races := [.machine], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 超热血本垒打王 | Ultimate Baseball Homerun King | 4 | 1500 / 300 | 战斗破坏对方怪兽时 | `.grow { n := 1000 }` | 是 |  | 是 |
| 暗冥之魂 | Umbral Soul | 7 | 2000 / 1500 | 被战斗破坏送去墓地时 | `.destroyMonsters true true { faceDown := true, notAttrs := [.dark] }` |  |  |  |
| 破面龙 | Unmasked Dragon | 3 | 1400 / 1100 | 被战斗破坏送去墓地时 | `.summonCard .deck { races := [.wyrm], maxDef := some 1500 } none` | 是 |  | 是 |
| 吸血鬼杀手 | Vampire Hunter | 4 | 1600 / 1600 | 战斗的伤害步骤开始时，和表侧表示的 `{ attrs := [.dark] }` 怪兽战斗 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 吸血树熊 | Vampiric Koala | 4 | 1800 / 1500 | 和怪兽战斗给与对方战斗伤害时 | `.hurtGain` |  |  |  |
| 血兰 | Vampiric Orchis | 4 | 1700 / 1000 | 通常召唤成功时 | `.summonCard .hand { name := some "死亡石斛" } none` | 是 |  | 是 |
| 堇菜之魔女 | Violet Witch | 4 | 1100 / 1200 | 被战斗破坏送去墓地时 | `.search { races := [.plant], maxDef := some 1500 } false` |  |  |  |
| 火山火箭弹 | Volcanic Rocket | 4 | 1900 / 1400 | 召唤·反转召唤·特殊召唤成功时 | `.search { series := some "Blaze Accelerator", sort := .any } false true` | 是 |  | 是 |
| 大日立方体 | Vylon Cube | 3 | 800 / 800 | 作为 `{ attrs := [.light] }` 怪兽的同调素材送去墓地时 | `.search { sort := .spell (some .equip) } false` | 是 |  |  |
| 荒野的女战士 | Warrior Lady of the Wasteland | 4 | 1100 / 1200 | 被战斗破坏送去墓地时 | `.summonCard .deck { attrs := [.earth], races := [.warrior], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 电气金鱼 | Wattbetta | 2 | 100 / 0 | 直接攻击给与对方战斗伤害时 | `.foeDiscard` |  |  |  |
| 真空鼬鼠 | Whirlwind Weasel | 3 | 500 / 1500 | 反转 | `.gag false true { spells := true, traps := true }` |  |  |  |
| 白衣忍者 | White Ninja | 4 | 1500 / 800 | 反转 | `.destroyMonster { faceDown := true, defense := some true }` |  |  |  |
| 控件小子 | Widget Kid | 3 | 1500 / 900 | 通常召唤、特殊召唤成功时 | `.summonCard .hand { races := [.cyberse] } (some .defense)` | 是 | 按卡名 |  |
| 发条蜜蜂 | Wind-Up Honeybee | 1 | 100 / 300 | 被战斗破坏送去墓地时 | `.summonCard .deck { series := some "Wind-Up", maxLevel := 4 } none` | 是 |  | 是 |
| 薰风的贤者 温达尔 | Windaar, Sage of Gusto | 6 | 2000 / 1000 | 战斗破坏对方怪兽送去墓地时 | `.reborn { series := some "Gusto", maxLevel := 3 } true` | 是 |  | 是 |
| 风魔女-玻璃铃 | Windwitch - Glass Bell | 4 | 1500 / 1500 | 通常召唤、特殊召唤成功时 | `.search { series := some "Windwitch", except := ["风魔女-玻璃铃"] } false`，接着处理 `{ next := .fx (.swear { noSpecial := true, spExcept := some { attrs := [.wind] } }) }` | 是 | 按卡名 |  |
| 羽翼栗子球 | Winged Kuriboh | 1 | 300 / 200 | 场上被破坏送去墓地时 | `.relief { avoid := true }` |  |  |  |
| 黑森林的魔女 | Witch of the Black Forest | 4 | 1100 / 1200 | 从场上送去墓地时 | `.search { maxDef := some 1500 } true` |  | 按卡名 |  |
| 阿波克立普斯异虫 | Worm Apocalypse | 1 | 300 / 200 | 反转 | `.destroySpellTrap` |  |  |  |
| 巴尔萨斯异虫 | Worm Barses | 3 | 1400 / 1500 | 通常召唤成功时 | `.repos true true { dfn := true, down := some true }` |  |  |  |
| 卡尔塔罗斯异虫 | Worm Cartaros | 4 | 1200 / 500 | 反转 | `.search { races := [.reptile], series := some "Worm", maxLevel := 4 } false` |  |  |  |
| 迪米克雷斯异虫 | Worm Dimikles | 4 | 1700 / 1400 | 反转 | `.grow { n := 300, dfn := true }` |  |  |  |
| 风灵使 薇茵 | Wynn the Wind Charmer | 3 | 500 / 1500 | 反转 | `.control { attrs := [.wind] } { how := .hold }` |  |  |  |
| XX-剑士 埃默斯布莱德 | XX-Saber Emmersblade | 3 | 1300 / 800 | 被战斗破坏送去墓地时 | `.summonCard .deck { series := some "X-Saber", maxLevel := 4 } none` | 是 |  | 是 |
| XX-剑士 雷吉格拉 | XX-Saber Ragigura | 1 | 200 / 1000 | 通常召唤、特殊召唤成功时 | `.recover { series := some "X-Saber" }` | 是 |  | 是 |
| 黄色零件 | Yellow Gadget | 4 | 1200 / 1200 | 通常召唤、特殊召唤成功时 | `.search { name := some "绿色零件" } false` | 是 |  | 是 |
| 横纲犬 | Yokotuner | 1 | 800 / 600 | 通常召唤成功时 | `.summonCard { fromHand := true, fromGrave := true, negate := true } { only := some .tuner } none` | 是 |  | 是 |
| 妖仙兽 凶旋岚 | Yosenju Magat | 6 | 2000 / 100 | 通常召唤成功时 | `.summonCard .deck { series := some "Yosenju", except := ["妖仙兽 凶旋岚"] } none` | 是 |  |  |
| 雷帝 扎博尔格 | Zaborg the Thunder Monarch | 5 | 2400 / 1000 | 通常召唤成功时 | `.destroyMonster { faceDown := true }` |  |  |  |
| 刷拉拉骑士 | Zubaba Knight | 3 | 1600 / 900 | 攻击的伤害步骤开始时，攻击对象是表侧守备表示的怪兽 | `.destroyFoe [.defense, .faceDown] { faceDown := true }` |  |  |  |
| 死亡骆驼 | Des Lacooda | 3 | 500 / 600 | 反转召唤成功时 | `.draw 1` |  |  |  |
| 我我我妹妹 | Gagaga Sister | 2 | 200 / 800 | 通常召唤成功时 | `.search { series := some "Gagaga", sort := .spellTrap } false` | 是 |  | 是 |
| 银河召唤师 | Galaxy Summoner | 4 | 1600 / 1400 | 通常召唤、特殊召唤成功时 | `.reborn { series := some "Photon", orSeries := some "Galaxy", except := ["银河召唤师"] } true` | 是 | 按卡名 |  |
| 番兵石人 | Golem Sentry | 4 | 800 / 1800 | 反转召唤成功时 | `.bounce { spellTraps := false, side := some .opp }` |  |  |  |
| 花花矮蛋 | Humpty Grumpty | 3 | 1400 / 0 | 反转召唤成功时 | `.grow { n := 800 }` |  |  |  |
| 朱罗纪暴龙 | Jurrac Tyrannus | 7 | 2500 / 1400 | 战斗破坏对方怪兽送去墓地时 | `.grow { n := 300 }` |  |  |  |
| 美杜莎蠕虫 | Medusa Worm | 2 | 500 / 600 | 反转召唤成功时 | `.destroyMonster { side := some .opp, faceDown := true }` |  |  |  |
| 闪闪妖@火灵天星 | Pikari @Ignister | 4 | 1200 / 600 | 通常召唤、特殊召唤成功时 | `.search { series := some "A.I.", sort := .spellTrap } false` | 是 | 按卡名 |  |
| 隐形鸟 | Stealth Bird | 3 | 700 / 1700 | 反转召唤成功时 | `.damage 1000 0` |  |  |  |
| 蝗虫的军势 | Swarm of Locusts | 3 | 1000 / 500 | 反转召唤成功时 | `.destroyCard { monsters := false, side := some .opp }` |  |  |  |
| 圣甲虫群 | Swarm of Scarabs | 3 | 500 / 1000 | 反转召唤成功时 | `.destroyMonster { side := some .opp, faceDown := true }` |  |  |  |
| 天空骑士 珀耳修斯 | Airknight Parshath | 5 | 1900 / 1400 | 给与对方战斗伤害时 | `.draw 1` |  |  |  |
| 亚马逊灵术师 | Amazoness Spiritualist | 2 | 800 / 1800 | 特殊召唤成功时 | `.search { name := some "融合", sort := .spell none } false` | 是 | 按卡名 |  |
| 荒魂 | Aratama | 4 | 800 / 1800 | 召唤·反转时 | `.search { only := some .spirit, except := ["荒魂"] } false` | 是 |  | 是 |
| 巨大钻土虫 | Aztekipede, the Worm Warrior | 4 | 1900 / 400 | 给与对方战斗伤害时 | `.mill 0 1` |  |  |  |
| 燃烧拳击手 护头拳手 | Battlin' Boxer Headgeared | 4 | 1000 / 1800 | 通常召唤成功时 | `.dump { series := some "Battlin' Boxer" }` | 是 |  | 是 |
| 暗黑龙 坍缩星蛇 | Black Dragon Collapserpent | 4 | 1800 / 1700 | 从场上送去墓地时 | `.search { name := some "辉白龙 暴源翼龙" } false` | 是 |  |  |
| 黑羽-极北之布利扎德 | Blackwing - Blizzard the Far North | 2 | 1300 / 0 | 通常召唤成功时 | `.reborn { series := some "Blackwing", maxLevel := 4 } true` | 是 |  | 是 |
| 黑羽-沙尘之哈麦丹 | Blackwing - Harmattan the Dust | 2 | 800 / 800 | 通常召唤、特殊召唤成功时 | `.setStat { who := (.one { side := some .mine, minLevel := 1, others := true, series := some "Blackwing" }), val := .same, atk := false, lv := some .add, own := true, copy := true }` | 是 |  | 是 |
| 黑羽-突风之颪 | Blackwing - Oroshi the Squall | 1 | 400 / 600 | 作为同调素材送去墓地时 | `.repos true true { atk := true, dfn := true, down := some true }` | 是 |  |  |
| 积木蜘蛛 | Block Spider | 1 | 0 / 100 | 特殊召唤成功时 | `.summonCard .deck { name := some "积木蜘蛛" } none` | 是 | 按卡名 |  |
| 电子幼体 | Cyber Larva | 1 | 400 / 600 | 被战斗破坏送去墓地时 | `.summonCard .deck { name := some "电子幼体" } none` | 是 |  | 是 |
| 电子界白帽客 | Cyberse White Hat | 6 | 1800 / 2400 | 作为连接素材送去墓地时 | `.raise { mine := false, opp := true, up := false, n := 1000, need := true }` | 是 |  |  |
| 沙尘之恶灵 | Dark Dust Spirit | 6 | 2200 / 1800 | 召唤·反转时 | `.destroyMonsters true true { others := true }` |  |  |  |
| 文具电子人002 | Deskbot 002 | 2 | 500 / 500 | 特殊召唤成功时 | `.search { series := some "Deskbot", sort := .any } false` | 是 |  |  |
| 恶魔铲土虫 | Doom Dozer | 8 | 2800 / 2600 | 给与对方战斗伤害时 | `.mill 0 1` |  |  |  |
| 双头鲨 | Double Shark | 4 | 1200 / 1600 | 通常召唤成功时 | `.setStat { who := (.all true false { races := [.fish], minLevel := 4, maxLevel := 4 } true), val := .same, atk := false, lv := some (.op (.down 1)) }` | 是 |  | 是 |
| 钻头藤壶 | Drill Barnacle | 3 | 300 / 0 | 直接攻击给与对方战斗伤害时 | `.grow { n := 1000 }` |  |  |  |
| 元素龙 | Element Dragon | 4 | 1500 / 1200 | 战斗破坏对方怪兽时，(.field { attrs := [.wind] }) | `.encore` | 是 |  | 是 |
| 茫漠的死者 | Endless Decay | 5 | ? / 0 | 通常召唤、特殊召唤成功时 | `.setStat { who := .me, val := .foeLP, own := true }` |  |  |  |
| 凤凰 | Fenghuang | 6 | 2100 / 1800 | 召唤·反转时 | `.sweep { mine := false, faceUp := false }` |  |  |  |
| 炎王兽 麒麟 | Fire King Avatar Kirin | 3 | 1000 / 200 | 被破坏送去墓地时 | `.dump { attrs := [.fire] }` | 是 |  |  |
| 命运女郎·沃特莉 | Fortune Lady Water | 4 | ? / ? | 特殊召唤成功时，自己场上有「命运女郎·沃特莉」以外的「Fortune Lady」怪兽 | `.draw 2` |  |  |  |
| 不死之炎鸟 | Fushi No Tori | 4 | 1200 / 0 | 给与对方战斗伤害时 | `.hurtGain` |  |  |  |
| 银河战士 | Galaxy Soldier | 5 | 2000 / 0 | 特殊召唤成功时 | `.search { series := some "Galaxy" } false` | 是 | 按卡名 | 是 |
| 齿轮齿轮加速人 | Geargiaccelerator | 4 | 1400 / 800 | 从场上送去墓地时 | `.recover { series := some "Geargia", except := ["齿轮齿轮加速人"] }` | 是 |  | 是 |
| 二重士兵 | Gemini Soldier | 2 | 500 / 300 | 战斗的伤害计算后 | `.summonCard .deck { only := some .gemini, maxLevel := 4, except := ["二重士兵"] } none` | 是 |  |  |
| 死体守卫者 | Ghost Gardna | 4 | 0 / 1900 | 被破坏送去墓地时 | `.pump { f := { side := some .opp }, up := false, n := 1000 }` |  |  |  |
| 基冈提斯 | Gigantes | 4 | 1900 / 1300 | 被战斗破坏送去墓地时 | `.sweep {}` |  |  |  |
| 隆隆隆巨人 | Gogogo Giant | 4 | 2000 / 0 | 通常召唤成功时 | `.reborn { series := some "Gogogo" } true`，接着处理 `{ did := .landed, wait := true, next := .fx (.selfPos { atk := true }) .me }` | 是 |  | 是 |
| 刚鬼 头锤蝙蝠 | Gouki Headbatt | 2 | 800 / 0 | 从场上送去墓地时 | `.search { series := some "Gouki", sort := .any, except := ["刚鬼 头锤蝙蝠"] } false` | 是 | 按卡名 |  |
| 刚鬼 闪光斧踢蝎 | Gouki Riscorpio | 5 | 2300 / 0 | 从场上送去墓地时 | `.search { series := some "Gouki", sort := .any, except := ["刚鬼 闪光斧踢蝎"] } false` | 是 | 按卡名 |  |
| 地灵神 格兰索尔 | Grandsoil the Elemental Lord | 8 | 2800 / 2200 | 特殊召唤成功时 | `.reborn {} false (own := false)` | 是 | 按卡名 | 是 |
| 伟大天狗 | Great Long Nose | 5 | 1900 / 1700 | 给与对方战斗伤害时 | `.later` |  |  |  |
| 阳炎兽 刻耳柏洛斯 | Hazy Flame Cerbereus | 6 | 2000 / 200 | 被破坏送去墓地时 | `.search { series := some "Hazy", sort := .any } false` | 是 |  | 是 |
| 英豪挑战者 强袭之戟兵 | Heroic Challenger - Assault Halberd | 4 | 1800 / 200 | 给与对方战斗伤害时 | `.search { series := some "Heroic", sort := .any } false` | 是 |  | 是 |
| 火之迦具土 | Hino-Kagu-Tsuchi | 8 | 2800 / 2900 | 给与对方战斗伤害时 | `.later` |  |  |  |
| 拘束足 | Holding Legs | 4 | 800 / 600 | 召唤·反转召唤·特殊召唤成功时 | `.bounceSets true true` |  |  |  |
| 因菲尔诺 | Inferno | 4 | 1100 / 1900 | 战斗破坏对方怪兽送去墓地时 | `.damage 1500 0` |  |  |  |
| 翡翠骑士 | Jade Knight | 4 | 1000 / 1800 | 被战斗破坏送去墓地时 | `.search { attrs := [.light], races := [.machine], minLevel := 4, maxLevel := 4 } false` | 是 |  | 是 |
| 穿孔重机 凿岩台车 | Jumbo Drill | 4 | 1800 / 100 | 通常召唤成功时 | `.setStat { who := (.all true false { races := [.machine], minLevel := 1 } true), val := .same, atk := false, lv := some (.op (.up 1)) }` | 是 |  | 是 |
| 机巧商人 一七七 | Karakuri Merchant mdl 177 "Inashichi" | 2 | 500 / 1500 | 通常召唤成功时 | `.search { series := some "Karakuri", sort := .any } false` |  |  |  |
| 机巧忍者 九一九 | Karakuri Ninja mdl 919 "Kuick" | 4 | 1700 / 1500 | 战斗破坏对方怪兽送去墓地时 | `.reborn { series := some "Karakuri", maxLevel := 4 } true` |  |  |  |
| 机巧兵 二三六 | Karakuri Soldier mdl 236 "Nisamu" | 4 | 1400 / 200 | 被战斗破坏送去墓地时 | `.summonCard .deck { series := some "Karakuri", maxLevel := 4 } (some .attack)` | 是 |  | 是 |
| 机巧参谋 二四八 | Karakuri Strategist mdl 248 "Nishipachi" | 3 | 500 / 1600 | 通常召唤、特殊召唤成功时 | `.repos true true { atk := true, dfn := true, down := some true }` |  |  |  |
| 熔岩枪杖手 | Laval Lancelord | 6 | 2100 / 200 | 场上被破坏送去墓地时 | `.recover { attrs := [.fire] } .banished` | 是 |  | 是 |
| 左起子 | Lefty Driver | 2 | 300 / 100 | 特殊召唤成功时 | `.setStat { who := .me, val := .same, atk := false, lv := some (.op (.to 3)), own := true, lvMoves := true }` | 是 |  |  |
| 真炎王 凤凰不死鸟 | Legendary Fire King Ponix | 1 | 500 / 200 | 通常召唤、特殊召唤成功时 | `.search { series := some "Fire King", sort := .spellTrap } false` | 是 | 按卡名 |  |
| 真六武众-阴鬼 | Legendary Six Samurai - Kageki | 3 | 200 / 2000 | 通常召唤成功时 | `.summonCard .hand { series := some "Six Samurai", maxLevel := 4 } none` | 是 |  | 是 |
| 真六武众-竹刀 | Legendary Six Samurai - Shinai | 3 | 1500 / 1500 | 场上的这张卡被解放时 | `.recover { series := some "Six Samurai", except := ["真六武众-竹刀"] }` |  |  |  |
| 磨破罗魏 | Maharaghi | 4 | 1200 / 1700 | 召唤·反转时 | `.later` |  |  |  |
| 威风妖怪·乌 | Majespecter Crow - Yata | 4 | 1000 / 1500 | 通常召唤、特殊召唤成功时 | `.search { series := some "Majespecter", sort := .spell none } false` | 是 | 按卡名 | 是 |
| 威风妖怪·狸 | Majespecter Raccoon - Bunbuku | 3 | 1200 / 900 | 通常召唤、特殊召唤成功时 | `.search { series := some "Majespecter" } false` | 是 | 按卡名 | 是 |
| 冲锋陷阵的队长 | Marauding Captain | 3 | 1200 / 400 | 通常召唤成功时 | `.summonCard .hand { maxLevel := 4 } none` | 是 |  | 是 |
| 棉花糖 | Marshmallon | 3 | 300 / 500 | 被攻击的伤害计算后，攻击宣言时是里侧守备表示 | `.damage 1000 0` |  |  |  |
| 假面英雄 暮鸦 | Masked HERO Dusk Crow | 4 | 1200 / 1000 | 通常召唤、特殊召唤成功时 | `.search { series := some "Masked HERO", except := ["假面英雄 暮鸦"] } false true` | 是 | 按卡名 |  |
| 机皇兵 神陆一型 | Meklord Army of Granel | 4 | 1600 / 1200 | 通常召唤成功时 | `.setStat { who := (.one { side := some .opp }), val := .half }` | 是 |  | 是 |
| 机皇兵 神空一型 | Meklord Army of Skiel | 4 | 1200 / 1000 | 被战斗破坏送去墓地时 | `.summonCard .deck { series := some "Meklord Army" } none` | 是 |  | 是 |
| 月之魔术师 | Moon Magician | 4 | 1800 / 1500 | 通常召唤、特殊召唤成功时 | `.reborn { attrs := [.light], minLevel := 4, maxLevel := 4, except := ["月之魔术师"] } false (neg := true)` | 是 | 按卡名 |  |
| 谜之剑士 LV4 | Mystic Swordsman LV4 | 4 | 1900 / 1600 | 攻击的伤害步骤开始时，攻击对象是里侧守备表示的怪兽 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` |  |  |  |
| 极星工 伊瓦尔迪 | Nordic Smith Ivaldi | 4 | 1500 / 700 | 通常召唤、特殊召唤成功时 | `.search { series := some "Nordic Relic", sort := .any } false` | 是 | 按卡名 |  |
| 龙宫之姬 | Otohime | 3 | 0 / 100 | 召唤·反转时 | `.repos false true { atk := true, dfn := true }` | 是 |  | 是 |
| 光灵神 福斯奥拉热 | Phosphorage the Elemental Lord | 8 | 2800 / 2200 | 特殊召唤成功时 | `.destroyMonsters false true {}` | 是 | 按卡名 | 是 |
| 光子剑齿虎 | Photon Sabre Tiger | 3 | 2000 / 300 | 通常召唤、反转召唤成功时 | `.search { name := some "光子剑齿虎" } false` | 是 |  | 是 |
| 棘之妖精 | Prickle Fairy | 4 | 300 / 2000 | 战斗的伤害步骤结束时，和怪兽战斗 | `.tireFoe` |  |  |  |
| 灰灭都的巫女 | Priestess of the Ashened City | 4 | 1200 / 1300 | 通常召唤、特殊召唤成功时 | `.search { series := some "Ashened", sort := .any, except := ["灰灭都的巫女"] } false` | 是 | 按卡名 |  |
| 逆卷的炎之精灵 | Raging Flame Sprite | 3 | 100 / 200 | 直接攻击给与对方战斗伤害时 | `.grow { n := 1000 }` |  |  |  |
| 秘旋谍-天才 | SPYRAL Quik-Fix | 1 | 500 / 400 | 通常召唤、特殊召唤成功时 | `.search { series := some "SPYRAL GEAR", sort := .any } false` | 是 |  |  |
| 废铁破坏者 | Scrap Breaker | 6 | 2100 / 700 | 用自己的召唤规则特殊召唤成功时 | `.destroyMonster { series := some "Scrap", side := some .mine }` |  |  |  |
| 招神鸟 斯摩夫 | Simorgh, Bird of Bringing | 2 | 1000 / 1000 | 通常召唤成功时 | `.search { series := some "Simorgh", sort := .any, except := ["招神鸟 斯摩夫"] } false` | 是 | 按卡名 | 是 |
| 死神鸟 斯摩夫 | Simorgh, Bird of Calamity | 3 | 1500 / 200 | 通常召唤成功时 | `.dump { series := some "Simorgh", sort := .any, except := ["死神鸟 斯摩夫"] }` | 是 | 按卡名 | 是 |
| 幻奏的歌姬 索萝 | Solo the Melodious Songstress | 4 | 1600 / 1000 | 被战斗破坏送去墓地时 | `.summonCard .deck { series := some "Melodious", except := ["幻奏的歌姬 索萝"] } none` | 是 |  | 是 |
| 鱼叉鲨 | Spear Shark | 4 | 1600 / 1400 | 通常召唤成功时 | `.setStat { who := (.all true false { races := [.fish], minLevel := 3, maxLevel := 3 } true), val := .same, atk := false, lv := some (.op (.up 1)) }` | 是 |  | 是 |
| 疾行机人 竹马高跷 | Speedroid Horse Stilts | 4 | 1100 / 1100 | 通常召唤成功时 | `.summonCard .hand { series := some "Speedroid", maxLevel := 4 } none` | 是 |  | 是 |
| 疾行机人 56飞机 | Speedroid Rubberband Plane | 5 | 1800 / 0 | 通常召唤、特殊召唤成功时 | `.pump { up := false, n := 600 }` | 是 |  |  |
| 疾行机人 贝陀螺集合体 | Speedroid Terrortop | 3 | 1200 / 600 | 通常召唤、特殊召唤成功时 | `.search { series := some "Speedroid", except := ["疾行机人 贝陀螺集合体"] } false` | 是 | 按卡名 | 是 |
| 卫星闪灵·蓝色喷流灵 | Spright Blue | 2 | 1100 / 1000 | 特殊召唤成功时 | `.search { series := some "Spright", except := ["卫星闪灵·蓝色喷流灵"] } false` | 是 | 按卡名 |  |
| 卫星闪灵·喷流灵 | Spright Jet | 2 | 1300 / 700 | 特殊召唤成功时 | `.search { series := some "Spright", sort := .spellTrap } false` | 是 | 按卡名 |  |
| 圣夜骑士团·瑞尔 | Starry Knight Rayel | 4 | 1800 / 700 | 通常召唤成功时 | `.search { series := some "Starry Knight", sort := .spellTrap } false` | 是 | 按卡名 | 是 |
| 超重武者 磁石-Q | Superheavy Samurai Magnet | 4 | 900 / 1900 | 通常召唤成功时 | `.summonCard .hand { series := some "Superheavy Samurai", maxLevel := 4 } none`，接着处理 `{ did := .landed, wait := true, next := .fx (.selfPos { atk := true }) .me }` | 是 |  | 是 |
| 超重武者 天秤B-N | Superheavy Samurai Scales | 4 | 800 / 1800 | 通常召唤、特殊召唤成功时 | `.reborn { series := some "Superheavy Samurai", maxLevel := 4, except := ["超重武者 天秤B-N"] } true` | 是 | 按卡名 |  |
| 剑式阴极雷火沸动机 | Sword Ryzeal | 4 | 1500 / 200 | 通常召唤、特殊召唤成功时 | `.search { attrs := [.light], races := [.pyro] } false` | 是 | 按卡名 |  |
| 同调克隆共鸣者 | Synkron Resonator | 1 | 100 / 100 | 从场上送去墓地时 | `.recover { series := some "Resonator", except := ["同调克隆共鸣者"] }` | 是 |  |  |
| 玩具骑士 | Toy Knight | 4 | 200 / 1200 | 通常召唤、特殊召唤成功时 | `.summonCard .hand { name := some "玩具骑士" } none` | 是 |  | 是 |
| 月读命 | Tsukuyomi | 4 | 1100 / 1400 | 召唤·反转时 | `.toFaceDown` |  |  |  |
| 夜蔷薇之骑士 | Twilight Rose Knight | 3 | 1000 / 1000 | 通常召唤成功时 | `.summonCard .hand { races := [.plant], maxLevel := 4 } none` | 是 |  | 是 |
| 暗灵神 翁布雷密拉热 | Umbramirage the Elemental Lord | 8 | 2800 / 2200 | 特殊召唤成功时 | `.search { maxAtk := some 1500 } false` |  | 按卡名 |  |
| 女武神三女 | Valkyrie Dritte | 4 | 1000 / 1600 | 通常召唤、特殊召唤成功时 | `.search { series := some "Valkyrie", sort := .any, except := ["女武神三女"] } false` | 是 | 按卡名 |  |
| 魔装战士 风龙 | Ventdra, the Empowered Warrior | 5 | 2000 / 800 | 从场上送去墓地时 | `.recover { races := [.dragon, .warrior, .spellcaster], normal := true }` | 是 |  |  |
| 电气眼镜王蛇 | Wattcobra | 4 | 1000 / 500 | 直接攻击给与对方战斗伤害时 | `.search { series := some "Watt" } false` |  |  |  |
| 电气长颈鹿 | Wattgiraffe | 4 | 1200 / 100 | 直接攻击给与对方战斗伤害时 | `.gag false true { spells := true, traps := true, quickPlays := true, counters := true, monsters := true, spellFx := true }` |  |  |  |
| 电气金毛鼹 | Wattmole | 3 | 0 / 100 | 攻击的伤害步骤开始时，攻击对象是里侧守备表示的怪兽 | `.destroyFoe [.attack, .defense, .faceDown] { faceDown := true }` | 是 |  |  |
| 辉白龙 暴源翼龙 | White Dragon Wyverburster | 4 | 1700 / 1800 | 从场上送去墓地时 | `.search { name := some "暗黑龙 坍缩星蛇" } false` | 是 |  |  |
| 风灵神 温德罗斯 | Windrose the Elemental Lord | 8 | 2800 / 2200 | 特殊召唤成功时 | `.sweep { mine := false }` |  | 按卡名 |  |
| XX-剑士 加尔塞姆 | XX-Saber Garsem | 4 | 1400 / 400 | 场上被卡的效果破坏送去墓地时 | `.search { series := some "X-Saber" } false` |  |  |  |
| 夜叉 | Yaksha | 4 | 1900 / 1500 | 召唤·反转时 | `.bounce { monsters := false, side := some .opp }` | 是 |  | 是 |
| 八俣大蛇 | Yamata Dragon | 7 | 2600 / 3100 | 给与对方战斗伤害时 | `.drawTo 5 false` |  |  |  |
| 大和神 | Yamato-no-Kami | 6 | 2200 / 1200 | 战斗破坏对方怪兽时 | `.destroyCard { monsters := false, side := some .opp }` | 是 |  |  |
| 八汰乌 | Yata-Garasu | 2 | 200 / 100 | 给与对方战斗伤害时 | `.later` |  |  |  |
| 暗黑英雄 尸魔侠 | Zombyra the Dark | 4 | 2100 / 500 | 战斗破坏对方怪兽时 | `.grow { up := false, n := 200 }` |  |  |  |
| 混沌战士 -开辟的使者- | Black Luster Soldier - Envoy of the Beginning | 8 | 3000 / 2500 | 战斗破坏对方怪兽时 | `.encore` | 是 |  | 是 |
| 破灭之女神 露茵 | Ruin, Queen of Oblivion | 8 | 2300 / 2000 | 战斗破坏对方怪兽时 | `.encore` | 是 |  | 是 |
| 光子龙之圣骑士 | Paladin of Photon Dragon | 4 | 1900 / 800 | 战斗破坏对方怪兽送去墓地时 | `.draw 1` |  |  |  |

### 起动效果怪兽

| 卡名 | 英文名 | 等级 | 攻 / 守 | 代价 | `IgnEffect` | 1 回合 1 次 | 发动的回合 |
|---|---|---|---|---|---|---|---|
| 深渊士兵 | Abyss Soldier | 4 | 1800 / 1300 | 丢弃 1 张手卡 `{ attrs := [.water] }` | `.trig (.bounce {})` | 是 |  |
| 正义盟军 无限虫 | Ally of Justice Unlimiter | 2 | 600 / 200 | 这张卡 | `.trig (.setStat { who := (.one { side := some .mine, series := some "Ally of Justice" }), val := (.orig 2) })` |  |  |
| 亚马逊射手 | Amazoness Archer | 4 | 1400 / 1000 | 解放 2 只 `{ faceDown := true }` | `.trig (.damage 1200 0)` |  |  |
| 对空放花 | Anti-Aircraft Flower | 3 | 0 / 1600 | 解放 1 只 `{ races := [.insect], faceDown := true }` | `.trig (.damage 800 0)` |  |  |
| 水伶女·龙鱼 | Aquaactress Arowana | 6 | 2000 / 2000 |  | `.trig (.search { series := some "Aquaactress" } false)` | 是 |  |
| 水伶女·孔雀鱼 | Aquaactress Guppy | 2 | 600 / 600 |  | `.trig (.summonCard .hand { series := some "Aquaactress" } none)` | 是 |  |
| 水伶女·灯鱼 | Aquaactress Tetra | 1 | 300 / 300 |  | `.trig (.search { series := some "Aquarium", sort := .any } false)` | 是 |  |
| 甲蜂 | Armored Bee | 4 | 1600 / 1200 |  | `.trig (.setStat { who := (.one { side := some .opp }), val := .half })` | 是 |  |
| 钢铁指猴 | Aye-Iron | 4 | 1600 / 1800 |  | `.trig (.grow { n := 400 })` | 是 | 这张卡不能攻击 |
| 毛兽攻击者 | Beast Striker | 4 | 1850 / 400 | 丢弃 1 张手卡 | `.trig (.summonCard .deck { name := some "毛扎" } none)` | 是 |  |
| 野兽战士 豹人 | Beast-Warrior Puma | 4 | 1600 / 1000 | 这张卡 | `.trig (.search { name := some "异次元超能人·星斗罗宾" } false true)` |  |  |
| 黑龙之雏 | Black Dragon's Chick | 1 | 800 / 500 | 把这张卡送去墓地 | `.trig (.summonCard .hand { name := some "真红眼黑龙" } none)` |  |  |
| 黑羽-龙卷之哈里肯 | Blackwing - Hurricane the Tornado | 1 | 0 / 0 |  | `.trig (.setStat { own := true, who := (.one { type := some .synchro }), val := .same, copy := true })` | 是 |  |
| 炎妖蝶 维尔普斯 | Blazewing Butterfly | 4 | 1500 / 1500 | 这张卡 | `.trig (.reborn { only := some .gemini, except := ["炎妖蝶 维尔普斯"] } false (wake := true))` |  |  |
| 加农炮兵 | Cannon Soldier | 4 | 1400 / 1300 | 解放 1 只 `{ faceDown := true }` | `.trig (.damage 500 0)` |  |  |
| 大型加农炮兵 | Cannon Soldier MK-2 | 5 | 1900 / 1200 | 解放 2 只 `{ faceDown := true }` | `.trig (.damage 1500 0)` |  |  |
| 卡片除外士 | Card Ejector | 3 | 400 / 400 |  | `.trig (.banishGrave { sort := .any })` | 是 |  |
| 弹射龟 | Catapult Turtle | 5 | 1000 / 2000 | 解放 1 只 `{ faceDown := true }` | `.halfTributeAtk` | 是 |  |
| 急匆匆弓手 | Chachaka Archer | 6 | 1200 / 1800 |  | `.trig .destroySpellTrap` | 是 |  |
| 魔导剑士 沙里奥 | Charioteer of Prophecy | 4 | 1800 / 1300 | 丢弃 1 张手卡 `{ series := some "Spellbook", sort := .spell none }` | `.trig (.recover { races := [.spellcaster] })` | 是 |  |
| 化合兽 氢素鹰 | Chemicritter Hydron Hawk | 2 | 1400 / 700 | 丢弃 1 张手卡 | `.trig (.reborn { only := some .gemini } true)` | 按卡名 |  |
| 贤者 喀戎 | Chiron the Mage | 4 | 1800 / 1000 | 丢弃 1 张手卡 `{ sort := .spell none }` | `.trig (.destroyCard { monsters := false, side := some .opp })` | 是 |  |
| 先史遗产 卡布雷拉投石机 | Chronomaly Cabrera Trebuchet | 4 | 0 / 1800 | 解放 1 只 `{ series := some "Chronomaly", faceDown := true, others := true }` | `.trig (.setStat { who := (.one { side := some .opp }), val := (.const 0) })` | 是 |  |
| 先史遗产 黄金航天飞机 | Chronomaly Golden Jet | 4 | 1300 / 1400 |  | `.trig (.setStat { who := (.all true false { minLevel := 1, series := some "Chronomaly" } true), val := .same, atk := false, lv := some (.op (.up 1)) })` | 是 |  |
| 先史遗产 太阳独石碑 | Chronomaly Sol Monolith | 6 | 600 / 600 |  | `.trig (.setStat { who := (.one { side := some .mine, minLevel := 1, series := some "Chronomaly" }), val := .same, atk := false, lv := some (.op (.to 6)), lvMoves := true })` | 是 | 不能特殊召唤（除了 `{ series := some "Chronomaly" }` 以外） |
| 热血兽士 狼吠 | Coach Soldier Wolfbark | 4 | 1600 / 1200 |  | `.trig (.reborn { attrs := [.fire], races := [.beastWarrior], minLevel := 4, maxLevel := 4 } true (neg := true))` | 按卡名 |  |
| 星圣·候 | Constellar Rasalhague | 2 | 900 / 100 | 这张卡 | `.trig (.summonCard .handOrGrave { series := some "Constellar", except := ["星圣·候"] } (some .defense))` |  |  |
| 复制植物 | Copy Plant | 1 | 0 / 0 |  | `.trig (.setStat { who := (.one { races := [.plant], minLevel := 1, others := true }), val := .same, atk := false, lv := some .same, own := true, copy := true })` | 是 |  |
| 电子化体操员 | Cyber Gymnast | 4 | 800 / 1800 | 丢弃 1 张手卡 | `.trig (.destroyMonster { side := some .opp, defense := some false })` | 是 |  |
| 电控魔术师 | Cybernetic Magician | 6 | 2400 / 1000 | 丢弃 1 张手卡 | `.trig (.setStat { nonzero := true, own := true, who := (.one {}), val := (.const 2000) })` |  |  |
| 异次元之主 | D.D.M. - Different Dimension Master | 5 | 1700 / 1500 | 丢弃 1 张手卡 `{ sort := .spell none }` | `.trig (.reborn {} false (pile := .banished))` | 是 |  |
| 暗黑蜘蛛 | Dark Spider | 1 | 0 / 0 |  | `.trig (.setStat { who := (.one { races := [.insect], side := some .mine, minLevel := 1 }), val := .same, atk := false, lv := some (.op (.up 2)) })` | 是 |  |
| 深海清道鲎 | Deep Sweeper | 4 | 1600 / 1300 | 这张卡 | `.trig .destroySpellTrap` |  |  |
| 三角蜻蜓龙 | Delta Flyer | 3 | 1500 / 900 |  | `.trig (.setStat { who := (.one { side := some .mine, minLevel := 1, others := true }), val := .same, atk := false, lv := some (.op (.up 1)) })` | 是 |  |
| 命运英雄 扣杀人 | Destiny HERO - Dunker | 4 | 1200 / 1700 | 丢弃 1 张手卡 `{ series := some "Destiny HERO", sort := .any }` | `.trig (.damage 500 0)` |  |  |
| 神龙 默示龙 | Divine Dragon Apocralyph | 4 | 1000 / 1500 | 丢弃 1 张手卡 | `.trig (.recover { races := [.dragon] })` | 是 |  |
| 缔结契约的龙之战士 | Dragonic Warrior | 4 | 1500 / 1000 | 丢弃 1 张手卡 | `.trig (.summonCard { fromHand := true, fromDeck := true, negate := true } { races := [.dragon], maxLevel := 4, except := ["缔结契约的龙之战士"] } none)` | 按卡名 |  |
| 龙骑兵团-黑枪龙 | Dragunity Darkspear | 3 | 1000 / 1000 | 解放 1 只 `{ races := [.dragon], series := some "Dragunity", faceDown := true }` | `.trig (.reborn { races := [.wingedBeast], maxLevel := 4 } false)` | 是 |  |
| 死镰杀手 | Dreadscythe Harvester | 8 | 2300 / 1600 | 解放 1 只 `{ races := [.insect], faceDown := true, others := true }` | `.trig (.grow { n := 500 })` |  |  |
| 入魔鲸人 | Evilswarm Ketos | 4 | 1750 / 1050 | 这张卡 | `.trig (.destroyCard { monsters := false, side := some .opp })` |  |  |
| 入魔鬼灯人 | Evilswarm O'lantern | 4 | 1650 / 1250 | 这张卡 | `.trig (.destroyMonster { side := some .opp })` |  |  |
| 流氓佣兵部队 | Exiled Force | 4 | 1000 / 1000 | 这张卡 | `.trig (.destroyMonster { faceDown := true })` |  |  |
| 魔机马达·Ω | Fiendish Engine Ω | 8 | 2800 / 2000 |  | `.trig (.grow { n := 1000 })` | 是 |  |
| 炎狱弓手 | Flamvell Archer | 3 | 1000 / 200 | 解放 1 只 `{ races := [.pyro] }` | `.trig (.raise { f := { series := some "Flamvell" }, n := 800, need := true })` | 是 |  |
| 未来侍 | Future Samurai | 4 | 1600 / 1200 | 除外自己墓地 1 只怪兽 | `.trig (.destroyCard { spellTraps := false, faceDown := false })` | 是 |  |
| 机动城的齿轮巨人 | Gear Golem the Moving Fortress | 4 | 800 / 2200 | 800 基本分 | `.trig .direct` | 是 |  |
| 齿轮齿轮人 | Geargiano | 3 | 500 / 1000 | 这张卡 | `.trig (.reborn { races := [.machine], minLevel := 4, maxLevel := 4 } false (neg := true))` |  |  |
| 宝石骑士·琥珀 | Gem-Knight Amber | 4 | 1600 / 1400 | 丢弃 1 张手卡 `{ series := some "Gem-Knight", sort := .any }` | `.trig (.recover {} .banished)` | 是 |  |
| 宝石骑士·堇青 | Gem-Knight Iolite | 4 | 1300 / 2000 | 除外自己墓地 1 只怪兽 `{ series := some "Gem-" }` | `.trig (.recover { series := some "Gem-Knight", sort := .any })` | 是 |  |
| 盟军·次世代冷冻兵 | Genex Ally Solid | 2 | 500 / 1200 | 把 1 只 `{ attrs := [.water], series := some "Genex" }` 送去墓地 | `.trig (.draw 2)` | 是 |  |
| 次世代博士 | Genex Doctor | 3 | 1500 / 1000 | 解放 1 只 `{ names := ["次世代控制员"] }` | `.trig (.destroyCard {})` |  |  |
| 巨型植物 | Gigaplant | 6 | 2400 / 1200 |  | `.trig (.summonCard .handOrGrave { races := [.insect, .plant] } none)` | 是 |  |
| 黄龙召唤士 | Golden Dragon Summoner | 4 | 1000 / 1000 | 解放 1 只 `{ faceDown := true }` | `.trig (.bounce { spellTraps := false })` | 按卡名 |  |
| 光鳞飞鱼 | Golden Flying Fish | 4 | 1700 / 1000 | 解放 1 只 `{ races := [.fish], faceDown := true, others := true }` | `.trig (.destroyCard {})` |  |  |
| 守墓的重炮手 | Gravekeeper's Cannonholder | 4 | 1400 / 1200 | 解放 1 只 `{ series := some "Gravekeeper's", faceDown := true, notNames := ["守墓的重炮手"] }` | `.trig (.damage 700 0)` |  |  |
| 守墓的末裔 | Gravekeeper's Descendant | 4 | 1500 / 1200 | 解放 1 只 `{ series := some "Gravekeeper's", others := true }` | `.trig (.destroyCard { side := some .opp })` |  |  |
| 灰翼龙 | Gray Wing | 3 | 1300 / 700 | 丢弃 1 张手卡 | `.trig .twice` |  |  |
| 创世之预言者 | Herald of Creation | 4 | 1800 / 600 | 丢弃 1 张手卡 | `.trig (.recover { minLevel := 7 })` | 是 |  |
| 龙王之圣刻印 | Hieratic Seal of the Dragon King | 6 | 0 / 0 | 这张卡 | `.trig (.summonCard { fromHand := true, fromDeck := true, fromGrave := true } { series := some "Hieratic", except := ["龙王之圣刻印"] } (some .defense))` |  |  |
| 链·射击手 | Iron Chain Blaster | 2 | 1100 / 0 | 把 1 只 `{ series := some "Iron Chain" }` 送去墓地 | `.trig (.damage 800 0)` | 是 |  |
| 朱罗纪异特龙 | Jurrac Aeolo | 1 | 200 / 200 | 这张卡 | `.trig (.reborn { series := some "Jurrac", maxLevel := 4, except := ["朱罗纪异特龙"] } false)` |  |  |
| 正义的同伴 海马侠 | Kaibaman | 3 | 200 / 700 | 这张卡 | `.trig (.summonCard .hand { name := some "青眼白龙" } none)` |  |  |
| 空手道家 | Karate Man | 3 | 1000 / 1000 |  | `.trig (.setStat { who := .me, val := (.orig 2), own := true })` | 是 |  |
| 灼热王 派隆 | King Pyron | 5 | 1500 / 500 |  | `.trig (.damage 1000 0)` | 是 |  |
| 孤火花 | Lonefire Blossom | 3 | 500 / 1400 | 解放 1 只 `{ races := [.plant] }` | `.trig (.summonCard .deck { races := [.plant] } none)` | 是 |  |
| 光道召唤师 露米娜丝 | Lumina, Lightsworn Summoner | 3 | 1000 / 1000 | 丢弃 1 张手卡 | `.trig (.reborn { series := some "Lightsworn", maxLevel := 4 } false)` | 是 |  |
| 投人的巨魔 | Man-Thro' Tro' | 4 | 1000 / 1000 | 解放 1 只 `{ type := some .normal, noToken := true, faceDown := true }` | `.trig (.damage 800 0)` |  |  |
| 石像迎击炮 | Moai Interceptor Cannons | 4 | 1100 / 2000 |  | `.trig .turnSet` | 是 |  |
| 幻奏的音姬 天才之莫扎特 | Mozarta the Melodious Maestra | 8 | 2600 / 2000 |  | `.trig (.summonCard .hand { attrs := [.light], races := [.fairy] } none)` | 是 | 不能特殊召唤（除了 `{ attrs := [.light] }` 以外） |
| 幻木龙 | Mythic Tree Dragon | 4 | 100 / 1400 |  | `.trig (.setStat { who := (.one { attrs := [.water], races := [.dragon], side := some .mine, minLevel := 1 }), val := .same, atk := false, lv := some .same, own := true, copy := true, lvMoves := true })` | 是 |  |
| 新空间侠·天空蜂鸟 | Neo-Spacian Air Hummingbird | 3 | 800 / 600 |  | `.trig (.tally 500 { oppHand := true } true)` | 是 |  |
| 凤凰花种 | Phoenixian Seed | 2 | 800 / 0 | 把这张卡送去墓地 | `.trig (.summonCard .hand { name := some "凤凰石蒜花" } none)` |  |  |
| 光子充能人 | Photon Chargeman | 4 | 1000 / 1000 |  | `.trig (.setStat { who := .me, val := (.orig 2), own := true })` | 是 | 这张卡不能攻击 |
| 光子蜥蜴 | Photon Lizard | 3 | 900 / 1200 | 这张卡 | `.trig (.search { series := some "Photon", maxLevel := 4 } false)` | 按卡名 |  |
| 光子卫星 | Photon Satellite | 1 | 0 / 0 |  | `.trig (.setStat { who := (.one { side := some .mine, minLevel := 1, others := true, series := some "Photon" }), val := .same, atk := false, lv := some .sum })` | 是 |  |
| 疫病狼 | Plague Wolf | 3 | 1000 / 1000 |  | `.trig (.setStat { who := .me, val := (.orig 2), own := true })` | 是 |  |
| 惑星探查车 | Planet Pathfinder | 4 | 1000 / 1000 | 这张卡 | `.trig (.search { sort := .spell (some .field) } false)` |  |  |
| 凭依的血魂 | Possessed Dark Soul | 3 | 1200 / 800 | 这张卡 | `.trig (.controlAll { maxLevel := 3, minLevel := 1 })` |  |  |
| 力量注射师 | Power Injector | 4 | 1300 / 1400 | 600 基本分 | `.trig (.raise { opp := true, f := { races := [.psychic] }, n := 500, need := true })` | 是 |  |
| 念力跳跃者 | Psychic Jumper | 2 | 100 / 1500 | 1000 基本分 | `.trig (.swap { races := [.psychic], notNames := ["念力跳跃者"] } {} true true)` | 是 |  |
| RAM云雄羊 | RAM Clouder | 4 | 1800 / 1000 | 解放 1 只 `{ faceDown := true }` | `.trig (.reborn { races := [.cyberse] } false)` | 按卡名 |  |
| 薰风的疾风 莉兹 | Reeze, Whirlwind of Gusto | 5 | 1900 / 1400 | 1 张手卡放回卡组最下面 | `.trig (.swap { series := some "Gusto" } { faceDown := true })` | 是 |  |
| 爬虫妖女·美杜莎 | Reptilianne Medusa | 6 | 2200 / 800 | 丢弃 1 张手卡 | `.trig (.setStat { who := (.one { side := some .opp }), val := (.const 0), noTurn := true })` |  |  |
| 无赖特急 蝙蝠列车 | Ruffian Railcar | 4 | 1800 / 1000 |  | `.trig (.damage 500 0)` | 是 | 不能进行战斗阶段 |
| 侍刀男爵 | Samurai Sword Baron | 4 | 1600 / 1200 |  | `.trig (.repos false true { dfn := true, down := some true })` | 是 |  |
| 电力军曹 | Sergeant Electro | 4 | 1600 / 1300 |  | `.trig (.jam [{ monsters := false, side := some .opp, faceUp := false, noField := true }] true)` | 是 |  |
| 圣音女祭司 | Shadowpriestess of Ohm | 4 | 1700 / 1600 | 解放 1 只 `{ attrs := [.dark] }` | `.trig (.damage 800 0)` |  |  |
| 行列怪兽 枪之香车 | Shogi Lance | 3 | 500 / 500 |  | `.trig (.setStat { who := (.one { races := [.beastWarrior], side := some .mine, minLevel := 3, maxLevel := 3, others := true }), val := .same, atk := false, lv := some .sum })` | 是 |  |
| 木天蓼仙狸 | Silvervine Senri | 2 | 0 / 0 | 这张卡 | `.trig (.reborn { minLevel := 2, maxLevel := 2, except := ["木天蓼仙狸"] } false)`，接着处理 `{ did := .landed, wait := true, next := .pick (.summonCard .hand { minLevel := 2, maxLevel := 2 } none) true .otherAttr }` | 按卡名 |  |
| 疾行机人 弹珠机卡丁车 | Speedroid Pachingo-Kart | 4 | 1800 / 1000 | 丢弃 1 张手卡 `{ races := [.machine] }` | `.trig (.destroyMonster { faceDown := true })` | 是 |  |
| 海星 | Starfish | 3 | 300 / 300 |  | `.trig (.setStat { who := (.all true false { names := ["海星"], minLevel := 1 } true), val := .same, atk := false, lv := some (.op (.up 1)) })` | 是 |  |
| 冰结界的军师 | Strategist of the Ice Barrier | 4 | 1600 / 1600 | 丢弃 1 张手卡 `{ series := some "Ice Barrier" }` | `.trig (.draw 1)` | 是 |  |
| 超传导恐兽 | Super Conductor Tyranno | 8 | 3300 / 1400 | 解放 1 只 `{ faceDown := true }` | `.trig (.damage 1000 0)` | 是 | 这张卡不能攻击 |
| 创造之代行者 维纳斯 | The Agent of Creation - Venus | 3 | 1600 / 0 | 500 基本分 | `.trig (.summonCard .handOrDeck { name := some "神圣球体" } none)` |  |  |
| 创世者的化身 | The Creator Incarnate | 4 | 1600 / 1500 | 这张卡 | `.trig (.summonCard .hand { name := some "创世神" } none)` |  |  |
| 三眼死灵 | Three-Eyed Ghost | 3 | 900 / 800 | 把这张卡送去墓地 | `.trig (.search { attrs := [.dark], minLevel := 10, maxLevel := 10 } false)` | 按卡名 |  |
| 发条犬 | Wind-Up Dog | 3 | 1200 / 900 |  | `.trig (.setStat { who := .me, val := .same, atk := false, lv := some (.op (.up 2)), plus := 600, own := true })` | 是 |  |
| 发条猫咪 | Wind-Up Kitten | 2 | 800 / 500 |  | `.trig (.bounce { spellTraps := false, side := some .opp })` | 是 |  |
| 发条士兵 | Wind-Up Soldier | 4 | 1800 / 1200 |  | `.trig (.setStat { who := .me, val := .same, atk := false, lv := some (.op (.up 1)), plus := 400, own := true })` | 是 |  |
| 发条战士 | Wind-Up Warrior | 4 | 1200 / 1800 |  | `.trig (.setStat { who := (.one { side := some .mine, minLevel := 1, series := some "Wind-Up" }), val := .same, atk := false, lv := some (.op (.up 1)), plus := 600 })` | 是 |  |
| 哈·迪斯的使魔 | Winged Minion | 2 | 700 / 700 | 这张卡 | `.trig (.pump { f := { races := [.fiend] }, n := 700, dfn := true })` |  |  |
| 死亡骆驼 | Des Lacooda | 3 | 500 / 600 |  | `.trig .turnSet` | 是 |  |
| 我我我妹妹 | Gagaga Sister | 2 | 200 / 800 |  | `.trig (.setStat { who := (.one { side := some .mine, minLevel := 1, others := true, series := some "Gagaga" }), val := .same, atk := false, lv := some .sum })` | 按卡名 |  |
| 银河召唤师 | Galaxy Summoner | 4 | 1600 / 1400 |  | `.trig (.setStat { who := (.one { attrs := [.light], side := some .mine, minLevel := 1, others := true }), val := .same, atk := false, lv := some (.op (.to 4)), lvMoves := true })` | 按卡名 |  |
| 番兵石人 | Golem Sentry | 4 | 800 / 1800 |  | `.trig .turnSet` | 是 |  |
| 花花矮蛋 | Humpty Grumpty | 3 | 1400 / 0 |  | `.trig .turnSet` | 是 |  |
| 朱罗纪暴龙 | Jurrac Tyrannus | 7 | 2500 / 1400 | 解放 1 只 `{ races := [.dinosaur], faceDown := true, others := true }` | `.trig (.grow { n := 500 })` |  |  |
| 美杜莎蠕虫 | Medusa Worm | 2 | 500 / 600 |  | `.trig .turnSet` | 是 |  |
| 闪闪妖@火灵天星 | Pikari @Ignister | 4 | 1200 / 600 |  | `.trig (.setStat { who := (.one { side := some .mine, minLevel := 1, series := some "@Ignister" }), val := .same, atk := false, lv := some (.op (.to 4)), lvMoves := true })` | 按卡名 |  |
| 隐形鸟 | Stealth Bird | 3 | 700 / 1700 |  | `.trig .turnSet` | 是 |  |
| 蝗虫的军势 | Swarm of Locusts | 3 | 1000 / 500 |  | `.trig .turnSet` | 是 |  |
| 圣甲虫群 | Swarm of Scarabs | 3 | 500 / 1000 |  | `.trig .turnSet` | 是 |  |
| 深绿之魔弓使 | Arcane Archer of the Forest | 3 | 900 / 1400 | 解放 1 只 `{ races := [.plant], faceDown := true }` | `.trig .destroySpellTrap` |  |  |
| 武装龙 LV10 | Armed Dragon LV10 | 10 | 3000 / 2000 | 丢弃 1 张手卡 | `.trig (.destroyMonsters false true {})` |  |  |
| 空牙团的剑士 比特 | Beat, Bladesman Fur Hire | 3 | 1200 / 500 |  | `.trig (.summonCard .hand { series := some "Fur Hire", except := ["空牙团的剑士 比特"] } none)` | 按卡名 |  |
| 狱落鸟 | Bird of Paradise Lost | 8 | 2700 / 1500 | 丢弃 1 张手卡 `{ only := some .tuner }` | `.trig (.control { faceDown := true } { loose := true })` | 是 |  |
| 黑羽-疾风之盖尔 | Blackwing - Gale the Whirlwind | 3 | 1300 / 400 |  | `.trig (.setStat { who := (.one { side := some .opp }), val := .half, dfn := true })` | 是 |  |
| 黑羽-热风之基布利 | Blackwing - Ghibli the Searing Wind | 3 | 0 / 1600 |  | `.trig (.setStat { who := .me, val := .swapOrig, dfn := true, own := true })` | 是 |  |
| 混沌巫师 | Chaos Sorcerer | 6 | 2300 / 2000 |  | `.trig (.destroyCard { spellTraps := false, faceDown := false } true)` | 是 | 这张卡不能攻击 |
| 巧克力魔术少女 | Chocolate Magician Girl | 4 | 1600 / 1000 | 丢弃 1 张手卡 `{ races := [.spellcaster] }` | `.trig (.draw 1)` | 是 |  |
| 光波翼机 | Cipher Wing | 4 | 1400 / 1200 | 这张卡 | `.trig (.setStat { who := (.all true false { minLevel := 1, series := some "Cipher" } true), val := .same, atk := false, lv := some (.op (.up 4)) })` |  |  |
| 母脑鱼 | Cranium Fish | 6 | 2400 / 1000 | 丢弃 1 张手卡 `{ attrs := [.water] }` | `.trig (.destroyCard { faceUp := false })` |  |  |
| 暗黑武装龙 | Dark Armed Dragon | 7 | 2800 / 1000 | 除外自己墓地 1 只怪兽 `{ attrs := [.dark] }` | `.trig (.destroyCard {})` |  |  |
| 堕天使 迪赛尔 | Darklord Desire | 10 | 3000 / 2800 |  | `.trig (.sendMonster { f := { side := some .opp, faceDown := true }, toll := some { up := false, n := 1000 } })` | 是 |  |
| 堕天使 杰拉特 | Darklord Zerato | 8 | 2800 / 2300 | 丢弃 1 张手卡 `{ attrs := [.dark] }` | `.trig (.destroyMonsters false true { faceDown := true })` |  |  |
| 荒漠龙卷怪 | Desert Twister | 6 | 2300 / 2000 | 丢弃 1 张手卡 | `.trig (.destroySpellTrap)` | 是 |  |
| 空牙团的击手 砰帕 | Donpa, Marksman Fur Hire | 2 | 500 / 1000 |  | `.trig (.summonCard .hand { series := some "Fur Hire", except := ["空牙团的击手 砰帕"] } none)` | 按卡名 |  |
| 紫炎的老中 缘 | Enishi, Shien's Chancellor | 6 | 2200 / 1200 |  | `.trig (.destroyCard { spellTraps := false, faceDown := false })` | 是 | 这张卡不能攻击 |
| 冰炎之双龙 | Frost and Flame Dragon | 6 | 2300 / 2000 | 丢弃 1 张手卡 | `.trig (.destroyMonster { faceDown := true })` | 是 |  |
| 上弦式神 | Gearspring Spirit | 8 | 100 / 100 |  | `.trig (.setStat { nonzero := true, who := (.one { side := some .opp }), val := (.const 0) })` | 是 |  |
| 机关傀儡-齿轮变速者 | Gimmick Puppet Gear Changer | 1 | 100 / 100 |  | `.trig (.setStat { who := (.one { side := some .mine, minLevel := 1, others := true, series := some "Gimmick Puppet" }), val := .same, atk := false, lv := some .same, own := true, copy := true, lvMoves := true })` | 是 |  |
| 阳炎兽 骏鹰 | Hazy Flame Hyppogrif | 6 | 2100 / 200 | 解放 1 只 `{ attrs := [.fire], faceDown := true, others := true }` | `.trig (.grow { n := 300 })` | 是 |  |
| 裁决之龙 | Judgment Dragon | 8 | 3000 / 2600 | 1000 基本分 | `.trig (.sweep { monsters := true, others := true })` |  |  |
| 红莲魔斗士 | Knight of the Red Lotus | 6 | 2100 / 1800 |  | `.trig (.reborn { maxLevel := 4, normal := true } false)` | 是 |  |
| 启动炮司令官 | Launcher Commander | 4 | 1700 / 1200 | 解放 1 只 `{ races := [.cyberse], faceDown := true }` | `.trig (.destroyCard { spellTraps := false, side := some .opp, faceDown := false })` | 是 |  |
| 柠檬魔术少女 | Lemon Magician Girl | 2 | 800 / 600 | 解放 1 只 `{ series := some "Magician Girl", faceDown := true, notNames := ["柠檬魔术少女"] }` | `.trig (.search { races := [.spellcaster] } false)` | 是 |  |
| 机海龙 蛇颈龙 | Mecha Sea Dragon Plesion | 5 | 2300 / 1800 | 解放 1 只 `{ attrs := [.water], faceDown := true }` | `.trig (.destroyCard { side := some .opp, faceDown := false })` | 是 |  |
| 自然飞蝇 | Naturia Fruitfly | 3 | 800 / 1500 |  | `.trig (.control {} { only := .noDfn })` | 是 |  |
| 贯通海鳝 | Piercing Moray | 4 | 1500 / 500 | 解放 1 只 `{ races := [.fish, .seaSerpent, .aqua], faceDown := true, others := true }` | `.trig (.grow { n := 600 })` | 是 |  |
| 原生蝴蝶 | Primitive Butterfly | 5 | 1200 / 900 |  | `.trig (.setStat { who := (.all true false { races := [.insect], minLevel := 1 } true), val := .same, atk := false, lv := some (.op (.up 1)) })` | 是 |  |
| 空牙团的飞哨 锐康 | Recon, Scout Fur Hire | 2 | 1000 / 500 |  | `.trig (.summonCard .hand { series := some "Fur Hire", except := ["空牙团的飞哨 锐康"] } none)` | 按卡名 |  |
| 抢救代理驱动员 | Salvagent Driver | 6 | 2200 / 2100 | 丢弃 1 张手卡 `{ sort := .spell none }` | `.trig (.reborn { races := [.cyberse] } false (lim := .noDirect))` | 按卡名 |  |
| 空牙团的参谋 西尔 | Seal, Strategist Fur Hire | 4 | 1600 / 1000 |  | `.trig (.summonCard .hand { series := some "Fur Hire", except := ["空牙团的参谋 西尔"] } none)` | 按卡名 |  |
| 除草兽 | Snyffus | 1 | 100 / 100 | 解放 1 只 `{ races := [.plant], faceDown := true }` | `.trig (.destroyCard { side := some .opp, faceDown := false })` | 是 |  |
| 交换蛙 | Substitoad | 1 | 100 / 2000 | 解放 1 只 `{ faceDown := true }` | `.trig (.summonCard .deck { series := some "Frog" } none)` |  |  |
| 暗黑创世神 | The Dark Creator | 8 | 2300 / 3000 | 除外自己墓地 1 只怪兽 `{ attrs := [.dark] }` | `.trig (.reborn { attrs := [.dark] } false)` | 是 |  |
| 超热血球儿 | Ultimate Baseball Kid | 3 | 500 / 1000 | 把 1 只 `{ attrs := [.fire], others := true }` 送去墓地 | `.trig (.damage 500 0)` |  |  |
| 树海的射手 | Woodland Archer | 3 | 1400 / 1300 | 这张卡 | `.trig (.search { only := some .gemini } false)` |  |  |
| 异虫王 | Worm King | 8 | 2700 / 1100 | 解放 1 只 `{ races := [.reptile], series := some "Worm", faceDown := true }` | `.trig (.destroyCard { side := some .opp })` |  |  |
| 混沌战士 -开辟的使者- | Black Luster Soldier - Envoy of the Beginning | 8 | 3000 / 2500 |  | `.trig (.destroyMonster { faceDown := true } true)` | 是 | 这张卡不能攻击 |
| 终焉之王 迪米斯 | Demise, King of Armageddon | 8 | 2400 / 2000 | 2000 基本分 | `.trig (.sweep { monsters := true, others := true })` |  |  |
| 光子龙之圣骑士 | Paladin of Photon Dragon | 4 | 1900 / 800 | 这张卡 | `.trig (.summonCard .handOrDeck { name := some "银河眼光子龙" } none)` |  |  |
| 元素英雄 电离钳侠 | Elemental HERO Plasma Vice | 8 | 2600 / 2300 | 丢弃 1 张手卡 | `.trig (.destroyMonster { side := some .opp, defense := some false })` |  |  |
| 元素英雄 荒野翼侠 | Elemental HERO Wild Wingman | 8 | 1900 / 2300 | 丢弃 1 张手卡 | `.trig (.destroySpellTrap)` |  |  |
| 宝石骑士·光棱晶 | Gem-Knight Prismaura | 7 | 2450 / 1400 | 丢弃 1 张手卡 `{ series := some "Gem-Knight", sort := .any }` | `.trig (.destroyCard { faceDown := false })` | 是 |  |
| 龙魔人 龙骑士之王 | King Dragun | 7 | 2400 / 1100 |  | `.trig (.summonCard .hand { races := [.dragon] } none)` | 是 |  |
| 树熊海獭树熊 | Koalo-Koala | 6 | 2800 / 200 | 丢弃 1 张手卡 `{ races := [.beast] }` | `.trig (.destroyMonster { side := some .opp, faceDown := true })` |  |  |
| 黑兽龙 | Black Brutdrago | 8 | 3000 / 2600 | 丢弃 1 张手卡 `{ only := some .gemini }` | `.trig (.destroyCard { monsters := false, side := some .opp })` | 是 |  |
| 暗黑终结龙 | Dark End Dragon | 8 | 2600 / 2100 |  | `.trig (.sendMonster { f := { side := some .opp, faceDown := true }, still := true, toll := some { up := false, n := 500, dfn := true } })` | 是 |  |
| 魔轰神 瓦尔基鲁斯 | Fabled Valkyrus | 8 | 2900 / 1700 | 丢弃 1 张手卡 `{ races := [.fiend] }` | `.trig (.draw 1)` | 是 |  |
| 废品弓手 | Junk Archer | 7 | 2300 / 2000 |  | `.trig (.destroyCard { spellTraps := false, side := some .opp } true)` | 是 |  |
| 机巧将军 无零 | Karakuri Shogun mdl 00 "Burei" | 7 | 2600 / 1900 |  | `.trig (.repos true true { atk := true, dfn := true, down := some true })` | 是 |  |
| 熔岩谷龙骑士 | Lavalval Dragun | 6 | 2500 / 1200 |  | `.trig (.search { series := some "Laval" } false)`，接着处理 `{ did := .drew, wait := true, next := .pick (.more (.toss { series := some "Laval" } .send)) }` | 是 |  |
| 霞鸟 辉剑鸟 | Mist Bird Clausolas | 3 | 0 / 2300 |  | `.trig (.setStat { nonzero := true, again := true, who := (.one { side := some .opp }), val := (.const 0), negate := true })` | 是 |  |
| 极神圣帝 奥丁 | Odin, Father of the Aesir | 10 | 4000 / 3500 |  | `.trig (.grow { immune := some { kinds := [.spell, .trap] } })` | 是 |  |
| 终焉守护者 阿德琉斯 | Adreus, Keeper of Armageddon | 5 阶 | 2600 / 1700 | 取除 1 个超量素材 | `.trig (.destroyCard { side := some .opp, faceDown := false })` | 是 |  |
| 机甲忍者 刃心 | Blade Armor Ninja | 4 阶 | 2200 / 1000 | 取除 1 个超量素材 | `.trig (.pump { f := { series := some "Ninja", side := some .mine }, n := 0, twice := true })` | 是 |  |
| 星圣·毕星团 | Constellar Hyades | 3 阶 | 1900 / 1100 | 取除 1 个超量素材 | `.trig (.positions false true { atk := true, down := some false })` | 是 |  |
| 大薰风凤凰 | Daigusto Phoenix | 2 阶 | 1500 / 1100 | 取除 1 个超量素材 | `.trig (.pump { f := { attrs := [.wind], side := some .mine }, n := 0, twice := true })` | 是 |  |
| 暗叛逆超量龙 | Dark Rebellion Xyz Dragon | 4 阶 | 2500 / 2000 | 取除 2 个超量素材 | `.trig (.setStat { nonzero := true, who := (.one { side := some .opp }), val := .half, gain := true })` |  |  |
| 妖精啦啦队少女 | Fairy Cheer Girl | 4 阶 | 1900 / 1500 | 取除 1 个超量素材 | `.trig (.draw 1)` | 按卡名 |  |
| 妖精王 阿尔维德 | Fairy King Albverdich | 4 阶 | 2300 / 1400 | 取除 1 个超量素材 | `.trig (.raise { mine := true, opp := true, f := { notAttrs := [.earth] }, up := false, n := 500, dfn := true, need := true })` | 是 |  |
| 手甲射手 | Gauntlet Launcher | 6 阶 | 2400 / 2800 | 取除 1 个超量素材 | `.trig (.destroyMonster { side := some .opp, faceDown := true })` |  |  |
| 英豪冠军 断钢剑王 | Heroic Champion - Excalibur | 4 阶 | 2000 / 2000 | 取除 2 个超量素材 | `.trig (.setStat { who := .me, val := (.orig 2), own := true })` | 是 |  |
| 零鸟姬 冰鸟女妖 | Ice Princess Zereort | 5 阶 | 2500 / 2100 | 取除 1 个超量素材 | `.trig (.setStat { nonzero := true, again := true, who := (.one { side := some .opp }), val := (.const 0) })` |  |  |
| 精怪王 | King of the Feral Imps | 4 阶 | 2300 / 2000 | 取除 1 个超量素材 | `.trig (.search { races := [.reptile] } false)` | 是 |  |
| 虚空海龙 利维艾尔 | Leviair the Sea Dragon | 3 阶 | 1800 / 1600 | 取除 1 个超量素材 | `.trig (.reborn { maxLevel := 4 } false (own := false) (pile := .banished))` | 是 |  |
| 失X-剑士 招来者 | M-X-Saber Invoker | 3 阶 | 1600 / 500 | 取除 1 个超量素材 | `.trig (.summonCard .deck { attrs := [.earth], races := [.warrior, .beastWarrior], minLevel := 4, maxLevel := 4 } (some .defense))` | 是 |  |
| 管魔人 迷迷旋律 | Melomelody the Brass Djinn | 3 阶 | 1400 / 1600 | 取除 1 个超量素材 | `.trig (.pump { f := { series := some "Djinn", side := some .mine, type := some .xyz }, n := 0, twice := true })` | 是 |  |
| No.11 巨眼 | Number 11: Big Eye | 7 阶 | 2600 / 2000 | 取除 1 个超量素材 | `.trig (.control { faceDown := true } { loose := true })` | 是 | 这张卡不能攻击 |
| No.17 海恶龙 | Number 17: Leviathan Dragon | 3 阶 | 2000 / 0 | 取除 1 个超量素材 | `.trig (.grow { n := 500 })` | 是 |  |
| No.20 蚁岩土 辉蚁 | Number 20: Giga-Brilliant | 3 阶 | 1800 / 1800 | 取除 1 个超量素材 | `.trig (.raise { n := 300, need := true })` | 是 |  |
| No.34 电算机兽 太字节 | Number 34: Terror-Byte | 3 阶 | 0 / 2900 | 取除 1 个超量素材 | `.trig (.control { maxLevel := 4, minLevel := 1, defense := some false } { loose := true })` | 是 |  |
| No.50 黑玉米号 | Number 50: Blackship of Corn | 4 阶 | 2100 / 1500 | 取除 1 个超量素材 | `.sendBelow 1000` | 是 | 这张卡不能攻击 |
| No.55 隆隆隆巨无霸 | Number 55: Gogogo Goliath | 4 阶 | 2400 / 1200 | 取除 1 个超量素材 | `.trig (.recover { attrs := [.earth], races := [.rock], minLevel := 4, maxLevel := 4 })` | 按卡名 |  |
| 混沌No.15 机关傀儡-连环杀手 | Number C15: Gimmick Puppet Giant Hunter | 9 阶 | 2500 / 1500 | 取除 1 个超量素材 | `.trig (.destroyCard { side := some .opp })`，接着处理 `{ did := .gone, wait := true, next := .burnAtk }` | 是 |  |
| 巡死神 收割者 | Pilgrim Reaper | 6 阶 | ? / ? | 取除 1 个超量素材 | `.trig (.mill 5 5 true)` | 按卡名 |  |
| 鲨鱼要塞 | Shark Fortress | 5 阶 | 2400 / 1800 | 取除 1 个超量素材 | `.trig (.pump { f := { side := some .mine }, n := 0, twice := true })` | 是 |  |
| 超次元机器人 银河破坏王 | Superdimensional Robot Galaxy Destroyer | 10 阶 | 5000 / 2000 | 取除 1 个超量素材 | `.trig (.sweep { mine := false })` | 是 | 对方不能对应发动魔法·陷阱卡 |
| 超重型炮塔列车 古斯塔夫最大炮 | Superdreadnought Rail Cannon Gustav Max | 10 阶 | 3000 / 3000 | 取除 1 个超量素材 | `.trig (.damage 2000 0)` | 是 |  |
| 雷霆终结龙 | Thunder End Dragon | 8 阶 | 3000 / 2000 | 取除 1 个超量素材 | `.trig (.destroyMonsters true true { faceDown := true, others := true })` | 是 |  |
| 飞溅闪屏法师 | Splash Mage | LINK-2（↗↘） | 1100 |  | `.trig (.reborn { races := [.cyberse] } true (neg := true))`，接着处理 `{ next := .fx (.swear { noSpecial := true, spExcept := some { races := [.cyberse] } }) }` | 按卡名 |  |

### 诱发即时效果怪兽

| 卡名 | 英文名 | 等级 | 攻 / 守 | 时点 | `Effect` | 代价 | 1 回合 1 次 | 条件 |
|---|---|---|---|---|---|---|---|---|
| 陷阱处理班 A组 | A-Team: Trap Disposal Unit | 2 | 300 / 400 | 对方发动陷阱卡时 | `.negateActivation false` | 解放这张卡 |  |  |
| 亚马逊童军 | Amazoness Scouts | 2 | 500 / 1100 | 没有条件 | `.ward (.now { series := some "Amazoness" }) [{ target := true, kinds := [.monster] }, { destroy := true }]` | 解放这张卡 |  |  |
| 死灵骑士 | Doomcaliber Knight | 4 | 1900 / 1800 | 怪兽的效果发动时 | `.negateActivation false` | 解放这张卡 |  | 必发 |
| 风魔神-修迦 | Kazejin | 7 | 2400 / 2200 | 伤害计算时 | `.zeroAttacker` |  | 是 | 对方回合、这张卡被攻击时 |
| 核成守护者 | Koa'ki Meiru Guardian | 4 | 1900 / 1200 | 怪兽的效果发动时 | `.negateActivation false` | 解放这张卡 |  |  |
| 魔力吸收球体 | Maryokutai | 3 | 900 / 900 | 对方发动魔法卡时 | `.negateActivation false` | 解放这张卡 |  | 对方回合 |
| 娱乐伙伴 鞭子蛇 | Performapal Whip Snake | 4 | 1700 / 900 | 没有条件 | `.setStat { who := (.one {}), val := .swap, dfn := true }` |  | 是 |  |
| 觉星师 莱斯贝尔特 | Risebell the Star Psycher | 4 | 1500 / 1500 | 没有条件 | `.setStat { who := (.one { minLevel := 1 }), val := .same, atk := false, lv := some (.op (.up 1)) }` |  | 是 |  |
| 雷魔神-桑迦 | Sanga of the Thunder | 7 | 2600 / 2200 | 伤害计算时 | `.zeroAttacker` |  | 是 | 对方回合、这张卡被攻击时 |
| 水魔神-斯迦 | Suijin | 7 | 2500 / 2400 | 伤害计算时 | `.zeroAttacker` |  | 是 | 对方回合、这张卡被攻击时 |
| 零点守卫士 | Zero Gardna | 4 | 0 / 0 | 没有条件 | `.waboku` | 解放这张卡 |  |  |
| 废品防御者 | Junk Defender | 3 | 500 / 1800 | 没有条件 | `.relief { dfn := 300 }` |  | 是 |  |
| 召唤兽 雷电 | Invoked Raidjin | 5 | 2200 / 2400 | 没有条件 | `.toFaceDown` |  | 是 |  |
| 猫鲨 | Cat Shark | 2 阶 | 500 / 500 | 没有条件 | `.setStat { who := (.one { side := some .mine, type := some .xyz, maxRank := some 4 }), val := (.orig 2), dfn := true }` | 取除 1 个超量素材 | 是 |  |
| 星圣·欧米伽星云 | Constellar Omega | 4 阶 | 2400 / 500 | 没有条件 | `.raise { f := { series := some "Constellar" }, n := 0, immune := some { kinds := [.spell, .trap] } }` | 取除 1 个超量素材 | 是 |  |
| 星圣·昴星团 | Constellar Pleiades | 5 阶 | 2500 / 1500 | 没有条件 | `.bounce {}` | 取除 1 个超量素材 | 是 |  |
| 神龙骑士 闪耀 | Divine Dragon Knight Felgrand | 8 阶 | 2800 / 1800 | 没有条件 | `.pump { n := 0, negate := true, immune := some {} }` | 取除 1 个超量素材 | 是 |  |
| 入魔死神 塔那托斯 | Evilswarm Thanatos | 4 阶 | 2350 / 1350 | 没有条件 | `.grow { immune := some { kinds := [.monster] } }` | 取除 1 个超量素材 | 是 |  |
| 钢铁巨兵 | Giant Soldier of Steel | 3 阶 | 1300 / 2000 | 没有条件 | `.relief { hurt := some { battle := false, foe := true }, dfn := 1000 }` | 取除 1 个超量素材 | 是 |  |
| 耳边风风鸟 | Kikinagashi Fucho | 1 阶 | 0 / 0 | 没有条件 | `.relief { me := some { battle := true, calm := true } }` | 取除 2 个超量素材 | 是 |  |
| 机装天使 引擎天兵 | Mechquipped Angineer | 3 阶 | 1800 / 1000 | 没有条件 | `.ward (.one { side := some .mine } true) [{ battle := true, destroy := true }]` | 取除 1 个超量素材 | 是 |  |
| 风纪宫司 祝词 | Norito the Moral Leader | 6 阶 | 2700 / 2000 | 对方发动魔法、陷阱卡时 | `.negateActivation false` | 取除 1 个超量素材 | 是 |  |
| No.12 机甲忍者 红影 | Number 12: Crimson Shadow Armor Ninja | 5 阶 | 2400 / 1700 | 没有条件 | `.ward (.field { series := some "Ninja" }) [{ battle := true, destroy := true }]` | 取除 1 个超量素材 | 是 |  |
| No.81 超重型炮塔列车 优越多拉炮 | Number 81: Superdreadnought Rail Cannon Super Dora | 10 阶 | 3200 / 4000 | 没有条件 | `.pump { n := 0, immune := some {} }` | 取除 1 个超量素材 | 是 |  |
| No.94 极冰姬 晶零 | Number 94: Crystalzero | 5 阶 | 2200 / 1600 | 没有条件 | `.setStat { own := true, who := (.one {}), val := .half }` | 取除 1 个超量素材 |  |  |
| 六武众之影-紫炎 | Shadow of the Six Samurai - Shien | 4 阶 | 2500 / 400 | 没有条件 | `.setStat { who := (.one { series := some "Six Samurai", side := some .mine }), val := (.origTo 2000), below := some 2000 }` | 取除 1 个超量素材 | 是 |  |
| 龙卷龙 | Tornado Dragon | 4 阶 | 2100 / 2000 | 没有条件 | `.removeSpellTrap false` | 取除 1 个超量素材 | 是 |  |

### 额外卡组的怪兽

| 卡名 | 英文名 | 种类 | 等级 / 阶级 / 连接 | 攻 / 守 | 素材（`ExtraKind`） | 效果 |
|---|---|---|---|---|---|---|
| 无之毕竟 | Allvain the Essence of Vanity | 融合怪兽 | 2 星 | 0 / 2100 | `.fusion [{ normal := true }, { normal := true }]` |  |
| 水精龙 | Aqua Dragon | 融合怪兽 | 6 星 | 2250 / 1900 | `.fusion [{ name := some "妖精龙" }, { name := some "海原的女战士" }, { name := some "区域吞噬者" }]` |  |
| 巴洛克斯 | Barox | 融合怪兽 | 5 星 | 1380 / 1530 | `.fusion [{ name := some "杀人熊猫" }, { name := some "石像怪" }]` |  |
| 恶魔箱 | Bickuribox | 融合怪兽 | 7 星 | 2300 / 2000 | `.fusion [{ name := some "杀人小丑" }, { name := some "梦幻小丑" }]` |  |
| 青眼究极龙 | Blue-Eyes Ultimate Dragon | 融合怪兽 | 12 星 | 4500 / 3800 | `.fusion [{ name := some "青眼白龙" }, { name := some "青眼白龙" }, { name := some "青眼白龙" }]` |  |
| 腕龙 | Bracchio-raidus | 融合怪兽 | 6 星 | 2200 / 2000 | `.fusion [{ name := some "双头恐龙王" }, { name := some "贪尸龙" }]` |  |
| 古代的机械混沌巨人 | Chaos Ancient Gear Giant | 融合怪兽 | 10 星 | 4500 / 3000 | `.fusion [{ series := some "Ancient Gear" }, { series := some "Ancient Gear" }, { series := some "Ancient Gear" }, { series := some "Ancient Gear" }]` | 只能融合召唤、这张卡不受魔法·陷阱卡的效果影响、战斗阶段中，对方不能发动怪兽的效果、可以向对方场上的全部怪兽各作 1 次攻击、贯穿 |
| 炎之骑士 基拉 | Charubin the Fire Knight | 融合怪兽 | 3 星 | 1100 / 800 | `.fusion [{ name := some "怪兽蛋" }, { name := some "史汀" }]` |  |
| 红阳鸟 | Crimson Sunbird | 融合怪兽 | 6 星 | 2300 / 1800 | `.fusion [{ name := some "圣鸟" }, { name := some "天空猎手" }]` |  |
| 电子终结龙 | Cyber End Dragon | 融合怪兽 | 10 星 | 4000 / 2800 | `.fusion [{ name := some "电子龙" }, { name := some "电子龙" }, { name := some "电子龙" }]` | 贯穿 |
| 电子双生龙 | Cyber Twin Dragon | 融合怪兽 | 8 星 | 2800 / 2100 | `.fusion [{ name := some "电子龙" }, { name := some "电子龙" }]` | 两次攻击 |
| 三死青蛙 | D.3.S. Frog | 融合怪兽 | 8 星 | 2500 / 2000 | `.fusion [{ name := some "死亡青蛙" }, { name := some "死亡青蛙" }, { name := some "死亡青蛙" }]` | 自己墓地每有 1 只 `{ name := some "黄泉青蛙" }` 怪兽攻击力上升 500 |
| 黑炎之骑士 | Dark Flare Knight | 融合怪兽 | 6 星 | 2200 / 800 | `.fusion [{ name := some "黑魔术师" }, { name := some "炎之剑士" }]` | 这张卡进行的战斗中自己不受战斗伤害 · 诱发效果（被战斗破坏送去墓地时） |
| 暗黑火炎龙 | Darkfire Dragon | 融合怪兽 | 4 星 | 1500 / 1250 | `.fusion [{ name := some "火炎草" }, { name := some "小龙" }]` |  |
| 深海的潜鲛 | Deepsea Shark | 融合怪兽 | 5 星 | 1900 / 1600 | `.fusion [{ name := some "神鱼" }, { name := some "舌鱼" }]` |  |
| 究极龙骑士 | Dragon Master Knight | 融合怪兽 | 12 星 | 5000 / 5000 | `.fusion [{ name := some "混沌战士" }, { name := some "青眼究极龙" }]` | 只能融合召唤、自己场上每有 1 只 `{ races := [.dragon] }` 怪兽（这张卡以外）攻击力上升 500 |
| 魔装骑士 德拉格尼斯 | Dragoness the Wicked Knight | 融合怪兽 | 3 星 | 1200 / 900 | `.fusion [{ name := some "铠甲剑尾战士" }, { name := some "独眼盾龙" }]` |  |
| 元素英雄 幽冥女郎 | Elemental HERO Escuridao | 融合怪兽 | 8 星 | 2500 / 2000 | `.fusion [{ series := some "Elemental HERO" }, { attrs := [.dark] }]` | 只能融合召唤、自己墓地每有 1 只 `{ series := some "Elemental HERO" }` 怪兽攻击力上升 100 |
| 元素英雄 火焰翼侠 | Elemental HERO Flame Wingman | 融合怪兽 | 6 星 | 2100 / 1200 | `.fusion [{ name := some "元素英雄 羽翼侠" }, { name := some "元素英雄 爆热女郎" }]` | 只能融合召唤 · 诱发效果（战斗破坏对方怪兽送去墓地时） |
| 元素英雄 大地侠 | Elemental HERO Gaia | 融合怪兽 | 6 星 | 2200 / 2600 | `.fusion [{ series := some "Elemental HERO" }, { attrs := [.earth] }]` | 只能融合召唤 · 诱发效果（融合召唤成功时） |
| 元素英雄 大龙卷侠 | Elemental HERO Great Tornado | 融合怪兽 | 8 星 | 2800 / 2200 | `.fusion [{ series := some "Elemental HERO" }, { attrs := [.wind] }]` | 只能融合召唤 · 诱发效果（融合召唤成功时） |
| 元素英雄 爆裂火焰侠 | Elemental HERO Inferno | 融合怪兽 | 8 星 | 2300 / 1600 | `.fusion [{ name := some "元素英雄 炽热侠" }, { name := some "元素英雄 火焰女郎" }]` | 只能融合召唤、这张卡和水属性的表侧表示怪兽战斗的场合，伤害步骤内攻击力上升 1000 |
| 元素英雄 水手侠 | Elemental HERO Mariner | 融合怪兽 | 5 星 | 1400 / 1000 | `.fusion [{ name := some "元素英雄 水泡侠" }, { name := some "元素英雄 羽翼侠" }]` | 只能融合召唤、自己的魔法与陷阱区有盖放的卡存在的场合，这张卡可以直接攻击 |
| 元素英雄 泥球侠 | Elemental HERO Mudballman | 融合怪兽 | 6 星 | 1900 / 3000 | `.fusion [{ name := some "元素英雄 水泡侠" }, { name := some "元素英雄 黏土侠" }]` | 只能融合召唤 |
| 元素英雄 新星主 | Elemental HERO Nova Master | 融合怪兽 | 8 星 | 2600 / 2100 | `.fusion [{ series := some "Elemental HERO" }, { attrs := [.fire] }]` | 只能融合召唤 · 诱发效果（战斗破坏对方怪兽时） |
| 元素英雄 凤凰人 | Elemental HERO Phoenix Enforcer | 融合怪兽 | 6 星 | 2100 / 1200 | `.fusion [{ name := some "元素英雄 羽翼侠" }, { name := some "元素英雄 爆热女郎" }]` | 只能融合召唤、不会被战斗破坏 |
| 元素英雄 电离钳侠 | Elemental HERO Plasma Vice | 融合怪兽 | 8 星 | 2600 / 2300 | `.fusion [{ name := some "元素英雄 电光侠" }, { name := some "元素英雄 金刃侠" }]` | 只能融合召唤、贯穿 · 起动效果 |
| 元素英雄 闪光火焰翼侠 | Elemental HERO Shining Flare Wingman | 融合怪兽 | 8 星 | 2500 / 2100 | `.fusion [{ name := some "元素英雄 火焰翼侠" }, { name := some "元素英雄 电光侠" }]` | 只能融合召唤、自己墓地的 `{ series := some "Elemental HERO", sort := .any }` 卡每有 1 张攻击力上升 300 · 诱发效果（战斗破坏对方怪兽送去墓地时） |
| 元素英雄 闪光凤凰人 | Elemental HERO Shining Phoenix Enforcer | 融合怪兽 | 8 星 | 2500 / 2100 | `.fusion [{ name := some "元素英雄 凤凰人" }, { name := some "元素英雄 电光侠" }]` | 只能融合召唤、自己墓地的 `{ series := some "Elemental HERO", sort := .any }` 卡每有 1 张攻击力上升 300、不会被战斗破坏 |
| 元素英雄 蒸汽医治者 | Elemental HERO Steam Healer | 融合怪兽 | 5 星 | 1800 / 1000 | `.fusion [{ name := some "元素英雄 爆热女郎" }, { name := some "元素英雄 水泡侠" }]` | 只能融合召唤 · 诱发效果（战斗破坏对方怪兽送去墓地时） |
| 元素英雄 荒野翼侠 | Elemental HERO Wild Wingman | 融合怪兽 | 8 星 | 1900 / 2300 | `.fusion [{ name := some "元素英雄 荒野侠" }, { name := some "元素英雄 羽翼侠" }]` | 只能融合召唤 · 起动效果 |
| 元素英雄 荒野锯齿侠 | Elemental HERO Wildedge | 融合怪兽 | 8 星 | 2600 / 2300 | `.fusion [{ name := some "元素英雄 荒野侠" }, { name := some "元素英雄 金刃侠" }]` | 只能融合召唤、可以向对方场上的全部怪兽各作 1 次攻击 |
| 下达裁决的女帝 | Empress Judge | 融合怪兽 | 6 星 | 2100 / 1700 | `.fusion [{ name := some "女王的影武者" }, { name := some "响女" }]` |  |
| 火焰幽灵 | Flame Ghost | 融合怪兽 | 3 星 | 1000 / 800 | `.fusion [{ name := some "白骨" }, { name := some "岩浆人" }]` |  |
| 炎之剑士 | Flame Swordsman | 融合怪兽 | 5 星 | 1800 / 1600 | `.fusion [{ name := some "火焰操纵者" }, { name := some "传说的剑豪 正树" }]` |  |
| 花狼 | Flower Wolf | 融合怪兽 | 5 星 | 1800 / 1400 | `.fusion [{ name := some "银牙狼" }, { name := some "魔界之棘" }]` |  |
| 融合体 | Fusionist | 融合怪兽 | 3 星 | 900 / 700 | `.fusion [{ name := some "小天使" }, { name := some "催眠羊" }]` |  |
| 龙骑士 盖亚 | Gaia the Dragon Champion | 融合怪兽 | 7 星 | 2600 / 2100 | `.fusion [{ name := some "暗黑骑士 盖亚" }, { name := some "诅咒之龙" }]` |  |
| 宝石骑士·紫晶 | Gem-Knight Amethyst | 融合怪兽 | 7 星 | 1950 / 2450 | `.fusion [{ series := some "Gem-Knight" }, { races := [.aqua] }]` | 诱发效果（从场上送去墓地时） |
| 宝石骑士·蓝玉 | Gem-Knight Aquamarine | 融合怪兽 | 6 星 | 1400 / 2600 | `.fusion [{ name := some "宝石骑士·青玉" }, { series := some "Gem-Knight" }]` | 攻击的场合战斗阶段结束时变成守备表示 · 诱发效果（从场上送去墓地时） |
| 宝石骑士·橙黄晶 | Gem-Knight Citrine | 融合怪兽 | 7 星 | 2200 / 1950 | `.fusion [{ series := some "Gem-Knight" }, { races := [.pyro] }]` | 这张卡进行战斗的场合，直到伤害步骤结束时对方不能发动魔法·陷阱·怪兽的效果 |
| 宝石骑士·光棱晶 | Gem-Knight Prismaura | 融合怪兽 | 7 星 | 2450 / 1400 | `.fusion [{ series := some "Gem-Knight" }, { races := [.thunder] }]` | 起动效果 |
| 宝石骑士·黄玉 | Gem-Knight Topaz | 融合怪兽 | 6 星 | 1800 / 1800 | `.fusion [{ name := some "宝石骑士·黄碧" }, { series := some "Gem-Knight" }]` | 两次攻击 · 诱发效果（战斗破坏对方怪兽送去墓地时） |
| 宝石骑士·仿钻 | Gem-Knight Zirconia | 融合怪兽 | 8 星 | 2900 / 2500 | `.fusion [{ series := some "Gem-Knight" }, { races := [.rock] }]` |  |
| 魔导骑士 基尔提亚 | Giltia the D. Knight | 融合怪兽 | 5 星 | 1850 / 1500 | `.fusion [{ name := some "冥界的番人" }, { name := some "王座守护者" }]` |  |
| 金色的魔象 | Great Mammoth of Goldfine | 融合怪兽 | 6 星 | 2200 / 1800 | `.fusion [{ name := some "美杜莎的亡灵" }, { name := some "龙僵尸" }]` |  |
| 人形鳞虫 | Humanoid Worm Drake | 融合怪兽 | 7 星 | 2200 / 2000 | `.fusion [{ name := some "鳞虫" }, { name := some "人形史莱姆" }]` |  |
| 召唤兽 墨瓦腊泥加 | Invoked Magellanica | 融合怪兽 | 8 星 | 3000 / 3300 | `.fusion [{ name := some "召唤师 阿莱斯特" }, { attrs := [.earth] }]` |  |
| 召唤兽 普尔加托里奥 | Invoked Purgatrio | 融合怪兽 | 7 星 | 2300 / 2000 | `.fusion [{ name := some "召唤师 阿莱斯特" }, { attrs := [.fire] }]` | 对方场上的卡（里侧表示的也算）每有 1 张攻击力上升 200、可以向对方场上的全部怪兽各作 1 次攻击、贯穿 |
| 召唤兽 雷电 | Invoked Raidjin | 融合怪兽 | 5 星 | 2200 / 2400 | `.fusion [{ name := some "召唤师 阿莱斯特" }, { attrs := [.wind] }]` | 诱发即时效果 |
| 帝王龙 | Kaiser Dragon | 融合怪兽 | 7 星 | 2300 / 2000 | `.fusion [{ name := some "守城的翼龙" }, { name := some "妖精龙" }]` |  |
| 雷神之怒 | Kaminari Attack | 融合怪兽 | 5 星 | 1900 / 1400 | `.fusion [{ name := some "耳天使" }, { name := some "大雷电球" }]` |  |
| 混沌男巫 | Kamionwizard | 融合怪兽 | 4 星 | 1300 / 1100 | `.fusion [{ name := some "圣精灵" }, { name := some "黑魔族的幕帘" }]` |  |
| 炭烧战士 | Karbonala Warrior | 融合怪兽 | 4 星 | 1500 / 1200 | `.fusion [{ name := some "磁力战士1号" }, { name := some "磁力战士2号" }]` |  |
| 龙魔人 龙骑士之王 | King Dragun | 融合怪兽 | 7 星 | 2400 / 1100 | `.fusion [{ name := some "龙之支配者" }, { name := some "神龙 末日龙" }]` | 场上表侧表示的 `{ races := [.dragon] }` 怪兽不能成为对方的效果的对象 · 起动效果 |
| 树熊海獭树熊 | Koalo-Koala | 融合怪兽 | 6 星 | 2800 / 200 | `.fusion [{ name := some "树熊海獭" }, { name := some "海獭树熊" }]` | 起动效果 |
| 锹甲独角仙 | Kwagar Hercules | 融合怪兽 | 6 星 | 1900 / 1700 | `.fusion [{ name := some "锹甲阿尔法" }, { name := some "大力独角仙" }]` |  |
| 迷宫的魔战车 | Labyrinth Tank | 融合怪兽 | 7 星 | 2400 / 2400 | `.fusion [{ name := some "高科技狼" }, { name := some "加农炮兵" }]` |  |
| 黑色食人鲛 | Man-eating Black Shark | 融合怪兽 | 5 星 | 2100 / 1300 | `.fusion [{ name := some "深海切割手" }, { name := some "杀人污泥" }, { name := some "海原的女战士" }]` |  |
| 海兽鱼 | Marine Beast | 融合怪兽 | 5 星 | 1700 / 1600 | `.fusion [{ name := some "水之魔导师" }, { name := some "大肚海蛇" }]` |  |
| OZ之主 | Master of Oz | 融合怪兽 | 9 星 | 4200 / 3700 | `.fusion [{ name := some "巨大树熊" }, { name := some "死亡袋鼠" }]` |  |
| 奇迹鸟 | Mavelus | 融合怪兽 | 4 星 | 1300 / 900 | `.fusion [{ name := some "大炮鸟" }, { name := some "邪炎之翼" }]` |  |
| 金属龙 | Metal Dragon | 融合怪兽 | 6 星 | 1850 / 1700 | `.fusion [{ name := some "钢铁巨神像" }, { name := some "下级龙" }]` |  |
| 炼装勇士·精金超人 | Metalfoes Adamante | 融合怪兽 | 5 星 | 2500 / 2500 | `.fusion [{ series := some "Metalfoes" }, { maxAtk := some 2500 }]` |  |
| 炼装勇士·绯金红巨甲 | Metalfoes Crimsonite | 融合怪兽 | 9 星 | 3000 / 3000 | `.fusion [{ series := some "Metalfoes" }, { maxAtk := some 3000 }, { maxAtk := some 3000 }]` |  |
| 流星黑龙 | Meteor Black Dragon | 融合怪兽 | 8 星 | 3500 / 2000 | `.fusion [{ name := some "真红眼黑龙" }, { name := some "流星之龙" }]` |  |
| 音乐家帝王 | Musician King | 融合怪兽 | 5 星 | 1750 / 1500 | `.fusion [{ name := some "黑森林的魔女" }, { name := some "高等女祭司" }]` |  |
| 砂之魔女 | Mystical Sand | 融合怪兽 | 6 星 | 2100 / 1700 | `.fusion [{ name := some "岩石巨兵" }, { name := some "古代精灵" }]` |  |
| 重装机甲 装甲车龙 | Panzer Dragon | 融合怪兽 | 5 星 | 1000 / 2600 | `.fusion [{ races := [.machine] }, { races := [.dragon] }]` | 诱发效果（被破坏送去墓地时） |
| 尖刺龙 | Pragtical | 融合怪兽 | 5 星 | 1900 / 1500 | `.fusion [{ name := some "虎纹龙" }, { name := some "火焰毒蛇" }]` |  |
| 裁决之鹰 | Punished Eagle | 融合怪兽 | 6 星 | 2100 / 1800 | `.fusion [{ name := some "苍翼冠鸟" }, { name := some "胖鸡" }]` |  |
| 牛头人马兽 | Rabid Horseman | 融合怪兽 | 6 星 | 2000 / 1700 | `.fusion [{ name := some "牛头人" }, { name := some "人马兽" }]` |  |
| 珍鱼 | Rare Fish | 融合怪兽 | 4 星 | 1500 / 1200 | `.fusion [{ name := some "融合体" }, { name := some "恍惚的人鱼" }]` |  |
| 轰鸣的大海蛇 | Roaring Ocean Snake | 融合怪兽 | 6 星 | 2100 / 1800 | `.fusion [{ name := some "魔法灯" }, { name := some "兵主部" }]` |  |
| 栖身蔷薇的恶灵 | Rose Spectre of Dunn | 融合怪兽 | 6 星 | 2000 / 1800 | `.fusion [{ name := some "小精怪" }, { name := some "蛇椰树" }]` |  |
| 三眼小巫师 | Sanwitch | 融合怪兽 | 6 星 | 2100 / 1800 | `.fusion [{ name := some "三眼怪" }, { name := some "黑森林的魔女" }]` |  |
| 骸骨龙 | Skelgon | 融合怪兽 | 6 星 | 1700 / 1900 | `.fusion [{ name := some "美杜莎的亡灵" }, { name := some "暗黑之龙王" }]` |  |
| 骷髅祭司 | Skull Knight | 融合怪兽 | 7 星 | 2650 / 2250 | `.fusion [{ name := some "恶魔的智慧" }, { name := some "魔天老" }]` |  |
| 死亡鸟 | Skullbird | 融合怪兽 | 6 星 | 1900 / 1700 | `.fusion [{ name := some "橐蜚" }, { name := some "骷髅寺院" }]` |  |
| 狩魂魔人 | Soul Hunter | 融合怪兽 | 6 星 | 2200 / 1800 | `.fusion [{ name := some "神灯魔人" }, { name := some "来自异次元的侵略者" }]` |  |
| 圣女 贞德 | St. Joan | 融合怪兽 | 7 星 | 2800 / 2000 | `.fusion [{ name := some "大慈大悲的修女" }, { name := some "堕天使 玛丽" }]` |  |
| 蒸汽旋翼机人 | Steam Gyroid | 融合怪兽 | 6 星 | 2200 / 1600 | `.fusion [{ name := some "旋翼机人" }, { name := some "蒸汽机人" }]` |  |
| 超级交通机人-巨大钻头 | Super Vehicroid Jumbo Drill | 融合怪兽 | 8 星 | 3000 / 2000 | `.fusion [{ name := some "蒸汽机人" }, { name := some "钻头机人" }, { name := some "潜艇机人" }]` | 贯穿 |
| 千年龙 | Thousand Dragon | 融合怪兽 | 7 星 | 2400 / 2000 | `.fusion [{ name := some "时间魔术师" }, { name := some "宝贝龙" }]` |  |
| 双头雷龙 | Twin-Headed Thunder Dragon | 融合怪兽 | 7 星 | 2800 / 2100 | `.fusion [{ name := some "雷龙" }, { name := some "雷龙" }]` |  |
| 朱雀 | Vermillion Sparrow | 融合怪兽 | 5 星 | 1900 / 1500 | `.fusion [{ name := some "赤剑之莱蒙多斯" }, { name := some "炎之魔神" }]` |  |
| 战场的死装束 | Warrior of Tradition | 融合怪兽 | 6 星 | 1900 / 1700 | `.fusion [{ name := some "音女" }, { name := some "斩首的美女" }]` |  |
| 不死战士 | Zombie Warrior | 融合怪兽 | 3 星 | 1200 / 900 | `.fusion [{ name := some "白骨" }, { name := some "格斗战士 阿提米特" }]` |  |
| 正义盟军 灾亡虫 | Ally of Justice Catastor | 同调怪兽 | 5 星 | 2200 / 1200 | `.synchro {} {} true` | 诱发效果（战斗的伤害步骤开始时，和表侧表示的 `{ notAttrs := [.dark] }` 怪兽战斗） |
| 正义盟军 灯眼怪 | Ally of Justice Light Gazer | 同调怪兽 | 8 星 | 2400 / 1600 | `.synchro {} {} true` | 对方墓地每有 1 只 `{ attrs := [.light] }` 怪兽攻击力上升 200 |
| 不死之魔王 骸骨恶魔 | Archfiend Zombie-Skull | 同调怪兽 | 6 星 | 2500 / 1200 | `.synchro { name := some "僵尸带菌者" } { races := [.zombie] } true 2` | 自己场上表侧表示的 `{ races := [.zombie], side := some .mine }` 怪兽不会被效果破坏 |
| 幻层守护者 阿玛迪斯 | Armades, Keeper of Boundaries | 同调怪兽 | 5 星 | 2300 / 1500 | `.synchro {} {} true` | 这张卡进行战斗的场合，直到伤害步骤结束时对方不能发动魔法·陷阱·怪兽的效果 |
| 黑兽龙 | Black Brutdrago | 同调怪兽 | 8 星 | 3000 / 2600 | `.synchro {} { only := some .gemini } true` | 诱发效果（被破坏送去墓地时） · 起动效果 |
| 黑羽-兵翼鸦 | Blackwing Armed Wing | 同调怪兽 | 6 星 | 2300 / 1000 | `.synchro { series := some "Blackwing" } {} true` | 这张卡攻击守备表示怪兽的场合，伤害步骤内攻击力上升 500，给与贯穿伤害 |
| 天狼王 苍狼星 | Celestial Wolf Lord, Blue Sirius | 同调怪兽 | 6 星 | 2400 / 1500 | `.synchro {} {} true` | 诱发效果（场上被破坏送去墓地时） |
| 巨人斗士 | Colossal Fighter | 同调怪兽 | 8 星 | 2800 / 1000 | `.synchro {} {} true` | 自己墓地·对方墓地每有 1 只 `{ races := [.warrior] }` 怪兽攻击力上升 100 · 诱发效果（被战斗破坏送去墓地时） |
| DDD 疾风王 亚历山大 | D/D/D Gust King Alexander | 同调怪兽 | 7 星 | 2500 / 2000 | `.synchro { series := some "D/D" } {} true` | 看别的卡的诱发效果 |
| 大薰风天鹰 | Daigusto Eguls | 同调怪兽 | 7 星 | 2600 / 1800 | `.synchro {} { series := some "Gusto" } true` |  |
| 大薰风飞隼 | Daigusto Falcos | 同调怪兽 | 4 星 | 1400 / 1200 | `.synchro {} { series := some "Gusto" } true` | 诱发效果（同调召唤成功时） |
| 暗黑终结龙 | Dark End Dragon | 同调怪兽 | 8 星 | 2600 / 2100 | `.synchro {} { attrs := [.dark] } true` | 起动效果 |
| 冥界浊龙 龙叹 | Dragocytos Corrupted Nethersoul Dragon | 同调怪兽 | 10 星 | 4000 / 2000 | `.synchro { attrs := [.dark] } { races := [.dragon] } false` | 不会被战斗破坏 · 诱发效果（战斗破坏对方怪兽送去墓地时） |
| 魔轰神 雷吉恩 | Fabled Ragin | 同调怪兽 | 5 星 | 2300 / 1800 | `.synchro { series := some "Fabled" } {} true` | 诱发效果（同调召唤成功时） |
| 魔轰神 瓦尔基鲁斯 | Fabled Valkyrus | 同调怪兽 | 8 星 | 2900 / 1700 | `.synchro { series := some "Fabled" } {} true` | 起动效果 |
| 炎狱魔神 | Flamvell Uruquizas | 同调怪兽 | 6 星 | 2100 / 400 | `.synchro {} {} true` | 贯穿 · 诱发效果（给与对方战斗伤害时） |
| 命运女郎·埃芙莉 | Fortune Lady Every | 同调怪兽 | 7 星 | ? / ? | `.synchro {} { races := [.spellcaster] } true` | 攻击力和守备力是这张卡的等级 × 400 |
| 大地之骑士 盖亚骑士 | Gaia Knight, the Force of Earth | 同调怪兽 | 6 星 | 2600 / 800 | `.synchro {} {} true` |  |
| 超念导体 比蒙巨兽 | HTS Psyhemuth | 同调怪兽 | 6 星 | 2400 / 1800 | `.synchro {} {} true` | 诱发效果（战斗的伤害计算后，和怪兽战斗） |
| 废品弓手 | Junk Archer | 同调怪兽 | 7 星 | 2300 / 2000 | `.synchro { name := some "废品同调士" } {} true` | 起动效果 |
| 废品战士 | Junk Warrior | 同调怪兽 | 5 星 | 2300 / 1300 | `.synchro { name := some "废品同调士" } {} true` | 诱发效果（同调召唤成功时） |
| 朱罗纪巨兽龙 | Jurrac Giganoto | 同调怪兽 | 7 星 | 2100 / 1800 | `.synchro {} { races := [.dinosaur] } true` | 自己场上表侧表示的 `{ series := some "Jurrac", side := some .mine }` 怪兽攻击力上升 200 × 自己墓地的「Jurrac」怪兽的数量 |
| 机巧将军 无零 | Karakuri Shogun mdl 00 "Burei" | 同调怪兽 | 7 星 | 2600 / 1900 | `.synchro {} { races := [.machine] } true` | 诱发效果（同调召唤成功时） · 起动效果 |
| 熔岩双杀手 | Laval Dual Slasher | 同调怪兽 | 5 星 | 2400 / 200 | `.synchro {} { attrs := [.fire] } true` | 自己墓地有 2 只以上的「Laval」怪兽的场合，向守备表示怪兽攻击的场合，只再 1 次可以继续攻击、自己墓地有 3 只以上的「Laval」怪兽的场合，贯穿 |
| 熔岩谷龙骑士 | Lavalval Dragun | 同调怪兽 | 6 星 | 2500 / 1200 | `.synchro {} { attrs := [.fire] } true` | 起动效果 |
| 神树的守护兽-牙王 | Leo, the Keeper of the Sacred Tree | 同调怪兽 | 10 星 | 3100 / 1900 | `.synchro {} {} true` | 自己的主要阶段 2 以外，这张卡不能成为对方的效果的对象 |
| 魔力人造人 | Magical Android | 同调怪兽 | 5 星 | 2400 / 1700 | `.synchro {} {} true` |  |
| 强劲战士 | Mighty Warrior | 同调怪兽 | 6 星 | 2200 / 2000 | `.synchro {} {} true` | 诱发效果（战斗破坏对方怪兽时） |
| 霞鸟 辉剑鸟 | Mist Bird Clausolas | 同调怪兽 | 3 星 | 0 / 2300 | `.synchro {} {} true` | 起动效果 |
| 喷霞虫 | Mist Wurm | 同调怪兽 | 9 星 | 2500 / 1500 | `.synchro {} {} true 2` | 诱发效果（同调召唤成功时） |
| 自然狮面草 | Naturia Leodrake | 同调怪兽 | 9 星 | 3000 / 1800 | `.synchro { attrs := [.earth] } { attrs := [.earth] } true` |  |
| 极神圣帝 奥丁 | Odin, Father of the Aesir | 同调怪兽 | 10 星 | 4000 / 3500 | `.synchro { series := some "Nordic Ascendant" } {} true 2` | 起动效果 |
| 东方龙 | Orient Dragon | 同调怪兽 | 6 星 | 2300 / 1000 | `.synchro {} {} true` | 诱发效果（同调召唤成功时） |
| 甲化铠骨骼 | Powered Inzektron | 同调怪兽 | 6 星 | 2500 / 1600 | `.synchro {} {} true` | 诱发效果（同调召唤成功时） |
| 焰紫龙 巨火虫 | Puralis, the Purple Pyrotile | 同调怪兽 | 2 星 | 800 / 1400 | `.synchro {} {} false` | 诱发效果（从场上送去墓地时） |
| 伤痕战士 | Scarred Warrior | 同调怪兽 | 5 星 | 2100 / 1000 | `.synchro {} {} true` | 每回合 1 次不会被战斗破坏、对方不能选择这张卡以外的表侧表示的 `{ races := [.warrior] }` 怪兽作为攻击对象 |
| 废铁死亡恶魔 | Scrap Archfiend | 同调怪兽 | 7 星 | 2700 / 1800 | `.synchro {} {} true` |  |
| 神海龙 基希尔诺顿 | Sea Dragon Lord Gishilnodon | 同调怪兽 | 5 星 | 2300 / 1800 | `.synchro {} { minLevel := 3, maxLevel := 3 } false` | 看别的卡的诱发效果 |
| 科技属 超图书馆员 | T.G. Hyper Librarian | 同调怪兽 | 5 星 | 2400 / 1800 | `.synchro {} {} true` | 看别的卡的诱发效果 |
| 旋风之沃泰克斯 | Vortex the Whirlwind | 同调怪兽 | 5 星 | 2100 / 700 | `.synchro {} { races := [.wingedBeast] } true` | 诱发效果（被战斗破坏送去墓地时） |
| 德尔塔大日 | Vylon Delta | 同调怪兽 | 7 星 | 1700 / 2800 | `.synchro {} { attrs := [.light] } true` |  |
| X-剑士 韦恩 | X-Saber Wayne | 同调怪兽 | 5 星 | 2100 / 400 | `.synchro {} {} true` | 诱发效果（同调召唤成功时） |
| XX-剑士 迅雷 | XX-Saber Hyunlei | 同调怪兽 | 6 星 | 2300 / 1300 | `.synchro {} { series := some "X-Saber" } true` | 诱发效果（同调召唤成功时） |
| 终焉守护者 阿德琉斯 | Adreus, Keeper of Armageddon | 超量怪兽 | 5 阶 | 2600 / 1700 | `.xyz 5 5 2 false {}` | 起动效果 |
| 炼金魔术师 | Alchemic Magician | 超量怪兽 | 4 阶 | 1500 / 1500 | `.xyz 4 4 3 false { races := [.spellcaster] }` | 这张卡攻击力上升 200 × 自己墓地的魔法卡的数量 |
| 机甲忍者 刃心 | Blade Armor Ninja | 超量怪兽 | 4 阶 | 2200 / 1000 | `.xyz 4 4 2 false { races := [.warrior] }` | 起动效果 |
| 猫鲨 | Cat Shark | 超量怪兽 | 2 阶 | 500 / 500 | `.xyz 2 2 2 false {}` | 有水属性怪兽作为超量素材时不会被战斗破坏 · 诱发即时效果 |
| 星圣·毕星团 | Constellar Hyades | 超量怪兽 | 3 阶 | 1900 / 1100 | `.xyz 3 3 2 false { attrs := [.light] }` | 起动效果 |
| 星圣·欧米伽星云 | Constellar Omega | 超量怪兽 | 4 阶 | 2400 / 500 | `.xyz 4 4 2 false { attrs := [.light] }` | 诱发即时效果 |
| 星圣·昴星团 | Constellar Pleiades | 超量怪兽 | 5 阶 | 2500 / 1500 | `.xyz 5 5 2 false { attrs := [.light] }` | 诱发即时效果 |
| 大薰风凤凰 | Daigusto Phoenix | 超量怪兽 | 2 阶 | 1500 / 1100 | `.xyz 2 2 2 false {}` | 起动效果 |
| 暗叛逆超量龙 | Dark Rebellion Xyz Dragon | 超量怪兽 | 4 阶 | 2500 / 2000 | `.xyz 4 4 2 false {}` | 起动效果 |
| 神龙骑士 闪耀 | Divine Dragon Knight Felgrand | 超量怪兽 | 8 阶 | 2800 / 1800 | `.xyz 8 8 2 false {}` | 诱发即时效果 |
| 入魔死神 塔那托斯 | Evilswarm Thanatos | 超量怪兽 | 4 阶 | 2350 / 1350 | `.xyz 4 4 2 false { attrs := [.dark] }` | 诱发即时效果 |
| 妖精啦啦队少女 | Fairy Cheer Girl | 超量怪兽 | 4 阶 | 1900 / 1500 | `.xyz 4 4 2 false { races := [.fairy] }` | 起动效果 |
| 妖精王 阿尔维德 | Fairy King Albverdich | 超量怪兽 | 4 阶 | 2300 / 1400 | `.xyz 4 4 2 false { attrs := [.earth] }` | 起动效果 |
| 觉醒的勇士 魔蜥义豪 | Gagagigo the Risen | 超量怪兽 | 4 阶 | 2950 / 2800 | `.xyz 4 4 3 false {}` |  |
| 手甲射手 | Gauntlet Launcher | 超量怪兽 | 6 阶 | 2400 / 2800 | `.xyz 6 6 2 false {}` | 起动效果 |
| 宝石骑士·珍珠 | Gem-Knight Pearl | 超量怪兽 | 4 阶 | 2600 / 1900 | `.xyz 4 4 2 false {}` |  |
| 钢铁巨兵 | Giant Soldier of Steel | 超量怪兽 | 3 阶 | 1300 / 2000 | `.xyz 3 3 2 false { races := [.rock] }` | 这张卡不受怪兽的效果影响 · 诱发即时效果 |
| 英豪冠军 断钢剑王 | Heroic Champion - Excalibur | 超量怪兽 | 4 阶 | 2000 / 2000 | `.xyz 4 4 2 false { races := [.warrior] }` | 起动效果 |
| 零鸟姬 冰鸟女妖 | Ice Princess Zereort | 超量怪兽 | 5 阶 | 2500 / 2100 | `.xyz 5 5 2 false { races := [.wingedBeast] }` | 起动效果 |
| 耳边风风鸟 | Kikinagashi Fucho | 超量怪兽 | 1 阶 | 0 / 0 | `.xyz 1 1 2 false {}` | 这张卡不受其他卡的效果影响 · 诱发即时效果 |
| 精怪王 | King of the Feral Imps | 超量怪兽 | 4 阶 | 2300 / 2000 | `.xyz 4 4 2 false {}` | 起动效果 |
| 虚空海龙 利维艾尔 | Leviair the Sea Dragon | 超量怪兽 | 3 阶 | 1800 / 1600 | `.xyz 3 3 2 false {}` | 起动效果 |
| 失X-剑士 招来者 | M-X-Saber Invoker | 超量怪兽 | 3 阶 | 1600 / 500 | `.xyz 3 3 2 false {}` | 起动效果 |
| 机装天使 引擎天兵 | Mechquipped Angineer | 超量怪兽 | 3 阶 | 1800 / 1000 | `.xyz 3 3 2 false {}` | 诱发即时效果 |
| 管魔人 迷迷旋律 | Melomelody the Brass Djinn | 超量怪兽 | 3 阶 | 1400 / 1600 | `.xyz 3 3 2 false {}` | 起动效果 |
| 风纪宫司 祝词 | Norito the Moral Leader | 超量怪兽 | 6 阶 | 2700 / 2000 | `.xyz 6 6 2 false { races := [.spellcaster] }` | 诱发即时效果 |
| No.11 巨眼 | Number 11: Big Eye | 超量怪兽 | 7 阶 | 2600 / 2000 | `.xyz 7 7 2 false {}` | 起动效果 |
| No.12 机甲忍者 红影 | Number 12: Crimson Shadow Armor Ninja | 超量怪兽 | 5 阶 | 2400 / 1700 | `.xyz 5 5 2 false {}` | 诱发即时效果 |
| No.17 海恶龙 | Number 17: Leviathan Dragon | 超量怪兽 | 3 阶 | 2000 / 0 | `.xyz 3 3 2 false {}` | 没有超量素材的场合不能直接攻击 · 起动效果 |
| No.20 蚁岩土 辉蚁 | Number 20: Giga-Brilliant | 超量怪兽 | 3 阶 | 1800 / 1800 | `.xyz 3 3 2 false {}` | 起动效果 |
| No.34 电算机兽 太字节 | Number 34: Terror-Byte | 超量怪兽 | 3 阶 | 0 / 2900 | `.xyz 3 3 3 false {}` | 起动效果 |
| No.50 黑玉米号 | Number 50: Blackship of Corn | 超量怪兽 | 4 阶 | 2100 / 1500 | `.xyz 4 4 2 false {}` | 起动效果 |
| No.55 隆隆隆巨无霸 | Number 55: Gogogo Goliath | 超量怪兽 | 4 阶 | 2400 / 1200 | `.xyz 4 4 2 false {}` | 自己场上表侧表示的 `{ side := some .mine }` 怪兽守备力上升 800 · 起动效果 |
| No.81 超重型炮塔列车 优越多拉炮 | Number 81: Superdreadnought Rail Cannon Super Dora | 超量怪兽 | 10 阶 | 3200 / 4000 | `.xyz 10 10 2 false {}` | 诱发即时效果 |
| No.94 极冰姬 晶零 | Number 94: Crystalzero | 超量怪兽 | 5 阶 | 2200 / 1600 | `.xyz 5 5 2 false { attrs := [.water] }` | 诱发即时效果 |
| 混沌No.15 机关傀儡-连环杀手 | Number C15: Gimmick Puppet Giant Hunter | 超量怪兽 | 9 阶 | 2500 / 1500 | `.xyz 9 9 3 false {}` | 起动效果 |
| 巡死神 收割者 | Pilgrim Reaper | 超量怪兽 | 6 阶 | ? / ? | `.xyz 6 6 2 false {}` | 自己墓地·对方墓地每有 1 只 `{ attrs := [.dark] }` 怪兽攻击力和守备力上升 200 · 起动效果 |
| 六武众之影-紫炎 | Shadow of the Six Samurai - Shien | 超量怪兽 | 4 阶 | 2500 / 400 | `.xyz 4 4 2 false { series := some "Six Samurai" }` | 诱发即时效果 |
| 鲨鱼要塞 | Shark Fortress | 超量怪兽 | 5 阶 | 2400 / 1800 | `.xyz 5 5 2 false {}` | 对方不能选择这张卡以外的怪兽作为攻击对象 · 起动效果 |
| 超次元机器人 银河破坏王 | Superdimensional Robot Galaxy Destroyer | 超量怪兽 | 10 阶 | 5000 / 2000 | `.xyz 10 10 3 false {}` | 起动效果 |
| 超重型炮塔列车 古斯塔夫最大炮 | Superdreadnought Rail Cannon Gustav Max | 超量怪兽 | 10 阶 | 3000 / 3000 | `.xyz 10 10 2 false {}` | 起动效果 |
| 雷霆终结龙 | Thunder End Dragon | 超量怪兽 | 8 阶 | 3000 / 2000 | `.xyz 8 8 2 false { normal := true }` | 起动效果 |
| 龙卷龙 | Tornado Dragon | 超量怪兽 | 4 阶 | 2100 / 2000 | `.xyz 4 4 2 false {}` | 诱发即时效果 |
| 电影之骑士 盖亚剑士 | Gaia Saber, the Lightning Shadow | 连接怪兽 | LINK-3（⬅⬇➡） | 2600 | `.link [.left, .bottom, .right] 2 true {}` |  |
| LAN喙嘴龙 | LANphorhynchus | 连接怪兽 | LINK-2（↙↘） | 1200 | `.link [.bottomLeft, .bottomRight] 2 false {}` |  |
| 飞溅闪屏法师 | Splash Mage | 连接怪兽 | LINK-2（↗↘） | 1100 | `.link [.topRight, .bottomRight] 2 false { races := [.cyberse] }` | 起动效果 |
| 流量幽灵 | Traffic Ghost | 连接怪兽 | LINK-3（↙⬇↘） | 1800 | `.link [.bottomLeft, .bottom, .bottomRight] 3 false {}` |  |

### 魔法卡

| 卡名 | 英文名 | 种类 | `Effect` | 代价 | 持续效果 | 1 回合 1 张 | 发动条件 | 发动的回合 |
|---|---|---|---|---|---|---|---|---|
| 「A」细胞增殖装置 | "A" Cell Breeding Device | 永续魔法 | `.nothing` |  |  |  |  |  |
| 独奏的第1乐章 | 1st Movement Solo | 通常魔法 | `.summonCard .handOrDeck { series := some "Melodious", maxLevel := 4 } none` |  |  | 是 | 自己场上没有怪兽 | 不能特殊召唤（除了 `{ series := some "Melodious" }` 以外） |
| 加速之光 | Accellight | 通常魔法 | `.summonCard .deck { series := some "Photon", orSeries := some "Galaxy", maxLevel := 4 } none` |  |  | 是 | 自己场上没有怪兽 | 不能通常召唤·盖放 |
| 酸性风暴 | Acid Rain | 通常魔法 | `.destroyMonsters true true { races := [.machine] }` |  |  |  |  |  |
| 酸雨 | Acidic Downpour | 场地魔法 | `.nothing` |  | `.stats { attrs := [.earth] } 0 500 400 0` |  |  |  |
| 上级抽卡 | Advance Draw | 通常魔法 | `.draw 2` | `.tribute 1 { minLevel := 8 }` |  |  |  |  |
| 上级召唤力 | Advance Force | 永续魔法 | `.nothing` |  | `.oneTribute { minLevel := 5 }` |  |  |  |
| 暗之诱惑 | Allure of Darkness | 通常魔法 | `.drawBanish 2 { attrs := [.dark] }` |  |  |  |  |  |
| 亚马逊的斗志 | Amazoness Fighting Spirit | 永续魔法 | `.nothing` |  | `.clash { f := { series := some "Amazoness", side := some .mine }, role := some true, weaker := true, atkUp := 1000 }` |  |  |  |
| 古代的机械战车 | Ancient Gear Tank | 装备魔法 | `.attach { series := some "Ancient Gear" }` |  | `.stats {} 600 0 0 0` |  |  |  |
| 古代的整备场 | Ancient Gear Workshop | 通常魔法 | `.recover { series := some "Ancient Gear" }` |  |  |  |  |  |
| 古之叶 | Ancient Leaf | 通常魔法 | `.draw 2` | `.payLP 2000` |  |  | 自己基本分在 9000 以上 |  |
| 古之规则 | Ancient Rules | 通常魔法 | `.summonCard .hand { minLevel := 5, normal := true } none` |  |  |  |  |  |
| 喷水引擎 | Aqua Jet | 通常魔法 | `.pump { f := { races := [.fish, .seaSerpent, .aqua], side := some .mine }, n := 1000 }` |  |  |  |  |  |
| 水舞台装置 | Aquarium Set | 永续魔法 | `.nothing` |  | `.stats { attrs := [.water], side := some .mine } 300 0 300 0`<br>`.stats { series := some "Aquaactress", side := some .mine } 300 0 300 0` |  |  |  |
| 武装龙的霹雳 | Armed Dragon Flash | 速攻魔法 | `.summonCard .deck { series := some "Armed Dragon", minLevel := 3, maxLevel := 3 } (some .defense)` |  |  | 是 |  |  |
| 艾尔斯岩的日出 | Ayers Rock Sunrise | 通常魔法 | `.reborn true { races := [.beast] }`，接着处理 `{ did := .landed, next := .fx (.raise { mine := false, opp := true, up := false, n := 200, per := some { myGrave := some { races := [.beast, .plant, .wingedBeast] } } }) }` |  |  | 是 |  |  |
| 一骑加势 | Back-Up Rider | 通常魔法 | `.pump { n := 1500 }` |  |  |  |  |  |
| 堕天使的追放 | Banishment of the Darklords | 通常魔法 | `.search { series := some "Darklord", sort := .any, except := ["堕天使的追放"] } false false` |  |  | 是 |  |  |
| 勇气的旗印 | Banner of Courage | 永续魔法 | `.nothing` |  | `.flux { f := { side := some .mine }, atkUp := 200, whens := [.battle true] }` |  |  |  |
| 木鳞龙的鳞片 | Barkion's Bark | 通常魔法 | `.gag false true { traps := true }` |  |  |  | 自己场上有「Naturia」怪兽 |  |
| 猛兽之齿 | Beast Fangs | 装备魔法 | `.attach { races := [.beast] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 恶魔镜的仪式 | Beastly Mirror Ritual | 仪式魔法 | `.ritual { name := some "恶魔镜" } false` |  |  |  |  |  |
| 混沌的仪式 | Black Luster Ritual | 仪式魔法 | `.ritual { name := some "混沌战士" } false` |  |  |  |  |  |
| 混沌-黑魔术的仪式 | Black Magic Ritual | 仪式魔法 | `.ritual { name := some "黑混沌之魔术师" } false` |  |  |  |  |  |
| 黑项链 | Black Pendant | 装备魔法 | `.attach {}` |  | `.stats {} 500 0 0 0` |  |  |  |
| 黑翼射击 | Black-Winged Strafe | 通常魔法 | `.sendMonster { f := { side := some .opp, defense := some true, faceDown := true } }` | `.discard 1 { series := some "Blackwing" }` |  |  |  |  |
| 『攻击』封禁 | Block Attack | 通常魔法 | `.repos false true { atk := true }` |  |  |  |  |  |
| 蓝色药剂 | Blue Medicine | 通常魔法 | `.gainLP 400` |  |  |  |  |  |
| 破天荒之风 | Blustering Winds | 通常魔法 | `.pump { f := { side := some .mine }, n := 1000, dfn := true }` |  |  |  |  |  |
| 篝火 | Bonfire | 通常魔法 | `.search { races := [.pyro], maxLevel := 4 } false false` |  |  | 是 |  |  |
| 月之书 | Book of Moon | 速攻魔法 | `.toFaceDown` |  |  |  |  |  |
| 秘术之书 | Book of Secret Arts | 装备魔法 | `.attach { races := [.spellcaster] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 太阳之书 | Book of Taiyou | 通常魔法 | `.repos true true { down := some true }` |  |  |  |  |  |
| 枪管供给点 | Borrel Supplier | 永续魔法 | `.nothing` |  |  |  |  |  |
| 洗脑 | Brain Control | 通常魔法 | `.control {} { only := .summonable }` | `.payLP 800` |  |  |  |  |
| 褒誉之息吹 | Breath of Acclamation | 仪式魔法 | `.ritual { attrs := [.wind] } true` |  |  |  |  |  |
| 神之息吹 | Breath of Light | 通常魔法 | `.destroyMonsters true true { races := [.rock] }` |  |  |  |  |  |
| 折断的竹光 | Broken Bamboo Sword | 装备魔法 | `.attach {}` |  | `.stats {} 0 0 0 0` |  |  |  |
| 强者的苦痛 | Burden of the Mighty | 永续魔法 | `.nothing` |  | `.flux { f := { side := some .opp }, atkDown := 100, per := some { f := {}, me := true, sum := some .level } }` |  |  |  |
| 灼热之枪 | Burning Spear | 装备魔法 | `.attach { attrs := [.fire] }` |  | `.stats {} 400 0 0 200` |  |  |  |
| 木乃伊的呼声 | Call of the Mummy | 永续魔法 | `.nothing` |  |  |  |  |  |
| 手札抹杀 | Card Destruction | 通常魔法 | `.handReset none` |  |  |  |  |  |
| 卡片反转者 | Card Rotator | 通常魔法 | `.positions false true { atk := true, dfn := true, down := some true }` | `.discard 1` |  |  |  |  |
| 卡片商人 | Card Trader | 永续魔法 | `.nothing` |  |  |  |  |  |
| 削命的宝札 | Card of Demise | 通常魔法 | `.drawTo 3 true`（处理完之后，对方这回合不受伤害） |  |  | 是 |  | 不能特殊召唤 |
| 生还的宝札 | Card of Safe Return | 永续魔法 | `.nothing` |  |  |  |  |  |
| 黑羽之宝札 | Cards for Black Feathers | 通常魔法 | `.draw 2` | `.banish 1 { series := some "Blackwing" }` |  | 是 |  | 不能特殊召唤 |
| 红玉之宝札 | Cards of the Red Stone | 通常魔法 | `.draw 2`，接着处理 `{ did := .drew, wait := true, next := .pick (.dump { series := some "Red-Eyes", minLevel := 7, maxLevel := 7 }) true }` | `.discard 1 { series := some "Red-Eyes", minLevel := 7, maxLevel := 7 }` |  | 是 |  |  |
| 异层空间 | Celestia | 场地魔法 | `.nothing` |  | `.stats { races := [.wyrm] } 300 0 300 0` |  |  |  |
| 心变 | Change of Heart | 通常魔法 | `.control { faceDown := true }` |  |  |  |  |  |
| 混沌之种 | Chaos Seed | 通常魔法 | `.recover { attrs := [.light, .dark], races := [.warrior] } .banished` |  |  | 是 | 自己场上有光属性怪兽和暗属性怪兽 |  |
| 暗黑界的援军 | Charge Into a Dark World | 通常魔法 | `.reborn true { races := [.fiend], maxLevel := 4 }`，接着处理 `{ did := .landed, wait := true, next := .pick (.more (.toss { races := [.fiend] } .discard)), hand := some { races := [.fiend] } }` |  |  | 是 |  |  |
| 光之援军 | Charge of the Light Brigade | 通常魔法 | `.search { series := some "Lightsworn", maxLevel := 4 } false false` | `.mill 3` |  |  |  |  |
| 圣域歌声 | Chorus of Sanctuary | 场地魔法 | `.nothing` |  | `.stats { defense := some true } 0 0 500 0` |  |  |  |
| 先史遗产-金字塔眼板 | Chronomaly Pyramid Eye Tablet | 永续魔法 | `.nothing` |  | `.stats { series := some "Chronomaly", side := some .mine } 800 0 0 0` |  |  |  |
| 地狱联盟 | Chthonian Alliance | 装备魔法 | `.attach {}` |  | `.flux { atkUp := 800, per := some { f := {}, myField := true, oppField := true, other := true, sameName := true } }` |  |  |  |
| 云魔物的阵雨 | Cloudian Squall | 永续魔法 | `.nothing` |  |  |  |  |  |
| 大寒气 | Cold Feet | 速攻魔法 | `.gag true false { spells := true, traps := true, spellFx := true }` |  |  |  |  |  |
| 诱发之舞 | Commencement Dance | 仪式魔法 | `.ritual { name := some "舞蹈战士" } false` |  |  |  |  |  |
| 与奈落的契约 | Contract with the Abyss | 仪式魔法 | `.ritual { attrs := [.dark] } true` |  |  |  |  |  |
| 超越核心界限 | Core Overclock | 永续魔法 | `.nothing` |  | `.stats { series := some "Koa'ki Meiru", side := some .mine } 500 0 0 0` |  |  |  |
| 核心传送装置 | Core Transport Unit | 永续魔法 | `.nothing` |  |  |  |  |  |
| 宇宙旋风 | Cosmic Cyclone | 速攻魔法 | `.removeSpellTrap true` | `.payLP 1000` |  |  |  |  |
| 虏获装置 | Creature Seizure | 通常魔法 | `.trade { type := some .normal } true` |  |  |  |  |  |
| 强制转移 | Creature Swap | 通常魔法 | `.trade { faceDown := true } false true` |  |  |  |  |  |
| 偷偷靠近的黑暗 | Creeping Darkness | 通常魔法 | `.search { attrs := [.dark], minLevel := 4, maxLevel := 4 } false false` | `.banishGY 2 { attrs := [.dark] }` |  |  |  |  |
| 圣像骑士的晨曲 | Crusadia Power | 速攻魔法 | `.pump { f := { series := some "Crusadia", side := some .mine }, n := 0, immune := some {} }` |  |  | 是 |  |  |
| 水晶阵·潜能 | Crystolic Potential | 场地魔法 | `.nothing` |  | `.stats { series := some "Crystron", side := some .mine } 300 0 300 0` |  |  |  |
| 六武众之理 | Cunning of the Six Samurai | 速攻魔法 | `.reborn false { series := some "Six Samurai" }` | `.tribute 1 { series := some "Six Samurai" } false true` |  |  |  |  |
| 假面魔兽的仪式 | Curse of the Masked Beast | 仪式魔法 | `.ritual { name := some "假面魔兽 鬼面修道士" } false` |  |  |  |  |  |
| 电子紧身衣 | Cyber Shield | 装备魔法 | `.attach { names := ["鹰身女郎", "鹰身女郎三姐妹"] }` |  | `.stats {} 500 0 0 0` |  |  |  |
| 电脑网交叉清除 | Cynet Crosswipe | 速攻魔法 | `.destroyCard {}` | `.tribute 1 { races := [.cyberse], faceDown := true }` |  |  |  |  |
| 电脑网挖矿 | Cynet Mining | 通常魔法 | `.search { races := [.cyberse], maxLevel := 4 } false false` | `.discard 1` |  | 是 |  |  |
| 电脑网恢复 | Cynet Recovery | 永续魔法 | `.nothing` |  |  |  |  |  |
| 异次元复活 | D.D.R. - Different Dimension Reincarnation | 装备魔法 | `.reborn true (pile := .banished)` | `.discard 1` |  |  |  |  |
| 黑·魔·导·爆·裂·破 | Dark Burning Attack | 通常魔法 | `.destroyMonsters false true {}` |  |  |  | 自己场上有「Dark Magician Girl」怪兽 |  |
| 黑·爆·裂·破·魔·导 | Dark Burning Magic | 速攻魔法 | `.sweep { mine := false, monsters := true }` |  |  |  | 自己场上有「黑魔术师」和「黑魔术少女」 |  |
| 暗黑都市 | Dark City | 场地魔法 | `.nothing` |  | `.clash { f := { series := some "Destiny HERO" }, role := some true, weaker := true, atkUp := 1000 }` |  |  |  |
| 地狱门的契约书 | Dark Contract with the Gate | 永续魔法 | `.nothing` |  |  |  |  |  |
| 黑核 | Dark Core | 通常魔法 | `.destroyCard { spellTraps := false, faceDown := false } true` | `.discard 1` |  |  |  |  |
| 暗黑回廊 | Dark Corridor | 通常魔法 | `.search { series := some "Dark World" } false false`，接着处理 `{ did := .drew, wait := true, next := .pick (.more (.toss { sort := .any } .discard)) }` |  |  | 是 |  |  |
| 暗能量 | Dark Energy | 装备魔法 | `.attach { races := [.fiend] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 黑洞 | Dark Hole | 通常魔法 | `.destroyMonsters true true` |  |  |  |  |  |
| 黑·魔·导 | Dark Magic Attack | 通常魔法 | `.destroySpellTraps false true` |  |  |  | 自己场上有「黑魔术师」 |  |
| 黑魔术的帷幕 | Dark Magic Veil | 通常魔法 | `.summonCard .handOrGrave { attrs := [.dark], races := [.spellcaster] } none` | `.payLP 1000` |  |  |  |  |
| 暗黑灭绝切割 | Dark Mambele | 通常魔法 | `.destroyCard { faceDown := false } true` |  |  |  | 自己场上有暗属性怪兽 3 只以上 |  |
| 冥王结界波 | Dark Ruler No More | 通常魔法 | `.raise { mine := false, opp := true, n := 0, need := true, negate := true, live := true }`（双方不能对应发动怪兽的效果）（处理完之后，对方这回合不受伤害） |  |  |  |  |  |
| 暗黑界的取引 | Dark World Dealings | 通常魔法 | `.deal { first := 1, lose := 1 }` |  |  |  |  |  |
| 暗黑界的书物 | Dark World Grimoire | 永续魔法 | `.nothing` |  |  |  |  |  |
| 暗黑界之雷 | Dark World Lightning | 通常魔法 | `.destroyCard { faceUp := false }`，接着处理 `{ did := .gone, wait := true, next := .pick (.more (.toss { sort := .any } .discard)), hand := some { sort := .any } }` |  |  |  |  |  |
| 暗之拜访 | Darkness Approaches | 通常魔法 | `.toFaceDown` | `.discard 2` |  |  |  |  |
| 深海咏叹调 | Deep Sea Aria | 通常魔法 | `.search { races := [.seaSerpent], maxLevel := 4 } false false` | `.banishGY 1 { attrs := [.water] }` |  | 是 |  |  |
| 死之合唱 | Des Croaking | 通常魔法 | `.sweep { mine := false, monsters := true }` |  |  |  | 自己场上有「死亡青蛙」 3 只 |  |
| 命运抽卡 | Destiny Draw | 通常魔法 | `.draw 2` | `.discard 1 { series := some "Destiny HERO", sort := .any }` |  |  |  |  |
| 治疗之神 迪安·凯特 | Dian Keto the Cure Master | 通常魔法 | `.gainLP 1000` |  |  |  |  |  |
| 雾动阵·输力 | Dinomic Powerload | 场地魔法 | `.nothing` |  | `.stats { series := some "Dinomist" } 300 0 300 0`<br>`.gag (.battles { series := some "Dinomist" }) { spells := true, traps := true, quickPlays := true, counters := true, monsters := true, spellFx := true }` |  |  |  |
| 一次性学习装置 | Disposable Learner Device | 装备魔法 | `.attach {}` |  | `.flux { atkUp := 200, per := some { f := {}, myGrave := true } }` |  |  |  |
| 二重旋风 | Double Cyclone | 速攻魔法 | `.destroyCards [{ monsters := false, side := some .mine }, { monsters := false, side := some .opp }]` |  |  |  |  |  |
| 二重防御者 | Double Defender | 永续魔法 | `.nothing` |  |  |  |  |  |
| 龙之灵庙 | Dragon Shrine | 通常魔法 | `.dump { races := [.dragon] }`，接着处理 `{ did := .picked { races := [.dragon], normal := true }, next := .pick (.dump { races := [.dragon] }) true }` |  |  | 是 |  |  |
| 龙之秘宝 | Dragon Treasure | 装备魔法 | `.attach { races := [.dragon] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 龙棋战术 | Dragonic Tactics | 通常魔法 | `.summonCard .deck { races := [.dragon], minLevel := 8, maxLevel := 8 } none` | `.tribute 2 { races := [.dragon], faceDown := true }` |  |  |  |  |
| 沙尘之结界 | Dust Barrier | 永续魔法 | `.nothing` |  | `.exempt { normal := true, immune := { foe := true, kinds := [.spell] } }` |  |  |  |
| E-紧急呼唤 | E - Emergency Call | 通常魔法 | `.search { series := some "Elemental HERO" } false false` |  |  |  |  |  |
| 大地赞颂 | Earth Chant | 仪式魔法 | `.ritual { attrs := [.earth] } true` |  |  |  |  |  |
| 地缚旋风 | Earthbound Whirlwind | 通常魔法 | `.destroySpellTraps false true` |  |  |  | 自己场上有「Earthbound Immortal」怪兽 |  |
| 地震 | Earthquake | 通常魔法 | `.positions true true { atk := true }` |  |  |  |  |  |
| 土俵间际 | Edge of the Ring | 速攻魔法 | `.halfHurt { side := some .opp }`（处理完之后，对方这回合不受伤害） |  |  |  | 自己基本分比对方少 |  |
| 与神之假身的接触 | El Shaddoll Fusion | 速攻魔法 | `.fusion { series := some "Shaddoll" } true` |  |  | 是 |  |  |
| 电击鞭 | Electro-Whip | 装备魔法 | `.attach { races := [.thunder] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 精灵之光 | Elf's Light | 装备魔法 | `.attach { attrs := [.light] }` |  | `.stats {} 400 0 0 200` |  |  |  |
| 龙破坏之证 | Emblem of Dragon Destroyer | 通常魔法 | `.search { name := some "破坏之剑士" } false true` |  |  |  |  |  |
| 非常食 | Emergency Provisions | 速攻魔法 | `.gainLP 1000` | `.sendST 1 { sort := .spellTrap } false true` |  |  |  |  |
| 紧急瞬间移动 | Emergency Teleport | 速攻魔法 | `.summonCard .handOrDeck { races := [.psychic], maxLevel := 3 } none` |  |  |  |  |  |
| 召魔装着 | Empowerment | 场地魔法 | `.nothing` |  | `.stats { races := [.dragon, .warrior, .spellcaster], side := some .mine } 300 0 300 0` |  |  |  |
| 世界末日 | End of the World | 仪式魔法 | `.ritual { name := some "破灭之女神 露茵", orName := some "终焉之王 迪米斯" } true` |  |  |  |  |  |
| 尖刺神的杀虫剂 | Eradicating Aerosol | 通常魔法 | `.destroyMonsters true true { races := [.insect] }` |  |  |  |  |  |
| 永远的渴水 | Eternal Drought | 通常魔法 | `.destroyMonsters true true { races := [.fish] }` |  |  |  |  |  |
| 不死式冥界炮 | Everliving Underworld Cannon | 永续魔法 | `.nothing` |  |  |  |  |  |
| 多样进化 | Evo-Diversity | 通常魔法 | `.search { series := some "Evoltile", orSeries := some "Evolsaur" } false false` |  |  | 是 |  |  |
| 恶魔祓除 | Exile of the Wicked | 通常魔法 | `.destroyMonsters true true { races := [.fiend] }` |  |  |  |  |  |
| 流星直击 | Fairy Meteor Crush | 装备魔法 | `.attach {}` |  | `.stats {} 0 0 0 0 true` |  |  |  |
| 冒牌英雄 | Fake Hero | 通常魔法 | `.summonCard { fromHand := true, limit := .noAttack } { series := some "Elemental HERO" } none` |  |  |  |  |  |
| 下降潮流 | Falling Current | 通常魔法 | `.setStat { who := (.one { side := some .mine, minLevel := 1 }), val := .same, atk := false, lv := some (.op (.to 1)), lvMoves := true }`<br>或 `.setStat { who := (.one { side := some .mine, minLevel := 1 }), val := .same, atk := false, lv := some (.op (.to 2)), lvMoves := true }`<br>或 `.setStat { who := (.one { side := some .mine, minLevel := 1 }), val := .same, atk := false, lv := some (.op (.to 3)), lvMoves := true }` |  |  |  |  |  |
| 超兽的咆哮 | Final Bringer of the End Times | 速攻魔法 | `.destroyCards [{ spellTraps := false, side := some .mine }, { side := some .opp }]` |  |  | 是 |  |  |
| 最终战争 | Final Destiny | 通常魔法 | `.sweep { monsters := true }` | `.discard 5` |  |  |  |  |
| 火刑 | Final Flame | 通常魔法 | `.damage 600 0` |  |  |  |  |  |
| 炎舞-「玉衡」 | Fire Formation - Gyokkou | 永续魔法 | `.jam [{ monsters := false, side := some .opp, faceUp := false }] true`（作为对象的卡不能对应发动） |  | `.stats { races := [.beastWarrior], side := some .mine } 100 0 0 0` |  |  |  |
| 地割 | Fissure | 通常魔法 | `.destroyTop { low := true }` |  |  |  |  |  |
| 瞬间融合 | Flash Fusion | 速攻魔法 | `.fusion {} false` |  |  |  |  |  |
| 仪水镜的集光 | Focused Aquamirror | 通常魔法 | `.search { series := some "Gishki" } false false` |  |  |  |  |  |
| 随风翼 | Follow Wind | 装备魔法 | `.attach { races := [.wingedBeast] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 愚蠢的埋葬 | Foolish Burial | 通常魔法 | `.dump {}` |  |  |  |  |  |
| 愚蠢的副葬 | Foolish Burial Goods | 通常魔法 | `.dump { sort := .spellTrap }` |  |  | 是 |  |  |
| 禁忌的圣杯 | Forbidden Chalice | 速攻魔法 | `.pump { n := 400, negate := true }` |  |  |  |  |  |
| 禁忌的圣枪 | Forbidden Lance | 速攻魔法 | `.pump { up := false, n := 800, immune := some { kinds := [.spell, .trap] } }` |  |  |  |  |  |
| 森 | Forest | 场地魔法 | `.nothing` |  | `.stats { races := [.insect, .beast, .plant, .beastWarrior] } 200 0 200 0` |  |  |  |
| 机动要塞 极强音 | Fortissimo the Mobile Fortress | 场地魔法 | `.nothing` |  |  |  |  |  |
| 要塞鲸的誓言 | Fortress Whale's Oath | 仪式魔法 | `.ritual { name := some "要塞鲸" } false` |  |  |  |  |  |
| 化石调查 | Fossil Dig | 通常魔法 | `.search { races := [.dinosaur], maxLevel := 6 } false false` |  |  |  |  |  |
| 风魔手里剑 | Fuhma Shuriken | 装备魔法 | `.attach { series := some "Ninja" }` |  | `.stats {} 700 0 0 0` |  |  |  |
| 契约履行 | Fulfillment of the Contract | 装备魔法 | `.reborn true { how := some .ritual }` | `.payLP 800` |  |  |  |  |
| 重炼装融合 | Fullmetalfoes Fusion | 速攻魔法 | `.fusion { series := some "Metalfoes" } true` |  |  |  |  |  |
| 融合再生机构 | Fusion Recycling Plant | 场地魔法 | `.nothing` |  |  |  |  |  |
| 我我我学园的紧急联络网 | Gagaga Academy Emergency Network | 通常魔法 | `.summonCard .deck { series := some "Gagaga" } none` |  |  | 是 | 只有对方场上有怪兽 | 不能特殊召唤（除了超量召唤、这张卡的效果以外） |
| 我我我电击 | Gagagabolt | 通常魔法 | `.destroyCard {}` |  |  |  | 自己场上有「Gagaga」怪兽 |  |
| 我我我抽卡 | Gagagadraw | 通常魔法 | `.draw 2` | `.banishGY 3 { series := some "Gagaga" }` |  |  |  |  |
| 我我我组队 | Gagagatag | 通常魔法 | `.raise { f := { series := some "Gagaga" }, n := 500, per := some { f := some { series := some "Gagaga" }, mine := true, faceUp := true, need := false }, need := true }` |  |  | 是 |  |  |
| 大地力量 | Gaia Power | 场地魔法 | `.nothing` |  | `.stats { attrs := [.earth] } 500 0 0 400` |  |  |  |
| 银河旋风 | Galaxy Cyclone | 通常魔法 | `.destroyCard { monsters := false, faceUp := false }` |  |  |  |  |  |
| 银河远征 | Galaxy Expedition | 通常魔法 | `.summonCard .deck { series := some "Photon", orSeries := some "Galaxy", minLevel := 5 } (some .defense)` |  |  | 是 | 自己场上有5 星以上的「Photon」「Galaxy」怪兽 |  |
| 银河风暴 | Galaxy Storm | 速攻魔法 | `.destroyMonster { type := some .xyz, noMats := true }` |  |  |  |  |  |
| 银河波动 | Galaxy Wave | 永续魔法 | `.nothing` |  |  |  |  |  |
| 伽玛剑的誓言 | Garma Sword Oath | 仪式魔法 | `.ritual { name := some "伽玛剑" } false` |  |  |  |  |  |
| 二重电光 | Gemini Spark | 速攻魔法 | `.destroyCard {} false 1` | `.tribute 1 { type := some .gemini, minLevel := 4, maxLevel := 4 }` |  |  |  |  |
| 世代之力 | Generation Force | 通常魔法 | `.search { series := some "Xyz", sort := .any } false false` |  |  |  | 自己场上有超量怪兽 |  |
| 继承之力 | Gift of the Martyr | 通常魔法 | `.pump { f := { side := some .mine }, n := 0 }` | `.tribute 1 { faceDown := true } true true` |  |  |  |  |
| 剑斗训练所 | Gladiator Proving Ground | 通常魔法 | `.search { series := some "Gladiator Beast", maxLevel := 4 } false false` |  |  |  |  |  |
| 剑斗调教 | Gladiator Taming | 速攻魔法 | `.repos false true { atk := true, dfn := true }`<br>或 `.control { series := some "Gladiator Beast" } { full := true }` |  |  |  | 场上有「Gladiator Beast」怪兽 |  |
| 哥布林杂耍艺人 | Goblin Circus | 永续魔法 | `.nothing` |  |  |  |  |  |
| 哥布林的秘药 | Goblin's Secret Remedy | 通常魔法 | `.gainLP 600` |  |  |  |  |  |
| 黄金色的竹光 | Golden Bamboo Sword | 通常魔法 | `.draw 2` |  |  |  | 自己场上有「Bamboo Sword」装备魔法卡 |  |
| 天使的施舍 | Graceful Charity | 通常魔法 | `.drawDiscard 3 2` |  |  |  |  |  |
| 掘墓的食尸鬼 | Gravedigger Ghoul | 通常魔法 | `.banishGraves {} 2` |  |  |  |  |  |
| 狮鹫的羽毛扫 | Gryphon's Feather Duster | 通常魔法 | `.sweep { opp := false, gain := 500 }` |  |  |  |  |  |
| 突风之扇 | Gust Fan | 装备魔法 | `.attach { attrs := [.wind] }` |  | `.stats {} 400 0 0 200` |  |  |  |
| 半封 | Half Shut | 速攻魔法 | `.setStat { who := (.one {}), val := .half, ward := some { battle := true } }` |  |  |  |  |  |
| 汉堡的食谱 | Hamburger Recipe | 仪式魔法 | `.ritual { name := some "饥饿的汉堡" } false` |  |  |  |  |  |
| 槌击 | Hammer Shot | 通常魔法 | `.destroyTop { mine := true, atkPos := true }` |  |  |  |  |  |
| 手札断杀 | Hand Destruction | 速攻魔法 | `.deal { lose := 2, discard := false, last := 2, turn := true }` |  |  |  |  |  |
| 波动共鸣 | Harmonic Waves | 通常魔法 | `.setStat { who := (.one { minLevel := 1 }), val := .same, atk := false, lv := some (.op (.to 4)), lvMoves := true }` |  |  |  |  |  |
| 鹰身女妖的羽毛扫 | Harpie's Feather Duster | 通常魔法 | `.destroySpellTraps false true` |  |  |  |  |  |
| 凡人的意志 | Heart of the Underdog | 永续魔法 | `.nothing` |  |  |  |  |  |
| 大风暴 | Heavy Storm | 通常魔法 | `.destroySpellTraps true true` |  |  |  |  |  |
| 苏生纹章 | Heraldry Reborn | 通常魔法 | `.reborn true { series := some "Heraldic Beast" }` |  |  |  |  |  |
| 金刚真力 | Herculean Power | 永续魔法 | `.nothing` |  |  |  |  |  |
| 光之继承 | Heritage of the Light | 永续魔法 | `.nothing` |  |  |  |  |  |
| 英雄之心 | Hero Heart | 通常魔法 | `.setStat { who := (.one { side := some .mine, series := some "Elemental HERO" }), val := .half, twice := true }` |  |  |  |  |  |
| 英豪机会 | Heroic Chance | 通常魔法 | `.setStat { who := (.one { side := some .mine, series := some "Heroic" }), val := .double, noDirect := true }` |  |  | 是 |  |  |
| 局部性飓风 | Hey, Trunade! | 通常魔法 | `.bounceSets true true` |  |  |  |  |  |
| 召集之圣刻印 | Hieratic Seal of Convocation | 通常魔法 | `.search { series := some "Hieratic" } false false` |  |  |  |  |  |
| 超力之圣刻印 | Hieratic Seal of Supremacy | 通常魔法 | `.summonCard .hand { series := some "Hieratic" } none` |  |  |  |  |  |
| 火球 | Hinotama | 通常魔法 | `.damage 500 0` |  |  |  |  |  |
| 侵略的泛发感染 | Infestation Pandemic | 速攻魔法 | `.raise { f := { series := some "lswarm" }, n := 0, need := true, immune := some { kinds := [.spell, .trap] } }` |  |  |  |  |  |
| 附火器的机甲铠 | Insect Armor with Laser Cannon | 装备魔法 | `.attach { races := [.insect] }` |  | `.stats {} 700 0 0 0` |  |  |  |
| 除虫网 | Insect Barrier | 永续魔法 | `.nothing` |  | `.noAttack { races := [.insect], side := some .opp }` |  |  |  |
| 检阅 | Inspection | 永续魔法 | `.nothing` |  |  |  |  |  |
| 简易融合 | Instant Fusion | 通常魔法 | `.fromExtra { maxLevel := 5 } true .noAttack` | `.payLP 1000` |  | 是 |  |  |
| 觉醒 | Invigoration | 装备魔法 | `.attach { attrs := [.earth] }` |  | `.stats {} 400 0 0 200` |  |  |  |
| 钢铁呼唤 | Iron Call | 通常魔法 | `.reborn true { races := [.machine], maxLevel := 4 } (neg := true)` |  |  |  | 自己场上有机械族怪兽 |  |
| 标枪甲虫的契约 | Javelin Beetle Pact | 仪式魔法 | `.ritual { name := some "标枪甲虫" } false` |  |  |  |  |  |
| 废料箱 | Junk Box | 通常魔法 | `.reborn true { series := some "Morphtronic", maxLevel := 4 }` |  |  |  |  |  |
| 废品傀儡 | Junk Puppet | 通常魔法 | `.reborn true { series := some "Gimmick Puppet" }` |  |  | 是 |  |  |
| 侏罗纪世界 | Jurassic World | 场地魔法 | `.nothing` |  | `.stats { races := [.dinosaur] } 300 0 300 0` |  |  |  |
| 地龟的光藓 | Landoise's Luminous Moss | 通常魔法 | `.gag false true { monsters := true }` |  |  |  | 自己场上有「Naturia」怪兽 |  |
| 镭射炮机甲铠 | Laser Cannon Armor | 装备魔法 | `.attach { races := [.insect] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 魔女狩猎 | Last Day of Witch | 通常魔法 | `.destroyMonsters true true { races := [.spellcaster] }` |  |  |  |  |  |
| 传说之剑 | Legendary Sword | 装备魔法 | `.attach { races := [.warrior] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 狮面草的鬃毛 | Leodrake's Mane | 通常魔法 | `.setStat { who := (.one { side := some .mine, series := some "Naturia" }), val := (.const 3000), negate := true }` |  |  |  |  |  |
| 救援光 | Light of Redemption | 通常魔法 | `.recover { attrs := [.light] } .banished` | `.payLP 800` |  |  |  |  |
| 闪电风暴 | Lightning Storm | 通常魔法 | `.massRemoval true false`<br>或 `.destroySpellTraps false true` |  |  | 是 | 自己场上没有表侧表示的卡 |  |
| 闪电旋涡 | Lightning Vortex | 通常魔法 | `.destroyMonsters false true {}` | `.discard 1` |  |  |  |  |
| 限制解除 | Limiter Removal | 速攻魔法 | `.setStat { who := (.all true false { races := [.machine] } true), val := .double }` |  |  |  |  |  |
| 光芒冲击 | Luminous Spark | 场地魔法 | `.nothing` |  | `.stats { attrs := [.light] } 500 0 0 400` |  |  |  |
| 月华香 | Luna Light Perfume | 通常魔法 | `.reborn true { series := some "Lunalight" }` |  |  |  |  |  |
| 机械改造工厂 | Machine Conversion Factory | 装备魔法 | `.attach { races := [.machine] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 魔导师之力 | Mage Power | 装备魔法 | `.attach {}` |  | `.per { f := { sort := .any }, n := 500, mySpellTraps := true, dfn := true, faceDown := true }` |  |  |  |
| 魔术咒文书 | Magic Formula | 装备魔法 | `.attach { names := ["黑魔术师", "黑魔术少女"] }` |  | `.stats {} 700 0 0 0` |  |  |  |
| 魔法花盆 | Magic Planter | 通常魔法 | `.draw 2` | `.sendST 1 { sort := .trap (some .continuous) } true` |  |  |  |  |
| 魔弹-交叉统治者 | Magical Musket - Cross-Domination | 速攻魔法 | `.setStat { who := (.one {}), val := (.const 0), dfn := true, negate := true }` |  |  | 是 | 自己场上有「Magical Musket」怪兽 |  |
| 魔法石采掘 | Magical Stone Excavation | 通常魔法 | `.recover { sort := .spell none }` | `.discard 2` |  |  |  |  |
| 磁力召唤圆 LV2 | Magnet Circle LV2 | 通常魔法 | `.summonCard .hand { races := [.machine], maxLevel := 2 } none` |  |  |  |  |  |
| 威风妖怪旋风 | Majespecter Cyclone | 速攻魔法 | `.destroyMonster { side := some .opp, faceDown := true }` | `.tribute 1 { attrs := [.wind], races := [.spellcaster], faceDown := true }` |  |  |  |  |
| 威风阵·飞马 | Majesty's Pegasus | 场地魔法 | `.nothing` |  | `.stats { series := some "Majespecter" } 300 0 300 0` |  |  |  |
| 邪气退散 | Malice Dispersion | 速攻魔法 | `.sweep { faceDown := false, f := { sort := .trap (some .continuous) } }` | `.discard 1` |  |  |  |  |
| 最后的进军 | March Towards Ragnarok | 速攻魔法 | `.pump { f := { series := some "Aesir", side := some .mine }, n := 0, negate := true, immune := some { kinds := [.spell, .trap] } }` |  |  |  |  |  |
| 咒魂之假面 | Mask of the Accursed | 装备魔法 | `.attach {}` |  | `.noAttack {}` |  |  |  |
| 质量加速器 | Mass Driver | 永续魔法 | `.nothing` |  |  |  |  |  |
| 斩机方程式 | Mathmech Equation | 通常魔法 | `.reborn true { series := some "Mathmech" }`，接着处理 `{ did := .landed, next := .fx (.pump { n := 1000 }) .landed }` |  |  | 是 |  |  |
| 冰结界的纹章 | Medallion of the Ice Barrier | 通常魔法 | `.search { series := some "Ice Barrier" } false false` |  |  |  |  |  |
| 童话动物的追逐游戏 | Melffy Tag | 速攻魔法 | `.reborn true { series := some "Melffy" }` |  |  | 是 |  |  |
| 和平使者 | Messenger of Peace | 永续魔法 | `.nothing` |  | `.noAttack { minAtk := 1500 }` |  |  |  |
| 死亡流星 | Meteor of Destruction | 通常魔法 | `.damage 1000 0` |  |  |  | 对方基本分比 3000 多 |  |
| 精神操作 | Mind Control | 通常魔法 | `.control { faceDown := true } { how := .bound }` |  |  |  |  |  |
| 雾状躯体 | Mist Body | 装备魔法 | `.attach {}` |  | `.battleProof` |  |  |  |
| 燃烧熔岩 | Molten Destruction | 场地魔法 | `.nothing` |  | `.stats { attrs := [.fire] } 500 0 0 400` |  |  |  |
| 死者苏生 | Monster Reborn | 通常魔法 | `.reborn false` |  |  |  |  |  |
| 死者转生 | Monster Reincarnation | 通常魔法 | `.recover {}` | `.discard 1` |  |  |  |  |
| 山 | Mountain | 场地魔法 | `.nothing` |  | `.stats { races := [.dragon, .wingedBeast, .thunder] } 200 0 200 0` |  |  |  |
| 魔钟洞 | Mystic Mine | 场地魔法 | `.nothing` |  | `.gag .more { monsters := true }`<br>`.moreNoAttack` |  |  |  |
| 暗黑地带 | Mystic Plasma Zone | 场地魔法 | `.nothing` |  | `.stats { attrs := [.dark] } 500 0 0 400` |  |  |  |
| 魔性之月 | Mystical Moon | 装备魔法 | `.attach { races := [.beastWarrior] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 旋风 | Mystical Space Typhoon | 速攻魔法 | `.removeSpellTrap false` |  |  |  |  |  |
| 夜摄 | Night Beam | 通常魔法 | `.destroyCard { monsters := false, side := some .opp, faceUp := false }`（作为对象的卡不能对应发动） |  |  |  |  |  |
| 绝对魔法禁止区域 | Non-Spellcasting Area | 永续魔法 | `.nothing` |  | `.exempt { plain := true, immune := { kinds := [.spell] } }` |  |  |  |
| 法理的祈祷 | Novox's Prayer | 仪式魔法 | `.ritual { name := some "法理守护者" } false` |  |  |  |  |  |
| O-超越灵魂 | O - Oversoul | 通常魔法 | `.reborn true { series := some "Elemental HERO", normal := true }` |  |  |  |  |  |
| 再生之海 | Ocean of Regeneration | 永续魔法 | `.nothing` |  |  |  |  |  |
| 给死者的供物 | Offerings to the Doomed | 速攻魔法 | `.destroyCard { spellTraps := false, faceDown := false }` |  |  |  |  |  |
| 扰乱三角飓风！！ | Ojama Delta Hurricane!! | 通常魔法 | `.sweep { mine := false, monsters := true }` |  |  |  | 自己场上有「扰乱·绿」和「扰乱·黄」和「扰乱·黑」 |  |
| 动态密码 | One-Time Passcode | 通常魔法 | `.tokens { name := "安全令牌衍生物", level := 4, atk := 2000, dfn := 2000, race := .cyberse, attr := .light } 1` |  |  | 是 |  |  |
| 炎王的急袭 | Onslaught of the Fire Kings | 通常魔法 | `.summonCard { fromDeck := true, negate := true } { attrs := [.fire], races := [.beast, .beastWarrior, .wingedBeast] } none` |  |  | 是 | 只有对方场上有怪兽 |  |
| 昼夜的大火灾 | Ookazi | 通常魔法 | `.damage 800 0` |  |  |  |  |  |
| 光学迷彩铠甲 | Opti-Camouflage Armor | 装备魔法 | `.attach { minLevel := 1, maxLevel := 1 }` |  | `.direct` |  |  |  |
| 异界空间-A地带 | Otherworld - The "A" Zone | 场地魔法 | `.nothing` |  | `.clash { f := { side := some .opp }, foe := some { series := some "Alien", side := some .mine, faceDown := true }, atkDown := 300, defDown := 300 }` |  |  |  |
| 所有者的刻印 | Owner's Seal | 通常魔法 | `.returnAll` |  |  |  |  |  |
| 强制切断 | Packet Swap | 通常魔法 | `.swap { notType := some .link } { type := some .link }` |  |  | 是 |  |  |
| 苦涩的决断 | Painful Decision | 通常魔法 | `.more (.dupe { maxLevel := 4, normal := true })` |  |  | 是 |  |  |
| 平行龙卷 | Parallel Twister | 通常魔法 | `.destroyCard {}` | `.sendST 1 { sort := .spellTrap }` |  |  |  |  |
| 麻药 | Paralyzing Potion | 装备魔法 | `.attach { notRaces := [.machine] }` |  | `.noAttack {}` |  |  |  |
| 守护神之矛 | Phalanx Pike | 装备魔法 | `.attach {}` |  | `.flux { atkUp := 900, per := some { f := { sort := .any }, myGrave := true, oppGrave := true, sameName := true } }` |  |  |  |
| 光子引导 | Photon Lead | 速攻魔法 | `.summonCard .hand { attrs := [.light], maxLevel := 4 } (some .attack)` |  |  |  |  |  |
| 极弱音 | Pianissimo | 速攻魔法 | `.setStat { who := (.one { side := some .mine }), val := (.origTo 100), ward := some { battle := true, destroy := true }, fresh := true }` |  |  |  |  |  |
| 一点着地 | Pinpoint Landing | 永续魔法 | `.nothing` |  |  |  |  |  |
| 提斯蒂娜的嬉戏 | Play of the Tistina | 速攻魔法 | `.summonCard .handOrGrave { series := some "Tistina" } (some .defense)` |  |  | 是 |  |  |
| 剧毒链 | Poison Chain | 永续魔法 | `.nothing` |  |  |  |  |  |
| 猛毒之牙 | Poison Fangs | 永续魔法 | `.nothing` |  |  |  |  |  |
| 隐居者的猛毒药 | Poison of the Old Man | 速攻魔法 | `.gainLP 1200`<br>或 `.damage 800 0` |  |  |  |  |  |
| 融合 | Polymerization | 通常魔法 | `.fusion {} true` |  |  |  |  |  |
| 强欲而贪欲之壶 | Pot of Desires | 通常魔法 | `.draw 2` | `.banishTop 10 12` |  | 是 |  |  |
| 强欲之壶 | Pot of Greed | 通常魔法 | `.draw 2` |  |  |  |  |  |
| 金满之壶 | Pot of Riches | 通常魔法 | `.refill` |  |  | 是 |  | 不能特殊召唤（除了灵摆召唤以外） |
| 力量结合 | Power Bond | 通常魔法 | `.fusion { races := [.machine] } true`，接着处理 `{ did := .landed, next := .boost }` |  |  |  |  |  |
| 波塞冬之力 | Power of Kaishin | 装备魔法 | `.attach { races := [.aqua] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 冥界的宝札 | Precious Cards from Beyond | 永续魔法 | `.nothing` |  |  |  |  |  |
| 过早的埋葬 | Premature Burial | 装备魔法 | `.reborn true` | `.payLP 800` |  |  |  |  |
| 弱者的意志 | Pride of the Weak | 永续魔法 | `.nothing` |  |  |  |  |  |
| 最古式念导 | Psychokinesis | 通常魔法 | `.destroyCard {}`，接着处理 `{ did := .gone, next := .fx (.damage 0 1000) }` |  |  |  | 自己场上有念动力族怪兽 |  |
| 检疫 | Quarantine | 永续魔法 | `.nothing` |  |  |  |  |  |
| 速攻旋转 | Quick Launch | 速攻魔法 | `.summonCard { fromDeck := true, limit := .noAttack } { series := some "Rokket" } none` |  |  |  |  |  |
| 狂植物的泛滥 | Raging Mad Plants | 速攻魔法 | `.raise { f := { races := [.plant] }, n := 300, per := some { myGrave := some { races := [.plant] } }, need := true }` |  |  |  |  |  |
| 雷击 | Raigeki | 通常魔法 | `.destroyMonsters false true` |  |  |  |  |  |
| 雷鸣 | Raimei | 通常魔法 | `.damage 300 0` |  |  |  |  |  |
| 虹之桥梁 | Rainbow Bridge | 通常魔法 | `.search { series := some "Crystal", sort := .spellTrap } false false` |  |  |  |  |  |
| 体温上升 | Raise Body Heat | 装备魔法 | `.attach { races := [.dinosaur] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 再融合 | Re-Fusion | 装备魔法 | `.reborn true { how := some .fusion }` | `.payLP 800` |  |  |  |  |
| 简素融合 | Ready Fusion | 通常魔法 | `.fromExtra { maxLevel := 6, only := some .plain } true .noAttack` | `.payLP 1000` |  | 是 |  |  |
| 死神的大镰-断魂 | Reaper Scythe - Dreadscythe | 装备魔法 | `.attach { names := ["守护者·戴思塞斯"] }` |  | `.per { f := {}, n := 500, myGrave := true, oppGrave := true }` |  |  |  |
| 再生 | Recycle | 永续魔法 | `.nothing` |  |  |  |  |  |
| 红色药剂 | Red Medicine | 通常魔法 | `.gainLP 500` |  |  |  |  |  |
| 增援 | Reinforcement of the Army | 通常魔法 | `.search { races := [.warrior], maxLevel := 4 } false false` |  |  |  |  |  |
| 增援部队 | Reinforcement of the Army's Troops | 永续魔法 | `.nothing` |  |  |  |  |  |
| 呼唤共鸣者 | Resonator Call | 通常魔法 | `.search { series := some "Resonator" } false false` |  |  |  |  |  |
| 指挥共鸣者 | Resonator Command | 速攻魔法 | `.search { races := [.fiend], maxLevel := 4 } false false` | `.discard 1 { series := some "Resonator" }` |  | 是 |  |  |
| 革命 | Restructer Revolution | 通常魔法 | `.tally 200 { oppHand := true }` |  |  |  |  |  |
| 查克拉的复活 | Resurrection of Chakra | 仪式魔法 | `.ritual { name := some "查克拉" } false` |  |  |  |  |  |
| 骷髅骑手的复活 | Revival of Dokurorider | 仪式魔法 | `.ritual { name := some "骷髅骑手" } false` |  |  |  |  |  |
| 沙漠风暴 | Rising Air Current | 场地魔法 | `.nothing` |  | `.stats { attrs := [.wind] } 500 0 0 400` |  |  |  |
| 限定解除 | Ritual Foregone | 通常魔法 | `.summonCard { fromHand := true, limit := .noAttack, ritual := true } { how := some .ritual } none` | `.payLP 1000` |  | 是 |  |  |
| 机巧大暴走 | Runaway Karakuri | 速攻魔法 | `.pump { f := { series := some "Karakuri" }, n := 1000, negate := true }` |  |  |  |  |  |
| 突进 | Rush Recklessly | 速攻魔法 | `.pump { n := 700 }` |  |  |  |  |  |
| 治安战警队对决 | S-Force Showdown | 速攻魔法 | `.summonCard .hand { series := some "S-Force" } (some .defense)`<br>或 `.recover { series := some "S-Force" }` |  |  | 是 |  |  |
| 剑窖 | Saber Vault | 场地魔法 | `.nothing` |  | `.flux { f := { series := some "X-Saber" }, atkUp := 100, per := some { f := {}, me := true, sum := some .level } }`<br>`.flux { f := { series := some "X-Saber" }, defDown := 100, per := some { f := {}, me := true, sum := some .level } }` |  |  |  |
| 飞龙炎 | Salamandra | 装备魔法 | `.attach { attrs := [.fire] }` |  | `.stats {} 700 0 0 0` |  |  |  |
| 异次元的古战场-死域海 | Sargasso the D.D. Battlefield | 场地魔法 | `.nothing` |  |  |  |  |  |
| 替罪羊 | Scapegoat | 速攻魔法 | `.tokens { name := "羊衍生物", level := 1, atk := 0, dfn := 0, race := .beast, attr := .earth, noTribute := true } 4` |  |  |  |  | 不能特殊召唤（除了这张卡的效果以外）、不能召唤·反转召唤（可以盖放） |
| 深红狱防术 | Scarlet Security | 通常魔法 | `.destroySpellTraps false true` |  |  |  | 自己场上有「红莲魔龙」 |  |
| 六武众的影忍术 | Secret Skills of the Six Samurai | 速攻魔法 | `.reborn true { series := some "Six Samurai" } (pile := .banished)` | `.tribute 1 { faceDown := true } false true` |  | 是 |  |  |
| 魔法族之里 | Secret Village of the Spellcasters | 场地魔法 | `.nothing` |  | `.gag (.only { races := [.spellcaster] }) { spells := true }` |  |  |  |
| 假种子 | Seed of Deception | 速攻魔法 | `.summonCard .hand { races := [.plant], maxLevel := 2 } none` |  |  |  |  |  |
| 即神佛 | Self-Mummification | 速攻魔法 | `.sendMonster { f := { side := some .mine, faceDown := true }, still := true }` |  |  |  |  |  |
| 右手持盾左手持剑 | Shield & Sword | 通常魔法 | `.setStat { who := (.all true true {} true), val := .swapOrig, dfn := true }` |  |  |  |  |  |
| 盾碎 | Shield Crush | 通常魔法 | `.destroyMonster { faceDown := true, defense := some true }` |  |  |  |  |  |
| 紫炎的霞城 | Shien's Castle of Mist | 场地魔法 | `.nothing` |  | `.clash { role := some true, foe := some { series := some "Six Samurai", faceDown := true }, atkDown := 500 }` |  |  |  |
| 紫炎的狼烟 | Shien's Smoke Signal | 通常魔法 | `.search { series := some "Six Samurai", maxLevel := 3 } false false` |  |  |  |  |  |
| 紫炎的间者 | Shien's Spy | 通常魔法 | `.control {} { how := .give }` |  |  |  |  |  |
| 光之城 | Shine Palace | 装备魔法 | `.attach { attrs := [.light] }` |  | `.stats {} 700 0 0 0` |  |  |  |
| 流星之弓-烨焰 | Shooting Star Bow - Ceal | 装备魔法 | `.attach {}` |  | `.stats {} 0 1000 0 0`<br>`.direct` |  |  |  |
| 漏电 | Short Circuit | 通常魔法 | `.sweep { mine := false, monsters := true }` |  |  |  | 自己场上有「Batteryman」怪兽 3 只以上 |  |
| 收缩 | Shrink | 速攻魔法 | `.setStat { who := (.one {}), val := .halfOrig }` |  |  |  |  |  |
| 沉默的死者 | Silent Doom | 通常魔法 | `.reborn true { normal := true } true (lim := .noAttack)` |  |  |  |  |  |
| 银之弓矢 | Silver Bow and Arrow | 装备魔法 | `.attach { races := [.fairy] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 银龙的轰咆 | Silver's Cry | 速攻魔法 | `.reborn true { races := [.dragon], normal := true }` |  |  | 是 |  |  |
| 摩天楼 | Skyscraper | 场地魔法 | `.nothing` |  | `.clash { f := { series := some "Elemental HERO" }, role := some true, weaker := true, atkUp := 1000 }` |  |  |  |
| 地碎 | Smashing Ground | 通常魔法 | `.destroyTop { dfn := true }` |  |  |  |  |  |
| 笑容世界 | Smile World | 通常魔法 | `.raise { mine := true, opp := true, n := 100, per := some { mine := true, opp := true, need := false }, need := true }` |  |  |  |  |  |
| 强夺 | Snatch Steal | 装备魔法 | `.attach { side := some .opp } true` |  |  |  |  |  |
| 草原 | Sogen | 场地魔法 | `.nothing` |  | `.stats { races := [.warrior, .beastWarrior] } 200 0 200 0` |  |  |  |
| 太阳交换 | Solar Recharge | 通常魔法 | `.draw 2`，接着处理 `{ did := .drew, wait := true, next := .fx (.mill 2 0), deck := 4 }` | `.discard 1 { series := some "Lightsworn" }` |  |  |  |  |
| 一族的团结 | Solidarity | 永续魔法 | `.nothing` |  | `.flux { f := { side := some .mine }, atkUp := 800, whens := [.kin], fixed := true }` |  |  |  |
| 破邪之魔法壁 | Sorcerous Spell Wall | 场地魔法 | `.nothing` |  | `.flux { f := { side := some .mine }, atkUp := 300, whens := [.turn true], fixed := true }`<br>`.flux { f := { side := some .mine }, defUp := 300, whens := [.turn false], fixed := true }` |  |  |  |
| 魂之解放 | Soul Release | 通常魔法 | `.banishGraves { sort := .any } 5 true` |  |  |  |  |  |
| 灵魂捕获者 | Soul Taker | 通常魔法 | `.destroyCard { spellTraps := false, side := some .opp, faceDown := false }`，接着处理 `{ did := .gone, wait := true, next := .fx (.gainLP 1000) .none true }` |  |  |  |  |  |
| 天使的鲜血 | Soul of the Pure | 通常魔法 | `.gainLP 800` |  |  |  |  |  |
| 火星 | Sparks | 通常魔法 | `.damage 200 0` |  |  |  |  |  |
| 疾行再生 | Speed Recovery | 通常魔法 | `.reborn true { series := some "Speedroid" }` |  |  |  |  |  |
| 疾行机人刮刮乐 | Speedroid Scratch | 通常魔法 | `.search { series := some "Speedroid" } false false` | `.discard 1 { series := some "Speedroid", sort := .any }` |  | 是 |  |  |
| 魔法再生 | Spell Reproduction | 通常魔法 | `.recover { sort := .spell none }` | `.discard 2 { sort := .spell none }` |  |  |  |  |
| 奥义之魔导书 | Spellbook of Secrets | 通常魔法 | `.search { series := some "Spellbook", sort := .any, except := ["奥义之魔导书"] } false false` |  |  | 是 |  |  |
| 律法之魔导书 | Spellbook of Wisdom | 速攻魔法 | `.pump { f := { races := [.spellcaster] }, n := 0, immune := some { kinds := [.spell] } }`<br>或 `.pump { f := { races := [.spellcaster] }, n := 0, immune := some { kinds := [.trap] } }` |  |  |  |  |  |
| 灵子纠缠 | Spiritual Entanglement | 通常魔法 | `.destroyCard { spellTraps := false, side := some .opp, faceDown := false } true` |  |  | 是 |  |  |
| 精灵的祝福 | Sprite's Blessing | 仪式魔法 | `.ritual { attrs := [.light] } true` |  |  |  |  |  |
| 粉碎践踏 | Stamping Destruction | 通常魔法 | `.removeSpellTrap false`，接着处理 `{ did := .gone, next := .burn 500 }` |  |  |  | 自己场上有龙族怪兽 |  |
| 钢甲壳 | Steel Shell | 装备魔法 | `.attach { attrs := [.water] }` |  | `.stats {} 400 0 0 200` |  |  |  |
| 兴奋剂 | Stim-Pack | 装备魔法 | `.attach {}` |  | `.stats {} 700 0 0 0` |  |  |  |
| 『守备』封禁 | Stop Defense | 通常魔法 | `.toAttack` |  |  |  |  |  |
| 迷途的羔羊 | Stray Lambs | 通常魔法 | `.tokens { name := "羔羊衍生物", level := 1, atk := 0, dfn := 0, race := .beast, attr := .earth } 2` |  |  |  |  | 不能特殊召唤（除了这张卡的效果以外）、不能召唤·反转召唤（可以盖放） |
| 召唤师的技艺 | Summoner's Art | 通常魔法 | `.search { minLevel := 5, normal := true } false false` |  |  |  |  |  |
| 补给部队 | Supply Squad | 永续魔法 | `.nothing` |  |  |  |  |  |
| 浮上 | Surface | 通常魔法 | `.reborn true { races := [.fish, .seaSerpent, .aqua], maxLevel := 3 } true` |  |  |  |  |  |
| 缝合苏生 | Suture Rebirth | 通常魔法 | `.reborn true { series := some "Fluffal", orSeries := some "Frightfur" } (neg := true)` |  |  | 是 |  |  |
| 回忆的秋千 | Swing of Memories | 通常魔法 | `.reborn true { normal := true }` |  |  |  |  |  |
| 暗之破神剑 | Sword of Dark Destruction | 装备魔法 | `.attach { attrs := [.dark] }` |  | `.stats {} 400 0 0 200` |  |  |  |
| 精神同调波 | Synch Blast Wave | 通常魔法 | `.destroyMonster { side := some .opp, faceDown := true }` |  |  |  | 自己场上有同调怪兽 |  |
| 共有精神世界 | Synch Realm | 永续魔法 | `.nothing` |  |  |  |  |  |
| 同调控制 | Synchro Control | 速攻魔法 | `.control { type := some .synchro }` | `.payLP 1000` |  |  | 自己场上和墓地没有同调怪兽 |  |
| 同调贪欲 | Synchro Creed | 通常魔法 | `.draw 1`，接着处理 `{ did := .drew, wait := true, next := .pick (.more (.mayDraw 1)) true, ifs := [{ filter := { how := some .synchro }, count := 3, both := true }] }` |  |  | 是 | 场上有同调怪兽 |  |
| TGX300 | TGX300 | 永续魔法 | `.nothing` |  | `.flux { f := { side := some .mine }, atkUp := 300, per := some { f := { series := some "T.G." }, myField := true } }` |  |  |  |
| 物体显形 | Teleport | 永续魔法 | `.nothing` |  |  |  |  |  |
| 星球改造 | Terraforming | 通常魔法 | `.search { sort := .spell (some .field) } false false` |  |  |  |  |  |
| 联合军 | The A. Forces | 永续魔法 | `.nothing` |  | `.flux { f := { races := [.warrior], side := some .mine }, atkUp := 200, per := some { f := { races := [.warrior, .spellcaster] }, myField := true } }` |  |  |  |
| 终结之始 | The Beginning of the End | 通常魔法 | `.draw 3` | `.banishGY 5 { attrs := [.dark] } 7` |  |  |  |  |
| 百兽大行进 | The Big March of Animals | 速攻魔法 | `.raise { f := { races := [.beast] }, n := 200, per := some { f := some { races := [.beast] }, mine := true, faceUp := true, need := false }, need := true }` |  |  |  |  |  |
| 战士生还 | The Warrior Returning Alive | 通常魔法 | `.recover { races := [.warrior] }` |  |  |  |  |  |
| 千把刀 | Thousand Knives | 通常魔法 | `.destroyMonster { side := some .opp, faceDown := true }` |  |  |  | 自己场上有「黑魔术师」 |  |
| 雷轰 | Thunder Crash | 通常魔法 | `.destroyMonsters true false { faceDown := true } 300` |  |  |  |  |  |
| 漏雷 | Thunder Short | 通常魔法 | `.tally 400 { opp := true }` |  |  |  |  |  |
| 时间推移 | Time Passage | 速攻魔法 | `.setStat { who := (.one { side := some .mine, series := some "Fortune Lady" }), val := .same, atk := false, lv := some (.op (.up 3)) }` |  |  |  |  |  |
| 卡通目录 | Toon Table of Contents | 通常魔法 | `.search { series := some "Toon", sort := .any } false false` |  |  |  |  |  |
| 抵价购物 | Trade-In | 通常魔法 | `.draw 2` | `.discard 1 { minLevel := 8, maxLevel := 8 }` |  |  |  |  |
| 身份转换 | Trading Places | 速攻魔法 | `.lp .swap` |  |  |  |  |  |
| 火炎地狱 | Tremendous Fire | 通常魔法 | `.damage 1000 500` |  |  |  |  |  |
| 牲祭人偶 | Tribute Doll | 通常魔法 | `.summonCard { fromHand := true, limit := .noAttack } { minLevel := 7, maxLevel := 7, only := some .summonable } none` | `.tribute 1 { faceDown := true }` |  |  |  |  |
| 对死者的供奉 | Tribute to The Doomed | 通常魔法 | `.destroyMonster { faceDown := true }` | `.discard 1` |  |  |  |  |
| 龟的誓言 | Turtle Oath | 仪式魔法 | `.ritual { name := some "蟹龟" } false` |  |  |  |  |  |
| 闪光之双剑-雷震 | Twin Swords of Flashing Light - Tryce | 装备魔法 | `.attach {}` | `.discard 1` | `.stats {} 0 500 0 0`<br>`.twice` |  |  |  |
| 双龙卷 | Twin Twisters | 速攻魔法 | `.destroyCards [{ monsters := false }, { monsters := false }] true` | `.discard 1` |  |  |  |  |
| 龙卷 | Twister | 速攻魔法 | `.destroyCard { monsters := false, faceDown := false }` | `.payLP 500` |  |  |  |  |
| 二人小组战斗 | Two-Man Cell Battle | 永续魔法 | `.nothing` |  |  |  |  |  |
| 超进化药 | Ultra Evolution Pill | 通常魔法 | `.summonCard .hand { races := [.dinosaur] } none` | `.tribute 1 { races := [.reptile], faceDown := true }` |  |  |  |  |
| 海 | Umi | 场地魔法 | `.nothing` |  | `.stats { races := [.fish, .seaSerpent, .thunder, .aqua] } 200 0 200 0`<br>`.stats { races := [.machine, .pyro] } 0 200 0 200` |  |  |  |
| 水世界 | Umiiruka | 场地魔法 | `.nothing` |  | `.stats { attrs := [.water] } 500 0 0 400` |  |  |  |
| 难以接受的结果 | Unacceptable Result | 速攻魔法 | `.summonCard .hand { series := some "Fortune Fairy" } none` |  |  |  | 自己场上有魔法师族怪兽 |  |
| 粗人预料 | Unexpected Dai | 通常魔法 | `.summonCard .deck { maxLevel := 4, normal := true } none` |  |  |  | 自己场上没有怪兽 |  |
| 团结之力 | United We Stand | 装备魔法 | `.attach {}` |  | `.per { f := {}, n := 800, myField := true, dfn := true }` |  |  |  |
| 力量解放 | Unleash Your Power! | 速攻魔法 | `.rouse` |  |  |  |  |  |
| 成金哥布林 | Upstart Goblin | 通常魔法 | `.draws 1 0 1000` |  |  |  |  |  |
| 神之居城-瓦尔哈拉 | Valhalla, Hall of the Fallen | 永续魔法 | `.nothing` |  |  |  |  |  |
| 漆黑之帐 | Veil of Darkness | 永续魔法 | `.nothing` |  |  |  |  |  |
| 怨灵的湿地带 | Vengeful Bog Spirit | 永续魔法 | `.nothing` |  | `.noAttack { fresh := true }` |  |  |  |
| 虚空之龙轮 | Vessel for the Dragon Cycle | 通常魔法 | `.dump { races := [.wyrm] }`，接着处理 `{ did := .picked, wait := true, next := .pick (.search { series := some "Tenyi" } false false) true .other, ifs := [{ filter := { only := some .plain } }] }` |  |  | 是 |  |  |
| 魔菌 | Vile Germs | 装备魔法 | `.attach { races := [.plant] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 紫水晶 | Violet Crystal | 装备魔法 | `.attach { races := [.zombie] }` |  | `.stats {} 300 0 300 0` |  |  |  |
| 大日素材 | Vylon Material | 装备魔法 | `.attach { series := some "Vylon" }` |  | `.stats {} 600 0 0 0` |  |  |  |
| 狮子的仪式 | War-Lion Ritual | 仪式魔法 | `.ritual { name := some "超级战狮" } false` |  |  |  |  |  |
| 战士抹杀 | Warrior Elimination | 通常魔法 | `.destroyMonsters true true { races := [.warrior] }` |  |  |  |  |  |
| 荒野 | Wasteland | 场地魔法 | `.nothing` |  | `.stats { races := [.dinosaur, .zombie, .rock] } 200 0 200 0` |  |  |  |
| 水障 | Water Hazard | 永续魔法 | `.nothing` |  |  |  |  |  |
| 电气治疗 | Wattcine | 永续魔法 | `.nothing` |  |  |  |  |  |
| 武器交换 | Weapon Change | 永续魔法 | `.nothing` |  |  |  |  |  |
| 湿地草原 | Wetlands | 场地魔法 | `.nothing` |  | `.stats { races := [.aqua], attrs := [.water], minLevel := 1, maxLevel := 2 } 1200 0 0 0` |  |  |  |
| 马骨的对价 | White Elephant's Gift | 通常魔法 | `.draw 2` | `.tribute 1 { noFx := true } false true` |  |  |  |  |
| 奇异三叶草 | Wonder Clover | 通常魔法 | `.pump { f := { side := some .mine }, n := 0, twice := true, solo := true }` | `.discard 1 { races := [.plant], minLevel := 4, maxLevel := 4 }` |  |  |  |  |
| 超量爆发 | Xyz Burst | 通常魔法 | `.sweep { mine := false, monsters := true, faceUp := false }` |  |  |  | 自己场上有6 阶以上的超量怪兽 |  |
| 暗 | Yami | 场地魔法 | `.nothing` |  | `.stats { races := [.fiend, .spellcaster] } 200 0 200 0`<br>`.stats { races := [.fairy] } 0 200 0 200` |  |  |  |
| 混沌护盾 | Yellow Luster Shield | 永续魔法 | `.nothing` |  | `.stats { side := some .mine } 0 0 300 0` |  |  |  |
| 杰拉的仪式 | Zera Ritual | 仪式魔法 | `.ritual { name := some "杰拉" } false` |  |  |  |  |  |

### 陷阱卡

| 卡名 | 英文名 | 种类 | 时点 | `Effect` | 代价 | 持续效果 | 1 回合 1 张 | 发动条件 | 发动的回合 |
|---|---|---|---|---|---|---|---|---|---|
| 深渊激流 | Abyss-strom | 通常陷阱 | 没有条件 | `.sweep { send := true }` | `.sendST 1 { name := some "海", sort := .spell none } true` |  |  |  |  |
| 魔救共振击 | Adamancipator Resonance | 反击陷阱 | 怪兽的效果发动时 | `.negateActivation false` |  |  |  | 自己场上有「Adamancipator」同调怪兽 |  |
| 海龙神的加护 | Aegis of the Ocean Dragon Lord | 通常陷阱 | 没有条件 | `.ward (.field { attrs := [.water], minLevel := 1, maxLevel := 3 }) [{ battle := true, destroy := true }]` |  |  |  |  |  |
| 融合体驱除装置 | Anti-Fusion Device | 通常陷阱 | 没有条件 | `.destroyMonster { type := some .fusion }` |  |  |  |  |  |
| 水之合唱 | Aqua Chorus | 永续陷阱 | 没有条件 | `.nothing` |  | `.flux { atkUp := 500, defUp := 500, whens := [.count { f := {}, myField := true, oppField := true, other := true, sameName := true } 1], fixed := true }` |  |  |  |
| 水物语-浦岛 | Aqua Story - Urashima | 通常陷阱 | 没有条件 | `.setStat { who := (.one {}), val := (.const 100), dfn := true, negate := true, immune := some { foe := true } }` |  |  |  | 自己墓地有「Aquaactress」怪兽 |  |
| 仪水镜的幻影术 | Aquamirror Illusion | 通常陷阱 | 没有条件 | `.summonCard { fromHand := true, limit := .noAttack, ritual := true } { series := some "Gishki", how := some .ritual } none` |  |  |  |  |  |
| 恶魔之技 | Archfiend's Ghastly Glitch | 通常陷阱 | 没有条件 | `.destroyCard {}`，接着处理 `{ did := .gone, wait := true, next := .pick (.dump { races := [.fiend] }) true }` |  |  |  | 自己场上有恶魔族怪兽 |  |
| 铠甲破坏 | Armor Break | 反击陷阱 | 装备魔法卡发动时 | `.negateActivation false` |  |  |  |  |  |
| 武器库盗贼 | Arsenal Robber | 通常陷阱 | 没有条件 | `.foeDump { sort := .spell (some .equip) } true` |  |  |  |  |  |
| 爆裂反击 | Assault Counter | 反击陷阱 | 魔法、陷阱卡、怪兽的效果发动时 | `.negateActivation false` |  |  |  | 自己场上有「/Assault Mode」怪兽 |  |
| 爆裂斩 | Assault Slash | 通常陷阱 | 没有条件 | `.destroyMonsters true true {}` |  |  |  | 自己场上有「/Assault Mode」怪兽 |  |
| 本阵强袭 | Assault on GHQ | 通常陷阱 | 没有条件 | `.destroyCard { spellTraps := false, side := some .mine }`，接着处理 `{ did := .gone, wait := true, next := .fx (.mill 0 2) }` |  |  |  |  |  |
| 星光体障壁 | Astral Barrier | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 战线复归 | Back to the Front | 通常陷阱 | 没有条件 | `.reborn true {} true` |  |  |  |  |  |
| 逆火 | Backfire | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 弩弓部队 | Ballista Squad | 通常陷阱 | 没有条件 | `.destroyCard { side := some .opp }` | `.tribute 1 { faceDown := true }` |  |  |  |  |
| 竹头木屑 | Bamboo Scrap | 通常陷阱 | 没有条件 | `.tokens { name := "植物衍生物", level := 1, atk := 800, dfn := 500, race := .plant, attr := .earth } 2 true` | `.tribute 1 { races := [.plant], faceDown := true }` |  |  |  |  |
| 斗争本能 | Battle Instinct | 通常陷阱 | 对方怪兽宣言直接攻击时 | `.summonCard .hand { races := [.beast], maxLevel := 4 } (some .attack)` |  |  |  | 自己场上没有怪兽 |  |
| 正统的血统 | Birthright | 永续陷阱 | 没有条件 | `.reborn true { normal := true }` |  |  |  |  |  |
| 升天之黑角笛 | Black Horn of Heaven | 反击陷阱 | 对方只把 1 只怪兽特殊召唤之际 | `.negateSummon {} .destroy` |  |  |  |  |  |
| 黑魔导幻像 | Black Illusion | 通常陷阱 | 没有条件 | `.raise { f := { attrs := [.dark], races := [.spellcaster] }, n := 0, need := true, minAtk := 2000, negate := true, ward := some { battle := true }, immune := some { foe := true } }` |  |  |  |  |  |
| 黑翼雷电 | Black Thunder | 通常陷阱 | 自己场上的 `{ series := some "Blackwing" }` 怪兽被战斗破坏送去墓地时 | `.tally 400 { opp := true, oppSpellTraps := true }` |  |  |  |  |  |
| 黑羽-反闪 | Blackwing - Backlash | 通常陷阱 | 对方怪兽宣言直接攻击时 | `.destroyMonsters false true` |  |  |  | 自己墓地有「Blackwing」怪兽 5 只以上 |  |
| 业炎防护罩 -火焰之力- | Blazing Mirror Force | 通常陷阱 | 对方怪兽宣言攻击时 | `.massRemoval true false 1 true` |  |  |  |  |  |
| 奈落的落穴 | Bottomless Trap Hole | 通常陷阱 | 对方召唤、反转召唤、特殊召唤攻击力 1500 以上的怪兽时 | `.destroySummoned 1500 true false` |  |  |  |  |  |
| 烙印之兽 | Branded Beast | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 小道里的牲祭 | Byroad Sacrifice | 通常陷阱 | 自己场上的怪兽被战斗破坏时 | `.summonCard .hand { name := some "电子食人魔" } none` |  |  |  |  |  |
| 地缚灵的引诱 | Call of the Earthbound | 通常陷阱 | 对方怪兽宣言攻击时 | `.redirect .free` |  |  |  |  |  |
| 活死人的呼声 | Call of the Haunted | 永续陷阱 | 没有条件 | `.reborn true` |  |  |  |  |  |
| 公墓炸弹 | Cemetary Bomb | 通常陷阱 | 没有条件 | `.tally 100 { oppGrave := true }` |  |  |  |  |  |
| 连锁诱爆 | Chain Ignition | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 混沌炸裂 | Chaos Burst | 通常陷阱 | 对方怪兽宣言攻击时 | `.removeAttacker false 1000` | `.tribute 1 { faceDown := true }` |  |  |  |  |
| 混沌落穴 | Chaos Trap Hole | 反击陷阱 | 自己或对方把怪兽通常召唤、反转召唤、特殊召唤之际 | `.negateSummon { attrs := [.light, .dark] } .banish` | `.payLP 2000` |  |  |  |  |
| 威风堂堂 | Chivalry | 反击陷阱 | 战斗阶段对方发动怪兽的效果时 | `.negateActivation false` |  |  |  |  |  |
| 黏土冲撞 | Clay Charge | 通常陷阱 | 自己场上的 `{ names := ["元素英雄 黏土侠"], faceDown := true }` 怪兽被选择为攻击对象时 | `.smite { both := true, burn := 800 }` |  |  |  |  |  |
| 凡人的施舍 | Common Charity | 通常陷阱 | 没有条件 | `.drawBanish 2 { normal := true }` |  |  |  |  |  |
| 强制脱出装置 | Compulsory Evacuation Device | 通常陷阱 | 没有条件 | `.bounce { spellTraps := false }` |  |  |  |  |  |
| 反击反击 | Counter Counter | 反击陷阱 | 反击陷阱卡发动时 | `.negateActivation false` |  |  |  |  |  |
| 老化的诅咒 | Curse of Aging | 通常陷阱 | 没有条件 | `.raise { mine := false, opp := true, up := false, n := 500, dfn := true, need := true }` | `.discard 1` |  |  |  |  |
| 电子召唤爆破器 | Cyber Summon Blaster | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 电子革命 | Cybernetic Revolution | 通常陷阱 | 没有条件 | `.fromExtra { only := some (.lists "电子龙" "Cyber Dragon") } false .noDirect` | `.tribute 1 { names := ["电子龙"], faceDown := true }` |  | 是 |  |  |
| D-反击 | D - Counter | 通常陷阱 | 自己场上表侧表示的 `{ series := some "Destiny HERO" }` 怪兽被选择为攻击对象时 | `.removeAttacker false 0` |  |  |  |  |  |
| D.D.炸药 | D.D. Dynamite | 通常陷阱 | 没有条件 | `.tally 300 { oppBanished := true }` |  |  |  |  |  |
| D2护盾 | D2 Shield | 通常陷阱 | 没有条件 | `.setStat { who := (.one { side := some .mine, defense := some true }), val := (.orig 2), atk := false, dfn := true }` |  |  |  |  |  |
| 魔宫的贿赂 | Dark Bribe | 反击陷阱 | 对方发动魔法、陷阱卡时 | `.negateActivation true` |  |  |  |  |  |
| 女武神的契约书 | Dark Contract with the Witch | 永续陷阱 | 没有条件 | `.nothing` |  | `.flux { f := { races := [.fiend], side := some .mine }, atkUp := 1000, whens := [.turn false], fixed := true }` |  |  |  |
| 邪恶防护罩 -暗黑之力- | Dark Mirror Force | 通常陷阱 | 对方怪兽宣言攻击时 | `.massRemoval false true` |  |  |  |  |  |
| 护卫防壁 | Defense Draw | 通常陷阱 | 伤害计算时 | `.shieldDraw 1` |  |  |  |  |  |
| 沙漠之光 | Desert Sunlight | 通常陷阱 | 没有条件 | `.positions true false { atk := true, down := some false }` |  |  |  |  |  |
| 命运标记 | Destiny Signal | 通常陷阱 | 自己场上的怪兽被战斗破坏送去墓地时 | `.summonCard .handOrDeck { series := some "Destiny HERO", maxLevel := 4 } none` |  |  |  |  |  |
| 冰晶 | Diamond Dust | 通常陷阱 | 没有条件 | `.destroyMonsters true true { attrs := [.water] } 500 true` |  |  |  |  |  |
| 次元幽闭 | Dimensional Prison | 通常陷阱 | 对方怪兽宣言攻击时 | `.removeAttacker true 0` |  |  |  |  |  |
| 雾动机龙突进 | Dinomist Rush | 通常陷阱 | 没有条件 | `.summonCard { fromDeck := true, immune := some {} } { series := some "Dinomist" } none` |  |  | 是 |  |  |
| 失落 | Disappear | 通常陷阱 | 没有条件 | `.banishGrave { sort := .any }` |  |  |  |  |  |
| 武装解除 | Disarmament | 通常陷阱 | 没有条件 | `.sweep { f := { sort := .spell (some .equip) } }` |  |  |  |  |  |
| 神罚 | Divine Punishment | 反击陷阱 | 魔法、陷阱卡、怪兽的效果发动时 | `.negateActivation false` |  |  |  | 场上有「天空的圣域」 |  |
| 天罚 | Divine Wrath | 反击陷阱 | 怪兽的效果发动时 | `.negateActivation false` | `.discard 1` |  |  |  |  |
| 二重巴塞舞姿 | Doble Passe | 通常陷阱 | 对方怪兽宣言攻击时 | `.redirect (.direct true)` |  |  |  |  |  |
| 牙龙转生 | Dragoncarnation | 通常陷阱 | 没有条件 | `.recover { races := [.dragon] } .banished` |  |  |  |  |  |
| 吸收盾 | Draining Shield | 通常陷阱 | 对方怪兽宣言攻击时 | `.negateAttack false .heal` |  |  |  |  |  |
| 地缚波 | Earthbound Wave | 反击陷阱 | 对方发动魔法、陷阱卡时 | `.negateActivation false` |  |  |  | 自己场上有「Earthbound Immortal」怪兽 |  |
| 元素充能 | Elemental Recharge | 通常陷阱 | 没有条件 | `.tally 1000 { f := some { series := some "Elemental HERO" }, mine := true, faceUp := true } true` |  |  |  |  |  |
| 紧急物体显形 | Emergency Apport | 通常陷阱 | 没有条件 | `.reborn true { races := [.psychic], maxLevel := 5 } (pile := .both)` |  |  |  |  |  |
| 神圣标枪 | Enchanted Javelin | 通常陷阱 | 对方怪兽宣言攻击时 | `.smite { kill := false, heal := true }` |  |  |  |  |  |
| 暗次元之解放 | Escape from the Dark Dimension | 永续陷阱 | 没有条件 | `.reborn true { attrs := [.dark] } (pile := .banished)` |  |  |  |  |  |
| 突然进化 | Evo-Instant | 通常陷阱 | 没有条件 | `.summonCard .deck { series := some "Evolsaur" } none` | `.tribute 1 { races := [.reptile], faceDown := true }` |  |  |  |  |
| 通向进化的吊桥 | Evolutionary Bridge | 通常陷阱 | 自己场上的怪兽被选择为攻击对象时 | `.reborn true { series := some "Evoltile" }`（攻击对象转移为那只怪兽，马上进行伤害计算） |  |  |  |  |  |
| 粗人对刺 | Expendable Dai | 通常陷阱 | 没有条件 | `.destroyCard {} false 1` | `.tribute 1 { races := [.warrior], faceDown := true }` |  |  |  |  |
| 羽翼之风 | Feather Wind | 反击陷阱 | 魔法、陷阱卡发动时 | `.negateActivation false` |  |  |  | 自己场上有「元素英雄 羽翼侠」 |  |
| 彼岸的沉溺 | Fire Lake of the Burning Abyss | 通常陷阱 | 没有条件 | `.destroyCards [{}, {}, {}] true` | `.tribute 2 { series := some "Burning Abyss" } false true` |  |  |  |  |
| 鱼弹突击 | Fish Depth Charge | 通常陷阱 | 没有条件 | `.destroyCard {} false 1` | `.tribute 1 { races := [.fish], faceDown := true }` |  |  |  |  |
| 反冲 | Forced Back | 反击陷阱 | 自己或对方把怪兽通常召唤、反转召唤之际 | `.negateSummon {} .hand` |  |  |  |  |  |
| 蛙类防护罩 | Froggy Forcefield | 通常陷阱 | 自己场上表侧表示的 `{ series := some "Frog" }` 怪兽被选择为攻击对象时 | `.massRemoval true false` |  |  |  |  |  |
| 我我我防御 | Gagagaguard | 通常陷阱 | 没有条件 | `.ward (.field { faceDown := true }) [{ battle := true, destroy := true }]` |  |  |  | 自己场上有「Gagaga」怪兽 2 只以上 |  |
| 宝石闪耀能量 | Gem Flash Energy | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 世代交替 | Generation Shift | 通常陷阱 | 没有条件 | `.destroyCard { spellTraps := false, side := some .mine, faceDown := false }`，接着处理 `{ did := .gone, wait := true, next := .pick (.search {} false false) false .same, twin := true }` |  |  |  |  |  |
| 墓地墓地的怨恨 | Ghost of a Grudge | 通常陷阱 | 没有条件 | `.setStat { who := (.all false true {} true), val := (.const 0), nonzero := true }` |  |  |  | 对方墓地有 8 张以上的卡 |  |
| 圣精灵的祝福 | Gift of The Mystical Elf | 通常陷阱 | 没有条件 | `.tally 300 { mine := true, opp := true } true` |  |  |  |  |  |
| 剑斗兽的战车 | Gladiator Beast War Chariot | 反击陷阱 | 怪兽的效果发动时 | `.negateActivation false` |  |  |  | 自己场上有「Gladiator Beast」怪兽 |  |
| 神之桎梏 格莱普尼尔 | Gleipnir, the Fetters of Fenrir | 通常陷阱 | 没有条件 | `.search { series := some "Nordic" } false false` |  |  |  |  |  |
| 天使升降术 | Graceful Revival | 永续陷阱 | 没有条件 | `.reborn true { maxLevel := 2 }` |  |  |  |  |  |
| 盗墓者的报应 | Graverobber's Retribution | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 超重力网 | Gravity Bind | 永续陷阱 | 没有条件 | `.nothing` |  | `.noAttack { minLevel := 4 }` |  |  |  |
| 崩界的守护龙 | Guardragon Cataclysm | 通常陷阱 | 没有条件 | `.destroyCards [{}, {}]` | `.tribute 1 { races := [.dragon], faceDown := true }` |  | 是 |  |  |
| 半反击 | Half Counter | 通常陷阱 | 伤害计算时 | `.pump { f := { side := some .mine }, n := 0, attacked := true, half := true }` |  |  |  |  |  |
| 神圣生命防护罩 | Hallowed Life Barrier | 通常陷阱 | 没有条件 | `.relief { hurt := some { foe := true }, calm := true }` | `.discard 1` |  |  |  |  |
| 仇恨炸弹 | Hate Buster | 通常陷阱 | 自己场上表侧表示的 `{ races := [.fiend] }` 怪兽被选择为攻击对象时 | `.smite { both := true, live := true, orig := 1 }` |  |  |  |  |  |
| 沙尘之大风暴 | Heavy Storm Duster | 通常陷阱 | 没有条件 | `.destroyCards [{ monsters := false }, { monsters := false }] true` |  |  |  |  | 不能进行战斗阶段 |
| 英雄标记 | Hero Signal | 通常陷阱 | 自己场上的怪兽被战斗破坏送去墓地时 | `.summonCard .handOrDeck { series := some "Elemental HERO", maxLevel := 4 } none` |  |  |  |  |  |
| 英豪礼物 | Heroic Gift | 通常陷阱 | 没有条件 | `.lp (.reset 8000 2)` |  |  | 是 | 对方基本分在 2000 以下 |  |
| 伏兵 | Hidden Soldiers | 通常陷阱 | 对方通常召唤、反转召唤怪兽时 | `.summonCard .hand { attrs := [.dark], maxLevel := 4 } none` |  |  |  |  |  |
| 抹杀之圣刻印 | Hieratic Seal of Banishment | 通常陷阱 | 没有条件 | `.destroyCard { side := some .opp } true` | `.tribute 1 { series := some "Hieratic", faceDown := true }` |  |  |  |  |
| 对活路的希望 | Hope for Escape | 通常陷阱 | 没有条件 | `.lp (.drawGap 2000)` | `.payLP 1000` |  |  | 对方基本分比自己多 1000 以上 |  |
| 升天之角笛 | Horn of Heaven | 反击陷阱 | 自己或对方把怪兽通常召唤、反转召唤、特殊召唤之际 | `.negateSummon {} .destroy` | `.tribute 1 { faceDown := true }` |  |  |  |  |
| 野生的咆哮 | Howl of the Wild | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 人海战术 | Human-Wave Tactics | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 神鸟攻击 | Icarus Attack | 通常陷阱 | 没有条件 | `.destroyCards [{}, {}]` | `.tribute 1 { races := [.wingedBeast], faceDown := true }` |  |  |  |  |
| 王家长眠之谷的王墓 | Imperial Tombs of Necrovalley | 反击陷阱 | 魔法、陷阱卡、怪兽的效果发动时 | `.negateActivation false` |  |  | 是 | 场上有「Gravekeeper's」怪兽和「王家长眠之谷」 |  |
| 永火防护罩 | Infernity Barrier | 反击陷阱 | 对方发动魔法、陷阱卡、怪兽的效果时 | `.negateActivation false` |  |  |  | 自己场上有表侧攻击表示的「Infernity」怪兽，自己没有手卡 |  |
| 鼓舞 | Inspiration | 通常陷阱 | 没有条件 | `.pump { f := { side := some .mine }, n := 700 }` |  |  |  |  |  |
| 亚空间物质传送装置 | Interdimensional Matter Transporter | 通常陷阱 | 没有条件 | `.destroyCard { spellTraps := false, side := some .mine, faceDown := false } true` |  |  |  |  |  |
| 强欲之瓶 | Jar of Greed | 通常陷阱 | 没有条件 | `.draw 1` |  |  |  |  |  |
| 猛力反击 | Jolt Counter | 反击陷阱 | 战斗阶段魔法、陷阱卡、怪兽的效果发动时 | `.negateActivation false` |  |  |  | 自己场上有「Battlin' Boxer」怪兽 |  |
| 垃圾睡眠 | Junk Sleep | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 朱罗纪冲击 | Jurrac Impact | 通常陷阱 | 没有条件 | `.sweep { monsters := true }` |  |  |  | 自己场上有攻击力 2500 以上的恐龙族怪兽 |  |
| 自业自得 | Just Desserts | 通常陷阱 | 没有条件 | `.tally 500 { opp := true }` |  |  |  |  |  |
| 借机巧整备藏 | Karakuri Cash Shed | 反击陷阱 | 对方发动魔法、陷阱卡时 | `.negateActivation false` |  |  |  | 自己场上有表侧守备表示的「Karakuri」怪兽 |  |
| 时限机巧爆弹 | Karakuri Klock | 通常陷阱 | 自己场上表侧表示的 `{ series := some "Karakuri", defense := some true }` 怪兽被选择为攻击对象时 | `.destroyMonsters false true {}` |  |  |  |  |  |
| 因果切断 | Karma Cut | 通常陷阱 | 没有条件 | `.destroyCard { spellTraps := false, side := some .opp, faceDown := false } true`，接着处理 `{ did := .gone, wait := true, next := .twins }` | `.discard 1` |  |  |  |  |
| 核成兽的障壁 | Koa'ki Meiru Shield | 通常陷阱 | 对方怪兽宣言攻击时 | `.massRemoval true false` |  |  |  | 自己墓地有「核成兽的钢核」2 张以上 |  |
| 噩梦之迷宫 | Labyrinth of Nightmare | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 生命吸收装置 | Life Absorbing Machine | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 生命转换 | Life Equalizer | 通常陷阱 | 没有条件 | `.lp (.both 3000)` |  |  |  | 双方基本分相差 8000 以上 |  |
| 伤停补时 | Loss Time | 通常陷阱 | 没有条件 | `.lp (.trail 1000 4000)` |  |  | 是 |  |  |
| 魔偶甜点圆舞 | Madolche Waltz | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 魔偶甜点佳节 | Madolchepalooza | 通常陷阱 | 没有条件 | `.swarm { f := { series := some "Madolche" }, fromHand := true }` |  |  |  |  |  |
| 魔法筒 | Magic Cylinder | 通常陷阱 | 对方怪兽宣言攻击时 | `.negateAttack false .damage` |  |  |  |  |  |
| 魔法干扰阵 | Magic Jammer | 反击陷阱 | 魔法卡发动时 | `.negateActivation false` | `.discard 1` |  |  |  |  |
| 魔力爆发 | Magical Explosion | 通常陷阱 | 没有条件 | `.tally 200 { myGrave := some { sort := .spell none } }` |  |  |  | 自己没有手卡 |  |
| 魔弹-舞动之针 | Magical Musket - Dancing Needle | 通常陷阱 | 没有条件 | `.banishGraves { sort := .any } 3 true` |  |  | 是 | 自己场上有「Magical Musket」怪兽 |  |
| 魔弹-亡命之徒 | Magical Musket - Desperado | 通常陷阱 | 没有条件 | `.destroyCard { faceDown := false }` |  |  | 是 | 自己场上有「Magical Musket」怪兽 |  |
| 魔弹-死者连发 | Magical Musket - Last Stand | 反击陷阱 | 对方发动魔法、陷阱卡时 | `.negateActivation false` |  |  | 是 | 自己场上有「Magical Musket」怪兽 |  |
| 威风妖怪大暴风 | Majespecter Tempest | 反击陷阱 | 自己或对方把怪兽特殊召唤之际，或者怪兽的效果发动时 | `.negateSummon {} .destroy` | `.tribute 1 { races := [.spellcaster], attrs := [.wind], faceDown := true }` |  |  |  |  |
| 威风妖怪龙卷 | Majespecter Tornado | 通常陷阱 | 没有条件 | `.destroyCard { spellTraps := false, side := some .opp } true` | `.tribute 1 { attrs := [.wind], races := [.spellcaster], faceDown := true }` |  |  |  |  |
| 邪神之大灾害 | Malevolent Catastrophe | 通常陷阱 | 对方怪兽宣言攻击时 | `.destroySpellTraps true true` |  |  |  |  |  |
| 弱体化之假面 | Mask of Weakness | 通常陷阱 | 没有条件 | `.pump { attacking := true, up := false, n := 700 }` |  |  |  |  |  |
| 肥大化 | Massivemorph | 通常陷阱 | 没有条件 | `.setStat { who := (.one { side := some .opp }), val := .double, dfn := true, noDirect := true }` |  |  |  |  |  |
| 幻奏的幻像 | Melodious Illusion | 通常陷阱 | 没有条件 | `.pump { f := { series := some "Melodious", side := some .mine }, n := 0, twice := true, anyTime := true, immune := some { foe := true, kinds := [.spell, .trap] } }` |  |  |  |  |  |
| 微缩光线 | Micro Ray | 通常陷阱 | 没有条件 | `.setStat { who := (.one {}), val := (.const 0), atk := false, dfn := true }` |  |  |  |  |  |
| 布朗宁力 | Mind Over Matter | 反击陷阱 | 自己或对方把怪兽通常召唤、特殊召唤之际，或者魔法、陷阱卡发动时 | `.negateSummon {} .destroy` | `.tribute 1 { races := [.psychic], faceDown := true }` |  |  |  |  |
| 奇迹之光临 | Miraculous Descent | 永续陷阱 | 没有条件 | `.reborn true { races := [.fairy] } (pile := .banished)` |  |  |  |  |  |
| 神圣防护罩 -反射镜力- | Mirror Force | 通常陷阱 | 对方怪兽宣言攻击时 | `.massRemoval true false` |  |  |  |  |  |
| 神圣之铠 -反射镜甲- | Mirror Mail | 通常陷阱 | 自己场上表侧表示的怪兽被选择为攻击对象时 | `.setStat { who := .attacked, val := .same, copy := true }` |  |  |  |  |  |
| 炎热旋风壁 | Molten Whirlwind Wall | 永续陷阱 | 没有条件 | `.nothing` |  | `.flux { f := { series := some "Laval", side := some .mine }, atkUp := 100, per := some { f := { series := some "Laval" }, myGrave := true } }` |  |  |  |
| 吊顶 | Needle Ceiling | 通常陷阱 | 没有条件 | `.destroyMonsters true true {}` |  |  |  | 场上有怪兽 4 只以上 |  |
| 针虫的巢窟 | Needlebug Nest | 通常陷阱 | 没有条件 | `.mill 5 0 true` |  |  |  |  |  |
| 攻击无力化 | Negate Attack | 反击陷阱 | 对方怪兽宣言攻击时 | `.negateAttack true .none` |  |  |  |  |  |
| 进入禁止！No Entry！！ | No Entry!! | 通常陷阱 | 没有条件 | `.positions true true { atk := true }` |  |  |  |  |  |
| 极星宝 梅金吉奥德 | Nordic Relic Megingjord | 通常陷阱 | 没有条件 | `.setStat { who := (.one { side := some .mine, series := some "Aesir", orSeries := some "Nordic" }), val := (.orig 2), dfn := true, noDirect := true }` |  |  |  |  |  |
| 体力增强剂 超级Z | Nutrient Z | 通常陷阱 | 自己要受到 2000 以上的战斗伤害的伤害计算时 | `.gainLP 4000` |  |  |  |  |  |
| 误爆 | Oops! | 通常陷阱 | 没有条件 | `.destroyCard { side := some .mine }` |  |  |  |  |  |
| 子机猎手 | Option Hunter | 通常陷阱 | 自己场上的怪兽被战斗破坏送去墓地时 | `.lost (.atk false) true` |  |  |  |  |  |
| 大气圈外射击 | Orbital Bombardment | 通常陷阱 | 没有条件 | `.removeSpellTrap false` | `.tribute 1 { series := some "Alien" } false true` |  |  |  |  |
| 过度猛拧 | Overwind | 通常陷阱 | 没有条件 | `.setStat { who := (.one { side := some .mine, series := some "Wind-Up" }), val := .double, dfn := true }` |  |  | 是 |  |  |
| 过去的影像 | Past Image | 通常陷阱 | 没有条件 | `.destroyCard { spellTraps := false, side := some .opp } true` |  |  |  | 自己场上有念动力族怪兽 |  |
| 惩罚游戏！ | Penalty Game! | 通常陷阱 | 没有条件 | `.nothing`<br>或 `.gag false true { spells := true, traps := true }` |  |  |  | 对方手卡正好 4 张 |  |
| 绒儿的魔法阵 | Pikeru's Circle of Enchantment | 通常陷阱 | 没有条件 | `.relief { hurt := some { battle := false } }` |  |  |  |  |  |
| 花粉症 | Pollinosis | 反击陷阱 | 自己或对方把怪兽通常召唤、特殊召唤之际，或者魔法、陷阱卡发动时 | `.negateSummon {} .destroy` | `.tribute 1 { races := [.plant], faceDown := true }` |  |  |  |  |
| 波塞冬之浪 | Poseidon Wave | 通常陷阱 | 对方怪兽宣言攻击时 | `.negateAttack false (.tally 800 { f := some { races := [.fish, .seaSerpent, .aqua] }, mine := true, faceUp := true, need := false })` |  |  |  |  |  |
| 礼物卡 | Present Card | 通常陷阱 | 没有条件 | `.foeReset 5` |  |  | 是 |  |  |
| 念力治愈 | Psychic Rejuvenation | 通常陷阱 | 没有条件 | `.tally 1000 { f := some { races := [.psychic] }, mine := true, faceUp := true } true` |  |  |  |  |  |
| 叠返 | Pulling the Rug | 反击陷阱 | 通常召唤时发动的怪兽效果发动时 | `.negateActivation false` |  |  |  |  |  |
| 闪光防护罩 -光明之力- | Radiant Mirror Force | 通常陷阱 | 对方怪兽宣言攻击时 | `.massRemoval true false 3` |  |  |  |  |  |
| 急袭猛禽-战备 | Raidraptor - Readiness | 通常陷阱 | 没有条件 | `.ward (.field { series := some "Raidraptor" }) [{ battle := true }]` |  |  |  |  |  |
| 雷破 | Raigeki Break | 通常陷阱 | 没有条件 | `.destroyCard {}` | `.discard 1` |  |  |  |  |
| 猛禽突风 | Raptor's Gust | 反击陷阱 | 魔法、陷阱卡发动时 | `.negateActivation false` |  |  |  | 自己场上有「Raidraptor」卡 |  |
| 无偿交换 | Recall | 反击陷阱 | 对方发动怪兽的效果时 | `.negateActivation true` |  |  |  |  |  |
| 无谋的贪心 | Reckless Greed | 通常陷阱 | 没有条件 | `.draw 2` |  |  |  |  |  |
| 真红眼之魂 | Red-Eyes Spirit | 通常陷阱 | 没有条件 | `.reborn true { series := some "Red-Eyes" }` |  |  |  |  |  |
| 休战增援 | Reinforce Truth | 通常陷阱 | 没有条件 | `.summonCard .deck { races := [.warrior], maxLevel := 2 } none` |  |  |  |  | 不能进行战斗阶段 |
| 援军 | Reinforcements | 通常陷阱 | 没有条件 | `.pump { n := 500 }` |  |  |  |  |  |
| 化石岩之解放 | Release from Stone | 永续陷阱 | 没有条件 | `.reborn true { races := [.rock] } (pile := .banished)` |  |  |  |  |  |
| 解放埋伏爆发 | Release, Reverse, Burst | 通常陷阱 | 没有条件 | `.sweep { mine := false, faceUp := false }` | `.tribute 1 { series := some "Utopia", faceDown := true }` |  |  |  |  |
| 六武众推参！ | Return of the Six Samurai | 通常陷阱 | 没有条件 | `.reborn true { series := some "Six Samurai" }` |  |  |  |  |  |
| 颠倒眼镜 | Reverse Glasses | 通常陷阱 | 没有条件 | `.setStat { who := (.all true true {} true), val := .half }` |  |  |  |  |  |
| 能量提升 | Rising Energy | 通常陷阱 | 没有条件 | `.pump { n := 1500 }` | `.discard 1` |  |  |  |  |
| 仪式降临封印之书 | Ritual Sealing | 通常陷阱 | 没有条件 | `.destroyMonster { type := some .ritual }` |  |  |  |  |  |
| 僵尸拦路贼 | Robbin' Zombie | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 王宫的通告 | Royal Decree | 永续陷阱 | 没有条件 | `.nothing` |  | `.negateTraps` |  |  |  |
| 王宫的陷落 | Royal Surrender | 反击陷阱 | 对方发动永续陷阱卡时 | `.negateActivation false` |  |  |  |  |  |
| 剑之落穴 | Saber Hole | 反击陷阱 | 自己或对方把怪兽通常召唤、反转召唤、特殊召唤之际 | `.negateSummon {} .destroy` |  |  |  | 自己场上有「X-Saber」怪兽 |  |
| 炸裂装甲 | Sakuretsu Armor | 通常陷阱 | 对方怪兽宣言攻击时 | `.removeAttacker false 0` |  |  |  |  |  |
| 火遁封印式 | Sealing Ceremony of Katon | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 木遁封印式 | Sealing Ceremony of Mokuton | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 水遁封印式 | Sealing Ceremony of Suiton | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 内置式机枪 | Secret Barrel | 通常陷阱 | 没有条件 | `.tally 200 { opp := true, oppSpellTraps := true, oppHand := true }` |  |  |  |  |  |
| 盗贼的七道具 | Seven Tools of the Bandit | 反击陷阱 | 陷阱卡发动时 | `.negateActivation false` | `.payLP 1000` |  |  |  |  |
| 暗之咒缚 | Shadow Spell | 永续陷阱 | 没有条件 | `.attach { side := some .opp }` |  | `.bind 700` |  |  |  |
| 盾矛 | Shield Spear | 通常陷阱 | 没有条件 | `.pump { n := 400, dfn := true }` |  |  |  |  |  |
| 流星 | Shooting Star | 通常陷阱 | 没有条件 | `.destroyCard {}` |  |  |  | 场上有「Stardust」怪兽 |  |
| 二者一两损 | Simultaneous Loss | 通常陷阱 | 没有条件 | `.mill 1 1 true` |  |  |  |  |  |
| 技能继承 | Skill Successor | 通常陷阱 | 没有条件 | `.pump { f := { side := some .mine }, n := 400 }` |  |  |  |  |  |
| 滑流召唤 | Slip Summon | 通常陷阱 | 对方召唤、反转召唤、特殊召唤怪兽时 | `.summonCard .hand { maxLevel := 4 } (some .defense)` |  |  |  |  |  |
| 太阳射线 | Solar Ray | 通常陷阱 | 没有条件 | `.tally 600 { f := some { attrs := [.light] }, mine := true, faceUp := true }` |  |  |  |  |  |
| 神之宣告 | Solemn Judgment | 反击陷阱 | 自己或对方把怪兽通常召唤、反转召唤、特殊召唤之际，或者魔法、陷阱卡发动时 | `.negateSummon {} .destroy` | `.halfLP` |  |  |  |  |
| 神之通告 | Solemn Strike | 反击陷阱 | 自己或对方把怪兽特殊召唤之际，或者怪兽的效果发动时 | `.negateSummon {} .destroy` | `.payLP 1500` |  |  |  |  |
| 神之警告 | Solemn Warning | 反击陷阱 | 自己或对方把怪兽通常召唤、反转召唤、特殊召唤之际，或者包含特殊召唤怪兽效果的魔法、陷阱卡、怪兽的效果发动时 | `.negateSummon {} .destroy` | `.payLP 2000` |  |  |  |  |
| 苏生之魂 | Soul Resurrection | 永续陷阱 | 没有条件 | `.reborn true { normal := true } true` |  |  |  |  |  |
| 魔力净化 | Spell Purification | 通常陷阱 | 没有条件 | `.sweep { faceDown := false, f := { sort := .spell (some .continuous) } }` | `.discard 1` |  |  |  |  |
| 魔力终了宣告 | Spell-Stopping Statute | 反击陷阱 | 对方发动永续魔法卡时 | `.negateActivation false` |  |  |  |  |  |
| 六芒星之咒缚 | Spellbinding Circle | 永续陷阱 | 没有条件 | `.attach { side := some .opp, faceDown := true }` |  | `.bind 0` |  |  |  |
| 灵魂障壁 | Spirit Barrier | 永续陷阱 | 没有条件 | `.nothing` |  | `.calm` |  |  |  |
| 火灵术-「红」 | Spiritual Fire Art - Kurenai | 通常陷阱 | 没有条件 | `.damage 0 0` | `.tribute 1 { attrs := [.fire], faceDown := true } true` |  |  |  |  |
| 星尘的残光 | Stardust Flash | 通常陷阱 | 没有条件 | `.reborn true { series := some "Stardust" }` |  |  |  |  |  |
| 神星波动 | Stellarnova Wave | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 龙岚还归 | Storm Dragon's Return | 通常陷阱 | 没有条件 | `.reborn false (pile := .banished)` |  |  | 是 |  |  |
| 超越天翔 | Supersoaring | 通常陷阱 | 没有条件 | `.reborn false { races := [.dinosaur] } (pile := .both)` |  |  | 是 |  |  |
| 神速之具足 | Swiftstrike Armor | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 对调英雄 | Switcheroroo | 通常陷阱 | 没有条件 | `.swapAll` |  |  |  |  |  |
| 同调障壁 | Synchro Barrier | 通常陷阱 | 没有条件 | `.relief { hurt := some {} }` | `.tribute 1 { type := some .synchro, faceDown := true }` |  |  |  |  |
| TG1-EM1 | TG1-EM1 | 通常陷阱 | 没有条件 | `.swap { series := some "T.G." } { faceDown := true }` |  |  |  |  |  |
| 强欲的赠物 | The Gift of Greed | 通常陷阱 | 没有条件 | `.draws 0 2 0` |  |  |  |  |  |
| 威吓之咆哮 | Threatening Roar | 通常陷阱 | 没有条件 | `.noAttacks` |  |  |  |  |  |
| 激流葬 | Torrential Tribute | 通常陷阱 | 自己或对方召唤、反转召唤、特殊召唤怪兽时 | `.destroyMonsters true true` |  |  |  |  |  |
| 落穴 | Trap Hole | 通常陷阱 | 对方通常召唤、反转召唤攻击力 1000 以上的怪兽时 | `.destroySummoned 1000` |  |  |  |  |  |
| 穿刺的落穴 | Trap Hole of Spikes | 通常陷阱 | 对方怪兽宣言攻击时 | `.smite { aim := false, fresh := true, orig := 2 }` |  |  |  |  |  |
| 陷阱干扰阵 | Trap Jammer | 反击陷阱 | 战斗阶段（伤害计算时除外）对方发动陷阱卡时 | `.negateActivation false` |  |  |  |  |  |
| 毒蝎的陷阱 | Trap of the Poisonous Scorpion | 通常陷阱 | 对方怪兽宣言直接攻击时 | `.removeAttacker false 300 false` |  |  |  |  |  |
| 狡猾的落穴 | Treacherous Trap Hole | 通常陷阱 | 没有条件 | `.destroyCards [{ spellTraps := false }, { spellTraps := false }]` |  |  |  | 自己墓地没有陷阱卡 |  |
| 调整防护罩 | Tuner's Barrier | 通常陷阱 | 没有条件 | `.ward (.one { type := some .tuner, side := some .mine } false) [{ battle := true, destroy := true }]` |  |  |  |  |  |
| 零式魔导粉碎机 | Type Zero Magic Crusher | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 暴君的威压 | Tyrant's Temper | 永续陷阱 | 没有条件 | `.nothing` | `.tribute 1 { faceDown := true }` | `.exempt { owned := true, immune := { kinds := [.trap] } }` |  |  |  |
| 极炎舞-「辰斗」 | Ultimate Fire Formation - Sinto | 反击陷阱 | 魔法、陷阱卡发动时 | `.negateActivation false` |  |  | 是 | 自己场上有「Fire Fist」怪兽和「Fire Formation」魔法陷阱卡 |  |
| 长眠不醒的噩梦 | Unending Nightmare | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 天下统一 | Unification | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 吸血鬼觉醒 | Vampire Awakening | 通常陷阱 | 没有条件 | `.summonCard .deck { series := some "Vampire" } none` |  |  | 是 |  |  |
| 光之放逐 | Vanquishing Light | 反击陷阱 | 自己或对方把怪兽通常召唤、反转召唤、特殊召唤之际 | `.negateSummon {} .destroy` | `.tribute 1 { series := some "Lightsworn", faceDown := true }` |  |  |  |  |
| 和睦的使者 | Waboku | 通常陷阱 | 没有条件 | `.waboku` |  |  |  |  |  |
| 分断之壁 | Wall of Disruption | 通常陷阱 | 对方怪兽宣言攻击时 | `.weaken 800 true (some { opp := true, need := false })` |  |  |  |  |  |
| 棘之壁 | Wall of Thorns | 通常陷阱 | 自己场上表侧表示的 `{ races := [.plant] }` 怪兽被选择为攻击对象时 | `.massRemoval true false` |  |  |  |  |  |
| 电气抵消 | Wattcancel | 反击陷阱 | 对方把怪兽通常召唤、特殊召唤之际 | `.negateSummon {} .destroy` | `.discard 1 { series := some "Watt" }` |  |  |  |  |
| 电气大炮 | Wattcannon | 永续陷阱 | 没有条件 | `.nothing` |  |  |  |  |  |
| 电气看守 | Wattkeeper | 通常陷阱 | 没有条件 | `.reborn true { series := some "Watt", maxLevel := 4 }` |  |  |  |  |  |
| 地磅计量 | Weighbridge | 通常陷阱 | 没有条件 | `.foeKeep 2` |  |  |  |  |  |
| 万能地雷 阔剑式 | Widespread Ruin | 通常陷阱 | 对方怪兽宣言攻击时 | `.destroyTop { atkPos := true }` |  |  |  |  |  |
| 伊塔库亚的暴风 | Windstorm of Etaqua | 通常陷阱 | 没有条件 | `.positions false true { atk := true, dfn := true }` |  |  |  |  |  |
| 创星改归 | World Reassembly | 通常陷阱 | 没有条件 | `.summonCard .handOrDeck { series := some "World Legacy" } none` |  |  | 是 |  |  |
| 心镇壶 | Xing Zhen Hu | 永续陷阱 | 没有条件 | `.jam [{ monsters := false, faceUp := false }, { monsters := false, faceUp := false }] true` |  |  |  |  |  |
| 心镇壶的复制品 | Xing Zhen Hu Replica | 永续陷阱 | 没有条件 | `.jam [{ monsters := false, faceUp := false }] true`（双方不能对应发动魔法·陷阱·怪兽的效果） |  |  |  |  |  |
| 超量逆转 | Xyz Reversal | 通常陷阱 | 没有条件 | `.swap { type := some .xyz } { type := some .xyz }` |  |  |  |  |  |
| 超量遮护罩 | Xyz Veil | 永续陷阱 | 没有条件 | `.nothing` |  | `.ward { mats := true } { target := true }` |  |  |  |
| 重力解除 | Zero Gravity | 通常陷阱 | 没有条件 | `.positions true true { atk := true, dfn := true }` |  |  |  |  |  |

### 墓地发动的效果

| 卡名 | 英文名 | 种类 | 时点和条件 | `Effect` | 另外的代价 |
|---|---|---|---|---|---|
| 武神器-冲津 | Bujingi Fox | 怪兽 | 双方的回合（诱发即时效果） | `.relief { hurt := some {} }` | `.discard 1 { series := some "Bujin" }` |
| 纹章兽 独角兽 | Heraldic Beast Unicorn | 怪兽 | 自己的主要阶段（起动效果）、1 回合 1 次 | `.reborn true { races := [.psychic], how := some .xyz } false true` |  |
| 阻碍番茄 | Interceptomato | 怪兽 | 对方的回合（诱发即时效果） | `.relief { hurt := some { battle := false } }` |  |
| 马头鬼 | Mezuki | 怪兽 | 自己的主要阶段（起动效果） | `.reborn true { races := [.zombie] }` |  |
| 死灵防御者 | Necro Defender | 怪兽 | 自己的主要阶段（起动效果） | `.ward (.one { faceDown := true, side := some .mine } false) [{ battle := true, calm := true }]` |  |
| 幻兽 雷霆飞马 | Phantom Beast Thunder-Pegasus | 怪兽 | 对方怪兽宣言攻击时（诱发即时效果） | `.ward (.one { series := some "Phantom Beast", side := some .mine } false) [{ battle := true }]` |  |
| 幻影骑士团 无声靴 | The Phantom Knights of Silent Boots | 怪兽 | 自己的主要阶段（起动效果）、1 回合 1 次 | `.search { series := some "Phantom Knights", sort := .spellTrap } false false` |  |
| 太古的白石 | The White Stone of Ancients | 怪兽 | 自己的主要阶段（起动效果）、1 回合 1 次 | `.recover { series := some "Blue-Eyes" }` |  |
| 拘束足 | Holding Legs | 怪兽 | 自己的主要阶段（起动效果） | `.jam [{ monsters := false, side := some .opp, faceUp := false }]` |  |
| 左起子 | Lefty Driver | 怪兽 | 自己的主要阶段（起动效果）、这张卡送去墓地的回合不能发动、1 回合 1 次 | `.search { name := some "右起子" } false false` |  |
| 疾行机人 竹马高跷 | Speedroid Horse Stilts | 怪兽 | 自己的主要阶段（起动效果）、这张卡送去墓地的回合不能发动、1 回合 1 次 | `.dump { attrs := [.wind] }` |  |
| 圣夜骑士团·瑞尔 | Starry Knight Rayel | 怪兽 | 自己的主要阶段（起动效果）、1 回合 1 次 | `.reborn true { series := some "Starry Knight", except := ["圣夜骑士团·瑞尔"] }` |  |
| 银河旋风 | Galaxy Cyclone | 魔法 | 自己的主要阶段（起动效果）、这张卡送去墓地的回合不能发动、1 回合 1 次 | `.destroyCard { monsters := false, faceDown := false }` |  |
| 月华香 | Luna Light Perfume | 魔法 | 自己的主要阶段（起动效果） | `.search { series := some "Lunalight" } false false` | `.discard 1` |
| 疾行再生 | Speed Recovery | 魔法 | 自己的主要阶段（起动效果）、这张卡送去墓地的回合不能发动 | `.recover { series := some "Speedroid" }` |  |
| 急袭猛禽-战备 | Raidraptor - Readiness | 陷阱 | 双方的回合（诱发即时效果）、自己墓地有 `{ series := some "Raidraptor" }` 怪兽 | `.relief { hurt := some {} }` |  |
| 技能继承 | Skill Successor | 陷阱 | 自己的回合（诱发即时效果）、这张卡送去墓地的回合不能发动 | `.pump { f := { side := some .mine }, n := 800 }` |  |

### 场上的魔法陷阱卡的效果

永续魔法、场地魔法、永续陷阱表侧表示在场上时，它们的控制者发动的效果（`FieldFx`、`Action.activateField`）和诱发的效果（`FieldTrig`、`State.notice`）；发动之后卡留在场上。

| 卡名 | 英文名 | 种类 | 时点和条件 | `Effect` | 代价 |
|---|---|---|---|---|---|
| 木乃伊的呼声 | Call of the Mummy | 永续魔法 | 自己的主要阶段（起动效果）、自己场上没有怪兽、效果处理时也要满足、1 回合 1 次 | `.summonCard .hand { races := [.zombie] } none` |  |
| 生还的宝札 | Card of Safe Return | 永续魔法 | 诱发效果：`.summon { fromGrave := true }`、可以不发动、会错过时点 | `.draw 1` |  |
| 异层空间 | Celestia | 场地魔法 | 自己的主要阶段（起动效果）、1 回合 1 次 | `.destroyCard {}` | `.banishGY 3 { races := [.wyrm] }` |
| 超越核心界限 | Core Overclock | 永续魔法 | 自己的主要阶段（起动效果）、1 回合 1 次 | `.raise { f := { series := some "Koa'ki Meiru" }, n := 1000, need := true }` | `.discard 1 { name := some "核成兽的钢核", sort := .spell none }` |
| 核心传送装置 | Core Transport Unit | 永续魔法 | 自己的主要阶段（起动效果）、1 回合 1 次 | `.search { name := some "核成兽的钢核", sort := .spell none } false false` | `.discard 1` |
| 电脑网恢复 | Cynet Recovery | 永续魔法 | 诱发效果：`.lost { f := { type := some .link, side := some .mine }, how := (.byFoe true) }`、可以不发动、按卡名 1 回合 1 次、伤害步骤也能发动 | `.reborn { only := some .noLink } true` |  |
| 地狱门的契约书 | Dark Contract with the Gate | 永续魔法 | 自己的主要阶段（起动效果）、按卡名 1 回合 1 次 | `.search { series := some "D/D" } false false` |  |
| 二重防御者 | Double Defender | 永续魔法 | 诱发效果：`.foeAttack`、自己场上有表侧守备表示的怪兽 2 只以上、可以不发动、1 回合 1 次 | `.negateAttack true` |  |
| 召魔装着 | Empowerment | 场地魔法 | 自己的主要阶段（起动效果）、1 回合 1 次 | `.summonCard .deck { series := some "Empowered Warrior" } none` | `.discard 1` |
| 召魔装着 | Empowerment | 场地魔法 | 自己的主要阶段（起动效果）、1 回合 1 次 | `.search { series := some "Aether" } false false` | `.banishGY 4 { races := [.warrior, .spellcaster] }` |
| 不死式冥界炮 | Everliving Underworld Cannon | 永续魔法 | 诱发效果：`.summon { f := { races := [.zombie], side := some .mine } }`、1 回合 1 次 | `.damage 800 0` |  |
| 机动要塞 极强音 | Fortissimo the Mobile Fortress | 场地魔法 | 自己的主要阶段（起动效果）、1 回合 1 次 | `.summonCard .hand { series := some "Meklord Army" } none` |  |
| 融合再生机构 | Fusion Recycling Plant | 场地魔法 | 自己的主要阶段（起动效果）、1 回合 1 次 | `.search { name := some "融合", sort := .spell none } false true` | `.discard 1` |
| 银河波动 | Galaxy Wave | 永续魔法 | 诱发效果：`.summon { f := { side := some .mine }, hows := [.xyz] }` | `.damage 500 0` |  |
| 金刚真力 | Herculean Power | 永续魔法 | 自己的主要阶段（起动效果）、自己场上没有怪兽、对方场上有怪兽、效果处理时也要满足、1 回合 1 次 | `.summonCard .hand { only := some .gemini, maxLevel := 4 } none` |  |
| 光之继承 | Heritage of the Light | 永续魔法 | 诱发效果：`.summon { hows := [.ritual, .fusion, .synchro, .xyz], twin := true }`、可以不发动、按卡名 1 回合 1 次 | `.draw 1` |  |
| 威风阵·飞马 | Majesty's Pegasus | 场地魔法 | 自己的主要阶段（起动效果）、按卡名 1 回合 1 次 | `.summonCard .deck { series := some "Majespecter", maxLevel := 4 } none` | `.tribute 1 { attrs := [.wind], races := [.spellcaster], faceDown := true }` |
| 质量加速器 | Mass Driver | 永续魔法 | 自己的主要阶段（起动效果） | `.damage 400 0` | `.tribute 1 { faceDown := true }` |
| 再生之海 | Ocean of Regeneration | 永续魔法 | 自己的主要阶段（起动效果）、按卡名 1 回合 1 次 | `.reborn true { attrs := [.water], maxAtk := some 1000 }` |  |
| 一点着地 | Pinpoint Landing | 永续魔法 | 诱发效果：`.summon { f := { side := some .mine }, fromHand := true, single := true }`、可以不发动、按卡名 1 回合 1 次 | `.draw 1` |  |
| 猛毒之牙 | Poison Fangs | 永续魔法 | 诱发效果：`.damage { races := [.beast] }` | `.damage 500 0` |  |
| 冥界的宝札 | Precious Cards from Beyond | 永续魔法 | 诱发效果：`.summon { normal := true, special := false, f := { side := some .mine, faceDown := true }, tributes := 2 }` | `.draw 2` |  |
| 弱者的意志 | Pride of the Weak | 永续魔法 | 诱发效果：`.kill { minLevel := 1, maxLevel := 2 }`、自己没有手卡 | `.draw 2` |  |
| 增援部队 | Reinforcement of the Army's Troops | 永续魔法 | 诱发效果：`.attack { races := [.warrior] }`、可以不发动、会错过时点、按卡名 1 回合 1 次 | `.summonCard .hand { races := [.warrior], minLevel := 1, maxLevel := 4 } none` |  |
| 异次元的古战场-死域海 | Sargasso the D.D. Battlefield | 场地魔法 | 诱发效果：`.summon { f := { side := some .mine }, hows := [.xyz] }` | `.damage 0 500` |  |
| 异次元的古战场-死域海 | Sargasso the D.D. Battlefield | 场地魔法 | 诱发效果：`.summon { f := { side := some .opp }, hows := [.xyz] }` | `.damage 500 0` |  |
| 补给部队 | Supply Squad | 永续魔法 | 诱发效果：`.lost { f := { side := some .mine, faceDown := true } }`、1 回合 1 次 | `.draw 1` |  |
| 共有精神世界 | Synch Realm | 永续魔法 | 诱发效果：`.summon { f := { side := some .mine }, hows := [.synchro] }` | `.damage 500 0` |  |
| 物体显形 | Teleport | 永续魔法 | 自己的主要阶段（起动效果）、自己场上没有怪兽、对方场上有怪兽、1 回合 1 次 | `.summonCard .hand { races := [.psychic] } none` | `.payLP 800` |
| 神之居城-瓦尔哈拉 | Valhalla, Hall of the Fallen | 永续魔法 | 自己的主要阶段（起动效果）、自己场上没有怪兽、效果处理时也要满足、1 回合 1 次 | `.summonCard .hand { races := [.fairy] } none` |  |
| 水障 | Water Hazard | 永续魔法 | 自己的主要阶段（起动效果）、自己场上没有怪兽、效果处理时也要满足、1 回合 1 次 | `.summonCard .hand { attrs := [.water], maxLevel := 4 } none` |  |
| 电气治疗 | Wattcine | 永续魔法 | 诱发效果：`.damage { races := [.thunder] }` | `.hurtGain` |  |
| 星光体障壁 | Astral Barrier | 永续陷阱 | 诱发效果：`.foeAttack`、可以不发动 | `.redirect .direct` |  |
| 逆火 | Backfire | 永续陷阱 | 诱发效果：`.lost { f := { attrs := [.fire], side := some .mine }, grave := true, home := true }` | `.damage 500 0` |  |
| 烙印之兽 | Branded Beast | 永续陷阱 | 双方的主要阶段（诱发即时效果）、自己场上有「Bystial」怪兽、1 回合 1 次 | `.destroyCard { side := some .opp }` | `.tribute 1 { races := [.dragon], faceDown := true }` |
| 连锁诱爆 | Chain Ignition | 永续陷阱 | 诱发效果：`.lost { f := { side := some .opp, faceDown := true }, how := (.byFoe false) }`、可以不发动、1 回合 1 次 | `.destroyCard {}` |  |
| 电子召唤爆破器 | Cyber Summon Blaster | 永续陷阱 | 诱发效果：`.summon { f := { races := [.machine] } }` | `.damage 300 0` |  |
| 女武神的契约书 | Dark Contract with the Witch | 永续陷阱 | 双方的回合（诱发即时效果）、按卡名 1 回合 1 次 | `.destroyCard {}` | `.discard 1 { series := some "D/D", orSeries := some "Dark Contract", sort := .any }`（送去墓地，不是丢弃） |
| 野生的咆哮 | Howl of the Wild | 永续陷阱 | 诱发效果：`.kill {}` | `.tally 300 { f := some { races := [.beast] }, mine := true, faceUp := true, need := false }` |  |
| 垃圾睡眠 | Junk Sleep | 永续陷阱 | 诱发效果：`.summon { normal := true, foe := true }`、可以不发动、按卡名 1 回合 1 次 | `.positions true false { down := some true }` |  |
| 魔偶甜点圆舞 | Madolche Waltz | 永续陷阱 | 诱发效果：`.fought { series := some "Madolche" }` | `.damage 300 0` |  |
| 僵尸拦路贼 | Robbin' Zombie | 永续陷阱 | 诱发效果：`.damage {}` | `.mill 0 1` |  |
| 火遁封印式 | Sealing Ceremony of Katon | 永续陷阱 | 双方的回合（诱发即时效果）、1 回合 1 次 | `.banishGrave { sort := .any }` | `.banishGY 1 { attrs := [.fire] }` |
| 木遁封印式 | Sealing Ceremony of Mokuton | 永续陷阱 | 双方的回合（诱发即时效果）、1 回合 1 次 | `.banishGraves { sort := .any } 2` | `.tribute 1 { attrs := [.earth] }` |
| 水遁封印式 | Sealing Ceremony of Suiton | 永续陷阱 | 双方的回合（诱发即时效果）、1 回合 1 次 | `.banishGrave { sort := .any }` | `.discard 1 { attrs := [.water] }`（送去墓地，不是丢弃） |
| 神星波动 | Stellarnova Wave | 永续陷阱 | 自己的主要阶段、对方的战斗阶段（诱发即时效果）、1 回合 1 次 | `.summonCard .hand { series := some "tellarknight" } none` |  |
| 零式魔导粉碎机 | Type Zero Magic Crusher | 永续陷阱 | 双方的回合（诱发即时效果） | `.damage 500 0` | `.discard 1 { sort := .spell none }` |
| 长眠不醒的噩梦 | Unending Nightmare | 永续陷阱 | 双方的回合（诱发即时效果）、按卡名同一连锁上 1 次 | `.destroyCard { monsters := false, faceDown := false }` | `.payLP 1000` |
| 电气大炮 | Wattcannon | 永续陷阱 | 诱发效果：`.summon { normal := true, f := { races := [.thunder], minLevel := 1, maxLevel := 4 } }`、1 回合 1 次 | `.damage 600 0` |  |

### 把自己特殊召唤的效果

在手卡或者墓地发动的起动效果（`Rise`、`Action.rise`）；怪兽的其他效果在上面别的表里。

| 卡名 | 英文名 | 在哪里发动 | 发动条件 | 代价 | 另外的效果 | 特殊召唤之后 | 1 回合 1 次 |
|---|---|---|---|---|---|---|---|
| 电幻机块 插座小人 | Appliancer Socketroll | 手卡 | 自己场上有表侧表示的 `{ series := some "Appliancer" }` 怪兽 |  |  |  | 按卡名 |
| 蜂军-连击之双弩蜂 | Battlewasp - Twinbow the Attacker | 手卡 |  |  |  | 这回合自己不能从额外卡组特殊召唤（除了 `{ races := [.insect] }` 以外） | 按卡名 |
| 大一战士 | Big One Warrior | 手卡 |  | 从手卡把 1 张卡送去墓地 `{ minLevel := 1, maxLevel := 1 }` |  |  |  |
| 比特骑兵 | Bitrooper | 手卡 |  | 从手卡把 1 张卡送去墓地 `{ maxLevel := 2 }` |  |  | 按卡名 |
| 缓存猫娃L2 | Catche Eve L2 | 手卡 |  |  | 先处理 `.setStat { who := .one { minLevel := 3, side := some .mine }, val := .same, atk := false, lv := some (.op (.down 2)), again := true }` |  | 按卡名 |
| 锋利小鬼·剪刀 | Edge Imp Sabres | 墓地 |  | 1 张手卡放回卡组最上面 |  | 守备表示 | 按卡名 |
| 魔轰神 索尔基乌斯 | Fabled Soulkius | 墓地 |  | 从手卡把 2 张卡送去墓地 `{ sort := .any, except := ["魔轰神 索尔基乌斯"] }` |  |  |  |
| 成长的鳞茎 | Glow-Up Bulb | 墓地 |  |  | 先处理 `.mill 1 0 true` |  | 按卡名 |
| 魔力猎犬 | Magical Hound | 手卡、墓地 |  |  | 先处理 `.bounce { monsters := false, side := some .opp, faceDown := false }` |  | 按卡名 |
| 食恶餐叉鬼 | Malicevorous Fork | 手卡 |  | 从手卡把 1 张卡送去墓地 `{ races := [.fiend] }` |  |  |  |
| 斩机 加武 | Mathmech Addition | 手卡 |  |  | `.pump { n := 1000 }` | 这回合不能攻击、这回合自己不能从额外卡组特殊召唤（除了 `{ races := [.cyberse] }` 以外） | 按卡名 |
| 斩机 减武 | Mathmech Subtraction | 手卡 |  |  | `.pump { up := false, n := 1000 }` | 这回合不能攻击、这回合自己不能从额外卡组特殊召唤（除了 `{ races := [.cyberse] }` 以外） | 按卡名 |
| 僵尸带菌者 | Plaguespreader Zombie | 墓地 |  | 1 张手卡放回卡组最上面 |  | 从场上离开的场合除外 |  |
| 科技属 齿轮僵尸 | T.G. Gear Zombie | 手卡 |  |  | `.pump { f := { series := some "T.G.", side := some .mine }, up := false, n := 1000 }` |  | 按卡名 |
| 番猫-戴表看门猫 | Watch Cat | 手卡 | 自己场上没有怪兽 |  |  |  | 按卡名 |
| 泣神的石像 | Weeping Idol | 手卡 |  | 除外自己墓地 1 张卡 `{ only := some .tuner }` |  |  |  |
| 亚马逊灵术师 | Amazoness Spiritualist | 手卡、墓地 |  |  | 先处理 `.bounce { side := some .mine, faceDown := false, card := some { series := some "Amazoness", sort := .any, except := ["亚马逊灵术师"] } }` | 这回合自己不能从额外卡组特殊召唤（除了 `{ series := some "Amazoness" }` 以外） | 按卡名 |
| 银河战士 | Galaxy Soldier | 手卡 |  | 从手卡把 1 张卡送去墓地 `{ attrs := [.light] }` |  | 守备表示 |  |
| 刚鬼 头锤蝙蝠 | Gouki Headbatt | 手卡 |  | 从手卡把 1 张卡送去墓地 `{ series := some "Gouki" }` | `.pump { f := { series := some "Gouki", side := some .mine }, n := 800 }` | 守备表示 | 按卡名 |
| 假面英雄 暮鸦 | Masked HERO Dusk Crow | 手卡 |  | 除外自己墓地 1 张卡 `{ series := some "HERO" }` |  |  | 按卡名 |
| 极星工 伊瓦尔迪 | Nordic Smith Ivaldi | 手卡 | 自己场上有表侧表示的 `{ series := some "Aesir", orSeries := some "Nordic" }` 怪兽 |  |  |  | 按卡名 |
| 秘旋谍-天才 | SPYRAL Quik-Fix | 墓地 | 自己场上有表侧表示的 `{ name := some "秘旋谍-花公子" }` 怪兽 | 丢弃 1 张手卡 |  | 从场上离开的场合除外 |  |
| 招神鸟 斯摩夫 | Simorgh, Bird of Bringing | 墓地 | 对方的魔法与陷阱区里的卡（里侧表示的也算，不算场地区域）一张都没有 |  |  | 守备表示、从场上离开的场合除外、这回合自己不能特殊召唤（除了 `{ races := [.wingedBeast] }` 以外） | 按卡名 |
| 死神鸟 斯摩夫 | Simorgh, Bird of Calamity | 墓地 | 对方的魔法与陷阱区里的卡（里侧表示的也算，不算场地区域）一张都没有 |  |  | 守备表示、从场上离开的场合除外、这回合自己不能特殊召唤（除了 `{ races := [.wingedBeast] }` 以外） | 按卡名 |

### 把自己特殊召唤的诱发效果

手卡、墓地里的怪兽到了时点把自己特殊召唤的效果（`Rise.on`、`State.riseNotices`），都可以不发动；怪兽的其他效果在上面别的表里。

| 卡名 | 英文名 | 在哪里诱发 | 时点 | 代价 | 另外的效果 | 特殊召唤之后 | 1 回合 1 次 |
|---|---|---|---|---|---|---|---|
| 燃烧拳击手 脱险拳手 | Battlin' Boxer Veil | 手卡 | `.hurt`、会错过时点、伤害步骤也能发动 |  | `.hurtGain` |  |  |
| 幻蝶刺客 英雄翠凤蝶 | Blue Mountain Butterspy | 手卡 | `.summon { normal := true, special := false, f := { races := [.warrior] }, own := true }`、会错过时点 |  |  |  |  |
| 校验和龙 | Checksum Dragon | 手卡 | `.foeAttack`、会错过时点 |  | `.gainLP 1200` |  |  |
| 工作列车 红色信号 | Construction Train Signal Red | 手卡 | `.foeAttack`、会错过时点、攻击对象转移为那只怪兽，马上进行伤害计算 |  |  |  |  |
| 电子恐龙 | Cyber Dinosaur | 手卡 | `.summon { fromHand := true, foe := true }`、会错过时点 |  |  |  |  |
| 暗绿芽 | Dark Verger | 墓地 | `.summon { normal := true, special := false, f := { races := [.plant], side := some .mine, type := some .tuner } }`、会错过时点 |  |  | 攻击表示 |  |
| 恐龙摔跤手·塞内加尔摔跤腕龙 | Dinowrestler Rambrachio | 手卡 | `.damage { series := some "Dinowrestler", side := some .mine }`、会错过时点、伤害步骤也能发动 |  |  | 守备表示 | 按卡名 |
| 炎王兽 巴隆 | Fire King Avatar Barong | 手卡 | `.lost { f := { series := some "Fire King", side := some .mine }, how := .effect }` |  |  |  |  |
| 美西螈绅士 | Gentlemander | 手卡 | `.foeAttack`、会错过时点 |  |  |  |  |
| 蛇头石像怪 | Gorgonic Gargoyle | 手卡 | `.summon { normal := true, special := false, f := { races := [.rock] }, own := true }`、会错过时点 |  |  |  |  |
| 森之番人 绿狒狒 | Green Baboon, Defender of the Forest | 手卡、墓地 | `.lost { f := { races := [.beast], side := some .mine }, grave := true }`、会错过时点 | 支付 1000 基本分 |  |  |  |
| 异界的棘紫兽 | Interplanetarypurplythorny Beast | 墓地 | `.lost { f := { side := some .mine, faceDown := true }, how := .battle, grave := true }`、会错过时点、伤害步骤也能发动 |  |  | 从场上离开的场合除外 | 按卡名 |
| 异界的棘紫龙 | Interplanetarypurplythorny Dragon | 手卡 | `.lost { f := { side := some .mine, faceDown := true }, grave := true }`、伤害步骤也能发动 |  |  |  |  |
| 废品防御者 | Junk Defender | 手卡 | `(.foeAttack true)`、会错过时点 |  |  |  |  |
| 朱罗纪艾雷拉龙 | Jurrac Herra | 手卡、墓地 | `.lost { f := { series := some "Jurrac", side := some .mine, defense := true, notNames := ["朱罗纪艾雷拉龙"] }, how := .battle, grave := true }`、会错过时点、伤害步骤也能发动 |  |  |  |  |
| 影无茶骑士 | Kagemucha Knight | 手卡 | `.summon { normal := true, special := false, f := { minLevel := 3, maxLevel := 3 }, own := true }`、会错过时点 |  |  |  |  |
| 影蜥蜴 | Kagetokage | 手卡 | `.summon { normal := true, special := false, f := { minLevel := 4, maxLevel := 4 }, own := true }`、会错过时点 |  |  |  |  |
| 疯帽黑客 | Mad Hacker | 手卡 | `.summon { f := { side := some .opp } }` |  |  |  | 按卡名 |
| 自然甜菜菊 | Naturia Cosmobeet | 手卡 | `.summon { normal := true, special := false, set := true, f := { faceDown := true }, foe := true }`、会错过时点 |  |  |  |  |
| 娱乐伙伴 帮助公主 | Performapal Helpprincess | 手卡 | `.summon { normal := true, f := { series := some "Performapal", notNames := ["娱乐伙伴 帮助公主"] }, own := true }`、会错过时点 |  |  |  |  |
| 再开的大朵蔷薇 | Revival Rose | 墓地 | `.lost { f := { races := [.plant], minLevel := 5, side := some .mine } }` |  |  |  |  |
| 粘鲨印鱼 | Shark Stickers | 手卡 | `.summon { normal := true, f := { races := [.fish, .seaSerpent, .aqua], side := some .mine } }`、会错过时点 |  |  |  |  |
| 疾行机人 出局画片 | Speedroid Menko | 手卡 | `(.foeAttack true)`、会错过时点 |  | `.positions false true { atk := true, down := some false }` | 攻击表示 |  |
| 星尘小龙 | Stardust Xiaolong | 墓地 | `.summon { f := { side := some .mine, names := ["星尘龙"] }, hows := [.synchro] }`、会错过时点 |  |  | 攻击表示 |  |
| 同调磁铁头 | Synchro Magnet | 手卡 | `.summon { f := { side := some .mine }, hows := [.synchro] }`、会错过时点 |  |  |  |  |
| 科技属 狼人 | T.G. Warwolf | 手卡 | `.summon { f := { minLevel := 1, maxLevel := 4 } }`、会错过时点 |  |  |  |  |
| V形蛇T301 | Vic Viper T301 | 手卡、墓地 | `.attack {} true`、会错过时点 |  |  | 从场上离开的场合除外 | 按卡名 |
| X-剑士 巴勒姆罗 | X-Saber Palomuro | 墓地 | `.lost { f := { series := some "Saber", side := some .mine }, how := .battle, grave := true }`、会错过时点、伤害步骤也能发动 | 支付 500 基本分 |  |  |  |
| 黑羽-热风之基布利 | Blackwing - Ghibli the Searing Wind | 手卡 | `(.foeAttack true)`、会错过时点 |  |  |  |  |
| 抢救代理驱动员 | Salvagent Driver | 手卡、墓地 | `.lost { f := { races := [.cyberse], side := some .mine, type := some .link }, how := (.byFoe false) }` |  |  |  | 按卡名 |
| 除草兽 | Snyffus | 墓地 | `.lost { f := { races := [.plant] } }`、会错过时点 |  |  | 从场上离开的场合除外 |  |
| 炎王兽 麒麟 | Fire King Avatar Kirin | 手卡 | `.lost { f := { series := some "Fire King", side := some .mine }, how := .effect }` |  |  |  |  |
| 真炎王 凤凰不死鸟 | Legendary Fire King Ponix | 手卡 | `.lost { f := { attrs := [.fire], side := some .mine, faceDown := true } }`、伤害步骤也能发动 |  |  |  | 按卡名 |
| 疾行机人 56飞机 | Speedroid Rubberband Plane | 手卡 | `.summon { f := { side := some .mine } }` |  |  | 这回合自己不能特殊召唤（除了 `{ attrs := [.wind] }` 以外） | 按卡名 |

### 怪兽看别的卡的诱发效果

怪兽表侧表示在场上的时候，别的怪兽召唤、反转召唤、特殊召唤成功，被破坏或者送去墓地，对方怪兽攻击宣言时诱发的效果（`Watch`、`State.notice`）；怪兽的其他效果在上面别的表里。

| 卡名 | 英文名 | 时点和条件 | `TrigEffect` |
|---|---|---|---|
| 古代深红猿 | Ancient Crimson Ape | `.lost { f := { side := some .mine, faceDown := true }, grave := true }` | `.gainLP 1000` |
| 电幻机块 插座小人 | Appliancer Socketroll | `.summon { f := { names := ["电幻机块 插座小人"], side := some .mine } }`、可以不发动、按卡名 1 回合 1 次 | `.summonCard .deck { name := some "电幻机块 插座小人" } none` |
| 拦截恶魔 | Archfiend Interceptor | `.foeAttack`、这张卡是攻击表示 | `.damage 500 0` |
| 生化猎鹰 | Biofalcon | `.lost { f := { races := [.machine], side := some .mine }, how := .battle, grave := true }`、可以不发动、伤害步骤也能发动 | `.search { races := [.machine], maxAtk := some 1000 } false` |
| 暗黑剑龙 | Black Stego | `.targeted`、发动时这张卡是攻击表示 | `.selfPos { atk := true }` |
| 诱饵龙 | Decoy Dragon | `.targeted`、攻击对象转移为那只怪兽，马上进行伤害计算 | `.reborn { races := [.dragon], minLevel := 7 } false` |
| 火炎鸟 | Firebird | `.lost { f := { races := [.wingedBeast], side := some .mine } }` | `.grow { n := 500 }` |
| 加把劲骑士 | Ganbara Knight | `.targeted`、可以不发动、会错过时点、发动时这张卡是攻击表示 | `.selfPos { atk := true }` |
| 盟军·次世代轰击兵 | Genex Ally Crusher | `.summon { normal := true, special := false, f := { attrs := [.dark], side := some .mine } }`、可以不发动、会错过时点、1 回合 1 次 | `.destroyCard { side := some .opp }` |
| 次世代太阳能人 | Genex Solar | `.lost { f := { series := some "Genex", side := some .mine }, how := .any, grave := true }` | `.damage 500 0` |
| 巨大土瓶草 | Gigantic Cephalotus | `.lost { f := { races := [.plant] }, how := .any, grave := true }` | `.grow { n := 200 }` |
| 墓穴食人魔 | Grave Ohja | `.summon { flip := true, special := false, f := { side := some .mine } }` | `.damage 300 0` |
| 机巧桶 真九六 | Karakuri Barrel mdl 96 "Shinkuro" | `.targeted`、发动时这张卡是攻击表示 | `.selfPos { atk := true }` |
| 机巧无双 八一八 | Karakuri Muso mdl 818 "Haipa" | `.targeted`、发动时这张卡是攻击表示 | `.selfPos { atk := true }` |
| 狂暴恶魔 | Mad Archfiend | `.targeted`、发动时这张卡是攻击表示 | `.selfPos { atk := true }` |
| 动真格的熊猫 | Maji-Gire Panda | `.lost { f := { races := [.beast] } }` | `.grow { n := 500 }` |
| 谜之傀儡师 | Mysterious Puppeteer | `.summon { normal := true, flip := true, special := false }` | `.gainLP 500` |
| 自然蚂蚁颚 | Naturia Antjaw | `.summon { f := { faceDown := true }, foe := true }`、可以不发动、会错过时点 | `.summonCard .deck { series := some "Naturia", maxLevel := 3 } none` |
| 自然豆一族 | Naturia Beans | `.targeted` | `.damage 500 0` |
| 自然守护者 | Naturia Guardian | `.summon { normal := true, special := false, foe := true }` | `.grow { n := 300 }` |
| 娱乐伙伴 小艇水黾 | Performapal Skeeter Skimmer | `.targeted`、可以不发动、会错过时点、发动时这张卡是攻击表示 | `.selfPos { atk := true } true` |
| 追缉巡逻机 | Pursuit Chaser | `.lost { f := { defense := true }, how := .battle, grave := true }` | `.damage 500 0` |
| 吸收精气的骨塔 | Soul-Absorbing Bone Tower | `.summon { f := { races := [.zombie] } }` | `.mill 0 2` |
| 恶忍 | Vengeful Shinobi | `.targeted`、发动时这张卡是攻击表示 | `.draw 1` |
| 发条骑士 | Wind-Up Knight | `.targeted { series := some "Wind-Up" } none`、可以不发动、会错过时点、1 回合 1 次 | `.negateAttack` |
| 斯巴达咒术师 | Witch Doctor of Sparta | `.summon { f := { faceDown := true }, fromDeck := true }`、结算时也要表侧表示在场上 | `.damage 500 0` |
| X-剑士 阿克塞尔 | X-Saber Axel | `.lost { f := { series := some "Saber" }, how := .battle, grave := true }` | `.draw 1` |
| 空牙团的剑士 比特 | Beat, Bladesman Fur Hire | `.summon { f := { series := some "Fur Hire", side := some .mine } }`、可以不发动、按卡名 1 回合 1 次 | `.search { series := some "Fur Hire", except := ["空牙团的剑士 比特"] } false` |
| 巧克力魔术少女 | Chocolate Magician Girl | `.targeted`、可以不发动、1 回合 1 次、攻击对象转移为那只怪兽，攻击怪兽的攻击力变成一半 | `.reborn { races := [.spellcaster], except := ["巧克力魔术少女"] } false` |
| 空牙团的击手 砰帕 | Donpa, Marksman Fur Hire | `.summon { f := { series := some "Fur Hire", side := some .mine } }`、可以不发动、按卡名 1 回合 1 次 | `.destroyCard { faceDown := false }` |
| 柠檬魔术少女 | Lemon Magician Girl | `.targeted`、可以不发动、1 回合 1 次、攻击对象转移为那只怪兽，攻击怪兽的攻击力变成一半 | `.summonCard { fromHand := true, negate := true } { races := [.spellcaster] } none` |
| 空牙团的飞哨 锐康 | Recon, Scout Fur Hire | `.summon { f := { series := some "Fur Hire", side := some .mine } }`、可以不发动、按卡名 1 回合 1 次 | `.destroyCard { faceUp := false }` |
| 空牙团的参谋 西尔 | Seal, Strategist Fur Hire | `.summon { f := { series := some "Fur Hire", side := some .mine } }`、可以不发动、按卡名 1 回合 1 次 | `.recover { series := some "Fur Hire" }` |
| 电子幼体 | Cyber Larva | `.targeted` | `.relief { avoid := true }` |
| 死体守卫者 | Ghost Gardna | `.targeted {} (some false)`、可以不发动、会错过时点 | `.redirect .me` |
| 机巧商人 一七七 | Karakuri Merchant mdl 177 "Inashichi" | `.targeted`、发动时这张卡是攻击表示 | `.selfPos { atk := true }` |
| 机巧忍者 九一九 | Karakuri Ninja mdl 919 "Kuick" | `.targeted` | `.selfPos { atk := true, dfn := true }` |
| 机巧兵 二三六 | Karakuri Soldier mdl 236 "Nisamu" | `.targeted`、发动时这张卡是攻击表示 | `.selfPos { atk := true }` |
| 机巧参谋 二四八 | Karakuri Strategist mdl 248 "Nishipachi" | `.targeted`、发动时这张卡是攻击表示 | `.selfPos { atk := true }` |
| DDD 疾风王 亚历山大 | D/D/D Gust King Alexander | `.summon { normal := true, f := { series := some "D/D", side := some .mine } }`、可以不发动、按卡名 1 回合 1 次 | `.reborn { series := some "D/D", maxLevel := 4 } false` |
| 神海龙 基希尔诺顿 | Sea Dragon Lord Gishilnodon | `.lost { f := { minLevel := 1, maxLevel := 3 }, how := .any, grave := true }` | `.setStat { who := .me, val := (.const 3000), own := true }` |
| 科技属 超图书馆员 | T.G. Hyper Librarian | `.summon { hows := [.synchro], single := true }`、结算时也要表侧表示在场上 | `.draw 1` |

### 离场时诱发的效果

| 卡名 | 英文名 | 种类 | 时点 | `TrigEffect` | 可以不发动 |
|---|---|---|---|---|---|
| 古代的机械战车 | Ancient Gear Tank | 魔法 | 这张卡被破坏送去墓地时 | `.damage 600 0` |  |
| 水舞台装置 | Aquarium Set | 魔法 | 这张卡从场上送去墓地时 | `.reborn { races := [.aqua] } false`，接着处理 `{ next := .fx (.swear { noSpecial := true, spExcept := some { races := [.aqua] } }) }` | 是 |
| 黑项链 | Black Pendant | 魔法 | 这张卡从场上送去墓地时 | `.damage 500 0` |  |
| 风魔手里剑 | Fuhma Shuriken | 魔法 | 这张卡从场上送去墓地时 | `.damage 700 0` |  |
| 魔术咒文书 | Magic Formula | 魔法 | 这张卡从场上送去墓地时 | `.gainLP 1000` |  |
| 大日素材 | Vylon Material | 魔法 | 表侧表示的这张卡从场上送去墓地时 | `.search { series := some "Vylon", sort := .spell none } false` | 是 |

### 有没有写进来的句子的卡

这些句子只说抽卡阶段、准备阶段或者结束阶段的事，在建模的回合（主要阶段 1 开始到主要阶段 2 结束）之外；卡的其余部分照上面的条件判断。结束阶段给与对方伤害的卡不收录。「除外，直到结束阶段」「直到下次的准备阶段」这样只说到什么时候为止的，当作到这回合结束，不列在这里。公开手卡的句子也列在这里：双方的手卡在模型里本来就都看得见。

| 卡名 | 英文名 | 种类 | 没有写进来的句子 |
|---|---|---|---|
| 武装龙 LV3 | Armed Dragon LV3 | 怪兽 | During your Standby Phase: You can send this card to the GY; Special Summon 1 "Armed Dragon LV5" from your hand or Deck. |
| 弩弓手 | Bowganian | 怪兽 | Once per turn, during your Standby Phase: Inflict 600 damage to your opponent. |
| 大脑破坏虫 | Brain Crusher | 怪兽 | Once per turn, during the End Phase, if this card destroyed an opponent's monster by battle and sent it to the GY this turn while you controlled it: You can target 1 of those destroyed monsters in the GY; Special Summon that target. |
| 仪式之钟 | Ceremonial Bell | 怪兽 | Both players must keep their hands revealed. |
| 人鱼公主 | Cure Mermaid | 怪兽 | As long as this card remains face-up on your side of the field, increase your Life Points by 800 points during each of your Standby Phases. |
| 电子化恶魔 | Cyber Archfiend | 怪兽 | At the beginning of your Draw Phase, if you have no cards in your hand, draw 1 more card in addition to your normal draw. During your End Phase, if you have 1 or more card(s) in your hand, destroy this card. |
| 舞蹈妖精 | Dancing Fairy | 怪兽 | As long as this card remains in face-up Defense Position on your side of the field, increase your Life Points by 1000 points during each of your Standby Phases. |
| 命运英雄 顽强人 | Destiny HERO - Captain Tenacious | 怪兽 | Once per turn, during your Standby Phase: You can target 1 "Destiny HERO" monster in your Graveyard that was destroyed by battle since your last Standby Phase, if you controlled this face-up card when the target was destroyed; Special Summon that target. |
| 命运英雄 破灭人 | Destiny HERO - Fear Monger | 怪兽 | During your Standby Phase, if this card is in your GY because it was destroyed by battle and sent there since your last Standby Phase: Target 1 "Destiny HERO" monster in your GY, except "Destiny HERO - Fear Monger"; Special Summon that target. |
| 土偶 | Dogu | 怪兽 | During the End Phase, if this card is in the Graveyard because it was sent there by an opponent's card effect this turn while in your possession: You can add, from your Deck to your hand, 1 monster with a different Level from the monsters you control and the monsters in your Graveyard. You can only use this effect of "Dogu" once per turn. |
| 矮星龙 恒行星龙 | Dwarf Star Dragon Planeter | 怪兽 | Once per turn, during the End Phase, if this card was Normal Summoned this turn: You can add 1 Level 7 LIGHT or DARK monster from your Deck to your hand. |
| 黑魔导师 库兰 | Ebon Magician Curran | 怪兽 | During your Standby Phase, inflict 300 damage to your opponent for each monster they control. |
| 元素英雄 海洋侠 | Elemental HERO Ocean | 怪兽 | Once per turn, during your Standby Phase: You can target 1 "HERO" monster you control or in your Graveyard; return that target to the hand. |
| 元素英雄 森林侠 | Elemental HERO Woodsman | 怪兽 | Once per turn, during your Standby Phase: You can add 1 "Polymerization" from your Deck or Graveyard to your hand. |
| 焰虎 | Flame Tiger | 怪兽 | During your Draw Phase, if this card is in your Graveyard and you control no monsters, instead of conducting your normal draw: You can Special Summon this card, and if you do, banish it when it leaves the field. |
| 圆盘 姆斯基型 | Flying Saucer Muusik'i | 怪兽 | While this card is face-up on the field, you can select and add 1 "Alien" card from your Deck to your hand instead of conducting your normal draw during your Draw Phase. |
| 前线观察员 | Frontline Observer | 怪兽 | During the End Phase, if this card was Normal Summoned this turn: You can add 1 EARTH Pendulum Monster from your Deck to your hand. If this card was Normal Summoned, during the End Phase of the Summoning player's next turn: You can Tribute this card; add 1 EARTH monster from your Deck to your hand. |
| 冰结界的虎将 健陀罗 | General Gantala of the Ice Barrier | 怪兽 | Once per turn, during your End Phase: You can target 1 "Ice Barrier" monster in your GY, except "General Gantala of the Ice Barrier"; Special Summon it. |
| 次世代中子人 | Genex Neutron | 怪兽 | Once per turn, during the End Phase, if this card was Normal Summoned this turn: You can add 1 Machine-Type Tuner monster from your Deck to your hand. |
| 杰尔尼亚 | Gernia | 怪兽 | Once per turn, during your next Standby Phase after this face-up card you control was destroyed by an opponent's card effect and sent to your GY: Special Summon it from your GY. |
| 黄金瓢虫 | Golden Ladybug | 怪兽 | During your Standby Phase: You can reveal this card in your hand, and it will remain revealed until the end of this turn; gain 500 LP. |
| 朱罗纪恐兽 | Jurrac Dino | 怪兽 | Once during each player's End Phase, if this card destroyed an opponent's monster by battle this turn, you can Tribute 1 "Jurrac" monster to draw 2 cards. |
| 核成孕妇蔷薇 | Koa'ki Meiru Gravirose | 怪兽 | During each of your End Phases, destroy this card unless you send 1 "Iron Core of Koa'ki Meiru" from your hand to the Graveyard or reveal 1 Plant-Type monster in you hand. During each of your Standby Phases, you can send 1 Level 3 or lower monster from your Deck to your Graveyard. |
| 核成守护者 | Koa'ki Meiru Guardian | 怪兽 | During each of your End Phases, destroy this card unless you send 1 "Iron Core of Koa'ki Meiru" from your hand to the GY or reveal 1 Rock monster in your hand. |
| 盗贼栗子 | Kuribandit | 怪兽 | During the End Phase, if this card was Normal Summoned this turn: You can Tribute this card; excavate the top 5 cards of your Deck, you can add 1 excavated Spell/Trap to your hand, also send the remaining cards to the GY. |
| 传说的恶魔 | Legendary Fiend | 怪兽 | Once per turn, during your Standby Phase: This card gains 700 ATK. |
| 小翼守卫 | Little-Winguard | 怪兽 | Once per turn, during your End Phase: You can change the battle position of this card. |
| 增幅的恶意 | Malice Ascendant | 怪兽 | During your opponent's Standby Phase, send 1 card from the top of their Deck to the Graveyard for each "Malice Ascendant" in your Graveyard. |
| 怨念之杀人人偶 | Malice Doll of Demise | 怪兽 | During your next Standby Phase after this card was sent from the field to the Graveyard by the effect of a Continuous Spell Card: Special Summon this card from the Graveyard. |
| 暗黑之蝎尾狮 | Manticore of Darkness | 怪兽 | During the End Phase, if this card is in the GY because it was sent there this turn: You can send 1 Beast, Beast-Warrior, or Winged Beast monster from your hand or face-up field to the GY; Special Summon this card from your GY. |
| 极星天 密弥尔 | Mimir of the Nordic Ascendant | 怪兽 | Once per turn, at the start of your Standby Phase, if you control a "Nordic" monster and this card is in your GY: You can send 1 Spell from your hand to the GY; Special Summon this card. |
| 本性暴露 | Mind on Air | 怪兽 | Your opponent must play with their hand revealed. |
| 新炎狱金翅鸟 | Neo Flamvell Garuda | 怪兽 | Once per turn, during your End Phase, if you control another "Flamvell" monster: Target 1 card in your opponent's GY; banish it. |
| 巡逻机器人 | Patrol Robo | 怪兽 | During your Standby Phase, you can look at 1 face-down card that's been Set by your opponent as long as this card remains face-up on the field. |
| 捕食植物 冬虫夏草 | Predaplant Cordyceps | 怪兽 | During your Standby Phase: You can banish this card from your Graveyard, then target 2 Level 4 or lower "Predaplant" monsters in your Graveyard; Special Summon them, also, for the rest of this turn, you cannot Special Summon monsters, except Fusion Monsters, nor Normal Summon/Set any monsters. |
| 献祭之莲 | Samsara Lotus | 怪兽 | During your End Phase, if you control no Spell or Trap Cards, you can Special Summon this card from your Graveyard in face-up Attack Position. This card's controller takes 1000 damage during each of their Standby Phases. |
| 杀人蛇 | Sinister Serpent | 怪兽 | During your Standby Phase, if this card is in your GY: You can return it to your hand, also banish 1 "Sinister Serpent" from your GY during your opponent's next End Phase. You can only use this effect of "Sinister Serpent" once per turn. |
| 产卵短吻鳄 | Spawn Alligator | 怪兽 | During the End Phase of the turn this card was Tribute Summoned by Tributing a Reptile-Type monster: Target 1 monster that was used for the Tribute Summon of this card; Special Summon it from the Graveyard. |
| 微风之精灵 | Spirit of the Breeze | 怪兽 | As long as this card remains in face-up Attack Position on your side of the field, increase your Life Points by 1000 points during each of your Standby Phases. |
| 英知之代行者 墨丘利 | The Agent of Wisdom - Mercury | 怪兽 | Once per turn, during your Standby Phase, if you controlled this face-up card in your Monster Zone and had no cards in your hand at the end of the opponent's last turn: Draw 1 card. |
| 邪恶蠕虫兽 | The Wicked Worm Beast | 怪兽 | Once per turn, during your End Phase: Return this face-up card to the hand. |
| 三连星之特利恩 | Triple Star Trion | 怪兽 | During the End Phase, if this card is in the Graveyard because it was sent there this turn as a Tribute for a successful Tribute Summon: You can Special Summon this card from your Graveyard. |
| 陷溺追蜂族！ | Wannabee! | 怪兽 | During the End Phase: You can send this card from your hand or field to the GY; excavate cards from the top of your Deck, equal to the number of your opponent's unused Spell & Trap Zones, and you can Set 1 excavated Trap to your field (but send it to the GY during the next End Phase), also place the rest on the bottom of the Deck in any order. You can only use this effect of "Wannabee!" once per turn. |
| 白魔导士 绒儿 | White Magician Pikeru | 怪兽 | During your Standby Phase: Gain 400 LP for each monster you control. |
| XX-剑士 暗黑之魂 | XX-Saber Darksoul | 怪兽 | Once per turn, during the End Phase, if this card is in the GY because it was sent there from your field this turn: You can add 1 "X-Saber" monster from your Deck to your hand. |
| 魔机马达·Ω | Fiendish Engine Ω | 怪兽 | During your End Phase: Special Summon 1 "Engine Token" (Machine-Type/EARTH/Level 1/ATK 200/DEF 200) in Attack Position. During the End Phase, if this effect of this card was used: Destroy this card. |
| 光道召唤师 露米娜丝 | Lumina, Lightsworn Summoner | 怪兽 | Once per turn, during your End Phase: Send the top 3 cards of your Deck to the GY. |
| 疫病狼 | Plague Wolf | 怪兽 | Once per turn, during the End Phase, if this effect was activated: Destroy this card. |
| 无赖特急 蝙蝠列车 | Ruffian Railcar | 怪兽 | During the End Phase, if this card is in the GY because it was sent there this turn: You can add 1 Level 10 EARTH Machine monster from your Deck to your hand. You can only use this effect of "Ruffian Railcar" once per turn. |
| 电池人-角型 | Batteryman 9-Volt | 怪兽 | During your End Phase: Destroy this card. |
| 异次元的案内人 | D.D. Guide | 怪兽 | During each player's End Phase, your opponent selects 1 card from the Graveyard of this card's controller and removes it from play. |
| 暗黑之宝箱怪 LV1 | Dark Mimic LV1 | 怪兽 | Once per turn, during your Standby Phase: You can send this card to the GY; Special Summon 1 "Dark Mimic LV3" from your hand or Deck. |
| 核成双刀手 | Koa'ki Meiru Bergzak | 怪兽 | During each of your End Phases, destroy this card unless you send 1 "Iron Core of Koa'ki Meiru" from your hand to the Graveyard or reveal 1 Warrior-Type monster in your hand. |
| 核成十字军 | Koa'ki Meiru Crusader | 怪兽 | During each of your End Phases, destroy this card unless you send 1 "Iron Core of Koa'ki Meiru" from your hand to the Graveyard or reveal 1 Beast-Warrior-Type monster in your hand. |
| 光神机-闪空 | Majestic Mech - Senku | 怪兽 | During the End Phase of the turn this card was Summoned: Send it to the Graveyard. |
| 谜之剑士 LV2 | Mystic Swordsman LV2 | 怪兽 | During the End Phase, if this card destroyed a monster by battle this turn: You can send this face-up card to the Graveyard; Special Summon 1 "Mystic Swordsman LV4" from your hand or Deck. |
| 妖仙兽 凶旋岚 | Yosenju Magat | 怪兽 | During the End Phase, if this card was Special Summoned this turn: Return it to the hand. |
| 水之精灵 阿库艾丽娅 | Aqua Spirit | 怪兽 | Once per turn, during your opponent's Standby Phase: You can target 1 face-up monster your opponent controls; change that target's battle position, and if you do, it cannot change its battle position for the rest of this turn. |
| 深鲨 | Depth Shark | 怪兽 | Once per turn, during your opponent's Standby Phase: This card's ATK becomes double its current ATK until the end of this turn. |
| 命运英雄 双身人 | Destiny HERO - Double Dude | 怪兽 | During your Standby Phase, if this card was destroyed since your last Standby Phase: You can Special Summon 2 "Double Dude Tokens" (Warrior-Type/DARK/Level 4/ATK 1000/DEF 1000). This card must be in your Graveyard to activate and to resolve this effect. |
| 光之精灵 狄阿娜 | Diana the Light Spirit | 怪兽 | Once per turn, during your opponent's End Phase: Gain 1000 LP. |
| 邪心英雄 地狱小魔 | Evil HERO Infernal Prodigy | 怪兽 | Once per turn, during the End Phase, if this card was Tributed this turn to Tribute Summon a "HERO" monster: Draw 1 card. |
| 炎王兽 巴隆 | Fire King Avatar Barong | 怪兽 | Once per turn, during the next Standby Phase after this card was destroyed by card effect and sent to the GY: Add 1 "Fire King" card from your Deck to your hand, except "Fire King Avatar Barong". |
| 命运女郎·厄希 | Fortune Lady Earth | 怪兽 | During each of your Standby Phases, increase the Level of this card by 1 (max 12). When the Level of this card increases, inflict 400 damage to your opponent. |
| 风之精灵 迦楼罗 | Garuda the Wind Spirit | 怪兽 | Once per turn, during your opponent's End Phase: You can target 1 face-up monster your opponent controls; change that target's battle position. |
| 二重召唤师 | Gemini Summoner | 怪兽 | Once per turn, during your opponent's End Phase: You can pay 500 LP; Normal Summon/Set 1 Gemini monster from your hand or Normal Summon 1 face-up Gemini monster you control. |
| 光道龙 格拉古尼斯 | Gragonith, Lightsworn Dragon | 怪兽 | During each of your End Phases: Send the top 3 cards of your Deck to the Graveyard. |
| 双子太阳 赫利俄斯 | Helios Duo Megistus | 怪兽 | During the End Phase, if this card is in the GY because it was destroyed by battle and sent there this turn: You can Special Summon this card, and it gains 300 ATK/DEF. |
| 三子太阳 赫利俄斯 | Helios Trice Megistus | 怪兽 | During the End Phase, if this card is in the GY because it was destroyed by battle and sent there this turn: You can Special Summon this card, and it gains 500 ATK/DEF. |
| 荷鲁斯之黑炎龙 LV4 | Horus the Black Flame Dragon LV4 | 怪兽 | During the End Phase, if this card destroyed a monster by battle this turn: You can send this face-up card to the Graveyard; Special Summon 1 "Horus the Black Flame Dragon LV6" from your hand or Deck. |
| 荷鲁斯之黑炎龙 LV6 | Horus the Black Flame Dragon LV6 | 怪兽 | During the End Phase, if this card destroyed a monster by battle this turn: You can send this face-up card to the Graveyard; Special Summon 1 "Horus the Black Flame Dragon LV8" from your hand or Deck. |
| 光道圣骑士 简 | Jain, Lightsworn Paladin | 怪兽 | Once per turn, during your End Phase: Send the top 2 cards of your Deck to the Graveyard. |
| 核成龙 | Koa'ki Meiru Drago | 怪兽 | During each of your End Phases, destroy this card unless you send 1 "Iron Core of Koa'ki Meiru" from your hand to the GY or reveal 1 Dragon monster in your hand. |
| 核成魔神 华拉法 | Koa'ki Meiru Valafar | 怪兽 | During each of your End Phases, destroy this card unless you send 1 "Iron Core of Koa'ki Meiru" from your hand to the Graveyard. |
| 枯鲽叶 替代鲽 | Leafplace Plaice | 怪兽 | During your Standby Phase, if this card is in your hand or GY and your opponent has more cards in their GY than you: You can Special Summon this card. You can only use this effect of "Leafplace Plaice" once per turn. |
| 暗之精灵 卢娜 | Luna the Dark Spirit | 怪兽 | Once per turn, during your Standby Phase: Inflict 500 damage to your opponent. |
| 疯帽黑客 | Mad Hacker | 怪兽 | During the End Phase: You can banish this card you control; take control of 1 monster your opponent controls with the lowest ATK (your choice, if tied), but while it is face-up on your field, it cannot activate its effects also you cannot Special Summon monsters from the Extra Deck, except Link Monsters. |
| 光神机-轰龙 | Majestic Mech - Goryu | 怪兽 | If Summoned this way, during the End Phase: Send it to the Graveyard. |
| 迷雾恶魔 | Mist Archfiend | 怪兽 | Once per turn, during the End Phase, if this card was Summoned this way: Destroy this card, and if you do, take 1000 damage. |
| 炎神机-紫龙 | Pyrotech Mech - Shiryu | 怪兽 | If Summoned this way, during each End Phase: You take 1000 damage. |
| 凛天使 蔷薇之女王 | Queen Angel of Roses | 怪兽 | Once per turn, during your Standby Phase: Destroy the 1 face-up monster on the field that has the lowest ATK (your choice, if tied). |
| 光道圣灵 夏尔 | Shire, Lightsworn Spirit | 怪兽 | During each of your End Phases: Send the top 2 cards of your Deck to the Graveyard. |
| 科技属 推进盗龙 | T.G. Booster Raptor | 怪兽 | Once per turn, during the End Phase, if this card is in the GY because it was destroyed on the field and sent there this turn: You can add 1 "T.G." monster from your Deck to your hand, except "T.G. Booster Raptor". |
| 科技属 突冲犀牛 | T.G. Rush Rhino | 怪兽 | Once per turn, during the End Phase, if this card is in the GY because it was destroyed on the field and sent there this turn: You can add 1 "T.G." monster from your Deck to your hand, except "T.G. Rush Rhino". |
| 科技属 突击兵 | T.G. Striker | 怪兽 | Once per turn, during the End Phase, if this card is in the GY because it was destroyed on the field and sent there this turn: You can add 1 "T.G." monster from your Deck to your hand, except "T.G. Striker". |
| 科技属 狼人 | T.G. Warwolf | 怪兽 | Once per turn, during the End Phase, if this card is in the GY because it was destroyed on the field and sent there this turn: You can add 1 "T.G." monster from your Deck to your hand, except "T.G. Warwolf". |
| 太古的白石 | The White Stone of Ancients | 怪兽 | Once per turn, during the End Phase, if this card is in the GY because it was sent there this turn: You can Special Summon 1 "Blue-Eyes" monster from your Deck. |
| 千眼卵鱼 | Thousand-Eyes Jellyfish | 怪兽 | Your opponent must play with their hand revealed. |
| 究极昆虫 LV1 | Ultimate Insect LV1 | 怪兽 | (You cannot activate this effect the turn this card is Normal Summoned, Special Summoned, or flipped face-up.) During your Standby Phase, by sending this face-up card to the Graveyard, Special Summon 1 "Ultimate Insect LV3" from your hand or Deck. |
| 番猫-戴表看门猫 | Watch Cat | 怪兽 | During your End Phase, if this card was Special Summoned this turn: You can banish this card; Set 1 Continuous Spell directly from your Deck. |
| 堕天使 杰拉特 | Darklord Zerato | 怪兽 | Once per turn, during the End Phase, if this effect was activated this turn: Destroy this card. |
| 裁决之龙 | Judgment Dragon | 怪兽 | Once per turn, during your End Phase: Send the top 4 cards of your Deck to the GY. |
| 命运女郎·沃特莉 | Fortune Lady Water | 怪兽 | Once per turn, during your Standby Phase: Increase this card's Level by 1 (max. 12). |
| 地灵神 格兰索尔 | Grandsoil the Elemental Lord | 怪兽 | If this face-up card leaves the field, skip the Battle Phase of your next turn. |
| 真炎王 凤凰不死鸟 | Legendary Fire King Ponix | 怪兽 | During the next Standby Phase after this card was destroyed and sent to the GY: Add this card from the GY to your hand. |
| 谜之剑士 LV4 | Mystic Swordsman LV4 | 怪兽 | During the End Phase, if this card destroyed a monster by battle this turn: You can send this face-up card to the Graveyard; Special Summon 1 "Mystic Swordsman LV6" from your hand or Deck. |
| 光灵神 福斯奥拉热 | Phosphorage the Elemental Lord | 怪兽 | If this face-up card leaves the field, skip the Battle Phase of your next turn. |
| 暗灵神 翁布雷密拉热 | Umbramirage the Elemental Lord | 怪兽 | If this face-up card leaves the field, skip the Battle Phase of your next turn. |
| 风灵神 温德罗斯 | Windrose the Elemental Lord | 怪兽 | If this face-up card leaves the field, skip the Battle Phase of your next turn. |
| 大薰风天鹰 | Daigusto Eguls | 额外卡组的怪兽 | Once per turn, during your End Phase: You can banish 1 WIND monster from your Graveyard to target 1 face-down card your opponent controls; destroy that target. |
| 冥界浊龙 龙叹 | Dragocytos Corrupted Nethersoul Dragon | 额外卡组的怪兽 | During your Standby Phase: You can target 1 face-up monster your opponent controls; its ATK becomes half its current ATK, and if it does, inflict damage to your opponent equal to that lost ATK. |
| 命运女郎·埃芙莉 | Fortune Lady Every | 额外卡组的怪兽 | Once per turn, during your Standby Phase: Increase this card's Level by 1 (max. 12), then, you can banish 1 face-up monster your opponent controls. During your opponent's End Phase, if this card is in your GY: You can banish 1 other Spellcaster monster from your GY; Special Summon this card. You can only use this effect of "Fortune Lady Every" once per turn. |
| 废品弓手 | Junk Archer | 额外卡组的怪兽 | The banished monster returns to the opponent's field during the End Phase of this turn. |
| 魔力人造人 | Magical Android | 额外卡组的怪兽 | Once per turn, during your End Phase: Gain 600 LP for each Psychic monster you control. |
| 极神圣帝 奥丁 | Odin, Father of the Aesir | 额外卡组的怪兽 | When Summoned this way: You can draw 1 card. Once per turn, during the End Phase, if this face-up card you controlled was destroyed by your opponent's card and sent to your GY this turn: You can banish 1 "Nordic Ascendant" Tuner from your GY; Special Summon this card. |
| 德尔塔大日 | Vylon Delta | 额外卡组的怪兽 | If this card is in face-up Defense Position during your End Phase, you can add 1 Equip Spell Card from your Deck to your hand. |
| 炼金魔术师 | Alchemic Magician | 额外卡组的怪兽 | Once per turn, during your End Phase: You can detach 1 Xyz Material from this card and send 1 card from your hand to the Graveyard; choose 1 Spell Card from your Deck, then Set it in your Spell & Trap Card Zone. |
| 「A」细胞增殖装置 | "A" Cell Breeding Device | 魔法 | During each of your Standby Phases, put 1 A-Counter on 1 face-up monster your opponent controls. |
| 枪管供给点 | Borrel Supplier | 魔法 | During each Standby Phase, if you control a "Borrel" Link Monster: You can target 1 "Rokket" monster in your GY; Special Summon it, but destroy it during the End Phase. You can only use this effect of "Borrel Supplier" once per turn. |
| 卡片商人 | Card Trader | 魔法 | Once per turn, during your Standby Phase: You can shuffle 1 card from your hand into the Deck; draw 1 card. |
| 削命的宝札 | Card of Demise | 魔法 | During the End Phase of this turn, send your entire hand to the GY. |
| 云魔物的阵雨 | Cloudian Squall | 魔法 | Once per turn, during your Standby Phase: Place 1 Fog Counter on each face-up monster on the field. |
| 水晶阵·潜能 | Crystolic Potential | 魔法 | Once per turn, during the End Phase: You can draw cards equal to the number of "Crystron" Synchro Monsters you Synchro Summoned this turn. |
| 地狱门的契约书 | Dark Contract with the Gate | 魔法 | Once per turn, during your Standby Phase: Take 1000 damage. |
| 暗黑界的书物 | Dark World Grimoire | 魔法 | During your End Phase, if you discard a monster(s) to the Graveyard because you had more cards than your hand size limit: You can target 1 of those monsters; Special Summon that target. |
| 一次性学习装置 | Disposable Learner Device | 魔法 | During the End Phase, if this card is in the GY because it was sent there from the field this turn: You can Set this card, but banish it when it leaves the field. You can only use this effect of "Disposable Learner Device" once per turn. |
| 沙尘之结界 | Dust Barrier | 魔法 | This card is destroyed during your second Standby Phase after activation. |
| 仪水镜的集光 | Focused Aquamirror | 魔法 | During the End Phase, if you control a WATER Ritual Monster: You can banish this card from your GY; Set 1 "Aquamirror" Spell/Trap directly from your Deck or GY, except "Focused Aquamirror". You can only use this effect of "Focused Aquamirror" once per turn. |
| 融合再生机构 | Fusion Recycling Plant | 魔法 | Once per turn, during the End Phase: You can target 1 monster in your GY that was used as Fusion Material for a Fusion Summon this turn; add it to your hand. |
| 哥布林杂耍艺人 | Goblin Circus | 魔法 | Once per turn, during your End Phase: Reveal the bottom card of your Deck, then place it on the top of the Deck or banish it face-down. |
| 凡人的意志 | Heart of the Underdog | 魔法 | During your Draw Phase, when you draw a Normal Monster(s): You can reveal it; draw 1 more card. |
| 检阅 | Inspection | 魔法 | During your opponent's Standby Phase, you can randomly select 1 card in your opponent's hand and look at it at the cost of 500 Life Points. |
| 限制解除 | Limiter Removal | 魔法 | During the End Phase of this turn, destroy those monsters. |
| 咒魂之假面 | Mask of the Accursed | 魔法 | Once per turn, during your Standby Phase: Inflict 500 damage to the controller of the equipped monster. |
| 和平使者 | Messenger of Peace | 魔法 | Once per turn, during your Standby Phase, pay 100 LP or destroy this card. |
| 魔钟洞 | Mystic Mine | 魔法 | Once per turn, during the End Phase, if both players control the same number of monsters: Destroy this card. |
| 一点着地 | Pinpoint Landing | 魔法 | During your End Phase, if you have not drawn a card by this effect this turn, send this card to the GY. |
| 剧毒链 | Poison Chain | 魔法 | During the End Phase of your turn, if you did not attack, you can make your opponent send cards equal to the number of face-up "Iron Chain" monsters you control from the top of their Deck to the Graveyard. |
| 力量结合 | Power Bond | 魔法 | During the End Phase of the turn this card is activated, you take damage equal to the amount of ATK gained from this effect at the time of the Summon. |
| 检疫 | Quarantine | 魔法 | Once per turn, during the End Phase: You can target 1 Set Spell/Trap Card your opponent controls; reveal it, then return it to its original position. |
| 狂植物的泛滥 | Raging Mad Plants | 魔法 | During the End Phase, destroy all Plant-Type monsters you control. |
| 再生 | Recycle | 魔法 | During your Standby Phase, by paying 300 Life Points, select 1 non-Monster Card in your Graveyard and return it to the bottom of your Deck. |
| 异次元的古战场-死域海 | Sargasso the D.D. Battlefield | 魔法 | During each player's End Phase, the turn player takes 500 damage if they control a face-up Xyz Monster. |
| 强夺 | Snatch Steal | 魔法 | Once per turn, during your opponent's Standby Phase: They gain 1000 LP. |
| 兴奋剂 | Stim-Pack | 魔法 | During each of your Standby Phases, the equipped monster loses 200 ATK. |
| 二人小组战斗 | Two-Man Cell Battle | 魔法 | During each player's End Phase, the turn player can Special Summon 1 Level 4 Normal Monster from their hand. |
| 力量解放 | Unleash Your Power! | 魔法 | During the End Phase of this turn, Set all monsters affected by this card's effect. |
| 漆黑之帐 | Veil of Darkness | 魔法 | During your Draw Phase, if you draw a DARK monster(s): You can reveal any number of them; send them to the GY, then you can draw 1 more card. |
| 武器交换 | Weapon Change | 魔法 | Once during each of your Standby Phases: You can pay 700 LP, then target 1 Warrior or Machine monster you control; switch the current ATK and DEF of that target until the end of your opponent's next turn. |
| 烙印之兽 | Branded Beast | 陷阱 | During the End Phase: You can target 1 "Branded" Continuous Spell/Trap in your GY; place it face-up on your field. You can only use this effect of "Branded Beast" once per turn. |
| 女武神的契约书 | Dark Contract with the Witch | 陷阱 | Once per turn, during your Standby Phase: Take 1000 damage. |
| 宝石闪耀能量 | Gem Flash Energy | 陷阱 | During each of your Standby Phases, inflict damage to your opponent equal to the number of face-up Continuous Spell Cards on the field x 300. |
| 盗墓者的报应 | Graverobber's Retribution | 陷阱 | During each of your Standby Phases, inflict 100 points of damage to your opponent's Life Points for each of your opponent's monsters that have been removed from play. |
| 人海战术 | Human-Wave Tactics | 陷阱 | Once per turn, during the End Phase, if your Level 2 or lower Normal Monster(s) was destroyed by battle this turn: Special Summon Level 2 or lower Normal Monsters from your Deck, equal to the number of your Level 2 or lower Normal Monsters destroyed by battle this turn. |
| 垃圾睡眠 | Junk Sleep | 陷阱 | During the End Phase: You can change all monsters you control to face-down Defense Position. |
| 噩梦之迷宫 | Labyrinth of Nightmare | 陷阱 | Once per turn, during the End Phase: Change the battle positions of all face-up monsters the turn player controls. |
| 生命吸收装置 | Life Absorbing Machine | 陷阱 | During your Standby Phase, gain Life Points equal to half of the total Life Points you paid during your last turn. |
| 过去的影像 | Past Image | 陷阱 | During the next Standby Phase, it returns to the opponent's side of the field in the same Battle Position. |
| 神速之具足 | Swiftstrike Armor | 陷阱 | During your Draw Phase, each time you draw a "Six Samurai" Monster Card(s): You can reveal it; Special Summon it. |
| 天下统一 | Unification | 陷阱 | Once per turn, during each player's Standby Phase: The turn player declares a Level from among the face-up monsters they control, then sends all face-up monsters they control with a different Level to the Graveyard. |

## 还没有覆盖的卡，缺的是什么

这一阶段建模了回合玩家的一个回合，对手可以用陷阱卡、速攻魔法和手坑响应，双方的怪兽可以有诱发效果、从场上发动的诱发即时效果，回合玩家的怪兽可以有起动效果，对手可以在回合玩家召唤怪兽之际把召唤无效；留在场上的魔法陷阱卡的持续效果只建模了攻击力 / 守备力的修正、不能攻击和束缚。下面这些机制加进模型之后，可以覆盖更多的卡：

| 缺少的机制 | 涉及的卡 |
|---|---|
| 其他通常魔法、速攻魔法、通常陷阱、反击陷阱的效果（召唤无效的其他写法、回到手卡、表示形式变更的其他写法、其他代价……） | 2778 张 |
| 留在场上的卡的其他持续效果（永续、装备、场地魔法，永续陷阱） | 1553 张 |
| 额外卡组的怪兽的其他素材写法（「卡名不同的怪兽」「包含……的怪兽」「效果怪兽」……）、其他效果（其他召唤条件、取除超量素材之后的其他效果、看连接标记的效果……） | 2046 张 |
| 其他有效果的仪式怪兽，其他仪式魔法（别的写法、仪式召唤收录不了的怪兽、解放墓地的怪兽……） | 207 张 |
| 灵摆效果（灵摆区的卡的效果；没有灵摆效果的灵摆怪兽已经收录） | 386 张 |
| 其他效果怪兽的效果（其他诱发效果、起动效果、诱发即时效果、永续效果……） | 5318 张 |
