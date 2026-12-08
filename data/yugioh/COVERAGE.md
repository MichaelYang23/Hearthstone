# 游戏王：Lean 模型覆盖了哪些真实卡牌

**由 `scripts/import_yugioh.py generate` 生成，请不要手动修改。**

数据日期 2026-12-05。`YuGiOh/RealCards.lean` 收录了 898 张卡，占全部 14470 张卡（同一张卡的不同密码算一张）的 6.2%。只收录模型能**精确**表示的卡：判断标准是英文效果文本，而不是人工挑选。

## 收录的卡

| 种类 | 收录 | 这一种类共有 | 条件 |
|---|---|---|---|
| 通常怪兽 | 687 | 706 | 不含灵摆怪兽（灵摆效果和灵摆召唤还没有建模） |
| 效果怪兽 | 104 | 6353 | 效果文本的每一句都是贯穿 / 直接攻击 / 两次攻击的固定写法，或者整段符合一个手坑、诱发效果、起动效果、诱发即时效果的模板 |
| 魔法卡 | 86 | 2837 | 通常、速攻、永续、装备、场地魔法：效果文本整段符合一个模板 |
| 陷阱卡 | 21 | 2105 | 通常、反击、永续陷阱：效果文本整段符合一个模板 |

### 效果怪兽

| 卡名 | 英文名 | 等级 | 攻 / 守 | 能力 |
|---|---|---|---|---|
| 咬噬龙 | Bitelon | 6 | 2400 / 1000 | 贯穿 |
| 暗黑三角怪鸟龙 | Dark Driceratops | 6 | 2400 / 1500 | 贯穿 |
| 元素英雄 金刃侠 | Elemental HERO Bladedge | 7 | 2600 / 1800 | 贯穿 |
| 守墓的长枪兵 | Gravekeeper's Spear Soldier | 4 | 1500 / 1000 | 贯穿 |
| 隼骑士 | Hayabusa Knight | 3 | 1000 / 700 | 两次攻击 |
| 人造人7号 | Jinzo #7 | 2 | 500 / 400 | 直接攻击 |
| 枪兵龙人 | Lancer Dragonute | 4 | 1500 / 1800 | 贯穿 |
| 长枪鳞虫 | Lancer Lindwurm | 4 | 1800 / 1200 | 贯穿 |
| 百足虫 | Leghul | 1 | 300 / 350 | 直接攻击 |
| 猛进的剑角兽 | Mad Sword Beast | 4 | 1400 / 1200 | 贯穿 |
| 魔法灯 | Mystic Lamp | 1 | 400 / 300 | 直接攻击 |
| 梦魇马 | Nightmare Horse | 2 | 500 / 400 | 直接攻击 |
| 巨口 | Ooguchi | 1 | 300 / 250 | 直接攻击 |
| 幻兽 野角驼鹿 | Phantom Beast Wild-Horn | 4 | 1700 / 0 | 贯穿 |
| 女王的影武者 | Queen's Double | 1 | 350 / 300 | 直接攻击 |
| 彩虹花 | Rainbow Flower | 2 | 400 / 500 | 直接攻击 |
| 剑角甲虫 | Saber Beetle | 6 | 2400 / 600 | 贯穿 |
| 异形的从者 | Servant of Catabolism | 3 | 700 / 500 | 直接攻击 |
| 未知青蛙 | Submarine Frog | 2 | 1200 / 600 | 贯穿 |
| 双头猛兽 | Twinheaded Beast | 6 | 1700 / 1900 | 两次攻击 |

### 手坑

| 卡名 | 英文名 | 等级 | 攻 / 守 | 时点 | `Effect` |
|---|---|---|---|---|---|
| 栗子球 | Kuriboh | 1 | 300 / 200 | 伤害计算时 | `.noBattleDamage` |
| 速攻稻草人 | Swift Scarecrow | 1 | 0 / 0 | 对方怪兽宣言直接攻击时 | `.negateAttack true .none` |

### 诱发效果怪兽

| 卡名 | 英文名 | 等级 | 攻 / 守 | 时点 | `TrigEffect` | 选发 | 1 回合 1 次 | 会错过时点 |
|---|---|---|---|---|---|---|---|---|
| 热辣辣弓手 | Achacha Archer | 3 | 1200 / 600 | 通常召唤、反转召唤成功时 | `.damage 500 0` |  |  |  |
| 武器召唤师 | Arsenal Summoner | 4 | 1600 / 1600 | 反转 | `.search { series := some "Guardian", sort := .any, except := ["精灵剑士", "守城的翼龙", "翼龙", "冥界的番人", "可靠的守护者"] } false` |  |  |  |
| 子狸 当当 | Baby Raccoon Tantan | 2 | 0 / 800 | 反转 | `.summonCard true { races := [.beast], minLevel := 2, maxLevel := 2, except := ["子狸 当当"] } none` |  |  |  |
| 植物少女 | Botanical Girl | 3 | 1300 / 1100 | 从场上送去墓地时 | `.search { races := [.plant], maxDef := some 1000 } false` | 是 |  | 是 |
| 雷电哥哥 | Brohunder | 4 | 900 / 400 | 通常召唤成功时 | `.search { attrs := [.light], races := [.thunder], minLevel := 4, maxLevel := 4, except := ["雷电哥哥"] } false` | 是 |  | 是 |
| 星圣·毕宿五 | Constellar Aldebaran | 3 | 1300 / 800 | 通常召唤成功时 | `.summonCard false { series := some "Constellar", minLevel := 3, maxLevel := 3 } none` | 是 |  | 是 |
| 星圣·牛宿二 | Constellar Algiedi | 4 | 1600 / 1400 | 通常召唤成功时 | `.summonCard false { series := some "Constellar", minLevel := 4, maxLevel := 4 } none` | 是 |  | 是 |
| 星圣·外屏七 | Constellar Alrescha | 6 | 2200 / 1200 | 通常召唤成功时 | `.summonCard false { series := some "Constellar" } (some .defense)` | 是 |  | 是 |
| 星圣·娄宿一 | Constellar Sheratan | 3 | 700 / 1900 | 通常召唤成功时 | `.search { series := some "Constellar" } false` | 是 |  | 是 |
| 星圣·角宿一 | Constellar Virgo | 5 | 2300 / 1600 | 通常召唤成功时 | `.summonCard false { series := some "Constellar", minLevel := 5, maxLevel := 5 } (some .defense)` | 是 |  | 是 |
| 壁虱宝宝 | Danipon | 2 | 600 / 600 | 被战斗破坏送去墓地时 | `.search { races := [.insect], maxDef := some 1000 } false` | 是 |  | 是 |
| 深海歌后 | Deep Sea Diva | 2 | 200 / 400 | 通常召唤成功时 | `.summonCard true { races := [.seaSerpent], maxLevel := 3 } none` | 是 |  | 是 |
| 魔犬 八鬼犬 | Doomdog Octhros | 3 | 800 / 800 | 从场上送去墓地时 | `.search { races := [.fiend], minLevel := 8, maxLevel := 8 } false` |  | 按卡名 |  |
| 进化虫·半甲齿龟 | Evoltile Odonto | 2 | 500 / 1200 | 通常召唤成功时 | `.summonCard false { series := some "Evolsaur" } none` | 是 |  | 是 |
| 进化虫·西洛仙蜥 | Evoltile Westlo | 3 | 700 / 1900 | 反转 | `.summonCard true { series := some "Evolsaur" } none` |  |  |  |
| 蜻蜓 | Flying Kamakiri #1 | 4 | 1400 / 900 | 被战斗破坏送去墓地时 | `.summonCard true { attrs := [.wind], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 宝石犰狳 | Gem-Armadillo | 4 | 1700 / 500 | 通常召唤成功时 | `.search { series := some "Gem-Knight" } false` | 是 |  | 是 |
| 次世代搜索员 | Genex Searcher | 4 | 1600 / 400 | 被战斗破坏送去墓地时 | `.summonCard true { series := some "Genex", maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 巨大老鼠 | Giant Rat | 4 | 1400 / 1450 | 被战斗破坏送去墓地时 | `.summonCard true { attrs := [.earth], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 遗式术师·艾莉娅儿 | Gishki Ariel | 4 | 1000 / 1800 | 反转 | `.search { series := some "Gishki" } false` | 是 |  |  |
| 蟑螂宝宝 | Gokipon | 2 | 800 / 800 | 被战斗破坏送去墓地时 | `.search { races := [.insect], maxAtk := some 1500 } false` | 是 |  | 是 |
| 守墓的侦察者 | Gravekeeper's Spy | 4 | 1200 / 2000 | 反转 | `.summonCard true { series := some "Gravekeeper's", maxAtk := some 1500 } none` |  |  |  |
| 玄武召唤士 | Green Turtle Summoner | 3 | 400 / 1500 | 反转 | `.destroyMonster { side := some .opp, faceDown := true }` |  |  |  |
| 游击风筝 | Guerilla Kite | 4 | 1600 / 200 | 从场上送去墓地时 | `.damage 500 0` |  | 按卡名 |  |
| 共鸣虫 | Howling Insect | 3 | 1200 / 1300 | 被战斗破坏送去墓地时 | `.summonCard true { races := [.insect], maxAtk := some 1500 } none` | 是 |  | 是 |
| 名工 虎铁 | Iron Blacksmith Kotetsu | 2 | 500 / 500 | 反转 | `.search { sort := .spell (some .equip) } false` |  |  |  |
| 食人虫 | Man-Eater Bug | 2 | 450 / 600 | 反转 | `.destroyMonster { faceDown := true }` |  |  |  |
| 假面龙 | Masked Dragon | 3 | 1400 / 1100 | 被战斗破坏送去墓地时 | `.summonCard true { races := [.dragon], maxAtk := some 1500 } none` | 是 |  | 是 |
| 地雷石人 | Mine Golem | 3 | 1000 / 1900 | 被战斗破坏送去墓地时 | `.damage 500 0` |  |  |  |
| 母灰熊 | Mother Grizzly | 4 | 1400 / 1000 | 被战斗破坏送去墓地时 | `.summonCard true { attrs := [.water], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 杀人番茄 | Mystic Tomato | 4 | 1400 / 1100 | 被战斗破坏送去墓地时 | `.summonCard true { attrs := [.dark], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 执着的老魔术师 | Old Vindictive Magician | 2 | 450 / 600 | 反转 | `.destroyMonster { side := some .opp, faceDown := true }` |  |  |  |
| 幻影魔术士 | Phantom Magician | 3 | 600 / 700 | 被战斗破坏送去墓地时 | `.summonCard true { series := some "HERO", maxAtk := some 1000 } (some .defense)` | 是 |  | 是 |
| 剧毒木乃伊 | Poison Mummy | 4 | 1000 / 1800 | 反转 | `.damage 500 0` |  |  |  |
| 金字塔龟 | Pyramid Turtle | 4 | 1200 / 1400 | 被战斗破坏送去墓地时 | `.summonCard true { races := [.zombie], maxDef := some 2000 } none` | 是 |  | 是 |
| 真次世代破碎机 | R-Genex Crusher | 2 | 800 / 800 | 通常召唤成功时 | `.search { series := some "R-Genex", minLevel := 4, maxLevel := 4 } false` | 是 |  | 是 |
| 真次世代锅炉人 | R-Genex Magma | 3 | 1000 / 200 | 通常召唤成功时 | `.search { series := some "R-Genex", minLevel := 2, maxLevel := 2 } false` | 是 |  | 是 |
| 真次世代涡轮人 | R-Genex Turbo | 4 | 1500 / 1300 | 通常召唤成功时 | `.search { series := some "Genex", minLevel := 1, maxLevel := 1 } false` | 是 |  | 是 |
| 三眼怪 | Sangan | 3 | 1000 / 600 | 从场上送去墓地时 | `.search { maxAtk := some 1500 } true` |  | 按卡名 |  |
| 紫炎的足轻 | Shien's Footsoldier | 2 | 700 / 300 | 被战斗破坏送去墓地时 | `.summonCard true { series := some "Six Samurai", maxLevel := 3 } none` | 是 |  | 是 |
| 光辉天使 | Shining Angel | 4 | 1400 / 800 | 被战斗破坏送去墓地时 | `.summonCard true { attrs := [.light], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 光天使 天翼 | Star Seraph Scout | 4 | 1200 / 1800 | 通常召唤成功时 | `.summonCard false { series := some "Star Seraph" } none` | 是 |  | 是 |
| 奴隶猿 | Test Ape | 2 | 700 / 300 | 被战斗破坏送去墓地时 | `.summonCard true { series := some "Gladiator Beast", maxLevel := 4 } none` | 是 |  | 是 |
| 铁皮金鱼 | Tin Goldfish | 4 | 800 / 2000 | 通常召唤成功时 | `.summonCard false { minLevel := 4, maxLevel := 4 } none` | 是 |  | 是 |
| 三叉戟战士 | Trident Warrior | 4 | 1800 / 1200 | 通常召唤成功时 | `.summonCard false { minLevel := 3, maxLevel := 3 } none` | 是 |  | 是 |
| 飞碟龟 | UFO Turtle | 4 | 1400 / 1200 | 被战斗破坏送去墓地时 | `.summonCard true { attrs := [.fire], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 飞碟机人 | UFOroid | 6 | 1200 / 1200 | 被战斗破坏送去墓地时 | `.summonCard true { races := [.machine], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 破面龙 | Unmasked Dragon | 3 | 1400 / 1100 | 被战斗破坏送去墓地时 | `.summonCard true { races := [.wyrm], maxDef := some 1500 } none` | 是 |  | 是 |
| 荒野的女战士 | Warrior Lady of the Wasteland | 4 | 1100 / 1200 | 被战斗破坏送去墓地时 | `.summonCard true { attrs := [.earth], races := [.warrior], maxAtk := some 1500 } (some .attack)` | 是 |  | 是 |
| 发条蜜蜂 | Wind-Up Honeybee | 1 | 100 / 300 | 被战斗破坏送去墓地时 | `.summonCard true { series := some "Wind-Up", maxLevel := 4 } none` | 是 |  | 是 |
| 黑森林的魔女 | Witch of the Black Forest | 4 | 1100 / 1200 | 从场上送去墓地时 | `.search { maxDef := some 1500 } true` |  | 按卡名 |  |
| 阿波克立普斯异虫 | Worm Apocalypse | 1 | 300 / 200 | 反转 | `.destroySpellTrap` |  |  |  |
| 卡尔塔罗斯异虫 | Worm Cartaros | 4 | 1200 / 500 | 反转 | `.search { races := [.reptile], series := some "Worm", maxLevel := 4 } false` |  |  |  |
| XX-剑士 埃默斯布莱德 | XX-Saber Emmersblade | 3 | 1300 / 800 | 被战斗破坏送去墓地时 | `.summonCard true { series := some "X-Saber", maxLevel := 4 } none` | 是 |  | 是 |

### 起动效果怪兽

| 卡名 | 英文名 | 等级 | 攻 / 守 | 代价 | `IgnEffect` | 1 回合 1 次 | 发动的回合不能攻击 |
|---|---|---|---|---|---|---|---|
| 亚马逊射手 | Amazoness Archer | 4 | 1400 / 1000 | 解放 2 只 `{ faceDown := true }` | `.trig (.damage 1200 0)` |  |  |
| 水伶女·龙鱼 | Aquaactress Arowana | 6 | 2000 / 2000 |  | `.trig (.search { series := some "Aquaactress" } false)` | 是 |  |
| 水伶女·灯鱼 | Aquaactress Tetra | 1 | 300 / 300 |  | `.trig (.search { series := some "Aquarium", sort := .any } false)` | 是 |  |
| 黑龙之雏 | Black Dragon's Chick | 1 | 800 / 500 | 这张卡 | `.trig (.summonCard false { name := some "真红眼黑龙" } none)` |  |  |
| 加农炮兵 | Cannon Soldier | 4 | 1400 / 1300 | 解放 1 只 `{ faceDown := true }` | `.trig (.damage 500 0)` |  |  |
| 大型加农炮兵 | Cannon Soldier MK-2 | 5 | 1900 / 1200 | 解放 2 只 `{ faceDown := true }` | `.trig (.damage 1500 0)` |  |  |
| 弹射龟 | Catapult Turtle | 5 | 1000 / 2000 | 解放 1 只 `{ faceDown := true }` | `.halfTributeAtk` | 是 |  |
| 急匆匆弓手 | Chachaka Archer | 6 | 1200 / 1800 |  | `.trig .destroySpellTrap` | 是 |  |
| 深海清道鲎 | Deep Sweeper | 4 | 1600 / 1300 | 这张卡 | `.trig .destroySpellTrap` |  |  |
| 入魔鬼灯人 | Evilswarm O'lantern | 4 | 1650 / 1250 | 这张卡 | `.trig (.destroyMonster { side := some .opp })` |  |  |
| 流氓佣兵部队 | Exiled Force | 4 | 1000 / 1000 | 这张卡 | `.trig (.destroyMonster { faceDown := true })` |  |  |
| 正义的同伴 海马侠 | Kaibaman | 3 | 200 / 700 | 这张卡 | `.trig (.summonCard false { name := some "青眼白龙" } none)` |  |  |
| 孤火花 | Lonefire Blossom | 3 | 500 / 1400 | 解放 1 只 `{ races := [.plant] }` | `.trig (.summonCard true { races := [.plant] } none)` | 是 |  |
| 凤凰花种 | Phoenixian Seed | 2 | 800 / 0 | 这张卡 | `.trig (.summonCard false { name := some "凤凰石蒜花" } none)` |  |  |
| 光子蜥蜴 | Photon Lizard | 3 | 900 / 1200 | 这张卡 | `.trig (.search { series := some "Photon", maxLevel := 4 } false)` | 按卡名 |  |
| 惑星探查车 | Planet Pathfinder | 4 | 1000 / 1000 | 这张卡 | `.trig (.search { sort := .spell (some .field) } false)` |  |  |
| 圣音女祭司 | Shadowpriestess of Ohm | 4 | 1700 / 1600 | 解放 1 只 `{ attrs := [.dark] }` | `.trig (.damage 800 0)` |  |  |
| 超传导恐兽 | Super Conductor Tyranno | 8 | 3300 / 1400 | 解放 1 只 `{ faceDown := true }` | `.trig (.damage 1000 0)` | 是 | 是 |
| 创世者的化身 | The Creator Incarnate | 4 | 1600 / 1500 | 这张卡 | `.trig (.summonCard false { name := some "创世神" } none)` |  |  |
| 三眼死灵 | Three-Eyed Ghost | 3 | 900 / 800 | 这张卡 | `.trig (.search { attrs := [.dark], minLevel := 10, maxLevel := 10 } false)` | 按卡名 |  |

### 诱发即时效果怪兽

| 卡名 | 英文名 | 等级 | 攻 / 守 | 时点 | `Effect` | 代价 | 1 回合 1 次 | 条件 |
|---|---|---|---|---|---|---|---|---|
| 陷阱处理班 A组 | A-Team: Trap Disposal Unit | 2 | 300 / 400 | 对方发动陷阱卡时 | `.negateActivation false` | 解放这张卡 |  |  |
| 死灵骑士 | Doomcaliber Knight | 4 | 1900 / 1800 | 怪兽的效果发动时 | `.negateActivation false` | 解放这张卡 |  |  |
| 风魔神-修迦 | Kazejin | 7 | 2400 / 2200 | 伤害计算时 | `.zeroAttacker` |  | 是 | 对方回合、这张卡被攻击时 |
| 核成守护者 | Koa'ki Meiru Guardian | 4 | 1900 / 1200 | 怪兽的效果发动时 | `.negateActivation false` | 解放这张卡 |  |  |
| 魔力吸收球体 | Maryokutai | 3 | 900 / 900 | 对方发动魔法卡时 | `.negateActivation false` | 解放这张卡 |  | 对方回合 |
| 雷魔神-桑迦 | Sanga of the Thunder | 7 | 2600 / 2200 | 伤害计算时 | `.zeroAttacker` |  | 是 | 对方回合、这张卡被攻击时 |
| 水魔神-斯迦 | Suijin | 7 | 2500 / 2400 | 伤害计算时 | `.zeroAttacker` |  | 是 | 对方回合、这张卡被攻击时 |
| 零点守卫士 | Zero Gardna | 4 | 0 / 0 | 没有条件 | `.waboku` | 解放这张卡 |  |  |

### 魔法卡

| 卡名 | 英文名 | 种类 | `Effect` | 代价 | 持续效果 | 1 回合 1 张 |
|---|---|---|---|---|---|---|
| 酸雨 | Acidic Downpour | 场地魔法 | `.nothing` |  | `.stats { attrs := [.earth] } 0 500 400 0` |  |
| 古之规则 | Ancient Rules | 通常魔法 | `.summonCard false { minLevel := 5, normal := true } none` |  |  |  |
| 一骑加势 | Back-Up Rider | 通常魔法 | `.pump 1500` |  |  |  |
| 堕天使的追放 | Banishment of the Darklords | 通常魔法 | `.search { series := some "Darklord", sort := .any, except := ["堕天使的追放"] } false` |  |  | 是 |
| 猛兽之齿 | Beast Fangs | 装备魔法 | `.attach { races := [.beast] }` |  | `.stats {} 300 0 300 0` |  |
| 蓝色药剂 | Blue Medicine | 通常魔法 | `.gainLP 400` |  |  |  |
| 篝火 | Bonfire | 通常魔法 | `.search { races := [.pyro], maxLevel := 4 } false` |  |  | 是 |
| 月之书 | Book of Moon | 速攻魔法 | `.toFaceDown` |  |  |  |
| 秘术之书 | Book of Secret Arts | 装备魔法 | `.attach { races := [.spellcaster] }` |  | `.stats {} 300 0 300 0` |  |
| 折断的竹光 | Broken Bamboo Sword | 装备魔法 | `.attach {}` |  | `.stats {} 0 0 0 0` |  |
| 灼热之枪 | Burning Spear | 装备魔法 | `.attach { attrs := [.fire] }` |  | `.stats {} 400 0 0 200` |  |
| 宇宙旋风 | Cosmic Cyclone | 速攻魔法 | `.removeSpellTrap true` | `.payLP 1000` |  |  |
| 暗能量 | Dark Energy | 装备魔法 | `.attach { races := [.fiend] }` |  | `.stats {} 300 0 300 0` |  |
| 黑洞 | Dark Hole | 通常魔法 | `.destroyMonsters true true` |  |  |  |
| 治疗之神 迪安·凯特 | Dian Keto the Cure Master | 通常魔法 | `.gainLP 1000` |  |  |  |
| 龙之秘宝 | Dragon Treasure | 装备魔法 | `.attach { races := [.dragon] }` |  | `.stats {} 300 0 300 0` |  |
| E-紧急呼唤 | E - Emergency Call | 通常魔法 | `.search { series := some "Elemental HERO" } false` |  |  |  |
| 电击鞭 | Electro-Whip | 装备魔法 | `.attach { races := [.thunder] }` |  | `.stats {} 300 0 300 0` |  |
| 精灵之光 | Elf's Light | 装备魔法 | `.attach { attrs := [.light] }` |  | `.stats {} 400 0 0 200` |  |
| 流星直击 | Fairy Meteor Crush | 装备魔法 | `.attach {}` |  | `.stats {} 0 0 0 0 true` |  |
| 火刑 | Final Flame | 通常魔法 | `.damage 600 0` |  |  |  |
| 随风翼 | Follow Wind | 装备魔法 | `.attach { races := [.wingedBeast] }` |  | `.stats {} 300 0 300 0` |  |
| 森 | Forest | 场地魔法 | `.nothing` |  | `.stats { races := [.insect, .beast, .plant, .beastWarrior] } 200 0 200 0` |  |
| 化石调查 | Fossil Dig | 通常魔法 | `.search { races := [.dinosaur], maxLevel := 6 } false` |  |  |  |
| 大地力量 | Gaia Power | 场地魔法 | `.nothing` |  | `.stats { attrs := [.earth] } 500 0 0 400` |  |
| 剑斗训练所 | Gladiator Proving Ground | 通常魔法 | `.search { series := some "Gladiator Beast", maxLevel := 4 } false` |  |  |  |
| 哥布林的秘药 | Goblin's Secret Remedy | 通常魔法 | `.gainLP 600` |  |  |  |
| 突风之扇 | Gust Fan | 装备魔法 | `.attach { attrs := [.wind] }` |  | `.stats {} 400 0 0 200` |  |
| 鹰身女妖的羽毛扫 | Harpie's Feather Duster | 通常魔法 | `.destroySpellTraps false true` |  |  |  |
| 大风暴 | Heavy Storm | 通常魔法 | `.destroySpellTraps true true` |  |  |  |
| 召集之圣刻印 | Hieratic Seal of Convocation | 通常魔法 | `.search { series := some "Hieratic" } false` |  |  |  |
| 超力之圣刻印 | Hieratic Seal of Supremacy | 通常魔法 | `.summonCard false { series := some "Hieratic" } none` |  |  |  |
| 火球 | Hinotama | 通常魔法 | `.damage 500 0` |  |  |  |
| 附火器的机甲铠 | Insect Armor with Laser Cannon | 装备魔法 | `.attach { races := [.insect] }` |  | `.stats {} 700 0 0 0` |  |
| 除虫网 | Insect Barrier | 永续魔法 | `.nothing` |  | `.noAttack { races := [.insect], side := some .opp }` |  |
| 觉醒 | Invigoration | 装备魔法 | `.attach { attrs := [.earth] }` |  | `.stats {} 400 0 0 200` |  |
| 侏罗纪世界 | Jurassic World | 场地魔法 | `.nothing` |  | `.stats { races := [.dinosaur] } 300 0 300 0` |  |
| 镭射炮机甲铠 | Laser Cannon Armor | 装备魔法 | `.attach { races := [.insect] }` |  | `.stats {} 300 0 300 0` |  |
| 传说之剑 | Legendary Sword | 装备魔法 | `.attach { races := [.warrior] }` |  | `.stats {} 300 0 300 0` |  |
| 光芒冲击 | Luminous Spark | 场地魔法 | `.nothing` |  | `.stats { attrs := [.light] } 500 0 0 400` |  |
| 机械改造工厂 | Machine Conversion Factory | 装备魔法 | `.attach { races := [.machine] }` |  | `.stats {} 300 0 300 0` |  |
| 磁力召唤圆 LV2 | Magnet Circle LV2 | 通常魔法 | `.summonCard false { races := [.machine], maxLevel := 2 } none` |  |  |  |
| 冰结界的纹章 | Medallion of the Ice Barrier | 通常魔法 | `.search { series := some "Ice Barrier" } false` |  |  |  |
| 和平使者 | Messenger of Peace | 永续魔法 | `.nothing` |  | `.noAttack { minAtk := 1500 }` |  |
| 燃烧熔岩 | Molten Destruction | 场地魔法 | `.nothing` |  | `.stats { attrs := [.fire] } 500 0 0 400` |  |
| 死者苏生 | Monster Reborn | 通常魔法 | `.reborn false` |  |  |  |
| 山 | Mountain | 场地魔法 | `.nothing` |  | `.stats { races := [.dragon, .wingedBeast, .thunder] } 200 0 200 0` |  |
| 暗黑地带 | Mystic Plasma Zone | 场地魔法 | `.nothing` |  | `.stats { attrs := [.dark] } 500 0 0 400` |  |
| 魔性之月 | Mystical Moon | 装备魔法 | `.attach { races := [.beastWarrior] }` |  | `.stats {} 300 0 300 0` |  |
| 旋风 | Mystical Space Typhoon | 速攻魔法 | `.removeSpellTrap false` |  |  |  |
| 昼夜的大火灾 | Ookazi | 通常魔法 | `.damage 800 0` |  |  |  |
| 光子引导 | Photon Lead | 速攻魔法 | `.summonCard false { attrs := [.light], maxLevel := 4 } (some .attack)` |  |  |  |
| 强欲之壶 | Pot of Greed | 通常魔法 | `.draw 2` |  |  |  |
| 波塞冬之力 | Power of Kaishin | 装备魔法 | `.attach { races := [.aqua] }` |  | `.stats {} 300 0 300 0` |  |
| 过早的埋葬 | Premature Burial | 装备魔法 | `.reborn true` | `.payLP 800` |  |  |
| 雷击 | Raigeki | 通常魔法 | `.destroyMonsters false true` |  |  |  |
| 雷鸣 | Raimei | 通常魔法 | `.damage 300 0` |  |  |  |
| 虹之桥梁 | Rainbow Bridge | 通常魔法 | `.search { series := some "Crystal", sort := .spellTrap } false` |  |  |  |
| 体温上升 | Raise Body Heat | 装备魔法 | `.attach { races := [.dinosaur] }` |  | `.stats {} 300 0 300 0` |  |
| 红色药剂 | Red Medicine | 通常魔法 | `.gainLP 500` |  |  |  |
| 增援 | Reinforcement of the Army | 通常魔法 | `.search { races := [.warrior], maxLevel := 4 } false` |  |  |  |
| 呼唤共鸣者 | Resonator Call | 通常魔法 | `.search { series := some "Resonator" } false` |  |  |  |
| 沙漠风暴 | Rising Air Current | 场地魔法 | `.nothing` |  | `.stats { attrs := [.wind] } 500 0 0 400` |  |
| 突进 | Rush Recklessly | 速攻魔法 | `.pump 700` |  |  |  |
| 飞龙炎 | Salamandra | 装备魔法 | `.attach { attrs := [.fire] }` |  | `.stats {} 700 0 0 0` |  |
| 假种子 | Seed of Deception | 速攻魔法 | `.summonCard false { races := [.plant], maxLevel := 2 } none` |  |  |  |
| 紫炎的狼烟 | Shien's Smoke Signal | 通常魔法 | `.search { series := some "Six Samurai", maxLevel := 3 } false` |  |  |  |
| 光之城 | Shine Palace | 装备魔法 | `.attach { attrs := [.light] }` |  | `.stats {} 700 0 0 0` |  |
| 银之弓矢 | Silver Bow and Arrow | 装备魔法 | `.attach { races := [.fairy] }` |  | `.stats {} 300 0 300 0` |  |
| 草原 | Sogen | 场地魔法 | `.nothing` |  | `.stats { races := [.warrior, .beastWarrior] } 200 0 200 0` |  |
| 天使的鲜血 | Soul of the Pure | 通常魔法 | `.gainLP 800` |  |  |  |
| 火星 | Sparks | 通常魔法 | `.damage 200 0` |  |  |  |
| 奥义之魔导书 | Spellbook of Secrets | 通常魔法 | `.search { series := some "Spellbook", sort := .any, except := ["奥义之魔导书"] } false` |  |  | 是 |
| 钢甲壳 | Steel Shell | 装备魔法 | `.attach { attrs := [.water] }` |  | `.stats {} 400 0 0 200` |  |
| 『守备』封禁 | Stop Defense | 通常魔法 | `.toAttack` |  |  |  |
| 召唤师的技艺 | Summoner's Art | 通常魔法 | `.search { minLevel := 5, normal := true } false` |  |  |  |
| 暗之破神剑 | Sword of Dark Destruction | 装备魔法 | `.attach { attrs := [.dark] }` |  | `.stats {} 400 0 0 200` |  |
| 星球改造 | Terraforming | 通常魔法 | `.search { sort := .spell (some .field) } false` |  |  |  |
| 卡通目录 | Toon Table of Contents | 通常魔法 | `.search { series := some "Toon", sort := .any } false` |  |  |  |
| 火炎地狱 | Tremendous Fire | 通常魔法 | `.damage 1000 500` |  |  |  |
| 海 | Umi | 场地魔法 | `.nothing` |  | `.stats { races := [.fish, .seaSerpent, .thunder, .aqua] } 200 0 200 0`<br>`.stats { races := [.machine, .pyro] } 0 200 0 200` |  |
| 水世界 | Umiiruka | 场地魔法 | `.nothing` |  | `.stats { attrs := [.water] } 500 0 0 400` |  |
| 魔菌 | Vile Germs | 装备魔法 | `.attach { races := [.plant] }` |  | `.stats {} 300 0 300 0` |  |
| 荒野 | Wasteland | 场地魔法 | `.nothing` |  | `.stats { races := [.dinosaur, .zombie, .rock] } 200 0 200 0` |  |
| 暗 | Yami | 场地魔法 | `.nothing` |  | `.stats { races := [.fiend, .spellcaster] } 200 0 200 0`<br>`.stats { races := [.fairy] } 0 200 0 200` |  |
| 混沌护盾 | Yellow Luster Shield | 永续魔法 | `.nothing` |  | `.stats { side := some .mine } 0 0 300 0` |  |

### 陷阱卡

| 卡名 | 英文名 | 种类 | 时点 | `Effect` | 代价 | 持续效果 | 1 回合 1 张 |
|---|---|---|---|---|---|---|---|
| 活死人的呼声 | Call of the Haunted | 永续陷阱 | 没有条件 | `.reborn true` |  |  |  |
| 魔宫的贿赂 | Dark Bribe | 反击陷阱 | 对方发动魔法、陷阱卡时 | `.negateActivation true` |  |  |  |
| 邪恶防护罩 -暗黑之力- | Dark Mirror Force | 通常陷阱 | 对方怪兽宣言攻击时 | `.massRemoval false true` |  |  |  |
| 次元幽闭 | Dimensional Prison | 通常陷阱 | 对方怪兽宣言攻击时 | `.removeAttacker true 0` |  |  |  |
| 天罚 | Divine Wrath | 反击陷阱 | 怪兽的效果发动时 | `.negateActivation false` | `.discard` |  |  |
| 吸收盾 | Draining Shield | 通常陷阱 | 对方怪兽宣言攻击时 | `.negateAttack false .heal` |  |  |  |
| 超重力网 | Gravity Bind | 永续陷阱 | 没有条件 | `.nothing` |  | `.noAttack { minLevel := 4 }` |  |
| 魔法筒 | Magic Cylinder | 通常陷阱 | 对方怪兽宣言攻击时 | `.negateAttack false .damage` |  |  |  |
| 魔法干扰阵 | Magic Jammer | 反击陷阱 | 魔法卡发动时 | `.negateActivation false` | `.discard` |  |  |
| 神圣防护罩 -反射镜力- | Mirror Force | 通常陷阱 | 对方怪兽宣言攻击时 | `.massRemoval true false` |  |  |  |
| 攻击无力化 | Negate Attack | 反击陷阱 | 对方怪兽宣言攻击时 | `.negateAttack true .none` |  |  |  |
| 叠返 | Pulling the Rug | 反击陷阱 | 通常召唤时发动的怪兽效果发动时 | `.negateActivation false` |  |  |  |
| 无偿交换 | Recall | 反击陷阱 | 对方发动怪兽的效果时 | `.negateActivation true` |  |  |  |
| 炸裂装甲 | Sakuretsu Armor | 通常陷阱 | 对方怪兽宣言攻击时 | `.removeAttacker false 0` |  |  |  |
| 盗贼的七道具 | Seven Tools of the Bandit | 反击陷阱 | 陷阱卡发动时 | `.negateActivation false` | `.payLP 1000` |  |  |
| 暗之咒缚 | Shadow Spell | 永续陷阱 | 没有条件 | `.attach { side := some .opp }` |  | `.bind 700` |  |
| 六芒星之咒缚 | Spellbinding Circle | 永续陷阱 | 没有条件 | `.attach { side := some .opp, faceDown := true }` |  | `.bind 0` |  |
| 威吓之咆哮 | Threatening Roar | 通常陷阱 | 没有条件 | `.noAttacks` |  |  |  |
| 落穴 | Trap Hole | 通常陷阱 | 对方通常召唤、反转召唤攻击力 1000 以上的怪兽时 | `.destroySummoned` |  |  |  |
| 毒蝎的陷阱 | Trap of the Poisonous Scorpion | 通常陷阱 | 对方怪兽宣言直接攻击时 | `.removeAttacker false 300` |  |  |  |
| 和睦的使者 | Waboku | 通常陷阱 | 没有条件 | `.waboku` |  |  |  |

## 还没有覆盖的卡，缺的是什么

这一阶段建模了回合玩家的一个回合，对手可以用陷阱卡、速攻魔法和手坑响应，双方的怪兽可以有诱发效果、从场上发动的诱发即时效果，回合玩家的怪兽可以有起动效果；留在场上的魔法陷阱卡的持续效果只建模了攻击力 / 守备力的修正、不能攻击和束缚。下面这些机制加进模型之后，可以覆盖更多的卡：

| 缺少的机制 | 涉及的卡 |
|---|---|
| 其他通常魔法、速攻魔法、通常陷阱、反击陷阱的效果（无效召唤、回到手卡、其他代价……） | 3151 张 |
| 留在场上的卡的其他持续效果（永续、装备、场地魔法，永续陷阱） | 1684 张 |
| 额外卡组的召唤（融合、同调、超量、连接） | 2224 张 |
| 仪式召唤 | 245 张 |
| 灵摆 | 392 张 |
| 其他效果怪兽的效果（其他诱发效果、起动效果、诱发即时效果、永续效果……） | 6249 张 |
