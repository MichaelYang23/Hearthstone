# 真实卡牌覆盖率

**由 `scripts/import_cards.py generate` 生成，请不要手动修改。**

数据：HearthstoneJSON，游戏版本 258741，共 8342 张可收藏卡牌。
另外保存了 266 个衍生物（可收藏卡牌和英雄技能按身材和名字提到的不可收藏随从，比如「召唤一个 2/2 的侍从」），收录的卡牌和英雄技能用到其中 70 个。

## 总览

| 类型 | 卡牌数 | 已收录 |
|---|---|---|
| 随从 | 4832 | 732 |
| 法术 | 2349 | 284 |
| 英雄 | 845 | 0 |
| 武器 | 251 | 38 |
| 地标 | 65 | 0 |

已收录 1054 张（707 个定义；同一张卡的不同版本合并成一个定义）：随从 732 张，法术 278 张，武器 38 张，随机法术 6 张。其中连击 24 张，抉择 40 张，奥秘 27 张，光环随从 20 张，过载 38 张，发现 35 张，沉默 22 张。

## 下一步加什么机制

### 只差一个关键词的随从

这些随从的描述只有关键词（可能再加一个已支持的战吼或亡语），而且恰好有一个关键词引擎还不支持。
实现这个关键词，最多能多收录这么多张（卡牌还要通过其余检查，比如机制标签与描述一致）：

| 关键词 | 卡牌数 |
|---|---|
| Magnetic | 12 |
| Tradeable | 6 |
| Echo | 5 |
| Starship Piece | 3 |
| Prepare | 2 |
| Nature Spell Damage +3 | 1 |
| Colossal +1 | 1 |
| Miniaturize | 1 |
| Gigantify | 1 |
| Colossal +4 | 1 |

### 未收录的随从、法术和武器带有的机制

未收录的随从、法术和武器共 6378 张。下表按卡牌数排序（一张卡可以带多个机制）。另有 5688 张不带未支持的机制标签，只是描述没有匹配到模板。

| 机制 | 卡牌数 |
|---|---|
| `TRADEABLE` | 55 |
| `INFUSE` | 52 |
| `SPELLBURST` | 43 |
| `OUTCAST` | 36 |
| `AFFECTED_BY_SPELL_POWER` | 34 |
| `CORRUPT` | 31 |
| `QUEST` | 30 |
| `INSPIRE` | 27 |
| `MAGNETIC` | 26 |
| `COLOSSAL` | 24 |
| `HONORABLE_KILL` | 22 |
| `START_OF_GAME_KEYWORD` | 21 |
| `DREDGE` | 21 |
| `FORGE` | 20 |
| `FRENZY` | 19 |
| `MINIATURIZE` | 19 |
| `ENRAGED` | 18 |
| `MANATHIRST` | 18 |
| `InvisibleDeathrattle` | 17 |
| `EXCAVATE` | 17 |
| `CANT_ATTACK` | 16 |
| `QUICKDRAW` | 16 |
| `STARSHIP_PIECE` | 16 |
| `ECHO` | 15 |
| `OVERKILL` | 15 |
| `TITAN` | 12 |
| `TWINSPELL` | 11 |
| `OVERHEAL` | 10 |
| `SIDE_QUEST` | 9 |
| `FORGETFUL` | 8 |

### 最常见的描述模板（数字记作 N）

| 描述 | 卡牌数 |
|---|---|
| Spell Damage +N | 10 |
| Deathrattle: Summon a random N-Cost minion. | 6 |
| Lifesteal Deal N damage to a minion. | 6 |
| Battlecry: Return a friendly minion from the battlefield to your hand. | 5 |
| Can't attack. | 5 |
| Has +N Attack while damaged. | 5 |
| Battlecry: Give your weapon +N Attack. | 5 |
| Deathrattle: Get a Coin. | 5 |
| Deathrattle: Deal N damage to a random enemy. | 5 |
| Battlecry: Give a random minion in your hand +N/+N. | 5 |
| Battlecry: Freeze an enemy. | 5 |
| Taunt Has +N Attack during your opponent's turn. | 5 |
| Taunt Battlecry: Deal N damage to this minion. | 5 |
| Copy N cards in your opponent's deck and add them to your hand. | 4 |
| Battlecry: Deal N damage to a minion and give it +N Attack. | 4 |
| Deal N damage to two random enemy minions. | 4 |
| At the end of your turn, give another random friendly minion +N Attack. | 4 |
| Deal N damage to a minion and N damage to adjacent ones. | 4 |
| Freeze any character damaged by this minion. | 4 |
| ALL minions cost (N) more. | 4 |
| Battlecry: Deal N damage randomly split between all other characters. | 4 |
| Battlecry: Swap the Attack and Health of a minion. | 4 |
| Battlecry: Destroy your opponent's weapon. | 4 |
| Battlecry: If you're holding a Dragon, deal N damage. | 4 |
| Battlecry: Deal N damage to all other minions. | 4 |
| Gain N Armor. Summon a random N-Cost minion. | 4 |
| Battlecry: Give all minions in your hand +N/+N. | 4 |
| Deathrattle: If it's your opponent's turn, summon a N/N Ghoul. | 4 |
| Rush. After this attacks and kills a minion, it may attack again. | 4 |
| Battlecry: Give N random friendly minions of different minion types +N/+N. | 4 |

## 英雄技能

快照里保存了各职业的基本英雄技能和它们的升级版，共 22 个，收录了 18 个。

| 英雄技能 | 中文名 | 英文名 | 费用 | 描述 | id |
|---|---|---|---|---|---|
| `HeroPowers.armorUp` | 全副武装！ | Armor Up! | 2 | 获得2点护甲值。 | HERO_01bp |
| `HeroPowers.tankUp` | 铜墙铁壁！ | Tank Up! | 2 | 获得4点护甲值。 | HERO_01bp2 |
| 未收录 | 图腾召唤 | Totemic Call | 2 | 随机召唤一个基础图腾。 | HERO_02bp |
| 未收录 | 图腾崇拜 | Totemic Slam | 2 | 召唤一个你想要的图腾。 | HERO_02bp2 |
| `HeroPowers.daggerMastery` | 匕首精通 | Dagger Mastery | 2 | 装备一把1/2的匕首。 | HERO_03bp |
| `HeroPowers.poisonedDaggers` | 浸毒匕首 | Poisoned Daggers | 2 | 装备一把2/2的匕首。 | HERO_03bp2 |
| `HeroPowers.reinforce` | 援军 | Reinforce | 2 | 召唤一个1/1的白银之手新兵。 | HERO_04bp |
| `HeroPowers.theSilverHand` | 白银之手 | The Silver Hand | 2 | 召唤两个1/1的白银之手新兵。 | HERO_04bp2 |
| `HeroPowers.steadyShot` | 稳固射击 | Steady Shot | 2 | 对敌方英雄造成2点伤害。 | HERO_05bp |
| `HeroPowers.ballistaShot` | 弩炮射击 | Ballista Shot | 2 | 对敌方英雄造成3点伤害。 | HERO_05bp2 |
| `HeroPowers.shapeshift` | 变形 | Shapeshift | 2 | 本回合+1攻击力。+1护甲值。 | HERO_06bp |
| `HeroPowers.direShapeshift` | 恐怖变形 | Dire Shapeshift | 2 | 本回合+2攻击力。+2护甲值。 | HERO_06bp2 |
| `HeroPowers.lifeTap` | 生命分流 | Life Tap | 2 | 抽一张牌并受到2点伤害。 | HERO_07bp |
| `HeroPowers.soulTap` | 灵魂分流 | Soul Tap | 2 | 抽一张牌。 | HERO_07bp2 |
| `HeroPowers.fireblast` | 火焰冲击 | Fireblast | 2 | 造成1点伤害。 | HERO_08bp |
| `HeroPowers.fireblastRank2` | 二级火焰冲击 | Fireblast Rank 2 | 2 | 造成2点伤害。 | HERO_08bp2 |
| `HeroPowers.lesserHeal` | 次级治疗术 | Lesser Heal | 2 | 恢复2点生命值。 | HERO_09bp |
| `HeroPowers.heal` | 治疗术 | Heal | 2 | 恢复4点生命值。 | HERO_09bp2 |
| `HeroPowers.demonClaws` | 恶魔之爪 | Demon Claws | 1 | 在本回合中+1攻击力。 | HERO_10bp |
| `HeroPowers.demonsBite` | 恶魔之咬 | Demon's Bite | 1 | 在本回合中+2攻击力。 | HERO_10bp2 |
| 未收录 | 食尸鬼冲锋 | Ghoul Charge | 2 | 召唤一个1/1并具有冲锋的食尸鬼。它会在回合结束时死亡。 | HERO_11bp |
| 未收录 | 食尸鬼狂暴 | Ghoul Frenzy | 2 | 召唤一个2/1并具有冲锋的食尸鬼。它会在回合结束时死亡。 | HERO_11bp2 |

## 已收录的卡牌

图片链接指向 HearthstoneJSON 的卡图（仓库里不保存图片）。

| Lean 定义 | 中文名 | 英文名 | 费用 | 身材 | 描述 | 卡牌 id |
|---|---|---|---|---|---|---|
| `ancientTotem` | 远古图腾 | Ancient Totem | 0 | 0/3 |  | [TTN_710](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TTN_710.png) |
| `backstab` | 背刺 | Backstab | 0 | 法术 | 对一个未受伤的随从造成2点伤害。 | [CORE_CS2_072](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_072.png) [CS2_072](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_072.png) [VAN_CS2_072](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_072.png) |
| `beakeredLightning` | 瓶装闪电 | Beakered Lightning | 0 | 法术 | 对所有随从造成1点伤害。过载：（2） | [BOT_246](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_246.png) |
| `circleOfHealing` | 治疗之环 | Circle of Healing | 0 | 法术 | 为所有随从恢复4点生命值。 | [EX1_621](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_621.png) [VAN_EX1_621](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_621.png) |
| `counterfeitCoin` | 伪造的幸运币 | Counterfeit Coin | 0 | 法术 | 在本回合中，获得一个法力水晶。 | [CFM_630](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_630.png) |
| `deskImp` | 课桌小鬼 | Desk Imp | 0 | 1/1 |  | [SCH_145](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_145.png) |
| `desperatePrayer` | 绝望祷言 | Desperate Prayer | 0 | 法术 | 为双方英雄恢复5点生命值。 | [BAR_309](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_309.png) |
| `innervate` | 激活 | Innervate | 0 | 法术 | 在本回合中，获得一个法力水晶。 | [CORE_EX1_169](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_169.png) [EX1_169](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_169.png) |
| `innervate_vanilla` | 激活 | Innervate | 0 | 法术 | 在本回合中，获得两个法力水晶。 | [VAN_EX1_169](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_169.png) |
| `moonfire` | 月火术 | Moonfire | 0 | 法术 | 造成1点伤害。 | [CS2_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_008.png) [VAN_CS2_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_008.png) [Core_CS2_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/Core_CS2_008.png) |
| `murlocTinyfin` | 鱼人宝宝 | Murloc Tinyfin | 0 | 1/1 |  | [LOEA10_3](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOEA10_3.png) [CORE_LOEA10_3](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_LOEA10_3.png) |
| `pounce` | 飞扑 | Pounce | 0 | 法术 | 在本回合中，使你的英雄获得+2攻击力。 | [TRL_243](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_243.png) [CORE_TRL_243](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_TRL_243.png) |
| `regenerate` | 再生 | Regenerate | 0 | 法术 | 恢复3点生命值。 | [TRL_128](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_128.png) |
| `sacrificialPact` | 牺牲契约 | Sacrificial Pact | 0 | 法术 | 消灭一个友方恶魔，为你的英雄恢复5点生命值。 | [NEW1_003](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_003.png) |
| `sacrificialPact_vanilla` | 牺牲契约 | Sacrificial Pact | 0 | 法术 | 消灭一个恶魔，为你的英雄恢复5点生命值。 | [VAN_NEW1_003](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_003.png) |
| `silence` | 沉默 | Silence | 0 | 法术 | 沉默一个随从。 | [EX1_332](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_332.png) [VAN_EX1_332](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_332.png) |
| `snowflipperPenguin` | 雪鳍企鹅 | Snowflipper Penguin | 0 | 1/1 |  | [ICC_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_023.png) [CORE_ICC_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_023.png) |
| `staticShock` | 静电震击 | Static Shock | 0 | 法术 | 对一个随从造成1点伤害。在本回合中，使你的英雄获得+1攻击力。 | [TIME_218](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TIME_218.png) |
| `targetDummy` | 活动假人 | Target Dummy | 0 | 0/2 | 嘲讽 | [GVG_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_093.png) |
| `wisp` | 小精灵 | Wisp | 0 | 1/1 |  | [CS2_231](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_231.png) [CORE_CS2_231](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_231.png) |
| `wisp_vanilla` | 小精灵 | Wisp | 0 | 1/1 |  | [VAN_CS2_231](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_231.png) |
| `abusiveSergeant` | 叫嚣的中士 | Abusive Sergeant | 1 | 1/1 | 战吼：在本回合中，使一个随从获得+2攻击力。 | [CORE_CS2_188](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_188.png) [CS2_188](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_188.png) |
| `abusiveSergeant_vanilla` | 叫嚣的中士 | Abusive Sergeant | 1 | 2/1 | 战吼：在本回合中，使一个随从获得+2攻击力。 | [VAN_CS2_188](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_188.png) |
| `acherusVeteran` | 阿彻鲁斯老兵 | Acherus Veteran | 1 | 2/1 | 战吼：使一个友方随从获得+1攻击力。 | [ICC_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_092.png) [CORE_ICC_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_092.png) |
| `acupuncture` | 针灸 | Acupuncture | 1 | 法术 | 对双方英雄造成4点伤害。 | [VAC_419](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAC_419.png) |
| `airElemental` | 空气元素 | Air Elemental | 1 | 3/1 | 扰魔 | [UNG_019](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_019.png) [Core_UNG_019](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/Core_UNG_019.png) |
| `arcaneMissiles` | 奥术飞弹 | Arcane Missiles | 1 | 法术 | 造成3点伤害，随机分配到所有敌人身上。 | [EX1_277](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_277.png) [VAN_EX1_277](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_277.png) |
| `arcaneShot` | 奥术射击 | Arcane Shot | 1 | 法术 | 造成2点伤害。 | [CORE_DS1_185](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_DS1_185.png) [DS1_185](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DS1_185.png) [VAN_DS1_185](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_DS1_185.png) |
| `argentSquire` | 银色侍从 | Argent Squire | 1 | 1/1 | 圣盾 | [EX1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_008.png) [VAN_EX1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_008.png) [CORE_EX1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_008.png) |
| `barkskin` | 树皮术 | Barkskin | 1 | 法术 | 使一个随从获得+3生命值。获得3点护甲值。 | [LOOT_047](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_047.png) |
| `battlefiend` | 战斗邪犬 | Battlefiend | 1 | 1/2 | 在你的英雄攻击后，获得+1攻击力。 | [CORE_BT_351](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_351.png) [BT_351](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_351.png) |
| `beamingSidekick` | 欢快的同伴 | Beaming Sidekick | 1 | 1/2 | 战吼：使一个友方随从获得+2生命值。 | [CORE_ULD_191](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ULD_191.png) [ULD_191](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_191.png) |
| `bladedCultist` | 执刃教徒 | Bladed Cultist | 1 | 1/2 | 连击：获得+1/+1。 | [OG_070](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_070.png) [CORE_OG_070](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_OG_070.png) |
| `blazingBattlemage` | 灼光战斗法师 | Blazing Battlemage | 1 | 2/2 |  | [DRG_239](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_239.png) |
| `blessingOfMight` | 力量祝福 | Blessing of Might | 1 | 法术 | 使一个随从获得+3攻击力。 | [CS2_087](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_087.png) [VAN_CS2_087](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_087.png) |
| `bloatray` | 膨水鳐 | Bloatray | 1 | 1/2 | 剧毒 | [BE_193](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BE_193.png) |
| `bloodclaw` | 血爪 | Bloodclaw | 1 | 武器 2/2 | 战吼：对你的英雄造成5点伤害。 | [TRL_543](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_543.png) |
| `brazenZealot` | 英勇狂热者 | Brazen Zealot | 1 | 2/1 | 每当你召唤一个随从，获得+1攻击力。 | [ULD_145](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_145.png) |
| `candleshot` | 蜡烛弓 | Candleshot | 1 | 武器 1/3 | 你的英雄在攻击时免疫。 | [LOOT_222](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_222.png) [CORE_LOOT_222](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_LOOT_222.png) |
| `claw` | 爪击 | Claw | 1 | 法术 | 使你的英雄获得2点护甲值，并在本回合中获得+2攻击力。 | [CS2_005](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_005.png) [VAN_CS2_005](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_005.png) |
| `coldBlood` | 冷血 | Cold Blood | 1 | 法术 | 使一个随从获得+2攻击力；连击：改为获得+4攻击力。 | [CS2_073](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_073.png) [VAN_CS2_073](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_073.png) |
| `critterCaretaker` | 小动物看护者 | Critter Caretaker | 1 | 2/2 | 在你的回合结束时，为双方英雄各恢复3点生命值。 | [EDR_971](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EDR_971.png) |
| `crystalPower` | 水晶之力 | Crystal Power | 1 | 法术 | 抉择：对一个随从造成2点伤害；或者恢复5点生命值。 | [DAL_350](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_350.png) |
| `crystallizer` | 晶化师 | Crystallizer | 1 | 1/3 | 战吼：对你的英雄造成5点伤害。获得5点护甲值。 | [BOT_447](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_447.png) |
| `darkPact` | 黑暗契约 | Dark Pact | 1 | 法术 | 消灭一个友方随从。为你的英雄恢复8点生命值。 | [LOOT_017](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_017.png) |
| `deadscaleKnight` | 死鳞骑士 | Deadscale Knight | 1 | 1/1 | 吸血 | [ICC_220](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_220.png) [CORE_ICC_220](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_220.png) |
| `devastate` | 毁灭打击 | Devastate | 1 | 法术 | 对一个受伤的随从造成4点伤害。 | [TRL_321](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_321.png) |
| `direMole` | 厄运鼹鼠 | Dire Mole | 1 | 1/3 |  | [LOOT_258](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_258.png) |
| `divineStrength` | 神圣之力 | Divine Strength | 1 | 法术 | 使一个随从获得+1/+2。 | [OG_223](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_223.png) |
| `druidOfTheReef` | 暗礁德鲁伊 | Druid of the Reef | 1 | 1/1 | 抉择：变形成为3/1并具有突袭的鲨鱼；或者变形成为1/3并具有嘲讽的海龟。 | [DED_001](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DED_001.png) |
| `dustDevil` | 尘魔 | Dust Devil | 1 | 3/1 | 风怒，过载：（2） | [EX1_243](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_243.png) |
| `dustDevil_vanilla` | 尘魔 | Dust Devil | 1 | 3/1 | 风怒，过载：（2） | [VAN_EX1_243](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_243.png) |
| `earthShock` | 大地震击 | Earth Shock | 1 | 法术 | 沉默一个随从，然后对其造成1点伤害。 | [EX1_245](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_245.png) [VAN_EX1_245](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_245.png) |
| `elvenArcher` | 精灵弓箭手 | Elven Archer | 1 | 1/1 | 战吼：造成1点伤害。 | [CORE_CS2_189](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_189.png) [CS2_189](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_189.png) [VAN_CS2_189](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_189.png) |
| `emeraldReaver` | 翡翠掠夺者 | Emerald Reaver | 1 | 2/1 | 战吼：对每个英雄造成1点伤害。 | [UNG_803](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_803.png) |
| `emeraldSkytalon` | 翡翠天爪枭 | Emerald Skytalon | 1 | 2/1 | 突袭 | [LEG_CS3_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LEG_CS3_037.png) [CS3_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS3_037.png) |
| `enchantedRaven` | 魔法乌鸦 | Enchanted Raven | 1 | 2/2 |  | [KAR_300](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_300.png) [CORE_KAR_300](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_KAR_300.png) |
| `eterniumRover` | 恒金巡游者 | Eternium Rover | 1 | 1/3 | 每当本随从受到伤害，获得2点护甲值。 | [BOT_059](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_059.png) |
| `execute` | 斩杀 | Execute | 1 | 法术 | 消灭一个受伤的敌方随从。 | [CORE_CS2_108](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_108.png) [CS2_108](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_108.png) [VAN_CS2_108](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_108.png) |
| `faithfulLumi` | 可靠的灯泡 | Faithful Lumi | 1 | 1/1 | 战吼：使一个友方机械获得+1/+1。 | [BOT_079](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_079.png) |
| `filletfighter` | 鱼排斗士 | Filletfighter | 1 | 3/1 | 战吼：造成1点伤害。 | [TSC_963](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TSC_963.png) |
| `flameImp` | 烈焰小鬼 | Flame Imp | 1 | 3/2 | 战吼：对你的英雄造成3点伤害。 | [CORE_EX1_319](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_319.png) [EX1_319](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_319.png) [VAN_EX1_319](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_319.png) |
| `flashHeal` | 快速治疗 | Flash Heal | 1 | 法术 | 恢复5点生命值。 | [CORE_AT_055](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_AT_055.png) [AT_055](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_055.png) |
| `focusedWill` | 专注意志 | Focused Will | 1 | 法术 | 沉默一个随从，然后使其获得+3生命值。 | [CS3_027](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS3_027.png) [CORE_CS3_027](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS3_027.png) |
| `frazzledFreshman` | 疲倦的大一新生 | Frazzled Freshman | 1 | 1/4 |  | [SCH_137](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_137.png) |
| `frostShock` | 冰霜震击 | Frost Shock | 1 | 法术 | 对一个敌方角色造成1点伤害，并使其冻结。 | [CS2_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_037.png) [VAN_CS2_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_037.png) |
| `ghostlyStrike` | 鬼魅攻击 | Ghostly Strike | 1 | 法术 | 造成1点伤害。连击：抽一张牌。 | [RLK_573](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_573.png) |
| `goblinBomb` | 地精炸弹 | Goblin Bomb | 1 | 0/2 | 亡语：对敌方英雄造成2点伤害。 | [BOT_031](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_031.png) |
| `goldshireFootman` | 闪金镇步兵 | Goldshire Footman | 1 | 1/2 | 嘲讽 | [CS1_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS1_042.png) [VAN_CS1_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS1_042.png) |
| `grimRally` | 残酷集结 | Grim Rally | 1 | 法术 | 消灭一个友方随从。使你的所有随从获得+1/+1。 | [TRL_249](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_249.png) |
| `grimoireOfSacrifice` | 牺牲魔典 | Grimoire of Sacrifice | 1 | 法术 | 消灭一个友方随从。对所有敌方随从造成2点伤害。 | [BAR_910](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_910.png) |
| `grimscaleOracle` | 暗鳞先知 | Grimscale Oracle | 1 | 1/1 | 你的其他鱼人拥有+1攻击力。 | [EX1_508](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_508.png) |
| `hiddenWisdom` | 隐秘的智慧 | Hidden Wisdom | 1 | 法术 | 奥秘：当你的对手在一回合中使用三张牌后，抽两张牌。 | [GIL_903](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_903.png) |
| `holySmite` | 神圣惩击 | Holy Smite | 1 | 法术 | 对一个随从造成3点伤害。 | [CORE_CS1_130](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS1_130.png) [CS1_130](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS1_130.png) |
| `holySmite_vanilla` | 神圣惩击 | Holy Smite | 1 | 法术 | 造成2点伤害。 | [VAN_CS1_130](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS1_130.png) |
| `icyTouch` | 冰冷触摸 | Icy Touch | 1 | 法术 | 对一个敌人造成2点伤害，并使其冻结。 | [RLK_038](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_038.png) |
| `ironHide` | 铜皮铁甲 | Iron Hide | 1 | 法术 | 获得5点护甲值。 | [UNG_923](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_923.png) |
| `koboldLibrarian` | 狗头人图书管理员 | Kobold Librarian | 1 | 2/1 | 战吼： 抽一张牌。对你的英雄造成2点伤害。 | [LOOT_014](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_014.png) |
| `labPartner` | 研究伙伴 | Lab Partner | 1 | 1/3 | 法术伤害+1 | [SCH_310](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_310.png) |
| `leperGnome` | 麻风侏儒 | Leper Gnome | 1 | 2/1 | 亡语：对敌方英雄造成2点伤害。 | [EX1_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_029.png) [VAN_EX1_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_029.png) |
| `lightningBolt` | 闪电箭 | Lightning Bolt | 1 | 法术 | 造成3点伤害，过载：（1） | [CORE_EX1_238](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_238.png) [EX1_238](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_238.png) [VAN_EX1_238](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_238.png) |
| `lightsJustice` | 圣光的正义 | Light's Justice | 1 | 武器 1/4 |  | [CS2_091](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_091.png) [VAN_CS2_091](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_091.png) |
| `lightwarden` | 圣光护卫者 | Lightwarden | 1 | 1/2 | 每当一个角色获得治疗，便获得+2攻击力。 | [EX1_001](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_001.png) |
| `lightwarden_vanilla` | 圣光护卫者 | Lightwarden | 1 | 1/2 | 每当一个角色获得治疗，便获得+2攻击力。 | [VAN_EX1_001](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_001.png) |
| `livingRoots` | 活体根须 | Living Roots | 1 | 法术 | 抉择：造成2点伤害；或者召唤两个1/1的树苗。 | [CORE_AT_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_AT_037.png) [AT_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_037.png) |
| `manaWyrm` | 法力浮龙 | Mana Wyrm | 1 | 1/3 | 每当你施放一个法术，便获得+1攻击力。 | [NEW1_012](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_012.png) [VAN_NEW1_012](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_012.png) [WON_031](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_031.png) |
| `markOfTheLotus` | 玉莲印记 | Mark of the Lotus | 1 | 法术 | 使你所有的随从获得+1/+1。 | [CFM_614](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_614.png) |
| `mecharoo` | 机械袋鼠 | Mecharoo | 1 | 1/1 | 亡语：召唤一个1/1的机械袋鼠宝宝。 | [BOT_445](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_445.png) |
| `mistressOfMixtures` | 亡灵药剂师 | Mistress of Mixtures | 1 | 2/2 | 亡语：为每个英雄恢复4点生命值。 | [CFM_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_120.png) [CORE_CFM_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CFM_120.png) |
| `murlocRaider` | 鱼人袭击者 | Murloc Raider | 1 | 2/1 |  | [CS2_168](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_168.png) [VAN_CS2_168](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_168.png) |
| `murmy` | 鱼人木乃伊 | Murmy | 1 | 1/1 | 复生 | [CORE_ULD_723](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ULD_723.png) [ULD_723](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_723.png) |
| `neverSurrender` | 永不屈服 | Never Surrender! | 1 | 法术 | 奥秘：当你的对手施放一个法术时，使你的所有随从获得+2生命值。 | [DAL_570](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_570.png) |
| `nobleSacrifice` | 崇高牺牲 | Noble Sacrifice | 1 | 法术 | 奥秘：当一个敌人攻击时，召唤一个2/1的防御者，并使其成为攻击的目标。 | [EX1_130](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_130.png) [CORE_EX1_130](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_130.png) |
| `nobleSacrifice_vanilla` | 崇高牺牲 | Noble Sacrifice | 1 | 法术 | 奥秘：当一个敌人攻击时，召唤一个2/1的防御者，并使其成为攻击的目标。 | [VAN_EX1_130](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_130.png) |
| `northshireCleric` | 北郡牧师 | Northshire Cleric | 1 | 1/3 | 每当一个随从获得治疗时，抽一张牌。 | [CS2_235](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_235.png) [VAN_CS2_235](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_235.png) [CORE_CS2_235](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_235.png) |
| `noviceZapper` | 电击学徒 | Novice Zapper | 1 | 3/2 | 法术伤害+1 过载：（1） | [CS3_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS3_007.png) |
| `ominousNightmares` | 凶险梦魇 | Ominous Nightmares | 1 | 法术 | 抉择：对所有随从造成1点伤害；或者使一个受伤的随从获得+2/+2。 | [EDR_570](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EDR_570.png) |
| `onTheHunt` | 搜寻猎物 | On the Hunt | 1 | 法术 | 造成1点伤害。召唤一个1/1的獒犬。 | [OG_061](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_061.png) |
| `partyFiend` | 派对邪犬 | Party Fiend | 1 | 1/1 | 战吼：召唤两只1/1的邪能兽。对你的英雄造成3点伤害。 | [VAC_940](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAC_940.png) |
| `pitSnake` | 深渊巨蟒 | Pit Snake | 1 | 2/1 | 剧毒 | [LOE_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOE_010.png) |
| `popUpBook` | 立体书 | Pop-Up Book | 1 | 法术 | 造成2点伤害。召唤两只0/1并具有嘲讽的青蛙。 | [TOY_508](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TOY_508.png) |
| `possessedVillager` | 着魔村民 | Possessed Villager | 1 | 1/1 | 亡语：召唤一个1/1的暗影兽。 | [OG_241](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_241.png) [CORE_OG_241](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_OG_241.png) |
| `potionVendor` | 药水商人 | Potion Vendor | 1 | 1/1 | 战吼：为所有友方角色恢复2点生命值。 | [DAL_544](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_544.png) |
| `powerWordShield` | 真言术：盾 | Power Word: Shield | 1 | 法术 | 使一个随从获得+2生命值。抽一张牌。 | [CORE_CS2_004](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_004.png) [CS2_004](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_004.png) [VAN_CS2_004](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_004.png) |
| `primordialWyrm` | 始生浮龙 | Primordial Wyrm | 1 | 2/1 | 在你使用一张随从牌后，获得+1生命值。 | [BE_255](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BE_255.png) |
| `radiance` | 圣光闪耀 | Radiance | 1 | 法术 | 为你的英雄恢复5点生命值。 | [EX1_192](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_192.png) |
| `rainOfFire` | 火焰之雨 | Rain of Fire | 1 | 法术 | 对所有角色造成1点伤害。 | [DRG_206](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_206.png) |
| `reinforcementRallier` | 进击的募援官 | Reinforcement Rallier | 1 | 2/2 | 扰魔 | [CATA_558](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CATA_558.png) |
| `renew` | 复苏 | Renew | 1 | 法术 | 恢复3点生命值。发现一张法术牌。 | [BT_252](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_252.png) |
| `righteousProtector` | 正义保护者 | Righteous Protector | 1 | 1/1 | 嘲讽 圣盾 | [CORE_ICC_038](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_038.png) [ICC_038](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_038.png) |
| `riskySkipper` | 冒进的艇长 | Risky Skipper | 1 | 1/3 | 在你使用一张随从牌后，对所有随从造成1点伤害。 | [YOD_022](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/YOD_022.png) |
| `runicEgg` | 符文蛋 | Runic Egg | 1 | 0/2 | 亡语：抽一张牌。 | [KAR_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_029.png) |
| `sanguineSoldier` | 血色士兵 | Sanguine Soldier | 1 | 2/1 | 圣盾。战吼：对你的英雄造成2点伤害。 | [RLK_921](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_921.png) |
| `saroniteTaskmaster` | 萨隆铁矿监工 | Saronite Taskmaster | 1 | 2/3 | 亡语：为你的对手召唤一个0/3并具有嘲讽的自由的矿工。 | [TRL_363](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_363.png) |
| `scarabKeychain` | 甲虫钥匙链 | Scarab Keychain | 1 | 1/1 | 战吼：发现一张法力值消耗为（2）的卡牌。 | [TOY_006](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TOY_006.png) |
| `servantOfZuramat` | 祖拉玛特的仆从 | Servant of Zuramat | 1 | 1/2 | 战吼： 沉默一个随从。 | [BE_228](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BE_228.png) |
| `shadowbomber` | 暗影投弹手 | Shadowbomber | 1 | 3/1 | 战吼：对每个英雄造成3点伤害。 | [GVG_009](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_009.png) [WON_062](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_062.png) |
| `shadowhoofSlayer` | 影蹄杀手 | Shadowhoof Slayer | 1 | 2/1 | 战吼：在本回合中，使你的英雄获得+1攻击力。 | [BT_142](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_142.png) |
| `shamblingChow` | 蹒跚的肉用僵尸 | Shambling Chow | 1 | 2/3 | 突袭。亡语：对你的英雄造成4点伤害。 | [NX2_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NX2_024.png) |
| `shieldbearer` | 持盾卫士 | Shieldbearer | 1 | 0/4 | 嘲讽 | [EX1_405](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_405.png) |
| `shieldbearer_vanilla` | 持盾卫士 | Shieldbearer | 1 | 0/4 | 嘲讽 | [VAN_EX1_405](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_405.png) |
| `sinisterStrike` | 影袭 | Sinister Strike | 1 | 法术 | 对敌方英雄造成3点伤害。 | [CS2_075](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_075.png) [VAN_CS2_075](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_075.png) [CORE_CS2_075](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_075.png) |
| `sinstoneTotem` | 罪碑图腾 | Sinstone Totem | 1 | 0/3 | 在你的回合结束时，获得+1生命值。 | [REV_839](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/REV_839.png) [CORE_REV_839](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_REV_839.png) |
| `sowTheSoil` | 播种施肥 | Sow the Soil | 1 | 法术 | 抉择：使你的所有随从获得+1攻击力；或者召唤一个2/2的树人。 | [SW_422](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SW_422.png) |
| `spymistress` | 间谍女郎 | Spymistress | 1 | 3/1 | 潜行 | [CORE_BT_701](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_701.png) [BT_701](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_701.png) |
| `stonetuskBoar` | 石牙野猪 | Stonetusk Boar | 1 | 1/1 | 冲锋 | [CS2_171](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_171.png) [VAN_CS2_171](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_171.png) |
| `stormsWrath` | 风暴狂怒 | Storm's Wrath | 1 | 法术 | 使你的所有随从获得+1/+1。过载：（1） | [DRG_215](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_215.png) |
| `swampLeech` | 沼泽水蛭 | Swamp Leech | 1 | 2/1 | 吸血 | [CORE_GIL_558](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GIL_558.png) [GIL_558](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_558.png) |
| `swordAndBoard` | 剑盾猛攻 | Sword and Board | 1 | 法术 | 对一个随从造成2点伤害。获得2点护甲值。 | [BT_233](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_233.png) |
| `tentacleOfNzoth` | 恩佐斯的触须 | Tentacle of N'Zoth | 1 | 1/1 | 亡语：对所有随从造成1点伤害。 | [OG_151](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_151.png) |
| `timberWolf` | 森林狼 | Timber Wolf | 1 | 1/2 | 你的其他野兽拥有+1攻击力。 | [DS1_175](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DS1_175.png) |
| `timberWolf_vanilla` | 森林狼 | Timber Wolf | 1 | 1/1 | 你的其他野兽拥有+1攻击力。 | [VAN_DS1_175](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_DS1_175.png) |
| `tournamentAttendee` | 赛场观众 | Tournament Attendee | 1 | 2/1 | 嘲讽 | [AT_097](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_097.png) |
| `tracking` | 追踪术 | Tracking | 1 | 法术 | 从你的牌库中发现一张牌。 | [CORE_DS1_184](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_DS1_184.png) [DS1_184](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DS1_184.png) |
| `voidwalker` | 虚空行者 | Voidwalker | 1 | 1/3 | 嘲讽 | [CS2_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_065.png) [VAN_CS2_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_065.png) [CORE_CS2_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_065.png) |
| `voodooDoctor` | 巫医 | Voodoo Doctor | 1 | 2/1 | 战吼： 恢复2点生命值。 | [CORE_EX1_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_011.png) [EX1_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_011.png) [VAN_EX1_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_011.png) |
| `waxElemental` | 蜡油元素 | Wax Elemental | 1 | 0/2 | 嘲讽 圣盾 | [LOOT_117](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_117.png) |
| `whirlwind` | 旋风斩 | Whirlwind | 1 | 法术 | 对所有随从造成1点伤害。 | [EX1_400](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_400.png) [VAN_EX1_400](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_400.png) [CORE_EX1_400](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_400.png) |
| `worgenInfiltrator` | 狼人渗透者 | Worgen Infiltrator | 1 | 2/1 | 潜行 | [CORE_EX1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_010.png) [EX1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_010.png) [VAN_EX1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_010.png) |
| `wretchedTiller` | 失心农夫 | Wretched Tiller | 1 | 1/1 | 每当本随从攻击时，对敌方英雄造成2点伤害。 | [ICC_468](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_468.png) [CORE_ICC_468](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_468.png) |
| `youngDragonhawk` | 幼龙鹰 | Young Dragonhawk | 1 | 1/1 | 风怒 | [CS2_169](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_169.png) [VAN_CS2_169](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_169.png) |
| `zombieChow` | 肉用僵尸 | Zombie Chow | 1 | 2/3 | 亡语：为敌方英雄恢复5点生命值。 | [FP1_001](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FP1_001.png) |
| `amphibiousElixir` | 两栖药剂 | Amphibious Elixir | 2 | 法术 | 恢复5点生命值。发现一张法术牌。 | [WW_080](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WW_080.png) |
| `ancestralKnowledge` | 先祖知识 | Ancestral Knowledge | 2 | 法术 | 抽两张牌。过载：（1） | [AT_053](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_053.png) [CORE_AT_053](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_AT_053.png) |
| `annoyOTron` | 吵吵机器人 | Annoy-o-Tron | 2 | 1/2 | 嘲讽 圣盾 | [CORE_GVG_085](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_085.png) [GVG_085](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_085.png) |
| `anodizedRoboCub` | 电镀机械熊仔 | Anodized Robo Cub | 2 | 2/2 | 嘲讽，抉择： +1攻击力；或者+1生命值。 | [GVG_030](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_030.png) |
| `arcaneExplosion` | 魔爆术 | Arcane Explosion | 2 | 法术 | 对所有敌方随从造成1点伤害。 | [CS2_025](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_025.png) [VAN_CS2_025](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_025.png) |
| `arcaneServant` | 奥术仆从 | Arcane Servant | 2 | 2/3 |  | [DAL_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_092.png) |
| `armorsmith` | 铸甲师 | Armorsmith | 2 | 1/4 | 每当一个友方随从受到伤害，便获得1点护甲值。 | [EX1_402](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_402.png) [VAN_EX1_402](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_402.png) [CORE_EX1_402](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_402.png) |
| `attorneyAtMaw` | 噬渊律师 | Attorney-at-Maw | 2 | 1/3 | 抉择：沉默一个随从；或者使一个随从在本回合中获得免疫。 | [MAW_025](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/MAW_025.png) [CORE_MAW_025](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_MAW_025.png) |
| `bash` | 怒袭 | Bash | 2 | 法术 | 造成3点伤害。获得3点护甲值。 | [CORE_AT_064](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_AT_064.png) [AT_064](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_064.png) |
| `battlewornVanguard` | 历战先锋 | Battleworn Vanguard | 2 | 2/2 | 在你的英雄攻击后，召唤两只1/1的邪翼蝠。 | [AV_118](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AV_118.png) |
| `bilefinTidehunter` | 怒鳍猎潮者 | Bilefin Tidehunter | 2 | 2/1 | 战吼：召唤一个1/1并具有嘲讽的软泥怪。 | [OG_156](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_156.png) |
| `bloodboundImp` | 血缚小鬼 | Bloodbound Imp | 2 | 2/5 | 每当本随从攻击时，对你的英雄造成2点伤害。 | [SW_084](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SW_084.png) [CORE_FIX_SW_084](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_FIX_SW_084.png) |
| `bloodfenRaptor` | 血沼迅猛龙 | Bloodfen Raptor | 2 | 3/2 |  | [CS2_172](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_172.png) [VAN_CS2_172](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_172.png) |
| `bloodmageThalnos` | 血法师萨尔诺斯 | Bloodmage Thalnos | 2 | 1/1 | 法术伤害+1，亡语：抽一张牌。 | [CORE_EX1_012](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_012.png) [EX1_012](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_012.png) |
| `bloodmageThalnos_vanilla` | 血法师萨尔诺斯 | Bloodmage Thalnos | 2 | 1/1 | 法术伤害+1，亡语：抽一张牌。 | [VAN_EX1_012](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_012.png) |
| `bloodsailRecruiter` | 血帆征兵员 | Bloodsail Recruiter | 2 | 4/1 | 战吼： 发现一张海盗牌。 | [VAC_430](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAC_430.png) |
| `blowgillSniper` | 吹箭鱼人 | Blowgill Sniper | 2 | 2/1 | 战吼：造成1点伤害。 | [CFM_647](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_647.png) |
| `bluegillWarrior` | 蓝鳃战士 | Bluegill Warrior | 2 | 2/1 | 冲锋 | [CS2_173](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_173.png) [VAN_CS2_173](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_173.png) |
| `bonechewerBrawler` | 噬骨殴斗者 | Bonechewer Brawler | 2 | 2/3 | 嘲讽 每当本随从受到伤害，便获得+2攻击力。 | [BT_715](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_715.png) |
| `cactusRager` | 仙人掌暴怒者 | Cactus Rager | 2 | 5/1 | 剧毒 | [WW_376](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WW_376.png) |
| `chaosStrike` | 混乱打击 | Chaos Strike | 2 | 法术 | 在本回合中，使你的英雄获得+2攻击力。抽一张牌。 | [CORE_BT_035](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_035.png) [BT_035](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_035.png) |
| `cloakscaleChemist` | 隐鳞药剂师 | Cloakscale Chemist | 2 | 1/2 | 潜行 圣盾 | [BOT_414](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_414.png) |
| `corneredSentry` | 身陷绝境的哨卫 | Cornered Sentry | 2 | 2/6 | 嘲讽，战吼： 为你的对手召唤三只1/1的迅猛龙。 | [UNG_926](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_926.png) |
| `crushingHand` | 粉碎之手 | Crushing Hand | 2 | 法术 | 对一个随从造成8点伤害。过载：（3） | [LOOT_060](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_060.png) |
| `darkPeddler` | 黑市摊贩 | Dark Peddler | 2 | 2/3 | 战吼：发现一张法力值消耗为（1）的卡牌。 | [CORE_WON_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_WON_096.png) [LOE_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOE_023.png) [WON_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_096.png) |
| `defiasRingleader` | 迪菲亚头目 | Defias Ringleader | 2 | 3/2 | 连击：召唤一个2/1的迪菲亚强盗。 | [CORE_EX1_131](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_131.png) [EX1_131](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_131.png) [VAN_EX1_131](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_131.png) |
| `demonfuse` | 恶魔融合 | Demonfuse | 2 | 法术 | 使一个恶魔获得+3/+3。 | [AT_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_024.png) [WON_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_093.png) |
| `direWolfAlpha` | 恐狼前锋 | Dire Wolf Alpha | 2 | 2/2 | 相邻的随从拥有+1攻击力。 | [CORE_EX1_162](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_162.png) [EX1_162](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_162.png) [VAN_EX1_162](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_162.png) |
| `dirtyTricks` | 邪恶计谋 | Dirty Tricks | 2 | 法术 | 奥秘：在你的对手施放一个法术后，抽两张牌。 | [BT_709](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_709.png) |
| `divineHymn` | 神圣赞美诗 | Divine Hymn | 2 | 法术 | 为所有友方角色恢复6点生命值。 | [GIL_661](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_661.png) |
| `druidOfTheSaber` | 刃牙德鲁伊 | Druid of the Saber | 2 | 2/1 | 抉择：变形成为2/1并具有冲锋；或者变形成为3/2并具有潜行。 | [AT_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_042.png) |
| `druidOfTheSwarm` | 虫群德鲁伊 | Druid of the Swarm | 2 | 1/2 | 抉择：变形成为1/2并具有剧毒；或者变形成为1/5并具有嘲讽。 | [ICC_051](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_051.png) [CORE_ICC_051](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_051.png) |
| `duskboar` | 暮色野猪 | Duskboar | 2 | 4/1 |  | [OG_326](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_326.png) |
| `evasiveChimaera` | 辟法奇美拉 | Evasive Chimaera | 2 | 2/1 | 剧毒。扰魔 | [DRG_066](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_066.png) |
| `eviscerate` | 刺骨 | Eviscerate | 2 | 法术 | 造成2点伤害；连击：改为造成4点伤害。 | [EX1_124](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_124.png) [VAN_EX1_124](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_124.png) [CORE_EX1_124](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_124.png) |
| `explosiveSheep` | 自爆绵羊 | Explosive Sheep | 2 | 1/1 | 亡语：对所有随从造成2点伤害。 | [GVG_076](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_076.png) [CORE_GVG_076](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_076.png) |
| `explosiveTrap` | 爆炸陷阱 | Explosive Trap | 2 | 法术 | 奥秘：当你的英雄受到攻击，对所有敌人造成2点伤害。 | [CORE_EX1_610](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_610.png) [EX1_610](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_610.png) [VAN_EX1_610](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_610.png) |
| `faerieDragon` | 精灵龙 | Faerie Dragon | 2 | 3/2 | 扰魔 | [CORE_NEW1_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_NEW1_023.png) [NEW1_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_023.png) [VAN_NEW1_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_023.png) |
| `fallenSunCleric` | 堕落残阳祭司 | Fallen Sun Cleric | 2 | 2/1 | 战吼：使一个友方随从获得+1/+1。 | [ICC_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_094.png) [CORE_ICC_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_094.png) |
| `fanOfKnives` | 刀扇 | Fan of Knives | 2 | 法术 | 对所有敌方随从造成1点伤害，抽一张牌。 | [CORE_EX1_129](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_129.png) [EX1_129](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_129.png) |
| `fieryWarAxe` | 炽炎战斧 | Fiery War Axe | 2 | 武器 3/2 |  | [CS2_106](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_106.png) [VAN_CS2_106](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_106.png) [CORE_CS2_106](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_106.png) |
| `flametongueTotem` | 火舌图腾 | Flametongue Totem | 2 | 0/3 | 相邻的随从拥有+2攻击力。 | [EX1_565](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_565.png) [VAN_EX1_565](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_565.png) [CORE_EX1_565](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_565.png) |
| `flashOfLight` | 圣光闪现 | Flash of Light | 2 | 法术 | 恢复4点生命值。抽一张牌。 | [CORE_TRL_307](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_TRL_307.png) [TRL_307](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_307.png) |
| `forQuelthalas` | 为了奎尔萨拉斯！ | For Quel'Thalas! | 2 | 法术 | 使一个友方随从获得+3攻击力。在本回合中，使你的英雄获得+2攻击力。 | [RLK_918](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_918.png) |
| `friendlyBartender` | 热心的酒保 | Friendly Bartender | 2 | 2/3 | 在你的回合结束时，为你的英雄恢复1点生命值。 | [CFM_654](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_654.png) |
| `frightenedFlunky` | 惊恐的仆从 | Frightened Flunky | 2 | 2/3 | 嘲讽，战吼： 发现一张具有嘲讽的随从牌。 | [ULD_195](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_195.png) [CORE_ULD_195](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ULD_195.png) |
| `frostbolt` | 寒冰箭 | Frostbolt | 2 | 法术 | 对一个角色造成3点伤害，并使其冻结。 | [CORE_CS2_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_024.png) [CS2_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_024.png) [VAN_CS2_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_024.png) |
| `frostwolfGrunt` | 霜狼步兵 | Frostwolf Grunt | 2 | 2/2 | 嘲讽 | [CS2_121](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_121.png) [VAN_CS2_121](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_121.png) |
| `gadgetzanSocialite` | 加基森名媛 | Gadgetzan Socialite | 2 | 2/2 | 战吼： 恢复2点生命值。 | [CFM_659](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_659.png) |
| `gilblinStalker` | 海地精猎手 | Gilblin Stalker | 2 | 2/3 | 潜行 | [GVG_081](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_081.png) |
| `goldPanner` | 淘金客 | Gold Panner | 2 | 1/2 | 在你的回合结束时，抽一张牌。 | [WW_391](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WW_391.png) |
| `graftedKnight` | 拼接骑士 | Grafted Knight | 2 | 3/4 | 吸血 | [BE_285](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BE_285.png) |
| `handOfAdal` | 阿达尔之手 | Hand of A'dal | 2 | 法术 | 使一个随从获得+2/+1。抽一张牌。 | [CORE_BT_292](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_292.png) [BT_292](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_292.png) |
| `hauntedCreeper` | 鬼灵爬行者 | Haunted Creeper | 2 | 1/2 | 亡语：召唤两只1/1的鬼灵蜘蛛。 | [FP1_002](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FP1_002.png) |
| `hecklefangHyena` | 乱齿土狼 | Hecklefang Hyena | 2 | 2/4 | 战吼：对你的英雄造成3点伤害。 | [BAR_745](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_745.png) |
| `henchClanHogsteed` | 荆棘帮斗猪 | Hench-Clan Hogsteed | 2 | 2/1 | 突袭，亡语：召唤一个1/1的鱼人。 | [DAL_743](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_743.png) |
| `heroicStrike` | 英勇打击 | Heroic Strike | 2 | 法术 | 在本回合中，使你的英雄获得+4攻击力。 | [CS2_105](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_105.png) [VAN_CS2_105](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_105.png) |
| `hiddenGem` | 隐藏宝石 | Hidden Gem | 2 | 2/2 | 潜行。在你的回合结束时，为所有友方角色恢复2点生命值。 | [DEEP_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DEEP_023.png) |
| `holyLight` | 圣光术 | Holy Light | 2 | 法术 | 为你的英雄恢复8点生命值。 | [CS2_089](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_089.png) [CORE_CS2_089](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_089.png) |
| `holyLight_vanilla` | 圣光术 | Holy Light | 2 | 法术 | 恢复6点生命值。 | [VAN_CS2_089](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_089.png) |
| `holyRipple` | 神圣涟漪 | Holy Ripple | 2 | 法术 | 对所有敌人造成1点伤害，为所有友方角色恢复1点生命值。 | [ULD_272](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_272.png) |
| `infectedPeasant` | 被感染的农夫 | Infected Peasant | 2 | 2/1 | 亡语：召唤一个2/2的亡灵农夫。 | [RLK_070](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_070.png) |
| `ironbeakOwl_vanilla` | 铁喙猫头鹰 | Ironbeak Owl | 2 | 2/1 | 战吼： 沉默一个随从。 | [VAN_CS2_203](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_203.png) |
| `jeweledScarab` | 宝石甲虫 | Jeweled Scarab | 2 | 1/1 | 战吼：发现一张法力值消耗为（3）的卡牌。 | [LOE_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOE_029.png) |
| `kindlyGrandmother` | 慈祥的外婆 | Kindly Grandmother | 2 | 1/1 | 亡语：召唤一只3/2的大灰狼。 | [KAR_005](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_005.png) |
| `koboldGeomancer` | 狗头人地卜师 | Kobold Geomancer | 2 | 2/2 | 法术伤害+1 | [CS2_142](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_142.png) [VAN_CS2_142](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_142.png) [CORE_CS2_142](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_142.png) |
| `koboldSandtrooper` | 狗头人沙漠步兵 | Kobold Sandtrooper | 2 | 2/1 | 亡语：对敌方英雄造成3点伤害。 | [ULD_184](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_184.png) |
| `kulTiranChaplain` | 库尔提拉斯教士 | Kul Tiran Chaplain | 2 | 2/3 | 战吼：使一个友方随从获得+2生命值。 | [EX1_195](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_195.png) [CORE_EX1_195](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_195.png) |
| `lanceCarrier` | 持枪侍从 | Lance Carrier | 2 | 1/2 | 战吼：使一个友方随从获得+2攻击力。 | [AT_084](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_084.png) |
| `lootHoarder` | 战利品贮藏者 | Loot Hoarder | 2 | 2/1 | 亡语：抽一张牌。 | [CORE_EX1_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_096.png) [EX1_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_096.png) [VAN_EX1_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_096.png) |
| `lostSpirit` | 迷失的幽魂 | Lost Spirit | 2 | 1/1 | 亡语：使你的所有随从获得+1攻击力。 | [GIL_513](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_513.png) |
| `manaAddict` | 魔瘾者 | Mana Addict | 2 | 1/3 | 在本回合中，每当你施放一个法术，便获得+2攻击力。 | [EX1_055](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_055.png) [VAN_EX1_055](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_055.png) |
| `manaReservoir` | 法力之池 | Mana Reservoir | 2 | 0/6 | 法术伤害+1 | [DAL_748](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_748.png) |
| `midwayManiac` | 癫狂的游客 | Midway Maniac | 2 | 1/5 | 嘲讽 | [DMF_114](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_114.png) |
| `mindBlast` | 心灵震爆 | Mind Blast | 2 | 法术 | 对敌方英雄造成5点伤害。 | [DS1_233](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DS1_233.png) [VAN_DS1_233](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_DS1_233.png) |
| `motionDenied` | 否决动议 | Motion Denied | 2 | 法术 | 奥秘：在你的对手在一回合中使用三张牌后，对敌方英雄造成6点伤害。 | [MAW_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/MAW_010.png) [CORE_MAW_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_MAW_010.png) |
| `murlocTidehunter` | 鱼人猎潮者 | Murloc Tidehunter | 2 | 2/1 | 战吼：召唤一个1/1的鱼人斥候。 | [CORE_EX1_506](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_506.png) [EX1_506](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_506.png) [VAN_EX1_506](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_506.png) |
| `navalMine` | 海军水雷 | Naval Mine | 2 | 0/2 | 亡语：对敌方英雄造成4点伤害。 | [TSC_001](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TSC_001.png) |
| `nerubianEgg` | 蛛魔之卵 | Nerubian Egg | 2 | 0/2 | 亡语：召唤一个4/4的蛛魔。 | [FP1_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FP1_007.png) [CORE_FP1_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_FP1_007.png) |
| `netherwalker` | 虚无行者 | Netherwalker | 2 | 2/2 | 战吼：发现一张恶魔牌。 | [CORE_BT_321](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_321.png) [BT_321](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_321.png) |
| `noviceEngineer` | 工程师学徒 | Novice Engineer | 2 | 1/1 | 战吼：抽一张牌。 | [EX1_015](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_015.png) [VAN_EX1_015](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_015.png) |
| `patientAssassin` | 耐心的刺客 | Patient Assassin | 2 | 1/2 | 潜行 剧毒 | [EX1_522](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_522.png) [CORE_EX1_522](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_522.png) |
| `platedBeetle` | 硬壳甲虫 | Plated Beetle | 2 | 2/3 | 亡语：获得3点护甲值。 | [CORE_LOOT_413](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_LOOT_413.png) [LOOT_413](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_413.png) |
| `pompousThespian` | 自负的演员 | Pompous Thespian | 2 | 3/2 | 嘲讽 | [KAR_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_011.png) |
| `powerOfTheWild` | 野性之力 | Power of the Wild | 2 | 法术 | 抉择：使你的所有随从获得+1/+1；或者召唤一只3/2的猎豹。 | [CORE_EX1_160](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_160.png) [EX1_160](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_160.png) [VAN_EX1_160](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_160.png) |
| `primalfinTotem` | 蛮鱼图腾 | Primalfin Totem | 2 | 0/3 | 在你的回合结束时，召唤一个1/1的鱼人。 | [UNG_201](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_201.png) |
| `publicDefender` | 公辩律师 | Public Defender | 2 | 0/7 | 嘲讽 | [CFM_300](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_300.png) |
| `puddlestomper` | 淤泥践踏者 | Puddlestomper | 2 | 3/2 |  | [GVG_064](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_064.png) |
| `purify` | 净化 | Purify | 2 | 法术 | 沉默一个友方随从，抽一张牌。 | [KAR_013](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_013.png) |
| `purifyingPower` | 净化之力 | Purifying Power | 2 | 法术 | 沉默所有友方随从，然后使其获得+1/+2。 | [TOY_384](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TOY_384.png) |
| `queenOfPain` | 痛苦女王 | Queen of Pain | 2 | 1/4 | 吸血 | [GVG_018](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_018.png) |
| `radiantElemental` | 光照元素 | Radiant Elemental | 2 | 2/3 | 你的法术的法力值消耗减少（1）点（但不能少于1点）。 | [UNG_034](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_034.png) [CORE_UNG_034](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_UNG_034.png) |
| `rainbowGlowscale` | 虹彩闪鳞纳迦 | Rainbow Glowscale | 2 | 2/3 | 法术伤害+1 | [TSC_053](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TSC_053.png) |
| `rampage` | 狂暴 | Rampage | 2 | 法术 | 使一个受伤的随从获得+3/+3。 | [CS2_104](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_104.png) [VAN_CS2_104](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_104.png) |
| `redgillRazorjaw` | 红鳃锋颚战士 | Redgill Razorjaw | 2 | 3/1 | 突袭 | [CS3_038](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS3_038.png) |
| `riverCrocolisk` | 淡水鳄 | River Crocolisk | 2 | 2/3 |  | [CS2_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_120.png) [VAN_CS2_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_120.png) [CORE_CS2_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_120.png) |
| `rockRager` | 岩石暴怒者 | Rock Rager | 2 | 5/1 | 嘲讽 | [DMF_044](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_044.png) |
| `rockpoolHunter` | 石塘猎人 | Rockpool Hunter | 2 | 2/3 | 战吼：使一个友方鱼人获得+1/+1。 | [UNG_073](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_073.png) |
| `runedOrb` | 符文宝珠 | Runed Orb | 2 | 法术 | 造成2点伤害。发现一张法术牌。 | [CORE_BAR_541](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BAR_541.png) [BAR_541](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_541.png) |
| `sandstormElemental` | 沙暴元素 | Sandstorm Elemental | 2 | 2/2 | 战吼：对所有敌方随从造成1点伤害。过载：（1） | [ULD_158](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_158.png) |
| `scarabEgg` | 甲虫卵 | Scarab Egg | 2 | 0/2 | 亡语：召唤三只1/1的甲虫。 | [TRL_503](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_503.png) |
| `scorpOMatic` | 机械异种蝎 | Scorp-o-matic | 2 | 1/2 | 战吼： 消灭一个攻击力小于或等于1的随从。 | [LOOT_111](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_111.png) |
| `searingFissure` | 灼热裂隙 | Searing Fissure | 2 | 法术 | 对所有随从造成1点伤害。在本回合中，使你的英雄获得+3攻击力。 | [CATA_582](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CATA_582.png) |
| `serpentEgg` | 海蛇蛋 | Serpent Egg | 2 | 0/3 | 亡语：召唤一条3/4的海蛇。 | [ULD_174](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_174.png) |
| `serpentWard` | 毒蛇守卫 | Serpent Ward | 2 | 0/2 | 在你的回合结束时，对敌方英雄造成2点伤害。 | [TRL_057](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_057.png) |
| `shadowVisions` | 暗影视界 | Shadow Visions | 2 | 法术 | 从你的牌库中发现一张法术牌的复制。 | [UNG_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_029.png) |
| `shadowWordDeath` | 暗言术：灭 | Shadow Word: Death | 2 | 法术 | 消灭一个攻击力大于或等于5的随从。 | [EX1_622](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_622.png) [CORE_EX1_622](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_622.png) |
| `shadowWordPain` | 暗言术：痛 | Shadow Word: Pain | 2 | 法术 | 消灭一个攻击力小于或等于3的随从。 | [CS2_234](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_234.png) [VAN_CS2_234](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_234.png) [CORE_CS2_234](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_234.png) |
| `shieldBlock` | 盾牌格挡 | Shield Block | 2 | 法术 | 获得5点护甲值。抽一张牌。 | [CORE_EX1_606](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_606.png) [EX1_606](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_606.png) |
| `shieldedMinibot` | 护盾机器人 | Shielded Minibot | 2 | 2/2 | 圣盾 | [GVG_058](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_058.png) |
| `shiv` | 毒刃 | Shiv | 2 | 法术 | 造成1点伤害。抽一张牌。 | [CORE_EX1_278](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_278.png) [EX1_278](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_278.png) [VAN_EX1_278](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_278.png) |
| `shotbot` | 炮火机甲 | Shotbot | 2 | 2/2 | 复生 | [YOD_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/YOD_010.png) |
| `showstopper` | 砸场游客 | Showstopper | 2 | 3/2 | 亡语：沉默所有随从。 | [DMF_191](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_191.png) |
| `skyvateer` | 空中私掠者 | Skyvateer | 2 | 1/3 | 潜行 亡语：抽一张牌。 | [YOD_016](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/YOD_016.png) |
| `snakeTrap` | 毒蛇陷阱 | Snake Trap | 2 | 法术 | 奥秘：当你的随从受到攻击时，召唤三条1/1的蛇。 | [EX1_554](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_554.png) [VAN_EX1_554](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_554.png) [CORE_EX1_554](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_554.png) |
| `snipe` | 狙击 | Snipe | 2 | 法术 | 奥秘：在你的对手使用一张随从牌后，对该随从造成6点伤害。 | [EX1_609](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_609.png) [WON_018](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_018.png) |
| `snipe_vanilla` | 狙击 | Snipe | 2 | 法术 | 奥秘：在你的对手使用一张随从牌后，对该随从造成4点伤害。 | [VAN_EX1_609](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_609.png) |
| `sorcerersApprentice` | 巫师学徒 | Sorcerer's Apprentice | 2 | 3/2 | 你的法术的法力值消耗减少（1）点（但不能少于1点）。 | [EX1_608](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_608.png) |
| `sorcerersApprentice_vanilla` | 巫师学徒 | Sorcerer's Apprentice | 2 | 3/2 | 你的法术的法力值消耗减少（1）点。 | [VAN_EX1_608](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_608.png) |
| `spiderRider` | 蜘蛛骑手 | Spider Rider | 2 | 1/4 | 在你的英雄攻击后，抽一张牌。 | [JAIL_872](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/JAIL_872.png) |
| `stormcrack` | 雷暴术 | Stormcrack | 2 | 法术 | 对一个随从造成4点伤害，过载：（1） | [OG_206](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_206.png) |
| `stormforgedAxe` | 雷铸战斧 | Stormforged Axe | 2 | 武器 2/3 | 过载：（1） | [EX1_247](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_247.png) [VAN_EX1_247](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_247.png) |
| `stubbornGastropod` | 倔强的蜗牛 | Stubborn Gastropod | 2 | 1/3 | 嘲讽 剧毒 | [UNG_808](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_808.png) |
| `taintedZealot` | 被污染的狂热者 | Tainted Zealot | 2 | 1/1 | 圣盾 法术伤害+1 | [ICC_913](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_913.png) [CORE_ICC_913](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_913.png) |
| `thriveInTheShadows` | 暗中生长 | Thrive in the Shadows | 2 | 法术 | 从你的牌库中发现一张法术牌。 | [LEG_CS3_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LEG_CS3_028.png) [CS3_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS3_028.png) |
| `totemGolem` | 图腾魔像 | Totem Golem | 2 | 3/4 | 过载：（1） | [CORE_AT_052](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_AT_052.png) [AT_052](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_052.png) |
| `twistedWorgen` | 扭曲的狼人 | Twisted Worgen | 2 | 3/1 | 潜行 | [OG_247](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_247.png) |
| `umberwing` | 棕红之翼 | Umberwing | 2 | 武器 1/2 | 战吼：召唤两只1/1的邪翼蝠。 | [BT_922](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_922.png) [CORE_BT_922](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_922.png) |
| `undercityValiant` | 幽暗城勇士 | Undercity Valiant | 2 | 3/2 | 连击：造成1点伤害。 | [AT_030](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_030.png) |
| `unstableGhoul` | 蹒跚的食尸鬼 | Unstable Ghoul | 2 | 1/3 | 嘲讽，亡语：对所有随从造成1点伤害。 | [FP1_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FP1_024.png) |
| `upgradeableFramebot` | 可升级机器人 | Upgradeable Framebot | 2 | 1/5 |  | [BOT_309](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_309.png) |
| `viciousScalehide` | 凶恶的鳞皮兽 | Vicious Scalehide | 2 | 1/3 | 吸血，突袭 | [GIL_143](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_143.png) |
| `vilefiend` | 邪犬 | Vilefiend | 2 | 2/2 | 吸血 | [ULD_450](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_450.png) |
| `vitalityTotem` | 活力图腾 | Vitality Totem | 2 | 0/3 | 在你的回合结束时，为你的英雄恢复4点生命值。 | [GVG_039](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_039.png) |
| `vulgarHomunculus` | 粗俗的矮劣魔 | Vulgar Homunculus | 2 | 2/4 | 嘲讽。战吼：对你的英雄造成2点伤害。 | [CORE_LOOT_013](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_LOOT_013.png) [LOOT_013](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_013.png) |
| `whirlingZapOMatic` | 自动漩涡打击装置 | Whirling Zap-o-matic | 2 | 3/2 | 风怒 | [GVG_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_037.png) |
| `wildPyromancer` | 狂野炎术师 | Wild Pyromancer | 2 | 3/2 | 在你施放一个法术后，对所有随从造成1点伤害。 | [CORE_NEW1_020](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_NEW1_020.png) [NEW1_020](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_020.png) |
| `wildPyromancer_vanilla` | 狂野炎术师 | Wild Pyromancer | 2 | 3/2 | 在你施放一个法术后，对所有随从造成1点伤害。 | [VAN_NEW1_020](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_020.png) |
| `wrath` | 愤怒 | Wrath | 2 | 法术 | 抉择： 对一个随从造成3点伤害；或者造成1点伤害并抽一张牌。 | [CORE_EX1_154](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_154.png) [EX1_154](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_154.png) [VAN_EX1_154](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_154.png) |
| `acolyteOfAgony` | 酷虐侍僧 | Acolyte of Agony | 3 | 3/3 | 吸血 | [ICC_212](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_212.png) [CORE_ICC_212](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_212.png) |
| `acolyteOfPain` | 苦痛侍僧 | Acolyte of Pain | 3 | 1/4 | 每当本随从受到伤害，抽一张牌。 | [CORE_EX1_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_007.png) [EX1_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_007.png) [WON_357](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_357.png) |
| `acolyteOfPain_vanilla` | 苦痛侍僧 | Acolyte of Pain | 3 | 1/3 | 每当本随从受到伤害，抽一张牌。 | [VAN_EX1_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_007.png) |
| `aldrachiWarblades` | 奥达奇战刃 | Aldrachi Warblades | 3 | 武器 2/2 | 吸血 | [CORE_BT_921](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_921.png) [BT_921](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_921.png) |
| `amgamRager` | 浆岩暴怒者 | Am'gam Rager | 3 | 1/5 |  | [OG_248](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_248.png) |
| `arcaneIntellect` | 奥术智慧 | Arcane Intellect | 3 | 法术 | 抽两张牌。 | [CORE_CS2_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_023.png) [CS2_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_023.png) [VAN_CS2_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_023.png) |
| `argentHorserider` | 银色骑手 | Argent Horserider | 3 | 2/1 | 冲锋 圣盾 | [AT_087](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_087.png) |
| `backfire` | 赛车回火 | Backfire | 3 | 法术 | 抽三张牌。对你的英雄造成3点伤害。 | [YOP_033](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/YOP_033.png) |
| `backstreetLeper` | 后街男巫 | Backstreet Leper | 3 | 3/1 | 亡语：对敌方英雄造成2点伤害。 | [CFM_646](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_646.png) |
| `bearshark` | 熊鲨 | Bearshark | 3 | 4/3 | 扰魔 | [ICC_419](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_419.png) [CORE_ICC_419](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_419.png) |
| `benevolentDjinn` | 和蔼的灯神 | Benevolent Djinn | 3 | 2/4 | 在你的回合结束时，为你的英雄恢复3点生命值。 | [LOOT_398](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_398.png) |
| `bigGameHunter` | 王牌猎人 | Big Game Hunter | 3 | 4/2 | 战吼： 消灭一个攻击力大于或等于7的随从。 | [VAN_EX1_005](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_005.png) |
| `bloatedPython` | 饱腹巨蟒 | Bloated Python | 3 | 1/2 | 亡语：召唤一个4/4的倒霉的管理员。 | [SCH_340](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_340.png) |
| `bloodiedKnight` | 浴血骑士 | Bloodied Knight | 3 | 4/5 | 在你的回合结束时，对你的英雄造成2点伤害。 | [RLK_926](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_926.png) |
| `bronzeExplorer` | 青铜龙探险者 | Bronze Explorer | 3 | 3/3 | 吸血 战吼：发现一张龙牌。 | [DRG_229](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_229.png) [CORE_DRG_229](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_DRG_229.png) |
| `callInTheFinishers` | 神奇四鱼 | Call in the Finishers | 3 | 法术 | 召唤四个1/1的鱼人。 | [CFM_310](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_310.png) [WON_086](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_086.png) |
| `candletaker` | 夺烛木乃伊 | Candletaker | 3 | 3/2 | 复生 | [ULD_205](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_205.png) |
| `cargoGuard` | 货物保镖 | Cargo Guard | 3 | 2/4 | 在你的回合结束时，获得3点护甲值。 | [SW_030](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SW_030.png) [CORE_SW_030](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_SW_030.png) |
| `carrionGrub` | 腐肉虫 | Carrion Grub | 3 | 2/5 |  | [OG_325](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_325.png) |
| `cinderstorm` | 燃烬风暴 | Cinderstorm | 3 | 法术 | 造成5点伤害，随机分配到所有敌人身上。 | [GIL_147](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_147.png) |
| `coldtoothYeti` | 冷齿雪人 | Coldtooth Yeti | 3 | 1/5 | 连击： 获得+3攻击力。 | [AV_201](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AV_201.png) |
| `consecration` | 奉献 | Consecration | 3 | 法术 | 对所有敌人造成2点伤害。 | [CORE_CS2_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_093.png) [CS2_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_093.png) |
| `counterspell` | 法术反制 | Counterspell | 3 | 法术 | 奥秘：当你的对手施放一个法术时，反制该法术。 | [CORE_EX1_287](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_287.png) [EX1_287](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_287.png) [VAN_EX1_287](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_287.png) |
| `cryptLord` | 地穴领主 | Crypt Lord | 3 | 1/6 | 嘲讽 在你召唤一个随从后，获得+1生命值。 | [ICC_808](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_808.png) [CORE_ICC_808](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_808.png) |
| `dalaranMage` | 达拉然法师 | Dalaran Mage | 3 | 1/4 | 法术伤害+1 | [EX1_582](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_582.png) [VAN_EX1_582](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_582.png) |
| `darkshireCouncilman` | 夜色镇议员 | Darkshire Councilman | 3 | 1/5 | 在你召唤一个随从后，获得+1攻击力。 | [OG_113](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_113.png) |
| `deathsHeadCultist` | 亡首教徒 | Death's Head Cultist | 3 | 2/4 | 嘲讽。亡语：为你的英雄恢复4点生命值。 | [BAR_026](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_026.png) |
| `deathspeaker` | 亡语者 | Deathspeaker | 3 | 2/4 | 战吼：在本回合中，使一个友方随从获得免疫。 | [ICC_467](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_467.png) [CORE_ICC_467](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_467.png) |
| `devilsaurEgg` | 魔暴龙蛋 | Devilsaur Egg | 3 | 0/3 | 亡语：召唤一个5/5的魔暴龙。 | [UNG_083](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_083.png) |
| `dragonslayer` | 屠龙者 | Dragonslayer | 3 | 4/3 | 战吼：对一条龙造成6点伤害。 | [LOOT_132](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_132.png) |
| `drainLife` | 吸取生命 | Drain Life | 3 | 法术 | 造成2点伤害，为你的英雄恢复2点生命值。 | [CS2_061](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_061.png) [VAN_CS2_061](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_061.png) |
| `drakkariDefender` | 达卡莱防御者 | Drakkari Defender | 3 | 2/8 | 嘲讽，过载：（3） | [ICC_081](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_081.png) [CORE_ICC_081](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_081.png) |
| `dreadscale` | 恐鳞 | Dreadscale | 3 | 4/2 | 在你的回合结束时，对所有敌人造成1点伤害。 | [AT_063t](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_063t.png) [WON_025](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_025.png) |
| `dreamRager` | 梦境暴怒者 | Dream Rager | 3 | 5/1 | 扰魔 | [EDR_598](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EDR_598.png) |
| `druidOfTheFlame` | 烈焰德鲁伊 | Druid of the Flame | 3 | 2/2 | 抉择：变形成为5/2的随从；或者变形成为2/5的随从。 | [BRM_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BRM_010.png) |
| `druidOfTheScythe` | 镰刀德鲁伊 | Druid of the Scythe | 3 | 2/2 | 抉择：变形成为4/2并具有突袭；或者变形成为2/4并具有嘲讽。 | [GIL_188](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_188.png) |
| `earthenRingFarseer` | 大地之环先知 | Earthen Ring Farseer | 3 | 3/3 | 战吼： 恢复3点生命值。 | [CS2_117](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_117.png) [VAN_CS2_117](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_117.png) [CORE_CS2_117](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_117.png) |
| `eggnapper` | 卑劣的窃蛋者 | Eggnapper | 3 | 3/1 | 亡语：召唤两个1/1的迅猛龙。 | [UNG_076](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_076.png) |
| `emperorCobra` | 帝王眼镜蛇 | Emperor Cobra | 3 | 2/3 | 剧毒 | [EX1_170](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_170.png) |
| `fanOfKnives_vanilla` | 刀扇 | Fan of Knives | 3 | 法术 | 对所有敌方随从造成1点伤害，抽一张牌。 | [VAN_EX1_129](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_129.png) |
| `felrattler` | 邪能响尾蛇 | Felrattler | 3 | 3/2 | 突袭。亡语：对所有敌方随从造成1点伤害。 | [CORE_WC_701](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_WC_701.png) [WC_701](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WC_701.png) |
| `feralRage` | 野性之怒 | Feral Rage | 3 | 法术 | 抉择：使你的英雄在本回合中获得+4攻击力；或者获得8点护甲值。 | [CORE_OG_047](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_OG_047.png) [OG_047](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_047.png) |
| `feralSpirit` | 野性狼魂 | Feral Spirit | 3 | 法术 | 召唤两只2/3并具有嘲讽的幽灵狼。过载：（1） | [EX1_248](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_248.png) [CORE_EX1_248](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_248.png) |
| `feralSpirit_vanilla` | 野性狼魂 | Feral Spirit | 3 | 法术 | 召唤两只2/3并具有嘲讽的幽灵狼。过载：（2） | [VAN_EX1_248](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_248.png) |
| `fiendishCircle` | 恶魔法阵 | Fiendish Circle | 3 | 法术 | 召唤四个1/1的小鬼。 | [GIL_191](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_191.png) [CORE_GIL_191](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GIL_191.png) |
| `fierceMonkey` | 凶暴猿猴 | Fierce Monkey | 3 | 3/4 | 嘲讽 | [LOE_022](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOE_022.png) |
| `flagRunner` | 擎旗奔行者 | Flag Runner | 3 | 1/6 | 每当一个友方随从死亡，便获得+1攻击力。 | [AV_261](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AV_261.png) |
| `flesheatingGhoul` | 腐肉食尸鬼 | Flesheating Ghoul | 3 | 3/3 | 每当一个随从死亡，便获得+1攻击力。 | [tt_004](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/tt_004.png) [CORE_tt_004](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_tt_004.png) |
| `flesheatingGhoul_vanilla` | 腐肉食尸鬼 | Flesheating Ghoul | 3 | 2/3 | 每当一个随从死亡，便获得+1攻击力。 | [VAN_tt_004](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_tt_004.png) |
| `flyingMachine` | 飞行器 | Flying Machine | 3 | 1/4 | 风怒 | [GVG_084](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_084.png) |
| `frostNova` | 冰霜新星 | Frost Nova | 3 | 法术 | 冻结所有敌方随从。 | [CS2_026](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_026.png) [VAN_CS2_026](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_026.png) |
| `frothingBerserker` | 暴乱狂战士 | Frothing Berserker | 3 | 2/4 | 每当一个随从受到伤害，便获得+1攻击力。 | [CORE_EX1_604](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_604.png) [EX1_604](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_604.png) [VAN_EX1_604](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_604.png) |
| `fungalEnchanter` | 菌菇附魔师 | Fungal Enchanter | 3 | 3/3 | 战吼：为所有友方角色恢复2点生命值。 | [LOOT_388](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_388.png) |
| `giantWasp` | 巨型黄蜂 | Giant Wasp | 3 | 2/2 | 潜行 剧毒 | [UNG_814](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_814.png) |
| `gnash` | 铁齿铜牙 | Gnash | 3 | 法术 | 使你的英雄获得3点护甲值，并在本回合中获得+3攻击力。 | [ICC_079](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_079.png) [CORE_ICC_079](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_079.png) |
| `gnomereganInfantry` | 诺莫瑞根步兵 | Gnomeregan Infantry | 3 | 1/4 | 冲锋，嘲讽 | [GVG_098](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_098.png) |
| `goldenScarab` | 金甲虫 | Golden Scarab | 3 | 2/2 | 战吼：发现一张法力值消耗为（4）的卡牌。 | [ULD_188](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_188.png) |
| `hammerOfWrath` | 愤怒之锤 | Hammer of Wrath | 3 | 法术 | 造成3点伤害。抽一张牌。 | [CORE_CS2_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_094.png) [CS2_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_094.png) |
| `harvestGolem` | 麦田傀儡 | Harvest Golem | 3 | 2/3 | 亡语：召唤一个2/1的损坏的傀儡。 | [EX1_556](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_556.png) [VAN_EX1_556](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_556.png) |
| `healingTouch` | 治疗之触 | Healing Touch | 3 | 法术 | 恢复8点生命值。 | [CS2_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_007.png) [VAN_CS2_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_007.png) |
| `hellfire` | 地狱烈焰 | Hellfire | 3 | 法术 | 对所有角色造成3点伤害。 | [CORE_CS2_062](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_062.png) [CS2_062](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_062.png) |
| `henchClanSneak` | 荆棘帮小偷 | Hench-Clan Sneak | 3 | 3/3 | 潜行 | [DAL_090](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_090.png) |
| `hiredGun` | 重装佣兵 | Hired Gun | 3 | 4/3 | 嘲讽 | [CFM_653](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_653.png) |
| `holyNova` | 神圣新星 | Holy Nova | 3 | 法术 | 对所有敌方随从造成2点伤害，为所有友方角色恢复2点生命值。 | [CORE_CS1_112](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS1_112.png) [CS1_112](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS1_112.png) |
| `hookedScimitar` | 钩镰弯刀 | Hooked Scimitar | 3 | 武器 2/2 | 连击：获得+2攻击力。 | [ULD_285](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_285.png) |
| `hotSpringGuardian` | 温泉守卫 | Hot Spring Guardian | 3 | 2/4 | 嘲讽，战吼： 恢复3点生命值。 | [UNG_938](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_938.png) |
| `iceBarrier` | 寒冰护体 | Ice Barrier | 3 | 法术 | 奥秘：当你的英雄受到攻击时，获得8点护甲值。 | [CORE_EX1_289](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_289.png) [EX1_289](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_289.png) [VAN_EX1_289](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_289.png) |
| `iceBlock` | 寒冰屏障 | Ice Block | 3 | 法术 | 奥秘：当你的英雄将要承受致命伤害时，防止这些伤害，并使其在本回合中免疫。 | [EX1_295](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_295.png) [VAN_EX1_295](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_295.png) |
| `iceRager` | 冰霜暴怒者 | Ice Rager | 3 | 5/2 |  | [AT_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_092.png) [CORE_AT_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_AT_092.png) |
| `impGangBoss` | 小鬼首领 | Imp Gang Boss | 3 | 2/4 | 每当本随从受到伤害，召唤一个1/1的小鬼。 | [BRM_006](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BRM_006.png) [CORE_BRM_006](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BRM_006.png) |
| `ironbeakOwl` | 铁喙猫头鹰 | Ironbeak Owl | 3 | 2/1 | 战吼： 沉默一个随从。 | [CS2_203](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_203.png) [CORE_CS2_203](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_203.png) |
| `ironforgeRifleman` | 铁炉堡火枪手 | Ironforge Rifleman | 3 | 2/2 | 战吼：造成1点伤害。 | [CS2_141](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_141.png) [VAN_CS2_141](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_141.png) |
| `ironfurGrizzly` | 铁鬃灰熊 | Ironfur Grizzly | 3 | 3/3 | 嘲讽 | [CS2_125](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_125.png) [VAN_CS2_125](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_125.png) |
| `junglePanther` | 丛林猎豹 | Jungle Panther | 3 | 4/2 | 潜行 | [EX1_017](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_017.png) [VAN_EX1_017](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_017.png) [CORE_EX1_017](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_017.png) |
| `kabalTalonpriest` | 暗金教鸦人祭司 | Kabal Talonpriest | 3 | 3/4 | 战吼：使一个友方随从获得+3生命值。 | [CFM_626](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_626.png) |
| `lavaBurst` | 熔岩爆裂 | Lava Burst | 3 | 法术 | 造成5点伤害，过载：（2） | [EX1_241](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_241.png) [VAN_EX1_241](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_241.png) |
| `lightningStorm` | 闪电风暴 | Lightning Storm | 3 | 法术 | 对所有敌方随从造成3点伤害，过载：（1） | [CORE_EX1_259](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_259.png) [EX1_259](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_259.png) |
| `magmaRager` | 岩浆暴怒者 | Magma Rager | 3 | 5/1 |  | [CS2_118](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_118.png) |
| `magmaRager_vanilla` | 岩浆暴怒者 | Magma Rager | 3 | 5/1 |  | [VAN_CS2_118](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_118.png) |
| `manaTideTotem` | 法力之潮图腾 | Mana Tide Totem | 3 | 0/3 | 在你的回合结束时，抽一张牌。 | [EX1_575](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_575.png) [VAN_EX1_575](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_575.png) [CORE_EX1_575](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_575.png) |
| `microtechController` | 微机操控者 | Microtech Controller | 3 | 2/1 | 战吼：召唤两个1/1的微型机器人。 | [BOT_535](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_535.png) |
| `miniMage` | 小个子法师 | Mini-Mage | 3 | 3/1 | 潜行，法术伤害+1 | [GVG_109](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_109.png) [CORE_GVG_109](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_109.png) |
| `moroes` | 莫罗斯 | Moroes | 3 | 1/1 | 潜行 在你的回合结束时，召唤一个1/1的家仆。 | [KAR_044](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_044.png) |
| `murlocWarleader` | 鱼人领军 | Murloc Warleader | 3 | 3/3 | 你的其他鱼人拥有+2攻击力。 | [CORE_EX1_507](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_507.png) [EX1_507](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_507.png) |
| `nefersetThrasher` | 尼斐塞特鞭笞者 | Neferset Thrasher | 3 | 4/5 | 每当本随从攻击时，对你的英雄造成3点伤害。 | [ULD_161](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_161.png) |
| `orneryTortoise` | 暴躁的巨龟 | Ornery Tortoise | 3 | 3/5 | 战吼：对你的英雄造成5点伤害。 | [TRL_546](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_546.png) |
| `perditionsBlade` | 毁灭之刃 | Perdition's Blade | 3 | 武器 2/2 | 战吼：造成1点伤害。连击：改为造成2点伤害。 | [EX1_133](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_133.png) [VAN_EX1_133](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_133.png) |
| `primordialExplorer` | 始生龙探险者 | Primordial Explorer | 3 | 2/3 | 剧毒。战吼：发现一张龙牌。 | [DRG_254](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_254.png) |
| `pufferfist` | 刺豚拳手 | Pufferfist | 3 | 3/4 | 在你的英雄攻击后，对所有敌人造成1点伤害。 | [TSC_002](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TSC_002.png) |
| `rabidWorgen` | 狂暴的狼人 | Rabid Worgen | 3 | 3/3 | 突袭 | [GIL_113](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_113.png) |
| `raidLeader` | 团队领袖 | Raid Leader | 3 | 2/3 | 你的其他随从拥有+1攻击力。 | [CORE_CS2_122](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_122.png) [CS2_122](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_122.png) |
| `raidLeader_vanilla` | 团队领袖 | Raid Leader | 3 | 2/2 | 你的其他随从拥有+1攻击力。 | [VAN_CS2_122](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_122.png) |
| `razorfenHunter` | 剃刀猎手 | Razorfen Hunter | 3 | 2/3 | 战吼：召唤一个1/1的野猪。 | [CS2_196](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_196.png) [VAN_CS2_196](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_196.png) |
| `relentlessPursuit` | 冷酷追杀 | Relentless Pursuit | 3 | 法术 | 在本回合中，使你的英雄获得+4攻击力和免疫。 | [DMF_219](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_219.png) |
| `sandDrudge` | 沙地苦工 | Sand Drudge | 3 | 3/3 | 每当你施放一个法术，召唤一个1/1并具有嘲讽的僵尸。 | [TRL_131](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_131.png) |
| `sandmaw` | 流沙巨口 | Sandmaw | 3 | 7/2 |  | [TIME_053](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TIME_053.png) |
| `scarletCrusader` | 血色十字军战士 | Scarlet Crusader | 3 | 3/1 | 圣盾 | [EX1_020](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_020.png) [VAN_EX1_020](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_020.png) |
| `sewerCrawler` | 下水道爬行者 | Sewer Crawler | 3 | 1/1 | 战吼：召唤一个2/3的巨鼠。 | [LOOT_069](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_069.png) |
| `shadeOfTheEndTime` | 时光之末的阴影 | Shade of the End Time | 3 | 3/3 | 潜行。法术伤害+1 | [END_031](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/END_031.png) |
| `shadowBolt` | 暗影箭 | Shadow Bolt | 3 | 法术 | 对一个随从造成4点伤害。 | [CS2_057](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_057.png) [VAN_CS2_057](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_057.png) |
| `shadowRager` | 暗影暴怒者 | Shadow Rager | 3 | 5/1 | 潜行 | [CFM_636](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_636.png) |
| `shadowWordDeath_vanilla` | 暗言术：灭 | Shadow Word: Death | 3 | 法术 | 消灭一个攻击力大于或等于5的随从。 | [VAN_EX1_622](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_622.png) |
| `shadowblade` | 暗影之刃 | Shadowblade | 3 | 武器 3/2 | 战吼：在本回合中，你的英雄免疫。 | [ICC_850](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_850.png) [CORE_ICC_850](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_850.png) |
| `shadowedSpirit` | 暗影之灵 | Shadowed Spirit | 3 | 4/3 | 亡语：对敌方英雄造成3点伤害。 | [LEG_CS3_013](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LEG_CS3_013.png) [CS3_013](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS3_013.png) |
| `shatteredSunCleric` | 破碎残阳祭司 | Shattered Sun Cleric | 3 | 3/2 | 战吼：使一个友方随从获得+1/+1。 | [EX1_019](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_019.png) [VAN_EX1_019](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_019.png) |
| `shieldBlock_vanilla` | 盾牌格挡 | Shield Block | 3 | 法术 | 获得5点护甲值。抽一张牌。 | [VAN_EX1_606](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_606.png) |
| `si7Agent` | 军情七处特工 | SI:7 Agent | 3 | 3/3 | 连击：造成3点伤害。 | [CORE_EX1_134](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_134.png) [EX1_134](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_134.png) |
| `si7Agent_vanilla` | 军情七处特工 | SI:7 Agent | 3 | 3/3 | 连击：造成2点伤害。 | [VAN_EX1_134](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_134.png) |
| `silentKnight` | 沉默的骑士 | Silent Knight | 3 | 2/2 | 潜行 圣盾 | [AT_095](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_095.png) |
| `silverbackPatriarch` | 银背族长 | Silverback Patriarch | 3 | 1/4 | 嘲讽 | [CS2_127](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_127.png) [VAN_CS2_127](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_127.png) |
| `spawnOfNzoth` | 恩佐斯的子嗣 | Spawn of N'Zoth | 3 | 2/2 | 亡语：使你的所有随从获得+1/+1。 | [OG_256](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_256.png) |
| `spectralTrainee` | 鬼灵学徒 | Spectral Trainee | 3 | 1/4 | 在你施放一个法术后，对所有敌方随从造成1点伤害。 | [NX2_002](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NX2_002.png) |
| `spiderTank` | 蜘蛛坦克 | Spider Tank | 3 | 3/4 |  | [GVG_044](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_044.png) [CORE_GVG_044](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_044.png) |
| `springRocket` | 弹簧火箭犬 | Spring Rocket | 3 | 2/1 | 战吼：造成2点伤害。 | [BOT_308](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_308.png) |
| `squirmingTentacle` | 裂地触须 | Squirming Tentacle | 3 | 2/4 | 嘲讽 | [OG_327](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_327.png) |
| `staffOfTheEndbringer` | 末日使者之杖 | Staff of the Endbringer | 3 | 武器 1/6 | 亡语：消灭所有随从。 | [TLC_EVENT_402](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TLC_EVENT_402.png) |
| `stitchedTracker` | 缝合追踪者 | Stitched Tracker | 3 | 2/2 | 战吼： 从你的牌库中发现一张随从牌的复制。 | [ICC_415](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_415.png) [CORE_ICC_415](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_415.png) |
| `stonehillDefender` | 石丘防御者 | Stonehill Defender | 3 | 1/5 | 嘲讽，战吼： 发现一张具有嘲讽的随从牌。 | [Core_UNG_072](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/Core_UNG_072.png) [UNG_072](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_072.png) |
| `stoneskinBasilisk` | 石皮蜥蜴 | Stoneskin Basilisk | 3 | 1/1 | 圣盾 剧毒 | [LOOT_125](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_125.png) [CORE_LOOT_125](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_LOOT_125.png) |
| `stormstrike` | 风暴打击 | Stormstrike | 3 | 法术 | 对一个随从造成3点伤害。在本回合中，使你的英雄获得+3攻击力。 | [DMF_702](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_702.png) |
| `stormwindFreebooter` | 暴风城海盗 | Stormwind Freebooter | 3 | 3/4 | 战吼：在本回合中，使你的英雄获得+2攻击力。 | [SW_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SW_093.png) |
| `terrorguardEscapee` | 逃脱的恐惧卫士 | Terrorguard Escapee | 3 | 3/7 | 战吼：为你的对手召唤三个1/1的女猎手。 | [BT_159](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_159.png) |
| `thrallmarFarseer` | 萨尔玛先知 | Thrallmar Farseer | 3 | 2/3 | 风怒 | [EX1_021](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_021.png) [VAN_EX1_021](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_021.png) |
| `treasureGuard` | 宝藏守卫 | Treasure Guard | 3 | 1/5 | 嘲讽，亡语：抽一张牌。 | [TSC_938](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TSC_938.png) |
| `troggExile` | 流亡穴居人 | Trogg Exile | 3 | 4/4 | 突袭。战吼：对你的英雄造成4点伤害。 | [TTN_832](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TTN_832.png) |
| `twilightFlamecaller` | 暮光烈焰召唤者 | Twilight Flamecaller | 3 | 2/2 | 战吼：对所有敌方随从造成1点伤害。 | [OG_083](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_083.png) |
| `unlicensedApothecary` | 无证药剂师 | Unlicensed Apothecary | 3 | 5/5 | 在你召唤一个随从后，对你的英雄造成5点伤害。 | [CFM_900](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_900.png) |
| `vaporize` | 蒸发 | Vaporize | 3 | 法术 | 奥秘：当一个随从攻击你的英雄，将其消灭。 | [EX1_594](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_594.png) [VAN_EX1_594](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_594.png) |
| `venomousScorpid` | 剧毒魔蝎 | Venomous Scorpid | 3 | 1/3 | 剧毒 战吼：发现一张法术牌。 | [BAR_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_065.png) |
| `volcanicPotion` | 火山药水 | Volcanic Potion | 3 | 法术 | 对所有随从造成2点伤害。 | [CFM_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_065.png) |
| `whelpOfTheBronze` | 青铜雏龙 | Whelp of the Bronze | 3 | 4/1 | 吸血。圣盾 | [TIME_056](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TIME_056.png) |
| `whelpOfTheInfinite` | 永恒雏龙 | Whelp of the Infinite | 3 | 1/4 | 剧毒。复生 | [TIME_045](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TIME_045.png) |
| `wickerflameBurnbristle` | 燃鬃·自走炮 | Wickerflame Burnbristle | 3 | 3/3 | 嘲讽 吸血。圣盾 | [CFM_815](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_815.png) [WON_312](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_312.png) |
| `wolfrider` | 狼骑兵 | Wolfrider | 3 | 3/1 | 冲锋 | [CS2_124](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_124.png) [VAN_CS2_124](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_124.png) |
| `ancestralGuardian` | 先祖守护者 | Ancestral Guardian | 4 | 4/2 | 吸血，复生 | [ULD_207](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_207.png) |
| `arcaneNullifierX21` | 施法者克星X-21 | Arcane Nullifier X-21 | 4 | 2/5 | 嘲讽。扰魔 | [GVG_091](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_091.png) |
| `arenaTreasureChest` | 竞技场财宝箱 | Arena Treasure Chest | 4 | 0/4 | 亡语：抽两张牌。 | [TRL_525](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_525.png) |
| `ashtongueBattlelord` | 灰舌将领 | Ashtongue Battlelord | 4 | 3/5 | 嘲讽，吸血 | [BT_423](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_423.png) [CORE_BT_423](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_423.png) |
| `assassinate` | 刺杀 | Assassinate | 4 | 法术 | 消灭一个敌方随从。 | [CORE_CS2_076](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_076.png) [CS2_076](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_076.png) |
| `assassinsBlade` | 刺客之刃 | Assassin's Blade | 4 | 武器 2/5 |  | [CS2_080](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_080.png) [CORE_CS2_080](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_080.png) |
| `axeFlinger` | 掷斧者 | Axe Flinger | 4 | 2/6 | 每当本随从受到伤害，对敌方英雄造成2点伤害。 | [BRM_016](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BRM_016.png) [WON_338](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_338.png) |
| `backroomBouncer` | 后院保镖 | Backroom Bouncer | 4 | 4/4 | 每当一个友方随从死亡，便获得+1攻击力。 | [CFM_658](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_658.png) |
| `bite` | 撕咬 | Bite | 4 | 法术 | 使你的英雄获得4点护甲值，并在本回合中获得+4攻击力。 | [EX1_570](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_570.png) [VAN_EX1_570](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_570.png) |
| `blessingOfKings` | 王者祝福 | Blessing of Kings | 4 | 法术 | 使一个随从获得+4/+4。（+4攻击力/+4生命值） | [CS2_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_092.png) [VAN_CS2_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_092.png) [CORE_CS2_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_092.png) |
| `bloodRazor` | 血刃剃刀 | Blood Razor | 4 | 武器 2/2 | 战吼，亡语： 对所有随从造成1点伤害。 | [ICC_064](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_064.png) [CORE_ICC_064](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_064.png) |
| `boneWraith` | 白骨怨灵 | Bone Wraith | 4 | 2/5 | 嘲讽，复生 | [ULD_275](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_275.png) |
| `brassElemental` | 铜管元素 | Brass Elemental | 4 | 3/3 | 突袭，圣盾，嘲讽，风怒 | [ETC_357](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ETC_357.png) |
| `chillbladeChampion` | 寒刃勇士 | Chillblade Champion | 4 | 3/2 | 冲锋，吸血 | [ICC_820](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_820.png) [CORE_ICC_820](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_820.png) |
| `chillwindYeti` | 冰风雪人 | Chillwind Yeti | 4 | 4/5 |  | [CS2_182](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_182.png) [VAN_CS2_182](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_182.png) [CORE_CS2_182](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_182.png) |
| `consecration_vanilla` | 奉献 | Consecration | 4 | 法术 | 对所有敌人造成2点伤害。 | [VAN_CS2_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_093.png) |
| `coolGhoul` | 酷炫的食尸鬼 | Cool Ghoul | 4 | 3/1 | 圣盾，复生 | [JAM_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/JAM_007.png) |
| `crystallineGolem` | 晶石魔像 | Crystalline Golem | 4 | 2/5 | 嘲讽。复生。亡语：为你的英雄恢复3点生命值。 | [BE_861](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BE_861.png) |
| `cultMaster` | 诅咒教派领袖 | Cult Master | 4 | 4/2 | 在一个友方随从死亡后，抽一张牌。 | [EX1_595](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_595.png) |
| `cultMaster_vanilla` | 诅咒教派领袖 | Cult Master | 4 | 4/2 | 在一个友方随从死亡后，抽一张牌。 | [VAN_EX1_595](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_595.png) |
| `darkIronDwarf` | 黑铁矮人 | Dark Iron Dwarf | 4 | 4/4 | 战吼：在本回合中，使一个随从获得+2攻击力。 | [EX1_046](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_046.png) [VAN_EX1_046](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_046.png) [CORE_EX1_046](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_046.png) |
| `darkspearBerserker` | 暗矛狂战士 | Darkspear Berserker | 4 | 5/7 | 亡语：对你的英雄造成5点伤害。 | [BAR_027](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_027.png) |
| `deathsBite` | 死亡之咬 | Death's Bite | 4 | 武器 4/2 | 亡语：对所有随从造成1点伤害。 | [FP1_021](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FP1_021.png) |
| `divineRager` | 神圣暴怒者 | Divine Rager | 4 | 5/1 | 圣盾 | [SCH_143](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_143.png) |
| `dragonlingMechanic` | 机械幼龙技工 | Dragonling Mechanic | 4 | 2/4 | 战吼：召唤一个2/1的机械幼龙。 | [EX1_025](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_025.png) [VAN_EX1_025](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_025.png) |
| `earthRevenant` | 大地亡魂 | Earth Revenant | 4 | 2/6 | 嘲讽，战吼：对所有敌方随从造成1点伤害。 | [BAR_750](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_750.png) |
| `evasiveFeywing` | 辟法灵龙 | Evasive Feywing | 4 | 5/4 | 扰魔 | [DRG_073](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_073.png) |
| `evilHeckler` | 邪灵拷问者 | Evil Heckler | 4 | 5/4 | 嘲讽 | [AT_114](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_114.png) |
| `explodingBloatbat` | 自爆肿胀蝠 | Exploding Bloatbat | 4 | 2/1 | 亡语：对所有敌方随从造成2点伤害。 | [ICC_021](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_021.png) [CORE_ICC_021](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_021.png) |
| `fantasticFirebird` | 炫目火鸟 | Fantastic Firebird | 4 | 3/5 | 风怒 | [DMF_190](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_190.png) |
| `felsoulInquisitor` | 邪魂审判官 | Felsoul Inquisitor | 4 | 1/6 | 嘲讽，吸血 | [GIL_527](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_527.png) |
| `firePlumePhoenix` | 火羽凤凰 | Fire Plume Phoenix | 4 | 3/4 | 战吼：造成3点伤害。 | [CORE_UNG_084](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_UNG_084.png) [UNG_084](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_084.png) |
| `fireball` | 火球术 | Fireball | 4 | 法术 | 造成6点伤害。 | [CORE_CS2_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_029.png) [CS2_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_029.png) [VAN_CS2_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_029.png) |
| `flamewreathedFaceless` | 投火无面者 | Flamewreathed Faceless | 4 | 7/7 | 过载：（2） | [OG_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_024.png) |
| `flankingStrike` | 侧翼打击 | Flanking Strike | 4 | 法术 | 对一个随从造成3点伤害。召唤一只3/3的狼。 | [LOOT_077](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_077.png) |
| `frigidSnobold` | 冰冷的雪地狗头人 | Frigid Snobold | 4 | 2/6 | 法术伤害+1 | [AT_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_093.png) |
| `gnomishInventor` | 侏儒发明家 | Gnomish Inventor | 4 | 2/4 | 战吼：抽一张牌。 | [CS2_147](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_147.png) [VAN_CS2_147](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_147.png) |
| `grimNecromancer` | 冷酷的死灵法师 | Grim Necromancer | 4 | 2/4 | 战吼：召唤两个1/1的骷髅。 | [ICC_026](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_026.png) [CORE_ICC_026](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_026.png) |
| `hammerOfWrath_vanilla` | 愤怒之锤 | Hammer of Wrath | 4 | 法术 | 造成3点伤害。抽一张牌。 | [VAN_CS2_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_094.png) |
| `hellfire_vanilla` | 地狱烈焰 | Hellfire | 4 | 法术 | 对所有角色造成3点伤害。 | [VAN_CS2_062](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_062.png) |
| `henchClanShadequill` | 荆棘帮箭猪 | Hench-Clan Shadequill | 4 | 4/7 | 亡语：为敌方英雄恢复5点生命值。 | [DAL_040](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_040.png) |
| `hippogryph` | 角鹰兽 | Hippogryph | 4 | 2/6 | 突袭 嘲讽 | [DRG_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_065.png) |
| `infestedTauren` | 被感染的牛头人 | Infested Tauren | 4 | 2/3 | 嘲讽 亡语：召唤一个2/2的泥浆怪。 | [OG_249](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_249.png) |
| `infestedWolf` | 寄生恶狼 | Infested Wolf | 4 | 3/3 | 亡语：召唤两只1/1的蜘蛛。 | [OG_216](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_216.png) |
| `jinyuWaterspeaker` | 锦鱼人水语者 | Jinyu Waterspeaker | 4 | 4/6 | 战吼：恢复6点生命值。过载：（1） | [CFM_061](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_061.png) [CORE_CFM_061](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CFM_061.png) |
| `keeperOfTheGrove` | 丛林守护者 | Keeper of the Grove | 4 | 2/4 | 抉择：造成2点伤害；或者沉默一个随从。 | [EX1_166](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_166.png) [VAN_EX1_166](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_166.png) |
| `knifeVendor` | 小刀商贩 | Knife Vendor | 4 | 3/4 | 战吼：对每个英雄造成4点伤害。 | [DMF_066](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_066.png) |
| `korkronElite` | 库卡隆精英卫士 | Kor'kron Elite | 4 | 4/3 | 冲锋 | [NEW1_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_011.png) [VAN_NEW1_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_011.png) |
| `leeroyJenkins_vanilla` | 火车王里诺艾 | Leeroy Jenkins | 4 | 6/2 | 冲锋，战吼： 为你的对手召唤两条1/1的雏龙。 | [VAN_EX1_116](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_116.png) |
| `lifedrinker` | 吸血蚊 | Lifedrinker | 4 | 3/3 | 战吼：对敌方英雄造成3点伤害。为你的英雄恢复3点生命值。 | [CORE_GIL_622](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GIL_622.png) [GIL_622](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_622.png) |
| `lostTallstrider` | 迷失的陆行鸟 | Lost Tallstrider | 4 | 5/4 |  | [GVG_071](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_071.png) |
| `markedShot` | 标记射击 | Marked Shot | 4 | 法术 | 对一个随从造成4点伤害。发现一张法术牌。 | [DAL_371](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_371.png) [CORE_DAL_371](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_DAL_371.png) |
| `massDispel` | 群体驱散 | Mass Dispel | 4 | 法术 | 沉默所有敌方随从，抽一张牌。 | [EX1_626](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_626.png) [VAN_EX1_626](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_626.png) |
| `mogushanWarden` | 魔古山守望者 | Mogu'shan Warden | 4 | 1/7 | 嘲讽 | [EX1_396](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_396.png) [VAN_EX1_396](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_396.png) |
| `nightHowler` | 暗夜嗥狼 | Night Howler | 4 | 3/4 | 每当本随从受到伤害，获得+2攻击力。 | [ICC_031](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_031.png) [CORE_ICC_031](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_031.png) |
| `oasisSnapjaw` | 绿洲钳嘴龟 | Oasis Snapjaw | 4 | 2/7 |  | [CS2_119](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_119.png) [VAN_CS2_119](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_119.png) |
| `ogreMagi` | 食人魔法师 | Ogre Magi | 4 | 4/4 | 法术伤害+1 | [CS2_197](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_197.png) [VAN_CS2_197](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_197.png) |
| `parkPanther` | 花园猎豹 | Park Panther | 4 | 4/4 | 突袭 每当本随从攻击时，使你的英雄在本回合中获得+3攻击力。 | [SW_431](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SW_431.png) [CORE_SW_431](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_SW_431.png) |
| `pitLord` | 深渊领主 | Pit Lord | 4 | 5/6 | 战吼：对你的英雄造成5点伤害。 | [EX1_313](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_313.png) [VAN_EX1_313](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_313.png) |
| `pollutedHoarder` | 被感染的贮藏者 | Polluted Hoarder | 4 | 4/2 | 亡语：抽一张牌。 | [OG_323](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_323.png) |
| `powerInfusion` | 能量灌注 | Power Infusion | 4 | 法术 | 使一个随从获得+2/+6。 | [EX1_194](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_194.png) [CORE_EX1_194](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_194.png) |
| `pridesFury` | 狮群之怒 | Pride's Fury | 4 | 法术 | 使你的所有随从获得+1/+3。 | [BAR_534](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_534.png) |
| `priestOfTheFeast` | 宴会牧师 | Priest of the Feast | 4 | 3/6 | 每当你施放一个法术，为你的英雄恢复3点生命值。 | [KAR_035](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_035.png) |
| `refreshmentVendor` | 零食商贩 | Refreshment Vendor | 4 | 3/5 | 战吼：为每个英雄恢复4点生命值。 | [AT_111](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_111.png) |
| `remorselessWinter` | 冷酷严冬 | Remorseless Winter | 4 | 法术 | 对所有敌人造成2点伤害。抽一张牌。 | [RLK_709](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_709.png) |
| `restlessMummy` | 焦躁的木乃伊 | Restless Mummy | 4 | 3/2 | 突袭，复生 | [ULD_206](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_206.png) |
| `rodentNest` | 老鼠窝 | Rodent Nest | 4 | 2/2 | 亡语：召唤五只1/1的老鼠。 | [SW_455](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SW_455.png) |
| `rumbletuskShaker` | 暴牙震颤者 | Rumbletusk Shaker | 4 | 3/2 | 亡语：召唤一个3/2的暴牙破坏者。 | [TRL_531](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_531.png) |
| `screwjankClunker` | 废旧螺栓机甲 | Screwjank Clunker | 4 | 2/5 | 战吼：使一个友方机械获得+2/+2。 | [GVG_055](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_055.png) |
| `senjinShieldmasta` | 森金持盾卫士 | Sen'jin Shieldmasta | 4 | 3/5 | 嘲讽 | [CORE_CS2_179](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_179.png) [CS2_179](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_179.png) [VAN_CS2_179](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_179.png) |
| `shellshifter` | 变形神龟 | Shellshifter | 4 | 3/3 | 抉择：变形成为5/3并具有潜行；或者变形成为3/5并具有嘲讽。 | [UNG_101](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_101.png) |
| `shroomBrewer` | 蘑菇酿酒师 | Shroom Brewer | 4 | 4/4 | 战吼： 恢复4点生命值。 | [LOOT_291](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_291.png) |
| `silvermoonGuardian` | 银月城卫兵 | Silvermoon Guardian | 4 | 3/3 | 圣盾 | [EX1_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_023.png) [VAN_EX1_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_023.png) |
| `siphonSoul` | 灵魂虹吸 | Siphon Soul | 4 | 法术 | 消灭一个随从，为你的英雄恢复3点生命值。 | [CORE_EX1_309](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_309.png) [EX1_309](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_309.png) |
| `spellbreaker` | 破法者 | Spellbreaker | 4 | 4/3 | 战吼： 沉默一个随从。 | [EX1_048](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_048.png) [VAN_EX1_048](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_048.png) |
| `steelRager` | 钢铁暴怒者 | Steel Rager | 4 | 5/1 | 突袭 | [BOT_603](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_603.png) |
| `stegodon` | 剑龙 | Stegodon | 4 | 2/6 | 嘲讽 | [UNG_810](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_810.png) |
| `stormwindKnight` | 暴风城骑士 | Stormwind Knight | 4 | 2/5 | 冲锋 | [CS2_131](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_131.png) [VAN_CS2_131](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_131.png) |
| `thickhideKodo` | 厚皮科多兽 | Thickhide Kodo | 4 | 3/5 | 嘲讽，亡语：获得5点护甲值。 | [BAR_535](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_535.png) [CORE_BAR_535](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BAR_535.png) |
| `tombSpider` | 墓穴蜘蛛 | Tomb Spider | 4 | 3/3 | 战吼：发现一张野兽牌。 | [LOE_047](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOE_047.png) |
| `travelingHealer` | 旅行医者 | Traveling Healer | 4 | 3/2 | 圣盾，战吼：恢复3点生命值。 | [DAL_078](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_078.png) |
| `twilightSummoner` | 暮光召唤师 | Twilight Summoner | 4 | 1/1 | 亡语：召唤一个5/5的无面破坏者。 | [OG_272](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_272.png) |
| `unpoweredSteambot` | 破铜烂铁机器人 | Unpowered Steambot | 4 | 0/9 | 嘲讽 | [GIL_809](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_809.png) |
| `venomstrikeBow` | 毒袭之弓 | Venomstrike Bow | 4 | 武器 1/2 | 剧毒 | [WC_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WC_037.png) |
| `violetTeacher` | 紫罗兰教师 | Violet Teacher | 4 | 3/5 | 每当你施放一个法术，召唤一个1/1的紫罗兰学徒。 | [NEW1_026](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_026.png) [VAN_NEW1_026](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_026.png) [CORE_NEW1_026](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_NEW1_026.png) |
| `virmenSensei` | 兔妖教头 | Virmen Sensei | 4 | 4/4 | 战吼：使一个友方野兽获得+3/+3。 | [CFM_816](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_816.png) [WON_300](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_300.png) |
| `walkThePlank` | 走跳板 | Walk the Plank | 4 | 法术 | 消灭一个未受伤的随从。 | [TRL_157](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_157.png) |
| `warsongOutrider` | 战歌侦察骑兵 | Warsong Outrider | 4 | 5/4 | 突袭 | [CS3_030](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS3_030.png) [CORE_CS3_030](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS3_030.png) |
| `worgenGreaser` | 狼人欺诈者 | Worgen Greaser | 4 | 6/5 |  | [CFM_665](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_665.png) [WON_366](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_366.png) |
| `abomination` | 憎恶 | Abomination | 5 | 4/4 | 嘲讽，亡语：对所有角色造成2点伤害。 | [EX1_097](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_097.png) |
| `abomination_vanilla` | 憎恶 | Abomination | 5 | 4/4 | 嘲讽，亡语：对所有角色造成2点伤害。 | [VAN_EX1_097](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_097.png) |
| `amberWatcher` | 琥珀看守者 | Amber Watcher | 5 | 4/6 | 战吼： 恢复8点生命值。 | [DRG_226](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_226.png) [CORE_DRG_226](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_DRG_226.png) |
| `antiqueHealbot` | 老式治疗机器人 | Antique Healbot | 5 | 3/3 | 战吼：为你的英雄恢复8点生命值。 | [GVG_069](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_069.png) |
| `arcaniteReaper` | 奥金斧 | Arcanite Reaper | 5 | 武器 5/2 |  | [CS2_112](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_112.png) [VAN_CS2_112](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_112.png) |
| `assassinate_vanilla` | 刺杀 | Assassinate | 5 | 法术 | 消灭一个敌方随从。 | [VAN_CS2_076](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_076.png) |
| `assassinsBlade_vanilla` | 刺客之刃 | Assassin's Blade | 5 | 武器 3/4 |  | [VAN_CS2_080](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_080.png) |
| `azureDrake` | 碧蓝幼龙 | Azure Drake | 5 | 4/5 | 法术伤害+1，战吼：抽一张牌。 | [EX1_284](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_284.png) [CORE_EX1_284](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_284.png) |
| `azureDrake_vanilla` | 碧蓝幼龙 | Azure Drake | 5 | 4/4 | 法术伤害+1，战吼：抽一张牌。 | [VAN_EX1_284](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_284.png) |
| `beetlemancy` | 甲虫通灵术 | Beetlemancy | 5 | 法术 | 抉择：获得12点护甲值；或者召唤两只3/3并具有嘲讽的甲虫。 | [RLK_654](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_654.png) |
| `bigOlWhelp` | 雏龙巨婴 | Big Ol' Whelp | 5 | 5/5 | 战吼：抽一张牌。 | [DRG_054](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_054.png) |
| `bittertideHydra` | 苦潮多头蛇 | Bittertide Hydra | 5 | 8/8 | 每当本随从受到伤害，对你的英雄造成3点伤害。 | [UNG_087](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_087.png) |
| `bloodlust` | 嗜血 | Bloodlust | 5 | 法术 | 在本回合中，使你的所有随从获得+3攻击力。 | [CS2_046](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_046.png) [VAN_CS2_046](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_046.png) [CORE_CS2_046](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_046.png) |
| `bloodworm` | 血虫 | Bloodworm | 5 | 4/4 | 吸血 | [ICC_905](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_905.png) [CORE_ICC_905](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_905.png) |
| `boomkin` | 暴烈枭兽 | Boomkin | 5 | 4/5 | 抉择：为你的英雄恢复8点生命值；或者造成4点伤害。 | [CORE_ONY_018](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ONY_018.png) [ONY_018](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ONY_018.png) |
| `bootyBayBodyguard` | 藏宝海湾保镖 | Booty Bay Bodyguard | 5 | 5/4 | 嘲讽 | [CS2_187](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_187.png) [VAN_CS2_187](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_187.png) |
| `burningBladeAcolyte` | 火刃侍僧 | Burning Blade Acolyte | 5 | 1/1 | 亡语：召唤一个5/8并具有嘲讽的恶魔生物。 | [BAR_072](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_072.png) |
| `chaosNova` | 混乱新星 | Chaos Nova | 5 | 法术 | 对所有随从造成4点伤害。 | [BT_235](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_235.png) [CORE_BT_235](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_235.png) |
| `clockworkKnight` | 发条骑士 | Clockwork Knight | 5 | 5/5 | 战吼：使一个友方机械获得+1/+1。 | [AT_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_096.png) |
| `corruptedHealbot` | 腐化治疗机器人 | Corrupted Healbot | 5 | 6/6 | 亡语：为敌方英雄恢复8点生命值。 | [OG_147](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_147.png) |
| `crazedChemist` | 疯狂的药剂师 | Crazed Chemist | 5 | 4/4 | 连击：使一个友方随从获得+4攻击力。 | [CORE_BOT_576](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BOT_576.png) [BOT_576](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_576.png) |
| `dalaranCrusader` | 达拉然圣剑士 | Dalaran Crusader | 5 | 5/4 | 圣盾 | [DAL_085](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_085.png) |
| `darkscaleHealer` | 暗鳞治愈者 | Darkscale Healer | 5 | 4/5 | 战吼：为所有友方角色恢复2点生命值。 | [DS1_055](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DS1_055.png) |
| `darkscaleHealer_vanilla` | 暗鳞治愈者 | Darkscale Healer | 5 | 4/5 | 战吼：为所有友方角色恢复2点生命值。 | [VAN_DS1_055](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_DS1_055.png) |
| `darkshireAlchemist` | 夜色镇炼金师 | Darkshire Alchemist | 5 | 5/5 | 战吼： 恢复5点生命值。 | [OG_234](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_234.png) [WON_315](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_315.png) |
| `despicableDreadlord` | 卑鄙的恐惧魔王 | Despicable Dreadlord | 5 | 4/6 | 在你的回合结束时，对所有敌方随从造成1点伤害。 | [ICC_075](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_075.png) [CORE_ICC_075](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_075.png) |
| `doomhammer` | 毁灭之锤 | Doomhammer | 5 | 武器 2/8 | 风怒，过载：（2） | [EX1_567](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_567.png) [VAN_EX1_567](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_567.png) [CORE_EX1_567](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_567.png) |
| `druidOfTheClaw_vanilla` | 利爪德鲁伊 | Druid of the Claw | 5 | 4/4 | 抉择：冲锋；或者获得+2生命值并具有嘲讽。 | [VAN_EX1_165](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_165.png) |
| `eMPOperative` | 电磁脉冲特工 | E.M.P. Operative | 5 | 3/3 | 战吼： 消灭一个机械。 | [BOT_540](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_540.png) |
| `earthElemental` | 土元素 | Earth Elemental | 5 | 7/9 | 嘲讽，过载：（2） | [CORE_EX1_250](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_250.png) [EX1_250](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_250.png) |
| `earthElemental_vanilla` | 土元素 | Earth Elemental | 5 | 7/8 | 嘲讽，过载：（3） | [VAN_EX1_250](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_250.png) |
| `earthenDrake` | 土石幼龙 | Earthen Drake | 5 | 4/4 | 在你的回合结束时，对敌方英雄造成4点伤害。 | [CATA_999](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CATA_999.png) |
| `etherealConjurer` | 虚灵巫师 | Ethereal Conjurer | 5 | 6/4 | 战吼：发现一张法术牌。 | [LOE_003](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOE_003.png) [CORE_LOE_003](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_LOE_003.png) |
| `fenCreeper` | 沼泽爬行者 | Fen Creeper | 5 | 3/6 | 嘲讽 | [CS1_069](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS1_069.png) [VAN_CS1_069](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS1_069.png) |
| `flameLance` | 炎枪术 | Flame Lance | 5 | 法术 | 对一个随从造成25点伤害。 | [AT_001](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_001.png) [WON_341](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_341.png) |
| `formerChamp` | 退役冠军 | Former Champ | 5 | 1/1 | 战吼：召唤一个5/5的赛场新秀。 | [TRL_151](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_151.png) |
| `gadgetzanAuctioneer_vanilla` | 加基森拍卖师 | Gadgetzan Auctioneer | 5 | 4/4 | 每当你施放一个法术，抽一张牌。 | [VAN_EX1_095](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_095.png) |
| `ghostlyCharger` | 幽灵战马 | Ghostly Charger | 5 | 3/4 | 圣盾，突袭 | [GIL_545](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_545.png) |
| `grookFuMaster` | 功夫大师 | Grook Fu Master | 5 | 3/5 | 风怒 | [CFM_666](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_666.png) |
| `gurubashiBerserker` | 古拉巴什狂暴者 | Gurubashi Berserker | 5 | 2/8 | 每当本随从受到伤害，获得+3攻击力。 | [EX1_399](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_399.png) [CORE_EX1_399](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_399.png) |
| `gurubashiBerserker_vanilla` | 古拉巴什狂暴者 | Gurubashi Berserker | 5 | 2/7 | 每当本随从受到伤害，获得+3攻击力。 | [VAN_EX1_399](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_399.png) |
| `hemetNesingwary` | 赫米特·奈辛瓦里 | Hemet Nesingwary | 5 | 6/3 | 战吼： 消灭一个野兽。 | [GVG_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_120.png) |
| `holyNova_vanilla` | 神圣新星 | Holy Nova | 5 | 法术 | 对所有敌人造成2点伤害，为所有友方角色恢复2点生命值。 | [VAN_CS1_112](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS1_112.png) |
| `kabalSongstealer` | 暗金教窃歌者 | Kabal Songstealer | 5 | 5/5 | 战吼： 沉默一个随从。 | [CFM_657](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_657.png) |
| `leeroyJenkins` | 火车王里诺艾 | Leeroy Jenkins | 5 | 6/2 | 冲锋，战吼： 为你的对手召唤两条1/1的雏龙。 | [EX1_116](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_116.png) [CORE_EX1_116](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_116.png) |
| `mechanoEgg` | 机械蛋 | Mechano-Egg | 5 | 0/5 | 亡语：召唤一个8/8的机械暴龙。 | [BOT_537](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_537.png) |
| `mistrunner` | 迷雾行者 | Mistrunner | 5 | 4/4 | 战吼：使一个友方随从获得+3/+3。过载：（1） | [YOP_022](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/YOP_022.png) |
| `muckHunter` | 泥沼狩猎者 | Muck Hunter | 5 | 5/8 | 突袭，战吼：为你的对手召唤两个2/1的泥沼怪。 | [GIL_682](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_682.png) |
| `nightblade` | 夜刃刺客 | Nightblade | 5 | 4/4 | 战吼：对敌方英雄造成3点伤害。 | [EX1_593](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_593.png) [VAN_EX1_593](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_593.png) |
| `oc91Chariot` | OC91战车 | OC91 Chariot | 5 | 5/5 | 在你使用一张随从牌后，抽一张牌。 | [BE_701](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BE_701.png) |
| `pitFighter` | 格斗士 | Pit Fighter | 5 | 5/6 |  | [AT_101](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_101.png) |
| `powerWordTentacles` | 真言术：触 | Power Word: Tentacles | 5 | 法术 | 使一个随从获得+2/+6。 | [OG_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_094.png) |
| `psychOTron` | 闹闹机器人 | Psych-o-Tron | 5 | 3/4 | 嘲讽 圣盾 | [OG_145](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_145.png) |
| `redManaWyrm` | 猩红法力浮龙 | Red Mana Wyrm | 5 | 2/6 | 每当你施放一个法术，便获得+2攻击力。 | [CFM_060](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_060.png) |
| `rocketHopper` | 火箭跳蛙 | Rocket Hopper | 5 | 10/10 | 突袭。过载：（4） | [MIS_306](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/MIS_306.png) |
| `rottenApplebaum` | 腐烂的苹果树 | Rotten Applebaum | 5 | 4/6 | 嘲讽。亡语：为你的英雄恢复6点生命值。 | [GIL_667](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_667.png) [CORE_GIL_667](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GIL_667.png) |
| `rustyRecycler` | 生锈的回收机器人 | Rusty Recycler | 5 | 2/6 | 嘲讽，吸血 | [BOT_050](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_050.png) |
| `saltyDog` | 熟练的水手 | Salty Dog | 5 | 7/4 |  | [GVG_070](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_070.png) |
| `shadoPanRider` | 影踪骁骑兵 | Shado-Pan Rider | 5 | 3/7 | 连击： 获得+4攻击力。 | [AT_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_028.png) [WON_316](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_316.png) |
| `shieldmaiden` | 盾甲侍女 | Shieldmaiden | 5 | 5/5 | 战吼： 获得5点护甲值。 | [GVG_053](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_053.png) [CORE_GVG_053](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_053.png) |
| `silverHandKnight` | 白银之手骑士 | Silver Hand Knight | 5 | 4/4 | 战吼：召唤一个2/2的侍从。 | [CS2_151](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_151.png) [VAN_CS2_151](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_151.png) |
| `spectralKnight` | 鬼灵骑士 | Spectral Knight | 5 | 4/6 | 扰魔 | [FP1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FP1_008.png) |
| `sprint` | 疾跑 | Sprint | 5 | 法术 | 抽四张牌。 | [CS2_077](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_077.png) [CORE_CS2_077](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_077.png) |
| `starfall` | 星辰坠落 | Starfall | 5 | 法术 | 抉择：对一个随从造成5点伤害；或者对所有敌方随从造成2点伤害。 | [NEW1_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_007.png) [VAN_NEW1_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_007.png) |
| `stewardOfScrolls` | 卷轴管理者 | Steward of Scrolls | 5 | 4/4 | 法术伤害+1 战吼：发现一张法术牌。 | [SCH_245](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_245.png) |
| `stormpikeCommando` | 雷矛特种兵 | Stormpike Commando | 5 | 4/2 | 战吼：造成2点伤害。 | [CS2_150](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_150.png) [VAN_CS2_150](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_150.png) |
| `stranglethornTiger` | 荆棘谷猛虎 | Stranglethorn Tiger | 5 | 5/5 | 潜行 | [CORE_EX1_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_028.png) [EX1_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_028.png) [VAN_EX1_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_028.png) |
| `templeEnforcer` | 圣殿执行者 | Temple Enforcer | 5 | 5/6 | 战吼：使一个友方随从获得+3生命值。 | [EX1_623](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_623.png) [CORE_EX1_623](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_623.png) |
| `troggGloomeater` | 穴居人食菌者 | Trogg Gloomeater | 5 | 1/5 | 嘲讽 剧毒 | [LOOT_315](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_315.png) |
| `twilightRunner` | 暮色奔行豹 | Twilight Runner | 5 | 5/4 | 潜行 每当本随从攻击，抽两张牌。 | [SCH_616](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_616.png) |
| `venomancer` | 制毒师 | Venomancer | 5 | 2/5 | 剧毒 | [ICC_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_032.png) [CORE_ICC_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_032.png) |
| `vilebroodSkitterer` | 邪巢诱捕蛛 | Vilebrood Skitterer | 5 | 1/3 | 剧毒，突袭 | [GIL_562](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_562.png) |
| `vilespineSlayer` | 邪脊吞噬者 | Vilespine Slayer | 5 | 3/4 | 连击： 消灭一个随从。 | [UNG_064](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_064.png) |
| `wastelandAssassin` | 废土刺客 | Wasteland Assassin | 5 | 4/2 | 潜行，复生 | [ULD_274](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_274.png) |
| `ancientOfBlossoms` | 远古之树 | Ancient of Blossoms | 6 | 3/8 | 嘲讽 | [CFM_854](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_854.png) |
| `archmage` | 大法师 | Archmage | 6 | 4/7 | 法术伤害+1 | [CS2_155](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_155.png) [VAN_CS2_155](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_155.png) |
| `argentCommander` | 银色指挥官 | Argent Commander | 6 | 4/2 | 冲锋 圣盾 | [EX1_067](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_067.png) [VAN_EX1_067](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_067.png) |
| `avengingWrath` | 复仇之怒 | Avenging Wrath | 6 | 法术 | 造成8点伤害，随机分配到所有敌人身上。 | [EX1_384](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_384.png) [VAN_EX1_384](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_384.png) |
| `blizzard` | 暴风雪 | Blizzard | 6 | 法术 | 对所有敌方随从造成2点伤害，并使其冻结。 | [CORE_CS2_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_028.png) [CS2_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_028.png) [VAN_CS2_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_028.png) |
| `boulderfistOgre` | 石拳食人魔 | Boulderfist Ogre | 6 | 6/7 |  | [Core_CS2_200](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/Core_CS2_200.png) [CS2_200](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_200.png) [VAN_CS2_200](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_200.png) |
| `cairneBloodhoof` | 凯恩·血蹄 | Cairne Bloodhoof | 6 | 5/5 | 嘲讽。亡语：召唤一个5/5的贝恩·血蹄。 | [CORE_EX1_110](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_110.png) [EX1_110](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_110.png) |
| `cairneBloodhoof_vanilla` | 凯恩·血蹄 | Cairne Bloodhoof | 6 | 4/5 | 亡语：召唤一个4/5的贝恩·血蹄。 | [VAN_EX1_110](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_110.png) |
| `cityArchitect` | 城市建筑师 | City Architect | 6 | 4/4 | 战吼： 召唤两个0/5并具有嘲讽的城堡石墙。 | [SW_076](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SW_076.png) |
| `corruptedAshbringer` | 堕落的灰烬使者 | Corrupted Ashbringer | 6 | 武器 5/2 | 吸血 | [RLK_067](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_067.png) [LEG_RLK_067](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LEG_RLK_067.png) |
| `dragonmawSkyStalker` | 龙喉巡天者 | Dragonmaw Sky Stalker | 6 | 5/6 | 亡语：召唤一个3/4的龙骑士。 | [BT_726](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_726.png) |
| `druidOfTheClaw` | 利爪德鲁伊 | Druid of the Claw | 6 | 4/6 | 抉择：变形成为7/6并具有突袭；或者变形成为4/9并具有嘲讽。 | [EX1_165](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_165.png) [CORE_EX1_165](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_165.png) |
| `eccentricScribe` | 古怪的铭文师 | Eccentric Scribe | 6 | 6/4 | 亡语：召唤四个1/1的复仇卷轴。 | [DAL_566](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_566.png) |
| `emeraldExplorer` | 翡翠龙探险者 | Emerald Explorer | 6 | 4/8 | 嘲讽 战吼：发现一张龙牌。 | [DRG_313](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_313.png) |
| `evasiveWyrm` | 辟法巨龙 | Evasive Wyrm | 6 | 5/4 | 突袭。圣盾。扰魔 | [CORE_DRG_079](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_DRG_079.png) [DRG_079](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_079.png) |
| `evergreenStag` | 常青雄鹿 | Evergreen Stag | 6 | 6/7 | 扰魔。吸血。嘲讽 | [EDR_272](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EDR_272.png) |
| `felfirePotion` | 邪火药水 | Felfire Potion | 6 | 法术 | 对所有角色造成5点伤害。 | [CFM_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_094.png) |
| `fireElemental` | 火元素 | Fire Elemental | 6 | 6/5 | 战吼：造成4点伤害。 | [CORE_CS2_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_042.png) [CS2_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_042.png) |
| `fireElemental_vanilla` | 火元素 | Fire Elemental | 6 | 6/5 | 战吼：造成3点伤害。 | [VAN_CS2_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_042.png) |
| `frostElemental` | 冰霜元素 | Frost Elemental | 6 | 5/5 | 战吼： 冻结一个角色。 | [EX1_283](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_283.png) |
| `frostElemental_vanilla` | 冰霜元素 | Frost Elemental | 6 | 5/5 | 战吼： 冻结一个角色。 | [VAN_EX1_283](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_283.png) |
| `gyrocopter` | 旋翼机 | Gyrocopter | 6 | 4/5 | 突袭，风怒 | [DRG_061](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_061.png) |
| `hammerOfTheNaaru` | 纳鲁之锤 | Hammer of the Naaru | 6 | 武器 3/3 | 战吼：召唤一个6/6并具有嘲讽的神圣元素。 | [DMF_238](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_238.png) [CORE_DMF_238](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_DMF_238.png) |
| `hogger` | 霍格 | Hogger | 6 | 4/4 | 在你的回合结束时，召唤一个2/2并具有嘲讽的豺狼人。 | [NEW1_040](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_040.png) [VAN_NEW1_040](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_040.png) |
| `holyFire` | 神圣之火 | Holy Fire | 6 | 法术 | 造成5点伤害。为你的英雄恢复5点生命值。 | [EX1_624](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_624.png) [VAN_EX1_624](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_624.png) |
| `judiciousJunior` | 踏实的大三学姐 | Judicious Junior | 6 | 4/9 | 吸血 | [SCH_712](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_712.png) |
| `khartutDefender` | 卡塔图防御者 | Khartut Defender | 6 | 3/4 | 嘲讽，复生。亡语：为你的英雄恢复3点生命值。 | [ULD_208](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_208.png) |
| `layOnHands` | 圣疗术 | Lay on Hands | 6 | 法术 | 恢复8点生命值，抽三张牌。 | [EX1_354](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_354.png) [WON_048](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_048.png) |
| `lightshowerElemental` | 光沐元素 | Lightshower Elemental | 6 | 6/6 | 嘲讽。亡语：为所有友方角色恢复8点生命值。 | [CORE_BAR_310](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BAR_310.png) [BAR_310](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_310.png) |
| `lordOfTheArena` | 竞技场主宰 | Lord of the Arena | 6 | 6/5 | 嘲讽 | [CS2_162](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_162.png) [VAN_CS2_162](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_162.png) |
| `maexxna` | 迈克斯纳 | Maexxna | 6 | 2/8 | 剧毒 | [FP1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FP1_010.png) |
| `mechanicalWhelp` | 机械雏龙 | Mechanical Whelp | 6 | 2/2 | 亡语：召唤一个7/7的机械巨龙。 | [BOT_066](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_066.png) |
| `moonwell` | 月亮井 | Moonwell | 6 | 法术 | 对所有敌方角色造成4点伤害。为所有友方角色恢复4点生命值。 | [EDR_476](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EDR_476.png) |
| `priestessOfElune` | 艾露恩的女祭司 | Priestess of Elune | 6 | 5/4 | 战吼：为你的英雄恢复4点生命值。 | [EX1_583](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_583.png) [VAN_EX1_583](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_583.png) |
| `rainOfToads` | 蟾蜍雨 | Rain of Toads | 6 | 法术 | 召唤三个2/4并具有嘲讽的蟾蜍。过载：（3） | [TRL_351](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_351.png) |
| `recklessRocketeer` | 鲁莽火箭兵 | Reckless Rocketeer | 6 | 5/2 | 冲锋 | [CS2_213](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_213.png) [VAN_CS2_213](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_213.png) |
| `sabretoothStalker` | 剑齿追猎者 | Sabretooth Stalker | 6 | 8/2 | 潜行 | [UNG_812](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_812.png) |
| `safeguard` | 机械保险箱 | Safeguard | 6 | 4/5 | 嘲讽，亡语：召唤一个0/5并具有嘲讽的保险柜。 | [DAL_088](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_088.png) |
| `savannahHighmane` | 长鬃草原狮 | Savannah Highmane | 6 | 7/5 | 亡语：召唤两只2/2的土狼。 | [EX1_534](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_534.png) [CORE_EX1_534](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_534.png) |
| `savannahHighmane_vanilla` | 长鬃草原狮 | Savannah Highmane | 6 | 6/5 | 亡语：召唤两只2/2的土狼。 | [VAN_EX1_534](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_534.png) |
| `scalebreakerBulwark` | 破鳞盾卫 | Scalebreaker Bulwark | 6 | 3/6 | 在你的回合结束时，对所有敌人造成2点伤害。 | [CATA_475](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CATA_475.png) |
| `sewerImp` | 下水道小鬼 | Sewer Imp | 6 | 4/6 | 嘲讽。亡语：对所有敌人造成2点伤害。 | [JAIL_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/JAIL_007.png) |
| `shieldOfAskara` | 阿斯卡拉之盾 | Shield of Askara | 6 | 4/8 | 嘲讽 吸血。圣盾 | [GDB_452](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GDB_452.png) |
| `silverfuryStalwart` | 银怒坚兵 | Silverfury Stalwart | 6 | 4/8 | 突袭。扰魔。嘲讽 | [RLK_602](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_602.png) |
| `siphonSoul_vanilla` | 灵魂虹吸 | Siphon Soul | 6 | 法术 | 消灭一个随从，为你的英雄恢复3点生命值。 | [VAN_EX1_309](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_309.png) |
| `starfire` | 星火术 | Starfire | 6 | 法术 | 造成5点伤害。抽一张牌。 | [EX1_173](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_173.png) [VAN_EX1_173](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_173.png) |
| `stoneDrake` | 岩石幼龙 | Stone Drake | 6 | 2/8 | 圣盾，嘲讽，吸血，扰魔。 | [DEEP_006](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DEEP_006.png) |
| `sunwalker` | 烈日行者 | Sunwalker | 6 | 4/5 | 嘲讽 圣盾 | [EX1_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_032.png) [VAN_EX1_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_032.png) |
| `templeEnforcer_vanilla` | 圣殿执行者 | Temple Enforcer | 6 | 6/6 | 战吼：使一个友方随从获得+3生命值。 | [VAN_EX1_623](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_623.png) |
| `theBeast` | 比斯巨兽 | The Beast | 6 | 9/7 | 亡语： 为你的对手召唤一个3/3的皮普·急智。 | [EX1_577](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_577.png) |
| `theBeast_vanilla` | 比斯巨兽 | The Beast | 6 | 9/7 | 亡语： 为你的对手召唤一个3/3的皮普·急智。 | [VAN_EX1_577](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_577.png) |
| `violetWarden` | 紫罗兰典狱官 | Violet Warden | 6 | 4/7 | 嘲讽 法术伤害+1 | [DAL_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_096.png) |
| `windfuryHarpy` | 风怒鹰身人 | Windfury Harpy | 6 | 4/5 | 风怒 | [EX1_033](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_033.png) [VAN_EX1_033](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_033.png) |
| `allTerrainVoidhound` | 全地形虚空猎犬 | All Terrain Voidhound | 7 | 5/8 | 每当本随从攻击时，使你的英雄在本回合中获得+5攻击力。 | [VAC_930](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAC_930.png) |
| `amaniWarBear` | 阿曼尼战熊 | Amani War Bear | 7 | 5/7 | 突袭 嘲讽 | [TRL_550](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_550.png) |
| `ancientOfLore` | 知识古树 | Ancient of Lore | 7 | 7/7 | 抉择：抽两张牌；或者恢复7点生命值。 | [NEW1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_008.png) [CORE_NEW1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_NEW1_008.png) |
| `ancientOfLore_vanilla` | 知识古树 | Ancient of Lore | 7 | 5/5 | 抉择：抽两张牌；或者恢复5点生命值。 | [VAN_NEW1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_008.png) |
| `ancientOfWar` | 战争古树 | Ancient of War | 7 | 5/5 | 抉择： +5攻击力；或者+5生命值并具有嘲讽。 | [EX1_178](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_178.png) [VAN_EX1_178](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_178.png) [CORE_EX1_178](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_178.png) |
| `bloodTrollSapper` | 鲜血巨魔工兵 | Blood Troll Sapper | 7 | 5/8 | 在一个友方随从死亡后，对敌方英雄造成2点伤害。 | [TRL_257](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_257.png) |
| `bogCreeper` | 毒沼爬行者 | Bog Creeper | 7 | 6/8 | 嘲讽 | [OG_153](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_153.png) |
| `bonechewerVanguard` | 噬骨先锋 | Bonechewer Vanguard | 7 | 4/10 | 嘲讽 每当本随从受到伤害，便获得+2攻击力。 | [BT_716](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_716.png) |
| `capturedJormungar` | 俘获的冰虫 | Captured Jormungar | 7 | 5/9 |  | [AT_102](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_102.png) |
| `coreHound` | 熔火恶犬 | Core Hound | 7 | 9/5 |  | [CS2_201](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_201.png) |
| `coreHound_vanilla` | 熔火恶犬 | Core Hound | 7 | 9/5 |  | [VAN_CS2_201](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_201.png) |
| `evasiveDrakonid` | 辟法龙人 | Evasive Drakonid | 7 | 7/7 | 嘲讽。扰魔 | [DRG_310](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_310.png) |
| `fearsomeDoomguard` | 恐怖末日守卫 | Fearsome Doomguard | 7 | 6/8 |  | [AT_020](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_020.png) |
| `flamestrike` | 烈焰风暴 | Flamestrike | 7 | 法术 | 对所有敌方随从造成5点伤害。 | [CORE_CS2_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_032.png) [CS2_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_032.png) |
| `flamestrike_vanilla` | 烈焰风暴 | Flamestrike | 7 | 法术 | 对所有敌方随从造成4点伤害。 | [VAN_CS2_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_032.png) |
| `furiousEttin` | 暴怒的双头巨人 | Furious Ettin | 7 | 5/9 | 嘲讽 | [GIL_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_120.png) |
| `gadgetzanAuctioneer` | 加基森拍卖师 | Gadgetzan Auctioneer | 7 | 4/4 | 每当你施放一个法术，抽一张牌。 | [EX1_095](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_095.png) [CORE_EX1_095](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_095.png) |
| `giantTumbleweed` | 巨型风滚草！ | Giant Tumbleweed!!! | 7 | 法术 | 对所有随从造成6点伤害。召唤一个6/6的风滚草。 | [WW_090](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WW_090.png) |
| `gladiatorsLongbow` | 角斗士的长弓 | Gladiator's Longbow | 7 | 武器 5/2 | 你的英雄在攻击时免疫。 | [DS1_188](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DS1_188.png) [VAN_DS1_188](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_DS1_188.png) |
| `grotesqueDragonhawk` | 畸变的龙鹰 | Grotesque Dragonhawk | 7 | 5/5 | 风怒 | [OG_152](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_152.png) |
| `guardianOfKings` | 列王守卫 | Guardian of Kings | 7 | 5/7 | 嘲讽，战吼：为你的英雄恢复6点生命值。 | [CS2_088](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_088.png) [CORE_CS2_088](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_088.png) |
| `guardianOfKings_vanilla` | 列王守卫 | Guardian of Kings | 7 | 5/6 | 战吼：为你的英雄恢复6点生命值。 | [VAN_CS2_088](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_088.png) |
| `hoggerDoomOfElwynn` | 艾尔文灾星霍格 | Hogger, Doom of Elwynn | 7 | 6/6 | 每当本随从受到伤害，召唤一个2/2并具有嘲讽的豺狼人。 | [OG_318](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_318.png) |
| `maskOfCthun` | 克苏恩面具 | Mask of C'Thun | 7 | 法术 | 造成10点伤害，随机分配到所有敌人身上。 | [DMF_103](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_103.png) |
| `obsidianDestroyer` | 黑曜石毁灭者 | Obsidian Destroyer | 7 | 7/7 | 在你的回合结束时，召唤一只1/1并具有嘲讽的甲虫。 | [LOE_009](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOE_009.png) |
| `overflow` | 溢流 | Overflow | 7 | 法术 | 为所有角色恢复5点生命值。抽五张牌。 | [ULD_273](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_273.png) |
| `ravenholdtAssassin` | 拉文霍德刺客 | Ravenholdt Assassin | 7 | 7/5 | 潜行 | [CS2_161](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_161.png) [VAN_CS2_161](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_161.png) |
| `satedThreshadon` | 臃肿的蛇颈龙 | Sated Threshadon | 7 | 5/8 | 嘲讽。亡语：召唤三个1/1的鱼人。 | [UNG_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_010.png) |
| `siegebreaker` | 攻城恶魔 | Siegebreaker | 7 | 5/8 | 嘲讽 你的其他恶魔拥有+1攻击力。 | [EX1_185](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_185.png) |
| `sprint_vanilla` | 疾跑 | Sprint | 7 | 法术 | 抽四张牌。 | [VAN_CS2_077](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_077.png) |
| `stormwatcher` | 风暴看守 | Stormwatcher | 7 | 4/8 | 风怒 | [UNG_813](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_813.png) [CORE_UNG_813](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_UNG_813.png) |
| `tripleSevens` | 三条七 | Triple Sevens | 7 | 法术 | 对一个随从造成7点伤害。抽7张牌。 | [WW_410](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WW_410.png) |
| `tunnelBlaster` | 坑道爆破师 | Tunnel Blaster | 7 | 3/7 | 嘲讽，亡语：对所有随从造成3点伤害。 | [DAL_775](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_775.png) |
| `warGolem` | 作战傀儡 | War Golem | 7 | 7/7 |  | [CS2_186](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_186.png) [VAN_CS2_186](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_186.png) |
| `wastelandScorpid` | 废土巨蝎 | Wasteland Scorpid | 7 | 3/9 | 剧毒 | [ULD_194](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_194.png) |
| `wingedGuardian` | 飞翼守护者 | Winged Guardian | 7 | 6/8 | 嘲讽。复生。扰魔 | [YOD_003](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/YOD_003.png) |
| `wispsOfTheOldGods` | 上古之神的小精灵 | Wisps of the Old Gods | 7 | 法术 | 抉择：召唤七个1/1的小精灵；或者使你的所有随从获得+2/+2。 | [OG_195](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_195.png) |
| `wrappedGolem` | 被缚的魔像 | Wrapped Golem | 7 | 7/5 | 复生 在你的回合结束时，召唤一只1/1并具有嘲讽的甲虫。 | [ULD_215](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_215.png) |
| `alakirTheWindlord` | 风领主奥拉基尔 | Al'Akir the Windlord | 8 | 3/6 | 冲锋，圣盾，嘲讽，风怒 | [NEW1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_010.png) [CORE_NEW1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_NEW1_010.png) |
| `alakirTheWindlord_vanilla` | 风领主奥拉基尔 | Al'Akir the Windlord | 8 | 3/5 | 冲锋，圣盾，嘲讽，风怒 | [VAN_NEW1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_010.png) |
| `anomalus` | 阿诺玛鲁斯 | Anomalus | 8 | 8/6 | 亡语：对所有随从造成8点伤害。 | [OG_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_120.png) |
| `arcaneDevourer` | 奥术吞噬者 | Arcane Devourer | 8 | 4/8 | 每当你施放一个法术，便获得+2/+2。 | [EX1_187](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_187.png) [CORE_EX1_187](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_187.png) |
| `cauldronElemental` | 坩埚元素 | Cauldron Elemental | 8 | 7/7 | 你的其他元素拥有+2攻击力。 | [GIL_119](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_119.png) |
| `derangedDoctor` | 癫狂的医生 | Deranged Doctor | 8 | 8/8 | 亡语：为你的英雄恢复8点生命值。 | [GIL_118](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_118.png) |
| `eldritchHorror` | 惊骇恐魔 | Eldritch Horror | 8 | 6/10 |  | [OG_142](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_142.png) |
| `forceTankMax` | 强袭坦克 | Force-Tank MAX | 8 | 7/7 | 圣盾 | [GVG_079](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_079.png) |
| `innerDemon` | 心中的恶魔 | Inner Demon | 8 | 法术 | 在本回合中，使你的英雄获得+8攻击力。 | [BT_512](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_512.png) |
| `ironbarkProtector` | 埃隆巴克保护者 | Ironbark Protector | 8 | 8/8 | 嘲讽 | [CS2_232](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_232.png) [VAN_CS2_232](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_232.png) |
| `layOnHands_vanilla` | 圣疗术 | Lay on Hands | 8 | 法术 | 恢复8点生命值，抽三张牌。 | [VAN_EX1_354](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_354.png) |
| `moargForgefiend` | 莫尔葛熔魔 | Mo'arg Forgefiend | 8 | 8/8 | 嘲讽，亡语：获得8点护甲值。 | [CORE_SW_068](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_SW_068.png) [SW_068](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SW_068.png) |
| `moshoggEnforcer` | 莫什奥格执行者 | Mosh'Ogg Enforcer | 8 | 2/14 | 嘲讽 圣盾 | [TRL_513](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_513.png) |
| `octosari` | 八爪巨怪 | Octosari | 8 | 8/8 | 亡语：抽八张牌。 | [ULD_177](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_177.png) [CORE_ULD_177](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ULD_177.png) |
| `pitCrocolisk` | 深坑鳄鱼 | Pit Crocolisk | 8 | 5/6 | 战吼：造成5点伤害。 | [ULD_190](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_190.png) |
| `tidalRevenant` | 潮汐亡魂 | Tidal Revenant | 8 | 5/8 | 战吼：造成5点伤害。获得8点护甲值。 | [TID_716](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TID_716.png) |
| `twistingNether` | 扭曲虚空 | Twisting Nether | 8 | 法术 | 消灭所有随从。 | [VAN_EX1_312](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_312.png) |
| `violetWurm` | 紫色岩虫 | Violet Wurm | 8 | 7/7 | 亡语：召唤七只1/1的肉虫。 | [LOOT_153](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_153.png) |
| `walkingFountain` | 活动喷泉 | Walking Fountain | 8 | 4/8 | 吸血，突袭，风怒 | [DAL_047](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_047.png) |
| `avatarOfDestruction` | 毁灭化身 | Avatar of Destruction | 9 | 9/9 | 嘲讽。亡语：对所有敌方随从造成9点伤害。 | [FIR_778](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FIR_778.png) |
| `bullDozer` | 机械推土牛 | Bull Dozer | 9 | 9/7 | 圣盾 | [BOT_534](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_534.png) |
| `burlyShovelfist` | 推土壮汉 | Burly Shovelfist | 9 | 9/9 | 突袭 | [DAL_760](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_760.png) |
| `fizzyElemental` | 泡沫元素 | Fizzy Elemental | 9 | 10/10 | 突袭 嘲讽 | [DMF_059](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_059.png) |
| `giantMastodon` | 巨型乳齿象 | Giant Mastodon | 9 | 6/12 | 嘲讽 | [UNG_071](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_071.png) |
| `kingKrush` | 暴龙王克鲁什 | King Krush | 9 | 8/8 | 冲锋 | [EX1_543](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_543.png) [VAN_EX1_543](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_543.png) [CORE_EX1_543](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_543.png) |
| `northSeaKraken` | 北海海怪 | North Sea Kraken | 9 | 9/7 | 战吼：造成4点伤害。 | [AT_103](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_103.png) |
| `scorchingObserver` | 纵火眼魔 | Scorching Observer | 9 | 7/9 | 突袭。吸血 | [EDR_486](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EDR_486.png) |
| `sleepyDragon` | 贪睡巨龙 | Sleepy Dragon | 9 | 6/12 | 嘲讽 | [CORE_LOOT_137](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_LOOT_137.png) [LOOT_137](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_137.png) |
| `soggothTheSlitherer` | 深渊滑行者索苟斯 | Soggoth the Slitherer | 9 | 5/9 | 嘲讽。扰魔 | [OG_340](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_340.png) |
| `amplifiedElekk` | 强音雷象 | Amplified Elekk | 10 | 6/12 | 嘲讽。亡语：对所有敌方随从造成3点伤害。 | [ETC_086](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ETC_086.png) |
| `colossusOfTheMoon` | 月亮巨人守护者 | Colossus of the Moon | 10 | 10/10 | 圣盾，复生 | [ULD_721](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_721.png) |
| `facelessBehemoth` | 无面巨兽 | Faceless Behemoth | 10 | 10/10 |  | [OG_141](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_141.png) |
| `livingMonument` | 活化纪念碑 | Living Monument | 10 | 10/10 | 嘲讽 | [ULD_193](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_193.png) |
| `pyroblast` | 炎爆术 | Pyroblast | 10 | 法术 | 造成10点伤害。 | [EX1_279](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_279.png) [VAN_EX1_279](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_279.png) [CORE_EX1_279](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_279.png) |
| `scrapyardColossus` | 废料场巨像 | Scrapyard Colossus | 10 | 7/7 | 嘲讽，亡语：召唤一个7/7并具有嘲讽的邪爆巨像。 | [BT_155](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_155.png) |
| `tyrantus` | 泰拉图斯 | Tyrantus | 10 | 14/14 | 嘲讽。扰魔 | [UNG_852](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_852.png) |
| `ultrasaur` | 摩天龙 | Ultrasaur | 10 | 7/14 |  | [UNG_806](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_806.png) |
| `ultragigasaur` | 超巨摩天龙 | Ultragigasaur | 11 | 14/28 |  | [TLC_248](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TLC_248.png) |
