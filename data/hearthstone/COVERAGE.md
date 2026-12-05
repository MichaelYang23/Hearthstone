# 真实卡牌覆盖率

**由 `scripts/import_cards.py generate` 生成，请不要手动修改。**

数据：HearthstoneJSON，游戏版本 258741，共 8342 张可收藏卡牌。

## 总览

| 类型 | 卡牌数 | 已收录 |
|---|---|---|
| 随从 | 4832 | 194 |
| 法术 | 2349 | 51 |
| 英雄 | 845 | 0 |
| 武器 | 251 | 0 |
| 地标 | 65 | 0 |

已收录 245 张（153 个定义；同一张卡的不同版本合并成一个定义）：随从 194 张，法术 45 张，随机法术 6 张。

## 下一步加什么机制

### 只差一个关键词的随从

这些随从的描述只有关键词（可能再加一个已支持的战吼或亡语），而且恰好有一个关键词引擎还不支持。
实现这个关键词，就能多收录这么多张：

| 关键词 | 卡牌数 |
|---|---|
| Spell Damage | 32 |
| Lifesteal | 24 |
| Stealth | 21 |
| Windfury | 16 |
| Elusive | 15 |
| Poisonous | 12 |
| Rush | 12 |
| Reborn | 7 |

### 未收录的随从和法术带有的机制

未收录的随从和法术共 6936 张。下表按卡牌数排序（一张卡可以带多个机制）。另有 4170 张不带未支持的机制标签，只是描述没有匹配到模板。

| 机制 | 卡牌数 |
|---|---|
| `TRIGGER_VISUAL` | 863 |
| `DISCOVER` | 375 |
| `RUSH` | 249 |
| `AURA` | 176 |
| `LIFESTEAL` | 135 |
| `SECRET` | 118 |
| `CHOOSE_ONE` | 99 |
| `STEALTH` | 87 |
| `COMBO` | 84 |
| `OVERLOAD` | 76 |
| `SPELLPOWER` | 59 |
| `TRADEABLE` | 53 |
| `INFUSE` | 50 |
| `ELUSIVE` | 46 |
| `SPELLBURST` | 40 |
| `REBORN` | 35 |
| `OUTCAST` | 35 |
| `WINDFURY` | 32 |
| `QUEST` | 30 |
| `CORRUPT` | 30 |
| `FREEZE` | 29 |
| `POISONOUS` | 29 |
| `INSPIRE` | 27 |
| `MAGNETIC` | 26 |
| `COLOSSAL` | 24 |
| `START_OF_GAME_KEYWORD` | 20 |
| `FORGE` | 20 |
| `FRENZY` | 19 |
| `HONORABLE_KILL` | 19 |
| `ENRAGED` | 18 |

### 最常见的描述模板（数字记作 N）

| 描述 | 卡牌数 |
|---|---|
| Spell Damage +N | 23 |
| Stealth | 18 |
| Windfury | 13 |
| Battlecry: Restore N Health. | 12 |
| Lifesteal | 12 |
| Elusive | 11 |
| Deal N damage. Draw a card. | 8 |
| Poisonous | 8 |
| Battlecry: Give a friendly minion +N Health. | 8 |
| Rush | 8 |
| Deal N damage to a minion. | 7 |
| Battlecry: Silence a minion. | 7 |
| Battlecry: Give a minion +N Attack this turn. | 6 |
| Give your hero +N Attack this turn. Gain N Armor. | 6 |
| Restore N Health. | 6 |
| Adjacent minions have +N Attack. | 6 |
| Deathrattle: Summon a random N-Cost minion. | 6 |
| Lifesteal Deal N damage to a minion. | 6 |
| Battlecry: Return a friendly minion from the battlefield to your hand. | 5 |
| Deal N damage. Overload: (N) | 5 |
| Can't attack. | 5 |
| Whenever this minion takes damage, gain +N Attack. | 5 |
| Battlecry: Deal N damage to your hero. | 5 |
| Has +N Attack while damaged. | 5 |
| Give your hero +N Attack this turn. | 5 |
| Battlecry: Give your weapon +N Attack. | 5 |
| Deathrattle: Deal N damage to a random enemy. | 5 |
| Battlecry: Give a random minion in your hand +N/+N. | 5 |
| Battlecry: Freeze an enemy. | 5 |
| Taunt Has +N Attack during your opponent's turn. | 5 |

## 已收录的卡牌

图片链接指向 HearthstoneJSON 的卡图（仓库里不保存图片）。

| Lean 定义 | 中文名 | 英文名 | 费用 | 身材 | 描述 | 卡牌 id |
|---|---|---|---|---|---|---|
| `ancientTotem` | 远古图腾 | Ancient Totem | 0 | 0/3 |  | [TTN_710](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TTN_710.png) |
| `deskImp` | 课桌小鬼 | Desk Imp | 0 | 1/1 |  | [SCH_145](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_145.png) |
| `moonfire` | 月火术 | Moonfire | 0 | 法术 | 造成1点伤害。 | [CS2_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_008.png) [VAN_CS2_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_008.png) [Core_CS2_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/Core_CS2_008.png) |
| `murlocTinyfin` | 鱼人宝宝 | Murloc Tinyfin | 0 | 1/1 |  | [LOEA10_3](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOEA10_3.png) [CORE_LOEA10_3](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_LOEA10_3.png) |
| `snowflipperPenguin` | 雪鳍企鹅 | Snowflipper Penguin | 0 | 1/1 |  | [ICC_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_023.png) [CORE_ICC_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_023.png) |
| `targetDummy` | 活动假人 | Target Dummy | 0 | 0/2 | 嘲讽 | [GVG_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_093.png) |
| `wisp` | 小精灵 | Wisp | 0 | 1/1 |  | [CS2_231](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_231.png) [VAN_CS2_231](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_231.png) [CORE_CS2_231](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_231.png) |
| `arcaneMissiles` | 奥术飞弹 | Arcane Missiles | 1 | 法术 | 造成3点伤害，随机分配到所有敌人身上。 | [EX1_277](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_277.png) [VAN_EX1_277](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_277.png) |
| `arcaneShot` | 奥术射击 | Arcane Shot | 1 | 法术 | 造成2点伤害。 | [CORE_DS1_185](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_DS1_185.png) [DS1_185](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DS1_185.png) [VAN_DS1_185](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_DS1_185.png) |
| `argentSquire` | 银色侍从 | Argent Squire | 1 | 1/1 | 圣盾 | [EX1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_008.png) [VAN_EX1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_008.png) [CORE_EX1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_008.png) |
| `blazingBattlemage` | 灼光战斗法师 | Blazing Battlemage | 1 | 2/2 |  | [DRG_239](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_239.png) |
| `direMole` | 厄运鼹鼠 | Dire Mole | 1 | 1/3 |  | [LOOT_258](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_258.png) |
| `divineStrength` | 神圣之力 | Divine Strength | 1 | 法术 | 使一个随从获得+1/+2。 | [OG_223](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_223.png) |
| `elvenArcher` | 精灵弓箭手 | Elven Archer | 1 | 1/1 | 战吼：造成1点伤害。 | [CORE_CS2_189](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_189.png) [CS2_189](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_189.png) [VAN_CS2_189](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_189.png) |
| `enchantedRaven` | 魔法乌鸦 | Enchanted Raven | 1 | 2/2 |  | [KAR_300](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_300.png) [CORE_KAR_300](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_KAR_300.png) |
| `filletfighter` | 鱼排斗士 | Filletfighter | 1 | 3/1 | 战吼：造成1点伤害。 | [TSC_963](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TSC_963.png) |
| `frazzledFreshman` | 疲倦的大一新生 | Frazzled Freshman | 1 | 1/4 |  | [SCH_137](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_137.png) |
| `goblinBomb` | 地精炸弹 | Goblin Bomb | 1 | 0/2 | 亡语：对敌方英雄造成2点伤害。 | [BOT_031](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_031.png) |
| `goldshireFootman` | 闪金镇步兵 | Goldshire Footman | 1 | 1/2 | 嘲讽 | [CS1_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS1_042.png) [VAN_CS1_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS1_042.png) |
| `holySmite` | 神圣惩击 | Holy Smite | 1 | 法术 | 造成2点伤害。 | [VAN_CS1_130](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS1_130.png) |
| `leperGnome` | 麻风侏儒 | Leper Gnome | 1 | 2/1 | 亡语：对敌方英雄造成2点伤害。 | [EX1_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_029.png) [VAN_EX1_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_029.png) |
| `murlocRaider` | 鱼人袭击者 | Murloc Raider | 1 | 2/1 |  | [CS2_168](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_168.png) [VAN_CS2_168](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_168.png) |
| `righteousProtector` | 正义保护者 | Righteous Protector | 1 | 1/1 | 嘲讽 圣盾 | [CORE_ICC_038](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_038.png) [ICC_038](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_038.png) |
| `runicEgg` | 符文蛋 | Runic Egg | 1 | 0/2 | 亡语：抽一张牌。 | [KAR_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_029.png) |
| `shieldbearer` | 持盾卫士 | Shieldbearer | 1 | 0/4 | 嘲讽 | [EX1_405](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_405.png) [VAN_EX1_405](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_405.png) |
| `sinisterStrike` | 影袭 | Sinister Strike | 1 | 法术 | 对敌方英雄造成3点伤害。 | [CS2_075](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_075.png) [VAN_CS2_075](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_075.png) [CORE_CS2_075](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_075.png) |
| `stonetuskBoar` | 石牙野猪 | Stonetusk Boar | 1 | 1/1 | 冲锋 | [CS2_171](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_171.png) [VAN_CS2_171](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_171.png) |
| `tentacleOfNzoth` | 恩佐斯的触须 | Tentacle of N'Zoth | 1 | 1/1 | 亡语：对所有随从造成1点伤害。 | [OG_151](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_151.png) |
| `tournamentAttendee` | 赛场观众 | Tournament Attendee | 1 | 2/1 | 嘲讽 | [AT_097](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_097.png) |
| `voidwalker` | 虚空行者 | Voidwalker | 1 | 1/3 | 嘲讽 | [CS2_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_065.png) [VAN_CS2_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_065.png) [CORE_CS2_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_065.png) |
| `waxElemental` | 蜡油元素 | Wax Elemental | 1 | 0/2 | 嘲讽 圣盾 | [LOOT_117](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_117.png) |
| `whirlwind` | 旋风斩 | Whirlwind | 1 | 法术 | 对所有随从造成1点伤害。 | [EX1_400](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_400.png) [VAN_EX1_400](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_400.png) [CORE_EX1_400](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_400.png) |
| `annoyOTron` | 吵吵机器人 | Annoy-o-Tron | 2 | 1/2 | 嘲讽 圣盾 | [CORE_GVG_085](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_085.png) [GVG_085](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_085.png) |
| `arcaneExplosion` | 魔爆术 | Arcane Explosion | 2 | 法术 | 对所有敌方随从造成1点伤害。 | [CS2_025](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_025.png) [VAN_CS2_025](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_025.png) |
| `arcaneServant` | 奥术仆从 | Arcane Servant | 2 | 2/3 |  | [DAL_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_092.png) |
| `bloodfenRaptor` | 血沼迅猛龙 | Bloodfen Raptor | 2 | 3/2 |  | [CS2_172](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_172.png) [VAN_CS2_172](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_172.png) |
| `blowgillSniper` | 吹箭鱼人 | Blowgill Sniper | 2 | 2/1 | 战吼：造成1点伤害。 | [CFM_647](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_647.png) |
| `bluegillWarrior` | 蓝鳃战士 | Bluegill Warrior | 2 | 2/1 | 冲锋 | [CS2_173](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_173.png) [VAN_CS2_173](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_173.png) |
| `duskboar` | 暮色野猪 | Duskboar | 2 | 4/1 |  | [OG_326](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_326.png) |
| `explosiveSheep` | 自爆绵羊 | Explosive Sheep | 2 | 1/1 | 亡语：对所有随从造成2点伤害。 | [GVG_076](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_076.png) [CORE_GVG_076](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_076.png) |
| `frostwolfGrunt` | 霜狼步兵 | Frostwolf Grunt | 2 | 2/2 | 嘲讽 | [CS2_121](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_121.png) [VAN_CS2_121](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_121.png) |
| `koboldSandtrooper` | 狗头人沙漠步兵 | Kobold Sandtrooper | 2 | 2/1 | 亡语：对敌方英雄造成3点伤害。 | [ULD_184](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_184.png) |
| `lootHoarder` | 战利品贮藏者 | Loot Hoarder | 2 | 2/1 | 亡语：抽一张牌。 | [CORE_EX1_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_096.png) [EX1_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_096.png) [VAN_EX1_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_096.png) |
| `midwayManiac` | 癫狂的游客 | Midway Maniac | 2 | 1/5 | 嘲讽 | [DMF_114](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_114.png) |
| `mindBlast` | 心灵震爆 | Mind Blast | 2 | 法术 | 对敌方英雄造成5点伤害。 | [DS1_233](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DS1_233.png) [VAN_DS1_233](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_DS1_233.png) |
| `navalMine` | 海军水雷 | Naval Mine | 2 | 0/2 | 亡语：对敌方英雄造成4点伤害。 | [TSC_001](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TSC_001.png) |
| `noviceEngineer` | 工程师学徒 | Novice Engineer | 2 | 1/1 | 战吼：抽一张牌。 | [EX1_015](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_015.png) [VAN_EX1_015](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_015.png) |
| `pompousThespian` | 自负的演员 | Pompous Thespian | 2 | 3/2 | 嘲讽 | [KAR_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_011.png) |
| `publicDefender` | 公辩律师 | Public Defender | 2 | 0/7 | 嘲讽 | [CFM_300](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_300.png) |
| `puddlestomper` | 淤泥践踏者 | Puddlestomper | 2 | 3/2 |  | [GVG_064](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_064.png) |
| `riverCrocolisk` | 淡水鳄 | River Crocolisk | 2 | 2/3 |  | [CS2_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_120.png) [VAN_CS2_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_120.png) [CORE_CS2_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_120.png) |
| `rockRager` | 岩石暴怒者 | Rock Rager | 2 | 5/1 | 嘲讽 | [DMF_044](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_044.png) |
| `shieldedMinibot` | 护盾机器人 | Shielded Minibot | 2 | 2/2 | 圣盾 | [GVG_058](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_058.png) |
| `unstableGhoul` | 蹒跚的食尸鬼 | Unstable Ghoul | 2 | 1/3 | 嘲讽，亡语：对所有随从造成1点伤害。 | [FP1_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FP1_024.png) |
| `upgradeableFramebot` | 可升级机器人 | Upgradeable Framebot | 2 | 1/5 |  | [BOT_309](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_309.png) |
| `amgamRager` | 浆岩暴怒者 | Am'gam Rager | 3 | 1/5 |  | [OG_248](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_248.png) |
| `arcaneIntellect` | 奥术智慧 | Arcane Intellect | 3 | 法术 | 抽两张牌。 | [CORE_CS2_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_023.png) [CS2_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_023.png) [VAN_CS2_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_023.png) |
| `argentHorserider` | 银色骑手 | Argent Horserider | 3 | 2/1 | 冲锋 圣盾 | [AT_087](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_087.png) |
| `backstreetLeper` | 后街男巫 | Backstreet Leper | 3 | 3/1 | 亡语：对敌方英雄造成2点伤害。 | [CFM_646](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_646.png) |
| `carrionGrub` | 腐肉虫 | Carrion Grub | 3 | 2/5 |  | [OG_325](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_325.png) |
| `cinderstorm` | 燃烬风暴 | Cinderstorm | 3 | 法术 | 造成5点伤害，随机分配到所有敌人身上。 | [GIL_147](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_147.png) |
| `consecration` | 奉献 | Consecration | 3 | 法术 | 对所有敌人造成2点伤害。 | [CORE_CS2_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_093.png) [CS2_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_093.png) |
| `fierceMonkey` | 凶暴猿猴 | Fierce Monkey | 3 | 3/4 | 嘲讽 | [LOE_022](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOE_022.png) |
| `gnomereganInfantry` | 诺莫瑞根步兵 | Gnomeregan Infantry | 3 | 1/4 | 冲锋，嘲讽 | [GVG_098](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_098.png) |
| `hiredGun` | 重装佣兵 | Hired Gun | 3 | 4/3 | 嘲讽 | [CFM_653](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_653.png) |
| `iceRager` | 冰霜暴怒者 | Ice Rager | 3 | 5/2 |  | [AT_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_092.png) [CORE_AT_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_AT_092.png) |
| `ironforgeRifleman` | 铁炉堡火枪手 | Ironforge Rifleman | 3 | 2/2 | 战吼：造成1点伤害。 | [CS2_141](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_141.png) [VAN_CS2_141](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_141.png) |
| `ironfurGrizzly` | 铁鬃灰熊 | Ironfur Grizzly | 3 | 3/3 | 嘲讽 | [CS2_125](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_125.png) [VAN_CS2_125](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_125.png) |
| `magmaRager` | 岩浆暴怒者 | Magma Rager | 3 | 5/1 |  | [CS2_118](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_118.png) [VAN_CS2_118](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_118.png) |
| `sandmaw` | 流沙巨口 | Sandmaw | 3 | 7/2 |  | [TIME_053](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TIME_053.png) |
| `scarletCrusader` | 血色十字军战士 | Scarlet Crusader | 3 | 3/1 | 圣盾 | [EX1_020](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_020.png) [VAN_EX1_020](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_020.png) |
| `shadowedSpirit` | 暗影之灵 | Shadowed Spirit | 3 | 4/3 | 亡语：对敌方英雄造成3点伤害。 | [LEG_CS3_013](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LEG_CS3_013.png) [CS3_013](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS3_013.png) |
| `silverbackPatriarch` | 银背族长 | Silverback Patriarch | 3 | 1/4 | 嘲讽 | [CS2_127](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_127.png) [VAN_CS2_127](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_127.png) |
| `spiderTank` | 蜘蛛坦克 | Spider Tank | 3 | 3/4 |  | [GVG_044](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_044.png) [CORE_GVG_044](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_044.png) |
| `springRocket` | 弹簧火箭犬 | Spring Rocket | 3 | 2/1 | 战吼：造成2点伤害。 | [BOT_308](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_308.png) |
| `squirmingTentacle` | 裂地触须 | Squirming Tentacle | 3 | 2/4 | 嘲讽 | [OG_327](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_327.png) |
| `treasureGuard` | 宝藏守卫 | Treasure Guard | 3 | 1/5 | 嘲讽，亡语：抽一张牌。 | [TSC_938](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TSC_938.png) |
| `twilightFlamecaller` | 暮光烈焰召唤者 | Twilight Flamecaller | 3 | 2/2 | 战吼：对所有敌方随从造成1点伤害。 | [OG_083](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_083.png) |
| `volcanicPotion` | 火山药水 | Volcanic Potion | 3 | 法术 | 对所有随从造成2点伤害。 | [CFM_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_065.png) |
| `wolfrider` | 狼骑兵 | Wolfrider | 3 | 3/1 | 冲锋 | [CS2_124](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_124.png) [VAN_CS2_124](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_124.png) |
| `arenaTreasureChest` | 竞技场财宝箱 | Arena Treasure Chest | 4 | 0/4 | 亡语：抽两张牌。 | [TRL_525](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_525.png) |
| `blessingOfKings` | 王者祝福 | Blessing of Kings | 4 | 法术 | 使一个随从获得+4/+4。（+4攻击力/+4生命值） | [CS2_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_092.png) [VAN_CS2_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_092.png) [CORE_CS2_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_092.png) |
| `chillwindYeti` | 冰风雪人 | Chillwind Yeti | 4 | 4/5 |  | [CS2_182](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_182.png) [VAN_CS2_182](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_182.png) [CORE_CS2_182](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_182.png) |
| `consecration_vanilla` | 奉献 | Consecration | 4 | 法术 | 对所有敌人造成2点伤害。 | [VAN_CS2_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_093.png) |
| `divineRager` | 神圣暴怒者 | Divine Rager | 4 | 5/1 | 圣盾 | [SCH_143](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_143.png) |
| `earthRevenant` | 大地亡魂 | Earth Revenant | 4 | 2/6 | 嘲讽，战吼：对所有敌方随从造成1点伤害。 | [BAR_750](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_750.png) |
| `evilHeckler` | 邪灵拷问者 | Evil Heckler | 4 | 5/4 | 嘲讽 | [AT_114](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_114.png) |
| `explodingBloatbat` | 自爆肿胀蝠 | Exploding Bloatbat | 4 | 2/1 | 亡语：对所有敌方随从造成2点伤害。 | [ICC_021](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_021.png) [CORE_ICC_021](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_021.png) |
| `firePlumePhoenix` | 火羽凤凰 | Fire Plume Phoenix | 4 | 3/4 | 战吼：造成3点伤害。 | [CORE_UNG_084](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_UNG_084.png) [UNG_084](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_084.png) |
| `fireball` | 火球术 | Fireball | 4 | 法术 | 造成6点伤害。 | [CORE_CS2_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_029.png) [CS2_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_029.png) [VAN_CS2_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_029.png) |
| `gnomishInventor` | 侏儒发明家 | Gnomish Inventor | 4 | 2/4 | 战吼：抽一张牌。 | [CS2_147](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_147.png) [VAN_CS2_147](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_147.png) |
| `korkronElite` | 库卡隆精英卫士 | Kor'kron Elite | 4 | 4/3 | 冲锋 | [NEW1_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_011.png) [VAN_NEW1_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_011.png) |
| `lostTallstrider` | 迷失的陆行鸟 | Lost Tallstrider | 4 | 5/4 |  | [GVG_071](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_071.png) |
| `mogushanWarden` | 魔古山守望者 | Mogu'shan Warden | 4 | 1/7 | 嘲讽 | [EX1_396](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_396.png) [VAN_EX1_396](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_396.png) |
| `oasisSnapjaw` | 绿洲钳嘴龟 | Oasis Snapjaw | 4 | 2/7 |  | [CS2_119](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_119.png) [VAN_CS2_119](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_119.png) |
| `pollutedHoarder` | 被感染的贮藏者 | Polluted Hoarder | 4 | 4/2 | 亡语：抽一张牌。 | [OG_323](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_323.png) |
| `powerInfusion` | 能量灌注 | Power Infusion | 4 | 法术 | 使一个随从获得+2/+6。 | [EX1_194](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_194.png) [CORE_EX1_194](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_194.png) |
| `senjinShieldmasta` | 森金持盾卫士 | Sen'jin Shieldmasta | 4 | 3/5 | 嘲讽 | [CORE_CS2_179](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_179.png) [CS2_179](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_179.png) [VAN_CS2_179](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_179.png) |
| `silvermoonGuardian` | 银月城卫兵 | Silvermoon Guardian | 4 | 3/3 | 圣盾 | [EX1_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_023.png) [VAN_EX1_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_023.png) |
| `stegodon` | 剑龙 | Stegodon | 4 | 2/6 | 嘲讽 | [UNG_810](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_810.png) |
| `stormwindKnight` | 暴风城骑士 | Stormwind Knight | 4 | 2/5 | 冲锋 | [CS2_131](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_131.png) [VAN_CS2_131](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_131.png) |
| `unpoweredSteambot` | 破铜烂铁机器人 | Unpowered Steambot | 4 | 0/9 | 嘲讽 | [GIL_809](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_809.png) |
| `worgenGreaser` | 狼人欺诈者 | Worgen Greaser | 4 | 6/5 |  | [CFM_665](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_665.png) [WON_366](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_366.png) |
| `bigOlWhelp` | 雏龙巨婴 | Big Ol' Whelp | 5 | 5/5 | 战吼：抽一张牌。 | [DRG_054](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_054.png) |
| `bootyBayBodyguard` | 藏宝海湾保镖 | Booty Bay Bodyguard | 5 | 5/4 | 嘲讽 | [CS2_187](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_187.png) [VAN_CS2_187](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_187.png) |
| `chaosNova` | 混乱新星 | Chaos Nova | 5 | 法术 | 对所有随从造成4点伤害。 | [BT_235](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_235.png) [CORE_BT_235](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_235.png) |
| `dalaranCrusader` | 达拉然圣剑士 | Dalaran Crusader | 5 | 5/4 | 圣盾 | [DAL_085](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_085.png) |
| `fenCreeper` | 沼泽爬行者 | Fen Creeper | 5 | 3/6 | 嘲讽 | [CS1_069](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS1_069.png) [VAN_CS1_069](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS1_069.png) |
| `nightblade` | 夜刃刺客 | Nightblade | 5 | 4/4 | 战吼：对敌方英雄造成3点伤害。 | [EX1_593](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_593.png) [VAN_EX1_593](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_593.png) |
| `pitFighter` | 格斗士 | Pit Fighter | 5 | 5/6 |  | [AT_101](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_101.png) |
| `powerWordTentacles` | 真言术：触 | Power Word: Tentacles | 5 | 法术 | 使一个随从获得+2/+6。 | [OG_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_094.png) |
| `psychOTron` | 闹闹机器人 | Psych-o-Tron | 5 | 3/4 | 嘲讽 圣盾 | [OG_145](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_145.png) |
| `saltyDog` | 熟练的水手 | Salty Dog | 5 | 7/4 |  | [GVG_070](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_070.png) |
| `sprint` | 疾跑 | Sprint | 5 | 法术 | 抽四张牌。 | [CS2_077](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_077.png) [CORE_CS2_077](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_077.png) |
| `stormpikeCommando` | 雷矛特种兵 | Stormpike Commando | 5 | 4/2 | 战吼：造成2点伤害。 | [CS2_150](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_150.png) [VAN_CS2_150](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_150.png) |
| `ancientOfBlossoms` | 远古之树 | Ancient of Blossoms | 6 | 3/8 | 嘲讽 | [CFM_854](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_854.png) |
| `argentCommander` | 银色指挥官 | Argent Commander | 6 | 4/2 | 冲锋 圣盾 | [EX1_067](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_067.png) [VAN_EX1_067](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_067.png) |
| `avengingWrath` | 复仇之怒 | Avenging Wrath | 6 | 法术 | 造成8点伤害，随机分配到所有敌人身上。 | [EX1_384](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_384.png) [VAN_EX1_384](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_384.png) |
| `boulderfistOgre` | 石拳食人魔 | Boulderfist Ogre | 6 | 6/7 |  | [Core_CS2_200](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/Core_CS2_200.png) [CS2_200](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_200.png) [VAN_CS2_200](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_200.png) |
| `fireElemental` | 火元素 | Fire Elemental | 6 | 6/5 | 战吼：造成4点伤害。 | [CORE_CS2_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_042.png) [CS2_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_042.png) |
| `fireElemental_vanilla` | 火元素 | Fire Elemental | 6 | 6/5 | 战吼：造成3点伤害。 | [VAN_CS2_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_042.png) |
| `lordOfTheArena` | 竞技场主宰 | Lord of the Arena | 6 | 6/5 | 嘲讽 | [CS2_162](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_162.png) [VAN_CS2_162](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_162.png) |
| `recklessRocketeer` | 鲁莽火箭兵 | Reckless Rocketeer | 6 | 5/2 | 冲锋 | [CS2_213](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_213.png) [VAN_CS2_213](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_213.png) |
| `sunwalker` | 烈日行者 | Sunwalker | 6 | 4/5 | 嘲讽 圣盾 | [EX1_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_032.png) [VAN_EX1_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_032.png) |
| `bogCreeper` | 毒沼爬行者 | Bog Creeper | 7 | 6/8 | 嘲讽 | [OG_153](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_153.png) |
| `capturedJormungar` | 俘获的冰虫 | Captured Jormungar | 7 | 5/9 |  | [AT_102](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_102.png) |
| `coreHound` | 熔火恶犬 | Core Hound | 7 | 9/5 |  | [CS2_201](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_201.png) [VAN_CS2_201](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_201.png) |
| `fearsomeDoomguard` | 恐怖末日守卫 | Fearsome Doomguard | 7 | 6/8 |  | [AT_020](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_020.png) |
| `flamestrike` | 烈焰风暴 | Flamestrike | 7 | 法术 | 对所有敌方随从造成5点伤害。 | [CORE_CS2_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_032.png) [CS2_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_032.png) |
| `flamestrike_vanilla` | 烈焰风暴 | Flamestrike | 7 | 法术 | 对所有敌方随从造成4点伤害。 | [VAN_CS2_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_032.png) |
| `furiousEttin` | 暴怒的双头巨人 | Furious Ettin | 7 | 5/9 | 嘲讽 | [GIL_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_120.png) |
| `maskOfCthun` | 克苏恩面具 | Mask of C'Thun | 7 | 法术 | 造成10点伤害，随机分配到所有敌人身上。 | [DMF_103](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_103.png) |
| `sprint_vanilla` | 疾跑 | Sprint | 7 | 法术 | 抽四张牌。 | [VAN_CS2_077](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_077.png) |
| `tunnelBlaster` | 坑道爆破师 | Tunnel Blaster | 7 | 3/7 | 嘲讽，亡语：对所有随从造成3点伤害。 | [DAL_775](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_775.png) |
| `warGolem` | 作战傀儡 | War Golem | 7 | 7/7 |  | [CS2_186](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_186.png) [VAN_CS2_186](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_186.png) |
| `anomalus` | 阿诺玛鲁斯 | Anomalus | 8 | 8/6 | 亡语：对所有随从造成8点伤害。 | [OG_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_120.png) |
| `eldritchHorror` | 惊骇恐魔 | Eldritch Horror | 8 | 6/10 |  | [OG_142](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_142.png) |
| `forceTankMax` | 强袭坦克 | Force-Tank MAX | 8 | 7/7 | 圣盾 | [GVG_079](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_079.png) |
| `ironbarkProtector` | 埃隆巴克保护者 | Ironbark Protector | 8 | 8/8 | 嘲讽 | [CS2_232](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_232.png) [VAN_CS2_232](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_232.png) |
| `moshoggEnforcer` | 莫什奥格执行者 | Mosh'Ogg Enforcer | 8 | 2/14 | 嘲讽 圣盾 | [TRL_513](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_513.png) |
| `octosari` | 八爪巨怪 | Octosari | 8 | 8/8 | 亡语：抽八张牌。 | [ULD_177](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_177.png) [CORE_ULD_177](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ULD_177.png) |
| `pitCrocolisk` | 深坑鳄鱼 | Pit Crocolisk | 8 | 5/6 | 战吼：造成5点伤害。 | [ULD_190](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_190.png) |
| `bullDozer` | 机械推土牛 | Bull Dozer | 9 | 9/7 | 圣盾 | [BOT_534](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_534.png) |
| `giantMastodon` | 巨型乳齿象 | Giant Mastodon | 9 | 6/12 | 嘲讽 | [UNG_071](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_071.png) |
| `kingKrush` | 暴龙王克鲁什 | King Krush | 9 | 8/8 | 冲锋 | [EX1_543](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_543.png) [VAN_EX1_543](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_543.png) [CORE_EX1_543](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_543.png) |
| `northSeaKraken` | 北海海怪 | North Sea Kraken | 9 | 9/7 | 战吼：造成4点伤害。 | [AT_103](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_103.png) |
| `sleepyDragon` | 贪睡巨龙 | Sleepy Dragon | 9 | 6/12 | 嘲讽 | [CORE_LOOT_137](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_LOOT_137.png) [LOOT_137](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_137.png) |
| `amplifiedElekk` | 强音雷象 | Amplified Elekk | 10 | 6/12 | 嘲讽。亡语：对所有敌方随从造成3点伤害。 | [ETC_086](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ETC_086.png) |
| `facelessBehemoth` | 无面巨兽 | Faceless Behemoth | 10 | 10/10 |  | [OG_141](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_141.png) |
| `livingMonument` | 活化纪念碑 | Living Monument | 10 | 10/10 | 嘲讽 | [ULD_193](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_193.png) |
| `pyroblast` | 炎爆术 | Pyroblast | 10 | 法术 | 造成10点伤害。 | [EX1_279](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_279.png) [VAN_EX1_279](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_279.png) [CORE_EX1_279](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_279.png) |
| `ultrasaur` | 摩天龙 | Ultrasaur | 10 | 7/14 |  | [UNG_806](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_806.png) |
| `ultragigasaur` | 超巨摩天龙 | Ultragigasaur | 11 | 14/28 |  | [TLC_248](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TLC_248.png) |
