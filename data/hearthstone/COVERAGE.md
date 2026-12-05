# 真实卡牌覆盖率

**由 `scripts/import_cards.py generate` 生成，请不要手动修改。**

数据：HearthstoneJSON，游戏版本 258741，共 8342 张可收藏卡牌。

## 总览

| 类型 | 卡牌数 | 已收录 |
|---|---|---|
| 随从 | 4832 | 398 |
| 法术 | 2349 | 125 |
| 英雄 | 845 | 0 |
| 武器 | 251 | 0 |
| 地标 | 65 | 0 |

已收录 523 张（343 个定义；同一张卡的不同版本合并成一个定义）：随从 398 张，法术 119 张，随机法术 6 张。

## 下一步加什么机制

### 只差一个关键词的随从

这些随从的描述只有关键词（可能再加一个已支持的战吼或亡语），而且恰好有一个关键词引擎还不支持。
实现这个关键词，最多能多收录这么多张（卡牌还要通过其余检查，比如机制标签与描述一致）：

| 关键词 | 卡牌数 |
|---|---|
| Reborn | 13 |
| Magnetic | 10 |
| Echo | 5 |
| Starship Piece | 3 |
| Tradeable | 2 |
| Nature Spell Damage +3 | 1 |
| Colossal +1 | 1 |
| Miniaturize | 1 |
| Gigantify | 1 |
| Colossal +4 | 1 |
| Prepare | 1 |

### 未收录的随从和法术带有的机制

未收录的随从和法术共 6658 张。下表按卡牌数排序（一张卡可以带多个机制）。另有 4285 张不带未支持的机制标签，只是描述没有匹配到模板。

| 机制 | 卡牌数 |
|---|---|
| `TRIGGER_VISUAL` | 863 |
| `DISCOVER` | 375 |
| `AURA` | 176 |
| `SECRET` | 118 |
| `CHOOSE_ONE` | 99 |
| `COMBO` | 84 |
| `OVERLOAD` | 76 |
| `TRADEABLE` | 53 |
| `INFUSE` | 50 |
| `SPELLBURST` | 40 |
| `REBORN` | 35 |
| `OUTCAST` | 35 |
| `AFFECTED_BY_SPELL_POWER` | 34 |
| `QUEST` | 30 |
| `CORRUPT` | 30 |
| `INSPIRE` | 27 |
| `MAGNETIC` | 26 |
| `COLOSSAL` | 24 |
| `START_OF_GAME_KEYWORD` | 20 |
| `FORGE` | 20 |
| `FRENZY` | 19 |
| `HONORABLE_KILL` | 19 |
| `ENRAGED` | 18 |
| `DREDGE` | 18 |
| `MANATHIRST` | 18 |
| `MINIATURIZE` | 18 |
| `CANT_ATTACK` | 16 |
| `QUICKDRAW` | 16 |
| `EXCAVATE` | 16 |
| `STARSHIP_PIECE` | 16 |

### 最常见的描述模板（数字记作 N）

| 描述 | 卡牌数 |
|---|---|
| Spell Damage +N | 10 |
| Battlecry: Give a friendly minion +N Health. | 8 |
| Battlecry: Silence a minion. | 7 |
| Battlecry: Give a minion +N Attack this turn. | 6 |
| Give your hero +N Attack this turn. Gain N Armor. | 6 |
| Adjacent minions have +N Attack. | 6 |
| Deathrattle: Summon a random N-Cost minion. | 6 |
| Lifesteal Deal N damage to a minion. | 6 |
| Battlecry: Return a friendly minion from the battlefield to your hand. | 5 |
| Deal N damage. Overload: (N) | 5 |
| Can't attack. | 5 |
| Whenever this minion takes damage, gain +N Attack. | 5 |
| Has +N Attack while damaged. | 5 |
| Give your hero +N Attack this turn. | 5 |
| Battlecry: Give your weapon +N Attack. | 5 |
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
| Whenever you cast a spell, gain +N Attack. | 4 |
| At the end of your turn, draw a card. | 4 |
| ALL minions cost (N) more. | 4 |
| Battlecry: Deal N damage randomly split between all other characters. | 4 |

## 已收录的卡牌

图片链接指向 HearthstoneJSON 的卡图（仓库里不保存图片）。

| Lean 定义 | 中文名 | 英文名 | 费用 | 身材 | 描述 | 卡牌 id |
|---|---|---|---|---|---|---|
| `ancientTotem` | 远古图腾 | Ancient Totem | 0 | 0/3 |  | [TTN_710](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TTN_710.png) |
| `circleOfHealing` | 治疗之环 | Circle of Healing | 0 | 法术 | 为所有随从恢复4点生命值。 | [EX1_621](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_621.png) [VAN_EX1_621](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_621.png) |
| `deskImp` | 课桌小鬼 | Desk Imp | 0 | 1/1 |  | [SCH_145](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_145.png) |
| `desperatePrayer` | 绝望祷言 | Desperate Prayer | 0 | 法术 | 为双方英雄恢复5点生命值。 | [BAR_309](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_309.png) |
| `moonfire` | 月火术 | Moonfire | 0 | 法术 | 造成1点伤害。 | [CS2_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_008.png) [VAN_CS2_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_008.png) [Core_CS2_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/Core_CS2_008.png) |
| `murlocTinyfin` | 鱼人宝宝 | Murloc Tinyfin | 0 | 1/1 |  | [LOEA10_3](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOEA10_3.png) [CORE_LOEA10_3](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_LOEA10_3.png) |
| `regenerate` | 再生 | Regenerate | 0 | 法术 | 恢复3点生命值。 | [TRL_128](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_128.png) |
| `snowflipperPenguin` | 雪鳍企鹅 | Snowflipper Penguin | 0 | 1/1 |  | [ICC_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_023.png) [CORE_ICC_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_023.png) |
| `targetDummy` | 活动假人 | Target Dummy | 0 | 0/2 | 嘲讽 | [GVG_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_093.png) |
| `wisp` | 小精灵 | Wisp | 0 | 1/1 |  | [CS2_231](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_231.png) [VAN_CS2_231](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_231.png) [CORE_CS2_231](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_231.png) |
| `acupuncture` | 针灸 | Acupuncture | 1 | 法术 | 对双方英雄造成4点伤害。 | [VAC_419](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAC_419.png) |
| `airElemental` | 空气元素 | Air Elemental | 1 | 3/1 | 扰魔 | [UNG_019](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_019.png) [Core_UNG_019](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/Core_UNG_019.png) |
| `arcaneMissiles` | 奥术飞弹 | Arcane Missiles | 1 | 法术 | 造成3点伤害，随机分配到所有敌人身上。 | [EX1_277](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_277.png) [VAN_EX1_277](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_277.png) |
| `arcaneShot` | 奥术射击 | Arcane Shot | 1 | 法术 | 造成2点伤害。 | [CORE_DS1_185](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_DS1_185.png) [DS1_185](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DS1_185.png) [VAN_DS1_185](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_DS1_185.png) |
| `argentSquire` | 银色侍从 | Argent Squire | 1 | 1/1 | 圣盾 | [EX1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_008.png) [VAN_EX1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_008.png) [CORE_EX1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_008.png) |
| `blazingBattlemage` | 灼光战斗法师 | Blazing Battlemage | 1 | 2/2 |  | [DRG_239](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_239.png) |
| `bloatray` | 膨水鳐 | Bloatray | 1 | 1/2 | 剧毒 | [BE_193](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BE_193.png) |
| `crystallizer` | 晶化师 | Crystallizer | 1 | 1/3 | 战吼：对你的英雄造成5点伤害。获得5点护甲值。 | [BOT_447](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_447.png) |
| `deadscaleKnight` | 死鳞骑士 | Deadscale Knight | 1 | 1/1 | 吸血 | [ICC_220](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_220.png) [CORE_ICC_220](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_220.png) |
| `direMole` | 厄运鼹鼠 | Dire Mole | 1 | 1/3 |  | [LOOT_258](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_258.png) |
| `divineStrength` | 神圣之力 | Divine Strength | 1 | 法术 | 使一个随从获得+1/+2。 | [OG_223](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_223.png) |
| `elvenArcher` | 精灵弓箭手 | Elven Archer | 1 | 1/1 | 战吼：造成1点伤害。 | [CORE_CS2_189](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_189.png) [CS2_189](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_189.png) [VAN_CS2_189](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_189.png) |
| `emeraldReaver` | 翡翠掠夺者 | Emerald Reaver | 1 | 2/1 | 战吼：对每个英雄造成1点伤害。 | [UNG_803](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_803.png) |
| `emeraldSkytalon` | 翡翠天爪枭 | Emerald Skytalon | 1 | 2/1 | 突袭 | [LEG_CS3_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LEG_CS3_037.png) [CS3_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS3_037.png) |
| `enchantedRaven` | 魔法乌鸦 | Enchanted Raven | 1 | 2/2 |  | [KAR_300](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_300.png) [CORE_KAR_300](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_KAR_300.png) |
| `filletfighter` | 鱼排斗士 | Filletfighter | 1 | 3/1 | 战吼：造成1点伤害。 | [TSC_963](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TSC_963.png) |
| `flameImp` | 烈焰小鬼 | Flame Imp | 1 | 3/2 | 战吼：对你的英雄造成3点伤害。 | [VAN_EX1_319](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_319.png) |
| `flashHeal` | 快速治疗 | Flash Heal | 1 | 法术 | 恢复5点生命值。 | [CORE_AT_055](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_AT_055.png) [AT_055](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_055.png) |
| `frazzledFreshman` | 疲倦的大一新生 | Frazzled Freshman | 1 | 1/4 |  | [SCH_137](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_137.png) |
| `frostShock` | 冰霜震击 | Frost Shock | 1 | 法术 | 对一个敌方角色造成1点伤害，并使其冻结。 | [CS2_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_037.png) [VAN_CS2_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_037.png) |
| `goblinBomb` | 地精炸弹 | Goblin Bomb | 1 | 0/2 | 亡语：对敌方英雄造成2点伤害。 | [BOT_031](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_031.png) |
| `goldshireFootman` | 闪金镇步兵 | Goldshire Footman | 1 | 1/2 | 嘲讽 | [CS1_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS1_042.png) [VAN_CS1_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS1_042.png) |
| `holySmite` | 神圣惩击 | Holy Smite | 1 | 法术 | 对一个随从造成3点伤害。 | [CORE_CS1_130](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS1_130.png) [CS1_130](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS1_130.png) |
| `holySmite_vanilla` | 神圣惩击 | Holy Smite | 1 | 法术 | 造成2点伤害。 | [VAN_CS1_130](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS1_130.png) |
| `icyTouch` | 冰冷触摸 | Icy Touch | 1 | 法术 | 对一个敌人造成2点伤害，并使其冻结。 | [RLK_038](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_038.png) |
| `ironHide` | 铜皮铁甲 | Iron Hide | 1 | 法术 | 获得5点护甲值。 | [UNG_923](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_923.png) |
| `koboldLibrarian` | 狗头人图书管理员 | Kobold Librarian | 1 | 2/1 | 战吼： 抽一张牌。对你的英雄造成2点伤害。 | [LOOT_014](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_014.png) |
| `labPartner` | 研究伙伴 | Lab Partner | 1 | 1/3 | 法术伤害+1 | [SCH_310](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_310.png) |
| `leperGnome` | 麻风侏儒 | Leper Gnome | 1 | 2/1 | 亡语：对敌方英雄造成2点伤害。 | [EX1_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_029.png) [VAN_EX1_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_029.png) |
| `mistressOfMixtures` | 亡灵药剂师 | Mistress of Mixtures | 1 | 2/2 | 亡语：为每个英雄恢复4点生命值。 | [CFM_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_120.png) [CORE_CFM_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CFM_120.png) |
| `murlocRaider` | 鱼人袭击者 | Murloc Raider | 1 | 2/1 |  | [CS2_168](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_168.png) [VAN_CS2_168](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_168.png) |
| `pitSnake` | 深渊巨蟒 | Pit Snake | 1 | 2/1 | 剧毒 | [LOE_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOE_010.png) |
| `potionVendor` | 药水商人 | Potion Vendor | 1 | 1/1 | 战吼：为所有友方角色恢复2点生命值。 | [DAL_544](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_544.png) |
| `radiance` | 圣光闪耀 | Radiance | 1 | 法术 | 为你的英雄恢复5点生命值。 | [EX1_192](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_192.png) |
| `rainOfFire` | 火焰之雨 | Rain of Fire | 1 | 法术 | 对所有角色造成1点伤害。 | [DRG_206](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_206.png) |
| `reinforcementRallier` | 进击的募援官 | Reinforcement Rallier | 1 | 2/2 | 扰魔 | [CATA_558](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CATA_558.png) |
| `righteousProtector` | 正义保护者 | Righteous Protector | 1 | 1/1 | 嘲讽 圣盾 | [CORE_ICC_038](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_038.png) [ICC_038](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_038.png) |
| `runicEgg` | 符文蛋 | Runic Egg | 1 | 0/2 | 亡语：抽一张牌。 | [KAR_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_029.png) |
| `sanguineSoldier` | 血色士兵 | Sanguine Soldier | 1 | 2/1 | 圣盾。战吼：对你的英雄造成2点伤害。 | [RLK_921](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_921.png) |
| `shadowbomber` | 暗影投弹手 | Shadowbomber | 1 | 3/1 | 战吼：对每个英雄造成3点伤害。 | [GVG_009](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_009.png) [WON_062](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_062.png) |
| `shamblingChow` | 蹒跚的肉用僵尸 | Shambling Chow | 1 | 2/3 | 突袭。亡语：对你的英雄造成4点伤害。 | [NX2_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NX2_024.png) |
| `shieldbearer` | 持盾卫士 | Shieldbearer | 1 | 0/4 | 嘲讽 | [EX1_405](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_405.png) [VAN_EX1_405](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_405.png) |
| `sinisterStrike` | 影袭 | Sinister Strike | 1 | 法术 | 对敌方英雄造成3点伤害。 | [CS2_075](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_075.png) [VAN_CS2_075](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_075.png) [CORE_CS2_075](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_075.png) |
| `spymistress` | 间谍女郎 | Spymistress | 1 | 3/1 | 潜行 | [CORE_BT_701](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_701.png) [BT_701](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_701.png) |
| `stonetuskBoar` | 石牙野猪 | Stonetusk Boar | 1 | 1/1 | 冲锋 | [CS2_171](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_171.png) [VAN_CS2_171](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_171.png) |
| `swampLeech` | 沼泽水蛭 | Swamp Leech | 1 | 2/1 | 吸血 | [CORE_GIL_558](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GIL_558.png) [GIL_558](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_558.png) |
| `swordAndBoard` | 剑盾猛攻 | Sword and Board | 1 | 法术 | 对一个随从造成2点伤害。获得2点护甲值。 | [BT_233](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_233.png) |
| `tentacleOfNzoth` | 恩佐斯的触须 | Tentacle of N'Zoth | 1 | 1/1 | 亡语：对所有随从造成1点伤害。 | [OG_151](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_151.png) |
| `tournamentAttendee` | 赛场观众 | Tournament Attendee | 1 | 2/1 | 嘲讽 | [AT_097](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_097.png) |
| `voidwalker` | 虚空行者 | Voidwalker | 1 | 1/3 | 嘲讽 | [CS2_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_065.png) [VAN_CS2_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_065.png) [CORE_CS2_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_065.png) |
| `voodooDoctor` | 巫医 | Voodoo Doctor | 1 | 2/1 | 战吼： 恢复2点生命值。 | [CORE_EX1_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_011.png) [EX1_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_011.png) [VAN_EX1_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_011.png) |
| `waxElemental` | 蜡油元素 | Wax Elemental | 1 | 0/2 | 嘲讽 圣盾 | [LOOT_117](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_117.png) |
| `whirlwind` | 旋风斩 | Whirlwind | 1 | 法术 | 对所有随从造成1点伤害。 | [EX1_400](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_400.png) [VAN_EX1_400](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_400.png) [CORE_EX1_400](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_400.png) |
| `worgenInfiltrator` | 狼人渗透者 | Worgen Infiltrator | 1 | 2/1 | 潜行 | [CORE_EX1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_010.png) [EX1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_010.png) [VAN_EX1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_010.png) |
| `youngDragonhawk` | 幼龙鹰 | Young Dragonhawk | 1 | 1/1 | 风怒 | [CS2_169](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_169.png) [VAN_CS2_169](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_169.png) |
| `zombieChow` | 肉用僵尸 | Zombie Chow | 1 | 2/3 | 亡语：为敌方英雄恢复5点生命值。 | [FP1_001](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FP1_001.png) |
| `annoyOTron` | 吵吵机器人 | Annoy-o-Tron | 2 | 1/2 | 嘲讽 圣盾 | [CORE_GVG_085](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_085.png) [GVG_085](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_085.png) |
| `arcaneExplosion` | 魔爆术 | Arcane Explosion | 2 | 法术 | 对所有敌方随从造成1点伤害。 | [CS2_025](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_025.png) [VAN_CS2_025](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_025.png) |
| `arcaneServant` | 奥术仆从 | Arcane Servant | 2 | 2/3 |  | [DAL_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_092.png) |
| `bash` | 怒袭 | Bash | 2 | 法术 | 造成3点伤害。获得3点护甲值。 | [CORE_AT_064](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_AT_064.png) [AT_064](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_064.png) |
| `bloodfenRaptor` | 血沼迅猛龙 | Bloodfen Raptor | 2 | 3/2 |  | [CS2_172](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_172.png) [VAN_CS2_172](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_172.png) |
| `bloodmageThalnos` | 血法师萨尔诺斯 | Bloodmage Thalnos | 2 | 1/1 | 法术伤害+1，亡语：抽一张牌。 | [CORE_EX1_012](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_012.png) [EX1_012](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_012.png) [VAN_EX1_012](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_012.png) |
| `blowgillSniper` | 吹箭鱼人 | Blowgill Sniper | 2 | 2/1 | 战吼：造成1点伤害。 | [CFM_647](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_647.png) |
| `bluegillWarrior` | 蓝鳃战士 | Bluegill Warrior | 2 | 2/1 | 冲锋 | [CS2_173](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_173.png) [VAN_CS2_173](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_173.png) |
| `cactusRager` | 仙人掌暴怒者 | Cactus Rager | 2 | 5/1 | 剧毒 | [WW_376](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WW_376.png) |
| `cloakscaleChemist` | 隐鳞药剂师 | Cloakscale Chemist | 2 | 1/2 | 潜行 圣盾 | [BOT_414](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_414.png) |
| `divineHymn` | 神圣赞美诗 | Divine Hymn | 2 | 法术 | 为所有友方角色恢复6点生命值。 | [GIL_661](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_661.png) |
| `duskboar` | 暮色野猪 | Duskboar | 2 | 4/1 |  | [OG_326](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_326.png) |
| `evasiveChimaera` | 辟法奇美拉 | Evasive Chimaera | 2 | 2/1 | 剧毒。扰魔 | [DRG_066](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_066.png) |
| `explosiveSheep` | 自爆绵羊 | Explosive Sheep | 2 | 1/1 | 亡语：对所有随从造成2点伤害。 | [GVG_076](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_076.png) [CORE_GVG_076](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_076.png) |
| `faerieDragon` | 精灵龙 | Faerie Dragon | 2 | 3/2 | 扰魔 | [CORE_NEW1_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_NEW1_023.png) [NEW1_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_023.png) [VAN_NEW1_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_023.png) |
| `fallenSunCleric` | 堕落残阳祭司 | Fallen Sun Cleric | 2 | 2/1 | 战吼：使一个友方随从获得+1/+1。 | [ICC_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_094.png) [CORE_ICC_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_094.png) |
| `fanOfKnives` | 刀扇 | Fan of Knives | 2 | 法术 | 对所有敌方随从造成1点伤害，抽一张牌。 | [CORE_EX1_129](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_129.png) [EX1_129](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_129.png) |
| `flashOfLight` | 圣光闪现 | Flash of Light | 2 | 法术 | 恢复4点生命值。抽一张牌。 | [CORE_TRL_307](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_TRL_307.png) [TRL_307](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_307.png) |
| `frostbolt` | 寒冰箭 | Frostbolt | 2 | 法术 | 对一个角色造成3点伤害，并使其冻结。 | [CORE_CS2_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_024.png) [CS2_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_024.png) [VAN_CS2_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_024.png) |
| `frostwolfGrunt` | 霜狼步兵 | Frostwolf Grunt | 2 | 2/2 | 嘲讽 | [CS2_121](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_121.png) [VAN_CS2_121](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_121.png) |
| `gadgetzanSocialite` | 加基森名媛 | Gadgetzan Socialite | 2 | 2/2 | 战吼： 恢复2点生命值。 | [CFM_659](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_659.png) |
| `gilblinStalker` | 海地精猎手 | Gilblin Stalker | 2 | 2/3 | 潜行 | [GVG_081](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_081.png) |
| `graftedKnight` | 拼接骑士 | Grafted Knight | 2 | 3/4 | 吸血 | [BE_285](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BE_285.png) |
| `handOfAdal` | 阿达尔之手 | Hand of A'dal | 2 | 法术 | 使一个随从获得+2/+1。抽一张牌。 | [CORE_BT_292](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_292.png) [BT_292](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_292.png) |
| `hecklefangHyena` | 乱齿土狼 | Hecklefang Hyena | 2 | 2/4 | 战吼：对你的英雄造成3点伤害。 | [BAR_745](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_745.png) |
| `holyLight` | 圣光术 | Holy Light | 2 | 法术 | 为你的英雄恢复8点生命值。 | [CS2_089](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_089.png) [CORE_CS2_089](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_089.png) |
| `holyLight_vanilla` | 圣光术 | Holy Light | 2 | 法术 | 恢复6点生命值。 | [VAN_CS2_089](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_089.png) |
| `holyRipple` | 神圣涟漪 | Holy Ripple | 2 | 法术 | 对所有敌人造成1点伤害，为所有友方角色恢复1点生命值。 | [ULD_272](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_272.png) |
| `koboldGeomancer` | 狗头人地卜师 | Kobold Geomancer | 2 | 2/2 | 法术伤害+1 | [CS2_142](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_142.png) [VAN_CS2_142](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_142.png) [CORE_CS2_142](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_142.png) |
| `koboldSandtrooper` | 狗头人沙漠步兵 | Kobold Sandtrooper | 2 | 2/1 | 亡语：对敌方英雄造成3点伤害。 | [ULD_184](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_184.png) |
| `lootHoarder` | 战利品贮藏者 | Loot Hoarder | 2 | 2/1 | 亡语：抽一张牌。 | [CORE_EX1_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_096.png) [EX1_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_096.png) [VAN_EX1_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_096.png) |
| `manaReservoir` | 法力之池 | Mana Reservoir | 2 | 0/6 | 法术伤害+1 | [DAL_748](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_748.png) |
| `midwayManiac` | 癫狂的游客 | Midway Maniac | 2 | 1/5 | 嘲讽 | [DMF_114](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_114.png) |
| `mindBlast` | 心灵震爆 | Mind Blast | 2 | 法术 | 对敌方英雄造成5点伤害。 | [DS1_233](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DS1_233.png) [VAN_DS1_233](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_DS1_233.png) |
| `navalMine` | 海军水雷 | Naval Mine | 2 | 0/2 | 亡语：对敌方英雄造成4点伤害。 | [TSC_001](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TSC_001.png) |
| `noviceEngineer` | 工程师学徒 | Novice Engineer | 2 | 1/1 | 战吼：抽一张牌。 | [EX1_015](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_015.png) [VAN_EX1_015](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_015.png) |
| `patientAssassin` | 耐心的刺客 | Patient Assassin | 2 | 1/2 | 潜行 剧毒 | [EX1_522](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_522.png) [CORE_EX1_522](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_522.png) |
| `pompousThespian` | 自负的演员 | Pompous Thespian | 2 | 3/2 | 嘲讽 | [KAR_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/KAR_011.png) |
| `publicDefender` | 公辩律师 | Public Defender | 2 | 0/7 | 嘲讽 | [CFM_300](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_300.png) |
| `puddlestomper` | 淤泥践踏者 | Puddlestomper | 2 | 3/2 |  | [GVG_064](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_064.png) |
| `queenOfPain` | 痛苦女王 | Queen of Pain | 2 | 1/4 | 吸血 | [GVG_018](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_018.png) |
| `rainbowGlowscale` | 虹彩闪鳞纳迦 | Rainbow Glowscale | 2 | 2/3 | 法术伤害+1 | [TSC_053](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TSC_053.png) |
| `redgillRazorjaw` | 红鳃锋颚战士 | Redgill Razorjaw | 2 | 3/1 | 突袭 | [CS3_038](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS3_038.png) |
| `riverCrocolisk` | 淡水鳄 | River Crocolisk | 2 | 2/3 |  | [CS2_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_120.png) [VAN_CS2_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_120.png) [CORE_CS2_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_120.png) |
| `rockRager` | 岩石暴怒者 | Rock Rager | 2 | 5/1 | 嘲讽 | [DMF_044](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_044.png) |
| `shieldBlock` | 盾牌格挡 | Shield Block | 2 | 法术 | 获得5点护甲值。抽一张牌。 | [CORE_EX1_606](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_606.png) [EX1_606](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_606.png) |
| `shieldedMinibot` | 护盾机器人 | Shielded Minibot | 2 | 2/2 | 圣盾 | [GVG_058](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_058.png) |
| `shiv` | 毒刃 | Shiv | 2 | 法术 | 造成1点伤害。抽一张牌。 | [CORE_EX1_278](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_278.png) [EX1_278](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_278.png) [VAN_EX1_278](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_278.png) |
| `skyvateer` | 空中私掠者 | Skyvateer | 2 | 1/3 | 潜行 亡语：抽一张牌。 | [YOD_016](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/YOD_016.png) |
| `stubbornGastropod` | 倔强的蜗牛 | Stubborn Gastropod | 2 | 1/3 | 嘲讽 剧毒 | [UNG_808](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_808.png) |
| `taintedZealot` | 被污染的狂热者 | Tainted Zealot | 2 | 1/1 | 圣盾 法术伤害+1 | [ICC_913](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_913.png) [CORE_ICC_913](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_913.png) |
| `twistedWorgen` | 扭曲的狼人 | Twisted Worgen | 2 | 3/1 | 潜行 | [OG_247](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_247.png) |
| `unstableGhoul` | 蹒跚的食尸鬼 | Unstable Ghoul | 2 | 1/3 | 嘲讽，亡语：对所有随从造成1点伤害。 | [FP1_024](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FP1_024.png) |
| `upgradeableFramebot` | 可升级机器人 | Upgradeable Framebot | 2 | 1/5 |  | [BOT_309](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_309.png) |
| `viciousScalehide` | 凶恶的鳞皮兽 | Vicious Scalehide | 2 | 1/3 | 吸血，突袭 | [GIL_143](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_143.png) |
| `vilefiend` | 邪犬 | Vilefiend | 2 | 2/2 | 吸血 | [ULD_450](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_450.png) |
| `whirlingZapOMatic` | 自动漩涡打击装置 | Whirling Zap-o-matic | 2 | 3/2 | 风怒 | [GVG_037](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_037.png) |
| `acolyteOfAgony` | 酷虐侍僧 | Acolyte of Agony | 3 | 3/3 | 吸血 | [ICC_212](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_212.png) [CORE_ICC_212](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_212.png) |
| `amgamRager` | 浆岩暴怒者 | Am'gam Rager | 3 | 1/5 |  | [OG_248](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_248.png) |
| `arcaneIntellect` | 奥术智慧 | Arcane Intellect | 3 | 法术 | 抽两张牌。 | [CORE_CS2_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_023.png) [CS2_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_023.png) [VAN_CS2_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_023.png) |
| `argentHorserider` | 银色骑手 | Argent Horserider | 3 | 2/1 | 冲锋 圣盾 | [AT_087](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_087.png) |
| `backfire` | 赛车回火 | Backfire | 3 | 法术 | 抽三张牌。对你的英雄造成3点伤害。 | [YOP_033](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/YOP_033.png) |
| `backstreetLeper` | 后街男巫 | Backstreet Leper | 3 | 3/1 | 亡语：对敌方英雄造成2点伤害。 | [CFM_646](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_646.png) |
| `bearshark` | 熊鲨 | Bearshark | 3 | 4/3 | 扰魔 | [ICC_419](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_419.png) [CORE_ICC_419](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_419.png) |
| `carrionGrub` | 腐肉虫 | Carrion Grub | 3 | 2/5 |  | [OG_325](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_325.png) |
| `cinderstorm` | 燃烬风暴 | Cinderstorm | 3 | 法术 | 造成5点伤害，随机分配到所有敌人身上。 | [GIL_147](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_147.png) |
| `consecration` | 奉献 | Consecration | 3 | 法术 | 对所有敌人造成2点伤害。 | [CORE_CS2_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_093.png) [CS2_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_093.png) |
| `dalaranMage` | 达拉然法师 | Dalaran Mage | 3 | 1/4 | 法术伤害+1 | [EX1_582](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_582.png) [VAN_EX1_582](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_582.png) |
| `deathsHeadCultist` | 亡首教徒 | Death's Head Cultist | 3 | 2/4 | 嘲讽。亡语：为你的英雄恢复4点生命值。 | [BAR_026](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_026.png) |
| `drainLife` | 吸取生命 | Drain Life | 3 | 法术 | 造成2点伤害，为你的英雄恢复2点生命值。 | [CS2_061](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_061.png) [VAN_CS2_061](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_061.png) |
| `dreamRager` | 梦境暴怒者 | Dream Rager | 3 | 5/1 | 扰魔 | [EDR_598](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EDR_598.png) |
| `earthenRingFarseer` | 大地之环先知 | Earthen Ring Farseer | 3 | 3/3 | 战吼： 恢复3点生命值。 | [CS2_117](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_117.png) [VAN_CS2_117](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_117.png) [CORE_CS2_117](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_117.png) |
| `emperorCobra` | 帝王眼镜蛇 | Emperor Cobra | 3 | 2/3 | 剧毒 | [EX1_170](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_170.png) |
| `fanOfKnives_vanilla` | 刀扇 | Fan of Knives | 3 | 法术 | 对所有敌方随从造成1点伤害，抽一张牌。 | [VAN_EX1_129](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_129.png) |
| `fierceMonkey` | 凶暴猿猴 | Fierce Monkey | 3 | 3/4 | 嘲讽 | [LOE_022](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOE_022.png) |
| `flyingMachine` | 飞行器 | Flying Machine | 3 | 1/4 | 风怒 | [GVG_084](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_084.png) |
| `frostNova` | 冰霜新星 | Frost Nova | 3 | 法术 | 冻结所有敌方随从。 | [CS2_026](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_026.png) [VAN_CS2_026](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_026.png) |
| `fungalEnchanter` | 菌菇附魔师 | Fungal Enchanter | 3 | 3/3 | 战吼：为所有友方角色恢复2点生命值。 | [LOOT_388](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_388.png) |
| `giantWasp` | 巨型黄蜂 | Giant Wasp | 3 | 2/2 | 潜行 剧毒 | [UNG_814](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_814.png) |
| `gnomereganInfantry` | 诺莫瑞根步兵 | Gnomeregan Infantry | 3 | 1/4 | 冲锋，嘲讽 | [GVG_098](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_098.png) |
| `hammerOfWrath` | 愤怒之锤 | Hammer of Wrath | 3 | 法术 | 造成3点伤害。抽一张牌。 | [CORE_CS2_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_094.png) [CS2_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_094.png) |
| `healingTouch` | 治疗之触 | Healing Touch | 3 | 法术 | 恢复8点生命值。 | [CS2_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_007.png) [VAN_CS2_007](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_007.png) |
| `hellfire` | 地狱烈焰 | Hellfire | 3 | 法术 | 对所有角色造成3点伤害。 | [CORE_CS2_062](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_062.png) [CS2_062](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_062.png) |
| `henchClanSneak` | 荆棘帮小偷 | Hench-Clan Sneak | 3 | 3/3 | 潜行 | [DAL_090](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_090.png) |
| `hiredGun` | 重装佣兵 | Hired Gun | 3 | 4/3 | 嘲讽 | [CFM_653](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_653.png) |
| `holyNova` | 神圣新星 | Holy Nova | 3 | 法术 | 对所有敌方随从造成2点伤害，为所有友方角色恢复2点生命值。 | [CORE_CS1_112](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS1_112.png) [CS1_112](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS1_112.png) |
| `hotSpringGuardian` | 温泉守卫 | Hot Spring Guardian | 3 | 2/4 | 嘲讽，战吼： 恢复3点生命值。 | [UNG_938](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_938.png) |
| `iceRager` | 冰霜暴怒者 | Ice Rager | 3 | 5/2 |  | [AT_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_092.png) [CORE_AT_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_AT_092.png) |
| `ironforgeRifleman` | 铁炉堡火枪手 | Ironforge Rifleman | 3 | 2/2 | 战吼：造成1点伤害。 | [CS2_141](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_141.png) [VAN_CS2_141](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_141.png) |
| `ironfurGrizzly` | 铁鬃灰熊 | Ironfur Grizzly | 3 | 3/3 | 嘲讽 | [CS2_125](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_125.png) [VAN_CS2_125](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_125.png) |
| `junglePanther` | 丛林猎豹 | Jungle Panther | 3 | 4/2 | 潜行 | [EX1_017](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_017.png) [VAN_EX1_017](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_017.png) [CORE_EX1_017](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_017.png) |
| `magmaRager` | 岩浆暴怒者 | Magma Rager | 3 | 5/1 |  | [CS2_118](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_118.png) [VAN_CS2_118](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_118.png) |
| `miniMage` | 小个子法师 | Mini-Mage | 3 | 3/1 | 潜行，法术伤害+1 | [GVG_109](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_109.png) [CORE_GVG_109](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_109.png) |
| `orneryTortoise` | 暴躁的巨龟 | Ornery Tortoise | 3 | 3/5 | 战吼：对你的英雄造成5点伤害。 | [TRL_546](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_546.png) |
| `rabidWorgen` | 狂暴的狼人 | Rabid Worgen | 3 | 3/3 | 突袭 | [GIL_113](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_113.png) |
| `sandmaw` | 流沙巨口 | Sandmaw | 3 | 7/2 |  | [TIME_053](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TIME_053.png) |
| `scarletCrusader` | 血色十字军战士 | Scarlet Crusader | 3 | 3/1 | 圣盾 | [EX1_020](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_020.png) [VAN_EX1_020](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_020.png) |
| `shadeOfTheEndTime` | 时光之末的阴影 | Shade of the End Time | 3 | 3/3 | 潜行。法术伤害+1 | [END_031](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/END_031.png) |
| `shadowBolt` | 暗影箭 | Shadow Bolt | 3 | 法术 | 对一个随从造成4点伤害。 | [CS2_057](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_057.png) [VAN_CS2_057](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_057.png) |
| `shadowRager` | 暗影暴怒者 | Shadow Rager | 3 | 5/1 | 潜行 | [CFM_636](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_636.png) |
| `shadowedSpirit` | 暗影之灵 | Shadowed Spirit | 3 | 4/3 | 亡语：对敌方英雄造成3点伤害。 | [LEG_CS3_013](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LEG_CS3_013.png) [CS3_013](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS3_013.png) |
| `shatteredSunCleric` | 破碎残阳祭司 | Shattered Sun Cleric | 3 | 3/2 | 战吼：使一个友方随从获得+1/+1。 | [EX1_019](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_019.png) [VAN_EX1_019](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_019.png) |
| `shieldBlock_vanilla` | 盾牌格挡 | Shield Block | 3 | 法术 | 获得5点护甲值。抽一张牌。 | [VAN_EX1_606](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_606.png) |
| `silentKnight` | 沉默的骑士 | Silent Knight | 3 | 2/2 | 潜行 圣盾 | [AT_095](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_095.png) |
| `silverbackPatriarch` | 银背族长 | Silverback Patriarch | 3 | 1/4 | 嘲讽 | [CS2_127](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_127.png) [VAN_CS2_127](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_127.png) |
| `spiderTank` | 蜘蛛坦克 | Spider Tank | 3 | 3/4 |  | [GVG_044](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_044.png) [CORE_GVG_044](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_044.png) |
| `springRocket` | 弹簧火箭犬 | Spring Rocket | 3 | 2/1 | 战吼：造成2点伤害。 | [BOT_308](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_308.png) |
| `squirmingTentacle` | 裂地触须 | Squirming Tentacle | 3 | 2/4 | 嘲讽 | [OG_327](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_327.png) |
| `stoneskinBasilisk` | 石皮蜥蜴 | Stoneskin Basilisk | 3 | 1/1 | 圣盾 剧毒 | [LOOT_125](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_125.png) [CORE_LOOT_125](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_LOOT_125.png) |
| `thrallmarFarseer` | 萨尔玛先知 | Thrallmar Farseer | 3 | 2/3 | 风怒 | [EX1_021](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_021.png) [VAN_EX1_021](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_021.png) |
| `treasureGuard` | 宝藏守卫 | Treasure Guard | 3 | 1/5 | 嘲讽，亡语：抽一张牌。 | [TSC_938](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TSC_938.png) |
| `troggExile` | 流亡穴居人 | Trogg Exile | 3 | 4/4 | 突袭。战吼：对你的英雄造成4点伤害。 | [TTN_832](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TTN_832.png) |
| `twilightFlamecaller` | 暮光烈焰召唤者 | Twilight Flamecaller | 3 | 2/2 | 战吼：对所有敌方随从造成1点伤害。 | [OG_083](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_083.png) |
| `volcanicPotion` | 火山药水 | Volcanic Potion | 3 | 法术 | 对所有随从造成2点伤害。 | [CFM_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_065.png) |
| `whelpOfTheBronze` | 青铜雏龙 | Whelp of the Bronze | 3 | 4/1 | 吸血。圣盾 | [TIME_056](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TIME_056.png) |
| `wickerflameBurnbristle` | 燃鬃·自走炮 | Wickerflame Burnbristle | 3 | 3/3 | 嘲讽 吸血。圣盾 | [CFM_815](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_815.png) [WON_312](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_312.png) |
| `wolfrider` | 狼骑兵 | Wolfrider | 3 | 3/1 | 冲锋 | [CS2_124](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_124.png) [VAN_CS2_124](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_124.png) |
| `arcaneNullifierX21` | 施法者克星X-21 | Arcane Nullifier X-21 | 4 | 2/5 | 嘲讽。扰魔 | [GVG_091](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_091.png) |
| `arenaTreasureChest` | 竞技场财宝箱 | Arena Treasure Chest | 4 | 0/4 | 亡语：抽两张牌。 | [TRL_525](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_525.png) |
| `ashtongueBattlelord` | 灰舌将领 | Ashtongue Battlelord | 4 | 3/5 | 嘲讽，吸血 | [BT_423](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_423.png) [CORE_BT_423](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_423.png) |
| `blessingOfKings` | 王者祝福 | Blessing of Kings | 4 | 法术 | 使一个随从获得+4/+4。（+4攻击力/+4生命值） | [CS2_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_092.png) [VAN_CS2_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_092.png) [CORE_CS2_092](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_092.png) |
| `brassElemental` | 铜管元素 | Brass Elemental | 4 | 3/3 | 突袭，圣盾，嘲讽，风怒 | [ETC_357](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ETC_357.png) |
| `chillbladeChampion` | 寒刃勇士 | Chillblade Champion | 4 | 3/2 | 冲锋，吸血 | [ICC_820](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_820.png) [CORE_ICC_820](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_820.png) |
| `chillwindYeti` | 冰风雪人 | Chillwind Yeti | 4 | 4/5 |  | [CS2_182](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_182.png) [VAN_CS2_182](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_182.png) [CORE_CS2_182](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_182.png) |
| `consecration_vanilla` | 奉献 | Consecration | 4 | 法术 | 对所有敌人造成2点伤害。 | [VAN_CS2_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_093.png) |
| `darkspearBerserker` | 暗矛狂战士 | Darkspear Berserker | 4 | 5/7 | 亡语：对你的英雄造成5点伤害。 | [BAR_027](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_027.png) |
| `divineRager` | 神圣暴怒者 | Divine Rager | 4 | 5/1 | 圣盾 | [SCH_143](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_143.png) |
| `earthRevenant` | 大地亡魂 | Earth Revenant | 4 | 2/6 | 嘲讽，战吼：对所有敌方随从造成1点伤害。 | [BAR_750](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_750.png) |
| `evasiveFeywing` | 辟法灵龙 | Evasive Feywing | 4 | 5/4 | 扰魔 | [DRG_073](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_073.png) |
| `evilHeckler` | 邪灵拷问者 | Evil Heckler | 4 | 5/4 | 嘲讽 | [AT_114](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_114.png) |
| `explodingBloatbat` | 自爆肿胀蝠 | Exploding Bloatbat | 4 | 2/1 | 亡语：对所有敌方随从造成2点伤害。 | [ICC_021](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_021.png) [CORE_ICC_021](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_021.png) |
| `fantasticFirebird` | 炫目火鸟 | Fantastic Firebird | 4 | 3/5 | 风怒 | [DMF_190](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_190.png) |
| `felsoulInquisitor` | 邪魂审判官 | Felsoul Inquisitor | 4 | 1/6 | 嘲讽，吸血 | [GIL_527](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_527.png) |
| `firePlumePhoenix` | 火羽凤凰 | Fire Plume Phoenix | 4 | 3/4 | 战吼：造成3点伤害。 | [CORE_UNG_084](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_UNG_084.png) [UNG_084](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_084.png) |
| `fireball` | 火球术 | Fireball | 4 | 法术 | 造成6点伤害。 | [CORE_CS2_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_029.png) [CS2_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_029.png) [VAN_CS2_029](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_029.png) |
| `frigidSnobold` | 冰冷的雪地狗头人 | Frigid Snobold | 4 | 2/6 | 法术伤害+1 | [AT_093](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_093.png) |
| `gnomishInventor` | 侏儒发明家 | Gnomish Inventor | 4 | 2/4 | 战吼：抽一张牌。 | [CS2_147](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_147.png) [VAN_CS2_147](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_147.png) |
| `hammerOfWrath_vanilla` | 愤怒之锤 | Hammer of Wrath | 4 | 法术 | 造成3点伤害。抽一张牌。 | [VAN_CS2_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_094.png) |
| `hellfire_vanilla` | 地狱烈焰 | Hellfire | 4 | 法术 | 对所有角色造成3点伤害。 | [VAN_CS2_062](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_062.png) |
| `henchClanShadequill` | 荆棘帮箭猪 | Hench-Clan Shadequill | 4 | 4/7 | 亡语：为敌方英雄恢复5点生命值。 | [DAL_040](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_040.png) |
| `hippogryph` | 角鹰兽 | Hippogryph | 4 | 2/6 | 突袭 嘲讽 | [DRG_065](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_065.png) |
| `knifeVendor` | 小刀商贩 | Knife Vendor | 4 | 3/4 | 战吼：对每个英雄造成4点伤害。 | [DMF_066](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_066.png) |
| `korkronElite` | 库卡隆精英卫士 | Kor'kron Elite | 4 | 4/3 | 冲锋 | [NEW1_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_011.png) [VAN_NEW1_011](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_011.png) |
| `lifedrinker` | 吸血蚊 | Lifedrinker | 4 | 3/3 | 战吼：对敌方英雄造成3点伤害。为你的英雄恢复3点生命值。 | [CORE_GIL_622](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GIL_622.png) [GIL_622](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_622.png) |
| `lostTallstrider` | 迷失的陆行鸟 | Lost Tallstrider | 4 | 5/4 |  | [GVG_071](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_071.png) |
| `mogushanWarden` | 魔古山守望者 | Mogu'shan Warden | 4 | 1/7 | 嘲讽 | [EX1_396](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_396.png) [VAN_EX1_396](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_396.png) |
| `oasisSnapjaw` | 绿洲钳嘴龟 | Oasis Snapjaw | 4 | 2/7 |  | [CS2_119](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_119.png) [VAN_CS2_119](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_119.png) |
| `ogreMagi` | 食人魔法师 | Ogre Magi | 4 | 4/4 | 法术伤害+1 | [CS2_197](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_197.png) [VAN_CS2_197](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_197.png) |
| `pitLord` | 深渊领主 | Pit Lord | 4 | 5/6 | 战吼：对你的英雄造成5点伤害。 | [EX1_313](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_313.png) [VAN_EX1_313](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_313.png) |
| `pollutedHoarder` | 被感染的贮藏者 | Polluted Hoarder | 4 | 4/2 | 亡语：抽一张牌。 | [OG_323](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_323.png) |
| `powerInfusion` | 能量灌注 | Power Infusion | 4 | 法术 | 使一个随从获得+2/+6。 | [EX1_194](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_194.png) [CORE_EX1_194](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_194.png) |
| `refreshmentVendor` | 零食商贩 | Refreshment Vendor | 4 | 3/5 | 战吼：为每个英雄恢复4点生命值。 | [AT_111](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_111.png) |
| `remorselessWinter` | 冷酷严冬 | Remorseless Winter | 4 | 法术 | 对所有敌人造成2点伤害。抽一张牌。 | [RLK_709](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_709.png) |
| `senjinShieldmasta` | 森金持盾卫士 | Sen'jin Shieldmasta | 4 | 3/5 | 嘲讽 | [CORE_CS2_179](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_179.png) [CS2_179](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_179.png) [VAN_CS2_179](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_179.png) |
| `shroomBrewer` | 蘑菇酿酒师 | Shroom Brewer | 4 | 4/4 | 战吼： 恢复4点生命值。 | [LOOT_291](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_291.png) |
| `silvermoonGuardian` | 银月城卫兵 | Silvermoon Guardian | 4 | 3/3 | 圣盾 | [EX1_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_023.png) [VAN_EX1_023](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_023.png) |
| `steelRager` | 钢铁暴怒者 | Steel Rager | 4 | 5/1 | 突袭 | [BOT_603](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_603.png) |
| `stegodon` | 剑龙 | Stegodon | 4 | 2/6 | 嘲讽 | [UNG_810](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_810.png) |
| `stormwindKnight` | 暴风城骑士 | Stormwind Knight | 4 | 2/5 | 冲锋 | [CS2_131](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_131.png) [VAN_CS2_131](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_131.png) |
| `thickhideKodo` | 厚皮科多兽 | Thickhide Kodo | 4 | 3/5 | 嘲讽，亡语：获得5点护甲值。 | [BAR_535](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BAR_535.png) [CORE_BAR_535](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BAR_535.png) |
| `travelingHealer` | 旅行医者 | Traveling Healer | 4 | 3/2 | 圣盾，战吼：恢复3点生命值。 | [DAL_078](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_078.png) |
| `unpoweredSteambot` | 破铜烂铁机器人 | Unpowered Steambot | 4 | 0/9 | 嘲讽 | [GIL_809](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_809.png) |
| `warsongOutrider` | 战歌侦察骑兵 | Warsong Outrider | 4 | 5/4 | 突袭 | [CS3_030](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS3_030.png) [CORE_CS3_030](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS3_030.png) |
| `worgenGreaser` | 狼人欺诈者 | Worgen Greaser | 4 | 6/5 |  | [CFM_665](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_665.png) [WON_366](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_366.png) |
| `abomination` | 憎恶 | Abomination | 5 | 4/4 | 嘲讽，亡语：对所有角色造成2点伤害。 | [EX1_097](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_097.png) [VAN_EX1_097](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_097.png) |
| `amberWatcher` | 琥珀看守者 | Amber Watcher | 5 | 4/6 | 战吼： 恢复8点生命值。 | [DRG_226](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_226.png) [CORE_DRG_226](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_DRG_226.png) |
| `antiqueHealbot` | 老式治疗机器人 | Antique Healbot | 5 | 3/3 | 战吼：为你的英雄恢复8点生命值。 | [GVG_069](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_069.png) |
| `azureDrake` | 碧蓝幼龙 | Azure Drake | 5 | 4/5 | 法术伤害+1，战吼：抽一张牌。 | [EX1_284](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_284.png) [CORE_EX1_284](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_284.png) |
| `azureDrake_vanilla` | 碧蓝幼龙 | Azure Drake | 5 | 4/4 | 法术伤害+1，战吼：抽一张牌。 | [VAN_EX1_284](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_284.png) |
| `bigOlWhelp` | 雏龙巨婴 | Big Ol' Whelp | 5 | 5/5 | 战吼：抽一张牌。 | [DRG_054](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_054.png) |
| `bloodworm` | 血虫 | Bloodworm | 5 | 4/4 | 吸血 | [ICC_905](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_905.png) [CORE_ICC_905](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_905.png) |
| `bootyBayBodyguard` | 藏宝海湾保镖 | Booty Bay Bodyguard | 5 | 5/4 | 嘲讽 | [CS2_187](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_187.png) [VAN_CS2_187](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_187.png) |
| `chaosNova` | 混乱新星 | Chaos Nova | 5 | 法术 | 对所有随从造成4点伤害。 | [BT_235](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BT_235.png) [CORE_BT_235](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_BT_235.png) |
| `corruptedHealbot` | 腐化治疗机器人 | Corrupted Healbot | 5 | 6/6 | 亡语：为敌方英雄恢复8点生命值。 | [OG_147](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_147.png) |
| `dalaranCrusader` | 达拉然圣剑士 | Dalaran Crusader | 5 | 5/4 | 圣盾 | [DAL_085](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_085.png) |
| `darkscaleHealer` | 暗鳞治愈者 | Darkscale Healer | 5 | 4/5 | 战吼：为所有友方角色恢复2点生命值。 | [DS1_055](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DS1_055.png) [VAN_DS1_055](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_DS1_055.png) |
| `darkshireAlchemist` | 夜色镇炼金师 | Darkshire Alchemist | 5 | 5/5 | 战吼： 恢复5点生命值。 | [OG_234](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_234.png) [WON_315](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_315.png) |
| `fenCreeper` | 沼泽爬行者 | Fen Creeper | 5 | 3/6 | 嘲讽 | [CS1_069](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS1_069.png) [VAN_CS1_069](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS1_069.png) |
| `flameLance` | 炎枪术 | Flame Lance | 5 | 法术 | 对一个随从造成25点伤害。 | [AT_001](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_001.png) [WON_341](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_341.png) |
| `ghostlyCharger` | 幽灵战马 | Ghostly Charger | 5 | 3/4 | 圣盾，突袭 | [GIL_545](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_545.png) |
| `grookFuMaster` | 功夫大师 | Grook Fu Master | 5 | 3/5 | 风怒 | [CFM_666](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_666.png) |
| `holyNova_vanilla` | 神圣新星 | Holy Nova | 5 | 法术 | 对所有敌人造成2点伤害，为所有友方角色恢复2点生命值。 | [VAN_CS1_112](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS1_112.png) |
| `nightblade` | 夜刃刺客 | Nightblade | 5 | 4/4 | 战吼：对敌方英雄造成3点伤害。 | [EX1_593](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_593.png) [VAN_EX1_593](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_593.png) |
| `pitFighter` | 格斗士 | Pit Fighter | 5 | 5/6 |  | [AT_101](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_101.png) |
| `powerWordTentacles` | 真言术：触 | Power Word: Tentacles | 5 | 法术 | 使一个随从获得+2/+6。 | [OG_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_094.png) |
| `psychOTron` | 闹闹机器人 | Psych-o-Tron | 5 | 3/4 | 嘲讽 圣盾 | [OG_145](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_145.png) |
| `rottenApplebaum` | 腐烂的苹果树 | Rotten Applebaum | 5 | 4/6 | 嘲讽。亡语：为你的英雄恢复6点生命值。 | [GIL_667](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_667.png) [CORE_GIL_667](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GIL_667.png) |
| `rustyRecycler` | 生锈的回收机器人 | Rusty Recycler | 5 | 2/6 | 嘲讽，吸血 | [BOT_050](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/BOT_050.png) |
| `saltyDog` | 熟练的水手 | Salty Dog | 5 | 7/4 |  | [GVG_070](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_070.png) |
| `shieldmaiden` | 盾甲侍女 | Shieldmaiden | 5 | 5/5 | 战吼： 获得5点护甲值。 | [GVG_053](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_053.png) [CORE_GVG_053](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_GVG_053.png) |
| `spectralKnight` | 鬼灵骑士 | Spectral Knight | 5 | 4/6 | 扰魔 | [FP1_008](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FP1_008.png) |
| `sprint` | 疾跑 | Sprint | 5 | 法术 | 抽四张牌。 | [CS2_077](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_077.png) [CORE_CS2_077](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_077.png) |
| `stormpikeCommando` | 雷矛特种兵 | Stormpike Commando | 5 | 4/2 | 战吼：造成2点伤害。 | [CS2_150](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_150.png) [VAN_CS2_150](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_150.png) |
| `stranglethornTiger` | 荆棘谷猛虎 | Stranglethorn Tiger | 5 | 5/5 | 潜行 | [CORE_EX1_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_028.png) [EX1_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_028.png) [VAN_EX1_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_028.png) |
| `troggGloomeater` | 穴居人食菌者 | Trogg Gloomeater | 5 | 1/5 | 嘲讽 剧毒 | [LOOT_315](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/LOOT_315.png) |
| `venomancer` | 制毒师 | Venomancer | 5 | 2/5 | 剧毒 | [ICC_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ICC_032.png) [CORE_ICC_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ICC_032.png) |
| `vilebroodSkitterer` | 邪巢诱捕蛛 | Vilebrood Skitterer | 5 | 1/3 | 剧毒，突袭 | [GIL_562](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_562.png) |
| `ancientOfBlossoms` | 远古之树 | Ancient of Blossoms | 6 | 3/8 | 嘲讽 | [CFM_854](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_854.png) |
| `archmage` | 大法师 | Archmage | 6 | 4/7 | 法术伤害+1 | [CS2_155](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_155.png) [VAN_CS2_155](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_155.png) |
| `argentCommander` | 银色指挥官 | Argent Commander | 6 | 4/2 | 冲锋 圣盾 | [EX1_067](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_067.png) [VAN_EX1_067](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_067.png) |
| `avengingWrath` | 复仇之怒 | Avenging Wrath | 6 | 法术 | 造成8点伤害，随机分配到所有敌人身上。 | [EX1_384](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_384.png) [VAN_EX1_384](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_384.png) |
| `blizzard` | 暴风雪 | Blizzard | 6 | 法术 | 对所有敌方随从造成2点伤害，并使其冻结。 | [CORE_CS2_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_028.png) [CS2_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_028.png) [VAN_CS2_028](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_028.png) |
| `boulderfistOgre` | 石拳食人魔 | Boulderfist Ogre | 6 | 6/7 |  | [Core_CS2_200](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/Core_CS2_200.png) [CS2_200](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_200.png) [VAN_CS2_200](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_200.png) |
| `evasiveWyrm` | 辟法巨龙 | Evasive Wyrm | 6 | 5/4 | 突袭。圣盾。扰魔 | [CORE_DRG_079](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_DRG_079.png) [DRG_079](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_079.png) |
| `evergreenStag` | 常青雄鹿 | Evergreen Stag | 6 | 6/7 | 扰魔。吸血。嘲讽 | [EDR_272](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EDR_272.png) |
| `felfirePotion` | 邪火药水 | Felfire Potion | 6 | 法术 | 对所有角色造成5点伤害。 | [CFM_094](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CFM_094.png) |
| `fireElemental` | 火元素 | Fire Elemental | 6 | 6/5 | 战吼：造成4点伤害。 | [CORE_CS2_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_042.png) [CS2_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_042.png) |
| `fireElemental_vanilla` | 火元素 | Fire Elemental | 6 | 6/5 | 战吼：造成3点伤害。 | [VAN_CS2_042](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_042.png) |
| `frostElemental` | 冰霜元素 | Frost Elemental | 6 | 5/5 | 战吼： 冻结一个角色。 | [EX1_283](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_283.png) [VAN_EX1_283](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_283.png) |
| `gyrocopter` | 旋翼机 | Gyrocopter | 6 | 4/5 | 突袭，风怒 | [DRG_061](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_061.png) |
| `holyFire` | 神圣之火 | Holy Fire | 6 | 法术 | 造成5点伤害。为你的英雄恢复5点生命值。 | [EX1_624](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_624.png) [VAN_EX1_624](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_624.png) |
| `judiciousJunior` | 踏实的大三学姐 | Judicious Junior | 6 | 4/9 | 吸血 | [SCH_712](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SCH_712.png) |
| `layOnHands` | 圣疗术 | Lay on Hands | 6 | 法术 | 恢复8点生命值，抽三张牌。 | [EX1_354](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_354.png) [WON_048](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WON_048.png) |
| `lordOfTheArena` | 竞技场主宰 | Lord of the Arena | 6 | 6/5 | 嘲讽 | [CS2_162](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_162.png) [VAN_CS2_162](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_162.png) |
| `maexxna` | 迈克斯纳 | Maexxna | 6 | 2/8 | 剧毒 | [FP1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/FP1_010.png) |
| `moonwell` | 月亮井 | Moonwell | 6 | 法术 | 对所有敌方角色造成4点伤害。为所有友方角色恢复4点生命值。 | [EDR_476](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EDR_476.png) |
| `priestessOfElune` | 艾露恩的女祭司 | Priestess of Elune | 6 | 5/4 | 战吼：为你的英雄恢复4点生命值。 | [EX1_583](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_583.png) [VAN_EX1_583](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_583.png) |
| `recklessRocketeer` | 鲁莽火箭兵 | Reckless Rocketeer | 6 | 5/2 | 冲锋 | [CS2_213](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_213.png) [VAN_CS2_213](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_213.png) |
| `sabretoothStalker` | 剑齿追猎者 | Sabretooth Stalker | 6 | 8/2 | 潜行 | [UNG_812](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_812.png) |
| `shieldOfAskara` | 阿斯卡拉之盾 | Shield of Askara | 6 | 4/8 | 嘲讽 吸血。圣盾 | [GDB_452](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GDB_452.png) |
| `silverfuryStalwart` | 银怒坚兵 | Silverfury Stalwart | 6 | 4/8 | 突袭。扰魔。嘲讽 | [RLK_602](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/RLK_602.png) |
| `starfire` | 星火术 | Starfire | 6 | 法术 | 造成5点伤害。抽一张牌。 | [EX1_173](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_173.png) [VAN_EX1_173](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_173.png) |
| `stoneDrake` | 岩石幼龙 | Stone Drake | 6 | 2/8 | 圣盾，嘲讽，吸血，扰魔。 | [DEEP_006](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DEEP_006.png) |
| `sunwalker` | 烈日行者 | Sunwalker | 6 | 4/5 | 嘲讽 圣盾 | [EX1_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_032.png) [VAN_EX1_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_032.png) |
| `violetWarden` | 紫罗兰典狱官 | Violet Warden | 6 | 4/7 | 嘲讽 法术伤害+1 | [DAL_096](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_096.png) |
| `windfuryHarpy` | 风怒鹰身人 | Windfury Harpy | 6 | 4/5 | 风怒 | [EX1_033](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_033.png) [VAN_EX1_033](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_033.png) |
| `amaniWarBear` | 阿曼尼战熊 | Amani War Bear | 7 | 5/7 | 突袭 嘲讽 | [TRL_550](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_550.png) |
| `bogCreeper` | 毒沼爬行者 | Bog Creeper | 7 | 6/8 | 嘲讽 | [OG_153](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_153.png) |
| `capturedJormungar` | 俘获的冰虫 | Captured Jormungar | 7 | 5/9 |  | [AT_102](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_102.png) |
| `coreHound` | 熔火恶犬 | Core Hound | 7 | 9/5 |  | [CS2_201](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_201.png) [VAN_CS2_201](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_201.png) |
| `evasiveDrakonid` | 辟法龙人 | Evasive Drakonid | 7 | 7/7 | 嘲讽。扰魔 | [DRG_310](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DRG_310.png) |
| `fearsomeDoomguard` | 恐怖末日守卫 | Fearsome Doomguard | 7 | 6/8 |  | [AT_020](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/AT_020.png) |
| `flamestrike` | 烈焰风暴 | Flamestrike | 7 | 法术 | 对所有敌方随从造成5点伤害。 | [CORE_CS2_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_032.png) [CS2_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_032.png) |
| `flamestrike_vanilla` | 烈焰风暴 | Flamestrike | 7 | 法术 | 对所有敌方随从造成4点伤害。 | [VAN_CS2_032](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_032.png) |
| `furiousEttin` | 暴怒的双头巨人 | Furious Ettin | 7 | 5/9 | 嘲讽 | [GIL_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_120.png) |
| `grotesqueDragonhawk` | 畸变的龙鹰 | Grotesque Dragonhawk | 7 | 5/5 | 风怒 | [OG_152](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_152.png) |
| `guardianOfKings` | 列王守卫 | Guardian of Kings | 7 | 5/7 | 嘲讽，战吼：为你的英雄恢复6点生命值。 | [CS2_088](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_088.png) [CORE_CS2_088](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_CS2_088.png) |
| `guardianOfKings_vanilla` | 列王守卫 | Guardian of Kings | 7 | 5/6 | 战吼：为你的英雄恢复6点生命值。 | [VAN_CS2_088](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_088.png) |
| `maskOfCthun` | 克苏恩面具 | Mask of C'Thun | 7 | 法术 | 造成10点伤害，随机分配到所有敌人身上。 | [DMF_103](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DMF_103.png) |
| `overflow` | 溢流 | Overflow | 7 | 法术 | 为所有角色恢复5点生命值。抽五张牌。 | [ULD_273](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_273.png) |
| `ravenholdtAssassin` | 拉文霍德刺客 | Ravenholdt Assassin | 7 | 7/5 | 潜行 | [CS2_161](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_161.png) [VAN_CS2_161](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_161.png) |
| `sprint_vanilla` | 疾跑 | Sprint | 7 | 法术 | 抽四张牌。 | [VAN_CS2_077](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_077.png) |
| `stormwatcher` | 风暴看守 | Stormwatcher | 7 | 4/8 | 风怒 | [UNG_813](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_813.png) [CORE_UNG_813](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_UNG_813.png) |
| `tripleSevens` | 三条七 | Triple Sevens | 7 | 法术 | 对一个随从造成7点伤害。抽7张牌。 | [WW_410](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/WW_410.png) |
| `tunnelBlaster` | 坑道爆破师 | Tunnel Blaster | 7 | 3/7 | 嘲讽，亡语：对所有随从造成3点伤害。 | [DAL_775](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_775.png) |
| `warGolem` | 作战傀儡 | War Golem | 7 | 7/7 |  | [CS2_186](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_186.png) [VAN_CS2_186](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_186.png) |
| `wastelandScorpid` | 废土巨蝎 | Wasteland Scorpid | 7 | 3/9 | 剧毒 | [ULD_194](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_194.png) |
| `alakirTheWindlord` | 风领主奥拉基尔 | Al'Akir the Windlord | 8 | 3/6 | 冲锋，圣盾，嘲讽，风怒 | [NEW1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/NEW1_010.png) [CORE_NEW1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_NEW1_010.png) |
| `alakirTheWindlord_vanilla` | 风领主奥拉基尔 | Al'Akir the Windlord | 8 | 3/5 | 冲锋，圣盾，嘲讽，风怒 | [VAN_NEW1_010](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_NEW1_010.png) |
| `anomalus` | 阿诺玛鲁斯 | Anomalus | 8 | 8/6 | 亡语：对所有随从造成8点伤害。 | [OG_120](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_120.png) |
| `derangedDoctor` | 癫狂的医生 | Deranged Doctor | 8 | 8/8 | 亡语：为你的英雄恢复8点生命值。 | [GIL_118](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GIL_118.png) |
| `eldritchHorror` | 惊骇恐魔 | Eldritch Horror | 8 | 6/10 |  | [OG_142](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_142.png) |
| `forceTankMax` | 强袭坦克 | Force-Tank MAX | 8 | 7/7 | 圣盾 | [GVG_079](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/GVG_079.png) |
| `ironbarkProtector` | 埃隆巴克保护者 | Ironbark Protector | 8 | 8/8 | 嘲讽 | [CS2_232](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CS2_232.png) [VAN_CS2_232](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_CS2_232.png) |
| `layOnHands_vanilla` | 圣疗术 | Lay on Hands | 8 | 法术 | 恢复8点生命值，抽三张牌。 | [VAN_EX1_354](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_354.png) |
| `moargForgefiend` | 莫尔葛熔魔 | Mo'arg Forgefiend | 8 | 8/8 | 嘲讽，亡语：获得8点护甲值。 | [CORE_SW_068](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_SW_068.png) [SW_068](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/SW_068.png) |
| `moshoggEnforcer` | 莫什奥格执行者 | Mosh'Ogg Enforcer | 8 | 2/14 | 嘲讽 圣盾 | [TRL_513](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TRL_513.png) |
| `octosari` | 八爪巨怪 | Octosari | 8 | 8/8 | 亡语：抽八张牌。 | [ULD_177](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_177.png) [CORE_ULD_177](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_ULD_177.png) |
| `pitCrocolisk` | 深坑鳄鱼 | Pit Crocolisk | 8 | 5/6 | 战吼：造成5点伤害。 | [ULD_190](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_190.png) |
| `tidalRevenant` | 潮汐亡魂 | Tidal Revenant | 8 | 5/8 | 战吼：造成5点伤害。获得8点护甲值。 | [TID_716](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TID_716.png) |
| `walkingFountain` | 活动喷泉 | Walking Fountain | 8 | 4/8 | 吸血，突袭，风怒 | [DAL_047](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/DAL_047.png) |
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
| `facelessBehemoth` | 无面巨兽 | Faceless Behemoth | 10 | 10/10 |  | [OG_141](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/OG_141.png) |
| `livingMonument` | 活化纪念碑 | Living Monument | 10 | 10/10 | 嘲讽 | [ULD_193](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/ULD_193.png) |
| `pyroblast` | 炎爆术 | Pyroblast | 10 | 法术 | 造成10点伤害。 | [EX1_279](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/EX1_279.png) [VAN_EX1_279](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/VAN_EX1_279.png) [CORE_EX1_279](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/CORE_EX1_279.png) |
| `tyrantus` | 泰拉图斯 | Tyrantus | 10 | 14/14 | 嘲讽。扰魔 | [UNG_852](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_852.png) |
| `ultrasaur` | 摩天龙 | Ultrasaur | 10 | 7/14 |  | [UNG_806](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/UNG_806.png) |
| `ultragigasaur` | 超巨摩天龙 | Ultragigasaur | 11 | 14/28 |  | [TLC_248](https://art.hearthstonejson.com/v1/render/latest/zhCN/512x/TLC_248.png) |
