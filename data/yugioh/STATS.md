# 游戏王卡牌数据统计

**由 `scripts/import_yugioh.py` 生成，请不要手动修改。**

数据日期 2026-12-05：14472 张卡（OCG/TCG，含尚未发售的预发布卡），241 个衍生物（token）。

## 卡牌种类

| 种类 | 张数 |
|---|---|
| Effect Monster (main deck) | 6353 |
| Normal Trap | 1349 |
| Normal Spell | 1099 |
| Normal Monster | 707 |
| Xyz Monster | 608 |
| Fusion Monster | 591 |
| Quick-Play Spell | 582 |
| Continuous Trap | 574 |
| Synchro Monster | 545 |
| Continuous Spell | 526 |
| Link Monster | 480 |
| Field Spell | 348 |
| Equip Spell | 283 |
| Counter Trap | 182 |
| Ritual Monster | 161 |
| Ritual Spell | 84 |

怪兽卡的其他类型（一张卡可以有多个）：

| 类型 | 张数 |
|---|---|
| Tuner | 613 |
| Pendulum | 392 |
| Flip | 165 |
| Gemini | 45 |
| Spirit | 42 |
| Union | 40 |
| Toon | 18 |

## 数据完整度

| 项目 | 张数 |
|---|---|
| 有密码（password） | 14394 |
| 有英文名 / 日文名 / 简体中文名（中文来自百鸽） | 14472 / 14433 / 14411 |
| 有英文 / 简体中文效果文本 | 14464 / 14411 |
| 有 Project Ignis 的 Lua 效果脚本 | 13560 |
| 其中：非通常怪兽的卡（需要脚本） | 13560 / 13784 |
| 有效果分类（categories） | 10689 |
| 有字段（archetype） | 9631 |

## 效果文本长度（英文，字符数）

| 范围 | 中位数 | 平均 | 90% 分位 | 最长 |
|---|---|---|---|---|
| 非通常怪兽的卡 | 328.0 | 325 | 522 | 963 |

## 效果分类（Project Ignis 给每张卡标的 32 个分类）

相当于炉石数据里的机制标签，可以用来挑选先实现哪些效果。

| 分类 | 张数 |
|---|---|
| Destroy Monster | 1213 |
| Destroy S/T | 720 |
| Destroy Deck | 445 |
| Destroy Hand | 245 |
| Send to GY | 42 |
| Send to Hand | 1646 |
| Send to Deck | 481 |
| Banish | 1222 |
| Draw | 793 |
| Search | 1430 |
| Change ATK/DEF | 411 |
| Change Level/Rank | 402 |
| Position | 415 |
| Piercing | 184 |
| Direct Attack | 178 |
| Multi Attack | 249 |
| Negate Activation | 407 |
| Negate Effect | 780 |
| Damage LP | 755 |
| Recover LP | 244 |
| Special Summon | 5432 |
| Non-effect | 30 |
| Token-related | 182 |
| Fusion-related | 496 |
| Ritual-related | 176 |
| Synchro-related | 367 |
| Xyz-related | 409 |
| Link-related | 263 |
| Counter-related | 299 |
| Gamble | 117 |
| Control | 179 |
| Move Zones | 79 |

## 禁限卡表

- TCG：Not yet released 413，Forbidden 156，Limited 93，Semi-Limited 7
- OCG：Limited 95，Forbidden 94，Not yet released 86，Semi-Limited 13
