# 游戏王：Lean 模型覆盖了哪些真实卡牌

**由 `scripts/import_yugioh.py generate` 生成，请不要手动修改。**

数据日期 2026-12-05。`YuGiOh/RealCards.lean` 收录了 726 张卡，占全部 14470 张卡（同一张卡的不同密码算一张）的 5.0%。只收录模型能**精确**表示的卡：判断标准是英文效果文本，而不是人工挑选。

## 收录的卡

| 种类 | 收录 | 这一种类共有 | 条件 |
|---|---|---|---|
| 通常怪兽 | 687 | 706 | 不含灵摆怪兽（灵摆效果和灵摆召唤还没有建模） |
| 效果怪兽 | 20 | 6353 | 效果文本的每一句都是贯穿 / 直接攻击 / 两次攻击的固定写法 |
| 通常魔法、速攻魔法 | 19 | 1680 | 效果文本整段符合一个模板 |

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

### 魔法卡

| 卡名 | 英文名 | 种类 | `Effect` |
|---|---|---|---|
| 一骑加势 | Back-Up Rider | 通常 | `.pump 1500` |
| 蓝色药剂 | Blue Medicine | 通常 | `.gainLP 400` |
| 月之书 | Book of Moon | 速攻 | `.toFaceDown` |
| 黑洞 | Dark Hole | 通常 | `.destroyMonsters true true` |
| 治疗之神 迪安·凯特 | Dian Keto the Cure Master | 通常 | `.gainLP 1000` |
| 火刑 | Final Flame | 通常 | `.damage 600 0` |
| 哥布林的秘药 | Goblin's Secret Remedy | 通常 | `.gainLP 600` |
| 火球 | Hinotama | 通常 | `.damage 500 0` |
| 死者苏生 | Monster Reborn | 通常 | `.reborn` |
| 昼夜的大火灾 | Ookazi | 通常 | `.damage 800 0` |
| 强欲之壶 | Pot of Greed | 通常 | `.draw 2` |
| 雷击 | Raigeki | 通常 | `.destroyMonsters false true` |
| 雷鸣 | Raimei | 通常 | `.damage 300 0` |
| 红色药剂 | Red Medicine | 通常 | `.gainLP 500` |
| 突进 | Rush Recklessly | 速攻 | `.pump 700` |
| 天使的鲜血 | Soul of the Pure | 通常 | `.gainLP 800` |
| 火星 | Sparks | 通常 | `.damage 200 0` |
| 『守备』封禁 | Stop Defense | 通常 | `.toAttack` |
| 火炎地狱 | Tremendous Fire | 通常 | `.damage 1000 500` |

## 还没有覆盖的卡，缺的是什么

这一阶段只建模了回合玩家的一个回合，而且对手不能响应。下面这些机制加进模型之后，可以覆盖更多的卡：

| 缺少的机制 | 涉及的卡 |
|---|---|
| 连锁和对手的响应（陷阱卡、手坑、速攻魔法的连锁） | 陷阱卡 2105 张 |
| 魔法与陷阱区（永续、装备、场地魔法） | 1157 张 |
| 额外卡组的召唤（融合、同调、超量、连接） | 2224 张 |
| 仪式召唤 | 245 张 |
| 灵摆 | 392 张 |
| 其他效果怪兽的效果（诱发、起动、永续效果……） | 6333 张 |
