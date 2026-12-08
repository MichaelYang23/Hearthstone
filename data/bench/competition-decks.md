# 比赛的预组卡组能不能搬进来

[Hearthstone AI Competition](https://hearthstoneai.github.io) 的「预组卡组」赛道用一组固定的卡组
（2020 年是 9 套）。如果能把这些卡组搬进来，就能和论文里的数字直接对照。结论：**搬不了**，每套只有 10 到 15 张牌（共 30 张）能表示。

## 卡组从哪来

* 6 套的牌表：arXiv:2410.19681 的附录表 A.6，和比赛网站上一个 2020 年参赛程序的源代码
  （[PremadeDeckPlaying2020.zip](https://hearthstoneai.github.io/files/bots/PremadeDeckPlaying2020.zip)）。
* 另外 3 套（猎人、德鲁伊、牧师）没找到公开的牌表。

## 能表示多少张

`python3 scripts/check_competition_decks.py` 逐张查 `Hearthstone/RealCards.lean` 里有没有这张牌：

| 卡组 | 能表示的牌（共 30 张） |
|---|---|
| Aggro Pirate Warrior | 10 |
| Midrange Jade Shaman | 10 |
| Reno Kazakus Mage | 11 |
| Midrange Buff Paladin | 11 |
| Miracle Pirate Rogue | 15 |
| Zoo Discard Warlock | 15 |

缺的牌大多用到这里还没有的机制：从牌库里召唤（帕奇斯）、按种族或卡组构成判断条件（海盗、「牌库里没有重复的牌」的雷诺）、
越用越大的召唤物（青玉）、自己组合药水（卡扎库斯）、弃牌（术士）、变形（妖术、变形术）、把随从移回手牌（闷棍）、
「每打出一张牌」之类的触发等。具体每张缺哪个机制没有逐张核对。用缺牌的卡组打出来的胜率和论文里的数字没法比，所以没有搬。

## 那怎么和文献对照

改成把文献里的**做法**搬进来、在这里的八套牌上比：`dla` 是 2020 年预组卡组赛道冠军的动态深度前瞻，
照着冠军的源代码重写（`Sim.lean` 的 `dlaTurn`）；`wdla` 是同样的搜索换成这个项目的局面评估。
预注册的对局见 `PREREG.md`。
