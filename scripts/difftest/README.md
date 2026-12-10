# 差分测试：Lean 模型对照 ygopro-core

`YuGiOh/` 里的规则是手写的模型，残局定理只说明「在这个模型里」能不能赢。这里把同一个局面同时放进
Lean 模型和 [ygopro-core](https://github.com/Fluorohydride/ygopro-core)（社区的游戏王规则引擎，C++ 加每张卡一个
Lua 脚本），让两边走同样的动作，逐步比较，用来找模型和真实规则不一样的地方。

ygopro 也不是标准答案：它的脚本有时为了方便会加上卡面上没有的限制。所以每一条不一致都要再查卡的文本和
官方裁定（KONAMI 的卡片数据库 FAQ），才能判断是模型错了还是 ygopro 的写法不同（见下面的「结果」）。

## 怎么跑

```bash
scripts/difftest/setup.sh
```

下载并编译 ygopro-core、Lua 5.4，下载卡片脚本和卡片数据库，全部放在 `.difftest/`（git 忽略这个目录）。
提交都固定在 `setup.sh` 里，结果可以重现。需要 `git`、`curl`、`tar`、`sha256sum` 和 `g++`。

```bash
lake build ygodiff
```

编译 Lean 这一侧的程序（`.lake/build/bin/ygodiff`），它收集残局定理里的局面和打法，用 JSON 回答。

```bash
python3 scripts/difftest/compare.py
```

比较所有用例的打法。常用的选项：

* `--random N`：每个用例再跑 N 局随机对局（每一步从 Lean 的合法动作里随机选一个），`--steps` 是最长的步数，`--seed` 是种子；
* `--case 前缀`：只跑名字以它开头的用例（可以写多次）；`-v` 打印每一步双方的情况；
* `--play 动作 ...`：从 `--case` 选到的第一个用例开始，走给定的动作（写法和发现的不一致里打印的一样），用来重现一局随机对局；
* `--json 文件`：把所有发现的不一致（包括走到那里的每一步）写到文件里。

只需要 Python 3.10 以上的标准库。

## 许可证

ygopro-core 是 MIT 许可证。卡片脚本 [ygopro-scripts](https://github.com/Fluorohydride/ygopro-scripts) 是 **GPL-2.0**，
只在本地 `.difftest/` 里使用，不提交、不随本仓库分发；这个目录里的程序只是通过 ygopro-core 的 C 接口调用引擎，
不包含、不改写脚本。卡片数据库来自 [ygopro-database](https://github.com/mycard/ygopro-database)，同样只在本地使用。

## 结构

| 文件 | 内容 |
|---|---|
| `DiffTest/Cases.lean` | 编译时用元程序遍历 `YuGiOh.Puzzles` 里名字以 `puzzle` 开头的定理，把其中出现的每个 `State.run s as`、`State.isLethal s as`、`State.Wins s`、`State.hasWin s`（`s`、`as` 不含变量）收集成一个用例：初始局面和打法。新加的残局不用另外登记。`fakeCards` 找出局面里不在 `RealCards.lean` 里的假想卡（比如去掉了「1 回合 1 次」的游击风筝），这样的用例不比较 |
| `DiffTest/Json.lean` | 局面、动作转成 JSON；局面里带上所有合法动作（`candidates` 里 `step` 成功的那些） |
| `DiffTest/Main.lean` | `ygodiff`：一行一个 JSON 命令（`cases`、`load`、`step`、`line`、`back`） |
| `scripts/difftest/setup.sh` | 下载、编译 ygopro-core 和 Lua，下载脚本和卡片数据库 |
| `scripts/difftest/ocg.py` | 用 `ctypes` 调用 `libocgcore.so`：建立对局、读引擎发出的消息、回答引擎的问题、查询场上的卡 |
| `scripts/difftest/lean_side.py` | 启动 `ygodiff` 并收发 JSON；从 `RealCards.lean` 的注释里读出卡名对应的密码 |
| `scripts/difftest/compare.py` | 比较程序 |

## 怎么比

1. **摆局面**：Lean 的初始局面写成一段 Lua（`Debug.AddCard` 等），在 ygopro 里摆出同样的手卡、卡组（顺序一样，
   ygopro 不洗卡组）、墓地、额外卡组、场上的怪兽（表示形式、超量素材）、魔法陷阱卡（盖放或表侧表示、装备对象）。
   这回合特殊召唤的怪兽在 ygopro 里加上「不能改变表示形式」。已经通常召唤过、已经攻击过的局面不比较。
2. **翻译动作**：Lean 的每个动作翻译成对 ygopro 问题的回答：召唤、发动、攻击是对 `SELECT_IDLECMD`、`SELECT_BATTLECMD`、
   `SELECT_CHAIN` 的回答；解放、丢弃、对象、结算时选卡、融合素材按 Lean 动作里的编号找到 ygopro 里对应的卡来回答；
   放在哪一格、攻击还是守备表示也照 Lean 的来。
3. **比较选项**：两边对同一个问题时，比较行动的一方能做的事（按「做什么、哪张卡」比较）。
4. **比较场面**：两边都停在开放状态（没有连锁、没有响应窗口、回合玩家可以自由行动）时，比较基本分、手卡、卡组、
   墓地、除外的卡、额外卡组、怪兽（表示形式、攻击力、守备力、超量素材）、魔法陷阱卡。不一样就停下来。
5. **比较结果**：Lean 说回合玩家赢了（或者输了）的时候，ygopro 的对局也要正好结束、胜者一样。
   只是在中途检查局面的打法（`(s.run line).map ...`）停在伤害之前的话，Lean 一侧继续放弃优先权走到底再比。
6. **不合法的动作**：残局里证明「这样做不行」的打法，Lean 不允许那一步；比较程序看 ygopro 是否也不允许。

模型比 ygopro 粗的地方要对齐，不然后面每一步都会错开：

* ygopro 在更多的时点问玩家要不要发动（主要阶段结束时、战斗步骤、伤害步骤开始时、改变表示形式之后……）。
  Lean 没有的时点，双方都放弃，记一条「ygopro 才有的选项」（有可以发动的卡的话）。
* ygopro 自己发动必发效果，不问玩家；比较程序在 ygopro 的消息里找到这次发动，对上 Lean 的动作。
  Lean 里这个效果是选发、而 Lean 一侧没有发动的话，记一条「必发」并停下来。Lean 里必发的诱发即时效果（死灵骑士）
  是没有「放弃」的那一步唯一能做的事，不算作「Lean 才有的选项」。
* 连锁结算之后 ygopro 会再问一次（`TIMING_CHAIN_END`）：对应 Lean 里同一个响应窗口重新开始。
* 攻击对象离场之后 ygopro 问要不要重新选择攻击对象；模型里这次攻击就结束（`Basic.lean` 里写明的简化），回答「不」。

## 结果

改正下面「模型错了」的四处之后：用例 344 个（打法 130 条，其余是只有局面的）。打法：101 条两边一致走完，
23 条 Lean 不允许的那一步 ygopro 也不允许，2 条 Lean 不允许放弃必发效果、ygopro 自己发动了没有问
（`puzzle19_mandatory`、`puzzle32_forced`），1 条因为局面里已经通常召唤过而没有比较，3 条因为第 5 条
（月之书和死灵骑士）停下来。随机对局（每个用例 5 局，最多 80 步，种子 3，连同打法）：1850 局里 1772 局一致走完，
7 局因为第 5 条停下来，46 局没有比较（假想的卡、已经通常召唤过）；剩下的记录都是「ygopro 才有的选项」（下面的简化）
和重新选择攻击对象。

改正之前：用例 339 个、打法 128 条，98 条一致走完，7 条停下来；随机对局 1823 局里 1643 局一致走完，112 局停下来。

### 模型错了（有卡的文本或官方裁定为证，都已经改正）

1. **魔法石采掘、魔法再生：墓地里一开始没有魔法卡就不能发动。** 模型是「先支付代价再选对象」，所以作为代价丢弃的魔法卡
   也能当对象，墓地里原来没有魔法卡也能发动。官方数据库的补充说明：「自分の墓地の魔法カードが1枚もない場合、
   「魔法石の採掘」を発動する事自体ができません。」（[魔法石の採掘 の補足情報](https://www.db.yugioh-card.com/yugiohdb/faq_search.action?ope=4&request_locale=ja&cid=5688)，
   也见 [ygocdb](https://ygocdb.com/faq/17517)、[遊戯王ラッシュデュエルWiki](https://rush.yugioh-wiki.net/?%E3%80%8A%E9%AD%94%E6%B3%95%E7%9F%B3%E3%81%AE%E6%8E%A1%E6%8E%98%E3%80%8B=)）；
   发动之后，丢弃的魔法卡还是可以选作对象。ygopro 也是这样。
   影响：残局 71 整道题（`puzzle71_line`、`puzzle71_wins` 在真实规则下不成立：墓地是空的，魔法石采掘根本发动不了）；
   `puzzle72_wrong_order` 的前提（先发动魔法再生）在真实规则下不合法。`puzzle72_wins` 不受影响（那时墓地里已经有死者苏生）。
   **改正**：发动之前墓地里要有满足条件的卡（`State.costFirstOk`、`State.recover_needs_target`），之后照样先支付代价再选对象；
   残局 71 改成墓地里先有一张火球（`puzzle71_empty_grave`：墓地是空的话发动不了），`puzzle72_wrong_order` 改成「发动不了」。
2. **死灵骑士的效果是必发的。** 卡的文本是「このカードをリリースして**発動する**」（不是「発動できる」），ygopro 里是
   `EFFECT_TYPE_QUICK_F`。模型把它当作选发。场上有表侧表示的死灵骑士时，怪兽效果一发动它就必须发动。
   影响：残局 32、33、35 里死灵骑士的控制者可以选择不发动；对手的死灵骑士只会让对手的选择更少（`Wins` 的结论不受影响），
   自己的死灵骑士（残局 32）和 `¬ Wins` 的结论要重新检查。
   **改正**：`QuickAbility.forced`；有优先权的一方能发动必发的诱发即时效果时只能发动它（`State.mustQuick`、`State.must_quick`）。
   残局 32、33、35 的结论都没有变（`puzzle32_forced`：对手发动栗子球之后自己不能放弃）。
3. **魔宫的贿赂、无偿交换：对方不能抽卡（卡组是空的）时不能发动。** 官方 FAQ：「相手のデッキが０枚の場合など、
   相手がデッキからカードをドローできない状況では発動できません。」（魔宫的贿赂，[ygocdb 转载的 FAQ 7027](https://ygocdb.com/card/77538567)，
   [KONAMI 原文](https://www.db.yugioh-card.com/yugiohdb/faq_search.action?ope=5&fid=7027&keyword=&tag=-1&request_locale=ja)）；
   「相手のデッキの枚数が0枚の場合、自分は「無償交換」を発動する事はできません。」（无偿交换，[ygocdb 转载的 FAQ 23549](https://ygocdb.com/card/96404912)，
   [KONAMI 原文](https://www.db.yugioh-card.com/yugiohdb/faq_search.action?ope=5&fid=23549&keyword=&tag=-1&request_locale=ja)）。
   模型允许发动，抽卡时卡组是空的就不抽。
   影响：`puzzle12_empty_deck`（卡组是空的话 1200 赢不了）和 `puzzle34_empty_deck`（卡组是空的话 1 点伤害也打不出）
   在真实规则下不成立：对手发动不了贿赂、无偿交换，手卡的伤害（1500）、加农炮兵的伤害就打得出来。
   **改正**：发动时对方卡组要有卡（`State.refFor_bribe_empty`）；两条定理改成 1500 能赢、1501 不能赢。
4. **栗子球只能在自己要受到战斗伤害的伤害计算时发动。** 卡的文本：「对方怪兽的攻击要让自己受到战斗伤害的伤害计算时」；
   ygopro 的条件是 `Duel.GetBattleDamage(tp)>0`。模型里自己的怪兽被攻击、自己不受伤害时也能发动（什么都不做）。
   多出来的只是对手白白丢掉栗子球的选择。
   **改正**：发动条件是按现在的数值进行伤害计算的话自己的基本分会减少（`State.takesBattleDamage`、
   `State.refFor_noBattleDamage`）。

### ygopro 和模型不一样，没有直接的官方裁定，改成和 ygopro 一样

5. **「这个卡名的卡 1 回合只能发动 1 张」的卡的发动被无效：** ygopro 不算这一次（`EFFECT_COUNT_CODE_OATH`：
   发动被无效时把次数还回来），还能再发动同名卡；模型原来算（「发动时记下卡名，被无效也算」）。
   官方 Q&A 里没有直接回答这一点的（篝火、强欲而谦虚之壶、强欲而贪欲之壶的 Q&A 都没有），最接近的是
   「限制魔法・陷阱卡发动次数的效果」适用的时候，魔法・陷阱卡的发动被无效的那一回合还能再发动一次
   （[fid 11730](https://www.db.yugioh-card.com/yugiohdb/faq_search.action?ope=5&fid=11730&request_locale=ja)：
   「…自分の魔法・罠カードの発動を無効にされたターンに、自分はもう１度魔法・罠カードを発動できます。」）。
   玩家之间通常也是这样理解的（怪兽效果的「1 回合只能使用 1 次」则是被无效也算用过）。
   影响：残局 50（`puzzle50_twice`：两张篝火对魔法干扰阵连 1 点伤害也打不出）在 ygopro 里不成立：
   第一张被无效之后第二张还能发动。
   **改正**：发动被无效的一环离开连锁时，去掉发动时记下的卡名（`State.skipLink`、`State.resolveBody_negated_once`）。
   残局 50 改成两张篝火 1850 能赢（`puzzle50_wins`、`puzzle50_negated`；第一张结算了的话第二张还是发动不了：
   `puzzle50_resolved`），篝火和增援只能打出 1800（`puzzle50_reinforcement`）。残局 51 的结论没有变。

### ygopro 和模型不一样，没有找到官方裁定

6. **月之书把正在被死灵骑士无效的怪兽变成里侧表示：** ygopro 照样破坏它（变成里侧表示不切断和那次发动的关系）；
   模型里它不会被破坏。残局 35（`puzzle35_save_line` 等）用的是模型的处理。
7. **攻击宣言时被六芒星之咒缚、超重力网束缚的攻击怪兽：** ygopro 中止这次攻击（攻击怪兽「不能攻击」了）；模型里这次攻击继续。
8. **主要阶段 2 发动威吓之咆哮：** ygopro 的脚本不允许（卡的文本里没有这个限制）；模型允许。对结果没有影响。

### 模型的简化（已知，不算错误）

* 对手在开放状态下没有行动的机会：ygopro 在改变表示形式之后、主要阶段结束时、战斗步骤结束时、连锁结算之后都会问对手。
* 战斗步骤、伤害步骤开始时这两个时点：ygopro 里突进、瞬间融合也能在这些时点发动，模型里只有宣言攻击时和伤害计算前。
* 正在连锁上发动的魔法陷阱卡不在场上：ygopro 里可以用旋风把正在发动的神圣防护罩、传说之剑破坏（神圣防护罩照样结算，
  传说之剑就不装备了），模型里选不到它们。
* 攻击对象离场之后不重新选择攻击对象（`Basic.lean`）。
* 优先权的顺序：回合玩家自己发动之后，ygopro 先问回合玩家，模型先给对手。两边的选择一样，只是顺序不同。
  必发的诱发即时效果也一样：自己发动怪兽的效果、自己场上有死灵骑士的话，ygopro 立刻把死灵骑士加入连锁，
  模型里对手先得到优先权，对手放弃之后自己必须发动死灵骑士（对手先连锁了别的卡的话，死灵骑士的时点就过了）。
