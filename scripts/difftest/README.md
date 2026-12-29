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

* `--random N`：每个用例再跑 N 局随机对局（每一步从 Lean 的合法动作里随机选一个），`--steps` 是最长的步数，`--seed` 是种子；每个用例用自己的随机数（种子加上用例的名字），新加残局不会改变别的用例的随机对局；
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
| `DiffTest/Cases.lean` | 编译时用元程序遍历 `YuGiOh.Puzzles` 里名字以 `puzzle` 开头的定理，把其中出现的每个 `State.run s as`、`State.isLethal s as`、`State.Wins s`、`State.hasWin s`（`s`、`as` 不含变量）收集成一个用例：初始局面和打法。定理里用 `let` 写的局面把 `let` 的值代进去再收集一遍，接在这条定理别的用例后面。新加的残局不用另外登记。用例有两千多个，每 256 个放在一个定义里（`casesPart0`、`casesPart1`……，`cases` 把它们连起来：放在一个定义里的话编译时递归层数超过上限）。`fakeCards` 找出局面里不在 `RealCards.lean` 里的假想卡（比如去掉了「1 回合 1 次」的游击风筝），这样的用例不比较；`standIns` 是导入不了、在残局里照着数值写出来的真卡（我我我守卫者、治安战警队 拔刃者，残局里用不到它们的效果），当作真卡比较 |
| `DiffTest/Json.lean` | 局面、动作转成 JSON；局面里带上所有合法动作（`candidates` 里 `step` 成功的那些），连锁的每一环带上现在结算到它的话要不要停下来选卡（`"chooses"`，`State.needsChoice` 里的 `canChoose`），攻击的步骤多了伤害步骤开始时（`"started"`）；「从以下效果选择 1 个发动」的卡（`Card.alt`）的发动加上第几个效果（`"mode"`，第 1 个是 0）和那个效果的对象（`Target.split`） |
| `DiffTest/Main.lean` | `ygodiff`：一行一个 JSON 命令（`cases`、`load`、`step`、`line`、`back`） |
| `scripts/difftest/setup.sh` | 下载、编译 ygopro-core 和 Lua，下载脚本和卡片数据库 |
| `scripts/difftest/ocg.py` | 用 `ctypes` 调用 `libocgcore.so`：建立对局、读引擎发出的消息、回答引擎的问题、查询场上的卡 |
| `scripts/difftest/lean_side.py` | 启动 `ygodiff` 并收发 JSON；从 `RealCards.lean`（和 `YuGiOh/Puzzles/` 里的 `standIns`）的注释里读出卡名对应的密码 |
| `scripts/difftest/compare.py` | 比较程序 |

## 怎么比

1. **摆局面**：Lean 的初始局面写成一段 Lua（`Debug.AddCard` 等），在 ygopro 里摆出同样的手卡、卡组（顺序一样，
   ygopro 不洗卡组）、墓地、额外卡组、场上的怪兽（表示形式、超量素材）、魔法陷阱卡（盖放或表侧表示、装备对象）。
   回合玩家的准备阶段跳过（`EFFECT_SKIP_SP`）：残局从主要阶段 1 开始，不跳过的话命运女郎·厄希这样的准备阶段的效果会先发动。
   灵摆区的卡（魔法与陷阱区里表侧表示的灵摆怪兽卡，最多两张）用 `LOCATION_PZONE` 摆在最左和最右的魔法与陷阱区，
   额外卡组里表侧表示的灵摆怪兽表侧表示加入额外卡组。
   这回合特殊召唤的怪兽在 ygopro 里加上「不能改变表示形式」。回合玩家已经通常召唤（或者盖放）过的话，在 ygopro 里
   加上到结束阶段为止的「不能通常召唤」「不能盖放怪兽」（`EFFECT_CANNOT_SUMMON`、`EFFECT_CANNOT_MSET`；ygopro 在回合开始时
   把通常召唤的次数清零，摆局面时加上的次数留不下来）。已经表侧表示通常召唤或者反转召唤过、已经攻击过、已经特殊召唤过或者有
   「发动的回合，自己不能……」的限制的局面、这回合灵摆召唤过或者结算过金满之壶的局面不比较（ygopro 里摆不出这回合做过的事）。
   装备魔法用 `Debug.PreEquip` 装备上；过早的埋葬、再融合这样发动结算时才给自己加上装备对象的限制（`EFFECT_EQUIP_LIMIT`）的
   装备魔法，摆局面时也加上同样的限制（只能装备那只怪兽），不然 ygopro 立刻按规则把它破坏。
   墓地、除外状态的仪式怪兽和额外卡组的怪兽按 Lean 的 `Card.proper` 决定是不是正规召唤过（`Debug.AddCard` 的最后一个参数，
   `STATUS_PROC_COMPLETE`），别的卡照旧都算正规召唤过。
   摆在墓地里的卡在 ygopro 里的 `GetTurnID()` 是 0，都不是「这回合送去墓地的」（`aux.exccon`）；Lean 的初始局面里有墓地发动的效果的卡
   也要是回合开始时就在墓地里的（`Card.old`，`State.setup` 设好），不是的话不比较。
2. **翻译动作**：Lean 的每个动作翻译成对 ygopro 问题的回答：召唤、发动、攻击是对 `SELECT_IDLECMD`、`SELECT_BATTLECMD`、
   `SELECT_CHAIN` 的回答；解放、丢弃（或者除外）手卡的代价、除外墓地的卡的代价、对象、结算时选卡、融合素材按 Lean 动作里的编号找到 ygopro 里对应的卡来回答；
   放在哪一格、攻击还是守备表示也照 Lean 的来。
   以复数的卡为对象的发动（`Target.cards`，场上的位置的列表）：差分测试的 Lean 程序在动作里写出每个对象的编号和卡名
   （`"targetIds"`、`"targetNames"`），ygopro 一次问几张（双龙卷的 `SelectTarget(…,1,2,e:GetHandler())`）还是分几次问
   （二重旋风先问自己的、再问对方的），比较程序都按卡找。
   以墓地的几张卡为对象的发动（`Target.graves`，双方墓地的位置的列表）：动作里写出双方墓地的编号（`"mine"`、`"opp"`），
   比较程序换成卡名，在 ygopro 给的墓地的卡里一张一张找。
   灵摆召唤是左边灵摆区那张卡在 `SELECT_IDLECMD` 里的特殊召唤（`spsummon`，ygopro 的灵摆召唤是灵摆区的卡的召唤手续
   `EFFECT_SPSUMMON_PROC_G`）；召唤哪几只按 Lean 动作一张一张选（`SELECT_UNSELECT_CARD`）。之后 ygopro 一只一只地问
   放在哪一格、什么表示形式：问格子之前的提示写着卡名，能选额外怪兽区的那一问是额外卡组的那只。
   把灵摆怪兽卡发动到灵摆区（`scale`）是那张手卡在 `SELECT_IDLECMD` 里的发动（`activate`，ygopro 的灵摆怪兽卡在手卡有
   一个 `EFFECT_TYPE_ACTIVATE` 的效果）；之后 ygopro 只让它放在最左或最右的魔法与陷阱区。模型不分哪两格是灵摆区，
   所以摆局面和回答「放在哪一格」时，别的魔法陷阱卡都先放在中间的三格，把两边留给灵摆区。
   仪式召唤（结算时选的 `ritual`）：ygopro 先问仪式怪兽（`SELECT_CARD`），再一张一张地问解放的怪兽
   （`SELECT_UNSELECT_CARD`，procedure.lua 的 `Group.SelectSubGroup`），最后问表示形式。
   召唤规则的特殊召唤（`proc`）是那张手卡在 `SELECT_IDLECMD` 里的特殊召唤（`spsummon`，卡的脚本里的 `EFFECT_SPSUMMON_PROC`）；
   Lean 动作里代价的编号按 `"costKind"` 找卡：`"discard"` 是手卡（诡术师），`"tribute"` 是自己场上的怪兽（触腕鲨），
   `"banish"` 是自己墓地的卡（因菲尔诺、恶魔铲土虫）。
   起动效果（`ignite`）也带 `"costKind"`：`"discard"` 的话代价的编号是手卡（贤者 喀戎），别的是自己场上的怪兽或者超量素材。
   场上的魔法陷阱卡自己的效果（`activateField`）是那张卡在 `SELECT_IDLECMD`、`SELECT_BATTLECMD`、`SELECT_CHAIN` 里的发动，几个效果按说明的顺序认；代价和对象的编号
   是支付代价之后的。盖放的永续陷阱发动的同时用效果的话，先发动那张卡，再对「现在使用效果吗」（`SELECT_EFFECTYN`，说明 94）回答「是」；只发动卡的话回答「否」。
   场上的魔法陷阱卡的诱发效果（`trigger`）是 `SELECT_CHAIN`、`SELECT_EFFECTYN` 里那张卡的发动；必须发动的由 ygopro 自己先放上连锁。Lean 一次只放弃一个可以不发动的，
   ygopro 一次放弃全部，所以还有别的能发动时先不回答，记下来，再问到同样的卡时替它回答「不发动」。没有人能连锁的话，ygopro 处理完一条连锁马上开始下一条：
   Lean 还在为上一条连锁放弃行动时，不拿它和 ygopro 下一条连锁的问题比较。
   把自己特殊召唤的效果（`rise`）是那张手卡或者墓地的卡在 `SELECT_IDLECMD` 里的发动；代价和对象的编号都不算这张卡自己。Lean 动作的代价的卡比 ygopro
   要的少的话，记成「两边都不允许」。
   墓地发动的效果（`activateGrave`）是那张墓地的卡在 `SELECT_IDLECMD`、`SELECT_BATTLECMD` 或者 `SELECT_CHAIN` 里的发动
   （`"idx"` 是 Lean 一侧墓地的编号）；`"cost"` 是另外丢弃的手卡（月华香）。之后的计划先把这张卡从墓地拿走（`aux.bfgcost`
   把它除外），再丢弃手卡、送去墓地。
3. **比较选项**：两边对同一个问题时，比较行动的一方能做的事（按「做什么、哪张卡」比较）。
   攻击的选项只比哪些怪兽能攻击；攻击对象另外比：Lean 动作攻击对方的怪兽、ygopro 问攻击对象（`SELECT_CARD`）时，
   核对 ygopro 给的卡和 Lean 一侧这只怪兽能攻击的对方怪兽一样（`field::get_attack_target` 不给「不能选择为攻击对象」的怪兽），
   不一样记一条「攻击对象」。能不能直接攻击也这样比：这时 ygopro 先问要不要直接攻击（`SELECT_YESNO`，desc 31：
   `field::get_attack_target` 算出这只怪兽在对方场上有怪兽时也可以直接攻击，`EFFECT_DIRECT_ATTACK`）的话，Lean 一侧这只怪兽
   也要能直接攻击；ygopro 不问、直接问攻击对象的话，Lean 一侧也不能直接攻击；不一样记一条「直接攻击」。
4. **比较场面**：两边都停在开放状态（没有连锁、没有响应窗口、回合玩家可以自由行动）时，比较基本分、手卡、卡组、
   墓地、除外的卡、额外卡组（里侧表示的和表侧表示的分开比）、怪兽（表示形式、等级、攻击力、守备力、超量素材）、魔法陷阱卡。不一样就停下来。
5. **比较结果**：Lean 说回合玩家赢了（或者输了）的时候，ygopro 的对局也要正好结束、胜者一样。
   只是在中途检查局面的打法（`(s.run line).map ...`）停在伤害之前的话，Lean 一侧继续放弃优先权走到底再比。
6. **不合法的动作**：残局里证明「这样做不行」的打法，Lean 不允许那一步；比较程序看 ygopro 是否也不允许。
   不合法的动作不在合法动作的列表里，Lean 一侧在回答「不合法」时照现在的局面写出这个动作（代价的编号是手卡、怪兽还是墓地的卡：
   `"tributeCost"`、`"costKind"`、`"graveCost"`；代价是解放怪兽、以场上的卡为对象的话还有那张卡的 `"targetId"`、`"targetName"`）。
   召唤规则的特殊召唤固定了表示形式的话（`SPSUM_PARAM`），ygopro 不问表示形式：
   Lean 动作要的是另一种表示形式的话，ygopro 也做不到。代价是解放怪兽、Lean 动作要解放的怪兽 ygopro 不给的话
   （电脑网交叉清除只能解放电子界族怪兽），比较程序不回答这一问（不拿后面的对象去回答），记为「两边都不允许」。
   以复数的卡为对象的发动：Lean 动作的对象比 ygopro 要的少（神鸟攻击要正好 2 张）、或者里面有 ygopro 不给的卡
   （双龙卷以怪兽为对象）的话，比较程序也不回答，记为「两边都不允许」；只是顺序和一个合法动作不同的对象
   （模型里条件相同的对象只算从小到大的一种，`ascSame`；ygopro 的对象是一组卡，不分顺序）直接记为「两边都不允许」。
   以墓地的几张卡为对象的发动（`Target.graves`）也一样：有 ygopro 不给的卡、一张也不选（ygopro 至少要选 1 张）、
   只是顺序不同的选法都记为「两边都不允许」。
   任意数量特殊召唤（鬣狗，`Target.many`）也一样：只是顺序不同的选法直接记为「两边都不允许」；Lean 动作选的张数比 ygopro
   给的上限（空位数）多的话比较程序不回答；固定了表示形式的特殊召唤（巨型病毒、迅捷鼯鼠）ygopro 不问表示形式，
   Lean 动作要的是另一种表示形式的话 ygopro 也做不到。

模型比 ygopro 粗的地方要对齐，不然后面每一步都会错开：

* ygopro 在更多的时点问玩家要不要发动（主要阶段结束时、战斗步骤、伤害步骤开始时、改变表示形式之后……）。
  Lean 没有的时点，双方都放弃，记一条「ygopro 才有的选项」（有可以发动的卡的话）。
* ygopro 自己发动必发效果，不问玩家；比较程序在 ygopro 的消息里找到这次发动，对上 Lean 的动作。
  Lean 里这个效果是选发、而 Lean 一侧没有发动的话，记一条「必发」并停下来。Lean 里必发的诱发即时效果（死灵骑士）
  是没有「放弃」的那一步唯一能做的事，不算作「Lean 才有的选项」。必发的反转效果（剑之女王、死亡树熊）被 ygopro
  放上连锁之后，发动的一方手里还有能连锁的卡的话，ygopro 接着问他要不要连锁（`SELECT_CHAIN`）：Lean 一侧的
  `Action.trigger` 这时也到 ygopro 的消息里找那次发动，两边的选项等 Lean 一侧发动之后再比较。
* 连锁结算之后 ygopro 会再问一次（`TIMING_CHAIN_END`）：对应 Lean 里同一个响应窗口重新开始。
* 攻击宣言之后对方场上的怪兽变了的话，两边都重新选择攻击对象（`State.replay`，ygopro 问 desc 30）：按 Lean 的动作回答，
  选原来的攻击对象、换一个，或者停止攻击。
* ygopro 的脚本用 `Duel.GetFirstMatchingCard` 的话，ygopro 自己取第一张符合条件的卡，不问选哪一张（氢素龙：能选的都是同名卡）；
  模型里结算时照常由玩家选卡（`Action.choose`）。ygopro 结算到这一环、问特殊召唤的表示形式时，Lean 这边的这一环要选卡
  （`"chooses"`）、这一步又还没有选过卡的话，比较程序先不回答，等 Lean 一侧选了卡，核对卡名一样，再按 Lean 选的表示形式回答。
  ygopro 里对方没有能连锁的卡时，连锁在 Lean 一侧双方放弃之前就结算了，所以要看 ygopro 正在结算的是哪一环（`CHAIN_SOLVING`），
  不能只看 Lean 一侧是不是停在选卡；必发的诱发效果（骷髅骑士）在 Lean 一侧发动之前 ygopro 就自己结算到了这里，也要等。从卡组检索 1 种卡名的卡（守墓的司令官、嗜杀恐龙这样的从手卡发动的起动效果）的话，ygopro
  什么也不问就结算完了：Lean 一侧选卡的时候，比较程序在 ygopro 的消息里找到这一环的结算（`CHAIN_SOLVING` 到 `CHAIN_SOLVED`）
  里从卡组加入手卡的卡（`MSG_MOVE`），核对和 Lean 选的卡同名。

## 结果

改正下面第 1～5 条、第 7 条、第 9～13 条之后（加上「发动的回合，自己不能……」「除了……以外不能特殊召唤」、按召唤方法算的例外、灵摆召唤、
把灵摆怪兽卡发动到灵摆区、以自己墓地满足条件的怪兽为对象特殊召唤、破坏场上的卡、除外、回到手卡、陷阱卡用魔法卡的效果、
有条件的手卡代价、解放怪兽作为代价的魔法陷阱卡、得到控制权、衍生物、召唤规则的特殊召唤、攻击力·守备力的变化、
不会被战斗破坏的怪兽、仪式召唤、召唤无效、改变表示形式、抽卡和丢弃、战斗破坏对方怪兽时、丢弃手卡作为代价的起动效果、按张数给与伤害和回复基本分、给与对方战斗伤害时、召唤·特殊召唤成功时、
以自己墓地的怪兽为对象的诱发效果和守备表示特殊召唤、效果无效、「被丢弃时」的效果、诱发效果的全部破坏、诱发效果的发动条件、伤害步骤开始时的诱发效果、从手卡发动的起动效果、破坏攻击力最高（最低）的 1 只怪兽、从卡组送去墓地、除外卡组和墓地的卡的代价、破坏了的话抽卡、按破坏的怪兽数给与伤害、以复数的卡为对象破坏、基本分的条件和改变、召唤成功时发动的陷阱、从以下效果选择 1 个发动、把这张卡变成里侧守备表示、可以作为 2 只的数量解放、可以不用解放作召唤、只在伤害步骤内的攻击力变化、按手卡和魔法与陷阱区的张数变化的攻击力、必须融合召唤的怪兽、各种时机的检索和特殊召唤、封锁陷阱卡、封锁特殊召唤、从卡组最上面送去墓地、任意数量特殊召唤同名卡、场上的这张卡被破坏送去墓地时、不限场上的被破坏送去墓地时、按战斗破坏的怪兽的数值给与伤害和回复基本分、被对方的攻击破坏时、墓地里卡名不同的怪兽、连击、不能选择为攻击对象、有条件的直接攻击、攻击的限制、从墓地除外卡的召唤规则、装备魔法、攻击 2 次、攻击宣言时的陷阱、自己的怪兽被战斗破坏时的陷阱、伤害计算时的陷阱、只在伤害计算时的攻击力·守备力变化、有条件的反击陷阱、场上的发动条件、墓地发动的效果、魔法·陷阱卡离场时诱发的效果、和特殊召唤的怪兽同生共死的卡的几种连法、以除外的怪兽为对象特殊召唤、以除外的怪兽为对象加入手卡、以墓地或除外状态的怪兽为对象特殊召唤、以有表示形式、种类的条件的怪兽为对象破坏、以墓地的 1～N 张卡为对象除外、场上符合条件的卡全部破坏、不能攻击的特殊召唤、不用素材的融合怪兽、灵魂怪兽、战斗伤害变成一半、看召唤方法的诱发效果、攻击力·守备力变化的诱发和起动效果、不能直接攻击、「攻击力变成……」、不能成为效果的对象、不会被效果破坏、看条件和数量的持续的攻击力·守备力变化、不受……的效果影响、作为素材和被解放时诱发的效果、伤害计算后和伤害步骤结束时诱发的效果、有条件的控制权、交换控制权、结算时双方选卡、把场上的卡送去墓地、只解放 1 只怪兽的上级召唤、不能发动卡的效果、不受伤害、盖放的卡不能发动、让局面变大的怪兽效果、二重怪兽、看场上和墓地的情况的特殊召唤、等级变化、把自己特殊召唤的效果、场上的魔法陷阱卡自己的效果和诱发效果、怪兽看别的卡的诱发效果、手卡和墓地里的诱发效果、重新选择攻击对象、改变攻击对象、接着处理的效果、攻击次数、战斗破坏的怪兽的效果无效化、被送去墓地的场合的效果、诱发即时效果的代价、在墓地发动的效果、从手卡·场上·卡组里选的代价、召唤规则的更多代价、特殊召唤的怪兽、素材·攻击·张数的限制、当作别的卡名、起动效果的代价和条件、拿回墓地的卡、「无效」这一族、融合召唤的素材、诱发效果的代价、伤害步骤里发动的效果、反转效果和里侧守备表示、超量素材、攻击宣言时的效果、发动和处理的条件、以某只怪兽为基准的特殊召唤、结算时选一种处理、离场和被除外的效果、当作调整使用、残局 73～1040）：
用例 16175 个（打法 13962 条，其余是只有局面的）。
打法：8132 条两边一致走完，1 条走完之后 ygopro 因为双方卡组抽空判平局（`puzzle124_rules#1`，下面的简化），5740 条 Lean 不允许的那一步 ygopro 也不允许，21 条 Lean 不允许放弃必发效果、ygopro 自己发动了没有问
（`puzzle19_mandatory`、`puzzle32_forced`、`puzzle147_rules#1`、`puzzle177_rules`、`puzzle237_rules`、`puzzle243_rules#7`、`puzzle309_rules#2`、`puzzle316_rules#1`、`puzzle325_rules#2`、`puzzle330_rules#4`、`puzzle331_rules#1`、`puzzle332_rules#7`、`puzzle337_rules#6`、`puzzle341_rules#6`、`puzzle390_rules#1`、`puzzle393_rules#1`、`puzzle397_rules#2`、`puzzle402_rules#1`、`puzzle408_rules#3`、`puzzle409_rules#2`、`puzzle415_rules`），3 条没有比较（假想的卡、战斗保护的次数已经用过，
`puzzle220_rules#6` 的和平使者在 ygopro 里要先处理准备阶段），
3 条因为第 6 条（月之书和死灵骑士）停下来，1 条因为第 17 条停下来（`puzzle820_hedgehog_rules#9`），
1 条因为第 18 条 ygopro 允许（`puzzle883_landmark_rules#4`），4 条因为第 19～21 条 ygopro 允许。随机对局（每个用例 5 局，最多 80 步，种子 3，连同打法）：94837 局里 88886 局
一致走完，7 局因为第 6 条停下来，2 局因为第 8 条停下来，6 局因为卡组抽空在 ygopro 里结束了（下面的简化），12 局是连锁上正在发动的卡被破坏（`on the chain`，下面的简化），77 局没有比较（假想的卡、战斗保护的次数已经用过，还有残局 17 和 `puzzle220_rules#6`：和平使者在 ygopro 里
要先处理准备阶段，到不了开始的局面）；
剩下的记录都是「ygopro 才有的选项」（下面的简化）、
重新选择攻击对象和 1 条主要怪兽区的格子（`puzzle150_rules#2`，下面的简化）。

残局 73、74 的 7 条打法和 55 局随机对局（没有限制的假想的卡除外）都两边一致：黑羽之宝札除外手卡的「黑羽」怪兽作为代价，结算之后死者苏生
在 ygopro 里也不能发动；先用死者苏生特殊召唤的话黑羽之宝札不能发动（ygopro：代价里的 `GetActivityCount(tp,ACTIVITY_SPSUMMON)==0`）；
被魔法干扰阵无效之后死者苏生又能发动（ygopro：誓约效果带 `EFFECT_FLAG_OATH`，发动被无效时去掉）；休战增援在主要阶段 1
能发动，发动之后不能进入战斗阶段，进入过战斗阶段之后（主要阶段 2）ygopro 也不再让它发动。

残局 75、76 的 8 条打法和 68 局随机对局（没有限制的假想的卡除外）都两边一致：幻奏的音姬 天才之莫扎特的效果结算之后，
死者苏生在 ygopro 里也只能以光属性怪兽为对象；先叫暗属性的真红眼黑龙的话莫扎特的效果不能发动，先叫光属性的北风与太阳
不影响（ygopro：计数器 `AddCustomActivityCounter` 只数不是光属性的特殊召唤，代价里查 `GetCustomActivityCount==0`）；
效果的发动被天罚无效之后死者苏生又能以真红眼黑龙为对象（怪兽效果的誓约同样带 `EFFECT_FLAG_OATH`）；
独奏的第1乐章叫出幻奏的音女 阿莉娅之后只能叫「幻奏」怪兽，先用死者苏生的话场上有怪兽，独奏的第1乐章不能发动。

残局 77 的 5 条打法和 40 局随机对局（假想的卡除外）都两边一致：我我我学园的紧急联络网叫出我我我守卫者（这张卡自己的效果
不受限制；ygopro：`splimit` 里的 `e:GetLabelObject()~=se`，特殊召唤它的效果是这次发动的效果就不限制）之后，ygopro 也不再
提供死者苏生，通常召唤和超量召唤宝石骑士·珍珠照样可以（`sumtype~=SUMMON_TYPE_XYZ`）；先用死者苏生的话紧急联络网不能发动
（ygopro：条件是对方场上有怪兽、自己场上没有怪兽，代价里查只数超量召唤以外的特殊召唤的计数器）；被魔法干扰阵无效之后
死者苏生又能发动。

残局 78、79 的 7 条打法和 227 局随机对局（每个用例 20 局，假想的卡除外）都两边一致：
* 灵摆区的两张卡用 `LOCATION_PZONE` 摆好之后，ygopro 在 `SELECT_IDLECMD` 里提供灵摆召唤（左边灵摆区那张卡的特殊召唤），
  能召唤的怪兽、表示形式、放的格子都和模型一样；灵摆召唤之后，同一回合 ygopro 也不再提供灵摆召唤。
* 金满之壶在 ygopro 里也是结算时选 3 张。回到卡组的卡放在最下面（`SEQ_DECKSHUFFLE`；比较时不洗卡组），和模型一样。
* 金满之壶之后 ygopro 也不再提供死者苏生，灵摆召唤照样可以；先用死者苏生的话金满之壶不能发动
  （ygopro：计数器只数灵摆召唤以外的特殊召唤）。
* 被黑洞破坏、被战斗破坏的曼陀林草龙在 ygopro 里也表侧表示加入额外卡组，可以从额外卡组灵摆召唤到额外怪兽区。

同时从手卡和额外卡组灵摆召唤的局面，残局里还没有出现。

残局 80、81 的 6 条打法和 206 局随机对局（每个用例 20 局）都两边一致：
* 把灵摆怪兽卡发动到灵摆区在 ygopro 里也是一次发动（`SELECT_IDLECMD` 的 `activate`），加入连锁，
  对手可以用魔法干扰阵连锁；灵摆区有两张卡之后 ygopro 也不再提供。结算之后在灵摆区，刻度和模型一样
  （选错刻度的话青眼白龙不能灵摆召唤）。
* 发动被魔法干扰阵无效的灵摆怪兽卡在 ygopro 里送去墓地，不加入额外卡组（`field.cpp`：
  `STATUS_ACTIVATE_DISABLED` 的卡不放到额外卡组）。模型的第一版写成了加入额外卡组，就是在这里发现的：
  2014 年的官方 FAQ 也说发动被魔法干扰阵无效的灵摆怪兽卡不当作场上的卡，被破坏送去墓地。已经改正
  （`State.skipLink`、`State.resolveBody_scale_negated`），残局 81 的打法也跟着变了（要先发动闪光之骑士）。

残局 82、83 的 5 条打法和 360 局随机对局（每个用例 40 局）都两边一致走完：
* 银龙的轰咆、真红眼之魂在 ygopro 里也只能以自己墓地满足条件的怪兽为对象（龙族通常怪兽；「真红眼」怪兽），
  宇宙女王（魔法师族）选不到。
* 银龙的轰咆结算之后，同一回合 ygopro 也不再提供第二张（`EFFECT_COUNT_CODE_OATH`）。
* 先发动真红眼之魂、再连锁银龙的轰咆，两只怪兽都特殊召唤；两张都以真红眼黑龙为对象的话，后结算的那张不处理。
  模型的第一版在这里和 ygopro 不一样（下面第 9 条），已经改正。

残局 84～86 的 9 条打法和 600 局随机对局（每个用例 40 局）都两边一致走完：
* 战士抹杀在 ygopro 里也只破坏表侧表示的战士族怪兽（`c:IsRace(RACE_WARRIOR) and c:IsFaceup()`），里侧表示的暗黑骑士 盖亚留在场上；
  先反转召唤盖亚的话它也被破坏。
* 千把刀在 ygopro 里也要自己场上有表侧表示的黑魔术师（条件里的 `c:IsFaceup() and c:IsCode(46986414)`），
  黑魔术师里侧表示的时候不提供。
* 地帝 格兰玛格的效果在 ygopro 里也只能以盖放的卡为对象（`Card.IsFacedown`），龙卷只能以表侧表示的魔法陷阱卡为对象，
  选项和模型一样；格兰玛格的效果是上级召唤成功时的必发效果（`IsSummonType(SUMMON_TYPE_ADVANCE)`）。
* 雷破在 ygopro 里也要手卡有可以丢弃的卡，可以以自己的卡为对象。
唯一的记录是重新选择攻击对象（黑魔术师攻击青眼白龙时发动雷破破坏它，`puzzle86_wins` 的随机对局）。

残局 87～89 的 7 条打法和 527 局随机对局（每个用例 40 局）都两边一致走完：
* 黑核在 ygopro 里也只能以表侧表示的怪兽为对象（`c:IsFaceup()`），结算时对象变成里侧表示的话不除外；
  被除外的游击风筝不进墓地，它的效果（`EVENT_TO_GRAVE`）不诱发。黑魔术师战斗破坏游击风筝的话，ygopro 也让它的必发效果
  结算、回合玩家的基本分变成 0（`puzzle87_battle`；第一版的打法停在这个效果发动之前，两边的结果看起来不一样，延长之后一致）。
* D.D.乌鸦在 ygopro 里也是从手卡发动的、没有时点条件的诱发即时效果（`EFFECT_TYPE_QUICK_O`、`EVENT_FREE_CHAIN`、
  `LOCATION_HAND`），只能以对方墓地的卡为对象。对着活死人的呼声连锁的话，活死人的呼声的特殊召唤不处理，它留在场上。
* 卡片除外士的效果在 ygopro 里也是 1 回合 1 次的起动效果（`EFFECT_TYPE_IGNITION`、`SetCountLimit(1)`），只能以对方墓地的卡为对象。
* 活死人的呼声的怪兽被黑核除外之后，活死人的呼声在 ygopro 里留在场上。模型的第一版在这里和 ygopro 不一样（下面第 10 条），
  做残局 88、89 时对照脚本发现，已经改正。
剩下的记录都是已知的：对手在开放状态下、在模型没有的时点（战斗步骤、主要阶段结束时）发动活死人的呼声，
重新选择攻击对象（活死人的呼声叫出的青眼白龙被除外之后）。

残局 90～92 的 7 条打法和 520 局随机对局（每个用例 40 局）都两边一致走完：
* 强制脱出装置在 ygopro 里也是以场上 1 只怪兽为对象的自由连锁（`EVENT_FREE_CHAIN`、`SendtoHand`、`REASON_EFFECT`），
  回到手卡的怪兽可以再通常召唤、攻击。被弹回的紫翠玉龙离开之后，六芒星之咒缚在 ygopro 里也留在对手场上
  （`c18807108.lua` 的条件是 `tc:IsReason(REASON_DESTROY)`）。模型的第一版在这里和 ygopro 不一样（上面第 10 条），
  做残局 90 时对照脚本发现，已经改正。
* 误爆在 ygopro 里也只能以自己场上的卡为对象（`LOCATION_ONFIELD,0`）；破坏游击风筝之后它的效果诱发，给与 500 伤害。
剩下的记录都是已知的：对手在开放状态下、在模型没有的时点（主要阶段结束时、战斗阶段开始时）发动强制脱出装置，
旋风选不到正在连锁上发动的强制脱出装置（下面的简化），在伤害步骤开始时发动误爆。

残局 93～95 的 4 条打法和 400 局随机对局（每个用例 40 局）都两边一致走完：
* 抵价购物在 ygopro 里只能丢弃 8 星怪兽（`IsLevel(8)`），闪电旋涡丢弃任意 1 张手卡；两张都是发动的卡离开手卡之后再选
  丢弃的卡。援军、强欲之瓶在 ygopro 里也是自由连锁的通常陷阱（`EVENT_FREE_CHAIN`），援军在宣言攻击时可以发动。
剩下的记录都是已知的：在战斗步骤（模型没有的时点，和突进、瞬间融合一样）发动强欲之瓶。

残局 96～98 的 3 条打法和 360 局随机对局（每个用例 40 局）都两边一致走完：
* 超进化药、高等抽卡、火灵术-「红」在 ygopro 里都是在发动时解放（`Duel.SelectReleaseGroup`、`Duel.Release(g,REASON_COST)`），
  解放之后才看效果能不能用：超进化药的 `Duel.GetMZoneCount(tp,c)>0` 算上了解放空出来的格子。没写「face-up」的
  （超进化药、火灵术-「红」）里侧表示的怪兽也能解放，高等抽卡要 `IsFaceup() and IsLevelAbove(8)`。
  火灵术-「红」的伤害是解放的怪兽的 `GetTextAttack()`（原本的攻击力），在支付代价时记下来。
* 差分测试的 Lean 程序在合法动作里标出代价是解放怪兽的发动（`"tributeCost": true`），这时代价里的编号是怪兽的编号。
剩下的记录都是已知的：在战斗步骤发动火灵术-「红」。

残局 99～101 的 6 条打法和 480 局随机对局（每个用例 40 局）里，5 条打法和全部随机对局都两边一致走完，反例 `puzzle101_fiendOnly` 两边都不允许：
* 心变、洗脑在 ygopro 里也是以对方场上的怪兽为对象（`Duel.SelectTarget`，`LOCATION_MZONE` 的对方一侧），
  `IsControlerCanBeChanged()` 也要自己有空着的怪兽区。洗脑还要 `IsFaceup()` 和 `IsSummonableCard()`（不能以融合怪兽为对象），
  支付 800 基本分；心变也能以里侧表示的怪兽为对象。得到的怪兽这回合还能攻击、能解放，解放之后送去持有者的墓地。
* 恶魔驯服者的反转效果只能以表侧表示的恶魔族怪兽为对象（`IsFaceup() and IsRace(RACE_FIEND)`）。没有的话 ygopro
  照样发动、不取对象，模型里不发动（下面的简化）；`puzzle101_fiendOnly` 里点名的青眼白龙两边都选不到。
* 得到控制权放到哪一格：ygopro 在结算时问（`SELECT_PLACE`），比较程序按 Lean 动作里选的那一格回答。
* 差分测试的 Lean 程序把对象写成 `{"kind": "take", "side", "idx", "zone"}`。
没有新的记录。

残局 102～104 的 17 条打法和 920 局随机对局（每个用例 40 局）里，10 条打法和全部随机对局都两边一致走完，7 条反例两边都不允许：
* 替罪羊、迷途的羔羊、动态密码在 ygopro 里也要自己有 4、2、1 个空着的怪兽区（`GetLocationCount(tp)>3`、`>1`、`>0`）；
  竹头木屑要对方有 2 个（`GetLocationCount(1-tp)>1`），衍生物在对方场上、由自己特殊召唤（`SpecialSummonStep(token,0,tp,1-tp,...)`）。
  衍生物都是表侧守备表示，能力值和种族、属性和模型一样（名字从 ygopro 的卡片数据库读）。
* 替罪羊、迷途的羔羊的誓约在 ygopro 里查这回合有没有召唤、反转召唤、特殊召唤过（`GetActivityCount`），发动之后这回合
  也不再提供通常召唤、反转召唤和别的特殊召唤，盖放照样可以（`puzzle103_set`、`puzzle104_rules`）；先通常召唤的话
  它们不能发动，先盖放的话可以。
* 羊衍生物不能作为上级召唤的解放（`EFFECT_UNRELEASABLE_SUM`），ygopro 也不让它们当盖放的祭品；加农炮兵这样的效果照样可以解放。
  解放的衍生物不进墓地。
* 安全令牌衍生物在 ygopro 里也不能攻击（守备表示），解放它之后可以上级召唤（`puzzle102_token`）。
* 羊衍生物 4 张的卡号不一样（73915052～73915055），比较程序用场上那一格的卡回答，而不是按名字找卡号。
* 差分测试的 Lean 程序在玩家上标出这回合有没有表侧表示召唤过（`"summonedUp"`），在怪兽上标出衍生物（`"token"`）。
剩下的记录都是已知的：在战斗步骤发动替罪羊（下面的简化）。

残局 105～107 的 25 条打法和 1240 局随机对局（每个用例 40 局，假想的卡除外）里，9 条打法和全部随机对局都两边一致走完，16 条反例两边都不允许：
* 电子龙在 ygopro 里查的是双方场上怪兽的数量（`GetFieldGroupCount`），里侧表示的也算：自己场上有盖放的怪兽的话不能特殊召唤
  （`puzzle105_rules`）；废品前锋也一样（`puzzle106_rules`）。乌爪鸦、似耳怪、我我我书记、先史遗产 摩艾石像、古代的齿车要的是
  表侧表示的怪兽（`IsFaceup`），里侧表示的恶魔士兵不算（`puzzle107_once`）。
* 诡术师丢弃 1 张手卡、触腕鲨解放自己 1 只水属性怪兽（里侧表示的也可以，`CheckReleaseGroupEx(...,false,...)`），
  都是特殊召唤的手续里的代价；只有诡术师 1 张手卡、只有地属性的废品前锋的话 ygopro 都不提供这个特殊召唤。
* 摩艾石像只能守备表示、古代的齿车只能攻击表示（`SPSUM_PARAM`），ygopro 不问表示形式（`puzzle107_conditions`）；
  我我我书记不算自己（`except`），似耳怪要对方场上有怪兽。
* 乌爪鸦「这个方法的特殊召唤 1 回合只能有 1 次」（`EFFECT_COUNT_CODE_OATH`）：第二张不提供特殊召唤（`puzzle107_once`）。
  黑羽之宝札的「不能特殊召唤」也管召唤规则的特殊召唤，黑枪之布拉斯特特殊召唤之后黑羽之宝札也不能发动（`puzzle107_oath`）。
* 差分测试的 Lean 程序把动作写成 `{"kind": "proc", "idx", "defense", "cost"}`，合法动作里加上 `"costKind"`。
  比较程序以前把不合法的动作照打法里的写法（没有 `"tributeCost"`）去问 ygopro，竹头木屑的反例（`puzzle104_bambooScrap`）
  因此记成了「动作说的卡不在」；现在 Lean 一侧照现在的局面写出这个动作，它也是「ygopro 不提供这个发动」。
没有新的记录。

残局 108～110 的 10 条打法和 640 局随机对局（每个用例 40 局）里，7 条打法和全部随机对局都两边一致走完，3 条反例两边都不允许：
* 超级流星（`Boost`）让场上表侧表示的光属性怪兽上升 500、暗属性怪兽下降 400，也算它自己；里侧表示的话不适用。
  ygopro 每次比较场面时报告的攻击力都和 `State.atkOf` 一样（`puzzle108_rules`）。
* 机械王数双方场上表侧表示的机械族怪兽（也数自己）、完美机械王和机械王-原型不数自己（`StatPer`）；
  机械王-原型的守备力也上升（`puzzle109_rules`）。
* 弱体化之假面在 ygopro 里用 `Duel.GetAttacker()` 自己决定对象，不问玩家：Lean 动作里的对象（攻击的怪兽）就是它，
  比较程序不用另外回答。没有攻击的怪兽时两边都不能发动；鼓舞不能以对方的怪兽为对象、喷水引擎不能以机械族的电子龙为对象，
  两边都一样（`puzzle110_rules`）。盾矛的守备力、能量提升丢弃手卡的代价、突进上升的攻击力在月之书之后归零，场面都一致。
* 差分测试的 Lean 程序在怪兽上加上 `"atkLoss"`、`"defBonus"`、`"defLoss"`；开始的局面里有攻击力·守备力已经变化过的怪兽的话
  比较程序不比较这个用例（ygopro 摆不出直到回合结束的变化；现在的残局里没有这样的局面）。
新的记录只有一种：ygopro 在战斗步骤、伤害步骤开始时也问对手要不要发动弱体化之假面（`EFFECT_FLAG_DAMAGE_STEP`），
模型里只有宣言攻击时（下面的简化）；伤害计算时两边都不能发动。

残局 111～113 的 18 条打法和 960 局随机对局（每个用例 40 局）里，17 条打法和 920 局随机对局两边一致走完，
剩下 1 个用例（`puzzle112_rules#2`，开始时旋翼机人的次数已经用过）没有比较。比较的局面里有双方的基本分，所以伤害也对上了：
* 翻弄敌人的精灵剑士、自然蜻蜓（`BattleProof.minAtk`）：攻击力 1900 的恶魔士兵攻击精灵剑士，两边它都留在场上，伤害照样有；
  1800 的长枪鳞虫可以破坏它；精灵剑士攻击电子龙时也不会被破坏；自然蜻蜓要对方攻击力 2000 以上才不会被破坏（`puzzle111_rules`）。
  ygopro 的 `EFFECT_INDESTRUCTABLE_BATTLE` 在伤害计算时看对方怪兽的攻击力，和 `BattleProof.holds` 一样。
* 旋翼机人、隆隆隆石人（`BattleProof.times`、`pos`）：每回合第一次不会被破坏，第二次被破坏（`puzzle112_line`）；
  隆隆隆石人攻击表示时照常被破坏（`puzzle112_rules`）。ygopro 的 `EFFECT_INDESTRUCTABLE_COUNT` 在破坏的处理里才数次数，
  被别的效果保护着就不数（`Monster.proofUsed` 也一样）；变成里侧表示时 `RESET_TURN_SET` 让次数重新计算，模型里
  `toFaceDown` 把 `proofUsed` 归零。
* 再生僵尸（`noHand`）：对手有手卡时被破坏；月之书把它变成里侧表示，翻开时是守备表示，不再受保护（`puzzle113_line`）。
* 亚马逊女王、武神器-足（`Shield`）：女王表侧表示时亚马逊格斗战士（和女王自己）不会被战斗破坏，里侧表示时不保护；
  武神器-足保护自己场上的兽战士族怪兽（牛头人），不保护自己。重型战士、亚马逊格斗战士（`noBattleDamage`）进行的战斗中
  自己不受战斗伤害（`puzzle113_rules`）。
* 差分测试的 Lean 程序在怪兽上加上 `"proofUsed"`；开始的局面里有次数已经用过的怪兽的话比较程序不比较这个用例。
没有新的记录。

残局 114～116 的 6 条打法和 560 局随机对局（每个用例 40 局）都两边一致走完：
* 混沌的仪式（`AddRitualProcGreaterCode`）、假面魔兽的仪式在 ygopro 里也是结算时选仪式怪兽和素材，素材可以是手卡的怪兽和
  里侧表示的怪兽，选好的仪式怪兽表侧特殊召唤；之后素材和仪式魔法都在墓地，场面和模型一样（`puzzle114_grave`）。
* 墓地里仪式召唤过的混沌战士（残局 116），死者苏生在 ygopro 里也能复活；仪式召唤的混沌战士被黑洞破坏之后同样能复活
  （`puzzle116_rules`）。差分测试的 Lean 程序在墓地、除外的卡上加上 `"graveProper"`、`"banishedProper"`，
  比较程序把它作为 `Debug.AddCard` 的最后一个参数（`STATUS_PROC_COMPLETE`）放到 ygopro 里；判断局面里有没有假想的卡时
  不看这个标记（`DiffTest.fakeCards` 比较 `Card.reset`）。
* 残局 114、115 开始时这回合已经通常召唤过。ygopro 摆局面时回合开始，次数清零，比较程序给回合玩家加上到结束阶段为止的
  「不能通常召唤、盖放」代替它；这样以前不比较的残局 59 的打法和随机对局也比较了，两边一致。
没有新的记录。

残局 117、118 的 4 条打法和 960 局随机对局（每个用例 40 局）都两边一致走完：
* 反冲、升天之黑角笛、神之警告在 ygopro 里是召唤之际（`EVENT_SUMMON`、`EVENT_FLIP_SUMMON`、`EVENT_SPSUMMON`，条件
  `aux.NegateSummonCondition`：连锁的第 1 环）发动的反击陷阱，`Duel.NegateSummon` 之后破坏或者回到手卡，和模型一样：
  反冲无效的基因狼人回到手卡，这回合不能再通常召唤；升天之黑角笛（`eg:GetCount()==1`）无效的诡术师送去墓地，还可以通常召唤
  （`puzzle117_rules`）。反冲无效不了诡术师的特殊召唤，升天之黑角笛不管通常召唤，两边都直接召唤成功。
* ygopro 在召唤之际只问能在这时发动的效果，先问回合玩家，再问对手。模型里只有对手可以行动（盖放着能无效这种召唤的卡时），
  回合玩家那一问没有选项，比较程序直接放弃；对手那一问对上 Lean 的召唤之际的窗口（差分测试的 Lean 程序写成
  `"summoning"`、`"flipSummoning"`、`"spSummoning"`）。召唤之际连锁之后 ygopro 不再问一次，模型也直接结束这个窗口。
* 神之警告的第 2 个效果（`EVENT_CHAINING`，`re:IsHasCategory(CATEGORY_SPECIAL_SUMMON)`）把死者苏生的发动无效并破坏，
  支付 2000 基本分，之后基因狼人的通常召唤没有陷阱可以无效，2000 的直接攻击正好打掉对手剩下的 2000（`puzzle118_line`）。
* 额外卡组的怪兽也按 `Card.proper` 摆进墓地、除外状态（召唤被无效的超量怪兽没有正规召唤过）；以前的用例结果
  不变。
没有新的记录。

残局 119～121 的 9 条打法和 1000 局随机对局（每个用例 40 局）都两边一致走完：
* 进入禁止！No Entry！！（`IsAttackPos`）、伊塔库亚的暴风、重力解除、重力球的反转效果（`IsFaceup`）、沙漠之光
  （不是表侧守备表示的怪兽）在 ygopro 里都是 `Duel.ChangePosition` 一次改变全部符合条件的怪兽：进入禁止！No Entry！！
  把攻击表示变成守备表示，伊塔库亚的暴风、重力解除、重力球把表侧攻击表示和表侧守备表示互换，沙漠之光把攻击表示和
  里侧守备表示都变成表侧守备表示。和模型一样，效果改变表示形式不算这回合自己改变过：
  被进入禁止！No Entry！！变成守备表示的暗魔界的战士 暗黑之剑，还能自己改回攻击表示攻击（`puzzle119_line`）；宣言攻击之后发动的话
  攻击停止（`puzzle119_rules`）。
* 卡片反转者丢弃 1 张手卡作为代价（`DiscardHand`），里侧守备表示的重力球变成表侧攻击表示，反转效果诱发
  （`EFFECT_TYPE_FLIP`），在 ygopro 里也是之后的连锁里发动，把基因狼人变成守备表示，手动改回来；守备表示的
  人造木人18（守备力 2500）变成攻击表示（500），基因狼人攻击它（`puzzle120_line`）。太阳之书只把 1 只里侧表示的怪兽变成表侧攻击表示，『攻击』封禁、
  暗之拜访只取 1 只对手的怪兽，打不出同样的伤害（`puzzle120_others`）。
* 侍刀男爵（`EFFECT_TYPE_IGNITION`、`SetCountLimit(1)`）以对手的守备表示怪兽为对象变成表侧攻击表示，里侧的重力球翻开，
  反转效果把侍刀男爵变成守备表示，手动改回来之后再通常召唤巴尔萨斯异虫：它的效果（`EVENT_SUMMON_SUCCESS`、
  `EFFECT_TYPE_TRIGGER_F`，以场上 1 只守备表示的怪兽为对象变成表侧攻击表示）没有对象，在 ygopro 里也不发动
  （`puzzle121_line`）。先召唤巴尔萨斯异虫的话必须以重力球为对象，这回合召唤的巴尔萨斯异虫被变成守备表示之后改不回来
  （`puzzle121_rules`）。
记录多了 47 条、12 种，都是已知的「ygopro 才有的选项」：对手在模型没有的时点（主要阶段结束时、战斗阶段开始时、
战斗步骤）发动伊塔库亚的暴风、进入禁止！No Entry！！、重力解除，在召唤成功之后从手卡发动旋风。

残局 122～124 的 9 条打法里 8 条两边一致走完，680 局随机对局（每个用例 40 局）里 625 局两边一致走完，其余 55 局和 1 条打法
都是卡组抽空（下面的简化）：
* 天使的施舍（`if Duel.Draw(p,d,REASON_EFFECT)==3`）抽 3 张之后 `DiscardHand` 丢弃 2 张，在 ygopro 里也是从抽卡之后的手卡里
  选；比较程序把 `Target.discard` 的编号对应到「原来的手卡 + 卡组最上面的 3 张」（`puzzle122_line`：丢弃蟹龟和青眼白龙，
  死者苏生叫回青眼白龙）。丢弃别的组合打不出同样的伤害（`puzzle122_rules`）。
* 冰结界的番人 冰凤（`EFFECT_TYPE_TRIGGER_F`，`EVENT_BATTLE_DESTROYED`）被战斗破坏送去墓地之后抽 1 张；成金哥布林
  （`if Duel.Draw(p,d,REASON_EFFECT)>0 then Duel.Recover(1-tp,1000,REASON_EFFECT)`）让对手回复 1000（`puzzle123_line`）。
* 手札抹杀（`Duel.SendtoGrave(g,REASON_EFFECT+REASON_DISCARD)` 之后双方各抽同样的张数）让对手丢掉栗子球、抽到杂技猴
  （`puzzle124_line`）；变形壶的反转效果双方丢弃全部手卡、各抽 5 张（`puzzle124_rules`）。墓地的卡在两边的顺序可以不同，
  比较程序本来就不看墓地的顺序。
记录多了 8 条、5 种，都是卡组抽空：先发动成金哥布林把卡组抽空、再让冰凤被战斗破坏的随机对局，ygopro 里冰凤照样发动、
抽不到卡的玩家输掉决斗；双方卡组都不到 5 张时翻开变形壶，ygopro 判平局（`puzzle124_rules#1` 的打法）。

残局 125、126 的 8 条打法和 560 局随机对局（每个用例 40 局）都两边一致走完，没有新的记录：
* 死魔袋獾（`EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_O`、`EVENT_BATTLE_DESTROYING`，条件 `aux.bdocon`：
  `c:IsRelateToBattle() and c:IsStatus(STATUS_OPPO_BATTLE)`）战斗破坏斩首的美女之后，在 ygopro 里也是可以不发动的，
  发动的话只能选兽族的暗黑之狂犬（`puzzle125_line`、`puzzle125_rules`）；卡组里没有 4 星以下的兽族怪兽的话不能发动
  （`chk==0` 时 `Duel.IsExistingMatchingCard(c42908201.filter,tp,LOCATION_DECK,0,1,nil)`，模型里检索的发动条件一样）。
  和攻击力相同的暗杀者互相破坏的话两边都不诱发（`puzzle125_rules#2`）。
* 长毛兽化石（`EFFECT_TYPE_TRIGGER_F`，条件 `aux.bdogcon`：还要 `bc:IsLocation(LOCATION_GRAVE) and bc:IsType(TYPE_MONSTER)`）
  战斗破坏斩首的美女之后必须发动，给与 400 伤害（`puzzle126_line`）；战斗破坏灵摆怪兽闪光之骑士的话它表侧表示加入额外卡组，
  不诱发（`puzzle126_rules`）。
以前的 3599 局结果不变（393 条记录逐条相同）。

残局 127～131 的 16 条打法里 9 条两边一致走完，7 条 Lean 不允许的那一步 ygopro 也不允许；1120 局随机对局（每个用例 40 局）
都两边一致走完，没有新的记录：
* 贤者 喀戎（`EFFECT_TYPE_IGNITION`、`SetCountLimit(1)`）的代价是 `Duel.DiscardHand(tp,c16956455.cfilter,1,1,REASON_COST+REASON_DISCARD)`，
  `cfilter` 是 `c:IsType(TYPE_SPELL) and c:IsDiscardable()`：要丢弃落穴的话，ygopro 选丢弃的卡时不提供落穴（`puzzle128_rules`）；
  对象是对方场上的魔法陷阱卡（`Duel.SelectTarget(tp,c16956455.filter,tp,0,LOCATION_ONFIELD,1,1,nil)`），
  丢弃昼夜的大火灾破坏神圣防护罩 -反射镜力-（`puzzle128_line`）。比较程序按 Lean 动作里的 `costKind`（`discard`）
  把 `Action.ignite` 的第二个参数当作手卡的编号，回答 ygopro 选丢弃的卡的问题。
* 命运英雄 扣杀人没有 `SetCountLimit`，代价是 `Duel.SendtoGrave(g,REASON_COST)`（`c:IsSetCard(0xc008) and c:IsAbleToGraveAsCost()`）：
  同一只连着发动两次（`puzzle127_rules#1`），ygopro 也不提供杂技猴（`puzzle127_rules`）。
* 冰结界的军师的代价 `c:IsSetCard(0x2f) and c:IsType(TYPE_MONSTER) and c:IsAbleToGraveAsCost()`（ygopro 不提供杂技猴，`puzzle129_rules`），
  抽卡的发动条件 `Duel.IsPlayerCanDraw(tp,1)`：卡组是空的话 ygopro 的 `SELECT_IDLECMD` 里没有这个效果（`puzzle129_rules#1`）。
* 树熊海獭树熊（没有 `SetCountLimit`）只能以对方的怪兽为对象（`Duel.SelectTarget(tp,aux.TRUE,tp,0,LOCATION_MZONE,1,1,nil)`），
  ygopro 不提供杂技猴（不是兽族）、也不提供自己的怪兽作为对象（`puzzle130_rules`、`puzzle130_rules#1`）；
  疾行机人 弹珠机卡丁车两边的怪兽都行（`tp,LOCATION_MZONE,LOCATION_MZONE`），ygopro 不提供暗黑之狂犬（不是机械族，`puzzle131_rules`）。
以前的 3677 局结果不变（393 条记录逐条相同）。

残局 132～138 的 28 条打法里 20 条两边一致走完，8 条 Lean 不允许的那一步 ygopro 也不允许；1680 局随机对局（每个用例 40 局）
都两边一致走完，新的记录只有 ygopro 在战斗步骤多出来的时点（timing `0x1000000`）发动太阳射线、内置式机枪、圣精灵的祝福（下面的简化）：
* 漏雷 `chk==0` 时 `Duel.GetFieldGroupCount(tp,0,LOCATION_MZONE)~=0`，结算时数 `Duel.GetFieldGroupCount(p,LOCATION_MZONE,0)*400`，
  里侧表示的精灵剑士也算（`puzzle132_line`）；先战斗破坏杂技猴、第二主要阶段再发动的话只给与 400（`puzzle132_rules#1`）。
  革命 `chk==0` 时 `Duel.GetFieldGroupCount(1-tp,LOCATION_HAND,0)>0`：对手没有手卡的话 ygopro 的 `SELECT_IDLECMD` 里没有革命（`puzzle132_rules`）。
* 公墓炸弹 `chk==0` 时 `Duel.GetFieldGroupCount(tp,0,LOCATION_GRAVE)>0`（`puzzle133_rules#1`），结算时才数
  `Duel.GetFieldGroupCount(1-tp,LOCATION_GRAVE,0)*100`：连锁旋风破坏落穴的话旋风先结算，公墓炸弹数到 5 张（`puzzle133_line`），
  先发动旋风、再连锁公墓炸弹的话只数到 4 张（`puzzle133_rules`）。
* 剑之女王、死亡树熊、死亡兔是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_FLIP`，`chk==0` 时 `return true`：剑之女王数
  `Duel.GetFieldGroupCount(p,LOCATION_SZONE,0)`，对手没有魔法陷阱卡的话照样发动、给与 0（`puzzle134_rules#1`），场地魔法暗和灵摆区的
  火蛋白石头龙头领也算（`puzzle134_rules#2`）；死亡树熊在对手没有手卡时给与 0（`puzzle137_rules`）。死亡兔数
  `c:IsFaceup() and bit.band(tpe,TYPE_NORMAL)~=0 and bit.band(tpe,TYPE_TOKEN)==0`：动态密码的衍生物不算（`puzzle135_rules`），
  盖放的基因狼人也不算（`puzzle135_rules#1`）。
* 新空间侠·天空蜂鸟是 `EFFECT_TYPE_IGNITION`、`SetCountLimit(1)`，`chk==0` 时 `Duel.GetFieldGroupCount(tp,0,LOCATION_HAND)>0`：
  第二次、对手没有手卡的时候 ygopro 都不提供（`puzzle136_rules#2`、`puzzle136_rules#3`）。圣精灵的祝福回复
  `Duel.GetFieldGroupCount(tp,LOCATION_MZONE,LOCATION_MZONE)*300`；基本分不到 800 时 ygopro 也不提供洗脑（`puzzle136_rules`、`puzzle136_rules#1`）。
* 内置式机枪数 `Duel.GetFieldGroupCount(1-tp,0xe,0)`（`0xe` 是手卡、怪兽区、魔法与陷阱区），对手场上没有怪兽也能发动
  （`puzzle137_rules#2`）；自业自得 `chk==0` 时 `Duel.IsExistingMatchingCard(aux.TRUE,tp,0,LOCATION_MZONE,1,nil)`，
  对手场上没有怪兽的话 ygopro 不提供（`puzzle137_rules#1`）。
* 太阳射线数 `c:IsAttribute(ATTRIBUTE_LIGHT) and c:IsFaceup()`，盖放的亚伯拉姆不算（`puzzle138_rules`）；D.D.炸药 `chk==0` 时
  `Duel.IsExistingMatchingCard(aux.TRUE,tp,0,LOCATION_REMOVED,1,nil)`（`puzzle138_rules#1`、`puzzle138_rules#2`）；元素充能数
  `c:IsFaceup() and c:IsSetCard(0x3008)`，念力治愈数 `c:IsFaceup() and c:IsRace(RACE_PSYCHO)`（`puzzle138_rules#3`）。
* 剑之女王、死亡树熊的反转效果被 ygopro 放上连锁之后，自己手里还有旋风、盖着内置式机枪和自业自得，ygopro 就直接问要不要连锁；
  比较程序原来在这里停下来（`puzzle134_line`、`puzzle137_line`），改成到 ygopro 的消息里找那次发动之后都两边一致（上面「怎么比」）。
以前的 3833 局结果不变（393 条记录逐条相同）。

残局 139～143 的 24 条打法里 20 条两边一致走完，4 条 Lean 不允许的那一步 ygopro 也不允许；1440 局随机对局（每个用例 40 局）
都两边一致走完，新的记录只有 ygopro 在战斗步骤多出来的时点（timing `0x1000000`）发动魔力爆发（下面的简化）：
* 假面魔道士、天空骑士 珀耳修斯、恶魔烹调师、炎狱恶魔、电气眼镜王蛇是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_F`、`EVENT_BATTLE_DAMAGE`，
  条件 `ep~=tp`：珀耳修斯贯穿里侧守备表示的精灵剑士、假面魔道士直接攻击之后，ygopro 自己把效果放上连锁，各抽 1 张（`puzzle139_line`）；
  假面魔道士攻击守备力更高的精灵剑士、珀耳修斯攻击守备表示的青眼白龙时没有战斗伤害，ygopro 也不发动（`puzzle139_rules#2`、`puzzle139_rules#3`）；
  栗子球挡住的话不发动（`puzzle139_rules#4`）；杂技猴攻击对手守备表示的假面魔道士、自己受到反弹伤害时，发动的是对手的假面魔道士
  （`puzzle139_rules#5`：ygopro 里这次战斗伤害的 `reason_card` 是守备力更高的被攻击怪兽）。
* 电气眼镜王蛇的条件还有 `Duel.GetAttackTarget()==nil`：攻击栗子球给与的伤害 ygopro 也不发动（`puzzle140_rules#2`）；
  结算时选 `c:IsSetCard(0xe) and c:IsType(TYPE_MONSTER)`，ygopro 只提供电气小子（`puzzle140_rules#1`）。
* 古代鲨 超巨齿鲨是 `EFFECT_TYPE_TRIGGER_O`、`EFFECT_FLAG_CARD_TARGET`，对象 `Duel.SelectTarget(tp,aux.TRUE,tp,0,LOCATION_MZONE,1,1,nil)`：
  ygopro 问要不要发动（`puzzle141_rules`），不提供自己的怪兽（`puzzle141_rules#1`）、要被战斗破坏的杂技猴（`puzzle141_rules#2`）作为对象，
  里侧表示的精灵剑士可以（`puzzle141_rules#3`）。
* 恶魔烹调师让对方抽 2 张（`Duel.SetTargetPlayer(1-tp)`、`Duel.SetTargetParam(2)`）：先攻击的话对手用抽到的栗子球挡住基因狼人（`puzzle142_rules#2`）。
* 炎狱恶魔结算时数 `Duel.GetMatchingGroupCount(Card.IsRace,tp,LOCATION_GRAVE,0,nil,RACE_PYRO)*200`，墓地没有炎族怪兽也发动、给与 0
  （`puzzle143_rules#3`）；魔力爆发的条件 `Duel.GetFieldGroupCount(tp,LOCATION_HAND,0)==0`、`chk==0` 时自己墓地要有魔法卡：
  手卡还有昼夜的大火灾、墓地没有魔法卡的时候 ygopro 的 `SELECT_IDLECMD` 里都没有它（`puzzle143_rules`、`puzzle143_rules#1`）。
以前的 4071 局结果不变（397 条记录逐条相同）。

残局 144～147 的 21 条打法里 17 条两边一致走完，3 条 Lean 不允许的那一步 ygopro 也不允许，1 条 Lean 不允许放弃必发效果、
ygopro 自己发动了没有问（`puzzle147_rules#1`）；1160 局随机对局（每个用例 40 局）都两边一致走完，新的记录只有 ygopro
在战斗步骤多出来的时点（timing `0x1000000`）发动光子引导（下面的简化）：
* 星因士 织女一、星因士 左旗一是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_O`，`EVENT_SUMMON_SUCCESS` 之外还登记了 `EVENT_FLIP_SUMMON_SUCCESS`、
  `EVENT_SPSUMMON_SUCCESS`，带 `EFFECT_FLAG_DELAY`：织女一的效果特殊召唤的左旗一、反转召唤的左旗一 ygopro 都问要不要发动
  （`puzzle144_rules#1`、`puzzle144_rules#5`）；左旗一有 `e1:SetCountLimit(1,65056481)`：再用死者苏生特殊召唤的左旗一 ygopro 不提供
  （`puzzle144_rules#3`、`puzzle144_rules#4`）。
* 破晓者只登记了 `EVENT_SPSUMMON_SUCCESS`，没有 `EFFECT_FLAG_DELAY`：通常召唤不诱发（`puzzle145_rules#3`）；死者苏生连锁光子引导、
  破晓者在连锁 2 特殊召唤的话，ygopro 里也错过时点，连锁结算完直接回到 `SELECT_IDLECMD`（`puzzle145_rules#1`、`puzzle145_rules#2`）。
* 圣鸟 仙鹤是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_F`，只有 `EVENT_SPSUMMON_SUCCESS`：灵摆召唤之后 ygopro 自己发动，抽到昼夜的大火灾
  （`puzzle146_line`）；通常召唤的话不抽（`puzzle146_rules#1`、`puzzle146_rules#2`）。
* 守墓的咒术师、石像怪道化师是 `EFFECT_TYPE_TRIGGER_F+EFFECT_TYPE_SINGLE`：反转召唤之后 ygopro 自己发动咒术师的效果（`puzzle147_rules#1`）；
  道化师的对象是 `Duel.SelectTarget(tp,c42647539.filter,tp,LOCATION_MZONE,LOCATION_MZONE,1,1,nil)`（`c:IsFaceup() and c:IsCanChangePosition()`），
  可以是它自己（`puzzle147_rules#3`）；结算 `Duel.ChangePosition(tc,POS_FACEUP_DEFENSE,0,POS_FACEUP_ATTACK,0)`，表侧守备表示的比特机灵
  变成攻击表示（`puzzle147_line`）。
以前的 4275 局结果不变（399 条记录逐条相同）。

残局 148～151 的 23 条打法里 16 条两边一致走完，7 条 Lean 不允许的那一步 ygopro 也不允许；1240 局随机对局（每个用例 40 局）
都两边一致走完。新的记录有两种，都是下面的简化：ygopro 在战斗步骤多出来的时点（timing `0x1000000`）发动战线复归；
先用战线复归特殊召唤星因士 左旗一、再用死者苏生把盖亚剑士放在第 0 格的随机对局里，比较程序已经把左旗一放在了第 0 格：
* 黑羽-极北之布利扎德、遗式兽、疾行机人 双球悠悠、食恶餐刀鬼、天轮之葬送士、极星灵 暗精灵的效果都是
  `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_O`，带 `EFFECT_FLAG_CARD_TARGET`，只登记了 `EVENT_SUMMON_SUCCESS`，没有 `EFFECT_FLAG_DELAY`：
  反转召唤的布利扎德、死者苏生特殊召唤的遗式兽 ygopro 都不问（`puzzle148_rules#3`、`puzzle149_rules#4`）。
* 布利扎德、遗式兽的对象要 `IsCanBeSpecialSummoned(e,0,tp,false,false,POS_FACEUP_DEFENSE)`，结算
  `Duel.SpecialSummon(tc,0,tp,tp,false,false,POS_FACEUP_DEFENSE)`（`puzzle148_rules#1`、`puzzle149_rules#3`）；布利扎德还有
  `e1:SetCode(EFFECT_SPSUMMON_CONDITION)`、`e1:SetValue(aux.FALSE)`：墓地只有布利扎德的话 ygopro 的 `SELECT_IDLECMD` 里没有死者苏生
  （`puzzle148_rules#2`）。
* 双球悠悠的对象是 `c:IsLevelBelow(3) and c:IsSetCard(0x2016)`：墓地只有 4 星的弹珠机卡丁车和「遗式」怪兽的话 ygopro 不问要不要发动，
  模型里效果诱发了、只能不发动（`puzzle149_rules`、`puzzle149_rules#1`）；遗式兽是 `c:IsLevelBelow(4) and c:IsSetCard(0x3a)`
  （`puzzle149_rules#2`）。
* 食恶餐刀鬼是 `not c:IsCode(98780137) and c:IsSetCard(0x8b)`：墓地的另一只食恶餐刀鬼选不了（`puzzle151_rules`）；浮上是
  `c:IsLevelBelow(3) and c:IsRace(0x60040)`（鱼族·海龙族·水族），守备表示（`puzzle151_rules#1`、`puzzle151_rules#2`）；
  极星灵 暗精灵是 `c:IsSetCard(0x42) and c:IsType(TYPE_MONSTER) and c:IsAbleToHand()`（`puzzle151_rules#3`、`puzzle151_rules#4`）；
  天轮之葬送士是 `c:IsLevel(1) and c:IsAttribute(ATTRIBUTE_LIGHT)`，`POS_FACEUP` 特殊召唤，选攻击表示（`puzzle151_rules#5`、`puzzle151_rules#6`）。
* 战线复归的对象要 `c:IsCanBeSpecialSummoned(e,0,tp,false,false,POS_FACEUP_DEFENSE)`：连接怪兽盖亚剑士 ygopro 也不让选
  （`puzzle150_rules`）；守备表示特殊召唤的左旗一照样诱发（`puzzle150_rules#1`）。
以前的 4441 局结果不变（399 条记录逐条相同）。

残局 152～154 的 34 条打法里 24 条两边一致走完，10 条 Lean 不允许的那一步 ygopro 也不允许；1600 局随机对局（每个用例 40 局）
都两边一致走完，新的记录只有 ygopro 在战斗步骤、伤害步骤开始时多出来的时点（timing `0x1000000`、`0x0`、`0x2000`）发动禁忌的圣杯
（下面的简化）。第一版模型在这里有两处和 ygopro 不一样，都是这次的差分测试发现的，提交之前已经改正：
效果无效的怪兽原来连起动效果、诱发效果都去掉了，ygopro 里照样能发动（`effect::is_activateable` 只对持续效果查
`STATUS_DISABLED`），比较程序记下了「ygopro 才有的选项」（发动效果无效的加农炮兵）；改成能发动、处理时什么都不做之后，
效果无效的加农炮兵解放自己发动的效果模型里又给与了 500 伤害（处理时它已经不在场上，查不到效果无效），ygopro 不给
（`add_chain` 在支付代价之前给这一环 `EFFECT_DISABLE_CHAIN`，送去墓地时不重置），所以加了 `Link.negated`：
* 黑色炸弹球、废品同调士、怒气冲冲的队长、起重鹤、锁猫的效果都是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_O`、`EVENT_SUMMON_SUCCESS`，
  结算 `Duel.SpecialSummonStep` 之后给那只怪兽 `EFFECT_DISABLE` 和 `EFFECT_DISABLE_EFFECT`（`e2:SetValue(RESET_TURN_SET)`），
  `SetReset(RESET_EVENT+RESETS_STANDARD)`；同调士探索者用的是 `Duel.SpecialSummon(tc,0,tp,tp,false,false,POS_FACEUP)`。
  黑色炸弹球的对象是 `c:IsLevel(4) and c:IsRace(RACE_MACHINE) and c:IsAttribute(ATTRIBUTE_DARK)`、`POS_FACEUP_DEFENSE`：
  鸟兽族的布拉斯特 ygopro 也不让选（`puzzle152_rules#4`），守备表示的加农炮兵不能改变表示形式（`puzzle152_rules#3`）；
  废品同调士是 `c:IsLevelBelow(2)`（`puzzle152_rules#9`），同调士探索者是 `c:IsSetCard(0x1017)`，起重鹤是 `c:IsLevel(3)`，
  锁猫是 `c:IsLevel(1) and c:IsRace(RACE_BEAST)`（`puzzle154_reborn#1`、`#3`、`#5`）。
* 加农炮兵是 `EFFECT_TYPE_IGNITION`，代价 `Duel.SelectReleaseGroup(tp,nil,1,1,nil)`、`Duel.Release(sg,REASON_COST)`：
  效果无效的加农炮兵解放黑色炸弹球或者自己发动效果，ygopro 都不给与伤害（`puzzle152_rules#1`、`#2`，
  `puzzle154_reborn#6`、`#7`）；死者苏生特殊召唤的加农炮兵给与 500（`puzzle152_rules#10`）。
* 虹蜥是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_F`，登记了 `EVENT_SUMMON_SUCCESS`、`EVENT_SPSUMMON_SUCCESS`、`EVENT_FLIP_SUMMON_SUCCESS`，
  `e1:SetCountLimit(1,70744296)`：废品同调士效果无效特殊召唤的虹蜥 ygopro 照样自己发动，处理时不抽卡（`puzzle152_rules#6`、`#7`）；
  死者苏生特殊召唤的话 `Duel.Draw(p,d,REASON_EFFECT)` 抽 1 张（`puzzle152_rules#8`）。
* 禁忌的圣杯：`Duel.NegateRelatedChain(tc,RESET_TURN_SET)`，`EFFECT_UPDATE_ATTACK` 400、`EFFECT_DISABLE`、`EFFECT_DISABLE_EFFECT`，
  `SetReset(RESET_EVENT+RESETS_STANDARD+RESET_PHASE+PHASE_END)`：冰结界的修验者（`EFFECT_INDESTRUCTABLE_BATTLE`，
  `c:IsAttackAbove(1900)`）不用禁忌的圣杯的话不会被绿宝石龙战斗破坏（`puzzle153_rules`），效果无效、攻击力 1900 以后
  被紫翠玉龙战斗破坏（`puzzle153_rules#1`、`puzzle153_line`）；连锁在加农炮兵的效果上的话
  加农炮兵的效果也无效（`puzzle153_rules#2`）。
* 缔结契约的龙之战士是 `EFFECT_TYPE_IGNITION`、`e1:SetCountLimit(1,id)`，代价 `Duel.DiscardHand(tp,s.costfilter,1,1,REASON_COST+REASON_DISCARD)`，
  对象 `not c:IsCode(id) and c:IsLevelBelow(4) and c:IsRace(RACE_DRAGON)`、`LOCATION_HAND+LOCATION_DECK`：卡组的龙之战士 ygopro 也不让选
  （`puzzle154_rules#1`），第二次发动、卡组里只有龙之战士的时候都不提供（`puzzle154_rules#2`、`#3`）。
* 黑羽-苍炎之修罗是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_O`、`EVENT_BATTLE_DESTROYING`，对象 `c:IsAttackBelow(1500) and c:IsSetCard(0x33)`：
  卡组里只有攻击力 1700 的布拉斯特和不能特殊召唤的布利扎德的话 ygopro 不问要不要发动（`puzzle154_reborn#9`）。
以前的 4619 局结果不变（400 条记录逐条相同）。

残局 155～157 的 24 条打法都两边一致走完；1200 局随机对局（每个用例 40 局）也都两边一致走完，新的记录只有 8 条「ygopro 才有的选项」：残局 155 里反射镜力已经发动过、场上没有魔法陷阱卡的时候，天使的施舍丢弃的格林在 ygopro 里照样发动（下面的简化「没有对象的诱发效果」）。
第一版残局在这里有一处和 ygopro 不一样，是这次的差分测试发现的，提交之前已经改正：`puzzle157_rules` 里自己反转召唤变形壶的两项，
双方卡组只有 2 张和 1 张，ygopro 的 `Duel.Draw(tp,5,REASON_EFFECT)` 抽不够 5 张，双方都输、判平局（模型里卡组没有卡不会输，
下面的简化）；双方卡组改成 5 张。
* 暗黑界的刺客 卡其、暗黑界的策士 格林是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_F`、`EVENT_TO_GRAVE`，条件
  `e:GetHandler():IsPreviousLocation(LOCATION_HAND) and bit.band(r,0x4040)==0x4040`（`REASON_DISCARD`、`REASON_EFFECT` 都要有）：
  天使的施舍 `Duel.DiscardHand(p,nil,2,2,REASON_EFFECT+REASON_DISCARD)` 丢弃的卡其、格林诱发（`puzzle155_rules`、`#1`、`puzzle155_line`），
  闪电旋涡的代价 `Duel.DiscardHand(tp,Card.IsDiscardable,1,1,REASON_COST+REASON_DISCARD)` 丢弃的卡其不诱发（`puzzle155_rules#3`）。
  卡其的对象是 `Duel.SelectTarget(tp,aux.TRUE,tp,LOCATION_MZONE,LOCATION_MZONE,1,1,nil)`，自己的怪兽也能选（`puzzle155_rules#2`）；
  格林的对象是 `c:IsType(TYPE_SPELL+TYPE_TRAP)`。
* 魔轰神兽 凯希的条件只要 `bit.band(r,REASON_DISCARD)~=0`：诡术师的召唤规则 `Duel.SendtoGrave(g,REASON_SPSUMMON+REASON_DISCARD)`
  （`puzzle156_line`、`puzzle156_rules#1`）、闪电旋涡和缔结契约的龙之战士的代价丢弃的凯希都诱发（`puzzle156_rules#2`、`#3`、`#4`），
  诡术师丢弃的卡其不诱发（`puzzle156_rules`）；对象是 `c:IsFaceup()`（`puzzle156_rules#1`）。作为代价丢弃的卡在这一环的连锁处理完以后
  才发动（`puzzle156_rules#2`、`#3`）。卡片反转者的代价 `Duel.DiscardHand(tp,c72767833.costfilter,1,1,REASON_COST)`、
  树熊海獭树熊的代价 `Duel.SendtoGrave(cg,REASON_COST)` 没有 `REASON_DISCARD`，凯希不诱发（`puzzle156_rules#5`、`#6`）。
* 电蛇、伊比的条件还要 `rp==1-tp`：对方的变形壶（`EFFECT_TYPE_SINGLE+EFFECT_TYPE_FLIP`，`Duel.SendtoGrave(g,REASON_DISCARD+REASON_EFFECT)`）
  丢弃的伊比、电蛇诱发（`puzzle157_line`、`puzzle157_rules#1`～`#3`），自己的手札抹杀（`Duel.SendtoGrave(g,REASON_EFFECT+REASON_DISCARD)`）、
  自己的变形壶、自己的天使的施舍丢弃的不诱发，对方手卡里的伊比诱发（`puzzle157_rules#4`～`#6`、`puzzle155_rules#4`～`#6`）；
  电蛇 `Duel.Draw(p,d,REASON_EFFECT)` 抽 2 张，伊比 `Duel.Damage(1-tp,1000,REASON_EFFECT)`（`puzzle157_rules#3`、`#6`）。
* 变形壶、手札抹杀丢弃的卡在效果处理完以后诱发，回合玩家的先组成连锁（`puzzle155_rules#5`、`#6`）；变形壶自己的反转效果是必发效果，
  不能放弃（`puzzle157_rules`）。
以前的 4853 局结果不变（403 条记录逐条相同）。

残局 158～161 的 17 条打法都两边一致走完；1000 局随机对局（每个用例 40 局）也都两边一致走完，没有新的记录。
* 狂怒大地一族是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_F`、`EVENT_BATTLE_DESTROYED`，条件
  `e:GetHandler():IsLocation(LOCATION_GRAVE) and e:GetHandler():IsReason(REASON_BATTLE)`，结算时
  `Duel.GetMatchingGroup(c50957346.filter,tp,LOCATION_MZONE,LOCATION_MZONE,nil)` 全部破坏，过滤条件
  `(c:IsFacedown() or c:GetAttribute()~=ATTRIBUTE_EARTH)`：自爆的狂怒大地诱发，青眼白龙、里侧表示的岩石巨兵和自己的紫翠玉龙都被破坏
  （`puzzle158_line`、`puzzle158_rules#1`）；自己里侧表示的紫翠玉龙、对方里侧表示的圣精灵也被破坏，表侧表示的地属性岩石巨兵不破坏
  （`puzzle158_rules#2`）。对方的寂静深渊一样（`puzzle159_line`、`puzzle159_rules#1`、`#3`），和基因狼人同归于尽也诱发（`puzzle159_rules#2`）；
  必发效果不能放弃（`puzzle158_rules`、`puzzle159_rules`）。
* 电磁蚊是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_FLIP`，过滤条件 `c:IsFaceup() and c:IsRace(RACE_MACHINE)`、双方的 `LOCATION_MZONE`：
  被攻击翻开、被战斗破坏的电磁蚊照样发动，电子龙和攻击它的机械猎手都被破坏（`puzzle161_line`、`puzzle161_rules`、`#1`）；
  自己反转召唤的电磁蚊破坏自己的 X-首领加农和对方的电子龙，对方里侧表示的杂技猴不破坏（`puzzle161_rules#2`）。
* 死之四星瓢虫的过滤条件是 `c:IsFaceup() and c:IsLevel(4)`、`tp,0,LOCATION_MZONE`（只看对方）：自己的 4 星基因狼人不破坏
  （`puzzle160_line`、`puzzle160_rules#1`），对方里侧表示的圣精灵、超量怪兽宝石骑士·珍珠（没有等级）、3 星的岩石巨兵不破坏
  （`puzzle160_rules#2`）。
* 这些效果的 `target` 都是 `if chk==0 then return true end`，什么都破坏不了的时候 ygopro 照样发动（下面的简化「没有对象的诱发效果」）；
  这四道残局和它们的随机对局里，诱发的时候场上总有要破坏的怪兽，所以碰不到这一条。
以前的 5027 局结果不变（403 条记录逐条相同）。

残局 162～166 的 21 条打法都两边一致走完；1240 局随机对局（每个用例 40 局）也都两边一致走完，没有新的记录。
第一次跑的时候残局 165 有 27 局停在氢素龙结算时选卡的那一步（ygopro 不问选哪一只，见下面），比较程序改了之后都一致。
* 国王骑士、自然南瓜、锁链共鸣者都是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_O`、`EVENT_SUMMON_SUCCESS`，用 `SetCondition`
  检查发动条件。国王骑士是 `Duel.IsExistingMatchingCard(c64788463.cfilter,tp,LOCATION_ONFIELD,0,1,nil)`，`cfilter` 是
  `c:IsFaceup() and c:IsCode(25652259)`：王后骑士还是里侧表示的时候不能发动，反转召唤之后能发动（`puzzle162_line`、
  `puzzle162_rules`、`#1`、`#2`）。自然南瓜是 `Duel.GetFieldGroupCount(tp,0,LOCATION_MZONE)~=0`：对方里侧表示的岩石巨兵也算，
  先发动雷击的话不能发动（`puzzle163_line`、`puzzle163_rules`、`#1`）。锁链共鸣者是
  `Duel.IsExistingMatchingCard(c13764881.cfilter,tp,LOCATION_MZONE,LOCATION_MZONE,1,nil)`，`cfilter` 是
  `c:IsFaceup() and c:IsType(TYPE_SYNCHRO)`：对方表侧守备表示的盖亚骑士算、里侧表示的不算，自己的同调怪兽也算
  （`puzzle164_line`、`puzzle164_rules`、`#1`、`#2`）。
* 氢素龙是 `EVENT_BATTLE_DESTROYING`、`aux.bdogcon`，特殊召唤的氢素龙在战斗阶段还能攻击（`puzzle165_line`），破坏守备表示的
  平庸鬼也诱发（`puzzle165_rules`）。它结算时用 `Duel.GetFirstMatchingCard(c22587018.filter,tp,LOCATION_DECK,0,nil,e,tp)`
  自己取卡组里第一只氢素龙，不问选哪一只，`Duel.SpecialSummon(tc,0,tp,tp,false,false,POS_FACEUP)` 再问表示形式；模型里由玩家选
  卡组里的哪一只（都是同名卡，结果一样）。比较程序等 Lean 这边选了卡再回答表示形式（上面「怎么比」的最后一条）。炎狱地狱犬的过滤条件是 `c:IsDefenseBelow(200) and c:IsAttribute(ATTRIBUTE_FIRE) and not
  c:IsCode(23297235)`、薰风鹫是 `c:IsDefenseBelow(1500) and c:IsRace(RACE_PSYCHO) and c:IsAttribute(ATTRIBUTE_WIND)`
  （`puzzle165_rules#1`、`#2`）；魔装战士 地虎是 `c:IsLevelBelow(4) and c:IsType(TYPE_NORMAL)`，
  `Duel.SpecialSummon(g,0,tp,tp,false,false,POS_FACEUP_DEFENSE)`（`puzzle163_rules#2`）。
* 军队龙是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_F`、`EVENT_BATTLE_DESTROYED`，`target` 检查卡组里有没有军队龙：对方必须
  特殊召唤下一只，`POS_FACEUP` 由对方选表示形式（`puzzle166_line`、`puzzle166_rules`），卡组里没有的话不发动（`puzzle166_rules#1`）。地狱治安警察的
  `target` 是 `if chk==0 then return true end`（下面的简化「没有对象的诱发效果」），这里只测了卡组里有平庸鬼的情况
  （`puzzle166_rules#2`、`#3`）。
以前的 5169 局结果不变（403 条记录逐条相同）。

残局 167～169 的 14 条打法都两边一致走完；800 局随机对局（每个用例 40 局）也都两边一致走完，没有新的记录。
* 5 张都是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_F`、`EVENT_BATTLE_START`。双方都没有能响应的卡时 ygopro 不问玩家，
  攻击宣言、伤害步骤开始时的发动和结算都由它自己走完；比较程序在 ygopro 的消息里找到这次发动，对上 Lean 的 `Action.trigger`
  （上面「怎么比」：ygopro 自己发动必发效果）。之后 ygopro 的 `SELECT_BATTLECMD` 里攻击过的怪兽不能再攻击，
  别的怪兽还能攻击，和模型一样（`puzzle167_line`、`puzzle168_line`、`puzzle169_line`）。
* 一刀两断侍的条件是 `e:GetHandler()==Duel.GetAttacker() and d and d:IsFacedown() and d:IsDefensePos()`，结算时只看
  `d:IsRelateToBattle()`：里侧守备表示的食人虫不翻开就被破坏，反转效果不发动，基因狼人还能攻击（`puzzle167_line`、
  `puzzle167_rules#1`）；被效果破坏的杀人番茄不诱发（`puzzle167_rules#3`），表侧守备表示的食人虫不诱发（`puzzle167_rules#2`）。
* 忍者头领 佐助的 `target` 是 `d:IsFaceup() and d:IsDefensePos() and d:IsRelateToBattle()`，刷拉拉骑士的是
  `d:IsPosition(POS_FACEUP_DEFENSE)`，结算时都是 `d:IsRelateToBattle() and d:IsDefensePos()`：刷拉拉骑士、忍者头领 佐助都破坏
  表侧守备表示的千年盾、没有伤害（`puzzle168_line`、`puzzle168_rules#2`）；刷拉拉骑士攻击里侧守备表示的迷宫壁不诱发、进入伤害计算
  （`puzzle168_rules`），忍者头领 佐助攻击攻击表示的平庸鬼不诱发（`puzzle168_rules#1`）。
* 燃烧拳击手 击后脑勺拳手的 `target` 是 `d:IsDefensePos() and d:IsRelateToBattle()`，里侧守备表示的迷宫壁也破坏
  （`puzzle169_line`），攻击攻击表示的平庸鬼不诱发、正常战斗（`puzzle169_rules#3`）。纳米破坏者的 `target` 和结算都是
  `d:IsFaceup() and d:IsLevelBelow(3)`：攻击表示的 1 星平庸鬼也破坏、没有伤害（`puzzle169_rules`），里侧表示的迷宫壁、
  表侧表示的 4 星圣精灵不诱发（`puzzle169_rules#1`、`#2`）。
* 5 张的效果都只在「这张卡攻击」时诱发（`Duel.GetAttacker()==e:GetHandler()`）。
以前的 5345 局结果不变（403 条记录逐条相同）。

残局 170、171 的 6 条打法都两边一致走完；400 局随机对局（每个用例 40 局）也都两边一致走完，没有新的记录。
* 9 张都是 `EFFECT_TYPE_IGNITION`、`SetRange(LOCATION_HAND)`：ygopro 的 `SELECT_IDLECMD` 里是那张手卡的发动（`activate`），
  对上 Lean 的 `Action.activate`；代价（嗜杀恐龙、电虫、傀儡虫是 `Duel.SendtoGrave(c,REASON_COST+REASON_DISCARD)`）不问玩家。
  两张嗜杀恐龙的局面里发动第 1 张之后，ygopro 不再问自己要不要连锁，和模型一样（速度 1，`puzzle170_rules#1`）；战斗阶段
  `SELECT_BATTLECMD` 里也没有它（`puzzle170_rules#2`）。
* 嗜杀恐龙结算时是 `Duel.GetFirstMatchingCard(c80186010.filter,tp,LOCATION_DECK,0,nil)`，`filter` 是
  `c:IsCode(10080320) and c:IsAbleToHand()`：ygopro 自己取卡组里的侏罗纪世界，什么也不问就结算完了，Lean 一侧却停在选卡
  （`Action.choose`）。第一次跑的时候新用例的 406 局里有 126 局在这里停下来（都是残局 170 的：「the Lean side chooses
  a card, ygopro asks SELECT_IDLECMD」）。比较程序加上上面「模型比 ygopro 粗的地方」里检索的那一句之后两边一致：
  侏罗纪世界加入手卡、嗜杀恐龙在墓地（`puzzle170_rules`），发动侏罗纪世界之后巨噬者X 打过电子龙，剑角龙直接攻击
  （`puzzle170_line`）。守墓的司令官、亚特兰蒂斯的战士、赫卡忒利斯、爆裂兽、垃圾食人魔的结算也都是 `Duel.GetFirstMatchingCard`。
* 电虫、傀儡虫的对象是 `c:IsFaceup() and c:IsRace(RACE_MACHINE+RACE_DRAGON) and c:IsControlerCanBeChanged()`、
  `c:IsFaceup() and c:IsRace(RACE_ZOMBIE+RACE_FIEND) and c:IsControlerCanBeChanged()`，结算时
  `Duel.GetControl(tc,tp,PHASE_END,1)`：电虫拿到电子龙（`puzzle171_rules`），傀儡虫通常召唤之后破坏里侧守备表示的平庸鬼，
  电子龙直接攻击（`puzzle171_line`）；随机对局里两边能选的对象也一样（里侧表示的平庸鬼不是傀儡虫的对象）。
* `garbageOgre_once` 不是用例（差分测试只收集名字以 `puzzle` 开头的定理）：卡组里的垃圾王只有卡名和数值。
以前的 5459 局结果不变（403 条记录逐条相同）。

残局 172～174 的 13 条打法都两边一致走完；760 局随机对局（每个用例 40 局）也都两边一致走完，新的记录只有 ygopro 在攻击宣言之后
从手卡发动旋风（攻击宣言的窗口，以及战斗步骤多出来的时点 timing `0x1000000`），和残局 7 的记录一样，都是下面的简化。
* 4 张的 `target` 都是 `Duel.IsExistingMatchingCard(filter,...)`，结算时重新取 `Duel.GetMatchingGroup`，再取
  `g:GetMaxGroup(Card.GetAttack)`（地碎是 `GetMaxGroup(Card.GetDefense)`，地割是 `GetMinGroup(Card.GetAttack)`）；
  `if tg:GetCount()>1` 才 `tg:Select(tp,1,1,nil)`，否则 `Duel.Destroy(tg,REASON_EFFECT)`。槌击两边一样高时 ygopro 问发动的一方
  `SELECT_CARD`（蓝宝石龙、双生精灵），比较程序用 Lean 一侧的 `Action.choose`（`.monster side i`）回答，之后两边一致：选双生精灵的话
  蓝宝石龙直接攻击（`puzzle172_line`），选蓝宝石龙的话破坏的是它（`puzzle172_rules#1`）；只有一只最高时两边都不问
  （`puzzle172_rules#2`）。
* 槌击的 `filter` 是 `c:IsPosition(POS_FACEUP_ATTACK)`，双方的 `LOCATION_MZONE`；地碎是 `c:IsFaceup() and c:IsDefenseAbove(0)`，
  地割是 `c:IsFaceup()`，都只看对方的 `LOCATION_MZONE`：先地割的话破坏攻击力 0 的迷宫壁，之后对方场上只剩连接怪兽，
  ygopro 的 `SELECT_IDLECMD` 里也没有地碎（`puzzle173_rules`）；地割不看里侧表示的平庸鬼（`puzzle173_rules#2`）。
* 万能地雷 阔剑式是 `EVENT_ATTACK_ANNOUNCE`，`filter` 是 `c:IsFaceup() and c:IsAttackPos()`，发动的一方的对方场上：恶魔召唤
  攻击时对手发动，破坏的是攻击力最高的恶魔召唤，攻击结束（`puzzle174_rules`）；蓝宝石龙和双生精灵一样高时 ygopro 问对手
  `SELECT_CARD`，选没有攻击的蓝宝石龙的话双生精灵的攻击继续（`puzzle174_rules#2`），选双生精灵的话这次攻击结束，
  两边接下来的选项也一样（`puzzle174_rules#3`）。
以前的 5515 局结果不变（403 条记录逐条相同）。

残局 175～177 的 16 条打法里 15 条两边一致走完，剩下 1 条是 `puzzle177_rules` 的「反转召唤沙尘之骑士之后放弃」：
Lean 不允许放弃必发的反转效果，ygopro 自己发动了没有问，和 `puzzle19_mandatory` 一样。880 局随机对局（每个用例 40 局）都两边一致走完，没有新的记录。
* 愚蠢的埋葬、愚蠢的副葬、终末之骑士、沙尘之骑士、机关傀儡-剪刀臂、龙骑兵团-军事官的结算都是
  `Duel.SelectMatchingCard(tp,filter,tp,LOCATION_DECK,0,1,1,nil)` 再 `Duel.SendtoGrave(g,REASON_EFFECT)`：ygopro 问发动的一方
  `SELECT_CARD`（卡组里满足条件的卡），比较程序用 Lean 一侧的 `Action.choose`（`.deck i false`）回答，和从卡组检索一样，
  比较程序不用改。愚蠢的埋葬选黑魔术师、青眼白龙都可以，强欲之壶不在选项里（`IsType(TYPE_MONSTER)`，`puzzle175_rules`）；
  愚蠢的副葬只能选魔法·陷阱卡（`IsType(TYPE_SPELL+TYPE_TRAP)`），`SetCountLimit(1,35726888+EFFECT_COUNT_CODE_OATH)`
  让这回合不能再发动：卡组里有黑魔术师和强欲之壶的话 ygopro 只给强欲之壶（`puzzle175_rules#2`、`#3`）。
* 终末之骑士是 `EVENT_SUMMON_SUCCESS`、`EVENT_FLIP_SUMMON_SUCCESS`、`EVENT_SPSUMMON_SUCCESS` 三个 `EFFECT_TYPE_TRIGGER_O`，
  `target` 是 `Duel.IsExistingMatchingCard(tgfilter,tp,LOCATION_DECK,0,1,nil)`：卡组里是青眼白龙、栗子球、黑魔术师的话两边都只能选
  栗子球、黑魔术师（`puzzle176_rules#1`），只有青眼白龙的话两边都不发动（`puzzle176_rules#2`）。机关傀儡-剪刀臂只有
  `EVENT_SUMMON_SUCCESS`，用死者苏生特殊召唤的话两边都不诱发；龙骑兵团-军事官还有 `EVENT_SPSUMMON_SUCCESS`，
  只能选 `c:IsRace(RACE_DRAGON) and c:IsLevelBelow(3)` 的宝贝龙，8 星的青眼白龙不在选项里（`puzzle176_rules#3`～`#5`）。
* 沙尘之骑士是 `EFFECT_TYPE_SINGLE+EFFECT_TYPE_FLIP`（必发），`tgfilter` 是 `c:IsType(TYPE_MONSTER) and c:IsAttribute(ATTRIBUTE_EARTH)`：
  黑魔术师不在选项里，岩石巨兵、暗黑骑士 盖亚都可以（`puzzle177_rules#1`）。它的 `target` 是 `if chk==0 then return true end`，
  卡组里没有地属性怪兽时 ygopro 也照样发动，模型里不发动（下面的简化「没有对象的诱发效果」）；
  卡组里只有黑魔术师的局面（`puzzle177_rules#2`）里 ygopro 发动了也什么都不送、没有问任何人，反转召唤之后直接回到
  `SELECT_IDLECMD`，所以比较程序看不出差别：打法和 40 局随机对局都记为两边一致。
以前的 5623 局结果不变（405 条记录逐条相同）。

残局 178～181 的 25 条打法里 10 条两边一致走完，15 条 Lean 不允许的那一步 ygopro 也不允许；1320 局随机对局（每个用例 40 局）
都两边一致走完，没有新的记录。
* 强欲而贪欲之壶的代价是 `Duel.GetDecktopGroup(tp,10)` 的 `FilterCount(Card.IsAbleToRemoveAsCost,nil,POS_FACEDOWN)==10`
  和 `Duel.GetFieldGroupCount(tp,LOCATION_DECK,0)>=12`，再 `Duel.Remove(g,POS_FACEDOWN,REASON_COST)`：不用选，ygopro 不问，
  之后的场面（除外的 10 张、剩下的 2 张卡组）两边一致（`puzzle178_line`、`puzzle178_rules`）。先用了强欲之壶（卡组剩 10 张）、
  卡组只有 11 张的时候 ygopro 的 `SELECT_IDLECMD` 里没有它；用了它之后卡组空了，强欲之壶也不在里面（`puzzle178_rules#2`～`#4`）。
* 我我我抽卡、偷偷靠近的黑暗、深海咏叹调、终结之始的代价是 `Duel.SelectMatchingCard(tp,cfilter,tp,LOCATION_GRAVE,0,n,n,nil)`
  再 `Duel.Remove(g,POS_FACEUP,REASON_COST)`：ygopro 在发动时问发动的一方 `SELECT_CARD`（墓地里满足条件的卡，正好 `n` 张）。
  差分测试的 Lean 程序在合法动作里标出代价是除外墓地的卡的发动（`"graveCost": true`），这时代价里的编号是墓地的卡的编号，
  比较程序按编号找到墓地的卡来回答。Lean 不允许的选法：选了 ygopro 不给的卡（我我我抽卡选了黑魔术师，`IsSetCard(0x54)`；
  偷偷靠近的黑暗选了光属性的青眼白龙；深海咏叹调选了暗属性的栗子球）或者张数不对（我我我抽卡只选 2 只）时，
  比较程序不回答这一问，记为「两边都不允许」（`puzzle179_rules`、`#1`、`#3`，`puzzle180_rules#2`）。
  墓地里满足条件的卡不够（我我我书记只有 2 只）、终结之始的 `condition`（`IsExistingMatchingCard(Card.IsAttribute,…,7,nil,ATTRIBUTE_DARK)`）
  不满足（6 只暗属性加 1 只地属性）、卡组不到 3 张（`IsPlayerCanDraw(tp,3)`）时 ygopro 的 `SELECT_IDLECMD` 里没有它们
  （`puzzle179_rules#2`、`puzzle180_rules#4`、`#5`）。
* 结算时的检索：偷偷靠近的黑暗只给 `c:IsLevel(4) and c:IsAttribute(ATTRIBUTE_DARK)` 的恶魔士兵（7 星的黑魔术师不在选项里，
  `puzzle180_rules#1`），深海咏叹调只给 `c:IsLevelBelow(4) and c:IsRace(RACE_SEASERPENT)` 的暗黑之海龙兵（5 星的海龙神不在选项里，
  `puzzle179_rules#5`）。
* 龙棋战术的代价是 `Duel.GetReleaseGroup(tp):Filter(rfilter,nil,tp)` 里选 2 只（`c:IsRace(RACE_DRAGON) and (c:IsControler(tp) or c:IsFaceup())`：
  自己的里侧表示的宝贝龙也行，`puzzle181_line`），结算时只给 `c:IsRace(RACE_DRAGON) and c:IsLevel(8)` 的青眼白龙
  （`puzzle181_rules#1`）；岩石巨兵不是龙族、卡组里只有 7 星的真红眼黑龙时 ygopro 的 `SELECT_IDLECMD` 里没有它（`puzzle181_rules#2`、`#3`）。
以前的 5749 局结果不变（405 条记录逐条相同）。

残局 182～186 的 27 条打法里 15 条两边一致走完，12 条 Lean 不允许的那一步 ygopro 也不允许；1480 局随机对局（每个用例 40 局）里
1466 局两边一致走完，14 局停在「连锁上发动的对象」（下面的简化）。这一轮找到并改正了第 11 条（反射镜力的发动条件），
比较程序改了三处（重新选择攻击对象、解放的代价、连锁上发动的对象）：
* 雷轰是 `local ct=Duel.Destroy(g,REASON_EFFECT)` 再 `Duel.Damage(1-tp,ct*300,REASON_EFFECT)`（`g` 是自己场上 `aux.TRUE` 的怪兽）：
  衍生物、里侧表示的怪兽也算，替罪羊的 4 只衍生物加巨斧袭击者是 1500（`puzzle182_line`、`puzzle182_rules`）。
  冰晶破坏双方场上 `c:IsFaceup() and c:IsAttribute(ATTRIBUTE_WATER)` 的怪兽，再数 `Duel.GetOperatedGroup():FilterCount(ctfilter,nil)`
  （`ctfilter` 是 `c:IsLocation(LOCATION_GRAVE) and c:IsAttribute(ATTRIBUTE_WATER)`）乘 500，里侧表示的海原的女战士不破坏
  （`puzzle183_line`、`puzzle183_rules`、`#1`）。
* 粗人对刺是 `tc:IsRelateToEffect(e) and Duel.Destroy(tc,REASON_EFFECT)~=0` 才 `Duel.Draw(tp,1,REASON_EFFECT)`（鱼弹突击是
  `tc and tc:IsRelateToEffect(e) and Duel.Destroy(tc,REASON_EFFECT)>0`）：
  抽到的火球两边一致（`puzzle184_line`）。代价是解放怪兽、以场上的卡为对象的发动，差分测试的 Lean 程序在动作里写出对象那张卡
  （`"targetId"`、`"targetName"`，编号是解放之后的局面里的），比较程序按它找 ygopro 的卡：鱼弹突击解放大白鲨、以自己魔法陷阱区的
  第 0 张为对象，那是反射镜力（鱼弹突击自己已经不算，`puzzle184_rules#4`）。
* 解放的代价：粗人对刺是 `Duel.SelectReleaseGroup(tp,cfilter,1,1,c,c,tp)`（`cfilter` 要战士族、场上还有别的卡可以当对象），
  威风妖怪旋风是 `c:IsRace(RACE_SPELLCASTER) and c:IsAttribute(ATTRIBUTE_WIND)`。Lean 动作要解放的怪兽 ygopro 不给的话，比较程序
  以前会拿后面的对象去回答解放的那一问（电脑网交叉清除要解放黑魔术师，比较程序选了作为对象的骑狮机兽，记成「Lean 不允许、
  ygopro 允许」）；现在不回答，记为「两边都不允许」（`puzzle184_rules`、`puzzle185_rules#1`）。
* 威风妖怪旋风的随机对局里，盖亚攻击千年盾时发动威风妖怪旋风解放霞之谷的看守者、破坏食人玩偶：攻击对象还在，ygopro 也问要不要
  重新选择攻击对象（下面的简化）。比较程序以前回答「不」，ygopro 就结束了这次攻击（Lean 7300、ygopro 8000）；现在回答「是」、
  再选千年盾，两边一致。
* 青眼白龙先变成守备表示、精灵剑士攻击、粗人对刺解放精灵剑士之后，ygopro 不再问对手要不要发动反射镜力（第 11 条），
  模型里原来还能发动；改正之后两边一致（`puzzle184_rules#5`、`#6`）。
* 粗人对刺以盖放的火灵术-「红」（或者反射镜力）为对象、对手连锁发动它的话，ygopro 里结算完的那张卡留在场上直到整个连锁结束，
  粗人对刺破坏它、抽到火球，模型里对象已经离场、不抽卡；对手先发动了火灵术-「红」的话 ygopro 里还能以它为对象发动粗人对刺。
  都是「正在连锁上发动的魔法陷阱卡不在场上」这条简化（下面），比较程序记为「连锁上发动的对象」停下来（`puzzle184_rules#3`）。
* 新的「ygopro 才有的选项」：冰晶、替罪羊、威风妖怪旋风、鱼弹突击、电脑网交叉清除、威风妖怪龙卷、粗人对刺在战斗步骤多出来的时点
  （timing `0x1000000`），火灵术-「红」在主要阶段结束时、改变表示形式之后（timing `0x4`、`0x800`），都是下面的简化。
以前的 5939 局结果不变（405 条记录逐条相同）。

残局 187～191 的 27 条打法里 9 条两边一致走完，18 条 Lean 不允许的那一步 ygopro 也不允许；1480 局随机对局（每个用例 40 局）
都两边一致走完，新的记录只有 ygopro 在战斗步骤多出来的时点（timing `0x1000000`）发动超兽的咆哮（下面的简化）。
比较程序改了三处（对象太少、有 ygopro 不给的对象、只是顺序不同的对象，见上面「怎么比」第 6 条）：
* 6 个脚本的发动都在 `target` 里 `Duel.SelectTarget`，结算是 `Duel.GetChainInfo(0,CHAININFO_TARGET_CARDS)` 再
  `Filter(Card.IsRelateToEffect,nil,e)`、`Duel.Destroy(…,REASON_EFFECT)`：结算时还在的对象才破坏，和模型一样。
* 二重旋风是两次 `SelectTarget`：先 `SelectTarget(tp,c75652080.filter,tp,LOCATION_ONFIELD,0,1,1,e:GetHandler())`（自己的魔法·陷阱卡），
  再 `SelectTarget(tp,c75652080.filter,tp,0,LOCATION_ONFIELD,1,1,nil)`（对方的）。第一个对象是自己的怪兽或者对方的卡的话
  ygopro 不给，两边都不允许（`puzzle187_rules#1`、`#3`）；两个对象顺序反过来是同一组卡（`#2`）；自己场上没有别的魔法·陷阱卡的话
  Lean 动作要的卡不存在（`#4`）。
* 超兽的咆哮先 `SelectTarget(tp,s.desfilter,tp,LOCATION_MZONE,0,1,1,nil,tp,c)`（自己的怪兽），再
  `SelectTarget(tp,nil,tp,0,LOCATION_ONFIELD,1,1,Group.FromCards(g1:GetFirst(),c))`（对方的卡），
  `SetCountLimit(1,id+EFFECT_COUNT_CODE_OATH)`：两个对象都是对方的、都是自己的都不行，第一张结算之后 ygopro 的 `SELECT_IDLECMD`
  里没有第二张（`puzzle188_rules`、`#1`、`#2`）。精灵剑士攻击之后在战斗阶段发动，两边一致（`puzzle188_line`）。
* 神鸟攻击、崩界的守护龙的代价是 `Duel.SelectReleaseGroup(tp,costfilter,1,1,c,c,tp)`（`costfilter` 是 `IsRace(RACE_WINDBEAST)`、
  `IsRace(RACE_DRAGON)`，还要场上有 2 张别的卡可以当对象），对象是 `SelectTarget(tp,nil,tp,LOCATION_ONFIELD,LOCATION_ONFIELD,2,2,c)`：
  解放黑魔术师的话 ygopro 只给鹰身女郎（两只青眼白龙），两边都不允许（`puzzle189_rules`、`#2`）；只选 1 个对象的话
  ygopro 要 2 个，比较程序以前补上一张别的卡、记成「Lean 不允许、ygopro 允许」，现在不回答（`#1`）。
  崩界的守护龙 `SetCountLimit(1,47393199+EFFECT_COUNT_CODE_OATH)`，第一张结算之后第二张不能发动（`#4`）。
* 双龙卷是 `Duel.DiscardHand(tp,Card.IsDiscardable,1,1,REASON_COST+REASON_DISCARD)` 再
  `SelectTarget(tp,c43898403.filter,tp,LOCATION_ONFIELD,LOCATION_ONFIELD,1,2,e:GetHandler())`：只选 1 张也可以（`puzzle190_rules`）；
  以自己的黑魔术师和反射镜力为对象的话 ygopro 只给反射镜力，比较程序以前只回答反射镜力、ygopro 接受了 1 张，记成
  「Lean 不允许、ygopro 允许」，现在记为「两边都不允许」（`#2`）；两张的顺序反过来是同一组卡（`#1`）；不丢弃的话 ygopro 先问
  丢弃哪张，比较程序不回答（`#3`）；先用了火球、没有手卡的话 ygopro 的 `SELECT_IDLECMD` 里没有它（`#4`）。
* 沙尘之大风暴的代价是 `Duel.GetActivityCount(tp,ACTIVITY_BATTLE_PHASE)==0`，再给自己加上这回合的 `EFFECT_CANNOT_BP`
  （`EFFECT_FLAG_OATH`），对象是 `SelectTarget(tp,Card.IsType,tp,LOCATION_ONFIELD,LOCATION_ONFIELD,1,2,e:GetHandler(),TYPE_SPELL+TYPE_TRAP)`：
  发动之后 ygopro 的 `SELECT_IDLECMD` 里没有进入战斗阶段（`puzzle191_rules`），不能以自己为对象（`#1`），进行过战斗阶段的话
  不能发动（`#2`）。
* 残局 187 用超重力网而不用和平使者：和平使者的 `EVENT_PHASE+PHASE_STANDBY` 的效果在 ygopro 的准备阶段的 `SELECT_CHAIN` 里
  是必须处理的一项（`forced`），摆局面时从抽卡阶段走到主要阶段 1 的路上回答「不发动」被拒绝（和残局 17 一样）。模型没有准备阶段，
  超重力网（`EFFECT_CANNOT_ATTACK`，`IsLevelAbove(4)`）没有准备阶段的效果。
以前的 6151 局结果不变（413 条记录逐条相同）。

残局 192～198 的 31 条打法里 18 条两边一致走完，13 条 Lean 不允许的那一步 ygopro 也不允许；2000 局随机对局（每个用例 40 局）里1989 局两边一致走完，11 局停在「连锁上发动的对象」（`puzzle195_lp10000`：宇宙旋风以盖放的生命转换为对象、对手连锁发动它，ygopro 里结算完的生命转换留在场上、被宇宙旋风除外，模型里它已经送去墓地，下面的简化）。新的「ygopro 才有的选项」也都是下面的简化：手卡的旋风、宇宙旋风以正在连锁上发动的反射镜力、生命转换为对象；对手在主要阶段结束时、改变表示形式之后、战斗步骤结束时、战斗阶段结束时（timing `0x4`、`0x800`、`0x4000000`、`0x10`）发动生命转换；自己在战斗步骤多出来的时点（timing `0x1000000`，还有英豪礼物抽到旋风、连锁结束之后的 `0xa18000`）发动生命转换、伤停补时、对活路的希望、旋风。基本分的条件和结算都和脚本一样：
* 死亡流星的条件是 `Duel.GetLP(1-tp)>3000`，古之叶是 `Duel.GetLP(tp)>=9000`、代价 `Duel.PayLPCost(tp,2000)`、
  `Duel.IsPlayerCanDraw(tp,2)`：基本分不满足条件的话 ygopro 的 `SELECT_IDLECMD` 里没有它们（`puzzle192_rules`、`puzzle193_rules`）。
* 身份转换的 `target` 是 `Duel.GetLP(tp)>Duel.GetLP(1-tp)`，结算时 `if lp1>lp2 then` 才 `Duel.SetLP` 交换；生命转换的条件是
  `Duel.GetLP(tp)-Duel.GetLP(1-tp)>=8000 or Duel.GetLP(1-tp)-Duel.GetLP(tp)>=8000`，结算是两次 `Duel.SetLP(…,3000)`；
  伤停补时的条件 `Duel.GetLP(1-tp)>=4000 and Duel.GetLP(tp)~=Duel.GetLP(1-tp)-1000` 在结算时再看一次，
  `SetCountLimit(1,72453068+EFFECT_COUNT_CODE_OATH)`。
* 英豪礼物的条件是 `Duel.GetLP(1-tp)<=2000`、`Duel.IsPlayerCanDraw(tp,2)`，结算时 `if Duel.GetLP(1-tp)==8000 then return end`，
  `SetCountLimit(1,95920682+EFFECT_COUNT_CODE_OATH)`。
* 对活路的希望的条件是 `Duel.GetLP(tp)<=Duel.GetLP(1-tp)-1000`，代价 `Duel.CheckLPCost(tp,1000)`，`target` 里用
  `local lp=Duel.GetLP(tp)-cost` 算支付了代价之后能抽几张（`Duel.IsPlayerCanDraw`），结算时按那时相差的数 `math.floor(s/2000)` 抽卡。
* 不能发动的打法：死亡流星在对方 3000 时、先攻击（对方剩 1000）之后（`puzzle192_rules#1`、`#2`），古之叶在自己 8500 时、卡组只有 1 张时（`puzzle193_rules`、`#2`），生命转换在相差 7999 时（`puzzle194_rules`），宇宙旋风支付了 1000 之后对手连锁生命转换（`puzzle195_rules#1`），伤停补时在对方 3999 时、自己已经比对方少 1000 时（`puzzle196_rules`、`#3`），自己 100 时的洗脑（`#1`），对活路的希望在相差 999 时、要抽 2 张而卡组只有 1 张时（`puzzle197_rules`、`#3`），双方基本分一样时的身份转换、卡组只有 1 张时的英豪礼物（`puzzle198_rules#2`、`#3`），ygopro 里也都不能发动（`SELECT_IDLECMD` 里没有，宇宙旋风之后也不问对手要不要连锁）。同一方连锁两张身份转换只交换一次（`puzzle198_rules#1`），自己多 8000 以上也能发动生命转换（`puzzle194_rules#2`），两边一致。
全部用例重跑一遍（每个用例 5 局随机对局），新的用例还有在战斗步骤多出来的时点（timing `0x1000000`）发动英豪礼物（`puzzle198_rules` 的随机对局），也是下面的简化；以前的 6363 局结果不变（414 条记录逐条相同）。

残局 199～202 的 17 条打法里 12 条两边一致走完，5 条 Lean 不允许的那一步 ygopro 也不允许；1120 局随机对局（每个用例 40 局）全部两边一致走完。差分测试的 Lean 程序和比较程序都不用改：召唤成功的窗口本来就对上 ygopro 的 `EVENT_SUMMON_SUCCESS`、`EVENT_FLIP_SUMMON_SUCCESS`、`EVENT_SPSUMMON_SUCCESS` 之后的那一问（timing `0x40`、`0x100`、`0x80`）。
* 落穴的条件是 `ep~=tp and tc:IsFaceup() and tc:GetAttack()>=1000`，结算时 `tc:IsFaceup() and tc:IsRelateToEffect(e) and tc:GetAttack()>=1000` 才 `Duel.Destroy`；奈落的落穴对通常召唤、反转召唤和落穴一样（1500），对特殊召唤 `Duel.SetTargetCard(eg)`（召唤的全部怪兽），结算时 `eg:Filter` 出还表侧表示、攻击力 1500 以上、`IsRelateToEffect` 的，`Duel.Destroy(g,REASON_EFFECT,LOCATION_REMOVED)`：灵摆召唤的 2 只一起除外（`puzzle201_rules`），连锁月之书变成里侧表示的不破坏（`puzzle201_moon`），ygopro 里也一样。
* 激流葬的 `target` 只要场上有怪兽（`Duel.IsExistingMatchingCard(aux.TRUE,tp,LOCATION_MZONE,LOCATION_MZONE,1,nil)`），不看谁召唤的：自己召唤之后自己发动（`puzzle200_line`）。伏兵的条件是 `ep~=tp`，只有 `EVENT_SUMMON_SUCCESS`、`EVENT_FLIP_SUMMON_SUCCESS`，`Duel.SpecialSummon(g,0,tp,tp,false,false,POS_FACEUP)` 让发动的一方选表示形式（`puzzle199_line` 选守备表示）。
* 不能发动的打法：对手手卡没有能特殊召唤的怪兽时的伏兵、没有召唤就进入战斗阶段时的伏兵（`puzzle199_rules#1`、`#2`），召唤之前（开放状态）的激流葬（`puzzle200_rules`），响应灵摆召唤的落穴（`puzzle201_rules#2`），连锁旋风的激流葬（`puzzle202_rules#1`），ygopro 里也都不能发动。
* 新的「ygopro 才有的选项」都是已知的简化：血腥魔兽人攻击时被战斗破坏、死者苏生把它从自己墓地特殊召唤之后自己发动激流葬（timing `0x808080`，效果的特殊召唤，下面的简化）；对手的激流葬结算之后在召唤成功的窗口里从手卡发动旋风（只能以结算完的激流葬为对象：ygopro 里它这时还在场上，和残局 119 的进入禁止！No Entry！！一样，下面的简化「正在连锁上发动的魔法陷阱卡不在场上」）；在战斗步骤多出来的时点（timing `0x1000000`）从手卡发动旋风。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 6644 局结果不变（442 条记录逐条相同）。

残局 203～205 的 20 条打法里 10 条两边一致走完，10 条 Lean 不允许的那一步 ygopro 也不允许；1160 局随机对局（每个用例 40 局）全部两边一致走完。
* 「从以下效果选择 1 个发动」：Lean 程序给这样的卡的发动加上 `"mode"`（选的是第几个效果，`Target.split`）。隐居者的猛毒药、闪电风暴在 `target` 里
  `Duel.SelectOption`（隐居者的猛毒药：`Duel.SelectOption(tp,aux.Stringid(8842266,0),aux.Stringid(8842266,1))`；闪电风暴只列出现在能发动的效果，
  只有 1 个也问），比较程序按 Lean 选的效果回答 `SELECT_OPTION`（选项是 `aux.Stringid(code,k)`，即 `code*16+k`）。治安战警队对决的两个效果各是一个
  `EFFECT_TYPE_ACTIVATE`（`SetDescription(aux.Stringid(69761020,0))`、`(…,1)`，共用 `SetCountLimit(1,69761020+EFFECT_COUNT_CODE_OATH)`），
  `SELECT_IDLECMD`、`SELECT_CHAIN` 里同一张卡有两个发动：比较程序按描述找 Lean 选的那一个。
* 闪电风暴的条件是 `Duel.GetFieldGroup(tp,LOCATION_ONFIELD,0)` 里 `Card.IsFaceup` 的卡 0 张（里侧守备表示的怪兽不算：`puzzle204_rules#2`），
  第 1 个效果要对方场上有攻击表示的怪兽（`Card.IsPosition,nil,POS_ATTACK`），第 2 个效果要对方场上有别的魔法·陷阱卡；
  `SetCountLimit(1,14532163+EFFECT_COUNT_CODE_OATH)`。治安战警队对决的第 1 个效果 `Duel.SpecialSummon(g,0,tp,tp,false,false,POS_FACEUP_DEFENSE)`，
  第 2 个效果 `Duel.SelectTarget` 自己墓地的「治安战警队」怪兽。隐居者的猛毒药 `chk==0` 时 `return true`，不取卡作为对象（`EFFECT_FLAG_PLAYER_TARGET`）。
* 不能发动的打法：隐居者的猛毒药的第 3 个效果（`puzzle203_rules#1`：ygopro 只有效果 0、1），以怪兽为对象发动隐居者的猛毒药（`#2`：ygopro 选了效果，
  不问对象），召唤了血腥魔兽人之后的闪电风暴（`puzzle204_rules#1`），对方只有守备表示的怪兽时闪电风暴的第 1 个效果（`#3`：ygopro 只有效果 1），
  第 2 张闪电风暴（`#5`），自己场上有表侧表示的场地魔法时的闪电风暴（`#6`），攻击表示特殊召唤拔刃者（`puzzle205_rules`：ygopro 不问表示形式），
  墓地没有「治安战警队」怪兽时治安战警队对决的第 2 个效果（`#4`：对象不存在）、手卡没有时的第 1 个效果（`#3`：ygopro
  只有另一个发动），第 2 张治安战警队对决（`#5`），
  ygopro 里也都不能发动。以怪兽为对象发动隐居者的猛毒药，ygopro 发动了卡、没有问对象：比较程序以前只在 ygopro 把这次发动对上 Lean 的动作
  （`claimed`）时才这样判断，现在 ygopro 的消息里有这张卡的 `CHAINING` 也算。
* 新的「ygopro 才有的选项」都是已知的简化：对手在主要阶段结束、改变表示形式之后、连锁结算之后、战斗阶段开始和结束、战斗步骤结束时
  （timing `0x4`、`0x800`、`0x828000`、`0x848000`、`0x8`、`0x10`、`0x4000000`）发动盖着的隐居者的猛毒药，自己在战斗步骤多出来的时点
  （timing `0x1000000`）从手卡发动隐居者的猛毒药。
* 用例到了 1250 个，`DiffTest/Cases.lean` 把全部用例放在一个定义里的话编译时递归层数超过上限：现在每 256 个用例一个定义。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 6801 局结果不变（447 条记录逐条相同）。

残局 206～208 的 13 条打法里 8 条两边一致走完，5 条 Lean 不允许的那一步 ygopro 也不允许；840 局随机对局（每个用例 40 局）全部两边一致走完。
差分测试的 Lean 程序和比较程序都不用改：变成里侧守备表示的效果是 `SELECT_IDLECMD` 里的一个发动，反转召唤成功时的效果和别的诱发效果一样。
* 6 张卡的「变成里侧守备表示」都是 `EFFECT_TYPE_IGNITION`，`target` 里 `chk==0` 时 `return c:IsCanTurnSet() and c:GetFlagEffect(id)==0`，
  发动时 `c:RegisterFlagEffect(id,RESET_EVENT+RESETS_STANDARD-RESET_TURN_SET+RESET_PHASE+PHASE_END,0,1)`（变成里侧表示也不重置），
  结算时 `if c:IsRelateToEffect(e) and c:IsFaceup() then Duel.ChangePosition(c,POS_FACEDOWN_DEFENSE)`。反转召唤成功时的效果是
  `EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_F`、`EVENT_FLIP_SUMMON_SUCCESS`：被攻击翻开的隐形鸟不诱发（`puzzle206_rules#5`），ygopro 里也一样。
* 效果改变表示形式之后还能反转召唤：`card::is_can_be_flip_summoned` 只看 `STATUS_CANNOT_CHANGE_FORM`，效果的 `Duel.ChangePosition` 不设它
  （`puzzle206_line`、`puzzle207_line`、`puzzle208_line`）；这回合召唤的隐形鸟设了，变成里侧表示之后 ygopro 的 `SELECT_IDLECMD` 里也没有反转召唤
  （`puzzle206_rules#4`）。
* 不能发动的打法：反转召唤之后再发动（`puzzle206_rules#1`、`puzzle208_rules#2`：`GetFlagEffect(id)` 还是 1），连锁月之书变成了里侧表示之后
  再发动（`puzzle206_rules#3`：ygopro 只有反转召唤），里侧表示的石像迎击炮（`puzzle208_rules#3`），ygopro 里也都不能发动。连锁月之书的话
  这个效果什么都不做（`c:IsFaceup()` 不成立），还能反转召唤、给与 1000 伤害（`puzzle206_rules#2`），两边一致。
* 新的「ygopro 才有的选项」都是已知的简化：对手在主要阶段结束、改变表示形式之后、给与伤害的连锁结算之后、战斗阶段结束、战斗步骤结束时
  （timing `0x4`、`0x800`、`0x28000`、`0x10`、`0x4000000`）发动盖着的月之书，在战斗步骤多出来的时点（timing `0x1000000`）发动月之书。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 6966 局结果不变（480 条记录逐条相同）。

残局 209～211 的 15 条打法里 10 条两边一致走完，5 条 Lean 不允许的那一步 ygopro 也不允许；840 局随机对局（每个用例 40 局）全部两边一致走完。
差分测试的 Lean 程序不用改；比较程序回答 `SELECT_TRIBUTE` 时按每张卡的 `release_param` 加起来算，以前按张数算。
* ygopro 的 `field::get_summon_release_list` 给受 `EFFECT_DOUBLE_TRIBUTE` 影响的怪兽 `release_param = 2`，别的是 1；`MSG_SELECT_TRIBUTE`
  里每张卡后面写着它的 `release_param`。`field::select_tribute` 选的张数超过 `max`、或者 `release_param` 加起来不到 `min` 的话 `MSG_RETRY`。
  以前按张数算，只解放帝王海马上级召唤青眼白龙（`puzzle209_line`）时比较程序会再补选一只；现在按加起来的数算，两边一致。
* 14 张卡的脚本都是 `EFFECT_TYPE_SINGLE`，没有 `EFFECT_FLAG_SINGLE_RANGE`，条件都是
  `(ec:IsFaceup() or c:GetControler()==ec:GetControler())`：`effect::is_available` 只在有 `SINGLE_RANGE` 时看表侧表示，所以自己的里侧表示的
  帝王海马也算 2 只（`puzzle209_rules#1`）；效果无效（`STATUS_DISABLED`）时不可用，被禁忌的圣杯无效之后只算 1 只（`puzzle209_rules#4`、`#5`）。
* 不能召唤的打法：只解放帝王海马召唤黑魔术师（`puzzle209_rules#3`：ygopro 的 `SELECT_IDLECMD` 里就没有召唤）；只解放被禁忌的圣杯无效的
  帝王海马召唤青眼白龙（`puzzle209_rules#4`），只解放双价体召唤青眼白龙、只解放帝王海马召唤黑魔术师（`puzzle210_rules#1`、`#2`），只解放圣构体
  召唤雷魔神-桑迦（`puzzle211_rules`）：场上的两只加起来够，ygopro 的 `SELECT_IDLECMD` 里有召唤，但 `SELECT_TRIBUTE` 只选这 1 只的话
  `MSG_RETRY`。比较程序检查 Lean 不允许的动作时，解放的 `release_param` 加起来不到 `min` 的话不回答这个问题（ygopro 也不能这样解放），
  记作两边都不允许；以前的记录里没有这种情况。
* 新的「ygopro 才有的选项」（每个用例 40 局时）都是已知的简化：自己在战斗步骤、伤害步骤开始时多出来的时点（timing `0x1000000`、`0x0`、
  `0x2000`）发动禁忌的圣杯。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 7084 局结果不变（496 条记录逐条相同）。

残局 212～214 的 17 条打法里 10 条两边一致走完，7 条 Lean 不允许的那一步 ygopro 也不允许；920 局随机对局（每个用例 40 局）全部两边一致走完。
差分测试的 Lean 程序不用改；比较程序回答 `field::summon` 的 `SELECT_OPTION`：上级召唤和不用解放的召唤都可以时，ygopro 问用哪一种
（上级召唤是选项 `1`，召唤手续是它的说明 `aux.Stringid(code,0)`，也就是 `code<<4`），Lean 的召唤不解放的话选召唤手续，否则选 `1`；
只有一种可以时 ygopro 不问。
* 7 张卡的脚本都是 `EFFECT_SUMMON_PROC`，条件是 `minc==0 and c:IsLevelAbove(5) and
  Duel.GetLocationCount(c:GetControler(),LOCATION_MZONE)>0` 再加上卡上写的条件（星间龙 秒差龙的脚本没有 `IsLevelAbove(5)`，它是 8 星）；
  没有 `EFFECT_SET_PROC`，所以不能不解放盖放。强力侵略者数 `Duel.GetFieldGroupCount(c:GetControler(),0,LOCATION_MZONE)`，里侧表示的也算；
  疾风之暗黑骑士 盖亚数 `Duel.GetFieldGroupCount(c:GetControler(),LOCATION_HAND,0)==1`，这张卡还在手卡里。
* 不能召唤、盖放的打法：电子鲨（自己只有里侧表示的彩虹鱼，`puzzle212_rules`）、次世代热炉人（次世代控制员里侧表示，`puzzle212_rules#4`）、
  强力侵略者（地割之后对方只有 1 只，`puzzle214_rules`）不解放召唤，反转召唤彩虹鱼之后不解放盖放电子鲨（`puzzle212_rules#2`）：
  场上有能解放的怪兽，ygopro 的 `SELECT_IDLECMD` 里有召唤（盖放），选了之后 `SELECT_TRIBUTE` 要解放 1 只。比较程序检查 Lean 不允许的
  不解放的召唤、盖放时，ygopro 要解放的话不回答这个问题，记作两边都不允许；以前比较程序会替它选解放的怪兽，
  记成「Lean 不允许、ygopro 允许」（以前的用例里没有这样的打法）。没有能解放的怪兽时 ygopro 的 `SELECT_IDLECMD` 里就没有：不解放盖放迷雾恶魔（`puzzle212_rules#7`），
  手卡有 2 张时召唤疾风之暗黑骑士 盖亚（`puzzle213_rules`，只解放 1 只也一样，`#1`）。
* 新的「ygopro 才有的选项」都是已知的简化：自己在战斗步骤、伤害步骤开始时多出来的时点（timing `0x1000000`、`0x0`、`0x2000`）发动突进。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 7204 局结果不变（496 条记录逐条相同）。

残局 215～217 的 19 条打法全部两边一致走完；1160 局随机对局（每个用例 40 局）全部两边一致走完。
差分测试的 Lean 程序和比较程序都不用改。
* 11 张卡的脚本都是这张卡自己的 `EFFECT_UPDATE_ATTACK`（复王龙EX 还有一个同样条件的 `EFFECT_UPDATE_DEFENSE`），条件是
  `ph==PHASE_DAMAGE or ph==PHASE_DAMAGE_CAL` 再加上卡上写的条件。`processor.cpp` 的战斗处理在第 19 步设好 `PHASE_DAMAGE`
  （伤害步骤开始时的 `EVENT_BATTLE_START` 是第 20 步），攻击宣言时还是 `PHASE_BATTLE_STEP`，所以魔法筒给与的伤害是冲刺战士原本的
  600（`puzzle215_line`、`puzzle215_rules`），电子化明星是 1200（`puzzle215_rules#1`）。
* 比较程序只在两边都静止时比较场上的卡，伤害步骤里的攻击力本身不比较，比较的是战斗之后的基本分和场上的怪兽：
  冲刺战士、电子化明星攻击怪兽和直接攻击（`puzzle215_rules#2`～`#5`），蒸汽机人被攻击、正义盟军 风哮怪被光属性和暗属性的怪兽攻击
  （`puzzle216_rules`～`#3`），人狮兽、复王龙EX 和额外怪兽区、主要怪兽区的流量幽灵、通常怪兽战斗（`puzzle217_rules`～`#3`），
  太阳之战士攻击暗属性的血腥魔兽人（`puzzle217_rules#5`），两边都一样。
* 里侧守备表示的攻击对象在第 21 步翻开，在伤害计算前的时点（第 23 步设好 `PHASE_DAMAGE_CAL`）之前；模型在伤害计算时才翻开
  （Basic.lean 的简化）。伤害计算时两边一样：月之女战士攻击里侧守备表示的青眼白龙，翻开之后算上 1000，破坏青眼白龙（`puzzle217_rules#4`）。
* 新的「ygopro 才有的选项」都是已知的简化：自己在战斗步骤、伤害步骤开始时多出来的时点（timing `0x1000000`、`0x0`、`0x2000`）发动突进。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 7336 局结果不变（502 条记录逐条相同）。

残局 218～221 的 27 条打法里 25 条两边一致走完，1 条两边都不允许，1 条没有比较（见下面）；1400 局随机对局（每个用例 40 局）里
1360 局两边一致走完，`puzzle220_rules#6` 的 40 局没有比较。差分测试的 Lean 程序和比较程序都不用改。
* 找到 1 处模型和 ygopro 不一样，改了模型：对手连锁突进发动内置式机枪、自己再连锁第 2 张突进，机枪结算时
  ygopro 数的是 4 张（手卡 0 张、怪兽 2 只、两张突进），给与 800 伤害；模型只数 3 张，给与 600（随机对局里 9 局停在
  「mine lp: Lean 7400, ygopro 7200」这样的记录上）。`processor.cpp` 里发动的魔法陷阱卡在发动时放进 `core.leave_confirmed`
  （通常魔法陷阱卡设上 `STATUS_LEAVE_CONFIRMED`），`solve_chain` 每结算完一环只把它从 `current_chain` 拿掉（第 10 步），
  整个连锁结算完之后（第 11 步）才把 `leave_confirmed` 里的卡送去墓地；被无效的发动也一样（`operations.cpp` 的 `negate_chain`
  也设上 `STATUS_LEAVE_CONFIRMED`）。所以先结算的第 2 张突进在机枪结算时还在场上。模型以前结算完一环就把卡送去墓地、不再数它，
  现在把它记在 `State.leaving` 里，数场上的卡时也数（`State.chainCards`），连锁结算完清空。改了之后这 9 局都一致走完；
  这条打法也加进了残局（`puzzle218_rules#8`：还是 800）。只有 1 张突进时连锁上的突进也算（`puzzle218_rules#7`），两边一样。
* 魔法筒结算时自己也还在场上：旋风破坏和平使者（或者黑洞）之后新空间侠·火焰甲虫 1300 直接攻击，对手发动魔法筒，弹回 1300
  （`puzzle220_rules#1`、`#2`），两边一样。和平使者还在的话火焰甲虫是 1700，ygopro 的 `SELECT_BATTLECMD` 里也没有攻击，
  记作两边都不允许（`puzzle220_rules`）。
* `puzzle220_rules#6`：自己场上有表侧表示的和平使者，ygopro 在准备阶段问要不要支付 100 基本分（`SELECT_YESNO`），
  到不了主要阶段 1 开始的局面，没有比较（和残局 17 一样，Basic.lean 的简化）。
* 新的「ygopro 才有的选项」都是已知的简化：对手在改变表示形式之后、主要阶段结束、连锁结算之后、战斗阶段开始和结束、
  战斗步骤结束、进入战斗阶段时发动内置式机枪（timing `0x800`、`0x4`、`0x808000`、`0x8`、`0x10`、`0x4000000`、`0x1000000`），
  自己在战斗步骤、伤害步骤开始时多出来的时点（`0x1000000`、`0x0`、`0x2000`、`0x808000`）发动突进。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 7500 局结果不变（511 条记录逐条相同）。

残局 222～224 的 12 条打法里 8 条两边一致走完，4 条两边都不允许；720 局随机对局（每个用例 40 局）全部两边一致走完。
差分测试的 Lean 程序和比较程序都不用改。
* 究极龙骑士、元素英雄 荒野翼侠、新星主、闪光凤凰人的脚本都有 `EFFECT_SPSUMMON_CONDITION`，值是 `aux.fuslimit`
  （只认 `SUMMON_TYPE_FUSION`）：墓地里正规召唤过的究极龙骑士，ygopro 的死者苏生也选不了（`puzzle222_rules`）。
  电子双生龙的脚本只有 `EnableReviveLimit`：没有正规召唤过的选不了（`puzzle222_rules#1`），正规召唤过的可以，
  攻击 2 次（`#2`）。用融合把元素英雄 羽翼侠和爆热女郎融合召唤元素英雄 凤凰人，两边都可以（`#3`）。
* 荒野翼侠的代价检查 `Duel.IsExistingMatchingCard(Card.IsDiscardable,tp,LOCATION_HAND,0,1,nil)`：没有手卡时
  ygopro 的 `SELECT_IDLECMD` 里没有它的效果（`puzzle223_rules#2`）。丢弃两次破坏和平使者和魔法筒（`puzzle223_line`）、
  只破坏和平使者再把突进加在自己身上被魔法筒弹回（`#1`），两边一样；和平使者还在的话 `SELECT_BATTLECMD` 里也没有攻击
  （`puzzle223_rules`）。
* 新星主的效果是 `EVENT_BATTLE_DESTROYING` 的必发效果（`EFFECT_TYPE_TRIGGER_F`，条件 `aux.bdocon`：自己还和对方的怪兽
  在战斗中）：战斗破坏宝贝龙抽到突进（`puzzle224_line`）。闪光凤凰人数的是自己墓地 `IsSetCard(0x3008)` 的卡：
  闪光凤凰人先攻击的话差 700（`puzzle224_rules`）；新星主攻击青眼白龙被战斗破坏、不抽卡，送去墓地之后闪光凤凰人是
  3400（`#1`），两边一样。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 7702 局结果不变（545 条记录逐条相同）。

残局 225～227 的 12 条打法里 10 条两边一致走完，2 条两边都不允许；720 局随机对局（每个用例 40 局）全部两边一致走完。
差分测试的 Lean 程序和比较程序都不用改。
* 音速鸟是 `EVENT_SUMMON_SUCCESS`、`EVENT_FLIP_SUMMON_SUCCESS` 的选发效果（`EFFECT_TYPE_TRIGGER_O`），检索
  `c:GetType()==0x82` 的卡（仪式魔法）：检索混沌的仪式、仪式召唤混沌战士（`puzzle225_line`）两边一样；卡组里只有融合的话
  `chk==0` 时 `Duel.IsExistingMatchingCard` 不成立，ygopro 的 `SELECT_IDLECMD` 里没有它的效果（`puzzle225_rules#1`）。
  上一回合盖放的巴风特反转召唤，检索幻兽王 加泽尔（`#2`），两边一样。
* 混沌终结王是 `EFFECT_TYPE_FIELD+EFFECT_TYPE_TRIGGER_O`（`EVENT_BATTLE_DESTROYED`，`tc:GetReasonCard()==e:GetHandler()`，
  范围是怪兽区），筛选 `c:IsAttackBelow(1600) and c:IsLevelAbove(5)`：恶魔召唤不在 ygopro 的 `SELECT_CARD` 里
  （`puzzle226_rules#1`）；特殊召唤的巴风特不诱发（`puzzle226_rules`）；钥匙鼠被战斗破坏送去墓地、它的效果诱发（`#2`）。
* 自然壁是 `EVENT_TO_GRAVE` 的选发效果、没有 `EFFECT_FLAG_DELAY`：解放它上级召唤的话错过时点，ygopro 也不问
  （`puzzle227_rules#1`）；青龙召唤士有 `EFFECT_FLAG_DELAY`，被解放之后照样发动（`#2`）。自然壁战斗中同归于尽、
  特殊召唤（`POS_FACEUP_ATTACK`）自然蜻蜓（`puzzle227_line`、`puzzle227_rules`），两边一样。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 7804 局结果不变（545 条记录逐条相同）。

残局 228～230 的 18 条打法里 10 条两边一致走完，8 条两边都不允许；960 局随机对局（每个用例 40 局）全部两边一致走完。
差分测试的 Lean 程序和比较程序都不用改。
* 人造人-念力震慑者的脚本是 `EFFECT_CANNOT_TRIGGER`（双方手卡和魔法与陷阱区的陷阱卡，`EFFECT_FLAG_SET_AVAILABLE`）、
  `EFFECT_DISABLE`（魔法与陷阱区的陷阱卡）和 `EVENT_CHAIN_SOLVING` 时的 `Duel.NegateEffect`：召唤成功之后
  神圣防护罩 -反射镜力-、落穴都不在对手的 `SELECT_CHAIN` 里（`puzzle228_rules#2`、`#3`），恶魔召唤的话落穴可以发动
  （`#4`）；召唤之际神之宣告照样能无效它的召唤（`#5`）。超重力网的效果无效，两只直接攻击（`puzzle228_line`）；
  不召唤的话紫翠玉龙不在 `SELECT_BATTLECMD` 的攻击里（`puzzle228_rules`）。
* 王宫的通告的脚本是 `EFFECT_DISABLE`（它以外的陷阱卡）和 `EVENT_CHAIN_SOLVING` 时的 `Duel.NegateEffect`（从魔法与
  陷阱区发动的陷阱卡）：发动之后神圣防护罩 -反射镜力-还在对手的 `SELECT_CHAIN` 里，结算时什么也不做、送去墓地
  （`puzzle229_rules#2`）；不发动的话两只都不能攻击（`puzzle229_rules`、`#1`）。
* 漆黑的战士 狼人、幻影之龙是对方的 `EFFECT_CANNOT_ACTIVATE`（陷阱卡的发动），条件是 `PHASE_BATTLE_START` 到
  `PHASE_BATTLE`：攻击宣言时对手的 `SELECT_CHAIN` 里没有神圣防护罩 -反射镜力-和攻击无力化（`puzzle230_rules#2`～`#4`）；
  主要阶段 2 召唤紫翠玉龙的话落穴可以发动（`#5`）。召唤紫翠玉龙的话攻击无力化可以发动（`puzzle230_rules`），
  神圣防护罩 -反射镜力-把两只都破坏（`#1`）。最初的残局 230 让对手盖放和睦的使者：ygopro 在主要阶段 1 结束时
  （`TIMING_MAIN_END`）就让对手发动，那时漆黑的战士 狼人还不封锁，所以改成了攻击宣言时才能发动的陷阱卡
  （上面第 8 条、下面的简化）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 7906 局结果不变（545 条记录逐条相同）。


残局 231～233 的 23 条打法里 11 条两边一致走完，12 条两边都不允许；1160 局随机对局（每个用例 40 局）全部两边一致走完。
差分测试的 Lean 程序和比较程序都不用改。
* 结界像是 `EFFECT_CANNOT_SPECIAL_SUMMON`（`SetTargetRange(1,1)`，`c:GetAttribute()~=ATTRIBUTE_X`）：深渊之结界像在场上的
  时候死者苏生的对象里没有青眼白龙（`puzzle231_rules`），有恶魔召唤（`#1`）；里侧表示的不封锁（`#2`），地割破坏它之后
  也可以（`puzzle231_line`）。曾被称为神的龟（`IsAttackAbove(1800)`）、后被称为龟的神（`IsAttackBelow(1800)`）、
  正义盟军 D.D.阻隔虫（`IsAttribute(ATTRIBUTE_LIGHT)`）禁止的怪兽 ygopro 也不让选（`#3`～`#9`）。深渊之结界像和精灵剑士
  在场上的时候 `SELECT_IDLECMD` 里只有精怪王的超量召唤，没有宝石骑士·珍珠（`puzzle231_xyz`）。
* 虚无魔人是 `SetTargetRange(1,1)`、没有条件的 `EFFECT_CANNOT_SPECIAL_SUMMON`，加上 `EFFECT_SPSUMMON_CONDITION` 的
  `aux.FALSE`：它在场上的时候 `SELECT_IDLECMD` 里没有死者苏生（`puzzle232_rules`）；解放它上级召唤之后可以
  （`puzzle232_line`），但对象里没有墓地的虚无魔人（`#2`）。
* 虚无之统括者是 `SetTargetRange(0,1)`：对手连锁、进入战斗阶段时对手的 `SELECT_CHAIN` 里没有活死人的呼声
  （`puzzle233_rules`、`#1`）；对方场上的虚无之统括者让自己的 `SELECT_IDLECMD` 里没有死者苏生（`#4`）。场上是恶魔召唤的话
  对手可以连锁活死人的呼声（`#3`）；这个用例的随机对局里 ygopro 还让对手在主要阶段结束、连锁结算完（timing `0x808080`）、
  战斗阶段的其他时点发动活死人的呼声，攻击对象离场时让自己重新选攻击对象，都是已知的简化（下面的简化里的「ygopro 才有的
  选项」和「攻击对象离场之后不重新选择攻击对象」）。
* `puzzle233_rules#2` 少写了一个 `.pass`：攻击宣言之后先有优先权的是自己，`.activateSet 0` 是自己的动作（自己没有盖放的卡，
  两边都不允许），没有测到对手在攻击宣言时发动活死人的呼声。第 69 轮补上了（见下一段）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 8044 局结果不变（545 条记录逐条相同）。


残局 234～235 的 16 条打法里 13 条两边一致走完，3 条两边都不允许；800 局随机对局（每个用例 40 局）全部两边一致走完。
差分测试的 Lean 程序和比较程序都不用改。
* 鹰眼是 `EVENT_SUMMON_SUCCESS` 时的 `Duel.SetChainLimitTillChainEnd`（陷阱卡的发动不行，限制函数不看玩家）：召唤成功
  之后对手的 `SELECT_CHAIN` 里没有落穴（`puzzle234_rules`），召唤精灵剑士的话落穴可以发动（`#1`）。对手可以发动旋风
  （`#2`），自己不能连锁魔法干扰阵（`#3`），召唤精灵剑士的话可以（`#4`）；连锁结束之后攻击宣言时对手的炸裂装甲可以
  发动（`#5`）。`#2`～`#4` 的随机对局里 ygopro 还让对手在主要阶段结束、战斗阶段里的几个时点发动旋风，是已知的简化
  （下面的简化里的「ygopro 才有的选项」）。
* 长枪龙是 `EVENT_DAMAGE_STEP_END`（`GetAttacker()==c and c:IsRelateToBattle()`）时变成表侧守备表示：贯穿伤害之后、
  直接攻击之后场上的表示形式两边一样（`puzzle235_rules`、`#1`），它不在 `SELECT_BATTLECMD` 的攻击里（`#2`）。
  哥布林突击部队是 `EVENT_PHASE+PHASE_BATTLE` 时、`GetAttackedCount()>0` 的话：攻击之后还是攻击表示（`#3`），进入
  主要阶段 2 时变成守备表示（`#4`），没攻击的话不变（`#5`）；攻击无力化让战斗阶段结束的时候，攻击被无效的不变（`#6`，
  没有进入伤害步骤，`attacked_count` 不增加），已经战斗过的变成守备表示（`#7`）。
* `puzzle233_rules#2` 补上了攻击宣言之后自己的 `.pass`：攻击宣言时对手没有 `SELECT_CHAIN`（活死人的呼声不能发动），
  两边都不允许。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 8212 局结果不变（552 条记录逐条相同）。


残局 236～237 的 14 条打法里 10 条两边一致走完，3 条两边都不允许，1 条 Lean 不允许放弃必发效果、ygopro 自己发动了
没有问；720 局随机对局（每个用例 40 局）全部两边一致走完。差分测试的 Lean 程序和比较程序都不用改：卡组按顺序比较，
所以送去墓地的是不是最上面那几张也比较到了。
* 针虫的巢窟是 `target` 里的 `IsPlayerCanDiscardDeck(tp,5)`、结算时 `Duel.DiscardDeck(p,5,REASON_EFFECT)`：卡组只有
  4 张的话 `SELECT_IDLECMD` 里没有它（`puzzle236_rules`）；有 6 张的话两边都只剩第 6 张（`#1`）；对手在召唤成功时发动的话
  送去墓地的是对手的卡组（`#2`）。`#2` 的随机对局里 ygopro 还让对手在主要阶段结束、盖放怪兽之后、战斗阶段里的几个时点发动
  针虫的巢窟，是已知的简化（下面的简化里的「ygopro 才有的选项」）。
* 光之援军的代价是 `IsPlayerCanDiscardDeckAsCost(tp,3)`，检索的 `chk==0` 看卡组里有没有 4 星以下的「光道」怪兽：
  卡组只有 2 张、卡组里没有「光道」怪兽的话 `SELECT_IDLECMD` 里都没有它（`puzzle236_charge`、`#1`）。收录的卡里没有
  「光道」怪兽，检索成功的定理（`chargeOfTheLightBrigade_search`）用的是假想的卡，不比较。
* 针虫是 `EFFECT_TYPE_FLIP` 的必发效果，`chk==0` 直接返回真：ygopro 不问就发动（`puzzle237_rules`），对手卡组只有 2 张、
  空的也照样发动（`#1`、`#2`），对手的针虫被攻击翻开的话送去墓地的是攻击的这一边的卡组（`#3`）。吸血者是
  `EVENT_BATTLE_DAMAGE`、`ep~=tp` 的必发效果：直接攻击之后对手卡组最上面 1 张送去墓地（`#4`），卡组空的也发动（`#5`），
  攻击守备表示的精灵剑士没有伤害就不发动（`#6`）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 8328 局结果不变（583 条记录逐条相同）。


残局 238～240 的 17 条打法里 10 条两边一致走完，7 条两边都不允许；920 局随机对局（每个用例 40 局）全部两边一致走完。
Lean 程序在连锁上写出任意数量特殊召唤从卡组还是手卡选（`"swarm"`），选法 `Target.many` 写成每张的编号和表示形式
（`"picks"`）；比较程序按这些回答 ygopro 的选卡（`SELECT_CARD`）和每张的表示形式（`SELECT_POSITION`）。
* 鬣狗、突击枪犬、英雄小子、首领龟、D少年组的 `target` 是 `GetLocationCount(tp,LOCATION_MZONE)>0` 和卡组（首领龟是手卡）
  里有同名卡：手里没有同名卡的话首领龟的效果不能发动（`puzzle238_rules`），盖放之后反转召唤也诱发（`#1`）；被死者苏生
  特殊召唤的英雄小子把卡组的 2 张特殊召唤之后，这 2 只的效果诱发，但卡组里没有了，`SELECT_IDLECMD` 里没有（`puzzle240_rules#5`）。
* 结算时 `Duel.SelectMatchingCard(tp,…,1,ft,nil,e,tp)`：一张都不选的话 `SELECT_CARD` 不收（`puzzle239_rules`）；自己场上
  还有 3 只平庸鬼的话最多 2 张，选 3 张也不收（`#3`），选 2 张的话两边都剩 1 张在卡组（`#4`）；Lean 只算编号从小到大的选法，
  换个顺序的同一组卡记为两边都不允许（`#1`）。`Duel.SpecialSummon(g,0,tp,tp,false,false,POS_FACEUP)` 每张问表示形式，
  可以守备表示（`#2`）。
* 巨型病毒、迅捷鼯鼠是必发效果，结算时先 `Duel.Damage`（`Duel.Recover`），空位和同名卡都有的话
  `Duel.SelectYesNo(tp,aux.Stringid(code,1))`：Lean 选了卡的话比较程序回答「是」，一张都不选的话回答「否」，对手照样受到
  500 伤害（`puzzle240_rules`）。巨型病毒是 `POS_FACEUP_ATTACK`、迅捷鼯鼠是 `POS_FACEDOWN_DEFENSE`，ygopro 不问表示形式：
  Lean 要的是另一种表示形式的话记为两边都不允许（`#1`、`#3`），迅捷鼯鼠里侧守备表示特殊召唤、回复 1000（`#2`）。
  D少年组 `POS_FACEUP_ATTACK`，之后 `Duel.Damage(tp,ct*1000,REASON_EFFECT)`：特殊召唤 2 只受到 2000 伤害（`#4`）。
比较程序还改了一处：回答 `SELECT_CHAIN`、`SELECT_EFFECTYN` 发动的诱发效果，ygopro 的这次发动（`CHAINING`）记在这个动作上，
后面诱发的同名怪兽（英雄小子特殊召唤的英雄小子）不会把它当成 ygopro 自己发动的必发效果。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 8432 局结果不变（591 条记录逐条相同）。

残局 241～242 的 18 条打法里 15 条两边一致走完，3 条两边都不允许；880 局随机对局（每个用例 40 局）全部两边一致走完。
差分测试的 Lean 程序不用改（离场的原因 `Gone`、`Monster.byRule` 不写进 JSON：ygopro 自己按原因决定发不发动，比较的是
两边问不问、发动之后的局面）。
* 杀人马铃薯、暗海救生圈、XX-剑士 加尔塞姆的 `condition` 是 `bit.band(r,0x41)==0x41`（`REASON_DESTROY+REASON_EFFECT`）和
  `IsPreviousLocation(LOCATION_ONFIELD)`：黑洞之后杀人马铃薯问 `SELECT_EFFECTYN`、杀人番茄不问（`puzzle241_rules`），
  被战斗破坏的杀人马铃薯、加尔塞姆和守备表示的暗海救生圈都不发动（`#1`、`puzzle242_rules#2`、`puzzle242_owner#3`），
  作为上级召唤的解放送去墓地的杀人马铃薯也不发动（`puzzle241_rules#3`）。
* 杀人马铃薯是 `POS_FACEUP_ATTACK`、`not c:IsCode(id)`：卡组里的另一张杀人马铃薯 `SELECT_CARD` 不收（`#5`），卡组里只有
  杀人马铃薯和青眼白龙的话 `chk==0` 不成立、不问（`#6`、`#7`）；ygopro 不问表示形式，Lean 要守备表示的话记为两边都不允许
  （`#4`，比较程序加了和「不问就守备表示」对称的这一种）。
* 加尔塞姆和暗海救生圈都是 `TRIGGER_F`：黑洞之后 ygopro 用 `SELECT_CHAIN` 让自己一个一个放上连锁，比较程序按 Lean 的顺序回答。
  加尔塞姆先结算的话检索安娜佩瑞拉、暗海救生圈再抽到死者苏生（`puzzle242_line`），反过来的话暗海救生圈抽到安娜佩瑞拉，
  加尔塞姆的 `SelectMatchingCard` 没有可以选的卡，什么也不做（`puzzle242_rules#1`）。
* 暗海救生圈是 `Duel.SetTargetPlayer(tp)`：效果在持有者的墓地发动，`tp` 是持有者。对手的暗海救生圈被黑洞破坏、被心变夺取
  控制权的暗海救生圈被破坏，都是对手发动、对手抽卡（`puzzle242_owner`、`#1`、`#2`）。
* 水精鳞-深渊琳德的 `condition` 只看 `IsReason(REASON_DESTROY)`，被战斗破坏也满足；卡组里没有它以外的「水精鳞」怪兽，
  `chk==0` 不成立，两边都不能发动（`puzzle242_abysslinde`）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 8564 局结果不变（591 条记录逐条相同）。

残局 243～244 的 17 条打法里 13 条两边一致走完，3 条两边都不允许，1 条 Lean 不允许放弃必发效果、ygopro 自己发动了没有问
（`puzzle243_rules#7`）；840 局随机对局（每个用例 40 局）全部两边一致走完。差分测试的 Lean 程序不用改（`TrigEvent.negated`
不写进 JSON：比较的是两边问不问、发动之后的局面）。
* 小角龙的 `condition` 只有 `bit.band(r,0x41)==0x41`，不看位置。召唤被升天之角笛无效的怪兽带着 `STATUS_SUMMON_DISABLED`
  被破坏，ygopro 送去墓地时把它的 `previous.location` 设成 0（不是从场上离开）：小角龙照样诱发，是 `TRIGGER_F`，ygopro
  自己发动（`puzzle243_line`、`puzzle243_rules`）；杀人马铃薯的 `IsPreviousLocation(LOCATION_ONFIELD)` 不成立，不发动（`#1`）。
  召唤成功之后被黑洞破坏也诱发（`#2`、`puzzle243_line2`），被战斗破坏的话 `0x41` 不成立（`#3`）。先发动黑洞的话对手场上
  没有可以解放的怪兽，升天之角笛的代价指的卡不在（`#4`）。
* 小角龙的 `Duel.SpecialSummon(g,0,tp,tp,false,false,POS_FACEUP)` 问表示形式，守备表示也可以（`#5`）；`c:IsLevelBelow(4)`：
  卡组里的青眼白龙 `SELECT_CARD` 不收（`#6`）。它的 `target` 是 `if chk==0 then return true end`，卡组里没有 4 星以下的恐龙族
  怪兽也发动（下面的简化「没有对象的诱发效果」），模型里不发动（`puzzle243_noTarget`），两边的局面一样。
* 重装机甲 装甲车龙是 `TRIGGER_O`、`EFFECT_FLAG_CARD_TARGET`，`condition` 只看 `IsReason(REASON_DESTROY)`：被战斗破坏也诱发，
  ygopro 问 `SELECT_EFFECTYN`，可以不发动（`puzzle244_rules#1`），自己场上的卡也可以作为对象（`#3`）。`target` 在 `chk==0` 时
  要场上有卡（`Duel.IsExistingTarget`）：和碎块人一起被黑洞破坏的话场上没有卡，不问（`#4`）。
比较程序加了一种「两边都不允许」：模型在发动时就选对象（`Action.trigger i (some t)`），ygopro 先回答发动、再 `SelectTarget`，
所以不带对象的发动（`puzzle244_rules#2`）在 ygopro 里没有对应的回答，记为两边都不允许。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 8692 局结果不变（591 条记录逐条相同）。

残局 245～246 的 13 条打法全部两边一致走完；693 局随机对局（每个用例 40 局）也全部两边一致走完。差分测试的 Lean 程序
不用改（排进队列的效果已经算好，是 `damage`、`gainLP`）。
* 10 张卡都是 `TRIGGER_F`，条件里有 `IsRelateToBattle`，数值在 `target` 里用 `SetTargetParam` 记下：火焰翼侠打倒守备表示的
  特兰斯给与 2600（`puzzle245_line`），打倒汉堡排给与 2500（`puzzle245_rules`、`#1`）；异色眼龙是 `GetBaseAttack` 的一半
  （`#4`）；闪光火焰翼侠（自己墓地有 2 张「元素英雄」卡，3100）打倒青眼白龙，墓地里的青眼白龙 `GetAttack` 是 3000（`#5`）。
* 被战斗破坏的衍生物不送去墓地：火焰翼侠的 `bc:IsLocation(LOCATION_GRAVE)` 不成立，不诱发（`#2`）；强劲战士只看
  `IsRelateToBattle`，离开了场上的衍生物 `GetAttack` 是卡上写的 800（`card::get_atk_def` 不在怪兽区时返回 `data.attack`），
  给与 400（`#3`）。
* KA-2 死亡钳和炎狱龙人按 `GetLevel` 算：KA-2 打倒 8 星的汉堡排、炎狱龙人打倒 3 星的爆热女郎是 4600（`puzzle246_line`），
  反过来是 3100（`puzzle246_rules`）。炎狱龙人是怪兽区的永续诱发（`EVENT_BATTLE_DESTROYED`，`GetReasonCard()` 是它自己）：
  和对手的炎狱龙人同归于尽的话它已经不在怪兽区，不诱发（`#1`）；打倒超量怪兽（`GetLevel` 是 0）照样诱发，伤害 0（`#2`）。
* 守护天使 贞德回复 `GetBaseAttack`（打倒攻击表示的汉堡排：战斗伤害 300，回复 2500，`#3`），王家骑士回复 `GetDefense`（`#4`）。
比较程序改了一处：一开始场上就有衍生物的局面（`puzzle245_rules` 的植物衍生物）现在也比较。Lean 一侧不再把场上的衍生物算作
假想的卡（`DiffTest.fakeCards`），比较程序按名字在 ygopro 的卡片数据库里找衍生物的密码（`Context.token_codes`），
用 `Debug.AddCard` 放到场上；找不到的话和以前一样不比较。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 8814 局结果不变（591 条记录逐条相同）。

残局 247～249 的 15 条打法里 13 条两边一致走完，2 条两边都不允许（`puzzle249_rules#1`、`#2`）；840 局随机对局（每个用例 40 局）
全部两边一致走完。差分测试的 Lean 程序不用改。
* 魔装战士 火鸟、朱雀召唤士是 `TRIGGER_O`，条件是 `IsLocation(LOCATION_GRAVE) and IsReason(REASON_BATTLE)
  and Duel.GetAttacker():IsControler(1-tp)`：被自己的黑魔术师战斗破坏的对手的火鸟诱发，从卡组攻击表示特殊召唤圣精灵
  （`puzzle247_rules`）；被地割破坏的不诱发（`#1`）。自己的火鸟攻击、被反击破坏的话条件不成立，ygopro 不问，模型里
  排进队列、只能放弃，两边一样（`#2`）。朱雀召唤士的 `IsRace(RACE_WARRIOR)`：`SELECT_CARD` 里没有圣精灵，只有精灵剑士（`#3`）。
* 连击战士、连击大师是 `EVENT_CHAINING` 的永续效果（`EFFECT_FLAG_CANNOT_DISABLE`），`Duel.GetCurrentChain()>1` 时
  `RegisterFlagEffect`，有标记的话 `EFFECT_EXTRA_ATTACK` 是 1：突进连锁旋风之后连击战士攻击 2 次（`puzzle248_line`）；
  不连锁、在战斗阶段连锁的话攻击 1 次之后 ygopro 不再让它攻击（`puzzle248_rules`、`#1`）；被禁忌的圣杯无效的话
  `EFFECT_EXTRA_ATTACK` 不适用（`#2`）；对手连锁也算（`#3`）。
* 熔岩焚烧者、熔岩风神翼龙的 `SPSUMMON_PROC` 是 `GetClassCount(Card.GetCode)>=3`：愚蠢的埋葬送去同名的妖女的话还是 2 种，
  两边都没有特殊召唤这个选项（`puzzle249_rules`）；墓地的黑魔术师不算、2 只风神翼龙只算 1 种，Lean 不允许的特殊召唤
  ygopro 的 `SELECT_IDLECMD` 里也没有（`#1`、`#2`）；墓地的焚烧者也算（`#3`）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 8912 局结果不变（591 条记录逐条相同）。

残局 250～252 的 11 条打法和 680 局随机对局（每个用例 40 局）全部两边一致走完。差分测试的 Lean 程序不用改。
比较程序加了一项：攻击对象（上面「怎么比」第 3 条）。以前只比较哪些怪兽能攻击、不比较能攻击哪些怪兽，而这一轮的效果
只限制攻击对象；现在 Lean 动作攻击对方的怪兽、ygopro 问攻击对象时，比较程序核对两边能选的对象一样。
残局 250～252 的这些对局里核对了 240 次，都一样；故意从 Lean 一侧去掉 1 个对象的话，记下「攻击对象」。
* 魔术女武神、石龙、冲锋陷阵的队长是 `EFFECT_CANNOT_SELECT_BATTLE_TARGET`（`SetTargetRange(0,LOCATION_MZONE)`），值是
  `c~=e:GetHandler() and c:IsFaceup() and c:IsRace(…)`：`field::get_attack_target` 不给圣精灵，魔术女武神在场上的话
  ygopro 只给魔术女武神（`puzzle250_rules` 等）；禁忌的圣杯让魔术女武神的效果无效之后两只都给（`#1`）；
  石龙不保护里侧表示的青眼白龙和它自己，ygopro 给这两只、不给表侧表示的青眼白龙（`#2`）。
  两只冲锋陷阵的队长互相保护，`SELECT_BATTLECMD` 里两边都没有攻击（`puzzle252_rules`）；
  地割破坏 1 只之后只剩的那只可以攻击（`puzzle252_line`）。
* 指挥骑士是 `EFFECT_CANNOT_BE_BATTLE_TARGET`，条件是 `Duel.GetFieldGroupCount(e:GetHandlerPlayer(),LOCATION_MZONE,0)>1`：
  精灵剑士在场上的话 ygopro 只给精灵剑士（`puzzle251_rules`），里侧表示的圣精灵也算「其他怪兽」，只给圣精灵（`#2`）；
  精灵剑士被破坏之后、或者只有指挥骑士的话给指挥骑士（`#1`、`#3`、`puzzle251_line`）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 9032 局结果不变（596 条记录逐条相同），加上的攻击对象的核对
在以前的用例里也没有记下不一样的。

残局 253～255 的 17 条打法和 920 局随机对局（每个用例 40 局）全部两边一致走完。差分测试的 Lean 程序不用改。
比较程序加了一项：直接攻击（上面「怎么比」第 3 条）。以前 ygopro 问「要不要直接攻击」（`SELECT_YESNO`，desc 31）时只是照
Lean 动作回答；现在 Lean 动作攻击对方的怪兽时，比较程序还核对两边对「这只怪兽能不能直接攻击」的判断一样。
残局 253～255 的这些对局里核对了 433 次（两边都能直接攻击 128 次、都不能 305 次），都一样；故意把 Lean 一侧的判断反过来的话，两个方向都记下「直接攻击」。
这一轮的卡都是给自己的 `EFFECT_DIRECT_ATTACK` 加条件（`SetCondition`），`field::get_attack_target` 每次重新算：
* 钢钻龙：`Duel.GetFieldGroupCount(tp,0,LOCATION_SZONE)==0`，而且对方没有里侧表示或者攻击力不到 1600 的怪兽。精灵剑士在场上、
  对方盖放着黑洞、有里侧表示的平庸鬼的话 ygopro 都不问（`puzzle253_rules`、`#1`、`#2`），地割破坏精灵剑士之后问（`puzzle253_line`）。
  电子化芭蕾裙：对方没有里侧表示的、攻击力不比它高（`GetAttack()<=atk`）的怪兽；对方的电子化芭蕾裙攻击力一样，不问（`#3`）。
* 暗之住人 暗影杀手：对方没有攻击表示的怪兽；火箭弹跳手再加上 `GetFieldGroupCount(tp,0,LOCATION_SZONE)==0`。
  『攻击』封禁之后对方还盖放着黑洞，ygopro 只问暗影杀手（`puzzle254_rules#1`）；对方只有里侧表示的平庸鬼的话两只都问（`#2`）。
* 冰结界的水影：自己没有表侧表示的、等级是 0 或者 3 以上的怪兽；永火弓手：`GetFieldGroupCount(tp,LOCATION_HAND,0)==0`；
  元素英雄 水手侠：自己的魔法与陷阱区有 `IsFacedown() and GetSequence()~=5` 的卡。水手侠直接攻击之后发动盖放的月之书把它
  变成里侧表示，冰结界的水影就可以直接攻击（`puzzle255_line`、`puzzle255_rules#1`）；月之书用在青眼白龙身上的话两只都不问（`#2`），
  盖放的场地魔法不算（`#3`）；永火弓手有手卡时不问、没有手卡时问（`#4`、`#5`），里侧表示的永火弓手不妨碍冰结界的水影（`#6`）。
* 新的记录只有已知的简化：ygopro 在战斗步骤多出来的时点（timing `0x1000000`）发动旋风、月之书，和攻击对象离场之后的重新选择。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 9128 局结果不变（596 条记录逐条相同）；加上的直接攻击的核对
在全部用例里一共 1326 次（Lean 动作攻击对方的怪兽的每一次），都一样。

残局 256～258 的 14 条打法和 800 局随机对局（每个用例 40 局）全部两边一致走完。差分测试的 Lean 程序和比较程序都不用改：
攻击的限制体现在两边给的选项里（上面「怎么比」第 3 条），本来就在比较之内。
* 古代的机械巨人、古代的机械士兵是 `EFFECT_CANNOT_ACTIVATE`，对象是对方（`SetTargetRange(0,1)`），值是
  `re:IsHasType(EFFECT_TYPE_ACTIVATE)`（只限卡的发动），条件是 `Duel.GetAttacker()==c`。`core.attacker` 在宣言攻击时设定，
  只在战斗阶段开始和结束时清掉，所以封锁一直到下一次宣言攻击或者战斗阶段结束（Lean：`State.lastAttacker`）。
  巨人、士兵宣言攻击之后 ygopro 不问对手要不要连锁（`puzzle256_rules`、`#2`），平庸鬼宣言攻击之后两张陷阱卡都给（`#1`），
  士兵攻击之后平庸鬼再宣言攻击的话也给神圣防护罩（`#3`）。故意让 Lean 一侧在宣言攻击的时点也给盖放的卡的话，
  残局 256 的对局里记下 162 条「Lean 才有的选项」（神圣防护罩 86 条、炸裂装甲 76 条）。
* 过迟的兽人在通常召唤成功时给自己登记 `EFFECT_CANNOT_ATTACK`（可以被无效）；巨角猛犸的条件是
  `IsStatus(STATUS_SUMMON_TURN+STATUS_FLIP_SUMMON_TURN+STATUS_SPSUMMON_TURN)`，有任意一位就算（盖放也设定 `STATUS_SUMMON_TURN`）。
  通常召唤的过迟的兽人、巨角猛犸在场上时特殊召唤的过迟的兽人和通常召唤的平庸鬼，ygopro 都只给「进入主要阶段 2」
  （`puzzle257_rules`～`#2`）；之前的回合就在场上的过迟的兽人（`Debug.AddCard` 不设定召唤的回合的状态）和
  自己特殊召唤的巨角猛犸可以攻击（`#3`、`#4`）。
* 怨灵的湿地带是影响全场的永续魔法：在场上的时候 ygopro 只给岩石巨兵（变成攻击表示不算召唤），
  旋风破坏它之后三只都给（`puzzle258_rules`、`#1`）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 9260 局结果不变（599 条记录逐条相同）。

残局 259～261 的 14 条打法和 1280 局随机对局（每个用例 40 局）全部两边一致走完，另外 12 条 Lean 不允许的打法 ygopro 也不允许。
Lean 动作 `proc` 的代价多了 `"costKind": "banish"`（上面「怎么比」第 2 条）：编号是自己墓地的卡，比较程序按卡号回答 ygopro
问除外哪几张卡（和除外墓地的卡作为代价的魔法陷阱卡一样，Lean 一侧不允许的打法里 ygopro 不给的卡就不回答）。
* 因菲尔诺、辉白龙 暴源翼龙、暗黑龙 坍缩星蛇、魔法攻击士的 `EFFECT_SPSUMMON_PROC` 用 `SelectUnselect` 选 1 张
  （`IsAttribute` 或 `IsType(TYPE_SPELL)`，加上 `IsAbleToRemoveAsCost`），恶魔铲土虫是 `CancelableSelect(tp,2,2,nil)`
  （2 只昆虫族），混沌巫师是 `SelectSubGroup(tp,aux.gfcheck,true,2,2,Card.IsAttribute,ATTRIBUTE_LIGHT,ATTRIBUTE_DARK)`
  （光属性和暗属性各 1 只，一张卡不能算两次：Lean 的 `CardFilter.cover`）；都是 `Duel.Remove(g,POS_FACEUP,REASON_SPSUMMON)`。
  地属性的昆虫人、魔法卡强欲之壶（辉白龙）、怪兽卡黑魔术师（魔法攻击士）ygopro 都不给（`puzzle259_rules#2`、
  `puzzle261_rules#1`、`#2`），两只光属性也不给（`puzzle260_rules`）；除外之后两边的墓地和除外区一样（`puzzle259_rules#4`）。
* 这几只（魔法攻击士除外）的种类有 `TYPE_SPSUMMON`，脚本里有 `EnableReviveLimit`：ygopro 的 `SELECT_IDLECMD` 不给通常召唤
  和盖放（`puzzle259_rules`、`#1`、`puzzle261_rules`），墓地里没有用正规方法出场过的不能被死者苏生特殊召唤
  （`puzzle259_rules#7`、`puzzle260_rules#6`），出场过的可以（`puzzle259_rules#8`、`puzzle260_rules#7`）。
  恶魔铲土虫、辉白龙、暗黑龙还有 `EFFECT_SPSUMMON_CONDITION`，只能用自己的召唤规则特殊召唤，出场过的也不能被死者苏生
  （`puzzle259_rules#6`、`puzzle261_rules#5`；Lean：`nomi` 加上 `noSpecial`）。比较程序摆局面时，种类有 `TYPE_SPSUMMON` 的卡
  也按 Lean 的 `proper` 设定是不是用正规方法出场过（和仪式怪兽、额外卡组的怪兽一样）。
* 辉白龙和暗黑龙的召唤规则是 `SetCountLimit(1,code+EFFECT_COUNT_CODE_OATH)`，一回合只能用 1 次：两只辉白龙的话，
  第一只特殊召唤之后 ygopro 的 `SELECT_IDLECMD` 里没有第二只（`puzzle261_rules#4`）。辉白龙从场上送去墓地时的检索
  （`EVENT_TO_GRAVE`、`IsPreviousLocation(LOCATION_ONFIELD)`）两边一样（`puzzle261_line`）。
* 混沌巫师的除外效果的 cost 要求 `GetAttackAnnouncedCount()==0`，再给这张卡登记 `EFFECT_CANNOT_ATTACK`（誓约）：
  发动之后 ygopro 的 `SELECT_BATTLECMD` 里没有它的攻击（`puzzle260_rules#3`）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 9374 局结果不变（599 条记录逐条相同）。

残局 262～264 的 17 条打法里 13 条两边一致走完，另外 4 条 Lean 不允许的打法 ygopro 也不允许；920 局随机对局（每个用例 40 局）
全部两边一致走完。新的记录只有 ygopro 在战斗步骤多出来的时点（timing `0x1000000`）从手卡发动旋风（`puzzle263_line`，下面的简化）。
比较程序不用改：对手的装备卡装备在自己的怪兽上也是用 `Debug.PreEquip` 摆。
* 装备对象的限制（`EFFECT_EQUIP_LIMIT`）：光学迷彩铠甲是 `IsLevel(1)`，场上只有恶魔召唤的话 ygopro 的 `SELECT_IDLECMD`
  不给它（`puzzle262_rules`）；麻药是 `not IsRace(RACE_MACHINE)`，问对象时不给杂技猴（`puzzle263_rules#1`），给平庸鬼（`#2`）；
  电子紧身衣是 `IsCode` 鹰身女郎、鹰身女郎三姐妹，不给精灵剑士（`puzzle264_rules#5`）；里侧表示的圣精灵都不给（`#3`）。
* 流星之弓-烨焰、光学迷彩铠甲的 `EFFECT_DIRECT_ATTACK` 带条件：装备卡的控制者是装备怪兽的控制者。对手的流星之弓-烨焰装备在
  自己的恶魔召唤上的话，攻击力照样下降 1000，`SELECT_BATTLECMD` 不给直接攻击（`puzzle262_rules#3`）；也可以装备给对手的怪兽
  （`#1`）。
* 麻药的 `EFFECT_CANNOT_ATTACK` 只给装备怪兽：对手的麻药装备在自己的青眼白龙上，`SELECT_BATTLECMD` 只给精灵剑士的攻击
  （`puzzle263_rules`）。雾状躯体是 `EFFECT_INDESTRUCTABLE_BATTLE`：圣精灵留在场上，战斗伤害照样给（`#3`、`puzzle263_line`）。
* 团结之力数装备卡控制者场上表侧表示的怪兽（×800），魔导师之力数装备卡控制者场上的魔法·陷阱卡（`LOCATION_ONFIELD`，
  里侧的和它自己也算，×500）：精灵剑士的攻击力两边一样（2200、2400，反转召唤圣精灵之后 3000，`puzzle264_rules`～`#2`；
  两张都装备是 4500，`puzzle264_line`）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 9560 局结果不变（599 条记录逐条相同）。

残局 265～267 的 22 条打法里 15 条两边一致走完，另外 7 条 Lean 不允许的打法 ygopro 也不允许；1120 局随机对局（每个用例
40 局）全部两边一致走完，没有新的记录。比较程序不用改：第 2 次攻击就是 ygopro 的 `SELECT_BATTLECMD` 里同一只怪兽又出现。
* 奇异三叶草：发动条件 `Duel.IsAbleToEnterBP()`，代价是从手卡把 4 星植物族怪兽送去墓地（`REASON_COST`），对象是
  `not IsHasEffect(EFFECT_EXTRA_ATTACK)` 的自己的表侧表示怪兽。手卡只有平庸鬼、对象是隼骑士、先攻第一回合 ygopro 都不给
  （`puzzle265_rules#2`、`#3`、`#5`），精灵剑士可以（`#4`）。选择对象时登记的誓约（`EFFECT_CANNOT_ATTACK`，
  `GetFieldID` 和对象不同的怪兽）：发动之后 `SELECT_BATTLECMD` 只给青眼白龙（`puzzle265_rules`），攻击两次之后也不给（`#1`）。
* 人鱼骑士的 `EFFECT_EXTRA_ATTACK` 的条件是 `Duel.IsEnvironment(22702055)`：没有海的话只给 1 次攻击（`puzzle266_rules`），
  自己或对手的海都可以（`#1`、`#2`）；再装备闪光之双剑-雷震也不会有第 3 次（`#3`，`EFFECT_EXTRA_ATTACK` 取最大的那一个）。
* 闪光之双剑-雷震：代价是 `DiscardHand(…IsAbleToGraveAsCost…, REASON_COST)`，可以装备给双方的怪兽，攻击力下降 500
  （1000、1400，`puzzle266_rules#4`、`#5`）；手卡没有别的卡 ygopro 不给（`#6`）。装备给对手的双生精灵，
  人鱼骑士攻击两次（`puzzle266_line`）。
* 灰翼龙：发动条件 `Duel.IsAbleToEnterBP()`，代价丢弃 1 张手卡（`REASON_COST+REASON_DISCARD`），
  `GetEffectCount(EFFECT_EXTRA_ATTACK)==0`。发动过之后（已经可以攻击 2 次）不能再发动（`puzzle267_rules`），
  手卡没有卡、先攻第一回合、装备着雷震 ygopro 都不给（`#1`～`#3`），没有装备的话给（`#4`）；
  攻击过一次之后 `SELECT_BATTLECMD` 里还有它（`#5`）。暗冥破坏神（`EFFECT_PIERCE`、`EFFECT_EXTRA_ATTACK`）贯穿两次，
  一共 7300 两边一样（`puzzle267_line`）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 9692 局结果不变（599 条记录逐条相同）。

残局 268～272 的 20 条打法里 19 条两边一致走完，另外 1 条 Lean 不允许的打法 ygopro 也不允许；1200 局随机对局（每个用例
40 局）全部两边一致走完，没有新的记录。比较程序改了一处：怪兽列表的排序原来两边不一样（Lean 一侧按元组排，ygopro 一侧按
`repr` 排），同名的两只怪兽攻击力的位数不同（600 和 3000）的时候顺序会反过来，报一条假的场上不一致（`puzzle270_lp2801`
的随机对局）；现在两边都按 `repr` 排。
* 闪光防护罩 -光明之力-：条件是 `tp~=Duel.GetTurnPlayer()`，对方场上表侧攻击表示的怪兽 3 只以上
  （`IsExistingMatchingCard(Card.IsPosition,tp,0,LOCATION_MZONE,3,nil,POS_FACEUP_ATTACK)`），结算时破坏对方场上的
  攻击表示怪兽：三只一起被破坏（`puzzle268_rules`），精灵剑士变成守备表示之后 ygopro 也不给发动（`#1`）。
* 业炎防护罩 -火焰之力-：破坏之后数 `Duel.GetOperatedGroup()` 的原本攻击力（`GetTextAttack`）合计的一半，先
  `Duel.Damage(tp,…)` 给发动的一方，`Duel.GetLP(tp)>0` 的话再给对方同样的伤害：对手基本分 3450 的话对手先输
  （`puzzle269_rules`），3451 的话对手剩 1、自己受到 3450 输掉（`#1`）；守备表示的黑魔术师不破坏、不算进伤害
  （`#2`，两边都是 500 和 6500）。
* 分断之壁：结算时数 `Duel.GetFieldGroupCount(tp,0,LOCATION_MZONE)`（对方场上全部怪兽，守备表示和里侧表示的也算）× 800，
  只给 `POS_FACEUP_ATTACK` 的怪兽登记 `EFFECT_UPDATE_ATTACK`（`RESET_EVENT+RESETS_STANDARD`；Lean：`atkLoss`，
  变成里侧表示或离开场上之前一直有效）：攻击力两边一样（600、100、0；精灵剑士守备表示的话还是数 3 只，它的 1400 不变；
  上级召唤之后 1400、1400，`puzzle270_rules`～`#2`）。
* 波塞冬之浪：以攻击怪兽为对象，`Duel.NegateAttack()` 成功的话数自己场上表侧表示的鱼族·海龙族·水族 × 800：两只守备表示的
  水族是 1600（`puzzle271_rules`），雷击之后 0 只不给与伤害（`#1`），里侧表示的不算（`#2`）。
* 邪神之大灾害和大风暴的 `IsExistingMatchingCard(…,LOCATION_ONFIELD,LOCATION_ONFIELD,1,c)` 不算这张卡自己：
  过早的埋葬被破坏，青眼白龙也被破坏（`puzzle272_rules`）；解放青眼白龙上级召唤之后场上只剩邪神之大灾害，ygopro 不给发动
  （`#1`）；只盖放着大风暴的话 `SELECT_IDLECMD` 里没有它（`#2`），对手有魔法·陷阱卡的话有（`#3`）。Lean 以前允许发动
  只有自己一张的盖放的大风暴，这一轮改正了（`State.onlySelf`；从手卡发动的话本来就要场上有别的卡）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 9854 局结果不变（599 条记录逐条相同）。

残局 273～275 的 10 条打法全部两边一致走完；640 局随机对局（每个用例 40 局）全部两边一致走完，没有新的记录。比较程序
没有改：ygopro 在伤害计算之后先以 `TIMING_BATTLED`（`0x8000000`）给一次时点，这时怪兽还没有被破坏（Lean 没有这个窗口，
双方都没有能发动的卡，比较程序照常自动放过），破坏之后引发 `EVENT_BATTLE_DESTROYED`、以同样的时点再给一次（Lean：
`battleDestroyed` 窗口，回合玩家先）。
* 英雄标记、命运标记：条件是 `eg` 里有原来由自己控制、因为战斗（`IsReason(REASON_BATTLE)`）现在在墓地
  （`IsLocation(LOCATION_GRAVE)`）的怪兽，从手卡·卡组特殊召唤 4 星以下的「元素英雄」（`0x3008`）/「命运英雄」（`0xc008`）
  怪兽，表示形式可以选（`POS_FACEUP`）：两只精灵剑士同归于尽之后从卡组叫出电光侠（`puzzle273_line`、`puzzle273_rules`），
  没有盖放这样的陷阱卡的话两边都直接回到战斗步骤（`#1`）；对手的英雄标记把黏土侠守备表示特殊召唤，回合玩家先放弃
  （`puzzle275_rules`），雷击破坏的怪兽不是战斗破坏，不能发动（`puzzle275_line`）。
* 子机猎手：`target` 里就把 `eg` 中第一只符合条件的怪兽的 `GetBaseAttack()` 记成 `SetTargetParam`，结算时回复这个数：
  元素英雄 炽热侠场上 1800、原本 1600，被青眼白龙战斗破坏之后回复 1600（`puzzle273_rules#2`，两边都是 8400）；被破坏的是
  对方的怪兽的话 ygopro 也不给发动（`#3`）。Lean 在结算时读窗口记着的那只怪兽（`State.lostValue`，窗口一直留到连锁结束），
  结果一样。
* 黑翼雷电：条件是被战斗破坏送去墓地的自己的「黑羽」（`0x33`）怪兽，要对方场上有卡（`GetFieldGroupCount(tp,0,
  LOCATION_ONFIELD)>0`，Lean：`Tally.need`），结算时数对方场上的卡 × 400：布拉斯特被青眼白龙破坏时是 3 张、1200
  （`puzzle274_line`），先破坏精灵剑士的话是 2 张、800（`puzzle274_rules`），黑魔术师被破坏的话不能发动（`#1`）。
* 小道里的牲祭（`IsPreviousControler(tp)`，不看墓地）要从手卡特殊召唤电子食人魔，它还没有收录，没有残局。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 10024 局结果不变（599 条记录逐条相同）。

残局 325～330 的 37 条打法里 24 条两边一致走完，11 条 Lean 不允许的那一步 ygopro 也不允许，2 条 Lean 不允许放弃必发效果；245 局随机
对局（每个用例 5 局）全部两边一致走完。比较程序改了两处：
* 因幡之白兔（`c77084837.lua`）是 `EFFECT_DIRECT_ATTACK` 加上 `EFFECT_CANNOT_SELECT_BATTLE_TARGET`（值是 1，每只怪兽都不能选）：宣言攻击
  之后 ygopro 不问攻击对象，直接攻击。Lean 不允许的「攻击怪兽」现在看 `MSG_ATTACK` 里有没有攻击对象，没有的话两边都不允许
  （`puzzle329_rules`）。
* 火炎地狱（`c46918794.lua`）最后才 `Duel.RDComplete()`，双方的基本分同时减少；都变成 0 的话 ygopro 判平局（赢家是 2），模型的
  `State.wins` 也是假。随机对局里出现了一次，以前没有遇到过。
18 张卡在 ygopro 里：
* 灵魂怪兽：`aux.EnableSpiritReturn` 登记的回到手卡在结束阶段，不在模型算的回合里；`EFFECT_SPSUMMON_CONDITION` 的值是 `aux.FALSE`，
  哪种方法都不能特殊召唤（`puzzle325_rules#3`、`#4`）。大和神（`c82841979.lua`）只能除外自己墓地的灵魂怪兽来特殊召唤
  （`puzzle327_line`、`puzzle327_rules#3`～`#5`）。
* 「召唤·反转时」是同一个效果登记两次，`EVENT_SUMMON_SUCCESS` 和 `EVENT_FLIP`；被攻击翻开、战斗破坏了也发动
  （`puzzle326_rules`、`puzzle330_rules`、`#3`）。
* 沙尘之恶灵（`c89111398.lua`）、雷霆终结龙（`c698785.lua`）结算时用 `aux.ExceptThisCard(e)`：还和效果有关系的话不破坏自己，
  被月之书盖放了也一样（`puzzle328_rules#2`）。
* 沙尘之恶灵、凤凰、魔导书士 巴特尔的 `target` 在 `chk==0` 时直接返回真，什么都破坏不了、检索不到也发动；模型里这时不发动（下面的
  简化，和光子翼龙一样，结果相同）。
* 雷帝神（`c40473581.lua`）是 `EFFECT_CHANGE_BATTLE_DAMAGE`，光子法阵师（`c64145892.lua`）是
  `EFFECT_CHANGE_INVOLVING_BATTLE_DAMAGE`，值都是 `HALF_DAMAGE`；两个都有的话核心只减半一次，雷帝神攻击光子法阵师 1000 变成 500
  （`puzzle329_rules#2`）。
* 八汰乌、磨破罗魏、伟大天狗、火之迦具土的效果只影响之后的回合，ygopro 照样发动、问要不要连锁（`puzzle330_rules#4`、`#5`）。
新出现的 33 条记录都是 ygopro 在模型没有的时点问要不要发动月之书（`puzzle326_rules#2`、`puzzle328_rules#2`、`puzzle330_rules#2`）。

残局 331～336 的 71 条打法里 52 条两边一致走完，17 条 Lean 不允许的那一步 ygopro 也不允许，2 条 Lean 不允许放弃必发效果；415 局随机
对局（每个用例 5 局）全部两边一致走完。这一轮改正了模型的一处错误，比较程序多了三处：
* **「发动这个效果的回合，这张卡不能攻击」**在脚本里是给自己加上 `EFFECT_CANNOT_ATTACK`（钢铁指猴 `c42969214.lua`）或者
  `EFFECT_CANNOT_ATTACK_ANNOUNCE`（超传导恐兽 `c85520851.lua`），发动之后还能改变表示形式；模型原来当作已经攻击过，不能改变。残局 334 的随机对局里比较程序记下
  「ygopro 才有的选项」`('repos', '钢铁指猴')`。**改正**：`IgnAbility.use` 只记「不能攻击」（`Monster.limit`，`State.ignite_marks`、
  `puzzle334_rules#5`）；超传导恐兽、混沌巫师、紫炎的老中 缘也一样。以前的结论都没有变。
* 定理里用 `let s := …` 写的局面以前没有收集成用例：`DiffTest/Cases.lean` 现在把 `let` 的值代进去再收集一遍，接在这条定理别的用例
  后面（以前的 `#k` 编号不变）。多了 26 个用例，13 个是以前的残局的（`puzzle60_detach#1`、`puzzle62_negate#1` 等），没有发现不一致。
* 每个用例的随机对局用自己的随机数（种子加上用例的名字）。以前所有用例共用一串，新加残局会改变后面用例的随机对局，前后两次的记录
  不好比较。换之前先用原来的随机数跑过一遍：以前的 12500 局、792 条记录逐条相同。
* 连锁上正在发动的卡被后面的一环破坏（见下面的简化）归到「连锁上」（`on the chain`）里，不算场面不一样。
40 张卡在 ygopro 里：
* 废品战士、XX-剑士 迅雷、东方龙、X-剑士 韦恩、大薰风飞隼、魔轰神 雷吉恩、机巧将军 无零的条件都是
  `IsSummonType(SUMMON_TYPE_SYNCHRO)`，用死者苏生特殊召唤不诱发（`puzzle331_rules#6`）。
* 自己的攻击力上升是 `EFFECT_UPDATE_ATTACK`，`RESETS_STANDARD+RESET_DISABLE`：效果被无效、变成里侧表示的话消失
  （`Monster.own`、`puzzle334_rules#10`、`#11`）；百兽大行进、大薰风飞隼这样给别的怪兽的变化没有 `RESET_DISABLE`，效果无效了还在。
* 按数量计算的变化在结算时先数好，再给每只怪兽加上同样的数值（`State.raiseBy`、`puzzle335_rules`）。
* 贯通海鳝、死镰杀手的代价不能解放自己（`Duel.CheckReleaseGroup` 的例外是 `e:GetHandler()`，`puzzle336_rules`）。
* 暗黑英雄 尸魔侠、No.17 海恶龙是 `EFFECT_CANNOT_DIRECT_ATTACK`，海恶龙的条件是 `GetOverlayCount()==0`
  （`puzzle334_rules`、`#6`、`#7`）。
* 东方龙的 `target` 在 `chk==0` 时直接返回真，对方场上没有同调怪兽也发动；模型里这时不发动（下面的简化，结果相同）。
新出现的 29 条记录都是 ygopro 在模型没有的时点问要不要发动自由连锁的卡：老化的诅咒 12 条、月之书 11 条、百兽大行进 6 条。

残局 337～343 的 83 条打法里 53 条两边一致走完，28 条 Lean 不允许的那一步 ygopro 也不允许，2 条 Lean 不允许放弃必发效果；485 局随机
对局（每个用例 5 局）全部两边一致走完。以前的用例的记录逐条相同。这一轮在提交之前用差分测试改正了模型的两处（都有随机对局里攻击力不
一样的记录）：
* **「攻击力变成……」之后再改原本的数值**：登记 `EFFECT_SET_BASE_ATTACK_FINAL`（收缩 `c55713623.lua`、右手持盾左手持剑
  `c52097679.lua`）时，`card::add_effect` 会去掉这只怪兽以前的 `EFFECT_SET_ATTACK_FINAL`。限制解除之后对电子龙发动收缩，ygopro 是
  1050；模型原来还是 4200。**改正**：`State.setVals` 的 `halfOrig`、`swapOrig` 把 `Monster.fatk`、`Monster.fdfn` 清掉
  （`State.setVals_halfOrig`、`puzzle339_rules`、`puzzle340_rules`）。
* **自己的效果给自己变成的数值，效果被无效时消失**：`effect::is_available` 里，效果的主人就是那只怪兽、没有
  `EFFECT_FLAG_CANNOT_DISABLE` 的话，不管有没有写 `RESET_DISABLE`，效果被无效时都不算。黑羽-龙卷之哈里肯 `c36442179.lua`、电控魔术师
  `c59023523.lua`、No.94 极冰姬 晶零 `c62070231.lua` 是这样（后两张只在以自己为对象的时候）。**改正**：`SetStat.own`
  （`State.applySet_own`、`puzzle340_rules`、`puzzle341_rules`）。第九十八轮的攻击力上升都写着 `EFFECT_FLAG_CANNOT_DISABLE` 或者
  `RESET_DISABLE`，和原来一样。
39 张卡在 ygopro 里：
* 「变成」是 `EFFECT_SET_ATTACK_FINAL`：把编号比它小的 `EFFECT_UPDATE_ATTACK` 清掉，之后的照样加（`Fix.seen` 记着那时已经在场上的
  持续效果；控制权转移不会换编号，条件变得成立的持续效果会换新的编号）。
* 「一半」都是 `math.ceil`（1650 → 825 → 413，`puzzle337_rules`）。
* 狡猾的落穴、墓地墓地的怨恨的墓地条件写在 `condition` 里，发动时看一次，结算时不再看（`State.condOk`、`puzzle342_rules`）。
* 娱乐伙伴 鞭子蛇（`c79967395.lua`）的条件是 `ph==PHASE_MAIN1 or ph==PHASE_MAIN2`（`QuickAbility.mainOnly`）。
新出现的 49 条记录：45 条是 ygopro 在模型没有的时点问要不要发动自由连锁的卡（No.94 极冰姬 晶零 19 条、收缩 13 条，其余是限制解除、
颠倒眼镜、禁忌的圣杯、突进、狡猾的落穴），4 条是旋风可以以对手正在发动的收缩为对象（模型里正在发动的卡不在场上，见下面的简化）。

残局 344～352 的 69 条打法里 46 条两边一致走完，23 条 Lean 不允许的那一步 ygopro 也不允许；435 局随机对局（每个用例 5 局）全部两边
一致走完。模型没有要改的地方，比较程序改了两处：
* 不解放就盖放（可变机兽 炮手龙）的时候，`field::mset` 和召唤一样先问用哪种方法（`SELECT_OPTION`），比较程序按 Lean 动作有没有解放
  来回答。
* 命运女郎·厄希（`c82971335.lua`）在自己的准备阶段上升等级，摆好局面以后、主要阶段 1 之前就发动了。
  现在摆局面时给回合玩家加上 `EFFECT_SKIP_SP`（跳过准备阶段）。以前也有这样的用例：`puzzle220_rules#6` 记作「摆不出局面」，另外
  5 个用例的随机对局没有跑（25 局），现在都能比较，全部一致。
27 张卡在 ygopro 里：
* 出场方法决定的原本攻击力是召唤手续的 `operation` 里登记的 `EFFECT_SET_BASE_ATTACK`（炮手龙 `c51632798.lua`、地狱大百足
  `c36029076.lua`、深夜急行骑士 `c51126152.lua`、恶龙 `c54343893.lua`）：效果的主人是这张卡自己，所以效果被无效、变成里侧表示的话
  不算（`Monster.negate_made`、`Monster.turnSet_made`、`puzzle344_rules`）；不解放地盖放的，反转召唤以后还在。
* 「?」在卡片数据库里是 −2：不在场上的时候 `IsAttackBelow`、`IsAttackAbove` 都是假（`CardFilter.anyAtk`），在场上的时候原本的数值
  是 0。塔·伊沙、赫利俄斯等登记的是 `EFFECT_SET_ATTACK`，上升下降都加在它上面；无限恐龙、失落守护者是 `EFFECT_SET_BASE_ATTACK`、
  `EFFECT_SET_BASE_DEFENSE`，收缩之后不再跟着变（`puzzle352_rules`）。
* 茫漠的死者（`c7845138.lua`）结算时才算 `math.ceil(Duel.GetLP(1-tp)/2)`；六武众之影-紫炎（`c1828513.lua`）发动时和结算时都看
  `c:GetAttack()<2000`（`SetStat.below`、`puzzle347_rules`）。
* 巡死神 收割者（`c45742626.lua`）要双方都能把 5 张卡送去墓地（`Duel.IsPlayerCanDiscardDeck`），有一方的卡组不够就不能发动
  （`puzzle349_rules`）。
新出现的 34 条记录都是 ygopro 在模型没有的时点问要不要发动自由连锁的卡：猫鲨 18 条、禁忌的圣杯 7 条、六武众之影-紫炎 6 条、收缩 3 条。

残局 353～357 的 39 条打法里 22 条两边一致走完，17 条 Lean 不允许的那一步 ygopro 也不允许；245 局随机对局（每个用例 5 局）全部两边
一致走完。模型和比较程序都没有要改的地方。
82 张卡里没有写进来的都是只说抽卡阶段、准备阶段、结束阶段的句子（`import_yugioh.py` 的 `PHASE_SENTENCE`），逐张和 ygopro 的脚本
对照过：
* 在脚本里它们是 `EVENT_PHASE+PHASE_STANDBY`、`EVENT_PHASE+PHASE_END`、`EVENT_PREDRAW`、抽卡阶段的 `EVENT_DRAW` 这样只在那几个阶段
  发动或者适用的效果，比较的部分（主要阶段 1 到主要阶段 2）里不会出现；回合玩家的准备阶段已经用 `EFFECT_SKIP_SP` 跳过。
* 「除外，直到结束阶段」（亚空间物质传送装置 `c36261276.lua`、灵子纠缠 `c28234578.lua`、废品弓手 `c42810973.lua`）和「下次的准备阶段
  回到场上」（过去的影像 `c50292967.lua`）是 `REASON_TEMPORARY` 的除外，到了那个阶段才 `Duel.ReturnToField`：在比较的部分里就是普通的
  除外。
* 结束阶段给与对方伤害的卡（元素英雄 火焰女郎等）不收录：这个伤害在同一个回合里就能分出胜负。
新出现的 43 条记录都是已知的两类：41 条是 ygopro 在模型没有的时点问要不要发动自由连锁的卡（活死人的呼声 26 条、旋风 12 条、亚空间物质
传送装置 2 条、过去的影像 1 条），2 条是攻击对象离场之后 ygopro 问要不要重新选择攻击对象。

残局 358～362 的 64 条打法里 47 条两边一致走完，17 条 Lean 不允许的那一步 ygopro 也不允许；370 局随机对局（每个用例 5 局）全部两边
一致走完。比较程序没有要改的地方，模型改了一处：
* **取除超量素材之前就要有对象**：机装天使 引擎天兵（`c15914410.lua`）的 `target` 在 `chk==0` 时用 `Duel.IsExistingTarget` 找对象，
  这时候还没有支付代价。超量遮护罩（`c96457619.lua`）在场、只剩一个素材的话，它自己取除素材之后才能成为对象，场上没有别的攻击表示
  怪兽的话 ygopro 不让发动；模型原来只看支付代价之后的局面（`State.aimPaid`、`puzzle362_rules`）。
26 张卡在 ygopro 里：
* 不能成为效果的对象是 `EFFECT_CANNOT_BE_EFFECT_TARGET`，只在选对象时看，结算时不看；`aux.tgoval`、`aux.indoval` 是只对对方的效果。
  场上的持续效果只给表侧表示的怪兽，除非写了 `EFFECT_FLAG_SET_AVAILABLE`（我我我防御 `c76972801.lua`、红莲守卫者 `c72318602.lua` 的
  不会被效果破坏：里侧表示的怪兽也有）。
* 这回合的保护，海龙神的加护、我我我防御、No.12 机甲忍者 红影（`c7935043.lua`、`c76972801.lua`、`c19333131.lua`）是玩家的效果，结算
  之后上场的怪兽也有；亚马逊童军（`c71209500.lua`）逐只给结算时在场的怪兽登记（`puzzle358_rules`）。
* 极弱音（`c70899775.lua`）用 `RegisterFlagEffect` 记着，发动时和结算时都不能是适用过的怪兽（`puzzle360_rules`）。
* 毒蝎的陷阱（`c212652.lua`）没有 `EFFECT_FLAG_CARD_TARGET`，不取对象；`Duel.Destroy` 没有破坏的话不给与伤害
  （`puzzle362_rules`）。
新出现的 14 条记录都是已知的两类：12 条是 ygopro 在模型没有的时点问要不要发动自由连锁的卡（机装天使 引擎天兵 6 条、极弱音 4 条、
海龙神的加护 1 条、收缩 1 条），2 条是连锁结算之后 ygopro 问对方要不要发动奈落的落穴（模型里开放状态下只有回合玩家能行动）。

残局 1031～1040 的 239 条打法里 149 条两边一致走完，89 条 Lean 不允许的那一步 ygopro 也不允许；1295 局随机对局（每个新用例 5 局）里 1295 局两边一致走完。
新用例的记录有 171 条，都看过了：167 条是以前写过的一类：强制脱出装置、活死人的呼声、魔炮战机 达磨羯磨、翻脸不认人、停战协定、蓄积硫酸的落穴、月之书、月全食之书、进化的分歧点在 Lean 没有的时点也可以发动；3 条是自然樱桃从卡组里选同名卡的时候（残局 1033），比较程序拿的是另一张同名卡，卡组里剩下的卡是一样的，顺序不一样；1 条是异虫贵族用自己的操作反转的时候（`puzzle1032_noble_rules#4`），ygopro 照样发动这个效果、什么也不处理，模型不发动，也是以前写明的简化。

残局 1021～1030 的 309 条打法里 228 条两边一致走完，75 条 Lean 不允许的那一步 ygopro 也不允许，3 条是 Lean 不允许放弃必发的效果，3 条停在这一轮新写下的差别（README 的第 25 条）；1645 局随机对局（每个新用例 5 局）里 1640 局两边一致走完。
新用例的记录有 101 条，都看过了：93 条是以前写过的一类：半伤不破、威风妖怪音波、No.105 燃烧拳击手 流星之指套拳士、突进、No.73 激泷神 渊涛、效果遮蒙者、假面变化、旋风在 Lean 没有的时点也可以发动；另外 8 条是同一个新的差别（README 的第 25 条）：残局 1025 的 3 个用例里被战斗破坏的拒绝棉羊，ygopro 的脚本让它回到手卡，这里照卡片文字，所以这 3 条打法和 5 局随机对局停在那里。

残局 1011～1020 的 292 条打法里 176 条两边一致走完，113 条 Lean 不允许的那一步 ygopro 也不允许，3 条是 Lean 不允许放弃必发的效果；1560 局随机对局（每个新用例 5 局）里 1559 局两边一致走完。
比较程序这次加了三处：手卡里的诱发效果付代价；几张同名的卡都诱发了的时候，按那只怪兽在场上的位置选对应的那一个；把自己特殊召唤的墓地效果，核对动作里写的是不是这张卡自己。
新用例的记录有 220 条，都看过了，都是以前写过的几类：192 条是禁忌的圣杯、栗子圆、连接栗子球、月之书、旋风、给死者的供物、教导的圣女 艾克莉西娅、D.D.乌鸦、突进在 Lean 没有的时点也可以发动；18 条是残局 1012 的怪兽放在第几格（模型只记连接怪兽的格子）；8 条是攻击宣言时先问哪一方（选择一样，只是顺序不同）；1 条是手卡里有 2 张武神器-五百箇时，ygopro 一次问完，放弃就都放弃，Lean 一张一张问；1 条是炸裂装甲在同一个连锁里先被选为对象、又发动（模型里发动了的陷阱卡马上离场），这一局停在那里。

残局 1001～1010 的 218 条打法里 137 条两边一致走完，76 条 Lean 不允许的那一步 ygopro 也不允许，4 条是 Lean 不允许放弃必发的效果，1 条只有 Lean 不允许（高速战士，Lean 要先放弃一次优先权）；1190 局随机对局（每个新用例 5 局）里 1190 局两边一致走完。
新用例的记录有 140 条，都看过了：139 条是强制脱出装置、禁忌的圣杯、旋风、月之书、王家长眠之谷、螺旋枪杀、灵魂龙、高速战士、突进、给死者的供物在 Lean 没有的时点也可以发动；1 条是高速战士（`puzzle1004_speed_rules#5`）：Lean 的战斗阶段开始时有一个窗口，要先放弃一次优先权才到战斗步骤，那里谁都没有能发动的效果，ygopro 就不问，直接进战斗步骤。这是问法不同，结果一样。没有一局停下来。

残局 991～1000 的 275 条打法里 142 条两边一致走完，133 条 Lean 不允许的那一步 ygopro 也不允许；1475 局随机对局（每个新用例 5 局）里 1472 局两边一致走完。
新用例的记录有 353 条，都看过了：347 条是 Y-龙头、Z-金属履带、幻魔皇 拉比艾尔、狱火机·亚得米勒、效果遮蒙者、旋风、炼狱的灾天、W-弹射飞翼、给死者的供物在 Lean 没有的时点也可以发动；3 条是同一个窗口里先问哪一方，两边不一样（不影响结果）；另外 3 条是残局 1000 的随机对局停了下来：降雷皇 哈蒙战斗破坏怪兽时给与对方 1000 伤害，这里的替身只写了数值。

残局 981～990 的 189 条打法里 152 条两边一致走完，35 条 Lean 不允许的那一步 ygopro 也不允许，2 条是 Lean 不允许放弃必发的效果；1045 局随机对局（每个新用例 5 局）里 1045 局两边一致走完。
新用例的记录有 615 条，都看过了：月之书、旋风、效果遮蒙者、恶作剧风之幼龙妖精、强制脱出装置、龙之逆鳞在 Lean 没有的时点也可以发动；还有 3 条是荼吉尼和弁天的效果同时诱发的时候，Lean 一个一个地问，ygopro 一起问。没有一局停下来。

残局 971～980 的 234 条打法里 122 条两边一致走完，111 条 Lean 不允许的那一步 ygopro 也不允许，1 条是 Lean 不允许放弃必发的效果；1270 局随机对局（每个新用例 5 局）里 1270 局两边一致走完。
新用例的记录有 193 条，都看过了，全部是雷破、巨石遗物无形态、书灵师·魔法少女、天枪龙之影灵衣在 Lean 没有的时点也可以发动。没有一局停下来。
对比脚本加了两点：融合、仪式召唤从卡组拿素材（和仪式怪兽）时，选从上数第几张同名卡；遗式的写魂镜不用素材，写了素材的打法两边都不允许。

残局 961～970 的 241 条打法里 144 条两边一致走完，90 条 Lean 不允许的那一步 ygopro 也不允许，7 条是 Lean 不允许放弃必发的效果；1305 局随机对局（每个新用例 5 局）里 1305 局两边一致走完。
新用例的记录有 312 条，都看过了：311 条是雷破、手札断杀在 Lean 没有的时点也可以发动；1 条是先问哪一方的顺序不一样（以前就有的一类，能选的一样）。没有一局停下来。

残局 951～960 的 205 条打法里 126 条两边一致走完，77 条 Lean 不允许的那一步 ygopro 也不允许，2 条是 Lean 不允许放弃必发的效果；1125 局随机对局（每个新用例 5 局）里 1119 局两边一致走完。
新用例的记录有 54 条，都看过了：48 条是龙骑兵团骑士-魔枪龙骑士、强制脱出装置、暗黑骑士 盖亚本源、淘气仙星的花束、极星宝 布里希嘉·曼、性能过剩在 Lean 没有的时点也可以发动；6 条是差异 24（卓尔加为上级盖放而被解放的时候，ygopro 也回复 2000 基本分，这 6 局停在那里）。

残局 941～950 的 175 条打法里 107 条两边一致走完，66 条 Lean 不允许的那一步 ygopro 也不允许，2 条是 Lean 不允许放弃必发的效果；975 局随机对局（每个新用例 5 局）里 975 局两边一致走完。
新用例的记录有 872 条，都看过了：571 条是在连锁上可以把正在发动的魔法·陷阱卡作为对象或者代价（旋风、非常食；模型里正在发动的卡不在场上，以前就有的一类）；221 条是强制脱出装置、旋风、非常食、给死者的供物在 Lean 没有的时点也可以发动；79 条是例子里的替身（甲虫装机 蝗虫、变形斗士·收录机）自己的效果，模型里没有写；1 条是 Lean 不允许放弃的必发效果（独角兽之角），ygopro 自己发动了它。

残局 931～940 的 159 条打法里 79 条两边一致走完，80 条 Lean 不允许的那一步 ygopro 也不允许；895 局随机对局（每个新用例 5 局）里 890 局两边一致走完。
新用例的记录有 162 条，都看过了：153 条是强制脱出装置、旋风、沙尘之大龙卷、玩具罐、鬼计匿影、微睡之罪宝-梦王鸦在 Lean 没有的时点也可以发动；3 条是转生炎兽 堇色奇美拉已经放弃了的诱发效果，ygopro 在同一个时点再问一次；1 条是先问哪一方的顺序不一样（以前就有的一类，能选的一样）；5 条是沙尘之大龙卷的对象（对方盖放的强制脱出装置）在同一个连锁上发动，模型里它马上离场，ygopro 里它还在场上、被破坏，再问要不要盖放手卡：已知的简化（「连锁上发动的对象」），这几局在那里停下来。

残局 921～930 的 191 条打法里 98 条两边一致走完，91 条 Lean 不允许的那一步 ygopro 也不允许，2 条是 Lean 不允许放弃必发的效果；1055 局随机对局（每个新用例 5 局）里 1055 局两边一致走完。
新用例的记录有 1300 条，都看过了：1251 条是强制脱出装置、极寒冰柱、合成兽融合在 Lean 没有的时点也可以发动；23 条是调皮宝贝·火灯娃、调皮宝贝·脉冲娃、淘气仙星·菲沃斯、淘气仙星·胡蒂、喷气同调士已经放弃了的诱发效果，ygopro 在同一个时点再问一次；26 条是先问哪一方的顺序不一样（以前就有的一类，能选的一样）。没有一局停下来。

残局 911～920 的 182 条打法里 100 条两边一致走完，81 条 Lean 不允许的那一步 ygopro 也不允许，1 条是 Lean 不允许放弃必发的效果；1010 局随机对局（每个新用例 5 局）里 1003 局两边一致走完。
新用例的记录有 1283 条，都看过了：1273 条是强制脱出装置、D.D.乌鸦、活死人的呼声、机限爆弹、龙辉巧-右枢α、旋转引导扇区、战术交换膛室、龙之转生、猛突进、侵略的侵食崩坏在 Lean 没有的时点也可以发动；3 条是先问哪一方的顺序不一样（以前就有的一类，能选的一样）；4 局停在盖放的强制脱出装置先被毒蛇供物选为对象、再在同一个连锁里发动的地方（以前就有的一类简化：模型里发动了的通常陷阱卡已经离开场上），3 局停在朱罗纪陨石兽破坏全场以后问不问要不要特殊召唤调整（见 `scripts/difftest/README.md` 的第 23 条）。

残局 901～910 的 219 条打法里 115 条两边一致走完，104 条 Lean 不允许的那一步 ygopro 也不允许；1195 局随机对局（每个新用例 5 局）里 1190 局两边一致走完。
新用例的记录有 1331 条，都看过了：1321 条是强制脱出装置、强欲之瓶、突进、黑羽-月影之卡鲁特、对峙的宿命在 Lean 没有的时点也可以发动；5 条是先问哪一方的顺序不一样（以前就有的一类，能选的一样）；4 局停在卡组没有卡还要抽卡的地方（ygopro 判负，模型不判），1 局停在炎王兽 甘尼许能不能选自己（见 `scripts/difftest/README.md` 的第 22 条）。

残局 891～900 的 316 条打法里 144 条两边一致走完，168 条 Lean 不允许的那一步 ygopro 也不允许，4 条 Lean 不允许、ygopro 允许（爆裂龙息、元素英雄 地球侠、咒念的化身 衔尾蛇，见下）；1680 局随机对局（每个新用例 5 局）里 1680 局两边一致走完。
新用例的记录有 1916 条，都看过了：1796 条是强制脱出装置、D.D.乌鸦、月之书、突进、刚鬼 固定眼镜蛇、奇策、燕贝、电磁轨道炮、黑羽-月影之卡鲁特在 Lean 没有的时点也可以发动；120 条是爆裂龙息、元素英雄 地球侠、咒念的化身 衔尾蛇的脚本和卡的文本不一样，ygopro 多允许了一些发动（见 `scripts/difftest/README.md` 的第 19～21 条）。

残局 881～890 的 342 条打法里 149 条两边一致走完，192 条 Lean 不允许的那一步 ygopro 也不允许，1 条 Lean 不允许、ygopro 允许（星遗物的引导，见下）；1810 局随机对局（每个新用例 5 局）里 1806 局两边一致走完。
新用例的记录有 2312 条，都看过了：2286 条是强制脱出装置、D.D.乌鸦在 Lean 没有的时点也可以发动；14 条是替身卡（星遗物-『星铠』、龙辉巧-右枢α）在 ygopro 里有自己的效果；8 条是只有 1 个空位的时候 ygopro 也允许发动星遗物的引导（脚本只看有没有空位，见 `scripts/difftest/README.md` 的第 18 条）；4 局停在祈愿龙的例子里：同调召唤的东方龙的效果没有对象，ygopro 不问，模型里要先放弃。

残局 871～880 的 242 条打法里 108 条两边一致走完，134 条 Lean 不允许的那一步 ygopro 也不允许；1310 局随机对局（每个新用例 5 局）里 1310 局两边一致走完。
新用例的记录有 1672 条，都是已知的差别：1621 条是强制脱出装置、D.D.乌鸦、雷破、旋风、给死者的供物、骨猪一掷、机巧蛤蟆 四六二四、不知火流 才华之阵、突破技能在 Lean 没有的时点也可以发动；43 条是替身卡（冰水艇 翡翠灵翠鸟）在 ygopro 里有自己的效果；8 条是墓地里有 2 张同名的机甲忍者 水：攻击宣言时 ygopro 先问第 2 张要不要接着发动，Lean 里同名的卡同时诱发只算 1 次。

残局 861～870 的 204 条打法里 101 条两边一致走完，103 条 Lean 不允许的那一步 ygopro 也不允许；1120 局随机对局（每个新用例 5 局）里 1120 局两边一致走完。
新用例的记录有 1384 条，都是已知的差别：1337 条是强制脱出装置、活死人的呼声、礼物卡、雷破在 Lean 没有的时点也可以发动；16 条是替身卡（水龙星-赑屃、莫忘催眠羊）在 ygopro 里有自己的效果；28 条是同一条连锁里才加入手卡、回到手卡的卡（守护龙 加尔米德、圣座天嗣 坐天使、蔷薇少女）：ygopro 在连锁处理完以后让它看见之前送去墓地的卡，Lean 要求那时候它已经在手卡；3 条是两边先问谁的顺序不同。

残局 851～860 的 264 条打法里 131 条两边一致走完，133 条 Lean 不允许的那一步 ygopro 也不允许；1420 局随机对局（每个新用例 5 局）里 1419 局两边一致走完。
新用例的记录有 1650 条，都是已知的差别：1605 条是强制脱出装置、雷破、月之书、方程式运动员下压力、时间潜行者表圈潜艇在 Lean 没有的时点也可以发动；30 条是替身卡（龙之溪谷、松果小矮人）在 ygopro 里有自己的效果；8 条是墓地有 4 张重整龙的局面，ygopro 让其中 1 张除外另外 3 张（Lean 按英文文本，同名卡不算；真实的卡组放不下 4 张）；6 条是卡组里有几张同名卡时少掉的是哪一张不同；1 条是同一条连锁里已经处理完的强制脱出装置，Lean 里已经在墓地，时间潜行者表圈潜艇可以选它，ygopro 里还在场上，那 1 局停在这里。

残局 841～850 的 186 条打法里 112 条两边一致走完，74 条 Lean 不允许的那一步 ygopro 也不允许；1030 局随机对局（每个新用例 5 局）里 1029 局两边一致走完。
新用例的记录有 1052 条，都是已知的差别：1011 条是强制脱出装置、给死者的供物、雷源龙-雷龙在 Lean 没有的时点也可以发动；29 条是只当作素材、对象用的替身卡（白魔女 迪亚贝尔泽）在 ygopro 里有自己的效果；8 条是两个诱发效果同时可以发动时 ygopro 一起问（不知火的锻师、灯鱼）；2 条是从手卡发动的诱发效果，ygopro 和诱发即时效果一起问；2 条是轮回天狗在卡组没有同名卡时也必须发动（Lean 里什么都做不了的必发效果不发动，那 1 局停在这里）。

残局 831～840 的 180 条打法里 105 条两边一致走完，75 条 Lean 不允许的那一步 ygopro 也不允许；1000 局随机对局（每个新用例 5 局）里 1000 局两边一致走完。
新用例的记录有 1079 条，都是 ygopro 里可以选的更多，是已知的差别：1015 条是强制脱出装置、雷破、闪刀机-大黄蜂浮游单元在 Lean 没有的时点也可以发动；64 条是只当作素材、对象用的替身卡（再世之战神 伯列史特、直播☆双子 璃拉·糖果、直播☆双子 姬丝基勒·霜精、主宰者·许珀里翁、霸王龙 扎克）在 ygopro 里有自己的效果。

残局 821～830 的 207 条打法里 98 条两边一致走完，109 条 Lean 不允许的那一步 ygopro 也不允许；1135 局随机对局（每个新用例 5 局）里 1135 局两边一致走完。
新用例的记录有 1362 条，都是 ygopro 里可以选的更多，是已知的差别：强制脱出装置、突进、月之书、形态变化、爆裂模式、乌合无象、永火妄想、燕巢在 Lean 没有的时点也可以发动。

残局 811～820 的 211 条打法里 123 条两边一致走完，87 条 Lean 不允许的那一步 ygopro 也不允许，1 条停在已知的差别（链犬）；1155 局随机对局（每个新用例 5 局）里 1154 局两边一致走完。
链犬处理的时候不满足条件的那个用例，处理的结果和 ygopro 不同（`scripts/difftest/README.md` 第 17 条，已知的差别；2 条记录）。新用例的其余记录有 780 条，都是 ygopro 里可以选的更多，是已知的差别：强制脱出装置、旋风、D.D.乌鸦在 Lean 没有的时点也可以发动。
* 树熊海獭、月光红狐只能选攻击力比 0 大的怪兽（`aux.nzatk`），模型原来漏了，已经改正。
* 连接怪兽没有守备力：上升守备力的效果（孩星老爷等）对它没有意义，对照的时候两边都写 0。

残局 801～810 的 194 条打法里 119 条两边一致走完，75 条 Lean 不允许的那一步 ygopro 也不允许；1070 局随机对局（每个新用例 5 局）里 1069 局两边一致走完。
一局随机对局停在小子防御的处理上（`scripts/difftest/README.md` 第 16 条，已知的差别）。新用例的其余记录有 1343 条，都是 ygopro 里可以选的更多，是已知的差别：强制脱出装置、月之书、超电磁龟这些卡在 Lean 没有的时点也可以发动（1342 条）；两个诱发效果一起排队的时候，ygopro 可以先选后一个（1 条）。
* 光道防护罩的 `EFFECT_COUNT_CODE_CHAIN` 按场上的那张卡算（长眠不醒的噩梦按卡名算）；火焰壁的条件是 `not e:GetHandler():IsStatus(STATUS_CHAINING)`：
  同一连锁上只能用 1 次，盖放的火焰壁发动的同时也不能用。模型原来都不是这样，已经改正。

残局 791～800 的 214 条打法里 102 条两边一致走完，112 条 Lean 不允许的那一步 ygopro 也不允许；1170 局随机对局（每个新用例 5 局）里 1170 局两边一致走完。
新用例的记录有 1763 条，都是 ygopro 里可以选的更多，是已知的差别：强制脱出装置、D.D.乌鸦这些卡在 Lean 没有的时点也可以发动（1730 条）；正在发动的魔法·陷阱卡，ygopro 里龙卷龙可以选它作为对象，模型里它不在场上（26 条）；例子里用替身写的卡，自己的效果没有写进模型（7 条）。
* 超量素材：`compare_field` 现在比较每只怪兽的素材的卡名，原来只比较数量。
* 取除自己场上任意怪兽的素材作为代价：ygopro 一般直接在所有的素材里选；超量能量的脚本先问选哪只怪兽，再问选它的哪个素材。

残局 781～790 的 160 条打法里 86 条两边一致走完，74 条 Lean 不允许的那一步 ygopro 也不允许；900 局随机对局（每个新用例 5 局）里 900 局两边一致走完。
新用例的记录有 218 条，都是 ygopro 里可以选的更多，是已知的差别：强制脱出装置、雷破这些卡在 Lean 没有的时点也可以发动（175 条）；正在发动的魔法·陷阱卡，ygopro 里龙卷龙可以选它作为对象，模型里它不在场上（6 条）；例子里用替身写的卡，自己的效果没有写进模型（33 条，另外急袭猛禽-烈焰猎鹰可以直接攻击 4 条）。
* 重叠的超量召唤：素材只有 1 只的话，ygopro 先问「要不要重叠在……上面」，`advance` 按 Lean 的素材数回答；平常的素材也够的时候才问。

残局 771～780 的 203 条打法里 131 条两边一致走完，72 条 Lean 不允许的那一步 ygopro 也不允许；1115 局随机对局（每个新用例 5 局）里 1115 局两边一致走完。
新用例的记录有 49 条，都是 ygopro 里可以选的更多，是已知的差别：传说的发条、日全食之书、迎击准备、强制脱出装置、超念铳士 瓦隆、雷破（42 条）在 Lean 没有的时点（进入战斗阶段以后、攻击结束以后……）也可以发动；同时等着处理的两个诱发效果，ygopro 一起问，Lean 一个一个问（影依的怪兽，7 条）。
* 选表示形式：ygopro 让玩家在里侧守备表示和另一种表示形式里选的时候，Lean 的「守备表示」是里侧守备表示；`answer_position` 按 ygopro 给的选项对应。

残局 761～770 的 166 条打法里 96 条两边一致走完，70 条 Lean 不允许的那一步 ygopro 也不允许；930 局随机对局（每个新用例 5 局）里 930 局两边一致走完。
新用例的记录有 139 条，都是 ygopro 里可以选的更多。其中 125 条是伤害步骤里：这一轮的卡在伤害步骤开始时、或者那里的一条连锁处理完以后，ygopro 也问能不能发动，Lean 只在翻开攻击对象以后的窗口里问一次。其他 14 条是已知的差别：给死者的供物、隐居者的猛毒药、强制脱出装置在 Lean 没有的时点（进入战斗阶段以后、攻击结束以后……）也可以发动。
* 伤害步骤：ygopro 在伤害步骤开始时（还没有翻开攻击对象，时点 0x0）、翻开攻击对象以后（`TIMING_DAMAGE_STEP`，0x2000）各问一次，连锁处理完以后再问一次；Lean 只有后面那个窗口，窗口里只有一条连锁。
* 伤害步骤里不能在攻击宣言时发动这一点，要让 ygopro 真的在攻击宣言时问才比得出来：那几个用例里另外盖着一张旋风。

残局 751～760 的 312 条打法里 149 条两边一致走完，163 条 Lean 不允许的那一步 ygopro 也不允许；1660 局随机对局（每个新用例 5 局）里 1660 局两边一致走完。
新用例的记录有 22 条，都是 ygopro 里可以选的更多，是已知的差别：盖着的雷破（18 条）在 Lean 没有的时点（阶段开始、连锁处理之后对方先行动）也可以发动；上级召唤时，作为祭品的侵入魔鬼的呼唤者的诱发效果和召唤的怪兽的诱发效果，ygopro 放在一起问（3 条），Lean 一个一个问；攻击结束以后的时点（1 条，星际仙踪-多萝塞尔的即时效果）Lean 没有。
* 诱发效果的代价：ygopro 先看代价和对象（`chk==0`）能不能发动，再付代价，最后选对象，所以刚丢弃的灵魂怪兽可以是伊奘波的对象，但是墓地里本来就要有 1 只。模型的先后一样。
* 最终念力食人魔（87622767）的脚本让它在同一次战斗里被破坏了也能发动，和卡文不一样，没有收录。

残局 741～750 的 303 条打法里 141 条两边一致走完，162 条 Lean 不允许的那一步 ygopro 也不允许；1615 局随机对局（每个新用例 5 局）里 1615 局两边一致走完。
新用例的记录有 46 条，都是 ygopro 里可以选的更多，是已知的差别：盖着的强制脱出装置（44 条）在 Lean 没有的时点（阶段开始、连锁处理之后对方先行动）也可以发动；自己手卡的速攻魔法在伤害计算的时点也可以发动（捕食霸种融合、超融合，2 条）。
* 攻击宣言时发动电子负载融合，别的怪兽正在进行的攻击停下来：脚本给的是 `EFFECT_CANNOT_ATTACK`，不是 `EFFECT_CANNOT_ATTACK_ANNOUNCE`。模型一开始让攻击继续，是这次对照发现的。
* 魔女术的创造、白之烙印这样写着「使用」的卡，发动被无效了也算用过；模型一开始允许再发动第二张，也是这次对照发现的。
* 捕食霸种融合要自己场上的 2 只暗属性怪兽，脚本只检查 2 只，不检查属性。模型按卡文写，用例避开了。
* 几张素材一起回到卡组时，ygopro 按所在的位置排：场上的在前，然后是墓地的、除外的（`card::card_operation_sort`）。`State.meltField` 改成了一样的先后，对照时牌组的顺序才一样；真正的决斗里卡组会洗切。

残局 731～740 的 316 条打法里 167 条两边一致走完，149 条 Lean 不允许的那一步 ygopro 也不允许；1680 局随机对局（每个新用例 5 局）里 1680 局两边一致走完。
新用例的记录有 30 条，都是 ygopro 里可以选的更多，是已知的差别：盖着的强制脱出装置（28 条）在 Lean 没有的时点（阶段开始、连锁处理之后对方先行动）也可以发动；替身卡魔偶甜点·布丁公主自己的诱发效果没有写（2 条）。
* 把自己解放作为代价的怪兽，处理前已经在墓地了，但是 ygopro 的 `IsSummonType(SUMMON_TYPE_SPECIAL)`、`STATUS_SPSUMMON_TURN` 还在，发动的位置也记着是怪兽区：神影依·舍金纳迦、虫惑的落穴能无效它。模型一开始不允许，是这次对照发现的。
* 作为代价丢弃、解放、除外了的卡，和效果的联系（`IsRelateToEffect`）断了，无效之后不会再破坏、除外；还在墓地的马头鬼、还在手卡的恶魔根源会。
* 不是反击陷阱的卡，脚本里没有 `EFFECT_FLAG_DAMAGE_STEP` 的在伤害步骤不能连锁（灰流丽、星光大道等 17 张），有的可以（星尘龙、屋敷童）。
* 「要破坏卡的效果」「要抽卡的效果」ygopro 看脚本的 `Duel.SetOperationInfo`：护卫防壁、八俣大蛇没有标抽卡，雷电姐姐没有标除外墓地的卡，和卡文不一样；模型按卡文写，用例避开了。

残局 721～730 的 258 条打法里 123 条两边一致走完，135 条 Lean 不允许的那一步 ygopro 也不允许；1390 局随机对局（每个新用例 5 局）里 1390 局两边一致走完。
新用例的记录有 1537 条，都是 ygopro 里可以选的更多，是已知的差别：盖着的旋风、强制脱出装置（1077 条）在 Lean 没有的时点（阶段开始、连锁处理之后对方先行动）也可以发动；手卡的 D.D.乌鸦、急速充电器（286 条）也一样；只当素材或对象用的替身卡（调皮宝贝、超接地展开、新宇宙、不死世界）自己的效果没有写（174 条）。
* 几张卡一起回到卡组：ygopro（不洗牌的时候）把后面的卡放在上面，模型一样，所以卡组的顺序可以直接比较。
* 墓地有两张同名卡、只拿回一张的时候，两边可能拿的不是同一张，之后卡组的顺序会不一样；用例里换成了不同名的卡。
* 从手卡发动的怪兽效果，发动的卡先去墓地，再选墓地的对象：对照程序（`compare.py` 的 `make_plan`）数墓地的位置时要算上它，这一轮改了。

残局 711～720 的 242 条打法里 99 条两边一致走完，143 条 Lean 不允许的那一步 ygopro 也不允许；1310 局随机对局（每个新用例 5 局）里 1310 局两边一致走完。
新用例的记录有 450 条，都是 ygopro 里可以选的更多，是已知的差别：盖着的旋风、收缩（448 条）在 Lean 没有的时点（阶段开始、连锁处理之后对方先行动）也可以发动；真六武众-瑞穂的代价（2 条）：卡面写的是解放「表侧表示」的「六武众」怪兽，模型按卡面，ygopro 的脚本里侧表示的也可以解放。
* 和自己的攻击力比较的效果（流浪勇者 弗里德、魔轰神 加尔巴斯、元素英雄 雷霆巨人）：ygopro 处理时再看一次。用例里雷霆巨人的效果发动以后被收缩减半，两边都不破坏。
* 宝石骑士·翠玉的代价是通常怪兽，衍生物也算（`TYPE_NORMAL`），可以和它一起除外：用例里是动态密码的衍生物。
* 没有收录的两张：入魔巨偶虫的脚本处理时再看一次对象的等级和属性，炎之魔精 伊格尼斯的脚本在支付代价之前就要求墓地有炎属性怪兽，卡文里都看不出来。

残局 701～710 的 341 条打法里 177 条两边一致走完，164 条 Lean 不允许的那一步 ygopro 也不允许；1805 局随机对局（每个新用例 5 局）里 1805 局两边一致走完。
新用例的记录有 865 条，都是 ygopro 里可以选的更多，是已知的差别：盖着的卡（旋风、雷破、活死人的呼声，845 条）在 Lean 没有的时点（阶段开始、连锁处理之后对方先行动）也可以发动；同时等着发动的第二个诱发效果 ygopro 一起给出（影依，9 条）；替身卡没有写进模型的效果（轰界王战 哈尔王、鹰身女妖的狩猎场，9 条）；自己场上有亚马逊宠物虎的时候把盖着的亚马逊宠物仔虎反转召唤（2 条）：Lean 不允许，ygopro 允许、然后只留下 1 只。
* 「场上只能有 1 张」（`Card.SetUniqueOnField`）：对照 `field::check_unique_onfield` 改了规则：召唤、反转召唤、表侧表示特殊召唤的卡自己有这个限制的话，场上的那张效果被无效了也算（用例里有被禁忌的圣杯无效的武神-倭）。
  两种情况和 ygopro 不一样，用例里不让它们出现：控制权转移或者里侧表示的怪兽被效果翻开，让场上出现 2 张，ygopro 让玩家留下 1 张，模型里都留着；亚马逊宠物仔虎在亚马逊宠物虎表侧表示的时候不能从手卡特殊召唤，ygopro 可以，然后留下 1 张。
* 「这张卡发动的回合，某某怪兽不能攻击」：ygopro 用 `Duel.AddCustomActivityCounter` 或者 `Duel.GetActivityCount` 数这回合的攻击宣言，攻击过的怪兽离场以后也算。模型以前只看还在场上的怪兽，现在用 `Player.strikers` 记着。

残局 691～700 的 253 条打法里 140 条两边一致走完，113 条 Lean 不允许的那一步 ygopro 也不允许；1365 局随机对局（每个新用例 5 局）里 1365 局两边一致走完。
新用例的记录有 1237 条，都是 ygopro 里有更多的发动时点（旋风、突进、雷破），是已知的差别：盖着的卡在 Lean 没有的时点（阶段开始、连锁处理之后对方先行动）也可以发动，手卡的速攻魔法卡（突进）在战斗阶段的时点也可以发动。
* 特殊召唤的怪兽：JSON 里的怪兽多了 `sp`（从哪里特殊召唤的）。摆局面时用 `Debug.PreSummon(c, SUMMON_TYPE_SPECIAL, 位置)`，ygopro 的 `IsSummonType`、`IsSummonLocation` 才会当作特殊召唤的怪兽；
  里侧表示的怪兽只写召唤的方式，不写位置（ygopro 把怪兽变成里侧表示时会清掉位置）；没有写 `sp` 的怪兽当作不是特殊召唤的。必发的效果（化石恐龙 肿头龙、吓灼之魔神、星舰侦察机、灼热僵尸、废铁搜索鸟）在用例里都有对象或者可以抽的卡，
  因为没有东西可以处理的必发效果，ygopro 照样发动，模型里不发动。
* 背护卫（`c56198785.lua`）选里侧表示的怪兽作对象：脚本写了 `EFFECT_FLAG_SET_AVAILABLE`，但是引擎里 `EFFECT_FLAG_SINGLE_RANGE` 的效果对里侧表示的怪兽都不适用（`effect::is_available`），
  ygopro 里那只怪兽还是会被破坏。模型照卡片文本，不会被破坏；用例只检查可以选它作对象。

残局 681～690 的 180 条打法里 88 条两边一致走完，92 条 Lean 不允许的那一步 ygopro 也不允许；1000 局随机对局（每个新用例 5 局）里 1000 局两边一致走完。
新用例的记录有 302 条，都是 ygopro 里有更多的发动时点（旋风、强制脱出装置），是已知的差别：盖着的卡在 Lean 没有的时点（阶段开始、连锁处理之后对方先行动）也可以发动。
* 召唤规则的代价和卡的发动的代价一样的（`ProcCost.pay`）：和 `Cost.pick` 一样在 JSON 里给出每张卡（`pick`、`pickHow`）；全部解放的（真魔兽 加泽特）加上 `pickAll`，ygopro 不问玩家，直接解放全部怪兽，只能检查 Lean 给的是不是全部。
* 代价给少了、给多了的用例：ygopro 做完召唤规则的特殊召唤会发 `MSG_SPSUMMONING`。还没有发、还在问选哪张卡的，是给少了；已经发了、Lean 给的卡还有剩下的，是给多了。门之守护神的三只怪兽 ygopro 分三次问，每次 1 只。

残局 671～680 的 161 条打法里 71 条两边一致走完，90 条 Lean 不允许的那一步 ygopro 也不允许；905 局随机对局（每个新用例 5 局）里 905 局两边一致走完。
新用例的记录有 575 条，都是 ygopro 里有更多的发动时点（旋风、月光苍猫、复仇死者的突击），是已知的差别：月光苍猫是导入不了的卡，Lean 里没有它自己的效果；复仇死者的突击是战斗中从手卡发动速攻魔法。
* 从手卡、场上、卡组里选的代价（`Cost.pick`）：JSON 里给出每张卡在哪里、是第几张、叫什么（`pick`）和怎么支付（`pickHow`），比对脚本据此回答 ygopro 的选择。杀炎星-牛逵要的 2 张 ygopro 分两次问，每次 1 张；Lean 只给 1 张、给了 3 张的，看发动有没有完成（`MSG_CHAINED`）和有没有剩下的卡来判断 ygopro 也不允许。
* 没有正规召唤过的额外卡组的怪兽：ygopro 的 `EnableReviveLimit` 不让它从墓地特殊召唤。模型的 `Action.rise` 以前漏了这一条，是写喷气战士的用例时发现的（`puzzle677_rules`）。
* 「2 星以下的怪兽」不包括没有等级的超量怪兽（ygopro 的 `IsLevelBelow`）：解放侵入魔鬼·蟑蠊的用例两边都不允许（`puzzle677_rules`）。
* 比对脚本的一处漏洞，已经改了：以墓地的卡为对象时按卡名找，墓地有两张同名卡的话拿到的可能不是同一张。急袭猛禽-反派雕以急袭猛禽-战备为对象，连锁把那一张急袭猛禽-战备除外，ygopro 那边选的却是另一张，结果不一样。现在按「第几张同名卡」对应（`nth_copy`）。

残局 661～670 的 168 条打法里 87 条两边一致走完，81 条 Lean 不允许的那一步 ygopro 也不允许；940 局随机对局（每个新用例 5 局）里 940 局两边一致走完。
新用例的记录有 896 条，都是 ygopro 里有更多的发动时点（D.D.乌鸦、旋风、沙漠之光、雷破、龙辉巧-天棓三β），是已知的差别；龙辉巧-天棓三β 是导入不了的卡，Lean 里没有它自己的效果。
* 在墓地发动的效果：JSON 里给出另外的代价的种类（`costKind`：丢弃手卡、放回卡组、除外墓地的卡）和这张卡是不是留在墓地（`stays`），比对脚本按种类回答 ygopro 的选择。留在墓地的卡在 Lean 里排到墓地的最后面，`State.activateGrave` 的编号都是去掉这张卡以后的编号；ygopro 按卡名找，不看顺序。
* 把自己加入手卡的（神剑-凤凰剑、宝石骑士融合、魔轰神 库沙诺、骑甲虫队上陆态势、魔救之合缘）：连锁中这张卡被 D.D.乌鸦除外的话，两边都不加入手卡，代价不回来（`puzzle661_rules`、`puzzle666_rules`）。
* 次数限制：妖怪筑巢的祠堂的两个效果共用 1 次；魔救之合缘、英豪使者的两个效果各 1 次，从手卡的发动被魔法干扰阵无效了，这个回合也不能再发动（脚本的 `SetCountLimit` 没有 `EFFECT_COUNT_CODE_OATH`），两边一样（`puzzle669_zombie_rules`、`puzzle670_twice_rules`）。
* 比对脚本的一处漏洞，已经改了：Lean 不允许的动作里，除外作代价的卡 ygopro 不接受，但是这个动作的**对象**正好是 ygopro 列出的卡的话，脚本把对象当成了代价的回答，误报「只有 Lean 不允许」（纹章兽 阿伯康韦龙，代价写了狮子）。现在先比较代价（解放的代价以前就是这样检查的）。
* 劫火之长眠姬 幽鬼睡美人检索的幽合-幽鬼融合不在卡池里，没有对过。

残局 651～660 的 171 条打法里 92 条两边一致走完，79 条 Lean 不允许的那一步 ygopro 也不允许；955 局随机对局（每个新用例 5 局）里 955 局两边一致走完。
新用例的记录有 1206 条，都是 ygopro 里有更多的发动时点（星际仙踪-稻草人、炎热刀 日珥、No.25 重装光学摄影机 焦点之力、恐龙摔跤手·潘克拉辛角龙、旋风、魔女术工匠·服装女巫、活死人的呼声、给死者的供物、效果遮蒙者、电磁石战士α、电磁石战士β、电磁石战士γ、雷破、失乐之魔女、召唤师 阿莱斯特、黑羽-极夜之大马士革刀鸟、命运英雄 匕首人），是已知的差别。
* 诱发即时效果的代价：Lean 的动作写明代价是哪些卡，JSON 里另外给出代价的种类（`costKind`），比对脚本按种类回答 ygopro 的选择（丢弃、除外、取除素材、解放；和另一只怪兽一起解放的话 ygopro 只问另一只）。
* 同一只怪兽有起动效果和诱发即时效果（鲜花女男爵、魔女术工匠·宝石女巫、星际仙踪-稻草人）：ygopro 的选项里那只怪兽出现两次，比对脚本从卡片脚本里读每个效果的类型和描述来区分（`effect_descs`）。两个效果的「1 回合 1 次」分开算，Lean 是 `Monster.onceUsed` 和 `Monster.quickUsed`（`Monster.use_apart`、`puzzle651_rules`、`puzzle653_rules`、`puzzle654_mine_rules`）。
* 主要阶段结束的时候：ygopro 在回合玩家宣言进入战斗阶段时先只问对手（`TIMING_MAIN_END`），他发动了什么的话，处理完还是主要阶段 1；那之后才是战斗阶段开始时的询问，先问回合玩家。Lean 把两次询问合成一个窗口（`State.toBattle`、`State.mainEnd`）：对手有只能在主要阶段发动的效果（效果遮蒙者、失乐之魔女）时对手先行动，他用这种效果就回到主要阶段 1；用别的卡（旋风）算在战斗阶段开始时，这种情况 ygopro 先问回合玩家。JSON 里的 `mainEnd` 说明是哪一种。
* 随机对局发现了一处规则差别，已经改了：加农炮兵发动效果，自己连锁雷破破坏它，对手再连锁效果遮蒙者。ygopro 里那 500 伤害没有（`Duel.NegateRelatedChain`：连锁上被无效的怪兽离场后，那一环也不处理），原来的模型照常处理。现在一样了（`State.silence`、`State.monNegated_silent`、`puzzle659_rules`）。No.25 重装光学摄影机 焦点之力、霞鸟 辉剑鸟、狮面草的鬃毛、最后的进军的脚本没有这一句，模型里不分开，没有用例碰到。
* 怪兽让召唤无效（核成过量体、进化帝·半鸟龙、侵入魔鬼·蟑蠊）：和反击陷阱一样，只有连锁是空的时候可以；侵入魔鬼·蟑蠊的 5 星只看被召唤的怪兽。
* 炎热刀 日珥、黑羽-极夜之大马士革刀鸟、召唤师 阿莱斯特、命运英雄 匕首人在 ygopro 里还可以在伤害步骤里、伤害计算前发动，Lean 里不能（伤害步骤里能发动的只有写着伤害步骤、伤害计算时的效果），列为「只有 ygopro 有的选项」。
* 电磁石战士α 和召唤师 阿莱斯特的检索、白之圣女 艾克莉西娅的特殊召唤在卡池里没有可以选的卡，没有对过。

残局 641～650 的 120 条打法里 89 条两边一致走完，31 条 Lean 不允许的那一步 ygopro 也不允许；700 局随机对局（每个新用例 5 局）里 700 局两边一致走完。
新用例的记录有 774 条，都是 ygopro 里有更多的发动时点（旋风、雷破），是已知的差别。
* 「这张卡被送去墓地的场合」：ygopro 是 `EVENT_TO_GRAVE`，条件函数看 `GetPreviousLocation`（从哪里）和 `REASON_…`（怎么）。作为代价送去墓地的卡在那条连锁处理完以后才发动；写着「时，可以」的（没有 `EFFECT_FLAG_DELAY`）错过时点（`puzzle643_rules`、`puzzle650_rules`）。Lean 是 `State.toll` 和 `Burial.canMiss`。
* 必发的效果把自己特殊召唤（暗黑界的尖兵 贝基、出于黑暗的绝望）：没有别的可以连锁的时候 ygopro 自己发动、自己处理，直接问表示形式。比对脚本等 Lean 一边发动到这里再回答（`auto_rise`）。
* 传说的白石连着两次送去墓地：ygopro 两条连锁都自己处理完了，从卡组拿哪张也不问。比对脚本从这条连锁自己的发动开始找对应的处理（`first_match_taken`）。
* 走溜溜天狗的卡文是「被对方的卡的效果送去墓地」，脚本多要求「被破坏」。Lean 按卡文，用例里只有破坏的情况。

残局 631～640 的 86 条打法里 69 条两边一致走完，17 条 Lean 不允许的那一步 ygopro 也不允许；530 局随机对局（每个新用例 5 局）里 530 局两边一致走完。
新用例的记录有 53 条，都是 ygopro 里有更多的发动时点（活死人的呼声、旋风），是已知的差别。
* 战斗破坏的怪兽的效果无效化：ygopro 在伤害计算后（`EVENT_BATTLED`）给那只怪兽 `EFFECT_DISABLE` 和 `EFFECT_DISABLE_EFFECT`，去了墓地也还在，所以它的效果可以发动，但是连锁处理的时候什么都不做；Lean 是 `State.hush` 和 `State.monNegated`。
* 扩散的波动还给 `EFFECT_CANNOT_TRIGGER`，那些效果连发动都不行（`puzzle639_rules`、`puzzle639_flip_rules`）；Lean 是 `State.trigRef_barred`。
* 魔轰神 索尔基乌斯被对方的冥界的魔王 哈·迪斯战斗破坏以后，从墓地把自己特殊召唤的效果付了代价也不处理（`puzzle635_foe_rules`）。

残局 621～630 的 144 条打法里 87 条两边一致走完，57 条 Lean 不允许的那一步 ygopro 也不允许；820 局随机对局（每个新用例 5 局）里 820 局两边一致走完。
新用例的记录有 162 条，都是 ygopro 里有更多的发动时点（旋风、雷破、D.D.乌鸦），是已知的差别。
* 向对方怪兽全部各作 1 次攻击：ygopro 是 `EFFECT_ATTACK_ALL`，它自己记着攻击过的怪兽，不能再选的怪兽不在 `SELECT_CARD` 里；Lean 是 `State.hits`。
* 只再 1 次可以继续攻击：ygopro 是 `Duel.ChainAttack`，条件（`IsChainAttackable`）在事件产生的时候检查，不满足的话不诱发；Lean 也是诱发的时候检查（`State.encores`）。
* 星光体障壁把究极恐兽的第 2 次攻击变成直接攻击时，两边都要求重新选择攻击对象（`puzzle622_barrier_rules`）。

残局 611～620 的 119 条打法里 69 条两边一致走完，50 条 Lean 不允许的那一步 ygopro 也不允许；695 局随机对局（每个新用例 5 局）里 695 局两边一致走完。
新用例的记录有 657 条，都是 ygopro 里有更多的发动时点（旋风、D.D.乌鸦、雷破、限制解除），是已知的差别。
* 后半句要再选卡的效果：Lean 用 `.choose` 选卡，ygopro 是 `SELECT_CARD`。写着「可以」的，ygopro 先问要不要做（`SELECT_YESNO`），Lean 的 `.choose none` 是不做；同调贪欲的「可以再抽 1 张」在 Lean 是 `.choose (some (.alt 0))`。
* 苦涩的决断的脚本让玩家选两次（先选送去墓地的，再选加入手卡的同名怪兽），Lean 只选一次，因为第二张一定同名。
* 迅捷翻车鱼的脚本自己从卡组取第一张「迅捷翻车鱼」，不问选哪张，只问表示形式。

残局 601～610 的 138 条打法里 94 条两边一致走完，44 条 Lean 不允许的那一步 ygopro 也不允许；790 局随机对局（每个新用例 5 局）里 781 局两边一致走完。
新用例的记录有 944 条：935 条是旋风、D.D.乌鸦、月之书、收缩、雷破在 ygopro 里有更多的发动时点；另外 9 条对应中途停下的 9 局，原因相同：旋风被选为对象之后自己又连锁发动，ygopro 里它还算在场上（会被破坏，后半句照样处理），模型里已经不算。都是已知的差别。
* 暗之诱惑、凡人的施舍：抽卡之后 ygopro 让玩家从手卡选 1 张要除外的卡（`SELECT_CARD`），Lean 是 `.choose (some (.discard [i]))`；没有这样的卡的话两边都不问，手卡全部送去墓地。
* 「直到回合结束时不能……」的限制两边一样：不能攻击宣言、只有某种怪兽能攻击、只能特殊召唤某种怪兽。写这些例子的时候发现水舞台装置从场上送去墓地时的特殊召唤在模型里会被忽略，已经改好。

残局 591～600 的 134 条打法里 99 条两边一致走完，34 条 Lean 不允许的那一步 ygopro 也不允许，1 条是 Lean 不允许放弃必发的效果；770 局随机对局（每个新用例 5 局）里 770 局两边一致走完。
新用例的记录有 878 条：860 条是旋风、月之书在 ygopro 里有更多的发动时点；7 条是 Lean 已经放弃发动的星光体障壁、工作列车 红色信号，ygopro 还列着；11 条是两边问的先后不同。都是已知的差别。
* 地缚灵的引诱：能直接攻击的话 ygopro 先问变成直接攻击还是选怪兽（`SELECT_OPTION`，1213、1214），再选怪兽；Lean 只有一个动作（`.choose (some (.alt 0))` 或者
  `.choose (some (.monster .opp i))`），比较程序回答两个问题（`Run.apply`）。Lean 选直接攻击而 ygopro 没有问的话，说明那时不能选，两边都不允许。
* 马上进行伤害计算（诱饵龙、通向进化的吊桥、工作列车 红色信号）：ygopro 在效果处理的途中进行（`Duel.CalculateDamage`），连锁处理完之后才破坏怪兽、诱发「战斗破坏」的效果，Lean 一样（`State.lureTo`）。
* 两种用例没有加，因为模型故意和 ygopro 不一样（写在 `Basic.lean` 里）：能攻击 2 次的怪兽和马上进行伤害计算；马上进行伤害计算之后再处理炸裂装甲、次元幽闭、二重巴塞舞姿（ygopro 的结果取决于新的攻击对象由哪位玩家控制：
  `card::attack_controler` 没有设置，一直是 0）。

残局 581～590 的 125 条打法里 76 条两边一致走完，44 条 Lean 不允许的那一步 ygopro 也不允许，5 条是 Lean 不允许放弃必发的效果；725 局随机对局（每个新用例 5 局）里 725 局两边一致走完。
新用例的记录有 1165 条：1161 条是旋风、雷破、活死人的呼声在 ygopro 里有更多的发动时点；3 条是手卡的机巧大暴走，ygopro 在伤害步骤里也列出来；1 条是两边问的先后不同。都是已知的差别。
* 重新选择攻击对象（`State.replay`，窗口 `"replay"`）：ygopro 问要不要继续攻击（`SELECT_YESNO`，desc 30），比较程序核对两边这时都在重新选择。Lean 的 `Action.pass` 回答「不」；
  `Action.attack` 回答「是」，再选新的攻击对象（`Run.start_replay`、`Run.replay`）。必须攻击的怪兽 ygopro 不问要不要，直接让玩家选（`EFFECT_MUST_ATTACK`），
  Lean 的 `Action.pass` 不合法，两边一样（`puzzle582_rules`）。以前两边不一样的 32 条记录没有了。
* 必须攻击的怪兽还能攻击的话，ygopro 的战斗阶段选项里没有「进入主要阶段 2」（`to_m2`），Lean 的 `Action.toMain2` 也不合法。
* 同一只怪兽先后有必发和选发的诱发效果时（电子幼体：被选择为攻击对象、被战斗破坏），中间没有人能发动卡的话，ygopro 自己发动第一个，一直走到问第二个；
  比较程序看 Lean 的这个效果是必发的，就先在 ygopro 的消息里找那次发动，不拿它回答后面的问题（`Run.asks_later`）。
* 核成兽的障壁没有用例：核成兽的钢核还没有收录。

残局 571～580 的 178 条打法里 103 条两边一致走完，75 条 Lean 不允许的那一步 ygopro 也不允许；990 局随机对局（每个新用例 5 局）里 990 局两边一致走完。
新的记录有 425 条：406 条是旋风、雷破、误爆、活死人的呼声、废品防御者在 ygopro 里有更多的发动时点；11 条是攻击宣言时对方的怪兽有增减，ygopro 问要不要重新选择攻击对象；4 条是手卡的疾行机人 出局画片，Lean 这边先放弃了，ygopro 在同一个时点的后面还列出来；3 条是两边问的先后不同；1 条是双方手卡都有科技属 狼人，Lean 让回合玩家先决定。都是已知的差别。
* 范围里有手卡的诱发效果在 ygopro 里和诱发即时效果一起问（`core.new_ochain_h`，`CHAIN_HAND_TRIGGER`）：先问完场上、墓地的诱发效果，再在同一个
  `SELECT_CHAIN` 里列出手卡的诱发效果和能连锁的卡，每条连锁每个玩家只能用一个。Lean 这边先一张一张地放弃（`State.afterPend`），所以放弃时比较程序不马上回答，
  等到 Lean 这边也没有别的要发动的时候才回答「不发动」（`decline_hand`）。ygopro 已经处理完连锁、问的是处理时又诱发的效果的话（`chain_over`），也等着。
* 表示形式在 Lean 这边是发动时选的（`Pend.lies`），动作写成 `"defense": true`；ygopro 在处理时问 `SELECT_POSITION`，比较程序那时才回答（`answer_position`）。
  只能攻击表示的卡（脚本里是 `POS_FACEUP_ATTACK`）选了守备表示的打法，核对 ygopro 不问、直接攻击表示特殊召唤（`puzzle577_rules#1`、`puzzle579_rules#1`）。
* 森之番人 绿狒狒的范围是手卡和墓地。被破坏的那一张自己不诱发，已经在墓地里的另一张可以：差分测试发现模型原来只比较卡名，两张都诱发，已经改正
  （`Happening.earlier`，`puzzle575_rules` 的用例）。
* 恐龙摔跤手·塞内加尔摔跤腕龙和星尘小龙的时点没有用例：别的「恐龙摔跤手」怪兽和星尘龙还没有收录。

残局 561～570 的 185 条打法里 92 条两边一致走完，83 条 Lean 不允许的那一步 ygopro 也不允许，10 条是 Lean 不允许放弃必发的效果；1025 局随机对局（每个新用例 5 局）里 1025 局两边一致走完。
新的记录有 152 条：139 条是旋风、雷破、误爆、月之书在 ygopro 里有更多的发动时点；11 条是空牙团的几个可以不发动的效果，Lean 这边放弃了一个，ygopro 还把它列在选项里，直到这一问答完；2 条是两边问的先后不同（回合玩家没有能发动的卡时直接问对方）。都是已知的差别。
* 看破坏、离场的效果在 ygopro 里看的是 `EVENT_DESTROYED`、`EVENT_BATTLE_DESTROYED` 和 `EVENT_TO_GRAVE`。一次 `Duel.Destroy` 破坏的那些卡只引发一个事件，所以黑洞破坏两只怪兽，补给部队只抽 1 张（`puzzle564_rules` 的用例）。
* 看召唤的脚本都排除了这只怪兽自己（`not eg:IsContains(e:GetHandler())` 或者 `eg:GetFirst()~=e:GetHandler()`），只有看对方召唤的自然蚂蚁颚、自然守护者不需要；和它同时离场的怪兽被破坏时，它已经不在场上了，也不诱发。
* 逆火看怪兽离场前的控制者和表示形式（`IsPreviousControler`、`IsPreviousPosition`），「送去自己的墓地」另外看 `IsControler`：里侧表示的火山先生被破坏、用心变拿来的怪兽被破坏而送去对方的墓地时，逆火都不诱发（`puzzle564_rules` 的用例）。
* DDD 疾风王 亚历山大的时点没有用例：别的「DD」怪兽还没有收录。

残局 551～560 的 135 条打法里 80 条两边一致走完，50 条 Lean 不允许的那一步 ygopro 也不允许，5 条是 Lean 不允许放弃必发的效果；775 局随机对局（每个新用例 5 局）里 775 局两边一致走完。
新的记录有 102 条：97 条是旋风、电子召唤爆破器、活死人的呼声、野生的咆哮、僵尸拦路贼、垃圾睡眠这些卡在 ygopro 里有更多的发动时点；2 条是对方的怪兽数目变了时 ygopro 会重新问攻击谁；2 条是两边问的先后不同（回合玩家没有能发动的卡时直接问对方，必发效果自动组成连锁之后先问回合玩家）；1 条是 ygopro 自动发动必发效果，Lean 这边的用例想放弃它（不合法）。都是已知的差别。
* 场上的魔法陷阱卡的诱发效果在 ygopro 里是 `EFFECT_TYPE_FIELD` 加 `EFFECT_TYPE_TRIGGER_F`（必须发动）或者 `EFFECT_TYPE_TRIGGER_O`（可以不发动）。条件在事件发生时看一次，发动时不再看；
  没有 `EFFECT_FLAG_DELAY` 的可以选的效果会错过时点：活死人的呼声连锁昼夜的大火灾时，生还的宝札不能发动，不死式冥界炮照样发动（`puzzle552_rules` 的用例）。
* 同时诱发时必须发动的先上连锁，回合玩家的在前面（`puzzle551_foe_rules`、`puzzle552_foe_rules`）；伤害步骤里只有必须发动的能诱发（`puzzle556_rules`、`puzzle557_rules`、`puzzle558_rules`）。
* 盖放的永续陷阱在自己的时点发动时，core 的 `add_chain` 同样会问要不要同时用它的效果；没有在时点上的话 ygopro 只能发动那张卡（`puzzle551_rules`、`puzzle556_cannon_rules`、`puzzle560_rules` 的用例）。
* 冥界的宝札数的是解放的卡（`GetMaterial`），特洛伊木马当作 2 只解放也只是 1 张（`puzzle555_tribute_rules` 的用例）；一点着地看这次特殊召唤的是不是只有 1 只，灵摆召唤 2 只不诱发（`puzzle555_pendulum_rules`）；
  垃圾睡眠看 `IsSummonPlayer`，是谁进行的召唤，不是召唤到谁的场上（`puzzle560_side_rules`）。
* 魔偶甜点圆舞的时点没有用例：「魔偶甜点」怪兽还没有收录。

残局 541～550 的 152 条打法里 88 条两边一致走完，64 条 Lean 不允许的那一步 ygopro 也不允许；860 局随机对局（每个新用例 5 局）里 860 局两边一致走完。
新的记录有 370 条：365 条是旋风、月之书和这一轮的零式魔导粉碎机、神星波动、女武神的契约书、火遁封印式这些卡在 ygopro 里有更多的发动时点；4 条是攻击对象离场或者对方的怪兽数目变了时 ygopro 会重新问攻击谁；1 条是回合玩家没有能发动的卡时 ygopro 直接问对方。都是已知的差别。
* 场上的魔法陷阱卡自己的效果在 ygopro 里是 `EFFECT_TYPE_IGNITION` 或者 `EFFECT_TYPE_QUICK_O`，范围是 `LOCATION_SZONE`、`LOCATION_FZONE`；Lean 的动作是 `Action.activateField`。
  处理时这张卡已经不在场上的话，core 的 `solve_chain` 不处理效果（`CHAIN_CONTINUOUS_CARD`）：连锁旋风的用例是 `puzzle541_gone_rules`、`puzzle549_rules`。
* 盖放的永续陷阱发动时，core 的 `add_chain` 会问要不要同时用它的效果（94 号提示），选了的话这一环还是卡的发动（`EFFECT_TYPE_ACTIVATE`）。这条规则是差分测试发现模型里没有，才补上的（`State.setWith`）；
  用例是 `puzzle542_set_rules`（盗贼的七道具无效它）、`puzzle546_set_rules`、`puzzle548_set_rules`、`puzzle549_set_rules`、`puzzle550_set_rules`。
* 王宫的通告让永续陷阱的效果无效，还能发动、照样付代价；人造人-念力震慑者是 `EFFECT_CANNOT_TRIGGER`，不能发动（`puzzle542_foe_rules`、`puzzle550_rules` 的用例）。
* 「1 回合 1 次」的 `SetCountLimit(1)` 按卡算，`SetCountLimit(1,id)` 按卡名算（`puzzle542_once_rules` 的用例）；长眠不醒的噩梦的 `EFFECT_COUNT_CODE_CHAIN` 也按卡名算：
  同一连锁上发动过的话，另一张也不行（`puzzle550_rules` 的用例）。
* 处理时要不要再看条件，看脚本的 `operation`：神之居城-瓦尔哈拉、金刚真力再看一次，物体显形不看（`puzzle543_still_rules` 的用例）。

残局 531～540 的 124 条打法里 71 条两边一致走完，53 条 Lean 不允许的那一步 ygopro 也不允许；720 局随机对局（每个新用例 5 局）里 720 局两边一致走完。
新的记录有 301 条，都是月之书、旋风、强制脱出装置、D.D.乌鸦、失落在 ygopro 里有更多的发动时点。
* 把自己特殊召唤的效果在 ygopro 里是 `EFFECT_TYPE_IGNITION`，范围是 `LOCATION_HAND`、`LOCATION_GRAVE`；Lean 的动作是 `Action.rise`。处理时看 `c:IsRelateToEffect(e)`：
  对手连锁D.D.乌鸦、失落把墓地的这张卡除外的话不特殊召唤，另外的处理照样进行（`puzzle539_gone_rules` 的用例）。
* 发动被天罚无效时，手卡的卡破坏；墓地的卡不能破坏（core 的 `card::is_destructable`），留在墓地。次数已经用掉（`puzzle537_negate_rules` 的用例）。
* 「从场上离开的场合除外」是 `EFFECT_LEAVE_FIELD_REDIRECT`，复位条件 `RESETS_REDIRECT` 里有变成里侧表示：僵尸带菌者被月之书变成里侧表示以后再解放，就送去墓地
  （`puzzle537_leave_rules` 的用例）。
* 「把……回到手卡，那样做的话这张卡特殊召唤」要对象真的回到手卡：对手连锁旋风把它破坏的话，魔力猎犬留在原来的地方（`puzzle536_rules` 的用例）。
  亚马逊灵术师的怪兽区要不要空着看 `Duel.GetMZoneCount(tp,tc)`：对象离场之后空出来的格子也算（`puzzle535_room_rules` 的用例）。
* 代价的卡不够的时候 ygopro 不给这个选项，或者问的张数比 Lean 动作写的多，两种都算「两边都不允许」（`puzzle531_rules`、`puzzle540_rules` 的用例）。

残局 521～530 的 133 条打法里 88 条两边一致走完，45 条 Lean 不允许的那一步 ygopro 也不允许；765 局随机对局（每个新用例 5 局）里 765 局两边一致走完。
比较程序从这一轮起也比较怪兽现在的等级（查询标志 `QUERY_LEVEL`），所有的用例都比较；以前的用例重新跑，记录逐条相同。
新的记录有 119 条，都是月之书、时间推移、觉星师 莱斯贝尔特在 ygopro 里有更多的发动时点。
* 等级的变化在 ygopro 里有两种：「上升、下降」是 `EFFECT_UPDATE_LEVEL`，「变成」是 `EFFECT_CHANGE_LEVEL`，后者把之前的上升、下降清掉（core 的 `card::get_level`）；
  结果最少是 1 星。超量怪兽、连接怪兽没有等级，两边都记成 0。
* 复位条件是 `RESETS_STANDARD` 的变化在离场、变成里侧表示的时候消失（`puzzle524_rules` 的用例：连锁月之书）；自己的效果给自己的变化多一个 `RESET_DISABLE`，
  效果被无效的时候也消失（复制植物 `c66457407.lua`、发条士兵 `c12299841.lua`；`puzzle522_rules`、`puzzle523_rules` 的用例：禁忌的圣杯）。
* 下降潮流（`c26099457.lua`）宣言等级是 `Duel.AnnounceLevel`，对应消息 `MSG_ANNOUNCE_NUMBER`：选项里没有对象现在的等级，Lean 里宣言现在的等级同样不合法
  （`puzzle525_spell_rules` 的用例）。
* 超重力网的「4 星以上的怪兽不能攻击」看现在的等级：攻击宣言以后对手把攻击怪兽变成 4 星的话，攻击停止（`puzzle527_rules` 的用例）。

残局 511～520 的 153 条打法里 77 条两边一致走完，76 条 Lean 不允许的那一步 ygopro 也不允许；865 局随机对局（每个新用例 5 局）里 865 局两边一致走完。
新的记录有 5 条，都是月之书在 ygopro 里有更多的发动时点。以前的用例重新跑，记录逐条相同。
* 召唤规则的特殊召唤的条件（`ProcCond.count`）对应脚本里的 `GetMatchingGroupCount`、`GetFieldGroupCount`：「正好 3 只」是 `==3`（暗黑武装龙 `c65192027.lua`），
  「5 只以上」是 `>=5`（暗黑创世神 `c92719314.lua`）；数怪兽的只数时里侧表示的也算（`GetFieldGroupCount`），按卡名、属性数的时候只算表侧表示的（`IsFaceup`）。
  黑羽-白夜之短剑鸟（`c28190303.lua`）只数表侧表示的怪兽，所以有里侧表示的怪兽也可以特殊召唤（`puzzle516_rules` 的用例）。
* 这样特殊召唤之后的限制（`Proc.oath`）是召唤规则的 `SetOperation` 里注册的 `EFFECT_FLAG_OATH`：召唤之前已经做过的事没有关系
  （`puzzle517_rules`、`puzzle517_oath_rules` 的用例：先特殊召唤电子龙、先同调召唤大地之骑士 盖亚骑士）。
* 「场上其他的卡全部破坏」（`Sweep.others`）：发动时要有另外的卡（`IsExistingMatchingCard(aux.TRUE,…,1,c)`），处理时用 `aux.ExceptThisCard(e)` 去掉自己，
  所以连锁月之书变成里侧守备表示的裁决之龙也不会破坏自己（`puzzle512_sweep_rules` 的用例）。
* 五灵神「从场上离开的话，跳过下次的自己回合的战斗阶段」在这个回合之外，没有写进来。

残局 501～510 的 124 条打法里 70 条两边一致走完，53 条 Lean 不允许的那一步 ygopro 也不允许，1 条 Lean 不允许放弃必发效果、ygopro 自己发动了没有问；720 局随机对局（每个新用例 5 局）
里 720 局两边一致走完。新的记录有 50 条：下面说的一处简化，和自由连锁的卡在 ygopro 里有更多的发动时点。以前的用例重新跑，记录逐条相同。
* 二重怪兽的再度召唤（`Action.again`）对应 `SELECT_IDLECMD` 的「召唤」选项里位置是怪兽区（`LOCATION_MZONE`）的那一项。核心的 `field::summon` 接着发
  `MSG_SUMMONING`、`MSG_SUMMONED`，和通常召唤一样；神之宣告（`c41420027.lua`）无效的话怪兽从场上破坏，通常召唤照样用掉了，
  落穴（`c4206964.lua`）可以在召唤成功时发动（`puzzle501_more_rules` 的用例）。
* 局面里没有再度召唤的二重怪兽，模型记的是「没有效果的通常怪兽」，判断是不是假想的卡时看卡上写的样子（`Monster.orig`）。
  ygopro 的局面里放不了已经再度召唤过的二重怪兽，所以残局都从没有再度召唤的开始。
* 效果都要 `aux.IsDualState`：再度召唤过而且效果没有被无效。所以再度召唤过的二重怪兽中了禁忌的圣杯，起动效果也不能发动（别的怪兽可以发动，只是不处理）。
* 简化：模型里效果被无效之后不再记得它有没有再度召唤过。没有再度召唤的二重怪兽中了禁忌的圣杯，ygopro 的力量解放（`c73567374.lua`）还能对它发动，
  变成再度召唤的状态，但是效果照样是无效的；模型里不能发动（`puzzle502_more_rules` 的用例，随机对局里记作「只有 ygopro 有的选项」）。
* 炎妖蝶 维尔普斯（`c16984449.lua`）和黑兽龙（`c96029574.lua`）特殊召唤之后调用 `EnableDualState`；化合兽 氢素鹰（`c55100740.lua`）不调用，特殊召唤的二重怪兽还没有效果。
* 未来侍（`c90642597.lua`）、宝石骑士·堇青（`c45662855.lua`）的代价是 `SelectMatchingCard` 选墓地的怪兽再 `Remove`；宝石骑士·堇青先看除外那只之后还有没有别的
  「宝石骑士」卡可以选（`puzzle505_rules`、`puzzle505_more_rules` 的用例）。
* 二重电光（`c33846209.lua`）解放的要是表侧表示的 4 星二重怪兽，不管有没有再度召唤过；自己的卡组没有卡的话不能发动（`puzzle507_rules` 的用例）。
* 无赖特急 蝙蝠列车（`c24919805.lua`）的代价要求是主要阶段 1，之后这回合不能进行战斗阶段（`puzzle508_rules` 的用例）。

残局 491～500 的 166 条打法里 106 条两边一致走完，57 条 Lean 不允许的那一步 ygopro 也不允许，3 条 Lean 不允许放弃必发效果、ygopro 自己发动了没有问；940 局随机对局（每个新用例 5 局）
里 940 局两边一致走完。新的记录有 79 条，都是已知的简化：自由连锁的卡在 ygopro 里有更多的发动时点；攻击对象离开场上之后 ygopro 可以重新
选择攻击对象。以前的用例重新跑，记录逐条相同。
* 比较程序改了两处：作为代价去除的超量素材算进持有者的墓地（No.55 隆隆隆巨无霸 `c46871387.lua` 可以选刚去除的素材，`puzzle500_more_rules`）；
  一个对象都不选的发动（`Target.cards []`，喷霞虫、企鹅士兵）和 `Target.graves` 一样，ygopro 至少要选 1 个的话算两边都不允许。
* 「让局面变大」的次数（`Player.effectsLeft`）是模型自己的限制，ygopro 没有。开局给的次数很多，打法和随机对局都没有用完过。
* 创造之代行者 维纳斯（`c64734921.lua`）没有 `SetCountLimit`，只要付得起 500 基本分就能一直发动；`Duel.CheckLPCost` 允许付到正好 0，
  那样就输了（`puzzle494_rules` 和后面的编号）。
* 创世之预言者（`c66337215.lua`）在 `chk==0` 时先看有没有手卡可以丢弃，再看墓地里有没有 7 星以上的怪兽，所以丢弃的那只不能算；真正选对象在丢弃
  之后，这时可以选刚丢弃的那只（`puzzle500_rules` 和后面的编号）。
* 喷霞虫（`c27315304.lua`）的对象是对方场上 1 到 3 张卡，处理时 `IsRelateToEffect` 去掉已经离场的，剩下的一起 `Duel.SendtoHand`
  （`puzzle495_rules` 和后面的编号）。
* 占术姬 弓箭风精（`c31118030.lua`）从卡组和墓地里选，墓地里的仪式魔法卡也可以（`puzzle491_rules` 的用例）。
* 反转效果和月读命、毒根王这样的必发效果没有对象时，ygopro 照样发动（`chk==0` 直接返回 `true`），模型不发动。这是以前就写明的简化，所以用例里
  总是有可以选的对象。

残局 482～490 的 107 条打法里 74 条两边一致走完，33 条 Lean 不允许的那一步 ygopro 也不允许；630 局随机对局（每个新用例 5 局）
里 626 局两边一致走完，另外 4 局停在耳边风风鸟的效果上（ygopro 不许在主要阶段 2 发动它，见下面的第 8 条简化）。新的记录有 557 条，都是已知的简化：自由连锁的卡在 ygopro 里有更多的发动时点；攻击对象离开场上之后 ygopro 可以重新选择
攻击对象。以前的用例重新跑，记录逐条相同。
* 「不受伤害」在 ygopro 里是玩家受到的 `EFFECT_CHANGE_DAMAGE`：值是 0 就什么都不受（土俵间际 `c85636437.lua`、武神器-冲津
  `c23857661.lua`、冥王结界波 `c54693926.lua` 让对方不受）；值是函数的话看是不是效果伤害（绒儿的魔法阵 `c74270067.lua`、死亡袋熊
  `c9637706.lua`）。伤害变成 0 的话 `field::damage` 在改变基本分、诱发「给与伤害时」之前就返回
  （`puzzle482_rules`、`puzzle489_rules` 和后面的编号）。
* 「受到的战斗伤害变成 0」是 `EFFECT_AVOID_BATTLE_DAMAGE`：灵魂障壁（`c53239672.lua`）、羽翼栗子球（`c57116033.lua`）、英豪挑战者 剑盾兵
  （`c52370835.lua`）是玩家受到的；护罩共鸣者（`c89127526.lua`）是那只怪兽的。计算战斗伤害在怪兽被战斗破坏之前，所以打掉对手最后 1 只怪兽的那次
  战斗也没有伤害（`puzzle487_rules` 和后面的编号）。
* 「不能发动」是盖放的卡上的 `EFFECT_CANNOT_TRIGGER`：心镇壶（`c76515293.lua`）、它的复制品（`c40736921.lua`）、炎舞-「玉衡」
  （`c19059929.lua`）、电力军曹（`c43359262.lua`）的到这张卡离场为止，拘束足（`c70124586.lua`）的到这回合结束为止。已经连锁发动的卡照样处理
  （`puzzle483_rules`、`puzzle484_rules`、`puzzle485_rules` 和后面的编号）。
* 夜摄（`c89882100.lua`）、炎舞-「玉衡」用 `Duel.SetChainLimit` 让作为对象的卡不能连锁，只管下一环：对手先连锁别的卡的话，之后那张卡又能发动
  （`puzzle482_rules` 和后面的编号）；心镇壶的复制品用的是 `aux.FALSE`，双方什么都不能连锁。
* 削命的宝札（`c59750328.lua`）看手卡还差几张时不算它自己（`GetMatchingGroupCount(nil,tp,LOCATION_HAND,0,e:GetHandler())`）。模型原来算上了，
  另外还有 2 张手卡时就不能发动；随机对局发现了这个差异，已经改正（`puzzle490_more_rules` 的一个用例）。

残局 471～481 的 102 条打法里 59 条两边一致走完，43 条 Lean 不允许的那一步 ygopro 也不允许；620 局随机对局（每个新用例 5 局）
全部两边一致走完。新的记录有 530 条，都是已知的简化：自由连锁的卡（强制脱出装置、突进、收缩、禁忌的圣杯）在 ygopro 里有更多的发动时点；
攻击对象离开场上之后 ygopro 可以重新选择攻击对象。以前的用例重新跑，记录逐条相同。
* 「不能发动……」在 ygopro 里是 `EFFECT_CANNOT_ACTIVATE`，限制什么看 `SetValue` 的函数：`re:IsHasType(EFFECT_TYPE_ACTIVATE)` 是魔法·陷阱卡的
  发动（真空鼬鼠 `c93730409.lua`、雪暴公主 `c28348537.lua`、永火兽 `c7264861.lua`），再加上卡的种类就是只限制魔法卡（机械猎犬
  `c22512237.lua`）、速攻魔法（暗黑之侵略者 `c56647086.lua`）；`SetValue(1)` 是所有的效果，诱发效果、手卡的怪兽也不能发动（电气长颈鹿
  `c402568.lua`、幻层守护者 阿玛迪斯 `c88033975.lua`，`puzzle471_rules`～`#6`、`puzzle473_rules`～`#3`）；大寒气（`c40383551.lua`）写的是
  `re:IsActiveType(TYPE_SPELL+TYPE_TRAP)`，墓地里魔法·陷阱卡的效果也不能发动。
* 雪暴公主、躲避龙（`c47013502.lua`）的限制在 `EVENT_SUMMON_SUCCESS` 时马上加上，不是发动的效果：激流葬不能对应召唤成功发动
  （`puzzle474_rules`、`#1`）。召唤被无效、特殊召唤的话没有（`puzzle474_rules#5`、`#6`）。躲避龙的 `EFFECT_CANNOT_DISABLE_SUMMON` 让反冲不能
  发动（`puzzle475_rules`、`#1`）。
* 战斗的时候才有的限制看 `Duel.GetAttacker()`、`Duel.GetAttackTarget()`：之后别的怪兽攻击宣言时就换成那只了，限制马上结束
  （`puzzle472_rules`～`#2`）。
* 魔法族之里（`c68462976.lua`）在 `EVENT_ADJUST` 时记下哪一方不能发动魔法卡，只数表侧表示的魔法师族怪兽（`puzzle478_rules`～`#9`）；魔钟洞
  （`c76375976.lua`）数双方的怪兽，里侧表示的也算，诱发效果看发动的时候的数量（`puzzle477_rules`～`#9`）。
* 自然竹笋（`c20174189.lua`）用 `EFFECT_MATERIAL_CHECK` 记下解放了什么：解放的不是「自然」怪兽、或者一开始就在场上的话没有限制
  （`puzzle480_rules`～`#3`）。
* 「不能对应这个效果的发动」是 `Duel.SetChainLimit`，只管下一环：对手先用 D.D.乌鸦（怪兽的效果）连锁的话，强制脱出装置就能连锁在它的上面
  （`puzzle479_rules`～`#4`）。

残局 461～470（还有残局 349、373、398 里以前没有收集到的 9 条）的 123 条打法里 66 条两边一致走完，57 条 Lean 不允许的
那一步 ygopro 也不允许；715 局随机对局（每个新用例 5 局）全部两边一致走完。新的记录有 44 条，都是已知的简化：自由连锁的卡（旋风、强制脱出装置）在 ygopro 里有更多的发动时点；强制脱出装置正在发动的时候
在 ygopro 里还在场上；攻击对象离开场上之后 ygopro 可以重新选择攻击对象。以前的用例重新跑，记录逐条相同。
* 收集用例的程序（`DiffTest/Cases.lean`）以前只找定理里直接写出来的 `.run`，写在局部函数里的（`let go := fun … => (… .run …)`）没有
  收集到，也就没有和 ygopro 比过。现在展开局部定义之后再找一遍，新找到的接在这条定理的后面，以前的编号不变。
* 「可以把 1 只……怪兽解放作上级召唤」的条件都是 `c:IsLevelAbove(7) and minc<=1`，再数满足条件的怪兽：里侧表示的自己的怪兽也能解放
  （`puzzle461_rules`、`puzzle462_rules#1`、`puzzle462_more_rules#9`）。堕天使 迪赛尔（`c55690251.lua`）除了 `EFFECT_SUMMON_PROC` 还有
  `EFFECT_SET_PROC`，能盖放（`puzzle462_more_rules#1`）；其余的怪兽不能（`puzzle461_rules#4`、`puzzle462_more_rules`）。邪心英雄 恶刃魔
  （`c58554959.lua`）要对方场上有怪兽（`puzzle461_rules#7`、`#8`）；堕天使 杰拉特（`c40921744.lua`）数墓地暗属性怪兽的卡名
  （`puzzle462_more_rules#2`、`#3`）。
* 上级召唤力（`c38589847.lua`）是场上的 `EFFECT_SUMMON_PROC` 和 `EFFECT_SET_PROC`：对象 7 星以上，解放 5 星以上（`puzzle462_rules`～`#3`）。
  光神机-轰龙在场上有上级召唤力时有三种方法，ygopro 用 `SELECT_OPTION` 问用哪一种：选项 1 是平时的上级召唤，其余的是各张卡的描述
  （`卡号 * 16 + n`）。Lean 把用的方法作为 `way` 一起输出，比较程序按卡号选（`puzzle462_rules#4`～`#7`）。
* 鲛颚人（`c50532786.lua`）的 `EFFECT_TRIBUTE_LIMIT`：水属性以外的怪兽不能解放（`puzzle470_rules`）。
* 看解放了什么的效果（`EFFECT_MATERIAL_CHECK`）：战甲机人 铠电合（`c73333463.lua`）把场上的魔法·陷阱卡全部除外，黑项链的 500 伤害不诱发
  （`puzzle463_rules`～`#3`）；虎龙（`c10097168.lua`）只能选对方魔法与陷阱区盖放的卡，场地区的不行（`puzzle463_more_rules`～`#4`）；
  次世代军队（`c93211836.lua`，`#5`～`#7`）；冰帝 美比乌斯（`c4929256.lua`）不看解放了什么，自己的卡、场地区的卡都能选（`#8`）。
* 邪帝 盖乌斯（`c9748752.lua`）：对象是里侧表示的暗属性怪兽、这张卡自己都给与 1000 伤害，光属性怪兽、陷阱卡没有伤害，对象不在场上了的话
  什么都没有（`puzzle464_rules`～`#4`）。
* 解放怪兽的起动效果（`Duel.CheckReleaseGroup`）：里侧表示的也能解放（`puzzle467_rules`、`puzzle467_more_rules`），写着「表侧表示」的守墓的
  末裔、次世代博士不行（`puzzle467_rules#4`、`puzzle468_rules#3`）；守墓的重炮手不能解放同名卡（`puzzle467_rules#1`、`#2`），投人的巨魔不能解放
  衍生物（`puzzle467_more_rules#3`），异虫王可以解放自己（`puzzle468_rules#4`）。
* 解放指定的怪兽的特殊召唤（`EFFECT_SPSUMMON_PROC`）：真红眼暗龙（`c96561011.lua`）可以解放里侧表示的真红眼黑龙（`puzzle466_rules`）；
  双子太阳 赫利俄斯（`c80887952.lua`）也能照常上级召唤（`puzzle469_rules`）。

残局 451～460 的 86 条打法里 39 条两边一致走完，47 条 Lean 不允许的那一步 ygopro 也不允许；530 局随机对局（每个用例 5 局）全部
两边一致走完。新的记录有 40 条，都是已知的简化：自由连锁的卡（强制脱出装置、超重力网、地磅计量、六武众之理、即神佛）在 ygopro 里有更多的
发动时点；盖放的「海」正在发动的时候 ygopro 能把它送去墓地发动深渊激流，模型里正在发动的卡不在场上。以前的残局重新跑，记录逐条相同。
* 代价里的「送去墓地」（`Card.IsAbleToGraveAsCost`、`REASON_COST`）不是解放：「从场上送去墓地时」的三眼怪诱发（`puzzle451_more_rules#3`），
  羔羊衍生物不能送去墓地（`puzzle452_more_rules#6`）；精神操作得到控制权的怪兽不能解放，但是能送去墓地（黑龙之雏 `puzzle460_send_rules`，
  加农炮兵 `#2`）。
  要表侧表示的有六武众之理、马骨的对价、大气圈外射击、链·射击手、超热血球儿、
  盟军·次世代冷冻兵（`puzzle452_rules#3`、`puzzle452_more_rules#5`、`puzzle455_rules#6`、`puzzle459_rules#3`、`puzzle460_rules#3`；卡池里没有
  水属性的「次世代」怪兽，冷冻兵只测了不能发动的局面 `puzzle459_rules#5`，彼岸的沉溺也一样没有「彼岸」怪兽，没有测到）；
  继承之力、六武众的影忍术里侧表示的也行（`puzzle451_rules`、`puzzle452_more_rules`）。
* 继承之力（`c98792570.lua`）：上升的是原本的攻击力（`GetTextAttack`），还要有另 1 只表侧表示的怪兽（`puzzle451_rules#1`、`#2`）。
* 六武众之理（`c27178262.lua`）：发动时墓地里就要有对象（`chk==0`），只有要送去墓地的那只的话不能发动（`puzzle452_rules`）；送去墓地之后可以选它
  （`puzzle452_line`）；对手墓地的也行（`puzzle452_rules#2`）。
* 非常食（`c53046408.lua`）送去墓地 1 张以上，回复的数值在发动时定下来（`puzzle453_rules`～`#3`）；平行龙卷（`c83102080.lua`）送去墓地之后场上还要
  有别的卡可以选（`puzzle453_rules#4`～`#6`）；魔法花盆（`c1073952.lua`）要表侧表示的永续陷阱卡（`puzzle454_rules`～`#3`）；深渊激流
  （`c97697447.lua`）要自己场上表侧表示的「海」（`puzzle455_rules`～`#4`）。
* 陷阱吞噬者（`c13821299.lua`）：把对方场上 1 张表侧表示的陷阱卡送去墓地（`REASON_SPSUMMON`），活死人的呼声的怪兽跟着破坏
  （`puzzle457_rules`～`#5`）。
* 作为效果送去墓地不是破坏：永火守护者也送去墓地（`puzzle451_rules#3`、`puzzle458_rules`）。暗黑终结龙（`c88643579.lua`）结算时自己不在场上了的话
  对方的怪兽留在场上（`puzzle451_rules#5`）；No.50 黑玉米号（`c51735257.lua`）要那只怪兽去了墓地才给与伤害，灵摆怪兽去额外卡组就没有
  （`puzzle458_rules#1`），攻击宣言过的话不能发动（`puzzle458_rules#5`）；荷鲁斯之黑炎龙 LV6 不受黑翼射击影响（`puzzle460_more_rules#1`）。
* 地磅计量（`c39103226.lua`）：由对方选送去墓地的怪兽（`g:Select(1-tp,…)`、`REASON_RULE`），模型里对方选的是留下的 1 只，比较程序换成其余的
  （`puzzle456_rules#1`、`#4`）；结算时只剩 1 只的话不问（`puzzle456_rules#3`）。
* 比较程序加了两处：作为代价送去墓地的魔法·陷阱卡按编号对照；Lean 不允许的动作一张都没有选、而 ygopro 至少要 1 张的话，算 ygopro 也不允许
  （非常食，`puzzle453_rules#2`）。

残局 444～450 的 57 条打法里 34 条两边一致走完，23 条 Lean 不允许的那一步 ygopro 也不允许；355 局随机对局（每个用例 5 局）全部
两边一致走完。新的记录有 113 条，都是已知的简化：禁忌的圣杯、强制脱出装置、手札断杀、二者一两损、公墓炸弹在 ygopro 里有更多的发动时点。
以前的残局重新跑，记录逐条相同。
* 强制转移（`c31036355.lua`）、虏获装置（`c15305240.lua`）：结算时先由发动的一方、再由对手各选 1 只（两次 `Duel.SelectMatchingCard`），再
  `Duel.SwapControl`。发动和结算时双方都要有能变更控制权、离开之后自己的怪兽区放得下 1 只的怪兽（`puzzle444_rules#2`、`#3`；虏获装置不看对方放不放得下）；
  里侧表示的怪兽也能选（`puzzle444_rules#1`）。强制转移换过来的怪兽这回合不能改变表示形式（`puzzle444_rules#4`），虏获装置的可以（`puzzle446_line`）；
  虏获装置自己的要是表侧表示的通常怪兽（`TYPE_NORMAL`，`puzzle446_rules#1`、`#3`、`#4`）。
* 替身石人（`c13532663.lua`）：必发，对方没有怪兽也发动，什么都不做（`puzzle445_rules`）。对方选，不取对象。被战斗破坏的话
  （`STATUS_BATTLE_DESTROYED`）不问也不交换（`puzzle445_rules#5`），破坏不了的话照样交换（`puzzle445_rules#3`、`#4`）。
* 怪兽的效果在连锁上被禁忌的圣杯无效的话，结算时 ygopro 不问选哪张卡（`puzzle445_rules#1`、`puzzle445_negated_rules#2`）；模型原来会停下来问，
  见下面的第 13 条。
* 暗黑界的取引（`c74117290.lua`）：双方各抽 1 张，之后发动的一方、对手依次选 1 张手卡丢弃（`REASON_EFFECT+REASON_DISCARD`），双方的卡组都要有卡才能发动
  （`puzzle447_more_rules`、`#1`）；对手的卡算被对方的效果丢弃（伊比诱发，`puzzle447_rules#1`），自己的不算。结算时抽不到卡的玩家在 ygopro 里输掉决斗
  （下面的简化），残局里没有这样的打法。
* 手札断杀（`c74519184.lua`）：双方的手卡（不算这张卡）和卡组都要有 2 张以上（`puzzle448_rules#1`、`#2`）；回合玩家先选，对手发动也一样
  （`puzzle448_rules#4`）；`Duel.SendtoGrave(g1,REASON_EFFECT)`，不是丢弃，暗黑界的刺客 卡其、伊比不诱发（`puzzle448_rules`、`puzzle448_line`）。
* 礼物卡（`c56119752.lua`）：对手有手卡、能抽 5 张才能发动，1 回合只能发动 1 张（`puzzle449_rules#1`～`#3`）。武器库盗贼（`c55348096.lua`）只要对手的
  卡组有卡就能发动（`puzzle449_rules#6`、`#7`），选哪张由对手决定，只能选装备魔法卡（`puzzle449_rules#4`、`#5`）。
* 黑蝎盗掘团（`c40933924.lua`）、电气金鱼（`c18407024.lua`）：给与对方战斗伤害时的必发效果，电气金鱼要是直接攻击；对方没有可以选的卡的话什么都不做
  （`puzzle450_rules#2`、`#4`）。二者一两损（`c92219931.lua`）要双方的卡组都有卡（`Duel.IsPlayerCanDiscardDeck`，`puzzle450_rules#5`）。
* 比较程序改了三处：Lean 导出每一环由谁选卡（`chooser`），和 ygopro 的 `SELECT_CARD` 问的玩家对照；选了空的（抽不到卡，什么都不丢弃）而 ygopro 没有问的话，
  直接往下走；Lean 不允许的动作选的手卡张数和 ygopro 要的不一样的话，算 ygopro 也不允许。

残局 432～443 的 79 条打法里 47 条两边一致走完，32 条 Lean 不允许的那一步 ygopro 也不允许；515 局随机对局（每个用例 5 局）全部
两边一致走完。新的记录有 127 条，都是已知的简化：月之书、六芒星之咒缚、强制脱出装置、TG1-EM1、超量逆转在 ygopro 里有更多的发动时点；残局 432 里
连接怪兽选的那一格在 ygopro 里被别的怪兽占着（模型不记不是连接怪兽的怪兽在第几格）。以前的残局用新的规则重新跑，记录逐条相同。
* 交换控制权（`Duel.SwapControl`，`field::swap_control`）：发动时两只都要能变更控制权，而且各自离开之后对方放得下
  （`Duel.GetMZoneCount(tp,c,tp,LOCATION_REASON_CONTROL)>0`）；怪兽区满了也可以交换（`puzzle437_rules`）。结算时要么两只都换，要么都不换
  （`State.swapMonsters`）：对手连锁强制脱出装置让其中一只离场的话什么都不处理（`puzzle432_rules#5`）。
* 结算时要不要再看条件，每张卡不一样：强制切断（`c75153328.lua`）、TG1-EM1（`c76641981.lua`）、薰风的疾风 莉兹（`c36331074.lua`）、王座侵略者
  （`c3056267.lua`）只看 `IsRelateToEffect(e)`，被月之书变成里侧表示的怪兽照样交换（`puzzle432_rules#4`、`puzzle435_rules#4`、`puzzle437_rules#2`）；
  念力跳跃者（`c52430902.lua`）还要两只都是表侧表示（`puzzle436_rules#5`）。
* 念力跳跃者换过的 2 只怪兽有 `EFFECT_CANNOT_CHANGE_POSITION`，这回合不能改变表示形式（`puzzle436_rules#1`）。
* 对调英雄（`c30426226.lua`）结算时再看一次条件，数量不同了就什么都不处理（`puzzle438_rules#4`）。
* 所有者的刻印（`c9720537.lua`）用 `EFFECT_REMOVE_BRAINWASHING` 去掉 `Duel.GetControl` 的效果；灵使的 `EFFECT_SET_CONTROL` 条件还成立，所以
  地灵使 奥丝在场上的话，它得到的怪兽还是自己的（`puzzle439_rules#3`）。
* 剑斗调教（`c9780364.lua`）发动时要对方场上有表侧表示的怪兽，有表侧表示的「剑斗兽」怪兽才问选哪个效果（`puzzle440_rules#3`）。同调控制
  （`c88289295.lua`）看自己场上有没有同调怪兽时不看表示形式，里侧表示的也算（`puzzle441_rules`）。
* 攻击停止（`STATUS_ATTACK_CANCELED`）：在伤害步骤之前，连锁的某一环结算完之后，攻击的怪兽换了控制者、离场或者不能攻击了（`is_capable_attack`：
  不是攻击表示、有 `EFFECT_CANNOT_ATTACK`）的话，core 停止这次攻击，之后恢复了也不再继续。换走又换回来的喷气猎鹰不再攻击
  （`puzzle433_stop_rules`）；停止了的攻击，次元幽闭（`c70342110.lua`）、炸裂装甲（`c56120475.lua`）什么也不做（`puzzle433_stop_rules#1`、
  `puzzle433_stop_more_rules`、`#1`）；魔法筒（`c62279055.lua`）看 `Duel.NegateAttack()` 能不能成功，攻击的怪兽换给了对手也照样给与伤害，变成了里侧
  表示就不给（`puzzle433_stop_rules#2`、`puzzle433_stop_more_rules#3`）；毒蝎的陷阱（`c212652.lua`）只看那只怪兽还在不在
  （`puzzle433_stop_more_rules#2`）。模型以前不停止攻击（写交换控制权时对照 core 的代码找到的），
  现在用 `State.stopAttack` 做同样的事，下面的第 7 条也一起改正了。
  和平使者只是「不能攻击宣言」（`EFFECT_CANNOT_ATTACK_ANNOUNCE`），不停止已经宣言的攻击。
* 比较程序加了三处：交换控制权有两个对象（双方各一只，ygopro 一只一只地问，先问哪一只每张卡不一样）和两个格子（`Duel.SwapControl` 对发动的一方
  问两次 `SELECT_PLACE`）；把手卡放回卡组最下面的代价；开局时由对方控制的怪兽加上 `EFFECT_SET_CONTROL`，不然 ygopro 会马上还给持有者。

残局 419～431 的 87 条打法里 56 条两边一致走完，31 条 Lean 不允许的那一步 ygopro 也不允许；565 局随机对局（每个用例 5 局）全部
两边一致走完。新的记录有 86 条，都是已知的简化：对手的月之书、旋风在 ygopro 里有更多的发动时点；残局 422 里旋风还可以以正在发动的旋风、强夺
为对象（模型里正在发动的卡不在场上，见下面的简化）。比较程序没有改：ygopro 结算时问放到哪一格（`SELECT_PLACE`），还是按 Lean 动作里的那一格
回答。以前的残局用新的规则重新跑，记录逐条相同。
* 「只要这张卡在场上」的控制权：灵使（`c37970940.lua`）给得到的怪兽加上 `EFFECT_SET_CONTROL`，条件是灵使还以它为对象
  （`c:IsHasCardTarget(h)`）；强夺（`c45986603.lua`）是装备效果。core 每次 `adjust` 都用 `card::refresh_control_status` 重新算控制者，
  没有这样的效果的话就是持有者。模型在每个动作之后做同样的事（`State.adjust`、`State.regrip`）：灵使被解放、被月之书变成里侧表示，巨大树熊
  回到对手场上（`puzzle419_rules#1`、`#2`）；强夺被旋风破坏、装备怪兽变成里侧表示，青眼白龙回去（`puzzle422_rules#1`、`#2`）；
  暗灵使 达克被战斗破坏，血腥魔兽人回到自己场上，还可以攻击（`puzzle431_line`）。
* `Duel.GetControl` 得到的怪兽变成里侧表示也不回去（外界异物得到的青眼白龙，`puzzle421_rules#2`）。
* 结算时要不要再看条件，每张卡不一样：自然飞蝇（`c11390349.lua`）再检查 `tc:IsFaceup() and tc:IsDefense(0)`，爬虫妖蛇
  （`c42303365.lua`）再检查攻击力 0，对手连锁月之书的话得不到（`puzzle427_rules#3`、`puzzle428_rules#4`）；太字节（`c32003338.lua`）、
  巨眼（`c80117527.lua`）只看 `tc:IsRelateToEffect(e)`，变成了里侧守备表示的舍利军贯、青眼白龙照样得到
  （`puzzle426_rules#4`、`puzzle425_rules#7`）；异次元的案内人（`c52702748.lua`）变成里侧表示的话留在自己场上（`puzzle430_rules#1`）。
* 自己的怪兽区满了：灵使、外界异物的反转效果照样选对象（`IsAbleToChangeControler` 不看空格子），得到的怪兽放不下，用 `REASON_RULE` 破坏
  （`puzzle419_rules#4`、`puzzle421_rules#3`）；强夺、紫炎的间者（`IsControlerCanBeChanged`）不能发动（`puzzle422_rules#6`、
  `puzzle424_rules#5`）；凭依的血魂（`c52860176.lua`）要解放自己之后的空格子放得下全部的怪兽（`puzzle429_rules#3`、`#4`）。

残局 404～418 的 96 条打法里 72 条两边一致走完，21 条 Lean 不允许的那一步 ygopro 也不允许，3 条是 Lean 不允许放弃必发的
诱发效果（ygopro 自己发动，不问）；630 局随机对局（每个用例 5 局）全部两边一致走完，没有新的记录。以前的残局用新的规则重新跑，
记录逐条相同。模型的伤害步骤按 ygopro 的顺序重新安排了（`Rules.lean` 的 `State.strike`、`State.fall`、`State.concludes`），改掉了两个简化：
* `EVENT_BATTLED`（伤害计算后）时，要被战斗破坏的怪兽带着 `STATUS_BATTLE_DESTROYED` 留在场上，反转效果、「给与对方战斗伤害时」的效果
  也在这时处理，处理完了才送去墓地。模型以前先战斗破坏、再处理这些效果。残局 141 的选择因此不一样：古代鲨 超巨齿鲨的效果发动时
  杂技猴还在场上，青眼白龙是对手的第 1 只（`puzzle141_line`；以前杂技猴先离场，写成第 0 只；比较程序找的是 Lean 一侧那个位置上的卡，两边都是青眼白龙，
  所以没有发现）；ygopro 不提供要被战斗破坏的杂技猴作为对象，模型也选不到（`puzzle141_rules#2`、`State.unaimable`）。电磁蚊、沙尘之恶灵被攻击翻开
  的话，效果破坏的怪兽先进墓地，它们自己后进（`puzzle161_rules#1`、`puzzle326_rules`）。
* 战斗里的诱发效果每次战斗都诱发，没有「每回合只诱发一次」了：守备表示的假面魔道士一回合被攻击 2 次，两边都抽 2 张
  （`puzzle417_rules#4`）。
* 伤害步骤开始时（`EVENT_BATTLE_START`）：核灭虫（`c36629203.lua`）要 `tc:IsFaceup() and tc:IsAttribute(ATTRIBUTE_LIGHT)`，里侧守备表示的
  光辉深渊不诱发（`puzzle404_rules#3`、`#4`）；攻击、被攻击都可以（`puzzle404_rules#2`）。空风之精（`c38562933.lua`）用
  `d:IsDefenseBelow(c:GetAttack())` 比较现在的数值，攻击宣言时的突进算进去（`puzzle406_line`、`puzzle406_rules#3`）。
  剃刀蜥蜴（`c18372968.lua`）要自己场上有别的表侧表示的爬虫类族怪兽，结算时再检查一次（`puzzle407_rules#1`、`#2`）。
  电气金毛鼹（`c32548609.lua`）是选发的（`EFFECT_TYPE_TRIGGER_O`，`puzzle408_rules`）。
* 伤害计算后：异次元的战士（`c37043180.lua`）、D.D.暗杀者（`c70074904.lua`）除外攻击怪兽和攻击对象里 `IsRelateToBattle` 的
  （`puzzle409_rules#1`、`#3`，`puzzle410_rules#2`、`#3`），D.D.暗杀者自己要有 `STATUS_BATTLE_DESTROYED`；圣导骑士 伊什扎克
  （`c57902462.lua`）看对方的怪兽有没有，被它除外的巨大老鼠不诱发（`puzzle411_rules#3`、`#4`）。先被巴西利斯克破坏的军队龙是被效果破坏的，
  「被战斗破坏送去墓地时」不诱发（`puzzle412_rules`、`#1`）。棉花糖（`c31305911.lua`）用 `GetBattlePosition()` 看被攻击时是不是里侧表示，
  攻击它的血腥魔兽人受到 1000 伤害（`puzzle408_rules#1`、`#2`）。
* 伤害步骤结束时（`EVENT_DAMAGE_STEP_END`）：龙骨鬼（`c57281778.lua`）、袋鼠冠军（`c95789089.lua`）用 `aux.dsercon`
  （`c:IsRelateToBattle() or c:IsStatus(STATUS_BATTLE_DESTROYED)`），自己被战斗破坏了也诱发，在墓地里发动：被黑魔术师战斗破坏的龙骨鬼
  破坏黑魔术师（`puzzle416_rules#4`），被青眼白龙战斗破坏的袋鼠冠军让它变成守备表示（`puzzle418_rules`）；对方的怪兽已经被战斗破坏的话
  不诱发（`puzzle416_rules#2`）。亚马逊贤者（`c53162898.lua`）只看自己 `IsRelateToBattle()`，被战斗破坏的话不诱发（`puzzle415_rules#4`）。
  千根针（`c33977496.lua`）比较 `Duel.GetAttacker():GetAttack()<e:GetHandler():GetDefense()`，相等的话不诱发（`puzzle414_rules`、`#1`）。
没有放进残局的不同：亚马逊贤者的 `target` 在 `chk==0` 时直接返回真，对方没有魔法·陷阱卡的时候 ygopro 也发动，模型里不发动。

残局 390～403 的 78 条打法里 45 条两边一致走完，29 条 Lean 不允许的那一步 ygopro 也不允许，4 条是 Lean 不允许放弃必发的
诱发效果（ygopro 自己发动，不问）；530 局随机对局（每个用例 5 局）全部两边一致走完，没有新的记录。模型没有要改的地方。
* 「作为同调素材送去墓地的场合」在脚本里是 `EVENT_BE_MATERIAL`，`r==REASON_SYNCHRO`（连接素材 `REASON_LINK`，上级召唤
  `REASON_SUMMON`）；ygopro 在召唤成功之后才发出这个事件（`MSG_SUMMONED`、`MSG_SPSUMMONED` 之后，`operations.cpp`），所以召唤被
  无效的话没有（`puzzle390_rules`、`puzzle402_rules`），上级盖放也没有。大日立方体（`c41431329.lua`）、鲜花同调士
  （`c19642774.lua`）没有 `EFFECT_FLAG_DELAY`，也不会因为召唤错过时点。
* 高超同调士（`c40348946.lua`）把攻击力加在 `GetReasonCard()`（召唤的怪兽）上，注册的是自己的效果：那只怪兽的效果无效了也还在
  （`puzzle392_rules`）。结束阶段除外的部分在建模的回合之外。
* 进化虫·圣诱蛇（`c88095331.lua`）、念力王牌机师（`c84453939.lua`）是 `EVENT_RELEASE`，看 `IsPreviousLocation`：作为加农炮兵的代价
  解放也诱发，给与伤害的连锁处理完再发动（`puzzle403_rules`）。
* 骷髅骑士（`c15653824.lua`）是必发的（`EFFECT_TYPE_TRIGGER_F`），结算时用 `Duel.GetFirstMatchingCard` 自己取第一张，只问表示形式。
  ygopro 不等任何回答就走到这里，而 Lean 这边还没有发动：比较程序现在等 Lean 这边发动、选卡之后再回答
  （`compare.py` 的 `first_match`）。

残局 374～389 的 113 条打法里 96 条两边一致走完，17 条 Lean 不允许的那一步 ygopro 也不允许；725 局随机对局（每个用例 5 局）
全部两边一致走完。比较程序和模型都没有要改的地方（写残局的时候改了模型一处：水物语-浦岛 `c28325165.lua` 的「对方」是发动这张卡的
玩家的对方，用在对方的怪兽上时自己的突进、雷击照样有效果，`puzzle387_rules`）。28 张卡在 ygopro 里都是 `EFFECT_IMMUNE_EFFECT`：
* 每个效果适用之前都看 `card::is_affect_by_effect`（`effect::is_immuned`）：`SetValue` 的函数看那个效果是什么卡的
  （`te:IsActiveType`）、是哪一方的（`te:GetOwnerPlayer`）、是不是自己的（`te:GetOwner() ~= e:GetOwner()`）（`Immune.stops`）。
* 突进加的攻击力也是加的时候看一次：先用突进再用禁忌的圣枪（`c27243130.lua`），700 还在（`puzzle374_rules`）；装备魔法和场地
  魔法的加减一直在看，圣枪之后就没有了。
* 怒怒怒机器人（`c19700943.lua`）的条件是 `Duel.GetAttacker()` 是它自己：宣言攻击之前没有，伤害步骤结束以后也没有
  （`puzzle375_rules`）。
* 白骨夫人（`c40991587.lua`）按卡名排除自己，双方场上的都管；在墓地当作「白骨」（`aux.EnableChangeCode`，`puzzle379_rules`）。
* 暴君的威压（`c4638410.lua`）看的是原本的持有者（`c:GetOwner()`）：心变得到的怪兽没有（`puzzle381_rules`）。
新出现的 117 条记录都是 ygopro 在模型没有的时点问要不要发动速攻魔法和陷阱卡：突进、旋风、禁忌的圣枪、强制脱出装置、黑魔导幻像。

残局 363～373 的 84 条打法里 83 条两边一致走完，1 条 Lean 不允许的那一步 ygopro 也不允许；530 局随机对局（每个用例 5 局）
全部两边一致走完。比较程序没有要改的地方，模型改了一处：
* **怪兽给自己的持续上升先算**：真六武众-阴鬼（`c2511717.lua`）用半封变成一半之后再有别的「六武众」怪兽，ygopro 里还是 100，模型原来
  加上了 1500。`card::get_atk_def` 按 `effect_sort_id`（`effect.cpp`）排序，怪兽原来就有的、给自己的持续效果
  （`effect::is_initial_single`）排在最前面，「攻击力变成……」在它们之后算（`State.upIds`、`puzzle367_rules`）。
50 张卡在 ygopro 里：
* 条件写在 `SetCondition` 里的，条件重新满足时 `effect::is_available` 给它一个新的编号，排到「攻击力变成……」的后面，照样加上（魔轰神
  乌尔史特斯 `c73040500.lua`）；写在 `SetValue`、`SetTarget` 里的编号不变，不加（一族的团结 `c86780027.lua`、水之合唱
  `c95132338.lua`、电池人-单二型 `c19733961.lua`；`Flux.fixed`、`puzzle365_rules`、`puzzle372_rules`）。
* 小丑王（`c72992744.lua`）只数魔法与陷阱区，场地区域不数；里侧表示的怪兽也算「别的怪兽」（`puzzle368_rules`）。
* 光角幻兔（`c25795273.lua`）影响双方，超量怪兽按阶级算；强者的苦痛（`c44947065.lua`）只看等级（`puzzle364_rules`）。
* 携手魔人（`c94535485.lua`）加的是原本的守备力，不看别的上升（`puzzle370_rules`）。
新出现的 3 条记录都是 ygopro 在模型没有的时点问要不要发动半封。

残局 313～318 的 46 条打法里 26 条两边一致走完，19 条 Lean 不允许的那一步 ygopro 也不允许，1 条 Lean 不允许放弃光子翼龙的
必发效果、ygopro 自己发动了没有问（`puzzle316_rules#1`）；290 局随机对局（每个用例 5 局）全部两边一致走完。比较程序没有改：这些
效果都不取对象。19 张卡在 ygopro 里：
* 最终战争、朱罗纪冲击、扰乱三角飓风！！、黑·爆·裂·破·魔·导、死之合唱、漏电（`c18591904.lua`、`c5479217.lua`、
  `c8251996.lua` 等）：`target` 里 `chk==0` 要求场上（对方场上）除了这张卡以外至少有 1 张卡，结算时用
  `aux.ExceptThisCard(e)` 重新找一遍、一起 `Duel.Destroy`。发动条件只在发动时看（`SetCondition`）：扰乱·绿在发动之后被月之书
  盖放也一样破坏（`puzzle313_rules#4`），超量爆发的手甲射手也是（`puzzle313_line`）。朱罗纪冲击的 `IsAttackAbove(2500)`
  看现在的攻击力：侏罗纪世界加上 300 就可以（`puzzle314_line`），暗之咒缚下降 700 就不行（`puzzle314_rules#2`），
  发动之后侏罗纪世界被旋风破坏没有关系（`#4`）。
* 超量爆发（`c30600344.lua`）：条件是表侧表示的 `IsRankAbove(6)`，只有超量怪兽有阶级，7 星的黑魔术师不算
  （`puzzle313_rules`）；破坏对方场上 `IsFacedown` 的卡，怪兽、魔法陷阱卡都算（`#2`）。
* 武装解除（`c20727787.lua`）：`IsType(TYPE_EQUIP)` 没有看是不是表侧表示，盖放的猛兽之齿也破坏（`puzzle315_rules#6`）。
  邪气退散、魔力净化（`c13626450.lua`、`c1669772.lua`）只破坏表侧表示的永续陷阱卡、永续魔法卡：盖放的超重力网留下
  （`puzzle315_rules#5`），装备魔法、场地魔法、盖放的和平使者不算（`#1`）。
* 狮鹫的羽毛扫（`c34370473.lua`）：`Duel.Destroy` 返回的张数 × 500（`puzzle315_rules#7`），盖放的它自己不算，只有它自己的话
  不能发动（`#8`）。
* 局部性飓风（`c64697431.lua`）：双方盖放的魔法·陷阱卡回到手卡，表侧表示的留下（`puzzle315_rules#4`），没有别的盖放的卡
  的话不能发动（`#2`、`#3`）。宝石骑士·紫晶（`c71616908.lua`）从场上送去墓地就诱发，解放、被破坏都一样（`puzzle318_rules`、`#1`）。
* 光子翼龙、电子化女主角、基冈提斯、宝石骑士·紫晶都是必发效果（`EFFECT_TYPE_TRIGGER_F`），`target` 里 `chk==0` 直接返回
  `true`：范围里没有卡时 ygopro 也发动，什么也不做；模型里这时不诱发（和食人虫一样），结果一样。电子化女主角的条件是
  `SUMMON_TYPE_ADVANCE`，死者苏生特殊召唤的话不诱发（`puzzle316_rules#3`）；它的 `IsType(TYPE_SPELL)` 也算上灵摆区的卡
  （`GetType` 在灵摆区是 `TYPE_PENDULUM+TYPE_SPELL`），闪光之骑士被破坏，表侧表示加入额外卡组（`#2`）。
  光子翼龙破坏的盖放的食人虫没有翻开，反转效果不发动（`puzzle316_rules`）。基冈提斯的条件是 `REASON_BATTLE`，被炸裂装甲破坏的话不诱发
  （`puzzle317_rules#3`）。
* 抹杀之圣刻印、解放埋伏爆发（`c11975962.lua`、`c38777931.lua`）：代价只能解放「圣刻」（`0x69`）、「霍普」（`0x107f`）怪兽
  （`puzzle318_rules#6`、`#7`）。宝石骑士·光棱晶（`c93379652.lua`）的代价是把手卡的「宝石骑士」卡送去墓地
  （`SendtoGrave`，不是丢弃），对象要表侧表示（`#2`～`#4`）。
* 第一次跑时有 4 个用例摆不出来（两边都没有错）：自己场上有和平使者的话，ygopro 在准备阶段先问要不要支付 100 基本分。
  残局改用同样是永续魔法的除虫网之后都能比较。
新出现的 53 条记录都是已知的简化：ygopro 在模型没有的时点也问要不要发动自由连锁的卡（月之书 40 条、超重力网 10 条、旋风 3 条）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 11816 局结果不变（730 条记录逐条相同）。

残局 319～324 的 48 条打法里 24 条两边一致走完，24 条 Lean 不允许的那一步 ygopro 也不允许；300 局随机对局（每个用例 5 局）全部
两边一致走完。比较程序只改了一处：不用素材的特殊召唤（`Effect.fromExtra`）也用 `Target.fusion` 写选法，素材是空的话
ygopro 不问素材。23 张卡在 ygopro 里：
* 简易融合、简素融合（`c1845204.lua`、`c63854005.lua`）：`IsCanBeSpecialSummoned(e,SUMMON_TYPE_FUSION,tp,false,false)`，当作融合召唤，
  最后 `CompleteProcedure`，所以那只怪兽进墓地之后可以用死者苏生特殊召唤，这时是新的一只，可以攻击（`puzzle319_rules#5`）。
  简素融合多一个 `not c:IsType(TYPE_EFFECT)`（`#6`、`#7`）。
* 「不能攻击」是给那只怪兽登记 `EFFECT_CANNOT_ATTACK`，重置条件是 `RESETS_STANDARD`：离场、变成里侧表示就没有了。沉默的死者
  （`c42534368.lua`）特殊召唤的青眼白龙被月之书盖放、再用太阳之书翻开就能攻击（`puzzle320_line`）。
* 电子革命（`c18597560.lua`）：`aux.IsMaterialListSetCard(c,0x1093)`，写着「电子龙」为素材的融合怪兽才行（`puzzle321_rules#4`）；
  召唤方法是 0，不当作融合召唤；`EFFECT_CANNOT_DIRECT_ATTACK`：电子双生龙攻击 2 次都只能攻击怪兽（`#0`～`#2`）。
* 限定解除（`c65450690.lua`）：`IsCanBeSpecialSummoned(e,0,tp,false,true)`，不看有没有正规召唤过；没有 `CompleteProcedure`，之后进
  墓地的混沌战士不能用死者苏生特殊召唤（`puzzle322_rules#2`）。
* 牲祭人偶（`c2903036.lua`）：`IsSummonableCard()`，能通常召唤的 7 星怪兽（`puzzle319_rules#9`）。钢铁呼唤（`c64662453.lua`）：
  `EFFECT_DISABLE`、`EFFECT_DISABLE_EFFECT`，效果无效的加农炮兵照样能解放怪兽发动效果，但没有伤害（`puzzle320_rules#6`）。
* 铠龙-武装龙-（`c75220074.lua`）的条件是 `aux.bdocon`（战斗破坏对方怪兽，自己还在场上）；小翼龙要被效果破坏送去墓地
  （`puzzle323_rules`、`#2`）。
* 滑流召唤（`c94484482.lua`）在通常召唤、反转召唤、特殊召唤成功时都能发动。模型在效果的特殊召唤之后不打开召唤成功的窗口
  （下面的简化），所以炎王的急袭特殊召唤火翼飞马时 ygopro 问对手要不要发动滑流召唤，模型不问。
新出现的 9 条记录（2 种）都是已知的简化：上面这一种 8 条（`puzzle324_line`、`puzzle324_wins`、`puzzle324_lp1651`），伤害计算时 ygopro 也问
要不要发动电子革命 1 条（`puzzle321_line`）。
「结束阶段破坏」「结束阶段回到手卡」在这个模型算的一个回合之后，没有写。

残局 310～312 的 29 条打法里 15 条两边一致走完，14 条 Lean 不允许的那一步 ygopro 也不允许；175 局随机对局（每个用例 5 局）
全部两边一致走完。比较程序加了一种对象：以墓地的几张卡为对象（Lean 的 `Target.graves`，写成双方墓地的编号 `"mine"`、
`"opp"`），按卡名在 ygopro 给的墓地的卡里一张一张找；只是顺序不同的选法和 `Target.cards` 一样直接记为「两边都不允许」，
一张也不选的话看 ygopro 是不是至少要选 1 张。六张卡在 ygopro 里：
* 魂之解放、魔弹-舞动之针（`c5758500.lua`、`c66149377.lua`）：对象是双方墓地能除外的卡（`IsAbleToRemove`），
  `SelectTarget(…,1,5,nil)`、`SelectTarget(…,1,3,nil)`；结算时把还在的（`IsRelateToEffect`）一起除外。一次选双方墓地的卡、
  魔法和怪兽一起选、正好 5 张都一样（`puzzle310_rules`、`#1`、`#6`），一张也不选、选 6 张都不行（`#2`、`#5`）。
  魔弹-舞动之针的条件是自己场上有表侧表示的「魔弹」（`0x108`）怪兽，没有的话两边都不能发动（`puzzle312_rules#5`）；收录的
  卡里还没有「魔弹」怪兽，能发动的情况只有 Lean 一侧的定理（`dancingNeedle_banishes`，假想的卡，不比较）。
* 掘墓的食尸鬼（`c82542267.lua`）：对方墓地的 1～2 只怪兽。自己墓地的怪兽、第 3 只怪兽、对方墓地的魔法都选不了
  （`puzzle310_rules#4`、`#7`、`#8`），对方墓地没有怪兽的话 `SELECT_IDLECMD` 里没有它（`#9`）。对手连锁活死人的呼声把其中一只
  特殊召唤的话，只除外剩下的（`#10`）。它结算之后才去墓地，所以之后的魂之解放可以选它（`puzzle310_line`）。
* 夜尽巫师（`c36107810.lua`）：`EVENT_SPSUMMON_SUCCESS` 的选发效果，没有 `EFFECT_FLAG_DELAY`：活死人的呼声在连锁 2
  特殊召唤它的话错过时点（`puzzle311_rules#6`），通常召唤不诱发（`#5`），对方墓地没有卡的话不能发动（`#3`）。
* 正义盟军 周期解读虫（`c8233522.lua`）：从手卡丢弃自己（代价）的诱发即时效果，对方墓地的 1～2 只光属性怪兽。暗属性怪兽、
  没有光属性怪兽的墓地都不行（`puzzle312_rules`、`#2`）；对手也能用它连锁死者苏生，对象被除外的话死者苏生什么也不做
  （`#3`），对象是别的卡的话照样特殊召唤（`#4`）。
* 失落（`c24623598.lua`）：对方墓地 1 张卡，和 D.D.乌鸦一样的 `Effect.banishGrave`（`puzzle311_rules#7`、`#8`）。
新的 26 条记录里 24 条是 ygopro 在模型没有的时点也问要不要发动自由连锁的卡（活死人的呼声 17 条、正义盟军 周期解读虫 7 条），
2 条是对方怪兽数变化之后的重新攻击（`puzzle312_wins`、`puzzle312_lp901`）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 11612 局结果不变（704 条记录逐条相同）。

残局 307～309 的 27 条打法里 13 条两边一致走完，13 条 Lean 不允许的那一步 ygopro 也不允许，1 条 Lean 不允许放弃
白衣忍者的必发效果、ygopro 自己发动了没有问（`puzzle309_rules#2`）；165 局随机对局（每个用例 5 局）全部两边一致走完。
比较程序没有改：表示形式、种类的条件只影响能选哪些对象。六张卡在 ygopro 里：
* 盾碎、白衣忍者（`c30683373.lua`、`c1571945.lua`）：对象是双方场上守备表示的怪兽（`IsDefensePos`，里侧守备表示的也算），
  结算时再看一次（`tc:IsDefensePos()`）。攻击表示的怪兽、反转召唤之后攻击表示的白衣忍者自己都选不了（`puzzle307_rules`、
  `puzzle309_rules`、`#1`），里侧守备表示的、自己的守备表示怪兽都能选（`puzzle307_rules#6`、`#7`）。对手连锁重力解除把
  迷宫壁变成攻击表示的话盾碎不破坏（`#8`），连锁月之书把它变成里侧守备表示的话照样破坏（`#10`）。白衣忍者的 `target`
  里 `chk==0` 直接返回 `true`：场上没有守备表示的怪兽时 ygopro 也发动，没有对象，什么也不做；模型里这时不发动
  （`puzzle309_rules#3`，和食人虫一样），结果一样。有守备表示的怪兽的话是必发效果，Lean 不允许放弃（`#2`）。
* 电子化体操员（`c76763417.lua`）：`SetCountLimit(1)` 的起动效果，代价是丢弃 1 张手卡（`Duel.DiscardHand`），对象是
  对手场上表侧攻击表示的怪兽（`IsPosition(POS_FACEUP_ATTACK)`），结算时再看一次。守备表示的、自己的怪兽选不了
  （`puzzle307_rules#1`、`#2`），丢弃宝贝龙破坏青眼白龙（`#3`），同一回合不能再发动（`#4`），没有手卡不能发动（`#5`）；
  对手连锁重力解除把青眼白龙变成守备表示的话不破坏（`#9`）。
* 银河风暴（`c80887714.lua`）：对象是表侧表示、没有超量素材（`GetOverlayCount()==0`）的超量怪兽；融合体驱除装置、
  仪式降临封印之书（`c72150572.lua`、`c9145181.lua`）：表侧表示的融合怪兽、仪式怪兽。三张结算时都只再看一次是不是
  表侧表示（`IsFaceup`），模型的 `MonsterFilter.stillOk` 也一样。种类不对的、里侧表示的、有超量素材的都不给发动
  （`puzzle308_rules`～`#3`、`puzzle309_rules#4`、`#5`），自己的融合怪兽也能选（`puzzle308_rules#4`）；对手连锁月之书把
  对象变成里侧守备表示的话不破坏（`#5`、`#6`）。
* 第一次跑时 `puzzle309_rules#4` 有一条「Lean 不允许、ygopro 允许」：残局 309 守备表示的那只原来是通常怪兽的混沌战士，
  它在卡片数据里没有密码，比较程序按卡名（`card_codes`）摆成了仪式怪兽的混沌战士（5405694），ygopro 那边场上其实是两只
  仪式怪兽。残局改用同样攻 3000 / 守 2500 的通常怪兽青眼白龙之后，这条记录没有了。
新的记录都是已知的简化：37 条里 34 条是 ygopro 在模型没有的时点也问要不要发动自由连锁的卡（重力解除 22 条、月之书 7 条、融合体驱除装置 3 条、
银河风暴 2 条），3 条是攻击对象离场或对方怪兽数变化之后的重新攻击（`puzzle308_line`、`puzzle308_wins`、`puzzle309_line`）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 11420 局结果不变（667 条记录逐条相同）。

残局 304～306 的 23 条打法里 10 条两边一致走完，13 条 Lean 不允许的那一步 ygopro 也不允许；145 局随机对局（每个用例 5 局）
全部两边一致走完。比较程序没有改（只改了以除外的怪兽为对象那里的注释）。五张卡在 ygopro 里：
* 救援光、牙龙转生、混沌之种（`c2362787.lua`、`c5325424.lua`、`c76766706.lua`）：对象是除外的表侧表示（`c:IsFaceup()`）的
  自己的光属性怪兽、龙族怪兽、光属性或暗属性的战士族怪兽，加入手卡（`IsAbleToHand`）。属性、种族不对的 ygopro 都不给发动
  （`puzzle304_rules`、`#1`、`puzzle305_rules`），墓地的、对手除外的怪兽也选不了（`puzzle304_rules#4`、`#5`）。救援光的代价是
  支付 800 基本分（`Duel.CheckLPCost`、`Duel.PayLPCost`，`puzzle304_rules#2`）。牙龙转生结算时再看一次是不是龙族
  （`tc:IsRace(RACE_DRAGON)`），模型里除外的怪兽的种族不会变，没有区别。两张一起连锁选同一只的话，后发动先结算的牙龙转生
  把它加入手卡，救援光的对象已经离开除外状态（`IsRelateToEffect` 不成立），什么也不做（`puzzle304_rules#6`）。
  混沌之种的条件是自己怪兽区有表侧表示的光属性和暗属性怪兽（`cfilter` 看 `IsFaceup`），里侧表示的、对手场上的暗属性怪兽
  都不算（`puzzle305_rules#1`～`#3`）；`EFFECT_COUNT_CODE_OATH` 是 1 回合只能发动 1 张（`puzzle305_rules#4`）。
* 紧急物体显形、超越天翔（`c43633088.lua`、`c93918159.lua`）：对象在墓地或除外状态（`LOCATION_GRAVE+LOCATION_REMOVED`；
  `IsFaceupEx`：墓地的都算，除外的要表侧表示），紧急物体显形只选自己的 5 星以下的念动力族（`IsLevelBelow(5)`），超越天翔
  选双方的恐龙族，都 `POS_FACEUP` 特殊召唤到自己场上（`SpecialSummon(tc,0,tp,tp,...)`），选攻击表示。6 星的、对手墓地的、
  种族不对的都不给发动（`puzzle306_rules`～`#3`）；紧急物体显形从墓地特殊召唤（`#4`），超越天翔把对手除外的大盗掠龙特殊召唤
  到自己场上（`#5`），也是 `EFFECT_COUNT_CODE_OATH`。
新的记录只有一种，是已知的简化：战斗步骤里发动盖着的牙龙转生（timing `0x1000000`，`puzzle304_line`，1 条）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 11252 局结果不变（666 条记录逐条相同）。

残局 302～303 的 14 条打法里 7 条两边一致走完，7 条 Lean 不允许的那一步 ygopro 也不允许；90 局随机对局（每个用例 5 局）
全部两边一致走完。比较程序改了一处：以除外的怪兽为对象（Lean 的 `Target.banished`）对应 ygopro 除外状态（`LOCATION_REMOVED`）
里的同一张卡；以除外的怪兽为对象的卡都没有除外卡的代价，所以按发动之前的除外状态找。四张卡在 ygopro 里：
* 奇迹之光临、化石岩之解放、暗次元之解放（`c80551130.lua`、`c26956670.lua`、`c31550470.lua`）：对象是除外的表侧表示
  （`c:IsFaceup()`）的自己的天使族、岩石族、暗属性怪兽，`POS_FACEUP` 特殊召唤，选攻击表示。种族、属性不对的 ygopro 都不给发动
  （`puzzle302_rules`、`#1`、`#2`、`puzzle303_rules#2`），墓地的、对手除外的怪兽也选不了（`puzzle302_rules#3`、`#4`）。
  两张一起连锁发动的话，先结算的化石岩之解放拿走除外状态里排在前面的破坏的石人，奇迹之光临照样特殊召唤女武神
  （`puzzle302_rules#5`；Lean 按 `State.banOut` 改对象的编号）。这张卡离场时那只怪兽破坏：`desop` 只看那只怪兽
  还在怪兽区（`tc:IsLocation(LOCATION_MZONE)`），不像活死人的呼声那样记下离场之前是不是无效（Lean 的 `Bond.always`）。
  奇迹之光临被旋风破坏，女武神也破坏（`puzzle302_rules#6`）；
  暗次元之解放用的是 `Duel.Destroy(tc,REASON_EFFECT,LOCATION_REMOVED)`，黑魔术师破坏并除外（`puzzle303_rules#3`，
  Lean 的 `Bond.banish`）。那只怪兽离场时这张卡破坏的条件是 `tc:IsReason(REASON_DESTROY)`，和活死人的呼声一样。
* 异次元复活（`c9622164.lua`）：代价是丢弃 1 张手卡（`Duel.DiscardHand`，没有别的手卡的话不能发动，`puzzle303_rules#1`），
  对象是除外的表侧表示的自己的怪兽，`POS_FACEUP_ATTACK` 特殊召唤之后装备（`puzzle303_line`、`puzzle303_rules`）；离场时破坏那只怪兽
  也不看理由：被宇宙旋风除外的话青眼白龙也破坏（`puzzle303_rules#4`）。
新的记录只有一种，是已知的简化：战斗步骤里发动盖着的奇迹之光临（timing `0x1000000`，1 条）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 11148 局结果不变（665 条记录逐条相同）。

残局 299～301 的 15 条打法里 11 条两边一致走完，4 条 Lean 不允许的那一步 ygopro 也不允许；105 局随机对局（每个用例 5 局）
全部两边一致走完。比较程序改了一处：过早的埋葬、再融合的装备对象的限制是发动结算时才加上的（`c70828912.lua`、`c74694807.lua`
的 `eqlimit`），`Debug.PreEquip` 装备上之后没有这个限制，ygopro 在摆局面时就按规则破坏了它（过早的埋葬连带破坏了黑魔术师），
三个用例在第 0 步停下来；现在摆局面时给这样的装备魔法加上只能装备那只怪兽的 `EFFECT_EQUIP_LIMIT`（上面「摆局面」）。
这一轮对照脚本区分了和特殊召唤的怪兽连着的卡（Lean 的 `Bond`）：
* 苏生之魂（`c92924317.lua`）：守备表示特殊召唤（`puzzle299_rules#2`）；和活死人的呼声不同，脚本没有在 `EVENT_LEAVE_FIELD_P` 记下离场之前是不是无效，
  所以在王宫的通告下被旋风破坏，青眼白龙也被破坏（`puzzle299_line`、`puzzle299_rules`）；活死人的呼声在王宫的通告下离场的话
  怪兽留在场上（`#1`）。
* 再融合、契约履行（`c74694807.lua`、`c48206762.lua`）：条件是 `c:IsReason(REASON_DESTROY)`，那只怪兽被除外（`Duel.Remove`）；
  再融合只能以正规召唤过的融合怪兽（`GetType()&0x41==0x41`）为对象，契约履行只能以仪式怪兽（`0x81`）为对象，没有这样的对象时
  ygopro 都不给发动（`puzzle300_rules`、`#1`）；再融合被旋风破坏，电子双生龙被除外（`#2`）。
* 过早的埋葬（`c70828912.lua`）：也是 `c:IsReason(REASON_DESTROY)`：被宇宙旋风除外的话黑魔术师留在场上（`puzzle300_rules#3`），
  被旋风破坏的话黑魔术师被破坏（`#4`）。模型原来在过早的埋葬以任何方式离场时都破坏那只怪兽（`Basic.lean` 里记为简化），这一轮改正了。
* 正统的血统、天使升降术（`c35539880.lua`、`c98273947.lua`）：攻击表示特殊召唤；怪兽离场的条件只有 `eg:IsContains(tc)`，
  所以那只怪兽回到手卡的话这张卡也被破坏（`puzzle301_rules#2`），活死人的呼声留在场上（`#3`）；正统的血统只能选通常怪兽，
  天使升降术只能选 2 星以下的怪兽（`puzzle301_rules`、`#1`）。
新的记录只有一种，是已知的简化：战斗步骤里发动盖着的正统的血统、天使升降术（timing `0x1000000`，4 条）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 11028 局结果不变（661 条记录逐条相同）。

残局 296～298 的 14 条打法里 10 条两边一致走完，4 条 Lean 不允许的那一步 ygopro 也不允许；800 局随机对局（每个用例 40 局）
全部两边一致走完。比较程序没有改：离场时诱发的效果在 ygopro 里是墓地里这张卡的诱发效果，和怪兽的诱发效果一样按卡名对应
Lean 的 `trigger`。五张装备魔法在 ygopro 里都是 `EVENT_TO_GRAVE`：
* 黑项链、风魔手里剑、魔术咒文书：`EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_F`，条件只有 `IsPreviousLocation(LOCATION_ONFIELD)`：
  装备黑项链的黑魔术师直接攻击之后用旋风破坏黑项链，对手剩 0（`puzzle296_line`）；盖放着被旋风破坏也诱发（`puzzle296_rules`）；
  佐助和黑魔术师同归于尽之后风魔手里剑被规则破坏、送去墓地也诱发，古代的机械士兵再直接攻击（`puzzle297_line`、`puzzle297_rules#2`）；
  魔术咒文书被破坏之后回复到 9000，古之叶才能发动（`puzzle298_line`、`puzzle298_rules#1`、`#2`），8000 的时候 ygopro 不给发动
  （`puzzle298_rules`）。装备对象：风魔手里剑只能装备「忍者」（`IsSetCard(0x2b)`），古代的机械战车只能装备「古代的机械」，
  魔术咒文书只能装备黑魔术师、黑魔术少女：装备不了的 ygopro 都不给选（`puzzle297_rules`、`#1`、`puzzle298_rules#3`）。
* 古代的机械战车：条件多了 `IsReason(REASON_DESTROY)`：盖放着被破坏也诱发，对手剩 7400（`puzzle296_rules#3`）。
* 大日素材：`EFFECT_TYPE_TRIGGER_O` + `EFFECT_FLAG_DELAY`，条件多了 `IsPreviousPosition(POS_FACEUP)`：盖放着被破坏不诱发
  （`puzzle296_rules#2`）。
差分测试找到了模型的一个错误（下面第 12 条）：黑项链的发动被魔法干扰阵无效、破坏之后，模型照样让它的效果诱发，ygopro 不给发动
（`STATUS_ACTIVATE_DISABLED` 的卡 `previous.location` 是 0）：`puzzle296_rules#1` 原来写的是诱发、对手剩 7500，
在 ygopro 里停在 `.trigger 0 none`（随机对局也停了 18 局）。改了之后被无效的卡不诱发，这一条改成对手还是 8000，两边一致。
新的记录有两种，都是已知的简化：装备魔法发动时自己从手卡连锁旋风，ygopro 可以把正在发动的这张卡作为对象（上面
「正在连锁上发动的魔法陷阱卡不在场上」，49 条）；战斗步骤里从手卡发动旋风（timing `0x1000000`，2 条）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 10914 局结果不变（610 条记录逐条相同）。

残局 292～295 的 22 条打法里 9 条两边一致走完，13 条 Lean 不允许的那一步 ygopro 也不允许；1200 局随机对局（每个用例 40 局）
全部两边一致走完。比较程序把 `activateGrave` 翻成 ygopro 在 `SELECT_IDLECMD`、`SELECT_BATTLECMD`、`SELECT_CHAIN` 里提供的墓地的卡
（上面第 2 步）。墓地里有两张同名卡的时候，按 Lean 墓地里的第几张找 ygopro 墓地里同一个卡号的第几张（两边都按送去墓地的顺序）；
原来只按卡号找，`puzzle292_rules` 里这回合送去墓地的那张银河旋风被认成一开始就在墓地的那张，报了「Lean 不允许、ygopro 允许」，
改了之后两边都不允许。开局时就在墓地的卡在 ygopro 里 `GetTurnID()` 是 0，`aux.exccon` 当它不是这回合送去墓地的，
Lean 里这样的卡要是 `Card.old`（JSON 的 `graveOld`，`State.setup` 建的局面都是），不是的话这个用例不比较。
七张卡的墓地效果在 ygopro 里都是 `aux.bfgcost`（先把这张卡除外作为代价）：
* 银河旋风：`SetCountLimit(1,5133471)`，`aux.exccon`，对象是表侧表示的魔法·陷阱卡：墓地的那张破坏和平使者、手卡的那张破坏
  魔法筒，对手剩 0（`puzzle292_line`）；这回合从手卡发动、送去墓地的那张不给发动（`puzzle292_rules`），一开始就在墓地的那张
  可以（`#1`）；盖放的魔法筒 ygopro 不给选为对象（`#2`）；第二次不给发动（`#3`）。
* 马头鬼：起动效果，没有 `aux.exccon`，也没有次数限制，对象是墓地的不死族（`IsRace(RACE_ZOMBIE)`）：解放马头鬼上级召唤之后
  马上把它除外，特殊召唤僵尸男孩，对手剩 0（`puzzle293_line`）；黑魔术师不能作为对象（`puzzle293_rules`），僵尸男孩可以（`#1`）；
  墓地里只有马头鬼自己的时候没有对象（`#2`）；战斗阶段不给发动（`#3`）。
* 疾行机人 竹马高跷：`SetCountLimit(1,17328157)`，`aux.exccon`：结算时从卡组选幻之狮鹫送去墓地（`puzzle294_rules`），
  两张竹马高跷第二次不给发动（`#1`）。疾行再生：`aux.exccon`，没有次数限制，对象是墓地的「疾行机人」怪兽（`IsSetCard(0x2016)`）：
  幻之狮鹫不能作为对象（`#2`），这回合从手卡发动过的那张不给发动（`#3`）；把竹马高跷加入手卡召唤，对手剩 0（`puzzle294_line`）。
* 技能继承：`EFFECT_TYPE_QUICK_O`，条件是 `aux.exccon(e) and Duel.GetTurnPlayer()==tp and aux.dscon(…)`：除外之后连锁上只有
  这一环（`puzzle295_rules`）；对手的青眼白龙 ygopro 不给选为对象（`#1`）；对手在自己的回合用不了墓地里的技能继承（`#2`、`#3`）；
  攻击宣言之后发动，对手剩 0（`puzzle295_line`）。
* 月华香（`thcost`：先 `Duel.Remove` 这张卡，再 `Duel.DiscardHand`）、幻影骑士团 无声靴（墓地效果 `SetCountLimit(1,36426779)`，
  和召唤规则的 `36426778+EFFECT_COUNT_CODE_OATH` 分开数）：卡组里没有能加入手卡的「月光」怪兽、「幻影」魔法·陷阱卡，
  都不给发动（`puzzle295_rules#4`、`#5`）。
新的记录只有一种，是已知的简化：技能继承的墓地效果带 `EFFECT_FLAG_DAMAGE_STEP`，ygopro 在战斗步骤、伤害步骤开始时多出来的时点
（timing `0x1000000`、`0x0`、`0x2000`）也让回合玩家发动，模型没有这些时点（`puzzle295_line` 等 4 个用例，24 条）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 10742 局结果不变（607 条记录逐条相同）。

残局 287～291 的 21 条打法里 8 条两边一致走完，13 条 Lean 不允许的那一步 ygopro 也不允许；1240 局随机对局（每个用例 40 局）
全部两边一致走完。比较程序没有改。五张卡在 ygopro 里的条件（`condition`）都在发动时看场上（Lean：`Card.ifControl`、`Control.holds`）：
* 暗黑灭绝切割：`IsExistingMatchingCard(…IsFaceup() and IsAttribute(ATTRIBUTE_DARK)…,tp,LOCATION_MZONE,0,3,nil)`：召唤碎块人之前
  （`puzzle287_rules`）、把碎块人里侧守备表示盖放之后（`#1`）、暗属性怪兽在对手场上（`#2`）都不给发动；召唤之后除外和平使者，
  三只直接攻击，对手剩 0（`puzzle287_line`），和平使者还在的话黑魔术师不能攻击宣言（`#3`）。
* 精神同调波：`IsFaceup() and IsType(TYPE_SYNCHRO)`，`LOCATION_MZONE,0`：同调召唤废铁死亡恶魔之前（`puzzle288_rules`）、
  自己场上只有青眼白龙（`#1`）、同调怪兽在对手场上（`#2`）都不给发动；同调召唤之后破坏青眼白龙，对手剩 0（`puzzle288_line`）。
* 永火防护罩：`ep~=tp`，`IsPosition(POS_FACEUP_ATTACK) and IsSetCard(0xb)`，`GetFieldGroupCount(tp,LOCATION_HAND,0)==0`，
  `re:IsActiveType(TYPE_MONSTER) or re:IsHasType(EFFECT_TYPE_ACTIVATE)`：连锁魔法筒，对手剩 0（`puzzle289_line`），不连锁的话
  自己剩 6000（`puzzle289_rules`）；永火弓手守备表示（`#1`）、自己有手卡（`#2`）、自己发动的援军（`#3`）都不给发动。
* 吊顶：`GetFieldGroupCount(tp,LOCATION_MZONE,LOCATION_MZONE)>=4`，里侧表示的也数：只有 3 只的时候不给发动（`puzzle290_rules`），
  盖放碎块人之后可以发动，两只里侧表示的留在场上（`#2`），先反转召唤恶魔召唤的话双方都不剩（`#1`）。
* 黄金色的竹光：`IsFaceup() and IsSetCard(0x60) and IsType(TYPE_EQUIP)`，`LOCATION_ONFIELD,0`：没有装备魔法卡（`puzzle291_rules`）、
  折断的竹光盖放着（`#1`）都不给发动；装备之后抽 2 张昼夜的大火灾，对手剩 0（`puzzle291_line`）。
差分测试找到了残局里的一个错误：`puzzle287_rules#1` 原来写成盖放碎块人之后两边各放弃一次再发动，盖放没有响应窗口，
Lean 在第一次放弃就不允许了，没有测到暗黑灭绝切割的条件（比较程序报「Lean 不允许、ygopro 没有可以放弃的问题」）。
去掉这两次放弃之后，Lean 和 ygopro 都在发动这一步不允许（残局 290 写的时候已经按这样改了）。
新的记录只有一种，是已知的简化：吊顶是自由连锁的通常陷阱，ygopro 在攻击宣言之后的战斗步骤时点（`0x1000000`）也让回合玩家发动，
模型没有这个时点（`puzzle290_line` 等 4 个用例，7 条）；`puzzle289_rules#3` 的随机对局里援军的 3 条和残局 283 的记录是同一种。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 10566 局结果不变（606 条记录逐条相同）。

残局 283～286 的 23 条打法里 13 条两边一致走完，10 条 Lean 不允许的那一步 ygopro 也不允许；1240 局随机对局（每个用例 40 局）
全部两边一致走完。比较程序没有改。十一张卡在 ygopro 里都是 `EVENT_CHAINING` 的反击陷阱，条件看连锁上最新的一环（`re`、`rp`/`ep`）
和 `Duel.IsChainNegatable(ev)`，结算时 `Duel.NegateActivation` 之后破坏（Lean：`Trigger.chaining`、`.negateActivation false`）：
* 陷阱干扰阵：`ph>=0x08 and ph<=0x20 and tp~=ep and re:IsActiveType(TYPE_TRAP) and re:IsHasType(EFFECT_TYPE_ACTIVATE)`，
  伤害计算（`0x40`）时不行（Lean：`opp`、`battle`、`notCalc`）：战斗阶段发动的援军被无效，青眼白龙还是 3000（`puzzle283_rules`），
  主要阶段 1 的援军（`#1`）、战斗阶段的速攻魔法突进（`#2`）都不给发动，`puzzle283_line` 在主要阶段 1 发动援军，对手剩 0。
* 王宫的陷落、魔力终了宣告：`rp==1-tp and re:GetActiveType()==TYPE_TRAP+TYPE_CONTINUOUS`（`TYPE_SPELL+TYPE_CONTINUOUS`）：
  活死人的呼声被无效，黑魔术师留在墓地（`#3`），援军（`#4`）不给发动；和平使者被无效（`#5`），昼夜的大火灾（`#6`）不给发动。
* 羽翼之风：场上有表侧表示的元素英雄 羽翼侠（`IsCode(21844576)`，`LOCATION_ONFIELD`），`re:IsHasType(EFFECT_TYPE_ACTIVATE)`：
  羽翼侠里侧表示的话不给发动（`puzzle284_rules`），不连锁的话昼夜的大火灾被无效（`#1`）。反击反击
  （`re:GetHandler():IsType(TYPE_COUNTER)`）不能直接响应昼夜的大火灾（`#2`），连锁羽翼之风的话对手剩 0（`puzzle284_line`）。
* 铠甲破坏：`re:IsActiveType(TYPE_EQUIP)`，哪一方发动都可以：传说之剑被无效，精灵剑士还是 1400（`#3`），昼夜的大火灾不给发动（`#4`）。
* 威风堂堂：`ep~=tp and ph>PHASE_MAIN1 and ph<PHASE_MAIN2 and re:IsActiveType(TYPE_MONSTER)`，伤害计算时也能发动
  （effect.cpp 对 `TYPE_COUNTER` 不检查伤害步骤的标记）：伤害计算时丢弃的栗子球被无效（`puzzle285_line`），不连锁的话对手
  8000（`puzzle285_rules`）。剑斗兽的战车（`IsSetCard(0x1019)`，`re:IsActiveType(TYPE_MONSTER)`）同样，对手剩 6100（`#1`），
  自己场上没有「剑斗兽」怪兽的话不给发动（`#2`）。
* 猛力反击：`IsSetCard(0x1084)`，`ph>PHASE_MAIN1 and ph<PHASE_MAIN2`，`re:IsActiveType(TYPE_MONSTER) or
  re:IsHasType(EFFECT_TYPE_ACTIVATE)`：魔法筒被无效（`puzzle286_line`）；击后脑勺拳手先被破坏的话不给发动（`puzzle286_rules`），
  不发动的话自己剩 3300（`#1`）；主要阶段 1 不给发动（`#2`）；战斗阶段自己的突进也被无效（`#3`）。
* 魔弹-死者连发（`IsSetCard(0x108)`）、地缚波（`IsSetCard(0x1021)`）的怪兽还没有收录，没有残局。
新的记录只有一种，是已知的简化：援军、突进在 ygopro 里还能在攻击宣言之后的战斗步骤（`0x1000000`）、伤害步骤开始时
（`0x2000`）和 `0x0` 的时点发动，模型没有这些时点（`puzzle283_rules` 等，6 种 15 条）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 10388 局结果不变（600 条记录逐条相同）。

残局 279～282 的 21 条打法全部两边一致走完；1160 局随机对局（每个用例 40 局）全部两边一致走完，没有新的记录。比较程序没有改。
五张卡在 ygopro 里都是条件为 `Duel.GetCurrentPhase()==PHASE_DAMAGE_CAL` 的 `EFFECT_UPDATE_ATTACK`（异界空间-A地带还有
`EFFECT_UPDATE_DEFENSE`），Lean 是 `Aura.clash`、`State.clashMods`（伤害计算前的窗口和伤害计算里才算）。双方都没有能发动的卡时，
ygopro 不会在伤害计算前的时点停下来问，所以窗口里的攻击力·守备力没有直接比较（停在窗口里的打法，比如 `puzzle279_rules#1`，
ygopro 那边已经算完了这次战斗，结束时不比较场面）；比较的是战斗之后的场面（基本分和被破坏的怪兽）：走完战斗的打法，
还有每一局随机对局里每次战斗之后：
* 摩天楼、暗黑都市、亚马逊的斗志（`c:GetAttack()<d:GetAttack()`，`0x3008`、`0xc008`、`0x4`；亚马逊的斗志还要
  `Duel.GetAttacker():IsControler(e:GetHandlerPlayer())`）：电光侠 2600 破坏黑魔术师、对手 7900（`puzzle279_rules#2`），
  羽翼侠 2000 攻击黑魔术师、还是被破坏，自己 7500（`#4`）；亚马逊格斗战士先攻击黑魔术师的话同归于尽（`puzzle282_rules#1`）；
  `puzzle279_line`、`puzzle282_line` 的伤害加起来正好是 1900。
* 紫炎的霞城（攻击对象 `d:IsSetCard(0x103d)`）：黑魔术师攻击守备力 2000 的六武众的侍从是 2000 对 2000，都不被破坏
  （`puzzle280_rules#1`），青眼白龙攻击隐退者是 2500、对手 5900（`#2`）。里侧守备表示的侍从 ygopro 在伤害步骤开始时就翻开了，
  Lean 在战斗里才翻开，所以 Lean 的条件里侧的也算（`faceDown := true`）；从这个局面开始的随机对局两边的结果一样（`#3`）。
* 异界空间-A地带（对象范围 `(0,LOCATION_MZONE)`，另一只是自己的「外星」怪兽 `0xc`）：黏土侠的守备力变成 1700，被外星人士兵
  破坏（`puzzle281_line`）；对手的异界空间-A地带不帮自己的外星人士兵，攻击基因狼人的话自己受到 100（`puzzle281_rules#3`）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 10222 局结果不变（600 条记录逐条相同）。

残局 276～278 的 13 条打法全部两边一致走完；760 局随机对局（每个用例 40 局）全部两边一致走完。比较程序没有改：三张卡在
ygopro 里都是 `EVENT_PRE_DAMAGE_CALCULATE` 的陷阱卡，在伤害计算前的时点（`TIMING_DAMAGE_CAL`，`0x4000`）发动，对应 Lean 的
伤害计算时的窗口（回合玩家先）。
* 体力增强剂 超级Z：条件是 `Duel.GetBattleDamage(tp)>=2000`，哪一方的回合都可以，结算时回复 4000：黑魔术师直接攻击的话
  对手先回复、9500（`puzzle276_rules`），精灵剑士 1400 的直接攻击不给发动（`#1`）；自己的元素英雄 羽翼侠攻击青眼白龙的话
  自己发动，基本分 1000 时回复之后是 3000、8000 时是 10000（`#2`、`#3`；Lean：`State.hurtAtLeast` 先加上 4000 再算，
  基本分不够扣也照样算）。黑魔术师攻击精灵剑士只有 1100，三次伤害都不到 2000，两边都不给发动（`puzzle276_line`）。
* 护卫防壁：条件是 `Duel.GetTurnPlayer()~=tp and Duel.GetBattleDamage(tp)>0`，还要 `Duel.IsPlayerCanDraw(tp,1)`，结算时登记
  `EFFECT_AVOID_BATTLE_DAMAGE`（到伤害步骤结束）再抽 1 张：青眼白龙直接攻击，对手 8000 不变、抽了精灵剑士（`puzzle277_rules`）；
  强欲的赠物让对手抽光卡组之后不给发动（`#1`、`puzzle277_line`）；自己的回合（`#2`）、攻击守备表示的黏土侠（`#3`）也不给发动。
* 半反击：条件是攻击对象由自己控制，`target` 里要 `Duel.GetAttacker():IsOnField()`，对象就是 `Duel.GetAttackTarget()`，
  不问玩家（Lean 动作里的对象就是它，比较程序不用另外回答）；结算时上升 `math.ceil(atk/2)`（攻击怪兽的 `GetBaseAttack()`），
  直到回合结束：黑魔术师攻击的话精灵剑士变成 2650，黑魔术师被破坏，自己 7850，之后静止时两边的攻击力都是 2650
  （`puzzle278_rules`）；青眼白龙攻击的话只到 2900（`puzzle278_line`）。被攻击的里侧守备表示的怪兽 ygopro 在这个时点之前
  就翻开了，能以它为对象，模型在伤害计算时才翻开、不能（Basic.lean 的简化）；现在的残局里没有这样的局面。
* 新的记录只有一种，是已知的简化：强欲的赠物是自由连锁的通常陷阱，ygopro 在攻击宣言之后的战斗步骤时点（`TIMING_BATTLE_PHASE`，
  `0x1000000`）也让回合玩家发动，模型里没有这个时点（`puzzle277_rules` 等 4 个用例，8 条）。
全部用例重跑一遍（每个用例 5 局随机对局），以前的 10114 局结果不变（599 条记录逐条相同）。

加上残局 1031～1040 之前：用例 15916 个、打法 13723 条，7983 条一致走完；连同随机对局一共 93303 局，87442 局一致走完。
加上残局 1021～1030 之前：用例 15587 个、打法 13414 条，7755 条一致走完；连同随机对局一共 91349 局，85574 局一致走完。
加上残局 1011～1020 之前：用例 15275 个、打法 13122 条，7579 条一致走完；连同随机对局一共 89497 局，83839 局一致走完。
加上残局 1001～1010 之前：用例 15037 个、打法 12904 条，7442 条一致走完；连同随机对局一共 88089 局，82512 局一致走完。
加上残局 991～1000 之前：用例 14742 个、打法 12629 条，7300 条一致走完；连同随机对局一共 86339 局，80898 局一致走完。
加上残局 981～990 之前：用例 14533 个、打法 12440 条，7148 条一致走完；连同随机对局一共 85105 局，79701 局一致走完。
加上残局 971～980 之前：用例 14279 个、打法 12206 条，7026 条一致走完；连同随机对局一共 83601 局，78309 局一致走完。
加上残局 961～970 之前：用例 14018 个、打法 11965 条，6882 条一致走完；连同随机对局一共 82055 局，76860 局一致走完。
加上残局 951～960 之前：用例 13793 个、打法 11760 条，6756 条一致走完；连同随机对局一共 80725 局，75615 局一致走完。
加上残局 941～950 之前：用例 13598 个、打法 11585 条，6649 条一致走完；连同随机对局一共 79575 局，74533 局一致走完。
加上残局 931～940 之前：用例 13419 个、打法 11426 条，6570 条一致走完；连同随机对局一共 78521 局，73564 局一致走完。
加上残局 921～930 之前：用例 13208 个、打法 11235 条，6472 条一致走完；连同随机对局一共 77275 局，72411 局一致走完。
加上残局 911～920 之前：用例 13006 个、打法 11053 条，6372 条一致走完；连同随机对局一共 76083 局，71308 局一致走完。
加上残局 901～910 之前：用例 12767 个、打法 10834 条，6257 条一致走完；连同随机对局一共 74669 局，70003 局一致走完。
加上残局 891～900 之前：用例 12431 个、打法 10518 条，6113 条一致走完；连同随机对局一共 72673 局，68179 局一致走完。
加上残局 881～890 之前：用例 12069 个、打法 10176 条，5964 条一致走完；连同随机对局一共 70521 局，66224 局一致走完。
加上残局 871～880 之前：用例 11807 个、打法 9934 条，5856 条一致走完；连同随机对局一共 68969 局，64806 局一致走完。
加上残局 861～870 之前：用例 11583 个、打法 9730 条，5755 条一致走完；连同随机对局一共 67645 局，63585 局一致走完。
加上残局 851～860 之前：用例 11299 个、打法 9466 条，5624 条一致走完；连同随机对局一共 65961 局，62035 局一致走完。
加上残局 841～850 之前：用例 11093 个、打法 9280 条，5512 条一致走完；连同随机对局一共 64745 局，60894 局一致走完。
加上残局 831～840 之前：用例 10893 个、打法 9100 条，5407 条一致走完；连同随机对局一共 63565 局，59789 局一致走完。
加上残局 821～830 之前：用例 10666 个、打法 8893 条，5309 条一致走完；连同随机对局一共 62223 局，58556 局一致走完。
加上残局 811～820 之前：用例 10435 个、打法 8682 条，5186 条一致走完；连同随机对局一共 60857 局，57279 局一致走完。
加上残局 801～810 之前：用例 10221 个、打法 8488 条，5067 条一致走完；连同随机对局一共 59593 局，56091 局一致走完。
加上残局 791～800 之前：用例 9987 个、打法 8274 条，4965 条一致走完；连同随机对局一共 58209 局，54819 局一致走完。
加上残局 781～790 之前：用例 9807 个、打法 8114 条，4879 条一致走完；连同随机对局一共 57149 局，53833 局一致走完。
加上残局 771～780 之前：用例 9584 个、打法 7911 条，4748 条一致走完；连同随机对局一共 55831 局，52587 局一致走完。
加上残局 761～770 之前：用例 9398 个、打法 7745 条，4652 条一致走完；连同随机对局一共 54735 局，51561 局一致走完。
加上残局 751～760 之前：用例 9066 个、打法 7433 条，4503 条一致走完；连同随机对局一共 52763 局，49752 局一致走完。
加上残局 741～750 之前：用例 8743 个、打法 7130 条，4362 条一致走完；连同随机对局一共 50845 局，47996 局一致走完。
加上残局 731～740 之前：用例 8407 个、打法 6814 条，4195 条一致走完；连同随机对局一共 48849 局，46149 局一致走完。
加上残局 721～730 之前：用例 8129 个、打法 6556 条，4072 条一致走完；连同随机对局一共 47201 局，44636 局一致走完。
加上残局 711～720 之前：用例 7867 个、打法 6314 条，3973 条一致走完；连同随机对局一共 45649 局，43227 局一致走完。
加上残局 701～710 之前：用例 7506 个、打法 5973 条，3796 条一致走完；连同随机对局一共 43503 局，41245 局一致走完。
加上残局 691～700 之前：用例 7233 个、打法 5720 条，3656 条一致走完；连同随机对局一共 41885 局，39740 局一致走完。
加上残局 681～690 之前：用例 7033 个、打法 5540 条，3568 条一致走完；连同随机对局一共 40705 局，38652 局一致走完。
加上残局 671～680 之前：用例 6852 个、打法 5379 条，3497 条一致走完；连同随机对局一共 39639 局，37676 局一致走完。
加上残局 661～670 之前：用例 6664 个、打法 5211 条，3410 条一致走完；连同随机对局一共 38531 局，36649 局一致走完。
加上残局 651～660 之前：用例 6473 个、打法 5040 条，3318 条一致走完；连同随机对局一共 37405 局，35602 局一致走完。
加上残局 641～650 之前：用例 6333 个、打法 4920 条，3229 条一致走完；连同随机对局一共 36585 局，34813 局一致走完。
加上残局 631～640 之前：用例 6227 个、打法 4834 条，3160 条一致走完；连同随机对局一共 35969 局，34214 局一致走完。
加上残局 621～630 之前：用例 6063 个、打法 4690 条，3073 条一致走完；连同随机对局一共 35005 局，33307 局一致走完。
加上残局 611～620 之前：用例 5924 个、打法 4571 条，3004 条一致走完；连同随机对局一共 34191 局，32543 局一致走完。
加上残局 601～610 之前：用例 5766 个、打法 4433 条，2910 条一致走完；连同随机对局一共 33263 局，31668 局一致走完。
加上残局 591～600 之前：用例 5612 个、打法 4299 条，2811 条一致走完；连同随机对局一共 32359 局，30799 局一致走完。
加上残局 581～590 之前：用例 5467 个、打法 4174 条，2735 条一致走完；连同随机对局一共 31509 局，29998 局一致走完。
加上残局 571～580 之前：用例 5269 个、打法 3996 条，2632 条一致走完；连同随机对局一共 30341 局，28905 局一致走完。
加上残局 561～570 之前：用例 5064 个、打法 3811 条，2540 条一致走完；连同随机对局一共 29131 局，27788 局一致走完。
加上残局 551～560 之前：用例 4909 个、打法 3676 条，2460 条一致走完；连同随机对局一共 28221 局，26933 局一致走完。
加上残局 541～550 之前：用例 4737 个、打法 3524 条，2372 条一致走完；连同随机对局一共 27209 局，25985 局一致走完。
加上残局 531～540 之前：用例 4593 个、打法 3400 条，2301 条一致走完；连同随机对局一共 26365 局，25194 局一致走完。
加上残局 521～530 之前：用例 4440 个、打法 3267 条，2213 条一致走完；连同随机对局一共 25467 局，24341 局一致走完。
加上残局 511～520 之前：用例 4267 个、打法 3114 条，2136 条一致走完；连同随机对局一共 24449 局，23399 局一致走完。
加上残局 501～510 之前：用例 4123 个、打法 2990 条，2066 条一致走完；连同随机对局一共 23605 局，22609 局一致走完。
加上残局 491～500 之前：用例 3935 个、打法 2824 条，1960 条一致走完；连同随机对局一共 22499 局，21563 局一致走完。
加上残局 482～490 之前：用例 3809 个、打法 2717 条，1886 条一致走完；连同随机对局一共 21762 局，20863 局一致走完。
加上残局 471～481 之前：用例 3685 个、打法 2615 条，1827 条一致走完；连同随机对局一共 21040 局，20184 局一致走完。
加上残局 461～470 之前：用例 3542 个、打法 2492 条，1761 条一致走完；连同随机对局一共 20202 局，19403 局一致走完。
加上残局 451～460 之前：用例 3436 个、打法 2406 条，1722 条一致走完；连同随机对局一共 19586 局，18834 局一致走完。
加上残局 444～450 之前：用例 3365 个、打法 2349 条，1688 条一致走完；连同随机对局一共 19174 局，18445 局一致走完。
加上残局 432～443 之前：用例 3262 个、打法 2270 条，1641 条一致走完；连同随机对局一共 18580 局，17883 局一致走完。
加上残局 419～431 之前：用例 3149 个、打法 2183 条，1585 条一致走完；连同随机对局一共 17928 局，17262 局一致走完。
加上残局 404～418 之前：用例 3022 个、打法 2086 条，1513 条一致走完；连同随机对局一共 17196 局，16555 局一致走完。
加上残局 390～403 之前：用例 2916 个、打法 2008 条，1468 条一致走完；连同随机对局一共 16588 局，15980 局一致走完。
加上残局 374～389 之前：用例 2771 个、打法 1895 条，1372 条一致走完；连同随机对局一共 15750 局，15159 局一致走完。
加上残局 363～373 之前：用例 2665 个、打法 1811 条，1289 条一致走完；连同随机对局一共 15136 局，14546 局一致走完。
加上残局 358～362 之前：用例 2591 个、打法 1747 条，1242 条一致走完；连同随机对局一共 14702 局，14129 局一致走完。
加上残局 353～357 之前：用例 2542 个、打法 1708 条，1220 条一致走完；连同随机对局一共 14418 局，13862 局一致走完。
加上残局 337～352 之前：用例 2358 个、打法 1556 条，1120 条一致走完；连同随机对局一共 13346 局，12817 局一致走完。
加上残局 325～336 之前：用例 2213 个、打法 1435 条，1035 条一致走完；连同随机对局一共 12500 局，12013 局一致走完。
加上残局 313～324 之前：用例 2095 个、打法 1341 条，985 条一致走完；连同随机对局一共 11816 局，11373 局一致走完。
加上残局 310～312 之前：用例 2060 个、打法 1312 条，970 条一致走完；连同随机对局一共 11612 局，11183 局一致走完。
加上残局 307～309 之前：用例 2027 个、打法 1285 条，957 条一致走完；连同随机对局一共 11420 局，11005 局一致走完。
加上残局 304～306 之前：用例 1998 个、打法 1262 条，947 条一致走完；连同随机对局一共 11252 局，10850 局一致走完。
加上残局 302～303 之前：用例 1980 个、打法 1248 条，940 条一致走完；连同随机对局一共 11148 局，10753 局一致走完。
加上残局 299～301 之前：用例 1959 个、打法 1233 条，929 条一致走完；连同随机对局一共 11028 局，10637 局一致走完。
加上残局 296～298 之前：用例 1939 个、打法 1219 条，919 条一致走完；连同随机对局一共 10914 局，10527 局一致走完。
加上残局 292～295 之前：用例 1909 个、打法 1197 条，910 条一致走完；连同随机对局一共 10742 局，10368 局一致走完。
加上残局 287～291 之前：用例 1878 个、打法 1176 条，902 条一致走完；连同随机对局一共 10566 局，10205 局一致走完。
加上残局 283～286 之前：用例 1847 个、打法 1153 条，889 条一致走完；连同随机对局一共 10388 局，10037 局一致走完。
加上残局 279～282 之前：用例 1818 个、打法 1132 条，868 条一致走完；连同随机对局一共 10222 局，9871 局一致走完。
加上残局 276～278 之前：用例 1799 个、打法 1119 条，855 条一致走完；连同随机对局一共 10114 局，9763 局一致走完。
加上残局 273～275 之前：用例 1783 个、打法 1109 条，845 条一致走完；连同随机对局一共 10024 局，9673 局一致走完。
加上残局 268～272 之前：用例 1753 个、打法 1089 条，826 条一致走完；连同随机对局一共 9854 局，9504 局一致走完。
加上残局 265～267 之前：用例 1725 个、打法 1067 条，811 条一致走完；连同随机对局一共 9692 局，9349 局一致走完。
加上残局 262～264 之前：用例 1702 个、打法 1050 条，798 条一致走完；连同随机对局一共 9560 局，9221 局一致走完。
加上残局 259～261 之前：用例 1670 个、打法 1024 条，784 条一致走完；连同随机对局一共 9374 局，9047 局一致走完。
加上残局 256～258 之前：用例 1650 个、打法 1010 条，770 条一致走完；连同随机对局一共 9260 局，8933 局一致走完。
加上残局 253～255 之前：用例 1627 个、打法 993 条，753 条一致走完；连同随机对局一共 9128 局，8801 局一致走完。
加上残局 250～252 之前：用例 1610 个、打法 982 条，742 条一致走完；连同随机对局一共 9032 局，8705 局一致走完。
加上残局 247～249 之前：用例 1589 个、打法 967 条，729 条一致走完；连同随机对局一共 8912 局，8587 局一致走完。
加上残局 245～246 之前：用例 1572 个、打法 954 条，716 条一致走完；连同随机对局一共 8814 局，8489 局一致走完。
加上残局 243～244 之前：用例 1551 个、打法 937 条，703 条一致走完；连同随机对局一共 8692 局，8371 局一致走完。
加上残局 241～242 之前：用例 1529 个、打法 919 条，688 条一致走完；连同随机对局一共 8564 局，8246 局一致走完。
加上残局 238～240 之前：用例 1506 个、打法 902 条，678 条一致走完；连同随机对局一共 8432 局，8121 局一致走完。
加上残局 236～237 之前：用例 1488 个、打法 888 条，668 条一致走完；连同随机对局一共 8328 局，8021 局一致走完。
加上残局 234～235 之前：用例 1468 个、打法 872 条，655 条一致走完；连同随机对局一共 8212 局，7908 局一致走完。
加上残局 231～233 之前：用例 1439 个、打法 849 条，644 条一致走完；连同随机对局一共 8044 局，7752 局一致走完。
加上残局 228～230 之前：用例 1415 个、打法 831 条，634 条一致走完；连同随机对局一共 7906 局，7622 局一致走完。
加上残局 225～227 之前：用例 1397 个、打法 819 条，624 条一致走完；连同随机对局一共 7804 局，7522 局一致走完。
加上残局 222～224 之前：用例 1379 个、打法 807 条，616 条一致走完；连同随机对局一共 7702 局，7424 局一致走完。
加上残局 218～221 之前：用例 1344 个、打法 780 条，591 条一致走完；连同随机对局一共 7500 局，7229 局一致走完。
加上残局 215～217 之前：用例 1315 个、打法 761 条，572 条一致走完；连同随机对局一共 7336 局，7065 局一致走完。
加上残局 212～214 之前：用例 1292 个、打法 744 条，562 条一致走完；连同随机对局一共 7204 局，6940 局一致走完。
加上残局 209～211 之前：用例 1271 个、打法 729 条，552 条一致走完；连同随机对局一共 7084 局，6825 局一致走完。
加上残局 206～208 之前：用例 1250 个、打法 716 条，544 条一致走完；连同随机对局一共 6966 局，6712 局一致走完。
加上残局 203～205 之前：用例 1221 个、打法 696 条，534 条一致走完；连同随机对局一共 6801 局，6557 局一致走完。
加上残局 199～202 之前：用例 1193 个、打法 679 条，522 条一致走完；连同随机对局一共 6644 局，6405 局一致走完。
加上残局 192～198 之前：用例 1143 个、打法 648 条，504 条一致走完；连同随机对局一共 6363 局，6138 局一致走完。
加上残局 187～191 之前：用例 1106 个、打法 621 条，495 条一致走完；连同随机对局一共 6151 局，5944 局一致走完。
加上残局 182～186 之前：用例 1069 个、打法 594 条，480 条一致走完；连同随机对局一共 5939 局，5744 局一致走完。
加上残局 178～181 之前：用例 1036 个、打法 569 条，470 条一致走完；连同随机对局一共 5749 局，5569 局一致走完。
加上残局 175～177 之前：用例 1014 个、打法 553 条，455 条一致走完；连同随机对局一共 5623 局，5444 局一致走完。
加上残局 172～174 之前：用例 995 个、打法 540 条，442 条一致走完；连同随机对局一共 5515 局，5336 局一致走完。
加上残局 170～171 之前：用例 985 个、打法 534 条，436 条一致走完；连同随机对局一共 5459 局，5280 局一致走完。
加上残局 167～169 之前：用例 965 个、打法 520 条，422 条一致走完；连同随机对局一共 5345 局，5166 局一致走完。
加上残局 162～166 之前：用例 934 个、打法 499 条，401 条一致走完；连同随机对局一共 5169 局，4990 局一致走完。
加上残局 158～161 之前：用例 909 个、打法 482 条，384 条一致走完；连同随机对局一共 5027 局，4848 局一致走完。
加上残局 155～157 之前：用例 879 个、打法 458 条，360 条一致走完；连同随机对局一共 4853 局，4674 局一致走完。
加上残局 152～154 之前：用例 839 个、打法 424 条，336 条一致走完；连同随机对局一共 4619 局，4450 局一致走完。
加上残局 148～151 之前：用例 808 个、打法 401 条，320 条一致走完；连同随机对局一共 4441 局，4279 局一致走完。
加上残局 144～147 之前：用例 779 个、打法 380 条，303 条一致走完；连同随机对局一共 4275 局，4117 局一致走完。
加上残局 139～143 之前：用例 743 个、打法 356 条，283 条一致走完；连同随机对局一共 4071 局，3917 局一致走完。
加上残局 132～138 之前：用例 701 个、打法 328 条，263 条一致走完；连同随机对局一共 3833 局，3687 局一致走完。
加上残局 127～131 之前：用例 673 个、打法 312 条，254 条一致走完；连同随机对局一共 3677 局，3538 局一致走完。
加上残局 125、126 之前：用例 659 个、打法 304 条，246 条一致走完；连同随机对局一共 3599 局，3460 局一致走完。
加上残局 122～124 之前：用例 642 个、打法 295 条，238 条一致走完；连同随机对局一共 3505 局，3374 局一致走完。
加上残局 119～121 之前：用例 617 个、打法 286 条，229 条一致走完；连同随机对局一共 3371 局，3240 局一致走完。
加上残局 117、118 之前：用例 593 个、打法 282 条，225 条一致走完；连同随机对局一共 3247 局，3116 局一致走完。
加上残局 114～116 之前：用例 579 个、打法 276 条，218 条一致走完；连同随机对局一共 3171 局，3024 局一致走完。
加上残局 111～113 之前：用例 555 个、打法 258 条，201 条一致走完；连同随机对局一共 3033 局，2892 局一致走完。
加上残局 108～110 之前：用例 539 个、打法 248 条，194 条一致走完；连同随机对局一共 2943 局，2805 局一致走完。
加上残局 105～107 之前：用例 507 个、打法 223 条，185 条一致走完；连同随机对局一共 2758 局，2641 局一致走完。
加上残局 102～104 之前：用例 484 个、打法 206 条，175 条一致走完；连同随机对局一共 2626 局，2516 局一致走完。
加上残局 99～101 之前：用例 472 个、打法 200 条，170 条一致走完；连同随机对局一共 2560 局，2451 局一致走完。
加上残局 96～98 之前：用例 463 个、打法 197 条，167 条一致走完；连同随机对局一共 2512 局，2403 局一致走完。
加上残局 93～95 之前：用例 453 个、打法 193 条，163 条一致走完；连同随机对局一共 2458 局，2349 局一致走完。
加上残局 90～92 之前：用例 440 个、打法 186 条，156 条一致走完；连同随机对局一共 2386 局，2277 局一致走完。
加上残局 87～89 之前：用例 427 个、打法 179 条，149 条一致走完；连同随机对局一共 2314 局，2205 局一致走完。
加上残局 84～86 之前：用例 412 个、打法 170 条，140 条一致走完；连同随机对局一共 2230 局，2121 局一致走完。
加上残局 82、83 之前：用例 403 个、打法 165 条，135 条一致走完；连同随机对局一共 2180 局，2071 局一致走完。
加上残局 80、81 之前：用例 393 个、打法 159 条，129 条一致走完；连同随机对局一共 2124 局，2015 局一致走完。
加上残局 78、79 之前：用例 381 个、打法 152 条，122 条一致走完；连同随机对局一共 2057 局，1953 局一致走完。
加上残局 77 之前：用例 372 个、打法 146 条，117 条一致走完；连同随机对局一共 2006 局，1913 局一致走完。
加上残局 75、76 之前：用例 358 个、打法 138 条，109 条一致走完；连同随机对局一共 1928 局，1845 局一致走完。
改正第 5 条之前、加上誓约之前：用例 345 个、打法 131 条，102 条一致走完；连同随机对局一共 1856 局，1783 局一致走完。
改正第 5 条之前：用例 344 个、打法 130 条，101 条一致走完；连同随机对局一共 1850 局，1772 局一致走完。
改正第 1～4 条之前：用例 339 个、打法 128 条，98 条一致走完，7 条停下来；连同随机对局一共 1823 局，1643 局一致走完，112 局停下来。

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

后来发现的：

9. **连锁上以墓地的卡为对象的环，在先结算的环让墓地前面的卡离开之后找不到对象。** 模型里墓地的卡没有编号，
   连锁上记的是对象在墓地里的位置；先结算的环把墓地前面的卡特殊召唤（或者加入手卡）之后，后面的卡往前挪了一格，
   后结算的环按原来的位置找不到对象，什么都不做。ygopro 里每张卡有自己的身份，对象还在墓地里就照样处理，
   规则上也是这样（对象没有离开墓地）。残局 83 的随机对局发现的：先发动真红眼之魂（以真红眼黑龙为对象），
   再连锁银龙的轰咆（以三角魔龙为对象），模型只特殊召唤了三角魔龙。死者苏生被活死人的呼声连锁这样的组合以前就会这样，
   只是残局里没有走到。
   **改正**：连锁结算中离开墓地的卡按顺序记下来（`State.graveOut`），以墓地的卡为对象的环结算时按它换算对象现在的位置，
   对象自己离开了墓地的话失去对象（`graveIdx`、`graveIdx_before`、`graveIdx_after`、`graveIdx_self`）；
   `puzzle83_chain`（两只都特殊召唤）、`puzzle83_same_target`（都以真红眼黑龙为对象的话后结算的真红眼之魂失去对象，
   不会把挪到那个位置的别的卡当成对象）。
10. **活死人的呼声只在它的怪兽被破坏时才一起破坏，没能特殊召唤也留在场上。** 卡的文本：「那只怪兽破坏时这张卡破坏。」
   （「When that monster is destroyed, destroy this card.」）；ygopro 的脚本里是 `tc:IsReason(REASON_DESTROY)`。
   模型原来在怪兽以任何方式离场时都把它送去墓地；对象在结算前离开了墓地、没能特殊召唤的话也把它送去墓地，
   而永续陷阱结算之后本来就留在场上（ygopro 的脚本也只是不特殊召唤）。做残局 88、89 时对照脚本发现的
   （D.D.乌鸦除外活死人的呼声的对象，黑核除外活死人的呼声叫出的怪兽）。
   **改正**：没能特殊召唤的话不连着怪兽留在场上（`State.attachTo_reborn_trap`）；它的怪兽被除外的话不再连着怪兽、留在场上
   （`State.release`、`State.removeMonsters_banish_staysOn`）。做残局 90～92 时又对照脚本改正了两处：怪兽被解放、
   作为素材离场（`REASON_RELEASE`、`REASON_MATERIAL`，也不是破坏）的话，活死人的呼声也不再连着怪兽、留在场上
   （`State.normalSummon_staysOn`、`State.payCost_staysOn`；原来是一起送去墓地，`Basic.lean` 里记为简化）；
   六芒星之咒缚的文本也是「选择的怪兽破坏时，这张卡破坏。」，脚本 `c18807108.lua` 的条件同样是 `tc:IsReason(REASON_DESTROY)`，
   所以它的怪兽被除外、回到手卡、被解放的话它也留在场上（`Card.staysOnLeave`、`puzzle90_stays`）；暗之咒缚的文本是
   「那只怪兽离场时这张卡破坏」，照样一起离场。

13. **怪兽的效果在连锁上被无效的话，结算时不选卡。** 效果无效的怪兽的效果什么都不处理，ygopro 里它的 `operation` 不执行，不会问玩家选哪张卡。模型原来
   照样停下来问（用死者苏生特殊召唤终末之骑士，对手对它的效果连锁禁忌的圣杯），选了也什么都不做，所以残局的结论不受影响，只是多了没有意义的一步。
   写「由对方选」的效果时读代码发现的，用旧的模型跑 `puzzle445_negated_rules#2` 确认了：Lean 要选卡，ygopro 已经在问下一个动作。
   **改正**：`State.needsChoice` 也看这只怪兽的效果是不是无效了（`State.needsChoice_monNegated`）。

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

11. **神圣防护罩 -反射镜力-（邪恶防护罩 -暗黑之力-）要对方场上有攻击表示（守备表示）的怪兽才能发动。** ygopro 的脚本
   `c44095762.lua` 的 `target` 在 `chk==0` 时是 `Duel.IsExistingMatchingCard(c44095762.filter,tp,0,LOCATION_MZONE,1,nil)`
   （`filter` 是 `c:IsAttackPos()`；邪恶防护罩 -暗黑之力- 的 `c20522190.lua` 一样，要守备表示的），和模型里黑洞、
   大风暴这些「范围内没有卡时不能发动」的卡一样。模型原来只要宣言了攻击就能发动：宣言攻击时攻击的怪兽总是攻击表示的，
   所以以前的残局里没有差别；粗人对刺可以把攻击的怪兽作为代价解放。残局 184 的随机对局里青眼白龙先变成守备表示、
   精灵剑士攻击、粗人对刺解放精灵剑士之后，ygopro 不再问对手要不要发动反射镜力，模型里还能发动（`puzzle184_rules#2`）。
   **改正**：`State.refFor` 要对方场上有这样的怪兽（`State.refFor_massRemoval`，`puzzle184_rules`）。

12. **发动被无效的魔法·陷阱卡离场时的效果不诱发。** 黑项链的发动被魔法干扰阵无效、破坏之后，ygopro 不给发动它
   「从场上送去墓地时」的效果：`negate_chain` 给发动的卡加上 `STATUS_ACTIVATE_DISABLED`，这样的卡移动时
   `previous.location` 清成 0（`operations.cpp` 的 `send_to`），`IsPreviousLocation(LOCATION_ONFIELD)` 不成立。
   没有找到黑项链这种卡的直接裁定；和模型里已经按 2014 年的官方 FAQ 处理的灵摆怪兽卡一样（发动被魔法干扰阵无效的话
   这张卡不当作场上的卡，被破坏送去墓地，不加入额外卡组）。模型这一轮原来按「被破坏送去墓地」诱发，
   `puzzle296_rules#1` 在 ygopro 里停在 `.trigger 0 none`（7 局随机对局也是）。
   **改正**：`State.skipLink` 在发动被无效时不加入离场时的效果（`State.skipLink_pending`、
   `State.skipLink_negated_pending`）；决斗已经结束、不处理效果的卡照样诱发。

7. **攻击宣言时被六芒星之咒缚、超重力网束缚的攻击怪兽，这次攻击停止。** 连锁的某一环结算完之后，攻击的怪兽不能攻击了、换了控制者或者
   离场的话，ygopro 停止这次攻击（`STATUS_ATTACK_CANCELED`），之后恢复了也不再继续；模型原来继续攻击。没有找到这种情况的直接裁定。
   **改正**：`State.stopAttack`（`State.stopAttack_marks`、`State.attackValid_stopped`，`puzzle433_stop_rules`、`puzzle433_stop_more_rules`）。

### ygopro 和模型不一样，没有找到官方裁定

6. **月之书把正在被死灵骑士无效的怪兽变成里侧表示：** ygopro 照样破坏它（变成里侧表示不切断和那次发动的关系）；
   模型里它不会被破坏。残局 35（`puzzle35_save_line` 等）用的是模型的处理。
8. **主要阶段 2 发动威吓之咆哮、和睦的使者：** ygopro 的脚本不允许（`aux.bpcon`：还能进入战斗阶段，或者正在战斗阶段；
   卡的文本里没有这个限制）；模型允许。对结果没有影响（残局 230 的随机对局里也出现了和睦的使者，残局 10 的随机对局里出现了威吓之咆哮）。

14. **伊洛金异虫选对方场上的怪兽：** 卡的文本是选「场上」1 只表侧表示的爬虫类族「异虫」怪兽，ygopro 的脚本只能选自己场上的
   （`LOCATION_MZONE,0`）；模型按文本，双方场上的都可以选。对照的用例里没有这种情况。

15. **急袭猛禽-烈焰猎鹰直接攻击：** 残局 785 的例子里用替身写的急袭猛禽-烈焰猎鹰（密码 45533023，还没有收录）有超量素材时可以直接攻击。
   替身没有写这个效果，所以 ygopro 里可以选直接攻击，模型里不可以（`direct attack` 的记录）。

16. **小子防御发动以后，攻击的怪兽先离场：** 卡的文本是「那次攻击无效，那之后从卡组把 1 只「元素英雄」怪兽加入手卡」，攻击没有被无效就不加入；
   ygopro 的脚本不看 `Duel.NegateAttack()` 有没有成功，照样加入手卡。模型按文本（`puzzle810_trap_rules` 的随机对局会停在这里）。

17. **处理的时候再看一次条件：** 链犬的英文文本是「正好控制 2 只兽族怪兽，这个效果才能发动和处理」，ygopro 的脚本只在发动时看，处理的时候不再看。
   模型按文本（`puzzle820_hedgehog_rules#9`）。

18. **星遗物的引导只有 1 个空位的时候：** 卡的文本是把 2 只怪兽特殊召唤，ygopro 的脚本只看 `Duel.GetLocationCount` 大于 0，所以代价从手卡付的时候
   只有 1 个空位也可以发动（处理的时候只召唤 1 只）；模型要有 2 个空位（`puzzle883_landmark_rules#4`）。

19. **爆裂龙息能不能发动：** 卡的文本是「守备力是解放的怪兽在场上的攻击力以下」的怪兽全部破坏，解放的龙族怪兽自己已经离开了。ygopro 的脚本在支付代价之前看场上守备力最低的
   表侧表示怪兽，准备解放的那只也算在里面，所以没有怪兽可以破坏的时候也能发动（什么也不破坏）。模型要解放之后还有可以破坏的怪兽才能发动
   （`puzzle895_breath_rules#2`、`#5`）。

20. **元素英雄 地球侠解放里侧表示的怪兽：** 卡的文本是解放 1 只表侧表示的「元素英雄」怪兽，ygopro 的脚本不看表示形式，自己里侧表示的「元素英雄」怪兽也能解放。
   模型只能解放表侧表示的（`puzzle892_terra_rules#5`）。

21. **咒念的化身 衔尾蛇，对手只有里侧表示的怪兽的时候：** ygopro 的脚本写的是 `c:IsFaceup() and c:GetAttack()>0 or c:GetDefense()>0`，`and` 先算，
   所以守备力大于 0 的里侧表示怪兽也让效果可以发动（处理的时候什么也没有）。模型要对手有表侧表示的怪兽（`puzzle893_urubonus_rules#4`）。

22. **炎王兽 甘尼许自己回到了手卡的时候：** 发动以后这张卡被强制脱出装置送回手卡，处理效果的时候手卡里的它能不能选？炎王兽 哈奴曼的脚本只在「还是发动时的那张卡」的时候排除自己
   （`aux.ExceptThisCard`），回到手卡以后就可以选；炎王兽 甘尼许的脚本写的是 `e:GetHandler()`，回到手卡以后也不能选。模型里两张卡都按前一种处理（`puzzle906_rules#7`）。
23. **朱罗纪陨石兽破坏全场的时候，连锁里发动过的通常陷阱卡：** 在 ygopro 里，这些卡到连锁全部处理完才送去墓地，所以朱罗纪陨石兽的效果处理的时候它们还在场上，也会被破坏；只要有卡被破坏，就会接着问
   要不要从墓地特殊召唤 1 只调整。模型里通常魔法·陷阱卡处理完自己的效果就离开场上，这时场上没有别的卡被破坏的话不会问（`puzzle917_meteor_rules` 的随机对局里遇到过 3 次）。
24. **卓尔加为上级盖放而被解放的时候：** 卡片文字写的是「为上级召唤而被解放的场合」，模型里召唤成功才回复 2000 基本分。ygopro 的脚本看的是「被解放」（`EVENT_RELEASE`，原因带有 `REASON_SUMMON`），
   发动的条件里召唤成功（`EVENT_SUMMON_SUCCESS`）和盖放怪兽（`EVENT_MSET`）都算，所以里侧守备表示的上级盖放也回复（`puzzle951_rules#14`～`#16` 的随机对局）。
25. **被战斗破坏的拒绝棉羊：** 卡片文字写的是「这张卡进行战斗，没有被破坏，自己受到了战斗伤害的话」回到手卡，模型里被那次战斗破坏的拒绝棉羊送去墓地。ygopro 的脚本在给与伤害的时候（`EVENT_DAMAGE`）看它是不是要被战斗破坏
   （`STATUS_BATTLE_DESTROYED`），那个时候还没有决定破坏（`processor.cpp` 第 27、28 步），所以照样发动，回到手卡（`puzzle1025_rules#3`、`#4`、`#8`）。

### 模型的简化（已知，不算错误）

* 作为代价送去墓地的怪兽在处理之前离开了墓地：升级转变的脚本把那只怪兽当作对象，处理的时候已经不在墓地的话什么都不做（文本是「和墓地的那只怪兽」）；
  模型在发动时就记下种族、属性、等级，处理的时候不再看它在哪里。残局里没有这样的局面。
* 对手在开放状态下没有行动的机会：ygopro 在改变表示形式之后、主要阶段结束时、战斗步骤结束时、连锁结算之后都会问对手。
  主要阶段 1 结束时这个时点对漆黑的战士 狼人、幻影之龙有影响：它们只在战斗阶段中封锁对方的陷阱卡，ygopro 里对手可以在
  主要阶段 1 结束时（timing `0x4`）发动和睦的使者这样的自由连锁的陷阱卡；模型里进入战斗阶段之后才问对手，那时已经封锁了。
  所以残局 230 里对手的陷阱卡都是攻击宣言时才能发动的（神圣防护罩 -反射镜力-、攻击无力化）。
* 战斗步骤、伤害步骤开始时这两个时点：ygopro 里突进、瞬间融合、替罪羊、光子引导、威风妖怪旋风、电脑网交叉清除（还有援军、强欲之瓶、强欲的赠物、火灵术-「红」、太阳射线、内置式机枪、圣精灵的祝福、魔力爆发、战线复归、冰晶、鱼弹突击、粗人对刺、弩弓部队、生命转换、伤停补时、对活路的希望、英豪礼物这样的自由连锁的通常陷阱，从手卡发动的旋风，弱体化之假面、禁忌的圣杯）也能在这些时点发动，
  模型里只有宣言攻击时和伤害计算前。
* 正在连锁上发动的魔法陷阱卡不在场上：ygopro 里可以用旋风把正在发动的神圣防护罩、传说之剑破坏（神圣防护罩照样结算，
  传说之剑就不装备了），模型里选不到它们。粗人对刺也一样：对手先发动了火灵术-「红」的话，ygopro 里还能以它为对象发动粗人对刺，
  模型里没有可以选的卡、不能发动（比较程序记下「ygopro 才有的选项」）。反过来，粗人对刺以盖放的火灵术-「红」为对象、
  对手连锁发动它的话，模型里对象已经离场，粗人对刺什么都不做；ygopro 里结算完的火灵术-「红」留在场上直到整个连锁结束，
  粗人对刺把它破坏、抽 1 张。比较程序记下 Lean 动作的对象是哪张魔法陷阱卡，那张卡之后在同一个连锁上发动、
  连锁结束时场面不一样的话记为「连锁上发动的对象」（`on the chain`）停下来，不算场面不一样（`puzzle184_rules#3`）。
  没有对象的破坏也一样：对手发动盖放的超重力网，自己连锁发动邪气退散，ygopro 把正在发动的超重力网也破坏，模型里正在发动的卡不在场上、
  不会被破坏，结算之后照常留在场上（`puzzle315_rules#5` 的随机对局）；比较程序同样记为 `on the chain`。
* 主要怪兽区的格子：模型只记连接怪兽在第几格，别的怪兽不记（`Zone.main`，`Basic.lean`），相当于它们的格子可以事后再选，
  总能让出连接怪兽要放的格子。比较程序把别的怪兽放在 ygopro 提供的最左一格：先用战线复归特殊召唤星因士 左旗一（第 0 格）、
  再用死者苏生把盖亚剑士放在第 0 格的话，ygopro 只提供第 1～4 格，比较程序记下这一条，放在第 1 格（`puzzle150_rules#2`）。
* 魔法与陷阱区的格子：模型不分哪两格是灵摆区，魔法陷阱卡的数量也不限。ygopro 只能把灵摆怪兽卡发动到最左、最右两格，
  比较程序把别的魔法陷阱卡先放在中间的三格；放满了的局面残局里没有出现。
* 优先权的顺序：回合玩家自己发动之后，ygopro 先问回合玩家，模型先给对手。两边的选择一样，只是顺序不同。
  必发的诱发即时效果也一样：自己发动怪兽的效果、自己场上有死灵骑士的话，ygopro 立刻把死灵骑士加入连锁，
  模型里对手先得到优先权，对手放弃之后自己必须发动死灵骑士（对手先连锁了别的卡的话，死灵骑士的时点就过了）。
* 效果的特殊召唤之后没有召唤成功的响应窗口：模型只在通常召唤、反转召唤和规则上的特殊召唤（同调、超量、连接、灵摆召唤，召唤规则的特殊召唤）之后打开召唤成功的窗口。ygopro 里死者苏生这样的效果特殊召唤之后也有 `EVENT_SPSUMMON_SUCCESS`，激流葬、奈落的落穴还能发动；比较程序记下「ygopro 才有的选项」（`puzzle200_line` 的随机对局）。
* 没有对象的诱发效果：恶魔驯服者的反转效果在 ygopro 里没有可以选的恶魔族怪兽时照样发动、不取对象，结算时什么都不做
  （脚本的 `target` 在 `chk==0` 时直接返回真）；模型里这时不发动（`State.canTrigger`），对手也就没有对它连锁的机会。
  电气眼镜王蛇直接攻击给与伤害时，卡组里没有「电气」怪兽的话 ygopro 也照样发动（同样 `if chk==0 then return true end`），模型里不发动。
  暗黑界的刺客 卡其、暗黑界的策士 格林、魔轰神兽 凯希被丢弃时场上没有可以选的卡也一样（同样 `if chk==0 then return true end`）：
  残局 155 的随机对局里反射镜力已经发动过的话，天使的施舍丢弃的格林在 ygopro 里照样发动，比较程序记下「ygopro 才有的选项」。
  狂怒大地一族、电磁蚊、死之四星瓢虫什么都破坏不了的时候也一样（同样 `if chk==0 then return true end`），模型里不发动。
  地狱治安警察被战斗破坏、卡组里没有 1 星恶魔族怪兽的时候也一样（同样 `if chk==0 then return true end`），模型里不发动。
  暗黑界的斥候 斯卡、堇菜之魔女被战斗破坏，机甲卫兵反转，卡组里没有可以加入手卡的卡的时候也一样（同样
  `if chk==0 then return true end`），模型里不发动。
  沙尘之骑士反转、卡组里没有地属性怪兽的时候也一样（同样 `if chk==0 then return true end`），模型里不发动。
  小角龙被破坏、卡组里没有 4 星以下的恐龙族怪兽的时候也一样（同样 `if chk==0 then return true end`），模型里不发动。
  东方龙同调召唤成功、对方场上没有同调怪兽的时候，沙尘之恶灵、凤凰什么都破坏不了的时候，魔导书士 巴特尔检索不到的时候也一样，
  模型里不发动。
  比较程序把 Lean 里不合法、ygopro 里发动了却没有问对象的动作记为「两边都不允许这个对象」（`puzzle101_fiendOnly`）。
* 得到控制权放到哪一格：模型在发动时和对象一起选（`Target.take`），ygopro 在结算时问；比较程序按 Lean 动作里的那一格回答。
* 卡组没有卡的时候抽卡：模型里不会因此输掉决斗（`Basic.lean`）。必发的抽卡效果（冰结界的番人 冰凤，给与对方战斗伤害时的
  假面魔道士、天空骑士 珀耳修斯，特殊召唤成功时的圣鸟 仙鹤、虹蜥）卡组是空的话不发动，恶魔烹调师在对方卡组不到 2 张时不发动，
  变形壶让玩家抽的卡比卡组的卡多的话抽完为止。ygopro 里冰凤（还有假面魔道士、珀耳修斯、恶魔烹调师、圣鸟 仙鹤、虹蜥）照样发动（脚本的 `target` 在 `chk==0` 时直接返回真），
  抽不到卡的玩家输掉决斗，双方都抽不到的话平局。
* 按战斗破坏的怪兽的数值给与伤害的效果在诱发时就算好（`TrigEffect.foe`、`Pend.withFoe`，`Basic.lean`）。元素英雄 火焰翼侠、
  闪光火焰翼侠、异色眼龙的脚本以墓地里的那只怪兽为对象（`SetTargetCard`），结算时按它重新算（`GetAttack`，异色眼龙是 `GetBaseAttack` 的一半），
  它已经不在墓地（`IsRelateToEffect` 不成立）的话什么也不做；对手连锁把它特殊召唤、除外的话 ygopro 不给与伤害，模型照样给与。
  残局里对手没有这样的卡，两边一样。
* 「对方怪兽的攻击让这张卡被战斗破坏时」（`TrigCond.attacked`，魔装战士 火鸟、朱雀召唤士）只看这张卡的持有者是不是对方
  （模型里只有回合玩家攻击）。ygopro 看的是诱发时攻击的怪兽现在的控制者（`Duel.GetAttacker():IsControler(1-tp)`）：
  自己得到控制权的对方的怪兽攻击、同时被战斗破坏的话，它已经回到对方的墓地，条件不成立（得到控制权的火鸟自己攻击、
  被破坏也是这样），模型里成立。残局里没有出现。
