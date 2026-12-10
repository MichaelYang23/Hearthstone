# 卡牌游戏 AI 文献综述：杀戮尖塔、炉石、游戏王、万智牌、德州扑克，以及我们的设计

2026-12-07

> 这是 claude.ai 上同名文档（第 11 版）导出的副本，写于 2026-12-07，在后面的实验之前；除了去掉署名，内容没有改。末尾「和文献相比的差距与下一步」列了六项优先级：第 1 项（外部对照和固定基准）最先做了，见 README「固定基准、文献里的基线和剥削者」；第 2 到 6 项就是 `HANDOFF.md` 里的第 1 到 5 条；HANDOFF 的第 6、7 条（推断和网络扩到十六套牌、用够的数据重新训练十六套牌的网络）是第 5 条剩下的事。各条的结果见 README。写这份综述用的研究笔记在 `research_notes/卡牌游戏 AI 文献综述/`。

## 概述：难点和方法家族

卡牌游戏 AI 的文献可以归成五个方法家族，它们对付的是同样五个难点。先说难点：

- **隐藏信息**：对手手牌、牌库顺序，乃至对手带了哪套卡组，都看不见。德扑每人只有约 10³ 种起手牌（[PokaiTrainer](https://arxiv.org/abs/2608.29197)），炉石的手牌、牌库和未知卡组则无法枚举。
- **随机性**：除了抽牌，炉石还有随机目标、随机召唤和「发现」（Discover，随机给三张牌选一张）。
- **动作空间大且会变**：斗地主有 27,472 种出牌组合，一手牌可有 391 个合法组合（[DouZero](https://arxiv.org/abs/2106.06135)）。炉石一回合能连出多张牌、多次攻击，合法动作每步都在变。
- **局很长**：《杀戮尖塔 2》一局约 800 个决策（[AlphaDefect](https://www.alphaxiv.org/abs/2611.31076)）。掼蛋每个智能体每局要决策 100 次以上（[DanZero](https://arxiv.org/abs/2210.17087)）。
- **卡池会变**：补丁会让训练好的智能体退化。一次改动 40 张卡的更新，让 SpireZero 的 Fool 角色胜率从 55% 跌到 21%（[SpireZero](https://arxiv.org/abs/2611.37737)，预印本）。

| 家族 | 核心思想 | 代表作 |
| --- | --- | --- |
| 规则与启发式 | 人写评估函数或出牌优先级，只看一步或做浅层模拟 | [Forge](https://github.com/Card-Forge/forge/wiki/ai)（万智牌）、[WindBot](https://github.com/IceYGO/windbot)（游戏王）、[Bottled AI](https://github.com/xaved88/bottled_ai)（杀戮尖塔） |
| 搜索与确定化 | 把隐藏信息随机补全成若干「完全信息世界」，各自搜索后汇总，即 PIMC（完美信息蒙特卡洛）；ISMCTS（信息集蒙特卡洛树搜索）把树建在信息集上 | [Cowling 等 2012](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf)、[Zhang & Buro 2017](https://skatgame.net/mburo/ps/cig17-hsai.pdf)、[Rubin 2026](https://arxiv.org/abs/2609.06816) |
| 博弈论求解 | 用 CFR（反事实遗憾最小化）逼近纳什均衡，对局中再在线求解子博弈 | [Cepheus](https://ijcai.org/proceedings/2015/97)、[Libratus](https://noambrown.com/papers/17-Science-Superhuman.pdf)、[Pluribus](https://noambrown.com/papers/19-Science-Superhuman.pdf)、[ReBeL](https://arxiv.org/abs/2007.13544) |
| 端到端强化学习 | 神经网络从自博弈或与游戏的对局胜负中学策略，常用 PPO（近端策略优化） | [DouZero](https://arxiv.org/abs/2106.06135)、[Suphx](https://arxiv.org/abs/2003.13590)、[ByteRL](https://arxiv.org/abs/2303.04096)、[AlphaDefect](https://arxiv.org/abs/2611.31076) |
| 模仿学习与大语言模型 | 从人类或强 AI 的对局中学，或让大语言模型（LLM）直接决策 | [万智牌选秀模型](https://arxiv.org/abs/2105.11864)、[LLM4CardGame](https://arxiv.org/abs/2509.01328)、[SpireBench](https://arxiv.org/abs/2610.12596) |

家族之间经常组合，最强的系统多是「学到的价值 + 搜索」。[DeepStack](https://arxiv.org/abs/1701.01724) 用价值网络给有限深度的搜索估值，AlphaDefect 在 Boss 战叠加搜索，Rubin 把克隆来的网络放进 PIMC。

时间上，2017–2020 年的炉石和万智牌以搜索为主。2020 年起，麻将、斗地主、LOCM 和《杀戮尖塔 2》先后被端到端强化学习攻下。LLM 直接打牌仍明显弱于专用 AI，更多被用作卡牌文本编码器或研发助手。

## 杀戮尖塔与其他构筑类游戏

AlphaDefect 确有其事，但它研究的是《杀戮尖塔 2》（STS2），「胜率突破 80%」只对一个角色、且加了测试时搜索才成立。

它是 2026 年 11 月的 arXiv **预印本**，作者 Qiyue Chen、Taian Yu、Junpei Komiyama，尚未经同行评审（[arXiv](https://arxiv.org/abs/2611.31076)）。在最高难度 A10（进阶 10 级）下，六个角色只用策略网络时胜率 **62–77%**，加测试时搜索后 **68–80%**。80% 来自 Defect 角色：1,500 个种子上 **80.3%**，95% 置信区间 78.2–82.3%，下界仍低于 80%（[论文全文](https://www.alphaxiv.org/abs/2611.31076)）。

「80% 胜率」的标题出自二手报道，其正文写的仍是 62–77% 和 68–80%（[AlphaSignal](https://alphasignal.ai/paper/alphadefect-crushes-slay-the-spire-2-with-an-80-win-rate)）。作为参照，玩家上传的同难度对局只赢 11–20%。Epoch 称顶尖人类在最高难度经常赢 80% 以上（[Epoch AI](https://epoch.ai/publications/ai-systems-are-improving-rapidly-at-slay-the-spire-and-its-sequel)），所以 80% 约等于顶尖玩家，不是超人。

「用 PPO 全流程自主操作」基本属实：每个角色一个 PPO 网络，选路、选牌、战斗、商店都由它决定。但有四个前提：

- 引擎列出合法候选，并预先算好伤害等「公开信息的后果」。
- 价值头训练时能看隐藏信息。
- 部分搜索跑在另一个重写的模拟器里。
- 输入是结构化状态，不是画面。

### AlphaDefect 的做法

- **环境**：无头运行游戏自己编译好的 .NET 程序集，只换掉显示层，规则完全保真。
- **状态表示**：每个实体一条记录（ID 嵌入、卡牌数据表、引擎预算的数值），送入 6 层 Transformer，约 1,950 万参数。
- **动作空间**：给引擎列出的每个合法候选打分再做 softmax，相当于指针式打分加完美的动作掩码。
- **训练信号**：PPO 配两套时间尺度的 GAE（广义优势估计），选牌按之后整段战斗的结果评。奖励是稀疏的进度分，赢一局 +4，整局合计约 7。
- **隐藏信息**：非对称 actor-critic，只有价值头在训练时看到真实牌序和后续遭遇。
- **课程与算力**：一半引擎从自己的存档重开 Boss 战练习。每个角色约 1 块消费级 GPU 加数百个 CPU 引擎，六个网络共 25 天、142 亿个决策。

消融中最关键的是实体身份：去掉后胜率为 **0%**。去掉引擎预算的数值掉 8.3 个百分点；搜索只用在 Boss 和精英战，提升 2.7–5.8 个点。

作者自列了五项局限。每个角色只训一次且配方不同，部分测试种子也用来挑网络，搜索仍有隐藏信息泄漏。人机对比不在同一版本，新加的 Dread 模式只赢 16.8%。

输掉的局有 47–68% 栽在第三幕两个 Boss 上；论文还说明，系统几乎全部由 AI 编程助手实现。SpireZero 发现，它和 AlphaDefect 都几乎从不拿靠组合生效的卡（[SpireZero](https://arxiv.org/abs/2611.37737)）。

### 其他工作

| 系统 | 做法 | A10 胜率 | 证据性质 |
| --- | --- | --- | --- |
| [SpireZero](https://arxiv.org/abs/2611.37737) | 小型 PPO，无预算数值、无特权价值头、无搜索 | 平均 73%；在 AlphaDefect 的种子上两角色高约 6 点、两角色持平 | 预印本 |
| [Spire Mentor Instinct](https://github.com/tfriedel/spire-mentor) | 自写 Rust 模拟器里端到端 PPO | 不搜索 52.9–83.8% | README 自报，主要在自家模拟器测 |
| [Epoch SpireClimb](https://epoch.ai/publications/ai-systems-are-improving-rapidly-at-slay-the-spire-and-its-sequel) | 前沿 LLM 看屏幕操作 | 最好 35% | 机构报告，每角色 15 局 |
| [Chen & Xie](https://arxiv.org/abs/2611.12088) | 无搜索 PPO，按失败位置分配重开 | 五角色平均 8.05%（v0.107.1） | 预印本 |

这些结果的游戏版本、种子和引擎都不同，不能直接排名。

几家在几周内收敛到同一配方：保真的无头引擎、实体令牌、给合法候选打分。训练上则是分开评构筑与战斗的 PPO、重开式课程、单 GPU 上数十亿决策。单人游戏不能自博弈，几家都报告 Wilson 区间并在相同种子上配对比较。

一代上，最强的公开全流程 bot 仍是规则加战斗模拟的 Bottled AI，A0 胜率 20–52%（[胜率页](https://github.com/xaved88/bottled_ai/blob/main/docs/winrates.md)）。强化学习尝试到 2026 年中仍几乎赢不了 A0（[AscensionAI](https://justinochan.github.io/AscensionAI/AscensionAI_Technical_Writeup.pdf)）。

其他构筑类游戏进展有限：

- **Dominion**：经典 AI [Provincial](https://graphics.stanford.edu/~mdfisher/DominionAI.html) 用协同进化出「购买清单」。一个只管买牌的 DQN 对它 1,000 局 575 胜 62 平 363 负（[Halawi 等](https://arxiv.org/abs/2405.06846)，预印本）。
- **Balatro**：首个学术强化学习工作平均只打到第 3 关（共 8 关），没有通关（[Periasami 等](https://arxiv.org/abs/2610.39049)，预印本）。

## 炉石传说

炉石 AI 的文献约有十年，分四个阶段，但至今没有公开的深度强化学习智能体能打当前的完整卡池。构筑模式的学术引擎（SabberStone、Metastone、Hearthbreaker）都停在 2015–2019 年的卡池。

| 阶段 | 代表工作 | 做法 | 关键结果 |
| --- | --- | --- | --- |
| 搜索加确定化（2017–2020） | [Zhang & Buro 2017](https://skatgame.net/mburo/ps/cig17-hsai.pdf)、[Świechowski 等 2018](https://arxiv.org/abs/1808.04794) | 每步采样多个补全的世界做 MCTS；按费用给抽到的牌分桶；监督学习的出牌策略或价值网络 | 对 Silverfish bot 从 60.1% 升到 72.3%；对普通 MCTS 78.4%，但对传说段位玩家 12 胜 27 负 |
| 竞赛（2018–2020） | [Hearthstone AI Competition](https://hearthstoneai.github.io) | SabberStone 引擎、部分观测接口、每回合 30–60 秒 | 冠军从 MCTS 和进化算法变为剪枝的广度优先搜索与 Dynamic Lookahead；没有神经网络或强化学习夺冠 |
| 工业级强化学习（2023） | [ByteDance](https://arxiv.org/abs/2303.05197) | 改造 Hearthbreaker，只有 3 个职业、350 多张 2015 年的牌；actor-learner 自博弈 | 24 块 V100 加 5,856 个 CPU 核；对 COG 2022 冠军改造的基线 73.6%；对国服前十主播 4 场 Bo5 全胜 |
| 用卡牌文本泛化（2023–2025） | [Cardsformer](https://ebooks.iospress.nl/doi/10.3233/FAIA230581)、[Xia 等](https://aamas.csc.liv.ac.uk/Proceedings/aamas2025/pdfs/p2795.pdf) | 从卡牌描述学状态转移；T5 编码卡牌，再做 DouZero 式 Q 学习 | 测试卡组含至多 50% 没见过的卡，对三档树搜索 AI 胜 96/76/68%，GPT-4o 只有 60/24/12% |

2020 年竞赛的组织者说，出牌赛道的格局已经「僵化」（[2020 结果](https://hearthstoneai.github.io/files/slides/2020-Results-Hearthstone-AI-Competition.pdf)）。ByteDance 的人机测试只有 4 场 Bo5，卡池也是十年前的缩减版。

**隐藏信息**：猜对手卡组并不难。Bursztein 用 5 万场对局的出牌二元组，在第 3–4 回合预测对手后续的牌，准确率 96.2%，第 10 回合降到 47.5%（[Bursztein 2016](https://elie.net/static/files/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods-paper.pdf)）。看穿对手卡组大约值 5–10 个点：ByteDance 的「作弊版」多赢 5.5 点，Rubin 在 LOCM 中知道对手卡组时从约 51% 升到 60.4%。

**价值模型依赖产生数据的策略**：AAIA'17 竞赛中，用随机对局训练的胜率模型换到 MCTS 对局上，AUC 从约 0.79 掉到约 0.75（[Janusz 等](https://arxiv.org/abs/1708.00730)）。组牌研究（[MAP-Elites](https://arxiv.org/abs/1904.10656)、[平衡性进化](https://arxiv.org/abs/1907.01623)）都依赖一个固定的出牌 AI；没有找到在卡组对阵表上求纳什均衡的炉石论文。

**酒馆战棋**在 2026 年出现首个强的全流程智能体。Ma & Wang 让 6 个 LLM 研究智能体在 20 天里做了约 1 万次实验，造出含全部 978 个对象的 Rust 引擎，再用 PPO 训练 1,800 万参数的实体 Transformer（[arXiv](https://arxiv.org/abs/2610.33845)，预印本）。天梯上由人按 AI 指示操作，最后 20 局平均名次 1.60；样本小、窗口经过挑选，证据偏弱。该文还发现复制游戏状态做搜索会泄漏随机数：一个 +23.6 点的「提升」修复后变成 −0.65 ± 1.14。

### LOCM：炉石的研究替身

Legends of Code and Magic（LOCM）是专为研究设计的简化炉石，2019–2022 年在 CEC/CoG 办了六届竞赛（[Kowalski & Miernik](https://arxiv.org/abs/2305.11814)）。2022 年强化学习接管：ByteRL 用一个网络同时管构筑和对战，以 84.41% 夺冠（[ByteRL](https://arxiv.org/abs/2303.04096)，预印本）。它用了 24 组「V100 加 600 个 CPU 核」约 72 小时，同一框架随后被搬到炉石。

之后的工作改为便宜地击败 ByteRL。行为克隆加 PPO 能在窄卡组分布上剥削它：训练卡组 32 套时胜 90.4%，1,024 套时降到 54.2%（[Haluška & Schmid](https://arxiv.org/abs/2404.16689)）。Rubin 把克隆来的策略和价值网络放进 PIMC 束搜索，1 万局预注册对局赢 **51.35% \[50.37, 52.33\]**；不搜索只有 26.8%，补全的世界数在约 32 个时饱和（[Rubin](https://arxiv.org/abs/2609.06816)，预印本）。

**评估质量是炉石研究的短板**。典型研究只用 3 套卡组、100–500 局，不报置信区间；要在 95% 置信度下测出 3 个点的优势，需要 1,064 局（[Valkenberg](https://project.dke.maastrichtuniversity.nl/games/files/msc/Valkenberg_Thesis.pdf)）。LOCM 自 2024 年起的预注册万局、Wilson 区间和「剥削者」测试，比任何炉石研究都严格。

## 万智牌、游戏王和其他集换式卡牌游戏

万智牌和游戏王都还没有完整规则、完整卡池的强 AI。已有工作集中在三处：简化规则下的搜索、选秀的模仿学习、自建小卡池引擎上的强化学习。

两者的规则本身就极难。万智牌中「剩余动作全被强制时谁赢」不可判定（[Churchill 等](https://arxiv.org/abs/1904.09828)，FUN 2021）；游戏王中「给定策略是否必胜」是 Π¹₁ 完全的（[Nicolosi 等](https://arxiv.org/abs/2603.02863)，预印本）。这些都是刻意构造的最坏情况，只说明没有通用的精确求解器，实际引擎都靠回合或时间上限兜底。

### 万智牌

经典的搜索是 Cowling、Ward 和 Powley 2012 年的「集成确定化」：只保留生物和地，在 40 个补全的世界里各做 250 次模拟再合并（[TCIAIG 2012](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf)）。他们把「出哪几张牌」拆成一串是/否决定，每步 0.17 秒时对专家规则 bot 胜率 50.5%；把机会节点直接放进树里反而只有 23%。开源引擎 Forge 用手写启发式，自认打控制和组合技很差（[Forge wiki](https://github.com/Card-Forge/forge/wiki/ai)）；MTG Arena 的 AI 没有公开的技术资料。

选秀（draft）是万智牌最活跃的方向，多数是模仿人类选牌：

| 工作 | 数据 | 做法 | 与人类选择一致率 |
| --- | --- | --- | --- |
| [Ward 等](https://arxiv.org/abs/2009.00655)（CoG 2021） | Draftsim M19，约 10.8 万次选秀 | 按已选的牌预测，多层感知机 | 48.67% |
| [CPR](https://arxiv.org/abs/2105.11864)（CoG 2021） | 同上 | 孪生网络加三元组损失 | 83.78% |
| [Bertram 等](https://arxiv.org/abs/2407.05879)（CoG 2024） | 约 1 亿次选择 | 卡牌文字、图像和统计特征 | 没见过的系列 55.44% |
| [UrzaGPT](https://arxiv.org/abs/2508.08382)（预印本） | 17Lands 日志 | LoRA 微调 LLM | 66.2%（GPT-4o 零样本 43%） |
| [DraftFM](https://arxiv.org/abs/2608.19568)（预印本） | 1.49 亿次人类选择 | 只用卡牌公开属性，不用卡名 | 三个全新系列零样本 50.8–60.4% |

这些数字跨数据集不可比，而且都没有接上对局模拟，只衡量「像不像人」。

完整对局的强化学习仍停在小卡池。MTG-Causal-RL 用 56 张卡、5 种卡组训练带动作掩码的 PPO，正文只跑了 2 个种子、每组 30 局，作者自称是探索性结果（[arXiv](https://arxiv.org/abs/2605.06066)，预印本）。开源项目 manabot 用自写 Rust 引擎自博弈，花 7.76 美元打了约 51 万局，对自家启发式 bot 赢 89.0%，但搜索和信念模块尚无收益（[PyPI](https://pypi.org/project/manabot/)，未经同行评审）。LLM 方面，mage-bench 把模型接进 XMage 引擎，作者结论是前沿模型「打万智牌很差」（[mage-bench](https://mage-bench.pages.dev/docs/about)）。

### 游戏王

社区引擎把每个决策（包括连锁）都变成「从选项中选一个」，对强化学习很方便（[ygopro-core](https://github.com/Fluorohydride/ygopro-core)）。规则 bot [WindBot](https://github.com/IceYGO/windbot) 按卡组手写出牌逻辑。唯一有分量的开源强化学习智能体是 [ygo-agent](https://github.com/sbl1996/ygo-agent)：最多 160 个卡牌令牌和 24 个候选令牌，Transformer 加 LSTM，自博弈 PPO 训练超过 1 亿局，约等于 32 块 RTX 4090 跑 5 天。

它只报告了对随机策略 98.4% 和对旧版本的结果，没有和 WindBot 或人类比过。Konami 在 2024 年展示过操作《Master Duel》的强化学习 AI，但没有技术细节（[Konami](https://www.konami.com/games/corporate/ja/news/topics/20240205ai/)）；网传的训练数据规模未核实。

### 其他集换式卡牌游戏

- **宝可梦卡牌**：PTCG-Bench 让 10 个 LLM 对战，Glicko-2 分在 1237–1854 之间（[arXiv](https://arxiv.org/abs/2605.29653)，预印本）。去掉合法动作掩码会掉 118 分，超过相邻模型的中位差距 55 分，说明接口和模型一样重要。宝可梦公司与 Kaggle 的 2026 年 AI 对战赛尚未公布结果（[官方页面](https://ptcg-abc.pokemon.co.jp/?lang=en)）。
- **符文之地传说**：Riot 的自博弈强化学习智能体对顶尖人类达到 48%，用于平衡测试（[Anyscale 博客](https://www.anyscale.com/blog/riot-games-and-deep-reinforcement-learning-in-gaming)，演讲转述）。
- **影之诗**：Cygames 的内置 AI 用分层规划和效用评估，并且不操纵抽牌（[gamebiz 报道](https://gamebiz.jp/news/168152)）。

工业界的用途多是平衡测试和陪练，而不是击败顶尖玩家。昆特牌、Eternal 和 Marvel Snap 没有找到可核实的研究。

## 德州扑克与不完全信息博弈

德州扑克是唯一被 AI「基本解出」、并稳定击败职业选手的卡牌游戏，靠的是 CFR 加在线子博弈求解。

### 求解路线

CFR 把整局的遗憾拆到每个信息集上分别最小化，两人零和时平均策略收敛到纳什均衡（[Zinkevich 等](https://proceedings.nips.cc/paper_files/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf)）。2015 年 Cepheus 用 CFR+ 在 4,800 个 CPU 上跑了 68 天，约 900 核年（[IJCAI 2015](https://ijcai.org/proceedings/2015/97)）。它把单挑限注德扑的可利用度压到 0.986 mbb/局（每局千分之一大盲），即「基本解出」。

无限注德扑约有 10¹⁶⁰ 个决策点，只能边打边算（[DeepStack](https://arxiv.org/abs/1701.01724)）。三项代表作：

- **DeepStack（2017）**：每步只解有限深度的子树，叶子用神经网络估值。它对 33 名职业选手打了 44,852 手；常被引用的头条胜率未核实。
- **Libratus（2018）**：抽象的「蓝图」策略加嵌套安全子博弈求解。20 天 12 万手，赢 147 mbb/局，p = 0.0002（[Science](https://noambrown.com/papers/17-Science-Superhuman.pdf)）。
- **Pluribus（2019）**：六人局，蓝图在 64 核服务器上训练 8 天，约 144 美元。1 万手赢 48 mbb/局（标准误差 25），p = 0.028，但多人博弈没有理论保证（[Science](https://noambrown.com/papers/19-Science-Superhuman.pdf)）。

「安全」求解要求子博弈包含对手在当前公开状态下的全部可能手牌，扑克每人只有 1,326 种，所以做得到（[Brown & Sandholm](https://arxiv.org/abs/1705.02955)）。ReBeL 把它改写成以公共信念状态（PBS，公开信息加各方私有状态的分布）为状态的自博弈，对职业选手 7,500 手赢 165 ± 69 mbb/局（[ReBeL](https://arxiv.org/abs/2007.13544)）。ReBeL 和 Student of Games 都承认必须枚举每个公开状态下的信息集（[SoG](https://arxiv.org/abs/2112.03178)），这正是炉石做不到的。

### 学习路线与确定化理论

不求解子博弈的学习路线便宜得多。AlphaHoldem 用改进的 PPO 端到端训练约 3 天，每步约 3 毫秒（[课题组主页](https://pi.cs.tsinghua.edu.cn/lab/people/jlxing/zh/publication/featured02-aaai-2022/)）；同方法的复现版在 10 万手中对 Slumbot 赢 111 mbb/局（[OpenHoldem](https://arxiv.org/abs/2012.06168)）。DeepNash 在约有 10⁶⁶ 种布阵的 Stratego 中不做搜索，对人类胜率 84%（[DeepNash](https://arxiv.org/abs/2206.15378)）。

炉石和万智牌常用的 PIMC 有两种结构性误差（[Long 等](https://cdn.aaai.org/ojs/7562/7562-13-11092-1-2-20201228.pdf)）：

- **策略融合**：在自己分不清的几个世界里各选了不同动作。
- **非局部性**：节点的价值取决于对手是怎样走到这里的。

隐藏信息揭示得越快，PIMC 越好用，所以它在桥牌里强、在扑克里弱。ISMCTS 消除了策略融合，但在分支极多的斗地主中只和确定化打平（[Cowling 等](https://eprints.whiterose.ac.uk/75048/1/CowlingPowleyWhitehouse2012.pdf)）。

### 新进展与可迁移的部分

2023–2026 年，均衡搜索开始推广到更大的隐藏空间（以下均为预印本）。Obscuro 每步只采样几百个可能局面，在雾战棋中对排名第一的人类 20 局得 80%，p = 0.0118（[Obscuro](https://arxiv.org/abs/2506.01242)）。PokaiTrainer 把宝可梦 VGC 的隐藏信息压缩成 15 个「世界」，对约 1320 Elo 的人类在 150 个 Bo3 中赢 59%（[PokaiTrainer](https://arxiv.org/abs/2608.29197)）。LLM 打德扑仍弱：零样本最好为 −16 bb/100，且不会按对手的可能手牌分布思考（[GTO Wizard Benchmark](https://arxiv.org/abs/2603.23660)）。

| 维度 | 单挑无限注德扑 | 炉石 |
| --- | --- | --- |
| 私有状态 | 每人 1,326 种起手牌，固定 | 手牌、牌库顺序、未知卡组，无法枚举 |
| 随机性 | 只来自发牌 | 抽牌，加大量卡牌内的随机效果 |
| 每步动作 | 抽象后 3–9 个 | 一回合内出牌、攻击、目标的序列组合 |
| 时长 | 至多 4 轮下注 | 数十回合 |
| 博弈结构 | 两人零和、对称、无组牌 | 卡组不对称，外层还有组牌的元博弈 |
| 评估工具 | 可利用度、LBR（局部最佳响应）、AIVAT 降方差 | 只能看对 bot 或天梯的胜率 |

表中炉石一列是按规则常识写的。AIVAT 是一种无偏的降方差估计器，能把达到同等显著性所需的手数减到约十分之一（[GTO Wizard Benchmark](https://arxiv.org/abs/2603.23660)）。可以迁移到炉石的有四样：

- 用 CFR 解小型子决策，如发现三选一、换牌、卡组元博弈。
- AIVAT 式的控制变量评估。
- 「蓝图加实时搜索」的总体架构。
- 「按卡组分世界、世界内采样手牌」的隐藏信息压缩。

## 其他卡牌游戏与通用方法

斗地主、掼蛋、麻将这三类中国牌类游戏都由「深度强化学习加大规模自博弈」攻下，基本不用搜索。

| 游戏 | 工作 | 关键做法 | 结果 |
| --- | --- | --- | --- |
| 斗地主 | [DouZero](https://arxiv.org/abs/2106.06135)（ICML 2021） | 深度蒙特卡洛（DMC）回归 Q(s,a)，动作作为输入特征；4 块 1080Ti，数天 | 对此前最强的 DeltaDou 胜率 0.586；Botzone 344 个 bot 中第一 |
| 斗地主 | [PerfectDou](https://arxiv.org/abs/2203.16406)（NeurIPS 2022） | PPO，只让价值网络看全局信息 | 对 DouZero 0.543，样本约为其 1/10 |
| 掼蛋 | [DanZero](https://arxiv.org/abs/2210.17087)、[DanZero+](https://arxiv.org/abs/2312.02561) | DMC；再用 DMC 模型筛 top-k 候选，在候选上做 PPO | 对竞赛前 8 名规则 bot 82.6–100%；人类 100 局赢 71 局 |
| 麻将 | [Suphx](https://arxiv.org/abs/2003.13590)（预印本） | 监督初始化加策略梯度；全局奖励预测；oracle guiding（先给策略看他家暗牌，再逐步撤掉） | 天凤 10 段，稳定段位 8.74，高于顶尖人类的 7.46 |
| 桥牌叫牌 | [Kita 等](https://arxiv.org/abs/2406.10306)（CoG 2024） | 监督预训练加 PPO，双明手求解器的结果作奖励 | 对 WBridge5 +1.24 IMP/副（标准误差 0.19） |
| Hanabi | [SAD](https://arxiv.org/abs/1912.02288)（ICLR 2020） | 合作博弈；训练时额外广播贪心动作 | 2 人局最好 24.08 分（满分 25） |

桥牌打牌普遍是「按叫牌采样手牌，再用双明手求解器评估」，即确定化（[Ben](https://github.com/lorserker/ben)）。NooK 声称胜过 8 位世界冠军，但只当庄家、合约固定为 3NT、对手是机器人，且没有同行评审论文（[帝国理工新闻](https://www.imperial.ac.uk/news/235238/ai-based-imperial-research-beats-world/)、[LessWrong 批评](https://www.lesswrong.com/posts/yHxmJch8dJoH6dwwz/so-has-ai-conquered-bridge)）。Hanabi 的教训是：独立训练的自博弈智能体互相配合时分数接近 0（[Hanabi Challenge](https://arxiv.org/abs/1902.00506)）。

这些工作中有四个做法可直接迁移到集换式卡牌游戏：

- **给「状态-动作」对打分**：DouZero 把动作编码为输入，能处理变长动作集，也能泛化到少见动作。
- **特权信息只进价值网络**：PerfectDou 的 PTIE（完美训练、不完美执行）用约 1/10 的样本超过 DouZero。
- **先筛候选再优化**：DanZero+ 先用价值模型挑出 top-k，再在小集合上做 PPO。
- **学到的胜率差做中间奖励要谨慎**：Suphx 报告有效；但 2026 年一项掼蛋研究中，单个种子显著（0.143 \[0.103, 0.183\]），10 个种子合并后为 −0.030 \[−0.084, 0.025\]（[Zou 等](https://arxiv.org/abs/2610.29411)，预印本）。

### MuZero 类规划

Stochastic MuZero 把一步转移拆成「动作 → 走后局面（afterstate）」和「走后局面 → 随机结果」两段（[ICLR 2022](https://iclr.cc/virtual/2022/poster/6832)）。据作者博客，它在双陆棋上以远小于 GNUbg 的搜索量胜过后者（[博客](https://www.julian.ac/blog/2022/05/15/planning-in-stochastic-environments-with-a-learned-model)）。Gumbel MuZero 在根节点用无放回采样和逐轮淘汰，模拟很少时也保证策略改进（[ICLR 2022](https://iclr.cc/virtual/2022/poster/6418)）。

两者都不处理隐藏信息。卡牌上唯一可核实的应用是纸牌游戏 Skyjo 上的 SkyNet，对基线 MuZero 胜率 75.3% \[72.5, 77.9\]（[SkyNet](https://arxiv.org/abs/2603.27751)，预印本）。

### 框架与基准

[RLCard](https://github.com/datamllab/rlcard) 收录斗地主、麻将、UNO、德扑等，并内置 DMC、NFSP、CFR；[OpenSpiel](https://arxiv.org/abs/1908.09453) 覆盖各类博弈和评估工具。JAX 向量化环境让单机训练可行，Mahjax 在 8 块 A100 上达到每秒 200 万步（[Mahjax](https://arxiv.org/abs/2605.20577)，预印本）。LLM4CardGame 用强 AI 的对局微调 7–9B 模型，能接近教师水平，但通用能力下降（[NeurIPS 2025](https://arxiv.org/abs/2509.01328)）。

### 从成对比较和时序差分中学估值

这一支与我们的设计最相关，核心论点是：选动作只需要估值「相对准确」。Tesauro 1988 年的「比较训练」每次只给一对候选，学专家更喜欢哪个，用更小的网络达到更高水平（[NIPS 1988](https://proceedings.neurips.cc/paper/1988/hash/a8baa56554f96369ab93e4f3bb068c22-Abstract.html)）。TD-Gammon 用自博弈时序差分（TD）学习；Tesauro 认为它成功的一个原因是，相似候选局面的估值误差高度相关，比较时大部分抵消（[CACM 1995](https://bkgm.com/articles/tesauro/tdl.html)）。

在黑白棋上，成对偏好学习在走法预测和对弈强度上都优于 LSTD 和直接分类（[Runarsson & Lucas 2014](https://repository.essex.ac.uk/9047/)）。DeepChess 只训练「两个局面哪个更好」的网络，达到与手工引擎相当的水平（[DeepChess](https://arxiv.org/abs/1711.09667)）。配对评估也普遍用来降方差：DouZero 每副牌交换座位打两次，IJCAI 麻将赛用复式赛制（[IJCAI 2024](https://ijcai.org/proceedings/2024/1020)）。

## 横向对比

下表 24 个代表作中，强结果几乎都建立在快而保真的模拟器上，但评估口径差异大到无法跨行排名。

| 游戏 | 工作 | 年份 | 方法 | 隐藏信息的处理 | 训练信号 | 算力 | 评估与结果 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 杀戮尖塔2 | [AlphaDefect](https://arxiv.org/abs/2611.31076)（预印本） | 2026 | PPO、实体 Transformer、候选打分；Boss 战搜索 | 价值头训练时看隐藏信息；搜索时重洗牌库 | 稀疏进度奖励，胜 +4 | 每角色约 1 GPU 加数百 CPU 引擎；共 142 亿决策 | A10 贪心 62–77%，搜索 68–80% |
| 杀戮尖塔2 | [SpireZero](https://arxiv.org/abs/2611.37737)（预印本） | 2026 | PPO、Set Transformer，无搜索 | 只看玩家可见信息 | 胜 1 加少量进度奖励 | 每角色 1 GPU，17–71 亿决策 | A10 平均 73%（每角色 2,000 局） |
| 杀戮尖塔 | [Bottled AI](https://github.com/xaved88/bottled_ai) | 2024 | 规则加战斗模拟 | 只看玩家可见信息 | 无训练 | 单机 | A0 20–52%（每角色约 50 局） |
| 炉石 | [Zhang & Buro](https://skatgame.net/mburo/ps/cig17-hsai.pdf) | 2017 | 确定化 UCT、机会节点分桶 | 每步采样 10 个世界 | 监督学习（明牌对局） | 1 台 PC，每组约 1 天 | 对 Silverfish 72.3%（±1.8） |
| 炉石 | [Świechowski 等](https://arxiv.org/abs/1808.04794) | 2018 | ISMCTS/PIMC 混合加价值网络 | 信息集作置换表键，每次迭代一个确定化 | 自生成对局迭代训练 | 自写 C++ 模拟器，每秒 1 万局 | 对普通 MCTS 78.4%；对传说玩家 12 胜 27 负 |
| 炉石 | [2020 竞赛冠军](https://hearthstoneai.github.io/files/slides/2020-Results-Hearthstone-AI-Competition.pdf) | 2020 | Dynamic Lookahead、手写评估 | 部分观测接口，对手手牌换成假牌 | 无训练 | 每回合 30–60 秒 | 预组赛道 72.34%（相对当届对手） |
| 炉石 | [ByteDance](https://arxiv.org/abs/2303.05197) | 2023 | actor-learner，V-trace 加 PPO | 不显式处理；看对手牌库的版本多 5.5 点 | 自博弈胜负 | 24 V100 加 5,856 CPU 核 | 对 COG 2022 冠军改造基线 73.6%；对主播 4 场 Bo5 全胜 |
| 炉石 | [Xia 等](https://aamas.csc.liv.ac.uk/Proceedings/aamas2025/pdfs/p2795.pdf) | 2025 | T5 卡牌编码加 DouZero 式 Q 学习 | 未说明 | 自博弈加世界模型辅助损失 | 未说明 | 对三档树搜索 AI 96/76/68%（局数未说明） |
| 酒馆战棋 | [Ma & Wang](https://arxiv.org/abs/2610.33845)（预印本） | 2026 | LLM 研究智能体造引擎，1,800 万参数实体 Transformer | 对手库按真实对局校准 | PPO 加 KL 锚 | 20 天约 1 万次实验 | 天梯最后 20 局平均名次 1.60（人按键执行） |
| LOCM | [ByteRL](https://arxiv.org/abs/2303.04096)（预印本） | 2023 | 一个网络管构筑和对战，OSFP 自博弈 | 不显式处理 | ±1 胜负 | 24 组 V100 加 600 核，约 72 小时 | 对 COG 2022 冠军 84.41% |
| LOCM | [Rubin](https://arxiv.org/abs/2609.06816)（预印本） | 2026 | 克隆的策略/价值网络加 PIMC 束搜索 | 按卡组先验采样最多 384 个世界 | 克隆 NeteaseOPD 对局 | 单 GPU，每步 185 毫秒 | 对 ByteRL 51.35% \[50.37, 52.33\]，1 万局预注册 |
| 万智牌 | [Cowling 等](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf) | 2012 | 集成确定化 MCTS、二叉分解 | 40 个确定化各 250 次模拟 | 无训练 | 单 CPU，约 0.2 秒/步 | 只含生物和地；对专家规则 bot 50.5% |
| 万智牌 | [DraftFM](https://arxiv.org/abs/2608.19568)（预印本） | 2026 | 只用卡牌公开属性的选秀模型 | 不涉及 | 模仿 1.49 亿次人类选择 | 训练 2 小时 42 分 | 三个全新系列零样本 50.8–60.4% |
| 万智牌 | [MTG-Causal-RL](https://arxiv.org/abs/2605.06066)（预印本） | 2026 | 带掩码 PPO 加因果价值头 | 只给可见信息 | 稀疏或塑形奖励 | 未说明 | 56 张卡；对手池胜率 12–71%，2 种子各 30 局 |
| 游戏王 | [ygo-agent](https://github.com/sbl1996/ygo-agent) | 2024 | Transformer 加 LSTM，候选打分，PPO 式自博弈 | LSTM 记忆，不看对手信息 | 终局胜负 | 超 1 亿局，约 32 块 4090 跑 5 天 | 只报对随机 98.4% 和对旧版 |
| 宝可梦卡牌 | [PTCG-Bench](https://arxiv.org/abs/2605.29653)（预印本） | 2026 | LLM 加工具调用 | 只给可见状态与合法动作 | 无训练 | API 调用 | Glicko-2 1237–1854；去掉动作掩码 −118 |
| 德扑 | [Cepheus](https://ijcai.org/proceedings/2015/97) | 2015 | CFR+ | 枚举全部信息集 | 自博弈求解 | 4,800 CPU 跑 68 天 | 限注单挑可利用度 0.986 mbb/局 |
| 德扑 | [Libratus](https://noambrown.com/papers/17-Science-Superhuman.pdf) | 2018 | 抽象蓝图加嵌套安全子博弈求解 | 子博弈包含对手全部可能手牌 | 自博弈求解 | 超算中心 | 12 万手 +147 mbb/局，p = 0.0002 |
| 德扑 | [Pluribus](https://noambrown.com/papers/19-Science-Superhuman.pdf) | 2019 | 线性 MCCFR 蓝图加深度受限搜索 | 同上，多人无理论保证 | 自博弈求解 | 64 核 8 天，约 144 美元 | 六人局 1 万手 +48 mbb/局，p = 0.028 |
| 德扑 | [ReBeL](https://arxiv.org/abs/2007.13544) | 2020 | 公共信念状态上的 CFR 加价值网络 | 显式信念（PBS） | 自博弈 | 最多 128 台机器各 8 GPU | 对 Slumbot +45 ± 5；对职业选手 +165 ± 69 |
| 德扑 | [AlphaHoldem](https://arxiv.org/abs/2012.06168) | 2022 | 改进 PPO 端到端 | 不显式处理 | K-Best 自博弈 | 单机约 3 天 | 复现版对 Slumbot +111 mbb/局（10 万手） |
| 斗地主 | [DouZero](https://arxiv.org/abs/2106.06135) | 2021 | DMC 回归 Q(s,a) | 只输入他家手牌的并集 | 终局胜负或得分 | 4 块 1080Ti，数天 | 对 DeltaDou 0.586；Botzone 第一 |
| 斗地主 | [PerfectDou](https://arxiv.org/abs/2203.16406) | 2022 | PPO 加 GAE | 只让价值网络看全局（PTIE） | 得分加完美信息中间奖励 | 880 CPU 加 8 GPU | 对 DouZero 0.543，样本约 1/10 |
| 麻将 | [Suphx](https://arxiv.org/abs/2003.13590)（预印本） | 2020 | 监督初始化加策略梯度 | 特权信息先给策略再逐步撤掉 | 全局奖励预测 | 每个智能体 44 GPU 跑 2 天 | 天凤 10 段，稳定段位 8.74 |

2020 年后的最强结果都来自 RL 或「学到的价值加搜索」，扑克之外几乎没人求均衡。炉石和万智牌的结果仍多是对自家或固定 bot、几百到几千局，口径与 LOCM、STS2 的万局加置信区间差距明显。

## 我们的设计

我们的项目做了两件事：用 Lean 4 写出带 737 条定理的炉石引擎，再在上面迭代了十步 AI。目前最强的是 `pfull-look`：考虑对手回应的确定化搜索，用成对对局学出的全特征胜率来评估局面。它对上一代主力（按对手卡组分开学胜率的版本）胜率 **54.7%**，6400 局，标准误差约 0.6 个百分点（[README](https://github.com/MichaelYang23/Hearthstone/blob/main/README.md)）。

### 引擎与证明

规则写成 Lean 4（交互式定理证明器）里的操作语义：局面加动作，得到新局面，非法动作返回「无」。随机性不是随机数，而是精确有理数概率的分布。机制分六批加入，覆盖嘲讽、圣盾、复生、奥秘、连击、抉择、沉默、过载、发现等。

真实卡牌来自 HearthstoneJSON 的 8342 张可收藏卡，只收录描述能完整匹配模板的 **1054 张**，约 12.6%，「拿不准的一律不收」。为了让证明成立，引擎做了简化：衍生物没有亡语和冲锋，触发器只做「安静」的事，随机效果只有随机伤害法术和发现。

在引擎上证明了以下结论：

- **终止与可判定**：死亡结算一定结束；一回合内动作数有上界，所以「本回合有没有斩杀」可判定。
- **斩杀搜索器**：可靠且完备。原则是「搜索在外面做，证明在里面检查」，35 道斩杀谜题都由内核核对。
- **斩杀概率**：有随机效果时用 expectimax（期望极大）算出精确的最优斩杀概率，如谜题五是 89/108，没有浮点误差。
- **组牌概率**：关键牌带 2 张、先手、第 4 回合前摸到，不换牌 41.8%，最优换牌 54.3%。
- **隐藏信息**：给定一组可能的世界，「一个只依赖观察的策略在每个世界都能斩杀」的搜索可靠且完备；世界还没有概率。
- **元博弈**：对阵表上的纳什均衡、唯一性条件，以及「每格误差 δ 内结论仍成立」的稳健性。

这 737 条定理（另有游戏王 119 条）只依赖 Lean 的三个标准公理，不含 `sorry` 和 `native_decide`。

### AI 阶梯

AI 侧全部标为统计结论。对局用 8 套作者选定的 30 张真实卡组（不是天梯流行卡组），回合上限 89。标准验证是 6400 局（64 种卡组对阵 × 先后手各 50 局），或在相同开局上的成对对局。

| 步骤 | 做法 | 对应的文献方法 | 验证结果 |
| --- | --- | --- | --- |
| 1. 贪心（`greedy`） | 每步试所有合法动作，选做完后线性局面分最高的 | 规则与启发式；同 [García-Sánchez 等](https://arxiv.org/abs/2410.19681)的一步贪心 | 基线 |
| 2. 整回合搜索（`search`） | 把一整回合的动作序列当候选，束宽 12、最多 12 层；随机效果抽 4 次取平均 | 回合级宏动作搜索；同竞赛的剪枝 BFS、Dynamic Lookahead | 对贪心 63.6%（3200 局） |
| 3. 考虑对手（`look`） | 把看不见的牌随机补全；在 1 个世界里生成 12 个整回合计划，放进另外 3 个世界执行，让对手用贪心打一回合，取平均分；结果与预想不符就重算 | PIMC/确定化，加一层「我取最大、对手取平均」的 expectimax；对手模型固定 | 对搜索 58.0%、对贪心 73.5%（各 3200 局），而这两个对手能看到奥秘和牌序 |
| 4. 调权重（`tuned-`） | 每套牌 19 个权重逐个爬山；新旧权重打成对对局，差值超过 2.5 倍标准误差才接受 | 自博弈参数优化；同 García-Sánchez 等的进化调权 | 搜索 AI 56.9%（16000 局）；look AI 51.3%（8000 局） |
| 5. 推断卡组（`infer-`） | 对 8 种候选卡组做贝叶斯后验，按后验抽卡组再补全 | 对手建模与卡组先验确定化；同 [Bursztein](https://elie.net/static/files/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods-paper.pdf)、Rubin | 第 4 回合真卡组后验平均 95.3%，但胜率只有 50.9%，在误差内 |
| 6. 学胜率、往后看（`value-`、`ahead`） | 35 个特征的逻辑回归，标签是最后输赢，学了两代（近似策略迭代）；`ahead` 再搜自己下一回合 | 蒙特卡洛价值估计加深度受限搜索；同 Świechowski 等的价值网络、TD-Gammon 的两层搜索 | 对 look：学胜率 51.6%，往后看 54.4%，两者合用 54.6% |
| 7. 按对手分开学（`mvalue-`） | 每对「我的卡组 × 对手卡组」一个模型，共 128 个，向只按自己卡组学的模型收缩 | 对阵相关的价值模型；ByteDance 按职业分模型多 6.5 点 | 对只按自己卡组学的对照 52.8%，按 89 回合重学后 54.2% |
| 8. 奥秘猎人诊断 | 学到的胜率让奥秘猎人变差 3.2 ± 1.1 点；搜索在利用反号系数（224 个里 52 个反号）；加符号约束也没修好 | 评估函数被搜索利用；同 AAIA'17 的分布漂移、掼蛋的「预测–优化鸿沟」 | 负面结果，完整记录 |
| 9. 回合上限 60 → 89 | 改成和真实游戏一致 | 工程修正 | 中速战士对控制战士的平局从 4.7% 降到 0 |
| 10. 成对学胜率（`pvalue-`、`pfull-`） | 在分支点让同一局面走两种计划（第 1 名对随机的第 2–8 名），用同一串随机数各打到底；用 Bradley–Terry 成对逻辑回归学「哪支更好」 | 比较训练与偏好学习（Tesauro、Runarsson & Lucas、DeepChess），加共同随机数降方差 | `pfull-look` 对 `mvalue-look` 54.7%（约 7.5 个标准误差）、对 `look` 56.2%；奥秘猎人 +8.9 ± 1.3 |

最清楚的经验来自第 5 到第 10 步：推断很准但不涨胜率，预测更准的模型不一定打得更好。成对学习只有 13.8% 的分支结果不同、预测终局更差，打得却最好。这与 TD-Gammon「选动作只需相对准确」的论点一致。

### 元博弈与规模

8 套牌对阵表由推断版 look 打出，每对 1000 局。Lean 证明圣盾骑士打赢其他七套（最小领先 61.0%），唯一均衡是只带圣盾骑士，且每格误差在 1/10 内仍成立。每格误差的统计界（Hoeffding 不等式）只在 README 里论证，没有形式化；这张表也没用后来更强的 AI 重做。

规模很小。学习数据 1.28 万到 3.84 万局，成对学习 266,688 对；按笔记粗算，全部模拟在两三百万局量级，大多来自调参。每个实验在四核 CPU 上跑几分钟到一小时。

### 在文献中的位置

方法上，最强 AI 相当于 2017–2020 年炉石学术搜索智能体的水平线：确定化搜索，加手写或学到的线性评估。结构上它和 [Rubin 2026](https://arxiv.org/abs/2609.06816) 的 LOCM 智能体几乎同构：按卡组先验补全世界、推演对手一次回应、叶子用学到的价值。区别是我们只用 3 个世界，价值是逻辑回归而非神经网络。

评估纪律接近 2024–2026 年 LOCM 和 STS2 的标准：每个结论数千局、报标准误差、成对比较，挑选过的改法只当诊断。形式化证明这一侧，在笔记调研的卡牌 AI 文献里没有见到同类。

## 和文献相比的差距与下一步

和文献相比，我们在规则正确性和评估严谨性上占优，但 AI 本身有六项明显差距。

| 差距 | 我们 | 文献的做法 |
| --- | --- | --- |
| 没有神经网络或策略网络 | 35 个特征的逻辑回归，候选由束搜索给出 | 2020 年后的强智能体几乎都是神经网络：实体 Transformer、给合法候选打分（AlphaDefect、ygo-agent、DouZero） |
| 没有外部对照 | 只和自家 AI 比，没有人类对局 | 对 Silverfish、竞赛冠军、ByteRL、人类主播或天梯 |
| 卡池和卡组 | 1054 张可表示的卡，8 套自选卡组 | ByteDance 350 多张但只有 3 职业；酒馆战棋覆盖全部 978 个对象；AlphaDefect 覆盖游戏全部内容 |
| 算力和数据 | 四核 CPU，学习用几万局 | ByteDance 24 块 V100 加 5,856 核；AlphaDefect 142 亿个决策 |
| 对手模型与隐藏信息 | 对手回应用贪心和旧局面分；只补全 3 个世界；`search` 和 `greedy` 基线偷看真实牌序 | Rubin 最多 384 个世界、约 32 个饱和；PokaiTrainer、Obscuro 压缩或采样信念 |
| 引擎保真度 | 没和真实客户端对拍；随机效果只有两类 | AlphaDefect 直接跑游戏程序集；Spire Mentor 每步锁步对拍，一致率 99.4–100% |

另一个结构性限制是证明和 AI 的连接是局部的。模拟器里找斩杀用的是有步数上限的近似搜索（4 步、3000 个局面），而不是被证明完备的判定。

建议按优先级排列如下：

| 优先级 | 建议 | 借鉴 | 怎么验证 |
| --- | --- | --- | --- |
| 1 | 建外部对照和固定基准：预注册种子、万局级对局、Wilson 区间；再训练一个专打我们的「剥削者」。若卡牌覆盖允许，搬入竞赛预组卡组，复现一个 Dynamic Lookahead 式基线，并找人类小样本试打 | [Rubin](https://arxiv.org/abs/2609.06816)、[Haluška & Schmid](https://arxiv.org/abs/2404.16689)、[Hearthstone AI Competition](https://hearthstoneai.github.io) | 对基线胜率；被剥削后的胜率 |
| 2 | 把成对学习做完整：成对数据按对手分开学、多学几代、在搜索实际比较的局面上做 TD；每个改动跑多个训练种子 | TD-Gammon；[掼蛋多种子教训](https://arxiv.org/abs/2610.29411) | 各种子分别 6400 局，报合并区间 |
| 3 | 用特权信息造标签：模拟器知道对手手牌和牌序，训练时用「看穿」的推演结果作目标，部署时只用公开特征；同时审计补全世界的随机数是否独立于真实对局，并让 `search` 基线也补全隐藏信息 | [PerfectDou](https://arxiv.org/abs/2203.16406)、[桥牌基线](https://arxiv.org/abs/2406.10306)、[Ma & Wang 的泄漏教训](https://arxiv.org/abs/2610.33845) | 成对对局比较新旧标签 |
| 4 | 加大世界数并按后验加权：look 只用 3 个世界，此前只在 1280 局、误差 1.4 点下比较过；再给 `Hidden.lean` 的世界加概率 | [Rubin](https://arxiv.org/abs/2609.06816)、[PokaiTrainer](https://arxiv.org/abs/2608.29197) | 6400 局重测 3、8、16、32 个世界 |
| 5 | 小型神经网络给候选计划打分：在束搜索给出的候选上训练 DouZero 式 Q(s, 计划) 或指针打分。若 Lean 模拟器太慢，另写快速引擎，并以 Lean 引擎为规格逐步对拍 | [DouZero](https://arxiv.org/abs/2106.06135)、[AlphaDefect](https://arxiv.org/abs/2611.31076)、[Spire Mentor](https://github.com/tfriedel/spire-mentor) | 对 `pfull-look` 6400 局 |
| 6 | 扩卡池与随机效果（随机战吼、未知牌序抽牌），用真实对局日志做差分测试，用最强 AI 重做 8 套牌对阵表，并把 Hoeffding 误差界形式化 | README 自列的下一步 | 新机制下定理重新检查；对阵表稳健性定理 |

前三项成本低，直接建在现有优势上；第 5 项是缩小与 2020 年后文献差距的主要一步，但需要先解决模拟速度。

## 参考文献

以下来源都在研究笔记中实际打开过，按章节分组。

### 概述、杀戮尖塔与其他构筑类游戏

- Chen, Yu, Komiyama，2026，[AlphaDefect: Expert-Level AI for Slay the Spire 2](https://arxiv.org/abs/2611.31076)，arXiv 预印本 2611.31076（全文：[alphaXiv](https://www.alphaxiv.org/abs/2611.31076)）
- AlphaSignal，2026，[AlphaDefect Crushes Slay the Spire 2 With an 80% Win Rate](https://alphasignal.ai/paper/alphadefect-crushes-slay-the-spire-2-with-an-80-win-rate)，网站摘要
- Wang, Guo, Jin, Qiao, Wu, Liu，2026，[What an RL agent relearns, retains and overlooks when its world is patched](https://arxiv.org/abs/2611.37737)（SpireZero），arXiv 预印本 2611.37737
- Chen, Xie，2026，[Zero-Search Reinforcement Learning for Slay the Spire 2 with Failure-Driven Restarts](https://arxiv.org/abs/2611.12088)，arXiv 预印本 2611.12088
- Friedel，2026，[Spire Mentor](https://github.com/tfriedel/spire-mentor)（README），GitHub
- Ou, Chen，2026，[AI systems are improving rapidly at Slay the Spire and its sequel](https://epoch.ai/publications/ai-systems-are-improving-rapidly-at-slay-the-spire-and-its-sequel)，Epoch AI 报告
- Lowe, Keemink，2026，[SpireBench](https://arxiv.org/abs/2610.12596)，arXiv 预印本 2610.12596
- xaved88, Typhi，2024，[Bottled AI（胜率页）](https://github.com/xaved88/bottled_ai/blob/main/docs/winrates.md)，GitHub
- Chan，2026，[AscensionAI Technical Writeup v0.8.1](https://justinochan.github.io/AscensionAI/AscensionAI_Technical_Writeup.pdf)，技术报告
- Fisher，2014，[Provincial: Dominion AI](https://graphics.stanford.edu/~mdfisher/DominionAI.html)，个人主页
- Halawi, Sarmasi, Saltzen, McCoy，2024，[Dominion: A New Frontier for AI Research](https://arxiv.org/abs/2405.06846)，arXiv 预印本 2405.06846
- Periasami, Gupta, Cheng, Rosales，2026，[Reinforcement Learning for the Game of Balatro: A Fast Simulator and Two-Policy Training Approach](https://arxiv.org/abs/2610.39049)，arXiv 预印本 2610.39049

### 炉石传说

- Zhang, Buro，2017，[Improving Hearthstone AI by Learning High-Level Rollout Policies and Bucketing Chance Node Events](https://skatgame.net/mburo/ps/cig17-hsai.pdf)，IEEE CIG 2017
- Świechowski, Tajmajer, Janusz，2018，[Improving Hearthstone AI by Combining MCTS and Supervised Learning Algorithms](https://arxiv.org/abs/1808.04794)，IEEE CIG 2018
- Valkenberg，2019，[Approaching Hearthstone as a Combinatorial Multi-Armed Bandit Problem](https://project.dke.maastrichtuniversity.nl/games/files/msc/Valkenberg_Thesis.pdf)，马斯特里赫特大学硕士论文
- García-Sánchez, Tonda, Fernández-Leiva, Cotta，2020，[Optimizing Hearthstone agents using an evolutionary algorithm](https://arxiv.org/abs/2410.19681)，Knowledge-Based Systems 188
- Dockhorn, Mostaghim，2018–2020，Hearthstone AI Competition [网站](https://hearthstoneai.github.io)与 [2020 结果幻灯片](https://hearthstoneai.github.io/files/slides/2020-Results-Hearthstone-AI-Competition.pdf)，竞赛网站
- Xiao, Zhang, Huang, Huang, Chen, Sun，2023，[Mastering Strategy Card Game (Hearthstone) with Improved Techniques](https://arxiv.org/abs/2303.05197)，IEEE CoG 2023
- Xia, Yang, Ruan, Xing, Xu，2023，[Cardsformer: Grounding Language to Learn a Generalizable Policy in Hearthstone](https://ebooks.iospress.nl/doi/10.3233/FAIA230581)，ECAI 2023
- Xia, Fang, Guo, Du, Xu，2025，[Integrating Large Language Models with Reinforcement Learning for Generalization in Strategic Card Games](https://aamas.csc.liv.ac.uk/Proceedings/aamas2025/pdfs/p2795.pdf)，AAMAS 2025 扩展摘要
- Ma, Wang，2026，[Build, Don't Play: Self-Improving LLM Research Agents Develop a Hearthstone Battlegrounds AI That Rivals Top Players](https://arxiv.org/abs/2610.33845)，arXiv 预印本 2610.33845
- Bursztein，2016，[I am a legend: hacking Hearthstone using statistical learning methods](https://elie.net/static/files/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods-paper.pdf)，IEEE CIG 2016
- Janusz, Tajmajer, Świechowski，2017，[Helping AI to Play Hearthstone: AAIA'17 Data Mining Challenge](https://arxiv.org/abs/1708.00730)，FedCSIS 2017
- Fontaine, Lee, Soros, de Mesentier Silva, Togelius, Hoover，2019，[Mapping Hearthstone Deck Spaces through MAP-Elites with Sliding Boundaries](https://arxiv.org/abs/1904.10656)，GECCO 2019
- de Mesentier Silva, Canaan, Lee, Fontaine, Togelius, Hoover，2019，[Evolving the Hearthstone Meta](https://arxiv.org/abs/1907.01623)，IEEE CoG 2019
- Kowalski, Miernik，2023，[Summarizing Strategy Card Game AI Competition](https://arxiv.org/abs/2305.11814)，IEEE CoG 2023
- Xi, Zhang, Xiao, Huang, Deng, Liang, Chen, Sun，2023，[Mastering Strategy Card Game (Legends of Code and Magic) via End-to-End Policy and Optimistic Smooth Fictitious Play](https://arxiv.org/abs/2303.04096)，arXiv 预印本 2303.04096
- Haluška, Schmid，2024，[Learning to Beat ByteRL: Exploitability of Collectible Card Game Agents](https://arxiv.org/abs/2404.16689)，AAMAS 2024 ALA 研讨会
- Rubin，2026，[Unsound Search with Policy and Value Networks in Legends of Code and Magic](https://arxiv.org/abs/2609.06816)，arXiv 预印本 2609.06816

### 万智牌、游戏王和其他集换式卡牌游戏

- Cowling, Ward, Powley，2012，[Ensemble Determinization in Monte Carlo Tree Search for the Imperfect Information Card Game Magic: The Gathering](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf)，IEEE TCIAIG 4(4)
- Forge 项目，年份未标，[Forge wiki: AI](https://github.com/Card-Forge/forge/wiki/ai)，GitHub
- Ward, Mills, Brooks, Khakhalin, Troha，2021，[AI solutions for drafting in Magic: the Gathering](https://arxiv.org/abs/2009.00655)，IEEE CoG 2021
- Bertram, Fürnkranz, Müller，2021，[Predicting Human Card Selection in Magic: The Gathering with Contextual Preference Ranking](https://arxiv.org/abs/2105.11864)，IEEE CoG 2021
- Bertram, Fürnkranz, Müller，2024，[Learning With Generalised Card Representations for Magic: The Gathering](https://arxiv.org/abs/2407.05879)，IEEE CoG 2024
- Bertram，2025，[UrzaGPT: LoRA-Tuned Large Language Models for Card Selection in Collectible Card Games](https://arxiv.org/abs/2508.08382)，arXiv 预印本 2508.08382
- Ward，2026，[DraftFM: A Foundation Model for Day-Zero Drafting in Magic: The Gathering](https://arxiv.org/abs/2608.19568)，arXiv 预印本 2608.19568
- da Costa Cunha, Liu, French, Mian，2026，[Causal Reinforcement Learning for Complex Card Games: A Magic The Gathering Benchmark](https://arxiv.org/abs/2605.06066)，arXiv 预印本 2605.06066
- loopflowstudio，2026，[manabot v0.3.2](https://pypi.org/project/manabot/)，PyPI（未经同行评审）
- Stocks，年份未标，[mage-bench: About](https://mage-bench.pages.dev/docs/about)，项目网站
- Churchill, Biderman, Herrick，2021，[Magic: The Gathering is Turing Complete](https://arxiv.org/abs/1904.09828)，FUN 2021
- Nicolosi, Pisciotta, Bresolin，2026，[Deciding winning strategies in Yu-Gi-Oh! TCG is hard](https://arxiv.org/abs/2603.02863)，arXiv 预印本 2603.02863
- Fluorohydride 等，年份未标，[ygopro-core](https://github.com/Fluorohydride/ygopro-core)，GitHub
- IceYGO，年份未标，[WindBot](https://github.com/IceYGO/windbot)，GitHub
- Hastur（sbl1996），2024，[ygo-agent](https://github.com/sbl1996/ygo-agent)，GitHub
- Konami，2024，[遊戯王 マスターデュエル × AI プロジェクト](https://www.konami.com/games/corporate/ja/news/topics/20240205ai/)，官方新闻
- Hua, Sun, Huang, Gao, Wang, Yang，2026，[PTCG-Bench: Can LLM Agents Master Pokémon Trading Card Game?](https://arxiv.org/abs/2605.29653)，arXiv 预印本 2605.29653
- The Pokémon Company、Kaggle，2026，[Pokémon TCG AI Battle Challenge](https://ptcg-abc.pokemon.co.jp/?lang=en)，官方页面
- Anyscale（转述 Riot 的 Kasper 演讲），2022，[Riot Games and deep reinforcement learning in gaming](https://www.anyscale.com/blog/riot-games-and-deep-reinforcement-learning-in-gaming)，博客
- gamebiz（报道 Cygames 的 Sato 演讲），2016，[CEDEC 2016《影之诗》AI 演讲报道](https://gamebiz.jp/news/168152)，新闻

### 德州扑克与不完全信息博弈

- Zinkevich, Johanson, Bowling, Piccione，2007，[Regret Minimization in Games with Incomplete Information](https://proceedings.nips.cc/paper_files/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf)，NIPS 2007
- Tammelin, Burch, Johanson, Bowling，2015，[Solving Heads-Up Limit Texas Hold'em](https://ijcai.org/proceedings/2015/97)，IJCAI 2015
- Moravčík 等，2017，[DeepStack: Expert-level artificial intelligence in heads-up no-limit poker](https://arxiv.org/abs/1701.01724)，Science 356
- Brown, Sandholm，2017，[Safe and Nested Subgame Solving for Imperfect-Information Games](https://arxiv.org/abs/1705.02955)，NIPS 2017
- Brown, Sandholm，2018，[Superhuman AI for heads-up no-limit poker: Libratus beats top professionals](https://noambrown.com/papers/17-Science-Superhuman.pdf)，Science 359
- Brown, Sandholm，2019，[Superhuman AI for multiplayer poker](https://noambrown.com/papers/19-Science-Superhuman.pdf)，Science 365
- Brown, Bakhtin, Lerer, Gong，2020，[Combining Deep Reinforcement Learning and Search for Imperfect-Information Games](https://arxiv.org/abs/2007.13544)（ReBeL），NeurIPS 2020
- Schmid 等，2023，[Student of Games](https://arxiv.org/abs/2112.03178)，Science Advances
- Zhao, Yan, Li, Li, Xing，2022，[AlphaHoldem](https://pi.cs.tsinghua.edu.cn/lab/people/jlxing/zh/publication/featured02-aaai-2022/)，AAAI 2022（课题组主页）
- Li, Xu, Zhao, Wu, Xing，2020，[OpenHoldem](https://arxiv.org/abs/2012.06168)，arXiv 2012.06168
- Perolat 等，2022，[Mastering the Game of Stratego with Model-Free Multiagent Reinforcement Learning](https://arxiv.org/abs/2206.15378)，Science
- Long, Sturtevant, Buro, Furtak，2010，[Understanding the Success of Perfect Information Monte Carlo Sampling in Game Tree Search](https://cdn.aaai.org/ojs/7562/7562-13-11092-1-2-20201228.pdf)，AAAI-10
- Cowling, Powley, Whitehouse，2012，[Information Set Monte Carlo Tree Search](https://eprints.whiterose.ac.uk/75048/1/CowlingPowleyWhitehouse2012.pdf)，IEEE TCIAIG 4(2)
- Zhang, Sandholm，2026，[General search techniques without common knowledge for imperfect-information games, and application to superhuman Fog of War chess](https://arxiv.org/abs/2506.01242)，arXiv 预印本 2506.01242
- Yu，2026，[PokaiTrainer: Scaling Equilibrium Search to Competitive Pokémon VGC](https://arxiv.org/abs/2608.29197)，arXiv 预印本 2608.29197
- Provost, Ilenic, Solinas, Beardsell，2026，[GTO Wizard Benchmark](https://arxiv.org/abs/2603.23660)，arXiv 预印本 2603.23660

### 其他卡牌游戏与通用方法

- Zha 等，2021，[DouZero: Mastering DouDizhu with Self-Play Deep Reinforcement Learning](https://arxiv.org/abs/2106.06135)，ICML 2021
- Yang, Liu 等，2022，[PerfectDou: Dominating DouDizhu with Perfect Information Distillation](https://arxiv.org/abs/2203.16406)，NeurIPS 2022
- Lu, Zhao, Zhao, Zhou, Li，2022，[DanZero: Mastering GuanDan Game with Reinforcement Learning](https://arxiv.org/abs/2210.17087)，arXiv 2210.17087（据后续论文为 CoG 2023）
- Zhao, Lu, Zhao, Zhou, Li，2023，[DanZero+: Dominating the GuanDan Game through Reinforcement Learning](https://arxiv.org/abs/2312.02561)，arXiv 2312.02561（据后续引用为 IEEE ToG 2024）
- Zou, Yuan, Song, Liu, Wang，2026，[The Predictive–Optimization Gap in GuanDan Self-Play](https://arxiv.org/abs/2610.29411)，arXiv 预印本 2610.29411
- Li 等，2020，[Suphx: Mastering Mahjong with Deep Reinforcement Learning](https://arxiv.org/abs/2003.13590)，arXiv 预印本 2003.13590
- Lu, Li，2024，[Mahjong AI Competition: Exploring AI Application in Complex Real-World Games](https://ijcai.org/proceedings/2024/1020)，IJCAI-24 Demo
- Kita, Koyamada, Yamaguchi, Ishii，2024，[A Simple, Solid, and Reproducible Baseline for Bridge Bidding AI](https://arxiv.org/abs/2406.10306)，IEEE CoG 2024
- Dali，2022，[Ben（桥牌引擎）](https://github.com/lorserker/ben)，GitHub
- Imperial College London，2022，[AI-based Imperial research beats world bridge champions](https://www.imperial.ac.uk/news/235238/ai-based-imperial-research-beats-world/)（NooK），新闻
- LessWrong 作者，年份未标，[So has AI conquered Bridge?](https://www.lesswrong.com/posts/yHxmJch8dJoH6dwwz/so-has-ai-conquered-bridge)，博客
- Bard 等，2020，[The Hanabi Challenge: A New Frontier for AI Research](https://arxiv.org/abs/1902.00506)，Artificial Intelligence
- Hu, Foerster，2020，[Simplified Action Decoder for Deep Multi-Agent Reinforcement Learning](https://arxiv.org/abs/1912.02288)，ICLR 2020
- Antonoglou, Schrittwieser, Ozair, Hubert, Silver，2022，[Planning in Stochastic Environments with a Learned Model](https://iclr.cc/virtual/2022/poster/6832)，ICLR 2022
- Schrittwieser，2022，[Planning in Stochastic Environments with a Learned Model（博客）](https://www.julian.ac/blog/2022/05/15/planning-in-stochastic-environments-with-a-learned-model)，个人博客
- Danihelka, Guez, Schrittwieser, Silver，2022，[Policy improvement by planning with Gumbel](https://iclr.cc/virtual/2022/poster/6418)，ICLR 2022
- Haile，2026，[SkyNet: Belief-Aware Planning in Partially Observable Stochastic Games](https://arxiv.org/abs/2603.27751)，arXiv 预印本 2603.27751
- Zha 等，2020，[RLCard: A Platform for Reinforcement Learning in Card Games](https://github.com/datamllab/rlcard)，IJCAI 2020（GitHub）
- Lanctot 等，2019，[OpenSpiel: A Framework for Reinforcement Learning in Games](https://arxiv.org/abs/1908.09453)，arXiv 1908.09453
- Nishimori 等，2026，[Mahjax: A GPU-Accelerated Mahjong Simulator for Reinforcement Learning in JAX](https://arxiv.org/abs/2605.20577)，arXiv 预印本 2605.20577
- Wang 等，2025，[Can Large Language Models Master Complex Card Games?](https://arxiv.org/abs/2509.01328)，NeurIPS 2025
- Tesauro，1988，[Connectionist Learning of Expert Preferences by Comparison Training](https://proceedings.neurips.cc/paper/1988/hash/a8baa56554f96369ab93e4f3bb068c22-Abstract.html)，NIPS 1988
- Tesauro，1995，[Temporal Difference Learning and TD-Gammon](https://bkgm.com/articles/tesauro/tdl.html)，Communications of the ACM 38(3)
- Runarsson, Lucas，2014，[Preference Learning for Move Prediction and Evaluation Function Approximation in Othello](https://repository.essex.ac.uk/9047/)，IEEE TCIAIG 6(3)
- David, Netanyahu, Wolf，2016，[DeepChess: End-to-End Deep Neural Network for Automatic Learning in Chess](https://arxiv.org/abs/1711.09667)，ICANN 2016

### 我们的设计

- 本项目，2026，[Hearthstone × Lean 4 README](https://github.com/MichaelYang23/Hearthstone/blob/main/README.md)，GitHub 仓库 main 分支
