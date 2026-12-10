# 扑克（德州扑克）AI 与由此发展出的不完全信息博弈通用方法（截至 2026-12）

> 说明：本笔记用于中文卡牌游戏 AI 文献综述。每条"Cited Findings"都来自本次实际打开过的页面或 PDF 全文。arXiv 论文是通过 alphaXiv 全文服务读取的，链接统一给 arXiv abs 页。没有打开原文、只见过搜索摘要或二手引用的内容，一律放在 Gaps 里，或注明"未核实"。
>
> 单位约定：mbb/g（或 mbb/hand）指每手牌千分之一大盲。1 bb/100 = 10 mbb/hand（[PokerSkill 附录 A](https://arxiv.org/abs/2605.30094)）。各论文"±"的含义并不统一，有的是 1 SD，有的是 1 SE，有的是 95% CI，下文逐条注明。

## 一、博弈论求解路线（离线）：CFR 家族如何把限注德扑"基本解出"

### Takeaway
CFR 把整局博弈的 regret 拆成每个信息集上的"反事实 regret"，再在每个信息集上独立做 regret matching。这样，平均策略在两人零和博弈中以 O(1/√T) 收敛到 Nash 均衡，内存只与信息集数量成正比。

后续改进主要沿两条线：
- 降低每次迭代的代价：MCCFR 用采样，只遍历部分树。
- 加快收敛：CFR+ 用 regret-matching+，加上交替更新和加权平均。

再配合卡牌抽象和动作抽象，2015 年 Cepheus 在 4800 个 CPU 上跑约 900 core-years，把单挑限注德扑（HULHE）解到 0.986 mbb/g 的可利用度，即"基本解出"。

这条路线成立的根本前提有两个：一是 two-player zero-sum，二是信息集可以枚举或抽象后能存下。

### Cited Findings

**CFR（Zinkevich, Johanson, Bowling, Piccione, "Regret Minimization in Games with Incomplete Information", NIPS 20, 2007, pp. 1729–1736）**（来源：[NIPS 2007 PDF](https://proceedings.nips.cc/paper_files/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf)）
- 理论：
  - Theorem 3：总体 regret 不超过各信息集"即时反事实 regret"之和。
  - Theorem 4：每个信息集用 regret matching 时，regret 上界为 Δ·√|A|/√T 量级。
- 规模：
  - 抽象：10-bucket 的 limit hold'em 抽象，约 1.65×10^12 个游戏状态、5.73×10^7 个信息集。
  - 原游戏：约 9.17×10^17 个状态、3.19×10^14 个信息集。
- 采样与算力：
  - chance-sampled 变体每次迭代只访问 18,496 个状态。
  - 2×10^9 次迭代，4 个 CPU 上不到 14 天。
  - 结果在抽象博弈内的可利用度为 2.2 mb/h。
- 对局：CFR8 对 2006 年 AAAI 比赛程序，分别赢 Hyperborean +106、BluffBot +170、Monash +746、Teddy +517 mb/h。交叉表的显著性精度为 2 mb/h。

**MCCFR（Lanctot, Waugh, Zinkevich, Bowling, "Monte Carlo Sampling for Regret Minimization in Extensive Games", NIPS 22, 2009, pp. 1078–1086）**（来源：[NIPS 2009 PDF](https://proceedings.nips.cc/paper_files/paper/2009/file/00411460f7c92d2124a67ea0f4cb5f85-Paper.pdf)）
- 两种采样方式：
  - outcome sampling：每次迭代只采一条 history。
  - external sampling：采样对手和 chance 的动作，遍历自己的全部动作。
- 例子：Goofspiel 中，MCCFR 只需数百万节点，原始 CFR 需 25 亿节点。
- 比较：
  - external sampling 的理论界最紧。
  - outcome sampling 在 Latent Tic-Tac-Toe 上反而不如 CFR。

**CFR+（Tammelin, "Solving Large Imperfect Information Games Using CFR+", arXiv 1407.5042, 2014）**（来源：[arXiv](https://arxiv.org/abs/1407.5042)）
- 三处改动：
  - regret-matching+：把累计 regret 截断在 0。
  - 采用 vector-form 的交替更新（alternating updates）。
  - 平均策略按 max(T−d, 0) 加权。
- 效果：比 CFR 快一个数量级以上，regret 也更易压缩。

**Cepheus（Tammelin, Burch, Johanson, Bowling, "Solving Heads-Up Limit Texas Hold'em", IJCAI 2015, pp. 645–651）**（来源：[IJCAI 2015](https://ijcai.org/proceedings/2015/97)）
- 规模：HULHE 超过 10^14 个信息集，按花色同构去重后仍超过 10^13。
- 算力：CFR+ 在 4800 个 CPU 上运行 68 天，约 900 core-years。
- 存储：262 TiB 压缩到 10.9 TiB，全树切成 110,565 个子博弈分布存储。
- 结果：可利用度 0.986 mbb/g。
- "基本解出"（essentially solved）的定义是：一个 Nash 近似，并且论证它的近似误差相对于博弈本身的随机性已经足够小。

**抽象的作用（以 Libratus 为例）**（来源：[Libratus PDF](https://noambrown.com/papers/17-Science-Superhuman.pdf)）
- 第三轮 5,500 万种手牌被聚成 250 万个 bucket。
- 第四轮 24 亿种手牌被聚成 125 万个 bucket。
- 蓝图策略在抽象博弈上用 MCCFR 计算，加剪枝后约提速 3 倍。

### Inferences
- CFR 的可扩展性取决于"信息集数 × 每个信息集的动作数"能否存进内存或磁盘。限注德扑原始信息集约 3×10^14，靠压缩和分布式存储就能直接解出；无限注德扑必须抽象，或改用实时搜索（见第二节）。
- 卡牌抽象之所以在扑克里有效，是因为手牌价值主要由"相对牌力"这一低维量决定，相似牌力的手牌可以放进同一个 bucket。炉石和万智牌的手牌价值依赖卡牌之间的组合与 combo，很难找到一个低维的牌力度量来做 bucketing。
- 本项目若想离线求解炉石的某个子问题（例如固定卡组、残局谜题），CFR 系列只适用于能枚举信息集的小型子博弈。

### Gaps
- Bowling et al., "Heads-up limit hold'em poker is solved", Science 347(6218):145–149 (2015)：本次 PDF 链接返回 404。其中"一生对局 / 95% 置信度下不可区分"的定义，以及"庄家位（dealer）有正期望"的结论，只见于搜索摘要，**未核实**。这里的卷期页码取自 PokaiTrainer 参考文献（二手）。
- CFR 原论文没有单独发布代码，本次也未查是否有官方实现。
- Linear CFR / DCFR（Brown & Sandholm, AAAI 2019）只见于 PokaiTrainer 的引用，本次没有打开原文。

## 二、实时搜索路线：DeepStack、Libratus、安全子博弈求解、深度受限求解、Pluribus

### Takeaway
无限注德扑（HUNL）大约有 10^160 个决策点（按 DeepStack 的说法），无法离线求解。2017 年出现了两条突破思路：
- **DeepStack：continual re-solving。** 每步只求解一个深度受限的 lookahead 子树，叶子上用神经网络估计 counterfactual value。只需追踪自己的 range 和对手的 counterfactual values，就能安全地重新求解。
- **Libratus：蓝图加嵌套安全子博弈求解。** 先算一个抽象的蓝图（blueprint），从第三轮起在线对子博弈做 safe/nested solving，不再用卡牌抽象。

这两者共同说明，在不完全信息博弈里"边下边算"也可以有安全性保证。代价是子博弈必须包含对手在当前公共状态下所有可能的私有状态（range），并通过 gadget 约束对手的替代价值。

2018 年的深度受限求解（Modicum）让对手在叶子处从 k 个延续策略中选一个，大幅降低了算力需求。2019 年 Pluribus 把这套方法用于 6 人局，只用 1 台 64 核服务器训练 8 天，就击败了顶尖职业选手，但多人博弈没有理论保证。

### Cited Findings

**DeepStack（Moravčík et al., "DeepStack: Expert-level artificial intelligence in heads-up no-limit poker", Science 356:508–513, 2017）**（来源：[arXiv 1701.01724](https://arxiv.org/abs/1701.01724)）
- 机制：
  - continual re-solving：只保留自己的 range 和对手的 counterfactual values，每次行动重新求解。
  - 深度受限 lookahead，叶子用学到的 counterfactual value network 估值。网络为 7 层 × 500 PReLU 单元，输入是 1,000-bucket 的双方 range，输出层带"零和"约束。
  - sparse lookahead tree 只考虑 fold、call、2–3 种下注和 all-in。
- 规模：深度限制把约 10^160 个决策点降到约 10^17，每次重新求解的子博弈约 10^7。求解器为 CFR-D gadget 加 CFR/CFR+ 混合。
- 训练数据与算力：
  - turn 网络：在 6,144 个 CPU 核上生成 1,000 万局，超过 175 core-years。
  - flop 网络：在 20 块 GPU 上生成 100 万局，约半个 GPU-year。
  - 每个网络在单 GPU 上训练约 2 天。
- 对局速度：GTX 1080 上每步不到 5 秒，平均 3.0 秒。
- 评估：
  - 对手是 33 名国际扑克联合会（IFP）职业选手，其中 11 人完成了 3,000 局，共 44,852 手。用 AIVAT 降方差。
  - LBR（local best response）无法利用 DeepStack，例如 −428 ± 87；基于抽象的程序则被 LBR 利用超过 3,000 mbb/g。

**Libratus（Brown & Sandholm, "Superhuman AI for heads-up no-limit poker: Libratus beats top professionals", Science 359:418–424, 2018, doi:10.1126/science.aao1733）**（来源：[PDF](https://noambrown.com/papers/17-Science-Superhuman.pdf)）
- 三个模块：
  1. 蓝图：抽象加 MCCFR，带剪枝。
  2. 第三轮起的嵌套安全子博弈求解，不使用卡牌抽象。
  3. self-improver：每晚把对手常用、但不在抽象树内的下注尺度加入蓝图。
- 比赛：
  - 2017 年 1 月，20 天共 120,000 手，对手为 Jason Les、Dong Kim、Daniel McCauley、Jimmy Chou。
  - Libratus 赢 147 mbb/game，显著性 99.98%（p = 0.0002），并且单独击败每一位选手。
- 算力：使用 Pittsburgh Supercomputing Center（XSEDE）的资源。本次没有在正文找到精确的 core-hours。
- 代码：不公开，理由是"risk associated with releasing the code outweighs the benefits"；补充材料中有伪代码。

**安全与嵌套子博弈求解（Brown & Sandholm, "Safe and Nested Subgame Solving for Imperfect-Information Games", NIPS 2017）**（来源：[arXiv 1705.02955](https://arxiv.org/abs/1705.02955)）
- 不安全（unsafe）求解假设对手按蓝图分布到达子博弈，因此可被利用。
- 安全的做法有三种：Resolve、Maxmargin、Reach。Reach 会把对手此前犯错送出的"礼物"（gift）计入可放宽的约束。
- 嵌套求解用于处理对手的离树下注：可利用度从 action translation 的 1,465 mbb/h 降到约 119 mbb/h。

**深度受限求解 / Modicum（Brown, Sandholm, Amos, "Depth-Limited Solving for Imperfect-Information Games", NeurIPS 2018）**（来源：[arXiv 1805.08195](https://arxiv.org/abs/1805.08195)）
- 机制：在深度限制的叶子处，对手可以从 k 个延续策略中任选其一（多值状态），而不是给叶子一个单值。
- 算力：Modicum 训练只用 700 core-hours、16 GB 内存，运行在 4 核 CPU 上。
- 对局（95% CI）：赢 Baby Tartanian8 6 ± 5、赢 Slumbot 11 ± 9 mbb/g。
- 对比：Baby Tartanian8 约 2M core-hours、18 TB；Slumbot 约 250k core-hours、2 TB。

**Pluribus（Brown & Sandholm, "Superhuman AI for multiplayer poker", Science 365:885–890, 2019, doi:10.1126/science.aay2400）**（来源：[PDF](https://noambrown.com/papers/19-Science-Superhuman.pdf)）
- 蓝图：MCCFR（Linear MCCFR）在 64 核服务器上跑 8 天，约 12,400 core-hours，内存小于 512 GB，按云价格约 $144。
- 对局方式：第一轮下注只用蓝图，之后用 k = 4 个延续策略做实时深度受限搜索。对局时只用 2 颗 Intel Haswell E5-2695 v3 CPU，内存小于 128 GB。
- 5 人 + 1 AI：12 天共 10,000 手，赢 48 mbb/game（SE 25），p = 0.028。
- 1 人 + 5 个 AI 副本：Darren Elias 与 Chris Ferguson 各打 5,000 手，整体赢 32 mbb/game（SE 15），p = 0.014。分开看：
  - Elias −40（SE 22，p = 0.033）。
  - Ferguson −25（SE 20，p = 0.107，不显著）。
- 局限：
  - 打固定策略，不针对对手调整。
  - 多人博弈中没有强理论保证。
  - 代码不公开。

### Inferences
- "安全"子博弈求解的前提是：能把当前公共状态下对手所有可能的私有状态（扑克中每人 1,326 种起手组合）一起放进子博弈，并为每一种设置替代价值约束。扑克的私有状态集合小且固定，所以这一步可行。
- Pluribus 用 $144 的蓝图、配合每步实时搜索就达到超人水平，说明"在线搜索的价值远大于离线精度"。这条经验后来被 Obscuro（第六节）再次验证。
- 对炉石：本项目的"整回合搜索 + 对手响应 + 确定化"属于不安全求解。它没有为对手的每个可能手牌设置约束，因此理论上可被利用。但炉石对手（人或 bot）一般不会针对性地利用这一点，实际影响取决于对手类型。

### Gaps
- DeepStack 正文的胜率头条数字（常被引为 486 或 492 mbb/g）没有出现在本次读到的段落里，**未核实**。ReBeL 的表格列出 DeepStack 对 LBR 为 383 ± 112，与本次读到的 −428 ± 87 不同，应是不同设置。
- DeepStack 的 Leduc 版代码（github.com/lifrordi/DeepStack-Leduc）是从 OpenHoldem 的引用得知的，**未直接打开**。
- Libratus 的总算力：PokerSkill 称其超过 1,500 万 core-hours，这是二手说法，**未在 Libratus 原文核实**。

## 三、神经化 CFR，以及"RL + 搜索"的统一框架：Deep CFR、DREAM、ReBeL、Student of Games

### Takeaway
这条线有两个目标：一是用神经网络替代表格 CFR，免去手工抽象；二是把 AlphaZero 式的"自博弈 + 搜索 + 价值网络"推广到不完全信息博弈。

- Deep CFR / DREAM：用网络拟合 advantage（即累计 regret），并分别做外部采样和无模型的 outcome 采样。
- ReBeL：把博弈改写成以公共信念状态（PBS，即公共信息加上各玩家私有状态的分布）为状态的完全信息博弈，在 PBS 上做 CFR-D 搜索，用自博弈训练价值网络。
- Student of Games（SoG）：在 ReBeL 基础上加入 growing-tree CFR（GT-CFR），用同一算法同时下国际象棋、围棋、扑克和苏格兰场（Scotland Yard）。

这两者都要求枚举每个公共状态下的信息集。两篇论文都明确承认这一限制，而这正是炉石或万智牌难以直接套用的地方。

### Cited Findings

**Deep CFR（Brown, Lerer, Gross, Sandholm, ICML 2019, PMLR 97）**（来源：[arXiv 1811.00164](https://arxiv.org/abs/1811.00164)）
- 机制：
  - 外部采样遍历游戏树，用 advantage network 拟合每个动作的累计 regret，样本存在 reservoir buffer 中。
  - 采用 Linear CFR 加权；每轮迭代都从头重新训练网络；另训练一个平均策略网络。
- 结果：
  - Flop Hold'em Poker（FHP）可利用度 37 mbb/g，NFSP 为 47。
  - HULH 中，对一个 3.3×10^8-bucket 抽象的 CFR 策略为 −11 ± 2 mbb/g；对 NFSP 赢 43 ± 2。
  - 所用网络仅 98,948 个参数。

**DREAM（Steinberger, Lerer, Brown, arXiv 2006.10410, 2020）**（来源：[arXiv](https://arxiv.org/abs/2006.10410)）
- 机制：无模型的 outcome sampling，用学到的 Q-baseline 降方差，平均策略采用 SD-CFR 方式。
- 结果：在 Leduc 和 FHP 上达到当时无模型方法的最好水平；代码已开源。

**ReBeL（Brown, Bakhtin, Lerer, Gong, "Combining Deep Reinforcement Learning and Search for Imperfect-Information Games", NeurIPS 2020）**（来源：[arXiv 2007.13544](https://arxiv.org/abs/2007.13544)）
- 机制：
  - 把不完全信息博弈转写成以 PBS 为状态的"完全信息"博弈。
  - 在 PBS 子博弈上运行 CFR-D，价值网络和策略网络由自博弈训练。
  - 测试时随机选取一个 CFR 迭代的策略来行动，以保证安全。
- 设置与算力：数据生成最多用 128 台机器 × 8 GPU；HUNL 中最多 9 个动作。
- HUNL 结果（± 为 1 SD）：
  - 对 Slumbot 45 ± 5、对 BabyTartanian8 9 ± 4（mbb/g）。
  - LBR 输 881 ± 94。
  - 对职业选手 Dong Kim 赢 165 ± 69，共 7,500 手。
  - 每个决策不到 5 秒。
- 其他：也在 Liar's Dice 上做了实验；代码 github.com/facebookresearch/rebel 只包含 Liar's Dice 部分。
- 局限：网络输入随"每个公共状态的信息集数"线性增长，因此无法用于 Recon Chess 这类博弈；理论只覆盖两人零和。

**Student of Games（Schmid et al., Science Advances 2023；arXiv 2112.03178 v2, 2023-11）**（来源：[arXiv](https://arxiv.org/abs/2112.03178)）
- 机制：GT-CFR（边做 regret 更新边扩展树，扩展由 PUCT 与 CFR 平均策略混合引导），加上 sound self-play 和 counterfactual value-and-policy network（CVPN）。
- 扑克：
  - 对 Slumbot 赢 7 ± 3 mbb/hand（95% CI，310 万手）。
  - LBR 输 434 ± 9。
  - 下注抽象随机化为 4–5 个动作。
- Scotland Yard：击败 PimBot，在 PimBot 用 1,000 万次模拟时仍有 55% 胜率。
- 国际象棋、围棋：达到人类专家水平，但弱于 AlphaZero。
- 局限：需要枚举每个公共状态下的信息集；算力开销大。

**PokaiTrainer 对这一谱系的概括**（来源：[arXiv 2608.29197](https://arxiv.org/abs/2608.29197)，见第六节）
- 按其描述，ReBeL 和 SoG 的配方是：以当前 PBS 为根的深度受限子博弈，叶子用学到的价值函数，再加自博弈训练。
- 它称 poker "offers a handful of actions per decision and confines chance to card deals, so ReBeL can enumerate its subgames exhaustively"；而 SoG 每次只在一个玩家的动作上分叉。
- 它引用的算力数字（二手）：ReBeL 用 720 块 V100 生成数据，DeepNash 用 1,024 个 TPU 节点，SoG 的 TPU 用量与其 AlphaZero 基线（3,500 个并发 TPU actor）相当。

### Inferences
- PBS 的维度等于"每个玩家可能私有状态数"之和。在 HUNL 中每人是 1,326 种（C(52,2)），所以价值网络的输入输出都可以是固定长度的 range 向量。
- 炉石中一个玩家的私有状态是"手牌多重集 + 牌库剩余顺序"，并且对手的卡组列表本身未知。这个集合大小随卡池、卡组和手牌数组合爆炸，所以 ReBeL / SoG 的 PBS 表示无法直接用。必须像 Obscuro 那样采样，或像 PokaiTrainer 那样把隐藏信息压缩成少量"world"。
- Deep CFR 的网络只有约 10 万参数就能在 HULH 上接近大型抽象，说明扑克策略在合适的特征下是低复杂度函数。炉石的状态（场面、手牌、法力、关键词）远比扑克复杂，这一点不能外推。

### Gaps
- ReBeL 的数据生成规模：原文是"最多 128 台机器 × 8 GPU"（本次所读），PokaiTrainer 引为 720 块 V100。两者不一致，原因未查明。
- SoG 是否开源、Science Advances 的卷期页码：本次**未核实**。
- 其他 2020 年后的神经 CFR 变体（ESCHER、RL-CFR、TurboReBeL、EVPA 等）只在 PokerSkill 的参考文献里见过名字，**未打开**。

## 四、学习路线：NFSP、PSRO、AlphaHoldem（端到端 RL），以及 R-NaD / DeepNash

### Takeaway
这一线不显式求解子博弈，而是用 RL 或自博弈直接学策略。
- NFSP：神经网络版的 fictitious self-play。
- PSRO：在策略种群上构造元博弈，再用 RL 求最佳响应。
- AlphaHoldem：PPO 变体加 K-Best 自博弈，端到端训练。
- R-NaD：带正则的 Nash 动力学，可证明在两人零和中收敛。

优点是训练和推理都便宜（AlphaHoldem 每步约 3 毫秒），不需要枚举信息集，可以扩展到 Stratego 这类私有状态空间巨大的博弈（10^66 种布阵）。缺点有三：
- 没有测试时搜索。
- 可利用度通常高于求解器（NFSP 在限注德扑中输给 ACPC 顶级程序）。
- 评估依赖与固定 bot 对局。

对私有信息过大、无法做 PBS 搜索的卡牌游戏来说，这一线是重要的备选。

### Cited Findings

**NFSP（Heinrich & Silver, "Deep Reinforcement Learning from Self-Play in Imperfect-Information Games", arXiv 1603.01121, 2016）**（来源：[arXiv](https://arxiv.org/abs/1603.01121)）
- 机制：DQN 学近似最佳响应，另用监督学习学平均策略（用 reservoir buffer）；以 anticipatory 参数 η = 0.1 在两者间混合。
- Leduc：可利用度约 0.06。
- LHE：对 ACPC 2014 的顶级程序，NFSP 的结果为 escabeche −52.1 ± 8.5、SmooCT −17.4 ± 9.0、Hyperborean −13.6 ± 9.2 mbb/h（负值表示 NFSP 输）。

**PSRO（Lanctot et al., "A Unified Game-Theoretic Approach to Multiagent Reinforcement Learning", NIPS 2017）**（来源：[arXiv 1711.00832](https://arxiv.org/abs/1711.00832)）
- 机制：维护策略种群，计算经验元博弈并求元策略，用 RL 作为 oracle 求新的最佳响应。它推广了 double oracle、fictitious play 和独立 RL（InRL）；DCH 是其并行变体。论文还提出 JPC 指标，用来量化独立 RL 的过拟合。
- Leduc：DCH/PSRO 早期优于 NFSP，也更能利用固定 bot；但 NFSP 最终的可利用度更低。

**AlphaHoldem（Zhao, Yan, Li, Li, Xing, "AlphaHoldem: High-Performance Artificial Intelligence for Heads-Up No-Limit Poker via End-to-End Reinforcement Learning", AAAI 36(4):4689–4697, 2022, doi:10.1609/aaai.v36i4.20394）**
- 课题组主页的说法（来源：[清华课题组主页](https://pi.cs.tsinghua.edu.cn/lab/people/jlxing/zh/publication/featured02-aaai-2022/)）：
  - 10 万手评测中击败 Slumbot 和 DeepStack。
  - 一台 PC 训练 3 天。
  - 单 GPU 每个决策 2.9 ms，比 DeepStack 快 1,000 倍以上。
  - 历史对局数据已在 GitHub 公开。
- OpenHoldem（Li, Xu, Zhao, Wu, Xing, arXiv 2012.06168）中端到端 RL 基线 A_RL 的细节（来源：[arXiv 2012.06168](https://arxiv.org/abs/2012.06168)）：
  - 网络：Pseudo-Siamese ConvNet。卡牌张量为 6×4×13；动作张量为 24 个通道的 4×n_b，n_b = 9。
  - 算法：Trinal-Clip PPO。策略比率用 δ1 截断；价值目标截断在 −δ2/δ3，取值为已投入的筹码。另用 K-Best self-play。
  - 算力：1 台 8 GPU + 64 CPU 核的服务器训练 3 天；单 CPU 核每个决策 3.8 ms。
  - 对 Slumbot：10 万手、用 AIVAT，赢 111 mbb/h。同平台的 DeepStack 复现 A_D 在 120 块 GPU 上训练数周，对 Slumbot 赢 103。
  - LBR 对 A_RL 输 335.82 mbb/h（4 万手）。
  - 论文有消融 Elo 表。

**R-NaD / DeepNash（Perolat et al., "Mastering the Game of Stratego with Model-Free Multiagent Reinforcement Learning", arXiv 2206.15378；Science 2022）**（来源：[arXiv](https://arxiv.org/abs/2206.15378)）
- 规模：Stratego 博弈树约 10^535 个节点，初始布阵约 10^66 种。
- R-NaD 三步循环：
  1. reward transformation：用正则化策略修改奖励。
  2. 在变换后的博弈中按 replicator dynamics 收敛到不动点。
  3. 更新正则化策略。
- 实现：NeuRD 加 v-trace，U-Net 主干。另有 fine-tuning 和测试时后处理（剔除低概率动作），**不做搜索**。
- 结果：
  - 对 8 个现有 bot 胜率超过 97%。
  - 在 Gravon 平台对人类胜率 84%，进入 2022 年及历史排行榜前三。

### Inferences
- 无搜索的 RL（AlphaHoldem、DeepNash）在推理上极其便宜。A_RL 对 LBR 赢 335.82 mbb/h，只说明 LBR 这种局部最佳响应没能利用它，并不证明它整体可利用度低。它们对固定 bot 的胜率同样不能换算成可利用度。
- 炉石的私有状态（手牌、牌库、对手卡组）与 Stratego 的布阵同属"巨大且无法枚举"的类型。DeepNash 说明这种情况下仍可用无搜索的 Nash 型 RL 获得强策略，但需要 TPU 级别的算力（PokaiTrainer 引为 1,024 个 TPU 节点，二手）。
- 本项目"按对手卡组的 matchup-specific value model"与 PSRO 的元博弈思路相通：都是在策略或卡组空间上做经验收益矩阵。

### Gaps
- AlphaHoldem AAAI 正文中对 DeepStack 的具体胜率数字**未核实**：OJS 页面被 BotStopper 拦截，没有绕过。课题组主页只给出"击败"的定性说法。
- OpenHoldem 的 A_RL 与 AAAI 版 AlphaHoldem 是否是同一个模型、同一组超参：两者方法描述一致，但这是推断。
- AlphaHoldem 的算力描述不一致：主页写"一台 PC、3 天"，OpenHoldem 写"8 GPU + 64 核服务器、3 天"。
- DeepNash 的训练算力本次在 arXiv 文本中没有找到；1,024 个 TPU 节点是 PokaiTrainer 的二手引用。Science 版的卷期页码**未核实**。
- 本次未查 ACPC 时代其他 RL 扑克 agent（如 DMC / DouZero 风格方法在德扑上的应用）。

## 五、无均衡保证的搜索路线：PIMC / 确定化与 ISMCTS，以及 strategy fusion、non-locality

### Takeaway
PIMC 也叫确定化（determinization）：对隐藏信息采样，得到若干"完全信息世界"，在每个世界里做完全信息搜索，再对各世界的结果投票或平均。它在桥牌、Skat 上达到专家水平，但在扑克里很差。

原因是两种结构性误差：
- **strategy fusion**：在不同世界里选不同的动作，但这些世界对自己是不可区分的。
- **non-locality**：一个节点的价值依赖于对手如何到达这里，也就是对手的信息。

Long 等（2010）用三个博弈性质（leaf correlation、bias、disambiguation）解释了 PIMC 何时有效。ISMCTS 把搜索树建在信息集上，消除了 strategy fusion，但仍不保证收敛到 Nash。

炉石、万智牌的大多数现有 AI 属于这一类。本项目的"对手响应 + 确定化"也是 PIMC。

### Cited Findings

**PIMC 何时有效（Long, Sturtevant, Buro, Furtak, "Understanding the Success of Perfect Information Monte Carlo Sampling in Game Tree Search", AAAI-10, pp. 134–140, doi:10.1609/aaai.v24i1.7562）**（来源：[AAAI PDF](https://cdn.aaai.org/ojs/7562/7562-13-11092-1-2-20201228.pdf)）
- 实际表现：PIMC 在桥牌（GIB）和 Skat 上达到专家水平，在 Hearts 中也很强。
- 三个博弈性质：
  - leaf correlation：同一父节点下终局收益相同的概率。
  - bias：博弈偏向某一方的程度。
  - disambiguation factor：隐藏信息随对局被揭示的速度。
- 主要结论：disambiguation 越接近 1，PIMC 表现提升越显著。
- 扑克：PIMC 不适合扑克，可能输给对它建模的对手。
- 文中的规模例子：桥牌每家手牌 C(52,13) ≈ 6.35×10^11 种；Skat 只用 32 张牌。
- strategy fusion 与 non-locality 的概念沿用 Frank & Basin。

**ISMCTS（Cowling, Powley, Whitehouse, "Information Set Monte Carlo Tree Search", IEEE TCIAIG 4(2):120–143, 2012, doi:10.1109/TCIAIG.2012.2200894）**（来源：[White Rose eprint PDF](https://eprints.whiterose.ac.uk/75048/1/CowlingPowleyWhitehouse2012.pdf)）
- 文中给出 strategy fusion 和 non-locality 的定义，归功于 Frank & Basin。
- 变体：
  - SO-ISMCTS：单一观察者视角，一棵树建在根玩家的信息集上，每次迭代采样一个确定化。
  - SO-ISMCTS + POM：处理部分可观测的对手动作。
  - MO-ISMCTS：每个玩家一棵树。
- 由于不同确定化中可用动作不同，选择阶段采用 subset-armed bandit（按"可用次数"修正的 UCB）。
- 实验：
  - Lord of the Rings: The Confrontation（需要深搜）和 Phantom (4,4,4)（strategy fusion 影响明显）中，ISMCTS 优于确定化 UCT。
  - 斗地主（Dou Di Zhu）中两者持平。原因是信息集树的分支因子远大于单个确定化树。
- 局限：ISMCTS 不是为求 Nash 设计的；要求均衡应改用 MCCFR。

### Inferences
- 炉石里的隐藏信息（对手手牌）会通过"打出"被逐步揭示，因此 disambiguation 中等偏高。双方在同一回合内的交互较少，对手回合的动作对自己是可见的。这使 PIMC/ISMCTS 在炉石上"可用但有偏差"。扑克只在摊牌时揭示，disambiguation 低，PIMC 失败。
- strategy fusion 在炉石中的典型表现：如果确定化后"知道"对手没有 AOE 或奥秘，就会过度铺场。ISMCTS 或"对多个确定化取同一动作的平均价值"（本项目整回合搜索的做法）可以缓解，但不能消除 non-locality。例如对手的出牌选择本身就透露手牌，而确定化采样如果不按对手策略条件化就会忽略这一点；本项目的贝叶斯卡组推断部分弥补了这一点。
- 斗地主的结论（ISMCTS 与确定化持平，因为分支因子巨大）提示：在每回合动作组合极多的卡牌游戏中，ISMCTS 的理论优势可能被分支因子抵消。炉石整回合动作序列的组合数同样很大。

### Gaps
- Frank & Basin, "Search in games with incomplete information: a case study using Bridge card play", Artificial Intelligence 100(1–2):87–123 (1998)：原文没有打开，dblp 被 Anubis 拦截。引用信息只来自搜索摘要，以及 Long et al. / Cowling et al. 的转述，**未独立核实**。
- 本次未查 PIMC 的后续改进，例如 αμ（Cazenave 等）、Extended PIMC，以及 Skat/Bridge 的最新神经网络系统。

## 六、2023–2026 新进展：更大的不完全信息博弈、新求解器、LLM 打扑克

### Takeaway
这一时期有三条线：

1. **搜索方法继续扩展到"比扑克大得多"的博弈。**
   - Obscuro（Zhang & Sandholm，arXiv 2025/2026）用知识受限子博弈求解（KLUSS）、单边 GT-CFR 和采样子集，在雾战棋（Fog of War chess）上首次达到超人水平：20 局对世界第一 80% 得分，p = 0.0118。它在消费级硬件上运行，不需要蓝图。
   - PokaiTrainer（2026-09 预印本）把 SoG 配方用在宝可梦 VGC 双打（同时行动、宽 chance 节点、隐藏配置），在 Showdown 天梯稳定在 1350–1400 Elo。
2. **扑克评测的基础设施更新。**
   - GTO Wizard Benchmark（2026-03）开放了一个 API，对手是比 Slumbot 强 19.4 ± 4.1 bb/100 的实时求解 agent，内置 AIVAT 降方差。
3. **LLM 打扑克：从"很差"到"借助外部结构后接近旧冠军"。**
   - 零样本 LLM 在 GTO Wizard 上最好为 −16 bb/100（GPT-5.3 Extra High），不如一些 2018 年前的程序。
   - 微调（PokerBench）只提升 benchmark 准确率，对局并不稳定更强。
   - 调用求解器（ToolPoker）本质上是把决策交给 CFR。
   - 专家规则 + 检索（PokerSkill）让 GPT-5.5 达到 −57 ± 21 mbb/hand，按它自己的间接比较优于 Slumbot 的 −194。
   - 共同结论：LLM 不会按"range（信念分布）"思考，策略几乎不混合，还会读错自己的手牌。

### Cited Findings

**Obscuro：Fog of War chess（Brian Hu Zhang, Tuomas Sandholm, "General search techniques without common knowledge for imperfect-information games, and application to superhuman Fog of War chess", arXiv 2506.01242 v2, 2026-02-28）**（来源：[arXiv](https://arxiv.org/abs/2506.01242)）
- 问题：
  - FoW chess 中一个玩家的信息集大小会在几步之内从数百涨到数百万，再降回数百。
  - 共同知识集（common-knowledge set）过大，传统子博弈求解的复杂度随它增长，"totally infeasible"。
- 算法：
  - 维护所有可能局面的集合 P（通常 |P| ≤ 10^6），每步只随机采样几百个。
  - 用 KLUSS（knowledge-limited unfrozen subgame solving）构造子博弈：删除"对手知道我知道不是真实状态"的高阶知识节点。
  - 用 PCFR+ 求近似均衡。
  - 用单边 GT-CFR 扩展树：只让一方使用探索策略。
  - 叶子用 Stockfish 14 估值。
  - 落子时做 purification，只在最高概率的 m ≤ 3 个动作间混合。
- 结果（3+2 时限）：
  - 对前 SOTA（ZS21）1,000 局得分 85.1%（+834 =33 −133）。
  - 对 chess.com 1450–2006 分的人类完成 100 局，得分 97%（+97 =0 −3）。
  - 对排名第一的人类（2318 分）20 局得分 80%（+16 =0 −4，约 +241 Elo），精确二项检验 p = 0.0118。
- 消融（均 z > 5）：
  - 关掉 purification：Obscuro 对它得 70.2%。
  - 关掉 KLUSS：58.0%。
  - 关掉单边 GT-CFR：53.3%。
  - 只保留双边 GT-CFR 时，对 ZS21 仍得 72.6%。
  - 换成简单估值函数：对 ZS21 得 55.0%。
- 其他：
  - 完全基于实时搜索，运行在普通消费级硬件上。
  - 作者承认 KLSS/KLUSS 在最坏情况下不安全。
  - 不对对手建模。
  - 对局记录发布在 lichess study 上。

**PokaiTrainer：宝可梦 VGC（Max Yu, "PokaiTrainer: Scaling Equilibrium Search to Competitive Pokémon VGC", arXiv 2608.29197 v2, 2026-09-28，独立研究者预印本）**（来源：[arXiv](https://arxiv.org/abs/2608.29197)）
- 论点：扑克上的决策时均衡搜索依赖"可处理的子博弈"，即每步动作少、chance 只来自发牌、一次只有一方行动。VGC 三条全部违反：
  - 同时行动，联合动作数以百计。
  - 每个联合动作对应数百种随机结果。
  - 对手的后备宝可梦和能力值分配是隐藏的。
- 论文 Table 1 对 HUNL 扑克的刻画（论文原话）：
  - 隐藏信息"∼10^3 hands"。
  - chance "card deals only"。
  - 每步动作"a few bet sizes"。
  - 时长"≤4 bet rounds"。
- 方法：
  - 自写 Rust 引擎 PokaiEngine，一次性枚举一个联合动作的完整加权结果分布。与 Showdown 行为一致率约 99%，单线模拟快 26 倍。
  - 每个决策当作 PBS 上的 Bayesian matrix game，用交替更新的 Linear CFR 求解。
  - "world"指对手带了哪 4 只：team preview 时有 C(6,4) = 15 种。能力值分配作为每个 world 内部的混合分布处理。
  - 采用单边信息假设，把自己的配置当作公开，这是保守的做法。
- 算力：约 250 L40S-GPU-hours 自博弈，加约 15 A100-hours 重新训练。
- 结果（Open Team Sheets 规则）：
  - 对平均约 1320 Elo 的人类，150 个 Bo3 系列赛中赢 59%。
  - 稳定在 1350–1400 Elo，峰值 1492（进入 top 500）。
  - 只用策略网络会输给浅层启发式搜索，"The strength is in the search"。
- 局限：
  - Closed Team Sheets（完全隐藏配置）不在本文范围内。
  - 组队（team building）不在本文范围内。
  - 价值网络在开局阶段偏乐观。
- 伦理：在公共天梯上与不知情的人类对战。
- 发布计划：打算发布引擎和训练器（去掉天梯客户端），在当前赛制有效期内不发布 checkpoint。

**GTO Wizard Benchmark（Provost, Ilenic, Solinas, Beardsell, arXiv 2603.23660, 2026-03）**（来源：[arXiv](https://arxiv.org/abs/2603.23660)）
- GTO Wizard AI：
  - 私有（proprietary），结合均衡求解与深度学习，实时计算策略。
  - 用自博弈 RL 训练数亿手，可处理任意筹码深度和下注尺度。
  - 2022 年对 Slumbot（2018 ACPC 冠军）在 150,000 手中赢 19.4 ± 4.1 bb/100。
  - 论文称强职业选手的胜率"oscillates around 5 bb/100"。
- 基准设置：
  - ACPC 规则，盲注 50/100，筹码 200bb。
  - REST API，内置 AIVAT。AIVAT 把标准差降到约三分之一，达到相同显著性所需手数少约 10 倍。
  - API 客户端：github.com/gtowizard-ai/researcher-api-client。
- LLM 评测设置：每个模型 5,000 手，零样本，无工具。总成本 $5,207.72，总时长 1,930 小时。
- 结果（AIVAT，bb/100）：
  - GPT-5.3 Extra High −16 ± 3（最好）。
  - GPT-5.4 Extra High −17.8 ± 3.7。
  - Claude Opus 4.6 −20.4 ± 8.6。
  - Gemini 3.1 Pro −30.8 ± 4.5。
  - Grok 4 High −60 ± 15.1。
  - GPT-4 −136.2 ± 25.6。
  - 参照：Always Fold −64.6 ± 3.3；均匀随机 −284.9。
  - Table 3 按 95% CI 下界排序，Always Fold 排在 Grok 4 和 GPT-4o 之前。
- 失败分析：
  - GPT-5.3 约 2% 的情况下把同花/非同花读错，错误主要出现在翻牌前并会贯穿整手。GPT-4 有时完全读错自己的手牌。
  - LLM "do not seem to consider the probability distribution of cards ... (beliefs or ranges)"，只按单手最大化 EV，策略混合很少，因此可被利用。
  - 由于 GTO Wizard AI 不对对手建模，这个基准只衡量"EV mistakes"，不衡量"frequency mistakes"。

**PokerBench（Zhuang, Gupta, Yang, Rahane, Li, Anumanchipalli, AAAI 2025, 39:26175–26182）**（来源：[arXiv 2501.08328](https://arxiv.org/abs/2501.08328)；卷期页码见 GTO Wizard 论文的参考文献）
- 数据集：
  - 6-max 无限注，11,000 个决策点：翻牌前 1,000 个，翻牌后 10,000 个。另有训练集：翻牌前 60k、翻牌后 500k。
  - 标签来源：翻牌前用抓取的 GTO Wizard 策略，翻牌后用 WASM-Postflop 求解器。
  - 只保留主导动作概率超过 50% 的点，并做类别平衡。
- 准确率：
  - GPT-4 整体 Exact Match 53.55%、Action Accuracy 65.54%（未微调模型中最好）。
  - 微调后 Llama-3-8B 为 EM 78.26 / AA 80.64。
- 对局验证：
  - 不同 checkpoint 之间单挑 5 万手，高分模型胜。例如 5000 步 checkpoint 赢 800 步 checkpoint 50.88 bb/100。
  - 但最好的微调模型与 GPT-4 对打 1,000 手时，GPT-4 赢 22.20 bb/100。论文自己承认样本小，并归因于微调模型没见过非 GTO 的 donk bet，暴露了 SFT 的局限。
- 代码与数据：github.com/pokerllm/pokerbench。

**ToolPoker / "How Far Are LLMs from Professional Poker Players?"（Lin et al., ICLR 2026, arXiv 2602.00528）**（来源：[arXiv](https://arxiv.org/abs/2602.00528)）
- 设置：在 RLCard 的 Kuhn、Leduc、Limit Texas Hold'em 上测试，每组 100 局（50 个种子 × 交换座位）。
- 原生 LLM：
  - 所有被测 LLM（Qwen2.5 3B–72B、GPT-4o、o4-mini 等）都输给 CFR+（Leduc）和 DeepCFR（Limit）。
  - 较大的模型能利用 NFSP、DQN 等非均衡基线，例如表中 GPT-4.1-mini 在 Leduc 对 NFSP +41.5。
- 三类推理缺陷：
  - heuristic reasoning（启发式推理）。
  - factual misunderstanding（事实错误），例如把约 60% equity 的 K♠10♣ 判为弱牌。
  - knowing–doing gap（推理与最终动作不一致）。
- 自身改进尝试：BC + 步级 RL（BC-RIRL，约 5k 条推理样本）改善了推理风格，但对局仍然不够。
- ToolPoker：Qwen2.5-7B 通过统一的求解器 API（CFR 求解器 + equity 计算器）获取 GTO 动作，先 BC 再 PPO，使用复合奖励。
  - Limit 中对 NFSP / DQN / DMC 分别 +60.5 / +63.0 / +61.5，对 DeepCFR −5.0。
  - Leduc 中对 CFR+ −3.0。

**PokerSkill（Boning Li, Baoxiang Wang, Longbo Huang, "PokerSkill: LLMs Can Play Expert-Level Poker without Training or Solvers", arXiv 2605.30094, 2026-05-29，清华 IIIS / 港中深）**（来源：[arXiv](https://arxiv.org/abs/2605.30094)）
- 方法：
  - 确定性的 context engine 计算局面标签：牌面纹理、手牌类别、行动线、SPR、位置、累计下注压力。
  - 按标签从分层技能库（P1–P5）检索片段。技能库由作者中的扑克专家手写，覆盖约 60 种行动线、23 类手牌、46 个下注压力阈值。
  - 攻防预算（ATT/DEF budget）把动作空间约束到"可行动作"，由 LLM 在其中选择。
  - 推理时不调用求解器，也不做训练。
- 结果（对 GTO Wizard，AIVAT，mbb/hand，每组至少 5,000 手）：
  - GPT-5.5 XHigh −57 ± 21。
  - Claude Opus 4.6 −80 ± 29。
  - Claude Opus 4.7 −87 ± 64。
  - 对应默认 prompt 分别为 −132、−204、−170，损失减少 49–61%。
  - 去掉 LLM、只用规则库（总是取第一个可行动作）为 −132 ± 19。
  - Slumbot 的 −194 ± 41 来自 GTO Wizard 的结果，作者承认这是"indirect"比较。
- 成本：GPT-5.5 约 $0.30/手，Opus 约 $0.07/手。
- 代码：github.com/lbn187/PokerSkill。

### Inferences
- Obscuro 和 PokaiTrainer 分别展示了把"扑克配方"推广到私有信息巨大的博弈的两种工程路线：
  - 对私有状态集合采样，并删除高阶知识节点（Obscuro）。
  - 把隐藏信息压缩成少量离散 world，加上 world 内的边缘分布（PokaiTrainer：15 个 bring 子集；能力值作为混合）。
  - 炉石的"对手卡组类型"可以类比 world（本项目已有贝叶斯卡组推断），"对手具体手牌"可以类比 world 内的分布或采样。这是把本项目的确定化搜索升级为 PBS 上 CFR 搜索的一条可行路线。
- PokaiTrainer 的 PokaiEngine 只在结果"类别不同"（如是否击杀）时才分叉随机结果，同一类别内保留数值分布。炉石的随机效果（随机伤害分配、发现、随机召唤）可以借鉴这种"按离散后果合并 chance 分支"的做法。
- LLM 线的共同教训：LLM 不维护信念分布（range），策略不混合，还有状态读取错误，所以不能直接替代均衡求解。目前效果最好的方案都是把 LLM 限制在一个由外部结构（求解器或专家规则）给出的小动作集里。这与"扑克可处理性"无关，而是 LLM 自身的弱点。

### Gaps
- **数字口径不一致，需引用时小心**：
  - GTO Wizard 论文 Table 2 的"±"在正文中写作"standard deviation of the match"。但部分模型的值约为 Table 3 中 AIVAT Stddev 的 1.96 倍（如 Opus 4.6：8.6 vs 4.39），另一些模型两表相等（如 GPT-5.3 XH：3 vs 3.04）。GPT-4o 两表的均值也不同（−64.9 vs −60.90）。
  - PokerSkill Table 1 注明"± denotes 1 SE"，附录 A 却称所有 CI 都是 95%（1.96·SE）；其 Table 2 中 PokerSkill 写成 −61 ± 66，与正文 −57 ± 21 也不一致。
  - PokerSkill 把 Slumbot 记为 −194 ± 41 mbb/hand；附录说 Slumbot 结果是原始筹码而非 AIVAT。GTO Wizard 论文没有说明 2022 年对 Slumbot 的 150,000 手是否用了 AIVAT。
- Obscuro 的发表 venue、是否开源：在读到的文本中**未见**。
- ToolPoker 每组只有 100 局，统计效力很弱；论文正文把表中 GPT-4.1-mini 的数字写成了 GPT-4o 的（正文与表不符），本笔记以表为准。
- 以下论文只通过 alphaXiv 检索见到标题和日期，**未打开，内容未核实**，不应在综述中引用其结论：
  - AlphaExploitem 2605.09150（TU Delft，2026-05）
  - SpinGPT 2509.22387
  - PokerGPT 2401.06781（PokerSkill 与 ToolPoker 均引用过）
  - Liar's Poker RL+LLM 2511.03724
  - Abstraction Agent 2609.04303
  - LLM poker 偏好优化 2610.27028
  - Poker Arena 2606.13815
  - Readable Minds 2604.04157
  - "Discovering MARL algorithms with LLMs" 2602.16928（DeepMind）
  - 子博弈求解的均衡精炼 2601.17131
  - MAPLE 2605.24139
  - GPU-CFR 2609.11923
  - 实时并行 CFR 2605.19928
  - 多人博弈安全子博弈重求解 2611.25981
  - 不完全信息博弈中的测试时 RL 2608.30635
  - Field-Time Transformers 2611.35759
  - "Why Alternation Speeds Up CFR" 2610.21970
  - 线性 last-iterate regret matching 2611.36410
- PokerSkill 引用的 RL-CFR（Li et al. 2024）、EVPA（Li & Huang 2025）、TurboReBeL（Li & Huang 2026）**未打开**。
- 本次未检索 2023–2026 年是否有新的"人机大赛"（类似 Brains vs AI）。目前找到的唯一新"超人"结论在 FoW chess（Obscuro），不在扑克本身。

## 七、评估方法学：mbb/g、AIVAT、LBR 与可利用度，为什么扑克结果可以严格比较

### Takeaway
扑克结果之所以能严格比较，有四个原因：
- 收益是连续的筹码量，可以按手平均。
- 有无偏的降方差估计器 AIVAT。
- 两人零和下"可利用度"有明确定义：小游戏可精确计算，大游戏可用 LBR 近似下界。
- 有公开的固定基准（以前是 ACPC，2018 年停办；之后是 Slumbot API，2026 年起有 GTO Wizard API）。

即便如此，人机比赛仍需上万手、跨数周（Libratus 120,000 手、20 天）。不同论文的"±"口径也不统一，跨论文比较时必须先统一口径。

### Cited Findings
- **可利用度**：Cepheus 0.986 mbb/g（[IJCAI 2015](https://ijcai.org/proceedings/2015/97)）。
- **LBR 作为可利用度下界的近似**：
  - 基于抽象的 HUNL 程序被 LBR 利用超过 3,000 mbb/g，DeepStack 则没有被利用（[DeepStack](https://arxiv.org/abs/1701.01724)）。
  - ReBeL 对 LBR 赢 881 ± 94（[ReBeL](https://arxiv.org/abs/2007.13544)）。
  - SoG 对 LBR 赢 434 ± 9（[SoG](https://arxiv.org/abs/2112.03178)）。
  - A_RL 对 LBR 赢 335.82（[OpenHoldem](https://arxiv.org/abs/2012.06168)）。
- **AIVAT**：
  - 标准差降到约三分之一，达到同等显著性只需约十分之一的手数（[GTO Wizard Benchmark](https://arxiv.org/abs/2603.23660)）。
  - DeepStack 的人机评估使用了 AIVAT（[DeepStack](https://arxiv.org/abs/1701.01724)）。
- **基准的变迁**：ACPC 于 2018 年停办；Slumbot 作者 Eric Jackson 于 2021 年开放 API；Slumbot 基于抽象，动作空间受限，因此"易被利用、不够严谨"（[GTO Wizard Benchmark](https://arxiv.org/abs/2603.23660)）。
- **对 Slumbot 的公开结果**（口径不一，仅作量级参考）：

| 系统 | 对 Slumbot（mbb/hand） | 手数 / 口径 | 来源 |
|---|---|---|---|
| Modicum | +11 ± 9 | 95% CI | [arXiv 1805.08195](https://arxiv.org/abs/1805.08195) |
| ReBeL | +45 ± 5 | ± 为 1 SD（本次记录） | [arXiv 2007.13544](https://arxiv.org/abs/2007.13544) |
| Student of Games | +7 ± 3 | 95% CI，310 万手 | [arXiv 2112.03178](https://arxiv.org/abs/2112.03178) |
| OpenHoldem A_RL（AlphaHoldem 方法） | +111 | 10 万手，AIVAT | [arXiv 2012.06168](https://arxiv.org/abs/2012.06168) |
| OpenHoldem A_D（DeepStack 复现） | +103 | 同上 | [arXiv 2012.06168](https://arxiv.org/abs/2012.06168) |
| GTO Wizard AI | +194 ± 41（19.4 ± 4.1 bb/100） | 15 万手，2022 年 | [arXiv 2603.23660](https://arxiv.org/abs/2603.23660) |

- **人类胜率参照**：
  - PokerBench 称约 4.0 bb/100 "very good"，5–9 bb/100 "exceptional"（[PokerBench](https://arxiv.org/abs/2501.08328)）。
  - GTO Wizard 称强职业选手约 5 bb/100（[GTO Wizard Benchmark](https://arxiv.org/abs/2603.23660)）。
- **样本量**：Libratus 120,000 手、20 天（[Libratus](https://noambrown.com/papers/17-Science-Superhuman.pdf)）；Pluribus 10,000 手、12 天，p = 0.028（[Pluribus](https://noambrown.com/papers/19-Science-Superhuman.pdf)）。

### Inferences
- 炉石没有"可利用度"的可计算定义，也没有 AIVAT 这样的标准降方差工具，评估只能靠对固定 bot 或天梯的胜率。本项目的"成对 rollout（同一状态两种走法）"在思想上接近 AIVAT 的控制变量法：用同一随机性比较两种策略以降方差。综述中可以把它作为降方差评估的一个实例来讨论。
- 跨论文比较对 Slumbot 的结果时，必须注意 Slumbot 的版本、手数、是否用 AIVAT、"±"的口径，以及下注抽象（ReBeL 最多 9 个动作，SoG 4–5 个）。上表不能直接当作排名。

### Gaps
- AIVAT 原论文（Burch, Schmid, Moravčík, Bowling, arXiv 1612.06915）本次**未打开**，上面的降方差倍数引自 GTO Wizard 的转述。
- Pluribus 是否以及如何使用 AIVAT 的细节，本次未在所读段落中核实。
- LBR 原论文（Lisý & Bowling, 2017）**未打开**。

## 八、为什么扑克可处理，而炉石 / 万智牌难：结构性对比

### Takeaway
扑克的"可处理性"来自一组同时成立的结构条件：
1. 每个玩家的私有状态集合小、固定、可枚举：起手组合约 10^3（C(52,2) = 1,326）。
2. 随机性只来自一副已知分布的 52 张牌。
3. 所有动作都是公开的，私有信息只在发牌时产生，因此公共树和 PBS 分解很干净，共同知识容易刻画。
4. 动作抽象后每步只有少数几个选项。
5. 时长短：最多 4 轮下注。
6. 两人零和，因此有 Nash 安全性保证。
7. 每手牌规则相同、对称、没有组卡和元博弈，可以大量重复评估。
8. 手牌价值可以按牌力聚类，使卡牌抽象有效。

炉石和万智牌几乎在每一条上都不满足。最接近的已知案例是宝可梦 VGC（PokaiTrainer），它在放松后两条（同时行动、隐藏配置）的情况下仍需"把隐藏信息压缩成 15 个 world"、并且只在 Open Team Sheets 规则下才可行。

### Cited Findings
- **私有状态的量级**：
  - PokaiTrainer Table 1：HUNL 的隐藏信息"∼10^3 hands"，VGC 为"15 brings × ∼10^7 spreads per Pokémon"（[PokaiTrainer](https://arxiv.org/abs/2608.29197)）。
  - Stratego 有约 10^66 种布阵，DeepNash 因此不做搜索（[DeepNash](https://arxiv.org/abs/2206.15378)）。
  - FoW chess 的信息集在几步之内从数百涨到数百万（[Obscuro](https://arxiv.org/abs/2506.01242)）。
- **chance 与动作数**：
  - 扑克"chance confined to card deals"，"a handful of actions per decision"。
  - VGC 每个联合动作有 10^2–10^3 种结果，每方约 10^2 个动作、联合约 10^4 个（[PokaiTrainer](https://arxiv.org/abs/2608.29197)）。
  - 扑克的动作抽象可以很小：DeepStack 只用 fold、call、2–3 种下注、all-in（[DeepStack](https://arxiv.org/abs/1701.01724)）；ReBeL 至多 9 个动作（[ReBeL](https://arxiv.org/abs/2007.13544)）。
- **PBS 方法的明确限制**：
  - ReBeL 的网络输入随每个公共状态的信息集数线性增长，无法用于 Recon Chess 这类博弈（[ReBeL](https://arxiv.org/abs/2007.13544)）。
  - SoG 同样需要枚举每个公共状态的信息集（[SoG](https://arxiv.org/abs/2112.03178)）。
  - FoW chess 中，传统子博弈求解的复杂度随共同知识集大小增长，"totally infeasible"（[Obscuro](https://arxiv.org/abs/2506.01242)）。
- **两人零和保证**：Pluribus 在 6 人局中"no strong theoretical guarantees"（[Pluribus](https://noambrown.com/papers/19-Science-Superhuman.pdf)）。
- **信息揭示速度**：PIMC 在 disambiguation 高的博弈中表现好，在扑克中差（[Long et al.](https://cdn.aaai.org/ojs/7562/7562-13-11092-1-2-20201228.pdf)）。
- **大分支因子削弱 ISMCTS 的优势**：斗地主中 ISMCTS 与确定化持平（[Cowling et al.](https://eprints.whiterose.ac.uk/75048/1/CowlingPowleyWhitehouse2012.pdf)）。
- **卡牌游戏风格的博弈仍需在规则上做出让步**：
  - PokaiTrainer 只在 Open Team Sheets 下评估；Closed Team Sheets 下"the hidden space grows ... to entire builds ... unsolved in our framework"。
  - 组队不在范围内。
  - 采用单边信息假设（[PokaiTrainer](https://arxiv.org/abs/2608.29197)）。

### Inferences
以下关于炉石和万智牌的比较是基于规则知识的推断，本次没有为它们打开专门的论文。炉石和 MTG 的 AI 文献应由其他调研子任务提供来源。

| 维度 | HUNL 扑克 | 炉石 | 万智牌 |
|---|---|---|---|
| 私有状态 | 每人 1,326 种起手，固定 | 手牌（≤10 张）的多重集，加上牌库剩余顺序，取自未知卡组；卡组本身取自数千张卡的卡池 | 同炉石，另有备牌和更大的卡池 |
| 共同知识 / PBS | 干净：只有发牌产生私有信息 | 抽牌、发现、生成卡、对手手牌上的"已知卡"（如被洗回的卡）持续产生新的私有信息 | 类似，并有隐藏的面朝下效果等 |
| chance | 只有发牌 | 抽牌，加上大量卡牌效果内部的随机（随机目标、随机召唤、发现选项） | 主要来自抽牌和洗牌，随机效果较少 |
| 每步动作 | 抽象后 3–9 个 | 一回合内多张出牌、攻击、目标的顺序组合，整回合动作序列数可达极大值 | 还有优先权和堆叠，对手可在你的回合中响应（瞬间速度） |
| 时长 | ≤4 轮下注 | 数十回合 | 数十回合，每回合多个阶段 |
| 对称性与元博弈 | 每手牌相同规则，无组卡 | 不对称卡组，需在卡组层面做元博弈 | 同炉石，另有 Bo3 换备牌 |
| 规则复杂度 | 极简，可封闭式计算 | 需要完整模拟器；卡牌效果有数千种 | 规则更复杂（综合规则数百页） |

- 方法层面的含义：
  1. 扑克式安全子博弈求解需要枚举对手私有状态，在炉石中只能通过"按卡组类型分 world + world 内采样手牌"来近似（借鉴 PokaiTrainer、Obscuro），并且会失去安全性保证。
  2. 卡牌抽象在炉石中没有牌力这样的低维量可用，只能用学到的价值网络（本项目的 Bellman 价值模型）代替。
  3. 炉石回合内的动作序列应当作"宏动作"（整回合计划），否则搜索树深度与分支都会爆炸。本项目的整回合搜索正是这样做的。
  4. 组卡和元博弈属于两层博弈：内层是对局，外层是卡组选择的收益矩阵，后者可用 PSRO 或 Nash 均衡分析。本项目已做 matchup 收益矩阵与均衡定理，这与扑克的单层博弈不同。
- 可以直接迁移的部分：
  - CFR 和 regret matching 用于小型子决策，例如发现三选一、留牌（mulligan）、对手卡组的元博弈。
  - AIVAT 式的控制变量评估。
  - "蓝图 + 实时搜索"的总体架构。
  - "没有搜索时 RL 也能达到很强水平"的 DeepNash 经验。

### Gaps
- 本笔记没有为炉石或万智牌的规则数量（卡池规模、最大手牌数、规则书页数）打开来源，表中这些属于常识性描述，**未逐条核实**。
- 本次没有找到直接把 ReBeL、SoG 或 DeepStack 类方法应用于炉石或万智牌、并报告对人类或强 bot 结果的论文，可能需要另行检索。PokaiTrainer 是目前找到的最接近的"带隐藏配置的卡牌 / 回合制对战"案例。
- 扑克 C(52,2) = 1,326 是简单的组合计算，不是引用；PokaiTrainer 给出的是"∼10^3"。
