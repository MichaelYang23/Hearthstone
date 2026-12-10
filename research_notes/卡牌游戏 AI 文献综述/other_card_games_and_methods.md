# 其他牌类/麻将/桥牌/Hanabi AI，以及随机与不完全信息博弈的通用规划与价值学习方法（截至 2026-12-07）

> 范围说明：本笔记不覆盖扑克、炉石传说、万智牌、游戏王、杀戮尖塔（由其他研究者负责）。
> 来源规则：每条结论后的链接都是本次实际打开过的页面（arXiv 页面多数通过 alphaXiv 工具读取了原文 PDF 全文页；少数通过 WebFetch 读取摘要页/HTML 版）。凡只在搜索摘要中出现、未打开原文的，标注 **【未核实】**。数字一律照原文抄录；原文未给误差条的注明“无误差条”。
> 术语：WP = winning percentage（胜率）；ADP = average difference in points（平均得分差）；DMC = Deep Monte-Carlo；PTIE = perfect-training-imperfect-execution；CTDE = centralized training, decentralized execution；IMP = International Match Points（桥牌）。

## 1. 斗地主：DouZero（ICML 2021）与 PerfectDou（NeurIPS 2022）及后续

### Takeaway
DouZero 证明：不做搜索、不用人类知识，仅用“深度蒙特卡洛（DMC）回归 Q(s,a) + 动作特征编码 + 大量并行 actor”，在一台 4 卡服务器上训练数天即可超过此前最强的搜索型斗地主 AI（DeltaDou）；PerfectDou 进一步用“critic 看全局信息、actor 只看可观测信息”的 PTIE 框架 + PPO/GAE + 基于完美信息的中间奖励，在约 1/10 样本量下击败 DouZero（10k 副牌 WP 0.543、ADP +0.143）。两者对 CCG 最可借鉴的是：变长合法动作集合上的“状态-动作打分网络”和“训练期特权信息 critic”。

### Cited Findings
**DouZero**
- 引用：Daochen Zha, Jingru Xie, Wenye Ma, Sheng Zhang, Xiangru Lian, Xia Hu, Ji Liu. *DouZero: Mastering DouDizhu with Self-Play Deep Reinforcement Learning*. ICML 2021, PMLR 139（页码 12333–12344 见后续论文的引文）。单位：Texas A&M、快手（Kwai）AI Platform、Georgia Tech。代码与在线 demo 已开源：github.com/kwai/DouZero — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)；页码见 [DanZero+ 参考文献](https://arxiv.org/abs/2312.02561)
- 游戏难点：农民二人合作对抗地主（竞争+合作）；共 27,472 种可能出牌组合，某一手牌可有 391 个合法组合；动作空间最多约 10^4；CFR 类方法在三人场景下“often not sound” — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)
- 算法：every-visit Monte-Carlo，用神经网络替代 Q 表，以 MSE 回归到整局回报；ε-greedy（ε=0.01）；γ=1（只有终局有非零奖励）；三个位置（地主 L、地主上家 U、地主下家 D）各一个 Q 网络；45 个 actor + 1 个 learner，通过共享 buffer 通信，基于 TorchBeast — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)
- 为何不用 DQN / 策略梯度：DQN 在超大动作集上 max 操作导致高估偏差、稀疏长视野奖励使自举收敛慢、变长合法动作难以批处理；A3C/PPO 之类“分类器式”输出无法利用动作特征泛化到少见动作（例：学到 3KKK 带牌好，可泛化到 3JJJ）。作者自己尝试把 Q 网络作为 critic 的 actor-critic，“not very effective” — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)
- 状态/动作表示：任一牌组用 4×15 one-hot 矩阵编码（列=13 个点数+大小王，行=该点数张数，忽略花色）；状态含自己手牌、其余两家手牌并集、最近出牌、其他玩家剩余张数、已出炸弹数；LSTM 编码历史出牌；动作也编码为一个牌矩阵，与状态拼接后进 6 层 512 维 MLP，输出标量 Q(s,a) — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)
- 隐藏信息/随机性：无显式信念建模，仅把“其余两家手牌并集”（可由公开信息推出）作为输入；随机性来自发牌，评估时用随机副牌 — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)
- 训练信号：WP 目标给终局 +1/−1；ADP 目标直接用得分（炸弹翻倍）。两种目标学出不同风格：ADP 版对炸弹更谨慎，WP 版即使会输也激进出炸弹；两者互评时 ADP 版在 ADP 上更好、WP 版在 WP 上更好 — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)
- 算力：单机 48 核 Xeon Silver 4214R + 4×1080Ti；RMSprop lr=1e-4；总训练 30 天。半天超过 CQN 和规则 AI，1–2 天超过监督学习基线（SL），3 天（WP）/10 天（ADP）超过 DeltaDou；而 DeltaDou 需训练两个月以上 — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)
- 评估设计（对 CCG 很有参考价值的“复式/配对”评估）：每副牌打两次并交换座位以降方差；每对算法 10,000 副随机牌。DouZero 对 DeltaDou：WP 0.586、ADP +0.258；对 SL：0.659/+0.700；对 RHCP-v2：0.757/+1.662；对 CQN：0.810/+1.685；对随机：0.989/+3.036（表中无误差条）。另以 100,000 副牌计算 Elo，报告 5 个随机种子的均值±标准差 — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)
- 加入叫地主阶段（叫分网络用人类数据监督训练，三者共用）：100,000 副牌上 DouZero WP 0.580、DeltaDou 0.461、SL 0.381 — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)
- Botzone 在线平台：2020-10-30 在 344 个 bot 中排名第一，Elo 1625.11（Botzone 计分规则与训练目标不同，直接上传 WP 模型）— [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)
- SL 基线数据：快手斗地主 App 最高段位 226,230 局人类对局 → 49,990,075 个样本 — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)
- 对比基线 DeltaDou（Jiang et al., IJCAI 2019）：AlphaZero 式 MCTS + 用贝叶斯方法推断隐藏信息、按对手策略网络采样其动作 + 启发式预训练的“带牌（kicker）网络”抽象动作 — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)
- 局限（作者与后续工作指出）：三人博弈中 exploitability 不可计算，只能用对战评估；游戏方差大；叫牌阶段非 RL 学得；PerfectDou 作者称 DouZero “leaky and unreasonable in many battle scenarios” — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)；[arXiv 2203.16406](https://arxiv.org/abs/2203.16406)

**PerfectDou**
- 引用：Guan Yang*, Minghuan Liu*, Weijun Hong, Weinan Zhang, Fei Fang, Guangjun Zeng, Yue Lin. *PerfectDou: Dominating DouDizhu with Perfect Information Distillation*. NeurIPS 2022。单位：网易游戏 AI Lab、上海交大、CMU。代码：github.com/Netease-Games-AI-Lab-Guangzhou/PerfectDou — [arXiv 2203.16406](https://arxiv.org/abs/2203.16406)
- PTIE / “完美信息蒸馏”：为每个信息集节点 h 构造可区分节点 D(h)（含他人手牌等全局信息），策略梯度为 ∇log π(a|h)·Q(D(h),a)：critic（价值网络）输入完美+不完美特征，actor 只输入不完美特征；视为 CTDE 在不完全信息博弈中的变体 — [arXiv 2203.16406](https://arxiv.org/abs/2203.16406)
- 与 Suphx oracle guiding 的区别（作者原话归纳）：Suphx 的完美信息喂给 actor，因此推理前必须逐步 dropout 掉；PerfectDou 只喂给 critic，再“蒸馏”到 actor — [arXiv 2203.16406](https://arxiv.org/abs/2203.16406)
- 算法与动作表示：PPO + GAE，分布式自博弈；地主与两个农民分别维护模型，各自只用自己的数据对最新对手训练；把 27,472 个原始动作抽象为 621 个抽象动作供 actor 学习，再解码为具体出牌 — [arXiv 2203.16406](https://arxiv.org/abs/2203.16406)
- 奖励：主训练阶段用 ADP 基础奖励 + 设计的“oracle reward/node reward”（利用完美信息的中间奖励），“extremely useful for accelerating convergence”；最后阶段去掉 oracle reward 仅用 ADP 微调 — [arXiv 2203.16406](https://arxiv.org/abs/2203.16406)
- 算力：880 CPU 核 + 8 GPU，Horovod 同步，总 batch 1024 — [arXiv 2203.16406](https://arxiv.org/abs/2203.16406)
- 结果（10k 副牌锦标赛，无误差条）：PerfectDou 对公开版 DouZero WP 0.543、ADP +0.143；对 DeltaDou 0.584/+0.420；对 RHCP-v2 0.543/+0.506；对 CQN 0.862/+2.090 — [arXiv 2203.16406](https://arxiv.org/abs/2203.16406)
- 样本效率与消融（100k 副牌）：PerfectDou（1e9 样本）对 DouZero（~1e9）WP 0.732/ADP 1.270，对 DouZero（~1e10）0.524/0.014；ImperfectDou（critic 也只看不完美特征）对 DouZero（1e10）0.486/−0.057；RewardlessDou（去掉 node reward）0.540/−0.201（WP 高但大量丢分）；Vanilla PPO 0.346/−0.709 — [arXiv 2203.16406](https://arxiv.org/abs/2203.16406)
- 推理时延（单核 Xeon Gold 6130）：DouZero 每步约 2 ms，PerfectDou 约 6 ms（模型前向 1.9 ms vs 4 ms）— [arXiv 2203.16406](https://arxiv.org/abs/2203.16406)
- 局限：只处理出牌阶段，不含叫牌；对人类对局结果在附录（本次未读）— [arXiv 2203.16406](https://arxiv.org/abs/2203.16406)

**后续斗地主工作（2022–2024）**
- DouZero+（Zhao et al., IEEE CoG 2022）：对手动作建模 + coach-guided learning；PerfectDou 评价为“reaching limited improvements” — [arXiv 2203.16406](https://arxiv.org/abs/2203.16406)；引文信息见 [DanZero+ 参考文献](https://arxiv.org/abs/2312.02561)
- AlphaDou（Chang Lei, Huan Lei；arXiv 2407.10279，2024-07，无同行评审 venue）：修改 DMC，让网络同时估计胜率与期望得分，用期望值剪枝动作空间、按胜率选策略，从而把叫牌与出牌统一到端到端模型；摘要称在公开模型中达 SOTA，但摘要页无具体数字、无代码链接 — [arXiv 2407.10279](https://arxiv.org/abs/2407.10279)

### Inferences
- CCG 的一个“回合”通常是多个子动作（出牌+指定目标+攻击顺序），合法动作集变长且很大，与斗地主同构。DouZero 式 Q(s,a)（动作作为输入特征而非输出 logits）天然支持变长动作集与对少见动作的泛化，可直接用于给“候选动作/候选回合序列”打分。
- DMC（整局回报回归、无自举）在“终局奖励 + 局长中等”的游戏上稳定，适合 CCG 的胜负奖励；但其方差需靠大量并行模拟与配对评估抵消。
- PTIE 对 CCG 几乎可直接照搬：训练时 critic 可看对手手牌与牌库顺序（模拟器中可得），部署时 actor 只看公开信息；PerfectDou 消融显示“特权 critic + 中间奖励”主要换来样本效率（1e9 样本即超过 1e10 样本的 DouZero）。
- DouZero 的 WP vs ADP 对比提示：CCG 中“胜率”与“血量差/节奏”等替代目标会学出不同风格，奖励选择需与评估指标一致。

### Gaps
- PerfectDou 对人类玩家的对战结果、oracle reward 的具体公式（论文 §4.4）本次未读到。
- AlphaDou 与 DouZero/PerfectDou 的数值对比、算力、是否开源：摘要页未给，未核实。
- 两篇论文的锦标赛表均无置信区间；10k 副牌 WP 0.543 的统计显著性无法从原文直接判断（DouZero 的 Elo 部分给了 5 种子标准差）。

## 2. 其他“爬梯/出完牌”类游戏：掼蛋（DanZero 系列及后续）与锄大地（Big Two）

### Takeaway
掼蛋 AI 基本沿用 DouZero 的 DMC 路线（DanZero，IEEE CoG 2023），再用“DMC 预训练模型筛 top-k 候选 + PPO 在候选上选择”解决策略梯度在超大动作空间上的不可行（DanZero+，IEEE ToG 2024）；2026 年出现了 OpenGuanDan 基准与一篇重要的反例研究：用“冻结的胜率预测器的变化量 ΔΦ”做轮级监督，单个种子显著变强，但 10 个种子合并后效果区间含 0——“可预测 ≠ 可优化”。锄大地方向只有较轻量的 PPO 自博弈工作。

### Cited Findings
**DanZero（掼蛋）**
- 引用：Yudong Lu, Jian Zhao, Youpeng Zhao, Wengang Zhou, Houqiang Li（中国科大）. *DanZero: Mastering GuanDan Game with Reinforcement Learning*. arXiv 2210.17087（2022-10）；DanZero+ 一文称初版“accepted by IEEE Conference on Games 2023” — [arXiv 2210.17087](https://arxiv.org/abs/2210.17087)；[arXiv 2312.02561](https://arxiv.org/abs/2312.02561)
- 游戏特征：两副牌、4 人两队、每人 27 张；花色有意义；“级牌”和红桃级牌作“逢人配”（万能牌）；多轮升级直到过 A，每个智能体每局决策 >100 次（斗地主约 10 次）；有人出完后变成 2 打 1 等不对称局面；动作空间达 10^6、合法动作达 10^4；进贡/还贡阶段 — [arXiv 2210.17087](https://arxiv.org/abs/2210.17087)
- 表示：每个牌组为 54 维向量（每张牌取值 0/1/2，保留花色）；状态 513 维：自己手牌、剩余未见牌、上家需压的牌、队友上一手（出完置 −1）、其余三家剩余张数、其余三家已出牌、两队级别、万能牌可组成炸弹/同花顺等的标志位；动作 54 维；拼接 567 维 → MLP → Q(s,a) — [arXiv 2210.17087](https://arxiv.org/abs/2210.17087)
- 算法：DMC + 分布式自博弈（80 个 actor），ε-greedy；learner 端把 actor 端 Q 与 learner 端 Q 的比值裁剪到 [1−λ, 1+λ] 以处理分布式延迟；奖励按轮次：头游队伍依队友名次（二游/三游/末游）得 +3/+2/+1，输方取负；打 A 时特殊处理。进贡阶段用启发式规则且不存训练数据 — [arXiv 2210.17087](https://arxiv.org/abs/2210.17087)
- 算力：摘要写“训练 30 天，160 CPU + 1 GPU”；正文实验节写“4 颗 Xeon Gold 6252 + 1 块 RTX 3070”（两处表述口径不同）— [arXiv 2210.17087](https://arxiv.org/abs/2210.17087)
- 评估：对“第一届中国人工智能掼蛋大赛”前 8 名规则 bot，各 1000 局（两队对抗），30 天模型胜率 82.61%（对第 2 名）至 100%；去掉万能牌标志位的消融版对完整版 46.55%；对 10 名人类玩家 100 余局平均胜率 60%。无置信区间 — [arXiv 2210.17087](https://arxiv.org/abs/2210.17087)
- 局限（作者）：训练耗时长；进贡阶段仍靠规则 — [arXiv 2210.17087](https://arxiv.org/abs/2210.17087)

**DanZero+**
- 引用：Youpeng Zhao, Yudong Lu, Jian Zhao, Wengang Zhou, Houqiang Li. *DanZero+: Dominating the GuanDan Game through Reinforcement Learning*. arXiv 2312.02561（2023-12）；后续论文引为 IEEE Transactions on Games 16(4):914–926, 2024（IEEE 页面本次未打开）。代码：github.com/submit-paper/Danzero_plus — [arXiv 2312.02561](https://arxiv.org/abs/2312.02561)；venue 引文见 [arXiv 2610.29411](https://arxiv.org/abs/2610.29411)
- 方法：先用 DMC 训练好的模型作为“教师/预训练模型”筛出 Q 值最高的 k 个候选动作（实验取 k=2），PPO 网络输入 (s, a1..ak) 输出 k 个 logits 和 V(s)；不足 k 个合法动作时用 −1 填充并加合法性特征。作者分析：直接对全部合法动作做策略梯度时 learner 批处理复杂度为 O(n)，筛选后约 O(k)；初始状态合法动作可 >5000 — [arXiv 2312.02561](https://arxiv.org/abs/2312.02561)
- 人类评估：10 名研究生两两组队，AI 在 100 局中赢 71 局（原文措辞为“71 rounds out of 100 games”；与 DanZero 初版的“60%”为不同实验）— [arXiv 2312.02561](https://arxiv.org/abs/2312.02561)

**OpenGuanDan（2026 基准）**
- 引用：Chao Li, Shangdong Yang, Chiheng Zhan, Zhenxing Ge, Yujing Hu, Bingkun Bao, Xingguo Chen, Yang Gao. *OpenGuanDan: A Large-Scale Imperfect Information Game Benchmark*. arXiv 2602.00676（2026-01-31）。单位含南京邮电、南京大学、网易伏羲 — [arXiv 2602.00676](https://arxiv.org/abs/2602.00676)
- 内容：高效模拟与评测学习型/规则型掼蛋智能体；每个玩家独立 API，支持人机对局与 LLM 接入；所有智能体两两对战 + 人机对战。结论：学习型显著强于规则型，但尚未达到超人水平；GitHub 公开 — [arXiv 2602.00676](https://arxiv.org/abs/2602.00676)

**“预测–优化鸿沟”（2026，掼蛋，价值/奖励信号的重要反例）**
- 引用：Qicheng Zou, Biao Yuan, Siyu Song, Wentao Liu, Xiaokun Wang. *The Predictive–Optimization Gap in GuanDan Self-Play*. arXiv 2610.29411（2026-10-21）。单位：UCSD、Chabiyue（上海）信息技术 — [arXiv 2610.29411](https://arxiv.org/abs/2610.29411)
- 设计：基线标签沿用 DanZero 式“轮级 MC 目标” G_base = 本轮带符号升级数 + 整场胜负（广播给本轮每个已执行动作）；干预组加 β·ΔΦ，其中 Φ 是冻结的、只用公开对局状态（27 维）的 L2 逻辑回归 + Platt 校准的整场胜率预测器，ΔΦ=Φ(轮后)−Φ(轮前)。作者明确指出这只是“受势函数差启发”，不满足 PBRS 的策略不变性保证，也不是因果信用分配；只监督已执行动作，未执行的合法动作没有反事实目标 — [arXiv 2610.29411](https://arxiv.org/abs/2610.29411)
- 数据与网络：用 2,000 场完整比赛（24,636 轮、2,398,084 次决策）训练/验证/测试 Φ；Q 网络 4,961,793 参数（638 维状态残差 MLP、94 维动作历史 GRU、89 维候选动作 MLP）；每迭代 250 场新比赛、共 8 迭代 — [arXiv 2610.29411](https://arxiv.org/abs/2610.29411)
- 结果：Φ 在留出数据上确有增量预测力；选出的 seed-1 Progress-10 检查点在锁定的 1,000 对“交换队伍”配对评测中对匹配基线 MeanDelta 0.143，95% CI [0.103, 0.183]（双胜/一胜一负/双负 = 293/557/150，约合单场胜率 57.2%）；但预注册复现的 5 个种子（6–10）均值 −0.056，95% CI [−0.083, −0.030]，0/5 为正；10 种子合并 −0.030 [−0.084, 0.025]，区间含 0 — [arXiv 2610.29411](https://arxiv.org/abs/2610.29411)
- 局限（作者）：单一游戏、单一 DMC 学习器；冻结预测器在后期策略下有分布漂移；10 对种子样本量有限 — [arXiv 2610.29411](https://arxiv.org/abs/2610.29411)

**锄大地（Big Two）**
- Henry Charlesworth. *Application of Self-Play Reinforcement Learning to a Four-Player Game of Imperfect Information*. arXiv 1808.10442（2018-08，预印本）：纯 PPO 自博弈、无树搜索，摘要称在较短训练后“outperforms amateur human players”；摘要页无数字、无代码链接 — [arXiv 1808.10442](https://arxiv.org/abs/1808.10442)
- Aalok Patwa. *Self-Play Reinforcement Learning under Imperfect Information in Big 2*. arXiv 2605.28863（2026-05）：在相同训练预算下比较 PPO、MC Q 近似、SARSA、Q-learning；适度熵正则有助于 PPO；“当前策略自博弈”优于“历史检查点自博弈”和“固定对手训练”；PPO 对随机/贪心/启发式对手最好；摘要页无具体胜率与置信区间 — [arXiv 2605.28863](https://arxiv.org/abs/2605.28863)

### Inferences
- DanZero+ 的“价值网络筛候选 → 策略网络在小候选集上做 PPO”是把 DMC 与策略梯度结合的实用模式，可迁移到 CCG：先用 Q(s,a) 或启发式在整回合动作序列中筛 top-k，再在 top-k 上做策略优化/搜索。
- 2026 掼蛋鸿沟论文与 Suphx 的全局奖励预测（见第 3 节）方向相反：同样是“预测终局胜率的差分作为中间奖励”，Suphx 报告有效（单次训练、离线大样本评测），掼蛋论文显示跨种子不可靠。对 CCG 的含义：若用学到的价值差分做 reward shaping 或作为子目标，必须做多种子复现、配对评测，而不能只看一个好检查点。
- “交换队伍的配对评测 + 双胜/分裂/双负计数”是低方差评估设计，可直接用于 CCG 的“同一副牌序/同一随机种子、交换先后手”的复式评估。

### Gaps
- DanZero+ 中 PPO 版相对 DMC 版与规则 bot 的具体胜率曲线数字本次未抽取。
- 2024 年“Mastering the Game of Guandan with Deep Reinforcement Learning and Behavior Regulating”（arXiv 2402.13582）与“基于心智理论的掼蛋 LLM 智能体”（arXiv 2408.02559）只在检索列表中见到，未打开 **【未核实】**。
- OpenGuanDan 的模拟速度、所含智能体列表、人机对战数字：摘要页未给。
- Big Two 两篇均无可引用的数字结果；未找到 Big Two 的强基准或人类高手评测。

## 3. 麻将：Suphx（2020）及之后

### Takeaway
Suphx（微软亚洲研究院，2020）用“监督学习初始化 + 自博弈策略梯度 + 三项新技术”（全局奖励预测、oracle guiding、参数化蒙特卡洛策略自适应 pMCPA）在天凤达到 10 段、稳定段位 8.74，高于此前 AI 与顶尖人类宏观玩家；三项技术分别对应“多局赛制的信用分配”“特权信息加速训练”“运行时针对已知手牌微调策略”，都与 CCG 高度相关。之后的麻将工作主要是竞赛（IJCAI 2020/2022/2023 国标麻将）、开源模拟器（Mjx、Mortal、2026 年 GPU 化的 Mahjax）和 LLM 迁移，公开文献中未见在天凤上明确超越 Suphx 的同行评审结果。

### Cited Findings
**Suphx**
- 引用：Junjie Li, Sotetsu Koyamada, Qiwei Ye, Guoqing Liu, Chao Wang, Ruihan Yang, Li Zhao, Tao Qin, Tie-Yan Liu, Hsiao-Wuen Hon. *Suphx: Mastering Mahjong with Deep Reinforcement Learning*. arXiv 2003.13590（2020-03/04，预印本；论文内未标注同行评审 venue）— [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)
- 游戏：4 人日本立直麻将。每家 13 张暗牌、14 张王牌（全员不可见）、70 张牌山；每个信息集平均 >10^48 个不可区分隐藏状态；吃碰杠和荣和会打断顺序，难以建规则博弈树，故 MCTS/CFR 难以直接用 — [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)
- 模型与表示：5 个 CNN（打牌、立直、吃、碰、杠），输入为 34×D 的牌面通道（打牌/立直 34×838，吃碰杠 34×958），50 个 3×1 卷积残差块、256 通道；另含“look-ahead”特征编码各种和牌可能性及得分 — [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)
- 监督学习：天凤高段人类日志；样本量 打牌 15M、立直 5M、吃 10M、碰 10M、杠 4M；测试准确率 76.7%/85.7%/95.0%/91.9%/94.0% — [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)
- RL：分布式策略梯度 + 重要性采样处理异步陈旧数据 + 熵正则；实验中只对打牌模型做 RL，其余四个沿用 SL — [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)
- 全局奖励预测：一场 8–12 局（小局），小局得分不能反映好坏（领先者末局会故意放铳保名次），整场奖励又无法区分各小局；用 2 层 GRU + 2 层全连接的预测器 Φ（输入每小局的本局得分、累计得分、庄位、连庄数、立直棒），以天凤人类日志 MSE 回归整场最终奖励；自博弈中第 k 小局的奖励 = Φ(x^k) − Φ(x^{k−1}) — [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)
- Oracle guiding：先训练能看到他家暗牌与牌山的 oracle 智能体，再对“完美特征”乘以伯努利 dropout 掩码，保留概率 γ_t 从 1 衰减到 0，平滑过渡为普通智能体；之后继续训练时学习率降为 1/10，并拒绝重要性权重过大的样本，否则不稳定。作者称简单的知识蒸馏效果不好（普通智能体难以模仿远强于它的 oracle）— [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)
- pMCPA（运行时策略自适应）：每小局开始拿到手牌后，随机采样三家手牌与牌山 K 次，用离线策略 rollout 完整轨迹，再用这些轨迹做梯度更新得到“针对本手牌”的策略，本局结束后重置。实验：固定手牌模拟 100K 条轨迹，自适应 RL-2 对未自适应 RL-2 胜率 66%（仅在数百个初始局上测试）；因天凤有时限，正式上线的 Suphx 未启用 pMCPA — [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)
- 算力与离线评测：每个 RL 智能体用 150 万局训练，44 GPU（4 Titan XP 参数服务器 + 40 K80 自博弈）2 天；离线评测：生成 100 万局、对 3 个 SL-weak 对手，评一个智能体需 20 块 K80 两天；对 80 万局重采样 1000 次给出稳定段位的四分位距（箱线图）。RL-basic < RL-1（+全局奖励预测）< RL-2（+oracle guiding）— [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)
- 在线评测（天凤“特上卓”，因凤凰卓只对 7 段以上人类开放）：Suphx（≈RL-2，约 250 万局训练）5,760 局，记录段位 10 段、稳定段位 8.74；Bakuuchi（东京大学，30,516 局）6.59；NAGA（Dwango，9,649 局）6.64；顶尖人类宏观玩家（8,031 局）7.46。名次分布 29.3/27.5/24.4/18.7%，放铳率 10.06%；称高于天凤 99.99% 的段位人类 — [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)
- 作者自述局限/未来：奖励预测器输入有限、应考虑牌局难度；可尝试“oracle critic”或同时训练 oracle 与普通智能体做约束蒸馏（初步实验“works quite well”）；pMCPA 可在每次打牌后持续自适应并摊销计算 — [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)
- 代码：论文中未提及开源（本次未找到 Suphx 代码）— [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)

**Suphx 之后**
- IJCAI 2024 Demo：Yunlong Lu, Wenxin Li（北大）. *Mahjong AI Competition: Exploring AI Application in Complex Real-World Games*. IJCAI-24 Demo Track, pp. 8733–8736。在 Botzone 上举办 IJCAI 2020/2022/2023 三届国标麻将（MCR，81 番种、8 番起和）AI 竞赛，瑞士轮 + 复式赛（每组 24 局）降运气；2020 年提供人类对局数据，2022/2023 年提供历届强 AI 的自博弈对局，并开源 Python/C++ 算番库。顶尖方法：向听数搜索树+规则（被学习方法超越）；CNN（ResNet/ResNeXt）监督学习 + 牌对称数据增强，2023 冠军（腾讯）加入向听特征；2020 头部队伍用 PPO+IMPALA 自博弈、SL 热启动；2023 第五名报告有限算力下 DQN 优于 PPO。开放问题：训练进度难评估、RL 不稳定、某些番型永远学不会 — [IJCAI 2024 proceedings](https://ijcai.org/proceedings/2024/1020)
- Mahjax：Soichiro Nishimori, Shinri Okano, Keigo Habara, Sotetsu Koyamada, Eason Yu, Masashi Sugiyama. *Mahjax: A GPU-Accelerated Mahjong Simulator for Reinforcement Learning in JAX*. arXiv 2605.20577（2026-05）。8×A100 上无赤宝牌规则最高 200 万步/秒、有赤宝牌 100 万步/秒；摘要页未给与 Mjx/Mortal 的对比和 RL 基线数字 — [arXiv 2605.20577](https://arxiv.org/abs/2605.20577)
- LLM 立直麻将：见第 7 节 LLM4CardGame（用天凤人类数据微调，Mortal 仅作评测对手）— [arXiv HTML 2509.01328](https://arxiv.org/html/2509.01328)

### Inferences
- 全局奖励预测 ↔ CCG 的“BO3/天梯分/赛事积分”或“整局胜率对回合的信用分配”：可训练一个只看公开状态的胜率预测器，用回合前后差分做回合级奖励。但结合第 2 节 2026 掼蛋结果，这种信号要做多种子验证。
- Oracle guiding 与 PerfectDou PTIE 是两种不同的特权信息用法：前者特权信息进入 actor 再逐步 dropout，后者只进 critic。对 CCG（对手手牌、牌库顺序在模拟器中可得）两者都可行；PTIE 实现更简单、推理时无需 dropout 过渡。
- pMCPA 本质是“已知自己手牌/牌组后，对对手隐藏信息做确定化采样 + 在采样轨迹上做策略微调”，与 CCG 的确定化（determinization）rollout 思想一致，但用参数更新代替树统计，能泛化到未访问状态；代价是在线计算量大（Suphx 因时限未在天凤启用）。
- IJCAI 麻将竞赛用“复式赛”控制发牌运气，这与 CCG 评估中固定牌序、交换先后手的配对评估是同一思路。

### Gaps
- 腾讯 LuckyJ 等商业麻将 AI 的天凤成绩、方法：本次未找到可打开的一手来源。
- Mortal（开源，Rust 模拟器 libriichi）与 Mjx（Koyamada et al., IEEE CoG 2022）的吞吐量等信息仅见于搜索摘要 **【未核实】**。
- “Variational Oracle Guiding”（ICLR 2022，在麻将上测试）未检索到原文，本次未覆盖。
- 2026 年 “Text Is the Bottleneck: A Small-Scale Replication of LLM Game Playing in Riichi Mahjong”（arXiv 2610.34791）仅见于检索列表 **【未核实】**。

## 4. 桥牌：NooK（NukkAI 2022）、Ben 及叫牌/打牌智能体

### Takeaway
NooK（2022-03）在“只考庄家打牌、合约固定 3NT、对手为两个机器人防守”的受限挑战中胜过 8 位世界冠军，方法为（据帝国理工新闻）概率归纳逻辑编程的“白盒”系统，但没有同行评审论文，且外界批评测试格式过窄；开源 Ben 用神经网络叫牌 + 双明手求解器（DDS）打牌；2024 年 IEEE CoG 的可复现基线用“WBridge5 生成数据的监督预训练 + PPO 虚拟自博弈 + 基于 DDS 的奖励”，对 WBridge5 取得 +1.24 IMP/副（±0.19 s.e.，1000 副）。

### Cited Findings
- NooK（NukkAI，法国）：2022-03-30 帝国理工新闻：8 位世界冠军在巴黎两天赛事中连续打 800 副（80 组×10 副），只比打牌阶段，每位冠军打自己与明手的牌，对抗两个此前使用过的机器人对手；Nook “by a substantial margin” 胜过冠军们的成绩；方法基于 Stephen Muggleton 团队二十年的概率归纳逻辑编程（PILP），定位为“白盒”AI；新闻未引用论文 — [Imperial College News](https://www.imperial.ac.uk/news/235238/ai-based-imperial-research-beats-world/)
- 批评（LessWrong，桥牌从业者撰文）：NooK 只当庄家，无叫牌、无防守、无同伴；合约始终 3NT；对手是两个“一致且可预测”的顶级桥牌机器人，NooK 可能学到了确定性机器人的习惯，这是“对其世界级声明最大的问号”；欺骗与隐藏自己牌型未经测试；结论“Bridge has not been conquered by AI … yet!” — [LessWrong](https://www.lesswrong.com/posts/yHxmJch8dJoH6dwwz/so-has-ai-conquered-bridge)
- NooK 胜出组别比例“67% 或 83%”只见于检索摘要（媒体报道）**【未核实】**；未找到 NukkAI 的同行评审论文。
- Ben（Lorand Dali，GitHub lorserker/ben，GPL-3.0；自引 Dali, L. (2022) “Bridge Engine”）：开源桥牌引擎；叫牌基于神经网络，打牌使用双明手求解器 dds3，教程提到“按叫牌过程采样一致的手牌”；可经 Blue Chip Bridge 协议接入牌桌管理器，有 Web UI、WebSocket、REST API；局限：不能理解叫品解释与防守信号；页面未报告对其他机器人的实测强度 — [GitHub lorserker/ben](https://github.com/lorserker/ben)
- 可复现叫牌基线：Haruka Kita, Sotetsu Koyamada, Yotaro Yamaguchi, Shin Ishii. *A Simple, Solid, and Reproducible Baseline for Bridge Bidding AI*. IEEE CoG 2024（arXiv 2406.10306）。监督预训练数据：OpenSpiel 提供、由 WBridge5 生成的 SAYC 体系数据 100 万副；之后 PPO + 虚拟自博弈（对手从历史检查点均匀采样）；网络 4 层 MLP（1024 单元），输出 38 个叫品的策略与价值；环境为 Pgx（JAX），预计算 DDS 数据 1250 万副训练用，奖励由 DDS 结果计算；8192 个向量化环境。对 WBridge5（最高难度）+1.24 IMP/副（±0.19 标准误，1000 局）；算力未报告；代码与模型：github.com/harukaki/brl — [arXiv 2406.10306](https://arxiv.org/abs/2406.10306)；[arXiv HTML](https://arxiv.org/html/2406.10306)
- DeepMind 人机合作叫牌：Edward Lockhart, Neil Burch, Nolan Bard, Sebastian Borgeaud, Tom Eccles, Lucas Smaira, Ray Smith. *Human-Agent Cooperation in Bridge Bidding*. arXiv 2011.14124（2020-11）。用第三方手写的“与人类兼容”的 bot 生成初始训练数据与做评估，结合模仿学习、搜索与策略迭代；摘要称在自博弈、与既有 bot 搭档、与人类搭档三种设置均达 SOTA，摘要页无数字 — [arXiv 2011.14124](https://arxiv.org/abs/2011.14124)

### Inferences
- 桥牌打牌普遍依赖“按已知约束（叫牌、已出牌）采样隐藏手牌 + 双明手求解器评估”，即确定化 + 完美信息求解；这与 CCG 中“按对手职业/已出牌采样对手手牌/牌组 + 完美信息搜索”同构，也继承了其已知缺陷（strategy fusion）。
- 2024 叫牌基线的“DDS 预计算结果作为奖励”是一种“用完美信息求解器给不完全信息决策打分”的做法，对 CCG 的启示是：可用“看穿对手手牌的求解器/rollout 结果”作为训练标签或 critic 目标（与 PTIE 一脉相承）。
- NooK 的争议说明：对固定、可预测的机器人对手取得的结果不能外推为对人类的全面优势；CCG 评测也应使用多样对手池。

### Gaps
- NooK 的算法细节、论文、胜出比例均无一手技术文献可核。
- Ben 的训练数据来源与对 WBridge5/GIB 等的实测强度在仓库首页未给出。
- 未覆盖：Rong, Qin, An（AAMAS 2019，arXiv 1903.00900）、Yeh & Lin（arXiv 1607.03290）、BridgeHand2Vec（arXiv 2310.06624）、Gong et al. 2019（Facebook，端到端叫牌）、Tian et al. NeurIPS 2020（Joint Policy Search）——仅在检索列表或记忆中，未打开 **【未核实】**。

## 5. Hanabi：挑战基准、SAD、Off-Belief Learning 与信念建模

### Takeaway
Hanabi 挑战（Artificial Intelligence 2020）把“完全合作 + 不完全信息 + 受限通信”确立为基准并发现：自博弈学到的约定极其脆弱，与陌生队友（ad-hoc）合作时分数接近 0；SAD（ICLR 2020）用“训练时额外广播贪心动作”化解探索噪声与可解释性的矛盾，2 人局最好模型 24.08；OBL（ICML 2021）用“过去动作按基准策略 π0 解释、未来按当前策略 π1”的反事实目标 + 学得的信念模型，得到唯一、可跨训练复现、对陌生队友更鲁棒的策略。2026 年的 LLM 研究显示，即使加程序化贝叶斯推理上下文，最强 LLM 平均仍只有 15 分左右。

### Cited Findings
- Hanabi Challenge：Nolan Bard, Jakob N. Foerster, Sarath Chandar, Neil Burch, Marc Lanctot, H. Francis Song, Emilio Parisotto, Vincent Dumoulin, Subhodeep Moitra, Edward Hughes, Iain Dunning, Shibl Mourad, Hugo Larochelle, Marc G. Bellemare, Michael Bowling. *The Hanabi Challenge: A New Frontier for AI Research*. Artificial Intelligence（DOI 10.1016/j.artint.2019.103216，arXiv 2019-02 初稿）— [arXiv 1902.00506](https://arxiv.org/abs/1902.00506)
- 内容（据论文结构化摘要）：开源 Hanabi Learning Environment（Python/C++，Gym 式接口；默认观测包含由提示推出的“卡牌知识”，约 0.1 ms/步）；两个挑战：自博弈（样本受限 1e8 步 / 不限）与 ad-hoc 合作（与未见过的队友，仅 10 局热身）；基线 Rainbow、ACHA（A2C/IMPALA + PBT，>20B 步）、BAD，以及手写 bot（SmartBot、HatBot/WTFWThat、FireFlower）。发现：3–5 人局学习型智能体不如手写 bot（WTFWThat 4 人 24.83、5 人 24.89）；独立训练的学习型智能体互相配合时分数骤降到接近 0 — [arXiv 1902.00506](https://arxiv.org/abs/1902.00506)
- 基线数字（SAD 论文转引 Bard et al.）：Rainbow 2/3/4/5 人 20.64/18.71/18.00/15.26；ACHA 22.73/20.24/21.57/16.80；BAD（2 人）23.92，完美局 58.56%（BAD 使用不同的计分惯例：用完生命时保留分数）— [arXiv 1912.02288](https://arxiv.org/abs/1912.02288)
- SAD：Hengyuan Hu, Jakob N. Foerster（FAIR）. *Simplified Action Decoder for Deep Multi-Agent Reinforcement Learning*. ICLR 2020。核心：ε-greedy 探索使动作对队友“不够有信息量”；训练时每步执行一个探索动作，同时把“贪心动作”作为额外输入广播给队友（集中训练），测试时 ε=0 不再需要该通道；可选辅助任务预测自己每张牌的状态（可打/可弃/未知）。实现：分布式循环 DQN（1 层 512 FC + 2 层 512 LSTM，dueling，优先回放，n-step，double Q），VDN 联合 Q；BAD 的 V0-Belief 作为特征。代码：github.com/facebookresearch/Hanabi_SAD — [arXiv 1912.02288](https://arxiv.org/abs/1912.02288)
- SAD 结果：13 次独立训练、每模型 10 万局评测。最好模型（表 2）：SAD 2/3/4/5 人 24.01/23.93/23.81/23.01（完美局 52.39%/48.05%/41.45%/13.93%）；SAD+Aux 2 人 24.08（56.09%）。13 次平均（表 1）：SAD 23.87±0.03/23.69±0.05/23.27±0.16/22.06±0.23；辅助任务只对 2 人局有帮助，3–5 人反而有害。训练 72 小时、消耗数十亿样本，3–5 人局尚未收敛；与 hat-coding 手写策略仍有差距 — [arXiv 1912.02288](https://arxiv.org/abs/1912.02288)
- BAD（Foerster et al., ICML 2019，据 SAD 论文描述）：在确定性部分策略空间探索，并显式跟踪“公共知识贝叶斯信念”；代价是计算量大、需要游戏动力学的专家知识、依赖 PBT — [arXiv 1912.02288](https://arxiv.org/abs/1912.02288)
- OBL：Hengyuan Hu, Adam Lerer, Brandon Cui, David Wu, Luis Pineda, Noam Brown, Jakob Foerster. *Off-Belief Learning*. ICML 2021, PMLR 139:4369–4379（注：PMLR 页面作者列表为 6 人、不含 David Wu，arXiv 版为 7 人）— [arXiv 2103.04000](https://arxiv.org/abs/2103.04000)；[PMLR](https://proceedings.mlr.press/v139/hu21c.html)
- OBL 方法（据论文结构化摘要）：反事实价值 Q_{π0→π1}：当前信念按“过去动作由 π0 产生”计算，未来由 π1 执行；π1 对 Q 取温度 T 的 softmax。定理：T>0 时 OBL 算子给出唯一策略（独立训练可复现）；是策略改进算子；π0 为均匀随机时得到“最优 grounded 策略”（不依赖任意约定）；可迭代成层级 OBL L1→L4。深度实现 LB-OBL：用监督学习训练信念模型 B̂_{π0}（给定行动-观测历史预测隐藏手牌），在其采样的“虚构状态”上前推并自举 Q 目标；骨干 R2D2 — [arXiv 2103.04000](https://arxiv.org/abs/2103.04000)
- OBL 数字（据论文结构化摘要，建议引用前核对原文表格）：OBL L1 自博弈 20.92、交叉对局 20.85；L4 自博弈 24.10、交叉 23.76，高于 Other-Play 交叉 21.77；3 人局 L4 交叉 23.02 vs OP 17.36；与模仿人类的 Clone Bot 配合优于以往方法 — [arXiv 2103.04000](https://arxiv.org/abs/2103.04000)
- LLM Hanabi（2026）：Mahesh Ramesh, Kaousheik Jayakumar, Aswinkumar Ramkumar, Pavan Thodima, Aniket Rege, Emmanouil-Vasileios Vlatakis-Gkaragkounis. *Sparks of Cooperative Reasoning: LLMs as Strategic Hanabi Agents*. arXiv 2601.18077（2026-01，v3 2026-08）。17 个 LLM（4B–600B+），2–5 人；三种上下文：Watson（仅显式卡牌信息）、Sherlock（程序化、贝叶斯式推理结果）、Mycroft（多轮工作记忆）。Sherlock 下最强推理模型平均 >15 分；有经验的人类与专用 Hanabi 智能体稳定 >20。对 Qwen3-Instruct 4B 做 SFT 与 RL 微调分别提升 21% 与 156%，RL 版距 o4-mini 约 3 分以内、超 GPT-4.1 52%。发布 HanabiLogs（1,520 局）与 HanabiRewards（560 局，含逐步价值标注）— [arXiv 2601.18077](https://arxiv.org/abs/2601.18077)

### Inferences
- 1v1 CCG 不是合作博弈，SAD/OBL 的“约定形成”问题不直接适用；但其信念建模工具可直接迁移：LB-OBL 的“监督学习训练的信念模型（由历史预测隐藏牌）+ 从信念采样虚构状态做目标计算”可用来替代均匀确定化采样对手手牌。
- OBL 的“反事实目标”（固定对过去的解释、只优化未来）提供了一种在不完全信息下构造无偏 Q 目标的方式，与 DMC“只监督已执行动作”形成对照。
- Hanabi 的 ad-hoc 崩溃现象提示：自博弈得到的 CCG 策略可能过拟合于自身对手模型（如“对手一定会解场”），需要对手池/人类风格对手评测。

### Gaps
- SPARTA（Lerer et al., AAAI 2020，Hanabi 中的搜索）、Learned Belief Search、Other-Play（ICML 2020）原文本次未打开。
- OBL 的具体数字来自 alphaXiv 结构化摘要而非直接读表，标为待核。
- Hanabi Challenge 中 ACHA 的算力（“约 100 CPU 年”等）未在一手文本中读到，未采用。

## 6. 随机博弈中的基于模型规划：Stochastic MuZero、Gumbel MuZero、带机会节点的 AlphaZero 式方法，以及在卡牌游戏上的应用

### Takeaway
Stochastic MuZero（ICLR 2022）把每次转移拆成“确定性的 动作→afterstate”与“随机的 afterstate→下一状态（机会结果 c）”，用 VQ-VAE（固定 one-hot 码本）学习离散机会结果，搜索树在决策节点与机会节点间交替；在 2048、西洋双陆棋上达到或超过 SOTA（双陆棋以远小于 GNUbg 的搜索量胜过 GNUbg Grandmaster），在围棋上与 MuZero 持平。Gumbel AlphaZero/MuZero（ICLR 2022）用“无放回 Gumbel 采样 + 根节点 Sequential Halving”保证即使模拟次数很少也能策略改进。二者都不处理隐藏信息；截至 2026-12，在卡牌游戏上的公开应用很少，可核实的只有 2026 年 Skyjo 上的 MuZero 变体（SkyNet）。

### Cited Findings
- 引用：Ioannis Antonoglou, Julian Schrittwieser, Sherjil Ozair, Thomas Hubert, David Silver. *Planning in Stochastic Environments with a Learned Model*（Stochastic MuZero）. ICLR 2022。摘要：以往 MuZero 类方法局限于确定性模型；Stochastic MuZero 学习含 afterstate 的随机模型并做随机树搜索；在 2048 与双陆棋等单/多智能体环境达到或超过 SOTA，在围棋上与 MuZero 持平 — [ICLR 2022 virtual poster](https://iclr.cc/virtual/2022/poster/6832)（OpenReview 页面因浏览器验证无法访问，未绕过）
- 方法细节（第一作者之一 Schrittwieser 的博客）：转移拆为 s_t →（动作）→ afterstate →（机会结果 c_t）→ s_{t+1}；双陆棋中 afterstate 即“走完棋、掷骰前”的局面；MCTS 在决策节点用 pUCT 选动作、在机会节点按预测概率采样结果；训练时机会结果由能看到未来观测的编码器产生，用固定 one-hot 码本的 VQ-VAE 变体（含 commitment loss）；模型在 MuZero 之上新增 afterstate dynamics 与 afterstate prediction 两个函数 — [Julian Schrittwieser 博客](https://www.julian.ac/blog/2022/05/15/planning-in-stochastic-environments-with-a-learned-model)
- 结果（同上，博客正文只给定性结论，数字在图中）：2048 上不依赖模拟器知识却超过以往依赖模拟器的最佳智能体，且显著强于 MuZero；双陆棋上以小得多的搜索预算胜过 GNUbg Grandmaster（后者平均做 3 层搜索，约 20 个合法走法 × 21 种骰子结果，数百万局面）；围棋上学到的机会分布坍缩为单一结果，与 MuZero 持平 — [Julian Schrittwieser 博客](https://www.julian.ac/blog/2022/05/15/planning-in-stochastic-environments-with-a-learned-model)
- 2048 平均分“约 510,000”只见于检索摘要中某综述的转述 **【未核实】**。
- Gumbel：Ivo Danihelka, Arthur Guez, Julian Schrittwieser, David Silver. *Policy improvement by planning with Gumbel*. ICLR 2022。摘要：AlphaZero 在根节点未访问所有动作时可能无法改进策略网络；提出基于无放回采样的策略改进，并用策略改进替代 AlphaZero 在根和内部节点选择/使用动作的启发式规则；Gumbel AlphaZero 与 Gumbel MuZero 在围棋、国际象棋、Atari 上与 SOTA 持平，且在“少量模拟”规划时显著优于以往 — [ICLR 2022 virtual poster](https://iclr.cc/virtual/2022/poster/6418)
- 开源实现：DeepMind 的 JAX 库 mctx 提供 `muzero_policy` 与 `gumbel_muzero_policy`，并推荐后者；README 称 Gumbel MuZero“在动作价值被正确评估时保证策略改进”；示例生态包括 Pgx（20+ 个向量化 JAX 环境，含双陆棋、国际象棋、将棋、围棋）— [GitHub google-deepmind/mctx](https://github.com/google-deepmind/mctx)
- 卡牌游戏上的应用（2026）：Adam Haile（Milwaukee School of Engineering）. *SkyNet: Belief-Aware Planning in Partially Observable Stochastic Games*. arXiv 2603.27751（2026-03）。游戏 Skyjo（2–8 人，实验为 2 人；150 张牌，3×4 暗牌网格，非零和）。方法：标准 MuZero（非 Stochastic MuZero）+ “决策粒度”的回合拆分（选牌源 / 抽牌后保留或弃 / 选位置，16 维带掩码动作空间），作者称这与 Stochastic MuZero 区分决策节点与机会节点的动机相同；Transformer 编码器（6 层 8 头）；新增以“自我视角”条件化的赢家预测与名次预测辅助头作为“信念感知”表示塑形，不做显式信念跟踪；6 个启发式对手课程 + 历史检查点池（70% 当前策略、30% 历史）；MCTS 模拟数 200→400→600 — [arXiv 2603.27751](https://arxiv.org/abs/2603.27751)
- SkyNet 评估与算力：匹配检查点、交替座位，各 1000 局。迭代 1000 时对基线 MuZero 胜率 75.3%（95% Wilson 区间 [72.5%, 77.9%]，+194 Elo）；迭代 500 时 66.8%（[63.8%, 69.6%]）；早期（125–250 迭代）反而落后。对启发式对手平均胜率 0.720 vs 基线 0.466。T4 节点约 24 小时/100 迭代，DGX H100 约为 T4 的 1.25 倍吞吐。局限：只有 2 人局、无人类对比、辅助头预测的是结果而非显式隐藏牌分布。代码：github.com/DevArtech/skynet — [arXiv 2603.27751](https://arxiv.org/abs/2603.27751)
- SkyNet 的相关工作综述明确指出：Stochastic MuZero（处理机会事件与抽牌）、Gumbel MuZero（低模拟预算）、MuZero Reanalyse 解决的是其他局限，“but not hidden information”；处理隐藏信息的方法有 POMCP、IS-MCTS、ReBeL、Student of Games、BetaZero 等，但更重 — [arXiv 2603.27751](https://arxiv.org/abs/2603.27751)
- 其他仅见于检索摘要的应用 **【未核实】**：一个宝可梦卡牌（PTCG）业余项目称用 Gumbel MuZero + ISMCTS（4 次确定化）+ 合并机会节点；一篇 2022 年 IEEE 论文称 Stochastic + Gumbel MuZero 在 2048 上训练时仅用 3 次模拟达到平均 394,645 分。

### Inferences
- CCG 的随机性（抽牌、随机目标、发现/随机生成卡牌）在“己方决策后、结果揭晓前”天然形成 afterstate；Stochastic MuZero 的“决策节点/机会节点交替 + 学到的离散机会码”可用于这类转移，但需注意：CCG 的抽牌对对手而言同时是隐藏信息，Stochastic MuZero 本身不解决信息集问题，仍需确定化/信念采样（如 OBL 的学得信念模型或 SkyNet 式辅助头）。
- CCG 单回合可能包含很多子动作，搜索预算紧张；Gumbel 的根节点 Sequential Halving 在“少模拟”下仍保证策略改进，适合“每个子决策只给几十次模拟”的设置；mctx 提供现成 JAX 实现。
- SkyNet 的“把一个回合拆成按信息揭示顺序排列的子决策”（先选来源、看到抽到的牌后再决定）对 CCG 尤其重要：发现（Discover）、抽牌后再决策等应拆成独立决策点，否则 MCTS 会把尚未揭示的信息当作已知。

### Gaps
- 未能打开 Stochastic MuZero 与 Gumbel MuZero 的 OpenReview 全文（浏览器验证），因此 2048 分数、双陆棋胜率、Gumbel 在 9×9 围棋少模拟下的具体曲线均未核实。
- 未找到 Stochastic MuZero 或 Gumbel MuZero 在斗地主、麻将、桥牌、Hanabi 上的同行评审应用；AlphaZero 式“显式机会节点”（expectimax 式）在卡牌游戏上的系统性比较也未找到。

## 7. 框架与基准：RLCard、OpenSpiel、Pgx/Botzone，以及包含牌类游戏的 LLM 智能体基准（2024–2026）

### Takeaway
RLCard（IJCAI 2020）是牌类 RL 的事实标准环境，含斗地主、麻将、UNO、Gin Rummy、桥牌与德州扑克等，并内置 DMC/DQN/NFSP/CFR；OpenSpiel（DeepMind，2019）覆盖 n 人、零和/合作/一般和、完美/不完全信息博弈与评估工具；JAX 向量化环境（Pgx、Mahjax）与 Botzone 平台提供高速训练与在线评测。LLM 方向：GTBench（2024）发现 LLM 在概率性博弈中相对更有竞争力；LLM4CardGame（NeurIPS 2025）表明用强 AI 生成的数据做 SFT 可让 7–9B 模型接近教师水平但损害通用能力；BotzoneBench（2026）用分级的游戏 AI 作“锚点”给 LLM 定绝对分。

### Cited Findings
- RLCard：Daochen Zha, Kwei-Herng Lai, Songyi Huang, Yuanpu Cao, Keerthana Reddy, Juan Vargas, Alex Nguyen, Ruzhe Wei, Junyu Guo, Xia Hu. *RLCard: A Platform for Reinforcement Learning in Card Games*. IJCAI 2020（README 所列）。MIT 许可，约 3.6k stars。游戏与规模（信息集数/信息集大小/动作规模）：Blackjack 10^3/10^1/10^0；Leduc 10^2/10^2/10^0；Limit Hold'em 10^14/10^3/10^0；斗地主 10^53–10^83/10^23/10^4；麻将 10^121/10^48/10^2；No-limit Hold'em 10^162/10^3/10^4；UNO 10^163/10^10/10^1；Gin Rummy 10^52；另有桥牌。算法：DMC、DQN、NFSP、CFR — [GitHub datamllab/rlcard](https://github.com/datamllab/rlcard)
- OpenSpiel：Marc Lanctot, Edward Lockhart, Jean-Baptiste Lespiau 等 27 人. *OpenSpiel: A Framework for Reinforcement Learning in Games*. arXiv 1908.09453（2019-08，v6 2020-09）。环境与算法集合，支持 n 人单/多智能体、零和/合作/一般和、一次性/序贯、轮流/同时行动、完美/不完全信息博弈，以及学习动态分析工具与常用评估指标 — [arXiv 1908.09453](https://arxiv.org/abs/1908.09453)
- Pgx：mctx README 列出的示例项目，“20+ vectorized JAX environments, including backgammon, chess, shogi, Go”；2024 桥牌叫牌基线即在 Pgx 上训练 — [GitHub mctx](https://github.com/google-deepmind/mctx)；[arXiv HTML 2406.10306](https://arxiv.org/html/2406.10306)
- Botzone：DouZero 的在线排名平台（344 个 bot 中第一）；IJCAI 2020–2023 麻将竞赛平台 — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)；[IJCAI 2024](https://ijcai.org/proceedings/2024/1020)
- LLM4CardGame：Wei Wang, Fuqing Bie, Junzhe Chen, Dan Zhang, Shiyu Huang, Evgeny Kharlamov, Jie Tang. *Can Large Language Models Master Complex Card Games?* NeurIPS 2025（arXiv 2509.01328）。8 个游戏：斗地主、掼蛋、立直麻将、UNO、Gin Rummy、Leduc、Limit 与 No-limit Hold'em。教师数据：斗地主 DouZero、掼蛋 DanZero、立直麻将用天凤 2020 人类高手对局（Mortal 仅作评测对手）、UNO/Gin Rummy 规则模型、三种德扑为 RLCard 训练的 DQN。基座：Qwen2.5-7B-Instruct、Llama3.1-8B-Instruct、GLM4-9B-Chat，LoRA（rank 8，1 epoch），大游戏约 100 万样本、其余 40 万，混合集 310 万；Qwen2.5 另测 0.5B–14B。结果：单游戏 Qwen2.5-7B 斗地主平均胜率 0.806（地主 0.828、农民 0.784）；混合模型掼蛋轮胜率 0.634–0.698；立直麻将奖励约 1.08–1.38；相似规则的游戏互相促进、差异大的互相冲突；游戏微调显著降低 MMLU-Pro、Math-500、HumanEval，混入各 2 万条通用/数学/代码数据可部分恢复。代码 github.com/THUDM/LLM4CardGame — [arXiv 2509.01328](https://arxiv.org/abs/2509.01328)；[arXiv HTML](https://arxiv.org/html/2509.01328)
- GTBench：Jinhao Duan, Renming Zhang, James Diffenderfer, Bhavya Kailkhura, Lichao Sun, Elias Stengel-Eskin, Mohit Bansal, Tianlong Chen, Kaidi Xu. arXiv 2402.12348（2024-02）。10 个棋牌任务，按完全/不完全信息、动态/静态、概率/确定划分；结论：LLM 在完全信息确定性博弈中失败，但在概率性博弈中“competitive” — [arXiv 2402.12348](https://arxiv.org/abs/2402.12348)
- BotzoneBench：Lingfeng Li, Yunlong Lu, Yuefei Zhang, Jingyu Yao, Yixin Zhu, KeYuan Cheng, Yongyi Wang, Qirui Zheng, Xionghui Yang, Wenxin Li. *BotzoneBench: Scalable LLM Evaluation via Graded AI Anchors*. arXiv 2602.13214（2026-01）。8 个游戏，从确定性完美信息棋类到随机不完全信息牌类；不做 LLM 互打，而是锚定到固定的、技能分级的游戏 AI 层级，实现线性时间、随时间可比的绝对评分；评估 5 个旗舰模型、177,047 个状态-动作对；最强模型在若干领域达到中高档专用游戏 AI 水平 — [arXiv 2602.13214](https://arxiv.org/abs/2602.13214)
- Hanabi LLM 基准与数据集：见第 5 节 — [arXiv 2601.18077](https://arxiv.org/abs/2601.18077)
- 仅见于检索摘要 **【未核实】**：BotzoneBench 的游戏包括德州扑克与斗地主；LLMArena（arXiv 2402.16499）含德州扑克与 Hanabi；Board Game Arena（arXiv 2508.03368，2025-08）基于 OpenSpiel、含 Kuhn poker；2026 年一篇预印本（arXiv 2605.23238）主张固定游戏集会饱和/被训练数据污染并提出生成新游戏。

### Inferences
- 对 CCG 研究，最直接的工程借鉴是：(1) RLCard/OpenSpiel 风格的统一环境 API（逐玩家观测、合法动作掩码）；(2) JAX/GPU 向量化模拟器（Pgx、Mahjax 达到百万步/秒级）使 PPO/MuZero 类方法在单机可行；(3) BotzoneBench 的“分级 AI 锚点”可用于给 CCG 智能体（包括 LLM）做跨时间可比的绝对评分。
- LLM4CardGame 表明“强专用 AI 生成数据 → LLM SFT”可行但有遗忘代价；对 CCG 而言，若要 LLM 处理新卡牌文本，可以先用搜索/RL 智能体产生示范数据再蒸馏。

### Gaps
- OpenSpiel 当前游戏数量、所含算法清单（CFR、NFSP、PSRO、AlphaZero、exploitability、α-Rank 等）本次未在一手页面核实（摘要页未列）。
- RLCard 的论文页（arXiv 1910.04376）未打开；README 未给最新版本号/日期。
- TextArena、Kaggle Game Arena 等 2025–2026 LLM 博弈平台是否含牌类游戏：未找到一手来源。

## 8. 从配对/反事实比较中学习价值：比较训练、偏好学习/排序学习，以及博弈中的 TD 学习（TD-Gammon 及之后的随机博弈）

### Takeaway
“只学哪一个更好”的配对监督在游戏评估函数上有很长传统：Tesauro 的比较训练（NIPS 1988）在双陆棋上用更小网络取得更高水平；Runarsson & Lucas（IEEE TCIAIG 2014）在黑白棋上发现“棋盘翻转 + 成对偏好学习”优于 LSTD、直接分类与 Bradley–Terry；DeepChess（ICANN 2016）用比较两局面的网络达到与传统引擎相当的水平。TD-Gammon（CACM 1995）则说明在随机博弈中自博弈 TD(λ) 有效，原因之一是“相似候选局面的评估误差相关，比较时相互抵消”——即走法选择只需要相对准确。2026 年掼蛋研究警告：一个在留出数据上更具预测力的价值信号，不一定是可靠的优化信号。

### Cited Findings
- 比较训练：Gerald Tesauro. *Connectionist Learning of Expert Preferences by Comparison Training*. NIPS 1988（Advances in NIPS 1）。每个训练样本输入一对候选，目标是专家更偏好哪一个；在双陆棋（专家从合法走法中选一步）上，比较训练以“小得多的网络、更简单易懂的编码”达到“much higher performance levels”，并可配置为总是给出一致的排序 — [NeurIPS proceedings](https://proceedings.neurips.cc/paper/1988/hash/a8baa56554f96369ab93e4f3bb068c22-Abstract.html)
- TD-Gammon：Gerald Tesauro. *Temporal Difference Learning and TD-Gammon*. Communications of the ACM 38(3), 1995（bkgm.com 转载全文）。神经网络给每个合法走法后的局面打分，自博弈 TD(λ) 学习，终局胜负为奖励；仅用原始棋盘编码、40 个隐单元、20 万局即接近 Neurogammon 水平，后续版本加入 Neurogammon 的手工特征；2.0 起实时使用 2 层（2-ply）搜索。对顶尖人类：v1.0（1991）51 局净负 13 分（约 −0.25 分/局）；v2.0（1992）38 局净负 7 分；v2.1 与 Bill Robertie 40 局接近持平（无置信区间）。Neurogammon 为监督学习（专家对局 + 手工特征），赢得 1989 年计算机奥林匹克 — [CACM 1995 全文转载](https://bkgm.com/articles/tesauro/tdl.html)
- TD-Gammon 成功原因（作者解释）：候选走法是相似局面，其评估误差高度相关，比较时大部分抵消；骰子随机性使训练局面多样化（自动探索），避免确定性游戏中的自博弈病态，并保证对局终止；胜率随局面变化平滑；网络先学线性概念再学上下文相关概念 — [CACM 1995 全文转载](https://bkgm.com/articles/tesauro/tdl.html)
- 偏好学习 vs TD：Thomas P. Runarsson, Simon M. Lucas. *Preference Learning for Move Prediction and Evaluation Function Approximation in Othello*. IEEE Transactions on Computational Intelligence and AI in Games 6(3):300–313, 2014（DOI 10.1109/TCIAIG.2014.2307272）。在相同特征下比较偏好学习、LSTD、直接分类与用 MM 拟合的 Bradley–Terry 模型；偏好学习的具体用法影响很大，“棋盘翻转 + 成对偏好学习”在走法预测准确率和用学到的评估函数下棋的强度上均最好 — [Essex 机构库](https://repository.essex.ac.uk/9047/)
- DeepChess：Eli David, Nathan S. Netanyahu, Lior Wolf. *DeepChess: End-to-End Deep Neural Network for Automatic Learning in Chess*. ICANN 2016（LNCS 9887, pp. 88–96，最佳论文；arXiv 1711.09667）。无监督预训练提取局面特征 + 有监督训练“比较两个局面、选出更有利者”的网络；数百万局对局数据、无规则/手工特征；摘要称与多年手工特征工程的 SOTA 引擎“on a par”，自称首个端到端达到特级大师水平的机器学习方法 — [arXiv 1711.09667](https://arxiv.org/abs/1711.09667)
- 随机单人博弈中的 TD 学习：Wojciech Jaśkowski. *Mastering 2048 with Delayed Temporal Coherence Learning, Multi-Stage Weight Promotion, Redundant Encoding and Carousel Shaping*. arXiv 1604.05085（2016；v3 2016-12）。系统化 n-tuple 网络上的 TD 学习，加时间一致性学习、多阶段函数逼近与权重提升、carousel shaping、冗余编码、延迟衰减更新与无锁并行；摘要称为“best known 2048 playing program to date”（2016 年时）— [arXiv 1604.05085](https://arxiv.org/abs/1604.05085)
- 学到的价值作为中间奖励（与第 2、3 节交叉）：Suphx 用 Φ(x^k)−Φ(x^{k−1}) 作为小局奖励，RL-1 稳定段位优于 RL-basic — [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)；PerfectDou 的完美信息 oracle reward 主要提升样本效率，去掉后 WP 仍胜 DouZero 但 ADP 明显下降 — [arXiv 2203.16406](https://arxiv.org/abs/2203.16406)；掼蛋 ΔΦ 增强在 10 种子合并后效果 −0.030 [−0.084, 0.025]，作者强调这不是 PBRS、不保证策略不变、也不是因果信用 — [arXiv 2610.29411](https://arxiv.org/abs/2610.29411)
- 反事实目标：OBL 在学得信念模型采样的“虚构状态”上计算 Q 目标（过去按 π0 解释、未来按 π1）— [arXiv 2103.04000](https://arxiv.org/abs/2103.04000)；与之对照，DMC 式学习“只监督已执行动作，未执行的合法动作没有反事实目标” — [arXiv 2610.29411](https://arxiv.org/abs/2610.29411)；Suphx 的 pMCPA 用重要性加权回报在固定手牌的采样轨迹上更新策略 — [arXiv 2003.13590](https://arxiv.org/abs/2003.13590)
- 配对评估作为方差缩减（各工作中的具体做法）：DouZero 每副牌交换座位打两次 — [arXiv 2106.06135](https://arxiv.org/abs/2106.06135)；IJCAI 麻将竞赛复式赛每组 24 局 — [IJCAI 2024](https://ijcai.org/proceedings/2024/1020)；掼蛋 1,000 对交换队伍对局并统计双胜/分裂/双负 — [arXiv 2610.29411](https://arxiv.org/abs/2610.29411)；SkyNet 交替座位 1000 局并给 Wilson 区间 — [arXiv 2603.27751](https://arxiv.org/abs/2603.27751)

### Inferences
- “同一状态、两种走法、各自 rollout 到终局”的配对数据，在形式上就是 Tesauro 比较训练 / Bradley–Terry 偏好学习的训练样本：可用 logistic 损失 σ(V(s_a)−V(s_b)) 拟合“a 的 rollout 结果优于 b”的标签，而非回归绝对胜率。TD-Gammon 的“误差相关、比较时抵消”论点说明：用于选动作的评估函数主要需要相对准确，这正是成对目标优化的量。
- 若两次 rollout 使用相同随机种子（共同随机数，common random numbers），抽牌等随机性相同，差值方差显著下降；这与 DouZero/掼蛋/麻将竞赛的“复式/交换座位”评估是同一原理（此为本笔记的推断，未见于上述论文直接以 CCG 形式验证）。
- Runarsson & Lucas 的结论“偏好学习怎么用很关键”和 2026 掼蛋“预测有效 ≠ 优化可靠”共同提示：价值/偏好模型应在“下棋强度”的配对评测上、跨多个训练种子验证，而不是只看预测损失或单个检查点。
- Stochastic MuZero 的 afterstate 与 TD-Gammon/2048 n-tuple 方法中“对走后局面（afterstate）打分”是同一思想：在 CCG 中，对“己方动作后、抽牌/随机效果揭晓前”的局面打分，可把动作选择与随机性解耦。

### Gaps
- 未找到把排序学习/偏好学习直接用于斗地主、掼蛋、麻将、桥牌评估函数的同行评审论文（不含炉石等被排除的游戏）。
- TD-Gammon 原文版本 3.x 的数据、Tesauro 1988 的具体实验数字、Jaśkowski 2048 的平均分与正式发表 venue（据记忆为 IEEE Transactions on Games 2018）均未在打开的页面中核实。
- Hoki & Kaneko（JAIR 2014，将棋 Bonanza 式比较训练/MMTO）等基于搜索的比较训练文献本次未检索。
