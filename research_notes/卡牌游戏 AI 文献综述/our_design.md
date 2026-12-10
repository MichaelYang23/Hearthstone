# 本项目（Hearthstone × Lean 4）的引擎、AI 与评估：供卡牌游戏 AI 文献综述对照（截至 2026-12-07，HEAD = 7ce67c1）

说明：所有「来源」都是本仓库里的文件（路径 + 行号，行号按 HEAD 时的文件）。README 的术语照搬，第一次出现时括号里给英文。
「推断」一节里对文献方法族的归类是我做的，仓库本身没有用 determinization / PIMC / approximate policy iteration 以外的英文术语来归类（`determinize` 是代码里的函数名；「近似的策略迭代」「贝尔曼方程」「蒙特卡洛估计」是 README 原话）。

---

## 问题一：引擎和证明：建模了哪些机制，证明了什么，多少定理，依赖哪些公理

### Takeaway
规则引擎（rules engine）是 Lean 4 里的操作语义（`State.step : State → Action → Option State`），覆盖六批机制、1054 张真实卡牌；在它上面证明了死亡结算终止、回合内动作数有上界（于是「本回合有没有斩杀」可判定）、斩杀搜索器可靠且完备、expectimax 斩杀概率精确且稳定、组牌（含换牌）概率、隐藏信息下「每个世界都能斩杀」搜索的可靠/完备性，以及元博弈均衡定理。源文件里有 737 个 `theorem` 声明（游戏王另有 119 个），我用 Lean 独立检查过：全部只依赖 `propext`、`Quot.sound`、`Classical.choice` 三个标准公理，和 README 一致。

### Cited Findings

**总体与形式**
- 目标：用 Lean 4 把炉石传说（Hearthstone）对战的核心规则写成形式化定义，证明「对所有局面成立的规则性质」、具体残局的斩杀（lethal）与「无论怎么打都斩杀不了」、有随机效果时精确的斩杀概率（lethal probability）、组牌（deck building）概率、隐藏信息（hidden information）下「不管对手手里是什么，这样打都对」、给定对阵表（matchup table）时「该带哪套牌」（元博弈，metagame）。对阵表也可以用模拟器打几万局得到，「这一步是统计结论，不是证明」 — [README L3–7](/home/user/Hearthstone/README.md#L3)
- 设计要点：局面总是从当前行动方的视角写（`State.me`/`State.opp`，回合结束时交换）；卡牌效果是一个小 DSL（`Effect`），含义由唯一的解释函数 `Effect.apply` 给出；非法动作返回 `none`；随机性是分布 `Dist State`（「（概率，局面）」列表，概率用精确有理数），不是随机数 — [README「设计要点」L1166–1171](/home/user/Hearthstone/README.md#L1166)、[README L230](/home/user/Hearthstone/README.md#L230)
- 不依赖 Mathlib；Lean 版本 v4.36.0；「所有证明都不含 `sorry`，也没有用 `native_decide`」，概率谜题和组牌问题用 `decide +kernel`；「定理只依赖 Lean 的三个标准公理（`propext`、`Quot.sound`、`Classical.choice`）」 — [README「构建」L1158–1164](/home/user/Hearthstone/README.md#L1158)、[lean-toolchain](/home/user/Hearthstone/lean-toolchain)

**建模的机制**（`Rules.lean`）
- 出牌、目标选择、随从攻击、英雄攻击与武器、英雄技能、伤害与治疗、护甲、冻结、法术伤害、关键词（嘲讽、冲锋、圣盾、突袭、风怒、吸血、剧毒、潜行、扰魔、复生、免疫）、召唤、本回合临时攻击力、触发器（回合结束时、受伤、施法、攻击、打出随从、英雄攻击、召唤、治疗、死亡）、光环（攻击力、法术费用）、奥秘（secret）、连击、抉择、沉默、过载、临时的法力水晶、消灭、按条件选目标、种族光环、对一组角色做事的触发器、随从站位、亡语与死亡结算、抽牌与疲劳、回合切换 — [README L17](/home/user/Hearthstone/README.md#L17)
- 随机效果：目前只有「造成 N 点伤害，随机分配到所有敌人身上」的随机法术，以及发现（Discover，「先随机、后选择」：随机给出三张不同的牌，玩家看到后选一张） — [README「随机效果与斩杀概率」L228–245](/home/user/Hearthstone/README.md#L228)
- 简化（列举）：召唤的衍生物和复生的随从总在最右边；牌库顺序固定；亡语不指定目标；同时死亡先结算当前玩家的亡语；吸血和剧毒只在战斗中起作用；衍生物没有战吼、亡语、复生、触发器、冲锋和突袭；还没有英雄牌、武器的触发器；随机效果只有随机法术和发现 — [README L1209–1211](/home/user/Hearthstone/README.md#L1209)
- 治疗、召唤、死亡触发器只做「安静的」事（`Reaction.quiet`，不能治疗、不能召唤），否则可能无限连锁 — [README L1177–1178](/home/user/Hearthstone/README.md#L1177)

**真实卡牌**
- 数据来自 HearthstoneJSON，快照固定在游戏版本 258741；存了全部 8342 张可收藏卡牌（随从 4832、法术 2349、英雄 845、武器 251、地标 65），另有 266 个衍生物、22 个基础英雄技能、2 把武器 — [README「真实卡牌」L52–61](/home/user/Hearthstone/README.md#L52)
- 脚本只收录引擎能**精确**表示的卡牌：描述按句子拆开，每句必须完整匹配一个模板，「拿不准的一律不收」。收录 1054 张（707 个定义）：随从 732、法术 278、武器 38、随机法术 6；其中连击 24、抉择 40、奥秘 27、光环随从 20、过载 38、发现 35、沉默 22、按条件选目标 32、消灭 28、临时法力水晶 4、对一组角色做事的触发器 13；70 个衍生物；18 个基础英雄技能 — [README L66–127](/home/user/Hearthstone/README.md#L66)、[README L19](/home/user/Hearthstone/README.md#L19)
- 另有 5688 张不带未支持的机制标签、只是描述没有匹配到模板 — [README L130](/home/user/Hearthstone/README.md#L130)

**规则性质与终止性**（`Theorems.lean`、`Frame.lean`）
- 例：`taunt_blocks_face`（有嘲讽时不能打脸）、`heroPower_once`（英雄技能每回合一次）、`Minion.reborned_spec`（复生只生效一次）、`Player.damageHero_survives`（寒冰屏障）、`State.cast_countered`、`Minion.silence_spec`、`Hit.destroy_minion`（消灭不是伤害）、`mana_nonincreasing`、`board_le_maxBoard` 等 — [README「规则性质」L142–188](/home/user/Hearthstone/README.md#L142)
- `State.cleanup_noDead`：**死亡结算一定会结束**。度量是 `15 × (随从的「命」+ 没结算的受伤次数) + 随从总数`（`State.deathRound_measure_lt`），一个随从的「命」是「有亡语算 1，有复生算 2」 — [README L158–164](/home/user/Hearthstone/README.md#L158)
- 框架关系（frame relation）`State.Le s t`：除了打出随从，引擎每个操作都不增加法力、随从的「命」、「手牌数 + 牌库数」和剩余攻击次数，场面不超过 7；法力、场面上限、终止性、动作数上界都从它得到 — [README L190–195](/home/user/Hearthstone/README.md#L190)

**斩杀搜索器与可判定性**（`Solver.lean`、`TurnBound.lean`）
- `findLethal n s` 是深度优先搜索；证明了 `findLethal_sound`（可靠性，soundness）、`findLethal_complete`（完备性，completeness）、`noLethalAfter_spec`（搜索器说没有，就证明了不存在斩杀）。原则：「**搜索在外面做，证明在里面检查**」 — [README「搜索器」L197–210](/home/user/Hearthstone/README.md#L197)
- 预算（budget）`5 × (手牌数 + 牌库数) + 随从「潜力」之和 + 英雄剩余的行动`；`State.step_budget`：每个合法动作让预算严格减少；`State.run_length_le`；`State.hasLethal_iff`：把搜索深度取成预算，`hasLethal` 正好判定「这回合存在斩杀」，于是它是可判定命题，可以直接 `by decide` — [README「回合内动作数的上界」L216–224](/home/user/Hearthstone/README.md#L216)

**斩杀概率**（`Random.lean`）
- `winProb n s`：轮到我选时取最大、轮到随机数时取期望（expectimax）；`winProb_stable`（深度不小于预算后结果不变，所以 `lethalProb s := winProb s.budget s` 是这回合精确的最优斩杀概率）、`winProb_bounds`、`State.lethalProbAfter_le`、`State.lethalProb_of_hasLethal`（概率引擎推广确定性引擎） — [README L232–239](/home/user/Hearthstone/README.md#L232)
- 发现：`Dist.offers_isProb`、`State.discover_spec`、`State.stepR_spec` — [README L247–251](/home/user/Hearthstone/README.md#L247)
- 斩杀谜题：35 道（`Puzzles.lean` 28 道，其中 6 道有随机效果；`Puzzles2.lean` 7 道）；谜题五、六、九、十四、二十七、二十八的概率「是 Lean 内核精确算出来的（`decide +kernel`），不是模拟，也没有浮点误差」，例如谜题五 89/108，谜题二十七 9/10 — [README L43–44](/home/user/Hearthstone/README.md#L43)、[README L1044–1105](/home/user/Hearthstone/README.md#L1044)、[README L1140–1142](/home/user/Hearthstone/README.md#L1140)
- 谜题二的第二种解法是搜索器找到的，不是人写的 — [README L1140](/home/user/Hearthstone/README.md#L1140)

**组牌概率与「第 t 回合有斩杀」的概率**（`Deck.lean`、`DeckExamples.lean`、`DeckLethal.lean`）
- 概率 = 满足条件的抽牌顺序数 / 全部抽牌顺序数（自然数计数，最后一次除法）；换牌（mulligan）按真实规则，最优换牌是 expectimax；`hit_prob`（超几何分布）、`hit_prob_mono`、`strategyProb_le_bestProb`、`bestProbFast_eq` — [README「组牌概率」L257–270](/home/user/Hearthstone/README.md#L257)
- 例：关键牌带 2 张、先手，第 4 回合前摸到：不换牌 41.8%，最优换牌 54.3% — [README L274–275](/home/user/Hearthstone/README.md#L274)
- `DeckLethal.lean`：第 t 回合手里的牌能斩杀的精确概率（含最优换牌）；`Scenario.goal_iff`、`Scenario.lethalProbFast_eq`、`Scenario.keep_le_best`。例：火车王加两张冷血，先手第 7 回合 31207/593775（约 5.3%），后手第 6 回合 8469/131950（约 6.4%） — [README「组牌与斩杀」L284–297](/home/user/Hearthstone/README.md#L284)
- 局限：只看第 t 回合手里的牌，不考虑之前回合的场面和对手的应对 — [README L303–304](/home/user/Hearthstone/README.md#L303)

**隐藏信息定理**（`Hidden.lean`、`HiddenExamples.lean`）
- 看不到的东西表示成一组可能的世界（`List State`）；策略（`Strategy`）是「做一个动作，看到结果之后再决定下一步」，观察函数 `view` 只给出对手手牌、牌库、奥秘的张数；`blind` 时策略就是固定动作序列（`blind_iff`） — [README「隐藏信息」L308–314](/home/user/Hearthstone/README.md#L308)
- `robust_sound`、`robust_complete`（合起来 `robustLethal_iff`）；`no_strategy_of_world`；`safeAfter_spec`（结束回合后不管哪个世界对手都杀不死我，对手回合用同一个搜索器完整搜索） — [README L316–321](/home/user/Hearthstone/README.md#L316)
- 例：`secret_no_fixed`（不知道是法术反制还是蒸发时，没有固定序列在两种情况下都斩杀）、`probe_wins`（先用奥术射击试探）、`secret_iceBlock_hopeless`；`trade_safe`（对手 18 种可能的手牌里都杀不死我）、`face_threats`（打脸则 11 种会被斩杀） — [README L325–334](/home/user/Hearthstone/README.md#L325)
- 世界逐个列出，没有给它们概率 — [README L336](/home/user/Hearthstone/README.md#L336)

**定理数量与公理（我的统计和检查，不是 README 的陈述）**
- `Hearthstone/*.lean` 里 737 个 `theorem` 声明（Frame 159、Puzzles 109、Theorems 96、Random 49、MetaSim 41、Meta 40、Deck 28、Puzzles2 27、DeckLethal 26、MetaExamples 25、DeckExamples 21、TurnBound 19、Solver 19、Hidden 17、MetaSim8 13、InferExamples 12、HiddenExamples 12、Infer 10、Sim 9、Knapsack 5）；`YuGiOh/*.lean` 119 个（Theorems 54、TurnBound 31、Solver 21、Puzzles 13）；`Learn.lean`、`Simulate.lean`、`Tune.lean`、`Value.lean`、`ValueModels.lean`、`Agents.lean` 里没有定理 — 对 [Hearthstone/](/home/user/Hearthstone/Hearthstone) 和 [YuGiOh/](/home/user/Hearthstone/YuGiOh) 源文件 grep `^theorem` 的结果
- 源文件里搜不到 `sorry`、`native_decide`、`axiom` 声明 — 同上 grep
- 用仓库现有的编译产物（`lake build --no-build` 报告 "All targets up-to-date (73 jobs)"）在仓库外写了一个临时 Lean 脚本，对 `Hearthstone` 和 `YuGiOh` 模块里所有非内部的定理常量（1071 + 232 个，含自动生成的引理）逐个调用 `Lean.collectAxioms`：用到的公理只有 `propext`（943 个）、`Quot.sound`（734 个）、`Classical.choice`（508 个），和 [README L1164](/home/user/Hearthstone/README.md#L1164) 一致 — 脚本在 scratchpad，仓库文件未改动（`git status` 为空）

### Inferences
- 「搜索在外面做、证明在里面检查」加上 `hasLethal_iff` 的可判定性，使每一道谜题的「不存在斩杀」都是内核检查过的穷举结论，而不是搜索器的输出，这在游戏 AI 工作里很少见（一般只有测试，没有证明）。
- 引擎的保守收录策略（只收模板完整匹配的卡牌）是为了让证明成立而牺牲覆盖面：8342 张里只收 1054 张，约 12.6%（我的除法）。
- 引擎的机制选择受证明约束：衍生物没有亡语/冲锋、触发器只做「安静的」事，都是为了让死亡结算终止性和动作数上界成立（README 明说了这一点，L121–122、L1177–1178）。

### Gaps
- README 没有给出定理总数；上面的数是我对源文件 grep 和 Lean 环境的统计。
- README 没有说多少条定理用了 `Classical.choice`；按我的检查，并不是每条定理都用到三个公理。
- 引擎是否和真实客户端的结算顺序逐条一致，只靠引用炉石维基和规则细节谜题来论证，没有对照真实对局日志做差分测试（仓库里没有这类测试）。

---

## 问题二：AI 阶梯（按 README 的顺序）：做了什么、关键参数、验证数字

### Takeaway
AI 从贪心（greedy）→ 整回合束搜索（full-turn beam search）→ 考虑对手（look：随机补全 + 推演对手贪心回应）→ 自我对战调的每套牌权重 → 贝叶斯推断对手卡组 → 学出来的胜率（逻辑回归，全局特征）+ 往后看一个回合 → 按对手的卡组分开学 → 查清奥秘猎人为什么变差（搜索利用反号系数）→ 回合上限改成 89 → 从成对的对局（共同随机数 + Bradley–Terry 成对逻辑回归）学胜率。每一步都用独立种子的对局验证，标准是 6400 局（标准误差约 0.6 个百分点）或成对对局。目前最强的是 `pfull-look`：对按对手分开学 54.7%，对原来的局面分 56.2%。

### Cited Findings

#### 0. 模拟对局的共同设定（`Sim.lean`、`Simulate.lean`）
- 一局：洗牌，先手 3 张、后手 4 张，费用大于 3 的牌换掉，后手拿幸运币；回合切换用规则引擎的 `State.endTurn`；双方合计 89 个回合未分胜负算平局（`turnCap`），以前是 60 — [README「模拟对局」L397–399](/home/user/Hearthstone/README.md#L397)、[Sim.lean L911](/home/user/Hearthstone/Hearthstone/Sim.lean#L911)
- 局面分（linear evaluation score）：随从身材和关键词、武器、手牌数、奥秘数、双方英雄生命值（越低每一点越值钱），每项乘一个权重（`Weights`），默认值手定 — [README L400–401](/home/user/Hearthstone/README.md#L400)、[Sim.lean L91–130](/home/user/Hearthstone/Hearthstone/Sim.lean#L91)
- 所有 AI 先做：对手生命加护甲 ≤ 20 时找 4 步以内的斩杀（只试打脸、不指定目标、打嘲讽的动作，最多 3000 个局面） — [README L402–403](/home/user/Hearthstone/README.md#L402)、[Sim.lean L302–304](/home/user/Hearthstone/Hearthstone/Sim.lean#L302)
- 随机数：splitmix64 固定种子，可重现；模拟里随机法术逐枚抽样，而不是构造整个分布（「造成 8 点伤害，随机分配」的精确分布可能有上千万个结果） — [README L472–474](/home/user/Hearthstone/README.md#L472)
- 统计性质的声明：「这一步的结果是统计结论，不是证明」，胜率是「这个 AI 打这几套牌」的胜率 — [README L394–395](/home/user/Hearthstone/README.md#L394)
- 牌组（30 张，真实卡牌，「由我选定，不是天梯上的流行卡组」，基础英雄技能）：快攻猎人（Aggro Hunter）、控制法师（Control Mage）、中速战士（Midrange Warrior）、圣盾骑士（Divine Shield Paladin）；后来加了奥秘猎人（Secret Hunter）、节奏法师（Tempo Mage）、控制战士（Control Warrior）、快攻骑士（Aggro Paladin），共八套（`allDecks`） — [README L475–478](/home/user/Hearthstone/README.md#L475)、[README L598–599](/home/user/Hearthstone/README.md#L598)、[Sim.lean L1011–1103](/home/user/Hearthstone/Hearthstone/Sim.lean#L1011)

#### 1. 贪心（greedy）
- 试每一个合法动作，选做完之后局面分最高的，不比现在高就结束回合；只看一步，不会为下回合留牌，可能用不满费用 — [README L404–406](/home/user/Hearthstone/README.md#L404)
- 贪心 AI 的四套牌对阵表（每对 10000 局）：圣盾骑士全面压制其他三套；控制法师打谁都输（「贪心 AI 不会为后面的回合留解场牌」） — [README L493–505](/home/user/Hearthstone/README.md#L493)

#### 2. 整回合搜索（full-turn search，`search`）
- 把一回合的动作序列当候选，只给回合结束时的局面打分；束搜索（beam search）：每层留局面分最高的 12 个（束宽），最多 12 层；所有层见过的局面都可以是「到这里结束回合」；同一局面只展开一次（按哈希）；随机法术和发现作为叶子（抽 4 次取平均分），真正执行到时看到结果再重新搜索 — [README L407–412](/home/user/Hearthstone/README.md#L407)、[Sim.lean `SearchCfg` L478–485](/home/user/Hearthstone/Hearthstone/Sim.lean#L478)
- 局限：搜索和贪心都在真实局面上试动作，所以「知道」对手的奥秘和自己牌库的顺序；都不考虑对手下回合 — [README L413–414](/home/user/Hearthstone/README.md#L413)
- 验证：搜索对贪心 3200 局赢 2036 局，**63.6%**（`vs search greedy 100 11`）；束宽 32 对 12：6400 局 50.6%（`vs search:32 search 200 12`），束宽 4 对 12：47.6%（`vs search:4 search 200 13`），所以取 12 — [README L465–469](/home/user/Hearthstone/README.md#L465)
- 速度：「一局只比贪心慢一半左右」 — [README L412](/home/user/Hearthstone/README.md#L412)

#### 3. 考虑对手（look：opponent response with determinization）
- 步骤：(1) 随机补全看不到的牌（`determinize`）：对手的手牌、牌库和奥秘从「对手还没亮出来的牌」里重新抽，自己的牌库重新洗，看得到的部分不变；「和第七步（`Hidden.lean`）的『可能的局面』是同一个意思，只是在这里抽样」；(2) 在一个补全的局面里整回合搜索，留下 12 个计划；(3) 每个计划放到另外 3 个补全的局面里执行、结束回合，让对手用贪心 AI 打一回合（含找斩杀），取对手回合结束后的局面分的平均，选最高的；(4) 真实局面里逐个执行，看到的结果和预想不一样（被反制、抽到的牌不同、随机效果）就停下来重新搜索 — [README L415–424](/home/user/Hearthstone/README.md#L415)、[Sim.lean `lookPlan` L755–795](/home/user/Hearthstone/Hearthstone/Sim.lean#L755)、[Sim.lean `LookCfg` L739–748](/home/user/Hearthstone/Hearthstone/Sim.lean#L739)
- 参数比较（对搜索 AI 各 1280 局，`vs look:计划数:补全次数 search 40 31`）：12×3 59.0%，16×4 57.3%，24×2 56.6%，32×2 57.3%，4×6 54.6%；「1280 局的标准误差约 1.4 个百分点」，前四种差别在误差内，12×3 最快所以用它 — [README L425–428](/home/user/Hearthstone/README.md#L425)
- 验证：考虑对手对搜索 3200 局 **58.0%**（`vs look search 100 41`）；对贪心 **73.5%**（`vs look greedy 100 42`）；注意对手两个 AI 看得到奥秘和牌库顺序，look 看不到，仍然赢得更多 — [README L470–471](/home/user/Hearthstone/README.md#L470)
- 运行时间：`simulate look 2500 2026` 四核 45 分钟左右 — [README L481](/home/user/Hearthstone/README.md#L481)

#### 4. 每套牌自己的打法（per-deck plans tuned by self-play，`Tune.lean`）
- 起点是默认权重乘 4（`score_scale`、`score_scale_le` 证明乘正数不改变 AI 的任何决定）；**逐个坐标爬山**（coordinate-wise hill climbing），每套牌 19 个权重，加一步/减一步，行就沿同方向再试，最多三步；第一轮步长是当前值一半，之后四分之一 — [README L429–434](/home/user/Hearthstone/README.md#L429)、[Sim.lean L222–247](/home/user/Hearthstone/Hearthstone/Sim.lean#L222)
- 「行」的判断用**成对的对局**（paired games）：这套牌打其他三套，先后手各 300 局（共 1800 局），新旧权重打开局完全相同的两组对局，逐局相减（赢 2、平 1、输 0），差的平均值至少是标准误差的 2.5 倍才换（「偶然通过的概率约 0.6%」，代码里是 `S > 0` 且 `4S² ≥ 25Q`）；每次比较用新种子 — [README L435–437](/home/user/Hearthstone/README.md#L435)、[Tune.lean L16–21](/home/user/Hearthstone/Tune.lean#L16)
- 调权重用整回合搜索 AI（比 look 快十几倍）；四轮、617 次比较后收敛；命令 `lake exe tune 300 4 9000 断点文件`；日志 `data/sim/tune-300-4-9000.txt` — [README L430](/home/user/Hearthstone/README.md#L430)、[README L438–439](/home/user/Hearthstone/README.md#L438)
- 学到的：三套非快攻牌都更看重解掉对方随从的攻击力（敌方随从攻击力 8 → 12）；控制法师和圣盾骑士学到不急着打脸（对方英雄生命值权重 4 → 2、1）；快攻猎人每次把对方英雄生命值权重从 4 加到 5 或 6 都更差（第一轮 1800 局少赢 83 局） — [README L441–457](/home/user/Hearthstone/README.md#L441)、[Sim.lean `tunedPlans` L1110–1115](/home/user/Hearthstone/Hearthstone/Sim.lean#L1110)
- 验证（没用过的种子）：搜索 AI 调好的对默认 16000 局 **56.9%**（`vs tuned-search search 500 61`）；分牌组：控制法师 +13.8、中速战士 +7.5、圣盾骑士 +5.4、快攻猎人 +1.2 个百分点（每套 4000 局，标准误差约 0.8）。look AI 调好的对默认 8000 局 **51.3%**（`vs tuned-look look 250 62`，标准误差约 0.56）：控制法师 +4.0、快攻猎人 +1.8、中速战士 −0.1、圣盾骑士 −0.3（标准误差约 1.1） — [README L458–463](/home/user/Hearthstone/README.md#L458)
- 调好的权重是在 60 个回合的上限下得到的，没有重新调 — [README L922–924](/home/user/Hearthstone/README.md#L922)

#### 5. 推断对手的卡组（Bayesian opponent-deck inference，`Infer.lean`）
- 模型：对手亮出来的牌看成从他的 30 张牌组里不放回地抽出来（「忽略『对手挑着打』带来的偏差」）；似然（`lik`）只算分子；后验 ∝ 先验 × 似然 — [README「推断对手的卡组」L579–581](/home/user/Hearthstone/README.md#L579)
- 证明了：`lik_eq_zero`、`lik_pos`（亮出次数多于卡组里的就排除，否则不排除）、`lik_perm`（顺序无关）、`posterior_update`（逐张更新 = 一次性更新）、`posterior_scale`、`posterior_sum` — [README L582–586](/home/user/Hearthstone/README.md#L582)、[Infer.lean L36–139](/home/user/Hearthstone/Hearthstone/Infer.lean#L36)
- 例（`decide` 算出）：一张奥术射击后验 2/3 对 1/3（`hunter_arcaneShot`），第二张就确定是快攻猎人；场上有奥秘就一定是奥秘猎人（`secret_rules_out_aggro`）；`mage_contradiction` 说明候选卡组列表不全时总权重为 0 — [README L587–596](/home/user/Hearthstone/README.md#L587)
- 用到模拟里（`determinizeFrom`）：先按后验抽一种卡组，再从这种卡组没亮出来的牌里补全；推演对手回应时对手也按抽到卡组的权重打；`infer-` 只知道对手的职业，`prior-` 是对照（只按先验抽） — [README L597–602](/home/user/Hearthstone/README.md#L597)、[Sim.lean L676](/home/user/Hearthstone/Hearthstone/Sim.lean#L676)
- 推断多快（`simulate guess search 100 4001 all`）：自己第 1–7 回合真卡组的平均后验 59.2%、78.9%、90.1%、95.3%、97.4%、98.7%、99.5%；第 9 回合以后都确定；最难猜的是奥秘猎人和控制法师（前五回合平均 78.0% 和 79.6%） — [README L603–614](/home/user/Hearthstone/README.md#L603)
- 胜率（64 对牌组 × 每种先后手 50 局 = 6400 局，标准误差约 0.6）：知道牌表的 look 对靠推断的 **50.2%**（`vs look infer-look 50 4002 all`）；推断对先验 **50.9%**（`vs infer-look prior-look 50 4003 all`），都在误差之内。结论：「**推断本身很准，但对这个 AI 的胜率影响很小**」；原因之一是局面评估和对手是谁无关 — [README L615–624](/home/user/Hearthstone/README.md#L615)

#### 6. 学出来的胜率和往后看一个回合（learned win-probability value function + one-turn lookahead，`Value.lean`、`Learn.lean`）
- 贝尔曼方程（Bellman equation）`V(s) = max_a E[V(s')]`；整回合搜索取最大，look 在补全局面上对对手回应取平均，然后用学出来的 `V` 代替后面所有回合；胜率乘 10⁹ 取整就能代替局面分 — [README L656–659](/home/user/Hearthstone/README.md#L656)、[Value.lean L30–38](/home/user/Hearthstone/Hearthstone/Value.lean#L30)
- 特征 35 个（从一方视角，对手手牌只看张数）：原局面分的各项（双方分开）、原局面分本身，和**全局特征**：斩杀线/时钟（下回合最大伤害够不够打死对手、打掉几成血；对手同理）、曲线（下回合费用能花掉几成）、回合数、「生命 × 回合」、双方牌库剩余。「按费用挑最好的组合」是 0/1 背包，`Knapsack.lean` 证明 `best_optimal`、`best_achieved`、`knapsack_eq` — [README L660–670](/home/user/Hearthstone/README.md#L660)、[Value.lean `featureNames` L91–98](/home/user/Hearthstone/Hearthstone/Value.lean#L91)
- 怎么学（`lake exe learn AI 局数 种子 正则化系数×1000 global`）：八套牌两两对战、双方同一 AI；每回合结束记两条样本（刚打完的一方和轮到的一方），标签是这一方最后赢没赢（平局 1/2）；每套牌、每种时刻分别做逻辑回归 `V = σ(θ·φ)`（特征标准化、牛顿法、L2 正则）；五分之一对局作测试。「学到的是『按这个 AI 打下去』的胜率（蒙特卡洛估计）；用新的 `V` 打出新的对局、再学一次，就是**近似的策略迭代**（approximate policy iteration）。实际学了两代」 — [README L671–675](/home/user/Hearthstone/README.md#L671)
- 只学全局特征（`global`，局部项仍按原权重，只乘一个学出来的倍数）：全特征在测试集上预测更准（快攻猎人自己刚打完：对数损失 0.457，全局 0.493，只用原局面分 0.538），但打牌时几代之间忽高忽低（51.4%、53.2%、50.6%，各 6400 局，`vs value-search search 50 7 all`）；全局版两代 52.6%、52.5%，所以用它。README 给的原因：「预测胜率和『比较同一回合的几种打法』不是一回事」 — [README L676–684](/home/user/Hearthstone/README.md#L676)
- 学到的（第 1 代）：「对手下回合能斩杀我」八套都为负（节奏法师 −1.28 最大）；「敌方生命 × 回合」快攻为负、中速/圣盾为正；控制牌「我方牌库」为正（+0.92、+0.97） — [README L685–692](/home/user/Hearthstone/README.md#L685)
- 往后看一个回合（`ahead`，`aheadValue`）：look 按平均分选最好的 3 个计划，在每个补全局面里执行计划、让对手回应，再用整回合搜索（束宽 6）找自己下一回合最好的打法，用它的分重新排序 — 「我这回合取最大、对手的回应取平均、我下回合再取最大，最后才用 `V`」；对手仍用贪心 AI 和原局面分 — [README L693–696](/home/user/Hearthstone/README.md#L693)、[Sim.lean L720–738](/home/user/Hearthstone/Hearthstone/Sim.lean#L720)
- 验证（6400 局，标准误差约 0.6，没用过的种子）：`value-look` 对 `look` **51.6%**（`vs value-look look 50 5101 all`）；`ahead` 对 `look` **54.4%**（`5102`）；`value-ahead` 对 `look` **54.6%**（`5103`）；`value-ahead` 对 `ahead` 50.5%（`5104`）。「往后看一个回合是主要的提高」（约 7 个标准误差）；学出来的胜率单独约 2.6 个标准误差，和往后看一起用时作用不明显 — [README L697–716](/home/user/Hearthstone/README.md#L697)
- 运行时间：四核 6400 局 564 秒（`value-look` 对 `look` 498 秒）；`learn search 150 5001 1000 global` 四核五分钟左右 — [README L709](/home/user/Hearthstone/README.md#L709)、[README L718](/home/user/Hearthstone/README.md#L718)
- 第 1 代系数是在 60 回合上限下学的，没有重新学 — [README L924](/home/user/Hearthstone/README.md#L924)

#### 7. 按对手的卡组分开学（matchup-specific value models）
- 动机：推断出的卡组只用于补全，局面评估和对手无关，所以推断几乎没有提高胜率 — [README L724–725](/home/user/Hearthstone/README.md#L724)
- 数据：`lake exe learn value-search 300 5201 1000 global matchup`；38400 局（每对、每种先后手 300 局），双方都是用第 1 代胜率的整回合搜索 AI；每一对「我的卡组，对手的卡组」× 两种时刻分别回归，共 128 个模型，平均每个约 1 万条训练样本 — [README L727–730](/home/user/Hearthstone/README.md#L727)
- 收缩（shrinkage）：先只按自己的卡组学得 β₀（`matchupBase`），每对的目标函数加 λ·|β − β₀|²，「相当于给 β 一个以 β₀ 为中心的高斯先验」；λ 从 0、3、10、30、100、300、1000、3000 里按测试集对数损失选；牛顿法加步长减半 — [README L731–735](/home/user/Hearthstone/README.md#L731)
- 预测：测试集平均对数损失 0.491 → **0.420**（λ = 3）；λ 取 3000 是 0.452；「降低的一部分很可能来自常数项」，「预测更准不等于打得更好」 — [README L736–741](/home/user/Hearthstone/README.md#L736)
- 用法（`Agent.evalFor`）：look 在每个补全局面里用该局面里对手卡组对应的系数；按后验抽卡组时，平均出来就是「按后验加权的期望胜率」 — [README L748–751](/home/user/Hearthstone/README.md#L748)、[Sim.lean L868–875](/home/user/Hearthstone/Hearthstone/Sim.lean#L868)
- 验证（6400 局，标准误差约 0.6）：`mvalue-look` 对 `mbase-look` **52.8%**（`5301`）；`mvalue-ahead` 对 `mbase-ahead` **52.8%**（`5304`）；`infer-mvalue-look` 对 `prior-mvalue-look` 51.3%（`5302`，约 2 个标准误差）；`mvalue-look`（知道牌表）对 `infer-mvalue-look` 49.3%（`5303`） — [README L752–766](/home/user/Hearthstone/README.md#L752)
- 分牌组差（标准误差约 2.5）：快攻骑士 +15.2/+12.8、节奏法师 +11.7/+12.6、快攻猎人 +9.9/+10.2；奥秘猎人 −1.2/−2.9、控制战士 −6.2/−3.1 — [README L767–784](/home/user/Hearthstone/README.md#L767)

#### 8. 奥秘猎人调查（为什么学出来的胜率让它打得更差）
- 确认：用成对的对局（`simulate pair`），`value-look` 对 `look`：37.5% 对 40.7%，**差 −3.2 个百分点，标准误差 1.1**（每对每种先后手 100 局，1600 对，种子 6002）；快攻猎人同样测试 +1.8 ± 1.4 — [README L797–801](/home/user/Hearthstone/README.md#L797)
- 打法差别（`simulate diff value-look look look 4 25 7101 all`）：8–10 费时少用英雄技能（0.40 次对 0.75 次），多剩 0.48 费，对手生命多 2.5 点 — [README L802–805](/home/user/Hearthstone/README.md#L802)
- 原因（`simulate heropower …`）：「敌方生命 × 回合」的系数是**正的**（+0.049、+0.068），「只能是相关性，不是因果」；「原来的局面分」系数是八套里最小的（5.27，其他 6.0 到 11.2）。`mbase` 的问题是「不解场，去打脸」：「对手的伤害 / 我的生命」系数为**正**（+1.49、+3.24），「搜索会去『刷』这样的特征」 — [README L806–815](/home/user/Hearthstone/README.md#L806)
- 反号系数统计（14 个按常识应单调的特征，`featureSigns`）：第 1 代 224 个系数里 52 个反号，`matchupBase` 224 个里 49 个，`matchupModels` 1792 个里 347 个；README 引用古德哈特定律（Goodhart's law） — [README L816–823](/home/user/Hearthstone/README.md#L816)、[Value.lean L102–114](/home/user/Hearthstone/Hearthstone/Value.lean#L102)
- 修补（成对对局，奥秘猎人，B = `look`，种子 6002）：`vclip-look`（反号系数清零）40.2%，−0.5 ± 1.0；`vscale20-look`（原局面分系数乘 2）**41.5%，+0.8 ± 0.9**；`vdrop24.25-look` 33.5%，−7.1 ± 1.1；`smvalue-look` 37.5%，−3.2 ± 1.2 等 — [README L824–842](/home/user/Hearthstone/README.md#L824)
- 带符号约束重新学（sign constraints）：带边界约束的逻辑回归，投影牛顿法（Bertsekas 1982）；对数损失只变差一点（0.491 → 0.500、0.420 → 0.424），没有反号系数，「**但奥秘猎人没有变好**」：约束住的相关性被别的特征表达（原局面分系数普遍变小，奥秘猎人 8.33 → 5.76）。「符号约束只保证『其他不变、单改一个特征』时方向是对的」 — [README L843–853](/home/user/Hearthstone/README.md#L843)
- 整体影响（6400 局）：`vscale20-look` 对 `value-look` **51.7%**；对 `look` 51.7%；`vclip-look` 对 `value-look` 49.8%；`smvalue-look` 对 `mvalue-look` 50.3%。这两个改法「是看着奥秘猎人的成对对局挑出来的，所以只当作诊断，没有换掉推荐的 AI」 — [README L854–872](/home/user/Hearthstone/README.md#L854)
- 结论：「根子在学的目标上」：数据里的局面都由同一个 AI 打出，几乎没有「同一个局面、换一种打法」的结果；建议成对的对局或时序差分学习（Sutton 1988） — [README L874–877](/home/user/Hearthstone/README.md#L874)

#### 9. 回合数的上限（89-turn cap）
- 60 回合上限时，中速战士对控制战士 1000 局有 47 局（4.7%）回合用完的平局；控制战士镜像里一方曾有 64 点护甲，第 65 回合才分胜负 — [README L888–891](/home/user/Hearthstone/README.md#L888)
- 改成和真实游戏一样的 89 个回合（引用炉石维基「Turn」） — [README L893–894](/home/user/Hearthstone/README.md#L893)
- 只重打有平局的格子（`simulate cell`，每格的随机数只和种子、两套牌编号有关）：中速战士对控制战士 366 胜 587 负 47 平 → **371 胜 629 负 0 平**，最长 70 回合；`turns=1000` 结果完全一样；胜率 38.95% → 37.1%，在一个标准误差（约 1.5）内；其余三格平局是同时死亡，不变 — [README L895–912](/home/user/Hearthstone/README.md#L895)
- 镜像对局：控制战士镜像 200 局上限 60 时 33 局（16.5%）回合用完，上限 89 时没有平局，最长 72 回合 — [README L915–919](/home/user/Hearthstone/README.md#L915)
- 第 1 代系数、带符号约束的系数和调好的权重仍是在 60 回合上限下得到的（受影响的对局约 0.5%） — [README L922–924](/home/user/Hearthstone/README.md#L922)

#### 10. 按新的上限重新学，和从成对的对局学胜率（learning values from paired rollouts）
- 按 89 回合重新学按对手分开的系数（同命令、同种子）：控制战士训练样本 119873 → 120200，测试对数损失 0.458 → 0.442、0.446 → 0.429；全体按对手分开 0.420 → 0.416；验证 `vs mvalue-look mbase-look 50 5301 all`：52.8% → **54.2%**，平局 33 → 3 局；这 1.4 个百分点只有约 1.6 个标准误差 — [README L931–940](/home/user/Hearthstone/README.md#L931)
- 动机：逻辑回归学的是相关不是因果，搜索在「这样打还是那样打」之间挑，会往系数反号的方向走 — [README L941–943](/home/user/Hearthstone/README.md#L941)
- 做法（`learn value-search 100 5401 1000 paired`，`gamePairs`、`pairedMain`）：用第 1 代胜率的整回合搜索 AI 打八套牌自我对战（每对、每种先后手 100 局，共 12800 局）；每局轮到一方时以 1/2 概率（找到斩杀时不做）分成两支：a 按搜索排第 1 的方案（检查过 266688 次没有一次对不上），b 随机换成排第 2 到第 8 的方案；两支用**同一串随机数**（共同随机数，common random numbers，Glasserman 和 Yao 1992）各自打到结束 — [README L944–949](/home/user/Hearthstone/README.md#L944)、[Learn.lean L15–22](/home/user/Hearthstone/Learn.lean#L15)
- 模型：记两支在「这一回合结束」「对手下一回合结束」时的特征差 `Δx = x_a − x_b`，标签 `(1 + y_a − y_b)/2`；`P(a 比 b 好) = σ(θ·Δx)`，即 Bradley–Terry 模型（1952），也是 RankNet（Burges 等 2005）的损失；特征按差的均方根缩放，L2 系数从 0.1 到 10000 里按测试集成对对数损失挑；成对数据只定方向，再用普通样本学 `y ≈ σ(c + k·θ·x)` 定大小和常数项。对照 `pairedBase`；成对学的有 `pairedModels`（全局特征）、`pairedFull`（全部 35 个特征） — [README L950–960](/home/user/Hearthstone/README.md#L950)
- 数据信息量：266688 对里只有 36882 对（13.8%）结果不同；成对测试对数损失都接近 log 2 = 0.693；在结果不同的对里猜对哪支赢：只按结果学 0.674，成对·全局 0.686（16 个模型里 11 个更高），成对·全部 **0.702**（16/16）；预测最后赢没赢时成对学的更差（0.483、0.531、0.566） — [README L961–965](/home/user/Hearthstone/README.md#L961)；原始输出头行：「12800 局（每局最多 89 个回合）；成对的数据 266688 条，结果不一样的 36882 条；分支 a 和这一局对不上 0 次」，快攻猎人（自己刚打完）训练 9741 条（结果不同 1300 条）、测试 2450 条 — [data/learn/learn-value-search-100-5401-1000-paired.txt](/home/user/Hearthstone/data/learn/learn-value-search-100-5401-1000-paired.txt)
- 符号：「对手的伤害 / 我的生命」16 个系数里反号 15 → **2**；「我的伤害 / 对手生命」14 → **4**；全部应单调的 224 个里 54 → 44；`pairedFull` 有 90 个反号，多在分段生命值上 — [README L966–976](/home/user/Hearthstone/README.md#L966)
- 验证（6400 局，标准误差约 0.6）：`pvalue-look` 对 `pbase-look` **54.5%**（`6301`）；对 `mvalue-look` 50.8%（`6302`）；`pfull-look` 对 `pbase-look` **57.7%**（`6303`）；对 `mvalue-look` **54.7%**（`6304`）；对 `pvalue-look` **53.7%**（`6305`）；对 `look` **56.2%**（`6306`） — [README L977–987](/home/user/Hearthstone/README.md#L977)；`6304` 原始输出末行「A 共 3504 胜 2894 负 2 平（6400 局），胜率 547‰」 — [data/sim/vs-pfull-look-mvalue-look-50-6304-all.txt](/home/user/Hearthstone/data/sim/vs-pfull-look-mvalue-look-50-6304-all.txt)
- 分牌组（标准误差约 2.5）：`pfull` 对对照，奥秘猎人 +20.9、节奏法师 +23.0；`pfull` 对 `mvalue`，奥秘猎人 +23.7、控制战士 +17.8、快攻骑士 −3.4 — [README L989–1000](/home/user/Hearthstone/README.md#L989)
- 奥秘猎人成对对局（种子 6002，1600 对）：`pbase-look` −5.7 ± 1.2；`pvalue-look` −0.7 ± 1.1；`pfull-look` **49.6%，+8.9 ± 1.3** — [README L1002–1010](/home/user/Hearthstone/README.md#L1002)
- 结论：「成对的数据学到了打法之间的差别」；`pfull-look`「是现在最强的 AI」（对按对手分开学 54.7%，约 7.5 个标准误差）；「**预测准和打得好是两件事**」；局限：只有 13.8% 的对有信息，每套牌每种时刻一千多到两千多对，分支 b 只从前 8 名里挑 — [README L1012–1026](/home/user/Hearthstone/README.md#L1012)
- 运行时间：`learn value-search 100 5401 1000 paired` 四核约 47 分钟 — [README L1027–1028](/home/user/Hearthstone/README.md#L1027)

#### AI 名字（命令行里的组合方式）
- `greedy`、`search`、`search:束宽`、`look`、`look:计划数:补全次数`、`ahead`（`ahead:k`）；前缀 `tuned-`、`infer-`、`prior-`、`value-`、`mvalue-`、`mbase-`、`smvalue-`、`smbase-`、`vclip-`/`vscale<k>-`/`vdrop<i>.<j>-`、`pvalue-`、`pfull-`、`pbase-` — [Agents.lean L29–89](/home/user/Hearthstone/Hearthstone/Agents.lean#L29)

### Inferences
- 文献方法族对应（我的归类）：
  - 贪心 / 整回合束搜索 → 单智能体回合内启发式搜索（手工线性评估函数 + 束搜索 + 换位检测）；把随机动作当叶子取 4 次抽样平均，相当于对机会节点的采样期望。
  - 考虑对手（look）→ **随机补全 / 完美信息蒙特卡洛（determinization / perfect-information Monte Carlo, PIMC）**的一个变体：计划在一个补全局面里生成，再在另外 3 个补全局面里用「执行计划 + 对手贪心回应一回合」的结果取平均评分；对手模型是固定的贪心策略（不是 minimax），所以更接近「max–平均」的一层 expectimax，而不是对抗搜索。执行时若观察和预想不一致就重规划。`Sim.lean` 的代码与 README 一致（`lookPlan`）。
  - `Hidden.lean` 的「策略只依赖观察（`view`）」和「在每个世界都能斩杀」正好是 PIMC 常被批评的「策略融合（strategy fusion）」问题的反面：形式化的版本要求一个只依赖观察的策略，而模拟器里的 look 是按抽样平均的启发式；两者在仓库里是分开的（一个是证明，一个是统计）。
  - Tune.lean → 自我对战的参数调优（坐标爬山）+ **成对比较/共同随机数**的序贯接受检验（2.5 倍标准误差门槛）；同一个「开局相同、逐局相减」的方差缩减后来又用在 `simulate pair` 和成对学习上。
  - Infer.lean → **贝叶斯对手建模**（opponent modelling），对固定的候选原型（archetype）做后验，似然是不放回抽样；后验被用来驱动补全（「按后验抽卡组再补全」= 推断引导的 determinization），后来又用来选择按对手分开学的评估函数（期望胜率按后验加权）。
  - Value.lean / Learn.lean → **蒙特卡洛价值估计**（以终局胜负为标签的逻辑回归）+ 深度受限搜索的叶子评估；重复「用新 V 打 → 再学」两代 = README 所说的**近似策略迭代**；`ahead` 是 max–avg–max 的更深一层展开。
  - 按对手分开学 → 分层/多任务回归，用以 β₀ 为中心的高斯先验做收缩（README 原话）。
  - 奥秘猎人调查 → 评估函数被搜索「利用」（README 用古德哈特定律描述），以及带单调性/符号约束的回归（投影牛顿法）作为失败的修补；这是一个「预测准 ≠ 控制好」的实证案例。
  - 成对的对局 → **共同随机数 + Bradley–Terry / RankNet 成对逻辑回归**：两支只差这一回合的打法，`y_a − y_b` 是同一局面下两个动作（计划）价值之差的低方差蒙特卡洛样本（可以看成优势/动作偏好的估计），学的是排序而不是水平，再用一维校准恢复尺度。
- 一个反复出现的经验模式：测试集对数损失更低的模型（全特征、按对手分开）不一定打得更好；而成对学习预测更差、打得最好。这和 README 的结论「挑打法时要的是同一个局面下几种打法的先后，不是胜率的水平」一致。
- 评估方法学上的特点：几乎所有对比都在 16 或 64 对牌组上对称地交换先后手、固定种子、报告标准误差，并对超出抽样误差的结论才下判断；对挑选过的改法（`vclip`、`vscale20`）明确标注「只当作诊断」，有意避免在同一数据上选模型又报告结果。

### Gaps
- README 说「实际学了两代」，但全特征版本给了「三代」的胜率（51.4%、53.2%、50.6%），全局版两代（52.6%、52.5%）；这两组数字对应的种子和命令只给出了一条（`vs value-search search 50 7 all`），具体每代用的命令要看 `ValueModels.lean` 和 `data/learn/`，我没有逐一核对。
- 没有和外部 AI（例如其他炉石模拟器的 bot）或人类玩家对比；README 中没有 MCTS（蒙特卡洛树搜索）的实现或对照。
- 成对数据目前不按对手分开学；对手回应始终用贪心 AI 和原局面分推演（README 列为下一步）。
- 第 1 代系数、带符号约束的系数和调好的权重没有按 89 回合重新学。
- 「最强 AI」只对 `mvalue-look`、`pvalue-look`、`pbase-look`、`look` 做了比较，没有 `pfull-ahead` 之类和往后看组合的验证结果。

---

## 问题三：元博弈：8 套牌对阵表怎么来的，证明了什么（`Meta.lean`、`MetaSim.lean`、`MetaSim8.lean`）

### Takeaway
元博弈理论把对阵表当成对称常和博弈，均衡就是纳什均衡；证明了均衡的保证、支撑、唯一性条件、带证明的求解器，以及「对阵表每格误差 δ 之内结论仍成立」的稳健性定理。四张 4 套牌的模拟表和一张 8 套牌表（双方都是靠推断的 look AI，每对 1000 局）都被证明：圣盾骑士打赢其他每一套牌，唯一的均衡是只带圣盾骑士；8 套牌表上每格误差 1/10 内仍成立。统计误差界（Hoeffding）本身没有在 Lean 里证明。

### Cited Findings
- 输入：对阵表 `W` 和环境（各牌组占比）`p`，期望胜率 `Σⱼ W i j · p j`（`winRate`）；对阵表只要求常和 `W i j + W j i = 1`（`IsTable`）；「定理的形式都是『如果对阵表是这样，那么……』」 — [README「元博弈」L341–344](/home/user/Hearthstone/README.md#L341)
- 均衡（`IsEquilibrium`）：没有任何一套牌期望胜率超过 50% 的环境，「这就是对称零和博弈的纳什均衡」 — [README L346–347](/home/user/Hearthstone/README.md#L346)
- 定理：`best_optimal`、`payoff_swap`、`equilibrium_guarantee`（按均衡比例选牌，期望胜率至少 50%）、`equilibrium_support`、`equilibrium_cross`、`dominated_unused`、`winRate_blend`、`Table.symmetrize_table`、`solve_sound`（求解器枚举支撑集、解线性方程组、检查后才返回，「所以消元法本身不需要证明」）；误差：`winRate_close`、`best_close`、`dominates_close`、`equilibrium_close`（在 `W'` 下至少 `1/2 − δ`）；`BeatsAll`（对别的每套牌胜率都超过 1/2）：`beatsAll_unique`、`beatsAll_guarantee`、`beatsAll_close` — [README L349–367](/home/user/Hearthstone/README.md#L349)
- 均衡唯一时支撑集大小为奇数（引用 Brandl 2017、Kaplansky 1945）；模型里没有先后手、天梯分段、按职业匹配 — [README L1212–1216](/home/user/Hearthstone/README.md#L1212)
- 虚构数据的例子：六套牌，均衡是快攻 1/4、控制 1/2、组合技 1/4 且唯一（`solve_demo`）；「均衡是保底，不是最优」；临界点 `t = 1/11` 对任意 `t` 成立 — [README「元博弈的例子」L371–385](/home/user/Hearthstone/README.md#L371)
- 四套牌的四张模拟表（`MetaSim.lean`）：贪心（每对 10000 局）、搜索（10000 局）、look（5000 局）、tuned-look（5000 局）；每张表上均衡都是只带圣盾骑士（`sim_solve`、`search_solve`、`look_solve`、`tuned_solve`），没有圣盾骑士时只带中速战士；贪心表 1/50 稳健（`robust_unique`、`robust_guarantee` 至少 48%），look 和 tuned 表 1/30 稳健；四张表上圣盾骑士对其他每套牌都至少 69%，所以「误差大到 15 个百分点也成立」（`wide_beats_all`、`wide_unique`、`wide_guarantee`）；从搜索换到 look 变化最大的一格 14 个百分点，「已经接近这个界限」 — [README「模拟出来的元博弈」L491–572](/home/user/Hearthstone/README.md#L491)
- 误差界来源：每格 10000 局，Hoeffding 不等式给出一格误差超过 1/50 的概率不超过 2e⁻⁸ ≈ 0.07%，六格同时在 1/50 内的概率至少 99.5%；「这是统计上的判断，没有在 Lean 里证明」 — [README L509–513](/home/user/Hearthstone/README.md#L509)
- 八套牌的对阵表怎么产生：双方都用靠推断的 look AI（`infer-look`，默认权重），每对 1000 局，各先手 500 局（`simulate infer-look 500 2027 all`，四核一个小时左右，输出 `data/sim/matchups-infer-look-500-2027-all.txt`）；中速战士对控制战士一格按 89 回合重打（371 胜 629 负，没有平局），表里改成 37.1% — [README L625–627](/home/user/Hearthstone/README.md#L625)、[README L648–649](/home/user/Hearthstone/README.md#L648)、[README L913–914](/home/user/Hearthstone/README.md#L913)
- 八套牌表上的定理（`MetaSim8.lean`，全部 `decide +kernel`）：`table8_table`（常和）、`table8_beats_all`（圣盾骑士打赢其他七套）、`table8_only_paladin`（只有它打赢所有）、`table8_solve`（`solve table8 = some (pure 8 3)`）、`table8_unique`（任何均衡里其他牌占比为 0）、`without_paladin_beats_all`/`without_paladin_solve`（没有圣盾骑士时控制战士打赢其他六套）、`table8_close_look`（前四套和第二步的 look 表每格相差不到 3 个百分点）、`robust8_beats_all`/`robust8_unique`/`robust8_guarantee`（δ8 = 1/10） — [MetaSim8.lean L56–113](/home/user/Hearthstone/Hearthstone/MetaSim8.lean#L56)、[README L639–647](/home/user/Hearthstone/README.md#L639)
- 稳健性依据：圣盾骑士最小领先是对快攻骑士 61.0%；每格 1000 局，按 Hoeffding，28 格同时在 1/10 以内的概率至少 1 − 1.2×10⁻⁷ — [README L640–641](/home/user/Hearthstone/README.md#L640)
- 同职业两种卡组按平均胜率比：奥秘猎人 39.8% 对快攻猎人 36.3%，控制法师 40.0% 对节奏法师 35.2%，控制战士 70.7% 对中速战士 57.2%，圣盾骑士 71.1% 对快攻骑士 49.9% — [README L644–645](/home/user/Hearthstone/README.md#L644)
- 关于这张表的定理在改成 89 回合后「都重新检查过，结论不变」 — [README L913–914](/home/user/Hearthstone/README.md#L913)

### Inferences
- 这是「模拟给数据、证明给结论」的分工：统计误差（Hoeffding）在 Lean 外，误差范围内的博弈论结论在 Lean 内；稳健性定理把两者接起来（只要真实表每格在 δ 内，结论就成立），而不需要知道真实表。
- 8 套牌表用的是默认权重的 `infer-look`，不是后来更强的学出来的胜率 AI；元博弈结论是「这个 AI 打这几套牌」的结论（README 明说「真实的对阵表」指这个 AI、这几套牌、随机洗牌之下的期望胜率，L513）。
- 均衡求解是「支撑集枚举 + 检查」的证书式求解（certified solver），README 指出牌组多时可以外部求解（比如线性规划）再用 `decide +kernel` 检查 `IsEquilibrium`（L389–390）。

### Gaps
- 没有用学出来的胜率 AI（`pfull-look` 等）重做 8 套牌对阵表。
- 没有真实天梯数据（README 下一步提到 HSReplay）。
- Hoeffding 误差界只在 README 里论证，没有形式化。

---

## 问题四：README 列出的下一步

### Takeaway
下一步分七条：更多随机效果、有亡语的衍生物（需要更细的终止度量）、带概率的隐藏信息、更多机制和卡牌、跨回合的组牌—残局 expectimax、元博弈和 AI 的若干改进（成对数据按对手分开学、多代迭代、时序差分、更好的特征、更强的对手回应模型、真实天梯数据、赛制），以及更快的内核计算。

### Cited Findings
- 1. 更多随机效果：随机战吼和亡语、抽牌（牌库顺序未知） — [README「下一步」L1221](/home/user/Hearthstone/README.md#L1221)
- 2. 有亡语的衍生物：现有终止性论证要求衍生物没有亡语，需要「按『亡语召唤的深度』分层」之类更细的度量 — [README L1222–1223](/home/user/Hearthstone/README.md#L1222)
- 3. 隐藏信息：给世界加上概率（按对手牌组和已打出的牌），算「打完这回合之后被斩杀的概率」，用「手牌顺序无关」之类对称性减少世界 — [README L1224–1226](/home/user/Hearthstone/README.md#L1224)
- 4. 更多机制（「回手」「变形」「复制」、按其他职业发现、发现后改费用、更多光环和奥秘），每加一个机制重新运行脚本就多收录一批卡牌 — [README L1227–1233](/home/user/Hearthstone/README.md#L1227)
- 5. 组牌和残局连得更紧：把之前的回合算进来，「需要跨回合的 expectimax，计算量会大很多」 — [README L1234–1235](/home/user/Hearthstone/README.md#L1234)
- 6. 元博弈用真实数据 / AI：成对的数据也按对手分开学；用学好的 AI 再打成对的对局（多学几代）；在搜索实际比较的局面上做时序差分学习；更好的特征；对手的回应也用更强的 AI 推演；更多牌组、真实天梯对阵表（如 HSReplay）；比赛赛制（如征服赛） — [README L1236–1245](/home/user/Hearthstone/README.md#L1236)
- 7. 更快的计算：后手的最优换牌曲线在内核里要算 40 多秒，需要更好的算法（直接用组合数计算补抽分布并证明等价） — [README L1246](/home/user/Hearthstone/README.md#L1246)
- 游戏王部分的下一步：对手的响应（连锁、陷阱卡、手坑）和魔法与陷阱区 — [README L1264](/home/user/Hearthstone/README.md#L1264)
- 另：成对·全局对按对手分开学 50.8%，README 认为「按对手分开学对快攻牌有用，成对的数据对奥秘猎人和控制战士有用，两者应该能合起来」 — [README L1017–1018](/home/user/Hearthstone/README.md#L1017)

### Inferences
- AI 方向的下一步基本沿着「更好的价值学习目标」展开（成对数据 × 按对手分开、多代迭代、TD），而不是更深的搜索或 MCTS；这和前几步「往后看一个回合是主要提高」「成对数据修好了反号」两个经验一致。

### Gaps
- README 没有给出这些下一步的优先级或时间计划。

---

## 问题五：规模（卡牌、牌组、模拟局数、训练数据、运行时间）

### Takeaway
卡牌数据 8342 张可收藏卡（引擎收录 1054 张 / 707 个定义），牌组 4 → 8 套（每套 30 张）；单次验证 6400 局，对阵表 1 万到 6 万局，学习数据 1.28 万到 3.84 万局（按对手分开学平均每模型约 1 万条样本，成对学习 266688 对）；运行时间从几分钟到约一小时（四核）。README 没有给出总局数或总计算时间。

### Cited Findings
- 卡牌：8342 张可收藏卡（随从 4832、法术 2349、英雄 845、武器 251、地标 65）；266 个衍生物；22 个基础英雄技能；收录 1054 张 / 707 个定义 / 70 个衍生物 / 18 个英雄技能 — [README L19](/home/user/Hearthstone/README.md#L19)、[README L45](/home/user/Hearthstone/README.md#L45)、[README L56–61](/home/user/Hearthstone/README.md#L56)、[README L125](/home/user/Hearthstone/README.md#L125)
- `RealCards.lean` 8602 行（自动生成），是仓库里最大的 Lean 文件 — `wc -l` 结果，[Hearthstone/RealCards.lean](/home/user/Hearthstone/Hearthstone/RealCards.lean)
- 游戏王：全部 14472 张卡的快照；收录 687 张通常怪兽、20 张效果怪兽、19 张魔法；6 道残局 — [README L1260–1262](/home/user/Hearthstone/README.md#L1260)
- 牌组：4 套（第一批）+ 4 套（`moreDecks`）= 8 套（`allDecks`）；推断模型假设 30 张 — [README L598–599](/home/user/Hearthstone/README.md#L598)、[README L580](/home/user/Hearthstone/README.md#L580)
- 斩杀谜题 35 道；`Puzzles.lean` 整个文件检查时间约 140 秒；谜题二十八的搜索树从约 4100 个局面涨到约 30000 个后被简化 — [README L212–214](/home/user/Hearthstone/README.md#L212)
- 对阵表：贪心、搜索各每对 10000 局（四套牌 6 对）；look、tuned-look 各每对 5000 局；八套牌每对 1000 局（28 对） — [README L493](/home/user/Hearthstone/README.md#L493)、[README L530](/home/user/Hearthstone/README.md#L530)、[README L550](/home/user/Hearthstone/README.md#L550)、[README L625](/home/user/Hearthstone/README.md#L625)
- 调参：每次比较 1800 局（新旧权重各打一组），四轮、617 次比较 — [README L435–438](/home/user/Hearthstone/README.md#L435)
- 验证规模：标准 6400 局（64 对 × 每种先后手 50 局），标准误差约 0.6；调参验证 16000 局和 8000 局；搜索对贪心 3200 局；参数比较每种 1280 局；奥秘猎人成对对局 1600 对 — [README L615](/home/user/Hearthstone/README.md#L615)、[README L458–461](/home/user/Hearthstone/README.md#L458)、[README L465](/home/user/Hearthstone/README.md#L465)、[README L425](/home/user/Hearthstone/README.md#L425)、[README L799](/home/user/Hearthstone/README.md#L799)
- 推断速度实验：每对每种先后手 100 局（`guess search 100 4001 all`） — [README L603](/home/user/Hearthstone/README.md#L603)
- 学习数据：按对手分开学 38400 局、128 个模型、平均每模型约 1 万条训练样本；控制战士 119873 → 120200 条；成对学习 12800 局、266688 对（36882 对结果不同），每套牌每种时刻「一千多到两千多对」（指结果不同的对） — [README L728–730](/home/user/Hearthstone/README.md#L728)、[README L936](/home/user/Hearthstone/README.md#L936)、[README L945](/home/user/Hearthstone/README.md#L945)、[README L961](/home/user/Hearthstone/README.md#L961)、[README L1025](/home/user/Hearthstone/README.md#L1025)
- 运行时间（四核）：`simulate greedy 5000 2026` 两分钟左右；`simulate search 5000 2026` 三四分钟；`simulate look 2500 2026` 45 分钟左右；`simulate tuned-look 2500 2026` 一个小时左右；`simulate infer-look 500 2027 all` 一个小时左右；`learn search 150 5001 1000 global` 五分钟左右；成对学习约 47 分钟；6400 局 `value-ahead` 对 `look` 564 秒、`value-look` 对 `look` 498 秒；look 比搜索慢「十几倍」 — [README L479–486](/home/user/Hearthstone/README.md#L479)、[README L718](/home/user/Hearthstone/README.md#L718)、[README L1028](/home/user/Hearthstone/README.md#L1028)、[README L709](/home/user/Hearthstone/README.md#L709)、[README L438](/home/user/Hearthstone/README.md#L438)
- 构建：下载好工具链后编译要几分钟；后手最优换牌曲线在内核里要 40 多秒 — [README L1159–1160](/home/user/Hearthstone/README.md#L1159)、[README L1246](/home/user/Hearthstone/README.md#L1246)
- 开发过程：76 个提交，2026-12-05 到 2026-12-07；AI 部分依次是「AI step 1: full-turn beam search」「AI step 2 (WIP): determinization, opponent-reply lookahead」「Step 3: tuned per-deck weights」「第四步：贝叶斯推断对手的卡组」「第五步：学出来的胜率和往后看一个回合」「按对手的卡组分开学」「奥秘猎人」「回合数的上限改成…89」「Relearn matchup values at the 89-turn cap; learn values from paired rollouts」 — `git log --oneline` / `git log --date=short`
- 原始输出：`data/sim/` 59 个文件，`data/learn/` 8 个文件 — `ls` 结果，[data/sim](/home/user/Hearthstone/data/sim)、[data/learn](/home/user/Hearthstone/data/learn)

### Inferences
- 按 README 给的每步局数粗算（我的算术，不是仓库的陈述）：对阵表约 20.8 万局（6 万 + 6 万 + 3 万 + 3 万 + 2.8 万）；调参约 617 × 2 × 1800 ≈ 222 万局（假设每次比较新旧两组各 1800 局）；验证和学习另有十几万局；成对学习另外从 266688 个分支点各多打一支到结束。总量在两三百万局的量级，绝大部分来自调参。
- 整个项目（含证明、引擎、模拟器、AI 与实验）的 git 历史跨度只有三天（2026-12-05 至 12-07）。

### Gaps
- README 没有给出总模拟局数、总 CPU 时间、硬件型号（只说「四核」）。
- 第 1 代学习的具体样本数没有在 README 里给出（只给了按对手分开学和成对学习的样本数）。

---

## 问题六：和典型游戏 AI 工作相比不寻常的地方

### Takeaway
不寻常之处主要是「证明」和「统计」的严格分工：规则、斩杀、概率、组牌、隐藏信息和元博弈结论都是 Lean 内核检查过、只依赖三个标准公理的定理，而 AI 的强弱都明确标为统计结论并配标准误差；另外在 AI 侧有一条完整的负面结果链（推断不提高胜率、预测更准不打得更好、符号约束修不好），最后用共同随机数的成对数据解决。

### Cited Findings
- 「搜索在外面做，证明在里面检查」：搜索器证明一次，之后它在任何局面上的结论都成为定理 — [README L210](/home/user/Hearthstone/README.md#L210)
- 概率是内核精确算出的有理数，「不是模拟，也没有浮点误差」；没有 `native_decide` — [README L1141](/home/user/Hearthstone/README.md#L1141)、[README L1162–1163](/home/user/Hearthstone/README.md#L1162)
- 只收录引擎能精确表示的真实卡牌，「拿不准的一律不收」 — [README L66](/home/user/Hearthstone/README.md#L66)、[README L125](/home/user/Hearthstone/README.md#L125)
- AI 侧的一个小证明：权重乘正数不改变 AI 的任何决定（`score_scale`、`score_scale_le`），被调参用来做比 1 小的调整 — [README L431–432](/home/user/Hearthstone/README.md#L431)、[Sim.lean L222–247](/home/user/Hearthstone/Hearthstone/Sim.lean#L222)
- 价值函数特征里用到的「按费用挑最好的组合」由被证明正确的背包动态规划计算（`knapsack_eq`） — [README L668–670](/home/user/Hearthstone/README.md#L668)、[Knapsack.lean L97](/home/user/Hearthstone/Hearthstone/Knapsack.lean#L97)
- 贝叶斯推断的性质（逐张更新与一次性更新一致等）被证明，例子由 `decide` 算出 — [README L582–596](/home/user/Hearthstone/README.md#L582)
- 元博弈：对模拟出来的表证明误差 δ 内的稳健结论；Hoeffding 部分明确标为「统计上的判断，没有在 Lean 里证明」 — [README L506–513](/home/user/Hearthstone/README.md#L506)
- 统计结论的明确标注：「这一步的结果是统计结论，不是证明」（模拟、调参、学习各处） — [README L394](/home/user/Hearthstone/README.md#L394)、[Tune.lean L24](/home/user/Hearthstone/Tune.lean#L24)、[Value.lean L40](/home/user/Hearthstone/Hearthstone/Value.lean#L40)
- 负面/诊断性结果被完整记录：推断对胜率影响很小（50.2%、50.9%）；全特征预测更准但打得不更好；带符号约束重新学「没有用」；看着成对对局挑出来的改法「只当作诊断」 — [README L619–624](/home/user/Hearthstone/README.md#L619)、[README L676–684](/home/user/Hearthstone/README.md#L676)、[README L873](/home/user/Hearthstone/README.md#L873)、[README L872](/home/user/Hearthstone/README.md#L872)
- 仓库自己引用的方法文献：Hoeffding 不等式、古德哈特定律、Bertsekas 1982（投影牛顿法）、Sutton 1988（时序差分）、Glasserman 和 Yao 1992（共同随机数）、Bradley 和 Terry 1952、Burges 等 2005（RankNet）、Brandl 2017 与 Kaplansky 1945（均衡支撑奇数） — [README L510](/home/user/Hearthstone/README.md#L510)、[README L822](/home/user/Hearthstone/README.md#L822)、[README L848](/home/user/Hearthstone/README.md#L848)、[README L877](/home/user/Hearthstone/README.md#L877)、[README L948](/home/user/Hearthstone/README.md#L948)、[README L953–954](/home/user/Hearthstone/README.md#L953)、[README L1215](/home/user/Hearthstone/README.md#L1215)
- 同样的方法也用在游戏王：一回合模型、斩杀搜索器的可靠性与完备性、动作数上界与可判定性 — [README「游戏王」L1250–1261](/home/user/Hearthstone/README.md#L1250)

### Inferences
- 和典型卡牌游戏 AI 工作相比，这个项目在「引擎正确性」一侧投入远多于在「AI 强度」一侧：AI 的最强版本仍是束搜索 + 3 个补全世界 + 贪心对手模型 + 线性/逻辑回归评估，规模（几千到几万局训练）远小于深度强化学习的工作；它的贡献更多在可验证性和实验方法学（成对对局、共同随机数、对挑选偏差的自觉）。
- 形式化给 AI 带来的直接好处在仓库里是局部的：斩杀判定在模拟器中用的是有步数和局面数上限的 `findLethalAI`（4 步、3000 个局面），而不是被证明完备的 `hasLethal`；被证明的部分（规则、背包、推断、元博弈）为 AI 提供正确的环境和组件，但 AI 的决策质量本身没有形式保证。
- 「隐藏信息」有两套互补的处理：`Hidden.lean` 是对所有世界的精确、可证明的「万全之策」（没有概率），模拟器的 look 是按后验抽样的近似；README 下一步要给世界加概率，会把两者拉近。

### Gaps
- 仓库里没有关于这些设计选择和已有文献（如 PIMC、ISMCTS、深度 RL 的炉石 AI）的直接比较；本节的「不寻常」判断基于仓库内容和一般印象，需要文献综述的其他部分补证据。
