# AI agents for Slay the Spire (1 and 2) and other roguelike deck-builders (notes current to 2026-12-07)

Conventions used in these notes:
- **StS1** = the original *Slay the Spire* (Mega Crit). **STS2** = *Slay the Spire 2* (early access since March 2026, frequent beta patches such as v0.107.1, v0.111.0, v0.113.1 and v0.114.0).
- **A10 / A20** = Ascension level. In the STS2 versions studied, A10 is the highest level, and the run ends with two Act-3 boss fights in a row, both of which must be won. In StS1, A20 is the highest level, and the optional Act-4 final boss is the Corrupt Heart.
- **Greedy** = the policy plays its most probable action with no lookahead. **Search** = test-time (decision-time) search.
- "(secondhand)" marks a work whose primary source I did **not** open. Its description comes from the paper named next to it, so treat it as unverified.
- Every [Source] link below was opened. Several arXiv full texts were read through the alphaXiv MCP full-text tool. The AgenticSTS entry relies on alphaXiv's AI-generated report of that paper, and is flagged where used.

## Q1. AlphaDefect: does it exist, who made it, what exactly does it claim, and does the "80% win rate" hold?

### Takeaway
AlphaDefect exists, but it is about **Slay the Spire 2**, not the original game. It is an arXiv preprint (arXiv:2611.31076, cs.AI). v1 is dated 23 Nov 2026 and v2 29 Nov 2026, by Qiyue Chen, Taian Yu and Junpei Komiyama; a fourth author was removed in v2 at his own request. It has not been peer reviewed. The user's description is half right:
- **Correct:** one PPO-trained network per character makes every decision in a run (map, card rewards, combat, shop, events, rest sites).
- **Incorrect:** "an 80% win rate". This holds only with test-time search, and only for the best character. The Defect reached 80.3% with search, 95% CI 78.2–82.3, on 1,500 seeds on v0.111.0 at A10; the lower bound of the CI is below 80%. Without search, the networks win 62–77% across six characters. With search, they win 68–80%.

中文要点：AlphaDefect 确有其事，但研究对象是《杀戮尖塔2》（STS2，抢先体验版），不是一代。它是 2026 年 11 月的 arXiv 预印本，未经同行评审。"80% 胜率"只在 Defect 角色加测试时搜索的条件下成立（80.3%，95% 置信区间 78.2–82.3%）；纯策略（greedy）的胜率为 62–77%。另外，"最强 STS2 智能体"这一说法在 12 月初已被 Spire Mentor 的 Instinct 和 SpireZero 的结果挑战。

### Cited Findings
**Publication facts**
- Title: "AlphaDefect: Expert-Level AI for Slay the Spire 2"; authors Qiyue Chen, Taian Yu, Junpei Komiyama; arXiv subject classes cs.AI and stat.ML; v1 submitted Mon 23 Nov 2026 17:28 UTC, v2 Sun 29 Nov 2026 07:15 UTC; arXiv comment on v2: "v2. Removed the fourth author based on his request" — [arXiv abs page](https://arxiv.org/abs/2611.31076)
- Affiliations in v2: Chen at AgroParisTech / Université Paris-Saclay (corresponding author), Yu at UNSW, Komiyama at MBZUAI. The v2 PDF is dated December 1, 2026 — [paper full text via alphaXiv](https://www.alphaxiv.org/abs/2611.31076)
- The GitHub README still cites the paper as "Chen, Yu, Komiyama, and Huang, 2026". The same four-author citation ("Chen, Q., Yu, T., Komiyama, J. & Huang, H.") appears in the later SpireZero paper — [AlphaDefect-Public README](https://github.com/hmty-CHEN/AlphaDefect-Public); [SpireZero paper, ref. 11](https://arxiv.org/abs/2611.37737)
- v2 acknowledges "Haobo Huang (The Chinese University of Hong Kong) for sharing with us the agent he developed independently and its results" — [paper](https://www.alphaxiv.org/abs/2611.31076)
- Author contributions: Q. Chen conceived and led the project and approved every change to the training runs. The system (headless host, training system, both searches, evaluation tools) "was implemented, and the training runs and evaluations were operated, almost entirely by AI coding assistants (mainly Claude Code, and Codex for side tooling)", and these assistants also drafted Sections 2.2–3 and several appendices, which Q.C. reviewed. T. Yu leads sts2-sim and is a main contributor to CombatSolver. J. Komiyama wrote the abstract, the introduction's motivation, the problem formulation and the related work — [paper](https://www.alphaxiv.org/abs/2611.31076)
- Code, weights, seeds and per-seed results are released under MIT at hmty-CHEN/AlphaDefect-Public. Weights are GitHub release assets weights-v1…v7. Not released: the livestream mod, the ablation-branch checkpoints, and any game files (users need their own copy on the matching beta branch). The original Chinese decision logs are included in `zh/` — [README](https://github.com/hmty-CHEN/AlphaDefect-Public)
- A fork (hu-jy23/AlphaDefect-Public) "adds GRPO, DAPO and DSPO experiments for game v0.114.0". It reports no results for them, and the v0.114.0 code is "not used for any result of the paper" — [fork README](https://github.com/hu-jy23/AlphaDefect-Public)

**What it claims (exact numbers)**
- The abstract says AlphaDefect wins "62–77% of runs across six characters with greedy play and 68–80% with test-time search, after 1.3 to 6.7 billion decisions of training per character". This is at A10, on two game versions current in November 2026, and on test seeds not played in training. Uploaded human runs "are won 11–20% of the time at the same difficulty". The paper claims to be "the strongest publicly reported STS2 agent as of November 2026" — [paper](https://www.alphaxiv.org/abs/2611.31076)
- Table 3 (A10, headless engine, 95% Wilson intervals):

| Character | Version | Network | Seeds | Greedy | Search | Search gain (Δ) |
|---|---|---|---|---|---|---|
| Defect | v0.111.0 | distilled | 1,500 | 76.7 (74.5–78.8) | 80.3 (78.2–82.3) | +3.6 |
| Regent | v0.111.0 | distilled | 1,000† | 74.1 (71.3–76.7) | 77.2 (74.5–79.7) | +3.1 |
| Silent | v0.111.0 | EMA | 1,000† | 71.3 (68.4–74.0) | 74.0 (71.2–76.6) | +2.7 |
| Fool | v0.113.1 | EMA | 3,000† | 62.2 (60.5–63.9) | 68.0 (66.3–69.6) | +5.8 |
| Ironclad | v0.113.1 | EMA | 1,000 | 67.9 (64.9–70.7) | 73.1 (70.3–75.8) | +5.2 |
| Necrobinder | v0.113.1 | raw | 1,000 | 63.1 (60.1–66.0) | 67.6 (64.6–70.4) | +4.5 |

  † marks seeds that were also used to choose the network or the search setting. On v0.111.0 the search is a rollout search in the two Act-3 boss fights only; on v0.113.1 it is an information-set tree search in all boss and elite fights — [paper, Table 3](https://www.alphaxiv.org/abs/2611.31076)
- Retests on 1,000 fresh seeds drawn after all choices were made (Table 4): Defect 77.8% greedy; Regent 74.9% greedy and **80.5% (77.9–82.8) with search**; Silent 71.2 / 73.6; Fool 62.5 / 66.7; Ironclad 66.5% greedy. The Defect network, never trained on v0.113.1, won 74.8% greedy and **81.2% (78.7–83.5) with tree search** on v0.113.1 — [paper, §3.2, Table 4](https://www.alphaxiv.org/abs/2611.31076)
- Released-game check: five networks played on a public Bilibili livestream through a mod, with no human decisions, from 5 to 22 Nov 2026. They won 645 of 866 runs, against 642.5 wins expected from the headless results (difference +0.3 points, 95% CI −2.7 to +3.3). By row: Defect greedy 100/131 (76.3%); Defect with search 138/173 (79.8%); Regent with search 117/151 (77.5%); Silent with search 78/96 (81.3%, which mixes two checkpoints); Fool 162/250 (64.8%); Ironclad 50/65 (76.9%) — [paper, §3.4, Table 6](https://www.alphaxiv.org/abs/2611.31076)
- Human baseline: Spire Codex single-player runs uploaded by players of all skill levels, at A10 on v0.111.0. Win rates were 14.8% for Defect (15,948 runs), 17.1% for Regent, 19.9% for Silent and 16.4% for Necrobinder; on v0.113.1, 13.4% for Fool, 10.9% for Ironclad and 11.5% for Necrobinder. Among players with ≥20 uploaded A10 runs on v0.111.0, only 0.9–5.1% win ≥80% of them, depending on the character — [paper, §3.6, Table 8](https://www.alphaxiv.org/abs/2611.31076)
- Agent baselines, all on earlier versions with different protocols. Chen & Xie zero-search policies on v0.107.1: 8.1 / 12.5 / 2.4 / 15.6 / 1.6% (Defect / Regent / Silent / Ironclad / Necrobinder), 2,560 runs each. Spire Mentor October 2026 tree search: 22.0 / 6.2 / 9.0 / 27.2 / 5.6%, 500 runs each, on an engine that "still granted rewards after the first Act-3 boss" — [paper, §3.6](https://www.alphaxiv.org/abs/2611.31076)
- The secondary article that matches the user's wording has the headline "AlphaDefect Crushes Slay the Spire 2 With an 80% Win Rate". Its body states "62-77% … greedily, 68-80% with test-time search" — [AlphaSignal summary](https://alphasignal.ai/paper/alphadefect-crushes-slay-the-spire-2-with-an-80-win-rate)

**Self-reported limitations**
- Each character was trained once, and the recipe changed between characters.
- Most components were not tested in isolation.
- Several test pools were also used for selection. On fresh seeds, greedy rates stayed within 2 points and search gains within 2.5 points.
- The confidence intervals cover seed sampling only. The checkpoint-to-checkpoint standard deviation was about 1.2 points, against a sampling error of about 1.4 points on 1,000 seeds.
- The search has known residual leaks of hidden information.
- The human and agent comparisons are on different versions.
- In the much harder Dread mode, added in v0.113.0, the best Defect network won only 16.8%.

[paper, §4 Limitations](https://www.alphaxiv.org/abs/2611.31076)

**Competing claims made after AlphaDefect**
- **SpireZero** (CASIA NLPR; arXiv 2611.37737, 27 Nov 2026) reports 70–75% at A10 for each of the five original characters, 73% on average over 2,000 fresh games each, without search. On AlphaDefect's published seed lists, comparing both agents without search, SpireZero is "ahead by about six percentage points with two characters and level with the other two" — [SpireZero](https://arxiv.org/abs/2611.37737)
- **Spire Mentor's "Instinct"** (README, weights release `weights-2026-12-02`) reports these A10 greedy win rates in its own Rust simulator, on 1,000 held-out development seeds each: Ironclad 83.8%, Defect 75.7%, Regent 73.0%, Silent 68.2%, Necrobinder 61.2%, and Fool 52.9% (v0.114.0). An Ironclad-only net won 81.4% (3,255/4,000) on sealed seeds under a pre-registered protocol — [Spire Mentor README](https://github.com/tfriedel/spire-mentor)

### Inferences
- What the user heard is a compressed version of the preprint and the AlphaSignal headline. The accurate statement is: "on STS2 (early access, beta v0.111.0/v0.113.1) at A10, a per-character PPO policy wins 62–77% greedily; with decision-time search in boss fights it wins 68–80%, and ≥80% only for the Defect (80.3%) and in the Regent and Defect retests (80.5%, 81.2%)".
- "Passed 80%" is not statistically established for any single setting. Every ≥80% point estimate has a 95% CI lower bound below 80%.
- "Fully autonomous end-to-end" needs four qualifications:
  1. The engine supplies the legal candidates and also precomputes "consequences of public information", such as damage after modifiers and HP after ending the turn.
  2. The critic receives privileged hidden information during training.
  3. The v0.111.0 search runs in a separate reimplementation (sts2-sim).
  4. The policy plays from structured state, not from pixels.

  It is end-to-end in the sense that a single network makes all in-run decisions, with no hand-written rules for any of them.
- The name "AlphaDefect" plausibly comes from the Defect, the first character trained, which received the longest run (6.7B decisions). This is an inference from Table 1 and the title; the paper does not explain the name.
- The removed fourth author is probably the "Huang, H." in the README and SpireZero citations, likely the Haobo Huang thanked in v2. This is an inference; I did not open v1.
- By early December 2026, "strongest publicly reported STS2 agent" is contested. SpireZero is competitive without search, and Spire Mentor's Instinct claims similar or higher greedy rates in a simulator. No two of these used the same version, seeds and engine, except SpireZero's paired replay of AlphaDefect's seed lists.

### Gaps
- I did not open the v1 PDF, so the fourth author's identity and any changes between v1 and v2 beyond the author list are unverified.
- There is no peer-reviewed venue. I found no conference acceptance.
- The livestream recordings (Bilibili room 26239602) were not checked.
- The Spire Codex statistics were not independently checked.

## Q2. AlphaDefect architecture: simulator, observation, action space, PPO, rewards, curriculum, compute, search

### Takeaway
AlphaDefect has seven main components:
- **Environment:** a headless .NET 9 host that runs STS2's own compiled game assembly (not a reimplementation).
- **Encoder:** entity records (an ID embedding plus a learned projection of a game-data content-table row plus numeric features, including engine-computed previews) passed through a 6-layer Transformer.
- **Action handling:** a candidate scorer with a softmax over engine-listed legal candidates. Each candidate is a pointer to up to two entity records, which handles the variable action space. There are separate combat and non-combat heads.
- **Optimization:** PPO with two-timescale GAE (combat vs deck-building decisions, treated as a semi-MDP) and an asymmetric critic that sees privileged hidden state in training.
- **Rewards and curriculum:** sparse progress rewards, and "combat practice" restarts from the agent's own saved states, weighted toward Act-3 bosses.
- **Compute:** about one consumer GPU plus about 336 CPU engines per character. The six evaluated networks took 25 days and 14.2B decisions in total.
- **Search:** optional search in boss fights only, using public information, adding about 3–6 points.

中文要点：AlphaDefect 的环境是无头运行的游戏原生程序集。观测是实体记录（ID 嵌入 + 游戏数据表 + 引擎预计算的公开信息后果），送入 6 层 Transformer。动作处理是对引擎给出的合法候选逐一打分（指针式，等价于动作掩码），战斗与非战斗决策各有独立的头。训练用 PPO，GAE 分两个时间尺度，价值头使用特权信息（非对称 actor-critic）。课程学习方式是从自身存档状态重开战斗练习。最关键的组件是实体身份信息：去掉后胜率为 0%。

### Cited Findings
**Environment**
- The host "loads the game's compiled assembly into a .NET 9 process and replaces only the game's presentation layer". All asynchronous logic runs on one thread, so a seed and an action sequence reproduce a run exactly. The host can save the player's state in the game's own save format and start practice fights from it with new randomness — [paper §2.3](https://www.alphaxiv.org/abs/2611.31076)
- A Rust reimplementation of combat, built on Spire Mentor's rules core, ran 30–50× faster and agreed on 98–99% of combat steps with random decks. It "diverged almost from the first step" on real Act-3 boss positions and was withdrawn: "We chose fidelity over speed" — [paper §4](https://www.alphaxiv.org/abs/2611.31076)
- Appendix E retrained the Silent in sts2-sim after frame-by-frame lock-step fixes. Lock-step agreement rose from 647/1,000 runs matching at every decision initially to 1,000/1,000 after the fixes. The retrained network reached 69.3% in the real game, against 71.3% for the game-trained network. That run used 4× RTX 5090 and 1,344 engines at about 15,000–16,500 decisions/s — [paper App. E](https://www.alphaxiv.org/abs/2611.31076)

**Problem formulation**
- A run is a POMDP episode with γ = 1. A Defect run is about 800 decisions, about 85% of them in combat.
- Decisions split into combat (play a card on a target, use a potion, end turn, and in-fight card choices) and non-combat (map, card reward, event, shop, rest or upgrade, treasure).
- Viewed only at its non-combat decisions, a run is a semi-Markov decision process.

[paper §1.1, §2.1](https://www.alphaxiv.org/abs/2611.31076)

**Observation**
- The observation is a set of entity records (player, enemy, card, relic, potion, power, map node, event option, …). Each record has integer fields (kind, vocabulary ID, zone, owner, auxiliary ID) and a numeric feature vector.
- Each vocabulary ID also maps to a content-table row (cost, type, rarity, keywords, numeric variables, effect signature) whose learned projection is added to the ID embedding, "so that new content starts near similar content". There were 2,290 IDs in use on v0.111.0 and 2,557 on v0.113.1; the content table had 1,072 and 1,195 columns respectively.
- Engine-computed consequences of public information include card damage and block after all modifiers, the HP lost if the turn ends now, and the HP remaining after an action followed by ending the turn.
- The draw pile is presented sorted, so its order is not revealed. Enemy moves beyond the current intent are given as probabilities from move patterns, never from the RNG.

[paper §2.2, §4](https://www.alphaxiv.org/abs/2611.31076)

**Network**
- Powers and intents are folded into their owners' records. The draw, discard and exhaust piles, the deck and the relics are mean-pooled into slots.
- A 6-layer pre-norm Transformer (width 256, 4 heads) encodes the records.
- An MLP scores each candidate from the encoded records it refers to, its own features and a global vector; a softmax over candidates gives the policy. Combat and non-combat have separate scoring heads and value heads.
- A "future-readout" head predicts what follows over the next 12 decisions (Fool, Ironclad, Necrobinder).
- There are about 19.4–19.6M parameters, 4.7M of them in the encoder and most of the rest in embeddings.

[paper §2.2, App. B](https://www.alphaxiv.org/abs/2611.31076)

**Action-space handling**
- "Every decision is a choice among the legal candidates listed by the engine". Each candidate refers to up to two records, such as a card and its target.
- There is no fixed-size action vector. Scoring only legal candidates is equivalent to perfect action masking with a pointer-style scorer. This interpretation is mine; the mechanism is in [paper §2.2, Fig. 3b](https://www.alphaxiv.org/abs/2611.31076)

**Hidden information during training**
- This is asymmetric actor–critic learning. Only the value heads and an auxiliary fight-outcome head receive privileged inputs: the actual draw order, the pre-rolled upcoming encounters, the next random enemy move, and the pre-generated content of the run.
- The paper notes that a critic conditioned on hidden state can bias advantages, and that this bias was not measured.

[paper §2.2](https://www.alphaxiv.org/abs/2611.31076)

**PPO details**
- Clip 0.2, 2 epochs, value coefficient 0.5. Entropy coefficients are 0.01 for combat and 0.05 for non-combat decisions.
- Two credit timescales:
  - Combat decisions use GAE along all decisions.
  - Non-combat decisions use a separate chain with λn = 0.95, so "a card pick is thus judged by the full outcome of the fights that follow it". Advantages of the two groups are standardized separately.
- Muon updates hidden weight matrices (about 43% of the parameters) and Adam updates the rest. An EMA of the weights is kept with decay 0.999.
- When progress plateaus, the learning rate is halved and the batch doubled by hand, up to 131,072 decisions. This rule follows Beukman et al., RLC 2026. The largest single gains for the Regent (46%→56%) and the Silent (29%→47% and 53%→63%) followed such changes.
- For the Defect and the Regent, the evaluated network is a student distilled from an ensemble of checkpoints. For the Defect this gave +6.4 points on fresh seeds.

[paper §2.3, Table 2](https://www.alphaxiv.org/abs/2611.31076)

**Rewards**
- Full runs:
  - +0.02 per floor
  - +0.1 for the Act-1 boss (+0.5 for the Necrobinder; Table 1 also lists 0.5 for the Defect and the Regent)
  - +0.5 for the Act-2 boss
  - +1.5 for the first Act-3 boss
  - +4 for winning, about 7 in total
  - 0.1 penalty for discarding a potion without taking a new one
  - no shaping for HP, relics or upgrades
- From update 164,606, the Defect's pre-win rewards were withheld and paid in full only at a win.
- Practice episodes give ±1 for a win or loss, plus the HP change as a fraction of max HP, plus boss bonuses.
- The only human data in the evaluated networks was an early Defect reward term comparing deck size with winning human decks; it was later removed.

[paper §2.3, footnote 1](https://www.alphaxiv.org/abs/2611.31076)

**Curriculum**
- Half the engines play full runs; the other half play "combat practice": single fights, or the two Act-3 bosses in sequence, replayed from the agent's own state saved at map decisions, with fresh randomness. The paper relates this to reverse curricula and Go-Explore.
- Act-3 boss pairs are sampled ∝ [p̂(1−p̂)]³, favoring uncertain outcomes in the spirit of Prioritized Level Replay. By the end of training, boss fights are 52–55% of practice episodes.
- For about two days early in the Defect's run, half of the boss practice started from states that the perfect-information CombatSolver had found winnable.

[paper §2.3](https://www.alphaxiv.org/abs/2611.31076)

**Compute**
- One learner GPU per character (RTX 3090/4090; two GPUs in the Defect's first days) and a few hundred engines (336, plus 160 for the Defect and Regent) on 32–68 CPU threads, at about 5,000–10,000 decisions/s.
- Days of training per character: Defect 10.9, Regent 2.7, Silent 2.7, Fool 3.5, Ironclad 3.0, Necrobinder 2.2.
- In total, 25.0 days and 14.2B decisions for the six evaluated networks. This is described as "a lower bound on the compute of the project", since it excludes distillation, evaluation, search experiments and abandoned runs.

[paper §2.3, Table 1](https://www.alphaxiv.org/abs/2611.31076)

**Test-time search**
- Search is used only at decisions where the top candidate's probability is below 0.9. All non-combat decisions are greedy.
- **v0.111.0: rollout search in the two Act-3 boss fights.** Up to 4 candidates and at most 32 rollouts, in two rounds of sequential halving over shared sampled worlds. Each rollout plays the candidate, continues greedily for 12 decisions, and scores the result with the value head. The search departs from the greedy choice only if the paired value difference exceeds 2 standard errors. Rollouts run in sts2-sim (state copy about 0.1 ms) and fall back to greedy on desync, which happened at 1.3–1.4% of search decisions.
- **v0.113.1: information-set tree search in all boss and elite fights.** A closed-loop search with 32 simulations and no rollouts, using the policy as prior and the value head at the leaves. Below the root, actions are selected as in Gumbel MuZero; at the root, sequential halving over the top 4 candidates. The final choice maximizes log π + Q/β with β = 0.06. A search takes about 0.15 s; a Fool run takes about 40 s instead of 8 s.
- **Handling of hidden information.** Each simulation reseeds the RNG streams and reshuffles the draw pile, with privileged inputs set to zero.
  - One leak was found and fixed: true post-fight rewards were visible. Fixing it changed the result by less than 2 points.
  - Residual unreseeded streams remain.
  - A "foresight" search that saw the true future gained only 2.8 points more.
  - 128 or 256 simulations did not beat 32.
  - Four attempts to distill search choices into the policy did not keep the gain.

[paper §2.4, App. A.2](https://www.alphaxiv.org/abs/2611.31076)

**Ablations (Ironclad, continued from 0.60B decisions; greedy on 1,000 fresh seeds at 0.74B decisions)**
- Control: 57.3%.
- No entity identities: 0.0%. No run was won in 1,000 test runs or in 86,400 routine-evaluation runs.
- No engine-computed consequences: −8.3 points (p = 2×10⁻⁵).
- No combat practice: +0.8 points (p = 0.72), i.e. no measurable effect late in training.

[paper §3.3, Table 5](https://www.alphaxiv.org/abs/2611.31076)

**Where runs are lost, and what else was tried**
- The two Act-3 bosses account for 47–68% of greedy losses. From 241 Defect positions lost before those bosses, the perfect-information CombatSolver won both fights in 79.3% of cases, against 40.7% for the network (greedy) under redrawn randomness — [paper §3.5, Table 7](https://www.alphaxiv.org/abs/2611.31076)
- Five deck-building interventions found no gain: counterfactual pick labels, an archetype bias, value-head ranking of picks, doubled non-combat samples, and a deck-value reward. Forcing an archetype cost 6–12 points — [paper §4](https://www.alphaxiv.org/abs/2611.31076)
- **"Community practice"** variant (Appendix A.1). Practice also starts from states reconstructed from 25,711 filtered Spire Codex human runs (Silent, A10, v0.111.0). It reached 72.7% (69.6–75.5), not significantly better than training without human data, but it diversified strategies (it used Shiv cards) — [paper App. A.1](https://www.alphaxiv.org/abs/2611.31076)

### Inferences
- In the paper's own ablations, the main levers are representation choices (entity identities plus content table, and engine previews) and optimization hygiene (smaller steps or larger batches, EMA, ensemble distillation). Search and combat practice matter less late in training.
- Card-reward choice and deck evaluation are not modeled explicitly. They are learned through the non-combat head with slow-timescale credit. Combo or "archetype" cards remain under-explored (see SpireZero in Q3).
- For a Hearthstone-oriented review: candidate scoring with pointers to entities, plus engine-provided previews, is a transferable design for any card game with a variable legal-action set.

### Gaps
- The paper reports no RL-from-scratch baseline without each component. Its ablations are late-training forks from a single run.
- No fixed GPU-hours total is given. Wall-clock days and decision counts are given instead.
- The effect of the privileged critic on advantage bias was not measured, according to the authors.

## Q3. Other Slay the Spire 2 agents (2026): Chen & Xie, Spire Mentor, SpireZero, AlphaSpire and others

### Takeaway
STS2 attracted a burst of RL work between July and December 2026.

| System | Approach | Reported strength at A10 |
|---|---|---|
| Spire Mentor, early version (to Oct 2026) | PPO run policy + chance-node MCTS for combat | 14% five-character mean (own engine) |
| Chen & Xie (Waterloo, Nov 2026) | Zero-search PPO, entity transformer, failure-driven restarts | 8.05% on v0.107.1 |
| AlphaDefect (Nov 2026) | See Q1–Q2 | 62–77% greedy, 68–80% with search |
| SpireZero (CASIA, Nov 2026) | Small PPO set-transformer, no previews, no search, no privileged critic | about 73% |
| Spire Mentor "Instinct" (Dec 2026) | End-to-end PPO in a Rust simulator | 61–84% greedy, simulator-measured |

The jump from about 10% to about 70% within a month of preprints came from better representation, larger decision budgets (billions of decisions), restart curricula and careful PPO step sizes.

中文要点：2026 年下半年 STS2 强化学习进展极快。10 月前最强的方法是 PPO 加 MCTS（Spire Mentor，A10 约 14%）。11 月的纯策略 PPO（AlphaDefect、SpireZero）达到 60–77%，12 月 Spire Mentor 的 Instinct 在模拟器中报告了更高的数字。但各家的版本、种子和引擎都不同，不能直接比较。

### Cited Findings
**Chen & Xie, "Zero-Search Reinforcement Learning for Slay the Spire 2 with Failure-Driven Restarts"** (Xiangqin Chen, Zhengxuan Xie, University of Waterloo; arXiv:2611.12088v1, 9 Nov 2026, cs.LG)
- Environment: a headless .NET 9 host on the STS2 v0.107.1 assembly, with patches and a static rewriter for about 500 UI-touching methods. Exact replay comes from the seed plus the sequence of action indices. The host auto-advances single-option prompts and gold rewards and plays the Crystal Sphere minigame by heuristic — [arXiv](https://arxiv.org/abs/2611.12088)
- Observation: up to 192 typed entity tokens, each with 5 categorical IDs and 32 numeric features. Draw piles are encoded as multisets, with no RNG state. The observation includes the internal ID of the enemy's next move, "slightly more than a human sees".
- Actions: each legal action is a token pointing to up to 2 entities; typically 5–40 legal actions, at most 128.
- Network: 6 pre-norm blocks (width 256, 8 heads, FFN 1024) plus 8 memory tokens, 6,568,453 parameters. Four value heads: return, P(win), floors remaining, and end-of-combat HP fraction.

[arXiv](https://arxiv.org/abs/2611.12088)

- PPO: γ = 0.9998, λ = 0.99, 65,536 samples per iteration, 2 epochs, minibatch 4,096, separate entropy coefficients for combat and non-combat decisions.
- Reward: +0.01/floor, +0.02/elite, +0.1/boss, +1 for a win, −0.1 for a death, plus a potential-based HP term.
- Training scale: base policies at 0.93–1.68B collected decisions; training began on two GPU servers.
- Failure-driven restart curriculum: restarts are allocated across 12 situations (act starts, and monster, elite and boss fights per act) in proportion to where complete runs are lost.

[arXiv](https://arxiv.org/abs/2611.12088)

- Results:
  - 12,800 held-out A10 games: 8.05% mean over five characters (Ironclad 15.6%, Regent 12.5%). AlphaSpire's released networks without search won 0.55% on a common panel.
  - A0: 80.2%, level with Spire Mentor's reported 80.3%.
  - Spire Mentor run in their host on the same 2,000 A10 games: 8.8% for Mentor's search vs 8.2% for theirs; Mentor's own report says 14.0%. Mentor spends 3–5 minutes of search per run; their policy takes 21–27 ms per decision on one CPU core.
  - Swapping layers between the two agents showed that their gap to search "lies in combat; their run-level decisions hold up against Mentor's".
  - A controlled study of 18 runs: failure-driven allocation beat uniform restarts by 3.6 points for the Regent; the Silent effect was small and changed sign.

[arXiv](https://arxiv.org/abs/2611.12088)

- LLM comparison: GPT-6 Astra at maximum reasoning won 0 of 11 A10 games through their text interface (one-sided 95% upper bound 24%), reaching a mean floor of 34.5. DeepSeek V4.1 Flash won 0 of 12. A screenshot-based Codex check lost 0/8, reported as an unverified observation — [arXiv](https://arxiv.org/abs/2611.12088)
- Code: GPL-2.0, with five trained policies and an in-game mod, at HalfVulpes/sts2ai. The game version is checked against 11 assembly hashes — [GitHub](https://github.com/HalfVulpes/sts2ai)

**Spire Mentor** (Thomas Friedel / tfriedel; GitHub, 2026; MIT; README read Dec 2026)
- A Rust port of STS2 combat and run rules for all content in the v0.111.1 stable build. It has Python bindings and WASM, and runs at about 1,500× the game's headless combat logic on one core. Parity against the game's C# code is 100% for Ironclad and 99.4–99.8% for the other characters, checked in lockstep after every action. Whole-run parity was 1,232/1,250 clean (July 2026) — [README](https://github.com/tfriedel/spire-mentor)
- **Previous agent:** chance-node MCTS for fights (1,000 sims take about 14 ms) plus a PPO-trained run-level policy per character. The October 2026 numbers used 8,000 sims per decision on v0.107.1. "Neither agent exploits RNG" — [README](https://github.com/tfriedel/spire-mentor)
- **Instinct:** one transformer (4 blocks × 256, 6.1M parameters) makes every decision, including fights, in one forward pass with no search. It was trained end-to-end with PPO in the simulator.
  - A10 greedy in the simulator: Ironclad 83.8%, Defect 75.7%, Regent 73.0%, Silent 68.2%, Necrobinder 61.2% (each on 1,000 development seeds, about ±3 points), and Fool 52.9% (v0.114.0). The five-character net was trained for 11.0B decisions on v0.111.0.
  - Ironclad, pre-registered evaluation on 4,000 sealed seeds: Instinct 81.4%, against 21.2% for the old search agent.
  - Real-game check: 79.7% in the Rust engine vs 78.7% in the game's assembly on 300 Ironclad seeds (p = 0.72).

  [README](https://github.com/tfriedel/spire-mentor)
- Chen & Xie and AlphaDefect both note that Mentor's October A10 numbers came from an engine version that still granted rewards after the first Act-3 boss — [Chen & Xie](https://arxiv.org/abs/2611.12088); [AlphaDefect §3.6](https://www.alphaxiv.org/abs/2611.31076)

**SpireZero** — Ding Wang, Xingyu Guo, Junru Jin, Jianbo Qiao, Shu Wu, Qiang Liu (CASIA NLPR / UCAS / Shandong U.), "What an RL agent relearns, retains and overlooks when its world is patched", arXiv:2611.37737, 27 Nov 2026
- Setup: PPO on the released game code with graphics removed. Fidelity was verified by replaying 129 runs (11,502 decisions) in the real client. The network sees what a player with perfect memory would see: no draw order, and no engine previews.
- Network: a 4-layer Set Transformer (width 256, 8 heads), a pointer layer over legal options, a hashed 65,536×256 embedding table (16.8M weights) plus 5.1M other weights. "No human games, no language model, no search at decision time and no hand-written knowledge".

[arXiv](https://arxiv.org/abs/2611.37737)

- Training:
  - Two-timescale GAE: λ = λb = 0.95, no discounting.
  - Reward: 1 for a win, +0.01/floor, +0.2 per act boss.
  - An adaptive learning rate holds the policy KL change per step at 0.0005, "about 20 times smaller than usual".
  - 131,072 decisions per step, one pass.
  - 1.7–7.1B decisions per character, >29B in total; one GPU per agent (two for the Ironclad), 160–256 games, 3,000–8,000 decisions/s.

  [arXiv](https://arxiv.org/abs/2611.37737)
- Results:
  - A10: 70–75% per original character, 73% on average, on 2,000 fresh games each.
  - The same networks on v0.107.1, without retraining: 60%.
  - Against AlphaDefect without search, on its published seeds for four characters on v0.113.1: about +6 points on two characters, level on two.
  - Large PPO step sizes cut an Ironclad from 73% to 5–11%.
  - A win-only reward ablation played at the same level.

  [arXiv](https://arxiv.org/abs/2611.37737)
- Patch study:
  - v0.113: the Ironclad's loss traced to a single card (Forgotten Ritual) and was repaired in 3–5 hours of training.
  - v0.114: the Fool dropped from 55% to 21% from changes spread over 40 cards, and had regained only 10 of the 34 lost points after 300M decisions.

  [arXiv](https://arxiv.org/abs/2611.37737)
- Both SpireZero and AlphaDefect almost never take cards "that pay off only in combination". The rank correlation with strong players' card preferences is only 0.18–0.58. Abandoned options are rediscovered more than 10 times more slowly than they were dropped — [arXiv](https://arxiv.org/abs/2611.37737)
- Code is announced at github.com/void-echo/sls2-rl, which I did not open — [arXiv](https://arxiv.org/abs/2611.37737)

**Smaller or hobby STS2 projects**
- **AlphaSpire** (secondhand): a policy-and-search system whose networks for run-level and combat decisions guide a tree search. — [AlphaDefect related work](https://www.alphaxiv.org/abs/2611.31076)
- **sts2-rl-research** (secondhand): separate combat and choice agents without search; 26.6% for Ironclad at A2. — [Chen & Xie](https://arxiv.org/abs/2611.12088)
- **sts2-sim** (C# rules reimplementation, T. Yu et al.) and **CombatSolver** (perfect-information fight solver mod) (both secondhand). — [AlphaDefect](https://www.alphaxiv.org/abs/2611.31076)
- **cmcour "Training an RL Agent to Play Slay the Spire 2"**: PPO with seven specialized models (combat, card picks, rest sites, shops, events, relics, routing) trained in sequence, on 11 worker laptops at about 9 runs/min; "250k+" runs simulated. No win rates, no named author, no date. — [project page](https://cmcour.github.io/sts2Showcase/)

### Inferences
- The field converged on a common recipe in a few weeks:
  - a headless host on the game's own assembly, or a lock-step-verified reimplementation;
  - entity or set tokens with learned ID embeddings;
  - pointer-style scoring of legal actions;
  - PPO with separate credit for deck-building decisions;
  - restart curricula;
  - billions of decisions on a single GPU.
- SpireZero and Spire Mentor's Instinct suggest that AlphaDefect's engine previews and privileged critic are not needed to reach about 70–80%. This weakens the paper's emphasis on its encoding, though entity identities remain essential.
- Measurement differences between versions (v0.107.1 vs v0.111.0 vs v0.113.1), seeds, engines (game assembly vs Rust simulator) and the A10 reward bug can each move the numbers by several points. Any table in the review should carry version and engine columns.

### Gaps
- I did not open the AlphaSpire, sts2-rl-research, sts2-sim, CombatSolver or SpireZero code repositories.
- Spire Mentor's Instinct numbers are README claims measured mainly in its own simulator, with no paper.
- No independent third party has evaluated any of these agents on common seeds, apart from the cross-evaluations the authors themselves ran.

## Q4. Original Slay the Spire (StS1): search-based simulators and bots, and earlier RL attempts

### Takeaway
For StS1, the infrastructure is ForgottenArbiter's CommunicationMod and spirecomm (2019) and gamerpuppy's sts_lightspeed (2021, a C++ simulator aiming at exact RNG). The strongest published full-run bot is rule-based plus combat simulation (Bottled AI: 20–52% at A0 depending on character). RL attempts through mid-2026 remained weak at full runs:
- Oram's DQN: best training average 24.8 floors over 100 runs.
- AscensionAI's PPO: training average 15.1 floors at A0, no fixed-seed wins.
- A REINFORCE run-level net plus lightspeed search: Ironclad A0 from 6% to 14% (secondhand).

No StS1 agent comparable to the STS2 results exists in what I found.

中文要点：一代的研究基础设施是 CommunicationMod 和 sts_lightspeed。最强的公开全流程智能体是规则加战斗模拟的 Bottled AI（A0 胜率 20–52%）。强化学习方法到 2026 年中仍很弱，在 A0 上几乎赢不了。

### Cited Findings
- **sts_lightspeed** (gamerpuppy; C++17 with pybind11 bindings; MIT):
  - Claims "1M random playouts in 5s with 16 threads" and is "Designed to be 100% RNG accurate*".
  - Implements all enemies and relics, all Ironclad and colorless cards, and everything outside combat. Other characters' cards are not listed.
  - Its tree search finds the "best result, knowing the state of the game's rng". This is a clairvoyant, save-and-load-like setting. Search without RNG knowledge is listed as planned.

  [GitHub README](https://github.com/gamerpuppy/sts_lightspeed)
- **Bottled AI** (xaved88 and Typhi; MIT; Python 3.11+ via CommunicationMod):
  - "manually constructed automated decision-making". Prioritized lists decide card, boss-relic and upgrade choices.
  - Combat "searches the possible ways to play a hand, simulates each outcome", weighing about 40 values.
  - It sees only what the player sees.

  [GitHub README](https://github.com/xaved88/bottled_ai)
- Bottled AI win rates, release-03 (October 2024): Ironclad 20% (50 runs), Silent 40% (48), Defect 33% (52), Watcher 52% (50). The page does not state the ascension; AlphaDefect describes these as A0 — [winrates.md](https://github.com/xaved88/bottled_ai/blob/main/docs/winrates.md); [AlphaDefect related work](https://www.alphaxiv.org/abs/2611.31076)
- At A20 (Ironclad, 10 seeds), Bottled AI cleared Act 1 in 20% of runs and won none, with a mean floor of 11.3 — [SpireBench Table 1](https://arxiv.org/abs/2610.12596)
- **Miles Oram, "Slay the Spire – machine learning"** (undated project page):
  - Environment: an own C++ recreation of the game (Ironclad, all four acts).
  - Combat ("micro") uses Double DQN, with about 1,325 inputs, 296 actions and about 18M parameters.
  - Run-level ("macro") decisions use a network estimating the end floor, simulating each option (about 9M parameters), plus a separate HP-loss predictor.
  - A six-stage curriculum.
  - Best average end floor over 100 consecutive training runs was 24.8, with 4 wins in that window. No fixed-model evaluation.
  - Stated limitations: shop decisions are slow; separating the micro and macro models means fight decisions ignore run-level context. The author suggests hierarchical RL as future work.

  [project page](https://milesoram.github.io/slay-the-spire-ml-project.html)
- **AscensionAI** (Justin Chan; technical writeup v0.8.1, 2026-06-04):
  - Plays the live modded StS1 (Ironclad, A0) via CommunicationMod/SpireComm.
  - 717-dim observation, 134 discrete actions with legal-action masking, dense reward shaping.
  - Behavior-cloning warm start from a hand-coded heuristic, then PPO. MLP 717→512→256→256 (about 571K parameters).
  - 16,900+ PPO rollout games. Training average floor over the last 500 games was 15.1, with elite win rate 78% and boss win rate 21%.
  - "Win-rate convergence: Not yet demonstrated; no recorded full victory in the published fixed-seed evals".

  [writeup PDF](https://justinochan.github.io/AscensionAI/AscensionAI_Technical_Writeup.pdf)
- Earlier StS1 learning work, all secondhand:
  - Iyer et al. (CMU ETC student project, 2020): RL on a reimplemented boss fight with a fixed deck, for balance testing.
  - Zelnia (Edinburgh UG4 report, 2023): compares card-picking algorithms based on card synergies or on simulating future fights, with combat left to an existing mod.
  - AutoClad (benmuth, 2025): imitates a scripted combat agent with a neural network.
  - Jialeiv sts-rl-agent (Hugging Face, 2026): a small REINFORCE network for run-level decisions with sts_lightspeed tree search for combat; Ironclad A0 from 6% to 14%.

  [AlphaDefect related work](https://www.alphaxiv.org/abs/2611.31076)

### Inferences
- In StS1, search-based combat with rule-based deck building (Bottled AI) still beats published end-to-end RL at A0. The STS2 RL wave (Q3) has no StS1 counterpart yet.
- STS2's ability to run its own compiled assembly headlessly (Godot/.NET) appears to be a key enabler for the STS2 work. StS1 RL relied on slow live-game control or partial reimplementations.

### Gaps
- The Zelnia PDF exceeded the fetch size limit. The CMU, AutoClad and Jialeiv pages were not opened, so their details are unverified.
- I did not find a peer-reviewed StS1 full-run RL paper.

## Q5. LLM agents on Slay the Spire and benchmarks that include it

### Takeaway
As of late 2026, frontier LLMs can usually win StS1 at A0 (up to 98%) but rarely at max difficulty:
- StS1 A20 with the Heart: ≤20% in Epoch's SpireClimb; SpireBench finds models "matching the average human player but far behind experts".
- STS2 A10: best 35% (GPT-6 Astra, Epoch), and 0/11 under Chen & Xie's text interface.

Benchmarks: SpireBench (StS1, A20, 20 LLMs), Epoch SpireClimb (both games, computer use), AgenticSTS (STS2 memory design), Orak (secondhand), MiniStS, and Bateni & Whitehead FDG'24.

中文要点：大语言模型在一代 A0 已能稳定通关，但在最高难度下远不如专家和专用强化学习智能体。二代 A10 的最好结果为 35%，而 RL 智能体约为 70–80%。

### Cited Findings
- **SpireBench** (Scott C. Lowe, Vector Institute; Sander W. Keemink, Donders/Radboud; arXiv:2610.12596, v2 1 Dec 2026)
  - Setup:
    - Plays the complete released StS1 through "CommunicationModPlus", a fork of CommunicationMod.
    - Ironclad at A20, 10 seeds per cohort, each model at its highest reasoning setting.
    - A themed reskin renames every game term; memory notes carry across floors and runs.
  - Results (acts cleared, mean over 10 runs): Claude Fable 5.1 1.60, GPT-6 Astra 1.50, Claude Opus 5 1.30, GPT-5.6 Sol 1.10. Only GPT-5.6 Sol killed the Heart, once.
  - References: Mega Crit telemetry of 462,224 A20 Ironclad runs averages 0.72 acts cleared (3% Act-4 win). The expert streamer Baalorlord averages 2.98 acts with a 63% Act-4 win rate over 687 runs.

  [arXiv](https://arxiv.org/abs/2610.12596)
- SpireBench findings:
  - Models are too conservative: they preserve HP rather than pursue larger rewards.
  - Puzzle accuracy falls as payoffs move further into the future.
  - The reskin costs 9 points of Act-1 win rate on average, so part of performance rests on prior knowledge of the game.
  - Memories written across runs are often wrong and overly cautious.
  - Mid-tier models beat Bottled AI but not the average human.

  [arXiv](https://arxiv.org/abs/2610.12596)
- **Epoch AI SpireClimb** (Benjamin Ou and Simon Chen, 14 Oct 2026)
  - Setup: a visual computer-use harness (Inspect ReAct), 15 single-shot attempts per character, wiki access and notes allowed; STS2 frozen at v0.107.1.
  - StS1 A0: GPT-6 Astra 98%, GPT-6.1 Sol 97%.
  - StS1 A20 with the Heart: GPT-6.1 Sol 20%, GPT-6 Astra 17%.
  - STS2 A10: GPT-6 Astra 35%, GPT-6.1 Sol 29%, GPT-6 Sol 13%, Claude Opus 5.5 7%.
  - "Top human players regularly reach at least 80% win rates at maximum difficulty."
  - Caveats: small samples and overlapping CIs; StS1 results may reflect training exposure.

  [Epoch AI](https://epoch.ai/publications/ai-systems-are-improving-rapidly-at-slay-the-spire-and-its-sequel)
- **AgenticSTS** (Cheng, Jiang, Sun, Li, Li, Cao, Liu, Zhang, Jin, Zhang; Alaya Lab / SJTU / SII / Nankai / USTC; arXiv:2607.02255, 2 Jul 2026)
  - A bounded-memory LLM agent for STS2: the prompt is rebuilt per decision from five typed layers (protocol, schemas, game-knowledge store, episodic memory, skill library).
  - At A0 with N = 10 per cell: the baseline won 3/10; configurations with the skill layer (L5) won 6/10 (Fisher p ≈ 0.37).
  - With memory updates on, the agent reached A6–A8 on its ascension ladder.
  - Open-source accumulating-context agents (STS2MCP, CharTyr) won 0/5 at A0 and used 66–90× more fresh tokens per score point.

  [arXiv](https://arxiv.org/abs/2607.02255) (details from alphaXiv's AI-generated report; verify against the PDF before quoting)
- **Bateni & Whitehead, "Language-driven play: Large language models as game-playing agents in Slay the Spire"**, FDG '24, DOI 10.1145/3649921.3650013. Its content is unverified (I did not open it). The citation is confirmed in the MiniStS reference list — [MiniStS paper, ref. 31](https://ceur-ws.org/Vol-3926/paper7.pdf)
- **MiniStS** (Bahar Bateni, Jim Whitehead, UC Santa Cruz; EXAG 2024, CEUR Vol-3926):
  - "a simplified Python implementation" of StS with a dynamic rule system in which cards can modify rules.
  - Includes random, look-ahead (simulate to a fixed depth) and LLM (text-rendered state) agents.
  - Code: github.com/iambb5445/MiniSTS.

  [CEUR paper](https://ceur-ws.org/Vol-3926/paper7.pdf)
- **Xiao & Yang, "LLMs May Not Be Human-Level Players, But They Can Be Testers"** (arXiv:2410.02829, 1 Oct 2024). LLM agents on Wordle and StS usually play worse than the average human, but their performance "correlates strongly and significantly" with human-reported difficulty — [arXiv](https://arxiv.org/abs/2410.02829)
- **Orak** (Park et al., ICLR 2026) includes StS among 12 games, but "its LLM plays only combat and card rewards, on the easiest difficulty (Ascension 0), on one seed, with a rule-based bot doing the rest" — [SpireBench related work](https://arxiv.org/abs/2610.12596) (Orak itself not opened)
- **Other LLM work** (secondhand): DemoEvolve raised the mean floor reached by Ironclad at STS2 A0 from 18.17 to 28.83 through human-demonstration-guided harness evolution. Du et al. (2025) play StS from raw screens, clearing 13 floors at A0 — [AlphaDefect related work](https://www.alphaxiv.org/abs/2611.31076)

### Inferences
- For STS2 at A10, specialized RL (about 60–80%) far outperforms the best LLM agents (≤35%) at a fraction of the per-decision cost (about 20 ms on CPU versus hours of model time per game).
- LLM benchmarks mainly test general long-horizon reasoning. The reskin and memory analyses in SpireBench are useful for the review's discussion of knowledge versus reasoning.
- Model names such as GPT-6 Astra and Claude Fable 5.1 are as reported in these late-2026 sources.

### Gaps
- I did not read the full text of Bateni & Whitehead FDG'24, Orak, DemoEvolve, or Du et al. 2025.
- The AgenticSTS backbone and protocol details come from an AI-generated summary.

## Q6. Academic analyses of deck-building roguelikes: randomness, path planning, card-reward choice

### Takeaway
Before 2026, peer-reviewed StS research was mostly analytical. It studied luck versus skill and map-path entropy, plus small studies of path prediction and card picking. These works train no full agents, but they frame the stochasticity and deck-building problems.

中文要点：2026 年前关于杀戮尖塔的学术论文以分析为主（随机性、地图路径熵、选牌），没有训练出完整的智能体。

### Cited Findings
- **Bazzaz & Cooper, "Analysis of Uncertainty in Procedural Maps in Slay the Spire"** (arXiv:2504.03918, 4 Apr 2025; DOI 10.1145/3723498.3723846; FDG 2025 according to AlphaDefect's reference list). It uses information-theoretic path entropy over 20,000 runs. Winning runs show higher normalized entropy, interpreted as more risk-taking, and higher-skill players show distinct later-game risk patterns — [arXiv](https://arxiv.org/abs/2504.03918); [venue per AlphaDefect refs](https://www.alphaxiv.org/abs/2611.31076)
- Secondhand references, all listed in [AlphaDefect related work](https://www.alphaxiv.org/abs/2611.31076):
  - Andersson, Trojanowski & Alvarez, "Are you lucky or skilled? An analysis of elements of randomness in Slay the Spire", IEEE CoG 2023.
  - Trojanowski & Andersson, Bachelor's thesis, Malmö 2021.
  - Nam & Rerkjirattikal, IUKM 2023 (LNCS), on randomness in roguelike deck-builders.
  - Porenius & Hansson, Malmö 2021, a neural network predicting successful map paths.
  - Zelnia, Edinburgh 2023, deck-building algorithms.
- SpireBench's human-telemetry analysis: human runs that play Act 1 as conservatively as the models clear Act 2 in 15% of cases, against 38% for runs that take more fights. This supports the view that risk-taking for growth is central — [SpireBench](https://arxiv.org/abs/2610.12596)

### Inferences
- The analytical literature, which finds that risk-taking correlates with winning, agrees with the RL findings: AlphaDefect's losses cluster at the final bosses, and SpireZero learns resource "pricing". Card-combination discovery, i.e. archetypes, remains the open problem shared by RL and LLM agents.

### Gaps
- I did not open the CoG 2023, IUKM 2023 or Malmö theses. Their findings are listed only as titles and topics.

## Q7. Related deck-builders and "deck building as sequential decision-making": Dominion, Balatro, Monster Train, CCG drafting

### Takeaway
- **Dominion:** the classic benchmark AI is Provincial (Fisher 2014, coevolved buy-menus). A simple Rainbow-DQN buy-only bot was competitive with it (Halawi et al., arXiv 2024). Earlier MCTS and NEAT theses exist.
- **Balatro:** the first academic RL pipeline (Duke, Oct 2026: two-policy masked PPO on a Rust simulator) reaches only about ante 3 of 8.
- **Monster Train:** I found no published agent.
- **Deck building as sequential decision-making:** framed as RL in Q-DeckRec (CIG 2018) and in CCG drafting work, all secondhand except Q-DeckRec.

中文要点：Dominion 有 Provincial（遗传进化）与 DQN 基线；Balatro 的首个学术 RL 工作只打到第 3 关左右（共 8 关）；Monster Train 没有找到公开的智能体。

### Cited Findings
**Dominion**
- **Provincial** (Matthew Fisher, Stanford, 2014):
  - Each strategy is a "buy menu", an ordered list of card and quantity pairs, plus victory-card thresholds.
  - Competitive coevolution: about 100 candidates per generation are tested against 5 leaders, for 32 generations by default.
  - Kingdom-specific: it must be retrained for each new kingdom, taking several minutes, and plays essentially randomly on unseen kingdoms.
  - Card play uses simple look-ahead heuristics.
  - Speed is about 40,000 games/s on an 8-core machine.
  - Claimed "easily competitive with experienced Dominion players", but with no formal human study.
  - Open source (C++/C#).

  [Fisher's page](https://graphics.stanford.edu/~mdfisher/DominionAI.html)
- **Halawi, Sarmasi, Saltzen, McCoy, "Dominion: A New Frontier for AI Research"** (arXiv:2405.06846, 10 May 2024; the PDF uses a CoRL 2022 template header, so the venue is unclear)
  - Dataset: the Dominion Online Dataset, over 2M games, 30,000 processed rated 2-player base-game games.
  - DQN-bot: Rainbow DQN, an MLP with two 256-unit layers, given the state and an action mask. It makes only gain/buy decisions; action plays use Provincial's heuristics. Trained by self-play for 1,000 steps, about 7,000 games and 45 minutes on a GTX 1080 Ti.
  - Over 1,000 games, with the heuristic baselines always moving first (results are win / tie / loss):

    | Opponent | Provincial | DQN-bot |
    |---|---|---|
    | Provincial | — | 575 / 62 / 363 |
    | Big Money | 972 / 4 / 24 | 912 / 27 / 61 |
    | Village/Smithy engine | 994 / 2 / 4 | 418 / 24 / 558 |

  [arXiv](https://arxiv.org/abs/2405.06846)
- Older Dominion AIs, secondhand via Halawi et al.:
  - Fynbo & Nellemann, ITU Copenhagen master's thesis 2010: NEAT networks; beat Big Money 55%.
  - Jansen & Tollisen, Agder 2014 (an IEA/AIE 2015 paper per search results): MCTS, beat moderately experienced humans on 10 simple base cards.
  - Mahlmann, Togelius & Yannakakis, IEEE CEC 2012: evolving balanced card sets.
  - Winder 2014, Evolutionary Intelligence: value approximation.
  - Fenner, Oklahoma MS 2014: ANN-assisted heuristic tree search with effect-vectorized cards.

  [Halawi et al. App. A.2](https://arxiv.org/abs/2405.06846)

**Balatro**
- **Periasami (Ajay Vikram P), Gupta, Cheng, Rosales (Duke), "Reinforcement Learning for the Game of Balatro: A Fast Simulator and Two-Policy Training Approach"** (arXiv:2610.39049v1, 28 Oct 2026; EXAG 2026 per AlphaDefect's reference list)
  - Simulator: a Rust simulator state-diffed against the live game via BalatroBot. The maximal interface has about 3,000 actions and 20,000-dim observations; the training subset V1 has 74 actions and 1,449 dims. Dynamic per-step action masking.
  - Policies: two PPO policies (RLlib multi-agent) share state but act in disjoint phases:
    - the blind policy uses a hand-token transformer with an autoregressive play/discard-then-select-cards head;
    - the shop policy scores item actions as the dot product of an "intent vector" with each item's attended embedding, plus a separate MLP for abstract actions.
  - Rewards are routed per agent, with cross-agent credit.
  - Compute: a single RTX A5000, 4 env runners, 4,000 iterations, about 20.5M env steps.
  - Results: first-blind clear rate above 99%, mean max ante about 3 of 8, no full-run wins. Single-agent baselines "oscillated between greedy and hoarding failure modes".
  - Self-reported limitations: no held-out-seed or live-game evaluation, a single main run, no search.

  [arXiv](https://arxiv.org/abs/2610.39049)
- Prior Balatro work, secondhand via the Duke paper: the community project by GIEWEV reports about 30% simulated and 25% real-game wins on White Stake with multi-agent PPO, on a partial game. BalatroBot, BalatroLLM and BalatroBench evaluate LLM agents on the live game — [Duke paper §2](https://arxiv.org/abs/2610.39049)

**Monster Train**
- I found no published or documented Monster Train agent. A search surfaced only a mention that a StS deck-building approach "could be applied" to Monster Train, in the Edinburgh report, which I could not open.

**Deck building as sequential decision-making, and drafting**
- **Q-DeckRec** (Zhengxing Chen, Chris Amato, Truong-Huy Nguyen, Seth Cooper, Yizhou Sun, Magy Seif El-Nasr; CIG 2018; arXiv:1806.09771). It "learns a deck search policy during a training phase" for collectible card games and needs fewer computational resources than baselines after training. The abstract gives no numbers — [arXiv](https://arxiv.org/abs/1806.09771)
- Secondhand, from [AlphaDefect related work](https://www.alphaxiv.org/abs/2611.31076):
  - Vieira, Tavares & Chaimowicz, SBGames 2020: deep-RL drafting in Legends of Code and Magic.
  - Kowalski & Miernik 2023: summary of the strategy card game AI competition.
  - Kowalski et al. 2023: Tales of Tribute AI competition (a deck-building card game).
  - Ma & Wang, arXiv:2610.33845 (2026): TavernAgent, PPO for Hearthstone Battlegrounds in a purpose-built simulator, about 13M games, "reaches the level of top players".
- Secondhand from search results only (not opened): Gerigk & Engels, AIIDE 2023, "Playing Various Strategies in Dominion with Deep Reinforcement Learning". The AAAI OJS page returned HTTP 520 twice.

### Inferences
- Across these deck-builders, the shared design moves are:
  - legality masking, or pointer scoring over variable item sets (Balatro's intent dot product is another pointer scorer);
  - separating tactical play (combat, blinds) from strategic acquisition (card rewards, shop, buys), either as separate heads or timescales in one net (AlphaDefect, SpireZero) or as separate policies (Balatro, Oram, Spire Mentor's old agent, Dominion's DQN-bot);
  - faithful, fast simulators verified against the live game.
- Single-player roguelike deck-builders cannot use self-play, so progress is measured as win rate against the game. This makes seed-paired McNemar tests and Wilson intervals, as used by AlphaDefect, Chen & Xie and SpireZero, the appropriate evaluation methodology to recommend in the review.

### Gaps
- I did not open Gerigk & Engels (AIIDE 2023), Jansen & Tollisen, Vieira et al., Tales of Tribute, TavernAgent, the GIEWEV Reddit post, or BalatroBench.
- I found no Monster Train work.
- I did not check whether Halawi et al. appeared at a CoRL 2022 workshop.
