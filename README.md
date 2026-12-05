# Hearthstone × Lean 4

用 Lean 4 把一个炉石传说风格卡牌对战的核心规则写成形式化定义，然后在上面证明定理：
既有对所有局面都成立的规则性质，也有具体残局的斩杀与「无论怎么打都斩杀不了」。

## 现在有什么

| 文件 | 内容 |
|---|---|
| `Hearthstone/Basic.lean` | 数据结构：随从、英雄、玩家、局面、卡牌、效果 DSL、动作 |
| `Hearthstone/Rules.lean` | 规则（操作语义）：出牌、目标选择、攻击、嘲讽、圣盾、护甲、死亡结算、抽牌与疲劳、回合切换 |
| `Hearthstone/Cards.lean` | 一组通用的示例卡牌 |
| `Hearthstone/Theorems.lean` | 对所有局面成立的规则性质 |
| `Hearthstone/Solver.lean` | 斩杀搜索器，以及它的可靠性和完备性证明 |
| `Hearthstone/Puzzles.lean` | 两道斩杀谜题和它们的证明 |

### 规则性质（`Theorems.lean`）

- `taunt_blocks_face`：对面有嘲讽随从时，不可能攻击对方英雄。
- `step_no_dead`：任何动作结算完之后，场上不会留下生命值为 0 的随从。
- `mana_nonincreasing`：回合内任何动作都不会让法力值增加。
- `board_le_maxBoard`：「我方随从不超过 7 个」是不变量。
- `Minion.takeDamage_divineShield`、`Hero.takeDamage_armor`、`Hero.takeDamage_total`：圣盾和护甲的结算方式。

### 搜索器（`Solver.lean`）

`findLethal n s` 是一个普通的深度优先搜索，寻找长度不超过 `n` 的斩杀序列。证明了：

- `findLethal_sound`（可靠性）：它找到的序列一定真的是斩杀；
- `findLethal_complete`（完备性）：只要存在长度不超过 `n` 的斩杀，它就一定能找到；
- `noLethalAfter_spec`：由完备性得到，搜索器说「没有斩杀」，就证明了「不存在斩杀」。

思路是「**搜索在外面做，证明在里面检查**」：搜索器只需要证明一次是对的，之后它在任何局面上给出的结论都自动成为定理。

### 谜题（`Puzzles.lean`）

- **谜题一（先解嘲讽）**：证明了两种 5 步斩杀都成立，并证明 4 步以内不存在斩杀。
- **谜题二（圣盾）**：证明了两种斩杀都成立；并证明如果第一步把 2 点伤害的法术打在圣盾上，
  之后无论怎么打都斩杀不了。

两道题的第二种解法都是搜索器找到的，不是人写的。

## 构建

先安装 Lean 的版本管理器 [elan](https://github.com/leanprover/elan)：

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

然后在仓库根目录：

```bash
lake build
```

Lean 版本固定在 `lean-toolchain` 里（目前是 v4.36.0），elan 会自动下载。
本项目目前不依赖 Mathlib，下载好工具链之后编译只需要几秒钟。

所有证明都不含 `sorry`，也没有用 `native_decide`：谜题里的计算全部由 Lean 内核检查。

## 设计要点

- **局面总是从当前行动方的视角来写**：`State.me` 是正在行动的玩家，`State.opp` 是对手，回合结束时交换。所有规则只写一遍。
- **卡牌效果是数据，不是任意函数**：`Effect` 是一个小的 DSL，含义由唯一的解释函数 `Effect.apply` 给出。卡牌文本的含义因此没有歧义，也可以被枚举和比较。
- **非法动作返回 `none`**：`State.step : State → Action → Option State`。「这个动作合不合法」和「它做了什么」写在同一个地方。
- **目前的简化**：随从总是放在最右边；牌库顺序固定（相当于固定了一次洗牌结果）；没有亡语、触发器、光环、奥秘、武器、英雄技能、风怒、冻结、法术伤害和随机效果。

## 下一步

1. **回合内动作数的上界**：证明每个动作都让某个度量严格下降，从而把「N 步之内无斩杀」升级为「本回合无斩杀」。
2. **亡语与触发器**：死亡结算会变成一个循环（亡语可能杀死更多随从），需要处理终止性和结算顺序。
3. **随机效果**：引入 Mathlib 的概率分布 `PMF`，把「能否斩杀」变成「斩杀的概率」。
4. **隐藏信息**：对手手牌未知时，对所有与已知信息一致的手牌取量词。
5. **更多机制**：武器、英雄技能、风怒、冻结、法术伤害。
