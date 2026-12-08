# Eternal Domination γ–θ Conjecture — 事实核查（v2，已纠正）

> 核查日期：2026-12-08
> 来源：arXiv:2609.11500v1 全文（已读 HTML 正文，非摘要）
> 前版 v1 含我从 README 过度推断的内容，已删除，见文末「纠正记录」

## 一、猜想的确切形式

**Conjecture 3.1（γ–θ Conjecture）**

> For every graph G, if γ(G) = γ∞(G), then γ(G) = θ(G).

**Fact 2.1（Burger et al.）** —— 这是全篇的骨架：

```
γ(G) ≤ α(G) ≤ γ∞(G) ≤ θ(G)
```

**推论（我们真正要用的）**：

```
反例  ⟺  γ(G) = γ∞(G) 且 γ(G) < θ(G)
      ⟹  γ(G) = α(G) = γ∞(G) < θ(G)
```

因为 `γ ≤ α ≤ γ∞`，若 `γ = γ∞` 则中间必然相等。
**所以任何反例都必须满足 `γ(G) = α(G)`。** 这是免费的必要条件，
可以用来剪枝，也可以形式化成一条障碍引理。

## 二、定义（原文口径，必须对齐）

| 量 | 原文定义 |
|---|---|
| `γ(G)` | 最小支配集大小 |
| `α(G)` | 最大独立集大小 |
| `θ(G)` | 顶点集的**划分**成团的最少数目。原文明确：`θ(G) = χ(Ḡ)` |
| `γ∞(G)` | 永恒支配数，**one-guard-moves**：每步**只移动一个**守卫到被攻击点，且该守卫必须与被攻击点相邻 |

`γ∞` 的定义细节（原文 §2）：

- 守卫配置是 `D_i ∈ D_k`（大小为 k 的支配集集合）
- 攻击者攻击 `r_i ∈ V − D_i`
- 防御者选 `D_{i+1} ∈ D_k`，由 `D_i` **把一个守卫从其相邻顶点 `v ∈ D_i` 移到 `r_i`** 得到
- `γ∞` 是最小的 k，使 `D_k` 中含有永恒支配集

**不是** "所有守卫同时移动"（all-guards-move），那是另一个模型。

## 三、反例

```
H = Berlekamp–van Lint–Seidel 图
    强正则 SRG(243, 22, 1, 2)
    来自三阶 Golay 码
G = H 的补图
    强正则 SRG(243, 198, 199, 200)，220-正则
    谱 Spec(G) = {220^(1), 4^(110), (-5)^(132)}
```

**数值**：

- `γ(G) = 3`
- `γ∞(G) = 3`
- `θ(G) ≥ 6`，因此 `γ = γ∞ = 3 < θ`

**`θ(G) ≥ 6` 的推导**（原文 + 取整）：

用 Delsarte–Hoffman 界于 G 的团数：

```
ω(G) ≤ 1 − k/s = 1 − 220/(−5) = 45
```

（k = 220 是 G 的度，s = −5 是最小特征值。）
于是 `θ(G) = χ(H) ≥ n/α(H) = 243/45 = 5.4`，取整得 **`θ(G) ≥ 6`**。

原文只写 `≥ 5`，那是没取整的保守写法；严格下界是 6。
（这一点是 Gemini 第 7 轮指出的，核对后确认它是对的。）

**`γ(G) = 3` 的推导**：G 的任意两顶点共同邻居数（λ=199 或 μ=200）远大于 2，
所以两个守卫不可能支配全部 243 个点。程序验证存在支配三元组。

**`γ∞(G) = 3` 的推导 —— 注意，这是穷举，不是结构论证**：

> A variation of the previous program was written that determined that G has
> **1,987,821** dominating sets of size three. The program verified that for each
> such set D = {a,b,c} and every possible unoccupied vertex r ∉ D, an attack on r
> can be defended by moving one of {a,b,c} to r (across an edge) so that the
> resulting configuration of guards is a dominating set of size three.

即：**每一个**三元素支配集都是永恒的。这是 1,987,821 × 240 量级的计算验证，
没有任何"平行四边形恒等式"之类的人工结构证明。

## 四、猜想的已知成立范围（决定搜索必须避开什么）

原文列明，猜想对下列图类**已证成立**：

1. 完美图（perfect graphs）
2. 无三角形图（triangle-free）
3. 最大度 ≤ 3 的图
4. 平面图（Taletskii, arXiv:2412.20120v2）

所以任何候选反例**必须**同时不是以上四类。243 顶点反例确实不是（有三角形、非平面、度为 220）。

## 五、10/11 阶的那些图不是反例

arXiv:2110.09732v2（MacGillivray–Mynhardt–Virgile, 2022）摘要：

> We show that the smallest graph having its eternal domination number less than
> its clique covering number has 10 vertices.

**但这是 `γ∞ < θ`，不是 `γ = γ∞ < θ`。** 那些图满足 `γ < γ∞`，
前提 `γ = γ∞` 不成立，所以它们**不违反猜想**。两者不矛盾。

同理，原文提到 Grötzsch 图的补图满足 `α < γ∞ < θ`，也不是反例（`α < γ∞` 意味着 `γ < γ∞`）。

**这个区分极其重要**：搜索目标必须是 `γ = α = γ∞ < θ`，
而不是 `γ∞ < θ`。后者在 10 个顶点就有了。

## 六、论文明确留下的开放问题

> **We leave as an open problem to find smaller graphs with this property.**
> We note our suspicions that such graphs would likely have a lot of 'symmetry'
> like G or like the complements of Kneser graphs used in [4].

这是论文自己写下的开放问题，**不是我们编的**。作者猜测更小的例子需要大量对称性。

## 七、贡献声明（影响我们如何引用）

> The counterexample graph was found by **GPT-6 Astra** in an experiment run by the
> first author, Tom Adamczewski, whose contribution to this paper was limited to
> setting up and conducting this experiment.

即：**图是 AI 搜出来的，数学论证是 Klostermeyer 的，Adamczewski 负责跑实验。**
这对我们的定位有直接意义——"AI 搜图 + 人工/形式化验证"是已被接受的贡献模式。

## 八、现有 Lean 工程

`github.com/tadamcz/gamma-theta`

- 固定 Lean **4.27.0**（我们是 4.36.0，版本不同）
- 依赖 Formal Conjectures 某 commit
- 有独立 Python 验证脚本 `audit/verify_counterexample.py`
- 论文附录给了原始暴力脚本（读 `b.csv` 邻接矩阵，`itertools.combinations` 找支配三元组）

## 九、对我们可行的方向

**必须满足的三个硬约束**（否则不是反例）：

1. `γ(G) = α(G)`（否则 `γ < α ≤ γ∞`，前提失败）
2. `γ(G) = γ∞(G)`
3. `θ(G) > γ(G)`

**自动排除**：完美图、无三角形图、Δ≤3、平面图。

**搜索空间**：由于约束 1 极强（`γ = α` 是很罕见的情形），
穷举一般图不现实。原文作者自己也说需要"大量对称性"，
所以合理族是：**顶点传递图 / Cayley 图 / 强正则图及其补图**。

**参数恒等式**：对 SRG(v,k,λ,μ) 有 `k(k−λ−1) = (v−k−1)μ`。
对 (243,22,1,2)：`22·20 = 220·2 = 440`，`v = 1+22+220 = 243`。
**v 被参数唯一锁死**，所以不存在"更小的 (v,22,1,2)"。
要更小的反例必须换参数组。

## 纠正记录

**v1 中以下内容已删除，因为原文里不存在：**

- 声称 `γ∞(G)=3` 的证明是"三情形论证（2/1/0 个 H-邻居）"
- 声称用了"平行四边形恒等式 `c = p + q − r`"
- 声称 `θ(G)>3` 靠"围绕顶点的双重计数得 |C|=81 与 22×10≠80×2 矛盾"

**实际**：`γ∞(G)=3` 是 1,987,821 个支配三元组的穷举验证；
`θ(G) ≥ 5` 是 Delsarte–Hoffman 界。上面那三段是我从 README 过度推断编出来的。

**教训**：摘要和 README 不能替代原文；写"事实核查"前必须读正文。
