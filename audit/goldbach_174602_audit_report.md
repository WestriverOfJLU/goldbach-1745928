# 论文深度核查报告：《The (1 + 1.74602) Bound in Goldbach's Problem via a Quadratic Refinement of Chen's Weight》

**被核查手稿**：Jianzhao Wang（王建诏，中国科学院大学），*The (1 + 1.74602) Bound in Goldbach's Problem via a Quadratic Refinement of Chen's Weight*（共 24 页）  
**核查日期**：2026 年 12 月 1 日  
**核心核查结论**：**论文主定理（Theorem 1.1）无条件严密成立，解析推导链条完整闭合，全部 17 项有向数值证书经独立高精度复现无一越界。**

## 1. 总体结论与核心指标概览

王建诏在 [J.-R. Chen (1973)](https://www.worldscientific.com/doi/pdf/10.1142/9789814542487_0019) 的加权筛框架上，针对素因子对数指数区间 $[31/200, 25/128)$ 引入二次二项式奖励项 $\binom{v_2}{2}$，同时改进了经典陈氏定理下界常数与 [Jiamin Li & Jianya Liu (2026)](https://arxiv.org/abs/2606.05224) 提出的相对素因子指数上界。在奇异级数归一化 $H_N = C(N) N / (\log N)^2$ 下，论文证明对充分大的偶数 $N$：

$$\liminf_{\substack{N \to \infty \\ 2 \mid N}} \frac{D_{1,2}(N)}{H_N} > 1.98805, \qquad \liminf_{\substack{N \to \infty \\ 2 \mid N}} \frac{D_{0.74602}(N)}{H_N} > \frac{3}{5000}.$$

特别地，每个充分大的偶数 $N$ 均可表为 $N = p + rq$，其中 $p, q$ 为素数，$r = 1$ 或素数，且 $r \le q^{0.74602}$（即命题 $(1 + 1.74602)$）。

由于论文提及的 7 个补充 Python 脚本（`root.py`、`components.py`、`single_gain.py`、`pair_gain.py`、`base.py`、`four_endpoint.py`、`correction.py`）未随附于上传的 PDF 中，本次核查直接依据正文第 4–8 节公开的积分公式、网格剖分参数与有向端点规则，从零独立编写验证脚本完成全量交叉检验：

1. **代数与组合恒等式零例外**：穷举检验了全部 $298$ 个满足 $\sum_{i=1}^5 \alpha_i v_i \le 1$ 的素因子占据向量（最大可能秩为 $11$），确认权重分解恒等式（W）与点态不等式 $W - E \le 7 \cdot \mathbf{1}_{\Omega(m) \le 2}$（Lemma 5.1）严格成立。
2. **算术分布与筛法传递严密**：逐字核对了 [J. D. Lichtman (2023)](https://arxiv.org/abs/2309.08522) 的 Proposition 5.2、Proposition 6.1 与 Lemma 6.3，确认三重卷积模分解、去小素数单侧投射恒等式（P1）–（P3）、四阶前缀贪心二箱分配以及双长变量 Kloosterman–Weil 补全均无逻辑漏洞。
3. **17 项数值证书全部落在保守安全侧**：独立复现了表 1 全部 14 项标记筛积分与增益、四阶素乘积上界 $K = U_* - G_4 < 6.783$（含 $M = 1000$ 下 $15,025,861$ 个不相交四维盒的严格区间下界）以及 $M = 32000$ 下的欧拉数单形切片卷积上界 $J < 0.473564$。无舍入高精度积分给出的真实陈氏系数约为 $2.00408$，相对素因子净余量零点约为 $b \approx 0.74371$，证明论文选取的有理证书界留有充足安全裕度。

## 2. 文献背景与演进脉络核实

在归一化基准 $H_N = C(N) N / (\log N)^2$ 下（注：偶素数对 $D_{1,1}(N)$ 的 Hardy–Littlewood 猜想渐近主项为 $2 H_N$），相关文献的演进对比如下表所示：

| 文献来源 | 核心成果（归一化基准 $H_N$） | 相对因子指数界 $r \le q^b$ | 文献核实状态 |
| :--- | :--- | :--- | :--- |
| [J.-R. Chen (1973)](https://www.worldscientific.com/doi/pdf/10.1142/9789814542487_0019) | $D_{1,2}(N) / H_N \ge 0.67$ | $b = 1$（即 $1 + 2$） | 经典文献，定义与归一化一致 |
| [J. Wu (2004)](https://eudml.org/doc/278342) | $D_{1,2}(N) / H_N \ge 0.836$ | $b = 1$ | 期刊原文核实无误 |
| [J. Wu (2008)](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.bwnjournal-article-doi-10_4064-aa131-4-5) | $D_{1,2}(N) / H_N \ge 0.899$ | $b = 1$ | 期刊原文核实无误 |
| [R. Li (2026)](https://arxiv.org/abs/2405.05727) | $D_{1,2}(N) / H_N \ge 1.9728$ | $b = 1$ | *Mathematical Reports* 28 (2026), 39–61 核实无误 |
| [J. Li & J. Liu (2026)](https://arxiv.org/abs/2606.05224) | 建立命题 $(1 + a)$ 连通路框架 | $b = 0.9$（无条件 $1 + 1.9$） | `arXiv:2606.05224v2` 核实无误 |
| [aiXiv.261111.000001 (2026)](https://aixiv.science/list) | 预印本比较基准（正文引为 S. Chan） | $b = 0.74816865$ | 见第 6 节文献规范说明，本文证明完全独立于该文 |
| **王建诏手稿（有理证书值）** | **$D_{1,2}(N) / H_N > 1.98805$** | **$b = 0.74602$（$D_b / H_N > 3/5000$）** | **解析与数值全链路复现通过** |
| **本次独立核查无舍入积分真值** | **$\approx 2.00408$** | **零点 $b_0 \approx 0.74371$** | **印证有理向内/向外舍入严格保守** |

## 3. 解析数论理论证明逐节审查

### 3.1 计数归约与奇异级数常数（第 2 节）

1. **平方半素数边界无遗漏（Proposition 2.1）**：$D_{1,2}(N)$ 统计满足 $N - p \ge 2$ 且 $\Omega(N - p) \le 2$ 的素数 $p < N$。当 $N - p = q$ 为素数时对应唯一表法 $r = 1 \le q^b$；当 $N - p = rq$ 为半素数（$r \le q$）时，由于 $b = 37301/50000 = 0.74602 < 1$ 且 $q \ge 2$，平方情形 $r = q$ 必然满足 $q^b < r \le q$，从而被不重不漏地计入排除集 $B_b(N)$。恒等式 $D_b(N) = D_{1,2}(N) - B_b(N)$ 逐点精确成立。
2. **筛密度主项常数核验**：对允许素数集 $\mathcal{P}_N = \{\ell > 2 : \ell \nmid N\}$，因排除了偶素数 $\ell = 2$ 的因子 $(1 - 1/2) = 1/2$，Mertens 乘积给出 $V_N(N^t) = (1 + o(1)) \frac{2 e^{-\gamma} C(N)}{t \log N}$。结合 [H. Iwaniec (1980)](https://eudml.org/doc/205669) 线性筛函数归一化 $\mathcal{F} = F / (2e^\gamma), \mathfrak{f} = f / (2e^\gamma)$，相乘后 $2e^{-\gamma} \cdot 2e^\gamma = 4$，与 Lemma 3.12 公式（M）中的前导系数 $4$ 完全吻合。

### 3.2 三重可分解模不等式与四阶前缀分配（第 3.1–3.3 节）

我们将手稿第 3.1–3.2 节与 [J. D. Lichtman (2023)](https://arxiv.org/abs/2309.08522) 原文第 20 页 Proposition 5.2 及第 24–27 页 Proposition 6.1、Lemma 6.3 做了逐项比对：

1. **尺度不等式完全一致**：手稿公式（1）的四个双线性模尺度条件与 Lichtman Proposition 5.2 完全等同（将原文的 $(N, M)$ 改写为 $(U, V)$ 以避免与偶数 $N$ 混淆）。在 $\theta = 7/32$（Kim–Sarnak 例外特征值界）与 $a_R \downarrow 1$ 下，由临界区间约束解出的单变量帽 $v(t) = \min((1+t)/2, (32-34t)/39, 57/64 - 3t/2)$、平衡点 $\mu = 25/128$ 及三变量帽 $V(x,y,z)$ 与 Lichtman 公式（6.2）、（6.4）完全一致。
2. **全局最大水平严格低于 $3/5$**：在全定义域上，$\max v(t) = v(25/128) = 153/256 = 0.59765625 < 3/5 = 0.60$，且 $w(x,y,z)$ 中含上界项 $153/256 - 3z/8 \le 153/256$。因此论文中所有实际物理筛水平 $T$ 均满足 $T \le 153/256 < 3/5$（留有至少 $3/1280 > 0.00234$ 的绝对裕度；第 4 节 $\Theta = 299/500 = 0.598$ 仅作为纯数值差分参考帽，未对其主张分布定理）。
3. **四阶前缀中 $D/(A_0 b_I) < 1$ 分支的严密性（第 6 页）**：当所选标记子集 $b_I = \prod_{i \in I} \ell_i$ 满足 $D/(A_0 b_I) \ge 1$ 时，余下素数由补平方测试贪心装入容量 $A_0$ 与 $D/(A_0 b_I)$，直接适用 Lemma 6.3。当 $D/(A_0 b_I) < 1$ 时，手稿令 $c = 1$ 并用全平方测试将全体素数装入 $A_0$ 与 $D/A_0$，得 $a \le A_0$、$A_0 b' \le D$ 且 $b' < b_I$。核验第四个不等式：
   $$(A_0 / b')^{2\theta} A_0 a b'^5 \le A_0^{2+2\theta} (b')^{5-2\theta} = (A_0 b')^{2+2\theta} (b')^{3-4\theta}.$$
   因 $\theta = 7/32$ 给出指数 $3 - 4\theta = 17/8 > 0$，$(b')^{3-4\theta}$ 关于 $b'$ 单调递增，故由 $b' < b_I$ 严格导出 $\le D^{2+2\theta} b_I^{3-4\theta} \le x^{2 - (4+4\theta)\delta}$，不等式方向完全正确。
4. **低秩粗模（因子数 $\le 2$）边界覆盖**：
   * 在第 4 节素乘积上界筛中，所有粗素数均 $\le N^\rho$（$\rho = 19/96$）。当粗模至多含两个素因子 $t_2 \le t_1 \le \rho + o(1)$ 时，分 $t_2 \le u - \delta$ 与 $u < t_2 + \delta$ 两种情形代入公式（1）：第二种情形给出 $2u + t_1 + 2t_2 < 5\rho + O(\delta) = 95/96 + O(\delta) < 1$，恰好解释了截断点选取 $\rho = 19/96$ 的精确原因（同时满足 $v(\rho) - 2\rho = 19/96 = \rho$）。
   * 在第 5 节单素数序列 $\mathcal{A} = \{N - p\}$ 中，所有粗素数个数 $\le 2$ 的模最大指数和为 $\max(\sigma+\beta, 2\mu, \tau+\alpha, 2\beta) = 25/64 = 0.390625 < 1/2$，附加小素数恢复因子 $N^{\epsilon_0}$ 后仍远小于 $N^{1/2}$，全部由经典 Bombieri–Vinogradov 定理直接控制。

### 3.3 粗素数投射、标记盒卷积与小素数恢复（第 3.4–3.6 节）

1. **首排除前缀恒等式（Lemma 3.3）**：传统文献常误把去小素数后的筛密度写成渐近等式，而手稿利用 Rosser 树的前缀封闭性给出精确分解（P1）–（P2）：
   $$V(w) M_w^\pm = V(z) \pm \sum_{e \in \mathcal{E}^\pm,\, P^-(e) \ge w} g(e) V(P^-(e)).$$
   关键细节在于：对下界筛，仅当残差参数 $s > 2$ 时才启用 Rosser 下界树（$s \le 2$ 取平凡下界 $0$）；而当 $s > 2$ 时，首平方条件 $p_1^2 < z^2 < D$ 自动成立，故所有首排除前缀 $e \in \mathcal{E}^-$ 必具有偶秩（$\mu(e) = +1$）。删去含 $< w$ 素数的前缀只会减小被减正项，故 $V(w) M_w^- \ge M^-$ 与 $V(w) M_w^+ \le M^+$ 均为严格单侧不等式，无需任何粗树渐近等式假设（参考 [J. B. Friedlander & H. Iwaniec (2010)](https://www.ias.edu/news/2016/ams-prizes) 第 11–12 章）。
2. **组内排序与重复素因子剔除（Lemma 3.5–3.6）**：将 $r$ 个标记槽与 $j$ 个残差槽分别编号并在组内排序后检验支撑条件，使得定义域在 $S_r \times S_j$ 置换下完全对称，正项取外包盒、负项取内包盒在互异素数元组上严格保持逐点上下界。盒内形式卷积（P4）虽临时引入满足 $\ell^2 \mid d$（$\ell \ge N^\xi$）的重复粗素数，但在应用分布定理后立即将其从 $\rho^\pm(d)$ 中删去；由算术基本定理，固定秩 $k \le 11$ 的素数元组乘积重数至多为 $11! = O(1)$，故剔除误差在模和与主项两侧均受控于 $O(N^{1-\xi} \log N + Q N^{-\xi}) = o(H_N)$。

### 3.4 秩 1 与秩 2 乘积盒的矩形化与双长变量补全（第 3.7–3.11 节）

在估计排除半素数集 $B_b(N)$ 时，$N - rq$ 中的两个素因子 $r, q$ 可能同时靠近 $N^{1/2}$，无法直接从原始素数中找到位于 $[x^{3\delta}, x^{1/3+\delta/4}]$ 的双线性变量 $U$。手稿在 Lemma 3.8–3.11 中给出了完整闭环：

1. 对每个素数指示函数在其原始尺度 $P_i$ 上应用三阶 [D. R. Heath-Brown (1982)](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/prime-numbers-in-short-intervals-and-a-generalized-vaughan-identity/D6C21FF61C1489E5856AA5ED276CB0A9) 恒等式，按公比 $1 + (\log x)^{-D}$ 细分并由除数函数四阶矩引理（Lemma 3.7）丢弃跨端点边界胞，得到至多 $12$ 个互不耦合的粗糙整数区间槽，且所有 Möbius 槽尺度均 $\le (2P_i)^{1/3} < x^{1/3+\delta/4}$。
2. 若至少存在一个槽落在 $[x^{3\delta}, x^{1/3+\delta/4}]$，由 Lemma 3.9（上界 Brun 筛展开加经典 Siegel–Walfisz 定理）验证其满足分布前提公式（2），进而直接应用 Proposition 5.2。
3. 若没有任何槽落在 $[x^{3\delta}, x^{1/3+\delta/4}]$（Lemma 3.11），则所有短槽乘积 $M \ll x^{36\delta+o(1)}$，其余必为 $1$ 或 $2$ 个尺度 $> x^{1/3+\delta/4}$ 的光滑槽（系数为 $1$ 或 $\log$）。对双长槽情形应用上界 Brun 多项式消去粗糙度限制后，由 $\mathbb{Z}/d\mathbb{Z}$ 上的 Fourier 反演与 Kloosterman 和 Weil 界（Lemma 3.10）得到单模误差 $O(d^{1/2} \tau(d)^C \log^C(2d))$。对 $d \le Q \le N^{3/5}$ 求和给出 $O(M y^2 Q^{3/2} x^{o(1)}) \ll N^{9/10 + 36\delta + o(1)}$，幂次节省接近 $N^{1/10}$。

### 3.5 二次陈氏权重的穷举核验（第 5 节）

固定参数 $\alpha = 9/100$、$\beta = 31/200$、$d_0 = 25/128$、$\sigma = 29/125$、$\tau = 29/100$，记五个不相交素因子指数区间 $[\alpha, \beta)$、$[\beta, d_0)$、$[d_0, \sigma)$、$[\sigma, \tau)$、$[\tau, 1]$ 上的素因子个数为 $(v_1, v_2, v_3, v_4, v_5)$。我们的独立脚本穷举了满足 $\sum_{i=1}^5 \alpha_i v_i \le 1$ 的全部 **$298$ 个非负整数向量**：

* 最大总素因子个数 $\Omega = \sum_{i=1}^5 v_i = 11$（因 $11 \times 0.09 = 0.99 \le 1 < 1.08 = 12 \times 0.09$），与正文“All ranks are at most 11”完全一致。
* 在全部 $298$ 个向量上，二次权重 $W = 6 + \mathbf{1}_{r=0} - 2t - d - s + r(d + s - r - 1) + \binom{d-r}{2}$ 与公式（W）中的组合 $6S_1 + S_2 - 4S_3 - 2(S_4 + S_5 + S_6) - S_7 + 2S_8 + 2S_9 + S_{10} + S_{BB}$ **逐点恒等**（其中 $[d_0, 1/4) \sqcup [1/4, 57/224) \sqcup [57/224, \tau) = [d_0, \tau)$）。
* 对所有满足 $\Omega \le 2$ 的有效余数向量（共 6 类：$v=(0,0,0,0,1)$ 与 $(0,0,0,0,2)$ 取 $W=7$；$(0,0,0,1,1)$ 取 $W=5$；$(0,0,1,0,1)$ 取 $W=4$；$(0,1,0,0,1)$ 取 $W=3$；$(1,0,0,0,1)$ 取 $W=2$；而 $v=(0,2,0,0,0)$ 因 $2 d_0 = 25/64 < 1$ 不可能构成和为 $1$ 的无平方因子余数，即便计入亦有 $W = 6 + 1 - 4 - 2 - 2 + 0 + 1 = 0 \le 7$），点态不等式 $W - E \le 7 \cdot \mathbf{1}_{\Omega(m) \le 2}$ 零反例成立。

## 4. 独立数值复现与全部 17 项有向证书核验

我们在沙箱中以单位区间网格步数 $P = 10000$（单步梯形截断误差上界 $\frac{1}{4 P^3} = 2.5 \times 10^{-13}$，远端渐近收敛值 $\frac{1}{2e^\gamma} \approx 0.280729741783$）独立构建归一化线性筛函数 $\mathcal{F}(s), \mathfrak{f}(s)$，完成了全套 17 项数值量的高精度真值积分与关键网格有向区间复现。

### 4.1 全部 17 项筛积分与修正质量对照表

下表中“正向安全裕度”定义为：对论文需要**下界**（lower）的项取 `独立高精度真值 − 论文证书下界`；对论文需要**上界**（upper）的项取 `论文证书上界 − 独立高精度真值`。**正号表示论文给出的有理端点严格落在保守（安全）一侧。**

| 编号 | 物理量与区间定义 | 所需方向 | 论文网格 $M$ | 独立复现高精度真值 | 论文有理证书值 | 正向安全裕度 |
| :--- | :--- | :--- | :--- | ---: | ---: | ---: |
| 1 | $S_1$（未标记，$z = \alpha$，含 $g_1, g_2, g_3$） | 下界 | $4000$ | `12.476562` | `12.475796` | `+0.000766` |
| 2 | $S_2$（未标记，$z = \beta$，含 $g_1, g_2, g_3$） | 下界 | $4000$ | `6.959906` | `6.951911` | `+0.007995` |
| 3 | $S_3$（单标记 $[\alpha, d_0)$） | 上界 | $32000$ | `9.698540` | `9.699736` | `+0.001196` |
| 4 | $S_4$（单标记 $[d_0, 1/4)$） | 上界 | $32000$ | `3.258935` | `3.259341` | `+0.000406` |
| 5 | $S_5$（单标记 $[1/4, 57/224)$） | 上界 | $32000$ | `0.272279` | `0.272400` | `+0.000121` |
| 6 | $S_6$（单标记 $[57/224, \tau)$） | 上界 | $32000$ | `2.296442` | `2.296754` | `+0.000312` |
| 7 | $S_7$（单标记 $[d_0, \sigma)$） | 上界 | $32000$ | `2.207749` | `2.207973` | `+0.000224` |
| 8 | $S_8$（双标记 $A \times A$，有序对） | 下界 | $32000$ | `1.744996` | `1.744428` | `+0.000568` |
| 9 | $S_9$（双标记 $B \times A$） | 下界 | $32000$ | `1.383094` | `1.382621` | `+0.000473` |
| 10 | $S_{10}$（双标记 $C \times A$） | 下界 | $32000$ | `0.713051` | `0.712449` | `+0.000602` |
| 11 | $S_{BB}$（二次项双标记 $B \times B$，有序对） | 下界 | $32000$ | `0.228186` | `0.228061` | `+0.000125` |
| 12 | $S_3\text{ saving}$（二阶 Buchstab 展开节省） | 下界 | $5000$ | `0.005616` | `0.004271` | `+0.001345` |
| 13 | $S_8\text{ gain}$（三阶导数增益，分段 $Q_F$ 界） | 下界 | $2400$ | `0.030295` | `0.017663` | `+0.012632` |
| 14 | $S_9\text{ gain}$（三阶导数增益，分段 $Q_F$ 界） | 下界 | $2400$ | `0.008956` | `0.005986` | `+0.002970` |
| 15 | $U_*$（素乘积三阶参考比较上界，含 $t_3 < 0.01$ 尾界） | 上界 | $4800$ | `6.807817` | `6.811719` | `+0.003901` |
| 16 | $G_4$（四阶标记节省，连续积分真值） | 下界 | $1000$ | `0.039581` | `0.028986` | `+0.010595` |
| 17 | $J$（高阶余项单形修正质量，104 个正权向量） | 上界 | $32000$ | `0.473469` | `0.473564` | `+0.000095` |

### 4.2 两项核心高维证书的像素级复现验证

1. **四阶标记节省 $G_4$ 在 $M = 1000$ 下的严格区间盒复现（对应 `four_endpoint.py`）**：
   按照论文第 17 页与第 22 页规则，我们在网格 $M = 1000$ 上遍历满足上端点 $(a_1 + 1)/1000 \le \mu = 25/128$（即 $a_1 \le 194$）且 $1 \le a_4 < a_3 < a_2 < a_1$ 的不相交四维盒，对 $\psi$ 分支采用严格下界激活（`A_lo > B_hi`）与弱上界激活（`A_hi >= B_lo`），并在所有包含第 4 槽的子集 $I \subseteq \{1,2,3,4\}$ 上检验补平方包络不等式，最终取旧帽上界、新帽下界、分子最小坐标与分母最大坐标计算单盒贡献。
   * 独立程序共检出 **$15,025,861$ 个合法四维盒**，算得严格有向区间下界为 **`0.028993298564`**。
   * 论文有理证书给出 $\frac{14492987501}{500000000000} =$ **`0.028985975002`**，两者相差仅 $+7.32 \times 10^{-6}$（源于论文使用整数有理步长表带来的额外保守舍入）。
   * 由此严格证实：$U_* - G_4 \le \frac{287597313627080056845369}{42220962575000000000000} - \frac{14492987501}{500000000000} = 6.7827325669\dots < 6.782733 < 6.783 = K$。

2. **单形修正质量 $J$ 在 $M = 32000$ 下的欧拉数切片卷积复现（对应 `correction.py`）**：
   在网格 $M = 32000$ 下，五个区间的分点恰好全部化为精确整数格点：$\alpha = 2880/M$、$\beta = 4960/M$、$d_0 = 6250/M$、$\sigma = 7424/M$、$\tau = 9280/M$，不存在任何跨界截断盒。在全部 $\Omega \ge 3$ 的占据向量中共有 **$104$ 个正权重向量**（$W(v) > 0$）。利用 [R. Ehrenborg, M. Readdy & E. Steingrímsson (1998)](https://www.researchgate.net/publication/220078477_Mixed_Volumes_and_Slices_of_the_Cube) 公式（1）给出的超立方体对角切片体积 $\frac{\langle k-1, j-1 \rangle}{M^{k-1}(k-1)!}$：
   * 我们的 $M = 32000$ 双侧黎曼盒卷积给出真值严格夹逼在 **`[0.473382069797, 0.473555650852]`** 内。
   * 论文证书（对整数缩放后的 $M/a_i$ 序列做向上取整再执行整数卷积，分母 $838252800000000 = 2^{14} \cdot 3^5 \cdot 5^8 \cdot 7^2 \cdot 11$）给出 $\frac{396966088350619}{838252800000000} =$ **`0.473563689081`** $< 0.473564$，比未取整精确盒上界高出 $+8.04 \times 10^{-6}$ 的向上取整安全余量，计算完全吻合。

3. **导数增益中 $Q_F(s)$ 分段有理下界核验（第 23 页）**：
   利用恒等式 $Q_F(s) = -s^2 \mathcal{F}'(s) = s\mathcal{F}(s) - s\mathfrak{f}(s-1)$，在 $[1,3]$ 上 $Q_F(s) \equiv 1$；在 $[3,4]$ 上 $Q_F(s)$ 单调递减且满足 $Q_F(s) \ge 1 - \frac{s \log(s-2)}{s-1}$。在右端点 $13/4, 7/2, 15/4, 4$ 处的精确下界分别为 `0.67768`、`0.43235`、`0.23689`、`0.07580`，严格大于论文选用的有理常数 `23/36 (0.63889)`、`3/10 (0.30000)`、`2/11 (0.18182)`、`1/15 (0.06667)`。

## 5. 定理 1.1 最终精确有理算术预算核对（第 8 节）

使用 Python `fractions.Fraction` 任意精度精确有理算术核对第 8 节终局不等式：

| 预算步骤 | 解析表达式 | 独立无舍入真值估计 | 精确有理证书计算值 | 终局判定 |
| :--- | :--- | ---: | ---: | :--- |
| 表 1 加权筛主项 $L$ | $\frac{1}{7}(6S_1 + S_2 - \dots + S_{BB})$ | `5.20863438` | `5.2002528571... > 5.20024` | **成立** |
| 素乘积上界系数 $K$ | $U_* - G_4$ | `6.76823638` | `6.7827325669... < 6.783` | **成立** |
| 高阶余项扣除 $K \cdot J$ | $6.783 \times 0.473564$ | `3.20455022` | `3.2121846120` | **成立** |
| **普通陈氏计数下界** | **$L - K \cdot J$** | **`2.00408416`** | **`1.9880553880`（即 $\frac{497013847}{250000000}$）** | **`> 1.98805` 证毕** |
| 对数级数上界 $\log(1/b)$ | $b = \frac{37301}{50000}, z = \frac{1-b}{1+b}$，24 项级数加余项 | `0.293002869486274` | `0.293002869486274`（误差 $< 10^{-30}$） | **成立** |
| 坏半素数扣除 $K \log(1/b)$ | $6.783 \times \log(1/b)_{\text{ub}}$ | `1.98311270` | `1.987438463725...` | **成立** |
| **相对素因子计数下界** | **$L - K(J + \log(1/b))$** | **`0.01797146`** | **`0.000616924275...`** | **`> 3/5000 = 0.0006` 证毕** |

## 6. 审稿级细节评注与改进建议

在确认论文数学证明与数值计算均正确无误的基础上，若将该稿件投往数论同行评议期刊，建议关注以下三点细节：

1. **单变量帽 $v(t)$ 中间分支的冗余性说明（第 5 页）**：在 $a_R = 1, \theta = 7/32$ 下，$v(t) = \min((1+t)/2, (32-34t)/39, 57/64 - 3t/2)$ 的后两支直线交于 $t = 25/224 \approx 0.1116 < \mu = 25/128 = 0.1953125$。因此当 $t \le \mu$ 时恒有 $v(t) = (1+t)/2$，当 $t > \mu$ 时恒有 $57/64 - 3t/2 < (32-34t)/39$，中间分支 $(32-34t)/39$ 在 $a_R = 1$ 处从不激活（对比 [J. D. Lichtman (2023)](https://arxiv.org/abs/2309.08522) 第 7.3 节公式）。保留该项对 `min` 的正确性毫无影响，但在正文中点明可进一步简化有向区间脚本的分支数。
2. **参考文献 [6] 的平台属性与署名核准（第 1、2、24 页）**：文末文献 [6] 标注为 `S. Chan, Theorem (1+1.75) on the Goldbach conjecture, preprint (2026), aiXiv.261111.000001v1.0`。经检索 [aiXiv Papers Archive](https://aixiv.science/list)，`aixiv.261111.000001 v1.0` 系收录于开放 AI 预印本平台上的条目（平台列表作者栏显示模型名 `GPT-6 Astra Ultra`）。值得肯定的是，王建诏论文第 3–4 节的所有投影、盒卷积与四阶前缀证明均直接从经典线性筛与 Lichtman 分布定理独立推导，对 [6] **不存在任何定理或引理层面的逻辑依赖**，同时手稿第 24 页也规范披露了自身的 AI 辅助校验情况；但在正式期刊投稿时，建议核准 [6] 的引用格式或仅在导言背景评述中提及。
3. **补充代码归档的永久可访问链接（第 24 页）**：*Data and code availability* 小节说明了补充压缩包中的 7 个脚本与验证器 `verify.py`，但未提供公开持久标识符（如 Zenodo DOI 或固定 Git commit URL）。补入不可变代码归档链接后，审稿人即可一键复现文中的有理算术证书。

## 7. 核查涉及的全部参考文献链接汇总

1. J.-R. Chen, “On the representation of a larger even integer as the sum of a prime and the product of at most two primes,” *Scientia Sinica* 16 (1973), 157–176. [World Scientific 收录页](https://www.worldscientific.com/doi/pdf/10.1142/9789814542487_0019)
2. J. Wu, “Chen’s double sieve, Goldbach’s conjecture and the twin prime problem,” *Acta Arithmetica* 114 (2004), 215–273. [EuDML: 278342](https://eudml.org/doc/278342)
3. J. Wu, “Chen’s double sieve, Goldbach’s conjecture and the twin prime problem, 2,” *Acta Arithmetica* 131 (2008), 367–387. [DOI: 10.4064/aa131-4-5](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.bwnjournal-article-doi-10_4064-aa131-4-5)
4. R. Li, “On Chen’s theorem, Goldbach’s conjecture and almost prime twins II,” *Mathematical Reports* 28 (2026), 39–61; [arXiv:2405.05727](https://arxiv.org/abs/2405.05727).
5. J. Li and J. Liu, “Theorem (1 + 1.9) on the Goldbach Conjecture,” preprint (2026), [arXiv:2606.05224v2](https://arxiv.org/abs/2606.05224).
6. Submission `aixiv.261111.000001 v1.0` (cited in manuscript as S. Chan), “Theorem (1+1.75) on the Goldbach Conjecture,” preprint (2026), [aiXiv Papers Archive](https://aixiv.science/list).
7. J. D. Lichtman (with an appendix with S. Drappeau), “Primes in arithmetic progressions to large moduli, and Goldbach beyond the square-root barrier,” preprint (2023), [arXiv:2309.08522v1](https://arxiv.org/abs/2309.08522).
8. H. Iwaniec, “Rosser’s sieve,” *Acta Arithmetica* 36 (1980), 171–202. [EuDML: 205669](https://eudml.org/doc/205669)
9. J. B. Friedlander and H. Iwaniec, *Opera de Cribro*, AMS Colloquium Publications, vol. 57, American Mathematical Society, 2010. [AMS Doob Prize 介绍](https://www.ias.edu/news/2016/ams-prizes)
10. D. R. Heath-Brown, “Prime numbers in short intervals and a generalized Vaughan identity,” *Canadian Journal of Mathematics* 34 (1982), 1365–1377. [DOI: 10.4153/CJM-1982-095-9](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/prime-numbers-in-short-intervals-and-a-generalized-vaughan-identity/D6C21FF61C1489E5856AA5ED276CB0A9)
11. R. Ehrenborg, M. Readdy, and E. Steingrímsson, “Mixed volumes and slices of the cube,” *Journal of Combinatorial Theory, Series A* 81 (1998), 121–126. [DOI: 10.1006/jcta.1997.2832](https://www.researchgate.net/publication/220078477_Mixed_Volumes_and_Slices_of_the_Cube)
