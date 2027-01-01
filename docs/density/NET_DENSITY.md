# 反例密度的有限图上界与极限

2026-12-28。主定理见 [NetGoal](../../External/NetGoal.lean)、[NetCompact](../../External/NetCompact.lean) 和 [NetBad](../../External/NetBad.lean)。本轮的密度界不需要事先假设自然密度存在，也不依赖 Banthia 的结果。**上界趋于零仍未证明。**

## 一、计算对象与结论

用快捷映射 $T$。偶数除以二，奇数取 $(3x+1)/2$。令 $E$ 为所有永远不到达 1 的正整数。非平凡环、无界轨道及它们的全部正整数前驱都计入。按 [StreamEdge](../../External/StreamEdge.lean) 取
$$
 s(x)=2+\lfloor\log_2(x)/4\rfloor,\quad
 \mu(x)=\frac{3^{s(x)}P_{s(x)}(x\bmod 3^{s(x)})}{x},\qquad x>0.
$$
$P_s$ 是外部 Syracuse 概率质量函数。置 $\mu(0)=0$。定义带符号的权重差及其和
$$
 q(y)=\sum_{T(x)=y}\mu(x)-\mu(y),\qquad F(P)=\sum_{y\in P}q(y),\qquad F=F(E).
$$

在 $0\le x<N$ 里只保留两端都小于 $N$ 的边 $x\to T(x)$，忽略方向取连通分量。可选集合 $S$ 是这些分量的任意并，要求 $0,1\notin S$。定义
$$
 V_N=\max_S\sum_{y\in S}q(y).
$$
取每个允许分量的权重差总和的正部再相加，就得到这个最大值。Lean 的 [legal 和 opt](../../External/NetGraph.lean) 直接使用边约束和有限最大化。计算 $q$ 时仍包括来自图外的前驱。由 [boundary](../../External/NetGraph.lean) 有
$$
 \sum_{y\in S}q(y)=
 \sum_{x\ge N,\ T(x)\in S}\mu(x)
 -\sum_{x\in S,\ T(x)\ge N}\mu(x).
$$
第一项只涉及 $N\le x<2N$ 的偶数。第二项只涉及奇数。即使图中某个分量在图外最终到达 1，也允许选择它。

令 $C$ 为 [SyracuseSmooth.C](../../External/SyracuseSmooth.lean) 使用的显式混合常数。对 $k\ge1$ 置
$$
 N_k=2\cdot16^k,\quad R_k=512C/k^5+600(3/16)^k,\quad
 U_k=V_{N_k}+R_k+R_{k+1}.
$$
已在 Lean 中证明
$$
 V_N\longrightarrow F,\qquad 0\le F\le U_{k+1}\le U_k,\qquad U_k\longrightarrow F,
$$
$$
 6F\le\underline d(E)\le\overline d(E)\le 8F\le8U_k .
$$
密度界采用任给正误差后对所有充分大初段成立的形式。$C$ 可能极大，$8U_k$ 可以大于 1。这里没有得到比公开固定高度结果更好的实用数值。若已知所有 $0<x<N_k$ 都收敛，[NetBad.minimum](../../External/NetBad.lean) 另给出 $\overline d(E)\le 8\,\texttt{StreamCost.tail}(k)$。

## 二、为何能够取极限

1. [NetCharge](../../External/NetCharge.lean) 对任意有限 $S$ 证明权重差之和等于全部前驱质量减去 $S$ 的质量。若 $S$ 中每个点至少为 $2\cdot16^k$，前驱至少为 $16^k$，于是任意这样的和都至多为先前的可和误差尾项。在二次幂初段上，差值总和下界来自单个二倍区间的质量上界。[NetSum.absolute](../../External/NetSum.lean) 由此证明 $\sum_y |q(y)|<\infty$。直接拆成两个无限质量之和再相减没有依据。
2. 对任意满足 $P(Tx)\leftrightarrow P(x)$ 的集合，[NetCut.flow](../../External/NetCut.lean) 在截断 $3n$ 把权重差总和化成 $[3n,6n)$ 的偶数入流减 $[2n,3n)$ 的奇数出流。[NetShift](../../External/NetShift.lean) 用相邻起点合流控制指示函数的变化。[NetPeriod](../../External/NetPeriod.lean) 和 [NetAverage](../../External/NetAverage.lean) 用有界周期部分和做分部求和。[NetMix.half](../../External/NetMix.lean) 先固定三进精度再控制变精度误差。两侧各等于相应区间内 $P$ 的倒数和的一半加 $o(1)$。再用 $P(2x)\leftrightarrow P(x)$ 得到 [精确极限](../../External/NetCut.lean)
   $$
   \lim_{n\to\infty}\sum_{3n\le x<4n,\ x\in P}\frac1x=2F(P).
   $$
   由此 $F(P)\ge0$。将 $1/x$ 夹在 $1/(4n)$ 与 $1/(3n)$ 之间，递推控制初段，得到 [NetBounds.density](../../External/NetBounds.lean)。对两个不变集合 $P\subseteq Q$，差集也不变，因而 $F(P)\le F(Q)$。此单调性不适用于任意集合。
3. $E$ 的截断合法，所以 $\liminf V_N\ge F$。若有无限多个最大值超过 $F$ 一个固定量，利用布尔标记的紧性，在最优集合序列上取逐点收敛子列。每条固定边最终都保留，故极限标记满足不变性，且排除 0 和 1，必为 $E$ 的子集。绝对可和允许把极限移入级数。上一步的单调性给出矛盾。这就是 [NetCompact.limit](../../External/NetCompact.lean)。
4. [NetReserve.increment](../../External/NetReserve.lean) 将下一张图的最优集合限制回旧图。新增点的前驱只落在相邻两层，每层代价至多 $p_j=256C/j^6+432(3/16)^j$，且 $p_j+R_{j+1}\le R_j$。这给出 $U_k$ 的单调性。

## 三、与限时测试和公开结果的关系

[NetFinite.limit](../../External/NetFinite.lean) 还证明 $\sum_{0<x<N,\ T^i(x)\ne 1\ (0\le i\le N)}q(x)\to F$。该有限和本身没有单侧保证。[NetPool](../../External/NetPool.lean) 先按 $T^t(x)$ 相同分组，对 $T^{t+J}(x)>2$ 的组取组内总和正部。增加 $t$ 且不缩短 $t+J$ 时，总得分不会增加。由 [NetGraph.endpoint](../../External/NetGraph.lean)，截断 $N_k$ 的得分加上先前的可和误差尾项是 $F$ 的上界。

[公开比较](DENSITY_COMPARISON.md) 中 Banthia 的 [first_landing](https://github.com/anotb/collatz-density-local/blob/main/Level/Descent/Results.lean) 取 $B=b=1$、步长 1、余项 0，推出收敛集合及其补集的自然密度存在。若另用这个外部结果，设 $A(n)=\#(E\cap[1,n))=dn+o(n)$。在 $[3n,4n)$ 上分部求和，$A(x)-dx$ 的贡献是 $o(1)$，主项为 $d\log(4/3)$。结合上面的精确极限得到 $d=2F/\log(4/3)$。后续 [ScaleBad.exactRate](../../External/ScaleBad.lean) 已在本地独立证明这条等式，使用[整数倍尺度比较与分段求和](../counting/SCALE_COMPONENT.md)，未导入该外部首落定理。

## 四、数值检查与未解目标

运行 `python3 experiments/net_graph_check.py 5`。该[独立检查脚本](../../experiments/net_graph_check.py) 用有理数解 [SyracuseBalance.balance](../../External/SyracuseBalance.lean) 的倍增循环方程，对每条边向下取整并累计误差上界。前三个规模还直接逐点加总权重差复查。

| $N$ | $V_N$ 近似值 |
| ---: | ---: |
| 32 | 0.000000 |
| 512 | 0.061903 |
| 8192 | 0.011762 |
| 131072 | 0.016721 |
| 2097152 | 0.016115 |

这些数只对应 $V_N$。脚本未在 Lean 内认证，也没有计算包含误差项的 $U_k$。小图上出现的回升说明 $V_N$ 本身不能当作递减上界。

由 [NetGoal.necessary](../../External/NetGoal.lean)，只要存在反例，就存在固定自然数 $c$，对所有 $k\ge1$ 都有 $1\le8cU_k$。由 [NetGoal.criterion](../../External/NetGoal.lean)，剩余目标是对任意 $\varepsilon>0$ 找到 $U_k<\varepsilon$。等价地，需要证明沿某列增大的截断，所有允许分量的**正净流入总量**趋于零。误差项消失、上界单调、单个分量的流入很小，均不能单独推出该结论。
