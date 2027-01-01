# 精确自然密度与单个连通分量的整数上界

2026-12-28。沿用[反例密度的有限图上界](../density/NET_DENSITY.md)的记号。主定理是 [ScaleLimit.density](../../External/ScaleLimit.lean)、[ScalePeak.estimate](../../External/ScalePeak.lean) 和 [ScaleGoal.criterion](../../External/ScaleGoal.lean)。全体正整数收敛仍未证明。

## 一、最终需要压小的整数

采用快捷映射 $T$，偶数除以二，奇数取 $(3x+1)/2$。给定 $M\ge1$，画出 $1\le x<2M$ 中两端都在范围内的边 $x\to T(x)$。忽略方向，去掉含 1 的连通分量。对余下每个连通分量 $A$，定义
$$
 b(A)=|A\cap[M,2M)|,\qquad j(A)=|\{y\in A:y\equiv2\pmod6\}|.
$$
记最大值为 $B(M),J(M)$，无剩余分量时取零。两个最大值可以由不同的分量达到。Lean 中还保留了孤立的 0 并禁止选取它。[ScaleAtom.atom](../../External/ScaleAtom.lean) 用非空、内部边两端同时入选、没有更小的非空合法子集这三个条件编码单个分量。

已证
$$
 \boxed{J(M)\le B(M)\le r(J(M)+1)+\lfloor 2M/3^r\rfloor}\quad (r\in\mathbb N).
$$
进而
$$
 \boxed{\text{全体正整数收敛}
 \iff \forall c,L\in\mathbb N,\ \exists M>L,\ cJ(M)<M.}
$$
若有反例，就存在固定 $D,L$，使每个 $M>L$ 都满足 $M\le D J(M)$。只需在任意晚的尺度上使最大计数占比任意小。**尚未得到这个无条件上界。**

### 为什么只数模 6 余 2 的点

1. 每个 $x<M$ 的倍数 $2x$ 同属分量，给出下半区与所有偶点之间的双射。因此 $b(A)$ 恰好等于 $A$ 的奇数个数。
2. 每个分量至多有一个点 $x$ 满足 $T(x)\ge2M$。若有这样的点，所有成员在图内都会到达它。没有出口的分量也在估计范围内。[ScaleJoin](../../External/ScaleJoin.lean)
3. 内部奇数步到达偶数时，终点必为 $6j+2$。它比奇前驱 $4j+1$ 和下一点 $3j+1$ 都大。把有限图按顶点从小到大加入时，它同时连接这两个旧点。两个旧点可能已在同一分量中，所以 $j(A)$ 也计入闭环情形。
4. 从 $A$ 的全部奇数开始，每轮向前走一步，只保留仍在本分量内的奇数。奇数上的 $T$ 单射，每步损失至多 $j(A)+1$。连续保留 $r$ 轮后的点满足 $3^r\mid x+1$，因为奇数步有 $2(Tx+1)=3(x+1)$。最多留下 $\lfloor 2M/3^r\rfloor$ 个点。[ScaleChain.bound](../../External/ScaleChain.lean)

## 二、从总权重到单个分量

$E$ 是永远不到 1 的正整数集合，$F$ 为 [NetBad.F](../../External/NetBad.lean)。令 $m\ge1$，$L_m=2\cdot16^m$。对每个 $M\ge 2^{4m+5}$ 都有
$$
 F\le 2\cdot3^m L_m\frac{B(M)}{M}
   +8\,\mathrm{err}(m)+\mathrm{tail}(m).
$$
这里 $\mathrm{err}(m)=C/m^6$，$\mathrm{tail}(m)=\sum_{i\ge m}(256C/i^6+432(3/16)^i)$。两个误差均趋零。先固定 $m$ 再选 $M$，前面的大系数不随 $M$ 变化。

* 在 $E\cap[1,2M)$ 中，为每个小于 $L_m$ 的点选取其分量，合并后记作 $S$。$S$ 至多由 $L_m$ 个分量组成。所有遗漏反例都至少为 $L_m$，可直接使用权重差的单侧尾界。[ScaleCover.captured](../../External/ScaleCover.lean)
* $S$ 的净流入至多为入流。图外进入 $S$ 的边均由 $x\in S\cap[M,2M)$ 的偶前驱 $2x$ 给出。它们至多有 $L_m B(M)$ 个。使用 [StreamWindow.target](../../External/StreamWindow.lean) 控制这些前驱的总质量，得到上式。[ScalePeak.estimate](../../External/ScalePeak.lean)
* 反方向也成立。若全部正整数收敛，对任意固定 $H$，充分大图中所有含 $1,\ldots,H$ 中任一点的分量都已经连到 1。对一个剩余分量，成员若最终落到 $[1,H]$，首次落点必相同。用单点集或空集作为允许落点，[StreamLanding.uniform](../../External/StreamLanding.lean) 统一控制其在上半区占据的比例。于是 $B(M)/M\to0$。[ScaleEntry](../../External/ScaleEntry.lean) 和 [ScaleSparse](../../External/ScaleSparse.lean)

上述推导允许真正成环的反例，也允许逃逸。没有预先假设任何反例轨道必离开有限图。

## 三、独立证明自然密度存在

对任意不变集合 $P$，即 $P(Tx)\leftrightarrow P(x)$，本工程独立证明
$$
 d(P)=\lim_{N\to\infty}\frac{|P\cap[0,N)|}{N}
     =\frac{2F(P)}{\ln(4/3)}.
$$
不需要引入 Banthia 的首落定理。原有外部 Syracuse 混合输入仍参与证明。对反例集合，令 $D=\ln(4/3)$，结合 [NetGoal](../../External/NetGoal.lean) 得到
$$
 d(E)=2F/D\le 2U_k/D,\qquad 2U_k/D\downarrow d(E).
$$
[ScaleBad.finiteRate](../../External/ScaleBad.lean) 同时给出[联合时限](../floors/MINIMUM_CLOCK.md)测试失败比例的同一个极限。数值系数 $2/D\approx6.952119$，原上界使用的是 8。

证明要点如下。

1. 设 $a(n)$ 是 $P$ 的初段比例。利用 $P(2x)=P(x)$、$P(3x+2)=P(2x+1)$ 和相邻起点合流，得到 $a(2n)-a(n)$、$a(3n)-a(n)$ 都趋零。[ScaleCount](../../External/ScaleCount.lean)
2. 归一化的 $3^i/2^{\lfloor\log_2(3^i)\rfloor}$ 两两不同，且全在 $[1,2]$ 内。取两个足够接近的值相除再取幂，可用两个形如 $2^u3^v$ 的整数之比从下方逼近任意正整数 $k$。由初段计数的单调性及增量不超过区间长度，得到 $a(kn)-a(n)\to0$。[ScaleRatio](../../External/ScaleRatio.lean) 和 [ScaleStable](../../External/ScaleStable.lean)
3. 在任意满足 $a(n)\to a$ 的子列上，固定 $k$，按 $[in,(i+1)n)$ 分割 $[3kn,4kn)$。每小段的计数除以 $n$ 趋于 $a$。上下夹住倒数和，得
$$
 a\sum_{i=3k}^{4k-1}\frac1{i+1}\le 2F(P)\le a\sum_{i=3k}^{4k-1}\frac1i .
$$
两端都趋于 $a\ln(4/3)$，每个聚点相同。[ScaleBlock](../../External/ScaleBlock.lean)、[ScaleLog](../../External/ScaleLog.lean) 和 [ScaleLimit](../../External/ScaleLimit.lean)

## 四、整数复核

[experiments/scale_graph_check.py](../../experiments/scale_graph_check.py) 用并查集逐点插入图。对 $1\le M\le128$，还独立追踪每条轨道直到离图或成环，逐分量比对最小成员、$b(A)$、$j(A)$ 及上述放缩。脚本属于数值检查，没有作为 Lean 证明输入。

| $M$ | $B(M)$ | $J(M)$ | 达到 $J(M)$ 的一个分量的最小成员 |
| ---: | ---: | ---: | ---: |
| 1,024 | 177 | 107 | 27 |
| 2,048 | 367 | 231 | 27 |
| 4,096 | 29 | 15 | 667 |
| 262,144 | 729 | 479 | 1,819 |
| 1,048,576 | 1,129 | 743 | 4,255 |
| 2,097,152 | 1,108 | 721 | 13,551 |
| 4,194,304 | 950 | 632 | 9,663 |
| 8,388,608 | 1,845 | 1,204 | 31,911 |
| 16,777,216 | 3,826 | 2,501 | 31,911 |
| 33,554,432 | 4,222 | 2,825 | 60,975 |

运行 `python3 experiments/scale_graph_check.py 25` 可复现。最后两列为相邻二次幂之间最大的 $J(M)/M$ 所在的 $M$ 和对应计数。每次只加入两个点，未被加入操作触及的分量，其 $j(A)$ 不变且分母变大，因此只需在区间起点和每次被触及的分量中更新纪录。在 $2^{24}\le M\le 2^{25}$，最大比例为 $4265/27572786$，高于右端点的 $2825/33554432$。这说明只看二次幂会漏掉波动。沿二次幂序列证明占比趋零仍足以应用判据。有限样本不能决定该极限。
