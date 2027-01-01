# 首次落点的统一稀疏性估计

2026-12-28。接续[移动高度权重上界](LOAD_BOUND.md)。本轮消去了原先对正比例下界的尺度损失。全体正整数收敛仍待证明。

## 主结论

$T$ 为快捷映射，偶数除以二，奇数取 $(3x+1)/2$。令 $M,H$ 为正整数，$I_H=[\lceil H/2\rceil,H]\cap\mathbb N$。对 $Z\subseteq I_H$，记 $U(M,H,Z)$ 为 $[M,2M)$ 中满足以下条件的整数 $x>H$。

* 如果轨道首次进入 $[1,H]$，落点属于 $Z$。
* 永远不进入 $[1,H]$ 的起点也全部计入。

[StreamLanding.full](../../External/StreamLanding.lean) 给出对任意正整数 $m$ 的无条件上界。令 $d=\lfloor\log_2 M\rfloor$，取 $5000m\le d$ 和 $2^{4m+5}\le H<2^{d-20m}$。则

$$
\frac{|U(M,H,Z)|}{M}
\le A(m)+10^6 m3^m\frac{|Z|}H,
\qquad A(m)\xrightarrow[m\to\infty]{}0.
$$

$A(m)=10^6\sum_{i\ge m}i\big(256 C_{\rm mix}/i^6+432(3/16)^i\big)$。这里用的是本地已接入的外部 Syracuse 混合定理中的常数，可能非常大。[StreamLimit.decay](../../External/StreamLimit.lean) 证明上述极限。先固定精度选 $m$，再增大 $M,H$。系数与时间长度、起点尺度和允许的高度无关。

特别地，若 $H\to\infty$、$M/H\to\infty$，则任何 $|Z|=o(H)$ 的集合都有 $|U|=o(M)$。取空集即可控制永不抵达的起点。该结果本身没有限定抵达时间，也不允许固定 $H=31$ 后令 $m\to\infty$。

## 回到限时首次落点

令 $n=\lfloor\log_2 M\rfloor+2$，$q=\lfloor n/400\rfloor$，$J_0=\lfloor97n/20\rfloor$，$w_z$ 是在 $J_0-q$ 个快捷步以内首落到 $z$ 的起点数。由 [StreamScale.rare](../../External/StreamScale.lean)，在 $H=n^{12}$ 上有

$$
 |Z_M|/H\to0 \quad\Longrightarrow\quad
 \frac1M\sum_{z\in Z_M}w_z\to0 .
$$

集合可随所有权重事后选取。例如 $\lfloor H/\log n\rfloor$ 个权重最大的落点也只能承接 $o(M)$ 个起点。更一般地，[StreamScale.small](../../External/StreamScale.lean) 同时控制 $n^{12}\le H\le2^{\texttt{RapidCut.bottom}(n)}$ 的全部高度。上一轮的显式有限估计仍可在更稀的集合上使用。

给定 $D>0$ 和附加时间 $J$，定义 $K(M,H,J,D)$ 为满足下列条件的 $z\in I_H$。

$$
 M\le D H w_z,\qquad H w_z<D M,\qquad
 \forall\,0\le i\le q+J,\quad T^i(z)\notin[1,31].
$$

[StreamMiddle.necessary](../../External/StreamMiddle.lean) 证明若有反例，则存在固定 $D>0$，对所有充分大的 $M$、上述全部高度和全部 $J$，都有

$$
 H<D|K|,\qquad M\le D\sum_{z\in K}w_z.
$$

[StreamMiddle.actual](../../External/StreamMiddle.lean) 进一步证明每个 $M,H$ 均可选一个有限 $J$，使这批落点全为正整数反例。这个 $J$ 通过有限集合上已收敛元素的到达时间上确界选出，没有给出可计算的统一截止时间。

证明先用总权重至多 $M$ 得到权重至少 $DM/H$ 的落点不超过 $H/D$ 个，再用新上界将它们的总质量压小。过轻落点总权重至多 $M/D$。若中间部分也稀疏，新上界第二次适用，与 [RapidGoal.necessary](../../External/RapidGoal.lean) 矛盾。

## 为什么不会积累时间重数

1. **一步权重。** 令 $P_s$ 为外部 Syracuse 分布，$r_s(x)=3^sP_s(x\bmod 3^s)$，$s(x)=\lfloor\log_2(x)/4\rfloor+2$，$\mu(x)=r_{s(x)}(x)/x$。给出边 $x\to T(x)$ 赋权 $e(x)=r_{s(Tx)-(x\bmod2)}(x)/(x+1)$。[StreamEdge.incoming](../../External/StreamEdge.lean) 由分布的递推证明进入任意正整数 $y$ 的总边权至多 $\mu(y)$。
2. **跨层误差。** 在 $2^{4i}\le x<2^{4i+4}$ 上可能的分布深度只有 $i$ 到 $i+3$。[StreamMix.compare](../../External/StreamMix.lean) 用已形式化的 explicitSyracuseMixing_six 控制不同深度间的平均绝对差。[StreamCost.budget](../../External/StreamCost.lean) 证明任意有限集合 $S\subseteq[2^{4m},\infty)$ 的 $\sum_{x\in S}(\mu(x)-e(x))$ 有可和的尾界。
3. **只比较固定步数。** 对任意集合 $P$，只要 $x\in P$ 就有 $Tx\in P\cup Z$，且 $P$ 在高处、$Z$ 在下方。[StreamPush.push](../../External/StreamPush.lean) 将 $P$ 在一个高区间的权重与 $2000m$ 步后仍留在高处的权重、目标权重和误差相比较。对区间下端以下的同一部分权重做抵消。中途允许越过区间上端。[StreamRare.upper](../../External/StreamRare.lean) 用奇步偏差界处理仍留高处的例外。
4. **恢复普通计数。** 在前 $20m$ 步中按第 $m$ 次奇步的时钟分组。由 [StreamEntry.price](../../External/StreamEntry.lean) 和 SyracuseOccupation.bound，对同一落点合计所有这些时钟的原像数，归一化后至多为 $8r_m(y)/y$。再用混合估计换成 $\mu$，得到 [StreamTransfer.transfer](../../External/StreamTransfer.lean)。[StreamWindow.estimate](../../External/StreamWindow.lean) 处理任意整数起点区间和高度的取整。

## 仍待证明

[StreamGoal.criterion](../../External/StreamGoal.lean) 把下式等价归约到全体正整数收敛。

$$
\forall D\ge1,\ \forall L,\ \exists M\ge L,\ \exists H\in[n^{12},2^{\texttt{RapidCut.bottom}(n)}],\ \exists J\ge0,
\qquad D|K(M,H,J,D)|\le H .
$$

旧判据在基数前还乘随 $n$ 增长的 $F(n)$，且使用不同的权重窗口。当前结果只排除了稀疏集合承载正比例起点。若有正比例的落点长期未命中且各自承接约 $M/H$ 个起点，估计仍然相容。尚未证明这种重叠趋于零。

### 后续限时估计已完成

[TimedPush.telescope](../../External/TimedPush.lean) 已将每步递减剩余时间的估计形式化。[TimedTight.tight](../../External/TimedTight.lean) 允许按误差选择固定阈值，后续还得到了[全轨道最低值的首次到达时间](../floors/MINIMUM_CLOCK.md)。固定阈值为 31 时的未命中比例趋零仍待证明。
