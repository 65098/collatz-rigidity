# 限时命中率、增长模数与短区间方差

2026-12-28。[前一版方差判据](../counting/GRID_VARIANCE.md)按 Banthia 的限时计数设定参数。本次只使用工程内已锁定的 [Mazur 源码](../../External/README.md) 及本地证明。下述定理不需要 Banthia 的计数假设。改变了时限、命中目标和密度常数，未验证 Banthia 的显式分母。

## 一条无需外部数学假设的限时下界

记普通映射为 $C$，快捷映射为 $T$，即奇数步同时执行一次除二。记
$$
H(M)=\lfloor\log_2 M\rfloor+2,\qquad J(M)=\left\lfloor97H(M)/20\right\rfloor.
$$
对 $M>0$、$J\ge0$，令 $F_J(M)$ 数 $M\le x<2M$ 中在某个快捷步 $0\le j\le J$ 满足 $1\le T^j(x)<32$ 的起点。命中后必收敛，见 [TimedClock.safe](../../External/TimedClock.lean)。

[TimedMean.positive](../../External/TimedMean.lean) 已证明存在正整数 $c$ 和门槛 $L$，使每个 $M\ge L$ 都有
$$
 M\le c F_{J(M)}(M).
$$
常数固定，未进行数值优化。

1. [TimedDensity.positive](../../External/TimedDensity.lean) 使用 Mazur 发布源码中已有的单步成功种子、六阶混合估计和限时计数引理，逐项满足种子质量、参数和高度前提。结果是普通步在 $10.46\ln x$ 步内命中 1 的正整数具有正下密度。核心外部引理是 explicit_count_ten46_from_supplied_margin_and_reference_height。此处给出锁定版本中的 Lean 组合，不主张该密度结论为新发现。
2. [TimedShell.density](../../External/TimedShell.lean) 把初段的限时计数移至每个二倍区间。倍增增加一个普通步，而 $10.46\ln 2>1$。若 $X\le c_0 A(X)$，其中 $A$ 是初段计数，则 $A(2M)\le M/2^{c_0}+(c_0+1)S(M)$，$S$ 为二倍区间的普通步限时计数。因此可取 $c=c_0(c_0+1)$。
3. [TimedClock.track、compressed](../../External/TimedClock.lean) 利用恰好命中 1 时的普通步数 $t=i+O_i$，其中 $i$ 是快捷步数，$O_i$ 是其中的奇步数。由 $x<2M$ 得 $1000t\le7251H(M)$。若首次低于 32 在第 $j+1$ 步，则 [GuardClockWindow.lower](../../External/GuardClockWindow.lean) 给出 $5(j+5)\le8O_j+5H(M)$。结合 $j<i$ 及 $O_j\le O_i$ 即得所需时限。初始已低于 32 的情况直接处理。

## 分列计数

取 $M=ND$，将区间排成 $N$ 行、每行 $D$ 个连续整数。固定列 $v<D$ 的起点为 $D(N+i)+v$，$0\le i<N$，命中数记为 $C_v$。令 $R$ 达到合流定理的绝对门槛，$B\ge1$，满足
$$
 D\text{ 为正奇数},\quad D\le2^{R^2},\quad N\ge32\cdot2^{(B^2+50)R^2}.
$$
[TimedRows.upper、lower](../../External/TimedRows.lean) 对任意共同截止时刻 $J$ 证明
$$
 \left|\frac{C_v}N-\frac{F_J(M)}M\right|\le\frac{514}B.
$$
更强地，任意两列的命中状态在至多 $514N/B$ 行不同。用 [TimedShift](../../External/TimedShift.lean) 在早期时钟 $t=(B^2+50)R^2$ 比较两列。起点至少为 $32\cdot2^t$，在 $t$ 步内无法进入目标区间。若此时已经合流，两个限时测试结果必相同，早于 $t$ 的截止时刻也适用。

[TimedProgression.frequent](../../External/TimedProgression.lean) 因而给出固定 $b>0$ 和共同门槛。对 $B\ge514b$ 以及合格且充分大的 $R,N$，每列在 $J(M)$ 步内的命中率至少为 $1/b$。允许奇数模数随规模增长。反过来，若存在反例，[gap](../../External/TimedProgression.lean) 给出另一固定 $b'$，相应尺度下每列在任何时限的未命中率至少为 $1/b'$。两常数无需相同。

## 方差目标的限制

现在去掉奇数条件。令第 $i$ 行的限时命中数为 $f_i$，$p_i=f_i/D$，$p=F_J(M)/M$。只需 $D\le2^{R^2}$ 且 $M\ge32\cdot2^{(B^2+50)R^2}$。由 [TimedPairs.inject](../../External/TimedPairs.lean)，同一行的每个命中与未命中的配对，都能由较小起点和正间距唯一标记。两者在时刻 $t$ 尚未合流。再按间距使用合流估计，[TimedVariance.internal](../../External/TimedVariance.lean) 得到
$$
 B\sum_i f_i(D-f_i)\le514ND^2.
$$
[balance、bounds](../../External/TimedVariance.lean) 与方差分解结合，对所有共同截止时刻给出
$$
 0\le p(1-p)-\frac1N\sum_i(p_i-p)^2
   =\frac1N\sum_i p_i(1-p_i)\le \frac{514}{B}.
$$
Lean 用整数形式，行间平方差之和等于 $2M^2$ 倍的行间总体方差。列平均接近整体均值与行间方差接近最大可能值可以同时成立。

沿用旧尺度 $D=2^{r^2}$、$N\ge2^{51(Br)^2}$、$J=J(M)$。由 [TimedCriterion.equivalence](../../External/TimedCriterion.lean)，下面两条陈述等价。每条均要求对任意正整数 $A$ 和任意门槛 $L$，存在 $B\ge A$、$r,N\ge L$ 满足尺度限制及对应的不等式。

* 行间总体方差严格小于 $1/(2A)$。
* 限时未命中比例严格小于 $1/A$。

[TimedMean.sufficient](../../External/TimedMean.lean) 和 [TimedCriterion.sufficient](../../External/TimedCriterion.lean) 分别将两条陈述推出全体正整数收敛。后续的 [TimedReverse.proportion、variance](../../External/TimedReverse.lean) 已证明两条陈述均与全体正整数收敛等价。

[TimedExact.accurate](../../External/TimedExact.lean) 证明迟到的收敛轨道仅占 o(1) 的比例。还需要晚期未命中总数的独立上界。见[全轨道最低值与三种时钟](../floors/MINIMUM_CLOCK.md)。
