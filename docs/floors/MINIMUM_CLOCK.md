# 全轨道最低值的首次到达时间与反例密度

本节中的“几乎所有”均指例外集合在 $1\le x<N$ 上的计数除以 $N$ 趋于零。全部结论由 Lean 从已接入的证明推出，未假设考拉兹猜想、反例集合有自然密度或独立随机模型。最后一步仍缺少对限时失败总数的无条件稀疏性估计。

## 一、时限以内能观察到什么

取快捷映射 $T$。偶数除以二，奇数取 $(3x+1)/2$。普通映射 $C$ 的奇数步只做 $3x+1$。定义
$$
 n_x=\lfloor\log_2 x\rfloor+2,\quad J(x)=\lfloor97 n_x/20\rfloor,
 \quad a(x)=\min_{i\ge0}T^i(x).
$$
正整数轨道总有一个达到的最小值，包括在不收敛假设下。

[TimedPrefix.minimum](../../External/TimedPrefix.lean) 证明
$$
 \#\{1\le x<N : \min_{0\le i\le J(x)}T^i(x)>a(x)\}=o(N).
$$
同一个例外集以外，所有高度阈值的“最终曾到达该高度以下”都能在这个窗口内判断。[TimedMinimum.exactMin](../../External/TimedMinimum.lean) 还给出 $[M,2M)$ 中统一使用 $J(M)$ 的版本。

**量词要点。** [TimedTight.tight](../../External/TimedTight.lean) 证明任给正整数 $c$，存在固定高度 $B_c>0$，对充分大的 $M$，在 $J(M)-\lfloor n_M/800\rfloor$ 步内始终高于 $B_c$ 的起点少于 $M/c$。高度依赖 $c$。固定为 31 或 1 时，尚未证明未命中比例趋零。对任意趋于无穷的高度函数，[TimedTight.tendsto](../../External/TimedTight.lean) 给出了同一时限下的未命中比例趋零。

## 二、三个时钟的联合估计

令 $j$ 是快捷轨道首次达到 $a(x)$ 的时间，$s$ 是此前执行的奇步数。普通轨道首次达到同一最低值的时刻恰为 $j+s$，见 [MinOrdinary.firstTime](../../External/MinOrdinary.lean)。记
$$
 D=\ln(4/3),\qquad R(x)=\sqrt{n_x(\lfloor\log_2 n_x\rfloor+1)}.
$$
[MinDensity.joint](../../External/MinDensity.lean) 与 [MinStats.clocks](../../External/MinStats.lean) 证明对几乎所有正整数，三条界同时成立。
$$
\begin{aligned}
 |Dj-2\ln x|&\le50000R(x),\\
 |Ds-\ln x|&\le25000R(x),\\
 |D(j+s)-3\ln x|&\le75000R(x).
\end{aligned}
$$
误差阶为 $O(\sqrt{\ln x\,\ln\ln x})$。常数较大，结论关注渐近尺度。利用 [MinThreshold.margin](../../External/MinThreshold.lean) 对 $\ln(4/3)$ 的有理下界及 [window](../../External/MinThreshold.lean)，还得到几乎处处成立的联合上限
$$
 j\le6.95212\ln x,\qquad s\le3.47606\ln x,\qquad j+s\le10.42818\ln x .
$$
这些是到达全轨道最低值的时钟。只有在轨道收敛时才是首次到达 1 的时钟。$s$ 直接用快捷轨道的奇步数定义，未另外接入其他仓库的加速映射定义。

## 三、限时失败与真实反例

对 $1\le x<N$，若存在同时满足上述三个时间上限的 $j,s$，其中 $s$ 是前 $j$ 步的实际奇步数，且 $T^j(x)=C^{j+s}(x)=1$，则记为通过。记失败数为 $F(N)$，真实反例数为 $E(N)$。由 [MinDensity.failureCount、residual](../../External/MinDensity.lean)，
$$
 F(N)=E(N)+\#\{1\le x<N : x\text{ 收敛且未通过}\},
 \qquad \frac{F(N)-E(N)}N\to0.
$$
这不要求 $E(N)/N$ 有极限。两种计数有相同的上密度和下密度。由 [MinDensity.equivalent](../../External/MinDensity.lean) 和已接入的反例正下密度定理，$F(N)/N\to0$ 等价于全体正整数收敛。

原先在 $[M,2M)$ 中测试是否在 $J(M)$ 以内进入 $[1,31]$ 的判据也有同样的误差结论，对任意更晚的截止时间一致成立，见 [TimedExact.accurate](../../External/TimedExact.lean)。[TimedReverse.variance](../../External/TimedReverse.lean) 补齐了[限时方差判据](../density/TIMED_DENSITY.md)的反向证明。

## 四、如何消除迟到轨道的影响

1. 令 $P_j(x)$ 表示前 $j$ 步（含时间零）都高于 $B$。用上一轮[三进权重](../counting/STREAM_BOUND.md) $\mu$，令 $V_j(L)=\sum_{x<L,\ P_j(x)}\mu(x)$。每步将剩余时间减一。[TimedPush.telescope](../../External/TimedPush.lean) 对 $2^{4m}\le B$ 和 $L\le N$ 证明
   $$
   V_{rt}(L)+r\big(V_{rt}(N)-V_{rt}(L)\big)
   \le V_0(L)+r\left(t\,\texttt{StreamCost.tail}(m)
   +\sum_{x<N,\ T^t(x)\ge L}\mu(x)\right).
   $$
   取 $t=2000m$、$L=2^{d-20m}$、$N=2^{d+20m+1}$、$r=Rd$。[TimedStock.slice](../../External/TimedStock.lean) 利用逐壳上界把 $V_0(L)/r$ 压至常数除以 $R$。
2. [TimedSlice.choose](../../External/TimedSlice.lean) 恢复普通计数。取 $n=n_M$、$d=12(\lfloor\log_2 n\rfloor+1)$、$H=2^{d+1}-1$。此时 $[2^d,2^{d+1})$ 正好是落点区间，所需附加步数至多 $\lfloor n/800\rfloor$。[TimedFloor.sparse](../../External/TimedFloor.lean) 和 [StreamScale.small](../../External/StreamScale.lean) 将落点处的稀疏性传回 $[M,2M)$。
3. 每个 $y\le B$ 的整条轨道都有达到最低值的有限时间。对有限多个 $y$ 取上界，余下的 $\lfloor n/800\rfloor$ 步最终足够。这给出 [TimedMinimum.small](../../External/TimedMinimum.lean)，没有假设这些小整数会到达 1，也没有产生一个判定单个轨道未来最低值的算法。
4. 再将上一步用在落点区间本身。除去承接异常落点的稀少起点，初次落地后只需 $J(2^d)=O(\log n)$ 步就能达到全局最低值。[MinArrival.negligible](../../External/MinArrival.lean) 还扣除了下降过慢和仿射误差过大的起点。在首次落地时间 $i$ 有
   $$
   0\le \ln x+O_i(x)\ln3-i\ln2\le d+1.
   $$
   [MinDrift.estimates、extend](../../External/MinDrift.lean) 联合此前的奇步偏差估计，在这段附加时间后得到三个时钟的误差界。[TimedPrefix.lift](../../External/TimedPrefix.lean) 把每个充分大二倍区间上的估计提升到所有初段。

## 五、仍需证明的部分

上述估计限制达到最低值的时间。最低值等于 1 的频率是否趋于 1 仍未证明。即使一条反例很快达到它自己的最低值，三个时钟也可同时满足所有估计。后续需要控制最低值大于 1 的起点比例，或通过其他独立上界否定其正下密度。
