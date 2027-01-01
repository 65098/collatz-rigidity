# 同一截止时间内的两轮下降与首次落点权重

2026-12-28。沿用[限时命中率](../density/TIMED_DENSITY.md)中的快捷映射 $T$。对正整数 $M$，定义
$$
n=\lfloor\log_2 M\rfloor+2,\qquad J=\lfloor97n/20\rfloor,\qquad q=\lfloor n/400\rfloor.
$$
$[M,2M)$ 始终取整数起点，轨道包括时间零。

## 无条件结果

令 $S_M$ 是所有在 $J-q$ 步内未进入 $[1,n^{12}]$ 的起点。[RapidLimit.small](../../External/RapidLimit.lean) 证明
$$
 \lim_{M\to\infty}\frac{|S_M|}{M}=0.
$$
这里还剩 $q$ 步可以继续测试能否进入 $[1,31]$。第一段时间为 $4.8475n+O(1)$ 个快捷步。终点阈值随 $M$ 增大。该极限没有给出固定阈值 31 的未命中比例趋零。

[RapidShort.bound](../../External/RapidShort.lean) 给出有限上界。取 $k=\lfloor\lfloor\log_2 n\rfloor/34\rfloor+1$，在 $n\ge2^{60}$、$k\ge90$ 时有
$$
 \frac{|S_M|}{M}\le \frac{4}{(n+1)^4}
 +\frac{96490\cdot3\cdot10^6 k\cdot16(20000000k)^5}{2^k}.
$$
所有估计均使用整数计数或实数不等式。门槛和常数很大，有限公式在较小尺度上可能超过 1。Lean 直接证明了右侧趋零，没有以有限采样推断极限。

## 证明中的两次计数

1. [RapidCut](../../External/RapidCut.lean) 和 [RapidPath](../../External/RapidPath.lean) 使用原有的 [blocked](../../External/PortResidualMask.lean) 例外集。取 $v=\lfloor\log_2(\mathrm{level}(n))\rfloor+1$，$B=1200+21v$。从高度 $2^b$ 开始，若 $b\ge5000000v$，用 $b$ 步可将指数降到 $\lfloor0.7933b\rfloor$。在 $B\le b<5000000v$ 的范围内，指数降到 $\lfloor0.999b\rfloor$。用 $484b+100000\min(b,5000000v)$ 支付每步 100 的费用，得到在 $4.845n$ 步内到达 $2^B$ 以下。这里 $v\le9\lfloor\log_2n\rfloor+50$。
2. 取所有 $B\le b\le 2B$ 的首次落点。[RapidClock](../../External/RapidClock.lean) 对各段的奇步偏差求几何和，给出 $|2O_t-t|\le E=\lceil2000\sqrt{2n\log(\mathrm{level}(n))}\rceil$。[RapidFiber](../../External/RapidFiber.lean) 由此把同一落点的首次到达时间限制在至多 $10E+50$ 种。[RapidBudget](../../External/RapidBudget.lean) 利用进入 $2^{3B}$ 前后的分段计费，保证每个保留起点在至少一半的高度上费用不超过 12061。在这些高度，每个固定落点与时间承接的起点数至多为 $48245M/2^b$。
3. [RapidLocal](../../External/RapidLocal.lean) 在较小落点上重新应用偏差估计。取 $r=2^{2k}$，在高度 $2^b$ 上，第二轮失败的整数占比至多为 $16(1000b+1)^5/\mathrm{level}(r)$。其余整数在 $1000b$ 步内降至 $2^{1200+21v(r)}$ 以下。[RapidScale](../../External/RapidScale.lean) 验证该高度至多为 $n^{12}$，且 $400000b\le n$。这正好允许在第一轮之后再花至多 $n/400$ 步。
4. 最关键的放缩是 $\mathrm{level}(r)\ge 2^{18k}$，同时 $10E+50\le 3\cdot10^6 k\,2^{17k}$。两轮合并后还留下因子 $2^{-k}$，足以抵消其余关于 $k$ 的六次多项式。第二轮失败比例向起点转移时，已支付同一落点承接多个起点的费用。

[RapidEstimate.original](../../External/RapidEstimate.lean) 另给出上一轮限时未命中率的直接上界。将各层实际可达且在余下的 $\lfloor n/200\rfloor$ 步内未进入 $[1,31]$ 的首次落点去重，按 $2^b$ 归一化，再对上述 $B+1$ 层取均值 $U$。此处采用 [sites](../../External/RapidSites.lean) 的筛选条件。上界是 $4/(n+1)^4+96490(10E+50)U$。将截止时间延长任意 $L$ 时，落点的测试时间也增加 $L$。

## 剩下的加权上界

令 $n^{12}\le H\le M$，$z\in[\lceil H/2\rceil,H]$。定义 $w_{M,H}(z)$ 为在 $J-q$ 步以内首次进入 $[1,H]$ 且落在 $z$ 的起点数。每个起点仅贡献一次。[RapidWeights.mass](../../External/RapidWeights.lean) 证明
$$
 M-|S_M|\le\sum_z w_{M,H}(z)\le M.
$$
给定额外时间 $L\ge0$，取 $W(M,H,L)$ 为满足 $T^i(z)>31$ 对每个 $0\le i\le q+L$ 成立的 $z$ 的权重之和。若原起点在 $J+L$ 步内还未进入 $[1,31]$，则它属于 $S_M$ 或贡献上述权重，见 [RapidWeights.bound](../../External/RapidWeights.lean)。

[RapidGoal.necessary](../../External/RapidGoal.lean) 证明若存在反例，就存在正整数 $c$，使每个充分大的 $M$、每个允许的 $H$、每个额外时间 $L$ 都满足 $M\le cW(M,H,L)$。[RapidGoal.criterion](../../External/RapidGoal.lean) 还证明，全体正整数收敛等价于
$$
 \forall c>0,\ \forall M_0,\ \exists M\ge M_0,\ \exists L,\qquad
 cW(M,n^{12},L)<M.
$$

这个目标仍然开放。即使未认证的小整数很少，也可能承接大量首次落点权重。若只估计小整数的个数，就还需证明这些权重不会过度集中。新结果把需要继续追踪的轨道起点限制在关于原始位数的十二次多项式范围内，没有给出它们的收敛保证，也没有证明固定时限下的全局收敛密度为 1。
