# 三进制单周期倒数矩的集中部分

2026-12-29。接续[初始质量](../clocks/INITIAL_RETENTION.md)和轨道分层计数（工作区笔记 AC_三进制权重与发散主干的有限深度判据.md）第 5 节。纸笔推导，未做 Lean 形式化。这里给出有限周期内的分解和等价判据，尚未排除发散。

## 1. 结论

沿用奇数映射 $S$、快捷映射 $T$、$v_N(y)=\rho_N(y)/y$，$D=\ln(4/3)$，$c=D/2$。令 $I_N$ 为 $[1,2\cdot3^N)$ 中的奇数，$V_N(A)=\sum_{y\in A\cap I_N}v_N(y)$。按 $v_N$ 从大到小取前 $m$ 项之和记 $L_N(m)$。用前文 (3) 记 $\beta=\lim_N B_N/N=c d_P\ge0$。定义
$$
C_N=I_N\cap\{S^j z:1\le z\le N,\ z\text{ 奇},\ 0\le j\le N\}.
$$
则
$$
\boxed{V_N(C_N)=\beta N+o(N),\qquad
V_N(I_N\setminus C_N)=\tfrac12(\ln3)N+o(N).}\tag{1}
$$
更一般地，对 $0\le\alpha\le\ln3$，$m_N\le3^N$，$\ln m_N/N\to\alpha$，有
$$
\boxed{\lim_N L_N(m_N)/N=\alpha/2+\beta}\tag{2}
$$
当 $\alpha=0$ 要求 $m_N/N\to\infty$。特别地 $L_N(N^2)=B_N+o(N)$。只判断零值还可缩到
$$
\boxed{B_N=o(N)\iff L_N(N)=o(N)\iff\text{无发散轨道}.}\tag{3}
$$
其中 (3) 不断言前 $N$ 项一定捕获所有超额质量。结论 (1) 和 (2) 的证明也可以先不用前文 (3)，直接以第 3 节的低起点计算确定系数。

## 2. 精确的逆递推和高起点的分布

由[前驱树](../trees/TREE_RECOVERY.md)式 (1) 和初值，有
$$
V_N(A)=\sum_{b\text{ 奇}}\frac{p_N(b)}b\mathbf1_{S^Nb\in A\cap I_N},\qquad
p_N(b)=\prod_{i<N}\frac{3S^ib}{3S^ib+1}.
$$
$b>e^{12N}$ 的贡献是 $o(1)$，因为逆路径指数和 $a$ 满足 $b\le2^a y$，$1/b\le6^N 2^{-a}/y$。拆出 $2^{-a/2}\le\sqrt y e^{-6N}$，余下对指数求和得 $e^{-6N}(6/(\sqrt2-1))^N\sum_{y\in I_N}y^{-1/2}=o(1)$。

记 $s=\ln b/N$。在 $D+\delta\le s\le12$ 的各二倍区间，任意固定 $\delta>0$，有如下两个性质，例外比例一致趋零。

1. $\ln(S^Nb)/N=s-D+o(1)$，$p_N(b)=1-o(1)$。
2. 若 $|A_N|\le\exp((\alpha+o(1))N)$，在 $s\ge D+\alpha+\delta$ 的部分，$S^Nb\in A_N$ 的比例趋零。允许集合事后选取。

**证明。** 以 $[M,2M)$ 为一壳，令 $s_0=\ln M/N$，选充分小的固定 $\eta>0$，$H=\lfloor\exp((s_0-D+\eta)N)\rfloor$。端壳可以将 $\delta$ 减半。由 [StreamLanding.full](../../External/StreamLanding.lean) 的[稀疏性推论](../counting/STREAM_BOUND.md)，除 $o(M)$ 点外到达 $[1,H]$，且可排除任意 $o(H)$ 个坏落点。首次落点 $z\in(H/2,H]$。

由 [MinDensity.joint](../../External/MinDensity.lean)，起点 $b$ 和首落点 $z$ 到各自全程最低值的奇步数分别为 $\ln b/D+o(N)$ 和 $\ln z/D+o(N)$。对后者应用首落稀疏性，因为 $[1,H]$ 内时钟例外仅有 $o(H)$ 个。两段最低点及其首次时刻相容，故落到 $z$ 前恰走了 $N-\eta N/D+o(N)$ 个奇步。以上一致性也可用任意反例壳序列验证，因 $M/H,H$ 均趋无穷。

从 $z$ 到第 $N$ 个奇步后的下一奇状态，至多再走 $r=\lceil 6\eta N/D\rceil$ 个快捷步，除去 $o(H)$ 个落点。事实上 $2^r=o(H)$，完整二进周期上前 $r$ 步奇偶词均匀，奇步数不足 $r/3$ 的比例指数小。余下所需奇步数小于 $r/3$，包括最后除尽 2 所需的等待。此段全程位于 $[H2^{-r-1},H2^r]$，此前一直高于 $H$。因此 $p_N=1-o(1)$，对数高度误差为 $O(\eta)+o(1)$。令 $\eta$ 任意小得性质 1。

每个指定终点在至多 $r$ 个快捷步内有小于 $2^{r+1}$ 个可能起点，因每点至多两个前驱。取 $6\eta\ln2/D<\delta/4$ 即有 $2^{r+1}|A_N|=o(H)$。再用一次首落稀疏性得性质 2。这一步没有对条件分布假设独立。

每壳例外调和质量 $o(1)$，总计 $o(N)$。奇起点在任意固定 $s$ 区间 $[u,v]$ 的调和质量为 $(v-u)N/2+O(1)$。于是 $s>D$ 向 $I_N$ 贡献 $(\ln3)N/2+o(N)$，向 $y\le e^{\alpha N}$ 贡献 $\alpha N/2+o(N)$（$0\le\alpha\le\ln3$），向任意大小不超过 $e^{(\alpha+o(1))N}$ 的集合贡献至多 $\alpha N/2+o(N)$。先避开各端点固定小邻域，最后让邻域宽趋零。

## 3. 低起点的全部超额质量

在 $s<D-\delta$，除调和质量 $o(N)$ 外，全轨道最低值至多 $N$，且在第 $N$ 个奇步前已经达到。前者由 [TimedTight.tendsto](../../External/TimedTight.lean) 或移动首落推论，后者由最低点时钟。可先丢掉 $s<\delta'$，再令 $\delta'\downarrow0$。最低点为奇数。因 $Sx+1\le3(x+1)/2$，余下终点至多 $(N+1)(3/2)^N$，充分大时必在 $I_N$，并且属于 $C_N$。对 $s$ 靠近 $D$ 的薄带用平凡调和界。

由前文单周期公式减去第 2 节高起点贡献，低起点总贡献为 $B_N+o(N)$。也可直接用 $p_N(b)\ge P(b)$ 得下界 $c d_P N-o(N)$。上界先将最低点限制到固定 $J$，由 [TimedTight.tight](../../External/TimedTight.lean) 选 $J$ 使舍弃的调和质量任意小倍于 $N$。在余下有限个最低点上，剩余至少 $\delta N/(2D)$ 个奇步，有限乘积一致逼近各自无限乘积，因而 $p_N(b)-P(b)=o(1)$。再用[初始质量](../clocks/INITIAL_RETENTION.md)中 $P$ 的奇数均值结论。这也独立说明两部分的分界。

$|C_N|\le\lceil N/2\rceil(N+1)$，高起点在该集合上的贡献仅 $o(N)$，得 (1)。将 $N$ 个低位候选起点替换成任意 $J_N\to\infty$、$\ln J_N=o(N)$ 也成立。由此对 $m_N/N\to\infty$ 且 $\alpha=0$，可取 $J_N=\lfloor m_N/(N+1)\rfloor$。若 $\alpha>0$，前 $m_N$ 项至少能容纳 $C_N$ 与 $y\le e^{(\alpha-\epsilon)N}$ 的并集。高低起点分别计费，不会重复；取 $\epsilon\downarrow0$。上界由第 2 节和低起点总量得到，证 (2)。

## 4. 为什么只需检查前 N 项

若 $B_N=o(N)$，第 2 节和 (1) 给 $L_N(N)=o(N)$。反过来，若 $\beta>0$，固定充分大的 $J$ 使第 3 节固定最低点截断保留至少 $\beta N/2$ 的低起点质量（充分大 $N$）。这部分至多占 $J(N+1)$ 个位置，分成至多 $2J$ 组即可得 $L_N(N)\ge\beta N/(4J)$。所以即便只证 $\liminf L_N(N)/N=0$ 也足够。

进一步，工作区分层计数（工作区笔记 AC_三进制权重与发散主干的有限深度判据.md）给出任一无重复快捷轨道在 $[2^r,2^{r+1})$ 内至多 $4\cdot2^{0.97r}$ 个点。理由是 $r$ 步内奇步不超过 $0.61r$ 的点有互异终点且终点至多 $3\cdot3^{0.61r}$，其余按二项尾计数。因此无重复轨道倒数和收敛，且 $P\ge\exp(-4/[3(1-2^{-0.03})])>0$。进入循环则 $P=0$。用 [ScaleLimit.density](../../External/ScaleLimit.lean) 作用于无界轨道集合，记其密度为 $d_{\rm div}$，则
$$
c\exp(-4/[3(1-2^{-0.03})])d_{\rm div}\le\beta\le c d_{\rm div}.
$$
由已接入的正前驱下密度，存在发散轨道即 $d_{\rm div}>0$（取不被 3 整除的奇尾点）。故得 (3)。本判据不排除非平凡周期。

## 5. 余下目标

只须独立建立 $\liminf_N L_N(N)/N=0$。以 $Q=3^N$ 表示，即对周期中任意 $N$ 个奇代表的 $Q P_N(y)/y$ 求和，要求沿同一子序列一致为 $o(N)$。已有高起点估计无法用于先抵达固定低区再外出的轨道。归一化总概率只给这些代表 $\sum P_N\le1$，不足以控制倒数权重。

[experiments/period_concentration_check.py](../../experiments/period_concentration_check.py) 用有理数检查 $1\le N\le8$ 的周期归一化、截断逆传播下界和有限集合排序比较。有限计算不验证渐近结论。
