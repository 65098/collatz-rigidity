# 初始调和质量的去向、根节点平均与两类缺口

2026-12-29。接续 [前驱树](../trees/TREE_RECOVERY.md)。纸笔推导，未形式化。使用前文的 $T,S,w,l,\rho_k,v_k,G,E,g,\mu,q$，偶点 $w=1,l=0$。$D=\ln(4/3),c=D/2$。所有关于 $x,y$ 的求和在未特别说明时只取正奇数。$d_f$ 表示在全部正整数上的自然均值。

## 1. 利用初值的非齐次恒等式

令
$$
B_k=\lim_{X\to\infty}\sum_{x\le X}\frac{\rho_k(x)-1}{x},\qquad
R_k=\sum_x\frac{\rho_k(x)}{x(3x+1)} .
$$
第一项按自然次序求和，分子在奇数上周期平均为零。第二项非负且绝对收敛。初值 $v_0(x)=1/x$ 给出 $B_0=0$。有
$$
\boxed{B_{k+1}-B_k=c-R_k,\qquad
\frac1N\sum_{k<N}R_k=c-\frac{B_N}N.}\tag{1}
$$
证明：对前文 (1) 求和到 $y\le X$，得到 $\sum_{Sx\le X}w(x)v_k(x)$。加减 $\sum_{x\le X}w(x)v_k(x)$，扣除项趋于 $R_k$。对固定 $a=v_2(3x+1)\ge1$，新旧上界分别为 $(2^aX-1)/3$ 和 $X$。这批 $x$ 占全部正整数的 $2^{-a-1}$，与模 $3^k$ 独立。边界差趋于 $2^{-a-1}\ln(2^a/3)$。固定 $k$ 时，对 $a\ge2$ 的尾部，用 $\rho_k\le3^k$、公差 $2^{a+1}$、最小正解 $\ge(2^a-1)/3$ 作调和和比较，界为 $O_k((1+a)2^{-a})$。故可求和，得到 $c$。

设 $Q=3^N$，一个奇数周期上分子部分和绝对值至多 $Q$。分部求和给出
$$
 B_N=\sum_{x<2Q}\frac{\rho_N(x)}x-\tfrac12N\ln3+O(1).
$$
因此排除正线性增长可仅研究单个周期上的有限倒数矩。

## 2. 长期保留与全部奇点的修正

定义
$$
P(b)=\prod_{i\ge0}w(T^ib),\qquad
f_y(b)=\sum_{i\ge0}\mathbf1_{T^ib=y}l(y)\prod_{r<i}w(T^rb).
$$
逐点有 $P+\sum_y f_y=1$，这里包括非收敛奇点。对任意奇点集 $A$，$f_A=\sum_{y\in A}f_y$，满足 $f_A(b)=l(b)\mathbf1_{b\in A}+w(b)f_A(Tb)$。由前文 (4) 的区间论证，
$$
c d_f=\mathcal F(f)=\sum_{b\ge1}q(b)f(b)+
\sum_{b\ge1}\mu(b)(f(b)-f(Tb))
$$
适用于 $P,f_A$，两和取全部正整数。$\sum_y|f_y(b)-f_y(Tb)|\le2l(b)$，故可交换求和，且 $d_{f_{y>J}}\to0$，其中下标表示所有高于 $J$ 的奇点。

更强地，有一范数收敛
$$
\boxed{\sum_y\left|\frac1N\sum_{k<N}l(y)v_k(y)-K(y)\right|\to0,
\qquad K(y)=c d_{f_y}.}\tag{2}
$$

**固定坐标。** 沿用前文第 3.2 节，需处理不收敛的 $y$。从奇起点 $b$ 若曾到 $y$，首次到 $y$ 与首次到全轨道最低点的奇步数之差有仅依赖 $y$ 的界。若最低点后到，在 $y$ 的后段首次达到其最低点即可；若最低点先到，它是 $[1,y]$ 内能到 $y$ 的有限多个点之一。若 $y$ 会重复，回路固定且每次经过 $y$ 再乘 $w(y)<1$。因此同一奇步时钟截断及两端尾估计适用，逐点极限为 $c d_{f_y}$。这里用 [MinDensity.joint](../../External/MinDensity.lean)，无需反例本身有任何增长速度。

**一致尾界。** 对 $k<N$，$y>e^{2N}$ 的修正和为 $O(3^N e^{-2N})$。对 $J<y\le e^{2N}$，将初始奇点截到 $b\le e^{12N}$。更高部分按前文逆路径估计，求和后至多
$$
 e^{-6N}\sum_y l(y)y^{-1/2}\sum_{k<N}(6/(\sqrt2-1))^k=o(1).
$$
保留部分对每个 $b$ 至多贡献 $f_{y>J}(b)/b$。除以 $N$ 后上极限至多 $6d_{f_{y>J}}$，由奇数列均值和分部求和得到。令 $J\to\infty$ 即证 (2)。于是对任意随 $N$ 改变的奇点集也可统一比较。

结合 (1) 得
$$
\boxed{\lim_N B_N/N=c d_P,\qquad
\lim_N N^{-1}\sum_{k<N}R_k=c(1-d_P).}\tag{3}
$$
特别地 $B_N$ 可以为负，但不可能持续负线性增长。

## 3. 根节点与正修正的统一下界

设 $J\ge1$，定义
$$
\epsilon_J=\sum_{b>J}q(b)_++\sum_{b>J}\mu(b)l(b)
\ll (\ln J)^{-5}\quad(J\to\infty).
$$
第一项由 [NetCharge.upper](../../External/NetCharge.lean) 与 [NetReserve](../../External/NetReserve.lean) 控制，第二项由二倍区间 $\mu$ 总质量有界为 $O(1/J)$。令 $a_J$ 表示在首次进入 $[1,J]$ **之前** 留下的比例，若永不入区则取全程留下比例。$a_J=0$ 在低区，外面 $a_J=l+w a_J\circ T$。所以 $c d_{a_J}\le\epsilon_J$，因为低区对泛函第二和的贡献非正。

令 $p_y$ 为到达奇点 $y$ 的自然下密度。取 $J\ge y$，
$$
m_{J,y}=\min_{1\le z\le J,\ z\to y}
 \prod_{i<\tau_y^=(z)}w(T^iz)>0
$$
其中 $\tau_y^=$ 为首次等于 $y$ 的时间。集合含 $y$，不要求判定区间内每一点，但有效计算最小值需要确认取值范围。到达 $y$ 者必先或同时进入低区，首次到 $y$ 前保留量至少为 $(1-a_J)m_{J,y}$。故
$$
\boxed{K(y)\ge l(y)m_{J,y}(cp_y-\epsilon_J)_+.}\tag{4}
$$
若 $y=1$，抵达后所有剩余质量都分给 1，故可去掉 $l(1)$，并且
$$
\boxed{4m_{J,1}(cg-\epsilon_J)_+
\le\lim_{N\to\infty}\frac1N\sum_{k<N}\rho_k(1)
=4K(1)\le4cg.}\tag{5}
$$
若整个 $[1,J]$ 已认证，还可直接用 $K(1)\ge m_{J,1}(c-\epsilon_J)_+$，因为从未进入者的 $a_J$ 不必等于 1，需另计未命中量。精确做法是改用 $a'_J$，在从未进入者上取 1。它满足同一递推和同一上界，故此强化成立。常数可能巨大，固定验证高度上不能假定右边正。

对 $3\nmid y$，外部 [predecessors_positive_lower_density](../../External/README.md) 给 $p_y>0$（普通步跳过的点为偶数）。先固定 $y$ 再选 $J$ 得 $K(y)>0$；对 $3\mid y$，$\rho_k(y)=0$ 对 $k\ge1$ 成立。因此下界对任意有限批非 3 倍奇点可以选用共同的 $J$。不存在对无限多个点统一的正数下界，因为 $\sum_y K(y)\le c$。

更直接的批量下界：若 $F$ 含 1，且 $[1,J]$ 中每点都能到 1，令 $u=\min_{z\le J}f_F(z)$，则 $\sum_{y\in F}K(y)\ge u(c-\epsilon_J)_+$。若把这些已认证路径上全部奇点都放进 $F$，有 $u=1$。缺口随 $J$ 消失，但固定验证高度不可任意放大。

## 4. 两类缺口与可检验的有限表达

$$
\boxed{c-W_\infty=\lim_N B_N/N+\sum_{y\in E\text{ 奇}}K(y).}\tag{6}
$$
两部分都非负。$P(b)>0$ 当且仅当轨道奇状态的倒数和有限（按访问次数）。若某条轨道有此性质，取其奇尾点 $y$ 且 $3\nmid y$，由 (4) 的保留估计 $d_P\ge P(y)m_{J,y}(p_y-\epsilon_J/c)>0$ 对充分大 $J$ 成立。因此 $B_N=o(N)$ 等价于所有轨道的奇状态倒数和发散。非平凡环上的 $P=0$，仍可能由第二项承载质量。若有任何反例，其奇尾点中有非 3 倍数，由 (4) 第二项严格正。因此仅消除第一项不够。

令 $F_N$ 为 $y\le N$ 且前 $N$ 个快捷步内到 1 的奇点，(2) 给出
$$
c-W_\infty=\lim_N\left[\frac{B_N}N+
\frac1N\sum_{k<N}\sum_{y\notin F_N}l(y)v_k(y)\right].
$$
$B_N$ 可用第一节的单周期表达替代，内和截至 $2\cdot3^N$ 的平均误差 $O(1/N)$，因为 $\rho_k\le3^k$。这不提供缺失的独立上界。式 (1) 中的常数固定了全部初始输入，式 (6) 尚未证明全部输入都会分配到收敛树。

[experiments/initial_retention_check.py](../../experiments/initial_retention_check.py) 以有理数区间独立核对深度 0 至 8 的 (1) 相邻差，余项按整周期部分和与正项积分估计。结果仅作有限一致性检查。
