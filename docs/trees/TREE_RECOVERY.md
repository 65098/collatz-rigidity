# 模 3 前驱与跨层质量的非负分解

2026-12-29。延续[首次下降](../clocks/FIRST_ENTRANCE_TRANSPORT.md)。本篇为纸笔推导，未做 Lean 形式化。$G$ 表示到达 1 的正整数，$g=d(G)$，$c=\ln(4/3)/2$，$D=2c$。$T$ 为快捷映射，$\tau$ 为首次到达 1 的时间。$\mu,q$ 沿用前文。对 $t\ge1$ 写 $W_t=\sum_{\tau(x)=t}\mu(x)$。

## 1. 原时钟上的正负项

$$
W_{t+1}-W_t=\sum_{\tau(y)=t}q(y)-\mathbf1_{t=1}\mu(1),\qquad
q(y)=\mu(2y)-\mu(y)+\mathbf1_{y\equiv2\ (3)}\mu((2y-1)/3).
$$
指示项为假时不求值。根的回边 $1\to2$ 只扣一次。因 [NetSum.absolute](../../External/NetSum.lean)，$W_t$ 总变差有限，望远镜求和给出
$$
W_\infty=\sum_{y\in G}q(y)=cg
$$
（$q(1)=\mu(2)-\mu(1)$，用 [ScaleLimit.density](../../External/ScaleLimit.lean)）。特别地，有限层高于 $c$ 不保证保住这部分质量。同一个负项也不能无条件承诺后来会全部恢复。若某层 $W_t>c$，从这一层开始的净变化必定严格为负。

## 2. 压缩连续偶前驱

对奇数 $x$ 写 $Sx=(3x+1)/2^{v_2(3x+1)}$，包括 $S1=1$。奇数 $y$ 的前驱 $x=(2^a y-1)/3$ 中，$a\ge1$。若 $y\equiv1\pmod3$ 取偶数 $a$，若 $y\equiv2$ 取奇数 $a$，若 $3\mid y$ 无前驱。令
$$
v_k(y)=\rho_k(y)/y,\quad \rho_k(y)=3^kP_k(y\bmod 3^k),\quad
w(x)=\frac{3x}{3x+1},\quad l(x)=1-w(x).
$$
注意 $v_0(y)=1/y$，$k$ 是三进深度，区别于 $\mu$ 中随高度变化的深度。由 [SyracuseBalance](../../External/SyracuseBalance.lean) 的平衡递推逐次展开偶支，得到
$$
\boxed{v_{k+1}(y)=\sum_{Sx=y} w(x)v_k(x).}\tag{1}
$$
确实每个合法 $a$ 的项是 $3\rho_k(x)/(2^ay)$，偶支余项受 $3^{k+1}/(2^a y)$ 控制。

令 $B_j$ 是首次经 $j$ 次 $S$ 到 1 的奇数，$B_0=\{1\}$，$V_{j,k}=\sum_{x\in B_j}v_k(x)$，$R_{j,k}=\sum_{x\in B_j}l(x)v_k(x)$。对固定 $j,k$ 有限，因为 $\rho_k\le3^k$ 且每逆一步的 $1/x$ 和至多为 $6/y$。由 (1)，
$$
V_{j+1,k}=V_{j,k+1}+R_{j+1,k}-\mathbf1_{j=0}\tfrac34v_k(1).
$$
沿对角线消去中间项，$n\ge1$ 时
$$
\boxed{V_{n,0}=\underbrace{v_n(1)-\tfrac34 v_{n-1}(1)}_{\ge0}
 +\sum_{j=1}^n R_{j,n-j}.}\tag{2}
$$
第一项仅计非自环的奇前驱。其余项都是 $+1$ 带来的正修正 $\rho_k(x)/(x(3x+1))$。这给出精确的正项公式，但 $V_{n,0}$ 与 $W_n$ 两个时钟不能逐项等同。

## 3. 把正项重新接到 $W_\infty$

对每个收敛奇数 $y$，定义
$$
K(y)=\lim_{N\to\infty}\frac1N\sum_{k=0}^{N-1}
\frac{\rho_k(y)}{y(3y+1)} .
$$
下面证明极限存在，且
$$
\boxed{W_\infty=\sum_{y\in G,\ y\text{ 奇}}K(y)
=\lim_{N\to\infty}\frac1N\sum_{n=1}^N V_{n,0}.}\tag{3}
$$
因此任意已认证收敛奇数有限集 $F$ 都给出下界 $W_\infty\ge\sum_{y\in F}K(y)$。这是渐近下界，不能把有限 $N$ 的样本均值直接当成证书。

### 3.1 位置分配及其密度

偶数上置 $l=0,w=1$。定义
$$
f_y(b)=\sum_{i\ge0}\mathbf1_{T^ib=y}l(y)\prod_{r<i}w(T^rb).
$$
这是把单位质量沿真实轨道逐步留下 $l$ 比例的确定分配。$f_y\in[0,1]$，且
$$
f_y(b)-f_y(Tb)=l(b)(\mathbf1_{b=y}-f_y(Tb)).
$$
右侧绝对值至多 $1/(3b)$。在 $G$ 上因重复访问 1，剩余质量趋零，在 $G$ 外从不到达收敛点。因此 $\sum_{y\in G\text{ 奇}} f_y=\mathbf1_G$ 逐点成立。

对任何有界 $f$ 满足 $|f(b)-f(Tb)|\ll1/b$，其自然均值 $d_f$ 存在，在奇数中均值相同，且有
$$
c d_f=\mathcal F(f):=\sum_b q(b)f(b)+\sum_b\mu(b)(f(b)-f(Tb)).\tag{4}
$$
证明沿用[首次下降第 3 节](../clocks/FIRST_ENTRANCE_TRANSPORT.md)的区间论证。固定步数 $r$ 的合流比较多付 $O(2^r/M)$，先让 $M\to\infty$，再让 $r\to\infty$。因此任意尺度抽出的区间计数极限都是线性的，奇偶列均值相同。截断 (4) 右边两和至 $b\le M$，按边展开，恰为下穿减上穿，测试值都是 $f(Tx)$。在边界上可换为 $f(x)$，误差 $O(1/M)$，因为边界带总权重有界。由三进截断和奇偶等分，子列极限为 $c$ 乘以区间均值。两级数绝对收敛，故子列均值唯一。这里 $\sum_b\mu(b)/b<\infty$ 也直接来自 $\rho_{s(b)}\ll b^{\log_2(3)/4}$。

特别地，$\sum_y\mathcal F(f_y)=cg$，交换求和合法，因为 $\sum_y |f_y(b)-f_y(Tb)|\le2l(b)$，且 $\sum_y f_y(b)\le1$。这是防止质量在求和换序时漏失的关键。

### 3.2 三进平均与自然均值的桥梁

迭代 (1)，$l(y)\sum_{k<N}v_k(y)$ 恰为所有奇起点 $b$ 按 $1/b$ 加权，在前 $N$ 个奇状态（含起点）分给 $y$ 的质量。令 $j(b)$ 为奇起点首次到 1 的奇步数。由 [MinDensity.joint](../../External/MinDensity.lean) 及 [MinDrift.close](../../External/MinDrift.lean)，在收敛起点中除自然密度零的集合外有
$$
Dj(b)=\ln b+o(\ln b).
$$
密度零集合在 $b\le e^{CN}$ 上的调和和为 $o(N)$，由分部求和。对固定 $0<\epsilon<D$：

* $b\le e^{(D-\epsilon)N}$ 的正常收敛点在 $N-\delta N$ 前已到 1，未分配的余量至多 $(3/4)^{\delta N-O(1)}$。
* $e^{(D+\epsilon)N}<b\le e^{CN}$ 的正常收敛点在前 $N$ 个奇状态不会到固定的 $y$，否则 $j(b)\le N+j(y)$。中间带的调和费用至多 $2\epsilon N+O(1)$。
* 更高处无需假设时钟。任一逆路径长度 $k\le N$，指数和 $A=\sum a_i$，有 $b\le2^A y$ 且 $1/b\le 6^k2^{-A}/y$。对 $b>e^{CN}$ 用 $2^{-A/2}\le\sqrt y e^{-CN/2}$，另半个指数因子按所有 $a_i\ge1$ 求和。总代价至多 $y^{-1/2} e^{-CN/2}\sum_{k\le N}(6/(\sqrt2-1))^k$，取 $C=10$ 足够。

故除以 $N$ 再令 $\epsilon\downarrow0$，得到 $K(y)=D d_{f_y}/2=\mathcal F(f_y)$。同样的截断对 $\sum_{n=1}^N V_{n,0}$ 计数 $1\le j(b)\le N$，高端用 $y=1$ 的逆路径界，得到极限 $Dg/2$。这证明 (3)。根项在 (2) 的均值为 $K(1)$，因为 $v_N(1)/N\to0$ 来自其 Cesàro 均值存在。

## 4. 有限低点无法独自恢复全部质量

令 $r(y)=K(y)/l(y)$，$h_y=f_y/l(y)$ 为到达 $y$ 的折权访问次数。对任一收敛奇数 $y$，有
$$
\boxed{r(y)=\sum_{Sx=y}w(x)r(x).}\tag{5}
$$
这里只对收敛奇数使用 (5)。证明不必在 (1) 直接交换 Cesàro 极限和无限前驱和。逐起点按上一个奇状态分组，
$$
h_y(b)=\mathbf1_{b\in\{2^a y:a\ge0\}}+\sum_{Sx=y}w(x)h_x(b).
$$
$h_y\le4$，因为只有 1 会重复出现且每次保留 $3/4$。将 (4) 右侧泛函作用于此式。第一项的泛函为零，其有限截断仅有边界上有限个二倍点及其直接前驱，质量趋零，且两级数绝对收敛。前驱求和也合法，因为
$$
\sum_{Sx=y} w(x)|h_x(b)-h_x(Tb)|\le
\mathbf1_{b\text{ 奇},\ Sb=y}+4l(b),
$$
右边乘 $\mu(b)$ 可和，前驱按 $a$ 指数增长。于是得 (5)。

已知 $g>0$（也可用工作区正下密度结论），故 (3) 给出某点 $K(y)>0$；沿 $S$ 正向用 (5) 得 $r(1)>0$。根的非自环输入为 $r(1)/4>0$，所以有一个非根奇前驱质量为正。继续用 (5)，每一代都有一个质量为正的点，彼此不同。故每个有限集 $F\subset G$ 都满足
$$
\sum_{y\in F,\ y\text{ 奇}}K(y)< W_\infty.
$$
这不排除用有限信息加统一尾项下界证明目标。另由 (5)，任何收敛的奇数倍 3 都有 $K(y)=0$。

## 5. 仍缺的绝对归一化

(5) 是齐次等式。若只保留非负性、模 3 分支、根自环和 (5)，把所有 $r$ 同乘任意 $0<\theta<1$ 仍满足这些条件，总质量却缩小。这是对局部条件推理能力的限制，并未构造实际反例。真正的 $r$ 还由 (1) 的初值 $v_0(y)=1/y$ 决定。一个不含未知标签的充分必要目标是
$$
\sup_{F\text{ 有限且各点有到 1 的轨道证书，均奇}}
\lim_{N\to\infty}\frac1N\sum_{k<N}\sum_{y\in F}
\frac{\rho_k(y)}{y(3y+1)}\ge c .
$$
各有限集给出的下界不会被其他正项抵消。这里仍缺对随精度扩大的一族 $F$ 的独立下界。

[experiments/tree_recovery_check.py](../../experiments/tree_recovery_check.py) 用有理数核对前 24 个快捷层差，另用模 $3^{k+1}$ 的周期对整条无限偶链求和，核对 250 个 (1) 的实例。$W_9\approx0.320570$，$W_{21}\approx0.110859$，有限波动不能确定极限。
