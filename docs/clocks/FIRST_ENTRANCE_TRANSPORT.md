# 真实首次下降的联合分布与精确时间层

2026-12-29。接续[多轮余数选择](../counting/MULTIROUND_COLUMNS.md)和[净流量](../density/NET_DENSITY.md)。以下为纸笔推导，新增结论尚未形式化。用快捷映射 $T$，自然对数，$c=\frac12\ln(4/3)$。所有分布比较用一范数。时钟从零开始。

## 1. 结论

记 $\tau_H(x)=\inf\{j\ge0:T^jx\le H\}$，$L_H(x)$ 是首次落点，未命中记 $\bot$，并令 $L_H(\bot)=\bot$。$H$ 是正整数。取工程 [StreamEdge](../../External/StreamEdge.lean) 和 [NetCharge](../../External/NetCharge.lean) 的权重
$$
s(x)=2+\lfloor\log_2(x)/4\rfloor,\quad
\mu(x)=3^{s(x)}P_{s(x)}(x\bmod 3^{s(x)})/x,\qquad
q(y)=\sum_{Tx=y}\mu(x)-\mu(y).
$$
$P_j$ 为 Syracuse 概率向量。定义有限非负向量，$t\ge1$，
$$
A_{H,t}(z)=\sum_{H<x\le 2^tH}\mu(x)\mathbf1_{\tau_H(x)=t,\ T^t x=z},
\qquad A_{H,t}(\bot)=0.
$$
取 $X$ 在 $[M,2M)$ 均匀。存在首落极限概率 $p_H$，有
$$
\|\mathcal L(L_H(X))-p_H\|_1=o(1)\quad(M/H\to\infty),
\qquad
\|c p_H-A_{H,t}\|_1\ll (\log H)^{-5}+e^{-a t}
\quad(H\text{ 充分大},\ t\ge1) . \tag{1}
$$
$a>0$ 为绝对常数。第一条允许 $H$ 移动。第二条允许 $t$ 远大于 $\log H$。因此只需 $H,M/H,t\to\infty$，从归一化的 $A_{H,t}$ 取一个落点并沿其真实轨道走，就以 $o(1)$ 的总变差误差再现从 $H$ 开始的**所有较低门槛的联合首次落点**，包括失败标记和首落之后的相对时钟。第一段耗时的分布不在其中。

固定 $H$ 有更精确但质量可能不足的公式
$$
\lim_{t\to\infty} A_{H,t}=c\,p_H|_{[1,H]} . \tag{2}
$$
若 $[1,B]$ 全部收敛，则 $\lim_t\sum_z A_{B,t}(z)=c(1-d(E))$。对固定 $B$ 把左侧独立下界推到 $c$ 仍是开放步骤。此时直接归一化会丢失未命中质量。

## 2. 上穿与下穿的带符号恒等式

定义
$$
D_H=\sum_{x>H\ge Tx}\mu(x)\delta_{Tx},\qquad
U_H=\sum_{x\le H<Tx}\mu(x)\delta_{L_H(Tx)},\qquad
\lambda_H=D_H-U_H.
$$
$U_H$ 允许有 $\bot$ 坐标。小高度 $\lambda_H$ 可能含负坐标。对 $N\ge H$，直接按 $H<y\le N$ 的前驱展开得
$$
 (L_H)_*\lambda_N=\lambda_H+\sum_{H<y\le N}q(y)\delta_{L_H(y)}. \tag{3}
$$
确实每条边贡献的系数为 $\mathbf1_{H<Tx\le N}-\mathbf1_{H<x\le N}$，第二项用 $x>H$ 时 $L_H(x)=L_H(Tx)$。对低起点上穿必须从 $Tx$ 重启。由 [NetSum.absolute](../../External/NetSum.lean)，右侧收敛且尾误差至多 $Q(N)=\sum_{y>N}|q(y)|$，与 $H$ 无关。记右侧极限为 $c p_H$，下一节验证其概率意义。

## 3. 为什么净流量给出真正的均匀起点定律

任取一列 $M/H\to\infty$ 和随列变化的测试函数 $|g|\le1$，写 $f(x)=g(L_H(x))$。固定 $0<u<v$，在 $[uM,vM]$ 上有以下两点。

* 对固定偏移 $b\ge0$、$h\ge0$，沿固定奇公差等差列，$f(x)$ 与 $f(3^h x+b)$ 只有 $o(M)$ 次不一致。先固定步数 $r$，充分大时两臂前 $r$ 步都大于 $H$，因为每步至多减半。按 $2^r$ 项分块用 [FuseCount.count](../../External/FuseCount.lean) 与 [FuseLimit](../../External/FuseLimit.lean)，再令 $r\to\infty$。任意固定偶公差也可对两列同时剥去公差的二因子，见[上一节笔记](../counting/MULTIROUND_COLUMNS.md)第 1 节。具体地把两列写成 $2^j d i+b_i'$（每列偏置固定），走 $j$ 步后各为 $3^p d i+b''$，分别和 $d i$ 比较，取全局行号使 $d i\asymp M$。这里 $d$ 固定且奇。
* 因此在任何固定模数的各列上，$f$ 的区间平均渐近相等。对 $\mu$ 加权可先把 $s(x)$ 换为固定 $k$，按深度切成有界多个区间，由 [StreamMix.compare](../../External/StreamMix.lean) 误差 $O_{u,v}(k^{-6})$。固定 $k$ 后按模 $2\cdot3^k$ 分列并用分部求和或阶梯逼近 $1/x$，$3^kP_k$ 的周期平均为 1。再令 $k\to\infty$。故任一奇偶类上 $\sum\mu(x) f(x)=\frac12\sum f(x)/x+o(1)$，右边取全区间。

为说明极限与区间位置无关，抽子列使 $M^{-1}\sum_{1\le x\le uM} f(x)$ 在紧集上一致收敛到 Lipschitz 函数 $F(u)$（线性插值）。在远离零的固定区间，按 $2x+i,3x+i$ 分列。$f(2x)=f(x)$，$f(3x+i)$ 与 $f(x)$ 由第一点比较，$f(2x+1)$ 与 $f(2x)$ 用偶公差比较。让左端趋零即得 $F(2u)=2F(u),F(3u)=3F(u)$。由 $\log_2 3$ 无理及连续性，$F(u)=du$。所以本子列上均匀起点期望趋于 $d$，固定区间的调和和趋于 $d\ln(v/u)$。

取 $N=M$。下穿源是 $(M,2M]$ 上偶数，上穿源是 $((2M-1)/3,M]$ 上奇数。两者都大于 $H$（充分晚），故 (3) 左边在 $g$ 上的积分趋于 $d(\ln2-\ln(3/2))/2=cd$。端点权重 $O(M^{-1+\log_2(3)/4})$。于是每个抽出子列都有相同的比较误差极限零。取最坏符号函数即得 (1) 第一条。固定 $H$ 时这也证明 $p_H$ 非负且总质量 1。按二倍区间拆分初段也给自然密度版本。

## 4. 精确时间层只收一次误差

记 $U_H^{<t}$ 只保留 $\tau_H(Tx)<t$ 的上穿。对 $t\ge1$ 有
$$
 A_{H,t}=D_H-U_H^{<t}+\sum_{y>H,\ \tau_H(y)<t}q(y)\delta_{L_H(y)}. \tag{4}
$$
初值 $A_{H,1}=D_H$。从 $t$ 到 $t+1$，对 $\tau_H(y)=t$ 的点枚举前驱，质量由 $\mu(y)$ 换成 $\mu(y)+q(y)$，还要剔除 $x\le H$ 的前驱，正是新增的上穿扣除项。各时间层不相交。与 (3) 比较得到
$$
 c p_H-A_{H,t}=\sum_{y>H,\ \tau_H(y)\ge t}q(y)\delta_{L_H(y)}-(U_H-U_H^{<t}). \tag{5}
$$
只看有限落点，绝对可和与有限上穿集合直接给 (2)。看全部坐标时，
$$
 c p_H(\bot)=\sum_{y>H,\ \tau_H(y)=\infty}q(y)-U_H(\bot).
$$
这解释了为何不能把 (2) 自动升级成总质量 $c$。

下面给出 (5) 的一致误差。由 [NetCharge.upper](../../External/NetCharge.lean) 和 [StreamCost](../../External/StreamCost.lean)，$\sum_{y>H}q(y)_+\ll (\log H)^{-5}$。另一方面 $\sum_{y\le H}q(y)=\lambda_H(1)$，这里括号 1 表示测试常函数。按深度与奇偶分段，周期 $2\cdot3^{s(x)}=O(H^{\log_2(3)/4})$，每个整周期在指定奇偶类的权重分子之和恰为半周期长。分部求和得总净流 $c+O(H^{-1+\log_2(3)/4})$。故 $Q(H)=2\sum_{y>H}q(y)_+-\sum_{y>H}q(y)\ll(\log H)^{-5}$。

再取 $r=\min(t,\lfloor\frac12\log_2 H\rfloor)$。未扣除的上穿有 $T^r x>H$。若前 $r$ 步奇步数不超过 $0.55r$，则
$$
 T^r x\le 3^{0.55r}2^{-r}(H+2^r) < H
$$
对充分大 $r,H$ 成立。坏字比例至多 $e^{-r/200}$。按深度切段，用模 $2^r3^{s(x)}$ 的整周期补齐，每个二进余数内三进分子平均恰为 1，且周期 $O(H^{0.5+\log_2(3)/4})=o(H)$。于是上穿余项 $O(e^{-r/200})$，小 $r$ 放大常数即可。截在半对数时的幂次误差可并入 $(\log H)^{-5}$。这证明 (1)。

## 5. 多轮复用和固定验证区间的剩余目标

任意 $H\ge h_1\ge\dots\ge h_j\ge1$，恒有 $L_h(L_H(x))=L_h(x)$。故 $(L_h)_*p_H=p_h$，并且记录全部较低门槛的联合分布只是一次确定映射的推前，误差不按轮数累积。对反例标签可在 $\bot$ 处保留一个额外标签，或直接计入 $p_H(\bot)\ll(\log H)^{-5}$ 的误差。落点是实际正整数时，标签严格不变。以上没有假设在给定上一轮详细历史后奇偶字仍均匀。

取固定已验证 $B$，$t=\max(1,\lfloor\frac12\log_2 H\rfloor)$，$J=\lceil5\log_2 H\rceil$。有完全有限的判据
$$
 d(E)=\lim_{H\to\infty}\frac1c\sum_{z} A_{H,t}(z)\mathbf1_{\tau_B(z)>J}. \tag{6}
$$
说明时限替换。$A_{H,t}\le D_H+\sum_{y>H}|q(y)|\delta_{L_H(y)}$ 逐坐标成立。$D_H(z)=\mu(2z)$ 在 $H/2<z\le H$，对 $o(H)$ 个点的总质量为 $o(1)$，由固定深度截断再令深度增长可得。由 [TimedMinimum.exactMin](../../External/TimedMinimum.lean)，这个半区间内除 $o(H)$ 点外在 $J$ 前达到全轨道最低值（奇数端点差至多常数）。因此可把永不到达换成超时。用 (1) 和 $(L_B)_*p_H=p_B$ 即得 (6)。

固定 $B$ 仍缺少独立下界 $\liminf_t\sum_z A_{B,t}(z)\ge c$，等价地缺少 (6) 右侧趋零的上界。$A_{B,t}$ 可直接从 $D_B$ 沿全部高于 $B$ 的前驱迭代计算。若 $B=1$，唯一落点为 1，$A_{1,t}(1)$ 恰为首次到 1 的第 $t$ 层前驱总权重。总变差误差趋零允许精确传递已有质量，没有强制这棵树吸收全部质量。

## 6. 有限核对

[experiments/entrance_check.py](../../experiments/entrance_check.py) 用有理数分别按边、按首次时间枚举。280 个高度对共 17992 个坐标满足 (3) 及中间高度复合，56 组参数满足 (4)。例如 $H=4096$ 时 $\lambda_H$ 负部质量约 0.02672，说明需要区分净流与非负时间层。实验没有验证无限极限。
