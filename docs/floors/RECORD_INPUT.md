# 首次接入的幂次尾界

2026-12-29。纸笔推导，待复核。受 [Plasma 记录点分解](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p05_non_reaching_orbits/sparse_values.tex#L2240-L2356) 和三号的多棵侧树（工作区笔记 Q3_RECORD_FOREST.md） 启发。下文只用工程内的混合与稀疏输入。

固定正奇 x，假设轨道无重复。令 $Y=\{y_i=S^ix\}$，$B_i$ 为首次进入 Y 时落在 $y_i$ 的正奇起点集（含 $y_i$），$m_i=\min B_i$ 互异。按 [UnitEntry.f](../../External/UnitEntry.lean) 记
$$
 f_{i,j}=\sum_{b\in B_i,\ S^jb=y_i}p_j(b)/b,\quad
 p_j(b)=\prod_{h<j}3S^hb/(3S^hb+1).
$$
由无重复，j 是首次进入时间。等式来自末步删主干父点，逐次用 UnitBudgetLayer.truncated 和 $\rho_n\le2^n$ 消去无限逆像展开的尾部。目标为
$$
\sum_{i:m_i\ge M}\sup_{j\ge0} f_{i,j}\ll M^{-\sigma}\qquad(\sigma>0).\tag{1}
$$

## 受限逆词

对长度 i 的有限正逆词集 A，仅要求所有 t 前缀指数和至少 $1.9t$，沿用[有限词表](../trees/UNIT_FINITE_CUT.md)记号，$k_i=\lfloor i/32\rfloor$。存在绝对常数使
$$
K_A\rho_{k_i}\le C,\qquad K_A\rho_0\le C'.\tag{2}
$$
长 i+1 的集合取长 i 的前缀集 U，由单层支配 $K_A\rho_{k_{i+1}}\le K_U\rho_q$，$q=1+k_{i+1}$。在 $i\ge32$ 时 $8q\le i$。U 中总指数不超过 $10i$ 的词按总指数分组，用 UnitWord.fixed 作用于 $|\rho_q-\rho_{k_i}|$ 再用 mean_diff，至多花费 $5(10i+1)\operatorname{err}(k_i)$。其余词用 UnitTail.moment 取 $t=3/2$，
$$
K_{\rm tail}\rho_q\le 3^i2^i(2/3)^{10i}\sum_w(3/4)^{\sum w}
\le [18(2/3)^{10}]^i\le 2^{-i}.
$$
两项均可和，从有限初始深度的 $2^{i+k_i}$ 上界递推即得。第二式先删最后一个指数，得到 $K_U\rho_1$。在 $k_i\ge1$ 时用 [UnitUniform.compare](../../External/UnitUniform.lean) 给 $\delta\rho_1\le\rho_{k_i}$，短词另付常数。不能直接用 $\rho_0$ 与 $\rho_{k_i}$ 比较，因为三倍数处失效。

## 每个切点只付一次

从 b 到 $y_i$，按正向奇步记 $e_h=\nu_2(3S^hb+1)$，$H_l=\sum_{h<l}e_h$。选 $0\le t\le j$ 中 $H_t-1.9t$ 首次取最大值的时刻，写 $z=S^tb$。于是

* 自 z 向起点的 t 步逆词满足 slow 0，因为 $H_t-H_{t-u}\ge1.9u$。
* 自 z 到首次进入 Y 的每段正向前缀满足 $H_{t+u}-H_t\le1.9u$。

令 Z 为符合第二条且最终进入 Y 的正奇数全体。给每个 i 任意选一个时钟 $j_i$。每个切点 z 的未来唯一，决定 i 和剩余奇步数 $r(z)$，进而唯一确定 $t=j_i-r(z)$。同一 z 的不同 b 对应不同的长度 t 逆词。由 $p_t(b)/b=3^t/(2^{H_t}z)$ 及 (2)，它们贡献总和至多 $C'/z$。剩余保留率至多 1。先对每项任取有限多个 b，再取上确界。由于 $z\in B_i$，
$$
\sum_{i:m_i\ge M}\sup_j f_{i,j}\le C'\sum_{z\in Z,\ z\ge M}1/z.\tag{3}
$$

## 切点计数

在 $[2^L,2^{L+1})$ 取 $h=\lfloor L/100\rfloor$。若从 z 到首次接入的快捷时间至少 h，令 q 为前 h 步奇输入数，则第 q 次奇返回不早于 h，故 $h\le1.9q$。由 [RecordLong.eleven](../../External/RecordLong.lean)，候选至多
$$
 2^L [(21/20)(10/11)^{10/19}]^h .
$$
中括号严格小于 1，可取 19 次方比较。若不足 h 步，终点属于 $Y\cap[1,2^{L+1+h})$。由工程的 .97 次幂低点计数，终点数 $\ll 2^{.97(L+1+h)}$。每个终点的不足 h 步快捷逆词总数至多 $2^h$，故短段候选 $\ll 2^{.9897 L}$。乘 $2^{-L}$ 后沿壳求和得 (1)。例如可取 $\sigma=1/100000$。

按 $F_i=\sup_j f_{i,j}$ 降序重排。任意 R 个位置中至少半数的 $m_i\ge R/2$，由 (1) 得
$$
 F^*_R\ll R^{-1-\sigma}.
$$
若能在任意大的 R 上，在 R 个不同位置分别找到 $f_{i,j_i}\ge c R^{-1-\tau}$ 且 $\tau<\sigma$，则排除此主干。该下界尚未证明。排序序号不能替换成主干位置下标，低祖先可能在极晚位置进入。

## 更强的指数及适用范围

三号的全段计数（工作区笔记 Q3_FORWARD_CUT.md） 只需目标集在 $[1,X]$ 有 $O(X^{.97})$ 个点，故同样适用于直接接入 Y 的切点。其后缀删除基于完整二进壳，不要求条件独立。对每对 $0\le i\le r<L$，$R_i/R_r=3^{J_r-J_i}/2^{r-i}$ 平均为 1。删去最大比值超过 $2^{.01L}$ 的起点要付 $O(L^22^{.99L})$。其余按终点高度分别计数，短段指数小于 .99，长段由奇步比例至少 10/19 得到。故纸笔可加强为 $\sigma=1/512$。此处不声称这个指数已编译。

[RecordBound.bound](../../External/RecordBound.lean) 已给出式 (2) 的第二项，第一项见同文件 deep。只要目标集稀疏且每条路径以首访停止，(3) 同样成立，允许目标本身有重复轨道；这时必须按首访定义质量，不能借用无重复版的末步公式。

## 可检验的有限近似

记 $I(M)$ 为所有 $b<M$ 的正奇起点中，最终到达主干者的首次进入下标集合。只保留这些下标的源项，按真实传播权重重建主干质量，有
$$
0\le v_j(y_i)-\!\!\sum_{l\in I(M),\ l\le i,\ i-l\le j}
p_{i-l}(y_l) f_{l,j-i+l}\ll M^{-\sigma}
$$
对所有 i,j 同时成立。因为被删项各有 $m_l\ge M$，传播权至多 1。该集合有限，但尚无有效的统一到达时限。若仅跑有限时钟，未决小起点的误差必须另计，不能将此式当作可判停算法。

对指定有限深度 j 可以消除这项疑问。记 $I_j(M)$ 为只让 $b<M$ 各跑至多 j 个奇步而已知的首次进入下标集合。对任意 $k\le j$，以 $I_j(M)$ 替换上式中的 $I(M)$，同时将被近似的深度换成 k，误差仍为 $O(M^{-\sigma})$。证明需回到 (3) 之前的切点分组。每个未列入的接入项所用时钟至多为 j；若其切点 $z<M$，从 z 自己出发在 j 步内已经到达 Y，矛盾。故所有漏项切点仍然至少为 M。若只观察前 i 个主干位置，则测试目标取 $Y_i=\{y_0,\ldots,y_i\}$ 即可，主干单射保证更晚位置不能回到这段。此有限证书无需确定小起点在时限以后是否到达。

## 全体终点的截顶质量可由有限条真实轨道逼近

同时允许周期和逃逸。令
$$
D_n(M)=\{S^r z:0<z<M,\ z\text{ 奇},\ 0\le r\le n\},\quad
J_n=\sum_{y\in I_n}\mathrm{cap}(v_n(y)),\quad \mathrm{cap}(t)=t\min(1,t).
$$
这里 $I_n$ 是第 n 个完整奇代表周期。对所有 n 和 $M\ge2$ 有
$$
0\le J_n-\sum_{y\in I_n\cap D_n(M)}\mathrm{cap}(v_n(y))
\ll (n+1)M^{-\sigma} .\tag{4}
$$
无需主干稀疏。对 $y\notin D_n(M)$ 的所有深度 n 真实路径，在累计偏差最大处切开。切点 $z\ge M$。分 $2^L\le z<2^{L+1}$。按余下奇步数 r 分组，固定 z,r 时逆前段长 $n-r$，故 (2) 给全部路径贡献至多 $C'/z$。周期点可能多次到达，故保留 r。

* 若余下快捷步数至少 $h=\lfloor L/100\rfloor$，候选切点在整壳只占 $O(2^{-\sigma L})$。给定 z,r 只到一个 y。长段贡献 $a_y$ 在所有未覆盖终点上的和为 $O((n+1)M^{-\sigma})$。
* 若余下快捷步数小于 h，固定 y 的所有 $(z,r)$ 对至多 $2^h$，因为一条长度小于 h 的快捷逆词唯一确定起点和奇步数。即使重访，不同步数也是不同的词。短段贡献 $b_y\ll M^{-.99}$ 逐点成立。
* 由 $\mathrm{cap}(a+b)\le 2a+b^2$ 和 $\sum_{y\in I_n}v_n(y)\le n+1$，求和得 (4)。

只保留 $O(M(n+1))$ 个位置，误差除以 $n+1$ 后只依赖 M。若用 $h=\lfloor L/2\rfloor$，长段指数可取 $1/1024$（用三号 10、9 权重），短段指数为 $1/2$。这里没有用到 (1)。固定 M 时仍须压住这批真轨道的线性贡献，小起点可以沿一条发散主干反复贡献。

### 直接用名单质量处理 (4)

任意有限正奇集合 $A\cap D_n(M)=\varnothing$ 满足更基本的
$$
\sum_{y\in A}v_n(y)\ll (n+1+|A|)M^{-\sigma}.\tag{5}
$$
长段如上，短段逐点乘 $|A|$。取 $A$ 为窗外最大的 n+1 项，或用分层求和，可以控制名单型判据。若由 (5) 单独推出 (4)，令 $a=CM^{-\sigma}$，取 $A=\{y\in I_n\setminus D_n(M):v_n(y)>2a\}$。此时 $a|A|\le\frac12\sum_A v_n$，从而 $\sum_A v_n\le2a(n+1)$，其余截顶和至多 $2a(n+1)$。

