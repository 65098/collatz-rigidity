# 移动高度上的首次落点权重上界

2026-12-28。沿用[两轮下降](../clocks/RAPID_DESCENT.md)的快捷映射和时限。对正整数 $M$，令
$$
 n=\lfloor\log_2 M\rfloor+2,\qquad J_0=\lfloor97n/20\rfloor,\qquad q=\lfloor n/400\rfloor.
$$
在 $M\le x<2M$ 中，记 $w_z$ 为在 $J_0-q$ 步内首次进入 $[1,H]$ 且落在 $z$ 的起点数，允许时间零。落点集合 $I_H=[\lceil H/2\rceil,H]\cap\mathbb N$。下文 $H$ 满足
$$
 n^{12}\le H\le 2^{b_0},\qquad b_0=1200+21(\lfloor\log_2 L\rfloor+1),
 \qquad L=\texttt{PortResidualMask.level}(n).
$$
[fits](../../External/LoadRate.lean) 证明这个区间非空。$n\ge2^{60}$ 时上端不超过 $M$。

## 任意子集统一上界

令 $g=2000b_0$，$a=12061+g$，$r=\lceil2000\sqrt{2n\ln L}\rceil+g$，$F(n)=(10r+50)(4a+1)$。
存在只依赖 $M$ 的例外集 $B_M$，满足 $|B_M|/M\to0$。当 $n\ge 2^{60}$，对上述所有 $H$ 和所有 $Z\subseteq I_H$ 同时有
$$
 \frac1M\sum_{z\in Z}w_z
 \le \frac{|B_M|}M+F(n)\frac{|Z|}{H}.
$$
其中 $F(n)=O(\sqrt n(\log n)^{3/2})$ 可从定义读出。Lean 使用下述较宽的显式整数估计。令 $k=\lfloor\lfloor\log_2 n\rfloor/34\rfloor+1$，则
$$
 F(n)k\le (210000000\cdot81000000)\,2^{17k}k^3.
$$
由此，当 $|Z|\,2^{17k}k^3\le H$，左端一致趋零。特别地，$H=n^{12}$ 时可以事后选取权重最大的 $n^{11}$ 个落点，所承接的起点比例仍趋零。更一般地，所有满足 $Hw_z\ge 2F(n)M$ 的落点总权重至多为 $2|B_M|$。这里没有给出每个落点的无例外逐点上界。

* [LoadPath.control](../../External/LoadPath.lean) 和 [LoadMask.negligible](../../External/LoadMask.lean) 给出共用例外集。第一次下降在一个中间高度命中，第二段到达 $H$ 前的长度至多 $g$。第一次进入 $[1,H]$ 保证第二段的乘性系数不超过 1，所以前段误差不被放大。
* [LoadFiber.point](../../External/LoadFiber.lean) 对例外集外的起点证明 $H\cdot\#\{x\text{ 首落到 }z\}\le F(n)M$。固定时间和落点时奇步数唯一，起点所在整数区间的长度可控。沿整段轨道估计奇步偏差，每个落点只需计算一次时间窗口的长度。
* [LoadSum.partition、fraction、tail](../../External/LoadSum.lean) 先整体扣除例外集，再按落点求和。将每个 $Hw_z$ 截为 $\min(Hw_z,F(n)M)$，任意子集的总损失至多 $H|B_M|$。[LoadRate.uniform、polynomial](../../External/LoadRate.lean) 给出一致极限。

## 剩余不等式

对任意 $D>0$、$J\ge0$，令 $A(M,H,J,D)$ 包含满足下列条件的 $z\in I_H$。

1. 从 $z$ 开始，在 $0$ 到 $q+J$ 步内没有进入 $[1,31]$。
2. $M\le D H w_z$ 且 $H w_z<2F(n)M$。

[LoadMiddle.split](../../External/LoadMiddle.lean) 分别控制权重小和权重大的两端。结合已接入的反例正密度结果，[LoadGoal.necessary](../../External/LoadGoal.lean) 证明若存在反例，则存在固定正整数 $D$，使所有充分大的 $M$、所有允许的 $H$ 和所有 $J$ 都满足
$$
 2M\le D\sum_{z\in A}w_z,\qquad H\le D F(n)|A|.
$$
[LoadGoal.criterion](../../External/LoadGoal.lean) 证明下述命题等价于全体正整数收敛。
$$
 \forall D\ge1,\ \forall N,\ \exists M\ge N,\ \exists H\in[n^{12},2^{b_0}],\ \exists J\ge0,
 \qquad D F(n)|A(M,H,J,D)|<H.
$$
这个严格上界仍待证明。当前估计允许约 $H/F(n)$ 个落点各承接约 $F(n)M/H$ 个起点，合计仍可达 $M$ 的量级。需要同时控制首次落点权重与落点后续未命中事件的重叠。上述结论不依赖 Banthia 的外部计数假设，也没有得到固定阈值的未命中比例趋零。
