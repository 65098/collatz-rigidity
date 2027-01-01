# 12 月底的公开稿件与本项目的证明接口

2026-12-29。核对了论文和公开工程说明，未在本机重建 Wang 的外部仓库。

## 最优逆向历史

[Wang 原稿式 (2) 和 (3)](https://hexagonmath.org/pdf/2612.09500v1) 的奇数加速映射 U 对应本项目 S。每条历史有
$$E_n(x)=\sum_{j<n}\log(1+1/(3S^jx)),\qquad \exp(-E_n(x))=p_n(x).$$
[HistoryEnergy](../../External/HistoryEnergy.lean) 证明了恒等式、次序反转和无重复高位路径的能量上界。固定终点的最优能量对应最小保留乘积。Wang 取最大值的增量，我们对合法来源的保留质量求和。

设 $S^{n+1}x=y$，$m_x=E_{n+1}(x)-V_n(y)$。去掉首步给 $V_n(y)\ge E_n(Sx)$，从而 $m_x\le\log(1+1/(3x))\le1/(3x)$。令 $s=\exp(-\mathrm{cost}(0)/3)>0$。[HistoryRecord.image](../../External/HistoryRecord.lean) 证明对有限正奇起点集 A，在上述比较条件及各路径输入不重复的条件下，
$$3s\sum_{x\in A}m_x\le\sum_{y\in S^{n+1}(A)}v_{n+1}(y).$$
右侧对终点去重。此式只给下界，未证明获胜记录能覆盖全部质量。原稿 §3.3 的单调修正量控制将来新增的标签，未给旧标签消失时刻。[HistoryCycle](../../External/HistoryCycle.lean) 证明周期每绕一圈累加固定正能量。无重复路径的能量界不能直接套到周期。[作者说明](https://raw.githubusercontent.com/wyakun/collatz-papers/main/optimal-histories/README.md) 报告 96 个模块和 161 项类型及定义检查。

## 分裂成本障碍与原子下界

[Long 定理 1.1、式 (2.1) 与 §9](https://hexagonmath.org/pdf/2612.09278v1) 的 W 是截至指定非周期终点的停止森林反链上确界。允许全部逆向深度仍可使 W 相比分裂成本任意小。构造在给定有限结构后选择大起点。二号的最小割（工作区笔记 Q2_非闭合表的最小终端容量.md） 是含初始区间的有限集出口容量下确界。方向、边权和停止规则不同。应保留同一起点及其未来返回约束。

单位原子下界 $\rho_n(y)\ge\eta>0$ 要求 $3\nmid y$。见 [Long 前篇附录 B](https://hexagonmath.org/pdf/2612.09277v1#page=11) 和[固定总除二次数版本](https://rstation.ai/problems/collatz/papers/10)。[PeriodFloor](../../External/PeriodFloor.lean) 将此列为假设。因 $2Tx=3x+1$ 是三进单位，当 x 为奇数且 $v_n(x)\ge b$、$b\le\eta$ 时，
$$v_{n+1}(Tx)\ge\frac{3xv_n(x)+\rho_{n+1}(3x+1)}{3x+1}\ge b.$$
除二不降低质量。于是对奇单位 x 和任意 $n\ge i$ 有 $v_n(S^ix)\ge\eta/x$。参见二号的有限模数推导（工作区笔记 Q2_六次边缘混合到统一单位下界.md）。关键待证步骤是对限制前缀总除二次数的逆向算子建立附录 (B.1) 的平均到逐点估计。

## 最后穿越

[Wang 原稿 §§1、5–6](https://hexagonmath.org/pdf/2612.10223v1) 约 63.09% 的比例针对缩放高度，要求缩放后的最小高度为零、终点高度为正等条件。[工程说明](https://raw.githubusercontent.com/wyakun/collatz-papers/main/last-crossings/README.md) 将有理数子空间定理和 Newton–Puiseux 列为相关结果的显式输入。§5 的固定起点 1/7 判据不依赖这两个输入。它检测截至当前的最低对数高度与当前高度之间是否严格夹着整数层，覆盖周期与逃逸。

三号的分析（工作区笔记 Q3_WANG_MASS.md） 说明，正质量传递可以发生在复杂度不断增加的长词上。多项式级高度的对数仅为 $O(\log N)$。不能自动套用正宽度的线性缩放结论。还需从净流关系提取有共同参数、次数与项数受控的多项式关系。

## 不依赖上述外稿的进展

[PeriodSources](../../External/PeriodSources.lean) 按奇部合并前驱，倒数权至多损失因子 2。结合 [Q1HitClock](../../External/Q1HitClock.lean) 首次命中时钟、[Q2ReadyMass](../../External/Q2ReadyMass.lean) 从已接入的前驱正下密度得到的调和质量和 [Q3TreeHit](../../External/Q3TreeHit.lean) 的有限树聚合，[PeriodMean.linear](../../External/PeriodMean.lean) 证明每个固定奇单位 x 都有 $b_x>0$，对所有充分大的 n，
$$\sum_{i<n}v_i(x)\ge b_x n.$$
没有推出逐时刻下界。

[PeriodPropagation.sum](../../External/PeriodPropagation.lean) 把时钟 i 的质量传到时钟 n 的 $S^{n-i}x$。若快捷轨道单射，这 n 个位置互异，$n\ge x$ 时全部在单周期内。[PeriodMeanHigh.moving](../../External/PeriodMeanHigh.lean) 证明在 $[N,2N]$ 内，除至多 $64\cdot 2^{\lfloor0.97H\rfloor}$ 个时钟，区间 $[2^H,Y)$ 内这批点仍有至少 $en$ 的质量，其中 $e>0$ 依赖 x，$eY\ge4\cdot2^n$。例如 $2^H\le N^{1.01}$ 时，例外数为 $O(N^{0.9797})$。

[PeriodDriftEscape.obstruction](../../External/PeriodDriftEscape.lean) 已证明存在任一无重复正轨道，就有 $c>0$ 使所有充分大 n 的累计净增益至少为 $cn$。沿无界子列证明其上界次线性即可排除逃逸。要推出全部收敛仍需独立排除非平凡周期。两项上界均未完成。
