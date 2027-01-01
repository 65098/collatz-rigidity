# 有向穿越、低位损耗与双侧定位

2026-12-29。接[公开研究对照](../overview/PUBLIC_TRANSFER.md)。除明确注明的弱尾条件外，以下有限结果均使用本地 Lean 证明。时刻 n 以奇步计，图中的 T 是快捷映射。

## 选择时刻

令 $R_j=\sum_{x\in I_j}v_j(x)/(3x+1)$。由 [PeriodWindow.budget](../../External/PeriodWindow.lean)，
$\sum_{j<M} R_j\le M+1$。令 $G_N=\{N\le n\le 2N:R_n\le4\}$，则 $2|G_N|\ge N+1$。
在同一时刻 $n\in G_N$，同时对任意自然数 L 有
$$\sum_{x\in I_n,\ x\le L}v_n(x)\le(3L+1)R_n\le12L+4.$$
因此对 $L=o(n)$ 的整个低区有次线性界，无需先选目标集合。不能将这一步换成全时刻的一致界。

## 有向恒等式

固定 $F(t)=t\min(t,1)$ 和任意有限位置集 S。记 $M_j(S)$ 为 $I_j\cap S$ 上的 F 总量，$D_j(S)$ 为落在 S 的合流增益减去从 S 出发的折损，$E_j(S)$ 为外半区 $(3^j,2\cdot3^j]\cap S$ 的 F 总量。记 $\Phi_j(S)$ 为出界减入界，仅计入实际参与本层递推的边。奇边按 $F(v_j(x)-v_j(x)/(3x+1))$ 收费，偶边按 $F(v_{j+1}(2y))$ 收费。

[Q2NetFlux](../../External/Q2NetFlux.lean) 允许任意满足 $F(0)=0$ 的函数及任意位置权重。[PeriodFlux](../../External/PeriodFlux.lean) 将其用于上述 F，并证明
$$\sum_{j<n}(D_j(S)-\Phi_j(S))=M_n(S)-M_0(S)-\sum_{j<n} E_{j+1}(S).$$
由 $M_0(S)\le1$ 和总外缘费用至多 2，[PeriodCut](../../External/PeriodCut.lean) 得到对任意 $S\subset[0,L]$ 和 $n\in G_N$，
$$-3\le\sum_{j<n}(D_j(S)-\Phi_j(S))\le12L+4.$$
下界对所有时刻成立。S 可在选定 n 后确定，但同一求和内 S 固定。若 $T(S)\subseteq S$，则 $\Phi_j(S)\le0$，[PeriodClosed](../../External/PeriodClosed.lean) 无条件给出 $\sum_{j<n}D_j(S)\le12L+4$。这允许负的一次项，不能据此说局部有向和的绝对值次线性。

[Q2OpenTerminal](../../External/Q2OpenTerminal.lean) 分离入边与出边。若各出边传递量至多 t，单层出界费用至多为出口数乘 F(t)。[Q2SignedVisits](../../External/Q2SignedVisits.lean) 给出单源沿路净穿越界，[Q2QuietCut](../../External/Q2QuietCut.lean) 控制自适应位置选择的时间差。[Q1PortBudget](../../External/Q1PortBudget.lean) 另证有限图内部消去与折损权变换。

## 若线性质量仍存在

设 $e>0$，$n\in G_N$，$A\subset I_n$，$|A|\le n$，$\sum_A v_n\ge en$。取 $16(3L+1)\le en$。

* [PeriodBand.locate](../../External/PeriodBand.lean) 仅用 $\rho_n\le2^n$，若 $eY\ge4\cdot2^n$，则 $L<y<Y$ 的 A 中质量至少为 $en/2$。
* [PeriodWindow.annulus](../../External/PeriodWindow.lean) 若另有 [PeriodTransfer.weak](../../External/PeriodTransfer.lean) 且 $64C3^n<e^2nY^2$，则同一区间内的质量严格大于 $en/4$。这里 C 需跨层统一才能作渐近比较。

前者无条件成立。两种估计都留下从线性到指数级高度的区间，尚不能排除移动的重质量。

## 有限出界截面

给定有限低区 S，令 $J_n$ 为其中随后 n 步均不再进入 S 的点。[Q3LastVisit](../../External/Q3LastVisit.lean) 证明每条路径前 n 拍至多访问一次 $J_n$。对任意固定偏移 j，满足 $n\ge j,T^{n-j}x\in J_n$ 的不同时钟至多 $|S|$ 个，包括周期路径。[PeriodLastExit.error](../../External/PeriodLastExit.lean) 因此将有限来源的累计绝对误差控制在 $|S|\sum_x|a_x|$，允许每个来源的偏移不同。该式要求系数不随时钟变化。

[Q3BlockPick](../../External/Q3BlockPick.lean) 可在 $G_N$ 中选择使给定非负误差不超过整段平均两倍的时刻。参见三号纸笔推导（工作区笔记 Q3_LAST_EXIT.md）。固定偏移的计数不涵盖每个时刻重新选择偏移的主项。

下一步需要独立压低未闭合出口的净传递，或排除上述中间区间的线性集中。全局有向和次线性、无发散轨道和无非平凡周期仍未证明。
