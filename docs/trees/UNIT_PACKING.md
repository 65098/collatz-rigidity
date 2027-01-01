# 从单位下界到任意时差的首次接入预算

2026-12-29。纸笔推导，使用[统一下界](UNIT_FINITE_CUT.md)作为前提。以下只需要有限深度的逆算子等式、三号的首次接入预算 (4)（工作区笔记 Q3_ENTROPY_TRANSFER.md） 和无重复轨道保留率。没有使用无限深度质量存在性。

## 一次损失覆盖所有时差

设 $p_n(y)=\rho_n(y)$，$v_n(y)=p_n(y)/y$，并假定非三倍数上 $p_n\ge\eta>0$。令 $\delta=\eta/2$。则对任意 $k\ge1,r\ge0$ 和正整数 y，
$$
p_{k+r}(y)\ge\delta p_k(y),\qquad v_{k+r}(y)\ge\delta v_k(y). \tag{1}
$$
由 [PeriodAtom](../../External/PeriodAtom.lean) 一层上界 $p_1\le2$。在三倍数上 $2p_1(y)=p_1(2y)=p_1(y)$，末步用模 3 周期。因此 $p_{1+r}\ge\delta p_1$。对两边同时作用 $k-1$ 次正逆算子即可。每次保序可由 [UnitBudgetLayer.truncated](../../External/UnitBudgetLayer.lean) 直接推出，截断尾至多 $2^{n+1-L}$，先固定深度再令 L 增大。甚至可取两表比较差的最小值 m，因有共同有限周期必取到。上一层差非负时，下一层差由单步平衡满足 $2m\ge m$，故 $m\ge0$。

特别地，任意有限位置集 E、$N\ge1$、$F(t)=t\min(1,t)$ 满足
$$
\delta^2\sum_{y\in E}F\big(\max_{1\le k\le N} v_k(y)\big)
\le \sum_{y\in E}F(v_N(y)).
$$
这里每个位置可以独立选时钟。$k=0$ 必须单列，三倍数上 $v_0>0$ 而 $v_1=0$。

## 主干首次接入的全时钟峰值

令 $y_i=S^ix$ 为正奇无重复主干，$s=$ [PeriodPropagation.saved](../../External/PeriodPropagation.lean)。按三号记号设 $f_{0,j}=v_j(x)$，$f_{i,0}=1/y_i$，对 $i,j\ge1$ 有
$$
f_{i,j}=\sum_{Sz=y_i,\ z\ne y_{i-1}} w(z)v_{j-1}(z),\qquad w(z)=3z/(3z+1),
$$
求和只取正奇数。由于始终删掉同一个父点，(1) 给出 $f_{i,j+r}\ge\delta f_{i,j}$ 对所有 $j\ge2$ 成立。不能直接对两个下界作减法。

任选有限指标集 I，逐点挑 $j_i\ge2$，取 $J=\max_i j_i$。对所有足够大的 M，$y_i<2^M$，由三号 (4)
$$
(M-J+1)\delta\sum_{i\in I} f_{i,j_i}
\le\sum_{i\in I}\sum_{j=J}^M f_{i,j}\le (M+1)/s .
$$
先令 M 增大，再逐点取上确界并扩大有限集，得到
$$
\boxed{\sum_{i\ge0}\sup_{j\ge2} f_{i,j}\le 1/(s\delta).} \tag{2}
$$
深度 0、1 至多另付 $3\sum_i1/y_i$，由无重复轨道稀疏估计有限。因而任意互异的接入点列，即便各自选择不同的最佳深度，尾部总输入也趋零。

## 所有整数时差的一致极限

令 $V_i(a)=v_{i+a}(y_i)$，负深度置零，$a\in\mathbb Z$。令 $P_i=\prod_{h<i}w(y_h)\in[s,1]$。则
$$
V_i(a)/P_i - V_{i-1}(a)/P_{i-1}= f_{i,i+a}/P_i \quad (i\ge1),
$$
右侧负深度亦置零。由 (2)，归一化剖面逐坐标递增，且其增量的上确界范数可和。故 $V_i$ 在全体整数时差上一致收敛，极限在负无穷端趋零。若 x 为三进单位，则任意 $a\ge0$ 的极限至少为 $s\eta/x$。这个推导没有给出正无穷端的消失。

## 可检验的反证目标

任意不交接入点块 $I_b$，只要能独立为各点找到一个深度，使各块所得新增量下界的级数发散，就与 (2) 冲突。甚至可让块平均下界趋零，只需乘以块长后不可和。仅使用 $1/y_i$ 仍然可和。累计主干质量不能充当新增量，必须删掉主干父点。目前尚缺不可和下界。此分析只针对无重复轨道，不能排除非平凡周期。
