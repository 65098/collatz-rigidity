# 公开研究与单周期倒数矩

2026-12-29。以下区分原稿陈述、纸笔推论和本地 Lean 证明。没有把预印本结论写成公理。本文的核对范围包括原稿定理、证明接口和适用范围，未逐行复核所有解析证明或复跑外部数值证书。

## 当前问题

记 $I_n=[1,2\cdot3^n)\cap(2\mathbb N+1)$，$P_n$ 为三进制分布，$\rho_n=3^nP_n$，$v_n(y)=\rho_n(y)/y$。要控制的是

$$L_n(n)=\max_{A\subset I_n,\ |A|\le n}\sum_{y\in A}v_n(y)=o(n).$$

允许看到权重后选 A。[初始质量](../clocks/INITIAL_RETENTION.md)定义 $B_n=\lim_{X\to\infty}\sum_{y\le X,\ y\text{ 奇}}(\rho_n(y)-1)/y$。[集中部分](../density/PERIOD_CONCENTRATION.md)把 $B_n=o(n)$、上述目标和无发散轨道联系起来。这段仍有纸笔步骤。即使排除了发散，仍须处理非平凡周期。

## 直接影响估计的两份稿件

1. [rStation 146](https://rstation.ai/problems/collatz/papers/146) 报告 Haar 密度尾 $\Pr(\rho>t)\sim\kappa/t^2$ 及 $3^{-n}\sum\rho_n^2\asymp n$。后者等价于 $\sum P_n^2\asymp n3^{-n}$。它与 [PeriodMoment.energy](../../External/PeriodMoment.lean) 的 $\sum \rho_n(y)^2/y^2$ 有不同的权重。附件用作比较的旧界需另核出处。
   
   纸笔转移如下。把尾界常数扩大为适用于所有 $t>0$ 的 $K$。若 $\rho_n$ 是柱集条件期望，取 $E=\{\rho_n\ge t\}$，则
   $t\mu(E)\le\int_E\rho\le\int_0^\infty\min(\mu(E),K/u^2)\,du=2\sqrt{K\mu(E)}$。
   每个柱集质量为 $3^{-n}$。因此可取 $C=4K$ 满足下列有限假设。
   $$t^2\#\{y\in I_n:\rho_n(y)\ge t\}\le C3^n\quad(t>0).$$
   从这里开始，[PeriodLayer](../../External/PeriodLayer.lean)、[PeriodWeak](../../External/PeriodWeak.lean) 和 [PeriodTransfer](../../External/PeriodTransfer.lean) 已用 Lean 证明
   $$\sum_{I_n}\rho_n^2\le (1+4Cn)3^n,\qquad
   (Y\sum_A v_n)^2\le16C3^n|A|\quad(\forall y\in A,\ y\ge Y).$$
   对 $|A|\le n$，在 $y>\lfloor\sqrt{3^n}\rfloor$ 的部分最多为 $4\sqrt{Cn}$。[PeriodRegion.reduce](../../External/PeriodRegion.lean) 证明沿任意趋于无穷的深度序列，若上述假设最终以同一 C 成立，目标等价于只检查低区。直接对普通二阶矩用柯西，在分界处仅得 $O(n)$。
2. [rStation 354](https://rstation.ai/problems/collatz/papers/354) 对固定整数讨论 $2^nP_n$，其中 $-1$ 单独处理。本工程对正整数独立推导了显式界。[PeriodSite](../../External/PeriodSite.lean) 统计固定快捷时钟的整数原像，[PeriodDeficit](../../External/PeriodDeficit.lean) 控制截断后的剩余概率。取时钟 $7n$，[PeriodPositive](../../External/PeriodPositive.lean) 无条件证明对 $n\ge1$，
   $$\sum_{y\in A}\rho_n(y)\le\tfrac72 nY+1\quad(A\subset I_n,\ y\le Y),\qquad
   2^nP_n(y)\le(28y+1)(3/4)^n.$$
   第二式对固定正整数有效，未复核负整数证书。第一式在 $Y/2<y\le Y$ 上只给 $\sum_A v_n\le7n+2/Y$。一个移动区间仍能容纳线性质量。

## 其他公开结果的使用边界

- [Preprints 202612.2413](https://www.preprints.org/manuscript/202612.2413) 的精细二阶矩渐近待独立核查。Hellinger 因子只在分支不同的位置起作用，不能对共享长前缀的每一拍收费。
- [rStation 241](https://rstation.ai/problems/collatz/papers/241) 的整数树双侧尾估计有 $2\le s\le X^{0.0235}$ 的窗口。[305 定理 3](https://rstation.ai/problems/collatz/papers/305) 还给出整数上界 $CX/(\lambda s^2)+O(X^{0.9524})$。误差容许指定的单个异常出口，树的前缀高度限制也须保留。
- [Long 定理 1.1](https://hexagonmath.org/pdf/2612.09277v1) 给出首次进入有限停止集的深反链容量，含命中对数密度因子。候选点须为三进单位，在完整树上判定可比。任意深度的单点特例要求非周期，不能直接用于 1。见[作者披露](https://hexagonmath.org/2612.09277v1)。[TreeAntichain](../../External/TreeAntichain.lean) 证明了层的反链性质和条件接口。要从容量推出全收敛，仍需独立构造任意深处趋近满容量的反链。
- [rStation 200](https://rstation.ai/problems/collatz/papers/200) 的对数倒数型兄弟增量下界是充分条件，有限段小增量不能决定整条无限路径的费用。
- [Plasma AI 第 30 节源码](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p04_backward_tree/inverse_mass.tex) 已经使用分量、相位和有符号源。其 $M_n(y)=\sum_{S^nx=y}1/x$ 与我们的 $\sum_{S^nx=y}p_n(x)/x$ 差一个沿途保留乘积 $p_n=\prod_{j<n}3S^jx/(3S^jx+1)$。周期重复命中时差异尤其明显。[项目说明的附录 B](https://github.com/plasma-ai/collatz/blob/main/paper/README.md) 所列定义类型检查不能充当整篇证明的认证。
- [12 月综述](https://www.alphaxiv.org/abs/2612.ai-collatz-work-method-limits.pdf) 提醒检验论证是否也适用于具有反例的其他映射。调查统计本身不能排除某条路线。

## 合流与下一步

[PeriodFlow](../../External/PeriodFlow.lean) 给出单周期质量至多 $n+1$。[PeriodDrift.gap](../../External/PeriodDrift.lean) 令 $F(u)=u\min(u,1)$，令 $D_n$ 为截至第 n 层前合流增益减损耗的累计和，则
$$D_n+1\le\sum_{I_n}F(v_n)\le D_n+3.$$
其 criterion 已证明 $L_n(n)=o(n)$ 与累计净增益次线性等价。[Q1FirstBranch](../../External/Q1FirstBranch.lean) 对非负输入证明 $F(a+b)-F(a)-F(b)\le2ab$，且从有限根集 R 沿任意有限路径段形成的不同双入点至多 $|R|$。这两个界还没有限制同一位置的跨时刻累计输入。

工作区纸笔记录包括一号的有限合流名单（工作区笔记 Q1_历史峰值与有限合流名单.md）、二号的正代表元估计（工作区笔记 Q2_公开势函数与正代表元临界界.md）和三号的带权反链（工作区笔记 Q3_PUBLIC_ANTICHAIN.md）。下一步要控制低区中随 n 移动的重质量，特别是首次合流后沿同一主干继续传递的部分。

### 定量定位

[PeriodLocate.locate](../../External/PeriodLocate.lean) 在同一有限弱尾假设下进一步证明，若 $n>0$、$e>0$、$|A|\le n$ 且 $\sum_A v_n\ge en$，则对每个满足 $Y>8\sqrt{C3^n/n}/e$ 的自然数 Y，都有
$$\sum_{y\in A,\ y<Y} v_n(y)>en/2.$$
对固定 e，这把观察范围再缩小约 $\sqrt n$ 倍。一旦 e 随层趋零，该缩小倍数不能照搬。这个结论也没有保证低区内的同一批点会跨层重复出现。另见三张有限表（工作区笔记 Q1_有向和的三张有限表.md）的纸笔截断方案。

### 访问次数与首次命中的区别

[PeriodVisits](../../External/PeriodVisits.lean) 形式化了二号建议的有限估计。设 X 为有限来源集，$h(x)\ge0$，$H_x=\{j<n:T^jx\in A\}$，且 $A\subset[1,Y]$。若 $|H_x|\le R$，则

$$\sum_A\rho_n\le b+\sum_{x\in X}h(x)\sum_{j\in H_x}T^jx
\quad\Longrightarrow\quad
\sum_A\rho_n\le b+YR\sum_X h(x).$$

若从 A 内任一点出发，正时间内绝不再进 A，则可取 $R=1$。把这个有限推论用于真实分布仍需验证左边的支配式、背景 $b=O(Y)$ 和来源总量一致有界。

一号举出的 $13\to20$ 和 $53\to80\to40\to20$ 说明不同深度可以到达同一位置。三号指出 $y_j=2^{2j+1}$ 由奇根 $(2y_j-1)/3$ 和 $(8y_j-1)/3$ 分别提供奇、偶入边。它们在除二链上两两可比，故合流位置总数有界于根数，并不意味着能用与根数无关的常数条反链覆盖。这些点到 1 的奇步深度为零。后续应保留损耗的符号，避免只累计正合流费用。
