# 近临界切点与有限首落

2026-12-29，按已编译接口记录。以下将首次进入无重复主干与首次低于指定高度分开。使用的外部论文没有作为公理加入本地证明。

## 逐行可选时钟的首次接入

取正整数 x，快捷轨道无重复。固定 $L\ge64$，令 $r=193183/100000$。由 [ShellInput.card 与 tail](../../External/ShellInput.lean)，可以预先删去一个位置集
$$|D(x,L)|\le44(L+1)^3r^L.$$
给其余每个位置 i 任取深度 $j_i$。对任何有限正奇起点集 B，要求 b 在第 $j_{i(b)}$ 个奇步首次接入该主干的第 $i(b)$ 个奇位置，且 $i(b)\notin D$。则
$$
 \sum_{b\in B}\frac{p_{j_{i(b)}}(b)}{b}
 \le 220\,C_{\rm mix}D_{\rm sum} L^3(L+1)^3(r/2)^L .
$$
常数来自 NearMix.C 和 ShellSum.D。删除集独立于深度和来源集合。这里的 p 是沿奇步相乘的保留率。量词不允许同一接入位置随来源任意改换时钟。

* [RootGap.actual](../../External/RootGapMass.lean) 已完成真实位置下界 $z_j\ge y3^{\lfloor\sqrt j\rfloor}/D$ 下的质量估计，见 [CLOCK_RESIDUES](../clocks/CLOCK_RESIDUES.md)。
* [NearGap.actual](../../External/NearGapMass.lean) 把逆前缀条件改成 $(3^j2^{-H_j})^L\le2^{-j}$，费用 $4C_{\rm mix}L^3/y$。[NearSplit](../../External/NearSplit.lean) 给出切点。
* [ShellSharp](../../External/ShellSharp.lean) 证明 $r^{1999}<2^{1899}$，完整壳回推见 [ShellPull](../../External/ShellPull.lean)。[ShellTotal](../../External/ShellTotal.lean) 分别汇总小切点个数与大切点倒数尾和。

纸笔上，若 R 行各自有有限来源见证质量至少 m，选最大 L 使 $88(L+1)^3r^L\le R$。则 $m\ll L^6(r/2)^L/R$。令 $\nu=\log_2 r<1899/1999$，得到
$$m\ll (1+\log R)^{3+3/\nu} R^{-1/\nu}=o(R^{-20/19}).$$
该换元与极限为纸笔推论。单靠逐目标 $1/y_i$ 的下界不能违反它。删掉主干前缀也不能创造新的晚接入，见一号的共同时钟分析（工作区笔记 Q1_删前缀的共同时钟与主干名单均匀律.md）。

## 任意深度的反链和首落

[RecordAntichain.mass](../../External/RecordAntichain.lean) 将变长互不可比的慢逆词归一化质量统一控制，要求叶子为三进单位。[RecordAntichainActual.card](../../External/RecordAntichainActual.lean) 对真实奇步给出 $|B|y\le4CX$。[FloorWord](../../External/FloorWord.lean) 允许在偶数落点截断末段，[FloorPeak](../../External/FloorPeak.lean) 控制切点时钟。另见[有限期限](../clocks/DEADLINE_ENTROPY.md)和[任意首落名单传递](../floors/FLOOR_RESTART.md)，综合估计未全部形式化。

完整证明仍缺少固定低区内部的控制。对固定 H，异常比例 $O(2^{-cH})$ 不随起点高度消失。令 H 增大则落点不再保证处于已知收敛区间。对已入环或已进入同一发散主干的质量，不能用首次接入排序重复收费。
