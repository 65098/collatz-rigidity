# 同一有限时钟中的最低点与合流类

取 $I_h=[2^h,2^{h+1})$，$D=\lfloor97(h+2)/20\rfloor$，$B=\lfloor(h+2)/800\rfloor$。区分三个标签。

1. $m_h(x)=\min_{0\le t\le D} T^t x$ 是本条轨道上观察到的最小值。
2. $w_h(x)=\min_{0\le t\le D-B} T^t x$ 留出至少 B 步后续观察。
3. $c(x)=\min\{b>0:\exists i,j,\ T^i x=T^j b\}$ 是全合流类的最小成员。若有逃逸轨道，从其足够晚的尾部出发，终身最小值会超过类最小成员。

[FloorAtomAll.classify](../../External/FloorAtomAll.lean) 已编译。每个固定自然数 y 都满足
$$
 (\exists C,L\ \forall h\ge L,\quad 2^h\le C\#\{x\in I_h:m_h(x)=y\})
 \quad\Longleftrightarrow\quad
 y\equiv1\bmod 2,\quad 3\nmid y,\quad\forall t,\ T^t y\ge y .
$$
三的倍数每壳至多 y+1 个来源。若 y 有一次严格下降，所有标签等于 y 的来源都属于尚未取得终身最小值的例外集。反方向选 [FloorParents](../../External/FloorParents.lean) 给出的足够大奇单位直接父 z。从任何小于 y 的点出发，若能经过 z 必能到达 y。首次到达 y 前只有有限段，经过 y 后还能回到 y 的点亦有界。故 z 可选到全部这些段以外。所有到 z 的来源终身最低恰为 y。前驱正比例和最小值时钟给出所需下界。

[FloorAtom.unitCriterion](../../External/FloorAtom.lean) 已编译。只需对每个固定奇三进单位 y>1 证明其单点频率下极限为零。这与排除相应永不下降点等价。C、L 依赖 y。

## 先取前缀最低点，后从该点重读

[FloorMeet.tight、pair、null](../../External/FloorMeet.lean) 与 [FloorCanonical.exact](../../External/FloorCanonical.lean) 已编译。枚举 $1\le b\le h$，取与源在各自 D 步内相交的最小 b，无则输出 0。给定任意小误差，可固定 K，使所有充分高壳中 $w_h>K$ 的比例小于误差。至多 K 的点之间凡最终相交的点对，所需时间有有限统一上界。对 $w_h(x)\le K$ 的源，真实最小成员不超过 K，预留的 B 步足以见证相交。故此算法同时识别除比例趋零外的全部真实类最小成员。例外集不可直接由此算法计算。另可从 w 第一次出现处重读 B 步，检测升出和周期。见二号的复核（工作区笔记 Q2_前缀最小重读与升出根去重.md）。

## 条件性的统一加强（纸笔）

采用指定远壳逐单位首落下界（工作区笔记 Q2_指定远壳首落的统一线性下界.md）的纸笔输入，令 $2^{k-1}\le y<2^k$，$h\ge k+13$，y 为奇三进单位。从第 h 壳首次奇落至 y 的给定来源，奇步数 $n=(h-k)/g+O(\sqrt{h-k})$，$g=2-\log_2 3$。各先前奇点 $u_i\ge2^k$。到 y 的快捷步数恰为
$$
 s=\log_2(x/y)+n\log_2 3+\sum_{i<n}\log_2(1+1/(3u_i)).
$$
对 $k\ge10$，由 $\log_2(1+t)\le t/\log 2$ 得
$$
 s\le [2/g+1/(3\cdot 2^{10}g\log 2)]\,(h-k)+O(1+\sqrt{h-k}) .
$$
括号内小于 4.83，故存在绝对起效壳高，使这些来源全在 D 步内到 y。奇步之间的偶除段也不低于 y。因此在 y 自身前 D 步不低于 y 时，$m_h=y$ 的频率至少 $c/y$。固定的小 k 对永不下降的有限多个 y，可用 classify 缩小 c 和推迟起效壳高。对最终下降的有限多个小 y，充分大 h 后不再满足前 D 步不下降的前提。

对所有满足上述条件且未来会下降的 y 同时求和，各原子不交且都属于同一个 unresolved 集。因此其倒数和趋零。这个结论不限制永久不下降的 y。大 y 的统一常数依赖尚未完整形式化的逐单位首落定理。

## 两个新增的无条件误差界

[FloorAtomTail.uniform](../../External/FloorAtomTail.lean) 可对任意随 h 变化的标签名单同时使用。有限最低点与终身最低点不同的总误差、以及终身最低点为三的倍数等例外，总占比趋零。低区三的倍数只需付 K+1 个来源。此结论不依赖前面的纸笔加强。

[FloorRepeat](../../External/FloorRepeat.lean) 仅在 0 至 D 的区间内判断是否出现重复值。无重复表包含全部真正发散起点，多计比例趋零。已有重复且从未见 1 的表只含真正非平凡周期盆地起点，漏计比例趋零。两表各自沿某列壳的比例趋零，合起来等价于全体收敛。两列可不同。此处线性的是每条轨道的观察时钟，枚举所有壳内整数的成本仍是指数级。
