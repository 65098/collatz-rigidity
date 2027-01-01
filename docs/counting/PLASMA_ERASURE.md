# Plasma 数字擦除定律与二倍壳最高位的精确分配

2026-12-29。以下极限推导以 Plasma 论文的两项结果为外部数学输入，并非本地无条件 Lean 结论。使用 [Three prescribed translates](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p02_two_starts/three_translates.tex#L18-L50) 的二点边缘和 [Leading digits](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p02_two_starts/erased_digits.tex#L33-L59)。项目的[形式陈述说明](https://github.com/plasma-ai/collatz/blob/main/paper/README.md)区分类型检查与正文证明。

设 f 为命中 5 或不收敛的指示，p 为自然密度，V=p(1−p)。在 0 处补零。第一种可取完成标签的目标集为 {5}，第二种取 {1} 并检测未命中。更一般地，固定有限缺陷的有界标记由首次缺陷点或未遇缺陷的永久类确定。只要测量这类固定标签，就能用完成标签定理。以下推导在 V=0 时不除以 V。

## 1. 固定高位块的二阶矩已经够用

设 $I_h=[2^h,2^{h+1})$，固定整数 $d\ge0$，$k=2^d,\ X=2^{h-d}$。令 t 在 $[0,X)$ 均匀，$F_i(t)=f((k+i)X+t)$，$0\le i<k$。对 i<j 在 Plasma 的三平移定理取 $I=[k+i,k+i+1)$，两位移为 $(j-i)X,(j-i+1)X$。未用的第三点允许位于壳外。固定 d 后间距是 X 的固定正倍数，故取二点边缘得到
$$
 E F_i\to p,\qquad E F_iF_j\to p^2\ (i\ne j),\qquad
 E[(F_i-p)(F_j-p)]\to V\,1_{i=j}.
$$
不要求 k 点联合独立，也不能令 d 随 h 任意快增长后直接套用此定理。

记 $L_h(s)=\sum_{r<s}B_{h,r}$ 为最低 s 位解释的方差。条件均值为 $\sum_i F_i/k$，于是
$$
 L_h(h-d)\to V2^{-d},\qquad B_{h,h-1-d}\to V2^{-d-1}.
$$
首行对 d=0 由总方差极限给出。对每个固定 D，距离顶位至少 D 层的非负能量和趋于 $2^{-D}V$。先选 D 再让 h 增大，得到顶端倒序的整个逐位向量（不足处补零）在 $\ell^1$ 中趋于 $(V/2,V/4,V/8,\ldots)$。所以只要 $h-s(h)\to\infty$ 即有 $L_h(s(h))\to0$，即使仅丢掉最上方极慢增长的几位也成立。最高层给下界，其余总和给上界，故
$$
 h^{-1}\max_{r<h}(r+1)B_{h,r}\to V/2 .
$$
对有限未认证标签也同样成立。[FloorBitsGap.uniform](../../External/FloorBitsGap.lean) 允许同时替换所有连续段和任意不短于指定期限的时钟。固定 d 的各项误差和随 h 消失，长尾用非负总和控制，不把误差乘以 h。

## 2. Walsh 频谱样本在固定最高 d 位的边缘

沿用 [Walsh spectral sample](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p02_two_starts/spectral_sample.tex#L32-L71) 的平方系数取样，只在壳的 h 个自由位上展开。对最高 d 位任意 Walsh 字符 $\chi_S$，把剩余低位保留，先做高位 Walsh 变换
$$
 G_S(t)=k^{-1}\sum_{i<k}\chi_S(i)(F_i(t)-\bar f_h).
$$
由第一节矩阵极限 $E G_S^2\to V/k$。对 t 使用 Parseval，左侧恰为高位部分恰好取 S 的非空谱项总质量，S 为空时也成立，因为已中心化。因此若 V>0，任意固定 d 个最高自由位被频谱样本选中的模式趋于均匀分布，每种模式概率 $2^{-d}$。这是谱项支撑的边缘结论，不是 k 条真实轨道共同独立。

## 3. 高位反正弦律从整块转到壳

令 $C_n(j)$ 表示 $[0,2^n)$ 上最高 j 位解释的方差，$U_h(j)$ 为 $I_h$ 上最高 j 个自由位解释的方差。对半切开给出精确等式
$$
 C_{h+1}(j+1)=\tfrac12 C_h(j)+\tfrac12 U_h(j)+\tfrac14(p_{[0,2^h)}-p_{I_h})^2.
$$
两块均值同趋 p。代入 Leading digits 的一致极限及反正弦函数的一致连续性，得到对所有 $0\le j\le h$ 一致成立的
$$
 U_h(j)=V\frac2\pi\arcsin\sqrt{j/h}+o(1).
$$
故对 $s/h\to\alpha\in(0,1)$，仅低位、仅高位、交互项的极限依次为
$$
 0,\qquad V\frac2\pi\arcsin\sqrt{1-\alpha},\qquad V\frac2\pi\arcsin\sqrt{\alpha}.
$$
若 $s=h-d$ 且 d 固定，则三项为 $V/2^d,0,V(1-2^{-d})$。每个公式都满足总方差守恒。不能把只依赖最高位的谱项质量与使用该位且还可使用低位的谱项质量混淆。

## 4. 对零一律的影响

若反例存在，正密度定理给 V>0。此时在上述外部输入下临界量必线性增长，整段按 1/h 均摊的模型不成立。只需独立证明沿某列壳最高位异色率趋零，即可迫使 V=0。该目标尚未解决。对命中 5 的颜色，同样推导给正极限，因此任何只使用有限例外外不变性的统一消去都不成立。前缀恒等式的极限误差也不足以辨别两者，见[精确单点修正](PREFIX_GRADIENT.md)。

## 5. 更直接的文献接口及证明范围

进一步核查发现，[Automatic relations 的 A message about the leading digits](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p06_certificates/automatic_relations.tex#L2029-L2071) 已经直接写出了本文所需的矩阵极限 digit_gram。取 $R=2^{d+1}, m=2^{h-d}$，保留行号 $2^d,\ldots,2^{d+1}-1$ 的主子矩阵，恰为第一节。该证明引用双点 label shift law 即可。这里的固定深度几何律是对公开公式的推论，不主张文献优先权。单独的固定比例擦除律不能代入退化到一点的区间，见三号的反例模型（工作区笔记 Q3_PLASMA_SHELL.md）。

[FloorBlocks.split](../../External/FloorBlocks.lean) 给出有限矩形上的 V=L+U+W。[FloorTopLaw](../../External/FloorTopLaw.lean) 将均值和异行乘积的收敛作为 Law 参数，形式化了前缀与逐层极限。[FloorBandLimit](../../External/FloorBandLimit.lean) 给出前缀趋零与归一化最大值极限。外部渐近公式未在本地证明，未新增公理。另见 [FloorGradient](../../External/FloorGradient.lean) 的有限异时相交界和首次变色边去重。

## 6. 可直接攻击的严格比例差

取 $D_h=\lfloor97(h+2)/20\rfloor$，两个半壳按相同低 h−1 位配对，令 $R_h$ 为 D 步未见 1 的两标签不同的比例，$q_h$ 为未见 1 的全壳比例。每个点只参与一个配对，[FloorGap](../../External/FloorGap.lean) 的单点替换误差在配对率中至多付两倍。固定 d=1 的外部输入给 $R_h\to2V$ 且 $q_h(1-q_h)\to V$。所以对任意固定 $\eta\in(0,1)$，只需独立证明任意晚时有
$$
 R_h\le 2(1-\eta)q_h(1-q_h)+o(1).
$$
这是充分条件。非零方差情形下要求相对独立基准有固定比例节省，不能把严格小于但差距趋零当作矛盾。命中 5 的对照同样满足平移联合律且方差为正，故排除了不使用低位精确等式的这种统一节省。

## 7. 允许每层重选整组合流类

三平移定理给的是完成标签在可数空间的全变差收敛。取目标集 {1}，把命中标签映到 1，未命中标签映到相应类的最小成员。因确定推送不增大全变差，第一节中每个不同块对的联合类分布趋于 $\lambda\otimes\lambda$，其中 $\lambda$ 是 [FloorLaw](../../External/FloorTV.lean) 的极限类律。故可对每个 h 任取类名单 $S_h$，只要求同壳各块使用同一名单。以 $p_h=\lambda(S_h)$、$V_h=p_h(1-p_h)$ 取代 p 和 V，所有固定 d 的二阶矩误差仍一致为 o(1)。有限 [FloorCanonical.label](../../External/FloorCanonical.lean) 与真实类号只差一个公共稀疏例外集。每个固定块的例外比例至多是全壳的 $2^d$ 倍，故上述结论也适用于有限代表。

于是对任意变化的名单，半壳异色率与 $2V_h$ 的差趋零。还可直接对联合类号的对角集合应用全变差收敛，得到半壳两点的有限类号相等概率趋于 $\sum_b\lambda_b^2$。与 [FloorLaw.collision](../../External/FloorCollision.lean) 的两次独立抽样具有同一个极限。由于配对双方各自均匀覆盖半壳，[FloorMeet.pair](../../External/FloorMeet.lean) 可把有限代表相等换成 D 步内真实异时相交，误差仍为 o(1)。因此在外部二点输入下，只需证明这些预定半壳配对沿一列的有限相交率趋于 1。该输入不可仅由独立抽样的碰撞极限替代。
