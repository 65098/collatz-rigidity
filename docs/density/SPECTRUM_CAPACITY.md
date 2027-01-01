# Plasma 双尺度计数、Long 反链与首次接入尾界

12 月 29 日。公开稿件按原命题作条件输入，未重新验证整篇论文。κ=ln(4/3)/2，P 为非平凡周期盆地总密度，e_i 为降序逃逸类密度（补零），λ₁ 为 1 的类密度。

## 一、双尺度计数怎样推出排序

[Plasma 原文](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p04_backward_tree/inverse_mass.tex#L1599-L1663) 的 A 表包含 1，正奇来源至 8ⁿ，正奇终点至 3ⁿ。两个时钟 n,n+1 共用这两个截断，质量除以 κ。K_n 是两个超过 t 的计数之差，允许有符号。普通表的 L¹ 收敛只在有界门槛区间成立，首访表才有全轴 L¹ 收敛。缩放极限的正原子把 d_C/k_C 相同的周期合并，原子质量再除以横坐标只能还原该组奇周期位置总数。

M_j 为不截来源、未除 κ 的倒数表。写 N_n(t)=# {y 正奇: M_n(y)/κ>t}。在每个固定 [s,∞) 上，s>0，
$$
 \|(N_{n+1}-N_n)-K_n\|_{L^1[s,\infty)}\to0 .
$$
[PeriodAtom.bound](../../External/PeriodAtom.lean) 给 ρ_j≤2ʲ，逐步保留系数至少 3/4，故 M_j(y)≤(8/3)^j/y。在 y>3ⁿ 且 j=n,n+1 时每个终点都低于 sκ（充分大 n）。窗内去掉来源上限，按原文二项尾和每表至多 8(27/32)^n/κ。门槛指示的 L¹ 距离正是质量差。

望远镜求和与 Cesàro 平均给
$$
 N_n/n\to K(t)=\#\{i:e_i>t\}\quad\text{于 }L^1[s,R],
 \qquad n^{-1}\int_s^\infty N_n(t)dt\to1-\int_0^s K(t)dt.
$$
第二式用了原文 f=1 的有符号积分极限。固定 N₀ 在 s 以上可积。不能直接将 s 设成 0，因为 M_n 的全轴积分无穷。

设 m_n→∞ 且 m_n/n→α∈[0,∞)。对除以 κ 的表取前 m_n 项和再除 n，即
$$
 \int_0^\infty\min(m_n/n,N_n(t)/n)dt .
$$
(0,s) 至多付 s m_n/n。[s,R] 由上式取极限。对 (R,∞)，上界趋于 1−∫₀ᴿK。下界取任意有限批固定周期位置，借[原文周期逐点极限](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p04_backward_tree/inverse_mass.tex#L1700-L1719)，每个位置贡献 d_C/k_C。放开有限批，令 R→∞，上下同为全部周期密度。删去 1 时在 M 表减掉这一列再论证，周期项少 λ₁，固定门槛的归一化计数至多差 1/n。

故极限为 κ 乘 P+∫ min(α,K(t))dt，积分等于 ∑_{i≤⌊α⌋}e_i+{α}e_{⌊α⌋+1}。反推不成立于一般表。每隔一层在原本为空的位置添加固定质量，归一化排序极限不变，相邻层计数差却多出交替符号的门槛区间。

对任意 O(n) 终点名单，一致有 M_n(A)−H_n(A)=o(n)，H_n 仅取 b<2ⁿ。证明见[调和名单第 5 节](HARMONIC_PROFILE.md)，使用 [Q1HitBand](../../External/Q1HitBand.lean)、[首次到达](../../External/ShellTargetFirst.lean)及[重复终点](../../External/ShellTargetRepeat.lean)。三号先前使用的 8ⁿ 版本夹在这两者之间。


## 二、把不同深度的实际来源放在同一张表

固定正奇 x，快捷轨道无重复，y_i=Sⁱx。i≥1 时在 [Long I 定理 1.1 和命题 2.1](https://hexagonmath.org/pdf/2612.09277v1#page=2) 取 B={y_{i−1},y_i}，先到 y_i 的事件正是首次接入该行。先碰更早的点必经过前一奇点，更晚的点不能回返。该事件的对数密度 δ_i 等于两棵访问树的密度差。第 j 奇步首次接入的奇来源倒数和趋于 κδ_i，只选三进单位则趋于 2κδ_i/3。根外奇单位反链容量恰为 κδ_i/η，详见二号第 1 节（工作区笔记 Q2_Long双点树与永久最低点的加权容量.md）。η 是该文精确下确界。

独立于这些公开输入，本轮新增的 [EntryAntichain](../../External/EntryAntichain.lean) 与 [EntryAntichainRank](../../External/EntryAntichainRank.lean) 已通过 Lean。每行选有限个互不可达、正深度、奇且不被 3 整除的来源 b。向后再延伸 m−t_b 步，对任意充分大的共同 m，得到小于 2^(11m) 的新奇来源。反链保证各延伸族互斥，正深度防止提前进入主干。若原每行倒数和至少 a，新每行加权质量至少 saved·UnitUniform.eta·a/2。这里的常数只需正下界。共同 m 的门槛可依赖整张有限表。R 个不同位置满足 R²⁰a¹⁹→0，行数门槛仅依赖误差。按容量取有限逼近，结合 Long 得降序 δ_(R)=o(R^(-20/19))。

## 三、从永久最低点到整个谱的分数矩

更新：[ShellClass.summable](../../External/ShellClassSeries.lean) 已在 Lean 中证明全体合流类密度的 19/20 次幂可和，无须假设 Long 或 Plasma 的定理。见[跨最低点推导](../floors/FLOOR_SPECTRUM.md)。下文保留原来的外部对照路线。对极限函数 K 的解释仍需相应的谱识别。

以下为本轮纸笔推论，条件是二号第 2 节（工作区笔记 Q2_Long双点树与永久最低点的加权容量.md）的全森林估计及上述外部密度、谱输入。逐主干的排序估计本身不能对无穷条主干直接相加。

令 b 是正奇数，未来最低点等于自身。令 μ_b 为永久最低点恰为 b 的起点对数密度。取 B=[1,b]，首次在 b 进入 B 等价于此事件。最低点必奇。若 3 整除 b，则仅有 b 的二倍幂倍数可以到达它，μ_b=0。其余 b 用 Long I 深反链公式，得到 κμ_b/η≤A_b，其中 A_b 为该停止树含根的奇单位反链容量。二号采用 [Long II 引理 3.1](https://hexagonmath.org/pdf/2612.09278v1#page=3) 对永久最低点重新选择记录斜率，并得到 ∑ A_b^p<∞，p=19/20。

对任意相交类 G，有 λ_G=∑_{b∈G} μ_b。这里需要排除密度在可数并处流失。先截 b<2^k，其余点在每个二倍壳上都满足 [FloorAll.deadline](../../External/FloorTime.lean) 的等待条件，壳倒数质量至多 fee(k)，上对数密度至多 fee(k)/ln 2，随 k 趋零。故由次可加性
$$
 \sum_G \lambda_G^p \le \sum_b \mu_b^p \le (\eta/\kappa)^p \sum_b A_b^p <\infty.
$$
这一结论同时包括周期和逃逸类。对 Plasma 的逃逸门槛极限 K 及第一节归一化排序极限 q(α)（已去 1，已除 κ），得到
$$
 p\int_0^1 t^{p-1}K(t)\,dt=\sum_i e_i^p<\infty,\qquad
 1-\lambda_1-q(R)=\sum_{i>R} e_i=o(R^{-1/19}).
$$
后式先由 [⌈R/2⌉,R] 的 p 次幂尾和得 R e_R^p→0，再对幂律求尾和。也有 K(t)=o(t^{-p})。这是先取时钟极限、再增加名单比例的结论，未给有限 n 的一致速度。任意有限个正质量均满足它，尤其不能推出 e₁=0。这里未主张该分数矩在文献中首次出现。

## 四、接下来的检验

固定一个逃逸奇单位 z，取 m=⌊n/11⌋。[forest_mass](../../External/HarmonicLower.lean) 在 1 至 m 个不同首达时钟给互斥来源，每层至少 η_local/(2z)，到 n 时分别位于不同的 S^(n−j)z。它们全在第零接入行。故即使全部其他行的贡献可忽略，同一早期根仍可支持线性名单。拟议上界必须控制同一根的持续继承，或证明这种继承迫使出现新的不同接入行。后一个方向可具体检验能否在 R 个不同位置各提取质量至少 cR^(-20/19) 的合格反链，其中 c>0 固定，R 任意大。若能，第二节直接排除逃逸。尚无这种下界。[Long II 定理 1.1](https://hexagonmath.org/pdf/2612.09278v1#page=2) 警示有限分裂次数不足以保证其带权容量，其权重也不同。

[rStation 179](https://rstation.ai/problems/collatz/papers/179) 构造固定差 4、同步首遇日期 34+20k 的族。[Plasma 宏观二点律](https://github.com/plasma-ai/collatz/blob/main/paper/parts/p02_two_starts/shifts_and_residues.tex#L22-L38) 涉及比例级平移。若二色共存且密度 p₀、1−p₀，在相应宏观取样下，要以合流比例反驳该律，须有沿子列不消失的超额，超过 p₀²+(1−p₀)²。单一固定差的正密度族不能给出它。另见一号的移动时钟分析（工作区笔记 Q1_移动末段与首遇日期的缩放分离.md）。
