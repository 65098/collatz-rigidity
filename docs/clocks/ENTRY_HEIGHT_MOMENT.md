# 首次接入的最小来源与加权幂和

2026-12-29。纸笔推论，不使用外部平移律。采用 [ShellRankLimit.witness](../../External/ShellRankFinite.lean) 的来源条件。固定正奇数 x，快捷轨道无重复，以其奇步轨道为主干。

* mᵢ 是首次接入第 i 个位置的最小正奇来源。该位置自身也是合法来源。
* Aᵢ 是同一行全部有限见证质量的上确界。每笔见证有共同深度 j，质量为各来源 weight(b,j)/b 的和。取 aᵢ=min(1,Aᵢ)，可先在扩展非负实数上定义。

mᵢ 通常不同于位置 yᵢ，也不同于全类最小值。不同位置的最小来源互异。

## 按来源高度的统一尾界

写 r=1.93183，ν=log₂ r<19/20。对所有 L≥64 有
$$
 \sum_{m_i\ge2^L} A_i \le C (L+1)^6 (r/2)^L. \tag{1}
$$
按 [ShellEntryHeight.source](../../External/ShellEntryHeight.lean)，被删行必有小于门槛的真实来源。因此所选行均可套用 [ShellInput.tail](../../External/ShellInput.lean)。先取有限行，逐行独立取有限见证。由首次接入唯一性，各行来源互斥，合并即可。逐个取上确界，再对行数取上确界。对应的 f 行估计见 ShellEntryHeight.budget。无需知道小整数究竟何时接入主干。

## 最小来源与峰值的联合约束

单取 mᵢ 在自身首次接入时钟作见证。其轨道无重复，因为一旦重复，此后不可能有无重复尾。由 [UnitEntryBudget.bounds](../../External/UnitEntryBudget.lean)，取 c=min(1,saved)>0 得 aᵢ≥c/mᵢ。因此对 0<s≤1、t≥0，有 aᵢˢ mᵢᵗ ≤ c^(s−1) mᵢ^(1−s+t) aᵢ。按最低来源分壳，用 (1)，若 s−t>ν，则
$$
 \boxed{\sum_{m_i\ge2^L}a_i^s m_i^t
   \ll_{s,t} (L+1)^6 2^{-(s-t-\nu)L}.} \tag{2}
$$
第 k 壳至多贡献常数倍 (k+1)⁶ 2^((ν−s+t)k)，求几何尾即可。低于 2⁶⁴ 的行至多 2⁶⁴ 个，截断后总和也一致有界。高来源部分的 (2) 对未截断 Aᵢ 同样成立。特别 s=19/20 时仍可取 t=1/100000，整数比较 193183^100000 < 100000^100000 · 2^94999 已用大整数核对。

[ShellRankSeries](../../External/ShellRankSeries.lean) 给独立的多尺度计数路线，各门槛甚至允许更换主干。(2) 则按来源大小而非名次选行。

## 对有限调和终点名单的作用

对任意终时刻 n 和主干终点 yₗ，来自行 i 的来源只能在 j=n+i−l 首次接入，其中 0≤i≤l 且 j≥0。故只保留 mᵢ<2^L 的行，删去的未加权倒数质量至多为 (1) 右侧除以 saved。

更直接地，对任一逃逸奇终点 y，把主干起点就选成 y。所有 n 步后到 y 的来源都在第 n 步首次接入该主干，否则 y 会重复。若 y 的永久类最小值至少 2^L，则适用 (1)，只用第零行。对至多 n/11 个不同终点求和后除以 n，误差仍是 O((L+1)^6 (r/2)^L)，即使终点分属不同类。因而在 [有限调和判据](../../External/HarmonicCriterion.lean) 中，高最小值逃逸类可统一删除。此处先固定 L，取时钟上极限，再令 L 增大。

余下至多 2^L−1 个含小整数的逃逸类，以及所有周期类。一棵有小来源的树可以在不同深度接受不同来源，贡献于许多终点。仅靠小来源行数有限不能推出总和次线性。上述论证也没有给出从有限表识别永久逃逸的算法。

## 固定小根为何仍是实质障碍

这部分检验一种比 [ShellHarmonicLow](../../External/ShellHarmonicLow.lean) 更早的命中要求。后者的期限是 10⌊log₂ b⌋+18 个快捷步，可能晚于终点时钟。本节另取 m=⌊n/11⌋，只保留满足下述条件的奇来源 b<2^n：

* 在第 0 至第 m 个奇步时刻曾到过小于 K 的值。
* 第 n 个奇步的终点不等于 1，整份名单的不同终点至多 m 个。

令 Eₙ(K) 是这些来源的最大倒数和。对每个固定正整数 K，有以下纸笔二分：

1. 若小于 K 的每个三进单位正奇数都收敛，则 Eₙ(K)=O_K(1)。因为这些有限个点有共同收敛期限，小于 K 的命中若发生于正奇步时刻，落点自动是三进单位，充分晚的 n 必已到 1。仅剩 b 本身小于 K 且 3 整除 b 的情形。
2. 若有一个这样的 y 不收敛，则 Eₙ(K) 对所有充分大 n 都至少为 c_y n。用 [HarmonicThin.extract 的双父构造](../../External/HarmonicThin.lean)，选一个三进单位奇父 z，满足 Sz=y 且自身不回返。取 [HarmonicLower.forest](../../External/HarmonicLower.lean) 深度 m−1 的整棵有限前驱森林。各来源在 1 至 m−1 步到 z，下一步到 y，满足早期命中。终点不含 1 且至多 m−1 个，倒数和至少 (m−1)η/(2z)。

所以固定 K 的早期测试精确复现一组有限收敛命题，甚至不需要研究多个小根的相互作用。一旦试图沿无界的 K 推广，仍需独立的统一估计。这个二分不能直接移植到 ShellHarmonicLow.Weak，其时间量词不同。

## 进一步的有限条件，允许终点未来入环

三号的桶分解（工作区笔记 Q3_HARMONIC_BUCKETS.md） 提出只检查路径 0 至 n 的最低点。还可以消除终点未来无重复的要求。以下固定终点版为纸笔证明，和 [ShellHarmonicHeight](../../External/ShellHarmonicHeight.lean) 的逃逸版区分。

对任意正奇 y，取有限正奇来源 B，满足 S^n b=y，之前从未到过 y，并且到 n 为止所有奇点皆 ≥2^L，L≥64。则
$$
 \mathrm{saved}\sum_{b\in B}1/b\le\mathrm{cost}(L).
$$
不需要观察 y 的未来。理由如下。

1. 在首次到 y 以前若有重复，把这两个时刻同时推到第二个时刻落到 y，即得到更早的命中，矛盾。[retained](../../External/Q1Retention.lean) 在 k=0 给出权重保底。
2. 按 [NearSplit](../../External/NearSplit.lean) 取切点 z。由 z 到 y 的剩余深度是首次到达时间，唯一确定。因此相同 z 的来源到切点的时钟也相同。[NearShare.common](../../External/NearShare.lean) 中依赖主干单射的唯一性步骤由此替代，其后照用 NearGap.actual，得每个 z 至多 4 C_mix L³/z。
3. 对 [2^h,2^(h+1)) 内这些 z，令 A=2^⌈h/L⌉。满足 2^h≤A·3^odds(z,h) 的点由 [ShellSharp.heavy](../../External/ShellSharp.lean) 计数。其余点由 [ShellSlope.bounded](../../External/ShellSlope.lean) 得到去往 y 的快捷时长 u≤h（否则在 h 处与非重条件矛盾），且全前缀受 A 控制。按 u 及其奇步数分组，终点固定就是 y，直接用 [RecordShort.count](../../External/RecordShort.lean)，总数至多 (h+1)²(hA+1)。因此无需统计 y 后续轨道的低点，也无需在无限主干上反推。同壳总数至多 11(h+1)³ A r^h，故 [ShellTotal.large](../../External/ShellTotal.lean) 的分壳求和给出相同上界。所有 z 都在奇路径上，故 ≥2^L。把第二步按 z 相加即得结论。

对任意至多 n/11 个终点，可统一删去这批首达且全程高的来源。剩余两种路径分别为曾经进入固定低区的路径、终点在此前已经出现过的高区路径。后者确实在时刻 n 位于周期上。对固定周期终点 y，周期为 d，若放开首达条件，可按首达时刻 n−jd 分组，费用至多 (1+⌊n/d⌋)cost(L)/saved。不能把这个因子直接丢掉。


### 形式化更新

本节的固定终点加强现已由 [ShellTarget](../../External/ShellTarget.lean) 和 [ShellTargetFirst](../../External/ShellTargetFirst.lean) 证明。另有更有效的重复处理。若直到 n 一直高且终点已出现，随后永远不会跌破门槛。[ShellTargetRepeat](../../External/ShellTargetRepeat.lean) 直接按来源计，b<2^n 时总价至多 n fee(L)，不再按环长重复求和。[ShellTargetHigh](../../External/ShellTargetHigh.lean) 与 [ShellTargetSync](../../External/ShellTargetSync.lean) 完成两部分的合并和同步低区等价判据。最新的[调和名单极限](../density/HARMONIC_PROFILE.md)仍是纸笔推论。
