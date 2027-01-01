# 审计后修复与增量验证

2026-12-28。本轮在[初审基线](AUDIT.md)上增加 9 个逐字快照和 6 个证明模块，原有证明及快照未改。此阶段有 84 个快照、23 个 Proofs 模块和统一入口共 108 个模块。详细声明见[模块目录](../overview/MODULES.md)。

下文为阶段记录。后续 [Mazur 接入](../../External/README.md) 已证明 density 参数，sparse 仍未证明。

## 主要修复

| 初审发现 | Lean 中的处理 | 仍需注意 |
|---|---|---|
| 时钟参数次序不同 | [ClockSafety](../../Proofs/ClockSafety.lean) 的 phaseClock、reversedClock 对所有起点和深度证明三套实现与主时钟等价 | 参数类型仍都是 Nat，调用时按签名传入 |
| 同类伙伴安全不能推出本人同高度安全 | coveredConverges 传递到达 1。coveredSafe 在已覆盖且 H≥2 时将本人安全性等价为本人前缀不越界 | 不能省去低前缀条件 |
| 零权重使混合项消失 | [CrossBound](../../Proofs/CrossBound.lean) 对 d≤t 证明 X≤2WΔ。在安全见证权重均为正时另证 2Δ≤X | W 是总权重，Δ 是未覆盖权重下降量。尚缺 X 的独立下界 |
| 前缀密度不能直接用于稀疏壳层 | [DensityBridge](../../Proofs/DensityBridge.lean) 利用翻倍保持反例状态，给出前缀计数到任意二倍区间的定量转换 | density 和 sparse 仍是外部输入与开放估计，详见[证明链](AUDIT_CHAIN.md) |
| 稳定深度依赖区间 | sparseIff 保留所有量词，证明允许任选深度的稀疏条件与永久遗漏的对应条件等价 | 没有给出随区间变化的统一稳定速率 |
| 缩放常数可能为零 | [PositiveEnergy](../../Proofs/PositiveEnergy.lean) 强制正尺度，再由 [TableConstruction](../../Proofs/TableConstruction.lean) 为每个有限深度构造合格的表 | 正性针对分母，表可有零项。尚未交换无限求和与极限 |

## 消去原子表假设

对每个三幂模数，cycleLength 给出正 L 使 2^L 模该模数余 1。cycleSum 在一个完整周期内累积递推的输入项。cycleEquation 使边界抵消，得到正倍数 2^L−1。把之前各层同时乘这个倍数即可逐层构造整数表。不同最大深度可用不同公分母。

设 n=3·3^k，M 为 [n,3n) 内 HeightPool.weight 的和，K 为该段在高度 2^(lo+1) 下没有安全证书的点数。absolutePool 对所有自然数 k、D、lo 证明
$$9·7^k M^2 ≤ 40 K·4^D·3^k.$$
M 是按深度合并的整数权重，不能直接当作永久反例数。

令 A(a)=Competition.atom Y (k+1) a D 为时钟截断分子。absoluteCut 在 Y≥2^D n 时证明
$$9·7^k \sum_{0≤a<n} A(a)^2 ≤ 5·4^D·3^k.$$
两条结论均无需调用者给出表格。没有把原子表的平方和与等价类质量平方和相混。

## 最新快照

- PhaseTransfer、JointEntry 分别处理路径对齐与首次同下标合流。
- PooledCertificate、PackingEnergy、WidePacking 处理跨高度缩放与固定奇步数下的计数，后者覆盖 q·2^d 长度的完整区间。
- PortalWeights、PortalCount、PortalUnion、PortalMass 处理权表验证、逆像数、合流前门户并集与起点计数。无重复主线假设仍须保留。

## 验证范围

bash scripts/verify.sh 和 bash scripts/clean_verify.sh 均通过。3,235 个受审声明含 2,750 个定理声明，显式具名定理 720 个。排除 536 个编译器实现辅助声明，公理允许列表未改变。已复核关键新定理公理依赖。额外运行了工作区的 check_phase_transfer.py、check_joint_entry.py、check_portal_mass.py 和 check_joint_blocks.cpp。有限检查不验证无限密度命题。

## 联合终点补录

[JointEntryMass](../../Proofs/JointEntryMass.lean) 将 JointEntry 的首次条件与计数接通。indicatorSum 对奇源和正切点时钟证明终点指示量是首次新增量之和。weightedEntries 允许固定自然数权重，要求候选范围内偶源权重为零。exactEntries 取单位奇源权重，要求主线终点时钟前至少一次奇输入，以避开 exactCount 在零奇步数时的空词约定。选择不连续的首次时刻时仍应逐项求和。
