# 研究文档目录

[项目首页](../README.md) · [复现指南](verification.md) · [数学复核](../Supplements/README.md) · [English](README.en.md)

反证主线见[从正下密度到有限图计数](contradiction-route.md)。初次阅读可先看[成果表](../RESULTS.md)、[研究路线](../ROADMAP.md)和[开放问题](../OPEN_PROBLEMS.md)。要复核单篇论文，请从[运行指南](../VERIFY.md)选择目标。下方专题笔记和历史审计保留各阶段的研究假设、工具链版本和统计口径，具体声明以当前版本的 Lean 源码为准。

[模块地图](atlas.md) · [导入论文定理](imports.md) · [CI 核查范围](checks.md) · [从源码复核](source-check.md) · [学术引用](citing.md)

## 论文

[英文研究介绍](research.md) · [证明依赖图与数据](graphs/README.md) · [独立复核指南](review.md) · [第二篇第 4 节的低位分布与同步](low-bits.md)

- [第一篇 · 同终点反像树中的乘法刚性](../PaperI/README.md)
- [第二篇 · 考拉兹反像树的渐近乘法结构](../PaperII/README.md)

## 研究导航

- [Collatz Research · 考拉兹形式化研究](overview/RESEARCH_GUIDE.md)
- [形式化进度与后续任务](overview/STATUS.md)
- [模块与显式定理声明](overview/MODULES.md)
- [公开定理的覆盖范围与剩余问题](overview/PUBLIC_COVERAGE.md)
- [公开研究与单周期倒数矩](overview/PUBLIC_TRANSFER.md)

## 定义与证明审计

- [论文、形式化声明与收敛条件对照](audits/RESEARCH_LINKS.md)

- [统一工程审计 · 2026-12-28](audits/AUDIT.md)
- [从考拉兹猜想反查证明链](audits/AUDIT_CHAIN.md)
- [定义一致性审计](audits/AUDIT_DEFINITIONS.md)
- [数学语义与边界审计](audits/AUDIT_SEMANTICS.md)
- [四臂联合容量与公开结果核查](audits/JOINT_CAPACITY_REVIEW.md)
- [发布候选审查](audits/RELEASE_AUDIT.md)
- [审计后修复与增量验证](audits/RISK_FIXES.md)
- [数学语义审计 · 2026-12-29](audits/SEMANTIC_AUDIT.md)
- [核心定理的条件、语义和边界](audits/SEMANTIC_CORE.md)
- [External 中间定理的语义抽查](audits/SEMANTIC_EXTERNAL.md)
- [最终归约的语义审计](audits/SEMANTIC_TARGETS.md)

## 版本迁移与阶段记录

- [单版本迁移与复验记录](history/MIGRATION.md)
- [原工作区笔记索引](history/NOTES.md)
- [2026-12-29 阶段收束](history/PAUSE_2026_12_29.md)
- [12 月 29 日研究整理与选题](history/RESEARCH_MAP_1229.md)
- [12 月底的公开稿件与本项目的证明接口](history/DECEMBER_CROSSINGS.md)
- [近临界切点与有限首落](history/SHELL_PROGRESS.md)

## 轨道最低点与重启

- [同一有限时钟中的最低点与合流类](floors/FLOOR_ATOM_CLASS.md)
- [首落表的量词、反例和可压缩部分](floors/FLOOR_AUDIT.md)
- [全前缀约束给出的临界熵估计](floors/FLOOR_BALLOT.md)
- [永久最低点分布及逐类出口的精确收支](floors/FLOOR_FLOW.md)
- [逐类出口和永久离开的速度](floors/FLOOR_RAY.md)
- [固定高度首落的相对距离估计与平方根期限](floors/FLOOR_RESTART.md)
- [真实出口附近的慢记录和高度代价](floors/FLOOR_SLOW.md)
- [全部永久最低点共用的时钟预算与分量谱](floors/FLOOR_SPECTRUM.md)
- [任意两层间的出口质量比较](floors/FLOOR_TRANSFER.md)
- [全轨道最低值的首次到达时间与反例密度](floors/MINIMUM_CLOCK.md)
- [首次接入的幂次尾界](floors/RECORD_INPUT.md)

## 时钟、窗口与首次落点

- [同壳真实首落的对数放大](clocks/BALANCED_LANDING.md)
- [限制除二指数、双时钟与实际旁支](clocks/CAP_CLOCKS.md)
- [固定双时钟的剩余类排除与排序障碍](clocks/CLOCK_RESIDUES.md)
- [整壳到固定低区的有限期限](clocks/DEADLINE_ENTROPY.md)
- [首次接入的最小来源与加权幂和](clocks/ENTRY_HEIGHT_MOMENT.md)
- [真实首次下降的联合分布与精确时间层](clocks/FIRST_ENTRANCE_TRANSPORT.md)
- [初始调和质量的去向、根节点平均与两类缺口](clocks/INITIAL_RETENTION.md)
- [移动晚期观察与单时刻高度](clocks/LATE_HEIGHT.md)
- [同一截止时间内的两轮下降与首次落点权重](clocks/RAPID_DESCENT.md)
- [有向穿越、低位损耗与双侧定位](clocks/SIGNED_WINDOW.md)
- [短窗口中逐层去重落点的统一下界](clocks/SYRACUSE_WINDOW.md)

## 密度、调和和与谱

- [公开上界与本地落点估计](density/DENSITY_COMPARISON.md)
- [调和终点全表的一范数分解](density/HARMONIC_FULL.md)
- [同一时钟的任意线性名单与分量质量谱](density/HARMONIC_PROFILE.md)
- [反例密度的有限图上界与极限](density/NET_DENSITY.md)
- [三进制单周期倒数矩的集中部分](density/PERIOD_CONCENTRATION.md)
- [有限奇步图的最小残差与 1 的入口](density/PROFILE_RESIDUAL.md)
- [跨深度原像计数与实际终点的倒数和](density/RESIDUE_HARMONIC.md)
- [共振能量迁移：移动坐标、反模型和必须发生的有向变化](density/RESONANCE_TRANSFER.md)
- [Plasma 双尺度计数、Long 反链与首次接入尾界](density/SPECTRUM_CAPACITY.md)
- [限时命中率、增长模数与短区间方差](density/TIMED_DENSITY.md)
- [不变二染色的逐位方差（纸笔）](density/ZERO_ONE_SHELL.md)

## 计数、容量与流量

- [补偿起点与到达 1 的前驱之间的跨尺度协方差](counting/COMPENSATION_COVARIANCE.md)
- [竞争词计数的 Lean 接口](counting/COMPETITION.md)
- [由首次落点到更小终点的未认证计数](counting/FLUX_BOUNDS.md)
- [仿射族同步合流与终点倒数和](counting/FUSION_BOUND.md)
- [定量合流、早期时钟的限制和局部收敛比例](counting/FUSION_RATE.md)
- [从有限时限的奇数计数到短区间方差](counting/GRID_VARIANCE.md)
- [移动高度上的首次落点权重上界](counting/LOAD_BOUND.md)
- [二倍扩图中的旧分量、新连接点和首次越界](counting/MERGER_LOSS.md)
- [多轮余数选择：联合误差、等时预测下界与低位首落](counting/MULTIROUND_COLUMNS.md)
- [相邻门槛谱、对数误差与首次合流](counting/PLASMA_COUNTS.md)
- [Plasma 数字擦除定律与二倍壳最高位的精确分配](counting/PLASMA_ERASURE.md)
- [前缀传递的单点检验与最优方差余项](counting/PREFIX_GRADIENT.md)
- [精确自然密度与单个连通分量的整数上界](counting/SCALE_COMPONENT.md)
- [有向和的反号配对、奇步分层和低位合并](counting/SIGNED_PAIRING.md)
- [首次落点的统一稀疏性估计](counting/STREAM_BOUND.md)
- [首次越界计数的临界等式](counting/WORD_BALANCE.md)

## 反像树与乘法刚性

- [模 3 前驱与跨层质量的非负分解](trees/TREE_RECOVERY.md)
- [同终点乘积唯一性与兄弟分支的相对质量](trees/TREE_SIDON.md)
- [从有限词表控制最后一次越界](trees/UNIT_FINITE_CUT.md)
- [从单位下界到任意时差的首次接入预算](trees/UNIT_PACKING.md)
