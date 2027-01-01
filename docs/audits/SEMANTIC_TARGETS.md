# 最终归约的语义审计

2026-12-29。本轮覆盖 External 已构建模块。**没有获得无条件的全称收敛证明。** 已找到一项被既有定理无条件排除的旧前提，并验证了几种会让测试永远失败的参数选择。仍开放的充分条件不据此推定为可实现。

## 覆盖范围和解释

[审计脚本](../../scripts/audit_semantic_targets.py) 用 Lean 的 `readModuleData` 扫描 2,361 个桥接模块的 27,470 个声明。以大小写无关的名称后缀 `criterion` 或 `sufficient` 选出 158 项，其中 76 个等价定理、81 个单向定理和 1 个定义。再从定理类型匹配全称正整数收敛目标、`CollatzGoal.FinalBound` 和 `DensityTargets.ZeroLower`，补入 56 项。合并后 214 项均已在 Lean 中重新导入并检查公理，未超出 `propext`、`Classical.choice`、`Quot.sound`。

| 脚本末列 | 数量 | 含义 |
|---|---:|---|
| `iff` | 94 | 最外层参数之后的等价式至少一侧为上述三个目标之一。须先提供参数和额外前提。 |
| `s` | 101 | 其中 44 项结论为全称收敛，38 项为 FinalBound，19 项为 ZeroLower。每条只按该定理声明的方向解释。 |
| `-` | 19 | 12 个局部等价式、6 个中间推论、1 个定义。 |

分类按 Lean 表达式的相等性匹配，不穷举别名、嵌套在合取中的结论或定义展开后才出现的逻辑等价。脚本会输出逐条文件名、完整声明名、是否定理、剥离外层量词后的结论头和分类。公理审计不判定假设是否可满足。以下为针对关键假设的数学复核，未逐一证明全部开放条件的一致性。

## 被排除的前提与边界

1. **固定共享高度的平方区间。** [DensityFloor.square_obstruction](../../External/DensityFloor.lean) 否定原先对所有 c、L 存在 n>L 使 `2*D c*baseBill c (n*n) (2*(n*n)) ≤ n*3^(2*(n*n))` 的断言。取 c=4，n 充分大时 [DensitySquare.absorb](../../External/DensitySquare.lean) 导出被 `DensityFloor.impossible` 排除的 target。旧 `DensitySquare.sufficient` 已退出统一工程。删除前扫描 27,472 条缓存声明，未发现其他声明引用这一项。重编 DensitySquare、DensityRange、DensityFloor 后检查旧名不再存在。这个障碍仅适用于指定参数族，不能外推到 [DensityRange](../../External/DensityRange.lean) 和 [DensityFast](../../External/DensityFast.lean) 中自由选取的 H。
2. **过短的快捷时钟。** 在 [FloorClock](../../External/FloorClock.lean) 中，若最终 d(h)≤h，则 `Test d` 不可能成立。由 x≤2^i·run(x,i)，在壳 [2^h,2^(h+1)) 内至多起点 2^h 能在 h 步内到 1。取 C=2 即冲突。等价方向有独立的时限假设，`equivalence` 要求最终 d(h)≥⌊97(h+2)/20⌋。两条界之间未作推断。
3. **限时奇数计数。** [GridOdd](../../External/GridOdd.lean) 令 M=N·W(r)，只计 2M/3<x<2M 的奇数。映射 x↦⌊x/2⌋ 单射至 [⌊(M+1)/3⌋,M)，故计数至多 ⌊(2M+1)/3⌋。M≥2 时前提要求 D≥3。D=3、M≡1 mod 3 时可漏掉一人。取 M=4、J=7，普通步中 3 和 5 分别在第 7、5 步到 1，7 前 7 步未到 1，恰达 ⌊8/3⌋=2。此例只检验计数，不满足整条归约的所有规模和方差要求。[GridMoment](../../External/GridMoment.lean) 的样本总量至多 N·W(r)，故 N>0 时必须 q≥2。
4. **空集与零系数。** [FloorJoint](../../External/FloorJoint.lean) 取空门槛集会留下整壳，比例为 1。最低门槛取最长时限时还可用 [FloorCollapse.collapse](../../External/FloorCollapse.lean) 化成单表减去命中名单，不能把多表当作独立试验。[FloorBitsInt](../../External/FloorBitsInt.lean) 的 A=1 只检查空区间，仍须对所有正 A 成立。[PortResidualCriterion](../../External/PortResidualCriterion.lean) 的严格不等式强制 l≤r，c=0、l=r、m=0 虽可通过，仍须覆盖每个 c。以上边界在脚本中有 Lean 证明。

## 关键归约链

- **轨道与密度。** [全称目标检查](../../scripts/audit_goal_semantics.py) 将普通奇步 3x+1 与快捷步 (3x+1)/2 的到达性分别核对。0 不到达 1。反例前缀只计 1≤x<N，分母为 N。[ZeroLower](../../External/DensityTargets.lean) 允许每次另选 N>L，但必须覆盖任意倍数 C 和任意下限 L。[ScaleBad.exactRate](../../External/ScaleBad.lean) 给自然密度极限，`criterion` 仍需证明极限≤0。非平凡周期盆地也在反例中。
- **终点支持。** [CoverProgress](../../Proofs/CoverProgress.lean) 按实际到达的终点与奇步数去重，按 3^(d−s) 加权。[Support](../../External/Support.lean) 的标准壳取 N=2^d，限高 2N，分母 3^d。`CentralSupport.center` 计永久不收敛，`window` 计限高未获证，前者不超过后者。上界可以从 window 传给 center，反向需要新的估计。[PooledHit](../../External/PooledHit.lean) 的二元组包含落点和时间，[PooledClock](../../External/PooledClock.lean) 投影到落点时须支付时间跨度。平均分母为 22n+1，含两端。
- **持续窗口。** [FinalGoal](../../External/FinalGoal.lean) 固定 C 后对任意 H 找 T≥H 及 L。每个起点在 [T,T+L] 的每一拍都要通过。L=0 仍检验一拍。T=0 可让零预算通过，不能省去任意晚的要求。[DensityWindowTrim](../../External/DensityWindowTrim.lean) 同时要求截断高度和初始时钟任意大，另需被删比例可和。[GuardClockMeter](../../External/GuardClockMeter.lean) 的高层消失仅针对经筛选的 remain，异常项另付可和费用。
- **联合容量。** [JointCapacityGoal](../../External/JointCapacityGoal.lean) 的 Bound 与 PairBound 彼此等价。逐层超额见证的互推从 n≥2^128 开始。两种上界只给出到 ZeroLower 的充分方向。`half` 至多省一个二进制位，目标指数要扣掉 ⌊89·height(n)/10⁶⌋ 位。不能用固定半数界替代递增节省。
- **预算与方差。** [ActiveWalk.existsBudget](../../External/ActiveReserve.lean)、[ResidueBudget.choose](../../External/ResidueBudget.lean)、[FusePower.available](../../External/FusePower.lean) 各自保证辅助参数存在。FusePower 的 B、q 在 L 前固定。脚本构造 R=L、k=L+1+(B²+50)L²、n=2k²，验证尺度约束相容，未证明 screened 费用界。[GuardTwinFar.criterion](../../External/GuardTwinFar.lean) 为单向充分条件。[StripRectPrice.sufficient](../../External/StripRectPrice.lean) 是谓词定义。[FloorTopHalf.savingCriterion](../../External/FloorTopSaving.lean) 仍需 [Law bad 1 p](../../External/FloorTopLaw.lean)，包含两个不同块在相同低位上的乘积均值趋于 p²，仅有边际密度不够。
- **周期与发散。** [EventualLateLimit](../../External/EventualLateLimit.lean) 排除无重复轨道的判据仍容许周期。[FloorRepeat](../../External/FloorRepeat.lean) 区分无重复和非平凡环两张表。[PeriodFlow](../../External/PeriodFlow.lean) 与 [PeriodDrift](../../External/PeriodDrift.lean) 等价转换的是预算条件，[PeriodDriftEscape](../../External/PeriodDriftEscape.lean) 另需 `PeriodScan.cycles`。与此不同，[HarmonicThin.weak_iff](../../External/HarmonicCriterion.lean) 的统一奇点集合估计确实与全称目标等价，约束包括 1 不在 n 步像中和像大小至多 ⌊n/11⌋。

## 复核

先按工程流程构建 External 桥接模块。在统一工程根目录运行以下命令。若 Lean 已在 PATH 中，首行可省略。

```sh
export DENSITY_LEAN_BIN="$PWD/.lake/tools/lean-4.30.0-rc2-linux/bin"
python3 -B scripts/audit_goal_semantics.py
python3 -B scripts/audit_semantic_targets.py
```

本轮两项均通过。第二项额外检验 13 条边界定理和普通步数值样例。脚本读取现有缓存，不替代从源码重建。
