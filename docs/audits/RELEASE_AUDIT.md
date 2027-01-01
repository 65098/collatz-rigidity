# 发布候选审查

本项目尚无全称收敛证明。历史笔记中“已完成”限于对应定理和当时输入。

## 编译通过仍须辨别的结论

| 项目 | 核对结果 |
|---|---|
| [平方窗口](../../External/DensitySquare.lean) | 已移除的 DensitySquare.sufficient 所需的参数 s 恰是 [square_obstruction](../../External/DensityFloor.lean) 所否定的命题。蕴含成立，但前提不可能满足。仅保留参数、辅助估计及否定该前提的证明。 |
| [出口](../../External/EventualFloorFlow.lean) | exit N x 要求 x<N 且 T x 的永久最低点至少 N。正整数收敛轨道的永久最低点为 1，迫使 x<1。有限时刻的穿越不能验证永久出口。 |
| [逐类判据](../../External/FloorRayTest.lean) | 轨道不单射表示出现重复。非平凡环也会满足它。 |
| [收敛](../../Snapshot/GateTest.lean) | run x 0=x，目标为某步等于 1。[普通步桥](../../External/Density.lean)对接外部定义。 |
| [密度](../../External/DensityTargets.lean) | 任意倍率 C、下限 L 存在 N>L，计数范围为 1≤x<N。不能把存在 N 解读成所有充分大 N。 |
| [窗口](../../External/GuardArmStrip.lean) | 同一起点检查 L+1 次。T=0 可通过零预算，必须保留任意晚的时间量词。 |
| [乘积唯一性](../../External/TreeSidonHeight.lean) | 实测 y=101、d=1、X=269 时 67、101、269 都在集合中，101 使用零步。精确总能量公式是纸笔推论。 |
| [调和判据](../../External/HarmonicCriterion.lean) | n=11、B={27} 时奇步终点为 155，可满足有限名单条件。此例不证明渐近上界。 |

## 复现范围

- 默认推送与 PR 运行核心验证。在 GitHub 手动运行 Lean 工作流并选择 external 才会追加外部重建。线上尚未实跑。
- External 本轮使用已有编译产物全导入。2361 个库模块、27470 个声明，其中 22790 个定理声明含编译生成证明。公理限于 propext、Classical.choice、Quot.sound。另 3 份独立检查文件在完整构建时执行。全导入不能证明缓存与源码逐字一致。
- 核心排除少数非定理实现辅助声明，见 [Audit.lean](../../Audit.lean)。类型和公理检查不验证自然语言解释，也不保证前提可满足。本轮语义检查为抽查。详见[目标回归脚本](../../scripts/audit_goal_semantics.py)。
- [旧审计](AUDIT.md)及[修复记录](RISK_FIXES.md)中的统计是历史快照。

## 导出

执行 `python3 scripts/package.py`，再执行 `(cd dist && sha256sum -c CollatzResearch.tar.gz.sha256)`。源码包排除本机缓存，工作区外的笔记链接保留为文件名。解压后的 CollatzResearch 目录作为仓库根，保留隐藏的 .github 目录。这是发布前的审计记录。当前授权范围见 [README](../../README.md#licensing)。

## 本次实测

从解压的源码包重建核心，439 模块、10127 声明、9003 定理声明通过，1398 个编译器辅助实现排除在外。验证了 832 次时钟比较、5 个边界检查和 2047 条来源记录。另在干净目录复核锁定源码归档与 Mathlib 缓存。

运行 `python3 scripts/audit_goal_semantics.py` 使用完整验证后的环境。若自定义 DENSITY_WORK，建议使用同一绝对路径。相对路径按 External 目录解释。独立定义普通轨道、快捷轨道、反例前缀和闭区间测试，核对六项定理及旧上界不可行性的公理依赖。Python 枚举与 Lean 的整数计量在 (6,0)、(7,0)、(7,1) 上分别同为 5、27、11。小样本用于检测端点和归一化错误。

## 为什么平方窗口失败

旧估计用同一个高度 H=2·2^(n²) 认证深度 n² 到 2n² 的终点。n≥16 时，在从 ⌊7n²/4⌋ 到 2n² 的深度内，中心奇步数 s 已满足 3^s>H。终点至少为 3^s，认证要求从第零步就不超过 H，因此这部分终点即使最终到达 1 也全部记作遗漏。例如在 H=4 时，5→8→4→2→1 收敛，但 5 已经超出高度限制。这个小例子仅说明认证与收敛的区别。

[DensityFloor.lower](../../External/DensityFloor.lean#L25) 和 floor 给出不可避免的累计下界。取 c=4 即可否定“对所有 c 都能在任意晚尺度满足上界”。这只排除了固定高度的这组参数。[DensityRange.amount](../../External/DensityRange.lean) 将 H 独立设为参数，但还须另证所需估计。

## 缓存差异

九个 Fuse 模块在独立目录重新编译。仅 FuseChain 二进制不同，14 个声明的类型和内容均相同。临时副本去掉末尾审计命令可逐字复现旧缓存。直接下游 GridRate 重编后逐字相同。替换这九个模块后全导入与语义回归均通过。未对全部间接下游冷编。

移除前对 2361 个库模块的 27472 条声明扫描，未发现调用 DensitySquare.sufficient 的其他声明。删除后重编 DensitySquare、DensityRange、DensityFloor 并复核全导入。现有缓存复用于其余未变模块。可用 `python3 scripts/recheck_dependents.py DensitySquare --plan` 查看按模块导入关系计算的影响范围，导入同一个文件不代表调用其中每条定理。
