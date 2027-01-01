# 统一工程审计 · 2026-12-28

下文保留初审基线。最新结果见[修复记录](RISK_FIXES.md)。初审对象为 CollatzResearch 目录，固定 Lean 4.19.0。没有新增数学证明，没有改动原始 Lean 或 Snapshot。核对了 75 份快照及 17 个 Proofs 模块。加上统一入口，共 93 个项目模块。审计开始时父目录的 PhaseTransfer.lean、PooledCertificate.lean 在工程之外，按暂停新增证明的要求不导入，结论不覆盖这些文件或之后的其他会话产出。

## 1. 初审中的证明完整性与修复

| 检查发现 | 处理 |
|---|---|
| 入口漏导入已有的 Proofs.PoolBridge，原 scripts/verify.sh 的清单对比确实失败 | 补回导入，纳入统一构建和公理审计 |
| 原审计从定理出发，孤立定义中的占位依赖可能漏检 | [Audit.lean](../../Audit.lean) 从安全声明逐一检查传递公理依赖，对所有本地公理报错 |
| 源文件、Lake roots、入口及实际加载模块曾分开维护 | [scripts/audit_index.py](../../scripts/audit_index.py) 与 [scripts/verify.sh](../../scripts/verify.sh) 核对清单及模块目录。目录不一致时返回错误 |
| 模块目录缺少近期成果，竞争词进度仍称不支持负成本 | 刷新 [docs/overview/MODULES.md](../overview/MODULES.md)、[docs/overview/STATUS.md](../overview/STATUS.md) 和 [docs/counting/COMPETITION.md](../counting/COMPETITION.md) |
| 缓存与有限边界复查不便 | 新增 [隔离重建](../../scripts/clean_verify.sh) 和 [接口回归检查](../../scripts/audit_examples.py) |

共审查 2,906 个声明，其中 2,458 个为定理声明，包含编译生成的辅助证明。显式具名定理有 649 个，源码另有 13 个 example。未发现本地公理或超出 propext、Classical.choice 和 Quot.sound 的安全声明公理依赖。源码检查未发现 sorry、admit、native_decide 或手写 unsafe。用临时模块分别注入本地公理、含 sorry 的未使用定义、手写 unsafe 定义，审计均拒绝。测试模块未进入工程。

Lean 4.19.0 生成的 500 个不安全实现辅助声明单独排除，其中 213 个以 _cstage1 结尾、251 个以 _cstage2 结尾、36 个以 _unsafe_rec 结尾。直接对这些实现收集依赖会误报 lcUnreachable。例外只适用于这些尾名的非定理不安全或 partial 声明，未扩大允许公理集。这是对当前工具链和受审源码的检查，不是针对恶意元程序的隔离机制。

## 2. 定义一致性

见[定义审计](AUDIT_DEFINITIONS.md)。不同模块对起点和时长的参数顺序不同。有限比较覆盖 64 个起点与 13 个深度。已纳入本地和 CI 调用的 scripts/verify.sh，不据此宣称所有映射已形式化互证。

## 3. 条件和依赖

运行 bash scripts/verify.sh 后，.lake/audit/theorems.tsv 提供定理全名、源码行号、外层命题参数计数和项目内引用。每行沿类型和证明项中的引用经过辅助声明，遇到具名定理即停止。继续查相应行可反向追踪。原始引用见 .lake/audit/declarations.tsv。此图不包含笔记中的外部结果，也不代表所有数学归约。

649 个具名定理中，484 个含有外层命题参数。计数通过 forallTelescope 和 isProp 取得，包含箭头前提。零个此类参数也可能是等价式、否定式或内部含前提的命题。不能据此将其余 165 个解释成无条件解决研究目标。

## 4. 数学语义

[语义审计](AUDIT_SEMANTICS.md) 对 Proofs 中 17 个模块及快照关键接口进行了人工复查。关键边界包括等时覆盖不保证原轨道同高度安全、缩放因子 C 可为零、有限截断的分母不同。数值抽查和这些复查不替代全部源码逐条独立复证。

## 5. 最终目标

[证明链审计](AUDIT_CHAIN.md) 从两种等价判据与高度路线反查。两个全称输入尚缺，固定区间稳定性没有随尺度统一的速率。反例前缀正下密度转为稀疏壳层下界还需额外计数论证。没有将这些开放步骤设为公理。

## 6. 复现

在工程根目录运行 bash scripts/verify.sh，再运行 bash scripts/clean_verify.sh。后者在不复制 .lake、.git、编译产物的临时副本中构建，清除继承的 Lean 搜索路径。使用本机同一工具链，不是独立内核复核。首次干净重建出现 23 条来自七个快照模块的实验性 grind 警告。保留原文且不屏蔽警告。未运行远程 GitHub Actions。
