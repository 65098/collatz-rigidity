# 单版本迁移与复验记录

本地迁移基于发布提交 aa82c9506882afbcd17b9620d2859c458058ca8a。迁移先在独立副本验证，再整合到正式工程。历史审计文档中的 4.19 数据保留原日期与口径。

## 输入与差异

CollatzResearch 与发布库的 2,818 份 Lean 源码逐字节一致。采用发布库的 CI、论文署名和许可证。顶层 1,363 份散稿中 1,351 份内容一致，另 12 份只规范化 Q1、Q2、Q3 导入名，详见 evidence/workspace.json。evidence/actions.json 记录旧版 CI，aa82c95 的核心、论文通过，最近一次全量通过为 017c09f。迁移副本未推送。

Lean 4.30.0-rc2 提交 3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc 与 Mazur 组装包和 Mathlib 5450b53e5ddc75d46418fabb605edbf36bd0beb6 的工具链相同。原有压缩包经 External/archives.sha256 核验后重新解包，使用 3,547 份 Mathlib 缓存。Mazur 的 389 个模块从零重放，ReleaseAudit 记录 4,717 个项目声明。

仅两份 Lean 文件有变化。Proofs/Competition.lean 在 excludeLast 的零和分支显式使用 if_neg h 和 Nat.add_zero，移除 External/local_build.py 的临时改写。Audit.lean 改用公开 collectAxioms 并合并依赖集合。定义、定理签名和公理白名单保持不变。

## 验证结果

| 范围 | 结果 |
| --- | --- |
| 核心 scripts/clean_verify.sh | 空目录 441 个构建任务，439 个模块，10,219 个审计声明，9,027 个定理含生成证明，另排除 54 个编译器辅助项 |
| 核心回归 | 2,260 个具名定理，832 次时钟比较、5 项边界检查，11 个壳层 2,047 条记录 |
| External | 279 个桥接输入与核心逐字节一致。2,361 个库和 3 个检查文件完成，27,470 个声明，22,790 个定理 |
| Paper I | 14 个论文模块及 5 个 TreeSidon 前置模块，275 个声明，219 个定理，19 项源文件哈希一致 |
| 数学语义 | 7 项目标检查、核心与外部共 5 个对照、中间命题探针及 214 个选定目标通过。四份输出与旧 External 预检一致 |

只允许 propext、Classical.choice、Quot.sound。各范围有重叠。语义回归仅覆盖编码的条件和检查项，不能代替逐条数学审稿，也不证明考拉兹猜想。

## 复现

在空目录解包后按 README 安装工具链并执行 `bash scripts/verify_full.sh`。此入口依次运行核心、External、论文、四项语义脚本、统一清单校验和本地补证验收。原有 Snapshot、External originals、依赖归档和论文清单均保留。

本地按阶段验收。首次核心失败见 core430.log，修复后一次运行期间脚本被编辑导致 shell 读取失败，以随后空目录 clean430.log 为准。外部依赖通过 External/verify.sh 从头构建，另用 local_build.py 和 scripts/recheck_dependents.py --all --jobs 10 --threads 1 在独立空目录并行重编完整闭包。重复的串行 External 编译已中止，external430.log 仅用于上游记录。以 bridge430.log 和 checked.tsv 为完整外部验证证据。并行产物移至默认 .lake/density 后再次通过 scripts/check_unified.py。未在 GitHub 执行迁移后的工作流。
