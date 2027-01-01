# 工程工具

从仓库根目录运行命令。首次复核见[中文指南](../docs/verification.md)或 [English guide](../VERIFY.md)。日常使用 [verify_path.sh](../verify_path.sh)，它只构建证明路径并复用外部对象。

| 任务 | 命令 | 前置条件 |
| --- | --- | --- |
| 离线检查环境，不下载或构建 | `bash scripts/doctor.sh` | 先用 elan 在根目录运行 `lean --version` |
| 单独复核一篇论文 | `lake build PaperI` 或 `lake build PaperII` | Linux x86-64，首次需要下载依赖 |
| 复核双论文和补证 | `bash verify_path.sh` | 使用校验过的外部对象 |
| 检查文档链接及主题目录 | `python3 scripts/check_docs.py` | 干净解压目录或 Git 检出（新文档请先暂存） |
| 构建并审计全部核心 | `bash scripts/verify.sh` | 锁定的 Lean 工具链 |
| 隔离复验核心 | `bash scripts/clean_verify.sh` | 独立临时目录空间 |
| 刷新[核心索引](../docs/overview/MODULES.md) | `python3 scripts/audit_index.py --update` | 已生成核心审计表 |
| 使用论文定理 | [导入指南](../docs/imports.md) | 已构建对应论文 |
| 测试独立 Lake 工程 | `bash scripts/check_git_consumer.sh` | 使用本地 Git 的当前提交，忽略未提交修改 |
| 隔离重建 | [源码说明](../docs/source-check.md) | 仍复用官方 Mathlib 缓存 |
| 检查模块导航 | `python3 scripts/module_atlas.py --check` | 干净解压目录或 Git 检出 |
| 导出源码包 | `python3 scripts/package.py` | 在干净的检出目录执行，检查 dist 中的清单 |

[历史全库入口](verify_full.sh) 包含外部源码重建，仅供维护依赖时使用。[生成筛表](generate_sieve.py) 会写入 Proofs/ReverseTable.lean，请检查变更并交给 Lean 验证。
