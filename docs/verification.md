# 复现证明路径

## 单篇论文

安装下列环境并确保 util-linux 提供的 flock 可用。在根目录运行 `lake build PaperI`、`lake build PaperII` 或 `lake build PaperI PaperII`。这些自定义 Lake 目标会编译相应论文及所需核心模块，复用外部对象并检查[证明依赖图](graphs/README.md)。并发请求会串行执行，避免同时写入共享缓存。单篇入口无需先编译另一篇论文。

## 完整证明路径

在 Linux x86-64 上准备 elan、Python 3.11+、Git、GNU coreutils、curl、tar 和 zstd。使用干净的检出目录，预留 Lean 工具链之外约 8 GB 空间。运行

```bash
bash verify_path.sh
```

内存有限时用 `JOBS=1 ACCEPT_JOBS=1 LEAN_NUM_THREADS=1 bash verify_path.sh`。首次运行需要访问 GitHub 和 Mathlib 官方缓存。后续运行复用通过校验的对象。默认使用根目录 [lean-toolchain](../lean-toolchain) 锁定的 4.30.0-rc2，脚本还校验编译器提交。

## 这条命令会做什么

1. 检查 Snapshot、[桥接输入](../scripts/bridge.sha256)、[论文](../PaperI/sources.sha256) 和 [补证](../Supplements/sources.sha256) 清单。模块清单与论文哈希在进入各阶段时检查。
2. [恢复脚本](../scripts/restore_objects.sh) 读取独立分支 [lean-cache-430rc2](https://github.com/65098/collatz-conjecture/tree/841ecbc86f0f366203ebbd28662f03d78d1909f7) 上的固定提交。分片按文件名顺序拼接成 tar.zst，校验 SHA-256 后解包。包内包含路径所用的 External 对象、Mazur 依赖、补充的 Mathlib 对象及许可文件。其余依赖使用 [Mathlib 缓存清单](../scripts/mathlib.sha256) 逐个核验后交给 leantar。加载前再校验[对象清单](../scripts/objects.sha256)。
3. [路径脚本](../scripts/verify_supplements.py) 从 Supplements 的导入关系选取核心模块，交给 Lake 构建。External 的 FloorLadder 与 ResidueBudget 和 Snapshot 中的同名文件内容不同，此处优先采用已核验的 External 对象。
4. 编译 Paper I 的 14 个模块，连同 5 个预编译的 TreeSidon 前置模块一起审计。核对[第二篇论文](../PaperII/README.md)的 PDF、LaTeX 和源码清单。在独立临时目录按依赖顺序分别编译 Paper II 的 67 个模块和补证，合并导入后检查定理的传递公理。允许 propext、Classical.choice 和 Quot.sound。
5. [Actions](../.github/workflows/lean.yml) 先运行双论文 Lake 目标，再用 `bash verify_path.sh Supplements` 复用已核验的第一篇论文对象并检查剩余补证。日志中的最终 PASS 包含编译器生成的定理，不能当作独立数学结果的数量。

## 信任边界和故障处理

预编译对象由项目维护者提供。哈希检查保护已固定的内容，无法替代外部源码独立重建，也无法判断一个命题是否忠实表达原稿。请结合[数学复核](../Supplements/README.md) 阅读。普通 PR 不需要运行历史全库重建脚本。

- **下载中断**　查看报错文件名。将损坏的下载移到备份目录，再次运行入口。下载位于 `.lake/downloads`。
- **对象不符**　保留旧目录供追查，将 `.lake/proof-inputs` 改名并重跑。不要通过改写哈希强行放行。
- **源码不符**　核对 Git 差异和锁定的依赖版本。变更桥接源码须由维护者同步发布匹配对象。
- **数学结论有疑问**　从 [MainRoute](../Supplements/MainRoute.lean) 追踪前提，或使用[数学问题模板](../.github/ISSUE_TEMPLATE/math.md) 提供精确声明和反例。

固定版本的来源记录见[迁移记录](history/MIGRATION.md)、[第三方说明](../ThirdParty/Mazur/README.md) 和 [External](../External/README.md)。后两者中涉及从源重建的指令用于依赖维护。
