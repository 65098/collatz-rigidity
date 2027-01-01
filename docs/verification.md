# 复现证明路径

[English verification guide](../VERIFY.md) · [GitHub Actions](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml)

## 下载与环境自检

建议使用 Linux x86-64，CI 使用 Ubuntu 24.04。安装 [elan](https://github.com/leanprover/elan#installation)，将其 `lean` 和 `lake` 加入 PATH。还需要 Bash、Python 3.11+、Git、GNU coreutils、diffutils、awk、xargs、flock（util-linux）、支持并行下载和 `--remove-on-error` 的 curl、tar 和 zstd。工具链之外预留约 8 GB 以及临时编译空间。

### 路径一 · 解压发行包

从 [v0.2.2 发布页](https://github.com/65098/collatz-conjecture/releases/tag/v0.2.2) 把指定的压缩包和 `SHA256SUMS` 放入同一目录。下面的校验值仅适用于上传的同名附件，GitHub 自动生成的 [Source code ZIP](https://github.com/65098/collatz-conjecture/archive/refs/tags/v0.2.2.zip) 另行打包。

```bash
grep -F '  collatz-conjecture-v0.2.2.tar.gz' SHA256SUMS | sha256sum -c - &&
tar -xzf collatz-conjecture-v0.2.2.tar.gz &&
cd collatz-conjecture-v0.2.2
```

若已解压，直接进入含有 `lean-toolchain` 和 `verify_path.sh` 的目录。请记录版本标签和压缩包摘要。无需 `.git` 或执行 `git init`，下载依赖仍需 Git 命令。

### 路径二 · 克隆同一标签

```bash
git clone --depth 1 --branch v0.2.2 https://github.com/65098/collatz-conjecture.git
cd collatz-conjecture
git rev-parse HEAD
```

记录提交号。希望跟踪开发版时，将命令中的 `v0.2.2` 换为 `main`。

### 两条路径共用的检查

```bash
lean --version
bash scripts/doctor.sh
python3 scripts/check_docs.py
python3 scripts/module_atlas.py --check
```

最后两项检查在 Git 检出目录读取跟踪清单，在干净的解压目录扫描本地文件并跳过构建目录。请将个人笔记放在解压目录之外。

后续命令均在源码根目录运行。`lean --version` 首次可能通过 elan 下载锁定版本。[环境自检](../scripts/doctor.sh) 仅检查本机工具、平台和编译器，显示磁盘空间，不联网、不下载、不检查证明。

## 复用与源码核验

[导入示例](imports.md)可在构建对应论文后复核。运行 `bash scripts/verify_source.sh PaperII` 可在隔离目录从项目源码重建第二篇论文及其项目依赖，仍复用锁定的 Mathlib 对象。全项目源码路径需另行运行，详见[源码说明](source-check.md)和[各项 CI 范围](checks.md)。

## 单篇论文

在根目录运行 `lake build PaperI`、`lake build PaperII` 或 `lake build PaperI PaperII`。这些自定义 Lake 目标会编译相应论文及所需核心模块，复用外部对象并检查[证明依赖图](graphs/README.md)。并发请求会串行执行，避免同时写入共享缓存。单篇入口无需先编译另一篇论文。

整条命令必须以退出码 0 结束。第一篇应看到 `Paper I audit passed` 和 `PaperI graph:`，第二篇应看到 `Checking PaperII/lean`、模块通过汇总和 `PaperII graph:`。单独运行 `lake build` 仅构建默认核心库。

## 完整证明路径

从干净的检出目录复核两篇论文和补证，运行

```bash
bash verify_path.sh
```

两篇论文的依赖图检查后还应看到 `Checking Supplements`、最后的 `PASS … modules` 和退出码 0。单个模块显示 PASS 仅表示该步骤成功。内存有限时用 `JOBS=1 ACCEPT_JOBS=1 LEAN_NUM_THREADS=1 bash verify_path.sh`。首次运行需要访问 GitHub 和 Mathlib 官方缓存。后续运行复用通过校验的对象。默认使用根目录 [lean-toolchain](../lean-toolchain) 锁定的 4.30.0-rc2，脚本还校验编译器提交。

## 这条命令会做什么

1. 检查 Snapshot、[桥接输入](../scripts/bridge.sha256)、[论文](../PaperI/sources.sha256) 和 [补证](../Supplements/sources.sha256) 清单。模块清单与论文哈希在进入各阶段时检查。
2. [恢复脚本](../scripts/restore_objects.sh) 读取独立分支 [lean-cache-430rc2](https://github.com/65098/collatz-conjecture/tree/841ecbc86f0f366203ebbd28662f03d78d1909f7) 上的固定提交。分片按文件名顺序拼接成 tar.zst，校验 SHA-256 后解包。包内包含路径所用的 External 对象、Mazur 依赖、补充的 Mathlib 对象及许可文件。其余依赖使用 [Mathlib 缓存清单](../scripts/mathlib.sha256) 逐个核验后交给 leantar。加载前再校验[对象清单](../scripts/objects.sha256)。
3. [路径脚本](../scripts/verify_supplements.py) 从 Supplements 的导入关系选取核心模块，交给 Lake 构建。External 的 FloorLadder 与 ResidueBudget 和 Snapshot 中的同名文件内容不同，此处优先采用已核验的 External 对象。
4. 编译 Paper I 的 14 个模块，连同 5 个预编译的 TreeSidon 前置模块一起审计。核对[第二篇论文](../PaperII/README.md)的 PDF、LaTeX 和源码清单。在独立临时目录按依赖顺序分别编译 Paper II 的 68 个模块和补证，合并导入后检查定理的传递公理。允许 propext、Classical.choice 和 Quot.sound。
5. [Actions](../.github/workflows/lean.yml) 分开运行两篇论文的 Lake 目标并测试导入，第一篇任务还用 `bash verify_path.sh Supplements` 复用已核验的第一篇论文对象并检查剩余补证。日志中的最终 PASS 包含编译器生成的定理，不能当作独立数学结果的数量。

## 信任边界和故障处理

预编译对象由项目维护者提供。哈希检查保护已固定的内容，无法替代外部源码独立重建，也无法判断一个命题是否忠实表达原稿。请结合[数学复核](../Supplements/README.md) 阅读。普通 PR 不需要运行历史全库重建脚本。

- **工具链不匹配**　检查 PATH 和 `lean --version`。若设置了其他版本的 `ELAN_TOOLCHAIN` 或 `DENSITY_LEAN_BIN`，先取消覆盖再运行。
- **下载中断**　查看报错文件名。将损坏的下载移到备份目录，再次运行入口。下载位于 `.lake/downloads`。
- **对象不符**　保留旧目录供追查，将 `.lake/proof-inputs` 改名并重跑。不要通过改写哈希强行放行。
- **源码不符**　重新解压同版源码包，或核对 Git 差异和锁定的依赖版本。变更桥接源码须由维护者同步发布匹配对象。
- **数学结论有疑问**　从 [MainRoute](../Supplements/MainRoute.lean) 追踪前提，或使用[数学问题模板](../.github/ISSUE_TEMPLATE/math.md) 提供精确声明和反例。

固定版本的来源记录见[迁移记录](history/MIGRATION.md)、[第三方说明](../ThirdParty/Mazur/README.md) 和 [External](../External/README.md)。后两者中涉及从源重建的指令用于依赖维护。
