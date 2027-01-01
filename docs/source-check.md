# Rebuilding the proof dependencies from source

[Routine verification](../VERIFY.md) · [Import examples](imports.md) · [Source driver](../scripts/verify_source.sh)

The routine path trusts precompiled project dependencies after matching their checksums.
For a second check, the commands below build in a fresh temporary directory without
loading the project's binary archive or reusing a previous Lake build.

## Choose a scope

Use a clean checkout or a fresh extraction of the source release. Follow the
[Linux installation steps](../VERIFY.md) first, including `lean --version` in
the repository root. Allow roughly 10 GB of temporary disk space beyond Lean
for a full run. Keep the temporary directory outside the checkout.

| Scope | Run from the root | Successful final line |
| --- | --- | --- |
| Paper II and its project dependencies | `bash scripts/verify_source.sh PaperII` | `Source check passed: PaperII` |
| Core, all scheduled External modules, both papers and supplements | `bash scripts/verify_source.sh` | `Source check passed: all` |

Require exit code zero. Save the log and commit hash with any verification report.
The [push workflow](../.github/workflows/lean.yml) includes the first scope.
The [separate full workflow](../.github/workflows/source.yml) requires a manual run.
A green push badge makes no claim about the full workflow. Rebuilding Paper I
alone would already involve over a thousand External modules. Use the full
command for its source check.

## Inputs and isolation

- In Git, the driver copies the working-tree contents of tracked files. Untracked
  edits are excluded. Outside Git, it copies the extracted tree except for
  caches, Git metadata and release output. Use a clean source tree in either case.
- Both checks use Lean and Lake from [lean-toolchain](../lean-toolchain) and the
  official [Mathlib archive manifest](../scripts/mathlib.sha256). Each archive
  is checked before extraction. Existing `.lake/downloads/*.ltar` files may supply
  matching archives. Missing files come from the Mathlib cache.
- The [Paper II helper](../scripts/source_paper2.py) follows the project's imports,
  runs Lake for the core dependencies, then compiles and audits the required
  External modules. The [paper checker](../scripts/verify_supplements.py) builds
  the manuscript modules, checks theorem axioms and compares the dependency graph.
- The full run also obtains [pinned source archives](../External/archives.sha256)
  from ProofAtlas and GitHub. Only the named source archives may be copied from
  `.lake/density`, with digest checks by [prepare.py](../External/prepare.py).
  The driver invokes [verify_full.sh](../scripts/verify_full.sh) with `--resume`
  **inside the fresh directory only**, after confirming there are no upstream
  build, local bridge or External output directories. This skips a second download.
  Missing Mathlib additions are compiled from pinned sources. The run rebuilds the
  assembled upstream development, local bridges and External proofs, runs the
  core and semantic checks, rebuilds Paper I including TreeSidon, and checks
  Paper II and the supplements via the final verifier.
- Source checks discard their outputs. For persistent import wrappers and example
  files, use the [normal import procedure](imports.md). The full run can take hours.
  Reduce `JOBS`, `ACCEPT_JOBS` and `LEAN_NUM_THREADS` on smaller machines.

## What remains trusted

These checks still trust the toolchain, official Mathlib dependency cache,
source pins and build tools. They do not perform a separate kernel replay or
establish byte-for-byte correspondence to the published project cache. The
mathematical hypotheses still need [human review](review.md).

**中文说明**　两种命令均隔离构建，不加载项目预编译包。第一种重建第二篇论文的项目依赖，第二种覆盖核心工程、外部证明、两篇论文和补证。两者仍复用按哈希校验的官方 Mathlib 缓存。全量流程单独手动触发，常规 CI 的通过状态不代表全量流程已经通过。
