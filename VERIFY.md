# Reproduce the Lean checks

[中文指南](docs/verification.md) · [Paper I](PaperI/README.md) · [Paper II](PaperII/README.md) · [Proof graphs](docs/graphs/README.md) · [CI runs](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml)

For a first review, choose **one paper**. Each target works in a clean release extraction or clone
and checks its own declarations and dependency graph. A successful run does
not establish the Collatz conjecture.

## Get the sources and toolchain

Use Linux x86-64 (CI uses Ubuntu 24.04). Allow about 8 GB of free space
**in addition to Lean**, plus temporary build space. Use Bash, Python 3.11+,
Git, GNU coreutils, diffutils, awk, xargs, flock (util-linux), curl with
parallel downloads and `--remove-on-error`, tar and zstd.
Install [elan](https://github.com/leanprover/elan#installation) and make its
`lean` and `lake` commands available on PATH.

### Option A · Release archive

From [v0.2.2](https://github.com/65098/collatz-conjecture/releases/tag/v0.2.2)
download the named archive and `SHA256SUMS` to the same directory.
The checksum below applies to the uploaded archive. GitHub's automatically
generated [Source code ZIP](https://github.com/65098/collatz-conjecture/archive/refs/tags/v0.2.2.zip) has separate packaging.

```bash
grep -F '  collatz-conjecture-v0.2.2.tar.gz' SHA256SUMS | sha256sum -c - &&
tar -xzf collatz-conjecture-v0.2.2.tar.gz &&
cd collatz-conjecture-v0.2.2
```

If already extracted, start in the directory containing `lean-toolchain`
and `verify_path.sh`. Record the tag and the archive digest. No `.git`
directory or `git init` is required. The Git executable is still needed
to fetch dependencies.

### Option B · Clone the same tag

```bash
git clone --depth 1 --branch v0.2.2 https://github.com/65098/collatz-conjecture.git
cd collatz-conjecture
git rev-parse HEAD
```

Record the commit. To review current development, replace `v0.2.2` with `main`.

### Both routes · Preflight

```bash
lean --version
bash scripts/doctor.sh
```

Run all subsequent commands from the source root. With elan, `lean --version` can download the [pinned toolchain](lean-toolchain).
Expect Lean 4.30.0-rc2 at commit `3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc`.
The [doctor](scripts/doctor.sh) checks local prerequisites offline and prints
disk space. It does not fetch dependencies, validate caches or check proofs.

## Choose a check

| Scope | Command | Look for in the log |
| --- | --- | --- |
| Paper I | `lake build PaperI` | `Paper I audit passed` and `PaperI graph:` |
| Paper II | `lake build PaperII` | `Checking PaperII/lean`, module summary and `PaperII graph:` |
| Both papers | `lake build PaperI PaperII` | Both graph summaries |
| Both papers and supplements | `bash verify_path.sh` | Both graphs, then `Checking Supplements` and a final `PASS … modules` |
| Default core library only | `lake build` | Lake build success |

**Require exit status 0** for the entire command. A single module's PASS is
an intermediate result. Counts include generated declarations. Paper targets
serialize access to shared caches. Run the shell verifier separately.

The first paper or full-path run needs GitHub and the Mathlib cache
(`lakecache.blob.core.windows.net`). Subsequent runs reuse checked inputs.
To run the cached proof portion of the [CI workflow](.github/workflows/lean.yml) in separate stages, run

```bash
python3 scripts/check_docs.py &&
python3 scripts/module_atlas.py --check &&
lake build PaperI PaperII &&
bash verify_path.sh Supplements
```

The first two checks read tracked paths in a Git checkout and the extracted
files in a release directory, skipping build outputs. Keep a clean extraction
to avoid including unrelated local notes. The final stage requires a matching Paper I build. For a standalone review of
all three groups, use `bash verify_path.sh` without a scope.

## Reuse or rebuild

[Check a downstream Lean file](docs/imports.md) after building the corresponding paper. For an isolated rebuild of Paper II without the project object cache run `bash scripts/verify_source.sh PaperII`. See the [source guide](docs/source-check.md) and [CI job table](docs/checks.md) for the larger manual scope and the separate manuscript checks.

## What is trusted

The [verifier](verify_path.sh) checks source manifests and builds the required
core imports. It checks the paper modules and supplements against precompiled
dependencies. Paper I includes five precompiled TreeSidon prerequisites in
its audit. The audits permit `propext`, `Classical.choice` and `Quot.sound`.
See the [proof graphs](docs/graphs/README.md) for declaration dependencies.

[Restoration](scripts/restore_objects.sh) uses a [fixed Git commit](https://github.com/65098/collatz-conjecture/tree/841ecbc86f0f366203ebbd28662f03d78d1909f7)
and [Mathlib hashes](scripts/mathlib.sha256). The [object manifest](scripts/objects.sha256)
pins the restored files, including External and Mazur dependencies. Hashes
check identity against the checkout. Reviewers still trust the supplied
binaries and the toolchain. The full proof path does not rebuild all external
sources or check that each Lean statement matches the mathematical prose.
See [maintenance tools](scripts/README.md) for other build scopes.

## Troubleshooting

- **Unexpected Lean build** — Check PATH and `lean --version` in the root.
  Unset `ELAN_TOOLCHAIN` and `DENSITY_LEAN_BIN` if they override the pin.
- **Download failed** — Check access to both hosts and retry. If a download
  fails its checksum, move the named file under `.lake/downloads` aside.
  For restored object failures, move `.lake/proof-inputs` aside and retry.
  Preserve failing files for diagnosis. Never edit the manifests to bypass a mismatch.
- **Source mismatch** — Retry in a fresh extraction of the same archive or check
  `git status --short` and retry in a clean clone of the same commit. Report persistent failures with the failed command,
  commit, Lean version and first error.
- **Memory pressure** — Try
  `JOBS=1 ACCEPT_JOBS=1 LEAN_NUM_THREADS=1 bash verify_path.sh`.
- **Question about a claim** — Include the exact Lean declaration and the
  disputed hypothesis in a [mathematical issue](.github/ISSUE_TEMPLATE/math.md).
