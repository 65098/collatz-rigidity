# Collatz conjecture research in Lean 4

[简体中文](README.zh-CN.md) · [Results](RESULTS.md) · [Open problems](OPEN_PROBLEMS.md) · [Roadmap](ROADMAP.md) · [Download and verify](VERIFY.md)

[![Proof paths](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml)
[![Lean 4.30.0-rc2](https://img.shields.io/badge/Lean-4.30.0--rc2-315b7a)](lean-toolchain)

**The Collatz conjecture remains open.** We study two questions about the 3n+1 map. What multiplicative relations can hold among integers that reach the same odd target? What estimate would force every positive integer to reach 1?

## What has been proved?

| Question | Result and scope | Start here |
| --- | --- | --- |
| Does a product determine its two factors? | Under the height and depth bounds of Paper I, sources coprime to 6 are determined up to order. Allowing multiples of 3 gives an explicit infinite family of collisions. | [Paper I PDF](PaperI/main.pdf) · [Lean statements](PaperI/README.md) |
| How much independence survives those collisions? | In the wide depth bands of Paper II, multiplicative rank per source tends to **2/3** in mean absolute error. The normalized log₂ count of distinct subset products tends to a different constant strictly between 2/3 and 1. | [Paper II PDF](PaperII/main.pdf) · [Lean statements](PaperII/README.md) |
| What would prove convergence? | One fixed budget must work for windows starting arbitrarily late. Lean proves the equivalence for the shortcut map and the implication for ordinary steps. **The budget bound is open.** | [FinalBound](External/FinalGoal.lean) · [MainRoute.fromBound](Supplements/MainRoute.lean) |

**How to read the averages.** Paper II counts each odd source reaching a given target once per target. Each source–target pair has equal weight. The limits require the height regime of Theorem 1.1, with $d\to\infty$, $d/\log Y\to0$ and $d-b\to\infty$. The arbitrary-order product criterion holds on a retained subset and needs no growing width.

The [results index](RESULTS.md) distinguishes formal proofs, manuscript arguments and conditional deductions. For an example of a hypothesis that cannot hold, see the [modular obstruction](Supplements/RightVacuity.lean) and its [review notes](Supplements/README.md).

## Check one paper locally

Use Linux x86-64 with elan, Python 3.11+, Git, curl, flock and zstd. See [setup and ZIP download](VERIFY.md) for prerequisites. The first run downloads the pinned compiler and proof dependencies.

Choose one starting point. For a **release archive**, extract [v0.2.2](https://github.com/65098/collatz-conjecture/releases/tag/v0.2.2), open the directory containing `lean-toolchain` and skip the clone. For a **Git checkout**, use the matching tag.

```bash
git clone --depth 1 --branch v0.2.2 https://github.com/65098/collatz-conjecture.git
cd collatz-conjecture
git rev-parse HEAD
```

From either directory run

```bash
python3 scripts/check_docs.py
python3 scripts/module_atlas.py --check
lean --version
bash scripts/doctor.sh
lake build PaperII
```

Use `lake build PaperI` for the first paper or `bash verify_path.sh` for both papers and the core and supplementary checks. Record the release tag or commit when reporting results. The v0.1.0 snapshot predates Paper II.

**What the badge covers.** [Proof paths](.github/workflows/lean.yml) checks documentation, both paper targets, their [dependency graphs](docs/graphs/README.md) and the remaining verification path. It reuses checksum-pinned external Lean objects. See [what is rebuilt and what is trusted](VERIFY.md).

## Reuse and cite

Use the [Lake dependency guide](docs/imports.md) for `import Collatz.PaperII` from another project. To review the low-bit argument in Section 4, follow the [manuscript-to-Lean map](docs/low-bits.md).

[Verification scopes](docs/checks.md) · [Module atlas](docs/atlas.md) · [v0.2.2 download](https://github.com/65098/collatz-conjecture/releases/tag/v0.2.2) · [Changes](CHANGELOG.md)

### How to cite

Cite the [software version](CITATION.cff) and the relevant paper separately. [BibTeX entries](CITATION.bib) · [Authors, AI disclosures and licensing](docs/citing.md)

## Explore the repository

- [Research guide](docs/research.md) · [Review a theorem](docs/review.md) · [Documentation index](docs/README.md) · [Release history](docs/releases.md)
- [Core proofs](Proofs) · [Snapshot](Snapshot) · [Supplementary proofs and audits](Supplements/README.md) · [External inputs](External/README.md)
- [Experiments](experiments/README.md) · [Maintenance scripts](scripts/README.md) · [Contributing](CONTRIBUTING.md)

## Licensing

- **自有代码 / Original code** — [MIT](LICENSE) covers our original Lean files, scripts and verification tools, including the code in PaperI.
- **论文 / Paper I** — [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) covers the manuscript in [PDF](PaperI/main.pdf) and [LaTeX](PaperI/main.tex). 请署名 65098、注明来源和许可，并说明改动。Give credit to 65098, link to the [source](https://github.com/65098/collatz-conjecture/tree/main/PaperI) and license, and indicate changes. [Legal text](PaperI/CC-BY-4.0.md).
- **第二篇论文 / Paper II** — [CC BY 4.0](PaperII/LICENSE.md) covers the [PDF](PaperII/main.pdf) and [LaTeX](PaperII/main.tex). 请署名 Zhao Lianghuai、注明来源和许可，并说明改动。Credit Zhao Lianghuai, link to the source and license, and indicate changes.
- **第三方材料 / Third-party material** — 原许可及署名继续适用。Third-party terms and notices remain in force, including Apache-2.0 for the [four adapted Mazur modules](ThirdParty/Mazur/README.md). The MIT and CC grants above exclude third-party material.
