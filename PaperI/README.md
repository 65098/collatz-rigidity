# Multiplicative rigidity in Collatz preimage trees with a common target

[![Paper I Lean proofs](https://github.com/65098/collatz-rigidity/actions/workflows/paper-i.yml/badge.svg?branch=main)](https://github.com/65098/collatz-rigidity/actions/workflows/paper-i.yml)

Anonymous manuscript, 29 December 2026. This directory contains main.pdf and main.tex. Run `tectonic main.tex` from that directory. Section 7 maps the statements to declarations.

From the repository root, run

```sh
sha256sum --check PaperI/sources.sha256
bash External/verify.sh
python3 PaperI/verify.py
```

The external build needs the dependencies described in External and network access on first setup. Use Lean 4.30.0-rc2 (commit 3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc). If using a standalone toolchain, set DENSITY_LEAN_BIN to its bin directory.

The paper replay uses the existing external build and recompiles five TreeSidon modules and fourteen paper modules with warnings treated as errors. It checks transitive axioms and writes a source manifest into a fresh directory under .lake/paper1. The included checksums cover those nineteen Lean sources only.

Formal results include the mixed-depth pair theorem, its count, the nonunit family, a size lower bound, the explicit cubic estimate and a finite weighted inequality. The general higher-order argument, asymptotic deductions and countable application have mathematical proofs only. These results do not settle the Collatz conjecture.

## Attribution and reuse

[Multiplicative rigidity in Collatz preimage trees with a common target](https://github.com/65098/collatz-rigidity/tree/main/PaperI) © 2026 65098. The manuscript (main.tex and main.pdf) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Full terms](CC-BY-4.0.md). Credit the author, link to the source and license, and indicate changes. Original Lean code and verification scripts use the [MIT license](../LICENSE). Third-party rights are unchanged.
