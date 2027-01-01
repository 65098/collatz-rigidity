# Multiplicative rigidity in Collatz preimage trees with a common target

[English overview](../docs/research.md) · [Dependency graphs](../docs/graphs/README.md) · [Review guide](../docs/review.md)

Verify this paper with `lake build PaperI` at the repository root. External objects are reused.

[![Proof paths](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml)

65098, 29 December 2026. This directory contains main.pdf and main.tex. Run `tectonic main.tex` from that directory. Section 7 maps the statements to declarations.

From the repository root, run

```sh
bash verify_path.sh
```

The workflow checks fourteen Paper I modules against five precompiled TreeSidon prerequisites. See the [verification guide](../docs/verification.md).

Formal results include the mixed-depth pair theorem, its count, the nonunit family, a size lower bound, the explicit cubic estimate and a finite weighted inequality. The general higher-order argument, asymptotic deductions and countable application have mathematical proofs only. These results do not settle the Collatz conjecture.

## Attribution and reuse

[Multiplicative rigidity in Collatz preimage trees with a common target](https://github.com/65098/collatz-conjecture/tree/main/PaperI) © 2026 65098. The manuscript (main.tex and main.pdf) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Full terms](CC-BY-4.0.md). Credit the author, link to the source and license, and indicate changes. Original Lean code and verification scripts use the [MIT license](../LICENSE). Third-party rights are unchanged.
