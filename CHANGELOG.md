## v0.2.2 · Archive checks, downstream imports and a proof map

- Run documentation and module checks in a clean ZIP or tar extraction without a Git checkout. Git is still used to fetch pinned Lean dependencies.
- Use the [Lake integration guide](https://github.com/65098/collatz-conjecture/blob/v0.2.2/docs/imports.md) to import either paper from a separate project.
- Trace [Paper II, Section 4](https://github.com/65098/collatz-conjecture/blob/v0.2.2/docs/low-bits.md) from biased binary words to missing neighbours. The Lean proof uses a one-sided estimate. The manuscript also states a two-sided limit.

Original proofs and both manuscripts are unchanged. The Collatz conjecture remains open. [Verification and trust boundaries](https://github.com/65098/collatz-conjecture/blob/v0.2.2/VERIFY.md) · [Citation and licenses](https://github.com/65098/collatz-conjecture/blob/v0.2.2/docs/citing.md)

Download the seven uploaded assets together and run `sha256sum -c SHA256SUMS`. The two source archives generated automatically by GitHub are separate downloads.

## v0.2.1 · Manuscript licenses and version alignment

Both manuscripts are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit **65098** for Paper I and **Zhao Lianghuai** for Paper II. Link to the source and license, and indicate changes. The [attribution guide](https://github.com/65098/collatz-conjecture/blob/v0.2.1/docs/citing.md) describes the MIT terms for original code and the separate third-party notices.

The Lake package, software citations and release tag now agree. No mathematical proof, manuscript source or PDF has changed since v0.2.0. **The Collatz conjecture remains open.**

Download all seven uploaded assets into one directory and run `sha256sum -c SHA256SUMS`. [Verification](https://github.com/65098/collatz-conjecture/blob/v0.2.1/VERIFY.md) · [Results](https://github.com/65098/collatz-conjecture/blob/v0.2.1/RESULTS.md)

## v0.2.0 · Two papers and reusable Lean proofs

The first tagged snapshot containing both papers. **The Collatz conjecture remains open.** The proofs of convergence still require an independent bound.

- Paper I gives a mixed-depth multiplicative Sidon criterion and explicit collisions when multiples of three are allowed.
- Paper II studies arbitrary products on retained sets and weighted limits on the original trees, including the multiplicative rank ratio and subset-product exponent.
- Each paper has its own Lean check, example imports, declaration graph and axiom audit. The standard checks reuse pinned dependency objects. Project-source checks are documented separately.
- The research map now includes open problems, a searchable module index, English and Chinese guides and citation files.

Verify the release files with `sha256sum -c SHA256SUMS` in a directory containing all six uploaded assets. Original code uses MIT. The Paper I manuscript uses CC BY 4.0. See the [citation and licensing guide](https://github.com/65098/collatz-conjecture/blob/v0.2.0/docs/citing.md) for Paper II and third-party terms.

[Results](https://github.com/65098/collatz-conjecture/blob/v0.2.0/RESULTS.md) · [Verification](https://github.com/65098/collatz-conjecture/blob/v0.2.0/VERIFY.md) · [Import examples](https://github.com/65098/collatz-conjecture/blob/v0.2.0/docs/imports.md)

## v0.1.0

Initial research baseline with Paper I and the conditional convergence path. The original tag remains unchanged.
