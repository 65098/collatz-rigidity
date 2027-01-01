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
