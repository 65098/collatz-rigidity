# Citing the project and the papers

[Home](../README.md) · [Software metadata](../CITATION.cff) · [BibTeX for all three works](../CITATION.bib) · [Proof status](../RESULTS.md)

**引用建议**　引用 Lean 实现时请注明版本或完整提交号。引用定理时另列相应论文，并沿用各稿原署名。论文、原创代码和第三方材料的许可范围各自独立。

| If you use | Cite | BibTeX key |
| --- | --- | --- |
| Lean formalizations or verification tools | 65098 and contributors. *Collatz conjecture research in Lean 4*. Software, v0.2.2 (2027). | `collatzLean022` |
| Pair uniqueness, the collision family or higher energies | 65098. [Multiplicative rigidity in Collatz preimage trees with a common target](../PaperI/main.pdf). 29 December 2026. | `collatzRigidity2026` |
| Arbitrary-order products, rank or subset product limits | Zhao Lianghuai. [The asymptotic multiplicative structure of Collatz preimage trees](../PaperII/main.pdf). Revision 1, 1 January 2027. | `collatzAsymptotic2027` |

For a formalized theorem, cite both the mathematical source and the software. Use the author line of each manuscript as printed. The software credit follows the repository copyright line. The [Paper II disclosure](../PaperII/main.tex#L26) credits OpenAI Codex with generating the English manuscript and contributing to the arguments, Lean proofs, literature search and internal checks.

## Point to a reproducible result

Give the declaration, file path and version. For example, cite Paper II, Theorem 1.1, together with [`Assembly.wide_inverse_tree`](../PaperII/lean/WideInverseTree.lean) in `PaperII/lean/WideInverseTree.lean` at tag `v0.2.2`. Include the [verification command](../VERIFY.md) when reporting a check. For a development revision use the full output of `git rev-parse HEAD` in place of the tag in the BibTeX URL and update the version label.

## Attribution and reuse

- The [MIT license](../LICENSE) covers original code. Keep the copyright and license notices when redistributing it.
- The [Paper I manuscript](../PaperI/README.md) carries [CC BY 4.0](../PaperI/CC-BY-4.0.md). Credit 65098, link to the source and license, and indicate changes.
- The [Paper II manuscript](../PaperII/LICENSE.md) also uses [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit Zhao Lianghuai, link to the source and license, and indicate changes. Its AI disclosure remains in the manuscript.
- [Third-party sources and notices](../ThirdParty/Mazur/README.md) identify the upstream works and the four adapted modules. Preserve their original terms and cite the corresponding upstream contribution when using it.
