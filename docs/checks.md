# What the checks establish

[Push and pull request runs](https://github.com/65098/collatz-conjecture/actions/workflows/lean.yml) · [Manual rebuilds](https://github.com/65098/collatz-conjecture/actions/workflows/source.yml) · [Verification](../VERIFY.md)

The **Proof paths** badge combines six jobs. Open a run for the commit you are reviewing. Each proof job reports its own result and uploads a log. For the theorem-level dependencies, consult the [checked graphs](graphs/README.md).

| Job | Reproduce locally | Evidence |
| --- | --- | --- |
| Documentation and archive | `python3 scripts/check_docs.py`, `python3 scripts/module_atlas.py --check`, `python3 scripts/package.py` | Internal links, module inventory and version metadata, repeated after extracting the source package without Git metadata |
| Manuscripts | `bash scripts/manuscripts.sh` with pdfLaTeX and recommended LaTeX packages | Two passes per manuscript and reference checks. Released PDFs are tracked author copies. Typesetting can differ. |
| Paper I | `lake build PaperI`, then [use its import](imports.md), run `bash scripts/check_downstream.sh PaperI` and `bash verify_path.sh Supplements` | Required core imports, graph, paper and supplement axiom audits, downstream use |
| Paper II | `lake build PaperII`, then [use its import](imports.md) and run `bash scripts/check_downstream.sh PaperII` | Required core imports, graph, paper axiom audit, downstream use |
| Paper II source | `bash scripts/verify_source.sh PaperII` | Clean rebuild of the second paper and its project dependencies with pinned Mathlib objects |
| Independent Lake project | `bash scripts/check_git_consumer.sh` in a Git checkout | A fresh project fetches the committed revision from local Git, builds both imports and prints their main theorems and axioms. Only downloaded dependencies can be reused. |

## Trust boundaries

1. The two standard paper jobs use [hash-checked objects](../scripts/objects.sha256). A matching digest identifies a binary. It does not establish its correspondence to source.
2. The [project source path](source-check.md) drops that project cache. Only its **Paper II** scope runs on each push. The [manual workflow](../.github/workflows/source.yml) requests the larger rebuild. Check its run history separately for the exact revision.
3. An independent kernel replay and a rebuild of the entire toolchain and Mathlib from source are outside this verification protocol.

Axiom audits apply to the declarations each checker enumerates. Reviewers must still [inspect the hypotheses and definitions](review.md). A passing run cannot supply [the missing convergence estimate](../OPEN_PROBLEMS.md).
