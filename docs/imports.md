# Reuse the paper theorems in Lean

[Setup and downloads](../VERIFY.md) · [Paper I](../PaperI/README.md) · [Paper II](../PaperII/README.md) · [Theorem graphs](graphs/README.md)

**中文速览**　在仓库根目录先运行 `lake build PaperII`，再运行 `bash scripts/paper-lean.sh examples/UsePaperII.lean`。第一篇将两处 `PaperII` 改为 `PaperI`。包装模块保留原有命名空间。此方式通过本地 Lean 搜索路径导入论文，单独运行默认 `lake build` 不产生这些导入模块。

## Try a single paper

Run either pair from the checkout root with the pinned Lean toolchain.
Each pair works without building the other paper.

```bash
lake build PaperI
bash scripts/paper-lean.sh examples/UsePaperI.lean
```

```bash
lake build PaperII
bash scripts/paper-lean.sh examples/UsePaperII.lean
```

Wait for the build to exit successfully. The [first example](../examples/UsePaperI.lean)
uses the collision theorem. The [second example](../examples/UsePaperII.lean)
specializes the asymptotic result to square-exponential height. Both print
the type and axiom dependencies of a main theorem and compile a Lean example.

## Use your own file

After building Paper II, put the following in `.lake/MyCheck.lean`.

```lean
import Collatz.PaperII

#check Assembly.wide_inverse_tree
#print axioms Assembly.wide_inverse_tree
#check PaperII.exponent_bounds
```

Run `bash scripts/paper-lean.sh .lake/MyCheck.lean`. To invoke the standard
Lean compiler directly, run the following in the same checkout.

```bash
LEAN_PATH="$(bash scripts/paper-lean.sh --print-path)" && LEAN_PATH="$LEAN_PATH" lean .lake/MyCheck.lean
```

Build both targets to import both [Collatz.PaperI](../Collatz/PaperI.lean)
and [Collatz.PaperII](../Collatz/PaperII.lean) in one file. The wrappers
only import existing declarations. They preserve the original namespaces.

## What gets loaded

The custom Lake targets export the checked paper objects and wrappers to
`.lake/paper-imports` after each paper's graph audit. The
[helper](../scripts/paper-lean.sh) checks the local export manifests and
paper source inventories before invoking Lean. It uses a controlled search
path containing the exports, bridge, core, upstream and package objects.
It does not re-audit the compiler, external objects or the original proofs.
Rebuild the corresponding target after a checkout change or a stale export
warning. Avoid concurrent builds while using the exports.

This is a local Lean import interface. The repository does not declare
a standalone Lake dependency that downstream packages can fetch and build
by adding `require`. Plain `lake env lean` omits the additional object paths.
The trust assumptions are those of the [cached check](../VERIFY.md).
