# Reuse the paper theorems in Lean

[Setup and downloads](../VERIFY.md) · [Paper I](../PaperI/README.md) · [Paper II](../PaperII/README.md) · [Theorem graphs](graphs/README.md)

**中文速览**　独立项目用下方 `lakefile.toml`，指定子目录 `downstream`。在调用方项目运行 `lake update`、`lake build` 和 `lake env lean Reader.lean`，无需手动设置 Lean 搜索路径。在本仓库根目录也可继续使用单篇验证脚本。

## Import from another Lake project

Start with an empty directory on Linux x86-64. Install the [prerequisites](../VERIFY.md)
and put `leanprover/lean4:v4.30.0-rc2` in `lean-toolchain`. Use this `lakefile.toml`.

```toml
name = "reader"
defaultTargets = ["Reader"]

[[require]]
name = "collatz-papers"
git = "https://github.com/65098/collatz-conjecture.git"
rev = "v0.2.2"
subDir = "downstream"

[[lean_lib]]
name = "Reader"
```

For a local clone or unpacked release, replace the **three** lines `git`, `rev`
and `subDir` with a path to the [subproject](../downstream/lakefile.lean).
Keep the rest of the checkout intact.

```toml
path = "../collatz-conjecture-v0.2.2/downstream"
```

Save this as `Reader.lean`. Omit the import and checks for either paper you do
not need.

```lean
import Collatz.PaperI
import Collatz.PaperII

#check PaperTernary.bandBound
#print axioms PaperTernary.bandBound
#check Assembly.wide_inverse_tree
#print axioms Assembly.wide_inverse_tree
```

Run these commands in the **reader project**.

```bash
lake update
lake build
lake env lean Reader.lean
```

Lake resolves the imports and builds the required wrappers. The first build
runs [the cached verifier](../verify_path.sh) for missing paper exports,
including downloads and verification of pinned objects. The two paper builds
share a lock and can take several minutes. Later builds [check the manifests](../scripts/prepare_downstream.py)
and reuse those exports. If the inputs have changed, use a clean checkout or
rebuild the affected target in the repository root. To repeat the proof
audit explicitly, run the commands below.

The subproject keeps its own library directory, with relative links to the
verified objects. This preserves the verifier's lookup order for [same-name
modules](atlas.md). It supplies a fixed Mathlib dependency set. Use the pinned
compiler and avoid combining this package with unrelated builds of Mathlib or
another package defining the same modules. This interface targets Lean theorem
reuse. It does not package native libraries for executables.

From this repository's root, `bash scripts/check_downstream.sh PaperII`
[creates and checks a temporary consumer](../scripts/check_downstream.sh).
Use `PaperI` for the first paper or omit the argument for both.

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

The helper is for the research checkout itself. In a separate consumer
project using the subpackage, ordinary `lake env lean` works after `lake build`.
Both routes share the [cached check](../VERIFY.md) trust assumptions.
