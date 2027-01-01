# Results and proof status

[Home](README.md) · [Research map](ROADMAP.md) · [Open questions](OPEN_PROBLEMS.md) · [Verification](VERIFY.md)

**中文摘要**　第一篇论文给出同终点逆树的二因子唯一性及反例族，第二篇研究去掉少量来源后的任意阶乘积与原树上的加权极限。下表区分 Lean 定理、纸笔证明、外部输入与开放前提。考拉兹猜想仍未解决。

The papers study how much information a product preserves about its factors. The convergence criteria below address a separate question. **Universal convergence remains open.** This index selects results with checkable entry points. “Lean” identifies a formal statement and proof in the repository. A conditional statement retains all its hypotheses.

## Paper I · Recovering pairs

For positive odd integers use the accelerated map $S(x)=(3x+1)/2^{v_2(3x+1)}$. Count each source $x\le X$ once if it reaches the same positive odd target $y$ at some depth in $[b,d]$, with $0\le b\le d$. Depth zero includes the target itself when eligible.

| Status | Result and scope | Entry |
| --- | --- | --- |
| Lean | For sources coprime to six, equal pair products determine the same unordered pair, with repetition, under the two height inequalities below. | [PaperTernary.bandBound](PaperI/lean/PaperTernary.lean) |
| Lean | For a multiplicative Sidon set of size $n$, exactly $2n^2-n$ ordered quadruples have equal pair products. | [PaperEnergy.exact_formula](PaperI/lean/PaperEnergy.lean) |
| Lean | Allowing multiples of three gives explicit pair collisions at depth at most three even with both height inequalities. The targets are $54n+47$ for $n\ge10^7$. | [PaperNonunit.counterexample](PaperI/lean/PaperNonunit.lean) |
| Lean | A finite cubic energy estimate bounds collisions of ordered triples on the specified scale. Triple uniqueness would be stronger. | [PaperScale.energy](PaperI/lean/PaperScale.lean) |
| Manuscript only | General higher-order energy argument, asymptotic deductions and countable application. | [Paper I, §7](PaperI/main.pdf) |

With $A=(3/2)^d$, the sufficient inequalities are

$$
y>4\cdot3^{2d}A,\qquad 2^b y^2>2X3^d A.
$$

The Lean statement uses an integer cutoff. See the [worked example and proof outline](docs/research.md) for the conversion and the cubic scale.

## Paper II · What survives multiples of three?

Now admit all positive odd sources. Let $d\to\infty$, eventually $Y>1$ and $0\le b\le d$, with $d=o(\log Y)$ and $X=\lfloor Y(4/3)^d\rfloor$. Targets coprime to six in $[Y,2Y)$ receive weight proportional to their original source count $n_y$. Empty trees have zero weight. Write $q(x)=x/3^{v_3(x)}$.

| Status | Result and scope | Entry |
| --- | --- | --- |
| Lean · any width | Retain sources with a prime divisor above $2^{d+2}3^{2d}$. The mean deleted fraction tends to zero. Eventually, for every eligible target, two finite multisets on its retained set have equal products exactly when their core multisets and total exponents of three agree. | [actual_orders](PaperII/lean/ActualOrders.lean) · [Orders](PaperII/lean/AllProducts.lean) |
| Lean · fixed $t\ge1$ | Over any selection of whole trees carrying a fixed positive share of original start–target pairs, low bits converge to the uniform law on odd residues modulo $2^t$, simultaneously for all residue tests. | [uniform_selected](PaperII/lean/LowBitUniform.lean) · [sampling and error](docs/low-bits.md) |
| Lean · growing width $d-b\to\infty$ | On the **original trees**, multiplicative rank and distinct core count each divided by $n_y$ tend to $2/3$ in mean absolute error. The same mode of convergence gives $\log_2 B_y/n_y\to\kappa$ for the number $B_y$ of distinct subset products including the empty product. | [wide_inverse_tree](PaperII/lean/WideInverseTree.lean) · [conclusions](PaperII/lean/AssemblyJoint.lean) |
| Lean · growing width for the limit | $2/3<\kappa<1$. The normalized base-two logarithm of the mean number of subsets per distinct product tends to $1-\kappa$. | [exponent_bounds and fibre_limit](PaperII/lean/PaperIICorollaries.lean) |

$$
\kappa=\sum_{h\ge1}\frac{4\log_2(h+1)}{3^{h+1}}.
$$

The all-orders statement is uniform on the retained sets. The deletion and limit statements allow exceptional targets. [Paper II, §§1 and 7](PaperII/main.pdf) describes the sampling law and formal coverage.

## Convergence criteria

| Status | Meaning | Entry |
| --- | --- | --- |
| External input and Lean bridge | Mazur's predecessor-density result implies positive lower density of nonconvergent starts **if one exists**. The local bridge aligns the orbit convention and counts below the cutoff. | [Provenance](ThirdParty/Mazur/README.md) · [CollatzDensity.density](External/Density.lean) |
| Lean equivalences | Endpoint omission sparsity and a uniform bound on a finite window test each characterize universal convergence. | [sparse_iff_convergence](External/Density.lean) · [CollatzGoal.criterion](External/FinalGoal.lean) |
| Lean conditional implication | Given the window bound, every positive ordinary orbit reaches one. | [MainRoute.fromBound](Supplements/MainRoute.lean) |
| Open | Supply either estimate independently of universal convergence. | [Precise quantifiers](OPEN_PROBLEMS.md) |

## Reproduction

At the repository root, use `lake build PaperI` or `lake build PaperII` for one paper and `bash verify_path.sh` for both papers and the supplements. The standard checks reuse pinned external objects. See [verification and trust boundaries](VERIFY.md) and [how to review statements](docs/review.md).
