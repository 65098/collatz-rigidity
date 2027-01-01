# Products in Collatz preimage trees

[Paper I · PDF](../PaperI/main.pdf) · [Paper II · PDF](../PaperII/main.pdf) · [Proof diagrams](graphs/README.md) · [Review guide](review.md)

Two odd integers can have the same successor even when they lie on different branches. For example, $3\cdot67+1=2\cdot101$ and $3\cdot269+1=8\cdot101$. Can a product tell us which branches supplied its factors?

The two papers study this question for the accelerated map on positive odd integers

$$
S(x)=\frac{3x+1}{2^{v_2(3x+1)}}.
$$

A source $x$ reaches the target $y$ if $S^r(x)=y$ for some integer $b\le r\le d$. We count each source once per target. Depth zero is allowed when $b=0$. The cutoff $X$ bounds the source alone. Neither paper assumes that all trajectories converge, and the Collatz conjecture remains open.

## Paper I · When a product determines its factors

[Multiplicative rigidity in Collatz preimage trees with a common target](../PaperI/README.md) · 65098 · 29 December 2026

Fix a positive odd target $y$, integers $0\le b\le d$ and a real cutoff $X\ge1$. Keep only sources $x\le X$ coprime to six. Write $A=(3/2)^d$. Theorem 1.1 gives the following sufficient conditions.

$$
y>4\cdot3^{2d} A,\qquad 2^b y^2>2X3^d A.
$$

Under these hypotheses, $x_1x_2=x_3x_4$ forces equality of the two unordered pairs, including repetitions. This **multiplicative Sidon property** holds across different witness depths. For $y=101$, $X=269$, $b=0$ and $d=1$, the three sources are $67,101,269$. Their six unordered pairs with repetition have six distinct products.

**Proof idea.** Inverting a path of length $r$ writes the source as $2^E3^{-r}(y-t)$, where $E$ counts divisions by two and $t$ is a dyadic offset. Comparing two products gives a quadratic expression in the common target. Divisibility by powers of three constrains how close distinct sums of offsets can be. The height inequalities force the offset pairs to agree, and the coprimality condition lets one recover the sources.

| Question | Formal statement |
| --- | --- |
| Where are the depth bounds used? | [PaperTernary.bandBound](../PaperI/lean/PaperTernary.lean) uses integer cutoffs. Taking the floor of a real cutoff preserves the sources and weakens the second requirement. |
| How many ordered quadruples have equal pair products? | [PaperEnergy.exact_formula](../PaperI/lean/PaperEnergy.lean) gives $2n^2-n$ for a Sidon set of size $n$. |
| What fails for odd multiples of three? | [PaperNonunit.counterexample](../PaperI/lean/PaperNonunit.lean) gives collisions at depth at most three for $y=54n+47$ and $X=3(16777216n+14602391)$ whenever $n\ge10^7$, even though both height inequalities hold. |

The paper also bounds the number of equal products of ordered triples. For $j\ge4096$, $y\ge2^{j-1}$, $X^4\le2^{5j}$ and depths from zero through $\lfloor(j-1)/4\rfloor+2$, [PaperScale.energy](../PaperI/lean/PaperScale.lean) gives $E_3(U)\le6\cdot14^3\lvert U\rvert^3$ for every subset of the indicated unit sources. Triple uniqueness would be a stronger claim. Section 7 distinguishes this finite proof from the paper's general higher-order argument, asymptotic deductions and countable application.

## Paper II · What survives when multiples of three enter?

[The asymptotic multiplicative structure of Collatz preimage trees](../PaperII/README.md) · Zhao Lianghuai · 1 January 2027

Whenever $q,3q,u,3u$ all occur, $(3q)u=q(3u)$. This suggests tracking the **core** $q(x)=x/3^{v_3(x)}$ and the exponent of three separately. Paper II admits every positive odd source in range and changes the sampling law.

Let $d$ grow, with integer functions $Y=Y(d)>1$ and $0\le b=b(d)\le d$ eventually. Assume $d/\log Y\to0$ and take $X=\lfloor4^dY/3^d\rfloor$. For each target $y$ coprime to six in $[Y,2Y)$ let $T_y$ be its [source set](../PaperII/lean/Q1Clock.lean) and $n_y=\lvert T_y\rvert$. Sample uniformly among incidences $(y,x)$ with $x\in T_y$. Thus a target with twice as many sources receives twice the weight. Empty trees have weight zero, and the total weight is eventually positive.

**All finite products on one retained set.** Keep the sources in $T_y$ with a prime divisor larger than $2^{d+2}3^{2d}$, obtaining $V_y$. The deleted fraction tends to zero in the incidence-weighted mean. For all sufficiently large depths and **every** eligible target, two finite multisets drawn from the same $V_y$ have equal products exactly when their multisets of cores agree and their total exponents of three agree. The same set works for every multiset length. This is [Assembly.actual_orders](../PaperII/lean/ActualOrders.lean), with the equivalence defined in [Orders](../PaperII/lean/AllProducts.lean). It requires no growing band width.

**Limits on the original trees.** Now also assume $d-b\to\infty$. Let $R_y$ be the rational dimension of the span of the prime-exponent vectors of the sources, $F_y$ the number of distinct cores and $B_y$ the number of distinct products of subsets, including the empty product. [Assembly.wide_inverse_tree](../PaperII/lean/WideInverseTree.lean) gives the following limits in mean absolute error under the same sampling law.

$$
\frac{R_y}{n_y}\to\frac23,\qquad
\frac{F_y}{n_y}\to\frac23,\qquad
\frac{\log_2 B_y}{n_y}\to
\kappa=\sum_{h\ge1}\frac{4\log_2(h+1)}{3^{h+1}}.
$$

The denominators count **all** original sources. In [Lean](../PaperII/lean/Q1Weighted.lean), the error of a statistic $g_y$ relative to a constant $c$ is

$$
\mathrm{err}(g-c)=\frac{\sum_y n_y\lvert g_y-c\rvert}{\sum_y n_y}.
$$

Here the [subset-product count](../PaperII/lean/ActualSet.lean) counts distinct values, so a product with many representations contributes only once. For a nonempty tree, the average number of subsets per distinct product is $2^{n_y}/B_y$. Its base-two logarithm divided by $n_y$ tends to $1-\kappa$ in mean absolute error and in probability by [the fibre corollaries](../PaperII/lean/PaperIICorollaries.lean). These averaged limits allow exceptional targets. [PaperII.exponent_bounds](../PaperII/lean/PaperIICorollaries.lean) proves $2/3<\kappa<1$.

Why do the constants differ? A column $q,3q,9q$ contributes one core and four possible selection counts, from zero through three. Large primes distinguish the retained cores. Rank essentially counts columns, while the logarithm of the subset-product count also depends on column lengths. Sections 5 and 6 derive the limiting weights from those lengths.

## Where to start a review

- Check the [height hypothesis](../PaperII/lean/HighTarget.lean) separately from the [width hypothesis](../PaperII/lean/TopLimit.lean). The formal example $Y=2^{d^2}$, $b=0$ meets both. A fixed exponential such as $16^d$ fails the height hypothesis.
- Compare [Assembly.Conclusions](../PaperII/lean/AssemblyJoint.lean) with Theorem 1.1 of Paper II, paying particular attention to which quantities use the retained set.
- See Section 7 of each manuscript for the correspondence between the exposition and Lean. The [verification guide](../VERIFY.md) explains the use of precompiled dependencies.

This overview was drafted with AI assistance. The manuscripts retain their own attribution and disclosures.
