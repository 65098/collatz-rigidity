# Open questions and missing estimates

[Home](README.md) · [Results](RESULTS.md) · [Research roadmap](ROADMAP.md)

**中文摘要**　前三问探索第二篇论文的适用范围与乘积重数分布。后三问分别与全体正整数收敛等价，任一条得到无条件证明都足够。这里的“开放”指本仓库尚未解决，不作学术优先权判断。

Questions 1–3 are proposed extensions. Questions 4–6 are exact criteria with missing estimates. These labels describe the scope of this repository.

## 1. Can the target height be merely exponential?

In [Paper II](PaperII/main.pdf), keep $b=0$ and set $Y=16^d$ with the same source cutoff $X=\lfloor Y(4/3)^d\rfloor$. Weight each eligible target by its original number of sources. Does multiplicative rank divided by tree size still tend to $2/3$ in mean absolute error?

Here $d/\log Y=1/\log 16$. The [height hypothesis](PaperII/lean/HighTarget.lean) fails. A first step is to quantify losses from the prime cutoff in [the retained-set theorem](PaperII/lean/ActualOrders.lean). A failure of that deletion method alone would leave the rank question open.

## 2. What happens at fixed band width?

Keep the full height hypothesis and sampling law of [Paper II](PaperII/README.md), but take $b=d-1$ for $d\ge1$. Does the normalized number of distinct cores converge in mean absolute error to a constant? If so, determine it. The [all-orders theorem](PaperII/lean/ActualOrders.lean) applies, while [the joint limit theorem](PaperII/lean/WideInverseTree.lean) requires growing width. Check how the two boundary depths affect the counts of sources sharing one core.

## 3. How many subsets represent a typical sampled product?

Use the growing-width assumptions of [Paper II](PaperII/main.pdf). Given a sampled target $y$ with $n_y$ sources, write $m_y(z)$ for the number of subsets with product $z$, including the empty subset. There are $B_y$ distinct products.

The [fibre corollary](PaperII/lean/PaperIICorollaries.lean) controls the normalized logarithm of $2^{n_y}/B_y$, the mean of $m_y(z)$ under uniform sampling of distinct values. Sampling a subset uniformly instead assigns probability $m_y(z)/2^{n_y}$ to $z$. Under the latter law the expected multiplicity is

$$
D_y=2^{-n_y}\sum_z m_y(z)^2.
$$

Does $\log_2 D_y/n_y$ converge in incidence-weighted mean absolute error, and to what constant? Cauchy–Schwarz gives $D_y\ge 2^{n_y}/B_y$. The missing information concerns concentration among the larger fibres.

## 4. Can the window bound be proved independently?

For natural numbers $T,L$, count a start $x$ only if it passes [the adjacent-orbit test](External/GuardArmLayers.lean) at **every** time from $T$ through $T+L$. At time $t$ the shortcut orbit of $x$ must be at most two, and the next $9t$ steps of the neighbouring orbit starting at time $t$ must contain at least $(37t+20)/8$ odd inputs.

Let $M(T,L)$ be [the integer meter](External/GuardArmMeter.lean) evaluated at $T+2$ layers. Dividing by $2^{T+1}$ gives the sum of the passing fractions on the dyadic shells indexed by $0,\ldots,T+1$. Prove

$$
\exists C\in\mathbb N\quad\forall H\in\mathbb N\quad
\exists T\ge H\quad\exists L\in\mathbb N\quad M(T,L)\le C\,2^{T+1}.
$$

The same $C$ must work arbitrarily late. [Pointwise stabilization](External/GuardArmStrip.lean) for each fixed start leaves an increasing range of starts to control. [CollatzGoal.criterion](External/FinalGoal.lean) proves equivalence with universal convergence. [MainRoute.fromBound](Supplements/MainRoute.lean) spells out the implication for ordinary steps.

## 5. Can endpoint omissions be sparse along a subsequence?

With all variables natural, prove the following proposition from [CollatzDensity.sparse_iff_convergence](External/Density.lean).

```lean
∀ A L : ℕ, ∃ N d, L < N ∧ A * MultiCover.tail N d N N < N
```

[MultiCover.tail](Snapshot/MultiCover.lean) sums the omission indicator over starts in $[N,2N)$ after $d$ shortcut steps. Repeated endpoints count once per start. The depth $d$ may depend on the scale. The estimate must allow arbitrarily large multipliers $A$ and arbitrarily late cutoffs $L$. The [predecessor-density input](ThirdParty/Mazur/README.md) gives a lower bound in the presence of a counterexample. An independent upper estimate here would complete the density argument. Deriving it from universal convergence and then invoking the equivalence would be circular.

## 6. Can one truncated component contain linearly many joining vertices?

Use the [finite graph](External/NetGraph.lean) on $0,\ldots,2M-1$ with shortcut edges internal to the interval. Among [connected components](External/ScaleAtom.lean) avoiding 0 and 1, let $J(M)$ be the largest count of vertices congruent to 2 modulo 6. Let $P(M)$ be the largest count of vertices in $[M,2M)$ in one eligible component. The two maxima may come from different components. Empty maxima are zero.

[ScaleGoal.sandwich](External/ScaleGoal.lean) gives, for every natural number $r$,

$$
J(M)\le P(M)\le r(J(M)+1)+\lfloor 2M/3^r\rfloor.
$$

The open task is to show that for every pair of natural numbers $c,L$ some $M>L$ satisfies $cJ(M)<M$. Fixing a large $r$ before choosing $M$ transfers smallness to $P(M)/M$. Conversely, [ScaleGoal.forced](External/ScaleGoal.lean) shows that even one counterexample forces a linear lower bound on $J(M)$ at all sufficiently large scales.
