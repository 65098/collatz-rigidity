# Paper II, §4 · How low binary digits enter the proof

[Manuscript, first lemma of §4](../PaperII/main.tex#L182) · [Missing neighbours](../PaperII/main.tex#L198) · [Paper II](../PaperII/README.md) · [Lean dependency table](graphs/PaperII.tsv)

**中文摘要**　固定快捷步数和奇步数会改变低位分布。正文先证明固定模数下的极限分布，Lean 主证明只需异常剩余类的单侧上界。它先控制加二缺口，再用移位计数和最高层估计控制除三缺口。两步都按原始起终点对等权计数。只有第二步在这里需要带宽趋于无穷。文末的独立 Lean 补证从加二缺口恢复固定模数的双侧均匀性，误差对所有剩余类集合同时成立，且允许选择占固定正比例起终点对的任意整树族。

## What is sampled?

Use the [height assumptions](../PaperII/lean/HighTarget.lean#L21) and [cutoff](../PaperII/lean/HighTarget.lean#L6) of Theorem 1.1. As $d$ tends to infinity, $Y=Y(d)>1$ and $0\le b=b(d)\le d$ eventually, $d/\log Y\to0$ and $X=\lfloor 4^dY/3^d\rfloor$. Take [targets](../PaperII/lean/Q1LowTransfer.lean#L113) coprime to six in $[Y,2Y)$. Each [tree](../PaperII/lean/Q1Clock.lean#L114) contains each positive odd $x\le X$ reaching its target in $b$ through $d$ odd steps once. The [denominator](../PaperII/lean/Q1Weighted.lean#L16) is $W=\sum_y |T_y|$ before any deletions.

For a set $P$ of residues modulo $2^t$, write

$$
L_d(t,P)=\frac{1}{W}\sum_y\#\{x\in T_y:x\bmod 2^t\in P\}.
$$

This is [Q3Transfer.listCost](../PaperII/lean/TransferShell.lean#L6). The manuscript proves a limit for every fixed $t\ge1$ and $P$. **The Lean proof takes a different route.** It bounds the mass of exceptional residues from above, enough for synchronization. The [separate Lean corollary](../PaperII/lean/LowBitUniform.lean) then derives the two-sided limit from the missing-neighbour estimate.

## Fixed clocks and the cost of conditioning

For a positive shortcut length $E$ and odd count $1\le r\le E$, the first step is odd. The manuscript counts $\binom{E-1}{r-1}$ words. An admissible prefix of length $1\le t\le E$ containing $j$ odd steps has $\binom{E-t}{r-j}$ completions. This ratio depends on $r$. One cannot assume fair low bits in a fixed clock class.

| Step in the Lean proof | What to check |
| --- | --- |
| [Q2Audit.codes and oddCount](../PaperII/lean/SieveParity.lean#L7) · [Q3Transfer.codesExact](../PaperII/lean/TransferCodes.lean#L7) | Codes use residues modulo $2^{E+1}$ to impose odd terminal parity. For positive $E,r$, the Lean arguments of `oddCodes` are $E-1,r-1$. |
| [fixedCode](../PaperII/lean/TransferCodes.lean#L58) · [partBound](../PaperII/lean/TransferBias.lean#L48) · [middle](../PaperII/lean/TransferBias.lean#L75) | Bound completions from above. For central classes with both $r$ and $E-r$ at most $q(E-t)$ and $0\le q\le3/4$, the proportion hitting $P$ is bounded by $4\,\lvert P\rvert q^t$ when the class is nonempty. |
| [fiberGap](../PaperII/lean/TransferFiber.lean#L20) · [middleSum](../PaperII/lean/TransferSlice.lean#L26) | Code frequencies alone would ignore the number of actual integers per code. Within the same clock class those sizes differ by at most four. The proof compares each to a minimum and charges a rounding error. |
| [farSum](../PaperII/lean/TransferSlice.lean#L66) · [deepLine](../PaperII/lean/TransferLine.lean#L57) · [fullLine](../PaperII/lean/TransferShell.lean#L32) | Control biased classes by a binomial tail and short clocks by a separate size bound. [shellSum](../PaperII/lean/SieveRows.lean#L26) passes between the rows and the clock sums. |

Put $d=n+1$. For $0<u\le1/8$, $4t\le un$ and all sufficiently large $n$ in this height regime, [shellBound](../PaperII/lean/TransferShell.lean#L62), [feeBound](../PaperII/lean/TransferLimit.lean#L21) and [remLimit](../PaperII/lean/TransferLimit.lean#L37) give

$$
L_d(t,P)\le 4\,|P|(1/2+2u)^t+R_n(u),\qquad R_n(u)\to0\quad\text{for fixed }u>0.
$$

The regime and cap enter via [Tall.shift](../PaperII/lean/HighTarget.lean#L41) and [roofCap](../PaperII/lean/TransferHigh.lean#L10). In [vanishCost](../PaperII/lean/TransferBreak.lean#L9), for each tolerance first choose **one** $t$ with $|P_t|/2^t$ small, then choose $u>0$ small with that $t$ fixed, then take $n$ sufficiently large. The argument bounds a nonnegative quantity admitting the stated estimate for every fixed $t$. It does not give uniformity for arbitrary $t=t(d)$.

## How the two missing-neighbour estimates differ

[Sync](../PaperII/lean/Q1Clock.lean#L17) asks for equal terminal states **and** the adjusted odd counts. [transfer](../PaperII/lean/Q1Clock.lean#L97) turns synchronization into arrival at odd depth $r+h$ when $r\ge t$. The [affine tail](../PaperII/lean/Q1SyncTail.lean#L9) and its [specializations](../PaperII/lean/Q1SyncTail.lean#L65) concern uniform residues, before any tree weighting.

1. **Addition by two.** Write $J_d=\sum_y J(T_y)/W$ for [breakCost](../PaperII/lean/Q1Weighted.lean#L26). For $h=0$, the [residue equivalence](../PaperII/lean/Q1LowTransfer.lean#L49) and [breaks_le](../PaperII/lean/Q1Clock.lean#L132) charge each break to early arrival, crossing $X$, or a failed synchronization. [breaks_zero](../PaperII/lean/TransferBreak.lean#L44) applies the preceding estimate with `badAdd`. [Q3Transfer.high_break](../PaperII/lean/TransferHigh.lean#L14) gives $J_d\to0$ with no width assumption.
2. **Division by three.** Write $D_d=\sum_y D(T_y)/W$ for `holeCost`. The manuscript uses multiplication by three as a permutation of the binary residues. Lean instead uses [shift counting](../PaperII/lean/Q1SyncShift.lean#L76) and [on_tree](../PaperII/lean/Q1SyncPower.lean#L78) after controlling $J_d$. Specializing [on_shell](../PaperII/lean/Q1SyncWindow.lean#L23) to $h=1$ gives

$$
D_d\le \mathrm{earlyCost}(t+1)+\mathrm{topCost}(d)
 +\frac{2}{3}\frac{|\mathrm{badPow}(t+1,1)|}{2^{t+1}}+3\cdot2^t J_d.
$$

Choose $t$ large enough for the residue term, then hold it fixed so that $3\cdot2^t J_d\to0$. Division adds an odd step. The upper boundary at $r=d$ therefore matters. Under $d-b\to\infty$, [many_of_wide](../PaperII/lean/WideInverseTree.lean#L9) supplies the mass hypothesis for [topZero](../PaperII/lean/TopLimit.lean#L40). [Q1Sync.holes_zero](../PaperII/lean/Q1SyncWindow.lean#L64) combines that input with the early and break estimates in [Assembly.combine](../PaperII/lean/AssemblyJoint.lean#L30). [wide_inverse_tree](../PaperII/lean/WideInverseTree.lean#L25) supplies both the break and mass hypotheses.

To inspect the actual proof references, run `lake build PaperII` from the [project root](../VERIFY.md). In the [dependency table](graphs/PaperII.tsv), read the **value_refs** column of `Assembly.wide_inverse_tree` and `Assembly.combine`. The former references `Q3Transfer.high_break`. The latter references `Q1Sync.holes_zero` and `Assembly.topZero`. These are direct references in the proof terms.

## Recovering the fixed-modulus conclusion in Lean

In [LowBitUniform](../PaperII/lean/LowBitUniform.lean), `PaperII.LowBits.row_bound` applies `Q1Sync.shift_bound` to the selected odd residues and their complement. The following run decomposition explains the resulting `discrepancy` bound. For $t\ge1$, put $m=2^{t-1}$ and let $a$ count the odd residues in $P$. Each tree splits into $J(T_y)$ maximal runs of odd integers spaced by two. Each full block of $m$ numbers in a run visits every odd residue exactly once. The remaining partial block contributes absolute error at most $m$ relative to the expected fraction $a/m$. Thus

$$
\left|L_d(t,P)-a/m\right|\le m J_d.
$$

For fixed $t$, `PaperII.LowBits.uniform` recovers the limit. In `uniform_all_tests`, the depth threshold for any positive tolerance works for **all** $P$ simultaneously. The factor $2^{t-1}$ prevents inferring a growing-modulus result from convergence of $J_d$ alone. No uniformity in individual targets or in each fixed clock class follows. This deduction comes after the independent one-sided estimate for $J_d$, avoiding circular use of the desired residue law.

## Selecting entire trees

[PaperII.LowBits.selected_bound and uniform_selected](../PaperII/lean/LowBitUniform.lean) permit a depth-dependent selection $S$ of targets. Write $W_S=\sum_{y\in S}|T_y|$ and let $L_{d,S}$ use just those rows with denominator $W_S$. For $W>0$ and $W_S\ge\delta W$ with $\delta>0$,

$$
|L_{d,S}(t,P)-a/m|\le m J_d/\delta.
$$

Sum the row errors over $S$, bound the selected break counts by the full break count and divide by $W_S$. For fixed $t,\delta$ and tolerance the same depth threshold works for every such $S$ and every test $P$. Arbitrary deletion **within** a row is excluded. A positive fraction of target integers alone does not supply the incidence hypothesis.
