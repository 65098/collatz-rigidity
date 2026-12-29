import ScaleChain
namespace ScaleGoal
open Finset Classical CrossScale ScaleAtom ScaleJoin ScalePeak Filter Topology GateTest
noncomputable section
variable {M : ℕ}

def maxJoins (M : ℕ) := (atoms (2*M)).sup fun A => (joins A).card

theorem sandwich (M r : ℕ) :
    maxJoins M ≤ peak M ∧ peak M ≤ r*(maxJoins M+1)+2*M/3^r := by
  constructor
  · apply Finset.sup_le
    intro A a
    have u := (mem_filter.mp a).2
    exact (joinOdd u.1).trans ((columns u.1).symm.le.trans (ScaleAtom.bound u))
  apply Finset.sup_le
  intro A a
  have l : (joins A).card ≤ maxJoins M := le_sup (f:=fun B => (joins B).card) a
  exact (ScaleChain.bound (mem_filter.mp a).2 r).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left r (Nat.succ_le_succ l)) _)

theorem transfer (c : ℕ) :
    ∃ D L : ℕ, ∀ M > L, D*maxJoins M < M → c*peak M < M := by
  obtain ⟨r,p⟩ := pow_unbounded_of_one_lt (8*c) (by decide : (1:ℕ)<3)
  refine ⟨4*c*r,4*c*r,?_⟩
  intro M h g
  have v := Nat.mul_le_mul_left c (sandwich M r).2
  have y : 4*c*(2*M/3^r) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    have u := Nat.div_mul_le_self (2*M) (3^r)
    linarith only [u,Nat.mul_le_mul_right (2*M/3^r) p.le]
  linarith only [v,h,g,y,Nat.zero_le M]

theorem forced (e : ∃ x, NetBad.E x) :
    ∃ D L : ℕ, ∀ M > L, M ≤ D*maxJoins M := by
  obtain ⟨δ,p,h⟩ := ScalePeak.forced e
  obtain ⟨c,q⟩ := exists_nat_gt (1/δ)
  obtain ⟨K,v⟩ := eventually_atTop.1 h
  obtain ⟨D,L,a⟩ := transfer c
  refine ⟨D,max K L,?_⟩
  intro M g
  by_contra! u
  have f : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have w : (c:ℝ)*(peak M) < M := by exact_mod_cast a M (by omega) u
  have j := v M (by omega)
  rw [rate,le_div_iff₀ f] at j
  rw [div_lt_iff₀ p] at q
  linarith only [w,mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) c),
    mul_lt_mul_of_pos_right q f]

theorem criterion : (∀ c L : ℕ, ∃ M > L, c*maxJoins M < M) ↔ ∀ x, 0<x → Converges x := by
  constructor
  · intro h x p
    by_contra a
    obtain ⟨D,L,g⟩ := forced ⟨x,p,a⟩
    obtain ⟨M,l,v⟩ := h D L
    exact v.not_ge (g M l)
  intro h c L
  obtain ⟨M,l,g⟩ := ScaleSparse.criterion.mpr h c L
  exact ⟨M,l,(Nat.mul_le_mul_left c (sandwich M 1).1).trans_lt g⟩
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`ScaleCount.unit, #[`NetCount.rangeBound]),
    (`ScaleCount.succ, #[]),
    (`ScaleCount.even, #[]),
    (`ScaleCount.odd, #[]),
    (`ScaleCount.changeBound, #[`NetShift.stable]),
    (`ScaleCount.two, #[`ScaleCount.changeBound,`ScaleCount.even,`ScaleCount.succ]),
    (`ScaleCount.three, #[`ScaleCount.changeBound,`ScaleCount.even,`ScaleCount.odd,`ScaleCount.succ]),
    (`ScaleCount.small, #[`NetShift.mismatch]),
    (`ScaleRatio.pos, #[]),
    (`ScaleRatio.bounded, #[]),
    (`ScaleRatio.distinct, #[]),
    (`ScaleRatio.near, #[`ScaleRatio.bounded,`ScaleRatio.distinct]),
    (`ScaleRatio.powers, #[]),
    (`ScaleRatio.approx, #[`ScaleRatio.powers,`ScaleRatio.near,`ScaleRatio.pos]),
    (`ScaleStable.grow, #[]),
    (`ScaleStable.step, #[`ScaleCount.two,`ScaleCount.three,`ScaleCount.small,`FuseLimit.limit]),
    (`ScaleStable.prod, #[`ScaleStable.grow]),
    (`ScaleStable.power, #[`ScaleStable.prod]),
    (`ScaleStable.smooth, #[`ScaleStable.power,`ScaleStable.prod,`ScaleStable.step]),
    (`ScaleStable.close, #[`NetCount.pad,`NetCount.rangeBound]),
    (`ScaleStable.all, #[`ScaleStable.smooth,`ScaleStable.close,`ScaleRatio.approx,`ScaleRatio.pos,`ScaleStable.grow]),
    (`ScaleLog.pos, #[]),
    (`ScaleLog.left, #[`ScaleStable.grow,`Real.tendsto_harmonic_sub_log]),
    (`ScaleLog.right, #[`ScaleStable.grow,`ScaleLog.left]),
    (`ScaleBlock.single, #[`ScaleStable.all]),
    (`ScaleBlock.unit, #[`ScaleBlock.single]),
    (`ScaleBlock.compare, #[`NetCount.split]),
    (`ScaleBlock.partition, #[]),
    (`ScaleLimit.trap, #[`ScaleBlock.unit,`ScaleBlock.compare,`ScaleBlock.partition,`NetCut.harmonic,`ScaleStable.grow]),
    (`ScaleLimit.unique, #[`ScaleLimit.trap,`ScaleLog.pos,`ScaleLog.left,`ScaleLog.right]),
    (`ScaleLimit.density, #[`ScaleLimit.unique,`ScaleCount.unit]),
    (`ScaleBad.exactRate, #[`ScaleLimit.density,`NetBad.stable]),
    (`ScaleBad.finiteRate, #[`ScaleBad.exactRate,`MinDensity.residual]),
    (`ScaleBad.upper, #[`NetGoal.safe,`ScaleLog.pos]),
    (`ScaleBad.limit, #[`NetGoal.limit]),
    (`ScaleBad.positive, #[`NetBad.positive,`ScaleLog.pos]),
    (`ScaleBad.criterion, #[`NetBad.equivalent,`ScaleLog.pos]),
    (`ScaleAtom.erase, #[]),
    (`ScaleAtom.existsAt, #[`ScaleAtom.erase,`NetGraph.member]),
    (`ScaleAtom.full, #[]),
    (`ScaleAtom.bound, #[`NetGraph.member]),
    (`ScaleAtom.peakBound, #[]),
    (`ScaleCover.cover, #[`ScaleAtom.existsAt,`ScaleAtom.bound]),
    (`ScaleCover.residual, #[`NetSum.small,`NetSum.paid]),
    (`ScaleCover.captured, #[`ScaleCover.cover,`ScaleCover.residual,`NetGraph.realSet]),
    (`ScalePeak.incoming, #[`NetGraph.boundary,`StreamPush.mono,`NetCharge.inverse]),
    (`ScalePeak.localBound, #[`ScalePeak.incoming,`StreamWindow.target]),
    (`ScalePeak.estimate, #[`ScalePeak.localBound,`ScaleCover.captured]),
    (`ScalePeak.decay, #[`StreamCost.decay]),
    (`ScalePeak.forced, #[`NetBad.positive,`ScalePeak.estimate,`ScalePeak.decay]),
    (`ScaleEntry.excludePoint, #[`Clock24.shifted]),
    (`ScaleEntry.outside, #[`ScaleEntry.excludePoint]),
    (`ScaleEntry.back, #[`Clock24.shifted]),
    (`ScaleEntry.target, #[]),
    (`ScaleEntry.unique, #[`ScaleAtom.full,`StreamLanding.next,`StreamLanding.member,`ScaleEntry.back,`ScaleEntry.target]),
    (`ScaleSparse.entryBound, #[`ScaleEntry.unique,`StreamLanding.full]),
    (`ScaleSparse.uniform, #[`ScaleEntry.outside,`ScaleEntry.unique,`StreamLanding.uniform,`ScaleAtom.peakBound,`StreamScale.scaled]),
    (`ScaleSparse.emptyLimit, #[`ScaleSparse.uniform,`TimedMinimum.decay]),
    (`ScaleSparse.criterion, #[`ScaleSparse.uniform,`ScalePeak.forced]),
    (`ScaleJoin.columns, #[]),
    (`ScaleJoin.route, #[`ScaleAtom.full,`Clock24.shifted]),
    (`ScaleJoin.one, #[`ScaleJoin.route]),
    (`ScaleJoin.joinOdd, #[]),
    (`ScaleChain.sub, #[]),
    (`ScaleChain.residue, #[`ScaleChain.sub]),
    (`ScaleChain.sparse, #[`ScaleChain.sub,`ScaleChain.residue]),
    (`ScaleChain.peel, #[`ScaleChain.sub,`ScaleJoin.one]),
    (`ScaleChain.bound, #[`ScaleChain.peel,`ScaleChain.sparse,`ScaleJoin.columns]),
    (`ScaleGoal.sandwich, #[`ScaleChain.bound,`ScaleJoin.joinOdd,`ScaleJoin.columns,`ScaleAtom.bound]),
    (`ScaleGoal.transfer, #[`ScaleGoal.sandwich]),
    (`ScaleGoal.forced, #[`ScalePeak.forced,`ScaleGoal.transfer]),
    (`ScaleGoal.criterion, #[`ScaleGoal.forced,`ScaleSparse.criterion,`ScaleGoal.sandwich])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end ScaleGoal
