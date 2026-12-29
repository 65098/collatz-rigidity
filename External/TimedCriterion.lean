import TimedVariance
namespace TimedCriterion
open GridSpread GridAverage TimedMean TimedClock
noncomputable section

def rare (f : ℕ → ℕ → ℕ) := ∀ A L : ℕ, 0<A → ∃ B r N : ℕ,
    A ≤ B ∧ L ≤ r ∧ L ≤ N ∧ GridColumn.size (B*r) ≤ N ∧ A*f r N < (N*W r)^2
def fluct (r N : ℕ) := spread N (freq r N)
def late (r N : ℕ) := N*W r-mass (limit (N*W r)) (N*W r)

theorem quantitative : ∃ c L : ℕ, 0<c ∧ ∀ B r N : ℕ, 2 ≤ B → L ≤ r → L ≤ N →
    GridColumn.size (B*r) ≤ N →
    fluct r N ≤ 2*(N*W r)*late r N ∧
    2*B*(N*W r)*late r N ≤ c*(B*fluct r N+1028*(N*W r)^2) := by
  obtain ⟨c,L,p,h⟩ := positive
  obtain ⟨K,g⟩ := TimedVariance.specialize
  refine ⟨c,L+K,p,?_⟩
  intro B r N b a n l
  obtain ⟨u,v⟩ := g B r N b (by omega) l
  have m := h (N*W r) ((show L≤N by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  have f : mass (limit (N*W r)) (N*W r) ≤ N*W r := by
    have j : mass (limit (N*W r)) (N*W r) ≤ ∑ _ ∈ Finset.range (N*W r), (1:ℕ) := by
      unfold mass bit
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
    simpa using j
  refine ⟨u.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 f)),?_⟩
  unfold fluct late
  linarith only [Nat.mul_le_mul_left c v,
    Nat.mul_le_mul_left (2*B*(N*W r-mass (limit (N*W r)) (N*W r))) m]

def tight := ∀ A L : ℕ, 0<A → ∃ B r N : ℕ, A ≤ B ∧ L ≤ r ∧ L ≤ N ∧
    GridColumn.size (B*r) ≤ N ∧ A*late r N < N*W r

theorem equivalence : rare fluct ↔ tight := by
  obtain ⟨c,K,p,g⟩ := quantitative
  constructor
  · intro h A L a
    let H := 1029*c*A
    have q : 2≤H := by unfold H; nlinarith
    have t : A≤H := by unfold H; nlinarith
    obtain ⟨B,r,N,b,u,v,l,w⟩ := h H (L+K) (by omega)
    have m := (g B r N (by omega) (by omega) (by omega) l).2
    refine ⟨B,r,N,by omega,by omega,by omega,l,?_⟩
    let M := N*W r
    have y : 2*B*M*(A*late r N) < 2*B*M*M := by
      have k := Nat.mul_le_mul_right (M^2) b
      unfold H M at *
      linarith only [Nat.mul_le_mul_left A m,
        Nat.mul_lt_mul_of_pos_left w (by omega : 0<B),k,
        Nat.zero_le (B*(N*W r)^2)]
    exact Nat.lt_of_mul_lt_mul_left y
  · intro h A L a
    obtain ⟨B,r,N,b,u,v,l,w⟩ := h (2*A) (L+K) (by omega)
    have m := (g B r N (by omega) (by omega) (by omega) l).1
    refine ⟨B,r,N,by omega,by omega,by omega,l,?_⟩
    have s : 0<N*W r := by omega
    linarith only [Nat.mul_le_mul_left A m,Nat.mul_lt_mul_of_pos_left w s]

theorem sufficient (h : tight) : ∀ x, 0<x → GateTest.Converges x :=
  TimedMean.sufficient (equivalence.mpr h)
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`TimedDensity.positive, #[`Erdos1135.ND.PositiveDensity.explicitSyracuseMixing_six,`Erdos1135.ND.PositiveDensity.exists_onePeriod_bounded_successful_full_core_mark,`Erdos1135.ND.PositiveDensity.exists_bounded_logarithmic_uniform_twoThirds_seed_of_mark,`Erdos1135.ND.PositiveDensity.explicit_count_ten46_from_supplied_margin_and_reference_height]),
    (`TimedShell.lower, #[`TimedDensity.positive]),
    (`TimedShell.twice, #[]),
    (`TimedShell.lift, #[`TimedShell.twice]),
    (`TimedShell.window, #[`TimedShell.lift]),
    (`TimedShell.cover, #[`TimedShell.window]),
    (`TimedShell.density, #[`TimedShell.lower,`TimedShell.cover]),
    (`TimedClock.track, #[]),
    (`TimedClock.ordinary, #[`TimedClock.track,`CollatzDensity.ordinaryStep]),
    (`TimedClock.compressed, #[`TimedClock.ordinary,`GuardClockWindow.lower]),
    (`TimedClock.safe, #[`GuardArmDrift.small]),
    (`TimedMean.direct, #[`TimedClock.compressed]),
    (`TimedMean.positive, #[`TimedShell.density,`TimedMean.direct]),
    (`TimedMean.partition, #[]),
    (`TimedMean.mean, #[`TimedMean.positive,`TimedMean.partition]),
    (`TimedMean.obstruction, #[`TimedMean.mean,`GridMoment.necessary,`TimedClock.safe]),
    (`TimedMean.sufficient, #[`TimedMean.obstruction]),
    (`TimedShift.early, #[]),
    (`TimedShift.move, #[`TimedShift.early]),
    (`TimedShift.period, #[`FuseCount.count]),
    (`TimedShift.full, #[`TimedShift.period]),
    (`TimedShift.cost, #[`TimedShift.full,`FuseWarm.wide]),
    (`TimedRows.common, #[`TimedShift.cost,`TimedShift.move]),
    (`TimedRows.pair, #[`TimedRows.common]),
    (`TimedRows.compare, #[`TimedRows.pair]),
    (`TimedRows.total, #[]),
    (`TimedRows.upper, #[`TimedRows.compare,`TimedRows.total]),
    (`TimedRows.lower, #[`TimedRows.compare,`TimedRows.total]),
    (`TimedProgression.ready, #[]),
    (`TimedProgression.lift, #[]),
    (`TimedProgression.frequent, #[`TimedMean.positive,`TimedProgression.lift,`TimedProgression.ready]),
    (`TimedProgression.missing, #[]),
    (`TimedProgression.gap, #[`TimedProgression.missing,`BoundaryDensity.both,`GridVisit.sound]),
    (`TimedProgression.sufficient, #[`TimedProgression.gap]),
    (`TimedPairs.inject, #[`TimedShift.move]),
    (`TimedPairs.fee, #[]),
    (`TimedPairs.perRow, #[`TimedPairs.inject,`TimedPairs.fee]),
    (`TimedVariance.internal, #[`TimedShift.cost,`TimedPairs.perRow]),
    (`TimedVariance.balance, #[`GridSpread.split]),
    (`TimedVariance.bounds, #[`TimedVariance.internal,`TimedVariance.balance]),
    (`TimedVariance.specialize, #[`TimedVariance.bounds]),
    (`TimedCriterion.quantitative, #[`TimedVariance.specialize,`TimedMean.positive]),
    (`TimedCriterion.equivalence, #[`TimedCriterion.quantitative]),
    (`TimedCriterion.sufficient, #[`TimedCriterion.equivalence,`TimedMean.sufficient])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end TimedCriterion
