import GuardMatchRows

namespace SourceDensity
open Filter StripClockCost GuardRunStack PrimitiveRoots Classical

noncomputable def pool (h : ℕ) := (Finset.range (2*2^h)).filter (StripClockCost.keep h)

theorem size (h : ℕ) : rate keep h = ((pool h).card : ℝ)/2^h := by
  unfold rate pool
  rw [GuardArmWalk.asSum, ← Finset.sum_boole]
  simp [WordCover.bit]

theorem often (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ᶠ h : ℕ in atTop, 2^h < (h+1)^2 * (pool h).card := by
  by_contra no
  have b : ∀ᶠ h : ℕ in atTop, (h+1)^2 * (pool h).card ≤ 2^h := by
    simpa only [not_frequently, not_lt] using no
  have s : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply TurnSeries.not_summable bad
  apply Summable.of_nonneg_of_le (fun _ => by unfold LeakSeries.term; positivity)
    partition (lossPaid.add ?_)
  apply Summable.of_norm_bounded_eventually s
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [b] with h l
  rw [size, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_comm]
  exact_mod_cast l

open Lean in
run_cmd do
  let n := `SourceDensity.often
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`TurnSeries.not_summable, `StripClockCost.partition, `StripClockCost.lossPaid,
      `SourceDensity.size] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end SourceDensity
