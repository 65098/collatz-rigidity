import StripSigned
import SourceDensity

namespace SafeSources
open Filter StripClockCost GuardRunStack PrimitiveRoots Classical

noncomputable def pool (h : ℕ) := (SourceDensity.pool h).filter (StripSigned.Safe h)

theorem size (h : ℕ) : rate (fun j x => keep j x ∧ StripSigned.Safe j x) h =
    ((pool h).card : ℝ)/2^h := by
  unfold rate pool SourceDensity.pool
  rw [GuardArmWalk.asSum, Finset.filter_filter, ← Finset.sum_boole]
  simp [WordCover.bit]

theorem survives (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ¬Summable (rate (fun h x => keep h x ∧ StripSigned.Safe h x)) := by
  have u : ¬Summable (rate keep) := by
    intro s
    exact TurnSeries.not_summable bad (Summable.of_nonneg_of_le
      (fun _ => by unfold LeakSeries.term; positivity) partition (lossPaid.add s))
  have v := SparseFilter.remove keep _ u (StripSigned.paid 0)
  simpa only [StripSigned.Safe, and_assoc] using SparseFilter.remove _ _ v (StripSigned.paid 1)

theorem often (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ᶠ h : ℕ in atTop, 2^h < (h+1)^2 * (pool h).card := by
  by_contra no
  have b : ∀ᶠ h : ℕ in atTop, (h+1)^2 * (pool h).card ≤ 2^h := by
    simpa only [not_frequently, not_lt] using no
  have s : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply survives bad
  apply Summable.of_norm_bounded_eventually s
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [b] with h l
  rw [size, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_comm]
  exact_mod_cast l

open Lean in
run_cmd do
  for (n,deps) in #[
      (`SafeSources.size, #[`GuardArmWalk.asSum, `SafeSources.pool]),
      (`SafeSources.survives, #[`TurnSeries.not_summable, `StripClockCost.partition,
        `StripClockCost.lossPaid, `SparseFilter.remove, `StripSigned.paid]),
      (`SafeSources.often, #[`SafeSources.survives, `SafeSources.size])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end SafeSources
