import GuardRatioHarmonic
import ForestTwin

namespace ForestTwinHarmonic
open ForestTwin GuardRatioHarmonic GuardSourceTower GuardBloomCost Filter Classical

variable (K : ℕ → ℕ → ℕ → ℕ) {A : ℕ → ℕ}

theorem fits : Fits (pool K A) := by
  intro i x p
  exact fitsPool i (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp p).1).1).1

theorem survives (va : IslandPortIterLog.Valid A) (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x)
    (R : ℝ) :
    ¬Summable (mass (fun i => pool K A i \ cheap (pool K A) R i)) :=
  ForestRich.remove (ForestTwin.survives bad K va) (GuardRatioHarmonic.paid _ R (fits K))

theorem often (va : IslandPortIterLog.Valid A) (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x)
    (R : ℝ) : ∃ᶠ i in atTop, ∃ x∈pool K A i, R < elapsed (pool K A) i x := by
  by_contra! no
  apply survives K va bad R
  apply summable_zero.congr_atTop
  filter_upwards [no] with i h
  have e : pool K A i ⊆ cheap (pool K A) R i :=
    fun x p => Finset.mem_filter.mpr ⟨p,h x p⟩
  simp [mass, Finset.sdiff_eq_empty_iff_subset.mpr e]

theorem sufficient (va : IslandPortIterLog.Valid A) {R : ℝ}
    (q : ∀ᶠ i in atTop, ∀ x∈pool K A i, elapsed (pool K A) i x ≤ R) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra n
  obtain ⟨i,⟨y,v,a⟩,b⟩ := ((often K va ⟨x,p,n⟩ R).and_eventually q).exists
  exact a.not_ge (b y v)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTwinHarmonic.survives, #[`ForestTwin.survives, `ForestRich.remove,
        `GuardRatioHarmonic.paid, `ForestTwinHarmonic.fits]),
      (`ForestTwinHarmonic.often, #[`ForestTwinHarmonic.survives]),
      (`ForestTwinHarmonic.sufficient, #[`ForestTwinHarmonic.often, `CollatzGoal.criterion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTwinHarmonic
