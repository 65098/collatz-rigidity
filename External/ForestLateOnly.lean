import ForestQuarter

namespace ForestLateOnly
open GuardSourceTower ForestQuarter Filter

theorem survives (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (A : ℕ) :
    ¬Summable (mass (IslandPortLateFee.long (clock A) IslandPortThin.base)) := by
  intro q
  let K := fun _ _ _ : ℕ => 0
  obtain ⟨_,h,_,_,v⟩ := (GuardFastWindow.forced bad (ForestFast.paid K) q A 0 (le_refl 0)).exists
  obtain ⟨B,F,S,I,J,_,light,s⟩ := v 64 le_rfl (by decide)
  obtain ⟨x,p,_⟩ := ForestPredict.avoid light ∅ (by simp)
  obtain ⟨e,r⟩ := s x p
  have t := r 0 (by simp)
  simp only [mul_zero,add_zero] at t
  apply t.not_ge
  apply GuardFastLength.short _ (ForestWindowGrid.sub _ _)
  have g := (ForestFast.gap K e).1.1
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left A (by omega)) _) _

open Lean in
run_cmd do
  let n := `ForestLateOnly.survives
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`GuardFastWindow.forced, `ForestFast.paid, `ForestPredict.avoid,
      `GuardFastLength.short, `ForestFast.gap] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestLateOnly
