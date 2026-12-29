import ForestCap

namespace ForestThin
open GuardBloomWindow GuardSourceGrid GuardSourceTower Filter

theorem paid (H w d r : ℕ → ℕ)
    (low : ∀ᶠ h in atTop, h+1≤(r h)^2)
    (high : ∀ᶠ h in atTop, (r h)^2≤h+1+w h)
    (s : Summable (fun h => 1/(r h:ℝ))) :
    Summable (mass (fun h => rows (clip (H h)) (w h) (d h+1) h)) := by
  obtain ⟨C,_,cap⟩ := ForestCap.cap
  apply Summable.of_norm_bounded_eventually (s.mul_left C)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [low,high] with h a b
  rw [Real.norm_of_nonneg (by unfold mass; positivity)]
  have p : 0 < r h := by
    by_contra! z
    rw [show r h=0 by omega] at a
    simp at a
  have q : 0 < (r h:ℝ) := by exact_mod_cast p
  rw [← mul_div_assoc,mul_one,le_div_iff₀ q,mul_comm]
  exact cap h (w h) (d h) (H h) (r h) _ (Finset.Subset.refl _) a b

theorem quartic (H d : ℕ → ℕ) :
    Summable (mass (fun h => rows (clip (H h)) ((h+1)^4) (d h+1) h)) := by
  apply paid H (fun h => (h+1)^4) d (fun h => (h+1)^2)
  · exact Eventually.of_forall fun h => by
      rw [← pow_mul]
      simpa using Nat.pow_le_pow_right (Nat.succ_pos h) (by decide : 1 ≤ 2*2)
  · exact Eventually.of_forall fun h => by
      rw [← pow_mul]
      exact Nat.le_add_left _ _
  · have s := GuardBloomWindow.rents
    unfold GuardBloomWindow.rent at s
    simpa using s

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestThin.paid, #[`ForestCap.cap, `Summable.of_norm_bounded_eventually]),
      (`ForestThin.quartic, #[`ForestThin.paid, `GuardBloomWindow.rents])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestThin
