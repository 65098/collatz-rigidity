import StripVolume

namespace ForestLowMass
open ActiveWalk StripVolume StripWidths GuardSourceTower GuardBloomCost ForestReturn IslandPortReturn

theorem halves (S : ℕ → Finset ℕ) (H : ℕ) :
    total S H ≤ (volume S 0 0 H + volume S 0 1 H)/2 := by
  unfold total volume
  simp only [Nat.zero_le, Finset.filter_true, Nat.sub_zero]
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have u : S j ⊆ fiber S 0 0 j ∪ fiber S 0 1 j := by
    intro y m
    simp [fiber,m]
    omega
  unfold mass
  rw [← add_div,← Nat.cast_add,div_div, pow_succ]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card u).trans (Finset.card_union_le _ _))) (by positivity)

theorem cap : ∃ C : ℝ, 0≤C ∧ ∀ K H : ℕ, total (StripVolume.low K) H ≤ C*((K:ℝ)+1) := by
  obtain ⟨D⟩ := existsBudget
  have f : front 0 0 (1,2) := Or.inl ⟨rfl,by decide⟩
  have g : front 0 1 (1,-1) := Or.inr ⟨rfl,by decide⟩
  refine ⟨7*(height D (1,2)+height D (1,-1)),?_,fun K H => ?_⟩
  · unfold height level
    push_cast
    linarith [D.free (1,2),D.free (1,-1)]
  apply (halves _ _).trans
  linarith only [lowBound D f K H, lowBound D g K H]

theorem paid (K : ℕ) : Summable (mass (StripVolume.low K)) := by
  obtain ⟨C,_,f⟩ := cap
  exact summable_of_sum_range_le (fun _ => by unfold mass; positivity) (f K)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLowMass.halves, #[`Finset.card_union_le]),
      (`ForestLowMass.cap, #[`ForestLowMass.halves, `StripVolume.lowBound, `ActiveWalk.existsBudget]),
      (`ForestLowMass.paid, #[`ForestLowMass.cap, `summable_of_sum_range_le])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLowMass
