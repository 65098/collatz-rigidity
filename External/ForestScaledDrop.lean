import StripScaled
import IslandPortLocalMass

namespace ForestScaledDrop
open GuardSourceTower IslandPortThin IslandPortLateFee Classical
open IslandPortLocalMass (early)
noncomputable section

def drop (T : ℕ → ℕ) (C : ℝ) (w h : ℕ) :=
  ForestSparse.dense h ∪ (long T base h ∪
    (Finset.range (2^w)).biUnion (fun r => StripScaled.poor (early T) C w r h))

variable {T : ℕ → ℕ} {C : ℝ}
theorem paid (q : Summable (mass (long T base))) (c : 0≤C) (w : ℕ) :
    Summable (mass (drop T C w)) := by
  have fit : ∀ j, early T j ⊆ Finset.range (2^(j+1)) := fun j =>
    Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (GuardBloomCost.fitsPool j))
  have z : Summable fun h => ∑ r∈Finset.range (2^w), mass (StripScaled.poor (early T) C w r) h :=
    summable_sum fun r a => StripScaled.paid fit c (Finset.mem_range.mp a)
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ (ForestSparse.paid.add (q.add z))
  intro h
  simp only [mass,← Finset.sum_div,← add_div,← Nat.cast_sum,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)) _))) (by positivity)

end
open Lean in
run_cmd do
  let n := `ForestScaledDrop.paid
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`StripScaled.paid, `ForestSparse.paid, `ForestScaledDrop.drop] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestScaledDrop
