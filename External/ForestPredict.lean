import IslandPortPredictBand

namespace ForestPredict
open IslandPortOnline IslandPortPredictBand Classical

theorem avoid {L B : ℕ} {D : ℕ → ℕ} {S : Finset ℕ} {I J : ℕ → ℕ → ℕ}
    (q : Light L B D S I J) (Z : Finset ((Fin B → ℕ) → ℕ → ℕ → ℝ))
    (l : Z.card ≤ 2^(gain L*B)) :
    ∃ x∈S, ∀ z∈Z, x∉hits L B D S I J z := by
  by_cases ne : Z.Nonempty
  · let f := hits L B D S I J
    obtain ⟨z,_,best⟩ := Finset.exists_max_image Z (fun y => (f y).card) ne
    have bound : (Z.biUnion f).card < S.card := by
      calc
        _ ≤ ∑ y∈Z, (f y).card := Finset.card_biUnion_le
        _ ≤ Z.card • (f z).card := Finset.sum_le_card_nsmul _ _ _ best
        _ ≤ (f z).card * 2^(gain L*B) := by
          rw [smul_eq_mul,mul_comm]
          exact Nat.mul_le_mul_left _ l
        _ < _ := single q z
    by_contra! h
    exact bound.not_ge (Finset.card_le_card (show S ⊆ Z.biUnion f from
      fun x hx => Finset.mem_biUnion.mpr (h x hx)))
  · have a := single q (fun _ _ _ => 0)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt a)
    exact ⟨x,hx,fun z hz => (ne ⟨z,hz⟩).elim⟩

open Lean in
run_cmd do
  let n := `ForestPredict.avoid
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`IslandPortPredictBand.single, `Finset.card_biUnion_le] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestPredict
