import ForestIncidence

namespace ForestWordOverlap
open Finset

theorem overlap (V : Finset ℕ) (S : ℕ → Finset ℕ) (U : Finset ℕ) (L K : ℕ)
    (p : ∀ i∈V, S i⊆U ∧ L≤(S i).card)
    (h : U.card*(K*V.card+U.card)<V.card*L^2) :
    ∃ i∈V, ∃ j∈V, i≠j ∧ K<(S i∩S j).card := by
  by_contra! small
  let W := fun x => V.filter fun i => x∈S i
  have swap (g : ℕ → ℕ) :
      (∑ x∈U, (W x).card*g x) = ∑ i∈V, ∑ x∈S i, g x := by
    simp_rw [← smul_eq_mul,← sum_const,W,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i u
    rw [← sum_filter, show (U.filter fun x => x∈S i) = S i from by
      ext x
      exact mem_filter.trans ⟨And.right,fun b => ⟨(p i u).1 b,b⟩⟩]
  have lo : V.card*L ≤ ∑ x∈U, (W x).card := by
    have e := swap (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one] at e
    rw [e,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i u => (p i u).2
  have row (i) (u : i∈V) : (∑ x∈S i, (W x).card) ≤ K*V.card+U.card := by
    simp_rw [W,card_filter]
    rw [sum_comm,← sum_erase_add _ _ u]
    apply Nat.add_le_add
    · rw [mul_comm,← smul_eq_mul,← sum_const]
      apply le_trans _ (sum_le_sum_of_subset (erase_subset i V))
      apply sum_le_sum
      intro j v
      rw [← card_filter,show (S i).filter (fun x => x∈S j) = S i∩S j by ext; simp]
      exact small i u j (mem_erase.mp v).2 (mem_erase.mp v).1.symm
    rw [← card_filter]
    exact card_le_card ((filter_subset _ _).trans (p i u).1)
  have hi : (∑ x∈U,(W x).card^2) ≤ V.card*(K*V.card+U.card) := by
    simp_rw [pow_two]
    rw [swap (fun x => (W x).card),← smul_eq_mul,← sum_const]
    exact sum_le_sum row
  have pos : 0<V.card := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
  apply (Nat.mul_lt_mul_of_pos_left h pos).not_ge
  rw [← mul_assoc V.card V.card,← pow_two,← mul_pow,mul_left_comm V.card U.card]
  apply (Nat.pow_le_pow_left lo 2).trans
  apply le_trans sq_sum_le_card_mul_sum_sq
  simp only [Nat.cast_id]
  exact Nat.mul_le_mul_left _ hi

open Lean in
run_cmd do
  let n := `ForestWordOverlap.overlap
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`sq_sum_le_card_mul_sum_sq, `Finset.sum_comm, `Finset.sum_erase_add] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestWordOverlap
