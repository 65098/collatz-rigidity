import ForestSharpSelect

namespace ForestSharpGraph
open Finset

theorem thin (V : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (m r : ℕ)
    (h : ∀ i∈V,(V.filter (R i)).card≤m) (p : (2*m+1)*r<V.card) :
    ∃ S⊆V,r<S.card ∧ ∀ i∈S,∀ j∈S,i≠j → ¬R i j := by
  induction r generalizing V with
  | zero =>
    obtain ⟨x,X⟩ := card_pos.mp (show 0<V.card by simpa using p)
    exact ⟨{x},singleton_subset_iff.mpr X,by simp,by simp⟩
  | succ r ih =>
    rw [Nat.mul_succ] at p
    let B := fun i => V.filter fun j => R j i
    have n : 0<V.card := by omega
    obtain ⟨x,X,u⟩ := exists_min_image V (fun i => (B i).card) (card_pos.mp n)
    have l : (B x).card ≤ m := by
      apply Nat.le_of_mul_le_mul_left _ n
      calc
        _ = ∑ _i∈V, (B x).card := by simp
        _ ≤ ∑ i∈V, (B i).card := sum_le_sum u
        _ = ∑ i∈V, (V.filter (R i)).card := by
          simp_rw [B,card_filter]
          exact sum_comm
        _ ≤ ∑ _i∈V, m := sum_le_sum h
        _ = _ := by simp
    let C := insert x (B x ∪ V.filter (R x))
    have c : C.card ≤ 2*m+1 := by
      have := card_insert_le x (B x ∪ V.filter (R x))
      have := card_union_le (B x) (V.filter (R x))
      have := h x X
      unfold C
      omega
    have q := card_le_card_sdiff_add_card (s:=V) (t:=C)
    obtain ⟨S,s,a,b⟩ := ih (V \ C) (fun i I =>
      (card_le_card (filter_subset_filter (R i) sdiff_subset)).trans (h i (mem_sdiff.mp I).1)) (by omega)
    have fresh (i) (I : i∈S) := mem_sdiff.mp (s I)
    have out : x∉S := fun I => (fresh x I).2 (mem_insert_self ..)
    refine ⟨insert x S,insert_subset X (s.trans sdiff_subset),by rw [card_insert_of_notMem out]; omega,?_⟩
    intro i I j J ne e
    rcases mem_insert.mp I with rfl|Ii <;> rcases mem_insert.mp J with rfl|Jj
    · exact ne rfl
    · exact (fresh _ Jj).2 (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨(fresh _ Jj).1,e⟩)))
    · exact (fresh _ Ii).2 (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨(fresh _ Ii).1,e⟩)))
    exact b _ Ii _ Jj ne e

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSharpGraph.thin, #[`Finset.sum_comm,`Finset.exists_min_image,`Finset.card_union_le])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestSharpGraph
