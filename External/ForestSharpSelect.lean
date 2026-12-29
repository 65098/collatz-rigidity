import ForestStableSelect
-- Cross-column version of ForestStableSelect.select.

namespace ForestSharpSelect
open Finset

theorem select {ι : Type} [Fintype ι] (V : Finset ℕ) (F : ι → ℕ → ℕ) (m r : ℕ)
    (h : ∀ j,∀ y : ℕ,(V.filter fun k => F j k=y).card≤m) (a : 0<Fintype.card ι)
    (p : Fintype.card ι^2*m*r<V.card) : ∃ U⊆V,r<U.card ∧ ∀ i∈U,∀ k∈U,i≠k → ∀ j l,F j i≠F l k := by
  classical
  induction r with
  | zero =>
    obtain ⟨x,X⟩ := card_pos.mp (show 0<V.card by simpa using p)
    exact ⟨{x},singleton_subset_iff.mpr X,by simp,by simp⟩
  | succ r ih =>
    rw [Nat.mul_succ] at p
    obtain ⟨U,s,c,g⟩ := ih (by omega)
    by_cases b : r+1<U.card
    · exact ⟨U,s,b,g⟩
    let B := fun (j : ι × ι) i => V.filter fun k => F j.1 k=F j.2 i
    let W := (univ : Finset (ι × ι)).biUnion fun j => U.biUnion (B j)
    have l : W.card ≤ Fintype.card ι^2*m*(r+1) := by
      calc
        _ ≤ ∑ j : ι × ι, (U.biUnion (B j)).card := card_biUnion_le
        _ ≤ ∑ _j : ι × ι, ∑ _i ∈ U, m := by
          refine sum_le_sum fun j _ => card_biUnion_le.trans ?_
          exact sum_le_sum fun i _ => h j.1 (F j.2 i)
        _ = _ := by simp [show U.card=r+1 by omega]; ring
    rw [Nat.mul_succ] at l
    obtain ⟨x,X,Y⟩ := not_subset.mp (show ¬V⊆W from fun t => by have := card_le_card t; omega)
    have fresh (j l : ι) (i) (I : i∈U) : F j x≠F l i := by
      intro e
      exact Y (mem_biUnion.mpr ⟨(j,l),mem_univ _,mem_biUnion.mpr ⟨i,I,mem_filter.mpr ⟨X,e⟩⟩⟩)
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp a
    have out : x∉U := fun I => fresh j j x I rfl
    refine ⟨insert x U,insert_subset X s,by rw [card_insert_of_notMem out]; omega,?_⟩
    intro i I t T ne j l
    rcases mem_insert.mp I with rfl|Ii <;> rcases mem_insert.mp T with rfl|Tt
    · exact (ne rfl).elim
    · exact fresh j l _ Tt
    · exact (fresh l j _ Ii).symm
    exact g _ Ii _ Tt ne j l

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSharpSelect.select, #[`Finset.card_biUnion_le,`Finset.card_le_card])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestSharpSelect
