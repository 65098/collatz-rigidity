import ForestStablePack

namespace ForestStableSelect
open Finset

theorem select {ι : Type} [Fintype ι] (V : Finset ℕ) (F : ι → ℕ → ℕ) (m r : ℕ)
    (h : ∀ j,∀ i∈V,(V.filter fun k => F j k=F j i).card≤m) (a : 0<Fintype.card ι)
    (p : Fintype.card ι*m*r<V.card) : ∃ U⊆V,r<U.card ∧ ∀ j,Set.InjOn (F j) U := by
  classical
  induction r with
  | zero =>
    obtain ⟨x,X⟩ := card_pos.mp (show 0<V.card by simpa using p)
    exact ⟨{x},singleton_subset_iff.mpr X,by simp,fun _ => by simp⟩
  | succ r ih =>
    rw [Nat.mul_succ] at p
    obtain ⟨U,s,c,g⟩ := ih (by omega)
    by_cases b : r+1<U.card
    · exact ⟨U,s,b,g⟩
    let B := fun j i => V.filter fun k => F j k=F j i
    let W := (univ : Finset ι).biUnion fun j => U.biUnion (B j)
    have l : W.card ≤ Fintype.card ι*m*(r+1) := by
      calc
        _ ≤ ∑ j : ι, (U.biUnion (B j)).card := card_biUnion_le
        _ ≤ ∑ _j : ι, ∑ _i ∈ U, m := by
          refine sum_le_sum fun j _ => card_biUnion_le.trans ?_
          exact sum_le_sum fun i I => h j i (s I)
        _ = _ := by simp [show U.card=r+1 by omega]; ring
    rw [Nat.mul_succ] at l
    obtain ⟨x,X,Y⟩ := not_subset.mp (show ¬V⊆W from fun t => by have := card_le_card t; omega)
    have fresh (j : ι) (i) (I : i∈U) : F j x≠F j i := by
      intro e
      exact Y (mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨i,I,mem_filter.mpr ⟨X,e⟩⟩⟩)
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp a
    have out : x∉U := fun I => fresh j x I rfl
    refine ⟨insert x U,insert_subset X s,by rw [card_insert_of_notMem out]; omega,?_⟩
    intro k i I t T e
    rcases mem_insert.mp I with rfl|Ii <;> rcases mem_insert.mp T with rfl|Tt
    · rfl
    · exact (fresh k _ Tt e).elim
    · exact (fresh k _ Ii e.symm).elim
    exact g k Ii Tt e

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestStableSelect.select, #[`Finset.card_biUnion_le,`Finset.card_le_card])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestStableSelect
