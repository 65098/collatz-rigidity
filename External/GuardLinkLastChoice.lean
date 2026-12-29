-- Lean 4.30.0-rc2. Symmetric exclusion version of ForestStableSelect.select.
import GuardLinkLastMass
namespace GuardLinkLastChoice
open Finset Classical GuardLinkLastBall
theorem select {ι : Type} [Fintype ι] [Nonempty ι] (V : Finset ℕ) (F : ι → ℕ → ℕ) (n m r : ℕ)
    (h : ∀ j,∀ i∈V,(V.filter fun k => near n (F j i) (F j k)).card≤m)
    (p : Fintype.card ι*m*r<V.card) :
    ∃ U⊆V,r<U.card ∧ ∀ i∈U,∀ k∈U,i≠k → ∀ j,¬near n (F j i) (F j k) := by
  induction r with
  | zero =>
    obtain ⟨x,X⟩ := card_pos.mp (show 0<V.card by simpa using p)
    exact ⟨{x},singleton_subset_iff.mpr X,by simp,by simp⟩
  | succ r ih =>
    rw [Nat.mul_succ] at p
    obtain ⟨U,s,c,g⟩ := ih (by omega)
    by_cases b : r+1<U.card
    · exact ⟨U,s,b,g⟩
    let B := fun j i => V.filter fun k => near n (F j i) (F j k)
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
    have fresh (j : ι) (i) (I : i∈U) : ¬near n (F j i) (F j x) := by
      intro e
      exact Y (mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨i,I,mem_filter.mpr ⟨X,e⟩⟩⟩)
    obtain ⟨j⟩ := (inferInstance : Nonempty ι)
    have out : x∉U := fun I => fresh j x I (by simp [near,agree])
    refine ⟨insert x U,insert_subset X s,by rw [card_insert_of_notMem out]; omega,?_⟩
    intro i I k K e z
    rcases mem_insert.mp I with rfl|Ii <;> rcases mem_insert.mp K with rfl|Kk
    · exact False.elim (e rfl)
    · exact fun t => fresh z k Kk (symm t)
    · exact fresh z i Ii
    exact g i Ii k Kk e z
#print axioms select
end GuardLinkLastChoice
