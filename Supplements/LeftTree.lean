import ForestReverseBound
namespace LeftTree
open ForestReverseTree CrossScale Finset

theorem membership {x y k : ℕ} : x∈tree y k ↔ run x k=y := by
  refine ⟨?_,cover⟩
  induction k generalizing y with
  | zero => exact fun h => mem_singleton.mp h
  | succ k ih =>
    rw [tree,mem_union,run]
    rintro (h|h)
    · rw [ih h,T]
      split <;> omega
    · split at h
      · rw [ih h,T]
        split <;> omega
      · exact absurd h (notMem_empty _)

theorem preimages (y r : ℕ) (A : Finset ℕ)
    (h : ∀ x∈A,run x (2*r)=y) : A.card ≤ 417*2^r :=
  le_trans (card_le_card (show A ⊆ tree y (2*r) from fun _ h' => membership.mpr (h _ h')))
    (ForestReverseBound.bound y r)

#print axioms membership
#print axioms preimages
end LeftTree
