import FloorGoodLimit
import FloorBranchForest

/-! The harmonic weight of an antichain is charged to the density
of its common minimum. Returns of a node to itself are allowed. -/
namespace FloorAtomAntichain
open Finset Filter Q1Retention FloorAtomTail

theorem unique {Z : Finset ℕ}
    (a : ∀ z ∈ Z, ∀ k : ℕ, S^[k] z ∈ Z → S^[k] z = z)
    {z v x i j : ℕ} (hz : z ∈ Z) (hv : v ∈ Z) (e : S^[i] x=z) (f : S^[j] x=v) :
    z=v := by
  rcases le_total i j with l|l
  · have h : S^[j-i] z=v := by rw [←e,←Function.iterate_add_apply,Nat.sub_add_cancel l,f]
    exact (a z hz (j-i) (by rwa [h])).symm.trans h
  have h : S^[i-j] v=z := by rw [←f,←Function.iterate_add_apply,Nat.sub_add_cancel l,e]
  exact h.symm.trans (a v hv (i-j) (by rwa [h]))

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {b : ℕ} {Z : Finset ℕ},
    (∀ z ∈ Z, z%2=1 ∧ z%3≠0 ∧ minimum z=b) →
    (∀ z ∈ Z, ∀ k : ℕ, S^[k] z ∈ Z → S^[k] z = z) →
    (∑ z ∈ Z, 1/(z:ℝ)) ≤ C*EventualMinimum.mass b := by
  obtain ⟨C,c,g⟩ := FloorBranchForest.forest
  refine ⟨704*C,by positivity,?_⟩
  intro b Z p a
  have d : (∑ z ∈ Z, 1/(z:ℝ))/(8*C) ≤ 88*EventualMinimum.mass b := by
    apply FloorGoodLimit.bound
    have together : ∀ᶠ n : ℕ in atTop, ∀ z ∈ Z, ∃ A : Finset ℕ,
        (∀ x ∈ A, 0<x ∧ x<2^(11*(8*n+500)) ∧ (∃ j, S^[j] x=z) ∧ minimum x=b) ∧
          (n:ℝ)/(8*(C:ℝ)*z) ≤ ∑ x ∈ A, 1/(x:ℝ) := by
      rw [eventually_all_finset]
      intro z hz
      obtain ⟨o,u,e⟩ := p z hz
      filter_upwards [g z 0 o u] with n h
      obtain ⟨A,q,t⟩ := h
      refine ⟨A,?_,t⟩
      intro x hx
      obtain ⟨r,l,⟨j,v,_⟩,f⟩ := q x hx
      exact ⟨by omega,l,⟨_,v⟩,f.trans e⟩
    filter_upwards [together] with n h
    choose! A m t using h
    have dis : Set.PairwiseDisjoint (↑Z : Set ℕ) A := by
      intro z hz v hv ne
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,e⟩ := (m z hz x hx).2.2.1
      obtain ⟨j,f⟩ := (m v hv x hy).2.2.1
      exact ne (unique a hz hv e f)
    refine ⟨Z.biUnion A,?_,?_⟩
    · intro x hx
      obtain ⟨z,hz,q⟩ := mem_biUnion.mp hx
      obtain ⟨o,l,_,e⟩ := m z hz x q
      exact ⟨o,l,e⟩
    rw [sum_biUnion dis,sum_div,mul_sum]
    apply le_trans _ (sum_le_sum t)
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  rw [div_le_iff₀ (by positivity)] at d
  apply d.trans_eq
  push_cast
  ring

#print axioms unique
#print axioms bound
end FloorAtomAntichain
