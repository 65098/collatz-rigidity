import FloorPrefixUnit
import FloorGoodDensity

/-! Group unit entrance targets by their permanent minima within one
canonical class, retaining the minimum as a weight. -/
namespace FloorPrefixPeak
open Finset FloorAtomTail FloorCanonical FloorGoodDensity

theorem least_minimum (z : ℕ) : least (minimum z) = least z := by
  suffices ∀ i, least (CrossScale.run z i) = least z from this _
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [CrossScale.run,FloorLaw.stable,ih]

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ (x N X : ℕ) (Z : Finset ℕ),
    (∀ z ∈ Z, z%2=1 ∧ z%3≠0 ∧ z≤X ∧ minimum z ∈ Ico N (2*N) ∧ least z=least x) →
    (N:ℝ)*Z.card ≤ (C:ℝ)*X*shell x N := by
  obtain ⟨C,c,f⟩ := FloorPrefixUnit.bound
  refine ⟨C,c,?_⟩
  intro x N X Z a
  have m : Set.MapsTo minimum (Z:Set ℕ) (Ico N (2*N): Finset ℕ) :=
    fun z hz => (a z hz).2.2.2.1
  rw [card_eq_sum_card_fiberwise m,Nat.cast_sum,mul_sum,shell,mul_sum]
  apply sum_le_sum
  intro b hb
  let A := Z.filter fun z => minimum z=b
  change (N:ℝ)*A.card ≤ _
  rcases A.eq_empty_or_nonempty with e|⟨z,hz⟩
  · rw [e,card_empty,Nat.cast_zero,mul_zero]
    exact mul_nonneg (by positivity) (nonneg _ _)
  obtain ⟨u,v⟩ := mem_filter.mp hz
  obtain ⟨o,_,l,_,r⟩ := a z u
  have p : least b=least x := by rw [←v,least_minimum,r]
  have k : (A.card:ℝ) ≤ (C:ℝ)*X*EventualMinimum.mass b := by
    apply f (by omega)
    intro y hy
    obtain ⟨q,d⟩ := mem_filter.mp hy
    obtain ⟨t,g,s,_⟩ := a y q
    exact ⟨t,g,s,d⟩
  rw [term,if_pos p]
  apply le_trans (mul_le_mul (Nat.cast_le.mpr (mem_Ico.mp hb).1) k
    (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

#print axioms least_minimum
#print axioms bound
end FloorPrefixPeak
