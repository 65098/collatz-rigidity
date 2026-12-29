import FloorGoodLimit
import FloorPrefixForest

/-! Distinct targets below a common ceiling have disjoint first-return
forests. A single sufficiently late shell budget then pays for all of them. -/
namespace FloorPrefixUnit
open Finset Filter Q1Retention FloorAtomTail
variable {X b C : ℕ} {Z : Finset ℕ}

def pool (C X z n : ℕ) : Prop :=
  ∃ A : Finset ℕ, (∀ x ∈ A, x%2=1 ∧ x<2^(11*(8*n+500)) ∧
    (∃ j, S^[j] x=z ∧ ∀ i<j, X<S^[i] x) ∧ minimum x=minimum z) ∧
    (n:ℝ)/(8*(C:ℝ)*X) ≤ ∑ x ∈ A, 1/(x:ℝ)

theorem combine (c : 0<C) (p : 1≤X) (u : ∀ z ∈ Z, z≤X ∧ minimum z=b)
    (w : ∀ z ∈ Z, ∀ᶠ n in atTop, pool C X z n) :
    (Z.card:ℝ) ≤ ((704*C:ℕ):ℝ)*X*EventualMinimum.mass b := by
  classical
  have together : ∀ᶠ n in atTop, ∀ z ∈ Z, pool C X z n := by
    rw [eventually_all_finset]
    exact w
  have d : (Z.card:ℝ)/(8*(C:ℝ)*X) ≤ 88 * EventualMinimum.mass b := by
    apply FloorGoodLimit.bound
    filter_upwards [together] with n h
    unfold pool at h
    choose! A m t using h
    have dis : Set.PairwiseDisjoint (↑Z : Set ℕ) A := by
      intro z hz v hv ne
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,e,a⟩ := (m z hz x hx).2.2.1
      obtain ⟨j,f,d⟩ := (m v hv x hy).2.2.1
      rcases lt_trichotomy i j with l|l|l
      · exact (d _ l).not_ge (e.le.trans (u z hz).1)
      · subst j
        exact ne (e.symm.trans f)
      exact (a _ l).not_ge (f.le.trans (u v hv).1)
    refine ⟨Z.biUnion A, ?_, ?_⟩
    · intro x hx
      obtain ⟨z,hz,q⟩ := mem_biUnion.mp hx
      obtain ⟨o,l,_,e⟩ := m z hz x q
      exact ⟨by omega,l,e.trans (u z hz).2⟩
    rw [sum_biUnion dis]
    apply le_trans _ (sum_le_sum t)
    rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  rw [div_le_iff₀ (by positivity)] at d
  apply d.trans_eq
  push_cast
  ring

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {X b : ℕ} {Z : Finset ℕ}, 1 ≤ X →
    (∀ z ∈ Z, z%2=1 ∧ z%3≠0 ∧ z≤X ∧ minimum z=b) →
    (Z.card:ℝ) ≤ (C:ℝ)*X*EventualMinimum.mass b := by
  obtain ⟨C,c,g⟩ := FloorPrefixForest.forest
  refine ⟨704*C,by positivity,?_⟩
  intro X b Z p a
  apply combine c p (fun z hz => (a z hz).2.2)
  intro z hz
  exact g X z p (a z hz).1 (a z hz).2.1 (a z hz).2.2.1

#print axioms combine
#print axioms bound
end FloorPrefixUnit
