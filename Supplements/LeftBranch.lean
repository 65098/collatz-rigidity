import FloorBranchWindow
import FloorBranchFinite

namespace LeftBranch
open Finset EventualFloorFlow FloorCanonical FloorAtomTail Q1Retention FloorGoodDensity
open FloorBranchWindow
noncomputable section
variable {a b N x i j X : ℕ}

theorem noReturn (q : exit N b) (i : ℕ) : S^[i+1] b ≠ b := by
  intro e
  have g := q.2.trans (FloorSlowExit.follow q i).2.2
  rw [← Function.iterate_succ_apply, e] at g
  have u := min_le b 0
  exact (not_lt_of_ge (g.trans u)) q.1

theorem distinct (q : exit N b) (e : S^[j] a=b) :
    Set.InjOn (fun i => S^[i] a) ↑(Icc 1 j) := by
  have aux {i l : ℕ} (d : i<l) (h : i≤j) (r : S^[i] a=S^[l] a) : False := by
    apply noReturn q (l-i-1)
    rw [←e,←Function.iterate_add_apply,
      show l-i-1+1+j=j-i+l by omega, Function.iterate_add_apply, ←r,
      ←Function.iterate_add_apply, Nat.sub_add_cancel h]
  intro i hi l hl r
  rcases lt_trichotomy i l with d|d|d
  · exact (aux d (mem_Icc.mp hi).2 r).elim
  · exact d
  · exact (aux d (mem_Icc.mp hl).2 r.symm).elim
def Rows (C : ℕ) := ∀ {a j b : ℕ} {I : Finset ℕ}, I ⊆ Icc 1 j →
  Set.InjOn (fun i => S^[i] a) ↑(Icc 1 j) →
  (∀ i ∈ I, S^[i] a%2=1 ∧ S^[i] a%3≠0 ∧ minimum (S^[i] a)=b) →
  (∑ i ∈ I, 1/(S^[i] a:ℝ)) ≤ (C:ℝ)*EventualMinimum.mass b

theorem combine {D : ℕ} (v : Rows D)
    (p : exit N a) (q : exit (2*N) b) (h : least a=least x) (e : S^[j] a=b)
    :
    (N:ℝ)*(∑ i ∈ Icc 1 j, 1/(S^[i] a:ℝ)) ≤ (D:ℝ)*shell x N := by
  let f (i : ℕ) := minimum (S^[i] a)
  have m : Set.MapsTo f (Icc 1 j : Finset ℕ) (Ico N (2*N) : Finset ℕ) :=
    fun i hi => (FloorRayPeak.segment p q h e hi).2.2.2
  rw [←sum_fiberwise_of_maps_to m,mul_sum,shell,mul_sum]
  apply sum_le_sum
  intro z hz
  let A := (Icc 1 j).filter (fun i => f i=z)
  change (N:ℝ)*(∑ i ∈ A, 1/(S^[i] a:ℝ)) ≤ _
  rcases A.eq_empty_or_nonempty with d|⟨i,hi⟩
  · rw [d,sum_empty,mul_zero]
    exact mul_nonneg (by positivity) (nonneg _ _)
  obtain ⟨u,w⟩ := mem_filter.mp hi
  have r : least z=least x := by
    rw [←w,show f i=minimum (S^[i] a) from rfl,FloorPrefixPeak.least_minimum]
    exact (FloorRayPeak.segment p q h e u).2.2.1
  have t : (∑ i ∈ A, 1/(S^[i] a:ℝ)) ≤ (D:ℝ)*EventualMinimum.mass z := by
    apply v (filter_subset _ (Icc 1 j)) (distinct q e)
    intro i hi
    obtain ⟨l,y⟩ := mem_filter.mp hi
    obtain ⟨o,s,_⟩ := FloorRayPeak.segment p q h e l
    exact ⟨o,s,y⟩
  rw [term,if_pos r]
  apply le_trans (mul_le_mul (Nat.cast_le.mpr (mem_Ico.mp hz).1) t
    (by positivity) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {N a b x j : ℕ}, exit N a → exit (2*N) b →
    least a=least x → S^[j] a=b →
    (N:ℝ)*(∑ i ∈ Icc 1 j, 1/(S^[i] a:ℝ)) ≤ (C:ℝ)*shell x N := by
  obtain ⟨D,d,v⟩ := FloorBranchFinite.bound
  exact ⟨D,d,fun p q h e => combine (D:=D) v p q h e⟩

theorem count : ∃ C : ℕ, 0<C ∧ ∀ {N a b x j : ℕ}, exit N a → exit (2*N) b →
    least a=least x → S^[j] a=b →
    ∀ X : ℕ, ((small a j X).card:ℝ) ≤ (C:ℝ)*X*shell x N/N := by
  obtain ⟨D,d,v⟩ := bound
  exact ⟨D,d,fun p q h e => count_of_cost p q h e (v p q h e)⟩

theorem capped : ∃ C : ℕ, 0<C ∧ ∀ {N a b x j : ℕ} {A : ℝ},
    exit N a → exit (2*N) b → least a=least x → S^[j] a=b →
    shell x N ≤ A →
    ∀ X : ℕ, ((small a j X).card:ℝ) ≤ (C:ℝ)*X*A/N := by
  obtain ⟨D,d,v⟩ := count
  refine ⟨D,d,?_⟩
  intro N a b x j A p q h e t X
  exact (v p q h e X).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left t (by positivity)) (by positivity))

#print axioms noReturn
#print axioms distinct
#print axioms combine
#print axioms bound
#print axioms count
#print axioms capped
end
end LeftBranch
