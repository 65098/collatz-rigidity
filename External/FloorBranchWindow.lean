import FloorBranchSum
import FloorRayPeak

namespace FloorBranchWindow
open Finset EventualFloorFlow FloorCanonical FloorAtomTail Q1Retention FloorGoodDensity
noncomputable section
variable {a b N x i j X : ℕ} {C : ℝ}

def small (a j X : ℕ) := (Icc 1 j).filter (fun i => S^[i] a ≤ X)

theorem count_of_cost (p : exit N a) (q : exit (2*N) b) (h : least a=least x)
    (e : S^[j] a=b)
    (r : (N:ℝ)*(∑ i ∈ Icc 1 j, 1/(S^[i] a:ℝ)) ≤ C*shell x N) (X : ℕ) :
    ((small a j X).card:ℝ) ≤ C*X*shell x N/N := by
  have t : (0:ℝ)<N := by exact_mod_cast (Nat.zero_le a).trans_lt p.1
  have u : ((small a j X).card:ℝ) ≤ X*(∑ i ∈ Icc 1 j, 1/(S^[i] a:ℝ)) := by
    rw [show ((small a j X).card:ℝ) = ∑ _i ∈ small a j X, (1:ℝ) by simp,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun i => S^[i] a ≤ X) (Icc 1 j)) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro i hi
    obtain ⟨l,g⟩ := mem_filter.mp (show i ∈ small a j X from hi)
    have o := (FloorRayPeak.segment p q h e l).1
    have d : (0:ℝ)<S^[i] a := by exact_mod_cast (show 0<S^[i] a by omega)
    rw [←mul_div_assoc,mul_one,one_le_div d]
    exact_mod_cast g
  rw [le_div_iff₀ t]
  apply le_trans (mul_le_mul_of_nonneg_right u t.le)
  linarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) X)]

def Rows (C : ℕ) := ∀ {a j b : ℕ} {I : Finset ℕ}, I ⊆ Icc 1 j →
  Function.Injective (fun i => S^[i] a) →
  (∀ i ∈ I, S^[i] a%2=1 ∧ S^[i] a%3≠0 ∧ minimum (S^[i] a)=b) →
  (∑ i ∈ I, 1/(S^[i] a:ℝ)) ≤ (C:ℝ)*EventualMinimum.mass b

theorem combine {D : ℕ} (v : Rows D)
    (p : exit N a) (q : exit (2*N) b) (h : least a=least x) (e : S^[j] a=b)
    (g : Function.Injective (fun i => S^[i] a)) :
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
    apply v (filter_subset _ (Icc 1 j)) g
    intro i hi
    obtain ⟨l,y⟩ := mem_filter.mp hi
    obtain ⟨o,s,_⟩ := FloorRayPeak.segment p q h e l
    exact ⟨o,s,y⟩
  rw [term,if_pos r]
  apply le_trans (mul_le_mul (Nat.cast_le.mpr (mem_Ico.mp hz).1) t
    (by positivity) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {N a b x j : ℕ}, exit N a → exit (2*N) b →
    least a=least x → S^[j] a=b → Function.Injective (fun i => S^[i] a) →
    (N:ℝ)*(∑ i ∈ Icc 1 j, 1/(S^[i] a:ℝ)) ≤ (C:ℝ)*shell x N := by
  obtain ⟨D,d,v⟩ := FloorBranchSum.bound
  exact ⟨D,d,fun p q h e g => combine (D:=D) v p q h e g⟩

theorem count : ∃ C : ℕ, 0<C ∧ ∀ {N a b x j : ℕ}, exit N a → exit (2*N) b →
    least a=least x → S^[j] a=b → Function.Injective (fun i => S^[i] a) →
    ∀ X : ℕ, ((small a j X).card:ℝ) ≤ (C:ℝ)*X*shell x N/N := by
  obtain ⟨D,d,v⟩ := bound
  exact ⟨D,d,fun p q h e g => count_of_cost p q h e (v p q h e g)⟩

theorem capped : ∃ C : ℕ, 0<C ∧ ∀ {N a b x j : ℕ} {A : ℝ},
    exit N a → exit (2*N) b → least a=least x → S^[j] a=b →
    Function.Injective (fun i => S^[i] a) → shell x N ≤ A →
    ∀ X : ℕ, ((small a j X).card:ℝ) ≤ (C:ℝ)*X*A/N := by
  obtain ⟨D,d,v⟩ := count
  refine ⟨D,d,?_⟩
  intro N a b x j A p q h e g t X
  exact (v p q h e g X).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left t (by positivity)) (by positivity))

#print axioms combine
#print axioms bound
#print axioms count
#print axioms capped
end
end FloorBranchWindow
