import HistoryEnergy
import PeriodPropagation
import Q3FiniteTree

/-!
A conditional bridge for a winning history row. The comparison value must
dominate the energy of the actual suffix. No existence, attainment or global
decay statement about a history maximum is assumed as an axiom.
-/
namespace HistoryRecord
open Finset HistoryEnergy Q1Retention PeriodPropagation
open PeriodMoment (v)
noncomputable section

theorem peel (x n : ℕ) :
    energy x (n+1) = Real.log (1 + 1 / (3*(x:ℝ))) + energy (S x) n := by
  rw [energy, sum_range_succ', energy, add_comm]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

theorem log_bound {x n : ℕ} {m V : ℝ}
    (row : m = energy x (n+1) - V) (cmp : energy (S x) n ≤ V) :
    m ≤ Real.log (1 + 1 / (3*(x:ℝ))) := by
  rw [row,peel]
  linarith only [cmp]

theorem charge (x : ℕ) : Real.log (1 + 1 / (3*(x:ℝ))) ≤ 1 / (3*(x:ℝ)) := by
  apply (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3*(x:ℝ)))).trans
  linarith

theorem bound {x n : ℕ} {m V : ℝ}
    (row : m = energy x (n+1) - V) (cmp : energy (S x) n ≤ V) :
    m ≤ 1 / (3*(x:ℝ)) :=
  (log_bound row cmp).trans (charge x)

/-- The same starting point is charged only against its own retained mass. -/
theorem retained_bound {x n : ℕ} {m V : ℝ} (p : 0 < x)
    (u : Set.InjOn (fun i => S^[i] x) ↑(range (n+1)))
    (row : m = energy x (n+1) - V) (cmp : energy (S x) n ≤ V) :
    3 * saved * m ≤ weight x (n+1) / x := by
  calc
    _ ≤ 3 * saved * (1 / (3*(x:ℝ))) :=
      mul_le_mul_of_nonneg_left (bound row cmp) (mul_nonneg (by norm_num) saved_pos.le)
    _ = saved / x := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (retained p (n+1) 0 u (fun _ _ => Nat.zero_le _)) (Nat.cast_nonneg _)

theorem site {x n : ℕ} {m V : ℝ} (p : 0 < x) (o : x%2 = 1)
    (u : Set.InjOn (fun i => S^[i] x) ↑(range (n+1)))
    (row : m = energy x (n+1) - V) (cmp : energy (S x) n ≤ V) :
    3 * saved * m ≤ v (n+1) (S^[n+1] x) := by
  have a := PeriodSpine.push p o 0 (n+1)
  rw [Nat.zero_add, v, PeriodPath.init, mul_one_div] at a
  exact (retained_bound p u row cmp).trans a

/-- The bound for distinct starts at a common endpoint uses only one copy
of the endpoint weight. -/
theorem tree {n y : ℕ} {m : ℕ → ℝ} {V : ℝ} {A : Finset ℕ} (o : y%2 = 1)
    (paths : ∀ x ∈ A, x%2 = 1 ∧ S^[n+1] x = y)
    (u : ∀ x ∈ A, Set.InjOn (fun i => S^[i] x) ↑(range (n+1)))
    (row : ∀ x ∈ A, m x = energy x (n+1) - V)
    (cmp : ∀ x ∈ A, energy (S x) n ≤ V) :
    3 * saved * (∑ x ∈ A, m x) ≤ v (n+1) y := by
  rw [mul_sum]
  apply le_trans _ (Q3FiniteTree.tree y (n+1) A o paths)
  apply sum_le_sum
  intro x hx
  have a := (paths x hx).1
  exact retained_bound (by omega) (u x hx) (row x hx) (cmp x hx)

/-- Group by actual endpoint. Distinct starts at the same endpoint share
a single budget, and each endpoint occurs at most once on the right. -/
theorem image {n : ℕ} {m V : ℕ → ℝ} {A : Finset ℕ}
    (o : ∀ x ∈ A, x%2 = 1)
    (u : ∀ x ∈ A, Set.InjOn (fun i => S^[i] x) ↑(range (n+1)))
    (row : ∀ x ∈ A, m x = energy x (n+1) - V (S^[n+1] x))
    (cmp : ∀ x ∈ A, energy (S x) n ≤ V (S^[n+1] x)) :
    3 * saved * (∑ x ∈ A, m x) ≤ ∑ y ∈ A.image (S^[n+1]), v (n+1) y := by
  rw [← sum_fiberwise_of_maps_to (t := A.image (S^[n+1])) (g := S^[n+1])
    (fun x hx => mem_image_of_mem _ hx), mul_sum]
  apply sum_le_sum
  intro y hy
  have oy : y%2 = 1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have a := o x hx
    exact PeriodSpine.oddIter (by omega) a _
  apply tree (V := V y) oy
  · intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact ⟨o x a,b⟩
  · intro x hx
    exact u x (mem_filter.mp hx).1
  · intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    rw [row x a,b]
  · intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    rw [← b]
    exact cmp x a

#print axioms image
#print axioms peel
#print axioms log_bound
#print axioms charge
#print axioms bound
#print axioms retained_bound
#print axioms site
#print axioms tree
end
end HistoryRecord
