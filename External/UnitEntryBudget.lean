import UnitEntryPeriod
import UnitEntry

/-! Divide out the cumulative weight before summing diagonals.
This avoids a separate disjointness argument for the incoming trees. -/
namespace UnitEntryBudget
open Finset PeriodMoment PeriodPropagation PeriodSpine Q1Retention CrossScale UnitEntry
noncomputable section
variable {x : ℕ}

def g (x i m : ℕ) := v m (S^[i] x) / weight x i

theorem bounds (a : x%2=1) (h : Function.Injective (run x)) (i : ℕ) :
    saved ≤ weight x i ∧ weight x i ≤ 1 := by
  have p : 0<x := by omega
  refine ⟨retained p i 0 (inj p h).injOn (fun _ _ => Nat.zero_le _), ?_⟩
  exact prod_le_one (fun j _ => (Real.exp_pos _).le.trans (low_one _ (orbitPos x p j)))
    (fun j _ => sub_le_self _ (by positivity))

theorem diff (a : x%2=1) (h : Function.Injective (run x)) (i m : ℕ) :
    g x (i+1) (m+1) - g x i m = f x (i+1) (m+1) / weight x (i+1) := by
  have p := saved_pos.trans_le (bounds a h i).1
  have z := saved_pos.trans_le (bounds a h (i+1)).1
  have e : weight x (i+1) = weight x i * w (S^[i] x) := prod_range_succ _ _
  unfold g
  rw [f,sub_div]
  congr 1
  rw [div_eq_div_iff p.ne' z.ne',e]
  ring

theorem row (a : x%2=1) (h : Function.Injective (run x)) (n m : ℕ) :
    (∑ i ∈ range (n+1), f x i (m+1)) + (∑ i ∈ range n, g x i m) ≤
      ∑ i ∈ range (n+1), g x i (m+1) := by
  rw [sum_range_succ',sum_range_succ' (f:=fun i => g x i (m+1)),add_right_comm]
  apply add_le_add _ (le_of_eq (by simp [f,g,weight]))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←le_sub_iff_add_le,diff a h]
  exact le_div_iff₀ (saved_pos.trans_le (bounds a h _).1) |>.mpr
    (mul_le_of_le_one_right (UnitEntry.pos a ..) (bounds a h _).2)

theorem shifted (a : x%2=1) (h : Function.Injective (run x)) (n M : ℕ) :
    (∑ j ∈ range (M+1), ∑ i ∈ range (n+1), f x i j) ≤
      ∑ i ∈ range (n+M+1), g x i M := by
  induction M with
  | zero =>
    simp only [Nat.add_zero,Nat.zero_add,range_one,sum_singleton]
    apply sum_le_sum
    intro i _
    have t : f x i 0 = v 0 (S^[i] x) := by cases i <;> rfl
    unfold g
    rw [←t]
    exact le_div_iff₀ (saved_pos.trans_le (bounds a h _).1) |>.mpr
      (mul_le_of_le_one_right (UnitEntry.pos a ..) (bounds a h _).2)
  | succ M ih =>
    rw [sum_range_succ,add_comm,←Nat.add_assoc n M 1]
    apply le_trans _ (row a h (n+M+1) M)
    exact add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun i _ _ => UnitEntry.pos a ..)) ih

theorem finite (a : x%2=1) (h : Function.Injective (run x)) (I : Finset ℕ)
    {n M : ℕ} (u : 2^n*x ≤ M) (s : ∀ i ∈ I, i ≤ n) :
    saved * (∑ i ∈ I, ∑ j ∈ range (M+1), f x i j) ≤ (M:ℝ)+1 := by
  rw [sum_comm]
  apply le_trans _ (total a h u)
  have sub : I ⊆ range (n+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (s i hi))
  have t := sum_le_sum (s := range (M+1)) (fun j _ =>
    sum_le_sum_of_subset_of_nonneg (f:=fun i => f x i j) sub
      (fun i _ _ => UnitEntry.pos a i j))
  apply le_trans (mul_le_mul_of_nonneg_left (t.trans (shifted a h n M)) saved_pos.le)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  unfold g
  rw [←mul_div_assoc,div_le_iff₀ (saved_pos.trans_le (bounds a h i).1),mul_comm saved]
  exact mul_le_mul_of_nonneg_left (bounds a h i).1 (v_nonneg ..)

theorem budget (a : x%2=1) (h : Function.Injective (run x)) (I : Finset ℕ) :
    UnitPacking.Budget saved I (f x) := by
  intro H
  let n := I.sup id
  exact ⟨max H (2^n*x),le_max_left ..,finite a h I (le_max_right ..)
    (fun i hi => le_sup (f:=id) hi)⟩

#print axioms shifted
#print axioms budget
end
end UnitEntryBudget

