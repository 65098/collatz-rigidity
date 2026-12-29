import UnitPackingPeak
import PeriodFlow

/-! For fixed prefix length n, the entire shifted rectangle lands in
one period once M dominates the finitely many initial values. -/
namespace UnitEntryBudget
open Finset PeriodMoment PeriodPropagation PeriodSpine Q1Retention CrossScale
noncomputable section

variable {x : ℕ}

theorem inside (a : x%2=1) {n M i : ℕ} (u : 2^n*x ≤ M) (l : i ≤ n+M) :
    S^[i] x ∈ period M := by
  have p : 0<x := by omega
  let b := i-M
  let j := i-b
  have e : j+b=i := by unfold j b; omega
  have h := (height x b).trans ((Nat.mul_le_mul_right x
    (Nat.pow_le_pow_right (by decide : 0<2) (show b ≤ n by unfold b; omega))).trans u)
  have m := PeriodPropagation.sub (orbitPos x p b) (oddIter p a b) h
  by_cases v : j=0
  · have ij : i=b := by omega
    rw [ij]
    refine mem_period.mpr ⟨orbitPos x p b,h.trans_lt ?_,oddIter p a b⟩
    have z : M < 2^M := Nat.lt_two_pow_self
    have y := Nat.pow_le_pow_left (show 2≤3 by decide) M
    omega
  apply m
  refine mem_image.mpr ⟨M-j,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_sub_self (by unfold j b; omega : j ≤ M),← Function.iterate_add_apply,e]

theorem total (a : x%2=1) (h : Function.Injective (run x))
    {n M : ℕ} (u : 2^n*x ≤ M) :
    (∑ i ∈ range (n+M+1), v M (S^[i] x)) ≤ (M:ℝ)+1 := by
  have p : 0<x := by omega
  apply le_trans _ (PeriodFlow.linear M)
  unfold PeriodFlow.massSum
  rw [← sum_image (inj p h).injOn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact inside a u (Nat.le_of_lt_succ (mem_range.mp hi))
  · exact fun _ _ _ => v_nonneg ..

#print axioms inside
#print axioms total
end
end UnitEntryBudget

