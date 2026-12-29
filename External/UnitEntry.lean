import PeriodSpine

/-! The incoming mass after removing the distinguished spinal parent. -/
namespace UnitEntry
open PeriodMoment Q1Retention
noncomputable section

def f (x i j : ℕ) : ℝ :=
  match i,j with
  | 0,j => v j x
  | i+1,0 => v 0 (S^[i+1] x)
  | i+1,j+1 => v (j+1) (S^[i+1] x) - w (S^[i] x) * v j (S^[i] x)

theorem pos {x : ℕ} (a : x%2=1) (i j : ℕ) : 0 ≤ f x i j := by
  cases i with
  | zero => exact v_nonneg _ _
  | succ i =>
    cases j with
    | zero => exact v_nonneg _ _
    | succ j =>
      rw [f, Function.iterate_succ_apply']
      exact sub_nonneg.mpr (PeriodSpine.one (PeriodSpine.oddIter (by omega) a i) j)

#print axioms pos
end
end UnitEntry
