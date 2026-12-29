import PeriodPath

/-! A quantitative lower bound at a real orbit point. -/
namespace PeriodRetention
open Finset CrossScale Clock24 PeriodMoment Q1PortBudget
noncomputable section

def toll (x : ℕ) : ℝ := if x%2=0 then 0 else 1/(3*(x:ℝ))
def spent (x t : ℕ) := ∑ i ∈ range t, toll (run x i)

theorem price (x : ℕ) : Real.exp (-toll x) ≤ stepWeight x := by
  unfold toll stepWeight
  split
  · simp
  next h =>
    have p : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
    rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have a := Real.add_one_le_exp (1/(3*(x:ℝ)))
    have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 3*(x:ℝ))
    rw [mul_add,mul_one,mul_one_div_cancel (by positivity)] at b
    linarith

theorem lower (x t n : ℕ) :
    Real.exp (-spent x t) * v n x ≤ v (n + odds x t) (run x t) := by
  induction t with
  | zero => simp [spent,odds,run]
  | succ i ih =>
    rw [odds,run,← Nat.add_assoc,spent,sum_range_succ,neg_add,Real.exp_add,mul_comm
      (Real.exp _),mul_assoc]
    exact (mul_le_mul (price _) ih (mul_nonneg (Real.exp_pos _).le (v_nonneg _ _))
      ((Real.exp_pos _).le.trans (price _))).trans (PeriodPath.move _ _)

theorem witness {x : ℕ} (t : ℕ) {B : ℝ} (b : spent x t ≤ B) :
    Real.exp (-B) / x ≤ v (odds x t) (run x t) := by
  have a := lower x t 0
  rw [Nat.zero_add, v,PeriodPath.init,mul_one_div] at a
  exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg b))
    (Nat.cast_nonneg _)).trans a

theorem uniform {x : ℕ} (p : 0<x) (s : Summable (fun i => toll (run x i))) :
    ∃ c : ℝ, 0<c ∧ ∀ t, c ≤ v (odds x t) (run x t) := by
  refine ⟨Real.exp (-(∑' i, toll (run x i))) / x, by positivity, fun t => witness t ?_⟩
  exact s.sum_le_tsum _ (fun i _ => by unfold toll; split <;> positivity)

#print axioms price
#print axioms lower
#print axioms witness
#print axioms uniform
end
end PeriodRetention
