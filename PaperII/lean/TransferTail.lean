import TransferBias
namespace Q3Transfer
open RankAudit RankAudit.Clock Finset Q2Audit Real
noncomputable section
theorem biased {E r : ℕ} (hr : r ≤ E) {u : ℝ} (a : 0 < u) (b : u ≤ 1/4)
    (h : (1/2+u)*(E:ℝ) ≤ r) :
    (E.choose r:ℝ) ≤ 2^E * exp (-(u^2)*E) := by
  have p : 0 < 1+u := by linarith
  have m : 0 < 1-u := by linarith
  have w : (1+u)^r * (1-u)^(E-r) * (E.choose r:ℝ) ≤ 2^E := by
    calc
      _ ≤ ∑ i ∈ range (E+1), (1+u)^i*(1-u)^(E-i)*(E.choose i:ℝ) :=
        single_le_sum (f:=fun i => (1+u)^i*(1-u)^(E-i)*(E.choose i:ℝ))
          (fun _ _ => by positivity) (mem_range.mpr (by omega))
      _ = _ := by rw [← add_pow,show 1+u+(1-u)=2 by ring]
  have L (x : ℝ) (px : 0 < x) : x-1 ≤ x*log x := by
    have g := log_le_sub_one_of_pos (inv_pos.mpr px)
    rw [log_inv] at g
    have e := mul_le_mul_of_nonneg_left g px.le
    rw [mul_sub,mul_inv_cancel₀ px.ne'] at e
    linarith
  have j : u^2*E ≤ log ((1+u)^r*(1-u)^(E-r)) := by
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub hr]
    apply le_of_mul_le_mul_left _ (mul_pos p m)
    have v : 0 ≤ (E:ℝ)-r := sub_nonneg.mpr (Nat.cast_le.mpr hr)
    have i := mul_le_mul_of_nonneg_left (L _ p) (mul_nonneg m.le (Nat.cast_nonneg r))
    have k := mul_le_mul_of_nonneg_left (L _ m) (mul_nonneg p.le v)
    linarith [mul_le_mul_of_nonneg_left h a.le, show 0 ≤ u^4*E by positivity]
  have e := exp_le_exp.mpr j
  rw [exp_log (by positivity)] at e
  rw [neg_mul, exp_neg,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (E.choose r) (α:=ℝ))).trans w
end
end Q3Transfer
#print axioms Q3Transfer.biased
