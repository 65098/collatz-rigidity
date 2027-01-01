import TransferShell
namespace Q3Transfer
open RankAudit RankAudit.Clock Finset Q2Audit Real Filter Topology
noncomputable section
variable {Y X b n : ℕ}
theorem size (s : Regime Y X b n) (c : 3^(n+1)*X ≤ 2^(2*(n+1))*Y) :
    ((X:ℝ)+Y) / (shell Y X b (n+1)).mass ≤ 56*n := by
  rw [div_le_iff₀ s.massPos]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<3^n)
  have a := Nat.cast_le (α:=ℝ) |>.mpr c
  rw [pow_mul] at a
  push_cast at a
  rw [pow_succ,pow_succ (4:ℝ)] at a
  have w : (3:ℝ)^n ≤ (4:ℝ)^n := by gcongr;norm_num
  have h := s.weight
  linarith only [a,h,mul_le_mul_of_nonneg_right w (Nat.cast_nonneg Y)]

def remainder (n : ℕ) (u : ℝ) :=
  288*(n:ℝ)^2*(9/10:ℝ)^n+3456*(n:ℝ)^3*(3/4:ℝ)^n+2016*(n:ℝ)^3*fade u^n

theorem feeBound (s : Regime Y X b n) (c : 3^(n+1)*X ≤ 2^(2*(n+1))*Y) (u : ℝ) :
    (6*(n:ℝ)) * fee Y X n u / (shell Y X b (n+1)).mass ≤ remainder n u := by
  let m := (shell Y X b (n+1)).mass
  calc
    _ = 6*(n:ℝ)*(2*(6/5:ℝ)^n*(Y/m)+6*n*(4*(Y/m)+((X:ℝ)+Y)/m*fade u^n)) := by
      unfold fee m;ring
    _ ≤ 6*(n:ℝ)*(2*(6/5:ℝ)^n*Regime.decay n+6*n*(4*Regime.decay n+56*n*fade u^n)) := by
      have h : (Y:ℝ)/m ≤ Regime.decay n := s.massRatio
      have h' : ((X:ℝ)+Y)/m ≤ 56*n := size s c
      have : 0 < fade u := exp_pos _
      gcongr
    _ = _ := by
      unfold Regime.decay remainder
      rw [show (9/10:ℝ) = 6/5*(3/4) by norm_num,mul_pow]
      ring

theorem remLimit {u : ℝ} (a : 0 < u) :
    Tendsto (fun n => remainder n u) atTop (𝓝 0) := by
  have x := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)).const_mul 288
  have y := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul 3456
  have z := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (exp_pos (-(u^2)/4)).le (exp_lt_one_iff.mpr (by nlinarith))).const_mul 2016
  simpa only [mul_zero,add_zero,remainder,fade,mul_assoc] using ((x.add y).add z)
end
end Q3Transfer
#print axioms Q3Transfer.feeBound
#print axioms Q3Transfer.remLimit
