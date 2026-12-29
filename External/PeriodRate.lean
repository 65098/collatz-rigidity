import PeriodMoment
import PeriodDeficit

/-! Conversion from occupation estimates to the 2^n rescaling used in
rStation 354. This file concerns positive representatives only. -/
namespace PeriodRate
open StreamEdge SyracuseBalance
noncomputable section

theorem absorb (n : ℕ) {r : ℝ} (p : 0 < r) :
    (n:ℝ) * r + 1 ≤ (1+r)^n := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [Nat.cast_succ,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h p.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg r)]

theorem scale (n y : ℕ)
    (pref : SyracuseOccupation.visits (7*n) n y ≤ ((7*n : ℕ):ℝ)*((y:ℝ)/3^n)) :
    rho n y ≤ 7/2*(n:ℝ)*y+1 := by
  have err := PeriodDeficit.deficit (7*n) n y
  have t : 3^n * ((2:ℝ)^n * (3/4:ℝ)^(7*n)) ≤ 1 := by
    rw [pow_mul,←mul_pow,←mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have p := mul_le_mul_of_nonneg_left pref (by positivity : 0 ≤ (3:ℝ)^n)
  have q := mul_le_mul_of_nonneg_left err (by positivity : 0 ≤ (3:ℝ)^n)
  push_cast at p
  rw [show (3:ℝ)^n * (7*n*(y/3^n)) = 7*n*y by field_simp] at p
  unfold rho
  linarith only [p,q,t]

theorem rate (n y : ℕ) {r : ℝ} (p : 0<r)
    (h : rho n y ≤ 7/2*(n:ℝ)*y+1) :
    2^n*P n y ≤ (7*y/(2*r)+1)*((2/3)*(1+r))^n := by
  have h1 := absorb n p
  have h2 : (n:ℝ) ≤ (1+r)^n/r := (le_div_iff₀ p).mpr (by linarith)
  have h3 : 1 ≤ (1+r)^n := one_le_pow₀ (by linarith)
  calc
    _ = (2/3:ℝ)^n*rho n y := by rw [rho,div_pow]; field_simp
    _ ≤ (2/3:ℝ)^n*((7*y/(2*r)+1)*(1+r)^n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have a := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (7:ℝ)/2*y)
      rw [show (7*(y:ℝ)/(2*r)+1)*(1+r)^n =
          (1+r)^n/r*(7/2*y)+(1+r)^n by field_simp]
      linarith only [a,h,h3]
    _ = _ := by rw [mul_pow]; ring

#print axioms scale
#print axioms rate
end
end PeriodRate
