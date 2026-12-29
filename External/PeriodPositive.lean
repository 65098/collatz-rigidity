import PeriodSite
import PeriodRate

/-! Bounds at positive integer representatives without importing a certificate. -/
namespace PeriodPositive
open Finset SyracuseOccupation SyracuseBalance StreamEdge PeriodMoment
noncomputable section

theorem point (n y : ℕ) (p : 0<n) :
    rho n y ≤ 7/2*(n:ℝ)*y+1 :=
  PeriodRate.scale n y (PeriodSite.prefix _ _ _ p)

theorem exponential (n y : ℕ) (p : 0<n) {r : ℝ} (h : 0<r) :
    2^n*P n y ≤ (7*y/(2*r)+1)*((2/3)*(1+r))^n :=
  PeriodRate.rate n y h (point n y p)

theorem explicit (n y : ℕ) (p : 0<n) :
    2^n*P n y ≤ (28*y+1)*(3/4:ℝ)^n := by
  convert exponential n y p (r := 1/8) (by norm_num) using 1
  ring_nf

theorem band (n Y : ℕ) (p : 0<n) {A : Finset ℕ}
    (a : A ⊆ period n) (h : ∀ y ∈ A, y ≤ Y) :
    (∑ x ∈ A, rho n x) ≤ 7/2*(n:ℝ)*Y + 1 := by
  have m : (∑ x ∈ A, (2*P n x - visits (7*n) n x)) ≤ PeriodDeficit.missing (7*n) n := by
    unfold PeriodDeficit.missing
    rw [← PeriodResidue.sum_period n]
    exact sum_le_sum_of_subset_of_nonneg a
      (fun x _ _ => sub_nonneg.mpr (SyracuseOccupation.bound _ _ _))
  rw [sum_sub_distrib, ← mul_sum] at m
  have d := m.trans (PeriodDeficit.total (7*n) n)
  have u := PeriodSite.period_prefix (7*n) n Y p A a h
  have t : 3^n * ((2:ℝ)^n * (3/4:ℝ)^(7*n)) ≤ 1 := by
    rw [pow_mul,← mul_pow,← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have i := mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (3:ℝ)^n)
  have j := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (3:ℝ)^n)
  push_cast at i
  rw [show (3:ℝ)^n * (7*n*(Y/3^n)) = 7*n*Y by field_simp] at i
  unfold rho
  rw [← mul_sum]
  linarith only [i,j,t]

#print axioms point
#print axioms exponential
#print axioms explicit
#print axioms band
end
end PeriodPositive
