import FuseState
namespace FuseRoot
open FuseState
noncomputable section

def a : ℝ := 4/7
def p : ℝ := 99/100
def root (c : ℤ) := Real.sqrt |(c:ℝ)|

theorem ap : 0 < a := by unfold a; norm_num
theorem pp : 0 < p := by unfold p; norm_num
theorem rootPos (c : ℤ) : 0 ≤ root c := Real.sqrt_nonneg _
theorem sq (c : ℤ) : root c ^ 2 = |(c:ℝ)| := Real.sq_sqrt (abs_nonneg _)

theorem light {x c : ℤ} {e : ℝ} (g : 0 ≤ e)
    (h : 2*|(x:ℝ)| ≤ |(c:ℝ)|+2*e^2) : root x ≤ 71/100*root c + e := by
  have w := rootPos c
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq]; rw [←sq c] at h
  nlinarith only [h,sq_nonneg (root c),mul_nonneg g w]

theorem heavy {x c : ℤ} {e : ℝ} (g : 0 ≤ e)
    (h : 2*|(x:ℝ)| ≤ 3*|(c:ℝ)|+2*e^2) : root x ≤ 123/100*root c + e := by
  have w := rootPos c
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq]; rw [←sq c] at h
  nlinarith only [h,sq_nonneg (root c),mul_nonneg g w]

theorem evenLo (c : ℤ) (u : c%2=0) : root (c/2) ≤ 71/100*root c := by
  have e : 2*|c/2| ≤ |c| := by simp only [abs_eq_max_neg]; omega
  have w : 2*|((c/2:ℤ):ℝ)| ≤ |(c:ℝ)| := by exact_mod_cast e
  simpa using light (x:=c/2) (c:=c) (e:=0) le_rfl (by simpa using w)

theorem evenHi (h : ℕ) (c : ℤ) (u : c%2=0) :
    root ((3*c+1-3^h)/2) ≤ 123/100*root c + Real.sqrt (3^h) := by
  have e := parity h
  have v : 0 < (3:ℤ)^h := by positivity
  have w : 2*|((3*c+1-3^h)/2)| ≤ 3*|c|+2*3^h := by
    simp only [abs_eq_max_neg]; omega
  apply heavy (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  exact_mod_cast w

theorem evenZero (c : ℤ) (u : c%2=0) :
    root ((3*c+1-3^0)/2) ≤ 123/100*root c := by
  have e : 2*|((3*c+1-3^0)/2)| ≤ 3*|c| := by norm_num;simp only [abs_eq_max_neg]; omega
  have w : 2*|(((3*c+1-3^0)/2:ℤ):ℝ)| ≤ 3*|(c:ℝ)| := by exact_mod_cast e
  simpa only [add_zero] using heavy (x:=(3*c+1-3^0)/2) (c:=c) (e:=0) le_rfl (by simpa using w)

theorem up (c : ℤ) (_u : c%2≠0) : root ((3*c+1)/2) ≤ 123/100*root c + 1 := by
  have e : 2*|((3*c+1)/2)| ≤ 3*|c|+2*1^2 := by simp only [abs_eq_max_neg]; omega
  apply heavy (by norm_num)
  exact_mod_cast e

theorem flip (c : ℤ) (_u : c%2≠0) : root ((1-3*c)/2) ≤ 123/100*root c + 1 := by
  have e : 2*|((1-3*c)/2)| ≤ 3*|c|+2*1^2 := by simp only [abs_eq_max_neg]; omega
  apply heavy (by norm_num)
  exact_mod_cast e

theorem down (h : ℕ) (c : ℤ) (_u : c%2≠0) :
    root ((c-3^h)/2) ≤ 71/100*root c + Real.sqrt (3^h) := by
  have e := parity h
  have v : 0 < (3:ℤ)^h := by positivity
  have w : 2*|((c-3^h)/2)| ≤ |c|+2*3^h := by simp only [abs_eq_max_neg]; omega
  apply light (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  exact_mod_cast w

theorem error (h : ℕ) : a^h*Real.sqrt (3^h) ≤ p^h := by
  apply le_of_sq_le_sq _ (pow_nonneg pp.le _)
  rw [mul_pow,Real.sq_sqrt (by positivity),←pow_mul,←pow_mul,mul_comm h 2,
    pow_mul,pow_mul p,←mul_pow]
  exact pow_le_pow_left₀ (by norm_num [a]) (by norm_num [a,p]) h
end
end FuseRoot
