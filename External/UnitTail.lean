import UnitTailMoment

/-! Both geometric tails from integer clock inequalities, via tenth powers. -/
namespace UnitTail
open Finset
noncomputable section
variable {A : Finset (List ℕ)} {j B s : ℕ}

theorem upper_factor (h : 21*j+10*B ≤ 10*s) :
    ((41/40:ℝ)/(2-41/40))^j ≤
      ((40/41:ℝ)^B * (999/1000)^j) * (41/40)^s := by
  rw [show (40/41:ℝ) = (41/40)⁻¹ by norm_num, inv_pow, inv_mul_eq_div,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, ←pow_mul, ←pow_mul, ←pow_mul, ←pow_mul,
    Nat.mul_comm j, Nat.mul_comm B, Nat.mul_comm s, pow_mul, pow_mul (999/1000:ℝ)]
  calc
    _ ≤ ((999/1000:ℝ)^10 * (41/40)^21)^j * (41/40)^(10*B) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    _ = ((999/1000:ℝ)^10)^j * (41/40)^(21*j+10*B) := by
      rw [mul_pow,mul_assoc,←pow_mul (41/40:ℝ),←pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)

theorem lower_factor (h : 10*s+10*B ≤ 19*j) :
    ((40/41:ℝ)/(2-40/41))^j ≤
      ((40/41:ℝ)^B * (999/1000)^j) * (40/41)^s := by
  apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
  calc
    _ = (((40/41:ℝ)/(2-40/41))^10)^j := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ ((40/41:ℝ)^19 * (999/1000)^10)^j :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (40/41:ℝ)^(19*j) * ((999/1000)^j)^10 := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm 10 j]
    _ ≤ (40/41:ℝ)^(10*s+10*B) * ((999/1000)^j)^10 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
        (by positivity)
    _ = _ := by rw [pow_add,Nat.mul_comm 10 s,Nat.mul_comm 10 B,pow_mul,pow_mul,mul_pow,mul_pow]; ring

theorem tilt (h : words A j) {t c : ℝ} (p : 0 < t) (q : t < 2) (r : 0 ≤ c)
    (u : ∀ w ∈ A, (t/(2-t))^j ≤ c*t^w.sum) :
    (∑ w ∈ A, (1/2:ℝ)^w.sum) ≤ c := by
  apply le_of_mul_le_mul_left _ (show 0 < (t/(2-t))^j from
    pow_pos (div_pos p (by linarith)) _)
  rw [mul_comm _ c,mul_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (moment h p.le q) r)
  rw [mul_sum]
  apply sum_le_sum
  intro w hw
  apply (mul_le_mul_of_nonneg_right (u w hw) (by positivity : 0 ≤ (1/2:ℝ)^w.sum)).trans
  rw [mul_assoc,← mul_pow, mul_one_div]

theorem upper (h : words A j) (u : ∀ w ∈ A, 21*j+10*B ≤ 10*w.sum) :
    (∑ w ∈ A, (1/2:ℝ)^w.sum) ≤ (40/41:ℝ)^B * (999/1000)^j :=
  tilt (t:=41/40) h (by norm_num) (by norm_num) (by positivity)
    (fun w hw => upper_factor (u w hw))

theorem lower (h : words A j) (u : ∀ w ∈ A, 10*w.sum + 10*B ≤ 19*j) :
    (∑ w ∈ A, (1/2:ℝ)^w.sum) ≤ (40/41:ℝ)^B * (999/1000)^j :=
  tilt (t:=40/41) h (by norm_num) (by norm_num) (by positivity)
    (fun w hw => lower_factor (u w hw))

theorem both (h : words A j)
    (u : ∀ w ∈ A, 21*j+10*B ≤ 10*w.sum ∨ 10*w.sum + 10*B ≤ 19*j) :
    (∑ w ∈ A, (1/2:ℝ)^w.sum) ≤ 2 * (40/41:ℝ)^B * (999/1000)^j := by
  let P := fun w : List ℕ => 21*j+10*B ≤ 10*w.sum
  have a : words (A.filter P) j := fun w hw => h w (mem_filter.mp hw).1
  have b : words (A.filter (fun w => ¬ P w)) j := fun w hw => h w (mem_filter.mp hw).1
  rw [← sum_filter_add_sum_filter_not A P, mul_assoc, two_mul]
  exact add_le_add (upper a (fun _ hw => (mem_filter.mp hw).2))
    (lower b (fun w hw => (u w (mem_filter.mp hw).1).resolve_left (mem_filter.mp hw).2))

#print axioms upper_factor
#print axioms lower_factor
#print axioms tilt
#print axioms upper
#print axioms lower
#print axioms both
end
end UnitTail
