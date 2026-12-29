import PeriodBudget

namespace PeriodCap
noncomputable section

def cap (x : ℝ) := x * min x 1

def gain (a b : ℝ) := cap (a+b) - cap a - cap b

variable {a b : ℝ}

theorem cap_nonneg (ha : 0 ≤ a) : 0 ≤ cap a :=
  mul_nonneg ha (le_min ha zero_le_one)

theorem cap_mono (ha : 0 ≤ a) (hab : a ≤ b) : cap a ≤ cap b :=
  mul_le_mul hab (min_le_min hab le_rfl) (le_min ha zero_le_one) (ha.trans hab)

theorem cap_sub (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ cap b - cap a ∧ cap b - cap a ≤ 2 * (b-a) := by
  refine ⟨sub_nonneg.mpr (cap_mono ha hab), ?_⟩
  unfold cap
  rcases le_total a 1 with h | h
  · rw [min_eq_left h]
    have hb := mul_le_mul_of_nonneg_left (min_le_right b 1) (sub_nonneg.mpr hab)
    have hx := mul_le_mul_of_nonneg_left (min_le_left b 1) ha
    have hy := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hab)
    linarith only [hb, hx, hy]
  · rw [min_eq_right h, min_eq_right (h.trans hab)]
    linarith only [hab]

theorem gain_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ gain a b := by
  have h := mul_le_mul_of_nonneg_left
    (min_le_min (le_add_of_nonneg_right hb : a ≤ a+b) (le_refl (1 : ℝ))) ha
  have k := mul_le_mul_of_nonneg_left
    (min_le_min (le_add_of_nonneg_left ha : b ≤ a+b) (le_refl (1 : ℝ))) hb
  unfold gain cap
  linarith only [h, k]

theorem gain_le (ha : 0 ≤ a) (hb : 0 ≤ b) : gain a b ≤ 2 * min a b := by
  unfold gain
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    have s := (cap_sub hb (le_add_of_nonneg_left ha : b ≤ a+b)).2
    linarith only [s, cap_nonneg ha]
  · rw [min_eq_right h]
    have s := (cap_sub ha (le_add_of_nonneg_right hb : a ≤ a+b)).2
    linarith only [s, cap_nonneg hb]

theorem gain_bounds (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ gain a b ∧ gain a b ≤ 2 * min a b :=
  ⟨gain_nonneg ha hb, gain_le ha hb⟩

#print axioms cap_sub
#print axioms gain_bounds
end
end PeriodCap
