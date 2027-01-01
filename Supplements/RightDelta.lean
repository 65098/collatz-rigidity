import StripWidths
namespace RightDelta
open StripWidths ActiveWalk
theorem necessary (D : Budget) {h x : ℕ} (v : Regular h x) {δ : ℝ} (a : 0<δ)
    {w : ℕ} (b : StripLaw.portion h x w ≤ δ) :
    (1/δ^2-1)*(gap h x:ℝ)^2/3 ≤ w := by
  have k := (twoSided D v w).2.1.trans (mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg _))
  have u := pow_le_pow_left₀ (Nat.cast_nonneg _) k 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at u
  field_simp
  nlinarith only [u]
theorem sufficient (D : Budget) {h x : ℕ} (v : Regular h x) {δ : ℝ} (a : 0<δ) :
    StripLaw.portion h x (⌈29*(D.B+2)*gap h x/δ⌉₊^2) ≤ δ := by
  let N := 29*(D.B+2)*gap h x
  have j : 0<N := mul_pos (by linarith [D.pos]) (Nat.cast_pos.mpr (twoSided D v 0).1)
  have l : N/δ ≤ (⌈N/δ⌉₊:ℝ) := Nat.le_ceil _
  have u := (twoSided D v (⌈N/δ⌉₊^2)).2.2
  rw [show (⌈N/δ⌉₊^2).sqrt=⌈N/δ⌉₊ by rw [pow_two,Nat.sqrt_eq]] at u
  apply le_of_mul_le_mul_left _ ((div_pos j a).trans_le l)
  exact u.trans ((div_le_iff₀ a).mp l)
#print axioms necessary
#print axioms sufficient
end RightDelta
