import FloorWord

/-! The peak of the shortcut deviation occurs within eight shell lengths
whenever its value is at least four. No assumption on its parity is used. -/
namespace FloorWord
open CrossScale Clock24 UnitWord

theorem clock {b j z h : ℕ} (r : 4≤z) (o : b%2=1) (e : run b j=z)
    (p : peak b j) (u : b<2*2^h) : j ≤ 8*h := by
  have a : (2:ℕ)^j ≤ 3^odds b j * 2^h := by
    have t := point r o e p
    have m := mul_le_mul_of_nonneg_left (show (b:ℝ) ≤ 2*2^h by exact_mod_cast u.le)
      (show 0 ≤ 2 * factor (odds b j) j from mul_nonneg (by norm_num) (factor_pos ..).le)
    have q := (show (4:ℝ) ≤ z by exact_mod_cast r).trans (t.trans m)
    rw [factor] at q
    field_simp at q
    exact_mod_cast (show (2:ℝ)^j ≤ 3^odds b j * 2^h by linarith only [q])
  have t : 19*odds b j ≤ 10*j := by
    have v := p 0 (Nat.zero_le _)
    simp only [odds,mul_zero,zero_add,add_zero] at v
    exact v
  have g : (3^odds b j)^152 ≤ (2:ℕ)^(133*j) := by
    rw [←pow_mul]
    apply (Nat.pow_le_pow_right (by decide : 0<3)
      (show odds b j*152 ≤ 80*j by omega)).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : (3:ℕ)^80 ≤ 2^133) _
  have v := Nat.pow_le_pow_left a 152
  rw [mul_pow,←pow_mul 2 j] at v
  have w := v.trans (Nat.mul_le_mul_right _ g)
  rw [←pow_mul 2 h,←pow_add] at w
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp w
  omega

#print axioms clock
end FloorWord
