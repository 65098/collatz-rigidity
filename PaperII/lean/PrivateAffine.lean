import PrivateGap
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Q2Audit
variable {α : Type*} {x r E : α → ℕ} {t : α → ℝ} {P D : ℕ} {y L U : ℝ}

theorem affineGap
    (aff : ∀ a, (3:ℝ)^r a * x a = 2^E a * (y-t a))
    (scale : ∀ a, (2:ℝ)^E a ≤ L * 3^r a)
    (span : ∀ a b, r a ≤ r b + D)
    (lo : ∀ a, 0 ≤ t a) (hi : ∀ a, t a ≤ U)
    (budget : L * 3^D * U < P) : Gap x P := by
  have aux (a b : α) (h : E b ≤ E a) :
      ∃ i l e : ℕ, Close (3^i * x a) (2^e * (3^l * x b)) P := by
    let m := min (r a) (r b)
    have hm : m ≤ r a := min_le_left _ _
    have hn : m ≤ r b := min_le_right _ _
    have hd : r a ≤ m+D := by
      have := span a b
      unfold m
      omega
    let u := 3^(r a-m)*x a
    let w := 2^(E a-E b)*(3^(r b-m)*x b)
    refine ⟨r a-m,r b-m,E a-E b,?_⟩
    change Close u w P
    have H : (3:ℝ)^m * ((u:ℝ) - w) = 2^E a * (t b - t a) := by
      unfold u w
      push_cast
      rw [mul_sub,← mul_assoc,← pow_add,Nat.add_sub_of_le hm,aff a,
          mul_left_comm ((3:ℝ)^m) ((2:ℝ)^(E a-E b)),← mul_assoc ((3:ℝ)^m),
          ← pow_add,Nat.add_sub_of_le hn,aff b,← mul_assoc,← pow_add,Nat.sub_add_cancel h]
      ring
    have ls : 0 ≤ L := by
      by_contra! bad
      exact (not_lt_of_ge (scale a)) ((mul_neg_of_neg_of_pos bad (by positivity)).trans (by positivity))
    have us := (lo a).trans (hi a)
    have H' : (2:ℝ)^E a * U < 3^m * P := by
      calc
        _ ≤ L * 3^(m+D) * U := mul_le_mul_of_nonneg_right ((scale a).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hd) ls)) us
        _ = 3^m * (L * 3^D * U) := by rw [pow_add]; ring
        _ < _ := mul_lt_mul_of_pos_left budget (by positivity)
    have bound : (u:ℝ) - w < P := by
      apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 3^m)
      rw [H]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [lo a,hi b] : t b-t a ≤ U)
        (by positivity)) H'
    have back : (w:ℝ) - u < P := by
      apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 3^m)
      rw [← neg_sub (u:ℝ),mul_neg,H,← mul_neg,neg_sub]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [lo b,hi a] : t a-t b ≤ U)
        (by positivity)) H'
    constructor
    · exact_mod_cast (show (u:ℝ) < w + (P:ℝ) by linarith)
    · exact_mod_cast (show (w:ℝ) < u + (P:ℝ) by linarith)
  intro a b
  rcases le_total (E b) (E a) with h|h
  · obtain ⟨i,l,e,g⟩ := aux a b h
    exact ⟨i,l,e,Or.inl g⟩
  · obtain ⟨i,l,e,g⟩ := aux b a h
    exact ⟨i,l,e,Or.inr g⟩
end Q2Audit
#print axioms Q2Audit.affineGap
