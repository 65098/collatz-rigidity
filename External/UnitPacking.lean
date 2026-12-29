import UnitUniform

/-! Abstract packing from a rectangular budget. Only arbitrarily late
rectangles are needed. Each row may choose its depth independently. -/
namespace UnitPacking
open Finset
noncomputable section

theorem scalar {a : ℝ} {J : ℕ}
    (h : ∀ H : ℕ, ∃ M ≥ H, (M+1-(J:ℝ))*a ≤ M+1) : a ≤ 1 := by
  by_contra! e
  obtain ⟨H,u⟩ := exists_nat_gt (J*a/(a-1))
  obtain ⟨M,t,b⟩ := h H
  have l : J*a/(a-1) < (M:ℝ)+1 :=
    u.trans_le ((show (H:ℝ) ≤ M by exact_mod_cast t).trans (by linarith))
  rw [div_lt_iff₀ (by linarith : 0 < a-1)] at l
  linarith only [b,l]

variable {f : ℕ → ℕ → ℝ} {s d : ℝ} {I : Finset ℕ}

def Budget (s : ℝ) (I : Finset ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ H : ℕ, ∃ M ≥ H, s * (∑ i ∈ I, ∑ j ∈ range (M+1), f i j) ≤ (M:ℝ)+1

theorem rectangle (p : 0<s) (a : ∀ i ∈ I, ∀ j, 0 ≤ f i j)
    (c : ∀ i ∈ I, ∀ k ≥ 2, ∀ r, d * f i k ≤ f i (k+r))
    (b : Budget s I f) (j : ℕ → ℕ) (l : ∀ i ∈ I, 2 ≤ j i) :
    s * d * (∑ i ∈ I, f i (j i)) ≤ 1 := by
  let J := I.sup j
  apply scalar (J:=J)
  intro H
  obtain ⟨M,u,e⟩ := b (max J H)
  have m : J ≤ M := le_trans (le_max_left ..) u
  refine ⟨M,le_trans (le_max_right ..) u,le_trans ?_ e⟩
  rw [show ((M:ℝ)+1-J)*(s*d*(∑ i ∈ I, f i (j i))) =
      s*(((M:ℝ)+1-J)*d*(∑ i ∈ I, f i (j i))) by ring]
  apply mul_le_mul_of_nonneg_left _ p.le
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have t : j i ≤ J := le_sup hi
  calc
    _ = ∑ _k ∈ Icc J M, d * f i (j i) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ ∑ k ∈ Icc J M, f i k := by
      apply sum_le_sum
      intro k hk
      have v := t.trans (mem_Icc.mp hk).1
      simpa only [Nat.add_sub_of_le v] using c i hi (j i) (l i hi) (k-j i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)) (fun k _ _ => a i hi k)

#print axioms scalar
#print axioms rectangle
end
end UnitPacking

