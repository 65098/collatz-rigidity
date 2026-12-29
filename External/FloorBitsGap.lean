import FloorBits

/-! One exceptional-set estimate suffices for all bit intervals and
all longer certification deadlines at once. -/
namespace FloorBitsGap
open Finset Filter FloorClock FloorForce FloorBits Q3ShellCount
variable {h D i j : ℕ}

theorem gap (l : i≤j) (q : j≤h) (D : ℕ) :
    |(∑ r ∈ Ico i j, B (misses h D) h r) - (∑ r ∈ Ico i j, B (bad h) h r)| ≤
      2*(((misses h D).card - (bad h).card:ℕ):ℝ)/2^h := by
  classical
  have p : misses h D ⊆ box h := filter_subset ..
  have g := FloorGap.lower h D
  have z := stable p (g.trans p) l q
  rw [sdiff_eq_empty_iff_subset.mpr g,card_empty,Nat.cast_zero,add_zero,
    card_sdiff_of_subset g] at z
  exact z

theorem uniform {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ D ≥ limit h, ∀ i j : ℕ, i≤j → j≤h →
      |(∑ r ∈ Ico i j, B (misses h D) h r) - (∑ r ∈ Ico i j, B (bad h) h r)| < ε := by
  obtain ⟨C,t⟩ := exists_nat_gt (2/ε)
  filter_upwards [FloorGap.uniform C] with h u
  intro D w i j l q
  apply (gap l q D).trans_lt
  rw [div_lt_iff₀ (by positivity)]
  let d := (misses h D).card - (bad h).card
  have a : (C:ℝ)*d < 2^h := by exact_mod_cast (u D w).2
  have b := (div_lt_iff₀ e).mp t
  linarith only [mul_lt_mul_of_pos_left a e,
    mul_le_mul_of_nonneg_right b.le (Nat.cast_nonneg (α:=ℝ) d)]

#print axioms gap
#print axioms uniform
end FloorBitsGap
