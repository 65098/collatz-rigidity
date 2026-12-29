import PeriodWindow

/-! A two-sided localization with no weak-tail input. -/
namespace PeriodBand
open Finset PeriodMoment PeriodWindow
noncomputable section

theorem high {n Y : ℕ} {e : ℝ} (q : 0<e) (hi : 4*(2:ℝ)^n ≤ e*Y)
    {A : Finset ℕ} (k : A.card ≤ n) (h : ∀ y ∈ A, Y ≤ y) :
    (∑ y ∈ A, v n y) ≤ e*n/4 := by
  have p : (0:ℝ) < Y := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) hi) q.le
  calc
    _ ≤ ∑ _y ∈ A, e/4 := by
      apply sum_le_sum
      intro y a
      have t : (Y:ℝ) ≤ y := by exact_mod_cast h y a
      rw [v,div_le_iff₀ (p.trans_le t)]
      linarith only [PeriodAtom.bound n y,hi,mul_le_mul_of_nonneg_left t q.le]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have c : (A.card:ℝ) ≤ n := by exact_mod_cast k
      linarith only [mul_le_mul_of_nonneg_left c q.le]

theorem locate {N n Y L : ℕ} {e : ℝ} (a : n ∈ good N)
    (q : 0<e) {A : Finset ℕ} (s : A ⊆ period n) (k : A.card ≤ n)
    (m : e*n ≤ ∑ y ∈ A, v n y)
    (lo : 16*(3*(L:ℝ)+1) ≤ e*n) (hi : 4*(2:ℝ)^n ≤ e*Y) :
    e*n/2 ≤ ∑ y ∈ A.filter (fun y => L < y ∧ y < Y), v n y := by
  let B := A.filter (fun y => L < y)
  have b := sum_filter_add_sum_filter_not A (fun y => L < y) (v n)
  have c := sum_filter_add_sum_filter_not B (fun y => y < Y) (v n)
  have f := low (A := A.filter (fun y => ¬ L < y)) (L := L) ((filter_subset _ _).trans s)
    (fun x u => le_of_not_gt (mem_filter.mp u).2)
  have g := f.trans (mul_le_mul_of_nonneg_left (mem_filter.mp a).2 (by positivity))
  have j := high (A := B.filter (fun y => ¬ y < Y)) q hi
    ((card_le_card ((filter_subset _ _).trans (show B ⊆ A from filter_subset _ _))).trans k)
    (fun x u => le_of_not_gt (mem_filter.mp u).2)
  unfold B at c j
  rw [filter_filter] at c
  linarith only [b,c,g,j,lo,m]

#print axioms high
#print axioms locate
end
end PeriodBand
