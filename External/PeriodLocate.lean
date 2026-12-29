import PeriodRegion

/-! A quantitative location bound for a linear mass witness. -/
namespace PeriodLocate
open Finset PeriodMoment PeriodTransfer
noncomputable section

theorem locate {C e : ℝ} {n Y : ℕ} (p : 0<C) (q : 0<e) (r : 0<n)
    (h : weak n C) {A : Finset ℕ} (s : A ⊆ period n) (k : A.card ≤ n)
    (m : e*n ≤ ∑ y ∈ A, v n y)
    (cut : 64*C*3^n < e^2*n*(Y:ℝ)^2) :
    e*n/2 < ∑ y ∈ A.filter (fun y => y < Y), v n y := by
  let B := A.filter (fun y => y < Y)
  have sub : B ⊆ A := filter_subset _ _
  have u := PeriodWeak.square (show 0<4*C by positivity) (PeriodLayer.bound h)
    (show A \ B ⊆ period n from sdiff_subset.trans s) (Y := Y)
    (by
      intro y a
      obtain ⟨b,c⟩ := mem_sdiff.mp a
      exact le_of_not_gt (fun t => c (mem_filter.mpr ⟨b,t⟩)))
  have count : ((A \ B).card:ℝ) ≤ n := by
    exact_mod_cast (card_le_card (show A \ B ⊆ A from sdiff_subset)).trans k
  have w := u.trans (mul_le_mul_of_nonneg_left count (by positivity))
  have j := sum_sdiff (f := v n) sub
  change e*n/2 < ∑ y ∈ B, v n y
  by_contra! bad
  have z : e*n/2 ≤ ∑ y ∈ A \ B, v n y := by linarith only [j,m,bad]
  have a := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg Y)) 2
  linarith only [a,w,mul_lt_mul_of_pos_right cut (by positivity : 0<(n:ℝ))]

#print axioms locate
end
end PeriodLocate
