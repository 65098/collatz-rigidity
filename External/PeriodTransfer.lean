import PeriodLayer
import PeriodWeak
import PeriodAtom

/-! Finite transfer of a weak-L² tail, motivated by rStation 146.
The analytic estimate itself is an explicit hypothesis throughout. -/
namespace PeriodTransfer
open Finset PeriodMoment StreamEdge Filter
noncomputable section

def weak (n : ℕ) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    (((period n).filter fun y => t ≤ rho n y).card : ℝ) * t^2 ≤ C * 3^n

variable {n Y : ℕ} {C : ℝ}

theorem high (p : 0<C) (h : weak n C) {A : Finset ℕ} (s : A ⊆ period n)
    (a : ∀ y ∈ A, Y ≤ y) (b : 3^n ≤ Y^2) (k : A.card ≤ n) :
    ((∑ y ∈ A, v n y) / (n:ℝ))^2 ≤ 16*C/n := by
  have u : PeriodWeak.Tail n (4*C) := PeriodLayer.bound h
  rw [show 16*C = 4*(4*C) by ring]
  exact PeriodWeak.high_normalized (by positivity) u s a b k

theorem layers (h : weak n C) (k : ℕ) :
    (∑ y ∈ period n, (min (rho n y) ((2:ℝ)^k))^2) ≤
      (1+4*C*k)*3^n := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero,mul_zero,add_zero,one_mul]
    rw [← PeriodResidue.total n]
    apply sum_le_sum
    intro x _
    have p := StreamEdge.pos n x
    rcases le_total (rho n x) 1 with a|a
    · rw [min_eq_left a]
      nlinarith
    rw [min_eq_right a,one_pow]
    exact a
  | succ k ih =>
    let t := (2:ℝ)^k
    let S := (period n).filter fun x => t ≤ rho n x
    have e : (S.card:ℝ)*t^2 ≤ C*3^n := h t (by unfold t; positivity)
    have a : (∑ x ∈ period n, (min (rho n x) ((2:ℝ)^(k+1)))^2) ≤
        (∑ x ∈ period n, (min (rho n x) t)^2) + ∑ _x ∈ S, 4*t^2 := by
      unfold S
      rw [sum_filter, ← sum_add_distrib, pow_succ]
      apply sum_le_sum
      intro x _
      change (min (rho n x) (t*2))^2 ≤ _
      have u : 0 ≤ t := by unfold t; positivity
      split
      · have q := pow_le_pow_left₀ (le_min (pos n x) (by positivity)) (min_le_right (rho n x) (t*2)) 2
        nlinarith [sq_nonneg (min (rho n x) t)]
      · rename_i r
        rw [min_eq_left (show rho n x ≤ t*2 by linarith),min_eq_left (le_of_not_ge r),add_zero]
    rw [sum_const,nsmul_eq_mul] at a
    rw [Nat.cast_succ]
    apply a.trans
    change (∑ x ∈ period n, (min (rho n x) t)^2) ≤ _ at ih
    linarith only [ih,e]

theorem linear (h : weak n C) :
    (∑ y ∈ period n, (rho n y)^2) ≤ (1+4*C*n)*3^n := by
  have e := layers h n
  simpa only [min_eq_left (PeriodAtom.bound n _)] using e

#print axioms high
#print axioms layers
#print axioms linear
end
end PeriodTransfer
