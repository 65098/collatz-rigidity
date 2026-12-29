-- Lean 4.30.0-rc2. Remove all dependence on the number of frames from the per-frame overhead.
import IslandPortLiftSet
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
namespace IslandPortBitCost
open StripPrice IslandPortLiftSet IslandRestart IslandPortShear Classical
noncomputable section
theorem clocks {H n R : ℕ} (b : H≤n*R) :
    (H.choose n:ℝ)≤(3*(R:ℝ))^n := by
  have m : (H:ℝ)≤n*(R:ℝ) := by exact_mod_cast b
  have a := Real.pow_div_factorial_le_exp (n:ℝ) (by positivity : (0:ℝ)≤n) n
  have t : Real.exp (n:ℝ)≤(3:ℝ)^n := by
    rw [← mul_one (n:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  apply (Nat.choose_le_pow_div (α:=ℝ) n H).trans
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) m n)
    (by positivity : (0:ℝ)≤n.factorial)).trans
  rw [mul_pow,mul_pow,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (a.trans t) (by positivity)

theorem bits {g L n : ℕ} (p : 0<g) (a : 0<L) (b : n*L=g) (Y : Finset (ℕ → ℝ))
    (v : ∀ t∈passes (2*g) (2*g) g 0 1, 0<t → ∃ z∈Y, ∀ d<n, ∀ j,
      First (depth g L d) (2^(2*g)*t+1) j →
      skew (2^(2*g)*t) (depth g L d) (depth g L d) j ∈ Set.Ico (z d) (z d+1/2^L)) :
    (1-4/Real.exp (g/2048:ℝ)-1/2^(16*g))*(2^L/(57*(L:ℝ)))^n ≤ Y.card := by
  have e := IslandPortLiftSet.bound p a b.le Y v
  have z := clocks (H:=18*g+1) (n:=n) (R:=19*L) (by rw [mul_left_comm,b];omega)
  push_cast at z
  rw [← mul_assoc,show (3:ℝ)*19=57 by norm_num] at z
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),← pow_mul,mul_comm L n]
  exact e.trans (mul_le_mul_of_nonneg_left z (by positivity))
#print axioms bits
end
end IslandPortBitCost
