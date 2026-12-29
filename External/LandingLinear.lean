import LandingAverage

namespace LandingLinear
open Finset IslandPortRatioRelayFiber DensityDescent DensityFast
open LandingAverage PortResidualMask PortResidualDrop
noncomputable section
variable {s b d H : ℕ}

theorem clocks (a : 2^40 ≤ s) : steps (bits s) ≤ 11*s := by
  have t : 2^(bits s) ≤ 2^(2*s+3) := by
    apply (width s).2.1.trans
    rw [pow_add,pow_mul,mul_comm _ (2^3)]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp t
  unfold steps
  omega

private theorem power {j : ℕ} (a : 40 ≤ j) : 1000000*(9*j+50) ≤ 2^j := by
  induction j, a using Nat.le_induction with
  | base => decide
  | succ j h ih => rw [pow_succ]; omega

theorem margin (a : 2^40 ≤ s) : stop (bits s) ≤ s/2 := by
  let v := s.log2+5
  have p : steps (bits s) ≤ 2^v := by
    have r : s < 2^(s.log2+1) := Nat.lt_log2_self
    rw [pow_succ] at r
    unfold v
    rw [pow_add]
    have := clocks a
    omega
  have u : bits s+1 ≤ 2^v := by unfold steps at p; omega
  have l : level (bits s) ≤ 2^(4+9*v) := by
    unfold level fee
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 4 u)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left p 3)) u)
        (Nat.pow_le_pow_left u 4))).trans
    rw [pow_add 2 4 (9*v),pow_mul' 2 9 v]
    exact le_of_eq (by ring)
  have logle {x i : ℕ} (p : x ≤ 2^i) : x.log2 ≤ i := by
    by_cases z : x = 0
    · subst x; simp
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((Nat.log2_self_le z).trans p)
  have y := logle l
  have ne : s ≠ 0 := by omega
  have q := (power ((Nat.le_log2 ne).mpr a)).trans (Nat.log2_self_le ne)
  unfold stop
  unfold v at y
  omega

theorem wide (a : 2^40 ≤ s) (u : s/2 ≤ b) : 2*steps (bits s) ≤ 2^(b-1) := by
  have h (j : ℕ) (p : 40 ≤ j) : 100*(j+1) ≤ 2^j := by
    induction j, p using Nat.le_induction with
    | base => decide
    | succ j p ih => rw [pow_succ];omega
  have := h (b-1) (by omega)
  have := clocks a
  omega

/-- The previous quadratic clock loss becomes linear against the mean over
the half-shell range. Equivalently, there is an absolute cost per shell. -/
theorem linear (a : 2^40 ≤ s) (big : 2^(6*bits s) ≤ H) :
    ((fast d H s).card:ℝ) / 3^s ≤ 46552 * ∑ b ∈ Icc (s/2) s, fraction b H := by
  let B := Icc (s/2) s
  have room : steps (bits s) ≤ 22*B.card := by
    unfold B
    rw [Nat.card_Icc]
    have := clocks a
    omega
  have j := average (d:=d) (B:=B) (K:=88) (by decide) (by omega) big
    (fun b p => ⟨(margin a).trans (mem_Icc.mp p).1,(mem_Icc.mp p).2,wide a (mem_Icc.mp p).1⟩)
  apply j.trans
  have p : 0 < B.card := card_pos.mpr ⟨s,mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  have u : (steps (bits s):ℝ) ≤ 22*B.card := by exact_mod_cast room
  have v : 0 ≤ ∑ b ∈ B, fraction b H :=
    sum_nonneg fun _ _ => by unfold fraction; positivity
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  change _ ≤ 46552 * (∑ b ∈ B, fraction b H) * B.card
  push_cast
  linarith only [mul_le_mul_of_nonneg_right u v]
#print axioms linear
end
end LandingLinear
