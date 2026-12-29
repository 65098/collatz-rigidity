-- Lean 4.30.0-rc2. Reusable local contraction until an ambient logarithmic threshold.
import IslandPortRatioRelayPool
namespace IslandPortRatioRelayDrop
open ForestGateFamily IslandPortRatioRelayMask
open IslandPortRatioFutureTail Clock24 CrossScale GuardClockTail GateTest Real
noncomputable section
variable {n z b : ℕ}
def stop (n : ℕ) := 500000*((level n).log2+1)
theorem rate (r : clean n b z) (p : stop n≤b) : 1000*odds z b≤501*b := by
  let v := (level n).log2+1
  have l : Real.log (level n) ≤ (v:ℝ) := by
    have t : 0<level n := by
      unfold level fee IslandPortRatioRelayFiber.steps IslandPortRatioFutureCost.price IslandPortRatioDirectCost.ticks
      positivity
    have u : level n ≤ 2^v := Nat.lt_log2_self.le
    have m := Real.log_le_log (by positivity : (0:ℝ)<level n)
      (show (level n:ℝ)≤(2:ℝ)^v by exact_mod_cast u)
    rw [Real.log_pow] at m
    exact m.trans (mul_le_of_le_one_right (by positivity) (by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]))
  have u : 500000*Real.log (level n)≤b := by
    apply (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ)≤500000)).trans
    exact_mod_cast (show 500000*v≤b from p)
  have g : radius b (level n)≤(b:ℝ)/500 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg b)]⟩
  have w := (le_abs_self (dev z b)).trans ((r b le_rfl).trans g)
  unfold dev at w
  exact_mod_cast (show 1000*(odds z b:ℝ)≤501*(b:ℝ) by linarith)
theorem drop (r : clean n b z) (p : stop n≤b) (u : z≤2^b) :
    run z b≤2^(4*b/5) := by
  have v := rate r p
  unfold stop at p
  let k := odds z b/41+1
  have g : 3^odds z b≤2^(65*k) := by
    apply (Nat.pow_le_pow_right (by decide : 0<3) (show odds z b≤41*k by unfold k;omega)).trans
    rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide : 3^41≤2^65) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
  apply (Nat.le_add_right _ _).trans (IslandPortRatioFutureDrop.affine z b |>.trans _)
  apply (Nat.mul_le_mul g (Nat.add_le_add_right u _)).trans
  rw [←two_mul,←pow_succ',←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)
theorem polynomial (n : ℕ) : 2^stop n≤(2*level n)^500000 := by
  have t : 0<level n := by
    unfold level fee IslandPortRatioRelayFiber.steps IslandPortRatioFutureCost.price IslandPortRatioDirectCost.ticks
    positivity
  unfold stop
  rw [mul_comm,pow_mul,pow_succ' 2 (level n).log2]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.log2_self_le t.ne')) _
#print axioms drop
#print axioms polynomial
end
end IslandPortRatioRelayDrop
