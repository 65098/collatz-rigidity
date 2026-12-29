-- Lean 4.30.0-rc2. No entry below 2^.793B until after .996B, uniformly on the chosen pool.
import IslandPortRatioFutureSync
namespace IslandPortRatioFutureLate
open ForestGateFamily IslandPortRatioFutureScale IslandPortRatioFutureCost
open IslandPortRatioFutureTail Clock24 CrossScale GuardClockTail GateTest Real
open IslandPortRatioFutureArm FloorVisits
noncomputable section
variable {n z t : ℕ}
theorem rate (a : 2^128≤n) (r : IslandPortRatioFutureCost.Regular n z) (b : t≤height n) :
    5000*t≤10000*odds z t+height n := by
  let B := height n
  have d := (bounds a).1
  have e : 8≤E n := by unfold E;omega
  have p : 0<level n := by unfold level price IslandPortRatioDirectCost.ticks;positivity
  have l : Real.log (level n) ≤ (6*E n+5:ℕ) := by
    have m := Real.log_le_log (by positivity : (0:ℝ)<level n)
      (show (level n:ℝ)≤(2:ℝ)^(6*E n+5) by exact_mod_cast (bank a).1)
    rw [Real.log_pow] at m
    exact m.trans (mul_le_of_le_one_right (by positivity) (by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]))
  have u : 50000000*Real.log (level n)≤B := by
    apply (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ)≤50000000)).trans
    exact_mod_cast (show 50000000*(6*E n+5)≤height n by omega)
  have g : radius t (level n)≤(B:ℝ)/5000 := by
    apply Real.sqrt_le_iff.mpr
    have j : (t:ℝ)≤B := by exact_mod_cast b
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left j (Nat.cast_nonneg B)]⟩
  have w := (neg_le_abs (dev z t)).trans ((r t b).trans g)
  unfold dev at w
  exact_mod_cast (show 5000*(t:ℝ)≤10000*(odds z t:ℝ)+B by linarith)
theorem late (a : 2^128≤n) (r : IslandPortRatioFutureCost.Regular n z) (b : t≤height n)
    (l : 2^(height n-1)<z) (u : run z t≤2^low n) : 996*height n<1000*t := by
  have g := rate a r b
  have d := (StripPoolRates.room a).1
  have v : 2^(84*(odds z t/53))≤3^odds z t := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (by decide : 2^84≤3^53) _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have c : 2^(84*(odds z t/53))*2^(height n-1)≤2^t*2^low n :=
    (Nat.mul_le_mul v l.le).trans ((OddCharge.ordered z t).trans (Nat.mul_le_mul_left _ u))
  rw [←pow_add,←pow_add] at c
  have m := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp c
  unfold low at m
  omega
#print axioms late
end
end IslandPortRatioFutureLate
