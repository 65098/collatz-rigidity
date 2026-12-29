-- Lean 4.30.0-rc2. Bound the actual value at the common clock, no stopping time.
import IslandPortRatioFutureScale
namespace IslandPortRatioFutureDrop
open ForestGateFamily IslandPortRatioFutureScale IslandPortRatioFutureCost
open IslandPortRatioFutureTail Clock24 CrossScale GuardClockTail GateTest Real
noncomputable section
variable {n z : ℕ}
theorem rate (a : 2^128≤n) (r : IslandPortRatioFutureCost.Regular n z) :
    10000*odds z (height n)≤5001*height n := by
  let B := height n
  have d := (bounds a).1
  have e : 8≤E n := by unfold E;omega
  have p : 0<level n := by unfold level price IslandPortRatioDirectCost.ticks;positivity
  have l : Real.log (level n) ≤ (6*E n+5:ℕ) := by
    have m := Real.log_le_log (by positivity : (0:ℝ)<level n)
      (show (level n:ℝ)≤(2:ℝ)^(6*E n+5) by exact_mod_cast (bank a).1)
    rw [Real.log_pow] at m
    exact m.trans (mul_le_of_le_one_right (by positivity) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))
  have u : 50000000*Real.log (level n)≤B := by
    apply (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ)≤50000000)).trans
    exact_mod_cast (show 50000000*(6*E n+5)≤height n by omega)
  have g : radius B (level n)≤(B:ℝ)/5000 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg B)]⟩
  have w := (le_abs_self (dev z B)).trans ((r B le_rfl).trans g)
  unfold dev at w
  exact_mod_cast (show 10000*(odds z B:ℝ)≤5001*(B:ℝ) by linarith)
theorem affine (z t : ℕ) : 2^t*run z t+3^odds z t≤3^odds z t*(z+2^t) := by
  induction t with
  | zero => simp [run,odds]
  | succ t ih =>
    rw [run,odds,pow_succ 2]
    unfold T
    have p : 1≤3^odds z t := Nat.pow_pos (by decide)
    split
    next h =>
      rw [h,Nat.add_zero]
      nlinarith only [ih,Nat.mul_le_mul_left (2^t) (Nat.div_mul_le_self (run z t) 2),
        Nat.zero_le (3^odds z t*2^t)]
    next h =>
      rw [show run z t%2=1 by omega,pow_succ]
      nlinarith only [ih,Nat.mul_le_mul_left (2^t) (Nat.div_mul_le_self (3*run z t+1) 2),
        Nat.mul_le_mul_right (2^t) p,Nat.zero_le (2^t)]
theorem drop (a : 2^128≤n) (r : IslandPortRatioFutureCost.Regular n z) (u : z≤2^height n) :
    run z (height n)≤2^(793*height n/1000) := by
  have v := rate a r
  have d := (StripPoolRates.room a).1
  let k := odds z (height n)/41+1
  have g : 3^odds z (height n)≤2^(65*k) := by
    apply (Nat.pow_le_pow_right (by decide : 0<3) (show odds z (height n)≤41*k by unfold k;omega)).trans
    rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide : 3^41≤2^65) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (height n))
  apply (Nat.le_add_right _ _).trans (affine z (height n) |>.trans _)
  apply (Nat.mul_le_mul g (Nat.add_le_add_right u _)).trans
  rw [←two_mul,←pow_succ',←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)
#print axioms drop
end
end IslandPortRatioFutureDrop
