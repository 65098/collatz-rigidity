-- Lean 4.30.0-rc2. Reusable local contraction until an ambient logarithmic threshold.
import IslandPortRatioRelayMatch
namespace IslandPortRatioRelaySpeed
open IslandPortRatioRelayDrop IslandPortRatioRelayChain StripNearTest Finset FloorVisits
open ForestGateFamily IslandPortRatioRelayMask
open IslandPortRatioFutureTail Clock24 CrossScale GuardClockTail GateTest Real
noncomputable section
variable {n z b : ℕ}
theorem floorRate {c : ℕ} (r : clean n c z) (p : stop n≤b) (e : b≤c) :
    499*b≤1000*odds z b := by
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
  have w := (neg_le_abs (dev z b)).trans ((r b e).trans g)
  unfold dev at w
  exact_mod_cast (show 499*(b:ℝ)≤1000*(odds z b:ℝ) by linarith)
theorem segment {c t : ℕ} (r : clean n c z) (lo : 2^(c-1)≤z) (hi : run z t≤2^b)
    (h : b+stop n+1≤c) (m : 4*c≤5*b) : 477*(c-b)≤100*t := by
  have d := (lo.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<3^odds z t))).trans
    ((OddCharge.ordered z t).trans (Nat.mul_le_mul_left _ hi))
  rw [←pow_add] at d
  have e := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp d
  by_cases g : t≤c
  · have f := floorRate r (by omega : stop n≤t) g
    have v : 2^(84*(odds z t/53))≤3^odds z t := by
      rw [pow_mul]
      apply (Nat.pow_le_pow_left (by decide : 2^84≤3^53) _).trans
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have a := (Nat.mul_le_mul v lo).trans ((OddCharge.ordered z t).trans (Nat.mul_le_mul_left _ hi))
    rw [←pow_add,←pow_add] at a
    have k := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp a
    unfold stop at h;omega
  omega
theorem speed (u : z∈shell n) (w : z∉blocked n) (p : 5*stop n≤b) (l : b≤height n)
    {t : ℕ} (e : run z t≤2^b) : 477*(height n-b)≤100*t+477*stop n := by
  generalize hv : height n-b=v
  induction v using Nat.strong_induction_on generalizing b t with
  | h v ih =>
    by_cases f : v≤stop n
    · omega
    let c := min (height n) (b+b/4)
    have s : 500000≤stop n := by unfold stop;omega
    have g : b+stop n+1≤c := by unfold c;omega
    have m : 4*c≤5*b := by unfold c;omega
    have k : c≤height n := min_le_left .. 
    obtain ⟨i,_,L,R,_⟩ := every u w k (by omega : stop n≤c)
    have d := ih (height n-c) (by omega) (by omega : 5*stop n≤c) k L.2.1 rfl
    have a : i≤t := le_of_not_gt fun x => (L.2.2 _ x).not_ge
      (e.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have q := segment R (mem_Icc.mp (entry u k (by omega) L)).1 (t:=t-i)
      (by rw [←shifted,Nat.add_sub_of_le a];exact e) g m
    omega
#print axioms speed
end
end IslandPortRatioRelaySpeed
