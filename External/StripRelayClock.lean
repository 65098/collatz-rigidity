import IslandPortRatioRelayDrop
-- Lean 4.30.0-rc2. Uses the real first-landing screen of IslandPortRatioRelayMask.
namespace StripRelayClock
open ForestGateFamily IslandPortRatioRelayMask IslandPortRatioFutureTail
open Clock24 CrossScale GateTest FloorVisits Finset StripNearTest Classical GuardClockTail
noncomputable section
variable {n z b t k i m r : ℕ}

def width (n : ℕ) := 512*((level n).log2+1)
theorem positive (n : ℕ) : 512≤width n := by unfold width;omega
theorem size (n : ℕ) : 512*Real.log (level n)≤width n := by
  let v := (level n).log2+1
  have t : 0<level n := by
    unfold level fee IslandPortRatioRelayFiber.steps IslandPortRatioFutureCost.price IslandPortRatioDirectCost.ticks
    positivity
  have u : level n ≤ 2^v := Nat.lt_log2_self.le
  have l := Real.log_le_log (by positivity : (0:ℝ)<level n)
    (show (level n:ℝ)≤(2:ℝ)^v by exact_mod_cast u)
  rw [Real.log_pow] at l
  have a := l.trans (mul_le_of_le_one_right (by positivity) (by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]))
  change _≤((512*v:ℕ):ℝ)
  push_cast
  exact mul_le_mul_of_nonneg_left a (by norm_num)

theorem bound (h : width n≤r) (w : i≤r) : radius i (level n)≤(r:ℝ)/16 := by
  have b : 512*Real.log (level n)≤(r:ℝ) := (size _).trans (by exact_mod_cast h)
  have g : (i:ℝ)≤r := by exact_mod_cast w
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg i),
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg r)]⟩

theorem fall (q : clean n b z) (p : width n≤b) (u : z≤2^b) : run z (width n)≤2^(b-1) := by
  let W := width n
  have f : 512≤W := positive n
  have g := (le_abs_self (dev z W)).trans ((q W p).trans (bound (le_refl W) le_rfl))
  unfold dev at g
  have v : 32*odds z W≤17*W := by
    exact_mod_cast (show 32*(odds z W:ℝ)≤17*W by linarith only [g])
  have y : 3^odds z W≤2^(W-2) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp
    rw [←pow_mul,←pow_mul,mul_comm (odds _ _),pow_mul 3]
    apply (Nat.pow_le_pow_left (by decide : 3^5≤2^8) _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change run z W≤_
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos W)
  apply (Nat.le_add_right _ _).trans (IslandPortRatioFutureDrop.affine z W |>.trans _)
  apply (Nat.mul_le_mul y (Nat.add_le_add u (Nat.pow_le_pow_right (by decide : 0<2) p))).trans
  rw [←two_mul,←pow_succ',←pow_add,←pow_add]
  change W≤b at p
  exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms fall
end
end StripRelayClock
