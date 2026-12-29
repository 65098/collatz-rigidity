import ForestStableLoss
namespace ForestSharpLoss
-- Adapted from IslandPortRatioFutureLate.rate and ForestStableLoss.bound.

open ForestGateFamily IslandPortRatioFutureScale IslandPortRatioFutureCost
open IslandPortRatioFutureTail Clock24 CrossScale GuardClockTail GateTest Real
open IslandPortRatioFutureArm FloorVisits
noncomputable section
variable {n z t : ℕ}
theorem rate (a : 2^128≤n) (r : IslandPortRatioFutureCost.Regular n z) (b : t≤height n) :
    500000*t≤1000000*odds z t+height n := by
  let B := height n
  have d : 10^15*E n≤height n := by
    unfold E height
    rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
    have u : 100000≤n := by omega
    clear a
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
    ring_nf;omega
  have e : 8≤E n := by unfold E;omega
  have p : 0<level n := by unfold level price IslandPortRatioDirectCost.ticks;positivity
  have l : Real.log (level n) ≤ (6*E n+5:ℕ) := by
    have m := Real.log_le_log (by positivity : (0:ℝ)<level n)
      (show (level n:ℝ)≤(2:ℝ)^(6*E n+5) by exact_mod_cast (bank a).1)
    rw [Real.log_pow] at m
    exact m.trans (mul_le_of_le_one_right (by positivity) (by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]))
  have u : 500000000000*Real.log (level n)≤B := by
    apply (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ)≤500000000000)).trans
    exact_mod_cast (show 500000000000*(6*E n+5)≤height n by omega)
  have g : radius t (level n)≤(B:ℝ)/500000 := by
    apply Real.sqrt_le_iff.mpr
    have j : (t:ℝ)≤B := by exact_mod_cast b
    exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left j (Nat.cast_nonneg B)]⟩
  have w := (neg_le_abs (dev z t)).trans ((r t b).trans g)
  unfold dev at w
  exact_mod_cast (show 500000*(t:ℝ)≤1000000*(odds z t:ℝ)+B by linarith)
end
open ForestGateFamily Clock24 CrossScale
set_option exponentiation.threshold 1100 in
theorem bound {n z t : ℕ} (a : 2^128≤n) (r : IslandPortRatioFutureCost.Regular n z)
    (b : t≤height n) :
    OddCharge.loss z t ≤ 3^odds z t * (t * 2^((207519*t+2*height n)/1000000+1054)) := by
  let B := 2^((207519*t+2*height n)/1000000+1054)
  have step (i : ℕ) (h : i≤t) : 2^i ≤ 3^odds z i * B := by
    have rate := ForestSharpLoss.rate a r (h.trans b)
    have v : 2^(1054*(odds z i/665))≤3^odds z i := by
      rw [pow_mul]
      apply (Nat.pow_le_pow_left (by decide : 2^1054≤3^665) _).trans
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply le_trans _ (Nat.mul_le_mul_right B v)
    unfold B
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  suffices ∀ i≤t, OddCharge.loss z i ≤ 3^odds z i * (i * B) from this t le_rfl
  intro i
  induction i with
  | zero => simp [OddCharge.loss,OddCharge.top,OddCharge.base,run,odds]
  | succ i ih =>
    intro h
    have m := ih (by omega)
    rw [OddCharge.exactLoss,odds]
    by_cases e : run z i%2=0
    · rw [if_pos e,e,Nat.add_zero]
      exact m.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    rw [if_neg e,show run z i%2=1 by omega,pow_succ]
    have q := step i (by omega)
    rw [Nat.succ_mul i B,mul_add]
    exact Nat.add_le_add (by rw [mul_comm _ 3,mul_assoc]; exact Nat.mul_le_mul_left 3 m)
      (q.trans (Nat.mul_le_mul_right B (Nat.le_mul_of_pos_right _ (by decide))))


open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestSharpLoss.rate, #[`IslandPortRatioFutureScale.bank, `Real.log_le_log]),
      (`ForestSharpLoss.bound, #[`ForestSharpLoss.rate, `OddCharge.exactLoss, `Nat.pow_le_pow_left])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestSharpLoss
