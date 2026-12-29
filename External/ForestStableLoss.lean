import IslandPortRatioFutureLate

namespace ForestStableLoss
open ForestGateFamily Clock24 CrossScale

theorem bound {n z t : ℕ} (a : 2^128≤n) (r : IslandPortRatioFutureCost.Regular n z)
    (b : t≤height n) :
    OddCharge.loss z t ≤ 3^odds z t * (t * 2^((2080*t+2*height n)/10000+84)) := by
  let B := 2^((2080*t+2*height n)/10000+84)
  have step (i : ℕ) (h : i≤t) : 2^i ≤ 3^odds z i * B := by
    have rate := IslandPortRatioFutureLate.rate a r (h.trans b)
    have v : 2^(84*(odds z i/53))≤3^odds z i := by
      rw [pow_mul]
      apply (Nat.pow_le_pow_left (by decide : 2^84≤3^53) _).trans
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
  let n := `ForestStableLoss.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortRatioFutureLate.rate, `OddCharge.exactLoss, `Nat.pow_le_pow_left] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestStableLoss
