import ForestPairSpectrum
import ForestReturnSlack

namespace ForestPairAllowance
open ForestGateFamily ForestOddTight Finset CrossScale Clock24

theorem allowance {n u p k d M : ℕ} {W : Finset ℕ} (h : 2^128≤n)
    (B : 2^(height n/3+gate n-40*height n/1000000)<2*W.card)
    (L : ∀ x∈W,run x u≤2^gate n ∧ odds x u=p)
    (K : k<p) (early : d<35*height n/100) (lo : height n/10≤k)
    (small : M≤2^(12*height n/100)+1) :
    2^(u-d)*(p-k) ≤ 4 * ForestPairResult.limit (u-d) (p-k) M := by
  have size := (StripPoolRates.room h).1
  have c := ForestReturnSlack.slack h B L K.le early lo
  have b : (M-1+1)*32 ≤ 2^(13*height n/100) := by
    have pos := Nat.two_pow_pos (12*height n/100)
    apply le_trans (Nat.mul_le_mul_right 32
      (show M-1+1 ≤ 2^(12*height n/100+1) by rw [pow_succ]; omega))
    rw [show (32:ℕ)=2^5 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have a := ((Nat.mul_le_mul_left (3^(p-k)) b).trans c).trans
    (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt K))
  rw [←mul_assoc,mul_add,mul_one] at a
  have pos : 0<3^(p-k) := by positivity
  have lower : 32 ≤ 2^(u-d)*(p-k) := le_trans (Nat.le_mul_of_pos_left _ (show 0<3^(p-k)*(M-1)+3^(p-k) by omega)) a
  have sub := Nat.sub_le (3^(p-k)) (2^(p-k))
  unfold ForestPairResult.limit
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairAllowance.allowance, #[`ForestReturnSlack.slack,`StripPoolRates.room,`ForestPairResult.limit])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairAllowance
