import ForestSplitResult

namespace ForestReturnPrice
open ForestGateFamily

theorem price {n u d p k M : ℕ} (h:2^128≤n) (P:p≤5*height n)
    (B:2^(8*height n/100)<M) (S:3^(p-k)*(M-1)≤2^(u-d)*(p-k)) :
    19*((p-k)/12)+79*height n/1000≤u-d := by
  obtain ⟨size,v,_⟩ := ForestOddTight.scale h
  have f : 2^(19*((p-k)/12))≤3^(p-k) := by
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (by decide : 2^19≤3^12) _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have g := (Nat.mul_le_mul f (show 2^(8*height n/100)≤M-1 by omega)).trans
    (S.trans (Nat.mul_le_mul_left _ ((show p-k≤5*height n+1 by omega).trans v)))
  rw [←pow_add,←pow_add] at g
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp g
  unfold IslandPortRatioFutureScale.E at size this
  omega

theorem fromClock {n u d p k : ℕ} (h : 2^128≤n)
    (small : 100*p≤73*height n) (K : k≤p)
    (clk : height n/3+3*(p/2)≤u+height n/1000)
    (early : d<35*height n/100) (lo : height n/10≤k) :
    19*((p-k)/12)+79*height n/1000≤u-d := by
  have := (StripPoolRates.room h).1
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReturnPrice.fromClock, #[`StripPoolRates.room]),
      (`ForestReturnPrice.price, #[`ForestOddTight.scale,`Nat.pow_le_pow_left,`Nat.pow_le_pow_iff_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestReturnPrice
