import IslandPortRatioShift

namespace ForestShiftScale
open IslandPortRatioShift IslandPortRatioRect ForestGateFamily ForestGateUniversal
open StripGateClock StripGateBridge IslandPortDigitAfter
variable {n m k : ℕ}

theorem gapBound (a : 2^128≤n) : gap ((n+2)^6) ≤ n/4 := by
  have e : 7*n < 2^clock n := Nat.lt_log2_self
  have l : 2*(n+2)<2^clock n := by omega
  have b : gap ((n+2)^6) ≤ 6*clock n := by
    apply (Nat.log2_lt (by positivity : 6*(n+2)^6≠0)).mpr
    rw [pow_mul']
    apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left l (by decide : 6≠0))
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have := IslandPortDigitAfter.wide (show 1000000≤n by omega)
  omega

theorem exactScale (a : 2^128≤n) (p : InBlock k n) (l : k≤m) (d : n/2≤m-k) :
    error n m k = 2^(m-k+2-gap ((n+2)^6))+2 := by
  have z := gapBound a
  have u := (tune (show 5000≤n by omega) p).2.2
  have h := p.1
  have b : height n≤k := by unfold height; omega
  have eq : 4+(m-height n)=m-k+2-gap ((n+2)^6)+stop n k := by unfold stop; omega
  rw [error,B,show (16:ℕ)=2^4 by decide,← pow_add,eq,pow_add,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem lower (a : 2^128≤n) (p : InBlock k n) (l : k≤m) (d : n/2≤m-k) :
    2^(m-k-n/4) ≤ error n m k := by
  rw [exactScale a p l d]
  apply le_trans _ (Nat.le_add_right _ _)
  have := gapBound a
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestShiftScale.gapBound, #[`IslandPortDigitAfter.wide, `Nat.log2_lt]),
      (`ForestShiftScale.exactScale, #[`ForestShiftScale.gapBound, `StripGateBridge.tune,
        `IslandPortRatioShift.error]),
      (`ForestShiftScale.lower, #[`ForestShiftScale.exactScale, `ForestShiftScale.gapBound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestShiftScale
