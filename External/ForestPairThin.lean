import ForestPairResult

namespace ForestPairThin
open ForestGateFamily FloorVisits Clock24 ForestOddTight IslandPortRatioFutureScale

theorem thin {n u p x z : ℕ} (h:2^128≤n) (T:u≤5*height n)
    (X:x≤2^(IslandPortRatioRelayTop.top n)) (L:Landing (2^gate n) x z u)
    (Q:odds x u=p) (U:height n/3≤u) :
    2^(height n/2000000)*(2*(2^(u-height n/3)*(5*height n+1))) ≤ 3^p := by
  obtain ⟨b,v,_⟩ := ForestOddTight.scale h
  have d : 8≤E n := by unfold E;omega
  have lo := IslandPortGateDest.highSide L (by omega)
  have hi := ForestOddHigh.high h (room h).1 L T (le_refl _)
  rw [Q,L.1] at hi
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^(IslandPortRatioRelayTop.top n+2) from Nat.pow_pos (by decide))
  calc
    _ ≤ 2^(IslandPortRatioRelayTop.top n+2)*(2^(height n/2000000)*(2^1*(2^(u-height n/3)*2^E n))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v)))
    _ ≤ 2^u*2^gate n := by
      simp only [←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold gate
      omega
    _ ≤ 2^u*(2*z) := Nat.mul_le_mul_left _ lo.le
    _ ≤ 2^(IslandPortRatioRelayTop.top n+2)*3^p := by
      rw [pow_add]
      linarith only [hi,Nat.mul_le_mul_left (3^p) X]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairThin.thin, #[`ForestOddHigh.high,`ForestOddTight.scale,`IslandPortGateDest.highSide])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairThin
