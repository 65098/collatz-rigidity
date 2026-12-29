import IslandPortRatioDegreeSlack

namespace ForestRatioScale

theorem scale {n t : ℕ} (a : 2^128≤n) (b : t≤2*(n+1)+1) :
    StripTriStamp.radix n ^ t ≤ 2^(ForestGateFamily.height n/1000) := by
  have h := IslandPortRatioBlind.logBound a
  unfold IslandPortRatioWindows.width at h
  unfold StripTriStamp.radix
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul (show StripGateClock.gap ((n+2)^6)+2≤n by omega) b).trans
  unfold ForestGateFamily.height
  rw [Nat.le_div_iff_mul_le (by decide : 0<1000), Nat.le_div_iff_mul_le (by decide : 0<10)]
  have l : 100≤n := by omega
  clear a h b
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le l
  ring_nf
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRatioScale.scale, #[`IslandPortRatioBlind.logBound,`Nat.pow_le_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestRatioScale
