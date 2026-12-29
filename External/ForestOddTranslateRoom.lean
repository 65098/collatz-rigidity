import ForestOddShared

namespace ForestOddTranslateRoom
open ForestGateFamily ForestOddTight IslandPortRatioFutureScale

theorem room {n : ℕ} (h : 2^128≤n) :
    2*(2^(IslandPortRatioRelayTop.top n+2-gate n)*(5*height n+1))≤2^(height n/3) := by
  obtain ⟨b,v,_⟩ := scale h
  have d : 8≤E n := by unfold E; omega
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ v)).trans
  rw [←pow_add, mul_comm 2, ←pow_succ]
  unfold gate IslandPortRatioRelayTop.top
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddTranslateRoom.room, #[`ForestOddTight.scale])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddTranslateRoom
