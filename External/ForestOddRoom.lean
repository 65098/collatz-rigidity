import ForestOddResult

namespace ForestOddRoom
open ForestGateFamily IslandPortRatioRelayDrop

theorem capacity {n : ℕ} (h : 2^128≤n) :
    stop n + 1320*(600*height n/1000000) ≤ IslandPortRatioRelayTop.top n := by
  have u := ForestReversePrice.cap h
  have b := (IslandPortRatioFutureScale.bounds h).1
  unfold IslandPortRatioFutureScale.E at u b
  unfold IslandPortRatioRelayTop.top
  omega

theorem room {n : ℕ} (h : 2^128≤n) :
    stop n + 400*(600*height n/1000000) ≤ IslandPortRatioRelayTop.top n := by
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 400≤1320)) _).trans (capacity h)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddRoom.capacity, #[`ForestReversePrice.cap,`IslandPortRatioFutureScale.bounds]),
      (`ForestOddRoom.room, #[`ForestOddRoom.capacity])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddRoom
