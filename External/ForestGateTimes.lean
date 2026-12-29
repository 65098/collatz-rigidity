import IslandPortRatioRelayResult
import ForestReverseResult

namespace ForestGateTimes
open ForestGateFamily IslandPortRatioFutureScale IslandPortRatioRelayDrop IslandPortRatioRelayResult

theorem allowed {n b : ℕ} (a : 2^128≤n) (l : height n/1000≤b) : 5*stop n≤b := by
  have c := ForestReversePrice.cap a
  have d := (bounds a).1
  have e : 8≤E n := by unfold E;omega
  omega

theorem twice {n : ℕ} (a : 2^128≤n) : 2*height n<deadline n (5807*height n/10000) := by
  have c := ForestReversePrice.cap a
  have d := (bounds a).1
  have e : 8≤E n := by unfold E;omega
  unfold deadline
  omega

theorem late {n : ℕ} (a : 2^128≤n) : 476*height n<100*deadline n (height n/1000) := by
  have c := ForestReversePrice.cap a
  have d := (bounds a).1
  have e : 8≤E n := by unfold E;omega
  unfold deadline
  omega

open Lean in
run_cmd do
  for n in #[`ForestGateTimes.allowed, `ForestGateTimes.twice, `ForestGateTimes.late] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in #[`ForestReversePrice.cap,`IslandPortRatioFutureScale.bounds] do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateTimes
