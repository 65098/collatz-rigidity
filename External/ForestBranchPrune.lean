import ForestBranchRow

namespace ForestBranchPrune
open ForestBranchRow Clock24 Finset ForestDeltaError

theorem dead {t:ℕ} {r:Row} (H:t<r.p ∨ r.cap+r.off<(3:ℤ)^r.p-2^r.p) : values t r=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v V
  obtain ⟨a,b⟩ := (ForestBranchRow.mem ..).mp V
  obtain ⟨x,X,e⟩ := mem_image.mp a
  have o := (mem_filter.mp X).2
  have bound := ForestGateFiber.oddCount x t
  have l := ForestPairLine.minimum x t
  unfold OddCharge.base OddCharge.top at l
  rw [o] at bound l
  change err x t r.p = v+r.off at e
  unfold err at e
  have m : (3:ℤ)^r.p*x+3^r.p ≤ 2^t*CrossScale.run x t+2^r.p := by exact_mod_cast l
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBranchPrune.dead, #[`ForestBranchRow.mem,`ForestGateFiber.oddCount,`ForestPairLine.minimum])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBranchPrune
