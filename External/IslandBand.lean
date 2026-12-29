import GuardArmRange
import IslandGrowing

namespace IslandBand
open Filter GuardRunStack

/-- One diverging lower threshold works for every admissible list.
The two gaps on each retained triple also satisfy a common upper bound. -/
theorem combined :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ Summable (IslandEscape.activeRate R) ∧
      ((∃ x, 0 < x ∧ ¬GateTest.Converges x) →
        ∀ (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ), (∀ h, M h ≤ 2^(h/4)) →
          ¬Summable (rate (fun h t =>
            (IslandJoint.joint M Z h t ∧ IslandGap.Wide (R h) h t) ∧
              GuardArmRange.Moderate h t))) := by
  obtain ⟨R,t,s,_⟩ := IslandGrowing.uniform
  exact ⟨R,t,s,fun bad M Z room => GuardArmRange.joint bad M Z room R s⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`IslandBand.combined, #[`IslandGrowing.uniform, `GuardArmRange.joint]),
      (`GuardArmRange.joint, #[`IslandJoint.wide, `GuardArmRange.band]),
      (`GuardArmRange.band, #[`GuardArmRange.transfer, `GuardArmRange.moderate]),
      (`GuardArmRange.transfer, #[`GuardArmWalk.transfer]),
      (`GuardArmRange.moderate, #[`GuardArmRange.envelope]),
      (`GuardArmRange.envelope, #[`GuardArmRange.budget])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end IslandBand
