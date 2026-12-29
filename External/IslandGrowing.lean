import IslandFixed
import IslandDiagonal

namespace IslandGrowing
open GateTest Filter IslandJoint GuardRunStack

/-- A single diverging threshold works for every admissible sequence of lists.
The finite lower bound holds on a common shell for all clock depths. -/
theorem uniform :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ Summable (IslandEscape.activeRate R) ∧
      ((∃ x, 0 < x ∧ ¬Converges x) →
        (∀ (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ), (∀ h, M h ≤ 2^(h/4)) →
          ¬Summable (rate (fun h t => joint M Z h t ∧ IslandGap.Wide (R h) h t))) ∧
        (∀ C H : ℕ, ∃ h ≥ H, ∀ d : ℕ, C*2^h < h^2*IslandFinite.count (R h) h d)) := by
  obtain ⟨R,t,s⟩ := IslandDiagonal.diagonal IslandFixed.small
  exact ⟨R,t,s,fun bad =>
    ⟨fun M Z room => IslandJoint.wide bad M Z room R s,
      IslandFinite.widePeaks bad R s⟩⟩

open Lean in
run_cmd do
  let n := `IslandGrowing.uniform
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandFixed.small, `IslandDiagonal.diagonal, `IslandJoint.wide,
      `IslandFinite.widePeaks] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end IslandGrowing
