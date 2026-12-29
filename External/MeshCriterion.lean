import MeshApart
import MeshTest
import FinalGoal

namespace MeshCriterion
open Filter GuardRunStack StripMesh GateTest CollatzGoal

theorem criterion : FinalBound ↔ ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop,
    Good k ∧ ∃ d, (∑ i ∈ Finset.range (width k), rate (MeshApart.Apart d) (k+1+i)) < ε := by
  constructor
  · intro hf ε p
    apply StripMesh.often.mono
    intro k g
    obtain ⟨d,z⟩ := MeshApart.zero (CollatzGoal.criterion.mpr hf) k (width k)
    exact ⟨g,d,by rw [z]; exact p⟩
  · intro tiny
    apply CollatzGoal.criterion.mp
    intro x p
    by_contra n
    obtain ⟨ε,e,f⟩ := MeshPort.forced ⟨x,p,n⟩
    obtain ⟨k,⟨a,d,l⟩,u⟩ := ((tiny ε e).and_eventually f).exists
    exact l.not_ge ((u a).trans (Finset.sum_le_sum fun i _ => MeshApart.lower (k+1+i) d))

theorem late (bad : ∃ x, 0 < x ∧ ¬Converges x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, Good k → ∀ᶠ T in atTop,
      ε ≤ ∑ i ∈ Finset.range (width k), rate (MeshTest.Test T) (k+1+i) := by
  obtain ⟨ε,e,f⟩ := MeshPort.forced bad
  refine ⟨ε,e,?_⟩
  filter_upwards [f] with k v
  intro g
  filter_upwards [MeshTest.settled k (width k)] with T z
  rw [z]
  exact v g

open Lean in
run_cmd do
  for (n,deps) in #[
      (`MeshCriterion.criterion, #[`StripMesh.often, `MeshApart.zero, `CollatzGoal.criterion,
        `MeshPort.forced, `MeshApart.lower]),
      (`MeshCriterion.late, #[`MeshPort.forced, `MeshTest.settled])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end MeshCriterion
