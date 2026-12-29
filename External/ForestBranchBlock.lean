import ForestBranchInterval
import ForestBranchPrune
import ForestBranchFrame

namespace ForestBranchBlock
open ForestBranchInterval ForestBranchFrame Finset

def blocked (t : ℕ) (F : Frame) : Bool :=
  decide ((∃ i,t<(F i).p ∨ (F i).cap+(F i).off<(3:ℤ)^(F i).p-2^(F i).p) ∨
    ∃ i j,hi t (F i)<lo (F j))

theorem empty {t : ℕ} {F : Frame} (H : blocked t F=true) : solutions t F=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v V
  have A := (allRows t F v).mp V
  unfold blocked at H
  rcases of_decide_eq_true H with ⟨i,h⟩|⟨i,j,h⟩
  · have m := A i
    rw [ForestBranchPrune.dead h] at m
    exact notMem_empty _ m
  exact h.not_ge ((interval (A j)).1.trans (interval (A i)).2)

open Lean in
run_cmd do
  let n := `ForestBranchBlock.empty
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestBranchFrame.allRows,`ForestBranchPrune.dead,`ForestBranchInterval.interval] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestBranchBlock
