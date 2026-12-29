import FloorRootDensity
import PrimitiveRoots

namespace BoundaryDensity
open PrimitiveRoots GateTest

/-- If a counterexample exists, both classes occupy a fixed positive
fraction of every sufficiently large interval [N, 2N). -/
theorem both (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ c L : Nat, ∀ N≥L,
      N ≤ c * tally (fun i => Converges (N+i)) N ∧
      N ≤ c * tally (fun i => ¬Converges (N+i)) N := by
  obtain ⟨c,L,p⟩ := FloorRootDensity.shell 1 (by decide) (by decide)
  obtain ⟨d,M,q⟩ := CollatzDensity.shellDensity h
  refine ⟨max c d,max L M,?_⟩
  intro N l
  have u : N ≤ c * tally (fun i => Converges (N+i)) N := p N (by omega)
  have v := q N (by omega)
  have e : FoldShell.live = fun x => WordCover.bit (¬Converges x) := by
    funext x
    by_cases b : ∃ j, CrossScale.run x j=1 <;>
      simp [FoldShell.live, WordCover.bit, Converges, b]
  rw [e] at v
  exact ⟨Nat.le_trans u (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)),
    Nat.le_trans v (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))⟩

open Lean in
run_cmd do
  let env ← getEnv
  let n := `BoundaryDensity.both
  let some ci := env.find? n | throwError "Missing {n}"
  unless ci.isTheorem do throwError "Not a theorem {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`FloorRootDensity.shell, `CollatzDensity.shellDensity] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end BoundaryDensity
