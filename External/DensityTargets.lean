import Support
import StripPreEdge
import FinalGoal

namespace DensityTargets
open CollatzResearch GateTest

/-- Positive starts strictly below N. Both the multiplier and the cutoff are arbitrary. -/
def ZeroLower : Prop := ∀ C L : ℕ, ∃ N > L, C * badPrefix N < N

theorem criterion : ZeroLower ↔ ∀ x, 0 < x → Converges x := by
  constructor
  · intro h x X
    by_contra E
    obtain ⟨c,n,g⟩ := CollatzDensity.density ⟨x,X,E⟩
    obtain ⟨N,G,B⟩ := h c n
    exact B.not_ge (g N G.le)
  · intro conv C L
    refine ⟨L+1, by omega, ?_⟩
    have z (k : ℕ) : FoldShell.sum FoldShell.live 1 k = 0 := by
      unfold FoldShell.sum
      induction k with
      | zero => rfl
      | succ k ih =>
        have p : ∃ j, CrossScale.run (1+k) j = 1 := conv _ (by omega)
        rw [OddCharge.bill, ih]
        simp [FoldShell.live, p]
    simp [badPrefix, z]

def SupportSparse : Prop :=
  ∀ B L : ℕ, ∃ d, L < d ∧ B * CoverProgress.support (2^d) d (2^d) < 3^d

theorem fromSupport (s : SupportSparse) : ZeroLower :=
  criterion.mpr (CollatzDensity.convergenceFromSupport s)

theorem fromBoundary (s : Summable (StripPreSeries.frac StripPreEdge.rest)) : ZeroLower :=
  criterion.mpr (StripPreEdge.criterion.mpr s)

theorem fromWindow (s : CollatzGoal.FinalBound) : ZeroLower :=
  criterion.mpr (CollatzGoal.convergence_of_finalBound s)

open Lean in
run_cmd do
  let env ← getEnv
  for (n, dep) in #[
      (`DensityTargets.criterion, `CollatzDensity.density),
      (`DensityTargets.fromSupport, `CollatzDensity.convergenceFromSupport),
      (`DensityTargets.fromBoundary, `StripPreEdge.criterion),
      (`DensityTargets.fromWindow, `CollatzGoal.convergence_of_finalBound)] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"

end DensityTargets
