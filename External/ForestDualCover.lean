import ForestDualPacking
import FinalGoal

namespace ForestDualCover
open ForestDualPacking ForestDualGate ForestGatePacking IslandPortGateDest
open GateTest Filter Finset

/-- Each family must hit at least one list, possibly at just one column. -/
def Covered (n : ℕ) :=
  ∃ Z F : Finset ℕ, Z.card ≤ cap n ∧ F.card ≤ cap n ∧
    ∀ T E : Finset ℕ, T ⊆ candidates n → T.card = n+1 → E.card = n+1 →
      stamped n T E → (∀ z ∈ T, ready n z) →
      ¬ Disjoint (T.image (dest n)) Z ∨ ¬ Disjoint E F

theorem obstruction (bad : ∃ x, 0 < x ∧ ¬ Converges x) :
    ∃ᶠ n in atTop, ¬ Covered n := by
  apply ((ForestDualWide.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨h,a⟩ ⟨Z,F,u,v,w⟩
  obtain ⟨T,E,s,l,q,r,t,b,e⟩ := chooseOne a (h Z F u v)
  exact (w T E s l q b e).elim (fun f => f r) (fun f => f t)

theorem sufficient (h : ∀ᶠ n in atTop, Covered n) : CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x hx
  by_contra bad
  exact (obstruction ⟨x,hx,bad⟩) (h.mono fun _ c => not_not.mpr c)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualCover.obstruction, #[`ForestDualWide.forced, `ForestDualPacking.chooseOne]),
      (`ForestDualCover.sufficient, #[`ForestDualCover.obstruction, `CollatzGoal.criterion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestDualCover
