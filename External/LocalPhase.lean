import PhaseBox
import PhaseDistance
import FinalGoal

namespace LocalPhase
open PhaseBox PhaseMatching IslandLadderLog GateTest StripMesh GuardClockBands
open GuardClockMeshCut GuardClockSix Filter

def Cluster (h : ℕ) (R : Finset (ℕ × ℕ)) :=
  Single h R ∧ h < R.card ∧ ∀ x ∈ R, ∀ y ∈ R,
    x.1 < y.1 + PhaseBox.width h ∧
    x.2 < y.2 + 2*PhaseBox.width h + 12*step h + 4

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∃ K : ℕ, ∀ k≥K, Good k → ∃ T : Finset ℕ, T⊆zone k ∧
      δ≤costOf T ∧ δ*k.sqrt≤T.card ∧
      (∀ h∈T, ∃ R, Cluster h R) ∧
      ∀ h∈T, ∀ j∈T, ∀ y, Used h y → Used j y → h=j := by
  obtain ⟨δ,p,K,f⟩ := PhaseDensity.forced bad
  refine ⟨δ,p,K,fun k a e => ?_⟩
  obtain ⟨T,u,v,w,t,z⟩ := f k a e
  refine ⟨T,u,v,w,?_,z⟩
  intro h m
  obtain ⟨l,S,r,d⟩ := t h m
  obtain ⟨R,i,b,c⟩ := narrow l r d
  refine ⟨R,?_,b,fun x j y o => ⟨c x j y o,PhaseDistance.close l r (i j) (i o) (c x j y o)⟩⟩
  obtain ⟨⟨s,g,q⟩,a',b',w'⟩ := r
  exact ⟨⟨fun x j => s x (i j),g.mono i,q.mono i⟩,a',b',fun x j => w' x (i j)⟩

theorem sufficient (small : ∀ᶠ h : ℕ in atTop, ∀ R, ¬Cluster h R) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra q
  obtain ⟨δ,e,K,f⟩ := forced ⟨x,p,q⟩
  obtain ⟨H,b⟩ := eventually_atTop.mp small
  obtain ⟨k,g,l⟩ := (StripMesh.often.and_eventually (eventually_ge_atTop (K+H))).exists
  obtain ⟨T,u,v,_,t,_⟩ := f k (by omega) g
  have ne : T.Nonempty := by
    by_contra! r
    simp [costOf,r] at v
    exact e.not_ge v
  obtain ⟨h,m⟩ := ne
  obtain ⟨R,c⟩ := t h m
  have := (Finset.mem_Ico.mp (u m)).1
  exact b h (by omega) R c

open Lean in
run_cmd do
  for (n,deps) in #[
      (`LocalPhase.forced, #[`PhaseDensity.forced, `PhaseBox.narrow, `PhaseDistance.close]),
      (`LocalPhase.sufficient, #[`LocalPhase.forced, `CollatzGoal.criterion, `StripMesh.often])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end LocalPhase
