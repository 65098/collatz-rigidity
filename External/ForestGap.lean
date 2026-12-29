import ForestCeiling
import BandGrid

namespace ForestGap
open GuardSourceGrid GuardSourceBloom BandClean GuardBloomBands GateTest Filter
noncomputable section

def full (h : ℕ) := rows DepthPool.pool ((h+1)^4) 1 h

theorem gap {h x H k d : ℕ} (m : x ∈ rows (clean full H) k d h) :
    ∃ r<2^((h+1)^4), ¬Ext DepthPool.pool ((h+1)^4) r h x := by
  classical
  by_contra! b
  exact (Finset.mem_sdiff.mp (sub _ _ _ _ m)).2
    (Finset.mem_filter.mpr ⟨(BandBranch.inside m).2,b⟩)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      2^(h+1)<(h+1)^2*(BandGrid.kept full k h).card ∧
      ∀ x ∈ BandGrid.kept full k h,
        (∀ r<2^k, Ext DepthPool.pool k r h x) ∧
        ∃ r<2^((h+1)^4), ¬Ext DepthPool.pool ((h+1)^4) r h x := by
  filter_upwards [BandClean.twice bad full ForestCeiling.quartic] with k a
  obtain ⟨h,l,b,c⟩ := a
  refine ⟨h,l,b,c,fun x e => ⟨?_,gap e⟩⟩
  intro r p
  obtain ⟨j,y,u,_,v,q,_⟩ := BandBranch.branch e r p
  exact ⟨j,u,y,(BandBranch.inside v).2,q⟩
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGap.gap, #[`BandBranch.inside, `GuardSourceGrid.sub]),
      (`ForestGap.forced, #[`BandClean.twice, `ForestCeiling.quartic, `ForestGap.gap, `BandBranch.branch])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestGap
