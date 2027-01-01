import UniformHeight
import A2Forest
import B2Island
import C2Pools

namespace EndToEnd
open GateTest Filter HeightGain CrossScale

theorem safePositive :
    Standard ↔ ∀ B : ℕ, ∃ H ≥ 2, ∀ x ≤ B, 0<x → Safe H x := by
  constructor
  · intro a B
    obtain ⟨H,p,h⟩ := FluxHeight.finiteHeight B
    exact ⟨H,p,fun x b u => h x b (convert.mp a x u)⟩
  intro h
  apply convert.mpr
  intro x p
  obtain ⟨H,_,w⟩ := h x
  obtain ⟨j,e,_⟩ := w x le_rfl p
  exact ⟨j,e⟩

theorem zeroExcluded (H : ℕ) : ¬Safe H 0 := by
  rintro ⟨j,e,bnd⟩
  have z : run 0 j = 0 := by
    clear e bnd
    induction j with
    | zero => rfl
    | succ j ih => rw [run, ih]; rfl
  omega

theorem routes (K : ℕ) :
    Standard ↔
      (∀ᶠ n in atTop, ForestDualCover.Covered n) ∨
      (∃ C H, ∀ m ≥ H, ∃ d, m^2*IslandFinite.count K m d ≤ C*2^m) ∨
      NearCriterion.Bound ∨ SyracuseCriterion.Bound ∨ PooledCriterion.Bound ∨
      PooledSites.Bound ∨ LandingTotal.Bound ∨ LandingRefined.Bound ∨
      OddVisitLanding.Bound ∨ OddVisitLocal.Bound := by
  rw [convert, AuditForest.dual, ← CollatzGoal.criterion, ← B2Island.fixedThreshold,
    C2Pools.near_iff,C2Pools.syracuse_iff,C2Pools.pooled_iff,C2Pools.sites_iff,
    C2Equivalence.total_iff,C2Equivalence.refined_iff,C2Equivalence.landing_iff,
    C2Equivalence.local_iff]
  simp only [C2Pools.All,C2Equivalence.All,or_self]

#print axioms safePositive
#print axioms zeroExcluded
#print axioms routes
end EndToEnd
