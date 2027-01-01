import ForestQuarter
import ForestDualCover
import ForestCluster
import ForestMenuJoint
import ForestCoreClique

namespace AuditForest
open Classical Finset Filter GateTest CollatzGoal GuardSourceTower ForestMenuEnergy GuardBloomCost
variable (K : ℕ → ℕ → ℕ → ℕ)

theorem emptyPool (h : FinalBound) (i : ℕ) : DepthPool.pool i = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x d
  have u := (mem_filter.mp (mem_filter.mp (mem_filter.mp d).1).1).2
  exact u.1.1.2.2 (criterion.mpr h _ (Nat.succ_pos _))

theorem lateZero (A : ℕ) {R : ℝ} (p : 0 ≤ R) :
    ForestFast.late K (ForestQuarter.clock A) R ↔ FinalBound := by
  refine ⟨ForestQuarter.sufficient K A p,?_⟩
  intro h i x H a
  have b := (Finset.mem_sdiff.mp (mem_filter.mp a).1).1
  rw [emptyPool h] at b
  exact (notMem_empty _ b).elim

theorem cluster (A : ℕ) :
    (∃ᶠ H in atTop, ForestScoreCost.cost (ForestCluster.pool K) A H ≤ 0) ↔ FinalBound := by
  refine ⟨ForestCluster.sufficient K A,?_⟩
  intro h
  have e (j : ℕ) : ForestCluster.pool K j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y m
    have v := ForestCluster.subset K j m
    rw [emptyPool h] at v
    exact notMem_empty _ v
  exact Frequently.of_forall (fun H => by simp [ForestScoreCost.cost,low,e])

theorem dual : (∀ᶠ n in atTop, ForestDualCover.Covered n) ↔ FinalBound := by
  refine ⟨ForestDualCover.sufficient,?_⟩
  intro h
  apply Eventually.of_forall
  intro n
  refine ⟨∅,∅,by simp,by simp,?_⟩
  intro T E _ _ _ st _
  obtain ⟨y,I,m,z,u,_,b,g,_⟩ := ForestDualPacking.forget st
  obtain ⟨i,d⟩ := card_pos.mp (show 0<I.card by omega)
  obtain ⟨_,_,_,l,o,_⟩ := b i d
  have r : 0 < ForestGateFamily.prefixAt y i := lt_trans (Nat.two_pow_pos _) (l.2.2 0 o)
  obtain ⟨s,f⟩ := criterion.mpr h _ r
  obtain ⟨t,q⟩ := criterion.mpr h _ (Nat.succ_pos (ForestGateFamily.prefixAt y i))
  exact (g i d i d s t (f.trans q.symm)).elim

variable (A : ℕ → ℕ) (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
theorem emptyMenu (h : FinalBound) (j : ℕ) : S K A C Z j = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y m
  have v := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (twin K A C Z j m)).1).1).1
  rw [emptyPool h] at v
  exact notMem_empty _ v

variable (a : IslandPortIterLog.Valid A) (p : IslandPortMenuFee.FitsBook C Z)
include a p
theorem energy (R : ℝ) :
    (∃ᶠ H in atTop, farSum K A C Z H ≤ R*total (S K A C Z) H) ↔ FinalBound := by
  refine ⟨ForestMenuEnergy.sufficient K A C Z a p,?_⟩
  intro h
  exact Frequently.of_forall fun H => by simp [farSum,total,mass,emptyMenu K A C Z h]

theorem joint (R : ℝ) :
    (∃ᶠ H in atTop, ∃ V, ForestMenuResidual.valid K A C Z H V ∧
      ForestMenuJoint.cost K A C Z H V ≤ R*total (S K A C Z) H) ↔ FinalBound := by
  refine ⟨ForestMenuJoint.sufficient K A C Z a p,?_⟩
  intro h
  apply Frequently.of_forall
  intro H
  refine ⟨fun _ _ => ∅,?_,?_⟩
  · simp [ForestMenuResidual.valid,emptyMenu K A C Z h]
  · simp [ForestMenuJoint.cost,GuardMissEnergy.bill,total,mass,emptyMenu K A C Z h]

theorem clique (m j : ℕ) (u : 0 < m) :
    (¬ForestCoreClique.ExistsClique K A C Z m j) ↔ FinalBound := by
  refine ⟨fun q => ForestCoreClique.sufficient K A C Z a p ⟨m,j,q⟩,?_⟩
  rintro h ⟨y,T,l,t,_⟩
  obtain ⟨i,r⟩ := card_pos.mp (u.trans_le l)
  have v := StripFanCore.sub (S K A C Z) i (t i r).2
  rw [emptyMenu K A C Z h] at v
  exact notMem_empty _ v
#print axioms emptyPool
#print axioms lateZero
#print axioms cluster
#print axioms dual
#print axioms emptyMenu
#print axioms energy
#print axioms joint
#print axioms clique
end AuditForest
