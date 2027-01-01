import IslandPortGapJoin
namespace UniformEarliest
open IslandPortEarliestFee GuardSourceTower StripWidths IslandPortGapLane IslandPortGapNear
open Finset Classical
noncomputable section

theorem stable (P : Pool) : low (low P 0) 0 = low P 0 := by
  funext i
  ext x
  refine ⟨fun m => (mem_filter.mp m).1,fun v => mem_filter.mpr ⟨v,?_⟩⟩
  apply le_trans _ (mem_filter.mp v).2
  apply card_le_card
  intro j m
  exact mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp (mem_filter.mp m).2).1⟩

theorem same (P : Pool) (A : ℕ → ℕ → Pool) : charged (low P 0) A = charged P A := by
  unfold charged
  rw [stable]

variable {P : Pool}
theorem cost {A : ℕ → ℕ → Pool} {C : ℝ} (c : 0≤C)
    (p : ∀ i, ∀ x∈low P 0 i, Regular i x)
    (q : ∀ i, ∀ x∈low P 0 i, ∀ H, amount A i x H ≤ C*StripStopping.fee i x) :
    Summable (mass (charged P A)) := by
  rw [←same]
  exact charge c p q

theorem near (p : ∀ i, ∀ x∈low P 0 i, Regular i x) :
    Summable (mass (charged P small)) := by
  rw [←same]
  exact IslandPortGapNear.paid p

theorem times (p : ∀ i, ∀ x∈low P 0 i, Regular i x) (U : ℕ → ℕ → Finset ℕ)
    (l : ∀ i, ∀ x∈low P 0 i, (U i x).card≤gap i x+1) :
    Summable (mass (charged P (menu U))) := by
  rw [←same]
  exact IslandPortGapNear.times p U l

theorem late (p : ∀ i, ∀ x∈low P 0 i, Regular i x) (K : ℕ → ℕ → ℕ) :
    Summable (mass (charged P (lane K))) := by
  rw [←same]
  exact IslandPortGapLane.paid p K

theorem bundle (p : ∀ i, ∀ x∈low P 0 i, Regular i x) (K : ℕ → ℕ → ℕ → ℕ) :
    Summable (mass (charged P (IslandPortGapScale.bundle K))) := by
  rw [←same]
  exact IslandPortGapScale.paid K p
#print axioms stable
#print axioms same
#print axioms cost
#print axioms near
#print axioms times
#print axioms late
#print axioms bundle
end
end UniformEarliest
