import ForestTwinCost

namespace B2Twin
open Classical GateTest Filter Finset IslandPortThin

theorem vanishes (g : ∀ x, 0<x → Converges x)
    (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) (H : ℕ) : ForestTwinCost.cost K A H = 0 := by
  have z (i : ℕ) : base i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x m
    have d := (mem_sdiff.mp m).1
    have u := (mem_filter.mp (mem_filter.mp (mem_filter.mp d).1).1).2
    exact u.1.1.2.2 (g _ (Nat.succ_pos _))
  simp [ForestTwinCost.cost, GuardSourceTower.low,z]

theorem bounded_iff (K : ℕ → ℕ → ℕ → ℕ) {A : ℕ → ℕ} (va : IslandPortIterLog.Valid A) :
    (∃ R : ℝ, ∃ᶠ H in atTop, ForestTwinCost.cost K A H ≤ R) ↔ ∀ x, 0<x → Converges x := by
  constructor
  · rintro ⟨R,h⟩
    exact CollatzGoal.criterion.mpr (ForestTwinCost.sufficient K A va h)
  intro g
  exact ⟨0, Frequently.of_forall (fun H => le_of_eq (vanishes g K A H))⟩

#print axioms vanishes
#print axioms bounded_iff
end B2Twin
