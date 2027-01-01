import ForestMenuResidual
namespace IntentAudit
open ForestMenuEnergy GuardSourceTower GuardBloomCost ForestMenuResidual Filter
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)

theorem selection_equiv :
    (∃ R : ℝ, ∃ᶠ H in atTop, ∃ V, valid K A C Z H V ∧
      residual K A C Z H V ≤ R * total (S K A C Z) H) ↔
    (∃ R : ℝ, ∃ᶠ H in atTop, farSum K A C Z H ≤ R * total (S K A C Z) H) := by
  constructor
  · rintro ⟨R,h⟩
    obtain ⟨L,e⟩ := ForestMenuResidual.compare K A C Z
    refine ⟨R+L,h.mono ?_⟩
    rintro H ⟨V,v,r⟩
    rw [add_mul]
    exact (e H V v).trans (add_le_add r le_rfl)
  · rintro ⟨R,h⟩
    refine ⟨R,h.mono ?_⟩
    intro H b
    refine ⟨fun _ _ => ∅,?_,?_⟩
    · intro j _ y _
      exact ⟨Finset.empty_subset _,fun m _ impossible => by simp at impossible⟩
    · simpa only [farSum, ForestMenuResidual.residual, StripHarmonic.old, Finset.sdiff_empty] using b

#print axioms selection_equiv
end IntentAudit
