import UnitBudgetPrice
import UnitCylinder

/-! Finite approximant hypotheses sufficient for a uniform Syracuse atom floor. -/
namespace UnitBudgetFloor
open Finset UnitBudget UnitBudgetPrice
noncomputable section

/-- The single price covers either the next transition or a final partial block. -/
def Bounds (G : ℕ → ℕ → ℝ) (C : ℝ) (L : ℕ) : Prop :=
  (∀ i ≥ L, (3:ℝ)^depth i / 2 ≤ ∑ y ∈ range (3^depth i), G i y) ∧
  (∀ i ≥ L, ∀ y a : ℕ, y ≡ a [MOD 3^depth i] → G i y = G i a) ∧
  (∀ i ≥ L, ∀ y, G i y - price C i ≤ G (i+1) y) ∧
  (∀ i ≥ L, ∀ n, n = depth i ∨ n = depth i + 1 →
    ∀ y, G i y - price C i ≤ StreamEdge.rho n y)

variable {G : ℕ → ℕ → ℝ} {C : ℝ} {L : ℕ}

theorem cylinder (h : Bounds G C L) :
    ∃ m a : ℕ, ∀ n ≥ m, ∀ y : ℕ, y ≡ a [MOD 3^m] → 1/4 ≤ StreamEdge.rho n y :=
  UnitBudget.cylinder (paid C) h.1 h.2.1 h.2.2.1 h.2.2.2

theorem uniform (h : Bounds G C L) : ∃ c : ℝ, 0 < c ∧ PeriodFloor.Floor c :=
  UnitCylinder.uniform (cylinder h)

#print axioms cylinder
#print axioms uniform
end
end UnitBudgetFloor
