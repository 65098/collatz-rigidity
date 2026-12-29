import HarmonicObstruction
import HarmonicUpperThin

/-! The harmonic test permits arbitrary late successful horizons.
Only n/11 distinct endpoints are needed in this weaker formulation. -/
namespace HarmonicThin
open Filter Finset Q1Retention

theorem equivalence : Thin ↔ ∀ x, 0<x → GateTest.Converges x :=
  ⟨sufficient,HarmonicUpper.thin⟩

def Weak : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ᶠ n : ℕ in atTop, ∀ B : Finset ℕ,
    (∀ b ∈ B, b%2=1 ∧ b < 2^n) → 1 ∉ B.image (S^[n]) →
    (B.image (S^[n])).card ≤ n/11 → (∑ b ∈ B, (1:ℝ)/b) ≤ ε*n

theorem weak_iff : Weak ↔ ∀ x, 0<x → GateTest.Converges x := by
  constructor
  · intro h
    by_contra g
    obtain ⟨e,p,t⟩ := obstruction g
    obtain ⟨n,u,A,b,v,c,d⟩ := ((h e p).and_eventually t).exists
    exact d.not_ge (u A b v c)
  intro g e p
  exact ((HarmonicUpper.thin g e p).mono (fun n h B a b k =>
    h B a b (k.trans (Nat.div_le_self n 11)))).frequently

#print axioms equivalence
#print axioms weak_iff
end HarmonicThin

