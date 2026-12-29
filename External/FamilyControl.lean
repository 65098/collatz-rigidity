-- Lean 4.30.0-rc2. External FloorRootDensity plus EffectiveFamily.
import EffectiveFamily
import FloorRootDensity
namespace FamilyControl
open EffectiveScale FloorRoot SharedShell

theorem basin (a : Nat) (o : a%2=1) (u : a%3≠0) :
    ∃ L : Nat, ∀ d≥L, ∃ f, Family (Hits a) d (224*(d/224000)) (2^(d/224000)) f := by
  obtain ⟨C,L,p⟩ := FloorRootDensity.shell a o u
  refine ⟨L+C+22400000,?_⟩
  intro d h
  have b : d<2^d := Nat.lt_two_pow_self
  have y : 2^d≤C*shell (Hits a) d := p (2^d) (by omega)
  apply exponential _ C d (by omega) (by omega)
  rw [Nat.mul_assoc];omega

theorem one :
    ∃ L : Nat, ∀ d≥L, ∃ f, Family (Hits 1) d (224*(d/224000)) (2^(d/224000)) f :=
  basin 1 (by decide) (by decide)
#print axioms basin
#print axioms one
end FamilyControl
