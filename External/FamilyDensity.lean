-- Lean 4.30.0-rc2. External ForwardDensity and unified SharedShell.
import EffectiveFamily
import ForwardDensity
namespace FamilyDensity
open PrimitiveDensity ForwardFloors SharedShell GateTest EffectiveScale

theorem necessary (e : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C D L : Nat, ∀ s≥L, ∀ m, 378*(D+m)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧
        ∃ f, Family (fun x => Selected x ∧ Falling D m x)
          d (224*(d/224000)) (2^(d/224000)) f := by
  obtain ⟨C,D,L,h⟩ := ForwardDensity.necessary e
  refine ⟨C,D,L+C+22400000,?_⟩
  intro s b m g
  obtain ⟨d,l,u,p⟩ := selectShell (fun x => Selected x ∧ Falling D m x) C s
    (h _ (by omega) m (by omega))
  exact ⟨d,l,u,exponential _ C d (by omega) (by omega) p⟩

#print axioms necessary
end FamilyDensity
