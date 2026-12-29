-- Lean 4.30.0-rc2, Mazur bridge as in verify_floor_density.sh
import ForwardFloors
import PrimitiveDensity
namespace ForwardDensity
open PrimitiveRoots PrimitiveDensity ForwardFloors
theorem necessary (h : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ C B L : Nat, ∀ d≥L, ∀ m, 378*(B+m)≤d →
      2^d≤C*tally (fun x => Selected x ∧ Falling B m x) (2^d) := by
  obtain ⟨C,L,p⟩ := persistent h
  refine ⟨2*C,88*C,L,?_⟩
  intro d l m g
  exact retain Selected (fun _ w => w.1.2.1) C _ d m
    (by unfold depth;omega) (Nat.le_of_lt Nat.lt_two_pow_self) (p d l)
#print axioms necessary
end ForwardDensity
