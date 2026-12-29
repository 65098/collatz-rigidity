-- Lean 4.30.0-rc2 with the verified density bridge.
import PrimitiveRoots
import Density
namespace PrimitiveDensity
open PrimitiveRoots FloorBand CrossScale Clock24 WordCover
open Classical

def Selected (x : Nat) := Bad x ∧ MinimalUnit x ∧
    ∀ y d, y%3≠0 → run y d=x → 3^odds y d ≤ 2^d

theorem persistent (h : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ C L : Nat, ∀ j≥L, 2^j ≤ C*tally Selected (2^j) := by
  obtain ⟨c,N,g⟩ := CollatzDensity.shellDensity h
  refine ⟨coeff c,N+4*c+9*steps (factor c)+2,?_⟩
  intro j b
  let d := j-2
  have e : j=d+2 := by unfold d;omega
  have r : d<2^d := Nat.lt_two_pow_self
  rw [e]
  apply Nat.le_trans (force c d (g _ (by omega)) (by omega) (by omega))
  apply Nat.mul_le_mul_left
  apply HubVariance.mono
  intro i _
  by_cases t : Primitive i
  · have u : Selected i := ⟨t.1,sub t,noGrowth (sub t)⟩
    simp [bit,u,t]
  · simp [bit,t]

theorem characterization :
    (∀ C L : Nat, ∃ d≥L, C*tally Selected (2^d) < 2^d) ↔
      ∀ x, 0<x → GateTest.Converges x := by
  constructor
  · intro s x p
    apply Classical.byContradiction
    intro e
    obtain ⟨C,L,g⟩ := persistent ⟨x,p,e⟩
    obtain ⟨d,l,u⟩ := s C L
    exact Nat.not_lt_of_ge (g d l) u
  · intro h C L
    have f (x : Nat) : ¬Selected x := fun u => u.1.2.2 (h x u.1.1)
    refine ⟨L,Nat.le_refl _,?_⟩
    simp only [tally,bit,if_neg (f _),Competition.empty,Nat.mul_zero]
    exact Nat.pow_pos (by decide)
#print axioms persistent
#print axioms characterization
end PrimitiveDensity
