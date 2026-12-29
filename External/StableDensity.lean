-- Lean 4.30.0-rc2. Requires the external FloorRootDensity bridge.
import StableEntry
import EffectiveFamily
import FloorRootDensity
import PrimitiveDensity
namespace StableDensity
open StableEntry StableBasin PrimitiveRoots PrimitiveDensity ForwardFloors FloorRoot
open SharedShell GateTest EffectiveScale

theorem baseDensity (a : Nat) (o : a%2=1) (u : a%3≠0) :
    ∃ C L : Nat, ∀ d≥L, 2^d≤C*tally (Base a) (2^d) := by
  obtain ⟨c,L,p⟩ := FloorRootDensity.shell a o u
  refine ⟨coeff c,L+a+4*c+9*FloorBand.steps (factor c)+2,?_⟩
  intro d b
  let t := d-2
  have y : t<2^t := Nat.lt_two_pow_self
  have z : a<2^(t-4*c) := Nat.lt_of_le_of_lt (by unfold t;omega) Nat.lt_two_pow_self
  have g := Nat.mul_lt_mul_of_pos_left z (show 0<2^(4*c) from Nat.pow_pos (by decide))
  rw [← Nat.pow_add,Nat.add_sub_of_le (by unfold t;omega)] at g
  rw [show d=t+2 by unfold t;omega]
  exact force a c t g (p _ (by unfold t at *;omega)) (by unfold t;omega) (by unfold t;omega)

theorem fixed (a : Nat) (o : a%2=1) (u : a%3≠0) :
    ∃ C B L : Nat, ∀ s≥L, ∀ m, 378*(B+m)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧
        ∃ f, Family (fun x => Base a x ∧ Falling B m x)
          d (224*(d/224000)) (2^(d/224000)) f := by
  obtain ⟨c,L,g⟩ := baseDensity a o u
  refine ⟨2*c,88*c,L+2*c+22400000+a,?_⟩
  intro s h m w
  have t := retain (Base a) (fun _ p => p.2.1) c (88*c) (s+2*(2*c)) m
    (by unfold depth;omega) (Nat.le_of_lt Nat.lt_two_pow_self) (g _ (by omega))
  obtain ⟨d,l,b,r⟩ := selectShell _ _ _ t
  exact ⟨d,l,b,exponential _ _ _ (by omega) (by omega) r⟩

theorem selected {a x : Nat} (p : Minimum a) (b : Base a x) :
    Selected x ∧ Guard a x := by
  exact ⟨⟨⟨by have := b.2.1;omega,b.2.1,(outside p b.1 b.2.1).1⟩,b.2,noGrowth b.2⟩,
    protect p b.1⟩

theorem necessary (e : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ a C B L : Nat, Minimum a ∧ ∀ s≥L, ∀ m, 378*(B+m)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧
        ∃ f, Family (fun x => Base a x ∧ Falling B m x)
          d (224*(d/224000)) (2^(d/224000)) f := by
  obtain ⟨a,p,y,_⟩ := minimum e
  obtain ⟨C,B,L,r⟩ := fixed a (by omega) p.2.1
  exact ⟨a,C,B,L,p,r⟩

theorem one :
    ∃ C B L : Nat, ∀ s≥L, ∀ m, 378*(B+m)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧
        ∃ f, Family (fun x => Base 1 x ∧ Falling B m x)
          d (224*(d/224000)) (2^(d/224000)) f :=
  fixed 1 (by decide) (by decide)
#print axioms baseDensity
#print axioms necessary
#print axioms selected
#print axioms one
end StableDensity
