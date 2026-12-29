-- Lean 4.30.0-rc2. Once the top seam is removed, a change of real suffix moves
-- the crossing threshold by at most its odd depth, independently of the number of histories.
import StripPoolFourResult
import ForestTopScale
namespace StripPoolSeam
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
noncomputable section
variable {n K x y z v t u r s p q : ℕ}
open StripPoolScale
variable {l m a : ℕ}
def distance (z v : ℕ) := z-v+(v-z)
def Outer (n a z v : ℕ) :=
  4*prec n*distance z v ≤ min z v+4*prec n*a
def Inner (n a z v : ℕ) :=
  4*prec n*distance z v+(4*prec n+1)*a ≤ min z v

theorem align (a0 : 2^128≤n) (Z : z∈shell n) (V : v∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (b : t≤M n) (c : u≤M n) (eq : odds x t=odds y u)
    (lo : z+rad n<2^height n) (hi : v+rad n<2^height n)
    (h : Close (4*prec n) (2^l*x) (2^m*y)) : t+l=u+m := by
  have e := StripPoolScale.compare a0 Z V L R b c h
  rw [eq,mul_assoc,mul_assoc] at e
  have g := cancel (by positivity) e
  exact (ForestTopScale.expLe a0 Z hi g.1).antisymm (ForestTopScale.expLe a0 V lo g.2)

theorem forward (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (A : odds x t=a) (B : odds y u=a) (sync : t+l=u+m)
    (h : K*(2^l*x)≤(K+1)*(2^m*y)) : K*z≤(K+1)*v+K*a := by
  have e : 2^t*2^l=2^u*2^m := by rw [←pow_add,←pow_add,sync]
  have f := Nat.mul_le_mul_left (2^l) (GuardPackSpace.line L A).2
  have g := Nat.mul_le_mul_left (2^m) (GuardPackSpace.line R B).1
  have p : K*(2^t*2^l*z) ≤ (K+1)*(2^u*2^m*v)+K*(2^t*2^l*a) := by
    linarith only [Nat.mul_le_mul_left K f,Nat.mul_le_mul_left (K+1) g,
      Nat.mul_le_mul_left (3^a) h]
  rw [e] at p
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^u*2^m)
  linarith only [p]

theorem back (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (A : odds x t=a) (B : odds y u=a) (sync : t+l=u+m)
    (h : K*z+(K+1)*a≤(K+1)*v) : K*(2^l*x)≤(K+1)*(2^m*y) := by
  have e : 2^t*2^l=2^u*2^m := by rw [←pow_add,←pow_add,sync]
  have f : 3^a*(2^l*x)≤2^u*2^m*z := by
    rw [←e]
    linarith only [Nat.mul_le_mul_left (2^l) (GuardPackSpace.line L A).1]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^a)
  linarith only [Nat.mul_le_mul_left K f,Nat.mul_le_mul_left ((K+1)*2^m) (GuardPackSpace.line R B).2,
    Nat.mul_le_mul_left (2^u*2^m) h]

theorem outer (a0 : 2^128≤n) (Z : z∈shell n) (V : v∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (b : t≤M n) (c : u≤M n) (A : odds x t=a) (B : odds y u=a)
    (lo : z+rad n<2^height n) (hi : v+rad n<2^height n)
    (h : Close (4*prec n) (2^l*x) (2^m*y)) : Outer n a z v := by
  have E := align a0 Z V L R b c (A.trans B.symm) lo hi h
  unfold Outer
  rcases le_total v z with p|p
  · rw [show distance z v=z-v by unfold distance;omega,min_eq_right p]
    have f := forward L R A B E h.1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
    rw [Nat.add_sub_cancel_left];linarith only [f]
  rw [show distance z v=v-z by unfold distance;omega,min_eq_left p]
  have f := forward R L B A E.symm h.2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [Nat.add_sub_cancel_left];linarith only [f]
theorem inner (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (A : odds x t=a) (B : odds y u=a) (E : t+l=u+m) (h : Inner n a z v) :
    Close (4*prec n) (2^l*x) (2^m*y) := by
  constructor
  · apply back L R A B E
    have y0 := h.trans (min_le_right ..)
    have c := Nat.mul_le_mul_left (4*prec n) (show z≤v+distance z v by unfold distance;omega)
    linarith only [y0,c]
  apply back R L B A E.symm
  have y0 := h.trans (min_le_left ..)
  have c := Nat.mul_le_mul_left (4*prec n) (show v≤z+distance z v by unfold distance;omega)
  linarith only [y0,c]
#print axioms align
#print axioms outer
#print axioms inner
end
end StripPoolSeam
