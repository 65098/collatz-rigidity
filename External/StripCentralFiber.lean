-- Lean 4.30.0-rc2. Independent module.
import StripCentralWindow
namespace StripCentralFiber
open Erdos1135 Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open StripPoolExtend Clock24 FloorVisits CrossScale Finset GateTest
noncomputable section
local notation "State" => NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
variable {b n r y z k q e t A : ℕ}

open StripCentralBlock StripCentralExact StripCentralWindow StripPoolLoss GuardDualFuture
open StripCentralFan Classical
variable {x P l v m d j H K : ℕ} {S : Finset ℕ}

def Fixed (H A z t P K : ℕ) (S : Finset ℕ) :=
  (∀ x∈S,Rise P z x A t ∧ Landing H x z t ∧ 2^t*z≤2*(3^A*x) ∧ 3^A*x≤2^t*z) ∧
  (∀ x∈S,∀ y∈S,Close K x y)

theorem bounds (p : Rise P z x A t) (a : A≤2^P) (w : 2≤z) :
    2^t*z≤2*(3^A*x) ∧ 3^A*x≤2^t*z := by
  have g := tight (pay p a (by omega : 1+1≤z))
  have h := OddCharge.ordered x t
  unfold OddCharge.base OddCharge.top at h
  rw [p.2.2.1,p.2.2.2.1,one_mul] at g
  rw [p.2.2.1,p.2.2.2.1] at h
  exact ⟨g,h⟩

theorem fixed (b0 : 200≤b) (r : Available b n q) (p : 2≤z) (u : z%3≠0)
    (w : z≤H) (c : H<2*z) (d : K+1≤z)
    (h : 1≤P) (a : m+2≤A) (e : A≤2^P) (g : b+3*A≤2^(5*v))
    (j : 2*A+gap b n q P P v m≤k) :
    ∃ t,k≤t ∧ t≤k+3 ∧ ∃ V : Finset ℕ,2^m≤4*V.card ∧ V.card≤2^m ∧ Fixed H A z t P K V := by
  obtain ⟨S,s,f⟩ := family b0 r (by omega : 0<z) u h a h e g j
  obtain ⟨t,t0,t1,V,v0,i,R⟩ := same f
  refine ⟨t,t0,t1,V,s.symm.trans_le i,(card_le_card v0).trans_eq s,?_,?_⟩
  · intro x X
    have q0 := R x X
    exact ⟨q0,⟨q0.2.2.1,w,fun i I => c.trans_le (q0.2.2.2.2.1 i I)⟩,bounds q0 e p⟩
  exact fun _ X _ Y => close (R _ X) (R _ Y) e d

theorem mass (p : 0<z) (g : Fixed H A z t P K S) :
    ((2:ℝ)^t*z)*(∑ x∈S,(1:ℝ)/x) ≤ S.card*(2*3^A:ℝ) := by
  rw [mul_sum]
  apply le_trans (b:=∑ _i∈S,(2:ℝ)*3^A)
  · apply sum_le_sum
    intro x I
    have q := (g.1 _ I).2.2.1
    have w : 0<x := by
      by_contra! c;rw [Nat.eq_zero_of_le_zero c,mul_zero,mul_zero] at q
      exact (by positivity : 0<2^t*z).not_ge q
    rw [mul_one_div,div_le_iff₀ (by positivity),mul_assoc]
    exact_mod_cast q
  simp
#print axioms fixed
#print axioms mass
end
end StripCentralFiber
