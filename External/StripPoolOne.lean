-- Lean 4.30.0-rc2. At one fixed inverse depth a short multiplicative interval sees one batch.
import StripPoolInverse
namespace StripPoolOne
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
noncomputable section
variable {n K x y z v t u r s p q : ℕ}
open StripPoolInverse
theorem monotone (a : 2^128≤n) (Z : z∈shell n)
    (l : Landing (2^height n) x z t) (m : Landing (2^height n) y v t)
    (d : t≤2^(g n-13)) (h : 4*x≤5*y) : odds y t≤odds x t := by
  by_contra! w
  have B := (StripPoolRates.room a).1
  have e : 2^height n=2^(height n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤height n)]
  have u : odds x t * 8≤2^(height n-1) := by
    apply (Nat.mul_le_mul_right _ ((ForestGateFiber.oddCount x t).trans d)).trans
    rw [show (8:ℕ)=2^3 by decide,←pow_add]
    unfold g
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have big : 12*odds x t+5*v<12*z := by
    have := (mem_Ioc.mp Z).1
    have := m.2.1
    omega
  have grow : 3*3^odds x t ≤ 3^odds y t := by
    rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) w
  have L := (GuardPackSpace.line l rfl).2
  have R := (GuardPackSpace.line m rfl).1
  have E := Nat.mul_lt_mul_of_pos_left big (Nat.two_pow_pos t)
  linarith only [E,L,R,Nat.mul_le_mul_right x grow,Nat.mul_le_mul_left (3^odds y t) h]

theorem fixed (a : 2^128≤n) (S : Strong n z v) (Z : z∈shell n) (V : v∈shell n)
    (l : Landing (2^height n) x z t) (m : Landing (2^height n) y v t)
    (d : t≤2^(g n-13)) :
    ¬Close (4*prec n) x y := by
  intro h
  have k : 0<prec n := Nat.two_pow_pos _
  have p : 4*x≤5*y := by
    apply Nat.le_of_mul_le_mul_left _ k
    linarith only [h.1,Nat.mul_le_mul_right y k]
  have q : 4*y≤5*x := by
    apply Nat.le_of_mul_le_mul_left _ k
    linarith only [h.2,Nat.mul_le_mul_right x k]
  have g0 := (monotone a Z l m d p).antisymm (monotone a V m l d q)
  have A := depth (p:=0) (t:=t) a (Nat.zero_le _) d
  exact mismatch a S Z V l m A A rfl h (by rw [g0,odds,odds])

theorem window (a : 2^128≤n) (S : Strong n z v) (Z : z∈shell n) (V : v∈shell n)
    (l : Landing (2^height n) x z t) (m : Landing (2^height n) y v t)
    (d : t≤2^(g n-13)) (p0 : r≤x) (p1 : x≤r+s) (q0 : r≤y) (q1 : y≤r+s)
    (small : 4*prec n*s≤r) : False := by
  apply fixed a S Z V l m d
  constructor
  · linarith only [small,q0,Nat.mul_le_mul_left (4*prec n) p1,Nat.mul_le_mul_left (4*prec n) q0]
  linarith only [small,p0,Nat.mul_le_mul_left (4*prec n) q1,Nat.mul_le_mul_left (4*prec n) p0]
#print axioms monotone
#print axioms fixed
#print axioms window
end
end StripPoolOne
