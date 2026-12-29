-- Lean 4.30.0-rc2. Strip a common ternary exponent after rescaling two real pre-landing states.
import StripPoolOne
namespace StripPoolScale
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
noncomputable section
variable {n K x y z v t u r s p q : ℕ}
open StripPoolInverse
variable {l m : ℕ}
theorem scale (k : 0<K) (a : High (4*K) x t)
    (h : 4*K*(2^l*x)≤(4*K+1)*(2^m*y)) :
    K*(3^odds y u*2^(t+l)*run x t) ≤
      (K+1)*(3^odds x t*2^(u+m)*run y u) := by
  have L := loss (by omega : 1≤4*K) a
  have e := OddCharge.ordered y u
  unfold OddCharge.base OddCharge.top at e
  rw [pow_add,pow_add]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<16*K)
  linarith only [Nat.mul_le_mul_left (4*K*2^l*3^odds y u) L,
    Nat.mul_le_mul_left ((4*K+1)*3^odds x t*3^odds y u) h,
    Nat.mul_le_mul_left ((4*K+1)^2*2^m*3^odds x t) e,
    Nat.mul_le_mul_right (3^odds x t*2^m*2^u*run y u) (by omega : 1≤8*K)]

theorem compare (a : 2^128≤n) (Z : z∈shell n) (V : v∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (b : t≤M n) (c : u≤M n) (h : Close (4*prec n) (2^l*x) (2^m*y)) :
    Close (prec n) (3^odds y u*2^(t+l)*z) (3^odds x t*2^(u+m)*v) := by
  have k : 0<prec n := Nat.two_pow_pos _
  have r := scale (u:=u) k (StripPoolMotion.whole (p:=0) a Z L b (Nat.zero_le _)) h.1
  have s := scale (u:=t) k (StripPoolMotion.whole (p:=0) a V R c (Nat.zero_le _)) h.2
  simp only [Nat.add_zero,L.1,R.1] at r s
  exact ⟨r,s⟩

theorem cancel {d : ℕ} (p : 0<d) (h : Close K (d*x) (d*y)) : Close K x y := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ p
    rw [mul_left_comm d,mul_left_comm d (K+1)]
    exact h.1
  apply Nat.le_of_mul_le_mul_left _ p
  rw [mul_left_comm d,mul_left_comm d (K+1)]
  exact h.2

theorem half (k : 4≤K) (N : ℕ) (X : N<2*x) (Y : y≤N)
    (col : 4*x≤3*N ↔ 4*y≤3*N) (a : K*(2^l*x)≤(K+1)*(2^m*y)) : l≤m := by
  by_contra! e
  have f : 2^m*2≤2^l := Nat.pow_le_pow_right (by decide : 0<2) e
  have z : K*(2*x)≤(K+1)*y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
    linarith only [a,Nat.mul_le_mul_right (K*x) f]
  have h : 8*x≤5*y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<K by omega)
    linarith only [z,Nat.mul_le_mul_right y k]
  by_cases u : 4*x≤3*N
  · have := col.mp u
    omega
  omega

theorem fixedOdds (a : 2^128≤n) (S : Strong n z v) (Z : z∈shell n) (V : v∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (b : t≤M n) (c : u≤M n) (eq : odds x t=odds y u)
    (col : 4*z≤3*2^height n ↔ 4*v≤3*2^height n) :
    ¬Close (4*prec n) (2^l*x) (2^m*y) := by
  intro h
  have e := compare a Z V L R b c h
  rw [eq,mul_assoc,mul_assoc] at e
  have g := cancel (by positivity) e
  have k : 4≤prec n := by
    have := (StripPoolRates.room a).1
    unfold prec StripPreSpan.g
    exact Nat.pow_le_pow_right (n:=2) (show 0<2 by decide) (show 2≤_ by omega)
  have d : 2^height n=2^(height n-1)*2 := by
    have := (StripPoolRates.room a).1
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤height n)]
  have X := mem_Ioc.mp Z
  have Y := mem_Ioc.mp V
  have H := half k (2^height n) (by omega : 2^height n<2*z) Y.2 col g.1
  have G := half k (2^height n) (by omega : 2^height n<2*v) X.2 col.symm g.2
  rw [H.antisymm G] at g
  exact S.2 ⟨0,Nat.zero_le _,0,Nat.zero_le _,fun j w => by omega,fun j w => by omega,
    cancel (Nat.two_pow_pos _) g⟩
#print axioms scale
#print axioms compare
#print axioms fixedOdds
end
end StripPoolScale
