-- Lean 4.30.0-rc2. Common endpoint: every allowed suffix folds to one signed exponent.
import IslandPortRatioAbsoluteCeiling
import ForestOrbitPack
namespace IslandPortRatioShieldFold
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPoolDynamic StripPoolVisit FloorVisits CrossScale Clock24 Finset Classical
open IslandPortRatioAbsoluteWindow IslandPortRatioAbsoluteCloud StripPoolPhase
noncomputable section
variable {n z x y t u p q l m s v i j : ℕ}
abbrev K := GuardLinkTopWindow.K
def Slot (n z s i j : ℕ) :=
  ∃ x t p l : ℕ, Landing (2^height n) x z t ∧ t≤M n ∧ p≤depth n ∧
    s=3^p*(2^l*x) ∧ i=p+(M n-odds x t) ∧ j=t+l
theorem bound (h : Slot n z s i j) : i≤depth n+M n := by
  obtain ⟨x,t,p,l,L,b,r,_,e,_⟩ := h
  omega
theorem scale {a b c d : ℕ} (h : Close d a b) : Close d (c*a) (c*b) := by
  constructor
  · rw [mul_left_comm,mul_left_comm (d+1)]
    exact Nat.mul_le_mul_left c h.1
  rw [mul_left_comm,mul_left_comm (d+1)]
  exact Nat.mul_le_mul_left c h.2
theorem fold (a : 2^128≤n) (Z : z∈shell n)
    (h : Slot n z s i l) (g : Slot n z v i m) : Close (K n) (2^m*s) (2^l*v) := by
  have rep {s i l} (H : Slot n z s i l) :
      ∃ y∈cloud n z, 3^i*(2^l*y)=(3^M n*2^M n)*s := by
    obtain ⟨x,t,p,b,L,r,w,rfl,rfl,rfl⟩ := H
    have o := (ForestGateFiber.oddCount x t).trans r
    refine ⟨_,IslandPortRatioAbsoluteCloud.mem (here L r rfl),?_⟩
    rw [pow_add,pow_add]
    conv => rhs;arg 1;arg 1;rw [←Nat.sub_add_cancel o,pow_add]
    conv => rhs;arg 1;arg 2;rw [←Nat.sub_add_cancel r,pow_add]
    ring
  obtain ⟨x,X,e⟩ := rep h
  obtain ⟨y,Y,f⟩ := rep g
  have d := IslandPortRatioAbsoluteCloud.narrow a Z x X y Y
  have b := (GuardLinkTopWindow.scales a).2.1
  rw [←b] at d
  have c : Close (K n) x y := by
    obtain ⟨u,w⟩ := d
    change 256*K n*x≤(256*K n+1)*y at u
    change 256*K n*y≤(256*K n+1)*x at w
    constructor <;> unfold K at * <;> nlinarith only [u,w,Nat.zero_le x,Nat.zero_le y]
  have k := scale (c:=3^i*2^l*2^m) c
  rw [show 3^i*2^l*2^m*x=(3^M n*2^M n)*(2^m*s) by rw [mul_left_comm (3^M n*2^M n),←e];ring,
      show 3^i*2^l*2^m*y=(3^M n*2^M n)*(2^l*v) by rw [mul_left_comm (3^M n*2^M n),←f];ring] at k
  exact StripPoolScale.cancel (by positivity) k
#print axioms fold
end
end IslandPortRatioShieldFold
