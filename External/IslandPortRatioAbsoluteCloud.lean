-- Lean 4.30.0-rc2. All odd levels simultaneously after applying their separate factors of 3.
import IslandPortRatioAbsoluteLayers
namespace IslandPortRatioAbsoluteCloud
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPoolDynamic StripPoolVisit FloorVisits CrossScale Clock24 Finset Classical
open IslandPortRatioAbsoluteWindow StripPoolSample
noncomputable section
variable {n x y z v q t : ℕ}
def cloud (n z : ℕ) :=
  (range (M n+1)).biUnion fun q => (win n z q).image fun x => 3^q*x
theorem mem (X : x∈win n z q) : 3^q*x∈cloud n z := by
  have h : q≤M n := by
    obtain ⟨s,j,_,m,e,_⟩ := (mem_filter.mp X).2
    exact e ▸ (ForestGateFiber.oddCount s j).trans m
  exact mem_biUnion.mpr ⟨q,mem_range.mpr (by omega),mem_image_of_mem _ X⟩
theorem enclosure (a : 2^128≤n) (Z : z∈shell n) (X : x∈cloud n z) :
    x≤2^(M n)*z ∧ 4*prec n*(2^(M n)*z)≤(4*prec n+1)*x ∧
      2^(M n)*z≤x+2^(M n)*M n := by
  obtain ⟨q,Q,X⟩ := mem_biUnion.mp X
  obtain ⟨s,S,rfl⟩ := mem_image.mp X
  obtain ⟨y,t,L,b,e,rfl⟩ := (mem_filter.mp S).2
  have h := StripPoolMotion.whole (p:=0) a Z L b (Nat.zero_le _)
  rw [Nat.add_zero] at h
  have p : 0<prec n := Nat.two_pow_pos _
  have r := loss (by omega : 1≤4*prec n) h
  rw [L.1,e] at r
  obtain ⟨u,v⟩ := GuardPackSpace.line L e
  rw [show (2:ℕ)^M n=2^(M n-t)*2^t by rw [←pow_add,Nat.sub_add_cancel b]]
  have j := Nat.le_of_lt_succ (mem_range.mp Q)
  constructor
  · linarith only [Nat.mul_le_mul_left (2^(M n-t)) u]
  constructor
  · linarith only [Nat.mul_le_mul_left (2^(M n-t)) r]
  linarith only [Nat.mul_le_mul_left (2^(M n-t)) v,Nat.mul_le_mul_left (2^(M n-t)*2^t) j]
theorem narrow (a : 2^128≤n) (Z : z∈shell n) : Narrow n (cloud n z) := by
  intro x X y Y
  have h := enclosure a Z X
  have g := enclosure a Z Y
  exact ⟨(Nat.mul_le_mul_left _ h.1).trans g.2.1,(Nat.mul_le_mul_left _ g.1).trans h.2.1⟩
theorem back {K x y u v : ℕ} (p : 0<K)
    (l : 4*K*u≤(4*K+1)*x) (m : y≤v) (c : 4*K*x≤(4*K+1)*y) :
    K*u≤(K+1)*v := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<16*K)
  linarith only [Nat.mul_le_mul_left (4*K) l,Nat.mul_le_mul_left (4*K+1) c,
    Nat.mul_le_mul_left ((4*K+1)^2) m,Nat.mul_le_mul_right v (by omega : 1≤8*K)]
theorem separate (a : 2^128≤n) (Z : z∈shell n) (V : v∈shell n)
    (d : Strong n z v) (X : x∈cloud n z) (Y : y∈cloud n v) :
    ¬Close (4*prec n) x y := by
  intro c
  have h := enclosure a Z X
  have g := enclosure a V Y
  have p : 0<prec n := Nat.two_pow_pos _
  have l : Close (prec n) (2^(M n)*z) (2^(M n)*v) :=
    ⟨back p h.2.1 g.1 c.1,back p g.2.1 h.1 c.2⟩
  exact d.2 ⟨0,Nat.zero_le _,0,Nat.zero_le _,fun j w => by omega,fun j w => by omega,
    StripPoolScale.cancel (Nat.two_pow_pos _) l⟩
#print axioms narrow
#print axioms separate
end
end IslandPortRatioAbsoluteCloud
