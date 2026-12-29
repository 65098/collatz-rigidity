-- Lean 4.30.0-rc2. Canonical windows are pointwise separated without preselection of edge centres.
import IslandPortRatioAbsoluteWindow
namespace IslandPortRatioAbsoluteApart
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPoolDynamic StripPoolVisit FloorVisits CrossScale Clock24 Finset Classical
open IslandPortRatioAbsoluteWindow ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardDualSlope IslandPortRatioPoolWord IslandPortRatioFineJoint IslandPortRatioAbsoluteHit
noncomputable section
variable {n k x y z v q : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
theorem separate (a : 2^128≤n) (Z : z∈shell n) (V : v∈shell n)
    (d : Strong n z v) (X : x∈win n z q) (Y : y∈win n v q) :
    ¬Close (4*prec n) x y := by
  obtain ⟨s,t,L,b,e,rfl⟩ := (mem_filter.mp X).2
  obtain ⟨w,u,R,c,l,rfl⟩ := (mem_filter.mp Y).2
  intro h
  have g := StripPoolScale.compare a Z V L R b c h
  rw [e,l,Nat.add_sub_of_le b,Nat.add_sub_of_le c] at g
  exact d.2 ⟨0,Nat.zero_le _,0,Nat.zero_le _,fun j w => by omega,fun j w => by omega,
    StripPoolScale.cancel (by positivity) g⟩
theorem shellOf (a : 2^128≤n) (p : ∀ j∈E, real (F f j))
    (g : ∀ x∈W,RowsAt f x E (r x)) (X : x∈W) (m : Realized f r E x z) : z∈shell n := by
  obtain ⟨i,I,l,b,rfl⟩ := m
  have P := p i I
  have Q := P.1.2.2.2.2.2.2.2.1 (F f i).v P.2.2
  exact (ForestPoolAvoid.far a Q P.2.1 (mem_erase.mp ((g x X).1 i I).1).2 l b).1
def covers (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E : Finset ℕ) (x q u : ℕ) :=
  ∃ z,Realized f r E x z ∧ u∈win n z q
theorem one (a : 2^128≤n) (p : ∀ j∈E, real (F f j))
    (g : ∀ x∈W,RowsAt f x E (r x)) (c : Complex f E W k)
    (X : x∈W) (Y : y∈W) {s t : ℕ} (h : covers f r E x q s) (d : covers f r E y q t)
    (l : Close (4*prec n) s t) : x=y := by
  by_contra ne
  obtain ⟨z,m,b⟩ := h
  obtain ⟨v,j,w⟩ := d
  apply separate a (shellOf a p g X m) (shellOf a p g Y j) _ b w l
  obtain ⟨i,I,r0,b0,rfl⟩ := m
  obtain ⟨a,A,k,r1,rfl⟩ := j
  have u := (g x X).1 i I
  have d0 := (g y Y).1 a A
  exact (c x X y Y ne i I a A _ u.1 _ d0.1 u.2.1 d0.2.1 r0 b0).1 k r1
#print axioms one
end
end IslandPortRatioAbsoluteApart
