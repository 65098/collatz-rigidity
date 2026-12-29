-- Lean 4.30.0-rc2. A uniform conclusion for every actual shared landing and every chosen pivot.
import IslandPortRatioAbsoluteCloud
namespace IslandPortRatioAbsoluteJoint
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPoolDynamic StripPoolVisit FloorVisits CrossScale Clock24 Finset Classical
open IslandPortRatioAbsoluteWindow ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardDualSlope IslandPortRatioPoolWord IslandPortRatioFineJoint IslandPortRatioAbsoluteHit
open IslandPortRatioAbsoluteCloud IslandPortRatioAbsoluteLayers IslandPortRatioAbsoluteApart
noncomputable section
variable {n k x y z v q : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
theorem joint (a : 2^128≤n) (p : ∀ j∈E, real (F f j))
    (g : ∀ x∈W,RowsAt f x E (r x)) (c : Complex f E W k)
    (X : x∈W) (m : Realized f r E x z) :
    Narrow n (cloud n z) ∧
    (∀ q≤levels n,∃ u,u∈win n z q ∧ 3^q*u∈cloud n z) ∧
    ∀ y∈W,x≠y → ∀ v,Realized f r E y v →
      ∀ s∈cloud n z,∀ t∈cloud n v,¬Close (4*prec n) s t := by
  have s := shellOf a p g X m
  refine ⟨IslandPortRatioAbsoluteCloud.narrow a s,?_,?_⟩
  · intro q Q
    obtain ⟨i,I,l,b,rfl⟩ := m
    obtain ⟨u,U⟩ := IslandPortRatioAbsoluteLayers.all a
      (info (p i I) ((g x X).1 i I).1 l).1 l b Q
    exact ⟨u,U,IslandPortRatioAbsoluteCloud.mem U⟩
  intro y Y ne v j h H t T
  apply IslandPortRatioAbsoluteCloud.separate a s (shellOf a p g Y j) _ H T
  obtain ⟨i,I,r0,b0,rfl⟩ := m
  obtain ⟨a,A,k,r1,rfl⟩ := j
  have u := (g x X).1 i I
  have d0 := (g y Y).1 a A
  exact (c x X y Y ne i I a A _ u.1 _ d0.1 u.2.1 d0.2.1 r0 b0).1 k r1
#print axioms joint
end
end IslandPortRatioAbsoluteJoint
