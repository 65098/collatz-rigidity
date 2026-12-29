-- Lean 4.30.0-rc2. One label (word, odd count) per wide window at common clock.
import IslandPortRatioAbsoluteSlots
namespace IslandPortRatioAbsoluteCeiling
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPoolDynamic StripPoolVisit FloorVisits CrossScale Clock24 Finset Classical
open IslandPortRatioAbsoluteWindow ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardDualSlope IslandPortRatioPoolWord IslandPortRatioFineJoint IslandPortRatioAbsoluteHit
open IslandPortRatioAbsoluteCloud IslandPortRatioAbsoluteLayers IslandPortRatioAbsoluteApart
open GuardLinkTopPair
noncomputable section
variable {n k x y z v q w : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
theorem ceiling (a : 2^128≤n) (p : ∀ j∈E, real (F f j))
    (g : ∀ x∈W,RowsAt f x E (r x)) (b : E.Nonempty) :
    ∃ U : Finset (Finset ℕ), U.card ≤ W.card*(levels n+1)*(2*(n+1)) ∧
    (∀ D∈U,Narrow n D) ∧
    ∀ x∈W,∀ q≤levels n,∀ s,covers f r E x q s → ∃ D∈U,s∈D := by
  obtain ⟨i,I⟩ := b
  let S := (W ×ˢ range (levels n+1)) ×ˢ (univ : Finset (Bool × Fin (n+1)))
  let D := fun v : (ℕ × ℕ) × Bool × Fin (n+1) =>
    win n (out (atRow (F f i) (r v.1.1 i)) v.2.2 v.2.1) v.1.2
  refine ⟨S.image D,card_image_le.trans (by simp [S]),?_,?_⟩
  · intro d h
    obtain ⟨⟨⟨x,q⟩,b,l⟩,u,rfl⟩ := mem_image.mp h
    have X : x∈W := (mem_product.mp (mem_product.mp u).1).1
    exact IslandPortRatioAbsoluteWindow.narrow a (shellOf a p g X ⟨i,I,l,b,rfl⟩) q
  intro x X q Q s h
  obtain ⟨z,⟨j,J,l,b,rfl⟩,m⟩ := h
  rw [←(g x X).2 i I j J l b] at m
  exact ⟨_,mem_image_of_mem D (show ((x,q),b,l)∈S by simp [S,X,Nat.lt_succ_of_le Q]),m⟩
#print axioms ceiling
end
end IslandPortRatioAbsoluteCeiling
