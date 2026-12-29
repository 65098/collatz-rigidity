-- Lean 4.30.0-rc2. One label (word, odd count) per wide window at common clock.
import IslandPortRatioAbsoluteStripe
namespace IslandPortRatioAbsoluteSlots
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPoolDynamic StripPoolVisit FloorVisits CrossScale Clock24 Finset Classical
open IslandPortRatioAbsoluteWindow ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardDualSlope IslandPortRatioPoolWord IslandPortRatioFineJoint IslandPortRatioAbsoluteHit
open IslandPortRatioAbsoluteCloud IslandPortRatioAbsoluteLayers IslandPortRatioAbsoluteApart
open GuardLinkTopPair
noncomputable section
variable {n k x y z v q w : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
open IslandPortRatioAbsoluteStripe
theorem samples {D : Data n} (a : 2^128≤n) (o : Ok D) (j : Fin (n+1)) (b : Bool)
    (s : q<levels n) : ∃ u∈win n (out D j b) q, ¬3 ∣ u := by
  obtain ⟨⟨u,v⟩,g,l,r,h,t,_⟩ := o.2 j
  obtain ⟨p,d⟩ := ForestQuietClock.long a o j
  cases b
  · have e := (enough a u (mem_filter.mp (mem_filter.mp g).1).2 p).resolve_right v.not_gt
    exact unitTail l (by unfold M;omega) (s.trans_le e)
  have e := (enough a u (mem_filter.mp g).2 d).resolve_right v.not_gt
  exact unitTail r (by unfold M;omega) (s.trans_le e)
theorem mass {D : Data n} (a : 2^128≤n) (o : Ok D) (j : Fin (n+1)) (b : Bool) :
    levels n ≤ (cloud n (out D j b)).card := by
  choose! u h e using fun q (s : q∈range (levels n)) => samples a o j b (mem_range.mp s)
  let F := fun i => 3^i*u i
  have r : Set.InjOn F ↑(range (levels n)) := by
    intro i I k K eq
    rcases lt_trichotomy i k with c|c|c
    · exact (distinct c (e i I) eq).elim
    · exact c
    exact (distinct c (e k K) eq.symm).elim
  calc
    _ = ((range (levels n)).image F).card := by rw [card_image_of_injOn r,card_range]
    _ ≤ _ := card_le_card (by
      intro i I
      obtain ⟨q,Q,rfl⟩ := mem_image.mp I
      exact IslandPortRatioAbsoluteCloud.mem (h q Q))
theorem price (a : 2^128≤n) (p : ∀ j∈E, real (F f j))
    (g : ∀ x∈W,RowsAt f x E (r x)) (c : Complex f E W k)
    (b : E.Nonempty) (U : Finset (Finset ℕ)) (h : ∀ D∈U, GuardLinkTopWindow.wide n D)
    (cov : ∀ x∈W,∀ q≤levels n,∀ s,covers f r E x q s → ∃ D∈U,s∈D) :
    W.card*(levels n+1) ≤ U.card := by
  obtain ⟨i,I⟩ := b
  let S := W ×ˢ range (levels n+1)
  have hit (v : ℕ × ℕ) (V : v∈S) : ∃ D∈U,∃ s∈D,covers f r E v.1 v.2 s := by
    obtain ⟨X,Q⟩ := mem_product.mp V
    have t := Nat.le_of_lt_succ (mem_range.mp Q)
    obtain ⟨u,H⟩ := IslandPortRatioAbsoluteLayers.all a
      (info (p i I) ((g v.1 X).1 i I).1 0).1 0 false t
    have m : covers f r E v.1 v.2 u := ⟨_,⟨i,I,0,false,rfl⟩,H⟩
    obtain ⟨D,d,w⟩ := cov _ X _ t _ m
    exact ⟨D,d,u,w,m⟩
  choose! D d s u m using hit
  have l : S.card≤U.card := by
    apply card_le_card_of_injOn D d
    intro v V w H eq
    have j := u v V
    rw [eq] at j
    exact Prod.ext_iff.mpr (label a p g c (mem_product.mp V).1 (mem_product.mp H).1
      (m v V) (m w H) (h _ (d w H) _ j _ (u w H)))
  simpa [S] using l
#print axioms mass
#print axioms price
end
end IslandPortRatioAbsoluteSlots
