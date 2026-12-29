-- Lean 4.30.0-rc2. Actual Strong on translated integers at all reachable labels.
import GuardLinkFlowTranslate
import IslandPortRatioFinePack
namespace GuardLinkFlowStrong
open GuardLinkFlowTranslate
open GuardLinkFlowInside GuardLinkFlowPack
open GuardLinkFlowSpace
open GuardLinkFlowAvoid
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox GuardLinkQuietSpread
open ForestRatioActive Finset Classical StripTriStamp GuardLinkFlowCost
open IslandPortRatioPalette IslandPortRatioLotMask StripPoolAfter StripNearTest StripPreSpan StripPoolCharge
noncomputable section
variable {n : ℕ} {P : Pair n}
theorem control (a : 2^128≤n) (p : real P) (i : Arm n) (tags : Arm n → ℕ)
    (Z : Finset ℕ) (z : Z.card≤keep n) :
    ∃ Y : ℕ → Arm n → ℕ,
      (∀ t<keep n,∀ j,flow P i j → Y t j∈shell n ∧ Y t j%radix n=tags j%radix n ∧
        ∀ x∈Z,x∈shell n → Strong n x (Y t j)) ∧
      (∀ t u j q,flow P i j → flow P i q →
        modulus P j q*Y t q+modulus P q j*Y u j=modulus P q j*Y t j+modulus P j q*Y u q) ∧
      ∀ t<keep n,∀ u<keep n,∀ j q,flow P i j → flow P i q →
        (t≠u ∨ j≠q) → Strong n (Y t j) (Y u q) := by
  obtain ⟨Y,s,h,v,d⟩ := translated a p i tags
  let S := fun t => (labels P i).image (Y t)
  have count (t) : (S t).card≤(n+1)*2 :=
    card_image_le.trans (by simpa [Arm,IslandPortRatioRelay.Col] using card_le_univ (labels P i))
  have sh (t) (T : t<big n) (x) (X : x∈S t) : 2^(height n-1)≤x ∧ x<2^height n := by
    obtain ⟨j,J,rfl⟩ := mem_image.mp X
    exact ⟨(mem_Ioc.mp (s t T j J).1).1.le,(s t T j J).2.1⟩
  have inj0 (t) (T : t<big n) (u) (U : u<big n) (x) (X : x∈S t) (H : x∈S u) : t=u := by
    obtain ⟨j,J,rfl⟩ := mem_image.mp X
    obtain ⟨q,Q,e⟩ := mem_image.mp H
    exact d t T u U j J q Q e.symm
  obtain ⟨f,F,G⟩ := GuardLinkFlowThin.thin a z S count sh inj0
  have l (j) (J : flow P i j) : j∈labels P i := mem_filter.mpr ⟨mem_univ _,J⟩
  refine ⟨fun t => Y (f t),?_,fun _ _ j q J Q => h _ _ j q (l j J) (l q Q),?_⟩
  · intro t T j J
    have w := (F t T).2 _ (mem_image_of_mem _ (l j J))
    exact ⟨w.1,(s _ (F t T).1 j (l j J)).2.2,w.2⟩
  intro t T u U j q J Q e
  by_cases c : t=u
  · subst u
    exact v _ (F t T).1 _ (l j J) _ (l q Q) (e.resolve_left (by simp))
  exact G t T u U c _ (mem_image_of_mem _ (l j J)) _ (mem_image_of_mem _ (l q Q))
#print axioms control
end
end GuardLinkFlowStrong
