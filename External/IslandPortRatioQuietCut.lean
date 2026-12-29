-- Lean 4.30.0-rc2. The exact common cuts are precisely the unsplit initial blocks.
import IslandPortRatioQuietRankGame
namespace IslandPortRatioQuietCut
open ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpBox GuardLinkPoolPhase GuardLinkJumpNetwork GuardLinkQuietOrder
open GuardLinkJumpExtreme Finset Classical IslandPortRatioQuietRank IslandPortRatioQuietRange
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W S : Finset ℕ}
  {x y m q : ℕ} {i : Arm n}
def Initial (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (W S : Finset ℕ) (m : ℕ) (i : Arm n) :=
  ∀ x∈S,∀ y∈W,y∉S → less f r m i x y
theorem stable (p : ∀ j∈E,real (F f j)) (g : ∀ j∈W,RowsAt f j E (r j))
    (M : m∈E) (s : S⊆W) (u : Initial f r W S m i) :
    (∀ q∈E,Initial f r W S q i) ↔
    ∀ x y,Reach f r E W i i x y → (x∈S ↔ y∈S) := by
  constructor
  · intro a x y h
    induction h with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
    | rel x y e =>
      obtain ⟨X,Y,⟨b,B,c,C,t⟩,_⟩ := e
      have z := (ForestQuietTransfer.iffOrder p (g x X) (g y Y) B C i.1 i.2).mpr
      constructor
      · intro A
        by_contra N
        exact z ⟨fun _ => a c C x A y Y N,fun _ => a b B x A y Y N⟩ t
      intro A
      by_contra N
      exact z ⟨fun w => (lt_asymm w (a b B y A x X N)).elim,
        fun w => (lt_asymm w (a c C y A x X N)).elim⟩ t
  intro h q Q x X y Y N
  have d : ¬jumps f r x y m q i.1 i.2 := by
    intro w
    have t : active f r E i x y := ⟨m,M,q,Q,w⟩
    exact N ((h x y (.rel _ _ ⟨s X,Y,t,t⟩)).mp X)
  exact ((ForestQuietTransfer.iffOrder p (g x (s X)) (g y Y) M Q i.1 i.2).mp d).mp (u x X y Y N)
theorem initialRank (s : S⊆W) (u : Initial f r W S m i) (X : x∈W) :
    x∈S ↔ rankAt f r W m i x<S.card := by
  constructor
  · intro e
    apply card_lt_card
    refine ⟨fun y Y => ?_,fun h => ?_⟩
    · obtain ⟨w,l⟩ := mem_filter.mp Y
      by_contra N
      exact lt_asymm l (u _ e _ w N)
    exact lt_irrefl _ (mem_filter.mp (h e)).2
  intro l
  by_contra N
  exact l.not_ge (card_le_card (show S ⊆ prior f r W m i x from
    fun _ e => mem_filter.mpr ⟨s e,u _ e x X N⟩))
#print axioms stable
#print axioms initialRank
end
end IslandPortRatioQuietCut
