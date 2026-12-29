-- Lean 4.30.0-rc2, bridge ForestQuietInterval. A common external rank for each component.
import ForestQuietInterval
import IslandPortRatioQuietBlockGame
namespace IslandPortRatioQuietRank
open ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpBox GuardLinkPoolPhase GuardLinkJumpNetwork GuardLinkQuietOrder
open GuardLinkJumpExtreme Finset Classical
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
  {x y z m q : ℕ} {i : Arm n}
def block (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) (i : Arm n) (x : ℕ) :=
  W.filter fun y => Reach f r E W i i x y
def prior (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (W : Finset ℕ) (m : ℕ) (i : Arm n) (x : ℕ) :=
  W.filter fun y => less f r m i y x
def front (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) (m : ℕ) (i : Arm n) (x : ℕ) :=
  prior f r W m i x \ block f r E W i x
theorem common (a : 2^128≤n) (p : ∀ j∈E,real (F f j)) (g : ∀ j∈W,RowsAt f j E (r j))
    (X : x∈W) (Y : y∈W) (M : m∈E) (Q : q∈E) (h : Reach f r E W i i x y) :
    front f r E W m i x=front f r E W q i y := by
  have sub {x y m q} (X : x∈W) (Y : y∈W) (M : m∈E) (Q : q∈E)
      (h : Reach f r E W i i x y) : front f r E W m i x ⊆ front f r E W q i y := by
    intro z Z
    obtain ⟨u,v⟩ := mem_sdiff.mp Z
    obtain ⟨w,l⟩ := mem_filter.mp u
    have o : ¬Reach f r E W i i x z := fun d => v (mem_filter.mpr ⟨w,d⟩)
    have t := ForestQuietInterval.side a p g w M h o
    have b : ¬jumps f r y z m q i.1 i.2 := by
      intro e
      have B : active f r E i y z := ⟨m,M,q,Q,e⟩
      exact o (.trans _ _ _ h (.rel _ _ ⟨Y,w,B,B⟩))
    have k := (ForestQuietTransfer.iffOrder p (g y Y) (g z w) M Q i.1 i.2).mp b
    have ne : y≠z := by rintro rfl;exact o h
    have d := ForestQuietReverse.strict a (p q Q) Q (g y Y) (g z w) ne i.1 i.2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨w,?_⟩,fun j => o (.trans _ _ _ h (mem_filter.mp j).2)⟩
    unfold less at *
    omega
  exact Subset.antisymm (sub X Y M Q h) (sub Y X Q M (.symm _ _ h))
theorem window (X : x∈W) (m : ℕ) (i : Arm n) (E : Finset ℕ) :
    (front f r E W m i x).card≤(prior f r W m i x).card ∧
    (prior f r W m i x).card < (front f r E W m i x).card + (block f r E W i x).card := by
  have h := card_le_card_sdiff_add_card (s:=insert x (prior f r W m i x)) (t:=block f r E W i x)
  have b : x∈block f r E W i x := mem_filter.mpr ⟨X,.refl _⟩
  have d : x∉prior f r W m i x := by simp [prior,less]
  have e : insert x (prior f r W m i x) \ block f r E W i x=front f r E W m i x := by
    ext y
    by_cases q : y=x
    · subst y;simp [b,front]
    simp [front,q]
  rw [e,card_insert_of_notMem d] at h
  exact ⟨card_le_card sdiff_subset,h⟩
#print axioms common
#print axioms window
end
end IslandPortRatioQuietRank
