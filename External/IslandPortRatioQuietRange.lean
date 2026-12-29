-- Lean 4.30.0-rc2. A shared rank list across all tables pays only at the two ends.
import IslandPortRatioQuietRank
namespace IslandPortRatioQuietRange
open ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpBox GuardLinkPoolPhase GuardLinkJumpNetwork GuardLinkQuietOrder
open GuardLinkJumpExtreme Finset Classical IslandPortRatioQuietRank
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
  {x y m q : ℕ} {i : Arm n}
def rankAt (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (W : Finset ℕ) (m : ℕ) (i : Arm n) (x : ℕ) :=
  (prior f r W m i x).card
def band (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) (i : Arm n) (L H : ℕ) :=
  W.filter fun x => ∃ q∈E,L≤rankAt f r W q i x ∧ rankAt f r W q i x<H
theorem inj (a : 2^128≤n) (p : ∀ j∈E,real (F f j)) (g : ∀ j∈W,RowsAt f j E (r j))
    (M : m∈E) (i : Arm n) : Set.InjOn (rankAt f r W m i) W := by
  have step {x y} (X : x∈W) (l : less f r m i x y) :
      rankAt f r W m i x<rankAt f r W m i y := by
    apply card_lt_card
    refine ⟨fun z t => ?_,fun h => ?_⟩
    · obtain ⟨q,v⟩ := mem_filter.mp t
      exact mem_filter.mpr ⟨q,lt_trans v l⟩
    have e := h (show x∈prior f r W m i y from mem_filter.mpr ⟨X,l⟩)
    exact lt_irrefl _ (mem_filter.mp e).2
  intro x X y Y e
  by_contra ne
  rcases lt_or_gt_of_ne (ForestQuietReverse.strict a (p m M) M (g x X) (g y Y) ne i.1 i.2) with l|l
  · exact (step X l).ne e
  exact (step Y l).ne e.symm
theorem ends (a : 2^128≤n) (p : ∀ j∈E,real (F f j)) (g : ∀ j∈W,RowsAt f j E (r j))
    (M : m∈E) (i : Arm n) (L H : ℕ) (e : (band f r E W i L H).Nonempty) :
    let T := band f r E W i L H
    ∃ x∈T,∃ y∈T,T.card+2≤H-L+(block f r E W i x).card+(block f r E W i y).card := by
  intro T
  let R := rankAt f r W m i
  obtain ⟨x,X,b⟩ := exists_min_image T R e
  obtain ⟨y,Y,c⟩ := exists_max_image T R e
  refine ⟨x,X,y,Y,?_⟩
  have sub : T.image R ⊆ Icc (R x) (R y) := by
    intro z t
    obtain ⟨j,v,rfl⟩ := mem_image.mp t
    exact mem_Icc.mpr ⟨b _ v,c _ v⟩
  have J : Set.InjOn R T := fun _ t _ u => inj a p g M i (mem_filter.mp t).1 (mem_filter.mp u).1
  have h := card_le_card sub
  rw [card_image_of_injOn J,Nat.card_Icc] at h
  have bound (z) (Z : z∈T) : L+1≤R z+(block f r E W i z).card ∧
      R z+2≤H+(block f r E W i z).card := by
    obtain ⟨w,q,Q,l,o⟩ := mem_filter.mp Z
    have A := window (f:=f) (r:=r) w m i E
    have B := window (f:=f) (r:=r) w q i E
    rw [common a p g w w M Q (.refl _)] at A
    unfold R rankAt at *
    omega
  have := bound x X
  have := bound y Y
  have := b _ Y
  omega
#print axioms ends
end
end IslandPortRatioQuietRange
