-- Lean 4.30.0-rc2. Rank cut transport for any number of tables.
import IslandPortRatioQuietCut
namespace IslandPortRatioQuietExact
open ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpBox GuardLinkPoolPhase GuardLinkJumpNetwork GuardLinkQuietOrder
open GuardLinkJumpExtreme Finset Classical IslandPortRatioQuietRank IslandPortRatioQuietRange
open IslandPortRatioQuietCut
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
  {x y m q : ℕ} {i : Arm n}
def cutset (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (W : Finset ℕ) (m : ℕ) (i : Arm n) (k : ℕ) :=
  W.filter fun x => rankAt f r W m i x<k
theorem init (a : 2^128≤n) (p : ∀ j∈E,real (F f j)) (g : ∀ j∈W,RowsAt f j E (r j))
    (M : m∈E) (i : Arm n) (k : ℕ) : Initial f r W (cutset f r W m i k) m i := by
  intro x X y Y N
  obtain ⟨u,v⟩ := mem_filter.mp X
  have ne : x≠y := by rintro rfl;exact N (mem_filter.mpr ⟨u,v⟩)
  rcases lt_or_gt_of_ne (ForestQuietReverse.strict a (p m M) M (g x u) (g y Y) ne i.1 i.2) with l|l
  · exact l
  have sub : prior f r W m i y ⊆ prior f r W m i x := by
    intro z t
    obtain ⟨o,w⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨o,lt_trans w l⟩
  exact (N (mem_filter.mpr ⟨Y,lt_of_le_of_lt (card_le_card sub) v⟩)).elim
theorem exactCut (a : 2^128≤n) (p : ∀ j∈E,real (F f j)) (g : ∀ j∈W,RowsAt f j E (r j))
    (M : m∈E) (i : Arm n) (k : ℕ) :
    let S := cutset f r W m i k
    (∀ q∈E,cutset f r W q i k=S) ↔
    ∀ x y,Reach f r E W i i x y → (x∈S ↔ y∈S) := by
  intro S
  have s : S⊆W := filter_subset ..
  have I := init a p g M i k
  rw [←stable p g M s I]
  constructor
  · intro H q Q
    rw [←H q Q]
    exact init a p g Q i k
  intro H q Q
  have same (z) (Z : z∈W) : z∈S ↔ rankAt f r W q i z<S.card := initialRank s (H q Q) Z
  by_cases l : S.card<k
  · have w : S=W := by
      apply Subset.antisymm s
      intro z Z
      by_contra N
      let V := W \ S
      obtain ⟨x,X,b⟩ := exists_min_image V (rankAt f r W m i) ⟨z,mem_sdiff.mpr ⟨Z,N⟩⟩
      have t : prior f r W m i x ⊆ S := by
        intro y Y
        obtain ⟨u,v⟩ := mem_filter.mp Y
        by_contra d
        apply (b y (mem_sdiff.mpr ⟨u,d⟩)).not_gt
        apply card_lt_card
        refine ⟨fun j h => mem_filter.mpr ⟨(mem_filter.mp h).1,lt_trans (mem_filter.mp h).2 v⟩,
          fun h => lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨u,v⟩))).2⟩
      exact (mem_sdiff.mp X).2 (mem_filter.mpr ⟨(mem_sdiff.mp X).1,lt_of_le_of_lt (card_le_card t) l⟩)
    apply Subset.antisymm ((filter_subset ..).trans w.symm.subset)
    exact fun z Z => mem_filter.mpr ⟨s Z,lt_trans ((same z (s Z)).mp Z) l⟩
  have b : S.card≤k := by
    have t : S.image (rankAt f r W m i) ⊆ range k := image_subset_iff.mpr fun _ X =>
      mem_range.mpr (mem_filter.mp X).2
    have J : Set.InjOn (rankAt f r W m i) S := fun _ u _ v => inj a p g M i (s u) (s v)
    simpa only [card_image_of_injOn J,card_range] using card_le_card t
  ext z
  by_cases Z : z∈W
  · have h := same z Z
    rw [Nat.le_antisymm b (le_of_not_gt l)] at h
    exact ⟨fun w => h.mpr (mem_filter.mp w).2, fun w => mem_filter.mpr ⟨Z,h.mp w⟩⟩
  exact iff_of_false (fun h => Z (mem_filter.mp h).1) (fun h => Z (s h))
#print axioms exactCut
end
end IslandPortRatioQuietExact
