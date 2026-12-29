-- Lean 4.30.0-rc2. Binning adapted from ForestJointCapacity.
import IslandPortRatioJumpRadius
import IslandPortRatioPoolSplit
open IslandPortRatioPoolMatch ForestPoolPairs IslandPortRatioPoolSplit IslandPortRatioAnnulus IslandPortRatioRelay
open IslandPortRatioPalette IslandPortRatioAnchorSelect GuardLinkFan StripTriStamp
namespace IslandPortRatioJumpPack
open ForestGateFamily ForestJointSafe StripPoolSample StripPoolBlind GuardDualSlope
open IslandPortRatioPoolWord IslandPortRatioFineJoint IslandPortRatioFinePack
open StripPreSpan StripFuzzySpan Finset Classical
noncomputable section
variable {n k d : ℕ} {f : ℕ → Sample n} {E Z T : Finset ℕ}

open IslandPortRatioJumpRadius IslandPortRatioJumpDiv GuardLinkJumpSafe GuardLinkPoolPhase
theorem pack {i : ℕ} (e : i∈E) (p : real (F f i))
    (c : Complex f E T k) (r : ℕ → ℕ)
    (s : ∀ x∈T,r x∈rows (F f i) ∧ word (atRow (F f i) (r x))=x)
    (j : Col n) (b : Bool) {M : ℕ} (pos : 0<M)
    (all : ∀ x∈T,∀ y∈T,x≠y →
      ∃ l z : Col n, M≤price (F f i) j l z b ∧
      align (slot (F f i) (r x) (r y) j b) (slot (F f i) (r x) (r y) l b) ∧
      align (slot (F f i) (r x) (r y) j b) (slot (F f i) (r x) (r y) z b)) :
    T.card ≤ 2^(height n-k)/M+1 := by
  let v := fun x => out (atRow (F f i) (r x)) j b
  have dist (x) (hx : x∈T) (y) (hy : y∈T) (ne : x≠y) :
      ¬Around (v x) (v y) (M-1) ∧ v x≤v y+2^(height n-k) := by
    obtain ⟨l,z,H,h,q⟩ := all x hx y hy ne
    have m := multiple p (s x hx).1 (s y hy).1 h q
    have A := c x hx y hy ne i e i e _ (s x hx).1 _ (s y hy).1 (s x hx).2 (s y hy).2 j b
    refine ⟨?_,A.2⟩
    have w : ¬Around (v x) (v y) (tol n-1) := (A.1 j b).1
    change (price (F f i) j l z b:ℤ) ∣ (v x:ℤ)-v y at m
    unfold Around at *
    have L : (price (F f i) j l z b:ℤ) ≤ |(v x:ℤ)-v y| :=
      Int.le_of_dvd (abs_pos.mpr (by omega)) (by
        rcases abs_choice ((v x:ℤ)-v y) with g|g <;> rw [g] <;> first | exact m | exact dvd_neg.mpr m)
    rw [le_abs] at L
    omega
  by_cases e : T.Nonempty
  · obtain ⟨y,hy,minimal⟩ := exists_min_image T v e
    let bin := fun x => (v x-v y)/M
    have inj : Set.InjOn bin T := by
      intro x hx z hz eq
      by_contra ne
      apply (dist x hx z hz ne).1
      have left := Nat.mod_add_div (v x-v y) M
      have right := Nat.mod_add_div (v z-v y) M
      change (v x-v y)/M=(v z-v y)/M at eq
      rw [eq] at left
      have := Nat.mod_lt (v x-v y) pos
      have := Nat.mod_lt (v z-v y) pos
      have := minimal x hx
      have := minimal z hz
      unfold Around;omega
    have sub : T.image bin ⊆ range (2^(height n-k)/M+1) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.div_le_div_right
      by_cases m : x=y
      · simp [m]
      have := (dist x hx y hy m).2
      exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; assumption)
    simpa only [card_image_of_injOn inj,card_range] using card_le_card sub
  simp [not_nonempty_iff_eq_empty.mp e]

#print axioms pack
end
end IslandPortRatioJumpPack
