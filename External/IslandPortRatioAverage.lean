-- Lean 4.30.0-rc2. Adapted from ForestLocalRoute.route. Fractional covers per local neighborhood.
import GuardLinkMean
import IslandPortRatioLocal
namespace IslandPortRatioAverage
open IslandPortRatioLocal ForestPivotPacking
open GuardLinkMean IslandPortRatioHalve
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost GuardLinkTwinKeys
open GuardLinkBinCost IslandPortRatioLevels Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}

theorem route {B : Finset ℕ} (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L B z v (D v)) {b : ℕ → ℕ}
    (f0 : ℕ → ℕ → ℕ) (fc : ∀ v∈R, GuardLinkPacked.cluster n (F.h k) (f0 v))
    (path : ∀ w∈R, Cover D (F.h k) (F.h r) (peers F r k D R w) (b w)) :
    R.card^2*(N n-1) ≤ (used R D).card * ∑ v∈R, (2*price F r k D R (b v) f0 v-1) := by
  let T := fun v => ((D v).S.erase (D v).i).image (low (D v))
  have pick (v) (p : v∈R) : ∃ A⊆T v, A.card=N n-1 := by
    apply le_card_iff_exists_subset_card.mp
    have g := h v p
    have m := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 (D v).c (D v).c).2
    unfold T low
    rw [card_image_of_injOn (m.mono (coe_subset.mpr (erase_subset _ _))),card_erase_of_mem g.2.1]
    exact Nat.sub_le_sub_right g.1.1.1.2.2 _
  choose! A sub size using pick
  have s : ∀ v∈R, A v ⊆ used R D := fun v p x u => mem_biUnion.mpr ⟨v,p,sub v p u⟩
  let f := fun v => price F r k D R (b v) f0 v
  have t := ForestIncidence.bound R (used R D) A f s
  have u : (∑ v∈R,(A v).card)^2 ≤ (used R D).card * (∑ v∈R,(A v).card*(2*f v-1)) := by
    apply t
    intro y _ W m p e
    apply IslandPortRatioLocal.witness a l d h f0 fc path m p (y:=y)
    intro v q
    obtain ⟨i,r,z⟩ := mem_image.mp (sub v (m q) (e v q))
    exact mem_image.mpr ⟨i,(mem_erase.mp r).2,z⟩
  have e : ∑ v∈R,(A v).card=R.card*(N n-1) := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl size
  have m : ∑ v∈R,(A v).card*(2*f v-1) = (N n-1)*∑ v∈R,(2*f v-1) := by
    rw [mul_sum]
    exact sum_congr rfl fun v p => by rw [size v p]
  rw [e,m,mul_pow,pow_two (N n-1)] at u
  by_cases z0 : N n-1=0
  · simp [z0]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero z0)
  change (N n-1)*(R.card^2*(N n-1)) ≤ (N n-1)*((used R D).card*∑ v∈R,(2*f v-1))
  convert u using 1 <;> ring

theorem singleton {V T : Finset ℕ} {K H G : ℕ} (h : V⊆T) (s : Route D T K H G) :
    Cover D K H V (2^(H-K)/2^G) := by
  refine ⟨{0},fun _ => T,fun _ => G,1,by decide,?_,fun _ _ => s,by simp⟩
  intro v p
  simp [h p]

#print axioms route
#print axioms singleton
end
end IslandPortRatioAverage
