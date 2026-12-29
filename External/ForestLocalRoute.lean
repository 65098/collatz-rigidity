-- Adapted from GuardLinkMean.averageOn. Each local neighborhood uses its own route gain.
import GuardLinkMean
import IslandPortRatioBand
namespace ForestLocalRoute
open GuardLinkMean IslandPortRatioHalve
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost GuardLinkTwinKeys
open GuardLinkBinCost IslandPortRatioLevels Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}

theorem route {B : Finset ℕ} (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L B z v (D v)) {G : ℕ → ℕ}
    (f0 : ℕ → ℕ → ℕ) (fc : ∀ v∈R, GuardLinkPacked.cluster n (F.h k) (f0 v))
    (path : ∀ w∈R, Route D (nearby F r k D R w) (F.h k) (F.h r) (G w)) :
    R.card^2*(N n-1) ≤ (used R D).card * ∑ v∈R, (2*price F r k D R (2^(F.h r-F.h k)/2^(G v)) f0 v-1) := by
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
  let f := fun v => price F r k D R (2^(F.h r-F.h k)/2^(G v)) f0 v
  have t := ForestIncidence.bound R (used R D) A f s
  have u : (∑ v∈R,(A v).card)^2 ≤ (used R D).card * (∑ v∈R,(A v).card*(2*f v-1)) := by
    apply t
    intro y _ W m p e
    have g := fun v q => h v (m q)
    have own (v) (q : v∈W) : ∃ i∈(D v).S, low (D v) i=y := by
      obtain ⟨i,r,z⟩ := mem_image.mp (sub v (m q) (e v q))
      exact ⟨i,(mem_erase.mp r).2,z⟩
    obtain ⟨w,q,t,c⟩ := GuardLinkPacked.pack a l d g own p
    choose! i hr using own
    have subW : W⊆nearby F r k D R w :=
      fun v u => mem_filter.mpr ⟨m u,t v u⟩
    exact ⟨w,q,le_min (card_le_card subW) (le_min (c _ (fc w (m q)))
      ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
        (IslandPortRatioPairPack.bound a l g hr subW (path w (m q)))))⟩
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

end
open Lean in
run_cmd do
  let n := `ForestLocalRoute.route
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestCoreSync.matching, `ForestIncidence.bound, `GuardLinkPacked.pack, `IslandPortRatioPairPack.bound] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestLocalRoute
