-- Lean 4.30.0-rc2. Restrict both ends, keeping the original book and its terminal witnesses.
import GuardMissBulk
namespace GuardMissInduced
open GuardMissEnergy GuardMissPair GuardTwinEnergy GuardMissBulk GuardBloomCost GuardSourceTower
open ForestMenuResidual ForestMenuEnergy ForestMenuLocal StripHarmonic Finset Classical
noncomputable section
variable {U P : Family} {H : ℕ} {V : Selection}
theorem mono (s : ∀ i, U i ⊆ P i) (i x : ℕ) :
    smaller U H V i x ≤ smaller P H V i x := by
  apply min_le_min
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold StripStopping.fee;positivity)
    intro j t
    obtain ⟨a,b⟩ := mem_sdiff.mp t
    obtain ⟨l,f,m⟩ := mem_filter.mp a
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨l,f,s _ m⟩,b⟩
  apply div_le_div_of_nonneg_right _ (by unfold StripStopping.fee;positivity)
  apply sum_le_sum
  intro j _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y t
  obtain ⟨p,q⟩ := mem_filter.mp t
  obtain ⟨l,e⟩ := mem_filter.mp p
  obtain ⟨a,b⟩ := mem_sdiff.mp q
  obtain ⟨d,f,m⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨s j l,e⟩,mem_sdiff.mpr ⟨mem_filter.mpr ⟨d,f,s _ m⟩,b⟩⟩

theorem charge (u : StripHarmonic.large U) {L : ℝ}
    (a : ∀ j∈range H, ∀ y∈U j, ∑ k∈V j y, weight y k ≤ L) :
    energy U H - GuardMissEnergy.bill U H (incoming U V) ≤ (96+L)*total U H := by
  unfold energy GuardMissEnergy.bill total mass
  rw [← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← sub_div,← sum_sub_distrib,← mul_div_assoc,mul_comm _ ((U j).card:ℝ),
    ← nsmul_eq_mul,← sum_const]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro y hy
  have g := StripHarmonic.compare u j y
  have b : old U j y ≤ incoming U V j y + L := by
    change (∑ k∈prior U j y, weight y k) ≤ (∑ k∈prior U j y \ V j y, weight y k) + L
    have e := sum_sdiff (show prior U j y ∩ V j y ⊆ prior U j y from inter_subset_left) (f:=weight y)
    rw [show prior U j y \ (prior U j y ∩ V j y) = prior U j y \ V j y by ext; simp] at e
    rw [← e]
    exact add_le_add le_rfl ((sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun k _ _ => weight_nonneg y k)).trans (a j hj y hy))
  linarith

variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
variable (D : ActiveWalk.Budget)
local notation "Q" => S K A C Z
theorem induced : ∃ B : ℝ, 0≤B ∧ ∀ H V, valid K A C Z H V → ∀ U : Family,
    (∀ i, U i ⊆ Q i) → total U H ^2 ≤ 8*capital D*
      (GuardMissEnergy.bill U H (smaller U H V) + B*total U H) := by
  obtain ⟨L,f⟩ := ForestMenuExtract.uniform K A C Z
  refine ⟨193+2*max L 0,by linarith [le_max_right L 0],fun H V a U s => ?_⟩
  apply (joint U H D (fun i => (s i).trans (ForestMenuEnergy.fits K A C Z i))).trans
  apply mul_le_mul_of_nonneg_left _ (by have := positive D; positivity)
  have u : StripHarmonic.large U := fun i x m => ForestMenuEnergy.large K A C Z i x (s i m)
  have b := charge (H:=H) (V:=V) (L:=max L 0) u (fun j l y m =>
    (f y j _ (a j l y (s j m))).trans (le_max_left _ _))
  linarith only [b,loss U H V]
theorem cap : ∃ B : ℝ, 0≤B ∧ ∀ H V, valid K A C Z H V → ∀ U : Family,
    (∀ i, U i ⊆ Q i) → ∀ R : ℝ, 0≤R →
    total (weak U H V R) H ≤ 8*capital D*(R+B) := by
  obtain ⟨B,b,g⟩ := induced K A C Z D
  refine ⟨B,b,fun H V a U s R r => ?_⟩
  let T := weak U H V R
  have t : ∀ i, T i ⊆ U i := fun _ => filter_subset _ _
  have e : GuardMissEnergy.bill T H (smaller T H V) ≤ R*total T H := by
    unfold GuardMissEnergy.bill total mass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_div_assoc,mul_comm R,← nsmul_eq_mul,← sum_const]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun x m => (mono t i x).trans (picked U m).2
  have l := g H V a T (fun i => (t i).trans (s i))
  have d := positive D
  by_cases h : 0 < total T H
  · apply le_of_mul_le_mul_right _ h
    linarith only [l,mul_le_mul_of_nonneg_left e d.le]
  exact (le_of_not_gt h).trans (by positivity)

#print axioms mono
#print axioms charge
#print axioms induced
#print axioms cap
end
end GuardMissInduced
