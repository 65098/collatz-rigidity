-- Lean 4.30.0-rc2. A large score cannot be supplied by rare vertices alone.
import GuardMissMenu
namespace GuardMissBulk
open GuardMissEnergy GuardMissPair GuardTwinEnergy GuardBloomCost GuardSourceTower
open ForestMenuResidual ForestMenuEnergy Finset Classical
noncomputable section
variable (P : Family) (H : ℕ) (V : Selection) (R : ℝ)
def weak := pick P (fun i x => smaller P H V i x ≤ R)
theorem bound (D : ActiveWalk.Budget) (u : Fits P) :
    total (weak P H V R) H ^2 ≤ 8*capital D*((R+1)*total (weak P H V R) H +
      2*(energy P H - bill P H (incoming P V))) := by
  let U := weak P H V R
  have s : ∀ i, U i ⊆ P i := fun i => filter_subset _ _
  have l := joint U H D (fun i => (s i).trans (u i))
  apply l.trans
  apply mul_le_mul_of_nonneg_left _ (by have := positive D; positivity)
  have a : bill U H (both U H) ≤ R*total U H +
      (bill P H (both P H) - bill P H (smaller P H V)) := by
    unfold GuardMissEnergy.bill total mass
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← sub_div,← mul_div_assoc,← add_div,← sum_sub_distrib,mul_comm R,← nsmul_eq_mul,← sum_const]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have nn (x : ℕ) : 0 ≤ both P H i x-smaller P H V i x :=
      sub_nonneg.mpr (min_le_min (left P V i x) (right P H V i x))
    apply le_trans _ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (s i) (fun x _ _ => nn x)))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x m
    have e : smaller P H V i x ≤ R := (picked P m).2
    have b : both U H i x ≤ both P H i x := min_le_min (prev P s i x) (future P H s i x)
    linarith
  change bill U H (both U H)+total U H ≤ (R+1)*total U H+_
  linarith only [a,loss P H V]

variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
variable (D : ActiveWalk.Budget)
local notation "Q" => S K A C Z
theorem cap : ∃ L : ℝ, ∀ H V, valid K A C Z H V → ∀ R : ℝ,
    total (weak Q H V R) H ^2 ≤ 8*capital D*((R+1)*total (weak Q H V R) H + L*total Q H) := by
  obtain ⟨L,z⟩ := ForestMenuResidual.compare K A C Z
  refine ⟨2*L+192,fun H V v R => ?_⟩
  apply (bound Q H V R D (ForestMenuEnergy.fits K A C Z)).trans
  apply mul_le_mul_of_nonneg_left _ (by have := positive D; positivity)
  apply add_le_add le_rfl
  change 2*(energy Q H - residual K A C Z H V) ≤ _
  linarith only [z H V v,ForestMenuEnergy.compare K A C Z H]
theorem half : ∃ N : ℝ, ∀ H V, valid K A C Z H V → N < total Q H →
    2*total (weak Q H V (total Q H/(64*capital D))) H < total Q H := by
  obtain ⟨L,z⟩ := cap K A C Z D
  refine ⟨max 0 (64*capital D*(1+L)),fun H V v h => ?_⟩
  have a := (le_max_right _ _).trans_lt h
  let M := total Q H
  let R := M/(64*capital D)
  let U := weak Q H V R
  have m : 0≤M := sum_nonneg fun _ _ => by unfold mass;positivity
  have b := positive D
  have r : 0≤R := div_nonneg m (by positivity)
  have s : total U H ≤ M := by
    apply sum_le_sum
    intro i _
    have u : U i ⊆ Q i := filter_subset _ _
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card u)) (by positivity)
  have e : R*(64*capital D)=M := div_mul_cancel₀ _ (by positivity)
  have q := (z H V v R).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left s (by positivity : 0≤R+1)) le_rfl)
    (by positivity : 0≤8*capital D))
  change 64*capital D*(1+L)<M at a
  change 2*total U H < M
  have u : 0≤total U H := sum_nonneg fun _ _ => by unfold mass;positivity
  have o := mul_lt_mul_of_pos_right a ((le_max_left _ _).trans_lt h : 0<M)
  by_contra! n
  have d := mul_self_le_mul_self m n
  change total U H ^ 2 ≤ 8*capital D*((R+1)*M+L*M) at q
  linarith only [q,d,o,congrArg (fun x => x*M) e]
#print axioms bound
#print axioms cap
#print axioms half
end
end GuardMissBulk
