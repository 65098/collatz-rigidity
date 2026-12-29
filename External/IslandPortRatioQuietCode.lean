-- Lean 4.30.0-rc2. Quotient coding over the image of any one coordinate.
import IslandPortRatioQuietTwo
namespace IslandPortRatioQuietCode
open Finset Classical IslandPortRatioQuietVector
noncomputable section
theorem compress {α β : Type} [DecidableEq α] [DecidableEq β] {S : Finset ℕ}
    (F : ℕ → α) (P : ℕ → β) (V : ℕ → ℤ) (r D C : ℤ)
    (R : 0<r) (d : 0<D) (c : 0<C)
    (prior : ∀ x∈S,∀ y∈S,P x=P y → r*D ∣ V x-V y)
    (complete : ∀ x∈S,∀ y∈S,r*(D*C) ∣ V x-V y → F x=F y) :
    (S.image F).card ≤ (S.image P).card*C.toNat := by
  let q := fun x => V x/(r*D)
  let b := fun x => (q x%C).toNat
  let f := fun x => (P x,b x)
  have H : (S.image F).card ≤ (S.image f).card := by
    apply kernel
    intro x X y Y e
    have k : P x=P y := congrArg Prod.fst e
    have u : b x=b y := congrArg Prod.snd e
    have a : q x%C=q y%C := by
      have z : (b x:ℤ)=(b y:ℤ) := by rw [u]
      unfold b at z
      rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ c.ne'),
        Int.toNat_of_nonneg (Int.emod_nonneg _ c.ne')] at z
    have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (prior x X y Y k))
    have l : V x-V y=r*D*(q x-q y) := by
      have i := Int.emod_add_mul_ediv (V x) (r*D)
      have j := Int.emod_add_mul_ediv (V y) (r*D)
      unfold q
      rw [h] at i
      linear_combination j-i
    apply complete x X y Y
    rw [l,←mul_assoc]
    exact mul_dvd_mul_left _ (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp a))
  have sub : S.image f ⊆ (S.image P) ×ˢ range C.toNat := by
    refine image_subset_iff.mpr fun x X => mem_product.mpr ⟨mem_image_of_mem _ X,?_⟩
    exact mem_range.mpr ((Int.toNat_lt_toNat c).mpr (Int.emod_lt_of_pos _ c))
  exact H.trans ((card_le_card sub).trans (by rw [card_product,card_range]))
#print axioms compress
end
end IslandPortRatioQuietCode
