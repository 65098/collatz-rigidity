-- Lean 4.30.0-rc2. Weighted, dependent-codomain variant of ForestFiberCore.core.
import ForestFiberCore
namespace StripRelayCore
open Finset Classical

theorem core {ι : Type} [Fintype ι] {κ : ι → Type} [∀ j, Fintype (κ j)]
    (V : Finset ℕ) (Y : ∀ j, ℕ → κ j) (m : ι → ℕ) {r : ℕ}
    (p : (∑ j, Fintype.card (κ j)*m j)+r<V.card) :
    ∃ U⊆V,r<U.card ∧ ∀ j,∀ i∈U,m j<(U.filter fun k => Y j k=Y j i).card := by
  let cost := fun S : Finset ℕ => ∑ j, (S.image (Y j)).card*m j
  have start : cost V+r < V.card := by
    apply lt_of_le_of_lt (Nat.add_le_add_right _ _) p
    exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (card_le_univ _)
  clear p
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    have enough : r<V.card := by omega
    by_cases done : ∀ j,∀ i∈V,m j<(V.filter fun k => Y j k=Y j i).card
    · exact ⟨V,Subset.rfl,enough,done⟩
    push Not at done
    obtain ⟨j,i,I,small⟩ := done
    let A := V.filter fun k => Y j k=Y j i
    let W := V \ A
    have sub : W⊆V := sdiff_subset
    have drop : W ⊂ V := ⟨sub,fun e => (mem_sdiff.mp (e I)).2 (mem_filter.mpr ⟨I,rfl⟩)⟩
    have strict : W.image (Y j) ⊂ V.image (Y j) := by
      refine ⟨image_subset_image sub,?_⟩
      intro t
      obtain ⟨k,h,e⟩ := mem_image.mp (t (mem_image_of_mem _ I))
      exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨sub h,e⟩)
    have down : cost W+m j≤cost V := by
      unfold cost
      rw [←sum_erase_add _ _ (mem_univ j),←sum_erase_add _ (fun a => (V.image (Y a)).card*m a) (mem_univ j),add_assoc]
      refine Nat.add_le_add (sum_le_sum fun k _ => Nat.mul_le_mul_right _ (card_le_card (image_subset_image sub))) ?_
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (card_lt_card strict)
    have next : cost W+r<W.card := by
      have c : W.card=V.card-A.card := card_sdiff_of_subset (filter_subset ..)
      change A.card≤m j at small
      omega
    obtain ⟨U,u,h⟩ := ih W drop next
    exact ⟨U,u.trans sub,h⟩
#print axioms core
end StripRelayCore
