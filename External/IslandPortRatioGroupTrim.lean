-- Lean 4.30.0-rc2. Prune children first so the parent deletion cannot split a child.
import IslandPortRatioFutureJoint
namespace IslandPortRatioGroupTrim
open Finset Classical
noncomputable section
variable {α β : Type} [Fintype α] [Fintype β]
def cell (S : Finset ℕ) (F : ℕ → α) (a : α) := S.filter (fun i => F i=a)
theorem mem {S : Finset ℕ} {F : ℕ → α} {a : α} {i : ℕ} : i∈cell S F a ↔ i∈S ∧ F i=a := mem_filter
def keep (S : Finset ℕ) (F : ℕ → α) (m : ℕ) :=
  S.filter fun i => m<(cell S F (F i)).card
theorem loss (S : Finset ℕ) (F : ℕ → α) (m : ℕ) :
    S.card ≤ (keep S F m).card+Fintype.card α*m := by
  let T := S \ keep S F m
  have b (a : α) : (cell T F a).card≤m := by
    rcases (cell T F a).eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,I⟩ := h
    obtain ⟨v,e⟩ := mem_filter.mp I
    obtain ⟨s,u⟩ := mem_sdiff.mp v
    have t : (cell S F a).card≤m := le_of_not_gt fun l => u (mem_filter.mpr ⟨s,by rwa [e]⟩)
    exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans t
  have q : T⊆univ.biUnion (cell T F) := fun i I =>
    mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨I,rfl⟩⟩
  have c := (card_le_card q).trans (card_biUnion_le.trans (sum_le_sum (fun a _ => b a)))
  simp [T,card_sdiff_of_subset (show keep S F m⊆S from filter_subset ..)] at c
  omega
theorem retained {S : Finset ℕ} {F : ℕ → α} {i m : ℕ} (h : i∈keep S F m) :
    m<(cell (keep S F m) F (F i)).card := by
  apply (mem_filter.mp h).2.trans_le
  apply card_le_card
  intro j J
  obtain ⟨u,e⟩ := mem_filter.mp J
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨u,by rw [e];exact (mem_filter.mp h).2⟩,e⟩
theorem trim (S : Finset ℕ) (F : ℕ → α) (G : ℕ → β) (m l : ℕ) :
    ∃ V⊆S,S.card≤V.card+Fintype.card α*m+Fintype.card (α × β)*l ∧
      ∀ i∈V,m<(cell V F (F i)).card ∧
        l<(cell V (fun j => (F j,G j)) (F i,G i)).card := by
  let H := fun j => (F j,G j)
  let T := keep S H l
  let V := keep T F m
  refine ⟨V,(filter_subset ..).trans (filter_subset ..),
    (loss S H l).trans (Nat.add_le_add_right (loss T F m) _),?_⟩
  intro i I
  refine ⟨retained I,?_⟩
  have u : i∈T := (mem_filter.mp I).1
  apply (retained u).trans_le
  apply card_le_card
  intro j J
  obtain ⟨v,e⟩ := mem.mp J
  have w : F j=F i := congrArg Prod.fst e
  exact mem.mpr ⟨mem_filter.mpr ⟨v,by rw [w];exact (mem_filter.mp I).2⟩,e⟩
#print axioms trim
end
end IslandPortRatioGroupTrim
