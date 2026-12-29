-- Lean 4.30.0-rc2. Different minimum degrees on the two sides.
import StripTriGraph
namespace StripTriPeel
open StripGateCore Finset Classical
noncomputable section
def bi (A B : ℕ) (S : Edges) := ∀ p∈S,
  B<(row S Prod.fst p).card ∧ A<(row S Prod.snd p).card
def cost (A B : ℕ) (S : Edges) :=
  (S.image Prod.fst).card*B+(S.image Prod.snd).card*A

theorem peel (A B : ℕ) (S : Edges) :
    ∃ T⊆S, bi A B T ∧ (S \ T).card ≤ cost A B S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases a : bi A B S
    · exact ⟨S,Subset.rfl,a,by simp⟩
    unfold bi at a
    push Not at a
    obtain ⟨p,m,t⟩ := a
    have step (f : ℕ × ℕ → ℕ) (d : ℕ) (c : (row S f p).card≤d)
        (e : cost A B (S \ row S f p)+d≤cost A B S) :
        ∃ T⊆S, bi A B T ∧ (S \ T).card ≤ cost A B S := by
      let W := S \ row S f p
      have u : W ⊂ S := ⟨sdiff_subset, fun s =>
        (mem_sdiff.mp (s m)).2 (mem_filter.mpr ⟨m,rfl⟩)⟩
      obtain ⟨T,b,r,k⟩ := ih W u
      refine ⟨T,b.trans sdiff_subset,r,?_⟩
      have z : S \ T ⊆ (W \ T) ∪ row S f p := by
        intro x j
        by_cases g : x∈row S f p
        · exact mem_union_right _ g
        exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp j).1,g⟩,
          (mem_sdiff.mp j).2⟩)
      exact (card_le_card z).trans ((card_union_le _ _).trans ((Nat.add_le_add k c).trans e))
    by_cases v : B<(row S Prod.fst p).card
    · apply step Prod.snd A (t v)
      rw [cost,cost,add_assoc,← Nat.succ_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_card (image_subset_image sdiff_subset)))
        (Nat.mul_le_mul_right _ (thinner m _))
    apply step Prod.fst B (le_of_not_gt v)
    rw [cost,cost,add_right_comm,← Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (thinner m _))
      (Nat.mul_le_mul_right _ (card_le_card (image_subset_image sdiff_subset)))
#print axioms peel
end
end StripTriPeel
