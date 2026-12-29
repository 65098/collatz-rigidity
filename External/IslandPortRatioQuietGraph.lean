-- Lean 4.30.0-rc2. Independent row and column bans, no regularity assumption.
import IslandPortRatioQuietPost
namespace IslandPortRatioQuietGraph
open Finset Classical
noncomputable section
variable {D : ℕ} {X Y : Finset ℕ} {L R : ℕ → Finset ℕ}
theorem pair (h : ∀ x∈X,(L x).card≤D) (g : ∀ y∈Y,(R y).card≤D)
    (u : 2*D<X.card) (v : 2*D<Y.card) :
    ∃ x∈X,∃ y∈Y,y∉L x ∧ x∉R y := by
  let A := X.biUnion fun x => (L x).image fun y => (x,y)
  let B := Y.biUnion fun y => (R y).image fun x => (x,y)
  have p : A.card≤X.card*D := card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun x t =>
    card_image_le.trans (h x t))
  have q : B.card≤Y.card*D := card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun y t =>
    card_image_le.trans (g y t))
  have n : ¬ X ×ˢ Y ⊆ A∪B := by
    intro s
    have w := (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add p q))
    rw [card_product] at w
    nlinarith [Nat.mul_lt_mul_of_pos_left u (show 0<Y.card by omega),
      Nat.mul_lt_mul_of_pos_left v (show 0<X.card by omega)]
  obtain ⟨⟨x,y⟩,t,w⟩ := not_subset.mp n
  obtain ⟨i,j⟩ := mem_product.mp t
  exact ⟨x,i,y,j,fun l => w (mem_union_left _ (mem_biUnion.mpr ⟨x,i,mem_image_of_mem _ l⟩)),
    fun r => w (mem_union_right _ (mem_biUnion.mpr ⟨y,j,mem_image_of_mem _ r⟩))⟩
theorem matching (h : ∀ x∈X,(L x).card≤D) (g : ∀ y∈Y,(R y).card≤D)
    (m : ℕ) (u : m+2*D≤X.card) (v : m+2*D≤Y.card) :
    ∃ M : Finset (ℕ × ℕ),M.card=m ∧
      (∀ z∈M,z.1∈X ∧ z.2∈Y ∧ z.2∉L z.1 ∧ z.1∉R z.2) ∧
      Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (M : Set (ℕ × ℕ)) := by
  induction m generalizing X Y with
  | zero => exact ⟨∅,rfl,by simp,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨x,i,y,j,t,b⟩ := pair h g (by omega) (by omega)
    obtain ⟨M,c,s,e,f⟩ := ih (X:=X.erase x) (Y:=Y.erase y)
      (fun _ q => h _ (mem_erase.mp q).2) (fun _ q => g _ (mem_erase.mp q).2)
      (by rw [card_erase_of_mem i];omega) (by rw [card_erase_of_mem j];omega)
    have l (z) (p : z∈M) := (mem_erase.mp (s z p).1).1
    have r (z) (p : z∈M) := (mem_erase.mp (s z p).2.1).1
    refine ⟨insert (x,y) M,by rw [card_insert_of_notMem (fun p => l _ p rfl),c],?_,?_,?_⟩
    · intro z p
      rcases mem_insert.mp p with rfl|q
      · exact ⟨i,j,t,b⟩
      exact ⟨(mem_erase.mp (s z q).1).2,(mem_erase.mp (s z q).2.1).2,(s z q).2.2⟩
    · intro a A b B eq
      rcases mem_insert.mp A with rfl|a0 <;> rcases mem_insert.mp B with rfl|b0
      · rfl
      · exact (l _ b0 eq.symm).elim
      · exact (l _ a0 eq).elim
      exact e a0 b0 eq
    intro a A b B eq
    rcases mem_insert.mp A with rfl|a0 <;> rcases mem_insert.mp B with rfl|b0
    · rfl
    · exact (r _ b0 eq.symm).elim
    · exact (r _ a0 eq).elim
    exact f a0 b0 eq
#print axioms matching
end
end IslandPortRatioQuietGraph
