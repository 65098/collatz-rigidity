-- Lean 4.30.0-rc2. Homogenize an edge cover, then keep a whole
-- common overlap class without paying for the number of such classes.
import StripGateDegree
namespace StripGateMono
open StripGateCore Finset Classical
noncomputable section

theorem total {D : ℕ} {S : Edges} (u : S.Nonempty) (s : stable D S) :
    vertices S*D<2*S.card := by
  have g (f : ℕ × ℕ → ℕ) (w : ∀ p∈S, D<(row S f p).card) :
      (S.image f).card*D<S.card := by
    calc
      _ = ∑ _i∈S.image f, D := by simp
      _ < ∑ i∈S.image f, (S.filter fun p => f p=i).card := by
        apply sum_lt_sum_of_nonempty (u.image f)
        intro i m
        obtain ⟨p,v,rfl⟩ := mem_image.mp m
        exact w p v
      _ = S.card := (card_eq_sum_card_fiberwise (f:=f) (fun _ h => mem_image_of_mem f h)).symm
  rw [vertices,add_mul,two_mul]
  exact Nat.add_lt_add (g _ fun p m => (s p m).1) (g _ fun p m => (s p m).2)

theorem mono {α : Type} {D L : ℕ} {S : Edges} (u : S.Nonempty) (s : stable D S)
    (C : Finset α) (R : α → ℕ × ℕ → Prop) (p : ∀ e∈S, ∃ c∈C, R c e)
    (a : 2*C.card*L≤D) :
    ∃ c∈C, ∃ T⊆S, T.Nonempty ∧ stable L T ∧ ∀ e∈T, R c e := by
  by_contra bad
  let A (c : α) := S.filter (R c)
  have g : S⊆C.biUnion A := by
    intro x v
    obtain ⟨c,m,t⟩ := p x v
    exact mem_biUnion.mpr ⟨c,m,mem_filter.mpr ⟨v,t⟩⟩
  have h (c) (m : c∈C) : (A c).card ≤ vertices S*L := by
    obtain ⟨T,w,r,f⟩ := peel L (A c)
    have z : T=∅ := by
      by_contra e
      exact bad ⟨c,m,T,w.trans (filter_subset _ _),nonempty_iff_ne_empty.mpr e,r,
        fun _ b => (mem_filter.mp (w b)).2⟩
    rw [z,sdiff_empty] at f
    have k : A c⊆S := filter_subset _ _
    exact f.trans (Nat.mul_le_mul_right _ (Nat.add_le_add
      (card_le_card (image_subset_image k)) (card_le_card (image_subset_image k))))
  have l := (card_le_card g).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ h))
  rw [smul_eq_mul] at l
  apply (total u s).not_ge
  apply (Nat.mul_le_mul_left 2 l).trans
  rw [show 2*(C.card*(vertices S*L))=vertices S*(2*C.card*L) by ring]
  exact Nat.mul_le_mul_left _ a

theorem block {S : Edges} {L : ℕ} (u : S.Nonempty) (s : stable L S) (f g : ℕ → ℕ)
    (a : ∀ p∈S, f p.1=g p.2) :
    ∃ i, ∃ T⊆S, T.Nonempty ∧ stable L T ∧ ∀ p∈T, f p.1=i ∧ g p.2=i := by
  obtain ⟨p,b⟩ := u
  let T := S.filter fun q => f q.1=f p.1
  refine ⟨f p.1,T,filter_subset _ _,⟨p,mem_filter.mpr ⟨b,rfl⟩⟩,?_,?_⟩
  · intro e t
    obtain ⟨v,l⟩ := mem_filter.mp t
    constructor
    · apply (s e v).1.trans_le
      apply card_le_card
      intro q m
      obtain ⟨d,r⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨d,(congrArg f r).trans l⟩,r⟩
    apply (s e v).2.trans_le
    apply card_le_card
    intro q m
    obtain ⟨d,r⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨d,(a q d).trans
      ((congrArg g r).trans ((a e v).symm.trans l))⟩,r⟩
  intro q m
  obtain ⟨d,r⟩ := mem_filter.mp m
  exact ⟨r,(a q d).symm.trans r⟩
#print axioms total
#print axioms mono
#print axioms block
end
end StripGateMono
