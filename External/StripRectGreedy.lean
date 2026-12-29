-- Lean 4.30.0-rc2. Deterministic common-neighbour extraction.
import StripRectPrice
namespace StripRectGreedy
open StripTriPeel StripGateCore Finset Classical
noncomputable section

theorem step {L R X : Finset ℕ} {E : Edges} {A P : ℕ} (a : 0<A)
    (d : L.card≤P*A) (b : 2*X.card<A) (t : R.Nonempty)
    (g : ∀ v∈R, A≤(L.filter fun z => (z,v)∈E).card) :
    ∃ z∈L \ X, R.card≤2*P*(R.filter fun v => (z,v)∈E).card := by
  let U := L \ X
  let F := fun v => (U.filter fun z => (z,v)∈E)
  let H := fun z => (R.filter fun v => (z,v)∈E)
  have small (v) (s : v∈R) : A≤2*(F v).card := by
    have h : (L.filter fun z => (z,v)∈E) ⊆ X ∪ F v := by
      intro x m
      by_cases u : x∈X
      · exact mem_union_left _ u
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp m).1,u⟩,
        (mem_filter.mp m).2⟩)
    have := (g v s).trans ((card_le_card h).trans (card_union_le _ _))
    omega
  have flip : ∑ v∈R, (F v).card = ∑ z∈U, (H z).card := by
    have q (I : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
        (I.filter f).card=∑ i∈I, if f i then (1 : ℕ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];try rfl
    simp only [F,H,q]
    rw [sum_comm]
  have inc : R.card*A ≤ 2*∑ z∈U, (H z).card := by
    rw [← flip,mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum small
  obtain ⟨v,s⟩ := t
  have pos : 0<U.card := by
    have h := (small v s).trans (Nat.mul_le_mul_left _ (card_filter_le _ _))
    omega
  obtain ⟨z,m,k⟩ := exists_max_image U (fun i => (H i).card) (card_pos.mp pos)
  refine ⟨z,m,?_⟩
  apply Nat.le_of_mul_le_mul_right _ a
  have l := sum_le_card_nsmul _ _ _ k
  rw [smul_eq_mul] at l
  apply (inc.trans (Nat.mul_le_mul_left _ (l.trans
    (Nat.mul_le_mul_right _ ((card_le_card (show U⊆L from sdiff_subset)).trans d))))).trans
  change 2*(P*A*(H z).card)≤2*P*(H z).card*A
  exact le_of_eq (by ring)

theorem build {L R : Finset ℕ} {E : Edges} {A P s : ℕ} (a : 0<A)
    (d : L.card≤P*A) (b : 2*s≤A) (t : R.Nonempty)
    (g : ∀ v∈R, A≤(L.filter fun z => (z,v)∈E).card) :
    ∃ X⊆L, ∃ Y⊆R, X.card=s ∧ R.card≤(2*P)^s*Y.card ∧ X ×ˢ Y ⊆ E := by
  induction s with
  | zero => exact ⟨∅,empty_subset _,R,Subset.rfl,by simp⟩
  | succ s ih =>
    obtain ⟨X,u,Y,v,c,r,p⟩ := ih (by omega)
    have y : Y.Nonempty := by
      by_contra e
      rw [not_nonempty_iff_eq_empty.mp e,card_empty,mul_zero] at r
      exact (card_pos.mpr t).not_ge r
    obtain ⟨z,m,w⟩ := step a d (X:=X) (by omega) y (fun _ q => g _ (v q))
    obtain ⟨l,k⟩ := mem_sdiff.mp m
    refine ⟨insert z X,insert_subset l u,_,(filter_subset (fun i => (z,i)∈E) Y).trans v,
      by rw [card_insert_of_notMem k,c],?_,?_⟩
    · rw [pow_succ,mul_assoc];exact r.trans (Nat.mul_le_mul_left _ w)
    rintro ⟨x,i⟩ e
    obtain ⟨f,h⟩ := mem_product.mp e
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    rcases mem_insert.mp f with f|f
    · change x=z at f
      subst x;exact h2
    exact p (mem_product.mpr ⟨f,h1⟩)

theorem rect {E : Edges} {A B P s : ℕ} (u : E.Nonempty) (t : bi A B E)
    (m : (E.image Prod.fst).card≤P*(A+1)) (d : 2*s≤A+1) :
    ∃ X Y : Finset ℕ, X.card=s ∧ B+1≤(2*P)^s*Y.card ∧ X ×ˢ Y ⊆ E := by
  let L := E.image Prod.fst
  let R := E.image Prod.snd
  have g (v) (r : v∈R) : A+1≤(L.filter fun z => (z,v)∈E).card := by
    obtain ⟨e,q,rfl⟩ := mem_image.mp r
    apply (t _ q).2.trans_le
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,y⟩ k
      obtain ⟨p,h⟩ := mem_filter.mp k
      exact mem_filter.mpr ⟨mem_image_of_mem _ p,by rw [← h];exact p⟩
    intro x r y s f
    exact Prod.ext f ((mem_filter.mp r).2.trans (mem_filter.mp s).2.symm)
  obtain ⟨X,_,Y,_,e,w,p⟩ := build (Nat.succ_pos _) m d (u.image Prod.snd) g
  refine ⟨X,Y,e,le_trans ?_ w,p⟩
  obtain ⟨e,q⟩ := u
  apply (t _ q).1.trans_le
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ r => mem_image_of_mem _ (mem_filter.mp r).1
  intro x r y s f
  exact Prod.ext ((mem_filter.mp r).2.trans (mem_filter.mp s).2.symm) f

#print axioms step
#print axioms build
#print axioms rect
end
end StripRectGreedy
