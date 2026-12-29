-- Lean 4.30.0-rc2. Finite monotone selection with a prescribed displacement resolution.
import GuardLinkPoolForced
namespace GuardLinkMonotone
open Finset Classical
noncomputable section
theorem mono (S : Finset ℕ) (f : ℕ → ℤ) (r : ℕ) (h : r*r<S.card) :
    ∃ W⊆S,r<W.card ∧ (MonotoneOn f W ∨ AntitoneOn f W) := by
  by_cases p : ∃ W⊆S,r<W.card ∧ MonotoneOn f W
  · obtain ⟨W,u,e,t⟩ := p
    exact ⟨W,u,e,Or.inl t⟩
  push Not at p
  let good := fun x : ℕ => S.powerset.filter fun (W : Finset ℕ) =>
    x∈W ∧ (∀ y∈W,y≤x) ∧ MonotoneOn f W
  have ex (x) (t : x∈S) : (good x).Nonempty := by
    exact ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr t),
      mem_singleton_self _,by simp,by intro a b c d e;simp at b d;rw [b,d]⟩⟩
  choose! W u M using fun x t => exists_max_image (good x) card (ex x t)
  have step (x) (t : x∈S) (y) (s : y∈S) (e : x<y) (l : f x≤f y) :
      (W x).card<(W y).card := by
    obtain ⟨g,_,b,c⟩ := mem_filter.mp (u x t)
    have r0 : insert y (W x)∈good y := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset s (mem_powerset.mp g)),
        mem_insert_self ..,?_,?_⟩
      · intro i q
        rcases mem_insert.mp q with rfl|q
        · exact le_rfl
        exact (b i q).trans e.le
      intro i qi j v w
      rcases mem_insert.mp qi with rfl|q <;> rcases mem_insert.mp v with rfl|v
      · exact le_rfl
      · exact False.elim (e.not_ge (w.trans (b j v)))
      · exact (c q (mem_filter.mp (u x t)).2.1 (b i q)).trans l
      exact c q v w
    have a := M y s _ r0
    rw [card_insert_of_notMem (fun m => e.not_ge (b y m))] at a
    exact a
  let rank := fun x => (W x).card-1
  have g (x) (t : x∈S) : rank x∈range r := by
    obtain ⟨b,q,_,o⟩ := mem_filter.mp (u x t)
    have v := card_pos.mpr (show (W x).Nonempty from ⟨x,q⟩)
    have i : (W x).card≤r := le_of_not_gt (fun e => p _ (mem_powerset.mp b) e o)
    apply mem_range.mpr
    unfold rank;omega
  have large : ∃ i∈range r,r<(S.filter fun x => rank x=i).card := by
    by_contra! m
    apply h.not_ge
    calc
      _ ≤ ((range r).biUnion fun i => S.filter fun x => rank x=i).card :=
        card_le_card (fun x t => mem_biUnion.mpr ⟨_,g x t,mem_filter.mpr ⟨t,rfl⟩⟩)
      _ ≤ _ := card_biUnion_le.trans ((sum_le_sum m).trans (by simp))
  obtain ⟨i,_,b⟩ := large
  refine ⟨_,filter_subset ..,b,.inr ?_⟩
  intro x t y s e
  rcases e.eq_or_lt with rfl|e
  · exact le_rfl
  obtain ⟨T,z⟩ := mem_filter.mp t
  obtain ⟨U,w⟩ := mem_filter.mp s
  by_contra! l
  have := step x T y U e l.le
  have := card_pos.mpr (show (W x).Nonempty from ⟨x,(mem_filter.mp (u x T)).2.1⟩)
  unfold rank at *
  omega
#print axioms mono
end
end GuardLinkMonotone
