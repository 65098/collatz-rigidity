-- Lean 4.30.0-rc2. Greedy spacing by actual local gaps, not the final cutoff.
import GuardMissPeel
import StripFanCore
namespace GuardPeelPack
open GuardMissEnergy GuardMissPair GuardMissPeel StripHarmonic ForestMenuLocal
open GuardRatioHarmonic StripStopping Finset Classical
noncomputable section
def spaced (U : Finset ℕ) := ∀ i∈U, ∀ j∈U, i<j → far j i
theorem pack {P : Family} (a : large P) (y : ℕ) (U : Finset ℕ)
    (m : ∀ i∈U, y%2^(i+1)∈P i) :
    ∃ T ⊆ U, spaced T ∧ ∑ i∈U, weight y i ≤ 97*(T.card:ℝ) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U.Nonempty
    · let j := U.max' h
      have p : j∈U := U.max'_mem h
      let B := (U.erase j).filter (far j)
      have s : B ⊆ U.erase j := filter_subset _ _
      have l := s.trans (erase_subset j U)
      have b : j∉B := fun t => notMem_erase _ _ (s t)
      obtain ⟨T,o,r,e⟩ := ih B ⟨l,fun t => b (t p)⟩ (fun i v => m i (l v))
      have t : j∉T := fun z => b (o z)
      refine ⟨insert j T,insert_subset p (o.trans l),?_,?_⟩
      · intro i f k g d
        rcases mem_insert.mp f with z|z
        · subst i
          exact ((U.le_max' k (insert_subset p (o.trans l) g)).not_gt d).elim
        rcases mem_insert.mp g with u|u
        · subst k; exact (mem_filter.mp (o z)).2
        exact r i z k u d
      have q : (U.erase j).filter (fun i => ¬ far j i) ⊆ short j := by
        intro i v
        obtain ⟨w,n⟩ := mem_filter.mp v
        obtain ⟨d,k⟩ := mem_erase.mp w
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne (U.le_max' i k) d),n⟩
      have c : ∑ i∈(U.erase j).filter (fun i => ¬far j i), weight y i ≤ 96 := by
        apply le_trans _ (close a j y)
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg q (fun i _ _ => by unfold tick fee;split <;> positivity))
        apply sum_le_sum
        intro i z
        rw [tick,if_pos (m i (mem_erase.mp (mem_filter.mp z).1).2)]
        exact le_rfl
      have w : weight y j ≤ 1 := by unfold weight fee;rw [div_le_iff₀ (by positivity)];simp
      rw [card_insert_of_notMem t,Nat.cast_add,Nat.cast_one,← sum_erase_add _ _ p,
        ← sum_filter_add_sum_filter_not (U.erase j) (far j)]
      unfold B at e
      linarith
    rw [not_nonempty_iff_eq_empty.mp h];exact ⟨∅,by simp [spaced]⟩
theorem parents {P : Family} (a : large P) {H V R n j y}
    (p : y∈stage P H V R (n+1) j) :
    ∃ T ⊆ prior (stage P H V R n) j y \ V n j y,
       spaced (insert j T) ∧ R n < 97*(T.card:ℝ) := by
  obtain ⟨T,s,g,e⟩ := pack a y (prior (stage P H V R n) j y \ V n j y)
    (fun i m => sub P H V R n i (mem_filter.mp (mem_sdiff.mp m).1).2.2)
  refine ⟨T,s,?_,(inside P H V R p).2.1.trans_le e⟩
  intro i h k t l
  rcases mem_insert.mp t with u|u
  · subst k
    exact (mem_filter.mp (mem_sdiff.mp (s (mem_of_mem_insert_of_ne h l.ne))).1).2.1
  rcases mem_insert.mp h with v|v
  · subst i
    exact (l.asymm (mem_range.mp (mem_filter.mp (mem_sdiff.mp (s u)).1).1)).elim
  exact g i v k u l
#print axioms parents
end
end GuardPeelPack
