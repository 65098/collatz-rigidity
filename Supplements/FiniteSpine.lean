import ShellSharp

/-! A finite segment may repeat after the last input. The last h positions
are charged separately because their h-step images can leave the segment. -/
namespace FiniteSpine
open Finset CrossScale Clock24

def small (x m h : ℕ) := (range m).filter fun i => run x i < 2^h

theorem step {x m : ℕ} (distinct : Set.InjOn (run x) ↑(range m)) (h : ℕ) :
    ((small x m (h+1)).card : ℝ) ≤ (small x m h).card + (h : ℝ) + 4*ShellSharp.rate^h := by
  let E := (range (2^(h+1))).filter fun z => 2^h ≤ run z h
  have cost : (E.card : ℝ) ≤ 4*ShellSharp.rate^h := by
    apply ShellSharp.two_periods
    · intro z hz
      obtain ⟨l,p⟩ := mem_filter.mp hz
      apply p.trans
      by_cases b : z<2^h
      · have := PeriodSite.endpoint b
        omega
      exact (Q3ShellCount.top (mem_Ico.mpr ⟨le_of_not_gt b,mem_range.mp l⟩)).le
    · exact fun z hz => mem_range.mp (mem_filter.mp hz).1
  let U := small x m (h+1)
  let A := U.filter fun i => i+h < m ∧ run x (i+h) < 2^h
  let B := Ico (m-h) m
  let C := U.filter fun i => run x i ∈ E
  have ca : A.card ≤ (small x m h).card := by
    apply card_le_card_of_injOn (fun i => i+h)
    · intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2⟩
    · intro i _ j _ eq
      exact Nat.add_right_cancel eq
  have cb : B.card ≤ h := by unfold B; rw [Nat.card_Ico]; omega
  have cc : C.card ≤ E.card := by
    apply card_le_card_of_injOn (run x)
    · exact fun _ hi => (mem_filter.mp hi).2
    · exact distinct.mono (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1)
  have cover : U ⊆ A ∪ B ∪ C := by
    intro i hi
    obtain ⟨hm,hz⟩ := mem_filter.mp hi
    have im := mem_range.mp hm
    by_cases q : i+h < m
    · by_cases r : run x (i+h) < 2^h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,q,r⟩))
      rw [shifted] at r
      exact mem_union_right _ (mem_filter.mpr ⟨hi,mem_filter.mpr ⟨mem_range.mpr hz,le_of_not_gt r⟩⟩)
    exact mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨by omega,im⟩))
  have total : U.card ≤ (small x m h).card+h+E.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ca cb)) cc))
  exact (show (U.card : ℝ) ≤ (small x m h).card+(h : ℝ)+E.card by exact_mod_cast total).trans
    (add_le_add_right cost _)

#print axioms step
end FiniteSpine
