import ShellRow

/-! A finite rank bound for every clock at the same selected index. -/
namespace ShellRank
open Finset ShellInput UnitEntry CrossScale
variable {x L : ℕ} {I : Finset ℕ}

theorem rank (l : 64 ≤ L) (o : x%2=1) (g : Function.Injective (run x))
    (m : count L < I.card) :
    ∃ i ∈ I, i ∉ bad x L ∧ ∀ j, f x i j ≤ cost L / ((I.card:ℝ)-count L) := by
  classical
  let J := I \ bad x L
  have h : (I.card:ℝ)-count L ≤ J.card := by
    rw [sub_le_iff_le_add]
    have d : I.card ≤ J.card+(bad x L).card :=
      (card_le_card (show I ⊆ J ∪ bad x L by
        intro i hi
        by_cases s : i ∈ bad x L
        · exact mem_union.mpr (.inr s)
        exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hi,s⟩)))).trans (card_union_le ..)
    exact (Nat.cast_le.mpr d).trans (by
      rw [Nat.cast_add]
      exact add_le_add_right (ShellInput.card (by omega : 0<L) (by omega) g) _)
  have t := sub_pos.mpr m
  have n := card_pos.mp (Nat.cast_pos.mp (t.trans_le h))
  by_contra! u
  have r : ∀ i ∈ J, ∃ j, cost L / ((I.card:ℝ)-count L) < f x i j :=
    fun i hi => u i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  choose! d hd using r
  have z := (sum_lt_sum_of_nonempty n hd).trans_le
    (ShellRow.budget (I:=J) l o g (fun _ hi => (mem_sdiff.mp hi).2) d)
  rw [sum_const,nsmul_eq_mul] at z
  have c : 0 ≤ cost L := by
    have := NearMix.base_pos.trans_le NearMix.le_C
    have := ShellSharp.rate_pos
    have := ShellSum.nonneg
    unfold cost
    positivity
  have e := mul_le_mul_of_nonneg_right h (div_nonneg c t.le)
  rw [mul_div_cancel₀ _ t.ne'] at e
  exact z.not_ge e

#print axioms rank
end ShellRank
