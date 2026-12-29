import UnitEntryPeak

/-! Every time on the spine is controlled by a finite interval of the
same summable majorant, including times earlier than the spine index. -/
namespace UnitEntryRange
open Finset PeriodMoment UnitEntryPeak Q1Retention CrossScale Filter
noncomputable section
variable {x : ℕ}

theorem nonneg (a : x%2=1) (h : Function.Injective (run x)) (i : ℕ) :
    0 ≤ major x i := (UnitEntry.pos a i 0).trans ((UnitEntryPeak.all a h).2 i 0)

theorem interval (a : x%2=1) (h : Function.Injective (run x)) (i j : ℕ) :
    v j (S^[i] x) ≤ ∑ l ∈ Icc (i-j) i, major x l := by
  have u := (UnitEntryPeak.all a h).2
  induction i generalizing j with
  | zero => simpa [UnitEntry.f] using u 0 j
  | succ i ih =>
    cases j with
    | zero => simpa [UnitEntry.f] using u (i+1) 0
    | succ j =>
      have e : Icc (i+1-(j+1)) (i+1) = insert (i+1) (Icc (i-j) i) := by
        ext t
        simp only [mem_Icc,mem_insert]
        omega
      rw [e,sum_insert (by simp)]
      have z := u (i+1) (j+1)
      rw [UnitEntry.f] at z
      have b : w (S^[i] x) ≤ 1 := sub_le_self _ (by positivity)
      exact (sub_le_iff_le_add.mp z).trans
        (add_le_add le_rfl ((mul_le_of_le_one_left (v_nonneg ..) b).trans (ih j)))

theorem bound (a : x%2=1) (h : Function.Injective (run x)) (i j : ℕ) :
    v j (S^[i] x) ≤ ∑' l, major x l :=
  (interval a h i j).trans ((UnitEntryPeak.all a h).1.sum_le_tsum _ (fun l _ => nonneg a h l))

theorem uniform (a : x%2=1) (h : Function.Injective (run x)) :
    ∃ C : ℝ, ∀ i j, v j (S^[i] x) ≤ C := ⟨_,bound a h⟩

theorem early (a : x%2=1) (h : Function.Injective (run x)) {e : ℝ} (p : 0<e) :
    ∃ L, ∀ i j : ℕ, j+L ≤ i → v j (S^[i] x) < e := by
  have s := (UnitEntryPeak.all a h).1
  have b : (∑' l, major x l) - e < ∑' l, major x l := sub_lt_self _ p
  obtain ⟨L,t⟩ := (s.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds b)).exists
  refine ⟨L,?_⟩
  intro i j l
  have u := s.sum_le_tsum (range L ∪ Icc (i-j) i) (fun k _ => nonneg a h k)
  have d : Disjoint (range L) (Icc (i-j) i) := by
    apply disjoint_left.mpr
    intro z hz hy
    have := mem_range.mp hz
    have := (mem_Icc.mp hy).1
    omega
  rw [sum_union d] at u
  exact (interval a h i j).trans_lt (by linarith only [u,t])

#print axioms interval
#print axioms uniform
#print axioms early
end
end UnitEntryRange

