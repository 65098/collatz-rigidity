import UnitEntryRange

/-! Sum over arbitrarily many positions past the diagonal.
For each source index there are at most j+1 receivers at depth j. -/
namespace UnitEntryTail
open Finset PeriodMoment UnitEntryPeak Q1Retention CrossScale Filter UnitEntryRange
noncomputable section
variable {x : ℕ}

def cost (x L : ℕ) : ℝ := (∑' l, major x l) - ∑ l ∈ range L, major x l

theorem tail (a : x%2=1) (h : Function.Injective (run x)) (j L : ℕ)
    (I : Finset ℕ) (p : ∀ i ∈ I, j+L ≤ i) :
    (∑ i ∈ I, v j (S^[i] x)) ≤ ((j:ℝ)+1)*cost x L := by
  apply le_trans (b := ∑ i ∈ I, ∑ k ∈ range (j+1), major x (i-k))
  · apply sum_le_sum
    intro i hi
    have t := p i hi
    apply (interval a h i j).trans
    have inj : Set.InjOn (fun k : ℕ => i-k) ↑(range (j+1)) := by
      intro k hk l hl e
      have := mem_range.mp hk
      have := mem_range.mp hl
      dsimp at e
      omega
    rw [←sum_image inj]
    apply sum_le_sum_of_subset_of_nonneg _ (fun l _ _ => nonneg a h l)
    intro l hl
    have := mem_Icc.mp hl
    exact mem_image.mpr ⟨i-l,mem_range.mpr (by omega),by omega⟩
  rw [sum_comm,show ((j:ℝ)+1)*cost x L = ∑ _k ∈ range (j+1), cost x L by simp]
  apply sum_le_sum
  intro k hk
  have t := mem_range.mp hk
  have inj : Set.InjOn (fun i : ℕ => i-k) ↑I := by
    intro i hi l hl e
    have := p i hi
    have := p l hl
    dsimp at e
    omega
  have d : Disjoint (range L) (I.image fun i => i-k) := by
    apply disjoint_left.mpr
    intro l hl hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have := p i hi
    have := mem_range.mp hl
    omega
  have u := (UnitEntryPeak.all a h).1.sum_le_tsum
    (range L ∪ I.image fun i => i-k) (fun l _ => nonneg a h l)
  rw [sum_union d, sum_image inj] at u
  unfold cost
  linarith only [u]

theorem finite (a : x%2=1) (h : Function.Injective (run x)) (j L : ℕ)
    (I : Finset ℕ) (p : ∀ i ∈ I, j ≤ i) :
    (∑ i ∈ I, v j (S^[i] x)) ≤
      L * (∑' l, major x l) + ((j:ℝ)+1)*cost x L := by
  rw [←sum_filter_add_sum_filter_not I (fun i => i<j+L)]
  apply add_le_add _ (tail a h j L _ (fun i hi => le_of_not_gt (mem_filter.mp hi).2))
  have s : I.filter (fun i => i<j+L) ⊆ Ico j (j+L) :=
    fun i hi => mem_Ico.mpr ⟨p i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg s (fun i _ _ => v_nonneg ..))
  exact (sum_le_sum (s:=Ico j (j+L)) (fun i _ => bound a h i j)).trans
    (le_of_eq (by simp))

theorem sublinear (a : x%2=1) (h : Function.Injective (run x)) {e : ℝ} (r : 0<e) :
    ∀ᶠ j : ℕ in atTop, ∀ I : Finset ℕ, (∀ i ∈ I, j ≤ i) →
      (∑ i ∈ I, v j (S^[i] x)) < e*j := by
  let C := ∑' l, major x l
  have s := (UnitEntryPeak.all a h).1
  have b : C - e/2 < C := sub_lt_self _ (half_pos r)
  obtain ⟨L,t⟩ := (s.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds b)).exists
  have c : cost x L < e/2 := by unfold cost; unfold C at t; linarith only [t]
  obtain ⟨N,u⟩ := exists_nat_gt ((L*C + e/2)/(e/2))
  filter_upwards [eventually_ge_atTop N] with j hj
  intro I p
  have w := (div_lt_iff₀ (half_pos r)).mp (u.trans_le (show (N:ℝ) ≤ j by exact_mod_cast hj))
  have z := mul_lt_mul_of_pos_left c (show (0:ℝ)<j+1 by positivity)
  unfold C at w
  exact (finite a h j L I p).trans_lt (by linarith only [z,w])

theorem series (a : x%2=1) (h : Function.Injective (run x)) (j : ℕ) :
    Summable (fun i => v j (S^[j+i] x)) := by
  apply summable_of_sum_le (c:=((j:ℝ)+1)*cost x 0) (fun i => v_nonneg ..)
  intro I
  have t := tail a h j 0 (I.image (fun i => j+i)) (by
    intro i hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    omega)
  rwa [sum_image (by intro l _ k _ e; exact Nat.add_left_cancel e)] at t

theorem infinite (a : x%2=1) (h : Function.Injective (run x)) {e : ℝ} (r : 0<e) :
    ∀ᶠ j : ℕ in atTop, (∑' i, v j (S^[j+i] x)) < e*j := by
  filter_upwards [sublinear a h (half_pos r),eventually_gt_atTop 0] with j hj pj
  refine lt_of_le_of_lt ((series a h j).tsum_le_of_sum_le (a₂:=e/2*j) ?_)
    (mul_lt_mul_of_pos_right (half_lt_self r) (by positivity))
  intro I
  have t := hj (I.image (fun i => j+i)) (by
    intro i hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    omega)
  rw [sum_image (by intro l _ k _ e; exact Nat.add_left_cancel e)] at t
  exact t.le

#print axioms infinite
#print axioms tail
#print axioms finite
#print axioms sublinear
end
end UnitEntryTail

