import ShellRank

/-! Rank estimates for up to W earlier steps on the spine. -/
namespace ShellWindow
open Finset ShellInput UnitEntry CrossScale PeriodMoment Q1Retention
noncomputable section
variable {x L W i j : ℕ} {I : Finset ℕ}

def omitted (x L W : ℕ) : Finset ℕ :=
  ((bad x L) ×ˢ range (W+1)).image fun p => p.1+p.2

def band (x W i j : ℕ) : ℝ :=
  ∑ k ∈ range (W+1), if k ≤ i then f x (i-k) (j-k) else 0

theorem card (l : 0<L) (p : 0<x) (g : Function.Injective (run x)) (W : ℕ) :
    ((omitted x L W).card:ℝ) ≤ count L*((W:ℝ)+1) := by
  unfold omitted
  apply le_trans (Nat.cast_le.mpr card_image_le)
  rw [card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (ShellInput.card l p g) (by positivity)

theorem budget (l : 64≤L) (o : x%2=1) (g : Function.Injective (run x))
    (m : ∀ i ∈ I, i ∉ omitted x L W) (d : ℕ → ℕ) :
    (∑ i ∈ I, band x W i (d i)) ≤ ((W:ℝ)+1)*cost L := by
  unfold band
  rw [sum_comm,show ((W:ℝ)+1)*cost L = ∑ _k ∈ range (W+1), cost L by simp]
  apply sum_le_sum
  intro k hk
  rw [←sum_filter]
  let A := I.filter fun i => k ≤ i
  let J := A.image fun i => i-k
  have h : ∀ t ∈ J, t ∉ bad x L := by
    intro t ht e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨a,v⟩ := mem_filter.mp hi
    exact m i a (mem_image.mpr ⟨(i-k,k),mem_product.mpr ⟨e,hk⟩,Nat.sub_add_cancel v⟩)
  have j : Set.InjOn (fun i : ℕ => i-k) A := by
    intro i hi t ht e
    have := (mem_filter.mp (show i ∈ A from hi)).2
    have := (mem_filter.mp (show t ∈ A from ht)).2
    dsimp at e
    omega
  apply le_trans _ (ShellRow.budget l o g h (fun t => d (t+k)-k))
  unfold J
  rw [sum_image j]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  rw [Nat.sub_add_cancel (mem_filter.mp hi).2]

theorem rank (l : 64 ≤ L) (o : x%2=1) (g : Function.Injective (run x))
    (m : count L*((W:ℝ)+1) < I.card) :
    ∃ i ∈ I, i ∉ omitted x L W ∧ ∀ j, band x W i j ≤ (((W:ℝ)+1)*cost L) / ((I.card:ℝ)-count L*((W:ℝ)+1)) := by
  classical
  let J := I \ omitted x L W
  have h : (I.card:ℝ)-count L*((W:ℝ)+1) ≤ J.card := by
    rw [sub_le_iff_le_add]
    have d : I.card ≤ J.card+(omitted x L W).card :=
      (card_le_card (show I ⊆ J ∪ omitted x L W by
        intro i hi
        by_cases s : i ∈ omitted x L W
        · exact mem_union.mpr (.inr s)
        exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hi,s⟩)))).trans (card_union_le ..)
    exact (Nat.cast_le.mpr d).trans (by
      rw [Nat.cast_add]
      exact add_le_add_right (card (by omega : 0<L) (by omega) g W) _)
  have t := sub_pos.mpr m
  have n := card_pos.mp (Nat.cast_pos.mp (t.trans_le h))
  by_contra! u
  have r : ∀ i ∈ J, ∃ j, (((W:ℝ)+1)*cost L) / ((I.card:ℝ)-count L*((W:ℝ)+1)) < band x W i j :=
    fun i hi => u i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  choose! d hd using r
  have z := (sum_lt_sum_of_nonempty n hd).trans_le
    (budget (I:=J) l o g (fun _ hi => (mem_sdiff.mp hi).2) d)
  rw [sum_const,nsmul_eq_mul] at z
  have c : 0 ≤ (((W:ℝ)+1)*cost L) := by
    have := NearMix.base_pos.trans_le NearMix.le_C
    have := ShellSharp.rate_pos
    have := ShellSum.nonneg
    unfold cost
    positivity
  have e := mul_le_mul_of_nonneg_right h (div_nonneg c t.le)
  rw [mul_div_cancel₀ _ t.ne'] at e
  exact z.not_ge e

theorem first (o : x%2=1) (W i j : ℕ) : f x i j ≤ band x W i j := by
  unfold band
  rw [sum_range_succ',if_pos (Nat.zero_le _),Nat.sub_zero,Nat.sub_zero,add_comm]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro k _
  split
  · exact UnitEntry.pos o _ _
  exact le_rfl

theorem split (W i j : ℕ) :
    band x (W+1) (i+1) (j+1) = f x (i+1) (j+1) + band x W i j := by
  unfold band
  rw [sum_range_succ',add_comm]
  simp

theorem step (x i j : ℕ) :
    v (j+1) (S^[i+1] x) ≤ f x (i+1) (j+1) + v j (S^[i] x) := by
  rw [f,sub_add_eq_add_sub]
  have a := mul_le_of_le_one_left (v_nonneg j (S^[i] x))
    (show w (S^[i] x) ≤ 1 from sub_le_self _ (by positivity))
  linarith only [a]

theorem early (o : x%2=1) (e : i ≤ W ∨ j ≤ W) :
    v j (S^[i] x) ≤ band x W i j := by
  induction W generalizing i j with
  | zero =>
    cases i with
    | zero => exact first o 0 0 j
    | succ i =>
      cases j with
      | zero => exact first o 0 (i+1) 0
      | succ j => omega
  | succ W ih =>
    cases i with
    | zero => exact first o (W+1) 0 j
    | succ i =>
      cases j with
      | zero => exact first o (W+1) (i+1) 0
      | succ j =>
        rw [split]
        exact (step ..).trans (add_le_add_right (ih (by omega)) _)

theorem later (a : W < i) (b : W < j) :
    v j (S^[i] x) ≤ band x W i j + v (j-(W+1)) (S^[i-(W+1)] x) := by
  induction W generalizing i j with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j => simpa [band] using step x i j
  | succ W ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [split,add_assoc,Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
        exact (step ..).trans (add_le_add_right (ih (by omega) (by omega)) _)

theorem value (l : 64 ≤ L) (o : x%2=1) (g : Function.Injective (run x))
    (m : count L*((W:ℝ)+1) < I.card) :
    ∃ i ∈ I, i ∉ omitted x L W ∧ ∀ j, i ≤ W ∨ j ≤ W →
      v j (S^[i] x) ≤ ((W:ℝ)+1)*cost L / ((I.card:ℝ)-count L*((W:ℝ)+1)) := by
  obtain ⟨t,h,e,d⟩ := rank l o g m
  exact ⟨t,h,e,fun j a => (early o a).trans (d j)⟩

#print axioms rank
#print axioms early
#print axioms later
#print axioms value
end
end ShellWindow
