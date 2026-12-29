import NearMixPrice

/-! The last transition is charged once more on the shortened table.
Its positive depth allows comparison even when k L i vanishes. -/
namespace NearMix
open Finset UnitWord StreamEdge UnitBudgetWords UnitUniform
noncomputable section

variable {L y i : ℕ} {D : ℝ} {A : Finset (List ℕ)}

theorem shorten (a : admissible L y (i+1) D A) :
    admissible L y i D (A.image (List.take i)) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨len,p,s⟩ := a v hv
  refine ⟨List.length_take_of_le (by omega),fun z hz => p z (List.mem_of_mem_take hz),?_⟩
  intro j hj h
  rw [List.take_take,min_eq_left h]
  exact s j hj (by omega)

theorem clock (l : 0<L) (t : 1 ≤ i) : 1+k L (i+1) ≤ i := by
  have u : (i+1)/(16*L) < i :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<16*L)).mpr (by nlinarith)
  unfold k
  omega

theorem advance (l : 0<L) (p : 0 ≤ D) (a : admissible L y i D A) (t : 1 ≤ i) :
    op A (rho (1+k L (i+1))) y ≤ op A (rho (k L i)) y + loss L i*(D+1) := by
  let test := fun w : List ℕ => w.sum ≤ 10*i
  have u := (abs_le.mp (mix (A:=A.filter test) (L:=L) (i:=i) (y:=y) p (by
    intro w hw
    obtain ⟨m,v⟩ := mem_filter.mp hw
    obtain ⟨eq,_,s⟩ := a w m
    refine ⟨eq,v,?_⟩
    have b := s i t le_rfl
    rwa [List.take_of_length_le eq.le] at b))).2
  have v := RecordTail.general (A:=A.filter (fun w => ¬test w)) (clock l t) (by
    intro w hw
    obtain ⟨m,b⟩ := mem_filter.mp hw
    exact ⟨(a w m).1,(a w m).2.1,lt_of_not_ge b⟩) y
  have s := UnitBudgetCut.subset (filter_subset test A) (k L i) y
  have e := sum_filter_add_sum_filter_not A test (fun w => kernel w (rho (1+k L (i+1))) y)
  have d := mul_le_mul_of_nonneg_right (price l i) p
  unfold loss
  unfold op at u v s ⊢
  have q : 0 ≤ charge L i := mul_nonneg (by positivity) (row_nonneg _)
  linarith only [u,v,s,e,d,q,show 0 ≤ (1/2:ℝ)^i*D by positivity]

theorem start (l : 0<L) (p : 0 ≤ D) (a : admissible L y i D A) (t : i ≤ 1) :
    op A (rho (k L i)) y ≤ (2 + ∑ j ∈ range i, loss L j)*(D+1) := by
  have h : k L i=0 := Nat.div_eq_of_lt (by omega)
  have q := sum_nonneg (s:=range i) (fun j _ => nonneg L j)
  apply (UnitBudgetWords.bound (fun w hw => (a w hw).1) (k L i) y).trans
  apply (PeriodAtom.bound ..).trans
  have z := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k L i+i ≤ 1 by omega)
  rw [pow_one] at z
  exact z.trans ((le_add_of_nonneg_right q).trans (le_mul_of_one_le_right
    (by positivity) (by linarith)))

theorem both (l : 0<L) (p : 0 ≤ D) (a : admissible L y i D A) :
    op A (rho (k L i)) y ≤ (2 + ∑ j ∈ range i, loss L j)*(D+1) ∧
    delta * op A (rho 0) y ≤ (2 + ∑ j ∈ range i, loss L j)*(D+1) := by
  induction i using Nat.strong_induction_on generalizing A with
  | h i ih =>
    by_cases t : i ≤ 1
    · have b := start l p a t
      rw [show k L i=0 from Nat.div_eq_of_lt (by omega)] at b
      have u : 0 ≤ op A (rho 0) y := by
        apply sum_nonneg
        intro w _
        unfold kernel
        split
        · exact mul_nonneg (factor_pos ..).le (StreamEdge.pos ..)
        exact le_rfl
      exact ⟨start l p a t,(mul_le_of_le_one_left u delta_le_one).trans b⟩
    cases i with
    | zero => omega
    | succ i =>
      have b := (advance l p (shorten a) (by omega)).trans
        (add_le_add (ih i (by omega) (shorten a)).1 le_rfl)
      have u := prefix_bound (fun w hw => (a w hw).1) (k L (i+1)) y
      rw [Nat.add_comm (k L (i+1))] at u
      have v := prefix_bound (fun w hw => (a w hw).1) 0 y
      rw [sum_range_succ,←add_assoc,add_mul]
      exact ⟨u.trans b,(mul_le_mul_of_nonneg_left v delta_pos.le).trans
        ((RecordBound.raise _ (by decide) (Nat.le_add_right 1 (k L (i+1))) y).trans b)⟩

theorem bound (l : 0<L) (p : 0≤D) (a : admissible L y i D A) :
    op A (rho 0) y ≤ C*(D+1)*(L:ℝ)^2 := by
  have u := (both l p a).2.trans (mul_le_mul_of_nonneg_right (total l i) (by positivity))
  unfold C
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ delta_pos,mul_comm]
  exact u.trans_eq (by ring)

#print axioms advance
#print axioms both
#print axioms bound
end
end NearMix
