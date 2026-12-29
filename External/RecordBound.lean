import RecordMix
import RecordTail
import UnitUniform

/-! Uniform control for finite tables of inverse words satisfying only
the lower barrier on every prefix. No upper bound on the sum is imposed. -/
namespace RecordBound
open Finset UnitBudget UnitBudgetWords UnitBudgetPrice UnitWord StreamEdge UnitUniform
noncomputable section

def admissible (i : ℕ) (A : Finset (List ℕ)) : Prop :=
  ∀ w ∈ A, w.length = i ∧ (∀ z ∈ w, 0<z) ∧ slow 0 w

def loss (i : ℕ) := 4*price (charge 0) i + (1/2:ℝ)^i
def base : ℝ := 2^33 + ∑' i, loss i
def C := base / delta

theorem paid : Summable loss :=
  ((UnitBudgetPrice.paid (charge 0)).mul_left 4).add
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem nonneg (i : ℕ) : 0 ≤ loss i := by
  unfold loss price charge flat SyracuseSmooth.C
  positivity

theorem base_le : (2:ℝ)^33 ≤ base := le_add_of_nonneg_right (tsum_nonneg nonneg)

theorem base_pos : 0 < base := lt_of_lt_of_le (by positivity) base_le

theorem le_C : base ≤ C :=
  (le_div_iff₀ delta_pos).mpr (mul_le_of_le_one_right base_pos.le delta_le_one)

variable {i : ℕ} {A : Finset (List ℕ)}

theorem shorten (a : admissible (i+1) A) :
    admissible i (A.image (List.take i)) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨len,p,s⟩ := a v hv
  have b : i ≤ v.length := by omega
  refine ⟨List.length_take_of_le b,fun z hz => p z (List.mem_of_mem_take hz),?_⟩
  intro j hj
  rw [List.length_take_of_le b] at hj
  rw [List.take_take,min_eq_left hj]
  exact s j (hj.trans b)

theorem small (a : admissible i A) (l : i ≤ 32) (y : ℕ) :
    op A (rho (k i)) y ≤ (2:ℝ)^33 := by
  apply (UnitBudgetWords.bound (fun w hw => (a w hw).1) (k i) y).trans
  apply (PeriodAtom.bound ..).trans
  exact pow_le_pow_right₀ (by norm_num) (by unfold k; omega)

theorem raise (A : Finset (List ℕ)) {n m : ℕ} (p : 1 ≤ n) (l : n ≤ m) (y : ℕ) :
    delta * op A (rho n) y ≤ op A (rho m) y := by
  unfold op
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  unfold kernel
  split
  · rw [mul_left_comm]
    have u := UnitUniform.compare p (m-n) (endpoint y w)
    rw [Nat.add_sub_of_le l] at u
    exact mul_le_mul_of_nonneg_left u (factor_pos ..).le
  · simp

theorem advance (a : admissible i A) (l : 32 ≤ i) (y : ℕ) :
    op A (rho (1+k (i+1))) y ≤ op A (rho (k i)) y + loss i := by
  let p := fun w : List ℕ => w.sum ≤ 10*i
  have u := RecordMix.bound (A:=A.filter p) l (by
    intro w hw
    obtain ⟨m,t⟩ := mem_filter.mp hw
    exact ⟨(a w m).1,(a w m).2.2,t⟩) y
  have v := RecordTail.bound (A:=A.filter (fun w => ¬p w)) l (by
    intro w hw
    obtain ⟨m,t⟩ := mem_filter.mp hw
    exact ⟨(a w m).1,(a w m).2.1,lt_of_not_ge t⟩) y
  have s := UnitBudgetCut.subset (filter_subset p A) (k i) y
  have e := sum_filter_add_sum_filter_not A p (fun w => kernel w (rho (1+k (i+1))) y)
  unfold loss
  unfold op at u v s ⊢
  linarith only [u,v,s,e]

theorem partial_bound (a : admissible i A) (y : ℕ) :
    op A (rho (k i)) y ≤ 2^33 + ∑ j ∈ range i, loss j := by
  induction i generalizing A with
  | zero =>
    exact (small a (by decide) y).trans
      (le_add_of_nonneg_right (sum_nonneg (fun j _ => nonneg j)))
  | succ i ih =>
    by_cases l : 32 ≤ i
    · have t := prefix_bound (fun w hw => (a w hw).1) (k (i+1)) y
      rw [Nat.add_comm (k (i+1))] at t
      rw [sum_range_succ,←add_assoc]
      exact t.trans ((advance (shorten a) l y).trans (add_le_add (ih (shorten a)) le_rfl))
    exact (small a (by omega) y).trans
      (le_add_of_nonneg_right (sum_nonneg (fun j _ => nonneg j)))

theorem deep (a : admissible i A) (y : ℕ) : op A (rho (k i)) y ≤ base :=
  (partial_bound a y).trans (add_le_add le_rfl
    (paid.sum_le_tsum _ (fun j _ => nonneg j)))

theorem shallow (a : admissible i A) {n : ℕ} (p : 1 ≤ n) (l : n ≤ k i) (y : ℕ) :
    op A (rho n) y ≤ C := by
  apply (le_div_iff₀ delta_pos).mpr
  rw [mul_comm]
  exact (raise A p l y).trans (deep a y)

theorem bound (a : admissible i A) (y : ℕ) : op A (rho 0) y ≤ C := by
  by_cases l : i ≤ 32
  · refine le_trans (UnitBudgetWords.bound (fun w hw => (a w hw).1) 0 y) ?_
    exact (PeriodAtom.bound ..).trans
      ((pow_le_pow_right₀ (by norm_num) (by omega : 0+i ≤ 33)).trans (base_le.trans le_C))
  cases i with
  | zero => omega
  | succ i =>
    exact (prefix_bound (fun w hw => (a w hw).1) 0 y).trans
      (shallow (shorten a) (by decide) (by unfold k; omega) y)

#print axioms advance
#print axioms deep
#print axioms shallow
#print axioms bound
end
end RecordBound
