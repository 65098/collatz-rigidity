import RootMix

/-! The factor from the number of shortcut clocks costs O(i), while
the sixth-power mixing error at square-root precision is O(i^(-3)). -/
namespace RootMix
open Finset UnitWord StreamEdge UnitBudgetWords UnitUniform
noncomputable section

def main (i : ℕ) := (10*(i:ℝ)+1) * (2*SyracuseSmooth.err (k i))
def loss (i : ℕ) := main i + (1/2:ℝ)^i
def base : ℝ := 2^6 + ∑' i, loss i
def C := base / delta

theorem positive (i : ℕ) : 0 ≤ main i := by
  unfold main SyracuseSmooth.err SyracuseSmooth.C
  positivity

theorem nonneg (i : ℕ) : 0 ≤ loss i := add_nonneg (positive i) (by positivity)

theorem major (i : ℕ) :
    main i ≤ (1408 * SyracuseSmooth.C) * (1/(i:ℝ)^2) := by
  by_cases z : i=0
  · simp [z,main,k,SyracuseSmooth.err]
  have p : 0 < k i := Nat.sqrt_pos.mpr (by omega)
  have u : (i:ℝ) ≤ 4*(k i:ℝ)^2 := by
    have a : i ≤ 4*(k i)^2 := by
      apply (Nat.lt_succ_sqrt' i).le.trans
      change (k i+1)^2 ≤ _
      nlinarith
    exact_mod_cast a
  have r : (0:ℝ) < i := by positivity
  have t : (0:ℝ) < k i := by positivity
  have b := pow_le_pow_left₀ r.le u 3
  have a : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have d : 0 ≤ SyracuseSmooth.C := by unfold SyracuseSmooth.C; positivity
  unfold main SyracuseSmooth.err
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right b d,
    mul_le_mul_of_nonneg_right a (show 0 ≤ SyracuseSmooth.C*(i:ℝ)^2 by positivity)]

theorem paid : Summable loss :=
  (Summable.of_nonneg_of_le positive major
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left _)).add
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem base_le : (2:ℝ)^6 ≤ base := le_add_of_nonneg_right (tsum_nonneg nonneg)
theorem base_pos : 0 < base := lt_of_lt_of_le (by positivity) base_le
theorem le_C : base ≤ C :=
  (le_div_iff₀ delta_pos).mpr (mul_le_of_le_one_right base_pos.le delta_le_one)

variable {y i : ℕ} {D : ℝ} {A : Finset (List ℕ)}

theorem shorten (a : admissible y (i+1) D A) :
    admissible y i D (A.image (List.take i)) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨len,p,s⟩ := a v hv
  refine ⟨List.length_take_of_le (by omega),fun z hz => p z (List.mem_of_mem_take hz),?_⟩
  intro j hj h
  rw [List.take_take,min_eq_left h]
  exact s j hj (by omega)

theorem clock (l : 4 ≤ i) : 1+k (i+1) ≤ i := by
  have d := Nat.sqrt_lt.mpr (show i+1 < i*i by nlinarith)
  unfold k
  omega

theorem advance (p : 0 ≤ D) (a : admissible y i D A) (l : 4 ≤ i) :
    op A (rho (1+k (i+1))) y ≤ op A (rho (k i)) y + loss i*(D+1) := by
  let test := fun w : List ℕ => w.sum ≤ 10*i
  have u := (abs_le.mp (mix (A:=A.filter test) (y:=y) p l (by
    intro w hw
    obtain ⟨m,t⟩ := mem_filter.mp hw
    obtain ⟨eq,_,s⟩ := a w m
    refine ⟨eq,t,?_⟩
    have b := s i l le_rfl
    rwa [List.take_of_length_le eq.le] at b))).2
  have v := RecordTail.general (A:=A.filter (fun w => ¬test w)) (clock l) (by
    intro w hw
    obtain ⟨m,t⟩ := mem_filter.mp hw
    exact ⟨(a w m).1,(a w m).2.1,lt_of_not_ge t⟩) y
  have s := UnitBudgetCut.subset (filter_subset test A) (k i) y
  have e := sum_filter_add_sum_filter_not A test (fun w => kernel w (rho (1+k (i+1))) y)
  have q := positive i
  unfold loss main at *
  unfold op at u v s ⊢
  linarith only [u,v,s,e,q,show 0 ≤ (1/2:ℝ)^i*D by positivity]

theorem partial_bound (p : 0 ≤ D) (a : admissible y i D A) :
    op A (rho (k i)) y ≤ (2^6 + ∑ j ∈ range i, loss j)*(D+1) := by
  induction i using Nat.strong_induction_on generalizing A with
  | h i ih =>
    by_cases l : i ≤ 4
    · have b : k i ≤ 2 := by unfold k; have := Nat.sqrt_lt.mpr (show i < 3*3 by omega); omega
      apply (UnitBudgetWords.bound (fun w hw => (a w hw).1) (k i) y).trans
      apply (PeriodAtom.bound ..).trans
      apply (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : k i + i ≤ 6)).trans
      have t := sum_nonneg (s:=range i) (fun j _ => nonneg j)
      exact (le_add_of_nonneg_right t).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    cases i with
    | zero => omega
    | succ i =>
      have t := prefix_bound (fun w hw => (a w hw).1) (k (i+1)) y
      rw [Nat.add_comm (k (i+1))] at t
      rw [sum_range_succ,←add_assoc,add_mul]
      exact t.trans ((advance p (shorten a) (by omega)).trans
        (add_le_add (ih i (by omega) (shorten a)) le_rfl))

theorem deep (p : 0 ≤ D) (a : admissible y i D A) :
    op A (rho (k i)) y ≤ base*(D+1) :=
  (partial_bound p a).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (paid.sum_le_tsum _ (fun j _ => nonneg j))) (by positivity))

theorem shallow (p : 0 ≤ D) (a : admissible y i D A) {n : ℕ} (t : 1 ≤ n) (l : n ≤ k i) :
    op A (rho n) y ≤ C*(D+1) := by
  unfold C
  rw [div_mul_eq_mul_div,le_div_iff₀ delta_pos,mul_comm]
  exact (RecordBound.raise A t l y).trans (deep p a)

theorem bound (p : 0 ≤ D) (a : admissible y i D A) : op A (rho 0) y ≤ C*(D+1) := by
  by_cases l : i ≤ 4
  · apply (UnitBudgetWords.bound (fun w hw => (a w hw).1) 0 y).trans
    apply (PeriodAtom.bound ..).trans
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : 0+i ≤ 6)).trans
      ((base_le.trans le_C).trans
        (le_mul_of_one_le_right (base_pos.le.trans le_C) (by linarith)))
  cases i with
  | zero => omega
  | succ i =>
    exact (prefix_bound (fun w hw => (a w hw).1) 0 y).trans
      (shallow p (shorten a) (by decide) (Nat.sqrt_pos.mpr (by omega)))

#print axioms paid
#print axioms advance
#print axioms deep
#print axioms bound
end
end RootMix
