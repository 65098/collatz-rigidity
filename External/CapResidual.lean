import UnitWordResidual
import UnitBudgetJoin

/-! Uniform control of the residual after truncating a suffix, including
the case of an arbitrary finite list of admissible extensions. -/
namespace CapResidual
open Finset UnitWord UnitTail UnitBudgetWords UnitBudgetJoin StreamEdge
noncomputable section

def R (q l V y : ℕ) := rho (q+l) y - op (cube l V) (rho q) y

theorem nonneg (q l V y : ℕ) : 0 ≤ R q l V y :=
  sub_nonneg.mpr (UnitBudgetWords.bound (fun w hw => (cube_words l V w hw).1) q y)

theorem period (q l V : ℕ) : Function.Periodic (R q l V) (3^(q+l)) := by
  intro y
  have u : Function.Periodic (op (cube l V) (rho q)) (3^(q+l)) :=
    sum_period (cube_words l V) (rho_period q)
  rw [R,R,rho_period _ y,u y]

theorem average (q l V : ℕ) : mean (q+l) (R q l V) = 1-(1-(1/2:ℝ)^V)^l := by
  have u : mean (q+l) (op (cube l V) (rho q)) =
      mean q (rho q) * ∑ w ∈ cube l V, (1/2:ℝ)^w.sum :=
    sum_mean (cube_words l V) (rho_period q)
  unfold mean R
  rw [sum_sub_distrib,sub_div]
  change mean (q+l) (rho (q+l)) - mean (q+l) (op _ _) = _
  rw [rho_mean,u,rho_mean,one_mul,cube_mass]

theorem mean_le (q l V : ℕ) : mean (q+l) (R q l V) ≤ l*(1/2:ℝ)^V := by
  rw [average]
  have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=V)
  have t := one_add_mul_le_pow (show (-2:ℝ) ≤ -((1/2:ℝ)^V) by linarith) l
  rw [←sub_eq_add_neg] at t
  linarith only [t]

theorem cost {B i q l V : ℕ} {A : Finset (List ℕ)}
    (g : ∀ w ∈ A, w.length=i ∧ 10*w.sum ≤ 21*i+10*B ∧ slow B w)
    (r : 8*(q+l) ≤ i) (y : ℕ) :
    op A (R q l V) y ≤ fee B i * (l*(1/2:ℝ)^V) :=
  (estimate g r (period q l V) (nonneg q l V) y).trans
    (mul_le_mul_of_nonneg_left (mean_le q l V) (fee_pos ..).le)

theorem loss {A E P : Finset (List ℕ)} {m l V : ℕ}
    (pre : ∀ a ∈ P, a.length=m)
    (left : ∀ w ∈ A, w.length=m+l ∧ w.take m ∈ P)
    (keep : ∀ w ∈ A, w.drop m ∈ cube l V → w ∈ E) (q y : ℕ) :
    op A (rho q) y - op E (rho q) y ≤ op P (R q l V) y := by
  have le : op A (rho q) y - op E (rho q) y ≤ op (A \ E) (rho q) y := by
    have t := UnitBudgetCut.subset (show A ∩ E ⊆ E from inter_subset_right) q y
    have s := sum_sdiff (f:=fun w => kernel w (rho q) y)
      (show A ∩ E ⊆ A from inter_subset_left)
    rw [show A \ (A ∩ E) = A \ E by ext; simp] at s
    unfold op at *
    linarith only [t,s]
  apply le.trans
  rw [UnitBudgetJoin.group pre (fun w hw => (left w (mem_sdiff.mp hw).1).2)]
  apply sum_le_sum
  intro a ha
  let D := tails (A \ E) a
  have e (v) (hv : v ∈ D) := mem_sdiff.mp (mem_tails.mp hv)
  have len (v) (hv : v ∈ D) : v.length=l := by
    have t := (left _ (e v hv).1).1
    rw [List.length_append,pre a ha] at t
    omega
  have d : Disjoint D (cube l V) := by
    apply disjoint_left.mpr
    intro v hv hu
    apply (e v hv).2
    apply keep _ (e v hv).1
    rwa [←pre a ha,List.drop_left]
  have z := UnitBudgetWords.bound (d:=l) (A:=D ∪ cube l V) (by
    intro v hv
    exact (mem_union.mp hv).elim (len v) (fun h => (mem_cube.mp h).1)) q (endpoint y a)
  rw [op,sum_union d] at z
  by_cases h : legal y a
  · rw [kernel,kernel,if_pos h,if_pos h]
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr z) (factor_pos ..).le
  simp [kernel,h]

theorem fill {P : Finset (List ℕ)} {m l V : ℕ} (pre : P ⊆ cube m V) (q y : ℕ) :
    op P (rho (q+l)) y - op (cube (m+l) V) (rho q) y ≤ op P (R q l V) y := by
  let T := (cube (m+l) V).filter fun w => w.take m ∈ P
  have len (a) (ha : a ∈ P) := (mem_cube.mp (pre ha)).1
  apply le_trans (sub_le_sub_left
    (UnitBudgetCut.subset (show T ⊆ cube (m+l) V from filter_subset ..) q y) _)
  rw [UnitBudgetJoin.group len (fun w hw => (mem_filter.mp hw).2)]
  unfold op
  rw [←sum_sub_distrib]
  apply sum_le_sum
  intro a ha
  have sub : cube l V ⊆ tails T a := by
    intro w hw
    apply mem_tails.mpr
    apply mem_filter.mpr
    obtain ⟨la,pa⟩ := mem_cube.mp (pre ha)
    obtain ⟨lw,pw⟩ := mem_cube.mp hw
    refine ⟨mem_cube.mpr ⟨by simp [la,lw],fun z hz =>
      (List.mem_append.mp hz).elim (pa z) (pw z)⟩,?_⟩
    rwa [←la,List.take_left]
  have t := UnitBudgetCut.subset sub q (endpoint y a)
  by_cases h : legal y a
  · simp only [kernel,if_pos h,←mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left t _) (factor_pos ..).le
  simp [kernel,h]

#print axioms fill
#print axioms loss
#print axioms cost
#print axioms average
end
end CapResidual
