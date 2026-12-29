import UnitProfile

/-! Uniform limit of the unnormalised profile, with one error term for
the omitted incoming rows and one for the remaining weight loss. -/
namespace UnitProfile
open Finset PeriodMoment PeriodPropagation Q1Retention CrossScale Filter Topology
noncomputable section
variable {x : ℕ}

def mass (x : ℕ) (a : ℤ) := ∑' i, source x i a
def retention (x : ℕ) := ⨅ i, weight x i
def profile (x : ℕ) (a : ℤ) := retention x * mass x a
def tail (x i : ℕ) := ∑' k, bound x (k+i)
def error (x i : ℕ) :=
  |retention x - weight x i| * (∑' k, bound x k) + tail x (i+1)

theorem retained_limit (o : x%2=1) (h : Function.Injective (run x)) :
    Tendsto (weight x) atTop (𝓝 (retention x)) := by
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro i
    rw [show weight x (i+1) = weight x i * w (S^[i] x) from prod_range_succ _ _]
    exact mul_le_of_le_one_right (saved_pos.le.trans (UnitEntryBudget.bounds o h i).1)
      (sub_le_self _ (by positivity))
  · refine ⟨saved,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (UnitEntryBudget.bounds o h i).1

theorem source_tail (o : x%2=1) (h : Function.Injective (run x)) (i : ℕ) (a : ℤ) :
    |∑' k, source x (k+i) a| ≤ tail x i := by
  rw [abs_of_nonneg (tsum_nonneg fun k => (control o h (k+i) a).1)]
  exact ((summable_nat_add_iff i).mpr (inputs o h a)).tsum_le_tsum
    (fun k => (control o h (k+i) a).2) ((summable_nat_add_iff i).mpr (budget o h))

theorem normalized (o : x%2=1) (h : Function.Injective (run x)) (i : ℕ) (a : ℤ) :
    |mass x a - row x i a / weight x i| ≤ tail x (i+1) := by
  rw [mass,decompose o h,← (inputs o h a).sum_add_tsum_nat_add (i+1),add_sub_cancel_left]
  exact source_tail o h (i+1) a

theorem estimate (o : x%2=1) (h : Function.Injective (run x)) (i : ℕ) (a : ℤ) :
    |profile x a - row x i a| ≤ error x i := by
  obtain ⟨p,u⟩ := UnitEntryBudget.bounds o h i
  have w := saved_pos.trans_le p
  have m : |mass x a| ≤ ∑' k, bound x k := source_tail o h 0 a
  have e : profile x a - row x i a = (retention x - weight x i) * mass x a +
      weight x i * (mass x a - row x i a / weight x i) := by
    unfold profile
    field_simp
    ring
  rw [e]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos w]
  exact add_le_add (mul_le_mul_of_nonneg_left m (abs_nonneg _))
    ((mul_le_of_le_one_left (abs_nonneg _) u).trans (normalized o h i a))

theorem error_limit (o : x%2=1) (h : Function.Injective (run x)) :
    Tendsto (error x) atTop (𝓝 0) := by
  have a := ((tendsto_const_nhds (x:=retention x)).sub (retained_limit o h)).abs.mul_const
    (∑' k, bound x k)
  have b := (tendsto_sum_nat_add (bound x)).comp (tendsto_add_atTop_nat 1)
  simpa only [sub_self,abs_zero,zero_mul,add_zero] using a.add b

theorem uniform (o : x%2=1) (h : Function.Injective (run x)) :
    TendstoUniformly (row x) (profile x) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε p
  filter_upwards [(error_limit o h).eventually (gt_mem_nhds p)] with i hi a
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (estimate o h i a) hi

#print axioms normalized
#print axioms estimate
#print axioms uniform
end
end UnitProfile
