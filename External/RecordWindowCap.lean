import RecordWindow
import PeriodFlow
import PeriodCap

/-! Approximation of the capped moment by a finite union of actual paths.
Charge a*v everywhere, then only the positive excess of v over a. -/
namespace RecordWindow
open Finset PeriodMoment PeriodCap
noncomputable section

def covered (n M : ℕ) := ∑ y ∈ period n ∩ D n M, cap (v n y)

theorem point {u a : ℝ} (p : 0 ≤ u) (q : 0 ≤ a) :
    cap u ≤ a*u + (if a < u then u-a else 0) := by
  unfold cap
  split
  · next h =>
    have b := mul_le_mul_of_nonneg_left (min_le_left u 1) q
    have c := mul_le_mul_of_nonneg_left (min_le_right u 1) (sub_nonneg.mpr h.le)
    linarith only [b,c]
  · next h =>
    rw [add_zero,mul_comm a]
    exact mul_le_mul_of_nonneg_left ((min_le_left ..).trans (le_of_not_gt h)) p

theorem remainder {n M K : ℕ} (l : 2^(2*K) ≤ M) :
    (∑ y ∈ period n \ D n M, cap (v n y)) ≤ 2*fee K*((n:ℝ)+1) := by
  let U := period n \ D n M
  let A := U.filter (fun y => fee K < v n y)
  have sub : A ⊆ U := filter_subset _ _
  have s : U ⊆ period n := sdiff_subset
  have d : Disjoint A (D n M) := disjoint_left.mpr (fun _ h => (mem_sdiff.mp (sub h)).2)
  have b := bound (fun y hy => (mem_period.mp (s (sub hy))).2.2) d l
  have u : (∑ y ∈ U, v n y) ≤ (n:ℝ)+1 :=
    (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => v_nonneg ..)).trans (PeriodFlow.linear n)
  apply le_trans (sum_le_sum (s:=U) (fun y _ => point (v_nonneg n y) (fee_pos K).le))
  rw [sum_add_distrib,←mul_sum,←sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul]
  change fee K * (∑ y ∈ U, v n y) + ((∑ y ∈ A, v n y) - (A.card:ℝ)*fee K) ≤ _
  linarith only [b,mul_le_mul_of_nonneg_left u (fee_pos K).le]

theorem difference (n M : ℕ) :
    PeriodBudget.cost n - covered n M = ∑ y ∈ period n \ D n M, cap (v n y) := by
  have d : Disjoint (period n \ D n M) (period n ∩ D n M) :=
    disjoint_left.mpr (fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2)
  have e := sum_union (f:=fun y => cap (v n y)) d
  rw [show (period n \ D n M) ∪ (period n ∩ D n M) = period n by ext; simp; tauto] at e
  exact sub_eq_of_eq_add e

theorem approx {n M K : ℕ} (l : 2^(2*K) ≤ M) :
    0 ≤ PeriodBudget.cost n - covered n M ∧
    PeriodBudget.cost n - covered n M ≤ 2*fee K*((n:ℝ)+1) := by
  rw [difference]
  exact ⟨sum_nonneg (fun y _ => cap_nonneg (v_nonneg ..)),remainder l⟩

#print axioms approx
end
end RecordWindow

