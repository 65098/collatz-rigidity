import PeriodCap
import PeriodLedger
import PeriodAtom

/-! The clipped energy is equivalent to sparse mass. Only the signed internal
increment can contribute on the linear scale. -/
namespace PeriodDrift
open Finset Filter PeriodMoment PeriodLedger PeriodCap PeriodCollision
noncomputable section

def drift (n : ℕ) := merge cap n - loss cap n
def cumulative (N : ℕ) := ∑ n ∈ range N, drift n

theorem injection (n : ℕ) :
    0 ≤ edge cap n ∧ edge cap n ≤ (2/3:ℝ)^n := by
  constructor
  · exact sum_nonneg (fun _ _ => cap_nonneg (v_nonneg _ _))
  apply le_trans _ (PeriodAtom.outer_energy n)
  apply sum_le_sum
  intro y _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (v_nonneg _ _)

theorem bounded (N : ℕ) :
    0 ≤ (∑ n ∈ range N, edge cap (n+1)) ∧
    (∑ n ∈ range N, edge cap (n+1)) ≤ 2 := by
  refine ⟨sum_nonneg (fun n _ => (injection (n+1)).1), ?_⟩
  suffices (∑ n ∈ range N, edge cap (n+1)) ≤ 2 - 2*(2/3:ℝ)^N from
    this.trans (sub_le_self _ (by positivity))
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have h := (injection (n+1)).2
    rw [pow_succ] at h
    linarith only [ih,h]

theorem gap (N : ℕ) :
    cumulative N + 1 ≤ PeriodBudget.cost N ∧ PeriodBudget.cost N ≤ cumulative N + 3 := by
  have t := telescope cap (by simp [cap]) N
  have init : total cap 0 = 1 := by
    have u : period 0 = {1} := by decide
    have a := PeriodResidue.total 0
    rw [u, sum_singleton, pow_zero] at a
    simp [total,u,cap,v,a]
  change total cap N = total cap 0 + cumulative N + _ at t
  change cumulative N + 1 ≤ total cap N ∧ total cap N ≤ cumulative N + 3
  constructor <;> linarith only [init,t,(bounded N).1,(bounded N).2]

theorem criterion {d : ℕ → ℕ} (g : Tendsto d atTop atTop) :
    (∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, PeriodTail.small (d i) e) ↔
    (∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, cumulative (d i) < e * d i) := by
  rw [PeriodFlow.criterion g]
  constructor
  · intro h e p
    filter_upwards [h e p] with i hi
    linarith only [hi,(gap (d i)).1]
  intro h e p
  have a : Tendsto (fun i => (d i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g
  filter_upwards [h (e/2) (half_pos p), a.eventually (eventually_gt_atTop (6/e))] with i hi u
  have w := (div_lt_iff₀ p).mp u
  linarith only [hi,w,(gap (d i)).2]

#print axioms injection
#print axioms bounded
#print axioms gap
#print axioms criterion
end
end PeriodDrift
