import RecordWindowCap
import PeriodMean

/-! Uniform approximation in depth, and the fixed finite-family criterion. -/
namespace RecordWindow
open Filter Topology PeriodBudget PeriodMoment CrossScale
noncomputable section

theorem decay : Tendsto fee atTop (𝓝 0) := by
  have u := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 999/1000)
    (by norm_num)
  simpa only [mul_zero] using u.const_mul (RecordBound.C*2000)

theorem uniform {e : ℝ} (p : 0<e) :
    ∀ᶠ M : ℕ in atTop, ∀ n : ℕ, 0 ≤ cost n - covered n M ∧
      cost n - covered n M < e*((n:ℝ)+1) := by
  obtain ⟨K,h⟩ := (decay.eventually (gt_mem_nhds (half_pos p))).exists
  filter_upwards [eventually_ge_atTop (2^(2*K):ℕ)] with M u n
  have b := approx (n:=n) u
  exact ⟨b.1,b.2.trans_lt (mul_lt_mul_of_pos_right (by linarith only [h]) (by positivity))⟩

def thin (f : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0<e → ∃ᶠ n : ℕ in atTop, f n < e*((n:ℝ)+1)

theorem equivalence : thin cost ↔ ∀ M, thin (fun n => covered n M) := by
  constructor
  · intro h M e p
    apply (h e p).mono
    intro n u
    have t : 0 ≤ cost n - covered n M := by
      rw [difference]
      exact Finset.sum_nonneg (fun y _ => PeriodCap.cap_nonneg (v_nonneg ..))
    exact (sub_nonneg.mp t).trans_lt u
  intro h e p
  obtain ⟨M,u⟩ := (uniform (half_pos p)).exists
  apply (h M _ (half_pos p)).mono
  intro n t
  linarith only [t,(u n).2]

theorem sparse (h : thin cost) : PeriodMean.sparse := by
  intro e p
  let t := min (e/2) 1
  have u : 0<t := lt_min (half_pos p) zero_lt_one
  apply ((h _ (show 0<t*e/4 by positivity)).and_eventually (eventually_ge_atTop 1)).mono
  rintro n ⟨l,r⟩ A a k
  have b := PeriodBudget.lower n (e/2)
  have d : (1:ℝ) ≤ n := by exact_mod_cast r
  have m : PeriodTail.tail n (e/2) < e/2*n := by
    apply lt_of_mul_lt_mul_left _ u.le
    apply b.trans_lt
    apply l.trans_le
    linarith only [mul_le_mul_of_nonneg_left d (mul_pos u p).le]
  exact (PeriodTail.split_bound (half_pos p).le a k).trans_lt (by linarith only [m])

theorem sufficient (h : ∀ M, thin (fun n => covered n M)) (c : PeriodScan.cycles) :
    ∀ x, 0<x → GateTest.Converges x :=
  PeriodMean.sufficient (sparse (equivalence.mpr h)) c

#print axioms uniform
#print axioms equivalence
#print axioms sufficient
end
end RecordWindow

