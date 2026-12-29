import RecordWindowLimit
import UnitCorrection

/-! Repetition, without choosing a particular cycle, is equivalent
to sublinearity of the complete capped mass. -/
namespace RecordWindow
open Finset Filter PeriodMoment PeriodBudget PeriodCap CrossScale Q1Retention UnitUniform
noncomputable section

def repeats : Prop := ∀ x : ℕ, 0 < x → ¬ Function.Injective (run x)
def small : Prop := ∀ e : ℝ, 0<e → ∀ᶠ n : ℕ in atTop, cost n < e*((n:ℝ)+1)

theorem orbit {x : ℕ} (r : ¬ Function.Injective (run x)) :
    ∃ H : ℕ, ∀ t, run x t ≤ H := by
  unfold Function.Injective at r
  push Not at r
  obtain ⟨i,j,e,d⟩ := r
  have u : ∃ a b, a<b ∧ run x a=run x b := by
    rcases lt_or_gt_of_ne d with l|l
    · exact ⟨i,j,l,e⟩
    exact ⟨j,i,l,e.symm⟩
  obtain ⟨a,b,l,f⟩ := u
  refine ⟨(range b).sup (run x),?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases p : t<b
    · exact le_sup (mem_range.mpr p)
    rw [show t=b+(t-b) by omega, Clock24.shifted,←f,←Clock24.shifted]
    exact ih _ (by omega)

theorem bounded (r : repeats) (M : ℕ) :
    ∃ H : ℕ, ∀ n : ℕ, D n M ⊆ range H := by
  have b : ∀ x : ℕ, 0<x → ∃ H : ℕ, ∀ t, run x t ≤ H :=
    fun x p => orbit (r x p)
  choose! f h using b
  refine ⟨(range M).sup f + 1,?_⟩
  intro n y hy
  obtain ⟨x,a,o,j,_,rfl⟩ := mem.mp hy
  obtain ⟨t,_,e⟩ := reach x (by omega) j
  rw [←e]
  exact mem_range.mpr (Nat.lt_succ_of_le ((h x (by omega) t).trans
    (le_sup (f:=f) (mem_range.mpr a))))

theorem finite_cost (r : repeats) (M : ℕ) :
    ∃ C : ℝ, ∀ n, covered n M ≤ C := by
  obtain ⟨H,h⟩ := bounded r M
  refine ⟨∑ y ∈ range H, (3*(y:ℝ)+1)/delta,?_⟩
  intro n
  have d := delta_pos
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show period n ∩ D n M ⊆ range H from inter_subset_right.trans (h n))
    (fun y _ _ => by positivity))
  apply sum_le_sum
  intro y _
  exact (mul_le_of_le_one_right (v_nonneg n y) (min_le_right ..)).trans
    (UnitCorrection.bound n y)

theorem small_of_repeats (r : repeats) : small := by
  intro e p
  obtain ⟨M,h⟩ := (uniform (half_pos p)).exists
  obtain ⟨C,b⟩ := finite_cost r M
  obtain ⟨N,t⟩ := exists_nat_gt (C/(e/2))
  filter_upwards [eventually_ge_atTop N] with n hn
  have u := (div_lt_iff₀ (half_pos p)).mp (t.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
  linarith only [(h n).2,u,b n,p]

theorem repeats_iff : repeats ↔ thin cost :=
  ⟨fun r e p => (small_of_repeats r e p).frequently,
    fun t _ p => PeriodMean.repeats (sparse t) p⟩

theorem small_iff : small ↔ repeats :=
  ⟨fun s => repeats_iff.mpr (fun e p => (s e p).frequently),small_of_repeats⟩

theorem fixed_iff : repeats ↔ ∀ M, thin (fun n => covered n M) :=
  repeats_iff.trans equivalence

#print axioms finite_cost
#print axioms small_iff
#print axioms fixed_iff
end
end RecordWindow

