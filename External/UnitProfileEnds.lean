import UnitProfileLimit

/-! The two ends of the time-shift profile: uniformly negligible at
negative infinity, but bounded below on nonnegative shifts for a unit. -/
namespace UnitProfile
open Finset PeriodMoment Q1Retention CrossScale Filter Topology
noncomputable section
variable {x : ℕ}

theorem negative (o : x%2=1) (h : Function.Injective (run x)) :
    Tendsto (profile x) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε p
  obtain ⟨i,u⟩ := ((error_limit o h).eventually (gt_mem_nhds p)).exists
  filter_upwards [eventually_le_atBot (-(i:ℤ)-1)] with a ha
  have e := estimate o h i a
  rw [row,if_neg (by omega),sub_zero] at e
  rw [Real.dist_eq,sub_zero]
  exact e.trans_lt u

theorem pointwise (o : x%2=1) (h : Function.Injective (run x)) (a : ℤ) :
    Tendsto (fun i => row x i a) atTop (𝓝 (profile x a)) :=
  (uniform o h).tendsto_at a

theorem nonneg (o : x%2=1) (h : Function.Injective (run x)) (a : ℤ) :
    0 ≤ profile x a := by
  apply ge_of_tendsto (pointwise o h a)
  filter_upwards with i
  unfold row
  split
  · exact v_nonneg ..
  · exact le_rfl

theorem positive (o : x%2=1) (h : Function.Injective (run x)) (u : x%3≠0)
    {a : ℤ} (p : 0 ≤ a) : UnitUniform.eta / x ≤ profile x a := by
  apply ge_of_tendsto (pointwise o h a)
  filter_upwards with i
  rw [row,if_pos (by omega)]
  exact UnitUniform.triangle o u (by omega)

#print axioms negative
#print axioms positive
end
end UnitProfile
