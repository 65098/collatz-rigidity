import FloorAtoms

/-! Collision probability of the finite labels converges to the sum
of the squared component masses. -/
namespace FloorLaw
open Finset Filter Topology GateTest
noncomputable section

theorem unit (y : ℕ) : mass y ≤ 1 :=
  (full.summable.le_tsum y (fun i _ => positive i)).trans full.tsum_eq.le

theorem μ_unit (h y : ℕ) : μ h y ≤ 1 :=
  ((prob h).summable.le_tsum y (fun i _ => nonneg h i)).trans (prob h).tsum_eq.le

theorem sqSum {f : ℕ → ℝ} (a : HasSum f 1) (p : ∀ i, 0≤f i) (b : ∀ i, f i ≤ 1) :
    Summable fun i => (f i)^2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => by rw [sq]; exact mul_le_of_le_one_right (p i) (b i)) a.summable

theorem squares : Summable fun y => (mass y)^2 := sqSum full positive unit

theorem collision :
    Tendsto (fun h => ∑' y, (μ h y)^2) atTop (𝓝 (∑' y, (mass y)^2)) := by
  have g := variation.const_mul 2
  rw [mul_zero] at g
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [g.eventually (gt_mem_nhds p)] with h t
  have a := sqSum (prob h) (nonneg h) (μ_unit h)
  have b := (((prob h).summable.sub full.summable).abs).mul_left (2:ℝ)
  rw [Real.dist_eq,←a.tsum_sub squares]
  apply lt_of_le_of_lt _ t
  rw [←tsum_mul_left]
  rw [←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm (a.sub squares).norm).trans
  simp_rw [Real.norm_eq_abs]
  apply Summable.tsum_le_tsum _ (a.sub squares).abs b
  intro y
  simp only [sq_sub_sq,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_of_nonneg (add_nonneg (nonneg h y) (positive y))]
  linarith [μ_unit h y,unit y]


theorem gap : mass 1*(1-mass 1) ≤ 1 - ∑' i, (mass i)^2 := by
  have p := full.summable.sub squares
  have z := p.le_tsum 1 (fun i _ => sub_nonneg.mpr
    (show (mass i)^2 ≤ mass i by rw [sq]; exact mul_le_of_le_one_right (positive i) (unit i)))
  rw [full.summable.tsum_sub squares,full.tsum_eq] at z
  exact le_trans (le_of_eq (by ring : mass 1*(1-mass 1) = mass 1 - (mass 1)^2)) z

theorem collision_iff : (∑' i, (mass i)^2) = 1 ↔ ∀ x, 0<x → Converges x := by
  rw [←criterion]
  constructor
  · intro e
    have q := gap
    rw [e,sub_self] at q
    have p := (support 1).mpr ⟨Nat.zero_lt_one,one⟩
    exact le_antisymm (unit 1) (le_of_not_gt
      (fun l => (mul_pos p (sub_pos.mpr l)).not_ge q))
  intro v
  have q := gap
  have u := squares.le_tsum 1 (fun _ _ => sq_nonneg _)
  rw [v] at q u
  linarith

#print axioms collision
#print axioms gap
#print axioms collision_iff
end
end FloorLaw
