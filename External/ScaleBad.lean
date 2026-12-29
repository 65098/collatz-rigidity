import ScaleLimit
namespace ScaleBad
open Finset Classical CrossScale NetBad NetGoal ScaleCount ScaleLog GateTest CollatzResearch Filter Topology
noncomputable section

def density := 2*F/D

theorem exactRate : Tendsto (fun N : ℕ => (badPrefix N:ℝ)/N) atTop (𝓝 density) := by
  have v := ScaleLimit.density NetBad.stable
  unfold ratio at v
  simpa only [NetBad.count,density,F] using v

theorem finiteRate : Tendsto (fun N : ℕ => ((MinDensity.failures N).card:ℝ)/N)
    atTop (𝓝 density) := by
  have y := exactRate.add MinDensity.residual
  simpa only [MinDensity.failureCount,Nat.add_sub_cancel_left,Nat.cast_add,add_div,add_zero] using y

theorem upper {k : ℕ} (p : 1 ≤ k) : density ≤ 2*U k/D := by
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (safe p) (by norm_num)) pos.le

theorem limit : Tendsto (fun k => 2*U k/D) atTop (𝓝 density) :=
  (NetGoal.limit.const_mul 2).div_const D

theorem positive (g : ∃ x, E x) : 0 < density :=
  div_pos (mul_pos (by norm_num) (NetBad.positive g)) pos

theorem criterion : density ≤ 0 ↔ ∀ x, 0<x → Converges x := by
  rw [←NetBad.equivalent,density,div_le_iff₀ pos]
  constructor <;> intro h <;> linarith
#print axioms criterion
end
end ScaleBad
