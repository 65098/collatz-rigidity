import ScaleStable
namespace ScaleLog
open Finset Classical Filter Topology
noncomputable section
def D := Real.log (4/3)
def low (k : ℕ) := ∑ i ∈ Ico (3*k) (4*k), (1:ℝ)/↑(i+1:ℕ)
def high (k : ℕ) := ∑ i ∈ Ico (3*k) (4*k), (1:ℝ)/i

theorem pos : 0<D := Real.log_pos (by norm_num)

theorem left : Tendsto low atTop (𝓝 D) := by
  have t := Real.tendsto_harmonic_sub_log
  have l := ((t.comp (ScaleStable.grow (by decide : 0<4))).sub
    (t.comp (ScaleStable.grow (by decide : 0<3)))).add_const D
  rw [sub_self,zero_add] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with k v
  have e : D = Real.log ↑(4*k:ℕ) - Real.log ↑(3*k:ℕ) := by
    rw [←Real.log_div (by positivity) (by positivity)]
    unfold D
    congr 1
    push_cast;field_simp
  have y (n : ℕ) : (harmonic n:ℝ) = ∑ i ∈ range n, (1:ℝ)/↑(i+1:ℕ) := by
    unfold harmonic
    simp [one_div]
  simp only [Function.comp_def,low,sum_Ico_eq_sub _ (show 3*k ≤ 4*k by omega),e,y]
  ring

theorem right : Tendsto high atTop (𝓝 D) := by
  have t : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have v := left.sub ((t.comp (ScaleStable.grow (by decide : 0<4))).sub
    (t.comp (ScaleStable.grow (by decide : 0<3))))
  rw [sub_zero,sub_zero] at v
  apply v.congr'
  filter_upwards with k
  have u := sum_Ico_sub (fun i : ℕ => (1:ℝ)/i) (show 3*k≤4*k by omega)
  rw [sum_sub_distrib] at u
  simp only [Function.comp_def,low,high]
  linarith only [u]
#print axioms right
end
end ScaleLog
