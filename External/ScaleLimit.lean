import ScaleBlock
namespace ScaleLimit
open Finset Classical CrossScale NetCount NetAverage NetSum ScaleCount ScaleBlock Filter Topology
noncomputable section
variable {P : ℕ → Prop} {k : ℕ} {d : ℕ → ℕ} {a : ℝ}

theorem trap (h : ∀ x, P (T x) ↔ P x) (u : Tendsto d atTop atTop)
    (v : Tendsto (fun n => ratio P (d n)) atTop (𝓝 a)) (p : 0<k) :
    a*ScaleLog.low k ≤ 2*net P ∧ 2*net P ≤ a*ScaleLog.high k := by
  let S := Ico (3*k) (4*k)
  have e (i) (w : i ∈ S) : 0 < i := lt_of_lt_of_le (by omega) (mem_Ico.mp w).1
  have g := (NetCut.harmonic h).comp ((ScaleStable.grow p).comp u)
  have l : Tendsto (fun j => ∑ i ∈ S, block P i (d j)/↑(i+1:ℕ)) atTop (𝓝 (a*ScaleLog.low k)) := by
    rw [ScaleLog.low,mul_sum]
    apply tendsto_finset_sum
    intro i w
    simpa only [mul_one_div] using (ScaleBlock.unit h u v (e i w)).div_const (↑(i+1:ℕ):ℝ)
  have r : Tendsto (fun j => ∑ i ∈ S, block P i (d j)/i) atTop (𝓝 (a*ScaleLog.high k)) := by
    rw [ScaleLog.high,mul_sum]
    apply tendsto_finset_sum
    intro i w
    simpa only [mul_one_div] using (ScaleBlock.unit h u v (e i w)).div_const (i:ℝ)
  constructor
  · apply le_of_tendsto_of_tendsto l g
    filter_upwards [u.eventually (eventually_gt_atTop 0)] with j z
    simp only [Function.comp_def];rw [←partition]
    exact sum_le_sum fun i w => (ScaleBlock.compare P (e i w) z).1
  apply le_of_tendsto_of_tendsto g r
  filter_upwards [u.eventually (eventually_gt_atTop 0)] with j z
  simp only [Function.comp_def];rw [←partition]
  exact sum_le_sum fun i w => (ScaleBlock.compare P (e i w) z).2

theorem unique (h : ∀ x, P (T x) ↔ P x) (u : Tendsto d atTop atTop)
    (v : Tendsto (fun n => ratio P (d n)) atTop (𝓝 a)) : a = 2*net P/ScaleLog.D := by
  rw [eq_div_iff ScaleLog.pos.ne']
  apply le_antisymm
  · apply le_of_tendsto (ScaleLog.left.const_mul a)
    filter_upwards [eventually_gt_atTop 0] with k p
    exact (trap h u v p).1
  apply ge_of_tendsto (ScaleLog.right.const_mul a)
  filter_upwards [eventually_gt_atTop 0] with k p
  exact (trap h u v p).2

theorem density (h : ∀ x, P (T x) ↔ P x) :
    Tendsto (ratio P) atTop (𝓝 (2*net P/ScaleLog.D)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  by_contra f
  obtain ⟨d,w,g⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ n in atTop, ¬dist (ratio P n) (2*net P/ScaleLog.D) < ε by
      intro a;exact f (a.mono fun _ b => not_not.mp b))
  obtain ⟨a,_,φ,s,t⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun i => ratio P (d i)) (fun _ => ScaleCount.unit ..)
  have e := unique (d:=d ∘ φ) h (w.tendsto_atTop.comp s.tendsto_atTop) t
  rw [e] at t
  obtain ⟨i,q⟩ := (Metric.tendsto_nhds.mp t ε p).exists
  exact g (φ i) q
#print axioms density
end
end ScaleLimit
