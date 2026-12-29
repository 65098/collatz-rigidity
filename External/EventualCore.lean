import FloorLaw

/-! Adapt ScaleBlock and ScaleLimit to the two limiting hypotheses.
No invariance is required in this intermediate statement. -/
namespace EventualCore
open Finset CrossScale NetCount NetAverage ScaleCount ScaleBlock Filter Topology Q3ShellCount
open scoped Classical
noncomputable section
variable {P : ℕ → Prop} {i k : ℕ} {d : ℕ → ℕ} {a c : ℝ}

theorem single (h : ∀ i : ℕ, 0 < i → ScaleStable.same P i) (u : Tendsto d atTop atTop)
    (v : Tendsto (fun n => ratio P (d n)) atTop (𝓝 a)) (p : 0 < i) :
    Tendsto (fun j => num P (i*d j)/d j) atTop (𝓝 (i*a)) := by
  have e := (((h i p).comp u).add v).const_mul (i:ℝ)
  rw [zero_add] at e
  apply e.congr'
  filter_upwards [u.eventually (eventually_gt_atTop 0)] with j l
  simp only [Function.comp_def,sub_add_cancel,ratio,Nat.cast_mul]
  field_simp

theorem unit (h : ∀ i : ℕ, 0 < i → ScaleStable.same P i) (u : Tendsto d atTop atTop)
    (v : Tendsto (fun n => ratio P (d n)) atTop (𝓝 a)) (p : 0 < i) :
    Tendsto (fun j => block P i (d j)) atTop (𝓝 a) := by
  have l := (single h u v (Nat.succ_pos i)).sub (single h u v p)
  rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_left] at l
  simpa only [block,sub_div] using l

theorem trap (h : ∀ i : ℕ, 0 < i → ScaleStable.same P i)
    (f : Tendsto (fun n : ℕ => H P (3*n) (4*n)) atTop (𝓝 (2*c))) (u : Tendsto d atTop atTop)
    (v : Tendsto (fun n => ratio P (d n)) atTop (𝓝 a)) (p : 0<k) :
    a*ScaleLog.low k ≤ 2*c ∧ 2*c ≤ a*ScaleLog.high k := by
  let S := Ico (3*k) (4*k)
  have e (i) (w : i ∈ S) : 0 < i := lt_of_lt_of_le (by omega) (mem_Ico.mp w).1
  have g := (f).comp ((ScaleStable.grow p).comp u)
  have l : Tendsto (fun j => ∑ i ∈ S, block P i (d j)/↑(i+1:ℕ)) atTop (𝓝 (a*ScaleLog.low k)) := by
    rw [ScaleLog.low,mul_sum]
    apply tendsto_finset_sum
    intro i w
    simpa only [mul_one_div] using (EventualCore.unit h u v (e i w)).div_const (↑(i+1:ℕ):ℝ)
  have r : Tendsto (fun j => ∑ i ∈ S, block P i (d j)/i) atTop (𝓝 (a*ScaleLog.high k)) := by
    rw [ScaleLog.high,mul_sum]
    apply tendsto_finset_sum
    intro i w
    simpa only [mul_one_div] using (EventualCore.unit h u v (e i w)).div_const (i:ℝ)
  constructor
  · apply le_of_tendsto_of_tendsto l g
    filter_upwards [u.eventually (eventually_gt_atTop 0)] with j z
    simp only [Function.comp_def];rw [←partition]
    exact sum_le_sum fun i w => (ScaleBlock.compare P (e i w) z).1
  apply le_of_tendsto_of_tendsto g r
  filter_upwards [u.eventually (eventually_gt_atTop 0)] with j z
  simp only [Function.comp_def];rw [←partition]
  exact sum_le_sum fun i w => (ScaleBlock.compare P (e i w) z).2

theorem unique (h : ∀ i : ℕ, 0 < i → ScaleStable.same P i)
    (f : Tendsto (fun n : ℕ => H P (3*n) (4*n)) atTop (𝓝 (2*c))) (u : Tendsto d atTop atTop)
    (v : Tendsto (fun n => ratio P (d n)) atTop (𝓝 a)) : a = 2*c/ScaleLog.D := by
  rw [eq_div_iff ScaleLog.pos.ne']
  apply le_antisymm
  · apply le_of_tendsto (ScaleLog.left.const_mul a)
    filter_upwards [eventually_gt_atTop 0] with k p
    exact (trap h f u v p).1
  apply ge_of_tendsto (ScaleLog.right.const_mul a)
  filter_upwards [eventually_gt_atTop 0] with k p
  exact (trap h f u v p).2

theorem density (h : ∀ i : ℕ, 0 < i → ScaleStable.same P i)
    (f : Tendsto (fun n : ℕ => H P (3*n) (4*n)) atTop (𝓝 (2*c))) :
    Tendsto (ratio P) atTop (𝓝 (2*c/ScaleLog.D)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  by_contra fail
  obtain ⟨d,w,g⟩ := extraction_of_frequently_atTop
    (show ∃ᶠ n in atTop, ¬dist (ratio P n) (2*c/ScaleLog.D) < ε by
      intro a;exact fail (a.mono fun _ b => not_not.mp b))
  obtain ⟨a,_,φ,s,t⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun i => ratio P (d i)) (fun _ => ScaleCount.unit ..)
  have e := unique (d:=d ∘ φ) h f (w.tendsto_atTop.comp s.tendsto_atTop) t
  rw [e] at t
  obtain ⟨i,q⟩ := (Metric.tendsto_nhds.mp t ε p).exists
  exact g (φ i) q
theorem shell (a : Tendsto (ratio P) atTop (𝓝 c)) :
    Tendsto (FloorLaw.freq P) atTop (𝓝 (c)) := by
  have g : Tendsto (fun h : ℕ => 2^h : ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 (fun n => (eventually_ge_atTop n).mono fun _ e => e.trans Nat.lt_two_pow_self.le)
  have t := (a).comp g
  have u := ((t.comp (tendsto_add_atTop_nat 1)).const_mul 2).sub t
  rw [show 2*c - c = c
    by ring] at u
  apply u.congr'
  filter_upwards with h
  simp only [Function.comp_apply,ScaleCount.ratio,FloorLaw.freq,box]
  rw [←NetCount.split P (show 2^h ≤ (2:ℕ)^(h+1) from
    Nat.pow_le_pow_right (by decide) (by omega))]
  push_cast
  field_simp
  ring

#print axioms density
#print axioms shell
end
end EventualCore
