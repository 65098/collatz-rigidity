import RimAP
namespace RimDilate
open Finset Classical CrossScale NetCount ScaleCount RimAP Filter Topology
noncomputable section
variable {P : ℕ → Prop} {z q c : ℕ}

theorem distribution (h : ∀ x, P (T x) ↔ P x) (l : z<q) :
    Tendsto (fun n => seq P q z n / (n:ℝ)) atTop (𝓝 (dens P)) := by
  have p := (Nat.zero_le _).trans_lt l
  have f := (ScaleLimit.density h).comp (ScaleStable.grow p)
  have g := (costZero.comp (ScaleStable.grow p)).const_mul (2*q*q:ℝ)
  rw [mul_zero] at g
  have a := f.sub g
  have b := f.add g
  rw [sub_zero] at a
  rw [add_zero] at b
  apply a.squeeze' b
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n u
    have y := abs_le.mp (gap h l n)
    simp only [Function.comp_def,ratio,Nat.cast_mul]
    field_simp
    linarith only [y.1,y.2]

theorem limit {b : ℕ → ℕ} (p : 0<c) (K : ℕ)
    (l : ∀ n, n ≤ c*(b n+K)) (r : ∀ n, c*b n ≤ n+c*K) :
    Tendsto (fun n => (b n:ℝ)/n) atTop (𝓝 (1/(c:ℝ))) := by
  have y : Tendsto (fun n : ℕ => (K:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have a := (tendsto_const_nhds (x:=(1:ℝ)/c)).sub y
  have g := (tendsto_const_nhds (x:=(1:ℝ)/c)).add y
  rw [sub_zero] at a
  rw [add_zero] at g
  apply a.squeeze' g
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n v
    have e : (n:ℝ) ≤ c*((b n:ℝ)+K) := by exact_mod_cast l n
    have d : (c:ℝ)*b n ≤ n+(c:ℝ)*K := by exact_mod_cast r n
    field_simp
    linarith

theorem sample (h : ∀ x, P (T x) ↔ P x) (s : z<q) {b : ℕ → ℕ} (p : 0<c) (K : ℕ)
    (l : ∀ n, n ≤ c*(b n+K)) (r : ∀ n, c*b n ≤ n+c*K) :
    Tendsto (fun n => seq P q z (b n)/(n:ℝ)) atTop (𝓝 (dens P/c)) := by
  have y : Tendsto b atTop atTop := by
    apply tendsto_atTop.mpr
    intro u
    filter_upwards [eventually_ge_atTop (c*(u+K))] with n v
    exact Nat.le_of_add_le_add_right (Nat.le_of_mul_le_mul_left (v.trans (l n)) p)
  have g := ((distribution h s).comp y).mul (limit p K l r)
  rw [mul_one_div] at g
  apply g.congr'
  filter_upwards [y.eventually (eventually_gt_atTop 0)] with n v
  simp only [Function.comp_def]
  rw [←mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
#print axioms sample
end
end RimDilate
