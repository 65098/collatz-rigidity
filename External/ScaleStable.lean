import ScaleRatio
namespace ScaleStable
open Finset Classical CrossScale NetCount ScaleCount Filter Topology
noncomputable section
variable {P : ℕ → Prop} {d k m n : ℕ}

def same (P : ℕ → Prop) (k : ℕ) :=
  Tendsto (fun n => ratio P (k*n) - ratio P n) atTop (𝓝 0)

theorem grow (p : 0<k) : Tendsto (fun n : ℕ => k*n) atTop atTop :=
  tendsto_atTop_mono (fun n => by simpa using Nat.mul_le_mul_right n p) tendsto_id

theorem step (h : ∀ x, P (T x) ↔ P x) (v : d=2 ∨ d=3) : same P d := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have l := (FuseLimit.limit (0,1)).const_mul 60
  rw [mul_zero] at l
  obtain ⟨t,a⟩ := (l.eventually_lt_const p).exists
  filter_upwards [eventually_ge_atTop (2^t)] with n u
  have r := (Nat.two_pow_pos _).trans_le u
  have j : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have q : 0 < (d:ℝ) := by linarith
  have e : ratio P (d*n) - ratio P n =
      (num P (d*n)-d*num P n) / ((d:ℝ)*n) := by
    unfold ratio;push_cast;field_simp
  rw [Real.dist_eq,sub_zero,e,abs_div,abs_of_pos (by positivity : (0:ℝ)<d*n),div_lt_iff₀ (by positivity)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (Nat.cast_nonneg n) j) p.le)
  have b : |num P (d*n)-d*num P n| ≤ 60*n*FuseLimit.miss t (0,1) := by
    rcases v with rfl|rfl <;> push_cast
    · linarith only [two h t n,small u (Or.inl rfl : 2=2 ∨ 2=3),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (FuseLimit.pos t (0,1))]
    linarith only [three h t n,small u (Or.inl rfl : 2=2 ∨ 2=3),
      small u (Or.inr rfl : 3=2 ∨ 3=3)]
  exact b.trans_lt (by linarith only [mul_lt_mul_of_pos_right a (by positivity : 0<(n:ℝ))])

theorem prod (p : 0<k) (a : same P d) (b : same P k) : same P (d*k) := by
  have g := (a.comp (grow p)).add b
  simpa only [same,Function.comp_def,mul_assoc,sub_add_sub_cancel,add_zero] using g

theorem power (p : 0<d) (a : same P d) (m : ℕ) : same P (d^m) := by
  induction m with
  | zero => simp [same]
  | succ m ih => rw [pow_succ];exact prod p ih a

theorem smooth (h : ∀ x, P (T x) ↔ P x) (u : ScaleRatio.good d) : same P d := by
  obtain ⟨i,j,rfl⟩ := u
  exact prod (by positivity) (power (by decide) (step h (Or.inl rfl)) i)
    (power (by decide) (step h (Or.inr rfl)) j)

theorem close {ε : ℝ} (p : 0<m) (a : m ≤ n) (w : ↑(n-m:ℕ) ≤ ε*(m:ℝ)) :
    |ratio P m - ratio P n| ≤ ε := by
  have v := pad P a
  have y := rangeBound P m
  have b := p.trans_le a
  rw [Nat.cast_sub a] at w v
  have c : (m:ℝ) ≤ n := by exact_mod_cast a
  unfold ratio
  rw [div_sub_div _ _ (by positivity : (m:ℝ)≠0) (by positivity : (n:ℝ)≠0),abs_div,abs_of_pos (by positivity : 0<(m:ℝ)*n),
    div_le_iff₀ (by positivity),abs_le]
  have d := mul_le_mul_of_nonneg_right (w.trans (mul_le_mul_of_nonneg_left c
    (nonneg_of_mul_nonneg_left ((sub_nonneg.mpr c).trans w) (by positivity)))) (Nat.cast_nonneg m)
  constructor <;> linarith only [d,mul_le_mul_of_nonneg_left v.1 (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left v.2 (Nat.cast_nonneg (α:=ℝ) m),
    mul_nonneg y.1 (sub_nonneg.mpr c),mul_le_mul_of_nonneg_right y.2 (sub_nonneg.mpr c)]

theorem all (h : ∀ x, P (T x) ↔ P x) (p : 1≤k) : same P k := by
  apply Metric.tendsto_nhds.mpr
  intro ε v
  obtain ⟨x,y,a,b,g,l⟩ := ScaleRatio.approx (show 0<ε/3 by positivity) p
  have u := Metric.tendsto_nhds.mp (smooth h a) (ε/3) (by positivity)
  have w := Metric.tendsto_nhds.mp ((smooth h b).comp (grow p)) (ε/3) (by positivity)
  filter_upwards [u,w,eventually_gt_atTop 0] with n r s z
  have t := ScaleRatio.pos a
  have q : ↑(k*y*n-x*n:ℕ) ≤ ε/3*↑(x*n:ℕ) := by
    rw [←Nat.sub_mul,Nat.cast_mul,Nat.cast_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right l (by positivity)
  have i := close (P:=P) (Nat.mul_pos t z) (Nat.mul_le_mul_right n g) q
  simp only [Function.comp_def,Real.dist_eq,sub_zero,abs_lt] at r s ⊢
  rw [mul_comm k y,mul_assoc,abs_le] at i
  constructor <;> linarith
#print axioms all
end
end ScaleStable
