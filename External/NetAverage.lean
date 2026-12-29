import NetShift
namespace NetAverage
open Finset Classical CrossScale NetPeriod NetShift Filter Topology
noncomputable section
variable {P : ℕ → Prop} {n t A B a b : ℕ} {f : ℕ → ℝ} {C : ℝ}

theorem summation (h : ∀ x, P (T x) ↔ P x) (q : 0 ≤ C) (w : ∀ x, |W f x| ≤ C)
    (u : 2^t ≤ n) (j : n ≤ A) (l : A ≤ B) (r : B ≤ 6*n) :
    |∑ x ∈ Ico A B, f x * g P x| ≤ 3*C/n + 24*C*FuseLimit.miss t (0,1) := by
  have p := (Nat.two_pow_pos _).trans_le u
  have e : ∑ x ∈ Ico A B, f x * g P x = (W f B*g P B - W f A*g P A) +
      ∑ x ∈ Ico A B, W f (x+1)*(g P x-g P (x+1)) := by
    rw [←sum_Ico_sub (fun x => W f x*g P x) l,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [show W f (x+1) = W f x+f x from sum_range_succ ..]
    ring
  have m (x : ℕ) (v : n≤x) : |W f x*g P x| ≤ C*(1/n) := by
    rw [abs_mul]
    exact mul_le_mul (w x) (weight p v) (abs_nonneg _) q
  rw [e]
  apply (abs_add_le ..).trans
  have z := (abs_sub _ _).trans (add_le_add (m B (j.trans l)) (m A j))
  have y : |∑ x ∈ Ico A B, W f (x+1)*(g P x-g P (x+1))| ≤
      C*(1/(n:ℝ) + 24*FuseLimit.miss t (0,1)) := by
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (variation h u j l r) q)
    rw [mul_sum]
    exact sum_le_sum fun x _ => by
      rw [abs_mul];exact mul_le_mul_of_nonneg_right (w _) (abs_nonneg _)
  exact (add_le_add z y).trans (by exact le_of_eq (by ring))

theorem cancel (h : ∀ x, P (T x) ↔ P x) (e : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |W f x| ≤ C)
    (j : 1 ≤ a) (l : a ≤ b) (r : b ≤ 6) :
    Tendsto (fun n : ℕ => ∑ x ∈ Ico (a*n) (b*n), f x * g P x) atTop (𝓝 0) := by
  obtain ⟨C,q,w⟩ := e
  apply Metric.tendsto_nhds.mpr
  intro ε v
  have y := (FuseLimit.limit (0,1)).const_mul (24*C)
  rw [mul_zero] at y
  obtain ⟨t,d⟩ := (y.eventually_lt_const (half_pos v)).exists
  have m : Tendsto (fun n : ℕ => 3*C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [m.eventually_lt_const (half_pos v),eventually_ge_atTop (2^t)] with n k u
  rw [Real.dist_eq,sub_zero]
  apply (summation h q w u (by simpa using Nat.mul_le_mul_right n j)
    (Nat.mul_le_mul_right n l) (Nat.mul_le_mul_right n r)).trans_lt
  exact (add_lt_add k d).trans_eq (add_halves ε)

def H (P : ℕ → Prop) (A B : ℕ) := ∑ x ∈ Ico A B, g P x
def side (P : ℕ → Prop) (p A B : ℕ) := (Ico A B).filter fun x => P x ∧ x%2=p

theorem average {p : ℕ} (h : ∀ x, P (T x) ↔ P x)
    (e : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |W (centered f p) x| ≤ C)
    (j : 1 ≤ a) (l : a ≤ b) (r : b ≤ 6) :
    Tendsto (fun n : ℕ => (∑ x ∈ side P p (a*n) (b*n), f x / x) -
      H P (a*n) (b*n)/2) atTop (𝓝 0) := by
  apply (cancel h e j l r).congr'
  filter_upwards with n
  unfold side H
  rw [sum_filter,sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases s : P x <;> by_cases q : x%2=p <;> simp [g,centered,s,q] <;> ring
#print axioms average
end
end NetAverage
