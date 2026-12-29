import NetMix

/-! Adapted from NetShift, NetAverage and NetMix. For a fixed observation
time all trajectories from a sufficiently high shell avoid the finite defect. -/
namespace EventualMix
open scoped Classical
open Finset CrossScale NetPeriod NetShift TimedShift Filter Topology NetAverage
noncomputable section
variable {P : ℕ → Prop} {n x t A B a b : ℕ} {f : ℕ → ℝ} {C : ℝ}

theorem high (h : ∀ᶠ x in atTop, P (T x) ↔ P x) (j : ℕ) :
    ∀ᶠ x in atTop, P (run x j) ↔ P x := by
  have v : Tendsto T atTop atTop := tendsto_atTop.2 fun m =>
    (eventually_ge_atTop (2*m)).mono fun x hx => by unfold T; split <;> omega
  induction j with
  | zero => exact Eventually.of_forall fun _ => Iff.rfl
  | succ j ih =>
    filter_upwards [v.eventually ih,h] with x u e
    rw [Nat.add_comm,Clock24.shifted]
    exact u.trans e

theorem changeBound (h : ∀ x ≥ n, P (run x t) ↔ P x) (p : 0<n) (l : n≤x) :
    |g P x - g P (x+1)| ≤ 1/(x:ℝ)-1/↑(x+1:ℕ)+2*(different t x (x+1):ℝ)/n := by
  have r : 0 < (x:ℝ) := by exact_mod_cast p.trans_le l
  have v : 1/↑(x+1:ℕ) ≤ 1/(x:ℝ) := one_div_le_one_div_of_le r (by push_cast;linarith)
  unfold different
  split
  next e =>
    have f : P x ↔ P (x+1) := by rw [←h x l,e,h _ (by omega)]
    simp only [g,f,Nat.cast_zero,mul_zero,zero_div,add_zero]
    split
    · exact (abs_of_nonneg (sub_nonneg.mpr v)).le
    simpa using sub_nonneg.mpr v
  apply (abs_sub _ _).trans
  rw [Nat.cast_one,mul_one]
  linarith only [v,weight (P:=P) p l,weight (P:=P) p (show n≤x+1 by omega),
    show (2:ℝ)/n = 1/n+1/n by ring]

theorem variation (h : ∀ x ≥ n, P (run x t) ↔ P x) (u : 2^t ≤ n) (a : n ≤ A) (l : A ≤ B)
    (b : B ≤ 6*n) :
    ∑ x ∈ Ico A B, |g P x-g P (x+1)| ≤ 1/(n:ℝ) + 24*FuseLimit.miss t (0,1) := by
  have p := (Nat.two_pow_pos _).trans_le u
  apply (sum_le_sum (fun x v => EventualMix.changeBound h p (a.trans (mem_Ico.mp v).1))).trans
  rw [sum_add_distrib,←sum_div,←mul_sum]
  apply add_le_add
  · have e := sum_Ico_sub (fun x => -(1/(x:ℝ))) l
    simp only [neg_sub_neg] at e
    rw [e]
    exact (sub_le_self _ (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast a))
  rw [div_le_iff₀ (by positivity)]
  linarith only [mismatch (A:=A) u b]
theorem summation (h : ∀ x ≥ n, P (run x t) ↔ P x) (q : 0 ≤ C) (w : ∀ x, |W f x| ≤ C)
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
    apply le_trans _ (mul_le_mul_of_nonneg_left (EventualMix.variation h u j l r) q)
    rw [mul_sum]
    exact sum_le_sum fun x _ => by
      rw [abs_mul];exact mul_le_mul_of_nonneg_right (w _) (abs_nonneg _)
  exact (add_le_add z y).trans (by exact le_of_eq (by ring))

theorem cancel (h : ∀ᶠ x in atTop, P (T x) ↔ P x) (e : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |W f x| ≤ C)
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
  obtain ⟨N,s⟩ := eventually_atTop.mp (high h t)
  filter_upwards [m.eventually_lt_const (half_pos v),eventually_ge_atTop (2^t),eventually_ge_atTop N] with n k u wN
  rw [Real.dist_eq,sub_zero]
  apply (EventualMix.summation (fun x hx => s x (wN.trans hx)) q w u (by simpa using Nat.mul_le_mul_right n j)
    (Nat.mul_le_mul_right n l) (Nat.mul_le_mul_right n r)).trans_lt
  exact (add_lt_add k d).trans_eq (add_halves ε)

theorem average {p : ℕ} (h : ∀ᶠ x in atTop, P (T x) ↔ P x)
    (e : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |W (centered f p) x| ≤ C)
    (j : 1 ≤ a) (l : a ≤ b) (r : b ≤ 6) :
    Tendsto (fun n : ℕ => (∑ x ∈ side P p (a*n) (b*n), f x / x) -
      H P (a*n) (b*n)/2) atTop (𝓝 0) := by
  apply (EventualMix.cancel h e j l r).congr'
  filter_upwards with n
  unfold side H
  rw [sum_filter,sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases s : P x <;> by_cases q : x%2=p <;> simp [g,centered,s,q] <;> ring
open StreamPush StreamClock StreamEdge StreamRare SyracuseSmooth
theorem half {a b p : ℕ} (h : ∀ᶠ x in atTop, P (T x) ↔ P x)
    (i : p ≤ 1) (j : 1 ≤ a) (l : a ≤ b) (r : b ≤ 6) :
    Tendsto (fun n : ℕ => amount (side P p (a*n) (b*n)) -
      H P (a*n) (b*n)/2) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε v
  have d := StreamCost.paid.tendsto_atTop_zero
  obtain ⟨m,y,z⟩ := ((eventually_ge_atTop 1).and (d.eventually_lt_const (half_pos v))).exists
  have e : 16*err m < ε/2 := by
    unfold StreamCost.price at z
    linarith only [z,show 0 ≤ err m by unfold err C;positivity,
      show 0 ≤ (3/16:ℝ)^m by positivity]
  have g := EventualMix.average h (NetPeriod.fixed m i) j l r
  filter_upwards [Metric.tendsto_nhds.mp g (ε/2) (half_pos v),eventually_ge_atTop (2^(8*m))] with n q w
  rw [Real.dist_eq,sub_zero] at q ⊢
  have c : side P p (a*n) (b*n) ⊆ Ico n (6*n) := by
    intro x t
    obtain ⟨s,k⟩ := mem_Ico.mp (mem_filter.mp t).1
    exact mem_Ico.mpr ⟨le_trans (by simpa using Nat.mul_le_mul_right n j) s,
      k.trans_le (Nat.mul_le_mul_right n r)⟩
  exact (abs_sub_le _ (∑ x ∈ side P p (a*n) (b*n), localMass m x) _).trans_lt
    ((add_lt_add ((NetMix.coarse y w c).trans_lt e) q).trans_eq (add_halves ε))
#print axioms EventualMix.average
#print axioms EventualMix.half
end
end EventualMix
