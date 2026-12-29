import ScaleStable

/-! Multiplicative smoothness for a label invariant outside a finite interval. -/
namespace EventualScale
open Finset Classical CrossScale NetCount ScaleCount Filter Topology
open TimedShift (different)
open ScaleStable (same grow prod power close)
variable {P : ℕ → Prop} {N x t d k : ℕ}

theorem stable (h : ∀ x ≥ N, P (T x) ↔ P x) (u : N*2^t ≤ x) :
    P (run x t) ↔ P x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ,←mul_assoc] at u
    have a : N*2^t ≤ T x := by unfold T; split <;> omega
    have b := Nat.le_mul_of_pos_right N (Nat.two_pow_pos t)
    rw [Nat.add_comm,Clock24.shifted]
    change P (run (T x) t) ↔ P x
    exact (ih a).trans (h x (by omega))

theorem change (h : ∀ x ≥ N, P (T x) ↔ P x) (u : N*2^t ≤ x) :
    |bit P x-bit P (x+1)| ≤ err t x := by
  unfold err different
  split
  next e =>
    have v : P x ↔ P (x+1) := by
      rw [←stable h u,e,stable h (show N*2^t≤x+1 by omega)]
    simp [bit,v]
  unfold bit
  split <;> split <;> norm_num

theorem even (h : ∀ x ≥ N, P (T x) ↔ P x) (u : N ≤ 2*x) :
    bit P (2*x) = bit P x := by
  have e : P (2*x) ↔ P x := by simpa [T] using (h _ u).symm
  simp only [bit,e]

theorem odd (h : ∀ x ≥ N, P (T x) ↔ P x) (u : N ≤ 2*x+1) :
    bit P (3*x+2) = bit P (2*x+1) := by
  have e := h _ u
  rw [show T (2*x+1)=3*x+2 by unfold T;split <;> omega] at e
  simp only [bit,e]

theorem drift (h : ∀ x ≥ N, P (T x) ↔ P x) (t n : ℕ) (u : N*2^t ≤ n) :
    |num P (2*n) - 2*num P n| ≤ cost t (2*n) + 2*(N*2^t:ℝ) ∧
    |num P (3*n) - 3*num P n| ≤ 2*cost t (3*n)+3*cost t (2*n) + 3*(N*2^t:ℝ) := by
  induction n,u using Nat.le_induction with
  | base =>
    have r := rangeBound P (N*2^t)
    have s := rangeBound P (2*(N*2^t))
    have q := rangeBound P (3*(N*2^t))
    have c (m : ℕ) : 0 ≤ cost t m := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    push_cast at r s q
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith only [r.1,r.2,s.1,s.2,q.1,q.2,c (2*(N*2^t)),c (3*(N*2^t))]
  | succ n u ih =>
    have w := Nat.le_mul_of_pos_right N (Nat.two_pow_pos t)
    have g := abs_le.mp (change h (show N*2^t ≤ 2*n by omega))
    have v := even (x:=n) h (by omega)
    have f := odd (x:=n) h (by omega)
    rw [v] at g
    have a := abs_le.mp (change h (show N*2^t ≤ 3*n by omega))
    have b := abs_le.mp (change h (show N*2^t ≤ 3*n+1 by omega))
    rw [show 3*n+1+1=3*n+2 by omega,f] at b
    have c : 0 ≤ err t (3*n+2) := Nat.cast_nonneg _
    have d : 0 ≤ err t (2*n+1) := Nat.cast_nonneg _
    have e : 0 ≤ err t (3*n) := Nat.cast_nonneg _
    obtain ⟨r,s⟩ := ih
    unfold cost at *
    constructor
    · rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,ScaleCount.succ,ScaleCount.succ,
        ScaleCount.succ,v,sum_range_succ,sum_range_succ]
      rw [abs_le] at r ⊢
      constructor <;> linarith only [r.1,r.2,g.1,g.2,d]
    rw [Nat.mul_succ,Nat.mul_succ,show 3*n+3=3*n+2+1 by omega,ScaleCount.succ,f,
      show 3*n+2=3*n+1+1 by omega,ScaleCount.succ,ScaleCount.succ,ScaleCount.succ,
      sum_range_succ,sum_range_succ,sum_range_succ,
      show 2*n+2=2*n+1+1 by omega,sum_range_succ,sum_range_succ]
    rw [abs_le] at s ⊢
    constructor <;> linarith only [s.1,s.2,g.1,g.2,a.1,a.2,b.1,b.2,c,d,e]

theorem step (h : ∀ᶠ x in atTop, P (T x) ↔ P x) (v : d=2 ∨ d=3) : same P d := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have l := (FuseLimit.limit (0,1)).const_mul 60
  rw [mul_zero] at l
  obtain ⟨N,f⟩ := eventually_atTop.1 h
  obtain ⟨t,a⟩ := (l.eventually_lt_const (half_pos p)).exists
  have m : Tendsto (fun n : ℕ => 3*((N:ℝ)*2^t)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2^t),eventually_ge_atTop (N*2^t),
    m.eventually_lt_const (half_pos p)] with n u w z
  have r := (Nat.two_pow_pos _).trans_le u
  have j : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have q : 0 < (d:ℝ) := by linarith
  have e : ratio P (d*n) - ratio P n =
      (num P (d*n)-d*num P n) / ((d:ℝ)*n) := by
    unfold ratio;push_cast;field_simp
  rw [Real.dist_eq,sub_zero,e,abs_div,abs_of_pos (by positivity : (0:ℝ)<d*n),div_lt_iff₀ (by positivity)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (Nat.cast_nonneg n) j) p.le)
  have b : |num P (d*n)-d*num P n| ≤ 60*n*FuseLimit.miss t (0,1)+3*((N:ℝ)*2^t) := by
    rcases v with rfl|rfl <;> push_cast
    · linarith only [(drift f t n w).1,show 0 ≤ (N:ℝ)*2^t by positivity,small u (Or.inl rfl : 2=2 ∨ 2=3),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (FuseLimit.pos t (0,1))]
    linarith only [(drift f t n w).2,small u (Or.inl rfl : 2=2 ∨ 2=3),
      small u (Or.inr rfl : 3=2 ∨ 3=3)]
  rw [div_lt_iff₀ (by positivity)] at z
  exact b.trans_lt (by linarith only [z,mul_lt_mul_of_pos_right a (by positivity : 0<(n:ℝ))])

theorem smooth (h : ∀ᶠ x in atTop, P (T x) ↔ P x) (u : ScaleRatio.good d) : same P d := by
  obtain ⟨i,j,rfl⟩ := u
  exact prod (by positivity) (power (by decide) (step h (Or.inl rfl)) i)
    (power (by decide) (step h (Or.inr rfl)) j)

theorem all (h : ∀ᶠ x in atTop, P (T x) ↔ P x) {k : ℕ} (p : 1≤k) : same P k := by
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
end EventualScale
#print axioms EventualScale.drift
#print axioms EventualScale.step
#print axioms EventualScale.all
