import ShellRank

/-! Uniform critical rank decay, in integer powers to avoid any
choice of real logarithm or fractional powers at zero. -/
namespace ShellRankLimit
open Finset Filter Topology UnitEntry CrossScale ShellInput
open ShellSharp (rate rate_pos)
noncomputable section

variable {L x : ℕ} {I : Finset ℕ} {m ε : ℝ}

def beta : ℝ := rate*(rate/2)^19
def major (L : ℕ) := 2*count (L+1)*(2*cost L)^19

theorem beta_lt : beta < 1 := by
  rw [beta,div_pow,←mul_div_assoc,←pow_succ',div_lt_one (by positivity)]
  exact ShellSharp.sharp

theorem bracket {R : ℝ} (a : 2*count L ≤ R) :
    ∃ j ≥ L, 2*count j ≤ R ∧ R < 2*count (j+1) := by
  classical
  have b : ∃ n, L ≤ n ∧ R < 2*count n := by
    have u := tendsto_pow_atTop_atTop_of_one_lt (by norm_num [rate] : 1<rate)
    obtain ⟨n,g,e⟩ := ((eventually_ge_atTop L).and
      (u.eventually (eventually_gt_atTop R))).exists
    refine ⟨n,g,e.trans_le ?_⟩
    unfold count
    have t : (1:ℝ) ≤ ((n:ℝ)+1)^3 := one_le_pow₀ (by simp)
    have y := rate_pos
    rw [←mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  obtain ⟨p,q⟩ := Nat.find_spec b
  have t : L < Nat.find b := p.lt_of_ne (fun e => q.not_ge (by rwa [←e]))
  refine ⟨Nat.find b-1,by omega,le_of_not_gt (fun h =>
    Nat.find_min b (by omega : Nat.find b-1 < Nat.find b) ⟨by omega,h⟩),?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find b)]

theorem ranked (l : 64≤L) (o : x%2=1) (g : Function.Injective (run x))
    (p : 0≤m) (w : ∀ i ∈ I, ∃ j, m≤f x i j)
    (a : 2*count L ≤ I.card) (b : (I.card:ℝ) < 2*count (L+1)) :
    (I.card:ℝ)^20*m^19 ≤ major L := by
  have v := rate_pos
  have u : 0 < count L := by unfold count; positivity
  obtain ⟨i,t,_,q⟩ := ShellRank.rank l o g (I:=I) (by linarith)
  obtain ⟨j,y⟩ := w i t
  have z := (le_div_iff₀ (by linarith : 0 < (I.card:ℝ)-count L)).mp (y.trans (q j))
  have d : (I.card:ℝ)*m ≤ 2*cost L := by
    linarith only [z,mul_le_mul_of_nonneg_right a p]
  rw [major,show (I.card:ℝ)^20*m^19 = I.card*((I.card:ℝ)*m)^19 by
    rw [mul_pow,←mul_assoc,←pow_succ']]
  exact mul_le_mul b.le (pow_le_pow_left₀ (by positivity) d _) (by positivity) (by unfold count; positivity)

def scale := (2*44*27*rate)*(2*4*NearMix.C*55*27*ShellSum.D)^19

theorem bound (a : 1≤L) :
    major L ≤ scale*((L:ℝ)^117*beta^L) := by
  have v := rate_pos
  have u := ShellSum.nonneg
  have w := NearMix.base_pos.trans_le NearMix.le_C
  have l : (1:ℝ) ≤ L := by exact_mod_cast a
  have y : (2:ℝ)*count (L+1) ≤ (2*44*27*rate)*(L:ℝ)^3 *rate^L := by
    rw [count,Nat.cast_add,Nat.cast_one,pow_succ rate]
    apply le_trans (b:=2*(44*(3*(L:ℝ))^3*(rate^L*rate)))
    · gcongr;linarith
    exact le_of_eq (by ring)
  have z : 2*cost L ≤ (2*4*NearMix.C*55*27*ShellSum.D)*(L:ℝ)^6*(rate/2)^L := by
    rw [cost]
    apply le_trans (b:=2*(4*NearMix.C*(L:ℝ)^3 *
      (55*(3*(L:ℝ))^3*(rate/2)^L*ShellSum.D)))
    · gcongr;linarith
    exact le_of_eq (by ring)
  have f := mul_le_mul y (pow_le_pow_left₀
    (by unfold cost; positivity : (0:ℝ) ≤ 2*cost L) z 19)
    (by unfold cost; positivity) (by positivity)
  apply f.trans_eq
  rw [scale,beta,mul_pow rate _ L,pow_right_comm (rate/2) 19 L]
  ring

theorem decay : Tendsto major atTop (𝓝 0) := by
  have v := rate_pos
  have q := (tendsto_pow_const_mul_const_pow_of_lt_one 117
    (by unfold beta; positivity : 0≤beta) beta_lt).const_mul scale
  rw [mul_zero] at q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
  · filter_upwards with L
    have u := ShellSum.nonneg
    have w := NearMix.base_pos.trans_le NearMix.le_C
    unfold major cost count
    positivity
  filter_upwards [eventually_ge_atTop 1] with L l
  exact bound l

theorem uniform (e : 0<ε) :
    ∃ N : ℕ, ∀ {x : ℕ} {I : Finset ℕ} {m : ℝ}, N≤I.card → x%2=1 →
      Function.Injective (run x) → 0≤m → (∀ i ∈ I, ∃ j, m≤f x i j) →
      (I.card:ℝ)^20*m^19 < ε := by
  obtain ⟨M,d⟩ := eventually_atTop.mp (decay.eventually (gt_mem_nhds e))
  obtain ⟨N,y⟩ := exists_nat_gt (2*count (M+64))
  refine ⟨N,?_⟩
  intro x I m t o g p w
  obtain ⟨L,l,a,b⟩ := bracket (y.le.trans (Nat.cast_le.mpr t))
  exact (ranked (by omega) o g p w a b).trans_lt (d L (by omega))

theorem sequence (x : ℕ → ℕ) (I : ℕ → Finset ℕ) (m : ℕ → ℝ)
    (r : Tendsto (fun n => (I n).card) atTop atTop)
    (o : ∀ n, x n%2=1) (g : ∀ n, Function.Injective (run (x n)))
    (p : ∀ n, 0≤m n) (w : ∀ n, ∀ i ∈ I n, ∃ j, m n≤f (x n) i j) :
    Tendsto (fun n => ((I n).card:ℝ)^20*(m n)^19) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨N,t⟩ := uniform e
  filter_upwards [r.eventually (eventually_ge_atTop N)] with n a
  have := p n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact t a (o n) (g n) (p n) (w n)

#print axioms beta_lt
#print axioms ranked
#print axioms decay
#print axioms uniform
#print axioms sequence
end
end ShellRankLimit
