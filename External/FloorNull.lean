import FloorRestart

/-! Uniform absolute continuity of the first-passage law for odd units,
simultaneously over all starting shells and unrestricted passage times. -/
namespace FloorNull
open Finset Filter Topology FloorRestart
noncomputable section

def loss (u : ℕ) : ℝ := 100*(ShellSharp.rate/2)^u +
  32*RecordAntichain.C*u*((u:ℝ)+1000)*(999/1000:ℝ)^u

def scale (u : ℕ) : ℝ := 64*RecordAntichain.C*(u:ℝ)^4

theorem decay : Tendsto loss atTop (𝓝 0) := by
  have s := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num [ShellSharp.rate] : (0:ℝ) ≤ ShellSharp.rate/2)
    (by norm_num [ShellSharp.rate])).const_mul 100
  have p (d : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one d
    (by norm_num : (0:ℝ) ≤ 999/1000) (by norm_num)
  have t := s.add (((p 2).add ((p 1).const_mul 1000)).const_mul (32*RecordAntichain.C))
  simp only [mul_zero,add_zero] at t
  apply t.congr'
  filter_upwards with u
  unfold loss
  ring

theorem split (k u N : ℕ) : cost k u N = loss u + scale u * (N/(2:ℝ)^k) := by
  unfold cost loss scale
  ring

theorem uniform {ε : ℝ} (e : 0<ε) :
    ∃ K : ℕ, ∃ δ : ℝ, 0<δ ∧ ∀ k ≥ K, ∀ E : Finset ℕ,
      E ⊆ Ico (2^(k-1)) (2^k) → (E.card:ℝ)/2^k ≤ δ →
      ∀ h : ℕ, ((hits h k E).card:ℝ)/2^h < ε := by
  obtain ⟨u,r,t⟩ := ((eventually_ge_atTop (3:ℕ)).and
    (decay.eventually (gt_mem_nhds (half_pos e)))).exists
  have p : 0 < scale u := by
    have := RecordAntichain.C_pos
    have : 0<u := by omega
    unfold scale
    positivity
  refine ⟨u, ε/2/scale u, by positivity, ?_⟩
  intro k hk E w a h
  apply (bound h hk (by omega) (by omega) w).trans_lt
  rw [split]
  have g := (le_div_iff₀ p).mp a
  linarith only [g,t]

theorem null {E : ℕ → Finset ℕ} (w : ∀ k, E k ⊆ Ico (2^(k-1)) (2^k))
    (a : Tendsto (fun k => ((E k).card:ℝ)/2^k) atTop (𝓝 0)) (h : ℕ → ℕ) :
    Tendsto (fun k => ((hits (h k) k (E k)).card:ℝ)/2^(h k)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨K,δ,p,t⟩ := uniform e
  filter_upwards [eventually_ge_atTop K,a.eventually (gt_mem_nhds p)] with k hk r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact t k hk _ (w k) (le_of_lt r) (h k)

#print axioms decay
#print axioms uniform
#print axioms null
end
end FloorNull
