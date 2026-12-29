import ShellRankFinite
import EntryAntichain

/-! Rank decay for mixed-depth first-entry antichains. The common horizon may
depend on the entire finite family, but the threshold for rank decay does not. -/
namespace EntryAntichainRank
open Finset Filter Topology CrossScale Q1Retention RecordShare PeriodPropagation
noncomputable section

variable {x : ℕ} {I : Finset ℕ} {a ε : ℝ}

def scale : ℝ := saved * (UnitUniform.eta / 2)

theorem scale_pos : 0 < scale := mul_pos saved_pos (half_pos UnitUniform.eta_pos)

def table (x : ℕ) (I : Finset ℕ) (a : ℝ) (m : ℕ) : Prop :=
  ∀ i ∈ I, ∃ B : Finset ℕ, (∀ c ∈ B, c%2=1 ∧ c<2^(11*m) ∧ enters x c i m) ∧
    scale * a ≤ ∑ c ∈ B, weight c m / (c : ℝ)

theorem witness {m : ℕ} (b : table x I a m) : ShellRankLimit.witness x I (scale*a) := by
  intro i hi
  obtain ⟨B, d, p⟩ := b i hi
  exact ⟨m,B,fun c hc => ⟨(d c hc).1,(d c hc).2.2⟩,p⟩

theorem rank (e : 0 < ε) :
    ∃ N : ℕ, ∀ {x : ℕ} {I : Finset ℕ} {a : ℝ}, N ≤ I.card → 0 < x →
      Function.Injective (run x) → 0 ≤ a → (∃ m, table x I a m) →
      (I.card:ℝ)^20 * a^19 < ε := by
  have p := scale_pos
  obtain ⟨N, h⟩ := ShellRankLimit.finite (mul_pos e (pow_pos p 19))
  refine ⟨N, ?_⟩
  rintro x I a r o g t ⟨m, b⟩
  have u := h r o g (mul_nonneg p.le t) (witness b)
  rw [mul_comm scale, mul_pow, ← mul_assoc] at u
  exact lt_of_mul_lt_mul_right u (pow_pos p 19).le

/-- Each row may choose its own finite antichain and first-entry times. -/
def rows (x : ℕ) (I : Finset ℕ) (a : ℝ) : Prop :=
  ∀ i ∈ I, ∃ A t, EntryAntichain.good x i A t ∧ a ≤ ∑ b ∈ A, 1/(b:ℝ)

theorem common (o : x%2=1) (g : Function.Injective (run x)) (r : rows x I a) :
    ∀ᶠ m in atTop, table x I a m := by
  unfold table
  rw [eventually_all_finset]
  intro i hi
  obtain ⟨A, t, h, p⟩ := r i hi
  filter_upwards [EntryAntichain.eventually o g h] with m b
  obtain ⟨B, d, q⟩ := b
  exact ⟨B, d, (mul_le_mul_of_nonneg_left p scale_pos.le).trans q⟩

theorem finite (e : 0 < ε) :
    ∃ N : ℕ, ∀ {x : ℕ} {I : Finset ℕ} {a : ℝ}, N ≤ I.card → x%2=1 →
      Function.Injective (run x) → 0 ≤ a → rows x I a →
      (I.card:ℝ)^20 * a^19 < ε := by
  obtain ⟨N, h⟩ := rank e
  refine ⟨N, ?_⟩
  intro x I a r o g p b
  exact h r (by omega : 0<x) g p (common o g b).exists

theorem limit (x : ℕ → ℕ) (I : ℕ → Finset ℕ) (a : ℕ → ℝ)
    (r : Tendsto (fun n => (I n).card) atTop atTop)
    (o : ∀ n, x n%2=1) (g : ∀ n, Function.Injective (run (x n)))
    (p : ∀ n, 0≤a n) (w : ∀ n, rows (x n) (I n) (a n)) :
    Tendsto (fun n => ((I n).card:ℝ)^20*(a n)^19) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨N,t⟩ := finite e
  filter_upwards [r.eventually (eventually_ge_atTop N)] with n u
  have := p n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact t u (o n) (g n) (p n) (w n)

#print axioms common
#print axioms finite
#print axioms limit
end
end EntryAntichainRank
