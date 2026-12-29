import StreamEdge

/-!
The single-period inverse weights from PERIOD_CONCENTRATION.md.
The energy estimate applies uniformly to subsets chosen after seeing the weights.
-/
namespace PeriodMoment
open Finset Filter Topology
noncomputable section

def period (n : ℕ) : Finset ℕ :=
  (Ico 1 (2 * 3 ^ n)).filter fun y => y % 2 = 1

def v (n y : ℕ) : ℝ := StreamEdge.rho n y / y

def energy (n : ℕ) : ℝ := ∑ y ∈ period n, (v n y)^2

theorem mem_period {n y : ℕ} :
    y ∈ period n ↔ 0 < y ∧ y < 2 * 3 ^ n ∧ y % 2 = 1 := by
  rw [period, mem_filter, mem_Ico, and_assoc]
  rfl

theorem v_nonneg (n y : ℕ) : 0 ≤ v n y :=
  div_nonneg (StreamEdge.pos n y) (Nat.cast_nonneg y)

theorem energy_nonneg (n : ℕ) : 0 ≤ energy n :=
  sum_nonneg fun _ _ => sq_nonneg _

def heavy (n : ℕ) (a : ℝ) : Finset ℕ :=
  (period n).filter fun y => a ≤ v n y

theorem heavy_count (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ((heavy n a).card : ℝ) * a^2 ≤ energy n := by
  calc
    _ = ∑ _y ∈ heavy n a, a^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ heavy n a, (v n y)^2 := by
      apply sum_le_sum
      intro y hy
      exact pow_le_pow_left₀ ha (mem_filter.mp hy).2 2
    _ ≤ energy n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem heavy_mass (n : ℕ) (a : ℝ) :
    a * (∑ y ∈ heavy n a, v n y) ≤ energy n := by
  rw [mul_sum]
  calc
    _ ≤ ∑ y ∈ heavy n a, (v n y)^2 := by
      apply sum_le_sum
      intro y hy
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mem_filter.mp hy).2 (v_nonneg n y)
    _ ≤ energy n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem card_bound {n : ℕ} {A : Finset ℕ} (hA : A ⊆ period n) :
    (∑ y ∈ A, v n y)^2 ≤ (A.card : ℝ) * energy n := by
  have bound : (∑ y ∈ A, (v n y)^2) ≤ energy n :=
    sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
  simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (v n)

theorem bound {n : ℕ} {A : Finset ℕ} (hA : A ⊆ period n) (h : A.card ≤ n) :
    (∑ y ∈ A, v n y)^2 ≤ (n : ℝ) * energy n :=
  (card_bound hA).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (energy_nonneg n))

theorem normalized {n : ℕ} {A : Finset ℕ} (hA : A ⊆ period n) (h : A.card ≤ n) :
    ((∑ y ∈ A, v n y) / (n : ℝ))^2 ≤ energy n / n := by
  by_cases e : n = 0
  · simp [e]
  rw [div_pow]
  apply le_trans (div_le_div_of_nonneg_right (bound hA h) (sq_nonneg _))
  have p : (n : ℝ) ≠ 0 := by exact_mod_cast e
  exact le_of_eq (by field_simp)

/-- The same depth works for every admissible set, including any maximizing set. -/
theorem uniform {d : ℕ → ℕ}
    (hQ : Tendsto (fun i => energy (d i) / d i) atTop (𝓝 0))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in atTop, ∀ A ⊆ period (d i), A.card ≤ d i →
      |(∑ y ∈ A, v (d i) y) / (d i : ℝ)| < ε := by
  filter_upwards [hQ.eventually_lt_const (pow_pos p 2)] with i hi
  intro A hA h
  exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt (normalized hA h) hi) p.le

theorem along {d : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (hQ : Tendsto (fun i => energy (d i) / d i) atTop (𝓝 0))
    (hA : ∀ i, A i ⊆ period (d i)) (h : ∀ i, (A i).card ≤ d i) :
    Tendsto (fun i => (∑ y ∈ A i, v (d i) y) / (d i : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [uniform hQ p] with i hi
  rw [Real.dist_eq, sub_zero]
  exact hi (A i) (hA i) (h i)

theorem sparse {A : ℕ → Finset ℕ}
    (hQ : Tendsto (fun n => energy n / n) atTop (𝓝 0))
    (hA : ∀ n, A n ⊆ period n) (h : ∀ n, (A n).card ≤ n) :
    Tendsto (fun n => (∑ y ∈ A n, v n y) / (n : ℝ)) atTop (𝓝 0) :=
  along (d := id) hQ hA h

#print axioms heavy_count
#print axioms heavy_mass
#print axioms bound
#print axioms normalized
#print axioms uniform
#print axioms along
#print axioms sparse
end
end PeriodMoment

