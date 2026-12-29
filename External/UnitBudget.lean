import StreamCost

/-!
Conditional cylinder bound for a sequence of finite-level approximants.
The lower mean, one-step comparison and completion estimates are inputs.
-/
namespace UnitBudget
open Finset Filter Topology
noncomputable section

def k (i : ℕ) := i / 32
def depth (i : ℕ) := i + k i

/-- The last complete block leaves at most one digit to fill. -/
theorem locate {M n : ℕ} (h : depth M ≤ n) :
    ∃ i ≥ M, depth i ≤ n ∧ n < depth (i+1) ∧
      (n - i = k i ∨ n - i = k i + 1) := by
  induction n, h using Nat.le_induction with
  | base =>
    refine ⟨M, le_rfl, le_rfl, ?_, ?_⟩ <;> unfold depth k <;> omega
  | succ n h ih =>
    obtain ⟨i, hi, a, b, _⟩ := ih
    by_cases c : n + 1 < depth (i+1)
    · refine ⟨i, hi, by omega, c, ?_⟩
      unfold depth k at a c
      unfold k
      omega
    · refine ⟨i+1, by omega, by omega, ?_, ?_⟩ <;>
        unfold depth k at b c <;> simp only [depth,k] <;> omega

variable {E : ℕ → ℝ} {G p : ℕ → ℕ → ℝ} {L M : ℕ}

/-- Select a single starting level which covers all finite error tails. -/
theorem choose_start (paid : Summable E) (L : ℕ) :
    ∃ M ≥ L, ∀ i ≥ M, (∑ j ∈ range (i+1), E j) - (∑ j ∈ range M, E j) < 1/4 := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp paid.hasSum.tendsto_sum_nat (1/8) (by norm_num))
  refine ⟨max m L, le_max_right .., ?_⟩
  intro i hi
  have a := hm (i+1) (by omega)
  have b := hm (max m L) (by omega)
  rw [Real.dist_eq, abs_lt] at a b
  linarith only [a.2, b.1]

theorem pick {i : ℕ}
    (mass : (3:ℝ)^depth i / 2 ≤ ∑ y ∈ range (3^depth i), G i y) :
    ∃ a < 3^depth i, 1/2 ≤ G i a := by
  by_contra! low
  have ne : (range (3^depth i)).Nonempty := ⟨0, mem_range.mpr (by positivity)⟩
  have b := sum_lt_sum_of_nonempty ne (fun y hy => low y (mem_range.mp hy))
  rw [sum_const, card_range, nsmul_eq_mul] at b
  push_cast at b
  linarith only [mass, b]

theorem telescope
    (step : ∀ i ≥ L, ∀ y, G i y - E i ≤ G (i+1) y)
    (m : L ≤ M) (y : ℕ) {i : ℕ} (hi : M ≤ i) :
    G M y + (∑ j ∈ range M, E j) ≤ G i y + (∑ j ∈ range i, E j) := by
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih =>
    rw [sum_range_succ]
    linarith only [ih, step i (m.trans h) y]

/-- Charge the completion at i as well as each transition from M up to i. -/
theorem propagate
    (step : ∀ i ≥ L, ∀ y, G i y - E i ≤ G (i+1) y)
    (fill : ∀ i ≥ L, ∀ n, n = depth i ∨ n = depth i + 1 →
      ∀ y, G i y - E i ≤ p n y)
    (m : L ≤ M)
    (tail : ∀ i ≥ M, (∑ j ∈ range (i+1), E j) - (∑ j ∈ range M, E j) < 1/4)
    {y : ℕ} (good : 1/2 ≤ G M y) {n : ℕ} (hn : depth M ≤ n) :
    1/4 ≤ p n y := by
  obtain ⟨i, hi, a, _, d⟩ := locate hn
  have b : n = depth i ∨ n = depth i + 1 := by unfold depth at a ⊢; omega
  have c := tail i hi
  rw [sum_range_succ] at c
  linarith only [c, good, telescope step m y hi, fill i (m.trans hi) n b y]

theorem cylinder
    (paid : Summable E)
    (mass : ∀ i ≥ L, (3:ℝ)^depth i / 2 ≤ ∑ y ∈ range (3^depth i), G i y)
    (period : ∀ i ≥ L, ∀ y a : ℕ, y ≡ a [MOD 3^depth i] → G i y = G i a)
    (step : ∀ i ≥ L, ∀ y, G i y - E i ≤ G (i+1) y)
    (fill : ∀ i ≥ L, ∀ n, n = depth i ∨ n = depth i + 1 →
      ∀ y, G i y - E i ≤ p n y) :
    ∃ m a : ℕ, ∀ n ≥ m, ∀ y : ℕ, y ≡ a [MOD 3^m] → 1/4 ≤ p n y := by
  obtain ⟨M, m, tail⟩ := choose_start paid L
  obtain ⟨a, _, good⟩ := pick (mass M m)
  refine ⟨depth M, a, ?_⟩
  intro n hn y hy
  exact propagate step fill m tail (by rwa [period M m y a hy]) hn

#print axioms locate
#print axioms choose_start
#print axioms pick
#print axioms telescope
#print axioms propagate
#print axioms cylinder
end
end UnitBudget
