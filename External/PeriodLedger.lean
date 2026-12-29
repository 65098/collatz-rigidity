import PeriodCollision

/-! The full-period nonlinear balance, with a separate boundary injection. -/
namespace PeriodLedger
open Finset PeriodMoment PeriodCollision
noncomputable section

def total (F : ℝ → ℝ) (n : ℕ) := ∑ x ∈ period n, F (v n x)
def edge (F : ℝ → ℝ) (n : ℕ) := ∑ y ∈ Ioc (3^n) (2*3^n), F (v n y)
def loss (F : ℝ → ℝ) (n : ℕ) :=
  ∑ x ∈ period n, (F (v n x) - F (v n x - v n x / (3*x+1)))
def merge (F : ℝ → ℝ) (n : ℕ) :=
  ∑ y ∈ Icc 1 (3^(n+1)),
    (F (v (n+1) y) - F (v (n+1) (2*y)) - F (v (n+1) y - v (n+1) (2*y)))

theorem step (F : ℝ → ℝ) (h : F 0 = 0) (n : ℕ) :
    total F (n+1) + loss F n = total F n + merge F n + edge F (n+1) := by
  have u := PeriodSplit.split (n+1) (fun y => F (v (n+1) y))
  unfold total loss merge edge
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib]
  linarith only [u, odd_sum n F h]

theorem telescope (F : ℝ → ℝ) (h : F 0 = 0) (N : ℕ) :
    total F N = total F 0 + (∑ n ∈ range N, (merge F n - loss F n)) +
      ∑ n ∈ range N, edge F (n+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith only [ih,step F h n]

def cross (n : ℕ) :=
  ∑ y ∈ Icc 1 (3^(n+1)), v (n+1) (2*y) * (v (n+1) y - v (n+1) (2*y))

theorem square (n : ℕ) :
    energy (n+1) + loss (fun z => z^2) n =
      energy n + 2 * cross n + edge (fun z => z^2) (n+1) := by
  have u : merge (fun z => z^2) n = 2 * cross n := by
    unfold merge cross
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  have e := step (fun z => z^2) (by norm_num) n
  rw [u] at e
  exact e

theorem cross_nonneg (n : ℕ) : 0 ≤ cross n :=
  sum_nonneg (fun _ hy => mul_nonneg (v_nonneg _ _) (odd_nonneg hy))

#print axioms step
#print axioms telescope
#print axioms square
#print axioms cross_nonneg
end
end PeriodLedger
