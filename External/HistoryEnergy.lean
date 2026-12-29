import Q1Retention

/-! The additive cost in Wang (2612.09500, eq. 2) is exactly minus the log
of the multiplicative retention on the same path, before maximizing. -/
namespace HistoryEnergy
open Finset Q1Retention
noncomputable section

def energy (x n : ℕ) :=
  ∑ i ∈ range n, Real.log (1 + 1 / (3*(S^[i] x : ℝ)))

theorem single {x : ℕ} (p : 0<x) :
    Real.exp (-Real.log (1 + 1/(3*(x:ℝ)))) = w x := by
  rw [Real.exp_neg, Real.exp_log (by positivity), w]
  field_simp
  ring

theorem identity {x : ℕ} (p : 0<x) (n : ℕ) :
    Real.exp (-energy x n) = weight x n := by
  induction n with
  | zero => simp [energy,weight]
  | succ n ih =>
    rw [energy,sum_range_succ,neg_add,Real.exp_add,single (orbitPos x p n),weight,prod_range_succ]
    rw [energy,weight] at ih
    rw [ih]

theorem ceiling {x n k : ℕ} (p : 0<x) (u : Set.InjOn (fun i => S^[i] x) ↑(range n))
    (h : ∀ i<n, k ≤ (S^[i] x).log2) : energy x n ≤ Q1SparseRun.cost k/3 := by
  have b := retained p n k u h
  rw [← identity p,Real.exp_le_exp] at b
  linarith only [b]

theorem comparison {x z : ℕ} (p : 0<x) (q : 0<z) (n j : ℕ) :
    energy x n ≤ energy z j ↔ weight z j ≤ weight x n := by
  rw [← identity p, ← identity q, Real.exp_le_exp,neg_le_neg_iff]

#print axioms identity
#print axioms ceiling
#print axioms comparison
end
end HistoryEnergy
