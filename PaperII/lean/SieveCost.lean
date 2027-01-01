import PrivateSieve
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace Q2Audit
open Finset
noncomputable section

theorem rowVal {M c a p X : ℕ} (pr : p.Prime) (cop : p.Coprime a)
    (pos : 0 < c) (bound : ∀ i < M, c+a*i ≤ X) :
    ∑ i ∈ range M, (c+a*i).factorization p ≤ M.factorial.factorization p + Nat.log p X := by
  let b := Nat.log p X + 1
  have val (i : ℕ) (hi : i ∈ range M) :
      (c+a*i).factorization p = ∑ k ∈ Ico 1 b, if p^k ∣ c+a*i then 1 else 0 := by
    have nz : c+a*i ≠ 0 := by omega
    have hle : (c+a*i).factorization p ≤ Nat.log p X := by
      apply Nat.le_log_of_pow_le pr.one_lt
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) ((pr.pow_dvd_iff_le_factorization nz).mpr le_rfl)).trans (bound i (mem_range.mp hi))
    rw [← card_filter,Nat.factorization_eq_card_pow_dvd _ pr]
    congr 1
    ext k
    simp only [mem_filter,mem_Ico,pr.pow_dvd_iff_le_factorization nz]
    have := Nat.factorization_lt p nz
    unfold b
    omega
  rw [sum_congr rfl val, sum_comm]
  calc
    _ ≤ ∑ k ∈ Ico 1 b, (M / p^k + 1) := by
      refine sum_le_sum fun k _ => ?_
      rw [← card_filter]
      exact hitsBound _ _ _ _ (cop.pow_left k)
    _ = (∑ k ∈ Ico 1 b, M / p^k) + Nat.log p X := by
      rw [sum_add_distrib]
      simp [Nat.card_Ico,b]
    _ ≤ _ := by
      apply Nat.add_le_add_right
      rw [Nat.factorization_factorial pr
        (show Nat.log p M < b + M + 1 by have := Nat.log_le_self p M; omega)]
      apply sum_le_sum_of_subset
      exact Ico_subset_Ico le_rfl (by omega)

theorem valuationBudget {P M p : ℕ} (pr : p.Prime) (le : p ≤ P) :
    P * M.factorial.factorization p ≤ 4 * M * P.factorial.factorization p := by
  have low : P / p ≤ P.factorial.factorization p := by
    rw [Nat.factorization_factorial pr
      (show Nat.log p P < P + 2 by have := Nat.log_le_self p P; omega)]
    simpa using (single_le_sum (f:=fun i => P / p ^ i) (s:=Ico 1 (P+2))
      (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (P+2) by simp))
  have one : 1 ≤ P / p := (Nat.le_div_iff_mul_le pr.pos).mpr (by simpa)
  have p2 := pr.two_le
  have t := Nat.lt_mul_div_succ P pr.pos
  have lower : P ≤ 4 * P.factorial.factorization p * (p-1) := by
    calc
      _ ≤ p * (P / p + 1) := by omega
      _ ≤ (2 * (p-1)) * (2 * P.factorial.factorization p) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have upper := Nat.mul_le_mul_left (p-1) (Nat.factorization_factorial_le_div_pred pr M)
  have hi := upper.trans (Nat.mul_div_le M (p-1))
  calc
    _ ≤ 4 * P.factorial.factorization p * (p-1) * M.factorial.factorization p :=
      Nat.mul_le_mul_right _ lower
    _ = 4 * P.factorial.factorization p * ((p-1) * M.factorial.factorization p) := by ring
    _ ≤ 4 * P.factorial.factorization p * M := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

theorem logFactors (n : ℕ) (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p) = Real.log n := by
  have eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    change (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n
    exact Nat.prod_factorization_pow_eq_self hn
  have he := congrArg (fun k : ℕ => Real.log (k:ℝ)) eq
  simp only [Nat.cast_prod,Nat.cast_pow] at he
  rw [Real.log_prod] at he
  · simpa only [Real.log_pow] using he
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)

end
end Q2Audit
