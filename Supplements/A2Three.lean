import CapEscape
import Density
import CapMean
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ThreeAudit
open TriplePath CrossScale Clock24
theorem last (x t : ℕ) : orbit x (t+1) = C (orbit x t) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact ih (C x)

theorem ordinary (x n : ℕ) : orbit x (n+odds x n) = run x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [odds, run]
    by_cases q : run x n % 2 = 0
    · rw [q, show n+1+(odds x n+0)=n+odds x n+1 by omega,last,ih]
      simp [T,C,q]
    · rw [show n+1+(odds x n+run x n % 2)=n+odds x n+1+1 by omega,last,last,ih]
      simp only [T,C,if_neg q]
      rw [if_pos (show (3 * run x n + 1) % 2 = 0 by omega)]

theorem time {y a x : ℕ} (s : CapEscape.source y a x) : orbit x 58 = y := by
  have h := ordinary x 45
  rw [s.2.2.2.2.1,s.2.2.2.1] at h
  exact h

theorem two {y : ℕ} (o : y%2=1) (u : ¬3∣y) (a : ℕ) :
    ∃ x z, x ≠ z ∧ CapEscape.source y a x ∧ CapEscape.source y a z ∧
      orbit x 58 = y ∧ orbit z 58 = y := by
  obtain ⟨x,z,q,l,r⟩ := CapEscape.two o u a
  exact ⟨x,z,q,l,r,time l,time r⟩

theorem necessary {c : ℝ} (p : 0<c) {n : ℕ} (h : 0<n) (V : ℕ)
    (floor : ∀ y : ℕ, 0<y → y%2=1 → ¬3∣y → c ≤ CapMean.value n V y) :
    (n:ℝ)*(1/2:ℝ)^V ≤ Real.log (3/(2*c)) := by
  obtain ⟨y,o,k,u,_,e⟩ := CapMean.small h V
  let w := (1/2:ℝ)^V
  have r : w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have l : 1-w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
  have j := pow_le_pow_left₀ (by linarith : 0≤1-w) l n
  rw [← Real.exp_nat_mul, mul_neg,Real.exp_neg] at j
  apply (Real.le_log_iff_exp_le (by positivity : 0<3/(2*c))).mpr
  apply (le_div_iff₀ (by positivity : 0<2*c)).mpr
  have t : c ≤ (3:ℝ)/2 * (Real.exp ((n:ℝ)*w))⁻¹ :=
    (floor y o k u).trans (e.trans (mul_le_mul_of_nonneg_left j (by norm_num)))
  rw [← div_eq_mul_inv] at t
  have m := (le_div_iff₀ (Real.exp_pos _)).mp t
  change Real.exp ((n:ℝ)*w)*(2*c) ≤ 3
  linarith
#print axioms last
#print axioms ordinary
#print axioms time
#print axioms two
#print axioms necessary
end ThreeAudit
