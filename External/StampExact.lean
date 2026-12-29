import IslandPortStamp
import LogApprox

namespace StampExact

theorem nonzero (a b : ℤ) (p : b ≠ 0) :
    (a:ℝ)*Real.log 2 + b*Real.log 3 ≠ 0 := by
  intro e
  apply LogApprox.irrational
  refine ⟨-(a:ℚ)/b,?_⟩
  unfold LogApprox.α
  push_cast
  rw [div_eq_div_iff (by exact_mod_cast p : (b:ℝ) ≠ 0)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  linarith

theorem vertical {k : ℕ} (w : 3 ≤ k) {a : ℤ}
    (l : |(a:ℝ)*Real.log 2| ≤ 2/2^(3*k)) : a = 0 := by
  by_contra n
  have u : (1:ℝ) ≤ |(a:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |a| from Int.add_one_le_of_lt (abs_pos.mpr n))
  have b := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have c := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 9 ≤ 3*k)
  rw [abs_mul,abs_of_pos p] at l
  have v := l.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) c)
  linarith [mul_le_mul_of_nonneg_right u p.le]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`StampExact.nonzero, #[`LogApprox.irrational]),
      (`StampExact.vertical, #[`Real.one_sub_inv_le_log_of_pos])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end StampExact
