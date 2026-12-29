import IslandPortRank

namespace StampCross
open Real IslandPortRank

theorem second {k : ℕ} {a b : ℤ} (p : Change k a b) : |b|≤(2:ℤ)*2^k := by
  exact_mod_cast (bound p).1

private theorem small {k l : ℕ} (h : l+5≤3*k) :
    (2:ℝ)/2^(3*k)*(2*2^l)≤1/8 := by
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have j : (2:ℝ)^(l+5)≤2^(3*k) := pow_le_pow_right₀ (by norm_num) h
  rw [pow_add] at j
  linarith

theorem rank {k l : ℕ} (w : 5≤k) (e : k≤l) (u : l≤2*k) {a b c d : ℤ}
    (p : Change k a b) (q : Change l c d) : a*d=c*b := by
  obtain ⟨B,L⟩ := bound p
  obtain ⟨D,M⟩ := bound q
  have t := (mul_le_mul L D (abs_nonneg _) (by positivity)).trans (small (by omega))
  have r := (mul_le_mul M B (abs_nonneg _) (by positivity)).trans (small (by omega))
  rw [← abs_mul] at t r
  have s := (abs_sub _ _).trans (add_le_add t r)
  rw [show ((a:ℝ)*log 2+b*log 3)*d-(c*log 2+d*log 3)*b =
      (a*d-c*b:ℝ)*log 2 by ring,abs_mul,abs_of_pos (by linarith [Real.log_two_gt_d9] : 0<log 2)] at s
  by_contra! n
  have z : 1≤|(a:ℝ)*d-c*b| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr n)
  have g := mul_le_mul_of_nonneg_right z (show 0≤log 2 by linarith [Real.log_two_gt_d9])
  linarith [Real.log_two_gt_d9]

open Lean in
run_cmd do
  for n in #[`StampCross.second, `StampCross.rank] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    unless ci.getUsedConstantsAsSet.contains `IslandPortRank.bound do
      throwError "Missing bound in {n}"
    logInfo m!"Checked {n} {axs}"

end StampCross
