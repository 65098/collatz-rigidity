import StampExact
import IslandPortRank

namespace StampLimit
open Filter IslandPortRank Real

/-- Every fixed direction with nonzero second coordinate eventually
disappears, even when the integer representative can vary with k. -/
theorem escape (a b : ℤ) (p : b ≠ 0) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ c d : ℤ, d ≠ 0 → Change k c d → a*d ≠ c*b := by
  have pos := abs_pos.mpr (StampExact.nonzero a b p)
  have decay : Tendsto (fun k : ℕ => |(b:ℝ)| * (2/2^(3*k))) atTop (nhds 0) := by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2^3) (by norm_num)
    simpa only [div_pow,one_pow,← pow_mul,mul_zero,mul_one_div] using
      (t.const_mul 2).const_mul |(b:ℝ)|
  obtain ⟨K,f⟩ := eventually_atTop.mp (decay.eventually (gt_mem_nhds pos))
  refine ⟨K,fun k l c d h q e => ?_⟩
  have u : (1:ℝ) ≤ |(d:ℝ)| := by exact_mod_cast Int.one_le_abs h
  have v : (a:ℝ)*d=c*(b:ℝ) := by exact_mod_cast e
  have eq : (d:ℝ)*(a*log 2+b*log 3) = (b:ℝ)*(c*log 2+d*log 3) := by
    linear_combination log 2 * v
  apply (not_le_of_gt (f k l))
  calc
    _ ≤ |(d:ℝ)| * |(a:ℝ)*log 2+b*log 3| := le_mul_of_one_le_left (abs_nonneg _) u
    _ = |(b:ℝ)| * |(c:ℝ)*log 2+d*log 3| := by rw [← abs_mul,eq,abs_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (bound q).2 (abs_nonneg _)

open Lean in
run_cmd do
  let n := `StampLimit.escape
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`StampExact.nonzero, `IslandPortRank.bound] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end StampLimit
