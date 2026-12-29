import StripPoolDefect
namespace ForestLogRatio

theorem transfer {k A B X Y : ℝ} (p : 1≤k) (a : 0<A) (b : 0<B) (x : 0<X) (y : 0<Y)
    (c : 4*k*X≤(4*k+1)*Y) (h : 4*k*Real.log (A/X) ≤ 4*k*Real.log (B/Y)+1) :
    k*A≤(k+1)*B := by
  have kp : 0<k := by linarith
  have z := Real.one_sub_inv_le_log_of_pos (show 0<(A/X)/(B/Y) by positivity)
  rw [Real.log_div (by positivity) (by positivity),inv_div,show B/Y/(A/X)=B*X/(A*Y) by field_simp] at z
  have e : 4*k-1 ≤ 4*k * (B*X/(A*Y)) := by
    linarith only [h,mul_le_mul_of_nonneg_left z (show 0≤4*k by positivity)]
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)] at e
  have v : (4*k-1)*A ≤ (4*k+1)*B := by
    apply le_of_mul_le_mul_right _ y
    linarith only [e,mul_le_mul_of_nonneg_left c b.le]
  apply le_of_mul_le_mul_left _ (show 0<4*k-1 by linarith)
  linarith only [mul_le_mul_of_nonneg_left v kp.le,
    mul_le_mul_of_nonneg_right p b.le,b]

open Lean in
run_cmd do
  let n := `ForestLogRatio.transfer
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Real.one_sub_inv_le_log_of_pos,`Real.log_div] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestLogRatio
