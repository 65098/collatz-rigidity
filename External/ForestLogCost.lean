import StripPoolDefect

namespace ForestLogCost
open Clock24 CrossScale StripPoolLoss Finset
noncomputable section

def loss (x t : ℕ) : ℝ := Real.log ((2:ℝ)^t*(run x t:ℝ)/((3:ℝ)^odds x t*(x:ℝ)))

theorem bound {x t : ℕ} (h : 0<x) : 0≤loss x t ∧ loss x t≤2*toll x t := by
  induction t with
  | zero => simp [loss,run,odds,toll,show (x:ℝ)≠0 by positivity]
  | succ t ih =>
    have step : toll x (t+1)=toll x t+(if run x t%2=0 then 0 else 1/(3*(run x t:ℝ)+1)) := by
      unfold toll
      rw [sum_range_succ]
    by_cases e : run x t%2=0
    · have w : 2*(run x (t+1):ℝ)=run x t := by
        exact_mod_cast (show 2*run x (t+1)=run x t by rw [run];unfold T;rw [if_pos e];omega)
      have q : loss x (t+1)=loss x t := by
        unfold loss
        rw [odds,e,Nat.add_zero (odds x t),pow_succ,mul_assoc,w]
      rw [q,step,if_pos e,add_zero]
      exact ih
    have w : 2*(run x (t+1):ℝ)=3*(run x t:ℝ)+1 := by
      exact_mod_cast (show 2*run x (t+1)=3*run x t+1 by rw [run];unfold T;rw [if_neg e];omega)
    have v : (1:ℝ)≤run x t := by exact_mod_cast (show 1≤run x t by omega)
    have vp : 0<(run x t:ℝ) := by linarith
    let a := 3*(run x t:ℝ)
    have ap : 0<a := by unfold a; positivity
    have q : loss x (t+1)=loss x t+Real.log ((a+1)/a) := by
      unfold loss
      rw [odds,show run x t%2=1 by omega,pow_succ,pow_succ,mul_assoc,w,
        ← Real.log_mul (by positivity) (by positivity)]
      unfold a
      field_simp
    have lo := Real.log_nonneg (show 1≤(a+1)/a by rw [le_div_iff₀ ap];linarith)
    have hi : Real.log ((a+1)/a) ≤ 2*(1/(a+1)) := by
      apply (Real.log_le_sub_one_of_pos (by positivity : 0<(a+1)/a)).trans
      field_simp
      unfold a
      nlinarith
    rw [q,step,if_neg e,mul_add]
    exact ⟨add_nonneg ih.1 lo,add_le_add ih.2 hi⟩
end

open Lean in
run_cmd do
  let n := `ForestLogCost.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPoolLoss.toll, `Real.log_nonneg, `Real.log_mul, `Real.log_le_sub_one_of_pos] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestLogCost
