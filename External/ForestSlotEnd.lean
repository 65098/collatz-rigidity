import ForestBandResult

namespace ForestSlotEnd
open Clock24 CrossScale

theorem strip {x a d b m : ℕ} (D : 0<d) (H : run x d=b) (L : b≤2^a)
    (G : 2^a<run x (d-1)) (O : odds x d=m) :
    run x (d-1)=2*b ∧ odds x (d-1)=m := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero D.ne'
  rw [Nat.succ_sub_one] at G ⊢
  rw [run,T] at H
  rw [odds] at O
  split at H <;> omega

open Lean in
run_cmd do
  let n := `ForestSlotEnd.strip
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`CrossScale.run,`Clock24.odds,`Nat.exists_eq_succ_of_ne_zero] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSlotEnd
