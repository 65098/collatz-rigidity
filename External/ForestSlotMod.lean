import ForestBandResult

namespace ForestSlotMod
open Clock24 CrossScale

theorem fork {x y t : ℕ} (E : run x t=run y t) (F : ∀ d<t,run x d≠run y d)
    (T : 2≤t) : run x t%3=2 := by
  cases t with
  | zero => omega
  | succ t =>
    have := F t (Nat.lt_succ_self t)
    rw [run,run] at E
    rw [run]
    unfold CrossScale.T at E ⊢
    split_ifs at E ⊢ <;> omega

theorem fork9 {x y t : ℕ} (E : run x t=run y t) (F : ∀ d<t,run x d≠run y d)
    (T : 2≤t) (X:x%3≠0) (Y:y%3≠0) : run x t%9=2 ∨ run x t%9=8 := by
  cases t with
  | zero => omega
  | succ t =>
    have := F t (Nat.lt_succ_self t)
    have l := GateTest.unit x t X
    have r := GateTest.unit y t Y
    rw [run,run] at E
    rw [run]
    unfold CrossScale.T at E ⊢
    split_ifs at E ⊢ <;> omega

theorem exception : run 6 2=run 20 2 ∧ (∀ d<2,run 6 d≠run 20 d) ∧ run 6 2%9=5 := by
  decide

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSlotMod.fork, #[`CrossScale.run]),
      (`ForestSlotMod.fork9, #[`GateTest.unit]),
      (`ForestSlotMod.exception, #[`CrossScale.run])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestSlotMod
