import ForestSharpGroups

namespace ForestReverseTree
open CrossScale Finset

def tree (y : ℕ) : ℕ → Finset ℕ
  | 0 => {y}
  | k+1 => tree (2*y) k ∪ (if y%3=2 then tree ((2*y-1)/3) k else ∅)

theorem cover {x y k : ℕ} (e : run x k=y) : x∈tree y k := by
  induction k generalizing y with
  | zero => exact mem_singleton.mpr e
  | succ k ih =>
    rw [run,T] at e
    rw [tree,mem_union]
    split at e
    · exact Or.inl (ih (by omega))
    · right
      rw [if_pos (show y%3=2 by omega)]
      exact ih (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReverseTree.cover, #[`ForestReverseTree.tree,`CrossScale.run,`Finset.mem_union])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestReverseTree
