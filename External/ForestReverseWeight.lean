import ForestSharpGroups

namespace ForestReverseWeight

private def table : ℕ → ℕ
  | 1 => 297
  | 2 => 417
  | 4 => 288
  | 5 => 212
  | 7 => 151
  | 8 => 405
  | _ => 1

def w (y : ℕ) := table (y%9)

theorem bounds (y : ℕ) : 1≤w y ∧ w y≤417 := by
  have check : ∀ i : Fin 9, 1≤table i.val ∧ table i.val≤417 := by decide
  exact check ⟨y%9,Nat.mod_lt _ (by decide)⟩

theorem step (y : ℕ) :
    100*(w (2*y)+(if y%3=2 then w ((2*y-1)/3) else 0)) ≤ 141*w y := by
  have check : ∀ i : Fin 27, 100*(w (2*i.val)+
      (if i.val%3=2 then w ((2*i.val-1)/3) else 0)) ≤ 141*w i.val := by decide
  let r := y%27
  have c := check ⟨r,Nat.mod_lt _ (by decide)⟩
  change 100*(w (2*r)+(if r%3=2 then w ((2*r-1)/3) else 0)) ≤ 141*w r at c
  have a : w (2*y) = w (2*r) := by unfold w r; congr 1; omega
  have b : w y = w r := by unfold w r; congr 1; omega
  rw [a,b,show y%3=r%3 by unfold r;omega]
  by_cases e : r%3=2
  · have d : w ((2*y-1)/3)=w ((2*r-1)/3) := by unfold w; congr 1; unfold r at *; omega
    rw [d]
    exact c
  simpa only [if_neg e] using c

open Lean in
run_cmd do
  for n in #[`ForestReverseWeight.bounds,`ForestReverseWeight.step] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    unless ci.getUsedConstantsAsSet.contains `Nat.mod_lt do throwError "Missing residue bound"
    logInfo m!"Checked {n} {axs}"

end ForestReverseWeight
