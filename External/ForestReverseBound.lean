import ForestReverseWeight
import ForestReverseTree

namespace ForestReverseBound
open ForestReverseTree ForestReverseWeight Finset

theorem weighted (y k : ℕ) : 100^k*(tree y k).card ≤ 141^k*w y := by
  induction k generalizing y with
  | zero => simpa [tree] using (bounds y).1
  | succ k ih =>
    let U := if y%3=2 then tree ((2*y-1)/3) k else ∅
    let c := if y%3=2 then w ((2*y-1)/3) else 0
    have aux : 100^k*U.card ≤ 141^k*c := by
      unfold U c
      split
      · exact ih _
      · simp
    rw [tree,pow_succ,pow_succ]
    calc
      _ ≤ 100^k*100*((tree (2*y) k).card+U.card) :=
        Nat.mul_le_mul_left _ (card_union_le _ U)
      _ = 100*(100^k*(tree (2*y) k).card+100^k*U.card) := by ring
      _ ≤ 100*(141^k*w (2*y)+141^k*c) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (ih _) aux)
      _ = 141^k*(100*(w (2*y)+c)) := by ring
      _ ≤ 141^k*(141*w y) := Nat.mul_le_mul_left _ (step y)
      _ = _ := by rw [mul_assoc]

theorem bound (y r : ℕ) : (tree y (2*r)).card≤417*2^r := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<100^(2*r) by positivity)
  refine (weighted y (2*r)).trans ?_
  rw [pow_mul,pow_mul]
  have h := Nat.pow_le_pow_left (by decide : 141^2 ≤ 2*100^2) r
  rw [mul_pow] at h
  exact (Nat.mul_le_mul h (bounds y).2).trans (by apply le_of_eq;ring)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReverseBound.weighted, #[`ForestReverseWeight.bounds,`ForestReverseWeight.step,`Finset.card_union_le]),
      (`ForestReverseBound.bound, #[`ForestReverseBound.weighted,`ForestReverseWeight.bounds,`Nat.pow_le_pow_left])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestReverseBound
