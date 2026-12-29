import ForestBranchFrame

namespace ForestBranchMod
open ForestDeltaError CrossScale

theorem different {a k x t p q v : ℕ} (T:a≤t) (Q:q<2^a) (V:v<2^a)
    (E:err (x+3^k*q) t p % (2:ℤ)^a=err (x+3^k*v) t p % (2:ℤ)^a) : q=v := by
  have h (b : ℕ) : Int.ModEq ((2:ℤ)^a) (err b t p) (-(3^p*(b:ℤ))) := by
    apply Int.modEq_iff_dvd.mpr
    unfold err
    rw [show -(3^p*(b:ℤ))-(2^t*run b t-3^p*(b:ℤ))=-(2^t*(run b t:ℤ)) by ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 T) _)
  have g := ((h _).symm.trans (show Int.ModEq ((2:ℤ)^a) _ _ from E)).trans (h _)
  have z := g.neg
  rw [neg_neg,neg_neg] at z
  have m : Nat.ModEq (2^a) (3^p*(x+3^k*q)) (3^p*(x+3^k*v)) := by
    unfold Int.ModEq at z
    unfold Nat.ModEq
    exact_mod_cast z
  have r := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow a p (by decide : Nat.Coprime 2 3)) m
  have b : q%2^a=v%2^a := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow a k (by decide : Nat.Coprime 2 3)) (Nat.ModEq.add_left_cancel' x r)
  rwa [Nat.mod_eq_of_lt Q,Nat.mod_eq_of_lt V] at b

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBranchMod.different, #[`Nat.ModEq.cancel_left_of_coprime,`pow_dvd_pow])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBranchMod
