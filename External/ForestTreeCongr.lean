import ForestBranchResult

namespace ForestTreeCongr
open ForestDeltaError CrossScale

theorem binary {a k x t p q v : ℕ} (T:a≤t) :
    err (x+3^k*q) t p % (2:ℤ)^a=err (x+3^k*v) t p % (2:ℤ)^a ↔ q%2^a=v%2^a := by
  have h (b : ℕ) : Int.ModEq ((2:ℤ)^a) (err b t p) (-(3^p*(b:ℤ))) := by
    apply Int.modEq_iff_dvd.mpr
    unfold err
    rw [show -(3^p*(b:ℤ))-(2^t*run b t-3^p*(b:ℤ))=-(2^t*(run b t:ℤ)) by ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 T) _)
  constructor
  · intro E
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
    exact b
  intro E
  have u : Nat.ModEq (2^a) q v := E
  have r := ((u.mul_left (3^k)).add_left x).mul_left (3^p)
  have w : Int.ModEq ((2:ℤ)^a) (3^p*((x+3^k*q:ℕ):ℤ)) (3^p*((x+3^k*v:ℕ):ℤ)) := by
    unfold Nat.ModEq at r
    unfold Int.ModEq
    exact_mod_cast r
  exact ((h _).trans w.neg).trans (h _).symm

theorem digit {i k x t p q v : ℕ} (T:4*i≤t) :
    err (x+3^k*q) t p % (16:ℤ)^i=err (x+3^k*v) t p % (16:ℤ)^i ↔ q%16^i=v%16^i := by
  simpa only [pow_mul,show (2:ℤ)^4=16 by decide,show (2:ℕ)^4=16 by decide] using
    (binary (k:=k) (x:=x) (p:=p) (q:=q) (v:=v) T)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeCongr.binary, #[`Nat.ModEq.cancel_left_of_coprime]),
      (`ForestTreeCongr.digit, #[`ForestTreeCongr.binary])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTreeCongr
