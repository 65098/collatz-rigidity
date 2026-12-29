import StripPoolShield

namespace ForestOrbitSelf
open GuardDualFuture

theorem self {n p q l m z : ℕ} (h : 0<z) (b : 3^(max p q)<GuardLinkTopWindow.K n)
    (c : Close (GuardLinkTopWindow.K n) (2^l*(3^p*z)) (2^m*(3^q*z))) : p=q := by
  rw [show 2^l*(3^p*z)=z*(3^p*2^l) by ring, show 2^m*(3^q*z)=z*(3^q*2^m) by ring] at c
  have t := StripPoolScale.cancel h c
  rcases le_total q p with e|e
  · have u := (Nat.pow_le_pow_right (by decide : 0<3)
      (show p-q≤max p q by omega)).trans_lt b
    exact (StripPoolDepth.diff e u t).1.symm
  have u := (Nat.pow_le_pow_right (by decide : 0<3)
    (show q-p≤max p q by omega)).trans_lt b
  exact (StripPoolDepth.diff (l:=m) (m:=l) e u ⟨t.2,t.1⟩).1

open Lean in
run_cmd do
  let n := `ForestOrbitSelf.self
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPoolScale.cancel, `StripPoolDepth.diff] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOrbitSelf
