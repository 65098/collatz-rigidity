import ForestTriShared

namespace ForestTriBefore
open Clock24 CrossScale ForestGateFamily

theorem before {n s d q j v:ℕ} {X:ℕ→ℕ} (D:d≤height n/50) (J:height n/50<j)
    (C:ForestTriShared.change X q j (s+d) v) :
    ∃ i<s,0<odds (X q) i ∧ odds (run (X q) i) (s+d-i)=j ∧
      run (X v) i%2^(s+d-i)≠run (X q) i%2^(s+d-i) := by
  obtain ⟨i,I,O,E,N⟩ := C
  have b := ForestGateFiber.oddCount (run (X q) i) (s+d-i)
  rw [E] at b
  exact ⟨i,by omega,O,E,N⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriBefore.before, #[`ForestTriShared.change,`ForestGateFiber.oddCount])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriBefore
