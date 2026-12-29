import ForestPhaseLift

namespace ForestPhaseBox
open CrossScale Clock24 FloorVisits ForestPhaseLift

def Key (Q:ℕ→ℕ) (r u p z:ℕ) := 2^(u-r)*z-3^p*Q z
def error (Q:ℕ→ℕ) (r u p x:ℕ) := Key Q r u p (run x u)-phase r p x

theorem edge {Q : ℕ→ℕ} {r u p x a : ℕ} (R:r≤u) (L:Landing (2^a) x (run x u) u)
    (P:odds x u=p) (H:x/2^r=Q (run x u)) :
    Key Q r u p (run x u)=phase r p x+error Q r u p x ∧
    3^(p-odds x r)-2^(p-odds x r)≤error Q r u p x ∧
    3*error Q r u p x≤2^(u-r)*(p-odds x r) := by
  obtain ⟨e,A,B,C⟩ := ForestPhaseLift.lift L P R
  rw [H] at C
  unfold error Key
  omega

theorem rectangle {Q : ℕ→ℕ} {r u p x y z w : ℕ}
    (X:Key Q r u p (run x u)=phase r p x+error Q r u p x)
    (Y:Key Q r u p (run y u)=phase r p y+error Q r u p y)
    (Z:Key Q r u p (run z u)=phase r p z+error Q r u p z)
    (W:Key Q r u p (run w u)=phase r p w+error Q r u p w)
    (A:x%2^r=y%2^r) (B:z%2^r=w%2^r) (C:run x u=run z u) (D:run y u=run w u) :
    error Q r u p x+error Q r u p w=error Q r u p y+error Q r u p z := by
  rw [phase_congr A,C] at X
  rw [phase_congr B] at Z
  rw [D] at Y
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseBox.edge, #[`ForestPhaseLift.lift]),
      (`ForestPhaseBox.rectangle, #[`ForestPhaseLift.phase_congr])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseBox
