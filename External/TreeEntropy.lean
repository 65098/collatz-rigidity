import DepthTree
import DepthEntropy

namespace TreeEntropy
open DepthPacking DepthEntropy DepthScale GuardSourceGrid Filter GateTest

set_option exponentiation.threshold 1200 in
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (w d : ℕ) :
    ∃ᶠ h : ℕ in atTop, ∃ n D T I J, Frame h (width h) n D T I J ∧
      Costly (width h) n (2^(h/1024)) D T I J ∧
      ∀ x∈T, ∃ y : ℕ → ℕ, ∀ r<2^w, ∃ j, h+w<j ∧ y r∈rows DepthPool.pool w d j ∧
        y r%2^(h+1+w)=x+2^(h+1)*r ∧ Inherits h x (y r) ∧ OrbitWindows.Boundary (y r) := by
  apply ((DepthTree.often bad w (d+1)).and_eventually (eventually_ge_atTop (2^1024))).mono
  rintro h ⟨m,l⟩
  obtain ⟨p,b,v⟩ := DepthScale.scale l
  obtain ⟨n,D,T,I,J,s,g⟩ := buildFrom (sub DepthPool.pool w (d+1) h) (by omega) p b v m
  exact ⟨n,D,T,I,J,g,lower l rfl g,fun x e => DepthTree.branch (s e)⟩

open Lean in
run_cmd do
  let n := `TreeEntropy.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`DepthPacking.buildFrom, `DepthTree.often, `DepthTree.branch,
      `DepthScale.scale, `DepthEntropy.lower, `GuardSourceGrid.sub] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end TreeEntropy
