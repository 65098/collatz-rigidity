import ForestWaitLoss

namespace ForestWaitMeet
open ForestGateFamily Clock24 CrossScale

def Good (n x : ℕ) := ∀ j<45*height n/100,j≤2*odds x j+height n/25

theorem delay {n x y t : ℕ} (a : 2^128≤n) (G : Good n x) (H : Good n y)
    (D : 2^(15*height n/100)≤Nat.dist x y) (E : run x t=run y t)
    (P : odds x t=odds y t) :
    45*height n/100<t ∧ ∀ j≤45*height n/100,run x j≠run y j := by
  have no (j : ℕ) (l : j≤45*height n/100) (u : j≤t) (e : run x j=run y j) : False := by
    have q := ForestMixedWitness.earlier P u e
    have F := ForestWaitLoss.waitTime a l e q (fun i I => G i (I.trans_le l))
    have B := ForestWaitLoss.waitTime a l e.symm q.symm (fun i I => H i (I.trans_le l))
    unfold Nat.dist at D
    omega
  have late := lt_of_not_ge (fun l => no t l le_rfl E)
  exact ⟨late,fun j l => no j l (l.trans late.le)⟩

open Lean in
run_cmd do
  let n := `ForestWaitMeet.delay
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestMixedWitness.earlier,`ForestWaitLoss.waitTime] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestWaitMeet
