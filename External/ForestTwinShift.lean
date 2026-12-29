import ForestPathResult

namespace ForestTwinShift
open Clock24 CrossScale

def Meet (x y s l : ℕ) := odds x s=l ∧ odds y s=l ∧ run x s=run y s ∧
    ∀ j<s,run x j≠run y j

theorem shift (x y s l q : ℕ) : Meet (x+2^s*q) (y+2^s*q) s l ↔ Meet x y s l := by
  have aux (v j : ℕ) (J : j≤s) :
      odds (v+2^s*q) j=odds v j ∧
      run (v+2^s*q) j=run v j+3^odds v j*(2^(s-j)*q) := by
    have a := DeepFork.shadow v (2^(s-j)*q) j
    rwa [←mul_assoc,←pow_add,Nat.add_sub_of_le J] at a
  unfold Meet
  rw [(DeepFork.shadow x q s).1,(DeepFork.shadow y q s).1,
    (DeepFork.shadow x q s).2,(DeepFork.shadow y q s).2]
  constructor
  · rintro ⟨a,b,e,h⟩
    rw [a,b] at e
    refine ⟨a,b,Nat.add_right_cancel e,?_⟩
    intro j J E
    have o := ForestMixedWitness.earlier (a.trans b.symm) J.le E
    apply h j J
    rw [(aux x j J.le).2,(aux y j J.le).2,E,o]
  · rintro ⟨a,b,e,h⟩
    refine ⟨a,b,by rw [a,b,e],?_⟩
    intro j J E
    have p : odds (x+2^s*q) s=odds (y+2^s*q) s := by
      rw [(DeepFork.shadow x q s).1,(DeepFork.shadow y q s).1,a,b]
    have o := ForestMixedWitness.earlier p J.le E
    rw [(aux x j J.le).1,(aux y j J.le).1] at o
    rw [(aux x j J.le).2,(aux y j J.le).2,o] at E
    exact h j J (Nat.add_right_cancel E)

open Lean in
run_cmd do
  let n := `ForestTwinShift.shift
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestTwinShift.Meet,`DeepFork.shadow,`ForestMixedWitness.earlier] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTwinShift
