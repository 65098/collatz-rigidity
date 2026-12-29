import ForestPathResult

namespace ForestPathLift
open FloorVisits Clock24 CrossScale

theorem lift {a k : ℕ} (L : 2^a<9+4*k) (H : 7+3*k≤2^a) :
    let x:=36+16*k
    let y:=37+16*k
    let b:=7+3*k
    Landing (2^a) x b 4 ∧ Landing (2^a) y b 4 ∧ odds x 4=1 ∧ odds y 4=1 ∧
    run x 3=run y 3 ∧ ∀ s<3,run x s≠run y s := by
  intro x y b
  have X : T x=18+8*k := by unfold T x; split <;> omega
  have Y : T y=56+24*k := by unfold T y; split <;> omega
  have A : T (18+8*k)=9+4*k := by unfold T; split <;> omega
  have B : T (56+24*k)=28+12*k := by unfold T; split <;> omega
  have C : T (9+4*k)=14+6*k := by unfold T; split <;> omega
  have D : T (28+12*k)=14+6*k := by unfold T; split <;> omega
  have E : T (14+6*k)=b := by unfold T b; split <;> omega
  refine ⟨⟨?_,H,?_⟩,⟨?_,H,?_⟩,?_,?_,?_,?_⟩
  all_goals try intro i I; interval_cases i
  all_goals simp only [odds,run,X,Y,A,B,C,D,E] <;> omega

open Lean in
run_cmd do
  let n := `ForestPathLift.lift
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`FloorVisits.Landing,`Clock24.odds,`CrossScale.run,`CrossScale.T] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestPathLift
