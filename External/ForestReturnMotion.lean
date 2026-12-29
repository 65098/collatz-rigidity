import ForestReturnSwing
import ForestReturnImbalance

namespace ForestReturnMotion
open ForestGateFamily Clock24 CrossScale FloorVisits ForestOddTight Finset

def Motion (x y u : ℕ) :=
  ((range u).filter fun j => run x j%2≠run y j%2).card =
    2*((range u).filter fun j => run x j%2=1 ∧ run y j%2=0).card ∧
  (∀ j<u,run x j%2≠run y j%2 →
    3*run x j*run y (j+1) ≤ run y j*run x (j+1) ∨
    3*run y j*run x (j+1) ≤ run x j*run y (j+1)) ∧
  (ForestOddDistance.diff x y u (odds x u)).card ≤
    ((range u).filter fun j => odds x (j+1)≠odds y (j+1)).card ∧
  ∀ j<u,odds x (j+1)≠odds y (j+1) →
    4*run x (j+1)<3*run y (j+1) ∨ 4*run y (j+1)<3*run x (j+1)

theorem motion {n u p x y z w : ℕ} (h : 2^128≤n) (T : u≤5*height n)
    (X : Landing (2^gate n) x z u) (Y : Landing (2^gate n) y w u)
    (E : odds x u=p) (F : odds y u=p) : Motion x y u := by
  have eq := E.trans F.symm
  refine ⟨ForestReturnSwing.balanced eq,fun _ J D => ForestReturnSwing.swing h X Y J D,
    ForestReturnImbalance.clocks rfl eq.symm,?_⟩
  intro j J D
  have L : j+1<u := lt_of_le_of_ne J (fun e => D (e.symm ▸ eq))
  rcases lt_or_gt_of_ne D with a|a
  · exact Or.inl (ForestReturnRatio.ratio h T Y X F E L a)
  · exact Or.inr (ForestReturnRatio.ratio h T X Y E F L a)

open Lean in
run_cmd do
  let n := `ForestReturnMotion.motion
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestReturnSwing.balanced,`ForestReturnSwing.swing,
      `ForestReturnImbalance.clocks,`ForestReturnRatio.ratio] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestReturnMotion
