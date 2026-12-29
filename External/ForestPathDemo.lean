import ForestPathCount

namespace ForestPathDemo
open ForestPathCode ForestPathImage Finset

theorem witness : 58∈paths 9 4 ∧ 61∈paths 9 4 ∧ 58≠61 ∧
    code 9 4 58=172 ∧ code 9 4 61=172 := by
  unfold paths
  rw [mem_filter,mem_filter,mem_range,mem_range]
  decide +kernel

theorem collision : ¬Set.InjOn (code 9 4) (paths 9 4) := by
  obtain ⟨a,b,n,e,f⟩ := witness
  exact fun h => n (h a b (e.trans f.symm))

theorem strict : (residues 9 4).card < (paths 9 4).card :=
  lt_of_le_of_ne card_image_le (fun eq => collision (card_image_iff.mp eq))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPathDemo.witness, #[`ForestPathImage.paths,`ForestPathCode.code]),
      (`ForestPathDemo.collision, #[`ForestPathDemo.witness]),
      (`ForestPathDemo.strict, #[`ForestPathDemo.collision,`Finset.card_image_iff])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPathDemo
