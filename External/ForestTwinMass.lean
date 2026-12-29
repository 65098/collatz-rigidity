import ForestTwinCells

namespace ForestTwinMass
open ForestTwinCells ForestTwinShift Finset

theorem mass (x y h : ℕ) :
    (∑ s∈range (h+1),∑ l∈range (s+1),(cells x y s l).card*2^(h-s))≤2^h := by
  let F := fun s l => (range (2^h)).filter fun q => q%2^s∈cells x y s l
  let U := fun s => (range (s+1)).biUnion (F s)
  have hit {s l q : ℕ} (I:q∈F s l) : Meet (x+q) (y+q) s l :=
    (ForestTwinCells.mem ..).mp (mem_filter.mp I).2
  have row (s : ℕ) (S:s∈range (h+1)) :
      (∑ l∈range (s+1),(cells x y s l).card*2^(h-s))=(U s).card := by
    unfold U
    rw [card_biUnion]
    · exact sum_congr rfl fun l _ => (ForestTwinCells.lift (Nat.le_of_lt_succ (mem_range.mp S))).symm
    intro i _ j _ ne
    exact disjoint_left.mpr fun q I J => ne ((hit I).1.symm.trans (hit J).1)
  have sub : (range (h+1)).biUnion U ⊆ range (2^h) := by
    intro q Q
    obtain ⟨s,_,I⟩ := mem_biUnion.mp Q
    obtain ⟨l,_,J⟩ := mem_biUnion.mp I
    exact (mem_filter.mp J).1
  have b := card_le_card sub
  rw [card_range,card_biUnion] at b
  · exact (sum_congr rfl row).trans_le b
  intro s _ t _ ne
  apply disjoint_left.mpr
  intro q I J
  obtain ⟨i,_,A⟩ := mem_biUnion.mp I
  obtain ⟨j,_,B⟩ := mem_biUnion.mp J
  rcases lt_or_gt_of_ne ne with l|l
  · exact (hit B).2.2.2 s l (hit A).2.2.1
  · exact (hit A).2.2.2 t l (hit B).2.2.1

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTwinMass.mass, #[`ForestTwinCells.mem,`ForestTwinCells.lift,`Finset.card_biUnion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTwinMass
