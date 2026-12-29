import ForestBranchFrame

namespace ForestBranchLeaf
open ForestBranchFrame ForestBranchRow ForestRectSpectrum ForestDeltaError Finset Clock24 CrossScale

def leaf (F:Frame) : ℕ :=
  if ∀ i, (F i).p=0 ∧ (F i).off=(F 0).off ∧ -(F 0).off≤(F i).cap then 1 else 0

theorem exactLeaf (F:Frame) : (solutions 0 F).card=leaf F := by
  have row (i : Fin 4) (v : ℤ) : v∈values 0 (F i) ↔
      (F i).p=0 ∧ v= -(F i).off ∧ v≤(F i).cap := by
    rw [ForestBranchRow.mem]
    simp only [spec,mem_image,mem_filter,mem_range,pow_zero,odds,err,run]
    constructor
    · rintro ⟨⟨w,⟨l,e⟩,a⟩,b⟩
      have : w=0 := by omega
      subst w
      simp at a
      exact ⟨e.symm,by omega,b⟩
    · rintro ⟨l,e,b⟩
      exact ⟨⟨0,⟨by decide,l.symm⟩,by simp [e]⟩,b⟩
  unfold leaf
  split
  next h =>
    have eq : solutions 0 F={-(F 0).off} := by
      ext v
      rw [allRows,mem_singleton]
      refine ⟨fun a => ((row 0 v).mp (a 0)).2.1,?_⟩
      rintro rfl i
      exact (row i _).mpr ⟨(h i).1,by rw [(h i).2.1],(h i).2.2⟩
    rw [eq,card_singleton]
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v V
    have a (i) := (row i v).mp ((allRows 0 F v).mp V i)
    apply h
    intro i
    have := a 0
    have := a i
    exact ⟨(a i).1,by omega,by omega⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBranchLeaf.exactLeaf, #[`ForestBranchFrame.allRows,`ForestBranchRow.mem,`ForestBranchLeaf.leaf])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBranchLeaf
