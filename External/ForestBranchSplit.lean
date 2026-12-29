import ForestRectResult

namespace ForestBranchSplit
open Finset ForestRectSpectrum

theorem split (A B C:Finset ℤ) (E:∀ u:ℤ,2*u∈A ↔ u∈B) (O:∀ u:ℤ,2*u+1∈A ↔ u∈C) :
    A.card=B.card+C.card := by
  let f : ℤ → ℤ := fun u => 2*u
  let g : ℤ → ℤ := fun u => 2*u+1
  have eq : A=B.image f ∪ C.image g := by
    ext x
    rw [mem_union,mem_image,mem_image]
    constructor
    · intro X
      rcases (show x=2*(x/2) ∨ x=2*(x/2)+1 by omega) with a|a
      · exact Or.inl ⟨x/2,(E _).mp (a ▸ X : 2*(x/2)∈A),a.symm⟩
      · exact Or.inr ⟨x/2,(O _).mp (a ▸ X : 2*(x/2)+1∈A),a.symm⟩
    · rintro (⟨u,U,rfl⟩|⟨u,U,rfl⟩)
      · exact (E _).mpr U
      · exact (O _).mpr U
  have dis : Disjoint (B.image f) (C.image g) := by
    apply disjoint_left.mpr
    intro x X Y
    obtain ⟨u,_,rfl⟩ := mem_image.mp X
    obtain ⟨v,_,e⟩ := mem_image.mp Y
    unfold f g at e
    omega
  have F : Function.Injective f := by intro x y h;unfold f at h;omega
  have G : Function.Injective g := by intro x y h;unfold g at h;omega
  rw [eq,card_union_of_disjoint dis,card_image_of_injective _ F,card_image_of_injective _ G]

theorem zero (p:ℕ) : spec 0 p = if p=0 then {0} else ∅ := by
  cases p <;> simp [spec,Clock24.odds,ForestDeltaError.err,CrossScale.run]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBranchSplit.split, #[`Finset.card_union_of_disjoint,`Finset.card_image_of_injective]),
      (`ForestBranchSplit.zero, #[`ForestRectSpectrum.spec])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBranchSplit
