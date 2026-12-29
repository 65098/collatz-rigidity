import GuardDualTable

namespace ForestTriSpan
open GuardDualTable Finset

theorem span {n : ℕ} (a : 2≤n) {D : Data n} (d : Ok D) :
    ∃ j r k, D.h k<D.h r ∧ D.h r<D.h j ∧ n/2≤D.h j-D.h r ∧ n/2≤D.h r-D.h k := by
  obtain ⟨k,_,lo⟩ := exists_min_image univ D.h univ_nonempty
  obtain ⟨j,_,hi⟩ := exists_max_image univ D.h univ_nonempty
  let L := Ico (D.h k) (D.h k+n/2)
  let U := Ioc (D.h j-n/2) (D.h j)
  have size : (L ∪ U).card≤n := by
    apply (card_union_le _ _).trans
    rw [show L=Ico (D.h k) (D.h k+n/2) from rfl,show U=Ioc (D.h j-n/2) (D.h j) from rfl,
      Nat.card_Ico,Nat.card_Ioc]
    omega
  have fail : ¬ univ.image D.h ⊆ L ∪ U := by
    intro h
    have w := (card_le_card h).trans size
    rw [card_image_of_injective _ d.1,card_univ,Fintype.card_fin] at w
    omega
  obtain ⟨x,m,h⟩ := not_subset.mp fail
  obtain ⟨r,v,rfl⟩ := mem_image.mp m
  have l := lo r v
  have u := hi r v
  simp only [L,U,mem_union,mem_Ico,mem_Ioc] at h
  exact ⟨j,r,k,by omega,by omega,by omega,by omega⟩

open Lean in
run_cmd do
  let n := `ForestTriSpan.span
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardDualTable.Ok, `Finset.card_image_of_injective, `Finset.card_union_le] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestTriSpan
