import ForestRatioScale
namespace ForestColdPalette
open Finset

theorem extract {α : Type} [Fintype α] (V : α → ℕ → ℕ) (N R : ℕ) (p : 0<R) :
    ∃ S⊆Finset.range N, N≤R^Fintype.card α*S.card ∧
      ∀ x∈S,∀ y∈S,∀ i, (R:ℤ) ∣ (V i x:ℤ)-V i y := by
  classical
  let key (x : ℕ) (i : α) : Fin R := ⟨V i x % R,Nat.mod_lt _ p⟩
  let fiber (c : α → Fin R) := (range N).filter fun x => key x=c
  letI : Nonempty (α → Fin R) := ⟨fun _ => ⟨0,p⟩⟩
  obtain ⟨c,_,h⟩ := exists_max_image univ (fun c => (fiber c).card) univ_nonempty
  refine ⟨fiber c,filter_subset _ _,?_,?_⟩
  · calc
      N = (range N).card := (card_range _).symm
      _ ≤ (univ.biUnion fiber).card := card_le_card fun x q =>
        mem_biUnion.mpr ⟨key x,mem_univ _,mem_filter.mpr ⟨q,rfl⟩⟩
      _ ≤ _ := card_biUnion_le.trans ((sum_le_sum h).trans (by simp))
  intro x hx y hy i
  have e : key y=key x := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
  exact Nat.modEq_iff_dvd.mp (show Nat.ModEq R (V i y) (V i x) from
    congrArg Fin.val (congrFun e i))

open Lean in
run_cmd do
  let n := `ForestColdPalette.extract
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.exists_max_image,`Finset.card_biUnion_le,`Nat.modEq_iff_dvd] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestColdPalette
