import ForestCorePeel
import ForestCorePairs

namespace ForestCoreClique
open ForestCorePeel ForestCorePairs GuardPeelPack ForestMenuResidual ForestMenuEnergy
open IslandPortMenuFee Finset Classical Filter
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)

def ExistsClique (m j0 : ℕ) : Prop :=
  ∃ (y : ℕ) (T : Finset ℕ), m≤T.card ∧
    (∀ u∈T, j0≤u ∧ y%2^(u+1)∈U K A C Z u) ∧ spaced T ∧
    ∀ u∈T, ∀ k∈T, k<u → branch (S K A C Z) u k (y%2^(u+1))

theorem forced (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (a : IslandPortIterLog.Valid A)
    (p : FitsBook C Z) (m j0 : ℕ) : ExistsClique K A C Z m j0 := by
  obtain ⟨N,f⟩ := ForestCorePairs.pairs (fits K A C Z) (large K A C Z)
  let L := max j0 N
  let R : ℕ → ℝ := fun _ => 97*((L:ℝ)+m)
  let V : ℕ → Selection := fun _ _ _ => ∅
  obtain ⟨H,h⟩ := (witness K A C Z bad a p 0 R (fun _ _ => by unfold R; positivity) L).exists
  have ok : ∀ t<0+1, valid K A C Z H (V t) := by
    intro t _ j _ y _
    simp [V,ForestMenuExtract.Covers]
  obtain ⟨j,_,_,y,_,_,_,e⟩ := h V ok
  obtain ⟨T,s,g,b,v⟩ := f e
  have sz : L+m<T.card := by
    have c : (L:ℝ)+m<T.card := lt_of_mul_lt_mul_left b (by norm_num : (0:ℝ)≤97)
    exact_mod_cast c
  let D := T \ range L
  have incl : D ⊆ T := sdiff_subset
  have big {u : ℕ} (t : u∈D) : j0≤u ∧ N≤u :=
    max_le_iff.mp (le_of_not_gt fun z => (Finset.mem_sdiff.mp t).2 (mem_range.mpr z))
  refine ⟨y,D,?_,?_,?_,?_⟩
  · have l := Finset.le_card_sdiff (t:=T) (s:=range L)
    rw [card_range] at l
    unfold D;omega
  · intro u t
    exact ⟨(big t).1,(mem_filter.mp (Finset.mem_sdiff.mp (s (incl t))).1).2.2⟩
  · exact fun k t u q => g k (mem_insert_of_mem (incl t)) u (mem_insert_of_mem (incl q))
  · exact fun u t k q => v u (mem_insert_of_mem (incl t)) (big t).2 k (incl q)

theorem sufficient (a : IslandPortIterLog.Valid A) (p : FitsBook C Z)
    (q : ∃ m j0, ¬ExistsClique K A C Z m j0) : CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x l
  by_contra b
  obtain ⟨m,j0,z⟩ := q
  exact z (forced K A C Z ⟨x,l,b⟩ a p m j0)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCoreClique.forced, #[`ForestCorePeel.witness, `ForestCorePairs.pairs]),
      (`ForestCoreClique.sufficient, #[`ForestCoreClique.forced, `CollatzGoal.criterion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestCoreClique
