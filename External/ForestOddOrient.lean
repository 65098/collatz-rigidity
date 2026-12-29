import ForestOddGoodPrice
import ForestOddGoodDegree

namespace ForestOddOrient
open ForestGateFamily FloorVisits Clock24 Finset ForestOddGoodDegree ForestOddLinear IslandPortRatioRelayDrop

theorem orient {n t q z : ℕ} {A : Finset ℕ} (h : 2^128≤n)
    (B : 2^(height n/3-85*height n/1000000)<A.card) (f : ℕ → ℕ)
    (L : ∀ y∈A,Landing (2^(stop n)) y z t ∧ odds y t=q)
    (R : ∀ y∈A,Landing (2^(stop n)) (f y) z t ∧ odds (f y) t=q)
    (P : ∀ y∈A,y%2^(height n/3)=f y%2^(height n/3))
    (D : ∀ y∈A,Far n t q z y (f y)) :
    ∃ C⊆A,2^(height n/3-86*height n/1000000)<C.card ∧
      ((∀ y∈C,Many n t q y (f y)) ∨ (∀ y∈C,Many n t q (f y) y)) := by
  classical
  let M := fun y => Many n t q y (f y)
  have size := (ForestOddGoodPrice.half h).trans_lt B
  rw [←card_filter_add_card_filter_not M] at size
  by_cases s : 2^(height n/3-86*height n/1000000)<(A.filter M).card
  · exact ⟨_,filter_subset _ _,s,Or.inl fun _ I => (mem_filter.mp I).2⟩
  refine ⟨A.filter fun y => ¬M y, filter_subset _ _,by omega,Or.inr ?_⟩
  intro y I
  obtain ⟨Y,e⟩ := mem_filter.mp I
  exact (direction (L y Y).1 (R y Y).1 (L y Y).2 (R y Y).2 (P y Y) (D y Y)).resolve_left e

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddOrient.orient, #[`ForestOddGoodPrice.half,`ForestOddLinear.direction])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddOrient
