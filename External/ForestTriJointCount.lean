import ForestTriSimultaneous

namespace ForestTriJointCount
open ForestGateFamily ForestTriShared ForestTriTwinHit ForestTriSimultaneous Finset Classical

theorem count {n t:ℕ} {V J:Finset ℕ} {f:ℕ→ℕ} {X:Fin 4→ℕ→ℕ} {i k:Fin 4} {q:ℕ}
    (H:∀ j∈J,Layer n t V f X i k q j) :
    J.card*(2^(14*height n/100)+1) ≤
      (V.filter fun v=>∃ j∈J,alt f q j v ∧ change (X i) q j t v ∧ change (X k) q j t v).card := by
  let S := fun j => V.filter fun v=>alt f q j v ∧ change (X i) q j t v ∧ change (X k) q j t v
  have big (j) (D:j∈J) : 2^(14*height n/100)+1 ≤ (S j).card := by
    obtain ⟨_,_,W,U,B,_,P⟩ := H j D
    exact Nat.le_trans B (card_le_card (show W⊆S j from fun v Y=>mem_filter.mpr ⟨U Y,P v Y⟩))
  have dis : Set.PairwiseDisjoint (J: Set ℕ) S := by
    intro j _ r _ N
    exact disjoint_left.mpr fun v A B => N
      (ForestTriTwinHit.unique (mem_filter.mp A).2.1 (mem_filter.mp B).2.1)
  have low := sum_le_sum big
  rw [sum_const,smul_eq_mul,←card_biUnion dis] at low
  apply low.trans
  apply card_le_card
  intro v A
  obtain ⟨j,D,B⟩ := mem_biUnion.mp A
  exact mem_filter.mpr ⟨(mem_filter.mp B).1,j,D,(mem_filter.mp B).2⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriJointCount.count, #[`ForestTriTwinHit.unique,`Finset.card_biUnion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriJointCount
