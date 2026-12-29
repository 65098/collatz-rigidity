import StripTriPeel

namespace ForestTriEdges
open StripGateCore StripTriPeel Finset

theorem lower {A B : ℕ} {S : Edges} (u : S.Nonempty) (s : bi A B S) :
    (A+1)*(B+1) ≤ S.card := by
  obtain ⟨p,m⟩ := u
  let I := row S Prod.snd p
  let F := row S Prod.fst
  have apart : Set.PairwiseDisjoint (I : Set (ℕ × ℕ)) F := by
    intro q h r k ne
    apply disjoint_left.mpr
    intro y a b
    exact ne (Prod.ext ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
      ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm))
  have sub : I.biUnion F ⊆ S := by
    intro y e
    obtain ⟨q,_,b⟩ := mem_biUnion.mp e
    exact (mem_filter.mp b).1
  apply (Nat.mul_le_mul_right (B+1) (show A+1 ≤ I.card from (s p m).2)).trans
  apply le_trans _ (card_le_card sub)
  rw [card_biUnion apart,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun q h => (s q (mem_filter.mp h).1).1

open Lean in
run_cmd do
  let n := `ForestTriEdges.lower
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripTriPeel.bi, `Finset.card_biUnion, `Finset.sum_le_sum] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestTriEdges
