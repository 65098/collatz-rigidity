import ForestOddRoom
import ForestOddStack
namespace ForestOddBases
open ForestGateFamily GuardDualTable ForestOddStack IslandPortRatioRelayMatch
open IslandPortRatioRelayDrop Finset

theorem bases {n : ℕ} {D : ℕ → Data n} {U : Finset ℕ} (h : 2^128≤n)
    (rows : ForestOddResult.RankedRows D U) (e : U.Nonempty) :
    ∃ A⊆U,2^(560*height n/1000000)<A.card ∧
      ∀ j d,Set.InjOn (fun i => mark (stop n+stride n) (D i) j d) A := by
  classical
  obtain ⟨i,I⟩ := e
  have room := ForestOddRoom.capacity h
  have big := (StripPoolRates.room h).1
  obtain ⟨A,s,p,L,_⟩ := rows i I (stop n) (stop n+stride n) le_rfl
    (by unfold stride;omega) (by unfold stride;omega)
  refine ⟨A,s.trans (filter_subset ..),?_,?_⟩
  · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by unfold stride;omega)) p
  intro j d
  obtain ⟨_,_,_,_,inj⟩ := L j d
  intro x X y Y eq
  exact inj X Y (congrArg (fun z => z%3^ForestTernarySync.exponent n (stop n) (stop n+stride n)) eq)

open Lean in
run_cmd do
  let n := `ForestOddBases.bases
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddRoom.capacity,`StripPoolRates.room,`ForestOddResult.RankedRows] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddBases
