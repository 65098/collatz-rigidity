import EightSplit
import IslandTenLift

namespace TenRemove
open GateTest EightResidue EightSplit IslandWindow IslandTenLift PrimitiveRoots FloorUnion

theorem count (h : ℕ) :
    pairs h ≤ block (fun y => remaining y ∧ Apart y) h 15 := by
  unfold pairs block
  rw [← Nat.one_mul (tally (fun y => 2^h ≤ y ∧ remaining y ∧ Apart y) _)]
  apply sumCover _ _ (fun y k => Row k y)
  · rintro k l ⟨a,d⟩
    obtain ⟨y,p,q⟩ := project k d
    rw [pow_succ] at l
    rw [pow_add, show (2:ℕ)^15=32768 by decide]
    refine ⟨y,?_,⟨?_,⟨⟨q,?_,?_⟩,?_⟩,apart p⟩,p⟩ <;>
      rcases p with u|u|u|u <;> omega
  intro y _ _
  apply cover _ (fun _ k => Row k y)
  · exact fun k _ h => ⟨0,by decide,h⟩
  exact fun _ _ _ _ _ _ p q => IslandTenLift.unique p q

theorem pass (s : Summable restRate) : Summable pairRate := by
  apply Summable.of_nonneg_of_le (fun h => by unfold pairRate; positivity)
    _ (IslandWindow.widen remaining s 15)
  intro h
  unfold pairRate
  apply div_le_div_of_nonneg_right _ (by positivity)
  suffices e : pairs h ≤ block remaining h 15 by exact_mod_cast e
  apply le_trans (count h)
  unfold block tally
  apply HubVariance.mono
  intro y _
  by_cases p : 2^h ≤ y ∧ remaining y ∧ Apart y
  · simp [WordCover.bit,p]
  · simp [WordCover.bit,p]

theorem deep (bad : ∃ x, 0<x ∧ ¬Converges x) : ¬Summable EightSplit.restRate :=
  fun s => EightSplit.progression bad s (pass s)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`TenRemove.count, #[`IslandTenLift.project, `IslandTenLift.unique, `IslandTenLift.apart]),
      (`TenRemove.pass, #[`TenRemove.count, `IslandWindow.widen]),
      (`TenRemove.deep, #[`EightSplit.progression, `TenRemove.pass])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end TenRemove
