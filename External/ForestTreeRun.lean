import ForestBranchResult

namespace ForestTreeRun
open ForestGateFamily ForestOddTight Finset

theorem run {n : ℕ} (h:2^128≤n) (P:ℕ→Prop) [DecidablePred P]
    (L:((Finset.range ((gate n+3)/4)).filter fun j=>¬P j).card<2000*height n/1000000) :
    ∃ j, j+56≤gate n/4 ∧ ∀ d<56,P (j+d) := by
  classical
  by_contra! H
  let m := 2000*height n/1000000
  have r : 56*m≤gate n/4 := by
    have size := (StripPoolRates.room h).1
    unfold m gate IslandPortRatioRelayTop.top
    omega
  have bad (i : ℕ) : ∃ d, i<m → d<56 ∧ ¬P (56*i+d) := by
    by_cases a : i<m
    · obtain ⟨d,D,E⟩ := H (56*i) (by omega)
      exact ⟨d,fun _ => ⟨D,E⟩⟩
    exact ⟨0,fun b => (a b).elim⟩
  choose f F using bad
  apply L.not_ge
  change m≤_
  rw [←card_range m]
  apply card_le_card_of_injOn (fun i => 56*i+f i)
  · intro i I
    have b := mem_range.mp I
    obtain ⟨a,c⟩ := F i b
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),c⟩
  intro i I j J eq
  dsimp at eq
  have a := (F i (mem_range.mp I)).1
  have b := (F j (mem_range.mp J)).1
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeRun.run, #[`StripPoolRates.room,`Finset.card_le_card_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTreeRun
