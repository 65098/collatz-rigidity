import ForestTreeRun
import ForestTreeWeight

namespace ForestTreeDouble
open ForestGateFamily ForestOddTight Finset

theorem both {n : ℕ} (h:2^128≤n) (P R:ℕ→Prop) [DecidablePred P] [DecidablePred R]
    (L:((Finset.range ((gate n+3)/4)).filter fun j=>¬P j).card<2000*height n/1000000)
    (M:((Finset.range ((gate n+3)/4)).filter fun j=>¬R j).card<2000*height n/1000000) :
    ∃ j, j+28≤gate n/4 ∧ ∀ d<28,P (j+d) ∧ R (j+d) := by
  classical
  let A := range ((gate n+3)/4)
  let S := fun j => P j ∧ R j
  have small : (A.filter fun j=>¬S j).card < 2*(2000*height n/1000000) := by
    have sub : (A.filter fun j=>¬S j) ⊆ (A.filter fun j=>¬P j) ∪ (A.filter fun j=>¬R j) := by
      intro j J
      obtain ⟨a,b⟩ := mem_filter.mp J
      by_cases p : P j
      · exact mem_union_right _ (mem_filter.mpr ⟨a,fun r=>b ⟨p,r⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨a,p⟩)
    rw [two_mul]
    exact ((card_le_card sub).trans (card_union_le ..)).trans_lt (Nat.add_lt_add L M)
  change ∃ j, j+28≤gate n/4 ∧ ∀ d<28,S (j+d)
  by_contra! H
  let m := 2*(2000*height n/1000000)
  have r : 28*m≤gate n/4 := by
    have size := (StripPoolRates.room h).1
    unfold m gate IslandPortRatioRelayTop.top
    omega
  have bad (i : ℕ) : ∃ d, i<m → d<28 ∧ ¬S (28*i+d) := by
    by_cases a : i<m
    · obtain ⟨d,D,E⟩ := H (28*i) (by omega)
      exact ⟨d,fun _ => ⟨D,E⟩⟩
    exact ⟨0,fun b => (a b).elim⟩
  choose f F using bad
  apply small.not_ge
  change m≤_
  rw [←card_range m]
  apply card_le_card_of_injOn (fun i => 28*i+f i)
  · intro i I
    have b := mem_range.mp I
    obtain ⟨a,c⟩ := F i b
    exact mem_filter.mpr ⟨mem_range.mpr (by change 28*i+f i < (gate n+3)/4;omega),c⟩
  intro i I j J eq
  dsimp at eq
  have a := (F i (mem_range.mp I)).1
  have b := (F j (mem_range.mp J)).1
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeDouble.both, #[`StripPoolRates.room,`Finset.card_le_card_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTreeDouble
