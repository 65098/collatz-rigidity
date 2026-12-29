import ForestTriTwinHit

namespace ForestTriColor
open ForestGateFamily Finset

theorem choosePair {J:Finset ℕ} {P:Fin 4→Fin 4→ℕ→Prop} {n:ℕ}
    (h:2^128≤n) (B:165*height n/1000≤J.card) (H:∀ j∈J,∃ i k:Fin 4,i≠k ∧ P i k j) :
    ∃ i k:Fin 4,i≠k ∧ ∃ K⊆J,height n/100≤K.card ∧ ∀ j∈K,P i k j := by
  have pick (j:ℕ) : ∃ c:Fin 4 × Fin 4,j∈J → c.1≠c.2 ∧ P c.1 c.2 j := by
    by_cases t:j∈J
    · obtain ⟨i,k,l,g⟩ := H j t
      exact ⟨(i,k),fun _=>⟨l,g⟩⟩
    exact ⟨(0,0),fun e=>(t e).elim⟩
  choose f A using pick
  have fee : Fintype.card (Fin 4 × Fin 4)*(height n/100)<J.card := by
    have := (StripPoolRates.room h).1
    rw [Fintype.card_prod,Fintype.card_fin]
    omega
  obtain ⟨K,S,D,G⟩ := IslandPortRatioFutureSync.pigeon f fee
  obtain ⟨x,X⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt D)
  refine ⟨(f x).1,(f x).2,(A x (S X)).1,K,S,D.le,?_⟩
  intro j L
  rw [G x X j L]
  exact (A j (S L)).2

theorem trim {n:ℕ} {J:Finset ℕ} (h:2^128≤n) (B:19*height n/100≤J.card) :
    165*height n/1000≤(J.filter fun j=>height n/50<j).card := by
  have size := (StripPoolRates.room h).1
  have sub : (J.filter fun j=>¬height n/50<j) ⊆ range (height n/50+1) := by
    intro j L
    exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (mem_filter.mp L).2))
  have c := card_le_card sub
  rw [card_range] at c
  have e := card_filter_add_card_filter_not (s:=J) (fun j=>height n/50<j)
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriColor.trim, #[`Finset.card_filter_add_card_filter_not,`StripPoolRates.room]),
      (`ForestTriColor.choosePair, #[`StripPoolRates.room,`IslandPortRatioFutureSync.pigeon])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriColor
