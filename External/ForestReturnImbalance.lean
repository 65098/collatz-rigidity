import ForestSplitResult

namespace ForestReturnImbalance
open Clock24 Finset CrossScale ForestOddDistance ForestOddRank

theorem clocks {x y u p : ℕ} (X:odds x u=p) (Y:odds y u=p) :
    (diff x y u p).card≤((range u).filter fun j=> odds x (j+1)≠odds y (j+1)).card := by
  have mono (z a b : ℕ) (l : a≤b) : odds z a ≤ odds z b := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [ChargeLanding.splitOdds]
    omega
  have pick (i) (I : i∈diff x y u p) :
      ∃ j<u, odds x (j+1)≠odds y (j+1) ∧ max (odds x j) (odds y j)=i := by
    obtain ⟨m,ne⟩ := mem_filter.mp I
    have l := mem_range.mp m
    obtain ⟨a,A,b,c,d⟩ := value (x:=x) (t:=u) (l.trans_eq X.symm)
    obtain ⟨e,E,f,g,h⟩ := value (x:=y) (t:=u) (l.trans_eq Y.symm)
    rcases lt_trichotomy a e with r|r|r
    · have w := mono y (a+1) e r
      have v := mono y a e r.le
      refine ⟨a,A,?_,by omega⟩
      rw [odds,c]
      omega
    · exact (ne (d.trans ((congrArg (fun j : ℕ => 2^j) r).trans h.symm))).elim
    · have w := mono x (e+1) a r
      have v := mono x e a r.le
      refine ⟨e,E,?_,by omega⟩
      rw [odds,odds,g]
      rw [odds] at w
      omega
  choose! J B Q using pick
  apply card_le_card_of_injOn J
  · exact fun i I => mem_filter.mpr ⟨mem_range.mpr (B i I),(Q i I).1⟩
  intro i I k K e
  exact (Q i I).2.symm.trans ((congrArg (fun j => max (odds x j) (odds y j)) e).trans (Q k K).2)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReturnImbalance.clocks, #[`ForestOddRank.value,`ChargeLanding.splitOdds,`Finset.card_le_card_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestReturnImbalance
