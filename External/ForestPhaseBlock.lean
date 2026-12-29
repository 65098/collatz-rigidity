import ForestPhaseReverse

namespace ForestPhaseBlock
open ForestGateFamily FloorVisits Clock24 CrossScale ForestOddTight Finset

theorem block {n u p : ℕ} {W:Finset ℕ} (h:2^128≤n) (T:u≤5*height n) (U:height n/3≤u)
    (L:∀ x∈W,Landing (2^gate n) x (run x u) u ∧ odds x u=p)
    (H:∀ x∈W,x≤2^(IslandPortRatioRelayTop.top n)) :
    ∃ A⊆W,W.card≤2*A.card ∧ ∃ Q:ℕ→ℕ,∀ x∈A,x/2^(height n/3)=Q (run x u) := by
  classical
  let q := fun x : ℕ => x/2^(height n/3)
  let P := fun x => q x%2=0
  have sel : ∃ A⊆W,W.card≤2*A.card ∧ ∀ x∈A,∀ y∈A,q x%2=q y%2 := by
    have c := card_filter_add_card_filter_not (s:=W) P
    by_cases b : W.card≤2*(W.filter P).card
    · refine ⟨_,filter_subset P W,b,?_⟩
      intro x X y Y
      exact (show q x%2=0 from (mem_filter.mp X).2).trans (show q y%2=0 from (mem_filter.mp Y).2).symm
    · refine ⟨_,filter_subset (fun x=>¬P x) W,by omega,?_⟩
      intro x X y Y
      have a : q x%2≠0 := (mem_filter.mp X).2
      have d : q y%2≠0 := (mem_filter.mp Y).2
      omega
  obtain ⟨A,s,b,g⟩ := sel
  have ex (z : ℕ) : ∃ v,∀ x∈A,run x u=z → q x=v := by
    let V := A.filter fun x => run x u=z
    by_cases e : V.Nonempty
    · have sub : V⊆W := (filter_subset _ A).trans s
      have R := ForestPhaseReverse.reverse (W:=V) (z:=z) (p:=p) h T U
        (fun x X => by rw [←(mem_filter.mp X).2];exact L x (sub X)) (fun x X => H x (sub X))
      obtain ⟨y,Y⟩ := e
      refine ⟨q y,?_⟩
      intro x X E
      have m : x∈V := mem_filter.mpr ⟨X,E⟩
      have a : q x≤q y+1 := R x m y Y
      have d : q y≤q x+1 := R y Y x m
      have t := g x X y (mem_filter.mp Y).1
      omega
    · exact ⟨0, fun x X E => (e ⟨x,mem_filter.mpr ⟨X,E⟩⟩).elim⟩
  choose Q R using ex
  exact ⟨A,s,b,Q,fun x X => R _ x X rfl⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseBlock.block, #[`ForestPhaseReverse.reverse,`Finset.card_filter_add_card_filter_not])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseBlock
