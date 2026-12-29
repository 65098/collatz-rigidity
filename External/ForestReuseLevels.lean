import ForestReusePick

namespace ForestReuseLevels
open ForestGateFamily ForestOddTight Finset

theorem levels {n:ℕ} {K:Finset ℕ} (h:2^128≤n)
    (B:2^(gate n-186*height n/1000000)<K.card)
    (P:ℕ→ℕ→Prop) (g:ℕ→ℕ→ℕ)
    (H:∀ q∈K,∃ J:Finset ℕ,height n/100≤J.card ∧
      ∀ j∈J,P q j ∧ j<height n/5 ∧ g q j<3^(j+1)) :
    ∃ J:Finset ℕ,height n/100≤J.card ∧ ∀ j∈J,∃ U⊆K,2^(14*height n/100)<U.card ∧
      ∃ v,∀ q∈U,P q j ∧ g q j=v := by
  classical
  let good := fun j => ∃ U⊆K,2^(14*height n/100)<U.card ∧ ∃ v,∀ q∈U,P q j ∧ g q j=v
  let J := (range (height n/5)).filter good
  refine ⟨J,?_,fun _ I => (mem_filter.mp I).2⟩
  by_contra! small
  have miss (q) (Q:q∈K) : ∃ j, ¬good j ∧ P q j ∧ j<height n/5 ∧ g q j<3^(j+1) := by
    obtain ⟨L,c,F⟩ := H q Q
    have ne : ¬L⊆J := fun s => small.not_ge (c.trans (card_le_card s))
    obtain ⟨j,I,w⟩ := not_subset.mp ne
    exact ⟨j,fun a => w (mem_filter.mpr ⟨mem_range.mpr (F j I).2.1,a⟩),F j I⟩
  choose! j T using miss
  obtain ⟨U,S,b,E⟩ := ForestReusePick.pick h B j (fun q => g q (j q)) (fun q Q => (T q Q).2.2)
  obtain ⟨x,X⟩ := card_pos.mp ((Nat.two_pow_pos _).trans b)
  apply (T x (S X)).1
  refine ⟨U,S,b,g x (j x),?_⟩
  intro q Q
  obtain ⟨l,r⟩ := E q Q x X
  rw [l] at r
  exact ⟨l ▸ (T q (S Q)).2.1,r⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReuseLevels.levels, #[`ForestReusePick.pick,`Finset.card_le_card,`Finset.not_subset])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestReuseLevels
