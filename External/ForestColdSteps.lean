import ForestRatioScale
namespace ForestColdSteps
open Finset

theorem count {α : Type} [Fintype α] (J : ℕ → α) (D : α → ℤ) (m : ℕ)
    (h : ∀ t<m,D (J t) ≤ D (J (t+1))) :
    ((Finset.range m).filter fun t => D (J t)<D (J (t+1))).card ≤ Fintype.card α := by
  have mono (i j : ℕ) (a : i≤j) (b : j≤m) : D (J i) ≤ D (J j) := by
    induction j, a using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (h j b)
  have strict (i j : ℕ) (s : D (J i)<D (J (i+1))) (l : i<j) (q : j<m) :
      D (J i)<D (J j) := s.trans_le (mono _ _ l q.le)
  rw [←card_univ]
  apply card_le_card_of_injOn J (fun _ _ => mem_univ _)
  intro i u j v e
  obtain ⟨p,s⟩ := mem_filter.mp u
  obtain ⟨q,t⟩ := mem_filter.mp v
  rcases lt_trichotomy i j with a|a|a
  · exact ((strict i j s a (mem_range.mp q)).ne (congrArg D e)).elim
  · exact a
  · exact ((strict j i t a (mem_range.mp p)).ne (congrArg D e.symm)).elim

open Lean in
run_cmd do
  let n := `ForestColdSteps.count
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Nat.le_induction,`Finset.card_le_card_of_injOn] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestColdSteps
