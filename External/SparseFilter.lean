import IslandDiagonal

namespace SparseFilter
open Filter GuardRunStack

/-- Removing a set of summable normalized shell counts preserves divergence. -/
theorem remove (P Q : ℕ → ℕ → Prop) (d : ¬Summable (rate P)) (s : Summable (rate Q)) :
    ¬Summable (rate (fun h t => P h t ∧ ¬Q h t)) := by
  intro rem
  apply d
  apply Summable.of_nonneg_of_le (fun h => by unfold rate; positivity) _ (s.add rem)
  intro h
  simp only [rate, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast GuardRunPack.split (P h) (Q h) (2*2^h)

/-- The threshold depends only on the exceptions and works for every P.
No nesting of the exception sets in the first parameter is required. -/
theorem diagonal (E : ℕ → ℕ → ℕ → Prop) (s : ∀ c, Summable (rate (E c))) :
    ∃ C : ℕ → ℕ, Tendsto C atTop atTop ∧ ∀ P : ℕ → ℕ → Prop,
      ¬Summable (rate P) → ¬Summable (rate (fun h t => P h t ∧ ¬E (C h) h t)) := by
  obtain ⟨C,g,u⟩ := IslandDiagonal.select (fun c => rate (E c))
    (fun c h => by unfold rate; positivity) s
  exact ⟨C,g,fun P d => remove P (fun h => E (C h) h) d u⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`SparseFilter.remove, #[`GuardRunPack.split]),
      (`SparseFilter.diagonal, #[`IslandDiagonal.select, `SparseFilter.remove])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end SparseFilter
