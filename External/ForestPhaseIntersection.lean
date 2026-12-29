import ForestPhaseCount

namespace ForestPhaseIntersection
open Finset

theorem bound {V J : Finset ℕ} {p s : ℕ} {L H K : ℕ→ℕ} (N : J.Nonempty)
    (h : ∀ z∈V,∀ i∈J,L i≤K z ∧ K z≤H i)
    (e : ∀ z∈V,Nat.ModEq (3^p) (2^s*z) (K z)) :
    (V.image fun z=>z%3^p).card ≤ J.inf' N H+1-J.sup' N L := by
  apply ForestPhaseCount.count (s:=s) (A:=0)
  intro z Z
  refine ⟨K z, Finset.sup'_le N L (fun i I => (h z Z i I).1),
    Finset.le_inf' N H (fun i I => (h z Z i I).2), ?_⟩
  rw [zero_add]
  exact e z Z

open Lean in
run_cmd do
  let n := `ForestPhaseIntersection.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestPhaseCount.count,`Finset.sup'_le,`Finset.le_inf'] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestPhaseIntersection
