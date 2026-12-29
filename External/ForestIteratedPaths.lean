import ForestForkPaths
import GuardPeelFan

namespace ForestIteratedPaths
open GuardMissPeel ForestMenuResidual ForestForkPaths IslandPortRealMenu Filter
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
local notation "Q" => ForestCombined.P K A C Z

def Ready (H : ℕ) (V : ℕ → Selection) (R : ℕ → ℝ) (n m D r : ℕ) :=
  ∀ t<n+1, ∀ i, ∀ x∈stage Q H V R (t+1) i,
    ForestFork.Fork (stage Q H V R t) H (V t) m (2*D) i x ∧
    Grid (stage Q H V R t) H (V t) m D r i x

theorem forced (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (a : IslandPortIterLog.Valid A)
    (p : IslandPortMenuFee.FitsBook C Z) (n m D r j0 : ℕ)
    (d : 384≤D) (r0 : 0<r) (u : r≤M D) (b : m*m*r≤M D) :
    ∃ R : ℕ → ℝ, ∀ᶠ H in atTop, ∀ V : ℕ → Selection,
      (∀ t<n+1, valid K A C Z H (V t)) →
      Ready K A C Z H V R n m D r ∧
      ∃ i≥j0, i<H ∧ (stage Q H V R (n+1) i).Nonempty := by
  obtain ⟨B⟩ := ActiveWalk.existsBudget
  let q := 2*D*(m+1)
  let R := fun _ : ℕ => max (97*(m:ℝ)) (GuardPeelRank.rate B q)
  have h : 2*D*(m+1)≤q^2 := by
    change q≤q^2
    nlinarith
  refine ⟨R,?_⟩
  filter_upwards [ForestCombined.uniform K A C Z bad a p n R
    (fun _ _ => le_trans (by positivity) (le_max_left _ _)) j0] with H e
  intro V v
  obtain ⟨i,l,w,x,g⟩ := e V v
  refine ⟨?_,i,l,w,x,g⟩
  intro t _ j y z
  have f := GuardPeelFan.fork K A C Z B (U:=Q) (fun _ => Finset.Subset.refl _)
    z (by omega : 0<2*D) (le_max_left _ _) (le_max_right _ _) h
  exact ⟨f,grid d r0 u b f⟩

open Lean in
run_cmd do
  let n := `ForestIteratedPaths.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`ForestCombined.uniform, `GuardPeelFan.fork, `ForestForkPaths.grid, `ActiveWalk.existsBudget] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestIteratedPaths
