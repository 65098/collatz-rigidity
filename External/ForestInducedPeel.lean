import GuardMissPeel

namespace ForestInducedPeel
open GuardMissEnergy GuardTwinEnergy GuardBloomCost GuardSourceTower GuardMissPeel
open ForestMenuResidual ForestMenuEnergy Finset Classical Filter IslandPortMenuFee
noncomputable section
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
variable (D : ActiveWalk.Budget)
local notation "Q" => S K A C Z
theorem budget : ∃ B : ℝ, 0≤B ∧ ∀ U : Family, (∀ i, U i ⊆ Q i) → ∀ H V R n,
    (∀ t<n, valid K A C Z H (V t)) → (∀ t<n, 0≤R t) →
    total U H ≤ total (stage U H V R n) H + 8*capital D*∑ t∈range n, (R t+B) := by
  obtain ⟨B,b,z⟩ := GuardMissInduced.cap K A C Z D
  refine ⟨B,b,fun U s H V R n => ?_⟩
  induction n with
  | zero => intros;simp [stage]
  | succ n ih =>
    intro a r
    have f := ih (fun t l => a t (by omega)) (fun t l => r t (by omega))
    have g := z H (V n) (a n (by omega)) _ (fun i => (GuardMissPeel.sub U H V R n i).trans (s i)) (R n) (r n (by omega))
    rw [sum_range_succ]
    linarith only [f,g,GuardMissPeel.step U H V R n]

def rest (E : Family) (i : ℕ) := Q i \ E i

theorem uniform (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (a : IslandPortIterLog.Valid A)
    (p : FitsBook C Z) {E : Family} (e : Summable (mass E))
    (n : ℕ) (R : ℕ → ℝ) (r : ∀ t<n, 0≤R t) (M : ℝ) :
    ∀ᶠ H in atTop, ∀ V : ℕ → Selection, (∀ t<n, valid K A C Z H (V t)) →
      M < total (stage (rest K A C Z E) H V R n) H := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  obtain ⟨B,_,g⟩ := ForestInducedPeel.budget K A C Z D
  let U := rest K A C Z E
  have nonsum : ¬Summable (mass U) :=
    ForestRich.remove (ForestMenuEnergy.survives K A C Z a p bad) e
  have big : ∃ N, M + 8*capital D*(∑ t∈range n, (R t+B)) < total U N := by
    by_contra! b
    exact nonsum (summable_of_sum_range_le (fun _ => by unfold mass;positivity) b)
  obtain ⟨N,b⟩ := big
  filter_upwards [eventually_ge_atTop N] with H l
  intro V v
  have m : total U N ≤ total U H :=
    sum_le_sum_of_subset_of_nonneg (range_mono l) (fun _ _ _ => by unfold mass;positivity)
  exact lt_of_add_lt_add_right ((b.trans_le m).trans_le
    (g U (fun _ => sdiff_subset) H V R n v r))

theorem grows (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (a : IslandPortIterLog.Valid A)
    (p : FitsBook C Z) {E : Family} (e : Summable (mass E))
    (n : ℕ) (R : ℕ → ℝ) (r : ∀ t<n, 0≤R t)
    (V : ℕ → ℕ → Selection) (v : ∀ H, ∀ t<n, valid K A C Z H (V H t)) :
    Tendsto (fun H => total (stage (rest K A C Z E) H (V H) R n) H) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [uniform K A C Z bad a p e n R r M] with H l
  exact (l (V H) (v H)).le

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestInducedPeel.budget, #[`GuardMissInduced.cap, `GuardMissPeel.step, `GuardMissPeel.sub]),
      (`ForestInducedPeel.uniform, #[`ForestInducedPeel.budget, `ForestRich.remove, `ForestMenuEnergy.survives]),
      (`ForestInducedPeel.grows, #[`ForestInducedPeel.uniform])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestInducedPeel
