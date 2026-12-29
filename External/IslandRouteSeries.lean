import IslandWindow
import Proofs.IslandRoute

namespace IslandRouteSeries
open GateTest OrbitBirth IslandWindow

theorem weighted (bad : ∃ x, 0<x ∧ ¬Converges x) (Q : ℕ → Prop)
    (H s d : ℕ) (w : ℕ → ℕ)
    (bound : ∀ h ≥ H, islands (2^(h+s)) ≤ w h * block Q h d) :
    ¬Summable (fun h : ℕ => (w h : ℝ) * ((block Q h d : ℝ)/2^h)) := by
  intro hs
  apply OrbitBirthSeries.isolated bad
  apply (summable_nat_add_iff s).mp
  apply (summable_nat_add_iff H).mp
  apply Summable.of_nonneg_of_le (fun i => by unfold OrbitBirthSeries.rate; positivity)
    _ ((summable_nat_add_iff H).mpr hs)
  intro i
  unfold OrbitBirthSeries.rate
  have b : (islands (2^(i+H+s)) : ℝ) ≤ (w (i+H) : ℝ) * block Q (i+H) d := by
    exact_mod_cast bound (i+H) (Nat.le_add_left _ _)
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) b (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

theorem transfer (bad : ∃ x, 0<x ∧ ¬Converges x) (Q : ℕ → Prop)
    (H s d C : ℕ) (bound : ∀ h ≥ H, islands (2^(h+s)) ≤ C * block Q h d) :
    ¬Summable (fun h : ℕ => (block Q h 1 : ℝ)/2^h) := by
  intro hs
  exact weighted bad Q H s d (fun _ => C) bound ((widen Q hs d).mul_left (C:ℝ))

theorem varying (bad : ∃ x, 0<x ∧ ¬Converges x)
    {H b : ℕ} {L E : ℕ → ℕ} {P : ℕ → ℕ → ℕ} {Q : ℕ → Prop}
    (pos : ∀ h ≥ H, ∀ i < L h, 0 < P h i ∧ P h i ≤ 2^b)
    (large : ∀ h ≥ H, E h ≤ 2^h)
    (route : ∀ h ≥ H, IslandRoute.Route h (L h) (E h) (P h) Q) :
    ¬Summable (fun h : ℕ => ((L h*(2*E h+1) : ℕ) : ℝ) *
      ((block Q h (b+2) : ℝ)/2^h)) :=
  weighted bad Q H 4 (b+2) (fun h => L h*(2*E h+1))
    (IslandRoute.varying pos large route)

theorem bounded (bad : ∃ x, 0<x ∧ ¬Converges x)
    {H b C : ℕ} {L E : ℕ → ℕ} {P : ℕ → ℕ → ℕ} {Q : ℕ → Prop}
    (pos : ∀ h ≥ H, ∀ i < L h, 0 < P h i ∧ P h i ≤ 2^b)
    (large : ∀ h ≥ H, E h ≤ 2^h)
    (route : ∀ h ≥ H, IslandRoute.Route h (L h) (E h) (P h) Q)
    (cap : ∀ h ≥ H, L h*(2*E h+1) ≤ C) :
    ¬Summable (fun h : ℕ => (block Q h 1 : ℝ)/2^h) :=
  transfer bad Q H 4 (b+2) C (fun h l =>
    (IslandRoute.varying pos large route h l).trans (Nat.mul_le_mul_right _ (cap h l)))

theorem fixed (bad : ∃ x, 0<x ∧ ¬Converges x)
    {H b L E : ℕ} {P : ℕ → ℕ} {Q : ℕ → Prop}
    (pos : ∀ i<L, 0<P i ∧ P i≤2^b) (large : E≤2^H)
    (route : ∀ h ≥ H, IslandRoute.Route h L E P Q) :
    ¬Summable (fun h : ℕ => (block Q h 1 : ℝ)/2^h) :=
  transfer bad Q H 4 (b+2) (L*(2*E+1)) (IslandRoute.fixed pos large route)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`IslandRouteSeries.weighted, #[`OrbitBirthSeries.isolated]),
      (`IslandRouteSeries.transfer, #[`IslandRouteSeries.weighted, `IslandWindow.widen]),
      (`IslandRouteSeries.varying, #[`IslandRouteSeries.weighted, `IslandRoute.varying]),
      (`IslandRouteSeries.bounded, #[`IslandRouteSeries.transfer, `IslandRoute.varying]),
      (`IslandRouteSeries.fixed, #[`IslandRouteSeries.transfer, `IslandRoute.fixed])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end IslandRouteSeries
