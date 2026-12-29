import ForestGateResult

namespace ForestGateWindow
open ForestGateFamily GuardDualTable Finset GuardLinkFlowReal IslandPortRatioFutureCode
open ForestSharpEdge ForestGateResult IslandPortRatioRelayResult IslandPortRatioRelayDrop
open Clock24 CrossScale
variable {n : ℕ} {D : ℕ → Data n} {W : Finset ℕ} {F : ℕ → Key n}

theorem late (s : Screen D W F) (a : 2^128≤n) (c : Coord n) (t z : ℕ)
    (e : ∀ x∈W,run (out (D x) c.1 c.2) t=z) : 476*height n<100*t := by
  obtain ⟨f,_,h⟩ := s
  have k := (StripPoolRates.room a).1
  obtain ⟨v,d,_⟩ := h (height n/1000) le_rfl (by unfold IslandPortRatioRelayTop.top;omega)
  have big : 1<2^(height n/1000-height n/100000) := by
    exact Nat.one_lt_pow (by omega) (by decide)
  have u := v 0 (mem_range.mpr (by omega))
  have w := v 1 (mem_range.mpr big)
  have ne := (d 0 (mem_range.mpr (by omega)) 1 (mem_range.mpr big) (by decide)).2
    _ u rfl _ w rfl c.1 c.2 c.1 c.2
  have l : deadline n (height n/1000)<t := lt_of_not_ge fun T =>
    ne t T t T ((e _ u).trans (e _ w).symm)
  have := ForestGateTimes.late a
  omega

theorem window (s : Screen D W F) (a : 2^128≤n) (c : Coord n) :
    ∃ t≤5*height n,476*height n<100*t ∧ ∃ z≤2^stop n,∃ q,
      ∀ x∈W,run (out (D x) c.1 c.2) t=z ∧ odds (out (D x) c.1 c.2) t=q := by
  have lower := late s a c
  obtain ⟨_,h,_⟩ := s
  obtain ⟨t,T,z,Z,q,Q⟩ := h c
  exact ⟨t,T,lower t z (fun x X => (Q x X).1),z,Z,q,Q⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateWindow.late, #[`ForestGateTimes.late,`StripPoolRates.room]),
      (`ForestGateWindow.window, #[`ForestGateWindow.late])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateWindow
