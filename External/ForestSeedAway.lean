import ForestTopOne
namespace ForestSeedAway
open ForestGateFamily StripPoolSample StripPoolAfter StripPreSpan Finset StripNearTest

theorem away {n : ℕ} {P : Sample n} (a : 2^128≤n) (v : Valid P) (t : 2^height n ∈ P.1.U) :
    ∀ z∈lot P,z+(StripPreSpan.tol n-1)<2^height n := by
  have h := (StripPoolRates.room a).1
  have top : 2^height n ∈ shell n :=
    mem_Ioc.mpr ⟨Nat.pow_lt_pow_right (by decide) (by omega),le_rfl⟩
  intro z w
  obtain ⟨e,m,r⟩ := mem_biUnion.mp w
  obtain ⟨o,c⟩ := StripPoolSample.facts v m
  obtain ⟨u,b⟩ := StripPoolTrace.far a o c v.1.1 t top r
  have cap := (mem_Ioc.mp u).2
  by_contra! bad
  exact b ⟨by omega,by omega⟩

open Lean in
run_cmd do
  let n := `ForestSeedAway.away
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPoolTrace.far,`StripPoolSample.facts] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSeedAway
