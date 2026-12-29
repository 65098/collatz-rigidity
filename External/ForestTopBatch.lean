import StripPoolDynamic

namespace ForestTopBatch
open ForestGateFamily StripPoolSample StripPoolAfter StripPoolPolicy IslandPortRatioOrdered
open StripPreSpan Finset

theorem unique {n : ℕ} {f : ℕ → Sample n} (a : 2^128≤n)
    (o : Ordered (count n) (fun _ => True) f) :
    ∃ e : ℕ, ∀ i<count n, i≠e → ∀ z∈lot (f i), z+rad n < 2^height n := by
  by_cases t : ∃ e<count n, ∃ y∈lot (f e), 2^height n ≤ y+rad n
  · obtain ⟨e,u,y,b,h⟩ := t
    refine ⟨e,?_⟩
    intro i v ne z c
    by_contra! l
    have Y := (mem_Ioc.mp (StripPoolSample.inside a (o.1 e u).1 b)).2
    have Z := (mem_Ioc.mp (StripPoolSample.inside a (o.1 i v).1 c)).2
    have r : rad n < tol n := by
      have k := Nat.le_self_pow (by decide : 6≠0) (n+1)
      unfold rad tol g height
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact (IslandPortRatioOrdered.rich o i v e u ne z c y b).1 ⟨by omega,by omega⟩
  exact ⟨0,fun i v _ z c => lt_of_not_ge fun h => t ⟨i,v,z,c,h⟩⟩

open Lean in
run_cmd do
  let n := `ForestTopBatch.unique
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IslandPortRatioOrdered.rich, `StripPoolSample.inside, `Nat.pow_lt_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTopBatch
