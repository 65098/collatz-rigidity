import GuardMissPair
import StripPostClock

namespace ForestCoreClock
open StripHarmonic Filter IslandPortMenuFee StripPostClock

theorem clocks : ∀ᶠ j : ℕ in atTop, ∀ k<j, far j k →
    k+1<2^bits (j-k) ∧ 12≤limit (j-k)^2 := by
  obtain ⟨N,p⟩ := eventually_atTop.mp IslandPortAncestorDelay.broad
  filter_upwards [eventually_ge_atTop ((N+768)^8)] with j l k u f
  have a := f.2
  have b : N+768≤j-k := by
    by_contra! g
    exact (Nat.pow_lt_pow_left g (by decide : (8:ℕ)≠0)).not_ge (l.trans a)
  refine ⟨lt_of_le_of_lt (by omega : k+1≤(j-k)^8+1) (p _ (by omega)),?_⟩
  unfold limit unit
  apply le_trans (by decide : 12≤(2^2)^2)
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) 2

theorem missing {S : ℕ → Finset ℕ} {V : ℕ → ℕ → Finset ℕ} {j y : ℕ}
    (_m : y∈S j) (p : 0<GuardMissPair.incoming S V j y) :
    ∃ k<j, far j k ∧ y%2^(k+1)∈S k ∧ k∉V j y := by
  classical
  have e : (prior S j y \ V j y).Nonempty := by
    by_contra! h
    simp [GuardMissPair.incoming,h] at p
  obtain ⟨k,m⟩ := e
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
  obtain ⟨l,f,u⟩ := Finset.mem_filter.mp a
  exact ⟨k,Finset.mem_range.mp l,f,u,b⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCoreClock.clocks, #[`IslandPortAncestorDelay.broad, `Nat.pow_lt_pow_left]),
      (`ForestCoreClock.missing, #[`GuardMissPair.incoming, `Finset.mem_sdiff])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestCoreClock
