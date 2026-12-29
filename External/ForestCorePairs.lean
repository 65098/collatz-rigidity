import ForestCoreClock
import ForestCoreDrop
import GuardPeelPack

namespace ForestCorePairs
open StripFanCore GuardMissPeel GuardPeelPack StripPostClock CrossScale ForestCoreDrop
open Finset Filter Classical
noncomputable section

def branch (S : StripMeetFan.Pool) (j k y : ℕ) :=
  ∀ d < limit (j-k), ∀ t < limit (j-k),
    run y (j+1+(j-k)+d) = run (y%2^(k+1)) t →
    radius (j-k) ≤ 2*((core S j).filter fun a =>
      a%2^(k+1)=y%2^(k+1) ∧ Drop (j-k) d (run a (j+1+(j-k)))).card

theorem pairs {S : StripMeetFan.Pool} (fit : GuardBloomCost.Fits S)
    (g : StripHarmonic.large S) :
    ∃ N : ℕ, ∀ {H V R n j y}, y∈stage (core S) H V R (n+1) j →
    ∃ T ⊆ StripHarmonic.prior (stage (core S) H V R n) j y \ V n j y,
      spaced (insert j T) ∧ R n < 97*(T.card:ℝ) ∧
      ∀ u∈insert j T, N≤u → ∀ k∈T, k<u → branch S u k (y%2^(u+1)) := by
  obtain ⟨N,h⟩ := eventually_atTop.mp ForestCoreClock.clocks
  refine ⟨N,?_⟩
  intro H V R n j y p
  obtain ⟨T,s,e,b⟩ := parents (P:=core S) (fun i x a => g i x (StripFanCore.sub S i a)) p
  have subT : ∀ k∈T, y%2^(k+1)∈core S k := fun k m =>
    GuardMissPeel.sub _ _ _ _ _ _ (mem_filter.mp (Finset.mem_sdiff.mp (s m)).1).2.2
  refine ⟨T,s,e,b,?_⟩
  intro u a z k m l d hd t ht r
  have v : y%2^(u+1)∈core S u := by
    rcases mem_insert.mp a with rfl|q
    · have f := GuardMissPeel.sub _ _ _ _ _ _ p
      rwa [Nat.mod_eq_of_lt (mem_range.mp (fit _ (StripFanCore.sub S _ f)))]
    exact subT _ q
  have w := e k (mem_insert_of_mem m) u a l
  obtain ⟨c,o⟩ := h u z k l w
  have q : y%2^(u+1)%2^(k+1)∈core S k := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k+1≤u+1))]
    exact subT _ m
  have f := ForestCoreDrop.many (mem_range.mp (fit _ (StripFanCore.sub S _ v))) v l q
    w.1 w.2 c hd ht o r
  apply f.2.2.2.2.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨a,b,_,d⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a,b,d⟩

end

open Lean in
run_cmd do
  let n := `ForestCorePairs.pairs
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardPeelPack.parents, `ForestCoreClock.clocks, `ForestCoreDrop.many,
      `GuardMissPeel.sub] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestCorePairs
