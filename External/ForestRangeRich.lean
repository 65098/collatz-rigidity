import ForestBandResult

namespace ForestRangeRich
open Finset ForestGateFamily ForestOddTight Clock24

theorem rich {n : ℕ} {C:Finset ℕ} {Q:ℕ→ℕ} (h:2^128≤n)
    (B:2^(gate n-89*height n/1000000)<C.card) (I:Set.InjOn Q C)
    (H:∀ b∈C,Q b<2^gate n) (x k:ℕ) :
    ∃ b∈C,2^(gate n-90*height n/1000000)≤Q b ∧
      45*height n/100≤2*odds (x+3^k*Q b) (45*height n/100)+height n/25 := by
  let j := 45*height n/100
  let t := 2^(gate n-90*height n/1000000)
  let small := C.filter fun b=>Q b<t
  let bad := C.filter fun b=>2*odds (x+3^k*Q b) j+height n/25<j
  have s : small.card≤t := by
    rw [←card_range t]
    exact card_le_card_of_injOn Q (fun b M => mem_range.mpr (mem_filter.mp M).2)
      (I.mono (filter_subset _ C))
  have d : bad.card≤t :=
    (ForestWaitTransfer.transfer h (le_refl j) I H x k).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have g : 2*t≤2^(gate n-89*height n/1000000) := by
    have size := (StripPoolRates.room h).1
    unfold t
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)
  by_contra! N
  have r : C⊆small ∪ bad := by
    intro b M
    by_cases l : Q b<t
    · exact mem_union_left _ (mem_filter.mpr ⟨M,l⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨M,N b M (le_of_not_gt l)⟩)
  have := (card_le_card r).trans (card_union_le small bad)
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRangeRich.rich, #[`ForestWaitTransfer.transfer,`Finset.card_le_card_of_injOn,`Finset.card_union_le])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRangeRich
