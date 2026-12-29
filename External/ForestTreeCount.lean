import ForestGridResult

namespace ForestTreeCount
open Finset ForestGateFamily

theorem few (U I : Finset ℕ) (A : ℕ → Finset ℕ) (k m : ℕ)
    (sub : ∀ i∈I,A i⊆U) (big : ∀ i∈I,2^k<(A i).card)
    (dis : ∀ i∈I,∀ j∈I,i≠j → Disjoint (A i) (A j)) (cap : U.card≤2^(k+m)) :
    I.card≤2^m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos k)
  calc
    _ = ∑ _i∈I, 2^k := by simp
    _ ≤ ∑ i∈I, (A i).card := sum_le_sum fun i h => (big i h).le
    _ = (I.biUnion A).card := (card_biUnion (fun i hi j hj e => dis i hi j hj e)).symm
    _ ≤ U.card := card_le_card (biUnion_subset.mpr sub)
    _ ≤ 2^m*2^k := by rwa [mul_comm,←pow_add]

theorem room {n b : ℕ} (a : 2^128≤n) (h : b≤IslandPortRatioRelayTop.top n) :
    995001*height n/1000000-b ≤
      (ForestGridSize.width n-(b+height n/50000))+32*height n/1000000 := by
  have := (StripPoolRates.room a).1
  unfold IslandPortRatioRelayTop.top at h
  unfold ForestGridSize.width
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeCount.few, #[`Finset.card_biUnion,`Finset.sum_le_sum]),
      (`ForestTreeCount.room, #[`ForestGridSize.width,`StripPoolRates.room])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTreeCount
