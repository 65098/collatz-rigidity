import IslandPortRelative

namespace ForestPrefixSplit
open GuardSourceTower GuardBloomCost IslandPortReturn Finset

theorem split {i j : ℕ} (l : i≤j) :
    mass DepthPool.pool j =
    (∑ x∈range (2^(i+1)), ((fiber DepthPool.pool i x j).card:ℝ)/2^(j-i)) / (2:ℝ)^(i+1) := by
  have z : (DepthPool.pool j).card =
      ∑ x∈range (2^(i+1)), (fiber DepthPool.pool i x j).card :=
    Finset.card_eq_sum_card_fiberwise (f:=fun y => y%2^(i+1))
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))
  unfold mass
  rw [← sum_div,← Nat.cast_sum,← z,div_div,← pow_add,show j-i+(i+1)=j+1 by omega]

theorem cap {i j : ℕ} (l : i≤j) (x : ℕ) :
    ((fiber DepthPool.pool i x j).card:ℝ)/2^(j-i) ≤ 1 := by
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast IslandPortRelative.trivialBound fitsPool l x

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPrefixSplit.split, #[`Finset.card_eq_sum_card_fiberwise]),
      (`ForestPrefixSplit.cap, #[`IslandPortRelative.trivialBound, `GuardBloomCost.fitsPool])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPrefixSplit
