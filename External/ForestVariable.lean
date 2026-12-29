import IslandPortGapFee

namespace ForestVariable
open IslandPortEarliestFee GuardSourceTower GuardBloomCost Classical

theorem atCut {P S : Pool} {A : ℕ → ℕ → Pool} {b : ℕ → ℕ → ℝ}
    (H : ℕ) (p : ∀ i, ∀ x∈low P 0 i, amount A i x H ≤ b i x)
    (cover : ∀ j, ∀ y∈S j, ∃ i≤j, ∃ x∈low P 0 i, y∈A i x j)
    : total S H ≤ ∑ i∈Finset.range H, ∑ x∈low P 0 i, b i x/2^(i+1) := by
  let R := Finset.range H
  have point (j : ℕ) (m : j∈R) : mass S j ≤ ∑ i∈R, if i≤j then
      ∑ x∈low P 0 i, ((A i x j).card:ℝ)/2^(j-i)/2^(i+1) else 0 := by
    have a : S j ⊆ (R.filter (fun i => i≤j)).biUnion
        (fun i => (low P 0 i).biUnion (fun x => A i x j)) := by
      intro y hy
      obtain ⟨i,l,x,t,w⟩ := cover j y hy
      have h := l
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (h.trans_lt (Finset.mem_range.mp m)),h⟩,
        Finset.mem_biUnion.mpr ⟨x,t,w⟩⟩
    unfold mass
    rw [← Finset.sum_filter,div_le_iff₀ (by positivity),Finset.sum_mul]
    apply le_trans (Nat.cast_le.mpr ((Finset.card_le_card a).trans Finset.card_biUnion_le))
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i v
    have h := (Finset.mem_filter.mp v).2
    apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
    rw [Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [show (2:ℝ)^(j+1)=2^(j-i)*2^(i+1) by
      rw [← pow_add,show j-i+(i+1)=j+1 by omega]]
    exact le_of_eq (by field_simp)
  apply (Finset.sum_le_sum point).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (p i x hx) (by positivity)

theorem cap {P S : Pool} {A : ℕ → ℕ → Pool} {b : ℕ → ℕ → ℝ}
    (p : ∀ i, ∀ x∈low P 0 i, ∀ H, amount A i x H ≤ b i x)
    (cover : ∀ j, ∀ y∈S j, ∃ i≤j, ∃ x∈low P 0 i, y∈A i x j)
    (H : ℕ) : total S H ≤ ∑ i∈Finset.range H, ∑ x∈low P 0 i, b i x/2^(i+1) := by
  exact atCut H (fun i x hx => p i x hx H) cover

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestVariable.atCut, #[`IslandPortEarliestFee.amount, `Finset.card_biUnion_le, `Finset.sum_comm]),
      (`ForestVariable.cap, #[`ForestVariable.atCut])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestVariable
