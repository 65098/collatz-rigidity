import ForestVariable
import ForestReturn

namespace ForestDisjoint
open GuardSourceTower GuardBloomCost ForestReturn IslandPortReturn Finset Classical

private theorem charge (S : ℕ → Finset ℕ) (H j : ℕ) :
    (∑ i∈(range H).filter (fun i => i≤j), ∑ x∈low S 0 i, ((fiber S i x j).card:ℝ)) ≤
      ((S j).card:ℝ) := by
  unfold fiber
  simp_rw [← sum_boole]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply le_trans _ (show (∑ _y ∈ S j, (1:ℝ)) ≤ ((S j).card:ℝ) by simp)
  apply sum_le_sum
  intro y _
  simp only [sum_ite_eq]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by split <;> norm_num))
  rw [sum_boole]
  exact_mod_cast GuardSourceTower.cap S 0 H y

theorem bound (S : ℕ → Finset ℕ) (H : ℕ) :
    (∑ i∈range H, ∑ x∈low S 0 i, volume S i x H / 2^(i+1)) ≤ total S H := by
  have point (j : ℕ) (_ : j∈range H) :
      (∑ i∈range H, if i≤j then
        ∑ x∈low S 0 i, ((fiber S i x j).card:ℝ)/2^(j-i)/2^(i+1) else 0) ≤ mass S j := by
    rw [← sum_filter]
    apply le_trans _ (div_le_div_of_nonneg_right (charge S H j) (by positivity : (0:ℝ)≤2^(j+1)))
    rw [sum_div]
    apply sum_le_sum
    intro i m
    have l := (mem_filter.mp m).2
    rw [sum_div]
    apply sum_le_sum
    intro x _
    rw [div_div,← pow_add,show j-i+(i+1)=j+1 by omega]
  apply le_trans _ (sum_le_sum point)
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_filter, sum_comm]
  unfold volume
  simp_rw [sum_div]
  exact le_rfl

open Lean in
run_cmd do
  for (n,deps) in #[
      (``charge, #[`GuardSourceTower.cap, `Finset.sum_comm]),
      (`ForestDisjoint.bound, #[``charge, `Finset.sum_comm, `ForestReturn.volume])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDisjoint
