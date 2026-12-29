import ForestTurnShare

namespace ForestTurnBlocks
open Finset ForestTurnShare

noncomputable def block (q : ℕ) :=
  (∑ j∈Ico (q^2) ((q+1)^2), share j) / ((q:ℝ)+1)

theorem prefixSum (H : ℕ) : ∑ q∈range H, block q =
    ∑ j∈range (H^2), share j / (1+(j.sqrt:ℝ)) := by
  induction H with
  | zero => simp
  | succ q ih =>
    have p : q^2 ≤ (q+1)^2 := Nat.pow_le_pow_left (Nat.le_succ q) _
    rw [sum_range_succ,ih,← sum_range_add_sum_Ico (fun j : ℕ => share j / (1+(j.sqrt:ℝ))) p]
    congr 1
    unfold block
    rw [sum_div]
    refine sum_congr rfl fun j m => ?_
    obtain ⟨l,r⟩ := mem_Ico.mp m
    rw [pow_two] at l r
    have eq : j.sqrt=q := le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr r))
      (Nat.le_sqrt.mpr l)
    rw [eq,add_comm (q:ℝ)]

theorem criterion : (∀ x, 0<x → GateTest.Converges x) ↔
    Summable (fun q : ℕ => (∑ j∈Ico (q^2) ((q+1)^2), share j) / ((q:ℝ)+1)) := by
  rw [ForestTurnShare.criterion]
  change _ ↔ Summable block
  constructor
  · intro s
    apply summable_of_sum_range_le (c:=∑' j : ℕ, share j / (1+(j.sqrt:ℝ)))
      (fun _ => by unfold block share; positivity)
    intro H
    rw [prefixSum]
    exact s.sum_le_tsum _ (fun _ _ => by unfold share; positivity)
  intro s
  apply summable_of_sum_range_le (c:=∑' q, block q) (fun _ => by unfold share; positivity)
  intro H
  apply le_trans _ (s.sum_le_tsum (range (H+1)) (fun _ _ => by unfold block share; positivity))
  rw [prefixSum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (show H≤(H+1)^2 by nlinarith))
    (fun _ _ _ => by unfold share; positivity)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTurnBlocks.prefixSum, #[`Nat.sqrt_lt, `Nat.le_sqrt, `Finset.sum_range_add_sum_Ico]),
      (`ForestTurnBlocks.criterion, #[`ForestTurnShare.criterion, `ForestTurnBlocks.prefixSum,
        `summable_of_sum_range_le])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTurnBlocks
