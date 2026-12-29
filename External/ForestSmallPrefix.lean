import GuardMassReduce
import ForestDepthRate

namespace ForestSmallPrefix
open GuardMassReduce GuardSourceTower GuardBloomCost Finset Classical
theorem iffBound {P : ℕ → Finset ℕ} (s : ∀ j,P j ⊆ DepthPool.pool j) :
    Small P ↔ ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0≤B ∧ ∀ q : ℕ, total P (q^2) ≤ B+ε*q := by
  constructor
  · intro a ε e
    obtain ⟨B,b,h⟩ := a ε e
    exact ⟨B,b,fun q => h q (range (q^2)) (card_range _).le⟩
  intro a ε e
  obtain ⟨C,c,h⟩ := ForestDepthRate.uniform
  obtain ⟨K,k⟩ := exists_nat_gt (2*C/ε)
  have kp : (0:ℝ)<K := lt_of_le_of_lt (by positivity : (0:ℝ)≤2*C/ε) k
  have ck := (div_lt_iff₀ e).mp k
  obtain ⟨B,b,g⟩ := a (ε/(2*K)) (by positivity)
  refine ⟨B,b,fun q T t => ?_⟩
  let N := (K*q)^2
  have head : (∑ j∈T.filter (fun j => j<N), mass P j) ≤ B + ε/2*q := by
    apply le_trans _ ((g (K*q)).trans_eq (by push_cast; field_simp))
    exact sum_le_sum_of_subset_of_nonneg (fun j a => mem_range.mpr (mem_filter.mp a).2)
      (fun _ _ _ => by unfold mass; positivity)
  let U := T.filter fun j => ¬j<N
  have tail : (∑ j∈U, mass P j) ≤ ε/2*q := by
    apply (sum_le_card_nsmul U _ (C/(1+(↑(K*q:ℕ):ℝ))) (fun j a => ?_)).trans
    · rw [nsmul_eq_mul,← mul_div_assoc, div_le_iff₀ (by positivity)]
      have tc : (U.card:ℝ) ≤ (q:ℝ)^2 := by
        have tu : U.card ≤ q^2 := (card_le_card (filter_subset _ _)).trans t
        exact_mod_cast tu
      push_cast
      linarith only [mul_le_mul_of_nonneg_right tc c,mul_le_mul_of_nonneg_right ck.le (sq_nonneg (q:ℝ)),mul_nonneg e.le (Nat.cast_nonneg (α:=ℝ) q)]
    · have l : (K*q)^2≤j := le_of_not_gt (mem_filter.mp a).2
      have r : K*q≤j.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using l)
      apply (h P s j).trans
      exact div_le_div_of_nonneg_left c (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr r))
  rw [← sum_filter_add_sum_filter_not _ (fun j => j<N)]
  exact (add_le_add head tail).trans_eq (by ring)

open Lean in
run_cmd do
  let n := `ForestSmallPrefix.iffBound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`ForestDepthRate.uniform, `GuardMassReduce.Small] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSmallPrefix
