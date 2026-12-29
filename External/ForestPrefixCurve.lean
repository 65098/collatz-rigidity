import ForestPrefixSplit
import GuardWalkWeight
import GuardWalkRich
import StripStopping

namespace ForestPrefixCurve
open Classical GuardWalkWeight GuardWalkVolume StripStopping GuardSourceTower Finset IslandPortReturn
variable (D : ActiveWalk.Budget)

theorem row {i j x : ℕ} (l : i≤j) (m : x<2^(i+1)) (e : x∉StripLaw.except i) :
    ((fiber DepthPool.pool i x j).card:ℝ)/2^(j-i) ≤
      factor D * fee i x / (1+((j-i).sqrt:ℝ)) := by
  rw [(exactRate l x).2]
  apply le_trans (mul_le_of_le_one_right (by unfold StripLaw.portion; positivity)
    (exactRate l x).1)
  apply (sandwich D m e (j-i)).2.trans
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (GuardWalkRich.pos D).le
  unfold curve fee StripWidths.gap
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem bound {i j : ℕ} (l : i≤j) :
    mass DepthPool.pool j ≤ mass StripLaw.except i +
      factor D * ((∑ x∈range (2^(i+1)), fee i x)/(2:ℝ)^(i+1)) / (1+((j-i).sqrt:ℝ)) := by
  rw [ForestPrefixSplit.split l]
  let T := range (2^(i+1))
  have h : (∑ x∈T, ((fiber DepthPool.pool i x j).card:ℝ)/2^(j-i)) ≤
      ∑ x∈T, ((if x∈StripLaw.except i then (1:ℝ) else 0) +
        factor D*fee i x / (1+((j-i).sqrt:ℝ))) := by
    apply sum_le_sum
    intro x m
    split
    next =>
      apply (ForestPrefixSplit.cap l x).trans
      have := GuardWalkRich.pos D
      unfold fee
      exact le_add_of_nonneg_right (by positivity)
    next e => simpa using row D l (mem_range.mp m) e
  apply (div_le_div_of_nonneg_right h (by positivity : (0:ℝ)≤2^(i+1))).trans_eq
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← sum_div,← mul_sum]
  have e : T.filter (fun x => x∈StripLaw.except i) = StripLaw.except i :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  rw [e]
  unfold mass T
  ring

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPrefixCurve.row, #[`GuardWalkWeight.exactRate, `GuardWalkVolume.sandwich]),
      (`ForestPrefixCurve.bound, #[`ForestPrefixSplit.split, `ForestPrefixSplit.cap, `ForestPrefixCurve.row])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestPrefixCurve
