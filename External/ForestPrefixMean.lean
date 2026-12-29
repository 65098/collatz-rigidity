import StripStopping

namespace ForestPrefixMean
open StripStopping GuardSourceTower Finset

theorem bound : ∃ L : ℝ, 0≤L ∧ ∀ i : ℕ,
    (∑ x∈range (2^(i+1)), fee i x)/(2:ℝ)^(i+1) ≤ L := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  let F := fun i : ℕ => (∑ x∈range (2^(i+1)), fund D i x)/(2:ℝ)^(i+1)
  have dec (i : ℕ) : F (i+1) ≤ F i := by
    have z := sum_le_sum (s:=range (2^(i+1))) (fun x _ => StripStopping.pair D i x)
    rw [sum_add_distrib, ← mul_sum] at z
    unfold F
    rw [pow_succ (2:ℕ) (i+1),mul_two,sum_range_add,pow_succ (2:ℝ) (i+1),div_mul_eq_div_div]
    simp_rw [Nat.add_comm (2^(i+1))]
    rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rwa [mul_comm _ (2:ℝ)]
  refine ⟨F 0,div_nonneg (sum_nonneg fun x _ => StripStopping.pos D 0 x) (by positivity),?_⟩
  intro i
  have a : F i ≤ F 0 := (antitone_nat_of_succ_le dec) (Nat.zero_le i)
  exact (div_le_div_of_nonneg_right (sum_le_sum (fun x _ => enough D i x)) (by positivity)).trans a

theorem pick : ∃ E : ℝ, 0≤E ∧ ∀ n : ℕ, ∃ i≤n,
    mass StripLaw.except i * ((n:ℝ)+1) ≤ E := by
  let f := mass StripLaw.except
  have nn (i) : 0≤f i := by unfold f mass;positivity
  refine ⟨∑' i, f i,tsum_nonneg nn,fun n => ?_⟩
  obtain ⟨i,m,l⟩ := exists_min_image (range (n+1)) f ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨i,Nat.le_of_lt_succ (mem_range.mp m),?_⟩
  have b := sum_le_sum (s:=range (n+1)) (fun j e => l j e)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm] at b
  exact b.trans (StripLaw.paid.sum_le_tsum _ (fun j _ => nn j))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPrefixMean.bound, #[`StripStopping.pair, `StripStopping.enough, `ActiveWalk.existsBudget]),
      (`ForestPrefixMean.pick, #[`StripLaw.paid, `Finset.exists_min_image])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPrefixMean
