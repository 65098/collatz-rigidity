import ForestSparseMass

namespace ForestMassTail
open GuardTwinEnergy GuardSourceTower GuardWalkVolume Finset Filter
open scoped Topology
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
local notation "Q" => ForestCombined.P K A C Z

theorem bound : ∃ L : ℝ, 0≤L ∧ ∀ q : ℕ, 1≤q → ∀ T : Finset ℕ,
    (∀ j∈T, L/q < mass Q j) → T.card < q^2 := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  obtain ⟨B,b,f⟩ := ForestSparseMass.bound K A C Z D
  let L := 8*capital D*(3*factor D+192+B)
  have pc := positive D
  have pf := GuardWalkRich.pos D
  refine ⟨L,by unfold L; positivity,fun q p T g => ?_⟩
  by_contra! e
  obtain ⟨U,s,h⟩ := Finset.exists_subset_card_eq e
  have u : (1:ℝ) ≤ q := by exact_mod_cast p
  have l : L*q < ∑ j∈U, mass Q j := by
    have a : U.Nonempty := card_pos.mp (by rw [h]; exact Nat.pow_pos p)
    have z := sum_lt_sum_of_nonempty a (fun j m => g j (s m))
    rw [sum_const,nsmul_eq_mul,h,Nat.cast_pow] at z
    have qp : (0:ℝ)<q := by linarith
    exact lt_of_eq_of_lt (by field_simp) z
  have r := l.trans_le (f U q h.le)
  unfold L GuardPeelRank.rate at r
  rw [mul_assoc (8*capital D)] at r
  have v := lt_of_mul_lt_mul_left r (by positivity)
  nlinarith

theorem tendsto : Tendsto (mass Q) atTop (𝓝 0) := by
  obtain ⟨L,b,f⟩ := bound K A C Z
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨q,p⟩ := exists_nat_gt (L/ε)
  have z : 0 < (q:ℝ) := lt_of_le_of_lt (by positivity) p
  have a : L/q < ε := (div_lt_iff₀ z).mpr (by rw [mul_comm]; exact (div_lt_iff₀ e).mp p)
  have d : {j | L/q < mass Q j}.Finite := by
    by_contra! n
    obtain ⟨T,u,h⟩ := n.exists_subset_card_eq (q^2)
    exact (f q (show 0 < q by exact_mod_cast z) T (fun j m => u m)).ne h
  obtain ⟨N,r⟩ := d.bddAbove
  filter_upwards [eventually_gt_atTop N] with j l
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold mass;positivity)]
  exact lt_of_le_of_lt (le_of_not_gt fun t => l.not_ge (r (show j∈{j | L/q < mass Q j} from t))) a

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMassTail.bound, #[`ForestSparseMass.bound, `Finset.exists_subset_card_eq]),
      (`ForestMassTail.tendsto, #[`ForestMassTail.bound, `Set.Infinite.exists_subset_card_eq])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestMassTail
