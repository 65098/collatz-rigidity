import GuardBloomBands

namespace BandClean
open GuardBloomWindow GuardBloomTower GuardBloomCost GuardBloomRate Filter GateTest
open GuardSourceTower GuardSourceGrid Classical
noncomputable section

def clean (E : ℕ → Finset ℕ) (H h : ℕ) := clip H h \ E h

theorem subset (E : ℕ → Finset ℕ) (H h : ℕ) : clean E H h ⊆ DepthPool.pool h :=
  Finset.sdiff_subset.trans (GuardBloomWindow.sub H h)

theorem deduct (E : ℕ → Finset ℕ) (s : Summable (mass E)) (H : ℕ) :
    M H ≤ total (clean E H) H + ∑' i, mass E i := by
  apply le_trans _ (add_le_add le_rfl (s.sum_le_tsum (Finset.range H)
    (fun _ _ => by unfold mass; positivity)))
  unfold M total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h p
  have u : DepthPool.pool h ⊆ clean E H h ∪ E h := by
    intro x m
    simp [clean,clip,Finset.mem_range.mp p,m]
  unfold mass
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card u).trans (Finset.card_union_le _ _))) (by positivity)

theorem select (E : ℕ → Finset ℕ) (paid : Summable (mass E)) {N H w d : ℕ}
    (l : M N+reserve+cost w d+(∑' i, mass E i)<M H) :
    ∃ h, N≤h ∧ h<H ∧ 2^(h+1)<(h+1)^2*(rows (clean E H) w d h).card := by
  by_contra! b
  let S := rows (clean E H) w d
  have s : total (clean E H) H≤total S H+cost w d :=
    trim (fun h => (subset E H h).trans (fitsPool h)) w d H
  have t : total S H≤M N+reserve := by
    let g := fun h => if h<N then mass DepthPool.pool h else 0
    have f (h) (p : h∈Finset.range H) : mass S h ≤ g h + rent h := by
      by_cases q : h<N
      · apply le_add_of_le_of_nonneg _ (by unfold rent;positivity)
        unfold g;rw [if_pos q];unfold mass
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
          ((GuardSourceGrid.sub _ _ _ _).trans (subset E H h)))) (by positivity)
      unfold g;rw [if_neg q,zero_add]
      unfold mass rent S
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
      exact_mod_cast b h (by omega) (Finset.mem_range.mp p)
    apply (Finset.sum_le_sum f).trans
    rw [Finset.sum_add_distrib]
    apply add_le_add _ (rents.sum_le_tsum _ (fun _ _ => by unfold rent;positivity))
    unfold g
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun h m => Finset.mem_range.mpr (Finset.mem_filter.mp m).2)
      (fun _ _ _ => by unfold mass;positivity)
  linarith only [l,s,t,deduct E paid H]

open GuardBloomBands
theorem extra (B : ℝ) (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, M (edge k)+reserve+cost k (k+1)+B<M (edge (k+1)) := by
  obtain ⟨ε,p,g⟩ := increments bad
  obtain ⟨N,t⟩ := eventually_atTop.mp g
  obtain ⟨J,z⟩ := exists_nat_gt ((|bound+2*reserve+2*B|+3)/ε)
  rw [div_lt_iff₀ p] at z
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop J] with k a b
  have v := t (index k) (a.trans (inc.id_le k)) (span k)
  have f : |bound+2*reserve+2*B|+3 < ε*((k:ℝ)+1) := by
    have l : (J:ℝ)≤k := by exact_mod_cast b
    nlinarith
  have e : ((GuardBloomBands.bill k):ℝ)=cost k (k+1) := by unfold cost GuardBloomBands.bill;push_cast;rfl
  have r := mul_lt_mul_of_pos_right f (by positivity : (0:ℝ)<((GuardBloomBands.bill k):ℝ)+1)
  have d : (span k:ℝ)=((k:ℝ)+1)*(((GuardBloomBands.bill k):ℝ)+1) := by simp [span]
  unfold edge;rw [index]
  rw [d] at v
  rw [← e]
  nlinarith only [v,r,le_abs_self (bound+2*reserve+2*B),Nat.cast_nonneg (α:=ℝ) (GuardBloomBands.bill k),
    mul_nonneg (abs_nonneg (bound+2*reserve+2*B)) (Nat.cast_nonneg (α:=ℝ) (GuardBloomBands.bill k))]

theorem twice (bad : ∃ x, 0<x ∧ ¬Converges x) (E : ℕ → Finset ℕ) (s : Summable (mass E)) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      2^(h+1)<(h+1)^2*(rows (clean E (edge (k+1))) k (k+1) h).card := by
  filter_upwards [extra (∑' i, mass E i) bad] with k a
  exact select E s a

theorem every (bad : ∃ x, 0<x ∧ ¬Converges x) (E : ℕ → Finset ℕ) (s : Summable (mass E)) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      2^h<(h+1)^2*(rows (clean E (edge (k+1))) k (k+1) h).card := by
  filter_upwards [twice bad E s] with k a
  obtain ⟨h,p,q,r⟩ := a
  exact ⟨h,p,q,(Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ h)).trans_lt r⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`BandClean.subset, #[`GuardBloomWindow.sub]),
      (`BandClean.deduct, #[`Finset.card_union_le]),
      (`BandClean.select, #[`BandClean.deduct, `GuardBloomCost.trim, `GuardBloomWindow.rents]),
      (`BandClean.extra, #[`GuardBloomTower.increments]),
      (`BandClean.twice, #[`BandClean.extra, `BandClean.select]),
      (`BandClean.every, #[`BandClean.twice])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end
end BandClean
