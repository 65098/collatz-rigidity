import StripWeighted
import IslandPortFirstSplit

namespace ForestLane
open GuardSourceTower GuardBloomCost IslandPortEarliestFee StripWeighted
open IslandPortThin IslandPortLateFee Classical

theorem paid {T : ℕ → ℕ} {S : ℕ → Finset ℕ} (a : Monotone T) {C : ℝ} (c : 0≤C)
    (v : ∀ i x H, x∈low base 0 i → amount (lane T S) i x H ≤ C*StripStopping.fee i x) :
    Summable (mass (long T S)) := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  have u : Fits base := fun h => Finset.sdiff_subset.trans (GuardBloomCost.fitsPool h)
  apply summable_of_sum_range_le (c:=C*stock D base 0) (fun _ => by unfold mass;positivity)
  intro H
  let A := lane T S
  have cover : ∀ j, ∀ y∈long T S j, ∃ i≤j, ∃ x∈low base 0 i, y∈A i x j := by
    intro j y m
    obtain ⟨g,l⟩ := Finset.mem_filter.mp m
    obtain ⟨h,b,k,t⟩ := IslandPortEarliestFee.first a l
    exact ⟨h,b,_,t,Finset.mem_filter.mpr ⟨g,k,rfl⟩⟩
  let R := Finset.range H
  have point (j : ℕ) (m : j∈R) : mass (long T S) j ≤ ∑ i∈R, if i≤j then
      ∑ x∈low base 0 i, ((A i x j).card:ℝ)/2^(j-i)/2^(i+1) else 0 := by
    have a : long T S j ⊆ (R.filter (fun i => i≤j)).biUnion
        (fun i => (low base 0 i).biUnion (fun x => A i x j)) := by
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
  apply le_trans _ (mul_le_mul_of_nonneg_left (antichain D u H) c)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter, Finset.sum_comm]
  simp_rw [← Finset.sum_div]
  unfold price
  rw [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (v i x H hx) (by positivity)

open Lean in
run_cmd do
  let n := `ForestLane.paid
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`IslandPortEarliestFee.first, `StripWeighted.antichain] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestLane
