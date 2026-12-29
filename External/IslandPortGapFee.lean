-- Lean 4.30.0-rc2. Arbitrary families on a first-prefix antichain.
import IslandPortEarliestFee
import IslandPortGapTail
namespace IslandPortGapFee
open IslandPortEarliestFee GuardSourceTower GuardBloomCost IslandPortReturn Classical
open StripStopping StripWeighted
noncomputable section
theorem cap (D : ActiveWalk.Budget) {P S : Pool} {A : ℕ → ℕ → Pool} {C : ℝ}
    (u : ∀ h, P h⊆Finset.range (2^(h+1))) (c : 0≤C)
    (p : ∀ i, ∀ x∈low P 0 i, ∀ H, amount A i x H ≤ C*fee i x)
    (cover : ∀ j, ∀ y∈S j, ∃ i≤j, ∃ x∈low P 0 i, y∈A i x j)
    (H : ℕ) : total S H ≤ C*stock D P 0 := by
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
  exact div_le_div_of_nonneg_right (p i x hx H) (by positivity)

#print axioms cap
end
end IslandPortGapFee
