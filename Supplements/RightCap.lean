import StripWeighted
namespace RightCap
open StripWeighted StripStopping GuardSourceTower GuardBloomCost ForestReturn IslandPortReturn Classical
variable (D : ActiveWalk.Budget)
-- Adapt StripWeighted.cap to charge only first hits.
theorem firstCap {S : ℕ → Finset ℕ} {C : ℝ} (u : Fits S)
    (c : 0≤C) (p : ∀ i, ∀ x∈low S 0 i, ∀ H, volume S i x H ≤ C*fee i x) (H : ℕ) :
    total S H ≤ C*stock D S 0 := by
  let R := Finset.range H
  have point (j : ℕ) (m : j∈R) : mass S j ≤ ∑ i∈R, if i≤j then
      ∑ x∈low S 0 i, ((fiber S i x j).card:ℝ)/2^(j-i)/2^(i+1) else 0 := by
    have a : S j ⊆ (R.filter (fun i => i≤j)).biUnion
        (fun i => (low S 0 i).biUnion (fun x => fiber S i x j)) := by
      intro y hy
      obtain ⟨i,l,x,t,w⟩ := earliest u hy
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp l)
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

theorem initial (S : ℕ → Finset ℕ) :
    stock D S 0 = (fund D 0 0+fund D 0 1)/2 := by
  simp [stock,Finset.sum_range_succ,left,free,visits]

theorem uniform {S : ℕ → Finset ℕ} {C : ℝ} (u : Fits S)
    (c : 0≤C) (p : ∀ i, ∀ x∈low S 0 i, ∀ H, volume S i x H ≤ C*fee i x) :
    Summable (mass S) ∧ ∑' j, mass S j ≤ C*((fund D 0 0+fund D 0 1)/2) := by
  have z (H : ℕ) : ∑ j∈Finset.range H, mass S j ≤ C*((fund D 0 0+fund D 0 1)/2) := by
    rw [←initial D S]
    exact firstCap D u c p H
  have a : Summable (mass S) := summable_of_sum_range_le (fun _ => by unfold mass; positivity) z
  exact ⟨a,le_of_tendsto a.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall z)⟩
#print axioms firstCap
#print axioms initial
#print axioms uniform
end RightCap
