-- Lean 4.30.0-rc2. The first marked prefix pays only for its eligible descendants.
import ForestAll
import IslandPortJointFresh
namespace IslandPortEarliestFee
open GuardSourceTower GuardBloomCost IslandPortReturn Classical IslandPortReserve
noncomputable section
abbrev Pool := ℕ → Finset ℕ
def Late (P : Pool) (T : ℕ → ℕ) (j y : ℕ) :=
  ∃ h≤j, T h≤j ∧ y%2^(h+1)∈P h

theorem first {P : Pool} {T : ℕ → ℕ} {j y : ℕ} (a : Monotone T)
    (m : Late P T j y) : ∃ i≤j, T i≤j ∧ y%2^(i+1)∈low P 0 i := by
  obtain ⟨h,b,t,v⟩ := m
  let U := (Finset.range (j+1)).filter fun i => y%2^(i+1)∈P i
  have ne : U.Nonempty := ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),v⟩⟩
  let i := U.min' ne
  have l : i≤h := U.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),v⟩)
  refine ⟨i,l.trans b,(a l).trans t,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (U.min'_mem ne)).2,?_⟩⟩
  have z : visits P i (y%2^(i+1))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k e
    obtain ⟨r,q⟩ := Finset.mem_filter.mp e
    have g := Finset.mem_range.mp r
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : k+1 ≤ i+1))] at q
    exact g.not_ge (U.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),q⟩))
  simp [z]

def amount (A : ℕ → ℕ → Pool) (i x H : ℕ) : ℝ :=
  ∑ j∈(Finset.range H).filter (fun j => i≤j), ((A i x j).card:ℝ)/2^(j-i)

theorem cap {P S : Pool} {A : ℕ → ℕ → Pool} {C : ℝ}
    (u : ∀ h, P h⊆Finset.range (2^(h+1))) (c : 0≤C)
    (p : ∀ i, ∀ x∈low P 0 i, ∀ H, amount A i x H ≤ C)
    (cover : ∀ j, ∀ y∈S j, ∃ i≤j, ∃ x∈low P 0 i, y∈A i x j)
    (H : ℕ) : total S H ≤ C := by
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
  apply le_trans _ (show total (low P 0) H * C ≤ C by
    exact mul_le_of_le_one_left c (by simpa using lowTotal u 0 H))
  unfold total
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter, Finset.sum_comm]
  simp_rw [← Finset.sum_div]
  rw [Finset.sum_div]
  apply (Finset.sum_le_card_nsmul (low P 0 i) _ (C/2^(i+1)) (fun x hx =>
    div_le_div_of_nonneg_right (p i x hx H) (by positivity))).trans
  unfold mass
  rw [nsmul_eq_mul]
  exact le_of_eq (by ring)
#print axioms cap
#print axioms first
end
end IslandPortEarliestFee
