-- Lean 4.30.0-rc2. Weighted variant of ForestReturn.cap. Its first-cover count is reused below.
import StripStopping
namespace StripWeighted
open StripStopping GuardSourceTower GuardBloomCost ForestReturn IslandPortReturn Classical
noncomputable section

def stock (D : ActiveWalk.Budget) (A : ℕ → Finset ℕ) (i : ℕ) :=
  (∑ x∈Finset.range (2^(i+1)), left D A i x)/(2:ℝ)^(i+1)
def price (A : ℕ → Finset ℕ) (i : ℕ) := ∑ x∈low A 0 i, fee i x/(2:ℝ)^(i+1)

variable (D : ActiveWalk.Budget) {A : ℕ → Finset ℕ}
theorem drop (u : Fits A) (i : ℕ) : stock D A (i+1)+price A i≤stock D A i := by
  have h := Finset.sum_le_sum (s:=Finset.range (2^(i+1))) (fun x m =>
    one D A i x (Finset.mem_range.mp m))
  have a : (Finset.range (2^(i+1))).filter (fun x => x∈low A 0 i) = low A 0 i := by
    ext x
    exact ⟨fun b => (Finset.mem_filter.mp b).2,fun b =>
      Finset.mem_filter.mpr ⟨u _ (Finset.mem_filter.mp b).1,b⟩⟩
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,a,← Finset.mul_sum] at h
  unfold stock price
  rw [pow_succ 2 (i+1),mul_two,Finset.sum_range_add,← Finset.sum_add_distrib,← Finset.sum_div,
    pow_succ (2:ℝ) (i+1)]
  simp_rw [Nat.add_comm (2^(i+1))]
  rw [← div_div,div_right_comm,← add_div,div_le_div_iff_of_pos_right (by positivity)]
  linarith only [h]

theorem antichain (u : Fits A) (H : ℕ) :
    ∑ i∈Finset.range H, price A i ≤ stock D A 0 := by
  have b : ∑ i∈Finset.range H, price A i ≤ stock D A 0-stock D A H := by
    induction H with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ];linarith only [ih,drop D u n]
  have l : 0≤stock D A H := by
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro x _;unfold left;split;exact pos _ _ _;exact le_rfl
  linarith

theorem cap {S : ℕ → Finset ℕ} {C : ℝ} (u : Fits S)
    (c : 0≤C) (p : ∀ i, ∀ x∈S i, ∀ H, volume S i x H ≤ C*fee i x) (H : ℕ) :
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
  exact div_le_div_of_nonneg_right (p i x (Finset.mem_filter.mp hx).1 H) (by positivity)
#print axioms antichain
#print axioms cap
end
end StripWeighted
