-- Lean 4.30.0-rc2. Charge both directions of exactly the same missing pairs.
import GuardMissEnergy
import ForestMenuResidual
namespace GuardMissPair
open GuardMissEnergy GuardTwinEnergy GuardRatioHarmonic StripStopping StripHarmonic Finset Classical
noncomputable section
variable (S : Family) (H : ℕ) (V : ℕ → ℕ → Finset ℕ)
def keep (i j y : ℕ) := i∈prior S j y \ V j y
def incoming (j y : ℕ) := ∑ i∈prior S j y \ V j y, 1/fee i (y%2^(i+1))
def outgoing (i x : ℕ) := (∑ j∈(range H).filter (i<·),
    (((IslandPortReturn.fiber S i x j).filter (keep S V i j)).card:ℝ)/2^(j-i))/fee i x
theorem row (j y : ℕ) :
    incoming S V j y = ∑ i∈range j, if keep S V i j y then tick S i (y%2^(i+1)) else 0 := by
  rw [← sum_filter]
  have e : (range j).filter (fun i => keep S V i j y) = prior S j y \ V j y := by
    ext i
    exact ⟨fun p => (mem_filter.mp p).2,fun p => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp p).1).1,p⟩⟩
  rw [e]
  apply sum_congr rfl
  intro i m
  simp only [tick,if_pos (mem_filter.mp (mem_sdiff.mp m).1).2.2]
theorem left (j y : ℕ) : incoming S V j y ≤ elapsed S j y := by
  rw [row]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · unfold tick fee;split <;> positivity
theorem right (i x : ℕ) : outgoing S H V i x ≤ GuardMissEnergy.next S H i x := by
  apply div_le_div_of_nonneg_right _ (by unfold fee;positivity)
  apply sum_le_sum
  intro j _
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)
theorem exchange : bill S H (incoming S V) = bill S H (outgoing S H V) := by
  have a (j : ℕ) (m : j∈range H) :
      (∑ y∈S j, incoming S V j y)/(2:ℝ)^(j+1) =
        ∑ i∈range H, if i<j then ∑ x∈S i,
          (((IslandPortReturn.fiber S i x j).filter (keep S V i j)).card:ℝ)/2^(j-i)/fee i x/2^(i+1) else 0 := by
    simp_rw [row]
    rw [sum_comm,sum_div,← sum_filter,show (range H).filter (·<j)=range j by
      ext i;simp only [mem_filter,mem_range];have := mem_range.mp m;omega]
    apply sum_congr rfl
    intro i t
    have e := mem_range.mp t
    unfold IslandPortReturn.fiber
    simp_rw [filter_filter,← sum_boole,Finset.sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [show (2:ℝ)^(j+1)=2^(j-i)*2^(i+1) by rw [← pow_add,show j-i+(i+1)=j+1 by omega]]
    by_cases b : keep S V i j y
    · simp only [tick,b,if_true,and_true,ite_div,zero_div,sum_ite_eq]
      split <;> ring
    simp [b]
  unfold bill
  rw [sum_congr rfl a,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,sum_comm]
  unfold outgoing
  simp_rw [sum_div]
def smaller (i x : ℕ) := min (incoming S V i x) (outgoing S H V i x)
theorem loss :
    bill S H (both S H) + 2*bill S H (incoming S V) ≤
      bill S H (smaller S H V) + 2*energy S H := by
  have t : bill S H (GuardMissEnergy.next S H) = energy S H := by
    rw [GuardTwinEnergy.exchange]
    unfold bill GuardMissEnergy.next
    simp_rw [sum_div]
  rw [two_mul,two_mul] 
  conv_lhs => arg 2;arg 2;rw [exchange]
  conv_rhs => arg 2;arg 2;rw [← t]
  change _ ≤ _ + (bill S H (elapsed S) + _)
  unfold bill
  simp only [← sum_add_distrib,← add_div]
  apply sum_le_sum
  intro i _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  unfold smaller both
  rcases le_total (incoming S V i x) (outgoing S H V i x) with a|a
  · rw [min_eq_left a]
    linarith only [min_le_left (elapsed S i x) (GuardMissEnergy.next S H i x),right S H V i x]
  rw [min_eq_right a]
  linarith only [min_le_right (elapsed S i x) (GuardMissEnergy.next S H i x),left S V i x]
#print axioms exchange
#print axioms loss
end
end GuardMissPair
