import RimStake
namespace RimBounds
open Finset RimStake RimSlope RimLaw Filter Topology
noncomputable section

def z (i : ℕ) := 6*i+2
def floorSum (t : ℕ) := 2* ∑ i ∈ range (2^t), pot (cap (t+1) (z i)) (last (t+1) (z i))
def roofSum (t : ℕ) := 2* ∑ i ∈ range (2^t), (1:ℝ)/cap (t+1) (z i)

theorem rise : Monotone floorSum := by
  apply monotone_nat_of_le_succ
  intro t
  unfold floorSum
  rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i _
  rw [show z (2^t+i)=z i+2^(t+1)*3 by unfold z;rw [pow_succ];ring]
  exact RimStake.split (t+1) (z i)

theorem roof (t : ℕ) : coeff (t+1) = roofSum t := by
  have g : slots (t+1) = (range (2^(t+1))).image z := by
    ext x
    simp only [slots,mem_filter,mem_range,mem_image,period,z]
    constructor
    · intro l
      exact ⟨x/6,by omega,by omega⟩
    rintro ⟨i,a,rfl⟩
    omega
  unfold coeff roofSum
  rw [g,sum_image,show (range (2^(t+1)))=range (2^t+2^t) by rw [pow_succ,mul_two],
    sum_range_add,two_mul]
  · congr 1
    apply sum_congr rfl
    intro i _
    rw [show z (2^t+i)=z i+2^(t+1)*3 by unfold z;rw [pow_succ];ring,(shadow ..).1]
  intro i _ j _ a
  unfold z at a
  omega

theorem compare (t : ℕ) : floorSum t ≤ coeff (t+1) := by
  rw [roof]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
  exact sum_le_sum fun i _ => sub_le_self _ (by positivity)

theorem bracket (t : ℕ) : floorSum t ≤ κ ∧ κ ≤ roofSum t := by
  constructor
  · apply ge_of_tendsto RimLaw.limit
    filter_upwards [eventually_ge_atTop (t+1)] with i h
    have f := (rise (show t ≤ i-1 by omega)).trans (compare (i-1))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at f
  rw [←roof]
  exact ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩;exact nonneg i⟩ _
#print axioms bracket
end
end RimBounds
