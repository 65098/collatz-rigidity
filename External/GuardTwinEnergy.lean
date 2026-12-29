-- Lean 4.30.0-rc2. Pair sum for a single population of actual prefixes.
import ForestTwinHarmonic
namespace GuardTwinEnergy
open GuardRatioHarmonic GuardSourceTower GuardBloomCost StripStopping Finset Classical
open GateTest Filter ForestTwin
noncomputable section
variable (S : ℕ → Finset ℕ) (D : ActiveWalk.Budget)
def energy (H : ℕ) := ∑ i∈range H, (∑ x∈S i, elapsed S i x)/(2:ℝ)^(i+1)
def capital := 1 + (∑ x∈range 2, fund D 0 x)/2
theorem positive : 0 < capital D := by
  have p : 0 ≤ ∑ x∈range 2, fund D 0 x := sum_nonneg fun _ _ => StripStopping.pos _ _ _
  unfold capital
  linarith
theorem paid (u : Fits S) (H : ℕ) {R : ℝ} (r : 0≤R) :
    total (cheap S R) H ≤ (R+1)*capital D := by
  apply (GuardRatioHarmonic.bound S D R u H).trans
  simp only [GuardRatioHarmonic.stock,bank,elapsed,range_zero,sum_empty,sub_zero,
    max_eq_right (by linarith : 0≤R+1),← Finset.mul_sum,capital]
  linarith
theorem tail (H : ℕ) (R : ℝ) :
    R*(total S H-total (cheap S R) H) ≤ energy S H := by
  unfold total energy
  rw [← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  unfold mass
  rw [← sub_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sub,mul_comm R,mul_comm R,← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const]
  unfold cheap
  rw [sum_filter,← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  split
  · simpa using nn S i x
  · rename_i e;simpa using (lt_of_not_ge e).le

theorem square (u : Fits S) (H : ℕ) :
    total S H ^2 ≤ 4*capital D*(energy S H+total S H) := by
  have b := positive D
  have m : 0 ≤ total S H := sum_nonneg fun _ _ => by unfold mass;positivity
  let R := total S H / (2*capital D)
  have r : 0 ≤ R := by unfold R;positivity
  have t := mul_le_mul_of_nonneg_left (paid S D u H r) r
  have e := tail S H R
  have eq : R*(2*capital D) = total S H := div_mul_cancel₀ _ (by positivity)
  have q : R*total S H ≤ 2*energy S H + total S H := by
    linarith only [e,t,eq,congrArg (fun z => R*z) eq]
  nlinarith only [mul_le_mul_of_nonneg_left q b.le,congrArg (fun z => total S H*z) eq,
    mul_nonneg b.le m]

def after (i x H : ℕ) := ∑ j∈(range H).filter (i<·),
    ((IslandPortReturn.fiber S i x j).card:ℝ)/2^(j-i)
theorem exchange (H : ℕ) : energy S H =
    ∑ i∈range H, ∑ x∈S i, after S i x H / fee i x / 2^(i+1) := by
  have row (j : ℕ) (m : j∈range H) :
      (∑ y∈S j, elapsed S j y)/(2:ℝ)^(j+1) =
        ∑ i∈range H, if i<j then ∑ x∈S i,
          ((IslandPortReturn.fiber S i x j).card:ℝ)/2^(j-i)/fee i x/2^(i+1) else 0 := by
    unfold elapsed
    rw [sum_comm,sum_div,← sum_filter,show (range H).filter (·<j)=range j by
      ext i;simp only [mem_filter,mem_range];have := mem_range.mp m;omega]
    apply sum_congr rfl
    intro i t
    have e := mem_range.mp t
    unfold IslandPortReturn.fiber
    simp_rw [← sum_boole,Finset.sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [show (2:ℝ)^(j+1)=2^(j-i)*2^(i+1) by rw [← pow_add,show j-i+(i+1)=j+1 by omega]]
    simp only [tick,ite_div,zero_div,sum_ite_eq]
    split <;> ring
  unfold energy
  rw [sum_congr rfl row,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,sum_comm]
  unfold after
  simp_rw [sum_div]

theorem sufficient (K : ℕ → ℕ → ℕ → ℕ) {A : ℕ → ℕ} (v : IslandPortIterLog.Valid A)
    (C : ℝ) (p : ∃ᶠ H in atTop, 8*capital D * energy (pool K A) H ≤
      total (pool K A) H ^2 + C) : CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x l
  by_contra z
  apply ForestTwin.survives ⟨x,l,z⟩ K v
  apply summable_of_sum_range_le (c:=1+C+(8*capital D)^2)
    (fun i => by unfold mass;positivity)
  intro N
  obtain ⟨H,f,g⟩ := (p.and_eventually (eventually_ge_atTop N)).exists
  have m : total (pool K A) N ≤ total (pool K A) H :=
    sum_le_sum_of_subset_of_nonneg (range_mono g) (fun _ _ _ => by unfold mass;positivity)
  apply m.trans
  have b := square _ D (ForestTwinHarmonic.fits K (A:=A)) H
  nlinarith only [b,f,sq_nonneg (total (pool K A) H - (8*capital D+1)/2),
    sq_nonneg (8*capital D-1),sq_nonneg (8*capital D)]
#print axioms square
#print axioms exchange
#print axioms sufficient
end
end GuardTwinEnergy
