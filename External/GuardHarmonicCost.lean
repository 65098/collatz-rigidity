-- Lean 4.30.0-rc2. Two populations. Adapted from ForestDisjoint, ForestScoreCost, ForestAverage and ForestSandwich.
import GuardRatioHarmonic

namespace GuardHarmonicCost
open GuardSourceTower GuardBloomCost ForestReturn IslandPortReturn Finset Classical

variable (P : ℕ → Finset ℕ)
private theorem row (S : ℕ → Finset ℕ) (H j : ℕ) :
    (∑ i∈(range H).filter (fun i => i≤j), ∑ x∈low P 0 i, ((fiber S i x j).card:ℝ)) ≤
      ((S j).card:ℝ) := by
  unfold fiber
  simp_rw [← sum_boole]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply le_trans _ (show (∑ _y ∈ S j, (1:ℝ)) ≤ ((S j).card:ℝ) by simp)
  apply sum_le_sum
  intro y _
  simp only [sum_ite_eq]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by split <;> norm_num))
  rw [sum_boole]
  exact_mod_cast GuardSourceTower.cap P 0 H y

theorem disjoint (S : ℕ → Finset ℕ) (H : ℕ) :
    (∑ i∈range H, ∑ x∈low P 0 i, volume S i x H / 2^(i+1)) ≤ total S H := by
  have point (j : ℕ) (_ : j∈range H) :
      (∑ i∈range H, if i≤j then
        ∑ x∈low P 0 i, ((fiber S i x j).card:ℝ)/2^(j-i)/2^(i+1) else 0) ≤ mass S j := by
    rw [← sum_filter]
    apply le_trans _ (div_le_div_of_nonneg_right (row P S H j) (by positivity : (0:ℝ)≤2^(j+1)))
    rw [sum_div]
    apply sum_le_sum
    intro i m
    have l := (mem_filter.mp m).2
    rw [sum_div]
    apply sum_le_sum
    intro x _
    rw [div_div,← pow_add,show j-i+(i+1)=j+1 by omega]
  apply le_trans _ (sum_le_sum point)
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_filter, sum_comm]
  unfold volume
  simp_rw [sum_div]
  exact le_rfl

open ForestFast GuardRatioHigh StripStopping GuardFastVisits GuardWalkVolume GateTest Filter
noncomputable def cost (S : ℕ → Finset ℕ) (A H : ℕ) : ℝ :=
  ∑ i∈Finset.range H, ∑ x∈low P 0 i, scoreAt S A i x H * fee i x / 2^(i+1)

theorem price (D : ActiveWalk.Budget) {S : ℕ → Finset ℕ} (fit : GuardBloomCost.Fits P)
    (A H : ℕ) :
    (∑ i∈Finset.range H, ∑ x∈low P 0 i,
      charge D (A+2) (scoreAt S A i x H) * fee i x / 2^(i+1)) ≤
      charge D (A+2) 0 * StripWeighted.stock D P 0 + factor D * cost P S A H := by
  have nn : 0 ≤ charge D (A+2) 0 := by
    unfold charge
    rw [mul_zero,add_zero]
    have h : 0≤D.B := by linarith [D.pos]
    positivity
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (StripWeighted.antichain D fit H) nn) le_rfl)
  unfold cost StripWeighted.price
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  unfold charge
  exact le_of_eq (by ring)


variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ) (S : ℕ → Finset ℕ) (u : ∀ j, S j ⊆ fast K j)
include u in

theorem upper (H : ℕ) :
    cost (fast K) S A H ≤ 4 * total S H := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  apply le_trans _ (mul_le_mul_of_nonneg_left (disjoint (fast K) S H) (by norm_num : (0:ℝ)≤4))
  unfold cost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (ForestReverse.bound D (fun j => (u j).trans (ForestFirst.sub K j)) (ForestFirst.reg (Finset.mem_filter.mp hx).1) A H)
    (by positivity)

include u in
theorem bound (D : ActiveWalk.Budget) (H : ℕ) :
    total S H ≤ charge D (A+2) 0 * StripWeighted.stock D (fast K) 0 +
      factor D * cost (fast K) S A H := by
  apply le_trans _ (price (fast K) D (S:=S) (ForestAverage.fit K) A H)
  refine ForestVariable.atCut (A:=IslandPortReturn.fiber S) H ?_ ?_
  · intro i x m
    have a := (Finset.mem_filter.mp m).1
    exact scoreBound S (fun j => (u j).trans (ForestFirst.sub K j)) D
      (Finset.mem_range.mp (ForestAverage.fit K i a)) (ForestFirst.reg a).2 le_rfl
  intro j y m
  obtain ⟨i,l,x,h,v⟩ := ForestFirst.cover K j y (u j m)
  exact ⟨i,l,x,h,Finset.mem_filter.mpr ⟨m,(Finset.mem_filter.mp v).2⟩⟩

noncomputable def residual (R : ℝ) (h : ℕ) := fast K h \ GuardRatioHarmonic.cheap (fast K) R h
theorem grows (R : ℝ) (bad : ∃ x, 0<x ∧ ¬Converges x) :
    Tendsto (cost (fast K) (residual K R) A) atTop atTop := by
  have v := ForestRich.remove (ForestFirst.survives bad K)
    (GuardRatioHarmonic.paid (fast K) R (ForestAverage.fit K))
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  apply tendsto_atTop.2
  intro C
  let B := charge D (A+2) 0 * StripWeighted.stock D (fast K) 0
  have a : ∃ N, B+factor D*C < total (residual K R) N := by
    by_contra! b
    exact v (summable_of_sum_range_le (fun i => by unfold mass;positivity) b)
  obtain ⟨N,l⟩ := a
  filter_upwards [eventually_ge_atTop N] with H h
  have m : total (residual K R) N ≤ total (residual K R) H :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => by unfold mass;positivity)
  apply le_of_mul_le_mul_left _ (GuardWalkRich.pos D)
  exact le_of_add_le_add_left (l.le.trans (m.trans (bound K A _ (fun _ => Finset.sdiff_subset) D H)))
#print axioms upper
#print axioms bound
#print axioms grows
end GuardHarmonicCost
