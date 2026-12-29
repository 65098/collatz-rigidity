-- Lean 4.30.0-rc2. All parent-specific thresholds simultaneously.
import IslandPortGapNear
namespace IslandPortGapScale
open IslandPortEarliestFee GuardSourceTower IslandPortReturn Classical
open ActiveWalk StripWidths ActiveWalk.Sharp.IslandPortGapTail IslandPortGapLane
open IslandPortGrove (rent rents)
noncomputable section
variable (K : ℕ → ℕ → ℕ → ℕ)
def part (m : ℕ) (i x j : ℕ) :=
  if ((K i x m+1)^2*(m+1)^2)^2 ≤ j-i then fiber (StripVolume.low (K i x m)) i x j else ∅

theorem row (D : Budget) {i x : ℕ} (p : Regular i x) (m H : ℕ) :
    amount (part K m) i x H ≤ bill D*StripStopping.fee i x*rent m := by
  obtain ⟨s,a,e,q,_⟩ := state p
  let k := K i x m
  let U := (k+1)^2*(m+1)^2
  let R := (Finset.range H).filter fun j => i≤j
  let V := R.filter fun j => U^2≤j-i
  let f := fun j => j-i-U^2
  have aux (j) (b : j∈V) : i≤j ∧ U^2≤j-i ∧ j<H :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp b).1).2,(Finset.mem_filter.mp b).2,
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp b).1).1⟩
  have z : Set.InjOn f (V : Set ℕ) := by
    intro j b l c eq
    have := aux j b
    have := aux l c
    unfold f at eq;omega
  have r : V.image f ⊆ Finset.range H := by
    intro n d
    obtain ⟨j,b,rfl⟩ := Finset.mem_image.mp d
    exact Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt ((Nat.sub_le _ _).trans_lt (aux j b).2.2))
  let G := fun n => tree (flag k) (U^2+n) s
  have t : amount (part K m) i x H ≤ ∑ n∈Finset.range H, G n := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f:=G) r
      (fun n _ _ => nonneg (fun v => by unfold flag;split <;> norm_num) _ _))
    rw [Finset.sum_image z]
    unfold V
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j l
    have v := (Finset.mem_filter.mp l).2
    split
    · rename_i b
      have g := StripVolume.lowFlag a k (j-i)
      rw [Nat.add_sub_of_le v] at g
      unfold G f
      rw [part,if_pos b,Nat.add_sub_of_le b]
      exact g
    rename_i b
    rw [part,if_neg b];simp
  apply t.trans
  have u : 1≤U := by change 0<U;unfold U;positivity
  have g := tail D q k U H u
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<U by exact_mod_cast u)
  apply g.trans
  rw [StripStopping.fee,← e]
  unfold level bill U width rent
  push_cast
  exact le_of_eq (by field_simp)


def bundle (i x j : ℕ) := (Finset.range (j+1)).biUnion fun m => part K m i x j

theorem allRows (D : Budget) {i x : ℕ} (p : Regular i x) (H : ℕ) :
    amount (bundle K) i x H ≤ (bill D * ∑' m, rent m)*StripStopping.fee i x := by
  let R := (Finset.range H).filter fun j => i≤j
  have h : amount (bundle K) i x H ≤ ∑ j∈R, ∑ m∈Finset.range H,
      ((part K m i x j).card:ℝ)/2^(j-i) := by
    apply Finset.sum_le_sum
    intro j b
    rw [← Finset.sum_div,← Nat.cast_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Finset.mem_range.mp (Finset.mem_filter.mp b).1)) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_comm] at h
  apply h.trans
  apply le_trans (Finset.sum_le_sum (s:=Finset.range H) (fun m _ => row K D p m H))
  rw [← Finset.mul_sum,mul_right_comm (bill D) (∑' m, rent m)]
  exact mul_le_mul_of_nonneg_left (rents.sum_le_tsum _ (fun m _ => by unfold rent;positivity))
    (mul_nonneg (billPos D) (by unfold StripStopping.fee;positivity))

theorem paid {P : Pool} (p : ∀ i, ∀ x∈P i, Regular i x) :
    Summable (mass (charged P (bundle K))) := by
  obtain ⟨D⟩ := existsBudget
  exact IslandPortGapNear.charge (mul_nonneg (billPos D)
    (tsum_nonneg (fun m => by unfold rent; positivity : ∀ m, 0≤rent m))) p
    (fun i x a => allRows K D (p i x a))
#print axioms paid
end
end IslandPortGapScale
