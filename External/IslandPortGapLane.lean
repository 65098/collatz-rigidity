-- Lean 4.30.0-rc2. A prefix-dependent recovery test, with a variable fourth-power delay.
import IslandPortGapFee
namespace IslandPortGapLane
open IslandPortEarliestFee GuardSourceTower IslandPortReturn Classical
open ActiveWalk StripWidths ActiveWalk.Sharp.IslandPortGapTail
noncomputable section

def bill (D : Budget) := mult D*(1+D.B)
theorem billPos (D : Budget) : 0≤bill D :=
  mul_nonneg (positive D) (by linarith [D.pos])

def lane (K : ℕ → ℕ → ℕ) (i x j : ℕ) :=
  if ((K i x+1)^2)^2 ≤ j-i then fiber (StripVolume.low (K i x)) i x j else ∅

theorem row (D : Budget) {i x : ℕ} (p : Regular i x) (K : ℕ → ℕ → ℕ) (H : ℕ) :
    amount (lane K) i x H ≤ bill D*StripStopping.fee i x := by
  obtain ⟨s,a,e,q,_⟩ := state p
  let k := K i x
  let U := (k+1)^2
  let R := (Finset.range H).filter fun j => i≤j
  let V := R.filter fun j => U^2≤j-i
  let f := fun j => j-i-U^2
  have m (j) (b : j∈V) : i≤j ∧ U^2≤j-i ∧ j<H :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp b).1).2,(Finset.mem_filter.mp b).2,
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp b).1).1⟩
  have z : Set.InjOn f (V : Set ℕ) := by
    intro j b l c eq
    have := m j b
    have := m l c
    unfold f at eq;omega
  have r : V.image f ⊆ Finset.range H := by
    intro n d
    obtain ⟨j,b,rfl⟩ := Finset.mem_image.mp d
    exact Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt ((Nat.sub_le _ _).trans_lt (m j b).2.2))
  let G := fun n => tree (flag k) (U^2+n) s
  have t : amount (lane K) i x H ≤ ∑ n∈Finset.range H, G n := by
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
      rw [lane,if_pos b,Nat.add_sub_of_le b]
      exact g
    rename_i b
    rw [lane,if_neg b];simp
  apply t.trans
  have u : 1≤U := by unfold U;exact Nat.one_le_pow _ _ (by omega)
  have g := tail D q k U H u
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<U by exact_mod_cast u)
  apply g.trans
  rw [StripStopping.fee,← e]
  unfold level bill U width
  push_cast
  exact le_of_eq (by ring)

def charged (P : Pool) (A : ℕ → ℕ → Pool) (j : ℕ) :=
  (DepthPool.pool j).filter fun y => ∃ i≤j, ∃ x∈low P 0 i, y∈A i x j

theorem paid {P : Pool} (p : ∀ i, ∀ x∈P i, Regular i x) (K : ℕ → ℕ → ℕ) :
    Summable (mass (charged P (lane K))) := by
  obtain ⟨D⟩ := existsBudget
  have u : ∀ i, P i⊆Finset.range (2^(i+1)) := fun i x m => GuardBloomCost.fitsPool i (p i x m).1
  apply summable_of_sum_range_le (c:=bill D*StripWeighted.stock D P 0) (fun _ => by unfold mass; positivity)
  intro H
  exact IslandPortGapFee.cap D u (billPos D) (A:=lane K)
    (fun i x v => row D (p i x (Finset.mem_filter.mp v).1) K)
    (fun _ _ v => (Finset.mem_filter.mp v).2) H
#print axioms row
#print axioms paid
end
end IslandPortGapLane
