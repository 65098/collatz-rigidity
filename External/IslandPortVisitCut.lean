-- Lean 4.30.0-rc2. Adaptive classes of actual returns inside a quadrupling time block.
import IslandPortVisitBill
namespace IslandPortVisitCut
open IslandPortVisitBill GuardSourceTower GuardBloomCost Classical
noncomputable section

def index (j : ℕ) := j.log2/2
theorem atBlock {m j : ℕ} (b : j∈block m) : index j=m := by
  obtain ⟨l,u⟩ := Finset.mem_Ico.mp b
  have p := ((Nat.two_pow_pos _).trans_le l).ne'
  have a := (Nat.le_log2 p).mpr l
  have e : j.log2<2*(m+1) := by
    by_contra! q
    exact u.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) q).trans (Nat.log2_self_le p))
  unfold index;omega

variable (S : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ) (F k : ℕ → ℕ)
def rankAt (j y : ℕ) := (visits (cell S f (index j) (f j y)) j y).card
def drop (j : ℕ) := (S j).filter fun y => f j y<F (index j) ∧ rankAt S f j y<k (index j)

theorem paid (sub : ∀ j, S j ⊆ DepthPool.pool j)
    (price : Summable fun m => (F m:ℝ)*k m/2^m) : Summable (mass (drop S f F k)) := by
  obtain ⟨C,p,v⟩ := each
  let A := drop S f F k
  let z := fun m => ∑ j∈block m, mass A j
  have b (m : ℕ) : z m ≤ C*((F m:ℝ)*k m/2^m) := by
    by_cases l : k m=0
    · have a (j) (t : j∈block m) : A j=∅ := by simp [A,drop,atBlock t,l]
      unfold z
      rw [Finset.sum_eq_zero (fun j t => by rw [mass,a j t];simp),l]
      simp
    let B := fun c => low (cell S f m c) (k m-1)
    have h (j) (t : j∈block m) : A j ⊆ (Finset.range (F m)).biUnion (fun c => B c j) := by
      intro y a
      obtain ⟨u,r,s⟩ := Finset.mem_filter.mp a
      unfold rankAt at s
      rw [atBlock t] at r s
      exact Finset.mem_biUnion.mpr ⟨f j y,Finset.mem_range.mpr r,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨u,t,rfl⟩,Nat.le_pred_of_lt s⟩⟩
    apply le_trans (b:=∑ j∈block m, ∑ c∈Finset.range (F m), mass (B c) j)
    · apply Finset.sum_le_sum
      intro j t
      unfold mass
      rw [← Finset.sum_div,← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card
        (h j t)).trans Finset.card_biUnion_le)) (by positivity)
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (fun c _ => v S sub f m c (k m-1))).trans
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]
    exact le_of_eq (by ring)
  have nn (m : ℕ) : 0≤z m := Finset.sum_nonneg fun _ _ => by unfold mass;positivity
  have s : Summable z := Summable.of_nonneg_of_le nn b (price.mul_left C)
  have r (j : ℕ) : total A (2^(2*j)) = mass A 0 + ∑ i∈Finset.range j, z i := by
    induction j with
    | zero => simp [total]
    | succ j ih =>
      rw [Finset.sum_range_succ,← add_assoc,← ih]
      unfold z block total
      rw [Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide) (by omega))]
      ring
  apply summable_of_sum_range_le (c:=mass A 0 + ∑' i, z i) (fun _ => by unfold mass; positivity)
  intro j
  apply le_trans _ ((r j).le.trans (add_le_add le_rfl (s.sum_le_tsum _ (fun i _ => nn i))))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
    ((Nat.lt_two_pow_self (n:=j)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
    (fun _ _ _ => by unfold mass; positivity)
#print axioms paid
end
end IslandPortVisitCut
