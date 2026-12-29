-- Lean 4.30.0-rc2. A fully explicit moving bound in the permanent opposite-colour pool.
import IslandPortQuarterLog
namespace IslandPortQuarterPool
open GuardSourceTower ActiveWalk Filter Classical
noncomputable section
def cut (m : ℕ) := 2^m / (2*(m+1)) - 1
def widthAt (n : ℕ) := cut (n.log2/4)
theorem fits {n : ℕ} (l : 2^16≤n) : IslandPortQuarterLog.delay (widthAt n)≤n := by
  have p : 0<n := (Nat.two_pow_pos _).trans_le l
  let m := n.log2/4
  have k : 4≤m := by
    have := (Nat.le_log2 p.ne').mpr l
    unfold m;omega
  have a : 2*(m+1)≤2^m := by
    clear_value m
    induction m,k using Nat.le_induction with
    | base => decide
    | succ m b ih => rw [pow_succ];omega
  have u : cut m+1=2^m/(2*(m+1)) := Nat.sub_add_cancel ((Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [one_mul];exact a))
  have e : (cut m+1).log2≤m := by
    have r : 2^(cut m+1).log2 ≤ 2^m := (Nat.log2_self_le (by omega)).trans
      (by rw [u];exact Nat.div_le_self _ _)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp r
  have b : 2*(cut m+1)*((cut m+1).log2+1)≤2^m := by
    apply (Nat.mul_le_mul_left _ (Nat.succ_le_succ e)).trans
    rw [u,mul_comm 2,mul_assoc]
    exact Nat.div_mul_le_self _ _
  apply (Nat.pow_le_pow_left b 4).trans
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_mul_le_self _ _)).trans
    (Nat.log2_self_le p.ne')
theorem ratePaid : Summable (fun n => rate (widthAt n) n) :=
  IslandPortQuarterLog.paid ((eventually_ge_atTop (2^16)).mono fun _ h => fits h)

def small (h : ℕ) := StripVolume.low (widthAt (h+1)) h
theorem paid : Summable (mass small) := by
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _
    ((summable_nat_add_iff 1).mpr ratePaid)
  intro h
  unfold mass rate
  rw [StripLaw.count]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y v
  obtain ⟨u,e⟩ := Finset.mem_filter.mp v
  have a := GuardBloomCost.fitsPool h u
  have q := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp u).1).1).2.1.1.2
  have t := AdjacentSmall.charge (x:=y) (t:=h+1) (R:=widthAt (h+1))
    (fun z => q.2 (z.mp q.1)) e
  rw [Nat.mod_eq_of_lt (Finset.mem_range.mp a)] at t
  exact Finset.mem_filter.mpr ⟨a,t⟩
#print axioms ratePaid
#print axioms paid
end
end IslandPortQuarterPool
