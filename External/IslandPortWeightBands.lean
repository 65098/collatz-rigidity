-- Lean 4.30.0-rc2. The support may shrink, and individual weights may decrease partially.
import IslandPortFanUnion
namespace IslandPortWeightBands
open Classical
noncomputable section
variable (F : Finset ℕ) (g : ℕ → ℕ → ℕ)
def total (n : ℕ) := ∑ x∈F, g n x
def enters (i n : ℕ) := total F g n < 2^(i+1)
def band (P i : ℕ) :=
  if h : ∃ n, enters F g i n then F.filter fun x => 2^i < P*g (Nat.find h) x else ∅
def book (P L : ℕ) := (Finset.range L).biUnion (band F g P)
theorem cap (P i : ℕ) : (band F g P i).card ≤ 2*P := by
  unfold band
  split
  next h =>
    let A := F.filter fun x => 2^i < P*g (Nat.find h) x
    have v : total F g (Nat.find h) < 2^(i+1) := Nat.find_spec h
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos i)
    calc
      A.card * 2^i = ∑ _x∈A, 2^i := by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ ∑ x∈A, P*g (Nat.find h) x :=
        Finset.sum_le_sum fun _ m => le_of_lt (Finset.mem_filter.mp m).2
      _ = P*(∑ x∈A, g (Nat.find h) x) := (Finset.mul_sum ..).symm
      _ ≤ P*total F g (Nat.find h) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      _ ≤ P*2^(i+1) := Nat.mul_le_mul_left _ v.le
      _ = _ := by rw [pow_succ];ring
  simp
theorem size (P L : ℕ) : (book F g P L).card ≤ L*(2*P) := by
  apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => cap F g P i)).trans_eq
    (by rw [smul_eq_mul,Finset.card_range])
theorem covers {P L n x : ℕ} (m : ∀ a b, a≤b → ∀ v∈F, g b v≤g a v)
    (l : total F g 0<2^L) (u : x∈F) (h : total F g n<P*g n x) :
    x∈book F g P L := by
  have p : 0<total F g n := by
    have t := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt h)
    exact lt_of_lt_of_le t (Finset.single_le_sum (f:=g n) (fun _ _ => Nat.zero_le _) u)
  have b : total F g n ≤ total F g 0 := Finset.sum_le_sum (m 0 n (Nat.zero_le _))
  let i := Nat.log 2 (total F g n)
  have e : enters F g i n := Nat.lt_pow_succ_log_self (by decide) _
  have r : ∃ j, enters F g i j := ⟨n,e⟩
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.log_lt_of_lt_pow p.ne' (b.trans_lt l)),?_⟩
  rw [band,dif_pos r]
  exact Finset.mem_filter.mpr ⟨u,((Nat.pow_log_le_self 2 p.ne').trans_lt h).trans_le
    (Nat.mul_le_mul_left _ (m _ _ (Nat.find_min' r e) x u))⟩
#print axioms size
#print axioms covers
end
end IslandPortWeightBands
