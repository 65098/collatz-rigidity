import ColumnCriterion
namespace ColumnKernel
open Finset Classical Clock24 CrossScale NearLanding NearSites NearColumns ColumnBill
noncomputable section
variable {n H k b t v x z h D : ℕ}

def active (h t v : ℕ) := 2^h*step t v ≤ 2^t ∧ 2^t < 8*(2^h*step t v)
def inc (h t v z : ℕ) : ℕ :=
  if active h t v ∧ z % step t v = run v t % step t v then 1 else 0
def weight (k h z : ℕ) := ∑ t ∈ range (20*k+1), ∑ v ∈ range (2^t), inc h t v z
def modulus (k : ℕ) := 3^(20*k)
def excess (k h D z : ℕ) := weight k h z - D*2^h
def tail (k h D : ℕ) := ∑ z ∈ range (modulus k), excess k h D z

theorem reduce (w : t ≤ 100*n) (B : b ∈ boxes n k t v) :
    active (100*n-b) t v := by
  obtain ⟨c,l,r⟩ := mem_filter.mp B
  have u := (mem_Icc.mp c).2
  have p : (2:ℕ)^b * 2^(100*n-b) = 2^(100*n) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
  have e : (2:ℕ)^b * (2^(100*n-b)*step t v) = scale (100*n) t v * 2^t := by
    unfold scale
    rw [←mul_assoc,p,mul_assoc, mul_comm (length _ _), ColumnCrowd.part t n w,mul_comm]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
    rw [e]
    exact Nat.mul_le_mul_right _ l
  apply Nat.lt_of_mul_lt_mul_left (a:=2^b)
  rw [mul_left_comm (2^b) 8,e,←mul_assoc 8]
  exact Nat.mul_lt_mul_of_pos_right r (Nat.two_pow_pos _)

theorem periodic (k h z : ℕ) : weight k h (z % modulus k) = weight k h z := by
  unfold weight
  apply sum_congr rfl
  intro t T
  apply sum_congr rfl
  intro v _
  have u := mem_range.mp T
  have e : step t v ∣ modulus k := pow_dvd_pow 3 ((Competition.oddsBound v t).trans (by omega))
  unfold inc
  rw [Nat.mod_mod_of_dvd _ e]

theorem paid (d : 20*k ≤ 100*n) :
    total n H k ≤ ∑ b ∈ cuts n k, ∑ z ∈ sites n H k b, weight k (100*n-b) z := by
  have f (t) (T : t ∈ range (20*k+1)) (v : ℕ) :
      bill n H k t v ≤ ∑ b ∈ cuts n k, ∑ z ∈ sites n H k b, inc (100*n-b) t v z := by
    have w := mem_range.mp T
    apply le_trans _ (sum_le_sum_of_subset (show boxes n k t v ⊆ cuts n k from filter_subset ..))
    apply sum_le_sum
    intro b B
    apply (min_le_right ..).trans
    have a := reduce (by omega : t ≤ 100*n) B
    simp [col,inc,a]
  unfold total
  apply (sum_le_sum fun t T => sum_le_sum fun v _ => f t T v).trans
  unfold weight
  simp_rw [show ∀ t, (∑ v ∈ range (2^t), ∑ b ∈ cuts n k, ∑ z ∈ sites n H k b, inc (100*n-b) t v z) =
    ∑ b ∈ cuts n k, ∑ v ∈ range (2^t), ∑ z ∈ sites n H k b, inc (100*n-b) t v z from fun t => sum_comm]
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [sum_comm (s:=sites n H k b)]
  apply sum_le_sum
  intro t _
  exact sum_comm.le
#print axioms paid
end
end ColumnKernel
