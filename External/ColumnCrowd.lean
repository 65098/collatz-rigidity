import ColumnBill
namespace ColumnCrowd
open Finset Classical NearColumns ColumnBill
noncomputable section
variable {n H k b D t v : ℕ}

def rich (n H k D t : ℕ) := (range (2^t)).filter fun v =>
  ∃ b ∈ boxes n k t v, length (100*n) t ≤ D*(col n H k b t v).card
def dates (n H k D : ℕ) := (range (20*k+1)).filter fun t =>
  2^t ≤ D*(rich n H k D t).card

theorem single (n H k D t v : ℕ) (a : v ∈ range (2^t)) :
    D*bill n H k t v ≤ 3*length (100*n) t +
      (if v ∈ rich n H k D t then 3*D*length (100*n) t else 0) := by
  let L := length (100*n) t
  have m : bill n H k t v ≤ 3*L := by
    unfold bill
    apply (sum_le_sum (fun b _ => show fee n H k b t v ≤ L from min_le_left ..)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (countBoxes ..)
  split
  · exact le_add_left (by change D * _ ≤ 3*D*L;linarith only [Nat.mul_le_mul_left D m])
  rename_i h
  rw [add_zero]
  unfold bill
  rw [mul_sum]
  apply le_trans _ (Nat.mul_le_mul_right _ (countBoxes n k t v))
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro b B
  have y : D*(col n H k b t v).card < length (100*n) t :=
    lt_of_not_ge (fun w => h (mem_filter.mpr ⟨a,b,B,w⟩))
  exact (Nat.mul_le_mul_left D (min_le_right ..)).trans y.le

theorem part (t n : ℕ) (w : t ≤ 100*n) : 2^t*length (100*n) t = 2^(100*n) := by
  unfold length
  rw [←pow_add,Nat.add_sub_of_le w]

theorem one (d : 20*k ≤ 100*n) (T : t ∈ range (20*k+1)) :
    D*(∑ v ∈ range (2^t), bill n H k t v) ≤ 6*2^(100*n) +
      (if t ∈ dates n H k D then 3*D*2^(100*n) else 0) := by
  rw [mul_sum]
  apply (sum_le_sum (single n H k D t)).trans
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul]
  have eq : ((range (2^t)).filter fun v => v ∈ rich n H k D t) = rich n H k D t := by
    ext i
    simp [rich]
  rw [eq]
  have a := mem_range.mp T
  have u := part t n (by omega)
  split
  · have e : (rich n H k D t).card ≤ 2^t := (card_filter_le ..).trans (card_range _).le
    linarith only [u,Nat.mul_le_mul_right (3*D*length (100*n) t) e,
      congrArg (fun x => 3*D*x) u,Nat.zero_le (2^(100*n))]
  rename_i h
  have e : D*(rich n H k D t).card ≤ 2^t :=
    (lt_of_not_ge (fun z => h (mem_filter.mpr ⟨T,z⟩))).le
  linarith only [u,Nat.mul_le_mul_right (length (100*n) t) e]

theorem control (d : 20*k ≤ 100*n) :
    D*total n H k ≤ (20*k+1)*(6*2^(100*n)) + (dates n H k D).card*(3*D*2^(100*n)) := by
  unfold total
  rw [mul_sum]
  apply (sum_le_sum (fun _ T => one d T)).trans
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul]
  have eq : ((range (20*k+1)).filter fun t => t ∈ dates n H k D) = dates n H k D := by
    ext i
    simp [dates]
  rw [eq]
#print axioms control
end
end ColumnCrowd
