import LoadFiber
namespace LoadSum
open Finset Classical TimedClock RapidWeights LoadFiber
noncomputable section
variable {M H : ℕ} {Z : Finset ℕ}

def weight (M H : ℕ) (Z : Finset ℕ) := ∑ z ∈ Z, (cell M H z).card
def clipped (M H : ℕ) (Z : Finset ℕ) :=
  ∑ z ∈ Z, min ((cell M H z).card*H) (coeff (bits M)*M)

theorem partition (w : Window M H) (s : Z ⊆ targets H) :
    weight M H Z * H ≤ (LoadMask.except M).card * H + clipped M H Z := by
  have sub : pool M H Z ⊆ LoadMask.except M ∪ Z.biUnion (fun z => cell M H z \ LoadMask.except M) := by
    intro x a
    by_cases d : x ∈ LoadMask.except M
    · exact mem_union_left _ d
    obtain ⟨z,m,g⟩ := mem_biUnion.mp a
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,m,mem_sdiff.mpr ⟨g,d⟩⟩)
  unfold weight
  rw [←total]
  apply le_trans (Nat.mul_le_mul_right H ((card_le_card sub).trans (card_union_le ..)))
  rw [add_mul]
  apply Nat.add_le_add_left
  apply le_trans (Nat.mul_le_mul_right H card_biUnion_le)
  rw [sum_mul]
  exact sum_le_sum fun z a => le_min (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)) (point w (s a))

theorem below (M H : ℕ) (Z : Finset ℕ) : clipped M H Z ≤ weight M H Z * H := by
  unfold weight
  rw [sum_mul]
  exact sum_le_sum fun _ _ => min_le_left ..

theorem cap (M H : ℕ) (Z : Finset ℕ) : clipped M H Z ≤ Z.card*coeff (bits M)*M := by
  have h : clipped M H Z ≤ ∑ _z ∈ Z, coeff (bits M)*M :=
    sum_le_sum fun _ _ => min_le_right ..
  rwa [sum_const,smul_eq_mul,←mul_assoc] at h

theorem bound (w : Window M H) (s : Z ⊆ targets H) :
    weight M H Z * H ≤ (LoadMask.except M).card * H + Z.card*coeff (bits M)*M :=
  (partition w s).trans (Nat.add_le_add_left (cap ..) _)

theorem positive (w : Window M H) : 0 < H := by
  have e : 0 < bits M := lt_of_lt_of_le (by norm_num) w.large
  exact lt_of_lt_of_le (by positivity) w.lo

theorem fraction (w : Window M H) (s : Z ⊆ targets H) :
    (weight M H Z : ℝ)/M ≤ ((LoadMask.except M).card:ℝ)/M + (Z.card:ℝ)*coeff (bits M)/H := by
  have p : (0:ℝ)<M := Nat.cast_pos.mpr w.pos
  have q : (0:ℝ)<H := Nat.cast_pos.mpr (positive w)
  rw [←sub_le_iff_le_add',←sub_div,div_le_div_iff₀ p q,sub_mul,sub_le_iff_le_add']
  exact_mod_cast bound w s

def heavy (M H : ℕ) := (targets H).filter fun z => 2*coeff (bits M)*M ≤ (cell M H z).card*H

theorem tail (w : Window M H) : weight M H (heavy M H) ≤ 2*(LoadMask.except M).card := by
  let Z := heavy M H
  have h : ∑ _z ∈ Z, 2*coeff (bits M)*M ≤ weight M H Z * H := by
    unfold weight
    rw [sum_mul]
    exact sum_le_sum fun _ e => (mem_filter.mp e).2
  rw [sum_const,smul_eq_mul] at h
  have d : Z ⊆ targets H := filter_subset ..
  apply Nat.le_of_mul_le_mul_right _ (positive w)
  linarith only [bound w d,h]
#print axioms tail
end
end LoadSum
