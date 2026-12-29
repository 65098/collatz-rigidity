import LoadRate
namespace LoadMiddle
open Finset Classical TimedClock RapidWeights LoadFiber LoadSum Filter Topology
noncomputable section
variable {M H J D : ℕ}

def middle (M H J D : ℕ) := (resistant M H J).filter fun z =>
  M ≤ D*((cell M H z).card*H) ∧ (cell M H z).card*H < 2*coeff (bits M)*M
def light (M H J D : ℕ) := (resistant M H J).filter fun z => D*((cell M H z).card*H) < M

theorem tiny (w : Window M H) (J D : ℕ) : D*weight M H (light M H J D) ≤ M := by
  have s : light M H J D ⊆ targets H := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have p := positive w
  have d : (light M H J D).card ≤ H := by
    apply (card_le_card s).trans
    rw [targets,Nat.card_Icc]
    omega
  apply Nat.le_of_mul_le_mul_right _ p
  unfold weight
  rw [mul_assoc,sum_mul,mul_sum]
  apply le_trans (b:=∑ _z ∈ light M H J D, M) (sum_le_sum (fun _ h => (mem_filter.mp h).2.le))
  rw [sum_const,smul_eq_mul,mul_comm M H]
  exact Nat.mul_le_mul_right _ d

theorem cover (M H J D : ℕ) :
    load M H J ≤ weight M H (light M H J D) + weight M H (heavy M H) +
      weight M H (middle M H J D) := by
  unfold load weight
  rw [←total,←total,←total,←total]
  apply le_trans _ ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  apply card_le_card
  intro x a
  obtain ⟨z,h,r⟩ := mem_biUnion.mp a
  by_cases u : D*((cell M H z).card*H) < M
  · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨h,u⟩,r⟩))
  by_cases v : 2*coeff (bits M)*M ≤ (cell M H z).card*H
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨z,mem_filter.mpr ⟨(mem_filter.mp h).1,v⟩,r⟩))
  exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨h,le_of_not_gt u,lt_of_not_ge v⟩,r⟩)

theorem split (w : Window M H) (J D : ℕ) :
    D*load M H J ≤ M + 2*D*(LoadMask.except M).card + D*weight M H (middle M H J D) := by
  have q := Nat.mul_le_mul_left D (cover M H J D)
  linarith only [q,tiny w J D,Nat.mul_le_mul_left D (tail w)]

theorem count (M H J D : ℕ) :
    weight M H (middle M H J D) * H ≤ (middle M H J D).card * (2*coeff (bits M)*M) := by
  unfold weight
  rw [sum_mul]
  apply le_trans (b:=∑ _z ∈ middle M H J D, 2*coeff (bits M)*M)
    (sum_le_sum (fun _ h => (mem_filter.mp h).2.2.le))
  rw [sum_const,smul_eq_mul]

theorem negligible (c : ℕ) : ∀ᶠ M in atTop, c*(LoadMask.except M).card < M := by
  have g := LoadMask.negligible.const_mul (c:ℝ)
  rw [mul_zero] at g
  filter_upwards [g.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_gt_atTop 0] with M h p
  change (c:ℝ)*((LoadMask.except M).card/M) < 1 at h
  rw [←mul_div_assoc,div_lt_one (Nat.cast_pos.mpr p)] at h
  exact_mod_cast h
#print axioms split
end
end LoadMiddle
