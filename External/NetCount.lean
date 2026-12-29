import NetCut
namespace NetCount
open Finset Classical CrossScale NetAverage NetSum Filter Topology
noncomputable section
variable {P : ℕ → Prop} {n A B : ℕ}

def num (P : ℕ → Prop) (N : ℕ) : ℝ := ((range N).filter P).card

theorem rangeBound (P : ℕ → Prop) (N : ℕ) : 0 ≤ num P N ∧ num P N ≤ N := by
  unfold num
  exact ⟨by positivity,by exact_mod_cast (card_le_card (filter_subset ..)).trans (card_range N).le⟩

theorem split (P : ℕ → Prop) (u : A ≤ B) :
    num P B - num P A = ↑((Ico A B).filter P).card := by
  have e : (range B).filter P = (range A).filter P ∪ (Ico A B).filter P := by
    ext x
    simp only [mem_filter,mem_range,mem_union,mem_Ico]
    grind
  have d : Disjoint ((range A).filter P) ((Ico A B).filter P) := by
    apply disjoint_left.mpr
    intro x a b
    exact (mem_range.mp (mem_filter.mp a).1).not_ge (mem_Ico.mp (mem_filter.mp b).1).1
  rw [num,num,e,card_union_of_disjoint d,Nat.cast_add,add_sub_cancel_left]

theorem pad (P : ℕ → Prop) (u : A ≤ B) :
    0 ≤ num P B - num P A ∧ num P B - num P A ≤ ↑(B-A) := by
  rw [split P u]
  exact ⟨by positivity,by exact_mod_cast (card_le_card (filter_subset ..)).trans (Nat.card_Ico ..).le⟩

theorem localCount (P : ℕ → Prop) (u : 0<n) :
    3*n*H P (3*n) (4*n) ≤ num P (4*n)-num P (3*n) ∧
      num P (4*n)-num P (3*n) ≤ 4*n*H P (3*n) (4*n) := by
  let S := (Ico (3*n) (4*n)).filter P
  have e : H P (3*n) (4*n) = ∑ x ∈ S, (1:ℝ)/x := by unfold S;rw [sum_filter];rfl
  rw [split P (by omega),e,show (↑((Ico (3*n) (4*n)).filter P).card:ℝ) = ∑ _x ∈ S, (1:ℝ) by
    rw [sum_const,nsmul_eq_mul,mul_one],mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro x v
    have a := (mem_Ico.mp (mem_filter.mp v).1).1
    have : 0<x := by omega
    rw [←mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact_mod_cast a
  apply sum_le_sum
  intro x v
  obtain ⟨a,b⟩ := mem_Ico.mp (mem_filter.mp v).1
  have : 0<x := by omega
  rw [←mul_div_assoc,mul_one,one_le_div (by positivity)]
  exact_mod_cast b.le

theorem sign (h : ∀ x, P (T x) ↔ P x) : 0 ≤ net P := by
  have u : 0 ≤ 2*net P := by
    apply ge_of_tendsto (NetCut.harmonic h)
    filter_upwards with n
    exact sum_nonneg fun _ _ => by unfold NetShift.g;split <;> positivity
  linarith

theorem interval (h : ∀ x, P (T x) ↔ P x) {ε : ℝ} (v : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (6*net P-ε)*n ≤ num P (4*n)-num P (3*n) ∧
      num P (4*n)-num P (3*n) ≤ (8*net P+ε)*n := by
  have g := NetCut.harmonic h
  filter_upwards [eventually_gt_atTop 0,g.eventually (lt_mem_nhds
    (show 2*net P-ε/3 < 2*net P by linarith)),g.eventually_lt_const
    (show 2*net P < 2*net P+ε/4 by linarith)] with n p a b
  have d := localCount P p
  have y := Nat.cast_nonneg (α:=ℝ) n
  constructor
  · linarith only [d.1,mul_le_mul_of_nonneg_right a.le y]
  linarith only [d.2,mul_le_mul_of_nonneg_right b.le y]
#print axioms interval
end
end NetCount
