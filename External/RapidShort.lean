import RapidScale
namespace RapidShort
open Finset Classical RapidScale RapidBudget RapidSites TimedClock CrossScale
noncomputable section
variable {M b : ℕ}

def slow (M : ℕ) := (Ico M (2*M)).filter fun x => ∀ t, t+bits M/400 ≤ limit M →
    (bits M)^12 < run x t
def keptSlow (M : ℕ) := slow M \ PortResidualMask.blocked (bits M)
def pay (u : ℕ) := 3*factor u*weight u
def loss (u : ℕ) := (96490:ℝ)*pay u / 2^u

theorem row (p : 0<M) (a : 2^60 ≤ bits M) (h : 90 ≤ k (bits M))
    (l : b ∈ levels (bits M)) :
    ((keptSlow M).filter fun x => cheap x b).card * 2^b ≤
    (RapidLocal.lost (index (bits M)) b).card*(RapidFiber.span (bits M)*(48245*M)) := by
  let n := bits M
  let Z := Icc (2^(b-1)) (2^b) ∩ RapidLocal.lost (index n) b
  apply le_trans _ (Nat.mul_le_mul_right _ (show Z.card ≤
    (RapidLocal.lost (index n) b).card from card_le_card inter_subset_right))
  apply localRow p a l (show Z ⊆ Icc (2^(b-1)) (2^b) from inter_subset_left)
  intro x u
  obtain ⟨m,c⟩ := mem_filter.mp u
  obtain ⟨g,e⟩ := mem_sdiff.mp m
  obtain ⟨q,f⟩ := mem_filter.mp g
  obtain ⟨t,T,land,y,w⟩ := track p a l q e c
  refine mem_biUnion.mpr ⟨run x t,mem_inter.mpr ⟨y,?_⟩,w⟩
  by_contra j
  obtain ⟨i,d,r⟩ := RapidLocal.down (mem_Icc.mp y).2 j
  have bnd := reserve a l
  have small := f (t+i) (by unfold limit;omega)
  rw [Clock24.shifted] at small
  exact small.not_ge (r.trans (high h))

theorem per (p : 0<M) (a : 2^60 ≤ bits M) (h : 90 ≤ k (bits M))
    (l : b ∈ levels (bits M)) :
    ((keptSlow M).filter fun x => cheap x b).card * 2^(k (bits M)) ≤
      pay (k (bits M))*(48245*M) := by
  let n := bits M
  let u := k n
  let F := (keptSlow M).filter fun x => cheap x b
  let L := RapidLocal.lost (index n) b
  have w : F.card*2^b*2^(18*u) ≤ (weight u*2^b)*(3*factor u*2^(17*u)*(48245*M)) := by
    apply (Nat.mul_le_mul_right _ (row p a h l)).trans
    rw [mul_right_comm L.card]
    exact Nat.mul_le_mul (money h l) (Nat.mul_le_mul_right _ (clocks n))
  rw [show 18*u=17*u+u by omega,pow_add] at w
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^b*2^(17*u) by positivity)
  change F.card*2^u*_ ≤ pay u*(48245*M)*_
  unfold pay
  linarith only [w]

theorem total (p : 0<M) (a : 2^60 ≤ bits M) (h : 90 ≤ k (bits M)) :
    (keptSlow M).card*2^k (bits M) ≤ 96490*pay (k (bits M))*M := by
  have sub : keptSlow M ⊆ Ico M (2*M) \ PortResidualMask.blocked (bits M) :=
    sdiff_subset_sdiff (filter_subset ..) (Subset.refl _)
  have f := Nat.mul_le_mul_right (2^k (bits M)) (localCover p a sub)
  rw [mul_assoc 2, sum_mul] at f
  have d := f.trans (Nat.mul_le_mul_left 2 (sum_le_sum fun b l => per p a h l))
  rw [sum_const,smul_eq_mul] at d
  have z : 0<(levels (bits M)).card :=
    card_pos.mpr ⟨RapidCut.bottom (bits M),mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  apply Nat.le_of_mul_le_mul_right _ z
  linarith only [d]

theorem bound (p : 0<M) (a : 2^60 ≤ bits M) (h : 90 ≤ k (bits M)) :
    ((slow M).card:ℝ)/M ≤ 4/((bits M:ℝ)+1)^4+loss (k (bits M)) := by
  have sub : slow M ⊆ PortResidualMask.blocked (bits M) ∪ keptSlow M := by
    intro x v
    by_cases q : x ∈ PortResidualMask.blocked (bits M)
    · exact mem_union_left _ q
    exact mem_union_right _ (mem_sdiff.mpr ⟨v,q⟩)
  have r := (card_le_card sub).trans (card_union_le ..)
  have u : ((keptSlow M).card:ℝ) ≤ loss (k (bits M))*M := by
    unfold loss
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) _)]
    exact_mod_cast total p a h
  rw [div_le_iff₀ (Nat.cast_pos.mpr p),add_mul]
  exact (show ((slow M).card:ℝ) ≤ (PortResidualMask.blocked (bits M)).card+
    ((keptSlow M).card:ℝ) by exact_mod_cast r).trans (add_le_add (RapidEstimate.exception p) u)
#print axioms bound
end
end RapidShort
