import LoadPath
namespace LoadMask
open Finset Classical RapidScale RapidShort TimedClock RapidSites RapidBudget LoadPath
open Filter Topology CrossScale
noncomputable section
variable {M b : ℕ}

def miss (M : ℕ) := ((Ico M (2*M)) \ PortResidualMask.blocked (bits M)).filter fun x => ¬pass M x
def except (M : ℕ) := PortResidualMask.blocked (bits M) ∪ miss M

theorem row (p : 0<M) (a : 2^60 ≤ bits M) (h : 90 ≤ k (bits M))
    (l : b ∈ levels (bits M)) :
    ((miss M).filter fun x => cheap x b).card * 2^b ≤
    (RapidLocal.lost (index (bits M)) b).card*(RapidFiber.span (bits M)*(48245*M)) := by
  let n := bits M
  let Z := Icc (2^(b-1)) (2^b) ∩ RapidLocal.lost (index n) b
  apply le_trans _ (Nat.mul_le_mul_right _ (show Z.card ≤
    (RapidLocal.lost (index n) b).card from card_le_card inter_subset_right))
  apply localRow p a l (show Z ⊆ Icc (2^(b-1)) (2^b) from inter_subset_left)
  intro x u
  obtain ⟨m,c⟩ := mem_filter.mp u
  obtain ⟨g,f⟩ := mem_filter.mp m
  obtain ⟨q,e⟩ := mem_sdiff.mp g
  obtain ⟨t,_,land,y,w⟩ := track p a l q e c
  refine mem_biUnion.mpr ⟨run x t,mem_inter.mpr ⟨y,?_⟩,w⟩
  by_contra j
  apply f (certify p a h l q e c ?_)
  intro i v
  have o : i=t := by
    rcases lt_trichotomy i t with r|r|r
    · exact ((land.2.2 i r).not_ge v.2.1).elim
    · exact r
    · exact ((v.2.2 t r).not_ge land.2.1).elim
  rwa [o]

theorem budget (p : 0<M) (a : 2^60 ≤ bits M) (h : 90 ≤ k (bits M)) :
    (miss M).card*2^k (bits M) ≤ 96490*pay (k (bits M))*M := by
  let n := bits M
  have line (b : ℕ) (l : b ∈ levels n) :
      ((miss M).filter fun x => cheap x b).card * 2^k n ≤ pay (k n)*(48245*M) := by
    let u := k n
    let F := (miss M).filter fun x => cheap x b
    let S := RapidLocal.lost (index n) b
    have w : F.card*2^b*2^(18*u) ≤ (weight u*2^b)*(3*factor u*2^(17*u)*(48245*M)) := by
      apply (Nat.mul_le_mul_right _ (row p a h l)).trans
      rw [mul_right_comm S.card]
      exact Nat.mul_le_mul (money h l) (Nat.mul_le_mul_right _ (clocks n))
    rw [show 18*u=17*u+u by omega,pow_add] at w
    apply Nat.le_of_mul_le_mul_right _ (show 0<2^b*2^(17*u) by positivity)
    change F.card*2^u*_ ≤ pay u*(48245*M)*_
    unfold pay
    linarith only [w]
  have sub : miss M ⊆ Ico M (2*M) \ PortResidualMask.blocked (bits M) := filter_subset ..
  have f := Nat.mul_le_mul_right (2^k n) (localCover p a sub)
  rw [mul_assoc 2,sum_mul] at f
  have d := f.trans (Nat.mul_le_mul_left 2 (sum_le_sum line))
  rw [sum_const,smul_eq_mul] at d
  have z : 0<(levels n).card :=
    card_pos.mpr ⟨RapidCut.bottom n,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  apply Nat.le_of_mul_le_mul_right _ z
  unfold n at *
  linarith only [d]

theorem bound (p : 0<M) (a : 2^60 ≤ bits M) (h : 90 ≤ k (bits M)) :
    ((except M).card:ℝ)/M ≤ 4/((bits M:ℝ)+1)^4+loss (k (bits M)) := by
  have u : ((miss M).card:ℝ) ≤ loss (k (bits M))*M := by
    unfold loss
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) _)]
    exact_mod_cast budget p a h
  rw [div_le_iff₀ (Nat.cast_pos.mpr p),add_mul]
  exact (show ((except M).card:ℝ) ≤ (PortResidualMask.blocked (bits M)).card+
    ((miss M).card:ℝ) by exact_mod_cast card_union_le _ _).trans
      (add_le_add (RapidEstimate.exception p) u)

theorem negligible : Tendsto (fun M => ((except M).card:ℝ)/M) atTop (𝓝 0) := by
  have h : Tendsto (fun M => ((bits M:ℝ)+1)^4) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun M => (bits M:ℝ)) _ (tendsto_natCast_atTop_atTop.comp RapidLimit.large)
    intro M
    have u := Nat.cast_nonneg (α:=ℝ) (bits M)
    exact (show (bits M:ℝ) ≤ (bits M:ℝ)+1 by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  have g : Tendsto (fun M => (4:ℝ)/((bits M:ℝ)+1)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have f := g.add (RapidLimit.decay.comp RapidLimit.huge)
  rw [add_zero] at f
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds f
  · exact Eventually.of_forall fun M => by positivity
  filter_upwards [eventually_gt_atTop 0,RapidLimit.large.eventually (eventually_ge_atTop (2^60)),
    RapidLimit.huge.eventually (eventually_ge_atTop 90)] with M p a h
  exact bound p a h

#print axioms negligible
end
end LoadMask
