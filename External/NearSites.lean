import NearWidth
namespace NearSites
open Finset Classical CrossScale Clock24 PooledSource StoppedVariance FloorVisits LandingBudget NearLanding NearWidth
noncomputable section
variable {n b H k R z : ℕ}

/-- Count each landing value once per level, even across different clocks. -/
def sites (n H k b : ℕ) := (Icc (2^(b-1)) (2^b)).filter fun z =>
  ∃ x ∈ origin n H, ∃ t ≤ 20*k, Landing (2^b) x z t

theorem miss (hH : 2 ≤ H) (d : 20*k ≤ 100*n) (Z : z ∈ sites n H k b) :
    ¬HeightGain.Safe H z := by
  obtain ⟨_,x,X,t,w,L⟩ := mem_filter.mp Z
  intro safe
  apply (PortResidualBand.atLayer.mp (mem_filter.mp X).2.2.1).2
  have u := WordCover.frontAll hH safe (100*n-t)
  rw [←L.1,←Clock24.shifted,Nat.add_sub_of_le (by omega : t ≤ 100*n)] at u
  exact u

theorem size (p : 2 ≤ k) (d : 20*k ≤ 100*n) (B : b ∈ cuts n k)
    (l : 2^(b-1) ≤ z) : (times n H k R b z).card ≤ 10*R+50 := by
  let A := times n H k R b z
  rcases A.eq_empty_or_nonempty with e|v
  · change A.card ≤ _
    simp [e]
  let j := A.min' v
  have sub : A ⊆ Ico j (j+(10*R+50)) :=
    fun _ h => mem_Ico.mpr ⟨min'_le A _ h,NearWidth.near p d B l h (min'_mem A v)⟩
  exact (card_le_card sub).trans (by rw [Nat.card_Ico];omega)

theorem row (p : 2 ≤ k) (d : 20*k ≤ 100*n) (v : R ≤ k) (B : b ∈ cuts n k) :
    (retained n H k R b).card * 2^b ≤ (sites n H k b).card * (10*R+50) * (353*2^(100*n)) := by
  have sub : retained n H k R b ⊆ (sites n H k b).biUnion fun z =>
      (times n H k R b z).biUnion fun t => cell n H k R b z t := by
    intro x X
    obtain ⟨t,w,z,Z,C⟩ := hit p d v B X
    have o := (mem_filter.mp (mem_filter.mp X).1).1
    exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨Z,x,o,t,w,(mem_filter.mp C).2⟩,
      mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le w),x,C⟩,C⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le))
  rw [sum_mul,mul_assoc (sites n H k b).card,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z Z
  have l := (mem_Icc.mp (mem_filter.mp Z).1).1
  apply le_trans (Nat.mul_le_mul_right _ card_biUnion_le)
  apply le_trans _ (Nat.mul_le_mul_right _ (size (H:=H) p d B l))
  rw [sum_mul,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro t T
  exact width p d B l (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp T).1))

theorem cover (d : 20*k ≤ 100*n) :
    (normal n H k R).card * (cuts n k).card ≤ 2*∑ b ∈ cuts n k, (retained n H k R b).card := by
  have cnt (b : ℕ) : (retained n H k R b).card =
      ∑ x ∈ normal n H k R, if spent x (20*k) b ≤ 88 then (1:ℕ) else 0 := by simp [retained]
  simp_rw [cnt]
  rw [sum_comm,mul_sum,←smul_eq_mul (normal n H k R).card,←sum_const]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  exact LandingAverage.many x (20*k) (K:=88) (B:=cuts n k) (by decide)
    (by unfold cuts;rw [Nat.card_Icc];omega)

def mean (n H k : ℕ) : ℝ :=
  (∑ b ∈ cuts n k, ((sites n H k b).card:ℝ) / 2^b) / (cuts n k).card

theorem control (p : 2 ≤ k) (d : 20*k ≤ 100*n) (v : R ≤ k) :
    ((normal n H k R).card:ℝ) / 2^(100*n) ≤ 706 * (10*(R:ℝ)+50)*mean n H k := by
  have j : 0 < (cuts n k).card := by unfold cuts;rw [Nat.card_Icc];omega
  have one (b) (u : b ∈ cuts n k) :
      ((retained n H k R b).card:ℝ) ≤ ((10*(R:ℝ)+50)*(353*2^(100*n))) *
        (((sites n H k b).card:ℝ)/2^b) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^b)).mpr
    rw [mul_comm _ ((sites n H k b).card:ℝ),←mul_assoc]
    exact_mod_cast (row p d v u)
  have r : ((normal n H k R).card:ℝ) * (cuts n k).card ≤
      2*∑ b ∈ cuts n k, ((retained n H k R b).card:ℝ) := by exact_mod_cast cover d
  have t := r.trans (mul_le_mul_of_nonneg_left (sum_le_sum one) (by norm_num))
  rw [←mul_sum] at t
  unfold mean
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [t]
#print axioms control
end
end NearSites
