import RapidSites
namespace RapidEstimate
open Finset Classical RapidBudget RapidFiber RapidSites TimedClock TimedMean GridVisit
noncomputable section
variable {M J b : ℕ}

def mean (M J : ℕ) := (∑ b ∈ levels (bits M), ((sites M J b).card:ℝ)/2^b) /
  (levels (bits M)).card
def residual (M J : ℕ) := (span (bits M):ℝ) * mean M J

theorem rowReal (p : 0<M) (a : 2^60 ≤ bits M) (l : b ∈ levels (bits M)) (J : ℕ) :
    ((slice M J b).card:ℝ) ≤
      (span (bits M)*(48245*(M:ℝ)))*((sites M J b).card/2^b) := by
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (span (bits M)*(48245*(M:ℝ)))]
  exact_mod_cast row p a l J

theorem keptReal (p : 0<M) (a : 2^60 ≤ bits M) (J : ℕ) :
    ((kept M J).card:ℝ) ≤ 96490*residual M J*M := by
  have s : 0<(levels (bits M)).card := card_pos.mpr
    ⟨RapidCut.bottom (bits M),mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have t : ((kept M J).card:ℝ)*(levels (bits M)).card ≤
      2*∑ b ∈ levels (bits M), ((slice M J b).card:ℝ) := by exact_mod_cast cover p a J
  have f := t.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun b h => rowReal p a h J)
    (by norm_num))
  rw [←mul_sum] at f
  unfold residual mean
  rw [←mul_div_assoc,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact f.trans (by apply le_of_eq;ring)

theorem exception (p : 0<M) :
    ((PortResidualMask.blocked (bits M)).card:ℝ) ≤ 4/((bits M:ℝ)+1)^4*M := by
  have w := (PortResidualMask.cost (bits M)).trans (size p).2
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast w

theorem bound (p : 0<M) (a : 2^60 ≤ bits M) (J : ℕ) :
    ((late M J).card:ℝ)/M ≤ 4/((bits M:ℝ)+1)^4+96490*residual M J := by
  have s : late M J ⊆ PortResidualMask.blocked (bits M) ∪ kept M J := by
    intro x h
    by_cases g : x ∈ PortResidualMask.blocked (bits M)
    · exact mem_union_left _ g
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,g⟩)
  have f := (card_le_card s).trans (card_union_le ..)
  rw [div_le_iff₀ (by positivity),add_mul]
  exact (show ((late M J).card:ℝ) ≤ (PortResidualMask.blocked (bits M)).card+
    ((kept M J).card:ℝ) by exact_mod_cast f).trans (add_le_add (exception p) (keptReal p a J))

theorem count (M J : ℕ) :
    (late M J).card = M-mass (limit M+J) M := by
  let S := Ico M (2*M)
  have h : (S.filter (visits 32 (limit M+J))).card = mass (limit M+J) M := by
    have g : (S.filter (visits 32 (limit M+J))).card =
        ∑ i ∈ S, if visits 32 (limit M+J) i then (1:ℕ) else 0 := by simp
    rw [g]
    unfold S
    rw [sum_Ico_eq_sum_range,show 2*M-M=M by omega]
    rfl
  have e := card_filter_add_card_filter_not (s:=S) (visits 32 (limit M+J))
  rw [h,show S.card=M by unfold S;rw [Nat.card_Ico];omega] at e
  change (S.filter fun i => ¬visits 32 (limit M+J) i).card = _
  omega

theorem original (r N : ℕ) (p : 0<N*GridAverage.W r)
    (a : 2^60 ≤ bits (N*GridAverage.W r)) :
    let M := N*GridAverage.W r
    (TimedCriterion.late r N:ℝ)/M ≤ 4/((bits M:ℝ)+1)^4+96490*residual M 0 := by
  have h := bound p a 0
  rw [count,add_zero] at h
  exact h
#print axioms original
end
end RapidEstimate
