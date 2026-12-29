import SyracuseOccupation

/-! The omitted occupation mass satisfies a Pascal recurrence in depth and time. -/
namespace PeriodDeficit
open Finset Classical Clock24 CrossScale Erdos1135.Tao SyracuseBalance SyracusePair SyracuseOccupation
noncomputable section

def missing (T n : ℕ) := ∑ z : Z n, (2 * P n z - visits T n z)

private theorem probability (n : ℕ) : ∑ z : Z n, P n z = 1 := by
  unfold P syracPMFMassVector
  rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  have e := PMF.tsum_coe (syracPMF n)
  rw [tsum_fintype] at e
  rw [e]
  simp

private theorem diff (T n : ℕ) : missing T n = 2 - ∑ z : Z n, visits T n z := by
  unfold missing
  rw [sum_sub_distrib,← mul_sum,probability,mul_one]

theorem depth_zero (T : ℕ) : 2 * missing (T+1) 0 = missing T 0 := by
  unfold missing
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  have a : (0 : Z 0) = z := by
    exact @Subsingleton.elim (Z 0) (by unfold Z;rw [pow_zero];infer_instance) _ _
  have e : P 0 z = 1 := by simp [←a,P,syracPMFMassVector,syracPMF]
  have g : law 0 0 z = 1 := by
    unfold law
    rw [pow_zero,sum_range_one]
    simp [hit,odds,run,a]
  have h : 2*visits (T+1) 0 z = visits T 0 z + 2 := by
    unfold visits
    rw [sum_range_succ',g,mul_add,mul_sum,mul_one]
    simp_rw [base]
  linarith only [h,e]

theorem next (T n : ℕ) :
    2 * missing (T+1) (n+1) = missing T (n+1) + missing T n := by
  have m : Function.Injective (fun z : Z (n+1) => 2*z) :=
    fun x y h => (two x y).mp h
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp m)
  have a : (∑ z : Z (n+1), visits T (n+1) (2*z)) = ∑ z : Z (n+1), visits T (n+1) z :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have b : (∑ z : Z (n+1), ∑ y : Z n, if syracStep n y 1 = z then visits T n y else 0)
      = ∑ y : Z n, visits T n y := by
    rw [sum_comm]
    simp
  have c := sum_congr (s₁:=univ) rfl (fun z _ => advance T n z)
  rw [←mul_sum,sum_add_distrib,a,b] at c
  rw [diff,diff,diff]
  linarith only [c]

theorem total (T n : ℕ) :
    missing T n ≤ 2 * (2:ℝ)^n * (3/4:ℝ)^T := by
  induction T generalizing n with
  | zero =>
    have a : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    rw [diff]
    simp [visits,a]
  | succ T ih =>
    cases n with
    | zero =>
      have a : (0:ℝ) ≤ (3/4:ℝ)^T := by positivity
      rw [pow_succ]
      linarith only [depth_zero T,ih 0,a]
    | succ n =>
      have a := ih (n+1)
      rw [pow_succ] at a
      rw [pow_succ,pow_succ]
      linarith only [next T n,a,ih n]

theorem deficit (T n : ℕ) (z : SyracuseBalance.Z n) :
    2 * SyracuseBalance.P n z - SyracuseOccupation.visits T n z ≤
      2 * (2:ℝ)^n * (3/4:ℝ)^T := by
  apply le_trans _ (total T n)
  exact single_le_sum (f:=fun y => 2 * P n y - visits T n y)
    (fun y _ => sub_nonneg.mpr (bound T n y)) (mem_univ z)

#print axioms next
#print axioms total
#print axioms deficit
end
end PeriodDeficit
