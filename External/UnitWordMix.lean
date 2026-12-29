import UnitWordEstimate
import PeriodResidue

/-! Exact averaging over one whole ternary period. -/
namespace UnitWord
open Finset Classical SyracuseBalance StreamEdge SyracuseSmooth
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
noncomputable section

theorem rho_period (q : ℕ) : Function.Periodic (rho q) (3^q) := by
  intro y
  unfold rho
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

theorem rho_period_of_le {m q : ℕ} (a : m ≤ q) : Function.Periodic (rho m) (3^q) := by
  have r := (rho_period m).nat_mul (3^(q-m))
  rw [Nat.cast_id,←pow_add,Nat.sub_add_cancel a] at r
  exact r

theorem rho_mean (q : ℕ) : mean q (rho q) = 1 := by
  unfold mean
  rw [←sum_zmod]
  simp only [rho, ZMod.natCast_zmod_val,←mul_sum,PeriodResidue.probability,
    mul_one,div_self (by positivity : (3:ℝ)^q≠0)]

theorem mean_diff {m q : ℕ} (p : 1 ≤ m) (a : m ≤ q) :
    mean q (fun x => |rho q x - rho m x|) ≤ err m := by
  let U := taoZModPowUniformLift a (syracPMFMassVector m)
  have e : ∑ z : Z q, |P q z - U z| ≤ err m := by
    have y := explicitSyracuseMixing_six q m p a
    rw [syracFineScaleOscillation_eq_sum_abs_sub_uniformLift a] at y
    exact y
  have d (x : ℕ) : (3:ℝ)^q*U x = rho m x := by
    unfold U taoZModPowUniformLift zmodPowFiberAverageScale
    rw [taoZModThreeProjection_natCast]
    push_cast
    rw [←mul_assoc,mul_div_cancel₀ _ (by positivity : (3:ℝ)^q ≠ 0)]
    rfl
  unfold mean
  rw [←sum_zmod, div_le_iff₀ (by positivity), mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  rw [←d, rho, ZMod.natCast_zmod_val, ←mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 3^q)]

#print axioms mean_diff

theorem mix {B i m q : ℕ} {A : Finset (List ℕ)}
    (h : ∀ w ∈ A, w.length=i ∧ 10*w.sum ≤ 21*i+10*B ∧ slow B w)
    (r : 8*q ≤ i) (p : 1 ≤ m) (a : m ≤ q) (y : ℕ) :
    |(∑ w ∈ A, kernel w (rho q) y) - ∑ w ∈ A, kernel w (rho m) y| ≤
      fee B i * err m := by
  have g : Function.Periodic (fun x => |rho q x - rho m x|) (3^q) := by
    intro x
    dsimp only
    rw [rho_period q x,rho_period_of_le a x]
  have v := estimate h r g (fun _ => abs_nonneg _) y
  apply le_trans _ (v.trans (mul_le_mul_of_nonneg_left (mean_diff p a) (fee_pos B i).le))
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro w _
  unfold kernel
  split
  · rw [←mul_sub,abs_mul,abs_of_pos (factor_pos _ _)]
  simp

#print axioms rho_period
#print axioms rho_mean
#print axioms mix
end
end UnitWord
