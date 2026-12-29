import SyracuseOccupation
namespace SyracuseSmooth
open Finset Classical Erdos1135.Tao Erdos1135.ND.PositiveDensity SyracuseBalance
noncomputable section
variable {b s m : ℕ} {S : Finset ℕ}
def C : ℝ := explicitSyracuseMixingCoefficient
def err (m : ℕ) := C/(m:ℝ)^6

theorem one (s : ℕ) (y : Z s) : P s y ≤ 1 := by
  unfold P syracPMFMassVector
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).mpr
    (PMF.coe_le_one _ _) |>.trans (by simp)

theorem repeatBound (w : 3^s ≤ 2^b) (u : ∀ z ∈ S, z ≤ 2^b)
    (f : Z s → ℝ) (p : ∀ z, 0 ≤ f z) :
    (3:ℝ)^s * ∑ z ∈ S, f z ≤ 2*2^b*∑ z : Z s, f z := by
  rw [←sum_fiberwise_of_maps_to (g:=fun i : ℕ => (i:Z s)) (t:=univ)
    (fun _ _ => mem_univ _),mul_sum,mul_sum]
  apply sum_le_sum
  intro z _
  let V := S.filter fun i : ℕ => (i:Z s)=z
  have l : V.card ≤ 2^b/3^s+1 := by
    apply le_trans _ (card_range _).le
    apply card_le_card_of_injOn (fun i => i/3^s)
    · intro i a
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (u _ (mem_filter.mp a).1)))
    intro i a j q e
    change i/3^s = j/3^s at e
    have g : i%3^s=j%3^s := (ZMod.natCast_eq_natCast_iff i j (3^s)).mp
      ((mem_filter.mp a).2.trans (mem_filter.mp q).2.symm)
    have c := Nat.mod_add_div i (3^s)
    rw [g,e,Nat.mod_add_div] at c
    exact c.symm
  have e : ∑ i ∈ V, f i = (V.card:ℝ)*f z := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun i a => by rw [(mem_filter.mp a).2]
  rw [e,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (p z)
  have h : 3^s*V.card ≤ 2*2^b := by
    apply (Nat.mul_le_mul_left (3^s) l).trans
    rw [mul_add,mul_one]
    have := Nat.mod_add_div (2^b) (3^s)
    omega
  exact_mod_cast h

theorem smooth (w : 3^s ≤ 2^b) (u : ∀ z ∈ S, z ≤ 2^b) (g : 1 ≤ m) :
    ∑ z ∈ S, (3:ℝ)^s * P s z ≤ (3:ℝ)^m*S.card + 2*2^b*err m := by
  have ep : 0 ≤ err m := by unfold err C; positivity
  by_cases a : m ≤ s
  · let U := taoZModPowUniformLift a (syracPMFMassVector m)
    let f := fun z : Z s => |P s z - U z|
    have e : ∑ z : Z s, f z ≤ err m := by
      have y := explicitSyracuseMixing_six s m g a
      rw [syracFineScaleOscillation_eq_sum_abs_sub_uniformLift a] at y
      exact y
    have j := (repeatBound w u f (fun _ => abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left e (by positivity))
    apply le_trans _ (add_le_add_right j _)
    rw [mul_comm ((3:ℝ)^m),←nsmul_eq_mul,←sum_const,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro z _
    have d : (3:ℝ)^s*U z ≤ (3:ℝ)^m := by
      unfold U taoZModPowUniformLift zmodPowFiberAverageScale
      push_cast
      rw [←mul_assoc,mul_div_cancel₀ _ (by positivity : (3:ℝ)^s ≠ 0)]
      exact (mul_le_mul_of_nonneg_left (one m _) (by positivity : 0 ≤ (3:ℝ)^m)).trans (mul_one _).le
    have l : P s z - U z ≤ f z := le_abs_self _
    linarith only [d,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (3:ℝ)^s)]
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [mul_comm,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z _
  apply (mul_le_mul_of_nonneg_left (one s _) (by positivity : 0 ≤ (3:ℝ)^s)).trans
  rw [mul_one]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
#print axioms smooth
end
end SyracuseSmooth
