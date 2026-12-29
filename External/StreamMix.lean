import StreamEdge
namespace StreamMix
open Finset Classical CrossScale StreamEdge SyracuseBalance SyracuseSmooth
open Erdos1135.Tao Erdos1135.ND.PositiveDensity
noncomputable section
variable {b k s x : ℕ} {S : Finset ℕ}

theorem compare (w : 3^s ≤ 2^b) (u : ∀ x ∈ S, x ≤ 2^b) (p : 1 ≤ k) (a : k ≤ s) :
    ∑ x ∈ S, |rho s x-rho k x| ≤ 2*2^b*err k := by
  let U := taoZModPowUniformLift a (syracPMFMassVector k)
  let f := fun z : Z s => |P s z - U z|
  have e : ∑ z : Z s, f z ≤ err k := by
    have y := explicitSyracuseMixing_six s k p a
    rw [syracFineScaleOscillation_eq_sum_abs_sub_uniformLift a] at y
    exact y
  have c := (repeatBound w u f (fun _ => abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left e (by positivity))
  rw [mul_sum] at c
  apply le_trans _ c
  apply sum_le_sum
  intro x _
  have d : (3:ℝ)^s*U x = rho k x := by
    unfold U taoZModPowUniformLift zmodPowFiberAverageScale
    rw [taoZModThreeProjection_natCast]
    push_cast
    rw [←mul_assoc,mul_div_cancel₀ _ (by positivity : (3:ℝ)^s ≠ 0)]
    rfl
  unfold f
  rw [←abs_of_nonneg (show 0 ≤ (3:ℝ)^s by positivity),←abs_mul,mul_sub,d]
  exact le_rfl

theorem bounds (p : 0<x) (l : band x=k) :
    2^(4*k) ≤ x ∧ x < 2^(4*k+4) := by
  unfold band at l
  exact ⟨(Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.log2_self_le p.ne'),
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem address (p : 0<x) (l : band x=k) : index x ∈ Icc k (k+3) := by
  have h : x ≤ 2*T x ∧ T x ≤ 2*x := by unfold T;split <;> omega
  have v : 0<T x := by omega
  have f {i j : ℕ} (g : 0 < i) (a : i ≤ 2*j) : i.log2 ≤ j.log2+1 := by
    have m : 2^i.log2 < 2^(j.log2+1+1) := by
      rw [pow_succ' 2 (j.log2+1)]
      exact (Nat.log2_self_le g.ne').trans_lt (a.trans_lt
        (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)))
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp m
    omega
  have a := f p h.1
  have d := f v h.2
  rw [mem_Icc]
  unfold index depth band
  unfold band at l
  omega

theorem room (p : 1 ≤ k) (h : s ≤ k+3) : 3^s ≤ 2^(4*k+4) := by
  apply (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) s).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem variation (p : 1 ≤ k) (g : ∀ x ∈ S, 0<x ∧ band x=k)
    (i : ℕ → ℕ) (h : ∀ x ∈ S, i x ∈ Icc k (k+3)) :
    ∑ x ∈ S, |rho (i x) x-rho k x| ≤ 4*(2*2^(4*k+4)*err k) := by
  have w : ∀ x ∈ S, x ≤ 2^(4*k+4) := fun x m => (bounds (g x m).1 (g x m).2).2.le
  have r (x) (m : x ∈ S) : |rho (i x) x-rho k x| ≤ ∑ j ∈ Icc k (k+3), |rho j x-rho k x| :=
    single_le_sum (f:=fun j => |rho j x-rho k x|) (fun _ _ => abs_nonneg _) (h x m)
  apply (sum_le_sum r).trans
  rw [sum_comm]
  apply (sum_le_sum (fun j a => compare (room p (mem_Icc.mp a).2) w p (mem_Icc.mp a).1)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show k+3+1-k=4 by omega]
  norm_num
#print axioms variation
end
end StreamMix
