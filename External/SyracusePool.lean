import SyracuseSmooth
namespace SyracusePool
open Finset Classical Clock24 CrossScale NearColumns ColumnKernel SyracuseBalance
open SyracusePair SyracuseOccupation SyracuseSmooth
noncomputable section
variable {b k m : ℕ} {S : Finset ℕ}

theorem sumInc (k t v z : ℕ) :
    ∑ h ∈ Icc 0 (2*k), (inc h t v z:ℝ)/2^h ≤
    24*3^(odds v t) * hit (odds v t) z (odds v t) (run v t) /2^t := by
  let a := odds v t
  by_cases e : z % NearColumns.step t v = run v t % NearColumns.step t v
  · have r : (run v t : Z a) = (z:Z a) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (show Nat.ModEq (3^a) (run v t) z from e.symm)
    have g : hit a z a (run v t)=1 := by simp [hit,r]
    change _ ≤ 24*3^a * hit a z a (run v t) /2^t
    rw [g,mul_one]
    have y (h : ℕ) : (inc h t v z:ℝ)/2^h ≤
        if active h t v then 8*3^a/(2:ℝ)^t else 0 := by
      split
      · rename_i u
        simp only [inc,if_pos (And.intro u e),Nat.cast_one]
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
        have w : 2^t ≤ 8*3^a*2^h := by
          rw [mul_assoc,mul_comm (3^a)]
          exact u.2.le
        exact_mod_cast w
      rename_i u
      simp [inc,u]
    apply (sum_le_sum (fun h _ => y h)).trans
    rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have l : (((Icc 0 (2*k)).filter fun h => active h t v).card:ℝ) ≤ 3 := by
      exact_mod_cast ColumnMoment.tight k t v 0
    linarith only [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (3:ℝ)^a)]
  simp only [inc,e,and_false,if_false,Nat.cast_zero,zero_div,sum_const_zero]
  unfold hit
  split <;> positivity

theorem point (k z : ℕ) :
    ∑ h ∈ Icc 0 (2*k), (weight k h z:ℝ)/2^h ≤
    48 * ∑ s ∈ range (20*k+1), (3:ℝ)^s * P s z := by
  let F := fun t v s => 24*(3:ℝ)^s*hit s z (odds v t) (run v t)/2^t
  have e (t) (w : t ∈ range (20*k+1)) (v : ℕ) :
      ∑ h ∈ Icc 0 (2*k), (inc h t v z:ℝ)/2^h ≤ ∑ s ∈ range (20*k+1), F t v s := by
    apply (sumInc ..).trans
    have p : odds v t ∈ range (20*k+1) := mem_range.mpr
      ((Competition.oddsBound v t).trans_lt (mem_range.mp w))
    exact single_le_sum (f:=F t v) (fun _ _ => by unfold F hit;split <;> positivity) p
  have g : (∑ h ∈ Icc 0 (2*k), (weight k h z:ℝ)/2^h) ≤
      ∑ t ∈ range (20*k+1), ∑ v ∈ range (2^t), ∑ s ∈ range (20*k+1), F t v s := by
    unfold weight
    simp_rw [Nat.cast_sum,sum_div]
    rw [sum_comm]
    apply sum_le_sum
    intro t w
    rw [sum_comm]
    exact sum_le_sum fun v _ => e t w v
  apply g.trans
  simp_rw [show ∀ t, (∑ v ∈ range (2^t), ∑ s ∈ range (20*k+1), F t v s) =
    ∑ s ∈ range (20*k+1), ∑ v ∈ range (2^t), F t v s from fun t => sum_comm]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro s _
  have u (t : ℕ) : ∑ v ∈ range (2^t), F t v s = 24*3^s*law t s z := by
    unfold F law
    rw [←sum_div,←mul_sum,mul_div_assoc]
  simp_rw [u]
  rw [←mul_sum]
  have h := mul_le_mul_of_nonneg_left (SyracuseOccupation.bound (20*k+1) s z)
     (show 0 ≤ 24*(3:ℝ)^s by positivity)
  unfold visits at h
  linarith only [h]

theorem pool (w : 40*k ≤ b) (u : ∀ z ∈ S, z ≤ 2^b) (g : 1 ≤ m) :
    ∑ h ∈ Icc 0 (2*k), ∑ z ∈ S, (weight k h z:ℝ)/2^h ≤
      48 * (20*(k:ℝ)+1) * (3^m*S.card + 2*2^b*err m) := by
  rw [sum_comm]
  apply (sum_le_sum fun z _ => point k z).trans
  rw [←mul_sum,sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have f (s) (a : s ∈ range (20*k+1)) : 3^s ≤ 2^b := by
    have := mem_range.mp a
    apply (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) s).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (sum_le_sum fun s a => smooth (f s a) u g).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  exact le_rfl
#print axioms pool
end
end SyracusePool
