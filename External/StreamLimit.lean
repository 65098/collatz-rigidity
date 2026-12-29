import StreamTransfer
namespace StreamLimit
open Finset Classical StreamTransfer StreamCost StreamRare SyracuseSmooth Filter Topology
noncomputable section

def moment (i : ℕ) := (i:ℝ)*price i
def fare (m : ℕ) := 1000000 * ∑' i : ℕ, moment (i+m)
def factor (m : ℕ) : ℝ := 1000000*m*3^m

theorem paidMoment : Summable moment := by
  have a := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 5)).mul_left (256*C)
  have b := (summable_pow_mul_geometric_of_norm_lt_one 1
    (by norm_num : ‖(3/16:ℝ)‖ < 1)).mul_left 432
  apply (a.add b).congr
  intro i
  unfold moment price err
  simp only [pow_one]
  by_cases h : i=0
  · subst i;norm_num
  field_simp

theorem decay : Tendsto fare atTop (𝓝 0) := by
  simpa only [mul_zero] using (tendsto_sum_nat_add moment).const_mul (1000000:ℝ)

theorem tailBound (m : ℕ) : (m:ℝ)*tail m ≤ ∑' i : ℕ, moment (i+m) := by
  rw [tail,←tsum_mul_left]
  apply Summable.tsum_le_tsum _ (((summable_nat_add_iff m).mpr paid).mul_left _)
    ((summable_nat_add_iff m).mpr paidMoment)
  intro i
  exact mul_le_mul_of_nonneg_right (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) i] :
    (m:ℝ)≤↑(i+m)) (by unfold price err C;positivity)

theorem bound {m : ℕ} (p : 1≤m) :
    3*(error m + 16000*m*(8*err m + tail m)) ≤ fare m := by
  have a := (((summable_nat_add_iff m).mpr paidMoment).le_tsum 0
    (fun _ _ => by unfold moment price err C; positivity))
  rw [zero_add,moment,price] at a
  have z : (1:ℝ) ≤ m := by exact_mod_cast p
  have x : 0 ≤ err m := by unfold err C;positivity
  have y : 0 ≤ (3/16:ℝ)^m := by positivity
  have c : (4:ℝ)/16^m ≤ 4*(3/16:ℝ)^m := by
    rw [div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤3) (n:=m)]) (by positivity)
  unfold fare error costAll loss
  linarith only [a,tailBound m,c,mul_le_mul_of_nonneg_right z x,mul_le_mul_of_nonneg_right z y,x,y]
#print axioms bound
end
end StreamLimit
