-- Lean 4.30.0-rc2. Charge actual visits by their individual inverse fees.
import ForestSandwich
namespace GuardRatioHarmonic
open GuardSourceTower GuardBloomCost StripStopping Classical
noncomputable section
variable (S : ℕ → Finset ℕ)
def tick (i x : ℕ) : ℝ := if x∈S i then 1/fee i x else 0
def elapsed (i x : ℕ) := ∑ j∈Finset.range i, tick S j (x%2^(j+1))
theorem next {i x y : ℕ} (a : y%2^(i+1)=x) :
    elapsed S (i+1) y = elapsed S i x + tick S i x := by
  unfold elapsed
  rw [Finset.sum_range_succ,a]
  congr 1
  apply Finset.sum_congr rfl
  intro j p
  rw [← a,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ (Finset.mem_range.mp p).le))]
theorem nn (i x : ℕ) : 0≤elapsed S i x := by
  apply Finset.sum_nonneg
  intro j _
  unfold tick fee
  split <;> positivity
variable (D : ActiveWalk.Budget) (R : ℝ)
def cheap (i : ℕ) := (S i).filter fun x => elapsed S i x ≤ R
def bank (i x : ℕ) := max 0 (R+1-elapsed S i x) * fund D i x
theorem one (i x : ℕ) (p : x<2^(i+1)) :
    bank S D R (i+1) x + bank S D R (i+1) (x+2^(i+1)) +
    2*(if x∈cheap S R i then (1:ℝ) else 0) ≤ 2*bank S D R i x := by
  unfold bank
  rw [next S (Nat.mod_eq_of_lt p), next S (i:=i) (x:=x) (y:=x+2^(i+1))
    (by rw [Nat.add_mod_right,Nat.mod_eq_of_lt p]),← mul_add]
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (pair D i x) (le_max_left _ _)) _).trans
  by_cases a : x∈cheap S R i
  · obtain ⟨m,b⟩ := Finset.mem_filter.mp a
    have h : 1≤fee i x := by unfold fee; simp
    have l : 0<fee i x := by linarith
    have v := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h
    have z : 1/fee i x*fund D i x ≥ 1 := by
      rw [div_mul_eq_mul_div,one_mul,ge_iff_le,le_div_iff₀ l,one_mul]
      exact enough _ _ _
    rw [if_pos a,tick,if_pos m,max_eq_right (by linarith),max_eq_right (by linarith)]
    linarith
  rw [if_neg a,mul_zero,add_zero,mul_left_comm]
  have u : 0≤tick S i x := by unfold tick fee;split <;> positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (max_le_max le_rfl
    (by linarith)) (StripStopping.pos D i x)) (by norm_num)

-- Layer summation follows StripWeighted.drop.
def stock (i : ℕ) := (∑ x∈Finset.range (2^(i+1)), bank S D R i x)/(2:ℝ)^(i+1)
theorem drop (u : Fits S) (i : ℕ) :
    stock S D R (i+1)+mass (cheap S R) i ≤ stock S D R i := by
  have h := Finset.sum_le_sum (s:=Finset.range (2^(i+1))) (fun x m =>
    one S D R i x (Finset.mem_range.mp m))
  have a : (Finset.range (2^(i+1))).filter (fun x => x∈cheap S R i) = cheap S R i := by
    ext x
    exact ⟨fun b => (Finset.mem_filter.mp b).2,fun b =>
      Finset.mem_filter.mpr ⟨u _ (Finset.mem_filter.mp b).1,b⟩⟩
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,a,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul,mul_one] at h
  unfold stock mass
  rw [pow_succ 2 (i+1),mul_two,Finset.sum_range_add,← Finset.sum_add_distrib,
    pow_succ (2:ℝ) (i+1)]
  simp_rw [Nat.add_comm (2^(i+1))]
  rw [← div_div,div_right_comm,← add_div,div_le_div_iff_of_pos_right (by positivity)]
  linarith only [h]

theorem bound (u : Fits S) (H : ℕ) : total (cheap S R) H ≤ stock S D R 0 := by
  have b : total (cheap S R) H ≤ stock S D R 0-stock S D R H := by
    unfold total
    induction H with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ];linarith only [ih,drop S D R u n]
  have l : 0≤stock S D R H := by
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun x _ => mul_nonneg (le_max_left _ _) (StripStopping.pos D H x)
  linarith

theorem paid (u : Fits S) : Summable (mass (cheap S R)) := by
  obtain ⟨d⟩ := ActiveWalk.existsBudget
  exact summable_of_sum_range_le (fun i => by unfold mass;positivity) (bound S d R u)
#print axioms next
#print axioms bound
#print axioms paid
end
end GuardRatioHarmonic
