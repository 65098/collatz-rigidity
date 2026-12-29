import UnitBudgetWords
import UnitWordMix
import UnitTailCube

/-! Fixed exponent cutoffs cannot retain a uniform positive floor on the units. -/
namespace CapMean
open Finset UnitWord UnitTail UnitBudgetWords StreamEdge Filter Topology
noncomputable section

def value (n V : ℕ) := op (cube n V) (rho 0)

theorem average (n V : ℕ) : mean n (value n V) = (1-(1/2:ℝ)^V)^n := by
  have u := sum_mean (cube_words n V) (rho_period 0)
  rw [zero_add,rho_mean,one_mul,cube_mass] at u
  exact u

theorem period (n V : ℕ) : Function.Periodic (value n V) (3^n) := by
  have u := sum_period (cube_words n V) (rho_period 0)
  rw [zero_add] at u
  exact u

theorem nonneg (n V y : ℕ) : 0 ≤ value n V y := by
  apply sum_nonneg
  intro w _
  rw [kernel]
  split
  · exact mul_nonneg (factor_pos ..).le (StreamEdge.pos ..)
  exact le_rfl

theorem triples {f : ℕ → ℝ} {C : ℝ} (m : ℕ) (p : 0<m)
    (a : ∀ y, 0 ≤ f y) (b : ∀ y < 3*m, ¬ 3 ∣ y → C < f y) :
    2*(m:ℝ)*C < ∑ y ∈ range (3*m), f y := by
  induction m with
  | zero => omega
  | succ m ih =>
    have l : 2*(m:ℝ)*C ≤ ∑ y ∈ range (3*m), f y := by
      by_cases u : 0<m
      · exact (ih u (fun y z => b y (by omega))).le
      simp [show m=0 by omega]
    rw [Nat.mul_succ,sum_range_add]
    simp only [sum_range_succ,sum_range_zero,Nat.cast_succ,Nat.add_zero]
    linarith only [a (3*m),l,b (3*m+1) (by omega) (by omega),b (3*m+2) (by omega) (by omega)]

theorem small {n : ℕ} (p : 0<n) (V : ℕ) :
    ∃ y : ℕ, 0<y ∧ y%2=1 ∧ ¬ 3 ∣ y ∧ y < 2*3^n ∧
      value n V y ≤ (3/2:ℝ)*(1-(1/2:ℝ)^V)^n := by
  by_contra! bad
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have u := average (k+1) V
  rw [mean,div_eq_iff (by positivity),pow_succ' 3 k,pow_succ' (3:ℝ) k] at u
  have r := triples (f:=value (k+1) V) (C:=(3/2:ℝ)*(1-(1/2:ℝ)^V)^(k+1))
    (3^k) (by positivity) (nonneg _ _) (by
      intro y l a
      have t : 3^(k+1)%2=1 := by rw [Nat.pow_mod];simp
      rw [pow_succ'] at t
      by_cases o : y%2=1
      · exact bad y (by omega) o a (by rw [pow_succ'];omega)
      rw [←period (k+1) V y]
      apply bad
      all_goals rw [pow_succ'];omega)
  rw [u,Nat.cast_pow,Nat.cast_ofNat] at r
  linarith only [r]

theorem no_floor (V : ℕ) {c : ℝ} (p : 0<c) :
    ∀ᶠ n : ℕ in atTop, ∃ y : ℕ, 0<y ∧ y%2=1 ∧ ¬ 3 ∣ y ∧ y < 2*3^n ∧
      value n V y < c := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1) (n:=V)))
    (sub_lt_self _ (by positivity))
  have q := t.const_mul (3/2:ℝ)
  rw [mul_zero] at q
  filter_upwards [eventually_gt_atTop 0,q.eventually (gt_mem_nhds p)] with n hn hc
  obtain ⟨y,a,b,d,l,u⟩ := small hn V
  exact ⟨y,a,b,d,l,u.trans_lt hc⟩

#print axioms no_floor
#print axioms average
#print axioms small
end
end CapMean
