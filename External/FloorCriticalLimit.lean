import FloorCriticalExit
import ShellHarmonicHeight

/-! Vanishing weighted exit mass up to the critical growth time, allowing
an excess clock q whenever 2^q is little-o of the total clock. -/
namespace FloorCriticalLimit
open Finset Filter Topology PeriodMoment EventualFloorFlow
variable {t N q : ℕ → ℕ}

theorem margin (L : ℕ)
    (g : ∀ᶠ n in atTop, (3/2:ℝ)^(t n) ≤ (N n:ℝ)*(3/2:ℝ)^(q n))
    (u : ∀ K : ℕ, ∀ᶠ n in atTop, K*2^(q n) ≤ t n) :
    ∃ R : ℕ, ∀ᶠ n in atTop, 1≤t n ∧ 2^(q n+R)*L ≤ t n+L ∧
      (3/2:ℝ)^(t n)*(2/3:ℝ)^(q n+R)*2^L < (N n:ℝ)/2 := by
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤2/3) (by norm_num)).mul_const ((2:ℝ)^L)
  rw [zero_mul] at v
  obtain ⟨R,r⟩ := (v.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).exists
  refine ⟨R,?_⟩
  filter_upwards [g,u (2^R*L),u 1] with n a b c
  have p : 0 < (N n:ℝ) :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) a) (by positivity)
  refine ⟨(Nat.two_pow_pos _).trans_le (by simpa using c),?_,?_⟩
  · rw [pow_add,mul_assoc,mul_comm]
    exact b.trans (Nat.le_add_right ..)
  calc
    _ ≤ (N n:ℝ)*(3/2:ℝ)^(q n)*(2/3:ℝ)^(q n+R)*2^L := by gcongr
    _ = (N n:ℝ)*((2/3:ℝ)^R*2^L) := by
      rw [pow_add,←mul_assoc, mul_assoc (N n:ℝ),←mul_pow]
      norm_num
      ring
    _ < _ := (mul_lt_mul_of_pos_left r p).trans_eq (by ring)

theorem limit (t N q : ℕ → ℕ) (E : ℕ → Finset ℕ)
    (a : ∀ n, ∀ y ∈ E n, exit (N n) y)
    (g : ∀ᶠ n in atTop, (3/2:ℝ)^(t n) ≤ (N n:ℝ)*(3/2:ℝ)^(q n))
    (u : ∀ K : ℕ, ∀ᶠ n in atTop, K*2^(q n) ≤ t n) :
    Tendsto (fun n => ∑ y ∈ E n, v (t n) y) atTop (𝓝 0) := by
  obtain ⟨C,_,w⟩ := FloorCriticalExit.bound
  have d := ShellHarmonicHeight.decay.const_mul C
  rw [mul_zero] at d
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨H,h,e⟩ := ((eventually_ge_atTop 64).and (d.eventually (gt_mem_nhds p))).exists
  obtain ⟨R,s⟩ := margin (H+1) g u
  filter_upwards [s] with n v₀
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sum_nonneg (fun _ _ => v_nonneg ..))]
  exact (w (by omega : 65≤H+1) v₀.1 v₀.2.1 v₀.2.2 (a n)).trans_lt e

#print axioms margin
#print axioms limit
end FloorCriticalLimit
