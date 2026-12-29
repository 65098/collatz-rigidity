-- Lean 4.30.0-rc2. Logarithmic loss at the quarter-power threshold.
import ActiveQuarter
import IslandPortGapScale
namespace IslandPortQuarterLog
open ActiveWalk IslandPortGrove Filter Classical
noncomputable section

def cap (m : ℕ) := 2^(m+1)-1
def root (m : ℕ) := (2^(m+1)*(m+1))^2
def delay (k : ℕ) := (2*(k+1)*((k+1).log2+1))^4
def cost (m n : ℕ) : ℝ := if (root m)^2≤n then rate (cap m) n else 0

theorem block (D : Budget) (m N : ℕ) :
    ∑ n∈Finset.range N, cost m n ≤ Sharp.scale D*rent m := by
  have p : 1≤root m := by change 0<root m;unfold root;positivity
  have l := Sharp.tail D (cap m) (root m) N p
  have r : ∑ n∈Finset.range N, cost m n ≤
      ∑ n∈Finset.range N, rate (cap m) (root m^2+n) := by
    let R := (Finset.range N).filter fun n => root m^2≤n
    let f := fun n => n-root m^2
    have a : R.image f ⊆ Finset.range N := by
      intro k b
      obtain ⟨n,t,rfl⟩ := Finset.mem_image.mp b
      exact Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt (Finset.mem_range.mp (Finset.mem_filter.mp t).1))
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg a
      (fun _ _ _ => by unfold rate;positivity))
    have z : Set.InjOn f (R : Set ℕ) := by
      intro i b j c eq
      have := (Finset.mem_filter.mp b).2
      have := (Finset.mem_filter.mp c).2
      unfold f at eq;omega
    unfold cost
    rw [← Finset.sum_filter, Finset.sum_image z]
    exact le_of_eq (Finset.sum_congr rfl fun n t => by
      unfold f;rw [Nat.add_sub_of_le (Finset.mem_filter.mp t).2])
  apply r.trans
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<root m by exact_mod_cast p)
  apply l.trans
  have a : cap m+1=2^(m+1) := Nat.sub_add_cancel (Nat.two_pow_pos _)
  have e : width (cap m)=(2:ℝ)^(m+1) := by unfold width;exact_mod_cast a
  rw [e]
  unfold root rent
  push_cast
  exact le_of_eq (by field_simp)

theorem paid {K : ℕ → ℕ} (t : ∀ᶠ n in atTop, delay (K n)≤n) :
    Summable (fun n => rate (K n) n) := by
  obtain ⟨D⟩ := existsBudget
  let F (n : ℕ) := ∑ m∈Finset.range (n+1), cost m n
  have pos (m n) : 0≤cost m n := by unfold cost rate;split <;> positivity
  have s : Summable F := by
    apply summable_of_sum_range_le (c:=Sharp.scale D*(∑' m,rent m))
      (fun n => Finset.sum_nonneg fun _ _ => pos _ _)
    intro N
    apply le_trans (b:=∑ n∈Finset.range N, ∑ m∈Finset.range N, cost m n)
    · exact Finset.sum_le_sum fun n e => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Finset.mem_range.mp e)) (fun _ _ _ => pos _ _)
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (fun m _ => block D m N)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rents.sum_le_tsum _ (fun m _ => by unfold rent; positivity))
      (Sharp.scalePos D)
  apply Summable.of_norm_bounded_eventually s
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [t] with n a
  let m := (K n+1).log2
  have u : 2^m≤K n+1 := Nat.log2_self_le (by omega)
  have v : K n+1<2^(m+1) := Nat.lt_log2_self
  have w : root m^2≤n := by
    apply le_trans _ a
    unfold root delay
    rw [← pow_mul,pow_succ' 2 m]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u)) _
  have l : m≤n := by
    have b : m+1≤2^(m+1)*(m+1) := Nat.le_mul_of_pos_left _ (by positivity)
    unfold root at w
    exact (Nat.le_succ m).trans (b.trans ((Nat.le_self_pow (by decide : 2≠0) _).trans
      ((Nat.le_self_pow (by decide : 2≠0) _).trans w)))
  rw [Real.norm_of_nonneg (by unfold rate;positivity)]
  apply le_trans _ (Finset.single_le_sum (f:=fun i => cost i n) (fun i _ => pos i n)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le l)))
  change rate (K n) n ≤ cost m n
  rw [cost,if_pos w]
  exact ActiveWalk.mono (by unfold cap;omega) n
#print axioms paid
end
end IslandPortQuarterLog
