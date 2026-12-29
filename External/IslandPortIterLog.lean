-- Lean 4.30.0-rc2. Arbitrarily many log iterations.
import IslandPortQuarterLog
namespace IslandPortIterLog
open ActiveWalk Filter Classical
open IslandPortQuarterLog (cap)
noncomputable section
def Valid (A : ℕ → ℕ) := (∀ m, 0<A m) ∧ Summable (fun m => 1/(A m:ℝ))
def lift (A : ℕ → ℕ) (m : ℕ) := 2^m.log2 * A m.log2

theorem step {A : ℕ → ℕ} (a : Valid A) : Valid (lift A) := by
  refine ⟨fun m => Nat.mul_pos (Nat.two_pow_pos _) (a.1 _),?_⟩
  let f := fun j => 1/(lift A j:ℝ)
  have eq (m : ℕ) : ∑ j∈Finset.Ico (2^m) (2^(m+1)), f j = 1/(A m:ℝ) := by
    have e : ∀ j∈Finset.Ico (2^m) (2^(m+1)), f j = 1/((2:ℝ)^m*A m) := by
      intro j v
      obtain ⟨l,u⟩ := Finset.mem_Ico.mp v
      have z := (Nat.log2_eq_iff ((Nat.two_pow_pos m).trans_le l).ne').mpr ⟨l,u⟩
      simp [f,lift,z]
    rw [Finset.sum_congr rfl e,Finset.sum_const,Nat.card_Ico,pow_succ' 2 m,
      show 2*2^m-2^m=2^m by omega,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have b (k : ℕ) : ∑ j∈Finset.range (2^k), f j =
      f 0 + ∑ m∈Finset.range k, 1/(A m:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,← add_assoc,← ih,← eq k,
        Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))]
      ring
  apply summable_of_sum_range_le (c:=f 0 + ∑' m, 1/(A m:ℝ)) (fun _ => by positivity)
  intro j
  apply le_trans _ ((b j).le.trans (add_le_add le_rfl (a.2.sum_le_tsum _ (fun i _ => by positivity))))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.lt_two_pow_self (n:=j)).le)
    (fun _ _ _ => by positivity)

def price : ℕ → ℕ → ℕ
  | 0 => fun m => (m+1)^2
  | r+1 => lift (price r)
theorem valid (r : ℕ) : Valid (price r) := by
  induction r with
  | zero =>
    refine ⟨fun m => by unfold price;positivity,?_⟩
    have z := IslandPortGrove.rents
    unfold IslandPortGrove.rent at z
    simpa [price] using z
  | succ r ih => exact step ih

variable (A : ℕ → ℕ)
def clock (m : ℕ) := (2^(m+1))^2 * A m
def delay (k : ℕ) := (clock A (k+1).log2)^2
def cost (m n : ℕ) : ℝ := if (clock A m)^2≤n then rate (IslandPortQuarterLog.cap m) n else 0

theorem block (a0 : Valid A) (D : Budget) (m N : ℕ) :
    ∑ n∈Finset.range N, cost A m n ≤ Sharp.scale D*(1/(A m:ℝ)) := by
  have p : 1≤clock A m := by change 0<clock A m;unfold clock;have := a0.1 m;positivity
  have l := Sharp.tail D (IslandPortQuarterLog.cap m) (clock A m) N p
  have r : ∑ n∈Finset.range N, cost A m n ≤
      ∑ n∈Finset.range N, rate (IslandPortQuarterLog.cap m) (clock A m^2+n) := by
    let R := (Finset.range N).filter fun n => clock A m^2≤n
    let f := fun n => n-clock A m^2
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
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<clock A m by exact_mod_cast p)
  apply l.trans
  have a : IslandPortQuarterLog.cap m+1=2^(m+1) := Nat.sub_add_cancel (Nat.two_pow_pos _)
  have e : width (IslandPortQuarterLog.cap m)=(2:ℝ)^(m+1) := by unfold width;exact_mod_cast a
  rw [e]
  unfold clock
  have := a0.1 m
  push_cast
  exact le_of_eq (by field_simp)

theorem paid (a0 : Valid A) {K : ℕ → ℕ} (t : ∀ᶠ n in atTop, delay A (K n)≤n) :
    Summable (fun n => rate (K n) n) := by
  obtain ⟨D⟩ := existsBudget
  let F (n : ℕ) := ∑ m∈Finset.range (n+1), cost A m n
  have pos (m n) : 0≤cost A m n := by unfold cost rate;split <;> positivity
  have s : Summable F := by
    apply summable_of_sum_range_le (c:=Sharp.scale D*(∑' m,(1/(A m:ℝ))))
      (fun n => Finset.sum_nonneg fun _ _ => pos _ _)
    intro N
    apply le_trans (b:=∑ n∈Finset.range N, ∑ m∈Finset.range N, cost A m n)
    · exact Finset.sum_le_sum fun n e => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Finset.mem_range.mp e)) (fun _ _ _ => pos _ _)
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (fun m _ => block A a0 D m N)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (a0.2.sum_le_tsum _ (fun m _ => by  positivity))
      (Sharp.scalePos D)
  apply Summable.of_norm_bounded_eventually s
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [t] with n a
  let m := (K n+1).log2
  have v : K n+1<2^(m+1) := Nat.lt_log2_self

  have w : clock A m ^ 2≤n := a
  have l : m≤n := by
    have t : 2^(m+1)≤clock A m := (Nat.le_self_pow (by decide : 2≠0) _).trans
      (Nat.le_mul_of_pos_right _ (a0.1 m))
    exact (Nat.lt_two_pow_self (n:=m)).le.trans ((Nat.pow_le_pow_right
      (by decide : 0<2) (Nat.le_succ _)).trans (t.trans ((Nat.le_self_pow (by decide : 2≠0) _).trans w)))
  rw [Real.norm_of_nonneg (by unfold rate;positivity)]
  apply le_trans _ (Finset.single_le_sum (f:=fun i => cost A i n) (fun i _ => pos i n)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le l)))
  change rate (K n) n ≤ cost A m n
  rw [cost,if_pos w]
  exact ActiveWalk.mono (by unfold IslandPortQuarterLog.cap;omega) n
#print axioms paid
end
end IslandPortIterLog
