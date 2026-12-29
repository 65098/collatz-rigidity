import ActivePower
import ActiveSharpTail
namespace ActiveWalk.Sharp
open PrimitiveRoots
noncomputable section
def mark (a j : ℕ) := (2^(a*j):ℕ)^2
def cutoff (b j : ℕ) := 2^(2*b*(j+1))
theorem grow {a b : ℕ} (l : 4*b<a) (j : ℕ) :
    width (cutoff b j)^2*2^j ≤ 4*2^(4*b)*(2:ℝ)^(a*j) := by
  have u : 1≤(2:ℝ)^(2*b*(j+1)) := one_le_pow₀ (by norm_num)
  have h : width (cutoff b j)≤2*2^(2*b*(j+1)) := by
    unfold width cutoff;push_cast;linarith
  have w := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold width;positivity) h 2) (by positivity : 0≤(2:ℝ)^j)
  apply le_trans w
  rw [mul_pow,← pow_mul,show (2:ℝ)^2=4 by norm_num, mul_assoc 4, ← pow_add,mul_assoc 4,← pow_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith [Nat.mul_le_mul_right j (show 4*b+1≤a by omega)]
def constant (D : Budget) (b : ℕ) := scale D * (4*2^(4*b))
theorem between (D : Budget) {a b : ℕ} (l : 4*b<a)
    (R : ℕ → ℕ) (r : ∀ j n, mark a j≤n → n<mark a (j+1) → R n≤cutoff b j)
    (j : ℕ) :
    (∑ i ∈ Finset.range (mark a (j+1)-mark a j),
      rate (R (mark a j+i)) (mark a j+i)) ≤ constant D b*(1/2:ℝ)^j := by
  have h := tail D (cutoff b j) (2^(a*j)) (mark a (j+1)-mark a j) (Nat.two_pow_pos _)
  have q := mul_le_mul_of_nonneg_left (grow l j) (scalePos D)
  apply le_trans (b:=∑ i ∈ Finset.range (mark a (j+1)-mark a j), rate (cutoff b j) (mark a j+i))
  · apply Finset.sum_le_sum
    intro i e;apply mono;apply r j _ (by omega);have := Finset.mem_range.mp e;omega
  · rw [div_pow,one_pow,← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : 0<(2:ℝ)^(a*j))
    rw [Nat.cast_pow,Nat.cast_ofNat] at h
    change (2:ℝ)^(a*j)*(∑ i ∈ Finset.range (mark a (j+1)-mark a j), rate _ (mark a j+i))≤_ at h
    unfold constant
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0≤(2:ℝ)^j),q]
theorem tower (D : Budget) {a b : ℕ} (l : 4*b<a)
    (R : ℕ → ℕ) (r : ∀ j n, mark a j≤n → n<mark a (j+1) → R n≤cutoff b j)
    (j : ℕ) :
    (∑ i ∈ Finset.range (mark a j),rate (R i) i) ≤
      rate (R 0) 0+2*constant D b*(1-(1/2:ℝ)^j) := by
  induction j with
  | zero => simp [mark]
  | succ j ih =>
    have e : mark a j≤mark a (j+1) := by
      unfold mark
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))) _
    have v := between D l R r j
    conv => lhs;arg 1;arg 1;rw [← Nat.add_sub_of_le e]
    rw [Finset.sum_range_add,pow_succ]
    linarith
theorem blocks {a b : ℕ} (l : 4*b<a)
    (R : ℕ → ℕ) (r : ∀ j n, mark a j≤n → n<mark a (j+1) → R n≤cutoff b j) :
    Summable (fun n => rate (R n) n) := by
  obtain ⟨D⟩ := existsBudget
  apply summable_of_sum_range_le (c:=rate (R 0) 0+2*constant D b) (fun n => by unfold rate;positivity)
  intro n
  have y : n≤mark a n := by
    unfold mark;rw [← pow_mul]
    apply le_trans (Nat.lt_two_pow_self : n<2^n).le
    apply Nat.pow_le_pow_right (by decide)
    have h := Nat.le_mul_of_pos_left n (by omega : 0<a);omega
  have f : 0≤constant D b := mul_nonneg (scalePos D) (by positivity)
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono y)
    (fun _ _ _ => by unfold rate;positivity))
  linarith [tower D l R r n,mul_nonneg f (by positivity : 0≤(1/2:ℝ)^n)]
theorem power {a b : ℕ} (l : 4*b<a) : Summable (fun n => rate (window a b n) n) := by
  apply blocks l
  intro j n g u
  unfold mark at u
  rw [← Nat.pow_mul] at u
  have e : n.log2≤a*(j+1)*2 := by
    have p : 0<n := lt_of_lt_of_le (by unfold mark;positivity) g
    by_contra! neq
    exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_right (by decide : 0<2) neq.le)
      (Nat.log2_self_le p.ne'))) u
  unfold window cutoff
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.div_le_of_le_mul
  convert Nat.mul_le_mul_left b e using 1; ring

theorem shiftedPower {a b : ℕ} (l : 4*b<a) :
    Summable (fun m : ℕ => (tally (AdjacentSmall.active (window a b (m+1)) (m+1)) (2^(m+1)) : ℝ)/2^(m+1)) :=
  (summable_nat_add_iff 1).mpr (power l)
#print axioms shiftedPower
end
end ActiveWalk.Sharp

