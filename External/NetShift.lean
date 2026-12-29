import NetPeriod
namespace NetShift
open Finset Classical CrossScale NetPeriod TimedShift
noncomputable section
variable {P : ℕ → Prop} {n x t A B : ℕ}
def g (P : ℕ → Prop) (x : ℕ) : ℝ := if P x then 1/(x:ℝ) else 0

theorem weight (p : 0<n) (a : n ≤ x) : |g P x| ≤ 1/(n:ℝ) := by
  have l : (n:ℝ) ≤ x := by exact_mod_cast a
  unfold g
  split
  · rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) l
  rw [abs_zero];positivity

theorem stable (h : ∀ x, P (T x) ↔ P x) (x t : ℕ) : P (run x t) ↔ P x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,h,ih]

theorem changeBound (h : ∀ x, P (T x) ↔ P x) (p : 0<n) (l : n≤x) (t : ℕ) :
    |g P x - g P (x+1)| ≤ 1/(x:ℝ)-1/↑(x+1:ℕ)+2*(different t x (x+1):ℝ)/n := by
  have r : 0 < (x:ℝ) := by exact_mod_cast p.trans_le l
  have v : 1/↑(x+1:ℕ) ≤ 1/(x:ℝ) := one_div_le_one_div_of_le r (by push_cast;linarith)
  unfold different
  split
  next e =>
    have f : P x ↔ P (x+1) := by rw [←stable h x t,e,stable h]
    simp only [g,f,Nat.cast_zero,mul_zero,zero_div,add_zero]
    split
    · exact (abs_of_nonneg (sub_nonneg.mpr v)).le
    simpa using sub_nonneg.mpr v
  apply (abs_sub _ _).trans
  rw [Nat.cast_one,mul_one]
  linarith only [v,weight (P:=P) p l,weight (P:=P) p (show n≤x+1 by omega),
    show (2:ℝ)/n = 1/n+1/n by ring]

theorem mismatch (u : 2^t ≤ n) (b : B ≤ 6*n) :
    ∑ x ∈ Ico A B, (different t x (x+1):ℝ) ≤ 12*n*FuseLimit.miss t (0,1) := by
  let m := 6*n/2^t+1
  have l : 6*n ≤ m*2^t := by
    unfold m;rw [Nat.succ_mul (6*n/2^t)]
    have e := Nat.mod_add_div (6*n) (2^t)
    rw [mul_comm (2^t)] at e
    have := Nat.mod_lt (6*n) (Nat.two_pow_pos t)
    omega
  have y : m*2^t ≤ 12*n := by
    unfold m;rw [Nat.succ_mul (6*n/2^t)]
    have := Nat.div_mul_le_self (6*n) (2^t)
    omega
  have s : Ico A B ⊆ range (m*2^t) :=
    fun _ a => mem_range.mpr ((mem_Ico.mp a).2.trans_le (b.trans l))
  apply (sum_le_sum_of_subset_of_nonneg s (by intros;positivity)).trans
  have z := full (D:=1) (by decide) 0 1 t m
  simp only [errors,Nat.cast_sum,one_mul,zero_add,Nat.cast_one] at z
  exact z.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast y) (FuseLimit.pos ..))

theorem variation (h : ∀ x, P (T x) ↔ P x) (u : 2^t ≤ n) (a : n ≤ A) (l : A ≤ B)
    (b : B ≤ 6*n) :
    ∑ x ∈ Ico A B, |g P x-g P (x+1)| ≤ 1/(n:ℝ) + 24*FuseLimit.miss t (0,1) := by
  have p := (Nat.two_pow_pos _).trans_le u
  apply (sum_le_sum (fun x v => changeBound h p (a.trans (mem_Ico.mp v).1) t)).trans
  rw [sum_add_distrib,←sum_div,←mul_sum]
  apply add_le_add
  · have e := sum_Ico_sub (fun x => -(1/(x:ℝ))) l
    simp only [neg_sub_neg] at e
    rw [e]
    exact (sub_le_self _ (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast a))
  rw [div_le_iff₀ (by positivity)]
  linarith only [mismatch (A:=A) u b]
#print axioms variation
end
end NetShift
