import RimRate
namespace RimAP
open Finset Classical CrossScale NetCount ScaleCount Filter Topology
noncomputable section
variable {P : ℕ → Prop} {z q : ℕ}

def dens (P : ℕ → Prop) := 2*NetSum.net P/ScaleLog.D
def seq (P : ℕ → Prop) (q z n : ℕ) := ∑ i ∈ range n, bit P (z+q*i)

theorem costZero : Tendsto (fun n => cost n n / (n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have h := (FuseLimit.limit (0,1)).const_mul 12
  rw [mul_zero] at h
  obtain ⟨t,v⟩ := (h.eventually_lt_const p).exists
  filter_upwards [eventually_ge_atTop (2^t),eventually_ge_atTop t] with n a b
  have r := (Nat.two_pow_pos _).trans_le a
  have e : cost n n ≤ cost t n := by
    apply sum_le_sum
    intro x _
    unfold err TimedShift.different
    by_cases f : run x t=run (x+1) t
    · have g := CrossScale.nested f (n-t)
      rw [Nat.add_sub_of_le b] at g
      simp [g,f]
    split <;> simp
  have g : cost t n ≤ 12*n*FuseLimit.miss t (0,1) := by
    unfold cost err
    rw [←Nat.Ico_zero_eq_range]
    exact NetShift.mismatch a (by omega)
  have u : 0 ≤ cost n n := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  linarith only [e,g,mul_lt_mul_of_pos_right v (by positivity : (0:ℝ)<n)]

theorem adjacent (h : ∀ x, P (T x) ↔ P x) (l : z<q) (n : ℕ) :
    |seq P q z n - seq P q (z+1) n| ≤ cost (q*n) (q*n) := by
  let S := (range n).image (fun i => z+q*i)
  have u : S ⊆ range (q*n) := by
    intro x v
    obtain ⟨i,b,rfl⟩ := mem_image.mp v
    have a := Nat.mul_le_mul_left q (show i+1≤n from mem_range.mp b)
    rw [Nat.mul_succ] at a
    exact mem_range.mpr (by omega)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=err (q*n)) u (fun _ _ _ => Nat.cast_nonneg _))
  have v : Function.Injective (fun i => z+q*i) := by
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<q) (Nat.add_left_cancel e)
  unfold seq S
  rw [←sum_sub_distrib,sum_image v.injOn]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  rw [show z+1+q*i=z+q*i+1 by omega]
  exact changeBound h _ _

theorem compare (h : ∀ x, P (T x) ↔ P x) (l : z<q) (n : ℕ) :
    |seq P q z n - seq P q 0 n| ≤ q*cost (q*n) (q*n) := by
  have f : 0 ≤ cost (q*n) (q*n) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr l.le) f)
  induction z with
  | zero => simp
  | succ z ih =>
    have a := adjacent h (show z<q by omega) n
    rw [abs_sub_comm] at a
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((z:ℝ)*_)]
    exact (abs_sub_le _ (seq P q z n) _).trans (add_le_add a (ih (by omega)))

theorem sum (P : ℕ → Prop) (q n : ℕ) : ∑ z ∈ range q, seq P q z n = num P (q*n) := by
  have e (k) : num P k = ∑ x ∈ range k, bit P x := by
    unfold num bit;rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  induction n with
  | zero => simp [seq,num]
  | succ n ih =>
    rw [e] at ih
    unfold seq at *
    simp only [sum_range_succ _ n,sum_add_distrib,ih,e,Nat.mul_succ,sum_range_add,Nat.add_comm _ (q*n)]

theorem gap (h : ∀ x, P (T x) ↔ P x) (l : z<q) (n : ℕ) :
    |q*seq P q z n - num P (q*n)| ≤ 2*q*q*cost (q*n) (q*n) := by
  have y : (q:ℝ)*seq P q z n = ∑ _i ∈ range q, seq P q z n := by rw [sum_const,nsmul_eq_mul,card_range]
  rw [←sum,y,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _i ∈ range q, 2*q*cost (q*n) (q*n))
  · apply sum_le_sum
    intro i a
    have g := compare h (mem_range.mp a) n
    rw [abs_sub_comm] at g
    exact (abs_sub_le _ (seq P q 0 n) _).trans (by linarith only [g,compare h l n])
  rw [sum_const,nsmul_eq_mul,card_range]
  exact le_of_eq (by ring)
#print axioms gap
end
end RimAP
