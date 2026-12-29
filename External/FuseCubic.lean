import FusePower
namespace FuseCubic
open Finset Clock24 CrossScale
noncomputable section

def diff (x t : ℕ) : ℝ := |(odds x t:ℝ) - odds (x+1) t|
def potential (L j d : ℝ) := max 0 ((L^2-3*j)*d-d^3)
def score (L : ℝ) (j t x : ℕ) := potential L j (diff x t)

theorem flat (L j d : ℝ) (h : 0 ≤ d) :
    potential L (j+1) d ≤ potential L j d := by
  apply max_le_max le_rfl
  linarith only [h]

theorem split (L j d : ℝ) (e : 1 ≤ d ∨ d ≤ -1 ∨ d=0) :
    2*potential L (j+1) |d| ≤ potential L j |d-1| + potential L j |d+1| := by
  have zero (x : ℝ) : 0 ≤ potential L j x := le_max_left ..
  have v (x : ℝ) : (L^2-3*j)*x-x^3 ≤ potential L j x := le_max_right ..
  by_cases h : 1 ≤ d
  · rw [abs_of_nonneg (by linarith : 0 ≤ d),abs_of_nonneg (by linarith : 0 ≤ d-1),
      abs_of_nonneg (by linarith : 0 ≤ d+1)]
    unfold potential
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
    refine max_le (by rw [mul_zero];exact add_nonneg (zero _) (zero _)) ?_
    apply le_trans _ (add_le_add (v _) (v _))
    exact le_of_eq (by ring)
  by_cases u : d ≤ -1
  · rw [abs_of_nonpos (by linarith : d ≤ 0),abs_of_nonpos (by linarith : d-1 ≤ 0),
      abs_of_nonpos (by linarith : d+1 ≤ 0)]
    unfold potential
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
    refine max_le (by rw [mul_zero];exact add_nonneg (zero _) (zero _)) ?_
    apply le_trans _ (add_le_add (v _) (v _))
    exact le_of_eq (by ring)
  have a := (e.resolve_left h).resolve_left u
  subst d
  simp [potential]

theorem pair (L : ℝ) (j t x : ℕ) :
    2*score L (j+1) t x ≤ score L j (t+1) x + score L j (t+1) (x+2^t) := by
  let d : ℝ := (odds x t:ℝ) - odds (x+1) t
  have e : (1:ℝ) ≤ d ∨ d ≤ -1 ∨ d = 0 := by
    unfold d
    rcases lt_trichotomy (odds x t) (odds (x+1) t) with a|a|a
    · have z : (odds x t:ℝ)+1 ≤ odds (x+1) t := by exact_mod_cast a
      right;left;linarith
    · simp [a]
    have z : (odds (x+1) t:ℝ)+1 ≤ odds x t := by exact_mod_cast a
    left;linarith
  have s := split L j d e
  have f := flat L j |d| (abs_nonneg _)
  unfold score diff
  rw [show x+2^t+1=x+1+2^t by omega,Nat.cast_succ]
  unfold d at s f
  rcases FluxExcursion.branches x t with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases FluxExcursion.branches (x+1) t with ⟨c,g⟩|⟨c,g⟩ <;>
    rw [a,b,c,g] <;> push_cast <;>
    simp only [sub_add_cancel,←sub_sub,add_sub_right_comm] <;> linarith only [s,f]

theorem advance (L : ℝ) (j t x : ℕ) :
    2*∑ i ∈ range (2^t), score L (j+1) t (x+i) ≤
      ∑ i ∈ range (2^(t+1)), score L j (t+1) (x+i) := by
  rw [mul_sum,pow_succ,mul_two,sum_range_add,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [add_comm (2^t),←add_assoc]
  exact pair ..

theorem lower (L : ℝ) (j t x : ℕ) :
    2^(t+1)*potential L (j+t:ℕ) 1 ≤
      ∑ i ∈ range (2^(t+1)), score L j (t+1) (x+i) := by
  induction t generalizing j with
  | zero =>
    have f (y : ℕ) : diff y 1=1 := by
      simp only [diff,odds,run,Nat.zero_add]
      rcases (show y%2=0 ∧ (y+1)%2=1 ∨ y%2=1 ∧ (y+1)%2=0 by omega) with ⟨a,b⟩|⟨a,b⟩ <;>
        rw [a,b] <;> norm_num
    simp [score,f,two_mul]
  | succ t ih =>
    apply le_trans _ (advance L j (t+1) x)
    rw [show j+(t+1)=j+1+t by omega,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (j+1)) (by norm_num)
end
end FuseCubic
