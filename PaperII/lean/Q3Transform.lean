import Q3Narrow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Q3Column
open Finset
def fee (f : ℕ → ℝ) (i : ℕ) := (f (i+1) - f i) - (f (i+2) - f (i+1))
theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, fee f i = f 1-f 0 - (f (n+1)-f n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,fee]
    ring

theorem single (f : ℕ → ℝ) (zero : f 0=0) (n h : ℕ) (b : h≤n+1) :
    (h:ℝ)*f 1 = f h + ∑ i ∈ range n, fee f i * (↑(h-(i+1) : ℕ) : ℝ) := by
  induction h with
  | zero => simp [zero]
  | succ h ih =>
    have z (k : ℕ) :
        (∑ i ∈ range n, fee f i * (↑(k-(i+1) : ℕ) : ℝ)) =
        ∑ i ∈ range (min k n), fee f i * (↑(k-(i+1) : ℕ) : ℝ) := by
      symm
      refine sum_subset (range_mono (min_le_right _ _)) ?_
      intro i m p
      simp at m p
      rw [Nat.sub_eq_zero_of_le (by omega)]
      simp
    have sh : (∑ i ∈ range n, fee f i * (↑(h+1-(i+1) : ℕ) : ℝ)) =
        ∑ i ∈ range h, fee f i * (↑(h+1-(i+1) : ℕ) : ℝ) := by
      symm
      refine sum_subset (range_mono (by omega)) ?_
      intro i _ p
      simp at p
      rw [Nat.sub_eq_zero_of_le (by omega)]
      simp
    have tr := ih (by omega)
    rw [z h,min_eq_left (by omega)] at tr
    rw [sh]
    have step : (∑ i ∈ range h, fee f i * (↑(h+1-(i+1) : ℕ) : ℝ)) =
        (∑ i ∈ range h, fee f i * (↑(h-(i+1) : ℕ) : ℝ)) + ∑ i ∈ range h, fee f i := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i m
      have := mem_range.mp m
      rw [show h+1-(i+1)=h-(i+1)+1 by omega]
      push_cast
      ring
    rw [step,telescope,zero]
    push_cast
    linarith

noncomputable def logSize (h : ℕ) : ℝ := Real.log (h+1)
theorem fee_pos (i : ℕ) : 0 < fee logSize i := by
  unfold fee logSize
  push_cast
  rw [sub_pos,←Real.log_div (by positivity) (by positivity),
    ←Real.log_div (by positivity) (by positivity)]
  apply Real.log_lt_log (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith
theorem fee_budget (n : ℕ) : ∑ i ∈ range n, fee logSize i ≤ Real.log 2 := by
  rw [telescope]
  unfold logSize
  push_cast
  rw [zero_add,Real.log_one,show (1:ℝ)+1=2 by ring]
  have t := Real.log_le_log (by positivity : 0 < (n:ℝ)+1)
    (by linarith : (n:ℝ)+1 ≤ n+1+1)
  linarith

variable {I : Type} [Fintype I]
def shifts (h : I → ℕ) (i : ℕ) := ∑ j, (h j-i)
theorem transform (h : I → ℕ) (n : ℕ) (b : ∀ j, h j≤n+1) :
    (↑(∑ j, h j) : ℝ)*Real.log 2 =
    (∑ j, logSize (h j)) + ∑ i ∈ range n, fee logSize i * (shifts h (i+1):ℝ) := by
  have u := sum_congr (s₁:=univ) rfl
    (fun j _ => single logSize (by simp [logSize]) n (h j) (b j))
  rw [sum_add_distrib,sum_comm] at u
  rw [Nat.cast_sum,sum_mul]
  simp only [shifts,Nat.cast_sum,mul_sum]
  rw [show Real.log 2=logSize 1 by norm_num [logSize]]
  exact u
end Q3Column
#print axioms Q3Column.transform
#print axioms Q3Column.fee_pos
#print axioms Q3Column.fee_budget
