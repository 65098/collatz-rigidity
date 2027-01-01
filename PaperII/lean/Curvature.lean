import Mathlib.Tactic
namespace Curvature
open Finset
def slope (f : ℕ → ℝ) (i : ℕ) := f (i+1) - f i
def loss (f : ℕ → ℝ) (i : ℕ) := slope f i - slope f (i+1)

theorem identity (f : ℕ → ℝ) (z : f 0 = 0) (l n : ℕ) (h : l ≤ n) :
    f l = l * slope f 0 - ∑ i ∈ range n, ((l-(i+1) : ℕ) : ℝ) * loss f i := by
  induction l with
  | zero => simp [z]
  | succ l ih =>
    have e : (∑ i ∈ range n, ((l+1-(i+1) : ℕ) : ℝ) * loss f i) =
        (∑ i ∈ range n, ((l-(i+1) : ℕ) : ℝ) * loss f i) + ∑ i ∈ range l, loss f i := by
      have e' : ∑ i ∈ range l, loss f i =
          ∑ i ∈ range n, if i < l then loss f i else 0 := by
        rw [← sum_filter]
        congr 1
        ext i
        simp
        omega
      rw [e', ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split
      · rw [show l+1-(i+1) = l-(i+1)+1 by omega]
        push_cast
        ring
      · simp [show l+1-(i+1)=0 by omega,show l-(i+1)=0 by omega]
    have et : ∑ i ∈ range l, loss f i = slope f 0 - slope f l :=
      sum_range_sub' (slope f) l
    rw [e,et,Nat.cast_succ]
    have es : slope f l = f (l+1) - f l := rfl
    linarith [ih (by omega)]

theorem budget (f : ℕ → ℝ) (mono : Monotone f) (n : ℕ) :
    ∑ i ∈ range n, loss f i ≤ slope f 0 := by
  have e : ∑ i ∈ range n, loss f i = slope f 0 - slope f n :=
    sum_range_sub' (slope f) n
  rw [e]
  exact sub_le_self _ (sub_nonneg.mpr (mono (Nat.le_succ _)))

noncomputable def weight (h : ℕ) := Real.log ((h:ℝ)+1)

theorem increasing : Monotone weight := by
  intro a b h
  exact Real.log_le_log (by positivity) (by gcongr)

theorem concave (i : ℕ) : 0 ≤ loss weight i := by
  apply sub_nonneg.mpr
  simp only [slope,weight,Nat.cast_add,Nat.cast_one]
  rw [← Real.log_div (by positivity) (by positivity),
      ← Real.log_div (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

def counts {α : Type} (s : Finset α) (l : α → ℕ) (h : ℕ) : ℝ :=
  ∑ a ∈ s, ((l a - h : ℕ) : ℝ)

theorem entropy {α : Type} (s : Finset α) (l : α → ℕ) (n : ℕ)
    (h : ∀ a ∈ s, l a ≤ n) :
    ∑ a ∈ s, weight (l a) = counts s l 0 * Real.log 2 -
      ∑ i ∈ range n, counts s l (i+1) * loss weight i := by
  have hs : slope weight 0 = Real.log 2 := by norm_num [slope,weight]
  calc
    _ = ∑ a ∈ s, ((l a : ℝ) * slope weight 0 -
         ∑ i ∈ range n, ((l a - (i+1) : ℕ) : ℝ) * loss weight i) :=
       sum_congr rfl fun a ha => identity weight (by simp [weight]) _ _ (h a ha)
    _ = _ := by
      rw [sum_sub_distrib, sum_comm (s := s) (t := range n)]
      simp [counts, sum_mul,hs]

theorem transfer {α : Type} (s : Finset α) (l : α → ℕ) (n : ℕ)
    (h : ∀ a ∈ s, l a ≤ n) (A : ℕ → ℝ) (δ : ℝ) (pos : 0 ≤ δ)
    (err : ∀ i < n, |counts s l (i+1) - A (i+1)| ≤ δ) :
    |∑ a ∈ s, weight (l a) - (counts s l 0 * Real.log 2 -
      ∑ i ∈ range n, A (i+1) * loss weight i)| ≤ δ * Real.log 2 := by
  have hs : slope weight 0 = Real.log 2 := by norm_num [slope,weight]
  rw [entropy s l n h, sub_sub_sub_cancel_left, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range n, δ * loss weight i := by
      apply sum_le_sum
      intro i hi
      rw [← sub_mul, abs_mul, abs_of_nonneg (concave i), abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (err i (mem_range.mp hi)) (concave i)
    _ ≤ _ := by
      rw [← mul_sum, ← hs]
      exact mul_le_mul_of_nonneg_left (budget weight increasing n) pos

#print axioms transfer
end Curvature
