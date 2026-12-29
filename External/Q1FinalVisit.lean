-- Lean 4.30.0-rc2, compiled bridge PeriodDrift. No unknown orbit assumption.
import PeriodDrift
namespace Q1FinalVisit
open Finset CrossScale PeriodMoment PeriodCollision PeriodCap
noncomputable section
variable (o : ℕ → ℕ) (G : Finset ℕ)

/-- Continue for t further odd steps. Kill the term on the next hit of G.
    The present position itself is not tested. -/
def scale : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t+1, x =>
      if o (T (o x)) ∈ G then 0
      else scale t (T (o x)) * (1 - 1 / (3 * (o x : ℝ) + 1))

def off (t x : ℕ) : ℝ := if o x ∈ G then 0 else scale o G t x
def row (n t : ℕ) := ∑ x ∈ period n, cap (scale o G t x * v n x)
def ticket (n t : ℕ) :=
  ∑ x ∈ (period n).filter (fun x => o x ∈ G), cap (scale o G t x * v n x)
def edge (n t : ℕ) :=
  ∑ y ∈ Ioc (3^n) (2*3^n), cap (off o G t y * v n y)
def extra (n t : ℕ) :=
  ∑ y ∈ Icc 1 (3^(n+1)), gain (off o G t y * v (n+1) (2*y))
    (off o G t y * (v (n+1) y - v (n+1) (2*y)))

theorem bounds (t x : ℕ) : 0 ≤ scale o G t x ∧ scale o G t x ≤ 1 := by
  induction t generalizing x with
  | zero => simp [scale]
  | succ t ih =>
    rw [scale]
    split
    · norm_num
    have b : (0:ℝ) ≤ 1 - 1/(3*(o x:ℝ)+1) := sub_nonneg.mpr (div_le_self (by norm_num) (by simp))
    obtain ⟨u,w⟩ := ih (T (o x))
    exact ⟨mul_nonneg u b, (mul_le_of_le_one_right u (sub_le_self _ (by positivity))).trans w⟩

theorem bounded (t x : ℕ) : 0 ≤ off o G t x ∧ off o G t x ≤ 1 := by
  by_cases p : o x ∈ G
  · simp [off,p]
  simpa [off,p] using bounds o G t x

theorem extra_nonneg (n t : ℕ) : 0 ≤ extra o G n t := by
  apply sum_nonneg
  intro y h
  exact gain_nonneg (mul_nonneg (bounded o G t y).1 (v_nonneg ..))
    (mul_nonneg (bounded o G t y).1 (odd_nonneg h))

theorem edge_small (n t : ℕ) : 0 ≤ edge o G n t ∧ edge o G n t ≤ (2/3:ℝ)^n := by
  refine ⟨sum_nonneg fun y _ => cap_nonneg (mul_nonneg (bounded o G t y).1 (v_nonneg ..)), ?_⟩
  apply le_trans _ (PeriodDrift.injection n).2
  apply sum_le_sum
  intro y _
  exact cap_mono (mul_nonneg (bounded o G t y).1 (v_nonneg ..))
    (mul_le_of_le_one_left (v_nonneg ..) (bounded o G t y).2)

theorem twice (ev : ∀ x, o (2*x) = o x) (t x : ℕ) :
    off o G t (2*x) = off o G t x := by
  cases t <;> simp only [off, scale, ev]

theorem incoming (od : ∀ x, x%2=1 → o x=x) (n t : ℕ) :
    (∑ y ∈ Icc 1 (3^(n+1)), cap (off o G t y * (v (n+1) y - v (n+1) (2*y)))) =
    row o G n (t+1) := by
  have sub : (period n).image T ⊆ Icc 1 (3^(n+1)) := by
    intro y a
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    exact PeriodFlow.target hx
  have z (y : ℕ) (hy : y ∈ Icc 1 (3^(n+1))) (m : y ∉ (period n).image T) :
      cap (off o G t y * (v (n+1) y - v (n+1) (2*y))) = 0 := by
    rw [PeriodFlow.row hy,add_sub_cancel_left,sum_eq_zero]
    · simp [cap]
    intro x hx
    exact if_neg (fun e => m (mem_image.mpr ⟨x,hx,e⟩))
  rw [←sum_subset sub z, sum_image (odd_inj n)]
  apply sum_congr rfl
  intro x hx
  rw [odd_at hx,scale,od x (mem_period.mp hx).2.2,off]
  congr 1
  split <;> ring

theorem step (od : ∀ x, x%2=1 → o x=x) (ev : ∀ x, o (2*x)=o x) (n t : ℕ) :
    row o G (n+1) t = row o G n (t+1) + ticket o G (n+1) t +
      (extra o G n t + edge o G (n+1) t) := by
  have p := PeriodSplit.split (n+1) (fun y => cap (off o G t y * v (n+1) y))
  have r : (∑ x ∈ period (n+1), cap (off o G t x * v (n+1) x)) =
      row o G (n+1) t - ticket o G (n+1) t := by
    rw [row,ticket,sum_filter,←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : o x ∈ G <;> simp [off,h,cap]
  simp only [twice o G ev] at p
  rw [r] at p
  unfold extra gain edge
  simp only [← mul_add,add_sub_cancel,sum_sub_distrib]
  rw [incoming o G od n t]
  linarith only [p]

theorem split (od : ∀ x, x%2=1 → o x=x) (ev : ∀ x, o (2*x)=o x)
    (root : 1 ∈ G) (n t : ℕ) :
    row o G n t =
      (∑ i ∈ range (n+1), ticket o G i (t + (n-i))) +
      ∑ i ∈ range n, (extra o G i (t+(n-(i+1))) + edge o G (i+1) (t+(n-(i+1)))) := by
  induction n generalizing t with
  | zero =>
    have w : period 0 = {1} := by decide
    simp [row,ticket,sum_filter,w,od 1 (by decide),root]
  | succ n ih =>
    rw [step o G od ev n t, ih (t+1), sum_range_succ (n:=n+1),
      sum_range_succ (n:=n) (f:=fun i => extra o G i (t+(n+1-(i+1))) +
        edge o G (i+1) (t+(n+1-(i+1))))]
    have a : (∑ i ∈ range (n+1), ticket o G i (t+(n+1-i))) =
        ∑ i ∈ range (n+1), ticket o G i (t+1+(n-i)) := by
      apply sum_congr rfl
      intro i m
      have := mem_range.mp m
      rw [show t+(n+1-i)=t+1+(n-i) by omega]
    have b : (∑ i ∈ range n, (extra o G i (t+(n+1-(i+1))) + edge o G (i+1) (t+(n+1-(i+1))))) =
        ∑ i ∈ range n, (extra o G i (t+1+(n-(i+1))) + edge o G (i+1) (t+1+(n-(i+1)))) := by
      apply sum_congr rfl
      intro i m
      have := mem_range.mp m
      rw [show t+(n+1-(i+1))=t+1+(n-(i+1)) by omega]
    rw [a,b,Nat.sub_self,Nat.add_zero]
    ac_rfl

theorem total (od : ∀ x, x%2=1 → o x=x) (ev : ∀ x, o (2*x)=o x)
    (root : 1 ∈ G) (n : ℕ) :
    PeriodBudget.cost n =
      (∑ i ∈ range (n+1), ticket o G i (n-i)) +
      ∑ i ∈ range n, (extra o G i (n-(i+1)) + edge o G (i+1) (n-(i+1))) := by
  simpa only [row,scale,one_mul,PeriodBudget.cost,cap,zero_add] using split o G od ev root n 0

#print axioms bounds
#print axioms bounded
#print axioms extra_nonneg
#print axioms edge_small
#print axioms incoming
#print axioms step
#print axioms total
end
end Q1FinalVisit
