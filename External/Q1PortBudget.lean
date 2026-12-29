-- Lean 4.30.0-rc2, bridge PeriodMoment.
-- One update of two signed open terminals, including closure by absorption.
import PeriodMoment
namespace Q1PortBudget
open Finset
noncomputable section

def gauge (x : ℕ) : ℝ := (x : ℝ) / ((x : ℝ)+1)
def stepWeight (x : ℕ) : ℝ :=
  if x % 2 = 0 then 1 else (3*(x:ℝ))/(3*(x:ℝ)+1)
def factor (x : ℕ) : ℝ :=
  if x % 2 = 0 then ((x:ℝ)+1)/((x:ℝ)+2) else 1

theorem factor_bound (x : ℕ) : 0 ≤ factor x ∧ factor x ≤ 1 := by
  unfold factor
  split
  · exact ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < x+2)).mpr (by linarith)⟩
  · norm_num

theorem conjugate (x : ℕ) :
    stepWeight x * gauge (CrossScale.T x) = gauge x * factor x := by
  unfold stepWeight factor gauge CrossScale.T
  split
  next h =>
    have e : 2 * ((↑(x/2:ℕ)):ℝ) = x := by exact_mod_cast (show 2*(x/2)=x by omega)
    rw [show (↑(x/2:ℕ):ℝ)=(x:ℝ)/2 by linarith]
    field_simp
  next h =>
    have e : 2 * ((↑((3*x+1)/2:ℕ)):ℝ) = 3*(x:ℝ)+1 := by
      exact_mod_cast (show 2*((3*x+1)/2)=3*x+1 by omega)
    rw [show (↑((3*x+1)/2:ℕ):ℝ)=(3*(x:ℝ)+1)/2 by linarith]
    field_simp
    ring

def pos (x : ℝ) := max x 0
def gain (x y k : ℝ) := 2*k*pos x*pos y
def loss (x y k : ℝ) := (1-k^2)*(pos x)^2 + ((k*pos x+pos y)^2 - (pos (k*x+y))^2)

theorem debit (x y k r : ℝ) (hk : 0 ≤ k) (ku : k ≤ 1) (hr : 0 ≤ r) :
    0 ≤ gain x y k ∧ 0 ≤ loss x y k ∧
    r + pos (k*x+y) ≤ r + pos x + pos y ∧
    (pos (k*x+y))^2 - ((pos x)^2 + (pos y)^2) = gain x y k - loss x y k ∧
    loss x y k ≤ (r+pos x+pos y)^2 - (r+pos (k*x+y))^2 := by
  have xp : 0 ≤ pos x := le_max_right ..
  have yp : 0 ≤ pos y := le_max_right ..
  have zp : 0 ≤ pos (k*x+y) := le_max_right ..
  have z : pos (k*x+y) ≤ k*pos x + pos y := max_le
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hk) (le_max_left ..))
    (by positivity)
  have w : pos (k*x+y) ≤ pos x + pos y :=
    z.trans (add_le_add_left (mul_le_of_le_one_left xp ku) _)
  unfold gain loss
  refine ⟨by positivity, ?_, by linarith only [w], by ring, ?_⟩
  · exact add_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _))
      (sub_nonneg.mpr (pow_le_pow_left₀ zp z 2))
  · have a := mul_nonneg (sub_nonneg.mpr ku) (mul_nonneg xp yp)
    have b := mul_nonneg hr (sub_nonneg.mpr w)
    linarith only [a,b]

theorem totalVariation (M Q G D : ℕ → ℝ)
    (h : ∀ i, Q (i+1) - Q i = G i - D i)
    (g : ∀ i, 0 ≤ G i) (d : ∀ i, 0 ≤ D i)
    (p : ∀ i, D i ≤ (M i)^2 - (M (i+1))^2) (N : ℕ) :
    (∑ i ∈ range N, D i) ≤ (M 0)^2 - (M N)^2 ∧
    (∑ i ∈ range N, G i) ≤ ((M 0)^2 - Q 0) - ((M N)^2 - Q N) ∧
    (∑ i ∈ range N, |Q (i+1)-Q i|) ≤
      2*((M 0)^2-(M N)^2) - Q 0 + Q N := by
  have s : (∑ i ∈ range N, D i) ≤ (M 0)^2 - (M N)^2 := by
    apply (sum_le_sum (s:=range N) fun i _ => p i).trans
    rw [sum_range_sub' (fun i => (M i)^2)]
  have t : Q N - Q 0 = (∑ i ∈ range N, G i) - ∑ i ∈ range N, D i := by
    rw [← sum_range_sub Q N, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => h i
  refine ⟨s, by linarith only [s,t], ?_⟩
  calc
    _ ≤ ∑ i ∈ range N, (G i + D i) := by
      apply sum_le_sum
      intro i _
      rw [h i]
      exact abs_sub_le_iff.mpr ⟨by linarith [d i], by linarith [g i]⟩
    _ ≤ _ := by rw [sum_add_distrib];linarith only [s,t]

/-- On an internal edge, the received term cancels the transmitted term.
Incoming terms from outside V must be subtracted separately in a full ledger. -/
theorem internal (T : ℕ → ℕ) (V : Finset ℕ) (f g h : ℕ → ℝ) :
    (∑ y ∈ V, (g y - ∑ x ∈ V, if T x = y then h x else 0)) -
    (∑ x ∈ V, (f x - h x)) =
    (∑ x ∈ V, (g x - f x)) + ∑ x ∈ V.filter (fun x => T x ∉ V), h x := by
  have e : (∑ y ∈ V, ∑ x ∈ V, if T x = y then h x else 0) =
      ∑ x ∈ V.filter (fun x => T x ∈ V), h x := by
    rw [sum_comm, sum_filter]
    apply sum_congr rfl
    intro x _
    simp
  have w := sum_filter_add_sum_filter_not V (fun x => T x ∈ V) h
  rw [sum_sub_distrib, e, sum_sub_distrib, sum_sub_distrib]
  linarith only [w]

theorem closed (T : ℕ → ℕ) (V : Finset ℕ) (f h : ℕ → ℝ)
    (stable : ∀ x ∈ V, T x ∈ V) :
    (∑ y ∈ V, (f y - ∑ x ∈ V, if T x = y then h x else 0)) =
      ∑ x ∈ V, (f x - h x) := by
  have e : V.filter (fun x => T x ∉ V) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x a
    exact (mem_filter.mp a).2 (stable x (mem_filter.mp a).1)
  apply sub_eq_zero.mp
  rw [internal, e]
  simp

#print axioms internal
#print axioms closed
#print axioms conjugate
#print axioms factor_bound
#print axioms debit
#print axioms totalVariation
end
end Q1PortBudget
