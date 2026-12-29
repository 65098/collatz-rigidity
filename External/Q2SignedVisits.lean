-- Lean 4.30.0-rc2. Crossing counts with arbitrary signed sources.
import Q2NetFlux
namespace Q2SignedVisits
open Finset Q2NetFlux
noncomputable section
def net (z p : ℕ → ℝ) (N : ℕ) :=
  ∑ j ∈ range N, z (j+1) * (p j - p (j+1))

theorem parts (z p : ℕ → ℝ) (N : ℕ) :
    net z p N + z N * p N + (∑ j ∈ range N,(z j-z (j+1))*p j) = z 0*p 0 := by
  induction N with
  | zero => simp [net]
  | succ n ih =>
    unfold net at *
    rw [sum_range_succ,sum_range_succ]
    linarith

theorem unit (z p : ℕ → ℝ) (N : ℕ) (u : z 0 = 1)
    (l : ∀ i,0≤z i) (m : ∀ i,z (i+1)≤z i) (e : ∀ i,0≤p i ∧ p i≤1) :
    p 0-1 ≤ net z p N ∧ net z p N ≤ p 0 := by
  have a := parts z p N
  rw [u,one_mul] at a
  have b := parts z (fun _ => 1) N
  simp only [u,mul_one,net,sub_self,mul_zero,sum_const_zero,zero_add] at b
  have g : 0≤∑ j ∈ range N,(z j-z (j+1))*p j :=
    sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (m j)) (e j).1
  have h : (∑ j ∈ range N,(z j-z (j+1))*p j)≤∑ j ∈ range N,(z j-z (j+1)) :=
    sum_le_sum fun j _ => mul_le_of_le_one_right (sub_nonneg.mpr (m j)) (e j).2
  constructor <;> linarith [mul_nonneg (l N) (e N).1,mul_le_of_le_one_right (l N) (e N).2]

theorem signed (X : Finset ℕ) (a : ℕ → ℝ) (z p : ℕ → ℕ → ℝ) (N : ℕ)
    (u : ∀ x ∈ X,z x 0=1) (l : ∀ x ∈ X,∀ j,0≤z x j)
    (m : ∀ x ∈ X,∀ j,z x (j+1)≤z x j) (e : ∀ x ∈ X,∀ j,0≤p x j ∧ p x j≤1) :
    (∑ x ∈ X,a x*p x 0) - (∑ x ∈ X,max (a x) 0) ≤
      ∑ x ∈ X,a x * net (z x) (p x) N ∧
    (∑ x ∈ X,a x * net (z x) (p x) N) ≤
      (∑ x ∈ X,a x*p x 0) + (∑ x ∈ X,max (-a x) 0) := by
  rw [←sum_sub_distrib,←sum_add_distrib]
  constructor <;> apply sum_le_sum <;> intro x Xh <;>
    obtain ⟨A,B⟩ := unit _ _ N (u x Xh) (l x Xh) (m x Xh) (e x Xh) <;>
    rcases le_total 0 (a x) with r|r <;> simp [r] <;> nlinarith

theorem temporal (F : ℝ → ℝ) (f : F 0 = 0) (p : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ range N,flux F p n) + (balance F p N - balance F p 0) =
      ∑ n ∈ range N,(gain F p n - fee F p n + supply F p (n+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    linarith only [ih,Q2NetFlux.step F f p n]
#print axioms signed
#print axioms temporal
end
end Q2SignedVisits
