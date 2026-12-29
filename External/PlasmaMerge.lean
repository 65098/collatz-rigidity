import Q1Retention

/-! Finite, ordered-pair merger accounting for deterministic maps. -/
namespace PlasmaMerge
open Finset Q1Retention
noncomputable section

def row (U : Finset ℕ) (a : ℕ → ℝ) (f : ℕ → ℕ) (y : ℕ) : ℝ :=
  ∑ x ∈ U with f x = y, a x

def energy (U : Finset ℕ) (a : ℕ → ℝ) (f : ℕ → ℕ) : ℝ :=
  ∑ y ∈ U.image f, (row U a f y)^2

theorem pairs (U : Finset ℕ) (a : ℕ → ℝ) (f : ℕ → ℕ) :
    energy U a f = ∑ x ∈ U, ∑ z ∈ U, if f x = f z then a x * a z else 0 := by
  calc
    _ = ∑ x ∈ U, a x * row U a f (f x) := by
      rw [← sum_fiberwise_of_maps_to (g:=f) (t:=U.image f)
        (fun x hx => mem_image_of_mem f hx)]
      apply sum_congr rfl
      intro y _
      rw [sq]
      conv => lhs; lhs; unfold row
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [row,mul_sum,sum_filter]
      simp only [eq_comm]

theorem increment (U : Finset ℕ) (a : ℕ → ℝ) (f g : ℕ → ℕ) :
    energy U a (g ∘ f) - energy U a f =
      ∑ x ∈ U, ∑ z ∈ U, if f x ≠ f z ∧ g (f x) = g (f z) then a x * a z else 0 := by
  rw [pairs,pairs,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  by_cases h : f x = f z <;> simp [Function.comp_apply,h]

theorem increase (U : Finset ℕ) (a : ℕ → ℝ) (f g : ℕ → ℕ)
    (h : ∀ x ∈ U, 0 ≤ a x) : energy U a f ≤ energy U a (g ∘ f) := by
  rw [←sub_nonneg,increment]
  refine sum_nonneg fun x hx => sum_nonneg fun z hz => ?_
  split
  · exact mul_nonneg (h x hx) (h z hz)
  · exact le_rfl

def harmonic (U : Finset ℕ) (n : ℕ) := energy U (fun x => 1/x) (S^[n])

theorem harmonic_step (U : Finset ℕ) (n : ℕ) :
    harmonic U (n+1) - harmonic U n =
      ∑ x ∈ U, ∑ z ∈ U, if S^[n] x ≠ S^[n] z ∧ S^[n+1] x = S^[n+1] z
        then (1/(x:ℝ)) * (1/(z:ℝ)) else 0 := by
  rw [harmonic,harmonic,Function.iterate_succ']
  exact increment U _ _ _

theorem harmonic_mono (U : Finset ℕ) : Monotone (harmonic U) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic,harmonic,Function.iterate_succ']
  exact increase U _ _ _ (fun x _ => by positivity)

#print axioms pairs
#print axioms increment
#print axioms increase
#print axioms harmonic_step
#print axioms harmonic_mono
end
end PlasmaMerge
