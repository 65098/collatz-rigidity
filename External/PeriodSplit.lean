import PeriodMoment

namespace PeriodSplit
open Finset

/-- Odd and even representatives partition the same interval as its two halves. -/
theorem split (n : ℕ) (f : ℕ → ℝ) :
    (∑ y ∈ PeriodMoment.period n, f y) + (∑ y ∈ Icc 1 (3^n), f (2*y)) =
      (∑ y ∈ Icc 1 (3^n), f y) + (∑ y ∈ Ioc (3^n) (2*3^n), f y) := by
  let q : ℕ := 3^n
  let evens := (Icc 1 q).image (fun y => 2*y)
  have even_mem (y : ℕ) : y ∈ evens ↔ 0 < y ∧ y ≤ 2*q ∧ y % 2 = 0 := by
    simp only [evens, mem_image, mem_Icc]
    constructor
    · rintro ⟨z, hz, rfl⟩
      omega
    · intro h
      exact ⟨y/2, by omega, by omega⟩
  have parity : Disjoint (PeriodMoment.period n) evens := by
    apply disjoint_left.mpr
    intro y hy hey
    rw [PeriodMoment.mem_period] at hy
    rw [even_mem] at hey
    omega
  have halves : Disjoint (Icc 1 q) (Ioc q (2*q)) := by
    apply disjoint_left.mpr
    intro y hy hz
    exact (mem_Ioc.mp hz).1.not_ge (mem_Icc.mp hy).2
  have sets : PeriodMoment.period n ∪ evens = Icc 1 q ∪ Ioc q (2*q) := by
    ext y
    simp only [mem_union, PeriodMoment.mem_period, even_mem, mem_Icc, mem_Ioc]
    unfold q
    omega
  have image_sum : ∑ y ∈ evens, f y = ∑ y ∈ Icc 1 q, f (2*y) :=
    sum_image (by intro i _ j _ e; dsimp at e; omega)
  rw [← image_sum, ← sum_union parity, sets, sum_union halves]

#print axioms split
end PeriodSplit
