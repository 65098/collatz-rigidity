import FloorExitMass
import FloorGoodHeight
import FloorRayTest
import PeriodMoment

namespace FloorExitDyadic
open Finset EventualFloorFlow StreamEdge
variable {j y : ℕ}

theorem height (p : 1 ≤ j) (e : exit (2^j) y) : y.log2=j-1 := by
  have h := (location e).2.1
  have q : 2^j = 2^(j-1)*2 := by
    rw [←pow_succ,Nat.sub_add_cancel p]
  have z : 0<y := by have := Nat.two_pow_pos j; omega
  have m := (Nat.log2_lt z.ne').mpr e.1
  have l := (Nat.le_log2 z.ne').mpr (show 2^(j-1) ≤ y by omega)
  omega

theorem common (p : 1 ≤ j) (e : exit (2^j) y) : depth y=(j-1)/4+2 := by
  rw [depth,band,height p e]

theorem cost (p : 1 ≤ j) (e : exit (2^j) y) :
    mass y = PeriodMoment.v ((j-1)/4+2) y := by
  rw [mass,PeriodMoment.v,common p e]

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {j : ℕ} {E : Finset ℕ}, 1 ≤ j →
    (∀ y ∈ E, exit (2^j) y) →
    (∑ y ∈ E, mass y) ≤ (C:ℝ) * ∑ b ∈ FloorExitFiber.F (2^j) ((j-1)/4+2) E,
      EventualMinimum.mass b := by
  obtain ⟨C,c,u⟩ := FloorExitMass.bound
  refine ⟨C,c,?_⟩
  intro j E p e
  apply le_trans _ (u (d:=(j-1)/4+2) (by omega) e)
  exact le_of_eq (sum_congr rfl (fun y hy => cost p (e y hy)))


open PeriodPropagation
open FloorExitFiber (F)
open Q1Retention (S)

theorem lower {d b : ℕ} {E : Finset ℕ} (p : 1 ≤ j)
    (e : ∀ y ∈ E, exit (2^j) y) (h : b ∈ F (2^j) d E) :
    2^(j-1-d) ≤ b := by
  obtain ⟨_,g,r,l,t⟩ := FloorExitFiber.mem.mp h
  have a := (EventualFloorFlow.location (e _ t)).2.1
  have q : 2^j = 2^(j-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel p]
  have w : 2^(j-1) ≤ S^[r] b := by omega
  have u := (w.trans (FloorGoodHeight.growth b r)).trans
    (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2) l))
  by_cases k : d ≤ j-1
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    rwa [←pow_add,Nat.add_sub_of_le k]
  rw [Nat.sub_eq_zero_of_le (by omega : j-1 ≤ d),pow_zero]
  have := g.1
  omega

theorem tail : ∃ C : ℕ, 0<C ∧ ∀ {j : ℕ} {E : Finset ℕ}, 1 ≤ j →
    64 ≤ j-1-((j-1)/4+2) → (∀ y ∈ E, exit (2^j) y) →
    saved*(∑ y ∈ E, mass y) ≤ (C:ℝ)*15*ShellInput.cost (j-1-((j-1)/4+2)) := by
  obtain ⟨D,d,v⟩ := bound
  refine ⟨D,d,?_⟩
  intro j E p l a
  have h := EventualMinimum.high l (fun _ t => lower p a t)
  apply le_trans (mul_le_mul_of_nonneg_left (v p a) saved_pos.le)
  rw [mul_left_comm, mul_assoc (D:ℝ) 15]
  exact mul_le_mul_of_nonneg_left h (by positivity)

#print axioms lower
#print axioms tail

#print axioms common
#print axioms bound
end FloorExitDyadic
