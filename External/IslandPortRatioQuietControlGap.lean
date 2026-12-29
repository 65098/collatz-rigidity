-- Lean 4.30.0-rc2. Simultaneous obstruction on both sides at k=0.
import IslandPortRatioQuietControlGrid
namespace IslandPortRatioQuietControlGap
open Finset Classical ForestGateFamily GuardLinkJumpBox StripTriStamp
open ForestPoolPairs GuardLinkQuietDen IslandPortRatioQuietControlGrid
theorem gap (a : 2^128≤n) (P : Pair n) (i : Arm n) :
    let m := 998*height n/1000
    ∃ A B : Finset ℕ, Disjoint A B ∧ 2^m≤A.card ∧ 2^m≤B.card ∧
      (∀ x∈A∪B,radix n*x≤2^(height n)) ∧
      ∀ j : Arm n,(∀ x∈A∪B,∀ y∈A∪B,|val P i j x-val P i j y|<den P i j) ∧
       ((∀ x∈A,∀ y∈B,val P i j x<val P i j y) ∨
        (∀ x∈A,∀ y∈B,val P i j y<val P i j x) ∨
        (∀ x∈A,∀ y∈B,val P i j x=val P i j y)) := by
  intro m
  have e : 10000*(n+100)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have l : 1000≤n := by omega
    clear a
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  exact grid a 0 P i (m:=m) (by unfold m;omega)
#print axioms gap
end IslandPortRatioQuietControlGap
