-- Lean 4.19 / 4.30-rc2. The time-nine example has its first equal-clock meeting at eight.
import IslandNine
namespace IslandEight
open IslandNine Clock24 CrossScale

theorem first (k : Nat) :
    (∀ d<8, run (2*x k) d ≠ run (2*x k+2) d) ∧
    run (2*x k) 8=162*k+20 ∧ run (2*x k+1) 8=162*k+19 ∧
    run (2*x k+2) 8=162*k+20 := by
  have w (r i : Nat) : run (r+2^i*(2^(9-i)*k)) i=run r i+3^odds r i*(2^(9-i)*k) :=
    (DeepFork.shadow r _ i).2
  have f (r i : Nat) (l : i≤9) : run (r+512*k) i=run r i+3^odds r i*(2^(9-i)*k) := by
    have u := w r i
    rw [← Nat.mul_assoc (2^i),← Nat.pow_add,Nat.add_sub_of_le l] at u
    exact u
  rw [show 2*x k+2=60+512*k by unfold x;omega,
    show 2*x k+1=59+512*k by unfold x;omega,show 2*x k=58+512*k by unfold x;omega]
  have a : run (58+512*k) 7≠run (60+512*k) 7 := by
    rw [f 58 7 (by decide), f 60 7 (by decide), show odds 58 7=3 by decide,
      show odds 60 7=4 by decide,show run 58 7=13 by decide,show run 60 7=40 by decide]
    omega
  constructor
  · intro d l e
    have h := nested e (7-d)
    rw [Nat.add_sub_of_le (by omega : d≤7)] at h
    exact a h
  rw [f 58 8 (by decide),f 59 8 (by decide),f 60 8 (by decide),
    show odds 58 8=4 by decide, show odds 59 8=4 by decide,show odds 60 8=4 by decide,
    show run 58 8=20 by decide,show run 59 8=19 by decide,show run 60 8=20 by decide]
  omega
#print axioms first
end IslandEight
