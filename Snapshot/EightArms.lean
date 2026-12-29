import CrossScale
namespace EightArms
open CrossScale

theorem inverse8 (n : Nat) : T n = 8 ↔ n = 5 ∨ n = 16 := by
  unfold T; split <;> omega

theorem unit {n : Nat} (h : n%3 ≠ 0) : T n %3 ≠ 0 := by
  unfold T; split <;> omega

theorem unitRun {n : Nat} (h : n%3 ≠ 0) (t : Nat) : run n t %3 ≠ 0 := by
  induction t with
  | zero => exact h
  | succ t ih => exact unit ih

theorem threeCycle (j : Nat) :
    4^j % 9 = (if j%3 = 0 then 1 else if j%3 = 1 then 4 else 7) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    split at ih <;> try split at ih
    all_goals split <;> first | omega | split <;> omega

theorem lastOdd {v j : Nat} (h : 3*v+1 = 4^j) (a : v%3 ≠ 0) :
    j%3 ≠ 0 ∧ v%3 = j%3 := by
  have b := threeCycle j
  rw [← h] at b
  split at b <;> first | omega | split at b <;> omega

theorem firstB {v j : Nat} (h : 3*v+1 = 4^j) (a : v%3 ≠ 0)
    (p : 2 < j) : 85 ≤ v := by
  have g := (lastOdd h a).1
  have b := Nat.pow_le_pow_right (by decide : 0 < 4) (show 4 ≤ j by omega)
  change 256 ≤ 4^j at b
  omega

theorem hits8 (n : Nat) (h : 8 < n) (u : n%3 ≠ 0) :
    run n 1 ≤ 8 → run n 1 = 5 ∨ run n 1 = 7 ∨ run n 1 = 8 := by
  simp only [run,T]; split <;> omega

theorem visits7 : run 7 7 = 5 := by decide

#print axioms inverse8
#print axioms unitRun
#print axioms lastOdd
#print axioms firstB
#print axioms hits8
#print axioms visits7
end EightArms

namespace EightArms
-- The diagonal of the joint first-landing matrix never contributes to a cut.
inductive Label where | via5 | via16 | miss deriving DecidableEq

def diff (x y : Label) := if x = y then 0 else 1
def AB (x y : Label) :=
  if (x = .via5 ∧ y = .via16) ∨ (x = .via16 ∧ y = .via5) then 1 else 0
def escape (x y : Label) :=
  if (x = .miss ∧ y ≠ .miss) ∨ (y = .miss ∧ x ≠ .miss) then 1 else 0

theorem account (x y : Label) : diff x y = AB x y + escape x y := by
  cases x <;> cases y <;> decide

theorem absorbed (x y : Label) (a : x ≠ .miss) (b : y ≠ .miss) :
    diff x y = AB x y := by
  revert a b
  cases x <;> cases y <;> decide
#print axioms account
#print axioms absorbed
end EightArms
