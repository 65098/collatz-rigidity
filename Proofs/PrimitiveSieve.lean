import Proofs.ReverseExact
import Proofs.ReverseTable
import PrimitiveRoots

namespace PrimitiveSieve
open PrimitiveRoots ReverseSieve CrossScale Clock24 FloorBand WordCover
open Classical

theorem forbidden {x : Nat} (h : Primitive x) (d : Nat) : ¬Expanding x d := by
  rintro ⟨y,u,e,p⟩
  have g := Nat.mul_lt_mul_of_pos_right p (show 0<y by omega)
  have o := OddCharge.ordered y d
  unfold OddCharge.base OddCharge.top at o
  rw [e] at o
  exact Nat.not_lt_of_ge (h.2 y d u e)
    (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le g o))

theorem allowed {x : Nat} (h : Primitive x) : Allowed table x := by
  intro r mem e
  exact forbidden h r.depth ((exactDepth _ _).mpr
    ⟨r,of_decide_eq_true (List.all_eq_true.mp validTable r mem),rfl,e⟩)

-- No use of a future lower bound by x: primitivity only constrains incoming paths.
def Screen (R x : Nat) :=
  0<x ∧ x%3≠0 ∧ Allowed table x ∧
  (∀ t≤R, run x t≠1) ∧
  (∀ y<x, y%3≠0 → ∀ t≤R, run y t≠x)

theorem passes {x : Nat} (h : Primitive x) (R : Nat) : Screen R x := by
  refine ⟨h.1.1,h.1.2.1,allowed h,?_,?_⟩
  · intro t _ e
    exact h.1.2.2 ⟨t,e⟩
  · intro y p u t _ e
    exact Nat.not_le_of_gt p (h.2 y t u e)

theorem joint (c d R : Nat) (h : 2^d≤c*FoldShell.sum FoldShell.live (2^d) (2^d))
    (u : 4*c≤d) (p : 9*steps (factor c)≤d+2) :
    2^(d+2) ≤ coeff c*tally (Screen R) (2^(d+2)) := by
  apply Nat.le_trans (force c d h u p)
  apply Nat.mul_le_mul_left
  apply HubVariance.mono
  intro x _
  by_cases b : Primitive x
  · simp [bit,b,passes b R]
  · simp [bit,b]

end PrimitiveSieve
