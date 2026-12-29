import Std

namespace CrossScale

def T (x : Nat) := if x % 2 = 0 then x / 2 else (3*x+1)/2

theorem unique_back {x y z : Nat} (hx : T x = z) (hy : T y = z)
    (h : z % 3 ≠ 2) : x = y := by
  unfold T at hx hy
  split at hx <;> split at hy <;> omega

theorem pair_back {x y u v z w : Nat} (hx : T x = z) (hy : T y = w)
    (hu : T u = z) (hv : T v = w) (h : z % 3 ≠ 2) (g : w % 3 ≠ 2) :
    x = u ∧ y = v :=
  ⟨unique_back hx hu h, unique_back hy hv g⟩

def run (x : Nat) : Nat → Nat
  | 0 => x
  | j+1 => T (run x j)

theorem nested {x y i : Nat} (h : run x i = run y i) (d : Nat) :
    run x (i+d) = run y (i+d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact congrArg T ih

-- Y,Z are the old endpoints, U,V the two slope numerators.
-- L,R are 1 or 3, e,f are parity bits.
theorem offset_step (Y Z U V L R e f Y' Z' : Int)
    (l : 2*Y' = L*Y+e) (r : 2*Z' = R*Z+f) :
    2*((V*R)*Y' - (U*L)*Z') =
    L*R*(V*Y-U*Z) + V*R*e - U*L*f := by
  rw [Int.mul_sub, Int.mul_left_comm 2 (V*R), Int.mul_left_comm 2 (U*L), l, r,
    Int.mul_add, Int.mul_add, Int.mul_sub]
  rw [show V*R*(L*Y) = L*R*(V*Y) by ac_rfl,
      show U*L*(R*Z) = L*R*(U*Z) by ac_rfl]
  omega

#print axioms unique_back
#print axioms pair_back
#print axioms nested
#print axioms offset_step
end CrossScale
