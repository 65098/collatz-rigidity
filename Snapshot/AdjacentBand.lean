-- Lean 4.19 / 4.30.0-rc2. Inclusive time band and arbitrary independent extra steps.
import AdjacentRectangle
namespace AdjacentBand
open CrossScale Clock24 GateTest

theorem upper (x j : Nat) (p : 0<x) : run x j≤2^j*x := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    have f := pos x j p
    rw [run,Nat.pow_succ',Nat.mul_assoc]
    unfold T;split <;> omega

theorem lower (x j : Nat) : x≤2^j*run x j :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<3))) (OddCharge.ordered x j)

theorem ratio {b x y t r : Nat} (l : 2^t≤b) (p : b≤x) (q : x≤b+1) (v : b≤y)
    (g : odds x t+(r+1)≤odds y t) : 3^r*run x t≤run y t := by
  have u : 0<b := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) l
  have c := (AdjacentRectangle.box _ _ _ (2^t) p q (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).2
  have a := Nat.le_trans c (Nat.mul_le_mul_left _ (show b+(2^t+1)≤3*b by omega))
  have f := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<3) g)
  rw [Nat.pow_add,Nat.pow_succ 3 r] at f
  have w := Nat.le_trans f (Nat.le_trans (Nat.mul_le_mul_left _ v) (OddCharge.ordered y t))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
  rw [Nat.mul_left_comm (2^t) (3^r)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  apply Nat.le_trans _ w
  exact Nat.le_of_eq (by ac_rfl)

theorem skew {b x y t r i j : Nat} (l : 2^t≤b) (p : b≤x) (q : x≤b+1) (v : b≤y)
    (g : odds x t+(r+(i+j)+1)≤odds y t) :
    3^r*run x (t+i)≤run y (t+j) := by
  have c := ratio l p q v g
  have z : 0<x := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_trans l p)
  have u := upper (run x t) i (pos x t z)
  have a := Nat.pow_le_pow_left (by decide : 2≤3) (i+j)
  rw [Nat.pow_add] at c
  rw [Nat.pow_add 2] at a
  rw [shifted,shifted y]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  apply Nat.le_trans _ (lower (run y t) j)
  apply Nat.le_trans _ c
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (3^r) a))
  exact Nat.le_of_eq (by ac_rfl)
#print axioms ratio
#print axioms skew
end AdjacentBand
