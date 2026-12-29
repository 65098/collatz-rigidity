-- Lean 4.19 / 4.30-rc2.
import AdjacentSmall
namespace IslandHeight
open CrossScale Clock24 GateTest AdjacentSmall

theorem remain (x t h : Nat) (u : t≤h) : odds x h≤odds x t+(h-t) := by
  induction h with
  | zero => have : t=0 := by omega
            subst t;omega
  | succ h ih =>
    by_cases v : t=h+1
    · subst t;omega
    have := ih (by omega)
    rw [odds];omega

theorem floor {x h t : Nat} (l : 2^h≤x) (u : t≤h) : 2^odds x h≤run x t := by
  have q := Nat.pow_le_pow_right (by decide : 0<2) (remain x t h u)
  have a := OddCharge.ordered x t
  unfold OddCharge.base OddCharge.top at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
  calc
    _ ≤ 2^t*2^(odds x t+(h-t)) := Nat.mul_le_mul_left _ q
    _ = 2^odds x t*2^h := by rw [← Nat.pow_add,← Nat.pow_add,show t+(odds x t+(h-t))=odds x t+h by omega]
    _ ≤ 3^odds x t*x := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) l
    _ ≤ _ := a

theorem separate {b x y t : Nat} (g : 2^t≤b) (p : 2≤b)
    (l : b≤x) (r : x≤b+1) (v : b≤y) (d : odds x t<odds y t) :
    6*run x t ≤ 5*run y t := by
  have c := (AdjacentRectangle.box x t b (2^t) l r
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).2
  have a := OddCharge.ordered y t
  unfold OddCharge.base OddCharge.top at a
  have w := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) d) v
  rw [Nat.pow_succ',Nat.mul_assoc] at w
  have z := Nat.mul_le_mul_left (3^odds x t) (show 2*(b+(2^t+1))≤5*b by omega)
  rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 5] at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
  rw [Nat.mul_left_comm _ 6,Nat.mul_left_comm _ 5]
  omega

def Close (x t D : Nat) := run x t ≤ run (x+1) t+D ∧ run (x+1) t≤run x t+D

theorem cost {x h t D : Nat} (l : 2^h≤x) (p : 2≤x) (u : t≤h) (c : Close x t D)
    (e : odds x t≠odds (x+1) t) : 2^odds x h≤6*D := by
  have g := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) u) l
  have a := floor l u
  unfold Close at c
  rcases Nat.lt_or_gt_of_ne e with w|w
  · have := separate g p (Nat.le_refl _) (by omega) (by omega) w
    omega
  have := separate g p (by omega) (Nat.le_refl _) (Nat.le_refl _) w
  omega
#print axioms cost
end IslandHeight
