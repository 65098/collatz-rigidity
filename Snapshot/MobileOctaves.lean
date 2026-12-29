-- Lean 4.19.0. Cross-threshold costs without a probability hypothesis.
import FloorVisits
import ForkCollision
namespace MobileOctaves
open FloorVisits CrossScale Clock24 OddCharge

def fee (R B u : Nat) := if B<u then B*R/u+1 else 0

theorem pay {x B t z : Nat} (g : Landing B x z t) (R : Nat) :
    B*R*loss x t ≤ bill (fun i => fee R B (run x i)) t * top x t := by
  apply OddCharge.upper
  intro i l _
  have h := g.2.2 i l
  unfold fee
  rw [if_pos h]
  have p := Nat.div_add_mod (B*R) (run x i)
  have m := Nat.mod_lt (B*R) (show 0<run x i by omega)
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (show run x i ≤ 3*run x i+1 by omega))
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (B*R/run x i) (run x i)]
  omega

theorem geom (u L : Nat) :
    bill (fun j => if 2^j<u then 2^j else 0) L ≤ 2*u ∧
    bill (fun j => if 2^j<u then 2^j else 0) L < 2^L := by
  induction L with
  | zero => simp [bill]
  | succ L ih =>
    rw [bill,Nat.pow_succ]
    split <;> omega

theorem row (R u L : Nat) : bill (fun j => fee R (2^j) u) L ≤ 2*R+L := by
  have h (n : Nat) :
      u * bill (fun j => fee R (2^j) u) n ≤
      R * bill (fun j => if 2^j<u then 2^j else 0) n + u*n := by
    induction n with
    | zero => simp [bill]
    | succ n ih =>
      rw [bill,bill,Nat.mul_add,Nat.mul_add,Nat.mul_succ u n]
      unfold fee
      split
      · have := Nat.mul_div_le (2^n*R) u
        rw [Nat.mul_add u _ 1,Nat.mul_one,Nat.mul_comm R (2^n)]
        unfold fee at ih
        omega
      · unfold fee at ih
        simp only [Nat.mul_zero];omega
  by_cases p : u=0
  · subst u
    simp [fee,Competition.empty]
  have l := Nat.mul_le_mul_left R (geom u L).1
  apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
  rw [Nat.mul_add,show u*(2*R)=R*(2*u) by ac_rfl]
  have := h L
  omega

theorem aggregate (R x n L : Nat) :
    bill (fun j => bill (fun i => fee R (2^j) (run x i)) n) L ≤ (2*R+L)*n := by
  rw [TripleAverage.swap (fun j i => fee R (2^j) (run x i))]
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    rw [bill,Nat.mul_succ]
    exact Nat.add_le_add ih (row _ _ _)
#print axioms pay
#print axioms aggregate
end MobileOctaves
