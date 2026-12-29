import Proofs.AnchorSpacing
import Proofs.OrbitBoundary
import PrimitiveRoots

namespace OrbitWindows
open OrbitAnchor OrbitBoundary GateTest PrimitiveRoots WordCover CrossScale

def Boundary (t : Nat) := Converges t ∧ ¬Converges (t+1)

def Zone (x D p t : Nat) :=
  2^(8*D)*(factor D p*(x-1)) ≤ 3^D*t ∧
  3^D*t < 2^(8*D)*(factor D p*(x+2))

theorem unique {x D p q t : Nat} (big : 4*3^D≤x) (l : p≤D) (r : q≤D)
    (a : Zone x D p t) (b : Zone x D q t) : p=q := by
  have no {i j : Nat} (v : j≤D) (hi : Zone x D i t) (hj : Zone x D j t)
      (h : factor D i < factor D j) : False := by
    have u := AnchorSpacing.separate big h (AnchorSpacing.bounds v).1
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt u)) hj.1) hi.2
  by_cases e : p=q
  · exact e
  exact False.elim ((Nat.lt_or_gt_of_ne (AnchorSpacing.distinct l r e)).elim
    (no r a b) (no l b a))

theorem place {N x y D p : Nat} (l : p≤D) (big : 4*3^D≤N)
    (lo : N≤x) (lt : x<y) (hi : y<2*N) (gap : y≤x+2)
    (u : x%3≠0) (v : y%3≠0) (c : Converges x) (bad : ¬Converges y) :
    ∃ t<2*(2^(8*D)*N), 2^(8*D)*N≤4*t ∧ Boundary t ∧ Zone x D p t := by
  obtain ⟨i,ci,ii,ib⟩ := normalized x D p u l
  obtain ⟨j,cj,ji,jb⟩ := normalized y D p v l
  have a := ci.mpr c
  have b : ¬Converges j := fun h => bad (cj.mp h)
  let R := factor D p*2^(8*D)
  have low : R*(x-1)≤3^D*i := by
    have pos : 0<x := by have := Nat.pow_pos (by decide : 0<3) (n:=D); omega
    have e : R*(x-1)+R=R*x := by rw [← Nat.mul_succ, show (x-1).succ=x by omega]
    unfold R at *
    omega
  have ij : i<j := by
    have w := Nat.mul_le_mul_left R lt
    rw [Nat.mul_succ] at w
    have ne : i≠j := by intro f;subst j;exact b a
    have le : i≤j := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=D))
      unfold R at w
      omega
    omega
  obtain ⟨t,il,jl,tc,tn⟩ := adjacent ij a b
  have lowt := Nat.le_trans low (Nat.mul_le_mul_left (3^D) il)
  have hight := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left jl
    (Nat.pow_pos (by decide : 0<3) (n:=D))) ji
  have f := AnchorSpacing.bounds l
  have pos : 0<3^D := Nat.pow_pos (by decide)
  refine ⟨t,?_,?_,⟨tc,tn⟩,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=3^D)
    apply Nat.lt_of_lt_of_le hight
    have w := Nat.mul_le_mul (Nat.mul_le_mul_right (2^(8*D)) f.1) (Nat.le_of_lt hi)
    exact Nat.le_trans w (by apply Nat.le_of_eq;ac_rfl)
  · apply Nat.le_of_mul_le_mul_left _ pos
    have w := Nat.mul_le_mul (Nat.mul_le_mul_right (2^(8*D)) (Nat.le_of_lt f.2))
      (show N≤2*(x-1) by omega)
    rw [← Nat.mul_assoc (3^D) (2^(8*D))]
    apply Nat.le_trans w
    unfold R at lowt
    have z := Nat.mul_le_mul_left 4 lowt
    rw [show (4:Nat)=2*2 by decide] at z ⊢
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans z (Nat.le_of_eq (by ac_rfl)))
  · unfold R at lowt
    rwa [Nat.mul_left_comm,← Nat.mul_assoc]
  · rw [Nat.mul_left_comm,← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le hight (Nat.mul_le_mul_left _ gap)

end OrbitWindows
