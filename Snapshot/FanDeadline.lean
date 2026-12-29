-- Lean 4.19 / 4.30-rc2. No external density input.
import FanActual
import EffectiveClear
namespace FanDeadline
open SpineFan FanActual EffectiveFee EffectiveScale ExitDeadline PrimitiveRoots

theorem normalize (d J m T l : Nat) (a : J≤l) (b : l≤d) :
    cost d J m T (2^l-1) (wide d l T) l ≤
      (4*T+1)*(T+1)*(88*m+2*l*(22+9*J))*(19^J*2^d) := by
  have z : 20^J* (9*J)≤9*J*(19^J*2^l) := by
    have u := Nat.pow_le_pow_left (by decide : 20≤19*2) J
    rw [Nat.mul_pow] at u
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans u
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) a)))
  unfold FanActual.cost wide ExitDeadline.budget
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_left z _))) _)
  rw [← Nat.add_mul 22,Nat.pow_succ 2 d,Nat.mul_add ((4*T+1)*(T+1)),Nat.add_mul _ _ (19^J*2^d)]
  apply Nat.add_le_add
  · rw [show 88=44*2 by decide];exact Nat.le_of_eq (by ac_rfl)
  · conv => rhs; rhs; rhs; rw [show 2^d=2^(d-l)*2^l by rw [← Nat.pow_add,Nat.sub_add_cancel b]]
    exact Nat.le_of_eq (by ac_rfl)

theorem cheap (d J m T l r : Nat) (base : 100≤r) (e : J=112*r) (a : J≤l) (b : l≤d)
    (high : d≤2^r) (u : m≤d) (v : T≤20*d) :
    2^(3*r)*cost d J m T (2^l-1) (wide d l T) l ≤20^J*2^d := by
  let A := 2^(r+10)
  have A0 : A=2^r*1024 := by unfold A;rw [Nat.pow_add]
  have t : 4*T+1≤A := by omega
  have x : T+1≤A := by omega
  have y : 88*m+2*l*(22+9*J)≤A*A := by
    have g := Nat.mul_le_mul (show 88*m+2*l≤A by omega) (show 22+9*J≤A by omega)
    rw [Nat.add_mul,Nat.mul_add (88*m)] at g
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (normalize d J m T l a b))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul t x) y)))
  have z : 2^(3*r)*(A*A*(A*A))≤2^(8*r) := by
    unfold A;simp only [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ z) (absorb r J e))

theorem moving {d r a : Nat} (p : 0<a) (base : 100≤r) (lo : 11200*r≤d) (hi : d≤2^r) :
    2^(3*r)*tally (fun i => High a (2^(5040*r)-1) (2^d+i)) (2^d)≤2^d := by
  let J := 112*r
  let l := 45*J
  let m := EffectiveScale.count d J
  let T := stop d J
  have f := fit (C:=1) (M:=1) base (by omega) (by omega) lo hi (rfl : J=112*r)
  have u : m≤d := by
    have s := f.depth
    have g := Nat.mul_le_mul_left m (show 1≤J-1 by unfold J;omega)
    rw [Nat.mul_one] at g
    unfold m at *;omega
  have v : T≤20*d := stopBound f.start (by omega)
  have z : 0<2^l := Nat.pow_pos (by decide)
  have h := Nat.pow_le_pow_right (by decide : 0<2) f.cut
  have y := actual a d J m T (2^l-1) (wide d l T) l p f.start f.depth f.time f.cap
    (by rw [Nat.sub_add_cancel z];exact h) f.size2 (by omega) (by unfold l;omega)
  have b := Nat.le_trans (Nat.mul_le_mul_left _ y)
    (cheap d J m T l r base rfl (by unfold l;omega) (by unfold l J;omega) hi u v)
  rw [Nat.mul_left_comm,show l=5040*r by unfold l J;omega] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide))
#print axioms moving
end FanDeadline
