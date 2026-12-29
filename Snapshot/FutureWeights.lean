-- Lean 4.19 / 4.30-rc2. Normalized inverse weights, with one charge per distinct minimum.
import FutureMinima
namespace FutureWeights
open FutureMinima CrossScale Clock24 PrimitiveRoots OddCharge WordCover
open StableEntry Classical

def Charge (a R : Nat) (W : Nat → Nat) :=
  ∀ y, W y≠0 → Values a y ∧ W y*y≤R

theorem inverse {a R : Nat} {W : Nat → Nat}
    (h : ∀ y, W y≠0 → Values a y ∧ ∃ t, W y*top y t≤R*3^(odds y t)) :
    Charge a R W := by
  intro y g
  obtain ⟨f,t,b⟩ := h y g
  have u := Nat.le_trans (Nat.mul_le_mul_left (W y) (ordered y t)) b
  unfold base at u
  rw [Nat.mul_comm (3^_) y,← Nat.mul_assoc] at u
  exact ⟨f,Nat.le_of_mul_le_mul_right u (Nat.pow_pos (by decide))⟩

theorem shell {a R : Nat} {W : Nat → Nat} (p : 0<a) (h : Charge a R W)
    (d r : Nat) (l : 16384*r≤d+1) (b : d+1<16384*(r+1)) :
    2^r*bill W (2^(d+1)) ≤ 2^r*bill W (2^d)+782048*R := by
  let V := fun y => if 2^d≤y then W y else 0
  have u : 2^d*bill V (2^(d+1)) ≤ R*tally (Values a) (2^(d+1)) := by
    unfold tally
    rw [← TripleAverage.scale,← TripleAverage.scale]
    apply HubVariance.mono
    intro y _
    unfold V
    split
    next g =>
      by_cases e : W y=0
      · simp [e]
      obtain ⟨w,c⟩ := h y e
      rw [bit,if_pos w,Nat.mul_one,Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left _ g) c
    · simp
  have x : 2^r*bill V (2^(d+1))≤782048*R := by
    have t := Nat.mul_le_mul_left (2^r) u
    rw [Nat.mul_left_comm,Nat.mul_left_comm (2^r) R] at t
    have z := Nat.le_trans t (Nat.mul_le_mul_left R (sparse a (d+1) r p l b))
    rw [Nat.pow_succ,← Nat.mul_assoc 391024,Nat.mul_right_comm 391024,
      Nat.mul_comm (391024*2),Nat.mul_left_comm R,Nat.mul_comm R] at z
    exact Nat.le_of_mul_le_mul_left z (Nat.pow_pos (by decide))
  have c : bill W (2^(d+1))≤bill W (2^d)+bill V (2^(d+1)) := by
    have f (n : Nat) : bill W (2^d+n)≤bill W (2^d)+bill V (2^d+n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← Nat.add_assoc,bill,bill]
        have y : V (2^d+n)=W (2^d+n) := if_pos (by omega)
        rw [y];omega
    rw [Nat.pow_succ,Nat.mul_two]
    exact f _
  have := Nat.mul_le_mul_left (2^r) c
  rw [Nat.mul_add] at this
  omega

-- A finite arbitrary upper cutoff. The result is independent of its value.
theorem tail {a R : Nat} {W : Nat → Nat} (p : 0<a) (h : Charge a R W)
    (r n : Nat) :
    2^r*bill W (2^(16384*(r+n))) ≤ 2^r*bill W (2^(16384*r)) + 25626148864*R := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have block (j : Nat) (l : j≤16384) :
        2^r*bill W (2^(16384*r+j))≤2^r*bill W (2^(16384*r))+j*(782048*R) := by
      induction j with
      | zero => simp
      | succ j hj =>
        have f := hj (by omega)
        rw [Nat.succ_mul j]
        by_cases e : 16384*r+j+1<16384*(r+1)
        · have v := shell p h (16384*r+j) r (by omega) e
          rw [← Nat.add_assoc];omega
        · have v := shell p h (16384*r+j) (r+1) (by omega) (by omega)
          rw [Nat.pow_succ,Nat.mul_right_comm,Nat.mul_right_comm (2^r) 2] at v
          rw [← Nat.add_assoc];omega
    have b := block 16384 (Nat.le_refl _)
    have z := ih (r+1)
    rw [show r+1+n=r+(n+1) by omega,Nat.mul_add 16384 r 1,Nat.mul_one,
      Nat.pow_succ 2 r,Nat.mul_right_comm,Nat.mul_right_comm (2^r) 2] at z
    omega
#print axioms inverse
#print axioms tail
end FutureWeights

namespace FutureWeights
open StableEntry FutureMinima OddCharge Classical
theorem guardedTotal {a R : Nat} {W : Nat → Nat} (p : 0<a) (g : Guard a a)
    (h : Charge a R W) (r N : Nat) (lo : 2^(16384*r)≤a) :
    2^r*bill W N≤25626148864*R := by
  have z : bill W (2^(16384*r))=0 := by
    apply Eq.trans _ (Competition.empty (2^(16384*r)))
    apply Competition.sumEq
    intro i b
    exact Classical.byContradiction (fun e => Nat.not_lt_of_ge
      (Nat.le_trans lo (guarded g (h _ e).1)) b)
  have m (n : Nat) (l : N≤n) : bill W N≤bill W n := by
    induction n with
    | zero => rw [show N=0 by omega];exact Nat.le_refl _
    | succ n ih =>
      by_cases b : N=n+1
      · rw [b];exact Nat.le_refl _
      · rw [bill];exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
  have t := tail p h r N
  rw [z,Nat.mul_zero,Nat.zero_add] at t
  have v := Nat.lt_two_pow_self (n:=16384*(r+N))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (m _ (by omega))) t
#print axioms guardedTotal
end FutureWeights
