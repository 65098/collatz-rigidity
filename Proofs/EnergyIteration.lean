import TernaryEnergy

namespace TernaryEnergy
open OddCharge TripleAverage

-- Finite rational tables may be cleared with one common denominator.
def layer (f : Nat → Nat) (i : Nat) := Atom (3^i) f
def update (f g : Nat → Nat) :=
  ∀ u, 2*g (3*u+2) = g (6*u+4) + f (2*u+1)

theorem fromUpdate (n : Nat) (f g : Nat → Nat) (a : Atom n f) (b : Atom (3*n) g)
    (o : n%2=1) (h : update f g) :
    7*E g (3*(3*n)) ≤ 3*E f (3*n) := by
  apply contraction n o f g a b
  intro u
  have t := b.2.2 (2*u+1)
  rw [show 3*(2*u+1)+1=6*u+4 by omega,show 6*(2*u+1)+2=12*u+8 by omega] at t
  have := h u
  omega

theorem oddPower (i : Nat) : 3^i%2=1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.pow_succ];omega

theorem iterate (F : Nat → Nat → Nat) (k : Nat)
    (a : ∀ i≤k, layer (F i) i) (h : ∀ i<k, update (F i) (F (i+1))) :
    7^k * E (F k) (3*3^k) ≤ 3^k * E (F 0) 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have g := ih (fun i p => a i (by omega)) (fun i p => h i (by omega))
    have b := a (k+1) (Nat.le_refl _)
    unfold layer at b
    rw [Nat.pow_succ,Nat.mul_comm] at b
    have q := fromUpdate _ _ _ (a k (by omega)) b (oddPower k) (h k (by omega))
    rw [Nat.pow_succ,Nat.pow_succ, Nat.mul_comm (3^k) 3, Nat.mul_assoc (7^k) 7,
      Nat.mul_assoc 3 (3^k)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ q) (by
      rw [Nat.mul_left_comm (7^k) 3]; exact Nat.mul_le_mul_left 3 g)

theorem point (f : Nat → Nat) (n j : Nat) (p : j<n) : f j ^ 2 ≤ E f n := by
  unfold E
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bill]
    by_cases e : j=n
    · subst j; rw [Nat.pow_two]; exact Nat.le_add_left _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem atomBound (F : Nat → Nat → Nat) (k j : Nat)
    (a : ∀ i≤k, layer (F i) i) (h : ∀ i<k, update (F i) (F (i+1)))
    (p : j<3*3^k) :
    7^k * F k j ^ 2 ≤ 3^k * E (F 0) 3 :=
  Nat.le_trans (Nat.mul_le_mul_left _ (point _ _ _ p)) (iterate F k a h)

end TernaryEnergy
