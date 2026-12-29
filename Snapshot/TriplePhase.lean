import LandingLift
namespace TriplePhase
open LandingLift CrossScale Clock24 OddCharge PhaseFork LandingSpread

theorem size (k x : Nat) : 4^k*x≤lift k x ∧ lift k x+1≤4^k*(x+1) := by
  induction k with
  | zero => simp [lift]
  | succ k ih =>
    rw [lift,Nat.pow_succ,Nat.mul_comm (4^k) 4,Nat.mul_assoc,Nat.mul_assoc]
    unfold SiblingHub.S
    omega

def Outside (x y z k r : Nat) :=
  ∀ u v, 0<u → 0<v → ∀ i j p q,
  ¬(Edge x (2*k+2) i z (2*(k+1)+2) p r u v ∧
    Edge y (2*k+2) j z (2*(k+1)+2) q r u v)

theorem phase (l a b q d k r : Nat) (ha : a<l) (hq : 0<b*q ∧ b*q<5*l) (hd : d<l)
    (pr : 0<r) (hr : r≤l) (window : 3*l ≤ r*(b*q) ∧ r*(b*q) ≤ 4*l) :
    Outside (lift k (X l a)) (lift k (Y l a b q)) (SiblingHub.S (lift k (W l a d))) k r := by
  obtain ⟨e,_,_,cx,cy,_,cz,px,py,_⟩ := geometry l a b q d k ha hq hd
  have gx : Prefix (lift k (X l a)) (2*k+2) (M l) 1 :=
    ⟨by omega,fun s h _ => cx.2.2 s h⟩
  have gy : Prefix (lift k (Y l a b q)) (2*k+2) (M l) 1 :=
    ⟨by omega,fun s h _ => cy.2.2 s h⟩
  obtain ⟨f,g⟩ := size k (X l a)
  have i := Nat.mul_le_mul_left (4^k) (show X l a+1 ≤ 16*r*step l b q by unfold X step;rw [Nat.mul_assoc 16,Nat.mul_left_comm r 48];omega)
  have j := Nat.mul_le_mul_left (4^k) (show 4*r*step l b q ≤ X l a by unfold X step;rw [Nat.mul_assoc 4,Nat.mul_left_comm r 48];omega)
  rw [Nat.mul_left_comm (4^k) (16*r)] at i
  rw [Nat.mul_left_comm (4^k) (4*r)] at j
  intro u v pu pv m n p t pair
  apply jointFork (lift k (X l a)) (lift k (Y l a b q)) (SiblingHub.S (lift k (W l a d))) _ _ _ _ _ _ _ r u v (M l) 1
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (cx.2.2 0 (by omega)))
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (cz.2.2 0 (by omega)))
    pu pv pr _ _ _ gx gy (by unfold M;omega) pair.1 pair.2
  · omega
  · rw [e,Nat.add_sub_cancel_left];omega
  · rw [e,Nat.add_sub_cancel_left];omega
#print axioms phase
end TriplePhase
