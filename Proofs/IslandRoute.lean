import IslandSlope

namespace IslandRoute
open OrbitBirth PrimitiveRoots IslandSlope

def Route (h L E : Nat) (P : Nat → Nat) (Q : Nat → Prop) :=
  ∀ x, 2^(h+4) ≤ x → x < 2^(h+5) → Island x → ∃ y, Q y ∧ Link L E P y x

theorem dyadic {h b L E : Nat} {P : Nat → Nat} {Q : Nat → Prop}
    (pos : ∀ i<L, 0<P i ∧ P i≤2^b) (large : E≤2^h) (route : Route h L E P Q) :
    islands (2^(h+4)) ≤ L*(2*E+1)*tally (fun y => 2^h ≤ y ∧ Q y) (2^(h+(b+2))) := by
  have a : 2^(h+4) = 16*2^h := by rw [Nat.pow_add, Nat.mul_comm]
  have c : 2^(h+5) = 32*2^h := by rw [Nat.pow_add, Nat.mul_comm]
  have d : 2^(h+(b+2)) = 4*(2^b*2^h) := by
    rw [Nat.pow_add, Nat.pow_add, show 2^2=4 by decide]
    ac_rfl
  unfold Route at route
  rw [a,c] at route
  rw [a,d]
  exact IslandSlope.bound pos large route

theorem varying {H b : Nat} {L E : Nat → Nat} {P : Nat → Nat → Nat} {Q : Nat → Prop}
    (pos : ∀ h ≥ H, ∀ i < L h, 0 < P h i ∧ P h i ≤ 2^b)
    (large : ∀ h ≥ H, E h ≤ 2^h)
    (route : ∀ h ≥ H, Route h (L h) (E h) (P h) Q) :
    ∀ h ≥ H, islands (2^(h+4)) ≤
      L h*(2*E h+1)*tally (fun y => 2^h ≤ y ∧ Q y) (2^(h+(b+2))) :=
  fun h l => dyadic (pos h l) (large h l) (route h l)

theorem fixed {H b L E : Nat} {P : Nat → Nat} {Q : Nat → Prop}
    (pos : ∀ i<L, 0<P i ∧ P i≤2^b) (large : E≤2^H)
    (route : ∀ h ≥ H, Route h L E P Q) :
    ∀ h ≥ H, islands (2^(h+4)) ≤
      L*(2*E+1)*tally (fun y => 2^h ≤ y ∧ Q y) (2^(h+(b+2))) :=
  fun h l => dyadic pos (Nat.le_trans large (Nat.pow_le_pow_right (by decide) l)) (route h l)

end IslandRoute
