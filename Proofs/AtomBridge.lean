import Proofs.ClockTransfer
import Proofs.EnergyIteration

namespace Competition
open OddCharge TripleAverage

theorem atomZero (Y a D : Nat) : atom Y 0 a D = 2^D := by
  unfold atom
  have h (t : Nat) : 2^(D-t) * exactCount Y 0 a t = if t=0 then 2^(D-t) else 0 := by
    by_cases p : t=0 <;> simp [exactCount,p]
  simp only [h]
  rw [single _ 0 (fun t => 2^(D-t)),if_pos (by omega),Nat.sub_zero]

theorem atomStep (Y n a D : Nat) (cap : 2^(D+1)*a<Y) :
    atom Y (n+1) a (D+1) = atom Y (n+1) (2*a) D +
      (if a%3=2 then atom Y n (prev a) D else 0) := by
  let f := fun t => 2^(D+1-t)*exactCount Y (n+1) a t
  have r (j : Nat) : bill f (j+1) = bill (fun i => f (i+1)) j := by
    induction j with
    | zero => simp [bill,f,zeroTime]
    | succ j ih => rw [bill,ih,bill]
  change bill f (D+1+1) = _
  rw [r]
  have z : (if a%3=2 then atom Y n (prev a) D else 0) =
      bill (fun t => if a%3=2 then 2^(D-t)*exactCount Y n (prev a) t else 0) (D+1) := by
    by_cases h : a%3=2 <;> simp [h,atom,empty]
  rw [z,atom,← TripleAverage.add]
  apply sumEq
  intro t ht
  have p := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<2)
    (show t+1≤D+1 by omega))
  unfold f
  rw [lastStep _ _ _ _ (Nat.lt_of_le_of_lt p cap),Nat.mul_add]
  by_cases h : a%3=2 <;> simp [h]

-- A finite sequence of tables with a common scaling factor C.
def Tables (F : Nat → Nat → Nat) (C k : Nat) :=
  (∀ a, F 0 a=C) ∧ ∀ n<k, ∀ a, 2*F (n+1) a = F (n+1) (2*a) +
    (if a%3=2 then F n (prev a) else 0)

theorem atomDom (F : Nat → Nat → Nat) (C k : Nat) (h : Tables F C k)
    (Y n a D : Nat) (l : n≤k) (cap : 2^D*a<Y) :
    C * atom Y n a D ≤ 2^D * F n a := by
  induction D generalizing n a with
  | zero =>
    cases n with
    | zero => simp [atomZero,h.1]
    | succ n => simp [atom,bill,zeroTime]
  | succ D ih =>
    cases n with
    | zero => simp [atomZero,h.1,Nat.mul_comm]
    | succ n =>
      rw [atomStep _ _ _ _ cap,Nat.mul_add,Nat.pow_succ,Nat.mul_assoc,h.2 n l,Nat.mul_add]
      rw [Nat.pow_succ,Nat.mul_assoc] at cap
      apply Nat.add_le_add (ih _ _ l cap)
      split
      · exact ih _ _ (by omega) (Nat.lt_of_le_of_lt
          (Nat.mul_le_mul_left _ (show prev a≤2*a by unfold prev;omega)) cap)
      · simp

theorem tableEnergy (F : Nat → Nat → Nat) (C k : Nat) (h : Tables F C (k+1))
    (layers : ∀ i≤k, TernaryEnergy.layer (F (i+1)) i) :
    7^k*TernaryEnergy.E (F (k+1)) (3*3^k) ≤ 3^k*TernaryEnergy.E (F 1) 3 := by
  apply TernaryEnergy.iterate (fun i => F (i+1)) k layers
  intro i hi u
  have r := h.2 (i+1) (by omega) (3*u+2)
  rw [if_pos (by omega),show prev (3*u+2)=2*u+1 by unfold prev;omega,
      show 2*(3*u+2)=6*u+4 by omega] at r
  exact r

theorem cutEnergy (F : Nat → Nat → Nat) (C k : Nat) (h : Tables F C (k+1))
    (layers : ∀ i≤k, TernaryEnergy.layer (F (i+1)) i)
    (Y D : Nat) (cap : 2^D*(3*3^k)≤Y) :
    7^k * (C^2 * TernaryEnergy.E (fun a => atom Y (k+1) a D) (3*3^k)) ≤
      (2^D)^2 * (3^k*TernaryEnergy.E (F 1) 3) := by
  have u : C^2 * TernaryEnergy.E (fun a => atom Y (k+1) a D) (3*3^k) ≤
      (2^D)^2 * TernaryEnergy.E (F (k+1)) (3*3^k) := by
    unfold TernaryEnergy.E
    rw [← scale,← scale]
    apply HubVariance.mono
    intro i hi
    have p := atomDom F C _ h Y _ i D (Nat.le_refl _) (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left hi (Nat.pow_pos (by decide : 0<2))) cap)
    have r := Nat.pow_le_pow_left p 2
    rw [Nat.mul_pow,Nat.mul_pow] at r
    simpa only [Nat.pow_two,TernaryEnergy.sq] using r
  apply Nat.le_trans (Nat.mul_le_mul_left _ u)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (tableEnergy F C k h layers)

end Competition
