-- Lean 4.19.0. Depends on MobileTail (primitiveClock) and ForwardFloors (uniform).
import MobileTail
import ForwardFloors
namespace SharedFloors
open PrimitiveRoots PrimitiveTail ForwardFloors MobileTail FloorUnion FloorVisits
open CrossScale Clock24 OddCharge WordCover FloorRoot Classical

def Spoil (l H D m z : Nat) :=
  ∃ u<2^l, Miss D l 0 m u ∧ ∃ i<H, run u i=z

theorem images (l H D m : Nat) (g : 378*(D+m)≤l) :
    2^D*tally (Spoil l H D m) (2^l) ≤ H*(44*2^l) := by
  have a : tally (Spoil l H D m) (2^l) ≤ H*tally (Miss D l 0 m) (2^l) := by
    apply sumCover _ _ (fun u z => ∃ i<H, run u i=z)
    · exact fun _ _ p => p
    · intro u _ _
      apply cover _ (fun i z => run u i=z)
      · exact fun _ _ p => p
      · intro _ _ _ _ _ _ a b;exact a.symm.trans b
  have b := Nat.mul_le_mul_left (2^D) a
  rw [Nat.mul_left_comm] at b
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (uniform D l 0 m (by unfold depth;omega)))

def Fault (B n N l k D m i : Nat) :=
  ∃ z, Arrive B n N z i ∧ (Long (2^l) (9*k) z ∨ Spoil l (9*k) D m z)

theorem joint (B n N W l k D m : Nat) (cap : 2*n≤B) (size : n*(2*N)<B*W)
    (level : B<2^l) (h : 9*k≤l) (g : 378*(D+m)≤l) :
    (20^k*2^D)*tally (Fault B n N l k D m) N ≤
    (2*W*(n+1))*(2^D*(22*(9*k+1)*(19^k*2^l))+20^k*((9*k)*(44*2^l))) := by
  let Q := fun z => Long (2^l) (9*k) z ∨ Spoil l (9*k) D m z
  have a : tally (Fault B n N l k D m) N ≤ (2*W*(n+1))*tally Q (2^l) := by
    apply sumCover _ _ (Arrive B n N)
    · rintro i _ ⟨z,e,b⟩
      obtain ⟨t,p,r⟩ := e
      exact ⟨z,Nat.lt_of_le_of_lt r.2.1 level,b,t,p,r⟩
    · exact fun _ _ _ => perTarget _ _ _ _ _ cap size
  have b : tally Q (2^l) ≤ tally (Long (2^l) (9*k)) (2^l)+
      tally (Spoil l (9*k) D m) (2^l) := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro z _
    unfold Q bit
    split
    next p => rcases p with h1|h2
              · rw [if_pos h1];omega
              · rw [if_pos h2];omega
    · omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  rw [Nat.mul_add,Nat.mul_comm (20^k) (2^D),Nat.mul_assoc,Nat.mul_comm (2^D) (20^k),
    Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (late l k h))
    (Nat.mul_le_mul_left _ (images l _ D m g))

theorem allAncestors {B n N l k D m i z : Nat}
    (level : B<2^l) (f : ¬Fault B n N l k D m i) (e : Arrive B n N z i)
    {u r : Nat} (v : u≤z) (p : u%3≠0) (w : run u r=z) :
    r<9*k ∧ Falling D m u := by
  obtain ⟨t,s,j⟩ := e
  have b := Nat.lt_of_le_of_lt (Nat.le_trans v j.2.1) level
  have h : r<9*k := Nat.lt_of_not_ge fun a =>
    f ⟨z,⟨t,s,j⟩,.inl ⟨u,b,r,a,w⟩⟩
  exact ⟨h,falls (d:=l) (fun a => f ⟨z,⟨t,s,j⟩,.inr ⟨u,b,a,r,h,w⟩⟩) p⟩

theorem clock {B n N l k D m i z a t K : Nat}
    (level : B<2^l) (f : ¬Fault B n N l k D m i) (e : Arrive B n N z i)
    (root : Minimum a) (unit : z%3≠0) (high : 2^(9*k)*a<z)
    (land : Landing a z a t) (count : odds z t=K) :
    ∃ u r, Primitive u ∧ Falling D m u ∧ u≤z ∧ r<9*k ∧ run u r=z ∧
      z≤2^(9*k)*u ∧ Landing a u a (r+t) ∧ K≤odds u (r+t) ∧ odds u (r+t)≤K+9*k := by
  have sh : ∀ u≤z, ∀ r, run u r=z → r≤9*k := by
    intro u v r w
    obtain ⟨j,s,p⟩ := e
    have b := Nat.lt_of_le_of_lt (Nat.le_trans v p.2.1) level
    exact Nat.le_of_not_lt fun h => f ⟨z,⟨j,s,p⟩,.inl ⟨u,b,r,Nat.le_of_lt h,w⟩⟩
  obtain ⟨u,r,b,v,_,w,q⟩ := primitiveClock root unit high land count sh
  have y := allAncestors level f e v b.1.2.1 w
  exact ⟨u,r,b,y.2,v,y.1,w,q⟩
#print axioms joint
#print axioms allAncestors
#print axioms clock
end SharedFloors
