-- Lean 4.19.0. SharedGate + ForwardFloors. No external density imports.
import SharedGate
import ForwardFloors
namespace GatePacking
open SharedGate CrossScale Clock24 OddCharge PrimitiveRoots FloorVisits FloorUnion
open FloorBand ForwardFloors WordCover Classical

def Slot (B u t q x : Nat) :=
  Link B x u ∧ odds x t=q ∧ ∃ z, Landing B x z t

theorem width (B u t q N W : Nat) (s : q*N<(3*B+4)*W) :
    tally (Slot B u t q) N ≤ W := by
  by_cases h : ∃ x, Slot B u t q x
  · obtain ⟨x,⟨a,k,z,p⟩,l⟩ := least h
    unfold tally
    apply FloorUnion.cover _ (fun r y => y=x+r)
    · intro y b c
      have f := l y c
      obtain ⟨g,e,v,r⟩ := c
      have d := common a g p r
      have j := ForkCollision.separation (p.1.trans (d.trans r.1.symm))
        (k.trans e.symm) (M:=B) (fun i m _ => p.2.2 i m)
      rw [k] at j
      have := Nat.mul_le_mul_left q (Nat.le_of_lt b)
      have m : y<x+W := by
        apply Nat.lt_of_mul_lt_mul_left (a:=3*B+4)
        rw [Nat.mul_add];omega
      exact ⟨y-x,by omega,by omega⟩
    · intros;omega
  · have g (x : Nat) : ¬Slot B u t q x := fun p => h ⟨x,p⟩
    simp only [tally,bit,if_neg (g _),Competition.empty,Nat.zero_le]

theorem union (P : Nat → Prop) (D : Nat → Nat → Prop) (N m w : Nat)
    (b : ∀ i<N, P i → ∃ j<m, D j i)
    (a : ∀ j<m, tally (D j) N ≤ w) : tally P N ≤ w*m := by
  have f (k : Nat) : tally (fun _ => True) k=k := by
    unfold tally
    induction k with
    | zero => rfl
    | succ k ih => rw [bill,ih];simp [bit]
  conv => rhs; rhs; rw [← f m]
  apply sumCover _ _ D
  · intro i l h
    obtain ⟨j,v,u⟩ := b i l h
    exact ⟨j,v,trivial,u⟩
  · exact fun j l _ => a j l

def Charged (B n u x : Nat) := Link B x u ∧ run x n ≤ B

theorem one (B n N W u : Nat) (s : n*N<(3*B+4)*W) :
    tally (Charged B n u) N ≤ W*(n+1)*(n+1) := by
  apply union _ (fun t x => Link B x u ∧ ∃ z, Landing B x z t)
  · rintro x _ ⟨g,p⟩
    obtain ⟨t,h,l⟩ := least (P:=fun t => run x t≤B) ⟨n,p⟩
    have := l n p
    exact ⟨t,by omega,g,run x t,rfl,h,fun i b => Nat.lt_of_not_ge (fun r => Nat.not_le_of_gt b (l i r))⟩
  · intro t h
    apply union _ (Slot B u t)
    · rintro x _ ⟨g,p⟩
      have := Competition.oddsBound x t
      exact ⟨odds x t,by omega,g,rfl,p⟩
    · intro q l
      exact width _ _ _ _ _ _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right N (by omega)) s)

def Linked (B m : Nat) (U : Nat → Nat) (x : Nat) :=
  ∃ j<m, Link B x (U j)

theorem packing (d k B W m : Nat) (U : Nat → Nat) (p : 9*k≤d)
    (large : radius d k≤B+1) (s : 9*k*2^d < (3*B+4)*W) :
    20^k*tally (Linked B m U) (2^d) ≤
    22*(19^k*2^d)+20^k*(W*(9*k+1)*(9*k+1)*m) := by
  let Q := fun x => ¬Core (radius d k) (9*k) x
  let P := fun x => ∃ j<m, Charged B (9*k) (U j) x
  have b : tally P (2^d) ≤ W*(9*k+1)*(9*k+1)*m := by
    apply union _ (fun j => Charged B (9*k) (U j))
    · exact fun _ _ h => h
    · exact fun j _ => one _ _ _ _ _ s
  have r : tally (Linked B m U) (2^d) ≤ tally Q (2^d)+tally P (2^d) := by
    unfold tally; rw [← TripleAverage.add]
    apply HubVariance.mono
    intro x _
    by_cases t : Q x
    · unfold bit;rw [if_pos t];split <;> omega
    by_cases e : Linked B m U x
    · have c : Core (radius d k) (9*k) x := Classical.byContradiction t
      obtain ⟨j,l,g⟩ := e
      have h : P x := ⟨j,l,g,by have := c.2;omega⟩
      unfold bit; rw [if_pos h];split <;> omega
    · simp [bit,e]
  have z := Nat.mul_le_mul_left (20^k) r
  rw [Nat.mul_add] at z
  exact Nat.le_trans z (Nat.add_le_add (prefLoss k d p) (Nat.mul_le_mul_left _ b))
#print axioms packing
end GatePacking
