-- Lean 4.19 / 4.30.0-rc2. Fixed first target a, not a union of classes.
-- Finite counting specializes the argument in PrimitiveRoots to Hits a.
import ForwardFloors
import FloorRoot
namespace StableBasin
open FloorUnion FloorBand FloorVisits OddCharge CrossScale Clock24 GateTest FoldShell WordCover
open PrimitiveRoots FloorRoot Classical

def Live (a x : Nat) := Hits a x ∧ x%3≠0
def Base (a x : Nat) := Hits a x ∧ MinimalUnit x

theorem first {x a r u z : Nat} (m : Hits a x) (e : x=2^r*u)
    (step : T u=z) (large : 2^r*a<x) : Hits a z := by
  obtain ⟨t,p⟩ := m
  have g : r<t := by
    apply Nat.lt_of_not_ge
    intro q
    have l : run x t=2^(r-t)*u := by
      rw [e,show 2^r*u=2^t*(2^(r-t)*u) by rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le q],
        PrimitiveRoots.halve]
    have h := Nat.le_mul_of_pos_left u (Nat.pow_pos (by decide : 0<2) : 0<2^(r-t))
    rw [e] at large
    have := Nat.lt_of_mul_lt_mul_left large
    omega
  have w : run x (r+1)=z := by rw [run,e,PrimitiveRoots.halve,step]
  exact ⟨t-(r+1),by rw [← w,← shifted,Nat.add_sub_of_le g,p]⟩

theorem underlying (a Y n N : Nat) :
    tally (fun x => Live a x ∧ Core Y n x) N ≤ n*tally (Base a) N := by
  apply sumCover _ _ (fun j i => Hit Y n j i)
  · rintro i t ⟨⟨⟨r,e⟩,unit⟩,g⟩
    obtain ⟨j,⟨v,b,w⟩,m⟩ := least (P:=fun y => y%3≠0 ∧ ∃ k, run y k=i) ⟨i,unit,0,rfl⟩
    have l := m i ⟨unit,0,rfl⟩
    refine ⟨j,by omega,⟨⟨b+r,by rw [shifted,w,e]⟩,v,?_⟩,g,b,w⟩
    intro y s p q
    exact m y ⟨p,s+b,by rw [shifted,q,w]⟩
  · intro j _ _
    simpa [tally] using visits Y n j 0 N
theorem toUnits (a d r : Nat) (large : 2^r*a<2^d) (h : r≤d) :
    sum (indicator a) (2^d) (2^d) ≤ r*tally (Live a) (2^(d+2)) + 2^(d+1-r) := by
  let P := fun i => indicator a (2^d+i)=1 ∧ ∃ z, MapsTo r z (2^d+i)
  let Q := fun i => ∃ u, 2^d+i=2^r*u
  have splitCost : sum (indicator a) (2^d) (2^d) ≤ tally P (2^d) + tally Q (2^d) := by
    unfold tally sum
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    have l : indicator a (2^d+i)≤1 := by unfold indicator bit;split <;> omega
    by_cases t : indicator a (2^d+i)=1
    · rcases strip r (2^d+i) with e|e
      · have v : P i := ⟨t,e⟩
        rw [show bit (P i)=1 by simp [bit,v]];omega
      · have v : Q i := e
        rw [show bit (Q i)=1 by simp [bit,v]];omega
    · omega
  apply Nat.le_trans splitCost
  apply Nat.add_le_add
  · apply sumCover _ _ (fun j i => MapsTo r j (2^d+i))
    · intro i b g
      obtain ⟨v,z,l,lr,u,e,o,t⟩ := g
      have m := Nat.le_mul_of_pos_left u (Nat.pow_pos (by decide : 0<2) : 0<2^l)
      have j : z=(3*u+1)/2 := by rw [← t];simp [T,o]
      have h0 : Hits a (2^d+i) := by
        apply Classical.byContradiction
        intro no
        simp [indicator,bit,no] at v
      have l0 := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt lr))
      refine ⟨z,by rw [Nat.pow_succ,Nat.pow_succ];omega,⟨first h0 e t (by omega),by omega⟩,l,lr,u,e,o,t⟩
    · intro j _ _
      apply cover _ (fun i x => ∃ v, 2^d+x=2^i*v ∧ v%2=1 ∧ T v=j)
      · exact fun _ _ e => e
      · rintro i _ x _ y _ ⟨v,e,o,g⟩ ⟨w,f,p,t⟩
        simp [T,o,p] at g t
        have : v=w := by omega
        subst w;omega
  · apply cover _ (fun u i => 2^d+i=2^r*u)
    · rintro i l ⟨u,e⟩
      refine ⟨u,?_,e⟩
      apply Nat.lt_of_mul_lt_mul_left (a:=2^r)
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.pow_succ];omega
    · intro j _ i _ k _ a b;omega

theorem many (root c d : Nat) (p : 9*steps c≤d)
    (h : 2^d≤c*tally (Live root) (2^d)) :
    2^d ≤ (2*c*(9*steps c))*tally (Base root) (2^d) := by
  let k := steps c
  let Y := radius d k
  let E := fun x => ¬Core Y (9*k) x
  have t : 4*c*tally E (2^d) ≤ 2^d := by
    have a := Nat.mul_le_mul_right (2^d) (decay k)
    have b := Nat.mul_le_mul_left (4*c) (prefLoss k d p)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<20) : 0<20^k)
    rw [Nat.mul_left_comm]
    apply Nat.le_trans b
    rw [← Nat.mul_assoc (4*c)]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<19)
    rw [← Nat.mul_assoc 19,← Nat.mul_assoc 19,← Nat.mul_assoc 19 (20^k)]
    apply Nat.le_trans _ a
    rw [Nat.mul_assoc (k+19)]
    apply Nat.mul_le_mul_right
    unfold k steps;omega
  have a : tally (Live root) (2^d) ≤ 9*k*tally (Base root) (2^d) + tally E (2^d) := by
    apply Nat.le_trans _ (Nat.add_le_add_right (underlying root Y (9*k) (2^d)) _)
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    unfold E
    by_cases e : Core Y (9*k) i <;> by_cases z : Live root i <;> simp [bit,e,z]
  have b := Nat.mul_le_mul_left c a
  rw [Nat.mul_add,← Nat.mul_assoc] at b
  rw [Nat.mul_assoc] at t
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2]
  change 2^d ≤ 2*(c*(9*k)*tally (Base root) (2^d))
  omega




theorem force (root c d : Nat) (large : 2^(4*c)*root<2^d) (h : 2^d≤c*sum (indicator root) (2^d) (2^d))
    (u : 4*c≤d) (p : 9*steps (factor c)≤d+2) :
    2^(d+2) ≤ coeff c*tally (Base root) (2^(d+2)) := by
  apply many root (factor c) (d+2) p
  have a := Nat.mul_le_mul_left c (toUnits root d (4*c) large u)
  have b := Nat.mul_le_mul_right (2^(d+1-4*c)) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=4*c)))
  rw [← Nat.pow_add,Nat.add_sub_of_le (by omega),Nat.pow_succ] at b
  rw [Nat.mul_add,← Nat.mul_assoc] at a
  rw [Nat.mul_assoc] at b
  unfold factor
  rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc 8,Nat.mul_assoc 8]
  rw [show 2^(d+2)=2^d*2*2 by rw [Nat.pow_succ,Nat.pow_succ]] at a
  omega

#print axioms force
end StableBasin
