-- Lean 4.19 / 4.30.0-rc2. Forward changes, phase shifts, and other clock offsets.
import AdjacentLagExact
namespace AdjacentLagBudget
open AdjacentLagWindow AdjacentLagExact CrossScale Clock24 GateTest WordCover
open PrimitiveRoots OddCharge Classical

def Front (x : Nat) := Converges x ∧ ¬Converges (x+1)
def Open (d x : Nat) := run x d≠run (x+1) d
def Bridge (d x : Nat) := ∃ i≤d, ∃ j≤d+1, run x i=run (x+1) j
def Other (d x : Nat) := Open d x ∧ ¬Lag x d ∧ Bridge d x
def Remaining (d x : Nat) := ¬Bridge d x
noncomputable def cnt (P : Nat → Prop) (b N : Nat) := tally (fun i => P (b+i)) N

theorem more (P : Nat → Prop) (b N : Nat) :
    cnt P b (N+1)=cnt P b N+bit (P (b+N)) := rfl

theorem decompose (b N d : Nat) (p : 0<b) :
    cnt (Open d) b N=cnt (fun x => Lag x d) b N+cnt (Other d) b N+cnt (Remaining d) b N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have z (x : Nat) (u : 0<x) :
        bit (Open d x)=bit (Lag x d)+bit (Other d x)+bit (Remaining d x) := by
      by_cases l : Lag x d
      · have v : Open d x := fun q => exclusive u l q
        have a : Bridge d x := ⟨d,by omega,d+1,by omega,l⟩
        simp [Other,Remaining,bit,l,v,a]
      by_cases e : Open d x
      · by_cases a : Bridge d x <;> simp [Other,Remaining,bit,l,e,a]
      · have a : Bridge d x := ⟨d,by omega,d,by omega,Classical.byContradiction e⟩
        simp [Other,Remaining,bit,l,e,a]
    rw [more,more,more,more,ih,z _ (by omega)]
    omega

theorem tele (b N d : Nat) :
    2*cnt Front b N+bit (Converges (b+N)) ≤ cnt (Remaining d) b N+bit (Converges b) := by
  induction N with
  | zero => simp [cnt,tally,bill]
  | succ n ih =>
    have z (x : Nat) : 2*bit (Front x)+bit (Converges (x+1)) ≤
        bit (Remaining d x)+bit (Converges x) := by
      by_cases a : Bridge d x
      · obtain ⟨i,_,j,_,e⟩ := a
        have t : Converges x ↔ Converges (x+1) := by
          unfold Converges;rw [reach x i,reach (x+1) j,e]
        by_cases c : Converges (x+1) <;> simp [bit,Front,t,c] <;> omega
      · by_cases c : Converges x <;> by_cases f : Converges (x+1) <;>
          simp [bit,Front,Remaining,a,c,f]
    rw [more,more,← Nat.add_assoc]
    have := z (b+n)
    omega

theorem debit (b N d : Nat) (p : 0<b) (q : Converges (b+N)) :
    2*cnt Front b N+cnt (fun x => Lag x d) b N+cnt (Other d) b N ≤ cnt (Open d) b N := by
  have t := tele b N d
  rw [decompose b N d p]
  have w : bit (Converges b)≤1 := by unfold bit;split <;> omega
  rw [show bit (Converges (b+N))=1 by simp [bit,q]] at t
  omega

theorem residual (m D : Nat) (h : m≤D) :
    2*cnt Front (2^m) (2^m)+cnt (fun x => Lag x D) (2^m) (2^m)+
      cnt (Other D) (2^m) (2^m) ≤ tally (SummitResidue.Bad m) (2^m) := by
  have p : 0<2^m := Nat.two_pow_pos _
  have q : Converges (2^m+2^m) := by
    refine ⟨m+1,?_⟩
    rw [← Nat.two_mul,← Nat.pow_succ',← Nat.mul_one (2^(m+1)),PrimitiveRoots.halve]
  · apply Nat.le_trans (debit _ _ D p q)
    apply HubVariance.mono
    intro i l
    have e : Open D (2^m+i) → SummitResidue.Bad m i := by
      intro a
      have w : run (2^m+i) m≠run (2^m+i+1) m := by
        intro y
        have f := nested y (D-m)
        rw [Nat.add_sub_of_le h] at f
        exact a f
      have f := SummitResidue.project w
      rwa [Nat.add_mod_left,Nat.mod_eq_of_lt l] at f
    by_cases a : Open D (2^m+i)
    · simp [bit,a,e a]
    · simp [bit,a]
#print axioms decompose
#print axioms tele
#print axioms debit
#print axioms residual
end AdjacentLagBudget
