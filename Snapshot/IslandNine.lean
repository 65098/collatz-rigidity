-- Lean 4.19 / 4.30-rc2. Arithmetic obstruction only, not a counterexample.
import IslandRules
import Proofs.IslandGap
namespace IslandNine
open CrossScale Clock24 GateTest WordCover IslandRules OrbitBirth AdjacentSmall ChargeLanding

def x (k : Nat) := 256*k+29
def root (k : Nat) := 81*k+10

theorem row (k : Nat) :
    (run (2*x k) 9=root k ∧ odds (2*x k) 9=4) ∧
    (run (2*x k+1) 9=3*root k-1 ∧ odds (2*x k+1) 9=5) ∧
    (run (2*x k+2) 9=root k ∧ odds (2*x k+2) 9=4) := by
  have a := DeepFork.shadow 58 k 9
  have b := DeepFork.shadow 59 k 9
  have c := DeepFork.shadow 60 k 9
  rw [show odds 58 9=4 by decide,show run 58 9=10 by decide] at a
  rw [show odds 59 9=5 by decide,show run 59 9=29 by decide] at b
  rw [show odds 60 9=4 by decide,show run 60 9=10 by decide] at c
  unfold x root
  rw [show 2*(256*k+29)+2=60+2^9*k by omega,
    show 2*(256*k+29)+1=59+2^9*k by omega,show 2*(256*k+29)=58+2^9*k by omega]
  omega

theorem equiv (k : Nat) : Clean (x k) ↔ diff (162*k+19) := by
  obtain ⟨⟨a,_⟩,⟨b,_⟩,⟨c,_⟩⟩ := row k
  have shift {u v n : Nat} (e : run u n=v) : Converges u ↔ Converges v := by
    unfold Converges
    rw [reach u n,e]
  have p := (OrbitAnchor.shift (x k) 1).symm.trans (shift a)
  have t := (OrbitAnchor.shift (x k+1) 1).symm.trans (shift c)
  have q : Converges (162*k+19) ↔ Converges (3*root k-1) :=
    shift (n:=1) (by unfold root;simp only [run,T];split <;> omega)
  have u : Converges (162*k+19+1) ↔ Converges (root k) :=
    shift (n:=1) (by unfold root;simp only [run,T];split <;> omega)
  have r := shift b
  unfold Clean Island diff
  rw [p,t,q,u,r]
  have w : x k%8≠4 ∧ x k%32≠5 := by unfold x;omega
  simp [w.1,w.2,iff_comm]

theorem bits {s a b : Nat} (h : 2^s∣a) (e : 2^s∣b+1) :
    odds a s=0 ∧ odds b s=s := by
  induction s generalizing a b with
  | zero => simp [odds]
  | succ s ih =>
    obtain ⟨u,g⟩ := h
    obtain ⟨v,f⟩ := e
    rw [Nat.pow_succ',Nat.mul_assoc] at g f
    have p : T a=2^s*u := by unfold T;split <;> omega
    have q : T b+1=2^s*(3*v) := by rw [Nat.mul_left_comm];unfold T;split <;> omega
    obtain ⟨r,t⟩ := ih (a:=T a) (b:=T b) ⟨u,p⟩ ⟨3*v,q⟩
    rw [show s+1=1+s by omega,splitOdds,splitOdds b]
    simp only [odds,run] at *
    omega

theorem wide {k s : Nat} (h : 2^s∣root k) :
    gap (2*x k) (s+8+1)=s+1 ∧ gap (2*x k+1) (s+8+1)=s+1 := by
  have p : 2^s∣3*root k-1+1 := by
    rw [Nat.sub_add_cancel (by unfold root;omega : 1≤3*root k)]
    exact Nat.dvd_mul_left_of_dvd h _
  obtain ⟨l,r⟩ := bits h p
  obtain ⟨⟨a,o⟩,⟨b,m⟩,⟨c,n⟩⟩ := row k
  unfold gap
  rw [show s+8+1=9+s by omega,splitOdds,splitOdds (2*x k+1),
    show 2*x k+1+1=2*x k+2 by omega,splitOdds (2*x k+2),a,o,b,m,c,n,l,r]
  omega

theorem residue (s : Nat) : ∃ k<2^s, 2^s∣root k := by
  induction s with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ s ih =>
    obtain ⟨k,l,t,e⟩ := ih
    rw [Nat.pow_succ']
    by_cases h : t%2=0
    · exact ⟨k,by omega,t/2,by rw [e, Nat.mul_assoc,Nat.mul_left_comm 2,
         show 2*(t/2)=t by omega]⟩
    refine ⟨k+2^s,by omega,(t+81)/2,?_⟩
    rw [Nat.mul_assoc,Nat.mul_left_comm 2,show 2*((t+81)/2)=t+81 by omega,
      Nat.mul_add,← e]
    unfold root;omega

theorem exampleShell (s : Nat) :
    ∃ k, 2^(s+8)≤x k ∧ x k<2*2^(s+8) ∧ x k%8≠4 ∧ x k%32≠5 ∧
      run (2*x k) 9=run (2*x k+2) 9 ∧ IslandGap.Wide s (s+8) (x k) := by
  obtain ⟨k,l,t,e⟩ := residue s
  have w : 2^s∣root (k+2^s) := by
    refine ⟨t+81,?_⟩
    rw [Nat.mul_add,← e]
    unfold root;omega
  have z := wide w
  have p := row (k+2^s)
  refine ⟨k+2^s,?_,?_,?_,?_,p.1.1.trans p.2.2.1.symm,by unfold IslandGap.Wide;omega⟩ <;>
    unfold x <;> (try rw [Nat.pow_add]) <;> omega
#print axioms exampleShell
#print axioms equiv
end IslandNine
