-- Lean 4.19 / 4.30-rc2. Depends on Proofs.OrbitWindows.
import Proofs.OrbitWindows
namespace OrbitTurn
open CrossScale Clock24 GateTest PrimitiveRoots FloorUnion OrbitWindows WordCover Classical OddCharge

def Change (t : Nat) := ¬(Converges t ↔ Converges (t+1))
def Link (n m : Nat) :=
  (2*m≤3*n+2 ∧ 3*n≤2*m+1) ∨ (4*m≤3*n+2 ∧ 3*n≤4*m+3)
def Fault (N n : Nat) := N≤n ∧ ∃ m, Link n m ∧ ¬(Converges n ↔ Converges m)
def Near (t n : Nat) := t=2*n ∨ (t≤3*n+1 ∧ 3*n≤t+3)

theorem crossing {i j : Nat} (l : i≤j) (e : ¬(Converges i ↔ Converges j)) :
    ∃ t, i≤t ∧ t<j ∧ Change t := by
  induction j with
  | zero => have : i=0 := by omega
            exact False.elim (e (this ▸ Iff.rfl))
  | succ j ih =>
    have r : i≤j := by
      by_cases h : i=j+1
      · subst i;exact False.elim (e Iff.rfl)
      omega
    by_cases p : Change j
    · exact ⟨j,r,by omega,p⟩
    have q : Converges j ↔ Converges (j+1) := Classical.byContradiction p
    obtain ⟨t,h,b,u⟩ := ih r (fun x => e (x.trans q))
    exact ⟨t,h,by omega,u⟩

theorem one {N n : Nat} (pos : 2≤N) (l : n<2*N) (f : Fault N n) :
    ∃ t<8*N, N≤t ∧ Change t ∧ Near t n := by
  obtain ⟨v,m,s,w⟩ := f
  by_cases p : Change (2*n)
  · exact ⟨2*n,by omega,by omega,p,.inl rfl⟩
  have e : Converges n ↔ Converges (3*n+2) := by
    have h : Converges (2*n) ↔ Converges (2*n+1) := Classical.byContradiction p
    have a : run (2*n+1) 1=3*n+2 := by simp only [run,T];split <;> omega
    have b := WordCover.reach (2*n+1) 1
    rw [a] at b
    exact (OrbitAnchor.shift n 1).symm.trans (h.trans b)
  have aux : ∃ z, z≤3*n+2 ∧ 3*n≤z+3 ∧ (Converges z ↔ Converges m) := by
    rcases s with h|h
    · exact ⟨2*m,h.1,by omega,OrbitAnchor.shift m 1⟩
    exact ⟨4*m,h.1,h.2,OrbitAnchor.shift m 2⟩
  obtain ⟨z,h,r,q⟩ := aux
  obtain ⟨t,a,b,c⟩ := crossing h (fun x => w (e.trans (x.symm.trans q)))
  exact ⟨t,by omega,by omega,c,.inr ⟨by omega,by omega⟩⟩

theorem faults (N : Nat) (p : 2≤N) :
    tally (Fault N) (2*N) ≤ 3*tally (fun t => N≤t ∧ Change t) (8*N) := by
  apply sumCover _ _ Near
  · intro n l h
    obtain ⟨t,b,u,v,w⟩ := one p l h
    exact ⟨t,b,⟨u,v⟩,w⟩
  intro t _ _
  apply cover _ (fun j n => (j=2 ∧ t=2*n) ∨ (j=n%2 ∧ t≤3*n+1 ∧ 3*n≤t+3))
  · intro i _ h
    rcases h with h|h
    · exact ⟨2,by decide,.inl ⟨rfl,h⟩⟩
    exact ⟨i%2,by omega,.inr ⟨rfl,h⟩⟩
  intro j _ i _ k _ a b
  omega

theorem orient (N M : Nat) :
    tally (fun t => N≤t ∧ Change t) M ≤
      2*tally (fun t => N≤t ∧ Boundary t) M + bit (Converges M) := by
  unfold tally
  induction M with
  | zero => simp [bill]
  | succ M ih =>
    rw [bill,bill]
    by_cases p : N≤M
    · by_cases a : Converges M <;> by_cases b : Converges (M+1) <;>
        simp [Change,Boundary,bit,a,b,p] at ih ⊢ <;> omega
    have z (P : Nat → Prop) (k : Nat) (l : k≤N) :
        bill (fun t => bit (N≤t ∧ P t)) k=0 := by
      induction k with
      | zero => rfl
      | succ k h =>
        rw [bill,h (by omega)]
        simp [bit,show ¬N≤k by omega]
    rw [z Change M (by omega)]
    simp [bit,p]

theorem cost (N : Nat) (p : 2≤N) :
    tally (Fault N) (2*N) ≤ 6*tally (fun t => N≤t ∧ Boundary t) (8*N)+3 := by
  have h := faults N p
  have w := orient N (8*N)
  have b : bit (Converges (8*N))≤1 := by unfold bit;split <;> omega
  omega
#print axioms cost
end OrbitTurn
