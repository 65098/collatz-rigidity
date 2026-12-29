import Proofs.GuardSparse
import GuardImpostor

namespace GuardAdjacent
open CrossScale Clock24 GateTest GuardSparse GuardSwitch StableEntry

def left (a : Nat) := 6*((a+1)/4)-2

theorem neighbors {a q : Nat} (e : a=4*q-1) (l : 1<a) :
    left a=6*q-2 ∧ left a%2=0 ∧ left a/2=3*q-1 ∧
    left a/2<a ∧ (left a/2)%3≠0 ∧ left a+1=T a := by
  have o : a%2≠0 := by omega
  rw [T,if_neg o]
  unfold left
  omega

/-- Shift both clocks forward once. This works also when the left
clock is zero, and exhibits the smaller unit directly. -/
theorem collision {a q i j : Nat} (e : a=4*q-1) (l : 1<a)
    (p : run (left a) i=run (left a+1) j) :
    run (left a/2) i=run a (j+2) := by
  obtain ⟨_,even,_,_,_,step⟩ := neighbors e l
  have h : run (left a) 1=left a/2 := by simp [run,T,even]
  have z : run (left a+1) j=run a (1+j) := by rw [shifted,step];rfl
  rw [← h,← shifted,Nat.add_comm 1 i,run,p,z,show j+2=(1+j)+1 by omega,run]

theorem disjoint {a q : Nat} (e : a=4*q-1) (l : 1<a) (g : Guard a a) :
    ∀ i j, run (left a) i≠run (left a+1) j := by
  obtain ⟨_,_,_,lt,u,_⟩ := neighbors e l
  exact fun _ _ p => Nat.not_lt_of_ge (g _ _ _ u (collision e l p)) lt

theorem align {x y : Nat} (p : Converges x) (q : Converges y) :
    ∃ i δ, (δ=0 ∨ δ=1) ∧ run x i=run y (i+δ) := by
  obtain ⟨i,h⟩ := p
  obtain ⟨j,g⟩ := q
  have r : run x (i+j)=1 ∨ run x (i+j)=2 := by
    rw [shifted,h];exact GuardImpostor.pair j
  have s : run y (i+j)=1 ∨ run y (i+j)=2 := by
    rw [Nat.add_comm,shifted,g];exact GuardImpostor.pair i
  by_cases b : run x (i+j)=run y (i+j)
  · exact ⟨i+j,0,.inl rfl,b⟩
  refine ⟨i+j,1,.inr rfl,?_⟩
  rw [run]
  rcases r with v|v <;> rcases s with w|w <;> rw [v,w] <;> first | decide | omega

theorem criterion :
    (∀ x, 0<x → Converges x) ↔ ∀ a, Candidates a →
      ∃ i δ, (δ=0 ∨ δ=1) ∧ run (left a) i=run (left a+1) (i+δ) := by
  constructor
  · intro all a c
    have f := c.1
    unfold GuardTwo.Four at f
    exact align (all _ (by unfold left;omega)) (all _ (by omega))
  · intro meet
    apply GuardSparse.criterion.mpr
    intro a c
    obtain ⟨i,δ,_,p⟩ := meet a c
    have f := c.1
    unfold GuardTwo.Four at f
    have e : a=4*((a+1)/4)-1 := by omega
    have l : 1<a := by omega
    obtain ⟨_,_,_,lt,u,_⟩ := neighbors e l
    exact ⟨a.log2+i+δ+2,by omega,fun h => h _ lt u i (by omega) _ (by omega)
      (collision e l p)⟩

end GuardAdjacent
