import Proofs.GuardAdjacent
import Proofs.AdjacentLag
import AdjacentLagWindow

namespace AdjacentChoice
open CrossScale GateTest GuardSparse GuardAdjacent AdjacentLagWindow

def Same (x : Nat) := ∃ d, run x d=run (x+1) d
def Shift (x : Nat) := ∃ d, Lag x d
def Exactly (x : Nat) := (Same x ∧ ¬Shift x) ∨ (Shift x ∧ ¬Same x)

theorem choice {x : Nat} (p : 0<x) :
    Exactly x ↔ ∃ i δ, (δ=0 ∨ δ=1) ∧ run x i=run (x+1) (i+δ) := by
  have excl : Shift x → Same x → False := by
    rintro ⟨d,h⟩ ⟨e,q⟩
    exact exclusive p h q
  constructor
  · rintro (⟨⟨i,h⟩,_⟩|⟨⟨i,h⟩,_⟩)
    · exact ⟨i,0,.inl rfl,h⟩
    · exact ⟨i,1,.inr rfl,h⟩
  · rintro ⟨i,δ,rfl|rfl,h⟩
    · exact .inl ⟨⟨i,h⟩,fun q => excl q ⟨i,h⟩⟩
    · exact .inr ⟨⟨i,h⟩,excl ⟨i,h⟩⟩

theorem allPairs (h : ∀ x, 0<x → Converges x) (x : Nat) (p : 0<x) : Exactly x :=
  (choice p).mpr (align (h x p) (h _ (by omega)))

theorem criterion :
    (∀ x, 0<x → Converges x) ↔ ∀ a, Candidates a → Exactly (left a) := by
  rw [GuardAdjacent.criterion]
  exact forall_congr' fun a => forall_congr' fun c =>
    (choice (show 0<left a by have v := c.1;unfold GuardTwo.Four at v;unfold left;omega)).symm

theorem obstruction :
    (∃ x, 0<x ∧ ¬Converges x) ↔
      ∃ a, Candidates a ∧ ¬Same (left a) ∧ ¬Shift (left a) := by
  constructor
  · rintro ⟨x,p,h⟩
    apply Classical.byContradiction
    intro no
    apply h
    apply GuardAdjacent.criterion.mpr _ x p
    intro a c
    by_cases q : Same (left a)
    · obtain ⟨i,r⟩ := q
      exact ⟨i,0,.inl rfl,r⟩
    have z : Shift (left a) := Classical.byContradiction fun v => no ⟨a,c,q,v⟩
    obtain ⟨i,r⟩ := z
    exact ⟨i,1,.inr rfl,r⟩
  · rintro ⟨a,c,h,q⟩
    have v := c.1
    unfold GuardTwo.Four at v
    have p : 0<left a := by unfold left;omega
    by_cases b : Converges (left a)
    · refine ⟨left a+1,by omega,fun g => ?_⟩
      rcases (choice p).mpr (align b g) with t|t
      · exact h t.1
      · exact q t.1
    · exact ⟨_,p,b⟩

/-- A first lag-one meeting rules out lag zero forever. A finite lower
bound on its time does not rule out the meeting itself. -/
theorem first {x d L : Nat} (p : 4≤x) (b : 2^L≤x) (f : AdjacentLag.First x d) :
    L<d ∧ Shift x ∧ ¬Same x := by
  refine ⟨(AdjacentLagWindow.floor p b f.1).1,⟨d,f.1⟩,?_⟩
  rintro ⟨e,q⟩
  exact exclusive (by omega : 0<x) f.1 q

/-- A concrete adjacent pair with no lag-one meeting through time 7,
but with such a meeting at time 8. -/
theorem delayed : ¬Early 7 10 ∧ AdjacentLag.First 10 8 ∧ ¬Same 10 := by
  have no : ¬Early 7 10 := fun h =>
    (by unfold AdjacentLag.Meet;decide +kernel : ¬AdjacentLag.Meet 10 7) (AdjacentLag.byTime.mp h)
  have f : AdjacentLag.First 10 8 :=
    ⟨by unfold AdjacentLag.Meet;decide +kernel,fun j l h => no ⟨j,by omega,h⟩⟩
  exact ⟨no,f,(first (by decide) (by decide : 2^3≤10) f).2.2⟩

end AdjacentChoice
