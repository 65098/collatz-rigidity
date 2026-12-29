-- Lean 4.19.0. Requires PairDelay + ForkCollision. No free-orbit assumption.
import PairDelay
import ForkCollision

namespace PairCycle
open CrossScale Clock24 PairTrace PairDelay FloorRoot GateTest

theorem clearIff {x y p : Nat} : Clear x y p ↔ ¬Hits (run x p) y := by
  constructor
  · exact fun h => h p (Nat.le_refl _)
  · rintro h i l ⟨j,r⟩
    exact h ⟨j+(p-i),by rw [shifted,r,← shifted,Nat.add_sub_of_le l]⟩

theorem both {x y z v p q : Nat} (e : run x p=z) (f : run y q=v)
    (a : ¬Hits z y) (b : ¬Hits v x) (r s : Nat) :
    (First x y (p+r) ∧ First y x (q+s)) ↔ (First z v r ∧ First v z s) := by
  subst z v
  have h := clearIff.mpr a
  have g := clearIff.mpr b
  rw [iffFirst h g, iffFirst g h]

theorem shiftValues {x y z v p q : Nat} (e : run x p=z) (f : run y q=v)
    (a : ¬Hits z y) (b : ¬Hits v x) (P : Nat → Nat → Prop) :
    (∃ i j, First x y i ∧ First y x j ∧ P (run x i) (run y j)) ↔
    (∃ i j, First z v i ∧ First v z j ∧ P (run z i) (run v j)) := by
  constructor
  · rintro ⟨i,j,g,h,w⟩
    have l : p<i := Nat.lt_of_not_ge (fun t => clearIff.mpr (e ▸ a : ¬Hits (run x p) y) i t g.1)
    have m : q<j := Nat.lt_of_not_ge (fun t => clearIff.mpr (f ▸ b : ¬Hits (run y q) x) j t h.1)
    have t := both e f a b (i-p) (j-q)
    rw [Nat.add_sub_of_le (by omega),Nat.add_sub_of_le (by omega)] at t
    obtain ⟨r,s⟩ := t.mp ⟨g,h⟩
    refine ⟨_,_,r,s,?_⟩
    rwa [← e,← f,← shifted,← shifted,Nat.add_sub_of_le (by omega),Nat.add_sub_of_le (by omega)]
  · rintro ⟨i,j,g,h,w⟩
    obtain ⟨r,s⟩ := (both e f a b i j).mpr ⟨g,h⟩
    exact ⟨_,_,r,s,by rwa [shifted,shifted y,e,f]⟩

-- If the two oriented first points differ, each is on the same cycle.
theorem cycle {x y i j : Nat} (p : First x y i) (q : First y x j)
    (ne : run x i≠run y j) :
    ∃ r s, 0<r ∧ 0<s ∧ run (run x i) r=run y j ∧ run (run y j) s=run x i ∧
      run (run x i) (r+s)=run x i ∧ run (run y j) (s+r)=run y j := by
  obtain ⟨b,g⟩ := p.1
  obtain ⟨a,h⟩ := q.1
  have u : i<a := by
    rcases Nat.lt_trichotomy i a with w|w|w
    · exact w
    · exact False.elim (ne (by rw [w,h]))
    · exact False.elim (p.2 a w ⟨j,h.symm⟩)
  have v : j<b := by
    rcases Nat.lt_trichotomy j b with w|w|w
    · exact w
    · exact False.elim (ne (by rw [w,g]))
    · exact False.elim (q.2 b w ⟨i,g.symm⟩)
  have r : run (run x i) (a-i)=run y j := by rw [← shifted,Nat.add_sub_of_le (by omega),h]
  have s : run (run y j) (b-j)=run x i := by rw [← shifted,Nat.add_sub_of_le (by omega),g]
  exact ⟨a-i,b-j,by omega,by omega,r,s,by rw [shifted,r,s],by rw [shifted,s,r]⟩

theorem arms {x y i j : Nat} (p : First x y (i+1))
    (e : run y (j+1)=run x (i+1)) (u : run x i%3≠0) (v : run y j%3≠0) :
    (run x (i+1)%9=2 ∨ run x (i+1)%9=8) ∧
    ∃ b, (b=run x i ∨ b=run y j) ∧ 3*b+1=2*run x (i+1) := by
  have ne : run x i≠run y j := fun h => p.2 i (by omega) ⟨j,h.symm⟩
  have r : T (run x i)=run x (i+1) := rfl
  have t : T (run y j)=run x (i+1) := e
  rcases ForkCollision.twoArms r t ne with a|a
  · exact ⟨(ForkCollision.unitArms a.2.2.1).mp u,_,Or.inl rfl,a.2.2.1⟩
  · exact ⟨(ForkCollision.unitArms a.2.2.1).mp v,_,Or.inr rfl,a.2.2.1⟩

#print axioms shiftValues
#print axioms cycle
#print axioms arms
end PairCycle
