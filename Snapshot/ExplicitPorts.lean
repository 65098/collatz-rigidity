-- Lean 4.19 / 4.30.0-rc2. Requires StablePorts.
import StablePorts
namespace ExplicitPorts
open CrossScale Clock24 GateTest FloorRoot StableEntry StableBasin CycleArms StablePorts

def anchor (u : Nat) := if u%3=1 then 4*u+1 else 16*u+5
def steps (u : Nat) := if u%3=1 then 2 else 4
def Source (a u : Nat) :=
  (anchor u)%2=1 ∧ (anchor u)%3≠0 ∧ Hits a (anchor u) ∧ ¬Hits (anchor u) a ∧
  run (anchor u) (steps u)=2*T u ∧ run (anchor u) (steps u+1)=T u ∧
  First a (anchor u) (steps u+1)

theorem path {u : Nat} (o : u%2=1) :
    (anchor u)%2=1 ∧ (anchor u)%3≠0 ∧ run (anchor u) (steps u)=2*T u := by
  have even (n : Nat) : T (2*n)=n := by simp [T]
  have e : T u=(3*u+1)/2 := by simp [T,o]
  unfold anchor steps
  split
  · refine ⟨by omega,by omega,?_⟩
    have g : T (4*u+1)=2*(2*T u) := by rw [T,if_neg (by omega : ¬(4*u+1)%2=0)];omega
    change T (T (4*u+1))=_
    rw [g,even]
  · refine ⟨by omega,by omega,?_⟩
    have g : T (16*u+5)=2*(2*(2*(2*T u))) := by
      rw [T,if_neg (by omega : ¬(16*u+5)%2=0)];omega
    change T (T (T (T (16*u+5))))=_
    rw [g,even,even,even]

theorem source {a u : Nat} (m : Minimum a) (o : u%2=1)
    (p : Hits u a) (q : Hits a (T u)) : Source a u := by
  obtain ⟨r,s,h⟩ := path o
  have w : run (anchor u) (steps u+1)=T u := by rw [run,h];simp [T]
  have g := CycleArms.trans (show Hits (T u) (anchor u) from ⟨_,w⟩) q
  have guard := protect m g
  have no : ¬Hits (2*T u) a := fun b => off o rfl (CycleArms.trans q p) (CycleArms.trans q b)
  refine ⟨r,s,g,fun b => no (CycleArms.trans b ⟨_,h⟩),h,w,
    ⟨by rw [w];exact CycleArms.trans p ⟨1,rfl⟩,guard _⟩,?_⟩
  intro j l f
  exact no (CycleArms.trans f.1 ⟨steps u-j,by rw [← shifted,Nat.add_sub_of_le (by omega),h]⟩)

theorem both {a t : Nat} (m : Minimum a) (pos : 0<t) (ret : run a t=a) :
    Source a a ∧ Source a (T a) ∧ anchor (T a)=16*T a+5 ∧
    steps (T a)=4 ∧ AdjacentCycle.Edge (T a) (T (T a)) := by
  obtain ⟨edge,r,e,_⟩ := adjacent m pos ret
  have o : a%2=1 := by omega
  exact ⟨source m o ⟨0,rfl⟩ (CycleArms.reverse pos ret 1),
    source m edge.1 ⟨1,rfl⟩ (CycleArms.reverse pos ret 2),
    by unfold anchor;split <;> omega,by unfold steps;split <;> omega,edge⟩
#print axioms source
#print axioms both
end ExplicitPorts

namespace ExplicitPorts
open CrossScale Clock24 GateTest FloorRoot StableEntry StableBasin CycleArms StablePorts
theorem lift {a u x k : Nat} (m : Minimum a) (s : Source a u)
    (e : run x k=anchor u) :
    Hits a x ∧ Guard a x ∧ First a x (k+(steps u+1)) ∧ run x (k+(steps u+1))=T u := by
  obtain ⟨_,_,h,n,_,g,f⟩ := s
  have p := CycleArms.trans (show Hits (anchor u) x from ⟨_,e⟩) h
  refine ⟨p,protect m p,⟨by rw [shifted,e];exact f.1,?_⟩,by rw [shifted,e,g]⟩
  intro i l b
  by_cases w : i<k
  · exact n (CycleArms.trans b.1 ⟨k-i,by rw [← shifted,Nat.add_sub_of_le (by omega),e]⟩)
  · apply f.2 (i-k) (by omega)
    rw [← e,← shifted,Nat.add_sub_of_le (by omega)]
    exact b
#print axioms lift
end ExplicitPorts
