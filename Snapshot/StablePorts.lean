-- Lean 4.19 / 4.30.0-rc2. StableEntry and AdjacentCycle.
import StableEntry
import AdjacentCycle
namespace StablePorts
open CrossScale Clock24 GateTest FloorRoot StableEntry StableBasin CycleArms

theorem back {x i y : Nat} (ux : x%3≠0) (e : run x i=y)
    (l : y<x) (r : y%9≠2) (s : y%9≠8) :
    ∃ j, i=j+1 ∧ run x j=2*y := by
  cases i with
  | zero => rw [run] at e;omega
  | succ i =>
    refine ⟨i,rfl,?_⟩
    have u := GateTest.unit x i ux
    rw [run] at e
    unfold T at e
    split at e <;> omega

def Tail (z x i : Nat) :=
  (∃ j, i=j+2 ∧ run x j=4*z) ∧
  (z%9=8 → ∃ j, i=j+4 ∧ run x j=16*z)

theorem forced {z x i : Nat} (ux : x%3≠0) (h : 8*z<x)
    (r : z%9=2 ∨ z%9=8) (p : run x i=2*z) : Tail z x (i+1) := by
  obtain ⟨j,b,e⟩ := back ux p (by omega) (by omega) (by omega)
  refine ⟨⟨j,by omega,by rw [e];omega⟩,?_⟩
  intro f
  obtain ⟨k,c,g⟩ := back ux e (by omega) (by omega) (by omega)
  obtain ⟨t,d,l⟩ := back ux g (by omega) (by omega) (by omega)
  exact ⟨t,by omega,by rw [l];omega⟩

def Port (a z x : Nat) := Base a x ∧ Guard a x ∧
  ∃ i, First a x (i+1) ∧ run x (i+1)=z ∧ run x i=2*z ∧
    Tail z x (i+1) ∧ (∀ t≥i+1, Floor a (run x t))

def Rich (a z : Nat) := ∃ b, b%2=1 ∧ b%3≠0 ∧
  ∀ x, Base b x → 8*z<x → Port a z x

theorem rich {a u : Nat} (m : Minimum a) (o : u%2=1)
    (f : Hits u a) (g : Hits a (T u)) : Rich a (T u) := by
  let z := T u
  have l : Hits z a := CycleArms.trans f ⟨1,rfl⟩
  have offz : ¬Hits (2*z) z := off o rfl (CycleArms.trans g f)
  obtain ⟨b,r,s,h⟩ := branch u o
  refine ⟨b,r,s,?_⟩
  intro x p high
  obtain ⟨i,e⟩ := CycleArms.trans p.1 h
  have w : run x (i+1)=z := by rw [run,e];simp [T,z]
  have hit := CycleArms.trans (show Hits z x from ⟨_,w⟩) g
  have guard := protect m hit
  have first : First a x (i+1) := by
    refine ⟨⟨by rw [w];exact l,guard _⟩,?_⟩
    intro t v q
    apply offz
    exact CycleArms.trans (CycleArms.trans g q.1)
      ⟨i-t,by rw [← shifted,Nat.add_sub_of_le (by omega),e]⟩
  have rem := (fork guard m.2.1 p.2.1 first w u f rfl).2
  exact ⟨⟨hit,p.2⟩,guard,i,first,w,e,forced p.2.1 high rem e,stable guard first.1⟩

theorem adjacent {a t : Nat} (m : Minimum a) (pos : 0<t) (ret : run a t=a) :
    let z := T a
    let v := T z
    AdjacentCycle.Edge z v ∧ (z%9=2 ∨ z%9=8) ∧ 2*z=3*a+1 ∧
    4*(v+1)=9*(a+1) ∧ Rich a z ∧ Rich a v := by
  have h := protect m (show Hits a a from ⟨0,rfl⟩)
  have b : a≤T a := h 1 _ 0 (GateTest.unit a 1 m.2.1) rfl
  have c : a≤T (T a) := h 2 _ 0 (GateTest.unit a 2 m.2.1) rfl
  have l := m.1
  have u := m.2.1
  have o : a%2=1 := by unfold T at b;split at b <;> omega
  have e : T a=(3*a+1)/2 := by simp [T,o]
  have r : T a%2=1 := by
    unfold T at c
    rw [if_neg (by omega : ¬a%2=0)] at c
    split at c <;> omega
  have w : T (T a)=(3*T a+1)/2 := by rw [T,if_neg (by omega : ¬T a%2=0)]
  refine ⟨⟨r,by omega⟩,by omega,by omega,by omega,?_,?_⟩
  · exact rich m o ⟨0,rfl⟩ (CycleArms.reverse pos ret 1)
  · exact rich m r ⟨1,rfl⟩ (CycleArms.reverse pos ret 2)
#print axioms forced
#print axioms rich
#print axioms adjacent
end StablePorts
