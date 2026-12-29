-- Lean 4.19.0 and 4.30.0-rc2. CycleArms. No density assumption.
import CycleArms
namespace AdjacentCycle
open CrossScale Clock24 GateTest FloorRoot PairTrace CycleArms

-- Arithmetic only. Any pair of points satisfying this test differs.
def Edge (z v : Nat) : Prop := z%2=1 ∧ 2*v=3*z+1 ∧ v%9=8 ∧ z<v

def Event (x y : Nat) := ∃ i j, First x y i ∧ First y x j ∧ Edge (run x i) (run y j)

theorem subset {x y : Nat} (h : Event x y) : Mismatch x y := by
  obtain ⟨i,j,p,q,f⟩ := h
  exact ⟨i,j,p,q,Nat.ne_of_lt f.2.2.2⟩

theorem edge (h : Exotic) : ∃ z v, Edge z v ∧ Rectangle z v := by
  obtain ⟨x,t,p,l,e,n⟩ := h
  obtain ⟨a,⟨i,g⟩,m⟩ := FloorUnion.least (P:=fun a => Hits a x) ⟨x,0,rfl⟩
  have lo : 1<a := by
    have w := GateTest.pos x i p
    rw [g] at w
    have d : a≠1 := fun k => n ⟨i,g.trans k⟩
    omega
  have b := m (T a) ⟨i+1,by rw [run,g]⟩
  have c := m (T (T a)) ⟨i+2,by rw [run,run,g]⟩
  have o : a%2=1 := by unfold T at b;split at b <;> omega
  have r : T a%2=1 := by
    have v : T a=(3*a+1)/2 := by simp [T,o]
    unfold T at c
    rw [if_neg (by omega : ¬a%2=0)] at c
    split at c <;> omega
  have d : a≠T a := by simp [T,o];omega
  have q : Hits a (T (T a)) := by
    have s := CycleArms.reverse l e (i+2)
    rw [run,run,g] at s
    exact CycleArms.trans s ⟨i,g⟩
  have u := rectangle o r d q (show Hits (T a) (T a) from ⟨0,rfl⟩)
  refine ⟨T a,T (T a),⟨r,?_⟩,u.2⟩
  have v : T a=(3*a+1)/2 := by simp [T,o]
  have w : T (T a)=(3*T a+1)/2 := by rw [T,if_neg (by omega : ¬T a%2=0)]
  omega
#print axioms edge
end AdjacentCycle
