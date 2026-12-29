-- Lean 4.19.0. CycleArms and WindowCatch. Works also at time zero.
import CycleArms
import WindowCatch
namespace ArmCut
open CrossScale Clock24 FloorRoot CycleArms PairTrace PairCycle WindowCatch SharedTrace

def Loop (z : Nat) := ∃ n, 0<n ∧ run z n=z
def Enter (x i : Nat) := Loop (run x i) ∧ ∀ k<i, ¬Loop (run x k)
def Arm (z x : Nat) := ∃ i, Enter x i ∧ run x i=z

theorem forward {x : Nat} (p : Loop x) (n : Nat) : Loop (run x n) := by
  obtain ⟨t,h,e⟩ := p
  exact ⟨t,h,by rw [← shifted,Nat.add_comm,shifted,e]⟩

theorem unique {x i j : Nat} (p : Enter x i) (q : Enter x j) : i=j := by
  have h : ¬i<j := fun a => q.2 i a p.1
  have f : ¬j<i := fun a => p.2 j a q.1
  omega

theorem disjoint {x z v : Nat} (p : Arm z x) (q : Arm v x) : z=v := by
  obtain ⟨i,a,rfl⟩ := p
  obtain ⟨j,b,rfl⟩ := q
  rw [unique a b]

theorem toEntry {x y i : Nat} (f : First x y i) (l : Loop (run x i)) :
    Enter x i := by
  refine ⟨l,?_⟩
  rintro k h ⟨n,e,p⟩
  have a := CycleArms.reverse e p (i-k)
  rw [← shifted,Nat.add_sub_of_le (by omega)] at a
  exact f.2 k h (CycleArms.trans f.1 a)

theorem tail {x i k : Nat} (a : Enter x i) (e : k≤i) : Arm (run x i) (run x k) := by
  have h : run (run x k) (i-k)=run x i := by rw [← shifted,Nat.add_sub_of_le e]
  refine ⟨_,⟨by rw [h];exact a.1,?_⟩,h⟩
  intro j u
  rw [← shifted]
  exact a.2 _ (by omega)

theorem separated {x y i j : Nat} (a : Enter x i) (b : Enter y j)
    (d : run x i≠run y j) (k : Nat) (p : k<i) : ¬Hits (run x k) y := by
  rintro ⟨r,e⟩
  have v : r≤j := by
    apply Nat.le_of_not_gt
    intro u
    have m := forward b.1 (r-j)
    rw [← shifted,Nat.add_sub_of_le (by omega),e] at m
    exact a.2 k p m
  have t := tail b v
  rw [e] at t
  exact d (disjoint (tail a (by omega : k≤i)) t)

theorem entryIff {x y i j : Nat} :
    (First x y i ∧ First y x j ∧ run x i≠run y j) ↔
    (Enter x i ∧ Enter y j ∧ run x i≠run y j ∧
      Hits (run x i) (run y j) ∧ Hits (run y j) (run x i)) := by
  constructor
  · rintro ⟨p,q,d⟩
    obtain ⟨u,v,a,b,f,g,h,k⟩ := PairCycle.cycle p q d
    exact ⟨toEntry p ⟨_,by omega,h⟩,toEntry q ⟨_,by omega,k⟩,d,⟨v,g⟩,⟨u,f⟩⟩
  · rintro ⟨a,b,d,f,g⟩
    exact ⟨⟨CycleArms.trans ⟨j,rfl⟩ f,separated a b d⟩,
           ⟨CycleArms.trans ⟨i,rfl⟩ g,separated b a (Ne.symm d)⟩,d⟩

theorem rectangles {x y : Nat} :
    Mismatch x y ↔ ∃ z v, z≠v ∧ Hits z v ∧ Hits v z ∧ Arm z x ∧ Arm v y := by
  constructor
  · rintro ⟨i,j,p⟩
    obtain ⟨a,b,d,f,g⟩ := entryIff.mp p
    exact ⟨_,_,d,f,g,⟨i,a,rfl⟩,⟨j,b,rfl⟩⟩
  · rintro ⟨z,v,d,f,g,⟨i,a,rfl⟩,⟨j,b,rfl⟩⟩
    exact ⟨i,j,entryIff.mpr ⟨a,b,d,f,g⟩⟩

-- A list member can support only one arm by a strictly pre-cycle hit.
theorem earlyArm {x i n m : Nat} {U : Nat → Nat} (a : Enter x i)
    (time : n<i) (p : Seen x n m U) : ∃ c<m, Arm (run x i) (U c) := by
  obtain ⟨c,h,t,e⟩ := (exactTime ..).mp p
  refine ⟨c,h,t+(i-n),⟨?_,?_⟩,?_⟩
  all_goals
    try exact (show run (U c) (t+(i-n))=run x i by
      rw [shifted,e,← shifted,Nat.add_sub_of_le (by omega)])
  · rw [shifted,e,← shifted,Nat.add_sub_of_le (by omega)];exact a.1
  · intro k l q
    by_cases v : k<t
    · have g := forward q (t-k)
      rw [← shifted,Nat.add_sub_of_le (by omega),e] at g
      exact a.2 n time g
    · rw [show k=t+(k-t) by omega,shifted,e,← shifted] at q
      exact a.2 _ (by omega) q

#print axioms rectangles
#print axioms earlyArm
end ArmCut
