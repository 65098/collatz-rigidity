import AdjacentCycle
import EffectiveFamily

namespace ArmFamilies
open CrossScale Clock24 FloorRoot PairTrace EffectiveScale

def LateEdge (z v d x y : Nat) :=
  ∃ s t, First x y s ∧ First y x t ∧ run x s=z ∧ run y t=v ∧ 3*d<s ∧ 3*d<t

/-- If a whole family reaches one value, a second member witnesses that
even the earliest occurrence in any member is after the clear interval. -/
theorem late {P : Nat → Prop} {z d J m i s : Nat} {f : Nat → Nat}
    (a : Family P d J m f) (size : 2≤m) (p : i<m)
    (all : ∀ u<m, Hits z (2^d+f u)) (e : run (2^d+f i) s=z) : 3*d<s := by
  obtain ⟨u,q,ne⟩ : ∃ u<m, i≠u := by
    by_cases h : i=0
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨0,by omega,h⟩
  obtain ⟨t,r⟩ := all u q
  exact (EffectiveScale.disjoint a p q ne (e.trans r.symm)).1

/-- Use the two roots and the universal property unpacked from CycleArms.Rectangle.
The scale parameters of the two families may differ. -/
theorem cross {z v b c d J K m i j : Nat} {f g : Nat → Nat}
    (rect : ∀ x y, Hits b x → Hits c y →
      ∃ s t, First x y s ∧ First y x t ∧ run x s=z ∧ run y t=v)
    (a : Family (Hits b) d J m f) (r : Family (Hits c) d K m g)
    (size : 2≤m) (p : i<m) (q : j<m) : LateEdge z v d (2^d+f i) (2^d+g j) := by
  have l := (a.1 i p).2
  have h := (r.1 j q).2
  obtain ⟨s,t,e,w,u,y⟩ := rect _ _ l h
  refine ⟨s,t,e,w,u,y,late a size p ?_ u,late r size q ?_ y⟩
  · intro k hk
    obtain ⟨n,_,_,_,eq,_⟩ := rect _ _ (a.1 k hk).2 h
    exact ⟨n,eq⟩
  · intro k hk
    obtain ⟨_,n,_,_,_,eq⟩ := rect _ _ l (r.1 k hk).2
    exact ⟨n,eq⟩

end ArmFamilies
