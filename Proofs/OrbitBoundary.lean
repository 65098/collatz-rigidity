import PortMinimum

namespace OrbitBoundary
open CrossScale Clock24 GateTest WordCover FloorUnion

theorem disjoint {i j : Nat} (p : Converges i) (q : ¬Converges j) :
    ∀ s t, run i s≠run j t := by
  intro s t e
  have h := (reach i s).mp p
  rw [e] at h
  exact q ((reach j t).mpr h)

theorem adjacent {i j : Nat} (l : i<j) (p : Converges i) (q : ¬Converges j) :
    ∃ t, i≤t ∧ t<j ∧ Converges t ∧ ¬Converges (t+1) := by
  obtain ⟨v,⟨a,b⟩,m⟩ := least (P:=fun y => i<y ∧ ¬Converges y) ⟨j,l,q⟩
  have h := m j ⟨l,q⟩
  refine ⟨v-1,by omega,by omega,?_,by rwa [Nat.sub_add_cancel (by omega : 1≤v)]⟩
  by_cases e : i=v-1
  · rwa [← e]
  apply Classical.byContradiction
  intro no
  have := m (v-1) ⟨by omega,no⟩
  omega

theorem unitPair {N z : Nat} (u : N%3≠0) (p : Converges N)
    (l : N≤z) (v : z%3≠0) (q : ¬Converges z) :
    ∃ x y, N≤x ∧ x<y ∧ y≤z ∧ y≤x+2 ∧ x%3≠0 ∧ y%3≠0 ∧ Converges x ∧ ¬Converges y := by
  obtain ⟨y,⟨a,b,c⟩,m⟩ := least (P:=fun y => N≤y ∧ y%3≠0 ∧ ¬Converges y)
    ⟨z,l,v,q⟩
  have ne : N≠y := fun e => c (e ▸ p)
  have h := m z ⟨l,v,q⟩
  have prev : ∃ x, N≤x ∧ x<y ∧ y≤x+2 ∧ x%3≠0 := by
    by_cases w : (y-1)%3=0
    · exact ⟨y-2,by omega⟩
    · exact ⟨y-1,by omega⟩
  obtain ⟨x,i,j,k,r⟩ := prev
  exact ⟨x,y,i,j,h,k,r,b,Classical.byContradiction fun f =>
    Nat.not_le_of_gt j (m x ⟨i,r,f⟩),c⟩

/-- Doubling one unit counterexample puts a counterexample in every
subsequent dyadic shell. The left endpoint of each shell reaches 1. -/
theorem shell (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ H, ∀ h≥H, ∃ x y, 2^h≤x ∧ x<y ∧ y<2*2^h ∧ y≤x+2 ∧
      x%3≠0 ∧ y%3≠0 ∧ Converges x ∧ ¬Converges y := by
  obtain ⟨a,m,_⟩ := FloorRoot.minimum bad
  refine ⟨a.log2,?_⟩
  intro h l
  let z := 2^(h-a.log2)*a
  have lo : 2^h≤z := by
    have v := Nat.mul_le_mul_left (2^(h-a.log2)) (Nat.log2_self_le (by have := m.1;omega : a≠0))
    rwa [← Nat.pow_add,Nat.sub_add_cancel l] at v
  have hi : z<2*2^h := by
    have v := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=a)) (Nat.two_pow_pos (h-a.log2))
    rw [← Nat.pow_add,← Nat.add_assoc,Nat.sub_add_cancel l,Nat.pow_succ'] at v
    exact v
  have no : ¬Converges z := by
    intro f
    have r := (reach z (h-a.log2)).mp f
    unfold z at r
    rw [PrimitiveRoots.halve] at r
    exact m.2.2.1 r
  have unit : (2^h)%3≠0 := by simpa using PortMinimum.unit (a:=1) (by decide) h
  have pos : Converges (2^h) := ⟨h,by simpa using PrimitiveRoots.halve h 1⟩
  obtain ⟨x,y,i,j,k,w⟩ := unitPair unit pos lo (PortMinimum.unit m.2.1 _) no
  exact ⟨x,y,i,j,Nat.lt_of_le_of_lt k hi,w⟩

end OrbitBoundary
