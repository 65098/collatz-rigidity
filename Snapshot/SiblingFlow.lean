import CrossScale
namespace SiblingFlow
open CrossScale

def Hits (x w : Nat) := ∃ i, run x i = w

theorem predecessor (x w : Nat) :
    Hits x w ↔ x = w ∨ ∃ z, Hits x z ∧ T z = w := by
  constructor
  · rintro ⟨_|i,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨run x i, ⟨i,rfl⟩,h⟩
  · rintro (rfl | ⟨z,⟨i,rfl⟩,h⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨i+1,h⟩

theorem sibling {v w : Nat} (h : 3*v+1 = 2*w) :
    T v = w ∧ T (4*v+1) = 4*w ∧ T (4*w) = 2*w ∧ T (2*w) = w := by
  unfold T
  split <;> split <;> split <;> split <;> omega

theorem split_set {v w : Nat} (h : 3*v+1 = 2*w) (x : Nat) :
    Hits x w ↔ (x = w ∨ x = 2*w) ∨ Hits x v ∨ Hits x (4*w) := by
  have a : ∀ z, T z = w ↔ z = v ∨ z = 2*w := by
    intro z; unfold T; split <;> omega
  have b : ∀ z, T z = 2*w ↔ z = 4*w := by
    intro z; unfold T; split <;> omega
  have c : Hits x (2*w) ↔ x = 2*w ∨ Hits x (4*w) := by
    rw [predecessor]
    simp only [b, exists_eq_right]
  rw [predecessor x w]
  simp only [a, and_or_left, exists_or, exists_eq_right, c]
  grind

theorem shift (x j d : Nat) : run x (j+d) = run (run x j) d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg T ih

theorem exclusive {v w x : Nat} (h : 3*v+1 = 2*w)
    (nr : ∀ t, 0 < t → run w t ≠ w) :
    Hits x v → ¬ Hits x (4*w) := by
  obtain ⟨a,b,c,d⟩ := sibling h
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  have u : run x (i+1) = w := by rw [run,hi,a]
  have z : run x (j+2) = w := by rw [run,run,hj,c,d]
  have uniq (s t : Nat) (hs : run x s = w) (ht : run x t = w) : t ≤ s := by
    apply Classical.byContradiction
    intro no
    apply nr (t-s) (by omega)
    rw [← hs, ← shift, show s+(t-s)=t by omega]
    exact ht.trans hs.symm
  have := uniq _ _ u z
  have := uniq _ _ z u
  have e : i = j+1 := by omega
  rw [e,run,hj,c] at hi
  omega

#print axioms sibling
#print axioms split_set
#print axioms exclusive
end SiblingFlow
