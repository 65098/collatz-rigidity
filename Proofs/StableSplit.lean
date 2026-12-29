import StableEntry
import Proofs.ArmFamilies

namespace StableSplit
open StableBasin StableEntry FloorRoot CrossScale Clock24

/-- The branch is determined by the root alone, for every first entry. -/
theorem classify {a x n : Nat} (m : Minimum a) (p : Base a x) (b : a<x)
    (h : First a x n) :
    0<n ∧
    ((∀ j, 0<j → run a j≠a) ↔ (run x n=a ∧ run x (n-1)=2*a)) ∧
    ((∃ j, 0<j ∧ run a j=a) ↔
      (3*a+1≤2*run x n ∧ (run x n%9=2 ∨ run x n%9=8))) := by
  have g := protect m p.1
  cases n with
  | zero =>
    obtain ⟨t,e⟩ := h.1.1
    exact False.elim (Nat.not_le_of_gt b (p.2.2 _ _ m.2.1 e))
  | succ n =>
    refine ⟨Nat.succ_pos _,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro free
      have eq : run x (n+1)=a := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨j,l,e⟩ := returns g p.1 h ne
        exact free j l e
      exact ⟨eq,(low g m.2.1 p.2.1 h (by omega)).2.1⟩
    · intro e
      exact (low g m.2.1 p.2.1 h (by have := e.1; omega)).2.2
    · rintro ⟨j,l,e⟩
      obtain ⟨t,r⟩ := h.1.1
      cases t with
      | zero =>
        rw [run] at r
        exact False.elim ((low g m.2.1 p.2.1 h (by omega)).2.2 j l e)
      | succ t => exact fork g m.2.1 p.2.1 h rfl (run a t) ⟨t,rfl⟩ r
    · intro high
      exact returns g p.1 h (by have := high.1; omega)

/-- Every family member visits each point of the root orbit. -/
theorem familyLate {P : Nat → Prop} {a d J m i n : Nat} {f : Nat → Nat}
    (fam : EffectiveScale.Family P d J m f) (basin : ∀ x, P x → Hits a x)
    (size : 2≤m) (p : i<m) (h : First a (2^d+f i) n) : 3*d<n := by
  apply ArmFamilies.late fam size p _ rfl
  intro u q
  exact CycleArms.trans (basin _ (fam.1 u q).2) h.1.1

end StableSplit
