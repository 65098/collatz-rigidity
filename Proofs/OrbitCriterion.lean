import Proofs.OrbitCount
import Proofs.GuardAdjacent

namespace OrbitCriterion
open CrossScale Clock24 GateTest PrimitiveRoots WordCover Classical

def Miss (d t : Nat) :=
  run t d ≠ run (t+1) d ∧ run t d ≠ run (t+1) (d+1)

/-- A finite window can use one common deadline and tolerate some misses. -/
theorem criterion :
    (∀ x, 0<x → Converges x) ↔
    ∀ L, ∃ h≥L, ∃ d, tally (fun t => 2^h≤4*t ∧ Miss d t) (2*2^h) ≤ (h-2)/10 := by
  constructor
  · intro all L
    let N := 2*2^L
    have bound (t : Nat) : ∃ b, ∀ i, (0<t ∧ run t i=1 ∧ ∀ j, run t j=1 → i≤j) → i≤b := by
      by_cases p : 0<t
      · obtain ⟨i,h⟩ := all t p
        exact ⟨i,fun j g => g.2.2 i h⟩
      exact ⟨0,fun _ g => False.elim (p g.1)⟩
    obtain ⟨d,cap⟩ := PairTrace.bound _ bound N
    have near (t : Nat) (p : 0<t) (l : t≤N) : run t d=1 ∨ run t d=2 := by
      obtain ⟨i,e,m⟩ := FloorUnion.least (all t p)
      have u := cap t l i ⟨p,e,m⟩
      rw [← Nat.add_sub_of_le u,shifted,e]
      exact GuardImpostor.pair _
    refine ⟨L,Nat.le_refl _,d,?_⟩
    suffices z : tally (fun t => 2^L≤4*t ∧ Miss d t) N = 0 by
      exact Nat.le_trans (Nat.le_of_eq z) (Nat.zero_le _)
    apply Nat.eq_zero_of_le_zero
    unfold tally
    apply FloorUnion.cover _ (fun _ _ => False)
    · intro t l h
      have := Nat.two_pow_pos L
      have p := h.1
      obtain ⟨b,c⟩ := h.2
      have e := near t (by omega) (by omega)
      have f := near (t+1) (by omega) l
      rw [run] at c
      rcases e with x|x <;> rcases f with y|y <;> rw [x,y] at b c <;> simp [T] at b c
    · intro i l;omega
  · intro windows x p
    apply Classical.byContradiction
    intro bad
    obtain ⟨H,b⟩ := OrbitCount.separated ⟨x,p,bad⟩
    obtain ⟨h,l,d,w⟩ := windows (H+2)
    have low := b h (by omega) ((h-2)/10) (by omega)
    apply Nat.not_succ_le_self ((h-2)/10)
    refine Nat.le_trans low (Nat.le_trans ?_ w)
    unfold tally
    apply HubVariance.mono
    intro t _
    by_cases z : 2^h≤4*t ∧ ∀ i j, run t i≠run (t+1) j
    · have m : Miss d t := ⟨z.2 _ _,z.2 _ _⟩
      simp [bit,z,z.1,m]
    · simp [bit,z]

end OrbitCriterion
