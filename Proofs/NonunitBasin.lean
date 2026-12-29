import FloorRoot
import PrimitiveRoots

namespace NonunitBasin
open FloorRoot CrossScale PrimitiveRoots WordCover OddCharge Classical

/-- A multiple of three has only the doubling predecessor. -/
theorem power {a x j : Nat} (ha : a%3=0) (h : run x j=a) : x=2^j*a := by
  induction j generalizing a with
  | zero => simpa [run] using h
  | succ j ih =>
    rw [run,T] at h
    have e : run x j=2*a := by split at h <;> omega
    rw [ih (by omega : (2*a)%3=0) e, Nat.pow_succ, Nat.mul_assoc]

theorem unique {a N x y : Nat} (ha : a%3=0)
    (lx : N≤x) (hx : x<2*N) (ly : N≤y) (hy : y<2*N)
    (p : Hits a x) (q : Hits a y) : x=y := by
  obtain ⟨i,u⟩ := p
  obtain ⟨j,v⟩ := q
  have gap (r s : Nat) (h : r<s) : 2*(2^r*a) ≤ 2^s*a := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
  rw [power ha u] at lx hx ⊢
  rw [power ha v] at ly hy ⊢
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := gap i j h; omega
  · rw [h]
  · have := gap j i h; omega

/-- The empty shell and the zero target are included. -/
theorem shell {a : Nat} (ha : a%3=0) (N : Nat) :
    tally (fun i => Hits a (N+i)) N ≤ 1 := by
  suffices ∀ k≤N, tally (fun i => Hits a (N+i)) k ≤ 1 from this N (Nat.le_refl _)
  intro k
  induction k with
  | zero => simp [tally,bill]
  | succ k ih =>
    intro hk
    unfold tally
    rw [bill]
    by_cases e : Hits a (N+k)
    · have zero : tally (fun i => Hits a (N+i)) k ≤ bill (fun _ => 0) k := by
        unfold tally
        apply HubVariance.mono
        intro i hi
        have no : ¬Hits a (N+i) := by
          intro p
          have := unique (N:=N) ha (by omega) (by omega) (by omega) (by omega) p e
          omega
        simp [bit,no]
      rw [Competition.empty] at zero
      rw [show bit (Hits a (N+k))=1 by simp [bit,e]]
      exact Nat.add_le_add_right zero 1
    · rw [show bit (Hits a (N+k))=0 by simp [bit,e],Nat.add_zero]
      exact ih (by omega)

end NonunitBasin
