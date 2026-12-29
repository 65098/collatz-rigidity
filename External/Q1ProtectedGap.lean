-- Lean 4.19.0 and 4.30.0-rc2. Only dependency: Snapshot/Clock24.
import Clock24

namespace Q1ProtectedGap
open CrossScale Clock24

/-- Every nontrivial arrival at a multiple of three comes from above. -/
theorem drop3 {x n : Nat} (p : run x n % 3 = 0) :
    run x n ≤ x ∧ (0 < n → 2 * run x n ≤ x) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, by omega⟩
  | succ n ih =>
    rw [run] at p ⊢
    have t : run x n % 3 = 0 ∧ 2 * T (run x n) = run x n := by
      unfold T at *
      split at p <;> split <;> omega
    have := (ih t.1).1
    omega

/-- A common target has a third ancestor strictly below the upper start.
    No minimality, synchrony, or aperiodicity assumption is needed. -/
theorem third {x q i j : Nat} (lo : 2*q ≤ x) (hi : x < 3*q)
    (odd : q % 2 = 1) (tri : q % 3 = 0)
    (hit : run x i = run (x+q) j) :
    ∃ s, 0 < s ∧ s < x+q ∧ s ≠ x ∧
       ∃ t ≤ max i j + 2, run s t = run x i := by
  by_cases a : x % 3 = 2
  · let s := (2*x-1)/3
    have e : T s = x := by unfold T s; split <;> omega
    refine ⟨s, ?_, ?_, ?_, 1+i, by omega, ?_⟩
    · unfold s; omega
    · unfold s; omega
    · unfold s; omega
    · rw [shifted, show run s 1 = x from e]
  by_cases b : x % 3 = 1
  · let s := (4*x-1)/3
    have e : T s = 2*x := by unfold T s; split <;> omega
    have g : run s 2 = x := by
      change T (T s) = x
      rw [e]
      unfold T
      split <;> omega
    refine ⟨s, ?_, ?_, ?_, 2+i, by omega, ?_⟩
    · unfold s; omega
    · unfold s; omega
    · unfold s; omega
    · rw [shifted,g]
  have d : 0 < i := by
    apply Classical.byContradiction
    intro h
    have eq : x = run (x+q) j := by simpa [show i=0 by omega,run] using hit
    have g := (drop3 (x:=x+q) (n:=j) (by omega)).2
    have pos : 0 < j := by
      apply Classical.byContradiction
      intro c
      rw [show j=0 by omega,run] at eq
      omega
    have := g pos
    omega
  have f : 0 < j := by
    apply Classical.byContradiction
    intro h
    have eq : run x i = x+q := by simpa [show j=0 by omega,run] using hit
    have := (drop3 (x:=x) (n:=i) (by omega)).1
    omega
  by_cases r : x % 2 = 0
  · have e : run x 1 = x/2 := by change T x = _; simp [T,r]
    refine ⟨x/2, by omega, by omega, by omega, i-1, by omega, ?_⟩
    rw [←e,←shifted,show 1+(i-1)=i by omega]
  have e : run (x+q) 1 = (x+q)/2 := by
    change T (x+q) = _
    simp [T,show (x+q)%2=0 by omega]
  refine ⟨(x+q)/2, by omega, by omega, by omega, j-1, by omega, ?_⟩
  rw [←e,←shifted,show 1+(j-1)=j by omega,hit]

theorem ternary {o x i j : Nat} (lo : 2*3^(o+1) ≤ x) (hi : x < 3*3^(o+1))
    (hit : run x i = run (x+3^(o+1)) j) :
    ∃ s, 0 < s ∧ s < x+3^(o+1) ∧ s ≠ x ∧
       ∃ t ≤ max i j + 2, run s t = run x i := by
  apply third lo hi _ _ hit
  · have e (k : Nat) : 3^k % 2 = 1 := by
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    exact e _
  · rw [Nat.pow_succ]; omega

#print axioms third
#print axioms ternary
end Q1ProtectedGap
