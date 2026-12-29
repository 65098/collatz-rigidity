import CollatzPredecessorDensity
import Proofs.DensityBridge

/-!
The external theorem uses ordinary Collatz steps and counts positive starts
strictly below a cutoff. The local theorem uses shortcut steps and an
integer multiplier. Both conversions are proved here.
-/

namespace CollatzDensity
open CollatzResearch CollatzPredecessorDensity

theorem ordinaryStep (x : ℕ) : Erdos1135.collatzStep x = TriplePath.C x := by
  change CollatzConjecture.collatzStep x = _
  by_cases h : Even x
  · simp [CollatzConjecture.collatzStep, TriplePath.C, h, Nat.even_iff.mp h]
  · simp [CollatzConjecture.collatzStep, TriplePath.C, h, mt Nat.even_iff.mpr h]

theorem ordinaryOrbit (x t : ℕ) :
    Erdos1135.collatzStep^[t] x = TriplePath.orbit x t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ordinaryStep, TriplePath.orbit, ih]

theorem reachesOne (x : ℕ) : Reaches x 1 ↔ GateTest.Converges x := by
  rw [← ordinary_iff_shortcut]
  change (∃ t, Erdos1135.collatzStep^[t] x = 1) ↔ ∃ t, TriplePath.orbit x t = 1
  simp only [ordinaryOrbit]

theorem badMember (x : ℕ) :
    x ∈ nonconvergentStarts ↔ 0 < x ∧ ¬ GateTest.Converges x := by
  change (0 < x ∧ ¬ Reaches x 1) ↔ _
  rw [reachesOne]

theorem countPrefix (N : ℕ) : countBelow nonconvergentStarts N = badPrefix N := by
  classical
  unfold countBelow Erdos1135.Terras.natCount badPrefix FoldShell.sum
  cases N with
  | zero => simp [OddCharge.bill]
  | succ n =>
    rw [Nat.succ_sub_one]
    induction n with
    | zero =>
      rw [Nat.count_succ]
      simp only [badMember]
      simp [OddCharge.bill]
    | succ n ih =>
      rw [Nat.count_succ, ih, OddCharge.bill, Nat.add_comm 1 n]
      by_cases h : GateTest.Converges (n+1)
      · have r : ∃ i, CrossScale.run (n+1) i = 1 := h
        simp only [badMember]
        simp [h, FoldShell.live, r]
      · have r : ¬ ∃ i, CrossScale.run (n+1) i = 1 := h
        simp only [badMember]
        simp [h, FoldShell.live, r]

theorem density (h : ∃ x, 0 < x ∧ ¬ GateTest.Converges x) :
    ∃ c N₀ : ℕ, ∀ N ≥ N₀, N ≤ c * badPrefix N := by
  obtain ⟨x, hx, bad⟩ := h
  obtain ⟨r, hr, N₀, lower⟩ :=
    nonconvergence_positive_lower_density_of_counterexample
      ⟨x, hx, fun reach => bad ((reachesOne x).mp reach)⟩
  obtain ⟨c, hc⟩ := exists_nat_gt (1 / r)
  have one : (1 : ℝ) ≤ (c : ℝ) * r := ((div_lt_iff₀ hr).mp hc).le
  refine ⟨c, N₀, ?_⟩
  intro N hN
  have bound := lower N hN
  rw [countPrefix] at bound
  have t : (N : ℝ) ≤ ((c * badPrefix N : ℕ) : ℝ) := by
    calc
      (N : ℝ) = 1 * N := (one_mul _).symm
      _ ≤ ((c : ℝ) * r) * N := mul_le_mul_of_nonneg_right one (Nat.cast_nonneg N)
      _ = (c : ℝ) * (r * N) := mul_assoc _ _ _
      _ ≤ (c : ℝ) * badPrefix N := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg c)
      _ = _ := (Nat.cast_mul _ _).symm
  exact Nat.cast_le.mp t

/-- The remaining hypothesis is a sparse subsequence of endpoint omissions.
The depth is allowed to vary with the scale. -/
theorem convergenceFromSparse
    (sparse : ∀ A L : ℕ, ∃ N d, L < N ∧ A * MultiCover.tail N d N N < N) :
    ∀ x, 0 < x → GateTest.Converges x :=
  convergenceFromShells density sparse

/-- The same positive lower bound, uniformly on every sufficiently large dyadic shell. -/
theorem shellDensity (h : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ c N₀ : ℕ, ∀ N≥N₀, N ≤ c * FoldShell.sum FoldShell.live N N := by
  obtain ⟨c,L,g⟩ := density h
  refine ⟨2*c*(2*c),L+1,?_⟩
  intro N hN
  exact shellLower N (2*c) c (by omega) (g N (by omega))
    (Nat.le_of_lt Nat.lt_two_pow_self)

/-- An exact reduction. This does not supply the sparse estimates. -/
theorem sparse_iff_convergence :
    (∀ A L : ℕ, ∃ N d, L<N ∧ A*MultiCover.tail N d N N<N) ↔
    ∀ x, 0<x → GateTest.Converges x := by
  refine ⟨convergenceFromSparse, fun all => sparseIff.mpr ?_⟩
  intro A L
  have z : FoldShell.sum FoldShell.live (L+1) (L+1) = 0 := by
    unfold FoldShell.sum
    have zero (i : ℕ) : FoldShell.live (L+1+i)=0 := by
      exact if_pos (show ∃ j, CrossScale.run (L+1+i) j = 1 from all _ (by omega))
    simp only [zero, Competition.empty]
  exact ⟨L+1, by omega, by rw [z,Nat.mul_zero];omega⟩

#print axioms shellDensity
#print axioms sparse_iff_convergence
#print axioms density
#print axioms convergenceFromSparse

end CollatzDensity
