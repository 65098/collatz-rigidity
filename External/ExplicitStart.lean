import StripPrice

namespace ExplicitStart
open StripExtensions IslandRestart Clock24 CrossScale

theorem zeroPair (n : ℕ) : run 0 n = 0 ∧ odds 0 n = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp only [run, odds, ih.1, ih.2]; exact ⟨rfl,trivial⟩

theorem onePair (n : ℕ) : run 1 (2*n) = 1 ∧ odds 1 (2*n) = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [run, odds, ih.1, ih.2]
    exact ⟨rfl,rfl⟩

theorem start (g : ℕ) (p : 0<g) : Start (2*g) (2*g) g 0 1 := by
  have early (x u : ℕ) (r : u < 2*g) : ¬Hit (2*g) x u := by
    unfold Hit
    exact not_le.mpr ((Nat.pow_lt_pow_right (by decide : 1<2) r).trans_le
      (Nat.le_mul_of_pos_left _ (by positivity)))
  refine ⟨⟨?_,early 0⟩,?_,?_⟩
  · simp [Hit,(zeroPair _).2]
  · intro u l
    rcases l.eq_or_lt with rfl | r
    · unfold Hit
      rw [(onePair g).2]
      exact not_le.mpr (lt_mul_of_one_lt_left (by positivity) (one_lt_pow₀ (by decide) p.ne'))
    · exact early 1 u r
  · simp [(onePair g).2,(zeroPair _).2]

-- The denominator includes t = 0, where the left source is zero.
theorem dense (g : ℕ) (p : 0<g) :
    1-4/Real.exp (g/2048:ℝ) ≤ ((StripPrice.passes (2*g) (2*g) g 0 1).card:ℝ)/2^(16*g) :=
  StripPrice.dense p (start g p)

theorem positive (g t : ℕ) (p : 0<g) (q : 0<t) :
    0 < 2^(2*g)*t ∧ Start (2*g) (2*g) g (2^(2*g)*t) (1+2^(2*g)*t) := by
  exact ⟨by positivity, by simpa only [zero_add] using lifts (start g p) t⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ExplicitStart.start, #[`ExplicitStart.onePair, `ExplicitStart.zeroPair]),
      (`ExplicitStart.positive, #[`ExplicitStart.start, `StripExtensions.lifts]),
      (`ExplicitStart.dense, #[`ExplicitStart.start, `StripPrice.dense])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ExplicitStart
