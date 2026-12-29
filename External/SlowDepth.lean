import StripMinimum

namespace SlowDepth
open StripMinimum GateTest Filter CollatzGoal WordCover

noncomputable def perm (T N : ℕ) := ∑ h ∈ Finset.range N, limitRow T h

theorem mono {T U N M : ℕ} (t : T ≤ U) (n : N ≤ M) : perm T N ≤ perm U M := by
  unfold perm
  refine (Finset.sum_le_sum (g:=limitRow U) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono n)
      (fun _ _ _ => by unfold limitRow; positivity))
  intro h _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply HubVariance.mono
  intro x _
  by_cases e : 2^h ≤ x ∧ OpenEdge T x
  · have f : 2^h ≤ x ∧ OpenEdge U x :=
      ⟨e.1, stays ((Nat.two_pow_pos h).trans_le e.1) t e.2.1, e.2.2⟩
    simp [bit,e,f]
  simp [bit,e]

/-- Every fixed prefix is eventually included, even if H moves down between steps. -/
theorem dominates (H : ℕ → ℕ) (g : Tendsto H atTop atTop) (U : ℕ) :
    ∀ᶠ T in atTop, floorMass U ≤ perm T (H T) := by
  filter_upwards [eventually_ge_atTop U, g.eventually (eventually_ge_atTop (depth U))]
    with T t n
  exact mono t n

theorem diverges (H : ℕ → ℕ) (g : Tendsto H atTop atTop)
    (bad : ∃ x, 0 < x ∧ ¬Converges x) :
    Tendsto (fun T => perm T (H T)) atTop atTop := by
  obtain ⟨x,p,q⟩ := bad
  apply tendsto_atTop.2
  intro C
  have u : ∃ U, C < floorMass U := by
    by_contra! e
    exact q (CollatzGoal.convergence_of_finalBound (bound_iff.mpr ⟨C,e⟩) x p)
  obtain ⟨U,l⟩ := u
  exact (dominates H g U).mono (fun _ b => l.le.trans b)

theorem criterion (H : ℕ → ℕ) (g : Tendsto H atTop atTop) :
    FinalBound ↔ ∃ C : ℝ, ∃ᶠ T in atTop, perm T (H T) ≤ C := by
  rw [bound_iff]
  constructor
  · rintro ⟨C,b⟩
    refine ⟨C,Eventually.frequently (Eventually.of_forall fun T => ?_)⟩
    apply le_trans _ (b (T + 12 * H T))
    exact mono (by omega) (by unfold depth; omega)
  · rintro ⟨C,b⟩
    refine ⟨C, fun U => ?_⟩
    obtain ⟨T,t,u⟩ := (b.and_eventually (dominates H g U)).exists
    exact u.trans t

open Lean in
run_cmd do
  for (n,deps) in #[
      (`SlowDepth.mono, #[`StripMinimum.stays, `HubVariance.mono]),
      (`SlowDepth.dominates, #[`SlowDepth.mono]),
      (`SlowDepth.diverges, #[`SlowDepth.dominates, `StripMinimum.bound_iff,
        `CollatzGoal.convergence_of_finalBound]),
      (`SlowDepth.criterion, #[`SlowDepth.dominates, `SlowDepth.mono, `StripMinimum.bound_iff])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end SlowDepth
