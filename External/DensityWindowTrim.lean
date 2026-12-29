import GuardArmStrip
import StripPreSeries

namespace DensityWindowTrim
open Finset Filter GateTest GuardArmStrip StripPreSeries Classical
noncomputable section

def shell (T L h : ℕ) : Finset ℕ :=
  (range (2*2^h)).filter fun x => 2^h ≤ x ∧ Strip T L x

def remaining (R : ℕ → Finset ℕ) (T L H : ℕ) : ℝ :=
  ∑ h ∈ range H, frac (fun k => shell T L k \ R k) h

theorem restore {R : ℕ → Finset ℕ} (s : Summable (frac R)) (T L H : ℕ) :
    mass T L H ≤ remaining R T L H + ∑' h, frac R h := by
  apply le_trans _ (add_le_add le_rfl (s.sum_le_tsum (range H)
    (fun _ _ => by unfold frac; positivity)))
  unfold remaining mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro h _
  rw [StripLaw.count]
  have eq : @Finset.filter ℕ (fun x => 2^h ≤ x ∧ Strip T L x) (fun _ => Classical.propDecidable _) (range (2*2^h)) = shell T L h := by
    ext x; simp [shell]
  rw [eq]
  unfold frac
  rw [← add_div, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le (shell T L h \ R h) (R h))
  apply card_le_card
  intro x hx
  by_cases e : x ∈ R h
  · exact mem_union_right _ e
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)

/-- The truncation height and the initial clock need only be jointly cofinal.
    No lower bound on the window length is required. -/
theorem convergence {R : ℕ → Finset ℕ} (s : Summable (frac R))
    (b : ∃ C : ℝ, ∀ N : ℕ, ∃ H ≥ N, ∃ T ≥ N, ∃ L, remaining R T L H ≤ C) :
    ∀ x, 0 < x → Converges x := by
  obtain ⟨C, bound⟩ := b
  intro x hx
  by_contra hn
  obtain ⟨K, p⟩ := persistent ⟨x,hx,hn⟩ (C + ∑' h, frac R h)
  obtain ⟨M, q⟩ := eventually_atTop.mp p
  obtain ⟨H, hH, T, hT, L, hL⟩ := bound (max K M)
  apply not_le_of_gt (q T (le_trans (le_max_right _ _) hT) L)
  have mono : mass T L K ≤ mass T L H :=
    sum_le_sum_of_subset_of_nonneg (range_mono (le_trans (le_max_left _ _) hH))
      (fun _ _ _ => by positivity)
  exact mono.trans ((restore s T L H).trans (add_le_add hL le_rfl))

theorem fromReject
    (b : ∃ C : ℝ, ∀ N : ℕ, ∃ H ≥ N, ∃ T ≥ N, ∃ L, remaining reject T L H ≤ C) :
    ∀ x, 0 < x → Converges x :=
  convergence StripPreSeries.full b

end

open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
      (`DensityWindowTrim.restore, #[`GuardArmStrip.mass, `StripLaw.count]),
      (`DensityWindowTrim.convergence, #[`GuardArmStrip.persistent, `DensityWindowTrim.restore]),
      (`DensityWindowTrim.fromReject, #[`StripPreSeries.full, `DensityWindowTrim.convergence])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"

end DensityWindowTrim
