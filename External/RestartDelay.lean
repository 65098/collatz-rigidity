import IslandRestartStrip
import IslandRestartClock
import GuardClockTrack

namespace RestartDelay
open IslandRestartClock GuardArmLayers

theorem track {k x : ℕ} (p : Track k x) : GuardClockTrack.Track k x := by
  intro i l
  have := p i (by omega)
  omega

theorem delay {h x T : ℕ} (l : 2^h ≤ x) (p : Track (h/8) x) (f : Test T x) :
    56*h+605*(h/8) ≤ 56*(T+1) :=
  GuardClockTrack.delay (by omega) l (track p) f

theorem exclude {h x T : ℕ} (a : 128 ≤ h) (l : 2^h ≤ x)
    (p : Track (h/8) x) (u : 9*T ≤ 20*h) : ¬Test T x := by
  intro f
  have := delay l p f
  omega

open GuardRunStack GuardArmStrip IslandRestartMass Filter PrimitiveRoots

/-- Discard the shells strictly above the cutoff 8T/19. -/
def early (T h : ℕ) := 8*T < 19*h

theorem failure_of_early {T L h x : ℕ} (a : 512 ≤ h) (l : 2^h ≤ x)
    (t : early T h) (w : Strip T L x) : failure h x := by
  by_contra n
  exact Nat.not_lt_of_ge (IslandRestartStrip.stripTime a l n w) t

instance (T h : ℕ) : Decidable (early T h) := by unfold early; infer_instance

noncomputable def discarded (T L H : ℕ) :=
  ∑ h ∈ Finset.range H, if early T h then
    rate (fun j x => 2^j ≤ x ∧ Strip T L x) h else 0

theorem cutoff (N T L H : ℕ) (a : 512 ≤ N) (l : 19*N ≤ 8*T) :
    discarded T L H ≤ ∑' i : ℕ, rate failure (i+N) := by
  unfold discarded
  rw [← Finset.sum_filter]
  let A := (Finset.range H).filter (early T)
  have lo {h : ℕ} (p : h ∈ A) : N ≤ h := by
    have b := (Finset.mem_filter.mp p).2
    unfold early at b
    omega
  have inj : Set.InjOn (fun h : ℕ => h-N) (A : Set ℕ) := by
    intro i u j v e
    have := lo u
    have := lo v
    dsimp at e
    omega
  have v := ((summable_nat_add_iff N).mpr IslandRestartMass.paid).sum_le_tsum
    (A.image (fun h => h-N)) (fun _ _ => by unfold rate; positivity)
  rw [Finset.sum_image inj] at v
  apply le_trans _ v
  apply Finset.sum_le_sum
  intro h u
  rw [Nat.sub_add_cancel (lo u)]
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold tally
  apply HubVariance.mono
  intro x _
  by_cases p : 2^h ≤ x ∧ Strip T L x
  · have b := failure_of_early (a.trans (lo u)) p.1 (Finset.mem_filter.mp u).2 p.2
    simp [WordCover.bit,p,b]
  simp [WordCover.bit,p]

theorem tiny (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ T in atTop, ∀ L H, discarded T L H < ε := by
  obtain ⟨n,s⟩ := eventually_atTop.1
    ((tendsto_sum_nat_add (rate failure)).eventually (gt_mem_nhds p))
  let N := max 512 n
  filter_upwards [eventually_ge_atTop (19*N)] with T l
  intro L H
  exact (cutoff N T L H (le_max_left _ _) (by omega)).trans_lt (s N (le_max_right _ _))

noncomputable def item (T L h : ℕ) :=
  if early T h then rate (fun j x => 2^j ≤ x ∧ Strip T L x) h else 0

theorem total (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ T in atTop, ∀ L, Summable (item T L) ∧ (∑' h, item T L h) < ε := by
  filter_upwards [tiny (ε/2) (by positivity)] with T u
  intro L
  have nn (h : ℕ) : 0 ≤ item T L h := by
    unfold item
    split
    · unfold rate; positivity
    exact le_rfl
  have b (H : ℕ) : ∑ h ∈ Finset.range H, item T L h ≤ ε/2 := (u L H).le
  exact ⟨summable_of_sum_range_le nn b,
    (Real.tsum_le_of_sum_range_le nn b).trans_lt (half_lt_self p)⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`RestartDelay.failure_of_early, #[`IslandRestartStrip.stripTime]),
      (`RestartDelay.cutoff, #[`RestartDelay.failure_of_early, `IslandRestartMass.paid]),
      (`RestartDelay.total, #[`RestartDelay.tiny]),
      (`RestartDelay.tiny, #[`RestartDelay.cutoff]),
      (`RestartDelay.track, #[`IslandRestartClock.Track, `GuardClockTrack.Track]),
      (`RestartDelay.delay, #[`RestartDelay.track, `GuardClockTrack.delay]),
      (`RestartDelay.exclude, #[`RestartDelay.delay])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end RestartDelay
