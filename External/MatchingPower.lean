import PortMatching
import GuardClockPower

namespace MatchingPower
open IslandPortTower IslandLadderLog PortMatching GuardClockPower
open GuardClockOneBand GuardClockPortFloor GateTest
noncomputable section

private theorem side (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ)
    (inj : Set.InjOn f (S : Set (ℕ × ℕ))) (w : ℕ → ℝ) (pos : ∀ i, 0 ≤ w i)
    (Y : Finset ℕ) (incl : ∀ p ∈ S, 0 < w (f p) → f p ∈ Y) :
    ∑ p ∈ S, w (f p) ≤ ∑ i ∈ Y, w i := by
  rw [← Finset.sum_image inj]
  let A := S.image f ∩ Y
  have e : ∑ i ∈ A, w i = ∑ i ∈ S.image f, w i := by
    apply Finset.sum_subset (Finset.inter_subset_left)
    intro i hi hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact le_antisymm (le_of_not_gt fun g => hn (Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨p,hp,rfl⟩,incl p hp g⟩)) (pos _)
  rw [← e]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun i _ _ => pos i)

theorem dual {h : ℕ} {S : Finset (ℕ × ℕ)} (m : Matching h S) (c : Cover h) :
    (S.card : ℝ) ≤ mass c := by
  have hit := fun p hp => c.hit _ _ (m.1 p hp)
  calc
    _ = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ S, (c.w p.1 + c.u p.2) := Finset.sum_le_sum fun p hp => (hit p hp).2.2
    _ ≤ mass c := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (side S Prod.fst m.2.1 c.w c.pos c.Y fun p hp => (hit p hp).1)
        (side S Prod.snd m.2.2 c.u c.nonneg c.Z fun p hp => (hit p hp).2.1)

theorem many (bad : ∃ x, 0 < x ∧ ¬Converges x) :
    ∃ S : ℕ → Finset (ℕ × ℕ), (∀ h, Matching h (S h)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 1 < p → ∃ K : ℕ, ∀ J ≥ K,
      δ*J.sqrt ≤ ((block J).filter fun h =>
        threshold p h * (2:ℝ)^(7*step h) < 2*((S h).card:ℝ)).card := by
  choose S hs hc using existsMatching
  choose c v using hc
  obtain ⟨δ,a,t⟩ := GuardClockPower.many bad
  refine ⟨S,hs,δ,a,fun p l => ?_⟩
  obtain ⟨K,g⟩ := t p l
  refine ⟨K,fun J j => (g J j c).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  intro h e
  obtain ⟨u,q⟩ := Finset.mem_filter.mp e
  unfold fraction at q
  exact Finset.mem_filter.mpr ⟨u,((lt_div_iff₀ (by positivity)).mp q).trans_le (v h)⟩
open Lean in
run_cmd do
  for (n,deps) in #[
      (``side, #[`Finset.sum_image, `Finset.sum_subset]),
      (`MatchingPower.dual, #[``side, `IslandPortTower.Cover.hit]),
      (`MatchingPower.many, #[`GuardClockPower.many, `PortMatching.existsMatching])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end
end MatchingPower
