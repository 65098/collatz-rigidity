import GuardClockHot
import PortMatching

namespace MatchingFloor
open PortMatching IslandPortTower IslandLadderLog GuardClockPortFloor
open GuardClockOneBand GuardClockPortCost GateTest
noncomputable section

def charge (h n : ℕ) : ℝ :=
  bill h (step h) (root h) (2*(n:ℝ) / (2:ℝ)^(7*step h))

theorem transfer {h : ℕ} (c : Cover h) (n : ℕ) (a : mass c ≤ 2*(n:ℝ)) :
    quoteAt c ≤ charge h n := by
  unfold quoteAt charge bill fraction
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right a (by positivity)) (by positivity)) (by positivity)

/-- The same matching family works for every summable cutoff. -/
theorem forced (bad : ∃ x, 0 < x ∧ ¬Converges x) :
    ∃ S : ℕ → Finset (ℕ × ℕ), (∀ h, Matching h (S h)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℕ → ℝ, (∀ h, 0 ≤ b h) → Summable b →
    ∃ K : ℕ, ∀ J ≥ K,
      δ*J.sqrt ≤ ((block J).filter fun h => b h < charge h (S h).card).card := by
  choose S hs hc using existsMatching
  choose c v using hc
  obtain ⟨δ,p,f⟩ := GuardClockHot.interval bad
  refine ⟨S,hs,δ,p,fun b u s => ?_⟩
  obtain ⟨K,w⟩ := f b u s
  refine ⟨K,fun J j => (w J j c).trans ?_⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro h e
  obtain ⟨m,l⟩ := Finset.mem_filter.mp e
  exact Finset.mem_filter.mpr ⟨m,l.trans_le (transfer (c h) _ (v h))⟩

theorem clear {h n : ℕ} (p : 1 / ((h:ℝ)+1)^2 < charge h n) :
    2^(7*step h)*root h < 2*n*(6*step h+2)*(6*h+1)*(h+1)^2 := by
  have u : 1 ≤ root h := Nat.sqrt_le_sqrt
    (by have : 0 < step h := by unfold step; positivity
        omega : 1 ≤ depth h + step h)
  have r : (0:ℝ) < root h := by exact_mod_cast u
  unfold charge bill at p
  field_simp at p
  have w : (2:ℝ)^(7*step h)*root h <
      2*n*(6*(step h : ℝ)+2)*(6*(h:ℝ)+1)*((h:ℝ)+1)^2 := by
    linarith only [p]
  exact_mod_cast w

theorem square (bad : ∃ x, 0 < x ∧ ¬Converges x) :
    ∃ S : ℕ → Finset (ℕ × ℕ), (∀ h, Matching h (S h)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ, ∀ J ≥ K,
      δ*J.sqrt ≤ ((block J).filter fun h =>
        2^(7*step h)*root h < 2*(S h).card*(6*step h+2)*(6*h+1)*(h+1)^2).card := by
  obtain ⟨S,m,δ,p,f⟩ := forced bad
  have s : Summable (fun h : ℕ => 1 / ((h:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ)))
  obtain ⟨K,u⟩ := f _ (fun h => by positivity) s
  refine ⟨S,m,δ,p,K,fun J j => (u J j).trans ?_⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro h e
  obtain ⟨v,t⟩ := Finset.mem_filter.mp e
  exact Finset.mem_filter.mpr ⟨v,clear t⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`MatchingFloor.transfer, #[`GuardClockPortFloor.quoteAt, `MatchingFloor.charge]),
      (`MatchingFloor.forced, #[`PortMatching.existsMatching, `GuardClockHot.interval,
        `MatchingFloor.transfer]),
      (`MatchingFloor.clear, #[`MatchingFloor.charge]),
      (`MatchingFloor.square, #[`MatchingFloor.forced, `MatchingFloor.clear,
        `Real.summable_one_div_nat_pow])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end
end MatchingFloor
