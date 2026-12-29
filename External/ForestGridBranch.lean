import ForestGridUpper
import ForestGridSize

namespace ForestGridBranch
open ForestGateFamily GuardDualTable Finset IslandPortRatioDirectPack IslandPortRatioRelayDrop

theorem many {n b c : ℕ} (a : 2^128≤n) {D : ℕ → Data n} (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    {S : Finset ℕ} (s : S⊆range (sizeN n)) (l : stop n≤c)
    (u : c≤IslandPortRatioRelayTop.top n) (gap : b+32*height n/1000000≤c)
    (big : 2^(ForestGridSize.width n-(b+height n/50000))<S.card) (Y : ℕ → ℕ)
    (h : ∀ i∈S,∃ j d,IslandPortRatioRelayMatch.mark c (D i) j d=Y i) :
    2^(c-(b+32*height n/1000000))<(S.image Y).card := by
  have cap (z) (_ : z∈S.image Y) :
      (S.filter (fun i => Y i=z)).card ≤ 2^(995001*height n/1000000-c) := by
    apply ForestGridUpper.bound (y:=z) a p r ((filter_subset ..).trans s) l u
    intro i I
    obtain ⟨t,e⟩ := mem_filter.mp I
    rw [←e]
    exact h i t
  have v : S.card ≤ (S.image Y).card * 2^(995001*height n/1000000-c) := by
    rw [card_eq_sum_card_fiberwise (t:=S.image Y) (f:=Y) (fun _ i => mem_image_of_mem Y i)]
    exact sum_le_card_nsmul _ _ _ cap
  by_contra! e
  have w := v.trans (Nat.mul_le_mul_right _ e)
  rw [←pow_add] at w
  apply big.not_ge
  apply w.trans
  have := (StripPoolRates.room a).1
  unfold ForestGridSize.width
  unfold IslandPortRatioRelayTop.top at u
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGridBranch.many, #[`ForestGridUpper.bound,`Finset.card_eq_sum_card_fiberwise,
        `Finset.sum_le_card_nsmul,`ForestGridSize.width])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGridBranch
