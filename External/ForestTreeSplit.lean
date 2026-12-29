import ForestTreeCount
import ForestGridResult

namespace ForestTreeSplit
open ForestGateFamily GuardDualTable Finset IslandPortRatioDirectPack IslandPortRatioRelayDrop

theorem split {n b c : ℕ} (a : 2^128≤n) {D : ℕ → Data n} (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    {S : Finset ℕ} (s : S⊆range (sizeN n)) (l : stop n≤c)
    (u : c≤IslandPortRatioRelayTop.top n) (gap : b+33*height n/1000000≤c)
    (big : 2^(ForestGridSize.width n-(b+height n/50000))<S.card) :
    ∃ A⊆S,2^(c-(b+33*height n/1000000))<A.card ∧
      ∀ i∈A,∀ k∈A,i≠k → ∀ j d j' d',IslandPortRatioRelayMatch.mark c (D i) j d≠
        IslandPortRatioRelayMatch.mark c (D k) j' d' := by
  let F := fun (j : Fin (n+1) × Bool) i => IslandPortRatioRelayMatch.mark c (D i) j.1 j.2
  have cap (j) (y : ℕ) : (S.filter (fun i => F j i=y)).card ≤ 2^(995001*height n/1000000-c) := by
    apply ForestGridUpper.bound (y:=y) a p r ((filter_subset ..).trans s) l u
    intro i I
    exact ⟨j.1,j.2,(mem_filter.mp I).2⟩
  have size := (IslandPortRatioFutureScale.bounds a).1
  unfold IslandPortRatioFutureScale.E at size
  have coord : Fintype.card (Fin (n+1) × Bool) ≤ 2^(n+2) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have price : Fintype.card (Fin (n+1) × Bool)^2 * 2^(995001*height n/1000000-c) *
      2^(c-(b+33*height n/1000000)) < S.card := by
    apply lt_of_le_of_lt _ big
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left coord 2)))
    rw [←pow_mul,←pow_add,←pow_add]
    unfold IslandPortRatioRelayTop.top at u
    unfold ForestGridSize.width
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨A,v,w,g⟩ := ForestSharpSelect.select S F _ _ cap Fintype.card_pos price
  exact ⟨A,v,w,fun i I k K e j d j' d' => g i I k K e (j,d) (j',d')⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeSplit.split, #[`ForestGridUpper.bound,`ForestSharpSelect.select,
        `IslandPortRatioFutureScale.bounds])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTreeSplit
