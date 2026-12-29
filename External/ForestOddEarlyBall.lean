import ForestOddJoint

namespace ForestOddEarlyBall
open ForestGateFamily Clock24 Finset ForestOddDistance ForestOddBall

theorem ball {n u p x : ℕ} {S : Finset ℕ} (h : 2^128≤n) (T : u≤5*height n)
    (U : 47*height n/100≤u) (L : ∀ y∈S,odds y u=p)
    (H : ∀ y∈S,y≤2^(IslandPortRatioRelayTop.top n))
    (D : ∀ y∈S,(ForestOddDistance.diff x y u p).card≤height n/1000) :
    S.card ≤ 2^(45*height n/100) := by
  rcases S.eq_empty_or_nonempty with e|⟨z,Z⟩
  · simp [e]
  have size : 1000≤height n := by have := (StripPoolRates.room h).1;omega
  have P : p≤5*height n := (L z Z) ▸ (ForestGateFiber.oddCount z u).trans T
  let k := IslandPortRatioRelayTop.top n-u+1
  let d := height n/1000
  let A := small p d ×ˢ small u d ×ˢ range (2^k)
  have C : S.card≤A.card := by
    apply card_le_card_of_injOn (fun y => (ForestOddDistance.diff x y u p,times x y u p,y/2^u))
    · intro y Y
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),D y Y⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),
        (ForestOddDistance.bound ..).trans (D y Y)⟩,mem_range.mpr ?_⟩⟩
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos u)).mpr
      rw [←pow_add]
      exact (H y Y).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold k;omega))
    intro y Y w W e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    obtain ⟨b,c⟩ := Prod.mk.inj b
    have r := recover (L y Y) (L w W) a b
    have E := Nat.mod_add_div y (2^u)
    rw [r,c,Nat.mod_add_div] at E
    exact E.symm
  apply C.trans
  unfold A d
  rw [card_product,card_product,card_range]
  apply (Nat.mul_le_mul (ForestOddBall.bound P size)
    (Nat.mul_le_mul_right _ (ForestOddBall.bound T size))).trans
  rw [←pow_add,←pow_add]
  unfold k IslandPortRatioRelayTop.top
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  let n := `ForestOddEarlyBall.ball
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddDistance.recover,`ForestOddDistance.bound,`ForestOddBall.bound,
      `Finset.card_le_card_of_injOn,`Nat.mod_add_div] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddEarlyBall
