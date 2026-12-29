import ForestMixedResult

namespace ForestMixedThreshold
open ForestGateFamily ForestMixedPrice Finset
variable {n a b c r k : ℕ}

theorem width (h : 2^128≤n) (le : a≤c) (v : r≤c-a) (l : depth n a c r≤k) :
    2^(c+2-a)*(5*height n+1)≤2^r*3^k := by
  apply le_trans _ (Nat.mul_le_mul_left (2^r) (Nat.pow_le_pow_right (by decide : 0<3) l))
  rw [show c+2-a=r+(c+2-(a+r)) by omega,pow_add,mul_assoc,depth,Nat.sub_sub]
  exact Nat.mul_le_mul_left _ (ForestTernaryMod.width h (by omega))

theorem gap (h : 2^128≤n) (d : b+300*height n/1000000≤a) (le : a≤c) (v : r≤c-a) :
    depth n a c r + 120*height n/1000000 < depth n b c r := by
  have := (StripPoolRates.room h).1
  unfold depth
  omega

theorem pick (h : 2^128≤n) (d : b+300*height n/1000000≤a) (le : a≤c) (v : r≤c-a)
    (E : Finset ℕ) (e : E.card<120*height n/1000000) :
    ∃ k<depth n b c r, k∉E ∧ depth n a c r≤k ∧ 2^(c+2-a)*(5*height n+1)≤2^r*3^k := by
  have p : ¬ Ico (depth n a c r) (depth n b c r) ⊆ E := by
    intro s
    have g := gap h d le v
    have m := card_le_card s
    rw [Nat.card_Ico] at m
    omega
  obtain ⟨j,J,w⟩ := not_subset.mp p
  obtain ⟨l,u⟩ := mem_Ico.mp J
  exact ⟨j,u,w,l,width h le v l⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMixedThreshold.width, #[`ForestTernaryMod.width,`Nat.pow_le_pow_right]),
      (`ForestMixedThreshold.gap, #[`ForestMixedPrice.depth,`StripPoolRates.room]),
      (`ForestMixedThreshold.pick, #[`ForestMixedThreshold.width,`ForestMixedThreshold.gap,`Nat.card_Ico])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestMixedThreshold
