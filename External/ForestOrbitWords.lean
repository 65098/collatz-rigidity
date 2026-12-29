import ForestOrbitPack
import StripPoolShieldCap
namespace ForestOrbitWords
open StripPoolShield StripPoolShieldJoint StripPoolPhase StripPoolCharge StripPreSpan
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open StripNearTest StripPoolAfter GuardDualSlope IslandPortRatioPoolWord Finset Classical
open IslandPortRatioFineJoint GuardDualTable
noncomputable section
def span (n : ℕ) := 3*height n/5

theorem size {n : ℕ} (a : 2^128≤n) :
    span n≤depth n ∧ 3^span n<GuardLinkTopWindow.K n := by
  have H := (StripPoolRates.room a).1
  constructor
  · unfold depth horizon
    rw [Nat.le_div_iff_mul_le (by decide : 0<8)]
    have j : 2^speed n≥2^20*(speed n-20+1) := by
      have r := Nat.lt_two_pow_self (n:=speed n-20)
      exact (Nat.mul_le_mul_left _ r).trans (by rw [←pow_add,Nat.add_sub_of_le (by unfold speed;omega : 20≤speed n)])
    unfold span speed at *
    omega
  · have r : 3^span n ≤ (3^5)^(span n/5+1) := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply lt_of_le_of_lt (r.trans (Nat.pow_le_pow_left (by decide : 3^5≤2^8) _))
    rw [←pow_mul]
    unfold span GuardLinkTopWindow.K g
    exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem words {n : ℕ} {f : ℕ → Sample n} {E W : Finset ℕ} {r : ℕ → ℕ → ℕ}
    (a : 2^128≤n) (p : ∀ i∈E,real (F f i)) (ne : E.Nonempty)
    (c : Protected f E W 0) (g : ∀ x∈W,RowsAt f x E (r x)) :
    W.card*(span n+1)≤GuardLinkTopWindow.K n := by
  obtain ⟨m,M⟩ := ne
  let z := fun x => out (atRow (F f m) (r x m)) 0 false
  apply ForestOrbitPack.pack W z _ _ (size a).1 (size a).2
  · intro x X
    exact StripPoolFour.inside a (IslandPortRatioPoolWord.info (p m M) ((g x X).1 m M).1 0).1 0 false
  intro x X y Y h
  have u := (g x X).1 m M
  have v := (g y Y).1 m M
  exact (c x X y Y h m M m M _ u.1 _ v.1 u.2.1 v.2.1 0 false).1 0 false
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestOrbitWords.size, #[`StripPoolRates.room, `Nat.lt_two_pow_self, `Nat.pow_lt_pow_right]),
      (`ForestOrbitWords.words, #[`ForestOrbitWords.size, `ForestOrbitPack.pack,
        `StripPoolFour.inside, `IslandPortRatioPoolWord.info])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOrbitWords
