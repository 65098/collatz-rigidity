import ForestWindowEnergy
namespace ForestWindowFloor
open ForestGateFamily GuardLinkTopWindow StripPreSpan
theorem floorBound {n w u s : ℕ} (a : 2^128≤n) (low : 2^(87*height n/100)<w)
    (cap : w≤GuardLinkTopWindow.K n) (e : w^2 ≤ u*(w+8*GuardLinkTopWindow.K n*(s+2))) :
    2^(745*height n/1000-10)<u*(s+3) := by
  have big := (StripPoolRates.room a).1
  by_contra! h
  have q : w^2≤2^(745*height n/1000-10)*(8*GuardLinkTopWindow.K n) := by
    apply e.trans
    apply le_trans _ (Nat.mul_le_mul_right _ h)
    rw [mul_assoc u (s+3)]
    apply Nat.mul_le_mul_left
    linarith only [cap,Nat.zero_le (GuardLinkTopWindow.K n)]
  unfold GuardLinkTopWindow.K g at q
  rw [show (8:ℕ)=2^3 by decide,←pow_add,←pow_add] at q
  have r := Nat.pow_lt_pow_left low (show 2≠0 by decide)
  rw [←pow_mul] at r
  exact (r.trans_le q).not_ge (Nat.pow_le_pow_right (by decide) (by omega))
open Lean in
run_cmd do
  let n := `ForestWindowFloor.floorBound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPoolRates.room, `GuardLinkTopWindow.K, `Nat.pow_lt_pow_left, `Nat.pow_le_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestWindowFloor
