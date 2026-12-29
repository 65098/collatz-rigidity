import ForestGateTimes
import GuardLinkTailClean

namespace ForestGateAvoidPrice
open ForestGateFamily IslandPortRatioFutureScale ForestSharpEdge GuardLinkTailClean
open IslandPortRatioRelayDrop IslandPortRatioRelayResult

def expn (n b : ℕ) := b-height n/50000

theorem price {n b : ℕ} (a : 2^128≤n) (l : height n/1000≤b) :
    stop n≤expn n b ∧ 2^expn n b+cost (2^expn n b+1) (Coord n) (5*height n-deadline n b)
      < 2^(b-height n/100000) := by
  obtain ⟨u,v,w⟩ := bounds a
  have h := ForestReversePrice.cap a
  have d : 8≤E n := by unfold E;omega
  have y : height n+1≤2^E n := by unfold IslandPortRatioDirectCost.ticks at v;omega
  constructor
  · unfold expn;omega
  have c : Fintype.card (Coord n)≤2^(E n+1) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ]
    exact Nat.mul_le_mul_right _ w
  have j : 5*height n-deadline n b+1≤2^(E n+3) := by rw [pow_add];omega
  have k : 2^expn n b+1≤2^(expn n b+1) := by
    have := Nat.two_pow_pos (expn n b)
    rw [pow_succ];omega
  have m := Nat.mul_le_mul (Nat.mul_le_mul k c) j
  rw [←pow_add,←pow_add] at m
  let r := expn n b+1+(E n+1)+(E n+3)
  have t : 2^expn n b≤2^r := Nat.pow_le_pow_right (by decide) (by unfold r;omega)
  apply lt_of_le_of_lt (b:=2^(r+1))
  · rw [pow_succ];unfold cost; unfold r at *;omega
  exact Nat.pow_lt_pow_right (by decide) (by unfold r expn;omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateAvoidPrice.price, #[`ForestReversePrice.cap,`IslandPortRatioFutureScale.bounds,
        `GuardLinkTailClean.cost,`Nat.pow_lt_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateAvoidPrice
