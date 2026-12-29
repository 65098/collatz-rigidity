import ForestOddJoint

namespace ForestOddEarlyClock
open ForestGateFamily ForestOddTight Finset CrossScale Clock24

theorem clock {n u p : ℕ} {W : Finset ℕ} (h : 2^128≤n)
    (B : 2^(height n/3+gate n-40*height n/1000000)<2*W.card)
    (L : ∀ x∈W,run x u≤2^gate n ∧ odds x u=p) :
    height n/3+3*(p/2) ≤ u+height n/1000 := by
  let c := height n/3+gate n-40*height n/1000000
  have size := (scale h).1
  unfold IslandPortRatioFutureScale.E at size
  have pos : 0<c := by unfold c;omega
  have ex : ∃ x∈W, 2^(c-1)≤x := by
    by_contra! e
    have s : W⊆range (2^(c-1)) := fun x X => mem_range.mpr (e x X)
    have b := card_le_card s
    rw [card_range] at b
    have d := Nat.mul_le_mul_left 2 b
    rw [←pow_succ',Nat.sub_add_cancel pos] at d
    exact B.not_ge d
  obtain ⟨x,X,v⟩ := ex
  have t := ForestOddWeight.time (c:=c) v (L x X).1
  rw [(L x X).2] at t
  unfold c at t
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddEarlyClock.clock, #[`ForestOddTight.scale,`Finset.card_le_card,`ForestOddWeight.time])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddEarlyClock
