import ForestGatePrice
import StripRelayGrid

namespace ForestGridSize
open ForestGateFamily IslandPortRatioFutureScale IslandPortRatioRelayDrop
open IslandPortRatioDirectCost IslandPortRatioDirectPack

def width (n : ℕ) := 99499*height n/100000

-- The key-space estimate follows ForestGatePrice.price.
theorem big {n m : ℕ} (a : 2^128≤n)
    (d : sizeN n<2*(Fintype.card (ForestReversePrice.Key n)*m)) : 2^width n<m := by
  let B := E n+3
  let A := 500000*(10*E n+8)+1
  have t : 5*height n+1 ≤ 2^B := by
    have u := (bounds a).2.1
    unfold IslandPortRatioDirectCost.ticks at u
    rw [show B=E n+3 from rfl,pow_add,show (2:ℕ)^3=8 by decide]
    omega
  have v : 2^stop n+1 ≤ 2^A := by
    have p := Nat.pow_le_pow_right (by decide : 0<2) (ForestReversePrice.cap a)
    unfold A
    rw [pow_succ]
    have := Nat.two_pow_pos (stop n)
    omega
  have z := Nat.pow_le_pow_left (Nat.mul_le_mul t (Nat.mul_le_mul v t)) ((n+1)*2)
  rw [←pow_add,←pow_add,←pow_mul] at z
  let K := (B+(A+B))*((n+1)*2)
  have k : Fintype.card (ForestReversePrice.Key n) ≤ 2^K := by
    simpa only [ForestReversePrice.Key, ForestSharpEdge.Coord, Fintype.card_fun,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using z

  have size : 100000*(K+1+(5*E n+11)) ≤ height n := by
    unfold K A B E height
    rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
    have p : 100000≤n := by omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
    ring_nf; omega
  by_contra! h
  have u : sizeN n+1 ≤ 2^(1+(K+width n)) := by
    rw [pow_add,pow_one,pow_add]
    exact (Nat.succ_le_of_lt d).trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul k h))
  have w := gap n
  rw [mul_assoc (sizeN n+1),mul_assoc (sizeN n+1)] at w
  have r := w.trans_le (Nat.mul_le_mul u (bank a).2)
  rw [←pow_add] at r
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp r
  unfold ForestTernaryCut.bits StripPreSpan.g width at this
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGridSize.big, #[`ForestReversePrice.cap,`IslandPortRatioFutureScale.bank,
        `IslandPortRatioFutureScale.bounds,`Fintype.card_fun,`IslandPortRatioDirectPack.gap])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGridSize
