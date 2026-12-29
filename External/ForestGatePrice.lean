import IslandPortRatioRelayResult
import ForestReverseResult

namespace ForestGatePrice
open ForestGateFamily ForestReversePrice IslandPortRatioFutureScale IslandPortRatioRelayDrop
open IslandPortRatioRelayDensity IslandPortRatioRelayMatch IslandPortRatioRelayFiber
open IslandPortRatioDirectCost

theorem price {n b : ℕ} (a : 2^128≤n) (l : height n/1000≤b) :
    Fintype.card (ForestReversePrice.Key n)*2^(b-height n/100000) < IslandPortRatioRelayMatch.many n b := by
  let B := E n+3
  let A := 500000*(10*E n+8)+1
  have t : 5*height n+1 ≤ 2^B := by
    have u := (bounds a).2.1
    unfold IslandPortRatioDirectCost.ticks at u
    rw [show B=E n+3 from rfl,pow_add,show (2:ℕ)^3=8 by decide]
    omega
  have v : 2^stop n+1 ≤ 2^A := by
    have p := Nat.pow_le_pow_right (by decide : 0<2) (cap a)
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
  have m : (n+1)*2 ≤ 2^(E n+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (bounds a).2.2
  have u : loss n ≤ 2^(7+ B*3+(5*E n+11)) := by
    unfold loss
    rw [mul_assoc (128*_)]
    have f := (bank a).2
    have g : (n+1)*2*bill n ≤ 2^(5*E n+11) := by omega
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left t 3)) g).trans
    rw [show 128=2^7 by decide,←pow_mul,←pow_add,←pow_add]
  have size : 100000*(K+1+(E n+1)+(7+B*3+(5*E n+11))) ≤ height n := by
    unfold K A B E height
    rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
    have p : 100000≤n := by omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
    ring_nf; omega
  have h : 0<loss n := by
    unfold loss steps bill ticks
    repeat first | apply Nat.mul_pos | apply Nat.pow_pos | exact Nat.succ_pos _
  unfold IslandPortRatioRelayMatch.many
  apply Nat.succ_le_iff.mp
  apply (Nat.le_div_iff_mul_le (by positivity : 0<(n+1)*2)).mpr
  apply (Nat.le_div_iff_mul_le h).mpr
  have c : Fintype.card (ForestReversePrice.Key n)*2^(b-height n/100000)+1 ≤
      2^(K+(b-height n/100000)+1) := by
    rw [pow_succ,pow_add]
    have := Nat.mul_le_mul_right (2^(b-height n/100000)) k
    have := Nat.mul_pos (Nat.two_pow_pos K) (Nat.two_pow_pos (b-height n/100000))
    omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul c m) u).trans
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGatePrice.price, #[`ForestReversePrice.cap,`IslandPortRatioFutureScale.bank,
        `IslandPortRatioFutureScale.bounds,`Fintype.card_fun])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGatePrice
