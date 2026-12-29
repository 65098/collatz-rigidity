import IslandPortRatioRelayAfter
import ForestReverseGroups
namespace ForestReversePrice
open ForestGateFamily IslandPortRatioRelayMask IslandPortRatioRelayDrop
open IslandPortRatioFutureScale

abbrev Key (n : ℕ) := ForestSharpEdge.Coord n → Fin (5*height n+1) × Fin (2^stop n+1) × Fin (5*height n+1)

theorem cap {n : ℕ} (a : 2^128≤n) : stop n≤500000*(10*E n+8) := by
  have u := (bounds a).2.1
  have y : 8≤E n := by unfold E;omega
  have k : IslandPortRatioRelayFiber.steps (height n)≤2^E n := by
    unfold IslandPortRatioRelayFiber.steps IslandPortRatioDirectCost.ticks at *;omega
  have v : height n+1≤2^E n := by unfold IslandPortRatioDirectCost.ticks at u;omega
  have h : level n≤2^(10*E n+7) := by
    have r : level n=4*IslandPortRatioRelayFiber.steps (height n)^3*(height n+1)*
        IslandPortRatioFutureCost.level n := by
      unfold level fee IslandPortRatioFutureCost.level;ring
    rw [r]
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left k 3)) v)
      (bank a).1).trans
    rw [show 4=2^2 by decide,←pow_mul,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have p : 0<level n := by
    unfold level fee IslandPortRatioRelayFiber.steps IslandPortRatioFutureCost.price IslandPortRatioDirectCost.ticks
    repeat first | apply Nat.mul_pos | apply Nat.pow_pos | exact Nat.succ_pos _
  have j := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((Nat.log2_self_le p.ne').trans h)
  unfold stop;omega

theorem price {n : ℕ} (a : 2^128≤n) :
    Fintype.card (Key n)*2^(2908*height n/10000) ≤ 2^(7909*height n/10000-height n/2) := by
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
  simp only [Key, ForestSharpEdge.Coord, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  apply le_trans (Nat.mul_le_mul_right _ z)
  rw [←pow_add]
  have size : 100000*((B+(A+B))*((n+1)*2)+2) ≤ height n := by
    unfold A B E height
    rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
    have p : 100000≤n := by omega
    clear a t v z
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
    ring_nf; omega
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReversePrice.price, #[`ForestReversePrice.cap,`Fintype.card_fun,`IslandPortRatioFutureScale.bounds])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestReversePrice
