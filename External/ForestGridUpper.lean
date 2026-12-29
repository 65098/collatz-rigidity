import StripRelayGrid
import IslandPortRatioRelayResult

namespace ForestGridUpper
open ForestGateFamily GuardDualTable GuardLinkFlowReal Finset Classical
open IslandPortRatioDirectPack IslandPortRatioRelayDrop IslandPortRatioFutureScale
open StripPreSpan StripNearTest IslandPortRatioRelayFiber FloorVisits

theorem bound {n b y : ℕ} (a : 2^128≤n) {D : ℕ → Data n} (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    {S : Finset ℕ} (s : S⊆range (sizeN n)) (l : stop n≤b)
    (u : b≤IslandPortRatioRelayTop.top n)
    (h : ∀ i∈S,∃ j c,IslandPortRatioRelayMatch.mark b (D i) j c=y) :
    S.card≤2^(995001*height n/1000000-b) := by
  choose! j c e using h
  let X := fun i => out (D i) (j i) (c i)
  have sub i (I : i∈S) := mem_range.mp (s I)
  have inside (i) (I : i∈S) : X i∈shell n :=
    StripPoolFour.inside a (p.1 _ (sub i I)).1 (j i) (c i)
  have ex (i) (I : i∈S) : ∃ t,t≤5*height n ∧ Landing (2^b) (X i) y t := by
    obtain ⟨f,g⟩ := r i (sub i I) (j i) (c i)
    obtain ⟨t,_,T,L,_⟩ := IslandPortRatioRelayRead.follow a f (inside i I) g u l
    rw [←e i I]
    exact ⟨t,T,L⟩
  choose! T H using ex
  unfold IslandPortRatioRelayTop.top at u
  have z : 0<b := by unfold stop at l;omega
  have M := IslandPortRatioRelayMass.mass (Y:=fun _ => y) (T:=T)
    (by unfold g;omega : b+g n≤height n) z inside
    (fun i I k K ne => p.2 i (sub i I) k (sub k K) ne (j i) (c i) (j k) (c k)) H
  have card : (S.image (fun _ => y)).card≤1 := by
    apply card_le_one.mpr
    intro i I k K
    obtain ⟨_,_,rfl⟩ := mem_image.mp I
    obtain ⟨_,_,rfl⟩ := mem_image.mp K
    rfl
  obtain ⟨size,t,_⟩ := bounds a
  have w : steps (height n)≤2^E n := by
    unfold steps IslandPortRatioDirectCost.ticks at *;omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<tol n from Nat.two_pow_pos _)
  apply M.trans
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul card (Nat.pow_le_pow_left w 3))).trans
  unfold tol g
  rw [one_mul,←pow_mul,←pow_add,←pow_add]
  have : 8≤E n := by unfold E;omega
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGridUpper.bound, #[`IslandPortRatioRelayMass.mass,`IslandPortRatioRelayRead.follow,
        `StripPoolFour.inside,`IslandPortRatioFutureScale.bounds])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGridUpper
