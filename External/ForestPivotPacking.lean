import IslandPortRatioCost
import ForestFanClosed

namespace ForestPivotPacking
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal IslandPortRatioShift
open Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v w : ℕ}
def pivotDigit (d : ℕ) (P : Port n) := tail d P P.i
def lows (P : Port n) := P.S.image (low P)
theorem apart {P Q : Port n} (a : 2^128≤n) (l : F.h k<F.h r)
    (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q)
    (p : pivotDigit (F.h r-F.h k) P + error n (F.h r) (F.h k) <
      pivotDigit (F.h r-F.h k) Q) : Disjoint (lows P) (lows Q) := by
  apply disjoint_left.mpr
  intro b s t
  obtain ⟨x,u,rfl⟩ := mem_image.mp s
  obtain ⟨y,h,e⟩ := mem_image.mp t
  have m := upstream (by omega) l g f u h e.symm
  have eq := (exactLow (by omega) l g f u h m).mp e.symm
  have q := diameter a l g f u h m
  unfold pivotDigit at p
  unfold shift at q
  omega

theorem packing {D : ℕ → Port n} {V : Finset ℕ}
    (a : 2^128≤n) (l : F.h k<F.h r) (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (sep : ∀ v∈V, ∀ w∈V, v≠w →
      pivotDigit (F.h r-F.h k) (D v)+error n (F.h r) (F.h k)<pivotDigit (F.h r-F.h k) (D w) ∨
      pivotDigit (F.h r-F.h k) (D w)+error n (F.h r) (F.h k)<pivotDigit (F.h r-F.h k) (D v)) :
    V.card*N n ≤ (V.biUnion fun v => lows (D v)).card := by
  have d : Set.PairwiseDisjoint (V:Set ℕ) (fun v => lows (D v)) := by
    intro v u w t e
    rcases sep v u w t e with p|p
    · exact apart a l (h v u) (h w t) p
    exact (apart a l (h w t) (h v u) p).symm
  rw [card_biUnion d,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v u
  have g := h v u
  have p := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 (D v).c (D v).c).2
  unfold lows low
  rw [card_image_of_injOn p]
  exact g.1.1.1.2.2
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPivotPacking.apart, #[`GuardLinkTotal.upstream, `GuardLinkSuffix.exactLow,
        `IslandPortRatioShift.diameter]),
      (`ForestPivotPacking.packing, #[`ForestPivotPacking.apart, `ForestCoreSync.matching,
        `Finset.card_biUnion, `Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPivotPacking
