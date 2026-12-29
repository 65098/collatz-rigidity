import GuardLinkJumpCuts
namespace ForestQuietTransfer
open ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind GuardLinkJumpSafe
open GuardLinkPoolPhase IslandPortRatioPalette IslandPortRatioRelay GuardLinkJumpExtreme GuardLinkPoolOrder
open GuardDualSlope IslandPortRatioPoolWord

theorem iffOrder {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E : Finset ℕ} {x y i q : ℕ}
    (p : ∀ i∈E, real (F f i)) (X : RowsAt f x E (r x)) (Y : RowsAt f y E (r y))
    (I : i∈E) (Q : q∈E) (j : Col n) (b : Bool) :
    ¬jumps f r x y i q j b ↔
      (rem0 (F f i) j b (r x i)<rem0 (F f i) j b (r y i) ↔
       rem0 (F f q) j b (r x q)<rem0 (F f q) j b (r y q)) := by
  unfold jumps changeAt
  rw [rounded (p i I) (X.1 i I).1 (Y.1 i I).1,
      rounded (p q Q) (X.1 q Q).1 (Y.1 q Q).1]
  unfold value
  rw [X.2 i I q Q j b,Y.2 i I q Q j b]
  unfold order
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

open Lean in
run_cmd do
  let n := `ForestQuietTransfer.iffOrder
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardLinkPoolOrder.rounded,`GuardLinkJumpExtreme.jumps] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestQuietTransfer
