import GuardLinkJumpCuts
namespace ForestQuietRank
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump ForestJointSafe GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical StripTriStamp GuardLinkJumpChain
open GuardLinkJumpExtreme GuardLinkPoolOrder
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E : Finset ℕ}
    {x y s t : ℕ} {C : Finset (Col n)}
open GuardLinkJumpCuts
theorem quiet
    (p : ∀ i∈E, real (F f i)) (k : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (X : RowsAt f x E (r x)) (Y : RowsAt f y E (r y)) (S : s∈E)
    (u : ∀ i∈E,gapAt f r x y s≤gapAt f r x y i ∧ gapAt f r x y i≤gapAt f r x y t)
    (e : ∀ i∈E,∀ q∈E,∀ b : Bool,∀ j∈C,jumps f r x y i q j b →
          ∀ l∈C,(jumps f r x y i q l b ↔ jumps f r x y s t l b))
    (v : Fin 4 → ℕ) (hv : ∀ i,v i∈E) :
    ∃ i j : Fin 4, i≠j ∧ ∀ l∈C,∀ b,¬jumps f r x y (v i) (v j) l b := by
  let z (i : Fin 4) : Fin 3 :=
    ⟨rank f r x y s (v i) C, Nat.lt_succ_of_le
      (cuts p k X Y S u e (hv i) (hv i) le_rfl).2.1⟩
  have h : ¬Function.Injective z := by
    intro inj
    have d := Fintype.card_le_of_injective z inj
    simp only [Fintype.card_fin] at d
    omega
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,b,ne⟩ := h
  have r0 : rank f r x y s (v i) C = rank f r x y s (v j) C := congrArg Fin.val b
  rcases le_total (gapAt f r x y (v i)) (gapAt f r x y (v j)) with w|w
  · exact ⟨i,j,ne,(cuts p k X Y S u e (hv i) (hv j) w).2.2.mp r0⟩
  · exact ⟨j,i,ne.symm,(cuts p k X Y S u e (hv j) (hv i) w).2.2.mp r0.symm⟩

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestQuietRank.quiet, #[`GuardLinkJumpCuts.cuts,`Fintype.card_le_of_injective])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestQuietRank
