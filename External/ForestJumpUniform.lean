import ForestJumpColumns
namespace ForestJumpUniform
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump ForestJointSafe
open IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical
noncomputable section
variable {n : ℕ}
theorem uniform {f : ℕ → Sample n} {E Z W : Finset ℕ} {d : ℕ}
    (a : 2^128≤n) (D : height n/20000≤d)
    (p : ∀ i∈E, real (F f i)) (k : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (h : Joint f E Z W d) :
    ∃ r : ℕ → ℕ → ℕ, (∀ x∈W, RowsAt f x E (r x) ∧ ∀ i∈E,∀ j b,∀ z,
      (z∈Z ∧ z∈shell n ∨ ∃ l, l ≤ i ∧ z∈lot (f l)) →
      Strong n z (out (atRow (F f i) (r x i)) j b)) ∧
    ∀ i∈E,∃ C : Finset (Col n), n/2^100<C.card ∧
      ∀ j∈C,∀ l∈C,∀ b : Bool,∀ x∈W,∀ y∈W,
      let P := F f i
      let S := slot P (r x i) (r y i) j b
      let T := slot P (r x i) (r y i) l b
      ∃ u v : ℤ,0<u ∧ 0<v ∧ ratio S T u v ∧
        ∀ q∈E,changeAt P (F f q) (r x i) (r y i) (r x q) (r y q) j b →
          (changeAt P (F f q) (r x i) (r y i) (r x q) (r y q) l b ↔ v*T.Y=u*S.Y) := by
  obtain ⟨r,g,t⟩ := batch p k h
  refine ⟨r,g,?_⟩
  intro i e
  obtain ⟨C,c,w⟩ := ForestJumpColumns.columns a (p i e)
  refine ⟨C,c,?_⟩
  intro j b l v z x X y Y
  obtain ⟨u,m,U,M,R,H⟩ := w j b l v z (r x i) (r y i)
  exact ⟨u,m,U,M,R,fun q s => H _ _ _ d D (t i e q s x X y Y)⟩
end
open Lean in
run_cmd do
  let n := `ForestJumpUniform.uniform
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardLinkJumpBatch.batch, `ForestJumpColumns.columns, `ForestJointSafe.Joint] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestJumpUniform
