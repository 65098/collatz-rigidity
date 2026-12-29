import ForestQuietLex
import GuardLinkQuietActive
namespace ForestQuietSplit
open ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind GuardLinkJumpBox
open IslandPortRatioPalette Finset Classical GuardLinkJumpNetwork GuardLinkQuietOrder
open GuardLinkQuietGrid GuardLinkQuietActive
noncomputable section
variable {n d w O T : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {a : ℕ} {i j : Arm n}

theorem split (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (M : a∈E) (l : 3*w≤d)
    (b : Box (F f a) O T w i) (c : Box (F f a) O T w j)
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (h : Hot f r E A B i) :
    let L := potential f r a O T w i j
    (Hot f r E A B j ∧ ∀ x∈A,∀ y∈B,L x=L y) ∨
    (¬Hot f r E A B j ∧ ((∀ x∈A,∀ y∈B,L x<L y) ∨ (∀ x∈A,∀ y∈B,L y<L x))) := by
  intro L
  by_cases hot : Hot f r E A B j
  · exact Or.inl ⟨hot,fun x X y Y => conserved g k R M l b c
      ⟨u X,v Y,every p g u v H X Y h,every p g u v H X Y hot⟩⟩
  refine Or.inr ⟨hot,?_⟩
  have key0 (x) (X : x∈A) (y) (Y : y∈B) :
      L x≠L y ∧ (less f r a j x y ↔ L y<L x) := by
    have t := every p g u v H X Y h
    have e : L x≠L y := fun eq => hot ⟨x,X,y,Y,
      GuardLinkQuietFiber.transfer p g k M b c (u X) (v Y) eq t⟩
    exact ⟨e,by unfold L at e ⊢; simpa only [e,false_and,or_false] using
      (ForestQuietLex.order p g k R M M l b c (u X) (v Y) t)⟩
  obtain ⟨x,X,y,Y,_⟩ := h
  by_cases s : less f r a j x y
  · exact Or.inr fun z Z t T0 => (key0 z Z t T0).2.mp ((H a M j x X y Y z Z t T0).mp s)
  exact Or.inl fun z Z t T0 => lt_of_le_of_ne (le_of_not_gt fun e =>
    s ((H a M j z Z t T0 x X y Y).mp ((key0 z Z t T0).2.mpr e))) (key0 z Z t T0).1
end
open Lean in
run_cmd do
  let n := `ForestQuietSplit.split
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestQuietLex.order, `GuardLinkQuietFiber.transfer, `GuardLinkQuietActive.every, ``conserved] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestQuietSplit
