import ForestOrbitBins
import ForestOrbitSelf
import StripPoolShieldResult
namespace ForestOrbitPack
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPoolPhase StripPoolShield FloorVisits CrossScale Clock24 Finset Classical
open ForestOrbitBins
noncomputable section

theorem pack {n b : ℕ} (W : Finset ℕ) (z : ℕ → ℕ)
    (s : ∀ i∈W,z i∈shell n)
    (g : ∀ i∈W,∀ j∈W,i≠j → Shield n (z i) (z j))
    (d : b≤depth n) (r : 3^b<GuardLinkTopWindow.K n) :
    W.card*(b+1)≤GuardLinkTopWindow.K n := by
  let S := W ×ˢ range (b+1)
  let B := 3^b*2^height n
  have h : 0<B := by unfold B; positivity
  let X := fun i : ℕ × ℕ => 3^i.2*z i.1
  have good (i) (I : i∈S) : i.1∈W ∧ i.2≤b := by
    simpa [S] using I
  have pos (i) (I : i∈S) : 0<z i.1 :=
    lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (s _ (good i I).1)).1
  have norm (i) (I : i∈S) : ∃ l : ℕ,B≤2^l*X i ∧ 2^l*X i<2*B := by
    have := pos i I
    apply normalize B _ (by unfold X; positivity)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (good i I).2)
      (mem_Ioc.mp (s _ (good i I).1)).2
  choose! l box using norm
  let F := fun i => 2^l i*X i
  have eq (i) (I : i∈S) (j) (J : j∈S)
      (c : Close (GuardLinkTopWindow.K n) (F i) (F j)) : i=j := by
    obtain ⟨u,v⟩ := good i I
    obtain ⟨w,y⟩ := good j J
    have L (k) (K : k∈W) : Landing (2^height n) (z k) (z k) 0 :=
      ⟨rfl,(mem_Ioc.mp (s _ K)).2,fun _ a => by omega⟩
    unfold F X at c
    by_cases e : i.1=j.1
    · rw [←e] at c
      exact Prod.ext e (ForestOrbitSelf.self (pos i I)
        ((Nat.pow_le_pow_right (by decide) (max_le v y)).trans_lt r) c)
    rw [mul_left_comm,mul_left_comm (2^l j)] at c
    exact False.elim ((g _ u _ w e).2 _ _ _ _ (L _ u) (L _ w)
      (Nat.zero_le _) (Nat.zero_le _) _ (v.trans d) _ (y.trans d) _ _ c)
  have inj : Set.InjOn F S := by
    intro i I j J e
    apply eq i I j J
    rw [e]
    constructor <;> exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have t := bins n B h (S.image F) (by
    intro x X0
    obtain ⟨i,I,rfl⟩ := mem_image.mp X0
    exact box i I) (by
      intro x X0 y Y ne c
      obtain ⟨i,I,rfl⟩ := mem_image.mp X0
      obtain ⟨j,J,rfl⟩ := mem_image.mp Y
      exact ne (congrArg F (eq i I j J c)))
  rw [card_image_of_injOn inj] at t
  simpa [S] using t
end
open Lean in
run_cmd do
  let n := `ForestOrbitPack.pack
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOrbitBins.normalize, `ForestOrbitBins.bins, `ForestOrbitSelf.self,
      `StripPoolShield.Shield, `Finset.card_image_of_injOn] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOrbitPack
