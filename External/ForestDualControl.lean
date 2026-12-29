import ForestDualGate
import IslandPortGateQuadratic

namespace ForestDualControl
open ForestDualGate ForestGateFamily ForestGateUniversal IslandPortGateNormal IslandPortGateFibres
open IslandPortGateDest IslandPortGateOrdinary IslandPortGateSecond IslandPortPostFork
open Filter Finset FloorVisits CrossScale Classical

theorem countDest : ∀ᶠ n in atTop, cap n ≤ (labels n).card := by
  obtain ⟨C,_,v⟩ := IslandPortGateQuadratic.volume
  filter_upwards [v,eventually_ge_atTop C] with n l a
  let j := (n+2)^6
  have u : InBlock j n := ⟨Nat.pow_lt_pow_left (show n+1<n+2 by omega) (by decide),le_rfl⟩
  have h : height n+1 ≤ j+1 := by have := u.1; unfold height;omega
  have c : C ≤ (j+1)^2 := by
    have := Nat.le_self_pow (by decide : 6≠0) (n+2)
    apply le_trans _ (Nat.le_self_pow (by decide : 2≠0) (j+1))
    unfold j; omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(j+1)^4)
  apply (secondCost u).trans
  apply (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans
  apply l.trans
  apply Nat.mul_le_mul_right
  rw [show 4=2+2 by decide,pow_add]
  exact Nat.mul_le_mul c (Nat.pow_le_pow_left h 2)

theorem comparison : ∀ᶠ n in atTop, ∃ S ⊆ ordinary n, S.card = cap n ∧
    Set.InjOn (dest n) (S : Set ℕ) ∧
    (∀ z∈S, ready n z ∧ ∃ t≤6*height n, Landing (2^lower n) z (dest n z) t) ∧
    (∀ z∈S, ∀ v∈S, z≠v → Disjoint (trace (extra n+1) z) (trace (extra n+1) v)) ∧
    ∀ z∈S, ∀ v∈S, z≠v → ∀ x y m t, Landing (2^height n) x z m →
      Landing (2^height n) y v t → ∀ i≤m+extra n, ∀ k≤t+extra n, run x i≠run y k := by
  filter_upwards [countDest,lands,eventually_ge_atTop 20] with n h l a
  obtain ⟨T,s,c⟩ := le_card_iff_exists_subset_card.mp h
  have p : ∀ w∈T, ∃ z∈clean n, dest n z=w := fun _ m => mem_image.mp (s m)
  choose! f u e using p
  let S := T.image f
  have b : ∀ z∈S, z∈ordinary n ∧ ready n z ∧
      ∃ t≤6*height n, Landing (2^lower n) z (dest n z) t := by
    intro z t
    obtain ⟨w,m,rfl⟩ := mem_image.mp t
    obtain ⟨r,_,_,k⟩ := l _ (u w m)
    exact ⟨r,(ok r).2,k⟩
  have inj : Set.InjOn (dest n) (S : Set ℕ) := by
    intro z h v g r
    obtain ⟨w,m,rfl⟩ := mem_image.mp h
    obtain ⟨y,t,rfl⟩ := mem_image.mp g
    rw [e w m,e y t] at r
    exact congrArg f r
  refine ⟨S,fun z m => (b z m).1,?_,inj,fun z m => (b z m).2,?_,?_⟩
  · apply Eq.trans _ c
    apply card_image_of_injOn
    intro w m y t r
    exact (e w m).symm.trans ((congrArg (dest n) r).trans (e y t))
  · intro z hz v hv ne
    apply disjoint_left.mpr
    intro x zx vx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp zx
    obtain ⟨k,hk,r⟩ := mem_image.mp vx
    have d := same a (b v hv).2.1 (Nat.le_of_lt_succ (mem_range.mp hk))
    have g := same a (b z hz).2.1 (Nat.le_of_lt_succ (mem_range.mp hi))
    exact ne (inj hz hv (g.symm.trans ((congrArg (dest n) r.symm).trans d)))
  intro z hz v hv ne x y m t f g i hi k hk
  exact IslandPortGateDense.cross a f g (b z hz).2.1 (b v hv).2.1
    (fun r => ne (inj hz hv r)) hi hk

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualControl.countDest, #[`IslandPortGateQuadratic.volume, `ForestDualGate.secondCost]),
      (`ForestDualControl.comparison, #[`ForestDualControl.countDest, `IslandPortGateSecond.lands,
        `IslandPortGateDest.same, `IslandPortGateDense.cross])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDualControl
