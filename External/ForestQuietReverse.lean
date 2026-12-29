import ForestQuietClock
import ForestQuietResidue
namespace ForestQuietReverse
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open Filter GateTest GuardLinkPoolPhase
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E : Finset ℕ} {x y i q : ℕ}
theorem strict (a : 2^128≤n) (p : real (F f i)) (I : i∈E)
    (X : RowsAt f x E (r x)) (Y : RowsAt f y E (r y)) (ne : x≠y) (j : Col n) (b : Bool) :
    rem0 (F f i) j b (r x i)≠rem0 (F f i) j b (r y i) := by
  let P := F f i
  have ok : GuardDualTable.Ok (row P) := (p.1.2.2.2.2.2.2.1 P.v p.2.2).2.2.1.1
  obtain ⟨l,u⟩ := ForestQuietClock.long a ok j
  have h : 2^GuardPackShape.base n≤m P j b := by
    cases b
    · exact Nat.pow_le_pow_right (by decide : 0<2) l.le
    exact Nat.pow_le_pow_right (by decide : 0<2) u.le
  intro e
  have z := ForestQuietResidue.inject P j b h p (X.1 i I).1 (Y.1 i I).1 e
  exact ne ((X.1 i I).2.1.symm.trans (z.trans (Y.1 i I).2.1))

theorem reverse (a : 2^128≤n) (p : ∀ i∈E,real (F f i))
    (I : i∈E) (Q : q∈E) (X : RowsAt f x E (r x)) (Y : RowsAt f y E (r y))
    (j : Col n) (b : Bool) :
    jumps f r x y i q j b ↔ jumps f r y x i q j b := by
  by_cases e : x=y
  · subst y;rfl
  apply not_iff_not.mp
  rw [ForestQuietTransfer.iffOrder p X Y I Q, ForestQuietTransfer.iffOrder p Y X I Q]
  have L := strict a (p i I) I X Y e j b
  have R := strict a (p q Q) Q X Y e j b
  omega

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (f : ℕ → Sample n) (E : Finset ℕ), E.card=4 ∧
      (∀ i∈E,real (F f i)) ∧ (∀ i∈E,∀ j∈E,key (F f i)=key (F f j)) ∧
      ∀ Z : Finset ℕ,Z.card≤2^budget n 3 →
      ∃ (W : Finset ℕ) (r : ℕ → ℕ → ℕ) (C : Finset (Col n)),
        Joint f E Z W (height n/20000) ∧ Complex f E W 0 ∧
        (∀ x∈W, RowsAt f x E (r x)) ∧ n/2^100<C.card ∧
        ∃ i∈E,∃ j∈E,i≠j ∧ ∃ A⊆W,∃ B⊆W,Disjoint A B ∧
          2^(86*height n/100)≤A.card ∧ 2^(86*height n/100)≤B.card ∧
          ∀ x∈A,∀ y∈B,∀ l∈C,∀ b,(¬jumps f r x y i j l b) ∧ (¬jumps f r y x i j l b) := by
  apply ((ForestQuietForced.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨f,E,c,p,k,g⟩,a⟩
  refine ⟨f,E,c,p,k,?_⟩
  intro Z z
  obtain ⟨W,r,C,J,D,G,l,i,I,j,Q,ne,A,s,B,t,h,u,v,L⟩ := g Z z
  refine ⟨W,r,C,J,D,G,l,i,I,j,Q,ne,A,s,B,t,h,u,v,?_⟩
  intro x X y Y m M b
  have N := L x X y Y m M b
  exact ⟨N,fun e => N ((reverse a p I Q (G x (s X)) (G y (t Y)) m b).mpr e)⟩
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestQuietReverse.strict, #[`ForestQuietClock.long, `ForestQuietResidue.inject]),
      (`ForestQuietReverse.reverse, #[`ForestQuietReverse.strict, `ForestQuietTransfer.iffOrder]),
      (`ForestQuietReverse.forced, #[`ForestQuietReverse.reverse, `ForestQuietForced.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestQuietReverse
