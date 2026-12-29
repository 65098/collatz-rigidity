import ForestTopBatch
import ForestTopOne
import IslandPortRatioAbsoluteOrdered
namespace ForestTopResult
open StripPreSpan
open GuardLinkQuietGrid GuardLinkQuietActive GuardLinkQuietBound GuardLinkJumpNetwork GuardLinkJumpBox
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open Filter GateTest IslandPortRatioOrdered StripPoolVisit StripPoolDynamic
noncomputable section

def Result {n : ℕ} (pol : Rule n) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), Ordered (count n) (fun _ => True) f ∧
    Chose pol f (count n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ j∈V,key (F f i)=key (F f j)) ∧
    ∃ E⊆V,E.card=4 ∧ (∀ i∈E,real (F f i)) ∧
      (∀ U⊆range (count n),∀ D,Narrow n D → ∀ a,
        (∀ i∈U,∃ z∈lot (f i),Hits n D z a) → U.card≤2) ∧
      ∃ Y : Finset ℕ,2^IslandPortRatioFinePack.large n 3<Y.card ∧
      ∃ e : ℕ,
      ∃ (W : Finset ℕ) (r : ℕ → ℕ → ℕ) (C : Finset (Col n)),
        (∀ m∈E,∀ U : Finset ℕ, Narrow n U → ∀ a : ℕ, ∀ I⊆range (m+1), e∉I → ∀ D⊆W,
          (∀ i∈I,∃ z∈lot (f i),Hits n U z a) →
          (∀ x∈D,∃ i∈E,∃ j b,Hits n U (out (atRow (F f i) (r x i)) j b) a) →
          I.card + D.card ≤ 1) ∧ W⊆Y ∧ 2^(87*height n/100)<W.card ∧ Joint f E {2^height n} W (height n/20000) ∧ Complex f E W 0 ∧
        (∀ x∈W, RowsAt f x E (r x)) ∧ n/2^100<C.card ∧
        (∀ x∈W,∀ j∈E,∀ l b,∀ z,
          (z=2^height n ∧ z∈shell n ∨ ∃ t, t ≤ j ∧ z∈lot (f t)) →
          Strong n z (out (atRow (F f j) (r x j)) l b)) ∧
        ∀ m∈E,∀ pivots : Finset (Arm n),10000*pivots.card≤n →
        ∃ i∈E,∃ j∈E,i≠j ∧ ∃ A⊆W,∃ B⊆W,Disjoint A B ∧
          2^(86*height n/100)≤A.card ∧ 2^(86*height n/100)≤B.card ∧
          (∀ x∈A,∀ y∈B,∀ l∈C,∀ b,¬jumps f r x y i j l b) ∧
          Grid f r E A B ∧ Rules f r E W (height n/20000) ∧
          ∀ pivot∈pivots,∀ x∈A∪B,∀ y∈A∪B,∀ t : Arm n,
            |GuardLinkQuietDen.L f r m pivot t x-GuardLinkQuietDen.L f r m pivot t y| <
              GuardLinkQuietDen.den (F f m) pivot t

theorem build {n : ℕ} {pol : Rule n} (a : 2^128≤n)
    (h : IslandPortRatioAbsoluteOrdered.Result pol) : Result pol := by
  obtain ⟨f,V,o,ch,s,b,k,E,e,c,p,t,Y,y,g⟩ := h
  obtain ⟨ex,away⟩ := ForestTopBatch.unique a o
  obtain ⟨W,r,C,w,hW,j,d,q,hC,H,F0⟩ := g {2^height n}
    (by rw [card_singleton]; exact Nat.two_pow_pos _)
  refine ⟨f,V,o,ch,s,b,k,E,e,c,p,t,Y,y,ex,W,r,C,?_,w,hW,j,d,q,hC,?_,F0⟩
  · have top : 2^height n∈shell n := by
      have := (StripPoolRates.room a).1
      exact mem_Ioc.mpr ⟨Nat.pow_lt_pow_right (by decide) (by omega),le_rfl⟩
    have small : rad n < tol n := by
      have := (StripPoolRates.room a).1
      unfold rad tol StripPreSpan.g
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have cap := ForestTopOne.one a o (e.trans s) p d q
      (fun x X i J l b' t' le z Z => H x X i J l b' z (.inr ⟨t',le,Z⟩)) (by
        intro x X i J l b'
        have v := (H x X i J l b' _ (.inl ⟨mem_singleton_self _,top⟩)).1
        have u := (mem_Ioc.mp (StripPoolFour.inside a
          (IslandPortRatioPoolWord.info (p i J) ((q x X).1 i J).1 l).1 l b')).2
        by_contra! bad
        exact v ⟨by omega,by omega⟩)
    intro m M U N z I sub no
    apply cap m M U N z I sub
    intro i S
    exact away i ((Nat.le_of_lt_succ (mem_range.mp (sub S))).trans_lt
      (mem_range.mp (s (e M)))) (by rintro rfl; contradiction)
  · simpa only [mem_singleton] using H

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∀ pol : Rule n,allowed pol → Result pol := by
  apply (IslandPortRatioAbsoluteOrdered.forced bad).mono
  rintro n ⟨a,h⟩
  exact ⟨a,fun pol u => build a (h pol u)⟩
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTopResult.build, #[`ForestTopBatch.unique,`ForestTopOne.one,
        `StripPoolFour.inside,`IslandPortRatioPoolWord.info]),
      (`ForestTopResult.forced, #[`IslandPortRatioAbsoluteOrdered.forced,`ForestTopResult.build])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTopResult
