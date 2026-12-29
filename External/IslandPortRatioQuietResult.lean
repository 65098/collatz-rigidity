-- Lean 4.30.0-rc2, preserving ForestQuietForced quantifiers.
import IslandPortRatioQuietAdaptive
open IslandPortRatioQuietAdaptive
namespace IslandPortRatioQuietResult
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open Filter GateTest
noncomputable section

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ ∃ (f : ℕ → Sample n) (E : Finset ℕ), E.card=4 ∧
      (∀ i∈E,real (F f i)) ∧ (∀ i∈E,∀ j∈E,key (F f i)=key (F f j)) ∧
      ∀ Z : Finset ℕ,Z.card≤2^budget n 3 →
      ∃ (W : Finset ℕ) (r : ℕ → ℕ → ℕ) (C : Finset (Col n)),
        Joint f E Z W (height n/20000) ∧ Complex f E W 0 ∧
        (∀ x∈W, RowsAt f x E (r x)) ∧ n/2^100<C.card ∧
        ∃ i∈E,∃ j∈E,i≠j ∧ ∃ A⊆W,∃ B⊆W,Disjoint A B ∧
          2^(86*height n/100)≤A.card ∧ 2^(86*height n/100)≤B.card ∧
          (∀ U⊆A,∀ V⊆B,Game f E U V) ∧
          ∀ x∈A,∀ y∈B,∀ l∈C,∀ b,¬jumps f r x y i j l b := by
  apply ((ForestQuietForced.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨f,E,m,p,q,t⟩,a⟩
  refine ⟨a,f,E,m,p,q,?_⟩
  intro Z z
  obtain ⟨W,r,C,h,c,g,b,i,u,j,v,N,A,s,B,l,d,o,w,T⟩ := t Z z
  exact ⟨W,r,C,h,c,g,b,i,u,j,v,N,A,s,B,l,d,o,w,
    fun _ x _ y => game a p c (x.trans s) (y.trans l),T⟩
#print axioms forced
end
end IslandPortRatioQuietResult
