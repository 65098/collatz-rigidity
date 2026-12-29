import IslandPortRatioRelayScale
import ForestReverseRelay
namespace IslandPortRatioRelayCascade
open GuardLinkSharpSelect ForestSharpGroups
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureCode
open Finset Classical IslandPortRatioDirectPack IslandPortRatioGroupLayer IslandPortRatioGroupTrim
open CrossScale Clock24 IslandPortRatioFutureAvoid Filter GateTest IslandPortRatioGroupJoint
open ForestSharpEdge ForestSharpDelay
variable {n : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n}

open ForestReverseMeet IslandPortRatioRelayDrop

def Cascade (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) :=
  ∃ S : Finset ℕ,2^(5803*height n/10000)<S.card ∧ ∃ f : ℕ → ℕ,
    (∀ i∈S,f i∈V ∧ ∃ U⊆cell V F (F (f i)),2^(8*height n/1000000)<U.card ∧ Apart D U ∧ Diverse D U) ∧
    (∀ i∈S,∀ j∈S,i≠j → F (f i)≠F (f j) ∧
      ∀ x∈cell V F (F (f i)),∀ y∈cell V F (F (f j)),∀ l b k c,
      ∀ t≤2*height n,∀ u≤2*height n,
        run (out (D x) l b) t≠run (out (D y) k c) u) ∧
    ∀ l b,∃ t≤5*height n,2*height n<t ∧ ∃ z≤2^stop n,∃ q,
      ∀ i∈S,∀ x∈cell V F (F (f i)),run (out (D x) l b) t=z ∧ odds (out (D x) l b) t=q

open IslandPortRatioRelayScale IslandPortRatioRelayUnified
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : ℕ → Data n,Pool D ∧ ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧ Cascade D V F := by
  apply (IslandPortRatioRelayUnified.forced bad).mono
  rintro n ⟨a,_,_,_,_,_,D,p,r,_,V,F,G,s,_,g,_,_,W,w,_,meet,f,h⟩
  obtain ⟨lo,up,time,sz⟩ := room a.1
  obtain ⟨m,e⟩ := h _ lo up
  let S := range (quota n (cut n))
  have big : 2^(5803*height n/10000)<S.card := by unfold S;rw [card_range];exact sz
  have M i (I : i∈S) := w (m i (mem_range.mp I))
  refine ⟨D,p,V,F,G,s,g,S,big,f,?_,?_,?_⟩
  · intro i I
    refine ⟨M i I,GuardLinkSharpSelect.extract a.1 p (fun i I j c => (r i I j c).1)
      (fun _ h => s.1 (IslandPortRatioGroupTrim.mem.mp h).1) (s.2.2.2.1 _ (M i I)).1 ?_⟩
    intro x X y Y l b
    exact g x (IslandPortRatioGroupTrim.mem.mp X).1 y (IslandPortRatioGroupTrim.mem.mp Y).1
      ((IslandPortRatioGroupTrim.mem.mp X).2.trans (IslandPortRatioGroupTrim.mem.mp Y).2.symm) l b _ le_rfl
  · intro i I j J ne
    have E := e i (mem_range.mp I) j (mem_range.mp J) ne
    refine ⟨E.1,?_⟩
    intro x X y Y l b k c t T v R
    obtain ⟨x1,x2⟩ := IslandPortRatioGroupTrim.mem.mp X
    obtain ⟨y1,y2⟩ := IslandPortRatioGroupTrim.mem.mp Y
    exact (E.2 x x1 x2 y y1 y2 l b k c).2 t (T.trans time) v (R.trans time)
  intro l b
  obtain ⟨t,T,z,Z,q,Q⟩ := meet (l,b)
  have A i (I : i∈S) := Q (f i) (m i (mem_range.mp I))
  have late : 2*height n<t := by
    by_contra! early
    obtain ⟨i,I,j,J,ne⟩ := Finset.one_lt_card.mp
      ((Nat.one_le_two_pow.trans_lt big) : 1<S.card)
    exact ((e i (mem_range.mp I) j (mem_range.mp J) ne).2 _ (M i I) rfl _ (M j J) rfl l b l b).2
      t (early.trans time) t (early.trans time) ((A i I).1.trans (A j J).1.symm)
  refine ⟨t,T,late,z,Z,q,?_⟩
  intro i I x X
  obtain ⟨L,R⟩ := g x (IslandPortRatioGroupTrim.mem.mp X).1 _ (M i I)
    (IslandPortRatioGroupTrim.mem.mp X).2 l b t (by omega)
  exact ⟨L.trans (A i I).1,R.trans (A i I).2⟩
#print axioms forced
end IslandPortRatioRelayCascade
