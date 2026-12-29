import GuardLinkTailPrice
namespace GuardLinkTailCascade
open GuardLinkTailPrice ForestReverseResult
open GuardLinkSharpSelect ForestSharpGroups
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureCode
open Finset Classical IslandPortRatioDirectPack IslandPortRatioGroupLayer IslandPortRatioGroupTrim
open CrossScale Clock24 IslandPortRatioFutureAvoid Filter GateTest IslandPortRatioGroupJoint
open ForestSharpEdge ForestSharpDelay
variable {n : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n}

open ForestReverseMeet IslandPortRatioRelayDrop

def Strong (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) :=
  ∃ S : Finset ℕ,2^(expn n)<S.card ∧ ∃ f : ℕ → ℕ,
    (∀ i∈S,f i∈V ∧ ∃ U⊆cell V F (F (f i)),2^(8*height n/1000000)<U.card ∧ Apart D U ∧ Diverse D U) ∧
    (∀ i∈S,∀ j∈S,i≠j → F (f i)≠F (f j) ∧
      ∀ x∈cell V F (F (f i)),∀ y∈cell V F (F (f j)),∀ l b k c,
      ∀ t≤height n+2*(height n/2),∀ u≤height n+2*(height n/2),
        run (out (D x) l b) t≠run (out (D y) k c) u) ∧
    (∀ i∈S,∀ x∈cell V F (F (f i)),∀ l b,∀ u≤edge n,∀ z≤2^expn n,∀ t,
      run z t≠run (out (D x) l b) u) ∧
    ∀ l b,∃ t≤5*height n,height n+2*(height n/2)<t ∧ ∃ z≤2^stop n,∃ q,
      ∀ i∈S,∀ x∈cell V F (F (f i)),run (out (D x) l b) t=z ∧ odds (out (D x) l b) t=q

theorem lift (a : 2^128≤n) (h : Cascade D V F) : Strong D V F := by
  obtain ⟨S,d,f,m,e,w⟩ := h
  choose t T late z Z q Q using w
  let Y := fun (_ : ℕ) x (c : Coord n) => out (D x) c.1 c.2
  let M := fun i => cell V F (F (f i))
  let P := fun c : Coord n => run (z c.1 c.2) (5*height n-t c.1 c.2)
  have H (i) (I : i∈S) (x) (X : x∈M i) (c : Coord n) :
      run (Y i x c) (5*height n)=P c := by
    have k := (Q c.1 c.2 i I x X).1
    unfold Y P
    rw [←k,←shifted,Nat.add_sub_of_le (T _ _)]
  obtain ⟨A,u,r,g⟩ := GuardLinkTailClean.clean (S:=S) Y M (2^expn n+1) Fin.val P
    (edge n) (5*height n) (by unfold edge;omega)
    (fun i I j J ne x X y W c => (e i I j J ne).2 x X y W c.1 c.2 c.1 c.2 _ le_rfl _ le_rfl) H
  have k := (price a).2
  refine ⟨A,by omega,f,fun i I => m _ (u I),fun i I j J => e _ (u I) _ (u J),?_,?_⟩
  · intro i I x X l b v V y B k
    exact g i I x X ⟨y,Nat.lt_succ_of_le B⟩ (l,b) k v V
  intro l b
  exact ⟨_,T l b,late l b,_,Z l b,q l b,fun i I => Q l b _ (u I)⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : ℕ → Data n,Pool D ∧ ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
      Strong D V F ∧ stop n≤expn n := by
  apply ((ForestReverseResult.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨D,p,V,F,G,h,t,b⟩,a⟩
  exact ⟨D,p,V,F,G,h,t,lift a b,(price a).1⟩
#print axioms forced
end GuardLinkTailCascade
