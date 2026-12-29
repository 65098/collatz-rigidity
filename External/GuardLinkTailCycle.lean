import GuardLinkTailCascade
namespace GuardLinkTailCycle
open GuardLinkTailCascade
open GuardLinkTailPrice ForestReverseResult
open GuardLinkSharpSelect ForestSharpGroups
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureCode
open Finset Classical IslandPortRatioDirectPack IslandPortRatioGroupLayer IslandPortRatioGroupTrim
open CrossScale Clock24 IslandPortRatioFutureAvoid Filter GateTest IslandPortRatioGroupJoint
open ForestSharpEdge ForestSharpDelay
variable {n : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n}

open ForestReverseMeet IslandPortRatioRelayDrop

theorem return_small {x u v t K : ℕ} (h : u<v) (eq : run x v=run x u)
    (low : run x t≤K) : ∃ y≤K,∃ k,run y k=run x u := by
  have per (m : ℕ) : run x (u+m*(v-u))=run x u := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,show u+(m*(v-u)+(v-u))=v+m*(v-u) by omega,shifted,eq,←shifted,ih]
  have d : t≤u+t*(v-u) := by
    have := Nat.le_mul_of_pos_right t (show 0<v-u by omega)
    omega
  exact ⟨_,low,u+t*(v-u)-t,by rw [←shifted,Nat.add_sub_of_le d,per]⟩

def NoCycle (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) :=
  ∃ S : Finset ℕ,2^(expn n)<S.card ∧ ∃ f : ℕ → ℕ,
    (∀ i∈S,f i∈V ∧ ∃ U⊆cell V F (F (f i)),2^(8*height n/1000000)<U.card ∧ Apart D U ∧ Diverse D U) ∧
    (∀ i∈S,∀ j∈S,i≠j → F (f i)≠F (f j) ∧
      ∀ x∈cell V F (F (f i)),∀ y∈cell V F (F (f j)),∀ l b k c,
      ∀ t≤height n+2*(height n/2),∀ u≤height n+2*(height n/2),
        run (out (D x) l b) t≠run (out (D y) k c) u) ∧
    (∀ i∈S,∀ x∈cell V F (F (f i)),∀ l b,∀ u≤edge n,∀ z≤2^expn n,∀ t,
      run z t≠run (out (D x) l b) u) ∧
    (∀ i∈S,∀ x∈cell V F (F (f i)),∀ l b,∀ u≤edge n,∀ v,u<v →
      run (out (D x) l b) v≠run (out (D x) l b) u) ∧
    ∀ l b,∃ t≤5*height n,height n+2*(height n/2)<t ∧ ∃ z≤2^stop n,∃ q,
      ∀ i∈S,∀ x∈cell V F (F (f i)),run (out (D x) l b) t=z ∧ odds (out (D x) l b) t=q

theorem upgrade (h : Strong D V F) (d : stop n≤expn n) : NoCycle D V F := by
  obtain ⟨S,b,f,m,s,g,w⟩ := h
  refine ⟨S,b,f,m,s,g,?_,w⟩
  intro i I x X l c u U v h e
  obtain ⟨t,_,_,z,Z,_,r⟩ := w l c
  have low := (r i I x X).1.le.trans (Z.trans (Nat.pow_le_pow_right (by decide : 0<2) d))
  obtain ⟨y,Y,k,q⟩ := return_small h e low
  exact g i I x X l c u U y Y k q

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : ℕ → Data n,Pool D ∧ ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
      NoCycle D V F ∧ stop n≤expn n := by
  apply (GuardLinkTailCascade.forced bad).mono
  rintro n ⟨D,p,V,F,G,h,t,b,d⟩
  exact ⟨D,p,V,F,G,h,t,upgrade b d,d⟩
#print axioms forced
end GuardLinkTailCycle
