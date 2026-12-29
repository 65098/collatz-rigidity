-- Lean 4.30.0-rc2. Greedy packing shared across all gates.
import IslandPortRatioRelayOrder
namespace IslandPortRatioRelayNested
open ForestGateFamily Finset Classical FloorVisits StripPreSpan StripNearTest CrossScale Clock24
open IslandPortRatioRelayChain IslandPortRatioDirectPack IslandPortRatioRelayDrop
open IslandPortRatioGroupPrice IslandPortRatioRelayDensity IslandPortRatioRelayTop
open IslandPortRatioRelayMask GuardDualTable GuardLinkFlowReal IslandPortRatioRelayAvoid
noncomputable section
variable {n b z : ℕ} {D : ℕ → Data n} {V : Finset ℕ}
open IslandPortRatioRelayRead
open IslandPortRatioRelayMatch IslandPortRatioGroupJoint IslandPortRatioGroupLayer
open IslandPortRatioFutureCode IslandPortRatioGroupCount Filter GateTest
variable {F : ℕ → Key n}

open IslandPortRatioRelayOrder
open IslandPortRatioRelayResult
def Nested (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) :=
  ∃ f : ℕ → ℕ,∀ b,5*stop n≤b → b≤IslandPortRatioRelayTop.top n →
  (∀ i<IslandPortRatioRelayMatch.many n b,f i∈V) ∧ ∀ i<IslandPortRatioRelayMatch.many n b,∀ k<IslandPortRatioRelayMatch.many n b,i≠k →
    F (f i)≠F (f k) ∧
    ∀ x∈V,F x=F (f i) → ∀ y∈V,F y=F (f k) → ∀ j c j' c',
      mark b (D x) j c≠mark b (D y) j' c' ∧
      ∀ t≤deadline n b,∀ v≤deadline n b,run (out (D x) j c) t≠run (out (D y) j' c') v
theorem nested (a : 2^128≤n) (o : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    (s : V⊆range (sizeN n)) (h : Spread D V) (g : TogetherAt D V F) : Nested D V F := by
  obtain ⟨f,E⟩ := IslandPortRatioRelayOrder.extend h
    (IslandPortRatioRelayMatch.many n (IslandPortRatioRelayTop.top n))
  refine ⟨f,?_⟩
  intro b p l
  have v := Nat.div_le_div_right (c:=(n+1)*2)
    (Nat.div_le_div_right (c:=loss n) (Nat.pow_le_pow_right (by decide : 0<2) l))
  have J i (I : i<IslandPortRatioRelayMatch.many n b) :=
    E i (I.trans_le v) ⟨b,p,l,I⟩
  have H i I := (J i I).1
  have link x (X : x∈V) d (w : 5*stop n≤d) (u : d≤b) j c :
      IslandPortRatioRelayRead.read d (mark b (D x) j c)=mark d (D x) j c := by
    have I := mem_range.mp (s X)
    have sh : GuardDualSlope.out (D x) j c∈shell n := StripPoolFour.inside a (o.1 x I).1 j c
    obtain ⟨m,_,_,L,_⟩ := follow a (r x I j c).1 sh (r x I j c).2 l (by omega)
    obtain ⟨t,_,_,T,_⟩ := follow a (r x I j c).1 sh (r x I j c).2 (u.trans l) (by omega)
    have mt : m≤t := le_of_not_gt fun e => (L.2.2 _ e).not_ge
      ((le_trans (le_of_eq T.1) T.2.1).trans (Nat.pow_le_pow_right (by decide) u))
    have y := IslandPortRatioRelayMatch.suffix T mt
    rw [L.1] at y;exact y
  have R0 i (I : i<IslandPortRatioRelayMatch.many n b) k (K : k<IslandPortRatioRelayMatch.many n b)
      (ne : i<k) : Sep b (D (f i)) (D (f k)) := by
    obtain ⟨d,u,w,y⟩ := (J k K).2
    have z := w b ⟨p,l,K⟩
    intro j c j' c' e
    apply y i ne j c j' c'
    rw [←link _ (H i I) _ u.1 z,←link _ (H k K) _ u.1 z,e]
  have R i (I : i<IslandPortRatioRelayMatch.many n b) k (K : k<IslandPortRatioRelayMatch.many n b) (ne : i≠k) : Sep b (D (f i)) (D (f k)) := by
    rcases ne.lt_or_gt with e|e
    · exact R0 i I k K e
    exact fun j c j' c' => (R0 k K i I e j' c' j c).symm
  have eq x (X : x∈V) y (Y : y∈V) (e : F x=F y) j c :
      mark b (D x) j c=mark b (D y) j c := by
    unfold mark endB;rw [(g x X y Y e j c _ le_rfl).1]
  have track x (X : x∈V) j c t (T : t≤deadline n b) :
      IslandPortRatioRelayRead.read b (run (out (D x) j c) t)=mark b (D x) j c := by
    have I := mem_range.mp (s X)
    have u : out (D x) j c∈shell n := StripPoolFour.inside a (o.1 x I).1 j c
    obtain ⟨m,M,_,L,_⟩ := follow a (r x I j c).1 u (r x I j c).2 l (by omega)
    have e := IslandPortRatioRelaySpeed.speed u (r x I j c).2 p
      (by unfold IslandPortRatioRelayTop.top at l;omega : b≤height n) (t:=m) (le_trans (le_of_eq L.1) L.2.1)
    exact IslandPortRatioRelayMatch.suffix L (by unfold deadline at T;omega)
  refine ⟨H,?_⟩
  intro i I k K ne
  refine ⟨fun e => R i I k K ne 0 false 0 false (eq _ (H i I) _ (H k K) e 0 false),?_⟩
  intro x X A y Y B j c j' c'
  have z : mark b (D x) j c≠mark b (D y) j' c' := by
    rw [eq _ X _ (H i I) A,eq _ Y _ (H k K) B]
    exact R i I k K ne _ _ _ _
  refine ⟨z,?_⟩
  intro t T v W e
  apply z
  rw [←track x X j c t T,←track y Y j' c' v W,e]
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,Ready n ∧ ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧
      IslandPortRatioRelayPool.Escapes n k ∧ ∃ D : ℕ → Data n, Pool D ∧
        (∀ i<sizeN n,Stable (D i)) ∧ IslandPortRatioDirectDigits.Digits D k ∧
        ∃ V F G, Structure D V F G ∧ Counts V F G ∧ TogetherAt D V F ∧ Spread D V ∧
          Nested D V F := by
  apply (IslandPortRatioRelayPool.forced bad).mono
  rintro n ⟨a,k,b,p,q,e,D,o,h,d⟩
  obtain ⟨V,F,G,s,c,_,_⟩ := IslandPortRatioGroupResult.groups a.1 o
    (fun i I j w => (h i I j w).1)
  have r := spread a.1 o h s.1 s.2.1
  exact ⟨a,k,b,p,q,e,D,o,h,d,V,F,G,s,c,collapse s,r,
    nested a.1 o h s.1 r (collapse s)⟩
#print axioms forced
end
end IslandPortRatioRelayNested
