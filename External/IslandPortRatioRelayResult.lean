-- Lean 4.30.0-rc2. All rows of different selected parent groups avoid one another.
import IslandPortRatioRelaySpeed
namespace IslandPortRatioRelayResult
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

def deadline (n b : ℕ) := max (height n) (477*(height n-b-stop n)/100)
def LongPack (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) (b : ℕ) :=
  ∃ f : ℕ → ℕ,(∀ i<IslandPortRatioRelayMatch.many n b,f i∈V) ∧ ∀ i<IslandPortRatioRelayMatch.many n b,∀ k<IslandPortRatioRelayMatch.many n b,i≠k →
    F (f i)≠F (f k) ∧
    ∀ x∈V,F x=F (f i) → ∀ y∈V,F y=F (f k) → ∀ j c j' c',
      mark b (D x) j c≠mark b (D y) j' c' ∧
      ∀ t≤deadline n b,∀ v≤deadline n b,run (out (D x) j c) t≠run (out (D y) j' c') v
theorem longPack (a : 2^128≤n) (o : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    (s : V⊆range (sizeN n)) (h : Spread D V) (g : TogetherAt D V F)
    (p : 5*stop n≤b) (l : b≤IslandPortRatioRelayTop.top n) : LongPack D V F b := by
  obtain ⟨f,H,R⟩ := IslandPortRatioRelayMatch.pack h (by omega : stop n≤b) l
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
  refine ⟨f,H,?_⟩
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
          ∀ b,5*stop n≤b → b≤IslandPortRatioRelayTop.top n → LongPack D V F b := by
  apply (IslandPortRatioRelayPool.forced bad).mono
  rintro n ⟨a,k,b,p,q,e,D,o,h,d⟩
  obtain ⟨V,F,G,s,c,_,_⟩ := IslandPortRatioGroupResult.groups a.1 o
    (fun i I j w => (h i I j w).1)
  have r := spread a.1 o h s.1 s.2.1
  exact ⟨a,k,b,p,q,e,D,o,h,d,V,F,G,s,c,collapse s,r,
    fun _ => longPack a.1 o h s.1 r (collapse s)⟩
#print axioms forced
end
end IslandPortRatioRelayResult
