import ForestRadixSelect
import ForestRadixIso
import ForestRadixUnits
namespace ForestRadixResult
open ForestGateFamily GuardDualTable Finset Classical GuardLinkFlowReal ForestGridSize
open IslandPortRatioRelayDrop ForestGridResult FloorVisits CrossScale Clock24
open IslandPortRatioDirectPack ForestTreeCells IslandPortRatioRelayMatch ForestTernarySync
open ForestTreeResult ForestGridDelay Filter GateTest IslandPortRatioGroupLayer IslandPortRatioGroupJoint
open ForestTernaryResult ForestRadixLift ForestSharpEdge
variable {n b c i : ℕ} {D : ℕ → Data n} {U : Finset ℕ}

def Three (S : Finset ℕ) (X : ℕ → ℕ) (i k : ℕ) :=
  ∀ d<3,∃ j∈S,X j%3^(k+1)=X i%3^k+3^k*d

def Rich (D : ℕ → Data n) (S : Finset ℕ) (i b c : ℕ) :=
  ∃ V⊆S,S.card<2*V.card ∧ ∀ j d,
    let X := fun x => mark c (D x) j d
    ∃ t≤5*height n,∃ q,(∀ x∈S,Landing (2^b) (X x) (mark b (D i) j d) t ∧ odds (X x) t=q) ∧
    ∀ x∈V,∃ E : Finset ℕ,E.card<120*height n/1000000 ∧
      ∀ k<exponent n b c,k∉E → Three S X x k ∧ Three S (fun y => OddCharge.loss (X y) t) x (q+k)

theorem rich (a : 2^128≤n) (gap : b+35*height n/1000000≤c)
    (u : c≤IslandPortRatioRelayTop.top n) (big : 2^(c-(b+35*height n/1000000))<U.card)
    (h : Layer D U i b c) : Rich D U i b c := by
  let F := fun (j : Coord n) x => mark c (D x) j.1 j.2
  have inj (j : Coord n) : Set.InjOn (fun x => F j x%3^exponent n b c) U := by
    obtain ⟨_,_,_,_,g⟩ := h j.1 j.2
    exact g
  obtain ⟨V,v,bigV,H⟩ := ForestRadixSelect.select a gap u big F _ rfl inj
  refine ⟨V,v,bigV,?_⟩
  intro j d X
  obtain ⟨t,T,q,L,_⟩ := h j d
  refine ⟨t,T,q,L,?_⟩
  let Y := fun x => OddCharge.loss (X x) t
  have affine (x) (I : x∈U) : Y x+3^q*X x=2^t*mark b (D i) j d := by
    have eq := Nat.sub_add_cancel (OddCharge.ordered (X x) t)
    change Y x+3^odds (X x) t*X x=2^t*run (X x) t at eq
    rw [show odds (X x) t=q from (L x I).2,show run (X x) t=_ from (L x I).1.1] at eq
    exact eq
  intro x I
  have z := H x I (j,d)
  rw [ForestRadixPath.exactCount] at z
  refine ⟨_,z,?_⟩
  intro k K N
  have m : (kids U X k (X x%3^k)).card=3 := by
    by_contra e
    exact N (mem_filter.mpr ⟨mem_range.mpr K,e⟩)
  have w := ForestRadixIso.transfer (X:=X) (Y:=Y) (q:=q)
    (fun j J p P => (affine j J).trans (affine p P).symm) (v I) k
  exact ⟨complete m,complete (w.symm.trans m)⟩

def Rows (D : ℕ → Data n) (U : Finset ℕ) :=
  ∀ i∈U,∀ b c,stop n≤b → b+35*height n/1000000≤c → c≤IslandPortRatioRelayTop.top n →
    ∃ A⊆cell D U b i,2^(c-(b+35*height n/1000000))<A.card ∧ Layer D A i b c ∧ Digits D A i b c ∧ Rich D A i b c

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
        ∃ W⊆V,Window D W ∧ ForestGateOrder.Nested D W F ∧
          ∃ U⊆W,2^(width n-1)<U.card ∧ Branches D U ∧ Lists D U ∧ Tree D U ∧ Pattern D U ∧ Rows D U ∧
            ∃ A⊆U,2^(13*height n/1000000)<A.card ∧ Apart D A := by
  apply (ForestTernaryResult.forced bad).mono
  rintro n ⟨a,D,p,V,F,G,h,g,W,w,m,f,U,u,d,e,L,T,P,Z⟩
  refine ⟨a,D,p,V,F,G,h,g,W,w,m,f,U,u,d,e,L,T,P,?_,Z⟩
  intro i I b c l gap v
  obtain ⟨A,X,B,H,R⟩ := P.2 i I b c l gap v
  exact ⟨A,X,B,H,R,rich a gap v B H⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRadixResult.rich, #[`ForestRadixSelect.select,`OddCharge.ordered,`ForestRadixPath.exactCount,
        `ForestRadixIso.transfer,`ForestRadixLift.complete]),
      (`ForestRadixResult.forced, #[`ForestTernaryResult.forced,`ForestRadixResult.rich])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestRadixResult
