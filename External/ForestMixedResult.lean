import ForestMixedSelect
import ForestMixedPrefix
import ForestMixedIso
import ForestMixedInj
namespace ForestMixedResult
open ForestRadixResult ForestMixedMass
open ForestGateFamily GuardDualTable Finset Classical GuardLinkFlowReal ForestGridSize
open IslandPortRatioRelayDrop ForestGridResult FloorVisits CrossScale Clock24
open IslandPortRatioDirectPack ForestTreeCells IslandPortRatioRelayMatch ForestTernarySync
open ForestTreeResult ForestGridDelay Filter GateTest IslandPortRatioGroupLayer IslandPortRatioGroupJoint
open ForestTernaryResult ForestRadixLift ForestSharpEdge
variable {n b c i : ℕ} {D : ℕ → Data n} {U : Finset ℕ}


def Mixed (D : ℕ → Data n) (S : Finset ℕ) (b c : ℕ) :=
  ∃ V⊆S,S.card<2*V.card ∧ ∀ x∈V,∀ j d,∀ r≤c-b,
    let X := fun y => mark c (D y) j d
    let A := block S X r (X x%2^r)
    (∀ y∈A,∀ t<r,run (X y) t%2=run (X x) t%2) ∧
    ∃ E : Finset ℕ,E.card<120*height n/1000000 ∧
      ∀ k<ForestMixedPrice.depth n b c r,k∉E →
        Three A X x k ∧ Three A (fun y => run (X y) r) x (odds (X x) r+k)

theorem mixed (a : 2^128≤n) (gap : b+35*height n/1000000≤c)
    (u : c≤IslandPortRatioRelayTop.top n) (big : 2^(c-(b+35*height n/1000000))<U.card)
    (h : Layer D U i b c)
    (lo : ∀ j d,2^(b-1)≤mark b (D i) j d)
    (hi : ∀ x∈U,∀ j d,mark c (D x) j d≤2^c) : Mixed D U b c := by
  let F := fun (j : Coord n) x => mark c (D x) j.1 j.2
  obtain ⟨V,v,B,H⟩ := ForestMixedSelect.select a gap u big F
    (fun j _ w => ForestMixedInj.inj a gap u w h j.1 j.2 (lo _ _) (fun x I => hi x I _ _))
  refine ⟨V,v,B,?_⟩
  intro x I j d r R X A
  have e : ∀ y∈A,X y%2^r=X x%2^r := fun y J => (mem_filter.mp J).2
  refine ⟨fun y J t T => (ForestMixedPrefix.prefix (e y J) t T.le).2 T,?_⟩
  have z := H x I (j,d) r R
  unfold penalty at z
  rw [ForestRadixPath.exactCount] at z
  refine ⟨_,z,?_⟩
  intro k K N
  have m : (kids A X k (X x%3^k)).card=3 := by
    by_contra f
    exact N (mem_filter.mpr ⟨mem_range.mpr K,f⟩)
  have g : Three A X x k := complete m
  exact ⟨g,ForestMixedIso.transfer (mem_filter.mpr ⟨v I,rfl⟩ : x∈A) e g⟩

def MixedRows (D : ℕ → Data n) (U : Finset ℕ) :=
  ∀ i∈U,∀ b c,stop n≤b → b+35*height n/1000000≤c → c≤IslandPortRatioRelayTop.top n →
    ∃ A⊆cell D U b i,2^(c-(b+35*height n/1000000))<A.card ∧ Layer D A i b c ∧ Digits D A i b c ∧ Rich D A i b c ∧ Mixed D A b c

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
        ∃ W⊆V,Window D W ∧ ForestGateOrder.Nested D W F ∧
          ∃ U⊆W,2^(width n-1)<U.card ∧ Branches D U ∧ Lists D U ∧ Tree D U ∧ Pattern D U ∧ MixedRows D U ∧
            ∃ A⊆U,2^(13*height n/1000000)<A.card ∧ Apart D A := by
  apply (ForestGridResult.forced bad).mono
  rintro n ⟨a,D,p,r,V,F,G,h,g,W,w,m,f,U,u,d,e,L⟩
  have s := u.trans (w.trans h.1)
  refine ⟨a,D,p,V,F,G,h,g,W,w,m,f,U,u,d,e,lists a p r s e,?_,?_,?_,L⟩
  · intro i I b c l gap v
    refine ⟨?_,ForestTreeCard.bounds a p r s e l gap v I⟩
    intro A H
    obtain ⟨k,K,rfl⟩ := mem_image.mp H
    exact ForestTreeLevels.child e l (by omega) (by omega) K

  · refine ⟨fun _ l v _ I => ForestTernaryUnit.unit a p r s e l v I,?_⟩
    intro i I b c l gap v
    obtain ⟨A,X,B,H⟩ := ForestTernarySync.sync a p r s e l gap v I
    exact ⟨A,X,B,H,digits a gap v B H⟩
  intro i I b c l gap v
  obtain ⟨A,X,B,H⟩ := ForestTernarySync.sync a p r s e l gap v I
  refine ⟨A,X,B,H,digits a gap v B H,rich a gap v B H,mixed a gap v B H ?_ ?_⟩
  · exact fun j d => (ForestMixedInj.bounds a p r s l (by omega) I j d).1
  exact fun x J j d => (ForestMixedInj.bounds a p r s (by omega) v (mem_filter.mp (X J)).1 j d).2

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMixedResult.mixed, #[`ForestMixedSelect.select,`ForestMixedInj.inj,`ForestMixedIso.transfer,`ForestMixedPrefix.prefix,`ForestRadixPath.exactCount,`ForestRadixLift.complete]),
      (`ForestMixedResult.forced, #[`ForestGridResult.forced,`ForestMixedResult.mixed,`ForestRadixResult.rich,`ForestMixedInj.bounds,
        `ForestTreeResult.lists,`ForestTreeCard.bounds,`ForestTreeLevels.child,`ForestTernaryUnit.unit,
        `ForestTernarySync.sync,`ForestTernaryResult.digits])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestMixedResult
