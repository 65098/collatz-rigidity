import ForestTreeTrace
import ForestTreeCard
namespace ForestTreeResult
open ForestGateFamily GuardDualTable Filter GateTest IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupJoint ForestGridResult
open Finset Classical GuardLinkFlowReal Clock24 CrossScale FloorVisits
open IslandPortRatioRelayDrop ForestGridDelay ForestGridSize ForestTreeCells ForestTreeCard
variable {n b : ℕ} {D : ℕ → Data n} {U : Finset ℕ}

def Lists (D : ℕ → Data n) (U : Finset ℕ) :=
  ∀ b,stop n≤b → b≤IslandPortRatioRelayTop.top n → ∀ y : ℕ,
    ∃ I⊆U,I.card≤2^(32*height n/1000000) ∧
      ∀ i∈U, (∃ j d t,20754*(t+6*StripRelayPace.step n)≤100000*(height n-b) ∧
        run (out (D i) j d) t=y) →
      ∃ k∈I,(∀ c,stop n≤c → c≤b → same D c k i) ∧
        ∀ j d,∃ t≤5*height n,∀ u≥t,run (out (D k) j d) u=run (out (D i) j d) u ∧
          odds (out (D k) j d) u=odds (out (D i) j d) u

theorem lists (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (s : U⊆range (sizeN n)) (h : Branches D U) : Lists D U := by
  intro b l u y
  obtain ⟨I,v,g,m⟩ := ForestTreeList.cover a p r s h l u (IslandPortRatioRelayRead.read b y)
  refine ⟨I,v,g,?_⟩
  rintro i H ⟨j,d,t,T,e⟩
  have J := mem_range.mp (s H)
  have inside := StripPoolFour.inside a (p.1 i J).1 j d
  obtain ⟨f,w⟩ := r i J j d
  obtain ⟨z,_,_,L,_⟩ := IslandPortRatioRelayRead.follow a f inside w u l
  have q := (StripRelayDeadline.range a inside w l (by unfold IslandPortRatioRelayTop.top at u;omega)
    (t:=z) (by rw [L.1];exact L)).1
  have eq : IslandPortRatioRelayMatch.mark b (D i) j d=IslandPortRatioRelayRead.read b y := by
    rw [←e]
    exact (IslandPortRatioRelayMatch.suffix L (show t≤z by omega)).symm
  obtain ⟨k,K,R⟩ := m i H ⟨j,d,eq⟩
  have E := (mem_filter.mp R).2
  have A := mem_range.mp (s (v K))
  exact ⟨k,K,fun _ => ForestTreeTrace.lower a p r A J l u E,ForestTreeTrace.bounded a p r A J l u E⟩

def Tree (D : ℕ → Data n) (U : Finset ℕ) :=
  ∀ i∈U,∀ b c,stop n≤b → b+33*height n/1000000≤c →
    c≤IslandPortRatioRelayTop.top n →
    (∀ A∈children D U b c i,A⊆cell D U b i) ∧
    2^(c-(b+33*height n/1000000))<(children D U b c i).card ∧
    (children D U b c i).card≤2^(c-b+32*height n/1000000)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
        ∃ W⊆V,Window D W ∧ ForestGateOrder.Nested D W F ∧
          ∃ U⊆W,2^(width n-1)<U.card ∧ Branches D U ∧ Lists D U ∧ Tree D U ∧
            ∃ A⊆U,2^(13*height n/1000000)<A.card ∧ Apart D A := by
  apply (ForestGridResult.forced bad).mono
  rintro n ⟨a,D,p,r,V,F,G,h,g,W,w,m,f,U,u,d,e,L⟩
  have s := u.trans (w.trans h.1)
  refine ⟨a,D,p,V,F,G,h,g,W,w,m,f,U,u,d,e,lists a p r s e,?_,L⟩
  intro i I b c l gap v
  refine ⟨?_,ForestTreeCard.bounds a p r s e l gap v I⟩
  intro A H
  obtain ⟨k,K,rfl⟩ := mem_image.mp H
  exact ForestTreeLevels.child e l (by omega) (by omega) K

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeResult.lists, #[`ForestTreeList.cover,`StripPoolFour.inside,
        `IslandPortRatioRelayRead.follow,`StripRelayDeadline.range,`IslandPortRatioRelayMatch.suffix,
        `ForestTreeTrace.lower,`ForestTreeTrace.bounded]),
      (`ForestTreeResult.forced, #[`ForestGridResult.forced,`ForestTreeResult.lists,
        `ForestTreeCard.bounds,`ForestTreeLevels.child])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTreeResult
