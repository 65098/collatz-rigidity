import ForestGridEarly
import ForestGridRoom
import ForestGridCore
namespace ForestGridDelay
open ForestGateFamily GuardDualTable Filter GateTest IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupJoint ForestGridRoom
open ForestSharpEdge Finset Classical GuardLinkFlowReal Clock24 CrossScale FloorVisits
open IslandPortRatioRelayDrop
variable {n : ℕ} {D : ℕ → Data n} {U : Finset ℕ}

def Apart (D : ℕ → Data n) (A : Finset ℕ) :=
  ∀ i∈A,∀ k∈A,i≠k → ∀ l b j c,∀ x≤time n,∀ y≤time n,
    run (out (D i) l b) x≠run (out (D k) j c) y

private theorem clockRange {B w b : ℕ} (h : 1000000000*w≤B) (l : b≤w) :
    b≤25*B/1000000 ∧ 25*B/1000000≤7922*B/10000 ∧ 25*B/1000000+6*w≤B ∧
    ∀ t : ℕ, t<481822*B/100000+1 → 20754*(t+6*w)≤100000*(B-25*B/1000000) := by
  refine ⟨by omega,by omega,by omega,?_⟩
  intro t T
  have e := (Nat.le_div_iff_mul_le (by decide : 0<100000)).mp (Nat.le_of_lt_succ T)
  omega

theorem select (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (s : U⊆range (sizeN n)) (h : 2^(ForestGridSize.width n-1)<U.card) :
    ∃ A⊆U,2^(13*height n/1000000)<A.card ∧ Apart D A := by
  let Y := fun (j : Coord n × Fin (time n+1)) i => run (out (D i) j.1.1 j.1.2) j.2.val
  have B := StripRelayPace.small a
  have C := StripRelayPace.sizes n
  obtain ⟨L,R,P,Q⟩ := clockRange B C.2.1
  have small (j) (y : ℕ) : (U.filter fun k => Y j k=y).card≤2^(995001*height n/1000000-cut n) := by
    apply ForestGridEarly.bound (y:=y) a p r ((filter_subset ..).trans s)
      L R P
    intro i I
    exact ⟨j.1.1,j.1.2,j.2.val,Q _ j.2.isLt,(mem_filter.mp I).2⟩
  obtain ⟨A,u,d,g⟩ := ForestSharpSelect.select U Y _ _ small (by simp) ((room a).trans_lt h)
  refine ⟨A,u,d,?_⟩
  intro i I k K ne l b j c x X y Y'
  exact g i I k K ne ((l,b),⟨x,Nat.lt_succ_of_le X⟩) ((j,c),⟨y,Nat.lt_succ_of_le Y'⟩)

def Window (D : ℕ → Data n) (U : Finset ℕ) :=
  ∀ l b,∃ t,481834*height n<100000*t ∧ 100000*t<481928*height n ∧
    ∃ z≤2^stop n,∃ q,∀ i∈U,Landing (2^stop n) (out (D i) l b) z t ∧ odds (out (D i) l b) t=q

private theorem interval {B b w t : ℕ} (m : 1000000000*w≤B) (k : 0<w) (d : b≤w)
    (l : 100000*(B-b)≤20754*(t+6*w)) (u : 83*t≤400*(B-b)+498*w) :
    481834*B<100000*t ∧ 100000*t<481928*B := by omega

theorem window (a : 2^128≤n) (h : ForestGridColor.First D U) : Window D U := by
  intro l b
  obtain ⟨t,_,⟨L,R⟩,e⟩ := h (l,b)
  have h := StripRelayPace.sizes n
  have d := interval (StripRelayPace.small a) ((by decide : 0<5000000000).trans_le h.1) h.2.1 L R
  exact ⟨t,d.1,d.2,e⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      (∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i)) ∧
      ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
        ∃ W⊆V,Window D W ∧ ForestGateOrder.Nested D W F ∧
          ∃ U⊆W,2^(ForestGridSize.width n-1)<U.card ∧
            StripRelayGrid.All n (ForestGridSize.width n) D id U ∧
            ∃ A⊆U,2^(13*height n/1000000)<A.card ∧ Apart D A := by
  apply (ForestGridCore.forced bad).mono
  rintro n ⟨a,D,p,r,V,F,G,h,g,W,w,m,f,U,u,d,e⟩
  exact ⟨a,D,p,r,V,F,G,h,g,W,w,window a m,f,U,u,d,e,select a p r (u.trans (w.trans h.1)) d⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGridDelay.select, #[`ForestGridEarly.bound,`ForestSharpSelect.select,`ForestGridRoom.room]),
      (`ForestGridDelay.window, #[`StripRelayPace.small,`StripRelayPace.sizes]),
      (`ForestGridDelay.forced, #[`ForestGridCore.forced,`ForestGridDelay.window,`ForestGridDelay.select])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGridDelay
