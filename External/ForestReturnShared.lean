import ForestReturnDegree
import ForestOddEarlyCount
import ForestOddEarlyClock
namespace ForestReturnShared
open ForestOddGoodDegree
open ForestOddNetwork
open ForestGateFamily FloorVisits Clock24 CrossScale Finset Filter GateTest
open ForestOddTight IslandPortRatioRelayDrop

def Shared (n : ℕ) :=
  let r := height n/3
  let a := gate n
  let loss := 41*height n/1000000
  ∃ W : Finset ℕ,2^(r+a-40*height n/1000000)<2*W.card ∧
    ∃ t≤5*height n,∃ q z,∃ u≤t,∃ p,
      Set.InjOn (fun x => (x%2^r,run x u)) W ∧
      (∀ x∈W,x≤2^(IslandPortRatioRelayTop.top n) ∧ Landing (2^(stop n)) x z t ∧
        odds x t=q ∧ Landing (2^a) x (run x u) u ∧ odds x u=p ∧
        Landing (2^(stop n)) (run x u) z (t-u) ∧ odds (run x u) (t-u)=q-p ∧
        2^(a-loss)≤(W.filter fun y => y%2^r=x%2^r).card ∧
        2^(r-loss)≤(W.filter fun y => run y u=run x u).card) ∧
      ∀ x∈W,∃ v≤2^a,v≠run x u ∧ ∃ A⊆W,2^(r-85*height n/1000000)<A.card ∧
        Set.InjOn (fun y => y%2^r) A ∧
        ∀ y∈A,run y u=run x u ∧ ∃ w∈W,run w u=v ∧ (Far n t q z y w ∧ height n/1000<(ForestOddDistance.diff y w u p).card ∧ y%2^(35*height n/100)≠w%2^(35*height n/100) ∧ height n/1000<(ForestReturnHamming.mism y w u).card) ∧
          ∀ j<r,run w j%2=run y j%2

theorem shared {n : ℕ} (h : 2^128≤n) (N : Network n) : Shared n := by
  obtain ⟨W,B,t,T,q,z,u,U,p,P,L⟩ := N
  unfold Shared
  intro r a loss
  refine ⟨W,B,t,T,q,z,u,U,p,P,L,?_⟩
  intro x X
  have high (y) (Y : y∈W) : run y u<2^a+1 :=
    Nat.lt_succ_of_le (L y Y).2.2.2.1.2.1
  have Q (y) (Y : y∈W) := (L y Y).2.2.2.2.1
  have clk := ForestOddEarlyClock.clock h B (p:=p) (u:=u)
    (fun y Y => ⟨(L y Y).2.2.2.1.2.1,Q y Y⟩)
  have cnt := ForestOddEarlyCount.count h B (fun y Y => (L y Y).1) Q (by omega)
  have size := (StripPoolRates.room h).1
  have long : 47*height n/100≤u := by omega
  obtain ⟨v,H,ne,M⟩ := ForestOddGoodOverlap.overlap (fun y => y%2^r) (fun y => run y u)
    (fun y w => Far n t q z y w ∧ height n/1000<(ForestOddDistance.diff y w u p).card ∧ y%2^(35*height n/100)≠w%2^(35*height n/100) ∧ height n/1000<(ForestReturnHamming.mism y w u).card) _ _ _ _ P high
    (ForestReturnDegree.degree h T long U Q (fun y Y => ⟨(L y Y).2.1,(L y Y).2.2.1⟩) (fun y Y => (L y Y).1)
      (fun y Y => (L y Y).2.2.2.2.2.2.2.1)) x X (L x X).2.2.2.2.2.2.2.2
    (ForestOddGoodPrice.price h)
  refine ⟨v,Nat.le_of_lt_succ H,ne,_,filter_subset _ _,M,?_,?_⟩
  · intro y Y w J e
    obtain ⟨I,g,_⟩ := mem_filter.mp Y
    obtain ⟨K,f,_⟩ := mem_filter.mp J
    exact P I K (Prod.ext e (g.trans f.symm))
  intro y Y
  obtain ⟨_,g,w,J,e,f,far⟩ := mem_filter.mp Y
  exact ⟨g,w,J,f,far,fun j l => (ForestMixedPrefix.prefix e j l.le).2 l⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Shared n :=
  (ForestOddNetwork.forced bad).mono fun _ h => ⟨h.1,shared h.1 h.2⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReturnShared.shared, #[`ForestReturnDegree.degree,`ForestOddEarlyClock.clock,`ForestOddEarlyCount.count,`ForestOddGoodOverlap.overlap,`ForestOddGoodPrice.price,`ForestMixedPrefix.prefix]),
      (`ForestReturnShared.forced, #[`ForestOddNetwork.forced,`ForestReturnShared.shared])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestReturnShared
