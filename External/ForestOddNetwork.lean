import ForestOddProduct
import ForestOddCorePrice
import ForestOddCore
namespace ForestOddNetwork
open ForestGateFamily FloorVisits Clock24 CrossScale Finset Filter GateTest
open ForestOddTight IslandPortRatioRelayDrop

def Network (n : ℕ) :=
  let r := height n/3
  let a := gate n
  let loss := 41*height n/1000000
  ∃ W : Finset ℕ,2^(r+a-40*height n/1000000)<2*W.card ∧
    ∃ t≤5*height n,∃ q z,∃ u≤t,∃ p,
      Set.InjOn (fun x => (x%2^r,run x u)) W ∧
      ∀ x∈W,x≤2^(IslandPortRatioRelayTop.top n) ∧ Landing (2^(stop n)) x z t ∧
        odds x t=q ∧ Landing (2^a) x (run x u) u ∧ odds x u=p ∧
        Landing (2^(stop n)) (run x u) z (t-u) ∧ odds (run x u) (t-u)=q-p ∧
        2^(a-loss)≤(W.filter fun y => y%2^r=x%2^r).card ∧
        2^(r-loss)≤(W.filter fun y => run y u=run x u).card

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Network n := by
  apply (ForestOddPack.full bad).mono
  rintro n ⟨h,D,p,V,F,G,S,g,W,w,m,f,U,u,d,e,L,T,P,R,H,_⟩
  obtain ⟨A,B,t,v,q,z,k,K,o,Y,J⟩ := ForestOddProduct.product h R H
    (card_pos.mp ((Nat.two_pow_pos _).trans d)) 0 false
  have small (x) (I : x∈A) : run x k<2^gate n+1 :=
    Nat.lt_succ_of_le (Y x I).2.2.2.1.2.1
  obtain ⟨C,c,b,Q⟩ := ForestOddCore.core (fun x => x%2^(height n/3)) (fun x => run x k)
    _ _ _ _ (fun x _ => Nat.mod_lt _ (Nat.two_pow_pos _)) small
    ((ForestOddCorePrice.price h).trans B)
  refine ⟨h,C,B.trans b,t,v,q,z,k,K,o,J.mono c,?_⟩
  intro x I
  obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := Y x (c I)
  exact ⟨a1,a2,a3,a4,a5,a6,a7,Q x I⟩

open Lean in
run_cmd do
  let n := `ForestOddNetwork.forced
  let some ci := (← getEnv).find? n | throwError "Missing theorem"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in [`ForestOddPack.full,`ForestOddProduct.product,`ForestOddCore.core,`ForestOddCorePrice.price] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddNetwork
