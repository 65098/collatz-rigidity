import ForestReturnShared
import ForestOddOrient
import ForestOddPost
namespace ForestReturnJoint
open ForestReturnShared ForestOddLinear
open ForestOddGoodDegree
open ForestOddNetwork
open ForestGateFamily FloorVisits Clock24 CrossScale Finset Filter GateTest
open ForestOddTight IslandPortRatioRelayDrop

def Joint (n : ℕ) :=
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
      ∀ x∈W,∃ v≤2^a,v≠run x u ∧ ∃ A⊆W,2^(r-87*height n/1000000)<A.card ∧
        Set.InjOn (fun y => y%2^r) A ∧
        ∃ f : ℕ → ℕ,∃ m,
          (∀ y∈A,f y∈W ∧ run y u=run x u ∧ run (f y) u=v ∧ (Far n t q z y (f y) ∧ height n/1000<(ForestOddDistance.diff y (f y) u p).card ∧ y%2^(35*height n/100)≠f y%2^(35*height n/100) ∧ height n/1000<(ForestReturnHamming.mism y (f y) u).card) ∧
            odds y r=m ∧ odds (f y) r=m ∧ ∀ j<r,run (f y) j%2=run y j%2) ∧
          (∀ y∈A,∀ w∈A,y+f w=w+f y ∧ run y r+run (f w) r=run w r+run (f y) r) ∧
          ((∀ y∈A,Many n t q y (f y)) ∨ (∀ y∈A,Many n t q (f y) y))

theorem joint {n : ℕ} (h : 2^128≤n) (S : Shared n) : Joint n := by
  obtain ⟨W,B,t,T,q,z,u,U,p,P,L,H⟩ := S
  unfold Joint
  intro r a loss
  refine ⟨W,B,t,T,q,z,u,U,p,P,L,?_⟩
  intro x X
  obtain ⟨v,b,ne,A,D,M,J,F⟩ := H x X
  choose! f I G R K using (fun y Y => (F y Y).2)
  have pm (y) (Y : y∈A) := (ForestMixedPrefix.converse (K y Y)).symm
  have land (j) (i : j∈W) (s : ℕ) (E : run j u=s) : Landing (2^a) j s u :=
    E ▸ (L j i).2.2.2.1
  have count (j) (i : j∈W) := (L j i).2.2.2.2.1
  have shift (y) (Y : y∈A) (w) (Z : w∈A) : y+f w=w+f y :=
    ForestOddTranslate.shift h (U.trans T) (land y (D Y) _ (F y Y).1) (land w (D Z) _ (F w Z).1)
      (land _ (I y Y) _ (G y Y)) (land _ (I w Z) _ (G w Z))
      (count _ (D Y)) (count _ (D Z)) (count _ (I y Y)) (count _ (I w Z))
      (L _ (D Y)).1 (L _ (D Z)).1 (L _ (I y Y)).1 (L _ (I w Z)).1 (pm y Y) (pm w Z)
  obtain ⟨C,c,k,O⟩ := ForestOddOrient.orient h M f
    (fun y Y => ⟨(L y (D Y)).2.1,(L y (D Y)).2.2.1⟩)
    (fun y Y => ⟨(L _ (I y Y)).2.1,(L _ (I y Y)).2.2.1⟩) pm (fun y Y => (R y Y).1)
  obtain ⟨E,e,N,m,Q,Z⟩ := ForestOddPost.post h k f (fun y Y => pm y (c Y))
    (fun y Y w V => shift y (c Y) w (c V))
  have sub := e.trans c
  refine ⟨v,b,ne,E,sub.trans D,N,J.mono sub,f,m,?_,?_,?_⟩
  · exact fun y Y => ⟨I y (sub Y),(F y (sub Y)).1,G y (sub Y),R y (sub Y),
      (Q y Y).1,(Q y Y).2,K y (sub Y)⟩
  · exact fun y Y w V => ⟨shift y (sub Y) w (sub V),Z y Y w V⟩
  exact O.imp (fun g y Y => g y (e Y)) (fun g y Y => g y (e Y))

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Joint n :=
  (ForestReturnShared.forced bad).mono fun _ h => ⟨h.1,joint h.1 h.2⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReturnJoint.joint, #[`ForestOddTranslate.shift,`ForestMixedPrefix.converse,`ForestOddOrient.orient,`ForestOddPost.post]),
      (`ForestReturnJoint.forced, #[`ForestReturnShared.forced,`ForestReturnJoint.joint])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestReturnJoint
