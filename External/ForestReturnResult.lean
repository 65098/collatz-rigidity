import ForestReturnPrice
import ForestReturnMotion
import ForestReturnJoint
import ForestSplitJump
import ForestSplitSelect
namespace ForestReturnResult
open ForestOddLinear
open ForestOddGoodDegree
open ForestOddNetwork
open ForestGateFamily FloorVisits Clock24 CrossScale Finset Filter GateTest
open ForestOddTight IslandPortRatioRelayDrop

def Split (n : ℕ) :=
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
          ((∀ y∈A,Many n t q y (f y)) ∨ (∀ y∈A,Many n t q (f y) y)) ∧
          (∀ y∈A,ForestReturnMotion.Motion y (f y) u) ∧
          ∃ d,r≤d ∧ d<35*height n/100 ∧ d<u ∧
            (∀ y∈A,y%2^d=f y%2^d ∧ run y d%2≠run (f y) d%2) ∧
            ∃ C⊆A,2^(r-88*height n/1000000)<C.card ∧
              ∃ k,height n/10≤k ∧ (∀ y∈C,odds y d=k) ∧
                (∀ y∈C,∀ w∈C,run y d+run (f w) d=run w d+run (f y) d) ∧
                2^(8*height n/100)<2*(C.image fun y=>(run (f y) (d+1):ℤ)-(run y (d+1):ℤ)).card ∧
                2^(8*height n/100)<(C.image fun y=>run y d).card ∧
                3^(p-k)*((C.image fun y=>run y d).card-1)≤2^(u-d)*(p-k) ∧
                19*((p-k)/12)+79*height n/1000≤u-d

theorem splitResult {n : ℕ} (h : 2^128≤n) (S : ForestReturnJoint.Joint n) : Split n := by
  obtain ⟨W,B,t,T,q,z,u,U,p,P,L,H⟩ := S
  unfold Split
  intro r a loss
  refine ⟨W,B,t,T,q,z,u,U,p,P,L,?_⟩
  intro x X
  obtain ⟨v,b,ne,A,D,M,J,f,m,F,G,O⟩ := H x X
  refine ⟨v,b,ne,A,D,M,J,f,m,F,G,O,?_,?_⟩
  · intro y Y
    have a1 := L y (D Y)
    have a2 := L _ (F y Y).1
    exact ForestReturnMotion.motion h (U.trans T) a1.2.2.2.1 a2.2.2.2.1 a1.2.2.2.2.1 a2.2.2.2.2.1
  have cnt (y) (Y : y∈W) := (L y Y).2.2.2.2.1
  have sh (y) (Y : y∈A) (w) (Z : w∈A) := (G y Y w Z).1
  obtain ⟨d,l,g,e,R,C,c,N,k,K,Q,Z⟩ := ForestSplitSelect.select (f:=f) h M J
    (fun y Y => (F y Y).2.2.2.2.1)
    (fun y Y => (ForestMixedPrefix.converse (F y Y).2.2.2.2.2.2).symm) sh
    (fun y Y => (Nat.zero_le _).trans_lt (F y Y).2.2.2.1.2.1)
    (fun y Y => ⟨cnt y (D Y),cnt _ (F y Y).1⟩)
    (fun y Y => (F y Y).2.2.2.1.2.2.1)
  obtain ⟨eq,card⟩ := ForestSplitJump.jump (f:=f) (fun y Y => R y (c Y))
    (fun y Y w V => sh y (c Y) w (c V)) Q
  have lands (y) (Y : y∈C) : Landing (2^a) y (run x u) u ∧ odds y u=p ∧ odds y d=k := by
    have V := L y (D (c Y))
    rw [←(F y (c Y)).2.1]
    exact ⟨V.2.2.2.1,V.2.2.2.2.1,Q y Y⟩
  have cap := ForestReturnSpace.suffix e.le lands
  have bound : p≤5*height n := (cnt x X) ▸ (ForestGateFiber.oddCount x u).trans (U.trans T)
  exact ⟨d,l,g,e,R,C,c,N,k,K,Q,eq,Z.trans_le card,Z,cap,ForestReturnPrice.price h bound Z cap⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Split n :=
  (ForestReturnJoint.forced bad).mono fun _ h => ⟨h.1,splitResult h.1 h.2⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReturnResult.splitResult, #[`ForestReturnPrice.price,`ForestReturnSpace.suffix,`ForestReturnMotion.motion,`ForestSplitSelect.select,`ForestSplitJump.jump,`ForestMixedPrefix.converse]),
      (`ForestReturnResult.forced, #[`ForestReturnJoint.forced,`ForestReturnResult.splitResult])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestReturnResult
