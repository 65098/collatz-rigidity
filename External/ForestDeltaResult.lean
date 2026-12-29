import ForestRangeResult
import ForestDeltaBlock
import ForestDeltaError
import ForestDeltaResidue

namespace ForestDeltaResult
open ForestDeltaError ForestDeltaResidue ForestGateFamily Clock24 CrossScale GateTest ForestOddTight FloorVisits Filter Finset ForestTwinShift

def Family (n : ℕ) :=
  let r := height n/3
  let a := gate n
  ∃ i<2^r,∃ j<2^r,2^(r-44*height n/1000000)≤Nat.dist i j ∧
    2^(15*height n/100)≤Nat.dist (run i r) (run j r) ∧
    ∃ k≤r,r≤2*k+height n/25 ∧ odds i r=k ∧ odds j r=k ∧ ∃ s≥53*height n/100,a+7*height n/100≤s ∧
    ∃ l≤s,∃ d≤height n/50,0<d ∧ r+s+d≤5*height n ∧ ∃ m,
    let X := fun q => run i r+3^k*q
    let Y := fun q => run j r+3^k*q
    let Z := fun q => run (X q) s
    let f := fun q => run (Z q) d
    ∃ A:Finset ℕ,2^(a-89*height n/1000000)<A.card ∧ Set.InjOn f A ∧
      (∀ q∈A,q<2^a ∧ Meet (X q) (Y q) s l ∧ Landing (2^a) (Z q) (f q) d ∧
        odds (Z q) d=m ∧ Z q%3=2 ∧
        Landing (2^a) (X q) (f q) (s+d) ∧ Landing (2^a) (Y q) (f q) (s+d)) ∧
      ∃ e<2^(90*height n/1000000),100*height n<e ∧ ∃ z:ℕ,e≤16*z ∧
        let c := (2:ℤ)^(s+d)*z-3^(l+m+k)*(e:ℤ)
        c≠0 ∧ ∃ W⊆A,2^(a-181*height n/1000000)<W.card ∧
          W.card≤(joint d m z).card*((2^(a-1)-1)/3^(m+1)+1) ∧
          ∀ q∈W,q+e∈A ∧ f (q+e)=f q+z ∧
            err (X (q+e)) (s+d) (l+m)-err (X q) (s+d) (l+m)=c ∧
            err (Y (q+e)) (s+d) (l+m)-err (Y q) (s+d) (l+m)=c ∧
            ∀ t≤s+d,∀ v∈({X q,Y q}:Finset ℕ),
              ∀ w∈({X (q+e),Y (q+e)}:Finset ℕ),run v t≠run w t

theorem family {n : ℕ} (h:2^128≤n) (g:ForestRangeResult.Family n) : Family n := by
  obtain ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,_⟩ := g
  let r := height n/3
  let X := fun q => run i r+3^k*q
  let Y := fun q => run j r+3^k*q
  let Z := fun q => run (X q) s
  let f := fun q => run (Z q) d
  have vis (q) (V:q∈A) : q<2^gate n ∧ Landing (2^gate n) (X q) (f q) (s+d) ∧
      odds (X q) (s+d)=l+m := by
    obtain ⟨a,b,_,o,_,x,_⟩ := R q V
    exact ⟨a,x,(ChargeLanding.splitOdds (X q) s d).trans (congrArg₂ Nat.add b.1 o)⟩
  obtain ⟨e,w,v,z,ZL,W,sub,big,M⟩ := ForestDeltaBlock.block h (ForestDeltaSlope.prefix I Oi)
    (show s+d≤5*height n by omega) (by omega) B vis
  have pos : 0<gate n := by
    have := (scale h).1
    have u : 8≤IslandPortRatioFutureScale.E n := by unfold IslandPortRatioFutureScale.E;omega
    unfold gate IslandPortRatioRelayTop.top
    omega
  have small : e<2^(s+d) := w.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,e,w,v,z,ZL,
    ForestDeltaError.nonzero (by omega) small,W,sub,big,?_,?_⟩
  · have hit (q) (V:q∈A) := ForestPathImage.hit P (R q V).2.2.1
        (R q V).2.2.2.1 (R q V).2.2.2.2.1
    apply ForestDeltaResidue.cap pos (fi.mono sub)
    intro q V
    obtain ⟨a,b,c⟩ := hit q (sub V)
    refine ⟨a,b,c,?_⟩
    rw [←(M q V).2]
    exact (hit _ (M q V).1).2.2
  intro q V
  obtain ⟨u,eq⟩ := M q V
  obtain ⟨_,a,_,_,_,x,y⟩ := R q (sub V)
  obtain ⟨_,b,_,_,_,x',y'⟩ := R _ u
  refine ⟨u,eq,ForestDeltaError.rigid (by rw [x'.1,x.1];exact eq),
    ForestDeltaError.rigid (by rw [y'.1,y.1];exact eq),?_⟩
  exact ForestRangeDisjoint.disjoint a b (fun g => (show q≠q+e by omega) (fi (sub V) u g))

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Family n :=
  (ForestRangeResult.forced bad).mono fun _ h => ⟨h.1,family h.1 h.2⟩
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDeltaResult.family, #[`ForestDeltaBlock.block,`ForestDeltaError.rigid,`ForestDeltaError.nonzero,`ForestDeltaResidue.cap,`ForestDeltaSlope.prefix,`ForestRangeDisjoint.disjoint]),
      (`ForestDeltaResult.forced, #[`ForestRangeResult.forced,`ForestDeltaResult.family])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDeltaResult
