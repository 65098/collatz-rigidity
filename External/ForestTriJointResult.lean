import ForestTriBefore
import ForestTriSimultaneous

namespace ForestTriJointResult
open ForestTriSimultaneous
open ForestTriTreeFork
open ForestTreeWeight ForestTreeSum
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
          (∀ q∈W,q+e∈A ∧ f (q+e)=f q+z ∧
            err (X (q+e)) (s+d) (l+m)-err (X q) (s+d) (l+m)=c ∧
            err (Y (q+e)) (s+d) (l+m)-err (Y q) (s+d) (l+m)=c) ∧
          let g := fun q => err (X q) (s+d) (l+m)
          ∃ b,b+28≤a/4 ∧ ∃ V⊆W,2^(a-183*height n/1000000)<V.card ∧
            (∀ q∈V,∀ u<28,let j := b+u
                full W j q ∧ full (W.image f) j (f q) ∧
                ∀ v:ℕ,v<16 → ∃ w∈W,g w%(16:ℤ)^(j+1)=g q%(16:ℤ)^j+(16:ℤ)^j*v) ∧
            height n/5≤l ∧ Rich n (s+d) V f ![X,Y,fun q=>X (q+e),fun q=>Y (q+e)]

theorem family {n : ℕ} (h:2^128≤n) (g:ForestTriTreeJoint.Family n) : Family n := by
  obtain ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,e,w,v,z,ZL,N,W,sub,big,C,M,b,bh,V,VW,VB,F,lo,_⟩ := g
  let r := height n/3
  let X := fun q => run i r+3^k*q
  let Y := fun q => run j r+3^k*q
  let f := fun q => run (run (X q) s) d
  have VA : V⊆A := fun _ Q => sub (VW Q)
  have bounds (q) (Q:q∈V) : f q<2^gate n := by
    have p : f (q+e)≤2^gate n := (R _ (M q (VW Q)).1).2.2.1.2.1
    have y : f (q+e)=f q+z := (M q (VW Q)).2.1
    omega
  have arms (q) (Q:q∈A) :
      (run (X q) (s+d)=f q ∧ odds (X q) (s+d)=l+m) ∧
      (run (Y q) (s+d)=f q ∧ odds (Y q) (s+d)=l+m) := by
    obtain ⟨_,a,_,o,_,x,y⟩ := R q Q
    refine ⟨⟨x.1,(ChargeLanding.splitOdds (X q) s d).trans (congrArg₂ Nat.add a.1 o)⟩,y.1,?_⟩
    have eq : run (Y q) s=run (X q) s := a.2.2.1.symm
    rw [ChargeLanding.splitOdds,eq]
    exact congrArg₂ Nat.add a.2.1 o
  refine ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,e,w,v,z,ZL,N,W,sub,big,C,M,b,bh,V,VW,VB,F,lo,?_⟩
  apply ForestTriSimultaneous.rich _ ![0,0,z,z] h VB (fi.mono VA) bounds (show height n/5≤l+m by omega)
  intro a w W
  fin_cases a
  · exact (arms w (VA W)).1
  · exact (arms w (VA W)).2
  · have r := (arms _ (M w (VW W)).1).1
    exact ⟨r.1.trans (M w (VW W)).2.1,r.2⟩
  · have r := (arms _ (M w (VW W)).1).2
    exact ⟨r.1.trans (M w (VW W)).2.1,r.2⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Family n :=
  (ForestTriTreeJoint.forced bad).mono fun _ h => ⟨h.1,family h.1 h.2⟩
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriJointResult.family, #[`ForestTriSimultaneous.rich]),
      (`ForestTriJointResult.forced, #[`ForestTriTreeJoint.forced,`ForestTriJointResult.family])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriJointResult
