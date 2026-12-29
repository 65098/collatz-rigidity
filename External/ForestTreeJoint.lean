import ForestTreeCongr
import ForestTreeKeep
import ForestTreeCommon
import ForestTreeAffine

namespace ForestTreeJoint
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
            ∀ q∈V,loss W ((a+3)/4) q<2000*height n/1000000 ∧
              loss (W.image f) ((a+3)/4) (f q)<2000*height n/1000000 ∧
              ∀ u<28,let j := b+u
                full W j q ∧ full (W.image f) j (f q) ∧
                ∀ v:ℕ,v<16 → ∃ w∈W,g w%(16:ℤ)^(j+1)=g q%(16:ℤ)^j+(16:ℤ)^j*v

theorem family {n : ℕ} (h:2^128≤n) (g:ForestDeltaResult.Family n) : Family n := by
  obtain ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,e,w,v,z,ZL,N,W,sub,big,C,M⟩ := g
  let r := height n/3
  let X := fun q => run i r+3^k*q
  let f := fun q => run (run (X q) s) d
  have bounds (q) (Q:q∈W) : q<2^gate n ∧ f q<2^gate n := by
    have p : f (q+e)≤2^gate n := (R _ (M q Q).1).2.2.1.2.1
    have y : f (q+e)=f q+z := (M q Q).2.1
    exact ⟨(R _ (sub Q)).1,by omega⟩
  obtain ⟨U,u,b,a⟩ := ForestTreeKeep.keep h big (fi.mono sub) bounds
  obtain ⟨j0,J0,V,VU,VB,fulls⟩ := ForestTreeCommon.common h b a
  refine ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,e,w,v,z,ZL,N,W,sub,big,C,
    fun q Q => ⟨(M q Q).1,(M q Q).2.1,(M q Q).2.2.1,(M q Q).2.2.2.1⟩,
    j0,J0,V,fun _ Q => u (VU Q),VB,?_⟩
  intro q Q
  refine ⟨(a q (VU Q)).1,(a q (VU Q)).2,?_⟩
  intro y Y
  obtain ⟨a1,a2⟩ := fulls q Q y Y
  refine ⟨a1,a2,?_⟩
  apply ForestTreeAffine.affine (u (VU Q)) a1
  intro x _ y' _ i' j'
  exact ForestTreeCongr.digit (by omega)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Family n :=
  (ForestDeltaResult.forced bad).mono fun _ h => ⟨h.1,family h.1 h.2⟩
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeJoint.family, #[`ForestTreeKeep.keep,`ForestTreeCommon.common,`ForestTreeAffine.affine,`ForestTreeCongr.digit]),
      (`ForestTreeJoint.forced, #[`ForestDeltaResult.forced,`ForestTreeJoint.family])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTreeJoint
