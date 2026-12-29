import ForestTriTreeBlock
import ForestTriTreeFork

namespace ForestTriTreeJoint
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
            height n/5≤l ∧ ∃ j,0<j ∧ j+490≤height n/5 ∧
              ∃ U⊆V,2^(a-185*height n/1000000)<U.card ∧ ∀ q∈U,
                (∀ r<490,ForestTriTreeWeight.full (V.image f) (j+r) (f q)) ∧
                Fork V f X q j 0 (s+d) ∧ Fork V f Y q j 0 (s+d) ∧
                Fork V f (fun w=>X (w+e)) q j z (s+d) ∧
                Fork V f (fun w=>Y (w+e)) q j z (s+d)

theorem family {n : ℕ} (h:2^128≤n) (g:ForestTreeJoint.Family n) : Family n := by
  obtain ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,e,w,v,z,ZL,N,W,sub,big,C,M,b,bh,V,VW,VB,F⟩ := g
  let r := height n/3
  let X := fun q => run i r+3^k*q
  let Y := fun q => run j r+3^k*q
  let f := fun q => run (run (X q) s) d
  have VA : V⊆A := fun _ Q => sub (VW Q)
  have bounds (q) (Q:q∈V) : f q<2^gate n := by
    have p : f (q+e)≤2^gate n := (R _ (M q (VW Q)).1).2.2.1.2.1
    have y : f (q+e)=f q+z := (M q (VW Q)).2.1
    omega
  have lo := ForestTriLength.length (x:=run i r) (k:=k) (l:=l) h B S
    (fun q Q => ⟨(R q Q).1,(R q Q).2.1.1⟩)
  obtain ⟨a,ap,al,U,UV,UB,fulls⟩ := ForestTriBlock.block h VB (fi.mono VA) bounds
  have arms (q) (Q:q∈A) :
      (run (X q) (s+d)=f q ∧ odds (X q) (s+d)=l+m) ∧
      (run (Y q) (s+d)=f q ∧ odds (Y q) (s+d)=l+m) := by
    obtain ⟨_,a,_,o,_,x,y⟩ := R q Q
    refine ⟨⟨x.1,(ChargeLanding.splitOdds (X q) s d).trans (congrArg₂ Nat.add a.1 o)⟩,y.1,?_⟩
    have eq : run (Y q) s=run (X q) s := a.2.2.1.symm
    rw [ChargeLanding.splitOdds,eq]
    exact congrArg₂ Nat.add a.2.1 o
  refine ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,e,w,v,z,ZL,N,W,sub,big,C,M,b,bh,V,VW,VB,
    fun q Q => (F q Q).2.2,lo,a,ap,al,U,UV,UB,?_⟩
  intro q Q
  have size : a+490≤l+m := by omega
  refine ⟨fulls q Q,fork (UV Q) (fulls q Q) ?_ size,fork (UV Q) (fulls q Q) ?_ size,
    fork (UV Q) (fulls q Q) ?_ size,fork (UV Q) (fulls q Q) ?_ size⟩
  · exact fun w W => (arms w (VA W)).1
  · exact fun w W => (arms w (VA W)).2
  · intro w W
    have r := (arms _ (M w (VW W)).1).1
    exact ⟨r.1.trans (M w (VW W)).2.1,r.2⟩
  · intro w W
    have r := (arms _ (M w (VW W)).1).2
    exact ⟨r.1.trans (M w (VW W)).2.1,r.2⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Family n :=
  (ForestTreeJoint.forced bad).mono fun _ h => ⟨h.1,family h.1 h.2⟩
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriTreeJoint.family, #[`ForestTriLength.length,`ForestTriBlock.block,`ForestTriTreeFork.fork]),
      (`ForestTriTreeJoint.forced, #[`ForestTreeJoint.forced,`ForestTriTreeJoint.family])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriTreeJoint
