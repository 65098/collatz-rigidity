import ForestTriJointResult
import ForestTriEarly

namespace ForestTriEarlyResult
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
            height n/5≤l ∧
            let arms : Fin 4 → ℕ → ℕ := ![X,Y,fun q=>X (q+e),fun q=>Y (q+e)]
            Rich n (s+d) V f arms ∧
            ∀ a q, q∈V → ∀ v∈V,∀ u,height n/50<u → ForestTriTwinHit.alt f q u v →
              ForestTriShared.change (arms a) q u (s+d) v →
              ∃ i<s,0<odds (arms a q) i ∧ odds (run (arms a q) i) (s+d-i)=u ∧
                ∃ b,i≤b ∧ b<s ∧ run (arms a v) b%2≠run (arms a q) b%2

theorem family {n : ℕ} (h:ForestTriJointResult.Family n) : Family n := by
  obtain ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,e,w,v,z,ZL,N,W,sub,big,C,M,b,bh,V,VW,VB,F,lo,YR⟩ := h
  let r := height n/3
  let X := fun q => run i r+3^k*q
  let Y := fun q => run j r+3^k*q
  let f := fun q => run (run (X q) s) d
  let arms : Fin 4 → ℕ → ℕ := ![X,Y,fun q=>X (q+e),fun q=>Y (q+e)]
  let shift : Fin 4 → ℕ := ![0,0,z,z]
  have base (q) (Q:q∈A) :
      (Landing (2^gate n) (run (X q) s) (f q) d ∧ odds (run (X q) s) d=m) ∧
      (Landing (2^gate n) (run (Y q) s) (f q) d ∧ odds (run (Y q) s) d=m) := by
    obtain ⟨_,a,g,o,_⟩ := R q Q
    rw [show run (Y q) s=run (X q) s from a.2.2.1.symm]
    exact ⟨⟨g,o⟩,g,o⟩
  have all (a:Fin 4) (q) (Q:q∈V) :
      Landing (2^gate n) (run (arms a q) s) (f q+shift a) d ∧ odds (run (arms a q) s) d=m := by
    have g := base _ (M q (VW Q)).1
    have eq : f (q+e)=f q+z := (M q (VW Q)).2.1
    rw [eq] at g
    fin_cases a
    · exact (base q (sub (VW Q))).1
    · exact (base q (sub (VW Q))).2
    · exact g.1
    · exact g.2
  refine ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,e,w,v,z,ZL,N,W,sub,big,C,M,b,bh,V,VW,VB,F,lo,YR,?_⟩
  intro a q Q y Y' u U alt ch
  obtain ⟨i,I,o,t,ne⟩ := ForestTriEarly.early H U ch alt
    (all a q Q).1 (all a y Y').1 (all a q Q).2 (all a y Y').2
  refine ⟨i,I,o,t,?_⟩
  by_contra! g
  apply ne
  apply ForestMixedPrefix.converse
  intro j J
  rw [←shifted,←shifted]
  exact g _ (by omega) (by omega)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Family n :=
  (ForestTriJointResult.forced bad).mono fun _ h => ⟨h.1,family h.2⟩
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriEarlyResult.family, #[`ForestTriEarly.early,`ForestMixedPrefix.converse]),
      (`ForestTriEarlyResult.forced, #[`ForestTriJointResult.forced,`ForestTriEarlyResult.family])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriEarlyResult
