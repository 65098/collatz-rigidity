import ForestRangePairs
import ForestRangeDisjoint

namespace ForestRangeResult
open ForestGateFamily Clock24 CrossScale GateTest ForestOddTight FloorVisits Filter Finset ForestTwinShift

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
      ∃ e<2^(90*height n/1000000),0<e ∧
        2^(a-180*height n/1000000)<(A.filter fun q=>q+e∈A).card ∧
        ∀ q∈A,q+e∈A → ∀ t≤s+d,∀ v∈({X q,Y q}:Finset ℕ),
          ∀ w∈({X (q+e),Y (q+e)}:Finset ℕ),run v t≠run w t

theorem family {n : ℕ} (h:2^128≤n) (g:ForestTwinResult.Family n) : Family n := by
  obtain ⟨i,I,j,J,D,E,Q,k,K,L,oi,oj,s,S,G,l,O,d,H,P,T,m,C,B,_,_,_,inj,R⟩ := g
  let r := height n/3
  let X := fun q => run i r+3^k*q
  let Y := fun q => run j r+3^k*q
  let Z := fun q => run (X q) s
  let f := fun q => run (Z q) d
  let A := C.image Q
  have eq (b) (V:b∈C) : f (Q b)=b := (R b V).2.2.1.1
  have fi : Set.InjOn f A := by
    intro v V w W a
    obtain ⟨b,U,rfl⟩ := mem_image.mp V
    obtain ⟨c,F,rfl⟩ := mem_image.mp W
    exact congrArg Q ((eq b U).symm.trans (a.trans (eq c F)))
  have ok (q) (V:q∈A) : q<2^gate n ∧ Meet (X q) (Y q) s l ∧
      Landing (2^gate n) (Z q) (f q) d ∧ odds (Z q) d=m ∧ Z q%3=2 ∧
      Landing (2^gate n) (X q) (f q) (s+d) ∧ Landing (2^gate n) (Y q) (f q) (s+d) := by
    obtain ⟨b,U,rfl⟩ := mem_image.mp V
    rw [eq b U]
    exact R b U
  have big : 2^(gate n-89*height n/1000000)<A.card := by
    rw [show A.card=C.card from card_image_of_injOn inj]
    exact B
  obtain ⟨e,w,v,many⟩ := ForestRangePairs.pairs h (fun q V => (ok q V).1) big
  refine ⟨i,I,j,J,D,E,k,K,L,oi,oj,s,S,G,l,O,d,H,P,T,m,A,big,fi,ok,e,w,v,many,?_⟩
  intro q U V
  exact ForestRangeDisjoint.disjoint (ok q U).2.1 (ok _ V).2.1 (fun a => (show q≠q+e by omega) (fi U V a))

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Family n :=
  (ForestTwinResult.forced bad).mono fun _ h => ⟨h.1,family h.1 h.2⟩
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRangeResult.family, #[`ForestRangePairs.pairs,`ForestRangeDisjoint.disjoint]),
      (`ForestRangeResult.forced, #[`ForestTwinResult.forced,`ForestRangeResult.family])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRangeResult
