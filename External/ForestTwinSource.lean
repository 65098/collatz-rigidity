import ForestSlotPack
import ForestTwinGrid

-- Adapted from ForestSlotResult to retain both the quotient and the waiting interval.

namespace ForestTwinSource
open ForestGateFamily Clock24 CrossScale Finset Filter ForestOddTight GateTest

def Family (n : ℕ) :=
  let r := height n/3
  ∃ i<2^r,∃ j<2^r,2^(r-44*height n/1000000)≤Nat.dist i j ∧
    2^(15*height n/100)≤Nat.dist (run i r) (run j r) ∧
    ∃ Q:ℕ→ℕ,∃ u≤5*height n,∃ p k,r≤2*k+height n/25 ∧ ∃ S:Finset ℕ,
      (∀ b∈S,∀ l∈({i,j}:Finset ℕ),let v:=l+2^r*Q b
        FloorVisits.Landing (2^gate n) v b u ∧ odds v u=p ∧ odds v r=k) ∧
      (∀ b∈S,Q b<2^gate n) ∧
      (∀ b∈S,∀ v≤r+45*height n/100,run (i+2^r*Q b) v≠run (j+2^r*Q b) v) ∧
      ForestSlotPack.Pack n u S (fun b => i+2^r*Q b) (fun b => j+2^r*Q b)

theorem family {n : ℕ} (h:2^128≤n) (g:ForestTwinGrid.Grid n) : Family n := by
  obtain ⟨A,B,t,T,q,z,u,U,_,p,Q,k,K,L,_,W⟩ := g
  obtain ⟨x,X⟩ := card_pos.mp ((Nat.two_pow_pos _).trans B)
  let r := height n/3
  let i := x%2^r
  obtain ⟨_,j,J,_,D,E,V,_,R,_,⟨S,s,big,hi,M⟩,_⟩ := W x X
  have land (b) (I:b∈S) (l) (H:l∈({i,j}:Finset ℕ)) :
      FloorVisits.Landing (2^gate n) (l+2^r*Q b) b u ∧
      odds (l+2^r*Q b) u=p ∧ odds (l+2^r*Q b) r=k := by
    obtain ⟨a,e⟩ := R b (s I) l H
    obtain ⟨_,_,f,o,_,d⟩ := L _ a
    rw [e] at f
    exact ⟨f,o,d⟩
  refine ⟨i,Nat.mod_lt _ (Nat.two_pow_pos _),j,J,D,E,Q,u,U.trans T,p,k,K,S,land,hi,
    fun b I => (M b I).2.2.2,?_⟩
  apply ForestSlotPack.pack h (U.trans T) big _ _ (fun b I => (land b I i (by simp)).1)
  · intro b I
    obtain ⟨v,w,_,e,f,_⟩ := (M b I).2.2.1
    exact ⟨v,w,e,f⟩
  intro b I v w e
  refine ⟨?_,(M b I).2.1 v w e⟩
  have lt := lt_of_not_ge fun l => (M b I).2.2.2 v l e
  have a := (scale h).1
  have c : 8≤IslandPortRatioFutureScale.E n := by unfold IslandPortRatioFutureScale.E;omega
  omega

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Family n :=
  (ForestTwinGrid.forced bad).mono fun _ h => ⟨h.1,family h.1 h.2⟩
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTwinSource.family, #[`ForestSlotPack.pack]),
      (`ForestTwinSource.forced, #[`ForestTwinGrid.forced,`ForestTwinSource.family])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTwinSource
