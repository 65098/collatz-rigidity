import ForestPhaseCommon
import ForestPhaseOverlap
import ForestPhaseRow

namespace ForestPhaseResult
open ForestGateFamily FloorVisits Clock24 CrossScale Finset Filter GateTest
open ForestOddTight ForestPhaseCommon ForestPhaseBox IslandPortRatioRelayDrop

def Grid (n : ℕ) :=
  let r := height n/3
  let a := gate n
  ∃ A : Finset ℕ,2^(r+a-40*height n/1000000)<8*A.card ∧
    ∃ t≤5*height n,∃ q z,∃ u≤t,r≤u ∧ ∃ p,∃ Q : ℕ → ℕ,
      (∀ x∈A,Landing (2^(stop n)) x z t ∧ odds x t=q ∧
        Landing (2^a) x (run x u) u ∧ odds x u=p ∧ x/2^r=Q (run x u)) ∧
      (∀ x∈A,∀ y∈A,∀ v∈A,∀ w∈A,x%2^r=y%2^r → v%2^r=w%2^r →
        run x u=run v u → run y u=run w u →
        error Q r u p x+error Q r u p w=error Q r u p y+error Q r u p v) ∧
      ∀ x∈A,let i := x%2^r
        let m := p-odds x r
        ((A.filter fun y=>y%2^r=i).image fun y=>run y u%3^p).card ≤
          2^(u-r)*m/3+1-(3^m-2^m) ∧
        ∃ j<2^r,j≠i ∧ ∃ V:Finset ℕ,2^(a-83*height n/1000000)<V.card ∧
          (∀ b∈V,∀ l∈({i,j}:Finset ℕ),l+2^r*Q b∈A ∧ run (l+2^r*Q b) u=b) ∧
          ∃ N:({i,j}:Finset ℕ).Nonempty,
            let J := ({i,j}:Finset ℕ)
            V.card≤(J.inf' N (high r u p)+1-J.sup' N (low r p))*(2^a/3^p+1)

theorem grid {n : ℕ} (h : 2^128≤n) (S : ForestPairResult.Split n) : Grid n := by
  obtain ⟨W,B,t,T,q,z,u,U,p,P,L,H⟩ := S
  have rle : height n/3≤u := by
    obtain ⟨x,X⟩ := card_pos.mp (show 0<W.card by
      have := (Nat.two_pow_pos _).trans B
      omega)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,d,l,_,e,_⟩ := H x X
    exact l.trans e.le
  have land (x) (X : x∈W) : Landing (2^gate n) x (run x u) u ∧ odds x u=p :=
    ⟨(L x X).2.2.2.1,(L x X).2.2.2.2.1⟩
  obtain ⟨A,D,M,Q,G⟩ := ForestPhaseCore.core h (U.trans T) rle land (fun x X => (L x X).1) B
  unfold Grid
  intro r a
  have R (x) (X:x∈A) := land x (D X)
  have E (x) (X:x∈A) := (edge rle (R x X).1 (R x X).2 (G x X).1).1
  refine ⟨A,by unfold r a; omega,t,T,q,z,u,U,rle,p,Q,?_,?_,?_⟩
  · exact fun x X => ⟨(L x (D X)).2.1,(L x (D X)).2.2.1,(R x X).1,(R x X).2,(G x X).1⟩
  · exact fun x X y Y v V w W => rectangle (E x X) (E y Y) (E v V) (E w W)
  intro x X i m
  obtain ⟨j,b,ne,V,v,F⟩ := ForestPhaseOverlap.overlap h (P.mono D) (fun y Y => (G y Y).2) x X
  have N : ({i,j}:Finset ℕ).Nonempty := ⟨i,by simp⟩
  refine ⟨ForestPhaseRow.row rle (fun y Y => R y (mem_filter.mp Y).1)
    (fun y Y => (mem_filter.mp Y).2),j,b,ne,V,v,?_,N,?_⟩
  · intro w I l J
    obtain ⟨y,Y,g,e⟩ := F w I l J
    have eq : l+2^r*Q w=y := by
      rw [←e,←(G y Y).1,←g,Nat.mod_add_div]
    rw [eq]
    exact ⟨Y,e⟩
  intro J
  have cap := common rle R (fun y Y => (G y Y).1) N F
  apply le_trans _ (Nat.mul_le_mul_right _ cap)
  apply ForestPairLift.lift
  intro w I
  obtain ⟨y,Y,_,e⟩ := F w I i (by exact mem_insert_self _ _)
  rw [←e]
  exact (R y Y).1.2.1

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Grid n :=
  (ForestPairResult.forced bad).mono fun _ h => ⟨h.1,grid h.1 h.2⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseResult.grid, #[`ForestPhaseCore.core,`ForestPhaseBox.edge,`ForestPhaseBox.rectangle,
        `ForestPhaseRow.row,`ForestPhaseOverlap.overlap,`ForestPhaseCommon.common,`ForestPairLift.lift]),
      (`ForestPhaseResult.forced, #[`ForestPairResult.forced,`ForestPhaseResult.grid])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseResult
