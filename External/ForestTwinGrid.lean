import ForestRangePrefix
import ForestBandFirst
import ForestBandLate
import ForestBandSelect
import ForestWaitPair
import ForestWaitChoose
import ForestBandWide
import ForestPhaseGap
import ForestPhaseCommon
import ForestPhaseOverlap
import ForestPhaseRow

-- Adapted from ForestBandResult to retain the quotient bound in the selected set.
namespace ForestTwinGrid
open ForestGateFamily FloorVisits Clock24 CrossScale Finset Filter GateTest
open ForestOddTight ForestPhaseCommon ForestPhaseBox IslandPortRatioRelayDrop

def Grid (n : ℕ) :=
  let r := height n/3
  let a := gate n
  ∃ A : Finset ℕ,2^(r+a-41*height n/1000000)<A.card ∧
    ∃ t≤5*height n,∃ q z,∃ u≤t,r≤u ∧ ∃ p,∃ Q : ℕ → ℕ,∃ k,r≤2*k+height n/25 ∧
      (∀ x∈A,Landing (2^(stop n)) x z t ∧ odds x t=q ∧
        Landing (2^a) x (run x u) u ∧ odds x u=p ∧ x/2^r=Q (run x u) ∧ odds x r=k) ∧
      (∀ x∈A,∀ y∈A,∀ v∈A,∀ w∈A,x%2^r=y%2^r → v%2^r=w%2^r →
        run x u=run v u → run y u=run w u →
        error Q r u p x+error Q r u p w=error Q r u p y+error Q r u p v) ∧
      ∀ x∈A,let i := x%2^r
        let m := p-odds x r
        ((A.filter fun y=>y%2^r=i).image fun y=>run y u%3^p).card ≤
          2^(u-r)*m/3+1-(3^m-2^m) ∧
        ∃ j<2^r,j≠i ∧ 2^(r-44*height n/1000000)≤Nat.dist i j ∧ 2^(15*height n/100)≤Nat.dist (run i r) (run j r) ∧ ∃ V:Finset ℕ,2^(a-86*height n/1000000)<V.card ∧
          (∀ b∈V,∀ l∈({i,j}:Finset ℕ),l+2^r*Q b∈A ∧ run (l+2^r*Q b) u=b) ∧
          (∀ b∈V,Nat.dist (run (i+2^r*Q b) r) (run (j+2^r*Q b) r)=Nat.dist (run i r) (run j r) ∧
            3*(3^(p-k)*Nat.dist (run i r) (run j r)+(3^(p-k)-2^(p-k)))≤2^(u-r)*(p-k)) ∧
          (∃ S⊆V,2^(a-88*height n/1000000)<S.card ∧ (∀ b∈S,Q b<2^a) ∧ ∀ b∈S,
            r+45*height n/100<u ∧ (∀ t≤u,run (i+2^r*Q b) t=run (j+2^r*Q b) t → u≤t+height n/50) ∧
            (∃ t<u, u≤t+height n/50 ∧ run (i+2^r*Q b) t=run (j+2^r*Q b) t ∧
              (∀ d<t,run (i+2^r*Q b) d≠run (j+2^r*Q b) d) ∧
              3*2^a<2*run (i+2^r*Q b) t) ∧ ∀ t≤r+45*height n/100,
              run (i+2^r*Q b) t≠run (j+2^r*Q b) t) ∧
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
  obtain ⟨A,D,M,Q,k,G⟩ := ForestPhaseUniform.uniform h (U.trans T) rle land (fun x X => (L x X).1) B
  unfold Grid
  intro r a
  have R (x) (X:x∈A) := land x (D X)
  have E (x) (X:x∈A) := (edge rle (R x X).1 (R x X).2 (G x X).1).1
  obtain ⟨w,V⟩ := card_pos.mp ((Nat.two_pow_pos _).trans M)
  have lower := ForestRangePrefix.column h (P.mono D) (fun y Y => (G y Y).2.1) w V (G w V).2.2.2
  refine ⟨A,M,t,T,q,z,u,U,rle,p,Q,k,lower,?_,?_,?_⟩
  · exact fun x X => ⟨(L x (D X)).2.1,(L x (D X)).2.2.1,(R x X).1,(R x X).2,(G x X).1,(G x X).2.1⟩
  · exact fun x X y Y v V w W => rectangle (E x X) (E y Y) (E v V) (E w W)
  intro x X i m
  obtain ⟨j,b,ne,dist,far,V,v,F⟩ := ForestBandWide.wide h (P.mono D) (fun y Y => (G y Y).2.2) (fun y Y => (G y Y).2.1) ⟨x,X⟩ x X
  have N : ({i,j}:Finset ℕ).Nonempty := ⟨i,by simp⟩
  have realize (w) (I:w∈V) (l) (J:l∈({i,j}:Finset ℕ)) :
      l+2^r*Q w∈A ∧ run (l+2^r*Q w) u=w := by
    obtain ⟨y,Y,g,e⟩ := F w I l J
    have eq : l+2^r*Q w=y := by
      rw [←e,←(G y Y).1,←g,Nat.mod_add_div]
    rw [eq]
    exact ⟨Y,e⟩
  refine ⟨ForestPhaseRow.row rle (fun y Y => R y (mem_filter.mp Y).1)
    (fun y Y => (mem_filter.mp Y).2),j,b,ne,dist,far,V,v,realize,?_,?_,N,?_⟩
  · intro w I
    obtain ⟨iA,iE⟩ := realize w I i (by simp)
    obtain ⟨jA,jE⟩ := realize w I j (by simp)
    exact ForestPhaseGap.gap rle (show i<2^r from Nat.mod_lt _ (Nat.two_pow_pos _)) b
      (by have hi := (R _ iA).1; rw [iE] at hi; exact hi)
      (by have hj := (R _ jA).1; rw [jE] at hj; exact hj)
      (R _ iA).2 (R _ jA).2 (G _ iA).2.1 (G _ jA).2.1
  · have inj : Set.InjOn Q V := by
      intro w I y Y eq
      have e := (realize w I i (by simp)).2
      rw [eq] at e
      exact e.symm.trans (realize y Y i (by simp)).2
    have hi (w) (I:w∈V) : Q w<2^gate n := by
      have big := (L _ (D (realize w I i (by simp)).1)).1
      apply Nat.lt_of_mul_lt_mul_left (a:=2^r)
      rw [←pow_add]
      have lt : IslandPortRatioRelayTop.top n<r+gate n := by
        have := (StripPoolRates.room h).1
        unfold r gate
        omega
      exact (Nat.le_add_left _ i).trans_lt (big.trans_lt (Nat.pow_lt_pow_right (by decide) lt))
    obtain ⟨S,s,sz,g⟩ := ForestWaitChoose.select h v inj hi (run i r) (run j r) k
    obtain ⟨C,c,cz,safe⟩ := ForestBandSelect.select h (U.trans T) sz
      (fun w => i+2^r*Q w) (fun w => j+2^r*Q w)
      (fun w I => (realize w (s I) i (by simp)).2)
      (fun w I => (realize w (s I) j (by simp)).2)
    refine ⟨C,fun _ I => s (c I),cz,fun w I => hi w (s (c I)),?_⟩
    intro w I
    obtain ⟨iA,iE⟩ := realize w (s (c I)) i (by simp)
    obtain ⟨jA,jE⟩ := realize w (s (c I)) j (by simp)
    have wait := ForestWaitPair.pair h rle (G _ iA).2.1 (G _ jA).2.1 (R _ iA).2 (R _ jA).2
      (iE.trans jE.symm) far (g w (c I)).1 (g w (c I)).2
    have sep : 2^(height n/3-44*height n/1000000)≤Nat.dist (i+2^r*Q w) (j+2^r*Q w) := by
      rw [Nat.dist_add_add_right]
      exact dist
    have late := ForestBandLate.late h (L _ (D iA)).1 (L _ (D jA)).1 (U.trans T)
      ((R _ iA).2.trans (R _ jA).2.symm) (R _ iA).1.2.2 (R _ jA).1.2.2 sep (safe w I)
    exact ⟨wait.1,late,ForestBandFirst.first h (R _ iA).1 (R _ jA).1 (iE.trans jE.symm)
      (wait.2 0 (Nat.zero_le _)) late,wait.2⟩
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
      (`ForestTwinGrid.grid, #[`ForestRangePrefix.column,`ForestBandFirst.first,`ForestBandLate.late,`ForestBandSelect.select,`ForestPhaseUniform.uniform,`ForestPhaseBox.edge,`ForestPhaseBox.rectangle,
        `ForestWaitPair.pair,`ForestWaitChoose.select,`ForestPhaseGap.gap,`ForestPhaseRow.row,`ForestBandWide.wide,`ForestPhaseCommon.common,`ForestPairLift.lift]),
      (`ForestTwinGrid.forced, #[`ForestPairResult.forced,`ForestTwinGrid.grid])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTwinGrid
