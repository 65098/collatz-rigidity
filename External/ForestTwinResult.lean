import ForestRangeClock
import ForestRangeRich
import ForestTwinSource
import ForestTwinCut
import ForestTwinNorm
import ForestTwinHits
import ForestTwinMass
import ForestPathImage

namespace ForestTwinResult
open ForestGateFamily Clock24 CrossScale Filter GateTest ForestOddTight FloorVisits Finset
open ForestTwinCells ForestTwinShift ForestTwinHits ForestPathImage

def Family (n : ℕ) :=
  let r := height n/3
  let a := gate n
  ∃ i<2^r,∃ j<2^r,2^(r-44*height n/1000000)≤Nat.dist i j ∧
    let x := run i r
    let y := run j r
    let D := Nat.dist x y
    2^(15*height n/100)≤D ∧
    ∃ Q:ℕ→ℕ,∃ k≤r,r≤2*k+height n/25 ∧ odds i r=k ∧ odds j r=k ∧ ∃ s≥53*height n/100,a+7*height n/100≤s ∧ ∃ l≤s,∃ d≤height n/50,0<d ∧
      r+s+d≤5*height n ∧ ∃ m,∃ C:Finset ℕ,2^(a-89*height n/1000000)<C.card ∧
      C.card≤(hits x y k s l a).card ∧
      (hits x y k s l a).card≤(cells 0 D s l).card ∧
      C.card≤(residues d m).card*((2^(a-1)-1)/3^(m+1)+1) ∧
      Set.InjOn Q C ∧ ∀ b∈C,Q b<2^a ∧
        Meet (x+3^k*Q b) (y+3^k*Q b) s l ∧
        let z := run (x+3^k*Q b) s
        Landing (2^a) z b d ∧ odds z d=m ∧ z%3=2 ∧
        Landing (2^a) (x+3^k*Q b) b (s+d) ∧ Landing (2^a) (y+3^k*Q b) b (s+d)

theorem family {n : ℕ} (h:2^128≤n) (g:ForestTwinSource.Family n) : Family n := by
  obtain ⟨i,I,j,J,D,E,Q,u,U,p,k,klo,S,L,H,G,C,c,B,t,T,W,m,_,M⟩ := g
  let r := height n/3
  let x := run i r
  let y := run j r
  let X := fun b => i+2^r*Q b
  let Y := fun b => j+2^r*Q b
  let Z := fun b => run (x+3^k*Q b) (t-r)
  have A (b) (P:b∈C) := L b (c P) i (by simp)
  have F (b) (P:b∈C) := L b (c P) j (by simp)
  obtain ⟨w,V⟩ := card_pos.mp ((Nat.two_pow_pos _).trans B)
  have lt : r+45*height n/100<t := lt_of_not_ge fun q => G w (c V) t q (M w V).1
  have cut (b) (P:b∈C) : Meet (x+3^k*Q b) (y+3^k*Q b) (t-r) (p-m-k) ∧ Z b=run (X b) t := by
    obtain ⟨o,f,e,v,z⟩ := ForestTwinCut.cut (show r≤t by omega) T
      (A b P).2.2 (F b P).2.2 (A b P).2.1 (F b P).2.1 (M b P).1 (M b P).2.1 (M b P).2.2.1
    exact ⟨⟨o,f,e,v⟩,z⟩
  have inj : Set.InjOn Q C := by
    intro b P v R e
    have e1 : run (i+2^r*Q b) u=b := (A b P).1.1
    rw [e] at e1
    exact e1.symm.trans (A v R).1.1
  have land (b) (P:b∈C) : Landing (2^gate n) (Z b) b (u-t) ∧ odds (Z b) (u-t)=m ∧ Z b%3=2 := by
    rw [(cut b P).2]
    refine ⟨⟨?_,(A b P).1.2.1,?_⟩,(M b P).2.2⟩
    · rw [←shifted,Nat.add_sub_of_le T.le]
      exact (A b P).1.1
    · intro v R
      rw [←shifted]
      exact (A b P).1.2.2 _ (by omega)
  have full {v b : ℕ} (A : Landing (2^gate n) (v+2^r*Q b) b u)
      (O : odds (v+2^r*Q b) r=k) :
      Landing (2^gate n) (run v r+3^k*Q b) b (t-r+(u-t)) := by
    have sh := DeepFork.shadow v (Q b) r
    rw [sh.1] at O
    rw [←O,←sh.2]
    refine ⟨?_,A.2.1,?_⟩
    · rw [←shifted,show r+(t-r+(u-t))=u by omega]
      exact A.1
    intro j J
    rw [←shifted]
    exact A.2.2 _ (by omega)
  have pos : 0<gate n := by
    have := (scale h).1
    have e : 8≤IslandPortRatioFutureScale.E n := by unfold IslandPortRatioFutureScale.E;omega
    unfold gate IslandPortRatioRelayTop.top
    omega
  obtain ⟨lo,hi⟩ := ForestTwinHits.bound inj (fun b P => H b (c P)) (fun b P => (cut b P).1)
  rw [ForestTwinNorm.norm x y] at hi
  have K : k≤r := (A w V).2.2 ▸ ForestGateFiber.oddCount (X w) r
  have O : p-m-k≤t-r := ((cut w V).1.1).symm.trans_le (ForestGateFiber.oddCount ..)
  obtain ⟨b,bC,bq,bo⟩ := ForestRangeRich.rich h B inj (fun b P => H b (c P)) x k
  have le : run (Z b) (u-t)≤2^gate n := (land b bC).1.1.trans_le (land b bC).1.2.1
  have late := ForestRangeClock.clock (x:=x) (s:=t-r) (d:=u-t) h klo bq (by omega) (by omega) bo le
  have gap : gate n+7*height n/100≤t-r := by
    have := (StripPoolRates.room h).1
    unfold gate IslandPortRatioRelayTop.top
    omega
  rw [Nat.sub_eq_zero_of_le (show gate n≤t-r by omega),pow_zero,mul_one] at hi
  exact ⟨i,I,j,J,D,E,Q,k,K,klo,
    (DeepFork.shadow i (Q w) r).1.symm.trans (A w V).2.2,
    (DeepFork.shadow j (Q w) r).1.symm.trans (F w V).2.2,t-r,late,gap,p-m-k,O,u-t,by omega,by omega,by omega,
    m,C,B,lo,hi,cap pos (Nat.sub_pos_of_lt T) Z land,inj,
    fun b P => ⟨H b (c P),(cut b P).1,(land b P).1,(land b P).2.1,(land b P).2.2,
      full (A b P).1 (A b P).2.2,full (F b P).1 (F b P).2.2⟩⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Family n :=
  (ForestTwinSource.forced bad).mono fun _ h => ⟨h.1,family h.1 h.2⟩
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTwinResult.family, #[`DeepFork.shadow,``shifted,`ForestRangeClock.clock,`ForestRangeRich.rich,`ForestTwinCut.cut,`ForestTwinHits.bound,`ForestTwinNorm.norm,`ForestPathImage.cap]),
      (`ForestTwinResult.forced, #[`ForestTwinSource.forced,`ForestTwinResult.family])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTwinResult
