import ForestRectSpan
import ForestRectSeparate
import ForestRectRoom
import ForestRectStep

namespace ForestRectResult
open ForestGateFamily ForestOddTight Clock24 CrossScale GateTest Filter FloorVisits Finset
open ForestRectEnergy ForestRectStrip ForestDeltaError

def Budget (n : ℕ) :=
  let r := height n/3
  let a := gate n
  ∃ i<2^r,∃ j<2^r,2^(r-44*height n/1000000)≤Nat.dist i j ∧
    2^(15*height n/100)≤Nat.dist (run i r) (run j r) ∧
    ∃ k≤r,r≤2*k+height n/25 ∧ odds i r=k ∧ odds j r=k ∧
    ∃ t≥53*height n/100,a+7*height n/100≤t ∧ r+t≤5*height n ∧ ∃ p≤t,
    ∃ e<2^(90*height n/1000000),100*height n<e ∧ ∃ z:ℕ,e≤16*z ∧
      let h := (3:ℤ)^p*((run i r:ℤ)-run j r)
      let c := (2:ℤ)^t*z-3^(p+k)*(e:ℤ)
      let V := boxes (allowed t p) h c
      h≠0 ∧ c≠0 ∧ c≠h ∧ c≠ -h ∧
      V.card+2≤(t-1).choose p ∧
      3*((3:ℤ)^p-2^p+|h|+|c|+(V.card:ℤ)-1)≤(2:ℤ)^t*p ∧
      ∃ W:Finset ℕ,2^(a-181*height n/1000000)<W.card ∧ W.card≤V.card ∧
        ∀ q∈W,q+e<2^a ∧ err (run i r+3^k*q) t p∈V

theorem budget {n : ℕ} (h:2^128≤n) (g:ForestDeltaResult.Family n) : Budget n := by
  obtain ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,e,w,v,z,ZL,_,W,sub,big,_,M⟩ := g
  let r := height n/3
  let x := run i r
  let y := run j r
  let t := s+d
  let p := l+m
  let X := fun q => x+3^k*q
  let Y := fun q => y+3^k*q
  let u := (3:ℤ)^p*((x:ℤ)-y)
  let c := (2:ℤ)^t*z-3^(p+k)*(e:ℤ)
  let V := boxes (allowed t p) u c
  have pos : 0<t := by unfold t;omega
  have base (q) (U:q∈A) : err (X q) t p∈pairs (allowed t p) u ∧ p≤t := by
    obtain ⟨_,a,_,o,_,b,f⟩ := R q U
    have ox : odds (X q) t=p := (ChargeLanding.splitOdds (X q) s d).trans (congrArg₂ Nat.add a.1 o)
    have oy : odds (Y q) t=p := by
      rw [show t=s+d from rfl,ChargeLanding.splitOdds]
      have eq : run (Y q) s=run (X q) s := a.2.2.1.symm
      rw [eq]
      exact congrArg₂ Nat.add a.2.1 o
    have eq : run (X q) t=run (Y q) t := b.1.trans f.1.symm
    have off : err (Y q) t p=err (X q) t p+u := ForestRectInj.offset (p:=p) eq
    refine ⟨mem_filter.mpr ⟨strip pos b ox,?_⟩,ox.symm.trans_le (ForestGateFiber.oddCount ..)⟩
    rw [←off]
    exact strip pos f oy
  have hit (q) (U:q∈W) : err (X q) t p∈V := by
    have a : err (X (q+e)) t p=err (X q) t p+c := by
      have g : err (X (q+e)) t p-err (X q) t p=c := (M q U).2.2.1
      omega
    apply mem_filter.mpr
    exact ⟨(base q (sub U)).1, a ▸ (base _ (M q U).1).1⟩
  obtain ⟨q,Q⟩ := card_pos.mp ((Nat.two_pow_pos _).trans big)
  have N : V.Nonempty := ⟨_,hit q Q⟩
  have ne : run i r≠run j r := by
    intro eq
    change 2^(15*height n/100)≤Nat.dist (run i r) (run j r) at E
    rw [eq,Nat.dist_self] at E
    exact (Nat.two_pow_pos _).not_ge E
  have late : 53*height n/100≤t := S.trans (Nat.le_add_right ..)
  have huge := (StripPoolRates.room h).1
  obtain ⟨a,b,f,g⟩ := ForestRectSeparate.separate (p:=p) (z:=z)
    (ForestDeltaSlope.prefix I Oi) (ForestDeltaSlope.prefix J Oj) ne (by omega : 2≤e)
    (ForestRectRoom.room h K late w)
  have room : gate n≤t := by unfold t;omega
  have bound : W.card≤V.card := card_le_card_of_injOn (fun q=>err (X q) t p) hit
    (ForestRectInj.inj room (fun q Q => (R q (sub Q)).1))
  exact ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,t,late,G.trans (Nat.le_add_right ..),by unfold t;omega,
    p,(base q (sub Q)).2,e,w,v,z,ZL,a,b,f,g,
    (ForestRectEnergy.gap a b N).trans (ForestRectStrip.size t p),
    ForestRectSpan.span t p u c N,W,big,bound,fun q Q => ⟨(R _ (M q Q).1).1,hit q Q⟩⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Budget n :=
  (ForestDeltaResult.forced bad).mono fun _ h => ⟨h.1,budget h.1 h.2⟩
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRectResult.budget, #[`ForestRectInj.inj,`ForestRectInj.offset,`ForestRectSeparate.separate,`ForestRectRoom.room,`ForestRectStrip.strip,`ForestRectEnergy.gap,`ForestRectSpan.span]),
      (`ForestRectResult.forced, #[`ForestDeltaResult.forced,`ForestRectResult.budget])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRectResult
