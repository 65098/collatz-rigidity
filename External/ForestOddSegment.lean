import ForestOddResult

namespace ForestOddSegment
open Classical ForestGateFamily GuardDualTable Finset FloorVisits Clock24
open IslandPortRatioRelayDrop IslandPortRatioRelayMatch
variable {n b c i : ℕ} {D : ℕ → Data n} {U : Finset ℕ}

def Piece (n b c x z : ℕ) :=
  ∃ y t, x<y ∧ x%2^(c-(b+300*height n/1000000))=y%2^(c-(b+300*height n/1000000)) ∧
    Landing (2^b) x z t ∧ Landing (2^b) y z t ∧ odds x t=odds y t ∧
    ForestOddResult.Lag b c (b+300*height n/1000000) (c-(b+300*height n/1000000)) x y t

theorem piece (h : 2^128≤n) (rows : ForestOddResult.RankedRows D U) (I : i∈U)
    (l : stop n≤b) (gap : b+300*height n/1000000≤c)
    (v : c≤IslandPortRatioRelayTop.top n) (j : Fin (n+1)) (d : Bool) :
    ∃ x∈U,Piece n b c (mark c (D x) j d) (mark b (D i) j d) := by
  obtain ⟨A,w,B,_,_,_,_,_,V,u,R,H⟩ := rows i I b c l (by omega) v
  have size := (StripPoolRates.room h).1
  have many : 1<2^(c-(b+35*height n/1000000)) := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨x,X⟩ := card_pos.mp (show 0<V.card by omega)
  obtain ⟨t,_,q,L,P⟩ := H j d
  obtain ⟨k,_,_,y,Y,p,_,ne,g⟩ := P x X _ le_rfl gap _ le_rfl
  have xx := L x (u X)
  have yy := L y Y
  have lag := g t le_rfl (xx.1.1.trans yy.1.1.symm)
  have diff : mark c (D x) j d ≠ mark c (D y) j d :=
    fun e => ne (congrArg (fun z => z%3^(k+1)) e)
  rcases lt_or_gt_of_ne diff with a|a
  · rw [min_eq_left a.le,max_eq_right a.le] at lag
    exact ⟨x,(mem_filter.mp (w (u X))).1,_,t,a,p,xx.1,yy.1,xx.2.trans yy.2.symm,lag⟩
  rw [min_eq_right a.le,max_eq_left a.le] at lag
  exact ⟨y,(mem_filter.mp (w Y)).1,_,t,a,p.symm,yy.1,xx.1,yy.2.trans xx.2.symm,lag⟩

open Lean in
run_cmd do
  let n := `ForestOddSegment.piece
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddResult.RankedRows,`Finset.card_pos,`Finset.mem_filter] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddSegment
