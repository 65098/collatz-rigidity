import StripPoolClosed
import GuardLinkScale

namespace ForestPoolAvoid
open GuardDualTable GuardDualSlope StripNearTest StripFuzzySpan StripPreSpan
open ForestGateFamily CrossScale FloorVisits Finset Classical

theorem far {n : ℕ} {U S : Finset ℕ} {D : ℕ → Data n}
    (a : 2^128≤n) (g : StripPoolClosed.Closed U S D) (b : U.card≤StripPoolCharge.room n)
    {i} (u : i∈S) (j : Fin (n+1)) (c : Bool) :
    out (D i) j c∈shell n ∧ ∀ y∈U, y∈shell n → ¬Around y (out (D i) j c) (tol n) := by
  obtain ⟨p,q,l,r,_⟩ := (StripFuzzyExtra.data g.1.1.1.1 u).2 j
  have w := (StripPreSpan.size a p).1
  have m := p.1
  have v : height n < (D i).h j := by unfold height; omega
  have e := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp q).1)).2.1
  have lo := (Nat.pow_lt_pow_right (by decide : 1<2) v).trans_le e
  have arm {s z t : ℕ} (f : s≤1) (h : Landing (2^height n) (X (D i) j+s) z t) :
      z∈shell n ∧ ∀ y∈U, y∈shell n → ¬Around y z (tol n) := by
    have ht : 0<t := by
      by_contra! t0
      have h0 := h.1.trans_le h.2.1
      rw [Nat.eq_zero_of_le_zero t0, run] at h0
      omega
    have high := IslandPortGateDest.highSide h ht
    rw [show height n=height n-1+1 by omega,pow_succ] at high
    refine ⟨mem_Ioc.mpr ⟨by omega,h.2.1⟩,?_⟩
    intro y d k yv
    apply (g.1.2 i u j s f).2
    refine ⟨y,?_,t,0,h.2.2,?_⟩
    · rw [StripPoolSeries.list,if_pos b]
      exact mem_inter.mpr ⟨d,k⟩
    simpa only [h.1,pow_zero,Nat.div_one] using yv
  cases c
  · exact arm (s:=0) (by decide) l
  · exact arm (s:=1) (by decide) r

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPoolAvoid.far, #[`StripFuzzyExtra.data,`StripPreSpan.size,
        `StripGateDual.edgeOf,`IslandPortGateDest.highSide,`StripPoolSeries.list])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestPoolAvoid
