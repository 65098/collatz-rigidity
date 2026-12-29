import ForestCohortScale
import ForestRichBudget
namespace ForestDoubleFork
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost GuardLinkCohort
open ForestCommonFan GuardLinkRestart IslandPortRatioTicks Finset Classical
open StripRichFamily ForestRichBudget GateTest Filter
noncomputable section

def Alternative {n : ℕ} (F : Data n) (r k : Fin (n+1)) (R : Finset ℕ) (D : ℕ → Port n) :=
  let t := n/16
  2^t*(N n-1)<(used R D).card ∨
  ∃ E⊆used R D, E.card=2 ∧ ∃ V⊆hard F r k D R t,
    R.card≤V.card*2^(1+2*(t+1)) ∧
    (ticks D V (F.h k) (F.h r)).card≤n/4+(1+2*(t+1)) ∧
    ∃ W⊆V, 2^t<W.card ∧ ∃ i : ℕ → ℕ → ℕ, ∀ y∈E,
      (∀ v∈V, i y v∈(D v).S ∧ i y v≠(D v).i ∧ low (D v) (i y v)=y) ∧
      (∀ v∈V,∀ o∈V, GuardLinkFiber.seen (D v) (i y v)=GuardLinkFiber.seen (D o) (i y o)) ∧
      ∀ c≤1, Sync (depth n (F.h k)) c D (i y) W

theorem split {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
    {D : ℕ → Port n} (a : 2^128≤n) (l : F.h k<F.h r) (b : F.h r<F.h j)
    (wide : n/2≤F.h r-F.h k) (d : Ok F) (w : StripRichRect.Box F j r k L R)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) : Alternative F r k R D := by
  have p := ForestCohortScale.large a
  apply or_iff_not_imp_left.mpr
  intro small
  exact ForestJointCohort.joint a l b d w h (by omega) (le_of_not_gt small) (by decide)
    (by omega) ((ForestCohortScale.room a).trans_le
      ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : n/4≤F.h r-F.h k-n/4)).trans w.2.2.2.1))

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n) (j r k : Fin (n+1)),
      StripRichClosed.Closed S D ∧ ∀ i∈S, ∃ L R, StripRichRect.Box (D i) j r k L R ∧
      ∃ P : ℕ × ℕ → Entry n, (∀ e∈L ×ˢ R, valid (D i) j r k L R e (P e)) ∧
      Set.InjOn (fun e => ((P e).S,(P e).D)) (L ×ˢ R : Finset _) ∧
      (∀ e∈L ×ˢ R,∀ f∈L ×ˢ R,∀ b,Compare (P e) (P f) b) ∧
      ∀ z∈L, Alternative (D i) r k R (fun v => port (P (z,v))) := by
  apply ((StripRichRect.allRows bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,j,r,k,L,R,g,h⟩,a⟩
  refine ⟨S,D,j,r,k,g,?_⟩
  intro i u
  obtain ⟨l,b,_,wide,w⟩ := h i u
  obtain ⟨P,p,s,c⟩ := StripRichFamily.family a w
  exact ⟨L i,R i,w,P,p,s,c,fun z x => split a l b wide (StripFuzzyExtra.data g.1.1 u) w
    (fun v t => realCell (p (z,v) (mem_product.mpr ⟨x,t⟩)))⟩
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestDoubleFork.split, #[`ForestCohortScale.large, `ForestCohortScale.room,
        `ForestJointCohort.joint]),
      (`ForestDoubleFork.forced, #[`ForestDoubleFork.split, `StripRichRect.allRows,
        `StripRichFamily.family, `StripFuzzyExtra.data, `ForestRichBudget.realCell])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDoubleFork
