import ForestFanAverage
import IslandPortRatioVolume
import StripRichFamily

namespace ForestRichBudget
open GuardDualTable GuardLinkFan GuardLinkCost StripRichFamily IslandPortRatioSavings
open ForestFanAverage Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}

def port (E : Entry n) : Port n := ⟨E.S,E.D,E.i,E.top,E.mid,E.bot⟩

theorem realCell {z v : ℕ} {E : Entry n} (t : valid F j r k L R (z,v) E) :
    Chosen F j r k L R z v (port E) := by
  obtain ⟨g,u,a,b,c,p,e,w⟩ := t
  obtain ⟨x,y⟩ := Prod.mk.inj e
  have h := StripLooseRect.legacy (StripFuzzyRect.legacy (StripRichRect.legacy w))
  exact ⟨g.1.1.1.1.1.1,u,⟨StripFuzzyExtra.data g.1.1 u,a,b,c,p,h.1,h.2.1⟩,x,y,h⟩

theorem family (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (w : StripRichRect.Box F j r k L R) :
    ∃ P : ℕ × ℕ → Entry n, (∀ e∈L ×ˢ R, valid F j r k L R e (P e)) ∧
      Set.InjOn (fun e => ((P e).S,(P e).D)) (L ×ˢ R : Finset _) ∧
      (∀ e∈L ×ˢ R,∀ f∈L ×ˢ R,∀ b,Compare (P e) (P f) b) ∧
      ∀ z∈L, ∀ V⊆R, let D := fun v => port (P (z,v))
      ∀ G, Stack D V (F.h k) (F.h r) G →
        ∃ b, b*2^G≤2^(F.h r-F.h k) ∧
          V.card^2*(N n-1) ≤ (used V D).card * ∑ v∈V, (2*weight F r k b (D v)-1) := by
  obtain ⟨P,h,i,t⟩ := StripRichFamily.family a w
  refine ⟨P,h,i,t,?_⟩
  intro z x V s D G g
  obtain ⟨_,b,p,q⟩ := budget g
  have f (v) (u : v∈V) : Chosen F j r k L R z v (D v) :=
    realCell (h (z,v) (mem_product.mpr ⟨x,s u⟩))
  exact ⟨b,p,ForestFanAverage.averageOn a l d f (fun W y j _ _ => q j W y)⟩
end
open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestRichBudget.realCell, #[`StripRichRect.legacy, `StripFuzzyRect.legacy, `StripLooseRect.legacy, `StripFuzzyExtra.data]),
      (`ForestRichBudget.family, #[`ForestRichBudget.realCell, `StripRichFamily.family,
        `IslandPortRatioSavings.budget, `ForestFanAverage.averageOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRichBudget
