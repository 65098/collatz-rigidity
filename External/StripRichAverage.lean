-- Lean 4.30.0-rc2. Use the same cells for the joint fan incidence bound and extra columns.
import StripRichFamily
import ForestFanAverage
namespace StripRichAverage
open GuardDualTable GuardLinkFan StripRichFamily ForestFanAverage GuardLinkCost
open StripFuzzyExtra Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
def port (P : Entry n) : Port n := ⟨P.S,P.D,P.i,P.top,P.mid,P.bot⟩

theorem convertCell {v} {P : Entry n} (u : z∈L) (t : v∈R)
    (p : valid F j r k L R (z,v) P) : Chosen F j r k L R z v (port P) := by
  obtain ⟨g,b,e,m,f,c,d,h⟩ := p
  obtain ⟨x,y⟩ := Prod.mk.inj d
  exact ⟨g.1.1.1.1.1.1,b,⟨data g.1.1 b,e,m,f,c,by dsimp [port];rwa [x],by dsimp [port];rwa [y]⟩,x,y,
    StripLooseRect.legacy (StripFuzzyRect.legacy (StripRichRect.legacy h))⟩

theorem joint (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (w : StripRichRect.Box F j r k L R) :
    ∃ P : ℕ × ℕ → Entry n,
      (∀ e∈L ×ˢ R,valid F j r k L R e (P e)) ∧
      Set.InjOn (fun e => ((P e).S,(P e).D)) (L ×ˢ R : Finset _) ∧
      (∀ e∈L ×ˢ R,∀ f∈L ×ˢ R,∀ b,Compare (P e) (P f) b) ∧
      ∀ z∈L,let D := fun v => port (P (z,v))
            (∀ v∈R,Chosen F j r k L R z v (D v)) ∧
            R.card^2*(N n-1) ≤ (used R D).card * ∑ v∈R,
              (2*weight F r k (IslandPortRatioLevels.fee n (F.h r) (F.h k)) (D v)-1) := by
  obtain ⟨P,b,t,q⟩ := family a w
  refine ⟨P,b,t,q,?_⟩
  intro z u D
  have h (v) (s : v∈R) : Chosen F j r k L R z v (D v) :=
    convertCell u s (b _ (mem_product.mpr ⟨u,s⟩))
  exact ⟨h,ForestFanAverage.last a l d h⟩
#print axioms convertCell
#print axioms joint
end
end StripRichAverage
