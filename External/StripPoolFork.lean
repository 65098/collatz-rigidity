-- Lean 4.30.0-rc2. Preserve the complete two-point fork, including all nonpivot rows.
import StripPoolRect
import ForestDoubleFork
import GuardLinkCluster
namespace StripPoolFork
open GuardDualSlope GuardLinkScale GuardDualTable GuardLinkRect ForestGateFamily StripTriGraph GuardLinkFan
open StripRichColumns StripFuzzyExtra StripRichFamily ForestRichBudget Finset Classical GateTest Filter
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Col n} {L R U : Finset ℕ}
def Safe (U : Finset ℕ) (P : Port n) := StripPoolClosed.Closed U P.S P.D
theorem family (a : 2^128≤n) (w : StripPoolRect.Box U F j r k L R) :
    ∃ P : ℕ × ℕ → Entry n, (∀ e∈L ×ˢ R, valid F j r k L R e (P e)) ∧
      (∀ e∈L ×ˢ R, Safe U (port (P e))) ∧
      Set.InjOn (fun e => ((P e).S,(P e).D)) (L ×ˢ R : Finset _) ∧
      ∀ e∈L ×ˢ R,∀ f∈L ×ˢ R,∀ b,Compare (P e) (P f) b := by
  letI : Nonempty (Entry n) := ⟨⟨∅,fun _ => F,0,j,r,k⟩⟩
  have pick (e) (u : e∈L ×ˢ R) : ∃ P,valid F j r k L R e P ∧ Safe U (port P) := by
    obtain ⟨p,q⟩ := mem_product.mp u
    obtain ⟨S,D,g,i,t,J,M,K,l,m,h,c,x,y,z⟩ := StripPoolRect.sameCells w p q
    exact ⟨⟨S,D,i,J,M,K⟩,⟨g.1.1,t,l,m,h,c,Prod.ext x y,StripPoolRect.legacy z⟩,g⟩
  choose! P h safe using pick
  have ge : 5000≤n := by omega
  have ins (e) (u : e∈L ×ˢ R) :
      ForestTriUnique.Inside (P e).S (P e).D (F.h j) (F.h r) (F.h k) (code F j r k) e := by
    obtain ⟨_,p,l,m,b,c,d,_⟩ := h e u
    exact ⟨_,p,_,_,_,l,m,b,c,d⟩
  refine ⟨P,h,safe,?_,?_⟩
  · intro e u f v z
    obtain ⟨p,q⟩ := Prod.mk.inj z
    have b := ins e u
    rw [p,q] at b
    exact StripRectThrough.unique ge (h f v).1.1.1.1.1.1.1 b (ins f v)
  intro e u f v b
  obtain ⟨g,p,_,m,_,c,_⟩ := h e u
  obtain ⟨g0,p0,_,m0,_,c0,_⟩ := h f v
  have t := middle ge (data g.1.1 p) (data g0.1.1 p0) (m.trans m0.symm) (c.trans c0.symm)
  have z : out ((P e).D (P e).i) (P e).mid b=out ((P f).D (P f).i) (P f).mid b := by
    cases b;exact t.1;exact t.2
  exact extraPair a g g0 p p0 z (exclude (P e)) (exclude (P f)) (spare a _ _ _) (spare a _ _ _)


def Fan (U : Finset ℕ) (F : Data n) (j r k : Col n) (L R : Finset ℕ) (z : ℕ) (D : ℕ → Port n) :=
  Ok F ∧ F.h k<F.h r ∧ F.h r<F.h j ∧ n/2≤F.h r-F.h k ∧
  StripPoolRect.Box U F j r k L R ∧ z∈L ∧
  (∀ v∈R, Chosen F j r k L R z v (D v)) ∧
  (∀ v∈R, Safe U (D v)) ∧ ForestDoubleFork.Alternative F r k R D

def Ready (n : ℕ) := 2^128≤n ∧ ∀ U, ∃ F : Data n, ∃ j r k L R z D, Fan U F j r k L R z D
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) : ∃ᶠ n in atTop, Ready n := by
  apply ((StripPoolRect.allRows bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨all,a⟩
  refine ⟨a,?_⟩
  intro U
  obtain ⟨S,D,j,r,k,L,R,g,h⟩ := all U
  have e := g.1.1
  obtain ⟨i,u⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le e.1.1.1.1.1.1.1.1.2.2)
  obtain ⟨l,b,_,wide,w⟩ := h i u
  have d := data e.1.1 u
  obtain ⟨P,p,s,_,_⟩ := family a w
  let z := (D i).z j
  have x : z∈L i := w.1
  have c := fun v (t : v∈R i) => realCell (p (z,v) (mem_product.mpr ⟨x,t⟩))
  exact ⟨D i,j,r,k,L i,R i,z,fun v => port (P (z,v)),d,l,b,wide,w,x,c,
    fun v t => s (z,v) (mem_product.mpr ⟨x,t⟩),ForestDoubleFork.split a l b wide d (StripPoolRect.legacy w) c⟩

#print axioms family
#print axioms forced
end
end StripPoolFork
