-- Lean 4.30.0-rc2. One choice of real tables works simultaneously for every pair of cells.
import StripRichColumns
namespace StripRichFamily
open GuardLinkScale GuardDualTable GuardDualSlope GuardLinkRect ForestGateFamily StripTriGraph
open StripRichClosed StripRichRect StripRichColumns StripFuzzyExtra Finset Classical GateTest Filter
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Col n} {L R : Finset ℕ}
structure Entry (n : ℕ) where
  S : Finset ℕ
  D : ℕ → Data n
  i : ℕ
  top : Col n
  mid : Col n
  bot : Col n

def exclude (P : Entry n) : Finset (Col n) := {P.top,P.mid,P.bot}
def valid (F : Data n) (j r k : Col n) (L R : Finset ℕ) (e : ℕ × ℕ) (P : Entry n) :=
  Closed P.S P.D ∧ P.i∈P.S ∧
    (P.D P.i).h P.top=F.h j ∧ (P.D P.i).h P.mid=F.h r ∧ (P.D P.i).h P.bot=F.h k ∧
    code (P.D P.i) P.top P.mid P.bot=code F j r k ∧
    ((P.D P.i).z P.top,(P.D P.i).v P.bot)=e ∧ Box (P.D P.i) P.top P.mid P.bot L R

def Compare (P Q : Entry n) (b : Bool) :=
  ∃ x∉exclude P, ∃ y∉exclude Q,
    (Offset ⟨P.mid,Q.mid,b⟩ x y 14 (P.D P.i) (Q.D Q.i) ∧
      Grid P.S P.D P.i P.mid Q.S Q.D Q.i Q.mid b x y) ∨
    (Offset ⟨Q.mid,P.mid,b⟩ y x 14 (Q.D Q.i) (P.D P.i) ∧
      Grid Q.S Q.D Q.i Q.mid P.S P.D P.i P.mid b y x)

theorem family (a : 2^128≤n) (w : Box F j r k L R) :
    ∃ P : ℕ × ℕ → Entry n, (∀ e∈L ×ˢ R, valid F j r k L R e (P e)) ∧
      Set.InjOn (fun e => ((P e).S,(P e).D)) (L ×ˢ R : Finset _) ∧
      ∀ e∈L ×ˢ R,∀ f∈L ×ˢ R,∀ b,Compare (P e) (P f) b := by
  letI : Nonempty (Entry n) := ⟨⟨∅,fun _ => F,0,j,r,k⟩⟩
  have pick (e) (u : e∈L ×ˢ R) : ∃ P,valid F j r k L R e P := by
    obtain ⟨p,q⟩ := mem_product.mp u
    obtain ⟨S,D,g,i,t,J,M,K,l,m,h,c,x,y,z⟩ := sameCells w p q
    exact ⟨⟨S,D,i,J,M,K⟩,g,t,l,m,h,c,Prod.ext x y,z⟩
  choose! P h using pick
  have ge : 5000≤n := by omega
  have ins (e) (u : e∈L ×ˢ R) :
      ForestTriUnique.Inside (P e).S (P e).D (F.h j) (F.h r) (F.h k) (code F j r k) e := by
    obtain ⟨_,p,l,m,b,c,d,_⟩ := h e u
    exact ⟨_,p,_,_,_,l,m,b,c,d⟩
  refine ⟨P,h,?_,?_⟩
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

theorem hasCounter {S : Finset ℕ} {D : ℕ → Data n} (g : Closed S D) :
    ∃ x,0<x ∧ ¬Converges x := by
  obtain ⟨i,u⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le g.1.1.1.1.1.1.1.1.2.2)
  obtain ⟨_,_,_,v,_,_,_,b⟩ := (data g.1.1 u).2 0
  refine ⟨X (D i) 0+1,Nat.succ_pos _,fun c => b ?_⟩
  rw [← v.1];exact (WordCover.reach _ _).mp c

theorem criterion : (∀ x,0<x → Converges x) ↔
    ∀ᶠ n in atTop, ∀ (S : Finset ℕ) (D : ℕ → Data n), ¬Closed S D := by
  constructor
  · intro yes
    exact Eventually.of_forall fun _ _ _ g => by
      obtain ⟨x,p,q⟩ := hasCounter g
      exact q (yes x p)
  intro h x p
  by_contra e
  obtain ⟨n,⟨S,D,g⟩,w⟩ := ((StripRichClosed.forced ⟨x,p,e⟩).and_eventually h).exists
  exact w S D g
#print axioms family
#print axioms criterion
end
end StripRichFamily
