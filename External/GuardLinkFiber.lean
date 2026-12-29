-- Lean 4.30.0-rc2. The closed slice and all six post-landing trajectories factor through one low value.
import GuardLinkCost
namespace GuardLinkFiber
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal StripTriNetwork
open StripTriGraph StripTriStamp GuardLinkPivot StripRectThrough CrossScale Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v w : ℕ}
def record (P : Port n) (x : ℕ) :=
  (pattern P x,(P.D x).z P.c,low P x)
def seen (P : Port n) (x : ℕ) :=
  (record P x,slice (P.D x) P.a P.b P.c,cells (P.D x) P.a P.b P.c)
theorem same {P Q : Port n} (a : 5000≤n) (l : F.h k<F.h r) (b : F.h r<F.h j)
    (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q)
    {x y} (t : x∈P.S) (u : y∈Q.S) (e : low P x=low Q y) : seen P x=seen Q y := by
  have m := upstream a l g f t u e
  have p := propagate a b g f t u m
  obtain ⟨A,K,M,T,U⟩ := labels g t
  obtain ⟨B,J,N,V,W⟩ := labels f u
  have C := K.trans J.symm
  have E := M.trans N.symm
  have H := T.trans V.symm
  have I := U.trans W.symm
  have Z := (determine a A B C H ((recoverEq a A B C H).mp (.inr e))).1
  have R0 : record P x=record Q y := Prod.ext p (Prod.ext Z e)
  have G := g.1.1.1.1
  have D := f.1.1.1.1
  have j1 := (G.1.1.1.1.2.1 P.i g.2.1 x t P.a).1.symm.trans g.2.2.1.2.1
  have j2 := (D.1.1.1.1.2.1 Q.i f.2.1 y u Q.a).1.symm.trans f.2.2.1.2.1
  have tag0 : tag (P.D x) P.a=tag (Q.D y) Q.a :=
    (G.2.2.1 P.i g.2.1 x t P.a).symm.trans
    ((congrArg (fun q : Code => q.1.1) (g.2.2.1.2.2.2.2.1.trans f.2.2.1.2.2.2.2.1.symm)).trans
    (D.2.2.1 Q.i f.2.1 y u Q.a))
  have c : code (P.D x) P.a P.b P.c=code (Q.D y) Q.a Q.b Q.c :=
    Prod.ext (Prod.ext tag0 (Prod.ext I H)) ((recoverEq a A B E I).mp (.inl m))
  unfold seen slice cells
  rw [R0,c,C,E,j1,j2]
theorem noSplit {V : Finset ℕ} {D : ℕ → Port n} {i : ℕ → ℕ} {y : ℕ}
    (a : 5000≤n) (l : F.h k<F.h r) (b : F.h r<F.h j)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (u : ∀ v∈V, i v∈(D v).S ∧ low (D v) (i v)=y)
    {α : Type} (obs : ((ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ) × Finset (ℕ × ℕ) × Finset (ℕ × ℕ) → α) :
    (V.image fun v => obs (seen (D v) (i v))).card≤1 ∧
    (V.image fun v => shift (F.h r-F.h k) (D v) (i v)).card=V.card := by
  constructor
  · apply card_le_one.mpr
    intro x r p s
    obtain ⟨v,m,rfl⟩ := mem_image.mp r
    obtain ⟨w,q,rfl⟩ := mem_image.mp s
    exact congrArg obs (same a l b (h v m) (h w q) (u v m).1 (u w q).1
      ((u v m).2.trans (u w q).2.symm))
  apply card_image_of_injOn
  intro v m w q e
  have f := (u v m).2.trans (u w q).2.symm
  have p := upstream a l (h v m) (h w q) (u v m).1 (u w q).1 f
  exact (decode a l (h v m) (h w q) (u v m).1 (u w q).1 p e).mp f
#print axioms same
#print axioms noSplit
end
end GuardLinkFiber
