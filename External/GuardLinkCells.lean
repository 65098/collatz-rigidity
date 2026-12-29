-- Lean 4.30.0-rc2. Different left choices separate full high projections of arbitrary lift tables.
import GuardLinkPivot
namespace GuardLinkCells
open GuardDualTable GuardLinkRect GuardLinkPivot ForestLateTable StripTriStamp StripTriGraph
open StripBucketJoint StripRectRows StripGateBridge StripRectThrough Finset Classical
noncomputable section
variable {n : ℕ} {S T : Finset ℕ} {D E : ℕ → Data n} {F : Data n}
variable {j r k : Fin (n+1)} {L R : Finset ℕ} {i o : ℕ}
variable {x y z X Y Z : Fin (n+1)}
theorem agree (a : 5000≤n) (g : Kept S D) (f : Kept T E) (u : i∈S) (w : o∈T)
    (h : F.h r<F.h j)
    (s : Witness F j r k L R (D i) x y z) (t : Witness F j r k L R (E o) X Y Z)
    {m p} (v : m∈S) (b : p∈T)
    (e : (D m).z x=(E p).z X ∨ (D m).v x=(E p).v X) :
    (D i).z x=(E o).z X ∧ (D i).v x=(E o).v X := by
  obtain ⟨A,J,M,_,c,_⟩ := s
  obtain ⟨B,H,N,_,d,_⟩ := t
  have tt := c.trans d.symm
  have eh := J.trans H.symm
  have em := M.trans N.symm
  have hh : tag (D i) x=tag (E o) X := congrArg (fun q : Code => q.1.1) tt
  have rr : hi (D i) y=hi (E o) Y := congrArg Prod.snd tt
  have l := g.1.1.1.1.2.1 i u m v x
  have q := f.1.1.1.1.2.1 o w p b X
  have e1 := ((g.2.2.1 i u m v x).symm.trans (hh.trans (f.2.2.1 o w p b X)))
  have e2 := (recoverEq a (ok (source g v)) (ok (source f b))
    (l.1.symm.trans (eh.trans q.1)) e1).mp e
  let d0 := F.h j-F.h r
  let P := 2^(precision n-d0)
  have h1 := (A.2 y).1.1
  have p1 : hi (D i) x/P=hi (D m) x/P :=
    constant a g u v x (d:=d0) (by unfold d0 GuardPackShape.base;omega)
  have p2 : hi (E o) X/P=hi (E p) X/P :=
    constant a f w b X (d:=d0) (by unfold d0 GuardPackShape.base;omega)
  have k0 : hi (D i) x%P=hi (E o) X%P := by
    unfold P d0
    rw [← J,← M,overlap a A (by omega : (D i).h y<(D i).h x),rr,eh,em,
        overlap a B (by omega : (E o).h Y<(E o).h X)]
  apply determine a A B eh hh
  have m0 := Nat.mod_add_div (hi (D i) x) P
  rw [k0,p1,e2,← p2,Nat.mod_add_div] at m0
  exact m0.symm
theorem disjoint (a : 5000≤n) (g : Kept S D) (f : Kept T E) (u : i∈S) (w : o∈T)
    (h : F.h r<F.h j)
    (s : Witness F j r k L R (D i) x y z) (t : Witness F j r k L R (E o) X Y Z)
    (e : (D i).z x ≠ (E o).z X) :
    Disjoint (S.image fun m => (D m).z x) (T.image fun p => (E p).z X) ∧
    Disjoint (S.image fun m => (D m).v x) (T.image fun p => (E p).v X) := by
  constructor <;> apply disjoint_left.mpr <;> intro b v c <;>
    obtain ⟨m,M,rfl⟩ := mem_image.mp v <;> obtain ⟨p,P,Q⟩ := mem_image.mp c
  · exact e (agree a g f u w h s t M P (.inl Q.symm)).1
  exact e (agree a g f u w h s t M P (.inr Q.symm)).1

theorem alternatives (a : 5000≤n) (g : Kept S D) (f : Kept T E) (u : i∈S) (w : o∈T)
    (h : F.h r<F.h j)
    (s : Witness F j r k L R (D i) x y z) (t : Witness F j r k L R (E o) X Y Z)
    {m p} (v : m∈S) (b : p∈T)
    (e : (D m).z y=(E p).z Y ∨ (D m).v y=(E p).v Y) :
    (D i).z x=(E o).z X ↔ ((D m).z x=(E p).z X ∧ (D m).v x=(E p).v X) := by
  constructor
  · intro q
    obtain ⟨A,J,M,_,c,_⟩ := s
    obtain ⟨B,H,N,_,d,_⟩ := t
    have tt := c.trans d.symm
    have hh : tag (D i) x=tag (E o) X := congrArg (fun v : Code => v.1.1) tt
    have mm : tag (D i) y=tag (E o) Y := congrArg (fun v : Code => v.1.2.1) tt
    have eq := middle a A B (M.trans N.symm) tt
    have P := (equivalence a g f u v w b (by omega : (D i).h y<(D i).h x)
      (J.trans H.symm) (M.trans N.symm) hh mm (.inl eq.1) e).mp (.inl q)
    have h1 := (g.1.1.1.1.2.1 i u m v x).1.symm.trans
      ((J.trans H.symm).trans (f.1.1.1.1.2.1 o w p b X).1)
    have h2 := (g.2.2.1 i u m v x).symm.trans (hh.trans (f.2.2.1 o w p b X))
    have C := ok (source g v)
    have Q := ok (source f b)
    exact determine a C Q h1 h2 ((recoverEq a C Q h1 h2).mp P)
  exact fun q => (agree a g f u w h s t v b (.inl q.1)).1
#print axioms disjoint
#print axioms alternatives
end
end GuardLinkCells
