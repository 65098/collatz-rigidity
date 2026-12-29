-- Lean 4.30.0-rc2. Fixed-left fan of genuine tables. Omit the unavoidable common pivot.
import GuardLinkCells
namespace GuardLinkFan
open GuardDualTable GuardLinkRect ForestLateTable StripTriStamp StripTriGraph
open StripBucketJoint StripRectThrough ForestGateFamily Finset Classical
noncomputable section
variable {n : ℕ}
structure Port (n : ℕ) where
  S : Finset ℕ
  D : ℕ → Data n
  i : ℕ
  a : Fin (n+1)
  b : Fin (n+1)
  c : Fin (n+1)
def mid (P : Port n) (i : ℕ) := (P.D i).z P.b
def rest (P : Port n) := (P.S.erase P.i).image (mid P)
def Chosen (F : Data n) (j r k : Fin (n+1)) (L R : Finset ℕ) (z v : ℕ) (P : Port n) :=
  ready P.S P.D ∧ P.i∈P.S ∧ Witness F j r k L R (P.D P.i) P.a P.b P.c ∧
    (P.D P.i).z P.a=z ∧ (P.D P.i).v P.c=v ∧ Box (P.D P.i) P.a P.b P.c L R
def N (n : ℕ) := 2^(97*height n/100)
variable {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v v' : ℕ} {P Q : Port n}
theorem select (w : Box F j r k L R) (u : z∈L) :
    ∃ D : ℕ → Port n,∀ v∈R,Chosen F j r k L R z v (D v) := by
  letI : Nonempty (Port n) := ⟨⟨∅,fun _ => F,0,0,0,0⟩⟩
  have h (v) (t : v∈R) : ∃ P, Chosen F j r k L R z v P := by
    obtain ⟨S,D,g,i,s,a,b,c,d,f,m,l⟩ := extend w u t
    exact ⟨⟨S,D,i,a,b,c⟩,g,s,d,f,m,l⟩
  choose! D H using h
  exact ⟨D,H⟩
theorem size (g : Chosen F j r k L R z v P) : N n-1≤(rest P).card := by
  have p := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 P.b P.b).1
  unfold rest mid
  rw [card_image_of_injOn (p.mono (coe_subset.mpr (erase_subset _ _))),
    card_erase_of_mem g.2.1]
  exact Nat.sub_le_sub_right g.1.1.1.2.2 _
theorem outside (a : 5000≤n) (d : Ok F) (g : Chosen F j r k L R z v P) :
    F.z r∉rest P := by
  intro b
  obtain ⟨i,t,e⟩ := mem_image.mp b
  obtain ⟨o,_,h,_,c,_⟩ := g.2.2.1
  have p := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 P.b P.b).1
  exact (mem_erase.mp t).1 (p (mem_erase.mp t).2 g.2.1 (e.trans (middle a o d h c).1.symm))
def pattern (P : Port n) (i : ℕ) := ((P.D i).z P.a,(P.D i).v P.a,(P.D i).z P.b,(P.D i).v P.b)
theorem propagate (a : 5000≤n) (h : F.h r<F.h j) (g : Chosen F j r k L R z v P)
    (f : Chosen F j r k L R z v' Q) {x y} (t : x∈P.S) (u : y∈Q.S)
    (e : mid P x=mid Q y) : pattern P x=pattern Q y := by
  obtain ⟨p,m,c,l,_⟩ := g
  obtain ⟨q,b,d,w,_⟩ := f
  have H := (GuardLinkCells.alternatives a p.1.1.1 q.1.1.1 m b h c d t u (.inl e)).mp
    (l.trans w.symm)
  have v1 := p.1.1.1
  have v2 := q.1.1.1
  have s := (v1.1.1.1.1.2.1 P.i m x t P.b).1.symm.trans
    ((c.2.2.1.trans d.2.2.1.symm).trans (v2.1.1.1.1.2.1 Q.i b y u Q.b).1)
  have z0 : tag (P.D P.i) P.b=tag (Q.D Q.i) Q.b :=
    congrArg (fun s : Code => s.1.2.1) (c.2.2.2.2.1.trans d.2.2.2.2.1.symm)
  have t0 := (v1.2.2.1 P.i m x t P.b).symm.trans (z0.trans (v2.2.2.1 Q.i b y u Q.b))
  have I := ok (source v1 t)
  have J := ok (source v2 u)
  have R := (determine a I J s t0 ((GuardLinkPivot.recoverEq a I J s t0).mp (.inl e))).2
  exact Prod.ext H.1 (Prod.ext H.2 (Prod.ext e R))
#print axioms propagate
end
end GuardLinkFan
