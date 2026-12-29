-- Lean 4.30.0-rc2. The exact low word left free by a repeated middle landing.
import GuardLinkCrowd
namespace GuardLinkSuffix
open GuardDualTable GuardLinkRect ForestLateTable StripTriStamp StripTriGraph
open StripBucketJoint StripRectThrough ForestGateFamily Finset Classical
open StripGateBridge GuardLinkFan GuardLinkPivot
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v v' : ℕ} {P Q : Port n}
def tail (d : ℕ) (P : Port n) (x : ℕ) := hi (P.D x) P.c % 2^d
def low (P : Port n) (x : ℕ) := (P.D x).v P.c
def shift (d : ℕ) (P : Port n) (x : ℕ) : ℤ := (tail d P x : ℤ)-tail d P P.i
theorem labels (g : Chosen F j r k L R z v P) {x} (t : x∈P.S) :
    Ok (P.D x) ∧ (P.D x).h P.c=F.h k ∧ (P.D x).h P.b=F.h r ∧
    tag (P.D x) P.c=tag F k ∧ tag (P.D x) P.b=tag F r := by
  have b := g.1.1.1.1
  have H := b.1.1.1.1.2.1 P.i g.2.1 x t
  have U := b.2.2.1 P.i g.2.1 x t
  obtain ⟨_,_,M,K,c,_⟩ := g.2.2.1
  exact ⟨ok (source b t),(H P.c).1.symm.trans K,(H P.b).1.symm.trans M,
    (U P.c).symm.trans (congrArg (fun s : Code => s.1.2.2) c),
    (U P.b).symm.trans (congrArg (fun s : Code => s.1.2.1) c)⟩
theorem exactLow (a : 5000≤n) (l : F.h k<F.h r) (g : Chosen F j r k L R z v P)
    (f : Chosen F j r k L R z v' Q) {x y} (t : x∈P.S) (u : y∈Q.S)
    (e : mid P x=mid Q y) :
    low P x=low Q y ↔ tail (F.h r-F.h k) P x=tail (F.h r-F.h k) Q y := by
  obtain ⟨A,K,M,T,U⟩ := labels g t
  obtain ⟨B,J,N,V,W⟩ := labels f u
  have H := (recoverEq a A B (M.trans N.symm) (U.trans W.symm)).mp (.inl e)
  have s := overlap a A (show (P.D x).h P.c<(P.D x).h P.b by omega)
  have b := overlap a B (show (Q.D y).h Q.c<(Q.D y).h Q.b by omega)
  rw [M,K,H] at s
  rw [N,J] at b
  have c := K.trans J.symm
  have w := T.trans V.symm
  constructor
  · intro h
    unfold tail
    rw [(recoverEq a A B c w).mp (.inr h)]
  intro h
  apply (determine a A B c w _).2
  unfold tail at h
  have p := Nat.mod_add_div (hi (P.D x) P.c) (2^(F.h r-F.h k))
  rw [h,← s,b,Nat.mod_add_div] at p
  exact p.symm
theorem pivot (a : 5000≤n) (l : F.h k<F.h r) (g : Chosen F j r k L R z v P)
    (f : Chosen F j r k L R z v' Q) :
    v=v' ↔ tail (F.h r-F.h k) P P.i=tail (F.h r-F.h k) Q Q.i := by
  obtain ⟨A,_,M,_,C,_⟩ := g.2.2.1
  obtain ⟨B,_,N,_,D,_⟩ := f.2.2.1
  have H : hi (P.D P.i) P.b=hi (Q.D Q.i) Q.b :=
    congrArg (fun s : Code => s.2) (C.trans D.symm)
  have U := (determine a A B (M.trans N.symm)
    (congrArg (fun s : Code => s.1.2.1) (C.trans D.symm)) H).1
  rw [← g.2.2.2.2.1,← f.2.2.2.2.1]
  exact exactLow a l g f g.2.1 f.2.1 U
theorem decode (a : 5000≤n) (l : F.h k<F.h r) (g : Chosen F j r k L R z v P)
    (f : Chosen F j r k L R z v' Q) {x y} (t : x∈P.S) (u : y∈Q.S)
    (e : mid P x=mid Q y) (h : shift (F.h r-F.h k) P x=shift (F.h r-F.h k) Q y) :
    low P x=low Q y ↔ v=v' := by
  rw [exactLow a l g f t u e,pivot a l g f]
  unfold shift at h
  omega
#print axioms decode
end
end GuardLinkSuffix
