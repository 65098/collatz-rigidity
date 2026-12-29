-- Lean 4.30.0-rc2. Compare middle source increments, with both table remainders cancelled.
import IslandPortRatioFan
import ForestCoreSlope
namespace IslandPortRatioDrift
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkPivot StripTriGraph StripTriStamp
open StripBucketJoint ForestGateFamily Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v w : ℕ} {P Q : Port n}
def src (P : Port n) (i : ℕ) := X (P.D i) P.b
def slope (F : Data n) (r : Fin (n+1)) := 3^o F r
def den (F : Data n) (r : Fin (n+1)) := 2^F.m r
def off (P : Port n) := GuardDualStrip.L (P.D P.i) P.b
theorem cell (g : Chosen F j r k L R z v P) {x} (u : x∈P.S) :
    mid P x=slope F r*src P x/den F r+off P := by
  obtain ⟨A,_,_,_,U⟩ := labels g u
  have e : (P.D x).m P.b=F.m r := congrArg (fun a : Tag => a.1.1.1) U
  have f : o (P.D x) P.b=o F r := congrArg (fun a : Tag => a.1.1.2) U
  have t := (g.1.1.1.1.1.1.1.2 x u P.i g.2.1).2 P.b
  have b : mid P x=3^o (P.D x) P.b*src P x/2^(P.D x).m P.b+GuardDualStrip.L (P.D x) P.b :=
    (GuardDualStrip.diff (A.2 P.b).2.2.1 rfl).1
  rw [e,f,t.1] at b
  exact b

theorem floors {a m x y u v : ℕ} (l : 0<m)
    (e : a*x/m+a*v/m=a*y/m+a*u/m) :
    a*(x+v)≤a*(y+u)+2*m := by
  have f (b : ℕ) : a*b/m*m≤a*b ∧ a*b<a*b/m*m+m :=
    ⟨Nat.div_mul_le_self ..,by rw [← Nat.succ_mul];exact (Nat.div_lt_iff_lt_mul l).mp (Nat.lt_succ_self _)⟩
  have t := congrArg (· * m) e
  simp only [add_mul] at t
  rw [mul_add,mul_add]
  linarith only [t,(f x).2,(f y).1,(f u).1,(f v).2]

theorem move (a : 2^128≤n) (g : Chosen F j r k L R z v P)
    (f : Chosen F j r k L R z w Q) {x y} (t : x∈P.S) (u : y∈Q.S)
    (e : mid P x=mid Q y) :
    src P x+src Q Q.i≤src P P.i+src Q y+16*2^(F.h r-height n) := by
  have c := (labels g g.2.1).1
  obtain ⟨_,_,M,_,C,_⟩ := g.2.2.1
  obtain ⟨B,_,N,_,D,_⟩ := f.2.2.1
  have b : mid P P.i=mid Q Q.i := (determine (by omega) c B (M.trans N.symm)
    (congrArg (fun s : Code => s.1.2.1) (C.trans D.symm)) (congrArg Prod.snd (C.trans D.symm))).1
  have m := cell g t
  have m' := cell g g.2.1
  have s := cell f u
  have s' := cell f f.2.1
  have d := floors (a:=slope F r) (m:=den F r) (x:=src P x) (y:=src P P.i)
    (u:=src Q y) (v:=src Q Q.i) (by unfold den;positivity) (by omega)
  have h := (ForestCoreSlope.left a c P.b).1
  have U := (labels g g.2.1).2.2.2.2
  have E : (P.D P.i).m P.b=F.m r := congrArg (fun a : Tag => a.1.1.1) U
  have O : o (P.D P.i) P.b=o F r := congrArg (fun a : Tag => a.1.1.2) U
  rw [M,E,O] at h
  have z0 := (c.2 P.b).1.1
  rw [M] at z0
  have q : 2*den F r≤slope F r*(16*2^(F.h r-height n)) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (height n))
    unfold den slope
    rw [show 2^height n*(3^o F r*(16*2^(F.h r-height n)))=
        16*(3^o F r*(2^height n*2^(F.h r-height n))) by ring,
        ← pow_add,Nat.add_sub_of_le (show height n≤F.h r by unfold height;omega)]
    linarith only [h]
  apply Nat.le_of_mul_le_mul_left _ (show 0<slope F r by unfold slope;positivity)
  rw [mul_add (slope F r) (_+_)]
  exact d.trans (Nat.add_le_add_left q _)
#print axioms move
end
end IslandPortRatioDrift
