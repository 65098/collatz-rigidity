-- Lean 4.30.0-rc2. No wraparound: exact quotient at the lower cut.
import IslandPortRatioDrift
namespace IslandPortRatioShift
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkPivot StripTriGraph StripTriStamp
open StripBucketJoint ForestGateFamily StripGatePixel StripGateBridge IslandPortRatioRect
open IslandPortRatioDrift Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v w : ℕ} {P Q : Port n}

theorem digits {D : Data n} {m c : Fin (n+1)} (l : D.h c<D.h m)
    (a : precision n ≤ D.h c+1) (w : D.h m-D.h c≤precision n) :
    X D m/2^stop n (D.h c)=hi D m*2^(D.h m-D.h c)+hi D c%2^(D.h m-D.h c) := by
  let B := 2^stop n (D.h c)
  let d := D.h m-D.h c
  have p : X D c=X D m%2^(D.h c+1) :=
    (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l.le))).symm
  have q : hi D m=X D m/B/2^d := by
    rw [hi,digit,Nat.div_div_eq_div_mul]
    unfold B d stop
    rw [← pow_add,show D.h c+1-precision n+(D.h m-D.h c)=D.h m+1-precision n by omega]
  have u : hi D c=X D m/B%2^precision n := by
    change X D c/B=_
    rw [p,show 2^(D.h c+1)=B*2^precision n by
      unfold B stop;rw [← pow_add,Nat.sub_add_cancel a],
      Nat.mod_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),zero_add]
  rw [q,u,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 w),mul_comm,add_comm]
  exact (Nat.mod_add_div _ _).symm

def B (n h : ℕ) := 2^stop n h
def error (n m k : ℕ) := 16*2^(m-height n)/B n k+2
theorem split (a : 5000≤n) (l : F.h k<F.h r) (g : Chosen F j r k L R z v P)
    {x} (t : x∈P.S) :
    src P x/B n (F.h k)=hi (P.D x) P.b*2^(F.h r-F.h k)+tail (F.h r-F.h k) P x := by
  obtain ⟨A,K,M,_,_⟩ := labels g t
  have q := (tune a (A.2 P.c).1).1
  have b := (tune a (A.2 P.c).1).2.1
  have e := (A.2 P.b).1.2
  have f := (A.2 P.c).1.1
  have u := digits (D:=P.D x) (c:=P.c) (m:=P.b) (by omega)
    (by unfold valid StripGateClock.span at q;omega) (by omega)
  rw [K,M] at u
  exact u

theorem divide {x y z v e b : ℕ} (p : 0<b) (h : x+v≤y+z+e) :
    x/b+v/b≤y/b+z/b+(e/b+2) := by
  have f (x : ℕ) : x/b*b≤x ∧ x<x/b*b+b :=
    ⟨Nat.div_mul_le_self ..,by rw [← Nat.succ_mul];exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)⟩
  by_contra! g
  have w := Nat.mul_le_mul_right b g
  rw [Nat.succ_mul,add_mul,add_mul,add_mul,add_mul] at w
  linarith only [h,w,(f x).1,(f v).1,(f y).2,(f z).2,(f e).2]
theorem diameter (a : 2^128≤n) (l : F.h k<F.h r) (g : Chosen F j r k L R z v P)
    (f : Chosen F j r k L R z w Q) {x y} (t : x∈P.S) (u : y∈Q.S)
    (e : mid P x=mid Q y) :
    shift (F.h r-F.h k) P x ≤ shift (F.h r-F.h k) Q y+error n (F.h r) (F.h k) := by
  have b : 5000≤n := by omega
  obtain ⟨A,_,M,_,T⟩ := labels g t
  obtain ⟨C,_,N,_,U⟩ := labels f u
  have h := (recoverEq b A C (M.trans N.symm) (T.trans U.symm)).mp (.inl e)
  have c : hi (P.D P.i) P.b=hi (Q.D Q.i) Q.b :=
    congrArg Prod.snd (g.2.2.1.2.2.2.2.1.trans f.2.2.1.2.2.2.2.1.symm)
  have m := divide (show 0<B n (F.h k) from Nat.two_pow_pos _) (move a g f t u e)
  rw [split b l g t,split b l f f.2.1,split b l g g.2.1,split b l f u,h,c] at m
  unfold shift error
  omega

theorem card {V : Finset ℕ} {D : ℕ → Port n} {i : ℕ → ℕ} {y : ℕ}
    (a : 2^128≤n) (l : F.h k<F.h r)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (u : ∀ v∈V, i v∈(D v).S ∧ mid (D v) (i v)=y) :
    (V.image fun v => shift (F.h r-F.h k) (D v) (i v)).card≤error n (F.h r) (F.h k)+1 := by
  let A := V.image fun v => shift (F.h r-F.h k) (D v) (i v)
  by_cases p : A.Nonempty
  · have s := min'_mem A p
    have q : A ⊆ Icc (A.min' p) (A.min' p+error n (F.h r) (F.h k)) := by
      intro x t
      refine mem_Icc.mpr ⟨min'_le _ _ t,?_⟩
      obtain ⟨v,b,rfl⟩ := mem_image.mp t
      obtain ⟨w,c,e⟩ := mem_image.mp s
      rw [← e]
      exact diameter a l (h v b) (h w c) (u v b).1 (u w c).1 ((u v b).2.trans (u w c).2.symm)
    apply (card_le_card q).trans
    rw [Int.card_Icc];omega
  change A.card≤_
  simp [not_nonempty_iff_eq_empty.mp p]
#print axioms card
#print axioms diameter
end
end IslandPortRatioShift
