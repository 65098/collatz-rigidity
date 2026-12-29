-- Lean 4.30.0-rc2. One common low-column additive offset for all shared points.
import GuardLinkVectorScale
namespace GuardLinkLevelLock
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkCollapse GuardLinkVector
open GuardLinkSharpBand GuardLinkJointCount ForestGateFamily ForestGateUniversal Finset Classical
open StripTriStamp StripBucketJoint GuardLinkPivot GuardLinkTotal
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V E : Finset ℕ} {z v w : ℕ}
variable {P Q : Port n}
def off (P : Port n) := GuardDualStrip.R (P.D P.i) P.c
def W (n k : ℕ) := 8*2^(k-height n)
def inner (P : Port n) (i : ℕ) := X (P.D i) P.c
theorem small (g : Chosen F j r k L R z v P) : off P≤cap n := by
  have A := (labels g g.2.1).1.2 P.c
  exact (GuardDualStrip.diff A.2.2.2.1 rfl).2.trans
    ((ForestGateFiber.oddCount _ _).trans (A.2.2.2.2.2.1.trans (Nat.mul_le_mul_left 6 A.1.2)))
theorem cell (g : Chosen F j r k L R z v P) {x} (u : x∈P.S) :
    low P x=3^GuardDualTable.p F k*(inner P x+1)/2^F.t k+off P := by
  obtain ⟨A,_,_,T,_⟩ := labels g u
  have e : (P.D x).t P.c=F.t k := congrArg (fun a : Tag => a.1.2.1) T
  have f : GuardDualTable.p (P.D x) P.c=GuardDualTable.p F k := congrArg (fun a : Tag => a.1.2.2) T
  have t := (g.1.1.1.1.1.1.1.2 x u P.i g.2.1).2 P.c
  have b : low P x=3^GuardDualTable.p (P.D x) P.c*(inner P x+1)/2^(P.D x).t P.c+
      GuardDualStrip.R (P.D x) P.c := (GuardDualStrip.diff (A.2 P.c).2.2.2.1 rfl).1
  rw [e,f,t.2.1] at b
  exact b
theorem bridge (a : 5000≤n) (l : F.h k<F.h r)
    (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q)
    {x y} (t : x∈P.S) (u : y∈Q.S) (e : low P x=low Q y) :
    raw P x+inner Q y=raw Q y+inner P x := by
  have E := upstream a l g f t u e
  obtain ⟨A,K,M,T,U⟩ := labels g t
  obtain ⟨C,J,N,V0,U0⟩ := labels f u
  have H := (recoverEq a A C (M.trans N.symm) (U.trans U0.symm)).mp (.inl E)
  have b (D : Data n) (m o : Fin (n+1)) (d : D.h m=F.h r) (i : D.h o=F.h k)
      (p : Ok D) : X D m/2^(F.h k+1) = hi D m/2^(StripGateBridge.precision n-(F.h r-F.h k)) := by
    have v := (StripGateBridge.tune a (p.2 m).1).1
    have q := (StripGateBridge.tune a (p.2 o).1).2.1
    have := (p.2 m).1.2
    have := (p.2 o).1.1
    unfold StripGatePixel.valid StripGateClock.span at v
    unfold hi StripGatePixel.digit
    rw [Nat.div_div_eq_div_mul,←pow_add,show D.h m+1-StripGateBridge.precision n+
      (StripGateBridge.precision n-(F.h r-F.h k))=F.h k+1 by omega]
  have p : raw P x%2^(F.h k+1)=inner P x := by
    rw [←K]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have q : raw Q y%2^(F.h k+1)=inner Q y := by
    rw [←J]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have h1 := Nat.mod_add_div (raw P x) (2^(F.h k+1))
  have h2 := Nat.mod_add_div (raw Q y) (2^(F.h k+1))
  rw [p] at h1
  rw [q] at h2
  unfold raw at *
  rw [b _ _ _ M K A,H] at h1
  rw [b _ _ _ N J C] at h2
  omega
theorem unit (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q)
    {x y} (t : x∈P.S) (u : y∈Q.S) (e : low P x=low Q y) (o : off P=off Q) :
    raw P x<raw Q y+W n (F.h k) := by
  have H := bridge (by omega) l g f t u e
  rw [cell g t,cell f u,o] at e
  have b := Nat.add_right_cancel e
  let s := 3^GuardDualTable.p F k
  let m := 2^F.t k
  have q : m≤s*W n (F.h k) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (height n))
    have z0 := (d.2 k).1.1
    have p := (ForestCoreSlope.right a d k).1
    unfold W s m
    rw [show 2^height n*(3^GuardDualTable.p F k*(8*2^(F.h k-height n)))=
       8*(3^GuardDualTable.p F k*(2^height n*2^(F.h k-height n))) by ring,
       ←pow_add 2 (height n) (F.h k-height n),Nat.add_sub_of_le (by unfold height;omega)]
    exact p
  have r : s*(inner P x+1)/m=s*(inner Q y+1)/m := b
  have B := Nat.mod_add_div (s*(inner P x+1)) m
  rw [r] at B
  have C := Nat.mod_add_div (s*(inner Q y+1)) m
  have := Nat.mod_lt (s*(inner P x+1)) (show 0<m from Nat.two_pow_pos _)
  have Z : s*(inner P x+1)<s*(inner Q y+1+W n (F.h k)) := by rw [mul_add s (inner Q y+1)];omega
  have := Nat.lt_of_mul_lt_mul_left Z
  omega
#print axioms unit
end
end GuardLinkLevelLock
