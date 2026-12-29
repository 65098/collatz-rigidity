-- Lean 4.30.0-rc2. Common cross-column certificates even when the two later rows
-- are selected in different tables. Coefficients are independent of the pair of words.
import StripPoolBand
namespace StripPoolMixed
open GuardLinkPoolPhase GuardLinkWordBand GuardLinkJumpSafe GuardLinkJump
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette
open IslandPortRatioRelay GuardDualTable GuardDualSlope StripTriStamp StripPoolCross
open ForestJumpColumns StripPoolBand Finset Classical
noncomputable section
variable {n : ℕ} {P Q R : Pair n} {x y X Y : ℕ}
def Rule (P Q R : Pair n) (x y X Y d : ℕ) :=
  ∀ j b l c,StripPoolCross.change P Q R x y X Y j b →
    ∀ u v : ℤ,0<u → 0<v → ratio (slot P x y j b) (slot P x y l c) u v →
    min u v ≤ 2^d*(radix n:ℤ) →
    (StripPoolCross.change P Q R x y X Y l c ↔ v*(slot P x y l c).Y=u*(slot P x y j b).Y)
theorem diagonal {d} :
    Rule P Q Q x y X Y d ↔ GuardLinkJumpBatch.rule P Q x y X Y d := Iff.rfl
theorem mixed (a0 : 2^128≤n) (p : real P) (q : real Q) (r : real R)
    (k : key P=key Q) (g : key P=key R) (e : recd Q=recd R)
    (s : x∈rows P) (t : y∈rows P) (S : X∈rows Q) (T : Y∈rows R)
    (h : word (atRow P x)=word (atRow Q X)) (w : word (atRow P y)=word (atRow R Y))
    {d} (z : (2:ℤ)^d*|delta P Q x X-delta P R y Y|<2^cut n) :
    Rule P Q R x y X Y d := by
  have link (j) (b) := iffJump (j:=j) (b:=b) p q r k (k.symm.trans g) e s t S T
    (by cases b;exact (same a0 p q k s S h j).1;exact (same a0 p q k s S h j).2)
    (by cases b;exact (same a0 p r g t T w j).1;exact (same a0 p r g t T w j).2)
  intro j b l c h1 u v u0 v0 m b0
  exact (link l c).trans (sync ((link j b).mp h1) m u0 v0 (by positivity)
    (closeness a0 p s t z j b) (closeness a0 p s t z l c) b0)

def Grid (P : Pair n) (C : Finset (Col n)) :=
  ∀ j∈C,∀ l∈C,∀ b : Bool,∃ u v : ℤ,0<u ∧ 0<v ∧
    ratio (slot P 0 0 j b) (slot P 0 0 l b) u v ∧
    ∀ (Q R : Pair n) (x y X Y : ℕ), Rule P Q R x y X Y (precision n) →
      StripPoolCross.change P Q R x y X Y j b →
      (StripPoolCross.change P Q R x y X Y l b ↔ v*(slot P x y l b).Y=u*(slot P x y j b).Y)
theorem uniform (a : 2^128≤n) (p : real P) :
    ∃ C : Finset (Col n), n/2^100<C.card ∧ Grid P C := by
  obtain ⟨C,s,h⟩ := ForestJumpBins.bins a (stamp P) (bounded p)
  refine ⟨C,s,?_⟩
  intro j r l t b
  have m := h j r l t
  have q := h l t j r
  obtain ⟨u,v,U,V,e,g⟩ := ForestJumpRatio.small (d:=precision n) P 0 0 j l b
    (by cases b;exact m 0;exact m 1) (by cases b;exact q 0;exact q 1)
    (by cases b;exact m 2;exact m 3) (by cases b;exact q 2;exact q 3)
  exact ⟨u,v,U,V,e,fun _ _ _ _ _ _ w p => w j b l b p u v U V e g⟩
#print axioms diagonal
#print axioms mixed
#print axioms uniform
end
end StripPoolMixed
