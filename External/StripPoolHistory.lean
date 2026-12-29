-- Lean 4.30.0-rc2. Lexicographic order for any compatible occurrence, also across batches.
import StripPoolLex
namespace StripPoolHistory
open ForestGateFamily ForestPoolPairs GuardLinkPoolPhase GuardLinkJump GuardLinkJumpSafe
open GuardLinkJumpChain GuardLinkJumpBox GuardLinkQuietOrder StripTriStamp
open IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay GuardLinkWordBand
open Finset Classical
noncomputable section
variable {n d w O T : ℕ} {P Q R : Pair n} {x y X Y : ℕ} {i j : Arm n} {z t u : ℤ}
open StripPoolHeight StripPoolLex
def Copy (P : Pair n) (x : ℕ) (Q : Pair n) (X : ℕ) :=
  real Q ∧ key P=key Q ∧ X∈rows Q ∧ word (atRow P x)=word (atRow Q X)
def cmp (Q R : Pair n) (X Y : ℕ) (i : Arm n) :=
  rem0 Q i.1 i.2 X < rem0 R i.1 i.2 Y
theorem outputs (a0 : 2^128≤n) (p : real P) (s : x∈rows P)
    (q : Copy P x Q X) (i : Arm n) : value P i.1 i.2 x=value Q i.1 i.2 X := by
  have eq := IslandPortRatioPoolWord.same a0 p q.1 q.2.1 s q.2.2.1 q.2.2.2 i.1
  rcases i with ⟨j,b⟩
  cases b;exact eq.1;exact eq.2

theorem read (a0 : 2^128≤n) (p : real P) (s : x∈rows P) (v : y∈rows P)
    (q : Copy P x Q X) (r : Copy P y R Y) (e : StripPoolCross.recd Q=StripPoolCross.recd R)
    (i : Arm n) :
    cmp Q R X Y i ↔ signAt (cell P x y i) (StripPoolCross.coord Q R X Y) := by
  have g := StripPoolCross.across q.1 r.1 (q.2.1.symm.trans r.2.1) e
    q.2.2.1 r.2.2.1 i.1 i.2
  obtain ⟨A,M⟩ := StripPoolCross.params q.2.1 i.1 i.2
  rw [←A,←M,←outputs a0 p s q i,←outputs a0 p v r i] at g
  simp only [cmp,signAt,cell,slot,g]
  omega

theorem trigger (a0 : 2^128≤n) (p : real P) (s : x∈rows P) (v : y∈rows P)
    (q : Copy P x Q X) (r : Copy P y R Y) (e : StripPoolCross.recd Q=StripPoolCross.recd R)
    (h : StripPoolCross.change P Q R x y X Y i.1 i.2) :
    hot P x y i :=
  ⟨_,_,StripPoolHeight.self P x y,⟨Q,R,X,Y,q.2.2.2,r.2.2.2,rfl⟩,
    (StripPoolCross.iffJump p q.1 r.1 q.2.1 (q.2.1.symm.trans r.2.1) e s v q.2.2.1 r.2.2.1
      (outputs a0 p s q i) (outputs a0 p v r i)).mp h⟩

def Law (P : Pair n) (x y : ℕ) (i : Arm n) :=
  ∀ {O T w} {j : Arm n},Room P i (3*w) → Room P j (3*w) →
    Box P O T w i → Box P O T w j →
    ∀ {Q R : Pair n} {X Y},Copy P x Q X → Copy P y R Y →
      StripPoolCross.recd Q=StripPoolCross.recd R →
      (cmp Q R X Y j ↔ score P O T w i j y < score P O T w i j x ∨
        (score P O T w i j x=score P O T w i j y ∧ cmp Q R X Y i))

theorem order (a0 : 2^128≤n) (p : real P) (s : x∈rows P) (v : y∈rows P)
    (h : hot P x y i) : Law P x y i := by
  intro O T w j hi hj b c Q R X Y q r e
  rw [read a0 p s v q r e j,read a0 p s v q r e i]
  exact universal a0 p s v hi hj b c h ⟨Q,R,X,Y,q.2.2.2,r.2.2.2,rfl⟩

theorem selfCopy (p : real P) (s : x∈rows P) : Copy P x P x := ⟨p,rfl,s,rfl⟩
#print axioms outputs
#print axioms read
#print axioms trigger
#print axioms order
end
end StripPoolHistory
