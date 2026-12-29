-- Lean 4.30.0-rc2. Rebase at a shared non-designated point, eliminating both floor offsets.
import GuardLinkFinalOdds
import IslandPortRatioChain
namespace GuardLinkCoupled
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkTwinKeys
open GuardLinkCollapse GuardLinkCohort IslandPortRatioRelay StripTriStamp
open ForestGateFamily CrossScale Clock24 OddCharge Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v w : ℕ}
variable {P Q : Port n}
def rebase (P : Port n) (i : ℕ) := {P with i:=i}
def delta (P Q : Port n) (x y : ℕ) := (raw Q y : ℤ)-raw P x
theorem move {x i : ℕ} (g : Chosen F j r k L R z v P) (s : i∈P.S) (t : x∈P.S) :
    dx (rebase P i) x=(raw P x : ℤ)-raw P i := by
  have A := g.1.1.1.1
  have b := (A.1.1.1.1.2.1 i s x t P.b).1
  have E := (A.1.1.1.2 i s x t).1
  change (GuardDualStrip.low (P.D x):ℤ)-GuardDualStrip.low (P.D i)=_
  unfold raw
  rw [GuardDualStrip.split (labels g t).1,GuardDualStrip.split (labels g s).1]
  unfold GuardDualStrip.add
  rw [b,E]
  omega
theorem coupled (a : 2^128≤n)
    (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q)
    {i o x y} (s : i∈P.S) (t : o∈Q.S) (u : x∈P.S) (b : y∈Q.S)
    (e : low P i=low Q o) (h : low P x=low Q y) :
    Tight n (F.h k) (delta P Q i o-delta P Q x y) := by
  obtain ⟨_,K,_,T,_⟩ := labels g s
  obtain ⟨_,J,_,U,_⟩ := labels f t
  let A : Link (rebase P i) (rebase Q o) (F.h k) :=
    ⟨P.c,Q.c,true,true,K,congrArg (fun v : Tag => 3^v.1.2.2) (T.trans U.symm),
      congrArg (fun v : Tag => 2^v.1.2.1) (T.trans U.symm)⟩
  have E : Equal A x y := by
    change (low P x:ℤ)-low P i=(low Q y:ℤ)-low Q o
    rw [h,e]
  have B := tighten a (show Valid (rebase P i) x from ⟨g.1.1.1.1,s,u⟩)
    (show Valid (rebase Q o) y from ⟨f.1.1.1.1,t,b⟩) A E
  rw [move g s u,move f t b] at B
  unfold delta
  convert B using 1
  ring
def corr (x y t : ℕ) : ℤ := (loss x t:ℤ)-loss y t
theorem exact {x y t : ℕ} (r : run x t=run y t) (e : odds x t=odds y t) :
    corr x y t=3^odds x t*((y:ℤ)-x) := by
  unfold corr loss
  rw [Int.ofNat_sub (ordered x t),Int.ofNat_sub (ordered y t)]
  unfold top OddCharge.base
  rw [r,←e]
  push_cast
  ring
#print axioms coupled
end
end GuardLinkCoupled
