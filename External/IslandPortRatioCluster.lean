-- Lean 4.30.0-rc2. Simultaneous removal of cheap neighborhoods and nonpivot concentration.
import IslandPortRatioWindows
import ForestLocalScarcity
import GuardLinkCluster
namespace IslandPortRatioCluster
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost GuardLinkTwinKeys
open GuardLinkLocalBins ForestLocalScarcity IslandPortRatioTicks ForestPivotPacking Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z C q t : ℕ}
variable {D : ℕ → Port n}
def owner (D : ℕ → Port n) (v y : ℕ) :=
  ∃ i∈(D v).S, i≠(D v).i ∧ low (D v) i=y
theorem forced (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) (p : 1<N n)
    (u : (used R D).card≤C*(N n-1)) (c : 0<C) (b : 2*C*q<R.card) :
    ∃ y∈used R D, ∃ V⊆R, R.card≤2*C*V.card ∧ q<V.card ∧
      (∀ v∈V, owner D v y ∧ v∉cheap F r k D R q) ∧
      (∀ v∈V,∀ w∈V,src (D v)≤src (D w)+span n (F.h r) (F.h k)) ∧
      (∀ W⊆V,W.card*2^(ticks D W (F.h k) (F.h r)).card≤2^(F.h r-F.h k)) := by
  let A := R \ cheap F r k D R q
  have e := card_le_card_sdiff_add_card (s:=R) (t:=cheap F r k D R q)
  have m := scarce a l d h p u q
  have g : A⊆R := sdiff_subset
  have x : R.card≤2*A.card ∧ C*q<A.card := by
    unfold A
    rw [mul_assoc] at b
    omega
  have s : used A D⊆used R D := by
    intro y r0
    obtain ⟨v,t0,o⟩ := mem_biUnion.mp r0
    exact mem_biUnion.mpr ⟨v,g t0,o⟩
  let M := (A.card-1)/C
  have f : C*(0+M)<A.card := by
    rw [zero_add,mul_comm]
    have := Nat.div_mul_le_self (A.card-1) C
    unfold M;omega
  obtain ⟨y,t0,V,i,o,j0,z0⟩ := GuardLinkCluster.forced a l d (fun v t1 => h v (g t1))
    p ((card_le_card s).trans u) f
  have r0 : A.card≤C*V.card := by
    have := (Nat.div_lt_iff_lt_mul c).mp o
    rw [mul_comm];omega
  refine ⟨y,s t0,V,i.trans g,x.1.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ r0),
    Nat.lt_of_mul_lt_mul_left (x.2.trans_le r0),?_,z0,?_⟩
  · exact fun v t1 => ⟨(j0 v t1).1,(mem_sdiff.mp (i t1)).2⟩
  intro W t1
  choose! f r1 using (show ∀ v∈W,∃ b∈(D v).S,low (D v) b=y from by
    intro v ht
    obtain ⟨b,r2,_,r3⟩ := (j0 v (t1 ht)).1
    exact ⟨b,r2,r3⟩)
  exact IslandPortRatioPairPack.bound a l (fun v hv => h v (g (i (t1 hv)))) r1
    (Subset.refl W) (best l.le)
#print axioms forced
end
end IslandPortRatioCluster
