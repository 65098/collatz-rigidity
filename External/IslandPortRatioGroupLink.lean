-- Lean 4.30.0-rc2. Extend representative separation to entire groups.
import IslandPortRatioGroupFar
namespace IslandPortRatioGroupLink
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureArm
open Finset Classical StripPreSpan StripFuzzySpan IslandPortRatioGroupWidth IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupTrim IslandPortRatioFutureCode IslandPortRatioFuturePrice
open IslandPortRatioGroupPrice IslandPortRatioFutureScale IslandPortRatioGroupFar CrossScale Clock24
noncomputable section
variable {n L : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n} {G : ℕ → Rest n}
theorem side {P Q : Data n} (a : 2^128≤n) (p : Ok P) (q : Ok Q) (s : GuardDualSync.same P Q)
    (l : L≤GuardLinkMergeArm.low n) (j : Fin (n+1)) (b : Bool)
    (e : X P j/2^((n+1)^6-L)=X Q j/2^((n+1)^6-L)) :
    out P j b≤out Q j b+radius n L := by
  let k := (n+1)^6-L
  have x : source P j b≤source Q j b+2^k := by
    have u := Nat.mod_add_div (X P j) (2^k)
    rw [show X P j / 2^k=X Q j / 2^k from e] at u
    have := Nat.mod_lt (X P j) (Nat.two_pow_pos k)
    have := Nat.mod_add_div (X Q j) (2^k)
    unfold source;omega
  have m := (data a p j b).2.1
  have y := data a q j b
  have c : clock P j b=clock Q j b ∧ odds (source P j b) (clock P j b)=odds (source Q j b) (clock Q j b) := by
    cases b
    · exact ⟨(s j).2.1,(s j).2.2.2.1⟩
    exact ⟨(s j).2.2.1,(s j).2.2.2.2⟩
  have o := c.2
  rw [c.1] at m o
  have v := GuardPackSpace.window m o y.2.1 rfl y.1 x
  have t := (StripPoolRates.room a).1
  have h := (q.2 j).1.1
  have le : height n≤(n+1)^6 := Nat.div_le_self _ _
  have d : height n+k-Q.h j≤height n-L := by unfold k;unfold GuardLinkMergeArm.low at l;omega
  have w : odds (source Q j b) (clock Q j b)≤2^(height n-L) := by
    apply (ForestGateFiber.oddCount ..).trans
    have u := (StripPreSpan.size a (q.2 j).1).2.2.2
    have r : clock Q j b≤6*Q.h j := by
      obtain ⟨_,_,_,_,i,g,_⟩ := (q.2 j)
      cases b;exact i;exact g
    apply r.trans ((Nat.le_succ _).trans (u.trans _))
    apply Nat.pow_le_pow_right (by decide)
    unfold g;unfold GuardLinkMergeArm.low at l;omega
  have c : 2^(height n-L)+2^(height n-L)≤radius n L := by
    unfold radius tol capacity
    rw [←two_mul,←pow_succ',←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold g;omega
  have := Nat.pow_le_pow_right (by decide : 0<2) d
  omega
def Linked {α : Type} (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → α) (L : ℕ) :=
  ∀ i∈V,∀ j∈V,F i=F j → ∀ k b,out (D i) k b≤out (D j) k b+radius n L
theorem link (a : 2^128≤n) (p : Pool D) (h : Structure D V F G) :
    Linked D V F (low n) ∧ Linked D V (fun i => (F i,G i)) (GuardLinkMergeArm.low n) := by
  obtain ⟨v,_,_,_,T,R,d⟩ := h
  have ok (i) (I : i∈V) := (p.1 i (mem_range.mp (v I))).1
  constructor
  · intro i I j J e k b
    have t := (d i I j J e).1
    apply side a (ok i I) (ok j J) t.1 (by unfold low GuardLinkMergeArm.low;omega) k b
    exact (project (ok i I) k).trans (by rw [t.2.1,(t.1 k).1];exact (project (ok j J) k).symm)
  intro i I j J e k b
  obtain ⟨f,q⟩ := Prod.mk.inj e
  have t := ((d i I j J f).2.2 q).1
  apply side a (ok i I) (ok j J) t.1 le_rfl k b
  exact (GuardLinkMergeArm.project (ok i I) k).trans (by rw [t.2.1,(t.1 k).1];exact (GuardLinkMergeArm.project (ok j J) k).symm)
#print axioms link
end
end IslandPortRatioGroupLink
