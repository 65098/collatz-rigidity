-- Lean 4.30.0-rc2. Independent lower bounds for the number of parents and children.
import IslandPortRatioGroupWidth
namespace IslandPortRatioGroupCap
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureArm
open Finset Classical StripPreSpan IslandPortRatioGroupWidth IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupTrim IslandPortRatioFutureCode IslandPortRatioFuturePrice
noncomputable section
variable {n L : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n} {G : ℕ → Rest n}
theorem bound (a : 2^128≤n) (p : Pool D) (s : V⊆range (sizeN n))
    (l : L≤GuardLinkMergeArm.low n)
    (eq : ∀ i∈V,∀ j∈V,GuardDualSync.same (D i) (D j) ∧
      X (D i) 0/2^((n+1)^6-L)=X (D j) 0/2^((n+1)^6-L)) :
    V.card≤capacity n L+1 := by
  rcases V.eq_empty_or_nonempty with b|b
  · simp [b]
  let z := fun i => (D i).z 0
  obtain ⟨k,K,m⟩ := exists_min_image V z b
  have ok (i) (I : i∈V) := (p.1 i (mem_range.mp (s I))).1
  have t : 0<tol n := Nat.two_pow_pos _
  have b0 (i) (I : i∈V) : z i≤z k+tol n*capacity n L :=
    IslandPortRatioGroupWidth.span a (ok i I) (ok k K) (eq i I k K).1 l (eq i I k K).2
  rw [←card_range (capacity n L+1)]
  apply card_le_card_of_injOn (fun i => (z i-z k)/tol n)
  · intro i I
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_div_right
      (Nat.sub_le_iff_le_add'.mpr (b0 i I))).trans (Nat.mul_div_cancel_left _ t).le))
  intro i I j J e
  change (z i-z k)/tol n=(z j-z k)/tol n at e
  have y := Nat.mod_add_div (z i-z k) (tol n)
  rw [e] at y
  have u := Nat.mod_add_div (z j-z k) (tol n)
  have r := Nat.mod_lt (z i-z k) t
  have w := Nat.mod_lt (z j-z k) t
  have := m i I
  have := m j J
  by_contra ne
  apply p.2 i (mem_range.mp (s I)) j (mem_range.mp (s J)) ne 0 false 0 false
  change z i≤z j+tol n ∧ z j≤z i+tol n
  omega
theorem caps (a : 2^128≤n) (p : Pool D) (h : Structure D V F G) :
    (∀ x,(cell V F x).card≤capacity n (low n)+1) ∧
    ∀ x,(cell V (fun i => (F i,G i)) x).card≤capacity n (GuardLinkMergeArm.low n)+1 := by
  obtain ⟨v,_,_,_,T,R,d⟩ := h
  have ok (i) (I : i∈V) := (p.1 i (mem_range.mp (v I))).1
  constructor
  · intro x
    apply bound a p (fun _ I => v (IslandPortRatioGroupTrim.mem.mp I).1) (by unfold low GuardLinkMergeArm.low;omega)
    intro i I j J
    obtain ⟨u,e⟩ := IslandPortRatioGroupTrim.mem.mp I
    obtain ⟨w,g⟩ := IslandPortRatioGroupTrim.mem.mp J
    have t := (d i u j w (e.trans g.symm)).1
    refine ⟨t.1,?_⟩
    exact (project (ok i u) 0).trans (by rw [t.2.1,(t.1 0).1];exact (project (ok j w) 0).symm)
  intro x
  apply bound a p (fun _ I => v (IslandPortRatioGroupTrim.mem.mp I).1) le_rfl
  intro i I j J
  obtain ⟨u,e⟩ := IslandPortRatioGroupTrim.mem.mp I
  obtain ⟨w,g⟩ := IslandPortRatioGroupTrim.mem.mp J
  obtain ⟨f,q⟩ := Prod.mk.inj (e.trans g.symm)
  have t := ((d i u j w f).2.2 q).1
  refine ⟨t.1,?_⟩
  exact (GuardLinkMergeArm.project (ok i u) 0).trans (by rw [t.2.1,(t.1 0).1];exact (GuardLinkMergeArm.project (ok j w) 0).symm)
#print axioms caps
end
end IslandPortRatioGroupCap
