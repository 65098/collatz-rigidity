-- Lean 4.30.0-rc2. Count occupied groups at both levels and children per parent.
import IslandPortRatioGroupCap
namespace IslandPortRatioGroupCount
open ForestGateFamily GuardDualTable IslandPortRatioFutureArm
open Finset Classical StripPreSpan IslandPortRatioGroupWidth IslandPortRatioDirectPack
open IslandPortRatioGroupLayer IslandPortRatioGroupTrim IslandPortRatioFutureCode IslandPortRatioFuturePrice
open IslandPortRatioGroupPrice IslandPortRatioFutureScale
noncomputable section
variable {n L : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n} {G : ℕ → Rest n}
theorem cover {α : Type} {T : Finset ℕ} {H : ℕ → α} {m : ℕ} [Fintype α] [DecidableEq α]
    (s : T⊆V) (b : ∀ x,(cell V H x).card≤m) : T.card≤(T.image H).card*m := by
  have u : T⊆(T.image H).biUnion (cell V H) := fun i I =>
    mem_biUnion.mpr ⟨_,mem_image_of_mem H I,IslandPortRatioGroupTrim.mem.mpr ⟨s I,rfl⟩⟩
  exact (card_le_card u).trans (card_biUnion_le.trans (by
    simpa using (sum_le_sum (s:=T.image H) (fun x _ => b x))))
theorem pay (a : 2^128≤n) (l : L≤GuardLinkMergeArm.low n)
    (e : (sizeN n-V.card)*factor n<sizeN n) {m : ℕ}
    (h : V.card≤m*(capacity n L+1)) : 2^(L-5*E n-18)≤m := by
  have t := (StripPoolRates.room a).1
  have d := (bounds a).1
  have j : 8≤E n := by unfold E;omega
  have f : 2≤factor n := Nat.le_trans (by decide : 2≤2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have r := (Nat.mul_le_mul_left _ f).trans_lt e
  by_cases z : L≤5*E n+18
  · rw [show L-5*E n-18=0 by omega,pow_zero]
    by_contra! w;rw [show m=0 by omega,zero_mul] at h;omega
  by_contra! b
  have k : capacity n L+1≤2^(height n-L-g n+5+1) := by
    rw [pow_succ];unfold capacity
    have := Nat.two_pow_pos (height n-L-g n+5);omega
  have u := (Nat.mul_le_mul_left 2 (h.trans (Nat.mul_le_mul b.le k)))
  rw [←pow_add,←pow_succ'] at u
  have y := u.trans ((Nat.pow_le_pow_right (by decide : 0<2)
    (show L-5*E n-18+(height n-L-g n+5+1)+1≤height n-g n-5*E n-11 by
      unfold GuardLinkMergeArm.low at l;unfold g;omega)).trans (many a))
  omega
def Counts (V : Finset ℕ) (F : ℕ → Key n) (G : ℕ → Rest n) :=
  let H := fun i => (F i,G i)
  2^(low n-5*E n-18)≤(V.image F).card ∧
  2^(GuardLinkMergeArm.low n-5*E n-18)≤(V.image H).card ∧
  ∀ x∈V.image F,2^(116*height n/1000)<((cell V F x).image H).card
theorem count (a : 2^128≤n) (p : Pool D) (h : Structure D V F G) : Counts V F G := by
  obtain ⟨b,c⟩ := IslandPortRatioGroupCap.caps a p h
  refine ⟨pay a (by unfold low GuardLinkMergeArm.low;omega) h.2.1 (cover Subset.rfl b),
    pay a le_rfl h.2.1 (cover Subset.rfl c),?_⟩
  intro x X
  obtain ⟨i,I,rfl⟩ := mem_image.mp X
  have w := (h.2.2.2.1 i I).1.trans_le (cover (T:=cell V F (F i))
    (fun _ J => (IslandPortRatioGroupTrim.mem.mp J).1) c)
  by_contra! e
  have k : capacity n (GuardLinkMergeArm.low n)+1≤2^(height n-GuardLinkMergeArm.low n-g n+5+1) := by
    rw [pow_succ];unfold capacity
    have := Nat.two_pow_pos (height n-GuardLinkMergeArm.low n-g n+5);omega
  have y := w.trans_le (Nat.mul_le_mul e k)
  rw [←pow_add] at y
  have t := (StripPoolRates.room a).1
  unfold big at y
  exact y.not_ge (Nat.pow_le_pow_right (by decide) (by unfold GuardLinkMergeArm.low g;omega))
#print axioms count
end
end IslandPortRatioGroupCount
