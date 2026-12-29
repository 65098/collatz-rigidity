-- Lean 4.30.0-rc2. Charge only local, joint pre-landing bins.
import GuardLinkLocalBins
namespace GuardLinkBinCost
open GuardLinkRestart GuardLinkTwinKeys GuardLinkBuckets GuardLinkLocalBins
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal GuardLinkCost
open ForestGateFamily Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}
def fee (F : Data n) (r k : Fin (n+1)) (x : ℕ) :=
  let I := window n (F.h r) (F.h k) x
  let A := left F r k ∩ I
  let B := right F r k ∩ I
  min (meet A B).card (meet B A).card
def owners (R : Finset ℕ) (D : ℕ → Port n) (y : ℕ) :=
  R.filter fun v => ∃ i∈(D v).S, low (D v) i=y
theorem cost (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v))
    {b : ℕ} (p : ∀ v∈R, fee F r k (src (D v))≤b) :
    R.card*(N n-1+b) ≤ (used R D ∪ R).card*b := by
  have bound (y) : (owners R D y).card≤b := by
    by_cases u : (owners R D y).Nonempty
    · obtain ⟨w,t,r⟩ := localize (V:=owners R D y) (D:=D) (y:=y) a l d
        (fun v m => h v (mem_filter.mp m).1) (fun v m => (mem_filter.mp m).2) u
      exact r.trans (p w (mem_filter.mp t).1)
    simp [not_nonempty_iff_eq_empty.mp u]
  let J := fun y => (owners R D y).biUnion fun v =>
    (((D v).S).filter fun i => low (D v) i=y).image (shift (F.h r-F.h k) (D v))
  apply budget (by omega) l h (J:=J)
  · intro y _
    apply le_trans card_biUnion_le
    apply le_trans _ (bound y)
    apply le_trans _ (show ∑ _v∈owners R D y, (1:ℕ) ≤ (owners R D y).card by simp)
    apply sum_le_sum
    intro v t
    apply le_trans card_image_le
    apply card_le_one.mpr
    intro i s j' u
    obtain ⟨x,m⟩ := mem_filter.mp s
    obtain ⟨w,q⟩ := mem_filter.mp u
    have g := h v (mem_filter.mp t).1
    have H := upstream (by omega) l g g x w (m.trans q.symm)
    exact (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 (D v).b (D v).b).1 x w H
  intro v t i s _
  exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨t,i,s,rfl⟩,mem_image_of_mem _ (mem_filter.mpr ⟨s,rfl⟩)⟩
#print axioms cost
end
end GuardLinkBinCost
