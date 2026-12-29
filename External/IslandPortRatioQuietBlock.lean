-- Lean 4.30.0-rc2. Two-sided bans on every edge of a subrectangle.
import IslandPortRatioQuietResult
namespace IslandPortRatioQuietBlock
open Finset Classical IslandPortRatioQuietPost ForestGateFamily ForestPoolPairs StripPoolSample
open StripPoolBlind StripPoolAfter StripPoolCharge IslandPortRatioFineJoint
noncomputable section
theorem rect {D : ℕ} {X Y : Finset ℕ} {L R : ℕ → Finset ℕ}
    (h : ∀ x∈X,(L x).card≤D) (g : ∀ y∈Y,(R y).card≤D)
    (m : ℕ) (u : Y.card+2*m≤2*X.card) :
    ∃ U⊆X,∃ V⊆Y,U.card=m ∧ Y.card≤V.card+m*(3*D) ∧
      ∀ x∈U,∀ y∈V,y∉L x ∧ x∉R y := by
  induction m generalizing X Y with
  | zero => exact ⟨∅,empty_subset _,Y,Subset.refl _,by simp⟩
  | succ m ih =>
    let F := fun x => Y.filter fun y => x∈R y
    have cnt : ∑ x∈X,(F x).card ≤ ∑ _x∈X,2*D := by
      unfold F
      simp only [card_filter]
      rw [sum_comm,sum_const,smul_eq_mul]
      apply le_trans (b:=Y.card*D)
      · apply sum_le_card_nsmul
        intro y t
        rw [←card_filter]
        exact (card_le_card (show X.filter (fun x => x∈R y) ⊆ R y from
          fun _ e => (mem_filter.mp e).2)).trans (g y t)
      nlinarith [Nat.mul_le_mul_right D (show Y.card≤2*X.card by omega)]
    obtain ⟨x,t,b⟩ := exists_le_of_sum_le (card_pos.mp (by omega : 0<X.card)) cnt
    let W := Y \ (L x∪F x)
    have s : W⊆Y := sdiff_subset
    have a := card_le_card s
    have B : Y.card≤W.card+3*D := by
      have z : Y.card≤W.card+(L x∪F x).card := card_le_card_sdiff_add_card
      have := (card_union_le (L x) (F x)).trans (Nat.add_le_add (h x t) b)
      omega
    obtain ⟨U,i,V,j,e,f,w⟩ := ih (X:=X.erase x) (Y:=W)
      (fun _ p => h _ (mem_erase.mp p).2) (fun _ p => g _ (s p))
      (by rw [card_erase_of_mem t];omega)
    refine ⟨insert x U,insert_subset t (i.trans (erase_subset ..)),V,j.trans s,
      by rw [card_insert_of_notMem (fun z => (mem_erase.mp (i z)).1 rfl),e],?_,?_⟩
    · rw [Nat.succ_mul];omega
    intro z Z y Q
    rcases mem_insert.mp Z with rfl|l
    · obtain ⟨o,d⟩ := mem_sdiff.mp (j Q)
      exact ⟨fun r => d (mem_union_left _ r),fun r => d (mem_union_right _ (mem_filter.mpr ⟨o,r⟩))⟩
    exact w z l y Q
#print axioms rect
end
end IslandPortRatioQuietBlock
