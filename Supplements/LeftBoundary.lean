import GuardLinkLastChoice
import GuardLinkLastJoint
import GuardLinkSharpSelect
import HistoryCycle

namespace LeftBoundary
open Finset Classical
theorem joint {ι : Type} [Fintype ι] (V : Finset ℕ) (E : ι → ℕ → ℕ → Prop)
    [∀ j i,DecidablePred (E j i)] (m r : ℕ)
    (refl : ∀ j i,E j i i) (flip : ∀ j i k,E j i k → E j k i)
    (h : ∀ j,∀ i∈V,(V.filter fun k => E j i k).card≤m)
    (p : Fintype.card ι*m*r<V.card) :
    (∃ U⊆V,r<U.card ∧ ∀ i∈U,∀ k∈U,i≠k → ∀ j,¬E j i k) ↔ r<V.card := by
  constructor
  · rintro ⟨_,a,b,_⟩
    exact b.trans_le (card_le_card a)
  intro w
  by_cases e : Nonempty ι
  · exact GuardLinkLastJoint.select V E m r refl flip h p
  exact ⟨V,Subset.rfl,w,fun _ _ _ _ _ j => (e ⟨j⟩).elim⟩

open GuardLinkLastBall
theorem choices {ι : Type} [Fintype ι] (V : Finset ℕ) (F : ι → ℕ → ℕ) (n m r : ℕ)
    (h : ∀ j,∀ i∈V,(V.filter fun k => near n (F j i) (F j k)).card≤m)
    (p : Fintype.card ι*m*r<V.card) :
    (∃ U⊆V,r<U.card ∧ ∀ i∈U,∀ k∈U,i≠k → ∀ j,¬near n (F j i) (F j k)) ↔ r<V.card := by
  constructor
  · rintro ⟨_,a,b,_⟩
    exact b.trans_le (card_le_card a)
  intro w
  by_cases e : Nonempty ι
  · exact GuardLinkLastChoice.select V F n m r h p
  exact ⟨V,Subset.rfl,w,fun _ _ _ _ _ j => (e ⟨j⟩).elim⟩

theorem chooseNoInstance {ι : Type} [Fintype ι] (V : Finset ℕ)
    (E : ι → ℕ → ℕ → Prop) [∀ j i,DecidablePred (E j i)] (m r : ℕ)
    (refl : ∀ i,∃ j,E j i i) (flip : ∀ j i k,E j i k → E j k i)
    (h : ∀ j,∀ i∈V,(V.filter fun k => E j i k).card≤m)
    (p : Fintype.card ι*m*r<V.card) :
    ∃ U⊆V,r<U.card ∧ ∀ i∈U,∀ k∈U,i≠k → ∀ j,¬E j i k := by
  obtain ⟨j,_⟩ := refl 0
  letI : Nonempty ι := ⟨j⟩
  exact GuardLinkSharpSelect.chooseSet V E m r refl flip h p

open Filter Q1Retention HistoryEnergy
theorem repeated :
    ∀ᶠ n : ℕ in atTop, (∀ i<n, 0 ≤ (S^[i] 1).log2) ∧
      Q1SparseRun.cost 0 / 3 < energy 1 n := by
  have a : S^[1] 1 = 1 := by
    change oddPart (2*1) = 1
    rw [ev, od 1 (by decide)]
  have t := (HistoryCycle.grows (by decide : 0<1) (by decide : 0<1) a).eventually
    (eventually_gt_atTop (Q1SparseRun.cost 0 / 3))
  filter_upwards [t] with i h
  exact ⟨fun _ _ => Nat.zero_le _,by simpa using h⟩

#print axioms joint
#print axioms choices
#print axioms chooseNoInstance
#print axioms repeated
end LeftBoundary
