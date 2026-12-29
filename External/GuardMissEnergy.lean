-- Lean 4.30.0-rc2. Direction can be chosen separately for each actual prefix.
import GuardTwinEnergy
namespace GuardMissEnergy
open GuardTwinEnergy GuardRatioHarmonic GuardSourceTower GuardBloomCost StripStopping Finset Classical
noncomputable section
abbrev Family := ℕ → Finset ℕ
abbrev Weight := ℕ → ℕ → ℝ
variable (S : Family) (H : ℕ)
def bill (w : Weight) := ∑ i∈range H, (∑ x∈S i, w i x)/(2:ℝ)^(i+1)
def next (i x : ℕ) := after S i x H / fee i x
def both (i x : ℕ) := min (elapsed S i x) (next S H i x)
def pick (p : ℕ → ℕ → Prop) (i : ℕ) := (S i).filter (p i)
theorem picked {p : ℕ → ℕ → Prop} {i x : ℕ} (m : x∈pick S p i) : x∈S i ∧ p i x := mem_filter.mp m
theorem split (p : ℕ → ℕ → Prop) (w : Weight) :
    bill (pick S p) H w + bill (pick S (fun i x => ¬p i x)) H w = bill S H w := by
  unfold bill pick
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← add_div,sum_filter_add_sum_filter_not]
theorem massSplit (p : ℕ → ℕ → Prop) :
    total (pick S p) H + total (pick S (fun i x => ¬p i x)) H = total S H := by
  simpa [bill,total,mass] using split S H p (fun _ _ => 1)
theorem leBill {u v : Weight} (p : ∀ i, ∀ x∈S i, u i x≤v i x) :
    bill S H u ≤ bill S H v := by
  exact sum_le_sum fun i _ => div_le_div_of_nonneg_right (sum_le_sum (p i)) (by positivity)
theorem prev {U : Family} (s : ∀ j, U j ⊆ S j) (i x : ℕ) :
    elapsed U i x ≤ elapsed S i x := by
  apply sum_le_sum
  intro j _
  unfold tick fee
  split_ifs with l t t
  · exact le_rfl
  · exact (t (s _ l)).elim
  · positivity
  · exact le_rfl
theorem future {U : Family} (s : ∀ j, U j ⊆ S j) (i x : ℕ) :
    next U H i x ≤ next S H i x := by
  apply div_le_div_of_nonneg_right _ (by unfold fee; positivity)
  apply sum_le_sum
  intro j _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (s j)))
theorem joint (D : ActiveWalk.Budget) (fit : Fits S) :
    total S H ^2 ≤ 8*capital D*(bill S H (both S H)+total S H) := by
  let p := fun i x => elapsed S i x ≤ next S H i x
  let U := pick S p
  let V := pick S (fun i x => ¬p i x)
  have u : ∀ i, U i⊆S i := fun _ => filter_subset _ _
  have v : ∀ i, V i⊆S i := fun _ _ m => (picked S m).1
  have a : energy U H ≤ bill U H (both S H) := by
    apply leBill U H (u:=elapsed U)
    intro i x m
    exact le_min (prev S u i x) ((prev S u i x).trans (picked S m).2)
  have b : energy V H ≤ bill V H (both S H) := by
    rw [exchange]
    have e : (∑ i∈range H, ∑ x∈V i, after V i x H / fee i x / 2^(i+1)) =
        bill V H (next V H) := by unfold bill next; simp_rw [sum_div]
    rw [e]
    apply leBill
    intro i x m
    exact le_min ((future S H v i x).trans (le_of_not_ge (picked S m).2)) (future S H v i x)
  have z := add_le_add a b
  rw [show bill U H (both S H)+bill V H (both S H)=_ from split S H p _] at z
  have t : total U H + total V H = total S H := massSplit S H p
  have e := square U D (fun i => (u i).trans (fit i)) H
  have f := square V D (fun i => (v i).trans (fit i)) H
  rw [← t]
  nlinarith only [e,f,mul_le_mul_of_nonneg_left z (positive D).le,sq_nonneg (total U H-total V H)]
#print axioms joint
end
end GuardMissEnergy
