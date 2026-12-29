-- Lean 4.30.0-rc2. Requires the PeriodCap/PeriodMoment compiled bridge.
-- Finite part of Q1_历史峰值与有限合流名单, independent of convergence.
import PeriodCap
namespace Q1FirstBranch
open Finset PeriodCap
noncomputable section

theorem gainProduct {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gain a b ≤ 2 * a * b := by
  have h : min (a+b) 1 ≤ min a 1 + b := by
    rcases le_total a 1 with e|e
    · rw [min_eq_left e]; exact min_le_left .. 
    rw [min_eq_right e]; exact (min_le_right ..).trans (by linarith)
  have k : min (a+b) 1 ≤ min b 1 + a := by
    rcases le_total b 1 with e|e
    · rw [min_eq_left e, add_comm b a]; exact min_le_left ..
    rw [min_eq_right e]; exact (min_le_right ..).trans (by linarith)
  unfold gain cap
  linarith only [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_left k hb]

variable (T : ℕ → ℕ)
def branches (S : Finset ℕ) :=
  (S.image T).filter fun y => 2 ≤ (S.filter fun x => T x = y).card

theorem charge (R S : Finset ℕ) (h : S ⊆ R ∪ S.image T) :
    (branches T S).card ≤ R.card := by
  let m := fun y => (S.filter fun x => T x = y).card
  have hs : S.card = ∑ y ∈ S.image T, m y :=
    Finset.card_eq_sum_card_fiberwise (f:=T) (fun x e => mem_image_of_mem T e)
  have z : (S.image T).card + (branches T S).card ≤ S.card := by
    calc
      _ = ∑ y ∈ S.image T, (1 + if 2 ≤ m y then 1 else 0) := by
        rw [sum_add_distrib, ← sum_filter]
        simp [branches,m]
      _ ≤ S.card := by
        rw [hs]
        apply sum_le_sum
        intro y p
        obtain ⟨x,e,rfl⟩ := mem_image.mp p
        have a : 0 < m (T x) := Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨e,rfl⟩⟩
        split <;> omega
  have := (card_le_card h).trans (card_union_le ..)
  omega

def sources (R : Finset ℕ) (len : ℕ → ℕ) :=
  R.biUnion fun z => (range (len z)).image fun j => T^[j] z

theorem ofPaths (R : Finset ℕ) (len : ℕ → ℕ) :
    (branches T (sources T R len)).card ≤ R.card := by
  apply charge
  intro x u
  obtain ⟨z,m,t⟩ := mem_biUnion.mp u
  obtain ⟨j,l,rfl⟩ := mem_image.mp t
  cases j with
  | zero => exact mem_union_left _ m
  | succ j =>
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨T^[j] z, mem_biUnion.mpr ⟨z,m,mem_image.mpr ⟨j,?_,rfl⟩⟩,?_⟩
    · exact mem_range.mpr (Nat.lt_of_succ_lt (mem_range.mp l))
    · rw [Function.iterate_succ_apply']

theorem enrolled {S : Finset ℕ} {x z : ℕ} (hx : x ∈ S) (hz : z ∈ S)
    (ne : x ≠ z) (e : T x = T z) : T z ∈ branches T S := by
  apply mem_filter.mpr
  refine ⟨mem_image_of_mem T hz,?_⟩
  have sub : ({x,z} : Finset ℕ) ⊆ S.filter (fun y => T y = T z) := by
    intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact mem_filter.mpr ⟨hx,e⟩
    · exact mem_filter.mpr ⟨hz,rfl⟩
  simpa [ne] using card_le_card sub

#print axioms gainProduct
#print axioms charge
#print axioms ofPaths
#print axioms enrolled
end
end Q1FirstBranch
