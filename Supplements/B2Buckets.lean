import HarmonicCriterion
namespace B2Buckets
open Finset Q1Retention Filter

def admissible (n : ℕ) := (range (2^n)).filter fun b : ℕ => b % 2 = 1
def selected (n : ℕ) (Y : Finset ℕ) := (admissible n).filter fun b => S^[n] b ∈ Y
noncomputable def H (n y : ℕ) : ℝ := ∑ b ∈ (admissible n).filter (fun b => S^[n] b = y), (1:ℝ)/b

theorem regroup (n : ℕ) (Y : Finset ℕ) :
    ∑ b ∈ selected n Y, (1:ℝ)/b = ∑ y ∈ Y, H n y := by
  unfold H selected
  simp only [sum_filter]
  rw [sum_comm]
  simp

theorem exactBound (n m : ℕ) (C : ℝ) :
    (∀ B : Finset ℕ, (∀ b ∈ B, b%2=1 ∧ b < 2^n) → 1 ∉ B.image (S^[n]) →
      (B.image (S^[n])).card ≤ m → (∑ b ∈ B, (1:ℝ)/b) ≤ C) ↔
    ∀ Y : Finset ℕ, 1 ∉ Y → Y.card ≤ m → (∑ y ∈ Y, H n y) ≤ C := by
  constructor
  · intro g Y a b
    have sub : (selected n Y).image (S^[n]) ⊆ Y := by
      intro y l
      obtain ⟨x,p,rfl⟩ := mem_image.mp l
      exact (mem_filter.mp p).2
    rw [←regroup]
    apply g _ _ (fun h => a (sub h)) ((card_le_card sub).trans b)
    intro x u
    obtain ⟨l,o⟩ := mem_filter.mp (mem_filter.mp u).1
    exact ⟨o,mem_range.mp l⟩
  intro g B p a b
  have t := g _ a b
  rw [←regroup] at t
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) t
  intro x u
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (p x u).2,(p x u).1⟩,mem_image_of_mem _ u⟩

theorem bucket_criterion :
    (∀ ε : ℝ, 0<ε → ∃ᶠ n : ℕ in atTop, ∀ Y : Finset ℕ,
      1 ∉ Y → Y.card ≤ n/11 → (∑ y ∈ Y, H n y) ≤ ε*n) ↔
    ∀ x, 0 < x → GateTest.Converges x := by
  rw [←HarmonicThin.weak_iff]
  unfold HarmonicThin.Weak
  simp_rw [exactBound]
#print axioms regroup
#print axioms exactBound
#print axioms bucket_criterion
end B2Buckets
