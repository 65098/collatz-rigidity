import ActualOrders
import Mathlib.Tactic
namespace Assembly
open Finset RankAudit

def slice (T : Finset ℕ) : Finset ℕ :=
  (T.filter (fun x => 3 ∣ x)).image (· / 3)

@[simp] theorem mem_slice {x : ℕ} {T : Finset ℕ} : x ∈ slice T ↔ 3*x ∈ T := by
  simp only [slice,mem_image,mem_filter]
  constructor
  · rintro ⟨z,⟨hz,h⟩,rfl⟩
    rwa [Nat.mul_div_cancel' h]
  · exact fun h => ⟨3*x,⟨h,dvd_mul_right _ _⟩,by simp⟩

theorem sliceCard (T : Finset ℕ) : (slice T).card + (units T).card = T.card := by
  have inj : Set.InjOn (fun x : ℕ => x/3) ↑(T.filter (fun x => 3 ∣ x)) := by
    intro x hx y hy e
    exact (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm.trans
      ((congrArg (3 * ·) e).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2))
  rw [slice, card_image_of_injOn inj]
  exact card_filter_add_card_filter_not _

def OnlyOdd (T : Finset ℕ) := ∀ x ∈ T, x % 2 = 1
theorem sliceOdd {T : Finset ℕ} (ht : OnlyOdd T) : OnlyOdd (slice T) := by
  intro x hx
  have := ht _ (mem_slice.mp hx)
  omega

theorem sliceBreak (T : Finset ℕ) (ht : OnlyOdd T) :
    (breaks (slice T)).card ≤ (breaks T).card := by
  have spec (x : ℕ) (hx : x ∈ breaks (slice T)) :
      ∃ y ∈ breaks T, 3*x ≤ y ∧ y ≤ 3*x+4 := by
    simp only [breaks,mem_filter,mem_slice] at hx ⊢
    by_cases a : 3*x+2 ∈ T
    · by_cases b : 3*x+4 ∈ T
      · exact ⟨3*x+4,⟨b,by rw [show 3*x+4+2=3*(x+2) by omega]; exact hx.2⟩,by omega⟩
      · exact ⟨3*x+2,⟨a,b⟩,by omega⟩
    · exact ⟨3*x,⟨hx.1,a⟩,by omega⟩
  choose! f b h using spec
  apply card_le_card_of_injOn f (fun x hx => b x hx)
  intro x hx y hy e
  have := h x hx
  have := h y hy
  have := sliceOdd ht x (mem_filter.mp hx).1
  have := sliceOdd ht y (mem_filter.mp hy).1
  omega

def layer (T : Finset ℕ) (h : ℕ) := slice^[h] T

theorem layerStats (T : Finset ℕ) (ho : OnlyOdd T) (h : ℕ) :
    OnlyOdd (layer T h) ∧ (breaks (layer T h)).card ≤ (breaks T).card ∧
    |((layer T h).card:ℝ) - (T.card:ℝ)*(1/3:ℝ)^h| ≤ 2 * (breaks T).card := by
  induction h with
  | zero => simp [layer,ho]
  | succ h ih =>
    rw [show layer T (h+1) = slice (layer T h) from Function.iterate_succ_apply' _ _ _]
    refine ⟨sliceOdd ih.1,(sliceBreak _ ih.1).trans ih.2.1,?_⟩
    have he : ((slice (layer T h)).card:ℝ) + (units (layer T h)).card =
        (layer T h).card := by exact_mod_cast sliceCard (layer T h)
    have a : (2:ℝ)*(layer T h).card ≤ 3*(units (layer T h)).card + 3*(breaks T).card := by
      exact_mod_cast le_trans (thirds (layer T h)).1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ ih.2.1) _)
    have b : (3:ℝ)*(units (layer T h)).card ≤ 2*(layer T h).card + 3*(breaks T).card := by
      exact_mod_cast le_trans (thirds (layer T h)).2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ ih.2.1) _)
    rw [pow_succ,abs_le]
    constructor <;> linarith [(abs_le.mp ih.2.2).1,(abs_le.mp ih.2.2).2]
