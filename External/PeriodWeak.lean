import PeriodMoment

/-!
Conditional finite consequences of a weak second-moment estimate for the
density on the odd representatives. No bound on the tails is postulated
as an axiom. The tail hypothesis concerns rho before division by y.
-/
namespace PeriodWeak
open Finset StreamEdge PeriodMoment
noncomputable section

def Tail (n : ℕ) (K : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    (∑ y ∈ (period n).filter (fun y => t ≤ rho n y), rho n y) ≤ K * 3^n / t

variable {n Y : ℕ} {A : Finset ℕ} {K t : ℝ}

theorem split (h : Tail n K) (hA : A ⊆ period n) (ht : 0 < t) :
    (∑ y ∈ A, rho n y) ≤ t * A.card + K * 3^n / t := by
  calc
    _ ≤ ∑ y ∈ A, (t + if t ≤ rho n y then rho n y else 0) := by
      apply sum_le_sum
      intro y _
      split <;> linarith
    _ = t * A.card + ∑ y ∈ A.filter (fun y => t ≤ rho n y), rho n y := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm t, sum_filter]
    _ ≤ _ := by
      apply add_le_add_right
      apply le_trans _ (h t ht)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hA)
        (fun y _ _ => StreamEdge.pos n y)

theorem scale (hA : A ⊆ period n) (hY : ∀ y ∈ A, Y ≤ y) :
    (Y:ℝ) * (∑ y ∈ A, v n y) ≤ ∑ y ∈ A, rho n y := by
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  have p : (0:ℝ) < y := by exact_mod_cast (mem_period.mp (hA hy)).1
  calc
    _ ≤ (y:ℝ) * v n y :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hY y hy)) (v_nonneg n y)
    _ = rho n y := by rw [v, mul_div_cancel₀ _ p.ne']

theorem bound (h : Tail n K) (hA : A ⊆ period n) (hY : ∀ y ∈ A, Y ≤ y)
    (ht : 0 < t) :
    (Y:ℝ) * (∑ y ∈ A, v n y) ≤ t * A.card + K * 3^n / t :=
  (scale hA hY).trans (split h hA ht)

/-- Use the threshold equal to half the mean of the unscaled densities. -/
theorem density_sq (hK : 0 < K) (h : Tail n K) (hA : A ⊆ period n) :
    (∑ y ∈ A, rho n y)^2 ≤ 4 * K * 3^n * A.card := by
  let s := ∑ y ∈ A, rho n y
  have hs : 0 ≤ s := sum_nonneg (fun y _ => StreamEdge.pos n y)
  change s^2 ≤ _
  by_cases e : A = ∅
  · simp [s,e]
  have p : (0:ℝ) < A.card := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  rcases hs.eq_or_lt with z | q
  · rw [← z, zero_pow (by decide : 2 ≠ 0)]
    positivity
  let a := s / (2 * (A.card:ℝ))
  have ha : 0 < a := by unfold a; positivity
  have b : s ≤ a * A.card + K * 3^n / a := split h hA ha
  have u : a * A.card = s / 2 := by unfold a; field_simp
  rw [u] at b
  have f : s / 2 ≤ K * 3^n / a := by linarith only [b]
  have g := (le_div_iff₀ ha).mp f
  unfold a at g
  field_simp at g
  linarith only [g]

theorem square (hK : 0 < K) (h : Tail n K) (hA : A ⊆ period n)
    (hY : ∀ y ∈ A, Y ≤ y) :
    ((Y:ℝ) * (∑ y ∈ A, v n y))^2 ≤ 4 * K * 3^n * A.card :=
  (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg Y)
    (sum_nonneg (fun y _ => v_nonneg n y))) (scale hA hY) 2).trans (density_sq hK h hA)

theorem atom (hK : 0 < K) (h : Tail n K) {y : ℕ} (hy : y ∈ period n) :
    (rho n y)^2 ≤ K * 3^n := by
  rcases (StreamEdge.pos n y).eq_or_lt with z | p
  · rw [← z, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have u := (single_le_sum (f := rho n) (fun x _ => StreamEdge.pos n x)
    (show y ∈ (period n).filter (fun x => rho n y ≤ rho n x) from mem_filter.mpr ⟨hy, le_rfl⟩)).trans (h (rho n y) p)
  rw [pow_two]
  exact (le_div_iff₀ p).mp u

/-- Above the square root of the modulus, the modulus drops out. -/
theorem high (hK : 0 < K) (h : Tail n K) (hA : A ⊆ period n)
    (hY : ∀ y ∈ A, Y ≤ y) (hL : 3^n ≤ Y^2) :
    (∑ y ∈ A, v n y)^2 ≤ 4 * K * A.card := by
  have u : (3:ℝ)^n ≤ (Y:ℝ)^2 := by exact_mod_cast hL
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity) u)
  rw [← mul_pow]
  apply (square hK h hA hY).trans
  calc
    _ ≤ 4 * K * (Y:ℝ)^2 * A.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by positivity)) (by positivity)
    _ = _ := by ring

theorem high_normalized (hK : 0 < K) (h : Tail n K) (hA : A ⊆ period n)
    (hY : ∀ y ∈ A, Y ≤ y) (hL : 3^n ≤ Y^2) (hc : A.card ≤ n) :
    ((∑ y ∈ A, v n y) / (n:ℝ))^2 ≤ 4 * K / n := by
  by_cases e : n = 0
  · simp [e]
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast e
  have b : (∑ y ∈ A, v n y)^2 ≤ 4 * K * n := (high hK h hA hY hL).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity))
  rw [div_pow]
  apply (div_le_div_of_nonneg_right b (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

#print axioms high
#print axioms high_normalized
#print axioms split
#print axioms bound
#print axioms density_sq
#print axioms square
#print axioms atom
end
end PeriodWeak
