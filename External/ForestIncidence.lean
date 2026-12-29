import GuardLinkBinCost

namespace ForestIncidence
open Finset

theorem degree (W : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ T : Finset ℕ, T ⊆ W → T.Nonempty → ∃ v∈T, T.card ≤ f v) :
    W.card^2 ≤ ∑ v∈W, (2*f v-1) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases e : W.Nonempty
    · obtain ⟨v,u,l⟩ := h W (Subset.refl _) e
      have q := ih (W.erase v) (erase_ssubset u)
        (fun T t => h T (t.trans (erase_subset _ _)))
      rw [← sum_erase_add W (fun i => 2*f i-1) u]
      have c := card_erase_add_one u
      calc
        W.card^2 = (W.erase v).card^2 + (2*(W.erase v).card+1) := by
          conv => lhs; rw [← c]
          ring
        _ ≤ _ := Nat.add_le_add q (by omega)
    simp [not_nonempty_iff_eq_empty.mp e]

theorem bound (V Y : Finset ℕ) (A : ℕ → Finset ℕ) (f : ℕ → ℕ)
    (sub : ∀ v∈V, A v ⊆ Y)
    (localCost : ∀ y∈Y, ∀ W : Finset ℕ, W⊆V → W.Nonempty →
      (∀ v∈W, y∈A v) → ∃ v∈W, W.card≤f v) :
    (∑ v∈V,(A v).card)^2 ≤ Y.card * (∑ v∈V,(A v).card*(2*f v-1)) := by
  let W := fun y => V.filter fun v => y∈A v
  have swap (g : ℕ → ℕ) :
      (∑ y∈Y, ∑ v∈W y, g v) = ∑ v∈V,(A v).card*g v := by
    unfold W
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v u
    rw [← sum_filter, show (Y.filter fun y => y∈A v) = A v from by
      ext y
      exact mem_filter.trans ⟨And.right,fun h => ⟨sub v u h,h⟩⟩]
    simp
  have s := swap (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at s
  rw [← s, ← swap (fun v => 2*f v-1)]
  apply le_trans (sq_sum_le_card_mul_sum_sq)
  simp only [Nat.cast_id]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro y u
  exact degree (W y) f fun T t e =>
    localCost y u T (t.trans (filter_subset _ _)) e fun _ h => (mem_filter.mp (t h)).2

open Lean in
run_cmd do
  let n := `ForestIncidence.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestIncidence.degree, `sq_sum_le_card_mul_sum_sq, `Finset.sum_comm] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestIncidence
