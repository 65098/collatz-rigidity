import ForestMassTail

namespace ForestCubeMass
open GuardSourceTower Finset Classical

theorem finiteBound {f : ℕ → ℝ} {L : ℝ} (p : 0≤L) (g : ∀ i, 0≤f i)
    (h : ∀ q : ℕ, 1≤q → ∀ T : Finset ℕ, (∀ j∈T, L/q < f j) → T.card < q^2)
    (n q : ℕ) (b : 1≤q) (T : Finset ℕ) (t : T.card ≤ (q+n)^2) (u : ∀ j∈T, f j ≤ L/q) :
    ∑ j∈T, (f j)^3 ≤ 8*L^3/q := by
  have small {q : ℕ} (qp : 0<(q:ℝ)) {T : Finset ℕ} (u : ∀ j∈T, f j ≤ L/q) (U : Finset ℕ) (s : U ⊆ T) (v : U.card≤(2*q)^2) :
      ∑ j∈U, (f j)^3 ≤ 4*L^3/q := by
    apply (sum_le_card_nsmul _ _ ((L/q)^3)
      (fun j m => pow_le_pow_left₀ (g j) (u j (s m)) 3)).trans
    rw [nsmul_eq_mul]
    have e : (U.card:ℝ) ≤ (2*q:ℝ)^2 := by exact_mod_cast v
    apply (mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ)≤(L/q)^3)).trans_eq
    field_simp
    ring
  induction n generalizing q T with
  | zero =>
    have qp : 0<(q:ℝ) := by exact_mod_cast b
    apply (small qp u T (Subset.refl _) (t.trans (Nat.pow_le_pow_left (by omega) 2))).trans
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg p 3]) qp.le
  | succ n ih =>
    have qp : 0<(q:ℝ) := by exact_mod_cast b
    let P := fun j => L/((2*q:ℕ):ℝ) < f j
    rw [← sum_filter_add_sum_filter_not T P]
    have v := h (2*q) (by omega) (T.filter P) (fun j m => (mem_filter.mp m).2)
    have a := small qp u _ (filter_subset P T) v.le
    have z := ih (2*q) (by omega) _ ((card_filter_le T (fun j => ¬P j)).trans
      (t.trans (Nat.pow_le_pow_left (by omega) 2))) (fun j m => le_of_not_gt (mem_filter.mp m).2)
    apply (add_le_add a z).trans_eq
    push_cast
    field_simp
    ring

variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
local notation "Q" => ForestCombined.P K A C Z

theorem paid : Summable (fun j => (mass Q j)^3) := by
  obtain ⟨L,p,h⟩ := ForestMassTail.bound K A C Z
  have g : ∀ i, 0≤mass Q i := fun _ => by unfold mass; positivity
  apply summable_of_sum_range_le (c:=8*L^3) (fun i => pow_nonneg (g i) 3)
  intro n
  have u : ∀ j∈range n, mass Q j ≤ L/(1:ℕ) := by
    intro j _
    by_contra! e
    have := h 1 le_rfl {j} (by simpa using e)
    simp at this
  simpa using finiteBound p g h n 1 le_rfl (range n)
    (by rw [card_range]; nlinarith) u

#print axioms finiteBound
open Lean in
run_cmd do
  let n := `ForestCubeMass.paid
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestMassTail.bound, `ForestCubeMass.finiteBound, `summable_of_sum_range_le] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestCubeMass
