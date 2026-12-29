import OrbitBirthSeries

namespace IslandWindow
open PrimitiveRoots WordCover OrbitBirth GateTest

noncomputable def block (P : ℕ → Prop) (h d : ℕ) :=
  tally (fun t => 2^h ≤ t ∧ P t) (2^(h+d))

private theorem cut (P : ℕ → Prop) (b n : ℕ) (l : b ≤ n) :
    tally P n = tally P b + tally (fun t => b ≤ t ∧ P t) n := by
  have z (k : ℕ) (v : k ≤ b) : tally (fun t => b ≤ t ∧ P t) k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change tally _ k + bit (b ≤ k ∧ P k) = 0
      simp [ih (by omega),bit,show ¬b ≤ k by omega]
  induction n, l using Nat.le_induction with
  | base => rw [z _ le_rfl, Nat.add_zero]
  | succ n l ih =>
    change tally P n + bit (P n) = tally P b + (tally _ n + bit (b ≤ n ∧ P n))
    rw [ih, Nat.add_assoc, and_iff_right l]

theorem split (P : ℕ → Prop) (h d : ℕ) :
    block P h (d+1) = block P h d + block P (h+d) 1 := by
  have aux (i j : ℕ) : tally P (2^(i+j)) = tally P (2^i) + block P i j :=
    cut P _ _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right i j))
  have v := aux h (d+1)
  rw [← Nat.add_assoc, aux (h+d) 1, aux h d, Nat.add_assoc] at v
  exact (Nat.add_left_cancel v).symm

theorem widen (P : ℕ → Prop)
    (s : Summable (fun h : ℕ => (block P h 1 : ℝ)/2^h)) (d : ℕ) :
    Summable (fun h : ℕ => (block P h d : ℝ)/2^h) := by
  induction d with
  | zero =>
    have z (h : ℕ) : block P h 0 = 0 := by
      have u := cut P (2^h) (2^h) le_rfl
      unfold block
      simp only [Nat.add_zero]
      omega
    simp [z]
  | succ d ih =>
    apply (ih.add (((summable_nat_add_iff d).mpr s).mul_left ((2:ℝ)^d))).congr
    intro h
    rw [split P h d, Nat.cast_add, add_div, pow_add (2:ℝ)]
    field_simp

theorem transfer (bad : ∃ x, 0<x ∧ ¬Converges x) (P : ℕ → Prop) (C : ℕ)
    (bound : ∀ h : ℕ, islands (2^(h+9)) ≤ C * block P h 17) :
    ¬Summable (fun h : ℕ => (block P h 1 : ℝ)/2^h) := by
  intro s
  apply OrbitBirthSeries.isolated bad
  apply (summable_nat_add_iff 9).mp
  apply Summable.of_nonneg_of_le (fun h => by unfold OrbitBirthSeries.rate; positivity)
    _ ((widen P s 17).mul_left (C:ℝ))
  intro h
  unfold OrbitBirthSeries.rate
  have b : (islands (2^(h+9)) : ℝ) ≤ (C:ℝ) * block P h 17 := by
    exact_mod_cast bound h
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) b (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

open Lean in
run_cmd do
  let env ← getEnv
  for (n, deps) in #[(`IslandWindow.split, #[``cut]),
      (`IslandWindow.widen, #[`IslandWindow.split]),
      (`IslandWindow.transfer, #[`OrbitBirthSeries.isolated, `IslandWindow.widen])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do
        throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"

end IslandWindow
